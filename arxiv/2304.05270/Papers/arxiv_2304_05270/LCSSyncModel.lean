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

public import Papers.arxiv_2304_05270.Defs
public import Papers.arxiv_2304_05270.LCSMCModel
public import Papers.arxiv_2304_05270.MaxDeque
public import Papers.arxiv_2304_05270.MaxDeque1D
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith

/-!
# Dynamic Programming Model and Dominance Invariant for Synchronized Gap Constraints

Pure mathematical DP specification and correctness proofs for **Theorem 3** (`thm:sync`,
`main.tex:404-406`) and its partition-synchronized generalization (`main.tex:407`) of
Adamson, Kosche, Koß, Manea, and Siemer (`arXiv:2304.05270`).

## Main definitions

* `syncDP`: multi-class dynamic programming tables `M_r[i, j]` (`r < h`) storing the longest
  reachable synchronized subsequence ending at `(i, j)` with outgoing constraint class `r`.
* `syncCellBest`: maximum length achievable at cell `(i, j)` (including length `|v|`).
* `dedupConstraints`: online linear deduplication of `gc` into distinct representatives and
  class labels for `IsSynchronizedGC`.

## Main results

* `syncDP_sound` and `syncCellBest_sound`: every positive DP entry corresponds to a valid
  common `gc`-subsequence ending at `(i, j)` with matching outgoing class.
* `syncDP_complete`: dominance-invariant completeness proof under `IsPartitionSynchronizedGC`.
* `matMaxPrefix_syncCellBest_eq_lcsMCLength`: exact equality between the DP maximum and
  `lcsMCLength`.
* `dedupConstraints_isPartitionSynchronizedGC`: reduction from `IsSynchronizedGC` to
  `IsPartitionSynchronizedGC` with `h = gc.toFinset.card` classes.
-/

public section

namespace Papers.arxiv_2304_05270

/-! ## Multi-class DP specification -/

/-- Recursive DP step returning `(cellBest, fun r ↦ M_r[i, j])` at cell `(i, j)` for a
`h`-class partition with class representatives `rep` and position labels `lbl`. -/
private def syncDPAux (v w : List ℕ) (h : ℕ) (rep : ℕ → GapConstraint) (lbl : ℕ → ℕ)
    (i j : ℕ) : ℕ × (ℕ → ℕ) :=
  if _hmatch : i < v.length ∧ j < w.length ∧ v[i]? = w[j]? then
    let q : ℕ → ℕ := fun r' ↦
      if r' < h then
        rectWindowMax
          (fun i' j' ↦ if _hi' : i' < i then (syncDPAux v w h rep lbl i' j').2 r' else 0)
          ((rep r').lower + 1) ((rep r').upper + 1)
          ((rep r').lower + 1) ((rep r').upper + 1) i j
      else 0
    let best := max 1 ((Finset.range h).sup fun r' ↦ if 0 < q r' then q r' + 1 else 0)
    let row : ℕ → ℕ := fun r ↦
      if r < h then
        max (if 1 < v.length ∧ lbl 0 = r then 1 else 0)
          ((Finset.range h).sup fun r' ↦
            if 0 < q r' ∧ q r' + 1 < v.length ∧ lbl (q r') = r then q r' + 1 else 0)
      else 0
    (best, row)
  else
    (0, fun _ ↦ 0)
termination_by i

/-- Class-`r` DP table `M_r[i, j]` for synchronized gap constraints (`main.tex:417-422`). -/
public def syncDP (v w : List ℕ) (h : ℕ) (rep : ℕ → GapConstraint) (lbl : ℕ → ℕ)
    (r i j : ℕ) : ℕ :=
  (syncDPAux v w h rep lbl i j).2 r

/-- Best common subsequence length ending at `(i, j)` in the synchronized DP. -/
public def syncCellBest (v w : List ℕ) (h : ℕ) (rep : ℕ → GapConstraint) (lbl : ℕ → ℕ)
    (i j : ℕ) : ℕ :=
  (syncDPAux v w h rep lbl i j).1

/-- Window maximum `q_{r'}(i, j)` queried from table `M_{r'}` at cell `(i, j)`. -/
@[expose] public def syncWinMax (v w : List ℕ) (h : ℕ) (rep : ℕ → GapConstraint) (lbl : ℕ → ℕ)
    (r' i j : ℕ) : ℕ :=
  rectWindowMax (syncDP v w h rep lbl r')
    ((rep r').lower + 1) ((rep r').upper + 1)
    ((rep r').lower + 1) ((rep r').upper + 1) i j

/-- Characterization of `syncWinMax` as a `rectWindowMax` over `syncDP`. -/
public theorem syncWinMax_eq (v w : List ℕ) (h : ℕ) (rep : ℕ → GapConstraint) (lbl : ℕ → ℕ)
    (r' i j : ℕ) :
    syncWinMax v w h rep lbl r' i j =
      rectWindowMax (syncDP v w h rep lbl r')
        ((rep r').lower + 1) ((rep r').upper + 1)
        ((rep r').lower + 1) ((rep r').upper + 1) i j := rfl

/-- Helper: `rectWindowMax` depends only on rows `< i` when `1 ≤ l₁`. -/
private theorem rectWindowMax_congr_lt {M₁ M₂ : ℕ → ℕ → ℕ} {l₁ u₁ l₂ u₂ i j : ℕ}
    (hl₁ : 1 ≤ l₁) (hM : ∀ i' < i, ∀ j', M₁ i' j' = M₂ i' j') :
    rectWindowMax M₁ l₁ u₁ l₂ u₂ i j = rectWindowMax M₂ l₁ u₁ l₂ u₂ i j := by
  simp only [rectWindowMax_eq]
  refine Finset.sup_congr rfl fun j' _ ↦ Finset.sup_congr rfl fun i' hi' ↦ ?_
  rw [Finset.mem_Ico] at hi'
  exact hM i' (by omega) j'

/-- Unfolding equation for `syncDP`. -/
public theorem syncDP_eq (v w : List ℕ) (h : ℕ) (rep : ℕ → GapConstraint) (lbl : ℕ → ℕ)
    (r i j : ℕ) :
    syncDP v w h rep lbl r i j =
      if i < v.length ∧ j < w.length ∧ v[i]? = w[j]? ∧ r < h then
        max (if 1 < v.length ∧ lbl 0 = r then 1 else 0)
          ((Finset.range h).sup fun r' ↦
            let q := syncWinMax v w h rep lbl r' i j
            if 0 < q ∧ q + 1 < v.length ∧ lbl q = r then q + 1 else 0)
      else 0 := by
  unfold syncDP
  rw [syncDPAux]
  by_cases hmatch : i < v.length ∧ j < w.length ∧ v[i]? = w[j]?
  · simp only [hmatch, ↓reduceDIte, true_and]
    by_cases hr : r < h
    · simp only [hr, ↓reduceIte]
      congr 1
      refine Finset.sup_congr rfl fun r' hr' ↦ ?_
      have hr'_lt : r' < h := Finset.mem_range.mp hr'
      simp only [hr'_lt, ↓reduceIte]
      have hq : rectWindowMax
          (fun i' j' ↦ if hi' : i' < i then (syncDPAux v w h rep lbl i' j').2 r' else 0)
          ((rep r').lower + 1) ((rep r').upper + 1)
          ((rep r').lower + 1) ((rep r').upper + 1) i j =
          syncWinMax v w h rep lbl r' i j :=
        rectWindowMax_congr_lt (by omega) fun i' hi' j' ↦ by
          simp only [hi', ↓reduceDIte, syncDP]
      rw [hq]
    · simp only [hr, ↓reduceIte]
  · have hnot : ¬(i < v.length ∧ j < w.length ∧ v[i]? = w[j]? ∧ r < h) := fun h' ↦
      hmatch ⟨h'.1, h'.2.1, h'.2.2.1⟩
    simp only [hmatch, ↓reduceDIte, hnot, ↓reduceIte]

/-- Unfolding equation for `syncCellBest`. -/
public theorem syncCellBest_eq (v w : List ℕ) (h : ℕ) (rep : ℕ → GapConstraint) (lbl : ℕ → ℕ)
    (i j : ℕ) :
    syncCellBest v w h rep lbl i j =
      if i < v.length ∧ j < w.length ∧ v[i]? = w[j]? then
        max 1 ((Finset.range h).sup fun r' ↦
          let q := syncWinMax v w h rep lbl r' i j
          if 0 < q then q + 1 else 0)
      else 0 := by
  unfold syncCellBest
  rw [syncDPAux]
  by_cases hmatch : i < v.length ∧ j < w.length ∧ v[i]? = w[j]?
  · rw [dite_eq_left hmatch, ite_eq_left hmatch]
    dsimp only
    congr 1
    refine Finset.sup_congr rfl fun r' hr' ↦ ?_
    have hr'_lt : r' < h := Finset.mem_range.mp hr'
    simp only [hr'_lt, ↓reduceIte]
    have hq : rectWindowMax
        (fun i' j' ↦ if _hi' : i' < i then (syncDPAux v w h rep lbl i' j').2 r' else 0)
        ((rep r').lower + 1) ((rep r').upper + 1)
        ((rep r').lower + 1) ((rep r').upper + 1) i j =
        syncWinMax v w h rep lbl r' i j :=
      rectWindowMax_congr_lt (by omega) fun i' hi' j' ↦ by
        simp only [hi', ↓reduceDIte, syncDP]
    rw [hq]
  · rw [dite_eq_right hmatch, ite_eq_right hmatch]

/-- Every `syncDP` entry is strictly less than `v.length` when positive. -/
public theorem syncDP_lt_length {v w : List ℕ} {h : ℕ} {rep : ℕ → GapConstraint} {lbl : ℕ → ℕ}
    {r i j : ℕ} (hpos : 0 < syncDP v w h rep lbl r i j) :
    syncDP v w h rep lbl r i j < v.length := by
  rw [syncDP_eq] at hpos ⊢
  by_cases hm : i < v.length ∧ j < w.length ∧ v[i]? = w[j]? ∧ r < h
  · rw [ite_eq_left hm] at hpos ⊢
    have hv : (⊥ : ℕ) < v.length := by change 0 < v.length; omega
    rw [max_lt_iff]
    refine ⟨by split_ifs <;> omega, ?_⟩
    rw [Finset.sup_lt_iff hv]
    intro r' _
    dsimp only
    split_ifs <;> omega
  · rw [ite_eq_right hm] at hpos; omega

/-- Every `syncDP` entry is at most `v.length`. -/
public theorem syncDP_le_length (v w : List ℕ) (h : ℕ) (rep : ℕ → GapConstraint) (lbl : ℕ → ℕ)
    (r i j : ℕ) : syncDP v w h rep lbl r i j ≤ v.length := by
  by_cases h0 : syncDP v w h rep lbl r i j = 0
  · omega
  · exact Nat.le_of_lt (syncDP_lt_length (by omega))

/-- Every `syncCellBest` entry is at most `v.length`. -/
public theorem syncCellBest_le_length (v w : List ℕ) (h : ℕ) (rep : ℕ → GapConstraint)
    (lbl : ℕ → ℕ) (i j : ℕ) : syncCellBest v w h rep lbl i j ≤ v.length := by
  rw [syncCellBest_eq]
  by_cases hm : i < v.length ∧ j < w.length ∧ v[i]? = w[j]?
  · rw [ite_eq_left hm]
    have hv : (⊥ : ℕ) < v.length := by change 0 < v.length; omega
    refine max_le (by omega) (Finset.sup_le fun r' _ ↦ ?_)
    dsimp only
    by_cases hq : 0 < syncWinMax v w h rep lbl r' i j
    · rw [ite_eq_left hq]
      have hlt : syncWinMax v w h rep lbl r' i j < v.length := by
        simp only [syncWinMax, rectWindowMax_eq]
        rw [Finset.sup_lt_iff hv]
        intro j' _
        rw [Finset.sup_lt_iff hv]
        intro i' _
        by_cases hz : syncDP v w h rep lbl r' i' j' = 0
        · omega
        · exact syncDP_lt_length (by omega)
      omega
    · rw [ite_eq_right hq]; omega
  · rw [ite_eq_right hm]; omega

/-! ## Soundness of `syncDP` and `syncCellBest` -/

/-- Soundness of `syncDP`: any positive `syncDP v w h rep lbl r i j = p` satisfies
`p < |v|`, `lbl (p - 1) = r`, and `mcMat I p i j = 1`. -/
public theorem syncDP_sound (I : LCSMCInstance) {h : ℕ} {rep : ℕ → GapConstraint} {lbl : ℕ → ℕ}
    (hrep : ∀ k (hk : k < I.gc.length), lbl k < h ∧ I.gc[k] = rep (lbl k))
    (hvalid : ∀ r < h, (rep r).lower ≤ (rep r).upper)
    {r i j : ℕ} (hpos : 0 < syncDP I.v I.w h rep lbl r i j) :
    syncDP I.v I.w h rep lbl r i j < I.v.length ∧
    lbl (syncDP I.v I.w h rep lbl r i j - 1) = r ∧
    mcMat I (syncDP I.v I.w h rep lbl r i j) i j = 1 := by
  induction i using Nat.strong_induction_on generalizing r j with
  | ind i ih =>
    rw [syncDP_eq] at hpos ⊢
    by_cases hm : i < I.v.length ∧ j < I.w.length ∧ I.v[i]? = I.w[j]? ∧ r < h
    · rw [ite_eq_left hm] at hpos ⊢
      obtain ⟨hi, hj, hvw, hr⟩ := hm
      have hvw_elem : I.v[i] = I.w[j] := by
        simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using hvw
      set A := if 1 < I.v.length ∧ lbl 0 = r then 1 else 0
      set B := (Finset.range h).sup fun r' ↦
        let q := syncWinMax I.v I.w h rep lbl r' i j
        if 0 < q ∧ q + 1 < I.v.length ∧ lbl q = r then q + 1 else 0
      rcases le_total A B with hAB | hBA
      · rw [max_eq_right hAB] at hpos ⊢
        have hne : (Finset.range h).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
        obtain ⟨r', hr'_mem, hB_eq⟩ := Finset.exists_mem_eq_sup (Finset.range h) hne
          (fun r' ↦
            let q := syncWinMax I.v I.w h rep lbl r' i j
            if 0 < q ∧ q + 1 < I.v.length ∧ lbl q = r then q + 1 else 0)
        have hr'_lt : r' < h := Finset.mem_range.mp hr'_mem
        change B = _ at hB_eq
        rw [hB_eq] at hpos ⊢
        set q := syncWinMax I.v I.w h rep lbl r' i j with hq_def
        by_cases hcond : 0 < q ∧ q + 1 < I.v.length ∧ lbl q = r
        · rw [ite_eq_left hcond] at hpos ⊢
          obtain ⟨hqpos, hqlt, hlblq⟩ := hcond
          have hlu' := hvalid r' hr'_lt
          obtain ⟨i', j', hi1, hi2, hj1, hj2, hM_eq⟩ :=
            exists_eq_rectWindowMax (by omega) (by omega) (by omega) (by omega) hqpos
          change syncDP I.v I.w h rep lbl r' i' j' = q at hM_eq
          have hi'_lt : i' < i := by omega
          have hpos' : 0 < syncDP I.v I.w h rep lbl r' i' j' := by rw [hM_eq]; exact hqpos
          obtain ⟨hql, hlbl', hmc'⟩ := ih i' hi'_lt hpos'
          rw [hM_eq] at hql hlbl' hmc'
          have hgc_lt : q - 1 < I.gc.length := by rw [I.hgc_len]; omega
          have hgc_eq : I.gc[q - 1] = rep r' := by
            have := (hrep (q - 1) hgc_lt).2
            rw [hlbl'] at this; exact this
          have hbox : 0 < boxWinSum (mcMat I q)
              (I.gc[q - 1].upper - I.gc[q - 1].lower + 1)
              (i - I.gc[q - 1].lower - 1) (j - I.gc[q - 1].lower - 1) := by
            rw [boxWinSum_pos_iff]
            refine ⟨i', j', ?_, ?_, ?_, ?_, by rw [hmc']; omega⟩
            · rw [hgc_eq]; omega
            · rw [hgc_eq]; omega
            · rw [hgc_eq]; omega
            · rw [hgc_eq]; omega
          refine ⟨hqlt, by simpa using hlblq, ?_⟩
          have hq_succ : q + 1 = (q - 1) + 2 := by omega
          have hq1_eq : q - 1 + 1 = q := by omega
          rw [hq_succ, mcMat_succ_succ I hgc_lt hi hj, hq1_eq]
          have hli : I.gc[q - 1].lower < i := by rw [hgc_eq]; omega
          have hlj : I.gc[q - 1].lower < j := by rw [hgc_eq]; omega
          rw [ite_eq_left ⟨hvw_elem, hli, hlj, hbox⟩]
        · rw [ite_eq_right hcond] at hpos; omega
      · rw [max_eq_left hBA] at hpos ⊢
        dsimp only [A] at hpos ⊢
        by_cases h1 : 1 < I.v.length ∧ lbl 0 = r
        · rw [ite_eq_left h1] at hpos ⊢
          refine ⟨h1.1, h1.2, ?_⟩
          rw [mcMat_one I hi hj, ite_eq_left hvw_elem]
        · rw [ite_eq_right h1] at hpos; omega
    · rw [ite_eq_right hm] at hpos; omega

/-- Soundness of `syncCellBest`: any positive `syncCellBest v w h rep lbl i j = p` satisfies
`p ≤ |v|` and `mcMat I p i j = 1`. -/
public theorem syncCellBest_sound (I : LCSMCInstance) {h : ℕ} {rep : ℕ → GapConstraint}
    {lbl : ℕ → ℕ}
    (hrep : ∀ k (hk : k < I.gc.length), lbl k < h ∧ I.gc[k] = rep (lbl k))
    (hvalid : ∀ r < h, (rep r).lower ≤ (rep r).upper)
    {i j : ℕ} (hpos : 0 < syncCellBest I.v I.w h rep lbl i j) :
    syncCellBest I.v I.w h rep lbl i j ≤ I.v.length ∧
    mcMat I (syncCellBest I.v I.w h rep lbl i j) i j = 1 := by
  have hle := syncCellBest_le_length I.v I.w h rep lbl i j
  refine ⟨hle, ?_⟩
  rw [syncCellBest_eq] at hpos ⊢
  by_cases hm : i < I.v.length ∧ j < I.w.length ∧ I.v[i]? = I.w[j]?
  · rw [ite_eq_left hm] at hpos ⊢
    obtain ⟨hi, hj, hvw⟩ := hm
    have hvw_elem : I.v[i] = I.w[j] := by
      simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using hvw
    set B := (Finset.range h).sup fun r' ↦
      let q := syncWinMax I.v I.w h rep lbl r' i j
      if 0 < q then q + 1 else 0
    rcases le_total 1 B with h1B | hB1
    · rw [max_eq_right h1B]
      have hne : (Finset.range h).Nonempty := by
        by_contra hemp
        have hempty := Finset.not_nonempty_iff_eq_empty.mp hemp
        dsimp only [B] at h1B
        rw [hempty] at h1B
        simp at h1B
      obtain ⟨r', hr'_mem, hB_eq⟩ := Finset.exists_mem_eq_sup (Finset.range h) hne
        (fun r' ↦
          let q := syncWinMax I.v I.w h rep lbl r' i j
          if 0 < q then q + 1 else 0)
      have hr'_lt : r' < h := Finset.mem_range.mp hr'_mem
      change B = _ at hB_eq
      rw [hB_eq] at h1B ⊢
      set q := syncWinMax I.v I.w h rep lbl r' i j
      by_cases hqpos : 0 < q
      · rw [ite_eq_left hqpos]
        have hlu' := hvalid r' hr'_lt
        obtain ⟨i', j', hi1, hi2, hj1, hj2, hM_eq⟩ :=
          exists_eq_rectWindowMax (by omega) (by omega) (by omega) (by omega) hqpos
        change syncDP I.v I.w h rep lbl r' i' j' = q at hM_eq
        have hpos' : 0 < syncDP I.v I.w h rep lbl r' i' j' := by rw [hM_eq]; exact hqpos
        obtain ⟨hql, hlbl', hmc'⟩ := syncDP_sound I hrep hvalid hpos'
        rw [hM_eq] at hql hlbl' hmc'
        have hgc_lt : q - 1 < I.gc.length := by rw [I.hgc_len]; omega
        have hgc_eq : I.gc[q - 1] = rep r' := by
          have := (hrep (q - 1) hgc_lt).2
          rw [hlbl'] at this; exact this
        have hbox : 0 < boxWinSum (mcMat I q)
            (I.gc[q - 1].upper - I.gc[q - 1].lower + 1)
            (i - I.gc[q - 1].lower - 1) (j - I.gc[q - 1].lower - 1) := by
          rw [boxWinSum_pos_iff]
          refine ⟨i', j', ?_, ?_, ?_, ?_, by rw [hmc']; omega⟩
          · rw [hgc_eq]; omega
          · rw [hgc_eq]; omega
          · rw [hgc_eq]; omega
          · rw [hgc_eq]; omega
        have hq_succ : q + 1 = (q - 1) + 2 := by omega
        have hq1_eq : q - 1 + 1 = q := by omega
        rw [hq_succ, mcMat_succ_succ I hgc_lt hi hj, hq1_eq]
        have hli : I.gc[q - 1].lower < i := by rw [hgc_eq]; omega
        have hlj : I.gc[q - 1].lower < j := by rw [hgc_eq]; omega
        rw [ite_eq_left ⟨hvw_elem, hli, hlj, hbox⟩]
      · rw [ite_eq_right hqpos] at h1B; omega
    · rw [max_eq_left hB1, mcMat_one I hi hj, ite_eq_left hvw_elem]
  · rw [ite_eq_right hm] at hpos; omega

/-! ## Completeness via Dominance Invariant -/

/-- **Dominance-invariant completeness** for partition-synchronized gap constraints:
if `I` has a common `gc`-subsequence of length `L`, then some cell `(i, j)` satisfies
`L ≤ syncCellBest I.v I.w h rep lbl i j`. -/
public theorem syncDP_complete (I : LCSMCInstance) {h : ℕ} {cls : Fin I.gc.length → Fin h}
    {rep : ℕ → GapConstraint} {lbl : ℕ → ℕ}
    (hpart : IsPartitionSynchronizedGC I.gc h cls)
    (hlbl : ∀ k (hk : k < I.gc.length), lbl k = (cls ⟨k, hk⟩).1)
    (hrep : ∀ k (hk : k < I.gc.length), I.gc[k] = rep (lbl k))
    (hvalid : ∀ r < h, (rep r).lower ≤ (rep r).upper)
    {L : ℕ} (hL : HasCommonGCSubseqOfLen I.v I.w I.gc L) :
    L = 0 ∨ ∃ i < I.v.length, ∃ j < I.w.length, L ≤ syncCellBest I.v I.w h rep lbl i j := by
  by_cases hL0 : L = 0
  · exact Or.inl hL0
  · right
    have hrep' : ∀ k (hk : k < I.gc.length), lbl k < h ∧ I.gc[k] = rep (lbl k) := fun k hk ↦
      ⟨by rw [hlbl k hk]; exact (cls ⟨k, hk⟩).2, hrep k hk⟩
    obtain ⟨s, rfl, ⟨ev, hev, hsat_v⟩, ⟨ew, hew, hsat_w⟩⟩ := hL
    have hs_le : s.length ≤ I.v.length := by
      have := Fintype.card_le_of_injective ev ev.injective
      simpa using this
    have hdom : ∀ k (_hk1 : 1 ≤ k) (_hkL : k ≤ s.length),
        (∃ i < I.v.length, ∃ j < I.w.length, s.length ≤ syncCellBest I.v I.w h rep lbl i j) ∨
        ∃ p, ∃ _hkp : k ≤ p, p < s.length ∧
          p ≤ syncDP I.v I.w h rep lbl (lbl (p - 1))
            (ev ⟨k - 1, by omega⟩).1 (ew ⟨k - 1, by omega⟩).1 ∧
          (∀ e (hpe : p - 1 + e < I.gc.length),
            (I.gc[k - 1 + e]'(by omega)).Subset (I.gc[p - 1 + e]'hpe)) := by
      intro k hk1 hkL
      induction k with
      | zero => omega
      | succ k' ih =>
        by_cases hk0 : k' = 0
        · subst hk0
          have hi : (ev ⟨0, by omega⟩).1 < I.v.length := (ev ⟨0, by omega⟩).2
          have hj : (ew ⟨0, by omega⟩).1 < I.w.length := (ew ⟨0, by omega⟩).2
          have hvw : I.v[(ev ⟨0, by omega⟩).1]? = I.w[(ew ⟨0, by omega⟩).1]? := by
            rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
            have h1 : (subseqOf I.v ev)[0]'(by simp; omega) = I.v[(ev ⟨0, by omega⟩).1] :=
              getElem_subseqOf I.v ev 0 (by simp; omega)
            have h2 : (subseqOf I.w ew)[0]'(by simp; omega) = I.w[(ew ⟨0, by omega⟩).1] :=
              getElem_subseqOf I.w ew 0 (by simp; omega)
            have h12 : (subseqOf I.v ev)[0]'(by simp; omega) =
                (subseqOf I.w ew)[0]'(by simp; omega) := by
              have := congrArg (fun l ↦ l[0]?) (hev.trans hew.symm)
              rw [List.getElem?_eq_getElem (by simp; omega),
                  List.getElem?_eq_getElem (by simp; omega)] at this
              exact Option.some.inj this
            rw [← h1, ← h2, h12]
          by_cases hs1 : s.length = 1
          · left
            refine ⟨(ev ⟨0, by omega⟩).1, hi, (ew ⟨0, by omega⟩).1, hj, ?_⟩
            calc s.length = 1 := hs1
              _ ≤ syncCellBest I.v I.w h rep lbl (ev ⟨0, by omega⟩).1 (ew ⟨0, by omega⟩).1 := by
                rw [syncCellBest_eq, ite_eq_left ⟨hi, hj, hvw⟩]
                exact le_max_left _ _
          · right
            have hgc0 : 0 < I.gc.length := by rw [I.hgc_len]; omega
            refine ⟨1, le_rfl, by omega, ?_, fun e _ ↦ GapConstraint.subset_refl _⟩
            rw [syncDP_eq, ite_eq_left ⟨hi, hj, hvw, (hrep' 0 hgc0).1⟩]
            have h1lt : 1 < I.v.length := by omega
            simp only [Nat.sub_self, h1lt, true_and, ↓reduceIte]
            exact le_max_left _ _
        · rcases ih (by omega) (by omega) with hDone | ⟨p, hkp, hpL, hM_p, hsub⟩
          · exact Or.inl hDone
          · set i' := (ev ⟨k' - 1, by omega⟩).1
            set j' := (ew ⟨k' - 1, by omega⟩).1
            set i := (ev ⟨k', by omega⟩).1
            set j := (ew ⟨k', by omega⟩).1
            have hi : i < I.v.length := (ev ⟨k', by omega⟩).2
            have hj : j < I.w.length := (ew ⟨k', by omega⟩).2
            have hvw : I.v[i]? = I.w[j]? := by
              rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
              have h1 : (subseqOf I.v ev)[k']'(by simp; omega) = I.v[i] :=
                getElem_subseqOf I.v ev k' (by simp; omega)
              have h2 : (subseqOf I.w ew)[k']'(by simp; omega) = I.w[j] :=
                getElem_subseqOf I.w ew k' (by simp; omega)
              have h12 : (subseqOf I.v ev)[k']'(by simp; omega) =
                  (subseqOf I.w ew)[k']'(by simp; omega) := by
                have := congrArg (fun l ↦ l[k']?) (hev.trans hew.symm)
                rw [List.getElem?_eq_getElem (by simp; omega),
                    List.getElem?_eq_getElem (by simp; omega)] at this
                exact Option.some.inj this
              rw [← h1, ← h2, h12]
            have hp_gc : p - 1 < I.gc.length := by rw [I.hgc_len]; omega
            have hk_gc : k' - 1 < I.gc.length := by rw [I.hgc_len]; omega
            set r' := lbl (p - 1)
            have hr'_lt : r' < h := (hrep' (p - 1) hp_gc).1
            have hgap_sub : (I.gc[k' - 1]'hk_gc).Subset (rep r') := by
              rw [← (hrep' (p - 1) hp_gc).2]
              simpa using hsub 0 (by omega)
            have hv_gap : (I.gc[k' - 1]'hk_gc).Contains (gapLen ev (k' - 1) (by omega)) :=
              hsat_v.2 (k' - 1) (by omega) hk_gc
            have hw_gap : (I.gc[k' - 1]'hk_gc).Contains (gapLen ew (k' - 1) (by omega)) :=
              hsat_w.2 (k' - 1) (by omega) hk_gc
            have hv_rep := GapConstraint.contains_of_subset hgap_sub hv_gap
            have hw_rep := GapConstraint.contains_of_subset hgap_sub hw_gap
            have hidx_eq : (⟨k' - 1 + 1, by omega⟩ : Fin s.length) = ⟨k', by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            have hv_gap_eq : gapLen ev (k' - 1) (by omega) = i - i' - 1 := by
              simp only [gapLen_eq]; simp only [hidx_eq]; rfl
            have hw_gap_eq : gapLen ew (k' - 1) (by omega) = j - j' - 1 := by
              simp only [gapLen_eq]; simp only [hidx_eq]; rfl
            have hi'_lt_i : i' < i := ev.strictMono (Fin.mk_lt_mk.mpr (by omega))
            have hj'_lt_j : j' < j := ew.strictMono (Fin.mk_lt_mk.mpr (by omega))
            rw [hv_gap_eq] at hv_rep
            rw [hw_gap_eq] at hw_rep
            have hq_ge : p ≤ syncWinMax I.v I.w h rep lbl r' i j :=
              hM_p.trans (le_rectWindowMax
                (by have := hv_rep.1; omega) (by have := hv_rep.2; omega)
                (by have := hw_rep.1; omega) (by have := hw_rep.2; omega))
            set q := syncWinMax I.v I.w h rep lbl r' i j with hq_eq
            have hqpos : 0 < q := by omega
            have hlu' := hvalid r' hr'_lt
            obtain ⟨iStar, jStar, _, _, _, _, hMstar⟩ :=
              exists_eq_rectWindowMax (by omega) (by omega) (by omega) (by omega) hqpos
            change syncDP I.v I.w h rep lbl r' iStar jStar = q at hMstar
            obtain ⟨hq_lt_m, hlbl_q1, _⟩ :=
              syncDP_sound I hrep' hvalid (by rw [hMstar]; exact hqpos)
            rw [hMstar] at hq_lt_m hlbl_q1
            have hq_gc : q - 1 < I.gc.length := by rw [I.hgc_len]; omega
            have hcls_eq : cls ⟨p - 1, hp_gc⟩ = cls ⟨q - 1, hq_gc⟩ := by
              apply Fin.ext
              rw [← hlbl (p - 1) hp_gc, ← hlbl (q - 1) hq_gc]
              exact hlbl_q1.symm
            have hpart_pq := (hpart ⟨p - 1, hp_gc⟩ ⟨q - 1, hq_gc⟩
              (Fin.mk_le_mk.mpr (by omega)) hcls_eq).2
            by_cases hq1_ge : s.length ≤ q + 1
            · left
              refine ⟨i, hi, j, hj, ?_⟩
              rw [syncCellBest_eq, ite_eq_left ⟨hi, hj, hvw⟩]
              refine hq1_ge.trans (le_trans ?_ (le_max_right _ _))
              have hr'_mem : r' ∈ Finset.range h := Finset.mem_range.mpr hr'_lt
              have hle_s := Finset.le_sup (f := fun r'' ↦
                let q'' := syncWinMax I.v I.w h rep lbl r'' i j
                if 0 < q'' then q'' + 1 else 0) hr'_mem
              dsimp only at hle_s
              rw [← hq_eq, ite_eq_left hqpos] at hle_s
              exact hle_s
            · right
              have hq_gc' : q < I.gc.length := by rw [I.hgc_len]; omega
              refine ⟨q + 1, by omega, by omega, ?_, fun e hqe ↦ ?_⟩
              · rw [syncDP_eq, ite_eq_left ⟨hi, hj, hvw, (hrep' q hq_gc').1⟩]
                refine le_trans ?_ (le_max_right _ _)
                have hr'_mem : r' ∈ Finset.range h := Finset.mem_range.mpr hr'_lt
                have hcond : 0 < q ∧ q + 1 < I.v.length ∧ lbl q = lbl (q + 1 - 1) :=
                  ⟨hqpos, by omega, rfl⟩
                have hle_s := Finset.le_sup (f := fun r'' ↦
                  let q'' := syncWinMax I.v I.w h rep lbl r'' i j
                  if 0 < q'' ∧ q'' + 1 < I.v.length ∧ lbl q'' = lbl (q + 1 - 1) then q'' + 1
                  else 0) hr'_mem
                dsimp only at hle_s
                rw [← hq_eq, ite_eq_left hcond] at hle_s
                exact hle_s
              · have h1 : (I.gc[k' - 1 + (e + 1)]'(by omega)).Subset
                    (I.gc[p - 1 + (e + 1)]'(by omega)) := hsub (e + 1) (by omega)
                have h2 : (I.gc[p - 1 + (e + 1)]'(by omega)).Subset
                    (I.gc[q - 1 + (e + 1)]'(by omega)) := hpart_pq (e + 1) (by dsimp only; omega)
                have hk_eq : k' + 1 - 1 + e = k' - 1 + (e + 1) := by omega
                have hq_eq' : q + 1 - 1 + e = q - 1 + (e + 1) := by omega
                have hsub12 := GapConstraint.subset_trans h1 h2
                simpa only [hk_eq, hq_eq'] using hsub12
    rcases hdom s.length (by omega) le_rfl with hDone | ⟨p, h1, h2, _⟩
    · exact hDone
    · omega

/-- Helper: `matMaxPrefix M n t` equals `(Finset.range t).sup (fun s ↦ M (s / n) (s % n))` for
`0 < n`. -/
private theorem matMaxPrefix_eq_sup (M : ℕ → ℕ → ℕ) {n : ℕ} (hn : 0 < n) (t : ℕ) :
    matMaxPrefix M n t = (Finset.range t).sup fun s ↦ M (s / n) (s % n) := by
  induction t with
  | zero => rw [matMaxPrefix_zero]; simp
  | succ t ih =>
    have ht_eq : (t / n) * n + t % n = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t n
    have hmod : t % n < n := Nat.mod_lt t hn
    rw [← ht_eq, matMaxPrefix_succ M hmod, ht_eq, ih, Finset.range_add_one, Finset.sup_insert,
      max_comm]

/-- Exact equality between the maximum of `syncCellBest` over `m × n` and `lcsMCLength`. -/
public theorem matMaxPrefix_syncCellBest_eq_lcsMCLength (I : LCSMCInstance) {h : ℕ}
    {cls : Fin I.gc.length → Fin h} {rep : ℕ → GapConstraint} {lbl : ℕ → ℕ}
    (hpart : IsPartitionSynchronizedGC I.gc h cls)
    (hlbl : ∀ k (hk : k < I.gc.length), lbl k = (cls ⟨k, hk⟩).1)
    (hrep : ∀ k (hk : k < I.gc.length), I.gc[k] = rep (lbl k))
    (hvalid : ∀ r < h, (rep r).lower ≤ (rep r).upper) :
    matMaxPrefix (syncCellBest I.v I.w h rep lbl) I.w.length (I.v.length * I.w.length) =
      lcsMCLength I.v I.w I.gc := by
  have hrep' : ∀ k (hk : k < I.gc.length), lbl k < h ∧ I.gc[k] = rep (lbl k) := fun k hk ↦
    ⟨by rw [hlbl k hk]; exact (cls ⟨k, hk⟩).2, hrep k hk⟩
  by_cases hn0 : I.w.length = 0
  · have hm0 : I.v.length = 0 := by have := I.hmn; omega
    rw [hm0, Nat.zero_mul, matMaxPrefix_zero]
    have := lcsMCLength_le_left I.v I.w I.gc; omega
  · have hn : 0 < I.w.length := by omega
    have hsup_eq := matMaxPrefix_eq_sup (syncCellBest I.v I.w h rep lbl) hn
      (I.v.length * I.w.length)
    apply (lcsMCLength_eq_of_isGreatest ?_).symm
    rw [hsup_eq]
    refine ⟨?_, ?_⟩
    · by_cases h0 :
          ((Finset.range (I.v.length * I.w.length)).sup fun t ↦
            syncCellBest I.v I.w h rep lbl (t / I.w.length) (t % I.w.length)) = 0
      · rw [h0]; exact ⟨[], rfl, isCommonGCSubseq_nil _ _ _⟩
      · have hpos : 0 < ((Finset.range (I.v.length * I.w.length)).sup fun t ↦
            syncCellBest I.v I.w h rep lbl (t / I.w.length) (t % I.w.length)) := by omega
        have hne : (Finset.range (I.v.length * I.w.length)).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hpos
          simp at hpos
        obtain ⟨t, ht, hteq⟩ := Finset.exists_mem_eq_sup (Finset.range (I.v.length * I.w.length))
          hne (fun t ↦ syncCellBest I.v I.w h rep lbl (t / I.w.length) (t % I.w.length))
        rw [Finset.mem_range] at ht
        have hi : t / I.w.length < I.v.length := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hj : t % I.w.length < I.w.length := Nat.mod_lt t hn
        have hcell_pos : 0 < syncCellBest I.v I.w h rep lbl (t / I.w.length) (t % I.w.length) := by
          rw [← hteq]; exact hpos
        obtain ⟨hle, hmc⟩ := syncCellBest_sound I hrep' hvalid hcell_pos
        have hmc_ex : ∃ i < I.v.length, ∃ j < I.w.length,
            mcMat I (syncCellBest I.v I.w h rep lbl (t / I.w.length) (t % I.w.length)) i j = 1 :=
          ⟨t / I.w.length, hi, t % I.w.length, hj, hmc⟩
        have hhas := (exists_mcMat_eq_one_iff I hcell_pos hle).mp hmc_ex
        rw [hteq]; exact hhas
    · intro L hL
      rcases syncDP_complete I hpart hlbl hrep hvalid hL with rfl | ⟨i, hi, j, hj, hle⟩
      · exact Nat.zero_le _
      · have hidx : i * I.w.length + j < I.v.length * I.w.length := matIdx_lt hi hj
        have hdiv : (i * I.w.length + j) / I.w.length = i := by
          rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, Nat.add_zero]
        have hmod : (i * I.w.length + j) % I.w.length = j := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        refine hle.trans ?_
        have hmem : i * I.w.length + j ∈ Finset.range (I.v.length * I.w.length) :=
          Finset.mem_range.mpr hidx
        have hsup := Finset.le_sup (f := fun t ↦
          syncCellBest I.v I.w h rep lbl (t / I.w.length) (t % I.w.length)) hmem
        simpa only [hdiv, hmod] using hsup

/-! ## Online Linear Deduplication for `IsSynchronizedGC` -/

/-- State produced by scanning a prefix of `gc` left-to-right and assigning each distinct
constraint its first-appearance class index `0, ..., reps.length - 1`. -/
@[ext]
public structure DedupState where
  /-- List of distinct constraints discovered so far, in order of first appearance. -/
  reps : List GapConstraint
  /-- Class label assigned to each scanned position. -/
  labels : List ℕ

/-- Find the first index of `c` in `reps`, or `none` if absent. -/
public def findConstraintIdx (c : GapConstraint) : List GapConstraint → Option ℕ
  | [] => none
  | x :: xs => if x = c then some 0 else (findConstraintIdx c xs).map (· + 1)

/-- If `findConstraintIdx c reps = some r`, then `r < reps.length` and `reps[r] = c`. -/
public theorem findConstraintIdx_some {c : GapConstraint} {reps : List GapConstraint} {r : ℕ}
    (h : findConstraintIdx c reps = some r) : ∃ hr : r < reps.length, reps[r] = c := by
  induction reps generalizing r with
  | nil => simp [findConstraintIdx] at h
  | cons x xs ih =>
    simp only [findConstraintIdx] at h
    split_ifs at h with hxc
    · injection h with hr; subst hr; exact ⟨Nat.zero_lt_succ _, hxc⟩
    · cases h' : findConstraintIdx c xs with
      | none => rw [h'] at h; simp at h
      | some r' =>
        rw [h'] at h
        simp only [Option.map_some, Option.some.injEq] at h
        obtain ⟨hr', hget⟩ := ih h'
        subst h
        exact ⟨Nat.succ_lt_succ hr', hget⟩

/-- `findConstraintIdx c reps = none` iff `c ∉ reps`. -/
public theorem findConstraintIdx_none_iff {c : GapConstraint} {reps : List GapConstraint} :
    findConstraintIdx c reps = none ↔ c ∉ reps := by
  induction reps with
  | nil => simp [findConstraintIdx]
  | cons x xs ih =>
    simp only [findConstraintIdx, List.mem_cons, not_or]
    split_ifs with hxc
    · constructor
      · intro h; simp at h
      · intro h; exact (h.1 hxc.symm).elim
    · simp only [Option.map_eq_none_iff, ih]
      exact ⟨fun h ↦ ⟨fun heq ↦ hxc heq.symm, h⟩, fun h ↦ h.2⟩

/-- One step of online deduplication on constraint `c`. -/
@[expose] public def dedupStep (st : DedupState) (c : GapConstraint) : DedupState :=
  match findConstraintIdx c st.reps with
  | some r => ⟨st.reps, st.labels ++ [r]⟩
  | none => ⟨st.reps ++ [c], st.labels ++ [st.reps.length]⟩

/-- Equation for `dedupStep`. -/
public theorem dedupStep_eq (st : DedupState) (c : GapConstraint) :
    dedupStep st c =
      match findConstraintIdx c st.reps with
      | some r => ⟨st.reps, st.labels ++ [r]⟩
      | none => ⟨st.reps ++ [c], st.labels ++ [st.reps.length]⟩ := rfl

/-- Online left-to-right deduplication of `gc : List GapConstraint`. -/
@[expose] public def dedupConstraints (gc : List GapConstraint) : DedupState :=
  gc.foldl dedupStep ⟨[], []⟩

/-- Equation for `dedupConstraints`. -/
public theorem dedupConstraints_eq (gc : List GapConstraint) :
    dedupConstraints gc = gc.foldl dedupStep ⟨[], []⟩ := rfl

/-- Full invariant of `dedupConstraints` proved by reverse induction on `gc`. -/
private theorem dedupConstraints_inv (gc : List GapConstraint) :
    let st := dedupConstraints gc
    st.reps.Nodup ∧
    (∀ c, c ∈ st.reps ↔ c ∈ gc) ∧
    ∃ hlen : st.labels.length = gc.length,
      ∀ k (hk : k < gc.length),
        ∃ hr : st.labels[k]'(hlen ▸ hk) < st.reps.length,
          st.reps[st.labels[k]'(hlen ▸ hk)]'hr = gc[k] := by
  induction gc using List.reverseRecOn with
  | nil =>
    refine ⟨List.nodup_nil, by simp [dedupConstraints], rfl, fun _ hk ↦ by simp at hk⟩
  | append_singleton xs x ih =>
    obtain ⟨hnod, hmem, hlen, hget⟩ := ih
    have hstep : dedupConstraints (xs ++ [x]) = dedupStep (dedupConstraints xs) x := by
      simp [dedupConstraints, List.foldl_append]
    set st0 := dedupConstraints xs
    cases hf : findConstraintIdx x st0.reps with
    | some r =>
      obtain ⟨hr_lt, hrep_r⟩ := findConstraintIdx_some hf
      have hst_eq : dedupConstraints (xs ++ [x]) = ⟨st0.reps, st0.labels ++ [r]⟩ := by
        rw [hstep, dedupStep, hf]
      have hx_in_xs : x ∈ xs := (hmem x).mp (hrep_r ▸ List.getElem_mem hr_lt)
      refine ⟨by rw [hst_eq]; exact hnod,
        fun c ↦ by
          rw [hst_eq]; simp only [List.mem_append, List.mem_singleton, hmem c]
          exact ⟨Or.inl, fun h ↦ h.elim id (fun h' ↦ h' ▸ hx_in_xs)⟩,
        by rw [hst_eq]; simp [hlen],
        fun k hk ↦ ?_⟩
      by_cases hlt : k < xs.length
      · obtain ⟨hrk, hgetk⟩ := hget k hlt
        have hlk : (dedupConstraints (xs ++ [x])).labels[k]'(by
            rw [hst_eq]; simp [hlen]; simp at hk; omega) = st0.labels[k]'(hlen ▸ hlt) := by
          simp [hst_eq, List.getElem_append_left (hlen ▸ hlt)]
        refine ⟨by rw [hlk, hst_eq]; exact hrk, ?_⟩
        simp only [hst_eq, List.getElem_append_left (hlen ▸ hlt), List.getElem_append_left hlt]
        exact hgetk
      · have hkeq : k = xs.length := by simp at hk; omega
        subst hkeq
        refine ⟨by simp [hst_eq, hlen, hr_lt], ?_⟩
        simp [hst_eq, hlen, hrep_r]
    | none =>
      have hnot : x ∉ st0.reps := findConstraintIdx_none_iff.mp hf
      have hst_eq : dedupConstraints (xs ++ [x]) =
          ⟨st0.reps ++ [x], st0.labels ++ [st0.reps.length]⟩ := by
        rw [hstep, dedupStep, hf]
      have hnod' : (st0.reps ++ [x]).Nodup :=
        List.nodup_append.mpr ⟨hnod, List.nodup_singleton x, fun a ha b hb ↦ by
          simp only [List.mem_singleton] at hb; subst hb; exact fun h ↦ hnot (h ▸ ha)⟩
      refine ⟨by rw [hst_eq]; exact hnod',
        fun c ↦ by rw [hst_eq]; simp [hmem c],
        by rw [hst_eq]; simp [hlen],
        fun k hk ↦ ?_⟩
      by_cases hlt : k < xs.length
      · obtain ⟨hrk, hgetk⟩ := hget k hlt
        have hrk' : st0.labels[k]'(hlen ▸ hlt) < st0.reps.length := hrk
        refine ⟨by
          simp only [hst_eq, List.getElem_append_left (hlen ▸ hlt),
            List.length_append, List.length_singleton]; omega, ?_⟩
        simp only [hst_eq, List.getElem_append_left (hlen ▸ hlt), List.getElem_append_left hlt]
        rw [List.getElem_append_left hrk']
        exact hgetk
      · have hkeq : k = xs.length := by simp at hk; omega
        subst hkeq
        refine ⟨by simp [hst_eq, hlen], ?_⟩
        simp [hst_eq, hlen]

/-- Number of distinct gap constraints in `gc` equals `(dedupConstraints gc).reps.length`. -/
public theorem dedupConstraints_reps_length (gc : List GapConstraint) :
    (dedupConstraints gc).reps.length = gc.toFinset.card := by
  obtain ⟨hnod, hmem, _, _⟩ := dedupConstraints_inv gc
  have hEq : (dedupConstraints gc).reps.toFinset = gc.toFinset := by
    ext c; simp [hmem c]
  rw [← hEq, List.toFinset_card_of_nodup hnod]

/-- Length of `(dedupConstraints gc).labels` equals `gc.length`. -/
public theorem dedupConstraints_labels_length (gc : List GapConstraint) :
    (dedupConstraints gc).labels.length = gc.length :=
  (dedupConstraints_inv gc).2.2.1

/-- Every representative in `(dedupConstraints gc).reps` belongs to `gc`. -/
public theorem dedupConstraints_mem_gc {gc : List GapConstraint} {c : GapConstraint}
    (hc : c ∈ (dedupConstraints gc).reps) : c ∈ gc :=
  ((dedupConstraints_inv gc).2.1 c).mp hc

/-- Every label points to an exact representative equal to `gc[k]`. -/
public theorem dedupConstraints_get (gc : List GapConstraint) {k : ℕ} (hk : k < gc.length) :
    ∃ hr : (dedupConstraints gc).labels[k]'(by rw [dedupConstraints_labels_length]; exact hk) <
      (dedupConstraints gc).reps.length,
      (dedupConstraints gc).reps[
        (dedupConstraints gc).labels[k]'(by rw [dedupConstraints_labels_length]; exact hk)]'hr =
        gc[k] :=
  (dedupConstraints_inv gc).2.2.2 k hk

/-- Every `IsSynchronizedGC` tuple becomes `IsPartitionSynchronizedGC` under `dedupConstraints`
with `h = gc.toFinset.card` classes. -/
public theorem dedupConstraints_isPartitionSynchronizedGC {gc : List GapConstraint}
    (hsync : IsSynchronizedGC gc) :
    let st := dedupConstraints gc
    let cls : Fin gc.length → Fin st.reps.length := fun k ↦
      ⟨st.labels[k.1]'(by rw [dedupConstraints_labels_length]; exact k.2),
        (dedupConstraints_get gc k.2).1⟩
    IsPartitionSynchronizedGC gc st.reps.length cls := by
  intro st cls i j hij hcls
  have hlbl_eq : st.labels[i.1]'(by rw [dedupConstraints_labels_length]; exact i.2) =
      st.labels[j.1]'(by rw [dedupConstraints_labels_length]; exact j.2) :=
    congrArg Fin.val hcls
  have hi_eq := (dedupConstraints_get gc i.2).2
  have hj_eq := (dedupConstraints_get gc j.2).2
  have hgc_eq : gc[i.1] = gc[j.1] := by
    rw [← hi_eq, ← hj_eq]
    congr 1
  exact ⟨hgc_eq, hsync i.1 j.1 i.2 j.2 hij hgc_eq⟩

end Papers.arxiv_2304_05270
