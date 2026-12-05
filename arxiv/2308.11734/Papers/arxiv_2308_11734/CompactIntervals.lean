module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Fernando Afra Brito, Marcelo Keese
   Albertini, Bruno Augusto Nassif Travençolo, Gonzalo Navarro, "Dynamic Compact Data Structure
   for Temporal Reachability with Unsorted Contact Insertions", arXiv:2308.11734,
   https://arxiv.org/abs/2308.11734. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11734.IntervalSpec
public import Papers.arxiv_2308_11734.SparseBVQuery
public import Papers.arxiv_2308_11734.SparseBVUpdate
public import Papers.arxiv_2308_11734.SplitUnset
public import Papers.arxiv_2308_11734.DenseBV
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Compact Two-Bitvector Representation of Non-Nested Intervals

This module formalizes Section 3 (`sec:compact-data-structure`) of Brito et al.
(`arXiv:2308.11734`):
- **Compact two-bitvector data structure** (`CompactIntervalSet` over sparse Prezza B+-trees and
  `DenseCompactIntervalSet` over dense Prezza B+-trees, Section 3.1, `main.tex:474-490`).
- **Algorithm 1 (`alg:2bitvectors-2`, `main.tex:501-513`)**: `findPrevM` in `O(log τ)` time.
- **Algorithm 2 (`alg:2bitvectors-3`, `main.tex:515-527`)**: `findNextM` in `O(log τ)` time.
- **Algorithm 3 (`alg:2bitvectors-1`, `main.tex:568-588`) and Theorem 1
  (`theor:compact-insert-cost1`, `main.tex:590-598`)**: `insertNaiveM` (sparse, worst-case
  `O((d + 1) log τ)`) and `DenseCompactIntervalSet.insertM` (dense, amortized `ensureCapacity`,
  `O((d + 1) log τ)`).
- **Fast sparse insertion and Theorem 2 (`main.tex:731-738`)**: `insertFastM` replacing the
  `d`-step removal loop with `unsetOneRangeM`, running in worst-case `O(log τ)` time independent
  of the number `d` of removed intervals.
- **Non-degenerate concrete witnesses** verifying Figure 3 (`main.tex:482-489`) and the 4-step
  insertion sequence of Figure 4 (`main.tex:538-548`).

## Main definitions

- `CompactIntervalSet`, `CompactIntervalSet.Valid`, `CompactIntervalSet.intervals`.
- `CompactIntervalSet.findPrevM` (Algorithm 1), `CompactIntervalSet.findNextM` (Algorithm 2),
  `CompactIntervalSet.insertNaiveM` (Algorithm 3), `CompactIntervalSet.insertFastM` (Theorem 2).
- `DenseCompactIntervalSet`, `DenseCompactIntervalSet.Valid`, `DenseCompactIntervalSet.findPrevM`,
  `DenseCompactIntervalSet.findNextM`, `DenseCompactIntervalSet.insertM`.

## Main results

- `CompactIntervalSet.findPrevM_spec`, `CompactIntervalSet.findNextM_spec`: correctness and
  `O(log τ)` worst-case time bounds for Algorithms 1 and 2.
- `CompactIntervalSet.insertNaiveM_spec`, `CompactIntervalSet.insertNaiveM_time_le`,
  `DenseCompactIntervalSet.insertM_spec`, `DenseCompactIntervalSet.insertM_amortized_time_le`:
  **Theorem 1** (`theor:compact-insert-cost1`, `main.tex:590-598`).
- `CompactIntervalSet.insertFastM_spec`, `CompactIntervalSet.insertFastM_time_le`:
  **Theorem 2** (`main.tex:731-738`).
- `figure3_witness`, `figure4_witness`: concrete non-vacuity witnesses matching Figures 3 and 4.
-/

public section

namespace Papers.arxiv_2308_11734

open Cslib.Algorithms.Lean

/-! ### Helper: Exact Count of Removed Intervals -/

/-- Number of intervals strictly or weakly enclosing `[t₁, t₂]` removed by Algorithm 3 when
no existing interval is contained in `[t₁, t₂]`. -/
@[expose] def bvRemovedCount (D A : List Bool) (t₁ t₂ : ℕ) : ℕ :=
  let rd := bvRank1 D (t₁ - 1)
  let bitd := if bvAccess D t₁ then 1 else 0
  let ra := bvRank1 A (t₂ - 1)
  let bita := if bvAccess A t₂ then 1 else 0
  if rd ≥ ra + bita then rd + bitd - ra else 0

/-- `bvRemovedCount D A t₁ t₂` equals the cardinality of the set of intervals in `bvIntervalSet D A`
that enclose `[t₁, t₂]` whenever no interval in `bvIntervalSet D A` is a sub-interval of
`[t₁, t₂]` (and `0` otherwise). -/
theorem bvRemovedCount_eq_card {D A : List Bool} (h : ValidBVIntervalPair D A)
    (t₁ t₂ : ℕ) :
    bvRemovedCount D A t₁ t₂ =
      if ∃ I ∈ bvIntervalSet D A, I.SubInterval ⟨t₁, t₂⟩ then 0
      else ((bvIntervalSet D A).filter (fun I => TimeInterval.SubInterval ⟨t₁, t₂⟩ I)).card := by
  unfold bvRemovedCount
  set rd := bvRank1 D (t₁ - 1)
  set bitd := if bvAccess D t₁ then 1 else 0
  set ra := bvRank1 A (t₂ - 1)
  set bita := if bvAccess A t₂ then 1 else 0
  have hsub := bvInsert_subInterval_exists_iff h t₁ t₂
  by_cases hcond : rd ≥ ra + bita
  · have hno : ¬ ∃ I ∈ bvIntervalSet D A, I.SubInterval ⟨t₁, t₂⟩ := by rw [hsub]; omega
    simp only [hcond, hno, ↓reduceIte]
    have hbound : rd + bitd ≤ bvOneCount D := by
      have h1 : rd + bitd = bvRank1 D t₁ := (bvRank1_eq_bvRank1_pred_add_access D t₁).symm
      rw [h1]; exact bvRank1_le_oneCount D t₁
    have himg : (bvIntervalSet D A).filter (fun I => TimeInterval.SubInterval ⟨t₁, t₂⟩ I) =
        (Finset.Icc (ra + 1) (rd + bitd)).image
          (fun j => (⟨bvSelect1 D j, bvSelect1 A j⟩ : TimeInterval)) := by
      ext I
      simp only [Finset.mem_filter, mem_bvIntervalSet_iff, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨j, hj1, hj2, rfl⟩, hsup⟩
        have hrk := (bvInsert_enclosing_rank_iff h hj1 hj2).mp hsup
        exact ⟨j, ⟨by omega, by omega⟩, rfl⟩
      · rintro ⟨j, ⟨hjlo, hjhi⟩, rfl⟩
        have hj1 : 1 ≤ j := by omega
        have hj2 : j ≤ bvOneCount D := by omega
        exact ⟨⟨j, hj1, hj2, rfl⟩, (bvInsert_enclosing_rank_iff h hj1 hj2).mpr ⟨by omega, by omega⟩⟩
    rw [himg, Finset.card_image_of_injOn]
    · simp only [Nat.card_Icc]; omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.coe_Icc, Set.mem_Icc] at hj₁ hj₂
      have hd : bvSelect1 D j₁ = bvSelect1 D j₂ := congrArg TimeInterval.dep heq
      have h1 := bvRank1_bvSelect1 (bs := D) (by omega : 1 ≤ j₁) (by omega)
      have h2 := bvRank1_bvSelect1 (bs := D) (by omega : 1 ≤ j₂) (by omega)
      rw [hd] at h1; omega
  · have hex : ∃ I ∈ bvIntervalSet D A, I.SubInterval ⟨t₁, t₂⟩ := by rw [hsub]; omega
    simp only [hcond, hex, ↓reduceIte]

/-! ### Sparse Compact Two-Bitvector Representation (Sections 3.1–3.3) -/

/-- Compact representation of a set of non-nested intervals using two sparse dynamic B+-tree
bit-vectors `depBV` ($D$, departure timestamps) and `arrBV` ($A$, arrival timestamps)
(`main.tex:477-489`). -/
@[ext] structure CompactIntervalSet where
  /-- Departure timestamp bit-vector `D`. -/
  depBV : SparseBVTree
  /-- Arrival timestamp bit-vector `A`. -/
  arrBV : SparseBVTree

namespace CompactIntervalSet

/-- Empty compact interval set. -/
@[expose] def empty : CompactIntervalSet :=
  ⟨SparseBVTree.zeroLeaf 0, SparseBVTree.zeroLeaf 0⟩

/-- The finite set of intervals represented by `(depBV, arrBV)`. -/
@[expose] def intervals (S : CompactIntervalSet) : Finset TimeInterval :=
  bvIntervalSet S.depBV.toBits S.arrBV.toBits

/-- Structural and semantic validity invariant for `CompactIntervalSet` with B+-tree parameters
`(m, l)`. -/
@[expose] def Valid (m l : ℕ) (S : CompactIntervalSet) : Prop :=
  SparseBVTree.RootValid m l S.depBV ∧
  SparseBVTree.RootValid m l S.arrBV ∧
  ValidBVIntervalPair S.depBV.toBits S.arrBV.toBits

theorem valid_empty (m l : ℕ) : Valid m l empty :=
  ⟨SparseBVTree.rootValid_zeroLeaf m l 0, SparseBVTree.rootValid_zeroLeaf m l 0,
    ⟨rfl, fun _ hj1 hj2 => by
      simp [empty, SparseBVTree.toBits_zeroLeaf] at hj2; omega⟩⟩

theorem intervals_empty : empty.intervals = ∅ := by
  ext I
  simp [intervals, empty, SparseBVTree.toBits_zeroLeaf, mem_bvIntervalSet_iff]

theorem Valid.isNonNested {m l : ℕ} {S : CompactIntervalSet} (h : Valid m l S) :
    IsNonNested S.intervals :=
  h.2.2.isNonNested

theorem Valid.same_oneCount {m l : ℕ} {S : CompactIntervalSet} (h : Valid m l S) :
    S.depBV.oneCount = S.arrBV.oneCount := by
  rw [← h.1.bvOneCount_toBits, ← h.2.1.bvOneCount_toBits, h.2.2.same_ones]

theorem Valid.card_eq_oneCount {m l : ℕ} {S : CompactIntervalSet} (h : Valid m l S) :
    S.intervals.card = S.depBV.oneCount := by
  rw [intervals, h.2.2.card_eq_oneCount, h.1.bvOneCount_toBits]

theorem Valid.oneCount_le_of_dep_bounds {m l τ : ℕ} {S : CompactIntervalSet}
    (h : Valid m l S) (hb : ∀ I ∈ S.intervals, 1 ≤ I.dep ∧ I.dep ≤ τ) :
    S.depBV.oneCount ≤ τ ∧ S.arrBV.oneCount ≤ τ := by
  have hc : S.intervals.card ≤ τ := h.isNonNested.card_le_of_dep_bounds hb
  rw [h.card_eq_oneCount] at hc
  exact ⟨hc, by rw [← h.same_oneCount]; exact hc⟩

/-! #### Algorithm 1 (`alg:2bitvectors-2`, `main.tex:501-513`): `find_prev` -/

/-- **Algorithm 1** (`alg:2bitvectors-2`, `main.tex:501-513`): `find_prev((D, A), t)` returns
the latest interval `[t⁻, t⁺]` with `t⁺ ≤ t`, or `none` if no such interval exists. -/
@[expose] def findPrevM (S : CompactIntervalSet) (t : ℕ) : TimeM ℕ (Option TimeInterval) := do
  let j ← S.arrBV.rank1M t
  if j = 0 then
    pure none
  else
    let tMinus ← S.depBV.select1M j
    let tPlus ← S.arrBV.select1M j
    pure (some ⟨tMinus, tPlus⟩)

/-- Exact correctness and `O(log τ)` worst-case time bound for **Algorithm 1** (`find_prev`,
`main.tex:501-513, 529`). -/
theorem findPrevM_spec {m l τ : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {S : CompactIntervalSet} (h : Valid m l S) (hτ : S.intervals.card ≤ τ) (t : ℕ) :
    (S.findPrevM t).ret = bvFindPrev S.depBV.toBits S.arrBV.toBits t ∧
    ((S.findPrevM t).ret = none ↔ ∀ I ∈ S.intervals, t < I.arr) ∧
    (∀ I, (S.findPrevM t).ret = some I ↔
      I ∈ S.intervals ∧ I.arr ≤ t ∧
        ∀ I' ∈ S.intervals, I'.arr ≤ t → I'.dep ≤ I.dep ∧ I'.arr ≤ I.arr) ∧
    (S.findPrevM t).time ≤ (3 * m + 3 * l + 3) * (Nat.log 2 τ + 1) := by
  have hcntD : S.depBV.oneCount ≤ τ := by rw [← h.card_eq_oneCount]; exact hτ
  have hcntA : S.arrBV.oneCount ≤ τ := by rw [← h.same_oneCount]; exact hcntD
  have hhtD : S.depBV.height ≤ Nat.log 2 τ + 1 := h.1.height_le_log hm hl hcntD
  have hhtA : S.arrBV.height ≤ Nat.log 2 τ + 1 := h.2.1.height_le_log hm hl hcntA
  have hret : (S.findPrevM t).ret = bvFindPrev S.depBV.toBits S.arrBV.toBits t := by
    unfold findPrevM
    simp only [TimeM.ret_bind, SparseBVTree.rank1M_ret hm h.2.1]
    set j := bvRank1 S.arrBV.toBits t
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte, TimeM.ret_pure]
      exact (bvFindPrev_of_rank_zero hj).symm
    · simp only [hj, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      have hjA : j ≤ S.arrBV.oneCount := by
        rw [← h.2.1.bvOneCount_toBits]; exact bvRank1_le_oneCount _ _
      have hjD : j ≤ S.depBV.oneCount := by rw [h.same_oneCount]; exact hjA
      rw [SparseBVTree.select1M_ret hm h.1 (by omega) hjD,
        SparseBVTree.select1M_ret hm h.2.1 (by omega) hjA,
        bvFindPrev_of_rank_ne_zero hj]
  have htime : (S.findPrevM t).time ≤ (3 * m + 3 * l + 3) * (Nat.log 2 τ + 1) := by
    unfold findPrevM
    simp only [TimeM.time_bind]
    have hr := (SparseBVTree.rank1M_time_le hm h.2.1 t).trans (Nat.mul_le_mul_left _ hhtA)
    by_cases hj : (S.arrBV.rank1M t).ret = 0
    · simp only [hj, ↓reduceIte, TimeM.time_pure]
      have hmul : (m + l + 1) * (Nat.log 2 τ + 1) ≤ (3 * m + 3 * l + 3) * (Nat.log 2 τ + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · simp only [hj, ↓reduceIte, TimeM.time_bind, TimeM.time_pure]
      have hs1 := (SparseBVTree.select1M_time_le hm h.1 (S.arrBV.rank1M t).ret).trans
        (Nat.mul_le_mul_left _ hhtD)
      have hs2 := (SparseBVTree.select1M_time_le hm h.2.1 (S.arrBV.rank1M t).ret).trans
        (Nat.mul_le_mul_left _ hhtA)
      have hsum : (m + l + 1) * (Nat.log 2 τ + 1) + (m + l + 1) * (Nat.log 2 τ + 1) +
          (m + l + 1) * (Nat.log 2 τ + 1) = (3 * m + 3 * l + 3) * (Nat.log 2 τ + 1) := by
        rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
      omega
  refine ⟨hret, by rw [hret]; exact bvFindPrev_eq_none_iff h.2.2 t,
    fun I => by rw [hret]; exact bvFindPrev_eq_some_iff h.2.2 t I, htime⟩

/-! #### Algorithm 2 (`alg:2bitvectors-3`, `main.tex:515-527`): `find_next` -/

/-- **Algorithm 2** (`alg:2bitvectors-3`, `main.tex:515-527`): `find_next((D, A), t)` returns
the earliest interval `[t⁻, t⁺]` with `t⁻ ≥ t`, or `none` if no such interval exists. -/
@[expose] def findNextM (S : CompactIntervalSet) (t : ℕ) : TimeM ℕ (Option TimeInterval) := do
  let j ← S.depBV.rank1M (t - 1)
  let total ← S.depBV.rank1M S.depBV.bitLen
  if j = total then
    pure none
  else
    let tMinus ← S.depBV.select1M (j + 1)
    let tPlus ← S.arrBV.select1M (j + 1)
    pure (some ⟨tMinus, tPlus⟩)

/-- Exact correctness and `O(log τ)` worst-case time bound for **Algorithm 2** (`find_next`,
`main.tex:515-527, 529`). -/
theorem findNextM_spec {m l τ : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {S : CompactIntervalSet} (h : Valid m l S) (hτ : S.intervals.card ≤ τ) (t : ℕ) :
    (S.findNextM t).ret = bvFindNext S.depBV.toBits S.arrBV.toBits t ∧
    ((S.findNextM t).ret = none ↔ ∀ I ∈ S.intervals, I.dep < t) ∧
    (∀ I, (S.findNextM t).ret = some I ↔
      I ∈ S.intervals ∧ t ≤ I.dep ∧
        ∀ I' ∈ S.intervals, t ≤ I'.dep → I.dep ≤ I'.dep ∧ I.arr ≤ I'.arr) ∧
    (S.findNextM t).time ≤ (4 * m + 4 * l + 4) * (Nat.log 2 τ + 1) := by
  have hcntD : S.depBV.oneCount ≤ τ := by rw [← h.card_eq_oneCount]; exact hτ
  have hcntA : S.arrBV.oneCount ≤ τ := by rw [← h.same_oneCount]; exact hcntD
  have hhtD : S.depBV.height ≤ Nat.log 2 τ + 1 := h.1.height_le_log hm hl hcntD
  have hhtA : S.arrBV.height ≤ Nat.log 2 τ + 1 := h.2.1.height_le_log hm hl hcntA
  have htot : bvRank1 S.depBV.toBits S.depBV.bitLen = bvOneCount S.depBV.toBits := by
    rw [← h.1.toBits_length]; exact bvRank1_of_ge le_rfl
  have hret : (S.findNextM t).ret = bvFindNext S.depBV.toBits S.arrBV.toBits t := by
    unfold findNextM
    simp only [TimeM.ret_bind, SparseBVTree.rank1M_ret hm h.1, htot]
    set j := bvRank1 S.depBV.toBits (t - 1)
    by_cases hj : j = bvOneCount S.depBV.toBits
    · simp only [hj, ↓reduceIte, TimeM.ret_pure]
      exact (bvFindNext_of_rank_eq hj).symm
    · simp only [hj, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      have hjle : j ≤ bvOneCount S.depBV.toBits := bvRank1_le_oneCount _ _
      have hjD : j + 1 ≤ S.depBV.oneCount := by rw [← h.1.bvOneCount_toBits]; omega
      have hjA : j + 1 ≤ S.arrBV.oneCount := by rw [← h.same_oneCount]; exact hjD
      rw [SparseBVTree.select1M_ret hm h.1 (by omega) hjD,
        SparseBVTree.select1M_ret hm h.2.1 (by omega) hjA,
        bvFindNext_of_rank_ne hj]
  have htime : (S.findNextM t).time ≤ (4 * m + 4 * l + 4) * (Nat.log 2 τ + 1) := by
    unfold findNextM
    simp only [TimeM.time_bind]
    have hr1 := (SparseBVTree.rank1M_time_le hm h.1 (t - 1)).trans (Nat.mul_le_mul_left _ hhtD)
    have hr2 := (SparseBVTree.rank1M_time_le hm h.1 S.depBV.bitLen).trans
      (Nat.mul_le_mul_left _ hhtD)
    by_cases hj : (S.depBV.rank1M (t - 1)).ret = (S.depBV.rank1M S.depBV.bitLen).ret
    · simp only [hj, ↓reduceIte, TimeM.time_pure]
      have hsum : (m + l + 1) * (Nat.log 2 τ + 1) + (m + l + 1) * (Nat.log 2 τ + 1) ≤
          (4 * m + 4 * l + 4) * (Nat.log 2 τ + 1) := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    · simp only [hj, ↓reduceIte, TimeM.time_bind, TimeM.time_pure]
      have hs1 := (SparseBVTree.select1M_time_le hm h.1 ((S.depBV.rank1M (t - 1)).ret + 1)).trans
        (Nat.mul_le_mul_left _ hhtD)
      have hs2 := (SparseBVTree.select1M_time_le hm h.2.1 ((S.depBV.rank1M (t - 1)).ret + 1)).trans
        (Nat.mul_le_mul_left _ hhtA)
      have hsum : (m + l + 1) * (Nat.log 2 τ + 1) + (m + l + 1) * (Nat.log 2 τ + 1) +
          (m + l + 1) * (Nat.log 2 τ + 1) + (m + l + 1) * (Nat.log 2 τ + 1) =
          (4 * m + 4 * l + 4) * (Nat.log 2 τ + 1) := by
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
      omega
  refine ⟨hret, by rw [hret]; exact bvFindNext_eq_none_iff h.2.2 t,
    fun I => by rw [hret]; exact bvFindNext_eq_some_iff h.2.2 t I, htime⟩

/-- Reachability reduction: `[t₁, t₂]` contains some interval in `S` iff `findNextM S t₁` returns
some interval with arrival `≤ t₂`. -/
theorem exists_subInterval_iff_findNextM {m l τ : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {S : CompactIntervalSet} (h : Valid m l S) (hτ : S.intervals.card ≤ τ) (t₁ t₂ : ℕ) :
    (∃ I ∈ S.intervals, I.SubInterval ⟨t₁, t₂⟩) ↔
      ∃ I, (S.findNextM t₁).ret = some I ∧ I.arr ≤ t₂ := by
  rw [(findNextM_spec hm hl h hτ t₁).1]
  exact exists_subInterval_iff_bvFindNext h.2.2 t₁ t₂

/-! #### Algorithm 3 (`alg:2bitvectors-1`, `main.tex:568-588`) and Theorem 1 -/

/-- Iterative loop of Algorithm 3 (lines 6–9, `main.tex:577-581`): unsets the `(ra + 1)`-th
`1`-bit `d` times in both `D` and `A`. -/
@[expose] def unsetLoopPairM (m l : ℕ) (ra : ℕ) :
    ℕ → SparseBVTree → SparseBVTree → TimeM ℕ (SparseBVTree × SparseBVTree)
  | 0, D, A => pure (D, A)
  | d + 1, D, A => do
    let pD ← D.select1M (ra + 1)
    let D' ← D.update0M m l pD
    let pA ← A.select1M (ra + 1)
    let A' ← A.update0M m l pA
    unsetLoopPairM m l ra d D' A'

/-- **Algorithm 3** (`alg:2bitvectors-1`, `main.tex:568-588`): `insert((D, A), t₁, t₂)`
maintaining non-nested minimal intervals using the iterative `d`-step removal loop. -/
@[expose] def insertNaiveM (m l : ℕ) (S : CompactIntervalSet) (t₁ t₂ : ℕ) :
    TimeM ℕ CompactIntervalSet := do
  let rd ← S.depBV.rank1M (t₁ - 1)
  let bitdB ← S.depBV.accessM t₁
  let bitd := if bitdB then 1 else 0
  let ra ← S.arrBV.rank1M (t₂ - 1)
  let bitaB ← S.arrBV.accessM t₂
  let bita := if bitaB then 1 else 0
  if rd ≥ ra + bita then
    let pairM :=
      if rd + bitd > ra then
        unsetLoopPairM m l ra (rd + bitd - ra) S.depBV S.arrBV
      else
        pure (S.depBV, S.arrBV)
    let (D₁, A₁) ← pairM
    let D₂ ← D₁.ensureCapacityM t₁
    let D₃ ← D₂.update1M m l t₁
    let A₂ ← A₁.ensureCapacityM t₂
    let A₃ ← A₂.update1M m l t₂
    pure ⟨D₃, A₃⟩
  else
    pure S

private theorem unsetLoopPairM_spec {m l τ : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l) (ra : ℕ) :
    ∀ (d : ℕ) (D A : SparseBVTree),
      SparseBVTree.RootValid m l D → SparseBVTree.RootValid m l A →
      ra + d ≤ D.oneCount → ra + d ≤ A.oneCount →
      D.oneCount ≤ τ → A.oneCount ≤ τ →
      SparseBVTree.RootValid m l (unsetLoopPairM m l ra d D A).ret.1 ∧
      SparseBVTree.RootValid m l (unsetLoopPairM m l ra d D A).ret.2 ∧
      (unsetLoopPairM m l ra d D A).ret.1.toBits = bvUnsetLoop D.toBits ra d ∧
      (unsetLoopPairM m l ra d D A).ret.2.toBits = bvUnsetLoop A.toBits ra d ∧
      (unsetLoopPairM m l ra d D A).ret.1.oneCount ≤ τ ∧
      (unsetLoopPairM m l ra d D A).ret.2.oneCount ≤ τ ∧
      (unsetLoopPairM m l ra d D A).time ≤ d * ((12 * m + 10 * l + 4) * (Nat.log 2 τ + 1))
  | 0, D, A, hD, hA, _, _, hτD, hτA => by
    simp [unsetLoopPairM, bvUnsetLoop, hD, hA, hτD, hτA]
  | d + 1, D, A, hD, hA, hbdD, hbdA, hτD, hτA => by
    have hselD : (D.select1M (ra + 1)).ret = bvSelect1 D.toBits (ra + 1) :=
      SparseBVTree.select1M_ret hm hD (by omega) (by omega)
    have hselA : (A.select1M (ra + 1)).ret = bvSelect1 A.toBits (ra + 1) :=
      SparseBVTree.select1M_ret hm hA (by omega) (by omega)
    have hpD_b := bvSelect1_bounds (bs := D.toBits) (j := ra + 1) (by omega)
      (by rw [hD.bvOneCount_toBits]; omega)
    have hpA_b := bvSelect1_bounds (bs := A.toBits) (j := ra + 1) (by omega)
      (by rw [hA.bvOneCount_toBits]; omega)
    have hupdD := SparseBVTree.update0M_spec hm hl hD (i := (D.select1M (ra + 1)).ret)
      (by rw [hselD]; exact hpD_b.1)
      (by rw [hselD, ← hD.toBits_length]; exact hpD_b.2)
    have hupdA := SparseBVTree.update0M_spec hm hl hA (i := (A.select1M (ra + 1)).ret)
      (by rw [hselA]; exact hpA_b.1)
      (by rw [hselA, ← hA.toBits_length]; exact hpA_b.2)
    have hbitD : bvAccess D.toBits (bvSelect1 D.toBits (ra + 1)) = true :=
      bvAccess_bvSelect1 (by omega) (by rw [hD.bvOneCount_toBits]; omega)
    have hbitA : bvAccess A.toBits (bvSelect1 A.toBits (ra + 1)) = true :=
      bvAccess_bvSelect1 (by omega) (by rw [hA.bvOneCount_toBits]; omega)
    have hcntD' : (D.update0M m l (D.select1M (ra + 1)).ret).ret.oneCount = D.oneCount - 1 := by
      rw [← hupdD.1.bvOneCount_toBits, hupdD.2.2, hselD,
        bvOneCount_bvUpdate_false hpD_b.1 hpD_b.2 hbitD, hD.bvOneCount_toBits]
    have hcntA' : (A.update0M m l (A.select1M (ra + 1)).ret).ret.oneCount = A.oneCount - 1 := by
      rw [← hupdA.1.bvOneCount_toBits, hupdA.2.2, hselA,
        bvOneCount_bvUpdate_false hpA_b.1 hpA_b.2 hbitA, hA.bvOneCount_toBits]
    have hhtD : D.height ≤ Nat.log 2 τ + 1 := hD.height_le_log hm hl hτD
    have hhtA : A.height ≤ Nat.log 2 τ + 1 := hA.height_le_log hm hl hτA
    have ht_sD := (SparseBVTree.select1M_time_le hm hD (ra + 1)).trans (Nat.mul_le_mul_left _ hhtD)
    have ht_sA := (SparseBVTree.select1M_time_le hm hA (ra + 1)).trans (Nat.mul_le_mul_left _ hhtA)
    have ht_uD := (SparseBVTree.update0M_time_le hm hl hD (i := (D.select1M (ra + 1)).ret)
      (by rw [hselD]; exact hpD_b.1)).trans (Nat.mul_le_mul_left _ hhtD)
    have ht_uA := (SparseBVTree.update0M_time_le hm hl hA (i := (A.select1M (ra + 1)).ret)
      (by rw [hselA]; exact hpA_b.1)).trans (Nat.mul_le_mul_left _ hhtA)
    have hrec := unsetLoopPairM_spec (τ := τ) hm hl ra d
      (D.update0M m l (D.select1M (ra + 1)).ret).ret
      (A.update0M m l (A.select1M (ra + 1)).ret).ret
      hupdD.1 hupdA.1 (by omega) (by omega) (by omega) (by omega)
    unfold unsetLoopPairM
    simp only [TimeM.ret_bind, TimeM.time_bind]
    refine ⟨hrec.1, hrec.2.1, ?_, ?_, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, ?_⟩
    · rw [hrec.2.2.1, hupdD.2.2, hselD]; rfl
    · rw [hrec.2.2.2.1, hupdA.2.2, hselA]; rfl
    · have h1step : (m + l + 1) * (Nat.log 2 τ + 1) + (5 * m + 4 * l + 1) * (Nat.log 2 τ + 1) +
          (m + l + 1) * (Nat.log 2 τ + 1) + (5 * m + 4 * l + 1) * (Nat.log 2 τ + 1) =
          (12 * m + 10 * l + 4) * (Nat.log 2 τ + 1) := by
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
      rw [Nat.add_mul, Nat.one_mul]; omega

private theorem rank_pred_add_access_le (bs : List Bool) (t : ℕ) :
    bvRank1 bs (t - 1) + (if bvAccess bs t then 1 else 0) ≤ bvOneCount bs := by
  rw [(bvRank1_eq_bvRank1_pred_add_access bs t).symm]
  exact bvRank1_le_oneCount bs t

private theorem bvInsert_skip_eq {D A : List Bool} (h : ValidBVIntervalPair D A) {t₁ t₂ : ℕ}
    (hcond : ¬ (bvRank1 D (t₁ - 1) ≥
      bvRank1 A (t₂ - 1) + (if bvAccess A t₂ then 1 else 0))) :
    (D, A) = bvInsertPair D A t₁ t₂ ∧
    bvIntervalSet D A = insertNonNested (bvIntervalSet D A) ⟨t₁, t₂⟩ := by
  have hex : ∃ I ∈ bvIntervalSet D A, I.SubInterval ⟨t₁, t₂⟩ := by
    rw [bvInsert_subInterval_exists_iff h]; omega
  exact ⟨(bvInsertPair_of_lt hcond).symm, (insertNonNested_of_exists hex).symm⟩

/-- Full correctness, invariant preservation, and **Theorem 1** (`theor:compact-insert-cost1`,
`main.tex:590-598`) worst-case `O((d + 1) log τ)` time bound for **Algorithm 3** (`insertNaiveM`)
on sparse dynamic B+-tree bit-vectors. -/
theorem insertNaiveM_spec {m l τ : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {S : CompactIntervalSet} (h : Valid m l S) (hτ : S.intervals.card ≤ τ)
    {t₁ t₂ : ℕ} (ht1 : 1 ≤ t₁) (hle : t₁ ≤ t₂) :
    Valid m l (S.insertNaiveM m l t₁ t₂).ret ∧
    (S.insertNaiveM m l t₁ t₂).ret.intervals = insertNonNested S.intervals ⟨t₁, t₂⟩ ∧
    ((S.insertNaiveM m l t₁ t₂).ret.depBV.toBits,
      (S.insertNaiveM m l t₁ t₂).ret.arrBV.toBits) =
      bvInsertPair S.depBV.toBits S.arrBV.toBits t₁ t₂ ∧
    (S.insertNaiveM m l t₁ t₂).time ≤
      (12 * m + 10 * l + 14) *
        (bvRemovedCount S.depBV.toBits S.arrBV.toBits t₁ t₂ + 1) * (Nat.log 2 τ + 1) := by
  have hcntD : S.depBV.oneCount ≤ τ := by rw [← h.card_eq_oneCount]; exact hτ
  have hcntA : S.arrBV.oneCount ≤ τ := by rw [← h.same_oneCount]; exact hcntD
  have hhtD : S.depBV.height ≤ Nat.log 2 τ + 1 := h.1.height_le_log hm hl hcntD
  have hhtA : S.arrBV.height ≤ Nat.log 2 τ + 1 := h.2.1.height_le_log hm hl hcntA
  have hlog_pos : 1 ≤ Nat.log 2 τ + 1 := by omega
  have hcorr := bvInsertPair_correct h.2.2 ht1 hle
  unfold insertNaiveM bvRemovedCount
  simp only [TimeM.ret_bind, TimeM.time_bind, SparseBVTree.rank1M_ret hm h.1,
    SparseBVTree.accessM_ret hm h.1, SparseBVTree.rank1M_ret hm h.2.1,
    SparseBVTree.accessM_ret hm h.2.1]
  have ht_rD := (SparseBVTree.rank1M_time_le hm h.1 (t₁ - 1)).trans (Nat.mul_le_mul_left _ hhtD)
  have ht_aD := (SparseBVTree.accessM_time_le hm h.1 t₁).trans (Nat.mul_le_mul_left _ hhtD)
  have ht_rA := (SparseBVTree.rank1M_time_le hm h.2.1 (t₂ - 1)).trans (Nat.mul_le_mul_left _ hhtA)
  have ht_aA := (SparseBVTree.accessM_time_le hm h.2.1 t₂).trans (Nat.mul_le_mul_left _ hhtA)
  set rd := bvRank1 S.depBV.toBits (t₁ - 1)
  set bitd := if bvAccess S.depBV.toBits t₁ then 1 else 0
  set ra := bvRank1 S.arrBV.toBits (t₂ - 1)
  set bita := if bvAccess S.arrBV.toBits t₂ then 1 else 0
  by_cases hcond : rd ≥ ra + bita
  · simp only [hcond, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
    have hbdD : rd + bitd ≤ S.depBV.oneCount := by
      rw [← h.1.bvOneCount_toBits]; exact rank_pred_add_access_le S.depBV.toBits t₁
    have hbdA : rd + bitd ≤ S.arrBV.oneCount := by rw [← h.same_oneCount]; exact hbdD
    set d := rd + bitd - ra
    have hloop :
        let p := if rd + bitd > ra then unsetLoopPairM m l ra d S.depBV S.arrBV
          else pure (S.depBV, S.arrBV)
        SparseBVTree.RootValid m l p.ret.1 ∧ SparseBVTree.RootValid m l p.ret.2 ∧
        p.ret.1.toBits = bvUnsetLoop S.depBV.toBits ra d ∧
        p.ret.2.toBits = bvUnsetLoop S.arrBV.toBits ra d ∧
        p.ret.1.oneCount ≤ τ ∧ p.ret.2.oneCount ≤ τ ∧
        p.time ≤ d * ((12 * m + 10 * l + 4) * (Nat.log 2 τ + 1)) := by
      by_cases hgt : rd + bitd > ra
      · simp only [hgt, ↓reduceIte]
        exact unsetLoopPairM_spec hm hl ra d S.depBV S.arrBV h.1 h.2.1
          (by omega) (by omega) hcntD hcntA
      · simp only [hgt, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
        have hd0 : d = 0 := by omega
        simp [hd0, bvUnsetLoop_zero, h.1, h.2.1, hcntD, hcntA]
    set p := if rd + bitd > ra then unsetLoopPairM m l ra d S.depBV S.arrBV
      else pure (S.depBV, S.arrBV)
    have hD₁_rv := hloop.1
    have hA₁_rv := hloop.2.1
    have hD₁_b := hloop.2.2.1
    have hA₁_b := hloop.2.2.2.1
    have hD₁_τ := hloop.2.2.2.2.1
    have hA₁_τ := hloop.2.2.2.2.2.1
    have hp_t := hloop.2.2.2.2.2.2
    have hcapD := SparseBVTree.ensureCapacityM_spec hm hD₁_rv t₁
    have hcapA := SparseBVTree.ensureCapacityM_spec hm hA₁_rv t₂
    have hupdD := SparseBVTree.update1M_spec hm hl hcapD.1 ht1 hcapD.2.2.2.1
    have hupdA := SparseBVTree.update1M_spec hm hl hcapA.1 (by omega : 1 ≤ t₂) hcapA.2.2.2.1
    have hcond_raw : bvRank1 S.depBV.toBits (t₁ - 1) ≥
        bvRank1 S.arrBV.toBits (t₂ - 1) + (if bvAccess S.arrBV.toBits t₂ then 1 else 0) := hcond
    have hbits_eq : ((p.ret.1.ensureCapacityM t₁).ret.update1M m l t₁ |>.ret.toBits,
        (p.ret.2.ensureCapacityM t₂).ret.update1M m l t₂ |>.ret.toBits) =
        bvInsertPair S.depBV.toBits S.arrBV.toBits t₁ t₂ := by
      rw [bvInsertPair_of_ge hcond_raw, Prod.mk.injEq]
      exact ⟨by rw [hupdD.2.2, hcapD.2.2.2.2, hD₁_b], by rw [hupdA.2.2, hcapA.2.2.2.2, hA₁_b]⟩
    have hvalid_pair : ValidBVIntervalPair
        ((p.ret.1.ensureCapacityM t₁).ret.update1M m l t₁).ret.toBits
        ((p.ret.2.ensureCapacityM t₂).ret.update1M m l t₂).ret.toBits := by
      rw [Prod.mk.injEq] at hbits_eq
      rw [hbits_eq.1, hbits_eq.2]; exact hcorr.1
    have hinterv : bvIntervalSet
        ((p.ret.1.ensureCapacityM t₁).ret.update1M m l t₁).ret.toBits
        ((p.ret.2.ensureCapacityM t₂).ret.update1M m l t₂).ret.toBits =
        insertNonNested S.intervals ⟨t₁, t₂⟩ := by
      rw [Prod.mk.injEq] at hbits_eq
      rw [hbits_eq.1, hbits_eq.2]; exact hcorr.2
    have hhtD₁ : p.ret.1.height ≤ Nat.log 2 τ + 1 := hD₁_rv.height_le_log hm hl hD₁_τ
    have hhtA₁ : p.ret.2.height ≤ Nat.log 2 τ + 1 := hA₁_rv.height_le_log hm hl hA₁_τ
    have ht_cD : (p.ret.1.ensureCapacityM t₁).time ≤ (m + 1) * (Nat.log 2 τ + 1) + 1 :=
      (SparseBVTree.ensureCapacityM_time_le hm hD₁_rv t₁).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hhtD₁) 1)
    have ht_cA : (p.ret.2.ensureCapacityM t₂).time ≤ (m + 1) * (Nat.log 2 τ + 1) + 1 :=
      (SparseBVTree.ensureCapacityM_time_le hm hA₁_rv t₂).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hhtA₁) 1)
    have ht_uD : ((p.ret.1.ensureCapacityM t₁).ret.update1M m l t₁).time ≤
        (2 * m + 2 * l + 3) * (Nat.log 2 τ + 1) + 1 :=
      (SparseBVTree.update1M_time_le hm hcapD.1 t₁).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by rw [hcapD.2.1]; exact hhtD₁)) 1)
    have ht_uA : ((p.ret.2.ensureCapacityM t₂).ret.update1M m l t₂).time ≤
        (2 * m + 2 * l + 3) * (Nat.log 2 τ + 1) + 1 :=
      (SparseBVTree.update1M_time_le hm hcapA.1 t₂).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by rw [hcapA.2.1]; exact hhtA₁)) 1)
    refine ⟨⟨hupdD.1, hupdA.1, hvalid_pair⟩, hinterv, hbits_eq, ?_⟩
    have h1_le : 4 ≤ 4 * (Nat.log 2 τ + 1) := by omega
    have hfixed : 4 * ((m + l + 1) * (Nat.log 2 τ + 1)) +
        2 * ((m + 1) * (Nat.log 2 τ + 1)) + 2 * ((2 * m + 2 * l + 3) * (Nat.log 2 τ + 1)) +
        4 * (Nat.log 2 τ + 1) ≤ (12 * m + 10 * l + 14) * (Nat.log 2 τ + 1) := by
      have hlhs : 4 * ((m + l + 1) * (Nat.log 2 τ + 1)) +
          2 * ((m + 1) * (Nat.log 2 τ + 1)) + 2 * ((2 * m + 2 * l + 3) * (Nat.log 2 τ + 1)) +
          4 * (Nat.log 2 τ + 1) = (10 * m + 8 * l + 16) * (Nat.log 2 τ + 1) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul, ← Nat.add_mul,
          ← Nat.add_mul]
        congr 1; omega
      rw [hlhs]; exact Nat.mul_le_mul_right _ (by omega)
    have hloop_le : d * ((12 * m + 10 * l + 4) * (Nat.log 2 τ + 1)) ≤
        d * ((12 * m + 10 * l + 14) * (Nat.log 2 τ + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have hmul_rhs : (12 * m + 10 * l + 14) * (d + 1) * (Nat.log 2 τ + 1) =
        d * ((12 * m + 10 * l + 14) * (Nat.log 2 τ + 1)) +
        (12 * m + 10 * l + 14) * (Nat.log 2 τ + 1) := by ring
    omega
  · simp only [hcond, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
    have hsk := bvInsert_skip_eq h.2.2 hcond
    refine ⟨h, hsk.2, hsk.1, ?_⟩
    · have hsum : (m + l + 1) * (Nat.log 2 τ + 1) + (m + l + 1) * (Nat.log 2 τ + 1) +
          (m + l + 1) * (Nat.log 2 τ + 1) + (m + l + 1) * (Nat.log 2 τ + 1) ≤
          (12 * m + 10 * l + 14) * (0 + 1) * (Nat.log 2 τ + 1) := by
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, Nat.zero_add, Nat.mul_one]
        exact Nat.mul_le_mul_right _ (by omega)
      omega

/-- Corollary matching the literal asymptotic phrasing of **Theorem 1**
(`theor:compact-insert-cost1`, `main.tex:590-592`): when `1 ≤ d` and `2 ≤ τ`, Algorithm 3 runs
in time `≤ (48 * m + 40 * l + 56) * d * Nat.log 2 τ` (`O(d log τ)`). -/
theorem insertNaiveM_time_O_d_log {m l τ : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l) (hτ2 : 2 ≤ τ)
    {S : CompactIntervalSet} (h : Valid m l S) (hτ : S.intervals.card ≤ τ)
    {t₁ t₂ : ℕ} (ht1 : 1 ≤ t₁) (hle : t₁ ≤ t₂)
    (hd : 1 ≤ bvRemovedCount S.depBV.toBits S.arrBV.toBits t₁ t₂) :
    (S.insertNaiveM m l t₁ t₂).time ≤
      (48 * m + 40 * l + 56) * bvRemovedCount S.depBV.toBits S.arrBV.toBits t₁ t₂ *
        Nat.log 2 τ := by
  have hsp := (insertNaiveM_spec hm hl h hτ ht1 hle).2.2.2
  have hlog1 : 1 ≤ Nat.log 2 τ := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
  set d := bvRemovedCount S.depBV.toBits S.arrBV.toBits t₁ t₂
  have hd2 : d + 1 ≤ 2 * d := by omega
  have hl2 : Nat.log 2 τ + 1 ≤ 2 * Nat.log 2 τ := by omega
  calc (S.insertNaiveM m l t₁ t₂).time
      ≤ (12 * m + 10 * l + 14) * (d + 1) * (Nat.log 2 τ + 1) := hsp
    _ ≤ (12 * m + 10 * l + 14) * (2 * d) * (2 * Nat.log 2 τ) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hd2) hl2
    _ = (48 * m + 40 * l + 56) * d * Nat.log 2 τ := by ring

/-! #### Fast Sparse Insertion and Theorem 2 (`main.tex:731-738`) -/

/-- Fast sparse `insert((D, A), t₁, t₂)` (Section 3.3, `main.tex:603, 731-738`): replaces the
`d`-step iterative unsetting loop of Algorithm 3 with two calls to `unsetOneRangeM`. -/
@[expose] def insertFastM (m l : ℕ) (S : CompactIntervalSet) (t₁ t₂ : ℕ) :
    TimeM ℕ CompactIntervalSet := do
  let rd ← S.depBV.rank1M (t₁ - 1)
  let bitdB ← S.depBV.accessM t₁
  let bitd := if bitdB then 1 else 0
  let ra ← S.arrBV.rank1M (t₂ - 1)
  let bitaB ← S.arrBV.accessM t₂
  let bita := if bitaB then 1 else 0
  if rd ≥ ra + bita then
    let rdp := rd + bitd
    let pairM :=
      if rdp > ra then do
        let D' ← S.depBV.unsetOneRangeM m l (ra + 1) rdp
        let A' ← S.arrBV.unsetOneRangeM m l (ra + 1) rdp
        pure (D', A')
      else
        pure (S.depBV, S.arrBV)
    let (D₁, A₁) ← pairM
    let D₂ ← D₁.ensureCapacityM t₁
    let D₃ ← D₂.update1M m l t₁
    let A₂ ← A₁.ensureCapacityM t₂
    let A₃ ← A₂.update1M m l t₂
    pure ⟨D₃, A₃⟩
  else
    pure S

/-- **Theorem 2** (`main.tex:731-738`): when `D` and `A` encode leaves sparsely, `insertFastM`
preserves `Valid m l`, produces the exact same bit-vectors and interval set as `insertNaiveM`
(Algorithm 3), and runs in **worst-case `O(log τ)` time independent of `d`**. -/
theorem insertFastM_spec {m l τ : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {S : CompactIntervalSet} (h : Valid m l S) (hτ : S.intervals.card ≤ τ)
    {t₁ t₂ : ℕ} (ht1 : 1 ≤ t₁) (hle : t₁ ≤ t₂) :
    Valid m l (S.insertFastM m l t₁ t₂).ret ∧
    (S.insertFastM m l t₁ t₂).ret.intervals = insertNonNested S.intervals ⟨t₁, t₂⟩ ∧
    ((S.insertFastM m l t₁ t₂).ret.depBV.toBits,
      (S.insertFastM m l t₁ t₂).ret.arrBV.toBits) =
      bvInsertPair S.depBV.toBits S.arrBV.toBits t₁ t₂ ∧
    (S.insertFastM m l t₁ t₂).time ≤ (124 * m + 100 * l + 114) * (Nat.log 2 τ + 1) := by
  have hcntD : S.depBV.oneCount ≤ τ := by rw [← h.card_eq_oneCount]; exact hτ
  have hcntA : S.arrBV.oneCount ≤ τ := by rw [← h.same_oneCount]; exact hcntD
  have hhtD : S.depBV.height ≤ Nat.log 2 τ + 1 := h.1.height_le_log hm hl hcntD
  have hhtA : S.arrBV.height ≤ Nat.log 2 τ + 1 := h.2.1.height_le_log hm hl hcntA
  have hlog_pos : 1 ≤ Nat.log 2 τ + 1 := by omega
  have hcorr := bvInsertPair_correct h.2.2 ht1 hle
  have hfast_eq := bvInsertPairFast_eq_bvInsertPair h.2.2 t₁ t₂
  unfold insertFastM
  simp only [TimeM.ret_bind, TimeM.time_bind, SparseBVTree.rank1M_ret hm h.1,
    SparseBVTree.accessM_ret hm h.1, SparseBVTree.rank1M_ret hm h.2.1,
    SparseBVTree.accessM_ret hm h.2.1]
  have ht_rD := (SparseBVTree.rank1M_time_le hm h.1 (t₁ - 1)).trans (Nat.mul_le_mul_left _ hhtD)
  have ht_aD := (SparseBVTree.accessM_time_le hm h.1 t₁).trans (Nat.mul_le_mul_left _ hhtD)
  have ht_rA := (SparseBVTree.rank1M_time_le hm h.2.1 (t₂ - 1)).trans (Nat.mul_le_mul_left _ hhtA)
  have ht_aA := (SparseBVTree.accessM_time_le hm h.2.1 t₂).trans (Nat.mul_le_mul_left _ hhtA)
  by_cases hcond :
      bvRank1 S.depBV.toBits (t₁ - 1) ≥
        bvRank1 S.arrBV.toBits (t₂ - 1) + (if bvAccess S.arrBV.toBits t₂ then 1 else 0)
  · set rd := bvRank1 S.depBV.toBits (t₁ - 1)
    set bitd := if bvAccess S.depBV.toBits t₁ then 1 else 0
    set ra := bvRank1 S.arrBV.toBits (t₂ - 1)
    simp only [hcond, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
    have hbdD : rd + bitd ≤ S.depBV.oneCount := by
      rw [← h.1.bvOneCount_toBits]; exact rank_pred_add_access_le S.depBV.toBits t₁
    have hbdA : rd + bitd ≤ S.arrBV.oneCount := by rw [← h.same_oneCount]; exact hbdD
    set p : TimeM ℕ (SparseBVTree × SparseBVTree) :=
      if rd + bitd > ra then do
        let D' ← S.depBV.unsetOneRangeM m l (ra + 1) (rd + bitd)
        let A' ← S.arrBV.unsetOneRangeM m l (ra + 1) (rd + bitd)
        pure (D', A')
      else
        pure (S.depBV, S.arrBV)
    have hp_spec : SparseBVTree.RootValid m l p.ret.1 ∧ SparseBVTree.RootValid m l p.ret.2 ∧
        p.ret.1.toBits =
          (if rd + bitd > ra then bvUnsetOneRange S.depBV.toBits (ra + 1) (rd + bitd)
           else S.depBV.toBits) ∧
        p.ret.2.toBits =
          (if rd + bitd > ra then bvUnsetOneRange S.arrBV.toBits (ra + 1) (rd + bitd)
           else S.arrBV.toBits) ∧
        p.ret.1.oneCount ≤ τ ∧ p.ret.2.oneCount ≤ τ ∧
        p.time ≤ (114 * m + 92 * l + 94) * (Nat.log 2 τ + 1) := by
      by_cases hgt : rd + bitd > ra
      · simp only [p, hgt, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
          TimeM.time_pure]
        have huD := SparseBVTree.unsetOneRangeM_spec hm hl h.1 (by omega : 1 ≤ ra + 1)
          (by omega) hbdD
        have huA := SparseBVTree.unsetOneRangeM_spec hm hl h.2.1 (by omega : 1 ≤ ra + 1)
          (by omega) hbdA
        have htD := SparseBVTree.unsetOneRangeM_time_le hm hl h.1 hcntD (by omega : 1 ≤ ra + 1)
          (by omega) hbdD
        have htA := SparseBVTree.unsetOneRangeM_time_le hm hl h.2.1 hcntA (by omega : 1 ≤ ra + 1)
          (by omega) hbdA
        have hcntD1 : (S.depBV.unsetOneRangeM m l (ra + 1) (rd + bitd)).ret.oneCount ≤ τ := by
          rw [← huD.1.bvOneCount_toBits, huD.2]
          have h1 : ra + (rd + bitd - ra) = rd + bitd := by omega
          have heq := bvUnsetLoop_eq_bvUnsetOneRange (bs := S.depBV.toBits) (r := ra)
            (d := rd + bitd - ra) (by omega) (by rw [h.1.bvOneCount_toBits]; omega)
          rw [h1] at heq; rw [← heq, bvOneCount_bvUnsetLoop (by rw [h.1.bvOneCount_toBits]; omega),
            h.1.bvOneCount_toBits]; omega
        have hcntA1 : (S.arrBV.unsetOneRangeM m l (ra + 1) (rd + bitd)).ret.oneCount ≤ τ := by
          rw [← huA.1.bvOneCount_toBits, huA.2]
          have h1 : ra + (rd + bitd - ra) = rd + bitd := by omega
          have heq := bvUnsetLoop_eq_bvUnsetOneRange (bs := S.arrBV.toBits) (r := ra)
            (d := rd + bitd - ra) (by omega) (by rw [h.2.1.bvOneCount_toBits]; omega)
          rw [h1] at heq
          rw [← heq, bvOneCount_bvUnsetLoop (by rw [h.2.1.bvOneCount_toBits]; omega),
            h.2.1.bvOneCount_toBits]; omega
        have hsum : (57 * m + 46 * l + 47) * (Nat.log 2 τ + 1) +
            (57 * m + 46 * l + 47) * (Nat.log 2 τ + 1) =
            (114 * m + 92 * l + 94) * (Nat.log 2 τ + 1) := by
          rw [← Nat.add_mul]; congr 1; omega
        exact ⟨huD.1, huA.1, huD.2, huA.2, hcntD1, hcntA1, by omega⟩
      · simp only [p, hgt, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
        exact ⟨h.1, h.2.1, trivial, trivial, hcntD, hcntA, Nat.zero_le _⟩
    have hD₁_rv := hp_spec.1
    have hA₁_rv := hp_spec.2.1
    have hD₁_b := hp_spec.2.2.1
    have hA₁_b := hp_spec.2.2.2.1
    have hD₁_τ := hp_spec.2.2.2.2.1
    have hA₁_τ := hp_spec.2.2.2.2.2.1
    have hp_t := hp_spec.2.2.2.2.2.2
    have hcapD := SparseBVTree.ensureCapacityM_spec hm hD₁_rv t₁
    have hcapA := SparseBVTree.ensureCapacityM_spec hm hA₁_rv t₂
    have hupdD := SparseBVTree.update1M_spec hm hl hcapD.1 ht1 hcapD.2.2.2.1
    have hupdA := SparseBVTree.update1M_spec hm hl hcapA.1 (by omega : 1 ≤ t₂) hcapA.2.2.2.1
    have hcond_raw : bvRank1 S.depBV.toBits (t₁ - 1) ≥
        bvRank1 S.arrBV.toBits (t₂ - 1) + (if bvAccess S.arrBV.toBits t₂ then 1 else 0) := hcond
    have hbits_fast : ((p.ret.1.ensureCapacityM t₁).ret.update1M m l t₁ |>.ret.toBits,
        (p.ret.2.ensureCapacityM t₂).ret.update1M m l t₂ |>.ret.toBits) =
        bvInsertPairFast S.depBV.toBits S.arrBV.toBits t₁ t₂ := by
      by_cases hgt : rd + bitd > ra
      · have hgt_raw :
            bvRank1 S.depBV.toBits (t₁ - 1) + (if bvAccess S.depBV.toBits t₁ then 1 else 0) >
            bvRank1 S.arrBV.toBits (t₂ - 1) := hgt
        simp only [hgt, ↓reduceIte] at hD₁_b hA₁_b
        rw [bvInsertPairFast_of_ge_gt hcond_raw hgt_raw, Prod.mk.injEq]
        exact ⟨by rw [hupdD.2.2, hcapD.2.2.2.2, hD₁_b], by rw [hupdA.2.2, hcapA.2.2.2.2, hA₁_b]⟩
      · have hgt_raw : ¬ (bvRank1 S.depBV.toBits (t₁ - 1) +
            (if bvAccess S.depBV.toBits t₁ then 1 else 0) > bvRank1 S.arrBV.toBits (t₂ - 1)) := hgt
        simp only [hgt, ↓reduceIte] at hD₁_b hA₁_b
        rw [bvInsertPairFast_of_ge_le hcond_raw hgt_raw, Prod.mk.injEq]
        exact ⟨by rw [hupdD.2.2, hcapD.2.2.2.2, hD₁_b], by rw [hupdA.2.2, hcapA.2.2.2.2, hA₁_b]⟩
    have hbits_eq : ((p.ret.1.ensureCapacityM t₁).ret.update1M m l t₁ |>.ret.toBits,
        (p.ret.2.ensureCapacityM t₂).ret.update1M m l t₂ |>.ret.toBits) =
        bvInsertPair S.depBV.toBits S.arrBV.toBits t₁ t₂ :=
      hbits_fast.trans hfast_eq
    have hvalid_pair : ValidBVIntervalPair
        ((p.ret.1.ensureCapacityM t₁).ret.update1M m l t₁).ret.toBits
        ((p.ret.2.ensureCapacityM t₂).ret.update1M m l t₂).ret.toBits := by
      rw [Prod.mk.injEq] at hbits_eq
      rw [hbits_eq.1, hbits_eq.2]; exact hcorr.1
    have hinterv : bvIntervalSet
        ((p.ret.1.ensureCapacityM t₁).ret.update1M m l t₁).ret.toBits
        ((p.ret.2.ensureCapacityM t₂).ret.update1M m l t₂).ret.toBits =
        insertNonNested S.intervals ⟨t₁, t₂⟩ := by
      rw [Prod.mk.injEq] at hbits_eq
      rw [hbits_eq.1, hbits_eq.2]; exact hcorr.2
    have hhtD₁ : p.ret.1.height ≤ Nat.log 2 τ + 1 := hD₁_rv.height_le_log hm hl hD₁_τ
    have hhtA₁ : p.ret.2.height ≤ Nat.log 2 τ + 1 := hA₁_rv.height_le_log hm hl hA₁_τ
    have ht_cD : (p.ret.1.ensureCapacityM t₁).time ≤ (m + 1) * (Nat.log 2 τ + 1) + 1 :=
      (SparseBVTree.ensureCapacityM_time_le hm hD₁_rv t₁).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hhtD₁) 1)
    have ht_cA : (p.ret.2.ensureCapacityM t₂).time ≤ (m + 1) * (Nat.log 2 τ + 1) + 1 :=
      (SparseBVTree.ensureCapacityM_time_le hm hA₁_rv t₂).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hhtA₁) 1)
    have ht_uD : ((p.ret.1.ensureCapacityM t₁).ret.update1M m l t₁).time ≤
        (2 * m + 2 * l + 3) * (Nat.log 2 τ + 1) + 1 :=
      (SparseBVTree.update1M_time_le hm hcapD.1 t₁).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by rw [hcapD.2.1]; exact hhtD₁)) 1)
    have ht_uA : ((p.ret.2.ensureCapacityM t₂).ret.update1M m l t₂).time ≤
        (2 * m + 2 * l + 3) * (Nat.log 2 τ + 1) + 1 :=
      (SparseBVTree.update1M_time_le hm hcapA.1 t₂).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by rw [hcapA.2.1]; exact hhtA₁)) 1)
    refine ⟨⟨hupdD.1, hupdA.1, hvalid_pair⟩, hinterv, hbits_eq, ?_⟩
    have h4_le : 4 ≤ 4 * (Nat.log 2 τ + 1) := by omega
    have hsum : 4 * ((m + l + 1) * (Nat.log 2 τ + 1)) +
        (114 * m + 92 * l + 94) * (Nat.log 2 τ + 1) +
        2 * ((m + 1) * (Nat.log 2 τ + 1)) + 2 * ((2 * m + 2 * l + 3) * (Nat.log 2 τ + 1)) +
        4 * (Nat.log 2 τ + 1) = (124 * m + 100 * l + 110) * (Nat.log 2 τ + 1) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul, ← Nat.add_mul,
        ← Nat.add_mul, ← Nat.add_mul]
      congr 1; omega
    have hle_final : (124 * m + 100 * l + 110) * (Nat.log 2 τ + 1) ≤
        (124 * m + 100 * l + 114) * (Nat.log 2 τ + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · simp only [hcond, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
    have hsk := bvInsert_skip_eq h.2.2 hcond
    refine ⟨h, hsk.2, hsk.1, ?_⟩
    · have hsum : (m + l + 1) * (Nat.log 2 τ + 1) + (m + l + 1) * (Nat.log 2 τ + 1) +
          (m + l + 1) * (Nat.log 2 τ + 1) + (m + l + 1) * (Nat.log 2 τ + 1) ≤
          (124 * m + 100 * l + 114) * (Nat.log 2 τ + 1) := by
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      omega

/-- Exact semantic agreement between Algorithm 3 (`insertNaiveM`) and the fast sparse
`unset_one_range` insertion (`insertFastM`). -/
theorem insertFastM_eq_insertNaiveM_intervals {m l τ : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {S : CompactIntervalSet} (h : Valid m l S) (hτ : S.intervals.card ≤ τ)
    {t₁ t₂ : ℕ} (ht1 : 1 ≤ t₁) (hle : t₁ ≤ t₂) :
    (S.insertFastM m l t₁ t₂).ret.intervals = (S.insertNaiveM m l t₁ t₂).ret.intervals ∧
    (S.insertFastM m l t₁ t₂).ret.depBV.toBits = (S.insertNaiveM m l t₁ t₂).ret.depBV.toBits ∧
    (S.insertFastM m l t₁ t₂).ret.arrBV.toBits = (S.insertNaiveM m l t₁ t₂).ret.arrBV.toBits := by
  have h1 := insertFastM_spec hm hl h hτ ht1 hle
  have h2 := insertNaiveM_spec hm hl h hτ ht1 hle
  have hb := h1.2.2.1.trans h2.2.2.1.symm
  rw [Prod.mk.injEq] at hb
  exact ⟨h1.2.1.trans h2.2.1.symm, hb.1, hb.2⟩

end CompactIntervalSet

/-! ### Dense Two-Bitvector Representation and Amortized Theorem 1 (`main.tex:590-598`) -/

/-- Dense-leaf variant of the two-bitvector compact interval set (Section 3.2,
`main.tex:477-598`, and Section 4 experiments `main.tex:745-746`). -/
@[ext] structure DenseCompactIntervalSet where
  /-- Departure timestamp bit-vector `D`. -/
  depBV : DenseBVTree
  /-- Arrival timestamp bit-vector `A`. -/
  arrBV : DenseBVTree

namespace DenseCompactIntervalSet

/-- Empty dense compact interval set. -/
@[expose] def empty : DenseCompactIntervalSet :=
  ⟨DenseBVTree.empty, DenseBVTree.empty⟩

/-- The finite set of intervals represented by `(depBV, arrBV)`. -/
@[expose] def intervals (S : DenseCompactIntervalSet) : Finset TimeInterval :=
  bvIntervalSet S.depBV.toBits S.arrBV.toBits

/-- Structural and semantic validity invariant for `DenseCompactIntervalSet`. -/
@[expose] def Valid (m l : ℕ) (S : DenseCompactIntervalSet) : Prop :=
  DenseBVTree.RootValid m l S.depBV ∧
  DenseBVTree.RootValid m l S.arrBV ∧
  ValidBVIntervalPair S.depBV.toBits S.arrBV.toBits

/-- Combined capacity potential `Φ(D) + Φ(A)` used to formalize the amortized `O(1)` cost of
`ensureCapacity` in Theorem 1 (`main.tex:596`). -/
@[expose] def potential (m l τ : ℕ) (S : DenseCompactIntervalSet) : ℕ :=
  DenseBVTree.capacityPotential m l τ S.depBV + DenseBVTree.capacityPotential m l τ S.arrBV

/-- Algorithm 1 (`find_prev`) on `DenseCompactIntervalSet`. -/
@[expose] def findPrevM (S : DenseCompactIntervalSet) (t : ℕ) : TimeM ℕ (Option TimeInterval) := do
  let j ← S.arrBV.rank1M t
  if j = 0 then
    pure none
  else
    let tMinus ← S.depBV.select1M j
    let tPlus ← S.arrBV.select1M j
    pure (some ⟨tMinus, tPlus⟩)

/-- Algorithm 2 (`find_next`) on `DenseCompactIntervalSet`. -/
@[expose] def findNextM (S : DenseCompactIntervalSet) (t : ℕ) : TimeM ℕ (Option TimeInterval) := do
  let j ← S.depBV.rank1M (t - 1)
  let total ← S.depBV.rank1M S.depBV.bitLen
  if j = total then
    pure none
  else
    let tMinus ← S.depBV.select1M (j + 1)
    let tPlus ← S.arrBV.select1M (j + 1)
    pure (some ⟨tMinus, tPlus⟩)

/-- Iterative `d`-step removal loop of Algorithm 3 on dense B+-trees. -/
@[expose] def unsetLoopPairM (ra : ℕ) :
    ℕ → DenseBVTree → DenseBVTree → TimeM ℕ (DenseBVTree × DenseBVTree)
  | 0, D, A => pure (D, A)
  | d + 1, D, A => do
    let pD ← D.select1M (ra + 1)
    let D' ← D.updateM pD false
    let pA ← A.select1M (ra + 1)
    let A' ← A.updateM pA false
    unsetLoopPairM ra d D' A'

/-- **Algorithm 3** (`alg:2bitvectors-1`, `main.tex:568-588`) on dense Prezza B+-trees. -/
@[expose] def insertM (m l : ℕ) (S : DenseCompactIntervalSet) (t₁ t₂ : ℕ) :
    TimeM ℕ DenseCompactIntervalSet := do
  let rd ← S.depBV.rank1M (t₁ - 1)
  let bitdB ← S.depBV.accessM t₁
  let bitd := if bitdB then 1 else 0
  let ra ← S.arrBV.rank1M (t₂ - 1)
  let bitaB ← S.arrBV.accessM t₂
  let bita := if bitaB then 1 else 0
  if rd ≥ ra + bita then
    let pairM :=
      if rd + bitd > ra then
        unsetLoopPairM ra (rd + bitd - ra) S.depBV S.arrBV
      else
        pure (S.depBV, S.arrBV)
    let (D₁, A₁) ← pairM
    let D₂ ← D₁.ensureCapacityM m l t₁
    let D₃ ← D₂.updateM t₁ true
    let A₂ ← A₁.ensureCapacityM m l t₂
    let A₃ ← A₂.updateM t₂ true
    pure ⟨D₃, A₃⟩
  else
    pure S

private theorem dense_unsetLoopPairM_spec {m l τ : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l) (ra : ℕ) :
    ∀ (d : ℕ) (D A : DenseBVTree),
      DenseBVTree.RootValid m l D → DenseBVTree.RootValid m l A →
      D.bitLen ≤ τ → A.bitLen ≤ τ →
      ra + d ≤ D.oneCount → ra + d ≤ A.oneCount →
      DenseBVTree.RootValid m l (unsetLoopPairM ra d D A).ret.1 ∧
      DenseBVTree.RootValid m l (unsetLoopPairM ra d D A).ret.2 ∧
      (unsetLoopPairM ra d D A).ret.1.bitLen = D.bitLen ∧
      (unsetLoopPairM ra d D A).ret.2.bitLen = A.bitLen ∧
      (unsetLoopPairM ra d D A).ret.1.toBits = bvUnsetLoop D.toBits ra d ∧
      (unsetLoopPairM ra d D A).ret.2.toBits = bvUnsetLoop A.toBits ra d ∧
      (unsetLoopPairM ra d D A).time ≤ d * ((4 * m + 4 * l + 8) * (Nat.log 2 τ + 1))
  | 0, D, A, hD, hA, _, _, _, _ => by
    simp [unsetLoopPairM, bvUnsetLoop, hD, hA]
  | d + 1, D, A, hD, hA, hτD, hτA, hbdD, hbdA => by
    have hsD := DenseBVTree.select1M_spec hm hl hD hτD (j := ra + 1) (by omega) (by omega)
    have hsA := DenseBVTree.select1M_spec hm hl hA hτA (j := ra + 1) (by omega) (by omega)
    have hpD_b := bvSelect1_bounds (bs := D.toBits) (j := ra + 1) (by omega)
      (by rw [hD.bvOneCount_toBits]; omega)
    have hpA_b := bvSelect1_bounds (bs := A.toBits) (j := ra + 1) (by omega)
      (by rw [hA.bvOneCount_toBits]; omega)
    have huD := DenseBVTree.updateM_spec hm hl hD hτD (i := (D.select1M (ra + 1)).ret)
      (by rw [hsD.1]; exact hpD_b.1)
      (by rw [hsD.1, ← hD.toBits_length]; exact hpD_b.2) false
    have huA := DenseBVTree.updateM_spec hm hl hA hτA (i := (A.select1M (ra + 1)).ret)
      (by rw [hsA.1]; exact hpA_b.1)
      (by rw [hsA.1, ← hA.toBits_length]; exact hpA_b.2) false
    have hbitD : bvAccess D.toBits (bvSelect1 D.toBits (ra + 1)) = true :=
      bvAccess_bvSelect1 (by omega) (by rw [hD.bvOneCount_toBits]; omega)
    have hbitA : bvAccess A.toBits (bvSelect1 A.toBits (ra + 1)) = true :=
      bvAccess_bvSelect1 (by omega) (by rw [hA.bvOneCount_toBits]; omega)
    have hcntD' : (D.updateM (D.select1M (ra + 1)).ret false).ret.oneCount = D.oneCount - 1 := by
      rw [← huD.1.bvOneCount_toBits, huD.2.2.1, hsD.1,
        bvOneCount_bvUpdate_false hpD_b.1 hpD_b.2 hbitD, hD.bvOneCount_toBits]
    have hcntA' : (A.updateM (A.select1M (ra + 1)).ret false).ret.oneCount = A.oneCount - 1 := by
      rw [← huA.1.bvOneCount_toBits, huA.2.2.1, hsA.1,
        bvOneCount_bvUpdate_false hpA_b.1 hpA_b.2 hbitA, hA.bvOneCount_toBits]
    have hrec := dense_unsetLoopPairM_spec (τ := τ) hm hl ra d
      (D.updateM (D.select1M (ra + 1)).ret false).ret
      (A.updateM (A.select1M (ra + 1)).ret false).ret
      huD.1 huA.1 (by omega) (by omega) (by omega) (by omega)
    unfold unsetLoopPairM
    simp only [TimeM.ret_bind, TimeM.time_bind]
    refine ⟨hrec.1, hrec.2.1, by rw [hrec.2.2.1, huD.2.1], by rw [hrec.2.2.2.1, huA.2.1],
      ?_, ?_, ?_⟩
    · rw [hrec.2.2.2.2.1, huD.2.2.1, hsD.1]; rfl
    · rw [hrec.2.2.2.2.2.1, huA.2.2.1, hsA.1]; rfl
    · have h1 : (m + l + 2) * (Nat.log 2 τ + 1) + (m + l + 2) * (Nat.log 2 τ + 1) +
          (m + l + 2) * (Nat.log 2 τ + 1) + (m + l + 2) * (Nat.log 2 τ + 1) =
          (4 * m + 4 * l + 8) * (Nat.log 2 τ + 1) := by
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
      rw [Nat.add_mul, Nat.one_mul]; omega

/-- **Theorem 1 (dense amortized form, `theor:compact-insert-cost1`, `main.tex:590-598`)**:
On dense Prezza B+-trees of length `≤ τ`, Algorithm 3 preserves `Valid m l` and `bitLen ≤ τ`,
realizes `insertNonNested`, and has amortized cost (including `ensureCapacity` under
`DenseCompactIntervalSet.potential`) at most
`(6 * m + 6 * l + 14) * (d + 1) * (Nat.log 2 τ + 1)`. -/
theorem insertM_amortized_spec {m l τ : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {S : DenseCompactIntervalSet} (h : Valid m l S)
    (hτD : S.depBV.bitLen ≤ τ) (hτA : S.arrBV.bitLen ≤ τ)
    {t₁ t₂ : ℕ} (ht1 : 1 ≤ t₁) (hle : t₁ ≤ t₂) (ht2 : t₂ ≤ τ) :
    Valid m l (S.insertM m l t₁ t₂).ret ∧
    (S.insertM m l t₁ t₂).ret.depBV.bitLen ≤ τ ∧
    (S.insertM m l t₁ t₂).ret.arrBV.bitLen ≤ τ ∧
    (S.insertM m l t₁ t₂).ret.intervals = insertNonNested S.intervals ⟨t₁, t₂⟩ ∧
    (S.insertM m l t₁ t₂).time + potential m l τ (S.insertM m l t₁ t₂).ret ≤
      (6 * m + 6 * l + 14) *
        (bvRemovedCount S.depBV.toBits S.arrBV.toBits t₁ t₂ + 1) * (Nat.log 2 τ + 1) +
      potential m l τ S := by
  have hlog_pos : 1 ≤ Nat.log 2 τ + 1 := by omega
  have hcorr := bvInsertPair_correct h.2.2 ht1 hle
  have hrD := DenseBVTree.rank1M_spec hm hl h.1 hτD (t₁ - 1)
  have haD := DenseBVTree.accessM_spec hm hl h.1 hτD t₁
  have hrA := DenseBVTree.rank1M_spec hm hl h.2.1 hτA (t₂ - 1)
  have haA := DenseBVTree.accessM_spec hm hl h.2.1 hτA t₂
  unfold insertM bvRemovedCount
  simp only [TimeM.ret_bind, TimeM.time_bind, hrD.1, haD.1, hrA.1, haA.1]
  by_cases hcond :
      bvRank1 S.depBV.toBits (t₁ - 1) ≥
        bvRank1 S.arrBV.toBits (t₂ - 1) + (if bvAccess S.arrBV.toBits t₂ then 1 else 0)
  · set rd := bvRank1 S.depBV.toBits (t₁ - 1)
    set bitd := if bvAccess S.depBV.toBits t₁ then 1 else 0
    set ra := bvRank1 S.arrBV.toBits (t₂ - 1)
    simp only [hcond, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
    have hsame : S.depBV.oneCount = S.arrBV.oneCount := by
      rw [← h.1.bvOneCount_toBits, ← h.2.1.bvOneCount_toBits, h.2.2.same_ones]
    have hbdD : rd + bitd ≤ S.depBV.oneCount := by
      rw [← h.1.bvOneCount_toBits]
      exact CompactIntervalSet.rank_pred_add_access_le S.depBV.toBits t₁
    have hbdA : rd + bitd ≤ S.arrBV.oneCount := by rw [← hsame]; exact hbdD
    set d := rd + bitd - ra
    set p : TimeM ℕ (DenseBVTree × DenseBVTree) :=
      if rd + bitd > ra then unsetLoopPairM ra d S.depBV S.arrBV else pure (S.depBV, S.arrBV)
    have hloop : DenseBVTree.RootValid m l p.ret.1 ∧ DenseBVTree.RootValid m l p.ret.2 ∧
        p.ret.1.bitLen = S.depBV.bitLen ∧ p.ret.2.bitLen = S.arrBV.bitLen ∧
        p.ret.1.toBits = bvUnsetLoop S.depBV.toBits ra d ∧
        p.ret.2.toBits = bvUnsetLoop S.arrBV.toBits ra d ∧
        p.time ≤ d * ((4 * m + 4 * l + 8) * (Nat.log 2 τ + 1)) := by
      by_cases hgt : rd + bitd > ra
      · simp only [p, hgt, ↓reduceIte]
        exact dense_unsetLoopPairM_spec hm hl ra d S.depBV S.arrBV h.1 h.2.1 hτD hτA
          (by omega) (by omega)
      · simp only [p, hgt, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
        have hd0 : d = 0 := by omega
        simp [hd0, bvUnsetLoop_zero, h.1, h.2.1]
    have hD₁_rv := hloop.1
    have hA₁_rv := hloop.2.1
    have hD₁_bl : p.ret.1.bitLen = S.depBV.bitLen := hloop.2.2.1
    have hA₁_bl : p.ret.2.bitLen = S.arrBV.bitLen := hloop.2.2.2.1
    have hD₁_b := hloop.2.2.2.2.1
    have hA₁_b := hloop.2.2.2.2.2.1
    have hp_t := hloop.2.2.2.2.2.2
    have hcapD := DenseBVTree.ensureCapacityM_spec (τ := τ) hm hl hD₁_rv (by omega : t₁ ≤ τ)
    have hcapA := DenseBVTree.ensureCapacityM_spec (τ := τ) hm hl hA₁_rv ht2
    have hamD := DenseBVTree.ensureCapacityM_amortized hm hl hD₁_rv (by omega) (by omega : t₁ ≤ τ)
    have hamA := DenseBVTree.ensureCapacityM_amortized hm hl hA₁_rv (by omega) ht2
    have hupdD := DenseBVTree.updateM_spec (τ := τ) hm hl hcapD.1 (by omega) ht1 (by omega) true
    have hupdA := DenseBVTree.updateM_spec (τ := τ) hm hl hcapA.1 (by omega)
      (by omega : 1 ≤ t₂) (by omega) true
    have hcond_raw : bvRank1 S.depBV.toBits (t₁ - 1) ≥
        bvRank1 S.arrBV.toBits (t₂ - 1) + (if bvAccess S.arrBV.toBits t₂ then 1 else 0) := hcond
    have hbits_eq : ((p.ret.1.ensureCapacityM m l t₁).ret.updateM t₁ true |>.ret.toBits,
        (p.ret.2.ensureCapacityM m l t₂).ret.updateM t₂ true |>.ret.toBits) =
        bvInsertPair S.depBV.toBits S.arrBV.toBits t₁ t₂ := by
      rw [bvInsertPair_of_ge hcond_raw, Prod.mk.injEq]
      exact ⟨by rw [hupdD.2.2.1, hcapD.2.1, hD₁_b], by rw [hupdA.2.2.1, hcapA.2.1, hA₁_b]⟩
    have hvalid_pair : ValidBVIntervalPair
        ((p.ret.1.ensureCapacityM m l t₁).ret.updateM t₁ true).ret.toBits
        ((p.ret.2.ensureCapacityM m l t₂).ret.updateM t₂ true).ret.toBits := by
      rw [Prod.mk.injEq] at hbits_eq
      rw [hbits_eq.1, hbits_eq.2]; exact hcorr.1
    have hinterv : bvIntervalSet
        ((p.ret.1.ensureCapacityM m l t₁).ret.updateM t₁ true).ret.toBits
        ((p.ret.2.ensureCapacityM m l t₂).ret.updateM t₂ true).ret.toBits =
        insertNonNested S.intervals ⟨t₁, t₂⟩ := by
      rw [Prod.mk.injEq] at hbits_eq
      rw [hbits_eq.1, hbits_eq.2]; exact hcorr.2
    refine ⟨⟨hupdD.1, hupdA.1, hvalid_pair⟩, by omega, by omega, hinterv, ?_⟩
    have hpotD' : DenseBVTree.capacityPotential m l τ
        ((p.ret.1.ensureCapacityM m l t₁).ret.updateM t₁ true).ret =
        DenseBVTree.capacityPotential m l τ (p.ret.1.ensureCapacityM m l t₁).ret :=
      DenseBVTree.capacityPotential_eq_of_bitLen_eq hupdD.2.1
    have hpotA' : DenseBVTree.capacityPotential m l τ
        ((p.ret.2.ensureCapacityM m l t₂).ret.updateM t₂ true).ret =
        DenseBVTree.capacityPotential m l τ (p.ret.2.ensureCapacityM m l t₂).ret :=
      DenseBVTree.capacityPotential_eq_of_bitLen_eq hupdA.2.1
    have hpotD0 : DenseBVTree.capacityPotential m l τ p.ret.1 =
        DenseBVTree.capacityPotential m l τ S.depBV :=
      DenseBVTree.capacityPotential_eq_of_bitLen_eq hD₁_bl
    have hpotA0 : DenseBVTree.capacityPotential m l τ p.ret.2 =
        DenseBVTree.capacityPotential m l τ S.arrBV :=
      DenseBVTree.capacityPotential_eq_of_bitLen_eq hA₁_bl
    unfold potential
    rw [hpotD', hpotA', ← hpotD0, ← hpotA0]
    have h2_le : 2 ≤ 2 * (Nat.log 2 τ + 1) := by omega
    have hfixed : 6 * ((m + l + 2) * (Nat.log 2 τ + 1)) + 2 * (Nat.log 2 τ + 1) =
        (6 * m + 6 * l + 14) * (Nat.log 2 τ + 1) := by
      rw [← Nat.mul_assoc, ← Nat.add_mul]; congr 1; omega
    have hloop_le : d * ((4 * m + 4 * l + 8) * (Nat.log 2 τ + 1)) ≤
        d * ((6 * m + 6 * l + 14) * (Nat.log 2 τ + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have hmul_rhs : (6 * m + 6 * l + 14) * (d + 1) * (Nat.log 2 τ + 1) =
        d * ((6 * m + 6 * l + 14) * (Nat.log 2 τ + 1)) +
        (6 * m + 6 * l + 14) * (Nat.log 2 τ + 1) := by ring
    omega
  · simp only [hcond, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
    have hsk := CompactIntervalSet.bvInsert_skip_eq h.2.2 hcond
    refine ⟨h, hτD, hτA, hsk.2, ?_⟩
    · have hsum : 4 * ((m + l + 2) * (Nat.log 2 τ + 1)) ≤
          (6 * m + 6 * l + 14) * (0 + 1) * (Nat.log 2 τ + 1) := by
        rw [← Nat.mul_assoc, Nat.zero_add, Nat.mul_one]
        exact Nat.mul_le_mul_right _ (by omega)
      omega

end DenseCompactIntervalSet

/-! ### Concrete Non-Vacuity Witnesses: Figures 3 and 4 (`main.tex:482-489, 538-548`) -/

/-- **Figure 3 witness** (`fig:2bitvectors-example`, `main.tex:482-489`): non-nested set
`{[1, 4], [3, 6]}` represented by `D = [1, 0, 1]` and `A = [0, 0, 0, 1, 0, 1]`, checking
`Valid 4 4`, `findPrevM`, and `findNextM`. -/
theorem figure3_witness :
    let S : CompactIntervalSet := ⟨SparseBVTree.leaf 6 [1, 3], SparseBVTree.leaf 6 [4, 6]⟩
    CompactIntervalSet.Valid 4 4 S ∧
    S.intervals = {⟨1, 4⟩, ⟨3, 6⟩} ∧
    (S.findPrevM 5).ret = some ⟨1, 4⟩ ∧
    (S.findPrevM 6).ret = some ⟨3, 6⟩ ∧
    (S.findPrevM 3).ret = none ∧
    (S.findNextM 2).ret = some ⟨3, 6⟩ ∧
    (S.findNextM 1).ret = some ⟨1, 4⟩ ∧
    (S.findNextM 4).ret = none := by
  dsimp only
  have hV : CompactIntervalSet.Valid 4 4
      ⟨SparseBVTree.leaf 6 [1, 3], SparseBVTree.leaf 6 [4, 6]⟩ := by
    refine ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
      ⟨by decide, fun j hj1 hj2 => ?_⟩⟩
    have hcnt : bvOneCount (SparseBVTree.leaf 6 [1, 3]).toBits = 2 := by decide
    have hj_le : j ≤ 2 := by rw [← hcnt]; exact hj2
    interval_cases j <;> decide
  have hS : (⟨SparseBVTree.leaf 6 [1, 3], SparseBVTree.leaf 6 [4, 6]⟩ :
      CompactIntervalSet).intervals = {⟨1, 4⟩, ⟨3, 6⟩} := by
    ext I
    simp only [CompactIntervalSet.intervals, mem_bvIntervalSet_iff, Finset.mem_insert,
      Finset.mem_singleton]
    have hcnt : bvOneCount (SparseBVTree.leaf 6 [1, 3]).toBits = 2 := by decide
    rw [hcnt]
    constructor
    · rintro ⟨j, hj1, hj2, rfl⟩
      interval_cases j
      · left; exact TimeInterval.ext (by decide) (by decide)
      · right; exact TimeInterval.ext (by decide) (by decide)
    · rintro (rfl | rfl)
      · exact ⟨1, by omega, by omega, TimeInterval.ext (by decide) (by decide)⟩
      · exact ⟨2, by omega, by omega, TimeInterval.ext (by decide) (by decide)⟩
  have hcard2 : ({⟨1, 4⟩, ⟨3, 6⟩} : Finset TimeInterval).card ≤ 6 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have hfP5 := (CompactIntervalSet.findPrevM_spec (m := 4) (l := 4) (τ := 6)
    (by omega) (by omega) hV (by rw [hS]; exact hcard2) 5).1
  have hfP6 := (CompactIntervalSet.findPrevM_spec (m := 4) (l := 4) (τ := 6)
    (by omega) (by omega) hV (by rw [hS]; exact hcard2) 6).1
  have hfP3 := (CompactIntervalSet.findPrevM_spec (m := 4) (l := 4) (τ := 6)
    (by omega) (by omega) hV (by rw [hS]; exact hcard2) 3).1
  have hfN2 := (CompactIntervalSet.findNextM_spec (m := 4) (l := 4) (τ := 6)
    (by omega) (by omega) hV (by rw [hS]; exact hcard2) 2).1
  have hfN1 := (CompactIntervalSet.findNextM_spec (m := 4) (l := 4) (τ := 6)
    (by omega) (by omega) hV (by rw [hS]; exact hcard2) 1).1
  have hfN4 := (CompactIntervalSet.findNextM_spec (m := 4) (l := 4) (τ := 6)
    (by omega) (by omega) hV (by rw [hS]; exact hcard2) 4).1
  refine ⟨hV, hS, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfP5, bvFindPrev_of_rank_ne_zero (by decide)]
    exact congrArg some (TimeInterval.ext (by decide) (by decide))
  · rw [hfP6, bvFindPrev_of_rank_ne_zero (by decide)]
    exact congrArg some (TimeInterval.ext (by decide) (by decide))
  · rw [hfP3]; decide
  · rw [hfN2, bvFindNext_of_rank_ne (by decide)]
    exact congrArg some (TimeInterval.ext (by decide) (by decide))
  · rw [hfN1, bvFindNext_of_rank_ne (by decide)]
    exact congrArg some (TimeInterval.ext (by decide) (by decide))
  · rw [hfN4]; decide

/-- **Figure 4 witness** (`fig:2bitvectors-insertion`, `main.tex:538-548`): executes the exact
4-step insertion sequence `[2, 6]`, `[1, 6]` (skipped), `[1, 5]`, `[3, 4]` (removes both `[1, 5]`
and `[2, 6]`) via `insertFastM` and proves exact interval states, `Valid 4 4`, and full agreement
with `insertNaiveM`. -/
theorem figure4_witness :
    let S₀ := CompactIntervalSet.empty
    let S₁ := (S₀.insertFastM 4 4 2 6).ret
    let S₂ := (S₁.insertFastM 4 4 1 6).ret
    let S₃ := (S₂.insertFastM 4 4 1 5).ret
    let S₄ := (S₃.insertFastM 4 4 3 4).ret
    CompactIntervalSet.Valid 4 4 S₄ ∧
    S₁.intervals = {⟨2, 6⟩} ∧
    S₂.intervals = {⟨2, 6⟩} ∧
    S₃.intervals = {⟨1, 5⟩, ⟨2, 6⟩} ∧
    S₄.intervals = {⟨3, 4⟩} ∧
    bvRemovedCount S₃.depBV.toBits S₃.arrBV.toBits 3 4 = 2 ∧
    (S₃.insertFastM 4 4 3 4).ret.intervals = (S₃.insertNaiveM 4 4 3 4).ret.intervals := by
  dsimp only
  have hV0 : CompactIntervalSet.Valid 4 4 CompactIntervalSet.empty :=
    CompactIntervalSet.valid_empty 4 4
  have h0_card : CompactIntervalSet.empty.intervals.card ≤ 6 := by
    rw [CompactIntervalSet.intervals_empty]; exact Nat.zero_le _
  have h1 := CompactIntervalSet.insertFastM_spec (m := 4) (l := 4) (τ := 6) (t₁ := 2) (t₂ := 6)
    (by omega) (by omega) hV0 h0_card (by omega) (by omega)
  have hS1_int : (CompactIntervalSet.empty.insertFastM 4 4 2 6).ret.intervals = {⟨2, 6⟩} := by
    rw [h1.2.1, CompactIntervalSet.intervals_empty, insertNonNested_empty]
  have h1_card : (CompactIntervalSet.empty.insertFastM 4 4 2 6).ret.intervals.card ≤ 6 := by
    rw [hS1_int]; simp
  have h2 := CompactIntervalSet.insertFastM_spec (m := 4) (l := 4) (τ := 6) (t₁ := 1) (t₂ := 6)
    (by omega) (by omega) h1.1 h1_card (by omega) (by omega)
  have hS2_int :
      ((CompactIntervalSet.empty.insertFastM 4 4 2 6).ret.insertFastM 4 4 1 6).ret.intervals =
      {⟨2, 6⟩} := by
    rw [h2.2.1, hS1_int]
    have hex : ∃ I ∈ ({⟨2, 6⟩} : Finset TimeInterval), I.SubInterval ⟨1, 6⟩ :=
      ⟨⟨2, 6⟩, Finset.mem_singleton_self _, by simp [TimeInterval.subInterval_iff]⟩
    exact insertNonNested_of_exists hex
  have h2_card :
      ((CompactIntervalSet.empty.insertFastM 4 4 2 6).ret.insertFastM 4 4 1 6).ret.intervals.card ≤
      6 := by
    rw [hS2_int]; simp
  have h3 := CompactIntervalSet.insertFastM_spec (m := 4) (l := 4) (τ := 6) (t₁ := 1) (t₂ := 5)
    (by omega) (by omega) h2.1 h2_card (by omega) (by omega)
  have hS3_int :
      (((CompactIntervalSet.empty.insertFastM 4 4 2 6).ret.insertFastM 4 4 1 6).ret.insertFastM
        4 4 1 5).ret.intervals = {⟨1, 5⟩, ⟨2, 6⟩} := by
    rw [h3.2.1, hS2_int]
    have hno : ¬ ∃ I ∈ ({⟨2, 6⟩} : Finset TimeInterval), I.SubInterval ⟨1, 5⟩ := by
      simp [TimeInterval.subInterval_iff]
    rw [insertNonNested_of_not_exists hno]
    ext I
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨rfl, _⟩) <;> simp
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, by simp [TimeInterval.subInterval_iff]⟩
  have h3_card :
      (((CompactIntervalSet.empty.insertFastM 4 4 2 6).ret.insertFastM 4 4 1 6).ret.insertFastM
        4 4 1 5).ret.intervals.card ≤ 6 := by
    rw [hS3_int]; exact (Finset.card_insert_le _ _).trans (by simp)
  have h4 := CompactIntervalSet.insertFastM_spec (m := 4) (l := 4) (τ := 6) (t₁ := 3) (t₂ := 4)
    (by omega) (by omega) h3.1 h3_card (by omega) (by omega)
  have hS4_int :
      ((((CompactIntervalSet.empty.insertFastM 4 4 2 6).ret.insertFastM 4 4 1 6).ret.insertFastM
        4 4 1 5).ret.insertFastM 4 4 3 4).ret.intervals = {⟨3, 4⟩} := by
    rw [h4.2.1, hS3_int]
    have hno : ¬ ∃ I ∈ ({⟨1, 5⟩, ⟨2, 6⟩} : Finset TimeInterval), I.SubInterval ⟨3, 4⟩ := by
      simp [TimeInterval.subInterval_iff]
    rw [insertNonNested_of_not_exists hno]
    ext I
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨rfl | rfl, hnot⟩)
      · rfl
      · exact absurd (by simp [TimeInterval.subInterval_iff]) hnot
      · exact absurd (by simp [TimeInterval.subInterval_iff]) hnot
    · rintro rfl; exact Or.inl rfl
  have hrem : bvRemovedCount
      ((((CompactIntervalSet.empty.insertFastM 4 4 2 6).ret.insertFastM 4 4 1 6).ret.insertFastM
        4 4 1 5).ret.depBV.toBits)
      ((((CompactIntervalSet.empty.insertFastM 4 4 2 6).ret.insertFastM 4 4 1 6).ret.insertFastM
        4 4 1 5).ret.arrBV.toBits) 3 4 = 2 := by
    rw [bvRemovedCount_eq_card h3.1.2.2 3 4]
    have hset : bvIntervalSet
        ((((CompactIntervalSet.empty.insertFastM 4 4 2 6).ret.insertFastM 4 4 1 6).ret.insertFastM
          4 4 1 5).ret.depBV.toBits)
        ((((CompactIntervalSet.empty.insertFastM 4 4 2 6).ret.insertFastM 4 4 1 6).ret.insertFastM
          4 4 1 5).ret.arrBV.toBits) = {⟨1, 5⟩, ⟨2, 6⟩} := hS3_int
    rw [hset]
    have hno : ¬ ∃ I ∈ ({⟨1, 5⟩, ⟨2, 6⟩} : Finset TimeInterval), I.SubInterval ⟨3, 4⟩ := by
      simp [TimeInterval.subInterval_iff]
    simp only [hno, ↓reduceIte]
    have hflt : ({⟨1, 5⟩, ⟨2, 6⟩} : Finset TimeInterval).filter
        (fun I => TimeInterval.SubInterval ⟨3, 4⟩ I) = {⟨1, 5⟩, ⟨2, 6⟩} := by
      ext I; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun hx => hx.1
      · rintro (rfl | rfl) <;> refine ⟨by simp, by simp [TimeInterval.subInterval_iff]⟩
    rw [hflt, Finset.card_pair]
    intro heq; have := congrArg TimeInterval.dep heq; simp at this
  have hagree := (CompactIntervalSet.insertFastM_eq_insertNaiveM_intervals (m := 4) (l := 4)
    (τ := 6) (t₁ := 3) (t₂ := 4) (by omega) (by omega) h3.1 h3_card (by omega) (by omega)).1
  exact ⟨h4.1, hS1_int, hS2_int, hS3_int, hS4_int, hrem, hagree⟩

end Papers.arxiv_2308_11734
