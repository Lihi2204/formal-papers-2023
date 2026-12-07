/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Yulle G. F. Borges,
   Rafael C. S. Schouery, "Fast Neighborhood Search Heuristics for the Colored Bin Packing
   Problem", arXiv:2310.04471 (v2), https://arxiv.org/abs/2310.04471. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.AlternatingColorPerm
public import PaperLib.Optimization.Combinatorial.ColoredBinPacking
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Sort
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# CBPP Notations, Lemma 1, and Lexicographic Objective Function `H`

Core formalization of Sections 2, 3, and 6.1 of da Silva, Borges, and Schouery,
*Fast Neighborhood Search Heuristics for the Colored Bin Packing Problem* (`arXiv:2310.04471v2`):

1. **Exponential pattern count (Section 2)**: witness showing `inst.patternFinset` has cardinality
   `2 ^ n` on an `n`-item distinct-color unit-weight instance, so the pattern set cannot be
   polynomially bounded in `n`.
2. **Paper notations and Lemma 1 (Section 3)**: `binOf` (`B(i)`), `binIdxOf`, residual-vector
   entries, tight colors, and `cbpp_lemma1` unifying color-alternating permutations (`π`),
   most-frequent color bounds `|B_r^g| ≤ |B_r^o| + 1`, and unique tight color characterization.
3. **Two-level lexicographic objective `H` (Section 6.1)**: `resVec` (residual capacities sorted
   in non-decreasing order), `objH : ℕ ×ₗ List ℝ`, multiset cancellation equivalence
   `lex_mergeSort_append_iff`, and exact pair/triple residual-replacement comparison lemmas used
   across neighborhood reductions and Lemma 2.

## Main declarations

- `Papers.arxiv_2310_04471.exponential_pattern_count`
- `Papers.arxiv_2310_04471.binOf`, `Papers.arxiv_2310_04471.binIdxOf`
- `Papers.arxiv_2310_04471.cbpp_lemma1`
- `Papers.arxiv_2310_04471.resVec`, `Papers.arxiv_2310_04471.objH`
- `Papers.arxiv_2310_04471.lex_mergeSort_append_iff`,
  `Papers.arxiv_2310_04471.lex_mergeSort_pair_iff_of_sum_eq`,
  `Papers.arxiv_2310_04471.lex_mergeSort_pair_lt_of_min_lt`

## Source correspondence

- `sn-article.tex:100-111` (Section 2): `Optimization.CBPPInstance`, `Optimization.CBPPPacking`,
  `exponential_pattern_count`, and KGG correspondence via
  `Optimization.CBPPPacking.toKggIntegralSol`.
- `sn-article.tex:112-123` (Section 3, Lemma 1): `binOf`, `binIdxOf`, `cbpp_lemma1`.
- `sn-article.tex:298-306` (Section 6.1, objective `H`): `resVec`, `objH`,
  `lex_mergeSort_append_iff`, `lex_mergeSort_pair_iff_of_sum_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04471

open Optimization

section Section2

/-- An explicit `n`-item CBPP instance with unit weights, capacity `n` (for `n ≥ 1`), and
pairwise distinct colors `c i = i.1` in which every subset of items is a valid pattern, so
`|𝒫| = 2 ^ n` (witnessing that `|𝒫|` is not polynomially bounded in `n`). -/
theorem exponential_pattern_count (n : ℕ) (hn : 1 ≤ n) :
    let inst : CBPPInstance (Fin n) ℕ :=
      { capacity := (n : ℝ)
        hcap := by exact_mod_cast hn
        weight := fun _ ↦ 1
        hweight_pos := fun _ ↦ by norm_num
        hweight_le := fun _ ↦ by exact_mod_cast hn
        color := fun i ↦ i.1 }
    inst.patternFinset.card = 2 ^ n := by
  dsimp only
  let inst : CBPPInstance (Fin n) ℕ :=
    { capacity := (n : ℝ)
      hcap := by exact_mod_cast hn
      weight := fun _ ↦ 1
      hweight_pos := fun _ ↦ by norm_num
      hweight_le := fun _ ↦ by exact_mod_cast hn
      color := fun i ↦ i.1 }
  have hall : inst.patternFinset = (Finset.univ : Finset (Fin n)).powerset := by
    ext B
    rw [CBPPInstance.mem_patternFinset, CBPPInstance.isPattern_iff, Finset.mem_powerset]
    refine ⟨fun _ ↦ Finset.subset_univ B, fun _ ↦ ⟨?_, ?_⟩⟩
    · have hsum : (∑ _i ∈ B, inst.weight _i) = (B.card : ℝ) := by simp [inst]
      rw [hsum]
      have hcard : B.card ≤ n := by
        simpa using Finset.card_le_univ B
      change (B.card : ℝ) ≤ (n : ℝ)
      exact_mod_cast hcard
    · rw [Finset.hasNonAdjColorPerm_iff]
      intro g
      have hle1 : (B.filter fun i ↦ inst.color i = g).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [Finset.mem_filter, inst] at ha hb
        exact Fin.ext (ha.2.trans hb.2.symm)
      have hsub : (B.filter fun i ↦ inst.color i = g).card ≤ B.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      omega
  rw [hall, Finset.card_powerset, Finset.card_fin]

end Section2

section Section3Notations

variable {ι κ : Type*} [Fintype ι] {inst : CBPPInstance ι κ}

/-- The unique bin `B(i)` containing item `i` in a feasible CBPP packing `S`. -/
@[expose] noncomputable def binOf (S : CBPPPacking inst) (i : ι) : Finset ι :=
  Classical.choose (S.cover i)

/-- `binOf S i` belongs to `S.bins`. -/
@[simp]
theorem binOf_mem_bins (S : CBPPPacking inst) (i : ι) : binOf S i ∈ S.bins :=
  (Classical.choose_spec (S.cover i)).1

/-- Item `i` belongs to `binOf S i`. -/
@[simp]
theorem mem_binOf (S : CBPPPacking inst) (i : ι) : i ∈ binOf S i :=
  (Classical.choose_spec (S.cover i)).2

/-- Any bin `B ∈ S.bins` containing `i` equals `binOf S i`. -/
theorem eq_binOf_of_mem {S : CBPPPacking inst} {B : Finset ι} {i : ι}
    (hB : B ∈ S.bins) (hi : i ∈ B) : B = binOf S i :=
  S.eq_of_mem_bins hB (binOf_mem_bins S i) hi (mem_binOf S i)

/-- Two items lie in the same bin iff their `binOf` bins coincide. -/
theorem binOf_eq_binOf_iff (S : CBPPPacking inst) (i j : ι) :
    binOf S i = binOf S j ↔ i ∈ binOf S j :=
  ⟨fun h ↦ h ▸ mem_binOf S i, fun h ↦ (eq_binOf_of_mem (binOf_mem_bins S j) h).symm⟩

/-- Zero-based index of `binOf S i` in `S.bins`. -/
@[expose] noncomputable def binIdxOf (S : CBPPPacking inst) (i : ι) : ℕ := by
  classical exact S.bins.idxOf (binOf S i)

/-- Definitional formula for `binIdxOf`. -/
theorem binIdxOf_def (S : CBPPPacking inst) (i : ι) :
    binIdxOf S i = (by classical exact S.bins.idxOf (binOf S i)) :=
  rfl

/-- `binIdxOf S i` is strictly less than `S.bins.length`. -/
theorem binIdxOf_lt (S : CBPPPacking inst) (i : ι) : binIdxOf S i < S.bins.length := by
  classical
  rw [binIdxOf_def]
  convert List.idxOf_lt_length_of_mem (binOf_mem_bins S i)

/-- Retrieving the bin at `binIdxOf S i` yields `binOf S i`. -/
@[simp]
theorem getElem_binIdxOf (S : CBPPPacking inst) (i : ι) :
    S.bins[binIdxOf S i]'(binIdxOf_lt S i) = binOf S i := by
  classical
  change S.bins[S.bins.idxOf (binOf S i)]'(List.idxOf_lt_length_of_mem (binOf_mem_bins S i)) = _
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (binOf_mem_bins S i))

/-- Because bins are duplicate-free, two items have equal `binIdxOf` iff they share a bin. -/
theorem binIdxOf_eq_iff (S : CBPPPacking inst) (i j : ι) :
    binIdxOf S i = binIdxOf S j ↔ binOf S i = binOf S j := by
  constructor
  · intro heq
    have h1 := getElem_binIdxOf S i
    have h2 := getElem_binIdxOf S j
    rw [← h1, ← h2]
    congr 1
  · intro heq
    classical
    rw [binIdxOf_def, binIdxOf_def]
    convert congrArg S.bins.idxOf heq

end Section3Notations

section Lemma1

variable {ι κ : Type*}

/-- **Lemma 1 (Section 3)**: Let `B` be a subset of items and let `g` be a most frequent color
of `B`. Let `Bg` and `Bo` be the subsets of items in `B` with color `g` and with color distinct
from `g`. Then:
1. There exists a non-adjacent coloring permutation `π : ↥B ≃ Fin B.card` iff
   `Bg.card ≤ Bo.card + 1`.
2. If `Bg.card = Bo.card + 1`, then `B.tightColor c = some g`, `g` is the unique color satisfying
   `2 * |B^h| = |B| + 1`, and inserting any `x ∉ B` of color `g` breaks color feasibility. -/
theorem cbpp_lemma1 [DecidableEq ι] (B : Finset ι) (c : ι → κ) [DecidableEq κ] {g : κ}
    (hmax : ∀ h : κ, (B.filter fun i ↦ c i = h).card ≤ (B.filter fun i ↦ c i = g).card) :
    let Bg := B.filter fun i ↦ c i = g
    let Bo := B.filter fun i ↦ c i ≠ g
    ((∃ π : ↥B ≃ Fin B.card, ∀ i j : ↥B, c i.1 = c j.1 → (π i).1 ≠ (π j).1 + 1) ↔
      Bg.card ≤ Bo.card + 1) ∧
    (Bg.card = Bo.card + 1 →
      B.tightColor c = some g ∧
      (∀ h : κ, 2 * (B.filter fun i ↦ c i = h).card = B.card + 1 → h = g) ∧
      (∀ x : ι, x ∉ B → c x = g → ¬ (insert x B).HasNonAdjColorPerm c)) := by
  classical
  dsimp only
  constructor
  · rw [← Finset.hasNonAdjColorPerm_iff_exists_equiv, Finset.hasNonAdjColorPerm_iff_of_maxFreq hmax]
  · intro heq
    have htight : B.tightColor c = some g := Finset.tightColor_eq_some_of_card_eq heq
    have hpermB : B.HasNonAdjColorPerm c := by
      rw [Finset.hasNonAdjColorPerm_iff_of_maxFreq hmax]
      omega
    refine ⟨htight, fun h hh ↦ ?_, fun x hx hcx hins ↦ ?_⟩
    · exact Finset.tightColor_unique hh (Finset.tightColor_eq_some_iff.mp htight)
    · have hne := (Finset.hasNonAdjColorPerm_insert_iff hpermB hx).mp hins
      exact hne (hcx ▸ htight)

end Lemma1

section SortedLexOrder

private lemma sortedLE_head_le_mem {α : Type*} [LinearOrder α] {a : α} {t : List α}
    (hs : (a :: t).SortedLE) : ∀ y ∈ a :: t, a ≤ y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hyt
  · exact le_rfl
  · exact (List.sortedLE_cons.mp hs).1 y hyt

private lemma sortedLE_tail {α : Type*} [LinearOrder α] {a : α} {t : List α}
    (hs : (a :: t).SortedLE) : t.SortedLE :=
  (List.sortedLE_cons.mp hs).2

private lemma countP_eq_zero_of_lt {α : Type*} [LinearOrder α] {a : α} {t : List α}
    (hs : (a :: t).SortedLE) {y : α} (hy : y < a) :
    (a :: t).countP (fun x ↦ by classical exact decide (x = y)) = 0 := by
  classical
  rw [List.countP_eq_zero]
  intro x hx
  simp only [decide_eq_true_eq]
  intro hxy
  subst hxy
  exact not_lt_of_ge (sortedLE_head_le_mem hs x hx) hy

private lemma countP_pos_head {α : Type*} [LinearOrder α] (a : α) (t : List α) :
    0 < (a :: t).countP (fun x ↦ by classical exact decide (x = a)) := by
  classical
  rw [List.countP_cons]
  simp

private lemma sortedLE_lex_iff_exists_countP {α : Type*} [LinearOrder α] :
    ∀ {L₁ L₂ : List α}, L₁.SortedLE → L₂.SortedLE → L₁.length = L₂.length →
      (List.Lex (· < ·) L₁ L₂ ↔
        ∃ v : α,
          L₂.countP (fun x ↦ by classical exact decide (x = v)) <
            L₁.countP (fun x ↦ by classical exact decide (x = v)) ∧
          ∀ y < v,
            L₁.countP (fun x ↦ by classical exact decide (x = y)) =
              L₂.countP (fun x ↦ by classical exact decide (x = y)))
  | [], [], _, _, _ => by
    constructor
    · intro h; cases h
    · rintro ⟨_, hlt, _⟩; simp at hlt
  | [], _ :: _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, hlen => by simp at hlen
  | a :: t₁, b :: t₂, hs₁, hs₂, hlen => by
    classical
    have hlen' : t₁.length = t₂.length := Nat.succ.inj hlen
    rcases lt_trichotomy a b with hab | rfl | hba
    · constructor
      · intro _
        refine ⟨a, ?_, fun y hy ↦ ?_⟩
        · have hzero : (b :: t₂).countP (fun x ↦ decide (x = a)) = 0 :=
            countP_eq_zero_of_lt hs₂ hab
          have hpos : 0 < (a :: t₁).countP (fun x ↦ decide (x = a)) := countP_pos_head a t₁
          simp [hzero]
        · exact (countP_eq_zero_of_lt hs₁ hy).trans
            (countP_eq_zero_of_lt hs₂ (lt_trans hy hab)).symm
      · intro _
        exact List.Lex.rel hab
    · have ih := sortedLE_lex_iff_exists_countP (sortedLE_tail hs₁) (sortedLE_tail hs₂) hlen'
      rw [List.lex_cons_iff, ih]
      refine exists_congr fun v ↦ ?_
      have hcount_eq : ∀ y : α,
          ((a :: t₁).countP (fun x ↦ by classical exact decide (x = y)) =
            (a :: t₂).countP (fun x ↦ by classical exact decide (x = y))) ↔
          (t₁.countP (fun x ↦ by classical exact decide (x = y)) =
            t₂.countP (fun x ↦ by classical exact decide (x = y))) := by
        intro y
        simp only [List.countP_cons]
        split_ifs <;> omega
      have hcount_lt :
          ((a :: t₂).countP (fun x ↦ by classical exact decide (x = v)) <
            (a :: t₁).countP (fun x ↦ by classical exact decide (x = v))) ↔
          (t₂.countP (fun x ↦ by classical exact decide (x = v)) <
            t₁.countP (fun x ↦ by classical exact decide (x = v))) := by
        simp only [List.countP_cons]
        split_ifs <;> omega
      constructor
      · rintro ⟨hlt, heq⟩
        exact ⟨hcount_lt.mpr hlt, fun y hy ↦ (hcount_eq y).mpr (heq y hy)⟩
      · rintro ⟨hlt, heq⟩
        exact ⟨hcount_lt.mp hlt, fun y hy ↦ (hcount_eq y).mp (heq y hy)⟩
    · constructor
      · intro hlex
        cases hlex with
        | rel hlt => exact False.elim (lt_asymm hba hlt)
        | cons _ => exact False.elim (ne_of_gt hba rfl)
      · rintro ⟨v, hlt, heq⟩
        have hvb : v ≤ b := by
          by_contra hltb
          have hbv : b < v := lt_of_not_ge hltb
          have hcb := heq b hbv
          have hzero : (a :: t₁).countP (fun x ↦ decide (x = b)) = 0 :=
            countP_eq_zero_of_lt hs₁ hba
          have hpos : 0 < (b :: t₂).countP (fun x ↦ decide (x = b)) := countP_pos_head b t₂
          have heq1 : (a :: t₁).countP (fun x ↦ decide (x = b)) =
              (b :: t₂).countP (fun x ↦ decide (x = b)) := by convert hcb
          omega
        have hva : v < a := lt_of_le_of_lt hvb hba
        have hzero : (a :: t₁).countP (fun x ↦ decide (x = v)) = 0 :=
          countP_eq_zero_of_lt hs₁ hva
        have hz : (a :: t₁).countP (fun x ↦ by classical exact decide (x = v)) = 0 := by
          convert hzero
        omega

/-- Exact multiset-cancellation equivalence for lexicographic comparison of sorted lists:
appending a common list `C` before sorting preserves lexicographic strict inequality iff
`M₁` and `M₂` have the same length. -/
theorem lex_mergeSort_append_iff {α : Type*} [LinearOrder α]
    {M₁ M₂ C : List α} (hlen : M₁.length = M₂.length) :
    List.Lex (· < ·) ((M₁ ++ C).mergeSort (· ≤ ·)) ((M₂ ++ C).mergeSort (· ≤ ·)) ↔
      List.Lex (· < ·) (M₁.mergeSort (· ≤ ·)) (M₂.mergeSort (· ≤ ·)) := by
  classical
  have hs1 : ((M₁ ++ C).mergeSort (· ≤ ·)).SortedLE := List.sortedLE_mergeSort
  have hs2 : ((M₂ ++ C).mergeSort (· ≤ ·)).SortedLE := List.sortedLE_mergeSort
  have hm1 : (M₁.mergeSort (· ≤ ·)).SortedLE := List.sortedLE_mergeSort
  have hm2 : (M₂.mergeSort (· ≤ ·)).SortedLE := List.sortedLE_mergeSort
  have hp1 : ((M₁ ++ C).mergeSort (· ≤ ·)).Perm (M₁ ++ C) := List.mergeSort_perm _ _
  have hp2 : ((M₂ ++ C).mergeSort (· ≤ ·)).Perm (M₂ ++ C) := List.mergeSort_perm _ _
  have hpm1 : (M₁.mergeSort (· ≤ ·)).Perm M₁ := List.mergeSort_perm _ _
  have hpm2 : (M₂.mergeSort (· ≤ ·)).Perm M₂ := List.mergeSort_perm _ _
  have hlen12 : ((M₁ ++ C).mergeSort (· ≤ ·)).length = ((M₂ ++ C).mergeSort (· ≤ ·)).length := by
    rw [hp1.length_eq, hp2.length_eq, List.length_append, List.length_append, hlen]
  have hlenm : (M₁.mergeSort (· ≤ ·)).length = (M₂.mergeSort (· ≤ ·)).length := by
    rw [hpm1.length_eq, hpm2.length_eq, hlen]
  rw [sortedLE_lex_iff_exists_countP hs1 hs2 hlen12,
    sortedLE_lex_iff_exists_countP hm1 hm2 hlenm]
  refine exists_congr fun v ↦ ?_
  have hcnt : ∀ (L M : List α) (y : α), L.Perm (M ++ C) →
      L.countP (fun x ↦ decide (x = y)) =
        M.countP (fun x ↦ decide (x = y)) + C.countP (fun x ↦ decide (x = y)) := by
    intro L M y hperm
    rw [hperm.countP_eq, List.countP_append]
  have hcntm : ∀ (L M : List α) (y : α), L.Perm M →
      L.countP (fun x ↦ decide (x = y)) = M.countP (fun x ↦ decide (x = y)) :=
    fun _ _ _ h ↦ h.countP_eq _
  have hc1 := hcnt ((M₁ ++ C).mergeSort (· ≤ ·)) M₁ v hp1
  have hc2 := hcnt ((M₂ ++ C).mergeSort (· ≤ ·)) M₂ v hp2
  have hm1v := hcntm (M₁.mergeSort (· ≤ ·)) M₁ v hpm1
  have hm2v := hcntm (M₂.mergeSort (· ≤ ·)) M₂ v hpm2
  have heq_lt : (∀ y < v,
      ((M₁ ++ C).mergeSort (· ≤ ·)).countP (fun x ↦ by classical exact decide (x = y)) =
      ((M₂ ++ C).mergeSort (· ≤ ·)).countP (fun x ↦ by classical exact decide (x = y))) ↔
      (∀ y < v,
        (M₁.mergeSort (· ≤ ·)).countP (fun x ↦ by classical exact decide (x = y)) =
        (M₂.mergeSort (· ≤ ·)).countP (fun x ↦ by classical exact decide (x = y))) := by
    refine forall₂_congr fun y _ ↦ ?_
    have hy1 := hcnt ((M₁ ++ C).mergeSort (· ≤ ·)) M₁ y hp1
    have hy2 := hcnt ((M₂ ++ C).mergeSort (· ≤ ·)) M₂ y hp2
    have hmy1 := hcntm (M₁.mergeSort (· ≤ ·)) M₁ y hpm1
    have hmy2 := hcntm (M₂.mergeSort (· ≤ ·)) M₂ y hpm2
    constructor <;> intro h <;> convert h using 0 <;> omega
  constructor
  · rintro ⟨hlt, heq⟩
    refine ⟨?_, heq_lt.mp heq⟩
    convert hlt using 0
    omega
  · rintro ⟨hlt, heq⟩
    refine ⟨?_, heq_lt.mpr heq⟩
    convert hlt using 0
    omega

/-- Any permutation preserving `SortedLE` equals `mergeSort (· ≤ ·)`. -/
theorem sortedLE_eq_mergeSort_of_perm {α : Type*} [LinearOrder α] {L M : List α}
    (hs : L.SortedLE) (hp : L.Perm M) : L = M.mergeSort (· ≤ ·) := by
  have hpm : (M.mergeSort (· ≤ ·)).Perm M := List.mergeSort_perm _ _
  have hpp : L.Perm (M.mergeSort (· ≤ ·)) := hp.trans hpm.symm
  exact hpp.eq_of_pairwise' (List.sortedLE_iff_pairwise.mp hs)
    (List.sortedLE_iff_pairwise.mp List.sortedLE_mergeSort)

/-- Two-permutation multiset replacement cancellation theorem for sorted lists. -/
theorem lex_lt_iff_of_perm_append {α : Type*} [LinearOrder α]
    {L₁ L₂ M₁ M₂ C : List α} (hL₁ : L₁.Perm (M₁ ++ C)) (hL₂ : L₂.Perm (M₂ ++ C))
    (hs₁ : L₁.SortedLE) (hs₂ : L₂.SortedLE) (hlen : M₁.length = M₂.length) :
    List.Lex (· < ·) L₁ L₂ ↔
      List.Lex (· < ·) (M₁.mergeSort (· ≤ ·)) (M₂.mergeSort (· ≤ ·)) := by
  rw [sortedLE_eq_mergeSort_of_perm hs₁ hL₁, sortedLE_eq_mergeSort_of_perm hs₂ hL₂]
  exact lex_mergeSort_append_iff hlen

/-- Exact two-element `mergeSort` formula: `[a, b].mergeSort (· ≤ ·) = [min a b, max a b]`. -/
theorem mergeSort_pair_eq {α : Type*} [LinearOrder α] (a b : α) :
    [a, b].mergeSort (· ≤ ·) = [min a b, max a b] := by
  have hmin : ([min a b, max a b] : List α).SortedLE := by
    rw [List.sortedLE_cons]
    exact ⟨fun y hy ↦ by simp only [List.mem_singleton] at hy; subst hy; exact min_le_max,
      List.sortedLE_iff_pairwise.mpr (List.pairwise_singleton _ _)⟩
  have hperm : ([min a b, max a b] : List α).Perm [a, b] := by
    by_cases hab : a ≤ b
    · simp [min_eq_left hab, max_eq_right hab]
    · have hba : b ≤ a := le_of_not_ge hab
      simp only [min_eq_right hba, max_eq_left hba]
      exact List.Perm.swap a b []
  exact (sortedLE_eq_mergeSort_of_perm hmin hperm).symm

private lemma lex_two_iff {α : Type*} [LinearOrder α] (x₁ y₁ x₂ y₂ : α) :
    List.Lex (· < ·) [x₁, y₁] [x₂, y₂] ↔ x₁ < x₂ ∨ (x₁ = x₂ ∧ y₁ < y₂) := by
  constructor
  · intro h
    cases h with
    | rel hlt => exact Or.inl hlt
    | cons htail =>
      cases htail with
      | rel hlt2 => exact Or.inr ⟨rfl, hlt2⟩
      | cons hnil => cases hnil
  · rintro (hlt | ⟨rfl, hlt2⟩)
    · exact List.Lex.rel hlt
    · exact List.Lex.cons (List.Lex.rel hlt2)

/-- Pair comparison when sum is preserved (`a₁ + a₂ = b₁ + b₂` in `ℝ`):
`[a₁, a₂]` sorted is lexicographically smaller than `[b₁, b₂]` sorted iff
`min a₁ a₂ < min b₁ b₂`. -/
theorem lex_mergeSort_pair_iff_of_sum_eq {a₁ a₂ b₁ b₂ : ℝ} (hsum : a₁ + a₂ = b₁ + b₂) :
    List.Lex (· < ·) ([a₁, a₂].mergeSort (· ≤ ·)) ([b₁, b₂].mergeSort (· ≤ ·)) ↔
      min a₁ a₂ < min b₁ b₂ := by
  rw [mergeSort_pair_eq, mergeSort_pair_eq, lex_two_iff]
  have h1 : min a₁ a₂ + max a₁ a₂ = a₁ + a₂ := min_add_max a₁ a₂
  have h2 : min b₁ b₂ + max b₁ b₂ = b₁ + b₂ := min_add_max b₁ b₂
  constructor
  · rintro (hlt | ⟨heq, hmax⟩)
    · exact hlt
    · linarith
  · exact Or.inl

/-- General pair comparison: if `min a₁ a₂ < min b₁ b₂`, then `[a₁, a₂].mergeSort (· ≤ ·)` is
lexicographically strictly smaller than `[b₁, b₂].mergeSort (· ≤ ·)`. -/
theorem lex_mergeSort_pair_lt_of_min_lt {α : Type*} [LinearOrder α] {a₁ a₂ b₁ b₂ : α}
    (hlt : min a₁ a₂ < min b₁ b₂) :
    List.Lex (· < ·) ([a₁, a₂].mergeSort (· ≤ ·)) ([b₁, b₂].mergeSort (· ≤ ·)) := by
  rw [mergeSort_pair_eq, mergeSort_pair_eq]
  exact List.Lex.rel hlt

/-- If a nonempty list `M₁` contains an element `x` strictly smaller than every element of a
nonempty list `M₂`, then `M₁.mergeSort (· ≤ ·)` is lexicographically smaller than
`M₂.mergeSort (· ≤ ·)`. -/
theorem lex_mergeSort_of_lt_all {α : Type*} [LinearOrder α] {M₁ M₂ : List α} {x : α}
    (hx : x ∈ M₁) (hne₂ : M₂ ≠ []) (hlt : ∀ y ∈ M₂, x < y) :
    List.Lex (· < ·) (M₁.mergeSort (· ≤ ·)) (M₂.mergeSort (· ≤ ·)) := by
  have hp1 : (M₁.mergeSort (· ≤ ·)).Perm M₁ := List.mergeSort_perm _ _
  have hp2 : (M₂.mergeSort (· ≤ ·)).Perm M₂ := List.mergeSort_perm _ _
  have hne1' : M₁.mergeSort (· ≤ ·) ≠ [] := by
    intro hnil
    have hlen := hp1.length_eq
    rw [hnil, List.length_nil] at hlen
    have : M₁ = [] := List.length_eq_zero_iff.mp hlen.symm
    subst this
    simp at hx
  have hne2' : M₂.mergeSort (· ≤ ·) ≠ [] := by
    intro hnil
    have hlen := hp2.length_eq
    rw [hnil, List.length_nil] at hlen
    exact hne₂ (List.length_eq_zero_iff.mp hlen.symm)
  obtain ⟨a, t₁, ha⟩ := List.exists_cons_of_ne_nil hne1'
  obtain ⟨b, t₂, hb⟩ := List.exists_cons_of_ne_nil hne2'
  have hs1 : (a :: t₁).SortedLE := ha ▸ List.sortedLE_mergeSort
  have hx1 : x ∈ a :: t₁ := ha ▸ hp1.mem_iff.mpr hx
  have hb2 : b ∈ M₂ := hp2.mem_iff.mp (hb ▸ List.mem_cons_self)
  have hax : a ≤ x := sortedLE_head_le_mem hs1 x hx1
  have hab : a < b := lt_of_le_of_lt hax (hlt b hb2)
  rw [ha, hb]
  exact List.Lex.rel hab

end SortedLexOrder

section Section6Objective

variable {ι κ : Type*} [Fintype ι]

/-- Secondary objective residual vector of a packing `S`: residual capacities sorted in
non-decreasing order (Section 6.1). -/
@[expose] noncomputable def resVec (inst : CBPPInstance ι κ) (S : CBPPPacking inst) : List ℝ :=
  (S.bins.map inst.resCap).mergeSort (· ≤ ·)

/-- Definitional formula for `resVec`. -/
theorem resVec_def (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    resVec inst S = (S.bins.map inst.resCap).mergeSort (· ≤ ·) :=
  rfl

/-- `resVec inst S` is sorted in non-decreasing order. -/
theorem resVec_sortedLE (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    (resVec inst S).SortedLE := by
  rw [resVec_def]
  exact List.sortedLE_mergeSort

/-- `resVec inst S` is a permutation of the bin residual capacities `S.bins.map inst.resCap`. -/
theorem resVec_perm (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    (resVec inst S).Perm (S.bins.map inst.resCap) := by
  rw [resVec_def]
  exact List.mergeSort_perm _ _

/-- The length of `resVec inst S` equals the number of bins `S.bins.length`. -/
@[simp]
theorem resVec_length (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    (resVec inst S).length = S.bins.length := by
  rw [(resVec_perm inst S).length_eq, List.length_map]

/-- Two-level lexicographic objective function `H(S) = (|S.bins|, resVec(S))` in `ℕ ×ₗ List ℝ`
(Section 6.1). Lower values are better. -/
@[expose] noncomputable def objH (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    ℕ ×ₗ List ℝ :=
  toLex (S.bins.length, resVec inst S)

/-- Definitional formula for `objH`. -/
theorem objH_def (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    objH inst S = toLex (S.bins.length, resVec inst S) :=
  rfl

/-- Strict reduction in bin count strictly improves `objH`. -/
theorem objH_lt_of_length_lt {inst : CBPPInstance ι κ} {S₁ S₂ : CBPPPacking inst}
    (hlen : S₁.bins.length < S₂.bins.length) : objH inst S₁ < objH inst S₂ := by
  rw [objH_def, objH_def, Prod.Lex.toLex_lt_toLex]
  exact Or.inl hlen

/-- Monotonicity: strict improvement in `objH` implies bin count cannot increase. -/
theorem length_le_of_objH_lt {inst : CBPPInstance ι κ} {S₁ S₂ : CBPPPacking inst}
    (h : objH inst S₁ < objH inst S₂) : S₁.bins.length ≤ S₂.bins.length := by
  rw [objH_def, objH_def, Prod.Lex.toLex_lt_toLex] at h
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- When two packings use the same number of bins, `objH` reduces to lexicographic comparison of
their sorted residual vectors. -/
theorem objH_lt_iff_of_length_eq {inst : CBPPInstance ι κ} {S₁ S₂ : CBPPPacking inst}
    (hlen : S₁.bins.length = S₂.bins.length) :
    objH inst S₁ < objH inst S₂ ↔ List.Lex (· < ·) (resVec inst S₁) (resVec inst S₂) := by
  rw [objH_def, objH_def, Prod.Lex.toLex_lt_toLex, ← List.lt_iff_lex_lt]
  constructor
  · rintro (hlt | ⟨_, hlex⟩)
    · exact False.elim (lt_irrefl _ (hlen ▸ hlt))
    · exact hlex
  · intro hlex
    exact Or.inr ⟨hlen, hlex⟩

/-- Multiset-cancellation comparison for two same-bin-count packings whose unsorted residual lists
differ by equal-length sublists `M₁` and `M₂`. -/
theorem objH_lt_iff_of_perm_append {inst : CBPPInstance ι κ} {S₁ S₂ : CBPPPacking inst}
    {M₁ M₂ C : List ℝ} (hp₁ : (S₁.bins.map inst.resCap).Perm (M₁ ++ C))
    (hp₂ : (S₂.bins.map inst.resCap).Perm (M₂ ++ C)) (hlenM : M₁.length = M₂.length) :
    objH inst S₁ < objH inst S₂ ↔
      List.Lex (· < ·) (M₁.mergeSort (· ≤ ·)) (M₂.mergeSort (· ≤ ·)) := by
  have hlenS : S₁.bins.length = S₂.bins.length := by
    have h1 := hp₁.length_eq
    have h2 := hp₂.length_eq
    simp only [List.length_map, List.length_append] at h1 h2
    omega
  rw [objH_lt_iff_of_length_eq hlenS]
  exact lex_lt_iff_of_perm_append ((resVec_perm inst S₁).trans hp₁)
    ((resVec_perm inst S₂).trans hp₂) (resVec_sortedLE inst S₁) (resVec_sortedLE inst S₂) hlenM

end Section6Objective

end Papers.arxiv_2310_04471
