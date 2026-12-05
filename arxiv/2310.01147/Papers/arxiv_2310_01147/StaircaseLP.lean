module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Gärtner, Vishwas Kalani, Meghana M.
   Reddy, Wouter Meulemans, Bettina Speckmann, Miloš Stojaković, "Optimizing Symbol Visibility
   through Displacement", arXiv:2310.01147, https://arxiv.org/abs/2310.01147, DOI:
   https://doi.org/10.1016/j.amc.2025.129529. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2310_01147.PointStabbed

import Cslib.Algorithms.Lean.MergeSort.MergeSort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 3.2: Staircase Linear Program and `O(n log n)` Water-Filling Algorithm

This module formalizes Section 3.2 (`sec:staircase_is_opt`, `main.tex:266-334`) of
`arXiv:2310.01147`, using `Cslib.Algorithms.Lean.TimeM` and
`Cslib.Algorithms.Lean.MergeSort.MergeSort` for the `O(n log n)` runtime bound.

## Main definitions

- `StripInstance.yGap`: adjacent vertical centroid gap `Δy_i = y (i + 1) - y i`.
- `LPFeasible`: feasibility predicate for the staircase linear program `eq:lp` (`main.tex:274-281`).
- `solveLPWaterFill`: `TimeM ℕ`-tracked `O(n log n)` water-filling LP solver via Cslib `mergeSort`.
- `computeStaircaseApprox`: `TimeM ℕ`-tracked `O(n log n)` algorithm producing a proper up-right
  staircase within `δ` of the supremum gap `γ⋆`.

## Main results

- `lpFeasible_of_reasonable` and `exists_properStaircase_of_lpFeasible` (Lemma
  `lem:free_y_opt_value`, `main.tex:285-288`): equivalence between reasonable layouts and the
  staircase linear program up to arbitrarily small `δ > 0`.
- `solveLPWaterFill_feasible`, `solveLPWaterFill_optimal`, `solveLPWaterFill_eq_supGap`,
  `solveLPWaterFill_time` (Remark, `main.tex:333`): correctness, optimality (`g⋆ = γ⋆`), and
  `O(n log n)` time complexity of the water-filling algorithm.
-/

public section

namespace Papers.arxiv_2310_01147

open Cslib.Algorithms.Lean

section LinearProgram

/-- Adjacent vertical centroid distance `Δy_i = y_{i+1} - y_i` (`main.tex:270`). -/
noncomputable def StripInstance.yGap {n : ℕ} (inst : StripInstance n) (i : Fin (n - 1)) : ℝ :=
  inst.y ⟨i.1 + 1, by omega⟩ - inst.y ⟨i.1, by omega⟩

/-- Every `yGap` is strictly positive. -/
theorem StripInstance.yGap_pos {n : ℕ} (inst : StripInstance n) (i : Fin (n - 1)) :
    0 < inst.yGap i := by
  unfold StripInstance.yGap
  exact sub_pos.mpr (inst.hy_strictMono (Fin.lt_def.mpr (Nat.lt_succ_self i.1)))

/-- Feasibility of `(Δx, g)` for the staircase linear program `eq:lp` (`main.tex:274-281`). -/
def LPFeasible {n : ℕ} (inst : StripInstance n) (dx : Fin (n - 1) → ℝ) (g : ℝ) : Prop :=
  (∀ i : Fin (n - 1), g ≤ dx i + inst.yGap i) ∧
  (∑ i : Fin (n - 1), dx i ≤ inst.w - 1) ∧
  (∀ i : Fin (n - 1), 0 ≤ dx i)

private theorem sum_yGap_Ico {n : ℕ} (inst : StripInstance n) (a b : Fin n) (hab : a ≤ b) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ a.1 ≤ j.1 ∧ j.1 < b.1), inst.yGap j =
      inst.y b - inst.y a := by
  have haux : ∀ d (hd : a.1 + d < n),
      ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ a.1 ≤ j.1 ∧ j.1 < a.1 + d), inst.yGap j =
        inst.y ⟨a.1 + d, hd⟩ - inst.y a := by
    intro d
    induction d with
    | zero =>
      intro hd
      have hemp : Finset.univ.filter (fun j : Fin (n - 1) ↦ a.1 ≤ j.1 ∧ j.1 < a.1 + 0) = ∅ := by
        ext j; simp
      rw [hemp, Finset.sum_empty]
      have : (⟨a.1 + 0, hd⟩ : Fin n) = a := by ext; simp
      rw [this, sub_self]
    | succ d ih =>
      intro hd
      let jlast : Fin (n - 1) := ⟨a.1 + d, by omega⟩
      have hsplit : Finset.univ.filter (fun j : Fin (n - 1) ↦ a.1 ≤ j.1 ∧ j.1 < a.1 + (d + 1)) =
          insert jlast (Finset.univ.filter
            (fun j : Fin (n - 1) ↦ a.1 ≤ j.1 ∧ j.1 < a.1 + d)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, jlast]
        omega
      have hnotmem : jlast ∉ Finset.univ.filter
          (fun j : Fin (n - 1) ↦ a.1 ≤ j.1 ∧ j.1 < a.1 + d) := by
        simp [jlast]
      rw [hsplit, Finset.sum_insert hnotmem, ih (by omega)]
      simp only [StripInstance.yGap, jlast]
      have hfin : (⟨a.1 + d + 1, by omega⟩ : Fin n) = ⟨a.1 + (d + 1), hd⟩ :=
        Fin.ext (show a.1 + d + 1 = a.1 + (d + 1) by omega)
      rw [hfin]
      ring
  have hle : a.1 ≤ b.1 := Fin.le_iff_val_le_val.mp hab
  have hbd : a.1 + (b.1 - a.1) < n := by omega
  have h := haux (b.1 - a.1) hbd
  have heq : a.1 + (b.1 - a.1) = b.1 := by omega
  have hfin : (⟨a.1 + (b.1 - a.1), hbd⟩ : Fin n) = b := Fin.ext heq
  simpa [heq, hfin] using h

/-- Every feasible LP solution for a point-stabbed instance (`h ≤ 2`, `n ≥ 2`) has `g ≤ 2`. -/
theorem LPFeasible.g_le_two {n : ℕ} {inst : StripInstance n} (hh : inst.h ≤ 2) (hn : 2 ≤ n)
    {dx : Fin (n - 1) → ℝ} {g : ℝ} (hfeas : LPFeasible inst dx g) : g ≤ 2 := by
  have hsum_y : ∑ i : Fin (n - 1), inst.yGap i =
      inst.y ⟨n - 1, by omega⟩ - inst.y ⟨0, by omega⟩ := by
    have h := sum_yGap_Ico inst ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (Fin.le_def.mpr (Nat.zero_le _))
    have hall : Finset.univ.filter (fun j : Fin (n - 1) ↦ 0 ≤ j.1 ∧ j.1 < n - 1) = Finset.univ := by
      ext j; simp
    simpa [hall] using h
  have hsum_g : ∑ _ : Fin (n - 1), g ≤ ∑ i : Fin (n - 1), (dx i + inst.yGap i) :=
    Finset.sum_le_sum fun i _ ↦ hfeas.1 i
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.sum_add_distrib, hsum_y] at hsum_g
  have hden : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hy_bound : inst.y ⟨n - 1, by omega⟩ - inst.y ⟨0, by omega⟩ ≤ 1 := by
    linarith [inst.hy_hi ⟨n - 1, by omega⟩, inst.hy_lo ⟨0, by omega⟩]
  have hw_bound : inst.w - 1 ≤ 1 := by linarith [inst.hw_le]
  nlinarith [hfeas.2.1]

/-- Key subadditivity inequality of the water-filling function `f(x) = max 0 (γ - x)`:
moving a block from a multi-block column to an empty slot can never increase required water. -/
private theorem water_subadd {γ a b : ℝ} (hγ : 0 ≤ γ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max 0 (γ - a) + max 0 (γ - b) ≤ max 0 (γ - (a + b)) + γ := by
  rcases le_total γ a with hga | hag <;> rcases le_total γ b with hgb | hbg
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith [le_max_left (0 : ℝ) (γ - (a + b))]
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    linarith [le_max_left (0 : ℝ) (γ - (a + b))]
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    linarith [le_max_left (0 : ℝ) (γ - (a + b))]
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    linarith [le_max_right (0 : ℝ) (γ - (a + b))]

/-- Multi-block water-filling inequality over any finite set `S` (empty or nonempty). -/
private theorem sum_water_le {α : Type*} (S : Finset α) (b : α → ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) (hb : ∀ j ∈ S, 0 ≤ b j) :
    ∑ j ∈ S, max 0 (γ - b j) ≤ max 0 (γ - ∑ j ∈ S, b j) + ((S.card : ℝ) - 1) * γ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [max_eq_right hγ]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, Finset.card_insert_of_notMem has]
    have ha : 0 ≤ b a := hb a (Finset.mem_insert_self a s)
    have hs : ∀ j ∈ s, 0 ≤ b j := fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
    have hsum_nonneg : 0 ≤ ∑ j ∈ s, b j := Finset.sum_nonneg hs
    have h1 := ih hs
    have h2 := water_subadd hγ ha hsum_nonneg
    push_cast
    linarith

/-- Lemma 4, forward direction (`lem:free_y_opt_value`, `main.tex:285-288`):
For any layout `L` of a point-stabbed instance (`h ≤ 2`, `n ≥ 2`) with nonnegative gap `γ`
(in particular any reasonable layout with gap `γ = L.gap`), there exists a feasible solution
of the linear program `eq:lp` with value `γ`. -/
theorem lpFeasible_of_reasonable {n : ℕ} {inst : StripInstance n} (hh : inst.h ≤ 2) (hn : 2 ≤ n)
    (L : Layout inst) (hreas : L.IsReasonable (by omega)) :
    ∃ dx : Fin (n - 1) → ℝ, LPFeasible inst dx (L.gap (by omega)) := by
  set γ := L.gap (by omega)
  have hγ : 0 ≤ γ := le_of_lt ((L.isReasonable_iff (by omega)).mp hreas)
  -- Define the nested index-span sets along the stacking order.
  let loIdx : Fin n → Fin n := fun k ↦ (L.suffixSet k).inf' (L.suffixSet_nonempty k) id
  let hiIdx : Fin n → Fin n := fun k ↦ (L.suffixSet k).sup' (L.suffixSet_nonempty k) id
  let spanSet : Fin n → Finset (Fin (n - 1)) := fun k ↦
    Finset.univ.filter fun j ↦ (loIdx k).1 ≤ j.1 ∧ j.1 < (hiIdx k).1
  let blockSet : Fin (n - 1) → Finset (Fin (n - 1)) := fun k ↦
    spanSet ⟨k.1, by omega⟩ \ spanSet ⟨k.1 + 1, by omega⟩
  have hlo_le_hi : ∀ k : Fin n, loIdx k ≤ hiIdx k := fun k ↦
    le_trans (Finset.inf'_le id (L.mem_suffixSet_self k))
      (Finset.le_sup' id (L.mem_suffixSet_self k))
  have hinf_y : ∀ k : Fin n, (L.suffixSet k).inf' (L.suffixSet_nonempty k) inst.y =
      inst.y (loIdx k) := by
    intro k
    apply le_antisymm
    · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' (L.suffixSet_nonempty k) id
      have hlo : loIdx k = j := hjeq
      rw [hlo]
      exact Finset.inf'_le inst.y hj
    · rw [Finset.le_inf'_iff]
      intro j hj
      exact inst.hy_strictMono.monotone (Finset.inf'_le id hj)
  have hsup_y : ∀ k : Fin n, (L.suffixSet k).sup' (L.suffixSet_nonempty k) inst.y =
      inst.y (hiIdx k) := by
    intro k
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro j hj
      exact inst.hy_strictMono.monotone (Finset.le_sup' id hj)
    · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' (L.suffixSet_nonempty k) id
      have hhi : hiIdx k = j := hjeq
      rw [hhi]
      exact Finset.le_sup' inst.y hj
  have hspan_sum : ∀ k : Fin n, ∑ j ∈ spanSet k, inst.yGap j = L.suffixYSpan k := by
    intro k
    rw [sum_yGap_Ico inst (loIdx k) (hiIdx k) (hlo_le_hi k), L.suffixYSpan_eq, hinf_y k, hsup_y k]
  have hspan_anti : ∀ k : Fin (n - 1),
      spanSet ⟨k.1 + 1, by omega⟩ ⊆ spanSet ⟨k.1, by omega⟩ := by
    intro k j hj
    have hk : k.1 + 1 < n := by have := k.2; omega
    have hsub : L.suffixSet ⟨k.1 + 1, hk⟩ ⊆ L.suffixSet ⟨k.1, by omega⟩ := by
      rw [L.suffixSet_eq_insert hk]
      exact Finset.subset_insert _ _
    have hlo : loIdx ⟨k.1, by omega⟩ ≤ loIdx ⟨k.1 + 1, hk⟩ :=
      Finset.inf'_mono id hsub _
    have hhi : hiIdx ⟨k.1 + 1, hk⟩ ≤ hiIdx ⟨k.1, by omega⟩ :=
      Finset.sup'_mono id hsub _
    simp only [spanSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨le_trans (Fin.le_iff_val_le_val.mp hlo) hj.1,
      lt_of_lt_of_le hj.2 (Fin.le_iff_val_le_val.mp hhi)⟩
  have hblock_sum : ∀ k : Fin (n - 1), ∑ j ∈ blockSet k, inst.yGap j = L.deltaY k := by
    intro k
    have h := Finset.sum_sdiff (hspan_anti k) (f := inst.yGap)
    rw [hspan_sum ⟨k.1, by omega⟩, hspan_sum ⟨k.1 + 1, by omega⟩] at h
    rw [L.deltaY_eq_sub]
    linarith
  have hspan_zero : spanSet ⟨0, by omega⟩ = Finset.univ := by
    have hsuf0 : L.suffixSet ⟨0, by omega⟩ = Finset.univ := by
      ext j
      simp only [Layout.mem_suffixSet_iff, Finset.mem_univ, iff_true]
      exact Fin.le_def.mpr (Nat.zero_le _)
    have hlo0 : loIdx ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      apply le_antisymm
      · exact Finset.inf'_le id (by rw [hsuf0]; exact Finset.mem_univ _)
      · exact Fin.le_def.mpr (Nat.zero_le _)
    have hhi0 : hiIdx ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by
      apply le_antisymm
      · exact Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt (hiIdx ⟨0, by omega⟩).2)
      · exact Finset.le_sup' id (by rw [hsuf0]; exact Finset.mem_univ _)
    ext j
    simp only [spanSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hlo0, hhi0]
    exact ⟨Nat.zero_le _, j.2⟩
  have hspan_last : spanSet ⟨n - 1, by omega⟩ = ∅ := by
    have hlast := L.suffixSet_last (by omega)
    have hloL : loIdx ⟨n - 1, by omega⟩ = L.top (by omega) := by
      simp only [loIdx, hlast, Finset.inf'_singleton, id_eq]
    have hhiL : hiIdx ⟨n - 1, by omega⟩ = L.top (by omega) := by
      simp only [hiIdx, hlast, Finset.sup'_singleton, id_eq]
    ext j
    simp only [spanSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, hloL, hhiL]
    omega
  have hspan_mono_le : ∀ {a b : Fin n}, a ≤ b → spanSet b ⊆ spanSet a := by
    intro a b hab
    have hsub : L.suffixSet b ⊆ L.suffixSet a := fun j hj ↦
      L.mem_suffixSet_iff.mpr (le_trans hab (L.mem_suffixSet_iff.mp hj))
    intro j hj
    have hlo : loIdx a ≤ loIdx b := Finset.inf'_mono id hsub _
    have hhi : hiIdx b ≤ hiIdx a := Finset.sup'_mono id hsub _
    simp only [spanSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨le_trans (Fin.le_iff_val_le_val.mp hlo) hj.1,
      lt_of_lt_of_le hj.2 (Fin.le_iff_val_le_val.mp hhi)⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (n - 1))) blockSet := by
    intro a _ b _ hab
    change Disjoint (blockSet a) (blockSet b)
    rw [Finset.disjoint_left]
    intro j hja hjb
    simp only [blockSet, Finset.mem_sdiff] at hja hjb
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · have hle : (⟨a.1 + 1, by omega⟩ : Fin n) ≤ ⟨b.1, by omega⟩ :=
        Fin.le_iff_val_le_val.mpr hlt
      exact hja.2 (hspan_mono_le hle hjb.1)
    · have hle : (⟨b.1 + 1, by omega⟩ : Fin n) ≤ ⟨a.1, by omega⟩ :=
        Fin.le_iff_val_le_val.mpr hgt
      exact hjb.2 (hspan_mono_le hle hja.1)
  have hbiUnion : Finset.univ.biUnion blockSet = (Finset.univ : Finset (Fin (n - 1))) := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    -- Find the largest k such that j ∈ spanSet k.
    let P : ℕ → Prop := fun k ↦ ∃ hk : k < n, j ∈ spanSet ⟨k, hk⟩
    classical
    have hP0 : P 0 := ⟨by omega, by rw [hspan_zero]; exact Finset.mem_univ j⟩
    have hP_bdd : ∀ k, P k → k < n - 1 := by
      rintro k ⟨hk, hmem⟩
      by_contra hge
      push Not at hge
      have hkeq : (⟨k, hk⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (show k = n - 1 by omega)
      rw [hkeq, hspan_last] at hmem
      exact Finset.notMem_empty j hmem
    let S := (Finset.range n).filter P
    have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP0⟩⟩
    let kmax := S.max' hS
    have hkmax_mem : kmax ∈ S := Finset.max'_mem S hS
    have hkmax_P : P kmax := (Finset.mem_filter.mp hkmax_mem).2
    have hkmax_lt : kmax < n - 1 := hP_bdd kmax hkmax_P
    refine ⟨⟨kmax, hkmax_lt⟩, Finset.mem_sdiff.mpr ⟨hkmax_P.2, ?_⟩⟩
    intro hmem_next
    have hnext_in_S : kmax + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hmem_next⟩⟩
    have hle := Finset.le_max' S (kmax + 1) hnext_in_S
    omega
  -- Now set dx j = max 0 (γ - yGap j).
  refine ⟨fun j ↦ max 0 (γ - inst.yGap j), ?_, ?_, fun j ↦ le_max_left _ _⟩
  · intro j
    linarith [le_max_right (0 : ℝ) (γ - inst.yGap j)]
  · have hsum_eq : ∑ j : Fin (n - 1), max 0 (γ - inst.yGap j) =
        ∑ k : Fin (n - 1), ∑ j ∈ blockSet k, max 0 (γ - inst.yGap j) := by
      rw [← Finset.sum_biUnion hdisj, hbiUnion]
    have hcard_sum : ∑ k : Fin (n - 1), ((blockSet k).card : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      have hnat : ∑ k : Fin (n - 1), (blockSet k).card = n - 1 := by
        rw [← Finset.card_biUnion hdisj, hbiUnion, Finset.card_fin]
      exact_mod_cast hnat
    have hstep1 : ∑ k : Fin (n - 1), ∑ j ∈ blockSet k, max 0 (γ - inst.yGap j) ≤
        ∑ k : Fin (n - 1), (max 0 (γ - L.deltaY k) + (((blockSet k).card : ℝ) - 1) * γ) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← hblock_sum k]
      exact sum_water_le (blockSet k) inst.yGap hγ fun j _ ↦ le_of_lt (inst.yGap_pos j)
    have hstep2 : ∑ k : Fin (n - 1), (((blockSet k).card : ℝ) - 1) * γ = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hcard_sum, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_one, sub_self, zero_mul]
    have hstep3 : ∑ k : Fin (n - 1), max 0 (γ - L.deltaY k) ≤ ∑ k : Fin (n - 1), L.deltaX k := by
      refine Finset.sum_le_sum fun k _ ↦ max_le (L.deltaX_nonneg k) ?_
      have hgap := L.gap_le (by omega) (L.rank.symm ⟨k.1, by omega⟩)
      have hbd := L.squareGap_le_deltaX_add_deltaY hh k
      linarith
    rw [hsum_eq]
    rw [Finset.sum_add_distrib, hstep2, add_zero] at hstep1
    exact le_trans hstep1 (le_trans hstep3 (L.sum_deltaX_le (by omega)))

/-- Construct a proper up-right staircase from a feasible LP solution `(dx, g)` and
perturbation `δ > 0`. -/
noncomputable def staircaseOfLP {n : ℕ} (inst : StripInstance n) (hn : 2 ≤ n)
    (dx : Fin (n - 1) → ℝ) (g : ℝ) (hfeas : LPFeasible inst dx g)
    (δ : ℝ) (hδ : 0 < δ) : Layout inst :=
  let t : ℝ := min (1 / 2) (δ / (inst.w - 1))
  let dx' : Fin (n - 1) → ℝ := fun j ↦
    (1 - t) * dx j + t * (inst.w - 1) / ((n - 1 : ℕ) : ℝ)
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by linarith [inst.hw_gt]))
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have hdx'_pos : ∀ j, 0 < dx' j := fun j ↦ by
    have h1 : 0 ≤ (1 - t) * dx j := mul_nonneg (by linarith) (hfeas.2.2 j)
    have h2 : 0 < t * (inst.w - 1) / ((n - 1 : ℕ) : ℝ) :=
      div_pos (mul_pos ht0 (by linarith [inst.hw_gt])) (Nat.cast_pos.mpr (by omega))
    linarith
  have hsum_dx' : ∑ j : Fin (n - 1), dx' j ≤ inst.w - 1 := by
    have hsum : ∑ j : Fin (n - 1), dx' j =
        (1 - t) * (∑ j : Fin (n - 1), dx j) + t * (inst.w - 1) := by
      simp only [dx', Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    rw [hsum]
    have h1 : (1 - t) * (∑ j : Fin (n - 1), dx j) ≤ (1 - t) * (inst.w - 1) :=
      mul_le_mul_of_nonneg_left hfeas.2.1 (by linarith)
    linarith
  { x := fun i ↦ 1 / 2 + ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < i.1), dx' j
    rank := Equiv.refl (Fin n)
    hx_lo := fun i ↦ by
      have h0 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < i.1), dx' j :=
        Finset.sum_nonneg fun j _ ↦ le_of_lt (hdx'_pos j)
      linarith
    hx_hi := fun i ↦ by
      have hle : ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < i.1), dx' j ≤
          ∑ j : Fin (n - 1), dx' j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun j _ _ ↦ le_of_lt (hdx'_pos j)
      linarith }

/-- `staircaseOfLP` is a proper up-right staircase. -/
theorem staircaseOfLP_isProperStaircaseUpRight {n : ℕ} (inst : StripInstance n) (hn : 2 ≤ n)
    (dx : Fin (n - 1) → ℝ) (g : ℝ) (hfeas : LPFeasible inst dx g) (δ : ℝ) (hδ : 0 < δ) :
    (staircaseOfLP inst hn dx g hfeas δ hδ).IsProperStaircaseUpRight := by
  rw [(staircaseOfLP inst hn dx g hfeas δ hδ).isProperStaircaseUpRight_iff]
  refine ⟨fun a b hab ↦ ?_, fun _ ↦ rfl⟩
  simp only [staircaseOfLP]
  set t : ℝ := min (1 / 2) (δ / (inst.w - 1))
  let dx' : Fin (n - 1) → ℝ := fun j ↦
    (1 - t) * dx j + t * (inst.w - 1) / ((n - 1 : ℕ) : ℝ)
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by linarith [inst.hw_gt]))
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have hdx'_pos : ∀ j, 0 < dx' j := fun j ↦ by
    have h1 : 0 ≤ (1 - t) * dx j := mul_nonneg (by linarith) (hfeas.2.2 j)
    have h2 : 0 < t * (inst.w - 1) / ((n - 1 : ℕ) : ℝ) :=
      div_pos (mul_pos ht0 (by linarith [inst.hw_gt])) (Nat.cast_pos.mpr (by omega))
    linarith
  have hsub : Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < a.1) ⊂
      Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < b.1) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨⟨a.1, by omega⟩, by simp [hab], by simp⟩
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
  have hlt := Finset.sum_lt_sum_of_subset hsub.subset
    (show (⟨a.1, by omega⟩ : Fin (n - 1)) ∈
      Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < b.1) by simp [hab])
    (by simp) (hdx'_pos ⟨a.1, by omega⟩) (fun j _ _ ↦ le_of_lt (hdx'_pos j))
  linarith

/-- Adjacent `x`-difference in `staircaseOfLP`. -/
theorem staircaseOfLP_x_step {n : ℕ} (inst : StripInstance n) (hn : 2 ≤ n)
    (dx : Fin (n - 1) → ℝ) (g : ℝ) (hfeas : LPFeasible inst dx g) (δ : ℝ) (hδ : 0 < δ)
    (i : Fin n) (hi : i.1 + 1 < n) :
    (staircaseOfLP inst hn dx g hfeas δ hδ).x ⟨i.1 + 1, hi⟩ -
      (staircaseOfLP inst hn dx g hfeas δ hδ).x i =
      (1 - min (1 / 2) (δ / (inst.w - 1))) * dx ⟨i.1, by omega⟩ +
        min (1 / 2) (δ / (inst.w - 1)) * (inst.w - 1) / ((n - 1 : ℕ) : ℝ) := by
  simp only [staircaseOfLP]
  set t : ℝ := min (1 / 2) (δ / (inst.w - 1))
  let dx' : Fin (n - 1) → ℝ := fun j ↦
    (1 - t) * dx j + t * (inst.w - 1) / ((n - 1 : ℕ) : ℝ)
  have hsplit : Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < i.1 + 1) =
      insert ⟨i.1, by omega⟩ (Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < i.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨i.1, by omega⟩ : Fin (n - 1)) ∉
      Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < i.1) := by
    simp
  rw [hsplit, Finset.sum_insert hnotmem]
  ring

/-- Gap lower bound for `staircaseOfLP` (valid for `h ≤ 2`, `n ≥ 2`). -/
theorem staircaseOfLP_gap_ge {n : ℕ} {inst : StripInstance n} (hh : inst.h ≤ 2) (hn : 2 ≤ n)
    {dx : Fin (n - 1) → ℝ} {g : ℝ} (hfeas : LPFeasible inst dx g) {δ : ℝ} (hδ : 0 < δ) :
    g - δ ≤ (staircaseOfLP inst hn dx g hfeas δ hδ).gap (by omega) := by
  let L := staircaseOfLP inst hn dx g hfeas δ hδ
  have hprop := staircaseOfLP_isProperStaircaseUpRight inst hn dx g hfeas δ hδ
  rw [L.le_gap_iff (by omega)]
  intro i
  by_cases hi : i.1 + 1 < n
  · have hdy : inst.y ⟨i.1 + 1, hi⟩ ≤ inst.y i + 1 := by
      linarith [inst.y_sub_le_one hh ⟨i.1 + 1, hi⟩ i]
    rw [L.squareGap_properStaircaseUpRight hprop hi hdy]
    have hstep := staircaseOfLP_x_step inst hn dx g hfeas δ hδ i hi
    set t : ℝ := min (1 / 2) (δ / (inst.w - 1))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by linarith [inst.hw_gt]))
    have htδ : t * (inst.w - 1) ≤ δ := by
      have h1 : t ≤ δ / (inst.w - 1) := min_le_right _ _
      exact (le_div_iff₀ (by linarith [inst.hw_gt])).mp h1
    have hdx_le : dx ⟨i.1, by omega⟩ ≤ inst.w - 1 := by
      have hsingle : dx ⟨i.1, by omega⟩ ≤ ∑ j : Fin (n - 1), dx j :=
        Finset.single_le_sum (fun j _ ↦ hfeas.2.2 j) (Finset.mem_univ _)
      linarith [hfeas.2.1]
    have htdx : t * dx ⟨i.1, by omega⟩ ≤ δ :=
      le_trans (mul_le_mul_of_nonneg_left hdx_le (le_of_lt ht0)) htδ
    have hpos : 0 < t * (inst.w - 1) / ((n - 1 : ℕ) : ℝ) :=
      div_pos (mul_pos ht0 (by linarith [inst.hw_gt])) (Nat.cast_pos.mpr (by omega))
    have hlp : g ≤ dx ⟨i.1, by omega⟩ + inst.yGap ⟨i.1, by omega⟩ := hfeas.1 ⟨i.1, by omega⟩
    have hygap : inst.yGap ⟨i.1, by omega⟩ = inst.y ⟨i.1 + 1, hi⟩ - inst.y i := rfl
    linarith
  · have htop : i = L.top (by omega) := by
      rw [L.eq_top_iff (by omega)]
      ext
      simp only [L, staircaseOfLP, Equiv.refl_apply]
      omega
    rw [htop, L.squareGap_top (by omega)]
    linarith [hfeas.g_le_two hh hn]

/-- Lemma 4, reverse direction (`lem:free_y_opt_value`, `main.tex:285-288`):
For every feasible solution `(dx, g)` of `eq:lp` and every `δ > 0`, there exists a proper
up-right staircase layout with gap at least `g - δ`. -/
theorem exists_properStaircase_of_lpFeasible {n : ℕ} {inst : StripInstance n}
    (hh : inst.h ≤ 2) (hn : 2 ≤ n)
    {dx : Fin (n - 1) → ℝ} {g : ℝ} (hfeas : LPFeasible inst dx g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : Layout inst, L.IsProperStaircaseUpRight ∧ g - δ ≤ L.gap (by omega) :=
  ⟨staircaseOfLP inst hn dx g hfeas δ hδ,
    staircaseOfLP_isProperStaircaseUpRight inst hn dx g hfeas δ hδ,
    staircaseOfLP_gap_ge hh hn hfeas hδ⟩

end LinearProgram

section WaterFillingAlgorithm

/-- Linear water-filling scan over a sorted list `b₀ ≤ b₁ ≤ ⋯ ≤ b_{m-1}` with horizontal
budget `B`, computing `min_{1 ≤ c ≤ m} (B + ∑_{r < c} b_r) / c` in `m` ticks. -/
noncomputable def waterFillScanAux (budget : ℝ) : List ℝ → ℕ → ℝ → ℝ → TimeM ℕ ℝ
  | [], _, _, best => pure best
  | b :: bs, count, runningSum, best => do
    TimeM.tick 1
    let count' := count + 1
    let runningSum' := runningSum + b
    let cand := (budget + runningSum') / (count' : ℝ)
    let best' := if count = 0 then cand else min best cand
    waterFillScanAux budget bs count' runningSum' best'

/-- Time complexity of `waterFillScanAux`: exactly `bs.length` ticks. -/
theorem waterFillScanAux_time (budget : ℝ) (bs : List ℝ) (count : ℕ) (runningSum best : ℝ) :
    (waterFillScanAux budget bs count runningSum best).time = bs.length := by
  induction bs generalizing count runningSum best with
  | nil => simp [waterFillScanAux]
  | cons b bs ih =>
    simp only [waterFillScanAux, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    rw [ih]
    omega

/-- Invariant of `waterFillScanAux`: returns the minimum of `best` (when `count > 0`) and all
prefix averages `(budget + runningSum + ∑_{r < c} bs[r]) / (count + c)` for `1 ≤ c ≤ bs.length`. -/
private theorem waterFillScanAux_ret_le (budget : ℝ) (bs : List ℝ) (count : ℕ)
    (runningSum best : ℝ) (hc : 0 < count) :
    (waterFillScanAux budget bs count runningSum best).ret ≤ best := by
  induction bs generalizing count runningSum best with
  | nil => simp [waterFillScanAux]
  | cons b bs ih =>
    simp only [waterFillScanAux, TimeM.ret_bind, Nat.ne_of_gt hc, ↓reduceIte]
    exact le_trans (ih (count + 1) (runningSum + b) _ (Nat.succ_pos _)) (min_le_left _ _)

private theorem waterFillScanAux_ret_le_prefix (budget : ℝ) (bs : List ℝ) (count : ℕ)
    (runningSum best : ℝ) (c : ℕ) (hc1 : 1 ≤ c) (hc2 : c ≤ bs.length) :
    (waterFillScanAux budget bs count runningSum best).ret ≤
      (budget + runningSum + (bs.take c).sum) / ((count + c : ℕ) : ℝ) := by
  induction bs generalizing count runningSum best c with
  | nil => simp at hc2; omega
  | cons b bs ih =>
    simp only [waterFillScanAux, TimeM.ret_bind]
    cases c with
    | zero => omega
    | succ c' =>
      cases c' with
      | zero =>
        simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero]
        by_cases h0 : count = 0
        · simp only [h0, ↓reduceIte, zero_add]
          have hle := waterFillScanAux_ret_le budget bs 1 (runningSum + b)
            ((budget + (runningSum + b)) / ((1 : ℕ) : ℝ)) (Nat.succ_pos _)
          simpa [add_assoc] using hle
        · simp only [h0, ↓reduceIte]
          have hle := waterFillScanAux_ret_le budget bs (count + 1) (runningSum + b)
            (min best ((budget + (runningSum + b)) / ((count + 1 : ℕ) : ℝ))) (Nat.succ_pos _)
          have hmin : min best ((budget + (runningSum + b)) / ((count + 1 : ℕ) : ℝ)) ≤
              (budget + (runningSum + b)) / ((count + 1 : ℕ) : ℝ) := min_le_right _ _
          have hgoal : (waterFillScanAux budget bs (count + 1) (runningSum + b)
              (min best ((budget + (runningSum + b)) / ((count + 1 : ℕ) : ℝ)))).ret ≤
              (budget + (runningSum + b)) / ((count + 1 : ℕ) : ℝ) := le_trans hle hmin
          simpa [add_assoc] using hgoal
      | succ c'' =>
        let cand := (budget + (runningSum + b)) / ((count + 1 : ℕ) : ℝ)
        let best' := if count = 0 then cand else min best cand
        have hstep := ih (count + 1) (runningSum + b) best' (c'' + 1) (by omega)
          (by simp only [List.length_cons] at hc2; omega)
        simp only [List.take_succ_cons, List.sum_cons]
        have h1 : count + 1 + (c'' + 1) = count + (c'' + 1 + 1) := by omega
        have h2 : budget + (runningSum + b) + (bs.take (c'' + 1)).sum =
            budget + runningSum + (b + (bs.take (c'' + 1)).sum) := by ring
        rwa [h1, h2] at hstep

private theorem waterFillScanAux_exists_prefix (budget : ℝ) (bs : List ℝ) (count : ℕ)
    (runningSum best : ℝ) (hne : 0 < count ∨ bs ≠ []) :
    (0 < count ∧ (waterFillScanAux budget bs count runningSum best).ret = best) ∨
      ∃ c, 1 ≤ c ∧ c ≤ bs.length ∧
        (waterFillScanAux budget bs count runningSum best).ret =
          (budget + runningSum + (bs.take c).sum) / ((count + c : ℕ) : ℝ) := by
  induction bs generalizing count runningSum best with
  | nil =>
    rcases hne with hc | hne
    · left; exact ⟨hc, by simp [waterFillScanAux]⟩
    · exact (hne rfl).elim
  | cons b bs ih =>
    simp only [waterFillScanAux, TimeM.ret_bind]
    let cand := (budget + (runningSum + b)) / ((count + 1 : ℕ) : ℝ)
    let best' := if count = 0 then cand else min best cand
    have hrec := ih (count + 1) (runningSum + b) best' (Or.inl (Nat.succ_pos _))
    rcases hrec with ⟨_, heq⟩ | ⟨c, hc1, hc2, heq⟩
    · rw [heq]
      by_cases h0 : count = 0
      · simp only [best', h0, ↓reduceIte]
        right
        refine ⟨1, le_rfl, by simp, ?_⟩
        simp [cand, h0, add_assoc]
      · simp only [best', h0, ↓reduceIte]
        rcases min_cases best cand with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · left; exact ⟨Nat.pos_of_ne_zero h0, hmin⟩
        · right
          refine ⟨1, le_rfl, by simp, ?_⟩
          rw [hmin]
          simp [cand, add_assoc]
    · right
      refine ⟨c + 1, by omega, by simp only [List.length_cons]; omega, ?_⟩
      rw [heq]
      simp only [List.take_succ_cons, List.sum_cons]
      have h1 : count + 1 + c = count + (c + 1) := by omega
      have h2 : budget + (runningSum + b) + (bs.take c).sum =
          budget + runningSum + (b + (bs.take c).sum) := by ring
      rw [h1, h2]

/-- Every sorted list splits into a prefix of elements `≤ gStar` and a suffix `≥ gStar`. -/
private theorem exists_split_of_sorted {gStar : ℝ} {bs : List ℝ} (hsort : bs.Pairwise (· ≤ ·)) :
    ∃ c ≤ bs.length, (∀ x ∈ bs.take c, x ≤ gStar) ∧ (∀ x ∈ bs.drop c, gStar ≤ x) := by
  induction bs with
  | nil => exact ⟨0, le_rfl, by simp, by simp⟩
  | cons a as ih =>
    have ⟨ha_all, has_sort⟩ := List.pairwise_cons.mp hsort
    by_cases ha : a ≤ gStar
    · obtain ⟨c, hc_le, htake, hdrop⟩ := ih has_sort
      refine ⟨c + 1, Nat.succ_le_succ hc_le, ?_, ?_⟩
      · intro x hx
        simp only [List.take_succ_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact ha
        · exact htake x hx'
      · intro x hx
        simp only [List.drop_succ_cons] at hx
        exact hdrop x hx
    · refine ⟨0, Nat.zero_le _, by simp, ?_⟩
      intro x hx
      simp only [List.drop_zero, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · linarith
      · linarith [ha_all x hx']

/-- Water-filling characterization on any sorted nonempty list `bs`:
if `gStar = min_{1 ≤ c ≤ m} (B + ∑_{r < c} bs[r]) / c` with `B > 0`, then
`∑ x ∈ bs, max 0 (gStar - x) ≤ B`, and every `g` with `∑ x ∈ bs, max 0 (g - x) ≤ B` satisfies
`g ≤ gStar`. -/
private theorem sum_max_sub_le_of_sorted {B gStar : ℝ} {bs : List ℝ}
    (hB : 0 < B) (hsort : bs.Pairwise (· ≤ ·))
    (hle : ∀ c, 1 ≤ c → c ≤ bs.length → gStar ≤ (B + (bs.take c).sum) / (c : ℝ)) :
    (bs.map fun x ↦ max 0 (gStar - x)).sum ≤ B := by
  obtain ⟨c, hc_le, htake_le, hdrop_gt⟩ := exists_split_of_sorted (gStar := gStar) hsort
  have hsplit : bs = bs.take c ++ bs.drop c := (List.take_append_drop c bs).symm
  have hmap_sum : (bs.map fun x ↦ max 0 (gStar - x)).sum =
      ((bs.take c).map fun x ↦ max 0 (gStar - x)).sum +
        ((bs.drop c).map fun x ↦ max 0 (gStar - x)).sum := by
    conv_lhs => rw [hsplit]
    rw [List.map_append, List.sum_append]
  have hdrop_zero : ((bs.drop c).map fun x ↦ max 0 (gStar - x)).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact max_eq_left (by linarith [hdrop_gt x hx])
  have htake_sum : ((bs.take c).map fun x ↦ max 0 (gStar - x)).sum =
      (c : ℝ) * gStar - (bs.take c).sum := by
    have heq : ∀ l : List ℝ, (∀ x ∈ l, x ≤ gStar) →
        (l.map fun x ↦ max 0 (gStar - x)).sum = (l.length : ℝ) * gStar - l.sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        have ha : a ≤ gStar := hl a List.mem_cons_self
        have has : ∀ x ∈ as, x ≤ gStar := fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
          max_eq_right (by linarith : 0 ≤ gStar - a), ih has]
        ring
    rw [heq (bs.take c) htake_le, List.length_take, Nat.min_eq_left hc_le]
  rw [hmap_sum, hdrop_zero, add_zero, htake_sum]
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · simp [hc0]; linarith
  · have hbound := hle c hcpos hc_le
    have hc_real : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hcpos
    have hmul := (le_div_iff₀ hc_real).mp hbound
    linarith

/-- `O(n log n)` `TimeM ℕ`-tracked water-filling solver for the staircase linear program `eq:lp`
(`main.tex:333`), using `Cslib.Algorithms.Lean.TimeM.mergeSort`. -/
noncomputable def solveLPWaterFill {n : ℕ} (inst : StripInstance n) (_hn : 2 ≤ n) :
    TimeM ℕ (ℝ × (Fin (n - 1) → ℝ)) := do
  let gaps : List ℝ := List.ofFn inst.yGap
  TimeM.tick (n - 1)
  let sorted ← TimeM.mergeSort gaps
  let gStar ← waterFillScanAux (inst.w - 1) sorted 0 0 0
  TimeM.tick (n - 1)
  pure (gStar, fun i ↦ max 0 (gStar - inst.yGap i))

/-- Time complexity of `solveLPWaterFill`: at most `(n - 1) * ⌈log₂(n - 1)⌉ + 3 * (n - 1)`,
i.e., `O(n log n)` (`main.tex:333`). -/
theorem solveLPWaterFill_time {n : ℕ} (inst : StripInstance n) (hn : 2 ≤ n) :
    (solveLPWaterFill inst hn).time ≤ (n - 1) * Nat.clog 2 (n - 1) + 3 * (n - 1) := by
  unfold solveLPWaterFill
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, waterFillScanAux_time]
  have hlen_gaps : (List.ofFn inst.yGap).length = n - 1 := List.length_ofFn
  have hlen_sort : (TimeM.mergeSort (List.ofFn inst.yGap)).ret.length = n - 1 := by
    rw [TimeM.mergeSort_same_length, hlen_gaps]
  have hsort_time := TimeM.mergeSort_time (List.ofFn inst.yGap)
  simp only [hlen_gaps] at hsort_time
  rw [hlen_sort]
  omega

/-- Feasibility of the output of `solveLPWaterFill`. -/
theorem solveLPWaterFill_feasible {n : ℕ} (inst : StripInstance n) (hn : 2 ≤ n) :
    LPFeasible inst (solveLPWaterFill inst hn).ret.2 (solveLPWaterFill inst hn).ret.1 := by
  unfold solveLPWaterFill
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  set gaps : List ℝ := List.ofFn inst.yGap
  set sorted : List ℝ := (TimeM.mergeSort gaps).ret
  set gStar : ℝ := (waterFillScanAux (inst.w - 1) sorted 0 0 0).ret
  refine ⟨fun i ↦ by linarith [le_max_right (0 : ℝ) (gStar - inst.yGap i)], ?_,
    fun i ↦ le_max_left _ _⟩
  have hperm : sorted.Perm gaps := TimeM.mergeSort_perm gaps
  have hsort : sorted.Pairwise (· ≤ ·) := TimeM.mergeSort_sorted gaps
  have hle : ∀ c, 1 ≤ c → c ≤ sorted.length →
      gStar ≤ ((inst.w - 1) + (sorted.take c).sum) / (c : ℝ) := by
    intro c hc1 hc2
    have h := waterFillScanAux_ret_le_prefix (inst.w - 1) sorted 0 0 0 c hc1 hc2
    simpa [gStar] using h
  have hsum_sorted := sum_max_sub_le_of_sorted (by linarith [inst.hw_gt]) hsort hle
  have hsum_perm : (sorted.map fun x ↦ max 0 (gStar - x)).sum =
      (gaps.map fun x ↦ max 0 (gStar - x)).sum :=
    (hperm.map _).sum_eq
  have hsum_fin : (gaps.map fun x ↦ max 0 (gStar - x)).sum =
      ∑ i : Fin (n - 1), max 0 (gStar - inst.yGap i) := by
    simp only [gaps, List.map_ofFn, List.sum_ofFn]
    rfl
  linarith

/-- Optimality of `solveLPWaterFill`: every feasible LP solution has `g ≤ gStar`. -/
theorem solveLPWaterFill_optimal {n : ℕ} (inst : StripInstance n) (hn : 2 ≤ n)
    {dx : Fin (n - 1) → ℝ} {g : ℝ} (hfeas : LPFeasible inst dx g) :
    g ≤ (solveLPWaterFill inst hn).ret.1 := by
  unfold solveLPWaterFill
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  set gaps : List ℝ := List.ofFn inst.yGap
  set sorted : List ℝ := (TimeM.mergeSort gaps).ret
  have hlen : sorted.length = n - 1 := by
    rw [TimeM.mergeSort_same_length, List.length_ofFn]
  have hne : sorted ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; omega
  rcases waterFillScanAux_exists_prefix (inst.w - 1) sorted 0 0 0 (Or.inr hne) with
    ⟨h0, _⟩ | ⟨c, hc1, hc2, hEq⟩
  · omega
  · rw [hEq]
    simp only [add_zero, zero_add]
    have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc1
    rw [le_div_iff₀ hc_pos]
    have hperm : sorted.Perm gaps := TimeM.mergeSort_perm gaps
    have hwater_le : (sorted.map fun x ↦ max 0 (g - x)).sum ≤ inst.w - 1 := by
      rw [(hperm.map _).sum_eq]
      have hsum_fin : (gaps.map fun x ↦ max 0 (g - x)).sum =
          ∑ i : Fin (n - 1), max 0 (g - inst.yGap i) := by
        simp only [gaps, List.map_ofFn, List.sum_ofFn]; rfl
      rw [hsum_fin]
      calc ∑ i : Fin (n - 1), max 0 (g - inst.yGap i)
          ≤ ∑ i : Fin (n - 1), dx i := Finset.sum_le_sum fun i _ ↦
            max_le (hfeas.2.2 i) (by linarith [hfeas.1 i])
        _ ≤ inst.w - 1 := hfeas.2.1
    have htake_le : (c : ℝ) * g - (sorted.take c).sum ≤
        (sorted.map fun x ↦ max 0 (g - x)).sum := by
      have hsplit : sorted = sorted.take c ++ sorted.drop c := (List.take_append_drop c sorted).symm
      have hdrop_nonneg : 0 ≤ ((sorted.drop c).map fun x ↦ max 0 (g - x)).sum :=
        List.sum_nonneg fun z hz ↦ by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
          exact le_max_left _ _
      have htake_ge : ∀ l : List ℝ, (l.length : ℝ) * g - l.sum ≤
          (l.map fun x ↦ max 0 (g - x)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.sum_cons, List.map_cons]
          linarith [le_max_right (0 : ℝ) (g - a)]
      have h1 := htake_ge (sorted.take c)
      rw [List.length_take, Nat.min_eq_left hc2] at h1
      conv_rhs => rw [hsplit]
      rw [List.map_append, List.sum_append]
      linarith
    linarith

/-- For a point-stabbed instance (`h ≤ 2`, `n ≥ 2`), the LP optimum returned by
`solveLPWaterFill` equals the supremum gap `γ⋆ = inst.supGap`. -/
theorem solveLPWaterFill_eq_supGap {n : ℕ} {inst : StripInstance n}
    (hh : inst.h ≤ 2) (hn : 2 ≤ n) :
    (solveLPWaterFill inst hn).ret.1 = inst.supGap (by omega) := by
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    set δ := (solveLPWaterFill inst hn).ret.1 - inst.supGap (by omega)
    have hδ : 0 < δ := by linarith
    obtain ⟨L, _, hL⟩ := exists_properStaircase_of_lpFeasible hh hn
      (solveLPWaterFill_feasible inst hn) (by linarith : 0 < δ / 2)
    have hle := L.gap_le_supGap (by omega)
    linarith
  · apply inst.supGap_le (by omega)
    intro L
    by_cases hreas : L.IsReasonable (by omega)
    · obtain ⟨dx, hfeas⟩ := lpFeasible_of_reasonable hh hn L hreas
      exact solveLPWaterFill_optimal inst hn hfeas
    · have hle0 : L.gap (by omega) ≤ 0 := by
        rw [L.isReasonable_iff] at hreas
        linarith
      have hpos : 0 ≤ (solveLPWaterFill inst hn).ret.1 := by
        have hfeas := solveLPWaterFill_feasible inst hn
        have h1 := hfeas.1 ⟨0, by omega⟩
        -- Better: compare with the feasible solution (0, min yGap) > 0, or just use gStar ≥ yGap 0!
        have htriv : LPFeasible inst (fun _ ↦ 0) 0 :=
          ⟨fun i ↦ by linarith [inst.yGap_pos i], by simp; linarith [inst.hw_gt], fun _ ↦ le_rfl⟩
        exact solveLPWaterFill_optimal inst hn htriv
      linarith

/-- `O(n log n)` `TimeM ℕ`-tracked algorithm constructing a proper up-right staircase within
`δ > 0` of the supremum gap `γ⋆` (`main.tex:268, 333`). -/
noncomputable def computeStaircaseApprox {n : ℕ} (inst : StripInstance n) (hn : 2 ≤ n)
    (δ : ℝ) (hδ : 0 < δ) : TimeM ℕ (Layout inst) := do
  let _ ← solveLPWaterFill inst hn
  TimeM.tick n
  let sol := (solveLPWaterFill inst hn).ret
  pure (staircaseOfLP inst hn sol.2 sol.1 (solveLPWaterFill_feasible inst hn) δ hδ)

/-- Correctness of `computeStaircaseApprox`: produces a proper up-right staircase with gap
at least `γ⋆ - δ`. -/
theorem computeStaircaseApprox_correct {n : ℕ} {inst : StripInstance n}
    (hh : inst.h ≤ 2) (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    (computeStaircaseApprox inst hn δ hδ).ret.IsProperStaircaseUpRight ∧
      inst.supGap (by omega) - δ ≤ (computeStaircaseApprox inst hn δ hδ).ret.gap (by omega) := by
  unfold computeStaircaseApprox
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  refine ⟨staircaseOfLP_isProperStaircaseUpRight inst hn _ _ _ δ hδ, ?_⟩
  rw [← solveLPWaterFill_eq_supGap hh hn]
  exact staircaseOfLP_gap_ge hh hn (solveLPWaterFill_feasible inst hn) hδ

/-- Time complexity of `computeStaircaseApprox`: `≤ (n - 1) * ⌈log₂(n - 1)⌉ + 4 * n`,
i.e., `O(n log n)`. -/
theorem computeStaircaseApprox_time {n : ℕ} (inst : StripInstance n) (hn : 2 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) :
    (computeStaircaseApprox inst hn δ hδ).time ≤ (n - 1) * Nat.clog 2 (n - 1) + 4 * n := by
  unfold computeStaircaseApprox
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
  have h := solveLPWaterFill_time inst hn
  omega

end WaterFillingAlgorithm

end Papers.arxiv_2310_01147
