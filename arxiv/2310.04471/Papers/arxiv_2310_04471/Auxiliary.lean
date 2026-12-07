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

public import PaperLib.Optimization.Combinatorial.ColoredBinPacking

import Papers.arxiv_2310_04471.Defs

import Mathlib.Tactic.Linarith

/-!
# Auxiliary Algorithm (`alg:MoveItem`) for Linear-Time Destination Bin Search

Formalization of Section 4 (Algorithm 1, `alg:MoveItem`) of da Silva, Borges, and Schouery,
*Fast Neighborhood Search Heuristics for the Colored Bin Packing Problem* (`arXiv:2310.04471v2`),
verified under standard Lean axioms:

1. **Relaxed two-pointer pass (`auxMoveRelaxed`)**: advances a single monotone 1-based pointer
   `last` across `bins` while processing `items` in non-increasing weight order; establishes
   pointer monotonicity (`auxMoveRelaxed_mono`), largest fitting bin optimality
   (`auxMoveRelaxed_spec`), and step bound `≤ items.length + bins.length`
   (`auxMoveRelaxed_steps_le`).
2. **Dynamic-programming tight-color vector (`auxMovePrev`)**: computes `prev[j]` skipping runs
   of identical non-empty tight colors in `≤ bins.length` steps (`auxMovePrev_steps_le`),
   proving strict descent (`auxMovePrev_lt`), tight-color separation (`auxMovePrev_tight_ne`),
   and intermediate tight-color invariance (`auxMovePrev_skip_tight`).
3. **Two-round correction pass (`auxMoveFix`, `auxMoveOne`, `auxMoveAlg`)**: applies two rounds
   of exclusion decrement and `prev` jump, proving at most three corrections per item
   (`auxMoveFix_corrCount_le_three`), exact largest valid 1-based bin optimality
   (`auxMoveOne_correct`, `auxMoveAlg_correct`), pattern preservation upon item insertion
   (`auxMoveOne_isPattern_insert`, `auxMoveOne_isPattern_insert_of_disjoint`), and combined
   two-sided linear time complexity `items.length + bins.length ≤ totalSteps ≤ 4 * items.length +`
   `2 * bins.length` (`auxMoveAlg_steps_ge`, `auxMoveAlg_steps_le`, `auxMoveAlg_steps_theta`).

## Main declarations

- `Papers.arxiv_2310_04471.advancePtr`,
  `Papers.arxiv_2310_04471.auxMoveRelaxed`,
  `Papers.arxiv_2310_04471.auxMoveRelaxedSteps`,
  `Papers.arxiv_2310_04471.auxMoveRelaxed_mono`,
  `Papers.arxiv_2310_04471.auxMoveRelaxed_spec`,
  `Papers.arxiv_2310_04471.auxMoveRelaxed_steps_le`,
  `Papers.arxiv_2310_04471.auxMoveRelaxed_steps_ge`.
- `Papers.arxiv_2310_04471.auxMovePrev`,
  `Papers.arxiv_2310_04471.auxMovePrevSteps`,
  `Papers.arxiv_2310_04471.auxMovePrev_lt`,
  `Papers.arxiv_2310_04471.auxMovePrev_tight_ne`,
  `Papers.arxiv_2310_04471.auxMovePrev_skip_tight`,
  `Papers.arxiv_2310_04471.auxMovePrev_steps_le`,
  `Papers.arxiv_2310_04471.auxMovePrevSteps_eq`.
- `Papers.arxiv_2310_04471.AuxFixResult`,
  `Papers.arxiv_2310_04471.auxMoveFixRound`,
  `Papers.arxiv_2310_04471.auxMoveFix`,
  `Papers.arxiv_2310_04471.auxMoveOne`,
  `Papers.arxiv_2310_04471.AuxAlgResult`,
  `Papers.arxiv_2310_04471.auxMoveAlg`,
  `Papers.arxiv_2310_04471.auxMoveAlgMoves`,
  `Papers.arxiv_2310_04471.auxMoveFix_corrCount_le_three`,
  `Papers.arxiv_2310_04471.auxMoveOne_correct`,
  `Papers.arxiv_2310_04471.auxMoveOne_isPattern_insert`,
  `Papers.arxiv_2310_04471.auxMoveAlg_correct`,
  `Papers.arxiv_2310_04471.auxMoveAlg_steps_le`,
  `Papers.arxiv_2310_04471.auxMoveAlg_steps_ge`,
  `Papers.arxiv_2310_04471.auxMoveAlg_steps_theta`.

## Source correspondence

- `sn-article.tex:124-185` (Section 4, Algorithm 1 `alg:MoveItem`):
  `auxMoveRelaxed`, `auxMovePrev`, `auxMoveFix`, `auxMoveOne`, `auxMoveAlg`,
  `auxMoveAlgMoves`, and all correctness and complexity theorems.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04471

open Optimization

section Phase1Relaxed

variable {ι κ : Type*} [Fintype ι]

/-- Advance the monotone 1-based bin pointer `last` while `bins[last]` exists and accommodates
item `i` by residual capacity (`inst.weight i ≤ inst.resCap bins[last]`). -/
noncomputable def advancePtr (inst : CBPPInstance ι κ) (bins : List (Finset ι)) (i : ι)
    (last : ℕ) : ℕ := by
  classical
  exact if h : last < bins.length then
    if inst.weight i ≤ inst.resCap bins[last] then
      advancePtr inst bins i (last + 1)
    else
      last
  else
    last
termination_by bins.length - last

/-- Definitional unfolding of `advancePtr`. -/
theorem advancePtr_def (inst : CBPPInstance ι κ) (bins : List (Finset ι)) (i : ι)
    (last : ℕ) :
    advancePtr inst bins i last =
      (by classical exact if h : last < bins.length then
        if inst.weight i ≤ inst.resCap bins[last] then
          advancePtr inst bins i (last + 1)
        else
          last
      else
        last) := by
  rw [advancePtr]

private lemma advancePtr_ge (inst : CBPPInstance ι κ) (bins : List (Finset ι)) (i : ι) :
    ∀ last : ℕ, last ≤ advancePtr inst bins i last := by
  intro last
  rw [advancePtr_def]
  split_ifs
  · have ih := advancePtr_ge inst bins i (last + 1); omega
  · exact le_rfl
  · exact le_rfl
termination_by last => bins.length - last

private lemma advancePtr_le_length (inst : CBPPInstance ι κ) (bins : List (Finset ι)) (i : ι) :
    ∀ last : ℕ, last ≤ bins.length → advancePtr inst bins i last ≤ bins.length := by
  intro last hlast
  rw [advancePtr_def]
  split_ifs
  · exact advancePtr_le_length inst bins i (last + 1) (by omega)
  · exact hlast
  · exact hlast
termination_by last => bins.length - last

private lemma advancePtr_fits_of_lt (inst : CBPPInstance ι κ) (bins : List (Finset ι)) (i : ι) :
    ∀ last k : ℕ, last ≤ k → k < advancePtr inst bins i last →
      ∃ hk : k < bins.length, inst.weight i ≤ inst.resCap bins[k] := by
  intro last k hlk hklt
  rw [advancePtr_def] at hklt
  split_ifs at hklt with h1 h2
  · rcases eq_or_lt_of_le hlk with rfl | hlt
    · exact ⟨h1, h2⟩
    · exact advancePtr_fits_of_lt inst bins i (last + 1) k hlt hklt
  · omega
  · omega
termination_by last => bins.length - last

private lemma advancePtr_stop (inst : CBPPInstance ι κ) (bins : List (Finset ι)) (i : ι) :
    ∀ last : ℕ, (h : advancePtr inst bins i last < bins.length) →
      inst.resCap (bins[advancePtr inst bins i last]'h) < inst.weight i := by
  intro last hlt
  have hdef := advancePtr_def inst bins i last
  by_cases h1 : last < bins.length
  · by_cases h2 : inst.weight i ≤ inst.resCap bins[last]
    · have hrec : advancePtr inst bins i last = advancePtr inst bins i (last + 1) := by
        rw [hdef]; split_ifs; rfl
      have hlt' : advancePtr inst bins i (last + 1) < bins.length := hrec ▸ hlt
      have hbin : bins[advancePtr inst bins i last]'hlt =
          bins[advancePtr inst bins i (last + 1)]'hlt' := by congr 1
      rw [hbin]
      exact advancePtr_stop inst bins i (last + 1) hlt'
    · have hrec : advancePtr inst bins i last = last := by
        rw [hdef]; split_ifs; rfl
      have hbin : bins[advancePtr inst bins i last]'hlt = bins[last]'h1 := by congr 1
      rw [hbin]
      exact lt_of_not_ge h2
  · have hrec : advancePtr inst bins i last = last := by
      rw [hdef]; split_ifs; rfl
    omega
termination_by last => bins.length - last

private lemma list_getElem_congr {α : Type*} (l : List α) {a b : ℕ}
    (ha : a < l.length) (hb : b < l.length) (hab : a = b) :
    l[a]'ha = l[b]'hb := by
  subst hab; rfl

private lemma pairwise_getElem_le_of_le {α : Type*} {R : α → α → Prop} {l : List α}
    (hp : l.Pairwise R) (hrefl : ∀ x, R x x) {a b : ℕ} (hab : a ≤ b) (hb : b < l.length) :
    R (l[a]'(by omega)) (l[b]'hb) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact hrefl _
  · exact (List.pairwise_iff_getElem.mp hp) a b (by omega) hb hlt

private lemma advancePtr_spec_of_prefix (inst : CBPPInstance ι κ) {bins : List (Finset ι)}
    (hbins : bins.Pairwise (fun A B ↦ inst.resCap B ≤ inst.resCap A))
    {i : ι} {last : ℕ} (hlast : last ≤ bins.length)
    (hpref : ∀ (k : ℕ) (hk : k < last), inst.weight i ≤ inst.resCap (bins[k]'(by omega))) :
    let t := advancePtr inst bins i last
    t ≤ bins.length ∧
      ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ bins.length),
        (inst.weight i ≤ inst.resCap (bins[r - 1]'(by omega)) ↔ r ≤ t) := by
  dsimp only
  set t := advancePtr inst bins i last
  have ht_le : t ≤ bins.length := advancePtr_le_length inst bins i last hlast
  refine ⟨ht_le, fun r hr1 hr2 ↦ ⟨fun hfit ↦ ?_, fun hrt ↦ ?_⟩⟩
  · by_contra hgt
    have hlt_bin : t < bins.length := by omega
    have hstop : inst.resCap (bins[t]'hlt_bin) < inst.weight i :=
      advancePtr_stop inst bins i last hlt_bin
    have hmono : inst.resCap (bins[r - 1]'(by omega)) ≤ inst.resCap (bins[t]'hlt_bin) :=
      pairwise_getElem_le_of_le hbins (fun _ ↦ le_rfl) (by omega) (by omega)
    linarith
  · by_cases hkl : r - 1 < last
    · exact hpref (r - 1) hkl
    · exact (advancePtr_fits_of_lt inst bins i last (r - 1) (by omega) (by omega)).2

/-- Exact specification of `advancePtr` starting from `0` when bins are sorted in non-increasing
order of residual capacity. -/
theorem advancePtr_spec (inst : CBPPInstance ι κ) {bins : List (Finset ι)}
    (hbins : bins.Pairwise (fun A B ↦ inst.resCap B ≤ inst.resCap A)) (i : ι) :
    let t := advancePtr inst bins i 0
    t ≤ bins.length ∧
      ∀ (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ bins.length),
        (inst.weight i ≤ inst.resCap (bins[r - 1]'(by omega)) ↔ r ≤ t) :=
  advancePtr_spec_of_prefix inst hbins (Nat.zero_le _) (fun _ hk ↦ by omega)

private noncomputable def auxMoveRelaxedAux (inst : CBPPInstance ι κ) (bins : List (Finset ι)) :
    ℕ → List ι → List ℕ × ℕ
  | _, [] => ([], 0)
  | last, i :: rest =>
    let next := advancePtr inst bins i last
    let step := 1 + (next - last)
    let res := auxMoveRelaxedAux inst bins next rest
    (next :: res.1, step + res.2)

/-- Relaxed two-pointer pass: computes the 1-based relaxed target bin indices `t₀` (`0` if no
bin fits by capacity) aligned with `items`. -/
noncomputable def auxMoveRelaxed (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) : List ℕ :=
  (auxMoveRelaxedAux inst bins 0 items).1

/-- Operational step count (outer item assignments plus inner pointer increments) executed by
`auxMoveRelaxed`. -/
noncomputable def auxMoveRelaxedSteps (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) : ℕ :=
  (auxMoveRelaxedAux inst bins 0 items).2

/-- Base identity of `auxMoveRelaxed` on an empty item list. -/
@[simp]
theorem auxMoveRelaxed_nil (inst : CBPPInstance ι κ) (bins : List (Finset ι)) :
    auxMoveRelaxed inst [] bins = [] := by
  rfl

/-- Base step count of `auxMoveRelaxedSteps` on an empty item list. -/
@[simp]
theorem auxMoveRelaxedSteps_nil (inst : CBPPInstance ι κ) (bins : List (Finset ι)) :
    auxMoveRelaxedSteps inst [] bins = 0 := by
  rfl

private lemma auxMoveRelaxedAux_length (inst : CBPPInstance ι κ) (bins : List (Finset ι)) :
    ∀ (last : ℕ) (items : List ι), (auxMoveRelaxedAux inst bins last items).1.length = items.length
  | _, [] => rfl
  | last, i :: rest => by
    simp only [auxMoveRelaxedAux, List.length_cons]
    exact congrArg Nat.succ (auxMoveRelaxedAux_length inst bins (advancePtr inst bins i last) rest)

/-- The relaxed target list has the same length as `items`. -/
@[simp]
theorem auxMoveRelaxed_length (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) :
    (auxMoveRelaxed inst items bins).length = items.length := by
  exact auxMoveRelaxedAux_length inst bins 0 items

private lemma auxMoveRelaxedAux_le_mem (inst : CBPPInstance ι κ) (bins : List (Finset ι)) :
    ∀ (last : ℕ) (items : List ι) {t : ℕ},
      t ∈ (auxMoveRelaxedAux inst bins last items).1 → last ≤ t
  | _, [], _, ht => by simp [auxMoveRelaxedAux] at ht
  | last, i :: rest, t, ht => by
    simp only [auxMoveRelaxedAux, List.mem_cons] at ht
    rcases ht with rfl | ht'
    · exact advancePtr_ge inst bins i last
    · exact le_trans (advancePtr_ge inst bins i last)
        (auxMoveRelaxedAux_le_mem inst bins (advancePtr inst bins i last) rest ht')

private lemma auxMoveRelaxedAux_mem_le_length (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) :
    ∀ (last : ℕ) (items : List ι), last ≤ bins.length →
      ∀ t ∈ (auxMoveRelaxedAux inst bins last items).1, t ≤ bins.length
  | _, [], _, _, ht => by simp [auxMoveRelaxedAux] at ht
  | last, i :: rest, hlast, t, ht => by
    simp only [auxMoveRelaxedAux, List.mem_cons] at ht
    have hnext : advancePtr inst bins i last ≤ bins.length :=
      advancePtr_le_length inst bins i last hlast
    rcases ht with rfl | ht'
    · exact hnext
    · exact auxMoveRelaxedAux_mem_le_length inst bins (advancePtr inst bins i last) rest hnext t ht'

/-- Every entry in `auxMoveRelaxed` is at most `bins.length`. -/
theorem auxMoveRelaxed_mem_le_length (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) {t : ℕ} (ht : t ∈ auxMoveRelaxed inst items bins) :
    t ≤ bins.length := by
  exact auxMoveRelaxedAux_mem_le_length inst bins 0 items (Nat.zero_le _) t ht

private lemma auxMoveRelaxedAux_mono (inst : CBPPInstance ι κ) (bins : List (Finset ι)) :
    ∀ (last : ℕ) (items : List ι) {p q : ℕ} (hpq : p ≤ q) (hq : q < items.length),
      ((auxMoveRelaxedAux inst bins last items).1)[p]'(by
        rw [auxMoveRelaxedAux_length]; omega) ≤
        ((auxMoveRelaxedAux inst bins last items).1)[q]'(by
          rw [auxMoveRelaxedAux_length]; exact hq)
  | _, [], _, _, _, hq => by simp at hq
  | _, _ :: _, 0, 0, _, _ => le_rfl
  | last, i :: rest, 0, q + 1, _, hq => by
    simp only [auxMoveRelaxedAux, List.getElem_cons_zero, List.getElem_cons_succ]
    refine auxMoveRelaxedAux_le_mem inst bins (advancePtr inst bins i last) rest ?_
    exact List.getElem_mem (by
      rw [auxMoveRelaxedAux_length]; simp only [List.length_cons] at hq; omega)
  | _, _ :: _, _ + 1, 0, hpq, _ => by omega
  | last, i :: rest, p + 1, q + 1, hpq, hq => by
    simp only [auxMoveRelaxedAux, List.getElem_cons_succ]
    simp only [List.length_cons] at hq
    exact auxMoveRelaxedAux_mono inst bins (advancePtr inst bins i last) rest
      (by omega) (by omega)

/-- Monotonicity of the relaxed two-pointer targets: earlier item positions receive bin indices
at most those of later item positions. -/
theorem auxMoveRelaxed_mono (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) {p q : ℕ} (hpq : p ≤ q) (hq : q < items.length) :
    (auxMoveRelaxed inst items bins)[p]'(by simp; omega) ≤
      (auxMoveRelaxed inst items bins)[q]'(by simp [hq]) := by
  exact auxMoveRelaxedAux_mono inst bins 0 items hpq hq

private lemma auxMoveRelaxedAux_spec (inst : CBPPInstance ι κ) {bins : List (Finset ι)}
    (hbins : bins.Pairwise (fun A B ↦ inst.resCap B ≤ inst.resCap A)) :
    ∀ (last : ℕ) (items : List ι) (hlast : last ≤ bins.length),
      items.Pairwise (fun a b ↦ inst.weight b ≤ inst.weight a) →
      (∀ x ∈ items, ∀ (k : ℕ) (hk : k < last),
        inst.weight x ≤ inst.resCap (bins[k]'(by omega))) →
      ∀ (idx : ℕ) (hidx : idx < items.length),
        let t := ((auxMoveRelaxedAux inst bins last items).1)[idx]'(by
          rw [auxMoveRelaxedAux_length]; exact hidx)
        t ≤ bins.length ∧
          ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ bins.length),
            (inst.weight (items[idx]'hidx) ≤ inst.resCap (bins[r - 1]'(by omega)) ↔ r ≤ t)
  | _, [], _, _, _, _, hidx => by simp at hidx
  | last, i :: rest, hlast, _, hpref, 0, _ => by
    simp only [auxMoveRelaxedAux, List.getElem_cons_zero]
    exact advancePtr_spec_of_prefix inst hbins hlast
      (fun k hk ↦ hpref i List.mem_cons_self k hk)
  | last, i :: rest, hlast, hitems, hpref, idx + 1, hidx => by
    rw [List.pairwise_cons] at hitems
    let next := advancePtr inst bins i last
    have hnext_le : next ≤ bins.length := advancePtr_le_length inst bins i last hlast
    have hpref_next :
        ∀ x ∈ rest, ∀ (k : ℕ) (hk : k < next),
          inst.weight x ≤ inst.resCap (bins[k]'(by omega)) := by
      intro x hx k hk
      have hwx : inst.weight x ≤ inst.weight i := hitems.1 x hx
      have hwi : inst.weight i ≤ inst.resCap (bins[k]'(by omega)) := by
        by_cases hkl : k < last
        · exact hpref i List.mem_cons_self k hkl
        · exact (advancePtr_fits_of_lt inst bins i last k (by omega) hk).2
      exact le_trans hwx hwi
    simp only [auxMoveRelaxedAux, List.getElem_cons_succ]
    simp only [List.length_cons] at hidx
    exact auxMoveRelaxedAux_spec inst hbins next rest hnext_le hitems.2 hpref_next idx (by omega)

/-- Optimality of the relaxed two-pointer pass: when items are sorted in non-increasing order of
weight and bins in non-increasing order of residual capacity, `t₀(idx)` is the exact largest
1-based index `r ∈ [1, bins.length]` where `items[idx]` fits by weight (or `0` iff none fits).
-/
theorem auxMoveRelaxed_spec (inst : CBPPInstance ι κ) {items : List ι} {bins : List (Finset ι)}
    (hitems : items.Pairwise (fun a b ↦ inst.weight b ≤ inst.weight a))
    (hbins : bins.Pairwise (fun A B ↦ inst.resCap B ≤ inst.resCap A))
    {idx : ℕ} (hidx : idx < items.length) :
    let t := (auxMoveRelaxed inst items bins)[idx]'(by simp [hidx])
    t ≤ bins.length ∧
      ∀ (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ bins.length),
        (inst.weight (items[idx]'hidx) ≤ inst.resCap (bins[r - 1]'(by omega)) ↔ r ≤ t) := by
  exact auxMoveRelaxedAux_spec inst hbins 0 items (Nat.zero_le _) hitems
    (fun _ _ _ hk ↦ by omega) idx hidx

/-- Under sorted items and bins, each entry of `auxMoveRelaxed` coincides with the single-item
pointer advance from `0`. -/
theorem auxMoveRelaxed_eq_advancePtr (inst : CBPPInstance ι κ) {items : List ι}
    {bins : List (Finset ι)}
    (hitems : items.Pairwise (fun a b ↦ inst.weight b ≤ inst.weight a))
    (hbins : bins.Pairwise (fun A B ↦ inst.resCap B ≤ inst.resCap A))
    {idx : ℕ} (hidx : idx < items.length) :
    (auxMoveRelaxed inst items bins)[idx]'(by simp [hidx]) =
      advancePtr inst bins (items[idx]'hidx) 0 := by
  have h1 := auxMoveRelaxed_spec inst hitems hbins hidx
  have h2 := advancePtr_spec inst hbins (items[idx]'hidx)
  dsimp only at h1 h2
  set a := (auxMoveRelaxed inst items bins)[idx]'(by simp [hidx])
  set b := advancePtr inst bins (items[idx]'hidx) 0
  apply le_antisymm
  · by_cases ha : a = 0
    · omega
    · exact (h2.2 a (by omega) h1.1).mp ((h1.2 a (by omega) h1.1).mpr le_rfl)
  · by_cases hb : b = 0
    · omega
    · exact (h1.2 b (by omega) h2.1).mp ((h2.2 b (by omega) h2.1).mpr le_rfl)

private lemma auxMoveRelaxedAux_steps_le (inst : CBPPInstance ι κ) (bins : List (Finset ι)) :
    ∀ (last : ℕ) (items : List ι), last ≤ bins.length →
      (auxMoveRelaxedAux inst bins last items).2 + last ≤ items.length + bins.length
  | last, [], hlast => by simp only [auxMoveRelaxedAux, List.length_nil]; omega
  | last, i :: rest, hlast => by
    simp only [auxMoveRelaxedAux, List.length_cons]
    have hge : last ≤ advancePtr inst bins i last := advancePtr_ge inst bins i last
    have hle : advancePtr inst bins i last ≤ bins.length :=
      advancePtr_le_length inst bins i last hlast
    have ih := auxMoveRelaxedAux_steps_le inst bins (advancePtr inst bins i last) rest hle
    omega

/-- Linear step bound for the relaxed two-pointer pass: `≤ items.length + bins.length`. -/
theorem auxMoveRelaxed_steps_le (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) :
    auxMoveRelaxedSteps inst items bins ≤ items.length + bins.length := by
  exact auxMoveRelaxedAux_steps_le inst bins 0 items (Nat.zero_le _)

private lemma auxMoveRelaxedAux_steps_ge (inst : CBPPInstance ι κ) (bins : List (Finset ι)) :
    ∀ (last : ℕ) (items : List ι), items.length ≤ (auxMoveRelaxedAux inst bins last items).2
  | _, [] => by simp [auxMoveRelaxedAux]
  | last, i :: rest => by
    simp only [auxMoveRelaxedAux, List.length_cons]
    have ih := auxMoveRelaxedAux_steps_ge inst bins (advancePtr inst bins i last) rest
    omega

/-- Matching linear lower bound for the relaxed two-pointer pass:
`items.length ≤ auxMoveRelaxedSteps inst items bins`. -/
theorem auxMoveRelaxed_steps_ge (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) :
    items.length ≤ auxMoveRelaxedSteps inst items bins :=
  auxMoveRelaxedAux_steps_ge inst bins 0 items

end Phase1Relaxed

section Phase2Prev

variable {ι κ : Type*} [Fintype ι]

private noncomputable def auxMovePrevAux (inst : CBPPInstance ι κ) (bins : List (Finset ι)) :
    ℕ → List ℕ × ℕ
  | 0 => ([0], 0)
  | 1 => ([0, 0], 1)
  | k + 2 =>
    let res := auxMovePrevAux inst bins (k + 1)
    let tj := (bins[k + 1]?).bind fun B ↦ B.tightColor inst.color
    let tj1 := (bins[k]?).bind fun B ↦ B.tightColor inst.color
    let pj := by
      classical
      exact if tj ≠ none ∧ tj = tj1 then res.1.headD 0 else k + 1
    (pj :: res.1, res.2 + 1)

/-- Dynamic-programming jump vector `prev` of length `bins.length + 1` for 1-based bin indices
`1 .. bins.length` (with `prev[0] = 0`). -/
noncomputable def auxMovePrev (inst : CBPPInstance ι κ) (bins : List (Finset ι)) : List ℕ :=
  (auxMovePrevAux inst bins bins.length).1.reverse

/-- Number of DP initialization and transition steps executed by `auxMovePrev`. -/
noncomputable def auxMovePrevSteps (inst : CBPPInstance ι κ) (bins : List (Finset ι)) : ℕ :=
  (auxMovePrevAux inst bins bins.length).2

private lemma auxMovePrevAux_length (inst : CBPPInstance ι κ) (bins : List (Finset ι)) :
    ∀ n : ℕ, (auxMovePrevAux inst bins n).1.length = n + 1
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    simp only [auxMovePrevAux, List.length_cons]
    exact congrArg Nat.succ (auxMovePrevAux_length inst bins (k + 1))

private lemma auxMovePrevAux_steps (inst : CBPPInstance ι κ) (bins : List (Finset ι)) :
    ∀ n : ℕ, (auxMovePrevAux inst bins n).2 = n
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    simp only [auxMovePrevAux]
    exact congrArg Nat.succ (auxMovePrevAux_steps inst bins (k + 1))

/-- Length of `auxMovePrev` equals `bins.length + 1`. -/
@[simp]
theorem auxMovePrev_length (inst : CBPPInstance ι κ) (bins : List (Finset ι)) :
    (auxMovePrev inst bins).length = bins.length + 1 := by
  change (auxMovePrevAux inst bins bins.length).1.reverse.length = bins.length + 1
  rw [List.length_reverse, auxMovePrevAux_length]

/-- Step bound for computing `auxMovePrev`: at most `bins.length` steps. -/
theorem auxMovePrev_steps_le (inst : CBPPInstance ι κ) (bins : List (Finset ι)) :
    auxMovePrevSteps inst bins ≤ bins.length := by
  change (auxMovePrevAux inst bins bins.length).2 ≤ bins.length
  rw [auxMovePrevAux_steps]

/-- Exact step count for computing `auxMovePrev`: `auxMovePrevSteps inst bins = bins.length`. -/
theorem auxMovePrevSteps_eq (inst : CBPPInstance ι κ) (bins : List (Finset ι)) :
    auxMovePrevSteps inst bins = bins.length :=
  auxMovePrevAux_steps inst bins bins.length

private lemma auxMovePrevAux_prefix (inst : CBPPInstance ι κ) (bins : List (Finset ι)) :
    ∀ (m n : ℕ) (hmn : m ≤ n),
      ((auxMovePrevAux inst bins n).1.reverse)[m]'(by
        rw [List.length_reverse, auxMovePrevAux_length]; omega) =
        ((auxMovePrevAux inst bins m).1.reverse)[m]'(by
          rw [List.length_reverse, auxMovePrevAux_length]; omega)
  | 0, 0, _ => rfl
  | 1, 1, _ => rfl
  | _ + 2, 0, hmn => by omega
  | _ + 2, 1, hmn => by omega
  | m, n + 1, hmn => by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hrev : ∃ p, (auxMovePrevAux inst bins (n + 1)).1.reverse =
          (auxMovePrevAux inst bins n).1.reverse ++ [p] := by
        cases n with
        | zero => exact ⟨0, rfl⟩
        | succ _ => exact ⟨_, List.reverse_cons⟩
      rcases hrev with ⟨p, hp⟩
      have hm_lt : m < (auxMovePrevAux inst bins n).1.reverse.length := by
        rw [List.length_reverse, auxMovePrevAux_length]; omega
      have h1 : ((auxMovePrevAux inst bins (n + 1)).1.reverse)[m]'(by
          rw [List.length_reverse, auxMovePrevAux_length]; omega) =
          ((auxMovePrevAux inst bins n).1.reverse)[m]'hm_lt := by
        simp only [hp]
        exact List.getElem_append_left hm_lt
      rw [h1]
      exact auxMovePrevAux_prefix inst bins m n (by omega)

private lemma list_headD_eq_reverse_getElem :
    ∀ (n : ℕ) (l : List ℕ) (hl : l.length = n + 1),
      l.headD 0 = l.reverse[n]'(by rw [List.length_reverse, hl]; exact Nat.lt_succ_self n)
  | _, [], hl => by simp at hl
  | n, hd :: tl, hl => by
    have htl : tl.length = n := Nat.succ.inj hl
    simp only [List.headD_cons, List.reverse_cons, List.getElem_append_right, List.length_reverse,
      htl, le_refl, Nat.sub_self, List.getElem_singleton]

private lemma auxMovePrevAux_headD_eq (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (n : ℕ) :
    (auxMovePrevAux inst bins n).1.headD 0 =
      ((auxMovePrevAux inst bins n).1.reverse)[n]'(by
        rw [List.length_reverse, auxMovePrevAux_length]; omega) :=
  list_headD_eq_reverse_getElem n _ (auxMovePrevAux_length inst bins n)

/-- Base entry `prev[0] = 0`. -/
@[simp]
theorem auxMovePrev_zero (inst : CBPPInstance ι κ) (bins : List (Finset ι)) :
    (auxMovePrev inst bins)[0]'(by simp) = 0 := by
  exact auxMovePrevAux_prefix inst bins 0 bins.length (Nat.zero_le _)

/-- Base entry `prev[1] = 0` when `1 ≤ bins.length`. -/
@[simp]
theorem auxMovePrev_one (inst : CBPPInstance ι κ) {bins : List (Finset ι)}
    (h1 : 1 ≤ bins.length) :
    (auxMovePrev inst bins)[1]'(by simp; omega) = 0 := by
  exact auxMovePrevAux_prefix inst bins 1 bins.length h1

private lemma auxMovePrevAux_succ_getElem (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (k : ℕ) (hk : k + 2 ≤ bins.length) :
    ((auxMovePrevAux inst bins (k + 2)).1.reverse)[k + 2]'(by
      rw [List.length_reverse, auxMovePrevAux_length]; omega) =
      by classical exact
        if (bins[k + 1]'(by omega)).tightColor inst.color ≠ none ∧
            (bins[k + 1]'(by omega)).tightColor inst.color =
              (bins[k]'(by omega)).tightColor inst.color
        then (auxMovePrevAux inst bins (k + 1)).1.headD 0
        else k + 1 := by
  classical
  have h1 : bins[k + 1]? = some (bins[k + 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have h0 : bins[k]? = some (bins[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hlen : (auxMovePrevAux inst bins (k + 1)).1.reverse.length = k + 2 := by
    rw [List.length_reverse, auxMovePrevAux_length]
  simp only [auxMovePrevAux, List.reverse_cons, List.getElem_append_right, hlen, le_refl,
    Nat.sub_self, List.getElem_singleton, h1, h0, Option.bind_some]

/-- DP recurrence for `prev[j]` at `2 ≤ j ≤ bins.length`. -/
theorem auxMovePrev_succ (inst : CBPPInstance ι κ) {bins : List (Finset ι)} {j : ℕ}
    (hj2 : 2 ≤ j) (hjb : j ≤ bins.length) :
    (auxMovePrev inst bins)[j]'(by simp; omega) =
      by classical exact
        if (bins[j - 1]'(by omega)).tightColor inst.color ≠ none ∧
            (bins[j - 1]'(by omega)).tightColor inst.color =
              (bins[j - 2]'(by omega)).tightColor inst.color
        then (auxMovePrev inst bins)[j - 1]'(by simp; omega)
        else j - 1 := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  have hpref := auxMovePrevAux_prefix inst bins (k + 2) bins.length hjb
  have hpref1 := auxMovePrevAux_prefix inst bins (k + 1) bins.length (by omega)
  have hhead := auxMovePrevAux_headD_eq inst bins (k + 1)
  have hstep := auxMovePrevAux_succ_getElem inst bins k hjb
  change ((auxMovePrevAux inst bins bins.length).1.reverse)[k + 2]'(by
      rw [List.length_reverse, auxMovePrevAux_length]; omega) = _
  rw [hpref, hstep, hhead]
  change (if _ then ((auxMovePrevAux inst bins (k + 1)).1.reverse)[k + 1]'(by
      rw [List.length_reverse, auxMovePrevAux_length]; omega) else k + 1) =
    if _ then ((auxMovePrevAux inst bins bins.length).1.reverse)[k + 1]'(by
      rw [List.length_reverse, auxMovePrevAux_length]; omega) else k + 1
  rw [hpref1]
  rfl

/-- Strict descent of `prev`: `prev[j] < j` for every 1-based index `1 ≤ j ≤ bins.length`. -/
theorem auxMovePrev_lt (inst : CBPPInstance ι κ) (bins : List (Finset ι)) {j : ℕ}
    (hj1 : 1 ≤ j) (hjb : j ≤ bins.length) :
    (auxMovePrev inst bins)[j]'(by simp; omega) < j := by
  induction j with
  | zero => omega
  | succ j' ih =>
    cases j' with
    | zero => rw [auxMovePrev_one inst hjb]; omega
    | succ m =>
      rw [auxMovePrev_succ inst (by omega) hjb]
      split_ifs
      · exact lt_trans (ih (by omega) (by omega)) (Nat.lt_succ_self (m + 1))
      · omega

/-- Tight-color separation: if bin `j` has tight color `some g`, then `prev[j]` is either `0`
or points to a bin whose tight color differs from `some g`. -/
theorem auxMovePrev_tight_ne (inst : CBPPInstance ι κ) (bins : List (Finset ι)) {j : ℕ}
    (hj1 : 1 ≤ j) (hjb : j ≤ bins.length) {g : κ}
    (htight : (bins[j - 1]'(by omega)).tightColor inst.color = some g) :
    (auxMovePrev inst bins)[j]'(by simp; omega) = 0 ∨
      (bins[(auxMovePrev inst bins)[j]'(by simp; omega) - 1]'(by
        have := auxMovePrev_lt inst bins hj1 hjb; omega)).tightColor inst.color ≠ some g := by
  classical
  induction j with
  | zero => omega
  | succ j' ih =>
    cases j' with
    | zero => exact Or.inl (auxMovePrev_one inst hjb)
    | succ m =>
      have hsucc := auxMovePrev_succ inst (by omega) hjb
      simp only [Nat.add_sub_cancel] at hsucc
      by_cases hcond : (bins[m + 1]'(by omega)).tightColor inst.color ≠ none ∧
          (bins[m + 1]'(by omega)).tightColor inst.color =
            (bins[m]'(by omega)).tightColor inst.color
      · have hprev_eq : (auxMovePrev inst bins)[m + 2]'(by simp; omega) =
            (auxMovePrev inst bins)[m + 1]'(by simp; omega) := by
          rw [hsucc]; split_ifs <;> first | rfl | contradiction
        have htight' : (bins[m]'(by omega)).tightColor inst.color = some g := by
          rw [← hcond.2]; exact htight
        rcases ih (by omega) (by omega) htight' with h0 | hne
        · exact Or.inl (hprev_eq.trans h0)
        · refine Or.inr ?_
          have hlt2 : (auxMovePrev inst bins)[m + 2]'(by simp; omega) < m + 2 :=
            auxMovePrev_lt inst bins (by omega) (by omega)
          have hlt1 : (auxMovePrev inst bins)[m + 1]'(by simp; omega) < m + 1 :=
            auxMovePrev_lt inst bins (by omega) (by omega)
          have hbin : bins[(auxMovePrev inst bins)[m + 2]'(by simp; omega) - 1]'(by omega) =
              bins[(auxMovePrev inst bins)[m + 1]'(by simp; omega) - 1]'(by omega) :=
            list_getElem_congr bins _ _ (by rw [hprev_eq])
          rw [hbin]
          exact hne
      · have hprev_eq : (auxMovePrev inst bins)[m + 2]'(by simp; omega) = m + 1 := by
          rw [hsucc]; split_ifs <;> first | rfl | contradiction
        have hne_none : (bins[m + 1]'(by omega)).tightColor inst.color ≠ none := by
          rw [show (bins[m + 1]'(by omega)).tightColor inst.color = some g from htight]
          exact Option.some_ne_none g
        have hne_prev : (bins[m + 1]'(by omega)).tightColor inst.color ≠
            (bins[m]'(by omega)).tightColor inst.color :=
          fun heq ↦ hcond ⟨hne_none, heq⟩
        have hne_g : (bins[m]'(by omega)).tightColor inst.color ≠ some g := fun hsame ↦
          hne_prev (htight.trans hsame.symm)
        refine Or.inr ?_
        have hbin : bins[(auxMovePrev inst bins)[m + 2]'(by simp; omega) - 1]'(by
            have := auxMovePrev_lt inst bins hj1 hjb; omega) =
            bins[m]'(by omega) := by
          congr 1; omega
        rw [hbin]
        exact hne_g

/-- Intermediate tight-color invariance: every bin strictly between `prev[j]` and `j` shares
the tight color `some g` of bin `j`. -/
theorem auxMovePrev_skip_tight (inst : CBPPInstance ι κ) (bins : List (Finset ι)) {j : ℕ}
    (hj1 : 1 ≤ j) (hjb : j ≤ bins.length) {g : κ}
    (htight : (bins[j - 1]'(by omega)).tightColor inst.color = some g)
    {r : ℕ} (hr1 : (auxMovePrev inst bins)[j]'(by simp; omega) < r) (hr2 : r ≤ j) :
    (bins[r - 1]'(by omega)).tightColor inst.color = some g := by
  classical
  induction j with
  | zero => omega
  | succ j' ih =>
    cases j' with
    | zero =>
      have : r = 1 := by omega
      subst this; exact htight
    | succ m =>
      rcases eq_or_lt_of_le hr2 with rfl | hr_lt
      · exact htight
      · have hsucc := auxMovePrev_succ inst (by omega) hjb
        simp only [Nat.add_sub_cancel] at hsucc
        by_cases hcond : (bins[m + 1]'(by omega)).tightColor inst.color ≠ none ∧
            (bins[m + 1]'(by omega)).tightColor inst.color =
              (bins[m]'(by omega)).tightColor inst.color
        · have hprev_eq : (auxMovePrev inst bins)[m + 2]'(by simp; omega) =
              (auxMovePrev inst bins)[m + 1]'(by simp; omega) := by
            rw [hsucc]; split_ifs <;> first | rfl | contradiction
          have htight' : (bins[m]'(by omega)).tightColor inst.color = some g := by
            rw [← hcond.2]; exact htight
          exact ih (by omega) (by omega) htight' (hprev_eq ▸ hr1) (by omega)
        · have hprev_eq : (auxMovePrev inst bins)[m + 2]'(by simp; omega) = m + 1 := by
            rw [hsucc]; split_ifs <;> first | rfl | contradiction
          rw [hprev_eq] at hr1
          omega

end Phase2Prev

section Phase3Fix

variable {ι κ : Type*} [Fintype ι]

/-- Result of applying the correction pass to a single item: the final 1-based destination bin
index (`0` if none) and counts of exclusion decrements and tight-color jumps fired. -/
@[ext]
structure AuxFixResult where
  /-- Final 1-based destination bin index (`0` if invalid/none). -/
  target : ℕ
  /-- Number of times the exclusion decrement `t = exclBin i` fired. -/
  exclCount : ℕ
  /-- Number of times the tight-color jump `t ← prev[t]` fired. -/
  tightCount : ℕ

/-- Total number of corrections fired in an `AuxFixResult`. -/
@[expose] def AuxFixResult.corrCount (r : AuxFixResult) : ℕ :=
  r.exclCount + r.tightCount

/-- Definitional formula for `AuxFixResult.corrCount`. -/
theorem AuxFixResult.corrCount_def :
    AuxFixResult.corrCount = fun r : AuxFixResult ↦ r.exclCount + r.tightCount :=
  rfl

/-- Evaluation of `AuxFixResult.corrCount`. -/
@[simp]
theorem AuxFixResult.corrCount_apply (r : AuxFixResult) :
    r.corrCount = r.exclCount + r.tightCount :=
  rfl

/-- One round of the correction loop: conditionally decrements `t` when `t = excl ≠ 0`, then
conditionally jumps to `prev[t]` when `t ≠ 0` and `bins[t - 1]` has tight color `some col`. -/
noncomputable def auxMoveFixRound (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (prev : List ℕ) (excl : ℕ) (col : κ) (t : ℕ) : AuxFixResult := by
  classical
  let hitExcl : Prop := t ≠ 0 ∧ t = excl
  let t1 := if hitExcl then t - 1 else t
  let e1 := if hitExcl then 1 else 0
  let hitTight : Prop :=
    t1 ≠ 0 ∧ (bins[t1 - 1]?).bind (fun B ↦ B.tightColor inst.color) = some col
  let t2 := if hitTight then prev.getD t1 0 else t1
  let c2 := if hitTight then 1 else 0
  exact ⟨t2, e1, c2⟩

/-- Definitional formula for `auxMoveFixRound`. -/
theorem auxMoveFixRound_def (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (prev : List ℕ) (excl : ℕ) (col : κ) (t : ℕ) :
    auxMoveFixRound inst bins prev excl col t =
      (by classical exact
        let hitExcl : Prop := t ≠ 0 ∧ t = excl
        let t1 := if hitExcl then t - 1 else t
        let e1 := if hitExcl then 1 else 0
        let hitTight : Prop :=
          t1 ≠ 0 ∧ (bins[t1 - 1]?).bind (fun B ↦ B.tightColor inst.color) = some col
        let t2 := if hitTight then prev.getD t1 0 else t1
        let c2 := if hitTight then 1 else 0
        ⟨t2, e1, c2⟩) := by
  rw [auxMoveFixRound]

/-- Two-round correction pass for item `i` starting from relaxed 1-based index `t₀`. -/
noncomputable def auxMoveFix (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (prev : List ℕ) (exclBin : ι → ℕ) (i : ι) (t₀ : ℕ) : AuxFixResult :=
  let r1 := auxMoveFixRound inst bins prev (exclBin i) (inst.color i) t₀
  let r2 := auxMoveFixRound inst bins prev (exclBin i) (inst.color i) r1.target
  ⟨r2.target, r1.exclCount + r2.exclCount, r1.tightCount + r2.tightCount⟩

/-- Definitional formula for `auxMoveFix`. -/
theorem auxMoveFix_def (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (prev : List ℕ) (exclBin : ι → ℕ) (i : ι) (t₀ : ℕ) :
    auxMoveFix inst bins prev exclBin i t₀ =
      let r1 := auxMoveFixRound inst bins prev (exclBin i) (inst.color i) t₀
      let r2 := auxMoveFixRound inst bins prev (exclBin i) (inst.color i) r1.target
      ⟨r2.target, r1.exclCount + r2.exclCount, r1.tightCount + r2.tightCount⟩ := by
  rw [auxMoveFix]

private lemma auxMoveFixRound_inv (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (excl : ℕ) (col : κ) {t : ℕ} (ht : t ≤ bins.length) :
    let res := auxMoveFixRound inst bins (auxMovePrev inst bins) excl col t
    res.target ≤ t ∧
      res.exclCount ≤ 1 ∧
      res.tightCount ≤ 1 ∧
      (res.exclCount = 1 → res.target < excl) ∧
      (res.target = 0 ∨ ∀ (h : 1 ≤ res.target ∧ res.target ≤ bins.length),
        (bins[res.target - 1]'(by omega)).tightColor inst.color ≠ some col) ∧
      ((t = 0 ∨ t ≠ excl) →
        (t = 0 ∨ ∀ (h : 1 ≤ t ∧ t ≤ bins.length),
          (bins[t - 1]'(by omega)).tightColor inst.color ≠ some col) →
        res.target = t ∧ res.exclCount = 0 ∧ res.tightCount = 0) ∧
      (∀ (r : ℕ) (hr1 : res.target < r) (hr2 : r ≤ t),
        r = excl ∨ (bins[r - 1]'(by omega)).tightColor inst.color = some col) := by
  classical
  dsimp only
  set prev := auxMovePrev inst bins
  set res := auxMoveFixRound inst bins prev excl col t
  let hitExcl : Prop := t ≠ 0 ∧ t = excl
  let t1 := if hitExcl then t - 1 else t
  let e1 := if hitExcl then 1 else 0
  let hitTight : Prop :=
    t1 ≠ 0 ∧ (bins[t1 - 1]?).bind (fun B ↦ B.tightColor inst.color) = some col
  let t2 := if hitTight then prev.getD t1 0 else t1
  let c2 := if hitTight then 1 else 0
  have hdef : res = ⟨t2, e1, c2⟩ := auxMoveFixRound_def inst bins prev excl col t
  have ht_eq : res.target = t2 := congrArg AuxFixResult.target hdef
  have he_eq : res.exclCount = e1 := congrArg AuxFixResult.exclCount hdef
  have hc_eq : res.tightCount = c2 := congrArg AuxFixResult.tightCount hdef
  have ht1_le : t1 ≤ t := by dsimp only [t1]; split_ifs <;> omega
  have ht1_len : t1 ≤ bins.length := le_trans ht1_le ht
  have he1_le : e1 ≤ 1 := by dsimp only [e1]; split_ifs <;> omega
  have hc2_le : c2 ≤ 1 := by dsimp only [c2]; split_ifs <;> omega
  have he1_excl : e1 = 1 → t1 < excl := by
    intro he; dsimp only [e1, t1, hitExcl] at he ⊢; split_ifs at he ⊢; omega
  have ht2_le_t1 : t2 ≤ t1 := by
    dsimp only [t2]
    split_ifs with h
    · have hlen_p : t1 < prev.length := by simp [prev]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_p, Option.getD_some]
      exact le_of_lt (auxMovePrev_lt inst bins (by omega) ht1_len)
    · exact le_rfl
  have ht2_le : t2 ≤ t := le_trans ht2_le_t1 ht1_le
  have ht2_tight : t2 = 0 ∨ ∀ (h : 1 ≤ t2 ∧ t2 ≤ bins.length),
      (bins[t2 - 1]'(by omega)).tightColor inst.color ≠ some col := by
    dsimp only [t2]
    split_ifs with h
    · have hbin : bins[t1 - 1]? = some (bins[t1 - 1]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      have htc : (bins[t1 - 1]'(by omega)).tightColor inst.color = some col := by
        simpa [hbin] using h.2
      have hlen_p : t1 < prev.length := by simp [prev]; omega
      have hget : prev.getD t1 0 = (auxMovePrev inst bins)[t1]'(by simp; omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_p, Option.getD_some]
      rcases auxMovePrev_tight_ne inst bins (by omega) ht1_len htc with h0 | hne
      · exact Or.inl (hget.trans h0)
      · refine Or.inr fun _ ↦ ?_
        have hlt_p := auxMovePrev_lt inst bins (by omega) ht1_len
        have hbin2 : bins[prev.getD t1 0 - 1]'(by omega) =
            bins[(auxMovePrev inst bins)[t1]'(by simp; omega) - 1]'(by omega) :=
          list_getElem_congr bins _ _ (by rw [hget])
        rw [hbin2]
        exact hne
    · by_cases ht1_0 : t1 = 0
      · exact Or.inl ht1_0
      · refine Or.inr fun _ ↦ ?_
        have hbin : bins[t1 - 1]? = some (bins[t1 - 1]'(by omega)) :=
          List.getElem?_eq_getElem (by omega)
        exact fun hbad ↦ h ⟨ht1_0, by simpa [hbin] using hbad⟩
  have hnoop : (t = 0 ∨ t ≠ excl) →
      (t = 0 ∨ ∀ (h : 1 ≤ t ∧ t ≤ bins.length),
        (bins[t - 1]'(by omega)).tightColor inst.color ≠ some col) →
      t2 = t ∧ e1 = 0 ∧ c2 = 0 := by
    intro hne hnt
    have hnot1 : ¬ hitExcl := fun ⟨h0, heq⟩ ↦ hne.elim h0 (· heq)
    have ht1_eq : t1 = t := ite_eq_right hnot1
    have he1_eq : e1 = 0 := ite_eq_right hnot1
    have hnot2 : ¬ hitTight := by
      rintro ⟨h0, htc⟩
      rw [ht1_eq] at h0 htc
      rcases hnt with rfl | hnt'
      · exact h0 rfl
      · have hbin : bins[t - 1]? = some (bins[t - 1]'(by omega)) :=
          List.getElem?_eq_getElem (by omega)
        exact hnt' ⟨by omega, ht⟩ (by simpa [hbin] using htc)
    exact ⟨(ite_eq_right hnot2).trans ht1_eq, he1_eq, ite_eq_right hnot2⟩
  have hskip : ∀ (r : ℕ) (_ : t2 < r) (_ : r ≤ t),
      r = excl ∨ (bins[r - 1]'(by omega)).tightColor inst.color = some col := by
    intro r hr1 hr2
    by_cases hr_le_t1 : r ≤ t1
    · dsimp only [t2] at hr1
      split_ifs at hr1 with h
      · have hbin : bins[t1 - 1]? = some (bins[t1 - 1]'(by omega)) :=
          List.getElem?_eq_getElem (by omega)
        have htc : (bins[t1 - 1]'(by omega)).tightColor inst.color = some col := by
          simpa [hbin] using h.2
        have hlen_p : t1 < prev.length := by simp [prev]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_p, Option.getD_some] at hr1
        exact Or.inr (auxMovePrev_skip_tight inst bins (by omega) ht1_len htc hr1 hr_le_t1)
      · omega
    · dsimp only [t1] at hr_le_t1
      split_ifs at hr_le_t1 with h
      · exact Or.inl (by omega)
      · omega
  refine ⟨ht_eq ▸ ht2_le, he_eq ▸ he1_le, hc_eq ▸ hc2_le, ?_, ?_, ?_, ?_⟩
  · intro he
    rw [he_eq] at he
    exact ht_eq ▸ lt_of_le_of_lt ht2_le_t1 (he1_excl he)
  · rcases ht2_tight with h0 | hnt
    · exact Or.inl (ht_eq.trans h0)
    · refine Or.inr fun h ↦ ?_
      have ht2_ge : 1 ≤ t2 := ht_eq ▸ h.1
      have ht2_le_len : t2 ≤ bins.length := ht_eq ▸ h.2
      have hbin : bins[res.target - 1]'(by omega) = bins[t2 - 1]'(by omega) :=
        list_getElem_congr bins _ _ (by rw [ht_eq])
      rw [hbin]
      exact hnt ⟨ht2_ge, ht2_le_len⟩
  · intro hne hnt
    obtain ⟨h1, h2, h3⟩ := hnoop hne hnt
    exact ⟨ht_eq.trans h1, he_eq.trans h2, hc_eq.trans h3⟩
  · intro r hr1 hr2
    exact hskip r (ht_eq ▸ hr1) hr2

private lemma auxMoveFix_inv (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (exclBin : ι → ℕ) (i : ι) {t₀ : ℕ} (ht₀ : t₀ ≤ bins.length) :
    let res := auxMoveFix inst bins (auxMovePrev inst bins) exclBin i t₀
    res.target ≤ t₀ ∧
      res.exclCount ≤ 1 ∧
      res.tightCount ≤ 2 ∧
      (res.target = 0 ∨ res.target ≠ exclBin i) ∧
      (res.target = 0 ∨ ∀ (h : 1 ≤ res.target ∧ res.target ≤ bins.length),
        (bins[res.target - 1]'(by omega)).tightColor inst.color ≠ some (inst.color i)) ∧
      (∀ (r : ℕ) (hr1 : res.target < r) (hr2 : r ≤ t₀),
        r = exclBin i ∨ (bins[r - 1]'(by omega)).tightColor inst.color = some (inst.color i)) := by
  dsimp only
  set prev := auxMovePrev inst bins
  set res := auxMoveFix inst bins prev exclBin i t₀
  set r1 := auxMoveFixRound inst bins prev (exclBin i) (inst.color i) t₀
  set r2 := auxMoveFixRound inst bins prev (exclBin i) (inst.color i) r1.target
  have hdef :
      res = ⟨r2.target, r1.exclCount + r2.exclCount, r1.tightCount + r2.tightCount⟩ := by
    simp only [res, r1, r2, prev, auxMoveFix_def]
  have ht_eq : res.target = r2.target := by rw [hdef]
  have he_eq : res.exclCount = r1.exclCount + r2.exclCount := by rw [hdef]
  have hc_eq : res.tightCount = r1.tightCount + r2.tightCount := by rw [hdef]
  obtain ⟨ht1_le, he1_le, hc1_le, he1_excl, ht1_tight, _, h1_skip⟩ :=
    auxMoveFixRound_inv inst bins (exclBin i) (inst.color i) ht₀
  have ht1_le' : r1.target ≤ t₀ := ht1_le
  have he1_le' : r1.exclCount ≤ 1 := he1_le
  have hc1_le' : r1.tightCount ≤ 1 := hc1_le
  have hr1_len : r1.target ≤ bins.length := le_trans ht1_le' ht₀
  obtain ⟨ht2_le, he2_le, hc2_le, he2_excl, ht2_tight, h2_noop, h2_skip⟩ :=
    auxMoveFixRound_inv inst bins (exclBin i) (inst.color i) hr1_len
  have ht2_le' : r2.target ≤ r1.target := ht2_le
  have he2_le' : r2.exclCount ≤ 1 := he2_le
  have hc2_le' : r2.tightCount ≤ 1 := hc2_le
  have hexcl_le : r1.exclCount + r2.exclCount ≤ 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he1_le' with h0 | h1e
    · omega
    · have hnoop : r2.target = r1.target ∧ r2.exclCount = 0 ∧ r2.tightCount = 0 :=
        h2_noop (Or.inr (ne_of_lt (he1_excl h1e))) ht1_tight
      omega
  have hne_excl : r2.target = 0 ∨ r2.target ≠ exclBin i := by
    by_cases hcond : r1.target = 0 ∨ r1.target ≠ exclBin i
    · have hnoop : r2.target = r1.target ∧ r2.exclCount = 0 ∧ r2.tightCount = 0 :=
        h2_noop hcond ht1_tight
      rw [hnoop.1]; exact hcond
    · push Not at hcond
      have he2 : r2.exclCount = 1 := by
        dsimp only [r2]
        rw [auxMoveFixRound_def]; dsimp only; classical
        rw [ite_eq_left hcond]
      exact Or.inr (ne_of_lt (he2_excl he2))
  have hskip : ∀ (r : ℕ) (_ : r2.target < r) (_ : r ≤ t₀),
      r = exclBin i ∨ (bins[r - 1]'(by omega)).tightColor inst.color = some (inst.color i) := by
    intro r hr1 hr2
    by_cases hr_le : r ≤ r1.target
    · exact h2_skip r hr1 hr_le
    · exact h1_skip r (Nat.lt_of_not_ge hr_le) hr2
  refine ⟨ht_eq ▸ le_trans ht2_le' ht1_le', he_eq ▸ hexcl_le, ?_,
    ht_eq ▸ hne_excl, ?_, ?_⟩
  · rw [hc_eq]; omega
  · rcases ht2_tight with h0 | hnt
    · exact Or.inl (ht_eq.trans h0)
    · refine Or.inr fun h ↦ ?_
      have hr2_ge : 1 ≤ r2.target := ht_eq ▸ h.1
      have hr2_le : r2.target ≤ bins.length := ht_eq ▸ h.2
      have hbin : bins[res.target - 1]'(by omega) = bins[r2.target - 1]'(by omega) :=
        list_getElem_congr bins _ _ (by rw [ht_eq])
      rw [hbin]
      exact hnt ⟨hr2_ge, hr2_le⟩
  · intro r hr1 hr2
    exact hskip r (ht_eq ▸ hr1) hr2

/-- Bounded-correction theorem: the exclusion decrement fires at most once per item. -/
theorem auxMoveFix_exclCount_le_one (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (exclBin : ι → ℕ) (i : ι) {t₀ : ℕ} (ht₀ : t₀ ≤ bins.length) :
    (auxMoveFix inst bins (auxMovePrev inst bins) exclBin i t₀).exclCount ≤ 1 :=
  (auxMoveFix_inv inst bins exclBin i ht₀).2.1

/-- Bounded-correction theorem: the tight-color jump fires at most twice per item. -/
theorem auxMoveFix_tightCount_le_two (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (exclBin : ι → ℕ) (i : ι) {t₀ : ℕ} (ht₀ : t₀ ≤ bins.length) :
    (auxMoveFix inst bins (auxMovePrev inst bins) exclBin i t₀).tightCount ≤ 2 :=
  (auxMoveFix_inv inst bins exclBin i ht₀).2.2.1

/-- Bounded-correction theorem: across both rounds, at most three corrections fire for any item
`i` (`exclCount ≤ 1` and `tightCount ≤ 2`). -/
theorem auxMoveFix_corrCount_le_three (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (exclBin : ι → ℕ) (i : ι) {t₀ : ℕ} (ht₀ : t₀ ≤ bins.length) :
    (auxMoveFix inst bins (auxMovePrev inst bins) exclBin i t₀).corrCount ≤ 3 := by
  have he := auxMoveFix_exclCount_le_one inst bins exclBin i ht₀
  have ht := auxMoveFix_tightCount_le_two inst bins exclBin i ht₀
  rw [AuxFixResult.corrCount_apply]
  omega

/-- Single-item Auxiliary Algorithm output: the largest 1-based bin index `r ∈ [1, bins.length]`
valid for item `i` (satisfying `r ≠ exclBin i`, weight capacity, and non-tight color), or `0`
if no valid bin exists. -/
noncomputable def auxMoveOne (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (exclBin : ι → ℕ) (i : ι) : ℕ :=
  (auxMoveFix inst bins (auxMovePrev inst bins) exclBin i (advancePtr inst bins i 0)).target

/-- Definitional formula for `auxMoveOne`. -/
theorem auxMoveOne_def (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (exclBin : ι → ℕ) (i : ι) :
    auxMoveOne inst bins exclBin i =
      (auxMoveFix inst bins (auxMovePrev inst bins) exclBin i
        (advancePtr inst bins i 0)).target := by
  rw [auxMoveOne]

/-- Bound `auxMoveOne inst bins exclBin i ≤ bins.length`. -/
theorem auxMoveOne_le_length (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (exclBin : ι → ℕ) (i : ι) :
    auxMoveOne inst bins exclBin i ≤ bins.length := by
  rw [auxMoveOne_def]
  have hptr := advancePtr_le_length inst bins i 0 (Nat.zero_le _)
  exact le_trans (auxMoveFix_inv inst bins exclBin i hptr).1 hptr

/-- Exact optimality of `auxMoveOne`: when `bins` is sorted in non-increasing order of residual
capacity, `r := auxMoveOne inst bins exclBin i` is the exact largest 1-based bin index in
`[1, bins.length]` satisfying `r ≠ exclBin i`, `inst.weight i ≤ inst.resCap bins[r - 1]`, and
`(bins[r - 1]).tightColor inst.color ≠ some (inst.color i)`, and equals `0` iff no such bin
exists. -/
theorem auxMoveOne_correct (inst : CBPPInstance ι κ) {bins : List (Finset ι)}
    (hbins : bins.Pairwise (fun A B ↦ inst.resCap B ≤ inst.resCap A))
    (exclBin : ι → ℕ) (i : ι) :
    let t := auxMoveOne inst bins exclBin i
    t ≤ bins.length ∧
      (∀ (ht1 : 1 ≤ t),
        t ≠ exclBin i ∧
        inst.weight i ≤
          inst.resCap (bins[t - 1]'(by have := auxMoveOne_le_length inst bins exclBin i; omega)) ∧
        (bins[t - 1]'(by have := auxMoveOne_le_length inst bins exclBin i; omega)).tightColor
          inst.color ≠ some (inst.color i)) ∧
      (∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ bins.length),
        r ≠ exclBin i →
        inst.weight i ≤ inst.resCap (bins[r - 1]'(by omega)) →
        (bins[r - 1]'(by omega)).tightColor inst.color ≠ some (inst.color i) →
        r ≤ t) ∧
      (t = 0 ↔ ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ bins.length),
        r = exclBin i ∨
        inst.resCap (bins[r - 1]'(by omega)) < inst.weight i ∨
        (bins[r - 1]'(by omega)).tightColor inst.color = some (inst.color i)) := by
  dsimp only
  set t₀ := advancePtr inst bins i 0
  have hrel := advancePtr_spec inst hbins i
  dsimp only at hrel
  have ht₀_le : t₀ ≤ bins.length := hrel.1
  have hfix := auxMoveFix_inv inst bins exclBin i ht₀_le
  dsimp only at hfix
  set t := auxMoveOne inst bins exclBin i
  have ht_eq : t = (auxMoveFix inst bins (auxMovePrev inst bins) exclBin i t₀).target :=
    auxMoveOne_def inst bins exclBin i
  have ht_le_t₀ : t ≤ t₀ := ht_eq ▸ hfix.1
  have ht_le_len : t ≤ bins.length := auxMoveOne_le_length inst bins exclBin i
  have hvalid : ∀ (ht1 : 1 ≤ t),
      t ≠ exclBin i ∧
      inst.weight i ≤ inst.resCap (bins[t - 1]'(by omega)) ∧
      (bins[t - 1]'(by omega)).tightColor inst.color ≠ some (inst.color i) := by
    intro ht1
    refine ⟨?_, (hrel.2 t ht1 ht_le_len).mpr ht_le_t₀, ?_⟩
    · rcases hfix.2.2.2.1 with h0 | hne
      · rw [← ht_eq] at h0; omega
      · exact ht_eq ▸ hne
    · rcases hfix.2.2.2.2.1 with h0 | hnt
      · rw [← ht_eq] at h0; omega
      · have hbin : bins[t - 1]'(by omega) =
            bins[(auxMoveFix inst bins (auxMovePrev inst bins) exclBin i t₀).target - 1]'(by
              rw [← ht_eq]; omega) :=
          list_getElem_congr bins _ _ (by rw [ht_eq])
        rw [hbin]
        exact hnt ⟨ht_eq ▸ ht1, ht_eq ▸ ht_le_len⟩
  have hmax : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ bins.length),
      r ≠ exclBin i →
      inst.weight i ≤ inst.resCap (bins[r - 1]'(by omega)) →
      (bins[r - 1]'(by omega)).tightColor inst.color ≠ some (inst.color i) →
      r ≤ t := by
    intro r hr1 hr2 hne hcap htc
    have hrt₀ : r ≤ t₀ := (hrel.2 r hr1 hr2).mp hcap
    by_contra hgt
    have hlt : (auxMoveFix inst bins (auxMovePrev inst bins) exclBin i t₀).target < r := by
      rw [← ht_eq]; omega
    rcases hfix.2.2.2.2.2 r hlt hrt₀ with he | hc
    · exact hne he
    · exact htc hc
  have hzero : t = 0 ↔ ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ bins.length),
      r = exclBin i ∨
      inst.resCap (bins[r - 1]'(by omega)) < inst.weight i ∨
      (bins[r - 1]'(by omega)).tightColor inst.color = some (inst.color i) := by
    constructor
    · intro h0 r hr1 hr2
      by_contra hnot
      push Not at hnot
      have hle := hmax r hr1 hr2 hnot.1 hnot.2.1 hnot.2.2
      omega
    · intro hall
      by_contra hne0
      have h1 : 1 ≤ t := Nat.pos_of_ne_zero hne0
      have hv := hvalid h1
      rcases hall t h1 ht_le_len with he | hlt | htc
      · exact hv.1 he
      · linarith [hv.2.1]
      · exact hv.2.2 htc
  exact ⟨ht_le_len, hvalid, hmax, hzero⟩

/-- Pattern preservation: if `r := auxMoveOne inst bins exclBin i` satisfies `1 ≤ r`, `bins[r - 1]`
is a valid pattern, and `i ∉ bins[r - 1]`, then `insert i bins[r - 1]` is a valid CBPP pattern.
-/
theorem auxMoveOne_isPattern_insert [DecidableEq ι] (inst : CBPPInstance ι κ)
    {bins : List (Finset ι)}
    (hbins : bins.Pairwise (fun A B ↦ inst.resCap B ≤ inst.resCap A))
    (exclBin : ι → ℕ) (i : ι)
    (hr1 : 1 ≤ auxMoveOne inst bins exclBin i)
    (hpat : inst.IsPattern
      (bins[auxMoveOne inst bins exclBin i - 1]'(by
        have := auxMoveOne_le_length inst bins exclBin i; omega)))
    (hnotmem : i ∉
      bins[auxMoveOne inst bins exclBin i - 1]'(by
        have := auxMoveOne_le_length inst bins exclBin i; omega)) :
    inst.IsPattern
      (insert i (bins[auxMoveOne inst bins exclBin i - 1]'(by
        have := auxMoveOne_le_length inst bins exclBin i; omega))) := by
  have hcorr := auxMoveOne_correct inst hbins exclBin i
  dsimp only at hcorr
  have hvalid := hcorr.2.1 hr1
  rw [CBPPInstance.isPattern_iff]
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_insert hnotmem]
    have hcap := hvalid.2.1
    rw [CBPPInstance.resCap_apply] at hcap
    linarith
  · exact (Finset.hasNonAdjColorPerm_insert_iff hpat.2 hnotmem).mpr hvalid.2.2

/-- Disjoint-bins variant of pattern preservation: when `bins` are pairwise disjoint patterns and
`exclBin i` points to a bin containing `i`, any nonzero output `r := auxMoveOne inst bins exclBin i`
satisfies `i ∉ bins[r - 1]` and `inst.IsPattern (insert i bins[r - 1])`. -/
theorem auxMoveOne_isPattern_insert_of_disjoint [DecidableEq ι] (inst : CBPPInstance ι κ)
    {bins : List (Finset ι)}
    (hbins : bins.Pairwise (fun A B ↦ inst.resCap B ≤ inst.resCap A))
    (hdisj : bins.Pairwise Disjoint)
    (hpat_all : ∀ B ∈ bins, inst.IsPattern B)
    (exclBin : ι → ℕ) (i : ι)
    (hexcl : 1 ≤ exclBin i ∧ exclBin i ≤ bins.length ∧
      ∃ h : exclBin i - 1 < bins.length, i ∈ bins[exclBin i - 1]'h)
    (hr1 : 1 ≤ auxMoveOne inst bins exclBin i) :
    inst.IsPattern
      (insert i (bins[auxMoveOne inst bins exclBin i - 1]'(by
        have := auxMoveOne_le_length inst bins exclBin i; omega))) := by
  have hcorr := auxMoveOne_correct inst hbins exclBin i
  dsimp only at hcorr
  have hr_le : auxMoveOne inst bins exclBin i ≤ bins.length := hcorr.1
  have hne : auxMoveOne inst bins exclBin i ≠ exclBin i := (hcorr.2.1 hr1).1
  obtain ⟨h1e, hle_e, hexcl_lt, hi_mem⟩ := hexcl
  have hidx_ne : auxMoveOne inst bins exclBin i - 1 ≠ exclBin i - 1 := by omega
  have hdisj_pair :
      Disjoint (bins[auxMoveOne inst bins exclBin i - 1]'(by omega))
        (bins[exclBin i - 1]'hexcl_lt) := by
    rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hdisj) _ _ (by omega) hexcl_lt hlt
    · exact ((List.pairwise_iff_getElem.mp hdisj) _ _ hexcl_lt (by omega) hgt).symm
  have hnotmem : i ∉ bins[auxMoveOne inst bins exclBin i - 1]'(by omega) :=
    fun hm ↦ Finset.disjoint_left.mp hdisj_pair hm hi_mem
  have hpat := hpat_all (bins[auxMoveOne inst bins exclBin i - 1]'(by omega))
    (List.getElem_mem _)
  exact auxMoveOne_isPattern_insert inst hbins exclBin i hr1 hpat hnotmem

/-- Combined output of the three-phase Auxiliary Algorithm: corrected 1-based destination bin
indices aligned with `items`, together with per-phase operational step counts. -/
@[ext]
structure AuxAlgResult where
  /-- Corrected 1-based destination bin indices (`0` if none) aligned with `items`. -/
  targets : List ℕ
  /-- Operational steps executed in the relaxed two-pointer pass. -/
  relaxedSteps : ℕ
  /-- Operational steps executed in the `prev` dynamic-programming pass. -/
  prevSteps : ℕ
  /-- Total correction steps fired across all items in the two-round fix pass. -/
  fixSteps : ℕ

/-- Combined operational step count across all three phases of `AuxAlgResult`. -/
@[expose] def AuxAlgResult.totalSteps (res : AuxAlgResult) : ℕ :=
  res.relaxedSteps + res.prevSteps + res.fixSteps

/-- Definitional formula for `AuxAlgResult.totalSteps`. -/
theorem AuxAlgResult.totalSteps_def :
    AuxAlgResult.totalSteps = fun res : AuxAlgResult ↦
      res.relaxedSteps + res.prevSteps + res.fixSteps :=
  rfl

/-- Evaluation of `AuxAlgResult.totalSteps`. -/
@[simp]
theorem AuxAlgResult.totalSteps_apply (res : AuxAlgResult) :
    res.totalSteps = res.relaxedSteps + res.prevSteps + res.fixSteps :=
  rfl

private noncomputable def auxMoveFixList (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (prev : List ℕ) (exclBin : ι → ℕ) : List ι → List ℕ → List ℕ × ℕ
  | [], _ => ([], 0)
  | _, [] => ([], 0)
  | i :: is, t :: ts =>
    let r := auxMoveFix inst bins prev exclBin i t
    let rest := auxMoveFixList inst bins prev exclBin is ts
    (r.target :: rest.1, r.corrCount + rest.2)

private lemma auxMoveFixList_length (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (prev : List ℕ) (exclBin : ι → ℕ) :
    ∀ (is : List ι) (ts : List ℕ), is.length = ts.length →
      (auxMoveFixList inst bins prev exclBin is ts).1.length = is.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | i :: is, t :: ts, h => by
    simp only [auxMoveFixList, List.length_cons] at h ⊢
    exact congrArg Nat.succ (auxMoveFixList_length inst bins prev exclBin is ts (Nat.succ.inj h))

private lemma auxMoveFixList_getElem (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (prev : List ℕ) (exclBin : ι → ℕ) :
    ∀ (is : List ι) (ts : List ℕ) (hlen : is.length = ts.length) (idx : ℕ) (hidx : idx < is.length),
      ((auxMoveFixList inst bins prev exclBin is ts).1)[idx]'(by
        rw [auxMoveFixList_length inst bins prev exclBin is ts hlen]; exact hidx) =
        (auxMoveFix inst bins prev exclBin (is[idx]'hidx) (ts[idx]'(by omega))).target
  | [], _, _, _, hidx => by simp at hidx
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | i :: is, t :: ts, hlen, 0, _ => by simp [auxMoveFixList]
  | i :: is, t :: ts, hlen, idx + 1, hidx => by
    simp only [auxMoveFixList, List.getElem_cons_succ]
    simp only [List.length_cons] at hlen hidx
    exact auxMoveFixList_getElem inst bins prev exclBin is ts (Nat.succ.inj hlen) idx (by omega)

private lemma auxMoveFixList_steps_le (inst : CBPPInstance ι κ) (bins : List (Finset ι))
    (exclBin : ι → ℕ) :
    ∀ (is : List ι) (ts : List ℕ), is.length = ts.length →
      (∀ t ∈ ts, t ≤ bins.length) →
      (auxMoveFixList inst bins (auxMovePrev inst bins) exclBin is ts).2 ≤ 3 * is.length
  | [], [], _, _ => by simp [auxMoveFixList]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | i :: is, t :: ts, hlen, hts => by
    simp only [auxMoveFixList, List.length_cons] at hlen ⊢
    have ht : t ≤ bins.length := hts t List.mem_cons_self
    have hc : (auxMoveFix inst bins (auxMovePrev inst bins) exclBin i t).corrCount ≤ 3 :=
      auxMoveFix_corrCount_le_three inst bins exclBin i ht
    have ih := auxMoveFixList_steps_le inst bins exclBin is ts (Nat.succ.inj hlen)
      (fun u hu ↦ hts u (List.mem_cons_of_mem t hu))
    omega

/-- Full three-phase Auxiliary Algorithm: computes relaxed pointer targets, `prev` DP jump
table, two-round corrected destination indices, and operational step counts. -/
noncomputable def auxMoveAlg (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) (exclBin : ι → ℕ) : AuxAlgResult :=
  let relaxed := auxMoveRelaxed inst items bins
  let prev := auxMovePrev inst bins
  let fixed := auxMoveFixList inst bins prev exclBin items relaxed
  ⟨fixed.1, auxMoveRelaxedSteps inst items bins, auxMovePrevSteps inst bins, fixed.2⟩

/-- Length of `(auxMoveAlg inst items bins exclBin).targets` equals `items.length`. -/
@[simp]
theorem auxMoveAlg_targets_length (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) (exclBin : ι → ℕ) :
    (auxMoveAlg inst items bins exclBin).targets.length = items.length := by
  exact auxMoveFixList_length inst bins (auxMovePrev inst bins) exclBin items
    (auxMoveRelaxed inst items bins) (auxMoveRelaxed_length inst items bins).symm

/-- Entrywise characterization of `auxMoveAlg` in terms of `auxMoveFix` and `auxMoveRelaxed`. -/
theorem auxMoveAlg_getElem_eq_auxMoveFix (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) (exclBin : ι → ℕ) {idx : ℕ} (hidx : idx < items.length) :
    (auxMoveAlg inst items bins exclBin).targets[idx]'(by simp [hidx]) =
      (auxMoveFix inst bins (auxMovePrev inst bins) exclBin (items[idx]'hidx)
        ((auxMoveRelaxed inst items bins)[idx]'(by simp [hidx]))).target := by
  exact auxMoveFixList_getElem inst bins (auxMovePrev inst bins) exclBin items
    (auxMoveRelaxed inst items bins) (auxMoveRelaxed_length inst items bins).symm idx hidx

/-- Under sorted items and bins, each entry of `auxMoveAlg` equals `auxMoveOne`. -/
theorem auxMoveAlg_getElem_eq_auxMoveOne (inst : CBPPInstance ι κ) {items : List ι}
    {bins : List (Finset ι)}
    (hitems : items.Pairwise (fun a b ↦ inst.weight b ≤ inst.weight a))
    (hbins : bins.Pairwise (fun A B ↦ inst.resCap B ≤ inst.resCap A))
    (exclBin : ι → ℕ) {idx : ℕ} (hidx : idx < items.length) :
    (auxMoveAlg inst items bins exclBin).targets[idx]'(by simp [hidx]) =
      auxMoveOne inst bins exclBin (items[idx]'hidx) := by
  rw [auxMoveAlg_getElem_eq_auxMoveFix, auxMoveRelaxed_eq_advancePtr inst hitems hbins hidx,
    auxMoveOne_def]

/-- Unconditional bound: every target entry of `auxMoveAlg` is at most `bins.length`. -/
theorem auxMoveAlg_target_le_length (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) (exclBin : ι → ℕ) {idx : ℕ} (hidx : idx < items.length) :
    (auxMoveAlg inst items bins exclBin).targets[idx]'(by simp [hidx]) ≤ bins.length := by
  rw [auxMoveAlg_getElem_eq_auxMoveFix inst items bins exclBin hidx]
  have hrel : (auxMoveRelaxed inst items bins)[idx]'(by simp [hidx]) ≤ bins.length :=
    auxMoveRelaxed_mem_le_length inst items bins (List.getElem_mem _)
  exact le_trans (auxMoveFix_inv inst bins exclBin (items[idx]'hidx) hrel).1 hrel

/-- Exact optimality of the batch `auxMoveAlg` under sorted items and bins. -/
theorem auxMoveAlg_correct (inst : CBPPInstance ι κ) {items : List ι}
    {bins : List (Finset ι)}
    (hitems : items.Pairwise (fun a b ↦ inst.weight b ≤ inst.weight a))
    (hbins : bins.Pairwise (fun A B ↦ inst.resCap B ≤ inst.resCap A))
    (exclBin : ι → ℕ) {idx : ℕ} (hidx : idx < items.length) :
    let t := (auxMoveAlg inst items bins exclBin).targets[idx]'(by simp [hidx])
    t ≤ bins.length ∧
      (∀ (ht1 : 1 ≤ t),
        t ≠ exclBin (items[idx]'hidx) ∧
        inst.weight (items[idx]'hidx) ≤
          inst.resCap (bins[t - 1]'(by
            have := auxMoveAlg_target_le_length inst items bins exclBin hidx; omega)) ∧
        (bins[t - 1]'(by
          have := auxMoveAlg_target_le_length inst items bins exclBin hidx; omega)).tightColor
          inst.color ≠ some (inst.color (items[idx]'hidx))) ∧
      (∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ bins.length),
        r ≠ exclBin (items[idx]'hidx) →
        inst.weight (items[idx]'hidx) ≤ inst.resCap (bins[r - 1]'(by omega)) →
        (bins[r - 1]'(by omega)).tightColor inst.color ≠ some (inst.color (items[idx]'hidx)) →
        r ≤ t) ∧
      (t = 0 ↔ ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ bins.length),
        r = exclBin (items[idx]'hidx) ∨
        inst.resCap (bins[r - 1]'(by omega)) < inst.weight (items[idx]'hidx) ∨
        (bins[r - 1]'(by omega)).tightColor inst.color = some (inst.color (items[idx]'hidx))) := by
  dsimp only
  have h1 := auxMoveOne_correct inst hbins exclBin (items[idx]'hidx)
  dsimp only at h1
  have heq := auxMoveAlg_getElem_eq_auxMoveOne inst hitems hbins exclBin hidx
  refine ⟨auxMoveAlg_target_le_length inst items bins exclBin hidx, fun ht1 ↦ ?_,
    fun r hr1 hr2 hne hw ht ↦ ?_, ?_⟩
  · have ht1' : 1 ≤ auxMoveOne inst bins exclBin (items[idx]'hidx) := heq ▸ ht1
    have hv := h1.2.1 ht1'
    refine ⟨by rw [heq]; exact hv.1, ?_, ?_⟩
    · have hbin : bins[(auxMoveAlg inst items bins exclBin).targets[idx]'(by simp [hidx]) - 1]'(by
          have := auxMoveAlg_target_le_length inst items bins exclBin hidx; omega) =
          bins[auxMoveOne inst bins exclBin (items[idx]'hidx) - 1]'(by
            have := auxMoveOne_le_length inst bins exclBin (items[idx]'hidx); omega) := by
        congr 1; omega
      rw [hbin]
      exact hv.2.1
    · have hbin : bins[(auxMoveAlg inst items bins exclBin).targets[idx]'(by simp [hidx]) - 1]'(by
          have := auxMoveAlg_target_le_length inst items bins exclBin hidx; omega) =
          bins[auxMoveOne inst bins exclBin (items[idx]'hidx) - 1]'(by
            have := auxMoveOne_le_length inst bins exclBin (items[idx]'hidx); omega) := by
        congr 1; omega
      rw [hbin]
      exact hv.2.2
  · have hle := h1.2.2.1 r hr1 hr2 hne hw ht
    omega
  · constructor
    · intro h0; rw [heq] at h0; exact h1.2.2.2.mp h0
    · intro hall; rw [heq]; exact h1.2.2.2.mpr hall

/-- Combined linear step bound for the three-phase Auxiliary Algorithm:
`totalSteps ≤ 4 * items.length + 2 * bins.length`. -/
theorem auxMoveAlg_steps_le (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) (exclBin : ι → ℕ) :
    (auxMoveAlg inst items bins exclBin).totalSteps ≤ 4 * items.length + 2 * bins.length := by
  rw [AuxAlgResult.totalSteps_apply]
  have h1 : auxMoveRelaxedSteps inst items bins ≤ items.length + bins.length :=
    auxMoveRelaxed_steps_le inst items bins
  have h2 : auxMovePrevSteps inst bins ≤ bins.length :=
    auxMovePrev_steps_le inst bins
  have h3 :
      (auxMoveFixList inst bins (auxMovePrev inst bins) exclBin items
        (auxMoveRelaxed inst items bins)).2 ≤ 3 * items.length :=
    auxMoveFixList_steps_le inst bins exclBin items (auxMoveRelaxed inst items bins)
      (auxMoveRelaxed_length inst items bins).symm
      (fun t ht ↦ auxMoveRelaxed_mem_le_length inst items bins ht)
  change auxMoveRelaxedSteps inst items bins + auxMovePrevSteps inst bins +
      (auxMoveFixList inst bins (auxMovePrev inst bins) exclBin items
        (auxMoveRelaxed inst items bins)).2 ≤
      4 * items.length + 2 * bins.length
  omega

/-- Matching linear lower bound for the three-phase Auxiliary Algorithm:
`items.length + bins.length ≤ totalSteps`. -/
theorem auxMoveAlg_steps_ge (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) (exclBin : ι → ℕ) :
    items.length + bins.length ≤ (auxMoveAlg inst items bins exclBin).totalSteps := by
  rw [AuxAlgResult.totalSteps_apply]
  have h1 := auxMoveRelaxed_steps_ge inst items bins
  have h2 := auxMovePrevSteps_eq inst bins
  change items.length + bins.length ≤
    auxMoveRelaxedSteps inst items bins + auxMovePrevSteps inst bins + _
  omega

/-- Combined two-sided `Θ(|I| + |B|)` step bound for the Auxiliary Algorithm
(`sn-article.tex:128, 184`). -/
theorem auxMoveAlg_steps_theta (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) (exclBin : ι → ℕ) :
    items.length + bins.length ≤ (auxMoveAlg inst items bins exclBin).totalSteps ∧
      (auxMoveAlg inst items bins exclBin).totalSteps ≤ 4 * items.length + 2 * bins.length :=
  ⟨auxMoveAlg_steps_ge inst items bins exclBin, auxMoveAlg_steps_le inst items bins exclBin⟩

/-- Nonzero move pairs `(i, r)` (`1 ≤ r ≤ bins.length`) produced by `auxMoveAlg`. -/
noncomputable def auxMoveAlgMoves (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) (exclBin : ι → ℕ) : List (ι × ℕ) :=
  (items.zip (auxMoveAlg inst items bins exclBin).targets).filter (fun p ↦ p.2 ≠ 0)

/-- Definitional formula for `auxMoveAlgMoves`. -/
theorem auxMoveAlgMoves_def (inst : CBPPInstance ι κ) (items : List ι)
    (bins : List (Finset ι)) (exclBin : ι → ℕ) :
    auxMoveAlgMoves inst items bins exclBin =
      (items.zip (auxMoveAlg inst items bins exclBin).targets).filter (fun p ↦ p.2 ≠ 0) := by
  rw [auxMoveAlgMoves]

/-- Under sorted items and bins, membership in `auxMoveAlgMoves` characterizes items admitting a
valid destination bin paired with `auxMoveOne`. -/
theorem auxMoveAlgMoves_mem_iff (inst : CBPPInstance ι κ) {items : List ι}
    {bins : List (Finset ι)}
    (hitems : items.Pairwise (fun a b ↦ inst.weight b ≤ inst.weight a))
    (hbins : bins.Pairwise (fun A B ↦ inst.resCap B ≤ inst.resCap A))
    (exclBin : ι → ℕ) {i : ι} {r : ℕ} :
    (i, r) ∈ auxMoveAlgMoves inst items bins exclBin ↔
      i ∈ items ∧ r = auxMoveOne inst bins exclBin i ∧ 1 ≤ r := by
  rw [auxMoveAlgMoves_def, List.mem_filter]
  simp only [ne_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hzip, hr0⟩
    rw [List.mem_iff_getElem] at hzip
    rcases hzip with ⟨idx, hidx, hpair⟩
    have hidx_i : idx < items.length := by
      simpa [List.length_zip, auxMoveAlg_targets_length] using hidx
    simp only [List.getElem_zip, Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    refine ⟨List.getElem_mem hidx_i, ?_, Nat.pos_of_ne_zero hr0⟩
    exact auxMoveAlg_getElem_eq_auxMoveOne inst hitems hbins exclBin hidx_i
  · rintro ⟨hi_mem, rfl, hr1⟩
    obtain ⟨idx, hidx_i, rfl⟩ := List.getElem_of_mem hi_mem
    refine ⟨?_, by omega⟩
    rw [List.mem_iff_getElem]
    refine ⟨idx, by simp [List.length_zip, auxMoveAlg_targets_length, hidx_i], ?_⟩
    simp only [List.getElem_zip, Prod.mk.injEq]
    exact ⟨trivial, auxMoveAlg_getElem_eq_auxMoveOne inst hitems hbins exclBin hidx_i⟩

end Phase3Fix

end Papers.arxiv_2310_04471
