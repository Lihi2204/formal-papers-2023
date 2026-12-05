/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Yulle G. F. Borges,
   Rafael C. S. Schouery, "Fast Neighborhood Search Heuristics for the Colored Bin Packing
   Problem", arXiv:2310.04471 (v1), https://arxiv.org/abs/2310.04471. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04471.SwapAndMoveSearch
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Swap-and-Move `prev` Complexity Erratum Counterexample

Formalization of the Case-1 complexity erratum for Section 6.2.4 (Algorithm 6, `alg:SwapAndMove`,
`sn-article.tex:410-412, 428`) of da Silva, Borges, and Schouery, *Fast Neighborhood Search
Heuristics for the Colored Bin Packing Problem* (`arXiv:2310.04471v1`), verified under standard
Lean axioms:

1. **Counterexample family (`nonTightPrevInst`, `nonTightPrevPacking`)**: explicit `2 * m + 4`
   item instance (`W = 11`, every bin of cardinality `≤ 3`) with `m` non-tight size-`2` bins
   `{b_q, r_q}`, source bin `{p₁, p₂, i}`, and singleton destination bin `{j}`.
2. **Exact linear step count (`swapAndMove_nonTight_prev_exact`)**: under the literal
   `swapAndMovePrevTight` table, `swapAndMoveScan` performs `m` sequential steps.
3. **Logarithmic-bound refutation (`swapAndMove_nonTight_prev_linear_scan`)**: for every
   constant `C : ℕ`, choosing `m = 2 ^ (C + 10)` forces strictly more than
   `C * (Nat.log 2 (items'.length + 1) + 3)` scan steps, refuting the claimed
   `O(log |I'| + |B_max|)` per-swap scan bound under the literal `prev` definition.

## Main declarations

- `Papers.arxiv_2310_04471.nonTightPrevInst`,
  `Papers.arxiv_2310_04471.nonTightPrevPacking`.
- `Papers.arxiv_2310_04471.swapAndMove_nonTight_prev_exact`,
  `Papers.arxiv_2310_04471.swapAndMove_nonTight_prev_linear_scan`.

## Source correspondence

- `sn-article.tex:410-412, 428` (Section 6.2.4, Algorithm 6 `\label{alg:SwapAndMove}`):
  Case-1 complexity counterexample to the literal tight-color `prev` table; the repaired
  `swapAndMovePrevByColor` table and its `O(|B_max|)` step bound live in
  `Papers.arxiv_2310_04471.SwapAndMoveSearch`.

## Formalization Notes

In `sn-article.tex:410-412, 428`, the DP table `prev` keys on `tight(B(I'[i]))` and skips only
runs of equal non-empty tight bin colors. When items of color `t_i` belong to non-tight bins of
size `2`, `prev[l] = l - 1` throughout that block and the scan performs linear steps, exceeding
`O(log |I'| + |B_max|)` (`swapAndMove_nonTight_prev_linear_scan`). Keying `prev` directly by item
color (`swapAndMovePrevByColor` in `SwapAndMoveSearch.lean`) restores the `O(|B_max|)` per-swap
scan bound.
-/

public section

namespace Papers.arxiv_2310_04471

open Optimization

section NonTightPrevCounterexample

private lemma nt_list_getD_eq (l : List ℕ) {i : ℕ} (h : i < l.length) :
    l.getD i 0 = l[i]'h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private lemma nt_list_getElem_congr {α : Type*} {L : List α} {a b : ℕ}
    (h : a = b) (hb : b < L.length) : L[a]'(h ▸ hb) = L[b]'hb := by
  subst h; rfl

private lemma nt_scan_step_hit {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {inst : CBPPInstance ι κ} {S : CBPPPacking inst} {items' : List ι} {prev : List ℕ}
    {i j : ι} {ti : Option κ} {l l₂ : ℕ} (hl1 : 1 ≤ l) (hll : l ≤ items'.length)
    (hbi : binOf S (items'[l - 1]'(by omega)) ≠ binOf S i)
    (hbj : binOf S (items'[l - 1]'(by omega)) ≠ binOf S j)
    (hcol : ti = some (inst.color (items'[l - 1]'(by omega))))
    (hl₂ : l₂ = prev.getD l 0) (h2 : 1 ≤ l₂ ∧ l₂ ≤ items'.length)
    (hv : IsValidSwapAndMove inst S i j (items'[l₂ - 1]'(by omega))) :
    (swapAndMoveScan inst S items' prev i j ti l).2 = 1 := by
  classical
  rw [swapAndMoveScan_step inst S items' prev i j ti hl1 hll]
  dsimp only
  have hl₁ : (if binOf S (items'[l - 1]'(by omega)) = binOf S i ∨
      binOf S (items'[l - 1]'(by omega)) = binOf S j then l - 1 else l) = l :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hbi, hbj⟩)
  simp only [hl₁, hl1, hll, and_self, ↓reduceDIte, hcol, ↓reduceIte, ← hl₂, h2, hv]

private lemma nt_scan_step_skip {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {inst : CBPPInstance ι κ} {S : CBPPPacking inst} {items' : List ι} {prev : List ℕ}
    {i j : ι} {ti : Option κ} {l l₂ : ℕ} (hl1 : 1 ≤ l) (hll : l ≤ items'.length)
    (hbi : binOf S (items'[l - 1]'(by omega)) ≠ binOf S i)
    (hbj : binOf S (items'[l - 1]'(by omega)) ≠ binOf S j)
    (hcol : ti = some (inst.color (items'[l - 1]'(by omega))))
    (hl₂ : l₂ = prev.getD l 0) (h2 : 1 ≤ l₂ ∧ l₂ ≤ items'.length) (hlt : l₂ < l)
    (hnv : ¬ IsValidSwapAndMove inst S i j (items'[l₂ - 1]'(by omega))) :
    (swapAndMoveScan inst S items' prev i j ti l).2 =
      (swapAndMoveScan inst S items' prev i j ti l₂).2 + 1 := by
  classical
  rw [swapAndMoveScan_step inst S items' prev i j ti hl1 hll]
  dsimp only
  have hl₁ : (if binOf S (items'[l - 1]'(by omega)) = binOf S i ∨
      binOf S (items'[l - 1]'(by omega)) = binOf S j then l - 1 else l) = l :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hbi, hbj⟩)
  simp only [hl₁, hl1, hll, and_self, ↓reduceDIte, hcol, ↓reduceIte, ← hl₂, h2, hnv, hlt]

private def ntWeight (m : ℕ) (x : Fin (2 * m + 4)) : ℝ :=
  if x.1 < m then 1 else if x.1 < 2 * m then 2 else 3

private def ntColor (m : ℕ) (x : Fin (2 * m + 4)) : ℕ :=
  if x.1 < m then 1 else if x.1 < 2 * m + 2 then 0 else if x.1 = 2 * m + 2 then 2 else 3

private def ntB (m : ℕ) (q : Fin m) : Fin (2 * m + 4) := ⟨q.1, by omega⟩
private def ntR (m : ℕ) (q : Fin m) : Fin (2 * m + 4) := ⟨m + q.1, by omega⟩
private def ntP1 (m : ℕ) : Fin (2 * m + 4) := ⟨2 * m, by omega⟩
private def ntP2 (m : ℕ) : Fin (2 * m + 4) := ⟨2 * m + 1, by omega⟩
private def ntI (m : ℕ) : Fin (2 * m + 4) := ⟨2 * m + 2, by omega⟩
private def ntJ (m : ℕ) : Fin (2 * m + 4) := ⟨2 * m + 3, by omega⟩
private def ntBinQ (m : ℕ) (q : Fin m) : Finset (Fin (2 * m + 4)) := {ntB m q, ntR m q}
private def ntBinSrc (m : ℕ) : Finset (Fin (2 * m + 4)) := {ntP1 m, ntP2 m, ntI m}
private def ntBinDst (m : ℕ) : Finset (Fin (2 * m + 4)) := {ntJ m}

/-- Counterexample instance family of size `2 * m + 4` (`W = 11`) with `m` non-tight bins of
cardinality `2`. -/
noncomputable def nonTightPrevInst (m : ℕ) : CBPPInstance (Fin (2 * m + 4)) ℕ where
  capacity := 11
  hcap := by norm_num
  weight := ntWeight m
  hweight_pos := fun x ↦ by dsimp [ntWeight]; split_ifs <;> norm_num
  hweight_le := fun x ↦ by dsimp [ntWeight]; split_ifs <;> norm_num
  color := ntColor m

private lemma ntWeight_B (m : ℕ) (q : Fin m) : (nonTightPrevInst m).weight (ntB m q) = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd q.isLt h

private lemma ntWeight_R (m : ℕ) (q : Fin m) : (nonTightPrevInst m).weight (ntR m q) = 2 := by
  have := q.isLt; dsimp [nonTightPrevInst, ntWeight, ntR]
  split_ifs <;> first | (norm_num; done) | omega

private lemma ntWeight_ge (m : ℕ) (x : Fin (2 * m + 4)) (hx : 2 * m ≤ x.1) :
    (nonTightPrevInst m).weight x = 3 := by
  dsimp [nonTightPrevInst, ntWeight]; split_ifs <;> first | (norm_num; done) | omega

private lemma ntColor_B (m : ℕ) (q : Fin m) : (nonTightPrevInst m).color (ntB m q) = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd q.isLt h

private lemma ntColor_mid (m : ℕ) (x : Fin (2 * m + 4)) (hm : m ≤ x.1) (hx : x.1 < 2 * m + 2) :
    (nonTightPrevInst m).color x = 0 := by
  dsimp [nonTightPrevInst, ntColor]; split_ifs <;> omega

private lemma ntColor_P1 (m : ℕ) : (nonTightPrevInst m).color (ntP1 m) = 0 :=
  ntColor_mid m _ (by simp [ntP1]; omega) (by simp [ntP1])

private lemma ntColor_P2 (m : ℕ) : (nonTightPrevInst m).color (ntP2 m) = 0 :=
  ntColor_mid m _ (by simp [ntP2]; omega) (by simp [ntP2])

private lemma ntColor_I (m : ℕ) : (nonTightPrevInst m).color (ntI m) = 2 := by
  dsimp [nonTightPrevInst, ntColor, ntI]; split_ifs <;> omega

private lemma ntColor_J (m : ℕ) : (nonTightPrevInst m).color (ntJ m) = 3 := by
  dsimp [nonTightPrevInst, ntColor, ntJ]; split_ifs <;> omega

private lemma ntWeight_mono (m : ℕ) {a b : ℕ} (ha : a < 2 * m + 4) (hb : b < 2 * m + 4)
    (hab : a ≤ b) : (nonTightPrevInst m).weight ⟨a, ha⟩ ≤ (nonTightPrevInst m).weight ⟨b, hb⟩ := by
  dsimp [nonTightPrevInst, ntWeight]; split_ifs <;> linarith

private lemma pair_hasNonAdj_and_tight_none {ι κ : Type*} [DecidableEq ι] {a b : ι} {c : ι → κ}
    (hab : a ≠ b) (hcab : c a ≠ c b) :
    ({a, b} : Finset ι).HasNonAdjColorPerm c ∧ ({a, b} : Finset ι).tightColor c = none := by
  classical
  have hcard : ({a, b} : Finset ι).card = 2 := Finset.card_pair hab
  have hle1 : ∀ g : κ, (({a, b} : Finset ι).filter fun x ↦ c x = g).card ≤ 1 := fun g ↦
    Finset.card_le_one.mpr fun x hx y hy ↦ by
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with ⟨rfl | rfl, rfl⟩ <;> rcases hy with ⟨rfl | rfl, _⟩ <;> simp_all
  refine ⟨(Finset.hasNonAdjColorPerm_iff _ _).mpr fun g ↦ ?_,
    Finset.tightColor_eq_none_iff.mpr fun g ↦ ?_⟩ <;> have := hle1 g <;> omega

private lemma triple_hasNonAdj_and_tight {ι κ : Type*} [DecidableEq ι] {a b d : ι} {c : ι → κ}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (hcab : c a = c b) (hcad : c d ≠ c a) :
    ({a, b, d} : Finset ι).HasNonAdjColorPerm c ∧
      ({a, b, d} : Finset ι).tightColor c = some (c a) := by
  classical
  have hcard : ({a, b, d} : Finset ι).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, had]), Finset.card_pair hbd]
  have hca : (({a, b, d} : Finset ι).filter fun x ↦ c x = c a).card = 2 := by
    rw [show ({a, b, d} : Finset ι).filter (fun x ↦ c x = c a) = {a, b} from by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨rfl | rfl | rfl, h⟩ <;> [exact .inl rfl; exact .inr rfl;
          exact absurd h hcad],
        by rintro (rfl | rfl) <;> [exact ⟨.inl rfl, rfl⟩; exact ⟨.inr (.inl rfl), hcab.symm⟩]⟩,
      Finset.card_pair hab]
  refine ⟨(Finset.hasNonAdjColorPerm_iff _ _).mpr fun g ↦ ?_,
    Finset.tightColor_eq_some_iff.mpr (by omega)⟩
  by_cases hg : g = c a
  · subst hg; omega
  · have hle := Finset.card_le_card (show ({a, b, d} : Finset ι).filter (fun x ↦ c x = g) ⊆ {d}
      from fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with ⟨rfl | rfl | rfl, _⟩ <;> simp_all)
    rw [Finset.card_singleton] at hle; omega

private lemma not_hasNonAdj_pair_eq {ι κ : Type*} [DecidableEq ι] {a b : ι} {c : ι → κ}
    (hab : a ≠ b) (hcab : c a = c b) : ¬ ({a, b} : Finset ι).HasNonAdjColorPerm c := by
  classical
  rw [Finset.hasNonAdjColorPerm_iff]; push Not; refine ⟨c a, ?_⟩
  rw [show ({a, b} : Finset ι).filter (fun x ↦ c x = c a) = {a, b} from by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> [rfl; exact hcab.symm]⟩⟩,
    Finset.card_pair hab]; simp

private lemma ntBinQ_valid (m : ℕ) (q : Fin m) : (nonTightPrevInst m).IsPattern (ntBinQ m q) ∧
    (ntBinQ m q).tightColor (nonTightPrevInst m).color = none := by
  have hab : ntB m q ≠ ntR m q := by have := q.isLt; simp [ntB, ntR, Fin.ext_iff]; omega
  obtain ⟨hc, ht⟩ := pair_hasNonAdj_and_tight_none (c := (nonTightPrevInst m).color) hab (by
    rw [ntColor_B, ntColor_mid m (ntR m q) (by simp [ntR])
      (by have := q.isLt; simp [ntR]; omega)]; omega)
  refine ⟨(CBPPInstance.isPattern_iff _ _).mpr ⟨?_, hc⟩, ht⟩
  rw [ntBinQ, Finset.sum_pair hab, ntWeight_B, ntWeight_R]; norm_num [nonTightPrevInst]

private lemma ntBinSrc_valid (m : ℕ) : (nonTightPrevInst m).IsPattern (ntBinSrc m) ∧
    (ntBinSrc m).tightColor (nonTightPrevInst m).color = some 0 := by
  have hc1 := ntColor_P1 m; have hc2 := ntColor_P2 m
  obtain ⟨hc, ht⟩ := triple_hasNonAdj_and_tight (a := ntP1 m) (b := ntP2 m) (d := ntI m)
    (c := (nonTightPrevInst m).color) (by simp [ntP1, ntP2]) (by simp [ntP1, ntI])
    (by simp [ntP2, ntI]) (hc1.trans hc2.symm) (by rw [ntColor_I, hc1]; omega)
  refine ⟨(CBPPInstance.isPattern_iff _ _).mpr ⟨?_, hc⟩, by rw [ntBinSrc, ht, hc1]⟩
  rw [ntBinSrc, Finset.sum_insert (by simp [ntP1, ntP2, ntI]),
    Finset.sum_pair (by simp [ntP2, ntI]), ntWeight_ge m (ntP1 m) (by simp [ntP1]),
    ntWeight_ge m (ntP2 m) (by simp [ntP2]), ntWeight_ge m (ntI m) (by simp [ntI])]
  norm_num [nonTightPrevInst]

/-- Packing on `nonTightPrevInst m` (for `1 ≤ m`) consisting of `m` non-tight size-`2` bins
`{b_q, r_q}`, source bin `{p₁, p₂, i}` (residual capacity `2`), and destination singleton bin
`{j}`. -/
noncomputable def nonTightPrevPacking {m : ℕ} (_hm : 1 ≤ m) :
    CBPPPacking (nonTightPrevInst m) where
  bins := (List.finRange m).map (ntBinQ m) ++ [ntBinSrc m, ntBinDst m]
  nonempty := fun B hB ↦ by
    rcases List.mem_append.mp hB with hq | ht
    · rcases List.mem_map.mp hq with ⟨q, _, rfl⟩; exact ⟨ntB m q, by simp [ntBinQ]⟩
    · rcases (by simpa using ht : B = ntBinSrc m ∨ B = ntBinDst m) with rfl | rfl <;>
        [exact ⟨ntP1 m, by simp [ntBinSrc]⟩; exact ⟨ntJ m, by simp [ntBinDst]⟩]
  pairwiseDisjoint := List.pairwise_append.mpr ⟨List.pairwise_map.mpr
      ((List.nodup_finRange m).imp_of_mem fun _ _ _ ↦ Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [ntBinQ, Finset.mem_insert, Finset.mem_singleton, ntB, ntR,
          Fin.ext_iff] at h1 h2; omega),
      List.pairwise_cons.mpr ⟨fun B hB ↦ by
        rw [List.mem_singleton.mp hB]; exact Finset.disjoint_left.mpr fun x h1 h2 ↦ by
          simp only [ntBinSrc, ntBinDst, Finset.mem_insert, Finset.mem_singleton, ntP1, ntP2, ntI,
            ntJ, Fin.ext_iff] at h1 h2; omega, List.pairwise_singleton _ _⟩,
      fun B₁ hB₁ B₂ hB₂ ↦ by
        rcases List.mem_map.mp hB₁ with ⟨q, _, rfl⟩
        rcases (by simpa using hB₂ : B₂ = ntBinSrc m ∨ B₂ = ntBinDst m) with rfl | rfl <;>
          exact Finset.disjoint_left.mpr fun x h1 h2 ↦ by
            simp only [ntBinQ, ntBinSrc, ntBinDst, Finset.mem_insert, Finset.mem_singleton, ntB,
              ntR, ntP1, ntP2, ntI, ntJ, Fin.ext_iff] at h1 h2; omega⟩
  cover := fun x ↦ by
    by_cases h1 : x.1 < m
    · exact ⟨ntBinQ m ⟨x.1, h1⟩, by simp, by simp [ntBinQ, ntB, Fin.ext_iff]⟩
    · by_cases h2 : x.1 < 2 * m
      · exact ⟨ntBinQ m ⟨x.1 - m, by omega⟩, by simp, by simp [ntBinQ, ntR, Fin.ext_iff]; omega⟩
      · by_cases h3 : x.1 ≤ 2 * m + 2
        · exact ⟨ntBinSrc m, by simp, by simp [ntBinSrc, ntP1, ntP2, ntI, Fin.ext_iff]; omega⟩
        · exact ⟨ntBinDst m, by simp, by simp [ntBinDst, ntJ, Fin.ext_iff]; omega⟩
  valid := fun B hB ↦ by
    rcases List.mem_append.mp hB with hq | ht
    · rcases List.mem_map.mp hq with ⟨q, _, rfl⟩; exact (ntBinQ_valid m q).1
    · rcases (by simpa using ht : B = ntBinSrc m ∨ B = ntBinDst m) with rfl | rfl <;>
        [exact (ntBinSrc_valid m).1; exact CBPPInstance.isPattern_singleton _ _]

private lemma binOf_ntB {m : ℕ} (hm : 1 ≤ m) (q : Fin m) :
    binOf (nonTightPrevPacking hm) (ntB m q) = ntBinQ m q :=
  (eq_binOf_of_mem (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩)))
    (Finset.mem_insert_self _ _)).symm

private lemma binOf_ntR {m : ℕ} (hm : 1 ≤ m) (q : Fin m) :
    binOf (nonTightPrevPacking hm) (ntR m q) = ntBinQ m q :=
  (eq_binOf_of_mem (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩)))
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).symm

private lemma binOf_ntSrc {m : ℕ} (hm : 1 ≤ m) (x : Fin (2 * m + 4)) (hx : x ∈ ntBinSrc m) :
    binOf (nonTightPrevPacking hm) x = ntBinSrc m :=
  (eq_binOf_of_mem (B := ntBinSrc m) (List.mem_append.mpr (.inr List.mem_cons_self)) hx).symm

private lemma binOf_ntJ {m : ℕ} (hm : 1 ≤ m) :
    binOf (nonTightPrevPacking hm) (ntJ m) = ntBinDst m :=
  (eq_binOf_of_mem (B := ntBinDst m)
    (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ List.mem_cons_self)))
    (Finset.mem_singleton_self _)).symm

private lemma finRange_split_nt (m : ℕ) : List.finRange (2 * m + 4) =
    (List.finRange m).map (ntB m) ++ (List.finRange m).map (ntR m) ++
      [ntP1 m, ntP2 m, ntI m, ntJ m] := by
  have hmB : ((List.finRange m).map (ntB m)).length = m := by simp
  refine List.ext_getElem (by simp; omega) fun k hk1 _ ↦ ?_
  rw [List.getElem_finRange]; simp only [List.append_assoc]
  by_cases h1 : k < m
  · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_finRange]; rfl
  · rw [List.getElem_append_right (by simp; omega)]
    by_cases h2 : k < 2 * m
    · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_finRange]
      apply Fin.ext; dsimp [ntR]; rw [hmB]; omega
    · rw [List.getElem_append_right (by simp; omega)]
      have hlen : k < 2 * m + 4 := by simpa only [List.length_finRange] using hk1
      have hk4 : k - ((List.finRange m).map (ntB m)).length -
          ((List.finRange m).map (ntR m)).length = k - 2 * m := by simp; omega
      rcases (by omega : k - 2 * m = 0 ∨ k - 2 * m = 1 ∨ k - 2 * m = 2 ∨ k - 2 * m = 3) with
        h | h | h | h <;>
        · simp only [hk4.trans h]; apply Fin.ext; dsimp [ntP1, ntP2, ntI, ntJ]; omega

private lemma ntBinQ_erase_B (m : ℕ) (q : Fin m) : (ntBinQ m q).erase (ntB m q) = {ntR m q} := by
  rw [ntBinQ]; exact Finset.erase_insert (by have := q.isLt; simp [ntB, ntR, Fin.ext_iff]; omega)

private lemma ntBinQ_erase_R (m : ℕ) (q : Fin m) : (ntBinQ m q).erase (ntR m q) = {ntB m q} := by
  rw [ntBinQ, Finset.pair_comm]
  exact Finset.erase_insert (by have := q.isLt; simp [ntB, ntR, Fin.ext_iff]; omega)

private lemma ntBinSrc_erase_ntI (m : ℕ) : (ntBinSrc m).erase (ntI m) = {ntP1 m, ntP2 m} := by
  ext x; simp only [ntBinSrc, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro ⟨hne, rfl | rfl | rfl⟩ <;> [exact .inl rfl; exact .inr rfl;
      exact absurd rfl hne],
    by rintro (rfl | rfl) <;>
      [exact ⟨by simp [ntP1, ntI], .inl rfl⟩; exact ⟨by simp [ntP2, ntI], .inr (.inl rfl)⟩]⟩

private lemma nt_items'_eq {m : ℕ} (hm : 1 ≤ m) :
    swapAndMoveRemovable (nonTightPrevInst m) (nonTightPrevPacking hm)
        (List.finRange (2 * m + 4)) =
      (List.finRange m).map (ntB m) ++ (List.finRange m).map (ntR m) ++
        [ntP1 m, ntP2 m, ntJ m] := by
  have h12 : ntP1 m ≠ ntP2 m := by simp [ntP1, ntP2]
  have h1i : ntP1 m ≠ ntI m := by simp [ntP1, ntI]
  have h2i : ntP2 m ≠ ntI m := by simp [ntP2, ntI]
  have hc1 := ntColor_P1 m; have hc2 := ntColor_P2 m
  have hp1 : ((binOf (nonTightPrevPacking hm) (ntP1 m)).erase (ntP1 m)).HasNonAdjColorPerm
      (nonTightPrevInst m).color := by
    rw [binOf_ntSrc hm _ (by simp [ntBinSrc]), ntBinSrc, Finset.erase_insert (by simp [h12, h1i])]
    exact (pair_hasNonAdj_and_tight_none h2i (by rw [hc2, ntColor_I]; omega)).1
  have hp2 : ((binOf (nonTightPrevPacking hm) (ntP2 m)).erase (ntP2 m)).HasNonAdjColorPerm
      (nonTightPrevInst m).color := by
    rw [binOf_ntSrc hm _ (by simp [ntBinSrc]), ntBinSrc, Finset.insert_comm (ntP1 m),
      Finset.erase_insert (by simp [h12.symm, h2i])]
    exact (pair_hasNonAdj_and_tight_none h1i (by rw [hc1, ntColor_I]; omega)).1
  have hi' : ¬ ((binOf (nonTightPrevPacking hm) (ntI m)).erase (ntI m)).HasNonAdjColorPerm
      (nonTightPrevInst m).color := by
    rw [binOf_ntSrc hm _ (by simp [ntBinSrc]), ntBinSrc_erase_ntI]
    exact not_hasNonAdj_pair_eq h12 (hc1.trans hc2.symm)
  have hj' : ((binOf (nonTightPrevPacking hm) (ntJ m)).erase (ntJ m)).HasNonAdjColorPerm
      (nonTightPrevInst m).color := by
    rw [binOf_ntJ hm, ntBinDst, Finset.erase_singleton]; exact Finset.hasNonAdjColorPerm_empty _
  have her : ∀ (d : DecidableEq (Fin (2 * m + 4))) (A : Finset (Fin (2 * m + 4)))
      (x : Fin (2 * m + 4)),
      @Finset.erase _ d A x = @Finset.erase _ (instDecidableEqFin (2 * m + 4)) A x :=
    fun d _ _ ↦ by rw [Subsingleton.elim d (instDecidableEqFin (2 * m + 4))]
  classical
  rw [swapAndMoveRemovable_def, finRange_split_nt m, List.filter_append, List.filter_append]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) (by
      simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, her, hp1, hp2, hi', hj',
        ↓reduceIte]) <;>
    refine List.filter_eq_self.mpr fun x hx ↦ decide_eq_true_eq.mpr ?_ <;>
    rcases List.mem_map.mp hx with ⟨q, _, rfl⟩
  · rw [binOf_ntB hm q, her, ntBinQ_erase_B]; exact Finset.hasNonAdjColorPerm_singleton _ _
  · rw [binOf_ntR hm q, her, ntBinQ_erase_R]; exact Finset.hasNonAdjColorPerm_singleton _ _

private lemma nt_resCap_src {m : ℕ} (hm : 1 ≤ m) :
    (nonTightPrevInst m).resCap (binOf (nonTightPrevPacking hm) (ntI m)) = 2 := by
  rw [binOf_ntSrc hm (ntI m) (by simp [ntBinSrc]), CBPPInstance.resCap_apply, ntBinSrc,
    Finset.sum_insert (by simp [ntP1, ntP2, ntI]), Finset.sum_pair (by simp [ntP2, ntI]),
    ntWeight_ge m (ntP1 m) (by simp [ntP1]), ntWeight_ge m (ntP2 m) (by simp [ntP2]),
    ntWeight_ge m (ntI m) (by simp [ntI])]; norm_num [nonTightPrevInst]

private lemma nt_swap_valid {m : ℕ} (hm : 1 ≤ m) :
    IsValidSwapSym (nonTightPrevInst m) (nonTightPrevPacking hm) (ntI m) (ntJ m) ∧
      (insert (ntJ m) ((binOf (nonTightPrevPacking hm) (ntI m)).erase (ntI m))).tightColor
        (nonTightPrevInst m).color = some 0 := by
  have hc1 := ntColor_P1 m; have hc2 := ntColor_P2 m
  have hBi : insert (ntJ m) ((binOf (nonTightPrevPacking hm) (ntI m)).erase (ntI m)) =
      {ntP1 m, ntP2 m, ntJ m} := by
    rw [binOf_ntSrc hm _ (by simp [ntBinSrc]), ntBinSrc_erase_ntI]; ext x; simp; tauto
  obtain ⟨hcBi, htBi⟩ := triple_hasNonAdj_and_tight (a := ntP1 m) (b := ntP2 m) (d := ntJ m)
    (c := (nonTightPrevInst m).color) (by simp [ntP1, ntP2]) (by simp [ntP1, ntJ])
    (by simp [ntP2, ntJ]) (hc1.trans hc2.symm) (by rw [ntColor_J, hc1]; omega)
  have hne : binOf (nonTightPrevPacking hm) (ntI m) ≠ binOf (nonTightPrevPacking hm) (ntJ m) := by
    rw [binOf_ntSrc hm _ (by simp [ntBinSrc]), binOf_ntJ hm]; intro heq
    have hmem : ntJ m ∈ ntBinSrc m := heq ▸ Finset.mem_singleton_self _
    simp [ntBinSrc, ntP1, ntP2, ntI, ntJ] at hmem
  refine ⟨(isValidSwapSym_iff _ _ _ _).mpr ⟨hne, ?_, ?_, hBi ▸ hcBi, by
      rw [binOf_ntJ hm, ntBinDst, Finset.erase_singleton]
      simp [Finset.hasNonAdjColorPerm_singleton]⟩,
    by rw [hBi, htBi, hc1]⟩
  · rw [nt_resCap_src hm, ntWeight_ge m (ntI m) (by simp [ntI]),
      ntWeight_ge m (ntJ m) (by simp [ntJ])]; norm_num
  · rw [binOf_ntJ hm, CBPPInstance.resCap_apply, ntBinDst, Finset.sum_singleton,
      ntWeight_ge m (ntJ m) (by simp [ntJ]), ntWeight_ge m (ntI m) (by simp [ntI])]
    norm_num [nonTightPrevInst]

private lemma ntBinQ_ne_src_dst {m : ℕ} (hm : 1 ≤ m) (q : Fin m) :
    ntBinQ m q ≠ binOf (nonTightPrevPacking hm) (ntI m) ∧
      ntBinQ m q ≠ binOf (nonTightPrevPacking hm) (ntJ m) := by
  rw [binOf_ntSrc hm _ (by simp [ntBinSrc]), binOf_ntJ hm]; constructor <;> intro heq
  · have : ntB m q ∈ ntBinSrc m := heq ▸ Finset.mem_insert_self _ _
    simp [ntBinSrc, ntB, ntP1, ntP2, ntI, Fin.ext_iff] at this; omega
  · have : ntB m q ∈ ntBinDst m := heq ▸ Finset.mem_insert_self _ _
    simp [ntBinDst, ntB, ntJ, Fin.ext_iff] at this; omega

/-- **Exact linear step count on `nonTightPrevInst m`**: under `swapAndMovePrevTight`,
`swapAndMoveScan` for `(i, j)` starts at `l₀ = 2 * m` and visits every index `2 * m, …, m + 1`
one step at a time, taking exact `m` steps (`O(n)`). -/
theorem swapAndMove_nonTight_prev_exact {m : ℕ} (hm : 1 ≤ m) :
    let inst := nonTightPrevInst m
    let S := nonTightPrevPacking hm
    let items := List.finRange (2 * m + 4)
    let items' := swapAndMoveRemovable inst S items
    let prev := swapAndMovePrevTight inst S items'
    let i : Fin (2 * m + 4) := ⟨2 * m + 2, by omega⟩
    let j : Fin (2 * m + 4) := ⟨2 * m + 3, by omega⟩
    let ti := (insert j ((binOf S i).erase i)).tightColor inst.color
    let l0 := swapAndMoveStartIdx inst S items' i j
    (swapAndMoveScan inst S items' prev i j ti l0).2 = m := by
  classical
  dsimp only; set inst := nonTightPrevInst m; set S := nonTightPrevPacking hm
  set items := List.finRange (2 * m + 4); have hitems' := nt_items'_eq hm
  set items' := swapAndMoveRemovable inst S items; set prev := swapAndMovePrevTight inst S items'
  set i : Fin (2 * m + 4) := ntI m; set j : Fin (2 * m + 4) := ntJ m
  set ti := (insert j ((binOf S i).erase i)).tightColor inst.color
  have hlen : items'.length = 2 * m + 3 := by rw [hitems']; simp; omega
  have hgetB : ∀ k (hk : k < m), items'[k]'(by omega) = ntB m ⟨k, hk⟩ := fun k hk ↦
    (List.getElem_of_eq hitems' (by omega)).trans (by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_map, List.getElem_finRange]; rfl)
  have hgetR : ∀ k (hk : k < m), items'[m + k]'(by omega) = ntR m ⟨k, hk⟩ := fun k hk ↦
    (List.getElem_of_eq hitems' (by omega)).trans (by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp),
        List.getElem_map, List.getElem_finRange]; apply Fin.ext; simp [ntR])
  have hgetP1 : items'[2 * m]'(by omega) = ntP1 m :=
    (List.getElem_of_eq hitems' (by omega)).trans (by
      rw [List.getElem_append_right (by simp; omega)]
      have hidx : 2 * m - ((List.finRange m).map (ntB m) ++
          (List.finRange m).map (ntR m)).length = 0 := by simp; omega
      simp only [hidx]; rfl)
  have hsorted' : items'.Pairwise fun a b ↦ inst.weight a ≤ inst.weight b :=
    swapAndMoveRemovable_pairwise inst S (List.pairwise_iff_getElem.mpr fun _ _ ha hb hab ↦ by
      simp only [items, List.getElem_finRange]
      exact ntWeight_mono m (by simpa [items] using ha) (by simpa [items] using hb) (le_of_lt hab))
  have hres_i := nt_resCap_src hm
  have hl0 : swapAndMoveStartIdx inst S items' i j = 2 * m := by
    have hst := swapAndMoveStartIdx_spec inst S hsorted' i j
    have hge : 2 * m ≤ swapAndMoveStartIdx inst S items' i j :=
      (hst.2.1 (2 * m) (by omega) (by omega)).mp (by
        rw [nt_list_getElem_congr (by omega : 2 * m - 1 = m + (m - 1)) (by omega),
          hgetR (m - 1) (by omega), hres_i, ntWeight_ge m (ntI m) (by simp [ntI]),
          ntWeight_ge m (ntJ m) (by simp [ntJ]), ntWeight_R]; norm_num)
    have hlt : ¬ (2 * m + 1 ≤ swapAndMoveStartIdx inst S items' i j) := fun hbad ↦ by
      have hc := (hst.2.1 (2 * m + 1) (by omega) (by omega)).mpr hbad
      rw [nt_list_getElem_congr (by omega : 2 * m + 1 - 1 = 2 * m) (by omega), hgetP1, hres_i,
        ntWeight_ge m (ntI m) (by simp [ntI]), ntWeight_ge m (ntJ m) (by simp [ntJ]),
        ntWeight_ge m (ntP1 m) (by simp [ntP1])] at hc; linarith
    omega
  have hsw := nt_swap_valid hm; have hti : ti = some 0 := hsw.2
  have hcR : ∀ q : Fin m, inst.color (ntR m q) = 0 := fun q ↦
    ntColor_mid m (ntR m q) (by simp [ntR]) (by have := q.isLt; simp [ntR]; omega)
  have hprevR : ∀ d (hd : d < m), prev.getD (m + 1 + d) 0 = m + d := fun d hd ↦ by
    have helem : items'[m + 1 + d - 1]'(by omega) = ntR m ⟨d, hd⟩ :=
      (nt_list_getElem_congr (by omega : m + 1 + d - 1 = m + d) (by omega)).trans (hgetR d hd)
    refine (nt_list_getD_eq _ (by simp [prev]; omega)).trans ?_
    rw [swapAndMovePrevTight_succ inst S (by omega) (by omega)]
    have hnone : (binOf S (items'[m + 1 + d - 1]'(by omega))).tightColor inst.color = none := by
      rw [helem, binOf_ntR hm]; exact (ntBinQ_valid m ⟨d, hd⟩).2
    dsimp only; rw [hnone, ite_eq_right_iff.mpr fun h ↦ by simp at h]; omega
  have hscan_d : ∀ d (hd : d < m),
      (swapAndMoveScan inst S items' prev i j ti (m + 1 + d)).2 = d + 1 := fun d ↦ by
    induction d with
    | zero =>
      intro hd
      have helem : items'[m + 1 + 0 - 1]'(by omega) = ntR m ⟨0, hd⟩ :=
        (nt_list_getElem_congr (by omega : m + 1 + 0 - 1 = m + 0) (by omega)).trans (hgetR 0 hd)
      have hnb := binOf_ntR hm ⟨0, hd⟩ ▸ ntBinQ_ne_src_dst hm ⟨0, hd⟩
      refine nt_scan_step_hit (by omega) (by omega) (helem ▸ hnb.1) (helem ▸ hnb.2)
        (by rw [helem, hti, hcR]) (hprevR 0 hd).symm ⟨hm, by omega⟩ ?_
      rw [nt_list_getElem_congr (by omega : m + 0 - 1 = m - 1) (by omega), hgetB (m - 1) (by omega)]
      have hbb := binOf_ntB hm ⟨m - 1, by omega⟩ ▸ ntBinQ_ne_src_dst hm ⟨m - 1, by omega⟩
      exact isValidSwapAndMove_of_isValidSwapSym hsw.1 hbb.1 hbb.2
        (by rw [hres_i, ntWeight_ge m (ntI m) (by simp [ntI]),
          ntWeight_ge m (ntJ m) (by simp [ntJ]), ntWeight_B]; norm_num)
        ((swapBin_insert_hasNonAdj_iff hsw.1 hbb.1 hbb.2).mpr
          (by change ti ≠ some (inst.color (ntB m ⟨m - 1, by omega⟩)); rw [hti, ntColor_B]; simp))
        (by rw [binOf_ntB hm, ntBinQ_erase_B]; exact Finset.hasNonAdjColorPerm_singleton _ _)
    | succ d ih =>
      intro hd
      have helem : items'[m + 1 + (d + 1) - 1]'(by omega) = ntR m ⟨d + 1, hd⟩ :=
        (nt_list_getElem_congr (by omega : m + 1 + (d + 1) - 1 = m + (d + 1)) (by omega)).trans
          (hgetR (d + 1) hd)
      have hnb := binOf_ntR hm ⟨d + 1, hd⟩ ▸ ntBinQ_ne_src_dst hm ⟨d + 1, hd⟩
      have hnv : ¬ IsValidSwapAndMove inst S i j (items'[m + (d + 1) - 1]'(by omega)) := fun hv ↦ by
        have hvi := (isValidSwapAndMove_iff inst S i j (items'[m + (d + 1) - 1]'(by omega))).mp hv
        have helem' : items'[m + (d + 1) - 1]'(by omega) = ntR m ⟨d, by omega⟩ :=
          (nt_list_getElem_congr (by omega : m + (d + 1) - 1 = m + d) (by omega)).trans (hgetR d _)
        exact (swapBin_insert_hasNonAdj_iff hsw.1 hvi.2.1 hvi.2.2.1).mp hvi.2.2.2.2.2.2.1
          (by change ti = some (inst.color (items'[m + (d + 1) - 1]'(by omega)))
              rw [hti, helem', hcR])
      rw [nt_scan_step_skip (by omega) (by omega) (helem ▸ hnb.1) (helem ▸ hnb.2)
        (by rw [helem, hti, hcR]) (hprevR (d + 1) hd).symm ⟨by omega, by omega⟩ (by omega) hnv]
      rw [show m + (d + 1) = m + 1 + d by omega]
      exact congrArg Nat.succ (ih (by omega))
  change (swapAndMoveScan inst S items' prev i j ti (swapAndMoveStartIdx inst S items' i j)).2 = m
  rw [hl0]; exact (congrArg (fun k ↦ (swapAndMoveScan inst S items' prev i j ti k).2)
    (by omega : 2 * m = m + 1 + (m - 1))).trans ((hscan_d (m - 1) (by omega)).trans (by omega))

private lemma mul_add_lt_pow (C : ℕ) : C * (C + 14) < 2 ^ (C + 10) := by
  induction C with
  | zero => norm_num
  | succ k ih =>
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | _ <;> [norm_num; norm_num; skip]
    have : (k + 1) * (k + 1 + 14) = k * (k + 14) + (2 * k + 15) := by ring
    have : 2 * k + 15 ≤ k * (k + 14) := by nlinarith
    have : 2 ^ (k + 1 + 10) = 2 * 2 ^ (k + 10) := by rw [Nat.pow_succ]; ring
    omega

/-- **Case-1 Complexity Erratum (`sn-article.tex:410-412, 428`)**: for every constant `C : ℕ`,
there exist a CBPP instance, packing `S` with `|B| ≤ 3` for every `B ∈ S.bins`, weight-sorted
permutation `items` of all items, and valid swap `(i, j)` such that the literal
`swapAndMovePrevTight` scan takes strictly more than `C * (Nat.log 2 (items'.length + 1) + 3)`
steps. -/
theorem swapAndMove_nonTight_prev_linear_scan (C : ℕ) :
    ∃ (n : ℕ) (inst : CBPPInstance (Fin n) ℕ) (S : CBPPPacking inst)
      (items : List (Fin n)) (i j : Fin n),
      items.Perm Finset.univ.toList ∧
      (items.Pairwise fun a b ↦ inst.weight a ≤ inst.weight b) ∧
      IsValidSwapSym inst S i j ∧
      (∀ B ∈ S.bins, B.card ≤ 3) ∧
      let items' := swapAndMoveRemovable inst S items
      let prev := swapAndMovePrevTight inst S items'
      let l := swapAndMoveStartIdx inst S items' i j
      let ti := (insert j ((binOf S i).erase i)).tightColor inst.color
      C * (Nat.log 2 (items'.length + 1) + 3) <
        (swapAndMoveScan inst S items' prev i j ti l).2 := by
  set m := 2 ^ (C + 10); have hm : 1 ≤ m := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨2 * m + 4, nonTightPrevInst m, nonTightPrevPacking hm, List.finRange (2 * m + 4),
    ⟨2 * m + 2, by omega⟩, ⟨2 * m + 3, by omega⟩, (List.perm_ext_iff_of_nodup
      (List.nodup_finRange _) (Finset.nodup_toList _)).mpr fun _ ↦ by simp,
    List.pairwise_iff_getElem.mpr fun _ _ ha hb hab ↦ by
      simp only [List.getElem_finRange]
      exact ntWeight_mono m (by simpa using ha) (by simpa using hb) (le_of_lt hab),
    (nt_swap_valid hm).1, fun B hB ↦ ?_, ?_⟩
  · rcases List.mem_append.mp hB with hq | htail
    · rcases List.mem_map.mp hq with ⟨q, _, rfl⟩
      rw [ntBinQ, Finset.card_pair (by have := q.isLt; simp [ntB, ntR, Fin.ext_iff]; omega)]
      norm_num
    · rcases (by simpa using htail : B = ntBinSrc m ∨ B = ntBinDst m) with rfl | rfl
      · rw [ntBinSrc, Finset.card_insert_of_notMem (by simp [ntP1, ntP2, ntI]),
          Finset.card_pair (by simp [ntP2, ntI])]
      · rw [ntBinDst, Finset.card_singleton]; norm_num
  · dsimp only; rw [swapAndMove_nonTight_prev_exact hm]
    have hlen : (swapAndMoveRemovable (nonTightPrevInst m) (nonTightPrevPacking hm)
        (List.finRange (2 * m + 4))).length = 2 * m + 3 := by rw [nt_items'_eq hm]; simp; omega
    have hpow_gt : 4 < 2 ^ (C + 11) :=
      lt_of_lt_of_le (by norm_num : 4 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hlt_pow : 2 * m + 3 + 1 < 2 ^ (C + 12) := by
      have : 2 * m = 2 ^ (C + 11) := by dsimp [m]; rw [Nat.pow_succ]; ring
      have : 2 ^ (C + 12) = 2 * 2 ^ (C + 11) := by rw [Nat.pow_succ]; ring
      omega
    have := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt_pow
    rw [hlen]; exact lt_of_le_of_lt (Nat.mul_le_mul_left C (by omega)) (mul_add_lt_pow C)

end NonTightPrevCounterexample

end Papers.arxiv_2310_04471
