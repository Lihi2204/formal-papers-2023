module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gupta, Marc van Kreveld, Othon
   Michail, Andreas Padalkin, "Collision Detection for Modular Robots -- it is easy to cause
   collisions and hard to avoid them", arXiv:2305.01015, https://arxiv.org/abs/2305.01015.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01015.ZonotopeBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `O(log² |t|)` Zonotope Collision Query (`arXiv:2305.01015`, Lemma 1)

This module completes the formalization of Lemma 1 (`lem:tree`):

* `rightChainVertex`, `leftChainVertex`: `O(log |t|)` evaluation of vertices on the strictly
  `y`-monotone right and left boundary chains of a dilated zonotope;
* `bsearchRight`, `bsearchLeft`: `O(log² |t|)` binary search locating the right and left
  boundary edges straddling `Δ.2 = target.2 - base.2`;
* `testZonotopeCollision` and `testZonotopeCollision_spec`: decides whether `target` overlaps a
  unit square centered in `treeZonotope base t` (`∃ p ∈ treeZonotope base t`,
  `|target.1 - p.1| < 1 ∧ |target.2 - p.2| < 1`) in `O(log² |t|)` unit-cost steps.
-/

namespace Papers.arxiv_2305_01015

public section

/-! ### Left and right boundary chains and binary search -/

/-- Step-counted query for the `i`-th right-chain vertex `u_i` of `treeZonotope (0, 0) t`
(`i < t.size` uses `kthKey` + `splitAt`; `i ≥ t.size` returns `t.posSum` in 1 step). -/
@[expose] def rightChainVertex (t : AugAVL) (i : ℕ) : Timed GridPos :=
  if i ≥ t.size then
    Timed.tick 1 t.posSum
  else
    (AugAVL.kthKey i t).bind fun od =>
      match od with
      | none => Timed.tick 1 t.posSum
      | some d =>
        (AugAVL.splitAt d t).map fun sr =>
          vecAdd sr.ltPos (vecAdd sr.eqNeg sr.gtNeg)

/-- Step-counted query for the `i`-th left-chain vertex `v_i` of `treeZonotope (0, 0) t`
(`i < t.size` uses `kthKey` + `splitAt`; `i ≥ t.size` returns `t.negSum` in 1 step). -/
@[expose] def leftChainVertex (t : AugAVL) (i : ℕ) : Timed GridPos :=
  if i ≥ t.size then
    Timed.tick 1 t.negSum
  else
    (AugAVL.kthKey i t).bind fun od =>
      match od with
      | none => Timed.tick 1 t.negSum
      | some d =>
        (AugAVL.splitAt d t).map fun sr =>
          vecAdd sr.ltNeg (vecAdd sr.eqPos sr.gtPos)

/-- Step-counted binary search along the right chain `u_lo.2 ≤ Δy ≤ u_hi.2`. -/
@[expose] def bsearchRight (t : AugAVL) (Δy : ℤ) : ℕ → ℕ → ℕ → Timed ℕ
  | 0, lo, _ => Timed.tick 1 lo
  | fuel + 1, lo, hi =>
    if lo + 1 ≥ hi then
      Timed.tick 1 lo
    else
      let mid := (lo + hi) / 2
      (rightChainVertex t mid).bind fun um =>
        if Δy ≤ um.2 then
          bsearchRight t Δy fuel lo mid
        else
          bsearchRight t Δy fuel mid hi

/-- Step-counted binary search along the left chain `v_hi.2 ≤ Δy ≤ v_lo.2`. -/
@[expose] def bsearchLeft (t : AugAVL) (Δy : ℤ) : ℕ → ℕ → ℕ → Timed ℕ
  | 0, lo, _ => Timed.tick 1 lo
  | fuel + 1, lo, hi =>
    if lo + 1 ≥ hi then
      Timed.tick 1 lo
    else
      let mid := (lo + hi) / 2
      (leftChainVertex t mid).bind fun vm =>
        if Δy ≤ vm.2 then
          bsearchLeft t Δy fuel mid hi
        else
          bsearchLeft t Δy fuel lo mid

/-- Step-counted collision test (`arXiv:2305.01015`, Lemma 1): tests whether `target` overlaps
a unit square centered in `treeZonotope base t`, i.e., `∃ p ∈ treeZonotope base t`,
`|target.1 - p.1| < 1 ∧ |target.2 - p.2| < 1`, in `O(log² |t|)` unit-cost steps. -/
@[expose] def testZonotopeCollision (base target : GridPos) (t : AugAVL) : Timed Bool :=
  (dilateTree t).bind fun t' =>
    let Δ := vecSub target base
    let yMin := t'.negSum.2
    let yMax := t'.posSum.2
    if !(yMin < Δ.2 ∧ Δ.2 < yMax) then
      Timed.tick 1 false
    else
      let fuel := Nat.log 2 t'.size + 2
      (bsearchRight t' Δ.2 fuel 1 t'.size).bind fun iR =>
      (AugAVL.kthKey iR t').bind fun odR =>
        match odR with
        | none => Timed.tick 1 false
        | some dR =>
          (AugAVL.splitAt dR t').bind fun srR =>
            let uR := vecAdd srR.ltPos (vecAdd srR.eqNeg srR.gtNeg)
            let nR : GridPos := (dR.dy, -dR.dx)
            if !(vecDot Δ nR < vecDot uR nR) then
              Timed.tick 1 false
            else
              (bsearchLeft t' Δ.2 fuel 1 t'.size).bind fun iL =>
              (AugAVL.kthKey iL t').bind fun odL =>
                match odL with
                | none => Timed.tick 1 false
                | some dL =>
                  (AugAVL.splitAt dL t').map fun srL =>
                    let vL := vecAdd srL.ltNeg (vecAdd srL.eqPos srL.gtPos)
                    let nL : GridPos := (-dL.dy, dL.dx)
                    decide (vecDot Δ nL < vecDot vL nL)

/-! ### Step bounds and binary-search invariants -/

private theorem rightChainVertex_steps {t : AugAVL} (hv : t.Valid) (i : ℕ) :
    (rightChainVertex t i).steps ≤ 2 * t.height + 2 := by
  unfold rightChainVertex
  split_ifs
  · simp
  · simp only [Timed.steps_bind]
    have hk := (AugAVL.kthKey_spec hv.2.1 i).2
    cases h : (AugAVL.kthKey i t).val with
    | none => simp; omega
    | some d =>
      have hs := (AugAVL.splitAt_spec d hv.1 hv.2.1).2.2.2.2.2.2
      simp only [Timed.steps_map]; omega

private theorem leftChainVertex_steps {t : AugAVL} (hv : t.Valid) (i : ℕ) :
    (leftChainVertex t i).steps ≤ 2 * t.height + 2 := by
  unfold leftChainVertex
  split_ifs
  · simp
  · simp only [Timed.steps_bind]
    have hk := (AugAVL.kthKey_spec hv.2.1 i).2
    cases h : (AugAVL.kthKey i t).val with
    | none => simp; omega
    | some d =>
      have hs := (AugAVL.splitAt_spec d hv.1 hv.2.1).2.2.2.2.2.2
      simp only [Timed.steps_map]; omega

private theorem bsearchRight_steps {t : AugAVL} (hv : t.Valid) (Δy : ℤ) (fuel lo hi : ℕ) :
    (bsearchRight t Δy fuel lo hi).steps ≤ fuel * (2 * t.height + 2) + 1 := by
  induction fuel generalizing lo hi with
  | zero => simp [bsearchRight]
  | succ f ih =>
    unfold bsearchRight
    split_ifs
    · simp
    · simp only [Timed.steps_bind]
      have h1 := rightChainVertex_steps hv ((lo + hi) / 2)
      split_ifs
      · have h2 := ih lo ((lo + hi) / 2); nlinarith
      · have h2 := ih ((lo + hi) / 2) hi; nlinarith

private theorem bsearchLeft_steps {t : AugAVL} (hv : t.Valid) (Δy : ℤ) (fuel lo hi : ℕ) :
    (bsearchLeft t Δy fuel lo hi).steps ≤ fuel * (2 * t.height + 2) + 1 := by
  induction fuel generalizing lo hi with
  | zero => simp [bsearchLeft]
  | succ f ih =>
    unfold bsearchLeft
    split_ifs
    · simp
    · simp only [Timed.steps_bind]
      have h1 := leftChainVertex_steps hv ((lo + hi) / 2)
      split_ifs
      · have h2 := ih ((lo + hi) / 2) hi; nlinarith
      · have h2 := ih lo ((lo + hi) / 2); nlinarith

private theorem bsearchRight_correct {t : AugAVL} (Δy : ℤ) (fuel lo hi : ℕ)
    (hlo : (rightChainVertex t lo).val.2 ≤ Δy)
    (hhi : Δy ≤ (rightChainVertex t hi).val.2)
    (hspan : hi - lo ≤ 2 ^ fuel)
    (hlt : lo < hi) :
    let i := (bsearchRight t Δy fuel lo hi).val
    lo ≤ i ∧ i < hi ∧
    (rightChainVertex t i).val.2 ≤ Δy ∧
    Δy ≤ (rightChainVertex t (i + 1)).val.2 := by
  induction fuel generalizing lo hi with
  | zero =>
    have h1 : hi = lo + 1 := by simp at hspan; omega
    subst h1
    simp only [bsearchRight, Timed.val_tick]
    exact ⟨le_refl _, by omega, hlo, hhi⟩
  | succ f ih =>
    unfold bsearchRight
    by_cases hdone : lo + 1 ≥ hi
    · have h1 : hi = lo + 1 := by omega
      subst h1
      simp only [hdone, ↓reduceIte, Timed.val_tick]
      exact ⟨le_refl _, by omega, hlo, hhi⟩
    · simp only [hdone, ↓reduceIte, Timed.val_bind]
      set mid := (lo + hi) / 2
      have hlm : lo < mid := by omega
      have hmh : mid < hi := by omega
      have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
      split_ifs with hcmp
      · rcases ih lo mid hlo hcmp (by omega) hlm with ⟨a, b, c, d⟩
        exact ⟨a, lt_trans b hmh, c, d⟩
      · push Not at hcmp
        rcases ih mid hi (le_of_lt hcmp) hhi (by omega) hmh with ⟨a, b, c, d⟩
        exact ⟨le_trans (le_of_lt hlm) a, b, c, d⟩

private theorem bsearchLeft_correct {t : AugAVL} (Δy : ℤ) (fuel lo hi : ℕ)
    (hlo : Δy ≤ (leftChainVertex t lo).val.2)
    (hhi : (leftChainVertex t hi).val.2 ≤ Δy)
    (hspan : hi - lo ≤ 2 ^ fuel)
    (hlt : lo < hi) :
    let i := (bsearchLeft t Δy fuel lo hi).val
    lo ≤ i ∧ i < hi ∧
    (leftChainVertex t (i + 1)).val.2 ≤ Δy ∧
    Δy ≤ (leftChainVertex t i).val.2 := by
  induction fuel generalizing lo hi with
  | zero =>
    have h1 : hi = lo + 1 := by simp at hspan; omega
    subst h1
    simp only [bsearchLeft, Timed.val_tick]
    exact ⟨le_refl _, by omega, hhi, hlo⟩
  | succ f ih =>
    unfold bsearchLeft
    by_cases hdone : lo + 1 ≥ hi
    · have h1 : hi = lo + 1 := by omega
      subst h1
      simp only [hdone, ↓reduceIte, Timed.val_tick]
      exact ⟨le_refl _, by omega, hhi, hlo⟩
    · simp only [hdone, ↓reduceIte, Timed.val_bind]
      set mid := (lo + hi) / 2
      have hlm : lo < mid := by omega
      have hmh : mid < hi := by omega
      have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
      split_ifs with hcmp
      · rcases ih mid hi hcmp hhi (by omega) hmh with ⟨a, b, c, d⟩
        exact ⟨le_trans (le_of_lt hlm) a, b, c, d⟩
      · push Not at hcmp
        rcases ih lo mid hlo (le_of_lt hcmp) (by omega) hlm with ⟨a, b, c, d⟩
        exact ⟨a, lt_trans b hmh, c, d⟩

/-! ### Sorted-list partition helpers for chain steps -/

private theorem toList_pairwise_lt {t : AugAVL} (ho : t.Ordered) :
    t.toList.Pairwise (fun a b => a.1 < b.1) := by
  induction t with
  | nil => simp
  | node k _ _ _ _ _ _ l r ihl ihr =>
    rcases ho with ⟨hlo, hro, hkl, hkr⟩
    simp only [AugAVL.toList_node, List.pairwise_append, List.pairwise_cons]
    refine ⟨ihl hlo, ⟨fun b hb => hkr b hb, ihr hro⟩, fun a ha b hb => ?_⟩
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hkl a ha
    · exact lt_trans (hkl a ha) (hkr b hb)

private theorem toList_sorted_getElem_lt {t : AugAVL} (ho : t.Ordered) {i j : ℕ}
    (hij : i < j) (hj : j < t.toList.length) :
    t.toList[i].1 < t.toList[j].1 :=
  List.pairwise_iff_getElem.mp (toList_pairwise_lt ho) i j (lt_trans hij hj) hj hij

private theorem first_key_eq_horiz {t : AugAVL} (hv : t.Valid)
    (hhas : AugAVL.lookup LineDir.horiz t ≠ (0, 0)) (hne : 0 < t.toList.length) :
    t.toList[0].1 = LineDir.horiz := by
  have hm := mem_toList_of_lookup_ne_zero hv.1 LineDir.horiz hhas
  rcases List.getElem_of_mem hm with ⟨j, hj, hjeq⟩
  by_cases hj0 : j = 0
  · subst hj0; exact congrArg Prod.fst hjeq
  · have hlt := toList_sorted_getElem_lt hv.1 (Nat.pos_of_ne_zero hj0) hj
    rw [hjeq] at hlt
    exact absurd hlt (not_lt.mpr (LineDir.horiz_le _))

private theorem filter_split_le_end (L : List (LineDir × ℕ × ℕ)) (d : LineDir)
    (hL : ∀ e ∈ L, e.1 ≤ d) (hP : L.Pairwise (fun a b => a.1 < b.1)) :
    L.filter (fun e => decide (e.1 < d)) ++ L.filter (fun e => decide (e.1 = d)) = L := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at hP
    rcases lt_or_eq_of_le (hL x (by simp)) with hxlt | hxeq
    · simp only [List.filter_cons, decide_eq_true hxlt, decide_eq_false (ne_of_lt hxlt),
        Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact congrArg (x :: ·) (ih (fun e he => hL e (List.mem_cons_of_mem _ he)) hP.2)
    · have hxs_nil : xs = [] := by
        cases xs with
        | nil => rfl
        | cons y ys => exact absurd (hxeq ▸ hP.1 y (by simp)) (not_lt.mpr (hL y (by simp)))
      subst hxs_nil; simp [hxeq]

private theorem filter_split_adjacent_lt (L : List (LineDir × ℕ × ℕ)) (d d₁ : LineDir)
    (hlt : d < d₁) (hnb : ∀ e ∈ L, ¬ (d < e.1 ∧ e.1 < d₁))
    (hP : L.Pairwise (fun a b => a.1 < b.1)) :
    L.filter (fun e => decide (e.1 < d₁)) =
      L.filter (fun e => decide (e.1 < d)) ++ L.filter (fun e => decide (e.1 = d)) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at hP
    have ih' := ih (fun e he => hnb e (List.mem_cons_of_mem _ he)) hP.2
    by_cases hx1 : x.1 < d
    · simp only [List.filter_cons, decide_eq_true hx1, decide_eq_true (lt_trans hx1 hlt),
        decide_eq_false (ne_of_lt hx1), Bool.false_eq_true, ↓reduceIte, List.cons_append, ih']
    · by_cases hx2 : x.1 = d
      · have hxs_lt : xs.filter (fun e => decide (e.1 < d)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy; simp only [decide_eq_true_eq, not_lt]; exact le_of_lt (hx2 ▸ hP.1 y hy)
        simp only [List.filter_cons, decide_eq_false hx1, decide_eq_true hx2,
          decide_eq_true (hx2 ▸ hlt), Bool.false_eq_true, ↓reduceIte, ih', hxs_lt, List.nil_append]
      · have hxgt : d < x.1 := lt_of_le_of_ne (not_lt.mp hx1) (Ne.symm hx2)
        have hxnot : ¬ x.1 < d₁ := fun h => hnb x (by simp) ⟨hxgt, h⟩
        simp only [List.filter_cons, decide_eq_false hx1, decide_eq_false hx2,
          decide_eq_false hxnot, Bool.false_eq_true, ↓reduceIte, ih']

private theorem filter_split_adjacent_gt (L : List (LineDir × ℕ × ℕ)) (d d₁ : LineDir)
    (hlt : d < d₁) (hnb : ∀ e ∈ L, ¬ (d < e.1 ∧ e.1 < d₁))
    (hP : L.Pairwise (fun a b => a.1 < b.1)) :
    L.filter (fun e => decide (e.1 = d₁)) ++ L.filter (fun e => decide (d₁ < e.1)) =
      L.filter (fun e => decide (d < e.1)) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at hP
    have ih' := ih (fun e he => hnb e (List.mem_cons_of_mem _ he)) hP.2
    by_cases hx1 : x.1 = d₁
    · have hxnot : ¬ d₁ < x.1 := by rw [hx1]; exact lt_irrefl _
      simp only [List.filter_cons, decide_eq_true hx1, decide_eq_true (hx1 ▸ hlt),
        decide_eq_false hxnot, Bool.false_eq_true, ↓reduceIte, List.cons_append, ih']
    · by_cases hx2 : d₁ < x.1
      · have hxs_eq : xs.filter (fun e => decide (e.1 = d₁)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy; simp only [decide_eq_true_eq]
          exact ne_of_gt (lt_trans hx2 (hP.1 y hy))
        simp only [List.filter_cons, decide_eq_false hx1, decide_eq_true hx2,
          decide_eq_true (lt_trans hlt hx2), Bool.false_eq_true, ↓reduceIte]
        rw [← ih', hxs_eq, List.nil_append, List.nil_append]
      · have hxle : x.1 < d₁ := lt_of_le_of_ne (not_lt.mp hx2) hx1
        have hxnot : ¬ d < x.1 := fun h => hnb x (by simp) ⟨h, hxle⟩
        simp only [List.filter_cons, decide_eq_false hx1, decide_eq_false hx2,
          decide_eq_false hxnot, Bool.false_eq_true, ↓reduceIte, ih']

private theorem no_key_between_adjacent {t : AugAVL} (ho : t.Ordered) {i : ℕ}
    (hi1 : i + 1 < t.toList.length) :
    ∀ e ∈ t.toList, ¬ (t.toList[i].1 < e.1 ∧ e.1 < t.toList[i + 1].1) := by
  intro e he ⟨h1, h2⟩
  rcases List.getElem_of_mem he with ⟨j, hj, rfl⟩
  by_cases hji : j ≤ i
  · rcases eq_or_lt_of_le hji with rfl | hlt
    · exact lt_irrefl _ h1
    · exact lt_asymm h1 (toList_sorted_getElem_lt ho hlt (by omega))
  · rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with rfl | hlt
    · exact lt_irrefl _ h2
    · exact lt_asymm h2 (toList_sorted_getElem_lt ho hlt hj)

private theorem chain_step_eq {t : AugAVL} (hv : t.Valid) {i : ℕ} (hi : i < t.size) :
    let d := t.toList[i]'(by rw [AugAVL.length_toList_eq_size hv.2.1]; exact hi)
    let sr := (AugAVL.splitAt d.1 t).val
    (rightChainVertex t i).val = vecAdd sr.ltPos (vecAdd sr.eqNeg sr.gtNeg) ∧
    (rightChainVertex t (i + 1)).val = vecAdd sr.ltPos (vecAdd sr.eqPos sr.gtNeg) ∧
    (leftChainVertex t i).val = vecAdd sr.ltNeg (vecAdd sr.eqPos sr.gtPos) ∧
    (leftChainVertex t (i + 1)).val = vecAdd sr.ltNeg (vecAdd sr.eqNeg sr.gtPos) := by
  intro d sr
  have hsz := AugAVL.length_toList_eq_size hv.2.1
  have hilt : i < t.toList.length := by omega
  have hk_i : (AugAVL.kthKey i t).val = some d.1 := by
    rw [(AugAVL.kthKey_spec hv.2.1 i).1, List.getElem?_eq_getElem hilt]; rfl
  have hr_i : (rightChainVertex t i).val = vecAdd sr.ltPos (vecAdd sr.eqNeg sr.gtNeg) := by
    unfold rightChainVertex; simp only [show ¬ i ≥
      t.size by omega, ↓reduceIte, Timed.val_bind, hk_i]
    rfl
  have hl_i : (leftChainVertex t i).val = vecAdd sr.ltNeg (vecAdd sr.eqPos sr.gtPos) := by
    unfold leftChainVertex; simp only [show ¬ i ≥ t.size by omega, ↓reduceIte, Timed.val_bind, hk_i]
    rfl
  have hsp_i := AugAVL.splitAt_spec d.1 hv.1 hv.2.1
  have hP := toList_pairwise_lt hv.1
  by_cases hlast : i + 1 ≥ t.size
  · have hgt_nil : t.toList.filter (fun e => decide (d.1 < e.1)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      rcases List.getElem_of_mem he with ⟨j, hj, rfl⟩
      simp only [decide_eq_true_eq, not_lt]
      rcases eq_or_lt_of_le (show j ≤ i by omega) with rfl | hlt
      · exact le_refl _
      · exact le_of_lt (toList_sorted_getElem_lt hv.1 hlt hilt)
    have hlt_eq : t.toList.filter (fun e => decide (e.1 < d.1)) ++
        t.toList.filter (fun e => decide (e.1 = d.1)) = t.toList :=
      filter_split_le_end t.toList d.1 (fun e he => by
        rcases List.getElem_of_mem he with ⟨j, hj, rfl⟩
        rcases eq_or_lt_of_le (show j ≤ i by omega) with rfl | hlt
        · exact le_refl _
        · exact le_of_lt (toList_sorted_getElem_lt hv.1 hlt hilt)) hP
    rcases AugAVL.metaOk_sums hv.2.1 with ⟨hps, hns⟩
    refine ⟨hr_i, ?_, hl_i, ?_⟩
    · unfold rightChainVertex
      simp only [hlast, ↓reduceIte, Timed.val_tick]
      rw [hps, hsp_i.1, hsp_i.2.2.1, hsp_i.2.2.2.2.2.1,
        AugAVL.listPosSumFilter_eq, AugAVL.listPosSumFilter_eq, AugAVL.listNegSumFilter_eq, hgt_nil,
        AugAVL.listNegSum_nil, vecAdd_zero_right, ← AugAVL.listPosSum_append, hlt_eq]
    · unfold leftChainVertex
      simp only [hlast, ↓reduceIte, Timed.val_tick]
      rw [hns, hsp_i.2.1, hsp_i.2.2.2.1, hsp_i.2.2.2.2.1,
        AugAVL.listNegSumFilter_eq, AugAVL.listNegSumFilter_eq, AugAVL.listPosSumFilter_eq, hgt_nil,
        AugAVL.listPosSum_nil, vecAdd_zero_right, ← AugAVL.listNegSum_append, hlt_eq]
  · have hi1 : i + 1 < t.toList.length := by omega
    set d₁ := t.toList[i + 1]
    have hlt_dd1 : d.1 < d₁.1 := toList_sorted_getElem_lt hv.1 (by omega) hi1
    have hnb := no_key_between_adjacent hv.1 hi1
    have hk_i1 : (AugAVL.kthKey (i + 1) t).val = some d₁.1 := by
      rw [(AugAVL.kthKey_spec hv.2.1 (i + 1)).1, List.getElem?_eq_getElem hi1]; rfl
    have hsp_i1 := AugAVL.splitAt_spec d₁.1 hv.1 hv.2.1
    have hfl := filter_split_adjacent_lt t.toList d.1 d₁.1 hlt_dd1 hnb hP
    have hfg := filter_split_adjacent_gt t.toList d.1 d₁.1 hlt_dd1 hnb hP
    refine ⟨hr_i, ?_, hl_i, ?_⟩
    · unfold rightChainVertex
      simp only [hlast, ↓reduceIte, Timed.val_bind, hk_i1, Timed.val_map]
      rw [hsp_i1.1, hsp_i1.2.2.2.1, hsp_i1.2.2.2.2.2.1,
        hsp_i.1, hsp_i.2.2.1, hsp_i.2.2.2.2.2.1]
      simp only [AugAVL.listPosSumFilter_eq, AugAVL.listNegSumFilter_eq, hfl, ← hfg,
        AugAVL.listPosSum_append, AugAVL.listNegSum_append]
      ext <;> simp <;> ring
    · unfold leftChainVertex
      simp only [hlast, ↓reduceIte, Timed.val_bind, hk_i1, Timed.val_map]
      rw [hsp_i1.2.1, hsp_i1.2.2.1, hsp_i1.2.2.2.2.1,
        hsp_i.2.1, hsp_i.2.2.2.1, hsp_i.2.2.2.2.1]
      simp only [AugAVL.listPosSumFilter_eq, AugAVL.listNegSumFilter_eq, hfl, ← hfg,
        AugAVL.listPosSum_append, AugAVL.listNegSum_append]
      ext <;> simp <;> ring

private theorem chain_one_y {t : AugAVL} (hv : t.Valid)
    (hhas : AugAVL.lookup LineDir.horiz t ≠ (0, 0)) (hsz2 : 2 ≤ t.size) :
    (rightChainVertex t 1).val.2 = t.negSum.2 ∧
    (leftChainVertex t 1).val.2 = t.posSum.2 := by
  have hsz := AugAVL.length_toList_eq_size hv.2.1
  rcases chain_step_eq hv (show 0 < t.size by omega) with ⟨_, hr1, _, hl1⟩
  have hd0 : t.toList[0].1 = LineDir.horiz := first_key_eq_horiz hv hhas (by omega)
  have hsp0 := AugAVL.splitAt_spec t.toList[0].1 hv.1 hv.2.1
  have hlt0 : t.toList.filter (fun e => decide (e.1 < LineDir.horiz)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e _; simp only [decide_eq_true_eq, not_lt]; exact LineDir.horiz_le e.1
  have hgt0 : t.toList.filter (fun e => decide (e.1 = LineDir.horiz)) ++
      t.toList.filter (fun e => decide (LineDir.horiz < e.1)) = t.toList := by
    cases hL : t.toList with
    | nil => rw [hL] at hsz; simp at hsz; omega
    | cons x xs =>
      have hx : x.1 = LineDir.horiz := by
        have := hd0; simp only [hL, List.getElem_cons_zero] at this; exact this
      have hP := toList_pairwise_lt hv.1; rw [hL, List.pairwise_cons] at hP
      have hxs_eq : xs.filter (fun e => decide (e.1 = LineDir.horiz)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy; simp only [decide_eq_true_eq]; exact ne_of_gt (hx ▸ hP.1 y hy)
      have hxs_gt : xs.filter (fun e => decide (LineDir.horiz < e.1)) = xs := by
        rw [List.filter_eq_self]
        intro y hy; exact decide_eq_true (hx ▸ hP.1 y hy)
      simp [hx, hxs_eq, hxs_gt]
  have heq_y0 :
      (AugAVL.listPosSum (t.toList.filter fun e => decide (e.1 = LineDir.horiz))).2 = 0 ∧
      (AugAVL.listNegSum (t.toList.filter fun e => decide (e.1 = LineDir.horiz))).2 = 0 := by
    have hgen : ∀ L : List (LineDir × ℕ × ℕ), (∀ e ∈ L, e.1 = LineDir.horiz) →
        (AugAVL.listPosSum L).2 = 0 ∧ (AugAVL.listNegSum L).2 = 0 := by
      intro L hL; induction L with
      | nil => simp
      | cons e rest ih =>
        rcases e with ⟨k, pm, nm⟩
        have hk : k = LineDir.horiz := hL (k, pm, nm) (by simp)
        rcases ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) with ⟨h1, h2⟩
        simp [AugAVL.nodePosVec_eq, AugAVL.nodeNegVec_eq, hk, h1, h2]
    exact hgen _ fun e he => of_decide_eq_true (List.mem_filter.mp he).2
  rcases AugAVL.metaOk_sums hv.2.1 with ⟨hps, hns⟩
  constructor
  · rw [hr1, hsp0.1, hsp0.2.2.1, hsp0.2.2.2.2.2.1, hd0]
    simp only [vecAdd_snd, AugAVL.listPosSumFilter_eq, hlt0, AugAVL.listPosSum_nil, zero_add,
      heq_y0.1]
    conv_rhs => rw [hns, ← hgt0, AugAVL.listNegSum_append]
    simp only [vecAdd_snd, heq_y0.2, zero_add, AugAVL.listNegSumFilter_eq]
  · rw [hl1, hsp0.2.1, hsp0.2.2.2.1, hsp0.2.2.2.2.1, hd0]
    simp only [vecAdd_snd, AugAVL.listNegSumFilter_eq, hlt0, AugAVL.listNegSum_nil, zero_add,
      heq_y0.2]
    conv_rhs => rw [hps, ← hgt0, AugAVL.listPosSum_append]
    simp only [vecAdd_snd, heq_y0.1, zero_add, AugAVL.listPosSumFilter_eq]

/-! ### Normal maximality and radial interior scaling -/

private theorem edge_normal_dot_max {t : AugAVL} (hv : t.Valid) (d : LineDir) :
    let sr := (AugAVL.splitAt d t).val
    (∀ p ∈ treeZonotope (0, 0) t,
      let u := vecAdd sr.ltPos (vecAdd sr.eqNeg sr.gtNeg)
      let n : GridPos := (d.dy, -d.dx)
      p.1 * (n.1 : ℝ) + p.2 * (n.2 : ℝ) ≤ (u.1 : ℝ) * (n.1 : ℝ) + (u.2 : ℝ) * (n.2 : ℝ)) ∧
    (∀ p ∈ treeZonotope (0, 0) t,
      let v := vecAdd sr.ltNeg (vecAdd sr.eqPos sr.gtPos)
      let n : GridPos := (-d.dy, d.dx)
      p.1 * (n.1 : ℝ) + p.2 * (n.2 : ℝ) ≤ (v.1 : ℝ) * (n.1 : ℝ) + (v.2 : ℝ) * (n.2 : ℝ)) := by
  intro sr
  have hsp := AugAVL.splitAt_spec d hv.1 hv.2.1
  have heq_dot0 : ∀ (n : GridPos), d.dx * n.1 + d.dy * n.2 = 0 →
      (sr.eqPos.1 : ℝ) * (n.1 : ℝ) + (sr.eqPos.2 : ℝ) * (n.2 : ℝ) = 0 ∧
      (sr.eqNeg.1 : ℝ) * (n.1 : ℝ) + (sr.eqNeg.2 : ℝ) * (n.2 : ℝ) = 0 := by
    intro n hn0
    have hgen : ∀ L : List (LineDir × ℕ × ℕ), (∀ e ∈ L, e.1 = d) →
        ((AugAVL.listPosSum L).1 : ℝ) * (n.1 : ℝ) + ((AugAVL.listPosSum L).2 : ℝ) * (n.2 : ℝ) = 0 ∧
        ((AugAVL.listNegSum L).1 : ℝ) * (n.1 : ℝ) + ((AugAVL.listNegSum L).2 : ℝ) * (n.2 : ℝ) =
          0 := by
      intro L hL; induction L with
      | nil => simp
      | cons e rest ih =>
        rcases e with ⟨k, pm, nm⟩
        have hk : k = d := hL (k, pm, nm) (by simp)
        rcases ih fun x hx => hL x (List.mem_cons_of_mem _ hx) with ⟨ih1, ih2⟩
        have hn0r : (d.dx : ℝ) * (n.1 : ℝ) + (d.dy : ℝ) * (n.2 : ℝ) = 0 := by exact_mod_cast hn0
        simp only [AugAVL.listPosSum_cons, AugAVL.listNegSum_cons, AugAVL.nodePosVec_eq,
          AugAVL.nodeNegVec_eq, vecAdd_fst, vecAdd_snd, vecSMul_fst, vecSMul_snd,
          LineDir.toVec_fst, LineDir.toVec_snd, hk, Int.cast_add, Int.cast_mul, Int.cast_neg,
          Int.cast_natCast]
        constructor
        · linear_combination (pm : ℝ) * hn0r + ih1
        · linear_combination -(nm : ℝ) * hn0r + ih2
    rw [hsp.2.2.1, hsp.2.2.2.1, AugAVL.listPosSumFilter_eq, AugAVL.listNegSumFilter_eq]
    exact hgen _ fun e he => of_decide_eq_true (List.mem_filter.mp he).2
  constructor
  · intro p hp
    let n : GridPos := (d.dy, -d.dx)
    have hn : n ≠ (0, 0) := fun h => by
      have h1 : d.dy = 0 := congrArg Prod.fst h; have h2 : -d.dx = 0 := congrArg Prod.snd h
      have := d.inHalf; omega
    have hmax := split_vertex_dot_max (0, 0) hv n hn p hp
    have hnp_ne : (n.2, -n.1) ≠ (0, 0) := fun h => by
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      exact hn (Prod.ext (by omega) h1)
    have hdir : (dirOfVec (n.2, -n.1) hnp_ne).1 = false ∧
        (dirOfVec (n.2, -n.1) hnp_ne).2.1 = d := by
      have h0 : vecDot d.toVec n = 0 := by simp [vecDot_eq, n]; ring
      have hdeq : (dirOfVec (n.2, -n.1) hnp_ne).2.1 = d :=
        ((dot_pos_iff_lineDir n hn d).2.2.mp h0).symm
      have hrec := dirOfVec_reconstruct (n.2, -n.1) hnp_ne
      dsimp only at hrec; rw [hdeq] at hrec
      cases hs : (dirOfVec (n.2, -n.1) hnp_ne).1
      · exact ⟨rfl, hdeq⟩
      · exfalso; simp only [hs, ↓reduceIte] at hrec
        have hpos := dirOfVec_mult_pos (n.2, -n.1) hnp_ne
        have hx := congrArg Prod.fst hrec; have hy := congrArg Prod.snd hrec
        simp only [vecSMul_fst, vecSMul_snd, LineDir.toVec_fst, LineDir.toVec_snd, n] at hx hy
        rcases d.inHalf with hdy | ⟨_, hdx⟩ <;> nlinarith
    have h0 := (heq_dot0 n (by simp [n]; ring)).2
    have hmax' : p.1 * (n.1 : ℝ) + p.2 * (n.2 : ℝ) ≤
        ((vecAdd (0, 0) (vecAdd sr.ltPos sr.gtNeg)).1 : ℝ) * (n.1 : ℝ) +
        ((vecAdd (0, 0) (vecAdd sr.ltPos sr.gtNeg)).2 : ℝ) * (n.2 : ℝ) := by
      simpa only [hdir.1, hdir.2, Bool.false_eq_true, ↓reduceIte] using hmax
    simp only [vecAdd_fst, vecAdd_snd, Int.cast_add, zero_add] at hmax' ⊢
    linarith
  · intro p hp
    let n : GridPos := (-d.dy, d.dx)
    have hn : n ≠ (0, 0) := fun h => by
      have h1 : -d.dy = 0 := congrArg Prod.fst h; have h2 : d.dx = 0 := congrArg Prod.snd h
      have := d.inHalf; omega
    have hmax := split_vertex_dot_max (0, 0) hv n hn p hp
    have hnp_ne : (n.2, -n.1) ≠ (0, 0) := fun h => by
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      exact hn (Prod.ext (by omega) h1)
    have hdir : (dirOfVec (n.2, -n.1) hnp_ne).1 = true ∧
        (dirOfVec (n.2, -n.1) hnp_ne).2.1 = d := by
      have h0 : vecDot d.toVec n = 0 := by simp [vecDot_eq, n]; ring
      have hdeq : (dirOfVec (n.2, -n.1) hnp_ne).2.1 = d :=
        ((dot_pos_iff_lineDir n hn d).2.2.mp h0).symm
      have hrec := dirOfVec_reconstruct (n.2, -n.1) hnp_ne
      dsimp only at hrec; rw [hdeq] at hrec
      cases hs : (dirOfVec (n.2, -n.1) hnp_ne).1
      · exfalso; simp only [hs, Bool.false_eq_true, ↓reduceIte] at hrec
        have hpos := dirOfVec_mult_pos (n.2, -n.1) hnp_ne
        have hx := congrArg Prod.fst hrec; have hy := congrArg Prod.snd hrec
        simp only [vecSMul_fst, vecSMul_snd, LineDir.toVec_fst, LineDir.toVec_snd, n] at hx hy
        rcases d.inHalf with hdy | ⟨_, hdx⟩ <;> nlinarith
      · exact ⟨rfl, hdeq⟩
    have h0 := (heq_dot0 n (by simp [n]; ring)).1
    have hmax' : p.1 * (n.1 : ℝ) + p.2 * (n.2 : ℝ) ≤
        ((vecAdd (0, 0) (vecAdd sr.gtPos sr.ltNeg)).1 : ℝ) * (n.1 : ℝ) +
        ((vecAdd (0, 0) (vecAdd sr.gtPos sr.ltNeg)).2 : ℝ) * (n.2 : ℝ) := by
      simpa only [hdir.1, hdir.2, ↓reduceIte] using hmax
    simp only [vecAdd_fst, vecAdd_snd, Int.cast_add, zero_add] at hmax' ⊢
    linarith

private theorem pos_neg_sum_y_bounds {t : AugAVL} (hv : t.Valid) :
    ∀ p ∈ treeZonotope (0, 0) t, (t.negSum.2 : ℝ) ≤ p.2 ∧ p.2 ≤ (t.posSum.2 : ℝ) := by
  intro p hp
  rcases hp with ⟨β, hβ, _, hp2⟩
  rcases AugAVL.metaOk_sums hv.2.1 with ⟨hps, hns⟩
  rw [hp2, hps, hns, (listPosSum_real_eq _).2, (listNegSum_real_eq _).2]
  simp only [Int.cast_zero, zero_add]
  have hgen : ∀ L : List (LineDir × ℕ × ℕ),
      (∀ e ∈ L, -(e.2.2 : ℝ) ≤ β e.1 ∧ β e.1 ≤ (e.2.1 : ℝ)) →
      (L.map fun e => -((e.2.2 : ℝ) * (e.1.dy : ℝ))).sum ≤
        (L.map fun e => β e.1 * (e.1.dy : ℝ)).sum ∧
      (L.map fun e => β e.1 * (e.1.dy : ℝ)).sum ≤
        (L.map fun e => (e.2.1 : ℝ) * (e.1.dy : ℝ)).sum := by
    intro L hL; induction L with
    | nil => simp
    | cons e rest ih =>
      rcases hL e (by simp) with ⟨hlo, hhi⟩
      have hdy : (0 : ℝ) ≤ (e.1.dy : ℝ) := by
        exact_mod_cast (show (0 : ℤ) ≤ e.1.dy by have := e.1.inHalf; omega)
      rcases ih fun x hx => hL x (List.mem_cons_of_mem _ hx) with ⟨ih1, ih2⟩
      simp only [List.map_cons, List.sum_cons]
      exact ⟨by nlinarith, by nlinarith⟩
  refine hgen t.toList fun e he => ?_
  simpa [lookup_eq_of_mem_toList hv.1 he] using hβ e.1

private theorem interior_box_strict_dot (base : GridPos) {t : AugAVL} (hv : t.Valid)
    (hp : t.PosMult) {target : GridPos}
    (hcoll : ∃ p ∈ treeZonotope base t,
      |(target.1 : ℝ) - p.1| < 1 ∧ |(target.2 : ℝ) - p.2| < 1)
    (n : GridPos) (hn : n ≠ (0, 0)) :
    ∃ q ∈ treeZonotope (0, 0) (dilateTree t).val,
      ((vecSub target base).1 : ℝ) * (n.1 : ℝ) + ((vecSub target base).2 : ℝ) * (n.2 : ℝ) <
        q.1 * (n.1 : ℝ) + q.2 * (n.2 : ℝ) := by
  rcases hcoll with ⟨p, ⟨β, hβ, hp1, hp2⟩, hx, hy⟩
  let p0 : ℝ × ℝ := (p.1 - (base.1 : ℝ), p.2 - (base.2 : ℝ))
  have hp0 : p0 ∈ treeZonotope (0, 0) t := ⟨β, hβ, by simp [p0, hp1], by simp [p0, hp2]⟩
  let sx : ℝ := if 0 ≤ n.1 then 1 else -1
  let sy : ℝ := if 0 ≤ n.2 then 1 else -1
  let q : ℝ × ℝ := (p0.1 + sx, p0.2 + sy)
  have hq : q ∈ treeZonotope (0, 0) (dilateTree t).val := by
    rw [mem_treeZonotope_dilate_iff (0, 0) hv hp]
    refine ⟨p0, hp0, ?_, ?_⟩
    · simp only [q, add_sub_cancel_left, sx]; split_ifs <;> norm_num
    · simp only [q, add_sub_cancel_left, sy]; split_ifs <;> norm_num
  refine ⟨q, hq, ?_⟩
  rcases abs_lt.mp hx with ⟨hx1, hx2⟩
  rcases abs_lt.mp hy with ⟨hy1, hy2⟩
  have h1 : (((target.1 : ℝ) - (base.1 : ℝ)) - p0.1) * (n.1 : ℝ) ≤ sx * (n.1 : ℝ) := by
    dsimp only [p0, sx]; split_ifs with h
    · have : (0 : ℝ) ≤ (n.1 : ℝ) := by exact_mod_cast h
      nlinarith
    · have : (n.1 : ℝ) < 0 := Int.cast_lt_zero.mpr (not_le.mp h); nlinarith
  have h2 : (((target.2 : ℝ) - (base.2 : ℝ)) - p0.2) * (n.2 : ℝ) ≤ sy * (n.2 : ℝ) := by
    dsimp only [p0, sy]; split_ifs with h
    · have : (0 : ℝ) ≤ (n.2 : ℝ) := by exact_mod_cast h
      nlinarith
    · have : (n.2 : ℝ) < 0 := Int.cast_lt_zero.mpr (not_le.mp h); nlinarith
  have hstrict : (((target.1 : ℝ) - (base.1 : ℝ)) - p0.1) * (n.1 : ℝ) < sx * (n.1 : ℝ) ∨
      (((target.2 : ℝ) - (base.2 : ℝ)) - p0.2) * (n.2 : ℝ) < sy * (n.2 : ℝ) := by
    by_cases hn1 : n.1 ≠ 0
    · left; dsimp only [p0, sx]; split_ifs with h
      · have : (0 : ℝ) < (n.1 : ℝ) := by exact_mod_cast (lt_of_le_of_ne h (Ne.symm hn1))
        nlinarith
      · have : (n.1 : ℝ) < 0 := Int.cast_lt_zero.mpr (not_le.mp h); nlinarith
    · push Not at hn1
      have hn2 : n.2 ≠ 0 := fun h => hn (Prod.ext hn1 h)
      right; dsimp only [p0, sy]; split_ifs with h
      · have : (0 : ℝ) < (n.2 : ℝ) := by exact_mod_cast (lt_of_le_of_ne h (Ne.symm hn2))
        nlinarith
      · have : (n.2 : ℝ) < 0 := Int.cast_lt_zero.mpr (not_le.mp h); nlinarith
  simp only [vecSub_fst, vecSub_snd, Int.cast_sub, q]
  rcases hstrict with hs | hs <;> linarith

/-- Unified radial scaling lemma: given `qL = (xL, y)` and `qR = (xR, y)` in a convex set `Z`
with `xL < x < xR`, and a vertex `v = (vx, vy) ∈ Z` lying strictly in the direction of `y`
(`0 ≤ y * (vy - y)` and `y ≠ 0 → 0 < y * (vy - y)`), there exists `lam > 1` with
`(lam * x, lam * y) ∈ Z`. -/
private theorem radial_scale_mem {Z : Set (ℝ × ℝ)}
    (hconv : ∀ {p q : ℝ × ℝ}, p ∈ Z → q ∈ Z → ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a * p.1 + b * q.1, a * p.2 + b * q.2) ∈ Z)
    {x y : ℝ} {qL qR v : ℝ × ℝ}
    (hqL : qL ∈ Z) (hqR : qR ∈ Z) (hv : v ∈ Z)
    (hqLy : qL.2 = y) (hqRy : qR.2 = y) (hxL : qL.1 < x) (hxR : x < qR.1)
    (hvy_sign : 0 ≤ y * (v.2 - y)) (hvy_ne : v.2 ≠ y) :
    ∃ lam : ℝ, 1 < lam ∧ (lam * x, lam * y) ∈ Z := by
  let gapY : ℝ := |v.2 - y|
  have hgapY : 0 < gapY := abs_pos.mpr (sub_ne_zero.mpr hvy_ne)
  let ay : ℝ := |y|
  have hay_eq : ay * gapY = y * (v.2 - y) := by
    rw [← abs_mul, abs_of_nonneg hvy_sign]
  let M : ℝ := |x| + |v.1| + |qL.1| + |qR.1| + 1
  have hM : 0 < M := by positivity
  let gapX : ℝ := min (x - qL.1) (qR.1 - x)
  have hgapX : 0 < gapX := lt_min (by linarith) (by linarith)
  let eps : ℝ := min (1 / 2) (min (gapY / (2 * (ay + 1)))
    (gapX * gapY / (4 * M * (gapY + ay + 1))))
  have heps_pos : 0 < eps := by
    refine lt_min (by norm_num) (lt_min ?_ ?_)
    · exact div_pos hgapY (by positivity)
    · exact div_pos (mul_pos hgapX hgapY) (by positivity)
  let w : ℝ := eps * ay / gapY
  have hw0 : 0 ≤ w := div_nonneg (mul_nonneg (le_of_lt heps_pos) (abs_nonneg y)) (le_of_lt hgapY)
  have hw_lt1 : w < 1 := by
    have he1 : eps ≤ gapY / (2 * (ay + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hmul : eps * ay ≤ gapY / 2 := by
      have h1 : eps * ay ≤ (gapY / (2 * (ay + 1))) * (ay + 1) := by
        have hnn : 0 ≤ gapY / (2 * (ay + 1)) := by positivity
        nlinarith [abs_nonneg y]
      have h2 : (gapY / (2 * (ay + 1))) * (ay + 1) = gapY / 2 := by
        have hne : ay + 1 ≠ 0 := by linarith [abs_nonneg y]
        field_simp [hne]
      linarith
    rw [div_lt_one hgapY]; linarith
  have he_bound : eps * M + w * (|qL.1| + |qR.1| + |v.1|) < gapX := by
    have he2 : eps ≤ gapX * gapY / (4 * M * (gapY + ay + 1)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hcomb : eps * M + w * (|qL.1| + |qR.1| + |v.1|) ≤ eps * M * (gapY + ay) / gapY := by
      have hleM : |qL.1| + |qR.1| + |v.1| ≤ M := by dsimp only [M]; linarith [abs_nonneg x]
      have hwM := mul_le_mul_of_nonneg_left hleM hw0
      have heq : eps * M + w * M = eps * M * (gapY + ay) / gapY := by
        dsimp only [w]; field_simp [ne_of_gt hgapY]
      linarith
    have h2 : eps * M * (gapY + ay) / gapY < gapX := by
      rw [div_lt_iff₀ hgapY]
      have h3a : eps * M ≤ (gapX * gapY / (4 * M * (gapY + ay + 1))) * M :=
        mul_le_mul_of_nonneg_right he2 (le_of_lt hM)
      have h3 : eps * M * (gapY + ay) ≤
          (gapX * gapY / (4 * M * (gapY + ay + 1))) * M * (gapY + ay + 1) := by
        have hnn : 0 ≤ (gapX * gapY / (4 * M * (gapY + ay + 1))) * M := by positivity
        nlinarith [abs_nonneg y, hgapY]
      have h4 : (gapX * gapY / (4 * M * (gapY + ay + 1))) * M * (gapY + ay + 1) =
          gapX * gapY / 4 := by
        have hne1 : M ≠ 0 := ne_of_gt hM
        have hne2 : gapY + ay + 1 ≠ 0 := by linarith [abs_nonneg y]
        field_simp [hne1, hne2]
      linarith [mul_pos hgapX hgapY]
    linarith
  let xTarget : ℝ := ((1 + eps) * x - w * v.1) / (1 - w)
  have hqL_lt_xt : qL.1 < xTarget := by
    rw [lt_div_iff₀ (by linarith)]
    have h1 : x - qL.1 ≥ gapX := min_le_left _ _
    have h2 : -(|x|) ≤ x := neg_abs_le _
    have h3 : v.1 ≤ |v.1| := le_abs_self _
    have h4 : -(|qL.1|) ≤ qL.1 := neg_abs_le _
    have h5 : |x| ≤ M := by
      dsimp only [M]; linarith [abs_nonneg v.1, abs_nonneg qL.1, abs_nonneg qR.1]
    nlinarith [abs_nonneg qR.1]
  have hxt_lt_qR : xTarget < qR.1 := by
    rw [div_lt_iff₀ (by linarith)]
    have h1 : qR.1 - x ≥ gapX := min_le_right _ _
    have h2 : x ≤ |x| := le_abs_self _
    have h3 : -(|v.1|) ≤ v.1 := neg_abs_le _
    have h4 : qR.1 ≤ |qR.1| := le_abs_self _
    have h5 : |x| ≤ M := by
      dsimp only [M]; linarith [abs_nonneg v.1, abs_nonneg qL.1, abs_nonneg qR.1]
    nlinarith [abs_nonneg qL.1]
  let sX : ℝ := (xTarget - qL.1) / (qR.1 - qL.1)
  have hsX0 : 0 ≤ sX := div_nonneg (by linarith) (by linarith)
  have hsX1 : sX ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hmid_mem : (xTarget, y) ∈ Z := by
    have hcv := hconv hqL hqR (a := 1 - sX) (b := sX) (by linarith) hsX0 (by ring)
    have hx_eq : (1 - sX) * qL.1 + sX * qR.1 = xTarget := by
      dsimp only [sX]; field_simp [ne_of_gt (show 0 < qR.1 - qL.1 by linarith)]; ring
    have hy_eq : (1 - sX) * qL.2 + sX * qR.2 = y := by rw [hqLy, hqRy]; ring
    simpa only [hx_eq, hy_eq] using hcv
  have hfin := hconv hmid_mem hv (a := 1 - w) (b := w) (by linarith) hw0 (by ring)
  have hfx : (1 - w) * xTarget + w * v.1 = (1 + eps) * x := by
    dsimp only [xTarget]; field_simp [ne_of_gt (show 0 < 1 - w by linarith)]; ring
  have hfy : (1 - w) * y + w * v.2 = (1 + eps) * y := by
    have hwy : w * (v.2 - y) = eps * y := by
      by_cases hy0 : y = 0
      · simp [hy0, w, ay]
      · have hsign : ay * (v.2 - y) = y * gapY := by
          by_cases hpos : 0 ≤ y
          · have hvy : 0 ≤ v.2 - y := by nlinarith [lt_of_le_of_ne hpos (Ne.symm hy0)]
            simp only [ay, gapY, abs_of_nonneg hpos, abs_of_nonneg hvy]
          · push Not at hpos
            have hvy : v.2 - y ≤ 0 := by nlinarith
            simp only [ay, gapY, abs_of_neg hpos, abs_of_nonpos hvy]; ring
        dsimp only [w]
        rw [div_mul_eq_mul_div, mul_assoc, hsign]
        field_simp [ne_of_gt hgapY]
    linarith
  exact ⟨1 + eps, by linarith, by simpa only [hfx, hfy] using hfin⟩

/-! ### Main Theorem of Lemma 1 (`lem:tree`, Part 2) -/

private theorem testZonotopeCollision_sound (base target : GridPos) {t : AugAVL}
    (hv : t.Valid) (hp : t.PosMult)
    (htrue : (testZonotopeCollision base target t).val = true) :
    ∃ p ∈ treeZonotope base t,
      |(target.1 : ℝ) - p.1| < 1 ∧ |(target.2 : ℝ) - p.2| < 1 := by
  set t' := (dilateTree t).val with ht'
  rcases dilateTree_spec hv hp with ⟨hv', hp', hsz2, hsz_le, hlk', _⟩
  rw [← ht'] at hv' hp' hsz2 hsz_le hlk'
  set Δ := vecSub target base
  set fuel := Nat.log 2 t'.size + 2
  have hhas_horiz : AugAVL.lookup LineDir.horiz t' ≠ (0, 0) := by
    rw [hlk']; intro h0; have := congrArg Prod.fst h0; simp at this
  have hspan : t'.size - 1 ≤ 2 ^ fuel := by
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) t'.size
    have hpow : 2 ^ (Nat.log 2 t'.size + 1) ≤ 2 ^ fuel :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hsz_eq := AugAVL.length_toList_eq_size hv'.2.1
  rcases chain_one_y hv' hhas_horiz hsz2 with ⟨hrc1, hlc1⟩
  have hrcm : (rightChainVertex t' t'.size).val.2 = t'.posSum.2 := by
    unfold rightChainVertex; simp
  have hlcm : (leftChainVertex t' t'.size).val.2 = t'.negSum.2 := by
    unfold leftChainVertex; simp
  unfold testZonotopeCollision at htrue
  simp only [Timed.val_bind, ← ht'] at htrue
  by_cases hy : t'.negSum.2 < Δ.2 ∧ Δ.2 < t'.posSum.2
  · have hyb : (!decide (t'.negSum.2 < Δ.2 ∧ Δ.2 < t'.posSum.2)) = false := by simp [hy]
    dsimp only [Δ] at hyb
    rw [hyb] at htrue
    simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_bind] at htrue
    set iR := (bsearchRight t' Δ.2 fuel 1 t'.size).val
    rcases bsearchRight_correct (t := t') Δ.2 fuel 1 t'.size (by omega) (by omega)
        hspan (by omega) with ⟨hiR1, hiRlt, huR_le, hle_uR1⟩
    have hkR : (AugAVL.kthKey iR t').val = some (t'.toList[iR]'(by omega)).1 := by
      rw [(AugAVL.kthKey_spec hv'.2.1 iR).1, List.getElem?_eq_getElem (by omega)]; rfl
    set dR := (t'.toList[iR]'(by omega)).1
    set srR := (AugAVL.splitAt dR t').val
    set uR := vecAdd srR.ltPos (vecAdd srR.eqNeg srR.gtNeg)
    set uR1 := vecAdd srR.ltPos (vecAdd srR.eqPos srR.gtNeg)
    set nR : GridPos := (dR.dy, -dR.dx)
    have hkR' : (AugAVL.kthKey (bsearchRight t' (vecSub target base).2
        (Nat.log 2 t'.size + 2) 1 t'.size).val t').val = some dR := hkR
    rw [hkR'] at htrue
    simp only [Timed.val_bind] at htrue
    by_cases hdotR : vecDot Δ nR < vecDot uR nR
    · have hdRb : (!decide (vecDot Δ nR < vecDot uR nR)) = false := by simp [hdotR]
      dsimp only [uR, srR, nR, Δ] at hdRb
      rw [hdRb] at htrue
      simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_bind] at htrue
      set iL := (bsearchLeft t' Δ.2 fuel 1 t'.size).val
      rcases bsearchLeft_correct (t := t') Δ.2 fuel 1 t'.size (by omega) (by omega)
          hspan (by omega) with ⟨hiL1, hiLlt, hvL1_le, hle_vL⟩
      have hkL : (AugAVL.kthKey iL t').val = some (t'.toList[iL]'(by omega)).1 := by
        rw [(AugAVL.kthKey_spec hv'.2.1 iL).1, List.getElem?_eq_getElem (by omega)]; rfl
      set dL := (t'.toList[iL]'(by omega)).1
      set srL := (AugAVL.splitAt dL t').val
      set vL := vecAdd srL.ltNeg (vecAdd srL.eqPos srL.gtPos)
      set vL1 := vecAdd srL.ltNeg (vecAdd srL.eqNeg srL.gtPos)
      set nL : GridPos := (-dL.dy, dL.dx)
      have hkL' : (AugAVL.kthKey (bsearchLeft t' (vecSub target base).2
          (Nat.log 2 t'.size + 2) 1 t'.size).val t').val = some dL := hkL
      rw [hkL'] at htrue
      simp only [Timed.val_map, decide_eq_true_eq] at htrue
      have hdotL : vecDot Δ nL < vecDot vL nL := htrue
      have huR_mem : ((uR.1 : ℝ), (uR.2 : ℝ)) ∈ treeZonotope (0, 0) t' := by
        simpa [uR, srR] using split_choice_mem_treeZonotope (0, 0) hv' dR 1 (-1) (-1)
          (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
      have huR1_mem : ((uR1.1 : ℝ), (uR1.2 : ℝ)) ∈ treeZonotope (0, 0) t' := by
        simpa [uR1, srR] using split_choice_mem_treeZonotope (0, 0) hv' dR 1 1 (-1)
          (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl))
      have hvL_mem : ((vL.1 : ℝ), (vL.2 : ℝ)) ∈ treeZonotope (0, 0) t' := by
        simpa [vL, srL] using split_choice_mem_treeZonotope (0, 0) hv' dL (-1) 1 1
          (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inl rfl)
      have hvL1_mem : ((vL1.1 : ℝ), (vL1.2 : ℝ)) ∈ treeZonotope (0, 0) t' := by
        simpa [vL1, srL] using split_choice_mem_treeZonotope (0, 0) hv' dL (-1) (-1) 1
          (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl)
      have hpos_mem : ((t'.posSum.1 : ℝ), (t'.posSum.2 : ℝ)) ∈ treeZonotope (0, 0) t' := by
        refine ⟨fun d => ((AugAVL.lookup d t').1 : ℝ), fun d =>
          ⟨by linarith [Nat.cast_nonneg (α := ℝ) (AugAVL.lookup d t').1,
            Nat.cast_nonneg (α := ℝ) (AugAVL.lookup d t').2], le_refl _⟩, ?_, ?_⟩
        · rw [(AugAVL.metaOk_sums hv'.2.1).1, (listPosSum_real_eq _).1]
          simp only [Int.cast_zero, zero_add]; congr 1
          refine List.map_congr_left fun e he => by rw [lookup_eq_of_mem_toList hv'.1 he]
        · rw [(AugAVL.metaOk_sums hv'.2.1).1, (listPosSum_real_eq _).2]
          simp only [Int.cast_zero, zero_add]; congr 1
          refine List.map_congr_left fun e he => by rw [lookup_eq_of_mem_toList hv'.1 he]
      have hneg_mem : ((t'.negSum.1 : ℝ), (t'.negSum.2 : ℝ)) ∈ treeZonotope (0, 0) t' := by
        refine ⟨fun d => -((AugAVL.lookup d t').2 : ℝ), fun d =>
          ⟨le_refl _, by linarith [Nat.cast_nonneg (α := ℝ) (AugAVL.lookup d t').1,
            Nat.cast_nonneg (α := ℝ) (AugAVL.lookup d t').2]⟩, ?_, ?_⟩
        · rw [(AugAVL.metaOk_sums hv'.2.1).2, (listNegSum_real_eq _).1]
          simp only [Int.cast_zero, zero_add]; congr 1
          refine List.map_congr_left fun e he => by rw [lookup_eq_of_mem_toList hv'.1 he]; ring
        · rw [(AugAVL.metaOk_sums hv'.2.1).2, (listNegSum_real_eq _).2]
          simp only [Int.cast_zero, zero_add]; congr 1
          refine List.map_congr_left fun e he => by rw [lookup_eq_of_mem_toList hv'.1 he]; ring
      rcases chain_step_eq hv' hiRlt with ⟨hr0, hr1, _, _⟩
      rcases chain_step_eq hv' hiLlt with ⟨_, _, hl0, hl1⟩
      rw [hr0] at huR_le; rw [hr1] at hle_uR1
      rw [hl0] at hle_vL; rw [hl1] at hvL1_le
      have hd0 := first_key_eq_horiz hv' hhas_horiz (by omega)
      have hdR_dy : 0 < dR.dy := LineDir.dy_pos_of_horiz_lt (by
        rw [← hd0]; exact toList_sorted_getElem_lt hv'.1 (by omega) (by omega))
      have hdL_dy : 0 < dL.dy := LineDir.dy_pos_of_horiz_lt (by
        rw [← hd0]; exact toList_sorted_getElem_lt hv'.1 (by omega) (by omega))
      have hfilter_eq : ∀ (idx : ℕ) (hidx : idx < t'.toList.length),
          t'.toList.filter (fun e => decide (e.1 = t'.toList[idx].1)) = [t'.toList[idx]] := by
        intro idx hidx
        have hgen : ∀ (L : List (LineDir × ℕ × ℕ)) (x : LineDir × ℕ × ℕ),
            (L.map Prod.fst).Nodup → x ∈ L →
            L.filter (fun e => decide (e.1 = x.1)) = [x] := by
          intro L x hL hx; induction L with
          | nil => simp at hx
          | cons y ys ih =>
            simp only [List.map_cons, List.nodup_cons] at hL
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · have hnil : ys.filter (fun e => decide (e.1 = x.1)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro z hz hzx; exact hL.1 (List.mem_map.mpr ⟨z, hz, of_decide_eq_true hzx⟩)
              simp [hnil]
            · have hne : y.1 ≠ x.1 := fun h => hL.1 (h ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
              simp [hne, ih hL.2 hx]
        exact hgen t'.toList t'.toList[idx] (ordered_keys_nodup hv'.1) (List.getElem_mem hidx)
      have hpos_single : ∀ e : LineDir × ℕ × ℕ,
          AugAVL.listPosSum [e] = AugAVL.nodePosVec e.1 e.2.1 := fun ⟨_, _, _⟩ => by
        ext <;> simp
      have hneg_single : ∀ e : LineDir × ℕ × ℕ,
          AugAVL.listNegSum [e] = AugAVL.nodeNegVec e.1 e.2.2 := fun ⟨_, _, _⟩ => by
        ext <;> simp
      have hspR := AugAVL.splitAt_spec dR hv'.1 hv'.2.1
      have hspL := AugAVL.splitAt_spec dL hv'.1 hv'.2.1
      have hmultR : 0 < (t'.toList[iR]'(by omega)).2.1 + (t'.toList[iR]'(by omega)).2.2 :=
        hp' _ (List.getElem_mem (by omega))
      have hmultL : 0 < (t'.toList[iL]'(by omega)).2.1 + (t'.toList[iL]'(by omega)).2.2 :=
        hp' _ (List.getElem_mem (by omega))
      have hdiffR : vecSub uR1 uR =
          vecSMul (((t'.toList[iR]'(by omega)).2.1 + (t'.toList[iR]'(by omega)).2.2 : ℕ) : ℤ)
            dR.toVec := by
        have hf := hfilter_eq iR (by omega)
        have hpe : srR.eqPos = AugAVL.nodePosVec dR (t'.toList[iR]'(by omega)).2.1 := by
          rw [hspR.2.2.1, AugAVL.listPosSumFilter_eq, hf, hpos_single]
        have hne : srR.eqNeg = AugAVL.nodeNegVec dR (t'.toList[iR]'(by omega)).2.2 := by
          rw [hspR.2.2.2.1, AugAVL.listNegSumFilter_eq, hf, hneg_single]
        ext <;> simp [uR1, uR, hpe, hne, AugAVL.nodePosVec_eq, AugAVL.nodeNegVec_eq] <;> ring
      have hdiffL : vecSub vL vL1 =
          vecSMul (((t'.toList[iL]'(by omega)).2.1 + (t'.toList[iL]'(by omega)).2.2 : ℕ) : ℤ)
            dL.toVec := by
        have hf := hfilter_eq iL (by omega)
        have hpe : srL.eqPos = AugAVL.nodePosVec dL (t'.toList[iL]'(by omega)).2.1 := by
          rw [hspL.2.2.1, AugAVL.listPosSumFilter_eq, hf, hpos_single]
        have hne : srL.eqNeg = AugAVL.nodeNegVec dL (t'.toList[iL]'(by omega)).2.2 := by
          rw [hspL.2.2.2.1, AugAVL.listNegSumFilter_eq, hf, hneg_single]
        ext <;> simp [vL, vL1, hpe, hne, AugAVL.nodePosVec_eq, AugAVL.nodeNegVec_eq] <;> ring
      have huR_lt : uR.2 < uR1.2 := by
        have hy' := congrArg Prod.snd hdiffR
        simp only [vecSub_snd, vecSMul_snd, LineDir.toVec_snd] at hy'
        have : (0 : ℤ) < (((t'.toList[iR]'(by omega)).2.1 +
            (t'.toList[iR]'(by omega)).2.2 : ℕ) : ℤ) * dR.dy :=
          mul_pos (Int.natCast_pos.mpr hmultR) hdR_dy
        omega
      have hvL_lt : vL1.2 < vL.2 := by
        have hy' := congrArg Prod.snd hdiffL
        simp only [vecSub_snd, vecSMul_snd, LineDir.toVec_snd] at hy'
        have : (0 : ℤ) < (((t'.toList[iL]'(by omega)).2.1 +
            (t'.toList[iL]'(by omega)).2.2 : ℕ) : ℤ) * dL.dy :=
          mul_pos (Int.natCast_pos.mpr hmultL) hdL_dy
        omega
      let sR : ℝ := ((Δ.2 : ℝ) - (uR.2 : ℝ)) / ((uR1.2 : ℝ) - (uR.2 : ℝ))
      have hsR0 : 0 ≤ sR := div_nonneg (by exact_mod_cast (sub_nonneg.mpr huR_le))
        (by exact_mod_cast (sub_pos.mpr huR_lt).le)
      have hsR1 : sR ≤ 1 := (div_le_one (by exact_mod_cast (sub_pos.mpr huR_lt))).mpr
        (by exact_mod_cast (sub_le_sub_right hle_uR1 uR.2))
      let qR : ℝ × ℝ := ((1 - sR) * (uR.1 : ℝ) + sR * (uR1.1 : ℝ),
        (1 - sR) * (uR.2 : ℝ) + sR * (uR1.2 : ℝ))
      have hqR_mem : qR ∈ treeZonotope (0, 0) t' :=
        treeZonotope_convex (0, 0) t' huR_mem huR1_mem (by linarith) hsR0 (by ring)
      have hqR_y : qR.2 = (Δ.2 : ℝ) := by
        dsimp only [qR, sR]
        field_simp [ne_of_gt (show (0 : ℝ) < (uR1.2 : ℝ) - (uR.2 : ℝ) by
          exact_mod_cast sub_pos.mpr huR_lt)]; ring
      have hΔ_lt_qR : (Δ.1 : ℝ) < qR.1 := by
        have h0 : ((uR1.1 : ℝ) - (uR.1 : ℝ)) * (nR.1 : ℝ) +
            ((uR1.2 : ℝ) - (uR.2 : ℝ)) * (nR.2 : ℝ) = 0 := by
          have hx := congrArg Prod.fst hdiffR; have hy' := congrArg Prod.snd hdiffR
          simp only [vecSub_fst, vecSub_snd, vecSMul_fst, vecSMul_snd, LineDir.toVec_fst,
            LineDir.toVec_snd] at hx hy'
          have hxr : (uR1.1 : ℝ) - (uR.1 : ℝ) = (((t'.toList[iR]'(by omega)).2.1 +
              (t'.toList[iR]'(by omega)).2.2 : ℕ) : ℝ) * (dR.dx : ℝ) := by exact_mod_cast hx
          have hyr : (uR1.2 : ℝ) - (uR.2 : ℝ) = (((t'.toList[iR]'(by omega)).2.1 +
              (t'.toList[iR]'(by omega)).2.2 : ℕ) : ℝ) * (dR.dy : ℝ) := by exact_mod_cast hy'
          rw [hxr, hyr]; simp [nR]; ring
        have hqR_dot : qR.1 * (nR.1 : ℝ) + qR.2 * (nR.2 : ℝ) =
            (uR.1 : ℝ) * (nR.1 : ℝ) + (uR.2 : ℝ) * (nR.2 : ℝ) := by
          dsimp only [qR]; linear_combination sR * h0
        have hdotR_r : (Δ.1 : ℝ) * (nR.1 : ℝ) + (Δ.2 : ℝ) * (nR.2 : ℝ) <
            (uR.1 : ℝ) * (nR.1 : ℝ) + (uR.2 : ℝ) * (nR.2 : ℝ) := by
          rw [vecDot_eq, vecDot_eq] at hdotR; exact_mod_cast hdotR
        rw [← hqR_dot, hqR_y] at hdotR_r
        have hdyr : (0 : ℝ) < (nR.1 : ℝ) := by exact_mod_cast hdR_dy
        nlinarith
      let sL : ℝ := ((Δ.2 : ℝ) - (vL1.2 : ℝ)) / ((vL.2 : ℝ) - (vL1.2 : ℝ))
      have hsL0 : 0 ≤ sL := div_nonneg (by exact_mod_cast (sub_nonneg.mpr hvL1_le))
        (by exact_mod_cast (sub_pos.mpr hvL_lt).le)
      have hsL1 : sL ≤ 1 := (div_le_one (by exact_mod_cast (sub_pos.mpr hvL_lt))).mpr
        (by exact_mod_cast (sub_le_sub_right hle_vL vL1.2))
      let qL : ℝ × ℝ := ((1 - sL) * (vL1.1 : ℝ) + sL * (vL.1 : ℝ),
        (1 - sL) * (vL1.2 : ℝ) + sL * (vL.2 : ℝ))
      have hqL_mem : qL ∈ treeZonotope (0, 0) t' :=
        treeZonotope_convex (0, 0) t' hvL1_mem hvL_mem (by linarith) hsL0 (by ring)
      have hqL_y : qL.2 = (Δ.2 : ℝ) := by
        dsimp only [qL, sL]
        field_simp [ne_of_gt (show (0 : ℝ) < (vL.2 : ℝ) - (vL1.2 : ℝ) by
          exact_mod_cast sub_pos.mpr hvL_lt)]; ring
      have hqL_lt_Δ : qL.1 < (Δ.1 : ℝ) := by
        have h0 : ((vL.1 : ℝ) - (vL1.1 : ℝ)) * (nL.1 : ℝ) +
            ((vL.2 : ℝ) - (vL1.2 : ℝ)) * (nL.2 : ℝ) = 0 := by
          have hx := congrArg Prod.fst hdiffL; have hy' := congrArg Prod.snd hdiffL
          simp only [vecSub_fst, vecSub_snd, vecSMul_fst, vecSMul_snd, LineDir.toVec_fst,
            LineDir.toVec_snd] at hx hy'
          have hxr : (vL.1 : ℝ) - (vL1.1 : ℝ) = (((t'.toList[iL]'(by omega)).2.1 +
              (t'.toList[iL]'(by omega)).2.2 : ℕ) : ℝ) * (dL.dx : ℝ) := by exact_mod_cast hx
          have hyr : (vL.2 : ℝ) - (vL1.2 : ℝ) = (((t'.toList[iL]'(by omega)).2.1 +
              (t'.toList[iL]'(by omega)).2.2 : ℕ) : ℝ) * (dL.dy : ℝ) := by exact_mod_cast hy'
          rw [hxr, hyr]; simp [nL]; ring
        have hqL_dot : qL.1 * (nL.1 : ℝ) + qL.2 * (nL.2 : ℝ) =
            (vL.1 : ℝ) * (nL.1 : ℝ) + (vL.2 : ℝ) * (nL.2 : ℝ) := by
          dsimp only [qL]; linear_combination -(1 - sL) * h0
        have hdotL_r : (Δ.1 : ℝ) * (nL.1 : ℝ) + (Δ.2 : ℝ) * (nL.2 : ℝ) <
            (vL.1 : ℝ) * (nL.1 : ℝ) + (vL.2 : ℝ) * (nL.2 : ℝ) := by
          rw [vecDot_eq, vecDot_eq] at hdotL; exact_mod_cast hdotL
        rw [← hqL_dot, hqL_y] at hdotL_r
        have hdyr : (0 : ℝ) < (dL.dy : ℝ) := by exact_mod_cast hdL_dy
        have hn1 : (nL.1 : ℝ) = -(dL.dy : ℝ) := by simp [nL]
        rw [hn1] at hdotL_r; nlinarith
      have hymin_r : (t'.negSum.2 : ℝ) < (Δ.2 : ℝ) := by exact_mod_cast hy.1
      have hymax_r : (Δ.2 : ℝ) < (t'.posSum.2 : ℝ) := by exact_mod_cast hy.2
      have hscale : ∃ lam : ℝ, 1 < lam ∧
          (lam * (Δ.1 : ℝ), lam * (Δ.2 : ℝ)) ∈ treeZonotope (0, 0) t' := by
        by_cases hΔy0 : (0 : ℝ) ≤ (Δ.2 : ℝ)
        · exact radial_scale_mem (treeZonotope_convex (0, 0) t') hqL_mem hqR_mem hpos_mem
            hqL_y hqR_y hqL_lt_Δ hΔ_lt_qR (mul_nonneg hΔy0 (by linarith)) (by linarith)
        · push Not at hΔy0
          exact radial_scale_mem (treeZonotope_convex (0, 0) t') hqL_mem hqR_mem hneg_mem
            hqL_y hqR_y hqL_lt_Δ hΔ_lt_qR (mul_nonneg_of_nonpos_of_nonpos (le_of_lt hΔy0)
              (by linarith)) (by linarith)
      rcases hscale with ⟨lam, hlam1, hlam_mem⟩
      rw [mem_treeZonotope_dilate_iff (0, 0) hv hp] at hlam_mem
      rcases hlam_mem with ⟨z, hz_mem, hzx, hzy⟩
      have hlam_pos : 0 < lam := by linarith
      have hinv0 : 0 ≤ 1 / lam := by positivity
      have hinv_lt1 : 1 / lam < 1 := (div_lt_one hlam_pos).mpr hlam1
      have hz0_mem : ((0 : ℝ), (0 : ℝ)) ∈ treeZonotope (0, 0) t := by
        simpa using base_mem_treeZonotope (0, 0) t
      have hzs_mem : ((1 / lam) * z.1, (1 / lam) * z.2) ∈ treeZonotope (0, 0) t := by
        simpa using treeZonotope_convex (0, 0) t hz0_mem hz_mem
          (a := 1 - 1 / lam) (b := 1 / lam) (by linarith) hinv0 (by ring)
      rcases hzs_mem with ⟨β, hβ, hz1, hz2⟩
      refine ⟨((base.1 : ℝ) + (1 / lam) * z.1, (base.2 : ℝ) + (1 / lam) * z.2),
        ⟨β, hβ, by linarith [hz1], by linarith [hz2]⟩, ?_, ?_⟩
      · have hsub : (target.1 : ℝ) - ((base.1 : ℝ) + (1 / lam) * z.1) =
            (1 / lam) * (lam * (Δ.1 : ℝ) - z.1) := by
          simp only [Δ, vecSub_fst, Int.cast_sub]; field_simp [ne_of_gt hlam_pos]; ring
        rw [hsub, abs_mul, abs_of_nonneg hinv0]
        calc (1 / lam) * |lam * (Δ.1 : ℝ) - z.1| ≤ (1 / lam) * 1 :=
              mul_le_mul_of_nonneg_left hzx hinv0
          _ < 1 := by linarith
      · have hsub : (target.2 : ℝ) - ((base.2 : ℝ) + (1 / lam) * z.2) =
            (1 / lam) * (lam * (Δ.2 : ℝ) - z.2) := by
          simp only [Δ, vecSub_snd, Int.cast_sub]; field_simp [ne_of_gt hlam_pos]; ring
        rw [hsub, abs_mul, abs_of_nonneg hinv0]
        calc (1 / lam) * |lam * (Δ.2 : ℝ) - z.2| ≤ (1 / lam) * 1 :=
              mul_le_mul_of_nonneg_left hzy hinv0
          _ < 1 := by linarith
    · have hdRb : (!decide (vecDot Δ nR < vecDot uR nR)) = true := by simp [hdotR]
      dsimp only [uR, srR, nR, Δ] at hdRb
      rw [hdRb] at htrue; simp at htrue
  · have hyb : (!decide (t'.negSum.2 < Δ.2 ∧ Δ.2 < t'.posSum.2)) = true := by simp [hy]
    dsimp only [Δ] at hyb
    rw [hyb] at htrue; simp at htrue

private theorem testZonotopeCollision_complete (base target : GridPos) {t : AugAVL}
    (hv : t.Valid) (hp : t.PosMult)
    (hcoll : ∃ p ∈ treeZonotope base t,
      |(target.1 : ℝ) - p.1| < 1 ∧ |(target.2 : ℝ) - p.2| < 1) :
    (testZonotopeCollision base target t).val = true := by
  set t' := (dilateTree t).val with ht'
  rcases dilateTree_spec hv hp with ⟨hv', hp', hsz2, hsz_le, hlk', _⟩
  rw [← ht'] at hv' hp' hsz2 hsz_le hlk'
  set Δ := vecSub target base
  set fuel := Nat.log 2 t'.size + 2
  have hhas_horiz : AugAVL.lookup LineDir.horiz t' ≠ (0, 0) := by
    rw [hlk']; intro h0; have := congrArg Prod.fst h0; simp at this
  have hspan : t'.size - 1 ≤ 2 ^ fuel := by
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) t'.size
    have hpow : 2 ^ (Nat.log 2 t'.size + 1) ≤ 2 ^ fuel :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hsz_eq := AugAVL.length_toList_eq_size hv'.2.1
  rcases chain_one_y hv' hhas_horiz hsz2 with ⟨hrc1, hlc1⟩
  have hrcm : (rightChainVertex t' t'.size).val.2 = t'.posSum.2 := by
    unfold rightChainVertex; simp
  have hlcm : (leftChainVertex t' t'.size).val.2 = t'.negSum.2 := by
    unfold leftChainVertex; simp
  have hymin : t'.negSum.2 < Δ.2 := by
    rcases interior_box_strict_dot base hv hp hcoll (0, -1) (by decide) with ⟨q, hq, hlt⟩
    have hbd := (pos_neg_sum_y_bounds hv' q hq).1
    have hr : (t'.negSum.2 : ℝ) < (Δ.2 : ℝ) := by
      simp only [Int.cast_zero, Int.cast_neg, Int.cast_one, mul_zero, zero_add,
        mul_neg, mul_one] at hlt
      linarith
    exact_mod_cast hr
  have hymax : Δ.2 < t'.posSum.2 := by
    rcases interior_box_strict_dot base hv hp hcoll (0, 1) (by decide) with ⟨q, hq, hlt⟩
    have hbd := (pos_neg_sum_y_bounds hv' q hq).2
    have hr : (Δ.2 : ℝ) < (t'.posSum.2 : ℝ) := by
      simp only [Int.cast_zero, Int.cast_one, mul_zero, zero_add, mul_one] at hlt
      linarith
    exact_mod_cast hr
  set iR := (bsearchRight t' Δ.2 fuel 1 t'.size).val
  rcases bsearchRight_correct (t := t') Δ.2 fuel 1 t'.size (by omega) (by omega)
      hspan (by omega) with ⟨_, hiRlt, _, _⟩
  have hkR : (AugAVL.kthKey iR t').val = some (t'.toList[iR]'(by omega)).1 := by
    rw [(AugAVL.kthKey_spec hv'.2.1 iR).1, List.getElem?_eq_getElem (by omega)]; rfl
  set dR := (t'.toList[iR]'(by omega)).1
  set srR := (AugAVL.splitAt dR t').val
  set uR := vecAdd srR.ltPos (vecAdd srR.eqNeg srR.gtNeg)
  set nR : GridPos := (dR.dy, -dR.dx)
  have hnR : nR ≠ (0, 0) := fun h => by
    have h1 : dR.dy = 0 := congrArg Prod.fst h; have h2 : -dR.dx = 0 := congrArg Prod.snd h
    have := dR.inHalf; omega
  have hdotR : vecDot Δ nR < vecDot uR nR := by
    rcases interior_box_strict_dot base hv hp hcoll nR hnR with ⟨q, hq, hlt⟩
    have hmax := (edge_normal_dot_max hv' dR).1 q hq
    have hr : (Δ.1 : ℝ) * (nR.1 : ℝ) + (Δ.2 : ℝ) * (nR.2 : ℝ) <
        (uR.1 : ℝ) * (nR.1 : ℝ) + (uR.2 : ℝ) * (nR.2 : ℝ) := lt_of_lt_of_le hlt hmax
    rw [vecDot_eq, vecDot_eq]; exact_mod_cast hr
  set iL := (bsearchLeft t' Δ.2 fuel 1 t'.size).val
  rcases bsearchLeft_correct (t := t') Δ.2 fuel 1 t'.size (by omega) (by omega)
      hspan (by omega) with ⟨_, hiLlt, _, _⟩
  have hkL : (AugAVL.kthKey iL t').val = some (t'.toList[iL]'(by omega)).1 := by
    rw [(AugAVL.kthKey_spec hv'.2.1 iL).1, List.getElem?_eq_getElem (by omega)]; rfl
  set dL := (t'.toList[iL]'(by omega)).1
  set srL := (AugAVL.splitAt dL t').val
  set vL := vecAdd srL.ltNeg (vecAdd srL.eqPos srL.gtPos)
  set nL : GridPos := (-dL.dy, dL.dx)
  have hnL : nL ≠ (0, 0) := fun h => by
    have h1 : -dL.dy = 0 := congrArg Prod.fst h; have h2 : dL.dx = 0 := congrArg Prod.snd h
    have := dL.inHalf; omega
  have hdotL : vecDot Δ nL < vecDot vL nL := by
    rcases interior_box_strict_dot base hv hp hcoll nL hnL with ⟨q, hq, hlt⟩
    have hmax := (edge_normal_dot_max hv' dL).2 q hq
    have hr : (Δ.1 : ℝ) * (nL.1 : ℝ) + (Δ.2 : ℝ) * (nL.2 : ℝ) <
        (vL.1 : ℝ) * (nL.1 : ℝ) + (vL.2 : ℝ) * (nL.2 : ℝ) := lt_of_lt_of_le hlt hmax
    rw [vecDot_eq, vecDot_eq]; exact_mod_cast hr
  have hyb : (!decide (t'.negSum.2 < Δ.2 ∧ Δ.2 < t'.posSum.2)) = false := by
    simp [hymin, hymax]
  have hdRb : (!decide (vecDot Δ nR < vecDot uR nR)) = false := by simp [hdotR]
  have hkR' : (AugAVL.kthKey (bsearchRight t' (vecSub target base).2
      (Nat.log 2 t'.size + 2) 1 t'.size).val t').val = some dR := hkR
  have hkL' : (AugAVL.kthKey (bsearchLeft t' (vecSub target base).2
      (Nat.log 2 t'.size + 2) 1 t'.size).val t').val = some dL := hkL
  unfold testZonotopeCollision
  simp only [Timed.val_bind, ← ht']
  dsimp only [Δ] at hyb
  rw [hyb]
  simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_bind]
  rw [hkR']
  simp only [Timed.val_bind]
  dsimp only [uR, srR, nR, Δ] at hdRb
  rw [hdRb]
  simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_bind]
  rw [hkL']
  simp only [Timed.val_map, decide_eq_true_eq]
  exact hdotL

private theorem testZonotopeCollision_steps (base target : GridPos) {t : AugAVL}
    (hv : t.Valid) (hp : t.PosMult) :
    (testZonotopeCollision base target t).steps ≤
      8 * (Nat.log 2 (t.size + 3) + 3) * (2 * Nat.log 2 (t.size + 3) + 6) + 40 := by
  set t' := (dilateTree t).val with ht'
  rcases dilateTree_spec hv hp with ⟨hv', hp', hsz2, hsz_le, hlk', hsteps_dil⟩
  rw [← ht'] at hv' hp' hsz2 hsz_le hlk'
  set Δ := vecSub target base
  set fuel := Nat.log 2 t'.size + 2
  have hlog_mono : Nat.log 2 t'.size ≤ Nat.log 2 (t.size + 3) :=
    Nat.log_mono_right (by omega)
  have hlog_t : Nat.log 2 (t.size + 1) ≤ Nat.log 2 (t.size + 3) :=
    Nat.log_mono_right (by omega)
  have hlog_t' : Nat.log 2 (t'.size + 1) ≤ Nat.log 2 (t.size + 3) :=
    Nat.log_mono_right (by omega)
  have hht := hv.height_le_two_mul_log
  have hht' := hv'.height_le_two_mul_log
  have hfuel : fuel ≤ Nat.log 2 (t.size + 3) + 2 := by omega
  have hbr := bsearchRight_steps hv' Δ.2 fuel 1 t'.size
  have hbl := bsearchLeft_steps hv' Δ.2 fuel 1 t'.size
  unfold testZonotopeCollision
  simp only [Timed.steps_bind, ← ht']
  split_ifs
  · simp only [Timed.steps_tick]; nlinarith
  · simp only [Timed.steps_bind]
    cases hR : (AugAVL.kthKey (bsearchRight t' Δ.2 fuel 1 t'.size).val t').val with
    | none =>
      have hkR := (AugAVL.kthKey_spec hv'.2.1 (bsearchRight t' Δ.2 fuel 1 t'.size).val).2
      simp only [Timed.steps_tick]; nlinarith
    | some dR =>
      have hkR := (AugAVL.kthKey_spec hv'.2.1 (bsearchRight t' Δ.2 fuel 1 t'.size).val).2
      have hsR := (AugAVL.splitAt_spec dR hv'.1 hv'.2.1).2.2.2.2.2.2
      simp only [Timed.steps_bind]
      split_ifs
      · simp only [Timed.steps_tick]; nlinarith
      · simp only [Timed.steps_bind]
        cases hL : (AugAVL.kthKey (bsearchLeft t' Δ.2 fuel 1 t'.size).val t').val with
        | none =>
          have hkL := (AugAVL.kthKey_spec hv'.2.1 (bsearchLeft t' Δ.2 fuel 1 t'.size).val).2
          simp only [Timed.steps_tick]; nlinarith
        | some dL =>
          have hkL := (AugAVL.kthKey_spec hv'.2.1 (bsearchLeft t' Δ.2 fuel 1 t'.size).val).2
          have hsL := (AugAVL.splitAt_spec dL hv'.1 hv'.2.1).2.2.2.2.2.2
          simp only [Timed.steps_map]; nlinarith

/-- **Lemma 1 (Part 2, `lem:tree`, `arXiv:2305.01015`)**: `testZonotopeCollision` decides whether
`target` overlaps a unit square centered in `treeZonotope base t` (`∃ p ∈ treeZonotope base t`,
`|target.1 - p.1| < 1 ∧ |target.2 - p.2| < 1`) in `O(log² |t|)` unit-cost steps. -/
theorem testZonotopeCollision_spec (base target : GridPos) {t : AugAVL}
    (hv : t.Valid) (hp : t.PosMult) :
    let res := testZonotopeCollision base target t
    (res.val = true ↔
      ∃ p ∈ treeZonotope base t,
        |(target.1 : ℝ) - p.1| < 1 ∧ |(target.2 : ℝ) - p.2| < 1) ∧
    res.steps ≤ 8 * (Nat.log 2 (t.size + 3) + 3) * (2 * Nat.log 2 (t.size + 3) + 6) + 40 :=
  ⟨⟨testZonotopeCollision_sound base target hv hp,
    testZonotopeCollision_complete base target hv hp⟩,
   testZonotopeCollision_steps base target hv hp⟩

end

end Papers.arxiv_2305_01015
