module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Xin Liu, Xiande Zhang, Gennian Ge,
   "Reconstruction of Sequences Distorted by Two Insertions", arXiv:2302.09798v2,
   https://arxiv.org/abs/2302.09798v2, DOI: https://doi.org/10.1109/tit.2023.3260872. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09798.Confusability

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6 and Appendix F: General `t`-Insertion Two-Ball Bounds

This module formalizes Section 6 and Appendix F (`\label{appendix6}`) of Ye, Liu, Zhang, and Ge
(`arXiv:2302.09798`): the base case `\label{lem_basecase1}`, the Pascal identities for
`ballCardFormula` and `List.insertionBallInterMax`, the general `t`-insertion bound
`\label{thm_tinsertion}` (`L1084–1090`), the asymptotic leading-term expansion (`L1092`), and the
`(n, N; B^{I(t)})`-reconstruction corollary for `(n, 2; B^{I(1)})`-reconstruction codes (`L1093`).

## Main declarations

* `Papers.«arxiv-2302.09798».inter_insertionBall_one_base_eq_singleton_iff`, `lem_basecase1`,
  `lem_basecase1_of_card_eq_one`: Appendix F Lemma `\ref{lem_basecase1}`.
* `Papers.«arxiv-2302.09798».ballCardFormula_pascal`, `insertionBallInterMax_pascal`:
  Pascal identities (`L2038–2043`).
* `Papers.«arxiv-2302.09798».thm_tinsertion`: Section 6 Lemma `\ref{thm_tinsertion}` (`L1084`).
* `Papers.«arxiv-2302.09798».tinsertion_bound_eq_sum`, `tinsertion_bound_asymptotic`,
  `distTwoBoundCoeff`, `distTwoBoundCoeff_def`, `insertionBallInterDistMax_two_le_sum`,
  `insertionBallInterDistMax_two_asymptotic`, `readCoverage_le_of_two_reads_one`,
  `isInsertionReconstructionCode_of_two_reads_one`, `caiCode_isInsertionReconstructionCode_t`:
  asymptotic leading-term remarks (`L1092–1093`).

## Source correspondence

* `RC_2insertion.tex`: L1084 (`\label{thm_tinsertion}`),
  L1092–1093, L1998 (`\label{lem_basecase1}`), L2024–2045 (Appendix F).
-/

public section

namespace Papers.arxiv_2302_09798

/-! ### 1. Appendix F base case -/

private lemma rsvCondition_of_shift_eq (a b : ZMod 2) :
    ∀ v : List (ZMod 2), [a, compBit a] ++ v = v ++ [b, compBit b] → rsvCondition a b v
  | [], h => by
    simp only [List.append_nil, List.nil_append, List.cons.injEq] at h
    rw [rsvCondition_def]; exact Or.inl ⟨h.1, 0, by simp⟩
  | [c], h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    rw [rsvCondition_def]; exact Or.inr ⟨h.1.trans h.2.2.1, 0, by simp [h.1]⟩
  | c :: d :: v', h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    rcases h with ⟨rfl, rfl, hrec⟩
    rw [rsvCondition_def]
    rcases (rsvCondition_def a b v').mp
        (rsvCondition_of_shift_eq a b v' (by simpa using hrec)) with
      ⟨rfl, m, rfl⟩ | ⟨hcb, m, rfl⟩
    · refine Or.inl ⟨rfl, m + 1, ?_⟩; rw [wordPow_succ_left]; simp
    · refine Or.inr ⟨hcb, m + 1, ?_⟩; rw [wordPow_succ_left]; simp

/-- For `x = a ā v b` and `y = ā v b b̄`, the word `z = a ā v b b̄` always lies in
`I₁(x) ∩ I₁(y)`, so `|I₁(x) ∩ I₁(y)| = 1` if and only if `I₁(x) ∩ I₁(y) = {z}`. -/
theorem inter_insertionBall_one_base_eq_singleton_iff (a b : ZMod 2) (v : List (ZMod 2)) :
    (List.insertionBall ([a, compBit a] ++ v ++ [b]) 1 ∩
        List.insertionBall ([compBit a] ++ v ++ [b, compBit b]) 1).card = 1 ↔
      List.insertionBall ([a, compBit a] ++ v ++ [b]) 1 ∩
          List.insertionBall ([compBit a] ++ v ++ [b, compBit b]) 1 =
        {[a, compBit a] ++ v ++ [b, compBit b]} := by
  let x := [a, compBit a] ++ v ++ [b]
  let y := [compBit a] ++ v ++ [b, compBit b]
  let z := [a, compBit a] ++ v ++ [b, compBit b]
  have hz : z ∈ List.insertionBall x 1 ∩ List.insertionBall y 1 := by
    rw [Finset.mem_inter, List.mem_insertionBall_iff, List.mem_insertionBall_iff]
    exact ⟨⟨by simp [x, z], by simp [x, z, List.append_assoc]⟩,
      ⟨by simp [y, z], by simp [y, z, List.append_assoc]⟩⟩
  refine ⟨fun h1 ↦ ?_, fun heq ↦ by rw [heq, Finset.card_singleton]⟩
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp h1
  have hzs : z = s := Finset.mem_singleton.mp (hs ▸ hz)
  rwa [← hzs] at hs

private lemma startsEndsWithSet_inter_base_subset (a b : ZMod 2) (v : List (ZMod 2)) (t : ℕ) :
    startsEndsWithSet
        (List.insertionBall ([a, compBit a] ++ v ++ [b]) (t + 1) ∩
          List.insertionBall ([compBit a] ++ v ++ [b, compBit b]) (t + 1))
        (compBit a) b ⊆
      (List.insertionBall ([a, compBit a] ++ v) t ∩
        List.insertionBall (v ++ [b, compBit b]) t).image
          (fun w ↦ [compBit a] ++ w ++ [b]) := by
  intro s hs
  rw [mem_startsEndsWithSet, Finset.mem_inter] at hs
  rcases hs with ⟨⟨hsx, hsy⟩, hhead, hlast⟩
  have hx_start :
      s ∈ consSet (compBit a) (List.insertionBall ([a, compBit a] ++ v ++ [b]) t) := by
    simpa [List.append_assoc, startsWithSet_insertionBall_ne_succ (compBit_ne a)] using
      mem_startsWithSet.mpr ⟨hsx, hhead⟩
  rcases mem_consSet.mp hx_start with ⟨wx, hwx, rfl⟩
  have hwx_last : wx.getLast? = some b := by
    rcases wx with _ | ⟨w0, ws⟩
    · have hl := (List.mem_insertionBall_iff.mp hwx).1; simp at hl; omega
    · simpa using hlast
  have hwx_end : wx ∈ snocSet (List.insertionBall ([a, compBit a] ++ v) t) b := by
    rw [← endsWithSet_insertionBall_same ([a, compBit a] ++ v) b t, mem_endsWithSet]
    exact ⟨by simpa [List.append_assoc] using hwx, hwx_last⟩
  rcases mem_snocSet.mp hwx_end with ⟨ux, hux, rfl⟩
  have hy_end : compBit a :: (ux ++ [b]) ∈
      snocSet (List.insertionBall ([compBit a] ++ v ++ [b, compBit b]) t) b := by
    have hsy' : compBit a :: (ux ++ [b]) ∈ endsWithSet
        (List.insertionBall (([compBit a] ++ v ++ [b]) ++ [compBit b]) (t + 1)) b :=
      mem_endsWithSet.mpr ⟨by simpa [List.append_assoc] using hsy, hlast⟩
    rw [endsWithSet_insertionBall_ne_succ _ (ne_compBit b)] at hsy'
    simpa [List.append_assoc] using hsy'
  rcases mem_snocSet.mp hy_end with ⟨wy, hwy, hwy_eq⟩
  have hwy_ux : wy = compBit a :: ux :=
    List.append_cancel_right (by simpa [List.cons_append] using hwy_eq)
  have huy : ux ∈ List.insertionBall (v ++ [b, compBit b]) t := by
    rw [← mem_consSet_cons (a := compBit a),
      ← startsWithSet_insertionBall_same (compBit a) (v ++ [b, compBit b]) t, mem_startsWithSet]
    exact ⟨by simpa [hwy_ux, List.append_assoc] using hwy, rfl⟩
  exact Finset.mem_image.mpr ⟨ux, Finset.mem_inter.mpr ⟨hux, huy⟩, by simp⟩

/-- Base case for `t`-insertion two-ball intersection when `x = a ā v b`, `y = ā v b b̄`, and
`I₁(x) ∩ I₁(y) = {z}` (`z = a ā v b b̄`), bounding `|I_t(x) ∩ I_t(y)|` by
`|I_{t-1}(z)| + N₂⁺(n - 1, t - 1) = I₂(n + 1, t - 1) + N₂⁺(n - 1, t - 1)`. -/
theorem lem_basecase1 {n t : ℕ} (hn : 3 ≤ n) (ht : 2 ≤ t) (a b : ZMod 2) (v : List (ZMod 2))
    (hv : v.length = n - 3)
    (h1 : List.insertionBall ([a, compBit a] ++ v ++ [b]) 1 ∩
        List.insertionBall ([compBit a] ++ v ++ [b, compBit b]) 1 =
      {[a, compBit a] ++ v ++ [b, compBit b]}) :
    let x := [a, compBit a] ++ v ++ [b]
    let y := [compBit a] ++ v ++ [b, compBit b]
    let z := [a, compBit a] ++ v ++ [b, compBit b]
    (List.insertionBall x t ∩ List.insertionBall y t).card ≤
        (List.insertionBall z (t - 1)).card +
          List.insertionBallInterMax (ZMod 2) (n - 1) (t - 1) ∧
      (List.insertionBall z (t - 1)).card +
          List.insertionBallInterMax (ZMod 2) (n - 1) (t - 1) =
        ballCardFormula (n + 1) (t - 1) +
          List.insertionBallInterMax (ZMod 2) (n - 1) (t - 1) := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  intro x y z
  let S := List.insertionBall x (t' + 1) ∩ List.insertionBall y (t' + 1)
  have hS_ne : ∀ s ∈ S, s ≠ [] := fun s hs heq ↦ by
    have hl := (List.mem_insertionBall_iff.mp (Finset.mem_inter.mp (heq ▸ hs)).1).1
    simp [x] at hl
  have hpart : S = startsWithSet S a ∪ endsWithSet S (compBit b) ∪
      startsEndsWithSet S (compBit a) b := by
    simpa [compBit_compBit] using startsWithSet_partition_endsWithSet S a (compBit b) hS_ne
  have hsub_a : startsWithSet S a ⊆ List.insertionBall z t' := by
    intro s hs; rw [mem_startsWithSet, Finset.mem_inter] at hs
    have hy_s : s ∈ consSet a (List.insertionBall (compBit a :: (v ++ [b, compBit b])) t') := by
      rw [← startsWithSet_insertionBall_ne_succ (ne_compBit a) (v ++ [b, compBit b]) t',
        mem_startsWithSet]
      exact ⟨by simpa [y, List.append_assoc] using hs.1.2, hs.2⟩
    simpa [z, List.append_assoc] using
      insertionBall_cons_sub a (compBit a :: (v ++ [b, compBit b])) t' hy_s
  have hsub_bb : endsWithSet S (compBit b) ⊆ List.insertionBall z t' := by
    intro s hs; rw [mem_endsWithSet, Finset.mem_inter] at hs
    have hx_s :
        s ∈ snocSet (List.insertionBall (([a, compBit a] ++ v) ++ [b]) t') (compBit b) := by
      rw [← endsWithSet_insertionBall_ne_succ ([a, compBit a] ++ v) (compBit_ne b) t',
        mem_endsWithSet]
      exact ⟨by simpa [x, List.append_assoc] using hs.1.1, hs.2⟩
    simpa [z, List.append_assoc] using
      insertionBall_snoc_sub (([a, compBit a] ++ v) ++ [b]) (compBit b) t' hx_s
  have hsub_ne : [a, compBit a] ++ v ≠ v ++ [b, compBit b] := fun heq ↦ by
    have hx_ne : x ≠ y := fun hxy ↦ by
      have h0 := congrArg (·[0]?) hxy; simp [x, y, ne_compBit a] at h0
    have hcard1 : (List.insertionBall x 1 ∩ List.insertionBall y 1).card = 1 :=
      (inter_insertionBall_one_base_eq_singleton_iff a b v).mpr h1
    have hnA : ¬ List.TypeAConfusable x y := by
      rw [← lem_typA rfl (by simp [x, y]) hx_ne]; omega
    exact hnA (by
      simpa [x, y, List.append_assoc] using
        (prop_summary_two [] v [] a b).mpr (rsvCondition_of_shift_eq a b v heq))
  have hlen1 : ([a, compBit a] ++ v).length = n - 1 := by simp [hv]; omega
  have hlen2 : (v ++ [b, compBit b]).length = n - 1 := by simp [hv]; omega
  have hcard_ab : (startsEndsWithSet S (compBit a) b).card ≤
      List.insertionBallInterMax (ZMod 2) (n - 1) t' := by
    refine (Finset.card_le_card (startsEndsWithSet_inter_base_subset a b v t')).trans ?_
    rw [Finset.card_image_of_injective _ (injection_wrap_injective [compBit a] [b])]
    exact List.card_inter_insertionBall_le_insertionBallInterMax hlen1 hlen2 hsub_ne t'
  have hcard_S : S.card ≤ (List.insertionBall z t').card +
      List.insertionBallInterMax (ZMod 2) (n - 1) t' := by
    calc S.card
        = (startsWithSet S a ∪ endsWithSet S (compBit b) ∪
            startsEndsWithSet S (compBit a) b).card := by rw [← hpart]
      _ ≤ (startsWithSet S a ∪ endsWithSet S (compBit b)).card +
            (startsEndsWithSet S (compBit a) b).card := Finset.card_union_le _ _
      _ ≤ (List.insertionBall z t').card + List.insertionBallInterMax (ZMod 2) (n - 1) t' :=
          Nat.add_le_add (Finset.card_le_card (Finset.union_subset hsub_a hsub_bb)) hcard_ab
  have hz_len : z.length = n + 1 := by simp [z, hv]; omega
  exact ⟨hcard_S, by rw [card_insertionBall_eq_formula, hz_len]⟩

/-- Cardinality-hypothesis variant of `lem_basecase1` assuming `|I₁(x) ∩ I₁(y)| = 1`. -/
theorem lem_basecase1_of_card_eq_one {n t : ℕ} (hn : 3 ≤ n) (ht : 2 ≤ t) (a b : ZMod 2)
    (v : List (ZMod 2)) (hv : v.length = n - 3)
    (h1 : (List.insertionBall ([a, compBit a] ++ v ++ [b]) 1 ∩
      List.insertionBall ([compBit a] ++ v ++ [b, compBit b]) 1).card = 1) :
    (List.insertionBall ([a, compBit a] ++ v ++ [b]) t ∩
        List.insertionBall ([compBit a] ++ v ++ [b, compBit b]) t).card ≤
      ballCardFormula (n + 1) (t - 1) + List.insertionBallInterMax (ZMod 2) (n - 1) (t - 1) := by
  obtain ⟨hle, heq⟩ :=
    lem_basecase1 hn ht a b v hv ((inter_insertionBall_one_base_eq_singleton_iff a b v).mp h1)
  exact hle.trans_eq heq

/-! ### 2. Pascal identities for `ballCardFormula` and `List.insertionBallInterMax` -/

private lemma sum_range_choose_pascal (N : ℕ) : ∀ t : ℕ,
    ∑ i ∈ Finset.range (t + 1), (N + 1).choose i =
      ∑ i ∈ Finset.range (t + 1), N.choose i + ∑ i ∈ Finset.range t, N.choose i
  | 0 => by simp
  | t' + 1 => by
    rw [Finset.sum_range_succ' (f := fun i ↦ (N + 1).choose i),
      Finset.sum_range_succ' (f := fun i ↦ N.choose i)]
    simp_rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, Finset.sum_add_distrib,
      Nat.choose_zero_right]
    omega

/-- Pascal identity `I₂(n + 1, k) = I₂(n + 1, k - 1) + I₂(n, k)` for `1 ≤ k`. -/
theorem ballCardFormula_pascal (n k : ℕ) (hk : 1 ≤ k) :
    ballCardFormula (n + 1) k = ballCardFormula (n + 1) (k - 1) + ballCardFormula n k := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [ballCardFormula_def, ballCardFormula_def, ballCardFormula_def,
    show s + 1 - 1 = s by omega,
    show n + 1 + (s + 1) = (n + s + 1) + 1 by omega,
    show n + 1 + s = n + s + 1 by omega,
    show n + (s + 1) = n + s + 1 by omega,
    sum_range_choose_pascal (n + s + 1) (s + 1), Nat.add_comm]

/-- Pascal identity `N₂⁺(n, k) = N₂⁺(n, k - 1) + N₂⁺(n - 1, k)` for `2 ≤ n` and `2 ≤ k`. -/
theorem insertionBallInterMax_pascal {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    List.insertionBallInterMax (ZMod 2) n k =
      List.insertionBallInterMax (ZMod 2) n (k - 1) +
        List.insertionBallInterMax (ZMod 2) (n - 1) k := by
  have hcard2 : Fintype.card (ZMod 2) = 2 := by simp
  rw [List.insertionBallInterMax_eq_two_mul_card_insertionBall hcard2 (by omega) (by omega),
    List.insertionBallInterMax_eq_two_mul_card_insertionBall hcard2 (by omega) (by omega),
    List.insertionBallInterMax_eq_two_mul_card_insertionBall hcard2 (by omega) (by omega)]
  have hpas : ∑ i ∈ Finset.range k, (n + k - 1).choose i =
      ∑ i ∈ Finset.range k, (n + k - 2).choose i +
        ∑ i ∈ Finset.range (k - 1), (n + k - 2).choose i := by
    have h := sum_range_choose_pascal (n + k - 2) (k - 1)
    rwa [show k - 1 + 1 = k by omega, show n + k - 2 + 1 = n + k - 1 by omega] at h
  rw [hpas, show n + (k - 1) - 1 = n + k - 2 by omega, show n - 1 + k - 1 = n + k - 2 by omega]
  omega

/-! ### 3. General `t`-insertion bound -/

private lemma card_inter_insertionBall_reverse (x y : List (ZMod 2)) (t : ℕ) :
    (List.insertionBall x.reverse t ∩ List.insertionBall y.reverse t).card =
      (List.insertionBall x t ∩ List.insertionBall y t).card := by
  rw [insertionBall_reverse, insertionBall_reverse,
    ← Finset.image_inter _ _ List.reverse_injective,
    Finset.card_image_of_injective _ List.reverse_injective]

private lemma card_inter_insertionBall_cons_le (c : ZMod 2) (x y : List (ZMod 2)) (t : ℕ) :
    (List.insertionBall (c :: x) (t + 1) ∩ List.insertionBall (c :: y) (t + 1)).card ≤
      (List.insertionBall (c :: x) t ∩ List.insertionBall (c :: y) t).card +
        (List.insertionBall x (t + 1) ∩ List.insertionBall y (t + 1)).card := by
  let S := List.insertionBall (c :: x) (t + 1) ∩ List.insertionBall (c :: y) (t + 1)
  have hS_ne : ∀ s ∈ S, s ≠ [] := fun s hs h ↦ by
    have hl := (List.mem_insertionBall_iff.mp (Finset.mem_inter.mp (h ▸ hs)).1).1
    simp at hl
  have hsub_c : startsWithSet S c ⊆
      consSet c (List.insertionBall x (t + 1) ∩ List.insertionBall y (t + 1)) := by
    intro s hs; rw [mem_startsWithSet, Finset.mem_inter] at hs
    rw [← consSet_inter, Finset.mem_inter, ← startsWithSet_insertionBall_same,
      ← startsWithSet_insertionBall_same, mem_startsWithSet, mem_startsWithSet]
    exact ⟨⟨hs.1.1, hs.2⟩, hs.1.2, hs.2⟩
  have hsub_cc : startsWithSet S (compBit c) ⊆
      consSet (compBit c) (List.insertionBall (c :: x) t ∩ List.insertionBall (c :: y) t) := by
    intro s hs; rw [mem_startsWithSet, Finset.mem_inter] at hs
    rw [← consSet_inter, Finset.mem_inter,
      ← startsWithSet_insertionBall_ne_succ (compBit_ne c) x t,
      ← startsWithSet_insertionBall_ne_succ (compBit_ne c) y t,
      mem_startsWithSet, mem_startsWithSet]
    exact ⟨⟨hs.1.1, hs.2⟩, hs.1.2, hs.2⟩
  calc S.card
      = (startsWithSet S c ∪ startsWithSet S (compBit c)).card := by
          rw [startsWithSet_union_compBit S c hS_ne]
    _ ≤ (consSet c (List.insertionBall x (t + 1) ∩ List.insertionBall y (t + 1))).card +
          (consSet (compBit c)
            (List.insertionBall (c :: x) t ∩ List.insertionBall (c :: y) t)).card :=
        (Finset.card_union_le _ _).trans
          (Nat.add_le_add (Finset.card_le_card hsub_c) (Finset.card_le_card hsub_cc))
    _ = _ := by rw [card_consSet, card_consSet, Nat.add_comm]

private lemma card_inter_insertionBall_snoc_le (x y : List (ZMod 2)) (c : ZMod 2) (t : ℕ) :
    (List.insertionBall (x ++ [c]) (t + 1) ∩ List.insertionBall (y ++ [c]) (t + 1)).card ≤
      (List.insertionBall (x ++ [c]) t ∩ List.insertionBall (y ++ [c]) t).card +
        (List.insertionBall x (t + 1) ∩ List.insertionBall y (t + 1)).card := by
  rw [← card_inter_insertionBall_reverse (x ++ [c]) (y ++ [c]) (t + 1),
    ← card_inter_insertionBall_reverse (x ++ [c]) (y ++ [c]) t,
    ← card_inter_insertionBall_reverse x y (t + 1)]
  simpa [List.reverse_append] using card_inter_insertionBall_cons_le c x.reverse y.reverse t

private lemma bound_two_eq {n : ℕ} (hn : 3 ≤ n) :
    ballCardFormula (n + 1) 1 + List.insertionBallInterMax (ZMod 2) (n - 1) 1 = n + 5 := by
  have hcard2 : Fintype.card (ZMod 2) = 2 := by simp
  rw [ballCardFormula_def, Finset.sum_range_succ, Finset.sum_range_one,
    List.insertionBallInterMax_eq_two_mul_card_insertionBall hcard2 (by omega) le_rfl,
    Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, mul_one]; omega

private lemma tBound_pascal {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) :
    ballCardFormula (n + 2) k + List.insertionBallInterMax (ZMod 2) n k =
      (ballCardFormula (n + 2) (k - 1) + List.insertionBallInterMax (ZMod 2) n (k - 1)) +
        (ballCardFormula (n + 1) k + List.insertionBallInterMax (ZMod 2) (n - 1) k) := by
  rw [ballCardFormula_pascal (n + 1) k (by omega), show n + 1 + 1 = n + 2 by ring,
    insertionBallInterMax_pascal (by omega) hk]
  omega

private lemma tinsertion_step_comb {a b c n' s : ℕ} (hn' : 3 ≤ n') (hstep : a ≤ b + c)
    (ih1 : b ≤ ballCardFormula (n' + 1 + 1) (s + 1) +
      List.insertionBallInterMax (ZMod 2) (n' + 1 - 1) (s + 1))
    (ih2 : c ≤ ballCardFormula (n' + 1) (s + 1 + 1) +
      List.insertionBallInterMax (ZMod 2) (n' - 1) (s + 1 + 1)) :
    a ≤ ballCardFormula (n' + 1 + 1) (s + 1 + 1) +
      List.insertionBallInterMax (ZMod 2) (n' + 1 - 1) (s + 1 + 1) := by
  rw [show n' + 1 + 1 = n' + 2 by rfl, show n' + 1 - 1 = n' by rfl] at ih1 ⊢
  rw [show s + 1 + 1 = s + 2 by rfl] at ih2 ⊢
  rw [tBound_pascal hn' (by omega : 2 ≤ s + 2)]
  exact hstep.trans (Nat.add_le_add ih1 ih2)

private lemma thm_tinsertion_aux :
    ∀ (m s : ℕ) (u v w : List (ZMod 2)) (a b : ZMod 2),
      s + (u.length + w.length) ≤ m →
      let x := u ++ [a, compBit a] ++ v ++ [b] ++ w
      let y := u ++ [compBit a] ++ v ++ [b, compBit b] ++ w
      (List.insertionBall x 1 ∩ List.insertionBall y 1).card = 1 →
      (List.insertionBall x (s + 2) ∩ List.insertionBall y (s + 2)).card ≤
        ballCardFormula (x.length + 1) (s + 1) +
          List.insertionBallInterMax (ZMod 2) (x.length - 1) (s + 1)
  | _, 0, u, v, w, a, b, _, h1 => by
    have hxlen : (u ++ [a, compBit a] ++ v ++ [b] ++ w).length =
        (u ++ [compBit a] ++ v ++ [b, compBit b] ++ w).length := by simp; omega
    have hx3 : 3 ≤ (u ++ [a, compBit a] ++ v ++ [b] ++ w).length := by simp; omega
    rw [bound_two_eq hx3]
    exact (lem_basecase2 hx3 rfl hxlen.symm h1).2
  | m, s + 1, u, v, w, a, b, hm, h1 => by
    rcases u with _ | ⟨c, u'⟩
    · rcases List.eq_nil_or_concat w with rfl | ⟨w', c, rfl⟩
      · simpa using lem_basecase1_of_card_eq_one (by simp : 3 ≤ ([a, compBit a] ++ v ++ [b]).length)
          (by omega : 2 ≤ s + 3) a b v (by simp) (by simpa using h1)
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by
          simp only [List.length_nil, List.concat_eq_append, List.length_append,
            List.length_cons] at hm; omega : m ≠ 0)
        let x' := [a, compBit a] ++ v ++ [b] ++ w'
        let y' := [compBit a] ++ v ++ [b, compBit b] ++ w'
        have hx_eq : ([] ++ [a, compBit a] ++ v ++ [b] ++ w'.concat c) = x' ++ [c] := by
          simp [x', List.concat_eq_append, List.append_assoc]
        have hy_eq : ([] ++ [compBit a] ++ v ++ [b, compBit b] ++ w'.concat c) = y' ++ [c] := by
          simp [y', List.concat_eq_append, List.append_assoc]
        have hx'_len : x'.length = y'.length := by simp [x', y']; omega
        have hx'_ne : x' ≠ y' := fun heq ↦ by
          have h0 := congrArg (·[0]?) heq; simp [x', y', ne_compBit a] at h0
        have h1' : (List.insertionBall x' 1 ∩ List.insertionBall y' 1).card = 1 := by
          rwa [hx_eq, hy_eq, inter_insertionBall_one_append_right [c] hx'_len hx'_ne,
            Finset.card_image_of_injective _ fun _ _ h ↦ List.append_cancel_right h] at h1
        simp only [List.length_nil, Nat.zero_add] at hm
        have ih_t := thm_tinsertion_aux m' s [] v (w'.concat c) a b
          (by simp only [List.length_nil, Nat.zero_add]; omega) h1
        have ih_w := thm_tinsertion_aux m' (s + 1) [] v w' a b
          (by simp only [List.length_nil, Nat.zero_add]
              simp only [List.concat_eq_append, List.length_append, List.length_cons,
                List.length_nil] at hm
              omega) h1'
        have hstep := card_inter_insertionBall_snoc_le x' y' c (s + 2)
        have hlen : ([] ++ [a, compBit a] ++ v ++ [b] ++ w'.concat c).length = x'.length + 1 := by
          rw [hx_eq, List.length_append, List.length_singleton]
        rw [← hx_eq, ← hy_eq, show s + 2 + 1 = s + 1 + 2 by omega] at hstep
        rw [hlen] at ih_t ⊢
        exact tinsertion_step_comb (by simp [x']; omega) hstep ih_t ih_w
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by
        simp only [List.length_cons] at hm; omega : m ≠ 0)
      let x' := u' ++ [a, compBit a] ++ v ++ [b] ++ w
      let y' := u' ++ [compBit a] ++ v ++ [b, compBit b] ++ w
      have hx_eq : ((c :: u') ++ [a, compBit a] ++ v ++ [b] ++ w) = c :: x' := by
        simp [x', List.append_assoc]
      have hy_eq : ((c :: u') ++ [compBit a] ++ v ++ [b, compBit b] ++ w) = c :: y' := by
        simp [y', List.append_assoc]
      have hx'_len : x'.length = y'.length := by simp [x', y']; omega
      have hx'_ne : x' ≠ y' := fun heq ↦ by
        have h0 := congrArg (·[u'.length]?) heq
        have hx0 : x'[u'.length]? = some a := by
          simp only [x', List.append_assoc]
          rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        have hy0 : y'[u'.length]? = some (compBit a) := by
          simp only [y', List.append_assoc]
          rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        rw [hx0, hy0] at h0; exact ne_compBit a (Option.some.inj h0)
      have h1' : (List.insertionBall x' 1 ∩ List.insertionBall y' 1).card = 1 := by
        rwa [hx_eq, hy_eq, show c :: x' = [c] ++ x' from rfl, show c :: y' = [c] ++ y' from rfl,
          inter_insertionBall_one_append_left [c] hx'_len hx'_ne,
          Finset.card_image_of_injective _ (List.append_right_injective [c])] at h1
      have ih_t := thm_tinsertion_aux m' s (c :: u') v w a b
        (by simp only [List.length_cons] at hm ⊢; omega) h1
      have ih_u := thm_tinsertion_aux m' (s + 1) u' v w a b
        (by simp only [List.length_cons] at hm ⊢; omega) h1'
      have hstep := card_inter_insertionBall_cons_le c x' y' (s + 2)
      have hlen : ((c :: u') ++ [a, compBit a] ++ v ++ [b] ++ w).length = x'.length + 1 := by
        rw [hx_eq, List.length_cons]
      rw [← hx_eq, ← hy_eq, show s + 2 + 1 = s + 1 + 2 by omega] at hstep
      rw [hlen] at ih_t ⊢
      exact tinsertion_step_comb (by simp [x']; omega) hstep ih_t ih_u

/-- General `t`-insertion two-ball intersection bound: for `3 ≤ n`, `2 ≤ t`, and binary words
`x, y ∈ Σ₂ⁿ` satisfying `|I₁(x) ∩ I₁(y)| = 1`,
`|I_t(x) ∩ I_t(y)| ≤ I₂(n + 1, t - 1) + N₂⁺(n - 1, t - 1)`. -/
theorem thm_tinsertion {n t : ℕ} (_hn : 3 ≤ n) (ht : 2 ≤ t) {x y : List (ZMod 2)}
    (hx : x.length = n) (hy : y.length = n)
    (h1 : (List.insertionBall x 1 ∩ List.insertionBall y 1).card = 1) :
    (List.insertionBall x t ∩ List.insertionBall y t).card ≤
      ballCardFormula (n + 1) (t - 1) + List.insertionBallInterMax (ZMod 2) (n - 1) (t - 1) := by
  have ⟨s, hs⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
  subst hs
  have hB : TypeBConfusable x y := lem_typB hx hy h1
  rw [typeBConfusable_def] at hB
  rcases hB with ⟨_, _, _, u, v, w, a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have haux := thm_tinsertion_aux (s + (u.length + w.length)) s u v w a b le_rfl h1
    rwa [hx] at haux
  · rw [Finset.inter_comm] at h1 ⊢
    have haux := thm_tinsertion_aux (s + (u.length + w.length)) s u v w a b le_rfl h1
    rwa [hy] at haux

/-! ### 4. Asymptotic leading term and `(n, 2; B^{I(1)})`-code corollary -/

/-- Binomial-sum expansion of `I₂(n + 1, t - 1) + N₂⁺(n - 1, t - 1)` for `2 ≤ n`, `2 ≤ t`. -/
theorem tinsertion_bound_eq_sum {n t : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t) :
    ballCardFormula (n + 1) (t - 1) + List.insertionBallInterMax (ZMod 2) (n - 1) (t - 1) =
      (∑ i ∈ Finset.range t, (n + t).choose i) +
        2 * ∑ i ∈ Finset.range (t - 1), (n + t - 3).choose i := by
  have hcard2 : Fintype.card (ZMod 2) = 2 := by simp
  rw [ballCardFormula_def,
    List.insertionBallInterMax_eq_two_mul_card_insertionBall hcard2 (by omega) (by omega),
    show t - 1 + 1 = t by omega, show n + 1 + (t - 1) = n + t by omega,
    show n - 1 + (t - 1) - 1 = n + t - 3 by omega]

private lemma add_pow_le_real (n t : ℕ) :
    ∀ s : ℕ, 1 ≤ s →
      ((n + t : ℝ)) ^ s ≤ (n : ℝ) ^ s + (t : ℝ) * (s : ℝ) * ((n + t : ℝ)) ^ (s - 1)
  | 0, hs => by omega
  | 1, _ => by simp
  | s + 2, _ => by
    have ih := add_pow_le_real n t (s + 1) (by omega)
    simp only [Nat.add_sub_cancel] at ih
    have hmul : (n : ℝ) * ((n + t : ℝ)) ^ s ≤ ((n + t : ℝ)) ^ (s + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right n t) (by positivity)
    calc ((n + t : ℝ)) ^ (s + 2)
        = (n : ℝ) * ((n + t : ℝ)) ^ (s + 1) + (t : ℝ) * ((n + t : ℝ)) ^ (s + 1) := by
          rw [pow_succ']; ring
      _ ≤ (n : ℝ) * ((n : ℝ) ^ (s + 1) + (t : ℝ) * ((s + 1 : ℕ) : ℝ) * ((n + t : ℝ)) ^ s) +
            (t : ℝ) * ((n + t : ℝ)) ^ (s + 1) := by gcongr
      _ ≤ (n : ℝ) ^ (s + 2) + (t : ℝ) * ((s + 2 : ℕ) : ℝ) * ((n + t : ℝ)) ^ (s + 1) := by
          have hpow : (n : ℝ) * (n : ℝ) ^ (s + 1) = (n : ℝ) ^ (s + 2) := by ring
          have hstep : (t : ℝ) * ((s + 1 : ℕ) : ℝ) * ((n : ℝ) * ((n + t : ℝ)) ^ s) ≤
              (t : ℝ) * ((s + 1 : ℕ) : ℝ) * ((n + t : ℝ)) ^ (s + 1) := by gcongr
          push_cast at hstep ⊢; linarith

private lemma choose_le_asymptotic_term {m n t i k : ℕ} (hn : 1 ≤ n) (hm : m ≤ n + t)
    (hik : i ≤ k) : ((m.choose i : ℕ) : ℝ) ≤ (1 + (t : ℝ)) ^ k * (n : ℝ) ^ k := by
  have hcm : ((m.choose i : ℕ) : ℝ) ≤ ((n + t : ℝ)) ^ i := by
    exact_mod_cast (Nat.choose_le_choose i hm).trans (Nat.choose_le_pow (n + t) i)
  have hle_pow : ((n + t : ℝ)) ^ i ≤ ((n + t : ℝ)) ^ k :=
    pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n + t)) hik
  have hnt_n : (n + t : ℝ) ≤ (1 + (t : ℝ)) * (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [show (0 : ℝ) ≤ (t : ℝ) by positivity]
  have hpow_n : ((n + t : ℝ)) ^ k ≤ (1 + (t : ℝ)) ^ k * (n : ℝ) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hnt_n k
  exact hcm.trans (hle_pow.trans hpow_n)

private lemma sum_choose_le_asymptotic {m n t s : ℕ} (hn : 1 ≤ n) (hm : m ≤ n + t) :
    ∑ i ∈ Finset.range (s + 1), ((m.choose i : ℕ) : ℝ) ≤
      ((s + 1 : ℕ) : ℝ) * (1 + (t : ℝ)) ^ s * (n : ℝ) ^ s := by
  calc ∑ i ∈ Finset.range (s + 1), ((m.choose i : ℕ) : ℝ)
      ≤ ∑ _i ∈ Finset.range (s + 1), (1 + (t : ℝ)) ^ s * (n : ℝ) ^ s :=
        Finset.sum_le_sum fun i hi ↦
          choose_le_asymptotic_term hn hm (by rw [Finset.mem_range] at hi; omega)
    _ = ((s + 1 : ℕ) : ℝ) * (1 + (t : ℝ)) ^ s * (n : ℝ) ^ s := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Explicit asymptotic sandwich `n^{t-1}/(t-1)! ≤ I₂(n+1, t-1) + N₂⁺(n-1, t-1) ≤
n^{t-1}/(t-1)! + O_t(n^{t-2})` for `3 ≤ n` and `2 ≤ t`. -/
theorem tinsertion_bound_asymptotic {n t : ℕ} (hn : 3 ≤ n) (ht : 2 ≤ t) :
    (n : ℝ) ^ (t - 1) / ((t - 1).factorial : ℝ) ≤
        (ballCardFormula (n + 1) (t - 1) +
          List.insertionBallInterMax (ZMod 2) (n - 1) (t - 1) : ℝ) ∧
      (ballCardFormula (n + 1) (t - 1) +
          List.insertionBallInterMax (ZMod 2) (n - 1) (t - 1) : ℝ) ≤
        (n : ℝ) ^ (t - 1) / ((t - 1).factorial : ℝ) +
          ((t + 3 * (t - 1) : ℕ) : ℝ) * (1 + (t : ℝ)) ^ (t - 2) * (n : ℝ) ^ (t - 2) := by
  have ⟨s, hs⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
  subst hs
  have hsum := tinsertion_bound_eq_sum (by omega : 2 ≤ n) ht
  change (n : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ) ≤ _ ∧
    _ ≤ (n : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ) +
      ((s + 2 + 3 * (s + 1) : ℕ) : ℝ) * (1 + ((s + 2 : ℕ) : ℝ)) ^ s * (n : ℝ) ^ s
  have hcast : (ballCardFormula (n + 1) (s + 1) +
        List.insertionBallInterMax (ZMod 2) (n - 1) (s + 1) : ℝ) =
      ((n + (s + 2)).choose (s + 1) : ℝ) +
        (∑ i ∈ Finset.range (s + 1), ((n + (s + 2)).choose i : ℝ)) +
        2 * ∑ i ∈ Finset.range (s + 1), ((n + (s + 2) - 3).choose i : ℝ) := by
    rw [show s + 2 - 1 = s + 1 from rfl] at hsum
    rw [← Nat.cast_add, hsum, Finset.sum_range_succ]
    push_cast; ring
  have hfac_pos : (0 : ℝ) < ((s + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hlow : (n : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ) ≤
      ((n + (s + 2)).choose (s + 1) : ℝ) := by
    have hlow_nat : n ^ (s + 1) ≤ (s + 1).factorial * (n + (s + 2)).choose (s + 1) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
      calc n ^ (s + 1) = ∏ _k ∈ Finset.range (s + 1), n := by simp
        _ ≤ ∏ k ∈ Finset.range (s + 1), (n + (s + 2) - k) :=
            Finset.prod_le_prod fun k hk ↦ by rw [Finset.mem_range] at hk; omega
    rw [div_le_iff₀ hfac_pos]; exact_mod_cast (by simpa [mul_comm] using hlow_nat)
  have hrem_nonneg : 0 ≤ (∑ i ∈ Finset.range (s + 1), ((n + (s + 2)).choose i : ℝ)) +
      2 * ∑ i ∈ Finset.range (s + 1), ((n + (s + 2) - 3).choose i : ℝ) := by positivity
  have hnt_n : ((n + ((s + 2 : ℕ) : ℝ))) ^ s ≤ (1 + ((s + 2 : ℕ) : ℝ)) ^ s * (n : ℝ) ^ s := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have h1 : (n + ((s + 2 : ℕ) : ℝ)) ≤ (1 + ((s + 2 : ℕ) : ℝ)) * (n : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ ((s + 2 : ℕ) : ℝ) by positivity]
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 s
  have htop : ((n + (s + 2)).choose (s + 1) : ℝ) ≤
      (n : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ) +
        ((s + 2 : ℕ) : ℝ) * (1 + ((s + 2 : ℕ) : ℝ)) ^ s * (n : ℝ) ^ s := by
    have h0 : ((n + (s + 2)).choose (s + 1) : ℝ) * ((s + 1).factorial : ℝ) ≤
        ((n + ((s + 2 : ℕ) : ℝ))) ^ (s + 1) := by
      rw [mul_comm]; exact_mod_cast (by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow (n + (s + 2)) (s + 1))
    have hpow : ((n + ((s + 2 : ℕ) : ℝ))) ^ (s + 1) ≤
        (n : ℝ) ^ (s + 1) + ((s + 2 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) *
          ((n + ((s + 2 : ℕ) : ℝ))) ^ s := by
      simpa using add_pow_le_real n (s + 2) (s + 1) (by omega)
    have hpow2 : ((n + ((s + 2 : ℕ) : ℝ))) ^ (s + 1) ≤
        (n : ℝ) ^ (s + 1) + ((s + 2 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) *
          ((1 + ((s + 2 : ℕ) : ℝ)) ^ s * (n : ℝ) ^ s) :=
      hpow.trans (by gcongr)
    have hdiv : ((n + (s + 2)).choose (s + 1) : ℝ) ≤
        ((n : ℝ) ^ (s + 1) + ((s + 2 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) *
          ((1 + ((s + 2 : ℕ) : ℝ)) ^ s * (n : ℝ) ^ s)) / ((s + 1).factorial : ℝ) :=
      (le_div_iff₀ hfac_pos).mpr (h0.trans hpow2)
    have hfac_div : ((s + 1 : ℕ) : ℝ) / ((s + 1).factorial : ℝ) ≤ 1 := by
      rw [div_le_one hfac_pos]; exact_mod_cast Nat.self_le_factorial (s + 1)
    have h2 : ((s + 2 : ℕ) : ℝ) * (((s + 1 : ℕ) : ℝ) / ((s + 1).factorial : ℝ)) *
        ((1 + ((s + 2 : ℕ) : ℝ)) ^ s * (n : ℝ) ^ s) ≤
        ((s + 2 : ℕ) : ℝ) * 1 * ((1 + ((s + 2 : ℕ) : ℝ)) ^ s * (n : ℝ) ^ s) := by gcongr
    push_cast at hdiv h2 ⊢
    linarith [show ((n : ℝ) ^ (s + 1) + ((s : ℝ) + 2) * ((s : ℝ) + 1) *
        ((1 + ((s : ℝ) + 2)) ^ s * (n : ℝ) ^ s)) / ((s + 1).factorial : ℝ) =
      (n : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ) + ((s : ℝ) + 2) *
        (((s : ℝ) + 1) / ((s + 1).factorial : ℝ)) *
        ((1 + ((s : ℝ) + 2)) ^ s * (n : ℝ) ^ s) by ring]
  have hsum1 := sum_choose_le_asymptotic (by omega) (le_rfl : n + (s + 2) ≤ n + (s + 2)) (s := s)
  have hsum2 := sum_choose_le_asymptotic (by omega) (by omega : n + (s + 2) - 3 ≤ n + (s + 2))
    (s := s)
  refine ⟨by rw [show s + 2 - 1 = s + 1 from rfl, hcast]; linarith, ?_⟩
  rw [show s + 2 - 1 = s + 1 from rfl, hcast]
  have hcoeff : ((s + 2 + 3 * (s + 1) : ℕ) : ℝ) * (1 + ((s + 2 : ℕ) : ℝ)) ^ s * (n : ℝ) ^ s =
      ((s + 2 : ℕ) : ℝ) * (1 + ((s + 2 : ℕ) : ℝ)) ^ s * (n : ℝ) ^ s +
        3 * (((s + 1 : ℕ) : ℝ) * (1 + ((s + 2 : ℕ) : ℝ)) ^ s * (n : ℝ) ^ s) := by
    push_cast; ring
  push_cast at htop hsum1 hsum2 hcoeff ⊢
  linarith

/-- Explicit constant coefficient in the `O_t(n^{t-2})` upper bound on
`List.insertionBallInterDistMax (ZMod 2) n t 2`. -/
def distTwoBoundCoeff (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 2 t, ∑ i ∈ Finset.range (t - j + 1),
    (2 * j).choose j * (t + j - i).choose (2 * j)

/-- Definitional expansion of `distTwoBoundCoeff`. -/
theorem distTwoBoundCoeff_def (t : ℕ) :
    distTwoBoundCoeff t =
      ∑ j ∈ Finset.Icc 2 t, ∑ i ∈ Finset.range (t - j + 1),
        (2 * j).choose j * (t + j - i).choose (2 * j) := by rfl

/-- Upper bound on `N₂(n, t, 2)` obtained by dropping alternating signs from its exact formula. -/
theorem insertionBallInterDistMax_two_le_sum {n t : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t) :
    List.insertionBallInterDistMax (ZMod 2) n t 2 ≤
      ∑ j ∈ Finset.Icc 2 t, ∑ i ∈ Finset.range (t - j + 1),
        (2 * j).choose j * (t + j - i).choose (2 * j) * (n + t).choose i := by
  refine Int.ofNat_le.mp ?_
  rw [insertionBallInterDistMax_eq_formula hn ht]; push_cast
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  have hpow : (-1 : ℤ) ^ (t + j - i) ≤ 1 := by
    rcases neg_one_pow_eq_or ℤ (t + j - i) with h | h <;> simp [h]
  exact mul_le_of_le_one_right (by positivity) hpow

/-- Explicit `O_t(n^{t-2})` upper bound on `N₂(n, t, 2)` for `2 ≤ n` and `2 ≤ t`. -/
theorem insertionBallInterDistMax_two_asymptotic {n t : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t) :
    (List.insertionBallInterDistMax (ZMod 2) n t 2 : ℝ) ≤
      (distTwoBoundCoeff t : ℝ) * (1 + (t : ℝ)) ^ (t - 2) * (n : ℝ) ^ (t - 2) := by
  have hle_r : (List.insertionBallInterDistMax (ZMod 2) n t 2 : ℝ) ≤
      ∑ j ∈ Finset.Icc 2 t, ∑ i ∈ Finset.range (t - j + 1),
        (((2 * j).choose j * (t + j - i).choose (2 * j) : ℕ) : ℝ) *
          ((n + t).choose i : ℝ) := by
    simpa [Nat.cast_sum, Nat.cast_mul] using
      (by exact_mod_cast insertionBallInterDistMax_two_le_sum hn ht :
        (List.insertionBallInterDistMax (ZMod 2) n t 2 : ℝ) ≤ _)
  refine hle_r.trans ?_
  calc ∑ j ∈ Finset.Icc 2 t, ∑ i ∈ Finset.range (t - j + 1),
        (((2 * j).choose j * (t + j - i).choose (2 * j) : ℕ) : ℝ) * ((n + t).choose i : ℝ)
      ≤ ∑ j ∈ Finset.Icc 2 t, ∑ i ∈ Finset.range (t - j + 1),
          (((2 * j).choose j * (t + j - i).choose (2 * j) : ℕ) : ℝ) *
            ((1 + (t : ℝ)) ^ (t - 2) * (n : ℝ) ^ (t - 2)) :=
        Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun i hi ↦ by
          rw [Finset.mem_Icc] at hj; rw [Finset.mem_range] at hi
          gcongr; exact choose_le_asymptotic_term (by omega) le_rfl (by omega)
    _ = (distTwoBoundCoeff t : ℝ) * (1 + (t : ℝ)) ^ (t - 2) * (n : ℝ) ^ (t - 2) := by
        rw [distTwoBoundCoeff_def]; simp only [← Finset.sum_mul, Nat.cast_sum]; ring

/-- Read coverage under `t` insertions for any binary `(n, 2; B^{I(1)})`-reconstruction code
when `3 ≤ n` and `2 ≤ t`. -/
theorem readCoverage_le_of_two_reads_one {n t : ℕ} (hn : 3 ≤ n) (ht : 2 ≤ t)
    {C : Set (Fin n → ZMod 2)} (hC : Set.IsInsertionReconstructionCode C 1 2) :
    Set.readCoverage C t ≤
      max (ballCardFormula (n + 1) (t - 1) + List.insertionBallInterMax (ZMod 2) (n - 1) (t - 1))
        (List.insertionBallInterDistMax (ZMod 2) n t 2) := by
  rw [Set.readCoverage_le_iff]
  intro x hx y hy hne
  rcases Nat.lt_succ_iff_lt_or_eq.mp
      ((Set.isInsertionReconstructionCode_iff_forall.mp hC).2 x hx y hy hne) with h0 | h1
  · have hnot : ¬ (List.insertionBall (List.ofFn x) 1 ∩
        List.insertionBall (List.ofFn y) 1).Nonempty := by
      rw [Finset.not_nonempty_iff_eq_empty, ← Finset.card_eq_zero]; exact Nat.lt_one_iff.mp h0
    rw [List.inter_insertionBall_nonempty_iff
      (List.length_ofFn.trans List.length_ofFn.symm) 1] at hnot
    exact (List.card_inter_insertionBall_le_insertionBallInterDistMax List.length_ofFn
      List.length_ofFn (by omega) t).trans (le_max_right _ _)
  · exact (thm_tinsertion hn ht List.length_ofFn List.length_ofFn h1).trans (le_max_left _ _)

/-- Any binary `(n, 2; B^{I(1)})`-insertion reconstruction code reconstructs from `N` reads under
`t` insertions whenever `N > n^{t-1}/(t-1)! + O_t(n^{t-2})` (`3 ≤ n`, `2 ≤ t`). -/
theorem isInsertionReconstructionCode_of_two_reads_one {n t N : ℕ} (hn : 3 ≤ n) (ht : 2 ≤ t)
    {C : Set (Fin n → ZMod 2)} (hC : Set.IsInsertionReconstructionCode C 1 2)
    (hN : (n : ℝ) ^ (t - 1) / ((t - 1).factorial : ℝ) +
        ((t + 3 * (t - 1) + distTwoBoundCoeff t : ℕ) : ℝ) *
          (1 + (t : ℝ)) ^ (t - 2) * (n : ℝ) ^ (t - 2) < (N : ℝ)) :
    Set.IsInsertionReconstructionCode C t N := by
  rw [Set.isInsertionReconstructionCode_def]
  have h1 := (tinsertion_bound_asymptotic hn ht).2
  have h2 := insertionBallInterDistMax_two_asymptotic (by omega : 2 ≤ n) ht
  have hle1 : ((t + 3 * (t - 1) : ℕ) : ℝ) ≤ ((t + 3 * (t - 1) + distTwoBoundCoeff t : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right _ _
  have hle2 : (distTwoBoundCoeff t : ℝ) ≤ ((t + 3 * (t - 1) + distTwoBoundCoeff t : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left _ _
  have hfac_pos : (0 : ℝ) ≤ (n : ℝ) ^ (t - 1) / ((t - 1).factorial : ℝ) := by positivity
  have hmax : (Set.readCoverage C t : ℝ) ≤
      max ((ballCardFormula (n + 1) (t - 1) +
          List.insertionBallInterMax (ZMod 2) (n - 1) (t - 1) : ℕ) : ℝ)
        ((List.insertionBallInterDistMax (ZMod 2) n t 2 : ℕ) : ℝ) := by
    exact_mod_cast readCoverage_le_of_two_reads_one hn ht hC
  have hrc : (Set.readCoverage C t : ℝ) ≤ (n : ℝ) ^ (t - 1) / ((t - 1).factorial : ℝ) +
      ((t + 3 * (t - 1) + distTwoBoundCoeff t : ℕ) : ℝ) *
        (1 + (t : ℝ)) ^ (t - 2) * (n : ℝ) ^ (t - 2) := by
    refine hmax.trans (max_le ?_ ?_)
    · have hadd1 : ((t + 3 * (t - 1) : ℕ) : ℝ) * (1 + (t : ℝ)) ^ (t - 2) * (n : ℝ) ^ (t - 2) ≤
          ((t + 3 * (t - 1) + distTwoBoundCoeff t : ℕ) : ℝ) *
            (1 + (t : ℝ)) ^ (t - 2) * (n : ℝ) ^ (t - 2) := by gcongr
      push_cast at h1 hadd1 ⊢; linarith
    · have hadd2 : (distTwoBoundCoeff t : ℝ) * (1 + (t : ℝ)) ^ (t - 2) * (n : ℝ) ^ (t - 2) ≤
          ((t + 3 * (t - 1) + distTwoBoundCoeff t : ℕ) : ℝ) *
            (1 + (t : ℝ)) ^ (t - 2) * (n : ℝ) ^ (t - 2) := by gcongr
      push_cast at h2 hadd2 ⊢; linarith
  exact Nat.cast_lt.mp (hrc.trans_lt hN)

/-- Specialization to the Cai–Kiah–Nguyen–Wang `(n, 2; B^{I(1)})`-insertion reconstruction code:
it is also an `(n, N; B^{I(t)})`-insertion reconstruction code for
`N > n^{t-1}/(t-1)! + O_t(n^{t-2})` (`3 ≤ n`, `2 ≤ t`). -/
theorem caiCode_isInsertionReconstructionCode_t {n t P N : ℕ} (hn : 3 ≤ n) (ht : 2 ≤ t)
    (c : ZMod (1 + P)) (d : ZMod 2)
    (hN : (n : ℝ) ^ (t - 1) / ((t - 1).factorial : ℝ) +
        ((t + 3 * (t - 1) + distTwoBoundCoeff t : ℕ) : ℝ) *
          (1 + (t : ℝ)) ^ (t - 2) * (n : ℝ) ^ (t - 2) < (N : ℝ)) :
    Set.IsInsertionReconstructionCode
      (@Set.caiInsertionReconstructionCode (ZMod 2) bitLinearOrder _ n P c d) t N := by
  refine isInsertionReconstructionCode_of_two_reads_one hn ht ?_ hN
  convert @Set.isInsertionReconstructionCode_caiInsertionReconstructionCode (ZMod 2)
    bitLinearOrder _ (by simp) n P c d

end Papers.arxiv_2302_09798
