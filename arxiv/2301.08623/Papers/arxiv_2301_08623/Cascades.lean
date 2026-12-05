module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karma Dajani, Slade Sanderson, "Ergodic
   properties of a parameterised family of symmetric golden maps: the matching phenomenon
   revisited", arXiv:2301.08623, https://arxiv.org/abs/2301.08623. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08623.WordDefs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cascades of Matching Intervals and Word-Frequency Algebra

This module formalizes Subsection 2.3 and the combinatorial word algebra of Subsections 3.2–3.3 of
Dajani and Sanderson (arXiv:2301.08623): the block representation of `ψ(d)` and `φ(ψ(d))`,
Proposition 2.19 (`cascades_preserve_prop_M`), iterated cascades (`psiWord_iterate_mem`,
`alphaMinus_psiWord_antitone`), the word part of Lemma 3.3 (`nCount_psiWord`) and the block count
formula (`nCount_blockWord`), positivity and block valuation of `Ξ(d)` (`wordVal_XiWord_pos`,
`wordVal_XiWord_blockWord`), Equation (18) (`KConst_blockWord_eq`), Equations (19)–(23)
(`wordVal_repeat_0c` through `wordVal_repeat_0c00`), and the algebraic identities of Example 3.1
(`example_freq_1001`, `example_freq_1010`).
-/

@[expose] public section

namespace Papers.arxiv_2301_08623

/-! ### Local API equations and list, block, valuation, and lexicographical helpers -/

private lemma wBlock_vals : wBlock 0 = [0, 0] ∧ wBlock 1 = [0, 0, 1] ∧ wBlock 2 = [0, 1] :=
  ⟨rfl, rfl, rfl⟩
private lemma dualBlock_vals : dualBlock 0 = 2 ∧ dualBlock 1 = 1 ∧ dualBlock 2 = 0 :=
  ⟨rfl, rfl, rfl⟩
private lemma blockEndDigit_vals :
    blockEndDigit 0 = 1 ∧ blockEndDigit 1 = 0 ∧ blockEndDigit 2 = 0 := ⟨rfl, rfl, rfl⟩
private lemma xiBlock_vals : xiBlock 0 = [0, 2] ∧ xiBlock 1 = [0, 3, 0] ∧ xiBlock 2 = [0, 2] :=
  ⟨rfl, rfl, rfl⟩
private lemma padZero_apply (w : List ℤ) (k : ℕ) : padZero w k = w.getD k 0 := rfl
private lemma shift_apply (k : ℕ) (s : ℕ → ℤ) (n : ℕ) : shift k s n = s (n + k) := rfl
private lemma XiWord_one_zero : XiWord [1, 0] = [1, 0, 1] := rfl
private lemma XiWord_blockWord {bs : List (Fin 3)} (hbs : ValidBlocks bs) :
    XiWord (blockWord bs) = [1] ++ bs.flatMap xiBlock ++ [0, 1] := by
  change (if blockWord bs = [1, 0] then _ else _) = _
  rw [ite_eq_right (blockWord_ne_one_zero hbs.1), parseBlocks_blockWord hbs]

private lemma getLastD_eq_getLast {α : Type*} {l : List α} (hne : l ≠ []) (a : α) :
    l.getLastD a = l.getLast hne := by cases l with | nil => exact absurd rfl hne | cons _ _ => rfl
private lemma getD_of_lt {α : Type*} (l : List α) {i : ℕ} (a : α) (h : i < l.length) :
    l.getD i a = l[i]'h := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
private lemma getD_append_left {α : Type*} (u v : List α) {i : ℕ} (a : α) (h : i < u.length) :
    (u ++ v).getD i a = u.getD i a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
private lemma getD_append_right {α : Type*} (u v : List α) {i : ℕ} (a : α) (h : u.length ≤ i) :
    (u ++ v).getD i a = v.getD (i - u.length) a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]
private lemma getD_drop {α : Type*} (l : List α) (k i : ℕ) (a : α) :
    (l.drop k).getD i a = l.getD (k + i) a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
private lemma getD_take {α : Type*} (l : List α) {k i : ℕ} (a : α) (h : i < k) :
    (l.take k).getD i a = l.getD i a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]
private lemma getD_dropLast {α : Type*} (l : List α) {i : ℕ} (a : α) (h : i < l.length - 1) :
    l.dropLast.getD i a = l.getD i a := by rw [List.dropLast_eq_take]; exact getD_take l a h
private lemma getD_map_of_lt {α β : Type*} (f : α → β) (l : List α) {i : ℕ} (a : α) (b : β)
    (h : i < l.length) : (l.map f).getD i b = f (l.getD i a) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
private lemma flatMap_dual_eq (bs : List (Fin 3)) :
    bs.flatMap (fun i => wBlock (dualBlock i)) = (bs.map dualBlock).flatMap wBlock := by
  rw [List.flatMap_map]
private lemma validBlocks_last_zero_or_two {bs : List (Fin 3)} (hbs : ValidBlocks bs) :
    bs.getLast hbs.1 = 0 ∨ bs.getLast hbs.1 = 2 := by
  have h := hbs.2.1; generalize bs.getLast hbs.1 = b at h ⊢; fin_cases b <;> simp_all
private lemma validBlocks_head_eq_two {bs : List (Fin 3)} (hbs : ValidBlocks bs)
    (hne0 : bs ≠ [0]) : bs.head hbs.1 = 2 := by
  rcases hbs with ⟨hne, hlast, hhead⟩
  rcases bs with _ | ⟨b, _ | ⟨b', bs'⟩⟩
  · exact absurd rfl hne
  · simp only [List.getLast_singleton] at hlast
    fin_cases b <;> first | exact absurd rfl hne0 | exact absurd rfl hlast | rfl
  · exact hhead (by simp)
private lemma validBlocks_length_ge_two_of_last_zero {bs : List (Fin 3)} (hbs : ValidBlocks bs)
    (hne0 : bs ≠ [0]) (hlast0 : bs.getLast hbs.1 = 0) : 2 ≤ bs.length := by
  rcases bs with _ | ⟨b, _ | ⟨b', bs'⟩⟩
  · exact absurd rfl hbs.1
  · simp only [List.getLast_singleton] at hlast0; exact absurd (by rw [hlast0]) hne0
  · simp
private lemma blockWord_getLastD {bs : List (Fin 3)} (hne : bs ≠ []) :
    (blockWord bs).getLastD 0 = blockEndDigit (bs.getLast hne) := by
  rw [blockWord_def, getLastD_eq_getLast (by simp), List.getLast_append_singleton,
    getLastD_eq_getLast hne]
private lemma dualBlock_flatMap_length (bs : List (Fin 3)) :
    ((bs.map dualBlock).flatMap wBlock).length = (bs.flatMap wBlock).length := by
  simp only [List.length_flatMap, List.map_map]; congr 1
  exact List.map_congr_left fun i _ => wBlock_length_dual i

private lemma flatMap_wBlock_val_sum (bs : List (Fin 3)) :
    wordVal (bs.flatMap wBlock) + wordVal ((bs.map dualBlock).flatMap wBlock) =
      1 / β - 1 / β ^ ((bs.flatMap wBlock).length + 1) := by
  induction bs with
  | nil => simp [wordVal_nil]
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.map_cons, wordVal_append, List.length_append,
      wBlock_length_dual]
    have hβ : β ≠ 0 := β_ne_zero
    have hstep : wordVal (wBlock b) + wordVal (wBlock (dualBlock b)) =
        1 / β - 1 / β ^ ((wBlock b).length + 1) := by
      fin_cases b <;> simp [wBlock_vals, dualBlock_vals, wordVal_def, Finset.sum_range_succ] <;>
        field_simp <;> nlinarith [β_sq, β_cube]
    rw [show _ + 1 / β ^ (wBlock b).length * wordVal (bs.flatMap wBlock) +
        (wordVal (wBlock (dualBlock b)) +
          1 / β ^ (wBlock b).length * wordVal ((bs.map dualBlock).flatMap wBlock)) =
        (wordVal (wBlock b) + wordVal (wBlock (dualBlock b))) + 1 / β ^ (wBlock b).length *
          (wordVal (bs.flatMap wBlock) + wordVal ((bs.map dualBlock).flatMap wBlock)) by ring,
      hstep, ih, show (wBlock b).length + (bs.flatMap wBlock).length + 1 =
        (wBlock b).length + ((bs.flatMap wBlock).length + 1) by omega, pow_add, pow_succ]
    field_simp; ring

private lemma wordVal_prefix_sum (bs : List (Fin 3)) :
    wordVal ([1] ++ bs.flatMap wBlock) + wordVal ([0] ++ (bs.map dualBlock).flatMap wBlock) =
      1 - 1 / β ^ ((bs.flatMap wBlock).length + 2) := by
  have hβ : β ≠ 0 := β_ne_zero
  rw [wordVal_append, wordVal_append, wordVal_singleton, wordVal_singleton]
  simp only [List.length_singleton, pow_one, Int.cast_one, Int.cast_zero, zero_div, zero_add]
  have h1 := congrArg (1 / β * ·) (flatMap_wBlock_val_sum bs)
  rw [mul_add, mul_sub, show 1 / β * (1 / β) = 1 / β ^ 2 by ring,
    show 1 / β * (1 / β ^ ((bs.flatMap wBlock).length + 1)) =
      1 / β ^ ((bs.flatMap wBlock).length + 2) by rw [pow_succ]; field_simp; ring] at h1
  linarith [inv_β_add_inv_β_sq]

private lemma wordVal_blockWord_sub_phi (bs : List (Fin 3)) (hbs : ValidBlocks bs) :
    wordVal (blockWord bs) - wordVal (phiWord (blockWord bs)) = 1 := by
  rw [phiWord_blockWord hbs, phiBlocks_def, wordVal_negWord, sub_neg_eq_add, flatMap_dual_eq,
    blockWord_def, wordVal_append ([1] ++ _), wordVal_append ([0] ++ _), wordVal_singleton,
    wordVal_singleton]
  have hend : blockEndDigit (bs.getLastD 0) + blockEndDigit (dualBlock (bs.getLastD 0)) = 1 := by
    rw [getLastD_eq_getLast hbs.1 0]
    rcases validBlocks_last_zero_or_two hbs with h | h <;>
      simp [h, dualBlock_vals, blockEndDigit_vals]
  have hlen0 : (([0] : List ℤ) ++ (bs.map dualBlock).flatMap wBlock).length =
      (bs.flatMap wBlock).length + 1 := by
    rw [List.length_append, List.length_singleton, dualBlock_flatMap_length]; omega
  rw [hlen0, show (([1] : List ℤ) ++ bs.flatMap wBlock).length = (bs.flatMap wBlock).length + 1
    by simp]
  have hsum := wordVal_prefix_sum bs; have hβ : β ≠ 0 := β_ne_zero
  have hend' : (blockEndDigit (bs.getLastD 0) : ℝ) +
      (blockEndDigit (dualBlock (bs.getLastD 0)) : ℝ) = 1 := by exact_mod_cast hend
  rw [pow_succ] at hsum; field_simp at hsum ⊢; linarith

private lemma wBlock_mem_bounds (b : Fin 3) : ∀ x ∈ wBlock b, 0 ≤ x ∧ x ≤ 1 := by
  fin_cases b <;> simp [wBlock_vals]
private lemma blockEndDigit_mem_bounds (b : Fin 3) : 0 ≤ blockEndDigit b ∧ blockEndDigit b ≤ 1 := by
  fin_cases b <;> decide
private lemma blockWord_mem_bounds (bs : List (Fin 3)) : ∀ x ∈ blockWord bs, 0 ≤ x ∧ x ≤ 1 := by
  intro x hx
  simp only [blockWord_def, List.mem_append, List.mem_singleton, List.mem_flatMap] at hx
  rcases hx with (rfl | ⟨b, _, hxb⟩) | rfl
  · omega
  · exact wBlock_mem_bounds b x hxb
  · exact blockEndDigit_mem_bounds _
private lemma wordVal_nonneg_of_forall {w : List ℤ} (hw : ∀ x ∈ w, 0 ≤ x) : 0 ≤ wordVal w :=
  Finset.sum_nonneg fun i hi => by
    have hlt := Finset.mem_range.mp hi; rw [getD_of_lt _ _ hlt]
    exact div_nonneg (by exact_mod_cast hw _ (List.getElem_mem hlt)) (pow_nonneg β_pos.le _)
private lemma wordVal_pos_of_mem_pos {w : List ℤ} (hw : ∀ x ∈ w, 0 ≤ x)
    (hpos : ∃ x ∈ w, 0 < x) : 0 < wordVal w := by
  rcases hpos with ⟨x, hxmem, hxpos⟩; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxmem
  refine Finset.sum_pos' (fun j hj => ?_) ⟨i, Finset.mem_range.mpr hi, ?_⟩
  · have hlt := Finset.mem_range.mp hj; rw [getD_of_lt _ _ hlt]
    exact div_nonneg (by exact_mod_cast hw _ (List.getElem_mem hlt)) (pow_nonneg β_pos.le _)
  · rw [getD_of_lt _ _ hi]; exact div_pos (by exact_mod_cast hxpos) (pow_pos β_pos _)
private lemma wordVal_blockWord_ge_inv_β (bs : List (Fin 3)) : 1 / β ≤ wordVal (blockWord bs) := by
  have htail_nn : 0 ≤ wordVal (bs.flatMap wBlock ++ [blockEndDigit (bs.getLastD 0)]) :=
    wordVal_nonneg_of_forall fun x hx => (blockWord_mem_bounds bs x (by
      rw [blockWord_def, List.append_assoc]; exact List.mem_append_right _ hx)).1
  rw [blockWord_def, List.append_assoc, wordVal_append, wordVal_singleton]
  simp only [Int.cast_one]
  linarith [mul_nonneg (show 0 ≤ 1 / β ^ ([1] : List ℤ).length by positivity [β_pos]) htail_nn]
private lemma wordVal_blockWord_lt_one {bs : List (Fin 3)} (hbs : ValidBlocks bs) :
    wordVal (blockWord bs) < 1 := by
  have hsub := wordVal_blockWord_sub_phi bs hbs
  rw [phiWord_blockWord hbs, phiBlocks_def, wordVal_negWord, sub_neg_eq_add] at hsub
  set ebar := [0] ++ bs.flatMap (fun i => wBlock (dualBlock i)) ++
    [blockEndDigit (dualBlock (bs.getLastD 0))]
  have hebar_nn : ∀ x ∈ ebar, 0 ≤ x := fun x hx => by
    simp only [ebar, List.mem_append, List.mem_singleton, List.mem_flatMap] at hx
    rcases hx with (rfl | ⟨b, _, hxb⟩) | rfl
    · omega
    · exact (wBlock_mem_bounds _ x hxb).1
    · exact (blockEndDigit_mem_bounds _).1
  have hebar_pos : ∃ x ∈ ebar, 0 < x := by
    refine ⟨1, ?_, zero_lt_one⟩
    simp only [ebar, List.mem_append, List.mem_flatMap, List.mem_singleton]
    rcases validBlocks_last_zero_or_two hbs with h0 | h2
    · exact Or.inl (Or.inr ⟨bs.getLast hbs.1, List.getLast_mem hbs.1,
        by simp [h0, dualBlock_vals, wBlock_vals]⟩)
    · exact Or.inr (by rw [getLastD_eq_getLast hbs.1 0, h2]; rfl)
  linarith [wordVal_pos_of_mem_pos hebar_nn hebar_pos]
private lemma padZero_append_zero (w : List ℤ) : padZero (w ++ [0]) = padZero w := by
  ext k; simp only [padZero_append]; split_ifs with h
  · rfl
  · rw [padZero_getD_eq_zero (Nat.le_of_not_lt h)]; cases k - w.length <;> simp [padZero_apply]
private lemma seqLe_padZero_append_of_nonneg (u v : List ℤ) (hv : ∀ x ∈ v, 0 ≤ x) :
    seqLe (padZero u) (padZero (u ++ v)) := by
  by_cases heq : padZero u = padZero (u ++ v)
  · exact Or.inl heq
  · right; classical
    have hne : ∃ k, padZero u k ≠ padZero (u ++ v) k := by
      by_contra h; push Not at h; exact heq (funext h)
    let k := Nat.find hne; have hk_ne : padZero u k ≠ padZero (u ++ v) k := Nat.find_spec hne
    refine ⟨k, fun j hj => by by_contra h; exact Nat.find_min hne hj h, ?_⟩
    rw [padZero_append] at hk_ne ⊢
    by_cases hku : k < u.length
    · rw [ite_eq_left hku] at hk_ne; exact absurd rfl hk_ne
    · rw [ite_eq_right hku, padZero_getD_eq_zero (Nat.le_of_not_lt hku)] at hk_ne ⊢
      have hnn : 0 ≤ padZero v (k - u.length) := by
        rw [padZero_apply]; by_cases hkv : k - u.length < v.length
        · rw [getD_of_lt _ _ hkv]; exact hv _ (List.getElem_mem hkv)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hkv)]; rfl
      omega
private lemma padZero_flatMap_wBlock_zero (bs : List (Fin 3)) :
    padZero (bs.flatMap wBlock) 0 = 0 := by
  cases bs with | nil => rfl | cons b _ => fin_cases b <;> rfl
private lemma seqLt_wBlock_of_lt {a b : Fin 3} (hab : a < b) {u v : List ℤ}
    (hu : padZero u 0 = 0) : seqLt (padZero (wBlock a ++ u)) (padZero (wBlock b ++ v)) := by
  fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
  · refine ⟨2, fun j hj => by interval_cases j <;> rfl, ?_⟩; change padZero u 0 < 1; rw [hu]; decide
  · refine ⟨1, fun j hj => by interval_cases j; rfl, ?_⟩; change (0 : ℤ) < 1; decide
  · refine ⟨1, fun j hj => by interval_cases j; rfl, ?_⟩; change (0 : ℤ) < 1; decide
private lemma seqLt_flatMap_wBlock_of_diff {X Y : List (Fin 3)} {k : ℕ}
    (hkX : k < X.length) (hkY : k < Y.length)
    (hpre : ∀ i < k, X.getD i 0 = Y.getD i 0) (hlt : X.getD k 0 < Y.getD k 0) :
    seqLt (padZero (X.flatMap wBlock)) (padZero (Y.flatMap wBlock)) := by
  have htake : X.take k = Y.take k := List.ext_getElem
    (by simp [Nat.min_eq_left hkX.le, Nat.min_eq_left hkY.le]) fun i h1 _ => by
      have hik : i < k := by simp at h1; omega
      simp only [List.getElem_take]; have h := hpre i hik
      rwa [getD_of_lt _ _ (hik.trans hkX), getD_of_lt _ _ (hik.trans hkY)] at h
  have hsplit (Z : List (Fin 3)) (hkZ : k < Z.length) :
      Z = Z.take k ++ [Z.getD k 0] ++ Z.drop (k + 1) := by
    rw [getD_of_lt _ _ hkZ, List.append_assoc, List.singleton_append,
      List.cons_getElem_drop_succ, List.take_append_drop]
  rw [hsplit X hkX, hsplit Y hkY, htake]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]
  exact seqLt_of_append (seqLt_wBlock_of_lt hlt (padZero_flatMap_wBlock_zero _))
private lemma exists_first_diff {X Y : List (Fin 3)} {n : ℕ}
    (hX : n ≤ X.length) (hY : n ≤ Y.length) (hne : X.take n ≠ Y.take n) :
    ∃ k < n, (∀ i < k, X.getD i 0 = Y.getD i 0) ∧ X.getD k 0 ≠ Y.getD k 0 := by
  have hex : ∃ k, k < n ∧ X.getD k 0 ≠ Y.getD k 0 := by
    by_contra hall; push Not at hall; apply hne
    refine List.ext_getElem (by simp [hX, hY]) fun i h1 _ => ?_
    have hin : i < n := by simp at h1; omega
    simp only [List.getElem_take]; have h := hall i hin
    rwa [getD_of_lt _ _ (hin.trans_le hX), getD_of_lt _ _ (hin.trans_le hY)] at h
  classical
  obtain ⟨hk, hk_ne⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, hk, fun i hi => by by_contra h; exact Nat.find_min hex hi ⟨hi.trans hk, h⟩,
    hk_ne⟩
private lemma exists_diff_of_seqLt_flatMap_wBlock {X Y : List (Fin 3)}
    (hlen : Y.length ≤ X.length)
    (hlt : seqLt (padZero (X.flatMap wBlock)) (padZero (Y.flatMap wBlock))) :
    ∃ k < Y.length, (∀ i < k, X.getD i 0 = Y.getD i 0) ∧ X.getD k 0 < Y.getD k 0 := by
  have hne : X.take Y.length ≠ Y.take Y.length := by
    rw [List.take_length]; intro hpre
    exact not_seqLe_iff_seqLt.mpr hlt (by
      rw [show X = Y ++ X.drop Y.length by
        have := (List.take_append_drop Y.length X).symm; rwa [hpre] at this, List.flatMap_append]
      exact seqLe_padZero_append_of_nonneg _ _ fun x hx => by
        rcases List.mem_flatMap.mp hx with ⟨b, _, hxb⟩; exact (wBlock_mem_bounds b x hxb).1)
  obtain ⟨k, hk, hkeq, hk_ne⟩ := exists_first_diff hlen le_rfl hne
  rcases lt_or_gt_of_ne hk_ne with hlt' | hgt'
  · exact ⟨k, hk, hkeq, hlt'⟩
  · exact absurd (seqLt_flatMap_wBlock_of_diff hk (hk.trans_le hlen)
      (fun i hi => (hkeq i hi).symm) hgt') (seqLt_asymm hlt)
private lemma eq_take_or_lt_of_seqLe_flatMap_wBlock {X Y : List (Fin 3)}
    (hlen : X.length ≤ Y.length)
    (hle : seqLe (padZero (X.flatMap wBlock)) (padZero (Y.flatMap wBlock))) :
    X = Y.take X.length ∨
      ∃ k < X.length, (∀ i < k, X.getD i 0 = Y.getD i 0) ∧ X.getD k 0 < Y.getD k 0 := by
  by_cases hpre : X = Y.take X.length
  · exact Or.inl hpre
  · right
    obtain ⟨k, hk, hkeq, hk_ne⟩ := exists_first_diff le_rfl hlen (by rwa [List.take_length])
    rcases lt_or_gt_of_ne hk_ne with hlt' | hgt'
    · exact ⟨k, hk, hkeq, hlt'⟩
    · exact absurd hle (not_seqLe_iff_seqLt.mpr (seqLt_flatMap_wBlock_of_diff
        (hk.trans_le hlen) hk (fun i hi => (hkeq i hi).symm) hgt'))
private lemma dualBlock_lt_iff (a b : Fin 3) : a < dualBlock b ↔ b < dualBlock a := by
  fin_cases a <;> fin_cases b <;> decide
private lemma dualBlock_eq_iff (a b : Fin 3) : a = dualBlock b ↔ b = dualBlock a := by
  fin_cases a <;> fin_cases b <;> decide

/-! ### Block representation of `psiWord d` and `phiWord (psiWord d)` -/

/-- The block index list of `ψ(d)` for `d = blockWord bs` with `bs ≠ []`. -/
def psiBlocks (bs : List (Fin 3)) (hne : bs ≠ []) : List (Fin 3) :=
  if bs.getLast hne = 2 then bs ++ [0] ++ bs.map dualBlock
  else bs.dropLast ++ [1] ++ bs.map dualBlock

/-- `psiBlocks bs` is an admissible block list whenever `bs` is admissible and `bs ≠ [0]`. -/
theorem validBlocks_psiBlocks {bs : List (Fin 3)} (hbs : ValidBlocks bs) (hne0 : bs ≠ [0]) :
    ValidBlocks (psiBlocks bs hbs.1) := by
  have hhead := validBlocks_head_eq_two hbs hne0
  have hmap_ne : bs.map dualBlock ≠ [] := by simp [hbs.1]
  unfold psiBlocks; split_ifs with h2
  · refine ⟨by simp, ?_, fun _ => by
      rw [List.head_append_left (by simp [hbs.1]), List.head_append_left hbs.1, hhead]⟩
    rw [List.getLast_append_of_ne_nil _ hmap_ne, List.getLast_map hmap_ne, h2]; decide
  · have h0 := (validBlocks_last_zero_or_two hbs).resolve_right h2
    have hlen2 := validBlocks_length_ge_two_of_last_zero hbs hne0 h0
    have hdl_ne : bs.dropLast ≠ [] := fun h => by
      have := congrArg List.length h; simp at this; omega
    refine ⟨by simp, ?_, fun _ => ?_⟩
    · rw [List.getLast_append_of_ne_nil _ hmap_ne, List.getLast_map hmap_ne, h0]; decide
    · rw [List.head_append_left (by simp [hdl_ne]), List.head_append_left hdl_ne]
      rcases bs with _ | ⟨_, _ | ⟨_, _⟩⟩
      · exact absurd rfl hbs.1
      · simp at hlen2
      · simpa using hhead

/-- Block representation of `ψ(d)` (Subsections 2.3 and 3.3). -/
theorem psiWord_blockWord {bs : List (Fin 3)} (hbs : ValidBlocks bs) :
    psiWord (blockWord bs) = blockWord (psiBlocks bs hbs.1) := by
  have hne := hbs.1; have hlastD := getLastD_eq_getLast hne 0
  have hmap_ne : bs.map dualBlock ≠ [] := by simp [hne]
  rw [psiWord_def, phiWord_blockWord hbs, phiBlocks_def, negWord_negWord, blockWord_getLastD hne,
    flatMap_dual_eq]; unfold psiBlocks
  rcases validBlocks_last_zero_or_two hbs with h0 | h2
  · rw [h0, ite_eq_right (by decide : blockEndDigit 0 ≠ 0),
      ite_eq_right (by decide : (0 : Fin 3) ≠ 2), blockWord_def, blockWord_def,
      getLastD_eq_getLast (by simp : bs.dropLast ++ [1] ++ bs.map dualBlock ≠ []) 0,
      List.getLast_append_of_ne_nil _ hmap_ne, List.getLast_map hmap_ne, hlastD, h0,
      show bs.flatMap wBlock = bs.dropLast.flatMap wBlock ++ [0, 0] by
        conv_lhs => rw [← List.dropLast_append_getLast hne, h0]
        simp [List.flatMap_append, wBlock_vals]]
    simp [List.flatMap_append, wBlock_vals, dualBlock_vals, blockEndDigit_vals, List.append_assoc]
  · rw [h2, show blockEndDigit 2 = 0 from rfl]; simp only [↓reduceIte]
    rw [blockWord_def, blockWord_def,
      getLastD_eq_getLast (by simp : bs ++ [0] ++ bs.map dualBlock ≠ []) 0,
      List.getLast_append_of_ne_nil _ hmap_ne, List.getLast_map hmap_ne, hlastD, h2]
    simp [List.flatMap_append, wBlock_vals, dualBlock_vals, blockEndDigit_vals, List.append_assoc]

/-- Companion word formula for `φ(ψ(d))` (lines 834–838 and 1086–1096). -/
theorem phiWord_psiWord {bs : List (Fin 3)} (hbs : ValidBlocks bs) (hne0 : bs ≠ [0]) :
    let d := blockWord bs
    phiWord (psiWord d) =
      if d.getLastD 0 = 0 then (phiWord d).take (d.length - 1) ++ [0] ++ negWord d
      else (phiWord d).take (d.length - 2) ++ [0] ++ negWord d := by
  intro d; have hne := hbs.1; have hbs' := validBlocks_psiBlocks hbs hne0
  have hlastD := getLastD_eq_getLast hne 0; have hmap_ne : bs.map dualBlock ≠ [] := by simp [hne]
  have hdual_map : (bs.map dualBlock).map dualBlock = bs := by
    simp [List.map_map, Function.comp_def, dualBlock_dualBlock]
  have hlen : d.length = (bs.flatMap wBlock).length + 2 := by simp [d, blockWord_def]
  rw [psiWord_blockWord hbs, phiWord_blockWord hbs', phiBlocks_def, phiWord_blockWord hbs,
    phiBlocks_def, blockWord_getLastD hne, flatMap_dual_eq, flatMap_dual_eq]
  have htn (w : List ℤ) (k : ℕ) : (negWord w).take k = negWord (w.take k) := by
    simp [negWord_def, List.map_take]
  have hnr (u v : List ℤ) : negWord u ++ [0] ++ negWord v = negWord (u ++ [0] ++ v) := by
    simp [negWord_append]; rfl
  set dm := (bs.map dualBlock).flatMap wBlock; set dlm := (bs.dropLast.map dualBlock).flatMap wBlock
  rcases validBlocks_last_zero_or_two hbs with h0 | h2
  · rw [h0, ite_eq_right (by decide : blockEndDigit 0 ≠ 0), htn, hnr]; congr 1
    have hdm : dm = dlm ++ [0, 1] := by
      dsimp only [dm, dlm]; conv_lhs => rw [← List.dropLast_append_getLast hne, h0]
      simp [List.flatMap_append, dualBlock_vals, wBlock_vals]
    have hL : (bs.flatMap wBlock).length = dlm.length + 2 := by
      rw [← dualBlock_flatMap_length, show (bs.map dualBlock).flatMap wBlock = dm from rfl, hdm]
      simp
    have htake : (([0] : List ℤ) ++ dm ++
        [blockEndDigit (dualBlock (bs.getLastD 0))]).take (d.length - 2) = [0] ++ dlm ++ [0] := by
      rw [hlastD, h0, hdm, show d.length - 2 = (([0] : List ℤ) ++ dlm ++ [0]).length by
            simp [hlen, hL],
        show ([0] : List ℤ) ++ (dlm ++ [0, 1]) ++ [blockEndDigit (dualBlock 0)] =
          ([0] ++ dlm ++ [0]) ++ [1, 0] by
          simp [dualBlock_vals, blockEndDigit_vals, List.append_assoc],
        List.take_left]
    rw [htake, show psiBlocks bs hne = bs.dropLast ++ [1] ++ bs.map dualBlock by
        simp [psiBlocks, show bs.getLast hne ≠ 2 by rw [h0]; decide],
      getLastD_eq_getLast (by simp : bs.dropLast ++ [1] ++ bs.map dualBlock ≠ []) 0,
      List.getLast_append_of_ne_nil _ hmap_ne, List.getLast_map hmap_ne, h0]
    dsimp only [d, dlm]; rw [blockWord_def, hlastD, h0]
    simp [hdual_map, List.flatMap_append, dualBlock_vals, blockEndDigit_vals, wBlock_vals,
      List.append_assoc]
  · rw [h2, show blockEndDigit 2 = 0 from rfl]; simp only [↓reduceIte]; rw [htn, hnr]; congr 1
    have hdm_len : dm.length = (bs.flatMap wBlock).length := dualBlock_flatMap_length bs
    have htake : (([0] : List ℤ) ++ dm ++
        [blockEndDigit (dualBlock (bs.getLastD 0))]).take (d.length - 1) = [0] ++ dm := by
      rw [show d.length - 1 = (([0] : List ℤ) ++ dm).length by simp [hdm_len, hlen], List.take_left]
    rw [htake, show psiBlocks bs hne = bs ++ [0] ++ bs.map dualBlock by simp [psiBlocks, h2],
      getLastD_eq_getLast (by simp : bs ++ [0] ++ bs.map dualBlock ≠ []) 0,
      List.getLast_append_of_ne_nil _ hmap_ne, List.getLast_map hmap_ne, h2]
    dsimp only [d, dm]; rw [blockWord_def, hlastD, h2]
    simp [hdual_map, List.flatMap_append, dualBlock_vals, blockEndDigit_vals, wBlock_vals,
      List.append_assoc]

/-- Length formula for `ψ(d)`: `2m` if `d_m = 0` and `2m - 1` if `d_m = 1`. -/
theorem length_psiWord {d : List ℤ} (hd : IsAdmissibleBlockForm d) :
    (psiWord d).length = if d.getLastD 0 = 0 then 2 * d.length else 2 * d.length - 1 := by
  rw [psiWord_def]; have hphi := phiWord_length hd
  split_ifs <;> simp [negWord_length, hphi] <;> omega

/-- Strict length growth under the cascade map `ψ`. -/
theorem length_lt_length_psiWord {d : List ℤ} (hd : IsUnexceptionalM d) :
    d.length < (psiWord d).length := by
  rcases hd.1.1 with rfl | ⟨bs, hbs, rfl⟩
  · exact absurd rfl hd.2.1
  · have := blockWord_length_ge_four hbs.1
    rw [length_psiWord (Or.inr ⟨bs, hbs, rfl⟩)]; split_ifs <;> omega

/-! ### Proposition 2.19: Cascades preserve Property `M` and match endpoints -/

private lemma psiWord_ne_exceptional {bs : List (Fin 3)} (hbs : ValidBlocks bs) :
    psiWord (blockWord bs) ≠ [1, 0] ∧ psiWord (blockWord bs) ≠ [1, 0, 0, 1] := by
  have := blockWord_length_ge_four hbs.1
  have hge7 : 7 ≤ (psiWord (blockWord bs)).length := by
    rw [length_psiWord (Or.inr ⟨bs, hbs, rfl⟩)]; split_ifs <;> omega
  exact ⟨fun h => by rw [h] at hge7; norm_num at hge7, fun h => by rw [h] at hge7; norm_num at hge7⟩

private lemma seqLe_blockWord_psiWord {bs : List (Fin 3)} (hbs : ValidBlocks bs) :
    seqLe (padZero (blockWord bs)) (padZero (psiWord (blockWord bs))) := by
  have hnn : ∀ x ∈ psiWord (blockWord bs), 0 ≤ x := by
    rw [psiWord_blockWord hbs]; exact fun x hx => (blockWord_mem_bounds _ x hx).1
  have ⟨tail, htail⟩ : ∃ tail, psiWord (blockWord bs) = blockWord bs ++ tail := by
    rw [psiWord_def]; split_ifs <;> exact ⟨_, rfl⟩
  rw [htail]
  exact seqLe_padZero_append_of_nonneg _ _ fun x hx =>
    hnn x (by rw [htail]; exact List.mem_append_right _ hx)

private lemma alphaMinus_eq_alphaPlus_psiWord {bs : List (Fin 3)} (hbs : ValidBlocks bs) :
    alphaMinus (blockWord bs) = alphaPlus (psiWord (blockWord bs)) := by
  set d := blockWord bs; set lb := bs.getLast hbs.1
  have hebar_val : wordVal (negWord (phiWord d)) = 1 - wordVal d := by
    rw [wordVal_negWord]; linarith [wordVal_blockWord_sub_phi bs hbs]
  have hm4 : 4 ≤ d.length := blockWord_length_ge_four hbs.1; have hβ : β ≠ 0 := β_ne_zero
  have hdlast : d.getLastD 0 = blockEndDigit lb := blockWord_getLastD hbs.1
  have hd'last : (psiWord d).getLastD 0 = blockEndDigit (dualBlock lb) := by
    have hmap_ne : bs.map dualBlock ≠ [] := by simp [hbs.1]
    rw [psiWord_blockWord hbs, blockWord_getLastD (by unfold psiBlocks; split_ifs <;> simp)]
    unfold psiBlocks
    split_ifs <;> rw [List.getLast_append_of_ne_nil _ hmap_ne, List.getLast_map hmap_ne]
  rw [alphaMinus_def, alphaPlus_def]
  simp only [show d ≠ [1, 0] from blockWord_ne_one_zero hbs.1,
    show psiWord d ≠ [1, 0] from (psiWord_ne_exceptional hbs).1, ↓reduceIte, hdlast, hd'last]
  set m := d.length; set v := wordVal d; have hpm : β ^ m ≠ 0 := pow_ne_zero _ hβ
  have hlen' : (psiWord d).length = if d.getLastD 0 = 0 then 2 * m else 2 * m - 1 :=
    length_psiWord (Or.inr ⟨bs, hbs, rfl⟩)
  rcases validBlocks_last_zero_or_two hbs with h0 | h2
  · have hbd : blockEndDigit lb = 1 := by simp [lb, h0, blockEndDigit_vals]
    have hebar_tail : wordVal (negWord (phiWord d)).tail = β * (1 - v) := by
      have hv := congrArg wordVal (show negWord (phiWord d) = 0 :: (negWord (phiWord d)).tail by
        dsimp only [d]; rw [phiWord_blockWord hbs, phiBlocks_def, negWord_negWord]; rfl)
      rw [wordVal_cons, hebar_val] at hv
      simp only [Int.cast_zero, zero_div, zero_add] at hv; field_simp at hv ⊢; linarith
    have hd'_val : wordVal (psiWord d) = v + (1 / β ^ m) * (β * (1 - v)) := by
      rw [psiWord_def]; simp only [hdlast, hbd, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte]
      rw [wordVal_append, hebar_tail]
    rw [hbd, show blockEndDigit (dualBlock lb) = 0 by
          simp [lb, h0, dualBlock_vals, blockEndDigit_vals],
      show (psiWord d).length = 2 * m - 1 by rw [hlen', hdlast, hbd]; rfl, hd'_val]
    simp only [show (1 : ℤ).toNat = 1 by rfl, show (0 : ℤ).toNat = 0 by rfl, Nat.sub_zero, pow_one]
    have hpow2 : β ^ (2 * m - 1) = β ^ (m - 1) * β ^ m := by rw [← pow_add]; congr 1; omega
    have hpowm : β ^ m = β ^ (m - 1) * β := by rw [← pow_succ]; congr 1
    rw [show β ^ (2 * m - 1) - β = (β ^ (m - 1) - 1) * (β ^ m + β) by rw [hpow2, hpowm]; ring,
      show β ^ (2 * m - 1) * (v + 1 / β ^ m * (β * (1 - v))) - β =
        (β ^ (m - 1) - 1) * (β ^ m * v + β) by rw [hpow2, hpowm]; field_simp; ring,
      mul_div_mul_left _ _ (by linarith [one_lt_pow₀ one_lt_β (show m - 1 ≠ 0 by omega)])]
  · have hbd : blockEndDigit lb = 0 := by simp [lb, h2, blockEndDigit_vals]
    have hd'_val : wordVal (psiWord d) = v + (1 / β ^ m) * (1 - v) := by
      rw [psiWord_def]; simp only [hdlast, hbd, ↓reduceIte]; rw [wordVal_append, hebar_val]
    rw [hbd, show blockEndDigit (dualBlock lb) = 1 by
          simp [lb, h2, dualBlock_vals, blockEndDigit_vals],
      show (psiWord d).length = 2 * m by rw [hlen', hdlast, hbd]; rfl, hd'_val]
    simp only [show (0 : ℤ).toNat = 0 by rfl, show (1 : ℤ).toNat = 1 by rfl, Nat.sub_self, pow_zero]
    have hpow2 : β ^ (2 * m) = β ^ m * β ^ m := by rw [← pow_add]; congr 1; omega
    rw [show β ^ (2 * m) - 1 = (β ^ m - 1) * (β ^ m + 1) by rw [hpow2]; ring,
      show β ^ (2 * m) * (v + 1 / β ^ m * (1 - v)) - 1 = (β ^ m - 1) * (β ^ m * v + 1) by
        rw [hpow2]; field_simp; ring,
      mul_div_mul_left _ _ (by linarith [one_lt_pow₀ one_lt_β (show m ≠ 0 by omega)])]

private lemma alphaMinus_lt_alphaPlus_blockWord {bs : List (Fin 3)} (hbs : ValidBlocks bs) :
    alphaMinus (blockWord bs) < alphaPlus (blockWord bs) := by
  set m := (blockWord bs).length; set v := wordVal (blockWord bs)
  have hm4 : 4 ≤ m := blockWord_length_ge_four hbs.1
  have hv_lt : v < 1 := wordVal_blockWord_lt_one hbs
  have hbm_v : β ^ 3 ≤ β ^ m * v := by
    have hβ : β ≠ 0 := β_ne_zero
    have h1 : β ^ (m - 1) = β ^ m * (1 / β) := by
      conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      field_simp
    linarith [pow_le_pow_right₀ one_lt_β.le (show 3 ≤ m - 1 by omega),
      mul_le_mul_of_nonneg_left (wordVal_blockWord_ge_inv_β bs) (pow_nonneg β_pos.le m)]
  have hβ3 : β < β ^ 3 := by nlinarith [β_cube, one_lt_β]
  have hpm : 0 < β ^ m := pow_pos β_pos _
  rw [alphaMinus_def, alphaPlus_def]
  simp only [blockWord_ne_one_zero hbs.1, ↓reduceIte, blockWord_getLastD hbs.1]
  rcases validBlocks_last_zero_or_two hbs with h | h <;>
    · rw [h]; simp only [blockEndDigit_vals, show (1 : ℤ).toNat = 1 by rfl,
        show (0 : ℤ).toNat = 0 by rfl, Nat.sub_self, Nat.sub_zero, pow_one, pow_zero]
      rw [div_lt_div_iff₀ (by linarith [β_pos]) (by linarith [one_lt_β])]
      nlinarith [mul_pos hpm (show 0 < 1 - v by linarith),
        mul_pos β_pos (show 0 < 1 - v by linarith)]

private lemma flatMap_wBlock_one_pos {X : List (Fin 3)} {j : ℕ}
    (hj : j < (X.flatMap wBlock).length) (h1 : (X.flatMap wBlock).getD j 0 = 1) :
    ∃ r < X.length, j + 1 = ((X.take (r + 1)).flatMap wBlock).length ∧
      (X.getD r 0 = 1 ∨ X.getD r 0 = 2) := by
  induction X generalizing j with
  | nil => simp at hj
  | cons b xs ih =>
    simp only [List.flatMap_cons, List.length_append] at hj h1
    by_cases hjb : j < (wBlock b).length
    · rw [getD_append_left _ _ _ hjb] at h1
      refine ⟨0, Nat.succ_pos _, ?_, ?_⟩
      · fin_cases b <;>
          (simp [wBlock_vals] at hjb; interval_cases j <;> simp [wBlock_vals] at h1 ⊢)
      · fin_cases b
        · simp [wBlock_vals] at hjb; interval_cases j <;> simp [wBlock_vals] at h1
        · exact Or.inl rfl
        · exact Or.inr rfl
    · rw [getD_append_right _ _ _ (Nat.le_of_not_lt hjb)] at h1
      obtain ⟨r, hr, hlen, h12⟩ := ih (by omega) h1
      refine ⟨r + 1, Nat.succ_lt_succ hr, ?_, h12⟩
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]; omega
private lemma shift_cons_flatMap_wBlock_of_one (a : ℤ) {X : List (Fin 3)} {r : ℕ}
    (hr : r < X.length) (h12 : X.getD r 0 = 1 ∨ X.getD r 0 = 2) :
    shift ((X.take (r + 1)).flatMap wBlock).length (padZero ([a] ++ X.flatMap wBlock)) =
      padZero ([1] ++ (X.drop (r + 1)).flatMap wBlock) := by
  set b := X.getD r 0
  have hlast1 : wBlock b = (wBlock b).dropLast ++ [1] := by rcases h12 with h | h <;> rw [h] <;> rfl
  have hbl : (wBlock b).length = (wBlock b).dropLast.length + 1 := by
    rcases h12 with h | h <;> rw [h] <;> rfl
  have hsplit : [a] ++ X.flatMap wBlock =
      ([a] ++ (X.take r).flatMap wBlock ++ (wBlock b).dropLast) ++
      ([1] ++ (X.drop (r + 1)).flatMap wBlock) := by
    conv_lhs => rw [show X = X.take r ++ [b] ++ X.drop (r + 1) by
      rw [show b = X[r]'hr from getD_of_lt _ _ hr, List.append_assoc, List.singleton_append,
        List.cons_getElem_drop_succ, List.take_append_drop]]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    conv_lhs => rw [hlast1]
    simp [List.append_assoc]
  have hk : ((X.take (r + 1)).flatMap wBlock).length =
      ([a] ++ (X.take r).flatMap wBlock ++ (wBlock b).dropLast).length := by
    rw [show X.take (r + 1) = X.take r ++ [b] by
        rw [show b = X[r]'hr from getD_of_lt _ _ hr]; exact List.take_succ_eq_append_getElem hr,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [List.length_append, List.length_singleton, hbl]; omega
  rw [hsplit, hk, shift_padZero_append]
private lemma seqLt_one_flatMap_iff {X Y : List (Fin 3)} :
    seqLt (padZero ([1] ++ X.flatMap wBlock)) (padZero ([1] ++ Y.flatMap wBlock)) ↔
      seqLt (padZero (X.flatMap wBlock)) (padZero (Y.flatMap wBlock)) := by
  refine ⟨fun ⟨k, hk, hlt⟩ => ?_, seqLt_of_append⟩
  cases k with
  | zero => simp [padZero_apply] at hlt
  | succ k => exact ⟨k, fun j hj => by simpa [padZero_apply] using hk (j + 1) (Nat.succ_lt_succ hj),
      by simpa [padZero_apply] using hlt⟩
private lemma seqLe_one_flatMap_iff {X Y : List (Fin 3)} :
    seqLe (padZero ([1] ++ X.flatMap wBlock)) (padZero ([1] ++ Y.flatMap wBlock)) ↔
      seqLe (padZero (X.flatMap wBlock)) (padZero (Y.flatMap wBlock)) := by
  refine ⟨fun h => ?_, seqLe_of_append⟩
  rcases h with heq | hlt
  · exact Or.inl (funext fun k => by simpa [padZero_apply] using congrFun heq (k + 1))
  · exact Or.inr (seqLt_one_flatMap_iff.mp hlt)
private lemma getD_eq_one_of_seqLt_shift {w : List ℤ} (h0 : w.getD 0 0 = 1)
    (hbnd : ∀ x ∈ w, 0 ≤ x ∧ x ≤ 1) {j : ℕ} (hlt : seqLt (padZero w) (shift j (padZero w))) :
    w.getD j 0 = 1 := by
  have hle1 : w.getD j 0 ≤ 1 := by
    by_cases hj : j < w.length
    · rw [getD_of_lt _ _ hj]; exact (hbnd _ (List.getElem_mem hj)).2
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]; norm_num
  rcases hlt with ⟨k, hk, hlt⟩
  cases k with
  | zero => change w.getD 0 0 < w.getD (0 + j) 0 at hlt; rw [h0, Nat.zero_add] at hlt; omega
  | succ k =>
    have h0' := hk 0 (Nat.succ_pos _); change w.getD 0 0 = w.getD (0 + j) 0 at h0'
    rw [h0, Nat.zero_add] at h0'; exact h0'.symm
private lemma shift_concat_blocks_reduction {P Q : List (Fin 3)} {d d' tail : List ℤ}
    (hPne : P ≠ []) (hQne : Q ≠ []) (hP0 : P.getD 0 0 = 2) (hQ0 : Q.getD 0 0 = 0)
    (hd'_eq : d' = d ++ tail) (hd_pad : padZero d = padZero ([1] ++ P.flatMap wBlock))
    (hd'_pad : padZero d' = padZero ([1] ++ (P ++ Q).flatMap wBlock))
    (hM_d : ∀ j, seqLe (shift j (padZero d)) (padZero d))
    (hbound : ∀ x ∈ d', 0 ≤ x ∧ x ≤ 1) (hd'0 : d'.getD 0 0 = 1)
    (hshift_ge : ∀ j, d.length ≤ j → seqLe (shift j (padZero d')) (padZero d'))
    (hd_pre : ∀ j < d.length, j ≠ 0 → d.getD j 0 = 1 →
      j - 1 < (P.flatMap wBlock).length ∧ (P.flatMap wBlock).getD (j - 1) 0 = 1)
    (hcontra : ∀ ℓ, 1 ≤ ℓ → ℓ < P.length → P.drop ℓ = P.take (P.length - ℓ) →
      seqLt (padZero ((P.drop (P.length - ℓ) ++ Q).flatMap wBlock))
        (padZero (Q.flatMap wBlock)) → False) :
    ∀ j : ℕ, seqLe (shift j (padZero d')) (padZero d') := by
  intro j
  by_cases hj : d.length ≤ j
  · exact hshift_ge j hj
  · push Not at hj
    by_cases hj0 : j = 0
    · rw [hj0, shift_zero]; exact seqLe_refl _
    · by_contra hnot; rw [not_seqLe_iff_seqLt] at hnot
      have hdj : d.getD j 0 = 1 := by
        have := getD_eq_one_of_seqLt_shift hd'0 hbound hnot
        rwa [hd'_eq, getD_append_left _ _ _ hj] at this
      obtain ⟨hjb_lt, h1w⟩ := hd_pre j hj hj0 hdj
      obtain ⟨r, hr, hkr, h12⟩ := flatMap_wBlock_one_pos hjb_lt h1w
      have hj_eq : j = ((P.take (r + 1)).flatMap wBlock).length := by omega
      set ℓ := r + 1
      have hshift_d' : shift j (padZero d') = padZero ([1] ++ (P.drop ℓ ++ Q).flatMap wBlock) := by
        rw [hd'_pad, hj_eq]
        have hs := shift_cons_flatMap_wBlock_of_one 1 (X := P ++ Q) (r := r) (by simp; omega)
          (by rwa [getD_append_left _ _ _ hr])
        rw [List.take_append_of_le_length (by omega),
          List.drop_append_of_le_length (by omega)] at hs
        exact hs
      rw [hshift_d', hd'_pad, seqLt_one_flatMap_iff] at hnot
      by_cases hℓn : ℓ = P.length
      · rw [hℓn, List.drop_length, List.nil_append] at hnot
        refine seqLt_asymm hnot (seqLt_flatMap_wBlock_of_diff (k := 0)
          (List.length_pos_of_ne_nil hQne) (by simp [List.length_pos_of_ne_nil hPne])
          (fun _ h => absurd h (Nat.not_lt_zero _)) ?_)
        rw [getD_append_left _ _ _ (List.length_pos_of_ne_nil hPne), hQ0, hP0]; decide
      · have hd_le := hM_d j
        rw [hd_pad, hj_eq, shift_cons_flatMap_wBlock_of_one 1 hr h12,
          seqLe_one_flatMap_iff] at hd_le
        change seqLe (padZero ((P.drop ℓ).flatMap wBlock)) (padZero (P.flatMap wBlock)) at hd_le
        rcases eq_take_or_lt_of_seqLe_flatMap_wBlock (by simp) hd_le with heq | ⟨k, hk, hkeq, hklt⟩
        · rw [List.length_drop] at heq
          refine hcontra ℓ (by omega) (by omega) heq ?_
          rw [show (P ++ Q).flatMap wBlock = (P.take (P.length - ℓ)).flatMap wBlock ++
              (P.drop (P.length - ℓ) ++ Q).flatMap wBlock by
              rw [← List.flatMap_append, ← List.append_assoc, List.take_append_drop],
            show (P.drop ℓ ++ Q).flatMap wBlock =
              (P.take (P.length - ℓ)).flatMap wBlock ++ Q.flatMap wBlock by
              rw [heq, List.flatMap_append]] at hnot
          by_contra hna; rw [not_seqLt_iff_seqLe] at hna
          exact not_seqLe_iff_seqLt.mpr hnot (seqLe_of_append hna)
        · have hk_P : k < P.length := by simp only [List.length_drop] at hk; omega
          refine seqLt_asymm hnot (seqLt_flatMap_wBlock_of_diff (k := k)
            (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
            (fun i hi => by
              rw [getD_append_left _ _ _ (by omega), getD_append_left _ _ _ (by omega)]
              exact hkeq i hi) ?_)
          rw [getD_append_left _ _ _ hk, getD_append_left _ _ _ hk_P]; exact hklt
private lemma getD_last_eq_getLast {α : Type*} {l : List α} (hne : l ≠ []) (a : α) :
    l.getD (l.length - 1) a = l.getLast hne := by
  rw [getD_of_lt _ _ (Nat.sub_lt (List.length_pos_of_ne_nil hne) one_pos),
    ← List.getLast_eq_getElem hne]
private lemma validBlocks_getD_zero {bs : List (Fin 3)} (hbs : ValidBlocks bs) (hne0 : bs ≠ [0]) :
    bs.getD 0 0 = 2 := by
  rw [getD_of_lt _ _ (List.length_pos_of_ne_nil hbs.1), ← List.head_eq_getElem_zero hbs.1,
    validBlocks_head_eq_two hbs hne0]

private lemma shift_psiWord_le_case_zero {bs : List (Fin 3)} (hbs : ValidBlocks bs)
    (hne0 : bs ≠ [0]) (hM : HasPropertyM (blockWord bs)) (hlast2 : bs.getLast hbs.1 = 2) :
    ∀ j : ℕ, seqLe (shift j (padZero (psiWord (blockWord bs))))
      (padZero (psiWord (blockWord bs))) := by
  set d := blockWord bs; set ebar := negWord (phiWord d)
  have hdlast : d.getLastD 0 = 0 := by rw [blockWord_getLastD hbs.1, hlast2]; rfl
  have hd_str : d = [1] ++ bs.flatMap wBlock ++ [0] := by
    dsimp only [d]; rw [blockWord_def, getLastD_eq_getLast hbs.1 0, hlast2]; rfl
  have hd_pad : padZero d = padZero ([1] ++ bs.flatMap wBlock) := by
    rw [hd_str, padZero_append_zero]
  set D' : List (Fin 3) := bs.dropLast.map dualBlock ++ [1]; set Q : List (Fin 3) := [0] ++ D'
  have hebar_eq : ebar = [0] ++ D'.flatMap wBlock := by
    dsimp only [ebar, d]
    rw [phiWord_blockWord hbs, phiBlocks_def, negWord_negWord, getLastD_eq_getLast hbs.1 0, hlast2,
      flatMap_dual_eq]
    conv_lhs => rw [← List.dropLast_append_getLast hbs.1, hlast2]
    simp [D', List.flatMap_append, wBlock_vals, dualBlock_vals, blockEndDigit_vals,
      List.append_assoc]
  have hd'_eq : psiWord d = d ++ ebar := by rw [psiWord_def, hdlast]; simp [ebar]
  have hd'_pad : padZero (psiWord d) = padZero ([1] ++ (bs ++ Q).flatMap wBlock) := by
    rw [hd'_eq, hebar_eq, hd_str]; simp [Q, List.flatMap_append, wBlock_vals, List.append_assoc]
  refine shift_concat_blocks_reduction hbs.1 (by simp [Q]) (validBlocks_getD_zero hbs hne0) rfl
    hd'_eq hd_pad hd'_pad (fun j => (hM.2 j).1)
    (by rw [psiWord_blockWord hbs]; exact blockWord_mem_bounds _)
    (by rw [psiWord_blockWord hbs]; rfl) (fun j hj => ?_) (fun j hj hj0 hdj => ?_)
    (fun ℓ hℓ1 hℓ_lt _ hnot' => ?_)
  · conv_lhs => rw [hd'_eq]
    rw [show j = (j - d.length) + d.length by omega, ← shift_add, shift_padZero_append]
    exact seqLe_trans (hM.2 (j - d.length)).2 (seqLe_blockWord_psiWord hbs)
  · have hlen : d.length = (bs.flatMap wBlock).length + 2 := by simp [d, blockWord_def]
    have hjb : j - 1 < (bs.flatMap wBlock).length := by
      by_contra hge
      have hne : d ≠ [] := by rw [hd_str]; simp
      have h0 : d.getD (d.length - 1) 0 = 0 := by
        rw [getD_last_eq_getLast hne 0, ← getLastD_eq_getLast hne 0, hdlast]
      rw [show j = d.length - 1 by omega, h0] at hdj; omega
    exact ⟨hjb, by rw [← hdj, hd_str, List.append_assoc, getD_append_right [1] _ _ (by simp; omega),
      List.length_singleton, getD_append_left _ _ _ hjb]⟩
  · set n := bs.length; set L : List (Fin 3) := bs.drop (n - ℓ) ++ Q
    obtain ⟨k, hkQ, hkeq, hklt⟩ := exists_diff_of_seqLt_flatMap_wBlock (by simp [L]) hnot'
    have hk0 : k ≠ 0 := fun h => by
      subst h; change L.getD 0 0 < 0 at hklt; exact absurd hklt (by omega)
    have hL_get (i : ℕ) (hi : i < ℓ) : L.getD i 0 = bs.getD (n - ℓ + i) 0 := by
      rw [getD_append_left _ _ _ (by simp [n]; omega), getD_drop]
    have hD'_lt (i : ℕ) (hi : i < n - 1) : D'.getD i 0 = dualBlock (bs.getD i 0) := by
      rw [getD_append_left _ _ _ (by simp; omega), getD_map_of_lt _ _ 0 0 (by simp; omega),
        getD_dropLast _ _ hi]
    have hQ_get (i : ℕ) (hi : i < n - 1) : Q.getD (i + 1) 0 = dualBlock (bs.getD i 0) := by
      change ([0] ++ D').getD (i + 1) 0 = _
      rw [getD_append_right [0] _ _ (by simp), List.length_singleton, Nat.add_sub_cancel]
      exact hD'_lt i hi
    have hbs_nl : bs.getD (n - ℓ) 0 = 0 := by
      have := hkeq 0 (by omega); rwa [hL_get 0 (by omega), Nat.add_zero] at this
    have hℓ2 : 2 ≤ ℓ := by
      by_contra hlt2
      rw [show n - ℓ = n - 1 by omega, getD_last_eq_getLast hbs.1 0, hlast2] at hbs_nl
      exact absurd hbs_nl (by decide)
    have hD'_nl : D'.getD (n - ℓ) 0 = 2 := by rw [hD'_lt _ (by omega), hbs_nl]; rfl
    have hebar_le := (hM.2 ((D'.take (n - ℓ + 1)).flatMap wBlock).length).2
    rw [show negWord (phiWord d) = ebar from rfl, hebar_eq,
      shift_cons_flatMap_wBlock_of_one 0 (by simp [D', n]; omega) (Or.inr hD'_nl),
      hd_pad, seqLe_one_flatMap_iff] at hebar_le
    have hmatch : ∀ i, i + 1 < k → i < ℓ - 2 →
        bs.getD i 0 = (D'.drop (n - ℓ + 1)).getD i 0 := fun i hik hi => by
      have heqi := hkeq (i + 1) hik
      rw [hL_get (i + 1) (by omega), hQ_get i (by omega)] at heqi
      rw [getD_drop, hD'_lt _ (by omega), show n - ℓ + 1 + i = n - ℓ + (i + 1) by omega]
      exact (dualBlock_eq_iff _ _).mp heqi
    refine not_seqLe_iff_seqLt.mpr ?_ hebar_le
    by_cases hk_small : k ≤ ℓ - 2
    · refine seqLt_flatMap_wBlock_of_diff (k := k - 1) (by omega) (by simp [D', n]; omega)
        (fun i hi => hmatch i (by omega) (by omega)) ?_
      rw [hL_get k (by omega), show k = (k - 1) + 1 by omega, hQ_get (k - 1) (by omega)] at hklt
      rw [getD_drop, hD'_lt _ (by omega), show n - ℓ + 1 + (k - 1) = n - ℓ + (k - 1 + 1) by omega]
      exact (dualBlock_lt_iff _ _).mp hklt
    · have hk_ge : ℓ ≤ k := by
        by_contra hlt_l
        rw [hL_get k (by omega), show n - ℓ + k = n - 1 by omega, getD_last_eq_getLast hbs.1 0,
          hlast2] at hklt
        have := (Q.getD k 0).isLt; omega
      refine seqLt_flatMap_wBlock_of_diff (k := ℓ - 2) (by omega) (by simp [D', n]; omega)
        (fun i hi => hmatch i (by omega) hi) ?_
      have heql := hkeq (ℓ - 1) (by omega)
      rw [hL_get (ℓ - 1) (by omega), show n - ℓ + (ℓ - 1) = n - 1 by omega,
        getD_last_eq_getLast hbs.1 0, hlast2, show ℓ - 1 = (ℓ - 2) + 1 by omega,
        hQ_get (ℓ - 2) (by omega)] at heql
      rw [show bs.getD (ℓ - 2) 0 = 0 by simpa [dualBlock_vals] using (dualBlock_eq_iff 2 _).mp heql,
        show (D'.drop (n - ℓ + 1)).getD (ℓ - 2) 0 = 1 by
          rw [getD_drop, getD_append_right _ _ _ (by simp [n]; omega),
            show n - ℓ + 1 + (ℓ - 2) - (bs.dropLast.map dualBlock).length = 0 by simp [n]; omega]
          rfl]; decide

private lemma shift_psiWord_le_case_one {bs : List (Fin 3)} (hbs : ValidBlocks bs)
    (hne0 : bs ≠ [0]) (hM : HasPropertyM (blockWord bs)) (hlast0 : bs.getLast hbs.1 = 0) :
    ∀ j : ℕ, seqLe (shift j (padZero (psiWord (blockWord bs))))
      (padZero (psiWord (blockWord bs))) := by
  set d := blockWord bs; set ebar := negWord (phiWord d); set n := bs.length
  have hlen2 : 2 ≤ n := validBlocks_length_ge_two_of_last_zero hbs hne0 hlast0
  have hbs0 : bs.getD 0 0 = 2 := validBlocks_getD_zero hbs hne0
  have hdlast : d.getLastD 0 = 1 := by rw [blockWord_getLastD hbs.1, hlast0]; rfl
  set C : List (Fin 3) := bs.dropLast ++ [1]; set D : List (Fin 3) := bs.map dualBlock
  have hC_len : C.length = n := by simp [C, n]; omega
  have hd_eq : d = [1] ++ C.flatMap wBlock := by
    dsimp only [d]; rw [blockWord_def, getLastD_eq_getLast hbs.1 0, hlast0,
      show bs.flatMap wBlock = bs.dropLast.flatMap wBlock ++ [0, 0] by
        conv_lhs => rw [← List.dropLast_append_getLast hbs.1, hlast0]
        simp [List.flatMap_append, wBlock_vals]]
    simp [C, List.flatMap_append, wBlock_vals, blockEndDigit_vals, List.append_assoc]
  have hebar_eq : ebar = [0] ++ D.flatMap wBlock ++ [0] := by
    dsimp only [ebar, d]
    rw [phiWord_blockWord hbs, phiBlocks_def, negWord_negWord, getLastD_eq_getLast hbs.1 0, hlast0,
      flatMap_dual_eq]; simp [D, dualBlock_vals, blockEndDigit_vals]
  have hd'_eq : psiWord d = d ++ ebar.tail := by rw [psiWord_def, hdlast]; simp [ebar]
  have hd'_pad : padZero (psiWord d) = padZero ([1] ++ (C ++ D).flatMap wBlock) := by
    rw [hd'_eq, hebar_eq, hd_eq]
    simp only [List.cons_append, List.nil_append, List.tail_cons, List.flatMap_append]
    rw [show 1 :: (C.flatMap wBlock ++ (D.flatMap wBlock ++ [0])) =
      ([1] ++ (C.flatMap wBlock ++ D.flatMap wBlock)) ++ [0] by simp [List.append_assoc],
      padZero_append_zero]; rfl
  have hC_get (i : ℕ) (hi : i < n - 1) : C.getD i 0 = bs.getD i 0 := by
    rw [getD_append_left _ _ _ (by simp; omega), getD_dropLast _ _ hi]
  have hD_get (i : ℕ) (hi : i < n) : D.getD i 0 = dualBlock (bs.getD i 0) :=
    getD_map_of_lt _ _ 0 0 hi
  have hC0 : C.getD 0 0 = 2 := by rw [hC_get 0 (by omega), hbs0]
  have hD0 : D.getD 0 0 = 0 := by rw [hD_get 0 (by omega), hbs0]; rfl
  have hC_last : C.getD (n - 1) 0 = 1 := by rw [getD_append_right _ _ _ (by simp [n])]; simp [n]
  refine shift_concat_blocks_reduction (by simp [C]) (by simp [D, hbs.1]) hC0 hD0 hd'_eq
    (by rw [hd_eq]) hd'_pad (fun j => (hM.2 j).1)
    (by rw [psiWord_blockWord hbs]; exact blockWord_mem_bounds _)
    (by rw [psiWord_blockWord hbs]; rfl) (fun j hj => ?_) (fun j hj hj0 hdj => ?_)
    (fun ℓ hℓ1 hℓ_lt heq_drop hnot' => ?_)
  · conv_lhs => rw [hd'_eq]
    rw [show j = (j - d.length) + d.length by omega, ← shift_add, shift_padZero_append,
      show padZero ebar.tail = shift 1 (padZero ebar) by
        conv_rhs => rw [show ebar = [0] ++ ebar.tail by rw [hebar_eq]; rfl]
        exact (shift_padZero_append [0] _).symm, shift_add]
    exact seqLe_trans (hM.2 (j - d.length + 1)).2 (seqLe_blockWord_psiWord hbs)
  · have : d.length = (C.flatMap wBlock).length + 1 := by simp [hd_eq]
    exact ⟨by omega, by rw [← hdj, hd_eq, getD_append_right [1] _ _ (by simp; omega)]; rfl⟩
  · rw [hC_len] at hℓ_lt heq_drop hnot'; set L : List (Fin 3) := C.drop (n - ℓ) ++ D
    obtain ⟨k, hkD, hkeq, hklt⟩ := exists_diff_of_seqLt_flatMap_wBlock (by simp [L]) hnot'
    have hk0 : k ≠ 0 := fun h => by subst h; rw [hD0] at hklt; exact absurd hklt (by omega)
    have hL_get (i : ℕ) (hi : i < ℓ) : L.getD i 0 = C.getD (n - ℓ + i) 0 := by
      rw [getD_append_left _ _ _ (by simp [hC_len]; omega), getD_drop]
    have hC_nl : C.getD (n - ℓ) 0 = 0 := by
      have := hkeq 0 (by omega); rwa [hL_get 0 (by omega), Nat.add_zero, hD0] at this
    have hℓ2 : 2 ≤ ℓ := by
      by_contra hlt2
      rw [show n - ℓ = n - 1 by omega, hC_last] at hC_nl; exact absurd hC_nl (by decide)
    have hC_nlm1 : C.getD (n - ℓ - 1) 0 = 1 := by
      have h1 := congrArg (fun l => l.getD (n - ℓ - 1) 0) heq_drop
      rw [getD_drop, getD_take _ _ (by omega), show ℓ + (n - ℓ - 1) = n - 1 by omega, hC_last] at h1
      exact h1.symm
    have hD_nlm1 : D.getD (n - ℓ - 1) 0 = 1 := by
      rw [hD_get _ (by omega), ← hC_get _ (by omega), hC_nlm1]; rfl
    have hD_nl : D.getD (n - ℓ) 0 = 2 := by
      rw [hD_get _ (by omega), ← hC_get _ (by omega), hC_nl]; rfl
    have hebar_le := (hM.2 ((D.take (n - ℓ)).flatMap wBlock).length).2
    rw [show negWord (phiWord d) = ebar from rfl,
      show shift ((D.take (n - ℓ)).flatMap wBlock).length (padZero ebar) =
          padZero ([1] ++ (D.drop (n - ℓ)).flatMap wBlock) by
        rw [hebar_eq, padZero_append_zero]
        simpa [show n - ℓ - 1 + 1 = n - ℓ by omega] using
          shift_cons_flatMap_wBlock_of_one 0 (X := D) (r := n - ℓ - 1) (by simp [D, n]; omega)
            (Or.inl hD_nlm1),
      hd_eq, seqLe_one_flatMap_iff] at hebar_le
    have hmatch : ∀ i, i < k → i < ℓ - 1 → C.getD i 0 = (D.drop (n - ℓ)).getD i 0 := by
      intro i hik hi; cases i with
      | zero => rw [getD_drop, Nat.add_zero, hC0, hD_nl]
      | succ i =>
        have heqi := hkeq (i + 1) hik
        rw [hL_get (i + 1) (by omega), hC_get _ (by omega), hD_get _ (by omega)] at heqi
        rw [getD_drop, hD_get _ (by omega), hC_get _ (by omega)]
        exact (dualBlock_eq_iff _ _).mp heqi
    refine not_seqLe_iff_seqLt.mpr ?_ hebar_le
    by_cases hk_small : k ≤ ℓ - 2
    · refine seqLt_flatMap_wBlock_of_diff (k := k) (by omega) (by simp [D, n]; omega)
        (fun i hi => hmatch i hi (by omega)) ?_
      rw [hL_get k (by omega), hC_get _ (by omega), hD_get _ (by omega)] at hklt
      rw [getD_drop, hD_get _ (by omega), hC_get _ (by omega)]; exact (dualBlock_lt_iff _ _).mp hklt
    · refine seqLt_flatMap_wBlock_of_diff (k := ℓ - 1) (by omega) (by simp [D, n]; omega)
        (fun i hi => hmatch i (by omega) hi) ?_
      have hL_le_D : L.getD (ℓ - 1) 0 ≤ D.getD (ℓ - 1) 0 :=
        if h : k = ℓ - 1 then h ▸ hklt.le else (hkeq (ℓ - 1) (by omega)).le
      rw [hL_get (ℓ - 1) (by omega), show n - ℓ + (ℓ - 1) = n - 1 by omega,
        hC_last, hD_get _ (by omega)] at hL_le_D
      rw [hC_get _ (by omega), show (D.drop (n - ℓ)).getD (ℓ - 1) 0 = 2 by
        rw [getD_drop, show n - ℓ + (ℓ - 1) = n - 1 by omega, hD_get _ (by omega),
          getD_last_eq_getLast hbs.1 0, hlast0]; rfl]
      revert hL_le_D; generalize bs.getD (ℓ - 1) 0 = x; fin_cases x <;> decide

private lemma shift_take_zero_append_le {d ebar' d' : List ℤ} {c : ℕ}
    (hc : c < (negWord (phiWord d)).length) (hebar_c : (negWord (phiWord d)).getD c 0 = 1)
    (hd'0 : padZero d' 0 = 1) (hebar'_eq : ebar' = (negWord (phiWord d)).take c ++ [0] ++ d)
    (hM : HasPropertyM d) (hd_le_d' : seqLe (padZero d) (padZero d')) :
    ∀ j : ℕ, seqLe (shift j (padZero ebar')) (padZero d') := by
  intro j; set ebar := negWord (phiWord d)
  have htake_len : (ebar.take c).length = c := by simp; omega
  have hc0 : padZero ebar' c = 0 := by
    simp only [hebar'_eq, padZero_append, List.length_append, htake_len, List.length_singleton,
      ite_eq_left (show c < c + 1 by omega), ite_eq_right (show ¬(c < c) by omega), Nat.sub_self]
    rfl
  by_cases hj1 : j < c
  · refine seqLe_trans (Or.inr ⟨c - j, fun i hi => ?_, ?_⟩) (seqLe_trans (hM.2 j).2 hd_le_d')
    · have hij : i + j < c := by omega
      simp only [shift_apply, hebar'_eq, padZero_append, List.length_append, htake_len,
        List.length_singleton, ite_eq_left (show i + j < c + 1 by omega), ite_eq_left hij]
      exact getD_take ebar 0 hij
    · simp only [shift_apply, show c - j + j = c by omega, hc0]
      change (0 : ℤ) < ebar.getD c 0; rw [hebar_c]; decide
  · by_cases hj2 : j = c
    · refine Or.inr ⟨0, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
      simp only [shift_apply, Nat.zero_add, hj2, hc0, hd'0]; decide
    · rw [hebar'_eq, show j = (j - (c + 1)) + (ebar.take c ++ [0]).length by
          simp [htake_len]; omega,
        ← shift_add, shift_padZero_append]
      exact seqLe_trans (hM.2 (j - (c + 1))).1 hd_le_d'

private lemma shift_phi_psiWord_le {bs : List (Fin 3)} (hbs : ValidBlocks bs)
    (hne0 : bs ≠ [0]) (hM : HasPropertyM (blockWord bs)) :
    ∀ j : ℕ, seqLe (shift j (padZero (negWord (phiWord (psiWord (blockWord bs))))))
      (padZero (psiWord (blockWord bs))) := by
  set d := blockWord bs
  have hm4 : 4 ≤ d.length := blockWord_length_ge_four hbs.1
  have hebar_len : (negWord (phiWord d)).length = d.length := by
    rw [negWord_length, phiWord_length (Or.inr ⟨bs, hbs, rfl⟩)]
  have hd'0 : padZero (psiWord d) 0 = 1 := by rw [psiWord_blockWord hbs]; rfl
  have hphi' : phiWord (psiWord d) =
      if d.getLastD 0 = 0 then (phiWord d).take (d.length - 1) ++ [0] ++ negWord d
      else (phiWord d).take (d.length - 2) ++ [0] ++ negWord d := phiWord_psiWord hbs hne0
  have hdlast := blockWord_getLastD hbs.1
  rcases validBlocks_last_zero_or_two hbs with h0 | h2
  · have hbd : d.getLastD 0 = 1 := by rw [hdlast, h0]; rfl
    refine shift_take_zero_append_le (c := d.length - 2) (by omega) ?_ hd'0 (by
      rw [hphi', hbd]; simp [negWord_def, List.map_take])
      hM (seqLe_blockWord_psiWord hbs)
    set pre := ([0] : List ℤ) ++ (bs.dropLast.map dualBlock).flatMap wBlock
    have heq : negWord (phiWord d) = pre ++ [0, 1, 0] := by
      dsimp only [d, pre]
      rw [phiWord_blockWord hbs, phiBlocks_def, negWord_negWord, getLastD_eq_getLast hbs.1 0, h0,
        flatMap_dual_eq]
      conv_lhs => rw [← List.dropLast_append_getLast hbs.1, h0]
      simp [List.flatMap_append, wBlock_vals, dualBlock_vals, blockEndDigit_vals, List.append_assoc]
    have hlen_pre : pre.length = d.length - 3 := by
      have h := congrArg List.length heq; simp at h; omega
    rw [heq, getD_append_right _ _ _ (by omega), hlen_pre,
      show d.length - 2 - (d.length - 3) = 1 by omega]; rfl
  · have hbd : d.getLastD 0 = 0 := by rw [hdlast, h2]; rfl
    refine shift_take_zero_append_le (c := d.length - 1) (by omega) ?_ hd'0 (by
      rw [hphi', hbd]; simp [negWord_def, List.map_take])
      hM (seqLe_blockWord_psiWord hbs)
    set pre := ([0] : List ℤ) ++ (bs.map dualBlock).flatMap wBlock
    have heq : negWord (phiWord d) = pre ++ [1] := by
      dsimp only [d, pre]
      rw [phiWord_blockWord hbs, phiBlocks_def, negWord_negWord, getLastD_eq_getLast hbs.1 0, h2,
        flatMap_dual_eq]; simp [dualBlock_vals, blockEndDigit_vals]
    have hlen_pre : pre.length = d.length - 1 := by
      have h := congrArg List.length heq; simp at h; omega
    rw [heq, getD_append_right _ _ _ (by omega), hlen_pre, Nat.sub_self]; rfl

/-- Proposition 2.19 (`cacscades_preserve_prop_M`): the cascade map `ψ` preserves `ℳ_U` and maps
each lower endpoint `α_d^-` to the upper endpoint `α_{ψ(d)}^+`. -/
theorem cascades_preserve_prop_M {d : List ℤ} (hd : IsUnexceptionalM d) :
    IsUnexceptionalM (psiWord d) ∧ alphaMinus d = alphaPlus (psiWord d) := by
  rcases hd with ⟨hM, hne10, hne1001⟩
  rcases hM.1 with rfl | ⟨bs, hbs, rfl⟩
  · exact absurd rfl hne10
  · have hne0 : bs ≠ [0] := fun h => hne1001 (by rw [h]; rfl)
    have hne_exc := psiWord_ne_exceptional hbs
    have hshift1 : ∀ j, seqLe (shift j (padZero (psiWord (blockWord bs))))
        (padZero (psiWord (blockWord bs))) := by
      rcases validBlocks_last_zero_or_two hbs with h0 | h2
      · exact shift_psiWord_le_case_one hbs hne0 hM h0
      · exact shift_psiWord_le_case_zero hbs hne0 hM h2
    exact ⟨⟨⟨Or.inr ⟨psiBlocks bs hbs.1, validBlocks_psiBlocks hbs hne0, psiWord_blockWord hbs⟩,
      fun j => ⟨hshift1 j, shift_phi_psiWord_le hbs hne0 hM j⟩⟩,
      hne_exc.1, hne_exc.2⟩, alphaMinus_eq_alphaPlus_psiWord hbs⟩

/-- Iterates of the cascade map `ψ` stay inside `ℳ_U`. -/
theorem psiWord_iterate_mem {d : List ℤ} (hd : IsUnexceptionalM d) (n : ℕ) :
    IsUnexceptionalM (psiWord^[n] d) := by
  induction n with
  | zero => exact hd
  | succ n ih => rw [Function.iterate_succ_apply']; exact (cascades_preserve_prop_M ih).1

/-- Cascade intervals decrease strictly and are adjacent: `α_{ψ^{n+1}(d)}^- < α_{ψ^n(d)}^-` and
`α_{ψ^{n+1}(d)}^+ = α_{ψ^n(d)}^-`. -/
theorem alphaMinus_psiWord_antitone {d : List ℤ} (hd : IsUnexceptionalM d) (n : ℕ) :
    alphaMinus (psiWord^[n + 1] d) < alphaMinus (psiWord^[n] d) ∧
      alphaPlus (psiWord^[n + 1] d) = alphaMinus (psiWord^[n] d) := by
  have hstep := cascades_preserve_prop_M (psiWord_iterate_mem hd n)
  rw [Function.iterate_succ_apply']
  have hlt : alphaMinus (psiWord (psiWord^[n] d)) < alphaPlus (psiWord (psiWord^[n] d)) := by
    rcases hstep.1.1.1 with h10 | ⟨bs, hbs, hbw⟩
    · exact absurd h10 hstep.1.2.1
    · rw [hbw]; exact alphaMinus_lt_alphaPlus_blockWord hbs
  exact ⟨hstep.2 ▸ hlt, hstep.2.symm⟩

/-! ### Lemma 3.3 (word part): digit-count difference `𝔫(d)` -/

/-- `𝔫(10) = 0`. -/
theorem nCount_one_zero : nCount [1, 0] = 0 := by decide

private lemma count_negWord_neg_one (w : List ℤ) : (negWord w).count (-1) = w.count 1 := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    change ((-x) :: negWord xs).count (-1) = (x :: xs).count 1
    simp only [List.count_cons, beq_iff_eq, ih]
    by_cases hx : x = 1 <;> simp [hx, show (-x = -1) ↔ (x = 1) by omega]

private lemma count_flatMap_wBlock_one (bs : List (Fin 3)) :
    (bs.flatMap wBlock).count 1 = bs.count 1 + bs.count 2 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => fin_cases b <;> simp [wBlock_vals, ih] <;> omega

private lemma count_map_dualBlock (bs : List (Fin 3)) (a : Fin 3) :
    (bs.map dualBlock).count a = bs.count (dualBlock a) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.count_cons, ih, beq_iff_eq]
    have h : (dualBlock b = a) ↔ (b = dualBlock a) := by rw [eq_comm, dualBlock_eq_iff, eq_comm]
    by_cases hb : b = dualBlock a <;> simp [hb, h, dualBlock_dualBlock]

/-- Block-counting formula for `𝔫(d)` (line 1260). -/
theorem nCount_blockWord {bs : List (Fin 3)} (hbs : ValidBlocks bs) :
    nCount (blockWord bs) =
      1 + ((bs.dropLast.count 2 : ℕ) : ℤ) - ((bs.dropLast.count 0 : ℕ) : ℤ) := by
  rw [nCount_def, phiWord_blockWord hbs, phiBlocks_def, count_negWord_neg_one, flatMap_dual_eq,
    blockWord_def, getLastD_eq_getLast hbs.1 0]
  simp only [List.count_append, List.count_singleton, count_flatMap_wBlock_one, count_map_dualBlock,
    dualBlock_vals]
  have hcnt (a : Fin 3) : bs.count a = bs.dropLast.count a + ([bs.getLast hbs.1]).count a := by
    conv_lhs => rw [← List.dropLast_append_getLast hbs.1]
    rw [List.count_append]
  rw [hcnt 1, hcnt 2, hcnt 0]
  rcases validBlocks_last_zero_or_two hbs with h | h <;>
    · simp [h, dualBlock_vals, blockEndDigit_vals]; omega

/-- Lemma 3.3 (`freq_func_on_cascades`, word part): `𝔫(ψ(d)) = 1` for every `d ∈ ℳ_U`. -/
theorem nCount_psiWord {d : List ℤ} (hd : IsUnexceptionalM d) : nCount (psiWord d) = 1 := by
  rcases hd.1.1 with rfl | ⟨bs, hbs, rfl⟩
  · exact absurd rfl hd.2.1
  · have hne0 : bs ≠ [0] := fun h => hd.2.2 (by rw [h]; rfl)
    have hmap_ne : bs.map dualBlock ≠ [] := by simp [hbs.1]
    rw [psiWord_blockWord hbs, nCount_blockWord (validBlocks_psiBlocks hbs hne0)]
    unfold psiBlocks; split_ifs with h2
    · rw [List.dropLast_append_of_ne_nil hmap_ne, ← List.map_dropLast]
      have hcnt (a : Fin 3) : bs.count a = bs.dropLast.count a + ([2] : List (Fin 3)).count a := by
        conv_lhs => rw [← List.dropLast_append_getLast hbs.1, h2]
        rw [List.count_append]
      simp only [List.count_append, count_map_dualBlock, hcnt, dualBlock_vals]; simp; omega
    · rw [List.dropLast_append_of_ne_nil hmap_ne, ← List.map_dropLast]
      simp only [List.count_append, List.count_singleton, count_map_dualBlock, beq_iff_eq,
        dualBlock_vals, show (1 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
        ↓reduceIte]; omega

/-! ### Block position, valuation, and positivity of `Ξ(d)` -/

/-- Starting position `p(k+1) = 1 + len(w_{i_1} ⋯ w_{i_k})` of block `k` in `blockWord bs`. -/
def blockPos (bs : List (Fin 3)) (k : ℕ) : ℕ := 1 + ((bs.take k).flatMap wBlock).length

/-- Definitional unfolding lemma for `blockPos`. -/
lemma blockPos_def (bs : List (Fin 3)) (k : ℕ) :
    blockPos bs k = 1 + ((bs.take k).flatMap wBlock).length := rfl

private lemma flatMap_xiBlock_length (bs : List (Fin 3)) :
    (bs.flatMap xiBlock).length = (bs.flatMap wBlock).length := by
  simp only [List.length_flatMap]; congr 1
  exact List.map_congr_left fun i _ => by fin_cases i <;> rfl

private lemma wordVal_flatMap_xiBlock (bs : List (Fin 3)) :
    wordVal (bs.flatMap xiBlock) =
      ∑ k ∈ Finset.range bs.length,
        ((wBlock (bs.getD k 0)).length : ℝ) / β ^ (((bs.take k).flatMap wBlock).length + 2) := by
  induction bs using List.reverseRecOn with
  | nil => simp [wordVal_nil]
  | append_singleton bs b ih =>
    have hxi_b : wordVal (xiBlock b) = ((wBlock b).length : ℝ) / β ^ 2 := by
      fin_cases b <;> simp [xiBlock_vals, wBlock_vals, wordVal_def, Finset.sum_range_succ]
    rw [List.flatMap_append, List.flatMap_singleton, wordVal_append, flatMap_xiBlock_length,
      hxi_b, ih, List.length_append, List.length_singleton, Finset.sum_range_succ,
      getD_append_right _ _ _ le_rfl, Nat.sub_self, List.take_left, div_mul_div_comm,
      one_mul, ← pow_add]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by
      have hlt := Finset.mem_range.mp hk
      rw [getD_append_left _ _ _ hlt, List.take_append_of_le_length hlt.le]

/-- Block valuation formula for `Ξ(d)` (Equation (15) / Section 3.2). -/
theorem wordVal_XiWord_blockWord {bs : List (Fin 3)} (hbs : ValidBlocks bs) :
    wordVal (XiWord (blockWord bs)) =
      1 / β +
      (∑ k ∈ Finset.range bs.length,
        ((wBlock (bs.getD k 0)).length : ℝ) / β ^ (blockPos bs k + 2)) +
      1 / β ^ ((blockWord bs).length + 1) := by
  have hlen1 : (([1] : List ℤ) ++ bs.flatMap xiBlock).length = (bs.flatMap wBlock).length + 1 := by
    rw [List.length_append, List.length_singleton, flatMap_xiBlock_length]; omega
  rw [XiWord_blockWord hbs, wordVal_append ([1] ++ _), wordVal_append [1], wordVal_singleton,
    wordVal_flatMap_xiBlock, Finset.mul_sum, hlen1,
    show wordVal [0, 1] = 1 / β ^ 2 by simp [wordVal_def, Finset.sum_range_succ],
    show (blockWord bs).length = (bs.flatMap wBlock).length + 2 by simp [blockWord_def]]
  simp only [List.length_singleton, pow_one, Int.cast_one]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun k _ => by
      rw [div_mul_div_comm, one_mul, ← pow_succ', blockPos]; congr 2; omega
  · rw [div_mul_div_comm, one_mul, ← pow_add]

/-- Positivity `v(Ξ(d)) > 0` for every admissible block word `d ∈ ℬ`. -/
theorem wordVal_XiWord_pos {d : List ℤ} (hd : IsAdmissibleBlockForm d) :
    0 < wordVal (XiWord d) := by
  rcases hd with rfl | ⟨bs, hbs, rfl⟩
  · rw [show wordVal (XiWord [1, 0]) = 1 / β + 1 / β ^ 3 by
      simp [XiWord_one_zero, wordVal_def, Finset.sum_range_succ]]; positivity [β_pos]
  · rw [wordVal_XiWord_blockWord hbs]
    linarith [inv_β_pos, div_pos zero_lt_one (pow_pos β_pos ((blockWord bs).length + 1)),
      Finset.sum_nonneg (s := Finset.range bs.length) fun k _ =>
        div_nonneg (Nat.cast_nonneg (wBlock (bs.getD k 0)).length)
          (pow_nonneg β_pos.le (blockPos bs k + 2))]

/-! ### Equation (18): block expansion of `K_d` -/

private noncomputable def sumOnesPrefixVal (w : List ℤ) : ℝ :=
  ∑ t ∈ (Finset.range w.length).filter (fun t => w.getD t 0 = 1), wordVal (w.take t)
private lemma notMem_filter_range (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    n ∉ (Finset.range n).filter p := by simp
private lemma wordVal_append_zero (w : List ℤ) : wordVal (w ++ [0]) = wordVal w := by
  rw [wordVal_append, wordVal_singleton]; simp
private lemma filter_range_append_congr {α : Type*} (l : List α) (x d : α) (P : α → Prop)
    [DecidablePred P] :
    (Finset.range l.length).filter (fun k => P ((l ++ [x]).getD k d)) =
      (Finset.range l.length).filter (fun k => P (l.getD k d)) :=
  Finset.filter_congr fun k hk => by rw [getD_append_left _ _ _ (Finset.mem_range.mp hk)]
private lemma sum_filter_append_take {α : Type*} (l : List α) (x d : α) (P : α → Prop)
    [DecidablePred P] (F : List α → ℝ) :
    ∑ k ∈ (Finset.range l.length).filter (fun k => P ((l ++ [x]).getD k d)),
        F ((l ++ [x]).take (k + 1)) =
      ∑ k ∈ (Finset.range l.length).filter (fun k => P (l.getD k d)), F (l.take (k + 1)) := by
  rw [filter_range_append_congr l x d P]
  exact Finset.sum_congr rfl fun k hk => by
    rw [List.take_append_of_le_length
      (by have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega)]
private lemma sumOnesPrefixVal_append_singleton (w : List ℤ) (x : ℤ) :
    sumOnesPrefixVal (w ++ [x]) = sumOnesPrefixVal w + if x = 1 then wordVal w else 0 := by
  unfold sumOnesPrefixVal
  rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert,
    show (w ++ [x]).getD w.length 0 = x by rw [getD_append_right _ _ _ le_rfl, Nat.sub_self]; rfl]
  have hpre : ∑ t ∈ (Finset.range w.length).filter (fun t => (w ++ [x]).getD t 0 = 1),
      wordVal ((w ++ [x]).take t) =
      ∑ t ∈ (Finset.range w.length).filter (fun t => w.getD t 0 = 1), wordVal (w.take t) := by
    rw [filter_range_append_congr w x 0 (· = 1)]
    exact Finset.sum_congr rfl fun t ht => by
      rw [List.take_append_of_le_length (Finset.mem_range.mp (Finset.mem_filter.mp ht).1).le]
  split_ifs with hx
  · rw [Finset.sum_insert (notMem_filter_range _ _), List.take_left, hpre, add_comm]
  · rw [hpre, add_zero]
private lemma sumOnesPrefixVal_append_wBlock (p : List ℤ) (b : Fin 3) :
    sumOnesPrefixVal (p ++ wBlock b) =
      if b = 0 then sumOnesPrefixVal p else sumOnesPrefixVal p + wordVal p := by
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> decide
  rcases hb with rfl | rfl | rfl
  · rw [show p ++ wBlock 0 = (p ++ [0]) ++ [0] by simp [wBlock_vals],
      sumOnesPrefixVal_append_singleton, sumOnesPrefixVal_append_singleton]; simp
  · rw [show p ++ wBlock 1 = ((p ++ [0]) ++ [0]) ++ [1] by simp [wBlock_vals],
      sumOnesPrefixVal_append_singleton, sumOnesPrefixVal_append_singleton,
      sumOnesPrefixVal_append_singleton, wordVal_append_zero, wordVal_append_zero,
      wordVal_append_zero]; simp
  · rw [show p ++ wBlock 2 = (p ++ [0]) ++ [1] by simp [wBlock_vals],
      sumOnesPrefixVal_append_singleton, sumOnesPrefixVal_append_singleton,
      wordVal_append_zero]; simp
private lemma sumOnesPrefixVal_append_last3 (p : List ℤ) {t : List ℤ}
    (ht : t = [0, 0, 1] ∨ t = [0, 1, 0]) :
    sumOnesPrefixVal (p ++ t) = sumOnesPrefixVal p + wordVal p := by
  rcases ht with rfl | rfl
  · simpa [wBlock_vals] using sumOnesPrefixVal_append_wBlock p 1
  · rw [show p ++ [0, 1, 0] = (p ++ wBlock 2) ++ [0] by simp [wBlock_vals],
      sumOnesPrefixVal_append_singleton, sumOnesPrefixVal_append_wBlock]; simp

private lemma telescope_block_sum (a : ℤ) (v : List (Fin 3)) :
    sumOnesPrefixVal ([a] ++ v.flatMap wBlock) + wordVal ([a] ++ v.flatMap wBlock) =
      sumOnesPrefixVal [a] + wordVal [a] +
      ∑ k ∈ (Finset.range v.length).filter (fun k => v.getD k 0 = 1 ∨ v.getD k 0 = 2),
        wordVal ([a] ++ (v.take (k + 1)).flatMap wBlock) := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v b ih =>
    rw [List.flatMap_append, List.flatMap_singleton, ← List.append_assoc,
      sumOnesPrefixVal_append_wBlock, List.length_append, List.length_singleton,
      Finset.range_add_one, Finset.filter_insert,
      show (v ++ [b]).getD v.length 0 = b by rw [getD_append_right _ _ _ le_rfl, Nat.sub_self]; rfl]
    have hpre := sum_filter_append_take v b 0 (fun x => x = 1 ∨ x = 2)
      (fun l => wordVal ([a] ++ l.flatMap wBlock))
    by_cases hb0 : b = 0
    · subst hb0
      rw [show wordVal ([a] ++ v.flatMap wBlock ++ wBlock 0) = wordVal ([a] ++ v.flatMap wBlock) by
        rw [show [a] ++ v.flatMap wBlock ++ wBlock 0 = ([a] ++ v.flatMap wBlock ++ [0]) ++ [0] by
          simp [wBlock_vals], wordVal_append_zero, wordVal_append_zero]]
      simp only [↓reduceIte, show ¬((0 : Fin 3) = 1 ∨ (0 : Fin 3) = 2) by decide, hpre, ih]
    · have hb12 : b = 1 ∨ b = 2 := by fin_cases b <;> simp_all
      rw [ite_eq_right hb0, ite_eq_left hb12, Finset.sum_insert (notMem_filter_range _ _), hpre,
        show (v ++ [b]).take (v.length + 1) = v ++ [b] by
          rw [show v.length + 1 = (v ++ [b]).length by simp, List.take_length],
        List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]; linarith

private lemma sum_inv_pow_e_ones (u : List (Fin 3)) :
    ∑ k ∈ (Finset.range u.length).filter (fun k => u.getD k 0 = 0 ∨ u.getD k 0 = 1),
      (1 : ℝ) / β ^ (((u.take (k + 1)).flatMap wBlock).length + 2) =
      (1 / β) * wordVal ([0] ++ (u.map dualBlock).flatMap wBlock) := by
  induction u using List.reverseRecOn with
  | nil => simp [wordVal_singleton]
  | append_singleton u b ih =>
    rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert,
      List.map_append, List.map_singleton, List.flatMap_append, List.flatMap_singleton,
      ← List.append_assoc, wordVal_append,
      show (([0] : List ℤ) ++ (u.map dualBlock).flatMap wBlock).length =
        (u.flatMap wBlock).length + 1 by
          rw [List.length_append, List.length_singleton, dualBlock_flatMap_length]; omega,
      show (u ++ [b]).getD u.length 0 = b by rw [getD_append_right _ _ _ le_rfl, Nat.sub_self]; rfl]
    have hpre := sum_filter_append_take u b 0 (fun x => x = 0 ∨ x = 1)
      (fun l => (1 : ℝ) / β ^ ((l.flatMap wBlock).length + 2))
    have hβ : β ≠ 0 := β_ne_zero
    by_cases hb2 : b = 2
    · subst hb2
      rw [ite_eq_right (by decide : ¬((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1)), hpre,
        show wordVal (wBlock (dualBlock 2)) = 0 by
          simp [dualBlock_vals, wBlock_vals, wordVal_def, Finset.sum_range_succ], ih]; ring
    · have hb01 : b = 0 ∨ b = 1 := by fin_cases b <;> simp_all
      have hv : wordVal (wBlock (dualBlock b)) = 1 / β ^ (wBlock b).length := by
        rcases hb01 with rfl | rfl <;>
          simp [dualBlock_vals, wBlock_vals, wordVal_def, Finset.sum_range_succ]
      rw [ite_eq_left hb01, Finset.sum_insert (notMem_filter_range _ _), hpre,
        show (u ++ [b]).take (u.length + 1) = u ++ [b] by
          rw [show u.length + 1 = (u ++ [b]).length by simp, List.take_length],
        List.flatMap_append, List.flatMap_singleton, List.length_append, hv, ih,
        show (u.flatMap wBlock).length + (wBlock b).length + 2 =
          ((u.flatMap wBlock).length + 1) + (wBlock b).length + 1 by omega, pow_succ, pow_add]
      field_simp; ring

private lemma card_filter_getD_eq_count {α : Type*} [DecidableEq α] (l : List α) (a d : α) :
    ((Finset.range l.length).filter (fun i => l.getD i d = a)).card = l.count a := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert,
      List.count_append, List.count_singleton, filter_range_append_congr l x d (· = a),
      show (l ++ [x]).getD l.length d = x by rw [getD_append_right _ _ _ le_rfl, Nat.sub_self]; rfl]
    by_cases hxa : x = a
    · subst hxa; rw [ite_eq_left rfl, Finset.card_insert_of_notMem (notMem_filter_range _ _), ih]
      simp
    · rw [ite_eq_right hxa, ih]; simp [hxa]

/-- Equation (18) (`K_d`): explicit block expansion of `K_d` for `d = blockWord bs`. -/
theorem KConst_blockWord_eq {bs : List (Fin 3)} (hbs : ValidBlocks bs) :
    KConst (blockWord bs) =
      -1 +
      (∑ k ∈ (Finset.range (bs.length - 1)).filter (fun k => bs.getD k 0 = 2),
        wordVal ([1] ++ (bs.take (k + 1)).flatMap wBlock)) -
      (∑ k ∈ (Finset.range (bs.length - 1)).filter (fun k => bs.getD k 0 = 0),
        wordVal ([1] ++ (bs.take (k + 1)).flatMap wBlock)) +
      (1 / β) * wordVal ((blockWord bs).take ((blockWord bs).length - 3)) +
      1 / β ^ ((blockWord bs).length - 1) := by
  set d := blockWord bs; set e := phiWord d; set ebar := negWord e; set u := bs.dropLast
  set lb := bs.getLast hbs.1; set p1 : List ℤ := [1] ++ u.flatMap wBlock
  set p0 : List ℤ := [0] ++ (u.map dualBlock).flatMap wBlock
  let f (k : ℕ) := wordVal ([1] ++ (u.take (k + 1)).flatMap wBlock)
  let g (k : ℕ) := wordVal ([0] ++ ((u.take (k + 1)).map dualBlock).flatMap wBlock)
  let S12 := (Finset.range u.length).filter (fun k => u.getD k 0 = 1 ∨ u.getD k 0 = 2)
  let S01 := (Finset.range u.length).filter (fun k => u.getD k 0 = 0 ∨ u.getD k 0 = 1)
  let Se (a : Fin 3) := (Finset.range u.length).filter (fun k => u.getD k 0 = a)
  have hdec : bs = u ++ [lb] := (List.dropLast_append_getLast hbs.1).symm
  have hebar_len : ebar.length = d.length := by
    rw [negWord_length, phiWord_length (Or.inr ⟨bs, hbs, rfl⟩)]
  have hK2 : ∑ t ∈ (Finset.range d.length).filter (fun t => e.getD t 0 = -1),
      (1 + wordVal (e.take t)) = (ebar.count 1 : ℝ) - sumOnesPrefixVal ebar := by
    rw [show (Finset.range d.length).filter (fun t => e.getD t 0 = -1) =
          (Finset.range ebar.length).filter (fun t => ebar.getD t 0 = 1) by
        rw [hebar_len]; refine Finset.filter_congr fun t ht => ?_
        have hlt : t < e.length := by
          rw [← negWord_length e, hebar_len]; exact Finset.mem_range.mp ht
        rw [show ebar.getD t 0 = -e.getD t 0 from getD_map_of_lt (- ·) e 0 0 hlt]; omega,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_filter_getD_eq_count, sub_eq_add_neg]
    congr 1; unfold sumOnesPrefixVal; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => by
      rw [show ebar.take t = negWord (e.take t) by simp [ebar, negWord_def, List.map_take],
        wordVal_negWord, neg_neg]
  have hd_eq : d = p1 ++ (wBlock lb ++ [blockEndDigit lb]) := by
    change [1] ++ bs.flatMap wBlock ++ [blockEndDigit (bs.getLastD 0)] = _
    rw [getLastD_eq_getLast hbs.1 0, show bs.flatMap wBlock = u.flatMap wBlock ++ wBlock lb by
      conv_lhs => rw [hdec]
      simp [List.flatMap_append]]; simp [p1, lb, List.append_assoc]
  have hebar_eq : ebar = p0 ++ (wBlock (dualBlock lb) ++ [blockEndDigit (dualBlock lb)]) := by
    change negWord (phiWord (blockWord bs)) = _
    rw [phiWord_blockWord hbs, phiBlocks_def, negWord_negWord, getLastD_eq_getLast hbs.1 0,
      flatMap_dual_eq, show (bs.map dualBlock).flatMap wBlock =
        (u.map dualBlock).flatMap wBlock ++ wBlock (dualBlock lb) by
          conv_lhs => rw [hdec]
          simp [List.map_append, List.flatMap_append]]; simp [p0, lb, List.append_assoc]
  have hlast_t : (wBlock lb ++ [blockEndDigit lb] = [0, 0, 1] ∨
      wBlock lb ++ [blockEndDigit lb] = [0, 1, 0]) ∧
      (wBlock (dualBlock lb) ++ [blockEndDigit (dualBlock lb)] = [0, 0, 1] ∨
      wBlock (dualBlock lb) ++ [blockEndDigit (dualBlock lb)] = [0, 1, 0]) := by
    rcases validBlocks_last_zero_or_two hbs with h0 | h2
    · change lb = 0 at h0; rw [h0]; exact ⟨Or.inl rfl, Or.inr rfl⟩
    · change lb = 2 at h2; rw [h2]; exact ⟨Or.inr rfl, Or.inl rfl⟩
  have hlen_d : d.length = (u.flatMap wBlock).length + 4 := by
    rw [hd_eq]; rcases hlast_t.1 with h | h <;> rw [h] <;> simp [p1]
  have hcnt_e : ebar.count 1 = 1 + (u.count 0 + u.count 1) := by
    rw [hebar_eq]; rcases hlast_t.2 with h | h <;> rw [h] <;>
    · simp [p0, List.count_append, count_flatMap_wBlock_one, count_map_dualBlock, dualBlock_vals]
      omega
  have htel_d : sumOnesPrefixVal p1 + wordVal p1 = 1 / β + ∑ k ∈ S12, f k := by
    rw [show p1 = [1] ++ u.flatMap wBlock from rfl, telescope_block_sum 1 u,
      show sumOnesPrefixVal [1] = 0 by simp [sumOnesPrefixVal, Finset.sum_filter, wordVal_nil],
      wordVal_singleton]; simp [f, S12]
  have htel_e : sumOnesPrefixVal p0 + wordVal p0 = ∑ k ∈ S01, g k := by
    rw [show p0 = [0] ++ (u.map dualBlock).flatMap wBlock from rfl,
      telescope_block_sum 0 (u.map dualBlock), show sumOnesPrefixVal [0] + wordVal [0] = 0 by
        simp [sumOnesPrefixVal, Finset.sum_filter, wordVal_singleton], zero_add, List.length_map,
      Finset.filter_congr (s := Finset.range u.length)
        (q := fun k => u.getD k 0 = 0 ∨ u.getD k 0 = 1) fun k hk => by
          rw [getD_map_of_lt _ _ 0 0 (Finset.mem_range.mp hk)]
          generalize u.getD k 0 = x; fin_cases x <;> decide]
    exact Finset.sum_congr rfl fun k _ => by rw [← List.map_take]
  have hcard : ((u.count 0 + u.count 1 : ℕ) : ℝ) = ∑ k ∈ S01, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, show S01 = Se 0 ∪ Se 1 from Finset.filter_or ..,
      Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h0 h1 => by
        rw [h0] at h1; exact absurd h1 (by decide)),
      card_filter_getD_eq_count, card_filter_getD_eq_count]
  have he_comb : ∑ k ∈ S01, (1 - g k) = (∑ k ∈ S01, f k) + (1 / β) * wordVal p0 := by
    rw [show p0 = [0] ++ (u.map dualBlock).flatMap wBlock from rfl, ← sum_inv_pow_e_ones u,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by linarith [wordVal_prefix_sum (u.take (k + 1))]
  have hsplit (a b : Fin 3) (hab : a ≠ b) :
      ∑ k ∈ (Finset.range u.length).filter (fun k => u.getD k 0 = a ∨ u.getD k 0 = b), f k =
      (∑ k ∈ Se a, f k) + (∑ k ∈ Se b, f k) := by
    rw [Finset.filter_or, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ ha hb =>
      hab (ha.symm.trans hb))]
  have hsum_congr (a : Fin 3) : ∑ k ∈ Se a, f k =
      ∑ k ∈ (Finset.range (bs.length - 1)).filter (fun k => bs.getD k 0 = a),
        wordVal ([1] ++ (bs.take (k + 1)).flatMap wBlock) := by
    rw [show Se a = (Finset.range (bs.length - 1)).filter (fun k => bs.getD k 0 = a) by
      dsimp only [Se]; rw [List.length_dropLast]
      exact Finset.filter_congr fun k hk => by rw [getD_dropLast _ _ (Finset.mem_range.mp hk)]]
    exact Finset.sum_congr rfl fun k hk => by
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      dsimp only [f]; rw [show u.take (k + 1) = bs.take (k + 1) by
        change bs.dropLast.take (k + 1) = _
        rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left (by omega)]]
  have he_tail : (1 / β) * wordVal p0 =
      1 / β - (1 / β) * wordVal (d.take (d.length - 3)) - 1 / β ^ (d.length - 1) := by
    have hβ : β ≠ 0 := β_ne_zero
    have h1 : wordVal p0 = 1 - 1 / β ^ ((u.flatMap wBlock).length + 2) - wordVal p1 := by
      linarith [wordVal_prefix_sum u]
    rw [show d.take (d.length - 3) = p1 by
        rw [show d.length - 3 = p1.length by simp [p1, hlen_d], hd_eq, List.take_left],
      show d.length - 1 = ((u.flatMap wBlock).length + 2) + 1 by omega, pow_succ, h1]
    field_simp; ring
  change KConst d = _
  rw [show KConst d = sumOnesPrefixVal d - ((ebar.count 1 : ℝ) - sumOnesPrefixVal ebar) from
      congrArg (sumOnesPrefixVal d - ·) hK2,
    show sumOnesPrefixVal d = sumOnesPrefixVal p1 + wordVal p1 by
      rw [hd_eq]; exact sumOnesPrefixVal_append_last3 p1 hlast_t.1,
    show sumOnesPrefixVal ebar = sumOnesPrefixVal p0 + wordVal p0 by
      rw [hebar_eq]; exact sumOnesPrefixVal_append_last3 p0 hlast_t.2,
    htel_d, htel_e, hcnt_e,
    show ((1 + (u.count 0 + u.count 1) : ℕ) : ℝ) - ∑ k ∈ S01, g k = 1 + ∑ k ∈ S01, (1 - g k) by
      rw [Nat.cast_add, Nat.cast_one, hcard, Finset.sum_sub_distrib]; ring,
    he_comb,
    show ∑ k ∈ S12, f k = (∑ k ∈ Se 1, f k) + (∑ k ∈ Se 2, f k) from hsplit 1 2 (by decide),
    show ∑ k ∈ S01, f k = (∑ k ∈ Se 0, f k) + (∑ k ∈ Se 1, f k) from hsplit 0 1 (by decide),
    hsum_congr 2, hsum_congr 0, he_tail]; ring

/-! ### Equations (19)–(23): periodic block valuations -/

/-- Concatenate `ℓ` copies of a word `u`. -/
def repeatWord (u : List ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => u ++ repeatWord u n

private lemma wordVal_repeat_eq {u : List ℤ} {k : ℕ} {coeff : ℝ} (ℓ : ℕ)
    (hlen : u.length = k) (hk : k ≠ 0) (hc : wordVal u * (β ^ k / (β ^ k - 1)) = coeff) :
    wordVal (repeatWord u ℓ) = coeff * (1 - 1 / β ^ (k * ℓ)) := by
  have hβ : β ≠ 0 := β_ne_zero; have hsub : β ^ k - 1 ≠ 0 := by linarith [one_lt_pow₀ one_lt_β hk]
  rw [← hc]; induction ℓ with
  | zero => simp [repeatWord, wordVal_nil]
  | succ ℓ ih =>
    rw [repeatWord, wordVal_append, hlen, ih, show k * (ℓ + 1) = k + k * ℓ by ring, pow_add]
    have hβk : β ^ k ≠ 0 := pow_ne_zero _ hβ; have hβkl : β ^ (k * ℓ) ≠ 0 := pow_ne_zero _ hβ
    field_simp; ring

/-- Equation (19) (`comp1`): `v((0c)^ℓ) = (c/β)(1 - 1/β^{2ℓ})`. -/
theorem wordVal_repeat_0c (c : ℤ) (ℓ : ℕ) :
    wordVal (repeatWord [0, c] ℓ) = (c : ℝ) / β * (1 - 1 / β ^ (2 * ℓ)) :=
  wordVal_repeat_eq ℓ rfl (by decide) (by
    rw [show wordVal [0, c] = (c : ℝ) / β ^ 2 by simp [wordVal_def, Finset.sum_range_succ],
      show β ^ 2 - 1 = β by linarith [β_sq]]; have hβ := β_ne_zero; field_simp)

/-- Equation (20) (`comp2`): `v((00c)^ℓ) = (c/(2β))(1 - 1/β^{3ℓ})`. -/
theorem wordVal_repeat_00c (c : ℤ) (ℓ : ℕ) :
    wordVal (repeatWord [0, 0, c] ℓ) = (c : ℝ) / (2 * β) * (1 - 1 / β ^ (3 * ℓ)) :=
  wordVal_repeat_eq ℓ rfl (by decide) (by
    rw [show wordVal [0, 0, c] = (c : ℝ) / β ^ 3 by simp [wordVal_def, Finset.sum_range_succ],
      show β ^ 3 - 1 = 2 * β by linarith [β_cube]]; have hβ := β_ne_zero; field_simp)

/-- Equation (21) (`comp3`): `v((0c0)^ℓ) = (c/2)(1 - 1/β^{3ℓ})`. -/
theorem wordVal_repeat_0c0 (c : ℤ) (ℓ : ℕ) :
    wordVal (repeatWord [0, c, 0] ℓ) = (c : ℝ) / 2 * (1 - 1 / β ^ (3 * ℓ)) :=
  wordVal_repeat_eq ℓ rfl (by decide) (by
    rw [show wordVal [0, c, 0] = (c : ℝ) / β ^ 2 by simp [wordVal_def, Finset.sum_range_succ],
      show β ^ 3 - 1 = 2 * β by linarith [β_cube]]; have hβ := β_ne_zero; field_simp)

/-- Equation (22) (`comp4`): `v((000c)^ℓ) = (c/(β(β^2+1)))(1 - 1/β^{4ℓ})`. -/
theorem wordVal_repeat_000c (c : ℤ) (ℓ : ℕ) :
    wordVal (repeatWord [0, 0, 0, c] ℓ) = (c : ℝ) / (β * (β ^ 2 + 1)) * (1 - 1 / β ^ (4 * ℓ)) :=
  wordVal_repeat_eq ℓ rfl (by decide) (by
    have hβ := β_ne_zero; have hβ2 : β ^ 2 + 1 ≠ 0 := by positivity [β_pos]
    rw [show wordVal [0, 0, 0, c] = (c : ℝ) / β ^ 4 by simp [wordVal_def, Finset.sum_range_succ],
      show β ^ 4 - 1 = β * (β ^ 2 + 1) by nlinarith [β_sq, β_pow_four]]; field_simp)

/-- Equation (23) (`comp5`): `v((0c00)^ℓ) = (cβ/(β^2+1))(1 - 1/β^{4ℓ})`. -/
theorem wordVal_repeat_0c00 (c : ℤ) (ℓ : ℕ) :
    wordVal (repeatWord [0, c, 0, 0] ℓ) = (c : ℝ) * β / (β ^ 2 + 1) * (1 - 1 / β ^ (4 * ℓ)) :=
  wordVal_repeat_eq ℓ rfl (by decide) (by
    have hβ := β_ne_zero; have hβ2 : β ^ 2 + 1 ≠ 0 := by positivity [β_pos]
    rw [show wordVal [0, c, 0, 0] = (c : ℝ) / β ^ 2 by simp [wordVal_def, Finset.sum_range_succ],
      show β ^ 4 - 1 = β * (β ^ 2 + 1) by nlinarith [β_sq, β_pow_four]]; field_simp)

/-! ### Example 3.1: explicit frequency calculations for `1001` and `1010` -/

private lemma freq_4_5_aux {b : Fin 3} (hb : ValidBlocks [b])
    (hxi : XiWord (blockWord [b]) = [1, 0, 2, 0, 1]) :
    wordVal (XiWord (blockWord [b])) = 1 / β + 2 / β ^ 3 + 1 / β ^ 5 ∧
      KConst (blockWord [b]) = -(1 / β ^ 2) ∧
      1 + KConst (blockWord [b]) / (β * wordVal (XiWord (blockWord [b]))) = 4 / 5 := by
  have hβ : β ≠ 0 := β_ne_zero
  have hK : KConst (blockWord [b]) = -(1 / β ^ 2) := by
    have hlen : (blockWord [b]).length = 4 := by
      rcases validBlocks_last_zero_or_two hb with rfl | rfl <;> rfl
    rw [KConst_blockWord_eq hb, show (blockWord [b]).take ((blockWord [b]).length - 3) = [1] by
        rw [hlen]; rfl, hlen]
    simp only [List.length_singleton, Nat.sub_self, Finset.range_zero, Finset.filter_empty,
      Finset.sum_empty, wordVal_singleton, Int.cast_one, show 4 - 1 = 3 by rfl]
    field_simp; nlinarith [β_sq, β_cube]
  have hv : wordVal (XiWord (blockWord [b])) = 1 / β + 2 / β ^ 3 + 1 / β ^ 5 := by
    rw [hxi]; simp [wordVal_def, Finset.sum_range_succ]
  refine ⟨hv, hK, ?_⟩
  rw [hK, hv, show β * (1 / β + 2 / β ^ 3 + 1 / β ^ 5) = 5 / β ^ 2 by
    field_simp; nlinarith [β_sq, β_pow_four]]; field_simp; ring

/-- Example 3.1 (`freq_eg`, part 1): algebraic frequency calculation for `d = 1001`. -/
theorem example_freq_1001 :
    nCount [1, 0, 0, 1] = 1 ∧
    wordVal (XiWord [1, 0, 0, 1]) = 1 / β + 2 / β ^ 3 + 1 / β ^ 5 ∧
    KConst [1, 0, 0, 1] = -(1 / β ^ 2) ∧
    1 + KConst [1, 0, 0, 1] / (β * wordVal (XiWord [1, 0, 0, 1])) = 4 / 5 := by
  have h := freq_4_5_aux (b := 0) ⟨by decide, by decide, by simp⟩ (by decide)
  exact ⟨by decide, h.1, h.2.1, h.2.2⟩

/-- Example 3.1 (`freq_eg`, part 2): algebraic frequency calculation for `d = 1010`. -/
theorem example_freq_1010 :
    nCount [1, 0, 1, 0] = 1 ∧
    KConst [1, 0, 1, 0] = -(1 / β ^ 2) ∧
    1 + KConst [1, 0, 1, 0] / (β * wordVal (XiWord [1, 0, 1, 0])) = 4 / 5 := by
  have h := freq_4_5_aux (b := 2) ⟨by decide, by decide, by simp⟩ (by decide)
  exact ⟨by decide, h.2.1, h.2.2⟩

end Papers.arxiv_2301_08623
