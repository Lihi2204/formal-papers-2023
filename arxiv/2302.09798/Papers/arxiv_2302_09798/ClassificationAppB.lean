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

import Mathlib.Tactic.Ring

/-!
# Appendix B: Proof of Case (ii) of `thm_classification1`

This module formalizes Appendix B (`\label{appendix2}`) of Ye, Liu, Zhang, and Ge
(`arXiv:2302.09798`), characterizing when `|I₂(a ā v b) ∩ I₂(ā v b b̄)| = n' + 4` under the
non-excluded assumption `\label{eq_rsv}` (`¬ rsvCondition a b v`), using standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2302.09798».typeB_shift_not_typeA_iff_tableC1Pred`: exact characterization of
  Type-B and non-Type-A confusability for `a ā v` and `v b b̄` via `tableC1Pred`.
* `Papers.«arxiv-2302.09798».thm_classification1_part2`: Case (ii) of Theorem
  `\ref{thm_classification1}` (`L665`), proving `|I₂(a ā v b) ∩ I₂(ā v b b̄)| = n' + 4` iff
  `tableC1Pred a b v` under `¬ rsvCondition a b v`.
* `Papers.«arxiv-2302.09798».thm_classification1_part2_witness`: explicit non-vacuity witness
  for `a = 0, b = 0, v = [1, 1]`.

## Source correspondence

* `RC_2insertion.tex`: Table `\label{tb_thmC1}` (`L630–655`),
  Theorem `\label{thm_classification1}` Case (ii) (`L665`), Appendix B (`\label{appendix2}`,
  `L1361–1490`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_09798

/-! ### 1. Word-power, bit-count, and slice arithmetic helpers -/

private lemma cons_wordPow_pair {α : Type*} (a b : α) :
    ∀ k : ℕ, [a] ++ wordPow [b, a] k = wordPow [a, b] k ++ [a]
  | 0 => by simp
  | k + 1 => by
    calc [a] ++ wordPow [b, a] (k + 1)
        = [a, b] ++ ([a] ++ wordPow [b, a] k) := by rw [wordPow_succ_left]; rfl
      _ = [a, b] ++ (wordPow [a, b] k ++ [a]) := by rw [cons_wordPow_pair a b k]
      _ = wordPow [a, b] (k + 1) ++ [a] := by rw [wordPow_succ_left, List.append_assoc]

private lemma altWord_even_eq_wordPow (a : ZMod 2) {s : ℕ} (hs : s % 2 = 0) :
    List.altWord a (compBit a) s = wordPow [a, compBit a] (s / 2) := by
  rw [wordPow_pair_eq_altWord, show 2 * (s / 2) = s by omega]

private lemma altWord_odd_eq_wordPow (a : ZMod 2) {s : ℕ} (hs : s % 2 = 1) :
    List.altWord a (compBit a) s = wordPow [a, compBit a] (s / 2) ++ [a] := by
  rw [wordPow_pair_eq_altWord]
  nth_rw 1 [show s = 2 * (s / 2) + 1 by omega]
  rw [List.altWord_add]; simp [List.altWord_succ]

private lemma count_one_pair_comp (c : ZMod 2) :
    ([c, compBit c] : List (ZMod 2)).count 1 = 1 := by
  rcases zmod2_cases c with rfl | rfl <;> simp

private lemma eq_of_count_one_singleton {x y : ZMod 2}
    (h : ([x] : List (ZMod 2)).count 1 = ([y] : List (ZMod 2)).count 1) : x = y := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> simp at h ⊢

private lemma ite_mod_two_succ (w : ℕ) (x y : ZMod 2) :
    (if (w + 1) % 2 = 0 then x else y) = (if w % 2 = 0 then y else x) := by
  rcases Nat.mod_two_eq_zero_or_one w with h | h <;> simp [Nat.add_mod, h]

private lemma wordPow_pair_add_getElem?_zero (a : ZMod 2) (m : ℕ) :
    (wordPow [a, compBit a] m ++ [a])[0]? = some a := by
  cases m with
  | zero => simp
  | succ m => rw [wordPow_succ_left]; simp

private lemma wordPow_pair_add_getElem?_one_ne (a : ZMod 2) (m : ℕ) :
    (wordPow [a, compBit a] m ++ [a])[1]? ≠ some a := by
  cases m with
  | zero => simp
  | succ m => rw [wordPow_succ_left]; simp [compBit_ne a]

private lemma getElem?_wordPow_triple (x y z : ZMod 2) :
    ∀ (q p : ℕ), p < 3 * q →
      (wordPow [x, y, z] q)[p]? =
        some (if p % 3 = 0 then x else if p % 3 = 1 then y else z)
  | 0, _, hp => by omega
  | q + 1, p, hp => by
    rw [wordPow_succ_left]
    rcases lt_or_ge p 3 with hp3 | hp3
    · rw [List.getElem?_append_left (by simp; omega)]
      rcases p with _ | _ | _ | p
      · simp
      · simp
      · simp
      · omega
    · rw [List.getElem?_append_right (by simp; omega),
        show ([x, y, z] : List (ZMod 2)).length = 3 by simp]
      rw [getElem?_wordPow_triple x y z q (p - 3) (by omega)]
      have hm0 : (p - 3) % 3 = p % 3 := by omega
      simp [hm0]

private lemma getElem?_mid_of_eq {p v' s : List (ZMod 2)} {i : ℕ} (hi : i < v'.length) :
    (p ++ v' ++ s)[p.length + i]? = v'[i]? := by
  rw [List.append_assoc, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left hi]

private lemma getElem?_V_lt (a b : ZMod 2) (v : List (ZMod 2)) {i : ℕ}
    (hi : i < v.length + 2) :
    ([a, compBit a] ++ v ++ [b, compBit b])[i]? = ([a, compBit a] ++ v)[i]? :=
  List.getElem?_append_left (by simp; omega)

private lemma getElem?_V_shift2 (a b : ZMod 2) (v : List (ZMod 2)) {i j : ℕ}
    (hij : i = j + 2) :
    ([a, compBit a] ++ v ++ [b, compBit b])[i]? = (v ++ [b, compBit b])[j]? := by
  subst hij; rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp

private lemma list_getElem?_eq_at_prefix {α : Type*} (u r : List α) :
    (u ++ r)[u.length]? = r[0]? := by
  rw [List.getElem?_append_right (le_refl _), Nat.sub_self]

private lemma list_split_three {α : Type*} (v : List α) {s t : ℕ} (hst : s + t ≤ v.length) :
    v = v.take s ++ (v.drop s).take (v.length - t - s) ++ v.drop (v.length - t) := by
  have h1 : (v.take (v.length - t)).take s = v.take s :=
    List.take_take.trans (by simp [show min s (v.length - t) = s by omega])
  have h2 : (v.take (v.length - t)).drop s = (v.drop s).take (v.length - t - s) :=
    List.drop_take
  rw [← h1, ← h2, List.take_append_drop, List.take_append_drop]

private lemma getElem?_middle_slice {a b : ZMod 2} {v : List (ZMod 2)} {s t j : ℕ}
    (hj : j < v.length - t - s) :
    ((v.drop s).take (v.length - t - s))[j]? =
      ([a, compBit a] ++ v ++ [b, compBit b])[s + 2 + j]? := by
  rw [List.getElem?_take_of_lt hj, List.getElem?_drop,
    getElem?_V_shift2 a b v (by omega : s + 2 + j = (s + j) + 2),
    List.getElem?_append_left (by omega)]

private lemma prefix_altWord_of_shift {V : List (ZMod 2)} {a : ZMod 2} {s : ℕ}
    (h0 : V[0]? = some a) (h1 : V[1]? = some (compBit a))
    (hshift : ∀ i < s, V[i]? = V[i + 2]?) :
    ∀ i < s + 2, V[i]? = some (if i % 2 = 0 then a else compBit a) := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | _ | k
    · exact h0
    · exact h1
    · rw [← hshift k (by omega)]
      have hk := ih k (by omega) (by omega)
      have hmod : (k + 2) % 2 = k % 2 := by omega
      simpa [hmod] using hk

private lemma suffix_altWord_of_shift {V : List (ZMod 2)} {b : ZMod 2} {l t : ℕ}
    (hl : t ≤ l) (hVb : V[l + 2]? = some b) (hVbb : V[l + 3]? = some (compBit b))
    (hshift : ∀ j < t, V[l + 2 - t + j]? = V[l + 4 - t + j]?) :
    ∀ k ≤ t + 1, V[l + 3 - k]? = some (if k % 2 = 0 then compBit b else b) := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | d
    · simpa using hVbb
    · simpa using hVb
    · have hj : t - 1 - d < t := by omega
      have hs := hshift (t - 1 - d) hj
      rw [show l + 2 - t + (t - 1 - d) = l + 3 - (d + 2) by omega,
        show l + 4 - t + (t - 1 - d) = l + 3 - d by omega] at hs
      rw [hs]
      have ihd := ih d (by omega) (by omega)
      have hmod : (d + 2) % 2 = d % 2 := by omega
      simpa [hmod] using ihd

private lemma take_eq_altWord_of_prefix {a b : ZMod 2} {v : List (ZMod 2)} {s : ℕ}
    (hs : s ≤ v.length)
    (hpref : ∀ i < s + 2,
      ([a, compBit a] ++ v ++ [b, compBit b])[i]? =
        some (if i % 2 = 0 then a else compBit a)) :
    v.take s = List.altWord a (compBit a) s := by
  refine List.ext_getElem? fun i ↦ ?_
  rcases lt_or_ge i s with his | hsi
  · rw [List.getElem?_take_of_lt his]
    conv_rhs =>
      rw [List.getElem?_eq_getElem (by rw [List.length_altWord]; exact his),
        List.getElem_altWord]
    have hV := hpref (i + 2) (by omega)
    rw [getElem?_V_shift2 a b v rfl, List.getElem?_append_left (by omega)] at hV
    have hmod : (i + 2) % 2 = i % 2 := by omega
    simpa [hmod] using hV
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private lemma drop_eq_altWord_of_suffix {a b : ZMod 2} {v : List (ZMod 2)} {t : ℕ}
    (ht : t ≤ v.length)
    (hsuf : ∀ k ≤ t + 1,
      ([a, compBit a] ++ v ++ [b, compBit b])[v.length + 3 - k]? =
        some (if k % 2 = 0 then compBit b else b)) :
    (t % 2 = 0 → v.drop (v.length - t) = wordPow [b, compBit b] (t / 2)) ∧
      (t % 2 = 1 →
        v.drop (v.length - t) = wordPow [compBit b, b] (t / 2) ++ [compBit b]) := by
  have hunif : v.drop (v.length - t) =
      List.altWord (if t % 2 = 0 then b else compBit b)
        (if t % 2 = 0 then compBit b else b) t := by
    refine List.ext_getElem? fun i ↦ ?_
    rcases lt_or_ge i t with hi | hi
    · rw [List.getElem?_drop]
      conv_rhs =>
        rw [List.getElem?_eq_getElem (by rw [List.length_altWord]; exact hi),
          List.getElem_altWord]
      have hV := hsuf (t + 1 - i) (by omega)
      rw [getElem?_V_shift2 a b v (by omega : v.length + 3 - (t + 1 - i) = v.length - t + i + 2),
        List.getElem?_append_left (by omega)] at hV
      rw [hV]; congr 1
      rcases Nat.mod_two_eq_zero_or_one t with htm | htm <;>
        rcases Nat.mod_two_eq_zero_or_one i with him | him
      · simp [htm, him, show (t + 1 - i) % 2 ≠ 0 by omega]
      · simp [htm, him, show (t + 1 - i) % 2 = 0 by omega]
      · simp [htm, him, show (t + 1 - i) % 2 = 0 by omega]
      · simp [htm, him, show (t + 1 - i) % 2 ≠ 0 by omega]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  refine ⟨fun hte ↦ ?_, fun hto ↦ ?_⟩
  · rw [hunif]; simp [hte, altWord_even_eq_wordPow b hte]
  · rw [hunif]; simp [hto]
    have h := altWord_odd_eq_wordPow (compBit b) hto
    simpa [compBit_compBit] using h

private lemma getElem?_l2t_of_suffix {a b : ZMod 2} {v : List (ZMod 2)} {t : ℕ}
    (hsuf : ∀ k ≤ t + 1,
      ([a, compBit a] ++ v ++ [b, compBit b])[v.length + 3 - k]? =
        some (if k % 2 = 0 then compBit b else b)) :
    ([a, compBit a] ++ v ++ [b, compBit b])[v.length + 2 - t]? =
      some (if t % 2 = 0 then b else compBit b) := by
  have hV := hsuf (t + 1) (le_refl _)
  rw [show v.length + 3 - (t + 1) = v.length + 2 - t by omega] at hV
  rw [hV, ite_mod_two_succ]

private lemma shift_V_ends {a b : ZMod 2} {v u w m1 m2 : List (ZMod 2)}
    (hx : [a, compBit a] ++ v = u ++ m1 ++ w)
    (hy : v ++ [b, compBit b] = u ++ m2 ++ w)
    (hm : m1.length = m2.length) :
    u.length + w.length + m1.length = v.length + 2 ∧
      (∀ i < u.length,
        ([a, compBit a] ++ v ++ [b, compBit b])[i]? =
          ([a, compBit a] ++ v ++ [b, compBit b])[i + 2]?) ∧
      (∀ j < w.length,
        ([a, compBit a] ++ v ++ [b, compBit b])[v.length + 2 - w.length + j]? =
          ([a, compBit a] ++ v ++ [b, compBit b])[v.length + 4 - w.length + j]?) := by
  have hlen : u.length + w.length + m1.length = v.length + 2 := by
    have h := congrArg List.length hx
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    omega
  refine ⟨hlen, ?_, ?_⟩
  · intro i hi
    have hgx : ([a, compBit a] ++ v)[i]? = u[i]? := by
      rw [hx, List.append_assoc u m1 w, List.getElem?_append_left hi]
    have hgy : (v ++ [b, compBit b])[i]? = u[i]? := by
      rw [hy, List.append_assoc u m2 w, List.getElem?_append_left hi]
    rw [getElem?_V_lt a b v (by omega), hgx, ← hgy, getElem?_V_shift2 a b v rfl]
  · intro j hj
    have hlen_x : (u ++ m1).length = v.length + 2 - w.length := by
      simp only [List.length_append]; omega
    have hlen_y : (u ++ m2).length = v.length + 2 - w.length := by
      simp only [List.length_append, ← hm]; omega
    have hgx : ([a, compBit a] ++ v)[v.length + 2 - w.length + j]? = w[j]? := by
      rw [hx, ← hlen_x, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
    have hgy : (v ++ [b, compBit b])[v.length + 2 - w.length + j]? = w[j]? := by
      rw [hy, ← hlen_y, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
    rw [getElem?_V_lt a b v (by omega), hgx, ← hgy,
      getElem?_V_shift2 a b v (by omega : v.length + 4 - w.length + j =
        v.length + 2 - w.length + j + 2)]

private lemma V_endpoints (a b : ZMod 2) (v : List (ZMod 2)) :
    ([a, compBit a] ++ v ++ [b, compBit b])[0]? = some a ∧
      ([a, compBit a] ++ v ++ [b, compBit b])[1]? = some (compBit a) ∧
      ([a, compBit a] ++ v ++ [b, compBit b])[v.length + 2]? = some b ∧
      ([a, compBit a] ++ v ++ [b, compBit b])[v.length + 3]? = some (compBit b) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [List.getElem?_append_right (by simp),
      show v.length + 2 - ([a, compBit a] ++ v).length = 0 by simp]
    rfl
  · rw [List.getElem?_append_right (by simp),
      show v.length + 3 - ([a, compBit a] ++ v).length = 1 by simp]
    rfl

/-! ### 2. Forward implications (`eq_case1` and `eq_case2` → `tableC1Pred`) -/

private lemma eq_case1_implies_tableC1Pred {a b α β : ZMod 2} {v u v' w : List (ZMod 2)}
    (hx : [a, compBit a] ++ v = u ++ [α, compBit α] ++ v' ++ [β] ++ w)
    (hy : v ++ [b, compBit b] = u ++ [compBit α] ++ v' ++ [β, compBit β] ++ w) :
    tableC1Pred a b v := by
  have hβ : β = compBit α := by
    have hcx := congrArg (List.count 1) hx
    have hcy := congrArg (List.count 1) hy
    simp only [List.count_append] at hcx hcy
    rw [count_one_pair_comp a, count_one_pair_comp α] at hcx
    rw [count_one_pair_comp b, count_one_pair_comp β] at hcy
    exact eq_of_count_one_singleton (by omega)
  subst hβ
  have hm_len : ([α, compBit α] ++ v' ++ [compBit α]).length =
      ([compBit α] ++ v' ++ [compBit α, α]).length := by
    simp
  have hx' : [a, compBit a] ++ v = u ++ ([α, compBit α] ++ v' ++ [compBit α]) ++ w := by
    simpa only [List.append_assoc] using hx
  have hy' : v ++ [b, compBit b] = u ++ ([compBit α] ++ v' ++ [compBit α, α]) ++ w := by
    rw [compBit_compBit] at hy
    simpa only [List.append_assoc] using hy
  obtain ⟨hlen, hpref_shift, hsuf_shift⟩ := shift_V_ends hx' hy' hm_len
  have hm1_len : ([α, compBit α] ++ v' ++ [compBit α]).length = v'.length + 3 := by simp
  have hst : u.length + w.length + 1 ≤ v.length := by omega
  have hv'_len : v'.length = v.length - u.length - w.length - 1 := by omega
  obtain ⟨hV0, hV1, hVb, hVbb⟩ := V_endpoints a b v
  have hpref := prefix_altWord_of_shift hV0 hV1 hpref_shift
  have hsuf := suffix_altWord_of_shift (by omega : w.length ≤ v.length) hVb hVbb hsuf_shift
  have hVs : ([a, compBit a] ++ v ++ [b, compBit b])[u.length]? = some α := by
    rw [getElem?_V_lt a b v (by omega), hx, List.append_assoc u, List.append_assoc u,
      List.append_assoc u, list_getElem?_eq_at_prefix]
    rfl
  have hVs2 : ([a, compBit a] ++ v ++ [b, compBit b])[u.length + 2]? = some (compBit α) := by
    rw [getElem?_V_shift2 a b v rfl, hy, List.append_assoc u, List.append_assoc u,
      List.append_assoc u, list_getElem?_eq_at_prefix]
    rfl
  have hVl2t :
      ([a, compBit a] ++ v ++ [b, compBit b])[v.length + 2 - w.length]? =
        some (compBit α) := by
    have hlen_pre : (u ++ ([compBit α] ++ v')).length = v.length - w.length := by
      simp [hv'_len]; omega
    rw [getElem?_V_shift2 a b v (by omega : v.length + 2 - w.length = v.length - w.length + 2),
      hy']
    have hy'' : u ++ ([compBit α] ++ v' ++ [compBit α, α]) ++ w =
        (u ++ ([compBit α] ++ v')) ++ (compBit α :: α :: w) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hy'', ← hlen_pre, list_getElem?_eq_at_prefix]
    rfl
  have hmid_shift : ∀ j < v.length - u.length - w.length - 1,
      ([a, compBit a] ++ v ++ [b, compBit b])[u.length + 2 + j]? =
        ([a, compBit a] ++ v ++ [b, compBit b])[u.length + 3 + j]? := by
    intro j hj
    have hj' : j < v'.length := by omega
    have hx_split : [a, compBit a] ++ v = (u ++ [α, compBit α]) ++ v' ++ ([compBit α] ++ w) := by
      simpa only [List.append_assoc] using hx
    have hy_split : v ++ [b, compBit b] =
        (u ++ [compBit α]) ++ v' ++ ([compBit α, compBit (compBit α)] ++ w) := by
      simpa only [List.append_assoc] using hy
    have hlen_x : (u ++ [α, compBit α]).length = u.length + 2 := by simp
    have hlen_y : (u ++ [compBit α]).length = u.length + 1 := by simp
    have hgx : ([a, compBit a] ++ v)[u.length + 2 + j]? = v'[j]? := by
      rw [hx_split, ← hlen_x, getElem?_mid_of_eq hj']
    have hgy : (v ++ [b, compBit b])[u.length + 1 + j]? = v'[j]? := by
      rw [hy_split, ← hlen_y, getElem?_mid_of_eq hj']
    rw [getElem?_V_lt a b v (by omega), hgx, ← hgy,
      getElem?_V_shift2 a b v (by omega : u.length + 3 + j = (u.length + 1 + j) + 2)]
  have hconst : ∀ j ≤ v.length - u.length - w.length,
      ([a, compBit a] ++ v ++ [b, compBit b])[u.length + 2 + j]? = some (compBit α) := by
    intro j hj
    induction j with
    | zero => exact hVs2
    | succ k ih =>
      rcases lt_or_eq_of_le hj with hlt | heq
      · rw [show u.length + 2 + (k + 1) = u.length + 3 + k by omega,
          ← hmid_shift k (by omega)]
        exact ih (by omega)
      · rw [show u.length + 2 + (k + 1) = v.length + 2 - w.length by omega]
        exact hVl2t
  have hα_val : α = if u.length % 2 = 0 then a else compBit a :=
    Option.some.inj (hVs.symm.trans (hpref u.length (by omega)))
  have hb_eq : (if w.length % 2 = 0 then b else compBit b) = compBit α :=
    Option.some.inj ((getElem?_l2t_of_suffix hsuf).symm.trans hVl2t)
  have hv_take := take_eq_altWord_of_prefix (by omega : u.length ≤ v.length) hpref
  obtain ⟨hv_drop_even, hv_drop_odd⟩ :=
    drop_eq_altWord_of_suffix (by omega : w.length ≤ v.length) hsuf
  have hmid_rep :
      (v.drop u.length).take (v.length - w.length - u.length) =
        List.replicate (v.length - w.length - u.length) (compBit α) := by
    refine List.ext_getElem? fun j ↦ ?_
    rcases lt_or_ge j (v.length - w.length - u.length) with hj | hj
    · rw [getElem?_middle_slice (a := a) (b := b) hj, hconst j (by omega),
        List.getElem?_replicate]
      simp [hj]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have hv_split := list_split_three v (by omega : u.length + w.length ≤ v.length)
  rw [tableC1Pred_def]
  rcases Nat.mod_two_eq_zero_or_one u.length with hmod_s | hmod_s <;>
    rcases Nat.mod_two_eq_zero_or_one w.length with hmod_t | hmod_t
  · have hα : α = a := by simpa [hmod_s] using hα_val
    have hb : b = compBit a := by simpa [hmod_t, hα] using hb_eq
    have hab : a = compBit b := compBit_eq_iff.mp hb.symm
    have hv_t := hv_take.trans (altWord_even_eq_wordPow a hmod_s)
    have hv_d : v.drop (v.length - w.length) = wordPow [compBit a, a] (w.length / 2) := by
      rw [hv_drop_even hmod_t, hb, compBit_compBit]
    right
    refine ⟨hab, u.length / 2, v.length - w.length - u.length, w.length / 2,
      Or.inl ⟨by omega, ?_⟩⟩
    conv_lhs => rw [hv_split, hv_t, hmid_rep, hv_d]
    rw [hα]
  · have hα : α = a := by simpa [hmod_s] using hα_val
    have hcb : compBit b = compBit a := by simpa [hmod_t, hα] using hb_eq
    have hab : a = b := by
      have h := congrArg compBit hcb
      simpa [compBit_compBit] using h.symm
    have hv_t := hv_take.trans (altWord_even_eq_wordPow a hmod_s)
    have hv_d : v.drop (v.length - w.length) =
        [compBit a] ++ wordPow [a, compBit a] (w.length / 2) := by
      rw [hv_drop_odd hmod_t, ← hab, cons_wordPow_pair]
    left
    refine ⟨hab, u.length / 2, v.length - w.length - u.length + 1, w.length / 2,
      Or.inl ⟨by omega, ?_⟩⟩
    conv_lhs => rw [hv_split, hv_t, hmid_rep, hv_d]
    rw [hα]; simp only [List.replicate_succ', List.append_assoc]
  · have hα : α = compBit a := by simpa [hmod_s] using hα_val
    have hab : a = b := by
      have hb : b = compBit (compBit a) := by simpa [hmod_t, hα] using hb_eq
      rw [compBit_compBit] at hb; exact hb.symm
    have hv_t := hv_take.trans (altWord_odd_eq_wordPow a hmod_s)
    have hv_d : v.drop (v.length - w.length) = wordPow [a, compBit a] (w.length / 2) := by
      rw [hv_drop_even hmod_t, ← hab]
    left
    refine ⟨hab, u.length / 2, v.length - w.length - u.length + 1, w.length / 2,
      Or.inr (Or.inl ⟨by omega, ?_⟩)⟩
    conv_lhs => rw [hv_split, hv_t, hmid_rep, hv_d]
    rw [hα, compBit_compBit]
    simp only [List.replicate_succ, List.append_assoc, List.cons_append, List.nil_append]
  · have hα : α = compBit a := by simpa [hmod_s] using hα_val
    have hcb : compBit b = a := by simpa [hmod_t, hα, compBit_compBit] using hb_eq
    have hab : a = compBit b := hcb.symm
    have hv_t := hv_take.trans (altWord_odd_eq_wordPow a hmod_s)
    have hv_d : v.drop (v.length - w.length) =
        [a] ++ wordPow [compBit a, a] (w.length / 2) := by
      rw [hv_drop_odd hmod_t, ← hab, compBit_eq_iff.mp hab.symm, cons_wordPow_pair]
    right
    refine ⟨hab, u.length / 2, v.length - w.length - u.length + 2, w.length / 2,
      Or.inr (Or.inl ⟨by omega, ?_⟩)⟩
    conv_lhs => rw [hv_split, hv_t, hmid_rep, hv_d]
    rw [hα, compBit_compBit,
      show v.length - w.length - u.length + 2 =
        (v.length - w.length - u.length + 1) + 1 by omega,
      List.replicate_succ, List.replicate_succ']
    simp only [List.append_assoc, List.cons_append, List.nil_append]

private lemma eq_case2_implies_tableC1Pred {a b α β : ZMod 2} {v u v' w : List (ZMod 2)}
    (hx : [a, compBit a] ++ v = u ++ [compBit α] ++ v' ++ [β, compBit β] ++ w)
    (hy : v ++ [b, compBit b] = u ++ [α, compBit α] ++ v' ++ [β] ++ w) :
    tableC1Pred a b v := by
  have hβ : β = compBit α := by
    have hcx := congrArg (List.count 1) hx
    have hcy := congrArg (List.count 1) hy
    simp only [List.count_append] at hcx hcy
    rw [count_one_pair_comp a, count_one_pair_comp β] at hcx
    rw [count_one_pair_comp b, count_one_pair_comp α] at hcy
    exact eq_of_count_one_singleton (by omega)
  subst hβ
  have hm_len : ([compBit α] ++ v' ++ [compBit α, α]).length =
      ([α, compBit α] ++ v' ++ [compBit α]).length := by
    simp
  have hx' : [a, compBit a] ++ v = u ++ ([compBit α] ++ v' ++ [compBit α, α]) ++ w := by
    rw [compBit_compBit] at hx
    simpa only [List.append_assoc] using hx
  have hy' : v ++ [b, compBit b] = u ++ ([α, compBit α] ++ v' ++ [compBit α]) ++ w := by
    simpa only [List.append_assoc] using hy
  obtain ⟨hlen, hpref_shift, hsuf_shift⟩ := shift_V_ends hx' hy' hm_len
  have hm1_len : ([compBit α] ++ v' ++ [compBit α, α]).length = v'.length + 3 := by simp
  have hst : u.length + w.length + 1 ≤ v.length := by omega
  have hv'_len : v'.length = v.length - u.length - w.length - 1 := by omega
  obtain ⟨hV0, hV1, hVb, hVbb⟩ := V_endpoints a b v
  have hpref := prefix_altWord_of_shift hV0 hV1 hpref_shift
  have hsuf := suffix_altWord_of_shift (by omega : w.length ≤ v.length) hVb hVbb hsuf_shift
  have hVs : ([a, compBit a] ++ v ++ [b, compBit b])[u.length]? = some (compBit α) := by
    rw [getElem?_V_lt a b v (by omega), hx, List.append_assoc u, List.append_assoc u,
      List.append_assoc u, list_getElem?_eq_at_prefix]
    rfl
  have hVs2 : ([a, compBit a] ++ v ++ [b, compBit b])[u.length + 2]? = some α := by
    rw [getElem?_V_shift2 a b v rfl, hy, List.append_assoc u, List.append_assoc u,
      List.append_assoc u, list_getElem?_eq_at_prefix]
    rfl
  have hVs3 : ([a, compBit a] ++ v ++ [b, compBit b])[u.length + 3]? = some (compBit α) := by
    rw [getElem?_V_shift2 a b v rfl, hy, List.append_assoc u, List.append_assoc u,
      List.append_assoc u, List.getElem?_append_right (by simp)]
    simp
  have hVlt : ([a, compBit a] ++ v ++ [b, compBit b])[v.length - w.length]? =
      some (compBit α) := by
    have hlen_pre : (u ++ ([compBit α] ++ v')).length = v.length - w.length := by
      simp [hv'_len]; omega
    rw [getElem?_V_lt a b v (by omega), hx']
    have hx'' : u ++ ([compBit α] ++ v' ++ [compBit α, α]) ++ w =
        (u ++ ([compBit α] ++ v')) ++ (compBit α :: α :: w) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hx'', ← hlen_pre, list_getElem?_eq_at_prefix]
    rfl
  have hVlt3 : ([a, compBit a] ++ v ++ [b, compBit b])[v.length + 3 - w.length]? =
      some (compBit α) := by
    have hlen_pre : (u ++ ([α, compBit α] ++ v')).length = v.length + 1 - w.length := by
      simp [hv'_len]; omega
    rw [getElem?_V_shift2 a b v
        (by omega : v.length + 3 - w.length = v.length + 1 - w.length + 2), hy']
    have hy'' : u ++ ([α, compBit α] ++ v' ++ [compBit α]) ++ w =
        (u ++ ([α, compBit α] ++ v')) ++ (compBit α :: w) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hy'', ← hlen_pre, list_getElem?_eq_at_prefix]
    rfl
  have hα_val : α = if u.length % 2 = 0 then compBit a else a := by
    have hc : compBit α = if u.length % 2 = 0 then a else compBit a :=
      Option.some.inj (hVs.symm.trans (hpref u.length (by omega)))
    have hc' := congrArg compBit hc
    rw [compBit_compBit] at hc'
    rw [hc']; split_ifs <;> simp [compBit_compBit]
  have hVs1 : ([a, compBit a] ++ v ++ [b, compBit b])[u.length + 1]? = some α := by
    rw [hpref (u.length + 1) (by omega), ite_mod_two_succ, hα_val]
  have hst2 : u.length + w.length + 2 ≤ v.length := by
    by_contra hlt
    have hidx : v.length - w.length = u.length + 1 := by omega
    rw [hidx] at hVlt
    exact (ne_compBit α) (Option.some.inj (hVs1.symm.trans hVlt))
  have hper3_step : ∀ k ≤ v.length - u.length - w.length - 1,
      ([a, compBit a] ++ v ++ [b, compBit b])[u.length + 1 + k]? =
        ([a, compBit a] ++ v ++ [b, compBit b])[u.length + 1 + (k + 3)]? := by
    intro k hk
    rcases lt_or_eq_of_le hk with hlt | heq
    · have hk' : k < v'.length := by omega
      have hx_split : [a, compBit a] ++ v =
          (u ++ [compBit α]) ++ v' ++ ([compBit α, compBit (compBit α)] ++ w) := by
        simpa only [List.append_assoc] using hx
      have hy_split : v ++ [b, compBit b] =
          (u ++ [α, compBit α]) ++ v' ++ ([compBit α] ++ w) := by
        simpa only [List.append_assoc] using hy
      have hlen_x : (u ++ [compBit α]).length = u.length + 1 := by simp
      have hlen_y : (u ++ [α, compBit α]).length = u.length + 2 := by simp
      have hgx : ([a, compBit a] ++ v)[u.length + 1 + k]? = v'[k]? := by
        rw [hx_split, ← hlen_x, getElem?_mid_of_eq hk']
      have hgy : (v ++ [b, compBit b])[u.length + 2 + k]? = v'[k]? := by
        rw [hy_split, ← hlen_y, getElem?_mid_of_eq hk']
      rw [getElem?_V_lt a b v (by omega), hgx, ← hgy,
        getElem?_V_shift2 a b v (by omega : u.length + 1 + (k + 3) = (u.length + 2 + k) + 2)]
    · rw [show u.length + 1 + k = v.length - w.length by omega,
        show u.length + 1 + (k + 3) = v.length + 3 - w.length by omega, hVlt, hVlt3]
  have hper3 : ∀ j ≤ v.length - u.length - w.length + 2,
      ([a, compBit a] ++ v ++ [b, compBit b])[u.length + 1 + j]? =
        some (if j % 3 = 2 then compBit α else α) := by
    intro j hj
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases j with _ | _ | _ | d
      · exact hVs1
      · exact hVs2
      · exact hVs3
      · rw [← hper3_step d (by omega)]
        have ihd := ih d (by omega) (by omega)
        have hm3 : (d + 3) % 3 = d % 3 := by omega
        simpa [hm3] using ihd
  have hmod3 : (v.length - u.length - w.length) % 3 = 0 := by
    have hp := hper3 (v.length - u.length - w.length - 1) (by omega)
    rw [show u.length + 1 + (v.length - u.length - w.length - 1) =
        v.length - w.length by omega, hVlt] at hp
    have heq := Option.some.inj hp
    split_ifs at heq with hmod
    · omega
    · exact absurd heq (compBit_ne α)
  let q := (v.length - u.length - w.length) / 3
  have hq_eq : v.length - u.length - w.length = 3 * q := by omega
  have hq_pos : 1 ≤ q := by omega
  have hV_l2t_per :
      ([a, compBit a] ++ v ++ [b, compBit b])[v.length + 2 - w.length]? = some α := by
    have hp := hper3 (3 * q + 1) (by omega)
    have hm3 : (3 * q + 1) % 3 ≠ 2 := by omega
    rw [show u.length + 1 + (3 * q + 1) = v.length + 2 - w.length by omega,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hm3)] at hp
    exact hp
  have hb_eq : (if w.length % 2 = 0 then b else compBit b) = α :=
    Option.some.inj ((getElem?_l2t_of_suffix hsuf).symm.trans hV_l2t_per)
  have hv_take := take_eq_altWord_of_prefix (by omega : u.length ≤ v.length) hpref
  obtain ⟨hv_drop_even, hv_drop_odd⟩ :=
    drop_eq_altWord_of_suffix (by omega : w.length ≤ v.length) hsuf
  have hmid_per :
      (v.drop u.length).take (v.length - w.length - u.length) =
        wordPow [α, compBit α, α] q := by
    refine List.ext_getElem? fun p ↦ ?_
    rcases lt_or_ge p (3 * q) with hp | hp
    · rw [getElem?_middle_slice (a := a) (b := b) (by omega : p < v.length - w.length - u.length),
        show u.length + 2 + p = u.length + 1 + (p + 1) by omega,
        hper3 (p + 1) (by omega), getElem?_wordPow_triple α (compBit α) α q p hp]
      congr 1
      have hm : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases hm with h | h | h
      · simp [h, show (p + 1) % 3 ≠ 2 by omega]
      · simp [h, show (p + 1) % 3 = 2 by omega]
      · simp [h, show (p + 1) % 3 ≠ 2 by omega]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have hv_split := list_split_three v (by omega : u.length + w.length ≤ v.length)
  rw [tableC1Pred_def]
  rcases Nat.mod_two_eq_zero_or_one u.length with hmod_s | hmod_s <;>
    rcases Nat.mod_two_eq_zero_or_one w.length with hmod_t | hmod_t
  · have hα : α = compBit a := by simpa [hmod_s] using hα_val
    have hb : b = compBit a := by simpa [hmod_t, hα] using hb_eq
    have hab : a = compBit b := compBit_eq_iff.mp hb.symm
    have hv_t := hv_take.trans (altWord_even_eq_wordPow a hmod_s)
    have hv_d : v.drop (v.length - w.length) = wordPow [compBit a, a] (w.length / 2) := by
      rw [hv_drop_even hmod_t, hb, compBit_compBit]
    right
    refine ⟨hab, u.length / 2, q, w.length / 2, Or.inr (Or.inr (Or.inl ⟨hq_pos, ?_⟩))⟩
    rw [hv_split, hv_t, hmid_per, hv_d, hα, compBit_compBit]
  · have hα : α = compBit a := by simpa [hmod_s] using hα_val
    have hcb : compBit b = compBit a := by simpa [hmod_t, hα] using hb_eq
    have hab : a = b := by
      have h := congrArg compBit hcb
      simpa [compBit_compBit] using h.symm
    have hv_t := hv_take.trans (altWord_even_eq_wordPow a hmod_s)
    have hv_d : v.drop (v.length - w.length) =
        wordPow [compBit a, a] (w.length / 2) ++ [compBit a] := by
      rw [hv_drop_odd hmod_t, ← hab]
    left
    refine ⟨hab, u.length / 2, q, w.length / 2, Or.inr (Or.inr (Or.inl ⟨hq_pos, ?_⟩))⟩
    rw [hv_split, hv_t, hmid_per, hv_d, hα, compBit_compBit]
    simp only [List.append_assoc]
  · have hα : α = a := by simpa [hmod_s] using hα_val
    have hab : a = b := (by simpa [hmod_t, hα] using hb_eq : b = a).symm
    have hv_t := hv_take.trans (altWord_odd_eq_wordPow a hmod_s)
    have hv_d : v.drop (v.length - w.length) = wordPow [a, compBit a] (w.length / 2) := by
      rw [hv_drop_even hmod_t, ← hab]
    left
    refine ⟨hab, u.length / 2, q, w.length / 2, Or.inr (Or.inr (Or.inr ⟨hq_pos, ?_⟩))⟩
    rw [hv_split, hv_t, hmid_per, hv_d, hα]
  · have hα : α = a := by simpa [hmod_s] using hα_val
    have hcb : compBit b = a := by simpa [hmod_t, hα] using hb_eq
    have hab : a = compBit b := hcb.symm
    have hv_t := hv_take.trans (altWord_odd_eq_wordPow a hmod_s)
    have hv_d : v.drop (v.length - w.length) =
        wordPow [a, compBit a] (w.length / 2) ++ [a] := by
      rw [hv_drop_odd hmod_t, ← hab, compBit_eq_iff.mp hab.symm]
    right
    refine ⟨hab, u.length / 2, q, w.length / 2, Or.inr (Or.inr (Or.inr ⟨hq_pos, ?_⟩))⟩
    rw [hv_split, hv_t, hmid_per, hv_d, hα]
    simp only [List.append_assoc]

/-! ### 3. Converse (`tableC1Pred` → `TypeBConfusable ∧ ¬ TypeAConfusable`) -/

private lemma wordPow_pair_cons₂ {α : Type*} (a b : α) (k : ℕ) (r : List α) :
    wordPow [a, b] k ++ a :: b :: r = a :: b :: (wordPow [a, b] k ++ r) := by
  change wordPow [a, b] k ++ ([a, b] ++ r) = [a, b] ++ (wordPow [a, b] k ++ r)
  rw [← List.append_assoc, ← wordPow_succ, wordPow_succ_left, List.append_assoc]

private lemma wordPow_triple_cons₃ {α : Type*} (a b c : α) (k : ℕ) (r : List α) :
    wordPow [a, b, c] k ++ a :: b :: c :: r = a :: b :: c :: (wordPow [a, b, c] k ++ r) := by
  change wordPow [a, b, c] k ++ ([a, b, c] ++ r) = [a, b, c] ++ (wordPow [a, b, c] k ++ r)
  rw [← List.append_assoc, ← wordPow_succ, wordPow_succ_left, List.append_assoc]

private lemma wordPow_pair_cons₁ {α : Type*} (a b : α) (k : ℕ) (r : List α) :
    wordPow [a, b] k ++ a :: r = a :: (wordPow [b, a] k ++ r) := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [wordPow_succ_left, wordPow_succ_left [b, a]]
    simp only [List.cons_append, List.nil_append, ih]

private lemma replicate_cons {α : Type*} (c : α) (m : ℕ) (r : List α) :
    List.replicate m c ++ c :: r = c :: (List.replicate m c ++ r) := by
  induction m with
  | zero => simp
  | succ m ih => simp only [List.replicate_succ, List.cons_append, ih]

private lemma typeB_and_not_typeA_of_witness_inl {x y u v' w : List (ZMod 2)} {α : ZMod 2}
    (hv' : v'[0]? ≠ some α ∨ v'[1]? = some α)
    (hx : x = u ++ [α, compBit α] ++ v' ++ [compBit α] ++ w)
    (hy : y = u ++ [compBit α] ++ v' ++ [compBit α, α] ++ w) :
    TypeBConfusable x y ∧ ¬ List.TypeAConfusable x y := by
  subst hx hy
  have hrsv_false : ¬ rsvCondition α (compBit α) v' := by
    rw [rsvCondition_def]
    rintro (⟨heq, _⟩ | ⟨_, m, hm⟩)
    · exact absurd heq (ne_compBit α)
    · subst hm
      rcases hv' with h0 | h1
      · exact h0 (wordPow_pair_add_getElem?_zero α m)
      · exact wordPow_pair_add_getElem?_one_ne α m h1
  have hne :
      u ++ [α, compBit α] ++ v' ++ [compBit α] ++ w ≠
        u ++ [compBit α] ++ v' ++ [compBit α, α] ++ w := by
    intro heq
    have h0 := congrArg (·[u.length]?) heq
    rw [List.append_assoc u, List.append_assoc u, List.append_assoc u,
      List.getElem?_append_right (le_refl _),
      List.append_assoc u, List.append_assoc u, List.append_assoc u,
      List.getElem?_append_right (le_refl _)] at h0
    simp only [Nat.sub_self, List.cons_append, List.nil_append, List.getElem?_cons_zero,
      Option.some.injEq] at h0
    exact (ne_compBit α) h0
  refine ⟨?_, ?_⟩
  · rw [typeBConfusable_def]
    refine ⟨hne, by simp; omega, by simp; omega, u, v', w, α, compBit α, Or.inl ⟨rfl, ?_⟩⟩
    simp [compBit_compBit]
  · intro hA
    apply hrsv_false
    rw [← prop_summary_two u v' w α (compBit α)]
    simpa [compBit_compBit] using hA

private lemma typeB_and_not_typeA_of_witness {x y u v' w : List (ZMod 2)} {α : ZMod 2}
    (hv' : v'[0]? ≠ some α ∨ v'[1]? = some α)
    (hxy :
      (x = u ++ [α, compBit α] ++ v' ++ [compBit α] ++ w ∧
        y = u ++ [compBit α] ++ v' ++ [compBit α, α] ++ w) ∨
      (x = u ++ [compBit α] ++ v' ++ [compBit α, α] ++ w ∧
        y = u ++ [α, compBit α] ++ v' ++ [compBit α] ++ w)) :
    TypeBConfusable x y ∧ ¬ List.TypeAConfusable x y := by
  rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact typeB_and_not_typeA_of_witness_inl hv' hx hy
  · have h := typeB_and_not_typeA_of_witness_inl hv' hy hx
    exact ⟨h.1.symm, fun hA ↦ h.2 hA.symm⟩

private lemma getElem?_zero_replicate_ne (c : ZMod 2) (m : ℕ) :
    (List.replicate m (compBit c))[0]? ≠ some c := by
  cases m with
  | zero => simp
  | succ m => simp [compBit_ne c]

private lemma triple_mid_getElem?_one (c : ZMod 2) (q : ℕ) :
    ([c] ++ wordPow [c, compBit c, c] q ++ [c])[1]? = some c := by
  cases q with
  | zero => simp
  | succ q => rw [wordPow_succ_left]; simp

private lemma typeB_and_not_typeA_of_tableC1Pred {a b : ZMod 2} {v : List (ZMod 2)}
    (htab : tableC1Pred a b v) :
    TypeBConfusable ([a, compBit a] ++ v) (v ++ [b, compBit b]) ∧
      ¬ List.TypeAConfusable ([a, compBit a] ++ v) (v ++ [b, compBit b]) := by
  rw [tableC1Pred_def] at htab
  rcases htab with ⟨rfl, i, j, k, hrow⟩ | ⟨hab, i, j, k, hrow⟩
  · rcases hrow with ⟨hj, rfl⟩ | ⟨hj, rfl⟩ | ⟨hj, rfl⟩ | ⟨hj, rfl⟩
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
      refine typeB_and_not_typeA_of_witness (Or.inl (getElem?_zero_replicate_ne a m))
        (u := wordPow [a, compBit a] i) (w := [compBit a] ++ wordPow [a, compBit a] k)
        (Or.inl ⟨?_, ?_⟩)
      · rw [show m + 2 = (m + 1) + 1 by omega, List.replicate_succ', List.replicate_succ']
        simp only [List.append_assoc, List.cons_append, List.nil_append,
          wordPow_pair_cons₂, replicate_cons]
      · rw [show m + 2 = (m + 1) + 1 by omega, List.replicate_succ, List.replicate_succ']
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
          replicate_cons, wordPow_pair_cons₁]
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
      have hv' : (List.replicate m a)[0]? ≠ some (compBit a) := by
        simpa [compBit_compBit] using getElem?_zero_replicate_ne (compBit a) m
      refine typeB_and_not_typeA_of_witness (Or.inl hv')
        (u := wordPow [a, compBit a] i ++ [a]) (w := wordPow [a, compBit a] k) (α := compBit a)
        (Or.inl ⟨?_, ?_⟩)
      · rw [show m + 2 = (m + 1) + 1 by omega, List.replicate_succ, List.replicate_succ',
          compBit_compBit]
        simp only [List.append_assoc, List.cons_append, List.nil_append,
          wordPow_pair_cons₂, replicate_cons]
      · rw [show m + 2 = (m + 1) + 1 by omega, List.replicate_succ, List.replicate_succ',
          compBit_compBit]
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
          replicate_cons, wordPow_pair_cons₂]
    · obtain ⟨q, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
      refine typeB_and_not_typeA_of_witness (Or.inr (triple_mid_getElem?_one (compBit a) q))
        (u := wordPow [a, compBit a] i) (w := wordPow [compBit a, a] k ++ [compBit a])
        (α := compBit a) (Or.inr ⟨?_, ?_⟩)
      · rw [compBit_compBit, wordPow_succ [compBit a, a, compBit a] q]
        simp only [List.append_assoc, List.cons_append, List.nil_append,
          wordPow_pair_cons₂, wordPow_triple_cons₃]
      · rw [compBit_compBit, wordPow_succ_left [compBit a, a, compBit a] q]
        simp only [List.append_assoc, List.cons_append, List.nil_append,
          wordPow_pair_cons₂]
    · obtain ⟨q, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
      refine typeB_and_not_typeA_of_witness (Or.inr (triple_mid_getElem?_one a q))
        (u := wordPow [a, compBit a] i ++ [a]) (w := wordPow [a, compBit a] k) (α := a)
        (Or.inr ⟨?_, ?_⟩)
      · rw [wordPow_succ [a, compBit a, a] q]
        simp only [List.append_assoc, List.cons_append, List.nil_append,
          wordPow_pair_cons₂, wordPow_triple_cons₃]
      · rw [wordPow_succ_left [a, compBit a, a] q]
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
          wordPow_pair_cons₂]
  · obtain rfl : b = compBit a := by rw [hab, compBit_compBit]
    rw [compBit_compBit]
    rcases hrow with ⟨hj, rfl⟩ | ⟨hj, rfl⟩ | ⟨hj, rfl⟩ | ⟨hj, rfl⟩
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      refine typeB_and_not_typeA_of_witness (Or.inl (getElem?_zero_replicate_ne a m))
        (u := wordPow [a, compBit a] i) (w := wordPow [compBit a, a] k) (α := a)
        (Or.inl ⟨?_, ?_⟩)
      · rw [List.replicate_succ']
        simp only [List.append_assoc, List.cons_append, List.nil_append,
          wordPow_pair_cons₂, replicate_cons]
      · rw [List.replicate_succ]
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
          replicate_cons, wordPow_pair_cons₂]
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
      have hv' : (List.replicate m a)[0]? ≠ some (compBit a) := by
        simpa [compBit_compBit] using getElem?_zero_replicate_ne (compBit a) m
      refine typeB_and_not_typeA_of_witness (Or.inl hv')
        (u := wordPow [a, compBit a] i ++ [a]) (w := [a] ++ wordPow [compBit a, a] k)
        (α := compBit a) (Or.inl ⟨?_, ?_⟩)
      · rw [show m + 3 = (m + 2) + 1 by omega, List.replicate_succ',
          show m + 2 = (m + 1) + 1 by omega, List.replicate_succ', List.replicate_succ,
          compBit_compBit]
        simp only [List.append_assoc, List.cons_append, List.nil_append,
          wordPow_pair_cons₂, replicate_cons]
      · rw [show m + 3 = (m + 2) + 1 by omega, List.replicate_succ',
          show m + 2 = (m + 1) + 1 by omega, List.replicate_succ', List.replicate_succ,
          compBit_compBit]
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
          replicate_cons, wordPow_pair_cons₁]
    · obtain ⟨q, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
      refine typeB_and_not_typeA_of_witness (Or.inr (triple_mid_getElem?_one (compBit a) q))
        (u := wordPow [a, compBit a] i) (w := wordPow [compBit a, a] k) (α := compBit a)
        (Or.inr ⟨?_, ?_⟩)
      · rw [compBit_compBit, wordPow_succ [compBit a, a, compBit a] q]
        simp only [List.append_assoc, List.cons_append, List.nil_append,
          wordPow_pair_cons₂, wordPow_triple_cons₃]
      · rw [compBit_compBit, wordPow_succ_left [compBit a, a, compBit a] q]
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
          wordPow_pair_cons₂]
    · obtain ⟨q, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
      refine typeB_and_not_typeA_of_witness (Or.inr (triple_mid_getElem?_one a q))
        (u := wordPow [a, compBit a] i ++ [a]) (w := [a] ++ wordPow [compBit a, a] k)
        (α := a) (Or.inr ⟨?_, ?_⟩)
      · rw [wordPow_succ [a, compBit a, a] q]
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
          wordPow_triple_cons₃, wordPow_pair_cons₁]
      · rw [wordPow_succ_left [a, compBit a, a] q]
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
          wordPow_triple_cons₃, wordPow_pair_cons₁]

/-! ### 4. Main classification theorems (`\ref{thm_classification1}` Case (ii)) -/

/-- Exact equivalence between Type-B (and non-Type-A) confusability of `a ā v` with `v b b̄`
and the eight structural families `tableC1Pred a b v`. -/
theorem typeB_shift_not_typeA_iff_tableC1Pred (a b : ZMod 2) (v : List (ZMod 2)) :
    TypeBConfusable ([a, compBit a] ++ v) (v ++ [b, compBit b]) ∧
        ¬ List.TypeAConfusable ([a, compBit a] ++ v) (v ++ [b, compBit b]) ↔
      tableC1Pred a b v := by
  constructor
  · rintro ⟨hB, _⟩
    rw [typeBConfusable_def] at hB
    rcases hB with ⟨_, _, _, u, v', w, α, β, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
    · exact eq_case1_implies_tableC1Pred hx hy
    · exact eq_case2_implies_tableC1Pred hx hy
  · exact typeB_and_not_typeA_of_tableC1Pred

/-- Case (ii) of `thm_classification1`: under `¬ rsvCondition a b v`, the intersection
`I₂(a ā v b) ∩ I₂(ā v b b̄)` has cardinality `|a ā v b| + 4` if and only if
`tableC1Pred a b v` holds. -/
theorem thm_classification1_part2 (a b : ZMod 2) (v : List (ZMod 2))
    (hrsv : ¬ rsvCondition a b v) :
    (List.insertionBall ([a, compBit a] ++ v ++ [b]) 2 ∩
        List.insertionBall ([compBit a] ++ v ++ [b, compBit b]) 2).card =
        ([a, compBit a] ++ v ++ [b]).length + 4 ↔
      tableC1Pred a b v := by
  let x := [a, compBit a] ++ v ++ [b]
  let y := [compBit a] ++ v ++ [b, compBit b]
  have hxy_len : x.length = y.length := by simp [x, y]
  have hxy_ne : x ≠ y := by
    intro heq
    have h0 := congrArg (·[0]?) heq
    simp [x, y, ne_compBit a] at h0
  have hB : TypeBConfusable x y := by
    rw [typeBConfusable_def]
    exact ⟨hxy_ne, hxy_len, by simp [x], [], v, [], a, b,
      Or.inl ⟨by simp [x], by simp [y]⟩⟩
  have hnA : ¬ List.TypeAConfusable x y := by
    intro hA
    apply hrsv
    rw [← prop_summary_two [] v [] a b]
    simpa [x, y, List.append_assoc] using hA
  have h1 : (List.insertionBall x 1 ∩ List.insertionBall y 1).card = 1 :=
    (cor_summary rfl hxy_len.symm hxy_ne).2.1.mpr ⟨hB, hnA⟩
  rw [(lem_basecase2_base a b v h1).2.2.2.2.1]
  exact typeB_shift_not_typeA_iff_tableC1Pred a b v

/-- Non-vacuity witness for `thm_classification1_part2`: `a = 0`, `b = 0`, `v = [1, 1]`
satisfies `¬ rsvCondition`, `tableC1Pred`, and intersection cardinality `5 + 4 = 9`. -/
theorem thm_classification1_part2_witness :
    ¬ rsvCondition 0 0 [1, 1] ∧ tableC1Pred 0 0 [1, 1] ∧
      (List.insertionBall ([0, compBit 0] ++ [1, 1] ++ [0]) 2 ∩
        List.insertionBall ([compBit 0] ++ [1, 1] ++ [0, compBit 0]) 2).card =
        ([0, compBit 0] ++ [1, 1] ++ [0]).length + 4 := by
  have hrsv : ¬ rsvCondition 0 0 [1, 1] := by
    rw [rsvCondition_def]
    rintro (⟨_, m, hm⟩ | ⟨hc, _⟩)
    · rcases m with _ | _ | m
      · simp at hm
      · simp [wordPow_succ] at hm
      · have hl := congrArg List.length hm
        simp at hl
    · simp at hc
  have htab : tableC1Pred 0 0 [1, 1] := by
    rw [tableC1Pred_def]
    left; refine ⟨rfl, 0, 2, 0, Or.inl ⟨le_rfl, ?_⟩⟩
    simp
  exact ⟨hrsv, htab, (thm_classification1_part2 0 0 [1, 1] hrsv).mpr htab⟩

end Papers.arxiv_2302_09798
