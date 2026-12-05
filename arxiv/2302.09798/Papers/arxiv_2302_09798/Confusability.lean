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

public import Papers.arxiv_2302_09798.BallAPI

/-!
# Section 3 Type-A / Type-B Confusability and `|I₁(x) ∩ I₁(y)| = 1` Two-Ball Bounds

This module formalizes Section 3 (`\label{sec_first}`) through Lemma `\label{lem_basecase2}` of
Ye, Liu, Zhang, and Ge (`arXiv:2302.09798`): Type-A and Type-B confusability, their mutual
relationship (`\label{prop_summary}`), `\label{examp_typAtypB}`, `\label{lem_typA}`,
`\label{lem_typB}`, `\label{cor_summary}`, and `\label{lem_basecase2}`.

## Main declarations

* `Papers.«arxiv-2302.09798».typeAConfusable_iff_isAlternating`, `lem_typA`,
  `typeAConfusable_cases_and_inter`: Definition `\ref{df_typA}`, Lemma `\ref{lem_typA}`, and
  the explicit cases (`L251–265`).
* `Papers.«arxiv-2302.09798».prop_summary_one`, `prop_summary_two`, `examp_typAtypB`:
  Proposition `\ref{prop_summary}` and Example `\ref{examp_typAtypB}`.
* `Papers.«arxiv-2302.09798».lem_typB`, `cor_summary`, `lem_basecase2_base`,
  `lem_basecase2_decomp`, `lem_basecase2`: Lemma `\ref{lem_typB}`, Corollary
  `\ref{cor_summary}`, and Lemma `\ref{lem_basecase2}`.

## Source correspondence

* `RC_2insertion.tex`: L236 (`\label{df_typA}`),
  L247 (`\label{lem_typA}`), L268 (`\label{df_typB}`), L274 (`\label{examp_typAtypB}`),
  L288 (`\label{prop_summary}`), L335 (`\label{lem_typB}`), L358 (`\label{cor_summary}`),
  L371 (`\label{lem_basecase2}`).
-/

public section

namespace Papers.arxiv_2302_09798

/-! ### 1. Alternating words, Type-A confusability, and `lem_typA` -/

theorem altWord_compBit_eq_succ_add {a : ZMod 2} :
    ∀ l : ℕ,
      List.altWord a (compBit a) (l + 3) =
        [a, compBit a] ++ List.altWord a (compBit a) l ++
          [if l % 2 = 0 then a else compBit a]
  | 0 => by simp [List.altWord_succ]
  | 1 => by simp [List.altWord_succ]
  | l + 2 => by
    have ih := altWord_compBit_eq_succ_add (a := a) l
    rw [show l + 2 + 3 = (l + 3) + 2 by omega, List.altWord_succ, List.altWord_succ]
    have hl : (l + 2) % 2 = l % 2 := by omega
    rw [hl]
    have hsplit : [a, compBit a] ++ List.altWord a (compBit a) (l + 2) =
        [a, compBit a] ++ ([a, compBit a] ++ List.altWord a (compBit a) l) := by
      rw [List.altWord_succ, List.altWord_succ]; rfl
    rw [hsplit]
    have hcons : a :: compBit a :: List.altWord a (compBit a) (l + 3) =
        [a, compBit a] ++ List.altWord a (compBit a) (l + 3) := rfl
    rw [hcons, ih]
    simp

theorem altWord_compBit_eq_succ_add_dual {a : ZMod 2} :
    ∀ l : ℕ,
      let b := if l % 2 = 0 then a else compBit a
      List.altWord (compBit a) a (l + 3) =
        [compBit a] ++ List.altWord a (compBit a) l ++ [b, compBit b]
  | 0 => by simp [List.altWord_succ]
  | 1 => by simp [List.altWord_succ]
  | l + 2 => by
    have ih := altWord_compBit_eq_succ_add_dual (a := a) l
    rw [show l + 2 + 3 = (l + 3) + 2 by omega,
      List.altWord_succ, List.altWord_succ]
    have hl : (l + 2) % 2 = l % 2 := by omega
    dsimp only; rw [hl]
    have hsplit : [a, compBit a] ++ List.altWord a (compBit a) l =
        List.altWord a (compBit a) (l + 2) := by
      rw [List.altWord_succ, List.altWord_succ]; rfl
    have hcons : compBit a :: a :: List.altWord (compBit a) a (l + 3) =
        [compBit a, a] ++ List.altWord (compBit a) a (l + 3) := rfl
    rw [hcons, ih, ← hsplit]
    simp

/-- Definition `\ref{df_typA}` (`L236`): `List.TypeAConfusable` on `ZMod 2` coincides with
the paper's alternating-block complementation definition `x = u w v`, `y = u w̄ v`. -/
theorem typeAConfusable_iff_isAlternating (x y : List (ZMod 2)) :
    List.TypeAConfusable x y ↔
      ∃ u v w : List (ZMod 2), 1 ≤ w.length ∧ IsAlternating w ∧
        x = u ++ w ++ v ∧ y = u ++ compWord w ++ v := by
  rw [List.typeAConfusable_iff]
  constructor
  · rintro ⟨u, v, a, b, k, hab, hk, rfl, rfl⟩
    obtain rfl : b = compBit a := zmod2_ne_iff_eq_compBit.mp hab
    refine ⟨u, v, List.altWord a (compBit a) k, by simpa using hk,
      isAlternating_altWord a k, rfl, ?_⟩
    rw [compWord_altWord, compBit_compBit]
  · rintro ⟨u, v, w, hlen, hw, rfl, rfl⟩
    rw [isAlternating_def] at hw
    rcases hw with ⟨a, hw⟩
    refine ⟨u, v, a, compBit a, w.length, ne_compBit a, hlen, ?_, ?_⟩
    · rw [← hw]
    · rw [hw, compWord_altWord, compBit_compBit, List.length_altWord]

/-- Words of equal length with Hamming distance `1` are Type-A confusable (`L242`). -/
theorem typeAConfusable_of_singleton_diff {x y : List (ZMod 2)} (hlen : x.length = y.length)
    (h1 : (Finset.univ.filter fun i : Fin x.length ↦ x[i.val] ≠ y[i.val]).card = 1) :
    List.TypeAConfusable x y := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
  have him : i ∈ Finset.univ.filter fun i : Fin x.length ↦ x[i.val] ≠ y[i.val] :=
    hi ▸ Finset.mem_singleton_self i
  have hne : x[i.val] ≠ y[i.val] := (Finset.mem_filter.mp him).2
  have heq_other : ∀ j : Fin x.length, j ≠ i → x[j.val] = y[j.val] := by
    intro j hj; by_contra hjn
    have hjm : j ∈ ({i} : Finset (Fin x.length)) :=
      hi ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjn⟩
    exact hj (Finset.mem_singleton.mp hjm)
  let u := x.take i.val
  let v := x.drop (i.val + 1)
  have hxu : x = u ++ [x[i.val]] ++ v := by
    rw [List.append_assoc, List.cons_append, List.nil_append,
      List.getElem_cons_drop i.isLt, List.take_append_drop]
  have hyu : y = u ++ [y[i.val]] ++ v := by
    refine List.ext_getElem (by simp [u, v, hlen]; omega) fun k hk1 hk2 ↦ ?_
    have hklen : k < x.length := by simpa [hlen] using hk1
    let kf : Fin x.length := ⟨k, hklen⟩
    have htake : u.length = i.val := List.length_take_of_le (Nat.le_of_lt i.isLt)
    have huv : (u ++ [y[i.val]]).length = i.val + 1 := by simp [htake]
    rcases Nat.lt_trichotomy k i.val with hlt | rfl | hgt
    · have hkf : kf ≠ i := Fin.ne_of_val_ne (Nat.ne_of_lt hlt)
      have hxy := heq_other kf hkf
      have h1' : k < (u ++ [y[i.val]]).length := by omega
      rw [List.getElem_append_left h1', List.getElem_append_left (by omega)]
      change y[k] = u[k]
      dsimp only [kf] at hxy
      rw [← hxy]; simp [u]
    · have h1' : i.val < (u ++ [y[i.val]]).length := by omega
      rw [List.getElem_append_left h1', List.getElem_append_right (Nat.le_of_eq htake)]
      simp [htake]
    · have hkf : kf ≠ i := Fin.ne_of_val_ne (Nat.ne_of_gt hgt)
      have hxy := heq_other kf hkf
      have h1' : (u ++ [y[i.val]]).length ≤ k := by omega
      have hk_v : k - (u ++ [y[i.val]]).length < v.length := by
        simp only [v, List.length_drop]; omega
      rw [List.getElem_append_right h1']
      change y[k] = v[k - (u ++ [y[i.val]]).length]
      dsimp only [kf] at hxy
      rw [← hxy]; simp [v, huv]; congr 1; omega
  exact (List.typeAConfusable_iff x y).mpr ⟨u, v, x[i.val], y[i.val], 1, hne, le_rfl,
    by simpa [List.altWord_succ] using hxu, by simpa [List.altWord_succ] using hyu⟩

/-- Lemma `\ref{lem_typA}` (`L247`): `|I₁(x) ∩ I₁(y)| = 2 ↔ TypeAConfusable x y`. -/
theorem lem_typA {n : ℕ} {x y : List (ZMod 2)} (hx : x.length = n) (hy : y.length = n)
    (hne : x ≠ y) :
    (List.insertionBall x 1 ∩ List.insertionBall y 1).card = 2 ↔ List.TypeAConfusable x y :=
  List.card_inter_insertionBall_eq_two_iff_typeAConfusable (hx.trans hy.symm) hne

/-- Explicit description of Type-A confusable pairs and `I₁(x) ∩ I₁(y)` (`L251–265`). -/
theorem typeAConfusable_cases_and_inter {x y : List (ZMod 2)} (h : List.TypeAConfusable x y) :
    (∃ (u w : List (ZMod 2)) (a : ZMod 2) (m : ℕ),
      x = u ++ wordPow [a, compBit a] (m + 1) ++ w ∧
      y = u ++ wordPow [compBit a, a] (m + 1) ++ w ∧
      List.insertionBall x 1 ∩ List.insertionBall y 1 =
        {u ++ wordPow [compBit a, a] (m + 1) ++ [compBit a] ++ w,
         u ++ wordPow [a, compBit a] (m + 1) ++ [a] ++ w}) ∨
    (∃ (u w : List (ZMod 2)) (a : ZMod 2) (m : ℕ),
      x = u ++ wordPow [a, compBit a] m ++ [a] ++ w ∧
      y = u ++ wordPow [compBit a, a] m ++ [compBit a] ++ w ∧
      List.insertionBall x 1 ∩ List.insertionBall y 1 =
        {u ++ wordPow [compBit a, a] (m + 1) ++ w,
         u ++ wordPow [a, compBit a] (m + 1) ++ w}) := by
  rw [List.typeAConfusable_iff] at h
  rcases h with ⟨u, w, a, b, k, hab, hk, rfl, rfl⟩
  obtain rfl : b = compBit a := zmod2_ne_iff_eq_compBit.mp hab
  have hinter := List.inter_insertionBall_one_eq_of_typeAConfusable (u := u) (v := w) hab hk
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
    left; refine ⟨u, w, a, m', ?_, ?_, ?_⟩
    · rw [wordPow_pair_eq_altWord, show 2 * (m' + 1) = m' + 1 + (m' + 1) by omega]
    · rw [wordPow_pair_eq_altWord, show 2 * (m' + 1) = m' + 1 + (m' + 1) by omega]
    · rw [hinter]
      have h1 : List.altWord a (compBit a) (m' + 1 + (m' + 1) + 1) =
          wordPow [a, compBit a] (m' + 1) ++ [a] := by
        rw [show m' + 1 + (m' + 1) + 1 = 2 * (m' + 1) + 1 by omega,
          List.altWord_add, wordPow_pair_eq_altWord]
        simp [List.altWord_succ]
      have h2 : List.altWord (compBit a) a (m' + 1 + (m' + 1) + 1) =
          wordPow [compBit a, a] (m' + 1) ++ [compBit a] := by
        rw [show m' + 1 + (m' + 1) + 1 = 2 * (m' + 1) + 1 by omega,
          List.altWord_add, wordPow_pair_eq_altWord]
        simp [List.altWord_succ]
      rw [h1, h2]; simp only [← List.append_assoc]; exact Finset.pair_comm _ _
  · right; refine ⟨u, w, a, m, ?_, ?_, ?_⟩
    · rw [List.altWord_add, wordPow_pair_eq_altWord,
        show (1 : ℕ) = 0 + 1 from rfl, List.altWord_succ, List.altWord_zero]
      simp [List.append_assoc]
    · rw [List.altWord_add, wordPow_pair_eq_altWord,
        show (1 : ℕ) = 0 + 1 from rfl, List.altWord_succ, List.altWord_zero]
      simp [List.append_assoc]
    · rw [hinter, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
        ← wordPow_pair_eq_altWord, ← wordPow_pair_eq_altWord]
      exact Finset.pair_comm _ _

private lemma getElem?_compWord_of_lt {w : List (ZMod 2)} {j : ℕ} (hj : j < w.length) :
    (compWord w)[j]? = some (compBit (w[j])) := by
  simp [compWord_def, hj]

theorem typeAConfusable_diff_interval {x y : List (ZMod 2)} (h : List.TypeAConfusable x y) :
    ∃ i k : ℕ, 1 ≤ k ∧ i + k ≤ x.length ∧
      ∀ j : ℕ, j < x.length → (x[j]? ≠ y[j]? ↔ i ≤ j ∧ j < i + k) := by
  rw [typeAConfusable_iff_isAlternating] at h
  rcases h with ⟨u, v, w, hwk, _, rfl, rfl⟩
  refine ⟨u.length, w.length, hwk, by simp, fun j hj ↦ ?_⟩
  have hcw : (compWord w).length = w.length := length_compWord w
  rcases Nat.lt_or_ge j u.length with hju | huj
  · rw [List.append_assoc, List.append_assoc,
      List.getElem?_append_left hju, List.getElem?_append_left hju]
    simp; omega
  · rcases Nat.lt_or_ge j (u.length + w.length) with hjw | hwj
    · have hjw' : j - u.length < w.length := by omega
      rw [List.append_assoc, List.append_assoc,
        List.getElem?_append_right huj, List.getElem?_append_right huj,
        List.getElem?_append_left hjw',
        List.getElem?_append_left (by omega : j - u.length < (compWord w).length),
        getElem?_compWord_of_lt hjw', List.getElem?_eq_getElem hjw']
      simp only [ne_eq, Option.some.injEq, ne_compBit, not_false_eq_true, true_iff]
      exact ⟨huj, hjw⟩
    · rw [List.append_assoc, List.append_assoc,
        List.getElem?_append_right huj, List.getElem?_append_right huj,
        List.getElem?_append_right (by omega : w.length ≤ j - u.length),
        List.getElem?_append_right (by omega : (compWord w).length ≤ j - u.length), hcw]
      simp; omega

private lemma typeBConfusable_diff_bounds {x y : List (ZMod 2)} (h : TypeBConfusable x y) :
    ∃ i j : ℕ, i + 2 ≤ j ∧ j < x.length ∧ j < y.length ∧ x[i]? ≠ y[i]? ∧ x[j]? ≠ y[j]? := by
  rw [typeBConfusable_def] at h
  rcases h with ⟨_, hlen, _, u, v, w, a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · refine ⟨u.length, u.length + v.length + 2, by omega, by simp; omega, by simp; omega, ?_, ?_⟩
    · simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [List.getElem?_append_right (le_refl _), List.getElem?_append_right (le_refl _)]
      simp [ne_compBit a]
    · simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hx_j : (u ++ a :: compBit a :: (v ++ b :: w))[u.length + v.length + 2]? = some b := by
        rw [List.getElem?_append_right (by omega),
          show u.length + v.length + 2 - u.length = v.length + 1 + 1 by omega,
          List.getElem?_cons_succ, List.getElem?_cons_succ,
          List.getElem?_append_right (le_refl _)]
        simp
      have hy_j : (u ++ compBit a :: (v ++ b :: compBit b :: w))[u.length + v.length + 2]? =
          some (compBit b) := by
        rw [List.getElem?_append_right (by omega),
          show u.length + v.length + 2 - u.length = (v.length + 1) + 1 by omega,
          List.getElem?_cons_succ, List.getElem?_append_right (by omega),
          show v.length + 1 - v.length = 1 by omega]
        simp
      rw [hx_j, hy_j]; simp [ne_compBit b]
  · refine ⟨u.length, u.length + v.length + 2, by omega, by simp; omega, by simp; omega, ?_, ?_⟩
    · simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [List.getElem?_append_right (le_refl _), List.getElem?_append_right (le_refl _)]
      simp [compBit_ne a]
    · simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hy_j : (u ++ a :: compBit a :: (v ++ b :: w))[u.length + v.length + 2]? = some b := by
        rw [List.getElem?_append_right (by omega),
          show u.length + v.length + 2 - u.length = v.length + 1 + 1 by omega,
          List.getElem?_cons_succ, List.getElem?_cons_succ,
          List.getElem?_append_right (le_refl _)]
        simp
      have hx_j : (u ++ compBit a :: (v ++ b :: compBit b :: w))[u.length + v.length + 2]? =
          some (compBit b) := by
        rw [List.getElem?_append_right (by omega),
          show u.length + v.length + 2 - u.length = (v.length + 1) + 1 by omega,
          List.getElem?_cons_succ, List.getElem?_append_right (by omega),
          show v.length + 1 - v.length = 1 by omega]
        simp
      rw [hx_j, hy_j]; simp [compBit_ne b]

/-! ### 2. Proposition `\ref{prop_summary}` and Example `\ref{examp_typAtypB}` -/

/-- Proposition `\ref{prop_summary}` part (1) (`L291–292`): Type-A confusable words
`x = u w v`, `y = u w̄ v` are Type-B confusable iff `w` is an alternating word of length `≥ 3`. -/
theorem prop_summary_one {u v w : List (ZMod 2)} (hw_ne : 1 ≤ w.length) (hw_alt : IsAlternating w) :
    TypeBConfusable (u ++ w ++ v) (u ++ compWord w ++ v) ↔
      (∃ m : ℕ, 2 ≤ m ∧ (w = wordPow [1, 0] m ∨ w = wordPow [0, 1] m)) ∨
        (∃ m : ℕ, 1 ≤ m ∧ (w = wordPow [1, 0] m ++ [1] ∨ w = wordPow [0, 1] m ++ [0])) := by
  have hge3_iff : 3 ≤ w.length ↔
      (∃ m : ℕ, 2 ≤ m ∧ (w = wordPow [1, 0] m ∨ w = wordPow [0, 1] m)) ∨
        (∃ m : ℕ, 1 ≤ m ∧ (w = wordPow [1, 0] m ++ [1] ∨ w = wordPow [0, 1] m ++ [0])) := by
    rw [isAlternating_def] at hw_alt
    rcases hw_alt with ⟨a, hw⟩
    constructor
    · intro h3
      rcases Nat.even_or_odd w.length with ⟨m, hm⟩ | ⟨m, hm⟩
      · left; refine ⟨m, by omega, ?_⟩
        rcases zmod2_cases a with rfl | rfl
        · right; rw [hw, hm, show m + m = 2 * m by omega, ← wordPow_pair_eq_altWord]; simp
        · left; rw [hw, hm, show m + m = 2 * m by omega, ← wordPow_pair_eq_altWord]; simp
      · right; refine ⟨m, by omega, ?_⟩
        rcases zmod2_cases a with rfl | rfl
        · right; rw [hw, hm, List.altWord_add, wordPow_pair_eq_altWord,
            show (1 : ℕ) = 0 + 1 from rfl, List.altWord_succ, List.altWord_zero]; simp
        · left; rw [hw, hm, List.altWord_add, wordPow_pair_eq_altWord,
            show (1 : ℕ) = 0 + 1 from rfl, List.altWord_succ, List.altWord_zero]; simp
    · rintro (⟨m, hm, rfl | rfl⟩ | ⟨m, hm, rfl | rfl⟩) <;> simp <;> omega
  rw [← hge3_iff]
  constructor
  · intro hB
    obtain ⟨i, j, hij, hx, hy, hxi, hxj⟩ := typeBConfusable_diff_bounds hB
    have hdiff : ∀ p : ℕ, p < (u ++ w ++ v).length →
        (u ++ w ++ v)[p]? ≠ (u ++ compWord w ++ v)[p]? →
        u.length ≤ p ∧ p < u.length + w.length := by
      intro p hp hne
      by_contra hnot
      have hcw : (compWord w).length = w.length := length_compWord w
      rcases lt_or_ge p u.length with hpu | hup
      · rw [List.append_assoc, List.append_assoc,
          List.getElem?_append_left hpu, List.getElem?_append_left hpu] at hne
        exact hne rfl
      · have hpw : u.length + w.length ≤ p := by omega
        rw [List.append_assoc, List.append_assoc,
          List.getElem?_append_right hup, List.getElem?_append_right hup,
          List.getElem?_append_right (by omega : w.length ≤ p - u.length),
          List.getElem?_append_right (by omega : (compWord w).length ≤ p - u.length), hcw] at hne
        exact hne rfl
    have hi := hdiff i (by omega) hxi
    have hj := hdiff j hx hxj
    omega
  · intro h3
    rw [isAlternating_def] at hw_alt
    rcases hw_alt with ⟨a, hw⟩
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le' h3
    let b : ZMod 2 := if l % 2 = 0 then a else compBit a
    have hw_eq : w = [a, compBit a] ++ List.altWord a (compBit a) l ++ [b] := by
      rw [hw, hl]; exact altWord_compBit_eq_succ_add l
    have hcw_eq : compWord w =
        [compBit a] ++ List.altWord a (compBit a) l ++ [b, compBit b] := by
      rw [hw, hl, compWord_altWord, compBit_compBit]
      exact altWord_compBit_eq_succ_add_dual l
    have hne : u ++ w ++ v ≠ u ++ compWord w ++ v := by
      intro heq
      have hweq := List.append_cancel_left (List.append_cancel_right heq)
      have h0 : w[0]? = (compWord w)[0]? := congrArg (·[0]?) hweq
      rw [hcw_eq, hw_eq] at h0; simp [ne_compBit a] at h0
    rw [typeBConfusable_def]
    refine ⟨hne, by simp, by simp; omega, u, List.altWord a (compBit a) l, v, a, b, Or.inl ⟨?_, ?_⟩⟩
    · rw [hw_eq]; simp [List.append_assoc]
    · rw [hcw_eq]; simp [List.append_assoc]

/-- Proposition `\ref{prop_summary}` part (2) (`L293–297`): Type-B confusable words
`x = u a ā v b w` and `y = u ā v b b̄ w` are Type-A confusable iff `rsvCondition a b v`. -/
theorem prop_summary_two (u v w : List (ZMod 2)) (a b : ZMod 2) :
    List.TypeAConfusable (u ++ [a, compBit a] ++ v ++ [b] ++ w)
        (u ++ [compBit a] ++ v ++ [b, compBit b] ++ w) ↔
      rsvCondition a b v := by
  let x := u ++ [a, compBit a] ++ v ++ [b] ++ w
  let y := u ++ [compBit a] ++ v ++ [b, compBit b] ++ w
  constructor
  · intro hA
    rw [typeAConfusable_iff_isAlternating] at hA
    rcases hA with ⟨u', w', c, hc_pos, hc_alt, hx_eq, hy_eq⟩
    have hx_eq' : x = u' ++ c ++ w' := hx_eq
    have hy_eq' : y = u' ++ compWord c ++ w' := hy_eq
    have hdiff_iff : ∀ p : ℕ, p < x.length →
        (x[p]? ≠ y[p]? ↔ u'.length ≤ p ∧ p < u'.length + c.length) := by
      intro p hp
      have hcw : (compWord c).length = c.length := length_compWord c
      rcases Nat.lt_or_ge p u'.length with hpu | hup
      · rw [hx_eq', hy_eq', List.append_assoc u' c w', List.append_assoc u' (compWord c) w',
          List.getElem?_append_left hpu, List.getElem?_append_left hpu]
        simp; omega
      · rcases Nat.lt_or_ge p (u'.length + c.length) with hpc | hcp
        · have hpc' : p - u'.length < c.length := by omega
          rw [hx_eq', hy_eq', List.append_assoc u' c w', List.append_assoc u' (compWord c) w',
            List.getElem?_append_right hup, List.getElem?_append_right hup,
            List.getElem?_append_left hpc',
            List.getElem?_append_left (by omega : p - u'.length < (compWord c).length),
            getElem?_compWord_of_lt hpc', List.getElem?_eq_getElem hpc']
          simp only [ne_eq, Option.some.injEq, ne_compBit, not_false_eq_true, true_iff]
          exact ⟨hup, hpc⟩
        · rw [hx_eq', hy_eq', List.append_assoc u' c w', List.append_assoc u' (compWord c) w',
            List.getElem?_append_right hup, List.getElem?_append_right hup,
            List.getElem?_append_right (by omega : c.length ≤ p - u'.length),
            List.getElem?_append_right (by omega : (compWord c).length ≤ p - u'.length), hcw]
          simp; omega
    have hu_eq : ∀ p < u.length, x[p]? = y[p]? := by
      intro p hp
      simp only [x, y, List.append_assoc]
      rw [List.getElem?_append_left hp, List.getElem?_append_left hp]
    have hx_at_u : x[u.length]? ≠ y[u.length]? := by
      simp only [x, y, List.append_assoc, List.getElem?_append_right (le_refl u.length),
        Nat.sub_self]
      simp [ne_compBit a]
    have h_u_le : u'.length ≤ u.length := by
      have := (hdiff_iff u.length (by simp [x])).mp hx_at_u
      exact this.1
    have h_le_u : u.length ≤ u'.length := by
      by_contra hlt
      have := (hdiff_iff u'.length (by simp [x]; omega)).mpr ⟨le_refl _, by omega⟩
      exact this (hu_eq u'.length (by omega))
    have hu_len : u'.length = u.length := Nat.le_antisymm h_u_le h_le_u
    have h_w_left : ∀ p, u.length + v.length + 3 ≤ p → p < x.length → x[p]? = y[p]? := by
      intro p hp1 hp2
      have hx_w : x = (u ++ [a, compBit a] ++ v ++ [b]) ++ w := rfl
      have hy_w : y = (u ++ [compBit a] ++ v ++ [b, compBit b]) ++ w := rfl
      rw [hx_w, hy_w,
        List.getElem?_append_right (by simp; omega),
        List.getElem?_append_right (by simp; omega)]
      simp only [List.length_append, List.length_cons, List.length_nil]
      congr 1; omega
    have hx_at_end : x[u.length + v.length + 2]? ≠ y[u.length + v.length + 2]? := by
      have hx_s : x = u ++ a :: compBit a :: (v ++ b :: w) := by
        simp [x, List.append_assoc]
      have hy_s : y = u ++ compBit a :: (v ++ b :: compBit b :: w) := by
        simp [y, List.append_assoc]
      rw [hx_s, hy_s,
        List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        show u.length + v.length + 2 - u.length = v.length + 1 + 1 by omega,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_append_right (le_refl _), List.getElem?_append_right (by omega)]
      simp [show v.length + 1 - v.length = 1 by omega, ne_compBit b]
    have h_end1 : u.length + v.length + 2 < u'.length + c.length :=
      ((hdiff_iff (u.length + v.length + 2) (by simp [x]; omega)).mp hx_at_end).2
    have h_end2 : u'.length + c.length ≤ u.length + v.length + 3 := by
      by_contra hgt
      have hlen_eq : x.length = u'.length + c.length + w'.length := by
        have h := congrArg List.length hx_eq'
        simp only [List.length_append] at h
        omega
      have hxlen : u'.length + c.length - 1 < x.length := by omega
      have hmem := (hdiff_iff (u'.length + c.length - 1) hxlen).mpr ⟨by omega, by omega⟩
      exact hmem (h_w_left (u'.length + c.length - 1) (by omega) hxlen)
    have hc_len : c.length = v.length + 3 := by omega
    have hu'_eq : u' = u := by
      have ht := congrArg (List.take u.length) hx_eq'
      simpa [x, hu_len, List.append_assoc] using ht.symm
    have hx_rest : [a, compBit a] ++ v ++ [b] ++ w = c ++ w' := by
      have h := hx_eq'
      rw [hu'_eq, List.append_assoc u c w'] at h
      have h' : u ++ ([a, compBit a] ++ v ++ [b] ++ w) = u ++ (c ++ w') := by
        simpa [x, List.append_assoc] using h
      exact List.append_cancel_left h'
    have hc_eq : [a, compBit a] ++ v ++ [b] = c := by
      have ht := congrArg (List.take ([a, compBit a] ++ v ++ [b]).length) hx_rest
      rw [List.take_left,
        show ([a, compBit a] ++ v ++ [b]).length = c.length by simp [hc_len],
        List.take_left] at ht
      exact ht
    rw [isAlternating_def] at hc_alt
    rcases hc_alt with ⟨d, hc_alt⟩
    have hd_eq : a = d := by
      have h0 := congrArg (·[0]?) (hc_eq.trans hc_alt)
      simp only [hc_len, List.altWord_succ, List.append_assoc, List.cons_append,
        List.getElem?_cons_zero, Option.some.injEq] at h0
      exact h0
    subst hd_eq
    have h_cw : c = [a, compBit a] ++ List.altWord a (compBit a) v.length ++
        [if v.length % 2 = 0 then a else compBit a] := by
      rw [hc_alt, hc_len]
      exact altWord_compBit_eq_succ_add v.length
    have h_alt := hc_eq.trans h_cw
    rw [List.append_assoc [a, compBit a] v [b],
      List.append_assoc [a, compBit a] (List.altWord a (compBit a) v.length) _] at h_alt
    have hvb := List.append_cancel_left h_alt
    have hv_eq : v = List.altWord a (compBit a) v.length := by
      have ht := congrArg (List.take v.length) hvb
      simpa using ht
    have hb_eq : b = if v.length % 2 = 0 then a else compBit a := by
      have hd := congrArg (List.drop v.length) hvb
      simpa using hd
    rw [rsvCondition_def]
    rcases Nat.even_or_odd v.length with ⟨m, hm⟩ | ⟨m, hm⟩
    · left; refine ⟨?_, m, ?_⟩
      · have hmod : v.length % 2 = 0 := by omega
        simp [hb_eq, hmod]
      · rw [hv_eq, hm, show m + m = 2 * m by omega, wordPow_pair_eq_altWord]
    · right; refine ⟨?_, m, ?_⟩
      · have hmod : v.length % 2 = 1 := by omega
        simp [hb_eq, hmod, compBit_compBit]
      · rw [hv_eq, hm, List.altWord_add, wordPow_pair_eq_altWord,
          show (1 : ℕ) = 0 + 1 from rfl, List.altWord_succ, List.altWord_zero]
        simp
  · intro hrsv
    rw [rsvCondition_def] at hrsv
    rcases hrsv with ⟨rfl, m, rfl⟩ | ⟨hab, m, rfl⟩
    · refine (List.typeAConfusable_iff x y).mpr
        ⟨u, w, a, compBit a, 2 * m + 3, ne_compBit a, by omega, ?_, ?_⟩
      · have h1 := altWord_compBit_eq_succ_add (a := a) (2 * m)
        simp only [Nat.mul_mod_right, ↓reduceIte, ← wordPow_pair_eq_altWord] at h1
        simpa [x, List.append_assoc] using congrArg (fun t ↦ u ++ t ++ w) h1.symm
      · have h2 := altWord_compBit_eq_succ_add_dual (a := a) (2 * m)
        simp only [Nat.mul_mod_right, ↓reduceIte, ← wordPow_pair_eq_altWord] at h2
        simpa [y, List.append_assoc] using congrArg (fun t ↦ u ++ t ++ w) h2.symm
    · obtain rfl : b = compBit a := by rw [hab, compBit_compBit]
      refine (List.typeAConfusable_iff x y).mpr
        ⟨u, w, a, compBit a, 2 * m + 4, ne_compBit a, by omega, ?_, ?_⟩
      · have h1 := altWord_compBit_eq_succ_add (a := a) (2 * m + 1)
        have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
        have hpow1 : List.altWord a (compBit a) (2 * m + 1) =
            wordPow [a, compBit a] m ++ [a] := by
          rw [List.altWord_add, wordPow_pair_eq_altWord,
            show (1 : ℕ) = 0 + 1 from rfl, List.altWord_succ, List.altWord_zero]
          simp
        rw [show 2 * m + 4 = (2 * m + 1) + 3 by omega, h1, hpow1]
        simp only [hmod, ↓reduceIte, x, List.append_assoc]
      · have h2 := altWord_compBit_eq_succ_add_dual (a := a) (2 * m + 1)
        have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
        have hpow1 : List.altWord a (compBit a) (2 * m + 1) =
            wordPow [a, compBit a] m ++ [a] := by
          rw [List.altWord_add, wordPow_pair_eq_altWord,
            show (1 : ℕ) = 0 + 1 from rfl, List.altWord_succ, List.altWord_zero]
          simp
        rw [show 2 * m + 4 = (2 * m + 1) + 3 by omega, h2, hpow1]
        simp only [hmod, ↓reduceIte, compBit_compBit, y, List.append_assoc]

/-- Example `\ref{examp_typAtypB}` (`L274`): concrete verification of all four witness pairs. -/
theorem examp_typAtypB :
    (List.TypeAConfusable ([1, 1, 1, 0, 1, 0, 1, 0] : List (ZMod 2))
        [1, 1, 0, 1, 0, 1, 1, 0] ∧
      TypeBConfusable [1, 1, 1, 0, 1, 0, 1, 0] [1, 1, 0, 1, 0, 1, 1, 0]) ∧
    (List.TypeAConfusable ([1, 1, 1, 0, 1, 0] : List (ZMod 2)) [1, 1, 0, 1, 1, 0] ∧
      ¬ TypeBConfusable [1, 1, 1, 0, 1, 0] [1, 1, 0, 1, 1, 0]) ∧
    (TypeBConfusable [1, 1, 1, 0, 1, 0, 0, 1, 1, 0] [1, 1, 0, 1, 0, 0, 1, 0, 1, 0] ∧
      ¬ List.TypeAConfusable ([1, 1, 1, 0, 1, 0, 0, 1, 1, 0] : List (ZMod 2))
        [1, 1, 0, 1, 0, 0, 1, 0, 1, 0]) ∧
    (¬ List.TypeAConfusable ([0, 0, 1, 1] : List (ZMod 2)) [1, 1, 1, 0] ∧
      ¬ TypeBConfusable [0, 0, 1, 1] [1, 1, 1, 0]) := by
  have h1 : List.TypeAConfusable ([1, 1, 1, 0, 1, 0, 1, 0] : List (ZMod 2))
      [1, 1, 0, 1, 0, 1, 1, 0] :=
    (List.typeAConfusable_iff _ _).mpr
      ⟨[1, 1], [1, 0], 1, 0, 4, by decide, by omega,
        by simp [List.altWord_succ], by simp [List.altWord_succ]⟩
  have h2 : TypeBConfusable [1, 1, 1, 0, 1, 0, 1, 0] [1, 1, 0, 1, 0, 1, 1, 0] := by
    rw [typeBConfusable_def]
    refine ⟨by decide, by decide, by decide, [1, 1], [1], [1, 0], 1, 0, Or.inl ⟨?_, ?_⟩⟩ <;> simp
  have h3 : List.TypeAConfusable ([1, 1, 1, 0, 1, 0] : List (ZMod 2)) [1, 1, 0, 1, 1, 0] :=
    (List.typeAConfusable_iff _ _).mpr
      ⟨[1, 1], [1, 0], 1, 0, 2, by decide, by omega,
        by simp [List.altWord_succ], by simp [List.altWord_succ]⟩
  have h4 : ¬ TypeBConfusable [1, 1, 1, 0, 1, 0] [1, 1, 0, 1, 1, 0] := by
    have hp := (prop_summary_one (u := [1, 1]) (v := [1, 0]) (w := [1, 0]) (by simp)
      ((isAlternating_def _).mpr ⟨1, by simp [List.altWord_succ]⟩)).mp
    intro hB
    have hcw : compWord [1, 0] = [0, 1] := by simp [compWord_def]
    rw [hcw] at hp
    rcases hp hB with ⟨m, hm, hm1 | hm1⟩ | ⟨m, hm, hm1 | hm1⟩ <;>
      have hl := congrArg List.length hm1 <;> simp at hl <;> omega
  have h5 : TypeBConfusable [1, 1, 1, 0, 1, 0, 0, 1, 1, 0]
      [1, 1, 0, 1, 0, 0, 1, 0, 1, 0] := by
    rw [typeBConfusable_def]
    refine ⟨by decide, by decide, by decide, [1, 1], [1, 0, 0], [1, 0], 1, 1,
      Or.inl ⟨?_, ?_⟩⟩ <;> simp
  have h6 : ¬ List.TypeAConfusable ([1, 1, 1, 0, 1, 0, 0, 1, 1, 0] : List (ZMod 2))
      [1, 1, 0, 1, 0, 0, 1, 0, 1, 0] := by
    have hp := (prop_summary_two [1, 1] [1, 0, 0] [1, 0] 1 1).mp
    intro hA
    have hrsv : rsvCondition 1 1 [1, 0, 0] := hp (by simpa using hA)
    rw [rsvCondition_def] at hrsv
    rcases hrsv with ⟨_, m, hm⟩ | ⟨hcomp, _⟩
    · have hl := congrArg List.length hm; simp at hl; omega
    · simp at hcomp
  have h7 : ¬ List.TypeAConfusable ([0, 0, 1, 1] : List (ZMod 2)) [1, 1, 1, 0] := by
    intro hA
    obtain ⟨i, k, hk, hik, hiff⟩ := typeAConfusable_diff_interval hA
    have h0 := (hiff 0 (by decide)).mp (by decide)
    have h3' := (hiff 3 (by decide)).mp (by decide)
    have h2' : ¬(i ≤ 2 ∧ 2 < i + k) := (hiff 2 (by decide)).not.mp (by decide)
    omega
  have h8 : ¬ TypeBConfusable [0, 0, 1, 1] [1, 1, 1, 0] := by
    rw [typeBConfusable_def]
    rintro ⟨_, _, _, u, v, w, a, b, hxy | hyx⟩
    · have hlen := congrArg List.length hxy.1
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      rcases u with _ | ⟨u0, _ | _⟩ <;> rcases v with _ | ⟨v0, _ | _⟩ <;>
        rcases w with _ | ⟨w0, _ | _⟩ <;>
        (simp only [List.length_cons, List.length_nil] at hlen; try omega)
      all_goals
        rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
          simp only [compBit_zero, compBit_one, List.cons_append, List.nil_append,
            List.cons.injEq, zero_ne_one, one_ne_zero, and_false, false_and,
            and_true, true_and, List.append_nil] at hxy
      exact absurd (hxy.1.trans hxy.2.symm) (by decide)
    · have hlen := congrArg List.length hyx.1
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      rcases u with _ | ⟨u0, _ | _⟩ <;> rcases v with _ | ⟨v0, _ | _⟩ <;>
        rcases w with _ | ⟨w0, _ | _⟩ <;>
        (simp only [List.length_cons, List.length_nil] at hlen; try omega)
      all_goals
        rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
          simp [compBit_zero, compBit_one] at hyx
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩⟩

/-! ### 3. `lem_typB`, `cor_summary`, and `lem_basecase2` -/

private lemma exists_common_prefix_strip {α : Type*} :
    ∀ {x y : List α}, x.length = y.length → x ≠ y →
      ∃ (u x' y' : List α) (a b : α),
        a ≠ b ∧ x'.length = y'.length ∧ x = u ++ a :: x' ∧ y = u ++ b :: y'
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, hlen, _ | _ :: _, [], hlen, _ => by simp at hlen
  | c :: xs, d :: ys, hlen, hne => by
    simp only [List.length_cons] at hlen; by_cases hcd : c = d
    · subst hcd; obtain ⟨u, x', y', a, b, hab, hl, rfl, rfl⟩ :=
        exists_common_prefix_strip (by omega) fun h ↦ hne (congrArg (c :: ·) h)
      exact ⟨c :: u, x', y', a, b, hab, hl, rfl, rfl⟩
    · exact ⟨[], xs, ys, c, d, hcd, by omega, rfl, rfl⟩

theorem binary_two_sided_diff {x y : List (ZMod 2)} (hlen : x.length = y.length) (hne : x ≠ y) :
    List.TypeAConfusable x y ∨
      ∃ (u d e w : List (ZMod 2)) (a b : ZMod 2), d.length = e.length ∧
        x = u ++ [a] ++ d ++ [b] ++ w ∧
        y = u ++ [compBit a] ++ e ++ [compBit b] ++ w := by
  obtain ⟨u, x', y', a, b', hab, hlen', rfl, rfl⟩ := exists_common_prefix_strip hlen hne
  obtain rfl : b' = compBit a := zmod2_ne_iff_eq_compBit.mp hab
  by_cases heq : x' = y'
  · subst heq
    left; refine (List.typeAConfusable_iff _ _).mpr
      ⟨u, x', a, compBit a, 1, ne_compBit a, le_rfl,
        by simp [List.altWord_succ], by simp [List.altWord_succ]⟩
  · right
    obtain ⟨w_rev, d_rev, e_rev, b, c', hbc, hlen'', hrx, hry⟩ :=
      exists_common_prefix_strip (by simp [hlen']) (fun h ↦ heq (List.reverse_inj.mp h))
    obtain rfl : c' = compBit b := zmod2_ne_iff_eq_compBit.mp hbc
    have hx' : x' = d_rev.reverse ++ [b] ++ w_rev.reverse := by
      have := congrArg List.reverse hrx
      simpa [List.append_assoc] using this
    have hy' : y' = e_rev.reverse ++ [compBit b] ++ w_rev.reverse := by
      have := congrArg List.reverse hry
      simpa [List.append_assoc] using this
    refine ⟨u, d_rev.reverse, e_rev.reverse, w_rev.reverse, a, b, by simpa using hlen'', ?_, ?_⟩
    · rw [hx']; simp [List.append_assoc]
    · rw [hy']; simp [List.append_assoc]

private lemma sublist_of_cons_sublist_ne {α : Type*} {a c : α} {x zs : List α}
    (hne : c ≠ a) (h : (a :: x).Sublist (c :: zs)) : (a :: x).Sublist zs := by
  rcases List.sublist_cons_iff.mp h with h' | ⟨_, hca, _⟩
  · exact h'
  · exact absurd (List.cons.inj hca).1.symm hne

private lemma card_insertionBall_one_zmod2 (x : List (ZMod 2)) :
    (List.insertionBall x 1).card = x.length + 2 := by
  rw [List.card_insertionBall_bool (by simp : Fintype.card (ZMod 2) = 2) x 1]
  simp [Finset.sum_range_succ]; omega

/-- Lemma `\ref{lem_typB}` (`L335`): if `x, y ∈ Σ₂ⁿ` satisfy `|I₁(x) ∩ I₁(y)| = 1`, then
`x` and `y` are Type-B confusable. -/
theorem lem_typB {n : ℕ} {x y : List (ZMod 2)} (hx : x.length = n) (hy : y.length = n)
    (h1 : (List.insertionBall x 1 ∩ List.insertionBall y 1).card = 1) :
    TypeBConfusable x y := by
  have hne : x ≠ y := by
    rintro rfl
    rw [Finset.inter_self, card_insertionBall_one_zmod2] at h1
    omega
  have hnA : ¬ List.TypeAConfusable x y := by
    rw [← lem_typA hx hy hne]; omega
  rcases binary_two_sided_diff (hx.trans hy.symm) hne with hA | ⟨u, d, e, w, a, b, hde, rfl, rfl⟩
  · exact absurd hA hnA
  · have hsub_eq : ([a] ++ d ++ [b]).length = ([compBit a] ++ e ++ [compBit b]).length := by
      simp [hde]
    have hsub_ne : [a] ++ d ++ [b] ≠ [compBit a] ++ e ++ [compBit b] := by
      intro h; have := congrArg (·[0]?) h; simp [ne_compBit a] at this
    let mx := [a] ++ d ++ [b]
    let my := [compBit a] ++ e ++ [compBit b]
    have hxu : u ++ [a] ++ d ++ [b] ++ w = u ++ mx ++ w := by simp [mx, List.append_assoc]
    have hyu : u ++ [compBit a] ++ e ++ [compBit b] ++ w = u ++ my ++ w := by
      simp [my, List.append_assoc]
    rw [hxu, hyu] at h1 hnA ⊢
    rw [inter_insertionBall_one_wrap u w hsub_eq hsub_ne,
      Finset.card_image_of_injective _ (injection_wrap_injective u w)] at h1
    have hpos : 0 < (List.insertionBall ([a] ++ d ++ [b]) 1 ∩
        List.insertionBall ([compBit a] ++ e ++ [compBit b]) 1).card := by omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_inter, List.mem_insertionBall_iff, List.mem_insertionBall_iff] at hz
    rcases z with _ | ⟨c, zs⟩; · simp at hz
    rcases zmod2_eq_or_eq_compBit a c with hca | hca
    · rw [hca] at hz
      have hy_sub : (compBit a :: (e ++ [compBit b])).Sublist (a :: zs) := by
        simpa [List.append_assoc] using hz.2.2
      have hzs_y : [compBit a] ++ e ++ [compBit b] = zs := by
        refine (sublist_of_cons_sublist_ne (ne_compBit a) hy_sub).eq_of_length ?_
        simp only [List.length_cons, List.length_append, List.length_nil] at hz ⊢; omega
      have hsub_x : (d ++ [b]).Sublist ([compBit a] ++ e ++ [compBit b]) := by
        have h := hz.1.2
        rw [List.append_assoc, List.cons_append, List.nil_append, ← hzs_y] at h
        exact List.cons_sublist_cons.mp h
      rcases e with _ | ⟨e0, e'⟩
      · have hd0 : d = [] := List.length_eq_zero_iff.mp (by simpa using hde)
        subst hd0
        simp only [List.nil_append, List.singleton_append, List.singleton_sublist, List.mem_cons,
          List.not_mem_nil, or_false] at hsub_x
        rcases hsub_x with hb | hmem
        · subst hb
          exfalso; apply hnA
          refine (List.typeAConfusable_iff _ _).mpr ⟨u, w, a, compBit a, 2, ne_compBit a,
            by omega, by simp [mx, List.altWord_succ, List.append_assoc],
            by simp [my, List.altWord_succ, List.append_assoc, compBit_compBit]⟩
        · exact absurd hmem (ne_compBit b)
      · have hrev_sub :
            (b :: d.reverse).Sublist (compBit b :: (e0 :: e').reverse ++ [compBit a]) := by
          simpa [List.append_assoc] using List.reverse_sublist.mpr hsub_x
        have hsub_mid : (d ++ [b]).Sublist ([compBit a] ++ (e0 :: e')) := by
          have := List.reverse_sublist.mpr (sublist_of_cons_sublist_ne (ne_compBit b).symm hrev_sub)
          simpa [List.append_assoc] using this
        have heq_mid : d ++ [b] = [compBit a] ++ (e0 :: e') :=
          hsub_mid.eq_of_length (by simp [hde])
        rcases d with _ | ⟨d0, v⟩; · simp at hde
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq_mid
        obtain ⟨hd0, hve⟩ := heq_mid
        subst hd0
        have hv_len : v.length = e'.length := by simp only [List.length_cons] at hde; omega
        rw [typeBConfusable_def]
        refine ⟨fun h ↦ hsub_ne (List.append_cancel_left (List.append_cancel_right h)),
          by simp [mx, my, hv_len], by simp [mx]; omega, u, v, w, a, b, Or.inl ⟨?_, ?_⟩⟩
        · simp [mx, List.append_assoc]
        · dsimp only [my]; rw [← hve]; simp [List.append_assoc]
    · rw [hca] at hz
      have hx_sub : (a :: (d ++ [b])).Sublist (compBit a :: zs) := by
        simpa [List.append_assoc] using hz.1.2
      have hzs_x : [a] ++ d ++ [b] = zs := by
        refine (sublist_of_cons_sublist_ne (ne_compBit a).symm hx_sub).eq_of_length ?_
        simp only [List.length_cons, List.length_append, List.length_nil] at hz ⊢; omega
      have hsub_y : (e ++ [compBit b]).Sublist ([a] ++ d ++ [b]) := by
        have h := hz.2.2
        rw [List.append_assoc, List.cons_append, List.nil_append, ← hzs_x] at h
        exact List.cons_sublist_cons.mp h
      rcases d with _ | ⟨d0, d'⟩
      · have he0 : e = [] := List.length_eq_zero_iff.mp (by simpa using hde.symm)
        subst he0
        simp only [List.nil_append, List.singleton_append, List.singleton_sublist, List.mem_cons,
          List.not_mem_nil, or_false] at hsub_y
        rcases hsub_y with hmem | hmem
        · have hb : b = compBit a := compBit_eq_iff.mp hmem
          subst hb
          exfalso; apply hnA
          refine (List.typeAConfusable_iff _ _).mpr ⟨u, w, a, compBit a, 2, ne_compBit a,
            by omega, by simp [mx, List.altWord_succ, List.append_assoc],
            by simp [my, List.altWord_succ, List.append_assoc, compBit_compBit]⟩
        · exact absurd hmem (compBit_ne b)
      · have hrev_sub : (compBit b :: e.reverse).Sublist (b :: (d0 :: d').reverse ++ [a]) := by
          simpa [List.append_assoc] using List.reverse_sublist.mpr hsub_y
        have hsub_mid : (e ++ [compBit b]).Sublist ([a] ++ (d0 :: d')) := by
          have := List.reverse_sublist.mpr (sublist_of_cons_sublist_ne (compBit_ne b).symm hrev_sub)
          simpa [List.append_assoc] using this
        have heq_mid : e ++ [compBit b] = [a] ++ (d0 :: d') :=
          hsub_mid.eq_of_length (by simp [hde])
        rcases e with _ | ⟨e0, v⟩; · simp at hde
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq_mid
        obtain ⟨he0, hvd⟩ := heq_mid
        have hv_len : d'.length = v.length := by simp only [List.length_cons] at hde; omega
        rw [typeBConfusable_def]
        refine ⟨fun h ↦ hsub_ne (List.append_cancel_left (List.append_cancel_right h)),
          by simp [mx, my, hv_len], by simp [mx]; omega,
          u, v, w, compBit a, compBit b, Or.inr ⟨?_, ?_⟩⟩
        · simp [my, he0, compBit_compBit, List.append_assoc]
        · dsimp only [mx]; rw [← hvd]; simp [compBit_compBit, List.append_assoc]

/-- Corollary `\ref{cor_summary}` (`L358`): full trichotomy for `|I₁(x) ∩ I₁(y)| ∈ {0, 1, 2}`
of distinct words `x ≠ y ∈ Σ₂ⁿ`. -/
theorem cor_summary {n : ℕ} {x y : List (ZMod 2)} (hx : x.length = n) (hy : y.length = n)
    (hne : x ≠ y) :
    ((List.insertionBall x 1 ∩ List.insertionBall y 1).card = 0 ↔
        ¬ List.TypeAConfusable x y ∧ ¬ TypeBConfusable x y) ∧
      ((List.insertionBall x 1 ∩ List.insertionBall y 1).card = 1 ↔
        TypeBConfusable x y ∧ ¬ List.TypeAConfusable x y) ∧
      ((List.insertionBall x 1 ∩ List.insertionBall y 1).card = 2 ↔
        List.TypeAConfusable x y) := by
  have hle : (List.insertionBall x 1 ∩ List.insertionBall y 1).card ≤ 2 :=
    List.card_inter_insertionBall_one_le_two (hx.trans hy.symm) hne
  have h2 := lem_typA hx hy hne
  have h1_iff : (List.insertionBall x 1 ∩ List.insertionBall y 1).card = 1 ↔
      TypeBConfusable x y ∧ ¬ List.TypeAConfusable x y := by
    constructor
    · intro hc; exact ⟨lem_typB hx hy hc, fun hA ↦ by have := h2.mpr hA; omega⟩
    · rintro ⟨hB, hnA⟩
      have hge1 : 1 ≤ (List.insertionBall x 1 ∩ List.insertionBall y 1).card := by
        rw [typeBConfusable_def] at hB
        rcases hB with ⟨_, _, _, u, v, w, a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
          refine Finset.card_pos.mpr ⟨u ++ [a, compBit a] ++ v ++ [b, compBit b] ++ w, ?_⟩
        · rw [Finset.mem_inter, List.mem_insertionBall_iff, List.mem_insertionBall_iff]
          refine ⟨⟨by simp; omega, ?_⟩, ⟨by simp; omega, ?_⟩⟩
          · have hsub := ((List.Sublist.refl (u ++ [a, compBit a] ++ v)).append
              (by simp : [b].Sublist [b, compBit b])).append (List.Sublist.refl w)
            simp [List.append_assoc] at hsub ⊢
          · have hsub := ((List.Sublist.refl u).append
              (by simp : [compBit a].Sublist [a, compBit a])).append
              (List.Sublist.refl (v ++ [b, compBit b] ++ w))
            simp [List.append_assoc] at hsub ⊢
        · rw [Finset.mem_inter, List.mem_insertionBall_iff, List.mem_insertionBall_iff]
          refine ⟨⟨by simp; omega, ?_⟩, ⟨by simp; omega, ?_⟩⟩
          · have hsub := ((List.Sublist.refl u).append
              (by simp : [compBit a].Sublist [a, compBit a])).append
              (List.Sublist.refl (v ++ [b, compBit b] ++ w))
            simp [List.append_assoc] at hsub ⊢
          · have hsub := ((List.Sublist.refl (u ++ [a, compBit a] ++ v)).append
              (by simp : [b].Sublist [b, compBit b])).append (List.Sublist.refl w)
            simp [List.append_assoc] at hsub ⊢
      have hne2 : (List.insertionBall x 1 ∩ List.insertionBall y 1).card ≠ 2 :=
        fun h ↦ hnA (h2.mp h)
      omega
  refine ⟨⟨fun hc ↦ ⟨fun hA ↦ ?_, fun hB ↦ ?_⟩, fun ⟨hnA, hnB⟩ ↦ ?_⟩, h1_iff, h2⟩
  · have := h2.mpr hA; omega
  · by_cases hA : List.TypeAConfusable x y
    · have := h2.mpr hA; omega
    · have := h1_iff.mpr ⟨hB, hA⟩; omega
  · have hc1 : (List.insertionBall x 1 ∩ List.insertionBall y 1).card ≠ 1 :=
      fun h ↦ hnB (h1_iff.mp h).1
    have hc2 : (List.insertionBall x 1 ∩ List.insertionBall y 1).card ≠ 2 :=
      fun h ↦ hnA (h2.mp h)
    omega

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
    · refine Or.inl ⟨rfl, m + 1, ?_⟩
      rw [wordPow_succ_left]; simp
    · refine Or.inr ⟨hcb, m + 1, ?_⟩
      rw [wordPow_succ_left]; simp

/-- Base case (`u = w = []`) of Lemma `\ref{lem_basecase2}` (`L371–397`): exact disjoint
decomposition `I₂(x) ∩ I₂(y) = I₁(z) ∪ S_{b}^{ā}` and exact cardinality `n + 3, n + 4, n + 5`. -/
theorem lem_basecase2_base (a b : ZMod 2) (v : List (ZMod 2))
    (h1 : (List.insertionBall ([a, compBit a] ++ v ++ [b]) 1 ∩
      List.insertionBall ([compBit a] ++ v ++ [b, compBit b]) 1).card = 1) :
    let x := [a, compBit a] ++ v ++ [b]
    let y := [compBit a] ++ v ++ [b, compBit b]
    let z := [a, compBit a] ++ v ++ [b, compBit b]
    let J := (List.insertionBall ([a, compBit a] ++ v) 1 ∩
        List.insertionBall (v ++ [b, compBit b]) 1).image (fun w ↦ [compBit a] ++ w ++ [b])
    List.insertionBall x 2 ∩ List.insertionBall y 2 = List.insertionBall z 1 ∪ J ∧
      Disjoint (List.insertionBall z 1) J ∧
      J.card = (List.insertionBall ([a, compBit a] ++ v) 1 ∩
        List.insertionBall (v ++ [b, compBit b]) 1).card ∧
      ((List.insertionBall x 2 ∩ List.insertionBall y 2).card = x.length + 3 ↔
        ¬ TypeBConfusable ([a, compBit a] ++ v) (v ++ [b, compBit b]) ∧
          ¬ List.TypeAConfusable ([a, compBit a] ++ v) (v ++ [b, compBit b])) ∧
      ((List.insertionBall x 2 ∩ List.insertionBall y 2).card = x.length + 4 ↔
        TypeBConfusable ([a, compBit a] ++ v) (v ++ [b, compBit b]) ∧
          ¬ List.TypeAConfusable ([a, compBit a] ++ v) (v ++ [b, compBit b])) ∧
      ((List.insertionBall x 2 ∩ List.insertionBall y 2).card = x.length + 5 ↔
        List.TypeAConfusable ([a, compBit a] ++ v) (v ++ [b, compBit b])) := by
  intro x y z J
  let S := List.insertionBall x 2 ∩ List.insertionBall y 2
  have hS_ne : ∀ s ∈ S, s ≠ [] := by
    intro s hs heq; subst heq
    have hl := (List.mem_insertionBall_iff.mp (Finset.mem_inter.mp hs).1).1
    simp [x] at hl
  have hS_a : startsWithSet S a = consSet a (List.insertionBall y 1) := by
    have hx_a : startsWithSet (List.insertionBall x 2) a =
        consSet a (List.insertionBall ([compBit a] ++ v ++ [b]) 2) := by
      simpa [x, List.cons_append] using
        startsWithSet_insertionBall_same a ([compBit a] ++ v ++ [b]) 2
    have hy_a : startsWithSet (List.insertionBall y 2) a = consSet a (List.insertionBall y 1) := by
      simpa [y, List.cons_append] using
        startsWithSet_insertionBall_ne_succ (ne_compBit a) (v ++ [b, compBit b]) 1
    ext s; simp only [mem_startsWithSet, S, Finset.mem_inter]
    constructor
    · rintro ⟨⟨_, hsy⟩, hh⟩
      exact hy_a ▸ mem_startsWithSet.mpr ⟨hsy, hh⟩
    · intro hs
      have hsy := mem_startsWithSet.mp (hy_a ▸ hs)
      rcases mem_consSet.mp hs with ⟨w, hw, rfl⟩
      rw [List.mem_insertionBall_iff] at hw
      have hwx : ([compBit a] ++ v ++ [b]).Sublist w :=
        (((List.Sublist.refl ([compBit a] ++ v)).append
          (by simp : [b].Sublist [b, compBit b]))).trans hw.2
      have hwx' : a :: w ∈ startsWithSet (List.insertionBall x 2) a := by
        rw [hx_a, mem_consSet_cons, List.mem_insertionBall_iff]
        exact ⟨by simp [y] at hw ⊢; omega, hwx⟩
      exact ⟨⟨(mem_startsWithSet.mp hwx').1, hsy.1⟩, hsy.2⟩
  have hS_bb : endsWithSet S (compBit b) = snocSet (List.insertionBall x 1) (compBit b) := by
    have hy_bb : endsWithSet (List.insertionBall y 2) (compBit b) =
        snocSet (List.insertionBall ([compBit a] ++ v ++ [b]) 2) (compBit b) := by
      simpa [y, List.append_assoc] using
        endsWithSet_insertionBall_same ([compBit a] ++ v ++ [b]) (compBit b) 2
    have hx_bb : endsWithSet (List.insertionBall x 2) (compBit b) =
        snocSet (List.insertionBall x 1) (compBit b) := by
      simpa [x, List.append_assoc] using
        endsWithSet_insertionBall_ne_succ ([a, compBit a] ++ v) (ne_compBit b).symm 1
    ext s; simp only [mem_endsWithSet, S, Finset.mem_inter]
    constructor
    · rintro ⟨⟨hsx, _⟩, hh⟩
      exact hx_bb ▸ mem_endsWithSet.mpr ⟨hsx, hh⟩
    · intro hs
      have hsx := mem_endsWithSet.mp (hx_bb ▸ hs)
      rcases mem_snocSet.mp hs with ⟨w, hw, rfl⟩
      rw [List.mem_insertionBall_iff] at hw
      have hwy : ([compBit a] ++ v ++ [b]).Sublist w :=
        (List.sublist_cons_self a (compBit a :: (v ++ [b]))).trans
          (by simpa [x, List.append_assoc] using hw.2)
      have hwy' : w ++ [compBit b] ∈ endsWithSet (List.insertionBall y 2) (compBit b) := by
        rw [hy_bb, mem_snocSet_snoc, List.mem_insertionBall_iff]
        exact ⟨by simp [x] at hw ⊢; omega, hwy⟩
      exact ⟨⟨hsx.1, (mem_endsWithSet.mp hwy').1⟩, hsx.2⟩
  have hI1z : startsWithSet S a ∪ endsWithSet S (compBit b) = List.insertionBall z 1 := by
    rw [hS_a, hS_bb]
    ext s; simp only [Finset.mem_union, List.mem_insertionBall_iff]
    constructor
    · rintro (hs | hs)
      · exact List.mem_insertionBall_iff.mp (insertionBall_cons_sub a y 1 hs)
      · exact List.mem_insertionBall_iff.mp
          (by simpa [x, z, List.append_assoc] using insertionBall_snoc_sub x (compBit b) 1 hs)
    · rintro ⟨hl, hs⟩
      rcases s with _ | ⟨c, cs⟩; · simp at hl
      rcases zmod2_eq_or_eq_compBit a c with hca | hca
      · rw [hca] at hs hl ⊢
        left; exact startsWithSet_insertionBall_same a y 1 ▸
          mem_startsWithSet.mpr ⟨List.mem_insertionBall_iff.mpr ⟨hl, hs⟩, rfl⟩
      · rw [hca] at hs hl ⊢
        have hcs : z = cs :=
          (sublist_of_cons_sublist_ne (compBit_ne a) hs).eq_of_length
            (by simp only [z] at hl ⊢; simp at hl ⊢; omega)
        subst hcs
        right; rw [mem_snocSet]; refine ⟨compBit a :: x, ?_, by simp [x, z, List.append_assoc]⟩
        rw [List.mem_insertionBall_iff]
        exact ⟨by simp [x], List.sublist_cons_of_sublist (compBit a) (List.Sublist.refl x)⟩
  have hS_ab : startsEndsWithSet S (compBit a) b = J := by
    have hx_ab : startsEndsWithSet (List.insertionBall x 2) (compBit a) b =
        (List.insertionBall ([a, compBit a] ++ v) 1).image (fun w ↦ [compBit a] ++ w ++ [b]) := by
      have hx_start :=
        startsWithSet_insertionBall_ne_succ (compBit_ne a) ([compBit a] ++ v ++ [b]) 1
      ext s; simp only [mem_startsEndsWithSet, Finset.mem_image]
      constructor
      · rintro ⟨hs, hh, hl⟩
        have hs1 : s ∈ consSet (compBit a) (List.insertionBall x 1) :=
          hx_start ▸ mem_startsWithSet.mpr ⟨by simpa [x, List.append_assoc] using hs, hh⟩
        rcases mem_consSet.mp hs1 with ⟨w, hw, rfl⟩
        have hw_last : w.getLast? = some b := by
          rcases w with _ | ⟨w0, ws⟩
          · have hwl := (List.mem_insertionBall_iff.mp hw).1; simp [x] at hwl
          · simpa using hl
        have hw_end : w ∈ endsWithSet (List.insertionBall ([a, compBit a] ++ v ++ [b]) 1) b :=
          mem_endsWithSet.mpr ⟨hw, hw_last⟩
        rw [endsWithSet_insertionBall_same ([a, compBit a] ++ v) b 1] at hw_end
        rcases mem_snocSet.mp hw_end with ⟨t, ht, rfl⟩
        exact ⟨t, ht, by simp⟩
      · rintro ⟨t, ht, rfl⟩
        have hwt : t ++ [b] ∈ List.insertionBall x 1 :=
          insertionBall_snoc_sub ([a, compBit a] ++ v) b 1 (mem_snocSet_snoc.mpr ht)
        have hct : compBit a :: (t ++ [b]) ∈ List.insertionBall x 2 := by
          simpa [x] using insertionBall_cons_ne_sub (compBit a) x 1 (mem_consSet_cons.mpr hwt)
        refine ⟨hct, rfl, ?_⟩
        simpa [List.append_assoc] using
          List.getLast?_append_of_ne_nil (compBit a :: t) (by simp : [b] ≠ [])
    have hy_ab : startsEndsWithSet (List.insertionBall y 2) (compBit a) b =
        (List.insertionBall (v ++ [b, compBit b]) 1).image (fun w ↦ [compBit a] ++ w ++ [b]) := by
      have hy_end : endsWithSet (List.insertionBall y 2) b =
          snocSet (List.insertionBall y 1) b := by
        simpa [y, List.append_assoc] using
          endsWithSet_insertionBall_ne_succ ([compBit a] ++ v ++ [b]) (ne_compBit b) 1
      ext s; simp only [mem_startsEndsWithSet, Finset.mem_image]
      constructor
      · rintro ⟨hs, hh, hl⟩
        have hs1 : s ∈ snocSet (List.insertionBall y 1) b :=
          hy_end ▸ mem_endsWithSet.mpr ⟨hs, hl⟩
        rcases mem_snocSet.mp hs1 with ⟨w, hw, rfl⟩
        have hw_head : w.head? = some (compBit a) := by
          rcases w with _ | ⟨w0, ws⟩
          · have hwl := (List.mem_insertionBall_iff.mp hw).1; simp [y] at hwl
          · simpa using hh
        have hw_start :
            w ∈ startsWithSet (List.insertionBall (compBit a :: (v ++ [b, compBit b])) 1)
              (compBit a) := mem_startsWithSet.mpr
                ⟨by simpa [y, List.append_assoc] using hw, hw_head⟩
        rw [startsWithSet_insertionBall_same (compBit a) (v ++ [b, compBit b]) 1] at hw_start
        rcases mem_consSet.mp hw_start with ⟨t, ht, rfl⟩
        exact ⟨t, ht, by simp⟩
      · rintro ⟨t, ht, rfl⟩
        have hwt : compBit a :: t ∈ List.insertionBall y 1 := by
          simpa [y, List.append_assoc] using
            insertionBall_cons_sub (compBit a) (v ++ [b, compBit b]) 1 (mem_consSet_cons.mpr ht)
        have hct : [compBit a] ++ t ++ [b] ∈ List.insertionBall y 2 := by
          simpa [y, List.append_assoc] using
            insertionBall_snoc_ne_sub y b 1 (mem_snocSet_snoc.mpr hwt)
        refine ⟨hct, rfl, ?_⟩
        simpa [List.append_assoc] using
          List.getLast?_append_of_ne_nil (compBit a :: t) (by simp : [b] ≠ [])
    have hinter : startsEndsWithSet S (compBit a) b =
        startsEndsWithSet (List.insertionBall x 2) (compBit a) b ∩
          startsEndsWithSet (List.insertionBall y 2) (compBit a) b := by
      ext s; simp only [mem_startsEndsWithSet, S, Finset.mem_inter]; tauto
    rw [hinter, hx_ab, hy_ab,
      ← Finset.image_inter _ _ (injection_wrap_injective [compBit a] [b])]
  have hpart : S = List.insertionBall z 1 ∪ J := by
    rw [← hI1z, ← hS_ab]
    simpa [compBit_compBit] using startsWithSet_partition_endsWithSet S a (compBit b) hS_ne
  have hdisj : Disjoint (List.insertionBall z 1) J := by
    rw [← hI1z, Finset.disjoint_left]
    intro s hs hJ
    rw [← hS_ab, mem_startsEndsWithSet] at hJ
    rcases Finset.mem_union.mp hs with hsa | hsb
    · rw [mem_startsWithSet] at hsa
      exact (ne_compBit a) (Option.some.inj (hsa.2.symm.trans hJ.2.1))
    · rw [mem_endsWithSet] at hsb
      exact (compBit_ne b) (Option.some.inj (hsb.2.symm.trans hJ.2.2))
  have hJcard : J.card = (List.insertionBall ([a, compBit a] ++ v) 1 ∩
      List.insertionBall (v ++ [b, compBit b]) 1).card :=
    Finset.card_image_of_injective _ (injection_wrap_injective [compBit a] [b])
  have hI1card : (List.insertionBall z 1).card = x.length + 3 := by
    rw [card_insertionBall_one_zmod2]
    simp only [x, z, List.length_append, List.length_cons, List.length_nil]
  have hScard : S.card = x.length + 3 + J.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj, hI1card]
  have hsub_ne : [a, compBit a] ++ v ≠ v ++ [b, compBit b] := by
    intro heq
    have hx_ne : x ≠ y := by
      rintro heqxy
      have := congrArg (·[0]?) heqxy; simp [x, y, ne_compBit a] at this
    have hnA : ¬ List.TypeAConfusable x y := by
      rw [← lem_typA (rfl : x.length = x.length) (by simp [x, y]) hx_ne]
      have h1_c : (List.insertionBall x 1 ∩ List.insertionBall y 1).card = 1 := h1
      omega
    exact hnA (by
      simpa [x, y, List.append_assoc] using
        (prop_summary_two [] v [] a b).mpr (rsvCondition_of_shift_eq a b v heq))
  have htri := cor_summary (x := [a, compBit a] ++ v) (y := v ++ [b, compBit b])
    rfl (by simp) hsub_ne
  refine ⟨hpart, hdisj, hJcard, ?_, ?_, ?_⟩
  · rw [hScard, hJcard]
    exact ⟨fun h ↦ by have := htri.1.mp (by omega); exact ⟨this.2, this.1⟩,
      fun h ↦ by have := htri.1.mpr ⟨h.2, h.1⟩; omega⟩
  · rw [hScard, hJcard, ← htri.2.1]; constructor <;> intro h <;> omega
  · rw [hScard, hJcard, ← htri.2.2]; constructor <;> intro h <;> omega

private lemma prefix_step_lem_basecase2 (c : ZMod 2) {x y z : List (ZMod 2)}
    {J : Finset (List (ZMod 2))} (hlen_xy : x.length = y.length)
    (_hlen_zx : z.length = x.length + 1)
    (h1 : List.insertionBall x 1 ∩ List.insertionBall y 1 = {z})
    (h2 : List.insertionBall x 2 ∩ List.insertionBall y 2 = List.insertionBall z 1 ∪ J)
    (hdisj : Disjoint (List.insertionBall z 1) J) (hJ : J.card ≤ 2) :
    List.insertionBall (c :: x) 1 ∩ List.insertionBall (c :: y) 1 = {c :: z} ∧
      List.insertionBall (c :: x) 2 ∩ List.insertionBall (c :: y) 2 =
        List.insertionBall (c :: z) 1 ∪ consSet c J ∧
      Disjoint (List.insertionBall (c :: z) 1) (consSet c J) ∧
      (consSet c J).card ≤ 2 := by
  have hne_xy : x ≠ y := by
    rintro rfl; rw [Finset.inter_self] at h1
    have hc := congrArg Finset.card h1
    rw [card_insertionBall_one_zmod2, Finset.card_singleton] at hc
    omega
  have h1' : List.insertionBall (c :: x) 1 ∩ List.insertionBall (c :: y) 1 = {c :: z} := by
    rw [show c :: x = [c] ++ x from rfl, show c :: y = [c] ++ y from rfl,
      inter_insertionBall_one_append_left [c] hlen_xy hne_xy, h1, Finset.image_singleton]
    rfl
  have hS_ne : ∀ s ∈ List.insertionBall (c :: x) 2 ∩ List.insertionBall (c :: y) 2, s ≠ [] := by
    intro s hs heq; subst heq
    have hl := (List.mem_insertionBall_iff.mp (Finset.mem_inter.mp hs).1).1
    simp at hl
  have hI_ne : ∀ s ∈ List.insertionBall (c :: z) 1, s ≠ [] := by
    intro s hs heq; subst heq
    have hl := (List.mem_insertionBall_iff.mp hs).1
    simp at hl
  have hpart_S := startsWithSet_union_compBit
    (List.insertionBall (c :: x) 2 ∩ List.insertionBall (c :: y) 2) c hS_ne
  have hpart_I := startsWithSet_union_compBit (List.insertionBall (c :: z) 1) c hI_ne
  have hs_c : startsWithSet (List.insertionBall (c :: x) 2 ∩ List.insertionBall (c :: y) 2) c =
      consSet c (List.insertionBall z 1) ∪ consSet c J := by
    ext s; simp only [mem_startsWithSet, Finset.mem_inter, Finset.mem_union, mem_consSet]
    constructor
    · rintro ⟨⟨hx, hy⟩, hh⟩
      have hx' := startsWithSet_insertionBall_same c x 2 ▸ mem_startsWithSet.mpr ⟨hx, hh⟩
      have hy' := startsWithSet_insertionBall_same c y 2 ▸ mem_startsWithSet.mpr ⟨hy, hh⟩
      rcases mem_consSet.mp hx' with ⟨s₁, hs₁, rfl⟩
      rcases mem_consSet.mp hy' with ⟨s₂, hs₂, hs_eq⟩
      obtain rfl : s₁ = s₂ := (List.cons.inj hs_eq).2.symm
      have hmem : s₁ ∈ List.insertionBall z 1 ∪ J := h2 ▸ Finset.mem_inter.mpr ⟨hs₁, hs₂⟩
      rcases Finset.mem_union.mp hmem with h | h
      · left; exact ⟨s₁, h, rfl⟩
      · right; exact ⟨s₁, h, rfl⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · have hw2 : w ∈ List.insertionBall x 2 ∩ List.insertionBall y 2 :=
          h2 ▸ Finset.mem_union_left J hw
        rw [Finset.mem_inter] at hw2
        exact ⟨⟨insertionBall_cons_sub c x 2 (mem_consSet_cons.mpr hw2.1),
          insertionBall_cons_sub c y 2 (mem_consSet_cons.mpr hw2.2)⟩, rfl⟩
      · have hw2 : w ∈ List.insertionBall x 2 ∩ List.insertionBall y 2 :=
          h2 ▸ Finset.mem_union_right _ hw
        rw [Finset.mem_inter] at hw2
        exact ⟨⟨insertionBall_cons_sub c x 2 (mem_consSet_cons.mpr hw2.1),
          insertionBall_cons_sub c y 2 (mem_consSet_cons.mpr hw2.2)⟩, rfl⟩
  have hs_cc : startsWithSet (List.insertionBall (c :: x) 2 ∩ List.insertionBall (c :: y) 2)
      (compBit c) = {compBit c :: c :: z} := by
    ext s; simp only [mem_startsWithSet, Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hx, hy⟩, hh⟩
      have hx' := startsWithSet_insertionBall_ne_succ (compBit_ne c) x 1 ▸
        mem_startsWithSet.mpr ⟨hx, hh⟩
      have hy' := startsWithSet_insertionBall_ne_succ (compBit_ne c) y 1 ▸
        mem_startsWithSet.mpr ⟨hy, hh⟩
      rcases mem_consSet.mp hx' with ⟨s₁, hs₁, rfl⟩
      rcases mem_consSet.mp hy' with ⟨s₂, hs₂, hs_eq⟩
      obtain rfl : s₁ = s₂ := (List.cons.inj hs_eq).2.symm
      have hs_in : s₁ ∈ List.insertionBall (c :: x) 1 ∩ List.insertionBall (c :: y) 1 :=
        Finset.mem_inter.mpr ⟨hs₁, hs₂⟩
      rw [h1', Finset.mem_singleton] at hs_in
      rw [hs_in]
    · rintro rfl
      have hc_sub : c :: z ∈ List.insertionBall (c :: x) 1 ∩ List.insertionBall (c :: y) 1 := by
        rw [h1', Finset.mem_singleton]
      rw [Finset.mem_inter] at hc_sub
      exact ⟨⟨insertionBall_cons_ne_sub (compBit c) (c :: x) 1 (mem_consSet_cons.mpr hc_sub.1),
        insertionBall_cons_ne_sub (compBit c) (c :: y) 1 (mem_consSet_cons.mpr hc_sub.2)⟩, rfl⟩
  have hi_c : startsWithSet (List.insertionBall (c :: z) 1) c =
      consSet c (List.insertionBall z 1) :=
    startsWithSet_insertionBall_same c z 1
  have hi_cc : startsWithSet (List.insertionBall (c :: z) 1) (compBit c) =
      {compBit c :: c :: z} := by
    rw [startsWithSet_insertionBall_ne_succ (compBit_ne c) z 0, List.insertionBall_zero,
      consSet_eq_image, Finset.image_singleton]
  have h2' : List.insertionBall (c :: x) 2 ∩ List.insertionBall (c :: y) 2 =
      List.insertionBall (c :: z) 1 ∪ consSet c J := by
    rw [← hpart_S, hs_c, hs_cc, ← hpart_I, hi_c, hi_cc]
    exact Finset.union_right_comm _ _ _
  have hdisj' : Disjoint (List.insertionBall (c :: z) 1) (consSet c J) := by
    rw [← hpart_I, hi_c, hi_cc, Finset.disjoint_union_left]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]; intro s hs1 hs2
      rcases mem_consSet.mp hs1 with ⟨w₁, hw₁, rfl⟩
      rcases mem_consSet.mp hs2 with ⟨w₂, hw₂, hw_eq⟩
      obtain rfl : w₁ = w₂ := (List.cons.inj hw_eq).2.symm
      exact Finset.disjoint_left.mp hdisj hw₁ hw₂
    · rw [Finset.disjoint_singleton_left]; intro hcJ
      rcases mem_consSet.mp hcJ with ⟨_, _, hce⟩
      exact (compBit_ne c) (List.cons.inj hce).1.symm
  exact ⟨h1', h2', hdisj', by rw [card_consSet]; exact hJ⟩

private lemma snocSet_eq_image_consSet_reverse (J : Finset (List (ZMod 2))) (c : ZMod 2) :
    snocSet J c = (consSet c (J.image List.reverse)).image List.reverse := by
  ext s; simp only [mem_snocSet, Finset.mem_image, mem_consSet]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨c :: w.reverse, ⟨w.reverse, ⟨w, hw, rfl⟩, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    exact ⟨w, hw, by simp⟩

private lemma suffix_step_lem_basecase2 (c : ZMod 2) {x y z : List (ZMod 2)}
    {J : Finset (List (ZMod 2))} (hlen_xy : x.length = y.length) (hlen_zx : z.length = x.length + 1)
    (h1 : List.insertionBall x 1 ∩ List.insertionBall y 1 = {z})
    (h2 : List.insertionBall x 2 ∩ List.insertionBall y 2 = List.insertionBall z 1 ∪ J)
    (hdisj : Disjoint (List.insertionBall z 1) J) (hJ : J.card ≤ 2) :
    List.insertionBall (x ++ [c]) 1 ∩ List.insertionBall (y ++ [c]) 1 = {z ++ [c]} ∧
      List.insertionBall (x ++ [c]) 2 ∩ List.insertionBall (y ++ [c]) 2 =
        List.insertionBall (z ++ [c]) 1 ∪ snocSet J c ∧
      Disjoint (List.insertionBall (z ++ [c]) 1) (snocSet J c) ∧
      (snocSet J c).card ≤ 2 := by
  have hinv_ball : ∀ (w : List (ZMod 2)) (t : ℕ),
      List.insertionBall w t = (List.insertionBall w.reverse t).image List.reverse := by
    intro w t; rw [insertionBall_reverse]
    ext s; simp only [Finset.mem_image]
    constructor
    · intro hs; exact ⟨s.reverse, ⟨s, hs, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; simpa using ht
  have h1r : List.insertionBall x.reverse 1 ∩ List.insertionBall y.reverse 1 = {z.reverse} := by
    rw [insertionBall_reverse, insertionBall_reverse,
      ← Finset.image_inter _ _ List.reverse_injective, h1, Finset.image_singleton]
  have h2r : List.insertionBall x.reverse 2 ∩ List.insertionBall y.reverse 2 =
      List.insertionBall z.reverse 1 ∪ J.image List.reverse := by
    rw [insertionBall_reverse, insertionBall_reverse,
      ← Finset.image_inter _ _ List.reverse_injective, h2, Finset.image_union,
      insertionBall_reverse]
  have hdisjr : Disjoint (List.insertionBall z.reverse 1) (J.image List.reverse) := by
    rw [insertionBall_reverse, Finset.disjoint_left]
    intro s hs₁ hs₂
    rcases Finset.mem_image.mp hs₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hs₂ with ⟨b, hb, hab⟩
    obtain rfl := List.reverse_injective hab
    exact Finset.disjoint_left.mp hdisj ha hb
  have hJr : (J.image List.reverse).card ≤ 2 := Finset.card_image_le.trans hJ
  obtain ⟨h1', h2', hdisj', _⟩ :=
    prefix_step_lem_basecase2 c (by simpa using hlen_xy) (by simpa using hlen_zx)
      h1r h2r hdisjr hJr
  refine ⟨?_, ?_, ?_, by rw [card_snocSet]; exact hJ⟩
  · rw [hinv_ball (x ++ [c]) 1, hinv_ball (y ++ [c]) 1]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append]
    rw [← Finset.image_inter _ _ List.reverse_injective, h1', Finset.image_singleton]
    simp
  · rw [hinv_ball (x ++ [c]) 2, hinv_ball (y ++ [c]) 2]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append]
    rw [← Finset.image_inter _ _ List.reverse_injective, h2', Finset.image_union,
      snocSet_eq_image_consSet_reverse]
    congr 1
    rw [hinv_ball (z ++ [c]) 1]
    simp
  · rw [hinv_ball (z ++ [c]) 1, snocSet_eq_image_consSet_reverse, Finset.disjoint_left]
    intro s hs₁ hs₂
    rcases Finset.mem_image.mp hs₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hs₂ with ⟨b, hb, hab⟩
    obtain rfl := List.reverse_injective hab
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append] at ha
    exact Finset.disjoint_left.mp hdisj' ha hb

/-- Lemma `\ref{lem_basecase2}` decomposition (`L382–402`) for any Type-B confusable words with
`|I₁(x) ∩ I₁(y)| = 1`. -/
theorem lem_basecase2_decomp (u v w : List (ZMod 2)) (a b : ZMod 2)
    (h1 : (List.insertionBall (u ++ [a, compBit a] ++ v ++ [b] ++ w) 1 ∩
      List.insertionBall (u ++ [compBit a] ++ v ++ [b, compBit b] ++ w) 1).card = 1) :
    let x := u ++ [a, compBit a] ++ v ++ [b] ++ w
    let y := u ++ [compBit a] ++ v ++ [b, compBit b] ++ w
    let z := u ++ [a, compBit a] ++ v ++ [b, compBit b] ++ w
    ∃ J : Finset (List (ZMod 2)),
      List.insertionBall x 2 ∩ List.insertionBall y 2 = List.insertionBall z 1 ∪ J ∧
      Disjoint (List.insertionBall z 1) J ∧ J.card ≤ 2 := by
  let x₀ := [a, compBit a] ++ v ++ [b]
  let y₀ := [compBit a] ++ v ++ [b, compBit b]
  let z₀ := [a, compBit a] ++ v ++ [b, compBit b]
  have hx₀y₀ : x₀.length = y₀.length := by simp [x₀, y₀]
  have hx₀ne : x₀ ≠ y₀ := by
    intro h; have := congrArg (·[0]?) h; simp [x₀, y₀, ne_compBit a] at this
  have h1_wrap : (List.insertionBall x₀ 1 ∩ List.insertionBall y₀ 1).card = 1 := by
    have h1' := h1
    rw [show u ++ [a, compBit a] ++ v ++ [b] ++ w = u ++ x₀ ++ w by simp [x₀, List.append_assoc],
      show u ++ [compBit a] ++ v ++ [b, compBit b] ++ w = u ++ y₀ ++ w by
        simp [y₀, List.append_assoc],
      inter_insertionBall_one_wrap u w hx₀y₀ hx₀ne,
      Finset.card_image_of_injective _ (injection_wrap_injective u w)] at h1'
    exact h1'
  have hz₀_in : z₀ ∈ List.insertionBall x₀ 1 ∩ List.insertionBall y₀ 1 := by
    rw [Finset.mem_inter, List.mem_insertionBall_iff, List.mem_insertionBall_iff]
    refine ⟨⟨by simp [x₀, z₀], ?_⟩, ⟨by simp [y₀, z₀], ?_⟩⟩
    · simp [x₀, z₀, List.append_assoc]
    · simp [y₀, z₀, List.append_assoc]
  have h1₀_eq : List.insertionBall x₀ 1 ∩ List.insertionBall y₀ 1 = {z₀} := by
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp h1_wrap
    have hsz : z₀ = s := Finset.mem_singleton.mp (hs ▸ hz₀_in)
    rwa [← hsz] at hs
  obtain ⟨hdec₀, hdisj₀, hJcard₀, _⟩ := lem_basecase2_base a b v h1_wrap
  have hsub_ne : [a, compBit a] ++ v ≠ v ++ [b, compBit b] := by
    intro heq
    have hnA : ¬ List.TypeAConfusable x₀ y₀ := by
      rw [← lem_typA (rfl : x₀.length = x₀.length) hx₀y₀.symm hx₀ne]
      have h1_card : (List.insertionBall x₀ 1 ∩ List.insertionBall y₀ 1).card = 1 := h1_wrap
      omega
    exact hnA (by
      simpa [x₀, y₀, List.append_assoc] using
        (prop_summary_two [] v [] a b).mpr (rsvCondition_of_shift_eq a b v heq))
  have hJ₀_le : ((List.insertionBall ([a, compBit a] ++ v) 1 ∩
      List.insertionBall (v ++ [b, compBit b]) 1).image
        (fun t ↦ [compBit a] ++ t ++ [b])).card ≤ 2 := by
    rw [hJcard₀]
    exact List.card_inter_insertionBall_one_le_two (by simp) hsub_ne
  have hdec₀' : List.insertionBall x₀ 2 ∩ List.insertionBall y₀ 2 =
      List.insertionBall z₀ 1 ∪ (List.insertionBall ([a, compBit a] ++ v) 1 ∩
        List.insertionBall (v ++ [b, compBit b]) 1).image (fun t ↦ [compBit a] ++ t ++ [b]) := by
    simpa [x₀, y₀, z₀, List.append_assoc] using hdec₀
  have hdisj₀' : Disjoint (List.insertionBall z₀ 1)
      ((List.insertionBall ([a, compBit a] ++ v) 1 ∩
        List.insertionBall (v ++ [b, compBit b]) 1).image (fun t ↦ [compBit a] ++ t ++ [b])) := by
    simpa [z₀, List.append_assoc] using hdisj₀
  have hw_step : ∃ J₁ : Finset (List (ZMod 2)),
      List.insertionBall (x₀ ++ w) 1 ∩ List.insertionBall (y₀ ++ w) 1 = {z₀ ++ w} ∧
      List.insertionBall (x₀ ++ w) 2 ∩ List.insertionBall (y₀ ++ w) 2 =
        List.insertionBall (z₀ ++ w) 1 ∪ J₁ ∧
      Disjoint (List.insertionBall (z₀ ++ w) 1) J₁ ∧ J₁.card ≤ 2 := by
    clear h1
    induction w using List.reverseRecOn with
    | nil =>
      refine ⟨_, by simpa using h1₀_eq, by simpa using hdec₀', by simpa using hdisj₀', hJ₀_le⟩
    | append_singleton w' c ih =>
      obtain ⟨J', h1', h2', hdisj', hJ'⟩ := ih
      obtain ⟨h1s, h2s, hdisjs, hJs⟩ :=
        suffix_step_lem_basecase2 c (by simp [hx₀y₀]) (by simp [x₀, z₀]; omega)
          h1' h2' hdisj' hJ'
      exact ⟨snocSet J' c, by simpa [List.append_assoc] using h1s,
        by simpa [List.append_assoc] using h2s,
        by simpa [List.append_assoc] using hdisjs, hJs⟩
  have hu_step : ∃ J : Finset (List (ZMod 2)),
      List.insertionBall (u ++ (x₀ ++ w)) 1 ∩ List.insertionBall (u ++ (y₀ ++ w)) 1 =
        {u ++ (z₀ ++ w)} ∧
      List.insertionBall (u ++ (x₀ ++ w)) 2 ∩ List.insertionBall (u ++ (y₀ ++ w)) 2 =
        List.insertionBall (u ++ (z₀ ++ w)) 1 ∪ J ∧
      Disjoint (List.insertionBall (u ++ (z₀ ++ w)) 1) J ∧ J.card ≤ 2 := by
    clear h1
    induction u with
    | nil => exact hw_step
    | cons c u' ih =>
      obtain ⟨J', h1', h2', hdisj', hJ'⟩ := ih
      obtain ⟨h1p, h2p, hdisjp, hJp⟩ :=
        prefix_step_lem_basecase2 c (by simp [hx₀y₀]) (by simp [x₀, z₀]; omega)
          h1' h2' hdisj' hJ'
      exact ⟨consSet c J', h1p, h2p, hdisjp, hJp⟩
  obtain ⟨J, _, hdec, hdisj, hJc⟩ := hu_step
  refine ⟨J, ?_, ?_, hJc⟩
  · simpa [x₀, y₀, z₀, List.append_assoc] using hdec
  · simpa [z₀, List.append_assoc] using hdisj

/-- Lemma `\ref{lem_basecase2}` (`L371–378`): for `n ≥ 3` and `x, y ∈ Σ₂ⁿ` with
`|I₁(x) ∩ I₁(y)| = 1`, we have `n + 3 ≤ |I₂(x) ∩ I₂(y)| ≤ n + 5`, together with the sharp
base-case characterization when `x = a ā v b` and `y = ā v b b̄`. -/
theorem lem_basecase2 {n : ℕ} (_hn : 3 ≤ n) {x y : List (ZMod 2)} (hx : x.length = n)
    (hy : y.length = n) (h1 : (List.insertionBall x 1 ∩ List.insertionBall y 1).card = 1) :
    n + 3 ≤ (List.insertionBall x 2 ∩ List.insertionBall y 2).card ∧
      (List.insertionBall x 2 ∩ List.insertionBall y 2).card ≤ n + 5 := by
  have hB : TypeBConfusable x y := lem_typB hx hy h1
  rw [typeBConfusable_def] at hB
  rcases hB with ⟨_, _, _, u, v, w, a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · obtain ⟨J, hdec, hdisj, hJc⟩ := lem_basecase2_decomp u v w a b h1
    rw [hdec, Finset.card_union_of_disjoint hdisj, card_insertionBall_one_zmod2]
    have hzl : (u ++ [a, compBit a] ++ v ++ [b, compBit b] ++ w).length = n + 1 := by
      simp at hx ⊢; omega
    omega
  · obtain ⟨J, hdec, hdisj, hJc⟩ := lem_basecase2_decomp u v w a b (by rwa [Finset.inter_comm])
    rw [Finset.inter_comm, hdec, Finset.card_union_of_disjoint hdisj, card_insertionBall_one_zmod2]
    have hzl : (u ++ [a, compBit a] ++ v ++ [b, compBit b] ++ w).length = n + 1 := by
      simp at hy ⊢; omega
    omega

end Papers.arxiv_2302_09798
