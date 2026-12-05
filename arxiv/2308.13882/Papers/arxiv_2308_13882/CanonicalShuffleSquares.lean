module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jarosław Grytczuk, Bartłomiej Pawlik, and Mariusz Pleszczyński, "Variations on shuffle squares",
arXiv:2308.13882 (v1), https://arxiv.org/abs/2308.13882v1. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Papers.arxiv_2308_13882.CanonicalWords

import Mathlib.Combinatorics.Enumerative.DyckWord

/-!
# `XYYX`-Avoidance and Catalan Enumeration of Shuffle Squares in $C_k$

This module formalizes Proposition 3 from Section 2.4 ("Large alphabets and canonical words",
lines 286–297) of Jarosław Grytczuk, Bartłomiej Pawlik, and Mariusz Pleszczyński, *Variations on
shuffle squares* (`arXiv:2308.13882v1`):

1. **`XYYX`-avoidance characterization (`isShuffleSquare_iff_not_sublist_xyyx`)**: a canonical word
   `w ∈ canonicalWords k` is a shuffle square if and only if it contains no scattered subword of
   the form `[x, y, y, x]`.
2. **Catalan enumeration (`card_canonicalWords_isShuffleSquare`,
   `succ_mul_card_canonicalWords_isShuffleSquare`,
   `card_canonicalWords_isShuffleSquare_eq_choose_div`)**: the number of shuffle squares in $C_k$
   equals `catalan k` ($\frac{1}{k+1}\binom{2k}{k}$), proved by constructing an explicit bijection
   between `{w ∈ canonicalWords k | IsShuffleSquare w}` and `DyckWord`s of semilength $k$ via
   first-occurrence (`U`) / second-occurrence (`D`) step encoding.

## Main declarations

- `isShuffleSquare_iff_not_sublist_xyyx`: `w ∈ canonicalWords k` is a shuffle square iff it avoids
  scattered subwords `[x, y, y, x]`.
- `card_canonicalWords_isShuffleSquare`: `((canonicalWords k).filter IsShuffleSquare).card =
  catalan k`.
- `succ_mul_card_canonicalWords_isShuffleSquare`:
  `(k + 1) * ((canonicalWords k).filter IsShuffleSquare).card = (2 * k).choose k`.
- `card_canonicalWords_isShuffleSquare_eq_choose_div`:
  `((canonicalWords k).filter IsShuffleSquare).card = (2 * k).choose k / (k + 1)`.

## Source correspondence

- `Variations.tex`, Section 2.4, Proposition 3 (lines 286–297):
  - First assertion (`XYYX`-avoidance): `isShuffleSquare_iff_not_sublist_xyyx`.
  - Second assertion (Catalan count $\frac{1}{k+1}\binom{2k}{k}$ via Dyck words):
    `card_canonicalWords_isShuffleSquare`, `succ_mul_card_canonicalWords_isShuffleSquare`,
    `card_canonicalWords_isShuffleSquare_eq_choose_div`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_13882

open List

private lemma not_isShuffleSquare_xyyx {α : Type*} {x y : α} (hxy : x ≠ y) :
    ¬ IsShuffleSquare ([x, y, y, x] : List α) := by
  classical
  intro h
  have hb : IsShuffleSquare ([true, false, false, true] : List Bool) := by
    simpa [hxy, hxy.symm] using h.map (fun c ↦ decide (c = x))
  revert hb; decide

private lemma isShuffleOf_filter {α : Type*} (p : α → Bool) {u v w : List α}
    (h : IsShuffleOf u v w) : IsShuffleOf (u.filter p) (v.filter p) (w.filter p) := by
  induction h with
  | nil => exact .nil
  | @left c _ _ _ _ ih =>
      simp only [filter_cons]; split_ifs
      · exact .left ih
      · exact ih
  | @right c _ _ _ _ ih =>
      simp only [filter_cons]; split_ifs
      · exact .right ih
      · exact ih

private lemma not_sublist_xyyx_of_isShuffleSquare {k : ℕ} {w : List (Fin k)}
    (hc : ∀ a : Fin k, w.count a = 2) (hshuf : IsShuffleSquare w) :
    ¬ ∃ x y : Fin k, [x, y, y, x] <+ w := by
  rintro ⟨x, y, hsub⟩
  have hne : x ≠ y := by
    intro heq; subst heq
    have hle : 4 ≤ w.count x := by simpa using hsub.count_le x
    rw [hc x] at hle; omega
  let p : Fin k → Bool := fun a ↦ decide (a = x ∨ a = y)
  obtain ⟨u, hu⟩ := isShuffleSquare_iff.mp hshuf
  have hfilt_shuf : IsShuffleSquare (w.filter p) :=
    isShuffleSquare_iff.mpr ⟨u.filter p, isShuffleOf_filter p hu⟩
  have hsub_filt : [x, y, y, x] <+ w.filter p := by
    simpa [p, filter_cons, hne, hne.symm] using hsub.filter p
  have hlen_filt : (w.filter p).length = 4 := by
    have hcnt_p : ∀ l : List (Fin k),
        (l.filter p).length = l.count x + l.count y := by
      intro l
      induction l with
      | nil => rfl
      | cons c l ih =>
        by_cases hcx : c = x
        · have hpc : p c = true := by simp [p, hcx]
          rw [filter_cons_of_pos hpc, length_cons, ih, hcx, count_cons_self,
            count_cons_of_ne hne]
          omega
        · by_cases hcy : c = y
          · have hpc : p c = true := by simp [p, hcy]
            rw [filter_cons_of_pos hpc, length_cons, ih, hcy, count_cons_of_ne hne.symm,
              count_cons_self]
            omega
          · have hpc : p c = false := by simp [p, hcx, hcy]
            rw [filter_cons_of_neg (by simp [hpc]), ih,
              count_cons_of_ne (fun h : c = x ↦ hcx h),
              count_cons_of_ne (fun h : c = y ↦ hcy h)]
    rw [hcnt_p w, hc x, hc y]
  have heq : [x, y, y, x] = w.filter p :=
    hsub_filt.eq_of_length (by simpa using hlen_filt.symm)
  exact not_isShuffleSquare_xyyx hne (heq ▸ hfilt_shuf)

private def dyckFill (k : ℕ) : ℕ → ℕ → List DyckStep → List (Fin k)
  | _, _, [] => []
  | u, d, .U :: s =>
      if hu : u < k then ⟨u, hu⟩ :: dyckFill k (u + 1) d s
      else dyckFill k (u + 1) d s
  | u, d, .D :: s =>
      if hd : d < k then ⟨d, hd⟩ :: dyckFill k u (d + 1) s
      else dyckFill k u (d + 1) s

private def stepsOfSeen {α : Type*} [DecidableEq α] : List α → List α → List DyckStep
  | _, [] => []
  | seen, c :: w =>
      if c ∈ seen then .D :: stepsOfSeen seen w
      else .U :: stepsOfSeen (c :: seen) w

private lemma sublist_pair_of_idxOf_lt {α : Type*} [DecidableEq α] {l : List α} {x y : α}
    (hxy : l.idxOf x < l.idxOf y) (hy : y ∈ l) : [x, y] <+ l := by
  have hy_lt : l.idxOf y < l.length := idxOf_lt_length_iff.mpr hy
  have hx_lt : l.idxOf x < l.length := Nat.lt_trans hxy hy_lt
  have hsplit : l = l.take (l.idxOf y) ++ y :: l.drop (l.idxOf y + 1) := by
    conv_lhs => rw [← take_append_drop (l.idxOf y) l, drop_eq_getElem_cons hy_lt, getElem_idxOf]
  have hx_take : x ∈ l.take (l.idxOf y) :=
    (mem_take_iff_idxOf_lt (idxOf_lt_length_iff.mp hx_lt)).mpr hxy
  rw [hsplit]
  exact (singleton_sublist.mpr hx_take).append ((nil_sublist _).cons_cons y)

private lemma isShuffleOf_dyckFill (k : ℕ) :
    ∀ (s : List DyckStep) (u d : ℕ),
      u + s.count .U = k → d + s.count .D = k →
      IsShuffleOf ((List.finRange k).drop u) ((List.finRange k).drop d) (dyckFill k u d s)
  | [], u, d, hu, hd => by
      simp only [count_nil, Nat.add_zero] at hu hd
      subst hu hd; simp [dyckFill]
  | .U :: s, u, d, hu, hd => by
      rw [count_cons_self] at hu
      have hu_lt : u < k := by omega
      simp only [dyckFill, hu_lt, ↓reduceDIte]
      have hdrop : (List.finRange k).drop u = ⟨u, hu_lt⟩ :: (List.finRange k).drop (u + 1) := by
        have hlen : u < (List.finRange k).length := by simpa using hu_lt
        rw [List.drop_eq_getElem_cons hlen, List.getElem_finRange]; rfl
      rw [hdrop]
      exact .left (isShuffleOf_dyckFill k s (u + 1) d (by omega) hd)
  | .D :: s, u, d, hu, hd => by
      rw [count_cons_self] at hd
      have hd_lt : d < k := by omega
      simp only [dyckFill, hd_lt, ↓reduceDIte]
      have hdrop : (List.finRange k).drop d = ⟨d, hd_lt⟩ :: (List.finRange k).drop (d + 1) := by
        have hlen : d < (List.finRange k).length := by simpa using hd_lt
        rw [List.drop_eq_getElem_cons hlen, List.getElem_finRange]; rfl
      rw [hdrop]
      exact .right (isShuffleOf_dyckFill k s u (d + 1) hu (by omega))

private lemma idxOf_dyckFill_lt {k : ℕ} :
    ∀ (s : List DyckStep) (u d : ℕ),
      d ≤ u → u + s.count .U = k → d + s.count .D = k →
      (∀ i : ℕ, d + (s.take i).count .D ≤ u + (s.take i).count .U) →
      ∀ (a b : Fin k), u ≤ a.val → a < b →
        (dyckFill k u d s).idxOf a < (dyckFill k u d s).idxOf b
  | [], u, _, _, hu, _, _, a, _, hua, _ => by
      simp only [count_nil, Nat.add_zero] at hu; subst hu; exact absurd a.isLt (not_lt_of_ge hua)
  | .U :: s, u, d, _, hu, hd, hbal, a, b, hua, hab => by
      rw [count_cons_self] at hu
      have hu_lt : u < k := by omega
      simp only [dyckFill, hu_lt, ↓reduceDIte]
      have hbal' : ∀ i : ℕ, d + (s.take i).count .D ≤ (u + 1) + (s.take i).count .U := by
        intro i; have := hbal (i + 1)
        simp only [take_succ_cons, count_cons_self,
          count_cons_of_ne (by decide : DyckStep.U ≠ .D)] at this
        omega
      by_cases hau : a.val = u
      · have ha_eq : (⟨u, hu_lt⟩ : Fin k) = a := Fin.ext hau.symm
        have hb_ne : (⟨u, hu_lt⟩ : Fin k) ≠ b := by
          intro h; have : u = b.val := congrArg Fin.val h; have : a.val < b.val := hab; omega
        rw [ha_eq, idxOf_cons_self, idxOf_cons_ne _ (ha_eq ▸ hb_ne)]
        exact Nat.zero_lt_succ _
      · have hua' : u + 1 ≤ a.val := by omega
        have ha_ne : (⟨u, hu_lt⟩ : Fin k) ≠ a := fun h ↦ hau (congrArg Fin.val h).symm
        have hb_ne : (⟨u, hu_lt⟩ : Fin k) ≠ b := by
          intro h; have : u = b.val := congrArg Fin.val h; have : a.val < b.val := hab; omega
        rw [idxOf_cons_ne _ ha_ne, idxOf_cons_ne _ hb_ne]
        exact Nat.succ_lt_succ
          (idxOf_dyckFill_lt s (u + 1) d (by omega) (by omega) hd hbal' a b hua' hab)
  | .D :: s, u, d, _, hu, hd, hbal, a, b, hua, hab => by
      rw [count_cons_self] at hd
      have hd_lt : d < k := by omega
      have hd_lt_u : d < u := by
        have := hbal 1
        simp only [take_succ_cons, take_zero, count_cons_self, count_nil,
          count_cons_of_ne (by decide : DyckStep.D ≠ .U)] at this
        omega
      simp only [dyckFill, hd_lt, ↓reduceDIte]
      have hbal' : ∀ i : ℕ, (d + 1) + (s.take i).count .D ≤ u + (s.take i).count .U := by
        intro i; have := hbal (i + 1)
        simp only [take_succ_cons, count_cons_self,
          count_cons_of_ne (by decide : DyckStep.D ≠ .U)] at this
        omega
      have ha_ne : (⟨d, hd_lt⟩ : Fin k) ≠ a := by
        intro h; have : d = a.val := congrArg Fin.val h; omega
      have hb_ne : (⟨d, hd_lt⟩ : Fin k) ≠ b := by
        intro h; have : d = b.val := congrArg Fin.val h; have : a.val < b.val := hab; omega
      rw [idxOf_cons_ne _ ha_ne, idxOf_cons_ne _ hb_ne]
      exact Nat.succ_lt_succ
        (idxOf_dyckFill_lt s u (d + 1) (by omega) hu (by omega) hbal' a b hua hab)

private lemma stepsOfSeen_dyckFill {k : ℕ} :
    ∀ (s : List DyckStep) (u d : ℕ) (seen : List (Fin k)),
      d ≤ u → u + s.count .U = k → d + s.count .D = k →
      (∀ i : ℕ, d + (s.take i).count .D ≤ u + (s.take i).count .U) →
      (∀ a : Fin k, a ∈ seen ↔ a.val < u) →
      stepsOfSeen seen (dyckFill k u d s) = s
  | [], _, _, _, _, _, _, _, _ => rfl
  | .U :: s, u, d, seen, _, hu, hd, hbal, hseen => by
      rw [count_cons_self] at hu
      have hu_lt : u < k := by omega
      have hnot : (⟨u, hu_lt⟩ : Fin k) ∉ seen := by rw [hseen]; exact Nat.lt_irrefl u
      simp only [dyckFill, hu_lt, ↓reduceDIte, stepsOfSeen, hnot, ↓reduceIte]
      congr 1
      refine stepsOfSeen_dyckFill s (u + 1) d (⟨u, hu_lt⟩ :: seen) (by omega) (by omega) hd
        (fun i ↦ ?_) (fun a ↦ ?_)
      · have := hbal (i + 1)
        simp only [take_succ_cons, count_cons_self,
          count_cons_of_ne (by decide : DyckStep.U ≠ .D)] at this
        omega
      · simp only [mem_cons, hseen, Fin.ext_iff]; omega
  | .D :: s, u, d, seen, _, hu, hd, hbal, hseen => by
      rw [count_cons_self] at hd
      have hd_lt : d < k := by omega
      have hd_lt_u : d < u := by
        have := hbal 1
        simp only [take_succ_cons, take_zero, count_cons_self, count_nil,
          count_cons_of_ne (by decide : DyckStep.D ≠ .U)] at this
        omega
      have hin : (⟨d, hd_lt⟩ : Fin k) ∈ seen := (hseen _).mpr hd_lt_u
      simp only [dyckFill, hd_lt, ↓reduceDIte, stepsOfSeen, hin, ↓reduceIte]
      congr 1
      refine stepsOfSeen_dyckFill s u (d + 1) seen (by omega) hu (by omega) (fun i ↦ ?_) hseen
      have := hbal (i + 1)
      simp only [take_succ_cons, count_cons_self,
        count_cons_of_ne (by decide : DyckStep.D ≠ .U)] at this
      omega

private lemma dyckFill_stepsOfSeen {k : ℕ} {w₀ : List (Fin k)}
    (hw₀_idx : ∀ a b : Fin k, a < b → w₀.idxOf a < w₀.idxOf b)
    (hw₀_no : ¬ ∃ x y : Fin k, [x, y, y, x] <+ w₀) :
    ∀ (w : List (Fin k)) (pref : List (Fin k)) (u d : ℕ) (seen : List (Fin k)),
      pref ++ w = w₀ →
      d ≤ u → u ≤ k →
      (∀ a : Fin k, a ∈ seen ↔ a.val < u) →
      (∀ a : Fin k, a ∈ pref ↔ a.val < u) →
      (∀ a : Fin k, w.count a = if a.val < d then 0 else if a.val < u then 1 else 2) →
      dyckFill k u d (stepsOfSeen seen w) = w ∧
        (stepsOfSeen seen w).count .U = k - u ∧
        (stepsOfSeen seen w).count .D = k - d ∧
        (∀ i : ℕ, d + ((stepsOfSeen seen w).take i).count .D ≤
          u + ((stepsOfSeen seen w).take i).count .U)
  | [], _, u, d, _, _, hdu, huk, _, _, hcnt => by
      have hd_eq : d = k := by
        by_contra hne
        have hk : d < k := lt_of_le_of_ne (le_trans hdu huk) hne
        have hc := hcnt ⟨d, hk⟩
        simp only [count_nil, lt_irrefl, ↓reduceIte] at hc
        split_ifs at hc
      have hu_eq : u = k := by omega
      subst hd_eq hu_eq
      simp [stepsOfSeen, dyckFill]
  | c :: w, pref, u, d, seen, hpw, hdu, huk, hseen, hpref, hcnt => by
      have hc_pos : 0 < (c :: w).count c := count_pos_iff.mpr mem_cons_self
      have hdc : d ≤ c.val := by
        by_contra hlt
        have := hcnt c
        simp only [Nat.lt_of_not_le hlt, ↓reduceIte] at this
        omega
      by_cases hcu : c.val < u
      · have hc_in : c ∈ seen := (hseen c).mpr hcu
        have hcd : c.val = d := by
          by_contra hne
          have hgt : d < c.val := lt_of_le_of_ne hdc (Ne.symm hne)
          let x : Fin k := ⟨d, Nat.lt_trans hgt c.isLt⟩
          have hxc : x < c := hgt
          have hx_pref : x ∈ pref := (hpref x).mpr (Nat.lt_trans hgt hcu)
          have hc_pref : c ∈ pref := (hpref c).mpr hcu
          have hidx_lt : pref.idxOf x < pref.idxOf c := by
            have h1 : w₀.idxOf x = pref.idxOf x := by rw [← hpw, idxOf_append_of_mem hx_pref]
            have h2 : w₀.idxOf c = pref.idxOf c := by rw [← hpw, idxOf_append_of_mem hc_pref]
            rw [← h1, ← h2]; exact hw₀_idx x c hxc
          have hsub1 : [x, c] <+ pref := sublist_pair_of_idxOf_lt hidx_lt hc_pref
          have hx_w : x ∈ w := by
            have hcx := hcnt x
            have hx_ne_c : c ≠ x := Ne.symm (ne_of_lt hxc)
            rw [count_cons_of_ne hx_ne_c] at hcx
            have hxd : ¬ x.val < d := Nat.lt_irrefl d
            have hxu : x.val < u := Nat.lt_trans hgt hcu
            simp only [hxd, hxu, ↓reduceIte] at hcx
            exact count_pos_iff.mp (by omega)
          have hsub2 : [c, x] <+ c :: w := (singleton_sublist.mpr hx_w).cons_cons c
          exact hw₀_no ⟨x, c, by rw [← hpw]; exact hsub1.append hsub2⟩
        have hd_lt_k : d < k := hcd ▸ c.isLt
        have hc_eq_d : (⟨d, hd_lt_k⟩ : Fin k) = c := Fin.ext hcd.symm
        have hpw' : (pref ++ [c]) ++ w = w₀ := by simpa [append_assoc] using hpw
        have hpref' : ∀ a : Fin k, a ∈ pref ++ [c] ↔ a.val < u := by
          intro a; simp only [mem_append, mem_singleton, hpref]
          exact ⟨fun h ↦ h.elim id fun hac ↦ hac ▸ hcu, Or.inl⟩
        have hcnt' : ∀ a : Fin k, w.count a =
            if a.val < d + 1 then 0 else if a.val < u then 1 else 2 := by
          intro a
          have ha := hcnt a
          by_cases hac : a = c
          · subst hac; rw [count_cons_self] at ha; split_ifs at ha ⊢ <;> omega
          · rw [count_cons_of_ne (Ne.symm hac)] at ha
            have hne_val : a.val ≠ d := fun h ↦ hac (Fin.ext (h.trans hcd.symm))
            split_ifs at ha ⊢ <;> omega
        obtain ⟨ih_fill, ih_U, ih_D, ih_bal⟩ :=
          dyckFill_stepsOfSeen hw₀_idx hw₀_no w (pref ++ [c]) u (d + 1) seen hpw'
            (by omega) huk hseen hpref' hcnt'
        simp only [stepsOfSeen, hc_in, ↓reduceIte, dyckFill, hd_lt_k, ↓reduceDIte, hc_eq_d, ih_fill,
          count_cons_self, count_cons_of_ne (by decide : DyckStep.D ≠ .U), ih_U, ih_D, true_and]
        refine ⟨by omega, fun i ↦ ?_⟩
        rcases i with _ | i
        · simp [hdu]
        · have := ih_bal i
          simp only [take_succ_cons, count_cons_self,
            count_cons_of_ne (by decide : DyckStep.D ≠ .U)]
          omega
      · have hc_notin : c ∉ seen := mt (hseen c).mp hcu
        have huc : u ≤ c.val := Nat.le_of_not_lt hcu
        have hcu_eq : c.val = u := by
          by_contra hne
          have hgt : u < c.val := lt_of_le_of_ne huc (Ne.symm hne)
          let x : Fin k := ⟨u, Nat.lt_trans hgt c.isLt⟩
          have hx_not_pref : x ∉ pref := mt (hpref x).mp (Nat.lt_irrefl u)
          have hc_not_pref : c ∉ pref := mt (hpref c).mp hcu
          have hidx_x : w₀.idxOf x = pref.length + (c :: w).idxOf x := by
            rw [← hpw, idxOf_append_of_notMem hx_not_pref]
          have hidx_c : w₀.idxOf c = pref.length := by
            rw [← hpw, idxOf_append_of_notMem hc_not_pref, idxOf_cons_self, Nat.add_zero]
          have hlt_w₀ : w₀.idxOf x < w₀.idxOf c := hw₀_idx x c hgt
          omega
        have hu_lt_k : u < k := hcu_eq ▸ c.isLt
        have hc_eq_u : (⟨u, hu_lt_k⟩ : Fin k) = c := Fin.ext hcu_eq.symm
        have hpw' : (pref ++ [c]) ++ w = w₀ := by simpa [append_assoc] using hpw
        have hseen' : ∀ a : Fin k, a ∈ c :: seen ↔ a.val < u + 1 := by
          intro a; simp only [mem_cons, hseen, Fin.ext_iff, hcu_eq]; omega
        have hpref' : ∀ a : Fin k, a ∈ pref ++ [c] ↔ a.val < u + 1 := by
          intro a; simp only [mem_append, mem_singleton, hpref, Fin.ext_iff, hcu_eq]; omega
        have hcnt' : ∀ a : Fin k, w.count a =
            if a.val < d then 0 else if a.val < u + 1 then 1 else 2 := by
          intro a
          have ha := hcnt a
          by_cases hac : a = c
          · subst hac; rw [count_cons_self] at ha; split_ifs at ha ⊢ <;> omega
          · rw [count_cons_of_ne (Ne.symm hac)] at ha
            have hne_val : a.val ≠ u := fun h ↦ hac (Fin.ext (h.trans hcu_eq.symm))
            split_ifs at ha ⊢ <;> omega
        obtain ⟨ih_fill, ih_U, ih_D, ih_bal⟩ :=
          dyckFill_stepsOfSeen hw₀_idx hw₀_no w (pref ++ [c]) (u + 1) d (c :: seen) hpw'
            (by omega) (by omega) hseen' hpref' hcnt'
        simp only [stepsOfSeen, hc_notin, ↓reduceIte, dyckFill, hu_lt_k, ↓reduceDIte, hc_eq_u,
          ih_fill, count_cons_self, count_cons_of_ne (by decide : DyckStep.U ≠ .D), ih_U, ih_D,
          true_and]
        refine ⟨by omega, fun i ↦ ?_⟩
        rcases i with _ | i
        · simp [hdu]
        · have := ih_bal i
          simp only [take_succ_cons, count_cons_self,
            count_cons_of_ne (by decide : DyckStep.U ≠ .D)]
          omega

/-- A canonical word `w ∈ canonicalWords k` is a shuffle square if and only if it contains no
scattered subword `[x, y, y, x]` (Proposition 3). -/
theorem isShuffleSquare_iff_not_sublist_xyyx {k : ℕ} {w : List (Fin k)}
    (hw : w ∈ canonicalWords k) :
    IsShuffleSquare w ↔ ¬ ∃ x y : Fin k, [x, y, y, x] <+ w := by
  have hcan := isCanonicalWord_iff_idxOf_lt.mp (mem_canonicalWords.mp hw)
  refine ⟨not_sublist_xyyx_of_isShuffleSquare hcan.1, fun hno ↦ ?_⟩
  obtain ⟨hfill, hU, hD, _⟩ := dyckFill_stepsOfSeen hcan.2 hno w [] 0 0 [] rfl
    (le_refl 0) (Nat.zero_le k) (fun a ↦ by simp) (fun a ↦ by simp) (fun a ↦ by simp [hcan.1 a])
  have hshuf := isShuffleOf_dyckFill k (stepsOfSeen [] w) 0 0
    (by simpa using hU) (by simpa using hD)
  rw [hfill, drop_zero] at hshuf
  exact isShuffleSquare_iff.mpr ⟨List.finRange k, hshuf⟩

/-- The number of shuffle squares in the canonical word set $C_k$ equals the $k$-th Catalan
number `catalan k` (Proposition 3). -/
theorem card_canonicalWords_isShuffleSquare (k : ℕ) :
    ((canonicalWords k).filter IsShuffleSquare).card = catalan k := by
  let dom := { w : List (Fin k) // w ∈ (canonicalWords k).filter IsShuffleSquare }
  let cod := { d : DyckWord // d.semilength = k }
  have hfwd_aux : ∀ w : dom,
      ∃ (hcU : (stepsOfSeen [] w.1).count .U = k)
        (hcD : (stepsOfSeen [] w.1).count .D = k)
        (hbal : ∀ i : ℕ, ((stepsOfSeen [] w.1).take i).count .D ≤
          ((stepsOfSeen [] w.1).take i).count .U),
        dyckFill k 0 0 (stepsOfSeen [] w.1) = w.1 := by
    intro ⟨w, hw⟩
    obtain ⟨hw_can, hw_shuf⟩ := Finset.mem_filter.mp hw
    have hcan := isCanonicalWord_iff_idxOf_lt.mp (mem_canonicalWords.mp hw_can)
    have hno := (isShuffleSquare_iff_not_sublist_xyyx hw_can).mp hw_shuf
    obtain ⟨hfill, hU, hD, hbal⟩ := dyckFill_stepsOfSeen hcan.2 hno w [] 0 0 [] rfl
      (le_refl 0) (Nat.zero_le k) (fun a ↦ by simp) (fun a ↦ by simp) (fun a ↦ by simp [hcan.1 a])
    exact ⟨by simpa using hU, by simpa using hD, fun i ↦ by simpa using hbal i, hfill⟩
  let toFun : dom → cod := fun w ↦
    let h := hfwd_aux w
    ⟨⟨stepsOfSeen [] w.1, h.1.trans h.2.1.symm, h.2.2.1⟩, h.1⟩
  let invFun : cod → dom := fun d ↦
    let w := dyckFill k 0 0 d.1.toList
    have hU : d.1.toList.count .U = k := d.2
    have hD : d.1.toList.count .D = k := d.1.count_U_eq_count_D.symm.trans d.2
    have hshuf : IsShuffleOf (List.finRange k) (List.finRange k) w := by
      simpa using isShuffleOf_dyckFill k d.1.toList 0 0 (by simpa using hU) (by simpa using hD)
    have hcnt : ∀ a : Fin k, w.count a = 2 := fun a ↦ by
      rw [← hshuf.count_eq a, count_finRange]
    have hidx : ∀ a b : Fin k, a < b → w.idxOf a < w.idxOf b := fun a b hab ↦
      idxOf_dyckFill_lt d.1.toList 0 0 (le_refl 0) (by simpa using hU) (by simpa using hD)
        (fun i ↦ by simpa using d.1.count_D_le_count_U i) a b (Nat.zero_le a.val) hab
    ⟨w, Finset.mem_filter.mpr
      ⟨mem_canonicalWords.mpr (isCanonicalWord_iff_idxOf_lt.mpr ⟨hcnt, hidx⟩),
       isShuffleSquare_iff.mpr ⟨List.finRange k, hshuf⟩⟩⟩
  have e : dom ≃ cod :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun w ↦ Subtype.ext (hfwd_aux w).2.2.2
      right_inv := fun d ↦ by
        apply Subtype.ext
        ext1
        exact stepsOfSeen_dyckFill d.1.toList 0 0 [] (le_refl 0)
          (by simpa [DyckWord.semilength] using d.2)
          (by simpa [DyckWord.semilength] using d.1.count_U_eq_count_D.symm.trans d.2)
          (fun i ↦ by simpa using d.1.count_D_le_count_U i)
          (fun a ↦ by simp) }
  rw [← DyckWord.card_dyckWord_semilength_eq_catalan k,
    ← Fintype.card_coe ((canonicalWords k).filter IsShuffleSquare)]
  exact Fintype.card_congr e

/-- Catalan recurrence relation $(k + 1) \cdot |\{w \in C_k \mid \text{IsShuffleSquare } w\}| =
\binom{2k}{k}$. -/
theorem succ_mul_card_canonicalWords_isShuffleSquare (k : ℕ) :
    (k + 1) * ((canonicalWords k).filter IsShuffleSquare).card = (2 * k).choose k := by
  rw [card_canonicalWords_isShuffleSquare, succ_mul_catalan_eq_centralBinom,
    Nat.centralBinom_eq_two_mul_choose]

/-- Closed-form Catalan count $|\{w \in C_k \mid \text{IsShuffleSquare } w\}| =
\frac{1}{k+1}\binom{2k}{k}$ (Proposition 3). -/
theorem card_canonicalWords_isShuffleSquare_eq_choose_div (k : ℕ) :
    ((canonicalWords k).filter IsShuffleSquare).card = (2 * k).choose k / (k + 1) := by
  rw [card_canonicalWords_isShuffleSquare, catalan_eq_centralBinom_div,
    Nat.centralBinom_eq_two_mul_choose]

end Papers.arxiv_2308_13882
