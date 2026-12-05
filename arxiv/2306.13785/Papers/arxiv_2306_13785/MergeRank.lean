module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kokorin, Vitaly Aksenov, Alena
   Martsenyuk, "Parallel-batched Interpolation Search Tree", arXiv:2306.13785,
   https://arxiv.org/abs/2306.13785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13785.Primitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Divide-and-Conquer Parallel `Merge`, `Rank`, and `Difference`

This module formalizes the remaining Section 2.4 parallel primitives from Kokorin, Aksenov,
and Martsenyuk, *Parallel-batched Interpolation Search Tree* (`arXiv:2306.13785`,
`main.tex:209-214`) as genuine fork-join divide-and-conquer algorithms (`Timed`), proving both
exact functional correctness and exact `O(|A| + |B|)` work / `O(log^2(|A| + |B|))` span bounds
unconditionally under standard Lean axioms.

## Main definitions

* `pmerge`: divide-and-conquer parallel sorted merge (`Merge(A, B)`).
* `prank`: divide-and-conquer parallel sorted rank (`Rank(A, B)`).
* `pdiff`: parallel sorted difference (`Difference(A, B)`) built on `prank` and `filterTimed`.

## Main results

* `pmerge_spec`, `work_pmerge_le`, `span_pmerge_le`.
* `prank_spec`, `work_prank_le`, `span_prank_le`.
* `pdiff_spec`, `work_pdiff_le`, `span_pdiff_le`.
-/

public section

namespace Papers.arxiv_2306_13785

/-! ### Arithmetic Helpers for `3/4` Divide-and-Conquer Recurrences -/

private theorem depth_le_of_four_pow {d N : ℕ} (hN : 1 ≤ N) (h : 4 ^ d ≤ 3 ^ d * N) :
    d ≤ 3 * Nat.log 2 N + 2 := by
  let k := d / 3
  let r := d % 3
  have hd : d = 3 * k + r := (Nat.div_add_mod d 3).symm
  have hr : r < 3 := Nat.mod_lt d (by omega)
  have h54 : 2 ^ k * 3 ^ d ≤ 4 ^ d := by
    rw [hd, pow_add, pow_add, pow_mul, pow_mul]
    have hbase : (2 * 3 ^ 3) ^ k ≤ (4 ^ 3) ^ k := Nat.pow_le_pow_left (by norm_num) k
    have hrem : 3 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by omega) r
    have hmul : 2 ^ k * (3 ^ 3) ^ k = (2 * 3 ^ 3) ^ k := (Nat.mul_pow 2 (3 ^ 3) k).symm
    calc 2 ^ k * ((3 ^ 3) ^ k * 3 ^ r) = (2 ^ k * (3 ^ 3) ^ k) * 3 ^ r := by ring
      _ = (2 * 3 ^ 3) ^ k * 3 ^ r := by rw [hmul]
      _ ≤ (4 ^ 3) ^ k * 4 ^ r := Nat.mul_le_mul hbase hrem
  have h2k : 2 ^ k ≤ N := by
    have h1 : 2 ^ k * 3 ^ d ≤ N * 3 ^ d := by linarith
    exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by omega))
  have hklog : k ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr h2k
  omega

private theorem log_four_mul_ge {x N : ℕ} (h : N + 4 ≤ 4 * (x + 4)) :
    Nat.log 2 (N + 4) ≤ Nat.log 2 (x + 4) + 2 := by
  have h1 : Nat.log 2 (N + 4) ≤ Nat.log 2 (4 * (x + 4)) := Nat.log_mono_right h
  have h2 : Nat.log 2 (4 * (x + 4)) = Nat.log 2 (x + 4) + 2 := by
    have h4 : 4 * (x + 4) = ((x + 4) * 2) * 2 := by ring
    rw [h4, Nat.log_mul_base (by omega) (by omega), Nat.log_mul_base (by omega) (by omega)]
  omega

private theorem two_mul_log_add_four_le (N : ℕ) :
    2 * Nat.log 2 (N + 4) ≤ 2 * N + 4 := by
  rcases N with _ | _ | m
  · decide
  · decide
  · have hq : m + 6 ≤ 2 * ((m + 6) / 2) + 1 := by omega
    have h2 : ∀ s : ℕ, 3 ≤ s → 2 * s + 1 < 2 ^ (s + 2) := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => decide
      | succ j _ ih =>
        rw [show j + 1 + 2 = (j + 2) + 1 by omega, pow_succ]
        omega
    have hpow : m + 6 < 2 ^ ((m + 6) / 2 + 2) :=
      lt_of_le_of_lt hq (h2 ((m + 6) / 2) (by omega))
    have hlt2 := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hpow
    have hadd : m + 1 + 1 + 4 = m + 6 := by omega
    rw [hadd]
    omega

/-- Helper trimming a trailing duplicate pivot from `bs.take q` in `O(1)` time. -/
private def trimPivot {K : Type*} [DecidableEq K] (bs : List K) (q : ℕ) (pivot : K) :
    List K × Bool :=
  let bL0 := bs.take q
  if hq : 0 < q ∧ q ≤ bs.length then
    if bs[q - 1]'(by omega) = pivot then (bL0.dropLast, true) else (bL0, false)
  else (bL0, false)

private theorem trimPivot_length_le {K : Type*} [DecidableEq K] (bs : List K) (q : ℕ) (pivot : K) :
    (trimPivot bs q pivot).1.length ≤ min q bs.length := by
  unfold trimPivot
  dsimp only
  split_ifs <;> simp [List.length_take]

private theorem trimPivot_sublist {K : Type*} [DecidableEq K] (bs : List K) (q : ℕ) (pivot : K) :
    (trimPivot bs q pivot).1.Sublist (bs.take q) := by
  unfold trimPivot
  dsimp only
  split_ifs
  · exact List.dropLast_sublist _
  · exact List.Sublist.refl _
  · exact List.Sublist.refl _

private theorem trimPivot_eq_dropLast {K : Type*} [DecidableEq K] {bs : List K} {q : ℕ} {pivot : K}
    (hq : 0 < q ∧ q ≤ bs.length) (heq : bs[q - 1]'(by omega) = pivot) :
    trimPivot bs q pivot = ((bs.take q).dropLast, true) := by
  unfold trimPivot
  dsimp only
  simp only [hq, and_self, ↓reduceDIte, heq, ↓reduceIte]

private theorem trimPivot_eq_take_of_ne {K : Type*} [DecidableEq K] {bs : List K} {q : ℕ}
    {pivot : K} (hq : 0 < q ∧ q ≤ bs.length) (hne : bs[q - 1]'(by omega) ≠ pivot) :
    trimPivot bs q pivot = (bs.take q, false) := by
  unfold trimPivot
  dsimp only
  simp only [hq, and_self, ↓reduceDIte, hne, ↓reduceIte]

private theorem trimPivot_eq_take_of_not {K : Type*} [DecidableEq K] {bs : List K} {q : ℕ}
    {pivot : K} (hnot : ¬ (0 < q ∧ q ≤ bs.length)) :
    trimPivot bs q pivot = (bs.take q, false) := by
  unfold trimPivot
  dsimp only
  simp only [hnot, ↓reduceDIte]

/-! ### Section 2.4: Divide-and-Conquer Parallel `Merge` -/

/-- Divide-and-conquer parallel `Merge(A, B)` (`main.tex:209`), producing the strictly sorted
deduplicated union of two strictly sorted lists in `O(|A| + |B|)` work and
`O(log^2(|A| + |B|))` span. -/
def pmerge {K : Type*} [LinearOrder K] (a b : List K) : Timed (List K) :=
  if hlen : a.length < b.length then
    pmerge b a
  else
    match b with
    | [] => Timed.pure a
    | bhd :: btl =>
      have hbs_pos : 0 < (bhd :: btl).length := Nat.succ_pos _
      have ha_pos : 0 < a.length := by omega
      let mid := a.length / 2
      have hmid : mid < a.length := by omega
      let pivot := a[mid]
      let qT := binarySearchTimed (bhd :: btl) pivot
      let q := qT.val
      have hL_dec : (a.take mid).length + (trimPivot (bhd :: btl) q pivot).1.length <
          a.length + (bhd :: btl).length := by
        have hbL := trimPivot_length_le (bhd :: btl) q pivot
        have haL : (a.take mid).length = mid := by rw [List.length_take]; omega
        omega
      have hR_dec : (a.drop (mid + 1)).length + ((bhd :: btl).drop q).length <
          a.length + (bhd :: btl).length := by
        have haR : (a.drop (mid + 1)).length = a.length - mid - 1 := by
          rw [List.length_drop]; omega
        have hbR : ((bhd :: btl).drop q).length = (bhd :: btl).length - q := List.length_drop
        omega
      let resL := pmerge (a.take mid) (trimPivot (bhd :: btl) q pivot).1
      let resR := pmerge (a.drop (mid + 1)) ((bhd :: btl).drop q)
      ⟨resL.val ++ pivot :: resR.val, .seq qT.dag (.par resL.dag resR.dag)⟩
termination_by (a.length + b.length, if a.length < b.length then 1 else 0)
decreasing_by
  · rw [Nat.add_comm b.length a.length]
    exact Prod.Lex.right _ (by
      have hnot : ¬ b.length < a.length := by omega
      simp [hlen, hnot])
  · simp_wf
    exact Prod.Lex.left _ _ (by simpa [List.length_take] using hL_dec)
  · simp_wf
    exact Prod.Lex.left _ _ (by simpa [List.length_drop] using hR_dec)

private theorem pmerge_lt {K : Type*} [LinearOrder K] {a b : List K} (h : a.length < b.length) :
    pmerge a b = pmerge b a := by
  conv_lhs => unfold pmerge
  simp only [h, ↓reduceDIte]

private theorem pmerge_nil_right {K : Type*} [LinearOrder K] (a : List K) :
    pmerge a [] = Timed.pure a := by
  conv_lhs => unfold pmerge
  have h : ¬ a.length < ([] : List K).length := by simp
  simp only [h, ↓reduceDIte]

private theorem pmerge_cons_ge {K : Type*} [LinearOrder K] {a : List K} (bhd : K) (btl : List K)
    (h : (bhd :: btl).length ≤ a.length) :
    pmerge a (bhd :: btl) =
      let bs := bhd :: btl
      let mid := a.length / 2
      let pivot := a[mid]'(by simp at h; omega)
      let qT := binarySearchTimed bs pivot
      let q := qT.val
      let resL := pmerge (a.take mid) (trimPivot bs q pivot).1
      let resR := pmerge (a.drop (mid + 1)) (bs.drop q)
      ⟨resL.val ++ pivot :: resR.val, .seq qT.dag (.par resL.dag resR.dag)⟩ := by
  conv_lhs => unfold pmerge
  have hnot : ¬ a.length < (bhd :: btl).length := not_lt.mpr h
  simp only [hnot, ↓reduceDIte]

private theorem pmerge_split_bounds {K : Type*} [LinearOrder K] {u bs : List K}
    (hbs_pos : 0 < bs.length) (hvu : bs.length ≤ u.length) (q : ℕ) (pivot : K) :
    let mid := u.length / 2
    0 < u.length ∧ mid < u.length ∧
      (u.take mid).length = mid ∧
      (u.drop (mid + 1)).length = u.length - mid - 1 ∧
      (trimPivot bs q pivot).1.length ≤ min q bs.length ∧
      (bs.drop q).length = bs.length - q := by
  refine ⟨by omega, by omega, ?_, ?_, trimPivot_length_le bs q pivot, List.length_drop⟩
  · rw [List.length_take]; omega
  · rw [List.length_drop]; omega

/-- Functional correctness of `pmerge`: output is strictly sorted and has membership
`x ∈ a ∨ x ∈ b`. -/
theorem pmerge_spec {K : Type*} [LinearOrder K] {a b : List K}
    (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·)) :
    (pmerge a b).val.Pairwise (· < ·) ∧
    ∀ x : K, x ∈ (pmerge a b).val ↔ x ∈ a ∨ x ∈ b := by
  induction hN : a.length + b.length using Nat.strong_induction_on generalizing a b with
  | ind N ih =>
    have hmain : ∀ {u v : List K}, u.length + v.length = N → v.length ≤ u.length →
        u.Pairwise (· < ·) → v.Pairwise (· < ·) →
        (pmerge u v).val.Pairwise (· < ·) ∧
        ∀ x : K, x ∈ (pmerge u v).val ↔ x ∈ u ∨ x ∈ v := by
      intro u v huv hvu hu hv
      match v with
      | [] =>
        rw [pmerge_nil_right]
        exact ⟨hu, fun x ↦ by simp⟩
      | bhd :: btl =>
        set bs := bhd :: btl
        have hbs_pos : 0 < bs.length := Nat.succ_pos _
        have hmid : u.length / 2 < u.length := by omega
        set mid := u.length / 2
        set pivot := u[mid]
        set aL := u.take mid
        set aR := u.drop (mid + 1)
        set q := (binarySearchTimed bs pivot).val
        have hq_eq : q = elemRank bs pivot := binarySearchTimed_val hv pivot
        have hq_le : q ≤ bs.length := by rw [hq_eq]; exact elemRank_le_length bs pivot
        set bL0 := bs.take q
        set bL := (trimPivot bs q pivot).1
        set bR := bs.drop q
        have hval : (pmerge u bs).val = (pmerge aL bL).val ++ pivot :: (pmerge aR bR).val := by
          rw [pmerge_cons_ge bhd btl hvu]
        have hpw_aL : aL.Pairwise (· < ·) := pairwise_lt_take hu mid
        have hpw_aR : aR.Pairwise (· < ·) := pairwise_lt_drop hu (mid + 1)
        have hpw_bL0 : bL0.Pairwise (· < ·) := pairwise_lt_take hv q
        have hpw_bL : bL.Pairwise (· < ·) := hpw_bL0.sublist (trimPivot_sublist bs q pivot)
        have hpw_bR : bR.Pairwise (· < ·) := pairwise_lt_drop hv q
        rcases pmerge_split_bounds hbs_pos hvu q pivot with
          ⟨_, _, haL_len, haR_len, hbL_len, hbR_len⟩
        change aL.length = mid at haL_len
        change aR.length = u.length - mid - 1 at haR_len
        change bL.length ≤ min q bs.length at hbL_len
        change bR.length = bs.length - q at hbR_len
        have hL_lt : aL.length + bL.length < N := by omega
        have hR_lt : aR.length + bR.length < N := by omega
        rcases ih _ hL_lt hpw_aL hpw_bL rfl with ⟨hpwL, hmemL⟩
        rcases ih _ hR_lt hpw_aR hpw_bR rfl with ⟨hpwR, hmemR⟩
        have haL_lt : ∀ x ∈ aL, x < pivot := by
          intro x hx
          rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
          have hi' : i < mid := by omega
          have hget : aL[i]'hi = u[i]'(by omega) := List.getElem_take
          rw [hget]
          exact getElem_lt_getElem_of_pairwise_lt hu (by omega) hmid hi'
        have haR_gt : ∀ x ∈ aR, pivot < x := by
          intro x hx
          rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
          have hi' : mid + 1 + i < u.length := by omega
          have hget : aR[i]'hi = u[mid + 1 + i]'hi' := List.getElem_drop
          rw [hget]
          exact getElem_lt_getElem_of_pairwise_lt hu hmid hi' (by omega)
        rcases elemRank_partition hv pivot with ⟨hbL0_le, hbR_gt⟩
        rw [← hq_eq] at hbL0_le hbR_gt
        have hbL_lt : ∀ x ∈ bL, x < pivot := by
          intro x hx
          by_cases hpos : 0 < q
          · have hqcond : 0 < q ∧ q ≤ bs.length := ⟨hpos, hq_le⟩
            by_cases heq : bs[q - 1]'(by omega) = pivot
            · have hbL_eq : bL = bL0.dropLast := by
                change (trimPivot bs q pivot).1 = bL0.dropLast
                rw [trimPivot_eq_dropLast hqcond heq]
              rw [hbL_eq] at hx
              rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
              have hbL0_len : bL0.length = q := by rw [List.length_take]; omega
              have hi_lt : i < q - 1 := by rw [List.length_dropLast, hbL0_len] at hi; omega
              have hi_bL0 : i < bL0.length := by omega
              have hget1 : bL0.dropLast[i]'hi = bL0[i]'hi_bL0 := List.getElem_dropLast hi
              have hget2 : bL0[i]'hi_bL0 = bs[i]'(by omega) := List.getElem_take
              rw [hget1, hget2, ← heq]
              exact getElem_lt_getElem_of_pairwise_lt hv (by omega) (by omega) hi_lt
            · have hbL_eq : bL = bL0 := by
                change (trimPivot bs q pivot).1 = bL0
                rw [trimPivot_eq_take_of_ne hqcond heq]
              rw [hbL_eq] at hx
              refine lt_of_le_of_ne (hbL0_le x hx) ?_
              intro hxp; subst hxp
              rcases (mem_iff_elemRank hv pivot).mp (List.mem_of_mem_take hx) with ⟨_, hlast⟩
              have hlast' : bs[q - 1]'(by omega) = pivot := by simpa [hq_eq] using hlast
              exact heq hlast'
          · have hq0 : q = 0 := by omega
            have hbL_eq : bL = [] := by
              have hsub : bL.Sublist bL0 := trimPivot_sublist bs q pivot
              have : bL0 = [] := by simp [bL0, hq0]
              rw [this] at hsub
              exact List.eq_nil_of_sublist_nil hsub
            rw [hbL_eq] at hx; simp at hx
        have hbL_mem_iff : ∀ x, x ∈ bL ↔ x ∈ bL0 ∧ x ≠ pivot := by
          intro x
          constructor
          · intro hx
            exact ⟨(trimPivot_sublist bs q pivot).mem hx, ne_of_lt (hbL_lt x hx)⟩
          · rintro ⟨hx, hne⟩
            by_cases hpos : 0 < q
            · have hqcond : 0 < q ∧ q ≤ bs.length := ⟨hpos, hq_le⟩
              by_cases heq : bs[q - 1]'(by omega) = pivot
              · have hbL_eq : bL = bL0.dropLast := by
                  change (trimPivot bs q pivot).1 = bL0.dropLast
                  rw [trimPivot_eq_dropLast hqcond heq]
                rw [hbL_eq]
                rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
                have hbL0_len : bL0.length = q := by rw [List.length_take]; omega
                have hlt : i < q - 1 := by
                  by_contra hge
                  have hi_eq : i = q - 1 := by omega
                  have hget : bL0[i]'hi = bs[q - 1]'(by omega) := by
                    rw [List.getElem_take]; congr 1
                  exact hne (hget.trans heq)
                have hi_dl : i < bL0.dropLast.length := by
                  rw [List.length_dropLast, hbL0_len]; omega
                refine List.mem_iff_getElem.mpr ⟨i, hi_dl, List.getElem_dropLast hi_dl⟩
              · have hbL_eq : bL = bL0 := by
                  change (trimPivot bs q pivot).1 = bL0
                  rw [trimPivot_eq_take_of_ne hqcond heq]
                rwa [hbL_eq]
            · have hq0 : q = 0 := by omega
              simp [bL0, hq0] at hx
        have hresL_lt : ∀ x ∈ (pmerge aL bL).val, x < pivot := by
          intro x hx
          rcases (hmemL x).mp hx with h | h
          · exact haL_lt x h
          · exact hbL_lt x h
        have hresR_gt : ∀ x ∈ (pmerge aR bR).val, pivot < x := by
          intro x hx
          rcases (hmemR x).mp hx with h | h
          · exact haR_gt x h
          · exact hbR_gt x h
        rw [hval]
        constructor
        · rw [List.pairwise_append]
          refine ⟨hpwL, List.pairwise_cons.mpr ⟨hresR_gt, hpwR⟩, ?_⟩
          intro x hx y hy
          rcases List.mem_cons.mp hy with rfl | hyR
          · exact hresL_lt x hx
          · exact lt_trans (hresL_lt x hx) (hresR_gt y hyR)
        · intro x
          have hu_split : u = aL ++ pivot :: aR := by
            have h1 : u.drop mid = pivot :: aR := List.drop_eq_getElem_cons hmid
            calc u = aL ++ u.drop mid := (List.take_append_drop mid u).symm
              _ = aL ++ pivot :: aR := by rw [h1]
          have hbs_split : bs = bL0 ++ bR := (List.take_append_drop q bs).symm
          simp only [List.mem_append, List.mem_cons, hmemL, hmemR, hbL_mem_iff]
          constructor
          · rintro ((h | ⟨h, _⟩) | rfl | (h | h))
            · exact Or.inl (by rw [hu_split]; exact List.mem_append_left _ h)
            · exact Or.inr (by rw [hbs_split]; exact List.mem_append_left _ h)
            · exact Or.inl (by rw [hu_split]; exact List.mem_append_right _ List.mem_cons_self)
            · exact Or.inl
                (by rw [hu_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
            · exact Or.inr (by rw [hbs_split]; exact List.mem_append_right _ h)
          · rintro (hu_mem | hbs_mem)
            · rw [hu_split] at hu_mem
              simp only [List.mem_append, List.mem_cons] at hu_mem
              rcases hu_mem with h | rfl | h
              · exact Or.inl (Or.inl h)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl h))
            · rw [hbs_split] at hbs_mem
              rcases List.mem_append.mp hbs_mem with h | h
              · by_cases hxp : x = pivot
                · exact Or.inr (Or.inl hxp)
                · exact Or.inl (Or.inr ⟨h, hxp⟩)
              · exact Or.inr (Or.inr (Or.inr h))
    by_cases hlt : a.length < b.length
    · rw [pmerge_lt hlt]
      rcases hmain (by omega) (Nat.le_of_lt hlt) hb ha with ⟨hpw, hmem⟩
      exact ⟨hpw, fun x ↦ (hmem x).trans or_comm⟩
    · exact hmain hN (Nat.le_of_not_lt hlt) ha hb

private theorem pmerge_dag_step {K : Type*} [LinearOrder K] {u : List K} (bhd : K) (btl : List K)
    (hvu : (bhd :: btl).length ≤ u.length) :
    let bs := bhd :: btl
    let mid := u.length / 2
    let hmid : mid < u.length := by simp only [List.length_cons] at hvu; omega
    let pivot := u[mid]'hmid
    let qT := binarySearchTimed bs pivot
    let aL := u.take mid
    let aR := u.drop (mid + 1)
    let bL := (trimPivot bs qT.val pivot).1
    let bR := bs.drop qT.val
    (pmerge u bs).dag = ForkJoin.seq qT.dag (ForkJoin.par (pmerge aL bL).dag (pmerge aR bR).dag) ∧
      0 < u.length ∧ aL.length = mid ∧ aR.length = u.length - mid - 1 ∧
      bL.length ≤ min qT.val bs.length ∧ bR.length = bs.length - qT.val := by
  intro bs mid hmid pivot qT aL aR bL bR
  rcases pmerge_split_bounds (show 0 < bs.length from Nat.succ_pos _) hvu qT.val pivot with
    ⟨ha_pos, _, haL, haR, hbL, hbR⟩
  exact ⟨by rw [pmerge_cons_ge bhd btl hvu], ha_pos, haL, haR, hbL, hbR⟩

private theorem pmerge_work_aux {K : Type*} [LinearOrder K] (a b : List K) :
    (pmerge a b).dag.work + 2 * Nat.log 2 (a.length + b.length + 4) + 20 ≤
      30 * (a.length + b.length + 1) := by
  induction hN : a.length + b.length using Nat.strong_induction_on generalizing a b with
  | ind N ih =>
    have hmain : ∀ {u v : List K}, u.length + v.length = N → v.length ≤ u.length →
        (pmerge u v).dag.work + 2 * Nat.log 2 (N + 4) + 20 ≤ 30 * (N + 1) := by
      intro u v huv hvu
      match v with
      | [] =>
        rw [pmerge_nil_right]
        have hlog := two_mul_log_add_four_le N
        simp only [Timed.pure_dag, ForkJoin.work_atomic]
        omega
      | bhd :: btl =>
        rcases pmerge_dag_step bhd btl hvu with ⟨hdag, ha_pos, haL_len, haR_len, hbL_le, hbR_len⟩
        set bs := bhd :: btl
        set mid := u.length / 2
        have hmid : mid < u.length := by omega
        set pivot := u[mid]'hmid
        set qT := binarySearchTimed bs pivot
        set aL := u.take mid
        set aR := u.drop (mid + 1)
        set bL := (trimPivot bs qT.val pivot).1
        set bR := bs.drop qT.val
        set NL := aL.length + bL.length
        set NR := aR.length + bR.length
        have hsum_N : NL + NR ≤ N - 1 := by omega
        have hL_lt : NL < N := by omega
        have hR_lt : NR < N := by omega
        have ihL := ih NL hL_lt aL bL rfl
        have ihR := ih NR hR_lt aR bR rfl
        have hlogL := log_four_mul_ge (x := NL) (N := N) (by omega)
        have hlogR := log_four_mul_ge (x := NR) (N := N) (by omega)
        have hbs_w : qT.dag.work ≤ Nat.log 2 bs.length + 2 :=
          (binarySearchTimed_complexity bs pivot).1
        have hbs_log : Nat.log 2 bs.length ≤ Nat.log 2 (N + 4) := Nat.log_mono_right (by omega)
        rw [hdag]
        simp only [ForkJoin.work_seq, ForkJoin.work_par]
        omega
    by_cases hlt : a.length < b.length
    · rw [pmerge_lt hlt]
      exact hmain (by omega) (Nat.le_of_lt hlt)
    · exact hmain hN (Nat.le_of_not_lt hlt)

/-- Work bound for `pmerge`: `O(|A| + |B|)` (`main.tex:209`). -/
theorem work_pmerge_le {K : Type*} [LinearOrder K] (a b : List K) :
    (pmerge a b).dag.work ≤ 30 * (a.length + b.length + 1) := by
  have h := pmerge_work_aux a b
  omega

private theorem pmerge_span_depth {K : Type*} [LinearOrder K] (a b : List K) :
    ∃ d : ℕ, 4 ^ d ≤ 3 ^ d * max (a.length + b.length) 1 ∧
      (pmerge a b).dag.span ≤ d * (Nat.log 2 (a.length + b.length + 1) + 4) + 1 := by
  induction hN : a.length + b.length using Nat.strong_induction_on generalizing a b with
  | ind N ih =>
    have hmain : ∀ {u v : List K}, u.length + v.length = N → v.length ≤ u.length →
        ∃ d : ℕ, 4 ^ d ≤ 3 ^ d * max N 1 ∧
          (pmerge u v).dag.span ≤ d * (Nat.log 2 (N + 1) + 4) + 1 := by
      intro u v huv hvu
      match v with
      | [] =>
        rw [pmerge_nil_right]
        exact ⟨0, by omega, by simp⟩
      | bhd :: btl =>
        rcases pmerge_dag_step bhd btl hvu with ⟨hdag, ha_pos, haL_len, haR_len, hbL_le, hbR_len⟩
        set bs := bhd :: btl
        set mid := u.length / 2
        have hmid : mid < u.length := by omega
        set pivot := u[mid]'hmid
        set qT := binarySearchTimed bs pivot
        set aL := u.take mid
        set aR := u.drop (mid + 1)
        set bL := (trimPivot bs qT.val pivot).1
        set bR := bs.drop qT.val
        set NL := aL.length + bL.length
        set NR := aR.length + bR.length
        have hL_lt : NL < N := by omega
        have hR_lt : NR < N := by omega
        have hbs_pos : 0 < bs.length := Nat.succ_pos _
        have h4L : 4 * max NL 1 ≤ 3 * max N 1 := by omega
        have h4R : 4 * max NR 1 ≤ 3 * max N 1 := by omega
        rcases ih NL hL_lt aL bL rfl with ⟨dL, hpowL, hspL⟩
        rcases ih NR hR_lt aR bR rfl with ⟨dR, hpowR, hspR⟩
        set d := max dL dR + 1
        have hpow : 4 ^ d ≤ 3 ^ d * max N 1 := by
          rcases le_total dL dR with hle | hle
          · have hd : d = dR + 1 := by simp [d, max_eq_right hle]
            rw [hd, pow_succ, pow_succ]
            calc 4 ^ dR * 4 ≤ (3 ^ dR * max NR 1) * 4 := Nat.mul_le_mul_right 4 hpowR
              _ = 3 ^ dR * (4 * max NR 1) := by ring
              _ ≤ 3 ^ dR * (3 * max N 1) := Nat.mul_le_mul_left _ h4R
              _ = 3 ^ dR * 3 * max N 1 := by ring
          · have hd : d = dL + 1 := by simp [d, max_eq_left hle]
            rw [hd, pow_succ, pow_succ]
            calc 4 ^ dL * 4 ≤ (3 ^ dL * max NL 1) * 4 := Nat.mul_le_mul_right 4 hpowL
              _ = 3 ^ dL * (4 * max NL 1) := by ring
              _ ≤ 3 ^ dL * (3 * max N 1) := Nat.mul_le_mul_left _ h4L
              _ = 3 ^ dL * 3 * max N 1 := by ring
        have hlogL : Nat.log 2 (NL + 1) ≤ Nat.log 2 (N + 1) := Nat.log_mono_right (by omega)
        have hlogR : Nat.log 2 (NR + 1) ≤ Nat.log 2 (N + 1) := Nat.log_mono_right (by omega)
        have hbs_s : qT.dag.span ≤ Nat.log 2 bs.length + 2 :=
          (binarySearchTimed_complexity bs pivot).2
        have hbs_log : Nat.log 2 bs.length ≤ Nat.log 2 (N + 1) := Nat.log_mono_right (by omega)
        refine ⟨d, hpow, ?_⟩
        rw [hdag]
        simp only [ForkJoin.span_seq, ForkJoin.span_par]
        have hL_bnd : (pmerge aL bL).dag.span ≤ max dL dR * (Nat.log 2 (N + 1) + 4) + 1 := by
          have hmul := Nat.mul_le_mul (le_max_left dL dR) (Nat.add_le_add_right hlogL 4)
          omega
        have hR_bnd : (pmerge aR bR).dag.span ≤ max dL dR * (Nat.log 2 (N + 1) + 4) + 1 := by
          have hmul := Nat.mul_le_mul (le_max_right dL dR) (Nat.add_le_add_right hlogR 4)
          omega
        have hmax := max_le hL_bnd hR_bnd
        have hd_mul : d * (Nat.log 2 (N + 1) + 4) =
            max dL dR * (Nat.log 2 (N + 1) + 4) + (Nat.log 2 (N + 1) + 4) := by
          simp [d, Nat.add_mul]
        omega
    by_cases hlt : a.length < b.length
    · rw [pmerge_lt hlt]
      exact hmain (by omega) (Nat.le_of_lt hlt)
    · exact hmain hN (Nat.le_of_not_lt hlt)

/-- Span bound for `pmerge`: `O(log^2(|A| + |B|))` (`main.tex:209`). -/
theorem span_pmerge_le {K : Type*} [LinearOrder K] (a b : List K) :
    (pmerge a b).dag.span ≤ 15 * (Nat.clog 2 (a.length + b.length + 2) + 1) ^ 2 := by
  rcases pmerge_span_depth a b with ⟨d, hpow, hsp⟩
  have hd : d ≤ 3 * Nat.log 2 (max (a.length + b.length) 1) + 2 :=
    depth_le_of_four_pow (by omega) hpow
  have hlog0 : Nat.log 2 (max (a.length + b.length) 1) ≤ Nat.clog 2 (a.length + b.length + 2) :=
    le_trans (Nat.log_mono_right (by omega)) (Nat.log_le_clog 2 _)
  have hlog : Nat.log 2 (a.length + b.length + 1) ≤ Nat.clog 2 (a.length + b.length + 2) :=
    le_trans (Nat.log_mono_right (by omega)) (Nat.log_le_clog 2 _)
  set L := Nat.clog 2 (a.length + b.length + 2)
  have hmul := Nat.mul_le_mul (show d ≤ 3 * L + 2 by omega)
    (show Nat.log 2 (a.length + b.length + 1) + 4 ≤ L + 4 by omega)
  nlinarith

/-! ### Section 2.4: Divide-and-Conquer Parallel `Rank` and `Difference` -/

/-- Auxiliary divide-and-conquer parallel rank with accumulated offset: computes
`b.map (fun x ↦ offset + elemRank a x)`. -/
def prankAux {K : Type*} [LinearOrder K] (offset : ℕ) (a b : List K) : Timed (List ℕ) :=
  match b with
  | [] => Timed.pure []
  | bhd :: btl =>
    match a with
    | [] => Timed.pforMap (bhd :: btl) (fun _ ↦ Timed.pure offset)
    | ahd :: atl =>
      have has_pos : 0 < (ahd :: atl).length := Nat.succ_pos _
      have hbs_pos : 0 < (bhd :: btl).length := Nat.succ_pos _
      if hle : (bhd :: btl).length ≤ (ahd :: atl).length then
        let mid := (ahd :: atl).length / 2
        have hmid : mid < (ahd :: atl).length := by omega
        let pivot := (ahd :: atl)[mid]
        let qT := binarySearchTimed (bhd :: btl) pivot
        let q := qT.val
        let tp := trimPivot (bhd :: btl) q pivot
        have hL_dec : ((ahd :: atl).take mid).length + tp.1.length <
            (ahd :: atl).length + (bhd :: btl).length := by
          have hbL : tp.1.length ≤ min q (bhd :: btl).length :=
            trimPivot_length_le (bhd :: btl) q pivot
          have haL : ((ahd :: atl).take mid).length = mid := by rw [List.length_take]; omega
          omega
        have hR_dec : ((ahd :: atl).drop (mid + 1)).length + ((bhd :: btl).drop q).length <
            (ahd :: atl).length + (bhd :: btl).length := by
          have haR : ((ahd :: atl).drop (mid + 1)).length = (ahd :: atl).length - mid - 1 := by
            rw [List.length_drop]; omega
          have hbR : ((bhd :: btl).drop q).length = (bhd :: btl).length - q := List.length_drop
          omega
        let resL := prankAux offset ((ahd :: atl).take mid) tp.1
        let resR := prankAux (offset + mid + 1) ((ahd :: atl).drop (mid + 1)) ((bhd :: btl).drop q)
        let out := if tp.2 then resL.val ++ (offset + mid + 1) :: resR.val
          else resL.val ++ resR.val
        ⟨out, .seq qT.dag (.par resL.dag resR.dag)⟩
      else
        let mid := (bhd :: btl).length / 2
        have hmid : mid < (bhd :: btl).length := by omega
        let pivot := (bhd :: btl)[mid]
        let qT := binarySearchTimed (ahd :: atl) pivot
        let q := qT.val
        have hL_dec : ((ahd :: atl).take q).length + ((bhd :: btl).take mid).length <
            (ahd :: atl).length + (bhd :: btl).length := by
          have haL : ((ahd :: atl).take q).length = min q (ahd :: atl).length := List.length_take
          have hbL : ((bhd :: btl).take mid).length = mid := by rw [List.length_take]; omega
          omega
        have hR_dec : ((ahd :: atl).drop q).length + ((bhd :: btl).drop (mid + 1)).length <
            (ahd :: atl).length + (bhd :: btl).length := by
          have haR : ((ahd :: atl).drop q).length = (ahd :: atl).length - q := List.length_drop
          have hbR : ((bhd :: btl).drop (mid + 1)).length = (bhd :: btl).length - mid - 1 := by
            rw [List.length_drop]; omega
          omega
        let resL := prankAux offset ((ahd :: atl).take q) ((bhd :: btl).take mid)
        let resR := prankAux (offset + q) ((ahd :: atl).drop q) ((bhd :: btl).drop (mid + 1))
        ⟨resL.val ++ (offset + q) :: resR.val, .seq qT.dag (.par resL.dag resR.dag)⟩
termination_by a.length + b.length
decreasing_by
  · exact hL_dec
  · exact hR_dec
  · exact hL_dec
  · exact hR_dec

/-- Parallel `Rank(A, B)` (`main.tex:213-214`): computes `[ElemRank(A, B[0]), ...]`. -/
def prank {K : Type*} [LinearOrder K] (a b : List K) : Timed (List ℕ) :=
  prankAux 0 a b

private theorem prankAux_nil_right {K : Type*} [LinearOrder K] (offset : ℕ) (a : List K) :
    prankAux offset a [] = Timed.pure [] := by
  conv_lhs => unfold prankAux

private theorem prankAux_nil_left {K : Type*} [LinearOrder K] (offset : ℕ) (bhd : K)
    (btl : List K) :
    prankAux offset [] (bhd :: btl) = Timed.pforMap (bhd :: btl) (fun _ ↦ Timed.pure offset) := by
  conv_lhs => unfold prankAux

private theorem prankAux_cons_le {K : Type*} [LinearOrder K] (offset : ℕ)
    (ahd : K) (atl : List K) (bhd : K) (btl : List K)
    (hle : (bhd :: btl).length ≤ (ahd :: atl).length) :
    prankAux offset (ahd :: atl) (bhd :: btl) =
      let as := ahd :: atl
      let bs := bhd :: btl
      let mid := as.length / 2
      let pivot := as[mid]'(by simp [as, mid]; omega)
      let qT := binarySearchTimed bs pivot
      let q := qT.val
      let tp := trimPivot bs q pivot
      let resL := prankAux offset (as.take mid) tp.1
      let resR := prankAux (offset + mid + 1) (as.drop (mid + 1)) (bs.drop q)
      ⟨if tp.2 then resL.val ++ (offset + mid + 1) :: resR.val else resL.val ++ resR.val,
        .seq qT.dag (.par resL.dag resR.dag)⟩ := by
  conv_lhs => unfold prankAux
  simp only [hle, ↓reduceDIte]

private theorem prankAux_cons_gt {K : Type*} [LinearOrder K] (offset : ℕ)
    (ahd : K) (atl : List K) (bhd : K) (btl : List K)
    (hgt : ¬ (bhd :: btl).length ≤ (ahd :: atl).length) :
    prankAux offset (ahd :: atl) (bhd :: btl) =
      let as := ahd :: atl
      let bs := bhd :: btl
      let mid := bs.length / 2
      let pivot := bs[mid]'(by simp [bs, mid]; omega)
      let qT := binarySearchTimed as pivot
      let q := qT.val
      let resL := prankAux offset (as.take q) (bs.take mid)
      let resR := prankAux (offset + q) (as.drop q) (bs.drop (mid + 1))
      ⟨resL.val ++ (offset + q) :: resR.val, .seq qT.dag (.par resL.dag resR.dag)⟩ := by
  conv_lhs => unfold prankAux
  simp only [hgt, ↓reduceDIte]

private theorem prankAux_val {K : Type*} [LinearOrder K] (offset : ℕ) {a b : List K}
    (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·)) :
    (prankAux offset a b).val = b.map (fun x ↦ offset + elemRank a x) := by
  induction hN : a.length + b.length using Nat.strong_induction_on generalizing a b offset with
  | ind N ih =>
    match b with
    | [] => rw [prankAux_nil_right]; rfl
    | bhd :: btl =>
      match a with
      | [] =>
        rw [prankAux_nil_left]
        simp [Timed.pforMap_val]
      | ahd :: atl =>
        set as := ahd :: atl
        set bs := bhd :: btl
        have has_pos : 0 < as.length := Nat.succ_pos _
        have hbs_pos : 0 < bs.length := Nat.succ_pos _
        by_cases hle : bs.length ≤ as.length
        · set mid := as.length / 2
          have hmid : mid < as.length := by omega
          set pivot := as[mid]
          set q := (binarySearchTimed bs pivot).val
          have hq_eq : q = elemRank bs pivot := binarySearchTimed_val hb pivot
          have hq_le : q ≤ bs.length := by rw [hq_eq]; exact elemRank_le_length bs pivot
          set aL := as.take mid
          set aR := as.drop (mid + 1)
          set bL0 := bs.take q
          set tp := trimPivot bs q pivot
          set bL := tp.1
          set bR := bs.drop q
          have hpw_aL : aL.Pairwise (· < ·) := pairwise_lt_take ha mid
          have hpw_aR : aR.Pairwise (· < ·) := pairwise_lt_drop ha (mid + 1)
          have hpw_bL0 : bL0.Pairwise (· < ·) := pairwise_lt_take hb q
          have hpw_bL : bL.Pairwise (· < ·) := hpw_bL0.sublist (trimPivot_sublist bs q pivot)
          have hpw_bR : bR.Pairwise (· < ·) := pairwise_lt_drop hb q
          have hbL_len : bL.length ≤ min q bs.length := trimPivot_length_le bs q pivot
          have haL_len : aL.length = mid := by rw [List.length_take]; omega
          have haR_len : aR.length = as.length - mid - 1 := by rw [List.length_drop]; omega
          have hbR_len : bR.length = bs.length - q := List.length_drop
          have hL_lt : aL.length + bL.length < N := by omega
          have hR_lt : aR.length + bR.length < N := by omega
          have has_split : as = aL ++ [pivot] ++ aR := by
            have h1 : as.drop mid = pivot :: aR := List.drop_eq_getElem_cons hmid
            calc as = aL ++ as.drop mid := (List.take_append_drop mid as).symm
              _ = aL ++ (pivot :: aR) := by rw [h1]
              _ = aL ++ [pivot] ++ aR := by simp
          have haL_lt : ∀ y ∈ aL, y < pivot := by
            intro y hy
            rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
            have hi' : i < mid := by omega
            have hget : aL[i]'hi = as[i]'(by omega) := List.getElem_take
            rw [hget]
            exact getElem_lt_getElem_of_pairwise_lt ha (by omega) hmid hi'
          have haR_gt : ∀ y ∈ aR, pivot < y := by
            intro y hy
            rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
            have hi' : mid + 1 + i < as.length := by omega
            have hget : aR[i]'hi = as[mid + 1 + i]'hi' := List.getElem_drop
            rw [hget]
            exact getElem_lt_getElem_of_pairwise_lt ha hmid hi' (by omega)
          rcases elemRank_partition hb pivot with ⟨hbL0_le, hbR_gt⟩
          rw [← hq_eq] at hbL0_le hbR_gt
          have helem_lt : ∀ x, x < pivot → elemRank as x = elemRank aL x := by
            intro x hxp
            rw [has_split, elemRank_append, elemRank_append]
            have h1 : elemRank [pivot] x = 0 :=
              elemRank_eq_zero_of_forall_gt fun y hy ↦ by
                rw [List.mem_singleton.mp hy]; exact hxp
            have h2 : elemRank aR x = 0 :=
              elemRank_eq_zero_of_forall_gt fun y hy ↦ lt_trans hxp (haR_gt y hy)
            omega
          have helem_ge : ∀ x, pivot ≤ x → elemRank as x = mid + 1 + elemRank aR x := by
            intro x hpx
            rw [has_split, elemRank_append, elemRank_append]
            have h1 : elemRank aL x = mid := by
              rw [elemRank_eq_length_of_forall_le fun y hy ↦ le_trans (le_of_lt (haL_lt y hy)) hpx]
              exact haL_len
            have h2 : elemRank [pivot] x = 1 :=
              elemRank_eq_length_of_forall_le fun y hy ↦ by
                rw [List.mem_singleton.mp hy]; exact hpx
            omega
          have ihL := ih _ hL_lt offset hpw_aL hpw_bL rfl
          have ihR := ih _ hR_lt (offset + mid + 1) hpw_aR hpw_bR rfl
          rw [prankAux_cons_le offset ahd atl bhd btl hle]
          dsimp only
          change (if tp.2 then (prankAux offset aL bL).val ++ (offset + mid + 1) ::
              (prankAux (offset + mid + 1) aR bR).val
            else (prankAux offset aL bL).val ++ (prankAux (offset + mid + 1) aR bR).val) =
              bs.map (fun x ↦ offset + elemRank as x)
          rw [ihL, ihR]
          have hbs_split : bs = bL0 ++ bR := (List.take_append_drop q bs).symm
          by_cases hEq : tp.2 = true
          · have hq_pos : 0 < q := by
              by_contra h0
              have hnot : ¬ (0 < q ∧ q ≤ bs.length) := fun h ↦ h0 h.1
              have htp : tp = (bL0, false) := trimPivot_eq_take_of_not hnot
              rw [htp] at hEq; cases hEq
            have hqcond : 0 < q ∧ q ≤ bs.length := ⟨hq_pos, hq_le⟩
            have hlast_eq : bs[q - 1]'(by omega) = pivot := by
              by_contra hne
              have htp : tp = (bL0, false) := trimPivot_eq_take_of_ne hqcond hne
              rw [htp] at hEq; cases hEq
            have hbL_eq : bL = bL0.dropLast := by
              have htp : tp = (bL0.dropLast, true) := trimPivot_eq_dropLast hqcond hlast_eq
              rw [show bL = tp.1 from rfl, htp]
            have hbL0_len : bL0.length = q := by rw [List.length_take]; omega
            have hbL0_ne : bL0 ≠ [] := by intro h; rw [h] at hbL0_len; simp at hbL0_len; omega
            have hbL0_split : bL0 = bL0.dropLast ++ [pivot] := by
              have h1 := (List.dropLast_append_getLast hbL0_ne).symm
              have hgl : bL0.getLast hbL0_ne = pivot := by
                rw [List.getLast_eq_getElem, List.getElem_take]
                have hi : bL0.length - 1 = q - 1 := by omega
                simpa [hi] using hlast_eq
              rwa [hgl] at h1
            have hbL_lt : ∀ x ∈ bL, x < pivot := by
              intro x hx
              rw [hbL_eq] at hx
              rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
              have hi_lt : i < q - 1 := by rw [List.length_dropLast, hbL0_len] at hi; omega
              have hi_bL0 : i < bL0.length := by omega
              have h1 : bL0.dropLast[i]'hi = bL0[i]'hi_bL0 := List.getElem_dropLast hi
              have h2 : bL0[i]'hi_bL0 = bs[i]'(by omega) := List.getElem_take
              rw [h1, h2, ← hlast_eq]
              exact getElem_lt_getElem_of_pairwise_lt hb (by omega) (by omega) hi_lt
            have hpivot_rank : elemRank as pivot = mid + 1 := by
              rw [helem_ge pivot le_rfl, elemRank_eq_zero_of_forall_gt haR_gt, add_zero]
            simp only [hEq, ↓reduceIte]
            conv_rhs => rw [hbs_split, hbL0_split, List.append_assoc, List.map_append]
            rw [← hbL_eq]
            congr 1
            · refine List.map_congr_left fun x hx ↦ ?_
              rw [helem_lt x (hbL_lt x hx)]
            · simp only [List.singleton_append, List.map_cons, hpivot_rank]
              refine congrArg₂ List.cons (by omega) ?_
              refine List.map_congr_left fun x hx ↦ ?_
              rw [helem_ge x (le_of_lt (hbR_gt x hx))]
              omega
          · have hEqF : tp.2 = false := Bool.eq_false_iff.mpr hEq
            have hbL_eq : bL = bL0 := by
              by_cases hqcond : 0 < q ∧ q ≤ bs.length
              · by_cases heq : bs[q - 1]'(by omega) = pivot
                · exfalso
                  have htp : tp = (bL0.dropLast, true) := trimPivot_eq_dropLast hqcond heq
                  rw [htp] at hEqF; cases hEqF
                · have htp : tp = (bL0, false) := trimPivot_eq_take_of_ne hqcond heq
                  rw [show bL = tp.1 from rfl, htp]
              · have htp : tp = (bL0, false) := trimPivot_eq_take_of_not hqcond
                rw [show bL = tp.1 from rfl, htp]
            have hbL0_lt : ∀ x ∈ bL0, x < pivot := by
              intro x hx
              refine lt_of_le_of_ne (hbL0_le x hx) ?_
              intro hxp; subst hxp
              rcases (mem_iff_elemRank hb pivot).mp (List.mem_of_mem_take hx) with ⟨hpos, hlast⟩
              have hq_pos : 0 < q := by omega
              have hlast' : bs[q - 1]'(by omega) = pivot := by simpa [hq_eq] using hlast
              have hqcond : 0 < q ∧ q ≤ bs.length := ⟨hq_pos, hq_le⟩
              have htp : tp = (bL0.dropLast, true) := trimPivot_eq_dropLast hqcond hlast'
              rw [htp] at hEqF; cases hEqF
            simp only [hEqF, Bool.false_eq_true, ↓reduceIte, hbL_eq]
            conv_rhs => rw [hbs_split, List.map_append]
            congr 1
            · refine List.map_congr_left fun x hx ↦ ?_
              rw [helem_lt x (hbL0_lt x hx)]
            · refine List.map_congr_left fun x hx ↦ ?_
              rw [helem_ge x (le_of_lt (hbR_gt x hx))]
              omega
        · set mid := bs.length / 2
          have hmid : mid < bs.length := by omega
          set pivot := bs[mid]
          set q := (binarySearchTimed as pivot).val
          have hq_eq : q = elemRank as pivot := binarySearchTimed_val ha pivot
          set aL := as.take q
          set aR := as.drop q
          set bL := bs.take mid
          set bR := bs.drop (mid + 1)
          have haL_len : aL.length = min q as.length := List.length_take
          have haR_len : aR.length = as.length - q := List.length_drop
          have hbL_len : bL.length = mid := by rw [List.length_take]; omega
          have hbR_len : bR.length = bs.length - mid - 1 := by rw [List.length_drop]; omega
          have hL_lt : aL.length + bL.length < N := by omega
          have hR_lt : aR.length + bR.length < N := by omega
          have ihL := ih _ hL_lt offset (pairwise_lt_take ha q) (pairwise_lt_take hb mid) rfl
          have ihR := ih _ hR_lt (offset + q) (pairwise_lt_drop ha q)
            (pairwise_lt_drop hb (mid + 1)) rfl
          rw [prankAux_cons_gt offset ahd atl bhd btl hle]
          dsimp only
          change (prankAux offset aL bL).val ++ (offset + q) ::
              (prankAux (offset + q) aR bR).val =
            bs.map (fun x ↦ offset + elemRank as x)
          rw [ihL, ihR]
          have hbs_split : bs = bL ++ pivot :: bR := by
            have h1 : bs.drop mid = pivot :: bR := List.drop_eq_getElem_cons hmid
            calc bs = bL ++ bs.drop mid := (List.take_append_drop mid bs).symm
              _ = bL ++ pivot :: bR := by rw [h1]
          have has_split : as = aL ++ aR := (List.take_append_drop q as).symm
          rcases elemRank_partition ha pivot with ⟨haL_le, haR_gt⟩
          rw [← hq_eq] at haL_le haR_gt
          have hbL_lt : ∀ x ∈ bL, x < pivot := by
            intro x hx
            rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
            have hi' : i < mid := by omega
            have hget : bL[i]'hi = bs[i]'(by omega) := List.getElem_take
            rw [hget]
            exact getElem_lt_getElem_of_pairwise_lt hb (by omega) hmid hi'
          have hbR_gt : ∀ x ∈ bR, pivot < x := by
            intro x hx
            rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
            have hi' : mid + 1 + i < bs.length := by omega
            have hget : bR[i]'hi = bs[mid + 1 + i]'hi' := List.getElem_drop
            rw [hget]
            exact getElem_lt_getElem_of_pairwise_lt hb hmid hi' (by omega)
          conv_rhs => rw [hbs_split, List.map_append, List.map_cons]
          congr 1
          · refine List.map_congr_left fun x hx ↦ ?_
            have hxp := hbL_lt x hx
            have hsplit_er : elemRank as x = elemRank aL x + elemRank aR x := by
              conv_lhs => rw [has_split]
              exact elemRank_append aL aR x
            have hr0 : elemRank aR x = 0 :=
              elemRank_eq_zero_of_forall_gt fun y hy ↦ lt_trans hxp (haR_gt y hy)
            change offset + elemRank aL x = offset + elemRank as x
            omega
          · congr 1
            · rw [hq_eq]
            · refine List.map_congr_left fun x hx ↦ ?_
              have hpx := hbR_gt x hx
              have hsplit_er : elemRank as x = elemRank aL x + elemRank aR x := by
                conv_lhs => rw [has_split]
                exact elemRank_append aL aR x
              have h1 : elemRank aL x = q := by
                rw [elemRank_eq_length_of_forall_le fun y hy ↦
                  le_trans (haL_le y hy) (le_of_lt hpx)]
                have hq_le : q ≤ as.length := by rw [hq_eq]; exact elemRank_le_length as pivot
                rw [haL_len]
                omega
              change offset + q + elemRank aR x = offset + elemRank as x
              omega

/-- Functional correctness of `prank` (`main.tex:213-214`): returns `[ElemRank(a, b[0]), ...]`. -/
theorem prank_spec {K : Type*} [LinearOrder K] {a b : List K}
    (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·)) :
    (prank a b).val = b.map (elemRank a) := by
  unfold prank
  simpa using prankAux_val 0 ha hb

private theorem prankAux_dag_step_le {K : Type*} [LinearOrder K] (offset : ℕ)
    (ahd : K) (atl : List K) (bhd : K) (btl : List K)
    (hle : (bhd :: btl).length ≤ (ahd :: atl).length) :
    let as := ahd :: atl
    let bs := bhd :: btl
    let mid := as.length / 2
    let hmid : mid < as.length := by simp only [mid, as, List.length_cons]; omega
    let pivot := as[mid]'hmid
    let qT := binarySearchTimed bs pivot
    let aL := as.take mid
    let aR := as.drop (mid + 1)
    let bL := (trimPivot bs qT.val pivot).1
    let bR := bs.drop qT.val
    (prankAux offset as bs).dag =
      ForkJoin.seq qT.dag
        (ForkJoin.par (prankAux offset aL bL).dag (prankAux (offset + mid + 1) aR bR).dag) ∧
      aL.length = mid ∧ aR.length = as.length - mid - 1 ∧
      bL.length ≤ min qT.val bs.length ∧ bR.length = bs.length - qT.val := by
  intro as bs mid hmid pivot qT aL aR bL bR
  rcases pmerge_split_bounds (show 0 < bs.length from Nat.succ_pos _) hle qT.val pivot with
    ⟨_, _, haL, haR, hbL, hbR⟩
  exact ⟨by rw [prankAux_cons_le offset ahd atl bhd btl hle], haL, haR, hbL, hbR⟩

private theorem prankAux_dag_step_gt {K : Type*} [LinearOrder K] (offset : ℕ)
    (ahd : K) (atl : List K) (bhd : K) (btl : List K)
    (hgt : ¬ (bhd :: btl).length ≤ (ahd :: atl).length) :
    let as := ahd :: atl
    let bs := bhd :: btl
    let mid := bs.length / 2
    let hmid : mid < bs.length := by simp only [mid, bs, List.length_cons]; omega
    let pivot := bs[mid]'hmid
    let qT := binarySearchTimed as pivot
    let aL := as.take qT.val
    let aR := as.drop qT.val
    let bL := bs.take mid
    let bR := bs.drop (mid + 1)
    (prankAux offset as bs).dag =
      ForkJoin.seq qT.dag
        (ForkJoin.par (prankAux offset aL bL).dag (prankAux (offset + qT.val) aR bR).dag) ∧
      bL.length = mid ∧ bR.length = bs.length - mid - 1 ∧
      aL.length = min qT.val as.length ∧ aR.length = as.length - qT.val := by
  intro as bs mid hmid pivot qT aL aR bL bR
  refine ⟨by rw [prankAux_cons_gt offset ahd atl bhd btl hgt], ?_, ?_, List.length_take,
    List.length_drop⟩
  · rw [List.length_take]; omega
  · rw [List.length_drop]; omega

private theorem prankAux_work_aux {K : Type*} [LinearOrder K] (offset : ℕ) (a b : List K) :
    (prankAux offset a b).dag.work + 2 * Nat.log 2 (a.length + b.length + 4) + 20 ≤
      30 * (a.length + b.length + 1) := by
  induction hN : a.length + b.length using Nat.strong_induction_on generalizing a b offset with
  | ind N ih =>
    match b with
    | [] =>
      rw [prankAux_nil_right]
      have hlog := two_mul_log_add_four_le N
      simp only [Timed.pure_dag, ForkJoin.work_atomic]
      omega
    | bhd :: btl =>
      match a with
      | [] =>
        set bs := bhd :: btl
        rw [prankAux_nil_left]
        have hp := Timed.work_pforMap_le (bhd :: btl) (fun _ ↦ Timed.pure offset)
        have hsum : ((bhd :: btl).map fun _ ↦ (Timed.pure offset).dag.work).sum = bs.length := by
          simp [bs, Timed.pure_dag]
          omega
        have hlen_bs : (bhd :: btl).length = bs.length := rfl
        rw [hsum, hlen_bs] at hp
        have hlog := two_mul_log_add_four_le N
        simp only [List.length_nil, zero_add] at hN
        omega
      | ahd :: atl =>
        by_cases hle : (bhd :: btl).length ≤ (ahd :: atl).length
        · rcases prankAux_dag_step_le offset ahd atl bhd btl hle with
            ⟨hdag, haL_len, haR_len, hbL_le, hbR_len⟩
          set as := ahd :: atl
          set bs := bhd :: btl
          have has_pos : 0 < as.length := Nat.succ_pos _
          have hbs_pos : 0 < bs.length := Nat.succ_pos _
          set mid := as.length / 2
          have hmid : mid < as.length := by omega
          set pivot := as[mid]'hmid
          set qT := binarySearchTimed bs pivot
          set aL := as.take mid
          set aR := as.drop (mid + 1)
          set bL := (trimPivot bs qT.val pivot).1
          set bR := bs.drop qT.val
          change (prankAux offset as bs).dag =
            ForkJoin.seq qT.dag
              (ForkJoin.par (prankAux offset aL bL).dag
                (prankAux (offset + mid + 1) aR bR).dag) at hdag
          set NL := aL.length + bL.length
          set NR := aR.length + bR.length
          have hsum_N : NL + NR ≤ N - 1 := by omega
          have hL_lt : NL < N := by omega
          have hR_lt : NR < N := by omega
          have ihL := ih NL hL_lt offset aL bL rfl
          have ihR := ih NR hR_lt (offset + mid + 1) aR bR rfl
          have hlogL := log_four_mul_ge (x := NL) (N := N) (by omega)
          have hlogR := log_four_mul_ge (x := NR) (N := N) (by omega)
          have hbs_w : qT.dag.work ≤ Nat.log 2 bs.length + 2 :=
            (binarySearchTimed_complexity bs pivot).1
          have hbs_log : Nat.log 2 bs.length ≤ Nat.log 2 (N + 4) := Nat.log_mono_right (by omega)
          rw [hdag]
          simp only [ForkJoin.work_seq, ForkJoin.work_par]
          omega
        · rcases prankAux_dag_step_gt offset ahd atl bhd btl hle with
            ⟨hdag, hbL_len, hbR_len, haL_len, haR_len⟩
          set as := ahd :: atl
          set bs := bhd :: btl
          have has_pos : 0 < as.length := Nat.succ_pos _
          have hbs_pos : 0 < bs.length := Nat.succ_pos _
          set mid := bs.length / 2
          have hmid : mid < bs.length := by omega
          set pivot := bs[mid]'hmid
          set qT := binarySearchTimed as pivot
          set q := qT.val
          set aL := as.take q
          set aR := as.drop q
          set bL := bs.take mid
          set bR := bs.drop (mid + 1)
          set NL := aL.length + bL.length
          set NR := aR.length + bR.length
          have hsum_N : NL + NR ≤ N - 1 := by omega
          have hL_lt : NL < N := by omega
          have hR_lt : NR < N := by omega
          have ihL := ih NL hL_lt offset aL bL rfl
          have ihR := ih NR hR_lt (offset + q) aR bR rfl
          have hlogL := log_four_mul_ge (x := NL) (N := N) (by omega)
          have hlogR := log_four_mul_ge (x := NR) (N := N) (by omega)
          have hbs_w : qT.dag.work ≤ Nat.log 2 as.length + 2 :=
            (binarySearchTimed_complexity as pivot).1
          have hbs_log : Nat.log 2 as.length ≤ Nat.log 2 (N + 4) := Nat.log_mono_right (by omega)
          rw [hdag]
          simp only [ForkJoin.work_seq, ForkJoin.work_par]
          omega

/-- Work bound for `prank`: `O(|A| + |B|)` (`main.tex:214`). -/
theorem work_prank_le {K : Type*} [LinearOrder K] (a b : List K) :
    (prank a b).dag.work ≤ 30 * (a.length + b.length + 1) := by
  unfold prank
  have h := prankAux_work_aux 0 a b
  omega

private theorem prankAux_span_depth {K : Type*} [LinearOrder K] (offset : ℕ) (a b : List K) :
    ∃ d : ℕ, 4 ^ d ≤ 3 ^ d * max (a.length + b.length) 1 ∧
      (prankAux offset a b).dag.span ≤
        d * (Nat.log 2 (a.length + b.length + 1) + 4) +
          (2 * Nat.clog 2 (a.length + b.length + 1) + 1) := by
  induction hN : a.length + b.length using Nat.strong_induction_on generalizing a b offset with
  | ind N ih =>
    match b with
    | [] =>
      rw [prankAux_nil_right]
      exact ⟨0, by omega, by simp⟩
    | bhd :: btl =>
      match a with
      | [] =>
        set bs := bhd :: btl
        rw [prankAux_nil_left]
        have hs := Timed.span_pforMap_le (B := 1) le_rfl (bhd :: btl) (fun _ ↦ Timed.pure offset)
          (fun _ _ ↦ le_rfl)
        have hclog : Nat.clog 2 bs.length ≤ Nat.clog 2 (N + 1) :=
          Nat.clog_mono_right 2 (by simp at hN; omega)
        refine ⟨0, by omega, ?_⟩
        change (Timed.pforMap (bhd :: btl) (fun _ ↦ Timed.pure offset)).dag.span ≤ _
        have hlen_bs : (bhd :: btl).length = bs.length := rfl
        rw [hlen_bs] at hs
        simp only [zero_add, zero_mul]
        omega
      | ahd :: atl =>
        by_cases hle : (bhd :: btl).length ≤ (ahd :: atl).length
        · rcases prankAux_dag_step_le offset ahd atl bhd btl hle with
            ⟨hdag, haL_len, haR_len, hbL_le, hbR_len⟩
          set as := ahd :: atl
          set bs := bhd :: btl
          have has_pos : 0 < as.length := Nat.succ_pos _
          have hbs_pos : 0 < bs.length := Nat.succ_pos _
          set mid := as.length / 2
          have hmid : mid < as.length := by omega
          set pivot := as[mid]'hmid
          set qT := binarySearchTimed bs pivot
          set aL := as.take mid
          set aR := as.drop (mid + 1)
          set bL := (trimPivot bs qT.val pivot).1
          set bR := bs.drop qT.val
          change (prankAux offset as bs).dag =
            ForkJoin.seq qT.dag
              (ForkJoin.par (prankAux offset aL bL).dag
                (prankAux (offset + mid + 1) aR bR).dag) at hdag
          set NL := aL.length + bL.length
          set NR := aR.length + bR.length
          have hL_lt : NL < N := by omega
          have hR_lt : NR < N := by omega
          have h4L : 4 * max NL 1 ≤ 3 * max N 1 := by omega
          have h4R : 4 * max NR 1 ≤ 3 * max N 1 := by omega
          rcases ih NL hL_lt offset aL bL rfl with ⟨dL, hpowL, hspL⟩
          rcases ih NR hR_lt (offset + mid + 1) aR bR rfl with ⟨dR, hpowR, hspR⟩
          set d := max dL dR + 1
          have hpow : 4 ^ d ≤ 3 ^ d * max N 1 := by
            rcases le_total dL dR with hdm | hdm
            · have hd : d = dR + 1 := by simp [d, max_eq_right hdm]
              rw [hd, pow_succ, pow_succ]
              calc 4 ^ dR * 4 ≤ (3 ^ dR * max NR 1) * 4 := Nat.mul_le_mul_right 4 hpowR
                _ = 3 ^ dR * (4 * max NR 1) := by ring
                _ ≤ 3 ^ dR * (3 * max N 1) := Nat.mul_le_mul_left _ h4R
                _ = 3 ^ dR * 3 * max N 1 := by ring
            · have hd : d = dL + 1 := by simp [d, max_eq_left hdm]
              rw [hd, pow_succ, pow_succ]
              calc 4 ^ dL * 4 ≤ (3 ^ dL * max NL 1) * 4 := Nat.mul_le_mul_right 4 hpowL
                _ = 3 ^ dL * (4 * max NL 1) := by ring
                _ ≤ 3 ^ dL * (3 * max N 1) := Nat.mul_le_mul_left _ h4L
                _ = 3 ^ dL * 3 * max N 1 := by ring
          have hlogL : Nat.log 2 (NL + 1) ≤ Nat.log 2 (N + 1) := Nat.log_mono_right (by omega)
          have hlogR : Nat.log 2 (NR + 1) ≤ Nat.log 2 (N + 1) := Nat.log_mono_right (by omega)
          have hclogL : Nat.clog 2 (NL + 1) ≤ Nat.clog 2 (N + 1) := Nat.clog_mono_right 2 (by omega)
          have hclogR : Nat.clog 2 (NR + 1) ≤ Nat.clog 2 (N + 1) := Nat.clog_mono_right 2 (by omega)
          have hbs_s : qT.dag.span ≤ Nat.log 2 bs.length + 2 :=
            (binarySearchTimed_complexity bs pivot).2
          have hbs_log : Nat.log 2 bs.length ≤ Nat.log 2 (N + 1) := Nat.log_mono_right (by omega)
          refine ⟨d, hpow, ?_⟩
          rw [hdag]
          simp only [ForkJoin.span_seq, ForkJoin.span_par]
          have hL_bnd : (prankAux offset aL bL).dag.span ≤
              max dL dR * (Nat.log 2 (N + 1) + 4) + (2 * Nat.clog 2 (N + 1) + 1) := by
            have hmul := Nat.mul_le_mul (le_max_left dL dR) (Nat.add_le_add_right hlogL 4)
            omega
          have hR_bnd : (prankAux (offset + mid + 1) aR bR).dag.span ≤
              max dL dR * (Nat.log 2 (N + 1) + 4) + (2 * Nat.clog 2 (N + 1) + 1) := by
            have hmul := Nat.mul_le_mul (le_max_right dL dR) (Nat.add_le_add_right hlogR 4)
            omega
          have hmax := max_le hL_bnd hR_bnd
          have hd_mul : d * (Nat.log 2 (N + 1) + 4) =
              max dL dR * (Nat.log 2 (N + 1) + 4) + (Nat.log 2 (N + 1) + 4) := by
            simp [d, Nat.add_mul]
          omega
        · rcases prankAux_dag_step_gt offset ahd atl bhd btl hle with
            ⟨hdag, hbL_len, hbR_len, haL_len, haR_len⟩
          set as := ahd :: atl
          set bs := bhd :: btl
          have has_pos : 0 < as.length := Nat.succ_pos _
          have hbs_pos : 0 < bs.length := Nat.succ_pos _
          set mid := bs.length / 2
          have hmid : mid < bs.length := by omega
          set pivot := bs[mid]'hmid
          set qT := binarySearchTimed as pivot
          set q := qT.val
          set aL := as.take q
          set aR := as.drop q
          set bL := bs.take mid
          set bR := bs.drop (mid + 1)
          set NL := aL.length + bL.length
          set NR := aR.length + bR.length
          have hL_lt : NL < N := by omega
          have hR_lt : NR < N := by omega
          have h4L : 4 * max NL 1 ≤ 3 * max N 1 := by omega
          have h4R : 4 * max NR 1 ≤ 3 * max N 1 := by omega
          rcases ih NL hL_lt offset aL bL rfl with ⟨dL, hpowL, hspL⟩
          rcases ih NR hR_lt (offset + q) aR bR rfl with ⟨dR, hpowR, hspR⟩
          set d := max dL dR + 1
          have hpow : 4 ^ d ≤ 3 ^ d * max N 1 := by
            rcases le_total dL dR with hdm | hdm
            · have hd : d = dR + 1 := by simp [d, max_eq_right hdm]
              rw [hd, pow_succ, pow_succ]
              calc 4 ^ dR * 4 ≤ (3 ^ dR * max NR 1) * 4 := Nat.mul_le_mul_right 4 hpowR
                _ = 3 ^ dR * (4 * max NR 1) := by ring
                _ ≤ 3 ^ dR * (3 * max N 1) := Nat.mul_le_mul_left _ h4R
                _ = 3 ^ dR * 3 * max N 1 := by ring
            · have hd : d = dL + 1 := by simp [d, max_eq_left hdm]
              rw [hd, pow_succ, pow_succ]
              calc 4 ^ dL * 4 ≤ (3 ^ dL * max NL 1) * 4 := Nat.mul_le_mul_right 4 hpowL
                _ = 3 ^ dL * (4 * max NL 1) := by ring
                _ ≤ 3 ^ dL * (3 * max N 1) := Nat.mul_le_mul_left _ h4L
                _ = 3 ^ dL * 3 * max N 1 := by ring
          have hlogL : Nat.log 2 (NL + 1) ≤ Nat.log 2 (N + 1) := Nat.log_mono_right (by omega)
          have hlogR : Nat.log 2 (NR + 1) ≤ Nat.log 2 (N + 1) := Nat.log_mono_right (by omega)
          have hclogL : Nat.clog 2 (NL + 1) ≤ Nat.clog 2 (N + 1) := Nat.clog_mono_right 2 (by omega)
          have hclogR : Nat.clog 2 (NR + 1) ≤ Nat.clog 2 (N + 1) := Nat.clog_mono_right 2 (by omega)
          have hbs_s : qT.dag.span ≤ Nat.log 2 as.length + 2 :=
            (binarySearchTimed_complexity as pivot).2
          have hbs_log : Nat.log 2 as.length ≤ Nat.log 2 (N + 1) := Nat.log_mono_right (by omega)
          refine ⟨d, hpow, ?_⟩
          rw [hdag]
          simp only [ForkJoin.span_seq, ForkJoin.span_par]
          have hL_bnd : (prankAux offset aL bL).dag.span ≤
              max dL dR * (Nat.log 2 (N + 1) + 4) + (2 * Nat.clog 2 (N + 1) + 1) := by
            have hmul := Nat.mul_le_mul (le_max_left dL dR) (Nat.add_le_add_right hlogL 4)
            omega
          have hR_bnd : (prankAux (offset + q) aR bR).dag.span ≤
              max dL dR * (Nat.log 2 (N + 1) + 4) + (2 * Nat.clog 2 (N + 1) + 1) := by
            have hmul := Nat.mul_le_mul (le_max_right dL dR) (Nat.add_le_add_right hlogR 4)
            omega
          have hmax := max_le hL_bnd hR_bnd
          have hd_mul : d * (Nat.log 2 (N + 1) + 4) =
              max dL dR * (Nat.log 2 (N + 1) + 4) + (Nat.log 2 (N + 1) + 4) := by
            simp [d, Nat.add_mul]
          omega

/-- Span bound for `prank`: `O(log^2(|A| + |B|))` (`main.tex:214`). -/
theorem span_prank_le {K : Type*} [LinearOrder K] (a b : List K) :
    (prank a b).dag.span ≤ 18 * (Nat.clog 2 (a.length + b.length + 2) + 1) ^ 2 := by
  unfold prank
  rcases prankAux_span_depth 0 a b with ⟨d, hpow, hsp⟩
  have hd : d ≤ 3 * Nat.log 2 (max (a.length + b.length) 1) + 2 :=
    depth_le_of_four_pow (by omega) hpow
  have hlog0 : Nat.log 2 (max (a.length + b.length) 1) ≤ Nat.clog 2 (a.length + b.length + 2) :=
    le_trans (Nat.log_mono_right (by omega)) (Nat.log_le_clog 2 _)
  have hlog : Nat.log 2 (a.length + b.length + 1) ≤ Nat.clog 2 (a.length + b.length + 2) :=
    le_trans (Nat.log_mono_right (by omega)) (Nat.log_le_clog 2 _)
  have hclog : Nat.clog 2 (a.length + b.length + 1) ≤ Nat.clog 2 (a.length + b.length + 2) :=
    Nat.clog_mono_right 2 (by omega)
  set L := Nat.clog 2 (a.length + b.length + 2)
  have hmul := Nat.mul_le_mul (show d ≤ 3 * L + 2 by omega)
    (show Nat.log 2 (a.length + b.length + 1) + 4 ≤ L + 4 by omega)
  nlinarith

/-- Parallel `Difference(A, B)` (`main.tex:211`): keeps all elements of sorted `A` not in sorted
`B`, computed via `Rank(B, A)` followed by `Filter`. -/
def pdiff {K : Type*} [LinearOrder K] (a b : List K) : Timed (List K) :=
  (prank b a).bind fun ranks ↦
    let keep := filterTimed (a.zip ranks) fun xr ↦
      if hr : 0 < xr.2 ∧ xr.2 ≤ b.length then
        decide (b[xr.2 - 1]'(by omega) ≠ xr.1)
      else true
    keep.mapSteps (fun l ↦ l.map Prod.fst) 1

private theorem pdiff_zip_filter {K : Type*} [LinearOrder K] {b : List K}
    (hb : b.Pairwise (· < ·)) (l : List K) :
    ((l.zip (l.map (elemRank b))).filter
      (fun xr ↦ if hr : 0 < xr.2 ∧ xr.2 ≤ b.length then
        decide (b[xr.2 - 1]'(by omega) ≠ xr.1) else true)).map Prod.fst =
      l.filter (fun x ↦ decide (x ∉ b)) := by
  have hpred : ∀ x : K,
      (if hr : 0 < elemRank b x ∧ elemRank b x ≤ b.length then
        decide (b[elemRank b x - 1]'(by omega) ≠ x) else true) = decide (x ∉ b) := by
    intro x
    have hle := elemRank_le_length b x
    by_cases hpos : 0 < elemRank b x
    · have hcond : 0 < elemRank b x ∧ elemRank b x ≤ b.length := ⟨hpos, hle⟩
      simp only [hcond, and_self, ↓reduceDIte]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, mem_iff_elemRank hb x]
      constructor
      · intro hne ⟨_, heq⟩; exact hne heq
      · intro hnot heq; exact hnot ⟨hpos, heq⟩
    · have hcond : ¬ (0 < elemRank b x ∧ elemRank b x ≤ b.length) := fun h ↦ hpos h.1
      simp only [hcond, ↓reduceDIte]
      symm
      apply decide_eq_true
      intro hmem
      rcases (mem_iff_elemRank hb x).mp hmem with ⟨hp, _⟩
      exact hpos hp
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.filter_cons, hpred hd]
    cases h : decide (hd ∉ b) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]

/-- Functional correctness of `pdiff`: strictly sorted list of elements of `a` not in `b`. -/
theorem pdiff_spec {K : Type*} [LinearOrder K] {a b : List K}
    (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·)) :
    (pdiff a b).val = a.filter (fun x ↦ decide (x ∉ b)) ∧
    (pdiff a b).val.Pairwise (· < ·) := by
  have hval : (pdiff a b).val = a.filter (fun x ↦ decide (x ∉ b)) := by
    unfold pdiff
    simp only [Timed.bind_val, Timed.mapSteps_val, filterTimed_val, prank_spec hb ha]
    exact pdiff_zip_filter hb a
  exact ⟨hval, hval ▸ ha.sublist List.filter_sublist⟩

/-- Work bound for `pdiff`: `O(|A| + |B|)` (`main.tex:211`). -/
theorem work_pdiff_le {K : Type*} [LinearOrder K] (a b : List K) :
    (pdiff a b).dag.work ≤ 42 * (a.length + b.length + 1) + 5 := by
  unfold pdiff
  have h1 := work_prank_le b a
  have h2 := work_filterTimed_le (a.zip (prank b a).val)
    (fun xr ↦ if hr : 0 < xr.2 ∧ xr.2 ≤ b.length then
      decide (b[xr.2 - 1]'(by omega) ≠ xr.1) else true)
  have hzip_le : (a.zip (prank b a).val).length ≤ a.length := by
    simp [List.length_zip]
  simp only [Timed.bind_dag, Timed.mapSteps_dag, ForkJoin.work_seq,
    ForkJoin.work_steps]
  omega

/-- Span bound for `pdiff`: `O(log^2(|A| + |B|))` (`main.tex:211`). -/
theorem span_pdiff_le {K : Type*} [LinearOrder K] (a b : List K) :
    (pdiff a b).dag.span ≤ 26 * (Nat.clog 2 (a.length + b.length + 2) + 1) ^ 2 + 5 := by
  unfold pdiff
  have h1 := span_prank_le b a
  have h2 := span_filterTimed_le (a.zip (prank b a).val)
    (fun xr ↦ if hr : 0 < xr.2 ∧ xr.2 ≤ b.length then
      decide (b[xr.2 - 1]'(by omega) ≠ xr.1) else true)
  have hzip_le : (a.zip (prank b a).val).length ≤ a.length + b.length + 2 := by
    simp [List.length_zip]; omega
  have hclog : Nat.clog 2 (a.zip (prank b a).val).length ≤
      Nat.clog 2 (a.length + b.length + 2) := Nat.clog_mono_right 2 hzip_le
  have hcomm : b.length + a.length + 2 = a.length + b.length + 2 := by omega
  rw [hcomm] at h1
  set L := Nat.clog 2 (a.length + b.length + 2)
  have hsq : L ≤ (L + 1) ^ 2 := by nlinarith
  simp only [Timed.bind_dag, Timed.mapSteps_dag, ForkJoin.span_seq,
    ForkJoin.span_steps]
  omega

end Papers.arxiv_2306_13785
