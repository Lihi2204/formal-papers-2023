module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, Maria Kosche, Tore Koß,
   Florin Manea, Stefan Siemer, "Longest Common Subsequence with Gap Constraints",
   arXiv:2304.05270, https://arxiv.org/abs/2304.05270. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2304_05270.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tiskin Seaweed Combing, Monge Quadrangle Inequality, and Bounded-Range Block Geometry

Pure mathematical engine for Section 4 (`sec:bwin`, `main.tex:499-533`) of Adamson, Kosche, Koß,
Manea, and Siemer (`arXiv:2304.05270`). Proves Tiskin's seaweed combing identity, the Hirschberg
substring-LCS split, the exact Monge quadrangle inequality for fixed-width block queries,
monotonicity and doubling-stride level-order monotone minima (`O(B log B)` per row), the
overlapping `2B`-block covering lemma (`main.tex:516-518`), and both `1/3`-approximation
inequalities (`main.tex:531-533`).

## Main definitions

* `seaweedCell`, `seaweedRow`, `seaweedTop`, `seaweedDeficit`, `invPosOf`: Tiskin seaweed combing
  and its inverse position map.
* `blockF`: fixed-width `B`-factor LCS deficit sum via the Hirschberg split at the block midline.
* `leftmostMin`: leftmost minimizer on a closed interval `[lo, hi]`.
* `brOverlapBlock`, `brDisjointBlock`: overlapping `2B`-blocks and disjoint `B`-blocks.

## Main results

* `lcsLength_add_seaweedDeficit`: exact Tiskin seaweed identity for every prefix and factor.
* `lcsLength_block_eq_sub_min`, `blockF_step_k`, `blockF_monge`: Hirschberg + Monge structure.
* `leftmostMin_blockF_mono`, `doubling_level_telescope`: exact `O(B log B)` monotone-minima
  bounds.
* `lcsBRLength_eq_sup_overlapBlocks`: block-covering reduction (`main.tex:516-518`).
* `lcsBRLength_overlap_approx_three`, `lcsBRLength_disjoint_approx_three`: exact
  `1/3`-approximation sandwiches (`main.tex:531-533`).
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.Algorithms.Lean.EditDistance

/-! ## Elementary LCS Split and Reversal Lemmas -/

/-- Helper: `l.take (i + 1) = l.take i ++ [l[i]]` when `i < l.length`. -/
private theorem take_succ_eq_append {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]'hi] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]

/-- Reversing both strings preserves `lcsLength`. -/
public theorem lcsLength_reverse {α : Type*} [DecidableEq α] (a b : List α) :
    lcsLength a.reverse b.reverse = lcsLength a b := by
  apply (isGreatest_lcsLength a.reverse b.reverse).unique
  obtain ⟨hmem, hmax⟩ := isGreatest_lcsLength a b
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs1, hs2, hslen⟩ := hmem
    exact ⟨s.reverse, List.reverse_sublist.mpr hs1, List.reverse_sublist.mpr hs2, by simpa⟩
  · rintro k ⟨s, hs1, hs2, rfl⟩
    have h1 : List.Sublist s.reverse a := by simpa using List.reverse_sublist.mpr hs1
    have h2 : List.Sublist s.reverse b := by simpa using List.reverse_sublist.mpr hs2
    exact hmax ⟨s.reverse, h1, h2, List.length_reverse⟩

/-- If `List.Sublist (s₁ ++ s₂) w`, then `w` splits at some `k ≤ w.length` with
`List.Sublist s₁ (w.take k)` and `List.Sublist s₂ (w.drop k)`. -/
private theorem exists_split_of_append_sublist {α : Type*} {s₁ s₂ w : List α}
    (h : List.Sublist (s₁ ++ s₂) w) :
    ∃ k ≤ w.length, List.Sublist s₁ (w.take k) ∧ List.Sublist s₂ (w.drop k) := by
  induction w generalizing s₁ s₂ with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp (List.eq_nil_of_sublist_nil h)
    exact ⟨0, le_rfl, List.Sublist.slnil, List.Sublist.slnil⟩
  | cons c cs ih =>
    cases s₁ with
    | nil => exact ⟨0, Nat.zero_le _, List.nil_sublist _, by simpa using h⟩
    | cons a as =>
      rw [List.cons_append] at h
      cases h with
      | cons _ hrest =>
        obtain ⟨k, hk, h1, h2⟩ := ih (s₁ := a :: as) hrest
        exact ⟨k + 1, Nat.succ_le_succ hk, List.Sublist.cons c h1, by simpa using h2⟩
      | cons_cons _ hrest =>
        obtain ⟨k, hk, h1, h2⟩ := ih hrest
        exact ⟨k + 1, Nat.succ_le_succ hk, List.Sublist.cons_cons c h1, by simpa using h2⟩

/-- Hirschberg midpoint split for `lcsLength (u₁ ++ u₂) w`. -/
public theorem lcsLength_append_left {α : Type*} [DecidableEq α] (u₁ u₂ w : List α) :
    lcsLength (u₁ ++ u₂) w =
      (Finset.range (w.length + 1)).sup fun k ↦
        lcsLength u₁ (w.take k) + lcsLength u₂ (w.drop k) := by
  apply le_antisymm
  · obtain ⟨s, hs1, hs2, hslen⟩ := (isGreatest_lcsLength (u₁ ++ u₂) w).1
    obtain ⟨s₁, s₂, rfl, h1, h2⟩ := List.sublist_append_iff.mp hs1
    obtain ⟨k, hk, hw1, hw2⟩ := exists_split_of_append_sublist hs2
    have hle1 : s₁.length ≤ lcsLength u₁ (w.take k) := length_le_lcsLength h1 hw1
    have hle2 : s₂.length ≤ lcsLength u₂ (w.drop k) := length_le_lcsLength h2 hw2
    have hsup := Finset.le_sup (f := fun k ↦ lcsLength u₁ (w.take k) + lcsLength u₂ (w.drop k))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    rw [← hslen, List.length_append]
    exact (Nat.add_le_add hle1 hle2).trans hsup
  · refine Finset.sup_le fun k _ ↦ ?_
    obtain ⟨s₁, hs1u, hs1w, hl1⟩ := (isGreatest_lcsLength u₁ (w.take k)).1
    obtain ⟨s₂, hs2u, hs2w, hl2⟩ := (isGreatest_lcsLength u₂ (w.drop k)).1
    have hsub1 : List.Sublist (s₁ ++ s₂) (u₁ ++ u₂) := hs1u.append hs2u
    have hsub2 : List.Sublist (s₁ ++ s₂) w := by
      have := hs1w.append hs2w
      rwa [List.take_append_drop] at this
    rw [← hl1, ← hl2, ← List.length_append]
    exact length_le_lcsLength hsub1 hsub2

/-- Standard last-element DP recurrence for `lcsLength (a ++ [x]) (b ++ [y])`. -/
public theorem lcsLength_concat_concat {α : Type*} [DecidableEq α] (a b : List α) (x y : α) :
    lcsLength (a ++ [x]) (b ++ [y]) =
      if x = y then lcsLength a b + 1
      else max (lcsLength (a ++ [x]) b) (lcsLength a (b ++ [y])) := by
  have hrev := lcsLength_reverse (a ++ [x]) (b ++ [y])
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hrev
  rw [← hrev, lcsLength_cons_cons]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, ite_eq_left rfl, lcsLength_reverse]
  · rw [ite_eq_right hxy, ite_eq_right hxy, max_comm]
    congr 1
    · rw [← lcsLength_reverse (a ++ [x]) b]
      simp [List.reverse_append]
    · rw [← lcsLength_reverse a (b ++ [y])]
      simp [List.reverse_append]

/-! ## Tiskin Seaweed Combing -/

/-- Single seaweed combing cell: left wire `u` and top wire `v` cross on a match `x = y` or when
`v < u`; otherwise they remain uncrossed (`(min u v, max u v)` on mismatch). -/
@[expose] public def seaweedCell (x y u v : ℕ) : ℕ × ℕ :=
  if x = y ∨ v < u then (v, u) else (u, v)

/-- Formula for `seaweedCell`. -/
public theorem seaweedCell_eq (x y u v : ℕ) :
    seaweedCell x y u v = if x = y ∨ v < u then (v, u) else (u, v) := rfl

/-- Output wires of `seaweedCell` conserve the count of wires `≥ T`. -/
private theorem seaweedCell_count (x y u v T : ℕ) :
    (if T ≤ (seaweedCell x y u v).1 then 1 else 0) +
      (if T ≤ (seaweedCell x y u v).2 then 1 else 0) =
    (if T ≤ u then 1 else 0) + (if T ≤ v then 1 else 0) := by
  unfold seaweedCell; split_ifs <;> omega

/-- Each output wire of `seaweedCell` equals one of the two inputs. -/
private theorem seaweedCell_mem (x y u v : ℕ) :
    ((seaweedCell x y u v).1 = u ∧ (seaweedCell x y u v).2 = v) ∨
      ((seaweedCell x y u v).1 = v ∧ (seaweedCell x y u v).2 = u) := by
  unfold seaweedCell; split_ifs
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

/-- On a match `x = y`, `seaweedCell` swaps `(u, v) ↦ (v, u)`. -/
private theorem seaweedCell_match (x u v : ℕ) : seaweedCell x x u v = (v, u) := by
  simp [seaweedCell]

/-- On a mismatch `x ≠ y`, `seaweedCell` returns `(min u v, max u v)`. -/
private theorem seaweedCell_mismatch {x y : ℕ} (h : x ≠ y) (u v : ℕ) :
    seaweedCell x y u v = (min u v, max u v) := by
  unfold seaweedCell
  by_cases hvu : v < u
  · simp [h, hvu, min_eq_right (Nat.le_of_lt hvu), max_eq_left (Nat.le_of_lt hvu)]
  · simp [h, hvu, min_eq_left (Nat.le_of_not_lt hvu), max_eq_right (Nat.le_of_not_lt hvu)]

/-- Combing one row of symbol `x` against columns `0 .. j - 1` of `b`, updating top-wire array
`top` into `(top', u_out)`. -/
@[expose] public def seaweedRow (x : ℕ) (b : List ℕ) (top : ℕ → ℕ) (u₀ : ℕ) :
    ℕ → (ℕ → ℕ) × ℕ
  | 0 => (top, u₀)
  | j + 1 =>
    let prev := seaweedRow x b top u₀ j
    let res := seaweedCell x (b.getD j 0) prev.2 (top j)
    (Function.update prev.1 j res.2, res.1)

/-- Base case of `seaweedRow` at `j = 0`. -/
public theorem seaweedRow_zero (x : ℕ) (b : List ℕ) (top : ℕ → ℕ) (u₀ : ℕ) :
    seaweedRow x b top u₀ 0 = (top, u₀) := rfl

/-- Step equation of `seaweedRow` at `j + 1`. -/
public theorem seaweedRow_succ (x : ℕ) (b : List ℕ) (top : ℕ → ℕ) (u₀ j : ℕ) :
    seaweedRow x b top u₀ (j + 1) =
      let prev := seaweedRow x b top u₀ j
      let res := seaweedCell x (b.getD j 0) prev.2 (top j)
      (Function.update prev.1 j res.2, res.1) := rfl

/-- Columns `c < j` stabilize after step `c + 1` of `seaweedRow`. -/
private theorem seaweedRow_top_lt (x : ℕ) (b : List ℕ) (top : ℕ → ℕ) (u₀ j c : ℕ)
    (h : c < j) :
    (seaweedRow x b top u₀ j).1 c =
      (seaweedCell x (b.getD c 0) (seaweedRow x b top u₀ c).2 (top c)).2 := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hcj : c = j
    · subst hcj; simp [seaweedRow]
    · simp only [seaweedRow, Function.update_of_ne hcj]
      exact ih (by omega)

/-- Wire array exiting the bottom of row `r` when combing `a` against `b`. -/
@[expose] public def seaweedTop (a b : List ℕ) : ℕ → ℕ → ℕ
  | 0 => fun j ↦ a.length + j
  | r + 1 =>
    (seaweedRow (a.getD r 0) b (seaweedTop a b r) (a.length - 1 - r) b.length).1

/-- Base case of `seaweedTop` at row `0`. -/
public theorem seaweedTop_zero (a b : List ℕ) (j : ℕ) : seaweedTop a b 0 j = a.length + j := rfl

/-- Step equation of `seaweedTop` at row `r + 1`. -/
public theorem seaweedTop_succ (a b : List ℕ) (r : ℕ) :
    seaweedTop a b (r + 1) =
      (seaweedRow (a.getD r 0) b (seaweedTop a b r) (a.length - 1 - r) b.length).1 := rfl

/-- Value bounds and pairwise distinctness of `seaweedRow` over a single row. -/
private theorem seaweedRow_invariants {L K r : ℕ} {x : ℕ} {b : List ℕ} {top : ℕ → ℕ}
    (hr : r < L)
    (hbnd : ∀ j < K, L - r ≤ top j ∧ top j ≤ L + j)
    (hinj : ∀ c₁ < K, ∀ c₂ < K, c₁ ≠ c₂ → top c₁ ≠ top c₂) :
    ∀ j ≤ K,
      let st := seaweedRow x b top (L - 1 - r) j
      (L - (r + 1) ≤ st.2 ∧ st.2 < L + j) ∧
      (∀ c < j, L - (r + 1) ≤ st.1 c ∧ st.1 c ≤ L + c) ∧
      (∀ c < j, st.1 c ≠ st.2) ∧
      (∀ c, j ≤ c → c < K → top c ≠ st.2) ∧
      (∀ c₁ < j, ∀ c₂, j ≤ c₂ → c₂ < K → st.1 c₁ ≠ top c₂) ∧
      (∀ c₁ < j, ∀ c₂ < j, c₁ ≠ c₂ → st.1 c₁ ≠ st.1 c₂) := by
  intro j
  induction j with
  | zero =>
    intro _
    dsimp only [seaweedRow]
    refine ⟨⟨by omega, by omega⟩, fun _ hc ↦ by omega, fun _ hc ↦ by omega,
      fun c _ hcK ↦ by have := (hbnd c hcK).1; omega,
      fun _ hc ↦ by omega, fun _ hc ↦ by omega⟩
  | succ j ih =>
    intro hjK
    obtain ⟨⟨hu_lo, hu_hi⟩, htop_bnd, hne_u, htop_ne_u, hcross, hinj_p⟩ := ih (by omega)
    set st := seaweedRow x b top (L - 1 - r) j
    set res := seaweedCell x (b.getD j 0) st.2 (top j)
    have ht_bnd := hbnd j (by omega)
    have hmem := seaweedCell_mem x (b.getD j 0) st.2 (top j)
    have hdisj : st.2 ≠ top j := (htop_ne_u j le_rfl (by omega)).symm
    have hres_ne : res.2 ≠ res.1 := by
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact hdisj.symm
      · exact hdisj
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change L - (r + 1) ≤ res.1 ∧ res.1 < L + (j + 1)
      rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega
    · intro c hc
      change L - (r + 1) ≤ Function.update st.1 j res.2 c ∧
        Function.update st.1 j res.2 c ≤ L + c
      by_cases hcj : c = j
      · subst hcj; rw [Function.update_self]
        rcases hmem with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> omega
      · rw [Function.update_of_ne hcj]; exact htop_bnd c (by omega)
    · intro c hc
      change Function.update st.1 j res.2 c ≠ res.1
      by_cases hcj : c = j
      · subst hcj; rw [Function.update_self]; exact hres_ne
      · rw [Function.update_of_ne hcj]
        rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
        · exact hne_u c (by omega)
        · exact hcross c (by omega) j le_rfl (by omega)
    · intro c hc1 hc2
      change top c ≠ res.1
      rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
      · exact htop_ne_u c (by omega) hc2
      · exact hinj c hc2 j (by omega) (by omega)
    · intro c₁ hc₁ c₂ hc₂ hc₂K
      change Function.update st.1 j res.2 c₁ ≠ top c₂
      by_cases hcj : c₁ = j
      · subst hcj; rw [Function.update_self]
        rcases hmem with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
        · exact hinj c₁ (by omega) c₂ hc₂K (by omega)
        · exact (htop_ne_u c₂ (by omega) hc₂K).symm
      · rw [Function.update_of_ne hcj]; exact hcross c₁ (by omega) c₂ (by omega) hc₂K
    · intro c₁ hc₁ c₂ hc₂ hne
      change Function.update st.1 j res.2 c₁ ≠ Function.update st.1 j res.2 c₂
      by_cases h1 : c₁ = j
      · subst h1; have h2 : c₂ ≠ c₁ := hne.symm
        rw [Function.update_self, Function.update_of_ne h2]
        rcases hmem with ⟨_, hb⟩ | ⟨_, hb⟩ <;> rw [hb]
        · exact (hcross c₂ (by omega) c₁ le_rfl (by omega)).symm
        · exact (hne_u c₂ (by omega)).symm
      · by_cases h2 : c₂ = j
        · subst h2; rw [Function.update_of_ne h1, Function.update_self]
          rcases hmem with ⟨_, hb⟩ | ⟨_, hb⟩ <;> rw [hb]
          · exact hcross c₁ (by omega) c₂ le_rfl (by omega)
          · exact hne_u c₁ (by omega)
        · rw [Function.update_of_ne h1, Function.update_of_ne h2]
          exact hinj_p c₁ (by omega) c₂ (by omega) hne

/-- Global bounds and injectivity of `seaweedTop a b r` for every row `r ≤ a.length`. -/
public theorem seaweedTop_props (a b : List ℕ) :
    ∀ r ≤ a.length,
      (∀ j < b.length, a.length - r ≤ seaweedTop a b r j ∧ seaweedTop a b r j ≤ a.length + j) ∧
      (∀ c₁ < b.length, ∀ c₂ < b.length, c₁ ≠ c₂ → seaweedTop a b r c₁ ≠ seaweedTop a b r c₂) := by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨fun j _ ↦ ⟨by simp [seaweedTop], by simp [seaweedTop]⟩,
      fun c₁ _ c₂ _ hne ↦ by simp [seaweedTop]; omega⟩
  | succ r ih =>
    intro hr
    obtain ⟨hbnd, hinj⟩ := ih (by omega)
    have hrow := seaweedRow_invariants (x := a.getD r 0) (b := b) (by omega : r < a.length)
      hbnd hinj b.length le_rfl
    exact ⟨hrow.2.1, hrow.2.2.2.2.2⟩

/-- Seaweed deficit count for rows `0..r-1` and factor `b[j₁..j₂)`: number of columns `j < j₂`
whose exiting bottom wire is `≥ a.length + j₁`. -/
@[expose] public def seaweedDeficit (a b : List ℕ) (r j₁ j₂ : ℕ) : ℕ :=
  ((Finset.range j₂).filter fun j ↦ a.length + j₁ ≤ seaweedTop a b r j).card

/-- Formula for `seaweedDeficit`. -/
public theorem seaweedDeficit_eq (a b : List ℕ) (r j₁ j₂ : ℕ) :
    seaweedDeficit a b r j₁ j₂ =
      ((Finset.range j₂).filter fun j ↦ a.length + j₁ ≤ seaweedTop a b r j).card := rfl

/-- Wire conservation across row `r → r + 1` at threshold `T = a.length + j₁`. -/
private theorem seaweedRow_conservation {a b : List ℕ} {r j₁ : ℕ} (hr : r < a.length) :
    ∀ j ≤ b.length,
      ((Finset.range j).filter fun c ↦
        a.length + j₁ ≤
          (seaweedRow (a.getD r 0) b (seaweedTop a b r) (a.length - 1 - r) j).1 c).card +
      (if a.length + j₁ ≤ (seaweedRow (a.getD r 0) b (seaweedTop a b r) (a.length - 1 - r) j).2
        then 1 else 0) =
      seaweedDeficit a b r j₁ j := by
  intro j
  induction j with
  | zero =>
    intro _
    unfold seaweedDeficit
    rw [Finset.range_zero, Finset.filter_empty, Finset.filter_empty, Finset.card_empty, zero_add]
    change (if a.length + j₁ ≤ a.length - 1 - r then 1 else 0) = 0
    rw [ite_eq_right (by omega)]
  | succ j ih =>
    intro hj
    set st := seaweedRow (a.getD r 0) b (seaweedTop a b r) (a.length - 1 - r) j
    set res := seaweedCell (a.getD r 0) (b.getD j 0) st.2 (seaweedTop a b r j)
    have hsplit : ((Finset.range (j + 1)).filter fun c ↦
        a.length + j₁ ≤ Function.update st.1 j res.2 c).card =
      ((Finset.range j).filter fun c ↦ a.length + j₁ ≤ st.1 c).card +
      (if a.length + j₁ ≤ res.2 then 1 else 0) := by
      rw [Finset.range_add_one, Finset.filter_insert]
      have hcongr : (Finset.range j).filter (fun c ↦ a.length + j₁ ≤
        Function.update st.1 j res.2 c) =
          (Finset.range j).filter (fun c ↦ a.length + j₁ ≤ st.1 c) :=
        Finset.filter_congr fun c hc ↦ by
          rw [Finset.mem_range] at hc; rw [Function.update_of_ne (by omega)]
      by_cases hcond : a.length + j₁ ≤ res.2
      · rw [ite_eq_left (by simpa using hcond), Finset.card_insert_of_notMem (by simp), hcongr,
          ite_eq_left hcond]
      · rw [ite_eq_right (by simpa using hcond), hcongr, ite_eq_right hcond, Nat.add_zero]
    have hdef_succ : seaweedDeficit a b r j₁ (j + 1) =
        seaweedDeficit a b r j₁ j + (if a.length + j₁ ≤ seaweedTop a b r j then 1 else 0) := by
      unfold seaweedDeficit
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hc : a.length + j₁ ≤ seaweedTop a b r j
      · rw [ite_eq_left hc, Finset.card_insert_of_notMem (by simp), ite_eq_left hc]
      · rw [ite_eq_right hc, ite_eq_right hc, Nat.add_zero]
    have hcc : (if a.length + j₁ ≤ res.1 then 1 else 0) +
        (if a.length + j₁ ≤ res.2 then 1 else 0) =
        (if a.length + j₁ ≤ st.2 then 1 else 0) +
        (if a.length + j₁ ≤ seaweedTop a b r j then 1 else 0) :=
      seaweedCell_count (a.getD r 0) (b.getD j 0) st.2 (seaweedTop a b r j) (a.length + j₁)
    have hih := ih (by omega)
    change ((Finset.range (j + 1)).filter fun c ↦
      a.length + j₁ ≤ Function.update st.1 j res.2 c).card +
      (if a.length + j₁ ≤ res.1 then 1 else 0) = seaweedDeficit a b r j₁ (j + 1)
    rw [hsplit, hdef_succ]
    omega

/-- Tiskin's main seaweed combing theorem: for every prefix `a.take r` (`r ≤ a.length`) and every
factor `(b.drop j₁).take (j₂ - j₁)` (`j₁ ≤ j₂ ≤ b.length`), `lcsLength + seaweedDeficit = j₂ - j₁`.
-/
public theorem lcsLength_add_seaweedDeficit {a b : List ℕ} {r j₁ j₂ : ℕ}
    (hr : r ≤ a.length) (hj₁ : j₁ ≤ j₂) (hj₂ : j₂ ≤ b.length) :
    lcsLength (a.take r) ((b.drop j₁).take (j₂ - j₁)) + seaweedDeficit a b r j₁ j₂ = j₂ - j₁ := by
  induction r generalizing j₂ with
  | zero =>
    rw [List.take_zero, lcsLength_nil_left, zero_add]
    unfold seaweedDeficit seaweedTop
    have hcard : ∀ m, j₁ ≤ m → ((Finset.range m).filter fun j ↦ a.length + j₁ ≤ a.length + j).card =
        m - j₁ := by
      intro m hm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      induction d with
      | zero =>
        rw [Nat.add_zero, Nat.sub_self]
        have hemp : (Finset.range j₁).filter (fun j ↦ a.length + j₁ ≤ a.length + j) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
            not_and]; omega
        rw [hemp, Finset.card_empty]
      | succ d ihd =>
        rw [show j₁ + (d + 1) = (j₁ + d) + 1 by omega, Finset.range_add_one, Finset.filter_insert,
          ite_eq_left (by omega), Finset.card_insert_of_notMem (by simp), ihd (by omega)]
        omega
    exact hcard j₂ hj₁
  | succ r ih =>
    have hr_lt : r < a.length := by omega
    have htake_a : a.take (r + 1) = a.take r ++ [a[r]'hr_lt] := take_succ_eq_append hr_lt
    have hget_a : a.getD r 0 = a[r]'hr_lt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt]
    have hprops := seaweedTop_props a b r (by omega)
    have hrow_inv := seaweedRow_invariants (x := a.getD r 0) (b := b) hr_lt hprops.1 hprops.2
    have hstep : ∀ j, j₁ ≤ j → j ≤ b.length →
        lcsLength (a.take (r + 1)) ((b.drop j₁).take (j - j₁)) =
          lcsLength (a.take r) ((b.drop j₁).take (j - j₁)) +
          if a.length + j₁ ≤ (seaweedRow (a.getD r 0) b (seaweedTop a b r)
              (a.length - 1 - r) j).2 then 1 else 0 := by
      intro j hj1j hjb
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj1j
      induction d with
      | zero =>
        simp only [Nat.add_zero, Nat.sub_self, List.take_zero, lcsLength_nil_right, zero_add]
        have hu_lt := (hrow_inv j₁ hjb).1.2
        rw [ite_eq_right (by omega)]
      | succ d ihd =>
        set j := j₁ + d
        have hj_lt : j < b.length := by omega
        have hih_d : lcsLength (a.take (r + 1)) ((b.drop j₁).take (j - j₁)) =
            lcsLength (a.take r) ((b.drop j₁).take (j - j₁)) +
            if a.length + j₁ ≤ (seaweedRow (a.getD r 0) b (seaweedTop a b r)
                (a.length - 1 - r) j).2 then 1 else 0 := ihd (by omega) (by omega)
        have hsub1 : j + 1 - j₁ = (j - j₁) + 1 := by omega
        have htake_b : (b.drop j₁).take (j + 1 - j₁) =
            (b.drop j₁).take (j - j₁) ++ [b[j]'hj_lt] := by
          rw [hsub1]
          have hlt_drop : j - j₁ < (b.drop j₁).length := by rw [List.length_drop]; omega
          rw [take_succ_eq_append hlt_drop, List.getElem_drop]
          simp only [show j₁ + (j - j₁) = j by omega]
        have hget_b : b.getD j 0 = b[j]'hj_lt := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
        have hdp_cur := ih (j₂ := j) (by omega) (by omega) (by omega)
        have hdp_nxt := ih (j₂ := j + 1) (by omega) (by omega) (by omega)
        have hdef_succ : seaweedDeficit a b r j₁ (j + 1) =
            seaweedDeficit a b r j₁ j + (if a.length + j₁ ≤ seaweedTop a b r j then 1 else 0) := by
          unfold seaweedDeficit
          rw [Finset.range_add_one, Finset.filter_insert]
          by_cases hc : a.length + j₁ ≤ seaweedTop a b r j
          · rw [ite_eq_left hc, Finset.card_insert_of_notMem (by simp), ite_eq_left hc]
          · rw [ite_eq_right hc, ite_eq_right hc, Nat.add_zero]
        have hf_step : lcsLength (a.take r) ((b.drop j₁).take (j + 1 - j₁)) +
            (if a.length + j₁ ≤ seaweedTop a b r j then 1 else 0) =
            lcsLength (a.take r) ((b.drop j₁).take (j - j₁)) + 1 := by omega
        change lcsLength (a.take (r + 1)) ((b.drop j₁).take (j + 1 - j₁)) =
          lcsLength (a.take r) ((b.drop j₁).take (j + 1 - j₁)) +
          if a.length + j₁ ≤ (seaweedRow (a.getD r 0) b (seaweedTop a b r)
              (a.length - 1 - r) (j + 1)).2 then 1 else 0
        rw [htake_a, htake_b, lcsLength_concat_concat, ← htake_a, ← htake_b]
        have hrow_eq : (seaweedRow (a.getD r 0) b (seaweedTop a b r) (a.length - 1 - r) (j + 1)).2 =
            (seaweedCell (a[r]'hr_lt) (b[j]'hj_lt)
              (seaweedRow (a.getD r 0) b (seaweedTop a b r) (a.length - 1 - r) j).2
              (seaweedTop a b r j)).1 := by
          conv_lhs => unfold seaweedRow
          dsimp only; rw [hget_a, hget_b]
        rw [hrow_eq]
        by_cases hxy : a[r]'hr_lt = b[j]'hj_lt
        · rw [ite_eq_left hxy, hxy, seaweedCell_match]; dsimp only; omega
        · rw [ite_eq_right hxy, seaweedCell_mismatch hxy, hih_d]
          by_cases hu : a.length + j₁ ≤ (seaweedRow (a.getD r 0) b (seaweedTop a b r)
              (a.length - 1 - r) j).2 <;>
          by_cases ht : a.length + j₁ ≤ seaweedTop a b r j <;>
          simp only [hu, ht, ite_true, ite_false, Nat.le_min, and_self, and_false, false_and]
            at hf_step ⊢ <;> omega
    have hcons := seaweedRow_conservation (j₁ := j₁) hr_lt j₂ hj₂
    have hdef_eq : seaweedDeficit a b (r + 1) j₁ j₂ =
        ((Finset.range j₂).filter fun c ↦
          a.length + j₁ ≤ (seaweedRow (a.getD r 0) b (seaweedTop a b r)
            (a.length - 1 - r) j₂).1 c).card := by
      unfold seaweedDeficit
      congr 1; apply Finset.filter_congr; intro c hc
      rw [Finset.mem_range] at hc
      change a.length + j₁ ≤
        (seaweedRow (a.getD r 0) b (seaweedTop a b r) (a.length - 1 - r) b.length).1 c ↔ _
      rw [seaweedRow_top_lt _ _ _ _ b.length c (by omega),
        seaweedRow_top_lt _ _ _ _ j₂ c hc]
    have hih_r := ih (by omega) hj₁ hj₂
    have hst_j₂ := hstep j₂ hj₁ hj₂
    omega

/-! ## Inverse Position Map and Unit Deficit Steps -/

/-- Inverse position of wire value `x` in `top[0..K-1]`, returning `K` if `x` does not occur. -/
@[expose] public def invPosOf (top : ℕ → ℕ) (K x : ℕ) : ℕ :=
  match K with
  | 0 => 0
  | k + 1 =>
    if top k = x then k
    else if invPosOf top k x < k then invPosOf top k x else k + 1

/-- `invPosOf top K x ≤ K`. -/
public theorem invPosOf_le (top : ℕ → ℕ) (K x : ℕ) : invPosOf top K x ≤ K := by
  induction K with
  | zero => exact le_rfl
  | succ k ih =>
    unfold invPosOf
    split_ifs <;> omega

/-- If `top` is injective on `0..K-1` and `j < K` with `top j = x`, then `invPosOf top K x = j`. -/
public theorem invPosOf_eq_of_eq {top : ℕ → ℕ} {K j x : ℕ}
    (hinj : ∀ c₁ < K, ∀ c₂ < K, c₁ ≠ c₂ → top c₁ ≠ top c₂)
    (hj : j < K) (heq : top j = x) : invPosOf top K x = j := by
  induction K with
  | zero => omega
  | succ k ih =>
    unfold invPosOf
    by_cases hjk : j = k
    · subst hjk; rw [ite_eq_left heq]
    · have hne : top k ≠ x := by
        intro h; exact hinj j hj k (Nat.lt_succ_self k) hjk (heq.trans h.symm)
      rw [ite_eq_right hne]
      have hih := ih (fun c₁ h1 c₂ h2 ↦ hinj c₁ (by omega) c₂ (by omega)) (by omega)
      rw [hih, ite_eq_left (by omega)]

/-- If `x` does not occur among `top 0 .. top (K - 1)`, then `invPosOf top K x = K`. -/
public theorem invPosOf_eq_of_none {top : ℕ → ℕ} {K x : ℕ}
    (hnone : ∀ j < K, top j ≠ x) : invPosOf top K x = K := by
  induction K with
  | zero => rfl
  | succ k ih =>
    unfold invPosOf
    rw [ite_eq_right (hnone k (Nat.lt_succ_self k)),
      ih (fun j hj ↦ hnone j (by omega)), ite_eq_right (lt_irrefl k)]

/-- Exact characterization of `invPosOf top K x < j₂` for injective `top`. -/
private theorem filter_eq_card_eq_invPos {top : ℕ → ℕ} {K j₂ x : ℕ}
    (hinj : ∀ c₁ < K, ∀ c₂ < K, c₁ ≠ c₂ → top c₁ ≠ top c₂) (hj₂ : j₂ ≤ K) :
    ((Finset.range j₂).filter fun j ↦ top j = x).card =
      if invPosOf top K x < j₂ then 1 else 0 := by
  by_cases hex : ∃ j < K, top j = x
  · obtain ⟨j, hjK, htj⟩ := hex
    have hpos := invPosOf_eq_of_eq hinj hjK htj
    rw [hpos]
    by_cases hjj₂ : j < j₂
    · rw [ite_eq_left hjj₂]
      have hflt : (Finset.range j₂).filter (fun c ↦ top c = x) = {j} := by
        ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hc, htc⟩
          by_contra hne; exact hinj c (by omega) j hjK hne (htc.trans htj.symm)
        · rintro rfl; exact ⟨hjj₂, htj⟩
      rw [hflt, Finset.card_singleton]
    · rw [ite_eq_right hjj₂]
      have hflt : (Finset.range j₂).filter (fun c ↦ top c = x) = ∅ := by
        ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
          not_and]
        intro hc htc
        exact hjj₂ ((by
          by_contra hne; exact hinj c (by omega) j hjK hne (htc.trans htj.symm) : c = j) ▸ hc)
      rw [hflt, Finset.card_empty]
  · push Not at hex
    rw [invPosOf_eq_of_none hex, ite_eq_right (by omega)]
    have hflt : (Finset.range j₂).filter (fun c ↦ top c = x) = ∅ := by
      ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
        not_and]
      intro hc; exact hex c (by omega)
    rw [hflt, Finset.card_empty]

/-- Unit left-endpoint step `j₁ → j₁ + 1` of `seaweedDeficit` using `invPosOf`. -/
public theorem seaweedDeficit_step_left {a b : List ℕ} {r j₁ j₂ : ℕ}
    (hr : r ≤ a.length) (hj₂ : j₂ ≤ b.length) :
    seaweedDeficit a b r j₁ j₂ =
      seaweedDeficit a b r (j₁ + 1) j₂ +
        if invPosOf (seaweedTop a b r) b.length (a.length + j₁) < j₂ then 1 else 0 := by
  unfold seaweedDeficit
  rw [← filter_eq_card_eq_invPos (seaweedTop_props a b r hr).2 hj₂]
  have hdisj : Disjoint
      ((Finset.range j₂).filter fun j ↦ a.length + (j₁ + 1) ≤ seaweedTop a b r j)
      ((Finset.range j₂).filter fun j ↦ seaweedTop a b r j = a.length + j₁) := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
  have hunion : ((Finset.range j₂).filter fun j ↦ a.length + j₁ ≤ seaweedTop a b r j) =
      ((Finset.range j₂).filter fun j ↦ a.length + (j₁ + 1) ≤ seaweedTop a b r j) ∪
      ((Finset.range j₂).filter fun j ↦ seaweedTop a b r j = a.length + j₁) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Unit right-endpoint step `j₂ → j₂ + 1` of `seaweedDeficit` using `seaweedTop`. -/
public theorem seaweedDeficit_step_right (a b : List ℕ) (r j₁ j₂ : ℕ) :
    seaweedDeficit a b r j₁ (j₂ + 1) =
      seaweedDeficit a b r j₁ j₂ + if a.length + j₁ ≤ seaweedTop a b r j₂ then 1 else 0 := by
  unfold seaweedDeficit
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases hc : a.length + j₁ ≤ seaweedTop a b r j₂
  · rw [ite_eq_left hc, Finset.card_insert_of_notMem (by simp), ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc, Nat.add_zero]

/-- `seaweedDeficit a b r j₁ j₂` at `j₂ = 0` is `0`. -/
public theorem seaweedDeficit_zero_right (a b : List ℕ) (r j₁ : ℕ) :
    seaweedDeficit a b r j₁ 0 = 0 := by
  simp [seaweedDeficit]

/-! ## Hirschberg Block Objective and Monge Quadrangle Inequality -/

/-- Midline deficit sum `blockF vTop vBot wBlk p q k` for a `B`-factor of `vTop ++ vBot` starting
at `p` against the `B`-factor of `wBlk` starting at `q`, split at `k ∈ [q, q + B]`. -/
@[expose] public def blockF (vTop vBot wBlk : List ℕ) (p q k : ℕ) : ℕ :=
  seaweedDeficit vTop.reverse wBlk.reverse (vTop.length - p) (wBlk.length - k) (wBlk.length - q) +
    seaweedDeficit vBot wBlk p k (q + vTop.length)

/-- Formula for `blockF`. -/
public theorem blockF_eq (vTop vBot wBlk : List ℕ) (p q k : ℕ) :
    blockF vTop vBot wBlk p q k =
      seaweedDeficit vTop.reverse wBlk.reverse (vTop.length - p) (wBlk.length - k)
        (wBlk.length - q) + seaweedDeficit vBot wBlk p k (q + vTop.length) := rfl

/-- Helper: reversing `(xs.drop a).take len` when `a + len ≤ xs.length`. -/
private theorem reverse_take_drop {α : Type*} (xs : List α) {a len : ℕ}
    (h : a + len ≤ xs.length) :
    ((xs.drop a).take len).reverse = (xs.reverse.drop (xs.length - (a + len))).take len := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    rw [List.getElem_reverse, List.getElem_take, List.getElem_drop,
      List.getElem_take, List.getElem_drop, List.getElem_reverse]
    have hlen : ((xs.drop a).take len).length = len := by simp; omega
    have hi_lt : i < len := by simp at hi1; omega
    congr 1; omega

/-- Helper: `(vTop.drop p).reverse = vTop.reverse.take (vTop.length - p)`. -/
private theorem reverse_drop_eq_take_reverse {α : Type*} (xs : List α) {p : ℕ}
    (hp : p ≤ xs.length) :
    (xs.drop p).reverse = xs.reverse.take (xs.length - p) := by
  have h := reverse_take_drop xs (a := p) (len := xs.length - p) (by omega)
  have htake : (xs.drop p).take (xs.length - p) = xs.drop p := by
    apply List.take_of_length_le; rw [List.length_drop]
  have hzero : xs.length - (p + (xs.length - p)) = 0 := by omega
  rw [htake, hzero, List.drop_zero] at h
  exact h

/-- For `B = vTop.length`, `p ≤ min B vBot.length`, `q + B ≤ wBlk.length`, and `q ≤ k ≤ q + B`,
the split LCS length equals `B - blockF vTop vBot wBlk p q k`. -/
public theorem lcsLength_split_add_blockF {vTop vBot wBlk : List ℕ} {p q k : ℕ}
    (hpB : p ≤ vTop.length) (hpBot : p ≤ vBot.length)
    (hqk : q ≤ k) (hkB : k ≤ q + vTop.length) (hqK : q + vTop.length ≤ wBlk.length) :
    lcsLength (vTop.drop p) (((wBlk.drop q).take vTop.length).take (k - q)) +
      lcsLength (vBot.take p) (((wBlk.drop q).take vTop.length).drop (k - q)) +
      blockF vTop vBot wBlk p q k = vTop.length := by
  set B := vTop.length
  set K := wBlk.length
  have hw1 : ((wBlk.drop q).take B).take (k - q) = (wBlk.drop q).take (k - q) := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have hw2 : ((wBlk.drop q).take B).drop (k - q) = (wBlk.drop k).take (q + B - k) := by
    rw [List.drop_take, List.drop_drop, show q + (k - q) = k by omega,
      show B - (k - q) = q + B - k by omega]
  have h1_rev : lcsLength (vTop.drop p) ((wBlk.drop q).take (k - q)) =
      lcsLength (vTop.reverse.take (B - p)) ((wBlk.reverse.drop (K - k)).take (k - q)) := by
    rw [← lcsLength_reverse, reverse_drop_eq_take_reverse vTop hpB,
      reverse_take_drop wBlk (a := q) (len := k - q) (by omega),
      show q + (k - q) = k by omega]
  have hs1 := lcsLength_add_seaweedDeficit (a := vTop.reverse) (b := wBlk.reverse)
    (r := B - p) (j₁ := K - k) (j₂ := K - q) (by rw [List.length_reverse]; omega)
    (by omega) (by rw [List.length_reverse]; omega)
  have hsub1 : K - q - (K - k) = k - q := by omega
  rw [hsub1] at hs1
  have hs2 := lcsLength_add_seaweedDeficit (a := vBot) (b := wBlk)
    (r := p) (j₁ := k) (j₂ := q + B) hpBot hkB hqK
  rw [hw1, hw2, h1_rev]
  unfold blockF
  change lcsLength (vTop.reverse.take (B - p)) ((wBlk.reverse.drop (K - k)).take (k - q)) +
    lcsLength (vBot.take p) ((wBlk.drop k).take (q + B - k)) +
    (seaweedDeficit vTop.reverse wBlk.reverse (B - p) (K - k) (K - q) +
      seaweedDeficit vBot wBlk p k (q + B)) = B
  omega

/-- Structural helper for `leftmostMin` over `[lo, lo + d]`. -/
@[expose] public def leftmostMinAux (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => lo
  | d + 1 =>
    let best := leftmostMinAux f lo d
    if f (lo + d + 1) < f best then lo + d + 1 else best

/-- Leftmost minimizer of `f` over the closed interval `[lo, hi]` (returns `lo` if `hi < lo`). -/
@[expose] public def leftmostMin (f : ℕ → ℕ) (lo hi : ℕ) : ℕ :=
  leftmostMinAux f lo (hi - lo)

/-- Base case of `leftmostMinAux` at `d = 0`. -/
public theorem leftmostMinAux_zero (f : ℕ → ℕ) (lo : ℕ) : leftmostMinAux f lo 0 = lo := rfl

/-- Step equation of `leftmostMinAux` at `d + 1`. -/
public theorem leftmostMinAux_succ (f : ℕ → ℕ) (lo d : ℕ) :
    leftmostMinAux f lo (d + 1) =
      let best := leftmostMinAux f lo d
      if f (lo + d + 1) < f best then lo + d + 1 else best := rfl

/-- Formula for `leftmostMin`. -/
public theorem leftmostMin_eq (f : ℕ → ℕ) (lo hi : ℕ) :
    leftmostMin f lo hi = leftmostMinAux f lo (hi - lo) := rfl

/-- Recursive step equation for `leftmostMin` when `lo ≤ hi`. -/
public theorem leftmostMin_succ (f : ℕ → ℕ) {lo hi : ℕ} (h : lo ≤ hi) :
    leftmostMin f lo (hi + 1) =
      if f (hi + 1) < f (leftmostMin f lo hi) then hi + 1 else leftmostMin f lo hi := by
  unfold leftmostMin
  rw [show hi + 1 - lo = (hi - lo) + 1 by omega]
  simp only [leftmostMinAux, show lo + (hi - lo) = hi by omega]

/-- Base case `leftmostMin f lo lo = lo`. -/
public theorem leftmostMin_self (f : ℕ → ℕ) (lo : ℕ) : leftmostMin f lo lo = lo := by
  simp [leftmostMin, leftmostMinAux]

/-- `leftmostMin f lo hi` lies in `[lo, hi]` and attains the leftmost minimum of `f` on `[lo, hi]`.
-/
public theorem leftmostMin_spec (f : ℕ → ℕ) {lo hi : ℕ} (h : lo ≤ hi) :
    lo ≤ leftmostMin f lo hi ∧ leftmostMin f lo hi ≤ hi ∧
      (∀ k, lo ≤ k → k ≤ hi → f (leftmostMin f lo hi) ≤ f k) ∧
      (∀ k, lo ≤ k → k < leftmostMin f lo hi → f (leftmostMin f lo hi) < f k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero =>
    rw [Nat.add_zero, leftmostMin_self]
    refine ⟨le_rfl, le_rfl, fun k h1 h2 ↦ ?_, fun k h1 h2 ↦ by omega⟩
    have hkeq : k = lo := by omega
    rw [hkeq]
  | succ d ih =>
    rw [show lo + (d + 1) = (lo + d) + 1 by omega, leftmostMin_succ f (Nat.le_add_right lo d)]
    obtain ⟨hlo, hhi, hmin, hlt⟩ := ih (Nat.le_add_right lo d)
    split_ifs with hcmp
    · refine ⟨by omega, le_rfl, fun k hk1 hk2 ↦ ?_, fun k hk1 hk2 ↦ ?_⟩
      · by_cases hkeq : k = lo + d + 1
        · subst hkeq; exact le_rfl
        · exact (Nat.le_of_lt hcmp).trans (hmin k hk1 (by omega))
      · exact hcmp.trans_le (hmin k hk1 (by omega))
    · refine ⟨hlo, by omega, fun k hk1 hk2 ↦ ?_, hlt⟩
      by_cases hkeq : k = lo + d + 1
      · subst hkeq; omega
      · exact hmin k hk1 (by omega)

/-- Exact Hirschberg block LCS identity: `lcsLength` of the `B`-factors equals
`B - blockF vTop vBot wBlk p q (leftmostMin (blockF vTop vBot wBlk p q) q (q + B))`. -/
public theorem lcsLength_block_eq_sub_min {vTop vBot wBlk : List ℕ} {p q : ℕ}
    (hpB : p ≤ vTop.length) (hpBot : p ≤ vBot.length) (hqK : q + vTop.length ≤ wBlk.length) :
    lcsLength (((vTop ++ vBot).drop p).take vTop.length) ((wBlk.drop q).take vTop.length) =
      vTop.length - blockF vTop vBot wBlk p q
        (leftmostMin (blockF vTop vBot wBlk p q) q (q + vTop.length)) := by
  set B := vTop.length
  have hv_split : ((vTop ++ vBot).drop p).take B = vTop.drop p ++ vBot.take p := by
    rw [List.drop_append_of_le_length hpB, List.take_append]
    have hl : (vTop.drop p).length = B - p := List.length_drop
    rw [List.take_of_length_le (by omega), hl, show B - (B - p) = p by omega]
  have hw_len : ((wBlk.drop q).take B).length = B := by simp; omega
  rw [hv_split, lcsLength_append_left, hw_len]
  set kOpt := leftmostMin (blockF vTop vBot wBlk p q) q (q + B)
  obtain ⟨hklo, hkhi, hkmin, _⟩ :=
    leftmostMin_spec (blockF vTop vBot wBlk p q) (Nat.le_add_right q B)
  change q ≤ kOpt at hklo
  change kOpt ≤ q + B at hkhi
  change ∀ k, q ≤ k → k ≤ q + B → blockF vTop vBot wBlk p q kOpt ≤ blockF vTop vBot wBlk p q k
    at hkmin
  apply le_antisymm
  · refine Finset.sup_le fun t ht ↦ ?_
    rw [Finset.mem_range] at ht
    have hsplit := lcsLength_split_add_blockF (k := q + t) hpB hpBot (by omega) (by omega) hqK
    change lcsLength (vTop.drop p) (((wBlk.drop q).take B).take (q + t - q)) +
      lcsLength (vBot.take p) (((wBlk.drop q).take B).drop (q + t - q)) +
      blockF vTop vBot wBlk p q (q + t) = B at hsplit
    rw [show q + t - q = t by omega] at hsplit
    have hle := hkmin (q + t) (by omega) (by omega)
    change _ ≤ B - blockF vTop vBot wBlk p q kOpt
    omega
  · have hmem : kOpt - q ∈ Finset.range (B + 1) := Finset.mem_range.mpr (by omega)
    have hsup := Finset.le_sup (f := fun t ↦
      lcsLength (vTop.drop p) (((wBlk.drop q).take B).take t) +
        lcsLength (vBot.take p) (((wBlk.drop q).take B).drop t)) hmem
    have hsplit := lcsLength_split_add_blockF (k := kOpt) hpB hpBot hklo hkhi hqK
    change lcsLength (vTop.drop p) (((wBlk.drop q).take B).take (kOpt - q)) +
      lcsLength (vBot.take p) (((wBlk.drop q).take B).drop (kOpt - q)) +
      blockF vTop vBot wBlk p q kOpt = B at hsplit
    change B - blockF vTop vBot wBlk p q kOpt ≤ _
    omega

/-- Unit `k`-step identity for `blockF` using `invPosOf` on the two seaweed tables. -/
public theorem blockF_step_k {vTop vBot wBlk : List ℕ} {p q k : ℕ}
    (hpB : p ≤ vTop.length) (hpBot : p ≤ vBot.length)
    (hkB : k < q + vTop.length) (hqK : q + vTop.length ≤ wBlk.length) :
    blockF vTop vBot wBlk p q (k + 1) +
      (if invPosOf (seaweedTop vBot wBlk p) wBlk.length (vBot.length + k) < q + vTop.length
        then 1 else 0) =
    blockF vTop vBot wBlk p q k +
      (if invPosOf (seaweedTop vTop.reverse wBlk.reverse (vTop.length - p)) wBlk.length
          (vTop.length + (wBlk.length - (k + 1))) < wBlk.length - q
        then 1 else 0) := by
  unfold blockF
  have h1 := seaweedDeficit_step_left (a := vTop.reverse) (b := wBlk.reverse)
    (r := vTop.length - p) (j₁ := wBlk.length - (k + 1)) (j₂ := wBlk.length - q)
    (by rw [List.length_reverse]; omega) (by rw [List.length_reverse]; omega)
  simp only [List.length_reverse] at h1
  rw [show wBlk.length - (k + 1) + 1 = wBlk.length - k by omega] at h1
  have h2 := seaweedDeficit_step_left (a := vBot) (b := wBlk)
    (r := p) (j₁ := k) (j₂ := q + vTop.length) hpBot hqK
  omega

/-- Exact Monge quadrangle inequality for `blockF`: for `q₁ ≤ q₂` and `q₂ ≤ k₁ ≤ k₂ ≤ q₁ + B`,
`blockF q₂ k₂ + blockF q₁ k₁ ≤ blockF q₂ k₁ + blockF q₁ k₂`. -/
public theorem blockF_monge {vTop vBot wBlk : List ℕ} {p q₁ q₂ k₁ k₂ : ℕ}
    (hpB : p ≤ vTop.length) (hpBot : p ≤ vBot.length)
    (hq : q₁ ≤ q₂) (hk12 : k₁ ≤ k₂) (hk2 : k₂ ≤ q₁ + vTop.length)
    (hq2K : q₂ + vTop.length ≤ wBlk.length) :
    blockF vTop vBot wBlk p q₂ k₂ + blockF vTop vBot wBlk p q₁ k₁ ≤
      blockF vTop vBot wBlk p q₂ k₁ + blockF vTop vBot wBlk p q₁ k₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk12
  induction d with
  | zero => simp
  | succ d ih =>
    set k := k₁ + d
    have hih : blockF vTop vBot wBlk p q₂ k + blockF vTop vBot wBlk p q₁ k₁ ≤
        blockF vTop vBot wBlk p q₂ k₁ + blockF vTop vBot wBlk p q₁ k :=
      ih (Nat.le_add_right k₁ d) (by omega)
    have hs1 := blockF_step_k (vTop := vTop) (vBot := vBot) (wBlk := wBlk) (q := q₁) (k := k)
      hpB hpBot (by omega) (by omega)
    have hs2 := blockF_step_k (vTop := vTop) (vBot := vBot) (wBlk := wBlk) (q := q₂) (k := k)
      hpB hpBot (by omega) hq2K
    have hmono1 : (if invPosOf (seaweedTop vTop.reverse wBlk.reverse (vTop.length - p))
        wBlk.length (vTop.length + (wBlk.length - (k + 1))) < wBlk.length - q₂ then 1 else 0) ≤
      (if invPosOf (seaweedTop vTop.reverse wBlk.reverse (vTop.length - p))
        wBlk.length (vTop.length + (wBlk.length - (k + 1))) < wBlk.length - q₁ then 1 else 0) := by
      split_ifs <;> omega
    have hmono2 : (if invPosOf (seaweedTop vBot wBlk p) wBlk.length (vBot.length + k) <
        q₁ + vTop.length then 1 else 0) ≤
      (if invPosOf (seaweedTop vBot wBlk p) wBlk.length (vBot.length + k) <
        q₂ + vTop.length then 1 else 0) := by
      split_ifs <;> omega
    change blockF vTop vBot wBlk p q₂ (k + 1) + blockF vTop vBot wBlk p q₁ k₁ ≤
      blockF vTop vBot wBlk p q₂ k₁ + blockF vTop vBot wBlk p q₁ (k + 1)
    omega

/-! ## Monotone Minima, Shifted Delta Scan, and Doubling-Stride Schedule -/

/-- Monotonicity of leftmost minimizers of `blockF`: for `q₁ ≤ q₂`,
`leftmostMin (blockF q₁) q₁ (q₁ + B) ≤ leftmostMin (blockF q₂) q₂ (q₂ + B)`. -/
public theorem leftmostMin_blockF_mono {vTop vBot wBlk : List ℕ} {p q₁ q₂ : ℕ}
    (hpB : p ≤ vTop.length) (hpBot : p ≤ vBot.length)
    (hq : q₁ ≤ q₂) (hq2K : q₂ + vTop.length ≤ wBlk.length) :
    leftmostMin (blockF vTop vBot wBlk p q₁) q₁ (q₁ + vTop.length) ≤
      leftmostMin (blockF vTop vBot wBlk p q₂) q₂ (q₂ + vTop.length) := by
  set B := vTop.length
  set k₁ := leftmostMin (blockF vTop vBot wBlk p q₁) q₁ (q₁ + B)
  set k₂ := leftmostMin (blockF vTop vBot wBlk p q₂) q₂ (q₂ + B)
  obtain ⟨h1lo, h1hi, h1min, h1lt⟩ :=
    leftmostMin_spec (blockF vTop vBot wBlk p q₁) (Nat.le_add_right q₁ B)
  obtain ⟨h2lo, h2hi, h2min, _⟩ :=
    leftmostMin_spec (blockF vTop vBot wBlk p q₂) (Nat.le_add_right q₂ B)
  change q₁ ≤ k₁ at h1lo; change k₁ ≤ q₁ + B at h1hi
  change ∀ k, q₁ ≤ k → k < k₁ → blockF vTop vBot wBlk p q₁ k₁ < blockF vTop vBot wBlk p q₁ k at h1lt
  change q₂ ≤ k₂ at h2lo; change k₂ ≤ q₂ + B at h2hi
  change ∀ k, q₂ ≤ k → k ≤ q₂ + B → blockF vTop vBot wBlk p q₂ k₂ ≤ blockF vTop vBot wBlk p q₂ k
    at h2min
  by_contra hgt
  push Not at hgt
  have hmonge := blockF_monge (k₁ := k₂) (k₂ := k₁) hpB hpBot hq (Nat.le_of_lt hgt) h1hi hq2K
  have hle2 := h2min k₁ (by omega) (by omega)
  have hlt1 := h1lt k₂ (by omega) hgt
  omega

/-- Restricting `leftmostMin` to any subinterval `[lo, hi]` containing the global leftmost
minimizer returns the exact same leftmost minimizer. -/
public theorem leftmostMin_restrict {f : ℕ → ℕ} {a b lo hi : ℕ}
    (hab : a ≤ b) (hlo : a ≤ lo) (hhi : hi ≤ b)
    (hmem1 : lo ≤ leftmostMin f a b) (hmem2 : leftmostMin f a b ≤ hi) :
    leftmostMin f lo hi = leftmostMin f a b := by
  set k0 := leftmostMin f a b
  set k1 := leftmostMin f lo hi
  obtain ⟨_, _, h0min, h0lt⟩ := leftmostMin_spec f hab
  obtain ⟨h1lo, h1hi, h1min, h1lt⟩ := leftmostMin_spec f (by omega : lo ≤ hi)
  change ∀ k, a ≤ k → k ≤ b → f k0 ≤ f k at h0min
  change ∀ k, a ≤ k → k < k0 → f k0 < f k at h0lt
  change lo ≤ k1 at h1lo; change k1 ≤ hi at h1hi
  change ∀ k, lo ≤ k → k ≤ hi → f k1 ≤ f k at h1min
  change ∀ k, lo ≤ k → k < k1 → f k1 < f k at h1lt
  have hle0 : f k0 ≤ f k1 := h0min k1 (by omega) (by omega)
  have hle1 : f k1 ≤ f k0 := h1min k0 hmem1 hmem2
  rcases lt_trichotomy k1 k0 with hlt | heq | hgt
  · have := h0lt k1 (by omega) hlt; omega
  · exact heq
  · have := h1lt k0 hmem1 hgt; omega

/-- Adding a constant offset preserves `leftmostMin` (validating the shifted `curDelta` scan). -/
public theorem leftmostMin_of_shift {f g : ℕ → ℕ} {lo hi C D : ℕ} (h : lo ≤ hi)
    (hshift : ∀ k, lo ≤ k → k ≤ hi → g k + C = f k + D) :
    leftmostMin g lo hi = leftmostMin f lo hi := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp [leftmostMin_self]
  | succ d ih =>
    have hih := ih (Nat.le_add_right lo d) (fun k hk1 hk2 ↦ hshift k hk1 (by omega))
    rw [show lo + (d + 1) = (lo + d) + 1 by omega,
      leftmostMin_succ g (Nat.le_add_right lo d),
      leftmostMin_succ f (Nat.le_add_right lo d), hih]
    have hspec := leftmostMin_spec f (Nat.le_add_right lo d)
    have h1 := hshift (lo + d + 1) (by omega) (by omega)
    have h2 := hshift (leftmostMin f lo (lo + d)) hspec.1 (by omega)
    have hiff : g (lo + d + 1) < g (leftmostMin f lo (lo + d)) ↔
        f (lo + d + 1) < f (leftmostMin f lo (lo + d)) := by omega
    by_cases hc : f (lo + d + 1) < f (leftmostMin f lo (lo + d))
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
    · rw [ite_eq_right (fun h' ↦ hc (hiff.mp h')), ite_eq_right hc]

/-- Telescoping sum bound for one level `h ≥ 1` of the doubling-stride monotone minima schedule:
summing `(opt[min ((2r + 2) * h) Q] - opt[2r * h] + 1)` over `r < m` with `2 * r * h ≤ Q` is
bounded by `opt[min (2 * m * h) Q] - opt[0] + m`. -/
public theorem doubling_level_telescope {opt : ℕ → ℕ} {Q h : ℕ}
    (hmono : ∀ a b, a ≤ b → b ≤ Q → opt a ≤ opt b) :
    ∀ m, (∀ r < m, 2 * r * h ≤ Q) →
      (Finset.range m).sum (fun r ↦ opt (min ((2 * r + 2) * h) Q) - opt (2 * r * h) + 1) ≤
        opt (min (2 * m * h) Q) - opt 0 + m := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hbound
    rw [Finset.sum_range_succ]
    have hih := ih (fun r hr ↦ hbound r (by omega))
    have hle_m : 2 * m * h ≤ Q := hbound m (Nat.lt_succ_self m)
    have hmin_eq : min (2 * m * h) Q = 2 * m * h := Nat.min_eq_left hle_m
    rw [hmin_eq] at hih
    have h0_le : opt 0 ≤ opt (2 * m * h) := hmono 0 (2 * m * h) (Nat.zero_le _) hle_m
    have hm_le : opt (2 * m * h) ≤ opt (min ((2 * m + 2) * h) Q) :=
      hmono _ _ (le_min (by nlinarith) hle_m) (Nat.min_le_right _ _)
    have h2m : 2 * (m + 1) * h = (2 * m + 2) * h := by ring
    rw [h2m]
    omega

/-- Two-pointer `q → q + 1` update for `blockF` at a fixed split `k`:
`D₁(q, k) = D₁(q + 1, k) + [L₁ + K - k ≤ top₁[K - 1 - q]]` and
`D₂(k, q + 1 + B) = D₂(k, q + B) + [L₂ + k ≤ top₂[q + B]]`. -/
public theorem blockF_step_q {vTop vBot wBlk : List ℕ} {p q k : ℕ}
    (hqK : q + vTop.length < wBlk.length) :
    let B := vTop.length
    let K := wBlk.length
    seaweedDeficit vTop.reverse wBlk.reverse (B - p) (K - k) (K - q) =
      seaweedDeficit vTop.reverse wBlk.reverse (B - p) (K - k) (K - (q + 1)) +
        (if B + (K - k) ≤ seaweedTop vTop.reverse wBlk.reverse (B - p) (K - 1 - q)
          then 1 else 0) ∧
    seaweedDeficit vBot wBlk p k (q + 1 + B) =
      seaweedDeficit vBot wBlk p k (q + B) +
        (if vBot.length + k ≤ seaweedTop vBot wBlk p (q + B) then 1 else 0) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have h := seaweedDeficit_step_right vTop.reverse wBlk.reverse (vTop.length - p)
      (wBlk.length - k) (wBlk.length - 1 - q)
    simp only [List.length_reverse] at h
    rw [show wBlk.length - 1 - q + 1 = wBlk.length - q by omega] at h
    rw [show wBlk.length - (q + 1) = wBlk.length - 1 - q by omega]
    exact h
  · rw [show q + 1 + vTop.length = (q + vTop.length) + 1 by omega]
    exact seaweedDeficit_step_right vBot wBlk p k (q + vTop.length)

/-! ## Block Covering (`main.tex:516-518`) and `1/3`-Approximation (`main.tex:531-533`) -/

/-- Overlapping `2B`-block `w_i = w[iB : (i+2)B]` (`main.tex:516`). -/
@[expose] public def brOverlapBlock {α : Type*} (w : List α) (B i : ℕ) : List α :=
  (w.drop (i * B)).take (2 * B)

/-- Disjoint `B`-block `w̃_i = w[iB : (i+1)B]`. -/
@[expose] public def brDisjointBlock {α : Type*} (w : List α) (B i : ℕ) : List α :=
  (w.drop (i * B)).take B

/-- Formula for `brDisjointBlock`. -/
public theorem brDisjointBlock_eq {α : Type*} (w : List α) (B i : ℕ) :
    brDisjointBlock w B i = (w.drop (i * B)).take B := rfl

/-- Every `B`-factor `(w.drop pos).take B` is a factor of `brOverlapBlock w B (pos / B)`
(`main.tex:517`). -/
public theorem factor_sub_brOverlapBlock {α : Type*} (w : List α) {B pos : ℕ} (hB : 0 < B) :
    (w.drop pos).take B = ((brOverlapBlock w B (pos / B)).drop (pos % B)).take B := by
  unfold brOverlapBlock
  rw [List.drop_take, List.drop_drop, List.take_take]
  have hdm : pos / B * B + pos % B = pos := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod pos B
  have hmod : pos % B < B := Nat.mod_lt pos hB
  rw [hdm, Nat.min_eq_left (by omega)]

/-- Block-covering reduction (`main.tex:516-518`): solving `LCS-BR` on all pairs of overlapping
`2B`-blocks `v_i, w_j` (`i ≤ v.length / B`, `j ≤ w.length / B`) yields exact `lcsBRLength v w B`.
-/
public theorem lcsBRLength_eq_sup_overlapBlocks {α : Type*}
    (v w : List α) {B : ℕ} (hB : 0 < B) :
    lcsBRLength v w B =
      (Finset.range (v.length / B + 1)).sup fun i ↦
        (Finset.range (w.length / B + 1)).sup fun j ↦
          lcsBRLength (brOverlapBlock v B i) (brOverlapBlock w B j) B := by
  classical
  apply le_antisymm
  · obtain ⟨⟨posV, hposV, posW, hposW, hEq⟩, _⟩ := (lcsBRLength_eq_iff v w B _).mp rfl
    have hi : posV / B ∈ Finset.range (v.length / B + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hposV))
    have hj : posW / B ∈ Finset.range (w.length / B + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hposW))
    have hsub : lcsLength ((v.drop posV).take B) ((w.drop posW).take B) ≤
        lcsBRLength (brOverlapBlock v B (posV / B)) (brOverlapBlock w B (posW / B)) B := by
      rw [factor_sub_brOverlapBlock v hB, factor_sub_brOverlapBlock w hB]
      exact ((lcsBRLength_eq_iff _ _ B _).mp rfl).2 (posV % B) (posW % B)
    rw [← hEq]
    exact hsub.trans ((Finset.le_sup hj).trans (Finset.le_sup (f := fun i ↦
      (Finset.range (w.length / B + 1)).sup fun j ↦
        lcsBRLength (brOverlapBlock v B i) (brOverlapBlock w B j) B) hi))
  · refine Finset.sup_le fun i _ ↦ Finset.sup_le fun j _ ↦ ?_
    obtain ⟨s, hs, ⟨p, hp⟩, ⟨q, hq⟩⟩ :=
      (isGreatest_lcsBRLength (brOverlapBlock v B i) (brOverlapBlock w B j) B).1
    have hp' : List.Sublist s ((v.drop (i * B + p)).take B) := by
      refine hp.trans ?_
      unfold brOverlapBlock
      rw [List.drop_take, List.drop_drop, List.take_take]
      exact List.take_sublist_take_left (Nat.min_le_left _ _)
    have hq' : List.Sublist s ((w.drop (j * B + q)).take B) := by
      refine hq.trans ?_
      unfold brOverlapBlock
      rw [List.drop_take, List.drop_drop, List.take_take]
      exact List.take_sublist_take_left (Nat.min_le_left _ _)
    exact (isGreatest_lcsBRLength v w B).2 ⟨s, hs, ⟨i * B + p, hp'⟩, ⟨j * B + q, hq'⟩⟩

/-- Key `2 × 2` quadrant lemma: any common subsequence of `(u₁ ++ u₂, w₁ ++ w₂)` can be split into
at most 3 pieces lying in the 4 quadrant pairs `(u₁, w₁)`, `(u₁, w₂)`, `(u₂, w₁)`, `(u₂, w₂)`
(since a monotone path cannot visit both `(u₁, w₂)` and `(u₂, w₁)`). -/
public theorem lcsLength_quadrant_bound {α : Type*} [DecidableEq α] (u₁ u₂ w₁ w₂ : List α) :
    lcsLength (u₁ ++ u₂) (w₁ ++ w₂) ≤
      3 * max (max (lcsLength u₁ w₁) (lcsLength u₁ w₂))
        (max (lcsLength u₂ w₁) (lcsLength u₂ w₂)) := by
  set M := max (max (lcsLength u₁ w₁) (lcsLength u₁ w₂))
    (max (lcsLength u₂ w₁) (lcsLength u₂ w₂))
  have h11 : lcsLength u₁ w₁ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have h12 : lcsLength u₁ w₂ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have h21 : lcsLength u₂ w₁ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h22 : lcsLength u₂ w₂ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  rw [lcsLength_append_left]
  refine Finset.sup_le fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  by_cases hkw : k ≤ w₁.length
  · have hL : lcsLength u₁ ((w₁ ++ w₂).take k) ≤ lcsLength u₁ w₁ := by
      rw [List.take_append_of_le_length hkw]
      obtain ⟨s, hs1, hs2, hl⟩ := (isGreatest_lcsLength u₁ (w₁.take k)).1
      exact hl ▸ length_le_lcsLength hs1 (hs2.trans (List.take_sublist _ _))
    have hR : lcsLength u₂ ((w₁ ++ w₂).drop k) ≤ lcsLength u₂ w₁ + lcsLength u₂ w₂ := by
      rw [List.drop_append_of_le_length hkw]
      obtain ⟨s, hs1, hs2, hl⟩ := (isGreatest_lcsLength u₂ (w₁.drop k ++ w₂)).1
      obtain ⟨s₁, s₂, rfl, hsub1, hsub2⟩ := List.sublist_append_iff.mp hs2
      have hu1 : List.Sublist s₁ u₂ := (List.sublist_append_left s₁ s₂).trans hs1
      have hu2 : List.Sublist s₂ u₂ := (List.sublist_append_right s₁ s₂).trans hs1
      have hl1 := length_le_lcsLength hu1 (hsub1.trans (List.drop_sublist _ _))
      have hl2 := length_le_lcsLength hu2 hsub2
      rw [← hl, List.length_append]; omega
    omega
  · have hL : lcsLength u₁ ((w₁ ++ w₂).take k) ≤ lcsLength u₁ w₁ + lcsLength u₁ w₂ := by
      rw [List.take_append]
      obtain ⟨s, hs1, hs2, hl⟩ :=
        (isGreatest_lcsLength u₁ (w₁.take k ++ w₂.take (k - w₁.length))).1
      obtain ⟨s₁, s₂, rfl, hsub1, hsub2⟩ := List.sublist_append_iff.mp hs2
      have hu1 : List.Sublist s₁ u₁ := (List.sublist_append_left s₁ s₂).trans hs1
      have hu2 : List.Sublist s₂ u₁ := (List.sublist_append_right s₁ s₂).trans hs1
      have hl1 := length_le_lcsLength hu1 (hsub1.trans (List.take_sublist _ _))
      have hl2 := length_le_lcsLength hu2 (hsub2.trans (List.take_sublist _ _))
      rw [← hl, List.length_append]; omega
    have hR : lcsLength u₂ ((w₁ ++ w₂).drop k) ≤ lcsLength u₂ w₂ := by
      rw [List.drop_append]
      have hnil : w₁.drop k = [] := List.drop_eq_nil_of_le (by omega)
      rw [hnil, List.nil_append]
      obtain ⟨s, hs1, hs2, hl⟩ := (isGreatest_lcsLength u₂ (w₂.drop (k - w₁.length))).1
      exact hl ▸ length_le_lcsLength hs1 (hs2.trans (List.drop_sublist _ _))
    omega

/-- Exact `1/3`-approximation sandwich for overlapping `2B`-blocks (`main.tex:533` verbatim):
`max_{i,j} LCS(v_i, w_j) / 3 ≤ lcsBRLength v w B ≤ max_{i,j} LCS(v_i, w_j)`. -/
public theorem lcsBRLength_overlap_approx_three {α : Type*} [DecidableEq α]
    (v w : List α) {B : ℕ} (hB : 0 < B) :
    let M := (Finset.range (v.length / B + 1)).sup fun i ↦
      (Finset.range (w.length / B + 1)).sup fun j ↦
        lcsLength (brOverlapBlock v B i) (brOverlapBlock w B j)
    M ≤ 3 * lcsBRLength v w B ∧ lcsBRLength v w B ≤ M := by
  intro M
  refine ⟨?_, ?_⟩
  · refine Finset.sup_le fun i _ ↦ Finset.sup_le fun j _ ↦ ?_
    have hv : brOverlapBlock v B i = brDisjointBlock v B i ++ brDisjointBlock v B (i + 1) := by
      unfold brOverlapBlock brDisjointBlock
      rw [show 2 * B = B + B by omega, List.take_add, List.drop_drop,
        show (i + 1) * B = i * B + B by ring]
    have hw : brOverlapBlock w B j = brDisjointBlock w B j ++ brDisjointBlock w B (j + 1) := by
      unfold brOverlapBlock brDisjointBlock
      rw [show 2 * B = B + B by omega, List.take_add, List.drop_drop,
        show (j + 1) * B = j * B + B by ring]
    rw [hv, hw]
    have hq := lcsLength_quadrant_bound (brDisjointBlock v B i) (brDisjointBlock v B (i + 1))
      (brDisjointBlock w B j) (brDisjointBlock w B (j + 1))
    have hle : ∀ a b, lcsLength (brDisjointBlock v B a) (brDisjointBlock w B b) ≤
        lcsBRLength v w B := fun a b ↦ ((lcsBRLength_eq_iff v w B _).mp rfl).2 (a * B) (b * B)
    have h11 := hle i j; have h12 := hle i (j + 1)
    have h21 := hle (i + 1) j; have h22 := hle (i + 1) (j + 1)
    omega
  · rw [lcsBRLength_eq_sup_overlapBlocks v w hB]
    refine Finset.sup_le fun i hi ↦ Finset.sup_le fun j hj ↦ ?_
    have hsub : lcsBRLength (brOverlapBlock v B i) (brOverlapBlock w B j) B ≤
        lcsLength (brOverlapBlock v B i) (brOverlapBlock w B j) := by
      obtain ⟨s, hs, ⟨p, hp⟩, ⟨q, hq⟩⟩ :=
        (isGreatest_lcsBRLength (brOverlapBlock v B i) (brOverlapBlock w B j) B).1
      exact hs ▸ length_le_lcsLength
        (hp.trans ((List.take_sublist _ _).trans (List.drop_sublist _ _)))
        (hq.trans ((List.take_sublist _ _).trans (List.drop_sublist _ _)))
    exact hsub.trans ((Finset.le_sup hj).trans (Finset.le_sup (f := fun i ↦
      (Finset.range (w.length / B + 1)).sup fun j ↦
        lcsLength (brOverlapBlock v B i) (brOverlapBlock w B j)) hi))

/-- Exact `1/3`-approximation sandwich for disjoint `B`-blocks (`main.tex:531-533`):
`M ≤ lcsBRLength v w B ≤ 3 * M`, where `M = max_{i, j} LCS(ṽ_i, w̃_j)`. -/
public theorem lcsBRLength_disjoint_approx_three {α : Type*} [DecidableEq α]
    (v w : List α) {B : ℕ} (hB : 0 < B) :
    let M := (Finset.range (v.length / B + 1)).sup fun i ↦
      (Finset.range (w.length / B + 1)).sup fun j ↦
        lcsLength (brDisjointBlock v B i) (brDisjointBlock w B j)
    M ≤ lcsBRLength v w B ∧ lcsBRLength v w B ≤ 3 * M := by
  intro M
  refine ⟨?_, ?_⟩
  · refine Finset.sup_le fun i _ ↦ Finset.sup_le fun j _ ↦ ?_
    exact ((lcsBRLength_eq_iff v w B _).mp rfl).2 (i * B) (j * B)
  · obtain ⟨⟨posV, hposV, posW, hposW, hEq⟩, _⟩ := (lcsBRLength_eq_iff v w B _).mp rfl
    rw [← hEq]
    set i := posV / B
    set j := posW / B
    have hsubV : List.Sublist ((v.drop posV).take B)
        (brDisjointBlock v B i ++ brDisjointBlock v B (i + 1)) := by
      rw [factor_sub_brOverlapBlock v hB]
      have hv : brOverlapBlock v B i = brDisjointBlock v B i ++ brDisjointBlock v B (i + 1) := by
        unfold brOverlapBlock brDisjointBlock
        rw [show 2 * B = B + B by omega, List.take_add, List.drop_drop,
          show (i + 1) * B = i * B + B by ring]
      rw [← hv]
      exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
    have hsubW : List.Sublist ((w.drop posW).take B)
        (brDisjointBlock w B j ++ brDisjointBlock w B (j + 1)) := by
      rw [factor_sub_brOverlapBlock w hB]
      have hw : brOverlapBlock w B j = brDisjointBlock w B j ++ brDisjointBlock w B (j + 1) := by
        unfold brOverlapBlock brDisjointBlock
        rw [show 2 * B = B + B by omega, List.take_add, List.drop_drop,
          show (j + 1) * B = j * B + B by ring]
      rw [← hw]
      exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
    have hle_ov : lcsLength ((v.drop posV).take B) ((w.drop posW).take B) ≤
        lcsLength (brDisjointBlock v B i ++ brDisjointBlock v B (i + 1))
          (brDisjointBlock w B j ++ brDisjointBlock w B (j + 1)) := by
      obtain ⟨s, hs1, hs2, hl⟩ :=
        (isGreatest_lcsLength ((v.drop posV).take B) ((w.drop posW).take B)).1
      exact hl ▸ length_le_lcsLength (hs1.trans hsubV) (hs2.trans hsubW)
    have hq := lcsLength_quadrant_bound (brDisjointBlock v B i) (brDisjointBlock v B (i + 1))
      (brDisjointBlock w B j) (brDisjointBlock w B (j + 1))
    have hcell : ∀ a b, lcsLength (brDisjointBlock v B a) (brDisjointBlock w B b) ≤ M := by
      intro a b
      by_cases ha : a ≤ v.length / B
      · by_cases hb : b ≤ w.length / B
        · exact (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hb))).trans
            (Finset.le_sup (f := fun i ↦ (Finset.range (w.length / B + 1)).sup fun j ↦
              lcsLength (brDisjointBlock v B i) (brDisjointBlock w B j))
              (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)))
        · have hnil : brDisjointBlock w B b = [] := by
            unfold brDisjointBlock
            have hge : w.length ≤ b * B := by
              have h1 : w.length / B + 1 ≤ b := by omega
              have h2 := Nat.mul_le_mul_right B h1
              have h3 := Nat.div_add_mod w.length B
              have h4 := Nat.mod_lt w.length hB
              rw [Nat.add_mul, Nat.one_mul] at h2
              rw [Nat.mul_comm] at h3; omega
            rw [List.drop_eq_nil_of_le hge, List.take_nil]
          rw [hnil, lcsLength_nil_right]; exact Nat.zero_le _
      · have hnil : brDisjointBlock v B a = [] := by
          unfold brDisjointBlock
          have hge : v.length ≤ a * B := by
            have h1 : v.length / B + 1 ≤ a := by omega
            have h2 := Nat.mul_le_mul_right B h1
            have h3 := Nat.div_add_mod v.length B
            have h4 := Nat.mod_lt v.length hB
            rw [Nat.add_mul, Nat.one_mul] at h2
            rw [Nat.mul_comm] at h3; omega
          rw [List.drop_eq_nil_of_le hge, List.take_nil]
        rw [hnil, lcsLength_nil_left]; exact Nat.zero_le _
    have h11 := hcell i j; have h12 := hcell i (j + 1)
    have h21 := hcell (i + 1) j; have h22 := hcell (i + 1) (j + 1)
    omega

end Papers.arxiv_2304_05270
