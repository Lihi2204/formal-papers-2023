/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Carme Alvarez, Arnau Messegué,
   "The Diameter of Sum Basic Equilibria Games", arXiv:2304.12795,
   https://arxiv.org/abs/2304.12795v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2304_12795.Defs
public import PaperLib.Combinatorics.SimpleGraph.BlockGraph.Cactus

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Section 3 (Part 2a): Cycle Distance Calculus for Cactus Equilibria

Cycle distance formulas and single-edge swap branch-component bounds used in the cactus-graph
analysis of Section 3 of Aida Abiad, Carme Alvarez, and Arnau Messegué,
*The Diameter of Sum Basic Equilibria Games* (`arXiv:2304.12795`):

- **Cycle metric formula**: `cycleGraph_dist_eq_min`, expressing `(cycleGraph l).dist i j` for
  `3 ≤ l` as `min (j - i).val (i - j).val`.
- **Cycle swap branch inequality**: `cycle_swap_bound`, establishing the linear branch-size
  inequality `0 ≤ W(i + 1) - W(i + 2) - (if 5 < c.length then W(i + 3) else 0)` for a cycle `c`
  of length at least `4` in a cactus sum basic equilibrium.

## Source correspondence

Corresponds to `main.tex`, Section 3,
supporting Lemma .
-/

@[expose] public section

namespace Papers.arxiv_2304_12795

open SimpleGraph PaperLib.SimpleGraph Set

section CycleMetric

open scoped Fin.CommRing

private lemma fin_val_add_one_le {l : ℕ} [NeZero l] (x : Fin l) : (x + 1).val ≤ x.val + 1 := by
  have h1 : (1 : Fin l).val ≤ 1 := by
    rw [Fin.coe_ofNat_eq_mod]
    exact Nat.mod_le _ _
  rw [Fin.val_add]
  exact (Nat.mod_le _ _).trans (Nat.add_le_add_left h1 x.val)

private lemma fin_val_sub_one_le {l : ℕ} [NeZero l] {x : Fin l} (hx : x ≠ 0) :
    (x - 1).val + 1 = x.val := by
  have hl : 1 < l := by
    by_contra hle
    have hl1 : l = 1 := by have := NeZero.ne l; omega
    subst hl1
    exact hx (Subsingleton.elim _ _)
  have h1 : (1 : Fin l).val = 1 := by
    rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt hl]
  have hpos : 0 < x.val := Fin.pos_iff_ne_zero.mpr hx
  have hadd : (x - 1) + 1 = x := sub_add_cancel x 1
  have hne : (x - 1).val + 1 ≠ l := by
    intro heq
    have hz : (x - 1) + 1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add, h1, Fin.val_zero, heq, Nat.mod_self]
    exact hx (hadd.symm.trans hz)
  have hlt : (x - 1).val + 1 < l := by
    have := (x - 1).isLt
    omega
  calc (x - 1).val + 1 = ((x - 1).val + (1 : Fin l).val) % l := by
        rw [h1, Nat.mod_eq_of_lt hlt]
    _ = ((x - 1) + 1).val := (Fin.val_add _ _).symm
    _ = x.val := congrArg Fin.val hadd

private lemma cycleGraph_walk_sub_le_length {l : ℕ} [NeZero l] :
    ∀ {a b : Fin l} (p : (cycleGraph l).Walk a b),
      (b - a).val ≤ p.length ∨ (a - b).val ≤ p.length
  | a, _, .nil => Or.inl (by simp)
  | a, b, .cons (v := y) hadj q => by
    have h1 : (1 : Fin l).val ≤ 1 := by
      rw [Fin.coe_ofNat_eq_mod]
      exact Nat.mod_le _ _
    rcases cycleGraph_walk_sub_le_length q with hby | hyb
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
      · left
        have heq : b - a = (b - (a + 1)) + 1 := by ring
        rw [heq, Walk.length_cons]
        exact (fin_val_add_one_le _).trans (Nat.add_le_add_right hby 1)
      · by_cases hby0 : b - y = 0
        · right
          have hyb' : y = b := (sub_eq_zero.mp hby0).symm
          subst hyb'
          rw [add_sub_cancel_left, Walk.length_cons]
          exact h1.trans (Nat.le_add_left _ _)
        · left
          have heq : b - (y + 1) = (b - y) - 1 := by ring
          have hsub := fin_val_sub_one_le hby0
          rw [heq, Walk.length_cons]
          omega
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
      · by_cases hyb0 : a + 1 - b = 0
        · left
          have hab : b = a + 1 := (sub_eq_zero.mp hyb0).symm
          have hba : b - a = 1 := by rw [hab, add_sub_cancel_left]
          rw [hba, Walk.length_cons]
          exact h1.trans (Nat.le_add_left _ _)
        · right
          have heq : a - b = (a + 1 - b) - 1 := by ring
          have hsub := fin_val_sub_one_le hyb0
          rw [heq, Walk.length_cons]
          omega
      · right
        have heq : y + 1 - b = (y - b) + 1 := by ring
        rw [heq, Walk.length_cons]
        exact (fin_val_add_one_le _).trans (Nat.add_le_add_right hyb 1)

private lemma cycleGraph_walk_add {l : ℕ} [NeZero l] (hl : 3 ≤ l) (i : Fin l) :
    ∀ k : ℕ, ∃ p : (cycleGraph l).Walk i (i + (k : Fin l)), p.length = k
  | 0 => ⟨(Walk.nil).copy rfl (by simp), by simp⟩
  | k + 1 => by
    obtain ⟨p, hp⟩ := cycleGraph_walk_add hl i k
    have hadj : (cycleGraph l).Adj (i + (k : Fin l)) (i + ((k + 1 : ℕ) : Fin l)) := by
      have heq : i + ((k + 1 : ℕ) : Fin l) = (i + (k : Fin l)) + 1 := by push_cast; ring
      rw [heq]
      exact TauCeti.cycleGraph_adj_add_one hl _
    exact ⟨p.concat hadj, by simp [hp]⟩

/-- Shortest-path distance on `cycleGraph l` (`3 ≤ l`) equals the minimum of clockwise and
counterclockwise arc lengths. -/
theorem cycleGraph_dist_eq_min {l : ℕ} (hl : 3 ≤ l) (i j : Fin l) :
    (cycleGraph l).dist i j = min (j - i).val (i - j).val := by
  have : NeZero l := ⟨by omega⟩
  have hle1 : (cycleGraph l).dist i j ≤ (j - i).val := by
    obtain ⟨p, hp⟩ := cycleGraph_walk_add hl i (j - i).val
    have heq : i + ((j - i).val : Fin l) = j := by
      have hcast : ((j - i).val : Fin l) = j - i :=
        Fin.ext (by simp)
      rw [hcast]
      ring
    exact (dist_le (p.copy rfl heq)).trans_eq (by simp [hp])
  have hle2 : (cycleGraph l).dist i j ≤ (i - j).val := by
    obtain ⟨p, hp⟩ := cycleGraph_walk_add hl j (i - j).val
    have heq : j + ((i - j).val : Fin l) = i := by
      have hcast : ((i - j).val : Fin l) = i - j :=
        Fin.ext (by simp)
      rw [hcast]
      ring
    rw [SimpleGraph.dist_comm (G := cycleGraph l) (u := i) (v := j)]
    exact (dist_le (p.copy rfl heq)).trans_eq (by simp [hp])
  have hge : min (j - i).val (i - j).val ≤ (cycleGraph l).dist i j := by
    have hconn : (cycleGraph l).Connected := by
      obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
      exact connected_cycleGraph_add_one
    obtain ⟨p, -, hlen⟩ := hconn.exists_path_of_dist i j
    rcases cycleGraph_walk_sub_le_length p with h | h
    · exact (min_le_left _ _).trans (h.trans_eq hlen)
    · exact (min_le_right _ _).trans (h.trans_eq hlen)
  exact le_antisymm (le_min hle1 hle2) hge

private lemma cycle_swap_forward_walk {V : Type*} [Finite V] {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hCac : G.IsCactus) [NeZero c.length]
    (hl4 : 4 ≤ c.length) (i : Fin c.length) :
    ∀ m : ℕ, 2 + m < c.length →
      ∃ p : (swapEdge G (c.getVert i.val) (c.getVert (i + 1).val)
          (c.getVert (i + 2).val)).Walk
        (c.getVert (i + 2).val) (c.getVert (i + ((2 + m : ℕ) : Fin c.length)).val),
        p.length = m := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨Walk.nil, rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨p, hp⟩ := ih (by omega)
    have hl3 : 3 ≤ c.length := by omega
    let ufn : Fin c.length → V := fun k ↦ c.getVert k.val
    let G' := swapEdge G (ufn i) (ufn (i + 1)) (ufn (i + 2))
    let a : Fin c.length := i + ((2 + m : ℕ) : Fin c.length)
    let b : Fin c.length := i + ((2 + (m + 1) : ℕ) : Fin c.length)
    have hba : b = a + 1 := by
      simp only [a, b]
      push_cast
      ring
    have hadj_G : G.Adj (ufn a) (ufn b) := by
      rw [hba]
      exact (IsCactus.adj_getVert_iff_of_isCycle hCac hc a (a + 1)).mpr
        (TauCeti.cycleGraph_adj_add_one hl3 a)
    have hufn_inj : Function.Injective ufn := fun x y hxy ↦
      (IsCactus.cycleGraphIsoSupport hCac hc).injective
        (Subtype.ext (by simpa [ufn, IsCactus.cycleGraphIsoSupport_apply hCac hc] using hxy))
    have hne1 : a ≠ i := by
      intro heq
      have h0 : ((2 + m : ℕ) : Fin c.length) = 0 := by simpa [a] using heq
      have hval := congrArg Fin.val h0
      rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hval
      omega
    have hne2 : a ≠ i + 1 := by
      intro heq
      have h1 : ((2 + m : ℕ) : Fin c.length) = 1 :=
        add_left_cancel (by simpa [a] using heq : i + ((2 + m : ℕ) : Fin c.length) = i + 1)
      have hval := congrArg Fin.val h1
      have h1_val : (1 : Fin c.length).val = 1 := by
        rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)]
      rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega), h1_val] at hval
      omega
    have hadj_G' : G'.Adj (ufn a) (ufn b) := by
      refine ⟨hadj_G.ne, Or.inl ⟨hadj_G, fun heq ↦ ?_⟩⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hne1 (hufn_inj h1)
      · exact hne2 (hufn_inj h2)
    exact ⟨p.concat hadj_G', by simp [hp]⟩

private lemma cycle_swap_backward_walk {V : Type*} [Finite V] {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hCac : G.IsCactus) [NeZero c.length]
    (hl4 : 4 ≤ c.length) (i : Fin c.length) :
    ∀ m : ℕ, m ≤ c.length - 2 →
      ∃ p : (swapEdge G (c.getVert i.val) (c.getVert (i + 1).val)
          (c.getVert (i + 2).val)).Walk
        (c.getVert i.val) (c.getVert (i - (m : Fin c.length)).val),
        p.length = m := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨(Walk.nil).copy rfl (by simp), by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨p, hp⟩ := ih (by omega)
    have hl3 : 3 ≤ c.length := by omega
    let ufn : Fin c.length → V := fun k ↦ c.getVert k.val
    let G' := swapEdge G (ufn i) (ufn (i + 1)) (ufn (i + 2))
    let a : Fin c.length := i - (m : Fin c.length)
    let b : Fin c.length := i - ((m + 1 : ℕ) : Fin c.length)
    have hab : a = b + 1 := by
      simp only [a, b]
      push_cast
      ring
    have hadj_G : G.Adj (ufn a) (ufn b) := by
      rw [hab]
      exact ((IsCactus.adj_getVert_iff_of_isCycle hCac hc b (b + 1)).mpr
        (TauCeti.cycleGraph_adj_add_one hl3 b)).symm
    have hufn_inj : Function.Injective ufn := fun x y hxy ↦
      (IsCactus.cycleGraphIsoSupport hCac hc).injective
        (Subtype.ext (by simpa [ufn, IsCactus.cycleGraphIsoSupport_apply hCac hc] using hxy))
    have hne_a : a ≠ i + 1 := by
      intro heq
      dsimp only [a] at heq
      have h' : i - (m : Fin c.length) + (m : Fin c.length) =
          i + 1 + (m : Fin c.length) := by
        rw [heq]
      have h'' : i = i + ((m + 1 : ℕ) : Fin c.length) := by
        calc i = i - (m : Fin c.length) + (m : Fin c.length) := by ring
          _ = i + 1 + (m : Fin c.length) := h'
          _ = i + ((m + 1 : ℕ) : Fin c.length) := by push_cast; ring
      have h0 : ((m + 1 : ℕ) : Fin c.length) = 0 := by simpa using h''.symm
      have hval := congrArg Fin.val h0
      rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hval
      omega
    have hne_b : b ≠ i + 1 := by
      intro heq
      dsimp only [b] at heq
      have h' : i - ((m + 1 : ℕ) : Fin c.length) + ((m + 1 : ℕ) : Fin c.length) =
          i + 1 + ((m + 1 : ℕ) : Fin c.length) := by
        rw [heq]
      have h'' : i = i + ((m + 2 : ℕ) : Fin c.length) := by
        calc i = i - ((m + 1 : ℕ) : Fin c.length) + ((m + 1 : ℕ) : Fin c.length) := by ring
          _ = i + 1 + ((m + 1 : ℕ) : Fin c.length) := h'
          _ = i + ((m + 2 : ℕ) : Fin c.length) := by push_cast; ring
      have h0 : ((m + 2 : ℕ) : Fin c.length) = 0 := by simpa using h''.symm
      have hval := congrArg Fin.val h0
      have hm2 : m + 2 < c.length := by omega
      rw [Fin.val_natCast, Nat.mod_eq_of_lt hm2, Fin.val_zero] at hval
      omega
    have hadj_G' : G'.Adj (ufn a) (ufn b) := by
      refine ⟨hadj_G.ne, Or.inl ⟨hadj_G, fun heq ↦ ?_⟩⟩
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne_b (hufn_inj h2)
      · exact hne_a (hufn_inj h1)
    exact ⟨p.concat hadj_G', by simp [hp]⟩

private lemma cycle_swap_dist_le {V : Type*} [Finite V] {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hCac : G.IsCactus) [NeZero c.length]
    (hl4 : 4 ≤ c.length) (i j : Fin c.length) :
    let ufn : Fin c.length → V := fun k ↦ c.getVert k.val
    let G' := swapEdge G (ufn i) (ufn (i + 1)) (ufn (i + 2))
    (G'.dist (ufn i) (ufn j) : ℤ) - (G.dist (ufn i) (ufn j) : ℤ) ≤
      if j = i + 1 then 1
      else if j = i + 2 then -1
      else if 5 < c.length ∧ j = i + 3 then -1
      else 0 := by
  intro ufn G'
  have hl3 : 3 ≤ c.length := hc.three_le_length
  have hufn_inj : Function.Injective ufn := fun x y hxy ↦
    (IsCactus.cycleGraphIsoSupport hCac hc).injective
      (Subtype.ext (by simpa [ufn, IsCactus.cycleGraphIsoSupport_apply hCac hc] using hxy))
  have h01 : G.Adj (ufn i) (ufn (i + 1)) :=
    (IsCactus.adj_getVert_iff_of_isCycle hCac hc i (i + 1)).mpr
      (TauCeti.cycleGraph_adj_add_one hl3 i)
  have h12 : G.Adj (ufn (i + 1)) (ufn (i + 2)) := by
    have hstep : i + 2 = (i + 1) + 1 := by ring
    rw [hstep]
    exact (IsCactus.adj_getVert_iff_of_isCycle hCac hc (i + 1) ((i + 1) + 1)).mpr
      (TauCeti.cycleGraph_adj_add_one hl3 (i + 1))
  have hi_2 : ufn (i + 2) ≠ ufn i := fun heq ↦ by
    have h := hufn_inj heq
    have h0 : (2 : Fin c.length) = 0 := by simpa using h
    have hval := congrArg Fin.val h0
    rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hval
    omega
  have hi1_2 : ufn (i + 2) ≠ ufn (i + 1) := h12.ne'
  have hi2_adj : G'.Adj (ufn i) (ufn (i + 2)) := ⟨hi_2.symm, Or.inr rfl⟩
  have h21_adj : G'.Adj (ufn (i + 2)) (ufn (i + 1)) := by
    refine ⟨hi1_2, Or.inl ⟨h12.symm, fun heq ↦ ?_⟩⟩
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact hi_2 h
    · exact hi1_2 h
  have hG_dist : G.dist (ufn i) (ufn j) = min (j - i).val (i - j).val :=
    (IsCactus.dist_getVert_of_isCycle hCac hc i j).trans (cycleGraph_dist_eq_min hl3 i j)
  let d : ℕ := (j - i).val
  have hd_lt : d < c.length := (j - i).isLt
  have hj_eq : j = i + (d : Fin c.length) := by
    have hcast : (d : Fin c.length) = j - i :=
      Fin.ext (by simp [d])
    rw [hcast]
    ring
  have hij_val : (i - j).val = if d = 0 then 0 else c.length - d := by
    by_cases hd0 : d = 0
    · have h0 : j - i = 0 := Fin.ext hd0
      have hij0 : i - j = 0 := by
        calc i - j = -(j - i) := by ring
          _ = 0 := by rw [h0, neg_zero]
      simp [hd0, hij0]
    · simp only [hd0, ↓reduceIte]
      have hsum : (j - i) + (i - j) = 0 := by ring
      have hne0 : i - j ≠ 0 := fun h ↦ by
        have : j - i = 0 := by
          calc j - i = -(i - j) := by ring
            _ = 0 := by rw [h, neg_zero]
        exact hd0 (congrArg Fin.val this)
      have hpos1 : 0 < d := Nat.pos_of_ne_zero hd0
      have hpos2 : 0 < (i - j).val := Fin.pos_iff_ne_zero.mpr hne0
      have hadd_mod : (d + (i - j).val) % c.length = 0 := by
        rw [← Fin.val_add, hsum, Fin.val_zero]
      have hlt_sum : d + (i - j).val < 2 * c.length := by
        have := (i - j).isLt; omega
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hadd_mod
      have hq1 : q = 1 := by nlinarith
      rw [hq1, mul_one] at hq
      omega
  have hG_d : G.dist (ufn i) (ufn j) = min d (if d = 0 then 0 else c.length - d) := by
    rw [hG_dist, hij_val]
  by_cases hd0 : d = 0
  · have hj0 : j = i := by simp [hj_eq, hd0]
    rw [hj0]
    have h1 : i ≠ i + 1 := fun h ↦ by
      have h0 : (1 : Fin c.length) = 0 := by simpa using h
      have hval := congrArg Fin.val h0
      have h1v : (1 : Fin c.length).val = 1 := by
        rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)]
      rw [h1v, Fin.val_zero] at hval; omega
    have h2 : i ≠ i + 2 := fun h ↦ hi_2 (congrArg ufn h.symm)
    have h3 : (3 : Fin c.length) ≠ 0 := fun h ↦ by
      have hval := congrArg Fin.val h
      rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hval; omega
    simp [h1, h2, h3]
  · have hG_d' : G.dist (ufn i) (ufn j) = min d (c.length - d) := by
      rw [hG_d]
      simp [hd0]
    by_cases hd1 : d = 1
    · have hj1 : j = i + 1 := by simp [hj_eq, hd1]
      rw [hj1]
      simp only [↓reduceIte]
      have hle' : G'.dist (ufn i) (ufn (i + 1)) ≤ 2 :=
        (dist_le (Walk.cons hi2_adj (Walk.cons h21_adj Walk.nil))).trans_eq (by simp)
      have hd_eq : G.dist (ufn i) (ufn (i + 1)) = 1 := dist_eq_one_iff_adj.mpr h01
      omega
    · have hd2_le : 2 ≤ d := by omega
      have hji1 : j ≠ i + 1 := fun h ↦ by
        have h1 : (d : Fin c.length) = 1 := add_left_cancel (hj_eq.symm.trans h)
        have hval := congrArg Fin.val h1
        have h1v : (1 : Fin c.length).val = 1 := by
          rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)]
        rw [Fin.val_natCast, Nat.mod_eq_of_lt hd_lt, h1v] at hval; omega
      simp only [hji1, ↓reduceIte]
      have hfwd : G'.dist (ufn i) (ufn j) ≤ d - 1 := by
        obtain ⟨p, hp⟩ := cycle_swap_forward_walk hc hCac hl4 i (d - 2) (by omega)
        have heq_j : i + ((2 + (d - 2) : ℕ) : Fin c.length) = j := by
          have : 2 + (d - 2) = d := by omega
          rw [this, ← hj_eq]
        have hd := dist_le ((Walk.cons hi2_adj p).copy rfl (congrArg ufn heq_j))
        simp only [Walk.length_copy, Walk.length_cons, hp] at hd
        omega
      have hbwd : G'.dist (ufn i) (ufn j) ≤ c.length - d := by
        obtain ⟨p, hp⟩ := cycle_swap_backward_walk hc hCac hl4 i (c.length - d) (by omega)
        have hneg : ((c.length - d : ℕ) : Fin c.length) = -(d : Fin c.length) := by
          apply eq_neg_of_add_eq_zero_left
          rw [← Nat.cast_add, Nat.sub_add_cancel hd_lt.le]
          exact Fin.ext (by simp)
        have heq_j : i - ((c.length - d : ℕ) : Fin c.length) = j := by
          rw [hj_eq, hneg, sub_neg_eq_add]
        exact (dist_le (p.copy rfl (congrArg ufn heq_j))).trans_eq (by simp [hp])
      by_cases hd2 : d = 2
      · have hj2 : j = i + 2 := by simp [hj_eq, hd2]
        rw [hj2]
        simp only [↓reduceIte]
        rw [hj2] at hG_d' hfwd hbwd
        rw [hG_d', hd2]
        omega
      · have hji2 : j ≠ i + 2 := fun h ↦ by
          have h2 : (d : Fin c.length) = 2 := add_left_cancel (hj_eq.symm.trans h)
          have hval := congrArg Fin.val h2
          rw [Fin.val_natCast, Nat.mod_eq_of_lt hd_lt, Fin.coe_ofNat_eq_mod,
            Nat.mod_eq_of_lt (by omega)] at hval; omega
        simp only [hji2, ↓reduceIte]
        by_cases h5 : 5 < c.length ∧ j = i + 3
        · simp only [h5, and_self, ↓reduceIte]
          have hd3 : d = 3 := by
            have h3 : (d : Fin c.length) = 3 := add_left_cancel (hj_eq.symm.trans h5.2)
            have hval := congrArg Fin.val h3
            rw [Fin.val_natCast, Nat.mod_eq_of_lt hd_lt, Fin.coe_ofNat_eq_mod,
              Nat.mod_eq_of_lt (by omega)] at hval; omega
          rw [h5.2] at hG_d' hfwd hbwd
          rw [hG_d', hd3]
          have : 5 < c.length := h5.1
          omega
        · simp only [h5, ↓reduceIte]
          by_cases hl5 : 5 < c.length
          · have hd_ne3 : d ≠ 3 := fun hd3 ↦ h5 ⟨hl5, by simp [hj_eq, hd3]⟩
            have hd4 : 4 ≤ d := by omega
            rw [hG_d']
            omega
          · have hl_cases : c.length = 4 ∨ c.length = 5 := by omega
            rcases hl_cases with hl4' | hl5'
            · have hd3 : d = 3 := by omega
              rw [hG_d', hd3, hl4']; omega
            · have hd34 : d = 3 ∨ d = 4 := by omega
              rcases hd34 with hd3 | hd4
              · rw [hG_d', hd3, hl5']; omega
              · rw [hG_d', hd4, hl5']; omega

/-- Linear branch-component size inequality obtained when vertex `c.getVert i` swaps its cycle
edge `s(u_i, u_{i+1})` for the chord `s(u_i, u_{i+2})` on a simple cycle `c` of length at least `4`
in a cactus sum basic equilibrium `G`. -/
theorem cycle_swap_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsSumBasicEquilibrium G) (hCac : G.IsCactus) {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) [NeZero c.length] (hl4 : 4 ≤ c.length) (i : Fin c.length) :
    let H : Set V := {z : V | z ∈ c.support}
    let Wsize : Fin c.length → ℤ := fun k ↦ ((branchComponent G H (c.getVert k.val)).ncard : ℤ)
    (0 : ℤ) ≤
      Wsize (i + 1) - Wsize (i + 2) - (if 5 < c.length then Wsize (i + 3) else 0) := by
  classical
  intro H Wsize
  have hl3 : 3 ≤ c.length := hc.three_le_length
  have hH : G.IsBlock H := IsCactus.isBlock_support_of_isCycle hCac hc
  have hnb := IsBlock.hasNoExternalBypass hH
  let ufn : Fin c.length → V := fun k ↦ c.getVert k.val
  have hufn_mem (k : Fin c.length) : ufn k ∈ H := c.getVert_mem_support k.val
  have hufn_inj : Function.Injective ufn := fun x y hxy ↦
    (IsCactus.cycleGraphIsoSupport hCac hc).injective
      (Subtype.ext (by simpa [ufn, IsCactus.cycleGraphIsoSupport_apply hCac hc] using hxy))
  have hufn_surj : ∀ z ∈ H, ∃ k : Fin c.length, ufn k = z := fun z hz ↦ by
    refine ⟨(IsCactus.cycleGraphIsoSupport hCac hc).symm ⟨z, hz⟩, ?_⟩
    have h := congrArg Subtype.val
      ((IsCactus.cycleGraphIsoSupport hCac hc).apply_symm_apply ⟨z, hz⟩)
    rw [IsCactus.cycleGraphIsoSupport_apply hCac hc] at h
    exact h
  have h01 : G.Adj (ufn i) (ufn (i + 1)) :=
    (IsCactus.adj_getVert_iff_of_isCycle hCac hc i (i + 1)).mpr
      (TauCeti.cycleGraph_adj_add_one hl3 i)
  have h12 : G.Adj (ufn (i + 1)) (ufn (i + 2)) := by
    have hstep : i + 2 = (i + 1) + 1 := by ring
    rw [hstep]
    exact (IsCactus.adj_getVert_iff_of_isCycle hCac hc (i + 1) ((i + 1) + 1)).mpr
      (TauCeti.cycleGraph_adj_add_one hl3 (i + 1))
  have hi_2 : ufn (i + 2) ≠ ufn i := fun heq ↦ by
    have h := hufn_inj heq
    have h0 : (2 : Fin c.length) = 0 := by simpa using h
    have hval := congrArg Fin.val h0
    rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hval
    omega
  have hi1_2 : ufn (i + 2) ≠ ufn (i + 1) := h12.ne'
  let G' := swapEdge G (ufn i) (ufn (i + 1)) (ufn (i + 2))
  have hconn' : G'.Connected := connected_swapEdge_of_adj_of_ne hG.connected h12 hi_2
  have hbranch_surv (j : Fin c.length) (z : V) (hz : z ∈ branchComponent G H (ufn j)) :
      G'.dist (ufn j) z ≤ G.dist (ufn j) z := by
    obtain ⟨q, -, hq_len⟩ := (connected_induce_branchComponent G H (ufn j)).exists_path_of_dist
      ⟨ufn j, self_mem_branchComponent G H (ufn j)⟩ ⟨z, hz⟩
    let q' : G.Walk (ufn j) z :=
      q.map (Embedding.induce (branchComponent G H (ufn j))).toHom
    have hq'_len : q'.length = G.dist (ufn j) z := by
      change (q.map (Embedding.induce _).toHom).length = G.dist (ufn j) z
      rw [Walk.length_map, hq_len, hnb.dist_induce_branchComponent (hufn_mem j)]
    have hq'_avoid : s(ufn i, ufn (i + 1)) ∉ q'.edges := by
      intro hmem
      have hf := q'.fst_mem_support_of_mem_edges hmem
      have hs := q'.snd_mem_support_of_mem_edges hmem
      have hmem_fn (x : V) (hx : x ∈ q'.support) : x ∈ branchComponent G H (ufn j) := by
        change x ∈ (q.map (Embedding.induce _).toHom).support at hx
        rw [Walk.support_map, List.mem_map] at hx
        obtain ⟨y, _, rfl⟩ := hx
        exact y.2
      have hi_eq :=
        mem_of_mem_branchComponent_of_mem (hufn_mem j) (hmem_fn _ hf) (hufn_mem i)
      have hi1_eq :=
        mem_of_mem_branchComponent_of_mem (hufn_mem j) (hmem_fn _ hs) (hufn_mem (i + 1))
      exact h01.ne (hi_eq.trans hi1_eq.symm)
    exact (dist_le (walkToSwapEdge q' hq'_avoid)).trans_eq
      ((length_walkToSwapEdge q' hq'_avoid).trans hq'_len)
  have hswap := hG.sum_dist_le_swapEdge h01 hi_2 hi1_2 hconn'
  let B : Fin c.length → Finset V :=
    fun j ↦ Finset.univ.filter (· ∈ branchComponent G H (ufn j))
  have hB_disj : PairwiseDisjoint (Finset.univ : Finset (Fin c.length)) B :=
    fun j₁ _ j₂ _ hj ↦ by
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hdisj := hnb.disjoint_branchComponent
        (hufn_mem j₁) (hufn_mem j₂) (fun h ↦ hj (hufn_inj h))
      exact Set.disjoint_left.mp hdisj
        (Finset.mem_filter.mp hz1).2 (Finset.mem_filter.mp hz2).2
  have hB_univ : (Finset.univ : Finset (Fin c.length)).biUnion B = Finset.univ := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨u', hu', hzu'⟩ := exists_mem_branchComponent_of_connected hG.connected hH.nonempty z
    obtain ⟨j, hj⟩ := hufn_surj u' hu'
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj ▸ hzu'⟩⟩
  have hB_card (j : Fin c.length) : ((B j).card : ℤ) = Wsize j := by
    dsimp only [Wsize, ufn]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1; ext x; simp [B, ufn]
  have hpart_le :
      ∑ z : V, ((G'.dist (ufn i) z : ℤ) - (G.dist (ufn i) z : ℤ)) ≤
        ∑ j : Fin c.length, Wsize j *
          (if j = i + 1 then 1
           else if j = i + 2 then -1
           else if 5 < c.length ∧ j = i + 3 then -1
           else 0) := by
    calc ∑ z : V, ((G'.dist (ufn i) z : ℤ) - (G.dist (ufn i) z : ℤ))
        = ∑ j : Fin c.length, ∑ z ∈ B j,
            ((G'.dist (ufn i) z : ℤ) - (G.dist (ufn i) z : ℤ)) := by
          conv_lhs => rw [← hB_univ, Finset.sum_biUnion hB_disj]
      _ ≤ ∑ j : Fin c.length, ∑ _ ∈ B j,
            (if j = i + 1 then (1 : ℤ)
             else if j = i + 2 then -1
             else if 5 < c.length ∧ j = i + 3 then -1
             else 0) := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun z hz ↦ ?_
          have hz_mem : z ∈ branchComponent G H (ufn j) := (Finset.mem_filter.mp hz).2
          have htri : G'.dist (ufn i) z ≤ G'.dist (ufn i) (ufn j) + G'.dist (ufn j) z :=
            hconn'.dist_triangle
          have hsurv := hbranch_surv j z hz_mem
          have hadd := hnb.dist_eq_add_of_mem hG.connected (hufn_mem j)
            hz_mem (hufn_mem i)
          rw [SimpleGraph.dist_comm (G := G) (u := z) (v := ufn i),
            SimpleGraph.dist_comm (G := G) (u := z) (v := ufn j),
            SimpleGraph.dist_comm (G := G) (u := ufn j) (v := ufn i)] at hadd
          have hdj := cycle_swap_dist_le hc hCac hl4 i j
          change (G'.dist (ufn i) (ufn j) : ℤ) - (G.dist (ufn i) (ufn j) : ℤ) ≤ _ at hdj
          omega
      _ = ∑ j : Fin c.length, Wsize j *
            (if j = i + 1 then 1
             else if j = i + 2 then -1
             else if 5 < c.length ∧ j = i + 3 then -1
             else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul, hB_card j]
  have hsum_eval :
      (∑ j : Fin c.length, Wsize j *
          (if j = i + 1 then (1 : ℤ)
           else if j = i + 2 then -1
           else if 5 < c.length ∧ j = i + 3 then -1
           else 0)) =
        Wsize (i + 1) - Wsize (i + 2) - (if 5 < c.length then Wsize (i + 3) else 0) := by
    have hne12 : i + 1 ≠ i + 2 := fun h ↦ by
      have h12' : (1 : Fin c.length) = 2 := add_left_cancel h
      have hval := congrArg Fin.val h12'
      rw [Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hval
      omega
    by_cases hl5 : 5 < c.length
    · have hne13 : i + 1 ≠ i + 3 := fun h ↦ by
        have h13 : (1 : Fin c.length) = 3 := add_left_cancel h
        have hval := congrArg Fin.val h13
        rw [Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hval
        omega
      have hne23 : i + 2 ≠ i + 3 := fun h ↦ by
        have h23 : (2 : Fin c.length) = 3 := add_left_cancel h
        have hval := congrArg Fin.val h23
        rw [Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hval
        omega
      have hcongr : ∀ j ∈ (Finset.univ : Finset (Fin c.length)),
          Wsize j * (if j = i + 1 then (1 : ℤ)
            else if j = i + 2 then -1
            else if 5 < c.length ∧ j = i + 3 then -1
            else 0) =
            (if j = i + 1 then Wsize j else 0) -
            (if j = i + 2 then Wsize j else 0) -
            (if j = i + 3 then Wsize j else 0) := fun j _ ↦ by
        by_cases hj1 : j = i + 1
        · subst hj1; simp [hne12, hne13]
        · by_cases hj2 : j = i + 2
          · subst hj2; simp [hne12.symm, hne23]
          · by_cases hj3 : j = i + 3
            · subst hj3; simp [hl5, hne13.symm, hne23.symm]
            · simp [hj1, hj2, hj3, hl5]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp [hl5]
    · have hcongr : ∀ j ∈ (Finset.univ : Finset (Fin c.length)),
          Wsize j * (if j = i + 1 then (1 : ℤ)
            else if j = i + 2 then -1
            else if 5 < c.length ∧ j = i + 3 then -1
            else 0) =
            (if j = i + 1 then Wsize j else 0) -
            (if j = i + 2 then Wsize j else 0) := fun j _ ↦ by
        by_cases hj1 : j = i + 1
        · subst hj1; simp [hne12]
        · by_cases hj2 : j = i + 2
          · subst hj2; simp [hne12.symm]
          · simp [hj1, hj2, hl5]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp [hl5]
  have hdiff_nn : 0 ≤ ∑ z : V, ((G'.dist (ufn i) z : ℤ) - (G.dist (ufn i) z : ℤ)) := by
    rw [Finset.sum_sub_distrib]
    dsimp only [G'] at hswap ⊢
    omega
  linarith

end CycleMetric

end Papers.arxiv_2304_12795
