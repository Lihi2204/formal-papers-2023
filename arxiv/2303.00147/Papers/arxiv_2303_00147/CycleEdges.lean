module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.PolygonGeometry
public import Papers.arxiv_2303_00147.CrossingFreeDefs

import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith

/-!
# Undirected Edge Sets of Cyclic Vertex Lists

Defines the undirected edge finset `cycleEdges l` of a cyclic vertex list `l` (of length `≥ 3`),
proves invariance under cyclic rotation and reversal, proves that `cycleEdges` uniquely determines
a `Nodup` cycle up to rotation and reversal, and proves that every simple polygon sequence on `S`
yields a crossing-free graph in `crossingFreeGraphs S`.

## Main definitions

* `cycleEdges`: undirected edge finset of a cyclic vertex list.

## Main results

* `isRotated_or_reverse_of_cycleEdges_eq`: two `Nodup` cycles of length `≥ 3` with identical
  undirected edge sets are cyclic rotations of each other or of each other's reversal.
* `cycleEdges_mem_crossingFreeGraphs`: every simple polygon sequence on `S` defines a
  crossing-free graph on `S`.
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-- The undirected edge finset of a cyclic vertex list `l` (of length `≥ 3`). -/
def cycleEdges {α : Type*} [DecidableEq α] (l : List α) : Finset (Sym2 α) :=
  if h : 3 ≤ l.length then
    (Finset.range l.length).image fun i ↦
      if hi : i < l.length then
        s(l[i]'hi, l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)))
      else s(l[0]'(by omega), l[0]'(by omega))
  else ∅

/-- Membership characterization for `cycleEdges l` when `3 ≤ l.length`. -/
theorem mem_cycleEdges_iff {α : Type*} [DecidableEq α] {l : List α} (hl : 3 ≤ l.length)
    {e : Sym2 α} :
    e ∈ cycleEdges l ↔
      ∃ (i : ℕ) (hi : i < l.length),
        e = s(l[i]'hi, l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) := by
  unfold cycleEdges
  simp only [hl, ↓reduceDIte, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, heq⟩
    simp only [hi, ↓reduceDIte] at heq
    exact ⟨i, hi, heq.symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by simp only [hi, ↓reduceDIte]⟩

/-- Endpoint membership characterization for `cycleEdges l` when `3 ≤ l.length`. -/
theorem mem_cycleEdges_getElem_iff {α : Type*} [DecidableEq α] {l : List α} (hl : 3 ≤ l.length)
    {x y : α} :
    s(x, y) ∈ cycleEdges l ↔
      ∃ (i : ℕ) (hi : i < l.length),
        (l[i]'hi = x ∧ l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) = y) ∨
        (l[i]'hi = y ∧ l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) = x) := by
  rw [mem_cycleEdges_iff hl]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, heq⟩
    exact ⟨i, hi, by rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  · rintro ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨i, hi, rfl⟩
    · exact ⟨i, hi, Sym2.eq_swap⟩

/-- Both endpoints of an edge in `cycleEdges l` belong to `l`. -/
theorem mem_of_mem_cycleEdges {α : Type*} [DecidableEq α] {l : List α} {x y : α}
    (h : s(x, y) ∈ cycleEdges l) : x ∈ l ∧ y ∈ l := by
  by_cases hl : 3 ≤ l.length
  · obtain ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (mem_cycleEdges_getElem_iff hl).mp h
    · exact ⟨List.getElem_mem hi, List.getElem_mem _⟩
    · exact ⟨List.getElem_mem _, List.getElem_mem hi⟩
  · unfold cycleEdges at h; simp [hl] at h

/-- `cycleEdges` is invariant under cyclic rotation. -/
theorem cycleEdges_rotate {α : Type*} [DecidableEq α] (l : List α) (k : ℕ) :
    cycleEdges (l.rotate k) = cycleEdges l := by
  by_cases hl : 3 ≤ l.length
  · have hlr : 3 ≤ (l.rotate k).length := by rw [List.length_rotate]; exact hl
    ext e
    rw [mem_cycleEdges_iff hlr, mem_cycleEdges_iff hl]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [List.length_rotate] at hi
      have hpos : 0 < l.length := by omega
      let j := (i + k) % l.length
      refine ⟨j, Nat.mod_lt _ hpos, ?_⟩
      simp only [List.length_rotate, List.getElem_rotate]
      have h1 : ((i + 1) % l.length + k) % l.length = (j + 1) % l.length := by
        dsimp only [j]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      exact congrArg₂ (fun x y ↦ s(x, y)) rfl (by congr 1)
    · rintro ⟨j, hj, rfl⟩
      have hpos : 0 < l.length := by omega
      let i := (j + (l.length - k % l.length)) % l.length
      refine ⟨i, by rw [List.length_rotate]; exact Nat.mod_lt _ hpos, ?_⟩
      simp only [List.length_rotate, List.getElem_rotate]
      have hi1 : (i + k) % l.length = j := by
        dsimp only [i]
        have hklt : k % l.length < l.length := Nat.mod_lt _ hpos
        calc ((j + (l.length - k % l.length)) % l.length + k) % l.length
            = (j + (l.length - k % l.length) + k % l.length) % l.length := by
                rw [Nat.add_mod, Nat.mod_mod]
                conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
          _ = (j + l.length) % l.length := by congr 1; omega
          _ = j % l.length := Nat.add_mod_right j l.length
          _ = j := Nat.mod_eq_of_lt hj
      have hi2 : ((i + 1) % l.length + k) % l.length = (j + 1) % l.length := by
        calc ((i + 1) % l.length + k) % l.length
            = ((i + k) % l.length + 1) % l.length := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                congr 1; omega
          _ = (j + 1) % l.length := by rw [hi1]
      exact congrArg₂ (fun x y ↦ s(x, y)) (by congr 1; exact hi1.symm) (by congr 1; exact hi2.symm)
  · unfold cycleEdges; simp [hl]

/-- `cycleEdges` is invariant under `List.IsRotated`. -/
theorem cycleEdges_of_isRotated {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (h : l₁.IsRotated l₂) : cycleEdges l₁ = cycleEdges l₂ := by
  obtain ⟨k, rfl⟩ := h
  exact (cycleEdges_rotate l₁ k).symm

/-- `cycleEdges` is invariant under list reversal. -/
theorem cycleEdges_reverse {α : Type*} [DecidableEq α] (l : List α) :
    cycleEdges l.reverse = cycleEdges l := by
  by_cases hl : 3 ≤ l.length
  · have hlr : 3 ≤ l.reverse.length := by rw [List.length_reverse]; exact hl
    ext e
    rw [mem_cycleEdges_iff hlr, mem_cycleEdges_iff hl]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [List.length_reverse] at hi
      simp only [List.length_reverse, List.getElem_reverse]
      by_cases hlast : i + 1 = l.length
      · refine ⟨l.length - 1, by omega, ?_⟩
        rw [Sym2.eq_swap]
        have hmod1 : (i + 1) % l.length = 0 := by rw [hlast, Nat.mod_self]
        have hmod2 : (l.length - 1 + 1) % l.length = 0 := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        exact congrArg₂ (fun x y ↦ s(x, y)) (by congr 1; omega) (by congr 1; omega)
      · refine ⟨l.length - 2 - i, by omega, ?_⟩
        rw [Sym2.eq_swap]
        have hmod1 : (i + 1) % l.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        have hmod2 : (l.length - 2 - i + 1) % l.length = l.length - 1 - i :=
          (Nat.mod_eq_of_lt (by omega)).trans (by omega)
        exact congrArg₂ (fun x y ↦ s(x, y)) (by congr 1; omega) (by congr 1; omega)
    · rintro ⟨i, hi, rfl⟩
      by_cases hlast : i + 1 = l.length
      · refine ⟨l.length - 1, by rw [List.length_reverse]; omega, ?_⟩
        simp only [List.length_reverse, List.getElem_reverse]
        rw [Sym2.eq_swap]
        have hmod1 : (l.length - 1 + 1) % l.length = 0 := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        have hmod2 : (i + 1) % l.length = 0 := by rw [hlast, Nat.mod_self]
        exact congrArg₂ (fun x y ↦ s(x, y)) (by congr 1; omega) (by congr 1; omega)
      · refine ⟨l.length - 2 - i, by rw [List.length_reverse]; omega, ?_⟩
        simp only [List.length_reverse, List.getElem_reverse]
        rw [Sym2.eq_swap]
        have hmod1 : (l.length - 2 - i + 1) % l.length = l.length - 1 - i :=
          (Nat.mod_eq_of_lt (by omega)).trans (by omega)
        have hmod2 : (i + 1) % l.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        exact congrArg₂ (fun x y ↦ s(x, y)) (by congr 1; omega) (by congr 1; omega)
  · unfold cycleEdges; simp [hl]

/-- Every vertex of a `Nodup` cycle of length `≥ 3` has exactly two neighbors in `cycleEdges l`:
its predecessor and successor along the cycle. -/
theorem mem_cycleEdges_neighbors_iff {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) (hl : 3 ≤ l.length) {k : ℕ} (hk : k < l.length) {z : α} :
    s(l[k]'hk, z) ∈ cycleEdges l ↔
      z = l[(k + 1) % l.length]'(Nat.mod_lt _ (by omega)) ∨
      z = l[(k + l.length - 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  rw [mem_cycleEdges_getElem_iff hl]
  constructor
  · rintro ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hik : i = k := (List.Nodup.getElem_inj_iff hnd).mp h1
      subst hik; exact Or.inl h2.symm
    · have hik : (i + 1) % l.length = k := (List.Nodup.getElem_inj_iff hnd).mp h2
      right
      rw [← h1]; congr 1
      have : i = (k + l.length - 1) % l.length := by
        by_cases hi1 : i + 1 = l.length
        · have hk0 : k = 0 := by rw [← hik, hi1, Nat.mod_self]
          subst hk0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · have hk' : k = i + 1 := by rw [← hik, Nat.mod_eq_of_lt (by omega)]
          subst hk'; rw [show i + 1 + l.length - 1 = i + l.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      exact this
  · rintro (rfl | rfl)
    · exact ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩
    · refine ⟨(k + l.length - 1) % l.length, Nat.mod_lt _ (by omega), Or.inr ⟨rfl, ?_⟩⟩
      congr 1
      by_cases hk0 : k = 0
      · subst hk0
        have h1 : (0 + l.length - 1) % l.length = l.length - 1 := by
          rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
      · have h1 : (k + l.length - 1) % l.length = k - 1 := by
          rw [show k + l.length - 1 = (k - 1) + l.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hk]

/-- Two `Nodup` cycles of length `≥ 3` with the same undirected `cycleEdges` are cyclic rotations
of each other or of each other's reversal. -/
theorem isRotated_or_reverse_of_cycleEdges_eq {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup) (hl₁ : 3 ≤ l₁.length) (hl₂ : 3 ≤ l₂.length)
    (heq : cycleEdges l₁ = cycleEdges l₂) : l₁.IsRotated l₂ ∨ l₁.IsRotated l₂.reverse := by
  have heq_of_first_two : ∀ {a b : List α}, a.Nodup → b.Nodup → (ha : 3 ≤ a.length) →
      (hb : 3 ≤ b.length) → cycleEdges a = cycleEdges b →
      a[0]'(by omega) = b[0]'(by omega) → a[1]'(by omega) = b[1]'(by omega) → a = b := by
    intro a b hnda hndb ha hb hedge h0 h1
    have hstep : ∀ (k : ℕ), (hka : k < a.length) → (hkb : k < b.length) → a[k]'hka = b[k]'hkb := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
          intro hka hkb
          match k with
          | 0 => exact h0
          | 1 => exact h1
          | m + 2 =>
              have hp1 := ih (m + 1) (by omega) (by omega) (by omega)
              have hp0 := ih m (by omega) (by omega) (by omega)
              have hm_edge : s(b[m + 1]'(by omega), a[m + 2]'hka) ∈ cycleEdges b := by
                rw [← hp1, ← hedge, mem_cycleEdges_neighbors_iff hnda ha (by omega)]
                left; congr 1; exact (Nat.mod_eq_of_lt hka).symm
              rw [mem_cycleEdges_neighbors_iff hndb hb (by omega)] at hm_edge
              rcases hm_edge with hnext | hprev
              · rw [hnext]; congr 1; exact Nat.mod_eq_of_lt hkb
              · exfalso
                have hprev_eq : b[(m + 1 + b.length - 1) % b.length]'(Nat.mod_lt _ (by omega)) =
                    b[m]'(by omega) := by
                  congr 1; rw [show m + 1 + b.length - 1 = m + b.length by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                have ha_eq : a[m + 2]'hka = a[m]'(by omega) :=
                  hprev.trans (hprev_eq.trans hp0.symm)
                have := (List.Nodup.getElem_inj_iff hnda).mp ha_eq; omega
    have hlen : a.length = b.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlast := hstep (a.length - 1) (by omega) (by omega)
        have hprev := hstep (a.length - 2) (by omega) (by omega)
        have hclose : s(b[a.length - 1]'(by omega), b[0]'(by omega)) ∈ cycleEdges b := by
          rw [← hlast, ← h0, ← hedge, mem_cycleEdges_neighbors_iff hnda ha (by omega)]
          left; congr 1; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        rw [mem_cycleEdges_neighbors_iff hndb hb (by omega)] at hclose
        rcases hclose with hnext | hprev'
        · have hidx : (a.length - 1 + 1) % b.length = a.length := by
            rw [Nat.sub_add_cancel (by omega)]; exact Nat.mod_eq_of_lt hlt
          have hb0 : b[0]'(by omega) = b[a.length]'hlt := by rw [hnext]; congr 1
          have := (List.Nodup.getElem_inj_iff hndb).mp hb0; omega
        · have hidx : (a.length - 1 + b.length - 1) % b.length = a.length - 2 := by
            rw [show a.length - 1 + b.length - 1 = (a.length - 2) + b.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hb0 : b[0]'(by omega) = b[a.length - 2]'(by omega) := by rw [hprev']; congr 1
          have := (List.Nodup.getElem_inj_iff hndb).mp hb0; omega
      · have hlast := hstep (b.length - 1) (by omega) (by omega)
        have hclose : s(a[b.length - 1]'(by omega), a[0]'(by omega)) ∈ cycleEdges a := by
          rw [hlast, h0, hedge, mem_cycleEdges_neighbors_iff hndb hb (by omega)]
          left; congr 1; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        rw [mem_cycleEdges_neighbors_iff hnda ha (by omega)] at hclose
        rcases hclose with hnext | hprev'
        · have hidx : (b.length - 1 + 1) % a.length = b.length := by
            rw [Nat.sub_add_cancel (by omega)]; exact Nat.mod_eq_of_lt hgt
          have ha0 : a[0]'(by omega) = a[b.length]'hgt := by rw [hnext]; congr 1
          have := (List.Nodup.getElem_inj_iff hnda).mp ha0; omega
        · have hidx : (b.length - 1 + a.length - 1) % a.length = b.length - 2 := by
            rw [show b.length - 1 + a.length - 1 = (b.length - 2) + a.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have ha0 : a[0]'(by omega) = a[b.length - 2]'(by omega) := by rw [hprev']; congr 1
          have := (List.Nodup.getElem_inj_iff hnda).mp ha0; omega
    exact List.ext_getElem hlen fun i hi₁ hi₂ ↦ hstep i hi₁ hi₂
  have hl10_mem : l₁[0]'(by omega) ∈ l₂ := by
    have h01 : s(l₁[0]'(by omega), l₁[1]'(by omega)) ∈ cycleEdges l₂ := by
      rw [← heq, mem_cycleEdges_neighbors_iff hnd₁ hl₁ (by omega)]
      left; congr 1; exact (Nat.mod_eq_of_lt (by omega)).symm
    exact (mem_of_mem_cycleEdges h01).1
  obtain ⟨r, hr, hr_eq⟩ := List.getElem_of_mem hl10_mem
  let b := l₂.rotate r
  have hb_rot : l₂.IsRotated b := ⟨r, rfl⟩
  have hb_nd : b.Nodup := (List.nodup_rotate).mpr hnd₂
  have hb_len : 3 ≤ b.length := by simp [b, hl₂]
  have hb_edges : cycleEdges l₁ = cycleEdges b := heq.trans (cycleEdges_rotate l₂ r).symm
  have hb0 : l₁[0]'(by omega) = b[0]'(by omega) := by
    simp only [b, List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hr]; exact hr_eq.symm
  have hnb1 : s(b[0]'(by omega), l₁[1]'(by omega)) ∈ cycleEdges b := by
    rw [← hb0, ← hb_edges, mem_cycleEdges_neighbors_iff hnd₁ hl₁ (by omega)]
    left; congr 1; exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [mem_cycleEdges_neighbors_iff hb_nd hb_len (by omega)] at hnb1
  rcases hnb1 with hfwd | hbwd
  · left
    have hb1 : l₁[1]'(by omega) = b[1]'(by omega) := by
      rw [hfwd]; congr 1; exact Nat.mod_eq_of_lt (by omega)
    have heq_b : l₁ = b := heq_of_first_two hnd₁ hb_nd hl₁ hb_len hb_edges hb0 hb1
    rw [heq_b]; exact hb_rot.symm
  · right
    let c := b.reverse.rotate (b.length - 1)
    have hc_rot : b.reverse.IsRotated c := ⟨b.length - 1, rfl⟩
    have hc_nd : c.Nodup := List.nodup_rotate.mpr (List.nodup_reverse.mpr hb_nd)
    have hc_len : 3 ≤ c.length := by simp [c, hb_len]
    have hc_edges : cycleEdges l₁ = cycleEdges c :=
      hb_edges.trans ((cycleEdges_reverse b).symm.trans (cycleEdges_rotate b.reverse _).symm)
    have hc0 : l₁[0]'(by omega) = c[0]'(by omega) := by
      rw [hb0]; simp only [c, List.getElem_rotate, List.length_reverse, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega : b.length - 1 < b.length), List.getElem_reverse]
      congr 1; omega
    have hc1 : l₁[1]'(by omega) = c[1]'(by omega) := by
      rw [hbwd]; simp only [c, List.getElem_rotate, List.length_reverse,
        show (1 + (b.length - 1)) % b.length = 0 by
          rw [show 1 + (b.length - 1) = b.length by omega, Nat.mod_self],
        List.getElem_reverse, Nat.sub_zero]
      congr 1
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    have heq_c : l₁ = c := heq_of_first_two hnd₁ hc_nd hl₁ hc_len hc_edges hc0 hc1
    have hrot_rev : l₂.reverse.IsRotated b.reverse := List.isRotated_reverse_iff.mpr hb_rot
    rw [heq_c]; exact (hrot_rev.trans hc_rot).symm

/-- Every simple polygon sequence `l` in `S` has `cycleEdges l ∈ crossingFreeGraphs S`. -/
theorem cycleEdges_mem_crossingFreeGraphs {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} (hl : IsSimplePolygonSeq S l) :
    cycleEdges l ∈ crossingFreeGraphs S := by
  have hlist := hl.toSimplePolygonList
  rcases isSimplePolygonSeq_iff.mp hl with ⟨hlen, hnd, hmem, _, hopen⟩
  have : NeZero l.length := ⟨by omega⟩
  rw [mem_crossingFreeGraphs_iff, isCrossingFreeGraph_iff]
  refine ⟨fun e he ↦ ?_, fun u v huv ↦ ?_, fun u₁ v₁ u₂ v₂ h1 h2 hne ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := (mem_cycleEdges_iff hlen).mp he
    refine mem_allPairs_iff.mpr ⟨hmem _ (List.getElem_mem hi), hmem _ (List.getElem_mem _),
      fun hEq ↦ ?_⟩
    have hmod := (List.Nodup.getElem_inj_iff hnd).mp hEq
    by_cases hlast : i + 1 = l.length
    · rw [hlast, Nat.mod_self] at hmod; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · obtain ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (mem_cycleEdges_getElem_iff hlen).mp huv
    · have ho := hopen ⟨i, hi⟩
      rw [polyOfList_apply, polyOfList_apply] at ho
      convert ho using 3
      exact (finRotate_val_eq ⟨i, hi⟩).symm
    · rw [openSegment_symm]
      have ho := hopen ⟨i, hi⟩
      rw [polyOfList_apply, polyOfList_apply] at ho
      convert ho using 3
      exact (finRotate_val_eq ⟨i, hi⟩).symm
  · obtain ⟨i, hi, h1'⟩ := (mem_cycleEdges_getElem_iff hlen).mp h1
    obtain ⟨j, hj, h2'⟩ := (mem_cycleEdges_getElem_iff hlen).mp h2
    have hij : (⟨i, hi⟩ : Fin l.length) ≠ ⟨j, hj⟩ := by
      intro hEq
      have hij' : i = j := congrArg Fin.val hEq
      subst hij'
      rcases h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2' with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hne (by rw [ha, hb])
      · exact hne (by rw [← ha, ← hb, Sym2.eq_swap])
      · exact hne (by rw [← ha, ← hb, Sym2.eq_swap])
      · exact hne (by rw [ha, hb])
    have hnc_edge := hlist.segmentsNoncrossing hij
    have hp1 : polyOfList l ⟨i, hi⟩ = l[i]'hi := polyOfList_apply l ⟨i, hi⟩
    have hp2 : polyOfList l (finRotate l.length ⟨i, hi⟩) =
        l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
      rw [polyOfList_apply]; congr 1; exact finRotate_val_eq ⟨i, hi⟩
    have hq1 : polyOfList l ⟨j, hj⟩ = l[j]'hj := polyOfList_apply l ⟨j, hj⟩
    have hq2 : polyOfList l (finRotate l.length ⟨j, hj⟩) =
        l[(j + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
      rw [polyOfList_apply]; congr 1; exact finRotate_val_eq ⟨j, hj⟩
    rw [hp1, hp2, hq1, hq2] at hnc_edge
    rcases h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnc_edge
    · exact hnc_edge.swap_right
    · exact hnc_edge.swap_left
    · exact hnc_edge.swap_left.swap_right

end Papers.arxiv_2303_00147
