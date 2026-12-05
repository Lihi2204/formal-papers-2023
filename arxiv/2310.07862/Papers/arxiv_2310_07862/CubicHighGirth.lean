module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Zihan Tan, "An
   $\tilde\Omega\big(\sqrt{\log |T|}\big)$ Lower Bound for Steiner Point Removal",
   arXiv:2310.07862, https://arxiv.org/abs/2310.07862. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Girth

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Connected Cubic High-Girth Bipartite Graphs (`arXiv:2310.07862`, Section 3)

This module gives a self-contained proof of the Erdős–Sachs existence theorem for connected
`3`-regular bipartite simple graphs of prescribed girth `g ≥ 3` on `2 * n` vertices whenever
`g ≤ n` and `3 * 2 ^ (g - 1) ≤ n`, used to instantiate the high-girth `3`-regular base graph `G'`
in Section 3 of `main.tex` (line 249–250).

## Main result

* `exists_connected_cubic_le_egirth`: for every `g ≥ 3` and `n` with `g ≤ n` and
  `3 * 2 ^ (g - 1) ≤ n`, there exists a connected `3`-regular simple graph on `Fin (2 * n)` with
  extended girth at least `g`.
-/

public section

namespace Papers.arxiv_2310_07862

open SimpleGraph

section HelperDefs

/-- A graph on `Fin n ⊕ Fin n` is left-right bipartite if all edges join `.inl` to `.inr`. -/
private def IsLRBipartite {n : ℕ} (H : SimpleGraph (Fin n ⊕ Fin n)) : Prop :=
  ∀ x y : Fin n ⊕ Fin n, H.Adj x y →
    (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)

private lemma isLRBipartite_inl_inl {n : ℕ} {H : SimpleGraph (Fin n ⊕ Fin n)}
    (hb : IsLRBipartite H) (a b : Fin n) : ¬ H.Adj (.inl a) (.inl b) := by
  intro h
  rcases hb _ _ h with ⟨_, h2⟩ | ⟨h1, _⟩
  · simp at h2
  · simp at h1

private lemma isLRBipartite_inr_inr {n : ℕ} {H : SimpleGraph (Fin n ⊕ Fin n)}
    (hb : IsLRBipartite H) (a b : Fin n) : ¬ H.Adj (.inr a) (.inr b) := by
  intro h
  rcases hb _ _ h with ⟨h1, _⟩ | ⟨_, h2⟩
  · simp at h1
  · simp at h2

/-- The bipartite `2n`-cycle on `Fin n ⊕ Fin n`, joining `.inl i` to `.inr i` and
`.inr ((i + 1) mod n)`. -/
private def evenCycleGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj x y :=
    match x, y with
    | .inl i, .inr j => j.val = i.val ∨ j.val = (i.val + 1) % n
    | .inr j, .inl i => j.val = i.val ∨ j.val = (i.val + 1) % n
    | _, _ => False
  symm := ⟨by
    rintro (i | j) (i' | j') h
    · exact h.elim
    · exact h
    · exact h
    · exact h.elim⟩
  loopless := ⟨by rintro (i | j) h <;> exact h⟩

private lemma evenCycleGraph_isLRBipartite (n : ℕ) : IsLRBipartite (evenCycleGraph n) := by
  rintro (i | j) (i' | j') h
  · exact h.elim
  · left; simp
  · right; simp
  · exact h.elim

private lemma evenCycleGraph_connected {n : ℕ} (hn : 1 ≤ n) : (evenCycleGraph n).Connected := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨.inl ⟨0, hn⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  have hstep : ∀ (k : ℕ) (hk : k < n),
      (evenCycleGraph n).Reachable (.inl ⟨0, hn⟩) (.inl ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => intro _; exact Reachable.refl _
    | succ k ih =>
      intro hk
      have h1 : (evenCycleGraph n).Adj (.inl ⟨k, by omega⟩) (.inr ⟨k + 1, hk⟩) := by
        right; simp [Nat.mod_eq_of_lt hk]
      have h2 : (evenCycleGraph n).Adj (.inr ⟨k + 1, hk⟩) (.inl ⟨k + 1, hk⟩) := by
        left; rfl
      exact ((ih (by omega)).trans h1.reachable).trans h2.reachable
  have hto0 : ∀ z : Fin n ⊕ Fin n, (evenCycleGraph n).Reachable (.inl ⟨0, hn⟩) z := by
    rintro (i | j)
    · exact hstep i.val i.isLt
    · have hadj : (evenCycleGraph n).Adj (.inl j) (.inr j) := Or.inl rfl
      exact (hstep j.val j.isLt).trans hadj.reachable
  exact (hto0 x).symm.trans (hto0 y)

private lemma evenCycleGraph_isRegular {n : ℕ} (hn : 2 ≤ n) [DecidableRel (evenCycleGraph n).Adj] :
    (evenCycleGraph n).IsRegularOfDegree 2 := by
  intro x
  rw [← card_neighborFinset_eq_degree]
  rcases x with i | j
  · let a : Fin n ⊕ Fin n := .inr i
    let b : Fin n ⊕ Fin n := .inr ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hab : a ≠ b := by
      intro h
      have hval : i.val = (i.val + 1) % n := congrArg Fin.val (Sum.inr.inj h)
      by_cases hlt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have hieq : i.val + 1 = n := by omega
        rw [hieq, Nat.mod_self] at hval; omega
    have hset : (evenCycleGraph n).neighborFinset (.inl i) = {a, b} := by
      ext (u | v)
      · rw [mem_neighborFinset]
        simp [evenCycleGraph, a, b]
      · rw [mem_neighborFinset]
        simp only [evenCycleGraph, Finset.mem_insert, Finset.mem_singleton,
          a, b, Sum.inr.injEq, Fin.ext_iff]
    rw [hset, Finset.card_pair hab]
  · let prev : ℕ := if j.val = 0 then n - 1 else j.val - 1
    have hprev_lt : prev < n := by
      dsimp only [prev]
      split_ifs <;> omega
    have hprev_mod : (prev + 1) % n = j.val := by
      dsimp only [prev]
      split_ifs with h0
      · rw [show n - 1 + 1 = n by omega, Nat.mod_self, h0]
      · rw [show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
    let a : Fin n ⊕ Fin n := .inl j
    let b : Fin n ⊕ Fin n := .inl ⟨prev, hprev_lt⟩
    have hab : a ≠ b := by
      intro h
      have hval : j.val = prev := congrArg Fin.val (Sum.inl.inj h)
      dsimp only [prev] at hval
      split_ifs at hval <;> omega
    have hset : (evenCycleGraph n).neighborFinset (.inr j) = {a, b} := by
      ext (u | v)
      · rw [mem_neighborFinset]
        simp only [evenCycleGraph, Finset.mem_insert, Finset.mem_singleton,
          a, b, Sum.inl.injEq, Fin.ext_iff]
        constructor
        · rintro (h | h)
          · left; exact h.symm
          · right
            by_cases hu : u.val + 1 < n
            · rw [Nat.mod_eq_of_lt hu] at h
              dsimp only [prev]; split_ifs <;> omega
            · have hueq : u.val + 1 = n := by omega
              rw [hueq, Nat.mod_self] at h
              simp [prev, h]; omega
        · rintro (h | h)
          · left; exact h.symm
          · right; rw [h, hprev_mod]
      · rw [mem_neighborFinset]
        simp [evenCycleGraph, a, b]
    rw [hset, Finset.card_pair hab]

/-- Every simple cycle in a connected `2`-regular finite graph visits every vertex, so its
length is at least `Fintype.card V`. -/
private lemma card_le_egirth_of_connected_two_regular {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 2) : (Fintype.card V : ℕ∞) ≤ G.egirth := by
  classical
  rw [le_egirth]
  intro u c hc
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hnodup : c.support.dropLast.Nodup := hc.nodup_dropLast_support
  have hdl_len : c.support.dropLast.length = c.length := by
    simp [Walk.length_support]
  have hclosed : ∀ x ∈ c.support, ∀ y : V, G.Adj x y → y ∈ c.support := by
    intro x hx y hadj
    have hx_dl : x ∈ c.support.dropLast := by
      have hsup : c.support = c.support.dropLast ++ [u] := by
        simp
      rw [hsup, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx' | rfl
      · exact hx'
      · have h0 : 0 < c.support.dropLast.length := by omega
        have hget0 : c.support.dropLast[0]'h0 = x := by
          rw [List.getElem_dropLast, Walk.support_getElem_eq_getVert, Walk.getVert_zero]
        have hmem0 := List.getElem_mem h0
        rwa [hget0] at hmem0
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx_dl
    have hil : i < c.length := hdl_len ▸ hi
    have hxi : c.support.dropLast[i]'hi = c.getVert i := by
      rw [List.getElem_dropLast, Walk.support_getElem_eq_getVert]
    let iPrev : ℕ := if i = 0 then c.length - 1 else i - 1
    let iNext : ℕ := if i + 1 = c.length then 0 else i + 1
    have hiPrev : iPrev < c.length := by dsimp only [iPrev]; split_ifs <;> omega
    have hiNext : iNext < c.length := by dsimp only [iNext]; split_ifs <;> omega
    have hneIdx : iPrev ≠ iNext := by dsimp only [iPrev, iNext]; split_ifs <;> omega
    have hneVert : c.getVert iPrev ≠ c.getVert iNext := by
      intro heq
      have h1 : c.support.dropLast[iPrev]'(by omega) = c.getVert iPrev := by
        rw [List.getElem_dropLast, Walk.support_getElem_eq_getVert]
      have h2 : c.support.dropLast[iNext]'(by omega) = c.getVert iNext := by
        rw [List.getElem_dropLast, Walk.support_getElem_eq_getVert]
      have hfin := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨iPrev, by omega⟩) (a₂ := ⟨iNext, by omega⟩) (by simpa [h1, h2] using heq)
      exact hneIdx (congrArg Fin.val hfin)
    have hadj_prev : G.Adj (c.getVert i) (c.getVert iPrev) := by
      dsimp only [iPrev]
      split_ifs with h0
      · subst h0
        have hlast := c.adj_penultimate hc.not_nil
        simpa [Walk.getVert_zero, Walk.penultimate] using hlast.symm
      · have hlt : i - 1 < c.edges.length := by rw [Walk.length_edges]; omega
        have hmem : s(c.getVert (i - 1), c.getVert (i - 1 + 1)) ∈ c.edges := by
          rw [← Walk.getElem_edges hlt]; exact List.getElem_mem hlt
        have hadj' := c.adj_of_mem_edges hmem
        simpa [show i - 1 + 1 = i by omega] using hadj'.symm
    have hadj_next : G.Adj (c.getVert i) (c.getVert iNext) := by
      dsimp only [iNext]
      have hlt : i < c.edges.length := by rw [Walk.length_edges]; exact hil
      have hmem : s(c.getVert i, c.getVert (i + 1)) ∈ c.edges := by
        rw [← Walk.getElem_edges hlt]; exact List.getElem_mem hlt
      have hadj' := c.adj_of_mem_edges hmem
      split_ifs with hlast
      · rw [hlast, Walk.getVert_length] at hadj'
        rw [Walk.getVert_zero]
        exact hadj'
      · exact hadj'
    have hsub : ({c.getVert iPrev, c.getVert iNext} : Finset V) ⊆
        G.neighborFinset (c.getVert i) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact hadj_prev
      · exact hadj_next
    have heqSet : ({c.getVert iPrev, c.getVert iNext} : Finset V) =
        G.neighborFinset (c.getVert i) := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [card_neighborFinset_eq_degree, hreg _, Finset.card_pair hneVert]
    rw [hxi] at hadj
    have hy_mem : y ∈ ({c.getVert iPrev, c.getVert iNext} : Finset V) := by
      rw [heqSet, mem_neighborFinset]; exact hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
    rcases hy_mem with rfl | rfl
    · exact Walk.getVert_mem_support c iPrev
    · exact Walk.getVert_mem_support c iNext
  have hall : ∀ y : V, y ∈ c.support.dropLast := by
    intro y
    have hy_sup : y ∈ c.support := by
      obtain ⟨p⟩ := hconn u y
      have hwalk : ∀ {a b : V} (q : G.Walk a b), a ∈ c.support → b ∈ c.support := by
        intro a b q
        induction q with
        | nil => intro ha; exact ha
        | cons hadj r ih => intro ha; exact ih (hclosed _ ha _ hadj)
      exact hwalk p (Walk.start_mem_support c)
    have hsup : c.support = c.support.dropLast ++ [u] := by
      simp
    rw [hsup, List.mem_append, List.mem_singleton] at hy_sup
    rcases hy_sup with hy' | rfl
    · exact hy'
    · have h0 : 0 < c.support.dropLast.length := by omega
      have hget0 : c.support.dropLast[0]'h0 = y := by
        rw [List.getElem_dropLast, Walk.support_getElem_eq_getVert, Walk.getVert_zero]
      have hmem0 := List.getElem_mem h0
      rwa [hget0] at hmem0
  have hcard : Fintype.card V ≤ c.support.dropLast.length := by
    have hsub : (Finset.univ : Finset V) ⊆ c.support.dropLast.toFinset := by
      intro y _
      exact List.mem_toFinset.mpr (hall y)
    calc Fintype.card V = (Finset.univ : Finset V).card := rfl
      _ ≤ c.support.dropLast.toFinset.card := Finset.card_le_card hsub
      _ ≤ c.support.dropLast.length := List.toFinset_card_le _
  rw [hdl_len] at hcard
  exact Nat.cast_le.mpr hcard

end HelperDefs

section BallBounds

variable {V : Type*} [Fintype V]

private noncomputable def closedBall (H : SimpleGraph V) (v₀ : V) (r : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun w ↦ H.edist v₀ w ≤ r

private noncomputable def distSphere (H : SimpleGraph V) (v₀ : V) (r : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun w ↦ H.edist v₀ w = r

private lemma mem_closedBall {H : SimpleGraph V} {v₀ w : V} {r : ℕ} :
    w ∈ closedBall H v₀ r ↔ H.edist v₀ w ≤ r := by
  classical simp [closedBall]

private lemma mem_distSphere {H : SimpleGraph V} {v₀ w : V} {r : ℕ} :
    w ∈ distSphere H v₀ r ↔ H.edist v₀ w = r := by
  classical simp [distSphere]

/-- In a graph of maximum degree at most `3` where `deg(v₀) ≤ 2`, the sphere at distance `r` has
at most `2 ^ r` vertices. -/
private lemma card_distSphere_le {H : SimpleGraph V} [DecidableRel H.Adj]
    (hmax : ∀ v : V, H.degree v ≤ 3) {v₀ : V} (hroot : H.degree v₀ ≤ 2) (r : ℕ) :
    (distSphere H v₀ r).card ≤ 2 ^ r := by
  classical
  induction r with
  | zero =>
    have hsub : distSphere H v₀ 0 ⊆ {v₀} := by
      intro w hw
      rw [mem_distSphere, Nat.cast_zero, edist_eq_zero_iff] at hw
      simp [hw]
    calc (distSphere H v₀ 0).card ≤ ({v₀} : Finset V).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton v₀
      _ = 2 ^ 0 := by norm_num
  | succ r ih =>
    cases r with
    | zero =>
      have hsub : distSphere H v₀ 1 ⊆ H.neighborFinset v₀ := by
        intro w hw
        rw [mem_distSphere, Nat.cast_one] at hw
        obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (by rw [hw]; simp)
        rw [hw] at hp
        have hlen : p.length = 1 := by exact_mod_cast hp
        cases p with
        | nil => simp at hlen
        | cons hadj q =>
          simp only [Walk.length_cons, Nat.add_eq_right] at hlen
          cases q with
          | nil => exact (mem_neighborFinset H v₀ w).mpr hadj
          | cons _ _ => simp at hlen
      calc (distSphere H v₀ 1).card ≤ (H.neighborFinset v₀).card := Finset.card_le_card hsub
        _ = H.degree v₀ := card_neighborFinset_eq_degree H v₀
        _ ≤ 2 ^ 1 := by simpa using hroot
    | succ r =>
      have hcover : distSphere H v₀ (r + 2) ⊆
          (distSphere H v₀ (r + 1)).biUnion
            (fun x ↦ H.neighborFinset x ∩ distSphere H v₀ (r + 2)) := by
        intro w hw
        rw [mem_distSphere] at hw
        obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (by rw [hw]; simp)
        rw [hw] at hp
        have hlen : p.length = r + 2 := by exact_mod_cast hp
        have hne : ¬ p.Nil := by
          intro h; rw [Walk.length_eq_zero_iff.mpr h] at hlen; omega
        let x := p.penultimate
        have hadj : H.Adj x w := p.adj_penultimate hne
        have hdl : p.dropLast.length = r + 1 := by rw [Walk.length_dropLast]; omega
        have hx_le : H.edist v₀ x ≤ ((r + 1 : ℕ) : ℕ∞) := by
          have := H.edist_le p.dropLast
          rwa [hdl] at this
        have hx_ge : ((r + 1 : ℕ) : ℕ∞) ≤ H.edist v₀ x := by
          have htri : H.edist v₀ w ≤ H.edist v₀ x + H.edist x w := H.edist_triangle
          have hxw : H.edist x w ≤ 1 := by
            have := H.edist_le hadj.toWalk; simpa using this
          rw [hw] at htri
          have hle1 : ((r + 2 : ℕ) : ℕ∞) ≤ H.edist v₀ x + 1 :=
            htri.trans (add_le_add le_rfl hxw)
          cases hed : H.edist v₀ x with
          | top => exact le_top
          | coe d =>
            rw [hed] at hle1
            have hd : r + 2 ≤ d + 1 := by exact_mod_cast hle1
            exact Nat.cast_le.mpr (by omega)
        have hx_eq : H.edist v₀ x = ((r + 1 : ℕ) : ℕ∞) := le_antisymm hx_le hx_ge
        rw [Finset.mem_biUnion]
        refine ⟨x, mem_distSphere.mpr hx_eq, Finset.mem_inter.mpr ⟨?_, mem_distSphere.mpr hw⟩⟩
        exact (mem_neighborFinset H x w).mpr hadj
      have hdeg_step : ∀ x ∈ distSphere H v₀ (r + 1),
          (H.neighborFinset x ∩ distSphere H v₀ (r + 2)).card ≤ 2 := by
        intro x hx
        rw [mem_distSphere] at hx
        obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (by rw [hx]; simp)
        rw [hx] at hp
        have hlen : p.length = r + 1 := by exact_mod_cast hp
        have hne : ¬ p.Nil := by
          intro h; rw [Walk.length_eq_zero_iff.mpr h] at hlen; omega
        let y := p.penultimate
        have hadj : H.Adj x y := (p.adj_penultimate hne).symm
        have hy_mem : y ∈ H.neighborFinset x := (mem_neighborFinset H x y).mpr hadj
        have hy_le : H.edist v₀ y ≤ (r : ℕ∞) := by
          have hdl : p.dropLast.length = r := by rw [Walk.length_dropLast]; omega
          have := H.edist_le p.dropLast
          rwa [hdl] at this
        have hy_not : y ∉ distSphere H v₀ (r + 2) := by
          rw [mem_distSphere]
          intro heq
          rw [heq] at hy_le
          have : r + 2 ≤ r := Nat.cast_le.mp hy_le
          omega
        have hsub_er : H.neighborFinset x ∩ distSphere H v₀ (r + 2) ⊆
            (H.neighborFinset x).erase y := by
          intro z hz
          rw [Finset.mem_inter] at hz
          refine Finset.mem_erase.mpr ⟨?_, hz.1⟩
          rintro rfl
          exact hy_not hz.2
        calc (H.neighborFinset x ∩ distSphere H v₀ (r + 2)).card
            ≤ ((H.neighborFinset x).erase y).card := Finset.card_le_card hsub_er
          _ = H.degree x - 1 := by
              rw [Finset.card_erase_of_mem hy_mem, card_neighborFinset_eq_degree]
          _ ≤ 2 := by have := hmax x; omega
      calc (distSphere H v₀ (r + 2)).card
          ≤ ((distSphere H v₀ (r + 1)).biUnion
              (fun x ↦ H.neighborFinset x ∩ distSphere H v₀ (r + 2))).card :=
            Finset.card_le_card hcover
        _ ≤ ∑ x ∈ distSphere H v₀ (r + 1),
              (H.neighborFinset x ∩ distSphere H v₀ (r + 2)).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ distSphere H v₀ (r + 1), 2 := Finset.sum_le_sum hdeg_step
        _ = (distSphere H v₀ (r + 1)).card * 2 := by simp
        _ ≤ 2 ^ (r + 1) * 2 := Nat.mul_le_mul_right 2 ih
        _ = 2 ^ (r + 2) := by ring

/-- Closed-ball bound: if `maxdeg H ≤ 3` and `deg(v₀) ≤ 2`, then
`#(closedBall H v₀ r) + 1 ≤ 2 ^ (r + 1)`. -/
private lemma card_closedBall_add_one_le {H : SimpleGraph V} [DecidableRel H.Adj]
    (hmax : ∀ v : V, H.degree v ≤ 3) {v₀ : V} (hroot : H.degree v₀ ≤ 2) (r : ℕ) :
    (closedBall H v₀ r).card + 1 ≤ 2 ^ (r + 1) := by
  classical
  have hsub : closedBall H v₀ r ⊆ (Finset.range (r + 1)).biUnion (distSphere H v₀) := by
    intro w hw
    rw [mem_closedBall] at hw
    cases hed : H.edist v₀ w with
    | top => rw [hed] at hw; exact absurd hw (by simp)
    | coe d =>
      rw [hed] at hw
      have hd : d ≤ r := Nat.cast_le.mp hw
      rw [Finset.mem_biUnion]
      exact ⟨d, Finset.mem_range.mpr (by omega), mem_distSphere.mpr hed⟩
  have hsum_pow : ∀ m : ℕ, (∑ i ∈ Finset.range m, 2 ^ i) + 1 = 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have hle : (closedBall H v₀ r).card ≤ ∑ i ∈ Finset.range (r + 1), 2 ^ i :=
    (Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun i _ ↦ card_distSphere_le hmax hroot i))
  have := hsum_pow (r + 1)
  omega

end BallBounds

section AugmentationSteps

private lemma ne_of_pos_le_edist {V : Type*} {G : SimpleGraph V} {u v : V} {k : ℕ}
    (hk : 1 ≤ k) (h : (k : ℕ∞) ≤ G.edist u v) : u ≠ v := by
  intro heq
  rw [heq, G.edist_self] at h
  have : k ≤ 0 := Nat.cast_le.mp h
  omega

/-- Helper: a simple cycle in `G ⊔ fromEdgeSet {e}` that uses `e = s(u, v)` (where `e ∉ G.edgeSet`)
gives a walk in `G` from `u` to `v` of length `c.length - 1`. -/
private lemma edist_le_length_sub_one_of_cycle_mem {V : Type*} {G : SimpleGraph V}
    {u v w : V} {c : (G ⊔ fromEdgeSet {s(u, v)}).Walk w w} (hc : c.IsCycle)
    (hmem : s(u, v) ∈ c.edges) :
    G.edist u v ≤ ((c.length - 1 : ℕ) : ℕ∞) := by
  classical
  have hu_sup : u ∈ c.support := Walk.fst_mem_support_of_mem_edges c hmem
  let c' := c.rotate u hu_sup
  have hc' : c'.IsCycle := hc.rotate hu_sup
  have hc'len : c'.length = c.length := by
    rw [← Walk.length_edges, ← Walk.length_edges]
    exact (Walk.rotate_edges c u hu_sup).perm.length_eq
  have hmem' : s(u, v) ∈ c'.edges := (Walk.rotate_edges c u hu_sup).mem_iff.mpr hmem
  cases hce : c' with
  | nil => exact absurd (hce ▸ hc'.not_nil) (by simp)
  | cons hadj r =>
    rename_i y
    have hc'nodup : c'.edges.Nodup := hc'.edges_nodup
    by_cases hy : y = v
    · subst y
      have hr_no : s(u, v) ∉ r.edges := by
        rw [hce, Walk.edges_cons, List.nodup_cons] at hc'nodup
        exact hc'nodup.1
      have hr_in_G : ∀ e ∈ r.edges, e ∈ G.edgeSet := by
        intro e he
        have he' := r.edges_subset_edgeSet he
        rw [edgeSet_sup, edgeSet_fromEdgeSet] at he'
        rcases he' with hG | hE
        · exact hG
        · exact absurd (Set.mem_singleton_iff.mp hE.1) (fun h ↦ hr_no (h ▸ he))
      let q : G.Walk v u := r.transfer G (fun e he ↦ hr_in_G e he)
      have hqlen : q.length = c.length - 1 := by
        have : r.length + 1 = c.length := by
          rw [← hc'len, hce, Walk.length_cons]
        rw [Walk.length_transfer]; omega
      calc G.edist u v = G.edist v u := G.edist_comm
        _ ≤ q.length := G.edist_le q
        _ = ((c.length - 1 : ℕ) : ℕ∞) := by rw [hqlen]
    · have hrev := hc'.reverse
      have hpen : c'.penultimate = v := by
        have htail_path : c'.tail.IsPath := hc'.isPath_tail
        have hstart := Walk.IsPath.eq_snd_or_eq_penultimate_of_start_mem_edges
          hc'.isPath_dropLast hmem'
        rcases hstart with hsnd | hpen
        · exfalso; apply hy
          have hs : c'.snd = y := by simp [hce]
          rw [← hs]; exact hsnd.symm
        · exact hpen.symm
      have hrev_cons : ∃ (hadj_r : (G ⊔ fromEdgeSet {s(u, v)}).Adj u v)
          (r' : (G ⊔ fromEdgeSet {s(u, v)}).Walk v u), c'.reverse = Walk.cons hadj_r r' := by
        cases hr0 : c'.reverse with
        | nil => exact absurd (hr0 ▸ hrev.not_nil) (by simp)
        | cons ha rr =>
          rename_i z
          have hz : z = v := by
            have := congrArg Walk.snd hr0
            rw [Walk.snd_reverse, hpen, Walk.snd_cons] at this
            exact this.symm
          subst z
          exact ⟨ha, rr, rfl⟩
      obtain ⟨hadj_r, r', hr_eq⟩ := hrev_cons
      have hr'_no : s(u, v) ∉ r'.edges := by
        have hnd := hrev.edges_nodup
        rw [hr_eq, Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hr'_in_G : ∀ e ∈ r'.edges, e ∈ G.edgeSet := by
        intro e he
        have he' := r'.edges_subset_edgeSet he
        rw [edgeSet_sup, edgeSet_fromEdgeSet] at he'
        rcases he' with hG | hE
        · exact hG
        · exact absurd (Set.mem_singleton_iff.mp hE.1) (fun h ↦ hr'_no (h ▸ he))
      let q : G.Walk v u := r'.transfer G (fun e he ↦ hr'_in_G e he)
      have hqlen : q.length = c.length - 1 := by
        have : r'.length + 1 = c.length := by
          have := congrArg Walk.length hr_eq
          rw [Walk.length_reverse, hc'len, Walk.length_cons] at this
          exact this.symm
        rw [Walk.length_transfer]; omega
      calc G.edist u v = G.edist v u := G.edist_comm
        _ ≤ q.length := G.edist_le q
        _ = ((c.length - 1 : ℕ) : ℕ∞) := by rw [hqlen]

/-- Adding a single edge `s(u, v)` between vertices at distance `≥ g - 1` preserves girth `≥ g`. -/
private lemma le_egirth_addEdge {V : Type*} {G : SimpleGraph V} {u v : V} {g : ℕ}
    (hg : 3 ≤ g) (hgir : (g : ℕ∞) ≤ G.egirth) (hdist : ((g - 1 : ℕ) : ℕ∞) ≤ G.edist u v) :
    (g : ℕ∞) ≤ (G ⊔ fromEdgeSet {s(u, v)}).egirth := by
  rw [le_egirth]
  intro w c hc
  by_cases hmem : s(u, v) ∈ c.edges
  · have hle := edist_le_length_sub_one_of_cycle_mem hc hmem
    have hge := hdist.trans hle
    have hnat : g - 1 ≤ c.length - 1 := Nat.cast_le.mp hge
    have hpos : 1 ≤ c.length := by have := hc.three_le_length; omega
    exact Nat.cast_le.mpr (by omega)
  · have hc_in_G : ∀ e ∈ c.edges, e ∈ G.edgeSet := by
      intro e he
      have he' := c.edges_subset_edgeSet he
      rw [edgeSet_sup, edgeSet_fromEdgeSet] at he'
      rcases he' with hG | hE
      · exact hG
      · exact absurd (Set.mem_singleton_iff.mp hE.1) (fun h ↦ hmem (h ▸ he))
    let q : G.Walk w w := c.transfer G (fun e he ↦ hc_in_G e he)
    have hqcyc : q.IsCycle := by
      have hle_sup : G ≤ G ⊔ fromEdgeSet {s(u, v)} := le_sup_left
      have hmap : (q.mapLe hle_sup).IsCycle := by
        have : q.mapLe hle_sup = c := by apply Walk.ext_support; simp [q]
        rwa [this]
      exact hmap.of_map
    have hlen : q.length = c.length := Walk.length_transfer _ _
    exact hgir.trans (hlen ▸ hqcyc.egirth_le_length)

/-- Splitting a trail at a unique edge `e ∈ r.edges` into two edge-disjoint subwalks avoiding
`e`. -/
private lemma split_walk_at_edge {V : Type*} {G : SimpleGraph V} {u v : V}
    (r : G.Walk u v) (hnd : r.edges.Nodup) {a b : V} (hmem : s(a, b) ∈ r.edges) :
    ∃ (x y : V) (p₁ : G.Walk u x) (p₂ : G.Walk y v),
      ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧
      s(a, b) ∉ p₁.edges ∧ s(a, b) ∉ p₂.edges ∧
      (∀ e ∈ p₁.edges, e ∈ r.edges) ∧ (∀ e ∈ p₂.edges, e ∈ r.edges) ∧
      r.length = p₁.length + p₂.length + 1 := by
  induction r with
  | nil => simp at hmem
  | cons hadj q ih =>
    rename_i w₁ w₂ w₃
    rw [Walk.edges_cons, List.nodup_cons] at hnd
    rw [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | hmem_q
    · rcases Sym2.eq_iff.mp heq.symm with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · refine ⟨w₁, w₂, Walk.nil, q, Or.inl ⟨ha, hb⟩, by simp, ?_, by simp, ?_, by simp⟩
        · simpa [ha, hb] using hnd.1
        · intro e he; exact List.mem_cons_of_mem _ he
      · refine ⟨w₁, w₂, Walk.nil, q, Or.inr ⟨ha, hb⟩, by simp, ?_, by simp, ?_, by simp⟩
        · simpa [ha, hb, Sym2.eq_swap] using hnd.1
        · intro e he; exact List.mem_cons_of_mem _ he
    · obtain ⟨x, y, p₁, p₂, hxy, hp₁no, hp₂no, hp₁sub, hp₂sub, hlen⟩ := ih hnd.2 hmem_q
      have hne_head : s(a, b) ≠ s(w₁, w₂) := fun h ↦ hnd.1 (h ▸ hmem_q)
      refine ⟨x, y, Walk.cons hadj p₁, p₂, hxy, ?_, hp₂no, ?_, ?_, ?_⟩
      · simp [hne_head, hp₁no]
      · intro e he
        rw [Walk.edges_cons, List.mem_cons] at he ⊢
        rcases he with rfl | he'
        · exact Or.inl rfl
        · exact Or.inr (hp₁sub e he')
      · intro e he
        exact List.mem_cons_of_mem _ (hp₂sub e he)
      · rw [Walk.length_cons, Walk.length_cons, hlen]; omega

/-- Deleting an edge `s(x_h, y_h)` from a graph `H` of girth `≥ g` guarantees that any walk
between `x_h` and `y_h` in `H.deleteEdges {s(x_h, y_h)}` has length at least `g - 1`. -/
private lemma sub_one_le_length_of_walk_deleteEdge {V : Type*} {H : SimpleGraph V}
    {x_h y_h : V} {g : ℕ} (hgir : (g : ℕ∞) ≤ H.egirth) (hadj : H.Adj x_h y_h)
    (p : (H.deleteEdges {s(x_h, y_h)}).Walk x_h y_h) :
    g - 1 ≤ p.length := by
  classical
  let q := p.bypass.mapLe (deleteEdges_le _)
  have hqpath : q.IsPath := p.bypass_isPath.mapLe (deleteEdges_le _)
  have hqno : s(x_h, y_h) ∉ q.edges := by
    intro hmem
    have hmem' : s(x_h, y_h) ∈ p.bypass.edges := by simpa [q] using hmem
    have hsub := p.bypass.edges_subset_edgeSet hmem'
    simp at hsub
  have hc : (Walk.cons hadj q.reverse).IsCycle :=
    (Walk.cons_isCycle_iff q.reverse hadj).mpr
      ⟨hqpath.reverse, by simpa [Walk.edges_reverse] using hqno⟩
  have hge : (g : ℕ∞) ≤ (Walk.cons hadj q.reverse).length :=
    hgir.trans hc.egirth_le_length
  have hnat : g ≤ q.length + 1 := by
    simpa [Walk.length_cons, Walk.length_reverse] using Nat.cast_le.mp hge
  have hqle : q.length ≤ p.length := by
    simpa [q] using p.length_bypass_le_length
  omega

/-- The `2`-for-`1` bipartite edge swap `(H \ {s(x_h, y_h)}) ∪ {s(x_l, y_h), s(x_h, y_l)}`. -/
private def swapGraph {V : Type*} (H : SimpleGraph V) (x_l y_l x_h y_h : V) : SimpleGraph V :=
  H.deleteEdges {s(x_h, y_h)} ⊔ fromEdgeSet {s(x_l, y_h), s(x_h, y_l)}

/-- The `2`-for-`1` bipartite edge swap preserves girth `≥ g` when `x_h, y_h` are at distance
`≥ g - 1` from both `x_l` and `y_l`. -/
private lemma le_egirth_swapGraph {V : Type*} {H : SimpleGraph V}
    {x_l y_l x_h y_h : V} {g : ℕ} (hg : 3 ≤ g) (hgir : (g : ℕ∞) ≤ H.egirth)
    (hadj : H.Adj x_h y_h)
    (h_xl_xh : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist x_l x_h)
    (h_xl_yh : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist x_l y_h)
    (h_yl_xh : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist y_l x_h)
    (h_yl_yh : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist y_l y_h) :
    (g : ℕ∞) ≤ (swapGraph H x_l y_l x_h y_h).egirth := by
  classical
  let e₁ : Sym2 V := s(x_l, y_h)
  let e₂ : Sym2 V := s(x_h, y_l)
  have hne_xl_xh : x_l ≠ x_h := ne_of_pos_le_edist (by omega) h_xl_xh
  have hne_xl_yh : x_l ≠ y_h := ne_of_pos_le_edist (by omega) h_xl_yh
  have hne_yl_xh : y_l ≠ x_h := ne_of_pos_le_edist (by omega) h_yl_xh
  have hne_yl_yh : y_l ≠ y_h := ne_of_pos_le_edist (by omega) h_yl_yh
  have hne_e1_e2 : e₁ ≠ e₂ := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hne_xl_xh h1
    · exact (H.ne_of_adj hadj).symm h2
  have hedge_swap : ∀ e ∈ (swapGraph H x_l y_l x_h y_h).edgeSet,
      e = e₁ ∨ e = e₂ ∨ e ∈ (H.deleteEdges {s(x_h, y_h)}).edgeSet := by
    intro e he
    rw [swapGraph, edgeSet_sup, edgeSet_fromEdgeSet] at he
    rcases he with hdel | ⟨hmem, _⟩
    · exact Or.inr (Or.inr hdel)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  rw [le_egirth]
  intro w c hc
  by_cases h1 : e₁ ∈ c.edges
  · by_cases h2 : e₂ ∈ c.edges
    · -- Both `e₁` and `e₂` occur in `c`.
      have hx_sup : x_l ∈ c.support := Walk.fst_mem_support_of_mem_edges c h1
      let c' := c.rotate x_l hx_sup
      have hc' : c'.IsCycle := hc.rotate hx_sup
      have hc'len : c'.length = c.length := by
        rw [← Walk.length_edges, ← Walk.length_edges]
        exact (Walk.rotate_edges c x_l hx_sup).perm.length_eq
      have h1' : e₁ ∈ c'.edges := (Walk.rotate_edges c x_l hx_sup).mem_iff.mpr h1
      have h2' : e₂ ∈ c'.edges := (Walk.rotate_edges c x_l hx_sup).mem_iff.mpr h2
      -- Orient `c'` (either `c'` or `c'.reverse`) so its first edge is `e₁` (`x_l → y_h`).
      have horient : ∃ (r : (swapGraph H x_l y_l x_h y_h).Walk y_h x_l),
          e₁ ∉ r.edges ∧ e₂ ∈ r.edges ∧ r.edges.Nodup ∧ r.length + 1 = c.length := by
        cases hce : c' with
        | nil => exact absurd (hce ▸ hc'.not_nil) (by simp)
        | cons ha r =>
          rename_i y
          by_cases hy : y = y_h
          · subst y
            have hnd := hc'.edges_nodup
            rw [hce, Walk.edges_cons, List.nodup_cons] at hnd
            rw [hce, Walk.edges_cons, List.mem_cons] at h2'
            have h2r : e₂ ∈ r.edges := h2'.resolve_left hne_e1_e2.symm
            refine ⟨r, hnd.1, h2r, hnd.2, ?_⟩
            have := congrArg Walk.length hce
            rw [hc'len, Walk.length_cons] at this
            exact this.symm
          · have hpen : c'.penultimate = y_h := by
              have hstart := Walk.IsPath.eq_snd_or_eq_penultimate_of_start_mem_edges
                hc'.isPath_dropLast h1'
              rcases hstart with hsnd | hpen
              · exfalso; apply hy
                have hs : c'.snd = y := by simp [hce]
                rw [← hs]; exact hsnd.symm
              · exact hpen.symm
            have hrev := hc'.reverse
            cases hre : c'.reverse with
            | nil => exact absurd (hre ▸ hrev.not_nil) (by simp)
            | cons ha' r' =>
              rename_i z
              have hz : z = y_h := by
                have := congrArg Walk.snd hre
                rw [Walk.snd_reverse, hpen, Walk.snd_cons] at this
                exact this.symm
              subst z
              have hnd := hrev.edges_nodup
              rw [hre, Walk.edges_cons, List.nodup_cons] at hnd
              have h2rev : e₂ ∈ c'.reverse.edges := by simpa [Walk.edges_reverse] using h2'
              rw [hre, Walk.edges_cons, List.mem_cons] at h2rev
              have h2r' : e₂ ∈ r'.edges := h2rev.resolve_left hne_e1_e2.symm
              refine ⟨r', hnd.1, h2r', hnd.2, ?_⟩
              have := congrArg Walk.length hre
              rw [Walk.length_reverse, hc'len, Walk.length_cons] at this
              exact this.symm
      obtain ⟨r, hr_no1, hr_has2, hr_nd, hr_len⟩ := horient
      obtain ⟨a, b, p₁, p₂, hab, hp₁_no2, hp₂_no2, hp₁_sub, hp₂_sub, hp_len⟩ :=
        split_walk_at_edge r hr_nd hr_has2
      have hp₁_del : ∀ e ∈ p₁.edges, e ∈ (H.deleteEdges {s(x_h, y_h)}).edgeSet := by
        intro e he
        have he' := hedge_swap e (p₁.edges_subset_edgeSet he)
        rcases he' with h | h | hdel
        · exact absurd (h ▸ hp₁_sub e he) hr_no1
        · exact absurd (by rw [h] at he; exact he) hp₁_no2
        · exact hdel
      have hp₂_del : ∀ e ∈ p₂.edges, e ∈ (H.deleteEdges {s(x_h, y_h)}).edgeSet := by
        intro e he
        have he' := hedge_swap e (p₂.edges_subset_edgeSet he)
        rcases he' with h | h | hdel
        · exact absurd (h ▸ hp₂_sub e he) hr_no1
        · exact absurd (by rw [h] at he; exact he) hp₂_no2
        · exact hdel
      let q₁ : (H.deleteEdges {s(x_h, y_h)}).Walk y_h a := p₁.transfer _ hp₁_del
      let q₂ : (H.deleteEdges {s(x_h, y_h)}).Walk b x_l := p₂.transfer _ hp₂_del
      have hq₁_len : q₁.length = p₁.length := Walk.length_transfer _ _
      have hq₂_len : q₂.length = p₂.length := Walk.length_transfer _ _
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · -- `q₁` connects `y_h` to `x_h` in `H \ {s(x_h, y_h)}`.
        subst a; subst b
        have hge : g - 1 ≤ q₁.reverse.length :=
          sub_one_le_length_of_walk_deleteEdge hgir hadj q₁.reverse
        rw [Walk.length_reverse, hq₁_len] at hge
        exact Nat.cast_le.mpr (by omega)
      · -- `q₁` connects `y_h` to `y_l` in `H`, and `q₂` connects `x_h` to `x_l` in `H`.
        subst a; subst b
        have hq₁H : H.edist y_l y_h ≤ (p₁.length : ℕ∞) := by
          have := H.edist_le (q₁.mapLe (deleteEdges_le _)).reverse
          simpa [hq₁_len] using this
        have hge1 : g - 1 ≤ p₁.length := Nat.cast_le.mp (h_yl_yh.trans hq₁H)
        exact Nat.cast_le.mpr (by omega)
    · -- Only `e₁ ∈ c.edges`, `e₂ ∉ c.edges`.
      have hc_sub : ∀ e ∈ c.edges, e ∈ (H ⊔ fromEdgeSet {e₁}).edgeSet := by
        intro e he
        rcases hedge_swap e (c.edges_subset_edgeSet he) with rfl | rfl | hdel
        · exact Or.inr ⟨Set.mem_singleton _, by simpa [e₁] using hne_xl_yh⟩
        · exact absurd he h2
        · exact edgeSet_mono le_sup_left (edgeSet_mono (deleteEdges_le _) hdel)
      let c' : (H ⊔ fromEdgeSet {e₁}).Walk w w := c.transfer _ hc_sub
      have hc'cyc : c'.IsCycle := by
        have h1_le : H ⊔ fromEdgeSet {e₁} ≤
            H ⊔ fromEdgeSet {e₁, e₂} := sup_le_sup_left (fromEdgeSet_mono (by simp)) H
        have hc_sub2 : ∀ e ∈ c.edges, e ∈ (H ⊔ fromEdgeSet {e₁, e₂}).edgeSet :=
          fun e he ↦ edgeSet_mono h1_le (hc_sub e he)
        have hmap : (c'.mapLe h1_le).IsCycle := by
          have heq : (c'.mapLe h1_le).support = c.support := by
            simp [c']
          have htr : c.transfer (H ⊔ fromEdgeSet {e₁, e₂}) hc_sub2 = c'.mapLe h1_le := by
            apply Walk.ext_support; simp [c']
          have hcyc_tr : (c.transfer (H ⊔ fromEdgeSet {e₁, e₂}) hc_sub2).IsCycle := by
            have hle_sw : swapGraph H x_l y_l x_h y_h ≤ H ⊔ fromEdgeSet {e₁, e₂} :=
              sup_le_sup_right (deleteEdges_le _) _
            have hsame : c.mapLe hle_sw = c.transfer (H ⊔ fromEdgeSet {e₁, e₂}) hc_sub2 := by
              apply Walk.ext_support; simp
            rw [← hsame]
            exact hc.mapLe hle_sw
          rwa [htr] at hcyc_tr
        exact hmap.of_map
      have hgir1 := le_egirth_addEdge hg hgir h_xl_yh
      have hlen : c'.length = c.length := Walk.length_transfer _ _
      exact hgir1.trans (hlen ▸ hc'cyc.egirth_le_length)
  · by_cases h2 : e₂ ∈ c.edges
    · -- Only `e₂ ∈ c.edges`, `e₁ ∉ c.edges`.
      have hc_sub : ∀ e ∈ c.edges, e ∈ (H ⊔ fromEdgeSet {e₂}).edgeSet := by
        intro e he
        rcases hedge_swap e (c.edges_subset_edgeSet he) with rfl | rfl | hdel
        · exact absurd he h1
        · exact Or.inr ⟨Set.mem_singleton _, by simpa [e₂] using hne_yl_xh.symm⟩
        · exact edgeSet_mono le_sup_left (edgeSet_mono (deleteEdges_le _) hdel)
      let c' : (H ⊔ fromEdgeSet {e₂}).Walk w w := c.transfer _ hc_sub
      have hc'cyc : c'.IsCycle := by
        have h2_le : H ⊔ fromEdgeSet {e₂} ≤
            H ⊔ fromEdgeSet {e₁, e₂} := sup_le_sup_left (fromEdgeSet_mono (by simp)) H
        have hc_sub2 : ∀ e ∈ c.edges, e ∈ (H ⊔ fromEdgeSet {e₁, e₂}).edgeSet :=
          fun e he ↦ edgeSet_mono h2_le (hc_sub e he)
        have hmap : (c'.mapLe h2_le).IsCycle := by
          have htr : c.transfer (H ⊔ fromEdgeSet {e₁, e₂}) hc_sub2 = c'.mapLe h2_le := by
            apply Walk.ext_support; simp [c']
          have hcyc_tr : (c.transfer (H ⊔ fromEdgeSet {e₁, e₂}) hc_sub2).IsCycle := by
            have hle_sw : swapGraph H x_l y_l x_h y_h ≤ H ⊔ fromEdgeSet {e₁, e₂} :=
              sup_le_sup_right (deleteEdges_le _) _
            have hsame : c.mapLe hle_sw = c.transfer (H ⊔ fromEdgeSet {e₁, e₂}) hc_sub2 := by
              apply Walk.ext_support; simp
            rw [← hsame]
            exact hc.mapLe hle_sw
          rwa [htr] at hcyc_tr
        exact hmap.of_map
      have h_xh_yl : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist x_h y_l := by rw [H.edist_comm]; exact h_yl_xh
      have hgir2 := le_egirth_addEdge hg hgir h_xh_yl
      have hlen : c'.length = c.length := Walk.length_transfer _ _
      exact hgir2.trans (hlen ▸ hc'cyc.egirth_le_length)
    · -- Neither `e₁` nor `e₂` occurs in `c`: `c` lives inside `H`.
      have hc_sub : ∀ e ∈ c.edges, e ∈ H.edgeSet := by
        intro e he
        rcases hedge_swap e (c.edges_subset_edgeSet he) with rfl | rfl | hdel
        · exact absurd he h1
        · exact absurd he h2
        · exact edgeSet_mono (deleteEdges_le _) hdel
      let c' : H.Walk w w := c.transfer H hc_sub
      have hc'cyc : c'.IsCycle := by
        have hle_sw : swapGraph H x_l y_l x_h y_h ≤ H ⊔ fromEdgeSet {e₁, e₂} :=
          sup_le_sup_right (deleteEdges_le _) _
        have hmap : (c'.mapLe (le_sup_left : H ≤ H ⊔ fromEdgeSet {e₁, e₂})).IsCycle := by
          have hsame : c'.mapLe (le_sup_left : H ≤ H ⊔ fromEdgeSet {e₁, e₂}) =
              c.mapLe hle_sw := by
            apply Walk.ext_support; simp [c']
          rw [hsame]
          exact hc.mapLe hle_sw
        exact hmap.of_map
      have hlen : c'.length = c.length := Walk.length_transfer _ _
      exact hgir.trans (hlen ▸ hc'cyc.egirth_le_length)

/-- The `2`-for-`1` bipartite edge swap preserves connectivity when `x_l` and `y_l` lie at
distance `< g - 1` and `x_h, y_h` lie at distance `≥ g - 1` from `x_l`. -/
private lemma connected_swapGraph {V : Type*} {H : SimpleGraph V}
    {x_l y_l x_h y_h : V} {g : ℕ} (hconn : H.Connected)
    (hshort : H.edist x_l y_l < ((g - 1 : ℕ) : ℕ∞))
    (h_xl_xh : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist x_l x_h)
    (h_xl_yh : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist x_l y_h)
    (h_yl_xh : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist y_l x_h)
    (hg : 3 ≤ g) :
    (swapGraph H x_l y_l x_h y_h).Connected := by
  classical
  have : Nonempty V := hconn.nonempty
  have hne_xl_yh : x_l ≠ y_h := ne_of_pos_le_edist (by omega) h_xl_yh
  have hne_xh_yl : x_h ≠ y_l := (ne_of_pos_le_edist (by omega) h_yl_xh).symm
  have hxl_yl : (swapGraph H x_l y_l x_h y_h).Reachable x_l y_l := by
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_lt hshort)
    have hno : s(x_h, y_h) ∉ p.edges := by
      intro hmem
      have hx_sup : x_h ∈ p.support := Walk.fst_mem_support_of_mem_edges p hmem
      let q := p.takeUntil x_h hx_sup
      have hqlen : (q.length : ℕ∞) ≤ (p.length : ℕ∞) :=
        Nat.cast_le.mpr (Walk.length_takeUntil_le_length p hx_sup)
      have hdist_le : H.edist x_l x_h ≤ (p.length : ℕ∞) := (H.edist_le q).trans hqlen
      rw [hp] at hdist_le
      exact not_lt_of_ge (h_xl_xh.trans hdist_le) hshort
    have hsub : ∀ e ∈ p.edges, e ∈ (swapGraph H x_l y_l x_h y_h).edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : H.Adj a b := p.edges_subset_edgeSet he
        change (swapGraph H x_l y_l x_h y_h).Adj a b
        exact Or.inl ⟨hadj, fun h ↦ hno (Set.mem_singleton_iff.mp h.1 ▸ he)⟩
    exact ⟨p.transfer _ hsub⟩
  have hxh_yh : (swapGraph H x_l y_l x_h y_h).Reachable x_h y_h := by
    have hadj1 : (swapGraph H x_l y_l x_h y_h).Adj x_h y_l := by
      right
      exact ⟨by simp, hne_xh_yl⟩
    have hadj2 : (swapGraph H x_l y_l x_h y_h).Adj x_l y_h := by
      right
      exact ⟨by simp, hne_xl_yh⟩
    exact (hadj1.reachable.trans hxl_yl.symm).trans hadj2.reachable
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p⟩ := hconn u v
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj q ih =>
    rename_i a b c
    have hab : (swapGraph H x_l y_l x_h y_h).Reachable a b := by
      by_cases he : s(a, b) = s(x_h, y_h)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxh_yh
        · exact hxh_yh.symm
      · have hadj' : (swapGraph H x_l y_l x_h y_h).Adj a b :=
          Or.inl ⟨hadj, fun h ↦ he (Set.mem_singleton_iff.mp h.1)⟩
        exact hadj'.reachable
    exact hab.trans ih

end AugmentationSteps

section MainExistence

/-- In a left-right bipartite graph on `Fin n ⊕ Fin n`, the sum of left degrees equals the sum of
right degrees. -/
private lemma sum_degree_inl_eq_inr {n : ℕ} (H : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel H.Adj] (hb : IsLRBipartite H) :
    ∑ u : Fin n, H.degree (.inl u) = ∑ v : Fin n, H.degree (.inr v) := by
  have hL : ∀ u : Fin n,
      H.degree (.inl u) = (Finset.univ.filter fun v : Fin n ↦ H.Adj (.inl u) (.inr v)).card := by
    intro u
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ ↦ match x with | .inl _ => u | .inr v => v) ?_ ?_ ?_
    · rintro (a | b) hx
      · exact absurd ((mem_neighborFinset H _ _).mp hx) (isLRBipartite_inl_inl hb u a)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_neighborFinset H _ _).mp hx⟩
    · rintro (a₁ | b₁) hx₁ (a₂ | b₂) hx₂ heq
      · exact absurd ((mem_neighborFinset H _ _).mp hx₁) (isLRBipartite_inl_inl hb u a₁)
      · exact absurd ((mem_neighborFinset H _ _).mp hx₁) (isLRBipartite_inl_inl hb u a₁)
      · exact absurd ((mem_neighborFinset H _ _).mp hx₂) (isLRBipartite_inl_inl hb u a₂)
      · exact congrArg Sum.inr heq
    · intro b hb'
      exact ⟨.inr b, (mem_neighborFinset H _ _).mpr (Finset.mem_filter.mp hb').2, rfl⟩
  have hR : ∀ v : Fin n,
      H.degree (.inr v) = (Finset.univ.filter fun u : Fin n ↦ H.Adj (.inl u) (.inr v)).card := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ ↦ match x with | .inl u => u | .inr _ => v) ?_ ?_ ?_
    · rintro (a | b) hx
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_neighborFinset H _ _).mp hx).symm⟩
      · exact absurd ((mem_neighborFinset H _ _).mp hx) (isLRBipartite_inr_inr hb v b)
    · rintro (a₁ | b₁) hx₁ (a₂ | b₂) hx₂ heq
      · exact congrArg Sum.inl heq
      · exact absurd ((mem_neighborFinset H _ _).mp hx₂) (isLRBipartite_inr_inr hb v b₂)
      · exact absurd ((mem_neighborFinset H _ _).mp hx₁) (isLRBipartite_inr_inr hb v b₁)
      · exact absurd ((mem_neighborFinset H _ _).mp hx₁) (isLRBipartite_inr_inr hb v b₁)
    · intro a ha'
      exact ⟨.inl a, (mem_neighborFinset H _ _).mpr (Finset.mem_filter.mp ha').2.symm, rfl⟩
  simp_rw [hL, hR, Finset.card_filter]
  rw [Finset.sum_comm]

/-- Iterative bipartite augmentation from `evenCycleGraph n` to a connected `3`-regular bipartite
graph on `Fin n ⊕ Fin n` of girth at least `g`. -/
private lemma exists_connected_cubic_bipartite {g n : ℕ} (hg : 3 ≤ g) (hn : g ≤ n)
    (hbound : 3 * 2 ^ (g - 1) ≤ n) :
    ∃ (G : SimpleGraph (Fin n ⊕ Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree 3 ∧ (g : ℕ∞) ≤ G.egirth := by
  classical
  have hstep : ∀ (d : ℕ) (H : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel H.Adj],
      H.Connected → IsLRBipartite H → (g : ℕ∞) ≤ H.egirth →
      (∀ v, 2 ≤ H.degree v ∧ H.degree v ≤ 3) →
      3 * n - ∑ u : Fin n, H.degree (.inl u) = d →
      ∃ (G : SimpleGraph (Fin n ⊕ Fin n)) (_ : DecidableRel G.Adj),
        G.Connected ∧ G.IsRegularOfDegree 3 ∧ (g : ℕ∞) ≤ G.egirth := by
    intro d
    induction d with
    | zero =>
      intro H _ hconn hb hgir hdeg hzero
      have hsumL_le : ∑ u : Fin n, H.degree (.inl u) ≤ 3 * n := by
        calc ∑ u : Fin n, H.degree (.inl u) ≤ ∑ _u : Fin n, 3 :=
              Finset.sum_le_sum fun u _ ↦ (hdeg (.inl u)).2
          _ = 3 * n := by simp [mul_comm]
      have hsumL_eq : ∑ u : Fin n, H.degree (.inl u) = 3 * n := by omega
      have hsumR_eq : ∑ v : Fin n, H.degree (.inr v) = 3 * n := by
        rw [← sum_degree_inl_eq_inr H hb, hsumL_eq]
      refine ⟨H, inferInstance, hconn, ?_, hgir⟩
      rintro (u | v)
      · by_contra hne
        have hlt : H.degree (.inl u) < 3 := by have := (hdeg (.inl u)).2; omega
        have hstrict : ∑ x : Fin n, H.degree (.inl x) < ∑ _x : Fin n, 3 :=
          Finset.sum_lt_sum (fun x _ ↦ (hdeg (.inl x)).2) ⟨u, Finset.mem_univ u, hlt⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hstrict
        omega
      · by_contra hne
        have hlt : H.degree (.inr v) < 3 := by have := (hdeg (.inr v)).2; omega
        have hstrict : ∑ x : Fin n, H.degree (.inr x) < ∑ _x : Fin n, 3 :=
          Finset.sum_lt_sum (fun x _ ↦ (hdeg (.inr x)).2) ⟨v, Finset.mem_univ v, hlt⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hstrict
        omega
    | succ d ih =>
      intro H _ hconn hb hgir hdeg hdef
      have hsumL_lt : ∑ u : Fin n, H.degree (.inl u) < 3 * n := by omega
      have hsumR_lt : ∑ v : Fin n, H.degree (.inr v) < 3 * n := by
        rw [← sum_degree_inl_eq_inr H hb]; exact hsumL_lt
      have hexL : ∃ u : Fin n, H.degree (.inl u) ≤ 2 := by
        by_contra hall
        push Not at hall
        have hge : 3 * n ≤ ∑ u : Fin n, H.degree (.inl u) := by
          calc 3 * n = ∑ _u : Fin n, 3 := by simp [mul_comm]
            _ ≤ ∑ u : Fin n, H.degree (.inl u) :=
              Finset.sum_le_sum fun u _ ↦ by have := hall u; omega
        omega
      have hexR : ∃ v : Fin n, H.degree (.inr v) ≤ 2 := by
        by_contra hall
        push Not at hall
        have hge : 3 * n ≤ ∑ v : Fin n, H.degree (.inr v) := by
          calc 3 * n = ∑ _v : Fin n, 3 := by simp [mul_comm]
            _ ≤ ∑ v : Fin n, H.degree (.inr v) :=
              Finset.sum_le_sum fun v _ ↦ by have := hall v; omega
        omega
      obtain ⟨u_l, hu_l⟩ := hexL
      obtain ⟨v_l, hv_l⟩ := hexR
      let x_l : Fin n ⊕ Fin n := .inl u_l
      let y_l : Fin n ⊕ Fin n := .inr v_l
      by_cases hfar : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist x_l y_l
      · -- Case 1: directly add edge `s(x_l, y_l)`.
        let H' := H ⊔ fromEdgeSet {s(x_l, y_l)}
        have hconn' : H'.Connected := hconn.mono le_sup_left
        have hgir' : (g : ℕ∞) ≤ H'.egirth := le_egirth_addEdge hg hgir hfar
        have hnadj : ¬ H.Adj x_l y_l := by
          intro hadj
          have h1 : H.edist x_l y_l ≤ 1 := by simpa using H.edist_le hadj.toWalk
          have : g - 1 ≤ 1 := Nat.cast_le.mp (hfar.trans h1)
          omega
        have hb' : IsLRBipartite H' := by
          intro a b hab
          rcases hab with hH | ⟨hmem, _⟩
          · exact hb a b hH
          · rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · left; simp [x_l, y_l]
            · right; simp [x_l, y_l]
        have hdeg_eq : ∀ z : Fin n ⊕ Fin n,
            H'.degree z = if z = x_l ∨ z = y_l then H.degree z + 1 else H.degree z := by
          intro z
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
          by_cases hzx : z = x_l
          · subst hzx
            simp only [true_or, ↓reduceIte]
            have hset : H'.neighborFinset x_l = insert y_l (H.neighborFinset x_l) := by
              ext w
              simp only [mem_neighborFinset, Finset.mem_insert, H', sup_adj, fromEdgeSet_adj,
                Set.mem_singleton_iff, Sym2.eq_iff]
              constructor
              · rintro (hH | ⟨(⟨_, rfl⟩ | ⟨h1, _⟩), _⟩)
                · exact Or.inr hH
                · exact Or.inl rfl
                · simp [x_l, y_l] at h1
              · rintro (rfl | hH)
                · exact Or.inr ⟨Or.inl ⟨trivial, rfl⟩, by simp [x_l, y_l]⟩
                · exact Or.inl hH
            rw [hset, Finset.card_insert_of_notMem (by simp [mem_neighborFinset, hnadj])]
          · by_cases hzy : z = y_l
            · subst hzy
              simp only [hzx, false_or, ↓reduceIte]
              have hset : H'.neighborFinset y_l = insert x_l (H.neighborFinset y_l) := by
                ext w
                simp only [mem_neighborFinset, Finset.mem_insert, H', sup_adj, fromEdgeSet_adj,
                  Set.mem_singleton_iff, Sym2.eq_iff]
                constructor
                · rintro (hH | ⟨(⟨h1, _⟩ | ⟨_, rfl⟩), _⟩)
                  · exact Or.inr hH
                  · simp [x_l, y_l] at h1
                  · exact Or.inl rfl
                · rintro (rfl | hH)
                  · exact Or.inr ⟨Or.inr ⟨trivial, rfl⟩, by simp [x_l, y_l]⟩
                  · exact Or.inl hH
              have hnadj' : ¬ H.Adj y_l x_l := fun h ↦ hnadj h.symm
              rw [hset, Finset.card_insert_of_notMem (by simp [mem_neighborFinset, hnadj'])]
            · simp only [hzx, hzy, or_self, ↓reduceIte]
              have hset : H'.neighborFinset z = H.neighborFinset z := by
                ext w
                simp only [mem_neighborFinset, H', sup_adj, fromEdgeSet_adj,
                  Set.mem_singleton_iff, Sym2.eq_iff]
                constructor
                · rintro (hH | ⟨(⟨h1, _⟩ | ⟨h1, _⟩), _⟩)
                  · exact hH
                  · exact absurd h1 hzx
                  · exact absurd h1 hzy
                · exact Or.inl
              rw [hset]
        have hdeg' : ∀ z, 2 ≤ H'.degree z ∧ H'.degree z ≤ 3 := by
          intro z
          rw [hdeg_eq z]
          split_ifs with hxy
          · rcases hxy with rfl | rfl
            · have := hdeg x_l; have : H.degree x_l ≤ 2 := hu_l; omega
            · have := hdeg y_l; have : H.degree y_l ≤ 2 := hv_l; omega
          · exact hdeg z
        have hsum' : ∑ u : Fin n, H'.degree (.inl u) = (∑ u : Fin n, H.degree (.inl u)) + 1 := by
          have h1 : ∀ u : Fin n, H'.degree (.inl u) =
              H.degree (.inl u) + if u = u_l then 1 else 0 := by
            intro u
            rw [hdeg_eq (.inl u)]
            by_cases hu : u = u_l
            · subst hu; simp [x_l]
            · simp [x_l, y_l, hu]
          simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact ih H' hconn' hb' hgir' hdeg' (by omega)
      · -- Case 2: perform a `2`-for-`1` bipartite edge swap with an edge outside the two balls.
        have hshort : H.edist x_l y_l < ((g - 1 : ℕ) : ℕ∞) := lt_of_not_ge hfar
        let B : Finset (Fin n ⊕ Fin n) := closedBall H x_l (g - 2) ∪ closedBall H y_l (g - 2)
        have hB1 : (closedBall H x_l (g - 2)).card + 1 ≤ 2 ^ (g - 2 + 1) :=
          card_closedBall_add_one_le (fun z ↦ (hdeg z).2) hu_l (g - 2)
        have hB2 : (closedBall H y_l (g - 2)).card + 1 ≤ 2 ^ (g - 2 + 1) :=
          card_closedBall_add_one_le (fun z ↦ (hdeg z).2) hv_l (g - 2)
        have hB_card : B.card + 2 ≤ 2 * 2 ^ (g - 1) := by
          have hu : B.card ≤ (closedBall H x_l (g - 2)).card + (closedBall H y_l (g - 2)).card :=
            Finset.card_union_le (closedBall H x_l (g - 2)) (closedBall H y_l (g - 2))
          have hsub : g - 2 + 1 = g - 1 := by omega
          rw [hsub] at hB1 hB2
          omega
        -- Find an edge `(.inl u_h, .inr v_h)` with both endpoints outside `B`.
        have hex_edge : ∃ (u_h v_h : Fin n),
            H.Adj (.inl u_h) (.inr v_h) ∧ Sum.inl u_h ∉ B ∧ Sum.inr v_h ∉ B := by
          by_contra hnone
          push Not at hnone
          let E_all : Finset (Fin n × Fin n) :=
            Finset.univ.filter fun p ↦ H.Adj (.inl p.1) (.inr p.2)
          let E_L : Finset (Fin n × Fin n) := E_all.filter fun p ↦ Sum.inl p.1 ∈ B
          let E_R : Finset (Fin n × Fin n) := E_all.filter fun p ↦ Sum.inr p.2 ∈ B
          have hE_cov : E_all ⊆ E_L ∪ E_R := by
            intro p hp
            simp only [Finset.mem_union, E_L, E_R, Finset.mem_filter]
            by_cases h1 : Sum.inl p.1 ∈ B
            · exact Or.inl ⟨hp, h1⟩
            · exact Or.inr ⟨hp, hnone p.1 p.2 (Finset.mem_filter.mp hp).2 h1⟩
          have hE_all_ge : 2 * n ≤ E_all.card := by
            have hE_eq : E_all.card = ∑ u : Fin n, H.degree (.inl u) := by
              rw [Finset.card_filter, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [← card_neighborFinset_eq_degree, ← Finset.card_filter]
              refine Finset.card_bij (fun v _ ↦ Sum.inr v) ?_ ?_ ?_
              · intro v hv
                exact (mem_neighborFinset H _ _).mpr (Finset.mem_filter.mp hv).2
              · intro v₁ _ v₂ _ h; exact Sum.inr.inj h
              · rintro (a | b) hb'
                · exact absurd ((mem_neighborFinset H _ _).mp hb') (isLRBipartite_inl_inl hb u a)
                · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (mem_neighborFinset H _ _).mp hb'⟩, rfl⟩
            rw [hE_eq]
            calc 2 * n = ∑ _u : Fin n, 2 := by simp [mul_comm]
              _ ≤ ∑ u : Fin n, H.degree (.inl u) := Finset.sum_le_sum fun u _ ↦ (hdeg (.inl u)).1
          have hEL_le : E_L.card ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ Sum.inl u ∈ B),
              H.degree (.inl u) := by
            have h1 : E_L ⊆ (Finset.univ.filter fun u : Fin n ↦ Sum.inl u ∈ B).biUnion
                (fun u ↦ (Finset.univ.filter fun v : Fin n ↦ H.Adj (.inl u) (.inr v)).map
                  ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
              rintro ⟨u, v⟩ hp
              simp only [E_L, E_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              rw [Finset.mem_biUnion]
              refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, ?_⟩
              exact Finset.mem_map.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩, rfl⟩
            refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans ?_)
            refine Finset.sum_le_sum fun u _ ↦ ?_
            rw [Finset.card_map, ← card_neighborFinset_eq_degree]
            refine Finset.card_le_card_of_injOn Sum.inr (fun v hv ↦ ?_)
              (fun _ _ _ _ h ↦ Sum.inr.inj h)
            exact (mem_neighborFinset H _ _).mpr (Finset.mem_filter.mp hv).2
          have hER_le : E_R.card ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ Sum.inr v ∈ B),
              H.degree (.inr v) := by
            have h1 : E_R ⊆ (Finset.univ.filter fun v : Fin n ↦ Sum.inr v ∈ B).biUnion
                (fun v ↦ (Finset.univ.filter fun u : Fin n ↦ H.Adj (.inl u) (.inr v)).map
                  ⟨fun u ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).1⟩) := by
              rintro ⟨u, v⟩ hp
              simp only [E_R, E_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              rw [Finset.mem_biUnion]
              refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, ?_⟩
              exact Finset.mem_map.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩, rfl⟩
            refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans ?_)
            refine Finset.sum_le_sum fun v _ ↦ ?_
            rw [Finset.card_map, ← card_neighborFinset_eq_degree]
            refine Finset.card_le_card_of_injOn Sum.inl (fun u hu ↦ ?_)
              (fun _ _ _ _ h ↦ Sum.inl.inj h)
            exact (mem_neighborFinset H _ _).mpr (Finset.mem_filter.mp hu).2.symm
          have hsum_B :
              (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ Sum.inl u ∈ B), H.degree (.inl u)) +
              (∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ Sum.inr v ∈ B), H.degree (.inr v)) ≤
              3 * B.card := by
            have hL3 : ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ Sum.inl u ∈ B), H.degree (.inl u) ≤
                3 * (Finset.univ.filter (fun u : Fin n ↦ Sum.inl u ∈ B)).card := by
              calc _ ≤ ∑ _u ∈ Finset.univ.filter (fun u : Fin n ↦ Sum.inl u ∈ B), 3 :=
                    Finset.sum_le_sum fun u _ ↦ (hdeg (.inl u)).2
                _ = _ := by simp [mul_comm]
            have hR3 : ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ Sum.inr v ∈ B), H.degree (.inr v) ≤
                3 * (Finset.univ.filter (fun v : Fin n ↦ Sum.inr v ∈ B)).card := by
              calc _ ≤ ∑ _v ∈ Finset.univ.filter (fun v : Fin n ↦ Sum.inr v ∈ B), 3 :=
                    Finset.sum_le_sum fun v _ ↦ (hdeg (.inr v)).2
                _ = _ := by simp [mul_comm]
            have hpart : (Finset.univ.filter (fun u : Fin n ↦ Sum.inl u ∈ B)).card +
                (Finset.univ.filter (fun v : Fin n ↦ Sum.inr v ∈ B)).card = B.card := by
              have hdisj : Disjoint
                  ((Finset.univ.filter (fun u : Fin n ↦ Sum.inl u ∈ B)).image Sum.inl)
                  ((Finset.univ.filter (fun v : Fin n ↦ Sum.inr v ∈ B)).image Sum.inr) := by
                rw [Finset.disjoint_left]
                rintro z hz1 hz2
                rw [Finset.mem_image] at hz1 hz2
                obtain ⟨u, _, rfl⟩ := hz1
                obtain ⟨v, _, h⟩ := hz2
                simp at h
              have hun : ((Finset.univ.filter (fun u : Fin n ↦ Sum.inl u ∈ B)).image Sum.inl) ∪
                  ((Finset.univ.filter (fun v : Fin n ↦ Sum.inr v ∈ B)).image Sum.inr) = B := by
                ext (u | v) <;> simp
              calc (Finset.univ.filter (fun u : Fin n ↦ Sum.inl u ∈ B)).card +
                    (Finset.univ.filter (fun v : Fin n ↦ Sum.inr v ∈ B)).card
                  = ((Finset.univ.filter (fun u : Fin n ↦ Sum.inl u ∈ B)).image Sum.inl ∪
                      (Finset.univ.filter (fun v : Fin n ↦ Sum.inr v ∈ B)).image Sum.inr).card := by
                    rw [Finset.card_union_of_disjoint hdisj,
                      Finset.card_image_of_injective _ Sum.inl_injective,
                      Finset.card_image_of_injective _ Sum.inr_injective]
                _ = B.card := by rw [hun]
            omega
          have htot := (Finset.card_le_card hE_cov).trans (Finset.card_union_le E_L E_R)
          omega
        obtain ⟨u_h, v_h, hadj_h, hxh_notB, hyh_notB⟩ := hex_edge
        let x_h : Fin n ⊕ Fin n := .inl u_h
        let y_h : Fin n ⊕ Fin n := .inr v_h
        have h_dist_of_notB : ∀ a b : Fin n ⊕ Fin n, (a = x_l ∨ a = y_l) →
            b ∉ B → ((g - 1 : ℕ) : ℕ∞) ≤ H.edist a b := by
          intro a b ha hb_not
          have hnotBall : b ∉ closedBall H a (g - 2) := by
            intro hmem
            apply hb_not
            rcases ha with rfl | rfl
            · exact Finset.mem_union_left _ hmem
            · exact Finset.mem_union_right _ hmem
          rw [mem_closedBall, not_le] at hnotBall
          cases hed : H.edist a b with
          | top => exact le_top
          | coe d =>
            rw [hed] at hnotBall
            have hd : g - 2 < d := Nat.cast_lt.mp hnotBall
            exact Nat.cast_le.mpr (by omega)
        have h_xl_xh := h_dist_of_notB x_l x_h (Or.inl rfl) hxh_notB
        have h_xl_yh := h_dist_of_notB x_l y_h (Or.inl rfl) hyh_notB
        have h_yl_xh := h_dist_of_notB y_l x_h (Or.inr rfl) hxh_notB
        have h_yl_yh := h_dist_of_notB y_l y_h (Or.inr rfl) hyh_notB
        let H' := swapGraph H x_l y_l x_h y_h
        have hconn' : H'.Connected :=
          connected_swapGraph hconn hshort h_xl_xh h_xl_yh h_yl_xh hg
        have hgir' : (g : ℕ∞) ≤ H'.egirth :=
          le_egirth_swapGraph hg hgir hadj_h h_xl_xh h_xl_yh h_yl_xh h_yl_yh
        have hb' : IsLRBipartite H' := by
          intro a b hab
          simp only [H', swapGraph, sup_adj, deleteEdges_adj, fromEdgeSet_adj,
            Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hab
          rcases hab with ⟨hH, _⟩ | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
          · exact hb a b hH
          · left; simp [x_l, y_h]
          · right; simp [x_l, y_h]
          · left; simp [x_h, y_l]
          · right; simp [x_h, y_l]
        have hne_xl_xh : x_l ≠ x_h := ne_of_pos_le_edist (by omega) h_xl_xh
        have hne_yl_yh : y_l ≠ y_h := ne_of_pos_le_edist (by omega) h_yl_yh
        have hnadj_xl_yh : ¬ H.Adj x_l y_h := by
          intro h; have h1 : H.edist x_l y_h ≤ 1 := by simpa using H.edist_le h.toWalk
          have : g - 1 ≤ 1 := Nat.cast_le.mp (h_xl_yh.trans h1); omega
        have hnadj_xh_yl : ¬ H.Adj x_h y_l := by
          intro h; have h1 : H.edist y_l x_h ≤ 1 := by simpa using H.edist_le h.symm.toWalk
          have : g - 1 ≤ 1 := Nat.cast_le.mp (h_yl_xh.trans h1); omega
        have hdeg_eq : ∀ z : Fin n ⊕ Fin n,
            H'.degree z = if z = x_l ∨ z = y_l then H.degree z + 1 else H.degree z := by
          intro z
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
          by_cases hzx : z = x_l
          · subst hzx
            simp only [true_or, ↓reduceIte]
            have hset : H'.neighborFinset x_l = insert y_h (H.neighborFinset x_l) := by
              ext w
              simp only [mem_neighborFinset, Finset.mem_insert]
              simp only [H', swapGraph, sup_adj, deleteEdges_adj, fromEdgeSet_adj,
                Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
              constructor
              · rintro (⟨hH, _⟩ | ⟨(⟨_, rfl⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩), _⟩)
                · exact Or.inr hH
                · exact Or.inl rfl
                · simp [x_l, y_h] at h1
                · exact absurd h1 hne_xl_xh
                · simp [x_l, y_l] at h1
              · rintro (rfl | hH)
                · exact Or.inr ⟨Or.inl (Or.inl ⟨trivial, rfl⟩), by simp [x_l, y_h]⟩
                · refine Or.inl ⟨hH, ?_⟩
                  rintro (⟨h1, _⟩ | ⟨h1, _⟩)
                  · exact hne_xl_xh h1
                  · simp [x_l, y_h] at h1
            rw [hset, Finset.card_insert_of_notMem (by simp [mem_neighborFinset, hnadj_xl_yh])]
          · by_cases hzy : z = y_l
            · subst hzy
              simp only [hzx, false_or, ↓reduceIte]
              have hset : H'.neighborFinset y_l = insert x_h (H.neighborFinset y_l) := by
                ext w
                simp only [mem_neighborFinset, Finset.mem_insert]
                simp only [H', swapGraph, sup_adj, deleteEdges_adj, fromEdgeSet_adj,
                  Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
                constructor
                · rintro (⟨hH, _⟩ | ⟨(⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨_, rfl⟩), _⟩)
                  · exact Or.inr hH
                  · simp [y_l, x_l] at h1
                  · exact absurd h1 hne_yl_yh
                  · simp [y_l, x_h] at h1
                  · exact Or.inl rfl
                · rintro (rfl | hH)
                  · exact Or.inr ⟨Or.inr (Or.inr ⟨trivial, rfl⟩), by simp [y_l, x_h]⟩
                  · refine Or.inl ⟨hH, ?_⟩
                    rintro (⟨h1, _⟩ | ⟨h1, _⟩)
                    · simp [y_l, x_h] at h1
                    · exact hne_yl_yh h1
              have hnadj' : ¬ H.Adj y_l x_h := fun h ↦ hnadj_xh_yl h.symm
              rw [hset, Finset.card_insert_of_notMem (by simp [mem_neighborFinset, hnadj'])]
            · by_cases hzxh : z = x_h
              · subst hzxh
                simp only [hzx, hzy, or_self, ↓reduceIte]
                have hset : H'.neighborFinset x_h =
                    insert y_l ((H.neighborFinset x_h).erase y_h) := by
                  ext w
                  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
                  simp only [H', swapGraph, sup_adj, deleteEdges_adj, fromEdgeSet_adj,
                    Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
                  constructor
                  · rintro (⟨hH, hne_e⟩ | ⟨(⟨h1, _⟩ | ⟨h1, _⟩) | (⟨_, rfl⟩ | ⟨h1, _⟩), _⟩)
                    · right
                      refine ⟨?_, hH⟩
                      rintro rfl
                      exact hne_e (Or.inl ⟨trivial, rfl⟩)
                    · exact absurd h1.symm hne_xl_xh
                    · simp [x_h, y_h] at h1
                    · exact Or.inl rfl
                    · simp [x_h, y_l] at h1
                  · rintro (rfl | ⟨hwy, hH⟩)
                    · exact Or.inr ⟨Or.inr (Or.inl ⟨trivial, rfl⟩), by simp [x_h, y_l]⟩
                    · refine Or.inl ⟨hH, ?_⟩
                      rintro (⟨_, h2⟩ | ⟨h1, _⟩)
                      · exact hwy h2
                      · simp [x_h, y_h] at h1
                have hyh_mem : y_h ∈ H.neighborFinset x_h :=
                  (mem_neighborFinset H _ _).mpr hadj_h
                have hyl_not : y_l ∉ (H.neighborFinset x_h).erase y_h := by
                  simp [mem_neighborFinset, hnadj_xh_yl]
                rw [hset, Finset.card_insert_of_notMem hyl_not,
                  Finset.card_erase_of_mem hyh_mem]
                have hpos : 1 ≤ (H.neighborFinset x_h).card :=
                  Finset.one_le_card.mpr ⟨y_h, hyh_mem⟩
                omega
              · by_cases hzyh : z = y_h
                · subst hzyh
                  simp only [hzx, hzy, or_self, ↓reduceIte]
                  have hset : H'.neighborFinset y_h =
                      insert x_l ((H.neighborFinset y_h).erase x_h) := by
                    ext w
                    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
                    simp only [H', swapGraph, sup_adj, deleteEdges_adj, fromEdgeSet_adj,
                      Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
                    constructor
                    · rintro (⟨hH, hne_e⟩ | ⟨(⟨h1, _⟩ | ⟨_, rfl⟩) | (⟨h1, _⟩ | ⟨h1, _⟩), _⟩)
                      · right
                        refine ⟨?_, hH⟩
                        rintro rfl
                        exact hne_e (Or.inr ⟨trivial, rfl⟩)
                      · simp [y_h, x_l] at h1
                      · exact Or.inl rfl
                      · simp [y_h, x_h] at h1
                      · exact absurd h1.symm hne_yl_yh
                    · rintro (rfl | ⟨hwx, hH⟩)
                      · exact Or.inr ⟨Or.inl (Or.inr ⟨trivial, rfl⟩), by simp [y_h, x_l]⟩
                      · refine Or.inl ⟨hH, ?_⟩
                        rintro (⟨h1, _⟩ | ⟨_, h2⟩)
                        · simp [y_h, x_h] at h1
                        · exact hwx h2
                  have hxh_mem : x_h ∈ H.neighborFinset y_h :=
                    (mem_neighborFinset H _ _).mpr hadj_h.symm
                  have hnadj_yh_xl : ¬ H.Adj y_h x_l := fun h ↦ hnadj_xl_yh h.symm
                  have hxl_not : x_l ∉ (H.neighborFinset y_h).erase x_h := by
                    simp [mem_neighborFinset, hnadj_yh_xl]
                  rw [hset, Finset.card_insert_of_notMem hxl_not,
                    Finset.card_erase_of_mem hxh_mem]
                  have hpos : 1 ≤ (H.neighborFinset y_h).card :=
                    Finset.one_le_card.mpr ⟨x_h, hxh_mem⟩
                  omega
                · simp only [hzx, hzy, or_self, ↓reduceIte]
                  have hset : H'.neighborFinset z = H.neighborFinset z := by
                    ext w
                    simp only [mem_neighborFinset]
                    simp only [H', swapGraph, sup_adj, deleteEdges_adj, fromEdgeSet_adj,
                      Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
                    constructor
                    · rintro (⟨hH, _⟩ | ⟨(⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩), _⟩)
                      · exact hH
                      · exact absurd h1 hzx
                      · exact absurd h1 hzyh
                      · exact absurd h1 hzxh
                      · exact absurd h1 hzy
                    · intro hH
                      refine Or.inl ⟨hH, ?_⟩
                      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
                      · exact hzxh h1
                      · exact hzyh h1
                  rw [hset]
        have hdeg' : ∀ z, 2 ≤ H'.degree z ∧ H'.degree z ≤ 3 := by
          intro z
          rw [hdeg_eq z]
          split_ifs with hxy
          · rcases hxy with rfl | rfl
            · have := hdeg x_l; have : H.degree x_l ≤ 2 := hu_l; omega
            · have := hdeg y_l; have : H.degree y_l ≤ 2 := hv_l; omega
          · exact hdeg z
        have hsum' : ∑ u : Fin n, H'.degree (.inl u) = (∑ u : Fin n, H.degree (.inl u)) + 1 := by
          have h1 : ∀ u : Fin n, H'.degree (.inl u) =
              H.degree (.inl u) + if u = u_l then 1 else 0 := by
            intro u
            rw [hdeg_eq (.inl u)]
            by_cases hu : u = u_l
            · subst hu; simp [x_l]
            · simp [x_l, y_l, hu]
          simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact ih H' hconn' hb' hgir' hdeg' (by omega)
  have hconn0 := evenCycleGraph_connected (by omega : 1 ≤ n)
  have hreg0 := evenCycleGraph_isRegular (by omega : 2 ≤ n)
  have hgir0 : (g : ℕ∞) ≤ (evenCycleGraph n).egirth := by
    have hc := card_le_egirth_of_connected_two_regular hconn0 hreg0
    have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp; omega
    rw [hcard] at hc
    exact (Nat.cast_le.mpr (by omega : g ≤ 2 * n)).trans hc
  exact hstep (3 * n - ∑ u : Fin n, (evenCycleGraph n).degree (.inl u)) (evenCycleGraph n)
    hconn0 (evenCycleGraph_isLRBipartite n) hgir0
    (fun v ↦ by rw [hreg0 v]; exact ⟨le_rfl, by omega⟩) rfl

/-- **Erdős–Sachs existence of connected cubic high-girth graphs on `Fin (2 * n)`**:
for any `g ≥ 3` and `n` satisfying `g ≤ n` and `3 * 2 ^ (g - 1) ≤ n`, there exists a connected
`3`-regular simple graph `G` on `Fin (2 * n)` with extended girth at least `g`. -/
theorem exists_connected_cubic_le_egirth {g n : ℕ} (hg : 3 ≤ g) (hn : g ≤ n)
    (hbound : 3 * 2 ^ (g - 1) ≤ n) :
    ∃ (G : SimpleGraph (Fin (2 * n))) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree 3 ∧ (g : ℕ∞) ≤ G.egirth := by
  classical
  obtain ⟨G₀, _, hconn₀, hreg₀, hgir₀⟩ := exists_connected_cubic_bipartite hg hn hbound
  let e : (Fin n ⊕ Fin n) ≃ Fin (2 * n) :=
    (finSumFinEquiv (m := n) (n := n)).trans (finCongr (by omega))
  let G : SimpleGraph (Fin (2 * n)) := G₀.comap e.symm
  let iso : G₀ ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp [G] }
  refine ⟨G, inferInstance, ?_, ?_, ?_⟩
  · exact iso.connected_iff.mp hconn₀
  · intro v
    have hdeg := iso.degree_eq (e.symm v)
    have hev : iso (e.symm v) = v := e.apply_symm_apply v
    rw [hev] at hdeg
    exact hdeg.trans (hreg₀ (e.symm v))
  · rwa [← iso.egirth_eq]

end MainExistence

end Papers.arxiv_2310_07862
