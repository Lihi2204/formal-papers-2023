module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason DiCicco, Henry Poskanzer, Daniel
   Reichman, "Inoculation strategies for bounded degree graphs", arXiv:2304.12303,
   https://arxiv.org/abs/2304.12303. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_12303.RandomGraphLaw

/-!
# Krivelevich–Sudakov DFS Long Path in Supercritical Binomial Random Graphs

Implements the deterministic Krivelevich–Sudakov DFS edge-querying bijection and applies
`Cslib.Probability.PMF.pi_sum_le_one_sub_mul` to show that `G(Fin n, (1 + ε₀ / 2) / n)` contains a
linear-length simple path with probability `1 - exp(-Ω(n))`.

## Main definitions

* `Papers.arxiv_2304_12303.HasSimplePath`: existence of a simple path on `L` vertices.

## Main results

* `prob_not_hasSimplePath_le`: exponential decay of the probability that `G(Fin n, p₁)` lacks a
  simple path on `⌊(ε₀² / 48) n⌋` vertices.
-/

public section

namespace Papers.arxiv_2304_12303

open Finset MeasureTheory SimpleGraph
open scoped unitInterval

section KrivelevichSudakovDFS

/-- State of the deterministic Krivelevich–Sudakov DFS edge-querying exploration on `Fin n`. -/
private structure DFSState (n : ℕ) where
  explored : Finset (Fin n)
  stack : List (Fin n)
  unvisited : Finset (Fin n)
  queried : Finset (EdgeSlot n)

private def dfsInit (n : ℕ) : DFSState n :=
  ⟨∅, [], Finset.univ, ∅⟩

/-- Single atomic non-querying DFS transition: pop an exhausted stack top into `explored`, or push
the minimal unvisited vertex onto an empty stack. -/
private noncomputable def dfsAdvanceStep {n : ℕ} (st : DFSState n) : DFSState n :=
  match st.stack with
  | [] =>
    if h : st.unvisited.Nonempty then
      let u := st.unvisited.min' h
      ⟨st.explored, [u], st.unvisited.erase u, st.queried⟩
    else st
  | v :: rest =>
    @ite _ (∀ (u : Fin n), u ∈ st.unvisited → ∃ hne : v ≠ u, mkSlot hne ∈ st.queried)
      (Classical.propDecidable _)
      ⟨insert v st.explored, rest, st.unvisited, st.queried⟩
      st

private noncomputable def dfsAdvance {n : ℕ} (st : DFSState n) : DFSState n :=
  dfsAdvanceStep^[2 * n] st

private def dfsPotential {n : ℕ} (st : DFSState n) : ℕ :=
  2 * st.unvisited.card + st.stack.length

private lemma dfsAdvanceStep_queried {n : ℕ} (st : DFSState n) :
    (dfsAdvanceStep st).queried = st.queried := by
  unfold dfsAdvanceStep
  cases st.stack with
  | nil => dsimp only; split_ifs <;> rfl
  | cons v rest => dsimp only; split_ifs <;> rfl

private lemma dfsAdvance_queried {n : ℕ} (st : DFSState n) :
    (dfsAdvance st).queried = st.queried := by
  unfold dfsAdvance
  have : ∀ k, (dfsAdvanceStep^[k] st).queried = st.queried := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', dfsAdvanceStep_queried, ih]
  exact this (2 * n)

private lemma dfsAdvanceStep_potential {n : ℕ} (st : DFSState n) :
    dfsAdvanceStep st = st ∨ dfsPotential (dfsAdvanceStep st) + 1 = dfsPotential st := by
  classical
  unfold dfsAdvanceStep dfsPotential
  cases hst : st.stack with
  | nil =>
    dsimp only
    split_ifs with h
    · right
      have hmem : st.unvisited.min' h ∈ st.unvisited := Finset.min'_mem _ h
      have hcard := Finset.card_erase_add_one hmem
      simp only [List.length_cons, List.length_nil]
      omega
    · left; rfl
  | cons v rest =>
    dsimp only
    split_ifs with h
    · right; simp only [List.length_cons]; omega
    · left; rfl

private lemma dfsAdvance_isFixedPoint {n : ℕ} (st : DFSState n)
    (hpot : dfsPotential st ≤ 2 * n) :
    dfsAdvanceStep (dfsAdvance st) = dfsAdvance st := by
  unfold dfsAdvance
  have hgen : ∀ k (s : DFSState n), dfsPotential s ≤ k →
      dfsAdvanceStep (dfsAdvanceStep^[k] s) = dfsAdvanceStep^[k] s := by
    intro k
    induction k with
    | zero =>
      intro s hs
      rcases dfsAdvanceStep_potential s with hfix | hdec
      · simpa using hfix
      · omega
    | succ k ih =>
      intro s hs
      rcases dfsAdvanceStep_potential s with hfix | hdec
      · have hfix_it : ∀ m, dfsAdvanceStep^[m] s = s := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply, hfix, ihm]
        rw [hfix_it, hfix]
      · rw [Function.iterate_succ_apply]
        exact ih (dfsAdvanceStep s) (by omega)
  exact hgen (2 * n) st hpot

private lemma dfsAdvanceStep_unvisited_card_le {n : ℕ} (st : DFSState n) :
    (dfsAdvanceStep st).unvisited.card ≤ st.unvisited.card := by
  unfold dfsAdvanceStep
  cases st.stack with
  | nil =>
    dsimp only
    split_ifs with h
    · exact Finset.card_erase_le
    · exact le_rfl
  | cons v rest => dsimp only; split_ifs <;> exact le_rfl

private lemma dfsAdvance_unvisited_card_le {n : ℕ} (st : DFSState n) :
    (dfsAdvance st).unvisited.card ≤ st.unvisited.card := by
  unfold dfsAdvance
  have : ∀ k, (dfsAdvanceStep^[k] st).unvisited.card ≤ st.unvisited.card := by
    intro k; induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (dfsAdvanceStep_unvisited_card_le _).trans ih
  exact this (2 * n)

/-- Structural invariant of DFS states on a graph `G`. -/
private structure DFSInv {n : ℕ} (G : SimpleGraph (Fin n)) (st : DFSState n) : Prop where
  nodup : st.stack.Nodup
  disj_es : Disjoint st.explored st.stack.toFinset
  disj_eu : Disjoint st.explored st.unvisited
  disj_su : Disjoint st.stack.toFinset st.unvisited
  cover : st.explored ∪ st.stack.toFinset ∪ st.unvisited = Finset.univ
  chain : st.stack.IsChain G.Adj
  explored_queried : ∀ v ∈ st.explored, ∀ u ∈ st.unvisited,
    ∃ hne : v ≠ u, mkSlot hne ∈ st.queried

private lemma dfsInv_init {n : ℕ} (G : SimpleGraph (Fin n)) : DFSInv G (dfsInit n) :=
  { nodup := List.nodup_nil
    disj_es := by simp [dfsInit]
    disj_eu := by simp [dfsInit]
    disj_su := by simp [dfsInit]
    cover := by simp [dfsInit]
    chain := List.isChain_nil
    explored_queried := fun _ hv ↦ by simp [dfsInit] at hv }

private lemma dfsInv_card_sum {n : ℕ} {G : SimpleGraph (Fin n)} {st : DFSState n}
    (hinv : DFSInv G st) :
    st.explored.card + st.stack.length + st.unvisited.card = n := by
  have hlen : st.stack.toFinset.card = st.stack.length := List.toFinset_card_of_nodup hinv.nodup
  have h1 := Finset.card_union_of_disjoint
    (Finset.disjoint_union_left.mpr ⟨hinv.disj_eu, hinv.disj_su⟩)
  rw [Finset.card_union_of_disjoint hinv.disj_es, hinv.cover, Finset.card_univ, Fintype.card_fin,
    hlen] at h1
  exact h1.symm

private lemma dfsInv_potential_le {n : ℕ} {G : SimpleGraph (Fin n)} {st : DFSState n}
    (hinv : DFSInv G st) : dfsPotential st ≤ 2 * n := by
  have hsum := dfsInv_card_sum hinv
  unfold dfsPotential; omega

private lemma dfsInv_advanceStep {n : ℕ} {G : SimpleGraph (Fin n)} {st : DFSState n}
    (hinv : DFSInv G st) : DFSInv G (dfsAdvanceStep st) := by
  classical
  unfold dfsAdvanceStep
  cases hst : st.stack with
  | nil =>
    dsimp only
    split_ifs with hne
    · set u := st.unvisited.min' hne
      have hu : u ∈ st.unvisited := Finset.min'_mem _ hne
      have hu_notE : u ∉ st.explored := Finset.disjoint_right.mp hinv.disj_eu hu
      refine
        { nodup := List.nodup_singleton u
          disj_es := by simp [hu_notE]
          disj_eu := Finset.disjoint_of_subset_right (Finset.erase_subset u _) hinv.disj_eu
          disj_su := by simp
          cover := ?_
          chain := List.isChain_singleton u
          explored_queried := fun v hv w hw ↦
            hinv.explored_queried v hv w (Finset.mem_of_mem_erase hw) }
      ext x
      have hx := (Finset.ext_iff.mp hinv.cover x).mpr (Finset.mem_univ x)
      simp only [hst, List.toFinset_nil, Finset.union_empty, Finset.mem_union] at hx
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
        Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_erase,
        Finset.mem_univ, iff_true]
      by_cases hxu : x = u
      · left; right; exact hxu
      · rcases hx with h | h
        · left; left; exact h
        · right; exact ⟨hxu, h⟩
    · exact hinv
  | cons v rest =>
    dsimp only
    split_ifs with hall
    · have hnd := List.nodup_cons.mp (hst ▸ hinv.nodup)
      have hv_notE : v ∉ st.explored :=
        Finset.disjoint_right.mp hinv.disj_es (by simp [hst])
      have hv_notU : v ∉ st.unvisited :=
        Finset.disjoint_left.mp hinv.disj_su (by simp [hst])
      refine
        { nodup := hnd.2
          disj_es := by
            rw [Finset.disjoint_insert_left]
            refine ⟨by simp [hnd.1], ?_⟩
            exact Finset.disjoint_of_subset_right
              (fun x hx ↦ by simp [hst, List.mem_toFinset.mp hx])
              hinv.disj_es
          disj_eu := Finset.disjoint_insert_left.mpr ⟨hv_notU, hinv.disj_eu⟩
          disj_su := Finset.disjoint_of_subset_left
            (fun x hx ↦ by simp [hst, List.mem_toFinset.mp hx]) hinv.disj_su
          cover := ?_
          chain := (hst ▸ hinv.chain).tail
          explored_queried := fun w hw u hu ↦ by
            rcases Finset.mem_insert.mp hw with rfl | hwE
            · exact hall u hu
            · exact hinv.explored_queried w hwE u hu }
      ext x
      have hx := (Finset.ext_iff.mp hinv.cover x).mpr (Finset.mem_univ x)
      simp only [hst, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
      tauto
    · exact hinv

private lemma dfsInv_advance {n : ℕ} {G : SimpleGraph (Fin n)} {st : DFSState n}
    (hinv : DFSInv G st) : DFSInv G (dfsAdvance st) := by
  unfold dfsAdvance
  have : ∀ k, DFSInv G (dfsAdvanceStep^[k] st) := by
    intro k; induction k with
    | zero => exact hinv
    | succ k ih => rw [Function.iterate_succ_apply']; exact dfsInv_advanceStep ih
  exact this (2 * n)

private noncomputable def dfsNextEdgeAux {n : ℕ}
    (eEquiv : Fin (Fintype.card (EdgeSlot n)) ≃ EdgeSlot n)
    (st' : DFSState n) : Option (EdgeSlot n) :=
  match st'.stack with
  | v :: _ =>
    let cands := st'.unvisited.filter fun u ↦ ∃ hne : v ≠ u, mkSlot hne ∉ st'.queried
    if h : cands.Nonempty then
      let u := cands.min' h
      let hne : v ≠ u := (Finset.mem_filter.mp (Finset.min'_mem cands h)).2.choose
      some (mkSlot hne)
    else
      let rem := Finset.univ \ st'.queried
      if hr : rem.Nonempty then
        some (eEquiv ((rem.image eEquiv.symm).min' (hr.image _)))
      else none
  | [] =>
    let rem := Finset.univ \ st'.queried
    if hr : rem.Nonempty then
      some (eEquiv ((rem.image eEquiv.symm).min' (hr.image _)))
    else none

/-- Next unqueried edge slot chosen deterministically from `st`. -/
private noncomputable def dfsNextEdge {n : ℕ}
    (eEquiv : Fin (Fintype.card (EdgeSlot n)) ≃ EdgeSlot n)
    (st : DFSState n) : Option (EdgeSlot n) :=
  dfsNextEdgeAux eEquiv (dfsAdvance st)

private noncomputable def dfsUpdateAux {n : ℕ} (st' : DFSState n) (e : EdgeSlot n) (ans : Bool) :
    DFSState n :=
  match st'.stack with
  | v :: rest =>
    @dite _ (ans = true ∧ ∃ u ∈ st'.unvisited, ∃ hne : v ≠ u, mkSlot hne = e)
      (Classical.propDecidable _)
      (fun h ↦
        let u := h.2.choose
        ⟨st'.explored, u :: v :: rest, st'.unvisited.erase u, insert e st'.queried⟩)
      (fun _ ↦ ⟨st'.explored, v :: rest, st'.unvisited, insert e st'.queried⟩)
  | [] =>
    ⟨st'.explored, [], st'.unvisited, insert e st'.queried⟩

/-- State update after receiving Boolean answer `ans` for edge slot `e`. -/
private noncomputable def dfsUpdate {n : ℕ} (st : DFSState n) (e : EdgeSlot n) (ans : Bool) :
    DFSState n :=
  dfsUpdateAux (dfsAdvance st) e ans

private lemma dfsNextEdge_isSome_and_notMem {n : ℕ}
    (eEquiv : Fin (Fintype.card (EdgeSlot n)) ≃ EdgeSlot n) (st : DFSState n)
    (hcard : st.queried.card < Fintype.card (EdgeSlot n)) :
    ∃ e : EdgeSlot n, dfsNextEdge eEquiv st = some e ∧ e ∉ st.queried := by
  classical
  set st' := dfsAdvance st with hst'_def
  have hq : st'.queried = st.queried := dfsAdvance_queried st
  have hrem_ne : (Finset.univ \ st'.queried).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (EdgeSlot n)) ⊆ st'.queried :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hge : Fintype.card (EdgeSlot n) ≤ st'.queried.card := by
      simpa using Finset.card_le_card hsub
    rw [hq] at hge
    omega
  rw [dfsNextEdge, ← hst'_def]
  unfold dfsNextEdgeAux
  cases hst : st'.stack with
  | nil =>
    dsimp only
    simp only [hrem_ne, ↓reduceDIte]
    set idx := ((Finset.univ \ st'.queried).image eEquiv.symm).min' (hrem_ne.image _)
    have hmem_im : idx ∈ (Finset.univ \ st'.queried).image eEquiv.symm := Finset.min'_mem _ _
    obtain ⟨e, he_rem, he_eq⟩ := Finset.mem_image.mp hmem_im
    refine ⟨eEquiv idx, rfl, ?_⟩
    rw [← he_eq, Equiv.apply_symm_apply, ← hq]
    exact (Finset.mem_sdiff.mp he_rem).2
  | cons v rest =>
    dsimp only
    split_ifs with hc
    · set cands := st'.unvisited.filter fun u ↦ ∃ hne : v ≠ u, mkSlot hne ∉ st'.queried
      set u := cands.min' hc
      have hu := (Finset.mem_filter.mp (Finset.min'_mem cands hc)).2
      refine ⟨mkSlot hu.choose, rfl, ?_⟩
      rw [← hq]; exact hu.choose_spec
    · set idx := ((Finset.univ \ st'.queried).image eEquiv.symm).min' (hrem_ne.image _)
      have hmem_im : idx ∈ (Finset.univ \ st'.queried).image eEquiv.symm := Finset.min'_mem _ _
      obtain ⟨e, he_rem, he_eq⟩ := Finset.mem_image.mp hmem_im
      refine ⟨eEquiv idx, rfl, ?_⟩
      rw [← he_eq, Equiv.apply_symm_apply, ← hq]
      exact (Finset.mem_sdiff.mp he_rem).2

private lemma dfsUpdate_queried {n : ℕ} (st : DFSState n) (e : EdgeSlot n) (ans : Bool) :
    (dfsUpdate st e ans).queried = insert e st.queried := by
  unfold dfsUpdate dfsUpdateAux
  cases (dfsAdvance st).stack with
  | nil => simp [dfsAdvance_queried]
  | cons v rest => dsimp only; split_ifs <;> simp [dfsAdvance_queried]

private lemma dfsUpdate_unvisited_card_le {n : ℕ} (st : DFSState n) (e : EdgeSlot n) (ans : Bool) :
    (dfsUpdate st e ans).unvisited.card ≤ st.unvisited.card := by
  have h1 := dfsAdvance_unvisited_card_le st
  unfold dfsUpdate dfsUpdateAux
  cases (dfsAdvance st).stack with
  | nil => exact h1
  | cons v rest =>
    dsimp only
    split_ifs
    · exact Finset.card_erase_le.trans h1
    · exact h1

private lemma dfsUpdate_explored {n : ℕ} (st : DFSState n) (e : EdgeSlot n) (ans : Bool) :
    (dfsUpdate st e ans).explored = (dfsAdvance st).explored := by
  unfold dfsUpdate dfsUpdateAux
  cases (dfsAdvance st).stack with
  | nil => rfl
  | cons v rest => dsimp only; split_ifs <;> rfl

private lemma dfsInv_update {n : ℕ} {G : SimpleGraph (Fin n)} {st : DFSState n}
    (hinv : DFSInv G st) (e : EdgeSlot n) :
    DFSInv G (dfsUpdate st e (graphEquivVec n G e)) := by
  classical
  have hinv' : DFSInv G (dfsAdvance st) := dfsInv_advance hinv
  unfold dfsUpdate
  generalize dfsAdvance st = st' at hinv' ⊢
  unfold dfsUpdateAux
  cases hstack : st'.stack with
  | nil =>
    dsimp only
    refine
      { nodup := List.nodup_nil
        disj_es := hstack ▸ hinv'.disj_es
        disj_eu := hinv'.disj_eu
        disj_su := hstack ▸ hinv'.disj_su
        cover := hstack ▸ hinv'.cover
        chain := List.isChain_nil
        explored_queried := fun v hv u hu ↦ by
          obtain ⟨hne, hmem⟩ := hinv'.explored_queried v hv u hu
          exact ⟨hne, Finset.mem_insert_of_mem hmem⟩ }
  | cons v rest =>
    dsimp only
    split_ifs with h
    · obtain ⟨hval, hu_ex⟩ := h
      set u := hu_ex.choose
      have hu_mem : u ∈ st'.unvisited := hu_ex.choose_spec.1
      obtain ⟨hne, hslot⟩ := hu_ex.choose_spec.2
      have hu_notE : u ∉ st'.explored := Finset.disjoint_right.mp hinv'.disj_eu hu_mem
      have hu_notS : u ∉ (v :: rest) := by
        intro hm
        have : u ∈ st'.stack.toFinset := by rw [hstack, List.mem_toFinset]; exact hm
        exact Finset.disjoint_left.mp hinv'.disj_su this hu_mem
      have hadj : G.Adj u v := by
        have hm : e.1 ∈ G.edgeSet := (graphEquivVec_apply_eq_true G e).mp hval
        rw [← hslot] at hm
        exact (G.mem_edgeSet.mp hm).symm
      refine
        { nodup := List.nodup_cons.mpr ⟨hu_notS, hstack ▸ hinv'.nodup⟩
          disj_es := by
            rw [List.toFinset_cons, Finset.disjoint_insert_right]
            exact ⟨hu_notE, hstack ▸ hinv'.disj_es⟩
          disj_eu := Finset.disjoint_of_subset_right (Finset.erase_subset u _) hinv'.disj_eu
          disj_su := by
            rw [List.toFinset_cons, Finset.disjoint_insert_left]
            exact ⟨Finset.notMem_erase u _,
              Finset.disjoint_of_subset_right (Finset.erase_subset u _) (hstack ▸ hinv'.disj_su)⟩
          cover := ?_
          chain := List.isChain_cons_cons.mpr ⟨hadj, hstack ▸ hinv'.chain⟩
          explored_queried := fun w hw z hz ↦ by
            obtain ⟨hneq, hmem⟩ := hinv'.explored_queried w hw z (Finset.mem_of_mem_erase hz)
            exact ⟨hneq, Finset.mem_insert_of_mem hmem⟩ }
      ext x
      have hx := (Finset.ext_iff.mp hinv'.cover x).mpr (Finset.mem_univ x)
      rw [hstack] at hx
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_univ, iff_true] at hx ⊢
      by_cases hxu : x = u
      · left; right; left; exact hxu
      · tauto
    · refine
        { nodup := hstack ▸ hinv'.nodup
          disj_es := hstack ▸ hinv'.disj_es
          disj_eu := hinv'.disj_eu
          disj_su := hstack ▸ hinv'.disj_su
          cover := hstack ▸ hinv'.cover
          chain := hstack ▸ hinv'.chain
          explored_queried := fun w hw z hz ↦ by
            obtain ⟨hneq, hmem⟩ := hinv'.explored_queried w hw z hz
            exact ⟨hneq, Finset.mem_insert_of_mem hmem⟩ }

/-- Run `k` steps of DFS driven by an edge-bit oracle `x : EdgeSlot n → Bool`. -/
private noncomputable def dfsRunOracle {n : ℕ}
    (eEquiv : Fin (Fintype.card (EdgeSlot n)) ≃ EdgeSlot n) (x : EdgeSlot n → Bool) :
    ℕ → DFSState n
  | 0 => dfsInit n
  | k + 1 =>
    let st := dfsRunOracle eEquiv x k
    match dfsNextEdge eEquiv st with
    | some e => dfsUpdate st e (x e)
    | none => st

/-- Run `k` steps of DFS driven by a pre-sampled bit stream `b : Fin M → Bool`. -/
private noncomputable def dfsRunBits {n : ℕ}
    (eEquiv : Fin (Fintype.card (EdgeSlot n)) ≃ EdgeSlot n)
    (b : Fin (Fintype.card (EdgeSlot n)) → Bool) :
    ℕ → DFSState n
  | 0 => dfsInit n
  | k + 1 =>
    let st := dfsRunBits eEquiv b k
    if hk : k < Fintype.card (EdgeSlot n) then
      match dfsNextEdge eEquiv st with
      | some e => dfsUpdate st e (b ⟨k, hk⟩)
      | none => st
    else st

private lemma dfsRunOracle_queried_card {n : ℕ}
    (eEquiv : Fin (Fintype.card (EdgeSlot n)) ≃ EdgeSlot n) (x : EdgeSlot n → Bool) :
    ∀ k ≤ Fintype.card (EdgeSlot n), (dfsRunOracle eEquiv x k).queried.card = k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hcard : (dfsRunOracle eEquiv x k).queried.card = k := ih (by omega)
    obtain ⟨e, he_some, he_not⟩ :=
      dfsNextEdge_isSome_and_notMem eEquiv (dfsRunOracle eEquiv x k) (by omega)
    simp only [dfsRunOracle, he_some, dfsUpdate_queried, Finset.card_insert_of_notMem he_not, hcard]

private lemma dfsRunBits_queried_card {n : ℕ}
    (eEquiv : Fin (Fintype.card (EdgeSlot n)) ≃ EdgeSlot n)
    (b : Fin (Fintype.card (EdgeSlot n)) → Bool) :
    ∀ k ≤ Fintype.card (EdgeSlot n), (dfsRunBits eEquiv b k).queried.card = k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hlt : k < Fintype.card (EdgeSlot n) := by omega
    have hcard : (dfsRunBits eEquiv b k).queried.card = k := ih (by omega)
    obtain ⟨e, he_some, he_not⟩ :=
      dfsNextEdge_isSome_and_notMem eEquiv (dfsRunBits eEquiv b k) (by omega)
    simp only [dfsRunBits, hlt, ↓reduceDIte, he_some, dfsUpdate_queried,
      Finset.card_insert_of_notMem he_not, hcard]

/-- The `t`-th edge slot queried during DFS on bit stream `b`. -/
private noncomputable def dfsEdgeAt {n : ℕ}
    (eEquiv : Fin (Fintype.card (EdgeSlot n)) ≃ EdgeSlot n)
    (b : Fin (Fintype.card (EdgeSlot n)) → Bool) (t : Fin (Fintype.card (EdgeSlot n))) :
    EdgeSlot n :=
  (dfsNextEdge_isSome_and_notMem eEquiv (dfsRunBits eEquiv b t.1)
    (by rw [dfsRunBits_queried_card eEquiv b t.1 t.2.le]; exact t.2)).choose

private lemma dfsEdgeAt_spec {n : ℕ}
    (eEquiv : Fin (Fintype.card (EdgeSlot n)) ≃ EdgeSlot n)
    (b : Fin (Fintype.card (EdgeSlot n)) → Bool) (t : Fin (Fintype.card (EdgeSlot n))) :
    dfsNextEdge eEquiv (dfsRunBits eEquiv b t.1) = some (dfsEdgeAt eEquiv b t) ∧
      dfsEdgeAt eEquiv b t ∉ (dfsRunBits eEquiv b t.1).queried :=
  (dfsNextEdge_isSome_and_notMem eEquiv (dfsRunBits eEquiv b t.1)
    (by rw [dfsRunBits_queried_card eEquiv b t.1 t.2.le]; exact t.2)).choose_spec

private lemma dfsEdgeAt_injective {n : ℕ}
    (eEquiv : Fin (Fintype.card (EdgeSlot n)) ≃ EdgeSlot n)
    (b : Fin (Fintype.card (EdgeSlot n)) → Bool) :
    Function.Injective (dfsEdgeAt eEquiv b) := by
  have hmem_le : ∀ {i j : ℕ}, i ≤ j →
      (dfsRunBits eEquiv b i).queried ⊆ (dfsRunBits eEquiv b j).queried := by
    intro i j hij
    induction hij with
    | refl => exact Finset.Subset.refl _
    | @step m _ ih =>
      refine ih.trans ?_
      simp only [dfsRunBits]
      split_ifs with hm
      · cases dfsNextEdge eEquiv (dfsRunBits eEquiv b m) with
        | none => exact Finset.Subset.refl _
        | some e => rw [dfsUpdate_queried]; exact Finset.subset_insert _ _
      · exact Finset.Subset.refl _
  have hmem_succ : ∀ t : Fin (Fintype.card (EdgeSlot n)),
      dfsEdgeAt eEquiv b t ∈ (dfsRunBits eEquiv b (t.1 + 1)).queried := fun t ↦ by
    have hsp := (dfsEdgeAt_spec eEquiv b t).1
    simp only [dfsRunBits, t.2, ↓reduceDIte, hsp, dfsUpdate_queried]
    exact Finset.mem_insert_self _ _
  intro t₁ t₂ hEq
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have hm : dfsEdgeAt eEquiv b t₁ ∈ (dfsRunBits eEquiv b t₂.1).queried :=
      hmem_le hlt (hmem_succ t₁)
    rw [hEq] at hm
    exact (dfsEdgeAt_spec eEquiv b t₂).2 hm
  · have hm : dfsEdgeAt eEquiv b t₂ ∈ (dfsRunBits eEquiv b t₁.1).queried :=
      hmem_le hlt (hmem_succ t₂)
    rw [← hEq] at hm
    exact (dfsEdgeAt_spec eEquiv b t₁).2 hm

/-- DFS encoding `x ↦ (answer at query 0, ..., answer at query M - 1)`. -/
private noncomputable def dfsEncode {n : ℕ}
    (eEquiv : Fin (Fintype.card (EdgeSlot n)) ≃ EdgeSlot n) (x : EdgeSlot n → Bool) :
    Fin (Fintype.card (EdgeSlot n)) → Bool := fun t ↦
  x ((dfsNextEdge_isSome_and_notMem eEquiv (dfsRunOracle eEquiv x t.1)
    (by rw [dfsRunOracle_queried_card eEquiv x t.1 t.2.le]; exact t.2)).choose)

/-- DFS decoding `b ↦ edge oracle` assigning `b t` to the `t`-th queried edge. -/
private noncomputable def dfsDecode {n : ℕ}
    (eEquiv : Fin (Fintype.card (EdgeSlot n)) ≃ EdgeSlot n)
    (b : Fin (Fintype.card (EdgeSlot n)) → Bool) : EdgeSlot n → Bool :=
  let eqv : Fin (Fintype.card (EdgeSlot n)) ≃ EdgeSlot n :=
    Equiv.ofBijective (dfsEdgeAt eEquiv b)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨dfsEdgeAt_injective eEquiv b, Fintype.card_fin _⟩)
  fun e ↦ b (eqv.symm e)

private lemma dfsRunBits_encode_eq {n : ℕ}
    (eEquiv : Fin (Fintype.card (EdgeSlot n)) ≃ EdgeSlot n) (x : EdgeSlot n → Bool) :
    ∀ k ≤ Fintype.card (EdgeSlot n),
      dfsRunBits eEquiv (dfsEncode eEquiv x) k = dfsRunOracle eEquiv x k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hlt : k < Fintype.card (EdgeSlot n) := by omega
    have hst : dfsRunBits eEquiv (dfsEncode eEquiv x) k = dfsRunOracle eEquiv x k := ih (by omega)
    obtain ⟨e, he_some, _⟩ := dfsNextEdge_isSome_and_notMem eEquiv (dfsRunOracle eEquiv x k)
      (by rw [dfsRunOracle_queried_card eEquiv x k (by omega)]; exact hlt)
    have hchoose : (dfsNextEdge_isSome_and_notMem eEquiv (dfsRunOracle eEquiv x k)
        (by rw [dfsRunOracle_queried_card eEquiv x k (by omega)]; exact hlt)).choose = e := by
      have h1 := (dfsNextEdge_isSome_and_notMem eEquiv (dfsRunOracle eEquiv x k)
        (by rw [dfsRunOracle_queried_card eEquiv x k (by omega)]; exact hlt)).choose_spec.1
      exact Option.some.inj (h1.symm.trans he_some)
    have hval : dfsEncode eEquiv x ⟨k, hlt⟩ = x e := congrArg x hchoose
    simp only [dfsRunBits, dfsRunOracle, hlt, ↓reduceDIte, hst, he_some, hval]

private lemma dfsRunOracle_decode_eq {n : ℕ}
    (eEquiv : Fin (Fintype.card (EdgeSlot n)) ≃ EdgeSlot n)
    (b : Fin (Fintype.card (EdgeSlot n)) → Bool) :
    ∀ k ≤ Fintype.card (EdgeSlot n),
      dfsRunOracle eEquiv (dfsDecode eEquiv b) k = dfsRunBits eEquiv b k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hlt : k < Fintype.card (EdgeSlot n) := by omega
    have hst : dfsRunOracle eEquiv (dfsDecode eEquiv b) k = dfsRunBits eEquiv b k := ih (by omega)
    let t : Fin (Fintype.card (EdgeSlot n)) := ⟨k, hlt⟩
    have hsp : dfsNextEdge eEquiv (dfsRunBits eEquiv b k) = some (dfsEdgeAt eEquiv b t) :=
      (dfsEdgeAt_spec eEquiv b t).1
    have hdec : dfsDecode eEquiv b (dfsEdgeAt eEquiv b t) = b t := by
      unfold dfsDecode
      set eqv : Fin (Fintype.card (EdgeSlot n)) ≃ EdgeSlot n :=
        Equiv.ofBijective (dfsEdgeAt eEquiv b)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨dfsEdgeAt_injective eEquiv b, Fintype.card_fin _⟩)
      have h1 : eqv t = dfsEdgeAt eEquiv b t := rfl
      rw [← h1, Equiv.symm_apply_apply]
    simp only [dfsRunOracle, dfsRunBits, hlt, ↓reduceDIte, hst, hsp]
    exact congrArg (dfsUpdate (dfsRunBits eEquiv b k) (dfsEdgeAt eEquiv b t)) hdec

private noncomputable def dfsEquiv {n : ℕ}
    (eEquiv : Fin (Fintype.card (EdgeSlot n)) ≃ EdgeSlot n) :
    (EdgeSlot n → Bool) ≃ (Fin (Fintype.card (EdgeSlot n)) → Bool) :=
  { toFun := dfsEncode eEquiv
    invFun := dfsDecode eEquiv
    left_inv := fun x ↦ by
      funext e
      set b := dfsEncode eEquiv x
      let eqv : Fin (Fintype.card (EdgeSlot n)) ≃ EdgeSlot n :=
        Equiv.ofBijective (dfsEdgeAt eEquiv b)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨dfsEdgeAt_injective eEquiv b, Fintype.card_fin _⟩)
      set t := eqv.symm e
      have ht_eq : dfsEdgeAt eEquiv b t = e := eqv.apply_symm_apply e
      have h1 : dfsDecode eEquiv b e = b t := rfl
      rw [h1]
      dsimp only [b, dfsEncode]
      have hst : dfsRunBits eEquiv (dfsEncode eEquiv x) t.1 = dfsRunOracle eEquiv x t.1 :=
        dfsRunBits_encode_eq eEquiv x t.1 t.2.le
      have hsp1 := (dfsEdgeAt_spec eEquiv (dfsEncode eEquiv x) t).1
      rw [hst] at hsp1
      have hsp2 := (dfsNextEdge_isSome_and_notMem eEquiv (dfsRunOracle eEquiv x t.1)
        (by rw [dfsRunOracle_queried_card eEquiv x t.1 t.2.le]; exact t.2)).choose_spec.1
      have hce : (dfsNextEdge_isSome_and_notMem eEquiv (dfsRunOracle eEquiv x t.1)
          (by rw [dfsRunOracle_queried_card eEquiv x t.1 t.2.le]; exact t.2)).choose = e :=
        (Option.some.inj (hsp2.symm.trans hsp1)).trans ht_eq
      rw [hce]
    right_inv := fun b ↦ by
      funext t
      dsimp only [dfsEncode]
      have hst : dfsRunOracle eEquiv (dfsDecode eEquiv b) t.1 = dfsRunBits eEquiv b t.1 :=
        dfsRunOracle_decode_eq eEquiv b t.1 t.2.le
      have hsp1 := (dfsEdgeAt_spec eEquiv b t).1
      have hsp2 := (dfsNextEdge_isSome_and_notMem eEquiv
        (dfsRunOracle eEquiv (dfsDecode eEquiv b) t.1)
        (by rw [dfsRunOracle_queried_card eEquiv _ t.1 t.2.le]; exact t.2)).choose_spec.1
      have hce : (dfsNextEdge_isSome_and_notMem eEquiv
          (dfsRunOracle eEquiv (dfsDecode eEquiv b) t.1)
          (by rw [dfsRunOracle_queried_card eEquiv _ t.1 t.2.le]; exact t.2)).choose =
          dfsEdgeAt eEquiv b t :=
        Option.some.inj (hsp2.symm.trans ((congrArg (dfsNextEdge eEquiv) hst).trans hsp1))
      rw [hce]
      unfold dfsDecode
      set eqv : Fin (Fintype.card (EdgeSlot n)) ≃ EdgeSlot n :=
        Equiv.ofBijective (dfsEdgeAt eEquiv b)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨dfsEdgeAt_injective eEquiv b, Fintype.card_fin _⟩)
      have h1 : eqv t = dfsEdgeAt eEquiv b t := rfl
      rw [← h1, Equiv.symm_apply_apply] }

private lemma vecWeight_eq_prod_dfsEquiv {n : ℕ}
    (eEquiv : Fin (Fintype.card (EdgeSlot n)) ≃ EdgeSlot n) (q : I) (x : EdgeSlot n → Bool) :
    vecWeight q x = ∏ t : Fin (Fintype.card (EdgeSlot n)),
      if dfsEquiv eEquiv x t then (q : ℝ) else 1 - (q : ℝ) := by
  set b := dfsEquiv eEquiv x
  let eqv : Fin (Fintype.card (EdgeSlot n)) ≃ EdgeSlot n :=
    Equiv.ofBijective (dfsEdgeAt eEquiv b)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨dfsEdgeAt_injective eEquiv b, Fintype.card_fin _⟩)
  rw [vecWeight_eq_prod, ← Equiv.prod_comp eqv]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have hval : x (eqv t) = b t := by
    have h1 : x = dfsDecode eEquiv b := ((dfsEquiv eEquiv).left_inv x).symm
    conv_lhs => rw [h1]
    unfold dfsDecode
    exact congrArg b (eqv.symm_apply_apply t)
  rw [hval]

/-- A graph `G` on `Fin n` has a simple path on `L` vertices. -/
@[expose] def HasSimplePath {n : ℕ} (G : SimpleGraph (Fin n)) (L : ℕ) : Prop :=
  ∃ l : List (Fin n), l.Nodup ∧ l.IsChain G.Adj ∧ l.length = L

private lemma hasSimplePath_of_ge {n : ℕ} {G : SimpleGraph (Fin n)} {l : List (Fin n)}
    (hnd : l.Nodup) (hch : l.IsChain G.Adj) {L : ℕ} (hlen : L ≤ l.length) :
    HasSimplePath G L :=
  ⟨l.take L, hnd.take, hch.take L, by rw [List.length_take]; omega⟩

/-- Core deterministic Krivelevich–Sudakov DFS implication: if `G` has no simple path on `L`
vertices and `m + L < n`, then among the first `t₀ = m * (n - m - L)` DFS queries at most `m + L`
answers are `true`. -/
private lemma dfs_true_count_le_of_not_hasSimplePath {n : ℕ}
    (eEquiv : Fin (Fintype.card (EdgeSlot n)) ≃ EdgeSlot n) {G : SimpleGraph (Fin n)}
    {m L : ℕ} (hno : ¬ HasSimplePath G L) (hmL : m + L < n)
    (ht₀_le : m * (n - m - L) ≤ Fintype.card (EdgeSlot n)) :
    ((Finset.univ.filter fun t : Fin (Fintype.card (EdgeSlot n)) ↦
        t.1 < m * (n - m - L) ∧ dfsEquiv eEquiv (graphEquivVec n G) t = true).card) ≤ m + L := by
  classical
  by_cases hm0 : m = 0
  · subst hm0; simp
  by_cases hL0 : L = 0
  · subst hL0; exfalso; exact hno ⟨[], List.nodup_nil, List.isChain_nil, rfl⟩
  have hpos_m : 0 < m := Nat.pos_of_ne_zero hm0
  have hn2 : 2 ≤ n := by omega
  let dSlot : EdgeSlot n := mkSlot (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by simp)
  set x := graphEquivVec n G
  set t₀ := m * (n - m - L)
  have hinv : ∀ k, DFSInv G (dfsRunOracle eEquiv x k) := by
    intro k; induction k with
    | zero => exact dfsInv_init G
    | succ k ih =>
      simp only [dfsRunOracle]
      cases dfsNextEdge eEquiv (dfsRunOracle eEquiv x k) with
      | none => exact ih
      | some e => exact dfsInv_update ih e
  have hstack_lt : ∀ st : DFSState n, DFSInv G st → st.stack.length < L := by
    intro st hs
    by_contra hge; push Not at hge
    exact hno (hasSimplePath_of_ge hs.nodup hs.chain hge)
  -- No state with `|queried| ≤ t₀` can have `|explored| = m`.
  have hne_m : ∀ st : DFSState n, DFSInv G st → st.queried.card ≤ t₀ → st.explored.card ≠ m := by
    intro st hs hq heq
    have hstk : st.stack.length < L := hstack_lt st hs
    have hsum := dfsInv_card_sum hs
    have hunv : n - m - L + 1 ≤ st.unvisited.card := by omega
    have hcard_prod : m * (n - m - L + 1) ≤ (st.explored ×ˢ st.unvisited).card := by
      rw [Finset.card_product, heq]
      exact Nat.mul_le_mul_left m hunv
    have hprod_le_q : (st.explored ×ˢ st.unvisited).card ≤ st.queried.card := by
      refine Finset.card_le_card_of_injOn
        (fun p ↦ if h : p.1 ≠ p.2 then mkSlot h else dSlot) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_product] at hp
        obtain ⟨hne, hmem⟩ := hs.explored_queried p.1 hp.1 p.2 hp.2
        simp only [Finset.mem_coe]
        split_ifs
        exact hmem
      · intro p₁ hp₁ p₂ hp₂ hEq
        simp only [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
        have h1 : p₁.1 ≠ p₁.2 := fun h ↦
          Finset.disjoint_left.mp hs.disj_eu hp₁.1 (h ▸ hp₁.2)
        have h2 : p₂.1 ≠ p₂.2 := fun h ↦
          Finset.disjoint_left.mp hs.disj_eu hp₂.1 (h ▸ hp₂.2)
        dsimp only at hEq
        split_ifs at hEq
        have hEq' := congrArg Subtype.val hEq
        rw [mkSlot_val, mkSlot_val, Sym2.eq_iff] at hEq'
        rcases hEq' with ⟨ha, hb⟩ | ⟨ha, _⟩
        · exact Prod.ext ha hb
        · exact False.elim (Finset.disjoint_left.mp hs.disj_eu hp₁.1 (ha ▸ hp₂.2))
    have : t₀ < m * (n - m - L + 1) := by
      dsimp only [t₀]; rw [Nat.mul_add, mul_one]; omega
    omega
  -- Prove by induction on `k ≤ t₀` that `(dfsRunOracle eEquiv x k).explored.card < m`.
  have hexp_lt : ∀ k ≤ t₀, (dfsRunOracle eEquiv x k).explored.card < m := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (dfsRunOracle eEquiv x 0).explored.card = 0 := rfl
      have hne0 := hne_m (dfsInit n) (dfsInv_init G) (by simp [dfsInit])
      simp only [dfsInit, Finset.card_empty] at hne0
      omega
    | succ k ih =>
      intro hk
      have hprev : (dfsRunOracle eEquiv x k).explored.card < m := ih (by omega)
      have hq_k : (dfsRunOracle eEquiv x k).queried.card = k :=
        dfsRunOracle_queried_card eEquiv x k (by omega)
      -- Advance step-by-step cannot cross `m` because `explored` increases by at most 1 per step.
      have hadv_lt : ∀ j : ℕ, (dfsAdvanceStep^[j] (dfsRunOracle eEquiv x k)).explored.card < m := by
        intro j
        induction j with
        | zero => exact hprev
        | succ j ihj =>
          rw [Function.iterate_succ_apply']
          set s := dfsAdvanceStep^[j] (dfsRunOracle eEquiv x k)
          have hs_inv : DFSInv G s := by
            have : ∀ r, DFSInv G (dfsAdvanceStep^[r] (dfsRunOracle eEquiv x k)) := by
              intro r; induction r with
              | zero => exact hinv k
              | succ r ihr => rw [Function.iterate_succ_apply']; exact dfsInv_advanceStep ihr
            exact this j
          have hs_q : (dfsAdvanceStep s).queried.card ≤ t₀ := by
            have : ∀ r, (dfsAdvanceStep^[r] (dfsRunOracle eEquiv x k)).queried =
                (dfsRunOracle eEquiv x k).queried := by
              intro r; induction r with
              | zero => rfl
              | succ r ihr => rw [Function.iterate_succ_apply', dfsAdvanceStep_queried, ihr]
            rw [dfsAdvanceStep_queried, this j, hq_k]; omega
          have hstep_le : (dfsAdvanceStep s).explored.card ≤ s.explored.card + 1 := by
            unfold dfsAdvanceStep
            cases s.stack with
            | nil => dsimp only; split_ifs <;> simp
            | cons v rest =>
              dsimp only; split_ifs
              · exact Finset.card_insert_le v s.explored
              · exact Nat.le_succ _
          have hne := hne_m (dfsAdvanceStep s) (dfsInv_advanceStep hs_inv) hs_q
          omega
      have hadv_eq : (dfsRunOracle eEquiv x (k + 1)).explored =
          (dfsAdvance (dfsRunOracle eEquiv x k)).explored := by
        simp only [dfsRunOracle]
        obtain ⟨e, he_some, _⟩ := dfsNextEdge_isSome_and_notMem eEquiv (dfsRunOracle eEquiv x k)
          (by omega)
        rw [he_some, dfsUpdate_explored]
      rw [hadv_eq]
      exact hadv_lt (2 * n)
  -- At every step `k < t₀`, `dfsAdvance (dfsRunOracle k)` has nonempty `unvisited`, so a `true`
  -- answer strictly decreases `unvisited.card`.
  have hunv_drop : ∀ k ≤ t₀,
      (Finset.univ.filter fun t : Fin (Fintype.card (EdgeSlot n)) ↦
          t.1 < k ∧ dfsEquiv eEquiv x t = true).card +
        (dfsRunOracle eEquiv x k).unvisited.card ≤ n := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [dfsRunOracle, dfsInit]
    | succ k ih =>
      intro hk
      have hlt : k < Fintype.card (EdgeSlot n) := by omega
      have hih := ih (by omega)
      have hst_adv_inv : DFSInv G (dfsAdvance (dfsRunOracle eEquiv x k)) :=
        dfsInv_advance (hinv k)
      have hst_adv_exp : (dfsAdvance (dfsRunOracle eEquiv x k)).explored.card < m := by
        have hadv_eq : (dfsRunOracle eEquiv x (k + 1)).explored =
            (dfsAdvance (dfsRunOracle eEquiv x k)).explored := by
          simp only [dfsRunOracle]
          obtain ⟨e, he_some, _⟩ := dfsNextEdge_isSome_and_notMem eEquiv (dfsRunOracle eEquiv x k)
            (by rw [dfsRunOracle_queried_card eEquiv x k (by omega)]; exact hlt)
          rw [he_some, dfsUpdate_explored]
        rw [← hadv_eq]; exact hexp_lt (k + 1) hk
      have hst_adv_stk : (dfsAdvance (dfsRunOracle eEquiv x k)).stack.length < L :=
        hstack_lt _ hst_adv_inv
      have hst_adv_sum := dfsInv_card_sum hst_adv_inv
      have hunv_ne : (dfsAdvance (dfsRunOracle eEquiv x k)).unvisited.Nonempty :=
        Finset.card_pos.mp (by omega)
      have hfix : dfsAdvanceStep (dfsAdvance (dfsRunOracle eEquiv x k)) =
          dfsAdvance (dfsRunOracle eEquiv x k) :=
        dfsAdvance_isFixedPoint _ (dfsInv_potential_le (hinv k))
      let tk : Fin (Fintype.card (EdgeSlot n)) := ⟨k, hlt⟩
      have hfilt_split :
          (Finset.univ.filter fun t : Fin (Fintype.card (EdgeSlot n)) ↦
              t.1 < k + 1 ∧ dfsEquiv eEquiv x t = true).card =
            (Finset.univ.filter fun t : Fin (Fintype.card (EdgeSlot n)) ↦
              t.1 < k ∧ dfsEquiv eEquiv x t = true).card +
            (if dfsEquiv eEquiv x tk = true then 1 else 0) := by
        have hdisj : Disjoint
            (Finset.univ.filter fun t : Fin (Fintype.card (EdgeSlot n)) ↦
              t.1 < k ∧ dfsEquiv eEquiv x t = true)
            (Finset.univ.filter fun t : Fin (Fintype.card (EdgeSlot n)) ↦
              t.1 = k ∧ dfsEquiv eEquiv x t = true) := by
          rw [Finset.disjoint_left]; intro t h1 h2
          have := (Finset.mem_filter.mp h1).2.1
          have := (Finset.mem_filter.mp h2).2.1; omega
        have hun : (Finset.univ.filter fun t : Fin (Fintype.card (EdgeSlot n)) ↦
              t.1 < k + 1 ∧ dfsEquiv eEquiv x t = true) =
            (Finset.univ.filter fun t : Fin (Fintype.card (EdgeSlot n)) ↦
              t.1 < k ∧ dfsEquiv eEquiv x t = true) ∪
            (Finset.univ.filter fun t : Fin (Fintype.card (EdgeSlot n)) ↦
              t.1 = k ∧ dfsEquiv eEquiv x t = true) := by
          ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h1) with h | h
            · exact Or.inl ⟨h, h2⟩
            · exact Or.inr ⟨h, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by omega, h2⟩
        rw [hun, Finset.card_union_of_disjoint hdisj]
        congr 1
        by_cases hval : dfsEquiv eEquiv x tk = true
        · simp only [hval, ↓reduceIte]
          have hsing : (Finset.univ.filter fun t : Fin (Fintype.card (EdgeSlot n)) ↦
              t.1 = k ∧ dfsEquiv eEquiv x t = true) = {tk} := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff, tk]
            constructor
            · rintro ⟨h1, _⟩; exact h1
            · rintro rfl; exact ⟨rfl, hval⟩
          rw [hsing, Finset.card_singleton]
        · have hemp : (Finset.univ.filter fun t : Fin (Fintype.card (EdgeSlot n)) ↦
              t.1 = k ∧ dfsEquiv eEquiv x t = true) = ∅ := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            intro h1 h2
            have : t = tk := Fin.ext h1
            exact hval (this ▸ h2)
          rw [hemp, Finset.card_empty]
          simp [hval]
      rw [hfilt_split]
      by_cases hval : dfsEquiv eEquiv x tk = true
      · simp only [hval, ↓reduceIte]
        -- Since `st'` is a fixed point with nonempty `unvisited`, `st'.stack = v :: rest` and
        -- `dfsNextEdge` picks `mkSlot hne` with `u ∈ st'.unvisited`.
        set st' := dfsAdvance (dfsRunOracle eEquiv x k) with hst'_def
        cases hstk : st'.stack with
        | nil =>
          exfalso
          have h1 := congrArg DFSState.stack hfix
          unfold dfsAdvanceStep at h1
          simp only [hstk, hunv_ne, ↓reduceDIte] at h1
          simp at h1
        | cons v rest =>
          set cands := st'.unvisited.filter fun u ↦ ∃ hne : v ≠ u, mkSlot hne ∉ st'.queried
          have hcands_ne : cands.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hall : ∀ u ∈ st'.unvisited, ∃ hne : v ≠ u, mkSlot hne ∈ st'.queried := by
              intro u hu
              have hne : v ≠ u := fun heq ↦
                Finset.disjoint_left.mp hst_adv_inv.disj_su (by simp [hstk]) (heq ▸ hu)
              refine ⟨hne, ?_⟩
              by_contra hnot
              have hm : u ∈ cands := Finset.mem_filter.mpr ⟨hu, hne, hnot⟩
              rw [hemp] at hm; exact Finset.notMem_empty _ hm
            have h1 := congrArg DFSState.stack hfix
            unfold dfsAdvanceStep at h1
            rw [hstk] at h1
            dsimp only at h1
            split_ifs at h1
            have := congrArg List.length h1
            simp at this
          set u₀ := cands.min' hcands_ne
          have hu₀_mem : u₀ ∈ cands := Finset.min'_mem cands hcands_ne
          have hu₀_unv : u₀ ∈ st'.unvisited := (Finset.mem_filter.mp hu₀_mem).1
          have hu₀_ne : v ≠ u₀ := (Finset.mem_filter.mp hu₀_mem).2.choose
          have hnext_eq : dfsNextEdge eEquiv (dfsRunOracle eEquiv x k) = some (mkSlot hu₀_ne) := by
            rw [dfsNextEdge, ← hst'_def]
            unfold dfsNextEdgeAux
            rw [hstk]
            dsimp only
            split_ifs with hc'
            · rfl
            · exact absurd hcands_ne hc'
          have hxe_true : x (mkSlot hu₀_ne) = true := by
            have hch := (dfsNextEdge_isSome_and_notMem eEquiv (dfsRunOracle eEquiv x k)
              (by rw [dfsRunOracle_queried_card eEquiv x k (by omega)]; exact hlt)).choose_spec.1
            have hval' : x ((dfsNextEdge_isSome_and_notMem eEquiv (dfsRunOracle eEquiv x k)
                (by rw [dfsRunOracle_queried_card eEquiv x k (by omega)]; exact hlt)).choose) =
                true :=
              hval
            rwa [Option.some.inj (hch.symm.trans hnext_eq)] at hval'
          have hrun_eq : (dfsRunOracle eEquiv x (k + 1)).unvisited.card + 1 ≤
              (dfsRunOracle eEquiv x k).unvisited.card := by
            simp only [dfsRunOracle, hnext_eq]
            rw [dfsUpdate, ← hst'_def]
            unfold dfsUpdateAux
            rw [hstk]
            dsimp only
            have hcond : x (mkSlot hu₀_ne) = true ∧
                ∃ u ∈ st'.unvisited, ∃ hne : v ≠ u, mkSlot hne = mkSlot hu₀_ne :=
              ⟨hxe_true, u₀, hu₀_unv, hu₀_ne, rfl⟩
            rw [dite_eq_left hcond]
            dsimp only
            have hcard_er :
                (st'.unvisited.erase hcond.2.choose).card + 1 = st'.unvisited.card :=
              Finset.card_erase_add_one hcond.2.choose_spec.1
            have hle_adv := dfsAdvance_unvisited_card_le (dfsRunOracle eEquiv x k)
            rw [← hst'_def] at hle_adv
            omega
          omega
      · have hzero : (if dfsEquiv eEquiv x tk = true then 1 else 0) = 0 := by simp [hval]
        rw [hzero, add_zero]
        have hle_step : (dfsRunOracle eEquiv x (k + 1)).unvisited.card ≤
            (dfsRunOracle eEquiv x k).unvisited.card := by
          simp only [dfsRunOracle]
          cases dfsNextEdge eEquiv (dfsRunOracle eEquiv x k) with
          | none => exact le_rfl
          | some e => exact dfsUpdate_unvisited_card_le _ _ _
        omega
  have h1 := hunv_drop t₀ le_rfl
  have h2 := hexp_lt t₀ le_rfl
  have h3 := hstack_lt _ (hinv t₀)
  have hsum := dfsInv_card_sum (hinv t₀)
  change (Finset.univ.filter fun t : Fin (Fintype.card (EdgeSlot n)) ↦
      t.1 < t₀ ∧ dfsEquiv eEquiv x t = true).card ≤ m + L
  omega

/-- Bernoulli `PMF Bool` with parameter `q ∈ [0, 1]`. -/
private noncomputable def berPMF (q : I) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal (q : ℝ) else ENNReal.ofReal (1 - (q : ℝ))) (by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add q.2.1 (sub_nonneg.mpr q.2.2), add_sub_cancel, ENNReal.ofReal_one])

private lemma dfs_mean_poly_le {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1) :
    (1 + (3 / 16) * ε₀) ≤ (1 - ε₀ / 100) * (1 - (3 / 16) * ε₀) * (1 + ε₀ / 2) := by
  have hε2 : ε₀ ^ 2 ≤ ε₀ := by nlinarith
  have hε3 : ε₀ ^ 3 ≤ ε₀ ^ 2 := by nlinarith
  nlinarith

private lemma dfs_chernoff_poly_le {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1) :
    (1 + (1 / 8) * ε₀) ≤ (1 - ε₀ / 32) * (1 + (3 / 16) * ε₀) := by
  have hε2 : ε₀ ^ 2 ≤ ε₀ := by nlinarith
  nlinarith

/-- **Round 1 (Krivelevich–Sudakov)**: for `0 < ε₀ ≤ 1` and `p₁ = (1 + ε₀ / 2) / n`, the failure
probability that `G(Fin n, p₁)` lacks a simple path on `⌊(ε₀² / 48) n⌋` vertices decays
exponentially in `n`. -/
theorem prob_not_hasSimplePath_le {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1)
    {n : ℕ} (hn_large : (1000 : ℝ) / ε₀ ^ 3 ≤ (n : ℝ)) :
    let p₁ : I := ⟨(1 + ε₀ / 2) / (n : ℝ), by
      have hn1000 : (1000 : ℝ) ≤ (n : ℝ) := by
        have h1 : ε₀ ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1
        have h2 : (1000 : ℝ) ≤ 1000 / ε₀ ^ 3 := by
          rw [le_div_iff₀ (pow_pos hε0 3)]; nlinarith
        linarith
      constructor
      · positivity
      · rw [div_le_one (by linarith)]; linarith⟩
    (SimpleGraph.binomialRandom (Fin n) p₁).real
        {G | ¬ HasSimplePath G ⌊(ε₀ ^ 2 / 48) * (n : ℝ)⌋₊} ≤
      Real.exp (-(ε₀ ^ 3 / 12288) * (n : ℝ)) := by
  classical
  intro p₁
  have hn1000 : (1000 : ℝ) ≤ (n : ℝ) := by
    have h1 : ε₀ ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1
    have h2 : (1000 : ℝ) ≤ 1000 / ε₀ ^ 3 := by
      rw [le_div_iff₀ (pow_pos hε0 3)]; nlinarith
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h1_le : (1 : ℝ) ≤ (ε₀ ^ 3 / 1000) * (n : ℝ) := by
    have h := (div_le_iff₀ (pow_pos hε0 3)).mp hn_large
    linarith
  set m := ⌊(ε₀ / 6) * (n : ℝ)⌋₊ with hm_def
  set L := ⌊(ε₀ ^ 2 / 48) * (n : ℝ)⌋₊ with hL_def
  set t₀ := m * (n - m - L) with ht₀_def
  have hm_le : (m : ℝ) ≤ (ε₀ / 6) * (n : ℝ) := Nat.floor_le (by positivity)
  have hm_ge : (ε₀ / 6) * (n : ℝ) - 1 ≤ (m : ℝ) := (Nat.sub_one_lt_floor _).le
  have hL_le : (L : ℝ) ≤ (ε₀ ^ 2 / 48) * (n : ℝ) := Nat.floor_le (by positivity)
  have hmL_lt : m + L < n := by
    have hr : (m : ℝ) + (L : ℝ) < (n : ℝ) := by
      have hε2 : ε₀ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    exact_mod_cast hr
  have ht₀_le : t₀ ≤ Fintype.card (EdgeSlot n) := by
    rw [card_edgeSlot]
    have hm_le_6 : 6 * m ≤ n := by
      have : (6 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by nlinarith
      exact_mod_cast this
    have hn4 : 4 ≤ n := by exact_mod_cast (show (4 : ℝ) ≤ (n : ℝ) by linarith)
    have h1 : 2 * t₀ ≤ n * (n - 1) := by
      have hle1 : t₀ ≤ m * n := Nat.mul_le_mul_left m (by omega)
      have hle2 : 2 * (m * n) ≤ n * (n - 1) := by
        have h2m : 2 * m ≤ n - 1 := by omega
        calc 2 * (m * n) = (2 * m) * n := by ring
          _ ≤ (n - 1) * n := Nat.mul_le_mul_right n h2m
          _ = n * (n - 1) := mul_comm _ _
      omega
    rw [Nat.choose_two_right]
    omega
  -- Push forward to i.i.d. Bernoulli(p₁) product PMF via `dfsEquiv`.
  let eEquiv : Fin (Fintype.card (EdgeSlot n)) ≃ EdgeSlot n := (Fintype.equivFin (EdgeSlot n)).symm
  let P : PMF (Fin (Fintype.card (EdgeSlot n)) → Bool) :=
    Cslib.Probability.PMF.pi (fun _ ↦ berPMF p₁)
  let score : Fin (Fintype.card (EdgeSlot n)) → Bool → ℝ := fun t b ↦
    if t.1 < t₀ ∧ b = true then 1 else 0
  have hmean : ∑ t : Fin (Fintype.card (EdgeSlot n)), ∑ b : Bool,
      (berPMF p₁ b).toReal * score t b = (t₀ : ℝ) * (p₁ : ℝ) := by
    have hterm : ∀ t : Fin (Fintype.card (EdgeSlot n)),
        ∑ b : Bool, (berPMF p₁ b).toReal * score t b = if t.1 < t₀ then (p₁ : ℝ) else 0 := by
      intro t
      simp only [Fintype.sum_bool, berPMF, PMF.ofFintype_apply, score, ↓reduceIte,
        Bool.false_eq_true, and_true, and_false, mul_zero, add_zero]
      split_ifs
      · rw [ENNReal.toReal_ofReal p₁.2.1, mul_one]
      · simp
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    congr 1
    have hcard :
        (Finset.univ.filter fun t : Fin (Fintype.card (EdgeSlot n)) ↦ t.1 < t₀).card = t₀ := by
      conv_rhs => rw [← Finset.card_range t₀]
      refine Finset.card_bij (fun (t : Fin (Fintype.card (EdgeSlot n))) _ ↦ t.1) ?_ ?_ ?_
      · intro t ht; exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
      · intro t₁ _ t₂ _ hEq; exact Fin.ext hEq
      · intro j hj
        have hjl : j < t₀ := Finset.mem_range.mp hj
        exact ⟨⟨j, lt_of_lt_of_le hjl ht₀_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl⟩, rfl⟩
    exact_mod_cast hcard
  set μ : ℝ := (t₀ : ℝ) * (p₁ : ℝ)
  have hμ_ge : (ε₀ / 6) * (1 + (3 / 16) * ε₀) * (n : ℝ) ≤ μ := by
    have hm_lo : (ε₀ / 6) * (1 - ε₀ / 100) * (n : ℝ) ≤ (m : ℝ) := by
      have hε23 : ε₀ ^ 3 / 1000 ≤ ε₀ ^ 2 / 600 := by
        have h0 : 0 ≤ ε₀ ^ 2 := sq_nonneg ε₀
        have h1 : ε₀ ^ 3 ≤ ε₀ ^ 2 := by nlinarith
        linarith
      have h1_le' : (1 : ℝ) ≤ (ε₀ ^ 2 / 600) * (n : ℝ) :=
        h1_le.trans (mul_le_mul_of_nonneg_right hε23 hn_pos.le)
      linarith
    have hrem_eq : ((n - m - L : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) - (L : ℝ) := by
      have hsub1 : m + L ≤ n := hmL_lt.le
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have hrem_lo : (1 - (3 / 16) * ε₀) * (n : ℝ) ≤ ((n - m - L : ℕ) : ℝ) := by
      rw [hrem_eq]
      have hε2 : ε₀ ^ 2 ≤ ε₀ := by nlinarith
      have hL_le' : (L : ℝ) ≤ (ε₀ / 48) * (n : ℝ) :=
        hL_le.trans (mul_le_mul_of_nonneg_right (by linarith) hn_pos.le)
      linarith
    have hprod_lo := dfs_mean_poly_le hε0 hε1
    have ht₀_r : (t₀ : ℝ) = (m : ℝ) * ((n - m - L : ℕ) : ℝ) := by push_cast [ht₀_def]; rfl
    have hμ_eq : μ = ((m : ℝ) * ((n - m - L : ℕ) : ℝ)) * ((1 + ε₀ / 2) / (n : ℝ)) := by
      rw [show μ = (t₀ : ℝ) * (p₁ : ℝ) from rfl, ht₀_r]
    rw [hμ_eq]
    have hfactor1 : (ε₀ / 6) * (1 - ε₀ / 100) * (1 - (3 / 16) * ε₀) * (n : ℝ) ^ 2 ≤
        (m : ℝ) * ((n - m - L : ℕ) : ℝ) := by
      have hnn1 : 0 ≤ (ε₀ / 6) * (1 - ε₀ / 100) * (n : ℝ) := by
        exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hn_pos.le
      have hnn2 : 0 ≤ (1 - (3 / 16) * ε₀) * (n : ℝ) :=
        mul_nonneg (by linarith) hn_pos.le
      have hmul := mul_le_mul hm_lo hrem_lo hnn2 (by positivity)
      linarith
    have hmul2 := mul_le_mul_of_nonneg_right hfactor1
      (show 0 ≤ (1 + ε₀ / 2) / (n : ℝ) by positivity)
    have hsimp : (ε₀ / 6) * (1 - ε₀ / 100) * (1 - (3 / 16) * ε₀) * (n : ℝ) ^ 2 *
        ((1 + ε₀ / 2) / (n : ℝ)) =
        (ε₀ / 6) * ((1 - ε₀ / 100) * (1 - (3 / 16) * ε₀) * (1 + ε₀ / 2)) * (n : ℝ) := by
      field_simp
    rw [hsimp] at hmul2
    have hmul3 : (ε₀ / 6) * (1 + (3 / 16) * ε₀) * (n : ℝ) ≤
        (ε₀ / 6) * ((1 - ε₀ / 100) * (1 - (3 / 16) * ε₀) * (1 + ε₀ / 2)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_lo (by linarith)) hn_pos.le
    exact hmul3.trans hmul2
  have hmL_le_chernoff : (m : ℝ) + (L : ℝ) ≤ (1 - ε₀ / 32) * μ := by
    have h1 : (m : ℝ) + (L : ℝ) ≤ (ε₀ / 6) * (1 + (1 / 8) * ε₀) * (n : ℝ) := by
      have heq : (ε₀ / 6) * (n : ℝ) + (ε₀ ^ 2 / 48) * (n : ℝ) =
          (ε₀ / 6) * (1 + (1 / 8) * ε₀) * (n : ℝ) := by ring
      linarith
    have h2 := dfs_chernoff_poly_le hε0 hε1
    have h3 : (ε₀ / 6) * (1 + (1 / 8) * ε₀) * (n : ℝ) ≤
        (1 - ε₀ / 32) * ((ε₀ / 6) * (1 + (3 / 16) * ε₀) * (n : ℝ)) := by
      have heq : (1 - ε₀ / 32) * ((ε₀ / 6) * (1 + (3 / 16) * ε₀) * (n : ℝ)) =
          (ε₀ / 6) * ((1 - ε₀ / 32) * (1 + (3 / 16) * ε₀)) * (n : ℝ) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by linarith)) hn_pos.le
    have h4 : (1 - ε₀ / 32) * ((ε₀ / 6) * (1 + (3 / 16) * ε₀) * (n : ℝ)) ≤ (1 - ε₀ / 32) * μ :=
      mul_le_mul_of_nonneg_left hμ_ge (by linarith)
    linarith
  have hprob_le_pmf :
      (SimpleGraph.binomialRandom (Fin n) p₁).real {G | ¬ HasSimplePath G L} ≤
        (P.toOuterMeasure {b | ∑ t, score t (b t) ≤ (1 - ε₀ / 32) * μ}).toReal := by
    rw [binomialRandom_real_eq_sum p₁, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hP_val : ∀ b : Fin (Fintype.card (EdgeSlot n)) → Bool,
        (P b).toReal = ∏ t : Fin (Fintype.card (EdgeSlot n)),
          if b t then (p₁ : ℝ) else 1 - (p₁ : ℝ) := by
      intro b
      simp only [P, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      cases b t <;> simp [berPMF, ENNReal.toReal_ofReal p₁.2.1,
        ENNReal.toReal_ofReal (sub_nonneg.mpr p₁.2.2)]
    simp_rw [hP_val]
    let eqvG : SimpleGraph (Fin n) ≃ (Fin (Fintype.card (EdgeSlot n)) → Bool) :=
      (graphEquivVec n).trans (dfsEquiv eEquiv)
    rw [← Equiv.sum_comp eqvG]
    refine Finset.sum_le_sum fun G _ ↦ ?_
    have hw_eq : vecWeight p₁ (graphEquivVec n G) =
        ∏ t : Fin (Fintype.card (EdgeSlot n)),
          if eqvG G t then (p₁ : ℝ) else 1 - (p₁ : ℝ) :=
      vecWeight_eq_prod_dfsEquiv eEquiv p₁ (graphEquivVec n G)
    by_cases hG : ¬ HasSimplePath G L
    · have hG_mem : G ∈ {G | ¬ HasSimplePath G L} := hG
      simp only [hG_mem, ↓reduceIte]
      have hcnt := dfs_true_count_le_of_not_hasSimplePath eEquiv hG hmL_lt ht₀_le
      have hsum_eq : ∑ t : Fin (Fintype.card (EdgeSlot n)), score t (eqvG G t) =
          ((Finset.univ.filter fun t : Fin (Fintype.card (EdgeSlot n)) ↦
            t.1 < t₀ ∧ eqvG G t = true).card : ℝ) := by
        simp only [score, Finset.sum_boole]
      have hmem : eqvG G ∈ {b | ∑ t, score t (b t) ≤ (1 - ε₀ / 32) * μ} := by
        change ∑ t, score t (eqvG G t) ≤ (1 - ε₀ / 32) * μ
        rw [hsum_eq]
        exact (show ((Finset.univ.filter fun t : Fin (Fintype.card (EdgeSlot n)) ↦
            t.1 < t₀ ∧ eqvG G t = true).card : ℝ) ≤ (m : ℝ) + (L : ℝ) by exact_mod_cast hcnt).trans
          hmL_le_chernoff
      simp only [hmem, hw_eq, ↓reduceIte, le_rfl]
    · have hG_not : G ∉ {G | ¬ HasSimplePath G L} := hG
      simp only [hG_not, ↓reduceIte]
      split_ifs
      · exact Finset.prod_nonneg fun t _ ↦ by
          cases eqvG G t <;> simp [p₁.2.1, sub_nonneg.mpr p₁.2.2]
      · exact le_rfl
  have hchernoff := Cslib.Probability.PMF.pi_sum_le_one_sub_mul (fun _ ↦ berPMF p₁) score
    (fun t b _ ↦ by dsimp only [score]; split_ifs <;> norm_num) (μ := μ) (δ := ε₀ / 32)
    hmean.symm.le (by positivity)
  have hexp_le : -((ε₀ / 32) ^ 2 * μ / 2) ≤ -(ε₀ ^ 3 / 12288) * (n : ℝ) := by
    have hμ_lo2 : (ε₀ / 6) * (n : ℝ) ≤ μ := by
      have h1 : (ε₀ / 6) * (n : ℝ) ≤ (ε₀ / 6) * (1 + (3 / 16) * ε₀) * (n : ℝ) := by
        have hstep := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + (3 / 16) * ε₀ by linarith)
            (show (0 : ℝ) ≤ ε₀ / 6 by linarith)) hn_pos.le
        simpa only [mul_one] using hstep
      exact h1.trans hμ_ge
    have hmul : (ε₀ / 32) ^ 2 * ((ε₀ / 6) * (n : ℝ)) / 2 ≤ (ε₀ / 32) ^ 2 * μ / 2 := by
      gcongr
    have heq : (ε₀ / 32) ^ 2 * ((ε₀ / 6) * (n : ℝ)) / 2 = (ε₀ ^ 3 / 12288) * (n : ℝ) := by ring
    linarith
  exact hprob_le_pmf.trans (hchernoff.trans (Real.exp_le_exp.mpr hexp_le))

end KrivelevichSudakovDFS

end Papers.arxiv_2304_12303
