module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad T. Anaqreh, Boglárka G. -Tóth, Tamás
   Vinkó, "Exact Methods for the Longest Induced Cycle Problem", arXiv:2311.15899,
   https://arxiv.org/abs/2311.15899. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import Papers.arxiv_2311_15899.Defs

import Mathlib.Tactic.Abel

/-!
# Structural Theorems on Induced, Chordless, and Isometric Cycles (`arXiv:2311.15899`)

This module establishes the structural graph-theoretic equivalences underlying the integer linear
programs and algorithms in Ahmad T. Anaqreh, Boglárka G. -Tóth, and Tamás Vinkó,
*"Exact Methods for the Longest Induced Cycle Problem"* (`arXiv:2311.15899`).

## Main results

- `Papers.arxiv_2311_15899.isInducedCycleVerts_iff_connected_twoRegular`: a vertex subset `S`
  induces a cycle iff `G.induce S` is connected and `2`-regular.
- `Papers.arxiv_2311_15899.hasInducedCycle_iff_exists_isInducedCycleVerts`: equivalence with
  `SimpleGraph.HasInducedCycle`.
- `Papers.arxiv_2311_15899.isInducedCycleVerts_iff_exists_chordless_cycle`: equivalence with
  `SimpleGraph.Walk.IsCycle` and `SimpleGraph.Walk.IsChordless`.
- `Papers.arxiv_2311_15899.eq_of_cycle_subset_isInducedCycleVerts`: no cycle can be a proper
  subset of an induced cycle.
- `Papers.arxiv_2311_15899.two_le_card_cutEdges_of_isInducedCycleVerts`: every proper cut of an
  induced cycle crosses at least two cycle edges.
- `Papers.arxiv_2311_15899.exists_inducedCycleComponent_of_isInducedCycleUnion`: every nonempty
  `2`-regular induced subgraph contains an isolated induced cycle component.
- `Papers.arxiv_2311_15899.isChordless_of_isIsometricCycle`,
  `Papers.arxiv_2311_15899.hasInducedCycle_of_hasIsometricCycle`, and
  `Papers.arxiv_2311_15899.longestIsometricCycleLen_le_longestInducedCycleLen`: every isometric
  cycle is an induced cycle (`main.tex:95, 404, 498`).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2311_15899

section CycleAPI

variable {V : Type*} {G : SimpleGraph V}

private lemma walk_getElem_edges {u v : V} (p : G.Walk u v) {i : ℕ} (hi : i < p.length) :
    p.edges[i]'(by simpa using hi) = s(p.getVert i, p.getVert (i + 1)) := by
  rw [Walk.getElem_edges_eq_edge_getElem_darts]
  have hi' : i < p.darts.length := by simpa using hi
  change s((p.darts[i]'hi').fst, (p.darts[i]'hi').snd) = _
  rw [Walk.fst_darts_getElem hi', Walk.snd_darts_getElem hi', List.getElem_dropLast,
    List.getElem_tail, Walk.support_getElem_eq_getVert, Walk.support_getElem_eq_getVert]

private lemma isCycle_getVert_inj {u : V} {c : G.Walk u u} (hc : c.IsCycle) {a b : ℕ}
    (ha : a < c.length) (hb : b < c.length) (hab : c.getVert a = c.getVert b) : a = b := by
  have hm3 : 3 ≤ c.length := hc.three_le_length
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  have hlen_tail : c.support.tail.length = c.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have hget_tail : ∀ j (hj : j < c.length), c.support.tail[j]'(by omega) = c.getVert (j + 1) := by
    intro j hj
    rw [List.getElem_tail, Walk.support_getElem_eq_getVert]
  have hlast : c.support.tail[c.length - 1]'(by omega) = c.getVert 0 := by
    rw [hget_tail (c.length - 1) (by omega), show c.length - 1 + 1 = c.length by omega,
      Walk.getVert_length, Walk.getVert_zero]
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb0 : b = 0
    · exact hb0.symm
    · have h2 : c.support.tail[b - 1]'(by omega) = c.getVert b := by
        rw [hget_tail (b - 1) (by omega), show b - 1 + 1 = b by omega]
      have := (List.Nodup.getElem_inj_iff hnodup).mp (hlast.trans (hab.trans h2.symm))
      omega
  · by_cases hb0 : b = 0
    · subst hb0
      have h1 : c.support.tail[a - 1]'(by omega) = c.getVert a := by
        rw [hget_tail (a - 1) (by omega), show a - 1 + 1 = a by omega]
      have := (List.Nodup.getElem_inj_iff hnodup).mp (h1.trans (hab.trans hlast.symm))
      omega
    · have h1 : c.support.tail[a - 1]'(by omega) = c.getVert a := by
        rw [hget_tail (a - 1) (by omega), show a - 1 + 1 = a by omega]
      have h2 : c.support.tail[b - 1]'(by omega) = c.getVert b := by
        rw [hget_tail (b - 1) (by omega), show b - 1 + 1 = b by omega]
      have := (List.Nodup.getElem_inj_iff hnodup).mp (h1.trans (hab.trans h2.symm))
      omega

private lemma exists_adj_mem_notMem_of_walk {W : Type*} {H : SimpleGraph W} {T : Set W}
    {a b : W} (p : H.Walk a b) (ha : a ∈ T) (hb : b ∉ T) :
    ∃ x ∈ T, ∃ y ∉ T, H.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v w hadj q ih =>
    by_cases hv : v ∈ T
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

/-- Every finite connected `2`-regular simple graph has at least `3` vertices and is isomorphic
to `cycleGraph (Fintype.card W)`. -/
private lemma nonempty_iso_cycleGraph_of_connected_twoRegular {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected) (hreg : H.IsRegularOfDegree 2) :
    3 ≤ Fintype.card W ∧ Nonempty (cycleGraph (Fintype.card W) ≃g H) := by
  classical
  have hnot_acyc : ¬ H.IsAcyclic := fun hacyc ↦ by
    have htree : H.IsTree := ⟨hconn, hacyc⟩
    have hedge : H.edgeFinset.card + 1 = Fintype.card W := htree.card_edgeFinset
    have hsum : ∑ v : W, H.degree v = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
    have hsum2 : ∑ v : W, H.degree v = 2 * Fintype.card W := by
      have : ∑ _v : W, (2 : ℕ) = Fintype.card W * 2 := by simp
      calc ∑ v : W, H.degree v = ∑ _v : W, 2 := Finset.sum_congr rfl fun v _ ↦ hreg v
        _ = Fintype.card W * 2 := this
        _ = 2 * Fintype.card W := mul_comm _ _
    omega
  rw [isAcyclic_iff_forall_not_isCycle] at hnot_acyc
  push Not at hnot_acyc
  obtain ⟨v₀, c, hc⟩ := hnot_acyc
  set m := c.length
  have hm3 : 3 ≤ m := hc.three_le_length
  have : NeZero m := ⟨by omega⟩
  let f : Fin m → W := fun i ↦ c.getVert (i.val + 1)
  have hf_inj : Function.Injective f := fun i j heq ↦ by
    have hlt : ∀ k : Fin m, k.val < c.support.tail.length := fun k ↦ by
      rw [List.length_tail, Walk.length_support]; omega
    have hget : ∀ k : Fin m, c.support.tail[k.val]'(hlt k) = f k := fun k ↦ by
      rw [List.getElem_tail, Walk.support_getElem_eq_getVert]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hc.support_nodup).mp
      ((hget i).trans (heq.trans (hget j).symm)))
  have hval_add : ∀ i : Fin m, (i + 1).val = if i.val + 1 = m then 0 else i.val + 1 := fun i ↦ by
    rw [Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hf_adj : ∀ i : Fin m, H.Adj (f i) (f (i + 1)) := fun i ↦ by
    by_cases hlast : i.val + 1 = m
    · have h0 : f i = c.getVert 0 := by
        simp only [f, hlast, m, Walk.getVert_length, Walk.getVert_zero]
      have h1 : f (i + 1) = c.getVert 1 := by simp only [f, hval_add i, hlast, ↓reduceIte, zero_add]
      rw [h0, h1]; exact c.adj_getVert_succ (by omega)
    · have h1 : (i + 1).val = i.val + 1 := by simp [hval_add i, hlast]
      simpa only [f, h1] using c.adj_getVert_succ (show i.val + 1 < c.length by omega)
  have hf_adj_prev : ∀ i : Fin m, H.Adj (f i) (f (i - 1)) := fun i ↦ by
    simpa only [sub_add_cancel] using (hf_adj (i - 1)).symm
  have hnbr : ∀ (i : Fin m) (w : W), H.Adj (f i) w → w = f (i + 1) ∨ w = f (i - 1) := by
    intro i w hadj
    have hab : f (i + 1) ≠ f (i - 1) := fun h ↦ by
      have hstep : i + 1 + 1 = i := by rw [hf_inj h, sub_add_cancel]
      have hv := congrArg Fin.val hstep
      rw [hval_add (i + 1), hval_add i] at hv
      split_ifs at hv <;> omega
    have hsub : ({f (i + 1), f (i - 1)} : Finset W) ⊆ H.neighborFinset (f i) := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (mem_neighborFinset H _ _).mpr (hf_adj i)
      · rw [Finset.mem_singleton.mp hx']; exact (mem_neighborFinset H _ _).mpr (hf_adj_prev i)
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [card_neighborFinset_eq_degree, hreg (f i), Finset.card_pair hab])
    have hw : w ∈ ({f (i + 1), f (i - 1)} : Finset W) :=
      heq.symm ▸ (mem_neighborFinset H _ _).mpr hadj
    exact (Finset.mem_insert.mp hw).imp id Finset.mem_singleton.mp
  have hf_surj : Function.Surjective f := fun u ↦ by
    by_contra hu
    obtain ⟨p⟩ := hconn (f 0) u
    obtain ⟨_, ⟨i, rfl⟩, y, hy, hxy⟩ :=
      exists_adj_mem_notMem_of_walk (T := Set.range f) p ⟨0, rfl⟩ hu
    exact (hnbr i y hxy).elim (fun h ↦ hy ⟨i + 1, h.symm⟩) (fun h ↦ hy ⟨i - 1, h.symm⟩)
  let eEquiv : Fin m ≃ W := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hm_card : m = Fintype.card W := by simpa [Fintype.card_fin] using Fintype.card_congr eEquiv
  have h1val : (1 : Fin m).val = 1 := by
    rw [Fin.val_one' m, Nat.mod_eq_of_lt (by omega)]
  have hrel : ∀ a b : Fin m, H.Adj (f a) (f b) ↔ (cycleGraph m).Adj a b := by
    intro a b
    rw [cycleGraph_adj']
    constructor
    · intro hab
      rcases hnbr a (f b) hab with h1 | h2
      · right
        have hb : b = a + 1 := hf_inj h1
        rw [hb, add_sub_cancel_left, h1val]
      · left
        have hb : b = a - 1 := hf_inj h2
        rw [hb, sub_sub_cancel, h1val]
    · rintro (h1 | h2)
      · have hsub1 : a - b = 1 := Fin.ext (h1.trans h1val.symm)
        have hb : b = a - 1 := by rw [← hsub1]; abel
        rw [hb]; exact hf_adj_prev a
      · have hsub1 : b - a = 1 := Fin.ext (h2.trans h1val.symm)
        have hb : b = a + 1 := by rw [← hsub1]; abel
        rw [hb]; exact hf_adj a
  let iso : cycleGraph m ≃g H :=
    { toEquiv := eEquiv
      map_rel_iff' := fun {a b} ↦ hrel a b }
  exact ⟨hm_card ▸ hm3, ⟨hm_card ▸ iso⟩⟩

/-- `S` induces a cycle iff `G.induce S` is connected and `2`-regular. -/
theorem isInducedCycleVerts_iff_connected_twoRegular [DecidableRel G.Adj] {S : Finset V} :
    IsInducedCycleVerts G S ↔
      (G.induce (S : Set V)).Connected ∧ (G.induce (S : Set V)).IsRegularOfDegree 2 := by
  rw [isInducedCycleVerts_iff]
  constructor
  · rintro ⟨h3, ⟨e⟩⟩
    have hconn : (cycleGraph S.card).Connected := by
      have h1 : S.card = (S.card - 1) + 1 := by omega
      rw [h1]
      exact connected_cycleGraph_add_one
    have hreg : (cycleGraph S.card).IsRegularOfDegree 2 := by
      have hdeg_all : ∀ (k : ℕ), 3 ≤ k → (cycleGraph k).IsRegularOfDegree 2 := by
        intro k hk
        obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
        intro v
        exact cycleGraph_degree_three_le
      exact hdeg_all S.card h3
    refine ⟨{ preconnected := fun a b ↦ ?_, nonempty := ⟨e ⟨0, by omega⟩⟩ }, ?_⟩
    · obtain ⟨p⟩ := hconn.preconnected (e.symm a) (e.symm b)
      have hmap : (G.induce (S : Set V)).Reachable (e (e.symm a)) (e (e.symm b)) :=
        ⟨p.map e.toHom⟩
      simpa using hmap
    · intro v
      have hd : (G.induce (S : Set V)).degree (e (e.symm v)) =
          (cycleGraph S.card).degree (e.symm v) := e.degree_eq (e.symm v)
      rw [e.apply_symm_apply] at hd
      rw [hd, hreg (e.symm v)]
  · rintro ⟨hconn, hreg⟩
    obtain ⟨h3, ⟨e⟩⟩ := nonempty_iso_cycleGraph_of_connected_twoRegular hconn hreg
    have hcard : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
    exact ⟨hcard ▸ h3, ⟨hcard ▸ e⟩⟩

theorem IsInducedCycleVerts.connected {S : Finset V} (h : IsInducedCycleVerts G S) :
    (G.induce (S : Set V)).Connected := by
  classical
  exact (isInducedCycleVerts_iff_connected_twoRegular.mp h).1

theorem IsInducedCycleVerts.isInducedCycleUnion [DecidableRel G.Adj] {S : Finset V}
    (h : IsInducedCycleVerts G S) :
    IsInducedCycleUnion G S :=
  isInducedCycleUnion_iff.mpr (isInducedCycleVerts_iff_connected_twoRegular.mp h).2

/-- Bridge to `SimpleGraph.HasInducedCycle` (from `PaperLib`). -/
theorem hasInducedCycle_iff_exists_isInducedCycleVerts {k : ℕ} (hk : 3 ≤ k) :
    G.HasInducedCycle k ↔ ∃ S : Finset V, IsInducedCycleVerts G S ∧ S.card = k := by
  classical
  simp only [isInducedCycleVerts_iff]
  constructor
  · rintro ⟨f⟩
    let S : Finset V := Finset.univ.image f
    have hcard : S.card = k := by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
    have hmem : ∀ i : Fin k, f i ∈ (S : Set V) := fun i ↦
      Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i))
    let g : Fin k → (S : Set V) := fun i ↦ ⟨f i, hmem i⟩
    have hginj : Function.Injective g := fun i j hij ↦ f.injective (congrArg Subtype.val hij)
    have hgsurj : Function.Surjective g := by
      rintro ⟨v, hv⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      exact ⟨i, rfl⟩
    let e : cycleGraph k ≃g G.induce (S : Set V) :=
      { toEquiv := Equiv.ofBijective g ⟨hginj, hgsurj⟩
        map_rel_iff' := fun {a b} ↦ f.map_adj_iff }
    exact ⟨S, ⟨by omega, ⟨hcard.symm ▸ e⟩⟩, hcard⟩
  · rintro ⟨S, ⟨_, ⟨e⟩⟩, hcard⟩
    have e' : cycleGraph k ≃g G.induce (S : Set V) := hcard ▸ e
    exact ⟨(Embedding.induce (S : Set V)).comp e'.toEmbedding⟩

/-- Every vertex in a cycle `c` has at least two distinct neighbors in `c.support.toFinset`. -/
private lemma two_le_degree_induce_of_isCycle [DecidableEq V] [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (v : (c.support.toFinset : Set V)) :
    2 ≤ (G.induce (c.support.toFinset : Set V)).degree v := by
  classical
  have hm3 : 3 ≤ c.length := hc.three_le_length
  have h0l : c.getVert 0 = c.getVert c.length :=
    (Walk.getVert_zero c).trans (Walk.getVert_length c).symm
  have hmem : v.1 ∈ c.support := List.mem_toFinset.mp (Finset.mem_coe.mp v.2)
  obtain ⟨k, hvk, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
  obtain ⟨i, hi, hvi⟩ : ∃ i < c.length, c.getVert i = v.1 := by
    by_cases hkl : k = c.length
    · exact ⟨0, by omega, h0l.trans (hkl ▸ hvk)⟩
    · exact ⟨k, by omega, hvk⟩
  let inext : ℕ := if i + 1 = c.length then 0 else i + 1
  let iprev : ℕ := if i = 0 then c.length - 1 else i - 1
  have hnext_lt : inext < c.length := by dsimp [inext]; split_ifs <;> omega
  have hprev_lt : iprev < c.length := by dsimp [iprev]; split_ifs <;> omega
  have hne_idx : inext ≠ iprev := by dsimp [inext, iprev]; split_ifs <;> omega
  have hadj_next : G.Adj v.1 (c.getVert inext) := by
    rw [← hvi]
    dsimp [inext]
    split_ifs with hlast
    · have h := c.adj_getVert_succ hi
      rw [hlast, ← h0l] at h
      exact h
    · exact c.adj_getVert_succ hi
  have hadj_prev : G.Adj v.1 (c.getVert iprev) := by
    rw [← hvi]
    dsimp [iprev]
    split_ifs with hzero
    · subst hzero
      have h := (c.adj_getVert_succ (show c.length - 1 < c.length by omega)).symm
      rw [show c.length - 1 + 1 = c.length by omega, ← h0l] at h
      exact h
    · have h := (c.adj_getVert_succ (show i - 1 < c.length by omega)).symm
      rwa [show i - 1 + 1 = i by omega] at h
  let w₁ : (c.support.toFinset : Set V) :=
    ⟨c.getVert inext, Finset.mem_coe.mpr (List.mem_toFinset.mpr (Walk.getVert_mem_support c _))⟩
  let w₂ : (c.support.toFinset : Set V) :=
    ⟨c.getVert iprev, Finset.mem_coe.mpr (List.mem_toFinset.mpr (Walk.getVert_mem_support c _))⟩
  have hwne : w₁ ≠ w₂ :=
    fun h ↦ hne_idx (isCycle_getVert_inj hc hnext_lt hprev_lt (congrArg Subtype.val h))
  have hsub : ({w₁, w₂} : Finset (c.support.toFinset : Set V)) ⊆
      (G.induce (c.support.toFinset : Set V)).neighborFinset v := by
    intro w hw
    rw [mem_neighborFinset]
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hadj_next
    · rw [Finset.mem_singleton.mp hw']
      exact hadj_prev
  calc 2 = ({w₁, w₂} : Finset (c.support.toFinset : Set V)).card := (Finset.card_pair hwne).symm
    _ ≤ ((G.induce (c.support.toFinset : Set V)).neighborFinset v).card := Finset.card_le_card hsub
    _ = (G.induce (c.support.toFinset : Set V)).degree v := rfl

/-- No cycle in `G` (chordless or not) can be a proper subset of an induced cycle vertex set. -/
theorem eq_of_cycle_subset_isInducedCycleVerts [DecidableEq V] {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) {S : Finset V} (hS : IsInducedCycleVerts G S)
    (hsub : c.support.toFinset ⊆ S) :
    c.support.toFinset = S := by
  classical
  let T : Finset V := c.support.toFinset
  have hregS : (G.induce (S : Set V)).IsRegularOfDegree 2 :=
    isInducedCycleUnion_iff.mp hS.isInducedCycleUnion
  have hconnS : (G.induce (S : Set V)).Connected := hS.connected
  have hclosed : ∀ x ∈ T, ∀ y ∈ S, G.Adj x y → y ∈ T := by
    intro x hx y hy hxy
    have hdegT : 2 ≤ (G.induce (T : Set V)).degree ⟨x, Finset.mem_coe.mpr hx⟩ :=
      two_le_degree_induce_of_isCycle hc ⟨x, Finset.mem_coe.mpr hx⟩
    have hdegS : (G.induce (S : Set V)).degree ⟨x, Finset.mem_coe.mpr (hsub hx)⟩ = 2 :=
      hregS ⟨x, Finset.mem_coe.mpr (hsub hx)⟩
    let emb : ↥(T : Set V) → ↥(S : Set V) :=
      fun z ↦ ⟨z.1, Finset.mem_coe.mpr (hsub (Finset.mem_coe.mp z.2))⟩
    let imgT : Finset ↥(S : Set V) :=
      ((G.induce (T : Set V)).neighborFinset ⟨x, Finset.mem_coe.mpr hx⟩).image emb
    have himg_sub : imgT ⊆ (G.induce (S : Set V)).neighborFinset
        ⟨x, Finset.mem_coe.mpr (hsub hx)⟩ := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      have hxw : G.Adj x w.1 := (mem_neighborFinset (G.induce (T : Set V)) _ _).mp hw
      exact (mem_neighborFinset (G.induce (S : Set V)) _ _).mpr hxw
    have himg_card : imgT.card = (G.induce (T : Set V)).degree ⟨x, Finset.mem_coe.mpr hx⟩ := by
      rw [Finset.card_image_of_injective]
      · rfl
      · intro a b hab
        exact Subtype.ext (congrArg (fun z : ↥(S : Set V) ↦ z.1) hab)
    have heq : imgT = (G.induce (S : Set V)).neighborFinset ⟨x, Finset.mem_coe.mpr (hsub hx)⟩ :=
      Finset.eq_of_subset_of_card_le himg_sub
        (by rw [card_neighborFinset_eq_degree, hdegS, himg_card]; exact hdegT)
    have hy_mem : (⟨y, Finset.mem_coe.mpr hy⟩ : ↥(S : Set V)) ∈ imgT := by
      rw [heq, mem_neighborFinset]
      exact hxy
    obtain ⟨w, _, hwEq⟩ := Finset.mem_image.mp hy_mem
    have : w.1 = y := congrArg (fun z : ↥(S : Set V) ↦ z.1) hwEq
    rw [← this]
    exact Finset.mem_coe.mp w.2
  refine Finset.Subset.antisymm hsub fun y hy ↦ ?_
  by_contra hyT
  have huT : u ∈ T := List.mem_toFinset.mpr c.start_mem_support
  obtain ⟨p⟩ := hconnS.preconnected ⟨u, Finset.mem_coe.mpr (hsub huT)⟩ ⟨y, Finset.mem_coe.mpr hy⟩
  obtain ⟨x, hx, z, hz, hxz⟩ := exists_adj_mem_notMem_of_walk
    (T := {w : ↥(S : Set V) | w.1 ∈ T}) p huT hyT
  exact hz (hclosed x.1 hx z.1 (Finset.mem_coe.mp z.2) hxz)

/-- Every vertex in a chordless cycle `c` has degree at most `2` in `G.induce c.support.toFinset`.
-/
private lemma degree_induce_le_two_of_isCycle_isChordless [DecidableEq V] [DecidableRel G.Adj]
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) (hch : c.IsChordless)
    (v : (c.support.toFinset : Set V)) :
    (G.induce (c.support.toFinset : Set V)).degree v ≤ 2 := by
  classical
  have hm3 : 3 ≤ c.length := hc.three_le_length
  have h0l : c.getVert 0 = c.getVert c.length :=
    (Walk.getVert_zero c).trans (Walk.getVert_length c).symm
  have hmem : v.1 ∈ c.support := List.mem_toFinset.mp (Finset.mem_coe.mp v.2)
  obtain ⟨k, hvk, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
  obtain ⟨i, hi, hvi⟩ : ∃ i < c.length, c.getVert i = v.1 := by
    by_cases hkl : k = c.length
    · exact ⟨0, by omega, h0l.trans (hkl ▸ hvk)⟩
    · exact ⟨k, by omega, hvk⟩
  let inext : ℕ := if i + 1 = c.length then 0 else i + 1
  let iprev : ℕ := if i = 0 then c.length - 1 else i - 1
  let w₁ : (c.support.toFinset : Set V) :=
    ⟨c.getVert inext, Finset.mem_coe.mpr (List.mem_toFinset.mpr (Walk.getVert_mem_support c _))⟩
  let w₂ : (c.support.toFinset : Set V) :=
    ⟨c.getVert iprev, Finset.mem_coe.mpr (List.mem_toFinset.mpr (Walk.getVert_mem_support c _))⟩
  have hsub : (G.induce (c.support.toFinset : Set V)).neighborFinset v ⊆ {w₁, w₂} := by
    intro w hw
    have hadj : G.Adj v.1 w.1 :=
      (mem_neighborFinset (G.induce (c.support.toFinset : Set V)) v w).mp hw
    have hw_sup : w.1 ∈ c.support := List.mem_toFinset.mp (Finset.mem_coe.mp w.2)
    have hedge : s(v.1, w.1) ∈ c.edges := hch.mem_edges hmem hw_sup hadj
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hedge
    have hj_len : j < c.length := by simpa [Walk.length_edges] using hj
    have hje' : s(c.getVert j, c.getVert (j + 1)) = s(v.1, w.1) := by
      rw [← walk_getElem_edges c hj_len, hje]
    rw [Sym2.eq_iff] at hje'
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hje' with ⟨hjv, hjw⟩ | ⟨hjw, hjv⟩
    · have hji : j = i := isCycle_getVert_inj hc hj_len hi (hjv.trans hvi.symm)
      subst hji
      left
      apply Subtype.ext
      rw [← hjw]
      dsimp [w₁, inext]
      split_ifs with hlast
      · rw [hlast, ← h0l]
      · rfl
    · have hj1 : (if j + 1 = c.length then 0 else j + 1) = i := by
        apply isCycle_getVert_inj hc (by split_ifs <;> omega) hi
        split_ifs with hlast
        · exact h0l.trans (hlast ▸ hjv.trans hvi.symm)
        · exact hjv.trans hvi.symm
      right
      apply Subtype.ext
      rw [← hjw]
      dsimp [w₂, iprev]
      have hj_eq : j = iprev := by
        dsimp [iprev]
        split_ifs at hj1 ⊢ <;> omega
      rw [hj_eq]
  calc (G.induce (c.support.toFinset : Set V)).degree v
      = ((G.induce (c.support.toFinset : Set V)).neighborFinset v).card := rfl
    _ ≤ ({w₁, w₂} : Finset _).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-- A vertex subset `S` induces a cycle iff it is the support of a chordless simple cycle in `G`.
-/
theorem isInducedCycleVerts_iff_exists_chordless_cycle [DecidableEq V] {S : Finset V} :
    IsInducedCycleVerts G S ↔
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.IsChordless ∧ c.support.toFinset = S := by
  classical
  constructor
  · intro hS
    obtain ⟨h3, ⟨e⟩⟩ := isInducedCycleVerts_iff.mp hS
    let m := S.card - 3
    have hm : m + 3 = S.card := by omega
    let e' : cycleGraph (m + 3) ≃g G.induce (S : Set V) := hm ▸ e
    let f : cycleGraph (m + 3) ↪g G := (Embedding.induce (S : Set V)).comp e'.toEmbedding
    let c₀ : (cycleGraph (m + 3)).Walk 0 0 := cycleGraph.cycle m
    let c : G.Walk (f 0) (f 0) := c₀.map f.toHom
    refine ⟨f 0, c, cycleGraph.isCycle_cycle.map f.injective, ?_, ?_⟩
    · rw [Walk.isChordless_iff_forall_mem_edges]
      intro a b ha hb hab
      rw [Walk.support_map, List.mem_map] at ha hb
      obtain ⟨i, _, rfl⟩ := ha
      obtain ⟨j, _, rfl⟩ := hb
      have hij : (cycleGraph (m + 3)).Adj i j := f.map_adj_iff.mp hab
      have hedge₀ : s(i, j) ∈ c₀.edges := by
        have hstep : ∀ x : Fin (m + 3), s(x, x - 1) ∈ c₀.edges := by
          intro x
          by_cases hx0 : x.val = 0
          · have hx : x = 0 := Fin.ext hx0
            subst hx
            have hlt0 : 0 < c₀.length := by rw [cycleGraph.length_cycle]; omega
            have h0 : s(c₀.getVert 0, c₀.getVert 1) ∈ c₀.edges := by
              rw [← walk_getElem_edges c₀ hlt0]
              exact List.getElem_mem _
            have hv0 : c₀.getVert 0 = (0 : Fin (m + 3)) := Walk.getVert_zero c₀
            have hv1 : c₀.getVert 1 = (0 : Fin (m + 3)) - 1 := by
              rw [cycleGraph.getVert_cycle (by omega)]
              ext
              simp [Nat.mod_eq_of_lt (by omega : m + 2 < m + 3)]
            simpa [hv0, hv1] using h0
          · let r : ℕ := m + 3 - x.val
            have hr_lt : r < c₀.length := by
              rw [cycleGraph.length_cycle]; dsimp [r]; omega
            have hmem_e : s(c₀.getVert r, c₀.getVert (r + 1)) ∈ c₀.edges := by
              rw [← walk_getElem_edges c₀ hr_lt]
              exact List.getElem_mem _
            have hvr : c₀.getVert r = x := by
              rw [cycleGraph.getVert_cycle (by omega)]
              ext
              dsimp [r]
              rw [Nat.sub_sub_self (by omega), Nat.mod_eq_of_lt x.isLt]
            have hvr1 : c₀.getVert (r + 1) = x - 1 := by
              rw [cycleGraph.getVert_cycle (by omega)]
              ext
              dsimp [r]
              have hsub : m + 3 - (m + 3 - x.val + 1) = x.val - 1 := by omega
              rw [hsub, Nat.mod_eq_of_lt (by omega)]
              have h1 : (1 : Fin (m + 3)).val = 1 := by simp
              rw [Fin.sub_def, h1]
              change x.val - 1 = (m + 3 - 1 + x.val) % (m + 3)
              have hadd : m + 3 - 1 + x.val = (m + 3) + (x.val - 1) := by omega
              rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            simpa [hvr, hvr1] using hmem_e
        rw [cycleGraph_adj] at hij
        rcases hij with h1 | h2
        · have hj : j = i - 1 := by rw [← h1]; abel
          rw [hj]; exact hstep i
        · have hi : i = j - 1 := by rw [← h2]; abel
          rw [hi, Sym2.eq_swap]; exact hstep j
      rw [Walk.edges_map, List.mem_map]
      exact ⟨s(i, j), hedge₀, rfl⟩
    · ext v
      simp only [List.mem_toFinset, Walk.support_map, List.mem_map, c]
      constructor
      · rintro ⟨i, -, rfl⟩
        exact Finset.mem_coe.mp (e' i).2
      · intro hv
        refine ⟨e'.symm ⟨v, Finset.mem_coe.mpr hv⟩, cycleGraph.mem_support_cycle _, ?_⟩
        change (e' (e'.symm ⟨v, Finset.mem_coe.mpr hv⟩)).1 = v
        simp
  · rintro ⟨u, c, hc, hch, rfl⟩
    rw [isInducedCycleVerts_iff_connected_twoRegular]
    refine ⟨?_, fun v ↦ le_antisymm
      (degree_induce_le_two_of_isCycle_isChordless hc hch v)
      (two_le_degree_induce_of_isCycle hc v)⟩
    have hreach_start : ∀ v : (c.support.toFinset : Set V),
        (G.induce (c.support.toFinset : Set V)).Reachable
          ⟨u, Finset.mem_coe.mpr (List.mem_toFinset.mpr c.start_mem_support)⟩ v := by
      intro ⟨v, hv⟩
      have hv_sup : v ∈ c.support := List.mem_toFinset.mp (Finset.mem_coe.mp hv)
      obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hv_sup
      have hind : ∀ t ≤ c.length,
          (G.induce (c.support.toFinset : Set V)).Reachable
            ⟨u, Finset.mem_coe.mpr (List.mem_toFinset.mpr c.start_mem_support)⟩
            ⟨c.getVert t,
              Finset.mem_coe.mpr (List.mem_toFinset.mpr (c.getVert_mem_support t))⟩ := by
        intro t ht
        induction t with
        | zero =>
          have h0 : c.getVert 0 = u := Walk.getVert_zero c
          exact ⟨Walk.nil.copy rfl (Subtype.ext h0.symm)⟩
        | succ t ih =>
          have hprev := ih (by omega)
          have hadj : (G.induce (c.support.toFinset : Set V)).Adj
              ⟨c.getVert t, Finset.mem_coe.mpr (List.mem_toFinset.mpr (c.getVert_mem_support t))⟩
              ⟨c.getVert (t + 1),
                Finset.mem_coe.mpr (List.mem_toFinset.mpr (c.getVert_mem_support (t + 1)))⟩ :=
            c.adj_getVert_succ (by omega)
          exact hprev.trans hadj.reachable
      exact hind k hk
    exact { preconnected := fun a b ↦ (hreach_start a).symm.trans (hreach_start b),
            nonempty := ⟨⟨u, Finset.mem_coe.mpr (List.mem_toFinset.mpr c.start_mem_support)⟩⟩ }

/-- Deleting a single edge from `cycleGraph (m + 3)` leaves it connected. -/
private lemma preconnected_cycleGraph_deleteEdges_singleton (m : ℕ) (e : Sym2 (Fin (m + 3))) :
    ((cycleGraph (m + 3)).deleteEdges {e}).Preconnected := by
  have hstep_reach : ∀ x y : Fin (m + 3), (cycleGraph (m + 3)).Adj x y →
      ((cycleGraph (m + 3)).deleteEdges {e}).Reachable x y := by
    intro x y hxy
    by_cases he : s(x, y) = e
    · have hdir : ∃ d : Fin (m + 3), (d = 1 ∨ d = -1) ∧ y = x - d := by
        rw [cycleGraph_adj] at hxy
        rcases hxy with h1 | h2
        · exact ⟨1, Or.inl rfl, by rw [← h1]; abel⟩
        · exact ⟨-1, Or.inr rfl, by rw [sub_neg_eq_add, ← h2]; abel⟩
      obtain ⟨d, hd, rfl⟩ := hdir
      have hchain : ∀ k ≤ m + 2,
          ((cycleGraph (m + 3)).deleteEdges {e}).Reachable x (x + (k : ℕ) • d) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          refine (ih (by omega)).trans ?_
          apply Adj.reachable
          refine deleteEdges_adj.mpr ⟨?_, ?_⟩
          · rw [cycleGraph_adj]
            have hdiff : (x + (k + 1) • d) - (x + k • d) = d := by
              rw [add_nsmul, one_nsmul]; abel
            rcases hd with rfl | rfl
            · right; exact hdiff
            · left
              have hneg : (x + k • (-1 : Fin (m + 3))) - (x + (k + 1) • (-1 : Fin (m + 3))) =
                  -((x + (k + 1) • (-1 : Fin (m + 3))) - (x + k • (-1 : Fin (m + 3)))) := by abel
              rw [hneg, hdiff, neg_neg]
          · intro hEq
            rw [Set.mem_singleton_iff, ← he, Sym2.eq_iff] at hEq
            have hval_nsmul_one : ∀ r : ℕ, (r • (1 : Fin (m + 3))).val = r % (m + 3) := by
              intro r
              induction r with
              | zero => simp
              | succ r ihr =>
                rw [add_nsmul, one_nsmul, Fin.val_add, ihr, Fin.val_one' (m + 3),
                  Nat.mod_eq_of_lt (by omega : 1 < m + 3), Nat.mod_add_mod]
            have hd_ne : ∀ r : ℕ, 0 < r → r < m + 3 → r • d ≠ 0 := by
              intro r hr1 hr2 h0
              rcases hd with rfl | rfl
              · have hv : (r • (1 : Fin (m + 3))).val = 0 := congrArg Fin.val h0
                rw [hval_nsmul_one, Nat.mod_eq_of_lt hr2] at hv
                omega
              · have h0' : r • (1 : Fin (m + 3)) = 0 := by
                  have : -(r • (-1 : Fin (m + 3))) = r • (1 : Fin (m + 3)) := by
                    rw [← smul_neg, neg_neg]
                  rw [← this, h0, neg_zero]
                have hv : (r • (1 : Fin (m + 3))).val = 0 := congrArg Fin.val h0'
                rw [hval_nsmul_one, Nat.mod_eq_of_lt hr2] at hv
                omega
            rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · by_cases hk0 : k = 0
              · subst hk0
                have h2d : 2 • d = 0 := by
                  have hsub : (x + 1 • d) - x = (x - d) - x := congrArg (· - x) h2
                  simp only [one_nsmul, add_sub_cancel_left, sub_sub_cancel_left] at hsub
                  calc 2 • d = d + d := two_nsmul d
                    _ = d + -d := by rw [← hsub]
                    _ = 0 := add_neg_cancel d
                exact hd_ne 2 (by omega) (by omega) h2d
              · have hkd : k • d = 0 := by
                  have hsub : (x + k • d) - x = x - x := congrArg (· - x) h1
                  simpa using hsub
                exact hd_ne k (by omega) (by omega) hkd
            · have hk1 : (k + 1) • d = 0 := by
                have hsub : (x + (k + 1) • d) - x = x - x := congrArg (· - x) h2
                simpa using hsub
              exact hd_ne (k + 1) (by omega) (by omega) hk1
      have hlast : x + (m + 2) • d = x - d := by
        have htot : (m + 3) • d = 0 := by
          have h1 : (m + 3) • (1 : Fin (m + 3)) = 0 := by
            ext
            have hval : ∀ r : ℕ, (r • (1 : Fin (m + 3))).val = r % (m + 3) := by
              intro r
              induction r with
              | zero => simp
              | succ r ihr =>
                rw [add_nsmul, one_nsmul, Fin.val_add, ihr, Fin.val_one' (m + 3),
                  Nat.mod_eq_of_lt (by omega : 1 < m + 3), Nat.mod_add_mod]
            rw [hval, Nat.mod_self]; rfl
          rcases hd with rfl | rfl
          · exact h1
          · rw [smul_neg, h1, neg_zero]
        have hsum : (m + 2) • d + d = 0 := by
          simpa [show m + 3 = (m + 2) + 1 by omega, add_nsmul, one_nsmul] using htot
        have hneg : (m + 2) • d = -d := eq_neg_of_add_eq_zero_left hsum
        rw [hneg, sub_eq_add_neg]
      rw [← hlast]
      exact hchain (m + 2) le_rfl
    · exact Adj.reachable (deleteEdges_adj.mpr ⟨hxy, by simpa using he⟩)
  intro a b
  obtain ⟨p⟩ := (preconnected_cycleGraph (n := m + 3)) a b
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj _ ih => exact (hstep_reach _ _ hadj).trans ih

/-- Every proper cut `C` of an induced cycle vertex set `S` crosses at least two edges of `G[S]`.
-/
theorem two_le_card_cutEdges_of_isInducedCycleVerts [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {S C : Finset V} (hS : IsInducedCycleVerts G S) {a b : V}
    (haS : a ∈ S) (haC : a ∈ C) (hbS : b ∈ S) (hbC : b ∉ C) :
    2 ≤ ((cutEdges G C).filter fun e ↦ ∀ v ∈ e, v ∈ S).card := by
  classical
  have hconnS : (G.induce (S : Set V)).Connected := hS.connected
  obtain ⟨h3, ⟨eIso⟩⟩ := isInducedCycleVerts_iff.mp hS
  let m := S.card - 3
  have hm : m + 3 = S.card := by omega
  let e' : cycleGraph (m + 3) ≃g G.induce (S : Set V) := hm ▸ eIso
  let aS : ↥(S : Set V) := ⟨a, Finset.mem_coe.mpr haS⟩
  let bS : ↥(S : Set V) := ⟨b, Finset.mem_coe.mpr hbS⟩
  obtain ⟨p₁⟩ := hconnS.preconnected aS bS
  obtain ⟨x₁, hx₁, y₁, hy₁, hadj₁⟩ := exists_adj_mem_notMem_of_walk
    (T := {w : (S : Set V) | w.1 ∈ C}) p₁ haC hbC
  let e₀ : Sym2 (Fin (m + 3)) := s(e'.symm x₁, e'.symm y₁)
  obtain ⟨q⟩ := preconnected_cycleGraph_deleteEdges_singleton m e₀ (e'.symm aS) (e'.symm bS)
  let hdel_hom : ((cycleGraph (m + 3)).deleteEdges {e₀}) →g
      ((G.induce (S : Set V)).deleteEdges {s(x₁, y₁)}) :=
    { toFun := e'
      map_rel' := by
        intro u v huv
        rw [deleteEdges_adj] at huv ⊢
        refine ⟨e'.map_adj_iff.mpr huv.1, ?_⟩
        intro hEq
        rw [Set.mem_singleton_iff] at hEq
        apply huv.2
        rw [Set.mem_singleton_iff]
        dsimp [e₀]
        rw [Sym2.eq_iff] at hEq ⊢
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨by rw [← h1, e'.symm_apply_apply], by rw [← h2, e'.symm_apply_apply]⟩
        · right; exact ⟨by rw [← h1, e'.symm_apply_apply], by rw [← h2, e'.symm_apply_apply]⟩ }
  have hreach₂ : ((G.induce (S : Set V)).deleteEdges {s(x₁, y₁)}).Reachable aS bS := by
    have := (q.map hdel_hom).reachable
    simpa [hdel_hom] using this
  obtain ⟨p₂⟩ := hreach₂
  obtain ⟨x₂, hx₂, y₂, hy₂, hadj₂⟩ := exists_adj_mem_notMem_of_walk
    (T := {w : (S : Set V) | w.1 ∈ C}) p₂ haC hbC
  rw [deleteEdges_adj] at hadj₂
  have hne : s(x₁.1, y₁.1) ≠ s(x₂.1, y₂.1) := by
    intro hEq
    apply hadj₂.2
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩
    · exact Or.inr ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩
  have hmem₁ : s(x₁.1, y₁.1) ∈ (cutEdges G C).filter (fun e ↦ ∀ v ∈ e, v ∈ S) := by
    rw [Finset.mem_filter, mem_cutEdges_sym2Mk]
    refine ⟨⟨hadj₁, Or.inl ⟨hx₁, hy₁⟩⟩, fun v hv ↦ ?_⟩
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_coe.mp x₁.2
    · exact Finset.mem_coe.mp y₁.2
  have hmem₂ : s(x₂.1, y₂.1) ∈ (cutEdges G C).filter (fun e ↦ ∀ v ∈ e, v ∈ S) := by
    rw [Finset.mem_filter, mem_cutEdges_sym2Mk]
    refine ⟨⟨hadj₂.1, Or.inl ⟨hx₂, hy₂⟩⟩, fun v hv ↦ ?_⟩
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_coe.mp x₂.2
    · exact Finset.mem_coe.mp y₂.2
  calc 2 = ({s(x₁.1, y₁.1), s(x₂.1, y₂.1)} : Finset (Sym2 V)).card := (Finset.card_pair hne).symm
    _ ≤ ((cutEdges G C).filter fun e ↦ ∀ v ∈ e, v ∈ S).card := by
      refine Finset.card_le_card fun e he ↦ ?_
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact hmem₁
      · rw [Finset.mem_singleton.mp he']
        exact hmem₂

/-- Every nonempty `2`-regular induced subgraph contains an isolated induced cycle component. -/
theorem exists_inducedCycleComponent_of_isInducedCycleUnion [DecidableEq V] [DecidableRel G.Adj]
    {S : Finset V} (hS : IsInducedCycleUnion G S) (hne : S.Nonempty) :
    ∃ C ⊆ S, IsInducedCycleVerts G C ∧ ∀ u ∈ C, ∀ v ∈ S \ C, ¬ G.Adj u v := by
  classical
  obtain ⟨v₀, hv₀⟩ := hne
  let comp := (G.induce (S : Set V)).connectedComponentMk ⟨v₀, Finset.mem_coe.mpr hv₀⟩
  let C : Finset V := S.filter fun u : V ↦
    ∃ hu : u ∈ S, (G.induce (S : Set V)).connectedComponentMk ⟨u, Finset.mem_coe.mpr hu⟩ = comp
  have hCS : C ⊆ S := Finset.filter_subset _ S
  have hv₀C : v₀ ∈ C := Finset.mem_filter.mpr ⟨hv₀, hv₀, rfl⟩
  have hno_cross : ∀ u ∈ C, ∀ v ∈ S \ C, ¬ G.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨huS, hucomp⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hvS, hvC⟩ := Finset.mem_sdiff.mp hv
    apply hvC
    refine Finset.mem_filter.mpr ⟨hvS, hvS, ?_⟩
    have hr : (G.induce (S : Set V)).Reachable ⟨u, Finset.mem_coe.mpr huS⟩
        ⟨v, Finset.mem_coe.mpr hvS⟩ := Adj.reachable hadj
    exact (ConnectedComponent.eq.mpr hr.symm).trans hucomp
  have hC_cyc : IsInducedCycleVerts G C := by
    rw [isInducedCycleVerts_iff_connected_twoRegular]
    refine ⟨?_, ?_⟩
    · refine { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨v₀, Finset.mem_coe.mpr hv₀C⟩⟩ }
      obtain ⟨haS, hacomp⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp a.2)).2
      obtain ⟨hbS, hbcomp⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp b.2)).2
      have hreach : (G.induce (S : Set V)).Reachable ⟨a.1, Finset.mem_coe.mpr haS⟩
          ⟨b.1, Finset.mem_coe.mpr hbS⟩ :=
        ConnectedComponent.exact (hacomp.trans hbcomp.symm)
      obtain ⟨p⟩ := hreach
      have hlift : ∀ {x y : (S : Set V)} (q : (G.induce (S : Set V)).Walk x y),
          (G.induce (S : Set V)).connectedComponentMk x = comp →
          ∃ hxC : x.1 ∈ C, ∃ hyC : y.1 ∈ C,
            (G.induce (C : Set V)).Reachable ⟨x.1, Finset.mem_coe.mpr hxC⟩
              ⟨y.1, Finset.mem_coe.mpr hyC⟩ := by
        intro x y q hxcomp
        induction q with
        | @nil u =>
          have huC : u.1 ∈ C :=
            Finset.mem_filter.mpr ⟨Finset.mem_coe.mp u.2, ⟨Finset.mem_coe.mp u.2, by
              simpa only [Subtype.eta] using hxcomp⟩⟩
          exact ⟨huC, huC, Reachable.refl _⟩
        | @cons x y z hadj q' ih =>
          have hycomp : (G.induce (S : Set V)).connectedComponentMk y = comp :=
            (ConnectedComponent.eq.mpr hadj.symm.reachable).trans hxcomp
          obtain ⟨hyC, hzC, hrz⟩ := ih hycomp
          have hxC : x.1 ∈ C :=
            Finset.mem_filter.mpr ⟨Finset.mem_coe.mp x.2, ⟨Finset.mem_coe.mp x.2, by
              simpa only [Subtype.eta] using hxcomp⟩⟩
          exact ⟨hxC, hzC, (Adj.reachable (show (G.induce (C : Set V)).Adj
            ⟨x.1, Finset.mem_coe.mpr hxC⟩ ⟨y.1, Finset.mem_coe.mpr hyC⟩ from hadj)).trans hrz⟩
      obtain ⟨_, _, hres⟩ := hlift p hacomp
      exact hres
    · intro u
      have huC : u.1 ∈ C := Finset.mem_coe.mp u.2
      have huS : u.1 ∈ S := hCS huC
      have hdegS : (G.induce (S : Set V)).degree ⟨u.1, Finset.mem_coe.mpr huS⟩ = 2 :=
        hS.degree_eq_two ⟨u.1, Finset.mem_coe.mpr huS⟩
      rw [← hdegS, SimpleGraph.degree, SimpleGraph.degree]
      refine Finset.card_bij
        (fun w (_ : w ∈ (G.induce (C : Set V)).neighborFinset u) ↦
          (⟨w.1, Finset.mem_coe.mpr (hCS (Finset.mem_coe.mp w.2))⟩ : ↥(S : Set V))) ?_ ?_ ?_
      · intro w hw
        have hadj : G.Adj u.1 w.1 := (mem_neighborFinset (G.induce (C : Set V)) u w).mp hw
        exact (mem_neighborFinset (G.induce (S : Set V)) _ _).mpr hadj
      · intro w₁ _ w₂ _ hEq
        exact Subtype.ext (congrArg (fun z : ↥(S : Set V) ↦ z.1) hEq)
      · intro w hw
        have hadj : G.Adj u.1 w.1 :=
          (mem_neighborFinset (G.induce (S : Set V)) ⟨u.1, Finset.mem_coe.mpr huS⟩ w).mp hw
        have hwC : w.1 ∈ C := by
          by_contra hwC
          exact hno_cross u.1 huC w.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp w.2, hwC⟩) hadj
        exact ⟨⟨w.1, Finset.mem_coe.mpr hwC⟩,
          (mem_neighborFinset (G.induce (C : Set V)) u _).mpr hadj, Subtype.ext rfl⟩
  exact ⟨C, hCS, hC_cyc, hno_cross⟩

/-- Every shortest cycle in a graph is chordless, so every non-acyclic graph has an induced cycle.
-/
theorem exists_chordless_cycle_of_not_isAcyclic (h : ¬ G.IsAcyclic) :
    ∃ S : Finset V, IsInducedCycleVerts G S := by
  classical
  have hex : ∃ n : ℕ, ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = n := by
    rw [isAcyclic_iff_forall_not_isCycle] at h
    push Not at h
    obtain ⟨u, c, hc⟩ := h
    exact ⟨c.length, u, c, hc, rfl⟩
  let m := Nat.find hex
  obtain ⟨u, c, hc, hcm⟩ := Nat.find_spec hex
  have hmin : ∀ {v : V} (q : G.Walk v v), q.IsCycle → m ≤ q.length :=
    fun q hq ↦ Nat.find_min' hex ⟨_, q, hq, rfl⟩
  have h0l : c.getVert 0 = c.getVert c.length :=
    (Walk.getVert_zero c).trans (Walk.getVert_length c).symm
  have hch : c.IsChordless := by
    rw [Walk.isChordless_iff_forall_mem_edges]
    intro a b ha hb hab
    by_contra hnot
    obtain ⟨ia, rfl, hia⟩ := Walk.mem_support_iff_exists_getVert.mp ha
    obtain ⟨ib, rfl, hib⟩ := Walk.mem_support_iff_exists_getVert.mp hb
    obtain ⟨i, hi, hvi⟩ : ∃ i < c.length, c.getVert i = c.getVert ia := by
      by_cases h1 : ia = c.length
      · exact ⟨0, by have := hc.three_le_length; omega, h0l.trans (h1 ▸ rfl)⟩
      · exact ⟨ia, by omega, rfl⟩
    obtain ⟨j, hj, hvj⟩ : ∃ j < c.length, c.getVert j = c.getVert ib := by
      by_cases h1 : ib = c.length
      · exact ⟨0, by have := hc.three_le_length; omega, h0l.trans (h1 ▸ rfl)⟩
      · exact ⟨ib, by omega, rfl⟩
    rw [← hvi, ← hvj] at hab hnot
    suffices hlt : ∀ {p q : ℕ}, p < q → q < c.length → G.Adj (c.getVert p) (c.getVert q) →
        s(c.getVert p, c.getVert q) ∉ c.edges → False by
      rcases lt_trichotomy i j with h1 | rfl | h2
      · exact hlt h1 hj hab hnot
      · exact G.loopless.irrefl _ hab
      · exact hlt h2 hi hab.symm (by rwa [Sym2.eq_swap])
    intro p q hpq hq hadj hne_edge
    have hq_sub_p : 2 ≤ q - p := by
      by_contra hlt2
      have hqp : q = p + 1 := by omega
      subst hqp
      apply hne_edge
      rw [← walk_getElem_edges c (by omega)]
      exact List.getElem_mem _
    have hwrap : q - p ≤ c.length - 2 := by
      by_contra hgt
      have hp0 : p = 0 := by omega
      have hql : q = c.length - 1 := by omega
      subst hp0; subst hql
      apply hne_edge
      have hlen : c.length - 1 < c.length := by have := hc.three_le_length; omega
      have hmem : s(c.getVert (c.length - 1), c.getVert c.length) ∈ c.edges := by
        have hstep := walk_getElem_edges c hlen
        rw [show c.length - 1 + 1 = c.length by omega] at hstep
        rw [← hstep]
        exact List.getElem_mem _
      rwa [← h0l, Sym2.eq_swap] at hmem
    let wseg : G.Walk (c.getVert p) (c.getVert q) :=
      ((c.drop p).take (q - p)).copy rfl
        (by rw [Walk.drop_getVert, show p + (q - p) = q by omega])
    have hwseg_len : wseg.length = q - p := by
      simp [wseg, Walk.take_length, Walk.drop_length]; omega
    have hwseg_path : wseg.IsPath := by
      rw [Walk.isPath_def]
      have hsup_eq : ∀ t (ht : t < wseg.support.length),
          wseg.support[t]'ht = c.getVert (p + t) := by
        intro t ht
        rw [Walk.support_getElem_eq_getVert]
        simp only [wseg, Walk.getVert_copy]
        rw [Walk.take_getVert, Walk.drop_getVert,
          min_eq_right (by rw [Walk.length_support, hwseg_len] at ht; omega)]
      refine List.nodup_iff_injective_getElem.mpr fun ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq ↦ ?_
      simp only [Fin.mk.injEq]
      dsimp only at heq
      rw [hsup_eq t₁ ht₁, hsup_eq t₂ ht₂] at heq
      rw [Walk.length_support, hwseg_len] at ht₁ ht₂
      have hidx := isCycle_getVert_inj hc (by omega) (by omega) heq
      omega
    let c' : G.Walk (c.getVert q) (c.getVert q) := Walk.cons hadj.symm wseg
    have hc' : c'.IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨?_, ?_⟩
      · simpa [c'] using hwseg_path
      · simp [c', hwseg_len]; omega
    have hle := hmin c' hc'
    simp only [c', Walk.length_cons, hwseg_len] at hle
    omega
  exact ⟨c.support.toFinset,
    isInducedCycleVerts_iff_exists_chordless_cycle.mpr ⟨u, c, hc, hch, rfl⟩⟩

/-- `0 < longestInducedCycleLen G` iff `G` is not acyclic (`G` contains at least one cycle). -/
theorem longestInducedCycleLen_pos_iff_not_isAcyclic [Fintype V] :
    0 < longestInducedCycleLen G ↔ ¬ G.IsAcyclic := by
  classical
  constructor
  · intro hpos hacyc
    obtain ⟨S, hS, _⟩ := exists_isInducedCycleVerts_of_pos hpos
    obtain ⟨u, c, hc, _, _⟩ := isInducedCycleVerts_iff_exists_chordless_cycle.mp hS
    exact hacyc c hc
  · intro h
    obtain ⟨S, hS⟩ := exists_chordless_cycle_of_not_isAcyclic h
    have := card_le_longestInducedCycleLen hS
    have := hS.three_le_card
    omega

/-! ### Isometric Cycles Are Induced Cycles (`main.tex:95, 404`) -/

/-- Every isometric cycle in `G` is chordless (`main.tex:95, 404`). -/
theorem isChordless_of_isIsometricCycle {u : V} {c : G.Walk u u} (hc : IsIsometricCycle G c) :
    c.IsChordless := by
  have hc' := isIsometricCycle_iff.mp hc
  rw [Walk.isChordless_iff_forall_mem_edges]
  intro a b ha hb hab
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp ha
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hb
  suffices hord : ∀ {p q : ℕ}, p ≤ q → q ≤ c.length → G.Adj (c.getVert p) (c.getVert q) →
      s(c.getVert p, c.getVert q) ∈ c.edges by
    rcases le_total i j with hij | hji
    · exact hord hij hj hab
    · rw [Sym2.eq_swap]; exact hord hji hi hab.symm
  have h0l : c.getVert 0 = c.getVert c.length :=
    (Walk.getVert_zero c).trans (Walk.getVert_length c).symm
  intro p q hpq hq hadj
  have hdist := hc'.2 p q hpq hq
  rw [dist_eq_one_iff_adj.mpr hadj] at hdist
  have hmin : q - p = 1 ∨ c.length - (q - p) = 1 := by omega
  rcases hmin with h1 | h2
  · have hq' : q = p + 1 := by omega
    subst hq'
    rw [← walk_getElem_edges c (by omega)]
    exact List.getElem_mem _
  · have hcases : (p = 0 ∧ q = c.length - 1) ∨ (p = 1 ∧ q = c.length) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hlen : c.length - 1 < c.length := by have := hc'.1.three_le_length; omega
      have hmem : s(c.getVert (c.length - 1), c.getVert c.length) ∈ c.edges := by
        have hstep := walk_getElem_edges c hlen
        rw [show c.length - 1 + 1 = c.length by omega] at hstep
        rw [← hstep]
        exact List.getElem_mem _
      rwa [← h0l, Sym2.eq_swap] at hmem
    · have hlen : 0 < c.length := by have := hc'.1.three_le_length; omega
      have hmem : s(c.getVert 0, c.getVert 1) ∈ c.edges := by
        rw [← walk_getElem_edges c hlen]
        exact List.getElem_mem _
      rwa [h0l, Sym2.eq_swap] at hmem

/-- If `G` contains an isometric cycle of length `k`, then `G` contains an induced cycle of length
`k` (`main.tex:95, 404`). -/
theorem hasInducedCycle_of_hasIsometricCycle {k : ℕ} (h : HasIsometricCycle G k) :
    G.HasInducedCycle k := by
  classical
  obtain ⟨u, c, hc, rfl⟩ := hasIsometricCycle_iff.mp h
  have hc' := isIsometricCycle_iff.mp hc
  have hS : IsInducedCycleVerts G c.support.toFinset :=
    isInducedCycleVerts_iff_exists_chordless_cycle.mpr
      ⟨u, c, hc'.1, isChordless_of_isIsometricCycle hc, rfl⟩
  have hcard : c.support.toFinset.card = c.length := by
    have hsup : c.support = u :: c.support.tail := by
      cases c with
      | nil => exact (hc'.1.not_nil Walk.Nil.nil).elim
      | cons _ _ => rfl
    have hu_in : u ∈ c.support.tail := by
      have hlen : c.support.tail.length = c.length := by
        rw [List.length_tail, Walk.length_support]; have := hc'.1.three_le_length; omega
      have hlt : c.length - 1 < c.support.tail.length := by
        have := hc'.1.three_le_length; omega
      have hget : c.support.tail[c.length - 1]'hlt = u := by
        rw [List.getElem_tail, Walk.support_getElem_eq_getVert,
          show c.length - 1 + 1 = c.length by have := hc'.1.three_le_length; omega,
          Walk.getVert_length]
      have hmem := List.getElem_mem hlt
      rw [hget] at hmem
      exact hmem
    have hfin : c.support.toFinset = c.support.tail.toFinset := by
      ext x
      conv_lhs => rw [hsup]
      simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
      constructor
      · rintro (rfl | hx)
        · exact hu_in
        · exact hx
      · exact Or.inr
    rw [hfin, List.toFinset_card_of_nodup hc'.1.support_nodup, List.length_tail,
      Walk.length_support]
    have := hc'.1.three_le_length
    omega
  exact (hasInducedCycle_iff_exists_isInducedCycleVerts hc'.1.three_le_length).mpr
    ⟨c.support.toFinset, hS, hcard⟩

/-- The length of the longest isometric cycle is a lower bound on the length of the longest induced
cycle (`main.tex:404, 498`). -/
theorem longestIsometricCycleLen_le_longestInducedCycleLen [Fintype V] :
    longestIsometricCycleLen G ≤ longestInducedCycleLen G := by
  refine longestIsometricCycleLen_le fun k hkis ↦ ?_
  obtain ⟨S, hS, hScard⟩ :=
    (hasInducedCycle_iff_exists_isInducedCycleVerts hkis.le_card.1).mp
      (hasInducedCycle_of_hasIsometricCycle hkis)
  simpa [hScard] using card_le_longestInducedCycleLen hS

/-- If `G` is acyclic (in particular, a tree), it has no isometric cycles (`main.tex:422`). -/
theorem longestIsometricCycleLen_eq_zero_of_isAcyclic [Fintype V] (h : G.IsAcyclic) :
    longestIsometricCycleLen G = 0 := by
  have hle := longestIsometricCycleLen_le_longestInducedCycleLen (G := G)
  have hzero : longestInducedCycleLen G = 0 := by
    by_contra hne
    exact (longestInducedCycleLen_pos_iff_not_isAcyclic.mp (Nat.pos_of_ne_zero hne)) h
  omega

end CycleAPI

end Papers.arxiv_2311_15899
