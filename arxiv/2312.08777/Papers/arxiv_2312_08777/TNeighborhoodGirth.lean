module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Josef Lauri, Xandru Mifsud,
   Raphael Yuster, Christina Zarb, "Flip colouring of graphs", arXiv:2312.08777 (v1),
   https://arxiv.org/abs/2312.08777v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08777.TNeighborhoodPacking
public import PaperLib.Combinatorics.ExtremalGraphTheory.ConnectedRegularGirth
public import PaperLib.Combinatorics.SimpleGraph.SauerSpencer

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6.2: Existence of $t$-Neighbourhood Flip Graphs via Graph Packings

This module completes Subsection 6.2 of Caro, Lauri, Mifsud, Yuster, and Zarb
(`arXiv:2312.08777v1`), constructing `([t], (2b, r))`-flip graphs (and hence `([t], 2)`-flip
graphs) for every `t : ℕ` by combining the Erdős–Sachs theorem
(`exists_connected_isRegularOfDegree_and_le_egirth`) with the Sauer–Spencer–Catlin packing
theorem (`exists_disjoint_map_of_two_mul_maxDegree_lt`).

## Main declarations

- `Papers.arxiv_2312_08777.packingTFlipSeq`: Theorem 6.4 (`PackingTFlip`) in regular-sequence
  form, producing a `([t], (2 * b, r))`-flip graph with `b = 2 * 5 ^ t` and `r = 2 * b + 1`.
- `Papers.arxiv_2312_08777.packingTFlip`: Theorem 6.4 (`PackingTFlip`), proving that for every
  `t : ℕ` there exists a `([t], 2)`-flip graph.

## Source correspondence

Corresponds to `sections/section6.tex`, Subsection 6.2:
- `\label{PackingTFlip}` (`lines 99-129`): `packingTFlipSeq` and `packingTFlip`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2312_08777

section PackingTheorem

/-- Disjoint union of `p` copies of `G` on `Fin p × V`. -/
private def disjointCopies {V : Type*} (p : ℕ) (G : SimpleGraph V) : SimpleGraph (Fin p × V) where
  Adj u v := u.1 = v.1 ∧ G.Adj u.2 v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ G.loopless.irrefl u.2 h.2⟩

private lemma disjointCopies_isRegularOfDegree {V : Type*} [Fintype V]
    (p : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) [DecidableRel (disjointCopies p G).Adj] :
    (disjointCopies p G).IsRegularOfDegree r := by
  classical
  intro iv
  obtain ⟨i, v⟩ := iv
  rw [← card_neighborFinset_eq_degree]
  have heq : (disjointCopies p G).neighborFinset ⟨i, v⟩ =
      (G.neighborFinset v).image fun w ↦ (i, w) := by
    ext ⟨j, w⟩
    rw [mem_neighborFinset, mem_image]
    simp only [disjointCopies, mem_neighborFinset, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, hvw⟩
      exact ⟨w, hvw, rfl, rfl⟩
    · rintro ⟨w', hvw', rfl, rfl⟩
      exact ⟨rfl, hvw'⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    card_neighborFinset_eq_degree, hreg v]

private lemma disjointCopies_walk_fst_eq {V : Type*} {p : ℕ} {G : SimpleGraph V}
    {u w : Fin p × V} (r : (disjointCopies p G).Walk u w) :
    ∀ x ∈ r.support, x.1 = u.1 := by
  induction r with
  | nil => simp
  | @cons a b d hab r' ihr =>
    simp only [Walk.support_cons, List.mem_cons]
    rintro x (rfl | hx)
    · rfl
    · exact (ihr x hx).trans hab.1.symm

private lemma disjointCopies_walk_edges_fst_eq {V : Type*} {p : ℕ} {G : SimpleGraph V}
    {u w : Fin p × V} (r : (disjointCopies p G).Walk u w) :
    ∀ e ∈ r.edges, ∀ x ∈ e, x.1 = u.1 := by
  induction r with
  | nil => simp
  | @cons a b d hab r' ihr =>
    simp only [Walk.edges_cons, List.mem_cons]
    rintro e (rfl | he) x hx
    · simp only [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · rfl
      · exact hab.1.symm
    · exact (ihr e he x hx).trans hab.1.symm

private lemma disjointCopies_walk_map_edges {V : Type*} {p : ℕ} {G : SimpleGraph V}
    {u w : Fin p × V} (c : (disjointCopies p G).Walk u w) :
    (c.map { toFun := Prod.snd, map_rel' := fun h ↦ h.2 : disjointCopies p G →g G }).edges =
      c.edges.map (Sym2.map Prod.snd) := by
  induction c with
  | nil => rfl
  | @cons a b d hab r ihr =>
    simp [Walk.edges_cons, ihr]

private lemma disjointCopies_walk_map_support_tail {V : Type*} {p : ℕ} {G : SimpleGraph V}
    {u w : Fin p × V} (c : (disjointCopies p G).Walk u w) :
    (c.map { toFun := Prod.snd, map_rel' := fun h ↦ h.2 : disjointCopies p G →g G }).support.tail =
      c.support.tail.map Prod.snd := by
  induction c with
  | nil => rfl
  | @cons a b d hab r ihr =>
    cases r with
    | nil => simp
    | cons _ _ => simp [Walk.support_cons]

private lemma disjointCopies_le_egirth {V : Type*} (p : ℕ) (G : SimpleGraph V) {k : ℕ}
    (heg : (k : ℕ∞) ≤ G.egirth) : (k : ℕ∞) ≤ (disjointCopies p G).egirth := by
  rw [le_egirth] at heg ⊢
  intro iv c hc
  obtain ⟨i, v⟩ := iv
  let homSnd : disjointCopies p G →g G :=
    { toFun := Prod.snd
      map_rel' := fun h ↦ h.2 }
  let proj : G.Walk v v := c.map homSnd
  have hproj_cyc : proj.IsCycle :=
    { edges_nodup := by
        rw [disjointCopies_walk_map_edges c]
        refine hc.edges_nodup.map_on ?_
        intro e₁ he₁ e₂ he₂ hmap
        revert he₁ he₂ hmap
        induction e₁ using Sym2.inductionOn with
        | hf x₁ y₁ =>
          induction e₂ using Sym2.inductionOn with
          | hf x₂ y₂ =>
            intro he₁ he₂ hmap
            have hx1 : x₁.1 = i :=
              disjointCopies_walk_edges_fst_eq c _ he₁ x₁ (Sym2.mem_mk_left x₁ y₁)
            have hy1 : y₁.1 = i :=
              disjointCopies_walk_edges_fst_eq c _ he₁ y₁ (Sym2.mem_mk_right x₁ y₁)
            have hx2 : x₂.1 = i :=
              disjointCopies_walk_edges_fst_eq c _ he₂ x₂ (Sym2.mem_mk_left x₂ y₂)
            have hy2 : y₂.1 = i :=
              disjointCopies_walk_edges_fst_eq c _ he₂ y₂ (Sym2.mem_mk_right x₂ y₂)
            simp only [Sym2.map_mk, Sym2.eq_iff] at hmap ⊢
            rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Prod.ext (hx1.trans hx2.symm) h1, Prod.ext (hy1.trans hy2.symm) h2⟩
            · exact Or.inr ⟨Prod.ext (hx1.trans hy2.symm) h1, Prod.ext (hy1.trans hx2.symm) h2⟩
      ne_nil := by
        cases c with
        | nil => exact absurd rfl hc.ne_nil
        | cons _ _ => simp [proj]
      support_nodup := by
        rw [disjointCopies_walk_map_support_tail c]
        refine hc.support_nodup.map_on ?_
        intro u₁ hu₁ u₂ hu₂ h2
        have h1 : u₁.1 = i := disjointCopies_walk_fst_eq c u₁ (List.mem_of_mem_tail hu₁)
        have h2' : u₂.1 = i := disjointCopies_walk_fst_eq c u₂ (List.mem_of_mem_tail hu₂)
        exact Prod.ext (h1.trans h2'.symm) h2 }
  have hlen : proj.length = c.length := Walk.length_map _ c
  rw [← hlen]
  exact heg _ _ hproj_cyc

private lemma acyclic_induce_card_edges_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (hne : S.Nonempty)
    (hacyc : (G.induce (S : Set V)).IsAcyclic) :
    #(G.edgeFinset.filter fun edge ↦ ∀ w ∈ edge, w ∈ S) < #S := by
  classical
  let W := {w : V // w ∈ S}
  have hne_W : Nonempty W := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  let F : SimpleGraph W := G.induce (S : Set V)
  have hcard_W : Fintype.card W = #S := Fintype.card_coe S
  have hedges_eq : #(G.edgeFinset.filter fun edge ↦ ∀ w ∈ edge, w ∈ S) = #F.edgeFinset := by
    symm
    refine Finset.card_bij (fun edge _ ↦ edge.map Subtype.val) ?_ ?_ ?_
    · intro edge hedge
      simp only [mem_filter, mem_edgeFinset] at hedge ⊢
      induction edge using Sym2.inductionOn with
      | hf x y =>
        simp only [Sym2.map_mk, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
        exact ⟨hedge, x.2, y.2⟩
    · intro edge₁ _ edge₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro edge hedge
      simp only [mem_filter, mem_edgeFinset] at hedge
      induction edge using Sym2.inductionOn with
      | hf x y =>
        simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq] at hedge
        obtain ⟨hadj, hx, hy⟩ := hedge
        refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, Sym2.map_mk ..⟩
        simp only [mem_edgeFinset]
        exact hadj
  rw [hedges_eq]
  exact isAcyclic_card_edgeFinset_lt (#S) F hcard_W hacyc

/-- **Theorem 6.4 (`PackingTFlip`, sequence form)**: For every `t : ℕ`, setting `b = 2 * 5 ^ t`
and `r = 2 * b + 1`, there exists a `([t], (2 * b, r))`-flip graph. -/
theorem packingTFlipSeq (t : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      IsSeqTFlipGraph t ![2 * (2 * 5 ^ t), 2 * (2 * 5 ^ t) + 1] G := by
  classical
  let b := 2 * 5 ^ t
  let r := 2 * b + 1
  have hb2 : 2 ≤ b := by
    have h1 : 1 ≤ 5 ^ t := Nat.one_le_pow t 5 (by omega)
    omega
  have hr2 : 2 ≤ r := by omega
  have hb1_2 : 2 ≤ b + 1 := by omega
  have hkg_3 : 3 ≤ 2 * (5 * b) ^ t + 1 := by
    have h1 : 1 ≤ (5 * b) ^ t := Nat.one_le_pow t (5 * b)
      (by change 0 < 5 * (2 * 5 ^ t); have := Nat.one_le_pow t 5 (by omega); omega)
    omega
  have hkh_3 : 3 ≤ 4 * t + 3 := by omega
  obtain ⟨nG, hnG, G_star, _, _, hG_reg₀, hG_eg⟩ :=
    exists_connected_isRegularOfDegree_and_le_egirth r (2 * (5 * b) ^ t + 1) 1 hr2 hkg_3
  obtain ⟨nH, hnH, H_star, _, _, hH_reg₀, hH_eg⟩ :=
    exists_connected_isRegularOfDegree_and_le_egirth (b + 1) (4 * t + 3) 1 hb1_2 hkh_3
  have hG_reg : G_star.IsRegularOfDegree r := fun v ↦ by convert hG_reg₀ v
  have hH_reg : H_star.IsRegularOfDegree (b + 1) := fun v ↦ by convert hH_reg₀ v
  let mH := Fintype.card H_star.edgeSet
  have hmH_pos : 0 < mH := by
    have hsum := H_star.sum_degrees_eq_twice_card_edges
    have hsum_deg : ∑ v : Fin nH, H_star.degree v = nH * (b + 1) := by
      calc ∑ v : Fin nH, H_star.degree v = ∑ _v : Fin nH, (b + 1) :=
            Finset.sum_congr rfl fun v _ ↦ hH_reg v
        _ = nH * (b + 1) := by simp
    have hcards : #H_star.edgeFinset = mH := by
      simp [mH, edgeFinset]
    have hprod_pos : 0 < nH * (b + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  let M := 2 * r * (2 * b) + 1
  let p := M * mH
  let p' := M * nG
  have hp_pos : 0 < p := Nat.mul_pos (by omega) hmH_pos
  have hp'_pos : 0 < p' := Nat.mul_pos (by omega) (by omega)
  let G_copies := disjointCopies p G_star
  let H_copies := disjointCopies p' H_star.lineGraph
  have hG_copies_reg : G_copies.IsRegularOfDegree r :=
    disjointCopies_isRegularOfDegree p G_star hG_reg
  have hH_line_reg : H_star.lineGraph.IsRegularOfDegree (2 * b) :=
    lineGraph_isRegularOfDegree H_star hH_reg
  have hH_copies_reg : H_copies.IsRegularOfDegree (2 * b) :=
    disjointCopies_isRegularOfDegree p' H_star.lineGraph hH_line_reg
  have hG_copies_eg : ((2 * (5 * b) ^ t + 1 : ℕ) : ℕ∞) ≤ G_copies.egirth :=
    disjointCopies_le_egirth p G_star hG_eg
  let N := p * nG
  have hN_pos : 0 < N := Nat.mul_pos hp_pos (by omega)
  have hcard_G : Fintype.card (Fin p × Fin nG) = N := by
    simp [N, Fintype.card_prod]
  have hcard_H : Fintype.card (Fin p' × H_star.edgeSet) = N := by
    simp only [N, p, p', mH, Fintype.card_prod, Fintype.card_fin]
    ring
  let eG : (Fin p × Fin nG) ≃ Fin N := Fintype.equivFinOfCardEq hcard_G
  let eH : (Fin p' × H_star.edgeSet) ≃ Fin N := Fintype.equivFinOfCardEq hcard_H
  let G₀ : SimpleGraph (Fin N) := G_copies.map eG.toEmbedding
  let H₀ : SimpleGraph (Fin N) := H_copies.map eH.toEmbedding
  let hG₀_iso : G_copies ≃g G₀ := Iso.map eG G_copies
  let hH₀_iso : H_copies ≃g H₀ := Iso.map eH H_copies
  have hG₀_reg : G₀.IsRegularOfDegree r := fun v ↦
    (hG₀_iso.symm.degree_eq v).symm.trans (by
      have hv : hG₀_iso.symm v = eG.symm v := by dsimp only [hG₀_iso, Iso.map]; rfl
      rw [hv]; convert hG_copies_reg (eG.symm v))
  have hH₀_reg : H₀.IsRegularOfDegree (2 * b) := fun v ↦
    (hH₀_iso.symm.degree_eq v).symm.trans (by
      have hv : hH₀_iso.symm v = eH.symm v := by dsimp only [hH₀_iso, Iso.map]; rfl
      rw [hv]; convert hH_copies_reg (eH.symm v))
  have hG₀_eg : ((2 * (5 * b) ^ t + 1 : ℕ) : ℕ∞) ≤ G₀.egirth := by
    rw [le_egirth] at hG_copies_eg ⊢
    intro v c hc
    let c' := c.map hG₀_iso.symm.toHom
    have hc' : c'.IsCycle := hc.map hG₀_iso.symm.injective
    have hlen : c'.length = c.length := Walk.length_map _ c
    rw [← hlen]
    exact hG_copies_eg _ _ hc'
  have hmax_H₀ : H₀.maxDegree ≤ 2 * b :=
    H₀.maxDegree_le_of_forall_degree_le (2 * b) fun v ↦ le_of_eq (hH₀_reg v)
  have hmax_G₀ : G₀.maxDegree ≤ r :=
    G₀.maxDegree_le_of_forall_degree_le r fun v ↦ le_of_eq (hG₀_reg v)
  have hpack_cond : 2 * H₀.maxDegree * G₀.maxDegree < Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    have hmul1 : 2 * H₀.maxDegree * G₀.maxDegree ≤ 2 * (2 * b) * r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hmax_H₀) hmax_G₀
    have hmul2 : 2 * (2 * b) * r = 2 * r * (2 * b) := by ring
    have hMN : M ≤ N := by
      dsimp only [N, p]
      have h1 : 1 ≤ mH * nG := Nat.mul_pos hmH_pos (by omega)
      nlinarith
    omega
  obtain ⟨φ, hdisj⟩ := exists_disjoint_map_of_two_mul_maxDegree_lt H₀ G₀ hpack_cond
  let H₁ : SimpleGraph (Fin N) := H₀.map φ.toEmbedding
  let hH₁_iso : H₀ ≃g H₁ := Iso.map φ H₀
  have hH₁_reg : H₁.IsRegularOfDegree (2 * b) := fun v ↦
    (hH₁_iso.symm.degree_eq v).symm.trans (by
      have hv : hH₁_iso.symm v = φ.symm v := by dsimp only [hH₁_iso, Iso.map]; rfl
      rw [hv]; convert hH₀_reg (φ.symm v))
  let Q : SimpleGraph (Fin N) := H₁ ⊔ G₀
  let C : Q.EdgeLabeling (Fin 2) := EdgeLabeling.mk
    (fun u v _ ↦ if H₁.Adj u v then (0 : Fin 2) else 1)
    (fun u v _ ↦ by
      have hsym : H₁.Adj u v ↔ H₁.Adj v u := ⟨Adj.symm, Adj.symm⟩
      simp [hsym])
  have hlg0 : C.labelGraph 0 = H₁ := by
    ext u v
    simp only [C, EdgeLabeling.labelGraph_adj, Q, sup_adj]
    constructor
    · rintro ⟨_, hcol⟩
      change (if H₁.Adj u v then (0 : Fin 2) else 1) = 0 at hcol
      split_ifs at hcol with h
      · exact h
      · cases hcol
    · intro h
      refine ⟨Or.inl h, ?_⟩
      change (if H₁.Adj u v then (0 : Fin 2) else 1) = 0
      simp [h]
  have hlg1 : C.labelGraph 1 = G₀ := by
    ext u v
    simp only [C, EdgeLabeling.labelGraph_adj, Q, sup_adj]
    constructor
    · rintro ⟨hQ, hcol⟩
      change (if H₁.Adj u v then (0 : Fin 2) else 1) = 1 at hcol
      split_ifs at hcol with h
      · cases hcol
      · exact hQ.resolve_left h
    · intro h
      have hnot : ¬ H₁.Adj u v := fun h1 ↦ (disjoint_iff_inf_le.mp hdisj) ⟨h1, h⟩
      refine ⟨Or.inr h, ?_⟩
      change (if H₁.Adj u v then (0 : Fin 2) else 1) = 1
      simp [hnot]
  have hQ_reg : Q.IsRegularOfDegree (2 * b + r) := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    have hpart : Q.neighborFinset v = H₁.neighborFinset v ∪ G₀.neighborFinset v := by
      ext w
      simp [Q, mem_neighborFinset]
    have hdisj_nb : Disjoint (H₁.neighborFinset v) (G₀.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [mem_neighborFinset] at hw1 hw2
      exact (disjoint_iff_inf_le.mp hdisj) ⟨hw1, hw2⟩
    rw [hpart, Finset.card_union_of_disjoint hdisj_nb,
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hH₁_reg v, hG₀_reg v]
  refine ⟨N, Q, C, le_rfl, ⟨⟨0, hN_pos⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro j
    fin_cases j <;> simp
  · intro v j
    fin_cases j
    · change ((C.labelGraph 0).neighborSet v).ncard = 2 * b
      rw [hlg0, H₁.ncard_neighborSet]; convert hH₁_reg v
    · change ((C.labelGraph 1).neighborSet v).ncard = r
      rw [hlg1, G₀.ncard_neighborSet]; convert hG₀_reg v
  · intro s hs1 hst v i j hij
    have hi0 : i = 0 := Fin.ext (by have := j.isLt; simp only [Fin.val_zero]; omega)
    have hj1 : j = 1 := Fin.ext (by have := j.isLt; simp only [Fin.val_one]; omega)
    rw [hi0, hj1]
    -- Upper bound: `colorClosedTNeighEdges C 1 s v < #(closedTNeigh Q s v) ≤ (5 * b) ^ s`.
    have hball_lt : #(closedTNeigh Q s v) < 2 * (5 * b) ^ s := by
      have hncard : #(closedTNeigh Q s v) = (Q.metricBall v s).ncard := by
        have hcoe : ((closedTNeigh Q s v : Finset (Fin N)) : Set (Fin N)) = Q.metricBall v s := by
          ext w; simp [mem_closedTNeigh_iff, mem_metricBall_iff]
        rw [← Set.ncard_coe_finset, hcoe]
      have hbound := Q.ncard_metricBall_le (fun u ↦ le_of_eq (hQ_reg u)) v s
      have hbase : 2 * b + r + 1 ≤ 5 * b := by omega
      have hpow : (2 * b + r + 1) ^ s ≤ (5 * b) ^ s := Nat.pow_le_pow_left hbase s
      have hpos_pow : 0 < (5 * b) ^ s := Nat.pow_pos (by omega)
      omega
    have h1_lt : colorClosedTNeighEdges C 1 s v < 2 * (5 * b) ^ s := by
      have hne_S : (closedTNeigh Q s v).Nonempty := ⟨v, by simp [mem_closedTNeigh_iff]⟩
      have hF_acyc :
          (G₀.induce ((closedTNeigh Q s v : Finset (Fin N)) : Set (Fin N))).IsAcyclic := by
        intro w c hc
        let cG : G₀.Walk w.val w.val := c.map { toFun := Subtype.val, map_rel' := fun h ↦ h }
        have hcG : cG.IsCycle := hc.map (Function.Embedding.subtype _).injective
        have hlen_lt : c.length < 2 * (5 * b) ^ s := by
          have h1 : c.support.tail.length ≤
              Fintype.card {w : Fin N // w ∈ closedTNeigh Q s v} :=
            hc.support_nodup.length_le_card
          have hcard_eq :
              Fintype.card {w : Fin N // w ∈ closedTNeigh Q s v} = #(closedTNeigh Q s v) :=
            Fintype.card_coe _
          have h2 : c.support.tail.length = c.length := by
            have hls := Walk.length_support c
            cases c with
            | nil => exact absurd rfl hc.ne_nil
            | cons _ _ =>
              simp only [Walk.support_cons, List.tail_cons, List.length_cons] at hls ⊢
              omega
          omega
        have hpow_le : (5 * b) ^ s ≤ (5 * b) ^ t :=
          Nat.pow_le_pow_right (by omega) hst
        have heg_le := le_trans hG₀_eg hcG.egirth_le_length
        have hlen_eq : cG.length = c.length := Walk.length_map _ c
        rw [hlen_eq] at heg_le
        have hlen_ge : 2 * (5 * b) ^ t + 1 ≤ c.length := Nat.cast_le.mp heg_le
        omega
      have hedges_eq :
          colorClosedTNeighEdges C 1 s v =
            #(G₀.edgeFinset.filter fun edge ↦ ∀ w ∈ edge, w ∈ closedTNeigh Q s v) := by
        rw [colorClosedTNeighEdges_eq_card_filter]
        congr 1
        ext edge
        simp only [mem_filter, mem_edgeFinset, hlg1]
      have hacyc_lt :
          #(G₀.edgeFinset.filter fun edge ↦ ∀ w ∈ edge, w ∈ closedTNeigh Q s v) <
            #(closedTNeigh Q s v) := by
        convert acyclic_induce_card_edges_lt G₀ (closedTNeigh Q s v) hne_S hF_acyc
      omega
    -- Lower bound: `b ^ (s + 1) ≤ colorClosedTNeighEdges C 0 s v`.
    have h0_ge : b ^ (s + 1) ≤ colorClosedTNeighEdges C 0 s v := by
      let isoH : H_copies ≃g H₁ := hH₀_iso.trans hH₁_iso
      let pre := isoH.symm v
      let idx := pre.1
      let e₀ := pre.2
      have hv_eq : isoH (idx, e₀) = v := isoH.apply_symm_apply v
      let f : H_star.edgeSet → Fin N := fun e ↦ isoH (idx, e)
      have hf_inj : Function.Injective f := fun e₁ e₂ h ↦
        (Prod.mk.inj (isoH.injective h)).2
      let homQ : H_star.lineGraph →g Q :=
        { toFun := f
          map_rel' := fun hadj ↦ Or.inl (isoH.map_rel_iff.mpr ⟨rfl, hadj⟩) }
      have hf_tneigh : ∀ e ∈ closedTNeigh H_star.lineGraph s e₀, f e ∈ closedTNeigh Q s v := by
        intro e he
        rw [mem_closedTNeigh_iff] at he ⊢
        rw [← hv_eq]
        exact (homQ.edist_le e₀ e).trans he
      have hcard_map :
          #(H_star.lineGraph.edgeFinset.filter fun edge ↦
            ∀ e ∈ edge, e ∈ closedTNeigh H_star.lineGraph s e₀) ≤
          colorClosedTNeighEdges C 0 s v := by
        rw [colorClosedTNeighEdges_eq_card_filter]
        refine Finset.card_le_card_of_injOn (Sym2.map f) ?_ ?_
        · intro edge hedge
          simp only [Finset.mem_coe, Finset.mem_filter, mem_edgeFinset] at hedge ⊢
          induction edge using Sym2.inductionOn with
          | hf e₁ e₂ =>
            simp only [Sym2.map_mk, Sym2.mem_iff, forall_eq_or_imp, forall_eq] at hedge ⊢
            have hadj : H₁.Adj (f e₁) (f e₂) := isoH.map_rel_iff.mpr ⟨rfl, hedge.1⟩
            rw [← hlg0] at hadj
            exact ⟨hadj, hf_tneigh e₁ hedge.2.1, hf_tneigh e₂ hedge.2.2⟩
        · intro edge₁ _ edge₂ _ h
          exact Sym2.map.injective hf_inj h
      have hline_ge :
          b ^ (s + 1) ≤
            #(H_star.lineGraph.edgeFinset.filter fun edge ↦
              ∀ e ∈ edge, e ∈ closedTNeigh H_star.lineGraph s e₀) := by
        convert lineGraph_closedTNeigh_edges_ge H_star hb2 hH_reg hH_eg e₀ hs1 hst
      exact hline_ge.trans hcard_map
    have hpow_cmp : 2 * (5 * b) ^ s ≤ b ^ (s + 1) := by
      have h5 : 5 ^ s ≤ 5 ^ t := Nat.pow_le_pow_right (by omega) hst
      calc 2 * (5 * b) ^ s
          = 2 * (5 ^ s * b ^ s) := by rw [Nat.mul_pow]
        _ = (2 * 5 ^ s) * b ^ s := by ring
        _ ≤ (2 * 5 ^ t) * b ^ s := Nat.mul_le_mul_right _ (by omega)
        _ = b * b ^ s := rfl
        _ = b ^ (s + 1) := (pow_succ' b s).symm
    omega

/-- **Theorem 6.4 (`PackingTFlip`)**: For every `t : ℕ`, there exists a `([t], 2)`-flip graph. -/
theorem packingTFlip (t : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), IsTFlipGraph t 2 G := by
  obtain ⟨n, G, C, hC⟩ := packingTFlipSeq t
  exact ⟨n, G, C, hC.isTFlipColoring⟩

end PackingTheorem

end Papers.arxiv_2312_08777
