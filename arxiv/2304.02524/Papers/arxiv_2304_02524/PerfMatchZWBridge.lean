module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02524.PerfMatchZWInc

import CslibFrontier.Logics.Propositional.CNF.Eval
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.ModEq

/-!
# Appendix C (Part 2): W-Spider Tensor-Network Bridge for `xsatToPerfMatchGraph`

This module proves the general W-spider correspondence to `PerfMatch`
(`sum_wSpiderTensor_eq_perfMatch`), the parity handshaking lemma (`wSpider_parity_of_nonzero`),
and the algebraic ZW-calculus tensor-network correctness theorem (`xsatToPerfMatchGraph_spec`) for
`xsatToPerfMatchGraph`.
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. General W-Spider Tensor-Network Bridge to `PerfMatch` -/

private lemma card_filter_fin_eq_list_filter {α : Type*} (l : List α) (p : α → Bool) :
    (Finset.univ.filter fun j : Fin l.length ↦ p l[j] = true).card = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [Finset.card_filter]
    have hsum : (∑ i : Fin (a :: tl).length, if p (a :: tl)[i] = true then 1 else 0) =
        (if p a = true then 1 else 0) + ∑ i : Fin tl.length, if p tl[i] = true then 1 else 0 :=
      Fin.sum_univ_succ
        (f := fun i : Fin (tl.length + 1) ↦ if p (a :: tl)[i.1] = true then 1 else 0)
    rw [hsum, ← Finset.card_filter, ih, List.filter_cons]
    cases p a <;> simp [add_comm]

private lemma list_filter_length_eq_one_iff {α : Type*} {l : List α}
    (hnd : l.Nodup) (p : α → Bool) :
    (l.filter p).length = 1 ↔ ∃! x, x ∈ l ∧ p x = true := by
  classical
  constructor
  · intro hlen
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
    have hxm : x ∈ l.filter p := hx ▸ List.mem_singleton_self x
    obtain ⟨hxl, hpx⟩ := List.mem_filter.mp hxm
    refine ⟨x, ⟨hxl, hpx⟩, fun y ⟨hyl, hpy⟩ ↦ ?_⟩
    have hym : y ∈ l.filter p := List.mem_filter.mpr ⟨hyl, hpy⟩
    rw [hx, List.mem_singleton] at hym
    exact hym
  · rintro ⟨x, ⟨hxl, hpx⟩, huniq⟩
    have hsub : ∀ y, y ∈ l.filter p ↔ y = x := fun y ↦ by
      rw [List.mem_filter]
      exact ⟨fun ⟨hyl, hpy⟩ ↦ huniq y ⟨hyl, hpy⟩, fun hy ↦ hy ▸ ⟨hxl, hpx⟩⟩
    have hndf : (l.filter p).Nodup := hnd.filter p
    have hperm : (l.filter p).Perm [x] := by
      refine List.perm_of_nodup_nodup_toFinset_eq hndf (List.nodup_singleton x) ?_
      ext y; simpa [List.mem_toFinset] using hsub y
    simpa using hperm.length_eq

/-- Contracting a W-spider at every vertex of a simple graph `⟨List.range V, edges⟩` counts
precisely its perfect matchings `PerfMatch`. -/
theorem sum_wSpiderTensor_eq_perfMatch (V : ℕ) (edges : List (ℕ × ℕ))
    (hvalid : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < V) (hnodup : edges.Nodup) :
    (∑ b : Fin edges.length → Bool,
      ∏ u : Fin V, wSpiderTensor (incEdgeIdxs edges u.1).length
        (fun j ↦ b ((incEdgeIdxs edges u.1)[j]))) =
    (PerfMatch ⟨List.range V, edges⟩ : ℂ) := by
  classical
  let G : Graph := ⟨List.range V, edges⟩
  let P (b : Fin edges.length → Bool) : Prop :=
    ∀ u : Fin V, ((incEdgeIdxs edges u.1).filter fun e ↦ b e).length = 1
  have hprod : ∀ b : Fin edges.length → Bool,
      (∏ u : Fin V, wSpiderTensor (incEdgeIdxs edges u.1).length
        (fun j ↦ b ((incEdgeIdxs edges u.1)[j]))) =
      if P b then (1 : ℂ) else 0 := by
    intro b
    have hterm : ∀ u : Fin V,
        wSpiderTensor (incEdgeIdxs edges u.1).length (fun j ↦ b ((incEdgeIdxs edges u.1)[j])) =
        if ((incEdgeIdxs edges u.1).filter fun e ↦ b e).length = 1 then (1 : ℂ) else 0 := by
      intro u
      rw [wSpiderTensor_eq_ite, card_filter_fin_eq_list_filter]
    simp_rw [hterm]
    by_cases hP : P b
    · simp only [hP, ↓reduceIte]
      exact Finset.prod_eq_one fun u _ ↦ by simp only [hP u, ↓reduceIte]
    · simp only [hP, ↓reduceIte]
      dsimp only [P] at hP
      push Not at hP
      obtain ⟨u, hu⟩ := hP
      exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hu])
  simp_rw [hprod]
  have hsum_card :
      (∑ b : Fin edges.length → Bool, if P b then (1 : ℂ) else 0) =
      (Fintype.card {b : Fin edges.length → Bool // P b} : ℂ) := by
    rw [Finset.sum_boole, Fintype.card_subtype]
  rw [hsum_card]
  congr 1
  let eEquiv : {b : Fin edges.length → Bool // P b} ≃
      {M : G.induced.Subgraph // M.IsPerfectMatching} :=
    { toFun := fun ⟨b, hb⟩ ↦
        ⟨{ verts := Set.univ
           Adj := fun u w ↦ ∃ e : Fin edges.length, b e = true ∧
             ((edges[e].1 = u.1 ∧ edges[e].2 = w.1) ∨
              (edges[e].1 = w.1 ∧ edges[e].2 = u.1))
           adj_sub := by
             rintro u w ⟨e, _, hpair⟩
             rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
             have hlt := (hvalid edges[e] (List.getElem_mem e.2)).1
             rcases hpair with ⟨hu, hw⟩ | ⟨hw, hu⟩
             · exact ⟨by omega, Or.inl (by rw [← hu, ← hw]; exact List.getElem_mem e.2)⟩
             · exact ⟨by omega, Or.inr (by rw [← hu, ← hw]; exact List.getElem_mem e.2)⟩
           edge_vert := fun _ ↦ Set.mem_univ _
           symm := ⟨fun _ _ ⟨e, hbe, h⟩ ↦ ⟨e, hbe, h.symm⟩⟩ },
         by
           rw [_root_.SimpleGraph.Subgraph.isPerfectMatching_iff]
           intro u
           have huV : u.1 < V := List.mem_range.mp u.2
           obtain ⟨e, ⟨he_mem, hbe⟩, huniq⟩ :=
             (list_filter_length_eq_one_iff (nodup_incEdgeIdxs edges u.1) b).mp (hb ⟨u.1, huV⟩)
           have he_end := mem_incEdgeIdxs_iff.mp he_mem
           have hve := hvalid edges[e] (List.getElem_mem e.2)
           let wN : ℕ := if edges[e].1 = u.1 then edges[e].2 else edges[e].1
           have hwN_lt : wN < V := by
             dsimp only [wN]; split_ifs <;> omega
           refine ⟨⟨wN, List.mem_range.mpr hwN_lt⟩, ?_, ?_⟩
           · refine ⟨e, hbe, ?_⟩
             rcases he_end with h1 | h2
             · have hwN : wN = edges[e].2 := by simp only [wN, h1, ↓reduceIte]
               exact Or.inl ⟨h1, hwN.symm⟩
             · have hne : edges[e].1 ≠ u.1 := by omega
               have hwN : wN = edges[e].1 := by simp only [wN, hne, ↓reduceIte]
               exact Or.inr ⟨hwN.symm, h2⟩
           · rintro w' ⟨e', hbe', hpair'⟩
             have he'_mem : e' ∈ incEdgeIdxs edges u.1 := by
               rw [mem_incEdgeIdxs_iff]
               rcases hpair' with ⟨h1, _⟩ | ⟨_, h2⟩
               · exact Or.inl h1
               · exact Or.inr h2
             have he'_eq : e' = e := huniq e' ⟨he'_mem, hbe'⟩
             rcases he'_eq with rfl
             apply Subtype.ext
             rcases he_end with h1 | h2
             · have hwN : wN = edges[e'].2 := by simp only [wN, h1, ↓reduceIte]
               change w'.1 = wN
               rw [hwN]
               rcases hpair' with ⟨_, hw'⟩ | ⟨_, _⟩
               · exact hw'.symm
               · omega
             · have hne : edges[e'].1 ≠ u.1 := by omega
               have hwN : wN = edges[e'].1 := by simp only [wN, hne, ↓reduceIte]
               change w'.1 = wN
               rw [hwN]
               rcases hpair' with ⟨_, _⟩ | ⟨hw', _⟩
               · omega
               · exact hw'.symm⟩
      invFun := fun ⟨M, hM⟩ ↦
        ⟨fun e ↦ decide (M.Adj
            ⟨edges[e].1, List.mem_range.mpr
              ((hvalid _ (List.getElem_mem e.2)).1.trans (hvalid _ (List.getElem_mem e.2)).2)⟩
            ⟨edges[e].2, List.mem_range.mpr (hvalid _ (List.getElem_mem e.2)).2⟩),
         by
           intro u
           rw [list_filter_length_eq_one_iff (nodup_incEdgeIdxs edges u.1)]
           rw [_root_.SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
           obtain ⟨w, hMw, hw_uniq⟩ := hM ⟨u.1, List.mem_range.mpr u.2⟩
           have hG := M.adj_sub hMw
           rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hG
           obtain ⟨hne, hmem⟩ := hG
           dsimp only [G] at hmem
           have hwV : w.1 < V := List.mem_range.mp w.2
           rcases hmem with hmem | hmem
           · obtain ⟨e, he_lt, he_eq⟩ := List.getElem_of_mem hmem
             have he1 : edges[e].1 = u.1 := congrArg Prod.fst he_eq
             have he2 : edges[e].2 = w.1 := congrArg Prod.snd he_eq
             have hve := hvalid _ (List.getElem_mem he_lt)
             refine ⟨⟨e, he_lt⟩, ⟨mem_incEdgeIdxs_iff.mpr (Or.inl he1), ?_⟩, ?_⟩
             · simp only [decide_eq_true_eq]
               convert hMw using 1 <;>
                 (refine Subtype.ext ?_
                  first | exact he1 | exact he2)
             · rintro e' ⟨he'_mem, hbe'⟩
               simp only [decide_eq_true_eq] at hbe'
               have he'_end := mem_incEdgeIdxs_iff.mp he'_mem
               have hve' : edges[e'].1 < edges[e'].2 ∧ edges[e'].2 < V :=
                 hvalid _ (List.getElem_mem e'.2)
               rcases he'_end with h1 | h2
               · have hw' : ⟨edges[e'].2, List.mem_range.mpr hve'.2⟩ = w := by
                   refine hw_uniq _ ?_
                   convert hbe' using 1; exact Subtype.ext h1.symm
                 have hw'_val : edges[e'].2 = w.1 := congrArg Subtype.val hw'
                 have he_pair : edges[e'.1] = edges[e] :=
                   Prod.ext (h1.trans he1.symm) (hw'_val.trans he2.symm)
                 exact Fin.ext (hnodup.getElem_inj_iff.mp he_pair)
               · have hMw' : M.Adj ⟨u.1, List.mem_range.mpr u.2⟩
                     ⟨edges[e'].1, List.mem_range.mpr (hve'.1.trans hve'.2)⟩ := by
                   convert M.symm.symm _ _ hbe' using 1; refine Subtype.ext ?_; exact h2.symm
                 have hw'_val : edges[e'].1 = w.1 := congrArg Subtype.val (hw_uniq _ hMw')
                 exfalso; omega
           · obtain ⟨e, he_lt, he_eq⟩ := List.getElem_of_mem hmem
             have he1 : edges[e].1 = w.1 := congrArg Prod.fst he_eq
             have he2 : edges[e].2 = u.1 := congrArg Prod.snd he_eq
             have hve := hvalid _ (List.getElem_mem he_lt)
             refine ⟨⟨e, he_lt⟩, ⟨mem_incEdgeIdxs_iff.mpr (Or.inr he2), ?_⟩, ?_⟩
             · simp only [decide_eq_true_eq]
               convert M.symm.symm _ _ hMw using 1 <;>
                 (refine Subtype.ext ?_
                  first | exact he1 | exact he2)
             · rintro e' ⟨he'_mem, hbe'⟩
               simp only [decide_eq_true_eq] at hbe'
               have he'_end := mem_incEdgeIdxs_iff.mp he'_mem
               have hve' : edges[e'].1 < edges[e'].2 ∧ edges[e'].2 < V :=
                 hvalid _ (List.getElem_mem e'.2)
               rcases he'_end with h1 | h2
               · have hw' : ⟨edges[e'].2, List.mem_range.mpr hve'.2⟩ = w := by
                   refine hw_uniq _ ?_
                   convert hbe' using 1; exact Subtype.ext h1.symm
                 have hw'_val : edges[e'].2 = w.1 := congrArg Subtype.val hw'
                 exfalso; omega
               · have hMw' : M.Adj ⟨u.1, List.mem_range.mpr u.2⟩
                     ⟨edges[e'].1, List.mem_range.mpr (hve'.1.trans hve'.2)⟩ := by
                   convert M.symm.symm _ _ hbe' using 1; refine Subtype.ext ?_; exact h2.symm
                 have hw'_val : edges[e'].1 = w.1 := congrArg Subtype.val (hw_uniq _ hMw')
                 have he_pair : edges[e'.1] = edges[e] :=
                   Prod.ext (hw'_val.trans he1.symm) (h2.trans he2.symm)
                 exact Fin.ext (hnodup.getElem_inj_iff.mp he_pair)⟩
      left_inv := fun ⟨b, hb⟩ ↦ by
        apply Subtype.ext; funext e
        rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
        have hve : edges[e].1 < edges[e].2 ∧ edges[e].2 < V := hvalid _ (List.getElem_mem e.2)
        constructor
        · rintro ⟨e', hbe', hpair⟩
          have hve' : edges[e'].1 < edges[e'].2 ∧ edges[e'].2 < V :=
            hvalid _ (List.getElem_mem e'.2)
          have he'_eq : e' = e := by
            rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Fin.ext (hnodup.getElem_inj_iff.mp (Prod.ext h1 h2))
            · exfalso; omega
          rwa [← he'_eq]
        · intro hbe
          exact ⟨e, hbe, Or.inl ⟨rfl, rfl⟩⟩
      right_inv := fun ⟨M, hM⟩ ↦ by
        apply Subtype.ext
        have hM_verts : M.verts = Set.univ := by
          ext x
          simp only [Set.mem_univ, iff_true]
          rw [_root_.SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
          obtain ⟨w, hw, _⟩ := hM x
          exact M.edge_vert hw
        ext x y
        · simp [hM_verts]
        · constructor
          · rintro ⟨e, hbe, hpair⟩
            simp only [decide_eq_true_eq] at hbe
            dsimp only
            rcases hpair with ⟨hx, hy⟩ | ⟨hy, hx⟩
            · convert hbe using 1
              · exact Subtype.ext hx.symm
              · exact Subtype.ext hy.symm
            · convert M.symm.symm _ _ hbe using 1
              · exact Subtype.ext hx.symm
              · exact Subtype.ext hy.symm
          · intro hMxy
            have hG := M.adj_sub hMxy
            rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hG
            obtain ⟨_, hmem⟩ := hG
            dsimp only [G] at hmem
            rcases hmem with hmem | hmem
            · obtain ⟨e, he_lt, he_eq⟩ := List.getElem_of_mem hmem
              have he1 : edges[e].1 = x.1 := congrArg Prod.fst he_eq
              have he2 : edges[e].2 = y.1 := congrArg Prod.snd he_eq
              refine ⟨⟨e, he_lt⟩, ?_, Or.inl ⟨he1, he2⟩⟩
              simp only [decide_eq_true_eq]
              convert hMxy using 1 <;> (refine Subtype.ext ?_; first | exact he1 | exact he2)
            · obtain ⟨e, he_lt, he_eq⟩ := List.getElem_of_mem hmem
              have he1 : edges[e].1 = y.1 := congrArg Prod.fst he_eq
              have he2 : edges[e].2 = x.1 := congrArg Prod.snd he_eq
              refine ⟨⟨e, he_lt⟩, ?_, Or.inr ⟨he1, he2⟩⟩
              simp only [decide_eq_true_eq]
              convert M.symm.symm _ _ hMxy using 1 <;>
                (refine Subtype.ext ?_; first | exact he1 | exact he2) }
  rw [PerfMatch_def, Nat.card_eq_fintype_card]
  exact Fintype.card_congr eEquiv

/-- Parity handshaking lemma for a W-spider network with `V` vertices, internal edges `edges`,
and a single external dangling wire `z : Bool` attached at vertex `v_z < V`: any nonzero term
forces `V % 2 = if z then 1 else 0`. -/
theorem wSpider_parity_of_nonzero (V : ℕ) (edges : List (ℕ × ℕ)) (v_z : ℕ) (hv_z : v_z < V)
    (hvalid : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < V)
    (b : Fin edges.length → Bool) (z : Bool)
    (hdeg : ∀ u : Fin V,
      ((incEdgeIdxs edges u.1).filter fun e ↦ b e).length +
        (if u.1 = v_z ∧ z = true then 1 else 0) = 1) :
    V % 2 = if z then 1 else 0 := by
  have hsum_V :
      (∑ u : Fin V, (((incEdgeIdxs edges u.1).filter fun e ↦ b e).length +
        (if u.1 = v_z ∧ z = true then 1 else 0))) = V := by
    simp [hdeg]
  have hsum_inc :
      (∑ u : Fin V, ((incEdgeIdxs edges u.1).filter fun e ↦ b e).length) =
      2 * (Finset.univ.filter fun e : Fin edges.length ↦ b e = true).card := by
    have hcount_u : ∀ u : Fin V,
        ((incEdgeIdxs edges u.1).filter fun e ↦ b e).length =
        (Finset.univ.filter fun e : Fin edges.length ↦
          b e = true ∧ (edges[e].1 = u.1 ∨ edges[e].2 = u.1)).card := by
      intro u
      rw [← card_filter_fin_eq_list_filter (incEdgeIdxs edges u.1) b]
      refine Finset.card_bij (fun j _ ↦ (incEdgeIdxs edges u.1)[j]) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, hj.2, mem_incEdgeIdxs_iff.mp (List.getElem_mem j.2)⟩
      · intro j₁ _ j₂ _ hij
        exact Fin.ext ((nodup_incEdgeIdxs edges u.1).getElem_inj_iff.mp hij)
      · intro e he
        rw [Finset.mem_filter] at he
        obtain ⟨j, hj_lt, hj⟩ := List.getElem_of_mem (mem_incEdgeIdxs_iff.mpr he.2.2)
        refine ⟨⟨j, hj_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hj] using he.2.1⟩,
          hj⟩
    simp_rw [hcount_u, Finset.card_filter]
    rw [Finset.sum_comm]
    have hsum_e : ∀ e : Fin edges.length,
        (∑ u : Fin V,
          if b e = true ∧ (edges[e].1 = u.1 ∨ edges[e].2 = u.1) then 1 else 0) =
        if b e = true then 2 else 0 := by
      intro e
      by_cases hbe : b e = true
      · have hve : edges[e].1 < edges[e].2 ∧ edges[e].2 < V := hvalid _ (List.getElem_mem e.2)
        let u₁ := edges[e].1
        let u₂ := edges[e].2
        have hu1 : u₁ < V := hve.1.trans hve.2
        have hu2 : u₂ < V := hve.2
        have hne : (⟨u₁, hu1⟩ : Fin V) ≠ ⟨u₂, hu2⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [hbe, true_and, ↓reduceIte]
        have hsplit : (∑ u : Fin V, if edges[e].1 = u.1 ∨ edges[e].2 = u.1 then 1 else 0) =
            ∑ u : Fin V, ((if u = ⟨u₁, hu1⟩ then 1 else 0) +
              (if u = ⟨u₂, hu2⟩ then 1 else 0)) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          change (if u₁ = u.1 ∨ u₂ = u.1 then 1 else 0) = _
          by_cases h1 : u = ⟨u₁, hu1⟩ <;> by_cases h2 : u = ⟨u₂, hu2⟩
          · exact absurd (h1.symm.trans h2) hne
          · have h1v : u₁ = u.1 := (congrArg Fin.val h1).symm
            calc (if u₁ = u.1 ∨ u₂ = u.1 then 1 else 0) = 1 := by simp [h1v]
              _ = (if u = ⟨u₁, hu1⟩ then 1 else 0) + (if u = ⟨u₂, hu2⟩ then 1 else 0) := by
                simp only [h2, ↓reduceIte, add_zero]; simp [h1]
          · have h2v : u₂ = u.1 := (congrArg Fin.val h2).symm
            calc (if u₁ = u.1 ∨ u₂ = u.1 then 1 else 0) = 1 := by simp [h2v]
              _ = (if u = ⟨u₁, hu1⟩ then 1 else 0) + (if u = ⟨u₂, hu2⟩ then 1 else 0) := by
                simp only [h1, ↓reduceIte, zero_add]; simp [h2]
          · have h1v : u₁ ≠ u.1 := fun h ↦ h1 (Fin.ext h.symm)
            have h2v : u₂ ≠ u.1 := fun h ↦ h2 (Fin.ext h.symm)
            simp only [h1, h2, h1v, h2v, or_self, ↓reduceIte, add_zero]
        rw [hsplit, Finset.sum_add_distrib]
        simp
      · simp [hbe]
    simp_rw [hsum_e]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hbe : b e = true <;> simp [hbe]
  have hsum_z :
      (∑ u : Fin V, if u.1 = v_z ∧ z = true then 1 else 0) = if z then 1 else 0 := by
    by_cases hz : z = true
    · simp only [hz, ↓reduceIte, and_true]
      have heq : (∑ u : Fin V, if u.1 = v_z then 1 else 0) =
          ∑ u : Fin V, if u = ⟨v_z, hv_z⟩ then 1 else 0 :=
        Finset.sum_congr rfl fun u _ ↦ by simp [Fin.ext_iff]
      rw [heq]; simp
    · simp [hz]
  rw [Finset.sum_add_distrib, hsum_inc, hsum_z] at hsum_V
  cases hz : z <;> simp only [hz, ↓reduceIte, Bool.false_eq_true] at hsum_V ⊢ <;> omega

/-! ### 2. Integer ZW-to-W Tensor Identities and Gadget Chains -/

/-- Integer-valued W-spider tensor (`1` iff Hamming weight is `1`, else `0`). -/
@[expose]
def wInt (n : ℕ) (x : Fin n → Bool) : ℤ :=
  if (Finset.univ.filter fun j ↦ x j = true).card = 1 then 1 else 0

lemma wInt_def (n : ℕ) (x : Fin n → Bool) :
    wInt n x = if (Finset.univ.filter fun j ↦ x j = true).card = 1 then 1 else 0 := rfl

@[simp]
lemma wInt_cast (n : ℕ) (x : Fin n → Bool) : (wInt n x : ℂ) = wSpiderTensor n x := by
  simp only [wInt, wSpiderTensor_eq_ite]
  split_ifs <;> simp

/-- Integer-valued ZW Z-spider tensor (`1` on all `false`, `-1` on all `true`, `0` otherwise). -/
@[expose]
def zwZInt (n : ℕ) (x : Fin n → Bool) : ℤ :=
  (if ∀ j, x j = false then 1 else 0) + (if ∀ j, x j = true then -1 else 0)

@[simp]
lemma zwZInt_cast (n : ℕ) (x : Fin n → Bool) : (zwZInt n x : ℂ) = zwZSpiderTensor n x := by
  simp only [zwZInt, zwZSpiderTensor_eq_ite]
  push_cast
  split_ifs <;> simp

lemma zw_z_spider_fusion_int (m n : ℕ) (x : Fin m → Bool) (y : Fin n → Bool) :
    (∑ u : Bool, ∑ v : Bool,
      zwZInt (m + 1) (Fin.snoc (α := fun _ ↦ Bool) x u) * zwZInt 2 ![u, v] *
        zwZInt (n + 1) (Fin.cons v y)) =
      zwZInt (m + n) (Fin.append x y) := by
  apply Int.cast_injective (α := ℂ)
  simp only [Int.cast_sum, Int.cast_mul, zwZInt_cast]
  exact zw_z_spider_fusion m n x y

lemma zw_z3_gadget_eq_int (x₀ x₁ x₂ : Bool) :
    2 * zwZInt 3 ![x₀, x₁, x₂] =
      ∑ z : Bool, ∑ e₀₆ : Bool, ∑ e₂₄ : Bool, ∑ e₁₅ : Bool,
        ∑ e₁₇ : Bool, ∑ e₁₇' : Bool, ∑ e₃₇ : Bool, ∑ e₃₅ : Bool,
        ∑ e₃₅' : Bool, ∑ e₄₅ : Bool, ∑ e₅₆ : Bool, ∑ e₆₇ : Bool, ∑ e₄₇ : Bool,
          wInt 2 ![x₀, e₀₆] * wInt 2 ![x₂, e₂₄] *
          wInt 3 ![x₁, e₁₅, e₁₇] * wInt 3 ![z, e₃₇, e₃₅] *
          wInt 3 ![e₄₅, e₄₇, e₂₄] * wInt 3 ![e₅₆, e₆₇, e₀₆] *
          wInt 4 ![e₄₅, e₅₆, e₁₅, e₃₅'] * wInt 4 ![e₆₇, e₄₇, e₁₇', e₃₇] *
          zwZInt 1 ![z] * zwZInt 2 ![e₁₇, e₁₇'] * zwZInt 2 ![e₃₅, e₃₅'] := by
  have hcast : ∀ f : Bool → ℤ,
      ((∑ x : Bool, f x : ℤ) : ℂ) = ∑ x : Bool, (f x : ℂ) := fun _ ↦ Int.cast_sum _ _
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_mul, Int.cast_ofNat, zwZInt_cast, zw_z3_gadget_eq x₀ x₁ x₂,
    ← mul_assoc, mul_one_div_cancel (by norm_num : (2 : ℂ) ≠ 0), one_mul]
  symm
  iterate 13 (rw [hcast]; refine Finset.sum_congr rfl fun _ _ ↦ ?_)
  simp only [Int.cast_mul, wInt_cast, zwZInt_cast]

lemma zw_diag12_gadget_eq_int (x₀ x₁ : Bool) :
    (∑ y₀ : Bool, ∑ y₁ : Bool, ∑ e₁₂ : Bool, ∑ e₂₃ : Bool, ∑ e₃₄ : Bool, ∑ e₁₄ : Bool,
      wInt 2 ![x₀, y₀] * wInt 2 ![x₁, y₁] *
      wInt 3 ![y₀, e₁₂, e₁₄] * wInt 3 ![y₁, e₁₂, e₂₃] *
      wInt 2 ![e₂₃, e₃₄] * wInt 2 ![e₃₄, e₁₄]) =
      if x₀ = x₁ then (if x₀ then 2 else 1) else 0 := by
  apply Int.cast_injective (α := ℂ)
  simp only [Int.cast_sum, Int.cast_mul, wInt_cast]
  have h := zw_diag12_gadget_eq x₀ x₁
  split_ifs at h ⊢ <;> simpa using h

lemma zw_z1_merge_gadget_eq_int (x₀ x₁ : Bool) :
    zwZInt 1 ![x₀] * zwZInt 1 ![x₁] =
      ∑ u : Bool, ∑ v : Bool, ∑ w : Bool, ∑ y : Bool, ∑ z : Bool,
        wInt 3 ![x₀, u, v] * wInt 2 ![x₁, y] *
        wInt 3 ![y, u, w] * wInt 3 ![v, w, z] * zwZInt 1 ![z] := by
  apply Int.cast_injective (α := ℂ)
  simp only [Int.cast_sum, Int.cast_mul, wInt_cast, zwZInt_cast]
  exact zw_z1_merge_gadget_eq x₀ x₁

/-- Single `diag(1, 2)` W-spider gadget integrand on `6` internal wires `w : Fin 6 → Bool`. -/
@[expose]
def diag12Step (a b : Bool) (w : Fin 6 → Bool) : ℤ :=
  wInt 2 ![a, w 0] * wInt 2 ![b, w 1] *
  wInt 3 ![w 0, w 2, w 5] * wInt 3 ![w 1, w 2, w 3] *
  wInt 2 ![w 3, w 4] * wInt 2 ![w 4, w 5]

lemma diag12Step_def (a b : Bool) (w : Fin 6 → Bool) :
    diag12Step a b w =
      wInt 2 ![a, w 0] * wInt 2 ![b, w 1] *
      wInt 3 ![w 0, w 2, w 5] * wInt 3 ![w 1, w 2, w 3] *
      wInt 2 ![w 3, w 4] * wInt 2 ![w 4, w 5] := rfl

lemma sum_diag12Step (a b : Bool) :
    (∑ w : Fin 6 → Bool, diag12Step a b w) =
      if a = b then (if a then 2 else 1) else 0 := by
  let e : (Fin 6 → Bool) ≃ Bool × Bool × Bool × Bool × Bool × Bool :=
    { toFun := fun w ↦ (w 0, w 1, w 2, w 3, w 4, w 5)
      invFun := fun t ↦ ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2]
      left_inv := fun w ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ ↦ rfl }
  dsimp only [diag12Step]
  rw [Fintype.sum_equiv e (fun w ↦ wInt 2 ![a, w 0] * wInt 2 ![b, w 1] *
      wInt 3 ![w 0, w 2, w 5] * wInt 3 ![w 1, w 2, w 3] *
      wInt 2 ![w 3, w 4] * wInt 2 ![w 4, w 5])
    (fun t ↦ wInt 2 ![a, t.1] * wInt 2 ![b, t.2.1] *
      wInt 3 ![t.1, t.2.2.1, t.2.2.2.2.2] * wInt 3 ![t.2.1, t.2.2.1, t.2.2.2.1] *
      wInt 2 ![t.2.2.2.1, t.2.2.2.2.1] * wInt 2 ![t.2.2.2.2.1, t.2.2.2.2.2]) (fun _ ↦ rfl)]
  simp only [Fintype.sum_prod_type]
  exact zw_diag12_gadget_eq_int a b

/-- Product of `t' + 1` copies of `diag(1, 2)` in series with link wires `lk : Fin t' → Bool`. -/
@[expose]
def diag12Prod (t' : ℕ) (a b : Bool) (lk : Fin t' → Bool)
    (w : Fin (t' + 1) → Fin 6 → Bool) : ℤ :=
  ∏ s : Fin (t' + 1),
    diag12Step
      (if h0 : s.1 = 0 then a else lk ⟨s.1 - 1, by omega⟩)
      (if hL : s.1 + 1 = t' + 1 then b else lk ⟨s.1, by omega⟩)
      (w s)

lemma diag12Prod_def (t' : ℕ) (a b : Bool) (lk : Fin t' → Bool)
    (w : Fin (t' + 1) → Fin 6 → Bool) :
    diag12Prod t' a b lk w =
      ∏ s : Fin (t' + 1),
        diag12Step
          (if h0 : s.1 = 0 then a else lk ⟨s.1 - 1, by omega⟩)
          (if hL : s.1 + 1 = t' + 1 then b else lk ⟨s.1, by omega⟩)
          (w s) := rfl

private lemma fin_snoc_apply_eq {α : Type*} {m : ℕ} (g : Fin m → α) (v : α)
    (i : Fin (m + 1)) :
    Fin.snoc (α := fun _ ↦ α) g v i = if h : i.1 < m then g ⟨i.1, h⟩ else v := by
  by_cases h : i.1 < m
  · simp only [h, ↓reduceDIte]
    conv_lhs => rw [show i = Fin.castSucc ⟨i.1, h⟩ from Fin.ext rfl, Fin.snoc_castSucc]
  · simp only [h, ↓reduceDIte]
    conv_lhs => rw [show i = Fin.last m from Fin.ext (by simp; omega), Fin.snoc_last]

lemma sum_diag12Prod (t' : ℕ) (a b : Bool) :
    (∑ lk : Fin t' → Bool, ∑ w : Fin (t' + 1) → Fin 6 → Bool, diag12Prod t' a b lk w) =
      if a = b then (if a then (2 : ℤ) ^ (t' + 1) else 1) else 0 := by
  induction t' generalizing b with
  | zero =>
    rw [Fintype.sum_unique]
    let e0 : (Fin (0 + 1) → Fin 6 → Bool) ≃ (Fin 6 → Bool) :=
      { toFun := fun w ↦ w 0
        invFun := fun f _ ↦ f
        left_inv := fun w ↦ by ext i j; fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.sum_equiv e0 _ (fun f ↦ diag12Step a b f)
      (fun w ↦ by
        dsimp only [e0, diag12Prod]
        rw [Fin.prod_univ_one]
        simp only [Fin.val_zero, ↓reduceDIte]
        rfl)]
    simpa using sum_diag12Step a b
  | succ t' ih =>
    let eLk : (Fin (t' + 1) → Bool) ≃ (Fin t' → Bool) × Bool :=
      { toFun := fun f ↦ (Fin.init f, f (Fin.last t'))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun f ↦ Fin.snoc_init_self f
        right_inv := fun ⟨g, x⟩ ↦ by simp }
    let eW : (Fin (t' + 2) → Fin 6 → Bool) ≃ (Fin (t' + 1) → Fin 6 → Bool) × (Fin 6 → Bool) :=
      { toFun := fun f ↦ (Fin.init f, f (Fin.last (t' + 1)))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun f ↦ Fin.snoc_init_self f
        right_inv := fun ⟨g, x⟩ ↦ by simp }
    rw [Fintype.sum_equiv eLk _ (fun p ↦ ∑ w : Fin (t' + 2) → Fin 6 → Bool,
        diag12Prod (t' + 1) a b (Fin.snoc p.1 p.2) w) (fun lk ↦ by simp [eLk]),
      Fintype.sum_prod_type]
    have hsplit : ∀ (lk : Fin t' → Bool) (mid : Bool),
        (∑ w : Fin (t' + 2) → Fin 6 → Bool, diag12Prod (t' + 1) a b (Fin.snoc lk mid) w) =
        (∑ w₀ : Fin (t' + 1) → Fin 6 → Bool, diag12Prod t' a mid lk w₀) *
          (∑ w₁ : Fin 6 → Bool, diag12Step mid b w₁) := by
      intro lk mid
      rw [Fintype.sum_equiv eW _ (fun q ↦ diag12Prod t' a mid lk q.1 * diag12Step mid b q.2)
        (fun w ↦ ?_)]
      · rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w₀ _ ↦ by dsimp only; rw [← Finset.mul_sum]
      · dsimp only [eW, diag12Prod]
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun s _ ↦ ?_
          have hs_lt : s.1 < t' + 1 := s.2
          have hne_last : ¬ (s.1 + 1 = t' + 2) := by omega
          simp only [Fin.val_castSucc, hne_last, ↓reduceDIte, fin_snoc_apply_eq]
          by_cases h0 : s.1 = 0 <;> by_cases hL : s.1 + 1 = t' + 1 <;>
            simp only [h0, hL, ↓reduceDIte]
          all_goals
            split_ifs <;> first | rfl | omega
        · simp only [Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            fin_snoc_apply_eq, Nat.add_sub_cancel, lt_self_iff_false]
          rfl
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    have hfactor : ∀ mid : Bool,
        (∑ lk : Fin t' → Bool,
          (∑ w₀ : Fin (t' + 1) → Fin 6 → Bool, diag12Prod t' a mid lk w₀) *
            (∑ w₁ : Fin 6 → Bool, diag12Step mid b w₁)) =
        (∑ lk : Fin t' → Bool, ∑ w₀ : Fin (t' + 1) → Fin 6 → Bool, diag12Prod t' a mid lk w₀) *
          (∑ w₁ : Fin 6 → Bool, diag12Step mid b w₁) := by
      intro mid; rw [← Finset.sum_mul]
    simp_rw [hfactor, ih, sum_diag12Step, Fintype.sum_bool]
    cases a <;> cases b <;> simp [pow_succ]

theorem sum_diag12Prod_modEq (t' : ℕ) (a b : Bool) :
    (∑ lk : Fin t' → Bool, ∑ w : Fin (t' + 1) → Fin 6 → Bool, diag12Prod t' a b lk w) ≡
      zwZInt 2 ![a, b] [ZMOD ((2 : ℤ) ^ (t' + 1) + 1)] := by
  rw [sum_diag12Prod]
  have hzw : zwZInt 2 ![a, b] = if a = b then (if a then (-1 : ℤ) else 1) else 0 := by
    cases a <;> cases b <;> simp [zwZInt, Fin.forall_fin_two]
  rw [hzw]
  exact zw_z2_mod_gadget_eq (t' + 1) a b

/-- Single `Z_1`-merge W-spider gadget integrand on `4` internal wires `mw : Fin 4 → Bool`. -/
@[expose]
def z1MergeStep (x₀ x₁ z : Bool) (mw : Fin 4 → Bool) : ℤ :=
  wInt 3 ![x₀, mw 0, mw 1] * wInt 2 ![x₁, mw 3] *
  wInt 3 ![mw 3, mw 0, mw 2] * wInt 3 ![mw 1, mw 2, z]

lemma z1MergeStep_def (x₀ x₁ z : Bool) (mw : Fin 4 → Bool) :
    z1MergeStep x₀ x₁ z mw =
      wInt 3 ![x₀, mw 0, mw 1] * wInt 2 ![x₁, mw 3] *
      wInt 3 ![mw 3, mw 0, mw 2] * wInt 3 ![mw 1, mw 2, z] := rfl

lemma sum_z1MergeStep (x₀ x₁ : Bool) :
    (∑ z : Bool, ∑ mw : Fin 4 → Bool, z1MergeStep x₀ x₁ z mw * zwZInt 1 ![z]) =
      zwZInt 1 ![x₀] * zwZInt 1 ![x₁] := by
  let e : (Fin 4 → Bool) ≃ Bool × Bool × Bool × Bool :=
    { toFun := fun mw ↦ (mw 0, mw 1, mw 2, mw 3)
      invFun := fun t ↦ ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      left_inv := fun mw ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  have hstep : ∀ z : Bool,
      (∑ mw : Fin 4 → Bool, z1MergeStep x₀ x₁ z mw * zwZInt 1 ![z]) =
      ∑ u : Bool, ∑ v : Bool, ∑ w : Bool, ∑ y : Bool,
        wInt 3 ![x₀, u, v] * wInt 2 ![x₁, y] *
          wInt 3 ![y, u, w] * wInt 3 ![v, w, z] * zwZInt 1 ![z] := by
    intro z
    dsimp only [z1MergeStep]
    rw [Fintype.sum_equiv e (fun mw ↦
        wInt 3 ![x₀, mw 0, mw 1] * wInt 2 ![x₁, mw 3] *
        wInt 3 ![mw 3, mw 0, mw 2] * wInt 3 ![mw 1, mw 2, z] * zwZInt 1 ![z])
      (fun t ↦
        wInt 3 ![x₀, t.1, t.2.1] * wInt 2 ![x₁, t.2.2.2] *
        wInt 3 ![t.2.2.2, t.1, t.2.2.1] * wInt 3 ![t.2.1, t.2.2.1, z] * zwZInt 1 ![z])
      (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  have hswap1 : ∀ u : Bool,
      (∑ z : Bool, ∑ v : Bool, ∑ w : Bool, ∑ y : Bool,
        wInt 3 ![x₀, u, v] * wInt 2 ![x₁, y] *
          wInt 3 ![y, u, w] * wInt 3 ![v, w, z] * zwZInt 1 ![z]) =
      ∑ v : Bool, ∑ w : Bool, ∑ y : Bool, ∑ z : Bool,
        wInt 3 ![x₀, u, v] * wInt 2 ![x₁, y] *
          wInt 3 ![y, u, w] * wInt 3 ![v, w, z] * zwZInt 1 ![z] := by
    intro u
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm
  simp_rw [hswap1]
  exact (zw_z1_merge_gadget_eq_int x₀ x₁).symm

/-- Product of `k'` `Z_1`-merge gadgets combining `zIn : Fin (k' + 1) → Bool` into `zFinal`. -/
@[expose]
def z1MergeProd (k' : ℕ) (zIn : Fin (k' + 1) → Bool) (zOut : Fin k' → Bool)
    (mw : Fin k' → Fin 4 → Bool) : ℤ :=
  ∏ j : Fin k',
    z1MergeStep
      (if _h0 : j.1 = 0 then zIn 0 else zOut ⟨j.1 - 1, by omega⟩)
      (zIn ⟨j.1 + 1, by omega⟩)
      (zOut j)
      (mw j)

lemma z1MergeProd_def (k' : ℕ) (zIn : Fin (k' + 1) → Bool) (zOut : Fin k' → Bool)
    (mw : Fin k' → Fin 4 → Bool) :
    z1MergeProd k' zIn zOut mw =
      ∏ j : Fin k',
        z1MergeStep
          (if _h0 : j.1 = 0 then zIn 0 else zOut ⟨j.1 - 1, by omega⟩)
          (zIn ⟨j.1 + 1, by omega⟩)
          (zOut j)
          (mw j) := rfl

/-- Final output Boolean wire of the `Z_1`-merge chain. -/
@[expose]
def z1FinalWire (k' : ℕ) (zIn : Fin (k' + 1) → Bool) (zOut : Fin k' → Bool) : Bool :=
  if h : k' = 0 then zIn 0 else zOut ⟨k' - 1, by omega⟩

lemma z1FinalWire_def (k' : ℕ) (zIn : Fin (k' + 1) → Bool) (zOut : Fin k' → Bool) :
    z1FinalWire k' zIn zOut = if h : k' = 0 then zIn 0 else zOut ⟨k' - 1, by omega⟩ := rfl

theorem sum_z1MergeProd (k' : ℕ) (F : (Fin (k' + 1) → Bool) → ℤ) :
    (∑ zIn : Fin (k' + 1) → Bool, F zIn * ∏ i : Fin (k' + 1), zwZInt 1 ![zIn i]) =
      ∑ zIn : Fin (k' + 1) → Bool, ∑ zOut : Fin k' → Bool, ∑ mw : Fin k' → Fin 4 → Bool,
        F zIn * z1MergeProd k' zIn zOut mw * zwZInt 1 ![z1FinalWire k' zIn zOut] := by
  induction k' with
  | zero =>
    refine Finset.sum_congr rfl fun zIn _ ↦ ?_
    rw [Fintype.sum_unique, Fintype.sum_unique]
    simp [z1MergeProd, z1FinalWire]
  | succ k' ih =>
    let eIn : (Fin (k' + 2) → Bool) ≃ (Fin (k' + 1) → Bool) × Bool :=
      { toFun := fun f ↦ (Fin.init f, f (Fin.last (k' + 1)))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun f ↦ Fin.snoc_init_self f
        right_inv := fun ⟨g, x⟩ ↦ by simp }
    let eOut : (Fin (k' + 1) → Bool) ≃ (Fin k' → Bool) × Bool :=
      { toFun := fun f ↦ (Fin.init f, f (Fin.last k'))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun f ↦ Fin.snoc_init_self f
        right_inv := fun ⟨g, x⟩ ↦ by simp }
    let eMW : (Fin (k' + 1) → Fin 4 → Bool) ≃ (Fin k' → Fin 4 → Bool) × (Fin 4 → Bool) :=
      { toFun := fun f ↦ (Fin.init f, f (Fin.last k'))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun f ↦ Fin.snoc_init_self f
        right_inv := fun ⟨g, x⟩ ↦ by simp }
    rw [Fintype.sum_equiv eIn _ (fun p ↦ F (Fin.snoc p.1 p.2) *
        ((∏ i : Fin (k' + 1), zwZInt 1 ![p.1 i]) * zwZInt 1 ![p.2]))
      (fun zIn ↦ by
        dsimp only [eIn]
        conv_lhs => arg 1; rw [← Fin.snoc_init_self zIn]
        conv_lhs => arg 2; rw [Fin.prod_univ_castSucc]
        rfl),
      Fintype.sum_prod_type]
    have hswap_last :
        (∑ z0 : Fin (k' + 1) → Bool, ∑ zLast : Bool,
          F (Fin.snoc z0 zLast) * ((∏ i : Fin (k' + 1), zwZInt 1 ![z0 i]) * zwZInt 1 ![zLast])) =
        ∑ zLast : Bool, ∑ z0 : Fin (k' + 1) → Bool,
          (F (Fin.snoc z0 zLast) * zwZInt 1 ![zLast]) * ∏ i : Fin (k' + 1), zwZInt 1 ![z0 i] := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun zLast _ ↦ Finset.sum_congr rfl fun z0 _ ↦ by ring
    rw [hswap_last]
    have happly_ih : ∀ zLast : Bool,
        (∑ z0 : Fin (k' + 1) → Bool,
          (F (Fin.snoc z0 zLast) * zwZInt 1 ![zLast]) * ∏ i : Fin (k' + 1), zwZInt 1 ![z0 i]) =
        ∑ z0 : Fin (k' + 1) → Bool, ∑ zOut0 : Fin k' → Bool, ∑ mw0 : Fin k' → Fin 4 → Bool,
          (F (Fin.snoc z0 zLast) * z1MergeProd k' z0 zOut0 mw0) *
            (zwZInt 1 ![z1FinalWire k' z0 zOut0] * zwZInt 1 ![zLast]) := by
      intro zLast
      rw [ih (fun z0 ↦ F (Fin.snoc z0 zLast) * zwZInt 1 ![zLast])]
      refine Finset.sum_congr rfl fun z0 _ ↦ Finset.sum_congr rfl fun zOut0 _ ↦
        Finset.sum_congr rfl fun mw0 _ ↦ by ring
    simp_rw [happly_ih]
    have hmerge_step : ∀ z0 zOut0 mw0 zLast,
        (F (Fin.snoc z0 zLast) * z1MergeProd k' z0 zOut0 mw0) *
          (zwZInt 1 ![z1FinalWire k' z0 zOut0] * zwZInt 1 ![zLast]) =
        ∑ zNew : Bool, ∑ mwNew : Fin 4 → Bool,
          F (Fin.snoc z0 zLast) * z1MergeProd k' z0 zOut0 mw0 *
            z1MergeStep (z1FinalWire k' z0 zOut0) zLast zNew mwNew * zwZInt 1 ![zNew] := by
      intro z0 zOut0 mw0 zLast
      rw [← sum_z1MergeStep (z1FinalWire k' z0 zOut0) zLast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun zNew _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun mwNew _ ↦ by ring
    simp_rw [hmerge_step]
    rw [Fintype.sum_equiv eIn _ (fun p ↦ ∑ zOut : Fin (k' + 1) → Bool,
        ∑ mw : Fin (k' + 1) → Fin 4 → Bool,
          F (Fin.snoc p.1 p.2) * z1MergeProd (k' + 1) (Fin.snoc p.1 p.2) zOut mw *
            zwZInt 1 ![z1FinalWire (k' + 1) (Fin.snoc p.1 p.2) zOut])
      (fun zIn ↦ by simp [eIn]),
      Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun zLast _ ↦ Finset.sum_congr rfl fun z0 _ ↦ ?_
    rw [Fintype.sum_equiv eOut _ (fun po ↦ ∑ mw : Fin (k' + 1) → Fin 4 → Bool,
        F (Fin.snoc z0 zLast) * z1MergeProd (k' + 1) (Fin.snoc z0 zLast) (Fin.snoc po.1 po.2) mw *
          zwZInt 1 ![z1FinalWire (k' + 1) (Fin.snoc z0 zLast) (Fin.snoc po.1 po.2)])
      (fun zOut ↦ by simp [eOut]),
      Fintype.sum_prod_type]
    have hreord :
        (∑ zOut0 : Fin k' → Bool, ∑ mw0 : Fin k' → Fin 4 → Bool, ∑ zNew : Bool,
          ∑ mwNew : Fin 4 → Bool,
          F (Fin.snoc z0 zLast) * z1MergeProd k' z0 zOut0 mw0 *
            z1MergeStep (z1FinalWire k' z0 zOut0) zLast zNew mwNew * zwZInt 1 ![zNew]) =
        ∑ zOut0 : Fin k' → Bool, ∑ zNew : Bool, ∑ mw0 : Fin k' → Fin 4 → Bool,
          ∑ mwNew : Fin 4 → Bool,
          F (Fin.snoc z0 zLast) * z1MergeProd k' z0 zOut0 mw0 *
            z1MergeStep (z1FinalWire k' z0 zOut0) zLast zNew mwNew * zwZInt 1 ![zNew] := by
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hreord]
    refine Finset.sum_congr rfl fun zOut0 _ ↦ Finset.sum_congr rfl fun zNew _ ↦ ?_
    symm
    rw [Fintype.sum_equiv eMW _ (fun pm ↦
        F (Fin.snoc z0 zLast) *
          z1MergeProd (k' + 1) (Fin.snoc z0 zLast) (Fin.snoc zOut0 zNew) (Fin.snoc pm.1 pm.2) *
          zwZInt 1 ![z1FinalWire (k' + 1) (Fin.snoc z0 zLast) (Fin.snoc zOut0 zNew)])
      (fun mw ↦ by simp [eMW]),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun mw0 _ ↦ Finset.sum_congr rfl fun mwNew _ ↦ ?_
    have hfin_eq : z1FinalWire (k' + 1) (Fin.snoc z0 zLast) (Fin.snoc zOut0 zNew) = zNew := by
      dsimp only [z1FinalWire]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      rw [fin_snoc_apply_eq]
      simp
    have hprod_eq : z1MergeProd (k' + 1) (Fin.snoc z0 zLast) (Fin.snoc zOut0 zNew)
        (Fin.snoc mw0 mwNew) =
        z1MergeProd k' z0 zOut0 mw0 * z1MergeStep (z1FinalWire k' z0 zOut0) zLast zNew mwNew := by
      dsimp only [z1MergeProd]
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have ha1 : (if h0 : (Fin.castSucc j).1 = 0 then Fin.snoc (α := fun _ ↦ Bool) z0 zLast 0
            else Fin.snoc (α := fun _ ↦ Bool) zOut0 zNew ⟨(Fin.castSucc j).1 - 1, by omega⟩) =
            (if h0 : j.1 = 0 then z0 0 else zOut0 ⟨j.1 - 1, by omega⟩) := by
          simp only [Fin.val_castSucc, fin_snoc_apply_eq]
          by_cases hj0 : j.1 = 0
          · simp only [hj0, ↓reduceDIte]; rfl
          · have hlt : j.1 - 1 < k' := by omega
            simp only [hj0, ↓reduceDIte, hlt]
        have ha2 : Fin.snoc (α := fun _ ↦ Bool) z0 zLast ⟨(Fin.castSucc j).1 + 1, by omega⟩ =
            z0 ⟨j.1 + 1, by omega⟩ := by
          have hlt : j.1 + 1 < k' + 1 := by omega
          simp [Fin.val_castSucc, fin_snoc_apply_eq, hlt]
        have ha3 : Fin.snoc (α := fun _ ↦ Bool) zOut0 zNew (Fin.castSucc j) = zOut0 j := by
          rw [Fin.snoc_castSucc]
        have ha4 : Fin.snoc (α := fun _ ↦ Fin 4 → Bool) mw0 mwNew (Fin.castSucc j) = mw0 j := by
          rw [Fin.snoc_castSucc]
        rw [ha1, ha2, ha3, ha4]
      · have hb1 : (if h0 : (Fin.last k').1 = 0 then Fin.snoc (α := fun _ ↦ Bool) z0 zLast 0
            else Fin.snoc (α := fun _ ↦ Bool) zOut0 zNew ⟨(Fin.last k').1 - 1, by omega⟩) =
            z1FinalWire k' z0 zOut0 := by
          simp only [Fin.val_last, z1FinalWire, fin_snoc_apply_eq]
          by_cases hk0 : k' = 0
          · simp [hk0]
          · have hlt : k' - 1 < k' := by omega
            simp [hk0, hlt]
        have hb2 : Fin.snoc (α := fun _ ↦ Bool) z0 zLast ⟨(Fin.last k').1 + 1, by omega⟩ =
            zLast := by
          simp [Fin.val_last, fin_snoc_apply_eq]
        have hb3 : Fin.snoc (α := fun _ ↦ Bool) zOut0 zNew (Fin.last k') = zNew := by
          rw [Fin.snoc_last]
        have hb4 : Fin.snoc (α := fun _ ↦ Fin 4 → Bool) mw0 mwNew (Fin.last k') = mwNew := by
          rw [Fin.snoc_last]
        rw [hb1, hb2, hb3, hb4]
    rw [hfin_eq, hprod_eq]
    ring

/-! ### 3. Vertex-Product Decomposition and Parity Elimination on `zwCoreGraph` -/

private def zwFinProdEquiv (n k : ℕ) : Fin (n * k) ≃ Fin n × Fin k where
  toFun p :=
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact Fin.elim0 (finCongr (Nat.mul_zero n) p)
      · exact hk
    (⟨p.1 / k, Nat.div_lt_of_lt_mul (Nat.mul_comm n k ▸ p.2)⟩, ⟨p.1 % k, Nat.mod_lt _ hk⟩)
  invFun q :=
    ⟨q.1.1 * k + q.2.1, by
      calc q.1.1 * k + q.2.1 < q.1.1 * k + k := Nat.add_lt_add_left q.2.2 _
        _ = (q.1.1 + 1) * k := (Nat.succ_mul q.1.1 k).symm
        _ ≤ n * k := Nat.mul_le_mul_right k q.1.2⟩
  left_inv p := by ext; simp [Nat.div_add_mod']
  right_inv q := by
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) q.2.2
    ext
    · simp [Nat.mul_comm q.1.1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt q.2.2]
    · simp [Nat.mod_eq_of_lt q.2.2]

private lemma wInt_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) (f : α → Bool) :
    wInt l₁.length (fun j ↦ f l₁[j]) = wInt l₂.length (fun j ↦ f l₂[j]) := by
  simp only [wInt, card_filter_fin_eq_list_filter, (h.filter f).length_eq]

lemma wInt_of_perm_map {Cs : CNF ℕ} {l : List (Fin (zwCoreEdges Cs).length)}
    {S : List (ZWEdgeIdx Cs)} (hperm : l.Perm (S.map (zwEdgeFinEquiv Cs).symm))
    (β : ZWEdgeIdx Cs → Bool) :
    wInt l.length (fun j ↦ β (zwEdgeFinEquiv Cs l[j])) =
      wInt S.length (fun j ↦ β S[j]) := by
  rw [wInt_perm hperm (fun i ↦ β (zwEdgeFinEquiv Cs i))]
  let e : Fin (S.map (zwEdgeFinEquiv Cs).symm).length ≃ Fin S.length :=
    finCongr (List.length_map _)
  have hfun : ∀ j : Fin (S.map (zwEdgeFinEquiv Cs).symm).length,
      β (zwEdgeFinEquiv Cs (S.map (zwEdgeFinEquiv Cs).symm)[j]) = β S[e j] := fun j ↦ by
    simp [e]
  simp only [wInt]
  congr 1; congr 1
  refine Finset.card_bij (fun j _ ↦ e j) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [← hfun j]
    exact hj
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨e.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply k⟩
    rw [hfun (e.symm k)]; simp only [Equiv.apply_symm_apply]; exact hk

private lemma wInt_eq_of_equiv {n : ℕ} (e : Fin n ≃ Fin n) (x : Fin n → Bool) :
    wInt n (x ∘ e) = wInt n x := by
  simp only [wInt]
  congr 1; congr 1
  refine Finset.card_bij (fun j _ ↦ e j)
    (fun j hj ↦ by simpa using hj) (fun _ _ _ _ h ↦ e.injective h)
    (fun k hk ↦ ⟨e.symm k, by simpa using hk, e.apply_symm_apply k⟩)

lemma wInt_of_bij {n : ℕ} (p : Fin n → Fin n)
    (hinj : ∀ a b, p a = p b → a = b) (hsurj : ∀ b, ∃ a, p a = b)
    (x y : Fin n → Bool) (hxy : ∀ i, y i = x (p i)) : wInt n y = wInt n x := by
  let e : Fin n ≃ Fin n := Equiv.ofBijective p ⟨hinj, hsurj⟩
  have h : y = x ∘ e := funext fun i ↦ by dsimp only [e]; exact hxy i
  rw [h]
  exact wInt_eq_of_equiv e x

lemma wInt_list1 {α : Type*} (f : α → Bool) (a : α) :
    wInt [a].length (fun j ↦ f [a][j]) = wInt 1 ![f a] := by
  congr 1; ext j; fin_cases j; rfl

lemma wInt_list2 {α : Type*} (f : α → Bool) (a b : α) :
    wInt [a, b].length (fun j ↦ f [a, b][j]) = wInt 2 ![f a, f b] := by
  congr 1; ext j; fin_cases j <;> rfl

lemma wInt_list3 {α : Type*} (f : α → Bool) (a b c : α) :
    wInt [a, b, c].length (fun j ↦ f [a, b, c][j]) = wInt 3 ![f a, f b, f c] := by
  congr 1; ext j; fin_cases j <;> rfl

lemma wInt_list4 {α : Type*} (f : α → Bool) (a b c d : α) :
    wInt [a, b, c, d].length (fun j ↦ f [a, b, c, d][j]) = wInt 4 ![f a, f b, f c, f d] := by
  congr 1; ext j; fin_cases j <;> rfl

/-- Local `wInt` factor contributed by vertex `u` in `zwCoreGraph Cs`. -/
@[expose]
def zwVFactor (Cs : CNF ℕ) (β : ZWEdgeIdx Cs → Bool) (u : ℕ) : ℤ :=
  wInt (incEdgeIdxs (zwCoreEdges Cs) u).length
    (fun j ↦ β (zwEdgeFinEquiv Cs (incEdgeIdxs (zwCoreEdges Cs) u)[j]))

lemma zwVFactor_def (Cs : CNF ℕ) (β : ZWEdgeIdx Cs → Bool) (u : ℕ) :
    zwVFactor Cs β u =
      wInt (incEdgeIdxs (zwCoreEdges Cs) u).length
        (fun j ↦ β (zwEdgeFinEquiv Cs (incEdgeIdxs (zwCoreEdges Cs) u)[j])) := rfl

lemma perfMatch_zwCoreGraph_eq_sum_vFactor {Cs : CNF ℕ}
    (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ []) :
    let vpre := zwVpre Cs
    let vtot := vpre + (if vpre % 2 == 0 then 2 else 1)
    (PerfMatch (zwCoreGraph Cs) : ℤ) =
      ∑ β : ZWEdgeIdx Cs → Bool, ∏ u : Fin vtot, zwVFactor Cs β u.1 := by
  intro vpre vtot
  apply Int.cast_injective (α := ℂ)
  push_cast
  have hsp := sum_wSpiderTensor_eq_perfMatch vtot (zwCoreEdges Cs)
    (zwCoreGraph_valid hCs hne) (zwCoreGraph_nodup hCs hne)
  change (∑ b : Fin (zwCoreEdges Cs).length → Bool,
      ∏ u : Fin vtot, wSpiderTensor (incEdgeIdxs (zwCoreEdges Cs) u.1).length
        (fun j ↦ b ((incEdgeIdxs (zwCoreEdges Cs) u.1)[j]))) =
    (PerfMatch (zwCoreGraph Cs) : ℂ) at hsp
  rw [← hsp]
  let eB : (Fin (zwCoreEdges Cs).length → Bool) ≃ (ZWEdgeIdx Cs → Bool) :=
    { toFun := fun b x ↦ b ((zwEdgeFinEquiv Cs).symm x)
      invFun := fun β i ↦ β (zwEdgeFinEquiv Cs i)
      left_inv := fun b ↦ by ext i; simp
      right_inv := fun β ↦ by ext x; simp }
  rw [Fintype.sum_equiv eB _ (fun β ↦ ∏ u : Fin vtot, (zwVFactor Cs β u.1 : ℂ))]
  · intro b
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    simp [zwVFactor, wInt_cast, eB]

private lemma prod_fin_mul {n k : ℕ} (f : ℕ → ℤ) (a : ℕ) :
    (∏ p : Fin (n * k), f (a + p.1)) =
      ∏ i : Fin n, ∏ j : Fin k, f (a + (i.1 * k + j.1)) := by
  symm
  rw [← Fintype.prod_prod_type (f := fun q : Fin n × Fin k ↦ f (a + (q.1.1 * k + q.2.1)))]
  exact (Fintype.prod_equiv (zwFinProdEquiv n k)
    (fun p ↦ f (a + p.1)) (fun q ↦ f (a + (q.1.1 * k + q.2.1)))
    (fun p ↦ by dsimp [zwFinProdEquiv]; congr 2; exact (Nat.div_add_mod' p.1 k).symm)).symm

lemma prod_zwVpre (Cs : CNF ℕ) (f : ℕ → ℤ) :
    (∏ u : Fin (zwVpre Cs), f u.1) =
      (∏ u : Fin Cs.length, f u.1) *
      (∏ idx : Fin (zwNegOccs (zwFlatLits Cs)).length, f (zwBaseNeg Cs + idx.1)) *
      (∏ k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length, ∏ r : Fin 8, f (zwZ3V Cs k.1 r.1)) *
      (∏ d : Fin (zwNumZ2 (zwFlatLits Cs)), ∏ s : Fin ((zwFlatLits Cs).length + 1),
        ∏ r : Fin 6, f (zwDiagV Cs d.1 s.1 r.1)) *
      (∏ j : Fin ((zwFlatLits Cs).length - 1), ∏ r : Fin 4, f (zwMergeV Cs j.1 r.1)) := by
  let lits := zwFlatLits Cs
  let L := lits.length
  let numZ2 := zwNumZ2 lits
  have h1 : zwBaseZ3 Cs = zwBaseNeg Cs + (zwNegOccs lits).length := rfl
  have h2 : zwBaseDiag Cs = zwBaseZ3 Cs + 8 * (zwNonFirstOccs lits).length := rfl
  have h3 : zwBaseMerge Cs = zwBaseDiag Cs + 6 * (L + 1) * numZ2 := rfl
  have h4 : zwVpre Cs = zwBaseMerge Cs + 4 * (L - 1) := rfl
  have h4' : zwVpre Cs = zwBaseMerge Cs + (L - 1) * 4 := by rw [h4, Nat.mul_comm 4 (L - 1)]
  have h3' : zwBaseMerge Cs = zwBaseDiag Cs + numZ2 * ((L + 1) * 6) := by
    rw [h3]; ring_nf
  have h2' : zwBaseDiag Cs = zwBaseZ3 Cs + (zwNonFirstOccs lits).length * 8 := by
    rw [h2, Nat.mul_comm 8]
  have s4 : (∏ u : Fin (zwVpre Cs), f u.1) =
      (∏ u : Fin (zwBaseMerge Cs), f u.1) *
        ∏ p : Fin ((L - 1) * 4), f (zwBaseMerge Cs + p.1) := by
    rw [h4', Fin.prod_univ_add]; rfl
  have s3 : (∏ u : Fin (zwBaseMerge Cs), f u.1) =
      (∏ u : Fin (zwBaseDiag Cs), f u.1) *
        ∏ p : Fin (numZ2 * ((L + 1) * 6)), f (zwBaseDiag Cs + p.1) := by
    rw [h3', Fin.prod_univ_add]; rfl
  have s2 : (∏ u : Fin (zwBaseDiag Cs), f u.1) =
      (∏ u : Fin (zwBaseZ3 Cs), f u.1) *
        ∏ p : Fin ((zwNonFirstOccs lits).length * 8), f (zwBaseZ3 Cs + p.1) := by
    rw [h2', Fin.prod_univ_add]; rfl
  have s1 : (∏ u : Fin (zwBaseZ3 Cs), f u.1) =
      (∏ u : Fin (zwBaseNeg Cs), f u.1) *
        ∏ idx : Fin (zwNegOccs lits).length, f (zwBaseNeg Cs + idx.1) := by
    rw [h1, Fin.prod_univ_add]; rfl
  have hp1 : (∏ u : Fin (zwBaseNeg Cs), f u.1) = ∏ u : Fin Cs.length, f u.1 := rfl
  have hp2 : (∏ idx : Fin (zwNegOccs lits).length, f (zwBaseNeg Cs + idx.1)) =
      ∏ idx : Fin (zwNegOccs (zwFlatLits Cs)).length, f (zwBaseNeg Cs + idx.1) := rfl
  have hp3 : (∏ p : Fin ((zwNonFirstOccs lits).length * 8), f (zwBaseZ3 Cs + p.1)) =
      ∏ k : Fin (zwNonFirstOccs lits).length, ∏ r : Fin 8, f (zwZ3V Cs k.1 r.1) := by
    rw [prod_fin_mul]
    refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun r _ ↦ ?_
    simp [zwZ3V_def, Nat.mul_comm 8 k.1, Nat.add_assoc]
  have hp4 : (∏ p : Fin (numZ2 * ((L + 1) * 6)), f (zwBaseDiag Cs + p.1)) =
      ∏ d : Fin numZ2, ∏ s : Fin (L + 1), ∏ r : Fin 6, f (zwDiagV Cs d.1 s.1 r.1) := by
    rw [prod_fin_mul]
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    have hm := prod_fin_mul (n := L + 1) (k := 6) f (zwBaseDiag Cs + d.1 * ((L + 1) * 6))
    have hcongr : (∏ q : Fin ((L + 1) * 6), f (zwBaseDiag Cs + (d.1 * ((L + 1) * 6) + q.1))) =
        ∏ q : Fin ((L + 1) * 6), f ((zwBaseDiag Cs + d.1 * ((L + 1) * 6)) + q.1) :=
      Finset.prod_congr rfl fun q _ ↦ by rw [Nat.add_assoc]
    rw [hcongr, hm]
    refine Finset.prod_congr rfl fun s _ ↦ Finset.prod_congr rfl fun r _ ↦ ?_
    congr 1; simp only [zwDiagV_def, L, lits]; ring
  have hp5 : (∏ p : Fin ((L - 1) * 4), f (zwBaseMerge Cs + p.1)) =
      ∏ j : Fin (L - 1), ∏ r : Fin 4, f (zwMergeV Cs j.1 r.1) := by
    rw [prod_fin_mul]
    refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun r _ ↦ ?_
    simp [zwMergeV_def, Nat.mul_comm 4 j.1, Nat.add_assoc]
  rw [s4, s3, s2, s1, hp1, hp2, hp3, hp4, hp5]

private lemma zwVarPort_lt_zwBaseMerge {Cs : CNF ℕ}
    {e : ℕ} (he : e < (zwFlatLits Cs).length) :
    zwVarPort Cs e < zwBaseMerge Cs := by
  have hm := zwBase_mono Cs
  rcases zwVarPort_cases Cs he with h | h | h
  · omega
  · have := h.2.2.2.2.2.2; omega
  · have := h.2.2.2; omega

private lemma zwEdgeEval_lt_zwVpre {Cs : CNF ℕ} (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ [])
    {x : ZWEdgeIdx Cs} (h10 : ∀ r, x ≠ .e10 r) :
    (zwEdgeEval Cs x).1 < zwVpre Cs ∧ (zwEdgeEval Cs x).2 < zwVpre Cs := by
  have hval := zwEdgeEval_valid hCs hne x
  have hm := zwBase_mono Cs
  suffices h2 : (zwEdgeEval Cs x).2 < zwVpre Cs from ⟨hval.1.trans h2, h2⟩
  cases x with
  | e1 e =>
    rw [zwEdgeEval_e1]
    split_ifs with hpol
    · exact (zwVarPort_lt_zwBaseMerge e.2).trans_le hm.2.2.2
    · have hmem : e.1 ∈ zwNegOccs (zwFlatLits Cs) :=
        mem_zwNegOccs.mpr ⟨e.2, Bool.eq_false_iff.mpr hpol⟩
      have hidx := zwFilterIdx_lt_raw hmem
      have hbz : zwBaseNeg Cs + (zwNegOccs (zwFlatLits Cs)).length = zwBaseZ3 Cs := rfl
      omega
  | e2 idx =>
    rw [zwEdgeEval_e2]
    have hmem : (zwNegOccs (zwFlatLits Cs)).getD idx.1 0 ∈ zwNegOccs (zwFlatLits Cs) := by
      rw [List.getD_eq_getElem _ 0 idx.2]; exact List.getElem_mem idx.2
    exact (zwVarPort_lt_zwBaseMerge (mem_zwNegOccs.mp hmem).1).trans_le hm.2.2.2
  | e3 k r =>
    have hlt : (zwEdgeEval Cs (.e3 k r)).2 < zwBaseDiag Cs := by
      fin_cases r <;> exact zwZ3V_lt_zwBaseDiag Cs k.2 (by decide)
    omega
  | e4 d s r =>
    have hlt : (zwEdgeEval Cs (.e4 d s r)).2 < zwBaseMerge Cs := by
      fin_cases r <;> exact zwDiagV_lt_zwBaseMerge Cs d.2 (Nat.lt_succ_iff.mp s.2) (by decide)
    omega
  | e5 d s =>
    exact (zwDiagV_lt_zwBaseMerge Cs d.2 s.2 (by decide)).trans_le hm.2.2.2
  | e6 k r =>
    have hc : (zwOneOccs (zwFlatLits Cs)).length + 2 * k.1 + 1 < zwNumZ2 (zwFlatLits Cs) := by
      rw [zwNumZ2_def]; omega
    have hlt : (zwEdgeEval Cs (.e6 k r)).2 < zwBaseMerge Cs := by
      fin_cases r <;> exact zwDiagV_lt_zwBaseMerge Cs (by omega) (by simp) (by decide)
    omega
  | e7 f r =>
    have hf : (zwOneOccs (zwFlatLits Cs)).length +
        2 * (zwNonFirstOccs (zwFlatLits Cs)).length + f.1 < zwNumZ2 (zwFlatLits Cs) := by
      rw [zwNumZ2_def]; omega
    have hlt : (zwEdgeEval Cs (.e7 f r)).2 < zwBaseMerge Cs := by
      fin_cases r <;> exact zwDiagV_lt_zwBaseMerge Cs hf (by simp) (by decide)
    omega
  | e8 j r =>
    fin_cases r <;> exact zwMergeV_lt_zwVpre Cs j.2 (by decide)
  | e9 j r =>
    fin_cases r <;> exact zwMergeV_lt_zwVpre Cs j.2 (by decide)
  | e10 r => exact absurd rfl (h10 r)

private lemma zwCoreEdges_getElem_equiv (Cs : CNF ℕ) (e : Fin (zwCoreEdges Cs).length) :
    (zwCoreEdges Cs)[e] = zwEdgeEval Cs (zwEdgeFinEquiv Cs e) := by
  have h := zwCoreEdges_getElem_symm Cs (zwEdgeFinEquiv Cs e)
  rw [Equiv.symm_apply_apply] at h
  exact h

private lemma mem_incEdgeIdxs_zwEdgeFinEquiv {Cs : CNF ℕ} {u : ℕ}
    {e : Fin (zwCoreEdges Cs).length} (h : e ∈ incEdgeIdxs (zwCoreEdges Cs) u) :
    (zwEdgeEval Cs (zwEdgeFinEquiv Cs e)).1 = u ∨
      (zwEdgeEval Cs (zwEdgeFinEquiv Cs e)).2 = u := by
  have hend := mem_incEdgeIdxs_iff.mp h
  rwa [zwCoreEdges_getElem_equiv] at hend

private lemma zwPre_parity {Cs : CNF ℕ} (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ [])
    (β : ZWEdgeIdx Cs → Bool) (hprod : (∏ u : Fin (zwVpre Cs), zwVFactor Cs β u.1) ≠ 0) :
    zwVpre Cs % 2 = if β (.e10 ⟨0, by split_ifs <;> omega⟩) then 1 else 0 := by
  have hL : 0 < (zwFlatLits Cs).length := zwFlatLits_pos_of_ne_nil hCs hne
  let V := zwVpre Cs
  have hdeg : ∀ u : Fin V,
      (Finset.univ.filter fun x : ZWEdgeIdx Cs ↦
        β x = true ∧ ((zwEdgeEval Cs x).1 = u.1 ∨ (zwEdgeEval Cs x).2 = u.1)).card = 1 := by
    intro u
    have hu0 : zwVFactor Cs β u.1 ≠ 0 :=
      fun h0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ u) h0)
    have hcard1 : (Finset.univ.filter fun j : Fin (incEdgeIdxs (zwCoreEdges Cs) u.1).length ↦
        β (zwEdgeFinEquiv Cs (incEdgeIdxs (zwCoreEdges Cs) u.1)[j]) = true).card = 1 := by
      dsimp only [zwVFactor, wInt] at hu0
      split_ifs at hu0 with h1
      · exact h1
      · exact absurd rfl hu0
    rw [← hcard1]
    symm
    refine Finset.card_bij
      (fun j _ ↦ zwEdgeFinEquiv Cs (incEdgeIdxs (zwCoreEdges Cs) u.1)[j]) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, hj.2, mem_incEdgeIdxs_zwEdgeFinEquiv (List.getElem_mem j.2)⟩
    · intro j₁ _ j₂ _ hij
      have heq := (zwEdgeFinEquiv Cs).injective hij
      exact Fin.ext ((nodup_incEdgeIdxs (zwCoreEdges Cs) u.1).getElem_inj_iff.mp heq)
    · intro x hx
      rw [Finset.mem_filter] at hx
      let e : Fin (zwCoreEdges Cs).length := (zwEdgeFinEquiv Cs).symm x
      have hev : (zwCoreEdges Cs)[e] = zwEdgeEval Cs x := zwCoreEdges_getElem_symm Cs x
      have he_mem : e ∈ incEdgeIdxs (zwCoreEdges Cs) u.1 := mem_incEdgeIdxs_iff.mpr (hev ▸ hx.2.2)
      obtain ⟨j, hj_lt, hj⟩ := List.getElem_of_mem he_mem
      refine ⟨⟨j, hj_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have he1 : (incEdgeIdxs (zwCoreEdges Cs) u.1)[j] = (zwEdgeFinEquiv Cs).symm x := hj
        change β (zwEdgeFinEquiv Cs (incEdgeIdxs (zwCoreEdges Cs) u.1)[j]) = true
        rw [he1, Equiv.apply_symm_apply]; exact hx.2.1
      · change zwEdgeFinEquiv Cs (incEdgeIdxs (zwCoreEdges Cs) u.1)[j] = x
        rw [show (incEdgeIdxs (zwCoreEdges Cs) u.1)[j] = e from hj]
        exact Equiv.apply_symm_apply _ x
  have hsum1 : V = ∑ u : Fin V, (Finset.univ.filter fun x : ZWEdgeIdx Cs ↦
        β x = true ∧ ((zwEdgeEval Cs x).1 = u.1 ∨ (zwEdgeEval Cs x).2 = u.1)).card := by
    simp [hdeg]
  have hsum2 : (∑ u : Fin V, (Finset.univ.filter fun x : ZWEdgeIdx Cs ↦
        β x = true ∧ ((zwEdgeEval Cs x).1 = u.1 ∨ (zwEdgeEval Cs x).2 = u.1)).card) =
      ∑ u : Fin V, ∑ x : ZWEdgeIdx Cs,
        if β x = true ∧ ((zwEdgeEval Cs x).1 = u.1 ∨ (zwEdgeEval Cs x).2 = u.1) then 1
        else 0 := Finset.sum_congr rfl fun u _ ↦ Finset.card_filter _ _
  have hsum_eq : V = ∑ x : ZWEdgeIdx Cs, ∑ u : Fin V,
      if β x = true ∧ ((zwEdgeEval Cs x).1 = u.1 ∨ (zwEdgeEval Cs x).2 = u.1) then 1 else 0 :=
    hsum1.trans (hsum2.trans Finset.sum_comm)
  let e0 : ZWEdgeIdx Cs := .e10 ⟨0, by split_ifs <;> omega⟩
  have hterm : ∀ x : ZWEdgeIdx Cs,
      (∑ u : Fin V,
        if β x = true ∧ ((zwEdgeEval Cs x).1 = u.1 ∨ (zwEdgeEval Cs x).2 = u.1) then 1 else 0) =
      if x = e0 then (if β e0 = true then 1 else 0)
      else if (∀ r, x ≠ .e10 r) ∧ β x = true then 2 else 0 := by
    intro x
    by_cases hbx : β x = true
    · by_cases h10 : ∃ r, x = .e10 r
      · obtain ⟨r, rfl⟩ := h10
        have hr2 := r.2
        by_cases hr0 : r.1 = 0
        · have hx0 : ZWEdgeIdx.e10 r = e0 := by simp [e0, Fin.ext_iff, hr0]
          have hv1 : zwFinalZVert Cs < V := zwFinalZVert_lt_zwVpre hL
          have heval : zwEdgeEval Cs (.e10 r) = (zwFinalZVert Cs, V) := by
            simp [zwEdgeEval_e10, hr0, V]
          have hbx0 : β e0 = true := hx0 ▸ hbx
          have heval0 : zwEdgeEval Cs e0 = (zwFinalZVert Cs, V) := hx0 ▸ heval
          have hsum_v : (∑ u : Fin V, if β e0 = true ∧ ((zwEdgeEval Cs e0).1 = u.1 ∨
              (zwEdgeEval Cs e0).2 = u.1) then 1 else 0) =
              ∑ u : Fin V, if u = ⟨zwFinalZVert Cs, hv1⟩ then 1 else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [hbx0, heval0]
            have hneV : V ≠ u.1 := by omega
            simp [hneV, Fin.ext_iff, eq_comm]
          rw [hx0, hsum_v]; simp [hbx0]
        · have hnot0 : ZWEdgeIdx.e10 r ≠ e0 := by
            intro h; dsimp [e0] at h; injection h with h1; exact hr0 (congrArg Fin.val h1)
          have heval : zwEdgeEval Cs (.e10 r) = (V, V + 1) := by
            have hr1 : r.1 = 1 := by split_ifs at hr2 <;> omega
            simp [zwEdgeEval_e10, hr1, V]
          have hzero : ∀ u : Fin V, ¬((zwEdgeEval Cs (.e10 r)).1 = u.1 ∨
              (zwEdgeEval Cs (.e10 r)).2 = u.1) := by
            intro u; rw [heval]; omega
          have hfalse : ¬((∀ r', ZWEdgeIdx.e10 r ≠ ZWEdgeIdx.e10 r') ∧ β (.e10 r) = true) :=
            fun h ↦ h.1 r rfl
          simp only [hnot0, hfalse, ↓reduceIte]
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          simp only [hzero u, and_false, ↓reduceIte]
      · push Not at h10
        have hne0 : x ≠ e0 := h10 _
        obtain ⟨hv1, hv2⟩ := zwEdgeEval_lt_zwVpre hCs hne h10
        have hlt := (zwEdgeEval_valid hCs hne x).1
        have hu_ne : (⟨(zwEdgeEval Cs x).1, hv1⟩ : Fin V) ≠ ⟨(zwEdgeEval Cs x).2, hv2⟩ := by
          intro h; have h' := congrArg Fin.val h; dsimp only at h'; omega
        have hite : (if x = e0 then (if β e0 = true then 1 else 0)
            else if (∀ r, x ≠ .e10 r) ∧ β x = true then 2 else 0) = 2 := by
          simp [hne0, h10, hbx]
        rw [hite]
        have hsplit : (∑ u : Fin V, if β x = true ∧ ((zwEdgeEval Cs x).1 = u.1 ∨
            (zwEdgeEval Cs x).2 = u.1) then 1 else 0) =
            ∑ u : Fin V, ((if u = ⟨(zwEdgeEval Cs x).1, hv1⟩ then 1 else 0) +
              (if u = ⟨(zwEdgeEval Cs x).2, hv2⟩ then 1 else 0)) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [hbx, true_and]
          by_cases c1 : u = ⟨(zwEdgeEval Cs x).1, hv1⟩ <;>
            by_cases c2 : u = ⟨(zwEdgeEval Cs x).2, hv2⟩
          · exact absurd (c1.symm.trans c2) hu_ne
          · have h1v : (zwEdgeEval Cs x).1 = u.1 := (congrArg Fin.val c1).symm
            calc (if (zwEdgeEval Cs x).1 = u.1 ∨ (zwEdgeEval Cs x).2 = u.1 then 1 else 0) =
                  1 := by simp [h1v]
              _ = (if u = ⟨(zwEdgeEval Cs x).1, hv1⟩ then 1 else 0) +
                    (if u = ⟨(zwEdgeEval Cs x).2, hv2⟩ then 1 else 0) := by
                  simp only [c2, ↓reduceIte, add_zero]; simp [c1]
          · have h2v : (zwEdgeEval Cs x).2 = u.1 := (congrArg Fin.val c2).symm
            calc (if (zwEdgeEval Cs x).1 = u.1 ∨ (zwEdgeEval Cs x).2 = u.1 then 1 else 0) =
                  1 := by simp [h2v]
              _ = (if u = ⟨(zwEdgeEval Cs x).1, hv1⟩ then 1 else 0) +
                    (if u = ⟨(zwEdgeEval Cs x).2, hv2⟩ then 1 else 0) := by
                  simp only [c1, ↓reduceIte, zero_add]; simp [c2]
          · have c1' : (zwEdgeEval Cs x).1 ≠ u.1 := fun h ↦ c1 (Fin.ext h.symm)
            have c2' : (zwEdgeEval Cs x).2 ≠ u.1 := fun h ↦ c2 (Fin.ext h.symm)
            simp only [c1, c2, c1', c2', ↓reduceIte, or_self, add_zero]
        rw [hsplit, Finset.sum_add_distrib]
        simp
    · have hbxf : β x = false := Bool.eq_false_iff.mpr hbx
      simp only [hbxf, Bool.false_eq_true, false_and, ↓reduceIte, Finset.sum_const_zero]
      by_cases hx0 : x = e0
      · subst hx0; simp [hbxf]
      · simp [hx0]
  simp_rw [hterm] at hsum_eq
  let g (x : ZWEdgeIdx Cs) : ℕ := if (∀ r, x ≠ .e10 r) ∧ β x = true then 2 else 0
  have hsum_split : (∑ x : ZWEdgeIdx Cs,
      if x = e0 then (if β e0 = true then 1 else 0) else g x) =
      (if β e0 = true then 1 else 0) + ∑ x ∈ Finset.univ.erase e0, g x := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e0)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxe : x ≠ e0 := (Finset.mem_erase.mp hx).1
    simp only [hxe, ↓reduceIte]
  rw [hsum_split] at hsum_eq
  have heven : 2 ∣ ∑ x ∈ Finset.univ.erase e0, g x :=
    Finset.dvd_sum fun x _ ↦ by
      dsimp only [g]
      by_cases hc : (∀ r, x ≠ .e10 r) ∧ β x = true
      · rw [show (if (∀ r, x ≠ .e10 r) ∧ β x = true then 2 else 0) = 2 from by simp [hc]]
      · rw [show (if (∀ r, x ≠ .e10 r) ∧ β x = true then 2 else 0) = 0 from by simp [hc]]; simp
  obtain ⟨m, hm⟩ := heven
  rw [hm] at hsum_eq
  cases hb0 : β e0 <;> simp [hb0] at hsum_eq ⊢ <;> omega

private lemma not_e10_one_mem_inc_lt_vpre {Cs : CNF ℕ} (_hCs : Cs ≠ [])
    (_hne : ∀ cl ∈ Cs, cl ≠ []) {u : ℕ} (hu : u < zwVpre Cs)
    {e : Fin (zwCoreEdges Cs).length} (he : e ∈ incEdgeIdxs (zwCoreEdges Cs) u)
    (r : Fin (if zwVpre Cs % 2 == 0 then 2 else 1)) (hr0 : r.1 ≠ 0) :
    zwEdgeFinEquiv Cs e ≠ .e10 r := by
  intro h
  have hend := mem_incEdgeIdxs_zwEdgeFinEquiv he
  have hr1 : r.1 = 1 := by have hr2 := r.2; split_ifs at hr2 <;> omega
  have hev1 : zwEdgeEval Cs (.e10 r) = (zwVpre Cs, zwVpre Cs + 1) := by
    simp [zwEdgeEval_e10, hr1]
  rw [h, hev1] at hend
  omega

private lemma zwVFactor_eq_of_eqOn {Cs : CNF ℕ} {β₁ β₂ : ZWEdgeIdx Cs → Bool} {u : ℕ}
    (h : ∀ e ∈ incEdgeIdxs (zwCoreEdges Cs) u,
      β₁ (zwEdgeFinEquiv Cs e) = β₂ (zwEdgeFinEquiv Cs e)) :
    zwVFactor Cs β₁ u = zwVFactor Cs β₂ u :=
  congrArg (wInt _) (funext fun j ↦ h _ (List.getElem_mem j.2))

lemma wInt_list_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (f : α → Bool) :
    wInt l₁.length (fun j ↦ f l₁[j]) = wInt l₂.length (fun j ↦ f l₂[j]) := by
  subst h; rfl

lemma sum_zwVtot_eq_zFinal {Cs : CNF ℕ} (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ []) :
    let vpre := zwVpre Cs
    let vtot := vpre + (if vpre % 2 == 0 then 2 else 1)
    (∑ β : ZWEdgeIdx Cs → Bool, ∏ u : Fin vtot, zwVFactor Cs β u.1) =
      (if vpre % 2 == 0 then (1 : ℤ) else -1) *
        ∑ f : {x : ZWEdgeIdx Cs // ∀ r, x ≠ .e10 r} → Bool, ∑ zFinal : Bool,
          (∏ u : Fin vpre,
            zwVFactor Cs (fun x ↦ match x with
              | .e10 _ => zFinal
              | y => if h : ∀ r, y ≠ .e10 r then f ⟨y, h⟩ else false) u.1) *
          zwZInt 1 ![zFinal] := by
  intro vpre vtot
  let P (x : ZWEdgeIdx Cs) := ∀ r, x ≠ .e10 r
  let βTarget (f : {x : ZWEdgeIdx Cs // P x} → Bool) (zFinal : Bool) : ZWEdgeIdx Cs → Bool
    | .e10 _ => zFinal
    | y => if h : P y then f ⟨y, h⟩ else false
  change _ = (if vpre % 2 == 0 then (1 : ℤ) else -1) *
    ∑ f : {x : ZWEdgeIdx Cs // P x} → Bool, ∑ zFinal : Bool,
      (∏ u : Fin vpre, zwVFactor Cs (βTarget f zFinal) u.1) * zwZInt 1 ![zFinal]
  let βmk (f : {x : ZWEdgeIdx Cs // P x} → Bool)
      (f10 : Fin (if vpre % 2 == 0 then 2 else 1) → Bool) : ZWEdgeIdx Cs → Bool
    | .e10 r => f10 r
    | y => if h : P y then f ⟨y, h⟩ else false
  let eSplit : (ZWEdgeIdx Cs → Bool) ≃
      ({x : ZWEdgeIdx Cs // P x} → Bool) × (Fin (if vpre % 2 == 0 then 2 else 1) → Bool) :=
    { toFun := fun β ↦ (fun x ↦ β x.1, fun r ↦ β (.e10 r))
      invFun := fun p ↦ βmk p.1 p.2
      left_inv := fun β ↦ by
        ext x
        cases x with
        | e10 r => rfl
        | _ =>
          dsimp only [βmk]
          split_ifs with hP
          · rfl
          · exact absurd (fun _ h ↦ by cases h) hP
      right_inv := fun ⟨f, f10⟩ ↦ by
        ext x
        · rcases x with ⟨x, hx⟩
          cases x with
          | e10 r => exact absurd rfl (hx r)
          | _ => dsimp only [βmk]; simp only [hx, ↓reduceDIte]
        · rfl }
  rw [Fintype.sum_equiv eSplit
    (fun β ↦ ∏ u : Fin vtot, zwVFactor Cs β u.1)
    (fun p ↦ ∏ u : Fin vtot, zwVFactor Cs (βmk p.1 p.2) u.1)
    (fun β ↦ congrArg (fun b ↦ ∏ u : Fin vtot, zwVFactor Cs b u.1) (eSplit.left_inv β).symm)]
  rw [Fintype.sum_prod_type]
  by_cases hmod : (vpre % 2 == 0) = true
  · simp only [hmod, ↓reduceIte, one_mul]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hvpre := incZWEdges_vpre hCs hne
    have hsucc := incZWEdges_vpre_succ hCs hne hmod
    let eFin2 : (Fin (if vpre % 2 == 0 then 2 else 1) → Bool) ≃ Bool × Bool :=
      { toFun := fun g ↦ (g ⟨0, by simp [hmod]⟩, g ⟨1, by simp [hmod]⟩)
        invFun := fun p r ↦ if r.1 = 0 then p.1 else p.2
        left_inv := fun g ↦ by
          ext r
          rcases r with ⟨rval, hr⟩
          simp only [hmod, ↓reduceIte] at hr
          rcases rval with _ | _ | _
          · rfl
          · exact congrArg g (Fin.ext rfl)
          · omega
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.sum_equiv eFin2
      (fun f10 ↦ ∏ u : Fin vtot, zwVFactor Cs (βmk f f10) u.1)
      (fun p ↦ ∏ u : Fin vtot, zwVFactor Cs (βmk f (eFin2.symm p)) u.1)
      (fun g ↦ congrArg (fun h ↦ ∏ u : Fin vtot, zwVFactor Cs (βmk f h) u.1)
        (eFin2.left_inv g).symm)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z0 _ ↦ ?_
    have hpre_eq : ∀ z1 : Bool,
        (∏ u : Fin vpre, zwVFactor Cs (βmk f (eFin2.symm (z0, z1))) u.1) =
        (∏ u : Fin vpre, zwVFactor Cs (βTarget f z0) u.1) := by
      intro z1
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      refine zwVFactor_eq_of_eqOn fun e he ↦ ?_
      generalize hx : zwEdgeFinEquiv Cs e = x
      cases x with
      | e10 r =>
        by_cases hr0 : r.1 = 0
        · change (if r.1 = 0 then z0 else z1) = z0; simp [hr0]
        · exact absurd hx (not_e10_one_mem_inc_lt_vpre hCs hne u.2 he r hr0)
      | _ => rfl
    have hsplit_vtot : ∀ z1 : Bool,
        (∏ u : Fin vtot, zwVFactor Cs (βmk f (eFin2.symm (z0, z1))) u.1) =
        (∏ u : Fin vpre, zwVFactor Cs (βmk f (eFin2.symm (z0, z1))) u.1) *
          wInt 2 ![z0, z1] * wInt 1 ![z1] := by
      intro z1
      have hvtot_eq : vtot = vpre + 2 := by simp [vtot, vpre, hmod]
      rw [Fintype.prod_equiv (finCongr hvtot_eq)
        (fun u : Fin vtot ↦ zwVFactor Cs (βmk f (eFin2.symm (z0, z1))) u.1)
        (fun u : Fin (vpre + 2) ↦ zwVFactor Cs (βmk f (eFin2.symm (z0, z1))) u.1)
        (fun _ ↦ rfl)]
      rw [Fin.prod_univ_add, Fin.prod_univ_two]
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, Fin.val_one, Nat.add_zero]
      have hf0 : zwVFactor Cs (βmk f (eFin2.symm (z0, z1))) vpre = wInt 2 ![z0, z1] := by
        have hmod' : (zwVpre Cs % 2 == 0) = true := hmod
        have heq : zwVpreIncidentList Cs =
            [.e10 ⟨0, by simp [hmod']⟩, .e10 ⟨1, by simp [hmod']⟩] := by
          rw [zwVpreIncidentList_def]; simp [hmod']
        dsimp only [zwVFactor]
        rw [wInt_of_perm_map hvpre, wInt_list_eq_of_eq heq, wInt_list2]
        simp [βmk, eFin2]
      have hf1 : zwVFactor Cs (βmk f (eFin2.symm (z0, z1))) (vpre + 1) = wInt 1 ![z1] := by
        dsimp only [zwVFactor]
        rw [wInt_of_perm_map hsucc, wInt_list1]
        simp [βmk, eFin2]
      rw [hf0, hf1, mul_assoc]
    simp_rw [hsplit_vtot, hpre_eq, mul_assoc]
    rw [← Finset.mul_sum]
    cases z0
    · rw [Fintype.sum_bool]
      have hF : wInt 2 ![false, false] * wInt 1 ![false] = 0 := by decide
      have hT : wInt 2 ![false, true] * wInt 1 ![true] = 1 := by decide
      have hZ : zwZInt 1 ![false] = 1 := by decide
      rw [hF, hT, hZ]; ring
    · have h0 : (∏ u : Fin vpre, zwVFactor Cs (βTarget f true) u.1) = 0 := by
        by_contra hne0
        have hpar := zwPre_parity hCs hne _ hne0
        dsimp only [βTarget] at hpar
        simp only [↓reduceIte] at hpar
        have hm0 : vpre % 2 = 0 := by simpa [Nat.beq_eq] using hmod
        omega
      rw [h0, zero_mul, zero_mul]
  · have hmodf : (vpre % 2 == 0) = false := Bool.eq_false_iff.mpr hmod
    have hmod1 : vpre % 2 = 1 := by
      have : vpre % 2 ≠ 0 := by simpa using hmodf
      omega
    simp only [hmodf, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    let eFin1 : (Fin (if vpre % 2 == 0 then 2 else 1) → Bool) ≃ Bool :=
      { toFun := fun g ↦ g ⟨0, by simp [hmodf]⟩
        invFun := fun z _ ↦ z
        left_inv := fun g ↦ by
          ext r
          have hr1 : r.1 < 1 := by
            have hlt := r.2
            simp only [hmodf, Bool.false_eq_true, ↓reduceIte] at hlt
            exact hlt
          have hr0 : r.1 = 0 := Nat.lt_one_iff.mp hr1
          exact congrArg g (Fin.ext hr0.symm)
        right_inv := fun _ ↦ rfl }
    rw [Fintype.sum_equiv eFin1
      (fun f10 ↦ ∏ u : Fin vtot, zwVFactor Cs (βmk f f10) u.1)
      (fun z ↦ ∏ u : Fin vtot, zwVFactor Cs (βmk f (eFin1.symm z)) u.1)
      (fun g ↦ congrArg (fun h ↦ ∏ u : Fin vtot, zwVFactor Cs (βmk f h) u.1)
        (eFin1.left_inv g).symm)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z0 _ ↦ ?_
    have hvtot_eq : vtot = vpre + 1 := by simp [vtot, vpre, hmodf]
    rw [Fintype.prod_equiv (finCongr hvtot_eq)
      (fun u : Fin vtot ↦ zwVFactor Cs (βmk f (eFin1.symm z0)) u.1)
      (fun u : Fin (vpre + 1) ↦ zwVFactor Cs (βmk f (eFin1.symm z0)) u.1)
      (fun _ ↦ rfl)]
    rw [Fin.prod_univ_add, Fin.prod_univ_one]
    simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, Nat.add_zero]
    have hpre_eq :
        (∏ u : Fin vpre, zwVFactor Cs (βmk f (eFin1.symm z0)) u.1) =
        (∏ u : Fin vpre, zwVFactor Cs (βTarget f z0) u.1) := by
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      refine zwVFactor_eq_of_eqOn fun e _ ↦ ?_
      generalize zwEdgeFinEquiv Cs e = x
      cases x <;> rfl
    have hvpre := incZWEdges_vpre hCs hne
    have hfv : zwVFactor Cs (βmk f (eFin1.symm z0)) vpre = wInt 1 ![z0] := by
      have hmodf' : (zwVpre Cs % 2 == 0) = false := hmodf
      have heq : zwVpreIncidentList Cs = [.e10 ⟨0, by simp [hmodf']⟩] := by
        rw [zwVpreIncidentList_def]; simp [hmodf']
      dsimp only [zwVFactor]
      rw [wInt_of_perm_map hvpre, wInt_list_eq_of_eq heq, wInt_list1]
      rfl
    rw [hpre_eq, hfv]
    cases z0
    · have h0 : (∏ u : Fin vpre, zwVFactor Cs (βTarget f false) u.1) = 0 := by
        by_contra hne0
        have hpar := zwPre_parity hCs hne _ hne0
        dsimp only [βTarget] at hpar
        simp only [Bool.false_eq_true, ↓reduceIte] at hpar
        omega
      rw [h0, zero_mul, zero_mul, mul_zero]
    · have hW : wInt 1 ![true] = 1 := by decide
      have hZ : zwZInt 1 ![true] = -1 := by decide
      rw [hW, hZ]; ring

end Papers.arxiv_2304_02524

end

