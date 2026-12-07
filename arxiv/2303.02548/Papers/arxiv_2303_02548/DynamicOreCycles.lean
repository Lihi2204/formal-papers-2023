module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Carlos
   Vilchis-Alfaro, "Dynamic cycles in edge-colored multigraphs", arXiv:2303.02548,
   https://arxiv.org/abs/2303.02548, DOI: https://doi.org/10.1007/s00373-024-02868-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02548.Basic

import Papers.arxiv_2303_02548.HamiltonianDynamic
import Papers.arxiv_2303_02548.WalkLifting
import Mathlib.Tactic.Abel

/-!
# Ore Theorem for Spanning $H$-Cycles (Theorem 9(b))

This module proves part (b) of the dynamic Ore theorem of Galeana-Sánchez and Vilchis-Alfaro
(`arXiv:2303.02548`): if every `auxGraph G H c u` is complete $k_u$-partite with `2 ≤ k_u`, at
least one vertex satisfies `3 ≤ k_{x₀}`, and every non-adjacent pair in `adjDynamicGraph G H c`
satisfies the Ore degree sum `V(G).ncard + 1`, then `G` admits a spanning $H$-cycle (`0` changes).
Spanning $H$-path theorems and Dirac corollaries live in
`Papers/arxiv_2303_02548/DynamicOrePaths.lean`.

## Main declarations

* `hamiltonianHCycle_of_ore_k3_adjDynamic`,
  `hamiltonianHCycle_of_ore_k3_loopless_completeMultipartite`: Ore's theorem for spanning
  $H$-cycles (`0` changes) when every `auxGraph G H c u` is complete $k_u$-partite (`2 ≤ k_u`)
  and at least one vertex satisfies `3 ≤ k_{x₀}`.

## Source correspondence

Corresponds to Section 3 Theorem 9(b) (`main.tex:288-289`).

## Formalization Notes

See `README.md#formalization-notes` for the distinction between `IsDynamicEdgeSet` and the
repaired `IsAdjDynamicEdgeSet` predicate outside loopless complete multipartite color graphs `H`.
-/

public section

open Set
open scoped Graph

namespace Papers.arxiv_2303_02548

section CycleParametrization

private noncomputable def getVertEquivOfIsHamiltonianCycle {V : Type*} [Fintype V] [DecidableEq V]
    {S : SimpleGraph V} {u₀ : V} {Cy : S.Walk u₀ u₀} (hCy : Cy.IsHamiltonianCycle)
    {n : ℕ} [NeZero n] (hn_eq : Fintype.card V = n) :
    Fin n ≃ V where
  toFun := fun i ↦ Cy.getVert i.1
  invFun := fun w ↦
    if hw : w = u₀ then 0 else
    ⟨Classical.choose (SimpleGraph.Walk.mem_support_iff_exists_getVert.mp
      (hCy.mem_support w)), by
        have hspec := Classical.choose_spec
          (SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hCy.mem_support w))
        have hlen := hCy.length_eq
        rw [hn_eq] at hlen
        have hle : Classical.choose (SimpleGraph.Walk.mem_support_iff_exists_getVert.mp
            (hCy.mem_support w)) ≤ n := hlen ▸ hspec.2
        rcases hle.lt_or_eq with hlt | heq
        · exact hlt
        · exfalso
          apply hw
          have hget := hspec.1
          rw [← hget, heq, ← hlen, SimpleGraph.Walk.getVert_length]⟩
  left_inv := fun i ↦ by
    by_cases hi0 : i = 0
    · subst hi0; simp
    · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0)
      have hlen : Cy.length = n := by rw [hCy.length_eq, hn_eq]
      have hdrop_len : Cy.dropLast.length = n - 1 := by
        rw [SimpleGraph.Walk.length_dropLast, hlen]
      have hinj := hCy.isCycle.isPath_dropLast.getVert_injOn
      have hne : Cy.getVert i.1 ≠ u₀ := by
        intro heq
        have h0_eq : Cy.dropLast.getVert 0 = u₀ := by simp
        have hi_eq : Cy.dropLast.getVert i.1 = Cy.getVert i.1 :=
          SimpleGraph.Walk.getVert_dropLast (p := Cy) (by rw [hlen]; omega)
        have h0mem : (0 : ℕ) ∈ {j | j ≤ Cy.dropLast.length} := by simp
        have himem : i.1 ∈ {j | j ≤ Cy.dropLast.length} := by simp [hdrop_len]; omega
        have h0i := hinj h0mem himem (by rw [h0_eq, hi_eq, heq])
        omega
      dsimp only
      split_ifs with h
      · exact (hne h).elim
      · exact Fin.ext (by
          have hspec := Classical.choose_spec
            (SimpleGraph.Walk.mem_support_iff_exists_getVert.mp
              (hCy.mem_support (Cy.getVert i.1)))
          let k := Classical.choose (SimpleGraph.Walk.mem_support_iff_exists_getVert.mp
              (hCy.mem_support (Cy.getVert i.1)))
          have hspec' : Cy.getVert k = Cy.getVert i.1 ∧ k ≤ Cy.length := hspec
          have hk_le : k ≤ n - 1 := by
            by_contra hge
            have hle : k ≤ Cy.length := hspec'.2
            have heq : k = Cy.length := by omega
            apply hne
            rw [← hspec'.1, heq, SimpleGraph.Walk.getVert_length]
          have hi_eq : Cy.dropLast.getVert i.1 = Cy.getVert i.1 :=
            SimpleGraph.Walk.getVert_dropLast (p := Cy) (by omega)
          have hch_eq : Cy.dropLast.getVert k = Cy.getVert k :=
            SimpleGraph.Walk.getVert_dropLast (p := Cy) (by omega)
          exact hinj (by simp [hdrop_len]; omega) (by simp [hdrop_len]; omega)
            (by rw [hch_eq, hi_eq, hspec'.1]))
  right_inv := fun w ↦ by
    by_cases hw : w = u₀
    · subst hw; simp
    · dsimp only
      split_ifs
      exact (Classical.choose_spec (SimpleGraph.Walk.mem_support_iff_exists_getVert.mp
        (hCy.mem_support w))).1

private lemma adj_getVertEquivOfIsHamiltonianCycle {V : Type*} [Fintype V] [DecidableEq V]
    {S : SimpleGraph V} {u₀ : V} {Cy : S.Walk u₀ u₀} (hCy : Cy.IsHamiltonianCycle)
    {n : ℕ} [NeZero n] (hn_eq : Fintype.card V = n) (hn3 : 3 ≤ n) (i : Fin n) :
    let v := getVertEquivOfIsHamiltonianCycle hCy hn_eq
    S.Adj (v i) (v (i + 1)) := by
  dsimp only [getVertEquivOfIsHamiltonianCycle, Equiv.coe_fn_mk]
  have hi_lt : i.1 < Cy.length := by rw [hCy.length_eq, hn_eq]; exact i.isLt
  have hadj := Cy.adj_getVert_succ hi_lt
  have hone : (1 : Fin n).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  rcases Nat.lt_or_eq_of_le (by omega : i.1 + 1 ≤ n) with hlt | heq
  · have hval : (i + 1).1 = i.1 + 1 := by
      rw [Fin.val_add, hone, Nat.mod_eq_of_lt hlt]
    simpa [hval] using hadj
  · have hval : (i + 1).1 = 0 := by
      rw [Fin.val_add, hone, heq, Nat.mod_self]
    rw [hval, SimpleGraph.Walk.getVert_zero]
    have heq' : i.1 + 1 = Cy.length := by rw [hCy.length_eq, hn_eq]; exact heq
    rw [heq', SimpleGraph.Walk.getVert_length] at hadj
    exact hadj

private lemma hCycle_of_k3_at_cycle_vertex {V E C : Type*} (G : Graph V E)
    (H : LoopedGraph C) (c : E(G) → C)
    (hcm : ∀ w ∈ V(G), (auxGraph G H c w).IsCompleteMultipartite)
    {n : ℕ} [NeZero n] (hn3 : 3 ≤ n) (v : Fin n ≃ V(G))
    (hc : ∀ j : Fin n, (adjDynamicGraph G H c).Adj (v j) (v (j + 1)))
    (i : Fin n) (e_prev g_next f_extra : E(G))
    (he_prev : G.IsLink e_prev.1 (v i).1 (v (i - 1)).1)
    (hg_next : G.IsLink g_next.1 (v i).1 (v (i + 1)).1)
    (hf_link : (e_prev ≠ f_extra ∧ G.IsLink f_extra.1 (v i).1 (v (i - 1)).1) ∨
      (g_next ≠ f_extra ∧ G.IsLink f_extra.1 (v i).1 (v (i + 1)).1))
    (h12 : H.Adj (c e_prev) (c g_next))
    (h13 : H.Adj (c e_prev) (c f_extra))
    (h23 : H.Adj (c g_next) (c f_extra)) :
    ∃ (u : V) (Cy : G.Walk u u), isHCycle Cy H c ∧ ∀ w ∈ V(G), w ∈ Cy.support := by
  let S := adjDynamicGraph G H c
  have hv_ne : (v (i + 1)) ≠ (v (i - 1)) := by
    intro heq
    have hinj := v.injective heq
    have h2 : (2 : Fin n) = 0 := by
      have h1 : (i + 1) - (i - 1) = 0 := sub_eq_zero.mpr hinj
      have h11 : (2 : Fin n) = 1 + 1 := by
        apply Fin.ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt (by omega : 2 < n)]
      have h2' : (2 : Fin n) = (i + 1) - (i - 1) := by rw [h11]; abel
      exact h2'.trans h1
    have hval := congrArg Fin.val h2
    simp [Nat.mod_eq_of_lt (by omega : 2 < n)] at hval
  have hT_span : ∀ (a : Fin n) (T : S.Walk (v a) (v (a + Fin.ofNat n (n - 2)))),
      (∀ w : V(G), w ∈ T.support ↔ ∃ t : ℕ, t ≤ n - 2 ∧ w = v (a + Fin.ofNat n t)) →
      ∀ w : V(G), w = v (a - 1) ∨ w ∈ T.support := by
    intro a T hsupp w
    obtain ⟨j, rfl⟩ := v.surjective w
    by_cases hja : j = a - 1
    · exact .inl (congrArg v hja)
    · right
      rw [hsupp]
      refine ⟨(j - a).val, ?_, ?_⟩
      · have hlt := (j - a).isLt
        by_contra hge
        have heq : (j - a).val = n - 1 := by omega
        apply hja
        have hfin : j - a = (-1 : Fin n) := by
          apply Fin.ext
          rw [heq]
          change n - 1 = (n - 1 % n) % n
          rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        have := eq_add_of_sub_eq hfin
        simpa [sub_eq_add_neg, add_comm] using this
      · congr 1
        apply Fin.ext
        rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (j - a).isLt]
        have heq := congrArg Fin.val (add_sub_cancel a j)
        rw [Fin.val_add] at heq
        exact heq.symm
  have hi_end : (i + 1) + Fin.ofNat n (n - 2) = i - 1 := by
    have hfin : Fin.ofNat n (n - 2) + 2 = 0 := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_ofNat, Fin.val_zero]
      rw [Nat.mod_eq_of_lt (by omega : n - 2 < n),
        show (2 : Fin n).1 = 2 from Nat.mod_eq_of_lt (by omega : 2 < n),
        show n - 2 + 2 = n by omega, Nat.mod_self]
    have h11 : (2 : Fin n) = 1 + 1 := by
      apply Fin.ext
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.mod_eq_of_lt (by omega : 2 < n)]
    apply eq_sub_of_add_eq
    calc (i + 1 + Fin.ofNat n (n - 2)) + 1 = i + (Fin.ofNat n (n - 2) + (1 + 1)) := by abel
      _ = i + (Fin.ofNat n (n - 2) + 2) := by rw [← h11]
      _ = i := by rw [hfin, add_zero]
  let T0 := walkUp v hc (i + 1) (n - 2)
  have hT0_path : T0.IsPath := isPath_walkUp v hc (i + 1) (n - 2) (by omega)
  have hT0_v : v i ∉ T0.support := fun hmem ↦ by
    dsimp only [T0] at hmem
    rw [mem_support_walkUp] at hmem
    obtain ⟨t, ht, hveq⟩ := hmem
    have hinj := v.injective hveq
    have hzero : Fin.ofNat n (t + 1) = 0 := by
      have heq1 : (i + 1) + Fin.ofNat n t = i + Fin.ofNat n (t + 1) := fin_ofNat_add_one i t
      have heq2 : i + 0 = i + Fin.ofNat n (t + 1) := by
        rw [add_zero]
        exact hinj.trans heq1
      exact (add_left_cancel heq2).symm
    have hval := congrArg Fin.val hzero
    simp [Nat.mod_eq_of_lt (by omega : t + 1 < n)] at hval
  rcases hf_link with ⟨hf_ne, hf_prev⟩ | ⟨hf_ne, hf_next⟩
  · let T : S.Walk (v (i + 1)) (v (i - 1)) := T0.copy rfl (by rw [hi_end])
    have hT_path : T.IsPath := by simpa [T] using hT0_path
    have hT_v : v i ∉ T.support := by simpa [T] using hT0_v
    have hT_sp : ∀ w : V(G), w = v i ∨ w ∈ T.support := fun w ↦ by
      have h := hT_span (i + 1) T0 (mem_support_walkUp v hc (i + 1) (n - 2)) w
      simpa [T, show (i + 1 : Fin n) - 1 = i by simp] using h
    exact close_path_to_hCycle_via_triangle G H c hcm hv_ne hg_next he_prev hf_prev
      hf_ne h13 (H.adj_symm h12) h23 hT_path hT_v hT_sp
  · let T : S.Walk (v (i - 1)) (v (i + 1)) := (T0.copy rfl (by rw [hi_end])).reverse
    have hT_path : T.IsPath := by simpa [T] using hT0_path.reverse
    have hT_v : v i ∉ T.support := by simpa [T] using hT0_v
    have hT_sp : ∀ w : V(G), w = v i ∨ w ∈ T.support := fun w ↦ by
      have h := hT_span (i + 1) T0 (mem_support_walkUp v hc (i + 1) (n - 2)) w
      simpa [T, show (i + 1 : Fin n) - 1 = i by simp] using h
    exact close_path_to_hCycle_via_triangle G H c hcm hv_ne.symm he_prev hg_next hf_next
      hf_ne h23 h12 h13 hT_path hT_v hT_sp

end CycleParametrization

section DynamicOrePartB

private lemma exists_k3_cycle_step_via_bridges {V E C : Type*} (G : Graph V E) [G.Loopless]
    (H : LoopedGraph C) (c : E(G) → C)
    (hcm : ∀ w ∈ V(G), (auxGraph G H c w).IsCompleteMultipartite)
    {n : ℕ} [NeZero n] (hn3 : 3 ≤ n) (v : Fin n ≃ V(G))
    (hc : ∀ j : Fin n, (adjDynamicGraph G H c).Adj (v j) (v (j + 1)))
    (hore : ∀ u w : V(G), u ≠ w → ¬ (adjDynamicGraph G H c).Adj u w →
      n + 1 ≤ adjDynamicDegree G H c u.1 + adjDynamicDegree G H c w.1)
    (hk₀ : ∃ k₀ ≥ 3, IsCompleteKPartite (auxGraph G H c (v 0).1) k₀) :
    ∃ (u : V) (Cy : G.Walk u u), isHCycle Cy H c ∧ ∀ w ∈ V(G), w ∈ Cy.support := by
  classical
  let S := adjDynamicGraph G H c
  by_cases hcase1 : ∃ (i : Fin n) (ep gn fx : E(G)),
      G.IsLink ep.1 (v i).1 (v (i - 1)).1 ∧
      G.IsLink gn.1 (v i).1 (v (i + 1)).1 ∧
      ((ep ≠ fx ∧ G.IsLink fx.1 (v i).1 (v (i - 1)).1) ∨
        (gn ≠ fx ∧ G.IsLink fx.1 (v i).1 (v (i + 1)).1)) ∧
      H.Adj (c ep) (c gn) ∧ H.Adj (c ep) (c fx) ∧ H.Adj (c gn) (c fx)
  · obtain ⟨i, ep, gn, fx, hep, hgn, hfx, h12, h13, h23⟩ := hcase1
    exact hCycle_of_k3_at_cycle_vertex G H c hcm hn3 v hc i ep gn fx hep hgn hfx h12 h13 h23
  · push Not at hcase1
    obtain ⟨k₀, hk₀_ge, P, hsurj, hpair⟩ := hk₀
    have hadj01 : S.Adj (v 0) (v 1) := by
      simpa [S, show (0 : Fin n) + 1 = 1 by abel] using hc 0
    have hadj0n : S.Adj (v 0) (v (-1)) := by
      have h := (hc (-1)).symm
      rwa [show (-1 : Fin n) + 1 = 0 by abel] at h
    obtain ⟨e1, f1, he1f1_ne, he1, hf1, he1f1_adj⟩ :=
      ((adjDynamicGraph_adj G H c (v 0) (v 1)).mp hadj01).2
    obtain ⟨en, fn, henfn_ne, hen, hfn, henfn_adj⟩ :=
      ((adjDynamicGraph_adj G H c (v 0) (v (-1))).mp hadj0n).2
    have hP_e1_ne_f1 : P ⟨e1, he1.inc_left⟩ ≠ P ⟨f1, hf1.inc_left⟩ :=
      (hpair ⟨e1, he1.inc_left⟩ ⟨f1, hf1.inc_left⟩).mp
        ⟨fun h ↦ he1f1_ne (congrArg Subtype.val h), he1f1_adj⟩
    have hP_en_ne_fn : P ⟨en, hen.inc_left⟩ ≠ P ⟨fn, hfn.inc_left⟩ :=
      (hpair ⟨en, hen.inc_left⟩ ⟨fn, hfn.inc_left⟩).mp
        ⟨fun h ↦ henfn_ne (congrArg Subtype.val h), henfn_adj⟩
    have hsub2 : ∀ (e : E(G)) (he : G.Inc e.1 (v 0).1),
        (G.IsLink e.1 (v 0).1 (v 1).1 ∨ G.IsLink e.1 (v 0).1 (v (-1)).1) →
        P ⟨e, he⟩ = P ⟨e1, he1.inc_left⟩ ∨ P ⟨e, he⟩ = P ⟨f1, hf1.inc_left⟩ := by
      intro e he hlink
      by_contra hnot
      push Not at hnot
      have hce1 : H.Adj (c e1) (c e) :=
        ((hpair ⟨e1, he1.inc_left⟩ ⟨e, he⟩).mpr (Ne.symm hnot.1)).2
      have hcf1 : H.Adj (c f1) (c e) :=
        ((hpair ⟨f1, hf1.inc_left⟩ ⟨e, he⟩).mpr (Ne.symm hnot.2)).2
      rcases hlink with he_1 | he_n
      · have hf1_ne_e : f1 ≠ e := fun h ↦ hnot.2 (by subst h; rfl)
        have he1_ne_e : e1 ≠ e := fun h ↦ hnot.1 (by subst h; rfl)
        by_cases h_en_e1 : P ⟨en, hen.inc_left⟩ = P ⟨e1, he1.inc_left⟩
        · have h_en_f1 : P ⟨en, hen.inc_left⟩ ≠ P ⟨f1, hf1.inc_left⟩ :=
            h_en_e1 ▸ hP_e1_ne_f1
          have hadj_en_f1 : H.Adj (c en) (c f1) :=
            ((hpair ⟨en, hen.inc_left⟩ ⟨f1, hf1.inc_left⟩).mpr h_en_f1).2
          have hadj_en_e : H.Adj (c en) (c e) :=
            ((hpair ⟨en, hen.inc_left⟩ ⟨e, he⟩).mpr (h_en_e1 ▸ Ne.symm hnot.1)).2
          exact hcase1 0 en f1 e (by simpa using hen) (by simpa using hf1)
            (Or.inr ⟨hf1_ne_e, by simpa using he_1⟩) hadj_en_f1 hadj_en_e hcf1
        · have hadj_en_e1 : H.Adj (c en) (c e1) :=
            ((hpair ⟨en, hen.inc_left⟩ ⟨e1, he1.inc_left⟩).mpr h_en_e1).2
          by_cases h_en_e : P ⟨en, hen.inc_left⟩ = P ⟨e, he⟩
          · have h_fn_e : P ⟨fn, hfn.inc_left⟩ ≠ P ⟨e, he⟩ :=
              fun h ↦ hP_en_ne_fn (h_en_e ▸ h).symm
            have h_fn_e1_or_f1 : P ⟨fn, hfn.inc_left⟩ ≠ P ⟨e1, he1.inc_left⟩ ∨
                P ⟨fn, hfn.inc_left⟩ ≠ P ⟨f1, hf1.inc_left⟩ := by
              by_contra hb
              push Not at hb
              exact hP_e1_ne_f1 (hb.1.symm.trans hb.2)
            rcases h_fn_e1_or_f1 with hfn_e1 | hfn_f1
            · have hadj_fn_e1 : H.Adj (c fn) (c e1) :=
                ((hpair ⟨fn, hfn.inc_left⟩ ⟨e1, he1.inc_left⟩).mpr hfn_e1).2
              have hadj_fn_e : H.Adj (c fn) (c e) :=
                ((hpair ⟨fn, hfn.inc_left⟩ ⟨e, he⟩).mpr h_fn_e).2
              exact hcase1 0 fn e1 e (by simpa using hfn) (by simpa using he1)
                (Or.inr ⟨he1_ne_e, by simpa using he_1⟩) hadj_fn_e1 hadj_fn_e hce1
            · have hadj_fn_f1 : H.Adj (c fn) (c f1) :=
                ((hpair ⟨fn, hfn.inc_left⟩ ⟨f1, hf1.inc_left⟩).mpr hfn_f1).2
              have hadj_fn_e : H.Adj (c fn) (c e) :=
                ((hpair ⟨fn, hfn.inc_left⟩ ⟨e, he⟩).mpr h_fn_e).2
              exact hcase1 0 fn f1 e (by simpa using hfn) (by simpa using hf1)
                (Or.inr ⟨hf1_ne_e, by simpa using he_1⟩) hadj_fn_f1 hadj_fn_e hcf1
          · have hadj_en_e : H.Adj (c en) (c e) :=
              ((hpair ⟨en, hen.inc_left⟩ ⟨e, he⟩).mpr h_en_e).2
            exact hcase1 0 en e1 e (by simpa using hen) (by simpa using he1)
              (Or.inr ⟨he1_ne_e, by simpa using he_1⟩) hadj_en_e1 hadj_en_e hce1
      · exact hcase1 0 e e1 f1 (by simpa using he_n) (by simpa using he1)
          (Or.inr ⟨he1f1_ne, by simpa using hf1⟩) (H.adj_symm hce1) (H.adj_symm hcf1) he1f1_adj
    have hthird_color : ∃ c₀ : Fin k₀,
        c₀ ≠ P ⟨e1, he1.inc_left⟩ ∧ c₀ ≠ P ⟨f1, hf1.inc_left⟩ := by
      have : 2 < k₀ := by omega
      have hlt_univ :
          ({P ⟨e1, he1.inc_left⟩, P ⟨f1, hf1.inc_left⟩} : Finset (Fin k₀)) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
        have hlt_card : ({P ⟨e1, he1.inc_left⟩, P ⟨f1, hf1.inc_left⟩} : Finset (Fin k₀)).card <
            Fintype.card (Fin k₀) := by
          have := Finset.card_le_two (a := P ⟨e1, he1.inc_left⟩) (b := P ⟨f1, hf1.inc_left⟩)
          simp; omega
        exact Finset.exists_mem_notMem_of_card_lt_card hlt_card
      obtain ⟨c₀, -, hc₀⟩ := (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mp hlt_univ
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc₀
      exact ⟨c₀, hc₀.1, hc₀.2⟩
    obtain ⟨c₀, hc01, hc02⟩ := hthird_color
    let A_idx : Finset ℕ := (Finset.Ioo 1 (n - 1)).filter fun m ↦
      ∃ (g : E(G)) (hg : G.Inc g.1 (v 0).1),
        G.IsLink g.1 (v 0).1 (v (Fin.ofNat n m)).1 ∧
        P ⟨g, hg⟩ ≠ P ⟨e1, he1.inc_left⟩ ∧ P ⟨g, hg⟩ ≠ P ⟨f1, hf1.inc_left⟩
    have hA_ne : A_idx.Nonempty := by
      obtain ⟨g_aux, hg_part⟩ := hsurj c₀
      obtain ⟨w_g, hwg_link⟩ := g_aux.2
      let pw : Fin n := v.symm ⟨w_g, hwg_link.right_mem⟩
      have hpw_link : G.IsLink g_aux.1.1 (v 0).1 (v pw).1 := by simpa [pw] using hwg_link
      have hpw0 : pw ≠ 0 := fun h0 ↦ (h0 ▸ hpw_link).ne rfl
      have hpw1 : pw ≠ 1 := fun h1 ↦ by
        rcases hsub2 g_aux.1 g_aux.2 (Or.inl (h1 ▸ hpw_link)) with ha | hb
        · exact hc01 (hg_part.symm.trans ha)
        · exact hc02 (hg_part.symm.trans hb)
      have hpwn : pw ≠ -1 := fun hn_eq ↦ by
        rcases hsub2 g_aux.1 g_aux.2 (Or.inr (hn_eq ▸ hpw_link)) with ha | hb
        · exact hc01 (hg_part.symm.trans ha)
        · exact hc02 (hg_part.symm.trans hb)
      have hpw_gt1 : 1 < pw.1 := by
        have hlt := pw.isLt
        have hp0' : pw.1 ≠ 0 := fun h ↦ hpw0 (Fin.ext h)
        have hp1' : pw.1 ≠ 1 := fun h ↦ hpw1 (Fin.ext (by
          rw [h]; exact (Nat.mod_eq_of_lt (by omega : 1 < n)).symm))
        omega
      have hpw_lt_n1 : pw.1 < n - 1 := by
        have hlt := pw.isLt
        by_contra hge
        have heq : pw.1 = n - 1 := by omega
        apply hpwn
        apply Fin.ext
        rw [heq]
        change n - 1 = (n - 1 % n) % n
        rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      refine ⟨pw.1, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hpw_gt1, hpw_lt_n1⟩,
        g_aux.1, g_aux.2, ?_, hg_part.symm ▸ hc01, hg_part.symm ▸ hc02⟩⟩
      simpa [pw] using hpw_link
    let p_nat : ℕ := A_idx.max' hA_ne
    have hp_mem := Finset.max'_mem A_idx hA_ne
    obtain ⟨hp_loo, g, hg_inc, hg_link_ofNat, hg_c1, hg_c2⟩ := Finset.mem_filter.mp hp_mem
    have hp_gt1 : 1 < p_nat := (Finset.mem_Ioo.mp hp_loo).1
    have hp_lt_n1 : p_nat < n - 1 := (Finset.mem_Ioo.mp hp_loo).2
    have h4n : 4 ≤ n := by omega
    have hg_adj_all : ∀ (e : E(G)) (he : G.Inc e.1 (v 0).1),
        (G.IsLink e.1 (v 0).1 (v 1).1 ∨ G.IsLink e.1 (v 0).1 (v (-1)).1) →
        H.Adj (c g) (c e) := fun e he hlink ↦ by
      rcases hsub2 e he hlink with ha | hb
      · exact ((hpair ⟨g, hg_inc⟩ ⟨e, he⟩).mpr (ha ▸ hg_c1)).2
      · exact ((hpair ⟨g, hg_inc⟩ ⟨e, he⟩).mpr (hb ▸ hg_c2)).2
    have hclose_from_path_1_n : ∀ (a b : Fin n) (T : S.Walk (v a) (v b))
        (hT_path : T.IsPath) (hv0_not : v 0 ∉ T.support)
        (hT_span : ∀ w : V(G), w = v 0 ∨ w ∈ T.support)
        (hab_case : (a = Fin.ofNat n p_nat ∧ b = -1) ∨ (a = 1 ∧ b = Fin.ofNat n p_nat)),
        ∃ (u : V) (Cy : G.Walk u u), isHCycle Cy H c ∧ ∀ w ∈ V(G), w ∈ Cy.support := by
      intro a b T hT_path hv0_not hT_span hab_case
      rcases hab_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hne_pn : v (Fin.ofNat n p_nat) ≠ v (-1) := fun h ↦ by
          have hinj := congrArg Fin.val (v.injective h)
          simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : p_nat < n)] at hinj
          have hn1 : (-1 : Fin n).1 = n - 1 := by
            change (n - 1 % n) % n = n - 1
            rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)]
          omega
        exact close_path_to_hCycle_via_triangle G H c hcm hne_pn hg_link_ofNat hen hfn
          henfn_ne henfn_adj (hg_adj_all en hen.inc_left (Or.inr hen))
          (hg_adj_all fn hfn.inc_left (Or.inr hfn)) hT_path hv0_not hT_span
      · have hne_1p : v 1 ≠ v (Fin.ofNat n p_nat) := fun h ↦ by
          have hinj := congrArg Fin.val (v.injective h)
          simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : p_nat < n)] at hinj
          have h1 : (1 : Fin n).1 = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
          omega
        exact close_path_to_hCycle_via_triangle G H c hcm hne_1p.symm hg_link_ofNat he1 hf1
          he1f1_ne he1f1_adj (hg_adj_all e1 he1.inc_left (Or.inl he1))
          (hg_adj_all f1 hf1.inc_left (Or.inl hf1)) hT_path.reverse
          (by simpa using hv0_not) (fun w ↦ by simpa using hT_span w)
    have hv_val_ofNat : ∀ m : ℕ, m < n → (Fin.ofNat n m).1 = m := fun m hm ↦
      Nat.mod_eq_of_lt hm
    have hn1_val : (-1 : Fin n).1 = n - 1 := by
      change (n - 1 % n) % n = n - 1
      rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    have h1_val : (1 : Fin n).1 = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
    have hspan_interval : ∀ {a1 b1 a2 b2 : Fin n}
        (P1 : S.Walk (v a1) (v b1)) (P2 : S.Walk (v a2) (v b2))
        (hsub : ∀ j : ℕ, 1 ≤ j → j ≤ n - 1 →
          v (Fin.ofNat n j) ∈ P1.support ∨ v (Fin.ofNat n j) ∈ P2.support)
        (w : V(G)), w = v 0 ∨ w ∈ P1.support ∨ w ∈ P2.support := by
      intro a1 b1 a2 b2 P1 P2 hsub w
      obtain ⟨j, rfl⟩ := v.surjective w
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · left; exact congrArg v (Fin.ext hj0)
      · right
        have hj_eq : j = Fin.ofNat n j.1 := Fin.ext (Nat.mod_eq_of_lt j.isLt).symm
        rw [hj_eq]
        exact hsub j.1 hjpos (by omega)
    have hjoin_two : ∀ {a b y z : Fin n} (P1 : S.Walk (v a) (v b)) (P2 : S.Walk (v y) (v z))
        (hP1 : P1.IsPath) (hP2 : P2.IsPath)
        (hx1 : v 0 ∉ P1.support) (hx2 : v 0 ∉ P2.support)
        (hdisj : P1.support.Disjoint P2.support)
        (hsp : ∀ w : V(G), w = v 0 ∨ w ∈ P1.support ∨ w ∈ P2.support)
        (hadj : S.Adj (v b) (v y)),
        ∃ T : S.Walk (v a) (v z),
          T.IsPath ∧ v 0 ∉ T.support ∧ ∀ w : V(G), w = v 0 ∨ w ∈ T.support := by
      intro a b y z P1 P2 hP1 hP2 hx1 hx2 hdisj hsp hadj
      let T : S.Walk (v a) (v z) := P1.append (.cons hadj P2)
      refine ⟨T, ?_, ?_, ?_⟩
      · dsimp only [T]
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
          SimpleGraph.Walk.support_cons, List.tail_cons]
        exact List.Nodup.append hP1.support_nodup hP2.support_nodup hdisj
      · dsimp only [T]
        rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons]
        intro hmem
        rw [List.mem_append] at hmem
        rcases hmem with h1 | h2
        · exact hx1 h1
        · exact hx2 h2
      · intro w
        rcases hsp w with rfl | h1 | h2
        · exact .inl rfl
        · right; dsimp only [T]; rw [SimpleGraph.Walk.support_append]
          exact List.mem_append_left _ h1
        · right; dsimp only [T]; rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
            List.tail_cons]
          exact List.mem_append_right _ h2
    by_cases hsubA : S.Adj (v 1) (v (Fin.ofNat n (p_nat + 1)))
    · let P1 := walkDown v hc (Fin.ofNat n p_nat) (p_nat - 1)
      let P2 := walkUp v hc (Fin.ofNat n (p_nat + 1)) (n - 2 - p_nat)
      have hP1_path : P1.IsPath := isPath_walkDown v hc (Fin.ofNat n p_nat) (p_nat - 1) (by omega)
      have hP2_path : P2.IsPath :=
        isPath_walkUp v hc (Fin.ofNat n (p_nat + 1)) (n - 2 - p_nat) (by omega)
      have hP1_end : Fin.ofNat n p_nat - Fin.ofNat n (p_nat - 1) = 1 := by
        apply Fin.ext
        rw [Fin.val_sub, h1_val, hv_val_ofNat p_nat (by omega), hv_val_ofNat (p_nat - 1) (by omega),
          show n - (p_nat - 1) + p_nat = 1 + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : 1 < n)]
      have hP2_end : Fin.ofNat n (p_nat + 1) + Fin.ofNat n (n - 2 - p_nat) = -1 := by
        apply Fin.ext
        rw [Fin.val_add, hn1_val, hv_val_ofNat (p_nat + 1) (by omega),
          hv_val_ofNat (n - 2 - p_nat) (by omega),
          show p_nat + 1 + (n - 2 - p_nat) = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      let P1' : S.Walk (v (Fin.ofNat n p_nat)) (v 1) := P1.copy rfl (by rw [hP1_end])
      let P2' : S.Walk (v (Fin.ofNat n (p_nat + 1))) (v (-1)) := P2.copy rfl (by rw [hP2_end])
      have hx1 : v 0 ∉ P1'.support := fun hmem ↦ by
        rw [SimpleGraph.Walk.support_copy, mem_support_walkDown] at hmem
        obtain ⟨t, ht, hveq⟩ := hmem
        have hinj := congrArg Fin.val (v.injective hveq)
        rw [Fin.val_zero, Fin.val_sub, hv_val_ofNat p_nat (by omega), hv_val_ofNat t (by omega),
          show n - t + p_nat = (p_nat - t) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hinj
        omega
      have hx2 : v 0 ∉ P2'.support := fun hmem ↦ by
        rw [SimpleGraph.Walk.support_copy, mem_support_walkUp] at hmem
        obtain ⟨t, ht, hveq⟩ := hmem
        have hinj := congrArg Fin.val (v.injective hveq)
        rw [Fin.val_zero, Fin.val_add, hv_val_ofNat (p_nat + 1) (by omega),
          hv_val_ofNat t (by omega), Nat.mod_eq_of_lt (by omega)] at hinj
        omega
      have hdisj : P1'.support.Disjoint P2'.support := fun w hw1 hw2 ↦ by
        rw [SimpleGraph.Walk.support_copy, mem_support_walkDown] at hw1
        rw [SimpleGraph.Walk.support_copy, mem_support_walkUp] at hw2
        obtain ⟨t1, ht1, hveq1⟩ := hw1
        obtain ⟨t2, ht2, hveq2⟩ := hw2
        have hinj := congrArg Fin.val (v.injective (hveq1.symm.trans hveq2))
        rw [Fin.val_sub, Fin.val_add, hv_val_ofNat p_nat (by omega), hv_val_ofNat t1 (by omega),
          hv_val_ofNat (p_nat + 1) (by omega), hv_val_ofNat t2 (by omega),
          show n - t1 + p_nat = (p_nat - t1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : p_nat - t1 < n),
          Nat.mod_eq_of_lt (by omega : p_nat + 1 + t2 < n)] at hinj
        omega
      have hsp : ∀ w : V(G), w = v 0 ∨ w ∈ P1'.support ∨ w ∈ P2'.support :=
        hspan_interval P1' P2' fun j hj1 hjn ↦ by
          by_cases hjp : j ≤ p_nat
          · left
            rw [SimpleGraph.Walk.support_copy, mem_support_walkDown]
            refine ⟨p_nat - j, by omega, ?_⟩
            congr 1; apply Fin.ext
            rw [Fin.val_sub, hv_val_ofNat p_nat (by omega), hv_val_ofNat j (by omega),
              hv_val_ofNat (p_nat - j) (by omega)]
            rw [show n - (p_nat - j) + p_nat = j + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          · right
            rw [SimpleGraph.Walk.support_copy, mem_support_walkUp]
            refine ⟨j - (p_nat + 1), by omega, ?_⟩
            congr 1; apply Fin.ext
            rw [Fin.val_add, hv_val_ofNat (p_nat + 1) (by omega), hv_val_ofNat j (by omega),
              hv_val_ofNat (j - (p_nat + 1)) (by omega)]
            rw [show p_nat + 1 + (j - (p_nat + 1)) = j by omega, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨T, hT_path, hT_v0, hT_span⟩ := hjoin_two P1' P2'
        (by simpa [P1'] using hP1_path) (by simpa [P2'] using hP2_path) hx1 hx2 hdisj hsp hsubA
      exact hclose_from_path_1_n (Fin.ofNat n p_nat) (-1) T hT_path hT_v0 hT_span
        (Or.inl ⟨rfl, rfl⟩)
    · by_cases hsub1 : ∃ j : ℕ, 2 < j ∧ j ≤ p_nat ∧
          S.Adj (v 1) (v (Fin.ofNat n j)) ∧
          S.Adj (v (Fin.ofNat n (p_nat + 1))) (v (Fin.ofNat n (j - 1)))
      · obtain ⟨j, hj2, hjp, hadj_1j, hadj_p1j1⟩ := hsub1
        by_cases hjp_eq : j = p_nat
        · subst hjp_eq
          let P_mid := walkUp v hc 1 (p_nat - 2)
          let P_right := walkUp v hc (Fin.ofNat n (p_nat + 1)) (n - 2 - p_nat)
          have hP_mid_end : (1 : Fin n) + Fin.ofNat n (p_nat - 2) = Fin.ofNat n (p_nat - 1) := by
            apply Fin.ext
            rw [Fin.val_add, h1_val, hv_val_ofNat (p_nat - 2) (by omega),
              hv_val_ofNat (p_nat - 1) (by omega), show 1 + (p_nat - 2) = p_nat - 1 by omega,
              Nat.mod_eq_of_lt (by omega)]
          have hP_right_end : Fin.ofNat n (p_nat + 1) + Fin.ofNat n (n - 2 - p_nat) = -1 := by
            apply Fin.ext
            rw [Fin.val_add, hn1_val, hv_val_ofNat (p_nat + 1) (by omega),
              hv_val_ofNat (n - 2 - p_nat) (by omega),
              show p_nat + 1 + (n - 2 - p_nat) = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          let P_mid' : S.Walk (v 1) (v (Fin.ofNat n (p_nat - 1))) :=
            P_mid.copy rfl (by rw [hP_mid_end])
          let P_right' : S.Walk (v (Fin.ofNat n (p_nat + 1))) (v (-1)) :=
            P_right.copy rfl (by rw [hP_right_end])
          have hdisj_mr : P_mid'.support.Disjoint P_right'.support := fun w hw1 hw2 ↦ by
            rw [SimpleGraph.Walk.support_copy, mem_support_walkUp] at hw1
            rw [SimpleGraph.Walk.support_copy, mem_support_walkUp] at hw2
            obtain ⟨t1, ht1, hveq1⟩ := hw1
            obtain ⟨t2, ht2, hveq2⟩ := hw2
            have hinj := congrArg Fin.val (v.injective (hveq1.symm.trans hveq2))
            rw [Fin.val_add, Fin.val_add, h1_val, hv_val_ofNat t1 (by omega),
              hv_val_ofNat (p_nat + 1) (by omega), hv_val_ofNat t2 (by omega),
              Nat.mod_eq_of_lt (by omega : 1 + t1 < n),
              Nat.mod_eq_of_lt (by omega : p_nat + 1 + t2 < n)] at hinj
            omega
          have hx_m : v 0 ∉ P_mid'.support := fun hmem ↦ by
            rw [SimpleGraph.Walk.support_copy, mem_support_walkUp] at hmem
            obtain ⟨t, ht, hveq⟩ := hmem
            have hinj := congrArg Fin.val (v.injective hveq)
            rw [Fin.val_zero, Fin.val_add, h1_val, hv_val_ofNat t (by omega),
              Nat.mod_eq_of_lt (by omega)] at hinj
            omega
          have hx_r : v 0 ∉ P_right'.support := fun hmem ↦ by
            rw [SimpleGraph.Walk.support_copy, mem_support_walkUp] at hmem
            obtain ⟨t, ht, hveq⟩ := hmem
            have hinj := congrArg Fin.val (v.injective hveq)
            rw [Fin.val_zero, Fin.val_add, hv_val_ofNat (p_nat + 1) (by omega),
              hv_val_ofNat t (by omega), Nat.mod_eq_of_lt (by omega)] at hinj
            omega
          have hvp_not_mr : v (Fin.ofNat n p_nat) ∉ P_mid'.support ∧
              v (Fin.ofNat n p_nat) ∉ P_right'.support := by
            constructor <;> intro hmem
            · rw [SimpleGraph.Walk.support_copy, mem_support_walkUp] at hmem
              obtain ⟨t, ht, hveq⟩ := hmem
              have hinj := congrArg Fin.val (v.injective hveq)
              rw [Fin.val_add, h1_val, hv_val_ofNat p_nat (by omega), hv_val_ofNat t (by omega),
                Nat.mod_eq_of_lt (by omega)] at hinj
              omega
            · rw [SimpleGraph.Walk.support_copy, mem_support_walkUp] at hmem
              obtain ⟨t, ht, hveq⟩ := hmem
              have hinj := congrArg Fin.val (v.injective hveq)
              rw [Fin.val_add, hv_val_ofNat p_nat (by omega), hv_val_ofNat (p_nat + 1) (by omega),
                hv_val_ofNat t (by omega), Nat.mod_eq_of_lt (by omega)] at hinj
              omega
          let P_left : S.Walk (v (Fin.ofNat n p_nat)) (v (Fin.ofNat n (p_nat - 1))) :=
            SimpleGraph.Walk.cons hadj_1j.symm P_mid'
          have hsp_mr : ∀ w : V(G), w = v 0 ∨ w ∈ P_left.support ∨ w ∈ P_right'.support :=
            fun w ↦ by
              obtain ⟨k, rfl⟩ := v.surjective w
              rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
              · exact .inl (congrArg v (Fin.ext hk0))
              · right
                have hk_eq : k = Fin.ofNat n k.1 := Fin.ext (Nat.mod_eq_of_lt k.isLt).symm
                rw [hk_eq]
                rcases lt_trichotomy k.1 p_nat with hkj | hk_eq_p | hjk
                · left
                  dsimp only [P_left]
                  rw [SimpleGraph.Walk.support_cons, List.mem_cons]
                  right
                  rw [SimpleGraph.Walk.support_copy, mem_support_walkUp]
                  refine ⟨k.1 - 1, by omega, ?_⟩
                  congr 1; apply Fin.ext
                  rw [Fin.val_add, h1_val, hv_val_ofNat k.1 (by omega),
                    hv_val_ofNat (k.1 - 1) (by omega), show 1 + (k.1 - 1) = k.1 by omega,
                    Nat.mod_eq_of_lt (by omega)]
                · left
                  dsimp only [P_left]
                  rw [SimpleGraph.Walk.support_cons, List.mem_cons]
                  left
                  congr 1; exact congrArg (Fin.ofNat n) hk_eq_p
                · right
                  rw [SimpleGraph.Walk.support_copy, mem_support_walkUp]
                  refine ⟨k.1 - (p_nat + 1), by omega, ?_⟩
                  congr 1; apply Fin.ext
                  rw [Fin.val_add, hv_val_ofNat (p_nat + 1) (by omega), hv_val_ofNat k.1 (by omega),
                    hv_val_ofNat (k.1 - (p_nat + 1)) (by omega),
                    show p_nat + 1 + (k.1 - (p_nat + 1)) = k.1 by omega,
                    Nat.mod_eq_of_lt (by omega)]
          have hP_left_path : P_left.IsPath := by
            rw [SimpleGraph.Walk.cons_isPath_iff]
            exact ⟨by simpa [P_mid'] using isPath_walkUp v hc 1 (p_nat - 2) (by omega),
              hvp_not_mr.1⟩
          have hP_right_0 : P_right.IsPath :=
            isPath_walkUp v hc (Fin.ofNat n (p_nat + 1)) (n - 2 - p_nat) (by omega)
          have hP_right_path : P_right'.IsPath := by
            simpa [P_right'] using hP_right_0
          have hdisj_lr : P_left.support.Disjoint P_right'.support := by
            intro w hw1 hw2
            dsimp only [P_left] at hw1
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw1
            rcases hw1 with rfl | hw1'
            · exact hvp_not_mr.2 hw2
            · exact hdisj_mr hw1' hw2
          have hx_l : v 0 ∉ P_left.support := by
            dsimp only [P_left]
            rw [SimpleGraph.Walk.support_cons, List.mem_cons]
            rintro (h0 | h1)
            · have hinj := congrArg Fin.val (v.injective h0)
              rw [Fin.val_zero, hv_val_ofNat p_nat (by omega)] at hinj
              omega
            · exact hx_m h1
          obtain ⟨T, hT_path, hT_v0, hT_span⟩ := hjoin_two P_left P_right' hP_left_path
            hP_right_path hx_l hx_r hdisj_lr hsp_mr (by simpa using hadj_p1j1.symm)
          exact hclose_from_path_1_n (Fin.ofNat n p_nat) (-1) T hT_path hT_v0 hT_span
            (Or.inl ⟨rfl, rfl⟩)
        · let P1 := walkDown v hc (Fin.ofNat n p_nat) (p_nat - j)
          let P2 := walkUp v hc 1 (j - 2)
          let P3 := walkUp v hc (Fin.ofNat n (p_nat + 1)) (n - 2 - p_nat)
          have hP1_path : P1.IsPath :=
            isPath_walkDown v hc (Fin.ofNat n p_nat) (p_nat - j) (by omega)
          have hP2_path : P2.IsPath := isPath_walkUp v hc 1 (j - 2) (by omega)
          have hP3_path : P3.IsPath :=
            isPath_walkUp v hc (Fin.ofNat n (p_nat + 1)) (n - 2 - p_nat) (by omega)
          have hP1_end : Fin.ofNat n p_nat - Fin.ofNat n (p_nat - j) = Fin.ofNat n j := by
            apply Fin.ext
            rw [Fin.val_sub, hv_val_ofNat p_nat (by omega), hv_val_ofNat (p_nat - j) (by omega),
              hv_val_ofNat j (by omega), show n - (p_nat - j) + p_nat = j + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hP2_end : (1 : Fin n) + Fin.ofNat n (j - 2) = Fin.ofNat n (j - 1) := by
            apply Fin.ext
            rw [Fin.val_add, h1_val, hv_val_ofNat (j - 2) (by omega),
              hv_val_ofNat (j - 1) (by omega), show 1 + (j - 2) = j - 1 by omega,
              Nat.mod_eq_of_lt (by omega)]
          have hP3_end : Fin.ofNat n (p_nat + 1) + Fin.ofNat n (n - 2 - p_nat) = -1 := by
            apply Fin.ext
            rw [Fin.val_add, hn1_val, hv_val_ofNat (p_nat + 1) (by omega),
              hv_val_ofNat (n - 2 - p_nat) (by omega),
              show p_nat + 1 + (n - 2 - p_nat) = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          let P1' : S.Walk (v (Fin.ofNat n p_nat)) (v (Fin.ofNat n j)) :=
            P1.copy rfl (by rw [hP1_end])
          let P2' : S.Walk (v 1) (v (Fin.ofNat n (j - 1))) := P2.copy rfl (by rw [hP2_end])
          let P3' : S.Walk (v (Fin.ofNat n (p_nat + 1))) (v (-1)) := P3.copy rfl (by rw [hP3_end])
          have hx1 : v 0 ∉ P1'.support := fun hmem ↦ by
            rw [SimpleGraph.Walk.support_copy, mem_support_walkDown] at hmem
            obtain ⟨t, ht, hveq⟩ := hmem
            have hinj := congrArg Fin.val (v.injective hveq)
            rw [Fin.val_zero, Fin.val_sub, hv_val_ofNat p_nat (by omega), hv_val_ofNat t (by omega),
              show n - t + p_nat = (p_nat - t) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hinj
            omega
          have hx2 : v 0 ∉ P2'.support := fun hmem ↦ by
            rw [SimpleGraph.Walk.support_copy, mem_support_walkUp] at hmem
            obtain ⟨t, ht, hveq⟩ := hmem
            have hinj := congrArg Fin.val (v.injective hveq)
            rw [Fin.val_zero, Fin.val_add, h1_val, hv_val_ofNat t (by omega),
              Nat.mod_eq_of_lt (by omega)] at hinj
            omega
          have hx3 : v 0 ∉ P3'.support := fun hmem ↦ by
            rw [SimpleGraph.Walk.support_copy, mem_support_walkUp] at hmem
            obtain ⟨t, ht, hveq⟩ := hmem
            have hinj := congrArg Fin.val (v.injective hveq)
            rw [Fin.val_zero, Fin.val_add, hv_val_ofNat (p_nat + 1) (by omega),
              hv_val_ofNat t (by omega), Nat.mod_eq_of_lt (by omega)] at hinj
            omega
          have hdisj12 : P1'.support.Disjoint P2'.support := fun w hw1 hw2 ↦ by
            rw [SimpleGraph.Walk.support_copy, mem_support_walkDown] at hw1
            rw [SimpleGraph.Walk.support_copy, mem_support_walkUp] at hw2
            obtain ⟨t1, ht1, hveq1⟩ := hw1
            obtain ⟨t2, ht2, hveq2⟩ := hw2
            have hinj := congrArg Fin.val (v.injective (hveq1.symm.trans hveq2))
            rw [Fin.val_sub, Fin.val_add, h1_val, hv_val_ofNat p_nat (by omega),
              hv_val_ofNat t1 (by omega), hv_val_ofNat t2 (by omega),
              show n - t1 + p_nat = (p_nat - t1) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : p_nat - t1 < n),
              Nat.mod_eq_of_lt (by omega : 1 + t2 < n)] at hinj
            omega
          have hdisj23 : P2'.support.Disjoint P3'.support := fun w hw2 hw3 ↦ by
            rw [SimpleGraph.Walk.support_copy, mem_support_walkUp] at hw2 hw3
            obtain ⟨t2, ht2, hveq2⟩ := hw2
            obtain ⟨t3, ht3, hveq3⟩ := hw3
            have hinj := congrArg Fin.val (v.injective (hveq2.symm.trans hveq3))
            rw [Fin.val_add, Fin.val_add, h1_val, hv_val_ofNat t2 (by omega),
              hv_val_ofNat (p_nat + 1) (by omega), hv_val_ofNat t3 (by omega),
              Nat.mod_eq_of_lt (by omega : 1 + t2 < n),
              Nat.mod_eq_of_lt (by omega : p_nat + 1 + t3 < n)] at hinj
            omega
          have hdisj13 : P1'.support.Disjoint P3'.support := fun w hw1 hw3 ↦ by
            rw [SimpleGraph.Walk.support_copy, mem_support_walkDown] at hw1
            rw [SimpleGraph.Walk.support_copy, mem_support_walkUp] at hw3
            obtain ⟨t1, ht1, hveq1⟩ := hw1
            obtain ⟨t3, ht3, hveq3⟩ := hw3
            have hinj := congrArg Fin.val (v.injective (hveq1.symm.trans hveq3))
            rw [Fin.val_sub, Fin.val_add, hv_val_ofNat p_nat (by omega),
              hv_val_ofNat t1 (by omega), hv_val_ofNat (p_nat + 1) (by omega),
              hv_val_ofNat t3 (by omega), show n - t1 + p_nat = (p_nat - t1) + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : p_nat - t1 < n),
              Nat.mod_eq_of_lt (by omega : p_nat + 1 + t3 < n)] at hinj
            omega
          have hsp12_3 : ∀ w : V(G), w = v 0 ∨ w ∈ (P1'.append (.cons hadj_1j.symm P2')).support ∨
              w ∈ P3'.support := fun w ↦ by
            obtain ⟨k, rfl⟩ := v.surjective w
            rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
            · exact .inl (congrArg v (Fin.ext hk0))
            · right
              have hk_eq : k = Fin.ofNat n k.1 := Fin.ext (Nat.mod_eq_of_lt k.isLt).symm
              rw [hk_eq]
              by_cases hkj : k.1 ≤ j - 1
              · left
                rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons]
                apply List.mem_append_right
                rw [SimpleGraph.Walk.support_copy, mem_support_walkUp]
                refine ⟨k.1 - 1, by omega, ?_⟩
                congr 1; apply Fin.ext
                rw [Fin.val_add, h1_val, hv_val_ofNat k.1 (by omega),
                  hv_val_ofNat (k.1 - 1) (by omega), show 1 + (k.1 - 1) = k.1 by omega,
                  Nat.mod_eq_of_lt (by omega)]
              · by_cases hkp : k.1 ≤ p_nat
                · left
                  rw [SimpleGraph.Walk.support_append]
                  apply List.mem_append_left
                  rw [SimpleGraph.Walk.support_copy, mem_support_walkDown]
                  refine ⟨p_nat - k.1, by omega, ?_⟩
                  congr 1; apply Fin.ext
                  rw [Fin.val_sub, hv_val_ofNat p_nat (by omega), hv_val_ofNat k.1 (by omega),
                    hv_val_ofNat (p_nat - k.1) (by omega),
                    show n - (p_nat - k.1) + p_nat = k.1 + n by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
                · right
                  rw [SimpleGraph.Walk.support_copy, mem_support_walkUp]
                  refine ⟨k.1 - (p_nat + 1), by omega, ?_⟩
                  congr 1; apply Fin.ext
                  rw [Fin.val_add, hv_val_ofNat (p_nat + 1) (by omega), hv_val_ofNat k.1 (by omega),
                    hv_val_ofNat (k.1 - (p_nat + 1)) (by omega),
                    show p_nat + 1 + (k.1 - (p_nat + 1)) = k.1 by omega,
                    Nat.mod_eq_of_lt (by omega)]
          let P12 : S.Walk (v (Fin.ofNat n p_nat)) (v (Fin.ofNat n (j - 1))) :=
            P1'.append (.cons hadj_1j.symm P2')
          have hP1'_path : P1'.IsPath := by simpa [P1'] using hP1_path
          have hP2'_path : P2'.IsPath := by simpa [P2'] using hP2_path
          have hP12_path : P12.IsPath := by
            dsimp only [P12]
            rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
              SimpleGraph.Walk.support_cons, List.tail_cons]
            exact List.Nodup.append hP1'_path.support_nodup hP2'_path.support_nodup hdisj12
          have hx12 : v 0 ∉ P12.support := by
            dsimp only [P12]
            rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons,
              List.mem_append]
            rintro (h1 | h2)
            · exact hx1 h1
            · exact hx2 h2
          have hdisj12_3 : P12.support.Disjoint P3'.support := by
            intro w hw12 hw3
            dsimp only [P12] at hw12
            rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons,
              List.mem_append] at hw12
            rcases hw12 with hw1 | hw2
            · exact hdisj13 hw1 hw3
            · exact hdisj23 hw2 hw3
          obtain ⟨T, hT_path, hT_v0, hT_span⟩ := hjoin_two P12 P3' hP12_path
            (by simpa [P3'] using hP3_path) hx12 hx3 hdisj12_3 hsp12_3 hadj_p1j1.symm
          exact hclose_from_path_1_n (Fin.ofNat n p_nat) (-1) T hT_path hT_v0 hT_span
            (Or.inl ⟨rfl, rfl⟩)
      · by_cases hsub2_k : ∃ k : ℕ, p_nat + 2 ≤ k ∧ k ≤ n - 1 ∧
            S.Adj (v 1) (v (Fin.ofNat n k)) ∧
            S.Adj (v (Fin.ofNat n (p_nat + 1))) (v (Fin.ofNat n (k + 1)))
        · obtain ⟨k, hkp2, hkn1, hadj_1k, hadj_p1k1⟩ := hsub2_k
          rcases hkn1.lt_or_eq with hklt | rfl
          · let P1 := walkDown v hc (Fin.ofNat n p_nat) (p_nat - 1)
            let P2 := walkDown v hc (Fin.ofNat n k) (k - (p_nat + 1))
            let P3 := walkUp v hc (Fin.ofNat n (k + 1)) (n - 2 - k)
            have hP1_path : P1.IsPath :=
              isPath_walkDown v hc (Fin.ofNat n p_nat) (p_nat - 1) (by omega)
            have hP2_path : P2.IsPath :=
              isPath_walkDown v hc (Fin.ofNat n k) (k - (p_nat + 1)) (by omega)
            have hP3_path : P3.IsPath :=
              isPath_walkUp v hc (Fin.ofNat n (k + 1)) (n - 2 - k) (by omega)
            have hP1_end : Fin.ofNat n p_nat - Fin.ofNat n (p_nat - 1) = 1 := by
              apply Fin.ext
              rw [Fin.val_sub, h1_val, hv_val_ofNat p_nat (by omega),
                hv_val_ofNat (p_nat - 1) (by omega),
                show n - (p_nat - 1) + p_nat = 1 + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : 1 < n)]
            have hP2_end :
                Fin.ofNat n k - Fin.ofNat n (k - (p_nat + 1)) = Fin.ofNat n (p_nat + 1) := by
              apply Fin.ext
              rw [Fin.val_sub, hv_val_ofNat k (by omega), hv_val_ofNat (k - (p_nat + 1)) (by omega),
                hv_val_ofNat (p_nat + 1) (by omega),
                show n - (k - (p_nat + 1)) + k = (p_nat + 1) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : p_nat + 1 < n)]
            have hP3_end : Fin.ofNat n (k + 1) + Fin.ofNat n (n - 2 - k) = -1 := by
              apply Fin.ext
              rw [Fin.val_add, hn1_val, hv_val_ofNat (k + 1) (by omega),
                hv_val_ofNat (n - 2 - k) (by omega),
                show k + 1 + (n - 2 - k) = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
            let P1' : S.Walk (v (Fin.ofNat n p_nat)) (v 1) := P1.copy rfl (by rw [hP1_end])
            let P2' : S.Walk (v (Fin.ofNat n k)) (v (Fin.ofNat n (p_nat + 1))) :=
              P2.copy rfl (by rw [hP2_end])
            let P3' : S.Walk (v (Fin.ofNat n (k + 1))) (v (-1)) := P3.copy rfl (by rw [hP3_end])
            have hx1 : v 0 ∉ P1'.support := fun hmem ↦ by
              rw [SimpleGraph.Walk.support_copy, mem_support_walkDown] at hmem
              obtain ⟨t, ht, hveq⟩ := hmem
              have hinj := congrArg Fin.val (v.injective hveq)
              rw [Fin.val_zero, Fin.val_sub, hv_val_ofNat p_nat (by omega),
                hv_val_ofNat t (by omega), show n - t + p_nat = (p_nat - t) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hinj
              omega
            have hx2 : v 0 ∉ P2'.support := fun hmem ↦ by
              rw [SimpleGraph.Walk.support_copy, mem_support_walkDown] at hmem
              obtain ⟨t, ht, hveq⟩ := hmem
              have hinj := congrArg Fin.val (v.injective hveq)
              rw [Fin.val_zero, Fin.val_sub, hv_val_ofNat k (by omega),
                hv_val_ofNat t (by omega), show n - t + k = (k - t) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hinj
              omega
            have hx3 : v 0 ∉ P3'.support := fun hmem ↦ by
              rw [SimpleGraph.Walk.support_copy, mem_support_walkUp] at hmem
              obtain ⟨t, ht, hveq⟩ := hmem
              have hinj := congrArg Fin.val (v.injective hveq)
              rw [Fin.val_zero, Fin.val_add, hv_val_ofNat (k + 1) (by omega),
                hv_val_ofNat t (by omega), Nat.mod_eq_of_lt (by omega)] at hinj
              omega
            have hdisj12 : P1'.support.Disjoint P2'.support := fun w hw1 hw2 ↦ by
              rw [SimpleGraph.Walk.support_copy, mem_support_walkDown] at hw1 hw2
              obtain ⟨t1, ht1, hveq1⟩ := hw1
              obtain ⟨t2, ht2, hveq2⟩ := hw2
              have hinj := congrArg Fin.val (v.injective (hveq1.symm.trans hveq2))
              rw [Fin.val_sub, Fin.val_sub, hv_val_ofNat p_nat (by omega),
                hv_val_ofNat t1 (by omega), hv_val_ofNat k (by omega),
                hv_val_ofNat t2 (by omega), show n - t1 + p_nat = (p_nat - t1) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : p_nat - t1 < n),
                show n - t2 + k = (k - t2) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : k - t2 < n)] at hinj
              omega
            have hdisj23 : P2'.support.Disjoint P3'.support := fun w hw2 hw3 ↦ by
              rw [SimpleGraph.Walk.support_copy, mem_support_walkDown] at hw2
              rw [SimpleGraph.Walk.support_copy, mem_support_walkUp] at hw3
              obtain ⟨t2, ht2, hveq2⟩ := hw2
              obtain ⟨t3, ht3, hveq3⟩ := hw3
              have hinj := congrArg Fin.val (v.injective (hveq2.symm.trans hveq3))
              rw [Fin.val_sub, Fin.val_add, hv_val_ofNat k (by omega),
                hv_val_ofNat t2 (by omega), hv_val_ofNat (k + 1) (by omega),
                hv_val_ofNat t3 (by omega), show n - t2 + k = (k - t2) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k - t2 < n),
                Nat.mod_eq_of_lt (by omega : k + 1 + t3 < n)] at hinj
              omega
            have hdisj13 : P1'.support.Disjoint P3'.support := fun w hw1 hw3 ↦ by
              rw [SimpleGraph.Walk.support_copy, mem_support_walkDown] at hw1
              rw [SimpleGraph.Walk.support_copy, mem_support_walkUp] at hw3
              obtain ⟨t1, ht1, hveq1⟩ := hw1
              obtain ⟨t3, ht3, hveq3⟩ := hw3
              have hinj := congrArg Fin.val (v.injective (hveq1.symm.trans hveq3))
              rw [Fin.val_sub, Fin.val_add, hv_val_ofNat p_nat (by omega),
                hv_val_ofNat t1 (by omega), hv_val_ofNat (k + 1) (by omega),
                hv_val_ofNat t3 (by omega), show n - t1 + p_nat = (p_nat - t1) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : p_nat - t1 < n),
                Nat.mod_eq_of_lt (by omega : k + 1 + t3 < n)] at hinj
              omega
            let P12 : S.Walk (v (Fin.ofNat n p_nat)) (v (Fin.ofNat n (p_nat + 1))) :=
              P1'.append (.cons hadj_1k P2')
            have hP1'_path : P1'.IsPath := by simpa [P1'] using hP1_path
            have hP2'_path : P2'.IsPath := by simpa [P2'] using hP2_path
            have hP12_path : P12.IsPath := by
              dsimp only [P12]
              rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
                SimpleGraph.Walk.support_cons, List.tail_cons]
              exact List.Nodup.append hP1'_path.support_nodup hP2'_path.support_nodup hdisj12
            have hx12 : v 0 ∉ P12.support := by
              dsimp only [P12]
              rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons,
                List.mem_append]
              rintro (h1 | h2)
              · exact hx1 h1
              · exact hx2 h2
            have hdisj12_3 : P12.support.Disjoint P3'.support := by
              intro w hw12 hw3
              dsimp only [P12] at hw12
              rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons,
                List.mem_append] at hw12
              rcases hw12 with hw1 | hw2
              · exact hdisj13 hw1 hw3
              · exact hdisj23 hw2 hw3
            have hsp12_3 : ∀ w : V(G), w = v 0 ∨ w ∈ P12.support ∨ w ∈ P3'.support := fun w ↦ by
              obtain ⟨m, rfl⟩ := v.surjective w
              rcases Nat.eq_zero_or_pos m.1 with hm0 | hmpos
              · exact .inl (congrArg v (Fin.ext hm0))
              · right
                have hm_eq : m = Fin.ofNat n m.1 := Fin.ext (Nat.mod_eq_of_lt m.isLt).symm
                rw [hm_eq]
                by_cases hmp : m.1 ≤ p_nat
                · left; dsimp only [P12]
                  rw [SimpleGraph.Walk.support_append]
                  apply List.mem_append_left
                  rw [SimpleGraph.Walk.support_copy, mem_support_walkDown]
                  refine ⟨p_nat - m.1, by omega, ?_⟩
                  congr 1; apply Fin.ext
                  rw [Fin.val_sub, hv_val_ofNat p_nat (by omega), hv_val_ofNat m.1 (by omega),
                    hv_val_ofNat (p_nat - m.1) (by omega),
                    show n - (p_nat - m.1) + p_nat = m.1 + n by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
                · by_cases hmk : m.1 ≤ k
                  · left; dsimp only [P12]
                    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
                      List.tail_cons]
                    apply List.mem_append_right
                    rw [SimpleGraph.Walk.support_copy, mem_support_walkDown]
                    refine ⟨k - m.1, by omega, ?_⟩
                    congr 1; apply Fin.ext
                    rw [Fin.val_sub, hv_val_ofNat k (by omega), hv_val_ofNat m.1 (by omega),
                      hv_val_ofNat (k - m.1) (by omega),
                      show n - (k - m.1) + k = m.1 + n by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)]
                  · right
                    rw [SimpleGraph.Walk.support_copy, mem_support_walkUp]
                    refine ⟨m.1 - (k + 1), by omega, ?_⟩
                    congr 1; apply Fin.ext
                    rw [Fin.val_add, hv_val_ofNat (k + 1) (by omega), hv_val_ofNat m.1 (by omega),
                      hv_val_ofNat (m.1 - (k + 1)) (by omega),
                      show k + 1 + (m.1 - (k + 1)) = m.1 by omega, Nat.mod_eq_of_lt (by omega)]
            obtain ⟨T, hT_path, hT_v0, hT_span⟩ := hjoin_two P12 P3' hP12_path
              (by simpa [P3'] using hP3_path) hx12 hx3 hdisj12_3 hsp12_3 hadj_p1k1
            exact hclose_from_path_1_n (Fin.ofNat n p_nat) (-1) T hT_path hT_v0 hT_span
              (Or.inl ⟨rfl, rfl⟩)
          · have hvp1_adj0 : S.Adj (v 0) (v (Fin.ofNat n (p_nat + 1))) := by
              have hk1 : Fin.ofNat n ((n - 1) + 1) = 0 := by
                apply Fin.ext
                simp only [Fin.val_ofNat, Fin.val_zero, show n - 1 + 1 = n by omega, Nat.mod_self]
              rw [hk1] at hadj_p1k1
              exact hadj_p1k1.symm
            obtain ⟨ep1, fp1, hep1fp1_ne, hep1, hfp1, hep1fp1_adj⟩ :=
              ((adjDynamicGraph_adj G H c (v 0) (v (Fin.ofNat n (p_nat + 1)))).mp hvp1_adj0).2
            have hp1_not_in_A : ¬ (p_nat + 1 ∈ A_idx) := fun hmem ↦ by
              have hle := Finset.le_max' A_idx (p_nat + 1) hmem
              omega
            have hP_ep1_ne_g : P ⟨ep1, hep1.inc_left⟩ ≠ P ⟨g, hg_inc⟩ := by
              intro hEq
              by_cases hp1_lt : p_nat + 1 < n - 1
              · apply hp1_not_in_A
                refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, hp1_lt⟩,
                  ep1, hep1.inc_left, hep1, hEq.symm ▸ hg_c1, hEq.symm ▸ hg_c2⟩
              · have hpn1_eq : Fin.ofNat n (p_nat + 1) = -1 := by
                  apply Fin.ext
                  rw [hn1_val, hv_val_ofNat (p_nat + 1) (by omega)]
                  omega
                rcases hsub2 ep1 hep1.inc_left (Or.inr (hpn1_eq ▸ hep1)) with ha | hb
                · exact hg_c1 (hEq.symm.trans ha)
                · exact hg_c2 (hEq.symm.trans hb)
            have hP_fp1_ne_g : P ⟨fp1, hfp1.inc_left⟩ ≠ P ⟨g, hg_inc⟩ := by
              intro hEq
              by_cases hp1_lt : p_nat + 1 < n - 1
              · apply hp1_not_in_A
                refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, hp1_lt⟩,
                  fp1, hfp1.inc_left, hfp1, hEq.symm ▸ hg_c1, hEq.symm ▸ hg_c2⟩
              · have hpn1_eq : Fin.ofNat n (p_nat + 1) = -1 := by
                  apply Fin.ext
                  rw [hn1_val, hv_val_ofNat (p_nat + 1) (by omega)]
                  omega
                rcases hsub2 fp1 hfp1.inc_left (Or.inr (hpn1_eq ▸ hfp1)) with ha | hb
                · exact hg_c1 (hEq.symm.trans ha)
                · exact hg_c2 (hEq.symm.trans hb)
            have hg_ep1 : H.Adj (c g) (c ep1) :=
              ((hpair ⟨g, hg_inc⟩ ⟨ep1, hep1.inc_left⟩).mpr hP_ep1_ne_g.symm).2
            have hg_fp1 : H.Adj (c g) (c fp1) :=
              ((hpair ⟨g, hg_inc⟩ ⟨fp1, hfp1.inc_left⟩).mpr hP_fp1_ne_g.symm).2
            let P1 := walkDown v hc (Fin.ofNat n p_nat) (p_nat - 1)
            let P2 := walkDown v hc (Fin.ofNat n (n - 1)) (n - 2 - p_nat)
            have hP1_path : P1.IsPath :=
              isPath_walkDown v hc (Fin.ofNat n p_nat) (p_nat - 1) (by omega)
            have hP2_path : P2.IsPath :=
              isPath_walkDown v hc (Fin.ofNat n (n - 1)) (n - 2 - p_nat) (by omega)
            have hP1_end : Fin.ofNat n p_nat - Fin.ofNat n (p_nat - 1) = 1 := by
              apply Fin.ext
              rw [Fin.val_sub, h1_val, hv_val_ofNat p_nat (by omega),
                hv_val_ofNat (p_nat - 1) (by omega),
                show n - (p_nat - 1) + p_nat = 1 + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : 1 < n)]
            have hP2_end : Fin.ofNat n (n - 1) - Fin.ofNat n (n - 2 - p_nat) =
                Fin.ofNat n (p_nat + 1) := by
              apply Fin.ext
              rw [Fin.val_sub, hv_val_ofNat (n - 1) (by omega),
                hv_val_ofNat (n - 2 - p_nat) (by omega), hv_val_ofNat (p_nat + 1) (by omega),
                show n - (n - 2 - p_nat) + (n - 1) = (p_nat + 1) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : p_nat + 1 < n)]
            let P1' : S.Walk (v (Fin.ofNat n p_nat)) (v 1) := P1.copy rfl (by rw [hP1_end])
            let P2' : S.Walk (v (Fin.ofNat n (n - 1))) (v (Fin.ofNat n (p_nat + 1))) :=
              P2.copy rfl (by rw [hP2_end])
            have hx1 : v 0 ∉ P1'.support := fun hmem ↦ by
              rw [SimpleGraph.Walk.support_copy, mem_support_walkDown] at hmem
              obtain ⟨t, ht, hveq⟩ := hmem
              have hinj := congrArg Fin.val (v.injective hveq)
              rw [Fin.val_zero, Fin.val_sub, hv_val_ofNat p_nat (by omega),
                hv_val_ofNat t (by omega), show n - t + p_nat = (p_nat - t) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hinj
              omega
            have hx2 : v 0 ∉ P2'.support := fun hmem ↦ by
              rw [SimpleGraph.Walk.support_copy, mem_support_walkDown] at hmem
              obtain ⟨t, ht, hveq⟩ := hmem
              have hinj := congrArg Fin.val (v.injective hveq)
              rw [Fin.val_zero, Fin.val_sub, hv_val_ofNat (n - 1) (by omega),
                hv_val_ofNat t (by omega), show n - t + (n - 1) = (n - 1 - t) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hinj
              omega
            have hdisj12 : P1'.support.Disjoint P2'.support := fun w hw1 hw2 ↦ by
              rw [SimpleGraph.Walk.support_copy, mem_support_walkDown] at hw1 hw2
              obtain ⟨t1, ht1, hveq1⟩ := hw1
              obtain ⟨t2, ht2, hveq2⟩ := hw2
              have hinj := congrArg Fin.val (v.injective (hveq1.symm.trans hveq2))
              rw [Fin.val_sub, Fin.val_sub, hv_val_ofNat p_nat (by omega),
                hv_val_ofNat t1 (by omega), hv_val_ofNat (n - 1) (by omega),
                hv_val_ofNat t2 (by omega), show n - t1 + p_nat = (p_nat - t1) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : p_nat - t1 < n),
                show n - t2 + (n - 1) = (n - 1 - t2) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : n - 1 - t2 < n)] at hinj
              omega
            have hsp12 : ∀ w : V(G), w = v 0 ∨ w ∈ P1'.support ∨ w ∈ P2'.support :=
              hspan_interval P1' P2' fun m hm1 hmn ↦ by
                by_cases hmp : m ≤ p_nat
                · left
                  rw [SimpleGraph.Walk.support_copy, mem_support_walkDown]
                  refine ⟨p_nat - m, by omega, ?_⟩
                  congr 1; apply Fin.ext
                  rw [Fin.val_sub, hv_val_ofNat p_nat (by omega), hv_val_ofNat m (by omega),
                    hv_val_ofNat (p_nat - m) (by omega),
                    show n - (p_nat - m) + p_nat = m + n by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
                · right
                  rw [SimpleGraph.Walk.support_copy, mem_support_walkDown]
                  refine ⟨n - 1 - m, by omega, ?_⟩
                  congr 1; apply Fin.ext
                  rw [Fin.val_sub, hv_val_ofNat (n - 1) (by omega), hv_val_ofNat m (by omega),
                    hv_val_ofNat (n - 1 - m) (by omega),
                    show n - (n - 1 - m) + (n - 1) = m + n by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
            obtain ⟨T, hT_path, hT_v0, hT_span⟩ := hjoin_two P1' P2'
              (by simpa [P1'] using hP1_path) (by simpa [P2'] using hP2_path)
              hx1 hx2 hdisj12 hsp12 hadj_1k
            have hne_pp1 : v (Fin.ofNat n p_nat) ≠ v (Fin.ofNat n (p_nat + 1)) := fun h ↦ by
              have hinj := congrArg Fin.val (v.injective h)
              rw [hv_val_ofNat p_nat (by omega), hv_val_ofNat (p_nat + 1) (by omega)] at hinj
              omega
            exact close_path_to_hCycle_via_triangle G H c hcm hne_pp1 hg_link_ofNat hep1 hfp1
              hep1fp1_ne hep1fp1_adj hg_ep1 hg_fp1 hT_path hT_v0 hT_span
        · push Not at hsub1 hsub2_k
          have hne_1p1 : v 1 ≠ v (Fin.ofNat n (p_nat + 1)) := fun h ↦ by
            have hinj := congrArg Fin.val (v.injective h)
            rw [h1_val, hv_val_ofNat (p_nat + 1) (by omega)] at hinj
            omega
          have hore_sum := hore (v 1) (v (Fin.ofNat n (p_nat + 1))) hne_1p1 hsubA
          have : Fintype V(G) := Fintype.ofEquiv (Fin n) v
          rw [← degree_adjDynamicGraph G H c (v 1),
            ← degree_adjDynamicGraph G H c (v (Fin.ofNat n (p_nat + 1)))] at hore_sum
          let N1 := Finset.univ.filter fun m : Fin n ↦ S.Adj (v 1) (v m)
          let N2 := Finset.univ.filter fun m : Fin n ↦ S.Adj (v (Fin.ofNat n (p_nat + 1))) (v m)
          have hdeg1 : S.degree (v 1) = N1.card := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun w _ ↦ v.symm w) ?_ ?_ ?_
            · intro w hw
              rw [SimpleGraph.mem_neighborFinset] at hw
              simpa [N1] using hw
            · intro w₁ _ w₂ _ h
              exact v.symm.injective h
            · intro m hm
              simp only [N1, Finset.mem_filter, Finset.mem_univ, true_and] at hm
              refine ⟨v m, ?_, by simp⟩
              rw [SimpleGraph.mem_neighborFinset]
              exact hm
          have hdeg2 : S.degree (v (Fin.ofNat n (p_nat + 1))) = N2.card := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun w _ ↦ v.symm w) ?_ ?_ ?_
            · intro w hw
              rw [SimpleGraph.mem_neighborFinset] at hw
              simpa [N2] using hw
            · intro w₁ _ w₂ _ h
              exact v.symm.injective h
            · intro m hm
              simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and] at hm
              refine ⟨v m, ?_, by simp⟩
              rw [SimpleGraph.mem_neighborFinset]
              exact hm
          let φ (m : Fin n) : Fin n :=
            if 2 ≤ m.1 ∧ m.1 < p_nat then Fin.ofNat n (m.1 + 1)
            else if m.1 = p_nat then Fin.ofNat n (p_nat + 1)
            else if m.1 = (p_nat + 2) % n then 1
            else if p_nat + 3 ≤ m.1 then Fin.ofNat n (m.1 - 1)
            else if m.1 = 0 then Fin.ofNat n (n - 1)
            else 0
          let ψ (y : Fin n) : Fin n :=
            if y.1 = 1 then Fin.ofNat n (p_nat + 2)
            else if 3 ≤ y.1 ∧ y.1 ≤ p_nat then Fin.ofNat n (y.1 - 1)
            else if y.1 = p_nat + 1 then Fin.ofNat n p_nat
            else if p_nat + 2 ≤ y.1 ∧ y.1 ≤ n - 2 then Fin.ofNat n (y.1 + 1)
            else 0
          have hψ_φ : ∀ m ∈ N2, ψ (φ m) = m := by
            intro m hm
            simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and] at hm
            have hm1 : m.1 ≠ 1 := fun h ↦ by
              have hmeq : m = 1 := Fin.ext (h.trans h1_val.symm)
              exact hsubA ((hmeq ▸ hm).symm)
            have hmp1 : m.1 ≠ p_nat + 1 := fun h ↦ by
              have hmeq : m = Fin.ofNat n (p_nat + 1) :=
                Fin.ext (h.trans (hv_val_ofNat (p_nat + 1) (by omega)).symm)
              exact (S.irrefl : ¬ S.Adj _ _) (hmeq ▸ hm)
            have hm_lt := m.isLt
            dsimp only [φ]
            split_ifs with h1 h2 h3 h4 h5
            · dsimp only [ψ]
              have hv : (Fin.ofNat n (m.1 + 1)).1 = m.1 + 1 := hv_val_ofNat (m.1 + 1) (by omega)
              split_ifs <;> try omega
              exact Fin.ext (by rw [hv_val_ofNat _ (by omega), hv, Nat.add_sub_cancel])
            · dsimp only [ψ]
              have hv : (Fin.ofNat n (p_nat + 1)).1 = p_nat + 1 :=
                hv_val_ofNat (p_nat + 1) (by omega)
              split_ifs <;> try omega
              exact Fin.ext (by rw [hv_val_ofNat _ (by omega), h2])
            · dsimp only [ψ]
              split_ifs
              exact Fin.ext (by simp only [Fin.val_ofNat]; exact h3.symm)
            · dsimp only [ψ]
              have hv : (Fin.ofNat n (m.1 - 1)).1 = m.1 - 1 := hv_val_ofNat (m.1 - 1) (by omega)
              split_ifs <;> try omega
              exact Fin.ext (by
                rw [hv_val_ofNat _ (by omega), hv, show m.1 - 1 + 1 = m.1 by omega])
            · dsimp only [ψ]
              have hp2_lt : p_nat + 2 < n := by
                by_contra hge
                have heq : p_nat = n - 2 := by omega
                apply h3
                rw [h5, heq, show n - 2 + 2 = n by omega, Nat.mod_self]
              have hv : (Fin.ofNat n (n - 1)).1 = n - 1 := hv_val_ofNat (n - 1) (by omega)
              split_ifs <;> try omega
              exact Fin.ext (by rw [Fin.val_zero, h5])
            · exfalso
              by_cases hp2_lt : p_nat + 2 < n
              · have hmod : (p_nat + 2) % n = p_nat + 2 := Nat.mod_eq_of_lt hp2_lt
                omega
              · have heq : p_nat = n - 2 := by omega
                have hmod : (p_nat + 2) % n = 0 := by
                  rw [heq, show n - 2 + 2 = n by omega, Nat.mod_self]
                omega
          have hφ_inj : ∀ a ∈ N2, ∀ b ∈ N2, φ a = φ b → a = b := fun a ha b hb heq ↦ by
            rw [← hψ_φ a ha, ← hψ_φ b hb, heq]
          have hφ_not_N1 : ∀ m ∈ N2, φ m ∉ N1 := by
            intro m hm hm1
            simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and] at hm
            simp only [N1, Finset.mem_filter, Finset.mem_univ, true_and] at hm1
            have hm1_ne : m.1 ≠ 1 := fun h ↦ by
              have hmeq : m = 1 := Fin.ext (h.trans h1_val.symm)
              exact hsubA ((hmeq ▸ hm).symm)
            have hmp1_ne : m.1 ≠ p_nat + 1 := fun h ↦ by
              have hmeq : m = Fin.ofNat n (p_nat + 1) :=
                Fin.ext (h.trans (hv_val_ofNat (p_nat + 1) (by omega)).symm)
              exact (S.irrefl : ¬ S.Adj _ _) (hmeq ▸ hm)
            have hm_lt := m.isLt
            dsimp only [φ] at hm1
            split_ifs at hm1 with h1 h2 h3 h4 h5
            · have hm_eq : Fin.ofNat n (m.1 + 1 - 1) = m := by
                apply Fin.ext
                rw [hv_val_ofNat _ (by omega), Nat.add_sub_cancel]
              refine hsub1 (m.1 + 1) (by omega) (by omega) hm1 ?_
              rwa [hm_eq]
            · exact hsubA hm1
            · exact (S.irrefl : ¬ S.Adj (v 1) (v 1)) hm1
            · have hm1_eq : Fin.ofNat n ((m.1 - 1) + 1) = m := by
                apply Fin.ext
                rw [hv_val_ofNat ((m.1 - 1) + 1) (by omega), show m.1 - 1 + 1 = m.1 by omega]
              refine hsub2_k (m.1 - 1) (by omega) (by omega) hm1 ?_
              rwa [hm1_eq]
            · have hm_eq : m = 0 := Fin.ext h5
              have hm0_eq : Fin.ofNat n ((n - 1) + 1) = 0 := by
                apply Fin.ext
                simp only [Fin.val_ofNat, Fin.val_zero, show n - 1 + 1 = n by omega, Nat.mod_self]
              refine hsub2_k (n - 1) (by
                by_contra hlt
                have heq : p_nat = n - 2 := by omega
                apply h3
                rw [h5, heq, show n - 2 + 2 = n by omega, Nat.mod_self]) (le_refl _) hm1 ?_
              rwa [hm0_eq, ← hm_eq]
            · by_cases hp2_lt : p_nat + 2 < n
              · have hmod : (p_nat + 2) % n = p_nat + 2 := Nat.mod_eq_of_lt hp2_lt
                omega
              · have heq : p_nat = n - 2 := by omega
                have hmod : (p_nat + 2) % n = 0 := by
                  rw [heq, show n - 2 + 2 = n by omega, Nat.mod_self]
                omega
          have hcard_disj : N1.card + N2.card ≤ n := by
            have himg_eq : (N2.image φ).card = N2.card := Finset.card_image_of_injOn hφ_inj
            have hdisj_N : Disjoint N1 (N2.image φ) := by
              rw [Finset.disjoint_right]
              intro y hy hy1
              obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
              exact hφ_not_N1 m hm hy1
            have hunion : (N1 ∪ N2.image φ).card ≤ Fintype.card (Fin n) :=
              Finset.card_le_univ _
            rw [Finset.card_union_of_disjoint hdisj_N, himg_eq, Fintype.card_fin] at hunion
            exact hunion
          change n + 1 ≤ S.degree (v 1) + S.degree (v (Fin.ofNat n (p_nat + 1))) at hore_sum
          rw [hdeg1, hdeg2] at hore_sum
          omega

/-- **Dynamic Ore theorem for spanning `H`-cycles under `IsAdjDynamicEdgeSet`**: if `G` is
finite, every `auxGraph G H c u` is complete `k_u`-partite (`2 ≤ k_u`), some vertex `x₀ ∈ V(G)`
satisfies `3 ≤ k_{x₀}`, and every pair of distinct vertices not joined by an adjacent-dynamic
edge set satisfies `V(G).ncard + 1 ≤ adjDynamicDegree G H c u + adjDynamicDegree G H c v`, then
`G` admits a spanning `H`-cycle (`0` changes). -/
theorem hamiltonianHCycle_of_ore_k3_adjDynamic {V E C : Type*} (G : Graph V E) [G.Loopless]
    (H : LoopedGraph C) (c : E(G) → C) [Finite V(G)]
    (hpart : ∀ u ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c u) k)
    (hk₃ : ∃ x₀ ∈ V(G), ∃ k ≥ 3, IsCompleteKPartite (auxGraph G H c x₀) k)
    (hore : ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → ¬ IsAdjDynamicEdgeSet G H c u v →
      V(G).ncard + 1 ≤ adjDynamicDegree G H c u + adjDynamicDegree G H c v) :
    ∃ (u : V) (W : G.Walk u u), isHCycle W H c ∧ ∀ w ∈ V(G), w ∈ W.support := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  have hV : V(G).Nonempty := let ⟨x₀, hx₀, _⟩ := hk₃; ⟨x₀, hx₀⟩
  have hcard2 := two_le_card_of_kPartite G H c hV hpart
  rcases hcard2.eq_or_lt with h2 | h3
  · exact two_vertex_hCycle_adjDynamic G H c h2.symm fun u hu v hv huv hnot ↦ by
      have := hore u hu v hv huv hnot
      omega
  · let S := adjDynamicGraph G H c
    have hcm := isCompleteMultipartite_of_forall_kPartite hpart
    have hS_ore : ∀ ⦃u v : V(G)⦄, u ≠ v → ¬ S.Adj u v →
        Fintype.card V(G) + 1 ≤ S.degree u + S.degree v := by
      intro u v huv hnot
      have hnot_dyn : ¬ IsAdjDynamicEdgeSet G H c u.1 v.1 := fun hd ↦
        hnot ((adjDynamicGraph_adj G H c u v).mpr ⟨huv, hd⟩)
      rw [degree_adjDynamicGraph G H c u, degree_adjDynamicGraph G H c v,
        ← ncard_vertexSet_eq_fintypeCard G]
      exact hore u.1 u.2 v.1 v.2 (fun h ↦ huv (Subtype.ext h)) hnot_dyn
    have hS_ham : S.IsHamiltonian := SimpleGraph.isHamiltonian_of_ore h3 fun u v huv hnot ↦ by
      have := hS_ore huv hnot
      omega
    obtain ⟨x₀, hx₀, k₀, hk₀_ge, hk₀_part⟩ := hk₃
    let v₀ : V(G) := ⟨x₀, hx₀⟩
    have hnt : Nontrivial V(G) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨Cy, hCy⟩ := hS_ham.exists_isHamiltonianCycle v₀
    let n := Fintype.card V(G)
    have hn_pos : 0 < n := by omega
    have : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
    have hn_eq : Fintype.card V(G) = n := rfl
    let v : Fin n ≃ V(G) := getVertEquivOfIsHamiltonianCycle hCy hn_eq
    have hc : ∀ j : Fin n, S.Adj (v j) (v (j + 1)) :=
      fun j ↦ adj_getVertEquivOfIsHamiltonianCycle hCy hn_eq h3 j
    have hv0 : v 0 = v₀ := by simp [v, getVertEquivOfIsHamiltonianCycle]
    have hk₀_v0 : ∃ k ≥ 3, IsCompleteKPartite (auxGraph G H c (v 0).1) k :=
      ⟨k₀, hk₀_ge, by change IsCompleteKPartite (auxGraph G H c v₀.1) k₀ at hk₀_part; rwa [hv0]⟩
    refine exists_k3_cycle_step_via_bridges G H c hcm h3 v hc (fun u w huw hnot ↦ ?_) hk₀_v0
    rw [← degree_adjDynamicGraph G H c u, ← degree_adjDynamicGraph G H c w]
    exact hS_ore huw hnot

/-- **Dynamic Ore theorem for spanning `H`-cycles** when `H` is loopless and complete
multipartite, phrased directly in terms of `IsDynamicEdgeSet` and `dynamicDegree`. -/
theorem hamiltonianHCycle_of_ore_k3_loopless_completeMultipartite {V E C : Type*}
    (G : Graph V E) [G.Loopless] (H : LoopedGraph C) (hloop : H.loopSet = ∅)
    (hcm : H.toSimpleGraph.IsCompleteMultipartite) (c : E(G) → C) [Finite V(G)]
    (hpart : ∀ u ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c u) k)
    (hk₃ : ∃ x₀ ∈ V(G), ∃ k ≥ 3, IsCompleteKPartite (auxGraph G H c x₀) k)
    (hore : ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → ¬ IsDynamicEdgeSet G H c u v →
      V(G).ncard + 1 ≤ dynamicDegree G H c u + dynamicDegree G H c v) :
    ∃ (u : V) (W : G.Walk u u), isHCycle W H c ∧ ∀ w ∈ V(G), w ∈ W.support := by
  have hore' : ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → ¬ IsAdjDynamicEdgeSet G H c u v →
      V(G).ncard + 1 ≤ adjDynamicDegree G H c u + adjDynamicDegree G H c v := by
    intro u hu v hv huv hnot
    rw [← dynamicDegree_eq_adjDynamicDegree H hloop hcm c u,
      ← dynamicDegree_eq_adjDynamicDegree H hloop hcm c v]
    rw [← isDynamicEdgeSet_iff_isAdjDynamicEdgeSet_of_loopless_completeMultipartite H hloop hcm]
      at hnot
    exact hore u hu v hv huv hnot
  exact hamiltonianHCycle_of_ore_k3_adjDynamic G H c hpart hk₃ hore'

end DynamicOrePartB

end Papers.arxiv_2303_02548
