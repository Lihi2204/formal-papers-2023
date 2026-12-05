module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Porupsánszki, "On edge-girth-regular
   graphs: lower bounds and new families", arXiv:2305.17014, https://arxiv.org/abs/2305.17014.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17014.EdgeDistSpheres
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.Real.Basic

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Even-Girth and Bipartite DFJR Lower Bounds for Edge-Girth-Regular Graphs

This module formalizes the even-girth and bipartite cases of Theorem 1.3 (the
Drglin–Filipovski–Jajcay–Raiman lower bounds) in Lean under standard Lean axioms, both via
natural ceiling division (`⌈/⌉`) and via real ceilings (`⌈·⌉₊`), together with the non-degenerate
extremal benchmark witness $K_{3,3} \in \mathrm{egr}(6, 3, 4, 4)$.

## Main declarations

- **Even-girth and bipartite DFJR lower bounds (Theorem 1.3)**:
  `Papers.arxiv_2305_17014.IsEGR.card_interedges_edgeDistSphere_half`,
  `Papers.arxiv_2305_17014.IsEGR.card_interedges_edgeDistSphere_half_succ`,
  `Papers.arxiv_2305_17014.IsEGR.lam_le_pow_half_of_even`,
  `Papers.arxiv_2305_17014.IsEGR.dfjr_even_le_order`,
  `Papers.arxiv_2305_17014.dfjr_even_le_extremalOrder`,
  `Papers.arxiv_2305_17014.IsBipartiteEGR.dfjr_bipartite_le_order`,
  `Papers.arxiv_2305_17014.dfjr_bipartite_le_extremalBipartiteOrder`,
  `Papers.arxiv_2305_17014.IsEGR.dfjr_even_real_ceil_le_order`,
  `Papers.arxiv_2305_17014.dfjr_even_real_ceil_le_extremalOrder`,
  `Papers.arxiv_2305_17014.IsBipartiteEGR.dfjr_bipartite_real_ceil_le_order`,
  `Papers.arxiv_2305_17014.dfjr_bipartite_real_ceil_le_extremalBipartiteOrder`.
- **Non-degenerate extremal benchmark witness**:
  `Papers.arxiv_2305_17014.isBipartiteEGR_completeBipartiteGraph_fin_three`,
  `Papers.arxiv_2305_17014.isExtremalBipartiteEGR_completeBipartiteGraph_fin_three`,
  `Papers.arxiv_2305_17014.extremalBipartiteOrder_three_four_four`.

## Source correspondence

Corresponds to `main.tex` (`\label{one}`, lines 55–69):
- Theorem 1.3 (`\label{lowerbound}`, even girth and bipartite, lines 56–65):
  `IsEGR.dfjr_even_le_order`, `dfjr_even_le_extremalOrder`,
  `IsBipartiteEGR.dfjr_bipartite_le_order`, `dfjr_bipartite_le_extremalBipartiteOrder`,
  `IsEGR.dfjr_even_real_ceil_le_order`, `dfjr_even_real_ceil_le_extremalOrder`,
  `IsBipartiteEGR.dfjr_bipartite_real_ceil_le_order`,
  `dfjr_bipartite_real_ceil_le_extremalBipartiteOrder`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset
open SimpleGraph

namespace Papers.arxiv_2305_17014

/-! ### 1. Even-Girth and Bipartite DFJR Lower Bounds -/

section EvenDFJR

private lemma no_backtrack_of_edge_walk {V : Type*} {G : SimpleGraph V}
    {u v a b : V} {m : ℕ} (hm : 1 ≤ m) {p : G.Walk u a} {q : G.Walk v b}
    (hp : p.IsPath) (hq : q.IsPath) (hpl : p.length = m) (hql : q.length = m)
    (huv : G.Adj u v) (hab : G.Adj a b)
    (hva : G.edist v a = m + 1)
    (hub : G.edist u b = m + 1) :
    ∀ i, i + 2 ≤ (Walk.cons huv.symm ((p.concat hab).append q.reverse)).length →
      (Walk.cons huv.symm ((p.concat hab).append q.reverse)).getVert i ≠
        (Walk.cons huv.symm ((p.concat hab).append q.reverse)).getVert (i + 2) := by
  intro i hi heq
  let w0 := (p.concat hab).append q.reverse
  let w := Walk.cons huv.symm w0
  have hlen_w0 : w0.length = 2 * m + 1 := by
    simp only [w0, Walk.length_append, Walk.length_concat, Walk.length_reverse, hpl, hql]; omega
  have hlen_w : w.length = 2 * m + 2 := by
    simp only [w, Walk.length_cons, hlen_w0]
  have hi_w : i + 2 ≤ 2 * m + 2 := by
    have hi' : i + 2 ≤ (Walk.cons huv.symm ((p.concat hab).append q.reverse)).length := hi
    rw [Walk.length_cons, Walk.length_append, Walk.length_concat, Walk.length_reverse,
      hpl, hql] at hi'
    omega
  have hp_cat_len : (p.concat hab).length = m + 1 := by simp [hpl]
  have h_le_p : ∀ j ≤ m, w.getVert (j + 1) = p.getVert j := fun j hj ↦ by
    rw [show w = Walk.cons huv.symm w0 from rfl, Walk.getVert_cons w0 huv.symm (by omega),
      Nat.add_sub_cancel, show w0 = (p.concat hab).append q.reverse from rfl,
      Walk.getVert_append', ite_eq_left_iff.mpr (by intro hnot; omega), Walk.concat_eq_append,
      Walk.getVert_append', ite_eq_left_iff.mpr (by intro hnot; omega)]
  have h_a : w.getVert (m + 1) = a := by
    rw [h_le_p m le_rfl, ← hpl, Walk.getVert_length]
  have h_b : w.getVert (m + 2) = b := by
    rw [show m + 2 = (m + 1) + 1 by omega,
      show w = Walk.cons huv.symm w0 from rfl, Walk.getVert_cons w0 huv.symm (by omega),
      Nat.add_sub_cancel, show w0 = (p.concat hab).append q.reverse from rfl,
      Walk.getVert_append', ite_eq_left_iff.mpr (by intro hnot; omega),
      ← hp_cat_len, Walk.getVert_length]
  have h_ge_q : ∀ j ≤ m, w.getVert (m + 2 + j) = q.getVert (m - j) := fun j hj ↦ by
    rw [show m + 2 + j = (m + 1 + j) + 1 by omega,
      show w = Walk.cons huv.symm w0 from rfl, Walk.getVert_cons w0 huv.symm (by omega),
      Nat.add_sub_cancel, show w0 = (p.concat hab).append q.reverse from rfl,
      Walk.getVert_append, ite_eq_right_iff.mpr (by intro hnot; omega),
      hp_cat_len, Nat.add_sub_cancel_left, Walk.getVert_reverse, hql]
  rcases Nat.lt_trichotomy (i + 2) (m + 2) with h1 | h1 | h1
  · cases i with
    | zero =>
      have hgv2 : w.getVert 2 = p.getVert 1 := h_le_p 1 hm
      have hgv0 : w.getVert 0 = v := rfl
      rw [hgv0, hgv2] at heq
      have hed_va : G.edist v a ≤ (m - 1 : ℕ) := by
        have h1' := (p.drop 1).edist_le
        have hlen_d : (p.drop 1).length = m - 1 := by rw [Walk.drop_length, hpl]
        rw [hlen_d] at h1'
        exact heq ▸ h1'
      rw [hva] at hed_va
      norm_cast at hed_va
      omega
    | succ k =>
      have hno : p.getVert k = p.getVert (k + 2) := by
        rwa [← h_le_p k (by omega), ← h_le_p (k + 2) (by omega)]
      have hlt1 : k < p.support.length := by rw [Walk.length_support, hpl]; omega
      have hlt2 : k + 2 < p.support.length := by rw [Walk.length_support, hpl]; omega
      have helem : p.support[k] = p.support[k + 2] := by
        rwa [Walk.getVert_eq_support_getElem p (by omega),
          Walk.getVert_eq_support_getElem p (by omega)] at hno
      have hidx := hp.support_nodup.getElem_inj_iff.mp helem
      have : k < k + 2 := by omega
      exact absurd hidx (by omega)
  · have hi_eq : i = m := by omega
    have hgv : p.getVert (m - 1) = b := by
      have hheq : w.getVert i = w.getVert (i + 2) := heq
      rw [← h_le_p (m - 1) (by omega), show m - 1 + 1 = i by omega, hheq,
        show i + 2 = m + 2 by omega, h_b]
    have hed_ub : G.edist u b ≤ (m - 1 : ℕ) := by
      have h1' := (p.take (m - 1)).edist_le
      have hlen_t : (p.take (m - 1)).length = m - 1 := by rw [Walk.take_length, hpl]; omega
      rw [hlen_t] at h1'
      exact hgv ▸ h1'
    rw [hub] at hed_ub
    norm_cast at hed_ub
    omega
  · by_cases hi_eq : i = m + 1
    · have hgv : q.getVert (m - 1) = a := by
        have h1' := h_ge_q 1 hm
        have hheq : w.getVert i = w.getVert (i + 2) := heq
        rw [show m + 2 + 1 = i + 2 by omega] at h1'
        exact h1'.symm.trans (hheq.symm.trans (hi_eq ▸ h_a))
      have hed_va : G.edist v a ≤ (m - 1 : ℕ) := by
        have h1' := (q.take (m - 1)).edist_le
        have hlen_t : (q.take (m - 1)).length = m - 1 := by rw [Walk.take_length, hql]; omega
        rw [hlen_t] at h1'
        exact hgv ▸ h1'
      rw [hva] at hed_va
      norm_cast at hed_va
      omega
    · have hi_ge : m + 2 ≤ i := by omega
      have hno : q.getVert (m - (i - (m + 2))) = q.getVert (m - (i + 2 - (m + 2))) := by
        rw [← h_ge_q (i - (m + 2)) (by omega), ← h_ge_q (i + 2 - (m + 2)) (by omega),
          show m + 2 + (i - (m + 2)) = i by omega,
          show m + 2 + (i + 2 - (m + 2)) = i + 2 by omega]
        exact heq
      have hlt1 : m - (i - (m + 2)) < q.support.length := by
        rw [Walk.length_support, hql]; omega
      have hlt2 : m - (i + 2 - (m + 2)) < q.support.length := by
        rw [Walk.length_support, hql]; omega
      have helem : q.support[m - (i - (m + 2))] = q.support[m - (i + 2 - (m + 2))] := by
        rwa [Walk.getVert_eq_support_getElem q (by omega),
          Walk.getVert_eq_support_getElem q (by omega)] at hno
      have := hq.support_nodup.getElem_inj_iff.mp helem
      omega

private lemma isCycle_of_adj_edgeDistSphere {V : Type*} {G : SimpleGraph V}
    {u v a b : V} {m : ℕ} (hm : 1 ≤ m) (heg : G.egirth = (2 * m + 2 : ℕ))
    {p : G.Walk u a} {q : G.Walk v b} (hp : p.IsPath) (hq : q.IsPath)
    (hpl : p.length = m) (hql : q.length = m)
    (huv : G.Adj u v) (hab : G.Adj a b)
    (hva : G.edist v a = m + 1) (hub : G.edist u b = m + 1) :
    (Walk.cons huv.symm ((p.concat hab).append q.reverse)).IsCycle := by
  let w := Walk.cons huv.symm ((p.concat hab).append q.reverse)
  have hw_len : (w.length : ℕ∞) = G.egirth := by
    rw [heg]
    simp only [w, Walk.length_cons, Walk.length_append, Walk.length_concat, Walk.length_reverse,
      hpl, hql]
    exact_mod_cast (by omega : m + 1 + m + 1 = 2 * m + 2)
  have hno_back := no_backtrack_of_edge_walk hm hp hq hpl hql huv hab hva hub
  have hfirst_last : w.snd ≠ w.penultimate := by
    have hsnd : w.snd = u := by simp [w]
    have hpen : w.penultimate = q.snd := by
      have hqr_not_nil : ¬ q.reverse.Nil := by
        rw [Walk.nil_reverse]
        exact Walk.not_nil_iff_lt_length.mpr (by omega)
      have hw0_not_nil : ¬ ((p.concat hab).append q.reverse).Nil :=
        Walk.not_nil_iff_lt_length.mpr (by rw [Walk.length_append, Walk.length_concat]; omega)
      rw [show w = Walk.cons huv.symm ((p.concat hab).append q.reverse) from rfl,
        Walk.penultimate_cons_of_not_nil huv.symm _ hw0_not_nil,
        penultimate_append_of_not_nil (p.concat hab) hqr_not_nil, Walk.penultimate_reverse]
    intro heq
    cases q with
    | nil => simp at hql; omega
    | @cons _ v' _ hq0 q' =>
      have hq'_len : q'.length = m - 1 := by simp only [Walk.length_cons] at hql; omega
      have hv'_eq : v' = u := by
        simpa [Walk.snd_cons] using (hsnd.symm.trans (heq.trans hpen)).symm
      let q_tail' : G.Walk u b := q'.copy hv'_eq rfl
      let c : G.Walk u u := (p.concat hab).append q_tail'.reverse
      have hc_len : c.length = 2 * m := by
        simp only [c, q_tail', Walk.length_append, Walk.length_concat, Walk.length_reverse,
          Walk.length_copy, hpl, hq'_len]
        omega
      have hw_len_nat : w.length = 2 * m + 2 := by
        simp only [w, Walk.length_cons, Walk.length_append, Walk.length_concat, Walk.length_reverse,
          hpl, hql]
        omega
      have hc_no_back : ∀ i, i + 2 ≤ c.length → c.getVert i ≠ c.getVert (i + 2) := by
        intro i hi heq_i
        have hidx : i + 1 + 2 ≤ w.length := by omega
        have hw_tail : ∀ j ≤ 2 * m, w.getVert (j + 1) = c.getVert j := by
          intro j hj
          rcases le_or_gt (j + 1) (m + 1) with hleft | hright
          · have h1 : w.getVert (j + 1) = (p.concat hab).getVert j := by
              rw [show w = Walk.cons huv.symm
                  ((p.concat hab).append (Walk.cons hq0 q').reverse) from rfl,
                Walk.getVert_cons _ _ (by omega), Nat.add_sub_cancel, Walk.getVert_append',
                ite_eq_left_iff.mpr (by intro hnot; simp [hpl] at hnot; omega)]
            have h2 : c.getVert j = (p.concat hab).getVert j := by
              rw [show c = (p.concat hab).append q_tail'.reverse from rfl, Walk.getVert_append',
                ite_eq_left_iff.mpr (by intro hnot; simp [hpl] at hnot; omega)]
            exact h1.trans h2.symm
          · have h1 : w.getVert (j + 1) = (Walk.cons hq0 q').getVert (2 * m + 1 - j) := by
              rw [show w = Walk.cons huv.symm
                  ((p.concat hab).append (Walk.cons hq0 q').reverse) from rfl,
                Walk.getVert_cons _ _ (by omega), Nat.add_sub_cancel, Walk.getVert_append,
                ite_eq_right_iff.mpr (by intro hnot; simp [hpl] at hnot; omega),
                Walk.length_concat, hpl, Walk.getVert_reverse, hql]
              congr 1; omega
            have h2 : c.getVert j = q_tail'.getVert (2 * m - j) := by
              rw [show c = (p.concat hab).append q_tail'.reverse from rfl, Walk.getVert_append,
                ite_eq_right_iff.mpr (by intro hnot; simp [hpl] at hnot; omega),
                Walk.length_concat, hpl, Walk.getVert_reverse]
              simp only [q_tail', Walk.length_copy, hq'_len]
              congr 1; omega
            rw [h1, h2]
            have hsub_eq : 2 * m + 1 - j = (2 * m - j) + 1 := by omega
            rw [hsub_eq, Walk.getVert_copy, Walk.getVert_cons _ _ (by omega), Nat.add_sub_cancel]
        have h1 := hw_tail i (by omega)
        have h2 := hw_tail (i + 2) (by omega)
        exact hno_back (i + 1) hidx (h1.trans (heq_i.trans h2.symm))
      have hc_pos : 0 < c.length := by omega
      obtain ⟨_, cyc, hcyc, hcyc_le⟩ := exists_isCycle_le_of_no_backtrack c hc_pos hc_no_back
      have hlt : (cyc.length : ℕ∞) < G.egirth := by
        rw [heg]; exact_mod_cast (by omega : cyc.length < 2 * m + 2)
      exact not_le_of_gt hlt hcyc.egirth_le_length
  exact isCycle_of_length_eq_egirth hw_len hno_back hfirst_last

/-- Ordered interedges inside the half-girth edge distance sphere $D_{g/2 - 1}(u, v)$ around an
edge $\{u, v\}$ have cardinality $2 \lambda$ in an $\mathrm{egr}(n, k, g, \lambda)$ graph of even
girth $g$ (twice the number of undirected edges inside $D_{g/2 - 1}(u, v)$). -/
theorem IsEGR.card_interedges_edgeDistSphere_half {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam : ℕ} (h : IsEGR G n k g lam) (heven : Even g)
    {u v : V} (huv : G.Adj u v) :
    (G.interedges (edgeDistSphere G u v (g / 2 - 1))
      (edgeDistSphere G u v (g / 2 - 1))).card = 2 * lam := by
  classical
  have hg3 := h.three_le_girth
  obtain ⟨r, rfl⟩ := heven
  have hr2 : 2 ≤ r := by omega
  have hdiv : (r + r) / 2 - 1 = r - 1 := by omega
  rw [hdiv]
  let m := r - 1
  have hm1 : 1 ≤ m := by omega
  have hg_eq_2m : r + r = 2 * m + 2 := by omega
  have heg : G.egirth = (2 * m + 2 : ℕ) := by rw [h.egirth_eq, hg_eq_2m]
  have heg_le : (2 * m + 2 : ℕ∞) ≤ G.egirth := by rw [heg]; exact le_rfl
  let Dm := edgeDistSphere G u v m
  let Ce : Finset (SimpleCycle G) := (G.cyclesOfLength (r + r)).filter fun γ ↦ s(u, v) ∈ γ.edges
  have hCe_card : Ce.card = lam := by
    have := h.2.2.2.2 s(u, v) (G.mem_edgeSet.mpr huv)
    rwa [edgeCycleCount_eq_card_filter] at this
  let edgesDm : Finset (Sym2 V) := (G.interedges Dm Dm).image fun p ↦ s(p.1, p.2)
  have h_inter_eq : (G.interedges Dm Dm).card = 2 * edgesDm.card := by
    have hbij : (G.interedges Dm Dm).card =
        ∑ e ∈ edgesDm, ((G.interedges Dm Dm).filter fun p ↦ s(p.1, p.2) = e).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨a, b⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, edgesDm, Finset.mem_image]
        exact ⟨fun h1 ↦ ⟨s(a, b), ⟨⟨(a, b), h1, rfl⟩, h1, rfl⟩⟩,
          fun ⟨_, _, h1, _⟩ ↦ h1⟩
      · intro e₁ _ e₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact hne (hp₁.2.symm.trans hp₂.2)
    have hfib : ∀ e ∈ edgesDm,
        ((G.interedges Dm Dm).filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
      rw [SimpleGraph.mk_mem_interedges_iff] at hab
      have hset : ((G.interedges Dm Dm).filter fun p ↦ s(p.1, p.2) = s(a, b)) =
          {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, SimpleGraph.mk_mem_interedges_iff, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        refine ⟨fun ⟨_, hxy⟩ ↦ hxy.imp id id, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨hab.2.1, hab.1, hab.2.2.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair]
      intro hpair
      exact hab.2.2.ne (congrArg Prod.fst hpair)
    rw [hbij, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have h_sides : ∀ e ∈ edgesDm, ∃ a b : V, a ∈ Dm ∧ b ∈ Dm ∧ G.Adj a b ∧ s(a, b) = e ∧
      G.edist u a = m ∧ G.edist v a = ((m + 1 : ℕ) : ℕ∞) ∧
      G.edist v b = m ∧ G.edist u b = ((m + 1 : ℕ) : ℕ∞) := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨x, y⟩, hxy, rfl⟩
    rw [SimpleGraph.mk_mem_interedges_iff] at hxy
    have hx_ed := mem_edgeDistSphere.mp hxy.1
    have hy_ed := mem_edgeDistSphere.mp hxy.2.1
    rcases exists_unique_path_to_edge_of_edgeDist_eq huv hx_ed heg_le with
        ⟨px, ⟨hpx, hpxl, hvx⟩, _⟩ | ⟨qx, ⟨hqx, hqxl, hux⟩, _⟩
    · have hux : G.edist u x = m := by
        have hle : G.edist u x ≤ (m : ℕ∞) := px.edist_le.trans (by rw [hpxl])
        have hge : (m : ℕ∞) ≤ G.edist u x := by
          have := hx_ed; rw [edgeDist_def] at this; exact this ▸ min_le_left _ _
        exact le_antisymm hle hge
      rcases exists_unique_path_to_edge_of_edgeDist_eq huv hy_ed heg_le with
          ⟨py, ⟨hpy, hpyl, _⟩, _⟩ | ⟨qy, ⟨hqy, hqyl, huy⟩, _⟩
      · exfalso
        have hne_p : px.concat hxy.2.2 ≠ py := fun heq ↦ by
          have := congrArg Walk.length heq; rw [Walk.length_concat, hpxl, hpyl] at this; omega
        have hcat_p : (px.concat hxy.2.2).IsPath :=
          isPath_concat_of_ne_penultimate hpx hxy.2.2 (fun heq_pen ↦ by
            have h1 := px.dropLast.edist_le
            have hlen_d : px.dropLast.length = m - 1 := by
              change (px.take (px.length - 1)).length = m - 1
              rw [Walk.take_length, hpxl]; omega
            rw [hlen_d] at h1
            have huy_le : G.edist u y ≤ ((m - 1 : ℕ) : ℕ∞) := heq_pen ▸ h1
            have huy_ge : (m : ℕ∞) ≤ G.edist u y := by
              have := hy_ed; rw [edgeDist_def] at this; exact this ▸ min_le_left _ _
            have hle' := Nat.cast_le.mp (huy_ge.trans huy_le)
            have hm_pos : 1 ≤ m := hm1
            omega) (by
            rw [heg, hpxl]; exact_mod_cast (by omega : 2 * m + 1 < 2 * m + 2))
        obtain ⟨_, _, _, c, hc, hcl⟩ := hcat_p.exists_isCycle_length_le_add_of_ne hpy hne_p
        have hlt_eg : (c.length : ℕ∞) < G.egirth := by
          rw [heg]; rw [Walk.length_concat, hpxl, hpyl] at hcl
          exact_mod_cast (by omega : c.length < 2 * m + 2)
        exact not_le_of_gt hlt_eg hc.egirth_le_length
      · have hvy : G.edist v y = m := by
          have hle : G.edist v y ≤ (m : ℕ∞) := qy.edist_le.trans (by rw [hqyl])
          have hge : (m : ℕ∞) ≤ G.edist v y := by
            have := hy_ed; rw [edgeDist_def] at this; exact this ▸ min_le_right _ _
          exact le_antisymm hle hge
        exact ⟨x, y, hxy.1, hxy.2.1, hxy.2.2, rfl, hux, by exact_mod_cast hvx,
          hvy, by exact_mod_cast huy⟩
    · have hvx : G.edist v x = m := by
        have hle : G.edist v x ≤ (m : ℕ∞) := qx.edist_le.trans (by rw [hqxl])
        have hge : (m : ℕ∞) ≤ G.edist v x := by
          have := hx_ed; rw [edgeDist_def] at this; exact this ▸ min_le_right _ _
        exact le_antisymm hle hge
      rcases exists_unique_path_to_edge_of_edgeDist_eq huv hy_ed heg_le with
          ⟨py, ⟨hpy, hpyl, hvy⟩, _⟩ | ⟨qy, ⟨hqy, hqyl, _⟩, _⟩
      · have huy : G.edist u y = m := by
          have hle : G.edist u y ≤ (m : ℕ∞) := py.edist_le.trans (by rw [hpyl])
          have hge : (m : ℕ∞) ≤ G.edist u y := by
            have := hy_ed; rw [edgeDist_def] at this; exact this ▸ min_le_left _ _
          exact le_antisymm hle hge
        exact ⟨y, x, hxy.2.1, hxy.1, hxy.2.2.symm, Sym2.eq_swap,
          huy, by exact_mod_cast hvy, hvx, by exact_mod_cast hux⟩
      · exfalso
        have hne_q : qx.concat hxy.2.2 ≠ qy := fun heq ↦ by
          have := congrArg Walk.length heq; rw [Walk.length_concat, hqxl, hqyl] at this; omega
        have hcat_q : (qx.concat hxy.2.2).IsPath :=
          isPath_concat_of_ne_penultimate hqx hxy.2.2 (fun heq_pen ↦ by
            have h1 := qx.dropLast.edist_le
            have hlen_d : qx.dropLast.length = m - 1 := by
              change (qx.take (qx.length - 1)).length = m - 1
              rw [Walk.take_length, hqxl]; omega
            rw [hlen_d] at h1
            have hvy_le : G.edist v y ≤ ((m - 1 : ℕ) : ℕ∞) := heq_pen ▸ h1
            have hvy_ge : (m : ℕ∞) ≤ G.edist v y := by
              have := hy_ed; rw [edgeDist_def] at this; exact this ▸ min_le_right _ _
            have hle' := Nat.cast_le.mp (hvy_ge.trans hvy_le)
            have hm_pos : 1 ≤ m := hm1
            omega) (by
            rw [heg, hqxl]; exact_mod_cast (by omega : 2 * m + 1 < 2 * m + 2))
        obtain ⟨_, _, _, c, hc, hcl⟩ := hcat_q.exists_isCycle_length_le_add_of_ne hqy hne_q
        have hlt_eg : (c.length : ℕ∞) < G.egirth := by
          rw [heg]; rw [Walk.length_concat, hqxl, hqyl] at hcl
          exact_mod_cast (by omega : c.length < 2 * m + 2)
        exact not_le_of_gt hlt_eg hc.egirth_le_length
  have hg_lt : (2 * m : ℕ∞) < G.egirth := by rw [heg]; exact_mod_cast (by omega : 2 * m < 2 * m + 2)
  have hex_u : ∀ a : V, G.edist u a = m → ∃ p : G.Walk u a, p.IsPath ∧ p.length = m :=
    fun a ha ↦ by
      obtain ⟨p, hp, hpl, _⟩ := exists_unique_path_of_edist_eq ha hg_lt
      exact ⟨p, hp, hpl⟩
  have hex_v : ∀ b : V, G.edist v b = m → ∃ q : G.Walk v b, q.IsPath ∧ q.length = m :=
    fun b hb ↦ by
      obtain ⟨q, hq, hql, _⟩ := exists_unique_path_of_edist_eq hb hg_lt
      exact ⟨q, hq, hql⟩
  let cycleOfEdge : ∀ e ∈ edgesDm, SimpleCycle G := fun e he ↦
    let a := Classical.choose (h_sides e he)
    let hb := Classical.choose (Classical.choose_spec (h_sides e he))
    let hspec := Classical.choose_spec (Classical.choose_spec (h_sides e he))
    let p := Classical.choose (hex_u a hspec.2.2.2.2.1)
    let q := Classical.choose (hex_v hb hspec.2.2.2.2.2.2.1)
    let hp_spec := Classical.choose_spec (hex_u a hspec.2.2.2.2.1)
    let hq_spec := Classical.choose_spec (hex_v hb hspec.2.2.2.2.2.2.1)
    SimpleCycle.ofWalk (Walk.cons huv.symm ((p.concat hspec.2.2.1).append q.reverse))
      (isCycle_of_adj_edgeDistSphere hm1 heg hp_spec.1 hq_spec.1 hp_spec.2 hq_spec.2 huv
        hspec.2.2.1 hspec.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2)
  have h_bij_edges : edgesDm.card = Ce.card := by
    refine Finset.card_bij cycleOfEdge ?_ ?_ ?_
    · intro e he
      dsimp only [cycleOfEdge]
      set a := Classical.choose (h_sides e he)
      set hb := Classical.choose (Classical.choose_spec (h_sides e he))
      have hspec := Classical.choose_spec (Classical.choose_spec (h_sides e he))
      have hp_spec := Classical.choose_spec (hex_u a hspec.2.2.2.2.1)
      have hq_spec := Classical.choose_spec (hex_v hb hspec.2.2.2.2.2.2.1)
      rw [Finset.mem_filter, mem_cyclesOfLength, SimpleCycle.length_ofWalk]
      refine ⟨?_, ?_⟩
      · simp only [Walk.length_cons, Walk.length_append, Walk.length_concat, Walk.length_reverse,
          hp_spec.2, hq_spec.2]
        omega
      · rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_cons, List.mem_cons]
        exact Or.inl Sym2.eq_swap
    · intro e₁ he₁ e₂ he₂ heq
      set a₁ := Classical.choose (h_sides e₁ he₁)
      set b₁ := Classical.choose (Classical.choose_spec (h_sides e₁ he₁))
      have hspec₁ := Classical.choose_spec (Classical.choose_spec (h_sides e₁ he₁))
      set a₂ := Classical.choose (h_sides e₂ he₂)
      set b₂ := Classical.choose (Classical.choose_spec (h_sides e₂ he₂))
      have hspec₂ := Classical.choose_spec (Classical.choose_spec (h_sides e₂ he₂))
      set p₂ := Classical.choose (hex_u a₂ hspec₂.2.2.2.2.1)
      set q₂ := Classical.choose (hex_v b₂ hspec₂.2.2.2.2.2.2.1)
      have hp₂_spec := Classical.choose_spec (hex_u a₂ hspec₂.2.2.2.2.1)
      have hq₂_spec := Classical.choose_spec (hex_v b₂ hspec₂.2.2.2.2.2.2.1)
      have h_edges_mem1 : s(a₁, b₁) ∈ (cycleOfEdge e₁ he₁).edges := by
        dsimp only [cycleOfEdge]
        rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_cons, List.mem_cons,
          Walk.edges_append, List.mem_append, Walk.edges_concat, List.concat_eq_append]
        exact Or.inr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))))
      have hs_mem2 : s(a₁, b₁) ∈
          (Walk.cons huv.symm ((p₂.concat hspec₂.2.2.1).append q₂.reverse)).edges := by
        have hmem2 : s(a₁, b₁) ∈ (cycleOfEdge e₂ he₂).edges := by rwa [← heq]
        dsimp only [cycleOfEdge] at hmem2
        rwa [SimpleCycle.mem_edges_ofWalk_iff] at hmem2
      have h_ua1 : G.edist u a₁ = m := hspec₁.2.2.2.2.1
      have h_ub1 : G.edist u b₁ = ((m + 1 : ℕ) : ℕ∞) := hspec₁.2.2.2.2.2.2.2
      have h_va1 : G.edist v a₁ = ((m + 1 : ℕ) : ℕ∞) := hspec₁.2.2.2.2.2.1
      have h_vb1 : G.edist v b₁ = m := hspec₁.2.2.2.2.2.2.1
      rw [Walk.edges_cons, List.mem_cons] at hs_mem2
      rcases hs_mem2 with he_uv | hw2_mem
      · exfalso
        have hlt_v : u ∈ s(a₁, b₁) := he_uv ▸ Sym2.mem_mk_right v u
        rcases Sym2.mem_iff.mp hlt_v with hua1 | hub1
        · rw [← hua1, SimpleGraph.edist_self] at h_ua1; norm_cast at h_ua1; omega
        · rw [← hub1, SimpleGraph.edist_self] at h_ub1; norm_cast at h_ub1
      · rw [Walk.edges_append, List.mem_append] at hw2_mem
        rcases hw2_mem with hp2_mem | hq2_mem
        · rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
            at hp2_mem
          rcases hp2_mem with hp2_edge | he_eq
          · exfalso
            obtain ⟨i, hi, hid⟩ := List.mem_iff_getElem.mp hp2_edge
            have hi_lt : i < m := hp₂_spec.2 ▸ (by simpa using hi : i < p₂.length)
            rw [Walk.getElem_edges] at hid
            have hlt_v : p₂.getVert i ∈ s(a₁, b₁) := by
              rw [← hid]; exact Sym2.mem_mk_left _ _
            have hz_lt : G.edist u (p₂.getVert i) < m := by
              have hed_le : G.edist u (p₂.getVert i) ≤ i :=
                (p₂.take i).edist_le.trans (by
                  rw [Walk.take_length, hp₂_spec.2]; exact_mod_cast Nat.min_le_left i m)
              exact lt_of_le_of_lt hed_le (by exact_mod_cast hi_lt)
            rcases Sym2.mem_iff.mp hlt_v with hza | hzb
            · rw [hza, h_ua1] at hz_lt; exact lt_irrefl _ hz_lt
            · rw [hzb, h_ub1] at hz_lt
              have hm_lt : (m : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self m
              exact not_lt_of_ge (le_of_lt hz_lt) hm_lt
          · exact hspec₁.2.2.2.1.symm.trans (he_eq.trans hspec₂.2.2.2.1)
        · exfalso
          rw [Walk.edges_reverse, List.mem_reverse] at hq2_mem
          obtain ⟨i, hi, hid⟩ := List.mem_iff_getElem.mp hq2_mem
          have hi_lt : i < m := hq₂_spec.2 ▸ (by simpa using hi : i < q₂.length)
          rw [Walk.getElem_edges] at hid
          have hlt_v : q₂.getVert i ∈ s(a₁, b₁) := by
            rw [← hid]; exact Sym2.mem_mk_left _ _
          have hz_lt : G.edist v (q₂.getVert i) < m := by
            have hed_le : G.edist v (q₂.getVert i) ≤ i :=
              (q₂.take i).edist_le.trans (by
                rw [Walk.take_length, hq₂_spec.2]; exact_mod_cast Nat.min_le_left i m)
            exact lt_of_le_of_lt hed_le (by exact_mod_cast hi_lt)
          rcases Sym2.mem_iff.mp hlt_v with hza | hzb
          · rw [hza, h_va1] at hz_lt
            have hm_lt : (m : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self m
            exact not_lt_of_ge (le_of_lt hz_lt) hm_lt
          · rw [hzb, h_vb1] at hz_lt; exact lt_irrefl _ hz_lt
    · intro γ hγ
      simp only [Ce, Finset.mem_filter, mem_cyclesOfLength] at hγ
      obtain ⟨u₀, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq
      rw [SimpleCycle.length_ofWalk] at hγ
      have hvc : v ∈ c₀.support := c₀.mem_support_of_mem_edges
        ((SimpleCycle.mem_edges_ofWalk_iff c₀ hc₀ s(u, v)).mp hγ.2) (Sym2.mem_mk_right _ _)
      let c₁ := c₀.rotate v hvc
      have hc₁ : c₁.IsCycle := hc₀.rotate hvc
      have hc₁l : c₁.length = 2 * m + 2 := by rw [c₀.length_rotate v hvc, hγ.1, hg_eq_2m]
      have huv_in_c₁ : s(v, u) ∈ c₁.edges := by
        rw [← SimpleCycle.mem_edges_ofWalk_iff c₁ hc₁, SimpleCycle.ofWalk_rotate c₀ hc₀ hvc]
        exact Sym2.eq_swap ▸ hγ.2
      have hc₁_snd : c₁.snd = u ∨ c₁.penultimate = u := by
        cases hc₁_eq : c₁ with
        | nil =>
          exfalso; rw [hc₁_eq] at hc₁l; simp at hc₁l
        | @cons _ w _ hadj rest =>
          have hrest_path : rest.IsPath := by
            have := hc₁.isPath_tail
            rw [hc₁_eq] at this
            simpa using this
          have huv_mem' : s(v, u) ∈ (Walk.cons hadj rest).edges := hc₁_eq ▸ huv_in_c₁
          rw [Walk.edges_cons, List.mem_cons] at huv_mem'
          rcases huv_mem' with he0 | herest
          · left
            simp only [Walk.snd_cons]
            rcases Sym2.eq_iff.mp he0 with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2.symm
            · exact absurd h1 hadj.ne
          · right
            have hrest_nn : ¬ rest.Nil := fun hn ↦ by cases hn; simp at herest
            have hpen := (hrest_path.eq_penultimate_of_mem_edges herest).symm
            have hpen_eq : (Walk.cons hadj rest).penultimate = rest.penultimate :=
              Walk.penultimate_cons_of_not_nil hadj rest hrest_nn
            exact hpen_eq.trans hpen
      let c := if c₁.snd = u then c₁ else c₁.reverse
      have hc : c.IsCycle := by
        dsimp only [c]; split_ifs
        · exact hc₁
        · exact hc₁.reverse
      have hcl : c.length = 2 * m + 2 := by
        dsimp only [c]; split_ifs <;> simp [hc₁l]
      have hc_snd : c.snd = u := by
        dsimp only [c]; split_ifs with h1
        · exact h1
        · have hsnd_rev : c₁.reverse.snd = c₁.penultimate := by
            cases hc₁_eq : c₁ with
            | nil => exfalso; rw [hc₁_eq] at hc₁l; simp at hc₁l
            | cons _ _ => exact Walk.snd_reverse _
          rw [hsnd_rev]; exact hc₁_snd.resolve_left h1
      have hof : SimpleCycle.ofWalk c hc = SimpleCycle.ofWalk c₀ hc₀ := by
        dsimp only [c]; split_ifs
        · exact SimpleCycle.ofWalk_rotate c₀ hc₀ hvc
        · rw [SimpleCycle.ofWalk_reverse]; exact SimpleCycle.ofWalk_rotate c₀ hc₀ hvc
      let x := c.getVert (m + 1)
      let y := c.getVert (m + 2)
      have hxy_adj : G.Adj x y := c.adj_getVert_succ (by rw [hcl]; omega)
      have htake_snd : (c.take (m + 1)).snd = u := by
        cases hc_eq : c with
        | nil => exfalso; rw [hc_eq] at hcl; simp at hcl
        | cons hadj rest =>
          rw [Walk.take_cons_eq hadj rest (m + 1) (by omega), Walk.snd_cons]
          have : (Walk.cons hadj rest).snd = u := hc_eq ▸ hc_snd
          simpa using this
      have hx_mem_u : G.edist u x = m := by
        let c_tail : G.Walk u x := (c.take (m + 1)).tail.copy htake_snd rfl
        have hct_len : c_tail.length = m := by
          simp only [c_tail, Walk.length_copy, Walk.length_tail, Walk.take_length, hcl]; omega
        have hct_path : c_tail.IsPath :=
          (Walk.isPath_copy _ _ _).mpr (hc.isPath_take (by rw [hcl]; omega)).tail
        have := edist_eq_length_of_isPath_of_two_mul_lt_egirth hct_path
          (by rw [hct_len]; exact hg_lt)
        rwa [hct_len] at this
      have hy_mem_v : G.edist v y = m := by
        let c_right : G.Walk v y := (c.drop (m + 2)).reverse
        have hcr_len : c_right.length = m := by
          rw [Walk.length_reverse, Walk.drop_length, hcl]; omega
        have hcr_path : c_right.IsPath := by
          rw [Walk.isPath_reverse_iff]; exact hc.isPath_drop (by omega : 0 < m + 2)
        have := edist_eq_length_of_isPath_of_two_mul_lt_egirth hcr_path
          (by rw [hcr_len]; exact hg_lt)
        rwa [hcr_len] at this
      have hx_mem : x ∈ Dm := by
        rw [mem_edgeDistSphere, edgeDist_def]
        have hvx_ge : (m : ℕ∞) ≤ G.edist v x := by
          by_contra! hlt
          have hxr : G.edist v x ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt le_top)
          obtain ⟨p₀, hp₀, hp₀_len⟩ := (reachable_of_edist_ne_top hxr).exists_path_of_dist
          have hdist_lt : p₀.length < m := by
            have := (reachable_of_edist_ne_top hxr).coe_dist_eq_edist
            rw [← hp₀_len] at this; exact Nat.cast_lt.mp (this.symm ▸ hlt)
          have hc_take_p : (c.take (m + 1)).IsPath := hc.isPath_take (by rw [hcl]; omega)
          have hct_len : (c.take (m + 1)).length = m + 1 := by rw [Walk.take_length, hcl]; omega
          have hne : c.take (m + 1) ≠ p₀ := fun heq ↦ by have := congrArg Walk.length heq; omega
          obtain ⟨_, _, _, c', hc', hc'_len⟩ := hc_take_p.exists_isCycle_length_le_add_of_ne hp₀ hne
          have hlt_eg : (c'.length : ℕ∞) < G.egirth := by
            rw [heg]; exact_mod_cast (by omega : c'.length < 2 * m + 2)
          exact not_le_of_gt hlt_eg hc'.egirth_le_length
        rw [hx_mem_u, min_eq_left (hx_mem_u ▸ hvx_ge)]
      have hy_mem : y ∈ Dm := by
        rw [mem_edgeDistSphere, edgeDist_def]
        have huy_ge : (m : ℕ∞) ≤ G.edist u y := by
          by_contra! hlt
          have hyr : G.edist u y ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt le_top)
          obtain ⟨p₀, hp₀, hp₀_len⟩ := (reachable_of_edist_ne_top hyr).exists_path_of_dist
          have hdist_lt : p₀.length < m := by
            have := (reachable_of_edist_ne_top hyr).coe_dist_eq_edist
            rw [← hp₀_len] at this; exact Nat.cast_lt.mp (this.symm ▸ hlt)
          let c_r : G.Walk u y := Walk.cons huv (c.drop (m + 2)).reverse
          have hcr_len : c_r.length = m + 1 := by
            simp only [c_r, Walk.length_cons, Walk.length_reverse, Walk.drop_length, hcl]; omega
          have hcr_p : c_r.IsPath := by
            have hc_drop_p : (c.drop (m + 2)).reverse.IsPath := by
              rw [Walk.isPath_reverse_iff]; exact hc.isPath_drop (by omega : 0 < m + 2)
            refine hc_drop_p.cons (fun hu_mem ↦ ?_)
            have h_u_eq : c.getVert 1 = u := by
              cases hc_eq : c with
              | nil => exfalso; rw [hc_eq] at hcl; simp at hcl
              | cons _ _ => exact hc_eq ▸ hc_snd
            have hmem_c : u ∈ (c.drop (m + 2)).support := by
              simpa [Walk.support_reverse] using hu_mem
            obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hmem_c
            have hk_le : k ≤ m := by
              have := hk
              rw [Walk.length_support, Walk.drop_length, hcl] at this; omega
            have hgv_eq : c.getVert (m + 2 + k) = c.getVert 1 := by
              have hdrop_sup : (c.drop (m + 2)).support = c.support.drop (m + 2) :=
                Walk.drop_support_eq_support_drop_min c (m + 2) |>.trans (by
                  congr 1; rw [hcl]; omega)
              have hlt_c : m + 2 + k < c.support.length := by
                rw [Walk.length_support, hcl]; omega
              have h1 : (c.drop (m + 2)).support[k] = c.support[m + 2 + k] := by
                simp [hdrop_sup]
              rw [h1, ← Walk.getVert_eq_support_getElem c (by rw [hcl]; omega)] at hgk
              exact hgk.trans h_u_eq.symm
            rcases eq_or_lt_of_le hk_le with rfl | hk_lt
            · rw [show m + 2 + m = c.length by omega, Walk.getVert_length, h_u_eq] at hgv_eq
              exact huv.ne.symm hgv_eq
            · exfalso
              have h1_lt : 0 < c.support.tail.length := by
                rw [List.length_tail, Walk.length_support, hcl]; omega
              have h2_lt : m + 1 + k < c.support.tail.length := by
                rw [List.length_tail, Walk.length_support, hcl]; omega
              have helem : c.support.tail[0] = c.support.tail[m + 1 + k] := by
                have hsup_tail : ∀ j (hj : j + 1 < c.support.length)
                    (hjt : j < c.support.tail.length), c.support.tail[j]'hjt = c.getVert (j + 1) :=
                  fun j hj hjt ↦ by
                    rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem c (by
                      rw [Walk.length_support] at hj; omega)]
                rw [hsup_tail 0 (by rw [Walk.length_support, hcl]; omega) h1_lt,
                  hsup_tail (m + 1 + k) (by rw [Walk.length_support, hcl]; omega) h2_lt]
                rw [show m + 1 + k + 1 = m + 2 + k by omega]
                exact hgv_eq.symm
              have hidx := hc.support_nodup.getElem_inj_iff.mp helem
              omega
          have hne : c_r ≠ p₀ := fun heq ↦ by have := congrArg Walk.length heq; omega
          obtain ⟨_, _, _, c', hc', hc'_len⟩ := hcr_p.exists_isCycle_length_le_add_of_ne hp₀ hne
          have hlt_eg : (c'.length : ℕ∞) < G.egirth := by
            rw [heg]; exact_mod_cast (by omega : c'.length < 2 * m + 2)
          exact not_le_of_gt hlt_eg hc'.egirth_le_length
        rw [hy_mem_v, min_eq_right (hy_mem_v ▸ huy_ge)]
      have he_mem : s(x, y) ∈ edgesDm :=
        Finset.mem_image.mpr
          ⟨(x, y), (SimpleGraph.mk_mem_interedges_iff (G := G)).mpr ⟨hx_mem, hy_mem, hxy_adj⟩, rfl⟩
      refine ⟨s(x, y), he_mem, ?_⟩
      dsimp only [cycleOfEdge]
      set a := Classical.choose (h_sides s(x, y) he_mem)
      set hb := Classical.choose (Classical.choose_spec (h_sides s(x, y) he_mem))
      have hspec := Classical.choose_spec (Classical.choose_spec (h_sides s(x, y) he_mem))
      set p := Classical.choose (hex_u a hspec.2.2.2.2.1)
      set q := Classical.choose (hex_v hb hspec.2.2.2.2.2.2.1)
      have hp_spec := Classical.choose_spec (hex_u a hspec.2.2.2.2.1)
      have hq_spec := Classical.choose_spec (hex_v hb hspec.2.2.2.2.2.2.1)
      rw [← hof]
      have ha_eq : a = x := by
        rcases Sym2.eq_iff.mp hspec.2.2.2.1 with ⟨ha1, _⟩ | ⟨ha1, _⟩
        · exact ha1
        · exfalso
          have hv1 := hspec.2.2.2.2.2.1; rw [ha1, hy_mem_v] at hv1
          norm_cast at hv1; omega
      have hb_eq : hb = y := by
        rcases Sym2.eq_iff.mp hspec.2.2.2.1 with ⟨_, hb2⟩ | ⟨ha1, _⟩
        · exact hb2
        · exfalso
          have hv1 := hspec.2.2.2.2.2.1; rw [ha1, hy_mem_v] at hv1
          norm_cast at hv1; omega
      have h_c_left : (c.take (m + 1)).tail.IsPath ∧ (c.take (m + 1)).tail.length = m := by
        refine ⟨(hc.isPath_take (by rw [hcl]; omega)).tail, ?_⟩
        simp only [Walk.length_tail, Walk.take_length, hcl]; omega
      have h_c_right : (c.drop (m + 2)).reverse.IsPath ∧
          (c.drop (m + 2)).reverse.length = m := by
        refine ⟨?_, by rw [Walk.length_reverse, Walk.drop_length, hcl]; omega⟩
        rw [Walk.isPath_reverse_iff]
        exact hc.isPath_drop (by omega : 0 < m + 2)
      have hp_eq : p = ((c.take (m + 1)).tail.copy htake_snd ha_eq.symm) := by
        obtain ⟨_, _, _, huniq⟩ := exists_unique_path_of_edist_eq hspec.2.2.2.2.1 hg_lt
        exact (huniq p hp_spec.1 hp_spec.2).trans
          (huniq _ ((Walk.isPath_copy _ _ _).mpr h_c_left.1) (by simp [h_c_left.2])).symm
      have hq_eq : q = ((c.drop (m + 2)).reverse.copy rfl hb_eq.symm) := by
        obtain ⟨_, _, _, huniq⟩ := exists_unique_path_of_edist_eq hspec.2.2.2.2.2.2.1 hg_lt
        exact (huniq q hq_spec.1 hq_spec.2).trans
          (huniq _ ((Walk.isPath_copy _ _ _).mpr h_c_right.1) (by simp [h_c_right.2])).symm
      apply SimpleCycle.ext
      ext e'
      rw [SimpleCycle.mem_edges_ofWalk_iff, SimpleCycle.mem_edges_ofWalk_iff,
        Walk.edges_cons, List.mem_cons, Walk.edges_append, List.mem_append,
        Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton,
        Walk.edges_reverse, List.mem_reverse]
      have hpe : p.edges = (c.take (m + 1)).tail.edges := by rw [hp_eq, Walk.edges_copy]
      have hqe : q.edges = (c.drop (m + 2)).reverse.edges := by rw [hq_eq, Walk.edges_copy]
      rw [hpe, hqe, Walk.edges_reverse, List.mem_reverse, Walk.edges_drop]
      have heq_edges : c.edges = s(v, u) :: ((c.edges.take (m + 1)).tail ++
          s(x, y) :: c.edges.drop (m + 2)) := by
        have hm_lt : m + 1 < c.edges.length := by rw [Walk.length_edges, hcl]; omega
        have hget : c.edges[m + 1] = s(x, y) := Walk.getElem_edges hm_lt
        have hc1_v : c.getVert 1 = u := by
          cases hc_eq : c with
          | nil => exfalso; rw [hc_eq] at hcl; simp at hcl
          | cons _ _ => exact hc_eq ▸ hc_snd
        have h0 : c.edges[0] = s(v, u) := by
          have := Walk.getElem_edges (show 0 < c.edges.length by rw [Walk.length_edges, hcl]; omega)
          rwa [Walk.getVert_zero, hc1_v] at this
        have htake_tail : s(v, u) :: (c.edges.take (m + 1)).tail = c.edges.take (m + 1) := by
          cases he_list : c.edges with
          | nil => exfalso; rw [he_list] at hm_lt; simp at hm_lt
          | cons e0 rest =>
            simp only [he_list, List.getElem_cons_zero] at h0
            simp [h0]
        rw [← List.cons_append, htake_tail, ← hget, ← List.drop_eq_getElem_cons hm_lt,
          List.take_append_drop]
      have h_tail_edges : (c.take (m + 1)).tail.edges = (c.edges.take (m + 1)).tail := by
        have h_edges_tail : ∀ {a b : V} (p : G.Walk a b), p.tail.edges = p.edges.tail := by
          intro a b p; cases p <;> simp
        rw [h_edges_tail, Walk.edges_take]
      rw [h_tail_edges, show s(a, hb) = s(x, y) by rw [ha_eq, hb_eq]]
      conv_rhs => rw [heq_edges]
      simp only [List.mem_cons, List.mem_append, or_assoc]
  rw [h_inter_eq, h_bij_edges, hCe_card]

private lemma edgeDistSphere_comm {V : Type*} (G : SimpleGraph V) [Fintype V] (u v : V) (i : ℕ) :
    edgeDistSphere G u v i = edgeDistSphere G v u i := by
  ext x; simp [edgeDist_comm]

private lemma edgeDist_le_add_one_of_adj {V : Type*} {G : SimpleGraph V} (u v : V)
    {a b : V} (hab : G.Adj a b) :
    edgeDist G u v a ≤ edgeDist G u v b + 1 := by
  have hba : G.edist b a = 1 := edist_eq_one_iff_adj.mpr hab.symm
  rcases le_total (G.edist u b) (G.edist v b) with hle | hle
  · rw [edgeDist_def G u v b, min_eq_left hle, edgeDist_def G u v a]
    exact (min_le_left _ _).trans ((G.edist_triangle (v := b)).trans (by rw [hba]))
  · rw [edgeDist_def G u v b, min_eq_right hle, edgeDist_def G u v a]
    exact (min_le_right _ _).trans ((G.edist_triangle (v := b)).trans (by rw [hba]))

private lemma card_neighbor_inter_edgeDistSphere_pred_of_path {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v x : V} {m : ℕ} (hm1 : 1 ≤ m)
    (huv : G.Adj u v) (heg : G.egirth = (2 * m + 2 : ℕ)) (hx_ed : edgeDist G u v x = m)
    {p : G.Walk u x} (hp : p.IsPath) (hpl : p.length = m) (hvp : G.edist v x = m + 1)
    (huniq : ∀ r : G.Walk u x, r.IsPath ∧ r.length = m ∧ G.edist v x = m + 1 → r = p) :
    (G.neighborFinset x ∩ edgeDistSphere G u v (m - 1)).card = 1 := by
  have hp_not_nil : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  let y₀ := p.penultimate
  have hy₀_adj : G.Adj x y₀ := (p.adj_penultimate hp_not_nil).symm
  have hy₀_mem : y₀ ∈ G.neighborFinset x ∩ edgeDistSphere G u v (m - 1) := by
    rw [Finset.mem_inter, mem_neighborFinset, mem_edgeDistSphere]
    refine ⟨hy₀_adj, ?_⟩
    have hp'_len : p.dropLast.length = m - 1 := by
      change (p.take (p.length - 1)).length = m - 1
      rw [Walk.take_length, hpl]; omega
    have hlt2 : (2 * p.dropLast.length : ℕ∞) < G.egirth := by
      rw [hp'_len, heg]; exact_mod_cast (by omega : 2 * (m - 1) < 2 * m + 2)
    have huy₀ : G.edist u y₀ = ((m - 1 : ℕ) : ℕ∞) := by
      have := edist_eq_length_of_isPath_of_two_mul_lt_egirth hp.dropLast hlt2
      rwa [hp'_len] at this
    have hvy₀ : ((m - 1 : ℕ) : ℕ∞) ≤ G.edist v y₀ := by
      have htri := G.edist_triangle (u := v) (v := y₀) (w := x)
      rw [hvp, edist_eq_one_iff_adj.mpr hy₀_adj.symm] at htri
      cases hvye : G.edist v y₀ with
      | top => exact le_top
      | coe d =>
        rw [hvye] at htri
        have hd : m + 1 ≤ d + 1 := by exact_mod_cast htri
        exact Nat.cast_le.mpr (by omega)
    rw [edgeDist_def, huy₀, min_eq_left (huy₀ ▸ hvy₀)]
  have heq_sing : G.neighborFinset x ∩ edgeDistSphere G u v (m - 1) = {y₀} := by
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ Finset.mem_singleton.mp hy ▸ hy₀_mem⟩
    rw [Finset.mem_inter, mem_neighborFinset, mem_edgeDistSphere] at hy
    have hg_prev : (2 * (m - 1) + 2 : ℕ∞) ≤ G.egirth := by
      rw [heg]; exact_mod_cast (by omega : 2 * (m - 1) + 2 ≤ 2 * m + 2)
    rcases exists_unique_path_to_edge_of_edgeDist_eq huv hy.2 hg_prev with
        ⟨r, ⟨hr, hrl, _⟩, _⟩ | ⟨r, ⟨hr, hrl, _⟩, _⟩
    · have hx_not_in_r : x ∉ r.support := fun hm' ↦ by
        obtain ⟨r₁, _, _, _, hr_eq⟩ := hr.mem_support_iff_exists_append.mp hm'
        have hr₁_le : r₁.length ≤ m - 1 := by
          have := congrArg Walk.length hr_eq; rw [Walk.length_append] at this; omega
        have hed_x : G.edist u x ≤ ((m - 1 : ℕ) : ℕ∞) :=
          r₁.edist_le.trans (by exact_mod_cast hr₁_le)
        have hux_ge : (m : ℕ∞) ≤ G.edist u x := by
          have := hx_ed; rw [edgeDist_def] at this; exact this ▸ min_le_left _ _
        have hle := Nat.cast_le.mp (hux_ge.trans hed_x)
        omega
      have hr_cat : (r.concat hy.1.symm).IsPath := hr.concat hx_not_in_r hy.1.symm
      have hr_cat_len : (r.concat hy.1.symm).length = m := by rw [Walk.length_concat, hrl]; omega
      have hpen := congrArg Walk.penultimate (huniq (r.concat hy.1.symm) ⟨hr_cat, hr_cat_len, hvp⟩)
      rw [Walk.penultimate_concat] at hpen
      exact Finset.mem_singleton.mpr hpen
    · exfalso
      have hvy_le : G.edist v y ≤ ((m - 1 : ℕ) : ℕ∞) := r.edist_le.trans (by rw [hrl])
      have hvx_le : G.edist v x ≤ (m : ℕ∞) := by
        calc G.edist v x ≤ G.edist v y + G.edist y x := G.edist_triangle
          _ ≤ ((m - 1 : ℕ) : ℕ∞) + 1 := add_le_add hvy_le (by
            rw [edist_eq_one_iff_adj.mpr hy.1.symm])
          _ = (m : ℕ∞) := by exact_mod_cast (by omega : m - 1 + 1 = m)
      rw [hvp] at hvx_le
      have : m + 1 ≤ m := by exact_mod_cast hvx_le
      omega
  rw [heq_sing, Finset.card_singleton]

/-- In an $\mathrm{egr}(n, k, g, \lambda)$ graph of even girth $g = 2r \ge 4$ with $k \ge 2$,
$\lambda \le (k - 1)^{g/2}$, and around any edge $\{u, v\}$ the number of ordered interedges from
$D_{g/2 - 1}(u, v)$ to $D_{g/2}(u, v)$ equals $2 ((k - 1)^{g/2} - \lambda)$. -/
theorem IsEGR.card_interedges_edgeDistSphere_half_succ {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k g lam : ℕ} (h : IsEGR G n k g lam)
    (heven : Even g) {u v : V} (huv : G.Adj u v) :
    lam ≤ (k - 1) ^ (g / 2) ∧
      (G.interedges (edgeDistSphere G u v (g / 2 - 1))
        (edgeDistSphere G u v (g / 2))).card =
        2 * ((k - 1) ^ (g / 2) - lam) := by
  classical
  have hg3 := h.three_le_girth
  have hk2 := h.two_le_degree
  obtain ⟨r, rfl⟩ := heven
  have hr2 : 2 ≤ r := by omega
  have hdiv : (r + r) / 2 = r := by omega
  have hdiv1 : (r + r) / 2 - 1 = r - 1 := by omega
  rw [hdiv1, hdiv]
  let m := r - 1
  have hm1 : 1 ≤ m := by omega
  have hg_eq_2m : r + r = 2 * m + 2 := by omega
  have heg : G.egirth = (2 * m + 2 : ℕ) := by rw [h.egirth_eq, hg_eq_2m]
  have heg_le : (2 * m + 2 : ℕ∞) ≤ G.egirth := by rw [heg]; exact le_rfl
  let Dprev := edgeDistSphere G u v (m - 1)
  let Dm := edgeDistSphere G u v m
  let Dnext := edgeDistSphere G u v (m + 1)
  have hm_succ : m + 1 = r := by omega
  suffices hgoal : lam ≤ (k - 1) ^ r ∧ (G.interedges Dm Dnext).card = 2 * ((k - 1) ^ r - lam) by
    simpa [Dm, Dnext, hm_succ] using hgoal
  have hdeg_sum : ∑ x ∈ Dm, (G.neighborFinset x).card = k * Dm.card := by
    rw [Finset.sum_congr rfl fun x _ ↦ by rw [card_neighborFinset_eq_degree, h.2.1 x],
      Finset.sum_const, smul_eq_mul, mul_comm]
  have h_part : ∀ x ∈ Dm, G.neighborFinset x =
      (G.neighborFinset x ∩ Dprev) ∪ ((G.neighborFinset x ∩ Dm) ∪
        (G.neighborFinset x ∩ Dnext)) := by
    intro x hx
    ext y
    dsimp only [Dprev, Dm, Dnext]
    simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset, mem_edgeDistSphere]
    refine ⟨fun hy ↦ ?_, ?_⟩
    · have hx_ed : edgeDist G u v x = m := mem_edgeDistSphere.mp hx
      have hle : edgeDist G u v y ≤ (m : ℕ∞) + 1 := by
        simpa [hx_ed] using edgeDist_le_add_one_of_adj u v hy.symm
      have hge : (m : ℕ∞) ≤ edgeDist G u v y + 1 := by
        simpa [hx_ed] using edgeDist_le_add_one_of_adj u v hy
      cases hy_ed : edgeDist G u v y with
      | top => rw [hy_ed] at hle; exact absurd hle (by simp)
      | coe d =>
        rw [hy_ed] at hle hge
        have hd_le : d ≤ m + 1 := by exact_mod_cast hle
        have hd_ge : m ≤ d + 1 := by exact_mod_cast hge
        rcases (by omega : d = m - 1 ∨ d = m ∨ d = m + 1) with rfl | rfl | rfl
        · exact Or.inl ⟨hy, rfl⟩
        · exact Or.inr (Or.inl ⟨hy, rfl⟩)
        · exact Or.inr (Or.inr ⟨hy, rfl⟩)
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  have h_prev_one : ∀ x ∈ Dm, (G.neighborFinset x ∩ Dprev).card = 1 := by
    intro x hx
    have hx_ed : edgeDist G u v x = m := mem_edgeDistSphere.mp hx
    rcases exists_unique_path_to_edge_of_edgeDist_eq huv hx_ed heg_le with
        ⟨p, ⟨hp, hpl, hvp⟩, huniq⟩ | ⟨q, ⟨hq, hql, huq⟩, huniq⟩
    · exact card_neighbor_inter_edgeDistSphere_pred_of_path hm1 huv heg hx_ed hp hpl hvp huniq
    · dsimp only [Dprev]
      rw [edgeDistSphere_comm G u v]
      exact card_neighbor_inter_edgeDistSphere_pred_of_path hm1 huv.symm heg
        ((edgeDist_comm u v x).symm.trans hx_ed) hq hql huq huniq
  have h_inter_sum : ∀ T : Finset V,
      (G.interedges Dm T).card = ∑ x ∈ Dm, (G.neighborFinset x ∩ T).card := by
    intro T
    have hbij : (G.interedges Dm T).card =
        ∑ x ∈ Dm, ((G.interedges Dm T).filter fun p ↦ p.1 = x).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨a, b⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, SimpleGraph.mk_mem_interedges_iff]
        exact ⟨fun h1 ↦ ⟨a, h1.1, h1, rfl⟩, fun ⟨_, _, h1, _⟩ ↦ h1⟩
      · intro x₁ _ x₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact hne (hp₁.2.symm.trans hp₂.2)
    rw [hbij]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp1, rfl⟩
      rw [SimpleGraph.mem_interedges_iff] at hp1
      exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G p.1 p.2).mpr hp1.2.2, hp1.2.1⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq
    · intro y hy
      simp only [Finset.mem_inter, mem_neighborFinset] at hy
      exact ⟨(x, y), by simp [SimpleGraph.mk_mem_interedges_iff, hx, hy.2, hy.1], rfl⟩
  have h_sum_split :
      ∑ x ∈ Dm, (G.neighborFinset x).card =
        ∑ x ∈ Dm, (G.neighborFinset x ∩ Dprev).card +
          (∑ x ∈ Dm, (G.neighborFinset x ∩ Dm).card +
            ∑ x ∈ Dm, (G.neighborFinset x ∩ Dnext).card) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hdisj₂ : Disjoint (G.neighborFinset x ∩ Dm) (G.neighborFinset x ∩ Dnext) := by
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      exact Finset.disjoint_left.mp (disjoint_edgeDistSphere G u v (by omega : m ≠ m + 1))
        (Finset.mem_inter.mp hy₁).2 (Finset.mem_inter.mp hy₂).2
    have hdisj₃ :
        Disjoint (G.neighborFinset x ∩ Dprev)
          ((G.neighborFinset x ∩ Dm) ∪ (G.neighborFinset x ∩ Dnext)) := by
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      rcases Finset.mem_union.mp hy₂ with h_h | h_n
      · exact Finset.disjoint_left.mp (disjoint_edgeDistSphere G u v (by omega : m - 1 ≠ m))
          (Finset.mem_inter.mp hy₁).2 (Finset.mem_inter.mp h_h).2
      · exact Finset.disjoint_left.mp (disjoint_edgeDistSphere G u v (by omega : m - 1 ≠ m + 1))
          (Finset.mem_inter.mp hy₁).2 (Finset.mem_inter.mp h_n).2
    conv_lhs => rw [h_part x hx]
    rw [Finset.card_union_of_disjoint hdisj₃, Finset.card_union_of_disjoint hdisj₂]
  have hprev_sum : ∑ x ∈ Dm, (G.neighborFinset x ∩ Dprev).card = Dm.card := by
    rw [Finset.sum_congr rfl h_prev_one, Finset.sum_const, smul_eq_mul, mul_one]
  have hDm_sum : ∑ x ∈ Dm, (G.neighborFinset x ∩ Dm).card = 2 * lam := by
    rw [← h_inter_sum Dm]
    simpa [hdiv1] using h.card_interedges_edgeDistSphere_half ⟨r, rfl⟩ huv
  have hDm_card : Dm.card = 2 * (k - 1) ^ (r - 1) := by
    simpa [hdiv1] using h.card_edgeDistSphere_half ⟨r, rfl⟩ huv
  have hk_pow : k * Dm.card - Dm.card = 2 * (k - 1) ^ r := by
    rw [hDm_card]
    have hpow : (k - 1) ^ r = (k - 1) * (k - 1) ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    calc k * (2 * (k - 1) ^ (r - 1)) - 2 * (k - 1) ^ (r - 1)
        = (k - 1) * (2 * (k - 1) ^ (r - 1)) := by rw [Nat.sub_mul, one_mul]
      _ = 2 * ((k - 1) * (k - 1) ^ (r - 1)) := by ring
      _ = 2 * (k - 1) ^ r := by rw [← hpow]
  have hDnext_eq :
      (G.interedges Dm Dnext).card + 2 * lam = 2 * (k - 1) ^ r := by
    rw [h_inter_sum Dnext]
    have h1 : k * Dm.card =
        Dm.card + (2 * lam + ∑ x ∈ Dm, (G.neighborFinset x ∩ Dnext).card) := by
      rw [← hdeg_sum, h_sum_split, hprev_sum, hDm_sum]
    omega
  have hlam_le : lam ≤ (k - 1) ^ r := by omega
  refine ⟨hlam_le, ?_⟩
  have h_sub_eq : (G.interedges Dm Dnext).card = 2 * (k - 1) ^ r - 2 * lam := by omega
  rw [h_sub_eq, ← Nat.mul_sub_left_distrib]

private lemma exists_moore_add_sphere_le_of_even {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k r lam : ℕ} (h : IsEGR G n k (r + r) lam) :
    lam ≤ (k - 1) ^ r ∧
      ∃ d : ℕ, mooreOrderBound k (r + r) + d ≤ n ∧ 2 * ((k - 1) ^ r - lam) ≤ k * d := by
  classical
  have hk2 := h.two_le_degree
  obtain ⟨u⟩ := h.nonempty_vertex
  obtain ⟨v, huv⟩ : ∃ v, G.Adj u v := by
    have hdeg := h.2.1 u
    rw [← card_neighborFinset_eq_degree] at hdeg
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u).card)
    exact ⟨v, (mem_neighborFinset G u v).mp hv⟩
  have hg3 := h.three_le_girth
  have hdiv : (r + r) / 2 = r := by omega
  have ⟨hlam, hinter_eq⟩ := h.card_interedges_edgeDistSphere_half_succ ⟨r, rfl⟩ huv
  rw [hdiv] at hlam
  refine ⟨hlam, (edgeDistSphere G u v r).card, ?_, ?_⟩
  · let ball := (Finset.range r).biUnion (edgeDistSphere G u v)
    have hdisj_ball : (Finset.range r : Set ℕ).PairwiseDisjoint (edgeDistSphere G u v) :=
      fun i _ j _ hij ↦ disjoint_edgeDistSphere G u v hij
    have hball_card : ball.card = mooreOrderBound k (r + r) := by
      rw [Finset.card_biUnion hdisj_ball]
      simpa [hdiv] using h.sum_card_edgeDistSphere_le_half ⟨r, rfl⟩ huv
    have hdisj_next : Disjoint ball (edgeDistSphere G u v r) := by
      rw [Finset.disjoint_left]
      intro w hwb hwn
      obtain ⟨i, hi, hwi⟩ := Finset.mem_biUnion.mp hwb
      have hir : i < r := Finset.mem_range.mp hi
      exact Finset.disjoint_left.mp (disjoint_edgeDistSphere G u v (by omega : i ≠ r)) hwi hwn
    rw [← hball_card, ← Finset.card_union_of_disjoint hdisj_next, ← h.1]
    exact Finset.card_le_univ _
  · let Dnext := edgeDistSphere G u v r
    have hinter_eq' : (G.interedges (edgeDistSphere G u v (r - 1)) Dnext).card =
        2 * ((k - 1) ^ r - lam) := by
      simpa [show (r + r) / 2 - 1 = r - 1 by omega, hdiv] using hinter_eq
    rw [← hinter_eq']
    have hbij : (G.interedges (edgeDistSphere G u v (r - 1)) Dnext).card =
        ∑ w ∈ Dnext, ((G.interedges (edgeDistSphere G u v (r - 1)) Dnext).filter
          fun p ↦ p.2 = w).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨a, b⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, SimpleGraph.mk_mem_interedges_iff]
        exact ⟨fun h1 ↦ ⟨b, h1.2.1, h1, rfl⟩, fun ⟨_, _, h1, _⟩ ↦ h1⟩
      · intro w₁ _ w₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact hne (hp₁.2.symm.trans hp₂.2)
    rw [hbij]
    calc ∑ w ∈ Dnext,
            ((G.interedges (edgeDistSphere G u v (r - 1)) Dnext).filter fun p ↦ p.2 = w).card
        ≤ ∑ w ∈ Dnext, (G.neighborFinset w).card := by
          refine Finset.sum_le_sum fun w _ ↦ Finset.card_le_card_of_injOn Prod.fst ?_ ?_
          · intro p hp
            rcases Finset.mem_coe.mp hp |> Finset.mem_filter.mp with ⟨hp1, rfl⟩
            rw [SimpleGraph.mem_interedges_iff] at hp1
            exact (mem_neighborFinset G p.2 p.1).mpr hp1.2.2.symm
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
            exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
      _ = k * Dnext.card := by
          rw [Finset.sum_congr rfl fun w _ ↦ by rw [card_neighborFinset_eq_degree, h.2.1 w],
            Finset.sum_const, smul_eq_mul, mul_comm]

/-- In any $\mathrm{egr}(n, k, g, \lambda)$ graph of even girth $g$, the cycle-incidence parameter
satisfies $\lambda \le (k - 1)^{g/2}$. -/
theorem IsEGR.lam_le_pow_half_of_even {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam : ℕ} (h : IsEGR G n k g lam) (heven : Even g) :
    lam ≤ (k - 1) ^ (g / 2) := by
  obtain ⟨r, rfl⟩ := heven
  rw [show (r + r) / 2 = r by omega]
  exact (exists_moore_add_sphere_le_of_even h).1

/-- **DFJR lower bound (even girth)**: for every $\mathrm{egr}(n, k, g, \lambda)$ graph with even
girth $g \ge 4$ and $k \ge 2$,
$n_0(k, g) + \lceil 2 ((k - 1)^{g/2} - \lambda) / k \rceil \le n$. -/
theorem IsEGR.dfjr_even_le_order {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam : ℕ} (h : IsEGR G n k g lam) (heven : Even g) :
    mooreOrderBound k g + (2 * ((k - 1) ^ (g / 2) - lam) ⌈/⌉ k) ≤ n := by
  have hk2 := h.two_le_degree
  obtain ⟨r, rfl⟩ := heven
  rw [show (r + r) / 2 = r by omega]
  obtain ⟨_, d, hd_le, hmul⟩ := exists_moore_add_sphere_le_of_even h
  have hceil : 2 * ((k - 1) ^ r - lam) ⌈/⌉ k ≤ d :=
    (ceilDiv_le_iff_le_mul (by omega : 0 < k)).mpr hmul
  omega

/-- **DFJR lower bound on `extremalOrder` (even girth)**: whenever an
$\mathrm{egr}(\cdot, k, g, \lambda)$ graph exists for even $g$,
$n_0(k, g) + \lceil 2 ((k - 1)^{g/2} - \lambda) / k \rceil \le n(k, g, \lambda)$. -/
theorem dfjr_even_le_extremalOrder {k g lam : ℕ} (heven : Even g)
    (hex : ∃ n, ExistsEGR n k g lam) :
    mooreOrderBound k g + (2 * ((k - 1) ^ (g / 2) - lam) ⌈/⌉ k) ≤ extremalOrder k g lam := by
  obtain ⟨G, _, hG⟩ := existsEGR_extremalOrder hex
  exact hG.dfjr_even_le_order heven

/-- **DFJR lower bound (bipartite case)**: for every bipartite $\mathrm{egr}(n, k, g, \lambda)$
graph with $k \ge 2$,
$n_0(k, g) + 2 \lceil ((k - 1)^{g/2} - \lambda) / k \rceil \le n$. -/
theorem IsBipartiteEGR.dfjr_bipartite_le_order {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam : ℕ} (h : IsBipartiteEGR G n k g lam) :
    mooreOrderBound k g + 2 * (((k - 1) ^ (g / 2) - lam) ⌈/⌉ k) ≤ n := by
  have hk2 := h.2.two_le_degree
  have heven_n : Even n := h.even_order
  have heven_n0 : Even (mooreOrderBound k g) := even_mooreOrderBound_of_even h.even_girth
  obtain ⟨r, rfl⟩ := h.even_girth
  rw [show (r + r) / 2 = r by omega]
  obtain ⟨_, d, hd_le, hmul⟩ := exists_moore_add_sphere_le_of_even h.2
  obtain ⟨a, ha⟩ := heven_n
  obtain ⟨b, hb⟩ := heven_n0
  have hd_even : d ≤ 2 * (a - b) := by omega
  have h_half : (k - 1) ^ r - lam ≤ k * (a - b) := by
    have : 2 * ((k - 1) ^ r - lam) ≤ 2 * (k * (a - b)) :=
      hmul.trans ((Nat.mul_le_mul_left k hd_even).trans (le_of_eq (by ring)))
    omega
  have hc_ceil : ((k - 1) ^ r - lam) ⌈/⌉ k ≤ a - b :=
    (ceilDiv_le_iff_le_mul (by omega : 0 < k)).mpr h_half
  omega

/-- **DFJR lower bound on `extremalBipartiteOrder`**: whenever a bipartite
$\mathrm{egr}(\cdot, k, g, \lambda)$ graph exists,
$n_0(k, g) + 2 \lceil ((k - 1)^{g/2} - \lambda) / k \rceil \le n_2(k, g, \lambda)$. -/
theorem dfjr_bipartite_le_extremalBipartiteOrder {k g lam : ℕ}
    (hex : ∃ n, ExistsBipartiteEGR n k g lam) :
    mooreOrderBound k g + 2 * (((k - 1) ^ (g / 2) - lam) ⌈/⌉ k) ≤
      extremalBipartiteOrder k g lam := by
  obtain ⟨G, _, hG⟩ := existsBipartiteEGR_extremalBipartiteOrder hex
  exact hG.dfjr_bipartite_le_order

/-- For natural numbers $a$ and $b > 0$, the real ceiling $\lceil a / b \rceil$ agrees with the
natural ceiling division $a \lceil/\rceil b$. -/
lemma nat_ceil_div_eq_ceilDiv (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ⌈(a : ℝ) / (b : ℝ)⌉₊ = a ⌈/⌉ b := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le, div_le_iff₀ hb_pos]
    have h1 : a ≤ b * (a ⌈/⌉ b) := (ceilDiv_le_iff_le_mul hb).mp le_rfl
    have h2 : (a : ℝ) ≤ (b : ℝ) * ((a ⌈/⌉ b : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  · rw [ceilDiv_le_iff_le_mul hb]
    have h1 : (a : ℝ) / (b : ℝ) ≤ (⌈(a : ℝ) / (b : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (a : ℝ) ≤ (b : ℝ) * (⌈(a : ℝ) / (b : ℝ)⌉₊ : ℝ) := by
      rwa [div_le_iff₀ hb_pos, mul_comm] at h1
    exact_mod_cast h2

/-- Real-ceiling identity for the even-girth DFJR excess term
$\lceil 2 \frac{(k - 1)^{g/2} - \lambda}{k} \rceil$ when $1 \le k$ and
$\lambda \le (k - 1)^{g/2}$. -/
lemma ceil_two_mul_sub_div_eq_ceilDiv {k g lam : ℕ} (hk : 1 ≤ k)
    (hlam : lam ≤ (k - 1) ^ (g / 2)) :
    ⌈2 * (((k - 1 : ℝ) ^ (g / 2) - lam) / k)⌉₊ =
      2 * ((k - 1) ^ (g / 2) - lam) ⌈/⌉ k := by
  have hcast : 2 * (((k - 1 : ℝ) ^ (g / 2) - lam) / k) =
      ((2 * ((k - 1) ^ (g / 2) - lam) : ℕ) : ℝ) / (k : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hlam, Nat.cast_pow, Nat.cast_sub hk,
      Nat.cast_one]
    ring
  rw [hcast, nat_ceil_div_eq_ceilDiv _ (by omega)]

/-- Real-ceiling identity for the bipartite DFJR excess term
$\lceil \frac{(k - 1)^{g/2} - \lambda}{k} \rceil$ when $1 \le k$ and
$\lambda \le (k - 1)^{g/2}$. -/
lemma ceil_sub_div_eq_ceilDiv {k g lam : ℕ} (hk : 1 ≤ k)
    (hlam : lam ≤ (k - 1) ^ (g / 2)) :
    ⌈((k - 1 : ℝ) ^ (g / 2) - lam) / k⌉₊ =
      ((k - 1) ^ (g / 2) - lam) ⌈/⌉ k := by
  have hcast : ((k - 1 : ℝ) ^ (g / 2) - lam) / k =
      (((k - 1) ^ (g / 2) - lam : ℕ) : ℝ) / (k : ℝ) := by
    rw [Nat.cast_sub hlam, Nat.cast_pow, Nat.cast_sub hk, Nat.cast_one]
  rw [hcast, nat_ceil_div_eq_ceilDiv _ (by omega)]

/-- Real-ceiling form of the even-girth DFJR lower bound on graph order:
$n_0(k, g) + \left\lceil 2 \frac{(k - 1)^{g/2} - \lambda}{k} \right\rceil \le n$. -/
theorem IsEGR.dfjr_even_real_ceil_le_order {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam : ℕ} (h : IsEGR G n k g lam) (heven : Even g) :
    mooreOrderBound k g + ⌈2 * (((k - 1 : ℝ) ^ (g / 2) - lam) / k)⌉₊ ≤ n := by
  have hk2 := h.two_le_degree
  rw [ceil_two_mul_sub_div_eq_ceilDiv (by omega) (h.lam_le_pow_half_of_even heven)]
  exact h.dfjr_even_le_order heven

/-- Real-ceiling form of the even-girth DFJR lower bound on `extremalOrder`:
$n_0(k, g) + \left\lceil 2 \frac{(k - 1)^{g/2} - \lambda}{k} \right\rceil \le n(k, g, \lambda)$. -/
theorem dfjr_even_real_ceil_le_extremalOrder {k g lam : ℕ} (heven : Even g)
    (hex : ∃ n, ExistsEGR n k g lam) :
    mooreOrderBound k g + ⌈2 * (((k - 1 : ℝ) ^ (g / 2) - lam) / k)⌉₊ ≤
      extremalOrder k g lam := by
  obtain ⟨G, _, hG⟩ := existsEGR_extremalOrder hex
  exact hG.dfjr_even_real_ceil_le_order heven

/-- Real-ceiling form of the bipartite DFJR lower bound on graph order:
$n_0(k, g) + 2 \left\lceil \frac{(k - 1)^{g/2} - \lambda}{k} \right\rceil \le n$. -/
theorem IsBipartiteEGR.dfjr_bipartite_real_ceil_le_order {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k g lam : ℕ}
    (h : IsBipartiteEGR G n k g lam) :
    mooreOrderBound k g + 2 * ⌈((k - 1 : ℝ) ^ (g / 2) - lam) / k⌉₊ ≤ n := by
  have hk2 := h.2.two_le_degree
  rw [ceil_sub_div_eq_ceilDiv (by omega) (h.2.lam_le_pow_half_of_even h.even_girth)]
  exact h.dfjr_bipartite_le_order

/-- Real-ceiling form of the bipartite DFJR lower bound on `extremalBipartiteOrder`:
$n_0(k, g) + 2 \left\lceil \frac{(k - 1)^{g/2} - \lambda}{k} \right\rceil \le
n_2(k, g, \lambda)$. -/
theorem dfjr_bipartite_real_ceil_le_extremalBipartiteOrder {k g lam : ℕ}
    (hex : ∃ n, ExistsBipartiteEGR n k g lam) :
    mooreOrderBound k g + 2 * ⌈((k - 1 : ℝ) ^ (g / 2) - lam) / k⌉₊ ≤
      extremalBipartiteOrder k g lam := by
  obtain ⟨G, _, hG⟩ := existsBipartiteEGR_extremalBipartiteOrder hex
  exact hG.dfjr_bipartite_real_ceil_le_order

end EvenDFJR

/-! ### 2. Non-Degenerate Extremal Benchmark Witness: $K_{3,3}$ -/

section K33Witness

private lemma walk_length_four_eq {V : Type*} {G : SimpleGraph V} {u : V} (w : G.Walk u u)
    (hw : w.length = 4) :
    ∃ v1 v2 v3, ∃ (h1 : G.Adj u v1) (h2 : G.Adj v1 v2) (h3 : G.Adj v2 v3) (h4 : G.Adj v3 u),
      w = Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 .nil))) := by
  cases w with
  | nil => simp at hw
  | @cons _ v1 _ h1 r1 =>
    cases r1 with
    | nil => simp at hw
    | @cons _ v2 _ h2 r2 =>
      cases r2 with
      | nil => simp at hw
      | @cons _ v3 _ h3 r3 =>
        cases r3 with
        | nil => simp at hw
        | @cons _ v4 _ h4 r4 =>
          cases r4 with
          | nil => exact ⟨v1, v2, v3, h1, h2, h3, h4, rfl⟩
          | cons _ _ => simp at hw

/-- The complete bipartite graph $K_{3,3}$ on `Fin 3 ⊕ Fin 3` is a bipartite
$\mathrm{egr}(6, 3, 4, 4)$ graph. -/
theorem isBipartiteEGR_completeBipartiteGraph_fin_three
    (hdec : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj) :
    let _ := hdec
    IsBipartiteEGR (completeBipartiteGraph (Fin 3) (Fin 3)) 6 3 4 4 := by
  let _ := hdec
  classical
  let K33 := completeBipartiteGraph (Fin 3) (Fin 3)
  have hBip : K33.IsBipartite :=
    (SimpleGraph.IsBipartiteWith.completeBipartiteGraph (Fin 3) (Fin 3)).isBipartite
  have hReg : K33.IsRegularOfDegree 3 := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    rcases v with a | b
    · have hset : K33.neighborFinset (Sum.inl a) = Finset.univ.image Sum.inr := by
        ext w; rcases w with c | d <;> simp [K33]
      rw [hset, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
    · have hset : K33.neighborFinset (Sum.inr b) = Finset.univ.image Sum.inl := by
        ext w; rcases w with c | d <;> simp [K33]
      rw [hset, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
  have h01 : K33.Adj (Sum.inl 0) (Sum.inr 0) := by simp [K33]
  have h12 : K33.Adj (Sum.inr 0) (Sum.inl 1) := by simp [K33]
  have h23 : K33.Adj (Sum.inl 1) (Sum.inr 1) := by simp [K33]
  have h30 : K33.Adj (Sum.inr 1) (Sum.inl 0) := by simp [K33]
  let w4 : K33.Walk (Sum.inl 0) (Sum.inl 0) :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h30 .nil)))
  have hw4_cyc : w4.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · simp [Walk.isPath_def]
    · simp
  have hNotAcyc : ¬ K33.IsAcyclic := fun h ↦ h w4 hw4_cyc
  have heg_le : K33.egirth ≤ 4 := hw4_cyc.egirth_le_length.trans (by simp [w4])
  have heg_ge : (4 : ℕ∞) ≤ K33.egirth := by
    rw [le_egirth]
    intro u c hc
    have h3 : 3 ≤ c.length := hc.three_le_length
    have hev : Even c.length := isBipartite_iff_forall_walk_even.mp hBip u c
    obtain ⟨m, hm⟩ := hev
    exact_mod_cast (by omega : 4 ≤ c.length)
  have hg4 : K33.girth = 4 := by
    have heg4 : K33.egirth = 4 := le_antisymm heg_le heg_ge
    rw [girth, heg4]
    simp
  refine ⟨hBip, Fintype.card_sum.trans (by simp), hReg, hNotAcyc, hg4, ?_⟩
  intro e he
  rw [edgeCycleCount_eq_card_filter]
  have he_ab : ∃ a b : Fin 3, e = s(Sum.inl a, Sum.inr b) := by
    induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeSet] at he
    rcases x with a | b <;> rcases y with c | d
    · simp at he
    · exact ⟨a, d, rfl⟩
    · exact ⟨c, b, Sym2.eq_swap⟩
    · simp at he
  rcases he_ab with ⟨a, b, rfl⟩
  let S : Finset (Fin 3 × Fin 3) := (Finset.univ.erase a) ×ˢ (Finset.univ.erase b)
  have hS_card : S.card = 4 := by
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  let mkWalk : Fin 3 × Fin 3 → K33.Walk (Sum.inl a) (Sum.inl a) := fun cd ↦
    Walk.cons (by simp [K33] : K33.Adj (Sum.inl a) (Sum.inr b))
      (Walk.cons (by simp [K33] : K33.Adj (Sum.inr b) (Sum.inl cd.1))
        (Walk.cons (by simp [K33] : K33.Adj (Sum.inl cd.1) (Sum.inr cd.2))
          (Walk.cons (by simp [K33] : K33.Adj (Sum.inr cd.2) (Sum.inl a)) .nil)))
  have hmk_cyc : ∀ cd ∈ S, (mkWalk cd).IsCycle := by
    rintro ⟨c, d⟩ hcd
    rcases Finset.mem_product.mp hcd with ⟨hc, hd⟩
    have hca : c ≠ a := (Finset.mem_erase.mp hc).1
    have hdb : d ≠ b := (Finset.mem_erase.mp hd).1
    rw [Walk.cons_isCycle_iff]
    dsimp only [mkWalk]
    refine ⟨?_, ?_⟩
    · rw [Walk.isPath_def]
      simp [hca, hdb.symm]
    · simp [hca.symm, hdb.symm]
  let fwd : ∀ cd ∈ S, SimpleCycle K33 := fun cd hcd ↦
    SimpleCycle.ofWalk (mkWalk cd) (hmk_cyc cd hcd)
  refine (Finset.card_bij fwd ?_ ?_ ?_).symm.trans hS_card
  · intro cd hcd
    dsimp only [fwd, mkWalk]
    rw [Finset.mem_filter, mem_cyclesOfLength, SimpleCycle.length_ofWalk,
      SimpleCycle.mem_edges_ofWalk_iff]
    exact ⟨by simp, by simp⟩
  · intro ⟨c₁, d₁⟩ h₁ ⟨c₂, d₂⟩ h₂ heq
    rcases Finset.mem_product.mp h₁ with ⟨hc₁_mem, hd₁_mem⟩
    have hc₁a : c₁ ≠ a := (Finset.mem_erase.mp hc₁_mem).1
    have hd₁b : d₁ ≠ b := (Finset.mem_erase.mp hd₁_mem).1
    have he2 : s(Sum.inr b, Sum.inl c₁) ∈ (fwd (c₂, d₂) h₂).edges := by
      rw [← heq]; dsimp only [fwd, mkWalk]; rw [SimpleCycle.mem_edges_ofWalk_iff]; simp
    have he3' : s(Sum.inl c₁, Sum.inr d₁) ∈ (fwd (c₂, d₂) h₂).edges := by
      rw [← heq]; dsimp only [fwd, mkWalk]; rw [SimpleCycle.mem_edges_ofWalk_iff]; simp
    dsimp only [fwd, mkWalk] at he2 he3'
    rw [SimpleCycle.mem_edges_ofWalk_iff] at he2 he3'
    have hc_eq : c₁ = c₂ := by
      have h_or : c₁ = c₂ ∨ b = d₂ ∧ c₁ = c₂ := by simpa [hc₁a] using he2
      rcases h_or with rfl | ⟨_, rfl⟩ <;> rfl
    subst hc_eq
    have hd_eq : d₁ = d₂ := by simpa [hc₁a, hd₁b] using he3'
    exact Prod.ext rfl hd_eq
  · intro γ hγ
    simp only [Finset.mem_filter, mem_cyclesOfLength] at hγ
    obtain ⟨u₀, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq
    rw [SimpleCycle.length_ofWalk] at hγ
    have ha_mem : Sum.inl a ∈ c₀.support := c₀.mem_support_of_mem_edges
      ((SimpleCycle.mem_edges_ofWalk_iff c₀ hc₀ s(Sum.inl a, Sum.inr b)).mp hγ.2)
      (Sym2.mem_mk_left _ _)
    let c₁ := c₀.rotate (Sum.inl a) ha_mem
    have hc₁ : c₁.IsCycle := hc₀.rotate ha_mem
    have hc₁l : c₁.length = 4 := (c₀.length_rotate (Sum.inl a) ha_mem).trans hγ.1
    have hab_c₁ : s(Sum.inl a, Sum.inr b) ∈ c₁.edges := by
      rw [← SimpleCycle.mem_edges_ofWalk_iff c₁ hc₁, SimpleCycle.ofWalk_rotate c₀ hc₀ ha_mem]
      exact hγ.2
    have hc₁_snd : c₁.snd = Sum.inr b ∨ c₁.penultimate = Sum.inr b := by
      cases hc₁_eq : c₁ with
      | nil => exfalso; rw [hc₁_eq] at hc₁l; simp at hc₁l
      | @cons _ w _ hadj rest =>
        have hrest_path : rest.IsPath := by
          have := hc₁.isPath_tail; rw [hc₁_eq] at this; simpa using this
        have hmem' : s(Sum.inl a, Sum.inr b) ∈ (Walk.cons hadj rest).edges := hc₁_eq ▸ hab_c₁
        rw [Walk.edges_cons, List.mem_cons] at hmem'
        rcases hmem' with he0 | herest
        · left; simp only [Walk.snd_cons]
          rcases Sym2.eq_iff.mp he0 with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2.symm
          · exact absurd h1 hadj.ne
        · right
          have hrest_nn : ¬ rest.Nil := fun hn ↦ by cases hn; simp at herest
          have hpen := (hrest_path.eq_penultimate_of_mem_edges herest).symm
          have hpen_eq : (Walk.cons hadj rest).penultimate = rest.penultimate :=
            Walk.penultimate_cons_of_not_nil hadj rest hrest_nn
          exact hpen_eq.trans hpen
    let c := if c₁.snd = Sum.inr b then c₁ else c₁.reverse
    have hc : c.IsCycle := by
      dsimp only [c]; split_ifs
      · exact hc₁
      · exact hc₁.reverse
    have hcl : c.length = 4 := by dsimp only [c]; split_ifs <;> simp [hc₁l]
    have hc_snd : c.snd = Sum.inr b := by
      dsimp only [c]; split_ifs with h1
      · exact h1
      · have hsnd_rev : c₁.reverse.snd = c₁.penultimate := by
          cases hc₁_eq : c₁ with
          | nil => exfalso; rw [hc₁_eq] at hc₁l; simp at hc₁l
          | cons _ _ => exact Walk.snd_reverse _
        rw [hsnd_rev]; exact hc₁_snd.resolve_left h1
    have hof : SimpleCycle.ofWalk c hc = SimpleCycle.ofWalk c₀ hc₀ := by
      dsimp only [c]; split_ifs
      · exact SimpleCycle.ofWalk_rotate c₀ hc₀ ha_mem
      · rw [SimpleCycle.ofWalk_reverse]; exact SimpleCycle.ofWalk_rotate c₀ hc₀ ha_mem
    obtain ⟨w1, w2, w3, hw1, hw2, hw3, hw4, hc_eq⟩ := walk_length_four_eq c hcl
    have hw1_eq : w1 = Sum.inr b := by rw [hc_eq, Walk.snd_cons] at hc_snd; exact hc_snd
    subst hw1_eq
    have hw2_inl : ∃ c', w2 = Sum.inl c' := by
      rcases w2 with c' | b'
      · exact ⟨c', rfl⟩
      · simp [K33] at hw2
    obtain ⟨c', rfl⟩ := hw2_inl
    have hw3_inr : ∃ d', w3 = Sum.inr d' := by
      rcases w3 with a' | d'
      · simp [K33] at hw3
      · exact ⟨d', rfl⟩
    obtain ⟨d', rfl⟩ := hw3_inr
    have htail_path : (Walk.cons hw2 (Walk.cons hw3 (Walk.cons hw4 .nil))).IsPath := by
      have := hc.isPath_tail; rw [hc_eq] at this; simpa using this
    have hnodup := htail_path.support_nodup
    simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at hnodup
    have hca : c' ≠ a := fun hca ↦ hnodup.2.1.2 (hca ▸ rfl)
    have hdb : d' ≠ b := fun hdb ↦ hnodup.1.2.1 (hdb ▸ rfl)
    have hcd_mem : (c', d') ∈ S := by simp [S, hca, hdb]
    refine ⟨(c', d'), hcd_mem, ?_⟩
    rw [← hof]
    apply SimpleCycle.ext
    ext e'
    rw [SimpleCycle.mem_edges_ofWalk_iff, SimpleCycle.mem_edges_ofWalk_iff, hc_eq]

/-- The complete bipartite graph $K_{3,3}$ is an extremal bipartite
$\mathrm{egr}(6, 3, 4, 4)$ graph (`extremalBipartiteOrder 3 4 4 = 6`). -/
theorem isExtremalBipartiteEGR_completeBipartiteGraph_fin_three
    (hdec : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj) :
    let _ := hdec
    IsExtremalBipartiteEGR (completeBipartiteGraph (Fin 3) (Fin 3)) 6 3 4 4 := by
  let _ := hdec
  refine ⟨isBipartiteEGR_completeBipartiteGraph_fin_three hdec, ?_⟩
  intro m ⟨G, _, hG⟩
  have hle := hG.dfjr_bipartite_le_order
  have hm0 : mooreOrderBound 3 4 = 6 := by
    rw [mooreOrderBound_of_even (by decide), mooreBoundEven_def]
    simp [Finset.sum_range_succ]
  rw [hm0] at hle
  omega

/-- The extremal bipartite order of $(k, g, \lambda) = (3, 4, 4)$ is $6$
(witnessed by $K_{3,3}$). -/
theorem extremalBipartiteOrder_three_four_four : extremalBipartiteOrder 3 4 4 = 6 := by
  let _ : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj := Classical.decRel _
  exact (isExtremalBipartiteEGR_completeBipartiteGraph_fin_three
    (Classical.decRel _)).extremalBipartiteOrder_eq

end K33Witness

end Papers.arxiv_2305_17014
