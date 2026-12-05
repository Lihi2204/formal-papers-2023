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

public import Papers.arxiv_2305_17014.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DFJR Lower Bound for Odd-Girth Edge-Girth-Regular Graphs

This module formalizes the odd-girth case of Theorem 1.3 (the Drglin–Filipovski–Jajcay–Raiman
lower bound for edge-girth-regular graphs) in Lean under standard Lean axioms. The even-girth
and bipartite cases (plus the extremal $K_{3,3}$ witness) are formalized in
`Papers.arxiv_2305_17014.EvenLowerBounds`.

## Main declarations

- **Odd-girth DFJR lower bound**:
  `Papers.arxiv_2305_17014.IsEGR.card_interedges_distSphere_half`,
  `Papers.arxiv_2305_17014.IsEGR.card_interedges_distSphere_half_succ`,
  `Papers.arxiv_2305_17014.IsEGR.dfjr_odd_le_order`,
  `Papers.arxiv_2305_17014.dfjr_odd_le_extremalOrder`.

## Source correspondence

Corresponds to `main.tex` (`\label{one}`, lines 55–69):
- Theorem 1.3 (`\label{lowerbound}`, odd girth, lines 56–61):
  `IsEGR.dfjr_odd_le_order`, `dfjr_odd_le_extremalOrder`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset
open SimpleGraph

namespace Papers.arxiv_2305_17014

/-! ### 1. Odd-Girth DFJR Lower Bound -/

section OddDFJR

private lemma no_backtrack_of_path_concat_path_reverse {V : Type*} {G : SimpleGraph V}
    {v a b : V} {h : ℕ} {p : G.Walk v a} {q : G.Walk v b} (hp : p.IsPath) (hq : q.IsPath)
    (hpl : p.length = h) (hql : q.length = h)
    (hab : G.Adj a b) (ha : G.edist v a = h) (hb : G.edist v b = h) :
    ∀ i, i + 2 ≤ ((p.concat hab).append q.reverse).length →
      ((p.concat hab).append q.reverse).getVert i ≠
        ((p.concat hab).append q.reverse).getVert (i + 2) := by
  intro i hi heq
  let w := (p.concat hab).append q.reverse
  have hlen : w.length = 2 * h + 1 := by
    simp only [w, Walk.length_append, Walk.length_concat, Walk.length_reverse, hpl, hql]
    omega
  have hp_cat_len : (p.concat hab).length = h + 1 := by simp [hpl]
  have h_le_p : ∀ j ≤ h, w.getVert j = p.getVert j := fun j hj ↦ by
    rw [show w = (p.concat hab).append q.reverse from rfl, Walk.getVert_append',
      ite_eq_left_iff.mpr (by intro hnot; omega), Walk.concat_eq_append, Walk.getVert_append',
      ite_eq_left_iff.mpr (by intro hnot; omega)]
  have h_a : w.getVert h = a := by
    rw [h_le_p h le_rfl, ← hpl, Walk.getVert_length]
  have h_b : w.getVert (h + 1) = b := by
    rw [show w = (p.concat hab).append q.reverse from rfl, Walk.getVert_append',
      ite_eq_left_iff.mpr (by intro hnot; omega), ← hp_cat_len, Walk.getVert_length]
  have h_ge_q : ∀ j ≤ h, w.getVert (h + 1 + j) = q.getVert (h - j) := fun j hj ↦ by
    rw [show w = (p.concat hab).append q.reverse from rfl, Walk.getVert_append,
      ite_eq_right_iff.mpr (by intro hnot; omega), hp_cat_len, Nat.add_sub_cancel_left,
      Walk.getVert_reverse, hql]
  rcases Nat.lt_trichotomy (i + 2) (h + 1) with h1 | h1 | h1
  · have hno : p.getVert i = p.getVert (i + 2) := by
      rwa [← h_le_p i (by omega), ← h_le_p (i + 2) (by omega)]
    have hi1 : i < p.support.length := by rw [Walk.length_support, hpl]; omega
    have hi2 : i + 2 < p.support.length := by rw [Walk.length_support, hpl]; omega
    have helem : p.support[i] = p.support[i + 2] := by
      rwa [Walk.getVert_eq_support_getElem p (by omega),
        Walk.getVert_eq_support_getElem p (by omega)] at hno
    have hidx_eq := hp.support_nodup.getElem_inj_iff.mp helem
    omega
  · have hi_eq : i = h - 1 := by omega
    have hgv : p.getVert (h - 1) = b := by
      have hheq : w.getVert i = w.getVert (i + 2) := heq
      rw [← h_le_p (h - 1) (by omega), ← hi_eq, hheq, show i + 2 = h + 1 by omega, h_b]
    have hed_b : G.edist v b ≤ (h - 1 : ℕ) := by
      have hp_take := (p.take (h - 1)).edist_le
      have hlen_t : (p.take (h - 1)).length = h - 1 := by
        rw [Walk.take_length, hpl]; omega
      have hed1 : G.edist v (p.getVert (h - 1)) ≤ (h - 1 : ℕ) :=
        hp_take.trans (by exact_mod_cast hlen_t.le)
      rwa [hgv] at hed1
    rw [hb] at hed_b
    have hlt := Nat.cast_le.mp hed_b
    have hhi : i + 2 ≤ h + 1 + h := by
      have hi' : i + 2 ≤ ((p.concat hab).append q.reverse).length := hi
      rwa [Walk.length_append, Walk.length_concat, Walk.length_reverse, hpl, hql] at hi'
    omega
  · by_cases hi_eq : i = h
    · have hh1 : 1 ≤ h := by
        have hi' : i + 2 ≤ ((p.concat hab).append q.reverse).length := hi
        rw [Walk.length_append, Walk.length_concat, Walk.length_reverse, hpl, hql] at hi'
        omega
      have hgv : q.getVert (h - 1) = a := by
        have h1' := h_ge_q 1 hh1
        have hheq : w.getVert i = w.getVert (i + 2) := heq
        rw [show h + 1 + 1 = i + 2 by omega] at h1'
        exact h1'.symm.trans (hheq.symm.trans (hi_eq ▸ h_a))
      have hed_a : G.edist v a ≤ (h - 1 : ℕ) := by
        have hq_take := (q.take (h - 1)).edist_le
        have hlen_t : (q.take (h - 1)).length = h - 1 := by
          rw [Walk.take_length, hql]; omega
        have hed1 : G.edist v (q.getVert (h - 1)) ≤ (h - 1 : ℕ) :=
          hq_take.trans (by exact_mod_cast hlen_t.le)
        rwa [hgv] at hed1
      rw [ha] at hed_a
      have hlt := Nat.cast_le.mp hed_a
      have hhi : i + 2 ≤ h + 1 + h := by
        have hi' : i + 2 ≤ ((p.concat hab).append q.reverse).length := hi
        rwa [Walk.length_append, Walk.length_concat, Walk.length_reverse, hpl, hql] at hi'
      omega
    · have hi_ge : h + 1 ≤ i := by omega
      have hhi : i + 2 ≤ h + 1 + h := by
        have hi' : i + 2 ≤ ((p.concat hab).append q.reverse).length := hi
        rwa [Walk.length_append, Walk.length_concat, Walk.length_reverse, hpl, hql] at hi'
      have hno : q.getVert (h - (i - (h + 1))) = q.getVert (h - (i + 2 - (h + 1))) := by
        rw [← h_ge_q (i - (h + 1)) (by omega), ← h_ge_q (i + 2 - (h + 1)) (by omega),
          show h + 1 + (i - (h + 1)) = i by omega,
          show h + 1 + (i + 2 - (h + 1)) = i + 2 by omega]
        exact heq
      have hlt1 : h - (i - (h + 1)) < q.support.length := by
        rw [Walk.length_support, hql]; omega
      have hlt2 : h - (i + 2 - (h + 1)) < q.support.length := by
        rw [Walk.length_support, hql]; omega
      have helem : q.support[h - (i - (h + 1))] = q.support[h - (i + 2 - (h + 1))] := by
        rwa [Walk.getVert_eq_support_getElem q (by omega),
          Walk.getVert_eq_support_getElem q (by omega)] at hno
      have hidx_eq := hq.support_nodup.getElem_inj_iff.mp helem
      omega

private lemma getVert_succ_tail_eq {V : Type*} {G : SimpleGraph V} {u a : V}
    (p : G.Walk u a) (hp_not_nil : ¬ p.Nil) (m : ℕ) :
    p.getVert (m + 1) = p.tail.getVert m := by
  cases p with
  | nil => exact absurd Walk.Nil.nil hp_not_nil
  | cons hadj q =>
    simp [Walk.tail_cons, Walk.getVert_copy]

private lemma isCycle_of_adj_distSphere {V : Type*} {G : SimpleGraph V}
    {v a b : V} {h : ℕ} (hh : 1 ≤ h) (heg : G.egirth = (2 * h + 1 : ℕ))
    {p : G.Walk v a} {q : G.Walk v b} (hp : p.IsPath) (hq : q.IsPath)
    (hpl : p.length = h) (hql : q.length = h)
    (hab : G.Adj a b) (ha : G.edist v a = h) (hb : G.edist v b = h) :
    ((p.concat hab).append q.reverse).IsCycle := by
  let w := (p.concat hab).append q.reverse
  have hw_len : (w.length : ℕ∞) = G.egirth := by
    rw [heg]
    simp only [w, Walk.length_append, Walk.length_concat, Walk.length_reverse, hpl, hql]
    exact_mod_cast (by omega : h + 1 + h = 2 * h + 1)
  have hno_back := no_backtrack_of_path_concat_path_reverse hp hq hpl hql hab ha hb
  have hfirst_last : w.snd ≠ w.penultimate := by
    have hsnd : w.snd = p.snd := by
      cases p with
      | nil => simp at hpl; omega
      | cons _ _ => simp only [w, Walk.concat_cons, Walk.cons_append, Walk.snd_cons]
    have hpen : w.penultimate = q.snd := by
      have hqr_not_nil : ¬ q.reverse.Nil := by
        rw [Walk.nil_reverse]
        exact Walk.not_nil_iff_lt_length.mpr (by omega)
      rw [show w = (p.concat hab).append q.reverse from rfl,
        penultimate_append_of_not_nil (p.concat hab) hqr_not_nil, Walk.penultimate_reverse]
    intro heq
    have hp_not_nil : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    have hq_not_nil : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    let p_tail := p.tail
    let q_tail := q.tail
    have hpt_len : p_tail.length = h - 1 := by simp [p_tail, hpl]
    have hqt_len : q_tail.length = h - 1 := by simp [q_tail, hql]
    let z := p.snd
    have hz_eq : q.snd = z := (hsnd.symm.trans (heq.trans hpen)).symm
    let q_tail' : G.Walk z b := q_tail.copy hz_eq rfl
    let c : G.Walk z z := (p_tail.concat hab).append q_tail'.reverse
    have hc_len : c.length = 2 * h - 1 := by
      simp only [c, q_tail', Walk.length_append, Walk.length_concat, Walk.length_reverse,
        Walk.length_copy, hpt_len, hqt_len]
      omega
    have hw_len_nat : w.length = 2 * h + 1 := by
      simp only [w, Walk.length_append, Walk.length_concat, Walk.length_reverse, hpl, hql]
      omega
    have hc_no_back : ∀ i, i + 2 ≤ c.length → c.getVert i ≠ c.getVert (i + 2) := by
      intro i hi heq_i
      have hidx : i + 1 + 2 ≤ w.length := by omega
      have hw_tail : ∀ j ≤ 2 * h - 1, w.getVert (j + 1) = c.getVert j := by
        intro j hj
        rcases le_or_gt (j + 1) h with hleft | hright
        · have h1 : w.getVert (j + 1) = p.getVert (j + 1) := by
            rw [show w = (p.concat hab).append q.reverse from rfl, Walk.getVert_append',
              ite_eq_left_iff.mpr (by intro hnot; simp [hpl] at hnot; omega),
              Walk.concat_eq_append, Walk.getVert_append',
              ite_eq_left_iff.mpr (by intro hnot; rw [hpl] at hnot; omega)]
          have h2 : c.getVert j = p_tail.getVert j := by
            rw [show c = (p_tail.concat hab).append q_tail'.reverse from rfl, Walk.getVert_append',
              ite_eq_left_iff.mpr (by intro hnot; simp [hpt_len] at hnot; omega),
              Walk.concat_eq_append, Walk.getVert_append',
              ite_eq_left_iff.mpr (by intro hnot; rw [hpt_len] at hnot; omega)]
          rw [h1, h2, getVert_succ_tail_eq p hp_not_nil j]
        · have h1 : w.getVert (j + 1) = q.getVert (2 * h + 1 - (j + 1)) := by
            rw [show w = (p.concat hab).append q.reverse from rfl, Walk.getVert_append,
              ite_eq_right_iff.mpr (by intro hnot; simp [hpl] at hnot; omega),
              Walk.length_concat, hpl, Walk.getVert_reverse, hql]
            congr 1; omega
          have h2 : c.getVert j = q_tail'.getVert (2 * h - 1 - j) := by
            rw [show c = (p_tail.concat hab).append q_tail'.reverse from rfl, Walk.getVert_append,
              ite_eq_right_iff.mpr (by intro hnot; simp [hpt_len] at hnot; omega),
              Walk.length_concat, hpt_len, Walk.getVert_reverse]
            simp only [q_tail', Walk.length_copy, hqt_len]
            congr 1; omega
          rw [h1, h2]
          have hsub_eq : 2 * h + 1 - (j + 1) = (2 * h - 1 - j) + 1 := by omega
          rw [hsub_eq, getVert_succ_tail_eq q hq_not_nil (2 * h - 1 - j), Walk.getVert_copy]
      have h1 := hw_tail i (by omega)
      have h2 := hw_tail (i + 2) (by omega)
      exact hno_back (i + 1) hidx (h1.trans (heq_i.trans h2.symm))
    have hc_pos : 0 < c.length := by omega
    obtain ⟨_, cyc, hcyc, hcyc_le⟩ := exists_isCycle_le_of_no_backtrack c hc_pos hc_no_back
    have hlt : (cyc.length : ℕ∞) < G.egirth := by
      rw [heg]
      exact_mod_cast (by omega : cyc.length < 2 * h + 1)
    exact not_le_of_gt hlt hcyc.egirth_le_length
  exact isCycle_of_length_eq_egirth hw_len hno_back hfirst_last

/-- Ordered interedges inside the half-girth distance sphere $D_h(v)$ ($h = (g - 1) / 2$)
have cardinality $k \lambda$ in an $\mathrm{egr}(n, k, g, \lambda)$ graph of odd girth $g$
(twice the number of undirected edges inside $D_h(v)$). -/
theorem IsEGR.card_interedges_distSphere_half {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam : ℕ} (h : IsEGR G n k g lam) (hodd : Odd g) (v : V) :
    (G.interedges (distSphere G v ((g - 1) / 2)) (distSphere G v ((g - 1) / 2))).card =
      k * lam := by
  classical
  have hg3 := h.three_le_girth
  obtain ⟨r, rfl⟩ := hodd
  have hr1 : 1 ≤ r := by omega
  have hdiv : (2 * r + 1 - 1) / 2 = r := by omega
  rw [hdiv]
  have heg : G.egirth = (2 * r + 1 : ℕ) := h.egirth_eq
  have hg_lt : (2 * r : ℕ∞) < G.egirth := by
    rw [heg]; exact_mod_cast (by omega : 2 * r < 2 * r + 1)
  have hex : ∀ x ∈ distSphere G v r, ∃ p : G.Walk v x, p.IsPath ∧ p.length = r := fun x hx ↦ by
    obtain ⟨p, hp, hpl, _⟩ := exists_unique_path_of_edist_eq (mem_distSphere.mp hx) hg_lt
    exact ⟨p, hp, hpl⟩
  let Cv : Finset (SimpleCycle G) :=
    (G.cyclesOfLength (2 * r + 1)).filter fun γ ↦ ∃ e ∈ γ.edges, v ∈ e
  have hCv_card : 2 * Cv.card = k * lam := by
    have := h.two_mul_vertexCycleCount_girth v
    rwa [vertexCycleCount_eq_card_filter] at this
  let Dh := distSphere G v r
  let edgesDh : Finset (Sym2 V) := (G.interedges Dh Dh).image fun p ↦ s(p.1, p.2)
  have h_inter_eq : (G.interedges Dh Dh).card = 2 * edgesDh.card := by
    have hbij : (G.interedges Dh Dh).card =
        ∑ e ∈ edgesDh, ((G.interedges Dh Dh).filter fun p ↦ s(p.1, p.2) = e).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨a, b⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, edgesDh, Finset.mem_image]
        exact ⟨fun h1 ↦ ⟨s(a, b), ⟨⟨(a, b), h1, rfl⟩, h1, rfl⟩⟩,
          fun ⟨_, _, h1, _⟩ ↦ h1⟩
      · intro e₁ _ e₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact hne (hp₁.2.symm.trans hp₂.2)
    have hfib : ∀ e ∈ edgesDh,
        ((G.interedges Dh Dh).filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
      rw [SimpleGraph.mk_mem_interedges_iff] at hab
      have hset : ((G.interedges Dh Dh).filter fun p ↦ s(p.1, p.2) = s(a, b)) =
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
  have hex_pair : ∀ e ∈ edgesDh, ∃ a : V × V, a.1 ∈ Dh ∧ a.2 ∈ Dh ∧ G.Adj a.1 a.2 ∧
      s(a.1, a.2) = e := fun e he ↦ by
    rcases Finset.mem_image.mp he with ⟨a, ha, rfl⟩
    rw [SimpleGraph.mem_interedges_iff] at ha
    exact ⟨a, ha.1, ha.2.1, ha.2.2, rfl⟩
  let cycleOfEdge : ∀ e ∈ edgesDh, SimpleCycle G := fun e he ↦
    let a := Classical.choose (hex_pair e he)
    let ha_spec := Classical.choose_spec (hex_pair e he)
    let p := Classical.choose (hex a.1 ha_spec.1)
    let q := Classical.choose (hex a.2 ha_spec.2.1)
    let hp_spec := Classical.choose_spec (hex a.1 ha_spec.1)
    let hq_spec := Classical.choose_spec (hex a.2 ha_spec.2.1)
    SimpleCycle.ofWalk ((p.concat ha_spec.2.2.1).append q.reverse)
      (isCycle_of_adj_distSphere hr1 heg hp_spec.1 hq_spec.1 hp_spec.2 hq_spec.2 ha_spec.2.2.1
        (mem_distSphere.mp ha_spec.1) (mem_distSphere.mp ha_spec.2.1))
  have h_bij_edges : edgesDh.card = Cv.card := by
    refine Finset.card_bij cycleOfEdge ?_ ?_ ?_
    · intro e he
      dsimp only [cycleOfEdge]
      set a := Classical.choose (hex_pair e he)
      have ha_spec := Classical.choose_spec (hex_pair e he)
      set p := Classical.choose (hex a.1 ha_spec.1)
      have hp_spec := Classical.choose_spec (hex a.1 ha_spec.1)
      have hq_spec := Classical.choose_spec (hex a.2 ha_spec.2.1)
      rw [Finset.mem_filter, mem_cyclesOfLength, SimpleCycle.length_ofWalk]
      refine ⟨?_, s(v, p.snd), ?_, Sym2.mem_mk_left v p.snd⟩
      · simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse,
          hp_spec.2, hq_spec.2]
        omega
      · rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_append, List.mem_append,
          Walk.concat_eq_append, Walk.edges_append, List.mem_append]
        exact Or.inl (Or.inl (Walk.mk_start_snd_mem_edges
          (Walk.not_nil_iff_lt_length.mpr (by omega))))
    · intro e₁ he₁ e₂ he₂ heq
      dsimp only [cycleOfEdge] at heq
      set a₁ := Classical.choose (hex_pair e₁ he₁)
      have ha₁_spec := Classical.choose_spec (hex_pair e₁ he₁)
      set p₁ := Classical.choose (hex a₁.1 ha₁_spec.1)
      set q₁ := Classical.choose (hex a₁.2 ha₁_spec.2.1)
      set a₂ := Classical.choose (hex_pair e₂ he₂)
      have ha₂_spec := Classical.choose_spec (hex_pair e₂ he₂)
      set p₂ := Classical.choose (hex a₂.1 ha₂_spec.1)
      set q₂ := Classical.choose (hex a₂.2 ha₂_spec.2.1)
      have hp₂_spec := Classical.choose_spec (hex a₂.1 ha₂_spec.1)
      have hq₂_spec := Classical.choose_spec (hex a₂.2 ha₂_spec.2.1)
      have hs_mem1 : s(a₁.1, a₁.2) ∈
          ((p₁.concat ha₁_spec.2.2.1).append q₁.reverse).edges := by
        rw [Walk.edges_append, List.mem_append, Walk.edges_concat, List.concat_eq_append]
        exact Or.inl (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
      have hs_mem2 : s(a₁.1, a₁.2) ∈
          ((p₂.concat ha₂_spec.2.2.1).append q₂.reverse).edges := by
        have hmem_e : s(a₁.1, a₁.2) ∈ (cycleOfEdge e₁ he₁).edges := by
          dsimp only [cycleOfEdge]
          rwa [SimpleCycle.mem_edges_ofWalk_iff]
        have hmem_e2 : s(a₁.1, a₁.2) ∈ (cycleOfEdge e₂ he₂).edges := by
          have hcongr := congrArg SimpleCycle.edges heq
          change (cycleOfEdge e₁ he₁).edges = (cycleOfEdge e₂ he₂).edges at hcongr
          exact hcongr ▸ hmem_e
        dsimp only [cycleOfEdge] at hmem_e2
        rwa [SimpleCycle.mem_edges_ofWalk_iff] at hmem_e2
      rw [Walk.edges_append, List.mem_append] at hs_mem2
      rcases hs_mem2 with hp2_mem | hq2_mem
      · rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
          at hp2_mem
        rcases hp2_mem with hp2_edge | he_eq
        · exfalso
          obtain ⟨i, hi, hid⟩ := List.mem_iff_getElem.mp hp2_edge
          have hi_p2 : i < p₂.length := by simpa using hi
          have hi_lt : i < r := hp₂_spec.2 ▸ hi_p2
          rw [Walk.getElem_edges] at hid
          have hlt_v : p₂.getVert i ∈ s(a₁.1, a₁.2) := by
            rw [← hid]; exact Sym2.mem_mk_left _ _
          have hz_lt : G.edist v (p₂.getVert i) < r := by
            have hed_le : G.edist v (p₂.getVert i) ≤ i :=
              (p₂.take i).edist_le.trans (by
                rw [Walk.take_length, hp₂_spec.2]; exact_mod_cast Nat.min_le_left i r)
            exact lt_of_le_of_lt hed_le (by exact_mod_cast hi_lt)
          rcases Sym2.mem_iff.mp hlt_v with hza | hza
          · have h1 := mem_distSphere.mp ha₁_spec.1
            rw [← hza] at h1
            rw [h1] at hz_lt; exact lt_irrefl _ hz_lt
          · have h1 := mem_distSphere.mp ha₁_spec.2.1
            rw [← hza] at h1
            rw [h1] at hz_lt; exact lt_irrefl _ hz_lt
        · exact ha₁_spec.2.2.2.symm.trans (he_eq.trans ha₂_spec.2.2.2)
      · exfalso
        rw [Walk.edges_reverse, List.mem_reverse] at hq2_mem
        obtain ⟨i, hi, hid⟩ := List.mem_iff_getElem.mp hq2_mem
        have hi_q2 : i < q₂.length := by simpa using hi
        have hi_lt : i < r := hq₂_spec.2 ▸ hi_q2
        rw [Walk.getElem_edges] at hid
        have hlt_v : q₂.getVert i ∈ s(a₁.1, a₁.2) := by
          rw [← hid]; exact Sym2.mem_mk_left _ _
        have hz_lt : G.edist v (q₂.getVert i) < r := by
          have hed_le : G.edist v (q₂.getVert i) ≤ i :=
            (q₂.take i).edist_le.trans (by
              rw [Walk.take_length, hq₂_spec.2]; exact_mod_cast Nat.min_le_left i r)
          exact lt_of_le_of_lt hed_le (by exact_mod_cast hi_lt)
        rcases Sym2.mem_iff.mp hlt_v with hza | hza
        · have h1 := mem_distSphere.mp ha₁_spec.1
          rw [← hza] at h1
          rw [h1] at hz_lt; exact lt_irrefl _ hz_lt
        · have h1 := mem_distSphere.mp ha₁_spec.2.1
          rw [← hza] at h1
          rw [h1] at hz_lt; exact lt_irrefl _ hz_lt
    · intro γ hγ
      simp only [Cv, Finset.mem_filter, mem_cyclesOfLength] at hγ
      obtain ⟨u₀, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq
      rw [SimpleCycle.length_ofWalk] at hγ
      have hvc : v ∈ c₀.support := by
        rcases hγ.2 with ⟨e₀, he₀, hve₀⟩
        exact c₀.mem_support_of_mem_edges ((SimpleCycle.mem_edges_ofWalk_iff c₀ hc₀ e₀).mp he₀)
          hve₀
      let c := c₀.rotate v hvc
      have hc : c.IsCycle := hc₀.rotate hvc
      have hcl : c.length = 2 * r + 1 := by rw [c₀.length_rotate v hvc, hγ.1]
      have hof : SimpleCycle.ofWalk c hc = SimpleCycle.ofWalk c₀ hc₀ :=
        SimpleCycle.ofWalk_rotate c₀ hc₀ hvc
      let x := c.getVert r
      let y := c.getVert (r + 1)
      have hxy_adj : G.Adj x y := c.adj_getVert_succ (by rw [hcl]; omega)
      have hx_mem : x ∈ Dh := by
        rw [mem_distSphere]
        refine le_antisymm ?_ ?_
        · exact (c.take r).edist_le.trans (by
            rw [Walk.take_length, hcl]; exact_mod_cast Nat.min_le_left r (2 * r + 1))
        · by_contra! hlt
          have hxr : G.edist v x ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt le_top)
          obtain ⟨p₀, hp₀, hp₀_len⟩ := (reachable_of_edist_ne_top hxr).exists_path_of_dist
          have hdist_lt : p₀.length < r := by
            have := (reachable_of_edist_ne_top hxr).coe_dist_eq_edist
            rw [← hp₀_len] at this
            exact Nat.cast_lt.mp (this.symm ▸ hlt)
          let c_left : G.Walk v x := c.take r
          have hc_left_path : c_left.IsPath := hc.isPath_take (by rw [hcl]; omega)
          have hc_left_len : c_left.length = r := by rw [Walk.take_length, hcl]; omega
          have hne : c_left ≠ p₀ := fun heq ↦ by
            have := congrArg Walk.length heq
            omega
          obtain ⟨_, _, _, c', hc', hc'_len⟩ :=
            hc_left_path.exists_isCycle_length_le_add_of_ne hp₀ hne
          have hlt_eg : (c'.length : ℕ∞) < G.egirth := by
            rw [heg]; exact_mod_cast (by omega : c'.length < 2 * r + 1)
          exact not_le_of_gt hlt_eg hc'.egirth_le_length
      have hy_mem : y ∈ Dh := by
        rw [mem_distSphere]
        let c_right : G.Walk v y := (c.drop (r + 1)).reverse
        have hcr_len : c_right.length = r := by
          rw [Walk.length_reverse, Walk.drop_length, hcl]; omega
        have hcr_path : c_right.IsPath := by
          rw [Walk.isPath_reverse_iff]
          exact hc.isPath_drop (by omega : 0 < r + 1)
        refine le_antisymm (c_right.edist_le.trans (by rw [hcr_len])) ?_
        by_contra! hlt
        have hyr : G.edist v y ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt le_top)
        obtain ⟨p₀, hp₀, hp₀_len⟩ := (reachable_of_edist_ne_top hyr).exists_path_of_dist
        have hdist_lt : p₀.length < r := by
          have := (reachable_of_edist_ne_top hyr).coe_dist_eq_edist
          rw [← hp₀_len] at this
          exact Nat.cast_lt.mp (this.symm ▸ hlt)
        have hne : c_right ≠ p₀ := fun heq ↦ by
          have := congrArg Walk.length heq
          omega
        obtain ⟨_, _, _, c', hc', hc'_len⟩ :=
          hcr_path.exists_isCycle_length_le_add_of_ne hp₀ hne
        have hlt_eg : (c'.length : ℕ∞) < G.egirth := by
          rw [heg]; exact_mod_cast (by omega : c'.length < 2 * r + 1)
        exact not_le_of_gt hlt_eg hc'.egirth_le_length
      have he_mem : s(x, y) ∈ edgesDh :=
        Finset.mem_image.mpr
          ⟨(x, y), (SimpleGraph.mk_mem_interedges_iff (G := G)).mpr ⟨hx_mem, hy_mem, hxy_adj⟩, rfl⟩
      refine ⟨s(x, y), he_mem, ?_⟩
      dsimp only [cycleOfEdge]
      set a := Classical.choose (hex_pair s(x, y) he_mem)
      have ha_spec := Classical.choose_spec (hex_pair s(x, y) he_mem)
      set p := Classical.choose (hex a.1 ha_spec.1)
      set q := Classical.choose (hex a.2 ha_spec.2.1)
      have hp_spec := Classical.choose_spec (hex a.1 ha_spec.1)
      have hq_spec := Classical.choose_spec (hex a.2 ha_spec.2.1)
      rw [← hof]
      have h_pair_eq : s(a.1, a.2) = s(x, y) := ha_spec.2.2.2
      have h_c_left : (c.take r).IsPath ∧ (c.take r).length = r :=
        ⟨hc.isPath_take (by rw [hcl]; omega), by rw [Walk.take_length, hcl]; omega⟩
      have h_c_right : (c.drop (r + 1)).reverse.IsPath ∧
          (c.drop (r + 1)).reverse.length = r := by
        refine ⟨?_, by rw [Walk.length_reverse, Walk.drop_length, hcl]; omega⟩
        rw [Walk.isPath_reverse_iff]
        exact hc.isPath_drop (by omega : 0 < r + 1)
      have heq_edges : c.edges = c.edges.take r ++ s(x, y) :: c.edges.drop (r + 1) := by
        have hr_lt : r < c.edges.length := by rw [Walk.length_edges, hcl]; omega
        have hget : c.edges[r] = s(x, y) := Walk.getElem_edges hr_lt
        rw [← hget, ← List.drop_eq_getElem_cons hr_lt, List.take_append_drop]
      rcases Sym2.eq_iff.mp h_pair_eq with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
      · have hp_eq : p = (c.take r).copy rfl ha1.symm := by
          obtain ⟨_, _, _, huniq⟩ :=
            exists_unique_path_of_edist_eq (mem_distSphere.mp ha_spec.1) hg_lt
          exact (huniq p hp_spec.1 hp_spec.2).trans
            (huniq _ ((Walk.isPath_copy _ _ _).mpr h_c_left.1) (by simp [h_c_left.2])).symm
        have hq_eq : q = (c.drop (r + 1)).reverse.copy rfl ha2.symm := by
          obtain ⟨_, _, _, huniq⟩ :=
            exists_unique_path_of_edist_eq (mem_distSphere.mp ha_spec.2.1) hg_lt
          exact (huniq q hq_spec.1 hq_spec.2).trans
            (huniq _ ((Walk.isPath_copy _ _ _).mpr h_c_right.1) (by simp [h_c_right.2])).symm
        apply SimpleCycle.ext
        ext e'
        rw [SimpleCycle.mem_edges_ofWalk_iff, SimpleCycle.mem_edges_ofWalk_iff,
          Walk.edges_append, List.mem_append, Walk.edges_concat, List.concat_eq_append,
          List.mem_append, List.mem_singleton, Walk.edges_reverse, List.mem_reverse]
        have hpe : p.edges = (c.take r).edges := by rw [hp_eq, Walk.edges_copy]
        have hqe : q.edges = (c.drop (r + 1)).reverse.edges := by rw [hq_eq, Walk.edges_copy]
        rw [hpe, hqe, Walk.edges_reverse, List.mem_reverse, Walk.edges_take, Walk.edges_drop,
          h_pair_eq]
        conv_rhs => rw [heq_edges]
        simp only [List.mem_append, List.mem_cons]
        tauto
      · have hp_eq : p = (c.drop (r + 1)).reverse.copy rfl ha1.symm := by
          obtain ⟨_, _, _, huniq⟩ :=
            exists_unique_path_of_edist_eq (mem_distSphere.mp ha_spec.1) hg_lt
          exact (huniq p hp_spec.1 hp_spec.2).trans
            (huniq _ ((Walk.isPath_copy _ _ _).mpr h_c_right.1) (by simp [h_c_right.2])).symm
        have hq_eq : q = (c.take r).copy rfl ha2.symm := by
          obtain ⟨_, _, _, huniq⟩ :=
            exists_unique_path_of_edist_eq (mem_distSphere.mp ha_spec.2.1) hg_lt
          exact (huniq q hq_spec.1 hq_spec.2).trans
            (huniq _ ((Walk.isPath_copy _ _ _).mpr h_c_left.1) (by simp [h_c_left.2])).symm
        apply SimpleCycle.ext
        ext e'
        rw [SimpleCycle.mem_edges_ofWalk_iff, SimpleCycle.mem_edges_ofWalk_iff,
          Walk.edges_append, List.mem_append, Walk.edges_concat, List.concat_eq_append,
          List.mem_append, List.mem_singleton, Walk.edges_reverse, List.mem_reverse]
        have hpe : p.edges = (c.drop (r + 1)).reverse.edges := by rw [hp_eq, Walk.edges_copy]
        have hqe : q.edges = (c.take r).edges := by rw [hq_eq, Walk.edges_copy]
        rw [hpe, hqe, Walk.edges_reverse, List.mem_reverse, Walk.edges_take, Walk.edges_drop,
          h_pair_eq]
        conv_rhs => rw [heq_edges]
        simp only [List.mem_append, List.mem_cons]
        tauto
  rw [h_inter_eq, h_bij_edges, hCv_card]

/-- Ordered edges between $D_h(v)$ and $D_{h+1}(v)$ ($h = (g - 1) / 2$) have cardinality
$k ((k - 1)^h - \lambda)$, and hence $\lambda \le (k - 1)^h$, in an
$\mathrm{egr}(n, k, g, \lambda)$ graph of odd girth $g$. -/
theorem IsEGR.card_interedges_distSphere_half_succ {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam : ℕ} (h : IsEGR G n k g lam) (hodd : Odd g) (v : V) :
    lam ≤ (k - 1) ^ ((g - 1) / 2) ∧
      (G.interedges (distSphere G v ((g - 1) / 2)) (distSphere G v ((g - 1) / 2 + 1))).card =
        k * ((k - 1) ^ ((g - 1) / 2) - lam) := by
  classical
  have hg3 := h.three_le_girth
  have hk2 := h.two_le_degree
  obtain ⟨r, rfl⟩ := hodd
  have hdiv : (2 * r + 1 - 1) / 2 = r := by omega
  have hr1 : 1 ≤ r := by omega
  rw [hdiv]
  let Dh := distSphere G v r
  let Dprev := distSphere G v (r - 1)
  let Dnext := distSphere G v (r + 1)
  have hdeg_sum : ∑ x ∈ Dh, (G.neighborFinset x).card = k * Dh.card := by
    rw [Finset.sum_congr rfl fun x _ ↦ by rw [card_neighborFinset_eq_degree, h.2.1 x],
      Finset.sum_const, smul_eq_mul, mul_comm]
  have h_part : ∀ x ∈ Dh,
      G.neighborFinset x =
        (G.neighborFinset x ∩ Dprev) ∪ (G.neighborFinset x ∩ Dh) ∪
          (G.neighborFinset x ∩ Dnext) := by
    intro x hx
    ext y
    simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset]
    refine ⟨fun hadj ↦ ?_, fun hy ↦ by rcases hy with (⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩ <;> exact h1⟩
    have hx_ed : G.edist v x = r := mem_distSphere.mp hx
    have hle : G.edist v y ≤ (r + 1 : ℕ) := by
      calc G.edist v y ≤ G.edist v x + G.edist x y := G.edist_triangle
        _ = (r : ℕ∞) + 1 := by rw [hx_ed, edist_eq_one_iff_adj.mpr hadj]
        _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    have hge : (r - 1 : ℕ) ≤ G.edist v y := by
      have htri : G.edist v x ≤ G.edist v y + G.edist y x := G.edist_triangle
      rw [hx_ed, edist_eq_one_iff_adj.mpr hadj.symm] at htri
      cases hy_ed : G.edist v y with
      | top => exact le_top
      | coe d =>
        rw [hy_ed] at htri
        norm_cast at htri ⊢
        omega
    cases hy_ed : G.edist v y with
    | top =>
      rw [hy_ed] at hle
      exact absurd hle (by simp)
    | coe d =>
      rw [hy_ed] at hle hge
      have hd_le : d ≤ r + 1 := Nat.cast_le.mp hle
      have hd_ge : r - 1 ≤ d := Nat.cast_le.mp hge
      rcases (by omega : d = r - 1 ∨ d = r ∨ d = r + 1) with hd | hd | hd
      · exact Or.inl (Or.inl ⟨hadj, mem_distSphere.mpr (by rw [hy_ed, hd])⟩)
      · exact Or.inl (Or.inr ⟨hadj, mem_distSphere.mpr (by rw [hy_ed, hd])⟩)
      · exact Or.inr ⟨hadj, mem_distSphere.mpr (by rw [hy_ed, hd])⟩
  have h_prev_one : ∀ x ∈ Dh, (G.neighborFinset x ∩ Dprev).card = 1 := by
    intro x hx
    have hg_lt : (2 * r : ℕ∞) < G.egirth := by
      rw [h.egirth_eq]; exact_mod_cast (by omega : 2 * r < 2 * r + 1)
    obtain ⟨p, hp, hpl, huniq⟩ := exists_unique_path_of_edist_eq (mem_distSphere.mp hx) hg_lt
    have hp_not_nil : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    let y₀ := p.penultimate
    have hy₀_adj : G.Adj x y₀ := (p.adj_penultimate hp_not_nil).symm
    have hy₀_mem : y₀ ∈ G.neighborFinset x ∩ Dprev := by
      rw [Finset.mem_inter, mem_neighborFinset, mem_distSphere]
      refine ⟨hy₀_adj, ?_⟩
      have hp'_path : p.dropLast.IsPath := hp.dropLast
      have hp'_len : p.dropLast.length = r - 1 := by
        change (p.take (p.length - 1)).length = r - 1
        rw [Walk.take_length, hpl]
        omega
      have hlt2 : (2 * p.dropLast.length : ℕ∞) < G.egirth := by
        rw [hp'_len, h.egirth_eq]; exact_mod_cast (by omega : 2 * (r - 1) < 2 * r + 1)
      have hed := edist_eq_length_of_isPath_of_two_mul_lt_egirth hp'_path hlt2
      rw [hp'_len] at hed
      exact_mod_cast hed
    have heq_sing : G.neighborFinset x ∩ Dprev = {y₀} := by
      ext y
      refine ⟨fun hy ↦ ?_, fun hy ↦ Finset.mem_singleton.mp hy ▸ hy₀_mem⟩
      rw [Finset.mem_inter, mem_neighborFinset, mem_distSphere] at hy
      have hg_prev : (2 * (r - 1) : ℕ∞) < G.egirth := by
        rw [h.egirth_eq]; exact_mod_cast (by omega : 2 * (r - 1) < 2 * r + 1)
      obtain ⟨q, hq, hql, _⟩ := exists_unique_path_of_edist_eq hy.2 hg_prev
      have hx_not_in_q : x ∉ q.support := fun hm ↦ by
        obtain ⟨q₁, r₁, hqr₁⟩ := q.mem_support_iff_exists_append.mp hm
        have hq₁_le : q₁.length ≤ r - 1 := by
          have hlen := congrArg Walk.length hqr₁
          rw [Walk.length_append] at hlen
          omega
        have hed_x : G.edist v x ≤ (r - 1 : ℕ) :=
          q₁.edist_le.trans (by exact_mod_cast hq₁_le)
        rw [mem_distSphere.mp hx] at hed_x
        have hle := Nat.cast_le.mp hed_x
        omega
      have hq_cat : (q.concat hy.1.symm).IsPath := hq.concat hx_not_in_q hy.1.symm
      have hq_cat_len : (q.concat hy.1.symm).length = r := by
        rw [Walk.length_concat, hql]; omega
      have h_eq : q.concat hy.1.symm = p := huniq (q.concat hy.1.symm) hq_cat hq_cat_len
      have hpen := congrArg Walk.penultimate h_eq
      rw [Walk.penultimate_concat] at hpen
      exact Finset.mem_singleton.mpr hpen
    rw [heq_sing, Finset.card_singleton]
  have h_inter_sum : ∀ T : Finset V,
      (G.interedges Dh T).card = ∑ x ∈ Dh, (G.neighborFinset x ∩ T).card := by
    intro T
    have hbij : (G.interedges Dh T).card =
        ∑ x ∈ Dh, ((G.interedges Dh T).filter fun p ↦ p.1 = x).card := by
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
      ∑ x ∈ Dh, (G.neighborFinset x).card =
        ∑ x ∈ Dh, (G.neighborFinset x ∩ Dprev).card +
          (∑ x ∈ Dh, (G.neighborFinset x ∩ Dh).card +
            ∑ x ∈ Dh, (G.neighborFinset x ∩ Dnext).card) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hdisj₁ : Disjoint (G.neighborFinset x ∩ Dprev) (G.neighborFinset x ∩ Dh) := by
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      exact Finset.disjoint_left.mp (disjoint_distSphere G v (by omega : r - 1 ≠ r))
        (Finset.mem_inter.mp hy₁).2 (Finset.mem_inter.mp hy₂).2
    have hdisj₂ :
        Disjoint ((G.neighborFinset x ∩ Dprev) ∪ (G.neighborFinset x ∩ Dh))
          (G.neighborFinset x ∩ Dnext) := by
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      rcases Finset.mem_union.mp hy₁ with h_p | h_h
      · exact Finset.disjoint_left.mp (disjoint_distSphere G v (by omega : r - 1 ≠ r + 1))
          (Finset.mem_inter.mp h_p).2 (Finset.mem_inter.mp hy₂).2
      · exact Finset.disjoint_left.mp (disjoint_distSphere G v (by omega : r ≠ r + 1))
          (Finset.mem_inter.mp h_h).2 (Finset.mem_inter.mp hy₂).2
    conv_lhs => rw [h_part x hx]
    rw [Finset.card_union_of_disjoint hdisj₂, Finset.card_union_of_disjoint hdisj₁, add_assoc]
  have hprev_sum : ∑ x ∈ Dh, (G.neighborFinset x ∩ Dprev).card = Dh.card := by
    rw [Finset.sum_congr rfl h_prev_one, Finset.sum_const, smul_eq_mul, mul_one]
  have hDh_sum : ∑ x ∈ Dh, (G.neighborFinset x ∩ Dh).card = k * lam := by
    rw [← h_inter_sum Dh]
    simpa [hdiv] using h.card_interedges_distSphere_half ⟨r, rfl⟩ v
  have hDh_card : Dh.card = k * (k - 1) ^ (r - 1) := by
    simpa [hdiv] using h.card_distSphere_half ⟨r, rfl⟩ v
  have hk_pow : k * Dh.card - Dh.card = k * (k - 1) ^ r := by
    rw [hDh_card]
    have hpow : (k - 1) ^ r = (k - 1) * (k - 1) ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    calc k * (k * (k - 1) ^ (r - 1)) - k * (k - 1) ^ (r - 1)
        = (k - 1) * (k * (k - 1) ^ (r - 1)) := by
            rw [Nat.sub_mul, one_mul]
      _ = k * ((k - 1) * (k - 1) ^ (r - 1)) := by ring
      _ = k * (k - 1) ^ r := by rw [← hpow]
  have hDnext_eq :
      (G.interedges Dh Dnext).card + k * lam = k * (k - 1) ^ r := by
    rw [h_inter_sum Dnext]
    have h1 : k * Dh.card =
        Dh.card + (k * lam + ∑ x ∈ Dh, (G.neighborFinset x ∩ Dnext).card) := by
      rw [← hdeg_sum, h_sum_split, hprev_sum, hDh_sum]
    omega
  have hlam_le : lam ≤ (k - 1) ^ r := by
    have hk_pos : 0 < k := by omega
    have hmul_le : k * lam ≤ k * (k - 1) ^ r := by omega
    exact Nat.le_of_mul_le_mul_left hmul_le hk_pos
  refine ⟨hlam_le, ?_⟩
  have h_sub_eq : (G.interedges Dh Dnext).card = k * (k - 1) ^ r - k * lam := by omega
  rw [h_sub_eq, ← Nat.mul_sub_left_distrib]

/-- **Theorem 1.3 (DFJR bound, odd girth)**: for every $\mathrm{egr}(n, k, g, \lambda)$ graph with
odd girth $g \ge 3$ and $k \ge 2$,
$n_0(k, g) + ((k - 1)^{(g - 1)/2} - \lambda) \le n$. -/
theorem IsEGR.dfjr_odd_le_order {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam : ℕ} (h : IsEGR G n k g lam) (hodd : Odd g) :
    mooreOrderBound k g + ((k - 1) ^ ((g - 1) / 2) - lam) ≤ n := by
  classical
  have hk2 := h.two_le_degree
  obtain ⟨v⟩ := h.nonempty_vertex
  let r := (g - 1) / 2
  let ball := (Finset.range (r + 1)).biUnion (distSphere G v)
  let Dnext := distSphere G v (r + 1)
  have hdisj_ball : (Finset.range (r + 1) : Set ℕ).PairwiseDisjoint (distSphere G v) :=
    fun i _ j _ hij ↦ disjoint_distSphere G v hij
  have hball_card : ball.card = mooreOrderBound k g := by
    rw [Finset.card_biUnion hdisj_ball]
    exact h.sum_card_distSphere_le_half hodd v
  have hdisj_next : Disjoint ball Dnext := by
    rw [Finset.disjoint_left]
    intro w hwb hwn
    obtain ⟨i, hi, hwi⟩ := Finset.mem_biUnion.mp hwb
    have hir : i < r + 1 := Finset.mem_range.mp hi
    exact Finset.disjoint_left.mp (disjoint_distSphere G v (by omega : i ≠ r + 1)) hwi hwn
  have hle_univ : ball.card + Dnext.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj_next, ← h.1]
    exact Finset.card_le_univ _
  have ⟨_, hinter_eq⟩ := h.card_interedges_distSphere_half_succ hodd v
  have hinter_le : (G.interedges (distSphere G v r) Dnext).card ≤ k * Dnext.card := by
    have hbij : (G.interedges (distSphere G v r) Dnext).card =
        ∑ w ∈ Dnext, ((G.interedges (distSphere G v r) Dnext).filter fun p ↦ p.2 = w).card := by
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
            ((G.interedges (distSphere G v r) Dnext).filter fun p ↦ p.2 = w).card
        ≤ ∑ w ∈ Dnext, (G.neighborFinset w).card := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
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
  have hDnext_ge : (k - 1) ^ r - lam ≤ Dnext.card := by
    have hinter_eq' : (G.interedges (distSphere G v r) Dnext).card =
        k * ((k - 1) ^ r - lam) := hinter_eq
    rw [hinter_eq'] at hinter_le
    exact Nat.le_of_mul_le_mul_left hinter_le (by omega)
  exact le_trans (Nat.add_le_add_left hDnext_ge (mooreOrderBound k g)) (hball_card ▸ hle_univ)

/-- **Theorem 1.3 (DFJR bound on `extremalOrder`, odd girth)**: whenever an
$\mathrm{egr}(\cdot, k, g, \lambda)$ graph exists for odd $g$,
$n_0(k, g) + ((k - 1)^{(g - 1)/2} - \lambda) \le n(k, g, \lambda)$. -/
theorem dfjr_odd_le_extremalOrder {k g lam : ℕ} (hodd : Odd g)
    (hex : ∃ n, ExistsEGR n k g lam) :
    mooreOrderBound k g + ((k - 1) ^ ((g - 1) / 2) - lam) ≤ extremalOrder k g lam := by
  obtain ⟨G, _, hG⟩ := existsEGR_extremalOrder hex
  exact hG.dfjr_odd_le_order hodd

end OddDFJR

end Papers.arxiv_2305_17014
