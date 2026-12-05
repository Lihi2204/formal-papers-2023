module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Jiang Zhu, "Communication-Efficient
   Distributed Graph Clustering and Sparsification under Duplication Models", arXiv:2302.09652,
   https://arxiv.org/abs/2302.09652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import PaperLib.Combinatorics.SimpleGraph.Spanner.Multiplicative
public import Papers.arxiv_2302_09652.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted and Unweighted Distributed Graph Spanners (Theorems 1–2, Algorithms 1 & 5)

This module formalizes Section 3 ("Weighted Graph Spanners", "Constructing `t`-bundle
`log n`-spanner") and Appendix A.1 of Chun Jiang Zhu (`arXiv:2302.09652`,
`main.tex`):

1. **Greedy girth-preserving edge insertion**: adding an edge `(u, v)` to `H` whenever
   `2 * k ≤ H.edist u v` preserves `2 * k + 1 ≤ H.egirth` and enforces the Althöfer–Moore edge
   bound `|E(H)| ≤ n * (n ^ (1 / k) + 1)` via `PaperLib`'s
   `SimpleGraph.card_edgeFinset_le_of_egirth_ge`.
2. **Algorithm 1 & Theorem 1 (`alg:spanner`, `thm:spanner-mp`)**: logarithmic-scale weighted
   `(4k - 2)`-spanner construction in the coordinator message-passing model (with or without edge
   duplication), compiled to an explicit `MessagePassingProtocol` with bit complexity
   `O(L * s * n^{1 + 1/k} * log n)`.
3. **Theorem 2 & Algorithm 5 (`thm:spanner-bl`, `alg:spanner-unweighted`)**: incremental-edge
   broadcast protocols in the blackboard model (with or without duplication) achieving
   `O(L * s + n^{1 + 1/k} * log n)` bits for weighted `(4k - 2)`-spanners and
   `O(s + n^{1 + 1/k} * log n)` bits for unweighted `(2k - 1)`-spanners, plus a witness explaining
   why incremental edge transmission is necessary instead of retransmitting the entire spanner `H`.
4. **`t`-bundle `O(log n)`-spanners** (L308–311): sequential peeling of `t` pairwise edge-disjoint
   spanners in both message-passing and blackboard models with bit costs `O~(t * s * n)` and
   `O~(t * (s + n))`.

## Main results

- `thm_spanner_mp` (`thm:spanner-mp`, `main.tex:288`)
- `thm_spanner_bl_weighted` and `thm_spanner_bl_unweighted` (`thm:spanner-bl`, `main.tex:301, 520`)
- `retransmit_full_spanner_quadratic_cost` (formalization note on `main.tex:299, 547`)
- `tBundleSpanner_mp` and `tBundleSpanner_bl` (`main.tex:308–311`)
-/

public section

open Finset SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2302_09652

/-! ### 1. Girth-Preserving Greedy Edge Insertion -/

section GirthInsertion

variable {V : Type*}

private lemma exists_split_walk_of_mem_edges_nodup {G : SimpleGraph V} {u v : V} :
    ∀ {a b : V} (w : G.Walk a b), w.edges.Nodup → s(u, v) ∈ w.edges →
      ∃ (x y : V) (p : G.Walk a x) (q : G.Walk y b),
        s(x, y) = s(u, v) ∧ p.length + q.length + 1 = w.length ∧
          s(u, v) ∉ p.edges ∧ s(u, v) ∉ q.edges
  | _, _, .nil, _, hmem => by simp at hmem
  | a, b, .cons (v := c) hadj w', hnodup, hmem => by
      rw [Walk.edges_cons, List.nodup_cons] at hnodup
      rw [Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with heq | hmem'
      · refine ⟨a, c, .nil, w', heq.symm, ?_, by simp, ?_⟩
        · simp [Walk.length_cons, Nat.add_comm]
        · exact heq ▸ hnodup.1
      · obtain ⟨x, y, p, q, hxy, hlen, hp, hq⟩ :=
          exists_split_walk_of_mem_edges_nodup w' hnodup.2 hmem'
        refine ⟨x, y, .cons hadj p, q, hxy, ?_, ?_, hq⟩
        · simp [Walk.length_cons]
          omega
        · simp only [Walk.edges_cons, List.mem_cons, not_or]
          exact ⟨fun h ↦ hnodup.1 (h ▸ hmem'), hp⟩

private lemma transfer_walk_avoiding_edge {H H' : SimpleGraph V} {u v : V}
    (hsub : ∀ ⦃x y : V⦄, H'.Adj x y → s(x, y) ≠ s(u, v) → H.Adj x y) :
    ∀ {a b : V} (w : H'.Walk a b), s(u, v) ∉ w.edges →
      ∃ w' : H.Walk a b, w'.support = w.support ∧ w'.edges = w.edges ∧ w'.length = w.length
  | _, _, .nil, _ => ⟨.nil, rfl, rfl, rfl⟩
  | a, _, .cons (v := c) hadj q, hnot => by
      rw [Walk.edges_cons, List.mem_cons, not_or] at hnot
      have hadj' : H.Adj a c := hsub hadj (Ne.symm hnot.1)
      obtain ⟨q', hs, he, hl⟩ := transfer_walk_avoiding_edge hsub q hnot.2
      exact ⟨.cons hadj' q', by simp [Walk.support_cons, hs],
        by simp [Walk.edges_cons, he], by simp [Walk.length_cons, hl]⟩

/-- Insert a single undirected edge `{u, v}` into a simple graph `H`. -/
def addSingleEdge (H : SimpleGraph V) (u v : V) : SimpleGraph V :=
  H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

/-- `H` is a subgraph of `addSingleEdge H u v`. -/
theorem le_addSingleEdge (H : SimpleGraph V) (u v : V) : H ≤ addSingleEdge H u v :=
  le_sup_left

/-- If `u ≠ v`, then `u` and `v` are adjacent in `addSingleEdge H u v`. -/
theorem adj_addSingleEdge (H : SimpleGraph V) {u v : V} (huv : u ≠ v) :
    (addSingleEdge H u v).Adj u v := by
  right
  simp [SimpleGraph.fromEdgeSet_adj, huv]

/-- Any edge of `addSingleEdge H u v` distinct from `s(u, v)` was already an edge of `H`. -/
theorem adj_of_addSingleEdge_ne {H : SimpleGraph V} {u v x y : V}
    (h : (addSingleEdge H u v).Adj x y) (hne : s(x, y) ≠ s(u, v)) :
    H.Adj x y := by
  rcases h with hH | hE
  · exact hH
  · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hE
    exact absurd hE.1 hne

/-- Exact adjacency characterization of `addSingleEdge H u v`. -/
theorem addSingleEdge_adj (H : SimpleGraph V) (u v x y : V) :
    (addSingleEdge H u v).Adj x y ↔ H.Adj x y ∨ (s(x, y) = s(u, v) ∧ x ≠ y) := by
  simp [addSingleEdge, SimpleGraph.fromEdgeSet_adj]

/-- `addSingleEdge H u v ≤ G` iff `H ≤ G` and (when `u ≠ v`) `G.Adj u v`. -/
theorem addSingleEdge_le_iff {H G : SimpleGraph V} {u v : V} :
    addSingleEdge H u v ≤ G ↔ H ≤ G ∧ (u ≠ v → G.Adj u v) := by
  constructor
  · intro h
    refine ⟨(le_addSingleEdge H u v).trans h, fun huv ↦ h (adj_addSingleEdge H huv)⟩
  · rintro ⟨hHG, huv⟩ x y hxy
    rw [addSingleEdge_adj] at hxy
    rcases hxy with hH | ⟨heq, hne⟩
    · exact hHG hH
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv hne
      · exact (huv hne.symm).symm

/-- Adding an edge `{u, v}` to a graph `H` of girth at least `2k + 1` preserves girth `≥ 2k + 1`
provided `H.edist u v ≥ 2k`. -/
theorem egirth_addSingleEdge_ge {H : SimpleGraph V} {k : ℕ} {u v : V}
    (hg : ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth)
    (hdist : ((2 * k : ℕ) : ℕ∞) ≤ H.edist u v) :
    ((2 * k + 1 : ℕ) : ℕ∞) ≤ (addSingleEdge H u v).egirth := by
  rw [SimpleGraph.le_egirth]
  intro a c hc
  by_cases hmem : s(u, v) ∈ c.edges
  · obtain ⟨x, y, p, q, hxy, hlen, hp, hq⟩ :=
      exists_split_walk_of_mem_edges_nodup c hc.edges_nodup hmem
    obtain ⟨p', _, _, hp'⟩ := transfer_walk_avoiding_edge
      (fun _ _ hadj hne ↦ adj_of_addSingleEdge_ne hadj hne) p hp
    obtain ⟨q', _, _, hq'⟩ := transfer_walk_avoiding_edge
      (fun _ _ hadj hne ↦ adj_of_addSingleEdge_ne hadj hne) q hq
    have hxy_walk : H.edist x y ≤ ((q'.length + p'.length : ℕ) : ℕ∞) := by
      let hw : H.Walk y x := q'.append p'
      have hed := H.edist_le hw
      have hlen_ap : hw.length = q'.length + p'.length := Walk.length_append q' p'
      rw [H.edist_comm, ← hlen_ap]
      exact hed
    have huv_eq : H.edist u v = H.edist x y := by
      rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact H.edist_comm
    have hle : ((2 * k : ℕ) : ℕ∞) ≤ ((q.length + p.length : ℕ) : ℕ∞) := by
      rw [huv_eq] at hdist
      rw [← hq', ← hp']
      exact hdist.trans hxy_walk
    have hnat : 2 * k ≤ q.length + p.length := Nat.cast_le.mp hle
    exact_mod_cast (by omega : 2 * k + 1 ≤ c.length)
  · obtain ⟨w', hsupp, hedges, hlen'⟩ := transfer_walk_avoiding_edge
      (fun _ _ hadj hne ↦ adj_of_addSingleEdge_ne hadj hne) c hmem
    have hw'_cycle : w'.IsCycle := by
      refine ⟨⟨⟨by rw [hedges]; exact hc.edges_nodup⟩, ?_⟩, ?_⟩
      · intro hnil
        have hlen0 : w'.length = 0 := by rw [hnil]; rfl
        have hclen0 : c.length = 0 := by omega
        cases c with
        | nil => exact hc.ne_nil rfl
        | cons _ _ => simp at hclen0
      · rw [hsupp]; exact hc.support_nodup
    have hge := (SimpleGraph.le_egirth.mp hg) a w' hw'_cycle
    rwa [hlen'] at hge

/-- Adding an edge strictly increases the edge count if the edge was not already present. -/
theorem card_edgeFinset_addSingleEdge [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {u v : V} (huv : u ≠ v) (hnot : ¬ H.Adj u v)
    [DecidableRel (addSingleEdge H u v).Adj] :
    (addSingleEdge H u v).edgeFinset.card = H.edgeFinset.card + 1 := by
  classical
  have heq : (addSingleEdge H u v).edgeFinset = insert s(u, v) H.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, Finset.mem_insert, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
      change (H.Adj x y ∨ (s(x, y) = s(u, v) ∧ x ≠ y)) ↔ s(x, y) = s(u, v) ∨ H.Adj x y
      constructor
      · rintro (h | ⟨he, _⟩)
        · exact Or.inr h
        · exact Or.inl he
      · rintro (he | h)
        · refine Or.inr ⟨he, ?_⟩
          rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv
          · exact huv.symm
        · exact Or.inl h
  rw [heq, Finset.card_insert_of_notMem]
  simp [SimpleGraph.mem_edgeFinset, hnot]

/-- Conditionally insert edge `(u, v)` into `H` if `u ≠ v` and `2 * k ≤ H.edist u v`. -/
noncomputable def greedyInsertOne (k : ℕ) (H : SimpleGraph V) (e : V × V) : SimpleGraph V := by
  classical
  exact if e.1 ≠ e.2 ∧ ((2 * k : ℕ) : ℕ∞) ≤ H.edist e.1 e.2 then
    addSingleEdge H e.1 e.2
  else H

/-- Fold `greedyInsertOne` over a list of candidate edges. -/
noncomputable def greedyInsertList (k : ℕ) (H : SimpleGraph V) :
    List (V × V) → SimpleGraph V
  | [] => H
  | e :: es => greedyInsertList k (greedyInsertOne k H e) es

/-- `greedyInsertOne` is monotone in `H`. -/
theorem le_greedyInsertOne (k : ℕ) (H : SimpleGraph V) (e : V × V) :
    H ≤ greedyInsertOne k H e := by
  classical
  unfold greedyInsertOne
  split_ifs
  · exact le_addSingleEdge H e.1 e.2
  · exact le_rfl

/-- `greedyInsertList` is monotone in `H`. -/
theorem le_greedyInsertList (k : ℕ) :
    ∀ (H : SimpleGraph V) (es : List (V × V)), H ≤ greedyInsertList k H es
  | _, [] => le_rfl
  | H, e :: es =>
      (le_greedyInsertOne k H e).trans (le_greedyInsertList k (greedyInsertOne k H e) es)

/-- `greedyInsertOne` preserves `H ≤ G` whenever `e` is an edge of `G`. -/
theorem greedyInsertOne_le {k : ℕ} {H G : SimpleGraph V} {e : V × V}
    (hHG : H ≤ G) (he : G.Adj e.1 e.2) :
    greedyInsertOne k H e ≤ G := by
  classical
  unfold greedyInsertOne
  split_ifs
  · refine sup_le hHG ?_
    intro x y hxy
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hxy
    rcases Sym2.eq_iff.mp hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he
    · exact he.symm
  · exact hHG

/-- `greedyInsertList` preserves `H ≤ G` when all candidate pairs are edges of `G`. -/
theorem greedyInsertList_le {k : ℕ} {G : SimpleGraph V} :
    ∀ (H : SimpleGraph V) (es : List (V × V)),
      H ≤ G → (∀ e ∈ es, G.Adj e.1 e.2) → greedyInsertList k H es ≤ G
  | _, [], hHG, _ => hHG
  | H, e :: es, hHG, hes => by
      refine greedyInsertList_le (greedyInsertOne k H e) es ?_ ?_
      · exact greedyInsertOne_le hHG (hes e (by simp))
      · exact fun e' he' ↦ hes e' (by simp [he'])

/-- `greedyInsertOne` preserves extended girth at least `2k + 1`. -/
theorem egirth_greedyInsertOne_ge {k : ℕ} {H : SimpleGraph V} (e : V × V)
    (hg : ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth) :
    ((2 * k + 1 : ℕ) : ℕ∞) ≤ (greedyInsertOne k H e).egirth := by
  classical
  unfold greedyInsertOne
  split_ifs with h
  · exact egirth_addSingleEdge_ge hg h.2
  · exact hg

/-- `greedyInsertList` preserves extended girth at least `2k + 1`. -/
theorem egirth_greedyInsertList_ge {k : ℕ} :
    ∀ (H : SimpleGraph V) (es : List (V × V)),
      ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth →
      ((2 * k + 1 : ℕ) : ℕ∞) ≤ (greedyInsertList k H es).egirth
  | _, [], hg => hg
  | H, e :: es, hg =>
      egirth_greedyInsertList_ge (greedyInsertOne k H e) es (egirth_greedyInsertOne_ge e hg)

/-- After processing an edge `e` (with `e.1 ≠ e.2`) by `greedyInsertOne k`, the endpoints have
extended distance at most `2 * k - 1` (for `1 ≤ k`). -/
theorem edist_le_after_greedyInsertOne {k : ℕ} (hk : 1 ≤ k) (H : SimpleGraph V) {e : V × V}
    (hne : e.1 ≠ e.2) :
    (greedyInsertOne k H e).edist e.1 e.2 ≤ ((2 * k - 1 : ℕ) : ℕ∞) := by
  classical
  unfold greedyInsertOne
  split_ifs with h
  · have hadj : (addSingleEdge H e.1 e.2).Adj e.1 e.2 := adj_addSingleEdge H hne
    have h1 : (addSingleEdge H e.1 e.2).edist e.1 e.2 = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr hadj
    rw [h1]
    have hle : (1 : ℕ) ≤ 2 * k - 1 := by omega
    exact_mod_cast hle
  · push Not at h
    have hlt : H.edist e.1 e.2 < ((2 * k : ℕ) : ℕ∞) := h hne
    have hne_top : H.edist e.1 e.2 ≠ ⊤ := ne_top_of_lt hlt
    lift H.edist e.1 e.2 to ℕ using hne_top with d hd
    have hlt_nat : d < 2 * k := Nat.cast_lt.mp hlt
    have hle_nat : d ≤ 2 * k - 1 := by omega
    exact_mod_cast hle_nat

/-- After `greedyInsertList`, every candidate edge `e ∈ es` with `e.1 ≠ e.2` has endpoints at
extended distance at most `2 * k - 1`. -/
theorem edist_le_after_greedyInsertList {k : ℕ} (hk : 1 ≤ k) :
    ∀ (H : SimpleGraph V) (es : List (V × V)) {e : V × V},
      e ∈ es → e.1 ≠ e.2 →
      (greedyInsertList k H es).edist e.1 e.2 ≤ ((2 * k - 1 : ℕ) : ℕ∞)
  | _, [], _, hmem, _ => by simp at hmem
  | H, e' :: es, e, hmem, hne => by
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · have hstep := edist_le_after_greedyInsertOne hk H hne
        have hmono := SimpleGraph.edist_anti (le_greedyInsertList k (greedyInsertOne k H e) es)
          (u := e.1) (v := e.2)
        exact hmono.trans hstep
      · exact edist_le_after_greedyInsertList hk (greedyInsertOne k H e') es hmem' hne

/-- Upper bound on the integer edge count of any graph on `n` vertices with girth `≥ 2k + 1`. -/
noncomputable def mooreEdgeCap (n k : ℕ) : ℕ :=
  Nat.floor ((n : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / k) + 1))

/-- Every simple graph on `Fin n` with girth `≥ 2k + 1` (`1 ≤ k`) has at most `mooreEdgeCap n k`
edges, directly invoking `PaperLib`'s `SimpleGraph.card_edgeFinset_le_of_egirth_ge`. -/
theorem card_edgeFinset_le_mooreEdgeCap {n k : ℕ} (hk : 1 ≤ k)
    (H : SimpleGraph (Fin n)) [Fintype H.edgeSet]
    (hg : ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth) :
    H.edgeFinset.card ≤ mooreEdgeCap n k := by
  have hreal := SimpleGraph.card_edgeFinset_le_of_egirth_ge H hk hg
  simp only [Fintype.card_fin] at hreal
  exact Nat.le_floor hreal

/-- For `k = Nat.clog 2 n + 1`, the Moore edge cap is linear in `n`: `mooreEdgeCap n k ≤ 3 * n`. -/
theorem mooreEdgeCap_log_le (n : ℕ) :
    mooreEdgeCap n (Nat.clog 2 n + 1) ≤ 3 * n := by
  set k := Nat.clog 2 n + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_le_pow : (n : ℝ) ≤ (2 : ℝ) ^ k := by
    have hnat : n ≤ 2 ^ k := by
      calc n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
    exact_mod_cast hnat
  have hrpow_le_two : (n : ℝ) ^ ((1 : ℝ) / k) ≤ 2 := by
    calc (n : ℝ) ^ ((1 : ℝ) / k)
        ≤ ((2 : ℝ) ^ k) ^ ((1 : ℝ) / k) :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_pow (by positivity)
      _ = (2 : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / k)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = 2 := by
          rw [mul_one_div_cancel hk_pos.ne', Real.rpow_one]
  have hbound : (n : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / k) + 1) ≤ ((3 * n : ℕ) : ℝ) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact Nat.floor_le_of_le hbound

end GirthInsertion

/-! ### 2. Logarithmic-Scale Weighted Spanner Semantics (Algorithm 1) -/

section WeightedSpannerCore

/-- Canonical enumeration of all ordered pairs in `Fin n × Fin n`. -/
def allVertexPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u ↦ (List.finRange n).map fun v ↦ (u, v)

/-- Every pair `(u, v) : Fin n × Fin n` appears in `allVertexPairs n`. -/
theorem mem_allVertexPairs {n : ℕ} (u v : Fin n) : (u, v) ∈ allVertexPairs n := by
  simp [allVertexPairs]

/-- Local edges of site graph `Gj` whose weight `w u v` falls in logarithmic scale
`[2 ^ scaleIdx, 2 ^ (scaleIdx + 1))`. -/
noncomputable def scaleEdges {n : ℕ} (w : Fin n → Fin n → ℝ) (scaleIdx : ℕ)
    (Gj : SimpleGraph (Fin n)) : List (Fin n × Fin n) := by
  classical
  exact (allVertexPairs n).filter fun e ↦
    Gj.Adj e.1 e.2 ∧ (2 : ℝ) ^ scaleIdx ≤ w e.1 e.2 ∧ w e.1 e.2 < (2 : ℝ) ^ (scaleIdx + 1)

/-- One site's update step inside logarithmic scale `scaleIdx` of Algorithm 1. -/
noncomputable def siteScaleStep {n : ℕ} (k : ℕ) (w : Fin n → Fin n → ℝ) (scaleIdx : ℕ)
    (H : SimpleGraph (Fin n)) (Gj : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  greedyInsertList k H (scaleEdges w scaleIdx Gj)

/-- `siteScaleStep` preserves extended girth `≥ 2k + 1`. -/
theorem egirth_siteScaleStep_ge {n k : ℕ} (w : Fin n → Fin n → ℝ) (scaleIdx : ℕ)
    (H Gj : SimpleGraph (Fin n)) (hH : ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth) :
    ((2 * k + 1 : ℕ) : ℕ∞) ≤ (siteScaleStep k w scaleIdx H Gj).egirth :=
  egirth_greedyInsertList_ge H (scaleEdges w scaleIdx Gj) hH

/-- One full scale pass across all `s` sites (in order `0, 1, …, s - 1`). -/
noncomputable def fullScalePass {n s : ℕ} (k : ℕ) (w : Fin n → Fin n → ℝ) (scaleIdx : ℕ)
    (H : SimpleGraph (Fin n)) (D : DistributedGraph s (Fin n)) : SimpleGraph (Fin n) :=
  (List.finRange s).foldl (fun acc j ↦ siteScaleStep k w scaleIdx acc (D j)) H

/-- Full output of Algorithm 1 (`alg:spanner`) over logarithmic scales `0, 1, …, numScales - 1`. -/
@[expose] noncomputable def algSpannerOutput {n s : ℕ} (k numScales : ℕ) (w : Fin n → Fin n → ℝ)
    (D : DistributedGraph s (Fin n)) : SimpleGraph (Fin n) :=
  (List.range numScales).foldl (fun acc i ↦ fullScalePass k w i acc D) ⊥

private lemma scaleEdges_sub_union {n s : ℕ} {w : Fin n → Fin n → ℝ} {scaleIdx : ℕ}
    {D : DistributedGraph s (Fin n)} {j : Fin s} {e : Fin n × Fin n}
    (he : e ∈ scaleEdges w scaleIdx (D j)) :
    D.unionGraph.Adj e.1 e.2 := by
  classical
  simp only [scaleEdges, List.mem_filter, decide_eq_true_eq] at he
  exact D.le_unionGraph j he.2.1

private lemma scaleEdges_weight_lt {n : ℕ} {w : Fin n → Fin n → ℝ} {scaleIdx : ℕ}
    {Gj : SimpleGraph (Fin n)} {e : Fin n × Fin n}
    (he : e ∈ scaleEdges w scaleIdx Gj) :
    w e.1 e.2 < (2 : ℝ) ^ (scaleIdx + 1) := by
  classical
  simp only [scaleEdges, List.mem_filter, decide_eq_true_eq] at he
  exact he.2.2.2

private lemma greedyInsertList_weight_bound {n k : ℕ} {w : Fin n → Fin n → ℝ} {B : ℝ}
    (hw_symm : ∀ u v, w u v = w v u) :
    ∀ (H : SimpleGraph (Fin n)) (es : List (Fin n × Fin n)),
      (∀ u v, H.Adj u v → w u v < B) →
      (∀ e ∈ es, w e.1 e.2 < B) →
      ∀ u v, (greedyInsertList k H es).Adj u v → w u v < B
  | _, [], hH, _, u, v, hadj => hH u v hadj
  | H, e :: es, hH, hes, u, v, hadj => by
      refine greedyInsertList_weight_bound hw_symm (greedyInsertOne k H e) es ?_ ?_ u v hadj
      · intro x y hxy
        classical
        unfold greedyInsertOne at hxy
        split_ifs at hxy
        · rcases hxy with hold | hnew
          · exact hH x y hold
          · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
            rcases Sym2.eq_iff.mp hnew.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hes e (by simp)
            · rw [hw_symm]; exact hes e (by simp)
        · exact hH x y hxy
      · exact fun e' he' ↦ hes e' (by simp [he'])

private lemma foldl_mono {α : Type*} {n : ℕ}
    (step : SimpleGraph (Fin n) → α → SimpleGraph (Fin n))
    (hmono : ∀ H a, H ≤ step H a) (l : List α) (H : SimpleGraph (Fin n)) :
    H ≤ l.foldl step H := by
  induction l generalizing H with
  | nil => exact le_rfl
  | cons a as ih =>
      simp only [List.foldl_cons]
      exact (hmono H a).trans (ih (step H a))

private lemma foldl_le {α : Type*} {n : ℕ} {G : SimpleGraph (Fin n)}
    (step : SimpleGraph (Fin n) → α → SimpleGraph (Fin n))
    (hsub : ∀ H a, H ≤ G → step H a ≤ G) (l : List α) (H : SimpleGraph (Fin n))
    (hHG : H ≤ G) :
    l.foldl step H ≤ G := by
  induction l generalizing H with
  | nil => exact hHG
  | cons a as ih =>
      simp only [List.foldl_cons]
      exact ih (step H a) (hsub H a hHG)

private lemma foldl_egirth {α : Type*} {n k : ℕ}
    (step : SimpleGraph (Fin n) → α → SimpleGraph (Fin n))
    (hgirth : ∀ H a, ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth →
      ((2 * k + 1 : ℕ) : ℕ∞) ≤ (step H a).egirth)
    (l : List α) (H : SimpleGraph (Fin n)) (hg : ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth) :
    ((2 * k + 1 : ℕ) : ℕ∞) ≤ (l.foldl step H).egirth := by
  induction l generalizing H with
  | nil => exact hg
  | cons a as ih =>
      simp only [List.foldl_cons]
      exact ih (step H a) (hgirth H a hg)

private lemma foldl_edist_of_mem {α : Type*} {n : ℕ} {u v : Fin n} {d : ℕ∞}
    (step : SimpleGraph (Fin n) → α → SimpleGraph (Fin n))
    (hmono : ∀ H a, H ≤ step H a)
    (l : List α) (a₀ : α) (ha₀ : a₀ ∈ l)
    (hstep : ∀ H, (step H a₀).edist u v ≤ d) (H : SimpleGraph (Fin n)) :
    (l.foldl step H).edist u v ≤ d := by
  induction l generalizing H with
  | nil => simp at ha₀
  | cons a as ih =>
      simp only [List.foldl_cons]
      rw [List.mem_cons] at ha₀
      rcases ha₀ with rfl | hmem
      · have hge := foldl_mono step hmono as (step H a₀)
        exact (SimpleGraph.edist_anti hge).trans (hstep H)
      · exact ih hmem (step H a)

private lemma exists_scale_of_range {x : ℝ} {L : ℕ} (h1 : 1 ≤ x) (h2 : x < (2 : ℝ) ^ L) :
    ∃ i < L, (2 : ℝ) ^ i ≤ x ∧ x < (2 : ℝ) ^ (i + 1) := by
  induction L with
  | zero => simp at h2; linarith
  | succ L ih =>
      by_cases hlt : x < (2 : ℝ) ^ L
      · obtain ⟨i, hiL, hlo, hhi⟩ := ih hlt
        exact ⟨i, Nat.lt_succ_of_lt hiL, hlo, hhi⟩
      · push Not at hlt
        exact ⟨L, Nat.lt_succ_self L, hlt, h2⟩

private lemma walkWeight_le_length_mul_bound {n : ℕ} {H : SimpleGraph (Fin n)}
    {w : Fin n → Fin n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ x y, H.Adj x y → w x y ≤ B) :
    ∀ {u v : Fin n} (p : H.Walk u v), WeightedGraph.walkWeight w p ≤ (p.length : ℝ) * B
  | _, _, .nil => by simp [WeightedGraph.walkWeight_nil]
  | u, _, .cons (v := z) h q => by
      have ih := walkWeight_le_length_mul_bound hB hw q
      simp only [WeightedGraph.walkWeight_cons, Walk.length_cons, Nat.cast_add, Nat.cast_one]
      have hedge := hw u z h
      nlinarith

/-- Core correctness theorem for Algorithm 1 (`alg:spanner`): for any `k ≥ 1`, any symmetric
edge weights `w` lying in `[1, 2 ^ numScales)` on all edges of `D.unionGraph`, the output
`algSpannerOutput k numScales w D` is a weighted multiplicative `(4 * k - 2)`-spanner of
`(D.unionGraph, w)` with extended girth at least `2 * k + 1` and at most `mooreEdgeCap n k`
edges. -/
theorem algSpannerOutput_correct {n s k numScales : ℕ} (hk : 1 ≤ k)
    (w : Fin n → Fin n → ℝ) (hw_symm : ∀ u v, w u v = w v u)
    (D : DistributedGraph s (Fin n))
    (hw_range : ∀ u v, D.unionGraph.Adj u v →
      (1 : ℝ) ≤ w u v ∧ w u v < (2 : ℝ) ^ numScales) :
    let H := algSpannerOutput k numScales w D
    WeightedGraph.IsWeightedMultSpanner D.unionGraph w (4 * (k : ℝ) - 2) H ∧
      ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth ∧
      ∀ [Fintype H.edgeSet], H.edgeFinset.card ≤ mooreEdgeCap n k := by
  intro H
  have hfull_mono : ∀ i A, A ≤ fullScalePass k w i A D := fun i A ↦
    foldl_mono (fun acc j ↦ siteScaleStep k w i acc (D j))
      (fun acc j ↦ le_greedyInsertList k acc _) (List.finRange s) A
  have hfull_le : ∀ i A, A ≤ D.unionGraph → fullScalePass k w i A D ≤ D.unionGraph := fun i A hA ↦
    foldl_le (fun acc j ↦ siteScaleStep k w i acc (D j))
      (fun acc j hacc ↦ greedyInsertList_le acc _ hacc fun _ he ↦ scaleEdges_sub_union he)
      (List.finRange s) A hA
  have hfull_egirth : ∀ i A, ((2 * k + 1 : ℕ) : ℕ∞) ≤ A.egirth →
      ((2 * k + 1 : ℕ) : ℕ∞) ≤ (fullScalePass k w i A D).egirth := fun i A hgA ↦
    foldl_egirth (fun acc j ↦ siteScaleStep k w i acc (D j))
      (fun acc j hgacc ↦ egirth_greedyInsertList_ge acc _ hgacc)
      (List.finRange s) A hgA
  have hfull_weight : ∀ i A, (∀ x y, A.Adj x y → w x y < (2 : ℝ) ^ (i + 1)) →
      ∀ x y, (fullScalePass k w i A D).Adj x y → w x y < (2 : ℝ) ^ (i + 1) := by
    intro i A hA
    have hind : ∀ (l : List (Fin s)) (acc : SimpleGraph (Fin n)),
        (∀ x y, acc.Adj x y → w x y < (2 : ℝ) ^ (i + 1)) →
        ∀ x y, (l.foldl (fun a j ↦ siteScaleStep k w i a (D j)) acc).Adj x y →
          w x y < (2 : ℝ) ^ (i + 1) := by
      intro l
      induction l with
      | nil => intro acc hacc; exact hacc
      | cons j js ih =>
          intro acc hacc
          simp only [List.foldl_cons]
          refine ih (siteScaleStep k w i acc (D j)) ?_
          exact greedyInsertList_weight_bound hw_symm acc _ hacc fun _ he ↦ scaleEdges_weight_lt he
    exact hind (List.finRange s) A hA
  -- Stage prefix `stage m` after processing scales `0, …, m - 1`.
  let stage : ℕ → SimpleGraph (Fin n) :=
    fun m ↦ (List.range m).foldl (fun acc i ↦ fullScalePass k w i acc D) ⊥
  have hstage_succ : ∀ m, stage (m + 1) = fullScalePass k w m (stage m) D := by
    intro m
    simp [stage, List.range_succ]
  have hstage_mono : ∀ {a b}, a ≤ b → stage a ≤ stage b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
        rw [hstage_succ m]
        exact ih.trans (hfull_mono m (stage m))
  have hstage_weight : ∀ m x y, (stage m).Adj x y → w x y < (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => intro x y h; simp [stage] at h
    | succ m ih =>
        rw [hstage_succ m]
        refine hfull_weight m (stage m) fun x y hxy ↦ ?_
        have hlt := ih x y hxy
        have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
          rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
        exact lt_of_lt_of_le hlt hpow
  have hHG : H ≤ D.unionGraph :=
    foldl_le (fun acc i ↦ fullScalePass k w i acc D) (fun A i ↦ hfull_le i A)
      (List.range numScales) ⊥ bot_le
  have hHgirth : ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth :=
    foldl_egirth (fun acc i ↦ fullScalePass k w i acc D) (fun A i ↦ hfull_egirth i A)
      (List.range numScales) ⊥ (by simp)
  have hspan : WeightedGraph.IsWeightedMultSpanner D.unionGraph w (4 * (k : ℝ) - 2) H := by
    have hα : 0 ≤ 4 * (k : ℝ) - 2 := by
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hw_nn : ∀ x y, D.unionGraph.Adj x y → 0 ≤ w x y := fun x y hxy ↦
      le_trans zero_le_one (hw_range x y hxy).1
    refine WeightedGraph.isWeightedMultSpanner_of_adj hα hw_nn hHG fun u v huv ↦ ?_
    obtain ⟨h1, h2⟩ := hw_range u v huv
    obtain ⟨i, hiL, hlo, hhi⟩ := exists_scale_of_range h1 h2
    obtain ⟨j, hj⟩ := (D.unionGraph_adj u v).mp huv
    have hmem_scale : (u, v) ∈ scaleEdges w i (D j) := by
      classical
      simp only [scaleEdges, List.mem_filter, decide_eq_true_eq]
      exact ⟨mem_allVertexPairs u v, hj, hlo, hhi⟩
    have hne : u ≠ v := D.unionGraph.ne_of_adj huv
    have hed_stage : (stage (i + 1)).edist u v ≤ ((2 * k - 1 : ℕ) : ℕ∞) := by
      rw [hstage_succ i]
      refine foldl_edist_of_mem (fun acc j' ↦ siteScaleStep k w i acc (D j'))
        (fun acc j' ↦ le_greedyInsertList k acc _) (List.finRange s) j (List.mem_finRange j)
        (fun acc ↦ edist_le_after_greedyInsertList hk acc _ hmem_scale hne) (stage i)
    have hreach_stage : (stage (i + 1)).Reachable u v :=
      SimpleGraph.edist_ne_top_iff_reachable.mp
        (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed_stage)
    obtain ⟨p, hp⟩ := hreach_stage.exists_walk_length_eq_dist
    have hplen : p.length ≤ 2 * k - 1 := by
      rw [hp]
      rw [← hreach_stage.coe_dist_eq_edist] at hed_stage
      exact Nat.cast_le.mp hed_stage
    have hstage_le_H : stage (i + 1) ≤ H := hstage_mono (Nat.succ_le_of_lt hiL)
    let hpH : H.Walk u v := p.mapLe hstage_le_H
    have hwH : ∀ x y, H.Adj x y → 0 ≤ w x y := fun x y hxy ↦ hw_nn x y (hHG hxy)
    refine ⟨⟨hpH⟩, ?_⟩
    have hB : 0 ≤ (2 : ℝ) ^ (i + 1) := by positivity
    have hpw : WeightedGraph.walkWeight w p ≤ (p.length : ℝ) * (2 : ℝ) ^ (i + 1) :=
      walkWeight_le_length_mul_bound hB (fun x y hxy ↦ (hstage_weight (i + 1) x y hxy).le) p
    have hpow2 : (2 : ℝ) ^ (i + 1) ≤ 2 * w u v := by
      rw [pow_succ']
      linarith
    have hplenR : (p.length : ℝ) ≤ 2 * (k : ℝ) - 1 := by
      have hcast : (p.length : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast hplen
      have hsub : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linarith
    have hk_nonneg : 0 ≤ 2 * (k : ℝ) - 1 := by
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    calc WeightedGraph.weightedDist H w u v
        ≤ WeightedGraph.walkWeight w hpH := WeightedGraph.weightedDist_le_walkWeight hwH hpH
      _ = WeightedGraph.walkWeight w p := WeightedGraph.walkWeight_mapLe hstage_le_H w p
      _ ≤ (p.length : ℝ) * (2 : ℝ) ^ (i + 1) := hpw
      _ ≤ (2 * (k : ℝ) - 1) * (2 * w u v) := mul_le_mul hplenR hpow2 hB hk_nonneg
      _ = (4 * (k : ℝ) - 2) * w u v := by ring
  exact ⟨hspan, hHgirth, card_edgeFinset_le_mooreEdgeCap hk H hHgirth⟩

end WeightedSpannerCore

/-! ### 3. Bit-Level Graph Serialization & Message-Passing Protocol (Theorem 1) -/

section MessagePassingSpanner

/-- Number of bits needed to encode a vertex in `Fin n` (`n < 2 ^ vertexBits n`). -/
@[expose] def vertexBits (n : ℕ) : ℕ :=
  Nat.clog 2 n + 1

/-- `n < 2 ^ vertexBits n` for every `n : ℕ`. -/
theorem lt_two_pow_vertexBits (n : ℕ) : n < 2 ^ vertexBits n := by
  have h1 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  have h2 : 2 ^ Nat.clog 2 n < 2 ^ (Nat.clog 2 n + 1) := by
    rw [pow_succ]
    have hpos : 0 < 2 ^ Nat.clog 2 n := pow_pos (by norm_num) _
    omega
  exact lt_of_le_of_lt h1 h2

/-- Bits per encoded edge slot: `1` presence flag plus `2 * vertexBits n` endpoint bits. -/
@[expose] def edgeSlotBits (n : ℕ) : ℕ :=
  1 + 2 * vertexBits n

/-- Canonical ordered list of undirected edges `(u, v)` (`u < v`) of `H : SimpleGraph (Fin n)`. -/
noncomputable def canonicalEdgeList {n : ℕ} (H : SimpleGraph (Fin n)) : List (Fin n × Fin n) := by
  classical
  exact (allVertexPairs n).filter fun e ↦ e.1 < e.2 ∧ H.Adj e.1 e.2

/-- The length of `canonicalEdgeList H` equals `H.edgeFinset.card`. -/
theorem length_canonicalEdgeList {n : ℕ} (H : SimpleGraph (Fin n)) [Fintype H.edgeSet] :
    (canonicalEdgeList H).length = H.edgeFinset.card := by
  classical
  have hnodup_all : (allVertexPairs n).Nodup := by
    unfold allVertexPairs
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro u _
      exact (List.nodup_finRange n).map (fun _ _ h ↦ by simpa using h)
    · refine (List.nodup_finRange n).pairwise_of_forall_ne fun u _ v _ huv ↦ ?_
      intro p hp1 hp2
      simp only [List.mem_map, List.mem_finRange, true_and] at hp1 hp2
      rcases hp1 with ⟨_, rfl⟩
      rcases hp2 with ⟨_, h⟩
      exact huv (Prod.mk.inj h).1.symm
  have hnodup : (canonicalEdgeList H).Nodup := hnodup_all.filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun e _ ↦ s(e.1, e.2)) ?_ ?_ ?_
  · intro e he
    simp only [List.mem_toFinset, canonicalEdgeList, List.mem_filter, decide_eq_true_eq] at he
    simp [SimpleGraph.mem_edgeFinset, he.2.2]
  · intro e₁ he₁ e₂ he₂ heq
    simp only [List.mem_toFinset, canonicalEdgeList, List.mem_filter, decide_eq_true_eq] at he₁ he₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have := he₁.2.1
      have := he₂.2.1
      rw [h1, h2] at *
      exact lt_asymm (by assumption) (by assumption)
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have hne : u ≠ v := H.ne_of_adj he
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨(u, v), ?_, rfl⟩
        simp only [List.mem_toFinset, canonicalEdgeList, List.mem_filter, decide_eq_true_eq]
        exact ⟨mem_allVertexPairs u v, hlt, he⟩
      · refine ⟨(v, u), ?_, Sym2.eq_swap⟩
        simp only [List.mem_toFinset, canonicalEdgeList, List.mem_filter, decide_eq_true_eq]
        exact ⟨mem_allVertexPairs v u, hgt, he.symm⟩

/-- Encode a single optional edge into `edgeSlotBits n` bits. -/
def encodeSlot (n : ℕ) (opt : Option (Fin n × Fin n)) : Fin (edgeSlotBits n) → Bool :=
  fun idx ↦
    match opt with
    | none => false
    | some (u, v) =>
        if h0 : idx.1 = 0 then true
        else if h1 : idx.1 < 1 + vertexBits n then
          BlackboardProtocol.natToBits (vertexBits n) u.1 ⟨idx.1 - 1, by omega⟩
        else
          BlackboardProtocol.natToBits (vertexBits n) v.1
            ⟨idx.1 - (1 + vertexBits n), by have := idx.2; unfold edgeSlotBits at this; omega⟩

/-- Decode `edgeSlotBits n` bits into an optional edge of `Fin n`. -/
def decodeSlot (n : ℕ) (bits : Fin (edgeSlotBits n) → Bool) : Option (Fin n × Fin n) :=
  if bits ⟨0, by unfold edgeSlotBits; omega⟩ then
    let uNat := BlackboardProtocol.bitsToNat fun j : Fin (vertexBits n) ↦
      bits ⟨1 + j.1, by unfold edgeSlotBits; omega⟩
    let vNat := BlackboardProtocol.bitsToNat fun j : Fin (vertexBits n) ↦
      bits ⟨1 + vertexBits n + j.1, by unfold edgeSlotBits; omega⟩
    if hu : uNat < n then
      if hv : vNat < n then some (⟨uNat, hu⟩, ⟨vNat, hv⟩) else none
    else none
  else none

/-- Decoding a slot inverts encoding exactly. -/
theorem decodeSlot_encodeSlot (n : ℕ) (opt : Option (Fin n × Fin n)) :
    decodeSlot n (encodeSlot n opt) = opt := by
  cases opt with
  | none =>
      simp [decodeSlot, encodeSlot]
  | some uv =>
      rcases uv with ⟨u, v⟩
      have hu : u.1 < 2 ^ vertexBits n := lt_trans u.2 (lt_two_pow_vertexBits n)
      have hv : v.1 < 2 ^ vertexBits n := lt_trans v.2 (lt_two_pow_vertexBits n)
      have hfu : (fun j : Fin (vertexBits n) ↦
          encodeSlot n (some (u, v)) ⟨1 + j.1, by unfold edgeSlotBits; omega⟩) =
          BlackboardProtocol.natToBits (vertexBits n) u.1 := by
        funext j
        have hne0 : ¬ (1 + j.1 = 0) := by omega
        have hlt : 1 + j.1 < 1 + vertexBits n := by omega
        simp only [encodeSlot, hne0, hlt, ↓reduceDIte]
        exact congrArg (BlackboardProtocol.natToBits (vertexBits n) u.1) (Fin.ext (by simp))
      have hfv : (fun j : Fin (vertexBits n) ↦
          encodeSlot n (some (u, v)) ⟨1 + vertexBits n + j.1, by unfold edgeSlotBits; omega⟩) =
          BlackboardProtocol.natToBits (vertexBits n) v.1 := by
        funext j
        have hne0 : ¬ (1 + vertexBits n + j.1 = 0) := by omega
        have hnlt : ¬ (1 + vertexBits n + j.1 < 1 + vertexBits n) := by omega
        simp only [encodeSlot, hne0, hnlt, ↓reduceDIte]
        exact congrArg (BlackboardProtocol.natToBits (vertexBits n) v.1) (Fin.ext (by simp))
      have hu' : BlackboardProtocol.bitsToNat
          (fun j : Fin (vertexBits n) ↦
            encodeSlot n (some (u, v)) ⟨1 + j.1, by unfold edgeSlotBits; omega⟩) = u.1 := by
        rw [hfu]
        exact BlackboardProtocol.bitsToNat_natToBits (vertexBits n) u.1 hu
      have hv' : BlackboardProtocol.bitsToNat
          (fun j : Fin (vertexBits n) ↦
            encodeSlot n (some (u, v))
              ⟨1 + vertexBits n + j.1, by unfold edgeSlotBits; omega⟩) = v.1 := by
        rw [hfv]
        exact BlackboardProtocol.bitsToNat_natToBits (vertexBits n) v.1 hv
      simp only [decodeSlot, hu', hv', u.2, v.2, ↓reduceDIte]
      simp [encodeSlot]

/-- Encode a graph `H : SimpleGraph (Fin n)` into a fixed-length vector of `M * edgeSlotBits n`
bits. -/
noncomputable def encodeGraphBits (n M : ℕ) (H : SimpleGraph (Fin n)) :
    Fin (M * edgeSlotBits n) → Bool :=
  fun idx ↦
    let slot := idx.1 / edgeSlotBits n
    let off := idx.1 % edgeSlotBits n
    have hoff : off < edgeSlotBits n := Nat.mod_lt _ (by unfold edgeSlotBits; omega)
    encodeSlot n ((canonicalEdgeList H)[slot]?) ⟨off, hoff⟩

/-- Decode `M * edgeSlotBits n` bits back into a `SimpleGraph (Fin n)`. -/
def decodeGraphBits (n M : ℕ) (bits : Fin (M * edgeSlotBits n) → Bool) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet
    {e : Sym2 (Fin n) | ∃ slot : Fin M,
      ∃ uv : Fin n × Fin n,
        decodeSlot n (fun off : Fin (edgeSlotBits n) ↦
          bits ⟨slot.1 * edgeSlotBits n + off.1, by
            have hs := slot.2
            have ho := off.2
            have hle : (slot.1 + 1) * edgeSlotBits n ≤ M * edgeSlotBits n :=
              Nat.mul_le_mul_right _ hs
            linarith⟩) = some uv ∧ e = s(uv.1, uv.2)}

/-- Exact round-trip decoding for any graph on `Fin n` with at most `M` edges. -/
theorem decodeGraphBits_encodeGraphBits (n M : ℕ) (H : SimpleGraph (Fin n)) [Fintype H.edgeSet]
    (hcard : H.edgeFinset.card ≤ M) :
    decodeGraphBits n M (encodeGraphBits n M H) = H := by
  have hlen : (canonicalEdgeList H).length ≤ M := by
    rw [length_canonicalEdgeList H]
    exact hcard
  have hslot : ∀ slot : Fin M,
      decodeSlot n (fun off : Fin (edgeSlotBits n) ↦
        encodeGraphBits n M H ⟨slot.1 * edgeSlotBits n + off.1, by
          have hs := slot.2; have ho := off.2
          have hle : (slot.1 + 1) * edgeSlotBits n ≤ M * edgeSlotBits n :=
            Nat.mul_le_mul_right _ hs
          linarith⟩) = (canonicalEdgeList H)[slot.1]? := by
    intro slot
    have hfun : (fun off : Fin (edgeSlotBits n) ↦
        encodeGraphBits n M H ⟨slot.1 * edgeSlotBits n + off.1, by
          have hs := slot.2; have ho := off.2
          have hle : (slot.1 + 1) * edgeSlotBits n ≤ M * edgeSlotBits n :=
            Nat.mul_le_mul_right _ hs
          linarith⟩) = encodeSlot n ((canonicalEdgeList H)[slot.1]?) := by
      funext off
      have hpos : 0 < edgeSlotBits n := by unfold edgeSlotBits; omega
      have hdiv : (slot.1 * edgeSlotBits n + off.1) / edgeSlotBits n = slot.1 := by
        rw [Nat.mul_comm slot.1 (edgeSlotBits n), Nat.mul_add_div hpos,
          Nat.div_eq_of_lt off.2, add_zero]
      have hmod : (slot.1 * edgeSlotBits n + off.1) % edgeSlotBits n = off.1 := by
        rw [Nat.mul_comm slot.1 (edgeSlotBits n), Nat.mul_add_mod, Nat.mod_eq_of_lt off.2]
      simp only [encodeGraphBits, hdiv, hmod]
    rw [hfun, decodeSlot_encodeSlot]
  ext u v
  simp only [decodeGraphBits, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨slot, uv, hdec, heq⟩, _⟩
    rw [hslot slot] at hdec
    have hmem : uv ∈ canonicalEdgeList H := List.mem_of_getElem? hdec
    classical
    simp only [canonicalEdgeList, List.mem_filter, decide_eq_true_eq] at hmem
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hmem.2.2
    · exact hmem.2.2.symm
  · intro huv
    have hne : u ≠ v := H.ne_of_adj huv
    refine ⟨?_, hne⟩
    have hex : ∃ uv ∈ canonicalEdgeList H, s(u, v) = s(uv.1, uv.2) := by
      classical
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨(u, v), ?_, rfl⟩
        simp only [canonicalEdgeList, List.mem_filter, decide_eq_true_eq]
        exact ⟨mem_allVertexPairs u v, hlt, huv⟩
      · refine ⟨(v, u), ?_, Sym2.eq_swap⟩
        simp only [canonicalEdgeList, List.mem_filter, decide_eq_true_eq]
        exact ⟨mem_allVertexPairs v u, hgt, huv.symm⟩
    obtain ⟨uv, huv_mem, hsym⟩ := hex
    obtain ⟨idx, hidx_lt, hget⟩ := List.getElem_of_mem huv_mem
    refine ⟨⟨idx, lt_of_lt_of_le hidx_lt hlen⟩, uv, ?_, hsym⟩
    rw [hslot ⟨idx, lt_of_lt_of_le hidx_lt hlen⟩]
    simp [List.getElem?_eq_getElem hidx_lt, hget]

/-- Extract the last `m` bits of a site's view (as `Fin m → Bool`). -/
def takeTailBits (m : ℕ) (v : List Bool) : Fin m → Bool :=
  fun idx ↦ (v.drop (v.length - m)).getD idx.1 false

/-- Appending `List.ofFn f` to `v` and taking the tail `m` bits recovers `f` exactly. -/
theorem takeTailBits_append_ofFn (m : ℕ) (v : List Bool) (f : Fin m → Bool) :
    takeTailBits m (v ++ List.ofFn f) = f := by
  funext idx
  simp only [takeTailBits, List.length_append, List.length_ofFn, Nat.add_sub_cancel,
    List.drop_left, List.getD_eq_getElem?_getD, List.getElem?_ofFn, idx.2, ↓reduceDIte,
    Option.getD_some]

/-- Single site-turn in Algorithm 1 in the coordinator message-passing model: coordinator sends `H`
(`M * edgeSlotBits n` bits) to site `j`, site `j` decodes `H` from its private view, applies
`siteScaleStep`, and sends the updated spanner back to the coordinator (`M * edgeSlotBits n`
bits). -/
noncomputable def mpSiteTurn (n s k M : ℕ) (w : Fin n → Fin n → ℝ)
    (scaleIdx : ℕ) (j : Fin s) (H : SimpleGraph (Fin n)) :
    MessagePassingProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)) :=
  MessagePassingProtocol.coordSendList j (List.ofFn (encodeGraphBits n M H))
    (MessagePassingProtocol.siteSendBits j (M * edgeSlotBits n)
      (fun Gj view ↦
        let Hrec := decodeGraphBits n M (takeTailBits (M * edgeSlotBits n) view)
        encodeGraphBits n M (siteScaleStep k w scaleIdx Hrec Gj))
      (fun bits ↦ .output (decodeGraphBits n M bits)))

/-- Correctness of `mpSiteTurn` whenever `H` and its update have at most `M` edges. -/
theorem runWithViews_mpSiteTurn {n s k M : ℕ} (hk : 1 ≤ k) (w : Fin n → Fin n → ℝ)
    (scaleIdx : ℕ) (j : Fin s) (H : SimpleGraph (Fin n))
    (hH : ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth) (hM : mooreEdgeCap n k ≤ M)
    (D : DistributedGraph s (Fin n)) (views : Fin s → List Bool) :
    (mpSiteTurn n s k M w scaleIdx j H).runWithViews D views =
      siteScaleStep k w scaleIdx H (D j) := by
  classical
  simp only [mpSiteTurn, MessagePassingProtocol.runWithViews_coordSendList,
    MessagePassingProtocol.runWithViews_siteSendBits, MessagePassingProtocol.runWithViews_output]
  simp only [↓reduceIte, takeTailBits_append_ofFn]
  have hcardH : H.edgeFinset.card ≤ M :=
    (card_edgeFinset_le_mooreEdgeCap hk H hH).trans hM
  rw [decodeGraphBits_encodeGraphBits n M H hcardH]
  have hHg' : ((2 * k + 1 : ℕ) : ℕ∞) ≤ (siteScaleStep k w scaleIdx H (D j)).egirth :=
    egirth_greedyInsertList_ge H _ hH
  have hcardH' : (siteScaleStep k w scaleIdx H (D j)).edgeFinset.card ≤ M :=
    (card_edgeFinset_le_mooreEdgeCap hk _ hHg').trans hM
  exact decodeGraphBits_encodeGraphBits n M _ hcardH'

/-- Depth bound of one site turn in `mpSiteTurn`: at most `2 * M * edgeSlotBits n` bits. -/
theorem depth_mpSiteTurn_le (n s k M : ℕ) (w : Fin n → Fin n → ℝ)
    (scaleIdx : ℕ) (j : Fin s) (H : SimpleGraph (Fin n)) :
    (mpSiteTurn n s k M w scaleIdx j H).depth ≤ 2 * (M * edgeSlotBits n) := by
  simp only [mpSiteTurn, MessagePassingProtocol.depth_coordSendList, List.length_ofFn]
  have hsend := MessagePassingProtocol.depth_siteSendBits_le (s := s)
    (X := fun _ ↦ SimpleGraph (Fin n)) j (M * edgeSlotBits n)
    (fun Gj view ↦
      let Hrec := decodeGraphBits n M (takeTailBits (M * edgeSlotBits n) view)
      encodeGraphBits n M (siteScaleStep k w scaleIdx Hrec Gj))
    (fun bits ↦ .output (decodeGraphBits n M bits)) (d := 0) (fun _ ↦ le_rfl)
  dsimp only at hsend ⊢
  omega

/-- Sequential list execution of message-passing site turns `(scaleIdx, site)`. -/
noncomputable def mpSchedule (n s k M : ℕ) (w : Fin n → Fin n → ℝ) :
    List (ℕ × Fin s) → SimpleGraph (Fin n) →
    MessagePassingProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n))
  | [], H => .output H
  | (i, j) :: rest, H =>
      (mpSiteTurn n s k M w i j H).bind fun H' ↦ mpSchedule n s k M w rest H'

/-- Exact execution semantics of `mpSchedule`. -/
theorem runWithViews_mpSchedule {n s k M : ℕ} (hk : 1 ≤ k) (w : Fin n → Fin n → ℝ)
    (hM : mooreEdgeCap n k ≤ M) (D : DistributedGraph s (Fin n)) :
    ∀ (sched : List (ℕ × Fin s)) (H : SimpleGraph (Fin n))
      (_ : ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth) (views : Fin s → List Bool),
      (mpSchedule n s k M w sched H).runWithViews D views =
        sched.foldl (fun acc ij ↦ siteScaleStep k w ij.1 acc (D ij.2)) H
  | [], H, _, _ => rfl
  | (i, j) :: rest, H, hH, views => by
      simp only [mpSchedule, List.foldl_cons, MessagePassingProtocol.runWithViews_bind]
      rw [runWithViews_mpSiteTurn hk w i j H hH hM D views]
      exact runWithViews_mpSchedule hk w hM D rest (siteScaleStep k w i H (D j))
        (egirth_greedyInsertList_ge H _ hH) _

/-- Depth bound for `mpSchedule`: at most `sched.length * 2 * M * edgeSlotBits n` bits. -/
theorem depth_mpSchedule_le (n s k M : ℕ) (w : Fin n → Fin n → ℝ) :
    ∀ (sched : List (ℕ × Fin s)) (H : SimpleGraph (Fin n)),
      (mpSchedule n s k M w sched H).depth ≤ sched.length * (2 * (M * edgeSlotBits n))
  | [], _ => by simp [mpSchedule, MessagePassingProtocol.depth]
  | (i, j) :: rest, H => by
      simp only [mpSchedule, List.length_cons]
      have h1 := MessagePassingProtocol.depth_bind_le (mpSiteTurn n s k M w i j H)
        (fun H' ↦ mpSchedule n s k M w rest H')
        (d := rest.length * (2 * (M * edgeSlotBits n)))
        (fun H' ↦ depth_mpSchedule_le n s k M w rest H')
      have h2 := depth_mpSiteTurn_le n s k M w i j H
      calc (mpSchedule n s k M w ((i, j) :: rest) H).depth
          ≤ (mpSiteTurn n s k M w i j H).depth +
              rest.length * (2 * (M * edgeSlotBits n)) := h1
        _ ≤ 2 * (M * edgeSlotBits n) + rest.length * (2 * (M * edgeSlotBits n)) :=
            Nat.add_le_add_right h2 _
        _ = (rest.length + 1) * (2 * (M * edgeSlotBits n)) := by ring

/-- Scale-by-site schedule `[(0, 0), …, (0, s-1), …, (L-1, s-1)]` for Algorithm 1. -/
@[expose] def spannerSchedule (numScales s : ℕ) : List (ℕ × Fin s) :=
  (List.range numScales).flatMap fun i ↦ (List.finRange s).map fun j ↦ (i, j)

/-- Length of `spannerSchedule numScales s` is `numScales * s`. -/
theorem length_spannerSchedule (numScales s : ℕ) :
    (spannerSchedule numScales s).length = numScales * s := by
  simp [spannerSchedule, List.length_flatMap]

/-- Folding `siteScaleStep` over `spannerSchedule` agrees identically with `algSpannerOutput`. -/
theorem foldl_spannerSchedule_eq {n s k numScales : ℕ} (w : Fin n → Fin n → ℝ)
    (D : DistributedGraph s (Fin n)) (H : SimpleGraph (Fin n)) :
    (spannerSchedule numScales s).foldl (fun acc ij ↦ siteScaleStep k w ij.1 acc (D ij.2)) H =
      (List.range numScales).foldl (fun acc i ↦ fullScalePass k w i acc D) H := by
  have haux : ∀ (l : List ℕ) (A : SimpleGraph (Fin n)),
      (l.flatMap fun i ↦ (List.finRange s).map fun j ↦ (i, j)).foldl
        (fun acc ij ↦ siteScaleStep k w ij.1 acc (D ij.2)) A =
      l.foldl (fun acc i ↦ fullScalePass k w i acc D) A := by
    intro l
    induction l with
    | nil => intro A; rfl
    | cons i is ih =>
        intro A
        simp only [List.flatMap_cons, List.foldl_append, List.foldl_map, List.foldl_cons]
        exact ih (fullScalePass k w i A D)
  exact haux (List.range numScales) H

/-- Folding `siteScaleStep` over `spannerSchedule` starting from `⊥` equals `algSpannerOutput`. -/
theorem foldl_spannerSchedule_bot {n s k numScales : ℕ} (w : Fin n → Fin n → ℝ)
    (D : DistributedGraph s (Fin n)) :
    (spannerSchedule numScales s).foldl (fun acc ij ↦ siteScaleStep k w ij.1 acc (D ij.2)) ⊥ =
      algSpannerOutput k numScales w D :=
  foldl_spannerSchedule_eq w D ⊥

/-- Site `j` appears exactly `numScales` times in `spannerSchedule numScales s`. -/
theorem countP_spannerSchedule_site (numScales s : ℕ) (j : Fin s) :
    (spannerSchedule numScales s).countP (fun ij ↦ ij.2 == j) = numScales := by
  have h1 : ∀ i ∈ List.range numScales,
      ((List.countP fun ij : ℕ × Fin s ↦ ij.2 == j) ∘
        fun i ↦ (List.finRange s).map fun j' ↦ (i, j')) i = 1 := fun i _ ↦ by
    dsimp only [Function.comp_apply]
    rw [List.countP_map, show ((fun ij : ℕ × Fin s ↦ ij.2 == j) ∘ fun j' : Fin s ↦ (i, j')) =
      (· == j) from rfl, ← List.count_eq_countP, List.Nodup.count (a := j) (List.nodup_finRange s)]
    simp [List.mem_finRange]
  rw [spannerSchedule, List.countP_flatMap, List.map_congr_left h1, List.map_const',
    List.sum_replicate, smul_eq_mul, mul_one, List.length_range]

/-- **Algorithm 1 (`alg:spanner`) in the Message-Passing Model**: explicit coordinator
message-passing protocol constructing a weighted `(4k - 2)`-spanner. -/
noncomputable def algSpannerMP (n s k numScales : ℕ) (w : Fin n → Fin n → ℝ) :
    MessagePassingProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)) :=
  mpSchedule n s k (mooreEdgeCap n k) w (spannerSchedule numScales s) ⊥

/-- **Theorem 1 (`thm:spanner-mp`, `main.tex:288`)**: Given a weighted distributed graph on `n`
vertices across `s` sites (with or without duplication) with edge weights in `[1, 2 ^ numScales)`
and parameter `k ≥ 1`, `algSpannerMP` (Algorithm 1) constructs a weighted multiplicative
`(4k - 2)`-spanner of girth `≥ 2k + 1` and size `≤ n * (n ^ (1 / k) + 1)` using at most
`2 * numScales * s * mooreEdgeCap n k * (1 + 2 * (Nat.clog 2 n + 1))` bits of message-passing
communication (i.e. `O~(s * n^{1 + 1/k})` when `numScales = O(log(nw))`). -/
theorem thm_spanner_mp {n s k numScales : ℕ} (hk : 1 ≤ k)
    (w : Fin n → Fin n → ℝ) (hw_symm : ∀ u v, w u v = w v u) :
    let P := algSpannerMP n s k numScales w
    P.depth ≤ numScales * s * (2 * (mooreEdgeCap n k * edgeSlotBits n)) ∧
      ∀ D : DistributedGraph s (Fin n),
        (∀ u v, D.unionGraph.Adj u v → (1 : ℝ) ≤ w u v ∧ w u v < (2 : ℝ) ^ numScales) →
        WeightedGraph.IsWeightedMultSpanner D.unionGraph w (4 * (k : ℝ) - 2) (P.run D) ∧
          ((2 * k + 1 : ℕ) : ℕ∞) ≤ (P.run D).egirth ∧
          ∀ [Fintype (P.run D).edgeSet], (P.run D).edgeFinset.card ≤ mooreEdgeCap n k := by
  intro P
  refine ⟨?_, fun D hw_range ↦ ?_⟩
  · have hd := depth_mpSchedule_le n s k (mooreEdgeCap n k) w (spannerSchedule numScales s) ⊥
    rwa [length_spannerSchedule] at hd
  · have hrun : P.run D = algSpannerOutput k numScales w D := by
      rw [MessagePassingProtocol.run_eq_runWithViews]
      dsimp only [P, algSpannerMP]
      rw [runWithViews_mpSchedule hk w le_rfl D (spannerSchedule numScales s) ⊥ (by simp)]
      exact foldl_spannerSchedule_eq w D ⊥
    rw [hrun]
    exact algSpannerOutput_correct hk w hw_symm D hw_range

end MessagePassingSpanner

/-! ### 4. Blackboard Model Protocols (Theorem 2 & Algorithm 5) -/

section BlackboardSpanner

/-- Bits needed to broadcast one directed vertex pair `(u, v) : Fin n × Fin n`. -/
@[expose] def edgePairBits (n : ℕ) : ℕ :=
  2 * vertexBits n

/-- Encode a vertex pair `(u, v) : Fin n × Fin n` into `2 * vertexBits n` bits. -/
def encodePair (n : ℕ) (uv : Fin n × Fin n) : Fin (edgePairBits n) → Bool :=
  fun idx ↦
    if h : idx.1 < vertexBits n then
      BlackboardProtocol.natToBits (vertexBits n) uv.1.1 ⟨idx.1, h⟩
    else
      BlackboardProtocol.natToBits (vertexBits n) uv.2.1
        ⟨idx.1 - vertexBits n, by have := idx.2; unfold edgePairBits at this; omega⟩

/-- Decode `2 * vertexBits n` bits into an optional vertex pair `Option (Fin n × Fin n)`. -/
def decodePair (n : ℕ) (bits : Fin (edgePairBits n) → Bool) : Option (Fin n × Fin n) :=
  let uNat := BlackboardProtocol.bitsToNat fun j : Fin (vertexBits n) ↦
    bits ⟨j.1, by unfold edgePairBits; omega⟩
  let vNat := BlackboardProtocol.bitsToNat fun j : Fin (vertexBits n) ↦
    bits ⟨vertexBits n + j.1, by unfold edgePairBits; omega⟩
  if hu : uNat < n then
    if hv : vNat < n then some (⟨uNat, hu⟩, ⟨vNat, hv⟩) else none
  else none

/-- Decoding a vertex pair inverts encoding. -/
theorem decodePair_encodePair (n : ℕ) (uv : Fin n × Fin n) :
    decodePair n (encodePair n uv) = some uv := by
  rcases uv with ⟨u, v⟩
  have hu : u.1 < 2 ^ vertexBits n := lt_trans u.2 (lt_two_pow_vertexBits n)
  have hv : v.1 < 2 ^ vertexBits n := lt_trans v.2 (lt_two_pow_vertexBits n)
  have hfu : (fun j : Fin (vertexBits n) ↦
      encodePair n (u, v) ⟨j.1, by unfold edgePairBits; omega⟩) =
      BlackboardProtocol.natToBits (vertexBits n) u.1 := by
    funext j; simp [encodePair, j.2]
  have hfv : (fun j : Fin (vertexBits n) ↦
      encodePair n (u, v) ⟨vertexBits n + j.1, by unfold edgePairBits; omega⟩) =
      BlackboardProtocol.natToBits (vertexBits n) v.1 := by
    funext j
    have hnlt : ¬ (vertexBits n + j.1 < vertexBits n) := by omega
    simp only [encodePair, hnlt, ↓reduceDIte]
    exact congrArg (BlackboardProtocol.natToBits (vertexBits n) v.1) (Fin.ext (by simp))
  have hu' : BlackboardProtocol.bitsToNat
      (fun j : Fin (vertexBits n) ↦
        encodePair n (u, v) ⟨j.1, by unfold edgePairBits; omega⟩) = u.1 := by
    rw [hfu]; exact BlackboardProtocol.bitsToNat_natToBits (vertexBits n) u.1 hu
  have hv' : BlackboardProtocol.bitsToNat
      (fun j : Fin (vertexBits n) ↦
        encodePair n (u, v) ⟨vertexBits n + j.1, by unfold edgePairBits; omega⟩) = v.1 := by
    rw [hfv]; exact BlackboardProtocol.bitsToNat_natToBits (vertexBits n) v.1 hv
  simp only [decodePair, hu', hv', u.2, v.2, ↓reduceDIte]

/-- Find the first edge in `es` whose addition to `H` keeps girth `≥ 2k + 1` (i.e., `u ≠ v` and
`2 * k ≤ H.edist u v`). -/
noncomputable def findAddableEdge {n : ℕ} (k : ℕ) (H : SimpleGraph (Fin n))
    (es : List (Fin n × Fin n)) : Option (Fin n × Fin n) := by
  classical
  exact es.find? fun e ↦ decide (e.1 ≠ e.2 ∧ ((2 * k : ℕ) : ℕ∞) ≤ H.edist e.1 e.2)

/-- Incremental-edge blackboard protocol loop for Theorem 2 (`thm:spanner-bl`). Each `(i, j)` in
`sched` lets site `j` broadcast newly added edges from scale `i` one by one (`1 + edgePairBits n`
bits per added edge, decrementing the global edge budget `rem`), followed by a single `1`-bit
completion marker (`false`) when no more edges at `(i, j)` can be added. -/
noncomputable def bbSpannerLoop (n s k : ℕ) (w : Fin n → Fin n → ℝ) :
    (sched : List (ℕ × Fin s)) → (rem : ℕ) → SimpleGraph (Fin n) →
    BlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n))
  | [], _, H => .output H
  | _ :: _, 0, H => .output H
  | (i, j) :: rest, rem + 1, H =>
      .speak j
        (fun Gj ↦ (findAddableEdge k H (scaleEdges w i Gj)).isSome)
        (bbSpannerLoop n s k w rest (rem + 1) H)
        (BlackboardProtocol.sendBits j (edgePairBits n)
          (fun Gj ↦
            match findAddableEdge k H (scaleEdges w i Gj) with
            | some uv => encodePair n uv
            | none => fun _ ↦ false)
          (fun bits ↦
            match decodePair n bits with
            | some uv => bbSpannerLoop n s k w ((i, j) :: rest) rem (addSingleEdge H uv.1 uv.2)
            | none => .output H))
termination_by sched rem _ => sched.length + rem

/-- Exact worst-case bit-depth bound for `bbSpannerLoop`: at most
`sched.length + rem * (1 + edgePairBits n)` bits! -/
theorem depth_bbSpannerLoop_le (n s k : ℕ) (w : Fin n → Fin n → ℝ) :
    ∀ (sched : List (ℕ × Fin s)) (rem : ℕ) (H : SimpleGraph (Fin n)),
      (bbSpannerLoop n s k w sched rem H).depth ≤
        sched.length + rem * (1 + edgePairBits n)
  | [], _, _ => by simp [bbSpannerLoop]
  | _ :: _, 0, _ => by simp [bbSpannerLoop]
  | (i, j) :: rest, rem + 1, H => by
      rw [bbSpannerLoop]
      simp only [BlackboardProtocol.depth_speak, List.length_cons]
      have hfalse := depth_bbSpannerLoop_le n s k w rest (rem + 1) H
      let cont : (Fin (edgePairBits n) → Bool) →
          BlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)) :=
        fun bits ↦
          match decodePair n bits with
          | some uv => bbSpannerLoop n s k w ((i, j) :: rest) rem (addSingleEdge H uv.1 uv.2)
          | none => .output H
      have hcont : ∀ bits, (cont bits).depth ≤ (rest.length + 1) + rem * (1 + edgePairBits n) := by
        intro bits
        dsimp only [cont]
        cases decodePair n bits with
        | none => simp [BlackboardProtocol.depth_output]
        | some uv =>
            simpa [List.length_cons] using
              depth_bbSpannerLoop_le n s k w ((i, j) :: rest) rem (addSingleEdge H uv.1 uv.2)
      have htrue := BlackboardProtocol.depth_sendBits_le (s := s)
        (X := fun _ ↦ SimpleGraph (Fin n)) j (edgePairBits n)
        (fun Gj ↦
          match findAddableEdge k H (scaleEdges w i Gj) with
          | some uv => encodePair n uv
          | none => fun _ ↦ false)
        cont hcont
      have hmul : (rem + 1) * (1 + edgePairBits n) =
          rem * (1 + edgePairBits n) + 1 + edgePairBits n := by ring
      dsimp only [cont] at htrue
      omega
termination_by sched rem _ => sched.length + rem

private lemma bbSpannerLoop_props {n s k : ℕ} (hk : 1 ≤ k) (w : Fin n → Fin n → ℝ)
    (hw_symm : ∀ u v, w u v = w v u) (D : DistributedGraph s (Fin n)) :
    ∀ (sched : List (ℕ × Fin s)) (rem : ℕ) (H : SimpleGraph (Fin n)),
      sched.Pairwise (fun a b ↦ a.1 ≤ b.1) →
      H ≤ D.unionGraph →
      ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth →
      (∀ [Fintype H.edgeSet], mooreEdgeCap n k < H.edgeFinset.card + rem) →
      let out := (bbSpannerLoop n s k w sched rem H).run D
      H ≤ out ∧
        out ≤ D.unionGraph ∧
        ((2 * k + 1 : ℕ) : ℕ∞) ≤ out.egirth ∧
        (∀ ij ∈ sched, ∀ e ∈ scaleEdges w ij.1 (D ij.2), e.1 ≠ e.2 →
          ∃ Hmid : SimpleGraph (Fin n), Hmid ≤ out ∧
            (∀ x y, Hmid.Adj x y → w x y < (2 : ℝ) ^ (ij.1 + 1) ∨ H.Adj x y) ∧
            Hmid.edist e.1 e.2 ≤ ((2 * k - 1 : ℕ) : ℕ∞))
  | [], _, H, _, hHG, hHg, _ => by
      simp only [bbSpannerLoop, BlackboardProtocol.run_output]
      exact ⟨le_rfl, hHG, hHg, fun _ hmem ↦ by simp at hmem⟩
  | (i, j) :: rest, 0, H, _, _, hHg, hbud => by
      classical
      have hcap := card_edgeFinset_le_mooreEdgeCap hk H hHg
      have hgt : mooreEdgeCap n k < H.edgeFinset.card + 0 := hbud
      omega
  | (i, j) :: rest, rem + 1, H, hmono, hHG, hHg, hbud => by
      classical
      rw [bbSpannerLoop]
      simp only [BlackboardProtocol.run_speak]
      by_cases hsome : (findAddableEdge k H (scaleEdges w i (D j))).isSome
      · simp only [hsome, ↓reduceIte, BlackboardProtocol.run_sendBits]
        obtain ⟨uv, hfind⟩ := Option.isSome_iff_exists.mp hsome
        simp only [hfind, decodePair_encodePair]
        have hmem_uv : uv ∈ scaleEdges w i (D j) := List.mem_of_find?_eq_some hfind
        have hpred_uv : uv.1 ≠ uv.2 ∧ ((2 * k : ℕ) : ℕ∞) ≤ H.edist uv.1 uv.2 := by
          have := List.find?_some hfind
          simpa [decide_eq_true_eq] using this
        set H' := addSingleEdge H uv.1 uv.2
        have hHH' : H ≤ H' := le_addSingleEdge H uv.1 uv.2
        have hH'G : H' ≤ D.unionGraph := by
          refine sup_le hHG ?_
          intro x y hxy
          simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hxy
          have hadj := scaleEdges_sub_union hmem_uv
          rcases Sym2.eq_iff.mp hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hadj
          · exact hadj.symm
        have hH'g : ((2 * k + 1 : ℕ) : ℕ∞) ≤ H'.egirth :=
          egirth_addSingleEdge_ge hHg hpred_uv.2
        have hnot_adj : ¬ H.Adj uv.1 uv.2 := by
          intro hadj
          have hed1 : H.edist uv.1 uv.2 = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
          rw [hed1] at hpred_uv
          have hle : 2 * k ≤ 1 := Nat.cast_le.mp hpred_uv.2
          omega
        have hbud' : ∀ [Fintype H'.edgeSet], mooreEdgeCap n k < H'.edgeFinset.card + rem := by
          intro instH'
          have hcard_eq :
              @Finset.card _ (@SimpleGraph.edgeFinset _ H' instH') =
                H.edgeFinset.card + 1 := by
            convert card_edgeFinset_addSingleEdge H hpred_uv.1 hnot_adj
          have hgt : mooreEdgeCap n k < H.edgeFinset.card + (rem + 1) := hbud
          omega
        have ih :=
          bbSpannerLoop_props hk w hw_symm D ((i, j) :: rest) rem H' hmono hH'G hH'g hbud'
        have hH'_wt : ∀ x y, H'.Adj x y → w x y < (2 : ℝ) ^ (i + 1) ∨ H.Adj x y := by
          intro x y hxy
          rcases hxy with hold | hnew
          · exact Or.inr hold
          · left
            simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
            have hlt := scaleEdges_weight_lt hmem_uv
            rcases Sym2.eq_iff.mp hnew.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hlt
            · rw [hw_symm]; exact hlt
        refine ⟨hHH'.trans ih.1, ih.2.1, ih.2.2.1, ?_⟩
        intro ij hij e he hne
        have hi_le : i ≤ ij.1 := by
          rw [List.mem_cons] at hij
          rcases hij with rfl | hrest
          · exact le_rfl
          · exact (List.pairwise_cons.mp hmono).1 ij hrest
        obtain ⟨Hmid, hmid_le, hmid_wt, hmid_ed⟩ := ih.2.2.2 ij hij e he hne
        refine ⟨Hmid, hmid_le, ?_, hmid_ed⟩
        intro x y hxy
        rcases hmid_wt x y hxy with hlt | hH'xy
        · exact Or.inl hlt
        · rcases hH'_wt x y hH'xy with hlt' | hHxy
          · left
            have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ (ij.1 + 1) :=
              pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hi_le 1)
            exact lt_of_lt_of_le hlt' hpow
          · exact Or.inr hHxy
      · simp only [hsome]
        have hfind : findAddableEdge k H (scaleEdges w i (D j)) = none :=
          Option.not_isSome_iff_eq_none.mp hsome
        have hmono_rest : rest.Pairwise (fun a b ↦ a.1 ≤ b.1) := (List.pairwise_cons.mp hmono).2
        have ih := bbSpannerLoop_props hk w hw_symm D rest (rem + 1) H hmono_rest hHG hHg hbud
        refine ⟨ih.1, ih.2.1, ih.2.2.1, ?_⟩
        intro ij hij e he hne
        rw [List.mem_cons] at hij
        rcases hij with rfl | hmem_rest
        · have hnot : ¬ (e.1 ≠ e.2 ∧ ((2 * k : ℕ) : ℕ∞) ≤ H.edist e.1 e.2) := by
            have hnone := List.find?_eq_none.mp hfind e he
            simpa [decide_eq_true_eq] using hnone
          have hlt : H.edist e.1 e.2 < ((2 * k : ℕ) : ℕ∞) := by
            push Not at hnot
            exact hnot hne
          have hne_top : H.edist e.1 e.2 ≠ ⊤ := ne_top_of_lt hlt
          lift H.edist e.1 e.2 to ℕ using hne_top with d hd
          have hnat : d ≤ 2 * k - 1 := by
            have := Nat.cast_lt.mp hlt; omega
          exact ⟨H, ih.1, fun _ _ hxy ↦ Or.inr hxy, by rw [← hd]; exact_mod_cast hnat⟩
        · exact ih.2.2.2 ij hmem_rest e he hne
termination_by sched rem _ => sched.length + rem

private lemma pairwise_spannerSchedule (numScales s : ℕ) :
    (spannerSchedule numScales s).Pairwise (fun a b ↦ a.1 ≤ b.1) := by
  unfold spannerSchedule
  refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
  · intro i _
    exact List.pairwise_map.mpr (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ le_rfl)
  · refine List.pairwise_lt_range.imp ?_
    intro a b hab x hx y hy
    simp only [List.mem_map, List.mem_finRange, true_and] at hx hy
    rcases hx with ⟨_, rfl⟩
    rcases hy with ⟨_, rfl⟩
    exact Nat.le_of_lt hab

private lemma card_edgeFinset_bot {n : ℕ} [Fintype (⊥ : SimpleGraph (Fin n)).edgeSet] :
    (⊥ : SimpleGraph (Fin n)).edgeFinset.card = 0 := by
  have he : (⊥ : SimpleGraph (Fin n)).edgeFinset = ∅ := by
    ext e
    simp [SimpleGraph.mem_edgeFinset]
  rw [he]
  rfl

private lemma isMultSpanner_of_adj_edist {V : Type*} {G H : SimpleGraph V} {t : ℕ}
    (hHG : H ≤ G) (hadj : ∀ u v, G.Adj u v → H.edist u v ≤ (t : ℕ∞)) :
    G.IsMultSpanner (t : ℝ) H := by
  refine ⟨hHG, fun u v hreach ↦ ?_⟩
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  have hwalk : ∀ {a b : V} (q : G.Walk a b), H.edist a b ≤ ((t * q.length : ℕ) : ℕ∞) := by
    intro a b q
    induction q with
    | nil => simp
    | @cons x y z hxy rest ih =>
        calc H.edist x z
            ≤ H.edist x y + H.edist y z := H.edist_triangle
          _ ≤ (t : ℕ∞) + ((t * rest.length : ℕ) : ℕ∞) := add_le_add (hadj x y hxy) ih
          _ = ((t * (rest.length + 1) : ℕ) : ℕ∞) := by
              rw [← Nat.cast_add]; congr 1; ring
  have hed : H.edist u v ≤ ((t * G.dist u v : ℕ) : ℕ∞) := by
    rw [← hp]; exact hwalk p
  have hrH : H.Reachable u v :=
    SimpleGraph.edist_ne_top_iff_reachable.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed)
  refine ⟨hrH, ?_⟩
  rw [← hrH.coe_dist_eq_edist] at hed
  have hdH : H.dist u v ≤ t * G.dist u v := Nat.cast_le.mp hed
  dsimp only
  exact_mod_cast hdH

/-- **Algorithm 1 (`alg:spanner`) in the Blackboard Model** (incremental edge broadcast):
each `(scale, site)` turn broadcasts only newly added edges (`1 + 2 * vertexBits n` bits each)
plus a `1`-bit end-of-turn marker. -/
noncomputable def algSpannerBB (n s k numScales : ℕ) (w : Fin n → Fin n → ℝ) :
    BlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)) :=
  bbSpannerLoop n s k w (spannerSchedule numScales s) (mooreEdgeCap n k + 1) ⊥

/-- **Theorem 2 (`thm:spanner-bl`, weighted case, `main.tex:301`, `main.tex:520`)**:
In the blackboard model (with or without duplication), `algSpannerBB` constructs a weighted
multiplicative `(4k - 2)`-spanner of girth `≥ 2k + 1` and size `≤ n * (n ^ (1/k) + 1)` using at
most `numScales * s + (mooreEdgeCap n k + 1) * (1 + 2 * (Nat.clog 2 n + 1))` bits of communication
(i.e. `O~(s + n^{1 + 1/k})` when `numScales = O(log(nw))`). -/
theorem thm_spanner_bl_weighted {n s k numScales : ℕ} (hk : 1 ≤ k)
    (w : Fin n → Fin n → ℝ) (hw_symm : ∀ u v, w u v = w v u) :
    let P := algSpannerBB n s k numScales w
    P.depth ≤ numScales * s + (mooreEdgeCap n k + 1) * (1 + edgePairBits n) ∧
      ∀ D : DistributedGraph s (Fin n),
        (∀ u v, D.unionGraph.Adj u v → (1 : ℝ) ≤ w u v ∧ w u v < (2 : ℝ) ^ numScales) →
        WeightedGraph.IsWeightedMultSpanner D.unionGraph w (4 * (k : ℝ) - 2) (P.run D) ∧
          ((2 * k + 1 : ℕ) : ℕ∞) ≤ (P.run D).egirth ∧
          ∀ [Fintype (P.run D).edgeSet], (P.run D).edgeFinset.card ≤ mooreEdgeCap n k := by
  intro P
  refine ⟨?_, fun D hw_range ↦ ?_⟩
  · have hd :=
      depth_bbSpannerLoop_le n s k w (spannerSchedule numScales s) (mooreEdgeCap n k + 1) ⊥
    rwa [length_spannerSchedule] at hd
  · have hbud : ∀ [Fintype (⊥ : SimpleGraph (Fin n)).edgeSet],
        mooreEdgeCap n k < (⊥ : SimpleGraph (Fin n)).edgeFinset.card + (mooreEdgeCap n k + 1) := by
      intro _; rw [card_edgeFinset_bot]; omega
    have hprops := bbSpannerLoop_props hk w hw_symm D (spannerSchedule numScales s)
      (mooreEdgeCap n k + 1) ⊥ (pairwise_spannerSchedule numScales s) bot_le (by simp) hbud
    have hHG : P.run D ≤ D.unionGraph := hprops.2.1
    have hHg : ((2 * k + 1 : ℕ) : ℕ∞) ≤ (P.run D).egirth := hprops.2.2.1
    have hspan :
        WeightedGraph.IsWeightedMultSpanner D.unionGraph w (4 * (k : ℝ) - 2) (P.run D) := by
      have hα : 0 ≤ 4 * (k : ℝ) - 2 := by
        have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hw_nn : ∀ x y, D.unionGraph.Adj x y → 0 ≤ w x y := fun x y hxy ↦
        le_trans zero_le_one (hw_range x y hxy).1
      refine WeightedGraph.isWeightedMultSpanner_of_adj hα hw_nn hHG fun u v huv ↦ ?_
      obtain ⟨h1, h2⟩ := hw_range u v huv
      obtain ⟨i, hiL, hlo, hhi⟩ := exists_scale_of_range h1 h2
      obtain ⟨j, hj⟩ := (D.unionGraph_adj u v).mp huv
      have hmem_sched : (i, j) ∈ spannerSchedule numScales s := by
        simp only [spannerSchedule, List.mem_flatMap, List.mem_range, List.mem_map,
          List.mem_finRange, true_and]
        exact ⟨i, hiL, j, rfl⟩
      have hmem_scale : (u, v) ∈ scaleEdges w i (D j) := by
        classical
        simp only [scaleEdges, List.mem_filter, decide_eq_true_eq]
        exact ⟨mem_allVertexPairs u v, hj, hlo, hhi⟩
      have hne : u ≠ v := D.unionGraph.ne_of_adj huv
      obtain ⟨Hmid, hmid_le, hmid_wt, hmid_ed⟩ :=
        hprops.2.2.2 (i, j) hmem_sched (u, v) hmem_scale hne
      have hreach : Hmid.Reachable u v :=
        SimpleGraph.edist_ne_top_iff_reachable.mp
          (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hmid_ed)
      obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
      have hplen : p.length ≤ 2 * k - 1 := by
        rw [hp]
        rw [← hreach.coe_dist_eq_edist] at hmid_ed
        exact Nat.cast_le.mp hmid_ed
      let hpH : (P.run D).Walk u v := p.mapLe hmid_le
      have hwH : ∀ x y, (P.run D).Adj x y → 0 ≤ w x y := fun x y hxy ↦ hw_nn x y (hHG hxy)
      refine ⟨⟨hpH⟩, ?_⟩
      have hB : 0 ≤ (2 : ℝ) ^ (i + 1) := by positivity
      have hpw : WeightedGraph.walkWeight w p ≤ (p.length : ℝ) * (2 : ℝ) ^ (i + 1) := by
        refine walkWeight_le_length_mul_bound hB (fun x y hxy ↦ ?_) p
        rcases hmid_wt x y hxy with hlt | hbot
        · exact hlt.le
        · exact False.elim hbot
      have hpow2 : (2 : ℝ) ^ (i + 1) ≤ 2 * w u v := by
        rw [pow_succ']
        linarith
      have hplenR : (p.length : ℝ) ≤ 2 * (k : ℝ) - 1 := by
        have hcast : (p.length : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast hplen
        have hsub : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        linarith
      have hk_nonneg : 0 ≤ 2 * (k : ℝ) - 1 := by
        have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      calc WeightedGraph.weightedDist (P.run D) w u v
          ≤ WeightedGraph.walkWeight w hpH := WeightedGraph.weightedDist_le_walkWeight hwH hpH
        _ = WeightedGraph.walkWeight w p := WeightedGraph.walkWeight_mapLe hmid_le w p
        _ ≤ (p.length : ℝ) * (2 : ℝ) ^ (i + 1) := hpw
        _ ≤ (2 * (k : ℝ) - 1) * (2 * w u v) := mul_le_mul hplenR hpow2 hB hk_nonneg
        _ = (4 * (k : ℝ) - 2) * w u v := by ring
    exact ⟨hspan, hHg, card_edgeFinset_le_mooreEdgeCap hk (P.run D) hHg⟩

/-- Worst-case bit depth of `algSpannerBB`. -/
theorem depth_algSpannerBB_le (n s k numScales : ℕ) (w : Fin n → Fin n → ℝ) :
    (algSpannerBB n s k numScales w).depth ≤
      numScales * s + (mooreEdgeCap n k + 1) * (1 + edgePairBits n) := by
  have hd := depth_bbSpannerLoop_le n s k w (spannerSchedule numScales s) (mooreEdgeCap n k + 1) ⊥
  simpa [algSpannerBB, length_spannerSchedule] using hd

/-- **Algorithm 5 (`alg:spanner-unweighted`, `main.tex:531`) in the Blackboard Model**:
single-scale unweighted `(2k - 1)`-spanner using incremental edge broadcasts. -/
noncomputable def algSpannerBBUnweighted (n s k : ℕ) :
    BlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)) :=
  algSpannerBB n s k 1 (fun _ _ ↦ 1)

/-- **Theorem 2 (`thm:spanner-bl`, unweighted, `main.tex:301`, `main.tex:520`, `main.tex:531`)**:
In the blackboard model (with or without duplication), `algSpannerBBUnweighted` constructs an
unweighted multiplicative `(2k - 1)`-spanner (`IsMultSpanner (2 * k - 1)`) of girth
`≥ 2k + 1` and size `≤ n * (n ^ (1/k) + 1)` using at most
`s + (mooreEdgeCap n k + 1) * (1 + 2 * (Nat.clog 2 n + 1))` bits of communication
(i.e. `O(s + n^{1 + 1/k} log n)` bits). -/
theorem thm_spanner_bl_unweighted {n s k : ℕ} (hk : 1 ≤ k) :
    let P := algSpannerBBUnweighted n s k
    P.depth ≤ s + (mooreEdgeCap n k + 1) * (1 + edgePairBits n) ∧
      ∀ D : DistributedGraph s (Fin n),
        D.unionGraph.IsMultSpanner (2 * (k : ℝ) - 1) (P.run D) ∧
          ((2 * k + 1 : ℕ) : ℕ∞) ≤ (P.run D).egirth ∧
          ∀ [Fintype (P.run D).edgeSet], (P.run D).edgeFinset.card ≤ mooreEdgeCap n k := by
  intro P
  have h1 : ∀ u v : Fin n, (1 : ℝ) = (1 : ℝ) := fun _ _ ↦ rfl
  refine ⟨?_, fun D ↦ ?_⟩
  · have hd := depth_bbSpannerLoop_le n s k (fun _ _ ↦ (1 : ℝ))
      (spannerSchedule 1 s) (mooreEdgeCap n k + 1) ⊥
    simpa [P, algSpannerBBUnweighted, algSpannerBB, length_spannerSchedule] using hd
  · have hbud : ∀ [Fintype (⊥ : SimpleGraph (Fin n)).edgeSet],
        mooreEdgeCap n k < (⊥ : SimpleGraph (Fin n)).edgeFinset.card + (mooreEdgeCap n k + 1) := by
      intro _; rw [card_edgeFinset_bot]; omega
    have hprops := bbSpannerLoop_props hk (fun _ _ ↦ (1 : ℝ)) h1 D
      (spannerSchedule 1 s) (mooreEdgeCap n k + 1) ⊥
      (pairwise_spannerSchedule 1 s) bot_le (by simp) hbud
    have hHG : P.run D ≤ D.unionGraph := hprops.2.1
    have hHg : ((2 * k + 1 : ℕ) : ℕ∞) ≤ (P.run D).egirth := hprops.2.2.1
    have hspan_nat : D.unionGraph.IsMultSpanner ((2 * k - 1 : ℕ) : ℝ) (P.run D) := by
      refine isMultSpanner_of_adj_edist hHG fun u v huv ↦ ?_
      obtain ⟨j, hj⟩ := (D.unionGraph_adj u v).mp huv
      have hmem_sched : (0, j) ∈ spannerSchedule 1 s := by
        simp only [spannerSchedule, List.mem_flatMap, List.mem_range, List.mem_map,
          List.mem_finRange, true_and]
        exact ⟨0, Nat.zero_lt_one, j, rfl⟩
      have hmem_scale : (u, v) ∈ scaleEdges (fun _ _ ↦ (1 : ℝ)) 0 (D j) := by
        classical
        simp only [scaleEdges, List.mem_filter, decide_eq_true_eq]
        exact ⟨mem_allVertexPairs u v, hj, by norm_num, by norm_num⟩
      have hne : u ≠ v := D.unionGraph.ne_of_adj huv
      obtain ⟨Hmid, hmid_le, _, hmid_ed⟩ :=
        hprops.2.2.2 (0, j) hmem_sched (u, v) hmem_scale hne
      exact le_trans (SimpleGraph.edist_anti hmid_le) hmid_ed
    have hsub : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hsub] at hspan_nat
    exact ⟨hspan_nat, hHg, card_edgeFinset_le_mooreEdgeCap hk (P.run D) hHg⟩

/-- **Formalization note witness (`main.tex:299`, `main.tex:547`)**: if a blackboard protocol
literally retransmits the entire growing spanner `H` (of size `t` edges after `t` single-edge
additions) on each of `m` sites that each add `1` new edge, the total number of transmitted edge
records is `∑_{t=1}^m t = m * (m + 1) / 2` (quadratic in `m`), whereas incremental edge broadcast
transmits only `m` edge records. -/
theorem retransmit_full_spanner_quadratic_cost (m : ℕ) :
    2 * (∑ t ∈ Finset.range m, (t + 1)) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring

end BlackboardSpanner

end Papers.arxiv_2302_09652
