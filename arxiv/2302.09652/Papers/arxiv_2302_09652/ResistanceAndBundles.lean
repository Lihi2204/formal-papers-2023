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

public import Papers.arxiv_2302_09652.Defs
public import Papers.arxiv_2302_09652.WeightedSpanners

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `t`-Bundle Spanners and Effective Resistance Bounds (`eq:serial`–`eq:resistance1`)

This module formalizes:
1. **Distributed `t`-bundle weighted spanners** (`main.tex:308–311`): sequential peeling of `t`
   pairwise edge-disjoint weighted `(4k - 2)`-spanners in both the blackboard model
   (`tBundleSpannerBB`, `tBundleSpannerBB_correct`, `O~(t * (s + n))` bits at `k = ⌈log₂ n⌉ + 1`)
   and the coordinator message-passing model (`tBundleSpannerMP`, `tBundleSpannerMP_correct`,
   `O~(t * s * n)` bits).
2. **Series and parallel effective resistance bounds** (`main.tex:597–627`, `eq:alpha`, `eq:serial`,
   `eq:resistance`, `eq:Lewf`, `eq:resistance1`):
   * `effectiveConductance_ge_inv_walkWeight`: series resistance lower bound on conductance along a
     simple path in a weighted subgraph.
   * `effectiveResistance_le_of_tBundle`: parallel resistance bound `R_G(u, v) ≤ α / (t * W(u, v))`
     from `t` pairwise edge-disjoint weighted `α`-spanners built on resistances `1 / W`.
   * `singleEdge_loewner_le_of_tBundle`: the key Loewner inequality
     `W(u, v) • L_G^e ⪯ (α / t) • L_G` (`eq:resistance1`, `main.tex:626`).

## Main definitions

* `Papers.arxiv_2302_09652.graphDiff`
* `Papers.arxiv_2302_09652.singleEdgeGraph`
* `Papers.arxiv_2302_09652.restrictGraph`
* `Papers.arxiv_2302_09652.tBundleSpannerBB`
* `Papers.arxiv_2302_09652.tBundleSpannerMP`

## Main results

* `Papers.arxiv_2302_09652.mooreEdgeCap_log_le`
* `Papers.arxiv_2302_09652.tBundleSpannerBB_correct`
* `Papers.arxiv_2302_09652.tBundleSpannerMP_correct`
* `Papers.arxiv_2302_09652.effectiveResistance_le_of_tBundle`
* `Papers.arxiv_2302_09652.singleEdge_loewner_le_of_tBundle`
-/

public section

namespace Papers.arxiv_2302_09652

open Finset Matrix SimpleGraph
open scoped BigOperators

/-! ### 1. Graph Difference -/

section GraphDiff

variable {V : Type*}

/-- Edge difference `G \ H` of two simple graphs on the same vertex set. -/
def graphDiff (G H : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ H.Adj u v
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, fun h ↦ h2 h.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ G.ne_of_adj h rfl⟩

/-- Adjacency characterization of `graphDiff`. -/
theorem graphDiff_adj (G H : SimpleGraph V) (u v : V) :
    (graphDiff G H).Adj u v ↔ G.Adj u v ∧ ¬ H.Adj u v := Iff.rfl

/-- `graphDiff G H` is a subgraph of `G`. -/
theorem graphDiff_le (G H : SimpleGraph V) : graphDiff G H ≤ G :=
  fun _ _ h ↦ h.1

/-- `graphDiff G H` is edge-disjoint from `H`. -/
theorem disjoint_graphDiff (G H : SimpleGraph V) : Disjoint (graphDiff G H) H := by
  rw [disjoint_iff]
  ext u v
  simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, graphDiff_adj, iff_false, not_and]
  exact fun ⟨_, hnot⟩ hH ↦ hnot hH

/-- Subtracting a common graph `J` commutes with taking the distributed union graph. -/
theorem unionGraph_graphDiff {s : ℕ} (D : DistributedGraph s V) (J : SimpleGraph V) :
    DistributedGraph.unionGraph (fun i : Fin s ↦ graphDiff (D i) J) =
      graphDiff D.unionGraph J := by
  ext u v
  simp only [DistributedGraph.unionGraph_adj, graphDiff_adj]
  exact ⟨fun ⟨i, h1, h2⟩ ↦ ⟨⟨i, h1⟩, h2⟩, fun ⟨⟨i, h1⟩, h2⟩ ↦ ⟨i, h1, h2⟩⟩

end GraphDiff

/-! ### 2. `t`-Bundle Weighted Spanners in the Blackboard Model -/

section BlackboardBundle

/-- Sequential peeling loop constructing `t` pairwise edge-disjoint weighted `(4k - 2)`-spanners
in the blackboard model (with or without edge duplication). -/
noncomputable def tBundleSpannerBBLoop (n s k numScales : ℕ) (w : Fin n → Fin n → ℝ) :
    (t : ℕ) → SimpleGraph (Fin n) →
    BlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (Fin t → SimpleGraph (Fin n))
  | 0, _ => .output Fin.elim0
  | t + 1, J_acc =>
      ((algSpannerBB n s k numScales w).comap fun _ Gj ↦ graphDiff Gj J_acc).bind fun J0 ↦
        (tBundleSpannerBBLoop n s k numScales w t (J_acc ⊔ J0)).map
          (fun rest : Fin t → SimpleGraph (Fin n) ↦
            (Fin.cons J0 rest : Fin (t + 1) → SimpleGraph (Fin n)))

/-- Depth bound for `tBundleSpannerBBLoop`. -/
theorem depth_tBundleSpannerBBLoop_le (n s k numScales : ℕ) (w : Fin n → Fin n → ℝ) :
    ∀ (t : ℕ) (J_acc : SimpleGraph (Fin n)),
      (tBundleSpannerBBLoop n s k numScales w t J_acc).depth ≤
        t * (numScales * s + (mooreEdgeCap n k + 1) * (1 + edgePairBits n))
  | 0, _ => by simp [tBundleSpannerBBLoop]
  | t + 1, J_acc => by
      simp only [tBundleSpannerBBLoop]
      have h1 := BlackboardProtocol.depth_bind_le
        ((algSpannerBB n s k numScales w).comap fun _ Gj ↦ graphDiff Gj J_acc)
        (fun J0 ↦ (tBundleSpannerBBLoop n s k numScales w t (J_acc ⊔ J0)).map
          (fun rest : Fin t → SimpleGraph (Fin n) ↦
            (Fin.cons J0 rest : Fin (t + 1) → SimpleGraph (Fin n))))
        (d := t * (numScales * s + (mooreEdgeCap n k + 1) * (1 + edgePairBits n)))
        (fun J0 ↦ (BlackboardProtocol.depth_map_le
          (fun rest : Fin t → SimpleGraph (Fin n) ↦
            (Fin.cons J0 rest : Fin (t + 1) → SimpleGraph (Fin n)))
          (tBundleSpannerBBLoop n s k numScales w t (J_acc ⊔ J0))).trans
          (depth_tBundleSpannerBBLoop_le n s k numScales w t (J_acc ⊔ J0)))
      have h0 : ((algSpannerBB n s k numScales w).comap fun _ Gj ↦ graphDiff Gj J_acc).depth ≤
          numScales * s + (mooreEdgeCap n k + 1) * (1 + edgePairBits n) := by
        rw [BlackboardProtocol.depth_comap]
        exact depth_algSpannerBB_le n s k numScales w
      have hmul : (t + 1) * (numScales * s + (mooreEdgeCap n k + 1) * (1 + edgePairBits n)) =
          (numScales * s + (mooreEdgeCap n k + 1) * (1 + edgePairBits n)) +
            t * (numScales * s + (mooreEdgeCap n k + 1) * (1 + edgePairBits n)) := by ring
      omega

/-- **`t`-bundle weighted spanner protocol in the blackboard model** (`main.tex:308–311`). -/
noncomputable def tBundleSpannerBB (n s t k numScales : ℕ) (w : Fin n → Fin n → ℝ) :
    BlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (Fin t → SimpleGraph (Fin n)) :=
  tBundleSpannerBBLoop n s k numScales w t ⊥

private lemma tBundleSpannerBBLoop_props {n s k numScales : ℕ} (hk : 1 ≤ k)
    (w : Fin n → Fin n → ℝ) (hw_symm : ∀ u v, w u v = w v u) (D : DistributedGraph s (Fin n))
    (hw_range : ∀ u v, D.unionGraph.Adj u v → 1 ≤ w u v ∧ w u v < (2 : ℝ) ^ numScales) :
    ∀ (t : ℕ) (J_acc : SimpleGraph (Fin n)),
      let J := (tBundleSpannerBBLoop n s k numScales w t J_acc).run D
      (∀ i : Fin t, J i ≤ graphDiff D.unionGraph J_acc) ∧
      (∀ i j : Fin t, i ≠ j → Disjoint (J i) (J j)) ∧
      (∀ i : Fin t, ∀ [Fintype (J i).edgeSet], (J i).edgeFinset.card ≤ mooreEdgeCap n k) ∧
      (∀ u v : Fin n, D.unionGraph.Adj u v → ¬ J_acc.Adj u v →
        (∀ i : Fin t, ¬ (J i).Adj u v) →
        ∀ i : Fin t, (J i).Reachable u v ∧
          WeightedGraph.weightedDist (J i) w u v ≤ (4 * (k : ℝ) - 2) * w u v)
  | 0, _ => by
      simp only [tBundleSpannerBBLoop, BlackboardProtocol.run_output]
      exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ _ _ _ _ i ↦ i.elim0⟩
  | t + 1, J_acc => by
      simp only [tBundleSpannerBBLoop, BlackboardProtocol.run_bind, BlackboardProtocol.run_comap,
        BlackboardProtocol.run_map]
      let D0 : DistributedGraph s (Fin n) := fun j ↦ graphDiff (D j) J_acc
      have hD0_union : D0.unionGraph = graphDiff D.unionGraph J_acc := unionGraph_graphDiff D J_acc
      have hD0_range : ∀ u v, D0.unionGraph.Adj u v → 1 ≤ w u v ∧ w u v < (2 : ℝ) ^ numScales := by
        intro u v huv
        rw [hD0_union] at huv
        exact hw_range u v huv.1
      have h0 := (thm_spanner_bl_weighted (n := n) (s := s) (k := k) (numScales := numScales)
        hk w hw_symm).2 D0 hD0_range
      set J0 := (algSpannerBB n s k numScales w).run D0
      have hJ0_le : J0 ≤ graphDiff D.unionGraph J_acc := by
        rw [← hD0_union]; exact h0.1.1
      have hih := tBundleSpannerBBLoop_props hk w hw_symm D hw_range t (J_acc ⊔ J0)
      set rest := (tBundleSpannerBBLoop n s k numScales w t (J_acc ⊔ J0)).run D
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases hJ0_le (fun i' ↦ ?_) i
        intro u v huv
        have hle := hih.1 i' huv
        exact ⟨hle.1, fun h ↦ hle.2 (Or.inl h)⟩
      · intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · refine Fin.cases (fun h ↦ absurd rfl h) (fun j' _ ↦ ?_) j
          rw [disjoint_iff]
          ext u v
          simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
          intro h1 h2
          exact (hih.1 j' h2).2 (Or.inr h1)
        · refine Fin.cases (fun _ ↦ ?_) (fun j' hne ↦ ?_) j
          · rw [disjoint_iff]
            ext u v
            simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
            intro h1 h2
            exact (hih.1 i' h1).2 (Or.inr h2)
          · exact hih.2.1 i' j' fun heq ↦ hne (congrArg Fin.succ heq)
      · intro i inst
        have hstep : ((tBundleSpannerBBLoop n s k numScales w (t + 1) J_acc).run D) i =
            (Fin.cons J0 rest : Fin (t + 1) → SimpleGraph (Fin n)) i := by
          simp only [tBundleSpannerBBLoop, BlackboardProtocol.run_bind,
            BlackboardProtocol.run_comap,
            BlackboardProtocol.run_map, J0, D0, rest]
        have hcard_eq : ∀ {G₁ G₂ : SimpleGraph (Fin n)} (h : G₁ = G₂) [Fintype G₁.edgeSet]
            (hM : ∀ [Fintype G₂.edgeSet], G₂.edgeFinset.card ≤ mooreEdgeCap n k),
            G₁.edgeFinset.card ≤ mooreEdgeCap n k := by
          intro G₁ G₂ h _ hM; subst h; exact hM
        refine @hcard_eq _ _ hstep inst ?_
        induction i using Fin.cases with
        | zero => intro inst'; exact @hcard_eq _ _ (by simp) inst' h0.2.2
        | succ i' => intro inst'; exact @hcard_eq _ _ (by simp) inst' (hih.2.2.1 i')
      · intro u v huv hnotAcc hnotAll i
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · have huv0 : D0.unionGraph.Adj u v := by
            rw [hD0_union]; exact ⟨huv, hnotAcc⟩
          obtain ⟨hr, hd⟩ := h0.1.2 u v huv0.reachable
          have hw_nn : ∀ x y, D0.unionGraph.Adj x y → 0 ≤ w x y := fun x y hxy ↦
            le_trans zero_le_one (hD0_range x y hxy).1
          have hdist_le : WeightedGraph.weightedDist D0.unionGraph w u v ≤ w u v := by
            let hwalk : D0.unionGraph.Walk u v := .cons huv0 .nil
            have hww : WeightedGraph.walkWeight w hwalk = w u v := by
              simp [hwalk, WeightedGraph.walkWeight_cons, WeightedGraph.walkWeight_nil]
            exact (WeightedGraph.weightedDist_le_walkWeight hw_nn hwalk).trans_eq hww
          have hk_nn : 0 ≤ 4 * (k : ℝ) - 2 := by
            have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
          exact ⟨hr, hd.trans (mul_le_mul_of_nonneg_left hdist_le hk_nn)⟩
        · have hnot0 : ¬ J0.Adj u v := hnotAll 0
          have hnotSup : ¬ (J_acc ⊔ J0).Adj u v := by
            simp [SimpleGraph.sup_adj, hnotAcc, hnot0]
          exact hih.2.2.2 u v huv hnotSup (fun r ↦ hnotAll r.succ) i'

/-- **Correctness and communication cost of `tBundleSpannerBB`** (`main.tex:308–311`):
computes `t` pairwise edge-disjoint subgraphs `J_0, …, J_{t-1}` of `D.unionGraph`, each with at
most `mooreEdgeCap n k` edges, using at most
`t * (numScales * s + (mooreEdgeCap n k + 1) * (1 + edgePairBits n))` bits (`O~(t * (s + n))` at
`k = Nat.clog 2 n + 1`), such that every unpeeled edge `(u, v)` has weighted distance at most
`(4k - 2) * w u v` in every `J_i`. -/
theorem tBundleSpannerBB_correct {n s t k numScales : ℕ} (hk : 1 ≤ k)
    (w : Fin n → Fin n → ℝ) (hw_symm : ∀ u v, w u v = w v u) :
    let P := tBundleSpannerBB n s t k numScales w
    P.depth ≤ t * (numScales * s + (mooreEdgeCap n k + 1) * (1 + edgePairBits n)) ∧
      ∀ D : DistributedGraph s (Fin n),
        (∀ u v, D.unionGraph.Adj u v → 1 ≤ w u v ∧ w u v < (2 : ℝ) ^ numScales) →
        let J := P.run D
        (∀ i : Fin t, J i ≤ D.unionGraph) ∧
        (∀ i j : Fin t, i ≠ j → Disjoint (J i) (J j)) ∧
        (∀ i : Fin t, ∀ [Fintype (J i).edgeSet], (J i).edgeFinset.card ≤ mooreEdgeCap n k) ∧
        (∀ u v : Fin n, D.unionGraph.Adj u v → (∀ i : Fin t, ¬ (J i).Adj u v) →
          ∀ i : Fin t, (J i).Reachable u v ∧
            WeightedGraph.weightedDist (J i) w u v ≤ (4 * (k : ℝ) - 2) * w u v) := by
  intro P
  refine ⟨depth_tBundleSpannerBBLoop_le n s k numScales w t ⊥, fun D hrange ↦ ?_⟩
  have h := tBundleSpannerBBLoop_props hk w hw_symm D hrange t ⊥
  refine ⟨fun i ↦ (h.1 i).trans (graphDiff_le _ _), h.2.1, h.2.2.1, fun u v huv hnot i ↦ ?_⟩
  exact h.2.2.2 u v huv (by simp) hnot i

end BlackboardBundle

/-! ### 3. `t`-Bundle Weighted Spanners in the Message-Passing Model -/

section MessagePassingBundle

/-- Extract `m` bits starting at offset `off` from a site's view `v`. -/
def sliceBits (off m : ℕ) (v : List Bool) : Fin m → Bool :=
  fun idx ↦ (v.drop off).getD idx.1 false

/-- `sliceBits` is invariant under right-appending when `off + m ≤ v.length`. -/
theorem sliceBits_append_left (off m : ℕ) (v w : List Bool) (h : off + m ≤ v.length) :
    sliceBits off m (v ++ w) = sliceBits off m v := by
  funext idx
  simp only [sliceBits, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hlt : off + idx.1 < v.length := by have := idx.2; omega
  rw [List.getElem?_append_left hlt]

/-- `sliceBits` at offset `v.length` recovers an appended `List.ofFn f` verbatim. -/
theorem sliceBits_append_exact (m : ℕ) (v : List Bool) (f : Fin m → Bool) :
    sliceBits v.length m (v ++ List.ofFn f) = f := by
  funext idx
  simp only [sliceBits, List.drop_left, List.getD_eq_getElem?_getD, List.getElem?_ofFn, idx.2,
    ↓reduceDIte, Option.getD_some]

/-- Reconstruct the union `J_0 ⊔ … ⊔ J_{peelIdx - 1}` of all previously peeled spanners stored at
fixed offsets inside a site's private message-passing view. -/
def decodePeeledUnion (n M numScales peelIdx : ℕ) (view : List Bool) : SimpleGraph (Fin n) :=
  ⨆ r : Fin peelIdx,
    decodeGraphBits n M
      (sliceBits (((r.1 + 1) * (numScales + 1) - 1) * (M * edgeSlotBits n))
        (M * edgeSlotBits n) view)

/-- One message-passing turn during peel `peelIdx`: the coordinator sends `H` (`M * edgeSlotBits n`
bits) to site `j`; site `j` reconstructs `J_acc` from its private view, updates `H` on
`graphDiff (D j) J_acc` at scale `scaleIdx`, and returns the updated spanner. -/
noncomputable def mpPeelSiteTurn (n s k M numScales peelIdx scaleIdx : ℕ)
    (w : Fin n → Fin n → ℝ) (j : Fin s) (H : SimpleGraph (Fin n)) :
    MessagePassingProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)) :=
  MessagePassingProtocol.coordSendList j (List.ofFn (encodeGraphBits n M H))
    (MessagePassingProtocol.siteSendBits j (M * edgeSlotBits n)
      (fun Gj view ↦
        let Hrec := decodeGraphBits n M (takeTailBits (M * edgeSlotBits n) view)
        let Jacc := decodePeeledUnion n M numScales peelIdx view
        encodeGraphBits n M (siteScaleStep k w scaleIdx Hrec (graphDiff Gj Jacc)))
      (fun bits ↦ .output (decodeGraphBits n M bits)))

/-- Final views after `siteSendBits`. -/
theorem finalViews_siteSendBits {s : ℕ} {X : Fin s → Type*} {Z : Type*} (i : Fin s)
    (m : ℕ) (bits : X i → List Bool → Fin m → Bool)
    (cont : (Fin m → Bool) → MessagePassingProtocol s X Z)
    (x : ∀ j, X j) (views : Fin s → List Bool) :
    (MessagePassingProtocol.siteSendBits i m bits cont).finalViews x views =
      (cont (bits (x i) (views i))).finalViews x views :=
  MessagePassingProtocol.finalViews_siteSendBits i m bits cont x views

/-- Final views after `coordSendList`. -/
theorem finalViews_coordSendList {s : ℕ} {X : Fin s → Type*} {Z : Type*} (i : Fin s)
    (msgs : List Bool) (cont : MessagePassingProtocol s X Z)
    (x : ∀ j, X j) (views : Fin s → List Bool) :
    (MessagePassingProtocol.coordSendList i msgs cont).finalViews x views =
      cont.finalViews x (fun j ↦ if j = i then views j ++ msgs else views j) :=
  MessagePassingProtocol.finalViews_coordSendList i msgs cont x views

/-- Final views after `MessagePassingProtocol.bind`. -/
theorem finalViews_bind {s : ℕ} {X : Fin s → Type*} {Z Z' : Type*}
    (p : MessagePassingProtocol s X Z) (k : Z → MessagePassingProtocol s X Z')
    (x : ∀ i, X i) (views : Fin s → List Bool) :
    (p.bind k).finalViews x views =
      (k (p.runWithViews x views)).finalViews x (p.finalViews x views) :=
  MessagePassingProtocol.finalViews_bind p k x views

/-- Coordinator broadcasts a graph `H` (`M * edgeSlotBits n` bits) to every site in `sites`. -/
noncomputable def mpBroadcastGraph {n s : ℕ} (M : ℕ) (H : SimpleGraph (Fin n)) :
    List (Fin s) → MessagePassingProtocol s (fun _ ↦ SimpleGraph (Fin n)) Unit
  | [] => .output ()
  | j :: rest =>
      MessagePassingProtocol.coordSendList j (List.ofFn (encodeGraphBits n M H))
        (mpBroadcastGraph M H rest)

/-- Depth of `mpBroadcastGraph`. -/
theorem depth_mpBroadcastGraph {n s : ℕ} (M : ℕ) (H : SimpleGraph (Fin n)) :
    ∀ (sites : List (Fin s)),
      (mpBroadcastGraph M H sites).depth = sites.length * (M * edgeSlotBits n)
  | [] => by simp [mpBroadcastGraph, MessagePassingProtocol.depth]
  | j :: rest => by
      simp only [mpBroadcastGraph, MessagePassingProtocol.depth_coordSendList, List.length_ofFn,
        List.length_cons, depth_mpBroadcastGraph M H rest]
      ring

/-- Final views after `mpBroadcastGraph`. -/
theorem finalViews_mpBroadcastGraph {n s : ℕ} (M : ℕ) (H : SimpleGraph (Fin n))
    (D : DistributedGraph s (Fin n)) :
    ∀ (sites : List (Fin s)) (_ : sites.Nodup) (views : Fin s → List Bool) (j : Fin s),
      (mpBroadcastGraph M H sites).finalViews D views j =
        if j ∈ sites then views j ++ List.ofFn (encodeGraphBits n M H) else views j
  | [], _, views, j => by simp [mpBroadcastGraph, MessagePassingProtocol.finalViews]
  | i :: rest, hnd, views, j => by
      rw [List.nodup_cons] at hnd
      simp only [mpBroadcastGraph, finalViews_coordSendList]
      rw [finalViews_mpBroadcastGraph M H D rest hnd.2]
      by_cases hji : j = i
      · subst hji
        simp [hnd.1]
      · simp [hji]

/-- Sequential schedule of message-passing site turns during peel `peelIdx`. -/
noncomputable def mpPeelSchedule (n s k M numScales peelIdx : ℕ) (w : Fin n → Fin n → ℝ) :
    List (ℕ × Fin s) → SimpleGraph (Fin n) →
    MessagePassingProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n))
  | [], H => .output H
  | (i, j) :: rest, H =>
      (mpPeelSiteTurn n s k M numScales peelIdx i w j H).bind fun H' ↦
        mpPeelSchedule n s k M numScales peelIdx w rest H'

private lemma depth_mpPeelSiteTurn_le (n s k M numScales peelIdx scaleIdx : ℕ)
    (w : Fin n → Fin n → ℝ) (j : Fin s) (H : SimpleGraph (Fin n)) :
    (mpPeelSiteTurn n s k M numScales peelIdx scaleIdx w j H).depth ≤
      2 * (M * edgeSlotBits n) := by
  simp only [mpPeelSiteTurn, MessagePassingProtocol.depth_coordSendList, List.length_ofFn]
  have hsend := MessagePassingProtocol.depth_siteSendBits_le (s := s)
    (X := fun _ ↦ SimpleGraph (Fin n)) j (M * edgeSlotBits n)
    (fun Gj view ↦
      let Hrec := decodeGraphBits n M (takeTailBits (M * edgeSlotBits n) view)
      let Jacc := decodePeeledUnion n M numScales peelIdx view
      encodeGraphBits n M (siteScaleStep k w scaleIdx Hrec (graphDiff Gj Jacc)))
    (fun bits ↦ .output (decodeGraphBits n M bits)) (d := 0) (fun _ ↦ le_rfl)
  dsimp only at hsend ⊢
  omega

private lemma depth_mpPeelSchedule_le (n s k M numScales peelIdx : ℕ) (w : Fin n → Fin n → ℝ) :
    ∀ (sched : List (ℕ × Fin s)) (H : SimpleGraph (Fin n)),
      (mpPeelSchedule n s k M numScales peelIdx w sched H).depth ≤
        sched.length * (2 * (M * edgeSlotBits n))
  | [], _ => by simp [mpPeelSchedule, MessagePassingProtocol.depth]
  | (i, j) :: rest, H => by
      simp only [mpPeelSchedule, List.length_cons]
      have h1 := MessagePassingProtocol.depth_bind_le
        (mpPeelSiteTurn n s k M numScales peelIdx i w j H)
        (fun H' ↦ mpPeelSchedule n s k M numScales peelIdx w rest H')
        (d := rest.length * (2 * (M * edgeSlotBits n)))
        (fun H' ↦ depth_mpPeelSchedule_le n s k M numScales peelIdx w rest H')
      have h2 := depth_mpPeelSiteTurn_le n s k M numScales peelIdx i w j H
      calc (mpPeelSchedule n s k M numScales peelIdx w ((i, j) :: rest) H).depth
          ≤ (mpPeelSiteTurn n s k M numScales peelIdx i w j H).depth +
              rest.length * (2 * (M * edgeSlotBits n)) := h1
        _ ≤ 2 * (M * edgeSlotBits n) + rest.length * (2 * (M * edgeSlotBits n)) :=
            Nat.add_le_add_right h2 _
        _ = (rest.length + 1) * (2 * (M * edgeSlotBits n)) := by ring

/-- View-layout invariant at the start of peel `peelIdx`: every site `j`'s view has length
`peelIdx * (numScales + 1) * (M * edgeSlotBits n)` and decodes to `J_acc`. -/
private def ValidPeelViews {n s : ℕ} (M numScales peelIdx : ℕ) (J_acc : SimpleGraph (Fin n))
    (views : Fin s → List Bool) : Prop :=
  ∀ j : Fin s,
    (views j).length = peelIdx * (numScales + 1) * (M * edgeSlotBits n) ∧
    ∀ ext : List Bool, decodePeeledUnion n M numScales peelIdx (views j ++ ext) = J_acc

private lemma runAndFinalViews_mpPeelSchedule {n s k M numScales peelIdx : ℕ} (hk : 1 ≤ k)
    (w : Fin n → Fin n → ℝ) (hM : mooreEdgeCap n k ≤ M)
    (D : DistributedGraph s (Fin n)) (J_acc : SimpleGraph (Fin n)) :
    ∀ (sched : List (ℕ × Fin s)) (H : SimpleGraph (Fin n))
      (_ : ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth) (views : Fin s → List Bool),
      (∀ j : Fin s, ∀ ext : List Bool,
        decodePeeledUnion n M numScales peelIdx (views j ++ ext) = J_acc) →
      (mpPeelSchedule n s k M numScales peelIdx w sched H).runWithViews D views =
        sched.foldl (fun acc ij ↦ siteScaleStep k w ij.1 acc (graphDiff (D ij.2) J_acc)) H ∧
      ∀ j : Fin s, ∃ suf : List Bool,
        (mpPeelSchedule n s k M numScales peelIdx w sched H).finalViews D views j =
          views j ++ suf ∧
        suf.length = (sched.countP fun ij ↦ ij.2 == j) * (M * edgeSlotBits n)
  | [], H, _, views, _ => by
      refine ⟨rfl, fun j ↦ ⟨[], by simp [mpPeelSchedule, MessagePassingProtocol.finalViews_output],
        by simp⟩⟩
  | (i, j₀) :: rest, H, hH, views, hdec => by
      classical
      have hturn_run :
          (mpPeelSiteTurn n s k M numScales peelIdx i w j₀ H).runWithViews D views =
            siteScaleStep k w i H (graphDiff (D j₀) J_acc) := by
        simp only [mpPeelSiteTurn, MessagePassingProtocol.runWithViews_coordSendList,
          MessagePassingProtocol.runWithViews_siteSendBits,
          MessagePassingProtocol.runWithViews_output,
          ↓reduceIte, takeTailBits_append_ofFn, hdec j₀]
        have hcardH : H.edgeFinset.card ≤ M :=
          (card_edgeFinset_le_mooreEdgeCap hk H hH).trans hM
        rw [decodeGraphBits_encodeGraphBits n M H hcardH]
        have hHg' := egirth_siteScaleStep_ge w i H (graphDiff (D j₀) J_acc) hH
        have hcardH' :
            (siteScaleStep k w i H (graphDiff (D j₀) J_acc)).edgeFinset.card ≤ M :=
          (card_edgeFinset_le_mooreEdgeCap hk _ hHg').trans hM
        exact decodeGraphBits_encodeGraphBits n M _ hcardH'
      have hturn_views :
          (mpPeelSiteTurn n s k M numScales peelIdx i w j₀ H).finalViews D views =
            fun j ↦ if j = j₀ then views j ++ List.ofFn (encodeGraphBits n M H) else views j := by
        simp only [mpPeelSiteTurn, finalViews_coordSendList, finalViews_siteSendBits,
          MessagePassingProtocol.finalViews_output]
      set H' := siteScaleStep k w i H (graphDiff (D j₀) J_acc)
      set views' := fun j ↦
        if j = j₀ then views j ++ List.ofFn (encodeGraphBits n M H) else views j
      have hdec' : ∀ j : Fin s, ∀ ext : List Bool,
          decodePeeledUnion n M numScales peelIdx (views' j ++ ext) = J_acc := by
        intro j ext
        dsimp only [views']
        split_ifs
        · rw [List.append_assoc]; exact hdec j _
        · exact hdec j ext
      have hih := runAndFinalViews_mpPeelSchedule hk w hM D J_acc rest H'
        (egirth_siteScaleStep_ge w i H (graphDiff (D j₀) J_acc) hH) views' hdec'
      refine ⟨?_, fun j ↦ ?_⟩
      · simp only [mpPeelSchedule, List.foldl_cons, MessagePassingProtocol.runWithViews_bind]
        rw [hturn_run, hturn_views]
        exact hih.1
      · simp only [mpPeelSchedule, finalViews_bind]
        rw [hturn_run, hturn_views]
        obtain ⟨suf, hsuf_eq, hsuf_len⟩ := hih.2 j
        by_cases hjj : j = j₀
        · subst hjj
          refine ⟨List.ofFn (encodeGraphBits n M H) ++ suf, ?_, ?_⟩
          · rw [hsuf_eq]; simp [views', List.append_assoc]
          · rw [List.length_append, List.length_ofFn, hsuf_len, List.countP_cons]
            simp only [beq_self_eq_true, ↓reduceIte]
            ring
        · refine ⟨suf, ?_, ?_⟩
          · rw [hsuf_eq]; simp [views', hjj]
          · rw [hsuf_len, List.countP_cons]
            have hne : (j₀ == j) = false := beq_false_of_ne (Ne.symm hjj)
            simp [hne]

private lemma countP_spannerSchedule (numScales s : ℕ) (j : Fin s) :
    ((spannerSchedule numScales s).countP fun ij ↦ ij.2 == j) = numScales :=
  countP_spannerSchedule_site numScales s j

/-- Sequential peeling loop constructing `t` pairwise edge-disjoint weighted `(4k - 2)`-spanners
in the coordinator message-passing model (`main.tex:308–311`). -/
noncomputable def tBundleSpannerMPLoop (n s k numScales : ℕ) (w : Fin n → Fin n → ℝ) :
    (t : ℕ) → (peelIdx : ℕ) →
    MessagePassingProtocol s (fun _ ↦ SimpleGraph (Fin n)) (Fin t → SimpleGraph (Fin n))
  | 0, _ => .output Fin.elim0
  | t + 1, peelIdx =>
      (mpPeelSchedule n s k (mooreEdgeCap n k) numScales peelIdx w
        (spannerSchedule numScales s) ⊥).bind fun J0 ↦
        (mpBroadcastGraph (mooreEdgeCap n k) J0 (List.finRange s)).bind fun _ ↦
          (tBundleSpannerMPLoop n s k numScales w t (peelIdx + 1)).map
            (fun rest : Fin t → SimpleGraph (Fin n) ↦
              (Fin.cons J0 rest : Fin (t + 1) → SimpleGraph (Fin n)))

/-- Worst-case bit depth of `tBundleSpannerMPLoop`. -/
theorem depth_tBundleSpannerMPLoop_le (n s k numScales : ℕ) (w : Fin n → Fin n → ℝ) :
    ∀ (t peelIdx : ℕ),
      (tBundleSpannerMPLoop n s k numScales w t peelIdx).depth ≤
        t * ((2 * numScales + 1) * s * (mooreEdgeCap n k * edgeSlotBits n))
  | 0, _ => by simp [tBundleSpannerMPLoop, MessagePassingProtocol.depth]
  | t + 1, peelIdx => by
      simp only [tBundleSpannerMPLoop]
      have hsched := depth_mpPeelSchedule_le n s k (mooreEdgeCap n k) numScales peelIdx w
        (spannerSchedule numScales s) ⊥
      rw [length_spannerSchedule] at hsched
      have h1 := MessagePassingProtocol.depth_bind_le
        (mpPeelSchedule n s k (mooreEdgeCap n k) numScales peelIdx w
          (spannerSchedule numScales s) ⊥)
        (fun J0 ↦ (mpBroadcastGraph (mooreEdgeCap n k) J0 (List.finRange s)).bind fun _ ↦
          (tBundleSpannerMPLoop n s k numScales w t (peelIdx + 1)).map
            (fun rest : Fin t → SimpleGraph (Fin n) ↦
              (Fin.cons J0 rest : Fin (t + 1) → SimpleGraph (Fin n))))
        (d := s * (mooreEdgeCap n k * edgeSlotBits n) +
          t * ((2 * numScales + 1) * s * (mooreEdgeCap n k * edgeSlotBits n)))
        (fun J0 ↦ by
          have hb := MessagePassingProtocol.depth_bind_le
            (mpBroadcastGraph (mooreEdgeCap n k) J0 (List.finRange s))
            (fun _ ↦ (tBundleSpannerMPLoop n s k numScales w t (peelIdx + 1)).map
              (fun rest : Fin t → SimpleGraph (Fin n) ↦
                (Fin.cons J0 rest : Fin (t + 1) → SimpleGraph (Fin n))))
            (d := t * ((2 * numScales + 1) * s * (mooreEdgeCap n k * edgeSlotBits n)))
            (fun _ ↦ (MessagePassingProtocol.depth_map_le
              (fun rest : Fin t → SimpleGraph (Fin n) ↦
                (Fin.cons J0 rest : Fin (t + 1) → SimpleGraph (Fin n)))
              (tBundleSpannerMPLoop n s k numScales w t (peelIdx + 1))).trans
              (depth_tBundleSpannerMPLoop_le n s k numScales w t (peelIdx + 1)))
          rw [depth_mpBroadcastGraph, List.length_finRange] at hb
          exact hb)
      have hmul : (t + 1) * ((2 * numScales + 1) * s * (mooreEdgeCap n k * edgeSlotBits n)) =
          numScales * s * (2 * (mooreEdgeCap n k * edgeSlotBits n)) +
            (s * (mooreEdgeCap n k * edgeSlotBits n) +
              t * ((2 * numScales + 1) * s * (mooreEdgeCap n k * edgeSlotBits n))) := by ring
      omega

private lemma tBundleSpannerMPLoop_props {n s k numScales : ℕ} (hk : 1 ≤ k)
    (w : Fin n → Fin n → ℝ) (hw_symm : ∀ u v, w u v = w v u) (D : DistributedGraph s (Fin n))
    (hw_range : ∀ u v, D.unionGraph.Adj u v → 1 ≤ w u v ∧ w u v < (2 : ℝ) ^ numScales) :
    ∀ (t peelIdx : ℕ) (J_acc : SimpleGraph (Fin n)) (views : Fin s → List Bool),
      ValidPeelViews (mooreEdgeCap n k) numScales peelIdx J_acc views →
      let J := (tBundleSpannerMPLoop n s k numScales w t peelIdx).runWithViews D views
      (∀ i : Fin t, J i ≤ graphDiff D.unionGraph J_acc) ∧
      (∀ i j : Fin t, i ≠ j → Disjoint (J i) (J j)) ∧
      (∀ i : Fin t, ∀ [Fintype (J i).edgeSet], (J i).edgeFinset.card ≤ mooreEdgeCap n k) ∧
      (∀ u v : Fin n, D.unionGraph.Adj u v → ¬ J_acc.Adj u v →
        (∀ i : Fin t, ¬ (J i).Adj u v) →
        ∀ i : Fin t, (J i).Reachable u v ∧
          WeightedGraph.weightedDist (J i) w u v ≤ (4 * (k : ℝ) - 2) * w u v)
  | 0, _, _, _, _ => by
      simp only [tBundleSpannerMPLoop, MessagePassingProtocol.runWithViews_output]
      exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ _ _ _ _ i ↦ i.elim0⟩
  | t + 1, peelIdx, J_acc, views, hvalid => by
      classical
      simp only [tBundleSpannerMPLoop, MessagePassingProtocol.runWithViews_bind]
      have hsched := runAndFinalViews_mpPeelSchedule hk w le_rfl D J_acc
        (spannerSchedule numScales s) ⊥ (by simp) views (fun j ↦ (hvalid j).2)
      let D0 : DistributedGraph s (Fin n) := fun j ↦ graphDiff (D j) J_acc
      have hD0_union : D0.unionGraph = graphDiff D.unionGraph J_acc := unionGraph_graphDiff D J_acc
      have hD0_range : ∀ u v, D0.unionGraph.Adj u v → 1 ≤ w u v ∧ w u v < (2 : ℝ) ^ numScales := by
        intro u v huv; rw [hD0_union] at huv; exact hw_range u v huv.1
      set J0 := (mpPeelSchedule n s k (mooreEdgeCap n k) numScales peelIdx w
        (spannerSchedule numScales s) ⊥).runWithViews D views
      have hJ0_eq : J0 = algSpannerOutput k numScales w D0 := by
        rw [hsched.1]
        exact foldl_spannerSchedule_bot w D0
      have h0 := algSpannerOutput_correct hk w hw_symm D0 hD0_range
      rw [← hJ0_eq] at h0
      have hJ0_le : J0 ≤ graphDiff D.unionGraph J_acc := by rw [← hD0_union]; exact h0.1.1
      set views1 := (mpPeelSchedule n s k (mooreEdgeCap n k) numScales peelIdx w
        (spannerSchedule numScales s) ⊥).finalViews D views
      set views2 := (mpBroadcastGraph (mooreEdgeCap n k) J0 (List.finRange s)).finalViews D views1
      have hvalid2 : ValidPeelViews (mooreEdgeCap n k) numScales (peelIdx + 1) (J_acc ⊔ J0)
          views2 := by
        intro j
        obtain ⟨suf, hsuf_eq, hsuf_len⟩ := hsched.2 j
        rw [countP_spannerSchedule] at hsuf_len
        have hv2 : views2 j = views j ++ suf ++
            List.ofFn (encodeGraphBits n (mooreEdgeCap n k) J0) := by
          dsimp only [views2]
          rw [finalViews_mpBroadcastGraph _ _ _ _ (List.nodup_finRange s)]
          simp only [List.mem_finRange, ↓reduceIte, hsuf_eq]
        have hlen1 : (views j ++ suf).length =
            ((peelIdx + 1) * (numScales + 1) - 1) * (mooreEdgeCap n k * edgeSlotBits n) := by
          rw [List.length_append, (hvalid j).1, hsuf_len]
          have hsub : (peelIdx + 1) * (numScales + 1) - 1 =
            peelIdx * (numScales + 1) + numScales := by
            have : (peelIdx + 1) * (numScales + 1) = peelIdx * (numScales + 1) + numScales + 1 := by
              ring
            omega
          rw [hsub]; ring
        refine ⟨?_, fun ext ↦ ?_⟩
        · rw [hv2, List.length_append, hlen1, List.length_ofFn]
          have hsub : (peelIdx + 1) * (numScales + 1) - 1 + 1 =
              (peelIdx + 1) * (numScales + 1) := by
            have : 1 ≤ (peelIdx + 1) * (numScales + 1) :=
              Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
            omega
          calc ((peelIdx + 1) * (numScales + 1) - 1) * (mooreEdgeCap n k * edgeSlotBits n) +
                mooreEdgeCap n k * edgeSlotBits n
              = (((peelIdx + 1) * (numScales + 1) - 1) + 1) *
                  (mooreEdgeCap n k * edgeSlotBits n) := by ring
            _ = (peelIdx + 1) * (numScales + 1) * (mooreEdgeCap n k * edgeSlotBits n) := by
                  rw [hsub]
        · unfold decodePeeledUnion
          have hiSup_succ : ∀ (f : Fin (peelIdx + 1) → SimpleGraph (Fin n)),
              (⨆ r : Fin (peelIdx + 1), f r) =
                (⨆ r : Fin peelIdx, f r.castSucc) ⊔ f (Fin.last peelIdx) := by
            intro f
            refine le_antisymm ?_ ?_
            · refine iSup_le fun r ↦ Fin.lastCases le_sup_right
                (fun r' ↦ (le_iSup (fun x : Fin peelIdx ↦ f x.castSucc) r').trans le_sup_left) r
            · refine sup_le (iSup_le fun r ↦ le_iSup f r.castSucc) (le_iSup f (Fin.last peelIdx))
          rw [hiSup_succ]
          have hlast :
              decodeGraphBits n (mooreEdgeCap n k)
                (sliceBits (((peelIdx + 1) * (numScales + 1) - 1) *
                  (mooreEdgeCap n k * edgeSlotBits n))
                  (mooreEdgeCap n k * edgeSlotBits n) (views2 j ++ ext)) = J0 := by
            rw [hv2, ← hlen1, sliceBits_append_left]
            · rw [sliceBits_append_exact,
                decodeGraphBits_encodeGraphBits n (mooreEdgeCap n k) J0 h0.2.2]
            · simp [List.length_append, List.length_ofFn]; omega
          have hprev :
              (⨆ r : Fin peelIdx,
                decodeGraphBits n (mooreEdgeCap n k)
                  (sliceBits (((r.castSucc.1 + 1) * (numScales + 1) - 1) *
                    (mooreEdgeCap n k * edgeSlotBits n))
                    (mooreEdgeCap n k * edgeSlotBits n) (views2 j ++ ext))) = J_acc := by
            have hrew : views2 j ++ ext =
                views j ++ (suf ++ List.ofFn (encodeGraphBits n (mooreEdgeCap n k) J0) ++ ext) := by
              rw [hv2]; simp [List.append_assoc]
            rw [hrew]
            exact (hvalid j).2 _
          simp only [Fin.val_last]
          rw [hprev, hlast]
      have hih := tBundleSpannerMPLoop_props hk w hw_symm D hw_range t (peelIdx + 1)
        (J_acc ⊔ J0) views2 hvalid2
      set rest := (tBundleSpannerMPLoop n s k numScales w t (peelIdx + 1)).runWithViews D views2
      have hrun_map_eq :
          ((tBundleSpannerMPLoop n s k numScales w t (peelIdx + 1)).map
            (fun rest : Fin t → SimpleGraph (Fin n) ↦
              (Fin.cons J0 rest : Fin (t + 1) → SimpleGraph (Fin n)))).runWithViews D views2 =
            (Fin.cons J0 rest : Fin (t + 1) → SimpleGraph (Fin n)) := by
        rw [MessagePassingProtocol.runWithViews_map]
      rw [hrun_map_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases hJ0_le (fun i' ↦ ?_) i
        intro u v huv
        have hle := hih.1 i' huv
        exact ⟨hle.1, fun h ↦ hle.2 (Or.inl h)⟩
      · intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · refine Fin.cases (fun h ↦ absurd rfl h) (fun j' _ ↦ ?_) j
          rw [disjoint_iff]; ext u v
          simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
          intro h1 h2; exact (hih.1 j' h2).2 (Or.inr h1)
        · refine Fin.cases (fun _ ↦ ?_) (fun j' hne ↦ ?_) j
          · rw [disjoint_iff]; ext u v
            simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
            intro h1 h2; exact (hih.1 i' h1).2 (Or.inr h2)
          · exact hih.2.1 i' j' fun heq ↦ hne (congrArg Fin.succ heq)
      · intro i inst
        have hstep : ((tBundleSpannerMPLoop n s k numScales w (t + 1) peelIdx).runWithViews D
            views) i = (Fin.cons J0 rest : Fin (t + 1) → SimpleGraph (Fin n)) i := by
          simp only [tBundleSpannerMPLoop, MessagePassingProtocol.runWithViews_bind]
          change ((tBundleSpannerMPLoop n s k numScales w t (peelIdx + 1)).map
            (fun r : Fin t → SimpleGraph (Fin n) ↦
              (Fin.cons J0 r : Fin (t + 1) → SimpleGraph (Fin n)))).runWithViews D views2 i = _
          rw [hrun_map_eq]
        have hcard_eq : ∀ {G₁ G₂ : SimpleGraph (Fin n)} (h : G₁ = G₂) [Fintype G₁.edgeSet]
            (hM : ∀ [Fintype G₂.edgeSet], G₂.edgeFinset.card ≤ mooreEdgeCap n k),
            G₁.edgeFinset.card ≤ mooreEdgeCap n k := by
          intro G₁ G₂ h _ hM; subst h; exact hM
        refine @hcard_eq _ _ hstep inst ?_
        induction i using Fin.cases with
        | zero => intro inst'; exact @hcard_eq _ _ (by simp) inst' h0.2.2
        | succ i' => intro inst'; exact @hcard_eq _ _ (by simp) inst' (hih.2.2.1 i')
      · intro u v huv hnotAcc hnotAll i
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · have huv0 : D0.unionGraph.Adj u v := by rw [hD0_union]; exact ⟨huv, hnotAcc⟩
          obtain ⟨hr, hd⟩ := h0.1.2 u v huv0.reachable
          have hw_nn : ∀ x y, D0.unionGraph.Adj x y → 0 ≤ w x y := fun x y hxy ↦
            le_trans zero_le_one (hD0_range x y hxy).1
          have hdist_le : WeightedGraph.weightedDist D0.unionGraph w u v ≤ w u v := by
            let hwalk : D0.unionGraph.Walk u v := .cons huv0 .nil
            have hww : WeightedGraph.walkWeight w hwalk = w u v := by
              simp [hwalk, WeightedGraph.walkWeight_cons, WeightedGraph.walkWeight_nil]
            exact (WeightedGraph.weightedDist_le_walkWeight hw_nn hwalk).trans_eq hww
          have hk_nn : 0 ≤ 4 * (k : ℝ) - 2 := by
            have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
          exact ⟨hr, hd.trans (mul_le_mul_of_nonneg_left hdist_le hk_nn)⟩
        · have hnot0 : ¬ J0.Adj u v := hnotAll 0
          have hnotSup : ¬ (J_acc ⊔ J0).Adj u v := by
            simp [SimpleGraph.sup_adj, hnotAcc, hnot0]
          exact hih.2.2.2 u v huv hnotSup (fun r ↦ hnotAll r.succ) i'

/-- **`t`-bundle weighted spanner protocol in the coordinator message-passing model**
(`main.tex:308–311`). -/
noncomputable def tBundleSpannerMP (n s t k numScales : ℕ) (w : Fin n → Fin n → ℝ) :
    MessagePassingProtocol s (fun _ ↦ SimpleGraph (Fin n)) (Fin t → SimpleGraph (Fin n)) :=
  tBundleSpannerMPLoop n s k numScales w t 0

/-- **Correctness and communication cost of `tBundleSpannerMP`** (`main.tex:308–311`):
computes `t` pairwise edge-disjoint subgraphs `J_0, …, J_{t-1}` of `D.unionGraph`, each with at
most `mooreEdgeCap n k` edges, using at most
`t * ((2 * numScales + 1) * s * (mooreEdgeCap n k * edgeSlotBits n))` bits (`O~(t * s * n)` at
`k = Nat.clog 2 n + 1`), such that every unpeeled edge `(u, v)` has weighted distance at most
`(4k - 2) * w u v` in every `J_i`. -/
theorem tBundleSpannerMP_correct {n s t k numScales : ℕ} (hk : 1 ≤ k)
    (w : Fin n → Fin n → ℝ) (hw_symm : ∀ u v, w u v = w v u) :
    let P := tBundleSpannerMP n s t k numScales w
    P.depth ≤ t * ((2 * numScales + 1) * s * (mooreEdgeCap n k * edgeSlotBits n)) ∧
      ∀ D : DistributedGraph s (Fin n),
        (∀ u v, D.unionGraph.Adj u v → 1 ≤ w u v ∧ w u v < (2 : ℝ) ^ numScales) →
        let J := P.run D
        (∀ i : Fin t, J i ≤ D.unionGraph) ∧
        (∀ i j : Fin t, i ≠ j → Disjoint (J i) (J j)) ∧
        (∀ i : Fin t, ∀ [Fintype (J i).edgeSet], (J i).edgeFinset.card ≤ mooreEdgeCap n k) ∧
        (∀ u v : Fin n, D.unionGraph.Adj u v → (∀ i : Fin t, ¬ (J i).Adj u v) →
          ∀ i : Fin t, (J i).Reachable u v ∧
            WeightedGraph.weightedDist (J i) w u v ≤ (4 * (k : ℝ) - 2) * w u v) := by
  intro P
  refine ⟨depth_tBundleSpannerMPLoop_le n s k numScales w t 0, fun D hrange ↦ ?_⟩
  have hvalid0 : ValidPeelViews (n := n) (mooreEdgeCap n k) numScales 0 ⊥
      (fun _ : Fin s ↦ []) := by
    intro j
    refine ⟨by simp, fun ext ↦ ?_⟩
    simp [decodePeeledUnion]
  have h := tBundleSpannerMPLoop_props hk w hw_symm D hrange t 0 ⊥ (fun _ ↦ []) hvalid0
  refine ⟨fun i ↦ (h.1 i).trans (graphDiff_le _ _), h.2.1, h.2.2.1, fun u v huv hnot i ↦ ?_⟩
  exact h.2.2.2 u v huv (by simp) hnot i

end MessagePassingBundle

/-! ### 4. Series and Parallel Effective Resistance Bounds (`eq:serial`–`eq:resistance1`) -/

section EffectiveResistanceBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single-edge weighted graph with weight `w ≥ 0` on `{u, v}` (zero if `u = v`). -/
def singleEdgeGraph (u v : V) (w : ℝ) (hw : 0 ≤ w) : WeightedGraph V where
  weight a b := if s(a, b) = s(u, v) ∧ a ≠ b then w else 0
  weight_nonneg a b := by split_ifs <;> linarith
  weight_symm a b := by simp [Sym2.eq_swap, ne_comm]
  weight_self a := by simp

omit [Fintype V] in
/-- Weight formula for `singleEdgeGraph`. -/
theorem singleEdgeGraph_weight (u v : V) (w : ℝ) (hw : 0 ≤ w) (a b : V) :
    (singleEdgeGraph u v w hw).weight a b = if s(a, b) = s(u, v) ∧ a ≠ b then w else 0 := by rfl

/-- Quadratic form of the single-edge Laplacian `L^e` on `{u, v}` equals `w * (x u - x v)^2`. -/
theorem dotProduct_combLaplacian_singleEdgeGraph {u v : V} (huv : u ≠ v)
    (w : ℝ) (hw : 0 ≤ w) (x : V → ℝ) :
    x ⬝ᵥ ((singleEdgeGraph u v w hw).combLaplacian *ᵥ x) = w * (x u - x v) ^ 2 := by
  rw [WeightedGraph.dotProduct_combLaplacian_mulVec]
  have hinner : ∀ a : V,
      ∑ b : V, (singleEdgeGraph u v w hw).weight a b * (x a - x b) ^ 2 =
        (if a = u then w * (x u - x v) ^ 2 else 0) +
        (if a = v then w * (x v - x u) ^ 2 else 0) := by
    intro a
    by_cases hau : a = u
    · subst hau
      simp only [↓reduceIte, huv, add_zero]
      rw [Finset.sum_eq_single v]
      · simp [singleEdgeGraph, huv]
      · intro b _ hbv
        have hnot : ¬ (s(a, b) = s(a, v) ∧ a ≠ b) := fun ⟨he, _⟩ ↦ by
          rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hbv rfl
          · exact huv rfl
        simp only [singleEdgeGraph, hnot, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ v) h
    · by_cases hav : a = v
      · subst hav
        simp only [hau, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single u]
        · simp [singleEdgeGraph, Ne.symm huv]
        · intro b _ hbu
          have hnot : ¬ (s(a, b) = s(u, a) ∧ a ≠ b) := fun ⟨he, _⟩ ↦ by
            rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact huv rfl
            · exact hbu rfl
          simp only [singleEdgeGraph, hnot, ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ u) h
      · simp only [hau, hav, ↓reduceIte, add_zero]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hnot : ¬ (s(a, b) = s(u, v) ∧ a ≠ b) := fun ⟨he, _⟩ ↦ by
          rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hau rfl
          · exact hav rfl
        simp only [singleEdgeGraph, hnot, ↓reduceIte, zero_mul]
  simp_rw [hinner]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Restriction of a weighted graph `G` to the edges of a simple graph `H`. -/
noncomputable def restrictGraph (G : WeightedGraph V) (H : SimpleGraph V) : WeightedGraph V where
  weight a b := by
    classical
    exact if H.Adj a b then G.weight a b else 0
  weight_nonneg a b := by
    classical
    split_ifs
    · exact G.weight_nonneg a b
    · exact le_rfl
  weight_symm a b := by
    classical
    simp only [H.adj_comm, G.weight_symm]
  weight_self a := by
    classical
    simp

omit [Fintype V] [DecidableEq V] in
/-- Weight of `restrictGraph G H` at `(a, b)`. -/
theorem restrictGraph_weight (G : WeightedGraph V) (H : SimpleGraph V) (a b : V) :
    (restrictGraph G H).weight a b =
      @ite _ (H.Adj a b) (Classical.propDecidable _) (G.weight a b) 0 := by rfl

omit [Fintype V] [DecidableEq V] in
/-- Weight of `restrictGraph G H` is pointwise bounded by `G.weight`. -/
theorem restrictGraph_weight_le (G : WeightedGraph V) (H : SimpleGraph V) (a b : V) :
    (restrictGraph G H).weight a b ≤ G.weight a b := by
  classical
  rw [restrictGraph_weight]
  split_ifs
  · exact le_rfl
  · exact G.weight_nonneg a b

omit [Fintype V] [DecidableEq V] in
/-- Every walk of nonnegative edge weights can be pruned to a simple path of no greater weight. -/
theorem exists_path_walkWeight_le {H : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ x y, H.Adj x y → 0 ≤ w x y) :
    ∀ {u v : V} (p : H.Walk u v),
      ∃ q : H.Walk u v, q.IsPath ∧ WeightedGraph.walkWeight w q ≤ WeightedGraph.walkWeight w p
  | _, _, .nil => ⟨.nil, .nil, le_rfl⟩
  | u, _, .cons (v := c) hadj rest => by
      classical
      obtain ⟨q, hq_path, hq_le⟩ := exists_path_walkWeight_le hw rest
      by_cases hu : u ∈ q.support
      · refine ⟨q.dropUntil u hu, hq_path.dropUntil hu, ?_⟩
        have hsplit := WeightedGraph.walkWeight_append w (q.takeUntil u hu) (q.dropUntil u hu)
        rw [Walk.take_spec q hu] at hsplit
        have hnn1 := WeightedGraph.walkWeight_nonneg hw (q.takeUntil u hu)
        have hnn2 := hw u c hadj
        simp only [WeightedGraph.walkWeight_cons]
        linarith
      · refine ⟨.cons hadj q, hq_path.cons hu, ?_⟩
        simp only [WeightedGraph.walkWeight_cons]
        linarith

/-- Sum of edge energies `W(a, b) * (x a - x b)^2` along a walk `p`. -/
private def walkEnergy {H : SimpleGraph V} (G : WeightedGraph V) (x : V → ℝ) :
    ∀ {u v : V}, H.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := c) _ q => G.weight u c * (x u - x c) ^ 2 + walkEnergy G x q

omit [Fintype V] [DecidableEq V] in
private lemma walkEnergy_nonneg {H : SimpleGraph V} (G : WeightedGraph V) (x : V → ℝ) :
    ∀ {u v : V} (p : H.Walk u v), 0 ≤ walkEnergy G x p
  | _, _, .nil => le_rfl
  | u, _, .cons (v := c) _ q =>
      add_nonneg (mul_nonneg (G.weight_nonneg u c) (sq_nonneg _)) (walkEnergy_nonneg G x q)

omit [Fintype V] [DecidableEq V] in
/-- **Series Cauchy–Schwarz inequality along a walk** (`eq:serial`, `main.tex:606`):
`(x u - x v)^2 ≤ (∑_{e ∈ p} 1 / W(e)) * (∑_{e ∈ p} W(e) (Δ_e x)^2)`. -/
private lemma sq_sub_le_walkWeight_inv_mul_walkEnergy {H : SimpleGraph V} (G : WeightedGraph V)
    (hpos : ∀ a b, H.Adj a b → 0 < G.weight a b) (x : V → ℝ) :
    ∀ {u v : V} (p : H.Walk u v),
      (x u - x v) ^ 2 ≤
        WeightedGraph.walkWeight (fun a b ↦ (G.weight a b)⁻¹) p * walkEnergy G x p
  | u, _, .nil => by simp [WeightedGraph.walkWeight_nil, walkEnergy]
  | u, v, .cons (v := c) hadj q => by
      have ih := sq_sub_le_walkWeight_inv_mul_walkEnergy G hpos x q
      simp only [WeightedGraph.walkWeight_cons, walkEnergy]
      set W₁ := G.weight u c
      have hW₁ : 0 < W₁ := hpos u c hadj
      set a := W₁⁻¹
      have ha : 0 < a := inv_pos.mpr hW₁
      set b := WeightedGraph.walkWeight (fun r s ↦ (G.weight r s)⁻¹) q
      have hb : 0 ≤ b := WeightedGraph.walkWeight_nonneg
        (fun r s hrs ↦ inv_nonneg.mpr (hpos r s hrs).le) q
      set Δ₁ := x u - x c
      set Δ₂ := x c - x v
      set E₁ := W₁ * Δ₁ ^ 2
      set E₂ := walkEnergy G x q
      have hE₁_eq : a * E₁ = Δ₁ ^ 2 := by
        dsimp only [a, E₁]; field_simp [hW₁.ne']
      have hE₂ : 0 ≤ E₂ := walkEnergy_nonneg G x q
      have hsum : x u - x v = Δ₁ + Δ₂ := by dsimp only [Δ₁, Δ₂]; ring
      rw [hsum]
      by_cases hb0 : b = 0
      · rw [hb0, add_zero]
        have hΔ₂0 : Δ₂ = 0 := by
          rw [hb0, zero_mul] at ih
          exact sq_eq_zero_iff.mp (le_antisymm ih (sq_nonneg Δ₂))
        rw [hΔ₂0, add_zero]
        have : a * (E₁ + E₂) = Δ₁ ^ 2 + a * E₂ := by rw [mul_add, hE₁_eq]
        nlinarith [mul_nonneg ha.le hE₂]
      · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have hE₁_div : E₁ = Δ₁ ^ 2 / a := by
          rw [eq_div_iff ha.ne']; linarith [hE₁_eq]
        have hE₂_ge : Δ₂ ^ 2 / b ≤ E₂ := (div_le_iff₀ hb_pos).mpr (by linarith)
        have hstep : (Δ₁ + Δ₂) ^ 2 ≤ (a + b) * (Δ₁ ^ 2 / a + Δ₂ ^ 2 / b) := by
          have hdiff : (a + b) * (Δ₁ ^ 2 / a + Δ₂ ^ 2 / b) - (Δ₁ + Δ₂) ^ 2 =
              (b * Δ₁ - a * Δ₂) ^ 2 / (a * b) := by
            field_simp [ha.ne', hb_pos.ne']
            ring
          have hnn : 0 ≤ (b * Δ₁ - a * Δ₂) ^ 2 / (a * b) :=
            div_nonneg (sq_nonneg _) (mul_pos ha hb_pos).le
          linarith
        have hmono : (a + b) * (Δ₁ ^ 2 / a + Δ₂ ^ 2 / b) ≤ (a + b) * (E₁ + E₂) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          linarith
        exact hstep.trans hmono

/-- For any edge-simple walk `p` in `H`, `walkEnergy G x p` is bounded by the Dirichlet energy
`xᵀ L_{restrictGraph G H} x`. -/
private lemma walkEnergy_le_quad_restrictGraph {H : SimpleGraph V} (G : WeightedGraph V)
    (x : V → ℝ) {u v : V} (p : H.Walk u v) (hnodup : p.edges.Nodup) :
    walkEnergy G x p ≤ x ⬝ᵥ ((restrictGraph G H).combLaplacian *ᵥ x) := by
  classical
  -- Map each undirected edge `e = s(a, b)` to its nonnegative energy `W(a, b) * (x a - x b)^2`.
  let edgeE : Sym2 V → ℝ := Sym2.lift ⟨fun a b ↦ G.weight a b * (x a - x b) ^ 2, fun a b ↦ by
    dsimp only; rw [G.weight_symm a b]; ring⟩
  have hedgeE_mk : ∀ a b : V, edgeE s(a, b) = G.weight a b * (x a - x b) ^ 2 := fun _ _ ↦ rfl
  have hedgeE_nn : ∀ e : Sym2 V, 0 ≤ edgeE e := fun e ↦ by
    induction e using Sym2.ind with
    | _ a b => exact mul_nonneg (G.weight_nonneg a b) (sq_nonneg _)
  have hwalk_eq : ∀ {a b : V} (q : H.Walk a b), walkEnergy G x q = (q.edges.map edgeE).sum := by
    intro a b q
    induction q with
    | nil => simp [walkEnergy]
    | cons _ rest ih => simp [walkEnergy, ih, hedgeE_mk]
  have hlist_eq_finset : (p.edges.map edgeE).sum = ∑ e ∈ p.edges.toFinset, edgeE e := by
    rw [← List.sum_toFinset _ hnodup]
  have hsub : p.edges.toFinset ⊆ H.edgeFinset := by
    intro e he
    rw [List.mem_toFinset] at he
    rw [SimpleGraph.mem_edgeFinset]
    exact p.edges_subset_edgeSet he
  have hquad_eq : x ⬝ᵥ ((restrictGraph G H).combLaplacian *ᵥ x) =
      ∑ e ∈ H.edgeFinset, edgeE e := by
    rw [WeightedGraph.dotProduct_combLaplacian_mulVec]
    have h2 : ∑ a : V, ∑ b : V, (restrictGraph G H).weight a b * (x a - x b) ^ 2 =
        2 * ∑ e ∈ H.edgeFinset, edgeE e := by
      have hsum_pairs :
          ∑ a : V, ∑ b : V, (restrictGraph G H).weight a b * (x a - x b) ^ 2 =
            ∑ p ∈ Finset.univ.filter (fun ab : V × V ↦ H.Adj ab.1 ab.2),
              edgeE s(p.1, p.2) := by
        rw [← Finset.sum_product']
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ab _ ↦ ?_
        rw [restrictGraph_weight, hedgeE_mk]
        split_ifs <;> simp
      rw [hsum_pairs]
      -- Each edge `s(a, b) ∈ H.edgeFinset` has exactly 2 ordered pairs `(a, b)` and `(b, a)`.
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun ab : V × V ↦ H.Adj ab.1 ab.2))
        (t := H.edgeFinset) (g := fun ab : V × V ↦ s(ab.1, ab.2))
        (f := fun ab : V × V ↦ edgeE s(ab.1, ab.2))
        (fun ab hab ↦ by
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact (Finset.mem_filter.mp hab).2)
      rw [← hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : H.Adj a b := SimpleGraph.mem_edgeFinset.mp he
        have hne : a ≠ b := H.ne_of_adj hadj
        have hset :
            (Finset.univ.filter (fun ab : V × V ↦ H.Adj ab.1 ab.2)).filter
              (fun ab ↦ s(ab.1, ab.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨c, d⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨hadj, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨hadj.symm, Or.inr ⟨rfl, rfl⟩⟩
        rw [hset, Finset.sum_pair (by intro h; exact hne (Prod.mk.inj h).1)]
        simp [Sym2.eq_swap, two_mul]
    rw [h2]; ring
  rw [hwalk_eq p, hlist_eq_finset, hquad_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ hedgeE_nn e

/-- **Series conductance bound along a weighted spanner subgraph** (`eq:serial`, `main.tex:606`):
if `H ≤ G.supportGraph` contains a walk `p` from `u` to `v` (`u ≠ v`) with resistance weight
`walkWeight (fun a b ↦ (G.weight a b)⁻¹) p ≤ B` (`0 < B`), then
`B⁻¹ ≤ (restrictGraph G H).effectiveConductance u v`. -/
theorem effectiveConductance_restrictGraph_ge {G : WeightedGraph V} {H : SimpleGraph V}
    (hHG : H ≤ G.supportGraph) {u v : V} (huv : u ≠ v) {B : ℝ} (hB : 0 < B)
    (p : H.Walk u v) (hp : WeightedGraph.walkWeight (fun a b ↦ (G.weight a b)⁻¹) p ≤ B) :
    B⁻¹ ≤ (restrictGraph G H).effectiveConductance u v := by
  have hpos : ∀ a b, H.Adj a b → 0 < G.weight a b := fun a b hab ↦
    (G.supportGraph_adj a b).mp (hHG hab)
  have hinv_nn : ∀ a b, H.Adj a b → 0 ≤ (G.weight a b)⁻¹ := fun a b hab ↦
    inv_nonneg.mpr (hpos a b hab).le
  obtain ⟨q, hq_path, hq_le⟩ := exists_path_walkWeight_le hinv_nn p
  refine WeightedGraph.le_effectiveConductance_of_forall_quad (restrictGraph G H) huv
    fun x hu hv ↦ ?_
  have hcs := sq_sub_le_walkWeight_inv_mul_walkEnergy G hpos x q
  rw [hu, hv, sub_zero, one_pow] at hcs
  have henergy := walkEnergy_le_quad_restrictGraph G x q hq_path.edges_nodup
  have h1 : (1 : ℝ) ≤ B * (x ⬝ᵥ ((restrictGraph G H).combLaplacian *ᵥ x)) :=
    calc (1 : ℝ)
        ≤ WeightedGraph.walkWeight (fun a b ↦ (G.weight a b)⁻¹) q * walkEnergy G x q := hcs
      _ ≤ B * walkEnergy G x q :=
          mul_le_mul_of_nonneg_right (hq_le.trans hp) (walkEnergy_nonneg G x q)
      _ ≤ B * (x ⬝ᵥ ((restrictGraph G H).combLaplacian *ᵥ x)) :=
          mul_le_mul_of_nonneg_left henergy hB.le
  rw [inv_le_iff_one_le_mul₀' hB]
  exact h1

/-- Finite sum of weighted graphs over a `Finset`. -/
private def sumWeightedGraph {ι : Type*} (s : Finset ι) (f : ι → WeightedGraph V) :
    WeightedGraph V where
  weight a b := ∑ i ∈ s, (f i).weight a b
  weight_nonneg a b := Finset.sum_nonneg fun i _ ↦ (f i).weight_nonneg a b
  weight_symm a b := Finset.sum_congr rfl fun i _ ↦ (f i).weight_symm a b
  weight_self a := Finset.sum_eq_zero fun i _ ↦ (f i).weight_self a

omit [Fintype V] [DecidableEq V] in
private lemma sumWeightedGraph_weight {ι : Type*} (s : Finset ι)
    (f : ι → WeightedGraph V) (a b : V) :
    (sumWeightedGraph s f).weight a b = ∑ i ∈ s, (f i).weight a b := rfl

private lemma effectiveConductance_sumWeightedGraph_ge {ι : Type*}
    (s : Finset ι) (f : ι → WeightedGraph V) {u v : V} (huv : u ≠ v) :
    ∑ i ∈ s, (f i).effectiveConductance u v ≤ (sumWeightedGraph s f).effectiveConductance u v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact WeightedGraph.effectiveConductance_nonneg _ u v
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hsum_eq : sumWeightedGraph (insert i s) f = (f i).add (sumWeightedGraph s f) := by
        ext a b
        simp [sumWeightedGraph_weight, Finset.sum_insert hi]
      rw [hsum_eq]
      exact (add_le_add_right ih _).trans (WeightedGraph.effectiveConductance_add_ge _ _ huv)

/-- **Parallel effective resistance bound from a `t`-bundle resistance spanner** (`eq:resistance`,
`main.tex:616`): if `J_0, …, J_{t-1}` are `t ≥ 1` pairwise edge-disjoint subgraphs of
`G.supportGraph` and edge `(u, v)` (`u ≠ v`, `W(u, v) > 0`) has weighted resistance distance
`≤ α / W(u, v)` (`α > 0`) in every `J_i`, then
`G.effectiveConductance u v ≥ t * W(u, v) / α` and
`G.effectiveResistance u v ≤ α / (t * W(u, v))`. -/
theorem effectiveResistance_le_of_tBundle {G : WeightedGraph V} {t : ℕ} (ht : 0 < t)
    (J : Fin t → SimpleGraph V) (hJ_le : ∀ i, J i ≤ G.supportGraph)
    (hJ_disj : ∀ i j, i ≠ j → Disjoint (J i) (J j))
    {u v : V} (huv : G.supportGraph.Adj u v) {α : ℝ} (hα : 0 < α)
    (hdist : ∀ i : Fin t, (J i).Reachable u v ∧
      WeightedGraph.weightedDist (J i) (fun a b ↦ (G.weight a b)⁻¹) u v ≤
        α * (G.weight u v)⁻¹) :
    (t : ℝ) * G.weight u v / α ≤ G.effectiveConductance u v ∧
      G.effectiveResistance u v ≤ α / ((t : ℝ) * G.weight u v) := by
  have hne : u ≠ v := G.supportGraph.ne_of_adj huv
  have hWpos : 0 < G.weight u v := (G.supportGraph_adj u v).mp huv
  have hBpos : 0 < α * (G.weight u v)⁻¹ := mul_pos hα (inv_pos.mpr hWpos)
  have hcond_i : ∀ i : Fin t,
      (α * (G.weight u v)⁻¹)⁻¹ ≤ (restrictGraph G (J i)).effectiveConductance u v := by
    intro i
    have hinv_nn : ∀ a b, (J i).Adj a b → 0 ≤ (G.weight a b)⁻¹ := fun a b hab ↦
      inv_nonneg.mpr (G.weight_nonneg a b)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set B := α * (G.weight u v)⁻¹
    have hlt : WeightedGraph.weightedDist (J i) (fun a b ↦ (G.weight a b)⁻¹) u v <
        B + B ^ 2 * ε := by
      have hpos_add : 0 < B ^ 2 * ε := mul_pos (sq_pos_of_pos hBpos) hε
      linarith [(hdist i).2]
    obtain ⟨p, hp⟩ := WeightedGraph.exists_walk_walkWeight_lt hinv_nn (hdist i).1 hlt
    have hB'_pos : 0 < B + B ^ 2 * ε := by positivity
    have hc := effectiveConductance_restrictGraph_ge (hJ_le i) hne hB'_pos p hp.le
    have halg : B⁻¹ ≤ (B + B ^ 2 * ε)⁻¹ + ε := by
      have h1 : B⁻¹ - (B + B ^ 2 * ε)⁻¹ = (B ^ 2 * ε) / (B * (B + B ^ 2 * ε)) := by
        field_simp [hBpos.ne', hB'_pos.ne']
        ring
      have h2 : (B ^ 2 * ε) / (B * (B + B ^ 2 * ε)) ≤ ε := by
        rw [div_le_iff₀ (mul_pos hBpos hB'_pos)]
        have hnn : 0 ≤ B ^ 3 * ε ^ 2 := by positivity
        nlinarith
      linarith
    linarith
  have hsum_le : ∀ a b : V,
      (sumWeightedGraph Finset.univ fun i : Fin t ↦ restrictGraph G (J i)).weight a b ≤
        G.weight a b := by
    intro a b
    classical
    rw [sumWeightedGraph_weight]
    by_cases hex : ∃ i₀ : Fin t, (J i₀).Adj a b
    · obtain ⟨i₀, hi₀⟩ := hex
      rw [Finset.sum_eq_single i₀]
      · exact restrictGraph_weight_le G (J i₀) a b
      · intro j _ hji
        have hnot : ¬ (J j).Adj a b := by
          intro hj
          have hbot : (J j ⊓ J i₀).Adj a b := ⟨hj, hi₀⟩
          rw [disjoint_iff.mp (hJ_disj j i₀ hji)] at hbot
          exact hbot
        rw [restrictGraph_weight]; simp [hnot]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · push Not at hex
      have h0 : ∑ i : Fin t, (restrictGraph G (J i)).weight a b = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [restrictGraph_weight]; simp [hex i]
      rw [h0]; exact G.weight_nonneg a b
  have hcond_G : (t : ℝ) * G.weight u v / α ≤ G.effectiveConductance u v := by
    have h1 : (t : ℝ) * (α * (G.weight u v)⁻¹)⁻¹ ≤
        ∑ i : Fin t, (restrictGraph G (J i)).effectiveConductance u v := by
      calc (t : ℝ) * (α * (G.weight u v)⁻¹)⁻¹
          = ∑ _i : Fin t, (α * (G.weight u v)⁻¹)⁻¹ := by simp
        _ ≤ ∑ i : Fin t, (restrictGraph G (J i)).effectiveConductance u v :=
            Finset.sum_le_sum fun i _ ↦ hcond_i i
    have h2 := effectiveConductance_sumWeightedGraph_ge Finset.univ
      (fun i : Fin t ↦ restrictGraph G (J i)) hne
    have h3 := WeightedGraph.effectiveConductance_mono hsum_le hne
    have heq : (t : ℝ) * (α * (G.weight u v)⁻¹)⁻¹ = (t : ℝ) * G.weight u v / α := by
      field_simp [hα.ne', hWpos.ne']
    linarith
  refine ⟨hcond_G, ?_⟩
  rw [WeightedGraph.effectiveResistance_of_ne G hne]
  have htpos : (0 : ℝ) < (t : ℝ) * G.weight u v / α := by positivity
  calc (G.effectiveConductance u v)⁻¹
      ≤ ((t : ℝ) * G.weight u v / α)⁻¹ := inv_anti₀ htpos hcond_G
    _ = α / ((t : ℝ) * G.weight u v) := by field_simp [hα.ne', hWpos.ne']

/-- **Equation `eq:resistance1` (`main.tex:626`)**: for any edge `(u, v)` of `G` with `t ≥ 1`
pairwise edge-disjoint resistance-`α`-spanner paths in `G`, the weighted single-edge Laplacian
satisfies `W(u, v) • L_G^e ⪯ (α / t) • L_G`. -/
theorem singleEdge_loewner_le_of_tBundle {G : WeightedGraph V} {t : ℕ} (ht : 0 < t)
    (J : Fin t → SimpleGraph V) (hJ_le : ∀ i, J i ≤ G.supportGraph)
    (hJ_disj : ∀ i j, i ≠ j → Disjoint (J i) (J j))
    {u v : V} (huv : G.supportGraph.Adj u v) {α : ℝ} (hα : 0 < α)
    (hdist : ∀ i : Fin t, (J i).Reachable u v ∧
      WeightedGraph.weightedDist (J i) (fun a b ↦ (G.weight a b)⁻¹) u v ≤
        α * (G.weight u v)⁻¹) :
    LoewnerLe (singleEdgeGraph u v (G.weight u v) (G.weight_nonneg u v)).combLaplacian
      ((α / (t : ℝ)) • G.combLaplacian) := by
  have hne : u ≠ v := G.supportGraph.ne_of_adj huv
  have hWpos : 0 < G.weight u v := (G.supportGraph_adj u v).mp huv
  obtain ⟨hcond_G, hres_G⟩ := effectiveResistance_le_of_tBundle ht J hJ_le hJ_disj huv hα hdist
  have hcond_pos : 0 < G.effectiveConductance u v := lt_of_lt_of_le (by positivity) hcond_G
  have hsmul_herm : ((α / (t : ℝ)) • G.combLaplacian).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, G.isHermitian_combLaplacian.eq]
  refine loewnerLe_of_quad_le (WeightedGraph.isHermitian_combLaplacian _) hsmul_herm fun x ↦ ?_
  rw [dotProduct_combLaplacian_singleEdgeGraph hne, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  have hss := G.sq_sub_le_effectiveResistance_mul_quad hcond_pos x
  have hq_nn : 0 ≤ x ⬝ᵥ (G.combLaplacian *ᵥ x) := G.dotProduct_combLaplacian_mulVec_nonneg x
  calc G.weight u v * (x u - x v) ^ 2
      ≤ G.weight u v * (G.effectiveResistance u v * (x ⬝ᵥ (G.combLaplacian *ᵥ x))) :=
        mul_le_mul_of_nonneg_left hss hWpos.le
    _ ≤ G.weight u v * (α / ((t : ℝ) * G.weight u v) * (x ⬝ᵥ (G.combLaplacian *ᵥ x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hres_G hq_nn) hWpos.le
    _ = α / (t : ℝ) * (x ⬝ᵥ (G.combLaplacian *ᵥ x)) := by
        field_simp [hWpos.ne', (Nat.cast_pos.mpr ht).ne']

end EffectiveResistanceBounds

end Papers.arxiv_2302_09652
