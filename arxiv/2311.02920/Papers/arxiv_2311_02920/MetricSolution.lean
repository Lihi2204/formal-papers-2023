module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Cúth, Tomáš Raunig, "Canonical
   embedding of Lipschitz-free $p$-spaces", arXiv:2311.02920, https://arxiv.org/abs/2311.02920,
   DOI: https://doi.org/10.1007/s43037-024-00339-9. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02920.TreeReduction
public import PaperLib.Analysis.Normed.LipschitzFreeP.FiniteSubspaceEmbedding
public import PaperLib.Analysis.MetricGraph.RealTreeExtension

import PaperLib.Analysis.MetricGraph.MetricTree
import PaperLib.Analysis.MetricGraph.SharpTreeExtension
import Mathlib.Analysis.Normed.Module.Basic
import Papers.arxiv_2311_02920.TreeApplications

/-!
# Metric-Space Solution via Real-Tree Lipschitz Extension and Nets (Subsection 3.3, Theorem A)

Formalization of Subsection 3.3 (`thm:bima`, `thm:metricSolution`, `prop:nets`) and Introduction
Theorem A (`thmx:main`) of Marek Cúth and Tomáš Raunig, "Canonical embedding of Lipschitz-free
$p$-spaces", `arXiv:2311.02920v1` (`pNorm_arxiv.tex`), working over
standard Lean axioms.

## Main declarations

* `lipschitz_extension_isRealTree_pBanach`, `lipschitz_extension_isRealTree_pBanach_quantitative`:
  unconditional Lipschitz extension from subsets of real trees into `p`-Banach spaces (`thm:bima`)
  with constants `(16 : ℝ) ^ (1 / p) * 36` and the sharp constant `7 * 12 ^ (1 / p - 1)`
  (via `PaperLib.Metric.IsRealTree.exists_lipschitz_extension_pBanach_bimaConst`).
* `amenConst_weightedTree_le_bimaTreeExtensionConst`, `absAmen_one_le_bimaTreeExtensionConst`,
  `bddAbove_range_absAmen_one`, `iSup_absAmen_one_le_bimaTreeExtensionConst`,
  `isPAmenableWith_of_metricSpace`,
  `isLinearIsomorphicEmbeddingWith_inclusionLinearization_of_metricSpace` (and unconditional sharp
  `7 * 12 ^ (1 / p - 1)` refinements `..._of_bimaQuantitative`): finiteness of
  `⨆ n, absAmen p 1 n` and `p`-amenability and isomorphic linear embedding of `F_p(N)` into
  `F_p(M)` for arbitrary `1`-metric spaces `N ⊆ M` (`thm:metricSolution`, `thmx:main`).
* `isCrudelyFinitelyRepresentable_lipschitzFreeP_net_space`,
  `isCrudelyFinitelyRepresentable_lipschitzFreeP_space_net`: mutual crude finite representability
  of `F_p(N)` and `F_p(X)` for any `b`-dense subset `N` (`∀ x, Metric.infDist x N ≤ b`) of a
  real normed space `X` (`prop:nets`, generalizing the infinite-dimensional Banach space
  hypotheses of the source).
* `isPAmenableWith_one_subinterval_unitInterval_rpow`,
  `not_unitInterval_rpow_no_complementably_pAmenable`: explicit `1`-`p`-amenable and norm-`1`
  complemented subinterval `[0, 1 / 2] ⊂ [0, 1]` refuting the unlabelled `remark`
  (`pNorm_arxiv.tex:734–736`).

## Source correspondence

* `thm:bima` (L720–722): `lipschitz_extension_isRealTree_pBanach`,
  `lipschitz_extension_isRealTree_pBanach_quantitative`.
* `thm:metricSolution` & `thmx:main` (L113–114, L724–732):
  `amenConst_weightedTree_le_bimaTreeExtensionConst`, `absAmen_one_le_bimaTreeExtensionConst`,
  `bddAbove_range_absAmen_one`, `iSup_absAmen_one_le_bimaTreeExtensionConst`,
  `isPAmenableWith_of_metricSpace`,
  `isLinearIsomorphicEmbeddingWith_inclusionLinearization_of_metricSpace`, together with the
  unconditional sharp `7 * 12 ^ (1 / p - 1)` theorems
  `amenConst_weightedTree_le_of_bimaQuantitative`, `absAmen_one_le_of_bimaQuantitative`,
  `iSup_absAmen_one_le_of_bimaQuantitative`, `isPAmenableWith_of_metricSpace_of_bimaQuantitative`,
  and `isLinearIsomorphicEmbeddingWith_inclusionLinearization_of_metricSpace_of_bimaQuantitative`.
* Unlabelled `remark` (L734–736): refuted by
  `isPAmenableWith_one_subinterval_unitInterval_rpow` and
  `not_unitInterval_rpow_no_complementably_pAmenable` (see `README.md#formalization-notes`).
* `prop:nets` (L740–748): `isCrudelyFinitelyRepresentable_lipschitzFreeP_net_space`,
  `isCrudelyFinitelyRepresentable_lipschitzFreeP_space_net`.
-/

public section

universe u v

namespace Papers.arxiv_2311_02920

open PaperLib
open Filter Finset Function Set NormedSpace

/-! ### 1. Metric-Graph Realization of Finite Weighted Trees (`q = 1`) -/

section WeightedTreeMetricGraph

private noncomputable def weightedTreeMetricGraph {k : ℕ} (T : WeightedRootedTrees k) :
    MetricGraph (Fin (k + 1)) {x : Fin (k + 1) // x ≠ 0} Empty where
  src e := treePred T.isTree 0 e.1
  tgt e := e.1
  edgeLenPos e :=
    ⟨T.weight (predEdge T.isTree 0 e.1), T.weight_pos _ (predEdge_mem_edgeSet T.isTree e.2)⟩
  rayOrigin := Empty.elim

private noncomputable def liftTreeWalk {k : ℕ} (T : WeightedRootedTrees k) :
    ∀ {u v : Fin (k + 1)}, T.graph.Walk u v → (weightedTreeMetricGraph T).Walk u v
  | u, _, .nil => .nil u
  | a, _, @SimpleGraph.Walk.cons _ _ _ b _ hadj q => by
    classical
    exact if hpred : treePred T.isTree 0 b = a then
      have hb0 : b ≠ 0 := fun hb ↦
        hadj.ne (by rw [← hpred, hb, treePred_root])
      have hsrc : (weightedTreeMetricGraph T).src ⟨b, hb0⟩ = a := hpred
      have htgt : (weightedTreeMetricGraph T).tgt ⟨b, hb0⟩ = b := rfl
      .consFwd ⟨b, hb0⟩ hsrc htgt (liftTreeWalk T q)
    else
      have hpred' : treePred T.isTree 0 a = b :=
        (((adj_iff_treePred T.isTree 0 a b).mp hadj).2).resolve_right hpred
      have ha0 : a ≠ 0 := fun ha ↦
        hadj.ne (by rw [← hpred', ha, treePred_root])
      have htgt : (weightedTreeMetricGraph T).tgt ⟨a, ha0⟩ = a := rfl
      have hsrc : (weightedTreeMetricGraph T).src ⟨a, ha0⟩ = b := hpred'
      .consBwd ⟨a, ha0⟩ htgt hsrc (liftTreeWalk T q)

private lemma length_liftTreeWalk {k : ℕ} (T : WeightedRootedTrees k) :
    ∀ {u v : Fin (k + 1)} (p : T.graph.Walk u v),
      (liftTreeWalk T p).length = (p.edges.map T.weight).sum
  | _, _, .nil => by simp [liftTreeWalk]
  | a, _, @SimpleGraph.Walk.cons _ _ _ b _ hadj q => by
    classical
    dsimp only [liftTreeWalk]
    split_ifs with hpred
    · change (weightedTreeMetricGraph T).edgeLen
          ⟨b, fun hb ↦ hadj.ne (by rw [← hpred, hb, treePred_root])⟩ +
          (liftTreeWalk T q).length = _
      rw [length_liftTreeWalk T q]
      simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
      have hlen : (weightedTreeMetricGraph T).edgeLen
          ⟨b, fun hb ↦ hadj.ne (by rw [← hpred, hb, treePred_root])⟩ =
          T.weight s(a, b) := by
        change T.weight (predEdge T.isTree 0 b) = T.weight s(a, b)
        rw [predEdge_def, hpred]
      rw [hlen]
    · have hpred' : treePred T.isTree 0 a = b :=
        (((adj_iff_treePred T.isTree 0 a b).mp hadj).2).resolve_right hpred
      change (weightedTreeMetricGraph T).edgeLen
          ⟨a, fun ha ↦ hadj.ne (by rw [← hpred', ha, treePred_root])⟩ +
          (liftTreeWalk T q).length = _
      rw [length_liftTreeWalk T q]
      simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
      have hlen : (weightedTreeMetricGraph T).edgeLen
          ⟨a, fun ha ↦ hadj.ne (by rw [← hpred', ha, treePred_root])⟩ =
          T.weight s(a, b) := by
        change T.weight (predEdge T.isTree 0 a) = T.weight s(a, b)
        rw [predEdge_def, hpred', Sym2.eq_swap]
      rw [hlen]

private lemma isMetricTree_weightedTreeMetricGraph {k : ℕ} (T : WeightedRootedTrees k) :
    (weightedTreeMetricGraph T).IsMetricTree := by
  rw [MetricGraph.isMetricTree_iff_card_eq]
  refine ⟨⟨⟨0⟩, fun u v ↦ ⟨liftTreeWalk T (T.isTree.uniquePath u v)⟩⟩, inferInstance, ?_⟩
  have hsub : Fintype.card {x : Fin (k + 1) // x ≠ 0} =
      Fintype.card (Fin (k + 1)) - Fintype.card {x : Fin (k + 1) // x = 0} :=
    Fintype.card_subtype_compl (fun x : Fin (k + 1) ↦ x = 0)
  have h1 : Fintype.card {x : Fin (k + 1) // x = 0} = 1 := Fintype.card_unique
  rw [hsub, h1, Fintype.card_fin]; omega

private lemma dist_vertex_weightedTreeMetricGraph {k : ℕ} (T : WeightedRootedTrees k)
    [Fact (weightedTreeMetricGraph T).IsPreconnected] (u v : Fin (k + 1)) :
    dist (MetricGraph.Point.vertex u : (weightedTreeMetricGraph T).Point) (.vertex v) =
      weightedTreeDist 1 T.isTree T.weight u v := by
  let G := weightedTreeMetricGraph T
  let d₁ : Fin (k + 1) → Fin (k + 1) → ℝ := weightedTreeDist 1 T.isTree T.weight
  have hd₁ : Metric.IsPMetric 1 d₁ := T.isPMetric zero_lt_one le_rfl
  have hw_sum_eq : d₁ u v = ((T.isTree.uniquePath u v).edges.map T.weight).sum := by
    simp [d₁, weightedTreeDist_def]
  have hle : dist (MetricGraph.Point.vertex u : G.Point) (.vertex v) ≤ d₁ u v := by
    rw [hw_sum_eq, ← length_liftTreeWalk T (T.isTree.uniquePath u v)]
    exact G.dist_vertex_le_walk_length (liftTreeWalk T (T.isTree.uniquePath u v))
  have hge : d₁ u v ≤ dist (MetricGraph.Point.vertex u : G.Point) (.vertex v) := by
    let fV : Fin (k + 1) → ℝ := fun w ↦ d₁ u w
    let fE : {x : Fin (k + 1) // x ≠ 0} → ℝ → ℝ := fun e t ↦
      fV (G.src e) + (t / G.edgeLen e) * (fV (G.tgt e) - fV (G.src e))
    have hfE0 : ∀ e, fE e 0 = fV (G.src e) := fun e ↦ by simp [fE]
    have hfEl : ∀ e, fE e (G.edgeLen e) = fV (G.tgt e) := fun e ↦ by
      simp [fE, (G.edgeLen_pos e).ne']
    have hedge_diff : ∀ e : {x : Fin (k + 1) // x ≠ 0},
        |fV (G.tgt e) - fV (G.src e)| ≤ G.edgeLen e := fun e ↦ by
      have htri := hd₁.abs_rpow_sub_le (G.tgt e) (G.src e) u
      simp only [Real.rpow_one] at htri
      dsimp only [fV]
      rw [hd₁.symm u (G.tgt e), hd₁.symm u (G.src e)]
      refine htri.trans_eq ?_
      rw [hd₁.symm (G.tgt e) (G.src e)]
      change d₁ (treePred T.isTree 0 e.1) e.1 = T.weight (predEdge T.isTree 0 e.1)
      have hadj : T.graph.Adj (treePred T.isTree 0 e.1) e.1 := adj_treePred T.isTree e.2
      have hwpos : 0 ≤ T.weight s(treePred T.isTree 0 e.1, e.1) := by
        rw [← predEdge_def T.isTree 0 e.1]
        exact (T.weight_pos _ (predEdge_mem_edgeSet T.isTree e.2)).le
      rw [predEdge_def]
      exact weightedTreeDist_adj one_ne_zero T.isTree hadj hwpos
    have hpot := G.abs_sub_le_dist_of_edge_ray_lipschitz
      (f := G.mkFun fV fE Empty.elim)
      (fun e s hs t ht ↦ by
        rw [G.mkFun_edgeMap fV fE Empty.elim e (hfE0 e) (hfEl e) hs,
          G.mkFun_edgeMap fV fE Empty.elim e (hfE0 e) (hfEl e) ht]
        have hdiff : fE e t - fE e s =
            ((t - s) / G.edgeLen e) * (fV (G.tgt e) - fV (G.src e)) := by
          dsimp only [fE]; ring
        rw [hdiff, abs_mul, abs_div, abs_of_pos (G.edgeLen_pos e)]
        calc |t - s| / G.edgeLen e * |fV (G.tgt e) - fV (G.src e)|
            ≤ |t - s| / G.edgeLen e * G.edgeLen e :=
              mul_le_mul_of_nonneg_left (hedge_diff e)
                (div_nonneg (abs_nonneg _) (G.edgeLen_nonneg e))
          _ = |t - s| := div_mul_cancel₀ _ (G.edgeLen_pos e).ne')
      (fun r _ _ _ _ ↦ r.elim) (.vertex u) (.vertex v)
    simp only [MetricGraph.mkFun_vertex, fV, hd₁.self u, sub_zero,
      abs_of_nonneg (hd₁.nonneg u v)] at hpot
    exact hpot
  exact le_antisymm hle hge

end WeightedTreeMetricGraph

/-! ### 2. Lipschitz Extension from Real Trees into `p`-Banach Spaces (`thm:bima`) -/

section BimaTheorem

/-- **Bíma's Lipschitz extension theorem from real trees into `p`-Banach spaces** (`thm:bima`),
unconditional quantitative form with factor `bimaTreeExtensionConst p = 16 ^ (1 / p) * 36`. -/
theorem lipschitz_extension_isRealTree_pBanach {T : Type u} {X : Type v}
    [MetricSpace T] [Metric.IsRealTree T] [AddCommGroup X] [Module ℝ X] [Norm X]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hX : IsPBanachSpace X p)
    (S : Set T) {f : S → X}
    (hf : ∃ L, MeasureTheory.QuasiMetric.IsDistLipschitzWith
      (subDist (dist : T → T → ℝ) S) (fun u v : X ↦ ‖u - v‖) L f) :
    ∃ F : T → X, (∀ x : S, F x.1 = f x) ∧
      (∀ x y : T, ‖F x - F y‖ ≤ Metric.IsRealTree.bimaTreeExtensionConst p *
        MeasureTheory.QuasiMetric.minDistLipschitzConst
          (subDist dist S) (fun u v : X ↦ ‖u - v‖) f * dist x y) ∧
      MeasureTheory.QuasiMetric.minDistLipschitzConst dist (fun u v : X ↦ ‖u - v‖) F ≤
        Metric.IsRealTree.bimaTreeExtensionConst p *
          MeasureTheory.QuasiMetric.minDistLipschitzConst
            (subDist dist S) (fun u v : X ↦ ‖u - v‖) f := by
  classical
  let L := MeasureTheory.QuasiMetric.minDistLipschitzConst
    (subDist (dist : T → T → ℝ) S) (fun u v : X ↦ ‖u - v‖) f
  have hL : 0 ≤ L := MeasureTheory.QuasiMetric.minDistLipschitzConst_nonneg _ _ _
  have hLip := MeasureTheory.QuasiMetric.isDistLipschitzWith_minDistLipschitzConst_of_exists hf
  let f₀ : T → X := fun t ↦ if ht : t ∈ S then f ⟨t, ht⟩ else 0
  obtain ⟨F, hFeq, hFlip⟩ := Metric.IsRealTree.exists_lipschitz_extension_pBanach_const
    hp0 hp1 hX hL (S := S) (f := f₀) fun u hu v hv ↦ by
      simpa only [f₀, hu, hv, ↓reduceDIte] using hLip.dist_le_mul ⟨u, hu⟩ ⟨v, hv⟩
  have hC_nn : 0 ≤ Metric.IsRealTree.bimaTreeExtensionConst p * L :=
    mul_nonneg (Metric.IsRealTree.bimaTreeExtensionConst_pos p).le hL
  refine ⟨F, fun x ↦ ?_, hFlip,
    MeasureTheory.QuasiMetric.minDistLipschitzConst_le_of_forall hC_nn hFlip⟩
  have hx := hFeq x.2
  simpa only [f₀, x.2, ↓reduceDIte] using hx

/-- **Sharp quantitative Bíma theorem** (`thm:bima` with constant `7 * 12 ^ (1 / p - 1)`),
proved unconditionally for `0 < p ≤ 1` under standard Lean axioms via
`PaperLib.Metric.IsRealTree.exists_lipschitz_extension_pBanach_bimaConst`. -/
theorem lipschitz_extension_isRealTree_pBanach_quantitative {T : Type u} {X : Type v}
    [MetricSpace T] [Metric.IsRealTree T] [AddCommGroup X] [Module ℝ X] [Norm X]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hX : IsPBanachSpace X p)
    (S : Set T) {f : S → X}
    (hf : ∃ L, MeasureTheory.QuasiMetric.IsDistLipschitzWith
      (subDist (dist : T → T → ℝ) S) (fun u v : X ↦ ‖u - v‖) L f) :
    ∃ F : T → X, (∀ x : S, F x.1 = f x) ∧
      (∀ x y : T, ‖F x - F y‖ ≤ 7 * (12 : ℝ) ^ (1 / p - 1) *
        MeasureTheory.QuasiMetric.minDistLipschitzConst
          (subDist dist S) (fun u v : X ↦ ‖u - v‖) f * dist x y) ∧
      MeasureTheory.QuasiMetric.minDistLipschitzConst dist (fun u v : X ↦ ‖u - v‖) F ≤
        7 * (12 : ℝ) ^ (1 / p - 1) *
          MeasureTheory.QuasiMetric.minDistLipschitzConst
            (subDist dist S) (fun u v : X ↦ ‖u - v‖) f := by
  classical
  let L := MeasureTheory.QuasiMetric.minDistLipschitzConst
    (subDist (dist : T → T → ℝ) S) (fun u v : X ↦ ‖u - v‖) f
  have hL : 0 ≤ L := MeasureTheory.QuasiMetric.minDistLipschitzConst_nonneg _ _ _
  have hLip := MeasureTheory.QuasiMetric.isDistLipschitzWith_minDistLipschitzConst_of_exists hf
  let f₀ : T → X := fun t ↦ if ht : t ∈ S then f ⟨t, ht⟩ else 0
  obtain ⟨F, hFeq, hFlip⟩ :=
    PaperLib.Metric.IsRealTree.exists_lipschitz_extension_pBanach_bimaConst
      hp0 hp1 hX hL (S := S) (f := f₀) fun u hu v hv ↦ by
        simpa only [f₀, hu, hv, ↓reduceDIte] using hLip.dist_le_mul ⟨u, hu⟩ ⟨v, hv⟩
  have hC_nn : 0 ≤ 7 * (12 : ℝ) ^ (1 / p - 1) * L := by positivity
  refine ⟨F, fun x ↦ ?_, hFlip,
    MeasureTheory.QuasiMetric.minDistLipschitzConst_le_of_forall hC_nn hFlip⟩
  have hx := hFeq x.2
  simpa only [f₀, x.2, ↓reduceDIte] using hx

end BimaTheorem

/-! ### 3. Solution of the Metric-Space Case (`thm:metricSolution` and `thmx:main`) -/

section MetricSolution

private lemma bima_quantitative_const_ge_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    1 ≤ 7 * (12 : ℝ) ^ (1 / p - 1) := by
  have h12 : (1 : ℝ) ≤ (12 : ℝ) ^ (1 / p - 1) :=
    Real.one_le_rpow (by norm_num) (sub_nonneg.mpr ((one_le_div hp0).mpr hp1))
  linarith

private lemma amenConst_weightedTree_le_of_ext {p C : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hC : 0 ≤ C) {k : ℕ} (T : WeightedRootedTrees k)
    (hext : ∀ {U X : Type} [MetricSpace U] [Metric.IsRealTree U]
      [AddCommGroup X] [Module ℝ X] [Norm X], IsPBanachSpace X p →
      ∀ {S : Set U} {f : U → X}, (∀ u ∈ S, ∀ v ∈ S, ‖f u - f v‖ ≤ 1 * dist u v) →
        ∃ F : U → X, Set.EqOn F f S ∧ ∀ x y : U, ‖F x - F y‖ ≤ C * 1 * dist x y) :
    amenConst p (weightedTreeDist 1 T.isTree T.weight)
      (insert (0 : Fin (k + 1)) (treeLeaves T.isTree 0)) ≤ C := by
  classical
  let G := weightedTreeMetricGraph T
  have hTree : G.IsMetricTree := isMetricTree_weightedTreeMetricGraph T
  have : Fact G.IsPreconnected := ⟨hTree.isPreconnected⟩
  have : Fact G.IsMetricTree := ⟨hTree⟩
  let d₁ : Fin (k + 1) → Fin (k + 1) → ℝ := weightedTreeDist 1 T.isTree T.weight
  have hd₁ : Metric.IsPMetric 1 d₁ := T.isPMetric zero_lt_one le_rfl
  have hdp : Metric.IsPMetric p d₁ := hd₁.mono hp0 hp1
  let N : Set (Fin (k + 1)) := insert 0 (treeLeaves T.isTree 0)
  have ho : (0 : Fin (k + 1)) ∈ N := Set.mem_insert _ _
  let X := LipschitzFreeP p (subDist d₁ N) ⟨0, ho⟩
  have hX : IsPBanachSpace X p := LipschitzFreeP.isPBanachSpace (o := ⟨0, ho⟩) (hdp.restrict N)
  let S : Set G.Point := MetricGraph.Point.vertex '' N
  let f : G.Point → X := fun z ↦ match z with
    | .vertex v => if hv : v ∈ N then LipschitzFreeP.delta ⟨v, hv⟩ else 0
    | _ => 0
  have hf_lip : ∀ u ∈ S, ∀ v ∈ S, ‖f u - f v‖ ≤ 1 * dist u v := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simp only [f, hx, hy, ↓reduceDIte, one_mul]
    rw [LipschitzFreeP.norm_delta_sub (hdp.restrict N) ⟨x, hx⟩ ⟨y, hy⟩]
    dsimp only
    rw [dist_vertex_weightedTreeMetricGraph T x y]
  obtain ⟨F, hFeq, hFlip⟩ := hext hX hf_lip
  let r : Fin (k + 1) → X := fun v ↦ F (.vertex v)
  have hr_ext : ∀ x : N, r x.1 = LipschitzFreeP.delta x := fun x ↦ by
    have h1 := hFeq ⟨x.1, x.2, rfl⟩
    simpa only [r, f, x.2, ↓reduceDIte] using h1
  have hr_lip : ∀ x y : Fin (k + 1), ‖r x - r y‖ ≤ C * d₁ x y := fun x y ↦ by
    simpa only [r, mul_one, dist_vertex_weightedTreeMetricGraph T x y] using
      hFlip (.vertex x) (.vertex y)
  obtain ⟨_, _, _, hbound, _⟩ :=
    LipschitzFreeP.exists_projection_and_bound_of_lipschitz_extension_delta
      hdp N ho hC hr_ext hr_lip
  exact amenConst_le_of_isPAmenableWith
    ((isPAmenableWith_iff_of_basepoint hdp ho).mpr ⟨hC, hbound⟩)

/-- For every weighted rooted tree `T ∈ TT(k)` and `0 < p ≤ 1`,
`amenConst p (weightedTreeDist 1 T.isTree T.weight) (insert 0 (treeLeaves T.isTree 0))`
is at most `Metric.IsRealTree.bimaTreeExtensionConst p` (`thm:metricSolution` proof core). -/
theorem amenConst_weightedTree_le_bimaTreeExtensionConst {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {k : ℕ} (T : WeightedRootedTrees k) :
    amenConst p (weightedTreeDist 1 T.isTree T.weight)
        (insert (0 : Fin (k + 1)) (treeLeaves T.isTree 0)) ≤
      Metric.IsRealTree.bimaTreeExtensionConst p :=
  amenConst_weightedTree_le_of_ext hp0 hp1 (Metric.IsRealTree.bimaTreeExtensionConst_pos p).le T
    fun hX _ _ hf ↦
      Metric.IsRealTree.exists_lipschitz_extension_pBanach_const hp0 hp1 hX zero_le_one hf

/-- Unconditional sharp `7 * 12 ^ (1 / p - 1)` weighted-tree amenability bound for `0 < p ≤ 1`
under standard Lean axioms. -/
theorem amenConst_weightedTree_le_of_bimaQuantitative
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {k : ℕ} (T : WeightedRootedTrees k) :
    amenConst p (weightedTreeDist 1 T.isTree T.weight)
        (insert (0 : Fin (k + 1)) (treeLeaves T.isTree 0)) ≤
      7 * (12 : ℝ) ^ (1 / p - 1) :=
  amenConst_weightedTree_le_of_ext hp0 hp1
    ((zero_lt_one.trans_le (bima_quantitative_const_ge_one hp0 hp1)).le) T
    fun hX _ _ hf ↦
      PaperLib.Metric.IsRealTree.exists_lipschitz_extension_pBanach_bimaConst
        hp0 hp1 hX zero_le_one hf

private lemma absAmen_one_le_of_tree_bound {p C : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (h1C : 1 ≤ C)
    (hTree : ∀ (k : ℕ) (T : WeightedRootedTrees k),
      amenConst p (weightedTreeDist 1 T.isTree T.weight)
        (insert (0 : Fin (k + 1)) (treeLeaves T.isTree 0)) ≤ C)
    (n : ℕ) : absAmen p 1 n ≤ C := by
  have hC0 : 0 ≤ C := zero_le_one.trans h1C
  rcases le_or_gt n 1 with hn1 | hn2
  · rw [absAmen_def]
    refine Real.sSup_le ?_ hC0
    rintro r ⟨N, hNfin, dN, o, hdN, hNcard, rfl⟩
    have hN_nc2 : (Set.univ : Set N).ncard ≤ 2 := by
      have h := Set.ncard_add_ncard_compl ({o} : Set N)
      rw [Set.ncard_singleton, ← Nat.card_coe_set_eq] at h
      have hNt : Nat.card N ≤ 2 := by omega
      rwa [Set.ncard_univ]
    rw [absAmenSpace_def]
    refine (Real.sSup_le ?_ zero_le_one).trans h1C
    rintro r ⟨M', dM', ι, hdM', hι, _, rfl⟩
    have hrg_fin : (Set.range ι).Finite := Set.finite_range ι
    have hrg_nc2 : (Set.range ι).ncard ≤ 2 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hι]
      exact hN_nc2
    exact amenConst_le_of_isPAmenableWith
      (isPAmenableWith_of_ncard_le_two (hdM'.mono hp0 hp1) hrg_fin hrg_nc2)
  · rw [absAmen_eq_sup_weightedTrees_le hp0 hp1 le_rfl hn2]
    refine Real.sSup_le ?_ hC0
    rintro r ⟨k, _, _, T, _, rfl⟩
    exact hTree k T

/-- Uniform upper bound `absAmen p 1 n ≤ Metric.IsRealTree.bimaTreeExtensionConst p` for all
`n : ℕ` and `0 < p ≤ 1` (`thm:metricSolution`). -/
theorem absAmen_one_le_bimaTreeExtensionConst {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    absAmen p 1 n ≤ Metric.IsRealTree.bimaTreeExtensionConst p :=
  absAmen_one_le_of_tree_bound hp0 hp1 (Metric.IsRealTree.one_le_bimaTreeExtensionConst hp0)
    (fun _ T ↦ amenConst_weightedTree_le_bimaTreeExtensionConst hp0 hp1 T) n

/-- Unconditional sharp uniform upper bound `absAmen p 1 n ≤ 7 * 12 ^ (1 / p - 1)` for all
`n : ℕ` and `0 < p ≤ 1` (`thm:metricSolution`). -/
theorem absAmen_one_le_of_bimaQuantitative
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    absAmen p 1 n ≤ 7 * (12 : ℝ) ^ (1 / p - 1) :=
  absAmen_one_le_of_tree_bound hp0 hp1 (bima_quantitative_const_ge_one hp0 hp1)
    (fun _ T ↦ amenConst_weightedTree_le_of_bimaQuantitative hp0 hp1 T) n

/-- Finiteness (`BddAbove`) of `{absAmen p 1 n | n : ℕ}` for `0 < p ≤ 1` (`thm:metricSolution`). -/
theorem bddAbove_range_absAmen_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    BddAbove (Set.range (absAmen p 1)) :=
  ⟨Metric.IsRealTree.bimaTreeExtensionConst p,
    Set.forall_mem_range.mpr (absAmen_one_le_bimaTreeExtensionConst hp0 hp1)⟩

/-- Unconditional global bound `⨆ n : ℕ, absAmen p 1 n ≤ Metric.IsRealTree.bimaTreeExtensionConst p`
(`thm:metricSolution`). -/
theorem iSup_absAmen_one_le_bimaTreeExtensionConst {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (⨆ n : ℕ, absAmen p 1 n) ≤ Metric.IsRealTree.bimaTreeExtensionConst p :=
  ciSup_le (absAmen_one_le_bimaTreeExtensionConst hp0 hp1)

/-- Unconditional sharp global bound `⨆ n : ℕ, absAmen p 1 n ≤ 7 * 12 ^ (1 / p - 1)` for
`0 < p ≤ 1` (`thm:metricSolution`). -/
theorem iSup_absAmen_one_le_of_bimaQuantitative
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (⨆ n : ℕ, absAmen p 1 n) ≤ 7 * (12 : ℝ) ^ (1 / p - 1) :=
  ciSup_le (absAmen_one_le_of_bimaQuantitative hp0 hp1)

private lemma bddAbove_absAmenBounded_aux {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (n k : ℕ) :
    BddAbove {r : ℝ | ∃ (M : Type) (_ : Finite M) (d : M → M → ℝ) (N : Set M) (o : M),
      Metric.IsPMetric q d ∧ o ∈ N ∧ Nat.card ↥(N \ {o}) ≤ n ∧
      Nat.card ↥({o}ᶜ : Set M) ≤ k ∧ r = amenConst p d N} := by
  refine ⟨(k + 1 : ℝ) ^ (1 / q), ?_⟩
  rintro r ⟨M, _, d, N, o, hdq, ho, _, hM, rfl⟩
  refine (amenConst_le_rpow_of_finite hp0 hpq hdq ho).2.trans ?_
  refine Real.rpow_le_rpow (by positivity) ?_ (one_div_pos.mpr hdq.pos).le
  have hsub : (Nᶜ : Set M) ⊆ ({o}ᶜ : Set M) := fun _ hx h ↦ hx (h ▸ ho)
  have hle_k : (Nᶜ : Set M).ncard ≤ k :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simpa [Nat.card_coe_set_eq] using hM)
  exact_mod_cast (by omega : (Nᶜ : Set M).ncard + 1 ≤ k + 1)

private lemma one_le_absAmen_of_two_le {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (hn2 : 2 ≤ n) : 1 ≤ absAmen p q n := by
  have hdq : Metric.IsPMetric q (discreteDist : Fin 2 → Fin 2 → ℝ) :=
    isPMetric_discreteDist (hp0.trans_le hpq) hq1
  have hdp := hdq.mono hp0 hpq
  have hne := exists_isPAmenableWith_of_finite hdp (Set.univ : Set (Fin 2))
  have h1 : 1 ≤ amenConst p (discreteDist : Fin 2 → Fin 2 → ℝ) Set.univ :=
    one_le_amenConst ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by decide⟩ hne
  have hN : Nat.card ↥((Set.univ : Set (Fin 2)) \ {0}) ≤ n := by
    have hs : (Set.univ : Set (Fin 2)) \ {0} = {1} := by ext x; fin_cases x <;> simp
    rw [hs, Nat.card_coe_set_eq, Set.ncard_singleton]; omega
  have hM : Nat.card ↥({0}ᶜ : Set (Fin 2)) ≤ 2 * n - 1 := by
    have hs : ({0}ᶜ : Set (Fin 2)) = {1} := by ext x; fin_cases x <;> simp
    rw [hs, Nat.card_coe_set_eq, Set.ncard_singleton]; omega
  rw [absAmen_eq_absAmenBounded_two_mul_sub_one hp0 hpq hq1 hn2, absAmenBounded_def]
  exact h1.trans (le_csSup (bddAbove_absAmenBounded_aux hp0 hpq n (2 * n - 1))
    ⟨Fin 2, inferInstance, discreteDist, Set.univ, 0, hdq, Set.mem_univ 0, hN, hM, rfl⟩)

private lemma amenConst_le_absAmen_of_finite {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {M : Type} [Finite M] {d : M → M → ℝ} (hdq : Metric.IsPMetric q d)
    {N : Set M} {o : M} (ho : o ∈ N) :
    amenConst p d N ≤ absAmen p q (max 2 (N \ {o}).ncard) := by
  let n : ℕ := max 2 (N \ {o}).ncard
  have hn2 : 2 ≤ n := le_max_left 2 _
  have hdp := hdq.mono hp0 hpq
  have h1_abs : 1 ≤ absAmen p q n := one_le_absAmen_of_two_le hp0 hpq hq1 hn2
  have h0_abs : 0 ≤ absAmen p q n := zero_le_one.trans h1_abs
  rcases le_or_gt N.ncard 2 with hN2 | hN3
  · exact (amenConst_le_of_isPAmenableWith
      (isPAmenableWith_of_ncard_le_two hdp (Set.toFinite N) hN2)).trans h1_abs
  · have hN_card : N.ncard = (N \ {o}).ncard + 1 :=
      (Set.ncard_sdiff_singleton_add_one ho (Set.toFinite N)).symm
    have hbdd := bddAbove_absAmenBounded_aux hp0 hpq n (2 * n - 1)
    have hle_of_bound : ∀ {M' : Type} [Finite M'] {d' : M' → M' → ℝ} (hd' : Metric.IsPMetric q d')
        {N' : Set M'} {o' : M'} (ho' : o' ∈ N'), (N' \ {o'}).ncard ≤ n →
        (N'ᶜ : Set M').ncard ≤ N'.ncard - 2 → N'.ncard ≤ n + 1 →
        amenConst p d' N' ≤ absAmen p q n := by
      intro M' _ d' hd' N' o' ho' hN'n hM'c hN'le
      rw [absAmen_eq_absAmenBounded_two_mul_sub_one hp0 hpq hq1 hn2, absAmenBounded_def]
      have hdisj : Disjoint (N' \ {o'}) (N'ᶜ : Set M') :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1.1
      have hunion : (N' \ {o'}) ∪ (N'ᶜ : Set M') = ({o'}ᶜ : Set M') := by
        ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_compl_iff]
        exact ⟨by rintro (⟨_, hxo⟩ | hxN); exacts [hxo, fun h ↦ hxN (h ▸ ho')],
          fun hxo ↦ by by_cases hxN : x ∈ N' <;> [exact Or.inl ⟨hxN, hxo⟩; exact Or.inr hxN]⟩
      have hM'card : Nat.card ↥({o'}ᶜ : Set M') ≤ 2 * n - 1 := by
        rw [Nat.card_coe_set_eq, ← hunion,
          Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
        omega
      refine le_csSup hbdd ⟨M', inferInstance, d', N', o', hd', ho', ?_, hM'card, rfl⟩
      rw [Nat.card_coe_set_eq]; exact hN'n
    by_cases hsmall : (Nᶜ : Set M).ncard ≤ N.ncard - 2
    · exact hle_of_bound hdq ho (le_max_right 2 _) hsmall (by omega)
    · push Not at hsmall
      refine amenConst_le_of_isPAmenableWith
        ((isPAmenableWith_iff_forall_deltaSum_of_finite hdp ho).mpr ⟨h0_abs, fun a ha ↦ ?_⟩)
      obtain ⟨F, hNF, hFcard, hFeq⟩ := (addTooManyPoints_isLeast hdp ho hsmall ha).1
      rw [hFeq]
      let _ : Finite ↥F := Set.toFinite F
      let NF : Set ↥F := Subtype.val ⁻¹' N
      let oF : ↥F := ⟨o, hNF ho⟩
      have hoF : oF ∈ NF := ho
      have himg_sdiff : (Subtype.val : ↥F → M) '' (NF \ {oF}) = N \ {o} := by
        ext x; simp only [NF, oF, Set.mem_image, Set.mem_sdiff, Set.mem_preimage,
          Set.mem_singleton_iff, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hxN, hxo⟩ ↦ ⟨hxN, fun h ↦ hxo (Subtype.ext h)⟩,
          fun ⟨hxN, hxo⟩ ↦ ⟨hNF hxN, hxN, fun h ↦ hxo (congrArg Subtype.val h)⟩⟩
      have hNF_sdiff : (NF \ {oF}).ncard = (N \ {o}).ncard := by
        rw [← himg_sdiff, Set.ncard_image_of_injective _ Subtype.val_injective]
      have hNF_nc : NF.ncard = N.ncard := by
        rw [← Set.ncard_sdiff_singleton_add_one hoF (Set.toFinite NF), hNF_sdiff, hN_card]
      have himg_compl : (Subtype.val : ↥F → M) '' (NFᶜ : Set ↥F) = F \ N := by
        ext x; simp only [NF, Set.mem_image, Set.mem_compl_iff, Set.mem_preimage, Set.mem_sdiff,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨hxF, hxN⟩ ↦ ⟨hxF, hxN⟩, fun ⟨hxF, hxN⟩ ↦ ⟨hxF, hxN⟩⟩
      have hNF_compl : (NFᶜ : Set ↥F).ncard ≤ NF.ncard - 2 := by
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg_compl, hFcard, hNF_nc]
      have hF_le : amenConst p (subDist d F) NF ≤ absAmen p q n :=
        hle_of_bound (hdq.restrict F) hoF (by rw [hNF_sdiff]; exact le_max_right 2 _)
          hNF_compl (by omega)
      let eNF : ↥NF ≃ ↥N :=
        ⟨fun u ↦ ⟨u.1.1, u.2⟩, fun v ↦ ⟨⟨v.1, hNF v.2⟩, v.2⟩,
          fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩
      let _ : Finite ↥NF := Set.toFinite NF
      have hNF_iso : ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ =
          ‖deltaSum p (subDist (subDist d F) NF) ⟨oF, hoF⟩ (fun u ↦ a u.1.1)‖ := by
        have h := norm_deltaSum_eq_of_isometry ((hdp.restrict F).restrict NF) (hdp.restrict N) eNF
          (fun _ _ ↦ rfl) ⟨oF, hoF⟩ (a := fun u ↦ a u.1.1) (Set.toFinite _)
        rw [show eNF ⟨oF, hoF⟩ = ⟨o, ho⟩ from Subtype.ext rfl] at h
        rw [← h]
        exact congrArg norm (deltaSum_congr_of_ne fun _ _ ↦ rfl)
      have hbd := norm_deltaSum_le_amenConst_mul (hdp.restrict F) hoF
        (exists_isPAmenableWith_of_finite (hdp.restrict F) NF) (fun u hu ↦ ha u.1 hu)
        (Set.toFinite _)
      rw [hNF_iso]
      exact hbd.trans (mul_le_mul_of_nonneg_right hF_le
        ((LipschitzFreeP.isPBanachSpace (o := oF) (hdp.restrict F)).norm_nonneg _))

private lemma isPAmenableWith_of_absAmen_one_le {p C : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hC0 : 0 ≤ C) (habs : ∀ n : ℕ, absAmen p 1 n ≤ C)
    {M : Type u} {d : M → M → ℝ} (hd : Metric.IsPMetric 1 d) (N : Set M) :
    IsPAmenableWith p d N C := by
  classical
  have hdp := hd.mono hp0 hp1
  rcases Set.eq_empty_or_nonempty N with rfl | ⟨o, ho⟩
  · exact isPAmenableWith_iff.mpr ⟨hdp, hC0, fun _ h ↦ h.elim⟩
  · refine (isPAmenableWith_iff_forall_deltaSum hdp ho).mpr ⟨hC0, fun a ha hfin ↦ ?_⟩
    let F : Finset M := insert o hfin.toFinset
    have hoF : o ∈ F := Finset.mem_insert_self o _
    have haF : ∀ x ∉ F, a x = 0 := fun x hx ↦ by_contra fun h0 ↦ hx <| by
      by_cases hxN : x ∈ N
      · exact Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr ⟨hxN, h0⟩)
      · exact absurd (ha x hxN) h0
    have hFN : (F : Set M) ⊆ N := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ho
      · exact (hfin.mem_toFinset.mp hx').1
    rw [wlogFinite_deltaSum hdp hoF haF]
    have hS_ne : {r : ℝ | ∃ (K : Set M) (_ : K.Finite) (hFK : (F : Set M) ⊆ K),
        r = ‖deltaSum p (subDist d K) ⟨o, hFK hoF⟩ (fun u ↦ a u.1)‖}.Nonempty :=
      ⟨_, (F : Set M), F.finite_toSet, Set.Subset.rfl, rfl⟩
    have hK_bound : ∀ (K : Set M) (hKfin : K.Finite) (hFK : (F : Set M) ⊆ K),
        ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ ≤
          C * ‖deltaSum p (subDist d K) ⟨o, hFK hoF⟩ (fun u ↦ a u.1)‖ := by
      intro K hKfin hFK
      let _ : Finite ↥K := hKfin
      let _ : Fintype ↥K := Fintype.ofFinite ↥K
      let oK : ↥K := ⟨o, hFK hoF⟩
      let NK : Set ↥K := Subtype.val ⁻¹' N
      let SK : Set ↥N := Subtype.val ⁻¹' K
      have hoSK : (⟨o, ho⟩ : ↥N) ∈ SK := hFK hoF
      have hSKfin : SK.Finite := hKfin.preimage Subtype.val_injective.injOn
      let _ : Finite ↥SK := hSKfin
      have hbd1 : ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ ≤
          ‖deltaSum p (subDist (subDist d N) SK) ⟨⟨o, ho⟩, hoSK⟩ (fun u ↦ a u.1.1)‖ :=
        norm_deltaSum_le_of_subset (hdp.restrict N) hoSK
          (fun u hu ↦ haF u.1 fun h ↦ hu (hFK h)) (Set.toFinite _)
      let eSwap : ↥SK ≃ ↥NK :=
        ⟨fun v ↦ ⟨⟨v.1.1, v.2⟩, v.1.2⟩, fun w ↦ ⟨⟨w.1.1, w.2⟩, w.1.2⟩,
          fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩
      have hiso := norm_deltaSum_eq_of_isometry ((hdp.restrict N).restrict SK)
        ((hdp.restrict K).restrict NK) eSwap (fun _ _ ↦ rfl) ⟨⟨o, ho⟩, hoSK⟩
        (a := fun v ↦ a v.1.1) (Set.toFinite _)
      let eK : ↥K ≃ Fin (Nat.card ↥K) :=
        Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := ↥K)).symm
      let dK : Fin (Nat.card ↥K) → Fin (Nat.card ↥K) → ℝ :=
        fun i j ↦ subDist d K (eK.symm i) (eK.symm j)
      have hdK : Metric.IsPMetric 1 dK := (hd.restrict K).comp_injective eK.symm.injective
      have ham_eq : amenConst p (subDist d K) NK = amenConst p dK (eK '' NK) :=
        amenConst_eq_amenConst_of_isometry eK
          (fun x y ↦ by dsimp only [dK]; rw [eK.symm_apply_apply, eK.symm_apply_apply]) rfl
      have ham_le : amenConst p (subDist d K) NK ≤ C := by
        rw [ham_eq]
        exact (amenConst_le_absAmen_of_finite hp0 hp1 le_rfl hdK
          (Set.mem_image_of_mem eK (show oK ∈ NK from ho))).trans (habs _)
      have hbd2 := norm_deltaSum_le_amenConst_mul (hdp.restrict K) (show oK ∈ NK from ho)
        (exists_isPAmenableWith_of_finite (hdp.restrict K) NK) (fun u hu ↦ ha u.1 hu)
        (Set.toFinite _)
      have hnorm_eq : ‖deltaSum p (subDist (subDist d N) SK) ⟨⟨o, ho⟩, hoSK⟩
          (fun u ↦ a u.1.1)‖ =
          ‖deltaSum p (subDist (subDist d K) NK) ⟨oK, ho⟩ (fun u ↦ a u.1.1)‖ := by
        have heq : eSwap ⟨⟨o, ho⟩, hoSK⟩ = ⟨oK, ho⟩ := Subtype.ext (Subtype.ext rfl)
        rw [← hiso, heq]
        exact congrArg norm (deltaSum_congr_of_ne fun _ _ ↦ rfl)
      calc ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖
          ≤ ‖deltaSum p (subDist (subDist d K) NK) ⟨oK, ho⟩ (fun u ↦ a u.1.1)‖ :=
            hnorm_eq ▸ hbd1
        _ ≤ amenConst p (subDist d K) NK * ‖deltaSum p (subDist d K) oK (fun u ↦ a u.1)‖ := hbd2
        _ ≤ C * ‖deltaSum p (subDist d K) oK (fun u ↦ a u.1)‖ :=
            mul_le_mul_of_nonneg_right ham_le
              ((LipschitzFreeP.isPBanachSpace (o := oK) (hdp.restrict K)).norm_nonneg _)
    rcases eq_or_lt_of_le hC0 with hCzero | hCpos
    · have hN0 : ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ = 0 := by
        have hle := hK_bound (F : Set M) F.finite_toSet Set.Subset.rfl
        rw [← hCzero, zero_mul] at hle
        exact le_antisymm hle
          ((LipschitzFreeP.isPBanachSpace (o := ⟨o, ho⟩) (hdp.restrict N)).norm_nonneg _)
      rw [hN0, ← hCzero, zero_mul]
    · rw [mul_comm]; refine (div_le_iff₀ hCpos).mp (le_csInf hS_ne ?_)
      rintro r ⟨K, hKfin, hFK, rfl⟩
      exact (div_le_iff₀ hCpos).mpr ((hK_bound K hKfin hFK).trans_eq (mul_comm _ _))

/-- **Main theorem (`thm:metricSolution` / `thmx:main`)**: for any `0 < p ≤ 1`, any `1`-metric
space `(M : Type u, d)`, and any subset `N : Set M`, `N` is `p`-amenable in `(M, d)` with
constant `Metric.IsRealTree.bimaTreeExtensionConst p = 16 ^ (1 / p) * 36`. -/
theorem isPAmenableWith_of_metricSpace {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {M : Type u} {d : M → M → ℝ} (hd : Metric.IsPMetric 1 d) (N : Set M) :
    IsPAmenableWith p d N (Metric.IsRealTree.bimaTreeExtensionConst p) :=
  isPAmenableWith_of_absAmen_one_le hp0 hp1
    (Metric.IsRealTree.bimaTreeExtensionConst_pos p).le
    (absAmen_one_le_bimaTreeExtensionConst hp0 hp1) hd N

/-- Unconditional sharp quantitative `thm:metricSolution` (`7 * 12 ^ (1 / p - 1)`) for arbitrary
`1`-metric spaces `M : Type u` and `0 < p ≤ 1` under standard Lean axioms. -/
theorem isPAmenableWith_of_metricSpace_of_bimaQuantitative
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric 1 d) (N : Set M) :
    IsPAmenableWith p d N (7 * (12 : ℝ) ^ (1 / p - 1)) :=
  isPAmenableWith_of_absAmen_one_le hp0 hp1
    ((zero_lt_one.trans_le (bima_quantitative_const_ge_one hp0 hp1)).le)
    (absAmen_one_le_of_bimaQuantitative hp0 hp1) hd N

private lemma isLinearIsomorphicEmbeddingWith_of_isPAmenableWith {p C : ℝ} (hC : 0 < C)
    {M : Type u} {d : M → M → ℝ} (hdp : Metric.IsPMetric p d) {N : Set M} {o : M}
    (ho : o ∈ N) (hAm : IsPAmenableWith p d N C) :
    IsLinearIsomorphicEmbeddingWith C (LipschitzFreeP.inclusionLinearization hdp N ho) := by
  rw [isLinearIsomorphicEmbeddingWith_iff]
  refine ⟨C⁻¹, 1, inv_pos.mpr hC, zero_lt_one, by rw [div_inv_eq_mul, one_mul], fun z ↦ ?_⟩
  exact ⟨(inv_mul_le_iff₀ hC).mpr (hAm.bound hdp ho z),
    by simpa only [one_mul] using LipschitzFreeP.norm_inclusionLinearization_le hdp N ho z⟩

/-- **Canonical isomorphic embedding theorem (`thmx:main`)**: for any `0 < p ≤ 1`, any `1`-metric
space `(M : Type u, d)`, and any pointed subset `o ∈ N ⊆ M`, the canonical inclusion
linearization `LipschitzFreeP.inclusionLinearization (hd.mono hp0 hp1) N ho` is a
`(Metric.IsRealTree.bimaTreeExtensionConst p)`-isomorphic linear embedding. -/
theorem isLinearIsomorphicEmbeddingWith_inclusionLinearization_of_metricSpace
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric 1 d) (N : Set M) {o : M} (ho : o ∈ N) :
    IsLinearIsomorphicEmbeddingWith (Metric.IsRealTree.bimaTreeExtensionConst p)
      (LipschitzFreeP.inclusionLinearization (hd.mono hp0 hp1) N ho) :=
  isLinearIsomorphicEmbeddingWith_of_isPAmenableWith
    (Metric.IsRealTree.bimaTreeExtensionConst_pos p) (hd.mono hp0 hp1) ho
    (isPAmenableWith_of_metricSpace hp0 hp1 hd N)

/-- Unconditional sharp `7 * 12 ^ (1 / p - 1)` isomorphic linear embedding theorem (`thmx:main`)
for `0 < p ≤ 1` under standard Lean axioms. -/
theorem isLinearIsomorphicEmbeddingWith_inclusionLinearization_of_metricSpace_of_bimaQuantitative
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric 1 d) (N : Set M) {o : M} (ho : o ∈ N) :
    IsLinearIsomorphicEmbeddingWith (7 * (12 : ℝ) ^ (1 / p - 1))
      (LipschitzFreeP.inclusionLinearization (hd.mono hp0 hp1) N ho) :=
  isLinearIsomorphicEmbeddingWith_of_isPAmenableWith
    (zero_lt_one.trans_le (bima_quantitative_const_ge_one hp0 hp1)) (hd.mono hp0 hp1) ho
    (isPAmenableWith_of_metricSpace_of_bimaQuantitative hp0 hp1 hd N)

end MetricSolution

/-! ### 4. Mutual Crude Finite Representability for `b`-Dense Nets (`prop:nets`) -/

section NetsProposition

/-- First direction of `prop:nets`: for any pointed subset `o ∈ N` of a normed additive group `X`
and `p ∈ (0, 1]`, `F_p(N)` is crudely finitely representable in `F_p(X)` (in particular for any
`b`-dense subset of an infinite-dimensional Banach space). -/
theorem isCrudelyFinitelyRepresentable_lipschitzFreeP_net_space {X : Type u}
    [NormedAddCommGroup X] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (N : Set X) {o : X} (ho : o ∈ N) :
    IsCrudelyFinitelyRepresentable
      (LipschitzFreeP p (subDist (dist : X → X → ℝ) N) ⟨o, ho⟩)
      (LipschitzFreeP p (dist : X → X → ℝ) 0) := by
  have hd1 : Metric.IsPMetric 1 (dist : X → X → ℝ) :=
    Metric.IsPMetric.of_metricSpace zero_lt_one le_rfl
  have hdp := hd1.mono hp0 hp1
  let L_inc := LipschitzFreeP.inclusionLinearization hdp N ho
  have hL_inc : IsLinearIsomorphicEmbeddingWith (Metric.IsRealTree.bimaTreeExtensionConst p)
      L_inc :=
    isLinearIsomorphicEmbeddingWith_inclusionLinearization_of_metricSpace hp0 hp1 hd1 N ho
  let L_root := (LipschitzFreeP.changeRoot (o := o) hdp 0).toLinearMap
  have hL_root : IsLinearIsomorphicEmbeddingWith 1 L_root :=
    IsLinearIsomorphicEmbeddingWith.isometry fun z ↦ LipschitzFreeP.norm_changeRoot hdp 0 z
  exact IsCrudelyFinitelyRepresentable.of_linearIsomorphicEmbedding (hL_root.comp hL_inc)

private lemma lipschitzFreeP_scaled_embedding {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {k : ℝ} (hk : 0 < k)
    (N : Set X) {o : X} (ho : o ∈ N) :
    ∃ Φ_iso : LipschitzFreeP p (subDist (dist : X → X → ℝ) ((fun t : X ↦ k⁻¹ • t) '' N))
        ⟨k⁻¹ • o, o, ho, rfl⟩ →ₗ[ℝ]
        LipschitzFreeP p (subDist (dist : X → X → ℝ) N) ⟨o, ho⟩,
      IsLinearIsomorphicEmbeddingWith 1 Φ_iso := by
  have hk_ne : k ≠ 0 := hk.ne'
  have hd1 : Metric.IsPMetric 1 (dist : X → X → ℝ) :=
    Metric.IsPMetric.of_metricSpace zero_lt_one le_rfl
  have hdp := hd1.mono hp0 hp1
  let N_k : Set X := (fun t : X ↦ k⁻¹ • t) '' N
  let o_k : X := k⁻¹ • o
  have ho_k : o_k ∈ N_k := ⟨o, ho, rfl⟩
  have hdNk : Metric.IsPMetric p (subDist (dist : X → X → ℝ) N_k) := hdp.restrict N_k
  have hdN : Metric.IsPMetric p (subDist (dist : X → X → ℝ) N) := hdp.restrict N
  have hZ : IsPBanachSpace (LipschitzFreeP p (subDist (dist : X → X → ℝ) N) ⟨o, ho⟩) p :=
    LipschitzFreeP.isPBanachSpace (o := ⟨o, ho⟩) hdN
  let e_k : N_k ≃ N :=
    { toFun := fun u ↦ ⟨k • u.1, by
        rcases u.2 with ⟨t, ht, htu⟩
        simpa [← htu, smul_smul, mul_inv_cancel₀ hk_ne] using ht⟩
      invFun := fun t ↦ ⟨k⁻¹ • t.1, t.1, t.2, rfl⟩
      left_inv := fun u ↦ Subtype.ext (by simp [smul_smul, inv_mul_cancel₀ hk_ne])
      right_inv := fun t ↦ Subtype.ext (by simp [smul_smul, mul_inv_cancel₀ hk_ne]) }
  have he_k_o : e_k ⟨o_k, ho_k⟩ = ⟨o, ho⟩ := Subtype.ext <| by
    change k • (k⁻¹ • o) = o
    rw [smul_smul, mul_inv_cancel₀ hk_ne, one_smul]
  have he_k_symm_o : e_k.symm ⟨o, ho⟩ = ⟨o_k, ho_k⟩ := Subtype.ext rfl
  let Φ : LipschitzFreeP p (subDist (dist : X → X → ℝ) N_k) ⟨o_k, ho_k⟩ →ₗ[ℝ]
      LipschitzFreeP p (subDist (dist : X → X → ℝ) N) ⟨o, ho⟩ :=
    LipschitzFreeP.canonicalLinearization (o := ⟨o_k, ho_k⟩) (oN := ⟨o, ho⟩) hdNk hdN e_k
  let Ψ : LipschitzFreeP p (subDist (dist : X → X → ℝ) N) ⟨o, ho⟩ →ₗ[ℝ]
      LipschitzFreeP p (subDist (dist : X → X → ℝ) N_k) ⟨o_k, ho_k⟩ :=
    LipschitzFreeP.canonicalLinearization (o := ⟨o, ho⟩) (oN := ⟨o_k, ho_k⟩) hdN hdNk e_k.symm
  have hΦ_lip : ∀ u v : N_k, subDist dist N (e_k u) (e_k v) ≤ k * subDist dist N_k u v :=
    fun u v ↦ by
      change dist (k • u.1) (k • v.1) ≤ k * dist u.1 v.1
      rw [dist_smul₀ k u.1 v.1, Real.norm_eq_abs, abs_of_pos hk]
  have hΨ_lip : ∀ u v : N, subDist dist N_k (e_k.symm u) (e_k.symm v) ≤
      k⁻¹ * subDist dist N u v := fun u v ↦ by
    change dist (k⁻¹ • u.1) (k⁻¹ • v.1) ≤ k⁻¹ * dist u.1 v.1
    rw [dist_smul₀ k⁻¹ u.1 v.1, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk)]
  have hΨΦ : Ψ.comp Φ = LinearMap.id := by
    rw [← LipschitzFreeP.canonicalLinearization_comp (o := ⟨o_k, ho_k⟩) (oN := ⟨o, ho⟩)
        (oP := ⟨o_k, ho_k⟩) hdNk hdN hdNk he_k_o he_k_symm_o
        ⟨k, MeasureTheory.QuasiMetric.isDistLipschitzWith_iff.mpr ⟨hk.le, hΦ_lip⟩⟩
        ⟨k⁻¹, MeasureTheory.QuasiMetric.isDistLipschitzWith_iff.mpr
          ⟨(inv_pos.mpr hk).le, hΨ_lip⟩⟩,
      show (e_k.symm ∘ e_k : N_k → N_k) = id from funext e_k.symm_apply_apply,
      LipschitzFreeP.canonicalLinearization_id]
  have hΦ_le : ∀ w : LipschitzFreeP p (subDist (dist : X → X → ℝ) N_k) ⟨o_k, ho_k⟩,
      ‖Φ w‖ ≤ k * ‖w‖ :=
    LipschitzFreeP.norm_canonicalLinearization_le (o := ⟨o_k, ho_k⟩) (oN := ⟨o, ho⟩)
      hdNk hdN hk.le hΦ_lip
  have hΨ_le : ∀ z : LipschitzFreeP p (subDist (dist : X → X → ℝ) N) ⟨o, ho⟩,
      ‖Ψ z‖ ≤ k⁻¹ * ‖z‖ :=
    LipschitzFreeP.norm_canonicalLinearization_le (o := ⟨o, ho⟩) (oN := ⟨o_k, ho_k⟩)
      hdN hdNk (inv_pos.mpr hk).le hΨ_lip
  have hΦ_norm : ∀ w, ‖Φ w‖ = k * ‖w‖ := fun w ↦ by
    refine le_antisymm (hΦ_le w) ?_
    have hw_le : ‖w‖ ≤ k⁻¹ * ‖Φ w‖ := by
      have h := hΨ_le (Φ w)
      rwa [← LinearMap.comp_apply, hΨΦ, LinearMap.id_apply] at h
    calc k * ‖w‖ ≤ k * (k⁻¹ * ‖Φ w‖) := mul_le_mul_of_nonneg_left hw_le hk.le
      _ = ‖Φ w‖ := by rw [← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul]
  refine ⟨k⁻¹ • Φ, IsLinearIsomorphicEmbeddingWith.isometry fun w ↦ ?_⟩
  simp only [LinearMap.smul_apply, hZ.norm_smul, abs_of_pos (inv_pos.mpr hk),
    hΦ_norm w, ← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]

private lemma exists_submodule_embedding_net_aux {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {b : ℝ} (hb0 : 0 < b) {N : Set X} (hb : ∀ x : X, Metric.infDist x N ≤ b)
    {o : X} (ho : o ∈ N) (F : Submodule ℝ (LipschitzFreeP p (dist : X → X → ℝ) 0))
    [FiniteDimensional ℝ F] :
    ∃ T : F →ₗ[ℝ] LipschitzFreeP p (subDist (dist : X → X → ℝ) N) ⟨o, ho⟩,
      IsSubmoduleLinearEmbeddingWith (2 * Metric.IsRealTree.bimaTreeExtensionConst p) F T := by
  classical
  have hd1 : Metric.IsPMetric 1 (dist : X → X → ℝ) :=
    Metric.IsPMetric.of_metricSpace zero_lt_one le_rfl
  have hdp := hd1.mono hp0 hp1
  let Y := LipschitzFreeP p (dist : X → X → ℝ) 0
  have hY : IsPBanachSpace Y p := LipschitzFreeP.isPBanachSpace (o := (0 : X)) hdp
  obtain ⟨B, δ, hδ_pos, hpert⟩ := hY.exists_submodule_two_isomorphic_perturbation F
  let n : ℕ := Module.finrank ℝ F
  have hδ_half : 0 < (δ ^ p / 2) ^ (1 / p) := Real.rpow_pos_of_pos (by positivity) _
  choose μ hμ using fun i : Fin n ↦
    LipschitzFreeP.dense_range_ofMolecular hdp (B i : Y) _ hδ_half
  let S : Fin n → Finset {x : X // x ≠ 0} := fun i ↦ (μ i).toFinsupp.support
  let c : ∀ i : Fin n, {x : X // x ≠ 0} → ℝ := fun i u ↦ (μ i).toFinsupp u
  let M : ℝ := 1 + ∑ i : Fin n,
    ((∑ u ∈ S i, |c i u| ^ p) * (2 * b) ^ p + |∑ u ∈ S i, c i u| ^ p * ‖o‖ ^ p)
  have hM_pos : 0 < M := by
    refine lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ ?_))
    positivity
  obtain ⟨k, hk_gt⟩ := exists_nat_gt ((2 * M / δ ^ p) ^ (1 / p))
  have hk_pos_real : 0 < (k : ℝ) :=
    lt_trans (Real.rpow_pos_of_pos (by positivity) _) hk_gt
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos_real.ne'
  have hM_div : M / (k : ℝ) ^ p < δ ^ p / 2 := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_pos_of_pos (by positivity) _).le hk_gt hp0
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
    rw [div_lt_iff₀ (Real.rpow_pos_of_pos hk_pos_real p)]
    have hmul := mul_lt_mul_of_pos_left hpow (by positivity : 0 < δ ^ p / 2)
    have hrhs : δ ^ p / 2 * (2 * M / δ ^ p) = M := by
      have hdp0 : δ ^ p ≠ 0 := (Real.rpow_pos_of_pos hδ_pos p).ne'
      field_simp
    linarith
  let scaleInv : X → X := fun t ↦ (k : ℝ)⁻¹ • t
  let N_k : Set X := scaleInv '' N
  let o_k : X := scaleInv o
  have ho_k : o_k ∈ N_k := ⟨o, ho, rfl⟩
  choose z_near hzN hz_dist using fun x : X ↦ (Metric.infDist_lt_iff ⟨o, ho⟩).mp
    (lt_of_le_of_lt (hb ((k : ℝ) • x)) (by linarith : b < 2 * b))
  let y : X → X := fun x ↦ scaleInv (z_near x)
  have hy_mem : ∀ x : X, y x ∈ N_k := fun x ↦ ⟨z_near x, hzN x, rfl⟩
  have hdist_y : ∀ x : X, dist x (y x) ≤ (2 * b) / k := fun x ↦ by
    have hdiff : x - y x = (k : ℝ)⁻¹ • ((k : ℝ) • x - z_near x) := by
      dsimp only [y, scaleInv]
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hk_ne, one_smul]
    calc dist x (y x) = ‖x - y x‖ := dist_eq_norm x (y x)
      _ = ‖(k : ℝ)⁻¹ • ((k : ℝ) • x - z_near x)‖ := by rw [hdiff]
      _ = (k : ℝ)⁻¹ * dist ((k : ℝ) • x) (z_near x) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos_real), dist_eq_norm]
      _ ≤ (k : ℝ)⁻¹ * (2 * b) :=
          mul_le_mul_of_nonneg_left (hz_dist x).le (inv_pos.mpr hk_pos_real).le
      _ = (2 * b) / k := by rw [inv_mul_eq_div]
  let b'' : Fin n → Y := fun i ↦ ∑ u ∈ S i, c i u •
    ((LipschitzFreeP.delta (y u.1) : Y) - (LipschitzFreeP.delta o_k : Y))
  have hb''_close : ∀ i : Fin n, ‖(B i : Y) - b'' i‖ < δ := fun i ↦ by
    have hμ_eq : LipschitzFreeP.ofMolecular (μ i) =
        ∑ u ∈ S i, c i u • (LipschitzFreeP.delta u.1 : Y) := by
      conv_lhs => rw [← (μ i).sum_toFinsupp_support_delta, map_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [map_smul, LipschitzFreeP.ofMolecular_delta]
    have hdiff_split : LipschitzFreeP.ofMolecular (μ i) - b'' i =
        (∑ u ∈ S i, c i u • ((LipschitzFreeP.delta u.1 : Y) - (LipschitzFreeP.delta (y u.1) : Y))) +
          (∑ u ∈ S i, c i u) • (LipschitzFreeP.delta o_k : Y) := by
      rw [hμ_eq, Finset.sum_smul]
      simp only [b'', ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [smul_sub, smul_sub]; abel
    have hterm1 : ‖∑ u ∈ S i, c i u • ((LipschitzFreeP.delta u.1 : Y) -
        (LipschitzFreeP.delta (y u.1) : Y))‖ ^ p ≤
          (∑ u ∈ S i, |c i u| ^ p) * ((2 * b) / k) ^ p := by
      refine (hY.norm_sum_rpow_le (S i) _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [hY.norm_smul, LipschitzFreeP.norm_delta_sub hdp u.1 (y u.1),
        Real.mul_rpow (abs_nonneg _) dist_nonneg]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (hdist_y u.1) hp0.le) (Real.rpow_nonneg (abs_nonneg _) p)
    have hterm2 : ‖(∑ u ∈ S i, c i u) • (LipschitzFreeP.delta o_k : Y)‖ ^ p ≤
        |∑ u ∈ S i, c i u| ^ p * (‖o‖ / k) ^ p := by
      rw [hY.norm_smul, LipschitzFreeP.norm_delta hdp o_k, dist_zero_right]
      have ho_norm : ‖o_k‖ = ‖o‖ / k := by
        simp only [o_k, scaleInv, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hk_pos_real), inv_mul_eq_div]
      rw [ho_norm, Real.mul_rpow (abs_nonneg _) (div_nonneg (norm_nonneg o) hk_pos_real.le)]
    have hμ_b''_pow : ‖LipschitzFreeP.ofMolecular (μ i) - b'' i‖ ^ p ≤ M / (k : ℝ) ^ p := by
      calc ‖LipschitzFreeP.ofMolecular (μ i) - b'' i‖ ^ p
          ≤ ‖∑ u ∈ S i, c i u • ((LipschitzFreeP.delta u.1 : Y) -
                (LipschitzFreeP.delta (y u.1) : Y))‖ ^ p +
              ‖(∑ u ∈ S i, c i u) • (LipschitzFreeP.delta o_k : Y)‖ ^ p := by
            rw [hdiff_split]; exact hY.norm_add_rpow_le _ _
        _ ≤ (∑ u ∈ S i, |c i u| ^ p) * ((2 * b) / k) ^ p +
              |∑ u ∈ S i, c i u| ^ p * (‖o‖ / k) ^ p :=
            add_le_add hterm1 hterm2
        _ = ((∑ u ∈ S i, |c i u| ^ p) * (2 * b) ^ p + |∑ u ∈ S i, c i u| ^ p * ‖o‖ ^ p) /
              (k : ℝ) ^ p := by
            rw [Real.div_rpow (by linarith : 0 ≤ 2 * b) hk_pos_real.le,
              Real.div_rpow (norm_nonneg o) hk_pos_real.le]; ring
        _ ≤ M / (k : ℝ) ^ p := by
            refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hk_pos_real.le p)
            have hi_le : (∑ u ∈ S i, |c i u| ^ p) * (2 * b) ^ p +
                  |∑ u ∈ S i, c i u| ^ p * ‖o‖ ^ p ≤
                ∑ j : Fin n,
                  ((∑ u ∈ S j, |c j u| ^ p) * (2 * b) ^ p +
                    |∑ u ∈ S j, c j u| ^ p * ‖o‖ ^ p) :=
              Finset.single_le_sum
                (f := fun j : Fin n ↦
                  (∑ u ∈ S j, |c j u| ^ p) * (2 * b) ^ p + |∑ u ∈ S j, c j u| ^ p * ‖o‖ ^ p)
                (fun j _ ↦ by positivity) (Finset.mem_univ i)
            dsimp only [M]; linarith
    have hBμ_pow : ‖(B i : Y) - LipschitzFreeP.ofMolecular (μ i)‖ ^ p < δ ^ p / 2 := by
      have hlt := Real.rpow_lt_rpow (hY.norm_nonneg _) (hμ i) hp0
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one] at hlt
    have htotal_pow : ‖(B i : Y) - b'' i‖ ^ p < δ ^ p := by
      rw [show (B i : Y) - b'' i = ((B i : Y) - LipschitzFreeP.ofMolecular (μ i)) +
        (LipschitzFreeP.ofMolecular (μ i) - b'' i) by abel]
      have htri := hY.norm_add_rpow_le ((B i : Y) - LipschitzFreeP.ofMolecular (μ i))
        (LipschitzFreeP.ofMolecular (μ i) - b'' i)
      linarith [hBμ_pow, hμ_b''_pow, hM_div]
    have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg (hY.norm_nonneg _) p) htotal_pow
      (one_div_pos.mpr hp0)
    rwa [← Real.rpow_mul (hY.norm_nonneg _), ← Real.rpow_mul hδ_pos.le,
      mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at hlt
  obtain ⟨_, hT0_emb, _⟩ := hpert b'' hb''_close
  let Z_k := LipschitzFreeP p (subDist (dist : X → X → ℝ) N_k) ⟨o_k, ho_k⟩
  let z_k : Fin n → Z_k := fun i ↦
    ∑ u ∈ S i, c i u • (LipschitzFreeP.delta ⟨y u.1, hy_mem u.1⟩ : Z_k)
  let T_k : F →ₗ[ℝ] Z_k := B.constr ℝ z_k
  let L_inc := LipschitzFreeP.inclusionLinearization hdp N_k ho_k
  let cr := (LipschitzFreeP.changeRoot (o := (0 : X)) hdp o_k).toLinearMap
  have hcomm : L_inc.comp T_k = cr.comp (B.constr ℝ b'') := by
    refine B.ext fun i ↦ ?_
    simp only [LinearMap.comp_apply, Module.Basis.constr_basis, T_k, z_k, b'', cr, L_inc,
      LinearEquiv.coe_coe, map_sum, map_smul, LipschitzFreeP.inclusionLinearization_delta,
      LipschitzFreeP.changeRoot_delta_sub]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [LipschitzFreeP.delta_root (o := o_k), sub_zero]
  have hAm_Nk : IsPAmenableWith p (dist : X → X → ℝ) N_k
      (Metric.IsRealTree.bimaTreeExtensionConst p) :=
    isPAmenableWith_of_metricSpace hp0 hp1 hd1 N_k
  let C_p := Metric.IsRealTree.bimaTreeExtensionConst p
  have hC_p : 0 < C_p := Metric.IsRealTree.bimaTreeExtensionConst_pos p
  obtain ⟨a₀, β₀, ha₀, hβ₀, hba₀, hT0_bounds⟩ :=
    isSubmoduleLinearEmbeddingWith_iff.mp hT0_emb
  have hT_k_emb : IsSubmoduleLinearEmbeddingWith (2 * C_p) F T_k := by
    rw [isSubmoduleLinearEmbeddingWith_iff]
    refine ⟨a₀, C_p * β₀, ha₀, mul_pos hC_p hβ₀, ?_, fun x ↦ ?_⟩
    · calc C_p * β₀ / a₀ = C_p * (β₀ / a₀) := by ring
        _ ≤ C_p * 2 := mul_le_mul_of_nonneg_left hba₀ hC_p.le
        _ = 2 * C_p := mul_comm _ _
    · have hcr_norm : ‖L_inc (T_k x)‖ = ‖B.constr ℝ b'' x‖ := by
        have h1 : L_inc (T_k x) = cr (B.constr ℝ b'' x) := LinearMap.congr_fun hcomm x
        rw [h1]
        exact LipschitzFreeP.norm_changeRoot hdp o_k (B.constr ℝ b'' x)
      have hT0x := hT0_bounds x
      rw [← hcr_norm] at hT0x
      refine ⟨hT0x.1.trans (LipschitzFreeP.norm_inclusionLinearization_le hdp N_k ho_k (T_k x)), ?_⟩
      exact (hAm_Nk.bound hdp ho_k (T_k x)).trans
        ((mul_le_mul_of_nonneg_left hT0x.2 hC_p.le).trans_eq (by ring))
  obtain ⟨Φ_iso, hΦ_iso_emb⟩ := lipschitzFreeP_scaled_embedding hp0 hp1 hk_pos_real N ho
  refine ⟨Φ_iso.comp T_k, ?_⟩
  simpa only [mul_one] using hT_k_emb.comp hΦ_iso_emb

/-- Second direction of `prop:nets`: for any `b`-dense subset `N` (`o ∈ N`,
`∀ x, Metric.infDist x N ≤ b`) of a real normed space `X` and `p ∈ (0, 1]`, `F_p(X)` is crudely
finitely representable in `F_p(N)` (generalizing the infinite-dimensional Banach space hypotheses of
the source). -/
theorem isCrudelyFinitelyRepresentable_lipschitzFreeP_space_net {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {b : ℝ} (hb0 : 0 < b) {N : Set X} (hb : ∀ x : X, Metric.infDist x N ≤ b)
    {o : X} (ho : o ∈ N) :
    IsCrudelyFinitelyRepresentable
      (LipschitzFreeP p (dist : X → X → ℝ) 0)
      (LipschitzFreeP p (subDist (dist : X → X → ℝ) N) ⟨o, ho⟩) := by
  rw [isCrudelyFinitelyRepresentable_iff]
  refine ⟨2 * Metric.IsRealTree.bimaTreeExtensionConst p, ?_, fun F _ ↦
    exists_submodule_embedding_net_aux hp0 hp1 hb0 hb ho F⟩
  linarith [Metric.IsRealTree.one_le_bimaTreeExtensionConst hp0]

end NetsProposition

/-! ### 5. Counterexample to the Unlabelled Remark (`pNorm_arxiv.tex:734–736`) -/

section UnitIntervalRemarkCounterexample

/-- On the snowflaked unit interval `T = [0, 1]` equipped with `d(x, y) = |x - y| ^ (1 / p)`
(`0 < p ≤ 1`), the non-trivial strict subinterval `S = [0, 1 / 2]` admits the `1`-Lipschitz
retraction `x ↦ min x (1 / 2)` onto `S`, so `S` is both `1`-`p`-amenable (`IsPAmenableWith p d S 1`)
and norm-`1` complemented in `F_p(T)` for every basepoint `o ∈ S`. This refutes the unlabelled
`remark` at `pNorm_arxiv.tex:734–736`. -/
theorem isPAmenableWith_one_subinterval_unitInterval_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    let d : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ := fun x y ↦ |x.1 - y.1| ^ (1 / p)
    let S : Set (Set.Icc (0 : ℝ) 1) := {x | x.1 ≤ 1 / 2}
    S.Nontrivial ∧ S ≠ Set.univ ∧ IsPAmenableWith p d S 1 ∧
      ∀ (hd : Metric.IsPMetric p d) {o : Set.Icc (0 : ℝ) 1} (ho : o ∈ S),
        ∃ P : LipschitzFreeP p d o →ₗ[ℝ] LipschitzFreeP p (subDist d S) ⟨o, ho⟩,
          P.comp (LipschitzFreeP.inclusionLinearization hd S ho) = LinearMap.id ∧
            ∀ w : LipschitzFreeP p d o, ‖P w‖ ≤ ‖w‖ := by
  intro d S
  have hd : Metric.IsPMetric p d :=
    (Metric.isPMetric_abs_rpow_inv hp0 hp1).comp_injective Subtype.val_injective
  have hS_ne : S.Nontrivial :=
    ⟨⟨0, by norm_num⟩, by change (0 : ℝ) ≤ 1 / 2; norm_num,
      ⟨1 / 2, by norm_num⟩, by change (1 / 2 : ℝ) ≤ 1 / 2; norm_num,
      fun h ↦ by norm_num [Subtype.ext_iff] at h⟩
  have hS_univ : S ≠ Set.univ := fun h ↦ by
    have hmem : (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈ S := h ▸ Set.mem_univ _
    change (1 : ℝ) ≤ 1 / 2 at hmem
    norm_num at hmem
  let r : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨min x.1 (1 / 2), le_min x.2.1 (by norm_num), (min_le_left _ _).trans x.2.2⟩
  have hr_ret : Metric.IsSetRetraction S r := Metric.isSetRetraction_iff.mpr
    ⟨fun x ↦ by dsimp only [S, r]; exact min_le_right x.1 (1 / 2 : ℝ),
      fun x hx ↦ by dsimp only [S] at hx; exact Subtype.ext (min_eq_left hx)⟩
  have hr_lip : ∀ x y : Set.Icc (0 : ℝ) 1, d (r x) (r y) ≤ 1 * d x y := fun x y ↦ by
    rw [one_mul]
    have hmin : |min x.1 (1 / 2) - min y.1 (1 / 2)| ≤ |x.1 - y.1| := by
      have h := abs_min_sub_min_le_max (1 / 2) x.1 (1 / 2) y.1
      have h1 : |min x.1 (1 / 2) - min y.1 (1 / 2)| =
          |min (1 / 2) x.1 - min (1 / 2) y.1| := by simp only [min_comm]
      rw [h1]
      refine h.trans (max_le ?_ le_rfl)
      simp only [sub_self, abs_zero, abs_nonneg]
    exact Real.rpow_le_rpow (abs_nonneg _) hmin (one_div_pos.mpr hp0).le
  have hproj : ∀ (hd' : Metric.IsPMetric p d) {o : Set.Icc (0 : ℝ) 1} (ho : o ∈ S),
      ∃ P : LipschitzFreeP p d o →ₗ[ℝ] LipschitzFreeP p (subDist d S) ⟨o, ho⟩,
        P.comp (LipschitzFreeP.inclusionLinearization hd' S ho) = LinearMap.id ∧
          ∀ w : LipschitzFreeP p d o, ‖P w‖ ≤ ‖w‖ := by
    intro hd' o ho
    obtain ⟨P, hcomp, hPnorm, _, _⟩ :=
      LipschitzFreeP.bound_of_isSetRetraction hd' S ho zero_le_one hr_ret hr_lip
    exact ⟨P, hcomp, fun w ↦ by simpa only [one_mul] using hPnorm w⟩
  have hAm : IsPAmenableWith p d S 1 := by
    refine isPAmenableWith_iff.mpr ⟨hd, zero_le_one, fun o ho z ↦ ?_⟩
    rw [one_mul]
    obtain ⟨_, _, _, hbound, _⟩ :=
      LipschitzFreeP.bound_of_isSetRetraction hd S ho zero_le_one hr_ret hr_lip
    simpa only [one_mul] using hbound z
  exact ⟨hS_ne, hS_univ, hAm, hproj⟩

/-- Formal refutation of the unlabelled `remark` (`pNorm_arxiv.tex:734–736`, `arXiv:2311.02920v1`),
under standard Lean axioms: for `T = ([0, 1], |·| ^ (1 / p))` (`0 < p < 1`), it is false that no
nontrivial proper subset `S ⊂ T` is complementably `p`-amenable in `T`. -/
theorem not_unitInterval_rpow_no_complementably_pAmenable :
    ¬ ∀ {p : ℝ}, 0 < p → p < 1 →
      ∀ S : Set (Set.Icc (0 : ℝ) 1), S.Nontrivial → S ≠ Set.univ →
        ¬ ∃ (C : ℝ) (hd : Metric.IsPMetric p
            (fun x y : Set.Icc (0 : ℝ) 1 ↦ |x.1 - y.1| ^ (1 / p))),
          IsPAmenableWith p (fun x y : Set.Icc (0 : ℝ) 1 ↦ |x.1 - y.1| ^ (1 / p)) S C ∧
            ∀ {o : Set.Icc (0 : ℝ) 1} (ho : o ∈ S),
              ∃ P : LipschitzFreeP p
                  (fun x y : Set.Icc (0 : ℝ) 1 ↦ |x.1 - y.1| ^ (1 / p)) o →ₗ[ℝ]
                  LipschitzFreeP p
                    (subDist (fun x y : Set.Icc (0 : ℝ) 1 ↦ |x.1 - y.1| ^ (1 / p)) S) ⟨o, ho⟩,
                P.comp (LipschitzFreeP.inclusionLinearization hd S ho) = LinearMap.id ∧
                  ∀ w, ‖P w‖ ≤ C * ‖w‖ := by
  intro hall
  obtain ⟨hS_ne, hS_univ, hAm, hproj⟩ :=
    isPAmenableWith_one_subinterval_unitInterval_rpow (p := 1 / 2) (by norm_num) (by norm_num)
  have hd : Metric.IsPMetric (1 / 2 : ℝ)
      (fun x y : Set.Icc (0 : ℝ) 1 ↦ |x.1 - y.1| ^ (1 / (1 / 2 : ℝ))) :=
    (Metric.isPMetric_abs_rpow_inv (by norm_num) (by norm_num)).comp_injective Subtype.val_injective
  refine hall (p := 1 / 2) (by norm_num) (by norm_num)
    {x : Set.Icc (0 : ℝ) 1 | x.1 ≤ 1 / 2} hS_ne hS_univ ⟨1, hd, hAm, fun ho ↦ ?_⟩
  obtain ⟨P, hcomp, hPnorm⟩ := hproj hd ho
  exact ⟨P, hcomp, fun w ↦ (hPnorm w).trans (by rw [one_mul])⟩

end UnitIntervalRemarkCounterexample

end Papers.arxiv_2311_02920
