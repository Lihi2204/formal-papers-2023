module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Berger, Paul Seymour, "Bounded diameter
   tree-decompositions", arXiv:2306.13282, https://arxiv.org/abs/2306.13282v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic
public import PaperLib.Optimization.Combinatorial.SpanningTree
public import PaperLib.Topology.MetricSpace.QuasiIsometry

import PaperLib.Combinatorics.SimpleGraph.SubtreeHull
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Additive Distortion, Quasi-Isometries, Bottleneck Constant, McCarty-Width, and Cycle-Distortion

This module establishes the metric, quasi-isometric, separator, and spanning-subtree parameters
for Eli Berger and Paul Seymour's *Bounded diameter tree-decompositions* (`arXiv:2306.13282`):

1. **Additive distortion and $\mathrm{ad}(G)$ (`main.tex:210–216`)**:
   - `Papers.arxiv_2306_13282.edistNatDiff`,
     `Papers.arxiv_2306_13282.additiveDistortion`, `Papers.arxiv_2306_13282.ad`: extended
     absolute distance difference $|a - b| \in \mathbb{N}_\infty$, additive distortion into a tree,
     and the minimum additive distortion $\mathrm{ad}(G) \in \mathbb{N}_\infty$.
2. **Graph quasi-isometries (`main.tex:225–235`, `650–653`)**:
   - `Papers.arxiv_2306_13282.IsGraphQuasiIsometry`,
     `Papers.arxiv_2306_13282.isGraphQuasiIsometry_iff_of_connected`,
     `Papers.arxiv_2306_13282.isGraphQuasiIsometry_iff_metric_isQuasiIsometry`,
     `Papers.arxiv_2306_13282.isGraphQuasiIsometry_iff_metric_isQuasiIsometry_of_connected`,
     `Papers.arxiv_2306_13282.IsGraphQuasiIsometry.connected_of_isTree`,
     `Papers.arxiv_2306_13282.ad_le_of_isGraphQuasiIsometry_one`: $(L, C)$-quasi-isometries
     between arbitrary simple graphs (explicitly guarding `G.dist` / `H.dist` by reachability),
     connected-graph reduction and bridge to `Metric.IsQuasiIsometry` on
     `SimpleGraph.WithGraphDist`, connectedness transfer from trees, and $(1, k)$-quasi-isometry
     bounds on $\mathrm{ad}(G)$.
3. **Bottleneck constant (`main.tex:663–666`)**:
   - `Papers.arxiv_2306_13282.HasBottleneckConstantLe`,
     `Papers.arxiv_2306_13282.bottleneckConstant`: midpoint-to-path distance condition for
     even-length geodesics, finite `dist` and arbitrary-walk equivalences, and
     `Papers.arxiv_2306_13282.bottleneckConstant_eq_zero_of_isAcyclic`.
4. **McCarty-width $\mathrm{mcw}(G)$ (`main.tex:250–254`, `720–724`)**:
   - `Papers.arxiv_2306_13282.mem_metricBall_iff_dist`,
     `Papers.arxiv_2306_13282.preconnected_induce_metricBall_of_isTree`,
     `Papers.arxiv_2306_13282.SeparatesInCompl`,
     `Papers.arxiv_2306_13282.HasMcCartyWidthLe`, `Papers.arxiv_2306_13282.mcw`: closed
     metric balls $B_G(x, k)$ (reusing `SimpleGraph.metricBall`), vertex-set separation in
     $G \setminus X$, equivalence with induced-complement connected components, and
     $\mathrm{mcw}(G) \in \mathbb{N}_\infty$.
5. **Spanning subtrees and cycle-distortion (`main.tex:758–765`)**:
   - `Papers.arxiv_2306_13282.IsSpanningSubtree`, `Papers.arxiv_2306_13282.cycleDistortion`,
     with bridges to `SimpleGraph.IsSpanningTree` and `SimpleGraph.SpanningTree`: spanning tree
     subgraphs $T \le G$ and edge-endpoint tree distance
     $\sup_{uv \in E(G)} d_T(u, v) \in \mathbb{N}_\infty$.
6. **Concrete `[Nontrivial]` witnesses**: positive and negative witnesses on `Fin 3` and `Fin 4`
   for `IsGraphQuasiIsometry`, `HasBottleneckConstantLe`, `HasMcCartyWidthLe`, and
   `IsSpanningSubtree`.

## Main declarations

- `Papers.arxiv_2306_13282.edistNatDiff`, `Papers.arxiv_2306_13282.additiveDistortion`,
  `Papers.arxiv_2306_13282.ad`, `Papers.arxiv_2306_13282.ad_le_natCast_iff`,
  `Papers.arxiv_2306_13282.ad_eq_zero_of_isTree`.
- `Papers.arxiv_2306_13282.IsGraphQuasiIsometry`,
  `Papers.arxiv_2306_13282.isGraphQuasiIsometry_iff_of_connected`,
  `Papers.arxiv_2306_13282.metricSpaceWithGraphDist_dist`,
  `Papers.arxiv_2306_13282.isGraphQuasiIsometry_iff_metric_isQuasiIsometry`,
  `Papers.arxiv_2306_13282.isGraphQuasiIsometry_iff_metric_isQuasiIsometry_of_connected`,
  `Papers.arxiv_2306_13282.IsGraphQuasiIsometry.connected_of_isTree`,
  `Papers.arxiv_2306_13282.ad_le_of_isGraphQuasiIsometry_one`.
- `Papers.arxiv_2306_13282.HasBottleneckConstantLe`,
  `Papers.arxiv_2306_13282.bottleneckConstant`,
  `Papers.arxiv_2306_13282.hasBottleneckConstantLe_iff_dist`,
  `Papers.arxiv_2306_13282.hasBottleneckConstantLe_iff_forall_walk`,
  `Papers.arxiv_2306_13282.bottleneckConstant_eq_zero_of_isAcyclic`.
- `Papers.arxiv_2306_13282.mem_metricBall_iff_dist`,
  `Papers.arxiv_2306_13282.preconnected_induce_metricBall_of_isTree`,
  `Papers.arxiv_2306_13282.SeparatesInCompl`,
  `Papers.arxiv_2306_13282.HasMcCartyWidthLe`,
  `Papers.arxiv_2306_13282.hasMcCartyWidthLe_iff_induce_compl`,
  `Papers.arxiv_2306_13282.mcw`.
- `Papers.arxiv_2306_13282.IsSpanningSubtree`,
  `Papers.arxiv_2306_13282.isSpanningSubtree_iff_isSpanningTree_edgeSet`,
  `Papers.arxiv_2306_13282.IsSpanningSubtree.toSpanningTree`,
  `Papers.arxiv_2306_13282.isSpanningSubtree_of_spanningTree`,
  `Papers.arxiv_2306_13282.isSpanningSubtree_iff_exists_spanningTree`,
  `Papers.arxiv_2306_13282.isSpanningSubtree_iff_nonempty_spanningTree`,
  `Papers.arxiv_2306_13282.cycleDistortion`.

## Source correspondence

- `main.tex` (Section 1, lines 210–216):
  `Papers.arxiv_2306_13282.edistNatDiff`, `Papers.arxiv_2306_13282.additiveDistortion`,
  `Papers.arxiv_2306_13282.ad`, `Papers.arxiv_2306_13282.ad_le_natCast_iff`,
  `Papers.arxiv_2306_13282.ad_eq_zero_of_isTree`.
- `main.tex` (Section 1, lines 225–235; Section 5, lines 650–653):
  `Papers.arxiv_2306_13282.IsGraphQuasiIsometry`,
  `Papers.arxiv_2306_13282.isGraphQuasiIsometry_iff_of_connected`,
  `Papers.arxiv_2306_13282.isGraphQuasiIsometry_iff_metric_isQuasiIsometry`,
  `Papers.arxiv_2306_13282.isGraphQuasiIsometry_iff_metric_isQuasiIsometry_of_connected`,
  `Papers.arxiv_2306_13282.IsGraphQuasiIsometry.connected_of_isTree`,
  `Papers.arxiv_2306_13282.ad_le_of_isGraphQuasiIsometry_one`.
- `main.tex` (Section 5, lines 663–666):
  `Papers.arxiv_2306_13282.HasBottleneckConstantLe`,
  `Papers.arxiv_2306_13282.bottleneckConstant`,
  `Papers.arxiv_2306_13282.hasBottleneckConstantLe_iff_dist`,
  `Papers.arxiv_2306_13282.hasBottleneckConstantLe_iff_forall_walk`,
  `Papers.arxiv_2306_13282.bottleneckConstant_eq_zero_of_isAcyclic`.
- `main.tex` (Section 1, lines 250–254; Section 6, lines 720–724):
  `SimpleGraph.metricBall`, `Papers.arxiv_2306_13282.SeparatesInCompl`,
  `Papers.arxiv_2306_13282.HasMcCartyWidthLe`,
  `Papers.arxiv_2306_13282.hasMcCartyWidthLe_iff_induce_compl`,
  `Papers.arxiv_2306_13282.mcw`.
- `main.tex` (Section 6, lines 758–765):
  `Papers.arxiv_2306_13282.IsSpanningSubtree`,
  `Papers.arxiv_2306_13282.isSpanningSubtree_iff_isSpanningTree_edgeSet`,
  `Papers.arxiv_2306_13282.IsSpanningSubtree.toSpanningTree`,
  `Papers.arxiv_2306_13282.isSpanningSubtree_iff_nonempty_spanningTree`,
  `Papers.arxiv_2306_13282.cycleDistortion`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2306_13282

open SimpleGraph

private lemma mem_sInf_set_of_sInf_le_natCast {S : Set ℕ∞} {k : ℕ} (hle : sInf S ≤ (k : ℕ∞)) :
    sInf S ∈ S := by
  refine csInf_mem ?_
  by_contra hemp
  have htop : sInf S = ⊤ := by
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, sInf_empty]
  rw [htop] at hle
  exact ENat.natCast_ne_top k (top_unique hle)

/-! ### 1. Additive Distortion and `ad(G)` -/

section AdditiveDistortion

/-- Extended absolute difference $|a - b| \in \mathbb{N}_\infty$ of two extended natural numbers,
equal to $|m - n|$ when both inputs are finite and $\top$ whenever either input is $\top$. -/
def edistNatDiff : ℕ∞ → ℕ∞ → ℕ∞
  | (m : ℕ), (n : ℕ) => (Int.natAbs ((m : ℤ) - (n : ℤ)) : ℕ∞)
  | _, _ => ⊤

/-- Definitional characterization of `edistNatDiff` on `WithTop ℕ`. -/
theorem edistNatDiff_def (a b : ℕ∞) :
    edistNatDiff a b = match a, b with
      | (m : ℕ), (n : ℕ) => (Int.natAbs ((m : ℤ) - (n : ℤ)) : ℕ∞)
      | _, _ => ⊤ := by
  unfold edistNatDiff
  rfl

/-- Evaluation of `edistNatDiff` on finite natural numbers. -/
@[simp, grind =]
theorem edistNatDiff_coe (m n : ℕ) :
    edistNatDiff (m : ℕ∞) (n : ℕ∞) = (Int.natAbs ((m : ℤ) - (n : ℤ)) : ℕ∞) := by
  unfold edistNatDiff
  rfl

/-- `edistNatDiff` with `⊤` on the left is `⊤`. -/
@[simp, grind =]
theorem edistNatDiff_top_left (b : ℕ∞) : edistNatDiff ⊤ b = ⊤ := by
  cases b <;> unfold edistNatDiff <;> rfl

/-- `edistNatDiff` with `⊤` on the right is `⊤`. -/
@[simp, grind =]
theorem edistNatDiff_top_right (a : ℕ∞) : edistNatDiff a ⊤ = ⊤ := by
  cases a <;> unfold edistNatDiff <;> rfl

/-- `edistNatDiff` of a finite natural number with itself is `0`. -/
theorem edistNatDiff_self_coe (m : ℕ) : edistNatDiff (m : ℕ∞) (m : ℕ∞) = 0 := by
  simp

/-- Symmetry of `edistNatDiff`. -/
theorem edistNatDiff_comm (a b : ℕ∞) : edistNatDiff a b = edistNatDiff b a := by
  cases a with
  | top => cases b <;> unfold edistNatDiff <;> rfl
  | coe m =>
    cases b with
    | top => unfold edistNatDiff; rfl
    | coe n =>
      simp only [edistNatDiff_coe, Nat.cast_inj]
      omega

/-- Additive distortion
$\sup_{u, v \in V} |d_G(u, v) - d_T(\phi(u), \phi(v))| \in \mathbb{N}_\infty$
of a vertex map $\phi : V \to W$ from $G$ into $T$ (`main.tex:210–213`). -/
noncomputable def additiveDistortion {V W : Type*} (G : SimpleGraph V) (T : SimpleGraph W)
    (ϕ : V → W) : ℕ∞ :=
  ⨆ (u : V) (v : V), edistNatDiff (G.edist u v) (T.edist (ϕ u) (ϕ v))

/-- Definitional expansion of `additiveDistortion`. -/
theorem additiveDistortion_def {V W : Type*} (G : SimpleGraph V) (T : SimpleGraph W) (ϕ : V → W) :
    additiveDistortion G T ϕ =
      ⨆ (u : V) (v : V), edistNatDiff (G.edist u v) (T.edist (ϕ u) (ϕ v)) := by
  unfold additiveDistortion
  rfl

/-- Upper-bound characterization of `additiveDistortion`. -/
theorem additiveDistortion_le_iff {V W : Type*} (G : SimpleGraph V) (T : SimpleGraph W)
    (ϕ : V → W) (k : ℕ∞) :
    additiveDistortion G T ϕ ≤ k ↔
      ∀ u v : V, edistNatDiff (G.edist u v) (T.edist (ϕ u) (ϕ v)) ≤ k := by
  unfold additiveDistortion
  exact iSup₂_le_iff

/-- Finite additive distortion into a preconnected graph (such as a tree) forces `G` to be
preconnected. -/
theorem preconnected_of_additiveDistortion_ne_top {V W : Type*} {G : SimpleGraph V}
    {T : SimpleGraph W} {ϕ : V → W} (h : additiveDistortion G T ϕ ≠ ⊤) :
    G.Preconnected := by
  intro u v
  by_contra hnr
  apply h
  rw [eq_top_iff, additiveDistortion_def]
  refine le_iSup₂_of_le u v ?_
  rw [edist_eq_top_of_not_reachable hnr, edistNatDiff_top_left]

/-- Finite `ℕ`-bound characterization of `additiveDistortion G T ϕ ≤ k` when `T` is a tree. -/
theorem additiveDistortion_le_natCast_iff_of_isTree {V W : Type*} {G : SimpleGraph V}
    {T : SimpleGraph W} (hT : T.IsTree) {ϕ : V → W} {k : ℕ} :
    additiveDistortion G T ϕ ≤ (k : ℕ∞) ↔
      G.Preconnected ∧
        ∀ u v : V, Int.natAbs ((G.dist u v : ℤ) - (T.dist (ϕ u) (ϕ v) : ℤ)) ≤ k := by
  refine ⟨fun hle ↦ ?_, fun ⟨hpre, hdist⟩ ↦ ?_⟩
  · have hne : additiveDistortion G T ϕ ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle
    have hpre : G.Preconnected := preconnected_of_additiveDistortion_ne_top hne
    refine ⟨hpre, fun u v ↦ ?_⟩
    have huv := (additiveDistortion_le_iff G T ϕ k).mp hle u v
    rw [← (hpre u v).coe_dist_eq_edist, ← (hT.connected (ϕ u) (ϕ v)).coe_dist_eq_edist,
      edistNatDiff_coe, Nat.cast_le] at huv
    exact huv
  · rw [additiveDistortion_le_iff]
    intro u v
    rw [← (hpre u v).coe_dist_eq_edist, ← (hT.connected (ϕ u) (ϕ v)).coe_dist_eq_edist,
      edistNatDiff_coe, Nat.cast_le]
    exact hdist u v

/-- A preconnected graph has zero additive distortion into itself under `id`. -/
theorem additiveDistortion_id_of_preconnected {V : Type*} {G : SimpleGraph V}
    (hG : G.Preconnected) :
    additiveDistortion G G id = 0 := by
  refine le_antisymm ((additiveDistortion_le_iff G G id 0).mpr fun u v ↦ ?_) bot_le
  simp only [id_eq]
  rw [← (hG u v).coe_dist_eq_edist, edistNatDiff_self_coe]

end AdditiveDistortion

section AdditiveDistortionParam

universe u

/-- Minimum additive distortion $\mathrm{ad}(G) \in \mathbb{N}_\infty$ of $G$ over all trees $T$
(in the same universe) and maps $\phi : V \to W$ (`main.tex:214–215`). -/
noncomputable def ad {V : Type u} (G : SimpleGraph V) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ (W : Type u) (T : SimpleGraph W), T.IsTree ∧
    ∃ ϕ : V → W, additiveDistortion G T ϕ ≤ k}

/-- Definitional expansion of `ad`. -/
theorem ad_def {V : Type u} (G : SimpleGraph V) :
    ad G = sInf {k : ℕ∞ | ∃ (W : Type u) (T : SimpleGraph W), T.IsTree ∧
      ∃ ϕ : V → W, additiveDistortion G T ϕ ≤ k} := by
  unfold ad
  rfl

/-- Any map $\phi : V \to W$ into a tree $T$ upper-bounds `ad G` by `additiveDistortion G T ϕ`. -/
theorem ad_le_of_isTree {V W : Type u} (G : SimpleGraph V) {T : SimpleGraph W} (hT : T.IsTree)
    (ϕ : V → W) : ad G ≤ additiveDistortion G T ϕ := by
  rw [ad_def]
  exact csInf_le (OrderBot.bddBelow _) ⟨W, T, hT, ϕ, le_rfl⟩

/-- Exact finite-bound characterization of `ad G ≤ (k : ℕ∞)` (`ℕ∞` is well-founded, so the
infimum over trees is attained whenever finite). -/
theorem ad_le_natCast_iff {V : Type u} (G : SimpleGraph V) (k : ℕ) :
    ad G ≤ (k : ℕ∞) ↔ ∃ (W : Type u) (T : SimpleGraph W), T.IsTree ∧
      ∃ ϕ : V → W, additiveDistortion G T ϕ ≤ (k : ℕ∞) := by
  refine ⟨fun hle ↦ ?_, fun ⟨W, T, hT, ϕ, h⟩ ↦ (ad_le_of_isTree G hT ϕ).trans h⟩
  rw [ad_def] at hle
  obtain ⟨W, T, hT, ϕ, hϕ⟩ := mem_sInf_set_of_sInf_le_natCast hle
  exact ⟨W, T, hT, ϕ, hϕ.trans hle⟩

/-- Every tree has additive distortion parameter $\mathrm{ad}(T) = 0$. -/
theorem ad_eq_zero_of_isTree {V : Type u} {G : SimpleGraph V} (hG : G.IsTree) : ad G = 0 := by
  refine le_antisymm ?_ bot_le
  exact (ad_le_of_isTree G hG id).trans
    (additiveDistortion_id_of_preconnected hG.connected.preconnected).le

/-- A graph that is not preconnected has $\mathrm{ad}(G) = \top$ (`main.tex:215`). -/
theorem ad_eq_top_of_not_preconnected {V : Type u} {G : SimpleGraph V} (hG : ¬ G.Preconnected) :
    ad G = ⊤ := by
  rw [ad_def, eq_top_iff]
  refine le_sInf fun k ⟨W, T, _, ϕ, hk⟩ ↦ ?_
  by_contra hktop
  have hk_ne : k ≠ ⊤ := fun hk_eq ↦ hktop (hk_eq ▸ le_rfl)
  exact hG (preconnected_of_additiveDistortion_ne_top (ne_top_of_le_ne_top hk_ne hk))

end AdditiveDistortionParam

/-! ### 2. Graph Quasi-Isometries -/

section GraphQuasiIsometry

/-- A map $\phi : V \to W$ between simple graphs $G$ and $H$ is an $(L, C)$-quasi-isometry
(`main.tex:225–233`) if $L \ge 1$, $C \ge 0$, $\phi$ preserves and reflects reachability while
satisfying $\frac{1}{L} d_G(u, v) - C \le d_H(\phi(u), \phi(v)) \le L d_G(u, v) + C$ on reachable
pairs, and every vertex $y \in W$ lies at finite $H$-distance at most $C$ from some $\phi(v)$. -/
def IsGraphQuasiIsometry {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (L C : ℝ) (ϕ : V → W) : Prop :=
  1 ≤ L ∧ 0 ≤ C ∧
    (∀ u v : V, (G.Reachable u v ↔ H.Reachable (ϕ u) (ϕ v)) ∧
      (G.Reachable u v →
        (G.dist u v : ℝ) / L - C ≤ (H.dist (ϕ u) (ϕ v) : ℝ) ∧
          (H.dist (ϕ u) (ϕ v) : ℝ) ≤ L * (G.dist u v : ℝ) + C)) ∧
    (∀ y : W, ∃ v : V, H.Reachable (ϕ v) y ∧ (H.dist (ϕ v) y : ℝ) ≤ C)

/-- Definitional expansion of `IsGraphQuasiIsometry`. -/
theorem isGraphQuasiIsometry_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (L C : ℝ) (ϕ : V → W) :
    IsGraphQuasiIsometry G H L C ϕ =
      (1 ≤ L ∧ 0 ≤ C ∧
        (∀ u v : V, (G.Reachable u v ↔ H.Reachable (ϕ u) (ϕ v)) ∧
          (G.Reachable u v →
            (G.dist u v : ℝ) / L - C ≤ (H.dist (ϕ u) (ϕ v) : ℝ) ∧
              (H.dist (ϕ u) (ϕ v) : ℝ) ≤ L * (G.dist u v : ℝ) + C)) ∧
        (∀ y : W, ∃ v : V, H.Reachable (ϕ v) y ∧ (H.dist (ϕ v) y : ℝ) ≤ C)) := by
  unfold IsGraphQuasiIsometry
  rfl

/-- Characterization of `IsGraphQuasiIsometry`. -/
@[simp, grind =]
theorem isGraphQuasiIsometry_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {L C : ℝ} {ϕ : V → W} :
    IsGraphQuasiIsometry G H L C ϕ ↔
      1 ≤ L ∧ 0 ≤ C ∧
        (∀ u v : V, (G.Reachable u v ↔ H.Reachable (ϕ u) (ϕ v)) ∧
          (G.Reachable u v →
            (G.dist u v : ℝ) / L - C ≤ (H.dist (ϕ u) (ϕ v) : ℝ) ∧
              (H.dist (ϕ u) (ϕ v) : ℝ) ≤ L * (G.dist u v : ℝ) + C)) ∧
        (∀ y : W, ∃ v : V, H.Reachable (ϕ v) y ∧ (H.dist (ϕ v) y : ℝ) ≤ C) := by
  unfold IsGraphQuasiIsometry
  exact Iff.rfl

/-- Simplified characterization of `IsGraphQuasiIsometry` when both `G` and `H` are connected. -/
theorem isGraphQuasiIsometry_iff_of_connected {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) {L C : ℝ} {ϕ : V → W} :
    IsGraphQuasiIsometry G H L C ϕ ↔
      1 ≤ L ∧ 0 ≤ C ∧
        (∀ u v : V,
          (G.dist u v : ℝ) / L - C ≤ (H.dist (ϕ u) (ϕ v) : ℝ) ∧
            (H.dist (ϕ u) (ϕ v) : ℝ) ≤ L * (G.dist u v : ℝ) + C) ∧
        (∀ y : W, ∃ v : V, (H.dist (ϕ v) y : ℝ) ≤ C) := by
  rw [isGraphQuasiIsometry_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact forall₂_congr fun u v ↦ by simp [hG u v, hH (ϕ u) (ϕ v)]
  · exact forall_congr' fun y ↦ exists_congr fun v ↦ by simp [hH (ϕ v) y]

/-- Every simple graph is $(1, 0)$-quasi-isometric to itself via `id`. -/
theorem isGraphQuasiIsometry_id {V : Type*} (G : SimpleGraph V) :
    IsGraphQuasiIsometry G G 1 0 id := by
  rw [isGraphQuasiIsometry_iff]
  exact ⟨le_rfl, le_rfl, fun _ _ ↦ ⟨Iff.rfl, fun _ ↦ by simp⟩,
    fun y ↦ ⟨y, Reachable.refl y, by simp⟩⟩

/-- Monotonicity of `IsGraphQuasiIsometry` in the multiplicative and additive constants. -/
theorem IsGraphQuasiIsometry.mono {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {L L' C C' : ℝ} {ϕ : V → W} (h : IsGraphQuasiIsometry G H L C ϕ)
    (hL : L ≤ L') (hC : C ≤ C') : IsGraphQuasiIsometry G H L' C' ϕ := by
  rw [isGraphQuasiIsometry_iff] at h ⊢
  rcases h with ⟨hL1, hC0, hdist, hsurj⟩
  refine ⟨hL1.trans hL, hC0.trans hC, fun u v ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨hreach, hbounds⟩ := hdist u v
    refine ⟨hreach, fun hr ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hbounds hr
    have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    have hd_nonneg : (0 : ℝ) ≤ G.dist u v := Nat.cast_nonneg _
    have hdiv : (G.dist u v : ℝ) / L' ≤ (G.dist u v : ℝ) / L :=
      div_le_div_of_nonneg_left hd_nonneg hLpos hL
    have hmul : L * (G.dist u v : ℝ) ≤ L' * (G.dist u v : ℝ) :=
      mul_le_mul_of_nonneg_right hL hd_nonneg
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨v, hr, hd⟩ := hsurj y
    exact ⟨v, hr, hd.trans hC⟩

/-- If $G$ admits an $(L, C)$-quasi-isometry into a connected graph $H$ (such as a tree), then $G$
is connected (`main.tex:651–653`). -/
theorem IsGraphQuasiIsometry.connected_of_connected {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {L C : ℝ} {ϕ : V → W} (h : IsGraphQuasiIsometry G H L C ϕ)
    (hH : H.Connected) : G.Connected := by
  rw [isGraphQuasiIsometry_iff] at h
  rcases h with ⟨_, _, hdist, hsurj⟩
  obtain ⟨y₀⟩ := hH.nonempty
  obtain ⟨v₀, _, _⟩ := hsurj y₀
  have : Nonempty V := ⟨v₀⟩
  exact ⟨fun u v ↦ (hdist u v).1.mpr (hH (ϕ u) (ϕ v))⟩

/-- If $G$ admits an $(L, C)$-quasi-isometry into a tree $T$, then $G$ is connected
(`main.tex:651–653`). -/
theorem IsGraphQuasiIsometry.connected_of_isTree {V W : Type*} {G : SimpleGraph V}
    {T : SimpleGraph W} {L C : ℝ} {ϕ : V → W} (h : IsGraphQuasiIsometry G T L C ϕ)
    (hT : T.IsTree) : G.Connected :=
  h.connected_of_connected hT.connected

/-- Distance in `SimpleGraph.metricSpaceWithGraphDist hconn` agrees with
`SimpleGraph.realDist`. -/
theorem metricSpaceWithGraphDist_dist {V : Type*} {Γ : SimpleGraph V} (hconn : Γ.Connected)
    (x y : Γ.WithGraphDist) :
    @Dist.dist Γ.WithGraphDist (metricSpaceWithGraphDist hconn).toDist x y =
      Γ.realDist x.toVert y.toVert := rfl

/-- Equivalence between `IsGraphQuasiIsometry G H L C φ` and `Metric.IsQuasiIsometry` on the
canonical shortest-path metric spaces `SimpleGraph.WithGraphDist` under `[Fact G.Connected]`
and `[Fact H.Connected]`. -/
theorem isGraphQuasiIsometry_iff_metric_isQuasiIsometry {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) [hG : Fact G.Connected] [hH : Fact H.Connected]
    {L C : ℝ} {φ : V → W} :
    IsGraphQuasiIsometry G H L C φ ↔
      Metric.IsQuasiIsometry L C
        (fun x : G.WithGraphDist ↦ WithGraphDist.ofVert (Γ := H) (φ x.toVert)) := by
  rw [isGraphQuasiIsometry_iff_of_connected hG.out hH.out,
    Metric.isQuasiIsometry_iff, Metric.isQuasiIsometricEmbedding_iff]
  simp only [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def, inv_mul_eq_div]
  refine ⟨fun ⟨hL, hC, hdist, hsurj⟩ ↦ ⟨⟨hL, hC, fun x x' ↦ hdist x.toVert x'.toVert⟩,
      fun y ↦ let ⟨v, hv⟩ := hsurj y.toVert
        ⟨.ofVert v, hv⟩⟩,
    fun ⟨⟨hL, hC, hdist⟩, hsurj⟩ ↦ ⟨hL, hC,
      fun u v ↦ hdist (.ofVert u) (.ofVert v),
      fun y ↦ let ⟨x, hx⟩ := hsurj (.ofVert y)
        ⟨x.toVert, hx⟩⟩⟩

/-- Explicit-hypothesis form of `isGraphQuasiIsometry_iff_metric_isQuasiIsometry` for connected
graphs `G` and `H`, using `SimpleGraph.metricSpaceWithGraphDist` without introducing typeclass
diamonds. -/
theorem isGraphQuasiIsometry_iff_metric_isQuasiIsometry_of_connected {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    {L C : ℝ} {φ : V → W} :
    IsGraphQuasiIsometry G H L C φ ↔
      @Metric.IsQuasiIsometry G.WithGraphDist H.WithGraphDist
        (metricSpaceWithGraphDist hG).toPseudoMetricSpace
        (metricSpaceWithGraphDist hH).toPseudoMetricSpace L C
        (fun x : G.WithGraphDist ↦ WithGraphDist.ofVert (Γ := H) (φ x.toVert)) :=
  @isGraphQuasiIsometry_iff_metric_isQuasiIsometry V W G H ⟨hG⟩ ⟨hH⟩ L C φ

section GraphQuasiIsometryParam

universe u

/-- A $(1, k)$-quasi-isometry from $G$ into a tree $T$ (in the same universe) bounds
$\mathrm{ad}(G) \le k$. -/
theorem ad_le_of_isGraphQuasiIsometry_one {V W : Type u} {G : SimpleGraph V}
    {T : SimpleGraph W} (hT : T.IsTree) {k : ℕ} {ϕ : V → W}
    (h : IsGraphQuasiIsometry G T 1 (k : ℝ) ϕ) : ad G ≤ (k : ℕ∞) := by
  have hconn : G.Connected := h.connected_of_isTree hT
  rw [ad_le_natCast_iff]
  refine ⟨W, T, hT, ϕ, ?_⟩
  rw [additiveDistortion_le_natCast_iff_of_isTree hT]
  refine ⟨hconn.preconnected, fun a b ↦ ?_⟩
  rw [isGraphQuasiIsometry_iff] at h
  obtain ⟨_, _, hdist, _⟩ := h
  obtain ⟨hlo, hhi⟩ := (hdist a b).2 (hconn a b)
  rw [div_one] at hlo
  rw [one_mul] at hhi
  have hlo' : (G.dist a b : ℤ) - (k : ℤ) ≤ (T.dist (ϕ a) (ϕ b) : ℤ) := by
    have : ((G.dist a b : ℤ) - (k : ℤ) : ℝ) ≤ ((T.dist (ϕ a) (ϕ b) : ℤ) : ℝ) := by
      push_cast; exact hlo
    exact_mod_cast this
  have hhi' : (T.dist (ϕ a) (ϕ b) : ℤ) ≤ (G.dist a b : ℤ) + (k : ℤ) := by
    have : ((T.dist (ϕ a) (ϕ b) : ℤ) : ℝ) ≤ ((G.dist a b : ℤ) + (k : ℤ) : ℝ) := by
      push_cast; exact hhi
    exact_mod_cast this
  omega

end GraphQuasiIsometryParam

end GraphQuasiIsometry

/-! ### 3. Bottleneck Constant -/

section BottleneckConstant

variable {V : Type*} {G : SimpleGraph V}

/-- A graph $G$ has bottleneck constant at most $\Delta \in \mathbb{N}$ (`main.tex:663–665`) if for
every even-length geodesic walk $P : u \to v$ of length $2m$ with midpoint $w = P(m)$, every simple
path $Q : u \to v$ in $G$ contains a vertex $z \in V(Q)$ with $d_G(z, w) \le \Delta$. -/
def HasBottleneckConstantLe (G : SimpleGraph V) (Δ : ℕ) : Prop :=
  ∀ ⦃u v : V⦄ (P : G.Walk u v) (m : ℕ), P.IsGeodesic → P.length = 2 * m →
    ∀ Q : G.Walk u v, Q.IsPath → ∃ z ∈ Q.support, G.edist z (P.getVert m) ≤ Δ

/-- Definitional expansion of `HasBottleneckConstantLe`. -/
theorem hasBottleneckConstantLe_def (G : SimpleGraph V) (Δ : ℕ) :
    HasBottleneckConstantLe G Δ =
      ∀ ⦃u v : V⦄ (P : G.Walk u v) (m : ℕ), P.IsGeodesic → P.length = 2 * m →
        ∀ Q : G.Walk u v, Q.IsPath → ∃ z ∈ Q.support, G.edist z (P.getVert m) ≤ Δ := by
  unfold HasBottleneckConstantLe
  rfl

/-- Characterization of `HasBottleneckConstantLe`. -/
@[simp, grind =]
theorem hasBottleneckConstantLe_iff {Δ : ℕ} :
    HasBottleneckConstantLe G Δ ↔
      ∀ ⦃u v : V⦄ (P : G.Walk u v) (m : ℕ), P.IsGeodesic → P.length = 2 * m →
        ∀ Q : G.Walk u v, Q.IsPath → ∃ z ∈ Q.support, G.edist z (P.getVert m) ≤ Δ := by
  unfold HasBottleneckConstantLe
  exact Iff.rfl

/-- Finite `ℕ`-distance characterization of `HasBottleneckConstantLe` (since both $P(m)$ and any
$z \in V(Q)$ are reachable from $u$). -/
theorem hasBottleneckConstantLe_iff_dist {Δ : ℕ} :
    HasBottleneckConstantLe G Δ ↔
      ∀ ⦃u v : V⦄ (P : G.Walk u v) (m : ℕ), P.IsGeodesic → P.length = 2 * m →
        ∀ Q : G.Walk u v, Q.IsPath → ∃ z ∈ Q.support, G.dist z (P.getVert m) ≤ Δ := by
  rw [hasBottleneckConstantLe_iff]
  refine forall₄_congr fun u v P m ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    forall₂_congr fun Q _ ↦ exists_congr fun z ↦ and_congr_right fun hz ↦ ?_
  classical
  have hr_uz : G.Reachable u z := ⟨Q.takeUntil z hz⟩
  have hr_um : G.Reachable u (P.getVert m) := ⟨P.take m⟩
  rw [← (hr_uz.symm.trans hr_um).coe_dist_eq_edist, Nat.cast_le]

/-- Equivalence of `HasBottleneckConstantLe` with quantifying over all walks `Q : G.Walk u v`
(not just simple paths), obtained via `Walk.bypass`. -/
theorem hasBottleneckConstantLe_iff_forall_walk {Δ : ℕ} :
    HasBottleneckConstantLe G Δ ↔
      ∀ ⦃u v : V⦄ (P : G.Walk u v) (m : ℕ), P.IsGeodesic → P.length = 2 * m →
        ∀ Q : G.Walk u v, ∃ z ∈ Q.support, G.edist z (P.getVert m) ≤ Δ := by
  rw [hasBottleneckConstantLe_iff]
  refine ⟨fun h u v P m hP hm Q ↦ ?_, fun h u v P m hP hm Q _ ↦ h P m hP hm Q⟩
  classical
  obtain ⟨z, hz, hd⟩ := h P m hP hm Q.bypass Q.bypass_isPath
  exact ⟨z, Q.support_bypass_subset_support hz, hd⟩

/-- Monotonicity of `HasBottleneckConstantLe` in `Δ`. -/
theorem HasBottleneckConstantLe.mono {Δ₁ Δ₂ : ℕ} (h : HasBottleneckConstantLe G Δ₁)
    (hle : Δ₁ ≤ Δ₂) : HasBottleneckConstantLe G Δ₂ := by
  rw [hasBottleneckConstantLe_iff] at h ⊢
  exact fun _ _ P m hP hm Q hQ ↦
    let ⟨z, hz, hd⟩ := h P m hP hm Q hQ
    ⟨z, hz, hd.trans (Nat.cast_le.mpr hle)⟩

/-- Minimum bottleneck constant $\Delta(G) \in \mathbb{N}_\infty$ of $G$, equal to $\top$ if no
finite $\Delta \in \mathbb{N}$ satisfies `HasBottleneckConstantLe` (`main.tex:663–666`). -/
noncomputable def bottleneckConstant (G : SimpleGraph V) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ Δ : ℕ, d = Δ ∧ HasBottleneckConstantLe G Δ}

/-- Definitional expansion of `bottleneckConstant`. -/
theorem bottleneckConstant_def (G : SimpleGraph V) :
    bottleneckConstant G =
      sInf {d : ℕ∞ | ∃ Δ : ℕ, d = Δ ∧ HasBottleneckConstantLe G Δ} := by
  unfold bottleneckConstant
  rfl

/-- Exact finite-bound characterization `bottleneckConstant G ≤ (Δ : ℕ∞) ↔
HasBottleneckConstantLe G Δ`. -/
@[simp]
theorem bottleneckConstant_le_natCast_iff (G : SimpleGraph V) (Δ : ℕ) :
    bottleneckConstant G ≤ (Δ : ℕ∞) ↔ HasBottleneckConstantLe G Δ := by
  refine ⟨fun hle ↦ ?_, fun h ↦ ?_⟩
  · rw [bottleneckConstant_def] at hle
    obtain ⟨Δ₀, hd₀, hΔ₀⟩ := mem_sInf_set_of_sInf_le_natCast hle
    exact hΔ₀.mono (Nat.cast_le.mp (hd₀ ▸ hle))
  · rw [bottleneckConstant_def]
    exact csInf_le (OrderBot.bddBelow _) ⟨Δ, rfl, h⟩

/-- When `bottleneckConstant G ≠ ⊤`, `(bottleneckConstant G).toNat` satisfies
`HasBottleneckConstantLe`. -/
theorem hasBottleneckConstantLe_toNat {G : SimpleGraph V} (h : bottleneckConstant G ≠ ⊤) :
    HasBottleneckConstantLe G (bottleneckConstant G).toNat := by
  rw [← bottleneckConstant_le_natCast_iff, ENat.natCast_toNat h]

/-- Every acyclic graph has bottleneck constant at most `0`. -/
theorem hasBottleneckConstantLe_zero_of_isAcyclic (hG : G.IsAcyclic) :
    HasBottleneckConstantLe G 0 := by
  rw [hasBottleneckConstantLe_iff]
  intro u v P m hP _ Q hQ
  have hPQ : P = Q := by
    exact congrArg Subtype.val ((hG.subsingleton_path u v).elim ⟨P, hP.isPath⟩ ⟨Q, hQ⟩)
  refine ⟨P.getVert m, ?_, by simp⟩
  rw [← hPQ]
  exact P.getVert_mem_support m

/-- Every acyclic graph (in particular every tree) has bottleneck constant `0`. -/
theorem bottleneckConstant_eq_zero_of_isAcyclic (hG : G.IsAcyclic) :
    bottleneckConstant G = 0 := by
  refine le_antisymm ?_ bot_le
  have h0 : bottleneckConstant G ≤ ((0 : ℕ) : ℕ∞) :=
    (bottleneckConstant_le_natCast_iff G 0).mpr (hasBottleneckConstantLe_zero_of_isAcyclic hG)
  simpa using h0

end BottleneckConstant

/-! ### 4. McCarty-Width `mcw(G)` -/

section McCartyWidth

variable {V : Type*} {G : SimpleGraph V}

/-- Finite `ℕ`-distance characterization of membership in `G.metricBall x k`. -/
theorem mem_metricBall_iff_dist {x z : V} {k : ℕ} :
    z ∈ G.metricBall x k ↔ G.Reachable x z ∧ G.dist x z ≤ k := by
  rw [mem_metricBall_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hr, hd⟩ ↦ ?_⟩
  · have hr : G.Reachable x z :=
      edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top k) h)
    rw [← hr.coe_dist_eq_edist, Nat.cast_le] at h
    exact ⟨hr, h⟩
  · rw [← hr.coe_dist_eq_edist]
    exact Nat.cast_le.mpr hd

/-- Every closed metric ball `T.metricBall c d` in a tree `T` induces a preconnected subgraph. -/
theorem preconnected_induce_metricBall_of_isTree {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (c : W) (d : ℕ) : (T.induce (T.metricBall c d)).Preconnected := by
  have to_center : ∀ x : T.metricBall c d,
      (T.induce (T.metricBall c d)).Reachable ⟨c, T.self_mem_metricBall c d⟩ x := fun x ↦ by
    refine ⟨(hT.uniquePath c x.1).induce (T.metricBall c d) fun w hw ↦ ?_⟩
    rw [mem_metricBall_iff_dist]
    have hx_dist : T.dist c x.1 ≤ d := (mem_metricBall_iff_dist.mp x.2).2
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hw
    exact ⟨hT.connected c w, by omega⟩
  exact fun x y ↦ (to_center x).symm.trans (to_center y)

/-- A vertex subset $X \subseteq V$ separates $a$ and $b$ in $G \setminus X$ if every walk from $a$
to $b$ in $G$ meets $X$ (`main.tex:251–252, 722–723`). -/
def SeparatesInCompl (G : SimpleGraph V) (X : Set V) (a b : V) : Prop :=
  ∀ p : G.Walk a b, ∃ z ∈ p.support, z ∈ X

/-- Definitional expansion of `SeparatesInCompl`. -/
theorem separatesInCompl_def (G : SimpleGraph V) (X : Set V) (a b : V) :
    SeparatesInCompl G X a b = ∀ p : G.Walk a b, ∃ z ∈ p.support, z ∈ X := by
  unfold SeparatesInCompl
  rfl

/-- Characterization of `SeparatesInCompl`. -/
@[simp, grind =]
theorem separatesInCompl_iff {X : Set V} {a b : V} :
    SeparatesInCompl G X a b ↔ ∀ p : G.Walk a b, ∃ z ∈ p.support, z ∈ X := by
  unfold SeparatesInCompl
  exact Iff.rfl

/-- Symmetry of `SeparatesInCompl` in `a` and `b`. -/
theorem SeparatesInCompl.symm {X : Set V} {a b : V} (h : SeparatesInCompl G X a b) :
    SeparatesInCompl G X b a := by
  rw [separatesInCompl_iff] at h ⊢
  exact fun p ↦
    let ⟨z, hz, hzX⟩ := h p.reverse
    ⟨z, by simpa using hz, hzX⟩

/-- Symmetric iff form of `SeparatesInCompl`. -/
theorem separatesInCompl_comm (G : SimpleGraph V) (X : Set V) (a b : V) :
    SeparatesInCompl G X a b ↔ SeparatesInCompl G X b a :=
  ⟨SeparatesInCompl.symm, SeparatesInCompl.symm⟩

/-- Monotonicity of `SeparatesInCompl` under enlarging the separator `X`. -/
theorem SeparatesInCompl.mono {X Y : Set V} {a b : V} (h : SeparatesInCompl G X a b)
    (hXY : X ⊆ Y) : SeparatesInCompl G Y a b := by
  rw [separatesInCompl_iff] at h ⊢
  exact fun p ↦
    let ⟨z, hz, hzX⟩ := h p
    ⟨z, hz, hXY hzX⟩

/-- If `a ∈ X`, then `X` separates `a` and `b`. -/
theorem separatesInCompl_of_mem_left {X : Set V} {a : V} (ha : a ∈ X) (b : V) :
    SeparatesInCompl G X a b := by
  rw [separatesInCompl_iff]
  exact fun p ↦ ⟨a, p.start_mem_support, ha⟩

/-- If `b ∈ X`, then `X` separates `a` and `b`. -/
theorem separatesInCompl_of_mem_right {X : Set V} (a : V) {b : V} (hb : b ∈ X) :
    SeparatesInCompl G X a b := by
  rw [separatesInCompl_iff]
  exact fun p ↦ ⟨b, p.end_mem_support, hb⟩

/-- `X` separates `a` from itself iff `a ∈ X`. -/
theorem separatesInCompl_self_iff {X : Set V} {a : V} :
    SeparatesInCompl G X a a ↔ a ∈ X :=
  ⟨fun h ↦ let ⟨z, hz, hzX⟩ := (separatesInCompl_iff.mp h) Walk.nil;
      (by simpa using hz : z = a) ▸ hzX,
    fun ha ↦ separatesInCompl_of_mem_left ha a⟩

/-- Path-only characterization of `SeparatesInCompl`. -/
theorem separatesInCompl_iff_isPath {X : Set V} {a b : V} :
    SeparatesInCompl G X a b ↔ ∀ p : G.Walk a b, p.IsPath → ∃ z ∈ p.support, z ∈ X := by
  refine ⟨fun h p _ ↦ separatesInCompl_iff.mp h p, fun h ↦ separatesInCompl_iff.mpr fun p ↦ ?_⟩
  classical
  obtain ⟨z, hz, hzX⟩ := h p.bypass p.bypass_isPath
  exact ⟨z, p.support_bypass_subset_support hz, hzX⟩

/-- Equivalence between `SeparatesInCompl G X a b` and non-reachability of `a` and `b` in the
induced complement graph `G.induce Xᶜ`. -/
theorem separatesInCompl_iff_not_induce_compl_reachable {X : Set V} {a b : V} :
    SeparatesInCompl G X a b ↔
      ¬ ∃ (ha : a ∈ Xᶜ) (hb : b ∈ Xᶜ), (G.induce Xᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  refine ⟨fun h ⟨ha, hb, ⟨q⟩⟩ ↦ ?_, fun hnot ↦ separatesInCompl_iff.mpr fun p ↦ ?_⟩
  · let q' : G.Walk a b := q.map (Embedding.induce Xᶜ).toHom
    obtain ⟨z, hz, hzX⟩ := separatesInCompl_iff.mp h q'
    have hsupp : z ∈ (q.map (Embedding.induce Xᶜ).toHom).support := hz
    rw [Walk.support_map, List.mem_map] at hsupp
    obtain ⟨⟨y, hy⟩, _, rfl⟩ := hsupp
    exact hy hzX
  · by_contra! havoid
    have ha : a ∈ Xᶜ := havoid a p.start_mem_support
    have hb : b ∈ Xᶜ := havoid b p.end_mem_support
    exact hnot ⟨ha, hb, ⟨p.induce Xᶜ havoid⟩⟩

/-- A graph $G$ has McCarty-width at most $k \in \mathbb{N}$ (`main.tex:250–252, 721–723`) if for
every three pairwise distinct vertices $u, v, w \in V$, there exists $x \in V$ such that no
connected component of $G \setminus B_G(x, k)$ contains two distinct vertices among $u, v, w$. -/
def HasMcCartyWidthLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ u v w : V, u ≠ v → u ≠ w → v ≠ w → ∃ x : V,
    SeparatesInCompl G (G.metricBall x k) u v ∧
      SeparatesInCompl G (G.metricBall x k) u w ∧
      SeparatesInCompl G (G.metricBall x k) v w

/-- Definitional expansion of `HasMcCartyWidthLe`. -/
theorem hasMcCartyWidthLe_def (G : SimpleGraph V) (k : ℕ) :
    HasMcCartyWidthLe G k =
      ∀ u v w : V, u ≠ v → u ≠ w → v ≠ w → ∃ x : V,
        SeparatesInCompl G (G.metricBall x k) u v ∧
          SeparatesInCompl G (G.metricBall x k) u w ∧
          SeparatesInCompl G (G.metricBall x k) v w := by
  unfold HasMcCartyWidthLe
  rfl

/-- Characterization of `HasMcCartyWidthLe`. -/
@[simp, grind =]
theorem hasMcCartyWidthLe_iff {k : ℕ} :
    HasMcCartyWidthLe G k ↔
      ∀ u v w : V, u ≠ v → u ≠ w → v ≠ w → ∃ x : V,
        SeparatesInCompl G (G.metricBall x k) u v ∧
          SeparatesInCompl G (G.metricBall x k) u w ∧
          SeparatesInCompl G (G.metricBall x k) v w := by
  unfold HasMcCartyWidthLe
  exact Iff.rfl

/-- Unconditional triple formulation of `HasMcCartyWidthLe` (dropping `u ≠ v`, `u ≠ w`, `v ≠ w`,
since repeated vertices are separated by the closed ball centered at the repeated vertex). -/
theorem hasMcCartyWidthLe_iff_forall_triples (G : SimpleGraph V) (k : ℕ) :
    HasMcCartyWidthLe G k ↔
      ∀ u v w : V, ∃ x : V,
        SeparatesInCompl G (G.metricBall x k) u v ∧
          SeparatesInCompl G (G.metricBall x k) u w ∧
          SeparatesInCompl G (G.metricBall x k) v w := by
  rw [hasMcCartyWidthLe_iff]
  refine ⟨fun h u v w ↦ ?_, fun h u v w _ _ _ ↦ h u v w⟩
  by_cases huv : u = v
  · subst huv
    exact ⟨u, separatesInCompl_of_mem_left (G.self_mem_metricBall u k) u,
      separatesInCompl_of_mem_left (G.self_mem_metricBall u k) w,
      separatesInCompl_of_mem_left (G.self_mem_metricBall u k) w⟩
  by_cases huw : u = w
  · subst huw
    exact ⟨u, separatesInCompl_of_mem_left (G.self_mem_metricBall u k) v,
      separatesInCompl_of_mem_left (G.self_mem_metricBall u k) u,
      separatesInCompl_of_mem_right v (G.self_mem_metricBall u k)⟩
  by_cases hvw : v = w
  · subst hvw
    exact ⟨v, separatesInCompl_of_mem_right u (G.self_mem_metricBall v k),
      separatesInCompl_of_mem_right u (G.self_mem_metricBall v k),
      separatesInCompl_of_mem_left (G.self_mem_metricBall v k) v⟩
  exact h u v w huv huw hvw

/-- Connected-component equivalence for `HasMcCartyWidthLe`: no connected component of
`G.induce (G.metricBall x k)ᶜ` contains two distinct vertices from `{u, v, w}`
(`main.tex:251–252, 722–723`). -/
theorem hasMcCartyWidthLe_iff_induce_compl (G : SimpleGraph V) (k : ℕ) :
    HasMcCartyWidthLe G k ↔
      ∀ u v w : V, u ≠ v → u ≠ w → v ≠ w → ∃ x : V,
        ∀ (c : (G.induce (G.metricBall x k)ᶜ).ConnectedComponent)
          (a b : ↑(G.metricBall x k)ᶜ),
          a.1 ∈ ({u, v, w} : Set V) → b.1 ∈ ({u, v, w} : Set V) →
          (G.induce (G.metricBall x k)ᶜ).connectedComponentMk a = c →
          (G.induce (G.metricBall x k)ᶜ).connectedComponentMk b = c → a = b := by
  rw [hasMcCartyWidthLe_iff]
  refine forall₃_congr fun u v w ↦ imp_congr_right fun huv ↦ imp_congr_right fun huw ↦
    imp_congr_right fun hvw ↦ exists_congr fun x ↦ ?_
  simp only [separatesInCompl_iff_not_induce_compl_reachable]
  refine ⟨fun ⟨h12, h13, h23⟩ c a b ha_mem hb_mem hca hcb ↦ ?_,
    fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨a', ha'⟩ := a
    obtain ⟨b', hb'⟩ := b
    have hreach : (G.induce (G.metricBall x k)ᶜ).Reachable ⟨a', ha'⟩ ⟨b', hb'⟩ :=
      ConnectedComponent.exact (hca.trans hcb.symm)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_mem hb_mem
    rcases ha_mem with rfl | rfl | rfl <;> rcases hb_mem with rfl | rfl | rfl
    · rfl
    · exact (h12 ⟨ha', hb', hreach⟩).elim
    · exact (h13 ⟨ha', hb', hreach⟩).elim
    · exact (h12 ⟨hb', ha', hreach.symm⟩).elim
    · rfl
    · exact (h23 ⟨ha', hb', hreach⟩).elim
    · exact (h13 ⟨hb', ha', hreach.symm⟩).elim
    · exact (h23 ⟨hb', ha', hreach.symm⟩).elim
    · rfl
  · rintro ⟨hu, hv, hr⟩
    have heq := h ((G.induce (G.metricBall x k)ᶜ).connectedComponentMk ⟨u, hu⟩) ⟨u, hu⟩ ⟨v, hv⟩
      (by simp) (by simp) rfl (ConnectedComponent.eq.mpr hr.symm)
    exact huv (Subtype.mk.inj heq)
  · rintro ⟨hu, hw, hr⟩
    have heq := h ((G.induce (G.metricBall x k)ᶜ).connectedComponentMk ⟨u, hu⟩) ⟨u, hu⟩ ⟨w, hw⟩
      (by simp) (by simp) rfl (ConnectedComponent.eq.mpr hr.symm)
    exact huw (Subtype.mk.inj heq)
  · rintro ⟨hv, hw, hr⟩
    have heq := h ((G.induce (G.metricBall x k)ᶜ).connectedComponentMk ⟨v, hv⟩) ⟨v, hv⟩ ⟨w, hw⟩
      (by simp) (by simp) rfl (ConnectedComponent.eq.mpr hr.symm)
    exact hvw (Subtype.mk.inj heq)

/-- Monotonicity of `HasMcCartyWidthLe` in `k`. -/
theorem HasMcCartyWidthLe.mono {k₁ k₂ : ℕ} (h : HasMcCartyWidthLe G k₁) (hk : k₁ ≤ k₂) :
    HasMcCartyWidthLe G k₂ := by
  rw [hasMcCartyWidthLe_iff] at h ⊢
  intro u v w huv huw hvw
  obtain ⟨x, h1, h2, h3⟩ := h u v w huv huw hvw
  have hsub := G.metricBall_mono (x := x) hk
  exact ⟨x, h1.mono hsub, h2.mono hsub, h3.mono hsub⟩

/-- McCarty-width $\mathrm{mcw}(G) \in \mathbb{N}_\infty$ of $G$ (`main.tex:250–254, 720–724`),
defined as the least $k \in \mathbb{N}$ such that `HasMcCartyWidthLe G k`, or $\top$ if none
exists. -/
noncomputable def mcw (G : SimpleGraph V) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ k : ℕ, d = k ∧ HasMcCartyWidthLe G k}

/-- Definitional expansion of `mcw`. -/
theorem mcw_def (G : SimpleGraph V) :
    mcw G = sInf {d : ℕ∞ | ∃ k : ℕ, d = k ∧ HasMcCartyWidthLe G k} := by
  unfold mcw
  rfl

/-- Exact finite-bound characterization `mcw G ≤ (k : ℕ∞) ↔ HasMcCartyWidthLe G k`. -/
@[simp]
theorem mcw_le_natCast_iff (G : SimpleGraph V) (k : ℕ) :
    mcw G ≤ (k : ℕ∞) ↔ HasMcCartyWidthLe G k := by
  refine ⟨fun hle ↦ ?_, fun h ↦ ?_⟩
  · rw [mcw_def] at hle
    obtain ⟨k₀, hk₀, hmcw₀⟩ := mem_sInf_set_of_sInf_le_natCast hle
    exact hmcw₀.mono (Nat.cast_le.mp (hk₀ ▸ hle))
  · rw [mcw_def]
    exact csInf_le (OrderBot.bddBelow _) ⟨k, rfl, h⟩

/-- When `mcw G ≠ ⊤`, `(mcw G).toNat` satisfies `HasMcCartyWidthLe`. -/
theorem hasMcCartyWidthLe_toNat {G : SimpleGraph V} (h : mcw G ≠ ⊤) :
    HasMcCartyWidthLe G (mcw G).toNat := by
  rw [← mcw_le_natCast_iff, ENat.natCast_toNat h]

end McCartyWidth

/-! ### 5. Spanning Subtrees and Cycle-Distortion -/

section SpanningSubtreeAndCycleDistortion

variable {V : Type*}

/-- A graph $T$ on the same vertex type $V$ is a *spanning tree* (`IsSpanningSubtree`) of $G$ if
$T \le G$ and $T$ is a tree (`main.tex:759–761`). -/
def IsSpanningSubtree (G T : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.IsTree

/-- Definitional expansion of `IsSpanningSubtree`. -/
theorem isSpanningSubtree_def (G T : SimpleGraph V) :
    IsSpanningSubtree G T = (T ≤ G ∧ T.IsTree) := by
  unfold IsSpanningSubtree
  rfl

/-- Characterization of `IsSpanningSubtree`. -/
@[simp, grind =]
theorem isSpanningSubtree_iff {G T : SimpleGraph V} :
    IsSpanningSubtree G T ↔ T ≤ G ∧ T.IsTree := by
  unfold IsSpanningSubtree
  exact Iff.rfl

/-- Subgraph inequality `T ≤ G` for a spanning subtree. -/
theorem IsSpanningSubtree.le {G T : SimpleGraph V} (h : IsSpanningSubtree G T) : T ≤ G :=
  (isSpanningSubtree_iff.mp h).1

/-- Tree property `T.IsTree` for a spanning subtree. -/
theorem IsSpanningSubtree.isTree {G T : SimpleGraph V} (h : IsSpanningSubtree G T) :
    T.IsTree :=
  (isSpanningSubtree_iff.mp h).2

/-- Any graph admitting a spanning subtree is connected. -/
theorem IsSpanningSubtree.connected {G T : SimpleGraph V} (h : IsSpanningSubtree G T) :
    G.Connected :=
  h.isTree.connected.mono h.le

/-- `G` is a spanning subtree of itself iff `G` is a tree. -/
theorem isSpanningSubtree_self_iff (G : SimpleGraph V) : IsSpanningSubtree G G ↔ G.IsTree := by
  simp

/-- Equivalence between `IsSpanningSubtree G T` and `PaperLib`'s edge-set spanning-tree
predicate `SimpleGraph.IsSpanningTree G T.edgeSet`. -/
theorem isSpanningSubtree_iff_isSpanningTree_edgeSet {G T : SimpleGraph V} :
    IsSpanningSubtree G T ↔ G.IsSpanningTree T.edgeSet := by
  rw [isSpanningSubtree_iff, isSpanningTree_iff, edgeSet_subset_edgeSet, fromEdgeSet_edgeSet]

/-- Converts an `IsSpanningSubtree G T` witness into a bundled `SimpleGraph.SpanningTree G`. -/
@[expose]
def IsSpanningSubtree.toSpanningTree {G T : SimpleGraph V} (h : IsSpanningSubtree G T) :
    G.SpanningTree :=
  ⟨T, h.le, h.isTree⟩

/-- The underlying simple graph of `h.toSpanningTree` is `T`. -/
@[simp, grind =]
theorem IsSpanningSubtree.toSpanningTree_toSimpleGraph {G T : SimpleGraph V}
    (h : IsSpanningSubtree G T) : h.toSpanningTree.toSimpleGraph = T := rfl

/-- Every bundled `SimpleGraph.SpanningTree G` satisfies `IsSpanningSubtree G T.toSimpleGraph`. -/
theorem isSpanningSubtree_of_spanningTree {G : SimpleGraph V} (T : G.SpanningTree) :
    IsSpanningSubtree G T.toSimpleGraph :=
  isSpanningSubtree_iff.mpr ⟨T.le, T.isTree⟩

/-- Equivalence between `IsSpanningSubtree G T` and realization by a bundled
`SimpleGraph.SpanningTree G`. -/
theorem isSpanningSubtree_iff_exists_spanningTree {G T : SimpleGraph V} :
    IsSpanningSubtree G T ↔ ∃ S : G.SpanningTree, S.toSimpleGraph = T :=
  ⟨fun h ↦ ⟨h.toSpanningTree, rfl⟩, fun ⟨S, hS⟩ ↦ hS ▸ isSpanningSubtree_of_spanningTree S⟩

/-- Equivalence between existence of an `IsSpanningSubtree G T` and nonemptiness of
`SimpleGraph.SpanningTree G`. -/
theorem isSpanningSubtree_iff_nonempty_spanningTree (G : SimpleGraph V) :
    (∃ T : SimpleGraph V, IsSpanningSubtree G T) ↔ Nonempty G.SpanningTree :=
  ⟨fun ⟨_, h⟩ ↦ ⟨h.toSpanningTree⟩,
    fun ⟨S⟩ ↦ ⟨S.toSimpleGraph, isSpanningSubtree_of_spanningTree S⟩⟩

/-- Cycle-distortion $\sup_{uv \in E(G)} d_T(u, v) \in \mathbb{N}_\infty$ of $T$ with respect to
$G$ (`main.tex:760–761`). -/
noncomputable def cycleDistortion (G T : SimpleGraph V) : ℕ∞ :=
  ⨆ (u : V) (v : {v : V // G.Adj u v}), T.edist u v.1

/-- Definitional expansion of `cycleDistortion`. -/
theorem cycleDistortion_def (G T : SimpleGraph V) :
    cycleDistortion G T = ⨆ (u : V) (v : {v : V // G.Adj u v}), T.edist u v.1 := by
  unfold cycleDistortion
  rfl

/-- For every edge $uv$ of $G$, $d_T(u, v) \le \mathrm{cycleDistortion}(G, T)$. -/
theorem edist_le_cycleDistortion_of_adj {G T : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    T.edist u v ≤ cycleDistortion G T := by
  rw [cycleDistortion_def]
  exact le_iSup₂_of_le u ⟨v, h⟩ le_rfl

/-- Upper-bound characterization of `cycleDistortion`. -/
theorem cycleDistortion_le_iff (G T : SimpleGraph V) (d : ℕ∞) :
    cycleDistortion G T ≤ d ↔ ∀ ⦃u v : V⦄, G.Adj u v → T.edist u v ≤ d := by
  rw [cycleDistortion_def, iSup₂_le_iff]
  exact ⟨fun h u v hadj ↦ h u ⟨v, hadj⟩, fun h u ⟨v, hadj⟩ ↦ h hadj⟩

/-- Finite `ℕ`-distance characterization of `cycleDistortion G T ≤ d` for a spanning subtree
`T`. -/
theorem IsSpanningSubtree.cycleDistortion_le_natCast_iff {G T : SimpleGraph V}
    (hT : IsSpanningSubtree G T) (d : ℕ) :
    cycleDistortion G T ≤ (d : ℕ∞) ↔ ∀ ⦃u v : V⦄, G.Adj u v → T.dist u v ≤ d := by
  rw [cycleDistortion_le_iff]
  refine forall₂_congr fun u v ↦ imp_congr_right fun _ ↦ ?_
  rw [← (hT.isTree.connected u v).coe_dist_eq_edist, Nat.cast_le]

/-- Every graph has cycle-distortion at most `1` with respect to itself. -/
theorem cycleDistortion_self_le_one (G : SimpleGraph V) : cycleDistortion G G ≤ 1 :=
  (cycleDistortion_le_iff G G 1).mpr fun _ _ hadj ↦ (edist_eq_one_iff_adj.mpr hadj).le

end SpanningSubtreeAndCycleDistortion

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

section MetricWitnesses

/-- Positive and negative `[Nontrivial]` witnesses for `IsGraphQuasiIsometry` on `pathGraph 3`. -/
theorem isGraphQuasiIsometry_witnesses_pathGraph_three :
    IsGraphQuasiIsometry (pathGraph 3) (pathGraph 3) 1 0 id ∧
      ¬ IsGraphQuasiIsometry (pathGraph 3) (pathGraph 3) 1 0 (fun _ ↦ 0) := by
  refine ⟨isGraphQuasiIsometry_id (pathGraph 3), fun h ↦ ?_⟩
  rw [isGraphQuasiIsometry_iff] at h
  obtain ⟨_, _, _, hsurj⟩ := h
  obtain ⟨_, hr, hd⟩ := hsurj 2
  have hle : ((pathGraph 3).dist 0 2 : ℝ) ≤ 0 := hd
  have hd0 : (pathGraph 3).dist 0 2 = 0 :=
    Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
  have h02 : (0 : Fin 3) = 2 := hr.dist_eq_zero_iff.mp hd0
  exact absurd h02 (by decide)

/-- Positive and negative `[Nontrivial]` witnesses for `HasBottleneckConstantLe`: `pathGraph 3` has
bottleneck constant `0`, whereas `cycleGraph 4` does not satisfy `HasBottleneckConstantLe 0`. -/
theorem hasBottleneckConstantLe_witnesses :
    HasBottleneckConstantLe (pathGraph 3) 0 ∧ ¬ HasBottleneckConstantLe (cycleGraph 4) 0 := by
  refine ⟨hasBottleneckConstantLe_zero_of_isAcyclic (isAcyclic_pathGraph 3), fun h ↦ ?_⟩
  let P : (cycleGraph 4).Walk 0 2 :=
    Walk.cons (TauCeti.cycleGraph_adj_add_one (by decide : 3 ≤ 4) 0)
      (Walk.cons (TauCeti.cycleGraph_adj_add_one (by decide : 3 ≤ 4) 1) Walk.nil)
  let Q : (cycleGraph 4).Walk 0 2 :=
    Walk.cons (TauCeti.cycleGraph_adj_add_one (by decide : 3 ≤ 4) 3).symm
      (Walk.cons (TauCeti.cycleGraph_adj_add_one (by decide : 3 ≤ 4) 2).symm Walk.nil)
  have hP_geo : P.IsGeodesic := by
    rw [Walk.isGeodesic_iff]
    have hle : (cycleGraph 4).dist 0 2 ≤ 2 := dist_le P
    have hgt : 1 < (cycleGraph 4).dist 0 2 := by
      refine Reachable.one_lt_dist_of_ne_of_not_adj ⟨P⟩ (by decide) fun hadj ↦ ?_
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h1 | h2
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
    change 2 = (cycleGraph 4).dist 0 2
    omega
  have hQ_path : Q.IsPath := by
    dsimp [Q]
    rw [Walk.cons_isPath_iff]
    refine ⟨Walk.IsPath.of_adj _, ?_⟩
    decide
  obtain ⟨z, hz, hd⟩ := (hasBottleneckConstantLe_iff.mp h) P 1 hP_geo rfl Q hQ_path
  simp only [Nat.cast_zero, nonpos_iff_eq_zero, edist_eq_zero_iff] at hd
  have hm : P.getVert 1 = 1 := rfl
  rw [hm] at hd
  subst hd
  exact absurd hz (by decide)

/-- Positive and negative `[Nontrivial]` witnesses for `HasMcCartyWidthLe`: `pathGraph 3` satisfies
`HasMcCartyWidthLe 0`, whereas `⊤ : SimpleGraph (Fin 3)` does not. -/
theorem hasMcCartyWidthLe_witnesses :
    HasMcCartyWidthLe (pathGraph 3) 0 ∧ ¬ HasMcCartyWidthLe (⊤ : SimpleGraph (Fin 3)) 0 := by
  refine ⟨?_, ?_⟩
  · rw [hasMcCartyWidthLe_iff]
    intro u v w huv huw hvw
    refine ⟨1, ?_⟩
    rw [metricBall_zero]
    have hsep02 : SeparatesInCompl (pathGraph 3) {1} 0 2 := by
      rw [separatesInCompl_iff]
      intro p
      cases p with
      | @cons _ y _ hadj rest =>
        have hy1 : y = 1 := by
          have hs := pathGraph_adj.mp hadj
          fin_cases y <;> simp at hs ⊢
        subst hy1
        exact ⟨1, List.mem_cons_of_mem _ rest.start_mem_support, rfl⟩
    have hsep : ∀ a b : Fin 3, a ≠ b → SeparatesInCompl (pathGraph 3) {1} a b := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · exact separatesInCompl_of_mem_right 0 rfl
      · exact hsep02
      · exact separatesInCompl_of_mem_left rfl 0
      · exact (hab rfl).elim
      · exact separatesInCompl_of_mem_left rfl 2
      · exact hsep02.symm
      · exact separatesInCompl_of_mem_right 2 rfl
      · exact (hab rfl).elim
    exact ⟨hsep u v huv, hsep u w huw, hsep v w hvw⟩
  · intro h
    obtain ⟨x, h01, h02, h12⟩ :=
      (hasMcCartyWidthLe_iff.mp h) 0 1 2 (by decide) (by decide) (by decide)
    rw [metricBall_zero] at h01 h02 h12
    fin_cases x
    · obtain ⟨z, hz, rfl⟩ :=
        (separatesInCompl_iff.mp h12)
          (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2) .nil)
      exact absurd hz (by decide)
    · obtain ⟨z, hz, rfl⟩ :=
        (separatesInCompl_iff.mp h02)
          (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2) .nil)
      exact absurd hz (by decide)
    · obtain ⟨z, hz, rfl⟩ :=
        (separatesInCompl_iff.mp h01)
          (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1) .nil)
      exact absurd hz (by decide)

/-- Positive and negative `[Nontrivial]` witnesses for `IsSpanningSubtree` on `Fin 3`. -/
theorem isSpanningSubtree_witnesses :
    IsSpanningSubtree (⊤ : SimpleGraph (Fin 3)) (pathGraph 3) ∧
      ¬ IsSpanningSubtree (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) := by
  refine ⟨isSpanningSubtree_iff.mpr ⟨le_top, isTree_pathGraph_add_one 2⟩, fun h ↦ ?_⟩
  let c : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
    Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
      (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
        (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 2 0) Walk.nil))
  have hc : c.IsCycle := by
    dsimp [c]
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, by decide⟩
    rw [Walk.cons_isPath_iff]
    exact ⟨Walk.IsPath.of_adj _, by decide⟩
  exact h.isTree.isAcyclic c hc

end MetricWitnesses

end Papers.arxiv_2306_13282
