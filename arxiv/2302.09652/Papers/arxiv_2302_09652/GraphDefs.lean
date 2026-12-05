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

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Laplacian
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import PaperLib.Combinatorics.SimpleGraph.Spanner.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Graphs, Laplacians, Effective Resistance, Spectral Clustering, and Girth Conjecture

This module defines the graph-theoretic and spectral carriers for Chun Jiang Zhu,
*Communication-Efficient Distributed Graph Clustering and Sparsification under Duplication Models*
(`arXiv:2302.09652`, `main.tex`):

1. **Weighted graphs, shortest-path distances, Laplacians, and effective resistance**:
   `WeightedGraph V`, `walkWeight`, `weightedDist`, `IsWeightedMultSpanner`, `combLaplacian` (via
   `Matrix.laplacian` from `CslibFrontier`), `normLaplacian`, `normLapEigenvalue`,
   `effectiveConductance`, `effectiveResistance`, Rayleigh monotonicity, parallel conductance
   superadditivity, and the `[SS11]` potential inequality.
2. **Spectral sparsifiers, conductance, partitions, and cluster gap**:
   `LoewnerLe`, `IsSpectralSparsifier`, `oneSidedConductance`, `IsKWayPartition`,
   `partitionConductance`, `kWayExpansion`, `clusterGapRatio`, and `symmDiffFinset`.
3. **Erdős's girth conjecture**: explicit `Prop` hypothesis `ErdosGirthConjecture`.

## Main definitions

- `WeightedGraph`, `WeightedGraph.combLaplacian`, `WeightedGraph.normLaplacian`,
  `WeightedGraph.normLapEigenvalue`, `WeightedGraph.effectiveResistance`
- `LoewnerLe`, `IsSpectralSparsifier`, `oneSidedConductance`, `IsKWayPartition`,
  `kWayExpansion`, `clusterGapRatio`, `ErdosGirthConjecture`
-/

public section

open Finset Matrix
open scoped BigOperators ENNReal

namespace Papers.arxiv_2302_09652

/-! ### 1. Weighted Graphs, Weighted Distances, Laplacians, and Effective Resistance -/

/-- A loopless symmetric nonnegative real-weighted undirected graph `G = (V, E, W)`. -/
@[ext]
structure WeightedGraph (V : Type*) where
  /-- Edge weight function `W(u, v)`. -/
  weight : V → V → ℝ
  /-- Edge weights are nonnegative. -/
  weight_nonneg : ∀ u v, 0 ≤ weight u v
  /-- Edge weights are symmetric. -/
  weight_symm : ∀ u v, weight u v = weight v u
  /-- Self-loops carry zero weight. -/
  weight_self : ∀ v, weight v v = 0

namespace WeightedGraph

variable {V : Type*}

/-- Underlying unweighted support graph whose edges are pairs with strictly positive weight. -/
def supportGraph (G : WeightedGraph V) : SimpleGraph V where
  Adj u v := 0 < G.weight u v
  symm := ⟨fun _ _ h ↦ by rwa [G.weight_symm]⟩
  loopless := ⟨fun v h ↦ by rw [G.weight_self] at h; exact lt_irrefl 0 h⟩

/-- Adjacency in `supportGraph` is equivalent to strictly positive weight. -/
theorem supportGraph_adj (G : WeightedGraph V) (u v : V) :
    G.supportGraph.Adj u v ↔ 0 < G.weight u v := Iff.rfl

/-- Non-edges in `supportGraph` have weight `0`. -/
theorem weight_eq_zero_of_not_adj (G : WeightedGraph V) {u v : V}
    (h : ¬ G.supportGraph.Adj u v) : G.weight u v = 0 :=
  le_antisymm (not_lt.mp h) (G.weight_nonneg u v)

/-- The empty weighted graph with zero weights everywhere. -/
def zero : WeightedGraph V where
  weight _ _ := 0
  weight_nonneg _ _ := le_rfl
  weight_symm _ _ := rfl
  weight_self _ := rfl

/-- Zero graph has zero edge weights. -/
@[simp]
theorem zero_weight (u v : V) : (zero : WeightedGraph V).weight u v = 0 := by rfl

/-- Embed a simple graph with unit edge weights `1`. -/
noncomputable def ofSimpleGraph (H : SimpleGraph V) : WeightedGraph V where
  weight u v := by
    classical
    exact if H.Adj u v then 1 else 0
  weight_nonneg u v := by
    classical
    split_ifs <;> norm_num
  weight_symm u v := by
    classical
    simp only [H.adj_comm]
  weight_self v := by
    classical
    simp

/-- Edgewise addition of two weighted graphs on the same vertex set. -/
def add (G₁ G₂ : WeightedGraph V) : WeightedGraph V where
  weight u v := G₁.weight u v + G₂.weight u v
  weight_nonneg u v := add_nonneg (G₁.weight_nonneg u v) (G₂.weight_nonneg u v)
  weight_symm u v := by rw [G₁.weight_symm, G₂.weight_symm]
  weight_self v := by rw [G₁.weight_self, G₂.weight_self, add_zero]

/-- Edge weight of `G₁.add G₂`. -/
@[simp]
theorem add_weight (G₁ G₂ : WeightedGraph V) (u v : V) :
    (G₁.add G₂).weight u v = G₁.weight u v + G₂.weight u v := by rfl

/-- Nonnegative scalar rescaling of edge weights. -/
def scale (c : ℝ) (hc : 0 ≤ c) (G : WeightedGraph V) : WeightedGraph V where
  weight u v := c * G.weight u v
  weight_nonneg u v := mul_nonneg hc (G.weight_nonneg u v)
  weight_symm u v := by rw [G.weight_symm]
  weight_self v := by rw [G.weight_self, mul_zero]

/-- Edge weight of `G.scale c hc`. -/
@[simp]
theorem scale_weight (c : ℝ) (hc : 0 ≤ c) (G : WeightedGraph V) (u v : V) :
    (G.scale c hc).weight u v = c * G.weight u v := by rfl

/-- Weight matrix `W` with entries `G.weight u v`. -/
def weightMatrix (G : WeightedGraph V) : Matrix V V ℝ :=
  Matrix.of G.weight

/-- Symmetry of the weight matrix. -/
theorem isSymm_weightMatrix (G : WeightedGraph V) : G.weightMatrix.IsSymm := by
  ext u v
  exact G.weight_symm v u

/-- Weight of a walk `p` in a simple graph `H` under edge-length function `w`. -/
@[expose] def walkWeight {H : SimpleGraph V} (w : V → V → ℝ) :
    ∀ {u v : V}, H.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := z) _ q => w u z + walkWeight w q

/-- Weight of the empty walk is `0`. -/
theorem walkWeight_nil {H : SimpleGraph V} (w : V → V → ℝ) (u : V) :
    walkWeight w (.nil : H.Walk u u) = 0 := rfl

/-- Weight of a `cons` walk adds the leading edge weight to the tail walk weight. -/
theorem walkWeight_cons {H : SimpleGraph V} (w : V → V → ℝ) {u v z : V}
    (h : H.Adj u v) (p : H.Walk v z) :
    walkWeight w (.cons h p) = w u v + walkWeight w p := rfl

/-- Nonnegativity of `walkWeight` under nonnegative edge lengths. -/
theorem walkWeight_nonneg {H : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ u v, H.Adj u v → 0 ≤ w u v) :
    ∀ {u v : V} (p : H.Walk u v), 0 ≤ walkWeight w p
  | _, _, .nil => le_rfl
  | u, _, .cons h q => add_nonneg (hw u _ h) (walkWeight_nonneg hw q)

/-- Additivity of `walkWeight` under walk concatenation. -/
theorem walkWeight_append {H : SimpleGraph V} (w : V → V → ℝ) :
    ∀ {u v z : V} (p : H.Walk u v) (q : H.Walk v z),
      walkWeight w (p.append q) = walkWeight w p + walkWeight w q
  | _, _, _, .nil, q => by simp [walkWeight]
  | _, _, _, .cons _ p, q => by simp [walkWeight, walkWeight_append w p q, add_assoc]

/-- Walk weight is monotone under inclusion of subgraphs. -/
theorem walkWeight_mapLe {H₁ H₂ : SimpleGraph V} (h : H₁ ≤ H₂) (w : V → V → ℝ) :
    ∀ {u v : V} (p : H₁.Walk u v), walkWeight w (p.mapLe h) = walkWeight w p
  | _, _, .nil => rfl
  | _, _, .cons _ q => by simp [walkWeight, walkWeight_mapLe h w q]

/-- Shortest-path weighted distance `d_{H, w}(u, v)` (infimum of `walkWeight w p` over all walks
`p : H.Walk u v`). -/
noncomputable def weightedDist (H : SimpleGraph V) (w : V → V → ℝ) (u v : V) : ℝ :=
  sInf {r : ℝ | ∃ p : H.Walk u v, walkWeight w p = r}

/-- Weighted distance is bounded above by the weight of any connecting walk. -/
theorem weightedDist_le_walkWeight {H : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ x y, H.Adj x y → 0 ≤ w x y) {u v : V} (p : H.Walk u v) :
    weightedDist H w u v ≤ walkWeight w p := by
  refine csInf_le ?_ ⟨p, rfl⟩
  exact ⟨0, by rintro _ ⟨q, rfl⟩; exact walkWeight_nonneg hw q⟩

/-- Weighted distance is nonnegative under nonnegative edge weights. -/
theorem weightedDist_nonneg {H : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ x y, H.Adj x y → 0 ≤ w x y) (u v : V) :
    0 ≤ weightedDist H w u v := by
  by_cases hr : H.Reachable u v
  · obtain ⟨p⟩ := hr
    refine le_csInf ⟨walkWeight w p, p, rfl⟩ ?_
    rintro _ ⟨q, rfl⟩
    exact walkWeight_nonneg hw q
  · have hempty : {r : ℝ | ∃ p : H.Walk u v, walkWeight w p = r} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨p, _⟩ ↦ hr ⟨p⟩
    rw [weightedDist, hempty, Real.sInf_empty]

/-- Weighted distance of a vertex to itself is `0`. -/
theorem weightedDist_self {H : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ x y, H.Adj x y → 0 ≤ w x y) (u : V) :
    weightedDist H w u u = 0 :=
  le_antisymm (by simpa [walkWeight] using weightedDist_le_walkWeight hw (.nil : H.Walk u u))
    (weightedDist_nonneg hw u u)

/-- Triangle inequality for weighted shortest-path distances on reachable pairs. -/
theorem weightedDist_triangle {H : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ x y, H.Adj x y → 0 ≤ w x y) {u v z : V}
    (huv : H.Reachable u v) (hvz : H.Reachable v z) :
    weightedDist H w u z ≤ weightedDist H w u v + weightedDist H w v z := by
  obtain ⟨p₀⟩ := huv
  obtain ⟨q₀⟩ := hvz
  have h1 : ∀ p : H.Walk u v, weightedDist H w u z - walkWeight w p ≤ weightedDist H w v z := by
    intro p
    refine le_csInf ⟨walkWeight w q₀, q₀, rfl⟩ ?_
    rintro _ ⟨q, rfl⟩
    have hle := weightedDist_le_walkWeight hw (p.append q)
    rw [walkWeight_append] at hle
    linarith
  have h2 : weightedDist H w u z - weightedDist H w v z ≤ weightedDist H w u v := by
    refine le_csInf ⟨walkWeight w p₀, p₀, rfl⟩ ?_
    rintro _ ⟨p, rfl⟩
    linarith [h1 p]
  linarith

/-- If `weightedDist H w u v < B` and `H.Reachable u v` under nonnegative edge lengths `w`, there
exists an `H`-walk `p` from `u` to `v` with `walkWeight w p < B`. -/
theorem exists_walk_walkWeight_lt {H : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ x y, H.Adj x y → 0 ≤ w x y)
    {u v : V} {B : ℝ} (hreach : H.Reachable u v) (hlt : weightedDist H w u v < B) :
    ∃ p : H.Walk u v, walkWeight w p < B := by
  obtain ⟨p₀⟩ := hreach
  have hne : {r : ℝ | ∃ p : H.Walk u v, walkWeight w p = r}.Nonempty := ⟨walkWeight w p₀, p₀, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ p : H.Walk u v, walkWeight w p = r} :=
    ⟨0, by rintro _ ⟨q, rfl⟩; exact walkWeight_nonneg hw q⟩
  obtain ⟨r, ⟨p, rfl⟩, hr⟩ := (csInf_lt_iff hbdd hne).mp hlt
  exact ⟨p, hr⟩

/-- A subgraph `H ≤ G` is a weighted multiplicative `α`-spanner for edge lengths `w` if every
`G`-reachable pair `(u, v)` remains `H`-reachable with
`weightedDist H w u v ≤ α * weightedDist G w u v` (`main.tex` §2, L190). -/
@[expose] def IsWeightedMultSpanner (G : SimpleGraph V) (w : V → V → ℝ) (α : ℝ)
    (H : SimpleGraph V) : Prop :=
  H ≤ G ∧ ∀ u v : V, G.Reachable u v →
    H.Reachable u v ∧ weightedDist H w u v ≤ α * weightedDist G w u v

/-- **Peleg–Schäffer adjacent-pair sufficiency**: for nonnegative edge weights `w` and `α ≥ 0`,
if `H ≤ G` and every edge `G.Adj u v` has an `H`-walk of weight at most `α * w u v`, then `H` is
a weighted multiplicative `α`-spanner of `(G, w)`. -/
theorem isWeightedMultSpanner_of_adj {G H : SimpleGraph V} {w : V → V → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hw : ∀ x y, G.Adj x y → 0 ≤ w x y) (hHG : H ≤ G)
    (hadj : ∀ u v : V, G.Adj u v →
      H.Reachable u v ∧ weightedDist H w u v ≤ α * w u v) :
    IsWeightedMultSpanner G w α H := by
  have hwH : ∀ x y, H.Adj x y → 0 ≤ w x y := fun x y hxy ↦ hw x y (hHG hxy)
  have hwalk : ∀ {u v : V} (p : G.Walk u v),
      H.Reachable u v ∧ weightedDist H w u v ≤ α * walkWeight w p := by
    intro u v p
    induction p with
    | nil =>
        refine ⟨SimpleGraph.Reachable.refl _, ?_⟩
        rw [weightedDist_self hwH, walkWeight, mul_zero]
    | cons huv q ih =>
        obtain ⟨hr1, hd1⟩ := hadj _ _ huv
        obtain ⟨hr2, hd2⟩ := ih
        refine ⟨hr1.trans hr2, ?_⟩
        have htri := weightedDist_triangle hwH hr1 hr2
        rw [walkWeight, mul_add]
        linarith
  refine ⟨hHG, fun u v hr ↦ ?_⟩
  obtain ⟨p₀⟩ := hr
  refine ⟨(hwalk p₀).1, ?_⟩
  by_cases hα0 : α = 0
  · subst hα0
    simpa using (hwalk p₀).2
  · have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    rw [mul_comm, ← div_le_iff₀ hαpos]
    refine le_csInf ⟨walkWeight w p₀, p₀, rfl⟩ ?_
    rintro _ ⟨q, rfl⟩
    rw [div_le_iff₀ hαpos, mul_comm]
    exact (hwalk q).2

/-- Cut weight `∑_{u ∈ S, v ∈ T} W(u, v)` between two vertex subsets. -/
def cutWeight (G : WeightedGraph V) (S T : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ T, G.weight u v

/-- Evaluation of `cutWeight` as a double sum. -/
theorem cutWeight_eq_sum (G : WeightedGraph V) (S T : Finset V) :
    G.cutWeight S T = ∑ u ∈ S, ∑ v ∈ T, G.weight u v := by rfl

/-- Cut weight is nonnegative. -/
theorem cutWeight_nonneg (G : WeightedGraph V) (S T : Finset V) : 0 ≤ G.cutWeight S T :=
  Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ G.weight_nonneg u v

section FiniteWeighted

variable [Fintype V]

/-- Weighted degree `d_G(v) = ∑ u, W(v, u)`. -/
def weightedDegree (G : WeightedGraph V) (v : V) : ℝ :=
  ∑ u : V, G.weight v u

/-- Evaluation of `weightedDegree` as a sum over all vertices. -/
theorem weightedDegree_eq_sum (G : WeightedGraph V) (v : V) :
    G.weightedDegree v = ∑ u : V, G.weight v u := by rfl

/-- Weighted degrees are nonnegative. -/
theorem weightedDegree_nonneg (G : WeightedGraph V) (v : V) : 0 ≤ G.weightedDegree v :=
  Finset.sum_nonneg fun u _ ↦ G.weight_nonneg v u

/-- Volume `vol_G(S) = ∑_{u ∈ S} d_G(u)` of a vertex subset `S` (`main.tex` L388 & L691). -/
def volume (G : WeightedGraph V) (S : Finset V) : ℝ :=
  ∑ u ∈ S, G.weightedDegree u

/-- Evaluation of `volume` as a sum of weighted degrees. -/
theorem volume_eq_sum (G : WeightedGraph V) (S : Finset V) :
    G.volume S = ∑ u ∈ S, G.weightedDegree u := by rfl

/-- Volume is nonnegative. -/
theorem volume_nonneg (G : WeightedGraph V) (S : Finset V) : 0 ≤ G.volume S :=
  Finset.sum_nonneg fun u _ ↦ G.weightedDegree_nonneg u

/-- Volume is monotone in vertex subsets. -/
theorem volume_mono (G : WeightedGraph V) {S T : Finset V} (h : S ⊆ T) :
    G.volume S ≤ G.volume T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun u _ _ ↦ G.weightedDegree_nonneg u

/-- Volume of a union is bounded by the sum of volumes. -/
theorem volume_union_le [DecidableEq V] (G : WeightedGraph V) (S T : Finset V) :
    G.volume (S ∪ T) ≤ G.volume S + G.volume T := by
  simp only [volume_eq_sum]
  have h := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := G.weightedDegree)
  have hnn : 0 ≤ ∑ u ∈ S ∩ T, G.weightedDegree u :=
    Finset.sum_nonneg fun u _ ↦ G.weightedDegree_nonneg u
  linarith

/-- Combinatorial graph Laplacian `L_G = D_G - W_G`, defined via `CslibFrontier`'s
`Matrix.laplacian`. -/
def combLaplacian [DecidableEq V] (G : WeightedGraph V) : Matrix V V ℝ :=
  G.weightMatrix.laplacian

/-- Symmetry of the combinatorial Laplacian. -/
theorem isSymm_combLaplacian [DecidableEq V] (G : WeightedGraph V) :
    G.combLaplacian.IsSymm := by
  ext u v
  simp only [combLaplacian, Matrix.transpose_apply, Matrix.laplacian_apply, weightMatrix,
    Matrix.of_apply, G.weight_symm v u]
  by_cases h : v = u
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Hermiticity of the real combinatorial Laplacian. -/
theorem isHermitian_combLaplacian [DecidableEq V] (G : WeightedGraph V) :
    G.combLaplacian.IsHermitian :=
  G.isSymm_combLaplacian

/-- Action of `L_G` on a vector `x : V → ℝ`. -/
theorem combLaplacian_mulVec_apply [DecidableEq V] (G : WeightedGraph V) (x : V → ℝ) (u : V) :
    (G.combLaplacian *ᵥ x) u = ∑ v : V, G.weight u v * (x u - x v) := by
  simp only [combLaplacian, Matrix.mulVec, dotProduct, Matrix.laplacian_apply, weightMatrix,
    Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_mul, mul_sub]

/-- Exact quadratic-form (Dirichlet energy) identity
`xᵀ L_G x = (1 / 2) ∑_{u, v} W(u, v) (x u - x v) ^ 2`. -/
theorem dotProduct_combLaplacian_mulVec [DecidableEq V] (G : WeightedGraph V) (x : V → ℝ) :
    x ⬝ᵥ (G.combLaplacian *ᵥ x) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.weight u v * (x u - x v) ^ 2 := by
  have h1 : x ⬝ᵥ (G.combLaplacian *ᵥ x) =
      ∑ u : V, ∑ v : V, G.weight u v * (x u * (x u - x v)) := by
    simp only [dotProduct, combLaplacian_mulVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  have h2 : x ⬝ᵥ (G.combLaplacian *ᵥ x) =
      ∑ u : V, ∑ v : V, G.weight u v * (x v * (x v - x u)) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [G.weight_symm v u]
  have hadd : x ⬝ᵥ (G.combLaplacian *ᵥ x) + x ⬝ᵥ (G.combLaplacian *ᵥ x) =
      ∑ u : V, ∑ v : V,
        (G.weight u v * (x u * (x u - x v)) + G.weight u v * (x v * (x v - x u))) := by
    calc x ⬝ᵥ (G.combLaplacian *ᵥ x) + x ⬝ᵥ (G.combLaplacian *ᵥ x)
        = (∑ u : V, ∑ v : V, G.weight u v * (x u * (x u - x v))) +
            (∑ u : V, ∑ v : V, G.weight u v * (x v * (x v - x u))) :=
          congrArg₂ (· + ·) h1 h2
      _ = ∑ u : V, ∑ v : V,
            (G.weight u v * (x u * (x u - x v)) + G.weight u v * (x v * (x v - x u))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ (Finset.sum_add_distrib).symm
  have hsum : 2 * (x ⬝ᵥ (G.combLaplacian *ᵥ x)) =
      ∑ u : V, ∑ v : V, G.weight u v * (x u - x v) ^ 2 := by
    calc 2 * (x ⬝ᵥ (G.combLaplacian *ᵥ x))
        = x ⬝ᵥ (G.combLaplacian *ᵥ x) + x ⬝ᵥ (G.combLaplacian *ᵥ x) := by ring
      _ = ∑ u : V, ∑ v : V,
            (G.weight u v * (x u * (x u - x v)) + G.weight u v * (x v * (x v - x u))) := hadd
      _ = ∑ u : V, ∑ v : V, G.weight u v * (x u - x v) ^ 2 := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  linarith

/-- Nonnegativity of the Laplacian quadratic form. -/
theorem dotProduct_combLaplacian_mulVec_nonneg [DecidableEq V] (G : WeightedGraph V)
    (x : V → ℝ) :
    0 ≤ x ⬝ᵥ (G.combLaplacian *ᵥ x) := by
  rw [G.dotProduct_combLaplacian_mulVec]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (G.weight_nonneg u v) (sq_nonneg _))

/-- The combinatorial Laplacian is positive semidefinite. -/
theorem posSemidef_combLaplacian [DecidableEq V] (G : WeightedGraph V) :
    G.combLaplacian.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨G.isHermitian_combLaplacian, fun x ↦ ?_⟩
  simpa [star_trivial] using G.dotProduct_combLaplacian_mulVec_nonneg x

/-- Quadratic form of `L_G` is additive in the weighted graph. -/
theorem combLaplacian_add [DecidableEq V] (G₁ G₂ : WeightedGraph V) :
    (G₁.add G₂).combLaplacian = G₁.combLaplacian + G₂.combLaplacian := by
  ext u v
  simp only [combLaplacian, Matrix.add_apply, Matrix.laplacian_apply, weightMatrix,
    Matrix.of_apply, add, Finset.sum_add_distrib]
  split_ifs <;> ring

/-- Quadratic form of `L_G` scales linearly with nonnegative weight rescaling. -/
theorem combLaplacian_scale [DecidableEq V] (c : ℝ) (hc : 0 ≤ c) (G : WeightedGraph V) :
    (G.scale c hc).combLaplacian = c • G.combLaplacian := by
  ext u v
  simp only [combLaplacian, Matrix.smul_apply, smul_eq_mul, Matrix.laplacian_apply, weightMatrix,
    Matrix.of_apply, scale, ← Finset.mul_sum]
  split_ifs <;> ring

/-- Quadratic form of `L_G` on an indicator vector `1_S` equals `cutWeight G S Sᶜ`. -/
theorem dotProduct_combLaplacian_indicator [DecidableEq V] (G : WeightedGraph V)
    (S : Finset V) :
    (fun u ↦ if u ∈ S then (1 : ℝ) else 0) ⬝ᵥ
      (G.combLaplacian *ᵥ (fun u ↦ if u ∈ S then (1 : ℝ) else 0)) =
      G.cutWeight S Sᶜ := by
  rw [G.dotProduct_combLaplacian_mulVec]
  have hterm : ∀ u v : V,
      G.weight u v * ((if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)) ^ 2 =
        (if u ∈ S ∧ v ∉ S then G.weight u v else 0) +
        (if u ∉ S ∧ v ∈ S then G.weight u v else 0) := by
    intro u v
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : ∑ u : V, ∑ v : V, (if u ∈ S ∧ v ∉ S then G.weight u v else 0) =
      G.cutWeight S Sᶜ := by
    rw [cutWeight]
    simp only [← Finset.sum_filter, Finset.filter_and]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      simp only [hu]
      congr 1
      ext v
      simp
    · intro u _ hu
      simp [hu]
  have h2 : ∑ u : V, ∑ v : V, (if u ∉ S ∧ v ∈ S then G.weight u v else 0) =
      G.cutWeight S Sᶜ := by
    rw [Finset.sum_comm]
    have heq : ∑ v : V, ∑ u : V, (if u ∉ S ∧ v ∈ S then G.weight u v else 0) =
        ∑ v : V, ∑ u : V, (if v ∈ S ∧ u ∉ S then G.weight v u else 0) := by
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv, G.weight_symm u v]
    rw [heq, h1]
  rw [h1, h2]
  ring

/-- Quadratic form of `L_G` on a standard basis vector `e_u` equals `weightedDegree G u`. -/
theorem dotProduct_combLaplacian_single [DecidableEq V] (G : WeightedGraph V) (u : V) :
    (Pi.single u (1 : ℝ)) ⬝ᵥ (G.combLaplacian *ᵥ (Pi.single u (1 : ℝ))) = G.weightedDegree u := by
  simp only [dotProduct, combLaplacian, Matrix.mulVec, Matrix.laplacian_apply, weightMatrix,
    Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.weight_self, sub_zero, weightedDegree]

/-- Inverse square-root degree matrix `D_G^{-1/2}` (with `0` at isolated vertices). -/
@[expose] noncomputable def invSqrtDegMatrix [DecidableEq V] (G : WeightedGraph V) :
    Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ (Real.sqrt (G.weightedDegree v))⁻¹

/-- Action of `D_G^{-1/2}` on a vector scales coordinate `v` by `(√d_G(v))⁻¹`. -/
theorem invSqrtDegMatrix_mulVec [DecidableEq V] (G : WeightedGraph V) (x : V → ℝ) (v : V) :
    (G.invSqrtDegMatrix *ᵥ x) v = (Real.sqrt (G.weightedDegree v))⁻¹ * x v := by
  simp [invSqrtDegMatrix, Matrix.mulVec_diagonal]

/-- Square-root degree matrix `D_G^{1/2}`. -/
@[expose] noncomputable def sqrtDegMatrix [DecidableEq V] (G : WeightedGraph V) : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ Real.sqrt (G.weightedDegree v)

/-- Symmetric normalized Laplacian `ℒ_G = D_G^{-1/2} L_G D_G^{-1/2}` (`main.tex` L696). -/
@[expose] noncomputable def normLaplacian [DecidableEq V] (G : WeightedGraph V) : Matrix V V ℝ :=
  G.invSqrtDegMatrix * G.combLaplacian * G.invSqrtDegMatrix

/-- Symmetry / Hermiticity of the normalized Laplacian. -/
theorem isHermitian_normLaplacian [DecidableEq V] (G : WeightedGraph V) :
    G.normLaplacian.IsHermitian := by
  rw [Matrix.IsHermitian, normLaplacian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    invSqrtDegMatrix, Matrix.diagonal_conjTranspose, G.isHermitian_combLaplacian.eq,
    Matrix.mul_assoc]
  have hstar : star (fun v ↦ (Real.sqrt (G.weightedDegree v))⁻¹) =
      fun v ↦ (Real.sqrt (G.weightedDegree v))⁻¹ := by
    funext v; exact star_trivial _
  rw [hstar]

/-- Quadratic form of the normalized Laplacian. -/
theorem dotProduct_normLaplacian_mulVec [DecidableEq V] (G : WeightedGraph V) (y : V → ℝ) :
    y ⬝ᵥ (G.normLaplacian *ᵥ y) =
      (G.invSqrtDegMatrix *ᵥ y) ⬝ᵥ (G.combLaplacian *ᵥ (G.invSqrtDegMatrix *ᵥ y)) := by
  have hsymm : G.invSqrtDegMatrixᵀ = G.invSqrtDegMatrix := by
    simp [invSqrtDegMatrix]
  rw [normLaplacian, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]

/-- Positive semidefiniteness of the normalized Laplacian. -/
theorem posSemidef_normLaplacian [DecidableEq V] (G : WeightedGraph V) :
    G.normLaplacian.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨G.isHermitian_normLaplacian, fun y ↦ ?_⟩
  simp only [star_trivial, G.dotProduct_normLaplacian_mulVec]
  exact G.dotProduct_combLaplacian_mulVec_nonneg (G.invSqrtDegMatrix *ᵥ y)

/-- Ascending eigenvalue enumeration `λ₁(ℒ_G) ≤ λ₂(ℒ_G) ≤ … ≤ λ_n(ℒ_G)` (0-indexed: index `0` is
`λ₁`, index `k` is `λ_{k+1}`). -/
@[expose] noncomputable def normLapEigenvalue [DecidableEq V] (G : WeightedGraph V) :
    Fin (Fintype.card V) → ℝ :=
  fun i ↦ G.isHermitian_normLaplacian.eigenvalues₀ i.rev

/-- `normLapEigenvalue` is monotonically nondecreasing. -/
theorem normLapEigenvalue_mono [DecidableEq V] (G : WeightedGraph V) :
    Monotone G.normLapEigenvalue := by
  intro i j hij
  exact G.isHermitian_normLaplacian.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Every normalized Laplacian eigenvalue is nonnegative. -/
theorem normLapEigenvalue_nonneg [DecidableEq V] (G : WeightedGraph V)
    (i : Fin (Fintype.card V)) :
    0 ≤ G.normLapEigenvalue i := by
  have h := G.posSemidef_normLaplacian.eigenvalues_nonneg
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) i.rev)
  simpa [normLapEigenvalue, Matrix.IsHermitian.eigenvalues] using h

/-- Effective conductance between `s` and `t` via Dirichlet's variational principle:
`C_eff(G; s, t) = inf { xᵀ L_G x | x s = 1, x t = 0 }`. -/
noncomputable def effectiveConductance [DecidableEq V] (G : WeightedGraph V) (s t : V) : ℝ :=
  sInf {r : ℝ | ∃ x : V → ℝ, x s = 1 ∧ x t = 0 ∧ x ⬝ᵥ (G.combLaplacian *ᵥ x) = r}

/-- Effective resistance `R_eff(G; s, t)` (`0` when `s = t`, and `C_eff(G; s, t)⁻¹` otherwise). -/
@[expose] noncomputable def effectiveResistance [DecidableEq V] (G : WeightedGraph V)
    (s t : V) : ℝ :=
  if s = t then 0 else (G.effectiveConductance s t)⁻¹

/-- Effective conductance is nonnegative. -/
theorem effectiveConductance_nonneg [DecidableEq V] (G : WeightedGraph V) (s t : V) :
    0 ≤ G.effectiveConductance s t := by
  by_cases hst : s = t
  · have hempty : {r : ℝ | ∃ x : V → ℝ, x s = 1 ∧ x t = 0 ∧
        x ⬝ᵥ (G.combLaplacian *ᵥ x) = r} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro x ⟨h1, h0, _⟩
      rw [hst] at h1
      linarith
    rw [effectiveConductance, hempty, Real.sInf_empty]
  · refine le_csInf ?_ ?_
    · refine ⟨_, Pi.single s 1, ?_, ?_, rfl⟩
      · simp
      · simp [Ne.symm hst]
    · rintro _ ⟨x, _, _, rfl⟩
      exact G.dotProduct_combLaplacian_mulVec_nonneg x

/-- Effective resistance of a vertex to itself is `0`. -/
theorem effectiveResistance_self [DecidableEq V] (G : WeightedGraph V) (s : V) :
    G.effectiveResistance s s = 0 := by
  simp [effectiveResistance]

/-- Effective resistance between distinct vertices equals the reciprocal of effective
conductance. -/
theorem effectiveResistance_of_ne [DecidableEq V] (G : WeightedGraph V) {s t : V} (hst : s ≠ t) :
    G.effectiveResistance s t = (G.effectiveConductance s t)⁻¹ := by
  simp [effectiveResistance, hst]

/-- Effective resistance is nonnegative. -/
theorem effectiveResistance_nonneg [DecidableEq V] (G : WeightedGraph V) (s t : V) :
    0 ≤ G.effectiveResistance s t := by
  rw [effectiveResistance]
  split_ifs
  · exact le_rfl
  · exact inv_nonneg.mpr (G.effectiveConductance_nonneg s t)

/-- Dirichlet lower bound: for any `x` with `x s = 1` and `x t = 0`,
`C_eff(G; s, t) ≤ xᵀ L_G x`. -/
theorem effectiveConductance_le_quad [DecidableEq V] (G : WeightedGraph V) {s t : V}
    {x : V → ℝ} (hs : x s = 1) (ht : x t = 0) :
    G.effectiveConductance s t ≤ x ⬝ᵥ (G.combLaplacian *ᵥ x) := by
  refine csInf_le ?_ ⟨x, hs, ht, rfl⟩
  exact ⟨0, by rintro _ ⟨y, _, _, rfl⟩; exact G.dotProduct_combLaplacian_mulVec_nonneg y⟩

/-- Dirichlet upper bound: if `s ≠ t` and `c ≤ xᵀ L_G x` for all `x` with `x s = 1` and `x t = 0`,
then `c ≤ C_eff(G; s, t)`. -/
theorem le_effectiveConductance_of_forall_quad [DecidableEq V] (G : WeightedGraph V) {s t : V}
    (hst : s ≠ t) {c : ℝ}
    (hc : ∀ x : V → ℝ, x s = 1 → x t = 0 → c ≤ x ⬝ᵥ (G.combLaplacian *ᵥ x)) :
    c ≤ G.effectiveConductance s t := by
  refine le_csInf ?_ ?_
  · exact ⟨_, Pi.single s 1, by simp, by simp [Ne.symm hst], rfl⟩
  · rintro _ ⟨x, hs, ht, rfl⟩
    exact hc x hs ht

/-- **Rayleigh monotonicity (conductance form)**: increasing edge weights cannot decrease effective
conductance. -/
theorem effectiveConductance_mono [DecidableEq V] {G₁ G₂ : WeightedGraph V}
    (hle : ∀ u v, G₁.weight u v ≤ G₂.weight u v) {s t : V} (hst : s ≠ t) :
    G₁.effectiveConductance s t ≤ G₂.effectiveConductance s t := by
  refine le_effectiveConductance_of_forall_quad G₂ hst fun x hs ht ↦ ?_
  calc G₁.effectiveConductance s t
      ≤ x ⬝ᵥ (G₁.combLaplacian *ᵥ x) := G₁.effectiveConductance_le_quad hs ht
    _ ≤ x ⬝ᵥ (G₂.combLaplacian *ᵥ x) := by
        rw [G₁.dotProduct_combLaplacian_mulVec, G₂.dotProduct_combLaplacian_mulVec]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hle u v) (sq_nonneg _))
          (by norm_num)

/-- **Parallel law (conductance superadditivity)**: for edgewise sum `G₁.add G₂`,
`C_eff(G₁; s, t) + C_eff(G₂; s, t) ≤ C_eff(G₁ + G₂; s, t)`. -/
theorem effectiveConductance_add_ge [DecidableEq V] (G₁ G₂ : WeightedGraph V) {s t : V}
    (hst : s ≠ t) :
    G₁.effectiveConductance s t + G₂.effectiveConductance s t ≤
      (G₁.add G₂).effectiveConductance s t := by
  refine le_effectiveConductance_of_forall_quad (G₁.add G₂) hst fun x hs ht ↦ ?_
  rw [combLaplacian_add, Matrix.add_mulVec, dotProduct_add]
  exact add_le_add (G₁.effectiveConductance_le_quad hs ht)
    (G₂.effectiveConductance_le_quad hs ht)

/-- **Effective resistance potential inequality (`[SS11]`, `eq:Lewf`)**: if `C_eff(G; s, t) > 0`,
then for every `x : V → ℝ`, `(x s - x t) ^ 2 ≤ R_eff(G; s, t) * (xᵀ L_G x)`. -/
theorem sq_sub_le_effectiveResistance_mul_quad [DecidableEq V] (G : WeightedGraph V) {s t : V}
    (hpos : 0 < G.effectiveConductance s t) (x : V → ℝ) :
    (x s - x t) ^ 2 ≤ G.effectiveResistance s t * (x ⬝ᵥ (G.combLaplacian *ᵥ x)) := by
  by_cases hst : s = t
  · subst hst; simp [effectiveResistance]
  · simp only [effectiveResistance, hst, ↓reduceIte]
    by_cases hxeq : x s = x t
    · rw [hxeq, sub_self, zero_pow two_ne_zero]
      exact mul_nonneg (inv_nonneg.mpr hpos.le) (G.dotProduct_combLaplacian_mulVec_nonneg x)
    · have hdne : x s - x t ≠ 0 := sub_ne_zero.mpr hxeq
      let y : V → ℝ := fun v ↦ (x v - x t) / (x s - x t)
      have hys : y s = 1 := div_self hdne
      have hyt : y t = 0 := by simp [y]
      have hyquad : y ⬝ᵥ (G.combLaplacian *ᵥ y) =
          (x ⬝ᵥ (G.combLaplacian *ᵥ x)) / (x s - x t) ^ 2 := by
        rw [G.dotProduct_combLaplacian_mulVec, G.dotProduct_combLaplacian_mulVec]
        have hstep : ∀ u v : V,
            G.weight u v * (y u - y v) ^ 2 =
              G.weight u v * (x u - x v) ^ 2 / (x s - x t) ^ 2 := by
          intro u v
          simp only [y]
          field_simp [hdne]
          ring
        simp_rw [hstep, ← Finset.sum_div]
        ring
      have hc := G.effectiveConductance_le_quad hys hyt
      rw [hyquad] at hc
      have hsqpos : 0 < (x s - x t) ^ 2 := sq_pos_of_ne_zero hdne
      rw [le_div_iff₀ hsqpos] at hc
      rw [inv_mul_eq_div, le_div_iff₀ hpos]
      linarith

/-- **Rayleigh monotonicity (resistance form)**: if `G₁ ≤ G₂` edgewise and `C_eff(G₁; s, t) > 0`,
then `R_eff(G₂; s, t) ≤ R_eff(G₁; s, t)`. -/
theorem effectiveResistance_anti_of_le [DecidableEq V] {G₁ G₂ : WeightedGraph V}
    (hle : ∀ u v, G₁.weight u v ≤ G₂.weight u v) {s t : V}
    (hpos : 0 < G₁.effectiveConductance s t) :
    G₂.effectiveResistance s t ≤ G₁.effectiveResistance s t := by
  by_cases hst : s = t
  · simp [effectiveResistance, hst]
  · simp only [effectiveResistance, hst, ↓reduceIte]
    exact inv_anti₀ hpos (effectiveConductance_mono hle hst)

end FiniteWeighted

end WeightedGraph

/-! ### 2. Spectral Sparsifiers, Conductance, and Cluster Gap -/

section LoewnerDefs

variable {V : Type*}

/-- Matrix Loewner order `A ⪯ B` on real symmetric matrices, defined as `(B - A).PosSemidef`
(matching `L_A ⪯ L_B` in `main.tex` L564). -/
def LoewnerLe (A B : Matrix V V ℝ) : Prop :=
  (B - A).PosSemidef

/-- Reflexivity of Loewner order. -/
theorem loewnerLe_refl (A : Matrix V V ℝ) : LoewnerLe A A := by
  simpa [LoewnerLe] using Matrix.PosSemidef.zero

/-- Transitivity of Loewner order. -/
theorem loewnerLe_trans {A B C : Matrix V V ℝ} (hAB : LoewnerLe A B) (hBC : LoewnerLe B C) :
    LoewnerLe A C := by
  have heq : C - A = (C - B) + (B - A) := by abel
  rw [LoewnerLe, heq]
  exact hBC.add hAB

end LoewnerDefs

section SpectralDefs

variable {V : Type*} [Fintype V]

/-- Loewner order implies pointwise quadratic-form inequality `xᵀ A x ≤ xᵀ B x`. -/
theorem LoewnerLe.quad_le {A B : Matrix V V ℝ} (h : LoewnerLe A B) (x : V → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
  have hnn : 0 ≤ star x ⬝ᵥ ((B - A) *ᵥ x) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 x
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hnn
  linarith

/-- For Hermitian matrices, pointwise quadratic-form dominance implies Loewner order. -/
theorem loewnerLe_of_quad_le {A B : Matrix V V ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hquad : ∀ x : V → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) :
    LoewnerLe A B := by
  rw [LoewnerLe, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hB.sub hA, fun x ↦ ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
  linarith [hquad x]

/-- A weighted graph `H` is a `(1 + ε)`-spectral sparsifier of `G` if `H` is a (possibly
re-weighted) subgraph of `G` (`H.supportGraph ≤ G.supportGraph`) and for every `x : V → ℝ`,
`(1 - ε) xᵀ L_G x ≤ xᵀ L_H x ≤ (1 + ε) xᵀ L_G x` (`main.tex` §3, L200). -/
@[expose] def IsSpectralSparsifier [DecidableEq V] (G H : WeightedGraph V) (ε : ℝ) : Prop :=
  H.supportGraph ≤ G.supportGraph ∧
    ∀ x : V → ℝ,
      (1 - ε) * (x ⬝ᵥ (G.combLaplacian *ᵥ x)) ≤ x ⬝ᵥ (H.combLaplacian *ᵥ x) ∧
      x ⬝ᵥ (H.combLaplacian *ᵥ x) ≤ (1 + ε) * (x ⬝ᵥ (G.combLaplacian *ᵥ x))

/-- Equivalent Loewner-order formulation of `IsSpectralSparsifier`. -/
theorem isSpectralSparsifier_iff_loewner [DecidableEq V] (G H : WeightedGraph V) (ε : ℝ) :
    IsSpectralSparsifier G H ε ↔
      H.supportGraph ≤ G.supportGraph ∧
      LoewnerLe ((1 - ε) • G.combLaplacian) H.combLaplacian ∧
      LoewnerLe H.combLaplacian ((1 + ε) • G.combLaplacian) := by
  have hsmul : ∀ c : ℝ, (c • G.combLaplacian).IsHermitian := fun c ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
      G.isHermitian_combLaplacian.eq]
  constructor
  · rintro ⟨hsub, hq⟩
    refine ⟨hsub, ?_, ?_⟩
    · refine loewnerLe_of_quad_le (hsmul (1 - ε)) H.isHermitian_combLaplacian fun x ↦ ?_
      simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using (hq x).1
    · refine loewnerLe_of_quad_le H.isHermitian_combLaplacian (hsmul (1 + ε)) fun x ↦ ?_
      simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using (hq x).2
  · rintro ⟨hsub, hlo, hhi⟩
    refine ⟨hsub, fun x ↦ ⟨?_, ?_⟩⟩
    · simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hlo.quad_le x
    · simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hhi.quad_le x

/-- One-sided conductance `φ_G(S) = (∑_{u ∈ S, v ∉ S} W(u, v)) / vol_G(S)` of a vertex subset `S`
(`main.tex` L388 & L691). -/
@[expose] noncomputable def oneSidedConductance [DecidableEq V] (G : WeightedGraph V)
    (S : Finset V) : ℝ :=
  G.cutWeight S Sᶜ / G.volume S

/-- Quotient expression for `oneSidedConductance`. -/
theorem oneSidedConductance_eq_div [DecidableEq V] (G : WeightedGraph V) (S : Finset V) :
    oneSidedConductance G S = G.cutWeight S Sᶜ / G.volume S := rfl

/-- One-sided conductance is always nonnegative. -/
theorem oneSidedConductance_nonneg [DecidableEq V] (G : WeightedGraph V) (S : Finset V) :
    0 ≤ oneSidedConductance G S :=
  div_nonneg (G.cutWeight_nonneg S Sᶜ) (G.volume_nonneg S)

/-- A `k`-way partition of `V` into `k` nonempty, pairwise disjoint subsets covering `V`
(`main.tex` L391 & L694). -/
@[expose] def IsKWayPartition [DecidableEq V] (k : ℕ) (A : Fin k → Finset V) : Prop :=
  (∀ i : Fin k, (A i).Nonempty) ∧
  (∀ i j : Fin k, i ≠ j → Disjoint (A i) (A j)) ∧
  Finset.univ.biUnion A = Finset.univ

/-- Maximum conductance across the `k` clusters of a partition `A`. -/
@[expose] noncomputable def partitionConductance [DecidableEq V] (G : WeightedGraph V)
    {k : ℕ} (hk : 0 < k) (A : Fin k → Finset V) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i ↦ oneSidedConductance G (A i)

/-- Every cluster's conductance is bounded above by the partition conductance. -/
theorem le_partitionConductance [DecidableEq V] (G : WeightedGraph V) {k : ℕ} (hk : 0 < k)
    (A : Fin k → Finset V) (i : Fin k) :
    oneSidedConductance G (A i) ≤ partitionConductance G hk A :=
  Finset.le_sup' (f := fun j ↦ oneSidedConductance G (A j)) (Finset.mem_univ i)

/-- Upper-bound characterization of `partitionConductance`. -/
theorem partitionConductance_le_iff [DecidableEq V] (G : WeightedGraph V) {k : ℕ} (hk : 0 < k)
    (A : Fin k → Finset V) {c : ℝ} :
    partitionConductance G hk A ≤ c ↔ ∀ i : Fin k, oneSidedConductance G (A i) ≤ c := by
  unfold partitionConductance
  exact ⟨fun h i ↦ (Finset.le_sup' (f := fun j ↦ oneSidedConductance G (A j))
    (Finset.mem_univ i)).trans h, fun h ↦ Finset.sup'_le _ _ fun i _ ↦ h i⟩

/-- Partition conductance is always nonnegative. -/
theorem partitionConductance_nonneg [DecidableEq V] (G : WeightedGraph V) {k : ℕ} (hk : 0 < k)
    (A : Fin k → Finset V) :
    0 ≤ partitionConductance G hk A :=
  (oneSidedConductance_nonneg G (A ⟨0, hk⟩)).trans (le_partitionConductance G hk A ⟨0, hk⟩)

/-- The `k`-way expansion constant `ρ_G(k) = min_{partition A_1,…,A_k} max_i φ_G(A_i)`
(`main.tex` L392 & L695), returning `0` if no `k`-way partition exists. -/
@[expose] noncomputable def kWayExpansion [DecidableEq V] (G : WeightedGraph V) (k : ℕ) : ℝ :=
  if hk : 0 < k then
    sInf {r : ℝ | ∃ A : Fin k → Finset V, IsKWayPartition k A ∧
      partitionConductance G hk A = r}
  else 0

/-- `kWayExpansion` vanishes at `k = 0`. -/
theorem kWayExpansion_zero [DecidableEq V] (G : WeightedGraph V) :
    kWayExpansion G 0 = 0 := by
  simp [kWayExpansion]

/-- Infimum characterization of `kWayExpansion` for `0 < k`. -/
theorem kWayExpansion_eq_sInf [DecidableEq V] (G : WeightedGraph V) {k : ℕ} (hk : 0 < k) :
    kWayExpansion G k =
      sInf {r : ℝ | ∃ A : Fin k → Finset V, IsKWayPartition k A ∧
        partitionConductance G hk A = r} := by
  simp [kWayExpansion, hk]

/-- The spectral cluster-gap ratio `Υ_G(k) = λ_{k+1}(ℒ_G) / ρ_G(k)` (`main.tex` L393 & L698),
where `G.normLapEigenvalue ⟨k, hk⟩` is the `(k + 1)`-th smallest eigenvalue `λ_{k+1}` of the
normalized Laplacian `ℒ_G` (0-indexed). -/
@[expose] noncomputable def clusterGapRatio [DecidableEq V] (G : WeightedGraph V)
    (k : ℕ) (hk : k < Fintype.card V) : ℝ :=
  G.normLapEigenvalue ⟨k, hk⟩ / kWayExpansion G k

/-- Quotient expression for `clusterGapRatio`. -/
theorem clusterGapRatio_eq_div [DecidableEq V] (G : WeightedGraph V)
    (k : ℕ) (hk : k < Fintype.card V) :
    clusterGapRatio G k hk = G.normLapEigenvalue ⟨k, hk⟩ / kWayExpansion G k := rfl

/-- Symmetric difference of two finite vertex subsets `X Δ Y = (X \ Y) ∪ (Y \ X)` (`main.tex` L394
& L700). -/
@[expose] def symmDiffFinset [DecidableEq V] (X Y : Finset V) : Finset V :=
  (X \ Y) ∪ (Y \ X)

omit [Fintype V] in
/-- Decomposition of `symmDiffFinset` as the union of set differences. -/
theorem symmDiffFinset_eq_union [DecidableEq V] (X Y : Finset V) :
    symmDiffFinset X Y = (X \ Y) ∪ (Y \ X) := rfl

end SpectralDefs

/-! ### 3. Erdős's Girth Conjecture (Explicit Open-Conjecture Hypothesis) -/

/-- **Erdős's girth conjecture** (Erdős 1964, cited in `main.tex` L72 & L447) for parameter `k ≥ 1`:
there exist constants `c > 0` and `n₀` such that for every `n ≥ n₀`, there is an `n`-vertex simple
graph of girth at least `2k + 1` having at least `c * n ^ (1 + 1 / k)` edges. -/
@[expose] def ErdosGirthConjecture (k : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ F : SimpleGraph (Fin n),
      ((2 * k + 1 : ℕ) : ℕ∞) ≤ F.egirth ∧
      ∀ [Fintype F.edgeSet], c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ (F.edgeFinset.card : ℝ)

end Papers.arxiv_2302_09652
