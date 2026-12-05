/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Murmann, Marcel Schmidt, "Harris'
   criterion and Hardy inequalites on graphs", arXiv:2303.07092,
   https://arxiv.org/abs/2303.07092v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedGraph.FormalOperator
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Weighted Graphs, Discrete $p$-Laplacians, Intrinsic Metrics, and Cauchy Boundaries

Foundational definitions for the paper *Harris' criterion and Hardy inequalities on graphs*
(`arXiv:2303.07092`), covering Section 2 setup: weighted graphs, discrete $\ell^p(X, m)$ spaces,
$p$-energy functional $\mathcal{Q}$, discrete $p$-gradient $|\nabla f|$, formal $p$-Laplacian
$\mathcal{L}$ with domain $\mathcal{F}_p$, $p$-intrinsic pseudo metrics with the Rademacher
estimate, path pseudo metrics (`example:path metrics`), and Cauchy boundaries $\partial_\sigma X$
with the truncated boundary distance $\delta_\sigma$.

## Main declarations

* `Papers.arxiv_2303_07092.WeightedGraph`, `WeightedGraph.deg`, `WeightedGraph.Adj`,
  `WeightedGraph.toSimpleGraph`, `WeightedGraph.IsLocallyFinite`, `WeightedGraph.IsConnected`,
  `WeightedGraph.IsTree`.
* `Papers.arxiv_2303_07092.ellPEnergy`, `MemEllP`, `ellPNorm`, `pEnergyENN`, `pEnergy`,
  `HasFiniteEnergy`, `pGradENN`, `pGrad`, `pEnergyENN_eq_tsum_pGradENN`, `InFormalDomain`,
  `pLaplacian`.
* `Papers.arxiv_2303_07092.IsPIntrinsic`, `pGradENN_le_of_lipschitzWith`, `cauchyBoundary`,
  `delta`, `delta_pos_iff_isClosed`, `lipschitzWith_delta`, `pGradENN_delta_le_one`.
* `Papers.arxiv_2303_07092.walkLength`, `pathDist`, `pathPseudoMetricSpace`, `pathMetricSpace`,
  `isPIntrinsic_pathDist_of_weight`, `canonicalEdgeWeight`, `isPIntrinsic_canonicalEdgeWeight`,
  `isPIntrinsic_combDist_iff`.

## Source correspondence

* Section 2 (lines 258–369) and Example 2.1.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology UniformSpace
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2303_07092

private lemma tsum_ofReal_lt_top_iff {α : Type*} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑' x, ENNReal.ofReal (f x)) < ⊤ ↔ Summable f := by
  have hcoe : (fun x ↦ ENNReal.ofReal (f x)) = fun x ↦ ((Real.toNNReal (f x) : ℝ≥0) : ℝ≥0∞) :=
    rfl
  rw [hcoe, lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  simp_rw [Real.coe_toNNReal _ (hf _)]

/-! ### Weighted graphs and combinatorial structure -/

/-- A symmetric weighted graph `b : X → X → [0, ∞)` with zero diagonal and finite vertex degrees
`∑' y, b x y`. -/
@[ext]
structure WeightedGraph (X : Type*) where
  /-- Edge weight function. -/
  b : X → X → ℝ
  /-- Edge weights are nonnegative. -/
  b_nonneg : ∀ x y, 0 ≤ b x y
  /-- Edge weights are symmetric. -/
  b_symm : ∀ x y, b x y = b y x
  /-- Self-loops have weight zero. -/
  b_diag : ∀ x, b x x = 0
  /-- Every vertex has summable outgoing weights. -/
  summable_b : ∀ x, Summable (b x)

namespace WeightedGraph

variable {X : Type*} (G : WeightedGraph X)

/-- Weighted degree `deg(x) = ∑' y, b x y`. -/
def deg (x : X) : ℝ :=
  ∑' y, G.b x y

lemma deg_def (x : X) : G.deg x = ∑' y, G.b x y :=
  rfl

/-- Weighted degree is nonnegative. -/
lemma deg_nonneg (x : X) : 0 ≤ G.deg x :=
  tsum_nonneg (G.b_nonneg x)

/-- Two vertices are connected by an edge if `0 < b x y`. -/
def Adj (x y : X) : Prop :=
  0 < G.b x y

lemma adj_def (x y : X) : G.Adj x y ↔ 0 < G.b x y :=
  Iff.rfl

lemma adj_symm {x y : X} (h : G.Adj x y) : G.Adj y x := by
  simpa [Adj, G.b_symm x y] using h

lemma adj_irrefl (x : X) : ¬G.Adj x x := by
  simp [Adj, G.b_diag x]

/-- The underlying unweighted simple graph of edges with positive weight `0 < b x y`. -/
def toSimpleGraph : SimpleGraph X where
  Adj := G.Adj
  symm := ⟨fun _ _ h ↦ G.adj_symm h⟩
  loopless := ⟨G.adj_irrefl⟩

@[simp]
lemma toSimpleGraph_adj {x y : X} : G.toSimpleGraph.Adj x y ↔ G.Adj x y :=
  Iff.rfl

/-- A weighted graph is locally finite if every vertex has finitely many neighbors. -/
def IsLocallyFinite : Prop :=
  ∀ x, Set.Finite {y | G.Adj x y}

/-- A weighted graph is connected if its underlying simple graph is connected. -/
def IsConnected : Prop :=
  G.toSimpleGraph.Connected

/-- A weighted graph is a tree if its underlying simple graph is a tree. -/
def IsTree : Prop :=
  G.toSimpleGraph.IsTree

lemma deg_pos_of_adj {x y : X} (h : G.Adj x y) : 0 < G.deg x := by
  refine lt_of_lt_of_le h ?_
  exact (G.summable_b x).le_tsum y fun z _ ↦ G.b_nonneg x z

lemma b_eq_zero_of_not_adj {x y : X} (h : ¬G.Adj x y) : G.b x y = 0 :=
  le_antisymm (not_lt.mp h) (G.b_nonneg x y)

/-- Bridge to `_root_.WeightedGraph.IsGraphWeight`: every `WeightedGraph` weight satisfies
`IsGraphWeight G.b`. -/
lemma isGraphWeight : _root_.WeightedGraph.IsGraphWeight G.b :=
  ⟨G.b_nonneg, G.b_symm, G.b_diag, G.summable_b⟩

/-- Bridge to `_root_.WeightedGraph.supportGraph`: `G.toSimpleGraph` equals `supportGraph G.b`. -/
lemma toSimpleGraph_eq_supportGraph :
    G.toSimpleGraph = _root_.WeightedGraph.supportGraph G.b G.isGraphWeight := rfl

/-- Bridge to `_root_.WeightedGraph.weightedDegree`: `G.deg` equals `weightedDegree G.b`. -/
lemma deg_eq_weightedDegree (x : X) : G.deg x = _root_.WeightedGraph.weightedDegree G.b x := rfl

end WeightedGraph

/-! ### Discrete $\ell^p$, $p$-energy, discrete $p$-gradient, and formal $p$-Laplacian -/

section Functionals

variable {X : Type*}

/-- Extended $\ell^p(X, m)$ energy `∑' x, |f x|^p * m x` in `ℝ≥0∞`. -/
def ellPEnergy (m : X → ℝ) (p : ℝ) (f : X → ℝ) : ℝ≥0∞ :=
  ∑' x, ENNReal.ofReal (|f x| ^ p * m x)

lemma ellPEnergy_def (m : X → ℝ) (p : ℝ) (f : X → ℝ) :
    ellPEnergy m p f = ∑' x, ENNReal.ofReal (|f x| ^ p * m x) :=
  rfl

/-- Membership in $\ell^p(X, m)$: finite $\ell^p$ energy. -/
def MemEllP (m : X → ℝ) (p : ℝ) (f : X → ℝ) : Prop :=
  ellPEnergy m p f < ⊤

lemma memEllP_def (m : X → ℝ) (p : ℝ) (f : X → ℝ) :
    MemEllP m p f ↔ ellPEnergy m p f < ⊤ :=
  Iff.rfl

lemma memEllP_iff_summable {m : X → ℝ} (hm : ∀ x, 0 < m x) (p : ℝ) (f : X → ℝ) :
    MemEllP m p f ↔ Summable fun x ↦ |f x| ^ p * m x := by
  rw [MemEllP, ellPEnergy, tsum_ofReal_lt_top_iff]
  intro x
  exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hm x).le

/-- Discrete $\ell^p(X, m)$ norm `(∑' x, |f x|^p * m x) ^ (1 / p)` via `ellPEnergy`. -/
def ellPNorm (m : X → ℝ) (p : ℝ) (f : X → ℝ) : ℝ :=
  (ellPEnergy m p f).toReal ^ (1 / p)

lemma ellPNorm_def (m : X → ℝ) (p : ℝ) (f : X → ℝ) :
    ellPNorm m p f = (ellPEnergy m p f).toReal ^ (1 / p) :=
  rfl

lemma ellPNorm_nonneg (m : X → ℝ) (p : ℝ) (f : X → ℝ) : 0 ≤ ellPNorm m p f :=
  Real.rpow_nonneg ENNReal.toReal_nonneg _

lemma ellPEnergy_eq_ofReal_tsum {m : X → ℝ} (hm : ∀ x, 0 ≤ m x) (p : ℝ) {f : X → ℝ}
    (hf : Summable fun x ↦ |f x| ^ p * m x) :
    ellPEnergy m p f = ENNReal.ofReal (∑' x, |f x| ^ p * m x) := by
  rw [ellPEnergy, ENNReal.ofReal_tsum_of_nonneg (fun x ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hm x)) hf]

lemma ellPNorm_rpow_eq_tsum {m : X → ℝ} (hm : ∀ x, 0 ≤ m x) {p : ℝ} (hp : 0 < p) {f : X → ℝ}
    (hf : Summable fun x ↦ |f x| ^ p * m x) :
    ellPNorm m p f ^ p = ∑' x, |f x| ^ p * m x := by
  rw [ellPNorm, ellPEnergy_eq_ofReal_tsum hm p hf,
    ENNReal.toReal_ofReal (tsum_nonneg fun x ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hm x)),
    ← Real.rpow_mul (tsum_nonneg fun x ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hm x)),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Extended $p$-energy functional $\mathcal{Q}(f) = \frac{1}{p} \sum_{x, y} b(x, y) |f(x)-f(y)|^p$
in `ℝ≥0∞`. -/
def pEnergyENN (G : WeightedGraph X) (p : ℝ) (f : X → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal p)⁻¹ * ∑' xy : X × X, ENNReal.ofReal (G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p)

lemma pEnergyENN_def (G : WeightedGraph X) (p : ℝ) (f : X → ℝ) :
    pEnergyENN G p f =
      (ENNReal.ofReal p)⁻¹ *
        ∑' xy : X × X, ENNReal.ofReal (G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p) :=
  rfl

/-- Real-valued $p$-energy `(pEnergyENN G p f).toReal`. -/
def pEnergy (G : WeightedGraph X) (p : ℝ) (f : X → ℝ) : ℝ :=
  (pEnergyENN G p f).toReal

lemma pEnergy_def (G : WeightedGraph X) (p : ℝ) (f : X → ℝ) :
    pEnergy G p f = (pEnergyENN G p f).toReal :=
  rfl

lemma pEnergy_nonneg (G : WeightedGraph X) (p : ℝ) (f : X → ℝ) : 0 ≤ pEnergy G p f :=
  ENNReal.toReal_nonneg

/-- Space $\mathcal{D}$ of functions of finite $p$-energy. -/
def HasFiniteEnergy (G : WeightedGraph X) (p : ℝ) (f : X → ℝ) : Prop :=
  pEnergyENN G p f < ⊤

lemma hasFiniteEnergy_def (G : WeightedGraph X) (p : ℝ) (f : X → ℝ) :
    HasFiniteEnergy G p f ↔ pEnergyENN G p f < ⊤ :=
  Iff.rfl

lemma hasFiniteEnergy_iff_summable (G : WeightedGraph X) {p : ℝ} (hp : 0 < p) (f : X → ℝ) :
    HasFiniteEnergy G p f ↔ Summable fun xy : X × X ↦ G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p := by
  have hp0 : (ENNReal.ofReal p)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hpTop : (ENNReal.ofReal p)⁻¹ < ⊤ := lt_top_iff_ne_top.mpr <| by
    rw [ne_eq, ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero]
    exact not_le.mpr hp
  rw [HasFiniteEnergy, pEnergyENN, ENNReal.mul_lt_top_iff]
  have hiff : ((ENNReal.ofReal p)⁻¹ < ⊤ ∧
      ∑' xy : X × X, ENNReal.ofReal (G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p) < ⊤) ∨
      (ENNReal.ofReal p)⁻¹ = 0 ∨
      ∑' xy : X × X, ENNReal.ofReal (G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p) = 0 ↔
      ∑' xy : X × X, ENNReal.ofReal (G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p) < ⊤ := by
    simp only [hpTop, true_and, hp0, false_or]
    exact ⟨fun h ↦ h.elim id fun h0 ↦ h0 ▸ ENNReal.zero_lt_top, Or.inl⟩
  rw [hiff, tsum_ofReal_lt_top_iff]
  intro xy
  exact mul_nonneg (G.b_nonneg _ _) (Real.rpow_nonneg (abs_nonneg _) _)

lemma pEnergyENN_eq_ofReal_tsum (G : WeightedGraph X) {p : ℝ} (hp : 0 < p) {f : X → ℝ}
    (hf : Summable fun xy : X × X ↦ G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p) :
    pEnergyENN G p f =
      ENNReal.ofReal (p⁻¹ * ∑' xy : X × X, G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p) := by
  rw [pEnergyENN, ← ENNReal.ofReal_inv_of_pos hp,
    ← ENNReal.ofReal_tsum_of_nonneg (fun xy ↦ mul_nonneg (G.b_nonneg _ _)
      (Real.rpow_nonneg (abs_nonneg _) _)) hf,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]

lemma pEnergy_eq_tsum (G : WeightedGraph X) {p : ℝ} (hp : 0 < p) {f : X → ℝ}
    (hf : Summable fun xy : X × X ↦ G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p) :
    pEnergy G p f = p⁻¹ * ∑' xy : X × X, G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p := by
  rw [pEnergy, pEnergyENN_eq_ofReal_tsum G hp hf, ENNReal.toReal_ofReal]
  exact mul_nonneg (inv_nonneg.mpr hp.le)
    (tsum_nonneg fun xy ↦ mul_nonneg (G.b_nonneg _ _) (Real.rpow_nonneg (abs_nonneg _) _))

/-- Norm of the discrete $p$-gradient $|\nabla f|(x) \in [0, \infty]$. -/
def pGradENN (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) (f : X → ℝ) (x : X) : ℝ≥0∞ :=
  ((ENNReal.ofReal (m x))⁻¹ * ∑' y, ENNReal.ofReal (G.b x y * |f x - f y| ^ p)) ^ (1 / p)

lemma pGradENN_def (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) (f : X → ℝ) (x : X) :
    pGradENN G m p f x =
      ((ENNReal.ofReal (m x))⁻¹ * ∑' y, ENNReal.ofReal (G.b x y * |f x - f y| ^ p)) ^ (1 / p) :=
  rfl

/-- Real-valued discrete $p$-gradient norm `(pGradENN G m p f x).toReal`. -/
def pGrad (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  (pGradENN G m p f x).toReal

lemma pGrad_def (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) (f : X → ℝ) (x : X) :
    pGrad G m p f x = (pGradENN G m p f x).toReal :=
  rfl

lemma pGrad_nonneg (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) (f : X → ℝ) (x : X) :
    0 ≤ pGrad G m p f x :=
  ENNReal.toReal_nonneg

lemma pGradENN_rpow (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 0 < p)
    (f : X → ℝ) (x : X) :
    pGradENN G m p f x ^ p * ENNReal.ofReal (m x) =
      ∑' y, ENNReal.ofReal (G.b x y * |f x - f y| ^ p) := by
  rw [pGradENN, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
    mul_comm ((ENNReal.ofReal (m x))⁻¹) _, mul_assoc, ENNReal.inv_mul_cancel, mul_one]
  · exact (ENNReal.ofReal_pos.mpr (hm x)).ne'
  · exact ENNReal.ofReal_ne_top

/-- Relation $\mathcal{Q}(f) = \frac{1}{p} \sum_{x \in X} |\nabla f|^p(x) m(x)$ in `ℝ≥0∞`. -/
lemma pEnergyENN_eq_tsum_pGradENN (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {p : ℝ} (hp : 0 < p) (f : X → ℝ) :
    pEnergyENN G p f =
      (ENNReal.ofReal p)⁻¹ * ∑' x, pGradENN G m p f x ^ p * ENNReal.ofReal (m x) := by
  rw [pEnergyENN, tsum_prod']
  congr 1
  refine tsum_congr fun x ↦ ?_
  exact (pGradENN_rpow G hm hp f x).symm

/-- Domain $\mathcal{F}_p$ of the formal $p$-Laplacian. -/
def InFormalDomain (G : WeightedGraph X) (p : ℝ) (f : X → ℝ) : Prop :=
  ∀ x, Summable fun y ↦ G.b x y * |f x - f y| ^ (p - 1)

lemma inFormalDomain_def (G : WeightedGraph X) (p : ℝ) (f : X → ℝ) :
    InFormalDomain G p f ↔ ∀ x, Summable fun y ↦ G.b x y * |f x - f y| ^ (p - 1) :=
  Iff.rfl

/-- Formal $p$-Laplacian $\mathcal{L} f(x) = \frac{1}{m(x)} \sum_{y \in X} b(x,y) (f(x) - f(y))
|f(x) - f(y)|^{p-2}$, with the `0 / 0 = 0` convention automatically satisfied since
`0 * |0|^(p - 2) = 0`. -/
def pLaplacian (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  (m x)⁻¹ * ∑' y, G.b x y * (f x - f y) * |f x - f y| ^ (p - 2)

lemma pLaplacian_def (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) (f : X → ℝ) (x : X) :
    pLaplacian G m p f x = (m x)⁻¹ * ∑' y, G.b x y * (f x - f y) * |f x - f y| ^ (p - 2) :=
  rfl

lemma abs_sub_mul_abs_rpow_sub_two_le (a p : ℝ) :
    |a * |a| ^ (p - 2)| ≤ |a| ^ (p - 1) := by
  by_cases ha : a = 0
  · subst ha
    simp [Real.rpow_nonneg (le_refl (0 : ℝ))]
  · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _)]
    have ha0 : 0 < |a| := abs_pos.mpr ha
    conv_lhs => lhs; rw [← Real.rpow_one |a|]
    rw [← Real.rpow_add ha0]
    ring_nf
    exact le_rfl

lemma summable_pLaplacian_term (G : WeightedGraph X) {p : ℝ} (_hp : 1 ≤ p) {f : X → ℝ}
    (hf : InFormalDomain G p f) (x : X) :
    Summable fun y ↦ G.b x y * (f x - f y) * |f x - f y| ^ (p - 2) := by
  refine Summable.of_norm_bounded (hf x) fun y ↦ ?_
  rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (G.b_nonneg x y)]
  exact mul_le_mul_of_nonneg_left (abs_sub_mul_abs_rpow_sub_two_le (f x - f y) p) (G.b_nonneg x y)

end Functionals

/-! ### Intrinsic pseudo metrics, Rademacher bound, and Cauchy boundary -/

section IntrinsicAndBoundary

variable {X : Type*}

/-- A pseudo metric on `X` is $p$-intrinsic for `(G, m)` if
`\frac{1}{m(x)} \sum_{y \in X} b(x, y) \sigma(x, y)^p \le 1` for every `x : X`. -/
def IsPIntrinsic (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) [PseudoMetricSpace X] : Prop :=
  ∀ x, (ENNReal.ofReal (m x))⁻¹ * ∑' y, ENNReal.ofReal (G.b x y * (dist x y) ^ p) ≤ 1

lemma isPIntrinsic_def (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) [PseudoMetricSpace X] :
    IsPIntrinsic G m p ↔
      ∀ x, (ENNReal.ofReal (m x))⁻¹ * ∑' y, ENNReal.ofReal (G.b x y * (dist x y) ^ p) ≤ 1 :=
  Iff.rfl

lemma isPIntrinsic_iff_summable_and_le (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {p : ℝ} (_hp : 0 ≤ p) [PseudoMetricSpace X] :
    IsPIntrinsic G m p ↔
      ∀ x, Summable (fun y ↦ G.b x y * (dist x y) ^ p) ∧
        (m x)⁻¹ * (∑' y, G.b x y * (dist x y) ^ p) ≤ 1 := by
  constructor
  · intro h x
    have hx := h x
    have hlt : (ENNReal.ofReal (m x))⁻¹ * ∑' y, ENNReal.ofReal (G.b x y * (dist x y) ^ p) < ⊤ :=
      lt_of_le_of_lt hx ENNReal.one_lt_top
    have hm_inv_ne0 : (ENNReal.ofReal (m x))⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
    have htsum_lt : ∑' y, ENNReal.ofReal (G.b x y * (dist x y) ^ p) < ⊤ := by
      rw [ENNReal.mul_lt_top_iff] at hlt
      rcases hlt with ⟨_, h2⟩ | h0 | h0
      · exact h2
      · exact absurd h0 hm_inv_ne0
      · simp [h0]
    have hnn : ∀ y, 0 ≤ G.b x y * (dist x y) ^ p := fun y ↦
      mul_nonneg (G.b_nonneg _ _) (Real.rpow_nonneg dist_nonneg _)
    have hsum : Summable fun y ↦ G.b x y * (dist x y) ^ p :=
      (tsum_ofReal_lt_top_iff hnn).mp htsum_lt
    refine ⟨hsum, ?_⟩
    rw [← ENNReal.ofReal_inv_of_pos (hm x),
      ← ENNReal.ofReal_tsum_of_nonneg hnn hsum, ← ENNReal.ofReal_mul (inv_nonneg.mpr (hm x).le),
      ← ENNReal.ofReal_one] at hx
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hx
  · intro h x
    obtain ⟨hsum, hle⟩ := h x
    have hnn : ∀ y, 0 ≤ G.b x y * (dist x y) ^ p := fun y ↦
      mul_nonneg (G.b_nonneg _ _) (Real.rpow_nonneg dist_nonneg _)
    rw [← ENNReal.ofReal_inv_of_pos (hm x),
      ← ENNReal.ofReal_tsum_of_nonneg hnn hsum, ← ENNReal.ofReal_mul (inv_nonneg.mpr (hm x).le)]
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_one

/-- Rademacher-type property: if `σ` is $p$-intrinsic and `f` is `L`-Lipschitz with respect to
`σ`, then `|∇ f|(x) ≤ L` for all `x : X`. -/
lemma pGradENN_le_of_lipschitzWith (G : WeightedGraph X) (m : X → ℝ)
    {p : ℝ} (hp : 0 < p) [PseudoMetricSpace X] (hσ : IsPIntrinsic G m p)
    {L : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith L f) (x : X) :
    pGradENN G m p f x ≤ L := by
  have h1 : (ENNReal.ofReal (m x))⁻¹ * ∑' y, ENNReal.ofReal (G.b x y * |f x - f y| ^ p) ≤
      (L : ℝ≥0∞) ^ p := by
    have hstep : ∑' y, ENNReal.ofReal (G.b x y * |f x - f y| ^ p) ≤
        ENNReal.ofReal ((L : ℝ) ^ p) * ∑' y, ENNReal.ofReal (G.b x y * (dist x y) ^ p) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun y ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg L.coe_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlip : |f x - f y| ≤ (L : ℝ) * dist x y := by
        simpa [Real.dist_eq] using hf.dist_le_mul x y
      have hrpow : |f x - f y| ^ p ≤ ((L : ℝ) * dist x y) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) hlip hp.le
      rw [Real.mul_rpow L.coe_nonneg dist_nonneg] at hrpow
      calc G.b x y * |f x - f y| ^ p ≤ G.b x y * ((L : ℝ) ^ p * dist x y ^ p) :=
            mul_le_mul_of_nonneg_left hrpow (G.b_nonneg x y)
        _ = (L : ℝ) ^ p * (G.b x y * dist x y ^ p) := by ring
    calc (ENNReal.ofReal (m x))⁻¹ * ∑' y, ENNReal.ofReal (G.b x y * |f x - f y| ^ p)
        ≤ (ENNReal.ofReal (m x))⁻¹ *
            (ENNReal.ofReal ((L : ℝ) ^ p) * ∑' y, ENNReal.ofReal (G.b x y * (dist x y) ^ p)) :=
          mul_le_mul_right hstep _
      _ = ENNReal.ofReal ((L : ℝ) ^ p) *
            ((ENNReal.ofReal (m x))⁻¹ * ∑' y, ENNReal.ofReal (G.b x y * (dist x y) ^ p)) := by ring
      _ ≤ ENNReal.ofReal ((L : ℝ) ^ p) * 1 := mul_le_mul_right (hσ x) _
      _ = (L : ℝ≥0∞) ^ p := by
          rw [mul_one, ← NNReal.coe_rpow, ENNReal.ofReal_coe_nnreal,
            ENNReal.coe_rpow_of_nonneg L hp.le]
  rw [pGradENN]
  calc ((ENNReal.ofReal (m x))⁻¹ * ∑' y, ENNReal.ofReal (G.b x y * |f x - f y| ^ p)) ^ (1 / p)
      ≤ ((L : ℝ≥0∞) ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr hp.le)
    _ = L := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- Cauchy boundary $\partial_\sigma X = \overline{X}^\sigma \setminus X$ in the metric
completion of `(X, σ)`. -/
def cauchyBoundary (X : Type*) [PseudoMetricSpace X] : Set (Completion X) :=
  (Set.range ((↑) : X → Completion X))ᶜ

lemma cauchyBoundary_def (X : Type*) [PseudoMetricSpace X] :
    cauchyBoundary X = (Set.range ((↑) : X → Completion X))ᶜ :=
  rfl

/-- Truncated boundary distance $\delta_\sigma(x) = \sigma(x, \partial_\sigma X) \wedge D$, with
$\delta_\sigma(x) = D$ when $\partial_\sigma X = \emptyset$. -/
def delta (X : Type*) [PseudoMetricSpace X] (D : ℝ) (x : X) : ℝ :=
  (min (Metric.infEDist (x : Completion X) (cauchyBoundary X)) (ENNReal.ofReal D)).toReal

lemma delta_def (X : Type*) [PseudoMetricSpace X] (D : ℝ) (x : X) :
    delta X D x =
      (min (Metric.infEDist (x : Completion X) (cauchyBoundary X)) (ENNReal.ofReal D)).toReal :=
  rfl

lemma delta_nonneg (X : Type*) [PseudoMetricSpace X] (D : ℝ) (x : X) : 0 ≤ delta X D x :=
  ENNReal.toReal_nonneg

lemma delta_le (X : Type*) [PseudoMetricSpace X] {D : ℝ} (hD : 0 ≤ D) (x : X) :
    delta X D x ≤ D := by
  calc delta X D x
      ≤ (ENNReal.ofReal D).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)
    _ = D := ENNReal.toReal_ofReal hD

lemma delta_eq_of_cauchyBoundary_empty (X : Type*) [PseudoMetricSpace X] {D : ℝ} (hD : 0 ≤ D)
    (hempty : cauchyBoundary X = ∅) (x : X) : delta X D x = D := by
  simp [delta, hempty, hD]

lemma delta_eq_min_infDist (X : Type*) [PseudoMetricSpace X] {D : ℝ} (hD : 0 ≤ D)
    (hne : (cauchyBoundary X).Nonempty) (x : X) :
    delta X D x = min (Metric.infDist (x : Completion X) (cauchyBoundary X)) D := by
  rw [delta, ENNReal.toReal_min (Metric.infEDist_ne_top hne) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hD]
  rfl

/-- $\delta_\sigma(x) > 0$ for all `x ∈ X` if and only if $\partial_\sigma X$ is closed in
$\overline{X}^\sigma$. -/
lemma delta_pos_iff_isClosed (X : Type*) [PseudoMetricSpace X] {D : ℝ} (hD : 0 < D) :
    (∀ x : X, 0 < delta X D x) ↔ IsClosed (cauchyBoundary X) := by
  by_cases hempty : cauchyBoundary X = ∅
  · simp [hempty, delta_eq_of_cauchyBoundary_empty X hD.le hempty, hD]
  have hne : (cauchyBoundary X).Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
  constructor
  · intro hpos
    rw [← closure_subset_iff_isClosed]
    intro z hz
    by_contra hz_not
    have hz_mem : z ∈ Set.range ((↑) : X → Completion X) := by
      simpa [cauchyBoundary] using hz_not
    obtain ⟨x, rfl⟩ := hz_mem
    have hinf : Metric.infDist (x : Completion X) (cauchyBoundary X) = 0 :=
      (Metric.mem_closure_iff_infDist_zero hne).mp hz
    have h0 := hpos x
    rw [delta_eq_min_infDist X hD.le hne x, hinf, min_eq_left hD.le] at h0
    exact lt_irrefl 0 h0
  · intro hclosed x
    have hx_not : (x : Completion X) ∉ cauchyBoundary X := by
      simp [cauchyBoundary]
    have hpos : 0 < Metric.infDist (x : Completion X) (cauchyBoundary X) :=
      (hclosed.notMem_iff_infDist_pos hne).mp hx_not
    rw [delta_eq_min_infDist X hD.le hne x]
    exact lt_min hpos hD

/-- $\delta_\sigma$ is `1`-Lipschitz with respect to $\sigma$. -/
lemma lipschitzWith_delta (X : Type*) [PseudoMetricSpace X] (D : ℝ) :
    LipschitzWith 1 (delta X D) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  by_cases hD : D ≤ 0
  · have hDx : delta X D x = 0 := by simp [delta, ENNReal.ofReal_of_nonpos hD]
    have hDy : delta X D y = 0 := by simp [delta, ENNReal.ofReal_of_nonpos hD]
    simp [hDx, hDy, dist_nonneg]
  have hDpos : 0 ≤ D := (not_le.mp hD).le
  by_cases hempty : cauchyBoundary X = ∅
  · simp [delta_eq_of_cauchyBoundary_empty X hDpos hempty, dist_nonneg]
  have hne : (cauchyBoundary X).Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
  rw [delta_eq_min_infDist X hDpos hne x, delta_eq_min_infDist X hDpos hne y]
  have h1 : Metric.infDist (x : Completion X) (cauchyBoundary X) -
      Metric.infDist (y : Completion X) (cauchyBoundary X) ≤ dist x y := by
    rw [← Completion.dist_eq x y]
    linarith [Metric.infDist_le_infDist_add_dist (x := (x : Completion X))
      (y := (y : Completion X)) (s := cauchyBoundary X)]
  have h2 : Metric.infDist (y : Completion X) (cauchyBoundary X) -
      Metric.infDist (x : Completion X) (cauchyBoundary X) ≤ dist x y := by
    rw [← Completion.dist_eq x y, dist_comm (x : Completion X) y]
    linarith [Metric.infDist_le_infDist_add_dist (x := (y : Completion X))
      (y := (x : Completion X)) (s := cauchyBoundary X)]
  have hinf : |Metric.infDist (x : Completion X) (cauchyBoundary X) -
      Metric.infDist (y : Completion X) (cauchyBoundary X)| ≤ dist x y :=
    abs_sub_le_iff.mpr ⟨h1, h2⟩
  exact (abs_min_sub_min_le_max (Metric.infDist (x : Completion X) (cauchyBoundary X))
    D (Metric.infDist (y : Completion X) (cauchyBoundary X)) D).trans
    (by simpa [sub_self] using max_le hinf dist_nonneg)

lemma pGradENN_delta_le_one (G : WeightedGraph X) (m : X → ℝ)
    {p : ℝ} (hp : 0 < p) [PseudoMetricSpace X] (hσ : IsPIntrinsic G m p) (D : ℝ) (x : X) :
    pGradENN G m p (delta X D) x ≤ 1 := by
  simpa using pGradENN_le_of_lipschitzWith G m hp hσ (lipschitzWith_delta X D) x

end IntrinsicAndBoundary

/-! ### Path pseudo metrics (Example 2.1) -/

section PathMetric

variable {X : Type*}

/-- Length of a finite walk with respect to edge weights `w : X → X → ℝ`. -/
def walkLength {G : WeightedGraph X} (w : X → X → ℝ) :
    ∀ {x y : X}, G.toSimpleGraph.Walk x y → ℝ
  | _, _, .nil => 0
  | x, _, .cons (v := z) _ γ => w x z + walkLength w γ

@[simp]
lemma walkLength_nil {G : WeightedGraph X} (w : X → X → ℝ) (x : X) :
    walkLength w (.nil : G.toSimpleGraph.Walk x x) = 0 :=
  rfl

@[simp]
lemma walkLength_cons {G : WeightedGraph X} (w : X → X → ℝ) {x z y : X}
    (h : G.toSimpleGraph.Adj x z) (γ : G.toSimpleGraph.Walk z y) :
    walkLength w (.cons h γ) = w x z + walkLength w γ :=
  rfl

lemma walkLength_append {G : WeightedGraph X} (w : X → X → ℝ) {x y z : X}
    (γ₁ : G.toSimpleGraph.Walk x y) (γ₂ : G.toSimpleGraph.Walk y z) :
    walkLength w (γ₁.append γ₂) = walkLength w γ₁ + walkLength w γ₂ := by
  induction γ₁ with
  | nil => simp
  | cons h γ ih => simp [ih, add_assoc]

lemma walkLength_reverse {G : WeightedGraph X} (w : X → X → ℝ)
    (hw : ∀ x y, w x y = w y x) {x y : X} (γ : G.toSimpleGraph.Walk x y) :
    walkLength w γ.reverse = walkLength w γ := by
  induction γ with
  | nil => simp
  | @cons a b c h γ ih =>
    simp [walkLength_append, ih, hw b a, add_comm]

lemma walkLength_nonneg {G : WeightedGraph X} (w : X → X → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) {x y : X} (γ : G.toSimpleGraph.Walk x y) :
    0 ≤ walkLength w γ := by
  induction γ with
  | nil => exact le_rfl
  | cons _ _ ih => exact add_nonneg (hw _ _) ih

/-- Path pseudo metric `d_w(x, y) = inf { L_w(γ) | γ path connecting x and y }`. -/
def pathDist (G : WeightedGraph X) (w : X → X → ℝ) (x y : X) : ℝ :=
  sInf { L : ℝ | ∃ γ : G.toSimpleGraph.Walk x y, walkLength w γ = L }

lemma pathDist_def (G : WeightedGraph X) (w : X → X → ℝ) (x y : X) :
    pathDist G w x y = sInf { L : ℝ | ∃ γ : G.toSimpleGraph.Walk x y, walkLength w γ = L } :=
  rfl

lemma pathDist_nonneg (G : WeightedGraph X) (w : X → X → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (x y : X) : 0 ≤ pathDist G w x y := by
  apply Real.sInf_nonneg
  rintro _ ⟨γ, rfl⟩
  exact walkLength_nonneg w hw γ

lemma pathDist_self (G : WeightedGraph X) (w : X → X → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (x : X) : pathDist G w x x = 0 := by
  apply le_antisymm _ (pathDist_nonneg G w hw x x)
  apply csInf_le ⟨0, by rintro _ ⟨γ, rfl⟩; exact walkLength_nonneg w hw γ⟩
  exact ⟨.nil, rfl⟩

lemma pathDist_le_walkLength (G : WeightedGraph X) (w : X → X → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    {x y : X} (γ : G.toSimpleGraph.Walk x y) : pathDist G w x y ≤ walkLength w γ := by
  apply csInf_le ⟨0, by rintro _ ⟨γ', rfl⟩; exact walkLength_nonneg w hw γ'⟩
  exact ⟨γ, rfl⟩

lemma pathDist_le_weight (G : WeightedGraph X) (w : X → X → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    {x y : X} (h : G.Adj x y) : pathDist G w x y ≤ w x y := by
  simpa using pathDist_le_walkLength G w hw (.cons (G.toSimpleGraph_adj.mpr h) .nil)

lemma pathDist_comm (G : WeightedGraph X) (w : X → X → ℝ) (hw_symm : ∀ x y, w x y = w y x)
    (x y : X) : pathDist G w x y = pathDist G w y x := by
  have hset : { L : ℝ | ∃ γ : G.toSimpleGraph.Walk x y, walkLength w γ = L } =
      { L : ℝ | ∃ γ : G.toSimpleGraph.Walk y x, walkLength w γ = L } := by
    ext L
    constructor
    · rintro ⟨γ, rfl⟩
      exact ⟨γ.reverse, walkLength_reverse w hw_symm γ⟩
    · rintro ⟨γ, rfl⟩
      exact ⟨γ.reverse, walkLength_reverse w hw_symm γ⟩
  simp only [pathDist, hset]

lemma pathDist_triangle (G : WeightedGraph X) (hconn : G.IsConnected) (w : X → X → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (x y z : X) :
    pathDist G w x z ≤ pathDist G w x y + pathDist G w y z := by
  have hxy : { L : ℝ | ∃ γ : G.toSimpleGraph.Walk x y, walkLength w γ = L }.Nonempty := by
    obtain ⟨γ⟩ := hconn.preconnected x y
    exact ⟨walkLength w γ, γ, rfl⟩
  have hyz : { L : ℝ | ∃ γ : G.toSimpleGraph.Walk y z, walkLength w γ = L }.Nonempty := by
    obtain ⟨γ⟩ := hconn.preconnected y z
    exact ⟨walkLength w γ, γ, rfl⟩
  have hle : ∀ L₁ ∈ { L : ℝ | ∃ γ : G.toSimpleGraph.Walk x y, walkLength w γ = L },
      ∀ L₂ ∈ { L : ℝ | ∃ γ : G.toSimpleGraph.Walk y z, walkLength w γ = L },
      pathDist G w x z ≤ L₁ + L₂ := by
    rintro _ ⟨γ₁, rfl⟩ _ ⟨γ₂, rfl⟩
    rw [← walkLength_append w γ₁ γ₂]
    exact pathDist_le_walkLength G w hw (γ₁.append γ₂)
  have hstep : ∀ L₁ ∈ { L : ℝ | ∃ γ : G.toSimpleGraph.Walk x y, walkLength w γ = L },
      pathDist G w x z - L₁ ≤ pathDist G w y z := fun L₁ hL₁ ↦ by
    refine le_csInf hyz fun L₂ hL₂ ↦ ?_
    exact sub_le_iff_le_add'.mpr (hle L₁ hL₁ L₂ hL₂)
  have hfinal : pathDist G w x z - pathDist G w y z ≤ pathDist G w x y := by
    refine le_csInf hxy fun L₁ hL₁ ↦ ?_
    exact sub_le_iff_le_add.mpr (by linarith [hstep L₁ hL₁])
  linarith

/-- The path pseudo metric space `(X, d_w)` induced by a symmetric nonnegative weight `w`. -/
@[instance_reducible]
def pathPseudoMetricSpace (G : WeightedGraph X) (hconn : G.IsConnected) (w : X → X → ℝ)
    (hw_nonneg : ∀ x y, 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x) :
    PseudoMetricSpace X where
  dist := pathDist G w
  dist_self := pathDist_self G w hw_nonneg
  dist_comm := pathDist_comm G w hw_symm
  dist_triangle := pathDist_triangle G hconn w hw_nonneg

lemma pathPseudoMetricSpace_dist (G : WeightedGraph X) (hconn : G.IsConnected) (w : X → X → ℝ)
    (hw_nonneg : ∀ x y, 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x) (x y : X) :
    @dist X (pathPseudoMetricSpace G hconn w hw_nonneg hw_symm).toDist x y = pathDist G w x y :=
  rfl

lemma exists_pos_lower_bound_pathDist_of_isLocallyFinite (G : WeightedGraph X)
    (hconn : G.IsConnected) (hlf : G.IsLocallyFinite) (w : X → X → ℝ)
    (hw_nonneg : ∀ x y, 0 ≤ w x y) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y) (x : X) :
    ∃ r > 0, ∀ y, y ≠ x → r ≤ pathDist G w x y := by
  by_cases hnbr : {y | G.Adj x y}.Nonempty
  · have hfin : (hlf x).toFinset.Nonempty := by simpa using hnbr
    obtain ⟨z, hz, hzmin⟩ := (hlf x).toFinset.exists_min_image (fun y ↦ w x y) hfin
    have hzadj : G.Adj x z := (Set.Finite.mem_toFinset (hlf x)).mp hz
    refine ⟨w x z, hw_pos x z hzadj, fun y hyx ↦ ?_⟩
    obtain ⟨γ₀⟩ := hconn.preconnected x y
    rw [pathDist]
    refine le_csInf ⟨walkLength w γ₀, γ₀, rfl⟩ ?_
    rintro _ ⟨γ, rfl⟩
    cases γ with
    | nil => exact absurd rfl hyx
    | @cons _ u _ hadj γ' =>
      have hu : u ∈ (hlf x).toFinset := (Set.Finite.mem_toFinset (hlf x)).mpr hadj
      exact le_trans (hzmin u hu) (le_add_of_nonneg_right (walkLength_nonneg w hw_nonneg γ'))
  · refine ⟨1, one_pos, fun y hyx ↦ ?_⟩
    obtain ⟨γ₀⟩ := hconn.preconnected x y
    cases γ₀ with
    | nil => exact absurd rfl hyx
    | @cons _ u _ hadj _ => exact absurd ⟨u, hadj⟩ hnbr

/-- When `G` is connected and locally finite and `w > 0` on edges, `pathDist G w` is a metric
inducing the discrete topology on `X`. -/
@[instance_reducible]
def pathMetricSpace (G : WeightedGraph X) (hconn : G.IsConnected) (hlf : G.IsLocallyFinite)
    (w : X → X → ℝ) (hw_nonneg : ∀ x y, 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x)
    (hw_pos : ∀ x y, G.Adj x y → 0 < w x y) : MetricSpace X :=
  let : PseudoMetricSpace X := pathPseudoMetricSpace G hconn w hw_nonneg hw_symm
  @MetricSpace.ofT0PseudoMetricSpace X _
    { t0 := fun x y hdist ↦ by
        by_contra hne
        obtain ⟨r, hr, hle⟩ := exists_pos_lower_bound_pathDist_of_isLocallyFinite G hconn hlf w
          hw_nonneg hw_pos y
        have h1 : r ≤ dist x y := by
          rw [dist_comm]
          exact hle x hne
        have h0 : dist x y = 0 := Metric.inseparable_iff.mp hdist
        linarith }

lemma discreteTopology_of_pathMetricSpace (G : WeightedGraph X) (hconn : G.IsConnected)
    (hlf : G.IsLocallyFinite) (w : X → X → ℝ) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y) :
    @DiscreteTopology X (pathMetricSpace G hconn hlf w hw_nonneg hw_symm
      hw_pos).toUniformSpace.toTopologicalSpace := by
  let _ : MetricSpace X := pathMetricSpace G hconn hlf w hw_nonneg hw_symm hw_pos
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  obtain ⟨r, hr, hle⟩ := exists_pos_lower_bound_pathDist_of_isLocallyFinite G hconn hlf w
    hw_nonneg hw_pos x
  have heq : ({x} : Set X) = Metric.ball x r := by
    ext y
    simp only [Set.mem_singleton_iff, Metric.mem_ball]
    constructor
    · rintro rfl
      simpa using hr
    · intro hy
      by_contra hne
      have h1 : r ≤ pathDist G w x y := hle y hne
      have hdist : pathDist G w x y < r := by
        have : dist y x < r := hy
        rwa [dist_comm] at this
      linarith
  rw [heq]
  exact Metric.isOpen_ball

/-- If `σ` induces the discrete topology on `X`, then `X` is open in `Completion X` and the
Cauchy boundary `cauchyBoundary X` is closed. -/
lemma isClosed_cauchyBoundary_of_discreteTopology (X : Type*) [PseudoMetricSpace X]
    [DiscreteTopology X] : IsClosed (cauchyBoundary X) := by
  rw [cauchyBoundary, isClosed_compl_iff, isOpen_iff_forall_mem_open]
  rintro z ⟨x, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({x} : Set X)) x rfl
  refine ⟨Metric.ball (x : Completion X) (r / 2), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (half_pos hr)⟩
  intro w hw
  have hdist0 : dist w (x : Completion X) = 0 := by
    refine le_antisymm ?_ dist_nonneg
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    set δ := min ε (r / 2)
    have hδ : 0 < δ := lt_min hε (half_pos hr)
    have hclosure : w ∈ closure (Set.range ((↑) : X → Completion X)) := by
      rw [Completion.denseRange_coe.closure_eq]
      trivial
    obtain ⟨u, ⟨y, rfl⟩, hu⟩ := Metric.mem_closure_iff.mp hclosure δ hδ
    have hu' : dist (y : Completion X) w < δ := by simpa [dist_comm] using hu
    have hxy : dist y x < r := by
      calc dist y x = dist (y : Completion X) (x : Completion X) := (Completion.dist_eq y x).symm
        _ ≤ dist (y : Completion X) w + dist w (x : Completion X) := dist_triangle _ _ _
        _ < δ + r / 2 := add_lt_add hu' (by simpa [dist_comm] using Metric.mem_ball'.mp hw)
        _ ≤ r / 2 + r / 2 := add_le_add_left (min_le_right _ _) _
        _ = r := add_halves r
    have hyx : y = x := by simpa using hball (Metric.mem_ball.mpr hxy)
    subst hyx
    simpa [dist_comm] using hu'.le.trans (min_le_left _ _)
  exact ⟨x, (dist_eq_zero.mp hdist0).symm⟩

lemma isPIntrinsic_pathDist_of_weight (G : WeightedGraph X) (hconn : G.IsConnected)
    {p : ℝ} (hp : 0 ≤ p) (w : X → X → ℝ)
    (hw_nonneg : ∀ x y, 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x)
    {m : X → ℝ}
    (hw_int : ∀ x, (ENNReal.ofReal (m x))⁻¹ * ∑' y, ENNReal.ofReal (G.b x y * w x y ^ p) ≤ 1) :
    @IsPIntrinsic X G m p (pathPseudoMetricSpace G hconn w hw_nonneg hw_symm) := by
  let _ := pathPseudoMetricSpace G hconn w hw_nonneg hw_symm
  intro x
  refine le_trans ?_ (hw_int x)
  refine mul_le_mul_right (tsum_le_tsum fun y ↦ ?_) _
  apply ENNReal.ofReal_le_ofReal
  by_cases hadj : G.Adj x y
  · refine mul_le_mul_of_nonneg_left ?_ (G.b_nonneg x y)
    exact Real.rpow_le_rpow (pathDist_nonneg G w hw_nonneg x y)
      (pathDist_le_weight G w hw_nonneg hadj) hp
  · simp [G.b_eq_zero_of_not_adj hadj]

/-- Canonical edge weight `w(x, y) = (m(x)/deg(x))^{1/p} ∧ (m(y)/deg(y))^{1/p}` from Example 2.1.
-/
def canonicalEdgeWeight (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) (x y : X) : ℝ :=
  min ((m x) ^ (1 / p) / (G.deg x) ^ (1 / p)) ((m y) ^ (1 / p) / (G.deg y) ^ (1 / p))

lemma canonicalEdgeWeight_nonneg (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (p : ℝ) (x y : X) : 0 ≤ canonicalEdgeWeight G m p x y :=
  le_min (div_nonneg (Real.rpow_nonneg (hm x).le _) (Real.rpow_nonneg (G.deg_nonneg x) _))
    (div_nonneg (Real.rpow_nonneg (hm y).le _) (Real.rpow_nonneg (G.deg_nonneg y) _))

lemma canonicalEdgeWeight_symm (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) (x y : X) :
    canonicalEdgeWeight G m p x y = canonicalEdgeWeight G m p y x :=
  min_comm _ _

lemma canonicalEdgeWeight_pos_of_adj (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (p : ℝ) {x y : X} (h : G.Adj x y) : 0 < canonicalEdgeWeight G m p x y :=
  lt_min
    (div_pos (Real.rpow_pos_of_pos (hm x) _) (Real.rpow_pos_of_pos (G.deg_pos_of_adj h) _))
    (div_pos (Real.rpow_pos_of_pos (hm y) _)
      (Real.rpow_pos_of_pos (G.deg_pos_of_adj (G.adj_symm h)) _))

/-- The path pseudo metric induced by `canonicalEdgeWeight` is $p$-intrinsic. -/
lemma isPIntrinsic_canonicalEdgeWeight (G : WeightedGraph X) (hconn : G.IsConnected)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 0 < p) :
    @IsPIntrinsic X G m p
      (pathPseudoMetricSpace G hconn (canonicalEdgeWeight G m p)
        (canonicalEdgeWeight_nonneg G hm p) (canonicalEdgeWeight_symm G m p)) := by
  refine isPIntrinsic_pathDist_of_weight G hconn hp.le _
    (canonicalEdgeWeight_nonneg G hm p) (canonicalEdgeWeight_symm G m p) fun x ↦ ?_
  by_cases hdeg : G.deg x = 0
  · have hb0 : ∀ y, G.b x y = 0 := fun y ↦ le_antisymm
      (hdeg ▸ (G.summable_b x).le_tsum y fun z _ ↦ G.b_nonneg x z) (G.b_nonneg x y)
    simp [hb0]
  have hdeg_pos : 0 < G.deg x := lt_of_le_of_ne (G.deg_nonneg x) (Ne.symm hdeg)
  have hle : ∀ y, G.b x y * (canonicalEdgeWeight G m p x y) ^ p ≤
      G.b x y * (m x / G.deg x) := fun y ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (G.b_nonneg x y)
    have h1 : canonicalEdgeWeight G m p x y ≤ (m x) ^ (1 / p) / (G.deg x) ^ (1 / p) :=
      min_le_left _ _
    have hrpow : (canonicalEdgeWeight G m p x y) ^ p ≤
        ((m x) ^ (1 / p) / (G.deg x) ^ (1 / p)) ^ p :=
      Real.rpow_le_rpow (canonicalEdgeWeight_nonneg G hm p x y) h1 hp.le
    rw [Real.div_rpow (Real.rpow_nonneg (hm x).le _) (Real.rpow_nonneg hdeg_pos.le _),
      ← Real.rpow_mul (hm x).le, ← Real.rpow_mul hdeg_pos.le,
      one_div_mul_cancel hp.ne', Real.rpow_one, Real.rpow_one] at hrpow
    exact hrpow
  have hsum : Summable fun y ↦ G.b x y * (canonicalEdgeWeight G m p x y) ^ p :=
    Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (G.b_nonneg x y)
        (Real.rpow_nonneg (canonicalEdgeWeight_nonneg G hm p x y) _))
      hle ((G.summable_b x).mul_right _)
  have htsum : ∑' y, G.b x y * (canonicalEdgeWeight G m p x y) ^ p ≤ m x := by
    calc ∑' y, G.b x y * (canonicalEdgeWeight G m p x y) ^ p
        ≤ ∑' y, G.b x y * (m x / G.deg x) :=
          hsum.tsum_le_tsum hle ((G.summable_b x).mul_right _)
      _ = G.deg x * (m x / G.deg x) := by rw [tsum_mul_right, WeightedGraph.deg]
      _ = m x := mul_div_cancel₀ _ hdeg
  rw [← ENNReal.ofReal_inv_of_pos (hm x),
    ← ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg (G.b_nonneg x y)
      (Real.rpow_nonneg (canonicalEdgeWeight_nonneg G hm p x y) _)) hsum,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (hm x).le)]
  refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_one
  rw [inv_mul_le_iff₀ (hm x), mul_one]
  exact htsum

/-- Combinatorial distance `d = d_1` is $p$-intrinsic if and only if `deg / m ≤ 1`. -/
lemma isPIntrinsic_combDist_iff (G : WeightedGraph X) (hconn : G.IsConnected)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 0 < p) :
    @IsPIntrinsic X G m p
      (pathPseudoMetricSpace G hconn (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ rfl)) ↔
      ∀ x, G.deg x / m x ≤ 1 := by
  let _ := pathPseudoMetricSpace G hconn (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ rfl)
  have hdist1 : ∀ x y, G.Adj x y → dist x y = 1 := fun x y hadj ↦ by
    apply le_antisymm
    · exact pathDist_le_weight G (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) hadj
    · obtain ⟨γ₀⟩ := hconn.preconnected x y
      change 1 ≤ pathDist G (fun _ _ ↦ 1) x y
      rw [pathDist]
      refine le_csInf ⟨walkLength (fun _ _ ↦ 1) γ₀, γ₀, rfl⟩ ?_
      rintro _ ⟨γ, rfl⟩
      cases γ with
      | nil => exact absurd hadj (G.adj_irrefl x)
      | @cons _ u _ _ γ' =>
        have hnn := walkLength_nonneg (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) γ'
        simpa using le_add_of_nonneg_right (a := (1 : ℝ)) hnn
  have hterm : ∀ x y, G.b x y * (dist x y) ^ p = G.b x y := fun x y ↦ by
    by_cases hadj : G.Adj x y
    · rw [hdist1 x y hadj, Real.one_rpow, mul_one]
    · simp [G.b_eq_zero_of_not_adj hadj]
  rw [isPIntrinsic_iff_summable_and_le G hm hp.le]
  constructor
  · intro h x
    obtain ⟨_, hx⟩ := h x
    simp_rw [hterm] at hx
    rwa [← WeightedGraph.deg_def, inv_mul_eq_div] at hx
  · intro h x
    refine ⟨?_, ?_⟩
    · simp_rw [hterm]
      exact G.summable_b x
    · simp_rw [hterm, ← WeightedGraph.deg_def, inv_mul_eq_div]
      exact h x

end PathMetric

end Papers.arxiv_2303_07092
