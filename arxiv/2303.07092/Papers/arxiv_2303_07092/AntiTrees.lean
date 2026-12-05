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

public import Papers.arxiv_2303_07092.TreeBoundaries

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Spherically Symmetric Anti-Trees and Their Cauchy Boundaries

Formalization of the closing Remark of *Harris' criterion and Hardy inequalities on graphs*
(`arXiv:2303.07092`) on spherically symmetric anti-trees under standard Lean axioms: combinatorial
sphere cardinalities, outgoing/incoming/total degree formulas, weak spherical symmetry, radial
canonical edge weights, emptiness and at-most-one-point structure of the Cauchy boundary, exact
boundary distance formulas, and concrete realizations for arbitrary positive sphere-size profiles
(including the classical anti-tree with `|S_n| = n + 1`).

## Main declarations

* **Anti-trees and degree formulas**: `IsSphericallySymmetricAntiTree`, `sphereCard`,
  `sphereCard_zero`, `degPlus_of_isSphericallySymmetricAntiTree`,
  `degMinus_of_isSphericallySymmetricAntiTree`, `deg_of_isSphericallySymmetricAntiTree`,
  `isWeaklySphericallySymmetric_of_isSphericallySymmetricAntiTree`.
* **Canonical weights and Cauchy boundary**: `antiTreeAlpha`,
  `canonicalEdgeWeight_of_isSphericallySymmetricAntiTree`,
  `pathDist_of_isSphericallySymmetricAntiTree`,
  `cauchyBoundary_empty_iff_not_summable_antiTreeAlpha`,
  `subsingleton_cauchyBoundary_of_isSphericallySymmetricAntiTree`,
  `infEDist_cauchyBoundary_of_isSphericallySymmetricAntiTree`,
  `infDist_cauchyBoundary_of_isSphericallySymmetricAntiTree`.
* **Concrete anti-trees**: `antiTreeGraph`, `dist_antiTreeGraph`,
  `isSphericallySymmetricAntiTree_antiTreeGraph`, `sphereCard_antiTreeGraph`,
  `classicalAntiTree`, `isSphericallySymmetricAntiTree_classicalAntiTree`,
  `sphereCard_classicalAntiTree`, `nonempty_cauchyBoundary_classicalAntiTree_geom`.

## Source correspondence

* Closing Remark (`lines 1251–1261`): definition of spherically symmetric anti-trees, sphere-size
  degree identities (`deg_+`, `deg_-`, `deg`), at-most-one-point Cauchy boundary for `d_w`, exact
  boundary distance series for `n ≥ 1`, and concrete anti-tree with `|S_n| = n + 1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology UniformSpace
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2303_07092

/-! ### Spherically symmetric anti-trees and degree formulas -/

section SphericallySymmetricAntiTrees

variable {X : Type*}

/-- A weighted graph `G` with root `o` is a spherically symmetric anti-tree if `G` is connected,
has unweighted edges `b(x, y) ∈ {0, 1}`, and two vertices are adjacent if and only if they lie on
consecutive combinatorial spheres around `o`. -/
def IsSphericallySymmetricAntiTree (G : WeightedGraph X) (o : X) : Prop :=
  G.IsConnected ∧ (∀ x y, G.b x y = 0 ∨ G.b x y = 1) ∧
    ∀ x y, G.Adj x y ↔
      (G.toSimpleGraph.dist o x + 1 = G.toSimpleGraph.dist o y ∨
        G.toSimpleGraph.dist o y + 1 = G.toSimpleGraph.dist o x)

lemma isSphericallySymmetricAntiTree_def (G : WeightedGraph X) (o : X) :
    IsSphericallySymmetricAntiTree G o ↔
      G.IsConnected ∧ (∀ x y, G.b x y = 0 ∨ G.b x y = 1) ∧
        ∀ x y, G.Adj x y ↔
          (G.toSimpleGraph.dist o x + 1 = G.toSimpleGraph.dist o y ∨
            G.toSimpleGraph.dist o y + 1 = G.toSimpleGraph.dist o x) := by rfl

lemma IsSphericallySymmetricAntiTree.connected {G : WeightedGraph X} {o : X}
    (hG : IsSphericallySymmetricAntiTree G o) : G.IsConnected := hG.1

lemma IsSphericallySymmetricAntiTree.b_zero_one {G : WeightedGraph X} {o : X}
    (hG : IsSphericallySymmetricAntiTree G o) : ∀ x y, G.b x y = 0 ∨ G.b x y = 1 := hG.2.1

lemma IsSphericallySymmetricAntiTree.adj_iff {G : WeightedGraph X} {o : X}
    (hG : IsSphericallySymmetricAntiTree G o) (x y : X) :
    G.Adj x y ↔ (G.toSimpleGraph.dist o x + 1 = G.toSimpleGraph.dist o y ∨
      G.toSimpleGraph.dist o y + 1 = G.toSimpleGraph.dist o x) := hG.2.2 x y

lemma IsSphericallySymmetricAntiTree.isLocallyFinite {G : WeightedGraph X} {o : X}
    (hG : IsSphericallySymmetricAntiTree G o) : G.IsLocallyFinite :=
  isLocallyFinite_of_b_zero_one G hG.b_zero_one

lemma IsSphericallySymmetricAntiTree.b_eq_one_of_adj {G : WeightedGraph X} {o : X}
    (hG : IsSphericallySymmetricAntiTree G o) {x y : X} (hadj : G.Adj x y) : G.b x y = 1 := by
  have hpos := (G.adj_def x y).mp hadj
  rcases hG.b_zero_one x y with h0 | h1 <;> [linarith; exact h1]

/-- Cardinality `|S_n|` of the combinatorial sphere of radius `n` around `o` in a connected
locally finite graph. -/
def sphereCard (G : WeightedGraph X) (hconn : G.IsConnected) (hlf : G.IsLocallyFinite)
    (o : X) (n : ℕ) : ℕ :=
  (finite_sphere_of_isLocallyFinite G hconn hlf o n).toFinset.card

lemma sphereCard_def (G : WeightedGraph X) (hconn : G.IsConnected) (hlf : G.IsLocallyFinite)
    (o : X) (n : ℕ) : sphereCard G hconn hlf o n =
      (finite_sphere_of_isLocallyFinite G hconn hlf o n).toFinset.card := by rfl

/-- The combinatorial sphere of radius `0` around `o` has cardinality `1`. -/
@[simp]
theorem sphereCard_zero (G : WeightedGraph X) (hconn : G.IsConnected) (hlf : G.IsLocallyFinite)
    (o : X) : sphereCard G hconn hlf o 0 = 1 := by
  classical
  have hset : (finite_sphere_of_isLocallyFinite G hconn hlf o 0).toFinset = {o} := by
    ext x; simp [hconn.dist_eq_zero_iff, eq_comm]
  rw [sphereCard_def, hset, Finset.card_singleton]

lemma sphereCard_pos_iff (G : WeightedGraph X) (hconn : G.IsConnected) (hlf : G.IsLocallyFinite)
    (o : X) (n : ℕ) : 0 < sphereCard G hconn hlf o n ↔ ∃ x, G.toSimpleGraph.dist o x = n := by
  rw [sphereCard_def, Finset.card_pos, Finset.Nonempty]; simp [Set.Finite.mem_toFinset]

/-- Outgoing degree formula `deg_+(x) = |S_{n + 1}|` for `x ∈ S_n` on a spherically symmetric
anti-tree. -/
theorem degPlus_of_isSphericallySymmetricAntiTree (G : WeightedGraph X) {o : X}
    (hG : IsSphericallySymmetricAntiTree G o) {x : X} {n : ℕ}
    (hx : G.toSimpleGraph.dist o x = n) :
    degPlus G o x = sphereCard G hG.connected hG.isLocallyFinite o (n + 1) := by
  classical
  let S := (finite_sphere_of_isLocallyFinite G hG.connected hG.isLocallyFinite o (n + 1)).toFinset
  have hterm : (fun y ↦ if G.toSimpleGraph.dist o y = G.toSimpleGraph.dist o x + 1
      then G.b x y else 0) = fun y ↦ if y ∈ S then (1 : ℝ) else 0 := by
    ext y; rw [hx]
    have hmem : y ∈ S ↔ G.toSimpleGraph.dist o y = n + 1 := by simp [S, Set.Finite.mem_toFinset]
    by_cases hy : G.toSimpleGraph.dist o y = n + 1
    · have hadj : G.Adj x y := (hG.adj_iff x y).mpr (Or.inl (by omega))
      simp [hy, hmem.mpr hy, hG.b_eq_one_of_adj hadj]
    · simp [hy, mt hmem.mp hy]
  rw [degPlus_def, hterm, tsum_eq_sum fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hy h),
    Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul, mul_one, sphereCard_def]

/-- Incoming degree formula `deg_-(x) = |S_n|` for `x ∈ S_{n + 1}` on a spherically symmetric
anti-tree (with `deg_-(o) = 0` given by `degMinus_root`). -/
theorem degMinus_of_isSphericallySymmetricAntiTree (G : WeightedGraph X) {o : X}
    (hG : IsSphericallySymmetricAntiTree G o) {x : X} {n : ℕ}
    (hx : G.toSimpleGraph.dist o x = n + 1) :
    degMinus G o x = sphereCard G hG.connected hG.isLocallyFinite o n := by
  classical
  let S := (finite_sphere_of_isLocallyFinite G hG.connected hG.isLocallyFinite o n).toFinset
  have hterm : (fun y ↦ if G.toSimpleGraph.dist o y + 1 = G.toSimpleGraph.dist o x
      then G.b x y else 0) = fun y ↦ if y ∈ S then (1 : ℝ) else 0 := by
    ext y; rw [hx]
    have hmem : y ∈ S ↔ G.toSimpleGraph.dist o y = n := by simp [S, Set.Finite.mem_toFinset]
    by_cases hy : G.toSimpleGraph.dist o y = n
    · have hadj : G.Adj x y := (hG.adj_iff x y).mpr (Or.inr (by omega))
      simp [hy, hmem.mpr hy, hG.b_eq_one_of_adj hadj]
    · simp [hy, mt hmem.mp hy]
  rw [degMinus_eq_tsum, hterm,
    tsum_eq_sum fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hy h), Finset.sum_ite_mem,
    Finset.inter_self, Finset.sum_const, nsmul_eq_mul, mul_one, sphereCard_def]

/-- Total degree decomposition `deg(x) = deg_-(x) + deg_+(x)` on a spherically symmetric
anti-tree. -/
theorem deg_eq_degMinus_add_degPlus_of_isSphericallySymmetricAntiTree (G : WeightedGraph X)
    {o : X} (hG : IsSphericallySymmetricAntiTree G o) (x : X) :
    G.deg x = degMinus G o x + degPlus G o x := by
  rw [G.deg_def, degMinus_eq_tsum, degPlus_def,
    ← (summable_degMinus_term G o x).tsum_add (summable_degPlus_term G o x)]
  refine tsum_congr fun y ↦ ?_
  by_cases hadj : G.Adj x y
  · rcases (hG.adj_iff x y).mp hadj with hplus | hminus
    · have h1 : G.toSimpleGraph.dist o y = G.toSimpleGraph.dist o x + 1 := hplus.symm
      simp [h1]; omega
    · have h1 : G.toSimpleGraph.dist o y ≠ G.toSimpleGraph.dist o x + 1 := by omega
      simp [hminus, h1]
  · simp [G.b_eq_zero_of_not_adj hadj]

/-- Root degree formula `deg(o) = |S_1|` on a spherically symmetric anti-tree. -/
theorem deg_root_of_isSphericallySymmetricAntiTree (G : WeightedGraph X) {o : X}
    (hG : IsSphericallySymmetricAntiTree G o) :
    G.deg o = sphereCard G hG.connected hG.isLocallyFinite o 1 := by
  rw [deg_eq_degMinus_add_degPlus_of_isSphericallySymmetricAntiTree G hG o, degMinus_root,
    zero_add, degPlus_of_isSphericallySymmetricAntiTree G hG SimpleGraph.dist_self]

/-- Total degree formula `deg(x) = |S_n| + |S_{n + 2}|` for `x ∈ S_{n + 1}` on a spherically
symmetric anti-tree. -/
theorem deg_of_isSphericallySymmetricAntiTree (G : WeightedGraph X) {o : X}
    (hG : IsSphericallySymmetricAntiTree G o) {x : X} {n : ℕ}
    (hx : G.toSimpleGraph.dist o x = n + 1) :
    G.deg x = sphereCard G hG.connected hG.isLocallyFinite o n +
      sphereCard G hG.connected hG.isLocallyFinite o (n + 2) := by
  rw [deg_eq_degMinus_add_degPlus_of_isSphericallySymmetricAntiTree G hG x,
    degMinus_of_isSphericallySymmetricAntiTree G hG hx,
    degPlus_of_isSphericallySymmetricAntiTree G hG hx]

/-- Every spherically symmetric anti-tree equipped with a spherically symmetric measure `m` is
weakly spherically symmetric. -/
theorem isWeaklySphericallySymmetric_of_isSphericallySymmetricAntiTree (G : WeightedGraph X)
    {o : X} (hG : IsSphericallySymmetricAntiTree G o) {m : X → ℝ}
    (hm : IsSphericallySymmetric G o m) : IsWeaklySphericallySymmetric G m o := by
  rw [isWeaklySphericallySymmetric_def]
  refine ⟨fun x y hdist ↦ ?_, fun x y hdist ↦ ?_⟩
  · dsimp only
    rw [degPlus_of_isSphericallySymmetricAntiTree G hG rfl,
      degPlus_of_isSphericallySymmetricAntiTree G hG hdist.symm, hm x y hdist]
  · dsimp only
    cases hx : G.toSimpleGraph.dist o x with
    | zero =>
      have hy : G.toSimpleGraph.dist o y = 0 := hdist.symm.trans hx
      rw [(hG.connected.dist_eq_zero_iff.mp hx).symm, (hG.connected.dist_eq_zero_iff.mp hy).symm]
    | succ n =>
      rw [degMinus_of_isSphericallySymmetricAntiTree G hG hx,
        degMinus_of_isSphericallySymmetricAntiTree G hG (hdist.symm.trans hx), hm x y hdist]

end SphericallySymmetricAntiTrees

/-! ### Canonical edge weights, Cauchy boundary cardinality, and exact boundary distance -/

section AntiTreeBoundary

variable {X : Type*}

/-- Radial canonical edge weight between spheres `S_l` and `S_{l + 1}` (`l ≥ 1`) of a spherically
symmetric anti-tree with sphere-size profile `s` and radial measure `m_rad`. -/
def antiTreeAlpha (s : ℕ → ℕ) (m_rad : ℕ → ℝ) (p : ℝ) (l : ℕ) : ℝ :=
  min (m_rad l ^ (1 / p) / ((s (l - 1) + s (l + 1) : ℕ) : ℝ) ^ (1 / p))
    (m_rad (l + 1) ^ (1 / p) / ((s l + s (l + 2) : ℕ) : ℝ) ^ (1 / p))

lemma antiTreeAlpha_def (s : ℕ → ℕ) (m_rad : ℕ → ℝ) (p : ℝ) :
    antiTreeAlpha s m_rad p = fun l ↦
      min (m_rad l ^ (1 / p) / ((s (l - 1) + s (l + 1) : ℕ) : ℝ) ^ (1 / p))
        (m_rad (l + 1) ^ (1 / p) / ((s l + s (l + 2) : ℕ) : ℝ) ^ (1 / p)) := by rfl

@[simp]
lemma antiTreeAlpha_apply (s : ℕ → ℕ) (m_rad : ℕ → ℝ) (p : ℝ) (l : ℕ) :
    antiTreeAlpha s m_rad p l =
      min (m_rad l ^ (1 / p) / ((s (l - 1) + s (l + 1) : ℕ) : ℝ) ^ (1 / p))
        (m_rad (l + 1) ^ (1 / p) / ((s l + s (l + 2) : ℕ) : ℝ) ^ (1 / p)) := by rfl

/-- For `p > 0` and nonnegative `m_rad`, `antiTreeAlpha` equals the `(1 / p)`-power of the
minimum of the two adjacent degree-normalized radial weights. -/
theorem antiTreeAlpha_eq_min_rpow (s : ℕ → ℕ) {m_rad : ℕ → ℝ} (hm : ∀ l, 0 ≤ m_rad l)
    {p : ℝ} (hp : 0 < p) (l : ℕ) :
    antiTreeAlpha s m_rad p l =
      (min (m_rad l / ((s (l - 1) + s (l + 1) : ℕ) : ℝ))
        (m_rad (l + 1) / ((s l + s (l + 2) : ℕ) : ℝ))) ^ (1 / p) := by
  let a := m_rad l / ((s (l - 1) + s (l + 1) : ℕ) : ℝ)
  let b := m_rad (l + 1) / ((s l + s (l + 2) : ℕ) : ℝ)
  have ha : 0 ≤ a := div_nonneg (hm l) (Nat.cast_nonneg _)
  have hb : 0 ≤ b := div_nonneg (hm (l + 1)) (Nat.cast_nonneg _)
  rw [antiTreeAlpha_apply, ← Real.div_rpow (hm l) (Nat.cast_nonneg _) (1 / p),
    ← Real.div_rpow (hm (l + 1)) (Nat.cast_nonneg _) (1 / p)]
  change min (a ^ (1 / p)) (b ^ (1 / p)) = (min a b) ^ (1 / p)
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, min_eq_left (Real.rpow_le_rpow ha hab (one_div_nonneg.mpr hp.le))]
  · rw [min_eq_right hba, min_eq_right (Real.rpow_le_rpow hb hba (one_div_nonneg.mpr hp.le))]

lemma antiTreeAlpha_nonneg (s : ℕ → ℕ) {m_rad : ℕ → ℝ} (hm : ∀ l, 0 ≤ m_rad l)
    {p : ℝ} (hp : 0 < p) (l : ℕ) : 0 ≤ antiTreeAlpha s m_rad p l := by
  rw [antiTreeAlpha_eq_min_rpow s hm hp l]
  exact Real.rpow_nonneg (le_min (div_nonneg (hm l) (Nat.cast_nonneg _))
    (div_nonneg (hm (l + 1)) (Nat.cast_nonneg _))) _

/-- On a spherically symmetric anti-tree with spherically symmetric measure `m`, the canonical
edge weight between `x ∈ S_l` (`l ≥ 1`) and `y ∈ S_{l + 1}` equals `antiTreeAlpha`. -/
theorem canonicalEdgeWeight_of_isSphericallySymmetricAntiTree (G : WeightedGraph X) {o : X}
    (hG : IsSphericallySymmetricAntiTree G o) {m : X → ℝ} (hm : IsSphericallySymmetric G o m)
    (p : ℝ) {l : ℕ} (hl : 1 ≤ l) {x y : X}
    (hx : G.toSimpleGraph.dist o x = l) (hy : G.toSimpleGraph.dist o y = l + 1) :
    canonicalEdgeWeight G m p x y =
      antiTreeAlpha (sphereCard G hG.connected hG.isLocallyFinite o)
        (sphericalRep G o m) p l := by
  have hx' : G.toSimpleGraph.dist o x = (l - 1) + 1 := by omega
  have hdegx := deg_of_isSphericallySymmetricAntiTree G hG hx'
  have hdegy := deg_of_isSphericallySymmetricAntiTree G hG hy
  rw [show l - 1 + 2 = l + 1 by omega] at hdegx
  change min (m x ^ (1 / p) / G.deg x ^ (1 / p)) (m y ^ (1 / p) / G.deg y ^ (1 / p)) = _
  rw [antiTreeAlpha_apply, ← sphericalRep_eq_of_isSphericallySymmetric G hm hx,
    ← sphericalRep_eq_of_isSphericallySymmetric G hm hy, hdegx, hdegy, Nat.cast_add, Nat.cast_add]

private def antiTreePotential (G : WeightedGraph X) {o : X}
    (hG : IsSphericallySymmetricAntiTree G o) (m : X → ℝ) (p : ℝ) (u : X) : ℝ :=
  ∑ l ∈ Finset.Ico 1 (G.toSimpleGraph.dist o u),
    antiTreeAlpha (sphereCard G hG.connected hG.isLocallyFinite o) (sphericalRep G o m) p l

private lemma sphericalRep_nonneg_of_pos (G : WeightedGraph X) (o : X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (l : ℕ) : 0 ≤ sphericalRep G o m l := by
  rw [sphericalRep_def]; split_ifs with hex <;> [exact (hm hex.choose).le; exact le_rfl]

private lemma antiTreePotential_sub_le_edge (G : WeightedGraph X) {o : X}
    (hG : IsSphericallySymmetricAntiTree G o) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) {p : ℝ} (hp : 0 < p) {u v : X}
    (hadj : G.toSimpleGraph.Adj u v) :
    antiTreePotential G hG m p v - antiTreePotential G hG m p u ≤
      canonicalEdgeWeight G m p u v := by
  have hα_nn := antiTreeAlpha_nonneg (sphereCard G hG.connected hG.isLocallyFinite o)
    (sphericalRep_nonneg_of_pos G o hm) hp
  have hw_nn := canonicalEdgeWeight_nonneg G hm p u v
  rcases (hG.adj_iff u v).mp (G.toSimpleGraph_adj.mp hadj) with hup | hdown
  · cases hdu : G.toSimpleGraph.dist o u with
    | zero =>
      have hdv : G.toSimpleGraph.dist o v = 1 := by omega
      dsimp only [antiTreePotential]; rw [hdu, hdv]; simpa using hw_nn
    | succ k =>
      have hdv : G.toSimpleGraph.dist o v = (k + 1) + 1 := by omega
      have hcw := canonicalEdgeWeight_of_isSphericallySymmetricAntiTree G hG hm_symm p
        (Nat.succ_le_succ (Nat.zero_le k)) hdu hdv
      dsimp only [antiTreePotential]
      rw [hdu, hdv, Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le k)),
        add_sub_cancel_left, hcw]
  · cases hdv : G.toSimpleGraph.dist o v with
    | zero =>
      have hdu : G.toSimpleGraph.dist o u = 1 := by omega
      dsimp only [antiTreePotential]; rw [hdu, hdv]; simpa using hw_nn
    | succ k =>
      have hdu : G.toSimpleGraph.dist o u = (k + 1) + 1 := by omega
      dsimp only [antiTreePotential]
      rw [hdu, hdv, Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le k))]
      linarith [hα_nn (k + 1)]

private lemma sum_Ico_le_pathDist (G : WeightedGraph X) {o : X}
    (hG : IsSphericallySymmetricAntiTree G o) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) {p : ℝ} (hp : 0 < p) {n k : ℕ} (hn : 1 ≤ n)
    (hnk : n ≤ k) {x y : X} (hx : G.toSimpleGraph.dist o x = n)
    (hy : G.toSimpleGraph.dist o y = k) :
    ∑ l ∈ Finset.Ico n k, antiTreeAlpha (sphereCard G hG.connected hG.isLocallyFinite o)
      (sphericalRep G o m) p l ≤ pathDist G (canonicalEdgeWeight G m p) x y := by
  have hwalk : ∀ {a b : X} (γ : G.toSimpleGraph.Walk a b),
      antiTreePotential G hG m p b - antiTreePotential G hG m p a ≤
        walkLength (canonicalEdgeWeight G m p) γ := by
    intro a b γ; induction γ with
    | nil => simp
    | cons hadj _ ih =>
      rw [walkLength_cons]
      linarith [antiTreePotential_sub_le_edge G hG hm hm_symm hp hadj]
  obtain ⟨γ₀⟩ := hG.connected.preconnected x y
  rw [pathDist_def]
  refine le_csInf ⟨walkLength (canonicalEdgeWeight G m p) γ₀, γ₀, rfl⟩ ?_
  rintro _ ⟨γ, rfl⟩
  have hpot := hwalk γ
  dsimp only [antiTreePotential] at hpot
  rw [hx, hy, ← Finset.sum_Ico_consecutive _ hn hnk] at hpot; linarith

/-- Exact path distance between spheres `S_n` (`n ≥ 1`) and `S_k` (`k > n`) on a spherically
symmetric anti-tree with nonempty spheres. -/
theorem pathDist_of_isSphericallySymmetricAntiTree (G : WeightedGraph X) {o : X}
    (hG : IsSphericallySymmetricAntiTree G o)
    (hs_ne : ∀ n, ∃ x, G.toSimpleGraph.dist o x = n)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (hm_symm : IsSphericallySymmetric G o m)
    {p : ℝ} (hp : 0 < p) {n k : ℕ} (hn : 1 ≤ n) (hnk : n < k) {x y : X}
    (hx : G.toSimpleGraph.dist o x = n) (hy : G.toSimpleGraph.dist o y = k) :
    pathDist G (canonicalEdgeWeight G m p) x y =
      ∑ l ∈ Finset.Ico n k, antiTreeAlpha (sphereCard G hG.connected hG.isLocallyFinite o)
        (sphericalRep G o m) p l := by
  refine le_antisymm ?_ (sum_Ico_le_pathDist G hG hm hm_symm hp hn hnk.le hx hy)
  obtain ⟨d, rfl⟩ : ∃ d, k = n + (d + 1) := ⟨k - n - 1, by omega⟩
  clear hnk
  induction d generalizing y with
  | zero =>
    have hadj : G.Adj x y := (hG.adj_iff x y).mpr (Or.inl (by omega))
    have hle := (pathDist_le_weight G (canonicalEdgeWeight G m p)
      (canonicalEdgeWeight_nonneg G hm p) hadj).trans_eq
      (canonicalEdgeWeight_of_isSphericallySymmetricAntiTree G hG hm_symm p hn hx hy)
    simpa [Nat.Ico_succ_singleton] using hle
  | succ d ih =>
    obtain ⟨z, hz⟩ := hs_ne (n + (d + 1))
    have hadj : G.Adj z y := (hG.adj_iff z y).mpr (Or.inl (by omega))
    have hzy : pathDist G (canonicalEdgeWeight G m p) z y ≤
        antiTreeAlpha (sphereCard G hG.connected hG.isLocallyFinite o)
          (sphericalRep G o m) p (n + (d + 1)) := by
      simpa [canonicalEdgeWeight_of_isSphericallySymmetricAntiTree G hG hm_symm p (by omega) hz
        (by omega : G.toSimpleGraph.dist o y = n + (d + 1) + 1)] using
        pathDist_le_weight G (canonicalEdgeWeight G m p) (canonicalEdgeWeight_nonneg G hm p) hadj
    calc pathDist G (canonicalEdgeWeight G m p) x y
        ≤ pathDist G (canonicalEdgeWeight G m p) x z +
            pathDist G (canonicalEdgeWeight G m p) z y :=
          pathDist_triangle G hG.connected _ (canonicalEdgeWeight_nonneg G hm p) x z y
      _ ≤ (∑ l ∈ Finset.Ico n (n + (d + 1)),
            antiTreeAlpha (sphereCard G hG.connected hG.isLocallyFinite o)
              (sphericalRep G o m) p l) +
          antiTreeAlpha (sphereCard G hG.connected hG.isLocallyFinite o)
            (sphericalRep G o m) p (n + (d + 1)) := add_le_add (ih hz) hzy
      _ = ∑ l ∈ Finset.Ico n (n + (d + 1 + 1)),
            antiTreeAlpha (sphereCard G hG.connected hG.isLocallyFinite o)
              (sphericalRep G o m) p l := by
          rw [← Nat.add_assoc n (d + 1) 1, Finset.sum_Ico_succ_top (by omega)]

/-- Canonical $p$-intrinsic path metric space on a spherically symmetric anti-tree. -/
@[instance_reducible]
def antiTreeMetricSpace (G : WeightedGraph X) {o : X} (hG : IsSphericallySymmetricAntiTree G o)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (p : ℝ) : MetricSpace X :=
  pathMetricSpace G hG.connected hG.isLocallyFinite (canonicalEdgeWeight G m p)
    (canonicalEdgeWeight_nonneg G hm p) (canonicalEdgeWeight_symm G m p)
    (fun _ _ ↦ canonicalEdgeWeight_pos_of_adj G hm p)

/-- On a spherically symmetric anti-tree with nonempty spheres, the Cauchy boundary with respect
to `d_w` is empty if and only if `antiTreeAlpha` is not summable. -/
theorem cauchyBoundary_empty_iff_not_summable_antiTreeAlpha (G : WeightedGraph X) {o : X}
    (hG : IsSphericallySymmetricAntiTree G o)
    (hs_ne : ∀ n, ∃ x, G.toSimpleGraph.dist o x = n)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (hm_symm : IsSphericallySymmetric G o m)
    {p : ℝ} (hp : 0 < p) :
    let _ : MetricSpace X := antiTreeMetricSpace G hG hm p
    cauchyBoundary X = ∅ ↔
      ¬ Summable (antiTreeAlpha (sphereCard G hG.connected hG.isLocallyFinite o)
        (sphericalRep G o m) p) := by
  classical
  let w := canonicalEdgeWeight G m p
  let hlf := hG.isLocallyFinite
  let hw_nn := canonicalEdgeWeight_nonneg G hm p
  let hw_symm := canonicalEdgeWeight_symm G m p
  let hw_pos : ∀ x y, G.Adj x y → 0 < w x y := fun _ _ ↦ canonicalEdgeWeight_pos_of_adj G hm p
  let _ : MetricSpace X := antiTreeMetricSpace G hG hm p
  let α := antiTreeAlpha (sphereCard G hG.connected hlf o) (sphericalRep G o m) p
  have hα_nn := antiTreeAlpha_nonneg (sphereCard G hG.connected hlf o)
    (sphericalRep_nonneg_of_pos G o hm) hp
  let r : ℕ → X := fun n ↦ (hs_ne n).choose
  have hr : ∀ n, G.toSimpleGraph.dist o (r n) = n := fun n ↦ (hs_ne n).choose_spec
  have hr_path : IsInfinitePath G r := fun n ↦
    (hG.adj_iff (r n) (r (n + 1))).mpr (Or.inl (by rw [hr n, hr (n + 1)]))
  have hw_eq : ∀ k : ℕ, w (r (k + 1)) (r (k + 2)) = α (k + 1) := fun k ↦
    canonicalEdgeWeight_of_isSphericallySymmetricAntiTree G hG hm_symm p
      (Nat.succ_le_succ (Nat.zero_le k)) (hr (k + 1)) (hr (k + 2))
  change cauchyBoundary X = ∅ ↔ ¬ Summable α
  constructor
  · intro hempty hsum
    have hiff := cauchyBoundary_empty_iff_forall_infinitePath G hG.connected hlf w
      hw_nn hw_symm hw_pos
    dsimp only at hiff
    have hnot_sum := (rayLengthENN_eq_top_iff_not_summable hw_nn r).mp (hiff.mp hempty r hr_path)
    have hsum_shift : Summable (fun k ↦ w (r (k + 1)) (r (k + 2))) := by
      simp_rw [hw_eq]; exact (summable_nat_add_iff 1).mpr hsum
    exact hnot_sum ((summable_nat_add_iff 1).mp hsum_shift)
  · intro hnot_sum
    have hiff := cauchyBoundary_empty_iff_forall_ball_finite G hG.connected hlf w
      hw_nn hw_symm hw_pos
    dsimp only at hiff; rw [hiff]
    have htend := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ hα_nn (k + 1)).mp
      fun hs ↦ hnot_sum ((summable_nat_add_iff 1).mp hs)
    have hball_r1 : ∀ R : ℝ, (Metric.ball (r 1) R).Finite := fun R ↦ by
      obtain ⟨K, hK⟩ := (tendsto_atTop.mp htend (R + 1)).exists
      have hsum_eq : ∑ k ∈ Finset.range K, α (k + 1) = ∑ l ∈ Finset.Ico 1 (1 + K), α l := by
        rw [Finset.sum_Ico_eq_sum_range]
        exact Finset.sum_congr (by congr 1; omega) fun k _ ↦ by rw [Nat.add_comm]
      refine ((Finset.finite_toSet (Finset.range (1 + K))).biUnion fun n _ ↦
        finite_sphere_of_isLocallyFinite G hG.connected hlf o n).subset fun y hy ↦ ?_
      have hdist_lt : pathDist G w (r 1) y < R := by
        change dist (r 1) y < R; rw [dist_comm]; exact Metric.mem_ball.mp hy
      by_contra hy_not
      have hge : 1 + K ≤ G.toSimpleGraph.dist o y := by
        by_contra hlt
        exact hy_not (Set.mem_biUnion (Finset.mem_range.mpr (not_le.mp hlt)) rfl)
      have hle_pd := sum_Ico_le_pathDist G hG hm hm_symm hp le_rfl
        ((Nat.le_add_right 1 K).trans hge) (hr 1) rfl
      have hmono : ∑ l ∈ Finset.Ico 1 (1 + K), α l ≤
          ∑ l ∈ Finset.Ico 1 (G.toSimpleGraph.dist o y), α l :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hge)
          fun l _ _ ↦ hα_nn l
      dsimp only [α, w] at hsum_eq hmono hdist_lt
      linarith
    exact fun x R ↦ (hball_r1 (R + dist x (r 1))).subset fun y hy ↦ by
      rw [Metric.mem_ball] at hy ⊢; linarith [dist_triangle y x (r 1)]

private lemma exists_cauchyBoundary_singleton_of_summable (G : WeightedGraph X) {o : X}
    (hG : IsSphericallySymmetricAntiTree G o)
    (hs_ne : ∀ n, ∃ x, G.toSimpleGraph.dist o x = n)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (hm_symm : IsSphericallySymmetric G o m)
    {p : ℝ} (hp : 0 < p)
    (hsum : Summable (antiTreeAlpha (sphereCard G hG.connected hG.isLocallyFinite o)
      (sphericalRep G o m) p)) :
    let _ : MetricSpace X := antiTreeMetricSpace G hG hm p
    ∃ z₀ : Completion X, cauchyBoundary X = {z₀} ∧
      ∀ (x : X) (n : ℕ), 1 ≤ n → G.toSimpleGraph.dist o x = n →
        dist (x : Completion X) z₀ =
          ∑' j : ℕ, antiTreeAlpha (sphereCard G hG.connected hG.isLocallyFinite o)
            (sphericalRep G o m) p (n + j) := by
  classical
  let w := canonicalEdgeWeight G m p
  let hlf := hG.isLocallyFinite
  let hw_nn := canonicalEdgeWeight_nonneg G hm p
  let _ : MetricSpace X := antiTreeMetricSpace G hG hm p
  have hdisc := discreteTopology_of_pathMetricSpace G hG.connected hlf w hw_nn
    (canonicalEdgeWeight_symm G m p) (fun _ _ ↦ canonicalEdgeWeight_pos_of_adj G hm p)
  let α := antiTreeAlpha (sphereCard G hG.connected hlf o) (sphericalRep G o m) p
  let r : ℕ → X := fun n ↦ (hs_ne n).choose
  have hr : ∀ n, G.toSimpleGraph.dist o (r n) = n := fun n ↦ (hs_ne n).choose_spec
  have hr_adj : ∀ n, G.Adj (r n) (r (n + 1)) := fun n ↦
    (hG.adj_iff (r n) (r (n + 1))).mpr (Or.inl (by rw [hr n, hr (n + 1)]))
  have hsum_w : Summable (fun n ↦ w (r n) (r (n + 1))) := by
    rw [← summable_nat_add_iff 1]
    have hw_eq : (fun k ↦ w (r (k + 1)) (r (k + 2))) = fun k ↦ α (k + 1) := funext fun k ↦
      canonicalEdgeWeight_of_isSphericallySymmetricAntiTree G hG hm_symm p
        (Nat.succ_le_succ (Nat.zero_le k)) (hr (k + 1)) (hr (k + 2))
    rw [hw_eq]; exact (summable_nat_add_iff 1).mpr hsum
  have hcauchy : CauchySeq r := cauchySeq_of_dist_le_of_summable (fun n ↦ w (r n) (r (n + 1)))
    (fun n ↦ pathDist_le_weight G w hw_nn (hr_adj n)) hsum_w
  obtain ⟨z₀, hz₀_tend⟩ := CompleteSpace.complete
    ((Completion.uniformContinuous_coe X).comp_cauchySeq hcauchy)
  have hz₀_tend : Tendsto (fun n ↦ (r n : Completion X)) atTop (𝓝 z₀) := hz₀_tend
  have hz₀_mem : z₀ ∈ cauchyBoundary X := fun ⟨v, hv⟩ ↦ by
    have hv_tend : Tendsto r atTop (𝓝 v) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz₀_tend ε hε
      exact ⟨N, fun n hn ↦ by simpa [← hv, Completion.dist_eq] using hN n hn⟩
    obtain ⟨N, hN⟩ := by simpa [nhds_discrete] using hv_tend
    have hadj := hr_adj N
    rw [hN N le_rfl, hN (N + 1) (Nat.le_succ N)] at hadj; exact G.adj_irrefl v hadj
  have hz_unique : ∀ z ∈ cauchyBoundary X, z = z₀ := fun z hz ↦ by
    have hz_clos : z ∈ closure (Set.range ((↑) : X → Completion X)) :=
      (Completion.denseRange_coe (α := X)).closure_eq ▸ Set.mem_univ z
    have hy_ex : ∀ k : ℕ, ∃ y : X, dist (y : Completion X) z < 1 / ((k : ℝ) + 1) := fun k ↦ by
      obtain ⟨_, ⟨y, rfl⟩, hu⟩ :=
        Metric.mem_closure_iff.mp hz_clos (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨y, dist_comm z (y : Completion X) ▸ hu⟩
    let y : ℕ → X := fun k ↦ (hy_ex k).choose
    have hy_tend : Tendsto (fun k ↦ (y k : Completion X)) atTop (𝓝 z) := by
      rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      exact ⟨K, fun k hk ↦ ((hy_ex k).choose_spec).trans
        ((one_div_le_one_div_of_le (by positivity) (by gcongr)).trans_lt hK)⟩
    have hy_fin : ∀ v : X, {k : ℕ | y k = v}.Finite := fun v ↦ by
      by_contra hinf
      exact hz ⟨v, eq_of_forall_dist_le fun ε hε ↦ by
        obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hy_tend ε hε
        obtain ⟨k, hkv, hk_not⟩ := Set.not_subset.mp fun hsub ↦
          hinf ((Finset.finite_toSet (Finset.range K)).subset hsub)
        exact (hkv : y k = v) ▸ (hK k (by simpa using hk_not)).le⟩
    have hdist_atTop : Tendsto (fun k ↦ G.toSimpleGraph.dist o (y k)) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro M
      let B : Set X := ⋃ n ∈ Finset.range M, {v : X | G.toSimpleGraph.dist o v = n}
      have hB_fin : B.Finite := (Finset.finite_toSet _).biUnion fun n _ ↦
        finite_sphere_of_isLocallyFinite G hG.connected hlf o n
      have hk_fin : {k : ℕ | y k ∈ B}.Finite := by
        have heq : {k : ℕ | y k ∈ B} = ⋃ v ∈ B, {k : ℕ | y k = v} := by ext k; simp
        exact heq ▸ hB_fin.biUnion fun v _ ↦ hy_fin v
      have hk_ev : ∀ᶠ k in atTop, y k ∉ B :=
        Nat.cofinite_eq_atTop ▸ hk_fin.compl_mem_cofinite
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hk_ev
      exact ⟨K, fun k hk ↦ not_lt.mp fun hlt ↦
        hK k hk (Set.mem_biUnion (Finset.mem_range.mpr hlt) rfl)⟩
    let nk : ℕ → ℕ := fun k ↦ G.toSimpleGraph.dist o (y k)
    have hr_sub_tend : Tendsto (fun k ↦ (r (nk k + 1) : Completion X)) atTop (𝓝 z₀) :=
      hz₀_tend.comp ((tendsto_add_atTop_nat 1).comp hdist_atTop)
    have hstep_zero : Tendsto (fun k ↦ dist (y k : Completion X) (r (nk k + 1) : Completion X))
        atTop (𝓝 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
        (hsum.tendsto_atTop_zero.comp hdist_atTop)
      filter_upwards [hdist_atTop.eventually_ge_atTop 1] with k hk1
      have hadj_k : G.Adj (y k) (r (nk k + 1)) :=
        (hG.adj_iff (y k) (r (nk k + 1))).mpr (Or.inl (by rw [hr (nk k + 1)]))
      rw [Completion.dist_eq]
      exact (pathDist_le_weight G w hw_nn hadj_k).trans_eq
        (canonicalEdgeWeight_of_isSphericallySymmetricAntiTree G hG hm_symm p hk1 rfl
          (hr (nk k + 1)))
    have hr_to_z : Tendsto (fun k ↦ (r (nk k + 1) : Completion X)) atTop (𝓝 z) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hy_tend (ε / 2) (half_pos hε)
        obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hstep_zero (ε / 2) (half_pos hε)
        refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
        have h1 := hK₁ k ((le_max_left K₁ K₂).trans hk)
        have h2 : dist (y k : Completion X) (r (nk k + 1) : Completion X) < ε / 2 := by
          simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using
            hK₂ k ((le_max_right K₁ K₂).trans hk)
        have htri := dist_triangle (r (nk k + 1) : Completion X) (y k : Completion X) z
        rw [dist_comm (r (nk k + 1) : Completion X) (y k : Completion X)] at htri; linarith
    exact tendsto_nhds_unique hr_to_z hr_sub_tend
  refine ⟨z₀, Set.eq_singleton_iff_unique_mem.mpr ⟨hz₀_mem, hz_unique⟩, fun x n hn hx ↦ ?_⟩
  have htend_idx : Tendsto (fun d : ℕ ↦ n + (d + 1)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun d hd ↦ by omega⟩
  have hdist_tend : Tendsto (fun d : ℕ ↦ dist (x : Completion X) (r (n + (d + 1)) : Completion X))
      atTop (𝓝 (dist (x : Completion X) z₀)) :=
    ((continuous_const.dist continuous_id).tendsto z₀).comp (hz₀_tend.comp htend_idx)
  have hdist_eq : (fun d : ℕ ↦ dist (x : Completion X) (r (n + (d + 1)) : Completion X)) =
      fun d : ℕ ↦ ∑ j ∈ Finset.range (d + 1), α (n + j) := funext fun d ↦ by
    rw [Completion.dist_eq]
    change pathDist G w x (r (n + (d + 1))) = _
    rw [pathDist_of_isSphericallySymmetricAntiTree G hG hs_ne hm hm_symm hp hn (by omega) hx
      (hr (n + (d + 1))), Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  rw [hdist_eq] at hdist_tend
  have hsum_n : Summable (fun j : ℕ ↦ α (n + j)) := by
    rw [show (fun j : ℕ ↦ α (n + j)) = fun j : ℕ ↦ α (j + n) from
      funext fun j ↦ congrArg α (Nat.add_comm n j)]
    exact (summable_nat_add_iff n).mpr hsum
  exact tendsto_nhds_unique hdist_tend
    (hsum_n.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

/-- On a spherically symmetric anti-tree equipped with a spherically symmetric measure `m` and the
canonical $p$-intrinsic path metric `d_w`, the Cauchy boundary `∂_{d_w} X` consists of at most one
point. -/
theorem subsingleton_cauchyBoundary_of_isSphericallySymmetricAntiTree (G : WeightedGraph X)
    {o : X} (hG : IsSphericallySymmetricAntiTree G o)
    (hs_ne : ∀ n, ∃ x, G.toSimpleGraph.dist o x = n)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (hm_symm : IsSphericallySymmetric G o m)
    {p : ℝ} (hp : 0 < p) :
    let _ : MetricSpace X := antiTreeMetricSpace G hG hm p
    Subsingleton (cauchyBoundary X) := by
  let _ : MetricSpace X := antiTreeMetricSpace G hG hm p
  by_cases hsum : Summable (antiTreeAlpha (sphereCard G hG.connected hG.isLocallyFinite o)
      (sphericalRep G o m) p)
  · obtain ⟨z₀, hz₀, _⟩ :=
      exists_cauchyBoundary_singleton_of_summable G hG hs_ne hm hm_symm hp hsum
    exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext <| by
      simp only [hz₀, Set.mem_singleton_iff] at ha hb
      exact ha.trans hb.symm⟩
  · have hempty := (cauchyBoundary_empty_iff_not_summable_antiTreeAlpha G hG hs_ne hm
      hm_symm hp).mpr hsum
    exact ⟨fun ⟨a, ha⟩ ↦ False.elim (by simp [hempty] at ha)⟩

/-- Extended distance from `x ∈ S_n` (`n ≥ 1`) to the Cauchy boundary of a spherically symmetric
anti-tree equals `∑' j, ENNReal.ofReal (antiTreeAlpha ... (n + j))` (both when the boundary is
empty and when it is a singleton). -/
theorem infEDist_cauchyBoundary_of_isSphericallySymmetricAntiTree (G : WeightedGraph X) {o : X}
    (hG : IsSphericallySymmetricAntiTree G o)
    (hs_ne : ∀ n, ∃ x, G.toSimpleGraph.dist o x = n)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (hm_symm : IsSphericallySymmetric G o m)
    {p : ℝ} (hp : 0 < p) {x : X} {n : ℕ} (hn : 1 ≤ n)
    (hx : G.toSimpleGraph.dist o x = n) :
    let _ : MetricSpace X := antiTreeMetricSpace G hG hm p
    Metric.infEDist (x : Completion X) (cauchyBoundary X) =
      ∑' j : ℕ, ENNReal.ofReal
        (antiTreeAlpha (sphereCard G hG.connected hG.isLocallyFinite o)
          (sphericalRep G o m) p (n + j)) := by
  let _ : MetricSpace X := antiTreeMetricSpace G hG hm p
  let α := antiTreeAlpha (sphereCard G hG.connected hG.isLocallyFinite o) (sphericalRep G o m) p
  have hα_nn : ∀ j, 0 ≤ α (n + j) := fun j ↦
    antiTreeAlpha_nonneg _ (sphericalRep_nonneg_of_pos G o hm) hp (n + j)
  change Metric.infEDist (x : Completion X) (cauchyBoundary X) =
    ∑' j : ℕ, ENNReal.ofReal (α (n + j))
  by_cases hsum : Summable α
  · obtain ⟨z₀, hz₀, hdist⟩ :=
      exists_cauchyBoundary_singleton_of_summable G hG hs_ne hm hm_symm hp hsum
    have hsum_n : Summable (fun j : ℕ ↦ α (n + j)) := by
      rw [show (fun j : ℕ ↦ α (n + j)) = fun j : ℕ ↦ α (j + n) from
        funext fun j ↦ congrArg α (Nat.add_comm n j)]
      exact (summable_nat_add_iff n).mpr hsum
    rw [hz₀, Metric.infEDist_singleton, edist_dist, hdist x n hn hx,
      ENNReal.ofReal_tsum_of_nonneg hα_nn hsum_n]
  · have hempty := (cauchyBoundary_empty_iff_not_summable_antiTreeAlpha G hG hs_ne hm
      hm_symm hp).mpr hsum
    have hnot_n : ¬ Summable (fun j : ℕ ↦ α (n + j)) := fun hs ↦ hsum <| by
      have h1 : (fun j : ℕ ↦ α (j + n)) = fun j : ℕ ↦ α (n + j) :=
        funext fun j ↦ congrArg α (Nat.add_comm j n)
      exact (summable_nat_add_iff n).mp (h1 ▸ hs)
    have htop : (∑' j : ℕ, ENNReal.ofReal (α (n + j))) = ⊤ := by
      rw [← not_lt_top_iff]; intro hlt
      have hcoe : (fun j : ℕ ↦ ENNReal.ofReal (α (n + j))) =
          fun j : ℕ ↦ ((Real.toNNReal (α (n + j)) : ℝ≥0) : ℝ≥0∞) := rfl
      rw [hcoe, lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable,
        ← NNReal.summable_coe] at hlt
      simp_rw [Real.coe_toNNReal _ (hα_nn _)] at hlt; exact hnot_n hlt
    rw [hempty, Metric.infEDist_empty, htop]

/-- Real-valued distance from `x ∈ S_n` (`n ≥ 1`) to the Cauchy boundary of a spherically
symmetric anti-tree when `antiTreeAlpha` is summable. -/
theorem infDist_cauchyBoundary_of_isSphericallySymmetricAntiTree (G : WeightedGraph X) {o : X}
    (hG : IsSphericallySymmetricAntiTree G o)
    (hs_ne : ∀ n, ∃ x, G.toSimpleGraph.dist o x = n)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (hm_symm : IsSphericallySymmetric G o m)
    {p : ℝ} (hp : 0 < p)
    (hsum : Summable (antiTreeAlpha (sphereCard G hG.connected hG.isLocallyFinite o)
      (sphericalRep G o m) p))
    {x : X} {n : ℕ} (hn : 1 ≤ n) (hx : G.toSimpleGraph.dist o x = n) :
    let _ : MetricSpace X := antiTreeMetricSpace G hG hm p
    Metric.infDist (x : Completion X) (cauchyBoundary X) =
      ∑' j : ℕ, antiTreeAlpha (sphereCard G hG.connected hG.isLocallyFinite o)
        (sphericalRep G o m) p (n + j) := by
  let _ : MetricSpace X := antiTreeMetricSpace G hG hm p
  obtain ⟨z₀, hz₀, hdist⟩ :=
    exists_cauchyBoundary_singleton_of_summable G hG hs_ne hm hm_symm hp hsum
  change Metric.infDist (x : Completion X) (cauchyBoundary X) = _
  rw [hz₀, Metric.infDist_singleton, hdist x n hn hx]

end AntiTreeBoundary

/-! ### Concrete spherically symmetric anti-tree realizations -/

section ConcreteAntiTree

/-- Concrete unweighted anti-tree on `Σ n : ℕ, Fin (s n)` connecting every vertex of level `n` to
every vertex of level `n + 1`. -/
def antiTreeGraph (s : ℕ → ℕ) : WeightedGraph (Σ n : ℕ, Fin (s n)) where
  b u v := if u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 then 1 else 0
  b_nonneg _ _ := by split_ifs <;> norm_num
  b_symm u v := by simp [or_comm]
  b_diag u := by simp
  summable_b u := by
    let Fplus : Finset (Σ n : ℕ, Fin (s n)) :=
      Finset.univ.map ⟨fun j : Fin (s (u.1 + 1)) ↦ ⟨u.1 + 1, j⟩,
        fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
    let Fminus : Finset (Σ n : ℕ, Fin (s n)) :=
      Finset.univ.map ⟨fun j : Fin (s (u.1 - 1)) ↦ ⟨u.1 - 1, j⟩,
        fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
    refine summable_of_ne_finset_zero (s := Fplus ∪ Fminus) fun v hv ↦ ?_
    rcases v with ⟨m, j⟩
    split_ifs with h
    · rcases h with h1 | h2
      · dsimp only at h1; subst h1
        exact False.elim (hv (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j, by simp, rfl⟩)))
      · dsimp only at h2
        have hm : u.1 - 1 = m := by omega
        subst hm
        exact False.elim (hv (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, by simp, rfl⟩)))
    · rfl

@[simp]
lemma antiTreeGraph_b (s : ℕ → ℕ) (u v : Σ n : ℕ, Fin (s n)) :
    (antiTreeGraph s).b u v = if u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 then 1 else 0 := by rfl

@[simp]
lemma antiTreeGraph_adj (s : ℕ → ℕ) (u v : Σ n : ℕ, Fin (s n)) :
    (antiTreeGraph s).Adj u v ↔ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 := by
  rw [WeightedGraph.adj_def, antiTreeGraph_b]; split_ifs with h <;> simp [h]

private lemma antiTreeGraph_exists_walk (s : ℕ → ℕ) (hs : ∀ n, 0 < s n) (hs0 : s 0 = 1) :
    ∀ (n : ℕ) (i : Fin (s n)),
      ∃ p : (antiTreeGraph s).toSimpleGraph.Walk ⟨0, ⟨0, hs 0⟩⟩ ⟨n, i⟩, p.length = n
  | 0, i => by
    have hi : i = ⟨0, hs 0⟩ := Fin.ext (by omega)
    subst hi; exact ⟨.nil, rfl⟩
  | n + 1, i => by
    obtain ⟨p, hp⟩ := antiTreeGraph_exists_walk s hs hs0 n ⟨0, hs n⟩
    have hadj : (antiTreeGraph s).toSimpleGraph.Adj ⟨n, ⟨0, hs n⟩⟩ ⟨n + 1, i⟩ := by
      rw [WeightedGraph.toSimpleGraph_adj, antiTreeGraph_adj]; exact Or.inl rfl
    exact ⟨p.concat hadj, by rw [SimpleGraph.Walk.length_concat, hp]⟩

private lemma antiTreeGraph_walk_level_le {s : ℕ → ℕ} {u v : Σ n : ℕ, Fin (s n)}
    (p : (antiTreeGraph s).toSimpleGraph.Walk u v) : v.1 ≤ u.1 + p.length := by
  induction p with
  | nil => simp
  | cons hadj _ ih =>
    rw [WeightedGraph.toSimpleGraph_adj, antiTreeGraph_adj] at hadj
    rw [SimpleGraph.Walk.length_cons]; omega

/-- Combinatorial distance from the root `⟨0, ⟨0, hs 0⟩⟩` to `⟨n, i⟩` in `antiTreeGraph s`
equals `n` whenever `s 0 = 1` and every sphere size `s n` is positive. -/
theorem dist_antiTreeGraph (s : ℕ → ℕ) (hs : ∀ n, 0 < s n) (hs0 : s 0 = 1)
    (n : ℕ) (i : Fin (s n)) :
    (antiTreeGraph s).toSimpleGraph.dist ⟨0, ⟨0, hs 0⟩⟩ ⟨n, i⟩ = n := by
  obtain ⟨p, hp⟩ := antiTreeGraph_exists_walk s hs hs0 n i
  have hle : (antiTreeGraph s).toSimpleGraph.dist ⟨0, ⟨0, hs 0⟩⟩ ⟨n, i⟩ ≤ n :=
    (SimpleGraph.dist_le p).trans_eq hp
  obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist ⟨p⟩
  have hge : n ≤ (antiTreeGraph s).toSimpleGraph.dist ⟨0, ⟨0, hs 0⟩⟩ ⟨n, i⟩ := by
    simpa [hq] using antiTreeGraph_walk_level_le q
  exact le_antisymm hle hge

/-- For any positive sphere-size sequence `s` with `s 0 = 1`, `antiTreeGraph s` is a spherically
symmetric anti-tree rooted at `⟨0, ⟨0, hs 0⟩⟩`. -/
theorem isSphericallySymmetricAntiTree_antiTreeGraph (s : ℕ → ℕ) (hs : ∀ n, 0 < s n)
    (hs0 : s 0 = 1) : IsSphericallySymmetricAntiTree (antiTreeGraph s) ⟨0, ⟨0, hs 0⟩⟩ := by
  let _ : Nonempty (Σ n : ℕ, Fin (s n)) := ⟨⟨0, ⟨0, hs 0⟩⟩⟩
  refine ⟨SimpleGraph.Connected.mk fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · obtain ⟨pu, _⟩ := antiTreeGraph_exists_walk s hs hs0 u.1 u.2
    obtain ⟨pv, _⟩ := antiTreeGraph_exists_walk s hs hs0 v.1 v.2
    exact ⟨pu.reverse.append pv⟩
  · rw [antiTreeGraph_b]; split_ifs <;> simp
  · rw [antiTreeGraph_adj, dist_antiTreeGraph s hs hs0 u.1 u.2,
      dist_antiTreeGraph s hs hs0 v.1 v.2]

/-- The sphere cardinality function of `antiTreeGraph s` around `⟨0, ⟨0, hs 0⟩⟩` equals `s`. -/
theorem sphereCard_antiTreeGraph (s : ℕ → ℕ) (hs : ∀ n, 0 < s n) (hs0 : s 0 = 1) :
    sphereCard (antiTreeGraph s) (isSphericallySymmetricAntiTree_antiTreeGraph s hs hs0).connected
      (isSphericallySymmetricAntiTree_antiTreeGraph s hs hs0).isLocallyFinite
      ⟨0, ⟨0, hs 0⟩⟩ = s := by
  classical
  ext n
  let hG := isSphericallySymmetricAntiTree_antiTreeGraph s hs hs0
  let S := (finite_sphere_of_isLocallyFinite (antiTreeGraph s) hG.connected hG.isLocallyFinite
    ⟨0, ⟨0, hs 0⟩⟩ n).toFinset
  have hbij : S = Finset.univ.map ⟨fun i : Fin (s n) ↦ (⟨n, i⟩ : Σ m : ℕ, Fin (s m)),
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩ := by
    ext ⟨m, j⟩
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred, dist_antiTreeGraph s hs hs0 m j,
      Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ by subst h; exact ⟨j, rfl⟩, fun ⟨_, h⟩ ↦ (Sigma.mk.inj_iff.mp h).1.symm⟩
  rw [sphereCard_def]; change S.card = s n; rw [hbij, Finset.card_map, Finset.card_fin]

@[simp]
lemma sphereCard_antiTreeGraph_apply (s : ℕ → ℕ) (hs : ∀ n, 0 < s n) (hs0 : s 0 = 1) (n : ℕ) :
    sphereCard (antiTreeGraph s) (isSphericallySymmetricAntiTree_antiTreeGraph s hs hs0).connected
      (isSphericallySymmetricAntiTree_antiTreeGraph s hs hs0).isLocallyFinite
      ⟨0, ⟨0, hs 0⟩⟩ n = s n :=
  congrFun (sphereCard_antiTreeGraph s hs hs0) n

/-- The classical spherically symmetric anti-tree with sphere sizes `|S_n| = n + 1` for `n ≥ 0`. -/
def classicalAntiTree : WeightedGraph (Σ n : ℕ, Fin (n + 1)) :=
  antiTreeGraph (fun n ↦ n + 1)

/-- Root vertex `⟨0, 0⟩` of `classicalAntiTree`. -/
def classicalAntiTreeRoot : Σ n : ℕ, Fin (n + 1) := ⟨0, 0⟩

/-- `classicalAntiTree` is a spherically symmetric anti-tree rooted at `classicalAntiTreeRoot`. -/
theorem isSphericallySymmetricAntiTree_classicalAntiTree :
    IsSphericallySymmetricAntiTree classicalAntiTree classicalAntiTreeRoot :=
  isSphericallySymmetricAntiTree_antiTreeGraph (fun n ↦ n + 1) (fun n ↦ Nat.succ_pos n) rfl

/-- Combinatorial distance from `classicalAntiTreeRoot` to `⟨n, i⟩` in `classicalAntiTree`. -/
@[simp]
theorem dist_classicalAntiTree (n : ℕ) (i : Fin (n + 1)) :
    classicalAntiTree.toSimpleGraph.dist classicalAntiTreeRoot ⟨n, i⟩ = n :=
  dist_antiTreeGraph (fun m ↦ m + 1) (fun m ↦ Nat.succ_pos m) rfl n i

/-- Combinatorial sphere cardinality `|S_n| = n + 1` in `classicalAntiTree`. -/
@[simp]
theorem sphereCard_classicalAntiTree (n : ℕ) :
    sphereCard classicalAntiTree isSphericallySymmetricAntiTree_classicalAntiTree.connected
      isSphericallySymmetricAntiTree_classicalAntiTree.isLocallyFinite
      classicalAntiTreeRoot n = n + 1 :=
  sphereCard_antiTreeGraph_apply (fun m ↦ m + 1) (fun m ↦ Nat.succ_pos m) rfl n

/-- Concrete non-vacuity witness on `classicalAntiTree`: under the geometric radial measure
`m ⟨n, i⟩ = (1 / 2) ^ n` and `p = 1`, all hypotheses of the anti-tree boundary theorems hold
jointly and the Cauchy boundary is a nonempty singleton. -/
theorem nonempty_cauchyBoundary_classicalAntiTree_geom :
    let m : (Σ n : ℕ, Fin (n + 1)) → ℝ := fun u ↦ (1 / 2 : ℝ) ^ u.1
    let hm : ∀ u, 0 < m u := fun _ ↦ by positivity
    let _ : MetricSpace (Σ n : ℕ, Fin (n + 1)) := antiTreeMetricSpace classicalAntiTree
      isSphericallySymmetricAntiTree_classicalAntiTree hm 1
    (cauchyBoundary (Σ n : ℕ, Fin (n + 1))).Nonempty ∧
      Subsingleton (cauchyBoundary (Σ n : ℕ, Fin (n + 1))) := by
  let m : (Σ n : ℕ, Fin (n + 1)) → ℝ := fun u ↦ (1 / 2 : ℝ) ^ u.1
  have hm : ∀ u, 0 < m u := fun _ ↦ by positivity
  have hm_symm : IsSphericallySymmetric classicalAntiTree classicalAntiTreeRoot m :=
    fun ⟨n₁, _⟩ ⟨n₂, _⟩ hd ↦ by
      rw [dist_classicalAntiTree, dist_classicalAntiTree] at hd; simp [m, hd]
  have hs_ne : ∀ n, ∃ x, classicalAntiTree.toSimpleGraph.dist classicalAntiTreeRoot x = n :=
    fun n ↦ ⟨⟨n, 0⟩, dist_classicalAntiTree n 0⟩
  let hG := isSphericallySymmetricAntiTree_classicalAntiTree
  let _ : MetricSpace (Σ n : ℕ, Fin (n + 1)) := antiTreeMetricSpace classicalAntiTree hG hm 1
  have hsum : Summable (antiTreeAlpha
      (sphereCard classicalAntiTree hG.connected hG.isLocallyFinite classicalAntiTreeRoot)
      (sphericalRep classicalAntiTree classicalAntiTreeRoot m) 1) := by
    refine Summable.of_nonneg_of_le
      (antiTreeAlpha_nonneg _ (sphericalRep_nonneg_of_pos _ _ hm) one_pos) (fun l ↦ ?_)
      summable_geometric_two
    have hrep := sphericalRep_eq_of_isSphericallySymmetric classicalAntiTree hm_symm
      (dist_classicalAntiTree l 0)
    rw [antiTreeAlpha_apply, sphereCard_classicalAntiTree, sphereCard_classicalAntiTree, hrep]
    refine (min_le_left _ _).trans ?_
    simp only [div_one, Real.rpow_one]
    exact div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ l - 1 + 1 + (l + 1 + 1)))
  have hiff := cauchyBoundary_empty_iff_not_summable_antiTreeAlpha classicalAntiTree hG hs_ne
    hm hm_symm one_pos
  exact ⟨Set.nonempty_iff_ne_empty.mpr fun hempty ↦ hiff.mp hempty hsum,
    subsingleton_cauchyBoundary_of_isSphericallySymmetricAntiTree classicalAntiTree hG hs_ne
      hm hm_symm one_pos⟩

end ConcreteAntiTree

end Papers.arxiv_2303_07092
