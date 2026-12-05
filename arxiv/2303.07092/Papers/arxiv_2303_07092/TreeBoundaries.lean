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

public import Papers.arxiv_2303_07092.Basic
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.WeightedGraph.Metric

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Weakly Spherically Symmetric Graphs and Metric Boundaries of Trees

Formalization of Subsections 6.1 and 6.2 of *Harris' criterion and Hardy inequalities on graphs*
(`arXiv:2303.07092`): weakly spherically symmetric graphs, the $p$-Laplacian and sphere sums of
spherically symmetric functions, rooted trees via incoming degrees, greatest common ancestors,
geodesic path metric identities, monotone infinite rays converging to Cauchy boundary points, and
the characterization of the Cauchy boundary distance via infinite path lengths.

## Main declarations

* **Weakly spherically symmetric graphs**: `IsSphericallySymmetric`, `sphericalRep`, `degPlus`,
  `degMinus`, `IsWeaklySphericallySymmetric`, `pLaplacian_of_isSphericallySymmetric`,
  `isSphericallySymmetric_pLaplacian`, `sphereSum`, `finite_sphere_of_isLocallyFinite`,
  `sphereSum_eq_finset_sum`, `tsum_mul_eq_tsum_sphereSum`, `ellPEnergy_eq_tsum_sphereSum`.
* **Trees and path metrics**: `isLocallyFinite_of_b_zero_one`, `degMinus_eq_one_of_isTree`,
  `isTree_iff_degMinus_eq_one_and_no_sphere_adj`, `exists_fin3_not_isTree_degMinus_eq_one`,
  `isAncestor_iff_forall_walk_mem`, `ancestorInf`, `lca`, `walkLength_eq_walk_weight`,
  `pathDist_eq_weightedDist`, `pathDist_eq_walkLength_uniquePath`, `lca_mem_uniquePath`,
  `pathDist_eq_add_lca`, `pathDist_add_of_lca_eq`.
* **Cauchy boundaries of trees**: `IsInfinitePath`, `IsInfiniteRay`, `rayLengthENN`,
  `exists_infiniteRay_tendsto_cauchyBoundary`, `exists_hasse_nat_not_monotone_paths_reverse`,
  `completeSpace_iff_cauchyBoundary_empty`, `cauchyBoundary_empty_tfae`,
  `infEDist_cauchyBoundary_eq_iInf_rayLength`, `infDist_cauchyBoundary_eq_iInf`.

## Source correspondence & errata

* Subsection 6.1 (`lines 968–1001`): weakly spherically symmetric graphs, $p$-Laplacian reduction,
  and sphere summation. Subsection 6.2 (`lines 1004–1087`): tree characterization, ancestors,
  `lca`, path metric identities, `\label{lemma:monotone paths}` (`lines 1017–1025`), and
  `\label{proposition:distance to boundary trees}` (`lines 1040–1087`).
* Erratum 1 (`lines 1004`): connected `b ∈ {0, 1}` tree characterization omits no same-sphere
  edges (`K_3` counterexample: `exists_fin3_not_isTree_degMinus_eq_one`; repaired:
  `isTree_iff_degMinus_eq_one_and_no_sphere_adj`).
* Erratum 2 (`\label{lemma:monotone paths}`, `lines 1018`): ray monotonicity printed as
  `x_n ∧ x_m = x_m` for `m ≥ n` instead of `n ≥ m` (cf. `lines 1082`); counterexample on
  `SimpleGraph.hasse ℕ` with `w(m, n) = 2⁻¹ ^ min m n`:
  `exists_hasse_nat_not_monotone_paths_reverse`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology UniformSpace
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2303_07092

/-! ### Weakly spherically symmetric graphs -/

section WeaklySphericallySymmetric

variable {X : Type*}

/-- A function `f : X → ℝ` is spherically symmetric with respect to `o : X` if it is constant on
each combinatorial sphere `{x : X | G.toSimpleGraph.dist o x = n}`. -/
def IsSphericallySymmetric (G : WeightedGraph X) (o : X) (f : X → ℝ) : Prop :=
  ∀ x y, G.toSimpleGraph.dist o x = G.toSimpleGraph.dist o y → f x = f y

lemma isSphericallySymmetric_def (G : WeightedGraph X) (o : X) (f : X → ℝ) :
    IsSphericallySymmetric G o f ↔
      ∀ x y, G.toSimpleGraph.dist o x = G.toSimpleGraph.dist o y → f x = f y := Iff.rfl

/-- Representative of a function on the combinatorial sphere of radius `n` around `o`, taking the
value at a chosen vertex on the sphere when nonempty and `0` otherwise. -/
def sphericalRep (G : WeightedGraph X) (o : X) (f : X → ℝ) (n : ℕ) : ℝ :=
  @dite ℝ (∃ x, G.toSimpleGraph.dist o x = n) (Classical.propDecidable _)
    (fun h ↦ f h.choose) (fun _ ↦ 0)

lemma sphericalRep_def (G : WeightedGraph X) (o : X) (f : X → ℝ) (n : ℕ) :
    sphericalRep G o f n = @dite ℝ (∃ x, G.toSimpleGraph.dist o x = n)
      (Classical.propDecidable _) (fun h ↦ f h.choose) (fun _ ↦ 0) := rfl

lemma sphericalRep_eq_of_isSphericallySymmetric (G : WeightedGraph X) {o : X} {f : X → ℝ}
    (hf : IsSphericallySymmetric G o f) {x : X} {n : ℕ} (hx : G.toSimpleGraph.dist o x = n) :
    sphericalRep G o f n = f x := by
  have hex : ∃ y, G.toSimpleGraph.dist o y = n := ⟨x, hx⟩
  simp only [sphericalRep_def, hex, ↓reduceDIte]
  exact hf hex.choose x (hex.choose_spec.trans hx.symm)

lemma sphericalRep_dist_eq (G : WeightedGraph X) {o : X} {f : X → ℝ}
    (hf : IsSphericallySymmetric G o f) (x : X) :
    sphericalRep G o f (G.toSimpleGraph.dist o x) = f x :=
  sphericalRep_eq_of_isSphericallySymmetric G hf rfl

/-- Outgoing degree `deg_+(x) = ∑_{y ∈ S_{d(o,x) + 1}} b(x, y)` relative to root `o`. -/
def degPlus (G : WeightedGraph X) (o x : X) : ℝ :=
  ∑' y, if G.toSimpleGraph.dist o y = G.toSimpleGraph.dist o x + 1 then G.b x y else 0

lemma degPlus_def (G : WeightedGraph X) (o x : X) : degPlus G o x =
    ∑' y, if G.toSimpleGraph.dist o y = G.toSimpleGraph.dist o x + 1 then G.b x y else 0 := rfl

/-- Incoming degree `deg_-(x) = ∑_{y ∈ S_{d(o,x) - 1}} b(x, y)` relative to root `o`, with
`deg_-(x) = 0` when `d(o, x) = 0`. -/
def degMinus (G : WeightedGraph X) (o x : X) : ℝ :=
  if G.toSimpleGraph.dist o x = 0 then 0 else
    ∑' y, if G.toSimpleGraph.dist o y + 1 = G.toSimpleGraph.dist o x then G.b x y else 0

lemma degMinus_def (G : WeightedGraph X) (o x : X) : degMinus G o x =
    if G.toSimpleGraph.dist o x = 0 then 0 else
      ∑' y, if G.toSimpleGraph.dist o y + 1 = G.toSimpleGraph.dist o x then G.b x y else 0 := rfl

lemma degMinus_eq_tsum (G : WeightedGraph X) (o x : X) : degMinus G o x =
    ∑' y, if G.toSimpleGraph.dist o y + 1 = G.toSimpleGraph.dist o x then G.b x y else 0 := by
  rw [degMinus_def]; split_ifs with h0 <;> [simp [h0]; rfl]

@[simp] lemma degMinus_root (G : WeightedGraph X) (o : X) : degMinus G o o = 0 := by
  simp [degMinus_def, SimpleGraph.dist_self]

lemma summable_degPlus_term (G : WeightedGraph X) (o x : X) : Summable fun y ↦
    if G.toSimpleGraph.dist o y = G.toSimpleGraph.dist o x + 1 then G.b x y else 0 :=
  (G.summable_b x).of_nonneg_of_le (fun y ↦ by split_ifs <;> [exact G.b_nonneg x y; exact le_rfl])
    (fun y ↦ by split_ifs <;> [exact le_rfl; exact G.b_nonneg x y])

lemma summable_degMinus_term (G : WeightedGraph X) (o x : X) : Summable fun y ↦
    if G.toSimpleGraph.dist o y + 1 = G.toSimpleGraph.dist o x then G.b x y else 0 :=
  (G.summable_b x).of_nonneg_of_le (fun y ↦ by split_ifs <;> [exact G.b_nonneg x y; exact le_rfl])
    (fun y ↦ by split_ifs <;> [exact le_rfl; exact G.b_nonneg x y])

lemma degPlus_nonneg (G : WeightedGraph X) (o x : X) : 0 ≤ degPlus G o x :=
  degPlus_def G o x ▸ tsum_nonneg fun y ↦ by split_ifs <;> [exact G.b_nonneg x y; exact le_rfl]

lemma degMinus_nonneg (G : WeightedGraph X) (o x : X) : 0 ≤ degMinus G o x :=
  degMinus_eq_tsum G o x ▸ tsum_nonneg fun y ↦ by split_ifs <;> [exact G.b_nonneg x y; exact le_rfl]

lemma degPlus_le_deg (G : WeightedGraph X) (o x : X) : degPlus G o x ≤ G.deg x :=
  (degPlus_def G o x).symm ▸ (G.deg_def x).symm ▸ (summable_degPlus_term G o x).tsum_le_tsum
    (fun y ↦ by split_ifs <;> [exact le_rfl; exact G.b_nonneg x y]) (G.summable_b x)

lemma degMinus_le_deg (G : WeightedGraph X) (o x : X) : degMinus G o x ≤ G.deg x :=
  (degMinus_eq_tsum G o x).symm ▸ (G.deg_def x).symm ▸ (summable_degMinus_term G o x).tsum_le_tsum
    (fun y ↦ by split_ifs <;> [exact le_rfl; exact G.b_nonneg x y]) (G.summable_b x)

lemma degPlus_add_degMinus_le_deg (G : WeightedGraph X) (o x : X) :
    degPlus G o x + degMinus G o x ≤ G.deg x := by
  rw [degPlus_def, degMinus_eq_tsum, G.deg_def,
    ← (summable_degPlus_term G o x).tsum_add (summable_degMinus_term G o x)]
  refine ((summable_degPlus_term G o x).add (summable_degMinus_term G o x)).tsum_le_tsum
    (fun y ↦ ?_) (G.summable_b x)
  split_ifs with h1 h2 <;> [omega; linarith; linarith; simpa using G.b_nonneg x y]

/-- A weighted graph `G` with measure `m` is weakly spherically symmetric with respect to `o` if
both `deg_+ / m` and `deg_- / m` are spherically symmetric around `o`. -/
def IsWeaklySphericallySymmetric (G : WeightedGraph X) (m : X → ℝ) (o : X) : Prop :=
  IsSphericallySymmetric G o (fun x ↦ degPlus G o x / m x) ∧
    IsSphericallySymmetric G o (fun x ↦ degMinus G o x / m x)

lemma isWeaklySphericallySymmetric_def (G : WeightedGraph X) (m : X → ℝ) (o : X) :
    IsWeaklySphericallySymmetric G m o ↔
      IsSphericallySymmetric G o (fun x ↦ degPlus G o x / m x) ∧
        IsSphericallySymmetric G o (fun x ↦ degMinus G o x / m x) := Iff.rfl

private lemma pLaplacian_of_isSphericallySymmetric_aux (G : WeightedGraph X) (hconn : G.IsConnected)
    (o : X) {p : ℝ} {f : X → ℝ} (hf_symm : IsSphericallySymmetric G o f)
    (m : X → ℝ) (x : X) :
    let f' := sphericalRep G o f
    let n := G.toSimpleGraph.dist o x
    pLaplacian G m p f x =
      (degPlus G o x / m x) * (f' n - f' (n + 1)) * |f' n - f' (n + 1)| ^ (p - 2) +
        (degMinus G o x / m x) * (f' n - f' (n - 1)) * |f' n - f' (n - 1)| ^ (p - 2) := by
  intro f' n
  let cp : ℝ := (f' n - f' (n + 1)) * |f' n - f' (n + 1)| ^ (p - 2)
  let cm : ℝ := (f' n - f' (n - 1)) * |f' n - f' (n - 1)| ^ (p - 2)
  let tp : X → ℝ := fun y ↦ (if G.toSimpleGraph.dist o y = n + 1 then G.b x y else 0) * cp
  let tm : X → ℝ := fun y ↦ (if G.toSimpleGraph.dist o y + 1 = n then G.b x y else 0) * cm
  have hfx : f x = f' n := (sphericalRep_eq_of_isSphericallySymmetric G hf_symm rfl).symm
  have hterm : ∀ y, G.b x y * (f x - f y) * |f x - f y| ^ (p - 2) = tp y + tm y := by
    intro y
    by_cases hadj : G.Adj x y
    · have hadj' := G.toSimpleGraph_adj.mpr hadj
      rcases hadj'.diff_dist_adj (u := o) with heq | hplus | hminus
      · have hxy := hf_symm x y heq.symm
        have h1 : G.toSimpleGraph.dist o y ≠ n + 1 := by omega
        have h2 : G.toSimpleGraph.dist o y + 1 ≠ n := by omega
        simp [tp, tm, hxy, h1, h2]
      · have hfy : f y = f' (n + 1) :=
          (sphericalRep_eq_of_isSphericallySymmetric G hf_symm hplus).symm
        have h1 : G.toSimpleGraph.dist o y = n + 1 := hplus
        have h2 : ¬ (n + 1 + 1 = n) := by omega
        simp only [tp, tm, h1, h2, ↓reduceIte, zero_mul, add_zero, cp, hfx, hfy, mul_assoc]
      · have hx_ne : x ≠ o := fun hxo ↦ by
          have := SimpleGraph.dist_eq_one_iff_adj.mpr (hxo ▸ hadj')
          have hn0 : n = 0 := by simp [n, hxo]
          omega
        have hnpos : 0 < n := hconn.pos_dist_of_ne hx_ne.symm
        have hsub : G.toSimpleGraph.dist o y + 1 = n := by omega
        have hne1 : G.toSimpleGraph.dist o y ≠ n + 1 := by omega
        have hfy : f y = f' (n - 1) :=
          (sphericalRep_eq_of_isSphericallySymmetric G hf_symm hminus).symm
        simp only [tp, tm, hne1, hsub, ↓reduceIte, zero_mul, zero_add, cm, hfx, hfy, mul_assoc]
    · simp [tp, tm, G.b_eq_zero_of_not_adj hadj]
  rw [pLaplacian_def]
  have hsum_eq : (∑' y, G.b x y * (f x - f y) * |f x - f y| ^ (p - 2)) =
      degPlus G o x * cp + degMinus G o x * cm := by
    rw [tsum_congr hterm, ((summable_degPlus_term G o x).mul_right cp).tsum_add
        ((summable_degMinus_term G o x).mul_right cm),
      degPlus_def, degMinus_eq_tsum, ← tsum_mul_right, ← tsum_mul_right]
  rw [hsum_eq, mul_add]; simp only [cp, cm, div_eq_inv_mul]; ring

/-- Formula for the $p$-Laplacian of a spherically symmetric function at the root `o`. -/
theorem pLaplacian_of_isSphericallySymmetric_root (G : WeightedGraph X) (hconn : G.IsConnected)
    {m : X → ℝ} (_hm : ∀ x, 0 < m x) {p : ℝ} (_hp : 1 ≤ p) (o : X) {f : X → ℝ}
    (_hf_dom : InFormalDomain G p f) (hf_symm : IsSphericallySymmetric G o f) :
    pLaplacian G m p f o = (degPlus G o o / m o) *
      (sphericalRep G o f 0 - sphericalRep G o f 1) *
      |sphericalRep G o f 0 - sphericalRep G o f 1| ^ (p - 2) := by
  simpa [SimpleGraph.dist_self, degMinus_root] using
    pLaplacian_of_isSphericallySymmetric_aux G hconn o hf_symm m o

/-- Formula for the $p$-Laplacian of a spherically symmetric function on sphere `n + 1`. -/
theorem pLaplacian_of_isSphericallySymmetric_succ (G : WeightedGraph X) (hconn : G.IsConnected)
    {m : X → ℝ} (_hm : ∀ x, 0 < m x) {p : ℝ} (_hp : 1 ≤ p) (o : X) {f : X → ℝ}
    (_hf_dom : InFormalDomain G p f) (hf_symm : IsSphericallySymmetric G o f)
    {n : ℕ} {x : X} (hx : G.toSimpleGraph.dist o x = n + 1) :
    pLaplacian G m p f x =
      (degPlus G o x / m x) * (sphericalRep G o f (n + 1) - sphericalRep G o f (n + 2)) *
          |sphericalRep G o f (n + 1) - sphericalRep G o f (n + 2)| ^ (p - 2) +
        (degMinus G o x / m x) * (sphericalRep G o f (n + 1) - sphericalRep G o f n) *
          |sphericalRep G o f (n + 1) - sphericalRep G o f n| ^ (p - 2) := by
  simpa [hx] using pLaplacian_of_isSphericallySymmetric_aux G hconn o hf_symm m x

/-- Reduction of the formal $p$-Laplacian of a spherically symmetric function `f ∈ \mathcal{F}_p`
at the root `o` and on every sphere `S_{n + 1}`. -/
theorem pLaplacian_of_isSphericallySymmetric (G : WeightedGraph X) (hconn : G.IsConnected)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 1 ≤ p) (o : X) {f : X → ℝ}
    (hf_dom : InFormalDomain G p f) (hf_symm : IsSphericallySymmetric G o f) :
    pLaplacian G m p f o = (degPlus G o o / m o) *
          (sphericalRep G o f 0 - sphericalRep G o f 1) *
          |sphericalRep G o f 0 - sphericalRep G o f 1| ^ (p - 2) ∧
      ∀ (n : ℕ) (x : X), G.toSimpleGraph.dist o x = n + 1 →
        pLaplacian G m p f x =
          (degPlus G o x / m x) * (sphericalRep G o f (n + 1) - sphericalRep G o f (n + 2)) *
              |sphericalRep G o f (n + 1) - sphericalRep G o f (n + 2)| ^ (p - 2) +
            (degMinus G o x / m x) * (sphericalRep G o f (n + 1) - sphericalRep G o f n) *
              |sphericalRep G o f (n + 1) - sphericalRep G o f n| ^ (p - 2) :=
  ⟨pLaplacian_of_isSphericallySymmetric_root G hconn hm hp o hf_dom hf_symm,
    fun _ _ hx ↦ pLaplacian_of_isSphericallySymmetric_succ G hconn hm hp o hf_dom hf_symm hx⟩

/-- On a weakly spherically symmetric graph, the formal $p$-Laplacian preserves spherical
symmetry on its formal domain. -/
theorem isSphericallySymmetric_pLaplacian (G : WeightedGraph X) (hconn : G.IsConnected)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 1 ≤ p) (o : X)
    (hwss : IsWeaklySphericallySymmetric G m o) {f : X → ℝ}
    (hf_dom : InFormalDomain G p f) (hf_symm : IsSphericallySymmetric G o f) :
    IsSphericallySymmetric G o (pLaplacian G m p f) := by
  intro x y hdist
  cases h : G.toSimpleGraph.dist o x with
  | zero =>
    rw [(hconn.dist_eq_zero_iff.mp h).symm, (hconn.dist_eq_zero_iff.mp (hdist.symm.trans h)).symm]
  | succ n =>
    have hp_eq : degPlus G o x / m x = degPlus G o y / m y := hwss.1 x y hdist
    have hm_eq : degMinus G o x / m x = degMinus G o y / m y := hwss.2 x y hdist
    rw [pLaplacian_of_isSphericallySymmetric_succ G hconn hm hp o hf_dom hf_symm h,
      pLaplacian_of_isSphericallySymmetric_succ G hconn hm hp o hf_dom hf_symm (hdist.symm.trans h),
      hp_eq, hm_eq]

/-- Sphere sum operator `A f (n) = ∑_{x ∈ S_n} f(x)` over the combinatorial sphere of radius `n`
around `o`. -/
def sphereSum (G : WeightedGraph X) (o : X) (f : X → ℝ) (n : ℕ) : ℝ :=
  ∑' x : {x : X // G.toSimpleGraph.dist o x = n}, f x.1

lemma sphereSum_def (G : WeightedGraph X) (o : X) (f : X → ℝ) (n : ℕ) :
    sphereSum G o f n = ∑' x : {x : X // G.toSimpleGraph.dist o x = n}, f x.1 := rfl

/-- Every combinatorial sphere around `o` in a connected locally finite graph is finite. -/
theorem finite_sphere_of_isLocallyFinite (G : WeightedGraph X) (hconn : G.IsConnected)
    (hlf : G.IsLocallyFinite) (o : X) (n : ℕ) :
    Set.Finite {x : X | G.toSimpleGraph.dist o x = n} := by
  induction n with
  | zero =>
    have hset : {x : X | G.toSimpleGraph.dist o x = 0} = {o} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hconn.dist_eq_zero_iff, eq_comm]
    exact hset ▸ Set.finite_singleton o
  | succ n ih =>
    refine (ih.biUnion fun w _ ↦ hlf w).subset fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x o
    cases p with
    | nil => rw [SimpleGraph.Walk.length_nil, SimpleGraph.dist_comm] at hp; omega
    | @cons _ w _ hadj q =>
      have hlen : q.length = n := by
        rw [SimpleGraph.Walk.length_cons, SimpleGraph.dist_comm] at hp; omega
      have hle : G.toSimpleGraph.dist o w ≤ n := by
        rw [SimpleGraph.dist_comm, ← hlen]; exact SimpleGraph.dist_le q
      have hge : n ≤ G.toSimpleGraph.dist o w := by
        have htri := hconn.dist_triangle (u := o) (v := w) (w := x)
        have hwx := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm; omega
      exact Set.mem_biUnion (le_antisymm hle hge) (G.adj_symm (G.toSimpleGraph_adj.mp hadj))

lemma sphereSum_eq_finset_sum (G : WeightedGraph X) (o : X) (f : X → ℝ) (n : ℕ)
    (hfin : Set.Finite {x : X | G.toSimpleGraph.dist o x = n}) :
    sphereSum G o f n = ∑ x ∈ hfin.toFinset, f x := by
  classical
  let _ : Fintype {x : X // G.toSimpleGraph.dist o x = n} := hfin.fintype
  rw [sphereSum_def, tsum_fintype]
  exact Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ hfin.mem_toFinset.mpr x.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, hfin.mem_toFinset.mp hx⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma tsum_fiber_mul_eq_of_summable (G : WeightedGraph X) (o : X) {g m : X → ℝ}
    (hm_symm : IsSphericallySymmetric G o m) (n : ℕ)
    (hsum : Summable fun x : {x : X // G.toSimpleGraph.dist o x = n} ↦ g x.1 * m x.1) :
    (∑' x : {x : X // G.toSimpleGraph.dist o x = n}, g x.1 * m x.1) =
      sphereSum G o g n * sphericalRep G o m n := by
  by_cases hne : ∃ x₀ : X, G.toSimpleGraph.dist o x₀ = n
  · have hm_eq : ∀ x : {x : X // G.toSimpleGraph.dist o x = n},
        m x.1 = sphericalRep G o m n := fun x ↦
      (sphericalRep_eq_of_isSphericallySymmetric G hm_symm x.2).symm
    simp_rw [hm_eq]
    by_cases hm0 : sphericalRep G o m n = 0
    · simp [hm0]
    · have hsum_g : Summable fun x : {x : X // G.toSimpleGraph.dist o x = n} ↦ g x.1 := by
        simpa [hm_eq, hm0] using hsum.mul_right (sphericalRep G o m n)⁻¹
      rw [tsum_mul_right, sphereSum_def]
  · have _ : IsEmpty {x : X // G.toSimpleGraph.dist o x = n} := ⟨fun x ↦ hne ⟨x.1, x.2⟩⟩
    simp [sphereSum_def]

/-- Sphere-sum identity for any summable product `g * m` with `m` spherically symmetric. -/
theorem tsum_mul_eq_tsum_sphereSum_of_summable (G : WeightedGraph X) (o : X) {g m : X → ℝ}
    (hm_symm : IsSphericallySymmetric G o m) (hsum : Summable fun x ↦ g x * m x) :
    ∑' x, g x * m x = ∑' n : ℕ, sphereSum G o g n * sphericalRep G o m n := by
  let e := Equiv.sigmaFiberEquiv (fun x : X ↦ G.toSimpleGraph.dist o x)
  have hsum_sig : Summable fun p : Σ n : ℕ, {x : X // G.toSimpleGraph.dist o x = n} ↦
      g p.2.1 * m p.2.1 := e.summable_iff.mpr hsum
  calc ∑' x, g x * m x
      = ∑' p : Σ n : ℕ, {x : X // G.toSimpleGraph.dist o x = n}, g p.2.1 * m p.2.1 :=
        (e.tsum_eq (fun x ↦ g x * m x)).symm
    _ = ∑' n : ℕ, ∑' x : {x : X // G.toSimpleGraph.dist o x = n}, g x.1 * m x.1 :=
        hsum_sig.tsum_sigma' fun n ↦ hsum_sig.sigma_factor n
    _ = ∑' n : ℕ, sphereSum G o g n * sphericalRep G o m n :=
        tsum_congr fun n ↦ tsum_fiber_mul_eq_of_summable G o hm_symm n (hsum_sig.sigma_factor n)

/-- Sphere-sum decomposition for nonnegative functions on connected locally finite graphs when `m`
is spherically symmetric and nonnegative. -/
theorem tsum_mul_eq_tsum_sphereSum (G : WeightedGraph X) (hconn : G.IsConnected)
    (hlf : G.IsLocallyFinite) (o : X) {g m : X → ℝ}
    (hm_symm : IsSphericallySymmetric G o m) (hm : ∀ x, 0 ≤ m x) (hg : ∀ x, 0 ≤ g x) :
    ∑' x, g x * m x = ∑' n : ℕ, sphereSum G o g n * sphericalRep G o m n := by
  let e := Equiv.sigmaFiberEquiv (fun x : X ↦ G.toSimpleGraph.dist o x)
  have hfin_sig : ∀ n : ℕ,
      Summable fun x : {x : X // G.toSimpleGraph.dist o x = n} ↦ g x.1 * m x.1 := fun n ↦
    have _ : Finite {x : X // G.toSimpleGraph.dist o x = n} :=
      (finite_sphere_of_isLocallyFinite G hconn hlf o n).to_subtype
    Summable.of_finite
  have hfiber : (fun n : ℕ ↦ ∑' x : {x : X // G.toSimpleGraph.dist o x = n}, g x.1 * m x.1) =
      fun n ↦ sphereSum G o g n * sphericalRep G o m n :=
    funext fun n ↦ tsum_fiber_mul_eq_of_summable G o hm_symm n (hfin_sig n)
  have hsum_iff : (Summable fun x ↦ g x * m x) ↔
      Summable fun n : ℕ ↦ sphereSum G o g n * sphericalRep G o m n := by
    let F : (Σ n : ℕ, {x : X // G.toSimpleGraph.dist o x = n}) → ℝ := fun p ↦ g p.2.1 * m p.2.1
    have hcomp : Summable ((fun x ↦ g x * m x) ∘ e) ↔ Summable F := Iff.rfl
    rw [← e.summable_iff, hcomp,
      summable_sigma_of_nonneg (f := F) fun p ↦ mul_nonneg (hg p.2.1) (hm p.2.1), hfiber]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hfin_sig, h⟩⟩
  by_cases hsum : Summable fun x ↦ g x * m x
  · exact tsum_mul_eq_tsum_sphereSum_of_summable G o hm_symm hsum
  · rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable (mt hsum_iff.mpr hsum)]

/-- Sphere-sum formula for $\ell^p(X, m)$ energy when `f ∈ \ell^p(X, m)`. -/
theorem ellPEnergy_eq_tsum_sphereSum_of_memEllP (G : WeightedGraph X) (o : X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (hm_symm : IsSphericallySymmetric G o m) {p : ℝ} {f : X → ℝ}
    (hf : MemEllP m p f) :
    ellPEnergy m p f =
      ∑' n : ℕ, ENNReal.ofReal (sphereSum G o (fun x ↦ |f x| ^ p) n * sphericalRep G o m n) := by
  have hsum := (memEllP_iff_summable hm p f).mp hf
  let e := Equiv.sigmaFiberEquiv (fun x : X ↦ G.toSimpleGraph.dist o x)
  have hsig : Summable fun q : Σ n : ℕ, {x : X // G.toSimpleGraph.dist o x = n} ↦
      |f q.2.1| ^ p * m q.2.1 := e.summable_iff.mpr hsum
  have hnonneg_n : ∀ n : ℕ, 0 ≤ sphereSum G o (fun x ↦ |f x| ^ p) n * sphericalRep G o m n :=
    fun n ↦ mul_nonneg (by rw [sphereSum_def]; exact tsum_nonneg fun _ ↦ by positivity) (by
      rw [sphericalRep_def]; split_ifs with hex <;> [exact (hm hex.choose).le; exact le_rfl])
  have hsum_n : Summable fun n : ℕ ↦
      sphereSum G o (fun x ↦ |f x| ^ p) n * sphericalRep G o m n := by
    have heq : (fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) n * sphericalRep G o m n) =
        fun n : ℕ ↦ ∑' x : {x : X // G.toSimpleGraph.dist o x = n}, |f x.1| ^ p * m x.1 :=
      funext fun n ↦ (tsum_fiber_mul_eq_of_summable G o hm_symm n (hsig.sigma_factor n)).symm
    exact heq ▸ hsig.sigma
  rw [ellPEnergy_eq_ofReal_tsum (fun x ↦ (hm x).le) p hsum,
    tsum_mul_eq_tsum_sphereSum_of_summable G o hm_symm hsum,
    ENNReal.ofReal_tsum_of_nonneg hnonneg_n hsum_n]

/-- Sphere-sum formula for $\ell^p(X, m)$ energy on connected locally finite graphs when `m` is
spherically symmetric and nonnegative. -/
theorem ellPEnergy_eq_tsum_sphereSum (G : WeightedGraph X) (hconn : G.IsConnected)
    (hlf : G.IsLocallyFinite) (o : X) {m : X → ℝ}
    (hm : ∀ x, 0 ≤ m x) (hm_symm : IsSphericallySymmetric G o m) (p : ℝ) (f : X → ℝ) :
    ellPEnergy m p f =
      ∑' n : ℕ, ENNReal.ofReal (sphereSum G o (fun x ↦ |f x| ^ p) n * sphericalRep G o m n) := by
  let e := Equiv.sigmaFiberEquiv (fun x : X ↦ G.toSimpleGraph.dist o x)
  rw [ellPEnergy_def, ← e.tsum_eq (fun x ↦ ENNReal.ofReal (|f x| ^ p * m x)), tsum_sigma']
  refine tsum_congr fun n ↦ ?_
  have _ : Finite {x : X // G.toSimpleGraph.dist o x = n} :=
    (finite_sphere_of_isLocallyFinite G hconn hlf o n).to_subtype
  have hsum_fin : Summable fun x : {x : X // G.toSimpleGraph.dist o x = n} ↦
      |f x.1| ^ p * m x.1 := Summable.of_finite
  have hnn : ∀ x : {x : X // G.toSimpleGraph.dist o x = n}, 0 ≤ |f x.1| ^ p * m x.1 :=
    fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hm x.1)
  change (∑' x : {x : X // G.toSimpleGraph.dist o x = n}, ENNReal.ofReal (|f x.1| ^ p * m x.1)) =
    ENNReal.ofReal (sphereSum G o (fun x ↦ |f x| ^ p) n * sphericalRep G o m n)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum_fin]
  exact congrArg ENNReal.ofReal
    (tsum_fiber_mul_eq_of_summable (g := fun x ↦ |f x| ^ p) G o hm_symm n hsum_fin)

end WeaklySphericallySymmetric

/-! ### Trees, ancestors, greatest common ancestor, and path metrics -/

section TreesAndPathMetrics

variable {X : Type*}

/-- Every unweighted graph (`b(x, y) ∈ {0, 1}`) is locally finite by vertex degree summability. -/
theorem isLocallyFinite_of_b_zero_one (G : WeightedGraph X)
    (hb : ∀ x y, G.b x y = 0 ∨ G.b x y = 1) : G.IsLocallyFinite := fun x ↦ by
  have hev : ∀ᶠ y in Filter.cofinite, G.b x y < (1 / 2 : ℝ) := by
    filter_upwards [(G.summable_b x).tendsto_cofinite_zero.eventually
      (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))] with y hy
    exact (abs_lt.mp (by simpa [Real.dist_eq] using hy)).2
  refine (Filter.eventually_cofinite.mp hev).subset fun y hy ↦ ?_
  have hpos := (G.adj_def x y).mp hy
  rcases hb x y with h0 | h1 <;> [linarith; (simp [h1]; norm_num)]

/-- In a tree with unit edge weights `b ∈ {0, 1}`, every non-root vertex has incoming degree `1`.
-/
theorem degMinus_eq_one_of_isTree (G : WeightedGraph X) (htree : G.IsTree)
    (hb : ∀ x y, G.b x y = 0 ∨ G.b x y = 1) (o : X) : ∀ x ≠ o, degMinus G o x = 1 := by
  classical
  intro x hxo
  obtain ⟨w, hw, huniq⟩ := htree.existsUnique_parent o hxo
  have hw_ad := (htree.isChild_iff_adj_and_dist_eq).mp hw
  have h1 : (1 : ℝ) = ∑' y, if y = w then (1 : ℝ) else 0 := (tsum_ite_eq w (fun _ ↦ (1 : ℝ))).symm
  rw [degMinus_eq_tsum, h1]; refine tsum_congr fun y ↦ ?_
  by_cases hadj : G.Adj x y
  · by_cases hyw : y = w
    · subst hyw; have hpos := (G.adj_def x y).mp hadj
      rcases hb x y with h0' | h1 <;> [linarith; simp [hw_ad.2, h1]]
    · have hndist : G.toSimpleGraph.dist o y + 1 ≠ G.toSimpleGraph.dist o x := fun hdist ↦
        hyw (huniq y ((htree.isChild_iff_adj_and_dist_eq).mpr
          ⟨(G.toSimpleGraph_adj.mpr hadj).symm, hdist.symm⟩))
      simp [hndist, hyw]
  · by_cases hyw : y = w
    · exact False.elim (hadj (hyw ▸ G.adj_symm (G.toSimpleGraph_adj.mp hw_ad.1)))
    · simp [G.b_eq_zero_of_not_adj hadj, hyw]

/-- Repaired characterization of connected `b ∈ {0, 1}` trees: `G` is a tree if and only if
every non-root vertex has incoming degree `1` and no edge joins two vertices on the same
combinatorial sphere around `o`. -/
theorem isTree_iff_degMinus_eq_one_and_no_sphere_adj (G : WeightedGraph X)
    (hconn : G.IsConnected) (hb : ∀ x y, G.b x y = 0 ∨ G.b x y = 1) (o : X) :
    G.IsTree ↔ (∀ x ≠ o, degMinus G o x = 1) ∧
      (∀ x y, G.Adj x y → G.toSimpleGraph.dist o x ≠ G.toSimpleGraph.dist o y) := by
  classical
  constructor
  · intro htree; refine ⟨degMinus_eq_one_of_isTree G htree hb o, fun x y hadj ↦ ?_⟩
    rcases (htree.adj_iff_isChild_or_isChild (o := o)).mp
        (G.toSimpleGraph_adj.mpr hadj) with hxy | hyx <;>
      · have h := (htree.isChild_iff_adj_and_dist_eq).mp ‹_›; omega
  · rintro ⟨hdeg, hno_sphere⟩
    refine ⟨hconn, fun v c hc ↦ ?_⟩
    let F : Finset X := c.support.toFinset
    obtain ⟨x, hxF, hxmax⟩ := F.exists_max_image (fun z ↦ G.toSimpleGraph.dist o z)
      ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    have hx_supp : x ∈ c.support := List.mem_toFinset.mp hxF
    let c' : G.toSimpleGraph.Walk x x := c.rotate x hx_supp
    have hc' : c'.IsCycle := hc.rotate hx_supp
    have hc'_len : 3 ≤ c'.length := hc'.three_le_length
    cases hwalk : c' with
    | nil => rw [hwalk, SimpleGraph.Walk.length_nil] at hc'_len; omega
    | @cons _ y _ hadj₁ p =>
      have hp_len : 2 ≤ p.length := by rw [hwalk, SimpleGraph.Walk.length_cons] at hc'_len; omega
      let z : X := p.reverse.snd
      have hadj₂ : G.toSimpleGraph.Adj x z := p.reverse.adj_snd (by
        rw [← SimpleGraph.Walk.length_eq_zero_iff, SimpleGraph.Walk.length_reverse]; omega)
      have hy_supp : y ∈ c.support := by
        have hy_c' : y ∈ c'.support := by rw [hwalk]; exact List.mem_of_mem_tail (by simp)
        exact (SimpleGraph.Walk.mem_support_rotate_iff c x hx_supp).mp hy_c'
      have hz_supp : z ∈ c.support := by
        have hz_p := p.reverse.getVert_mem_support 1
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz_p
        have hz_c' : z ∈ c'.support := by
          rw [hwalk, SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem x hz_p
        exact (SimpleGraph.Walk.mem_support_rotate_iff c x hx_supp).mp hz_c'
      have hy_ne_z : y ≠ z := fun hyz ↦ by
        have hnd : p.support.Nodup := by
          have := hc'.support_nodup
          rwa [hwalk, SimpleGraph.Walk.support_cons, List.tail_cons] at this
        have hidx_z : z = p.getVert (p.length - 1) := by
          change p.reverse.getVert 1 = p.getVert (p.length - 1)
          rw [SimpleGraph.Walk.getVert_reverse]
        have hget_last : p.support[p.length - 1]'(by rw [p.length_support]; omega) = z := by
          rw [hidx_z, p.getVert_eq_support_getElem (by omega)]
        have heq_elem : p.support[0] =
            p.support[p.length - 1]'(by rw [p.length_support]; omega) := by
          rw [show p.support[0] = y by simp, hget_last, hyz]
        have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq_elem; omega
      have hdy_lt := lt_of_le_of_ne (hxmax y (List.mem_toFinset.mpr hy_supp))
        (hno_sphere x y (G.toSimpleGraph_adj.mp hadj₁)).symm
      have hdz_lt := lt_of_le_of_ne (hxmax z (List.mem_toFinset.mpr hz_supp))
        (hno_sphere x z (G.toSimpleGraph_adj.mp hadj₂)).symm
      have htri_y : G.toSimpleGraph.dist o x ≤ G.toSimpleGraph.dist o y + 1 := by
        simpa [SimpleGraph.dist_eq_one_iff_adj.mpr hadj₁.symm] using
          hconn.dist_triangle (u := o) (v := y) (w := x)
      have htri_z : G.toSimpleGraph.dist o x ≤ G.toSimpleGraph.dist o z + 1 := by
        simpa [SimpleGraph.dist_eq_one_iff_adj.mpr hadj₂.symm] using
          hconn.dist_triangle (u := o) (v := z) (w := x)
      have hdy_eq : G.toSimpleGraph.dist o y + 1 = G.toSimpleGraph.dist o x := by omega
      have hdz_eq : G.toSimpleGraph.dist o z + 1 = G.toSimpleGraph.dist o x := by omega
      have hxo : x ≠ o := fun h ↦ by rw [h, SimpleGraph.dist_self] at hdy_lt; omega
      have hby : G.b x y = 1 := by
        have := (G.adj_def x y).mp (G.toSimpleGraph_adj.mp hadj₁)
        rcases hb x y with h0 | h1 <;> [linarith; exact h1]
      have hbz : G.b x z = 1 := by
        have := (G.adj_def x z).mp (G.toSimpleGraph_adj.mp hadj₂)
        rcases hb x z with h0 | h1 <;> [linarith; exact h1]
      have hdeg1 := hdeg x hxo
      let g : X → ℝ := fun u ↦
        if G.toSimpleGraph.dist o u + 1 = G.toSimpleGraph.dist o x then G.b x u else 0
      have h2_le : (2 : ℝ) ≤ degMinus G o x := by
        rw [degMinus_eq_tsum]
        have hpair : ∑ u ∈ ({y, z} : Finset X), g u ≤ ∑' u, g u :=
          (summable_degMinus_term G o x).sum_le_tsum ({y, z} : Finset X) fun u _ ↦ by
            dsimp [g]; split_ifs <;> [exact G.b_nonneg x u; exact le_rfl]
        have hpair_val : ∑ u ∈ ({y, z} : Finset X), g u = 2 := by
          rw [Finset.sum_pair hy_ne_z]; simp [g, hdy_eq, hdz_eq, hby, hbz]; norm_num
        linarith
      linarith

private def fin3CompleteGraph : WeightedGraph (Fin 3) where
  b i j := if i ≠ j then 1 else 0
  b_nonneg _ _ := by split_ifs <;> norm_num
  b_symm _ _ := by simp [ne_comm]
  b_diag _ := by simp
  summable_b _ := Summable.of_finite

/-- Erratum counterexample: the triangle graph `K_3` on `Fin 3` with root `0` is connected, has
`b ∈ {0, 1}`, and satisfies `deg_-(x) = 1` for all `x ≠ 0`, yet it is not a tree. -/
theorem exists_fin3_not_isTree_degMinus_eq_one : ∃ (G : WeightedGraph (Fin 3)) (o : Fin 3),
    G.IsConnected ∧ (∀ x y, G.b x y = 0 ∨ G.b x y = 1) ∧
      (∀ x ≠ o, degMinus G o x = 1) ∧ ¬ G.IsTree := by
  let G := fin3CompleteGraph
  have hb : ∀ x y, G.b x y = 0 ∨ G.b x y = 1 := fun x y ↦ by
    dsimp [G, fin3CompleteGraph]; split_ifs <;> simp
  have hadj_iff : ∀ x y : Fin 3, G.toSimpleGraph.Adj x y ↔ x ≠ y := fun x y ↦ by
    rw [G.toSimpleGraph_adj, G.adj_def]; dsimp [G, fin3CompleteGraph]; split_ifs with h <;> simp [h]
  have hconn : G.IsConnected := ⟨fun x y ↦ if h : x = y then h ▸ SimpleGraph.Reachable.rfl
    else SimpleGraph.Adj.reachable ((hadj_iff x y).mpr h)⟩
  have hdist1 : G.toSimpleGraph.dist 0 1 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr ((hadj_iff 0 1).mpr (by decide))
  have hdist2 : G.toSimpleGraph.dist 0 2 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr ((hadj_iff 0 2).mpr (by decide))
  have hdeg12 : ∀ i : Fin 3, G.toSimpleGraph.dist 0 i = 1 → degMinus G 0 i = 1 := fun i hi ↦ by
    fin_cases i
    · dsimp at hi; rw [SimpleGraph.dist_self] at hi; simp at hi
    · change degMinus G 0 1 = 1; rw [degMinus_eq_tsum, tsum_fintype, Fin.sum_univ_three]
      change (if G.toSimpleGraph.dist 0 0 + 1 = G.toSimpleGraph.dist 0 1 then G.b 1 0 else 0) +
          (if G.toSimpleGraph.dist 0 1 + 1 = G.toSimpleGraph.dist 0 1 then G.b 1 1 else 0) +
          (if G.toSimpleGraph.dist 0 2 + 1 = G.toSimpleGraph.dist 0 1 then G.b 1 2 else 0) = 1
      rw [SimpleGraph.dist_self, hdist1, hdist2]; dsimp [G, fin3CompleteGraph]; norm_num
    · change degMinus G 0 2 = 1; rw [degMinus_eq_tsum, tsum_fintype, Fin.sum_univ_three]
      change (if G.toSimpleGraph.dist 0 0 + 1 = G.toSimpleGraph.dist 0 2 then G.b 2 0 else 0) +
          (if G.toSimpleGraph.dist 0 1 + 1 = G.toSimpleGraph.dist 0 2 then G.b 2 1 else 0) +
          (if G.toSimpleGraph.dist 0 2 + 1 = G.toSimpleGraph.dist 0 2 then G.b 2 2 else 0) = 1
      rw [SimpleGraph.dist_self, hdist1, hdist2]; dsimp [G, fin3CompleteGraph]; norm_num
  have hdeg : ∀ x ≠ (0 : Fin 3), degMinus G 0 x = 1 := fun x hx ↦ by
    fin_cases x
    · exact absurd rfl hx
    · exact hdeg12 1 hdist1
    · exact hdeg12 2 hdist2
  have hnot_tree : ¬ G.IsTree := fun htree ↦ htree.isAcyclic (.cons ((hadj_iff 0 1).mpr (by decide))
      (.cons ((hadj_iff 1 2).mpr (by decide)) (.cons ((hadj_iff 2 0).mpr (by decide)) .nil)))
      { isTrail := by rw [SimpleGraph.Walk.isTrail_def]; simp,
        ne_nil := by simp, support_nodup := by simp }
  exact ⟨G, 0, hconn, hb, hdeg, hnot_tree⟩

/-- In a rooted tree `(G, o)`, vertex `z` is an ancestor of `x` if and only if every walk from `x`
to `o` passes through `z`. -/
theorem isAncestor_iff_forall_walk_mem (G : WeightedGraph X) (htree : G.IsTree) (o z x : X) :
    htree.IsAncestor o z x ↔ ∀ p : G.toSimpleGraph.Walk x o, z ∈ p.support := by
  classical
  constructor
  · intro hz p
    have hz_rev : z ∈ (htree.uniquePath x o).support := by
      rw [← htree.uniquePath_reverse o x, SimpleGraph.Walk.support_reverse, List.mem_reverse]
      exact (htree.isAncestor_def o z x).mp hz
    rw [← htree.uniquePath_eq_of_isPath p.bypass_isPath] at hz_rev
    exact SimpleGraph.Walk.support_bypass_subset_support p hz_rev
  · intro h; have hz := h (htree.uniquePath x o)
    rw [← htree.uniquePath_reverse o x, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    exact (htree.isAncestor_def o z x).mpr hz

private lemma isAncestor_iff_dist_le_of_isAncestor (G : WeightedGraph X) (htree : G.IsTree)
    (o : X) {u v x : X} (hu : htree.IsAncestor o u x) (hv : htree.IsAncestor o v x) :
    htree.IsAncestor o u v ↔ G.toSimpleGraph.dist o u ≤ G.toSimpleGraph.dist o v := by
  constructor
  · intro huv; simpa [SimpleGraph.vertexLength_def] using htree.vertexLength_le_of_isAncestor huv
  · intro hdist
    have hu_mem : u ∈ ((htree.uniquePath o v).append (htree.uniquePath v x)).support := by
      rw [htree.uniquePath_append_of_mem_support ((htree.isAncestor_def o v x).mp hv)]
      exact (htree.isAncestor_def o u x).mp hu
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hu_mem with huv | hvux
    · exact (htree.isAncestor_def o u v).mpr huv
    · have hvx := (htree.isAncestor_iff_dist_add_dist_eq).mp hv
      have hux := (htree.isAncestor_iff_dist_add_dist_eq).mp hu
      have hdvx := htree.dist_add_dist_eq_of_mem_uniquePath_support hvux
      have hvu : v = u := htree.connected.dist_eq_zero_iff.mp (by omega)
      exact hvu ▸ htree.isAncestor_refl o v

private lemma eq_of_isAncestor_dist_eq (G : WeightedGraph X) (htree : G.IsTree) (o : X)
    {u v x : X} (hu : htree.IsAncestor o u x) (hv : htree.IsAncestor o v x)
    (hdist : G.toSimpleGraph.dist o u = G.toSimpleGraph.dist o v) : u = v :=
  htree.isAncestor_antisymm
    ((isAncestor_iff_dist_le_of_isAncestor G htree o hu hv).mpr hdist.le)
    ((isAncestor_iff_dist_le_of_isAncestor G htree o hv hu).mpr hdist.symm.le)

/-- Greatest common ancestor `\wedge A` of a nonempty subset `A` of a rooted tree `(G, o)`. -/
def ancestorInf (G : WeightedGraph X) (htree : G.IsTree) (o : X)
    (A : Set X) (hA : A.Nonempty) : X :=
  let _ := Classical.propDecidable
  let S := (htree.uniquePath o hA.some).support.toFinset.filter
    (fun z ↦ ∀ x ∈ A, htree.IsAncestor o z x)
  have hS : S.Nonempty := ⟨o, Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (htree.uniquePath o hA.some).start_mem_support,
      fun _ _ ↦ htree.isAncestor_root o _⟩⟩
  (S.exists_max_image (fun z ↦ G.toSimpleGraph.dist o z) hS).choose

lemma ancestorInf_def (G : WeightedGraph X) (htree : G.IsTree) (o : X)
    (A : Set X) (hA : A.Nonempty) : ancestorInf G htree o A hA =
      let _ := Classical.propDecidable
      let S := (htree.uniquePath o hA.some).support.toFinset.filter
        (fun z ↦ ∀ x ∈ A, htree.IsAncestor o z x)
      have hS : S.Nonempty := ⟨o, Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (htree.uniquePath o hA.some).start_mem_support,
          fun _ _ ↦ htree.isAncestor_root o _⟩⟩
      (S.exists_max_image (fun z ↦ G.toSimpleGraph.dist o z) hS).choose := rfl

/-- Binary greatest common ancestor `x \wedge y` in a rooted tree `(G, o)`. -/
def lca (G : WeightedGraph X) (htree : G.IsTree) (o x y : X) : X :=
  ancestorInf G htree o {x, y} ⟨x, Set.mem_insert x {y}⟩

lemma lca_def (G : WeightedGraph X) (htree : G.IsTree) (o x y : X) :
    lca G htree o x y = ancestorInf G htree o {x, y} ⟨x, Set.mem_insert x {y}⟩ := rfl

/-- The greatest common ancestor `\wedge A` is an ancestor of every vertex in `A`. -/
theorem ancestorInf_isAncestor (G : WeightedGraph X) (htree : G.IsTree) (o : X)
    {A : Set X} (hA : A.Nonempty) {x : X} (hx : x ∈ A) :
    htree.IsAncestor o (ancestorInf G htree o A hA) x := by
  let _ := Classical.propDecidable
  let S := (htree.uniquePath o hA.some).support.toFinset.filter
    (fun z ↦ ∀ y ∈ A, htree.IsAncestor o z y)
  have hS : S.Nonempty := ⟨o, Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (htree.uniquePath o hA.some).start_mem_support,
      fun _ _ ↦ htree.isAncestor_root o _⟩⟩
  exact (Finset.mem_filter.mp
    ((S.exists_max_image (fun z ↦ G.toSimpleGraph.dist o z) hS).choose_spec.1)).2 x hx

/-- Any common ancestor `z` of `A` satisfies `d(o, z) ≤ d(o, \wedge A)`. -/
theorem dist_le_dist_ancestorInf (G : WeightedGraph X) (htree : G.IsTree) (o : X)
    {A : Set X} (hA : A.Nonempty) {z : X} (hz : ∀ x ∈ A, htree.IsAncestor o z x) :
    G.toSimpleGraph.dist o z ≤ G.toSimpleGraph.dist o (ancestorInf G htree o A hA) := by
  let _ := Classical.propDecidable
  let S := (htree.uniquePath o hA.some).support.toFinset.filter
    (fun u ↦ ∀ y ∈ A, htree.IsAncestor o u y)
  have hS : S.Nonempty := ⟨o, Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (htree.uniquePath o hA.some).start_mem_support,
      fun _ _ ↦ htree.isAncestor_root o _⟩⟩
  exact (S.exists_max_image (fun u ↦ G.toSimpleGraph.dist o u) hS).choose_spec.2 z
    (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
      ((htree.isAncestor_def o z hA.some).mp (hz hA.some hA.some_mem)), hz⟩)

lemma isAncestor_ancestorInf (G : WeightedGraph X) (htree : G.IsTree) (o : X)
    {A : Set X} (hA : A.Nonempty) {z : X} (hz : ∀ x ∈ A, htree.IsAncestor o z x) :
    htree.IsAncestor o z (ancestorInf G htree o A hA) :=
  (isAncestor_iff_dist_le_of_isAncestor G htree o (hz hA.some hA.some_mem)
    (ancestorInf_isAncestor G htree o hA hA.some_mem)).mpr
      (dist_le_dist_ancestorInf G htree o hA hz)

/-- Uniqueness of the greatest common ancestor `\wedge A`: any common ancestor maximizing root
distance among common ancestors equals `ancestorInf G htree o A hA`. -/
theorem ancestorInf_unique (G : WeightedGraph X) (htree : G.IsTree) (o : X)
    {A : Set X} (hA : A.Nonempty) {w : X} (hw : ∀ x ∈ A, htree.IsAncestor o w x)
    (hmax : ∀ z, (∀ x ∈ A, htree.IsAncestor o z x) →
      G.toSimpleGraph.dist o z ≤ G.toSimpleGraph.dist o w) :
    w = ancestorInf G htree o A hA :=
  eq_of_isAncestor_dist_eq G htree o (hw hA.some hA.some_mem)
    (ancestorInf_isAncestor G htree o hA hA.some_mem)
    (le_antisymm (dist_le_dist_ancestorInf G htree o hA hw)
      (hmax _ fun _ hx ↦ ancestorInf_isAncestor G htree o hA hx))

lemma lca_isAncestor_left (G : WeightedGraph X) (htree : G.IsTree) (o x y : X) :
    htree.IsAncestor o (lca G htree o x y) x :=
  ancestorInf_isAncestor G htree o ⟨x, Set.mem_insert x {y}⟩ (Set.mem_insert x {y})

lemma lca_isAncestor_right (G : WeightedGraph X) (htree : G.IsTree) (o x y : X) :
    htree.IsAncestor o (lca G htree o x y) y :=
  ancestorInf_isAncestor G htree o ⟨x, Set.mem_insert x {y}⟩ (Set.mem_insert_of_mem x rfl)

lemma isAncestor_lca_iff (G : WeightedGraph X) (htree : G.IsTree) (o z x y : X) :
    htree.IsAncestor o z (lca G htree o x y) ↔
      htree.IsAncestor o z x ∧ htree.IsAncestor o z y := by
  refine ⟨fun hz ↦ ⟨htree.isAncestor_trans hz (lca_isAncestor_left G htree o x y),
      htree.isAncestor_trans hz (lca_isAncestor_right G htree o x y)⟩, fun ⟨hzx, hzy⟩ ↦ ?_⟩
  refine isAncestor_ancestorInf G htree o ⟨x, Set.mem_insert x {y}⟩ ?_
  rintro u (hux | huy) <;> [exact hux ▸ hzx; exact (Set.mem_singleton_iff.mp huy).symm ▸ hzy]

theorem lca_comm (G : WeightedGraph X) (htree : G.IsTree) (o x y : X) :
    lca G htree o x y = lca G htree o y x := by
  refine (ancestorInf_unique G htree o ⟨x, Set.mem_insert x {y}⟩ ?_ ?_).symm
  · rintro u (hux | huy) <;>
      [exact hux ▸ lca_isAncestor_right G htree o y x;
       exact (Set.mem_singleton_iff.mp huy).symm ▸ lca_isAncestor_left G htree o y x]
  · intro z hz
    refine dist_le_dist_ancestorInf G htree o ⟨y, Set.mem_insert y {x}⟩ ?_
    rintro u (huy | hux) <;> [exact huy ▸ hz y (Set.mem_insert_of_mem x rfl);
      exact (Set.mem_singleton_iff.mp hux).symm ▸ hz x (Set.mem_insert x {y})]

@[simp] lemma lca_self (G : WeightedGraph X) (htree : G.IsTree) (o x : X) :
    lca G htree o x x = x := by
  refine (ancestorInf_unique G htree o ⟨x, Set.mem_insert x {x}⟩ ?_ ?_).symm
  · rintro u (hux | hux') <;>
      [exact hux ▸ htree.isAncestor_refl o x;
       exact (Set.mem_singleton_iff.mp hux').symm ▸ htree.isAncestor_refl o x]
  · intro z hz; simpa [SimpleGraph.vertexLength_def] using
      htree.vertexLength_le_of_isAncestor (hz x (Set.mem_insert x {x}))

theorem lca_eq_left_iff (G : WeightedGraph X) (htree : G.IsTree) (o x y : X) :
    lca G htree o x y = x ↔ htree.IsAncestor o x y := by
  refine ⟨fun h ↦ h ▸ lca_isAncestor_right G htree o x y, fun hxy ↦ ?_⟩
  refine (ancestorInf_unique G htree o ⟨x, Set.mem_insert x {y}⟩ ?_ ?_).symm
  · rintro u (hux | huy) <;>
      [exact hux ▸ htree.isAncestor_refl o x; exact (Set.mem_singleton_iff.mp huy).symm ▸ hxy]
  · intro z hz; simpa [SimpleGraph.vertexLength_def] using
      htree.vertexLength_le_of_isAncestor (hz x (Set.mem_insert x {y}))

theorem lca_eq_right_iff (G : WeightedGraph X) (htree : G.IsTree) (o x y : X) :
    lca G htree o x y = y ↔ htree.IsAncestor o y x := by rw [lca_comm, lca_eq_left_iff]

lemma walkLength_eq_walk_weight {G : WeightedGraph X} (w : X → X → ℝ)
    {x y : X} (γ : G.toSimpleGraph.Walk x y) : walkLength w γ = γ.weight w := by
  induction γ with | nil => simp | cons _ _ ih => simp [ih]

lemma pathDist_eq_weightedDist (G : WeightedGraph X) (w : X → X → ℝ) (x y : X) :
    pathDist G w x y = G.toSimpleGraph.weightedDist w x y := by
  rw [pathDist_def, SimpleGraph.weightedDist_def]; simp_rw [walkLength_eq_walk_weight]

/-- On a tree with nonnegative edge weights, `pathDist G w x y` equals the weight of the unique
simple path joining `x` and `y`. -/
theorem pathDist_eq_walkLength_uniquePath (G : WeightedGraph X) (htree : G.IsTree)
    (w : X → X → ℝ) (hw : ∀ x y, 0 ≤ w x y) (x y : X) :
    pathDist G w x y = walkLength w (htree.uniquePath x y) := by
  classical
  refine le_antisymm (pathDist_le_walkLength G w hw _) ?_
  rw [pathDist_def]
  refine le_csInf ⟨walkLength w (htree.uniquePath x y), htree.uniquePath x y, rfl⟩ ?_
  rintro _ ⟨γ, rfl⟩
  have hle := γ.weight_bypass_le (w := w) (fun _ _ _ ↦ hw _ _)
  rw [htree.uniquePath_eq_of_isPath γ.bypass_isPath] at hle
  simpa [walkLength_eq_walk_weight] using hle

/-- In a rooted tree `(G, o)`, the greatest common ancestor `x \wedge y` lies on the unique simple
path between `x` and `y`. -/
theorem lca_mem_uniquePath (G : WeightedGraph X) (htree : G.IsTree) (o x y : X) :
    lca G htree o x y ∈ (htree.uniquePath x y).support := by
  classical
  let u := lca G htree o x y
  let p₁ : G.toSimpleGraph.Walk x u := htree.uniquePath x u
  let p₂ : G.toSimpleGraph.Walk u y := htree.uniquePath u y
  have hux : htree.IsAncestor o u x := lca_isAncestor_left G htree o x y
  have huy : htree.IsAncestor o u y := lca_isAncestor_right G htree o x y
  have hinter : ∀ z ∈ p₁.support, z ∈ p₂.support → z = u := fun z hz1 hz2 ↦ by
    have hzu_x : z ∈ (htree.uniquePath u x).support := by
      rw [← htree.uniquePath_reverse x u, SimpleGraph.Walk.support_reverse, List.mem_reverse]
      exact hz1
    have hzx : htree.IsAncestor o z x := by
      rw [htree.isAncestor_def,
        ← htree.uniquePath_append_of_mem_support ((htree.isAncestor_def o u x).mp hux)]
      exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr hzu_x)
    have hzy : htree.IsAncestor o z y := by
      rw [htree.isAncestor_def,
        ← htree.uniquePath_append_of_mem_support ((htree.isAncestor_def o u y).mp huy)]
      exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr hz2)
    have hz_le : G.toSimpleGraph.dist o z ≤ G.toSimpleGraph.dist o u := by
      refine dist_le_dist_ancestorInf G htree o ⟨x, Set.mem_insert x {y}⟩ ?_
      rintro v (hvx | hvy) <;> [exact hvx ▸ hzx; exact (Set.mem_singleton_iff.mp hvy).symm ▸ hzy]
    have hu_le : G.toSimpleGraph.dist o u ≤ G.toSimpleGraph.dist o z := by
      have hdux := htree.dist_add_dist_eq_of_mem_uniquePath_support hzu_x
      have h1 := (htree.isAncestor_iff_dist_add_dist_eq).mp hux
      have h2 := (htree.isAncestor_iff_dist_add_dist_eq).mp hzx; omega
    exact eq_of_isAncestor_dist_eq G htree o hzx hux (le_antisymm hz_le hu_le)
  have happ_isPath : (p₁.append p₂).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
    refine List.nodup_append.mpr ⟨(htree.uniquePath_isPath x u).support_nodup,
      (htree.uniquePath_isPath u y).support_nodup.tail, fun a ha1 b hb2 hab ↦ ?_⟩
    rw [hab] at ha1; rw [hinter b ha1 (List.mem_of_mem_tail hb2)] at hb2
    have hnd2 := (htree.uniquePath_isPath u y).support_nodup
    have hstart : p₂.support = u :: p₂.support.tail := by
      cases hp : p₂.support with
      | nil => exact absurd hp (SimpleGraph.Walk.support_ne_nil p₂)
      | cons hd tl =>
        have hh := SimpleGraph.Walk.head_support p₂; simp only [hp, List.head_cons] at hh; simp [hh]
    rw [hstart] at hnd2; exact (List.nodup_cons.mp hnd2).1 hb2
  rw [← htree.uniquePath_eq_of_isPath happ_isPath]
  exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl p₁.end_mem_support)

/-- Path-metric additivity via the greatest common ancestor on a tree. -/
theorem pathDist_eq_add_lca (G : WeightedGraph X) (htree : G.IsTree) (o : X)
    (w : X → X → ℝ) (hw : ∀ x y, 0 ≤ w x y) (x y : X) : pathDist G w x y =
      pathDist G w x (lca G htree o x y) + pathDist G w (lca G htree o x y) y := by
  rw [pathDist_eq_walkLength_uniquePath G htree w hw x y,
    pathDist_eq_walkLength_uniquePath G htree w hw x (lca G htree o x y),
    pathDist_eq_walkLength_uniquePath G htree w hw (lca G htree o x y) y,
    ← walkLength_append w (htree.uniquePath x (lca G htree o x y))
      (htree.uniquePath (lca G htree o x y) y),
    htree.uniquePath_append_of_mem_support (lca_mem_uniquePath G htree o x y)]

/-- Path-metric additivity along an ancestral chain `x \wedge y = x` and `y \wedge z = y`. -/
theorem pathDist_add_of_lca_eq (G : WeightedGraph X) (htree : G.IsTree) (o : X)
    (w : X → X → ℝ) (hw : ∀ x y, 0 ≤ w x y) {x y z : X}
    (hxy : lca G htree o x y = x) (hyz : lca G htree o y z = y) :
    pathDist G w x z = pathDist G w x y + pathDist G w y z := by
  have hfull : (htree.uniquePath o x).append
      ((htree.uniquePath x y).append (htree.uniquePath y z)) = htree.uniquePath o z := by
    rw [SimpleGraph.Walk.append_assoc,
      htree.uniquePath_append_of_mem_support
        ((htree.isAncestor_def o x y).mp ((lca_eq_left_iff G htree o x y).mp hxy)),
      htree.uniquePath_append_of_mem_support
        ((htree.isAncestor_def o y z).mp ((lca_eq_left_iff G htree o y z).mp hyz))]
  have heq : (htree.uniquePath x y).append (htree.uniquePath y z) = htree.uniquePath x z :=
    htree.uniquePath_eq_of_isPath (SimpleGraph.Walk.IsPath.of_append_right
      (hfull ▸ htree.uniquePath_isPath o z))
  rw [pathDist_eq_walkLength_uniquePath G htree w hw x z,
    pathDist_eq_walkLength_uniquePath G htree w hw x y,
    pathDist_eq_walkLength_uniquePath G htree w hw y z, ← walkLength_append w, heq]

end TreesAndPathMetrics

/-! ### Infinite rays, Lemma 6.1, and Cauchy boundary distances on trees -/

section TreeBoundaries

variable {X : Type*}

/-- An infinite path in `G` is a sequence `γ : ℕ → X` with `G.Adj (γ n) (γ (n + 1))` for every
`n : ℕ`. -/
def IsInfinitePath (G : WeightedGraph X) (γ : ℕ → X) : Prop := ∀ n, G.Adj (γ n) (γ (n + 1))

lemma isInfinitePath_def (G : WeightedGraph X) (γ : ℕ → X) :
    IsInfinitePath G γ ↔ ∀ n, G.Adj (γ n) (γ (n + 1)) := Iff.rfl

/-- An infinite injective ray in `G` is an injective infinite path `γ : ℕ → X`. -/
def IsInfiniteRay (G : WeightedGraph X) (γ : ℕ → X) : Prop :=
  Function.Injective γ ∧ ∀ n, G.Adj (γ n) (γ (n + 1))

lemma isInfiniteRay_def (G : WeightedGraph X) (γ : ℕ → X) :
    IsInfiniteRay G γ ↔ Function.Injective γ ∧ ∀ n, G.Adj (γ n) (γ (n + 1)) := Iff.rfl

lemma IsInfiniteRay.isInfinitePath {G : WeightedGraph X} {γ : ℕ → X}
    (hγ : IsInfiniteRay G γ) : IsInfinitePath G γ := hγ.2

lemma isInfiniteRay_iff_isInjectiveRay (G : WeightedGraph X) (γ : ℕ → X) :
    IsInfiniteRay G γ ↔ G.toSimpleGraph.IsInjectiveRay γ := by
  rw [isInfiniteRay_def, SimpleGraph.isInjectiveRay_iff]; simp_rw [G.toSimpleGraph_adj]

/-- Total edge length `L_w(γ) = ∑' n, w (γ n) (γ (n + 1))` in `ℝ≥0∞` of an infinite sequence
`γ : ℕ → X`. -/
def rayLengthENN (w : X → X → ℝ) (γ : ℕ → X) : ℝ≥0∞ := ∑' n, ENNReal.ofReal (w (γ n) (γ (n + 1)))

lemma rayLengthENN_def (w : X → X → ℝ) (γ : ℕ → X) :
    rayLengthENN w γ = ∑' n, ENNReal.ofReal (w (γ n) (γ (n + 1))) := rfl

lemma rayLengthENN_lt_top_iff_summable {w : X → X → ℝ} (hw : ∀ x y, 0 ≤ w x y) (γ : ℕ → X) :
    rayLengthENN w γ < ⊤ ↔ Summable fun n ↦ w (γ n) (γ (n + 1)) := by
  have hcoe : (fun n ↦ ENNReal.ofReal (w (γ n) (γ (n + 1)))) =
      fun n ↦ ((Real.toNNReal (w (γ n) (γ (n + 1))) : ℝ≥0) : ℝ≥0∞) := rfl
  rw [rayLengthENN_def, hcoe, lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable,
    ← NNReal.summable_coe]; simp_rw [Real.coe_toNNReal _ (hw _ _)]

lemma rayLengthENN_eq_top_iff_not_summable {w : X → X → ℝ} (hw : ∀ x y, 0 ≤ w x y) (γ : ℕ → X) :
    rayLengthENN w γ = ⊤ ↔ ¬ Summable fun n ↦ w (γ n) (γ (n + 1)) := by
  rw [← rayLengthENN_lt_top_iff_summable hw γ, not_lt, top_le_iff]

private lemma pathMetricSpace_dist (G : WeightedGraph X) (hconn : G.IsConnected)
    (hlf : G.IsLocallyFinite) (w : X → X → ℝ) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y) (x y : X) :
    @dist X (pathMetricSpace G hconn hlf w hw_nonneg hw_symm hw_pos).toDist x y =
      pathDist G w x y := rfl

private lemma pathWalk_of_infinitePath {G : WeightedGraph X} (w : X → X → ℝ) {γ : ℕ → X}
    (hγ : IsInfinitePath G γ) (m : ℕ) :
    ∀ d : ℕ, ∃ p : G.toSimpleGraph.Walk (γ m) (γ (m + d)),
      walkLength w p = ∑ k ∈ Finset.Ico m (m + d), w (γ k) (γ (k + 1))
  | 0 => ⟨.nil, by simp⟩
  | d + 1 => by
    obtain ⟨p, hp⟩ := pathWalk_of_infinitePath w hγ m d
    refine ⟨p.concat (G.toSimpleGraph_adj.mpr (hγ (m + d))), ?_⟩
    rw [walkLength_eq_walk_weight, SimpleGraph.Walk.weight_concat, ← walkLength_eq_walk_weight,
      hp, ← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right m d)]

/-- Approximating monotone infinite ray to any point in the Cauchy boundary of a tree with
`b ∈ {0, 1}` (repaired index monotonicity `m ≤ n → x n ∧ x m = x m`). -/
theorem exists_infiniteRay_tendsto_cauchyBoundary (G : WeightedGraph X) (htree : G.IsTree)
    (hb : ∀ x y, G.b x y = 0 ∨ G.b x y = 1) (o : X) (w : X → X → ℝ)
    (hw_nonneg : ∀ x y, 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x)
    (hw_pos : ∀ x y, G.Adj x y → 0 < w x y) :
    let _ : MetricSpace X := pathMetricSpace G htree.connected
      (isLocallyFinite_of_b_zero_one G hb) w hw_nonneg hw_symm hw_pos
    ∀ z ∈ cauchyBoundary X, ∃ x : ℕ → X,
      x 0 = o ∧ IsInfiniteRay G x ∧
        Tendsto (fun n ↦ (x n : Completion X)) atTop (𝓝 z) ∧
        (∀ m n, m ≤ n → lca G htree o (x n) (x m) = x m) ∧
        (∀ m n, m < n → pathDist G w (x n) (x m) = ∑ k ∈ Finset.Ico m n, w (x k) (x (k + 1))) := by
  classical
  let hlf := isLocallyFinite_of_b_zero_one G hb
  let _ : MetricSpace X := pathMetricSpace G htree.connected hlf w hw_nonneg hw_symm hw_pos
  let _ : G.toSimpleGraph.LocallyFinite := fun v ↦ (hlf v).fintype
  intro _ z hz
  have hz_clos : z ∈ closure (Set.range ((↑) : X → Completion X)) :=
    (Completion.denseRange_coe (α := X)).closure_eq ▸ Set.mem_univ z
  have hy_exists : ∀ k : ℕ, ∃ y : X, dist (y : Completion X) z < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨_, ⟨y, rfl⟩, hu⟩ :=
      Metric.mem_closure_iff.mp hz_clos (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨y, dist_comm z (y : Completion X) ▸ hu⟩
  let y : ℕ → X := fun k ↦ (hy_exists k).choose
  have hy_tendsto : Tendsto (fun k ↦ (y k : Completion X)) atTop (𝓝 z) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    exact ⟨K, fun k hk ↦ ((hy_exists k).choose_spec).trans
      ((one_div_le_one_div_of_le (by positivity) (by gcongr)).trans_lt hK)⟩
  have hy_finite : ∀ v : X, {k : ℕ | y k = v}.Finite := fun v ↦ by
    by_contra hinf
    exact hz ⟨v, eq_of_forall_dist_le fun ε hε ↦ by
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hy_tendsto ε hε
      obtain ⟨k, hkv, hk_not⟩ := Set.not_subset.mp fun hsub ↦
        hinf ((Finset.finite_toSet (Finset.range K)).subset hsub)
      exact (hkv : y k = v) ▸ (hK k (by simpa using hk_not)).le⟩
  let State := {v : X // {k : ℕ | htree.IsAncestor o v (y k)}.Infinite}
  have hstep : ∀ s : State, ∃ c : X,
      htree.IsChild o s.1 c ∧ {k : ℕ | htree.IsAncestor o c (y k)}.Infinite := fun ⟨v, hv⟩ ↦ by
    have hv_ne : {k : ℕ | htree.IsAncestor o v (y k) ∧ y k ≠ v}.Infinite :=
      (by ext k; simp : {k : ℕ | htree.IsAncestor o v (y k) ∧ y k ≠ v} =
        {k : ℕ | htree.IsAncestor o v (y k)} \ {k : ℕ | y k = v}) ▸ hv.sdiff (hy_finite v)
    let f_child : {k : ℕ | htree.IsAncestor o v (y k) ∧ y k ≠ v} → htree.children o v := fun k ↦
      let hex := (htree.mem_sector_ne_iff_existsUnique_child (o := o) (u := v) (v := y k.1)).mp k.2
      ⟨Classical.choose hex, (Classical.choose_spec hex).1.1⟩
    have _ : Infinite {k : ℕ | htree.IsAncestor o v (y k) ∧ y k ≠ v} :=
      Set.infinite_coe_iff.mpr hv_ne
    have _ : Finite (htree.children o v) := (htree.finite_children o v).to_subtype
    obtain ⟨c, hc_inf⟩ := Finite.exists_infinite_fiber f_child
    refine ⟨c.1, c.2, ((Set.infinite_coe_iff.mp hc_inf).image Subtype.coe_injective.injOn).mono ?_⟩
    rintro k ⟨⟨k', hk'⟩, hk'eq, rfl⟩
    exact (congrArg Subtype.val hk'eq) ▸ (Classical.choose_spec
      ((htree.mem_sector_ne_iff_existsUnique_child (o := o) (u := v) (v := y k')).mp hk')).1.2
  let s0 : State := ⟨o, (by ext k; simp [htree.isAncestor_root] :
    {k : ℕ | htree.IsAncestor o o (y k)} = Set.univ) ▸ Set.infinite_univ⟩
  let seq : ℕ → State := Nat.rec s0 (fun _ s ↦ ⟨(hstep s).choose, (hstep s).choose_spec.2⟩)
  let x : ℕ → X := fun n ↦ (seq n).1
  have hchild : ∀ n, htree.IsChild o (x n) (x (n + 1)) := fun n ↦ (hstep (seq n)).choose_spec.1
  have hdist_x : ∀ n, G.toSimpleGraph.dist o (x n) = n := fun n ↦ by
    induction n with
    | zero => simp [x, seq, s0]
    | succ n ih => rw [((htree.isChild_iff_adj_and_dist_eq).mp (hchild n)).2, ih]
  have hx_ray : IsInfiniteRay G x :=
    ⟨fun m n hmn ↦ by have := congrArg (G.toSimpleGraph.dist o) hmn; rwa [hdist_x, hdist_x] at this,
      fun n ↦ G.toSimpleGraph_adj.mp (hchild n).adj⟩
  have hx_anc : ∀ m n, m ≤ n → htree.IsAncestor o (x m) (x n) := fun m n hmn ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction d with
    | zero => simpa using htree.isAncestor_refl o (x m)
    | succ d ih =>
      exact htree.isAncestor_trans (ih (Nat.le_add_right m d)) (hchild (m + d)).isAncestor
  have hx_lca : ∀ m n, m ≤ n → lca G htree o (x n) (x m) = x m := fun m n hmn ↦
    (lca_eq_right_iff G htree o (x n) (x m)).mpr (hx_anc m n hmn)
  have hx_pdist : ∀ m n, m < n →
      pathDist G w (x n) (x m) = ∑ k ∈ Finset.Ico m n, w (x k) (x (k + 1)) := by
    intro m n hmn; rw [pathDist_comm G w hw_symm]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn.le; clear hmn
    induction d with
    | zero => simp [pathDist_self G w hw_nonneg]
    | succ d ih =>
      have hl1 := (lca_comm G htree o _ _).trans (hx_lca m (m + d) (Nat.le_add_right m d))
      have hl2 := (lca_comm G htree o _ _).trans (hx_lca (m + d) (m + (d + 1)) (Nat.le_succ _))
      have hedge : pathDist G w (x (m + d)) (x (m + (d + 1))) =
          w (x (m + d)) (x (m + (d + 1))) := by
        rw [pathDist_eq_walkLength_uniquePath G htree w hw_nonneg]
        have hadj : G.toSimpleGraph.Adj (x (m + d)) (x (m + (d + 1))) :=
          G.toSimpleGraph_adj.mpr (hchild (m + d)).adj
        rw [← htree.uniquePath_eq_of_isPath (by simp [hadj.ne] :
          (SimpleGraph.Walk.cons hadj .nil).IsPath)]; simp
      rw [pathDist_add_of_lca_eq G htree o w hw_nonneg hl1 hl2, ih, hedge, ← Nat.add_assoc,
        Finset.sum_Ico_succ_top (Nat.le_add_right m d)]
  have hx_tendsto : Tendsto (fun n ↦ (x n : Completion X)) atTop (𝓝 z) := by
    rw [Metric.tendsto_atTop]
    intro ε hε; obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hy_tendsto (ε / 3) (by positivity)
    refine ⟨G.toSimpleGraph.dist o (y K) + 1, fun n hn ↦ ?_⟩
    obtain ⟨k, hanc_nk, hk_not⟩ := Set.not_subset.mp fun hsub ↦
      (seq n).2 ((Finset.finite_toSet (Finset.range K)).subset hsub)
    have hk_ge : K ≤ k := by simpa using hk_not
    have hanc_nk' : htree.IsAncestor o (x n) (y k) := hanc_nk
    let u := lca G htree o (y K) (y k)
    have hanc_uK := lca_isAncestor_left G htree o (y K) (y k)
    have hanc_uk := lca_isAncestor_right G htree o (y K) (y k)
    have hnot_anc_nu : ¬ htree.IsAncestor o (x n) u := fun hnu ↦ by
      have hle : G.toSimpleGraph.dist o (x n) ≤ G.toSimpleGraph.dist o (y K) := by
        simpa [SimpleGraph.vertexLength_def] using
          htree.vertexLength_le_of_isAncestor (htree.isAncestor_trans hnu hanc_uK)
      rw [hdist_x n] at hle; omega
    have hanc_un : htree.IsAncestor o u (x n) :=
      (isAncestor_iff_dist_le_of_isAncestor G htree o hanc_uk hanc_nk').mpr (by
        by_contra! hlt; exact hnot_anc_nu
          ((isAncestor_iff_dist_le_of_isAncestor G htree o hanc_nk' hanc_uk).mpr hlt.le))
    have hadd_uk := pathDist_add_of_lca_eq G htree o w hw_nonneg
      ((lca_eq_left_iff G htree o u (x n)).mpr hanc_un)
      ((lca_eq_left_iff G htree o (x n) (y k)).mpr hanc_nk')
    have hle_Kx : pathDist G w (y K) (x n) ≤ pathDist G w (y K) (y k) := by
      have hle_ux : pathDist G w u (x n) ≤ pathDist G w u (y k) := by
        linarith [pathDist_nonneg G w hw_nonneg (x n) (y k)]
      calc pathDist G w (y K) (x n) ≤ pathDist G w (y K) u + pathDist G w u (x n) :=
            pathDist_triangle G htree.connected w hw_nonneg (y K) u (x n)
        _ ≤ pathDist G w (y K) u + pathDist G w u (y k) := by linarith
        _ = pathDist G w (y K) (y k) := (pathDist_eq_add_lca G htree o w hw_nonneg (y K) (y k)).symm
    have hdist_Kk : pathDist G w (y K) (y k) < 2 * (ε / 3) := by
      have h1 : pathDist G w (y K) (y k) = dist (y K : Completion X) (y k : Completion X) := by
        rw [Completion.dist_eq,
          pathMetricSpace_dist G htree.connected hlf w hw_nonneg hw_symm hw_pos]
      have h2 := dist_triangle (y K : Completion X) z (y k : Completion X)
      rw [dist_comm z (y k : Completion X)] at h2; linarith [hK K le_rfl, hK k hk_ge]
    have h1 : dist (x n : Completion X) (y K : Completion X) = pathDist G w (y K) (x n) := by
      rw [Completion.dist_eq, dist_comm (x n) (y K),
        pathMetricSpace_dist G htree.connected hlf w hw_nonneg hw_symm hw_pos]
    have h2 := dist_triangle (x n : Completion X) (y K : Completion X) z; linarith [hK K le_rfl]
  exact ⟨x, rfl, hx_ray, hx_tendsto, hx_lca, hx_pdist⟩

private def natRayWeightedGraph : WeightedGraph ℕ where
  b m n := if m + 1 = n ∨ n + 1 = m then 1 else 0
  b_nonneg _ _ := by split_ifs <;> norm_num
  b_symm m n := by simp [or_comm]
  b_diag m := by simp
  summable_b m := summable_of_ne_finset_zero (s := Finset.range (m + 2)) fun k hk ↦ by
    simp only [Finset.mem_range, not_lt] at hk; split_ifs with h <;> [omega; rfl]

private lemma natRayWeightedGraph_toSimpleGraph :
    natRayWeightedGraph.toSimpleGraph = SimpleGraph.natRayGraph := by
  ext m n; rw [natRayWeightedGraph.toSimpleGraph_adj, natRayWeightedGraph.adj_def,
    SimpleGraph.natRayGraph_adj]; dsimp [natRayWeightedGraph]; split_ifs with h <;> simp [h]

private lemma natRayWeightedGraph_weightedDist_eq (w₁ w₂ : ℕ → ℕ → ℝ) (hw : w₁ = w₂) (m n : ℕ) :
    natRayWeightedGraph.toSimpleGraph.weightedDist w₁ m n =
      SimpleGraph.natRayGraph.weightedDist w₂ m n := by
  subst hw; rw [natRayWeightedGraph_toSimpleGraph]

private lemma natRayWeightedGraph_isTree : natRayWeightedGraph.IsTree := by
  have hhasse : SimpleGraph.natRayGraph = SimpleGraph.hasse ℕ := by
    ext m n; simp [SimpleGraph.natRayGraph_adj, SimpleGraph.hasse_adj, Order.covBy_iff_add_one_eq]
  change natRayWeightedGraph.toSimpleGraph.IsTree; rw [natRayWeightedGraph_toSimpleGraph, hhasse]
  exact ⟨⟨SimpleGraph.preconnected_hasse_of_succOrder ℕ⟩,
    SimpleGraph.isAcyclic_hasse_of_linearOrder ℕ⟩

/-- Completeness of any metric space is equivalent to emptiness of its Cauchy boundary. -/
theorem completeSpace_iff_cauchyBoundary_empty (X : Type*) [MetricSpace X] :
    CompleteSpace X ↔ cauchyBoundary X = ∅ := by
  constructor
  · intro _
    have hclosed := (Completion.isUniformInducing_coe X).isComplete_range.isClosed
    have hclosure := (Completion.denseRange_coe (α := X)).closure_eq
    rw [hclosed.closure_eq] at hclosure; rw [cauchyBoundary_def, hclosure, Set.compl_univ]
  · intro hempty
    have hrange : Set.range ((↑) : X → Completion X) = Set.univ := by
      rw [cauchyBoundary_def, Set.compl_empty_iff] at hempty; exact hempty
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    obtain ⟨z, hz⟩ := CompleteSpace.complete
      ((Completion.uniformContinuous_coe X).comp_cauchySeq hu)
    obtain ⟨x, rfl⟩ := hrange ▸ Set.mem_univ z
    refine ⟨x, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz ε hε
    exact ⟨N, fun n hn ↦ by simpa [Completion.dist_eq] using hN n hn⟩

private lemma completeSpace_pathMetric_iff_weightedMetric (G : WeightedGraph X)
    (hconn : G.IsConnected) (hlf : G.IsLocallyFinite) (w : X → X → ℝ)
    (hw_nonneg : ∀ x y, 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x)
    (hw_pos : ∀ x y, G.Adj x y → 0 < w x y) (hconn' : G.toSimpleGraph.Connected)
    (hlf_sg : G.toSimpleGraph.LocallyFinite) :
    let _ : MetricSpace X := (pathMetricSpace G hconn hlf w hw_nonneg hw_symm hw_pos);
    let _ : G.toSimpleGraph.LocallyFinite := hlf_sg;
    let hw_edge : G.toSimpleGraph.IsPosEdgeWeight w :=
      ((SimpleGraph.isPosEdgeWeight_iff _ _).mpr ⟨fun x y h ↦ hw_pos x y h, hw_symm⟩);
    CompleteSpace X ↔ CompleteSpace (G.toSimpleGraph.WeightedMetric w hconn' hw_edge) := by
  let _ : MetricSpace X := pathMetricSpace G hconn hlf w hw_nonneg hw_symm hw_pos
  let _ : G.toSimpleGraph.LocallyFinite := hlf_sg
  let hw_edge : G.toSimpleGraph.IsPosEdgeWeight w :=
    (SimpleGraph.isPosEdgeWeight_iff _ _).mpr ⟨fun x y h ↦ hw_pos x y h, hw_symm⟩
  have hdeq : ∀ a b : X, dist (G.toSimpleGraph.toWeightedMetric w hconn' hw_edge a)
      (G.toSimpleGraph.toWeightedMetric w hconn' hw_edge b) = dist a b := fun a b ↦ by
    rw [SimpleGraph.dist_toWeightedMetric, ← pathDist_eq_weightedDist,
      ← pathMetricSpace_dist G hconn hlf w hw_nonneg hw_symm hw_pos]
  constructor
  · intro hcomp; refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    have hu' : CauchySeq fun n ↦ (u n).val := by
      rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
      exact ⟨N, fun m hm n hn ↦ by simpa [← hdeq, SimpleGraph.WeightedMetric.dist_eq,
        SimpleGraph.dist_toWeightedMetric] using hN m hm n hn⟩
    obtain ⟨v, hv⟩ := hcomp.complete hu'
    refine ⟨G.toSimpleGraph.toWeightedMetric w hconn' hw_edge v,
      Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv ε hε
    exact ⟨N, fun n hn ↦ by simpa [← hdeq, SimpleGraph.WeightedMetric.dist_eq,
      SimpleGraph.dist_toWeightedMetric, SimpleGraph.toWeightedMetric_val] using hN n hn⟩
  · intro hcomp; refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    have hu' : CauchySeq fun n ↦ G.toSimpleGraph.toWeightedMetric w hconn' hw_edge (u n) := by
      rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
      exact ⟨N, fun m hm n hn ↦ by rw [hdeq]; exact hN m hm n hn⟩
    obtain ⟨v, hv⟩ := hcomp.complete hu'
    refine ⟨v.val, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv ε hε
    exact ⟨N, fun n hn ↦ by simpa [← hdeq, SimpleGraph.WeightedMetric.dist_eq,
      SimpleGraph.dist_toWeightedMetric, SimpleGraph.toWeightedMetric_val] using hN n hn⟩

/-- Erratum counterexample: on `SimpleGraph.natRayGraph` (`SimpleGraph.hasse ℕ`) with geometric
weights `w m n = 2⁻¹ ^ min m n`, the Cauchy boundary is nonempty, yet no infinite injective ray
satisfies the reversed monotonicity condition `x n ∧ x m = x m` for `n ≤ m`. -/
theorem exists_hasse_nat_not_monotone_paths_reverse :
    ∃ (G : WeightedGraph ℕ) (htree : G.IsTree) (o : ℕ) (w : ℕ → ℕ → ℝ)
      (hw_nonneg : ∀ x y, 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x)
      (hw_pos : ∀ x y, G.Adj x y → 0 < w x y) (hb : ∀ x y, G.b x y = 0 ∨ G.b x y = 1),
      let _ : MetricSpace ℕ := pathMetricSpace G htree.connected
        (isLocallyFinite_of_b_zero_one G hb) w hw_nonneg hw_symm hw_pos
      (cauchyBoundary ℕ).Nonempty ∧
      ¬ ∃ x : ℕ → ℕ, IsInfiniteRay G x ∧ ∀ n m, n ≤ m → lca G htree o (x n) (x m) = x m := by
  let G := natRayWeightedGraph; let htree : G.IsTree := natRayWeightedGraph_isTree
  let hb : ∀ x y, G.b x y = 0 ∨ G.b x y = 1 := fun x y ↦ by
    dsimp [G, natRayWeightedGraph]; split_ifs <;> simp
  let hlf := isLocallyFinite_of_b_zero_one G hb; let w : ℕ → ℕ → ℝ := fun m n ↦ (2 ^ min m n)⁻¹
  have hw_nonneg : ∀ x y, 0 ≤ w x y := fun _ _ ↦ by positivity
  have hw_symm : ∀ x y, w x y = w y x := fun _ _ ↦ by simp [w, min_comm]
  have hw_pos : ∀ x y, G.Adj x y → 0 < w x y := fun _ _ _ ↦ by positivity
  refine ⟨G, htree, 0, w, hw_nonneg, hw_symm, hw_pos, hb, ?_, ?_⟩
  · let _ : MetricSpace ℕ := pathMetricSpace G htree.connected hlf w hw_nonneg hw_symm hw_pos
    let hconn' : G.toSimpleGraph.Connected := htree.connected
    let _ : G.toSimpleGraph.LocallyFinite := fun x ↦ (hlf x).fintype
    have hiff := completeSpace_pathMetric_iff_weightedMetric G htree.connected hlf w
      hw_nonneg hw_symm hw_pos hconn' (fun x ↦ (hlf x).fintype)
    dsimp only at hiff; rw [Set.nonempty_iff_ne_empty, Ne, ← completeSpace_iff_cauchyBoundary_empty,
      hiff]
    intro hcomp
    let hw_edge : G.toSimpleGraph.IsPosEdgeWeight w :=
      (SimpleGraph.isPosEdgeWeight_iff _ _).mpr ⟨fun x y h ↦ hw_pos x y h, hw_symm⟩
    have hw_eq : w = fun m n : ℕ ↦ (1 / 2 : ℝ) ^ min m n := by ext m n; simp [w]
    apply SimpleGraph.not_completeSpace_weightedMetric_natRayGraph_geom
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    have hu' : CauchySeq fun n ↦ G.toSimpleGraph.toWeightedMetric w hconn' hw_edge (u n).val := by
      rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
      exact ⟨N, fun m hm n hn ↦ by
        have h := hN m hm n hn
        rw [SimpleGraph.WeightedMetric.dist_eq, ← natRayWeightedGraph_weightedDist_eq w _ hw_eq]
          at h; simpa [SimpleGraph.dist_toWeightedMetric] using h⟩
    obtain ⟨v, hv⟩ := hcomp.complete hu'
    refine ⟨SimpleGraph.natRayGraph.toWeightedMetric _ SimpleGraph.natRayGraph_connected
      SimpleGraph.isPosEdgeWeight_natRayGraph_geom v.val, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv ε hε
    exact ⟨N, fun n hn ↦ by
      have h := hN n hn; rw [SimpleGraph.WeightedMetric.dist_eq, SimpleGraph.toWeightedMetric_val,
        natRayWeightedGraph_weightedDist_eq w _ hw_eq] at h
      simpa [SimpleGraph.WeightedMetric.dist_eq, SimpleGraph.toWeightedMetric_val] using h⟩
  · rintro ⟨x, hx_ray, hx_mono⟩
    have hsub : Set.range x ⊆ {z : ℕ | z ∈ (htree.uniquePath 0 (x 0)).support} := by
      rintro _ ⟨m, rfl⟩; exact (htree.isAncestor_def 0 (x m) (x 0)).mp
        ((hx_mono 0 m (Nat.zero_le m)) ▸ lca_isAncestor_left G htree 0 (x 0) (x m))
    exact (Set.infinite_range_of_injective hx_ray.1)
      ((htree.uniquePath 0 (x 0)).support.finite_toSet.subset hsub)

/-- Equivalence of empty Cauchy boundary, infinite length of all infinite paths, and finiteness
of all open balls for path metrics on locally finite connected graphs. -/
theorem cauchyBoundary_empty_tfae (G : WeightedGraph X) (hconn : G.IsConnected)
    (hlf : G.IsLocallyFinite) (w : X → X → ℝ) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y) :
    let _ : MetricSpace X := pathMetricSpace G hconn hlf w hw_nonneg hw_symm hw_pos
    List.TFAE [cauchyBoundary X = ∅,
      ∀ γ : ℕ → X, IsInfinitePath G γ → rayLengthENN w γ = ⊤,
      ∀ (x : X) (r : ℝ), (Metric.ball x r).Finite] := by
  let _ : MetricSpace X := pathMetricSpace G hconn hlf w hw_nonneg hw_symm hw_pos
  let hconn' : G.toSimpleGraph.Connected := hconn
  let _ : G.toSimpleGraph.LocallyFinite := fun x ↦ (hlf x).fintype
  let hw_edge : G.toSimpleGraph.IsPosEdgeWeight w :=
    (SimpleGraph.isPosEdgeWeight_iff _ _).mpr ⟨fun x y h ↦ hw_pos x y h, hw_symm⟩
  have hdisc := discreteTopology_of_pathMetricSpace G hconn hlf w hw_nonneg hw_symm hw_pos
  have htfae_wm := SimpleGraph.completeSpace_weightedMetric_tfae hconn' hw_edge
  tfae_have 1 → 2 := fun hempty γ hγ ↦ by
    have hcomp := (completeSpace_iff_cauchyBoundary_empty X).mpr hempty
    rw [rayLengthENN_eq_top_iff_not_summable hw_nonneg]; intro hsum
    have hcauchy : CauchySeq γ := cauchySeq_of_dist_le_of_summable (fun n ↦ w (γ n) (γ (n + 1)))
      (fun n ↦ (pathMetricSpace_dist G hconn hlf w hw_nonneg hw_symm hw_pos _ _).symm ▸
        pathDist_le_weight G w hw_nonneg (hγ n)) hsum
    obtain ⟨z, hz⟩ := hcomp.complete hcauchy
    obtain ⟨N, hN⟩ := by simpa [nhds_discrete] using hz
    have hadj := hγ N; rw [hN N le_rfl, hN (N + 1) (Nat.le_succ N)] at hadj
    exact G.adj_irrefl z hadj
  tfae_have 2 → 3 := fun hinf x r ↦ by
    have hray : ∀ γ : ℕ → X, G.toSimpleGraph.IsInjectiveRay γ →
        ¬ Summable fun n ↦ w (γ n) (γ (n + 1)) := fun γ hγ ↦
      (rayLengthENN_eq_top_iff_not_summable hw_nonneg γ).mp
        (hinf γ ((isInfiniteRay_iff_isInjectiveRay G γ).mpr hγ).isInfinitePath)
    have h42 : (∀ γ : ℕ → X, G.toSimpleGraph.IsInjectiveRay γ →
          ¬ Summable fun n ↦ w (γ n) (γ (n + 1))) ↔
        ∀ (x₀ : X) (R : ℝ), {y : X | G.toSimpleGraph.weightedDist w x₀ y ≤ R}.Finite :=
      htfae_wm.out 4 2
    refine (h42.mp hray x r).subset fun y hy ↦ ?_
    simp only [Metric.mem_ball, Set.mem_ofPred_eq] at hy ⊢
    rw [← pathDist_eq_weightedDist,
      ← pathMetricSpace_dist G hconn hlf w hw_nonneg hw_symm hw_pos, dist_comm]
    exact hy.le
  tfae_have 3 → 1 := fun hball ↦ by
    have hiff := completeSpace_pathMetric_iff_weightedMetric G hconn hlf w
      hw_nonneg hw_symm hw_pos hconn' (fun x ↦ (hlf x).fintype)
    dsimp only at hiff; rw [← completeSpace_iff_cauchyBoundary_empty, hiff]
    have h21 : (∀ (x₀ : X) (R : ℝ), {y : X | G.toSimpleGraph.weightedDist w x₀ y ≤ R}.Finite) ↔
        CompleteSpace (G.toSimpleGraph.WeightedMetric w hconn' hw_edge) := htfae_wm.out 2 1
    refine h21.mp fun x₀ R ↦ (hball x₀ (R + 1)).subset fun y hy ↦ ?_
    simp only [Metric.mem_ball, Set.mem_ofPred_eq] at hy ⊢
    rw [dist_comm, pathMetricSpace_dist G hconn hlf w hw_nonneg hw_symm hw_pos,
      pathDist_eq_weightedDist]; linarith
  tfae_finish

lemma cauchyBoundary_empty_iff_forall_infinitePath (G : WeightedGraph X) (hconn : G.IsConnected)
    (hlf : G.IsLocallyFinite) (w : X → X → ℝ) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y) :
    let _ : MetricSpace X := pathMetricSpace G hconn hlf w hw_nonneg hw_symm hw_pos
    cauchyBoundary X = ∅ ↔ ∀ γ : ℕ → X, IsInfinitePath G γ → rayLengthENN w γ = ⊤ :=
  (cauchyBoundary_empty_tfae G hconn hlf w hw_nonneg hw_symm hw_pos).out 1 2

lemma cauchyBoundary_empty_iff_forall_ball_finite (G : WeightedGraph X) (hconn : G.IsConnected)
    (hlf : G.IsLocallyFinite) (w : X → X → ℝ) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y) :
    let _ : MetricSpace X := pathMetricSpace G hconn hlf w hw_nonneg hw_symm hw_pos
    cauchyBoundary X = ∅ ↔ ∀ (x : X) (r : ℝ), (Metric.ball x r).Finite :=
  (cauchyBoundary_empty_tfae G hconn hlf w hw_nonneg hw_symm hw_pos).out 1 3

lemma cauchyBoundary_empty_iff_forall_closedBall_finite (G : WeightedGraph X)
    (hconn : G.IsConnected) (hlf : G.IsLocallyFinite) (w : X → X → ℝ)
    (hw_nonneg : ∀ x y, 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x)
    (hw_pos : ∀ x y, G.Adj x y → 0 < w x y) :
    let _ : MetricSpace X := pathMetricSpace G hconn hlf w hw_nonneg hw_symm hw_pos
    cauchyBoundary X = ∅ ↔ ∀ (x : X) (r : ℝ), (Metric.closedBall x r).Finite := by
  let _ : MetricSpace X := pathMetricSpace G hconn hlf w hw_nonneg hw_symm hw_pos
  change cauchyBoundary X = ∅ ↔ ∀ (x : X) (r : ℝ), (Metric.closedBall x r).Finite
  have hiff := cauchyBoundary_empty_iff_forall_ball_finite G hconn hlf w hw_nonneg hw_symm hw_pos
  dsimp only at hiff; rw [hiff]
  exact ⟨fun h x r ↦ (h x (r + 1)).subset fun _ hy ↦
      (Metric.mem_closedBall.mp hy).trans_lt (lt_add_one r),
    fun h x r ↦ (h x r).subset Metric.ball_subset_closedBall⟩

lemma cauchyBoundary_empty_iff_forall_infiniteRay (G : WeightedGraph X) (hconn : G.IsConnected)
    (hlf : G.IsLocallyFinite) (w : X → X → ℝ) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y) :
    let _ : MetricSpace X := pathMetricSpace G hconn hlf w hw_nonneg hw_symm hw_pos
    cauchyBoundary X = ∅ ↔ ∀ γ : ℕ → X, IsInfiniteRay G γ → rayLengthENN w γ = ⊤ := by
  let _ : MetricSpace X := pathMetricSpace G hconn hlf w hw_nonneg hw_symm hw_pos
  let hconn' : G.toSimpleGraph.Connected := hconn
  let _ : G.toSimpleGraph.LocallyFinite := fun x ↦ (hlf x).fintype
  have hiff := completeSpace_pathMetric_iff_weightedMetric G hconn hlf w
    hw_nonneg hw_symm hw_pos hconn' (fun x ↦ (hlf x).fintype)
  dsimp only at hiff
  change cauchyBoundary X = ∅ ↔ ∀ γ : ℕ → X, IsInfiniteRay G γ → rayLengthENN w γ = ⊤
  rw [← completeSpace_iff_cauchyBoundary_empty, hiff,
    SimpleGraph.completeSpace_weightedMetric_iff_forall_ray_not_summable (hG := hconn')]
  exact ⟨fun h γ hγ ↦ (rayLengthENN_eq_top_iff_not_summable hw_nonneg γ).mpr
      (h γ ((isInfiniteRay_iff_isInjectiveRay G γ).mp hγ)),
    fun h γ hγ ↦ (rayLengthENN_eq_top_iff_not_summable hw_nonneg γ).mp
      (h γ ((isInfiniteRay_iff_isInjectiveRay G γ).mpr hγ))⟩

private lemma infEDist_le_rayLengthENN_of_isInfinitePath (G : WeightedGraph X)
    (hconn : G.IsConnected) (hlf : G.IsLocallyFinite) (w : X → X → ℝ)
    (hw_nonneg : ∀ x y, 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x)
    (hw_pos : ∀ x y, G.Adj x y → 0 < w x y) {x : X} {γ : ℕ → X}
    (hγ : IsInfinitePath G γ) (hγ0 : γ 0 = x) :
    let _ : MetricSpace X := pathMetricSpace G hconn hlf w hw_nonneg hw_symm hw_pos
    Metric.infEDist (x : Completion X) (cauchyBoundary X) ≤ rayLengthENN w γ := by
  let _ : MetricSpace X := pathMetricSpace G hconn hlf w hw_nonneg hw_symm hw_pos
  have hdisc := discreteTopology_of_pathMetricSpace G hconn hlf w hw_nonneg hw_symm hw_pos
  by_cases htop : rayLengthENN w γ = ⊤
  · exact htop ▸ le_top
  have hsum := (rayLengthENN_lt_top_iff_summable hw_nonneg γ).mp (lt_top_iff_ne_top.mpr htop)
  have hcauchy : CauchySeq γ := cauchySeq_of_dist_le_of_summable (fun n ↦ w (γ n) (γ (n + 1)))
    (fun n ↦ (pathMetricSpace_dist G hconn hlf w hw_nonneg hw_symm hw_pos _ _).symm ▸
      pathDist_le_weight G w hw_nonneg (hγ n)) hsum
  obtain ⟨y, hy_tend⟩ := CompleteSpace.complete
    ((Completion.uniformContinuous_coe X).comp_cauchySeq hcauchy)
  have hy_mem : y ∈ cauchyBoundary X := fun ⟨v, hv⟩ ↦ by
    have hv_tend : Tendsto γ atTop (𝓝 v) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy_tend ε hε
      exact ⟨N, fun n hn ↦ by simpa [← hv, Completion.dist_eq] using hN n hn⟩
    obtain ⟨N, hN⟩ := by simpa [nhds_discrete] using hv_tend
    have hadj := hγ N
    rw [hN N le_rfl, hN (N + 1) (Nat.le_succ N)] at hadj; exact G.adj_irrefl v hadj
  have hdist_le_n : ∀ n : ℕ,
      dist (x : Completion X) (γ n : Completion X) ≤ ∑' k, w (γ k) (γ (k + 1)) := fun n ↦ by
    obtain ⟨p, hp⟩ := pathWalk_of_infinitePath w hγ 0 n
    have hp_le := pathDist_le_walkLength G w hw_nonneg p
    rw [hp, zero_add, Nat.Ico_zero_eq_range, hγ0] at hp_le
    rw [Completion.dist_eq, pathMetricSpace_dist G hconn hlf w hw_nonneg hw_symm hw_pos]
    exact hp_le.trans (hsum.sum_le_tsum (Finset.range n) fun k _ ↦ hw_nonneg _ _)
  have hdist_y := le_of_tendsto ((continuous_const.dist continuous_id).tendsto _ |>.comp hy_tend)
    (Eventually.of_forall hdist_le_n)
  have hed_y : edist (x : Completion X) y ≤ rayLengthENN w γ := by
    rw [edist_dist, rayLengthENN_def, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hw_nonneg _ _) hsum]
    exact ENNReal.ofReal_le_ofReal hdist_y
  exact (Metric.infEDist_le_edist_of_mem hy_mem).trans hed_y

private lemma exists_rayLengthENN_le_edist (G : WeightedGraph X) (htree : G.IsTree)
    (hb : ∀ x y, G.b x y = 0 ∨ G.b x y = 1) (w : X → X → ℝ) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y) (x : X) :
    let hlf := isLocallyFinite_of_b_zero_one G hb;
    let _ : MetricSpace X := pathMetricSpace G htree.connected hlf w hw_nonneg hw_symm hw_pos;
    ∀ y ∈ cauchyBoundary X, ∃ γ : ℕ → X,
      IsInfiniteRay G γ ∧ γ 0 = x ∧ rayLengthENN w γ ≤ edist (x : Completion X) y := by
  intro hlf _ y hy
  obtain ⟨γ, hγ0, hγ_ray, hγ_tend, _, hγ_dist⟩ :=
    exists_infiniteRay_tendsto_cauchyBoundary G htree hb x w hw_nonneg hw_symm hw_pos y hy
  have hed_eq : ∀ n : ℕ, edist (x : Completion X) (γ n : Completion X) =
      ∑ k ∈ Finset.range n, ENNReal.ofReal (w (γ k) (γ (k + 1))) := fun n ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hw_nonneg _ _), edist_dist,
      Completion.dist_eq, pathMetricSpace_dist G htree.connected hlf w hw_nonneg hw_symm hw_pos]
    cases n with
    | zero => simp [hγ0, pathDist_self G w hw_nonneg]
    | succ n => rw [pathDist_comm G w hw_symm, ← hγ0, hγ_dist 0 (n + 1) (Nat.zero_lt_succ n),
        Nat.Ico_zero_eq_range]
  have hed_tend : Tendsto (fun m ↦ edist (x : Completion X) (γ m : Completion X))
      atTop (𝓝 (edist (x : Completion X) y)) :=
    ((continuous_const.edist continuous_id).tendsto _).comp hγ_tend
  have hmono : Monotone fun m ↦ edist (x : Completion X) (γ m : Completion X) := fun a b hab ↦ by
    dsimp only; rw [hed_eq a, hed_eq b]; exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  refine ⟨γ, hγ_ray, hγ0, ?_⟩
  rw [rayLengthENN_def, ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun n ↦ hed_eq n ▸ hmono.ge_of_tendsto hed_tend n

/-- Extended distance from `x : X` to the Cauchy boundary of a tree with `b ∈ {0, 1}` equals
the infimum of `L_w(γ)` over all infinite paths starting at `x` (valid both when the boundary
is empty and nonempty). -/
theorem infEDist_cauchyBoundary_eq_iInf_rayLength (G : WeightedGraph X) (htree : G.IsTree)
    (hb : ∀ x y, G.b x y = 0 ∨ G.b x y = 1) (w : X → X → ℝ) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y) (x : X) :
    let _ : MetricSpace X := pathMetricSpace G htree.connected
      (isLocallyFinite_of_b_zero_one G hb) w hw_nonneg hw_symm hw_pos
    Metric.infEDist (x : Completion X) (cauchyBoundary X) =
      ⨅ γ : {γ : ℕ → X // IsInfinitePath G γ ∧ γ 0 = x}, rayLengthENN w γ.1 := by
  let hlf := isLocallyFinite_of_b_zero_one G hb
  let _ : MetricSpace X := pathMetricSpace G htree.connected hlf w hw_nonneg hw_symm hw_pos
  change Metric.infEDist (x : Completion X) (cauchyBoundary X) = _
  by_cases hempty : cauchyBoundary X = ∅
  · have hiff := cauchyBoundary_empty_iff_forall_infinitePath G htree.connected hlf w
      hw_nonneg hw_symm hw_pos
    dsimp only at hiff; rw [hempty, Metric.infEDist_empty]; symm; rw [iInf_eq_top]
    exact fun γ ↦ hiff.mp hempty γ.1 γ.2.1
  · apply le_antisymm
    · exact le_iInf fun γ ↦ infEDist_le_rayLengthENN_of_isInfinitePath G
        htree.connected hlf w hw_nonneg hw_symm hw_pos γ.2.1 γ.2.2
    · refine Metric.le_infEDist.mpr fun y hy ↦ ?_
      obtain ⟨γ, hγ_ray, hγ0, hlen⟩ :=
        exists_rayLengthENN_le_edist G htree hb w hw_nonneg hw_symm hw_pos x y hy
      exact (iInf_le (fun η : {η : ℕ → X // IsInfinitePath G η ∧ η 0 = x} ↦ rayLengthENN w η.1)
        ⟨γ, hγ_ray.isInfinitePath, hγ0⟩).trans hlen

/-- Extended distance from `x : X` to the Cauchy boundary of a tree with `b ∈ {0, 1}` equals
the infimum of `L_w(γ)` over all infinite injective rays starting at `x`. -/
theorem infEDist_cauchyBoundary_eq_iInf_infiniteRay (G : WeightedGraph X) (htree : G.IsTree)
    (hb : ∀ x y, G.b x y = 0 ∨ G.b x y = 1) (w : X → X → ℝ) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y) (x : X) :
    let _ : MetricSpace X := pathMetricSpace G htree.connected
      (isLocallyFinite_of_b_zero_one G hb) w hw_nonneg hw_symm hw_pos
    Metric.infEDist (x : Completion X) (cauchyBoundary X) =
      ⨅ γ : {γ : ℕ → X // IsInfiniteRay G γ ∧ γ 0 = x}, rayLengthENN w γ.1 := by
  let hlf := isLocallyFinite_of_b_zero_one G hb
  let _ : MetricSpace X := pathMetricSpace G htree.connected hlf w hw_nonneg hw_symm hw_pos
  change Metric.infEDist (x : Completion X) (cauchyBoundary X) = _
  have hed := infEDist_cauchyBoundary_eq_iInf_rayLength G htree hb w hw_nonneg hw_symm hw_pos x
  dsimp only at hed; apply le_antisymm
  · rw [hed]; exact le_iInf fun γ ↦ iInf_le
      (fun η : {η : ℕ → X // IsInfinitePath G η ∧ η 0 = x} ↦ rayLengthENN w η.1)
      ⟨γ.1, γ.2.1.isInfinitePath, γ.2.2⟩
  · by_cases hempty : cauchyBoundary X = ∅
    · rw [hempty, Metric.infEDist_empty]; exact le_top
    · refine Metric.le_infEDist.mpr fun y hy ↦ ?_
      obtain ⟨γ, hγ_ray, hγ0, hlen⟩ :=
        exists_rayLengthENN_le_edist G htree hb w hw_nonneg hw_symm hw_pos x y hy
      exact (iInf_le (fun η : {η : ℕ → X // IsInfiniteRay G η ∧ η 0 = x} ↦ rayLengthENN w η.1)
        ⟨γ, hγ_ray, hγ0⟩).trans hlen

private lemma infDist_eq_sInf_of_infEDist_eq (G : WeightedGraph X) (htree : G.IsTree)
    (hb : ∀ x y, G.b x y = 0 ∨ G.b x y = 1) (w : X → X → ℝ) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    (hne : (@cauchyBoundary X (pathMetricSpace G htree.connected
      (isLocallyFinite_of_b_zero_one G hb) w
        hw_nonneg hw_symm hw_pos).toPseudoMetricSpace).Nonempty) (x : X) (P : (ℕ → X) → Prop)
    (hed_eq : let _ : MetricSpace X := (pathMetricSpace G htree.connected
        (isLocallyFinite_of_b_zero_one G hb) w hw_nonneg hw_symm hw_pos);
      Metric.infEDist (x : Completion X) (cauchyBoundary X) =
        ⨅ γ : {γ : ℕ → X // P γ ∧ γ 0 = x}, rayLengthENN w γ.1) :
    let _ : MetricSpace X := pathMetricSpace G htree.connected
      (isLocallyFinite_of_b_zero_one G hb) w hw_nonneg hw_symm hw_pos
    Metric.infDist (x : Completion X) (cauchyBoundary X) =
      sInf {L : ℝ | ∃ γ : ℕ → X, P γ ∧ γ 0 = x ∧
        Summable (fun n ↦ w (γ n) (γ (n + 1))) ∧ (∑' n, w (γ n) (γ (n + 1))) = L} := by
  let _ : MetricSpace X := pathMetricSpace G htree.connected
    (isLocallyFinite_of_b_zero_one G hb) w hw_nonneg hw_symm hw_pos
  dsimp only at hed_eq
  let S : Set ℝ := {L : ℝ | ∃ γ : ℕ → X, P γ ∧ γ 0 = x ∧
    Summable (fun n ↦ w (γ n) (γ (n + 1))) ∧ (∑' n, w (γ n) (γ (n + 1))) = L}
  have hed_ne_top := Metric.infEDist_ne_top hne (x := (x : Completion X))
  have hS_ne : S.Nonempty := by
    obtain ⟨γ, hγ⟩ := iInf_lt_top.mp (hed_eq ▸ lt_top_iff_ne_top.mpr hed_ne_top)
    exact ⟨_, γ.1, γ.2.1, γ.2.2, (rayLengthENN_lt_top_iff_summable hw_nonneg γ.1).mp hγ, rfl⟩
  have hS_bdd : BddBelow S :=
    ⟨0, by rintro _ ⟨γ, _, _, _, rfl⟩; exact tsum_nonneg fun n ↦ hw_nonneg _ _⟩
  have hofReal : ENNReal.ofReal (Metric.infDist (x : Completion X) (cauchyBoundary X)) =
      Metric.infEDist (x : Completion X) (cauchyBoundary X) := ENNReal.ofReal_toReal hed_ne_top
  refine le_antisymm (le_csInf hS_ne fun L ⟨γ, hγ, hγ0, hsum, hL⟩ ↦ ?_) ?_
  · subst hL; rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun n ↦ hw_nonneg _ _), hofReal,
      hed_eq]
    have hsum_eq : ENNReal.ofReal (∑' n, w (γ n) (γ (n + 1))) = rayLengthENN w γ := by
      rw [rayLengthENN_def, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hw_nonneg _ _) hsum]
    exact hsum_eq ▸ iInf_le (fun η : {η : ℕ → X // P η ∧ η 0 = x} ↦ rayLengthENN w η.1)
      ⟨γ, hγ, hγ0⟩
  · rw [← ENNReal.ofReal_le_ofReal_iff Metric.infDist_nonneg, hofReal, hed_eq]
    refine le_iInf fun γ ↦ ?_
    by_cases htop : rayLengthENN w γ.1 = ⊤
    · exact htop ▸ le_top
    · have hsum := (rayLengthENN_lt_top_iff_summable hw_nonneg γ.1).mp (lt_top_iff_ne_top.mpr htop)
      have hsum_eq : ENNReal.ofReal (∑' n, w (γ.1 n) (γ.1 (n + 1))) = rayLengthENN w γ.1 := by
        rw [rayLengthENN_def, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hw_nonneg _ _) hsum]
      exact hsum_eq ▸ ENNReal.ofReal_le_ofReal (csInf_le hS_bdd ⟨γ.1, γ.2.1, γ.2.2, hsum, rfl⟩)

/-- Real-valued distance from `x : X` to a nonempty Cauchy boundary of a tree with `b ∈ {0, 1}`
equals the infimum of finite sums `∑' n, w (γ n) (γ (n + 1))` over summable infinite paths
starting at `x`. -/
theorem infDist_cauchyBoundary_eq_iInf (G : WeightedGraph X) (htree : G.IsTree)
    (hb : ∀ x y, G.b x y = 0 ∨ G.b x y = 1) (w : X → X → ℝ) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    (hne : (@cauchyBoundary X (pathMetricSpace G htree.connected
      (isLocallyFinite_of_b_zero_one G hb) w
        hw_nonneg hw_symm hw_pos).toPseudoMetricSpace).Nonempty) (x : X) :
    let _ : MetricSpace X := pathMetricSpace G htree.connected
      (isLocallyFinite_of_b_zero_one G hb) w hw_nonneg hw_symm hw_pos
    Metric.infDist (x : Completion X) (cauchyBoundary X) =
      sInf {L : ℝ | ∃ γ : ℕ → X, IsInfinitePath G γ ∧ γ 0 = x ∧
        Summable (fun n ↦ w (γ n) (γ (n + 1))) ∧ (∑' n, w (γ n) (γ (n + 1))) = L} :=
  infDist_eq_sInf_of_infEDist_eq G htree hb w hw_nonneg hw_symm hw_pos hne x (IsInfinitePath G)
    (infEDist_cauchyBoundary_eq_iInf_rayLength G htree hb w hw_nonneg hw_symm hw_pos x)

/-- Real-valued distance from `x : X` to a nonempty Cauchy boundary of a tree with `b ∈ {0, 1}`
equals the infimum of finite sums `∑' n, w (γ n) (γ (n + 1))` over summable infinite injective
rays starting at `x`. -/
theorem infDist_cauchyBoundary_eq_iInf_infiniteRay (G : WeightedGraph X) (htree : G.IsTree)
    (hb : ∀ x y, G.b x y = 0 ∨ G.b x y = 1) (w : X → X → ℝ) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    (hne : (@cauchyBoundary X (pathMetricSpace G htree.connected
      (isLocallyFinite_of_b_zero_one G hb) w
        hw_nonneg hw_symm hw_pos).toPseudoMetricSpace).Nonempty) (x : X) :
    let _ : MetricSpace X := pathMetricSpace G htree.connected
      (isLocallyFinite_of_b_zero_one G hb) w hw_nonneg hw_symm hw_pos
    Metric.infDist (x : Completion X) (cauchyBoundary X) =
      sInf {L : ℝ | ∃ γ : ℕ → X, IsInfiniteRay G γ ∧ γ 0 = x ∧
        Summable (fun n ↦ w (γ n) (γ (n + 1))) ∧ (∑' n, w (γ n) (γ (n + 1))) = L} :=
  infDist_eq_sInf_of_infEDist_eq G htree hb w hw_nonneg hw_symm hw_pos hne x (IsInfiniteRay G)
    (infEDist_cauchyBoundary_eq_iInf_infiniteRay G htree hb w hw_nonneg hw_symm hw_pos x)

end TreeBoundaries

end Papers.arxiv_2303_07092
