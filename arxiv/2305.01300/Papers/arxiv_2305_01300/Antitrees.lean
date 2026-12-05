module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Adriani, Alberto G. Setti, "The
   L^1-Liouville property on graphs", arXiv:2305.01300, https://arxiv.org/abs/2305.01300, DOI:
   https://doi.org/10.1007/s00041-023-10025-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01300.ModelGraphs

import Mathlib.Analysis.PSeries
import Mathlib.Combinatorics.SimpleGraph.Ends.Properties

/-!
# Antitrees, One-Endedness, and the Conformal Antitree Counterexample

This module formalizes the antitree theory and Example 3.9 of Section 3.1 of
Adriani–Setti (`arXiv:2305.01300v1`): sphere/ball cardinalities and curvatures on antitrees,
every connected locally finite antitree being a model graph, existence of geodesic rays,
one-endedness (both via unique infinite complement component and via `SimpleGraph.end`), the
explicit stochastically incomplete cubic antitree with $|S_r| = (r + 1)^3$, and the conformal
measure perturbation along a geodesic ray producing a one-ended, stochastically incomplete,
$L^1$-Liouville graph. All results are proved under standard Lean axioms.

## Main declarations

- **Antitree geometry and one-endedness**:
  - `Papers.arxiv_2305_01300.IsAntitree.sphereMeasure_eq_ncard`
  - `Papers.arxiv_2305_01300.IsAntitree.ballMeasure_eq_ncard`
  - `Papers.arxiv_2305_01300.IsAntitree.outerCurvature_eq_ncard`
  - `Papers.arxiv_2305_01300.IsAntitree.innerCurvature_eq_ncard_succ`
  - `Papers.arxiv_2305_01300.IsAntitree.sphereBoundaryFlux_eq_ncard_mul`
  - `Papers.arxiv_2305_01300.IsAntitree.isModelGraph`
  - `Papers.arxiv_2305_01300.IsAntitree.exists_geodesic_ray`
  - `Papers.arxiv_2305_01300.IsAntitree.existsUnique_infinite_componentCompl`
  - `Papers.arxiv_2305_01300.IsAntitree.existsUnique_end`
- **Concrete cubic antitree**:
  - `Papers.arxiv_2305_01300.CubicAntitreeVert`
  - `Papers.arxiv_2305_01300.cubicAntitreeRoot`
  - `Papers.arxiv_2305_01300.cubicAntitreeWeight`
  - `Papers.arxiv_2305_01300.isLocallyFiniteWeight_cubicAntitree`
  - `Papers.arxiv_2305_01300.isGraphWeight_cubicAntitree`
  - `Papers.arxiv_2305_01300.connected_cubicAntitree`
  - `Papers.arxiv_2305_01300.graphSphere_cubicAntitree`
  - `Papers.arxiv_2305_01300.isAntitree_cubicAntitree`
  - `Papers.arxiv_2305_01300.hasNoSphereEdges_cubicAntitree`
  - `Papers.arxiv_2305_01300.summable_cubicAntitree_ballMeasure_div_flux`
  - `Papers.arxiv_2305_01300.not_isStochasticallyComplete_cubicAntitree`
- **One-ended conformal antitree counterexample (Example 3.9)**:
  - `Papers.arxiv_2305_01300.example39Lambda`
  - `Papers.arxiv_2305_01300.example39Measure`
  - `Papers.arxiv_2305_01300.example39Measure_pos`
  - `Papers.arxiv_2305_01300.greenKernel_example39Measure`
  - `Papers.arxiv_2305_01300.isL1Liouville_of_antitree_conformal`
  - `Papers.arxiv_2305_01300.example39_isL1Liouville`
  - `Papers.arxiv_2305_01300.not_isStochasticallyComplete_of_antitree_conformal`
  - `Papers.arxiv_2305_01300.example39_not_isStochasticallyComplete`
  - `example39_not_isStochasticallyComplete_and_isL1Liouville`
  - `example39_not_isStochasticallyComplete_and_isL1Liouville_and_oneEnded`
  - `exists_not_isStochasticallyComplete_and_isL1Liouville_oneEnded`

## Source correspondence

Corresponds to Subsection 3.1 (antitrees, Remark on spherical connections, and Example 3.9) of
A. Adriani and A. G. Setti, *The $L^1$-Liouville property on graphs*,
`arXiv:2305.01300v1`.
-/

public section

namespace Papers.arxiv_2305_01300

open Filter WeightedGraph
open scoped ENNReal

/-! ### Antitree Geometry and One-Endedness -/

section AntitreeProperties

variable {X : Type*} {b : X → X → ℝ}

/-- On a connected locally finite antitree, $m(S_r(x_0)) = |S_r(x_0)|$. -/
theorem IsAntitree.sphereMeasure_eq_ncard {hb : IsGraphWeight b} {m : X → ℝ} {x₀ : X}
    (hant : IsAntitree b hb m x₀) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) (r : ℕ) :
    sphereMeasure b hb m x₀ r = ((graphSphere b hb x₀ r).ncard : ℝ) := by
  have hm1 := ((isAntitree_iff b hb m x₀).mp hant).1
  have hS := finite_graphSphere hb hfin hconn x₀ r
  rw [sphereMeasure_eq_sum hb m x₀ r hS, Set.ncard_eq_toFinset_card _ hS]
  simp [hm1]

/-- On a connected locally finite antitree, $m(B_r(x_0)) = |B_r(x_0)|$. -/
theorem IsAntitree.ballMeasure_eq_ncard {hb : IsGraphWeight b} {m : X → ℝ} {x₀ : X}
    (hant : IsAntitree b hb m x₀) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) (r : ℕ) :
    ballMeasure b hb m x₀ r = ((graphBall b hb x₀ r).ncard : ℝ) := by
  have hm1 := ((isAntitree_iff b hb m x₀).mp hant).1
  have hB := finite_graphBall hb hfin hconn x₀ r
  rw [ballMeasure_eq_sum hb m x₀ r hB, Set.ncard_eq_toFinset_card _ hB]
  simp [hm1]

/-- On a connected locally finite antitree, $k_+(x) = |S_{r+1}(x_0)|$ for $x \in S_r(x_0)$. -/
theorem IsAntitree.outerCurvature_eq_ncard {hb : IsGraphWeight b} {m : X → ℝ} {x₀ : X}
    (hant : IsAntitree b hb m x₀) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {r : ℕ} {x : X}
    (hx : x ∈ graphSphere b hb x₀ r) :
    outerCurvature b hb m x₀ x = ((graphSphere b hb x₀ (r + 1)).ncard : ℝ) := by
  obtain ⟨hm1, _, hadj⟩ := (isAntitree_iff b hb m x₀).mp hant
  have hdx : (supportGraph b hb).dist x₀ x = r := (mem_graphSphere_iff b hb x₀ r x).mp hx
  have hSr1 := finite_graphSphere hb hfin hconn x₀ (r + 1)
  rw [outerCurvature_def, hm1 x, div_one, hdx, tsum_eq_sum (s := hSr1.toFinset),
    Set.ncard_eq_toFinset_card _ hSr1]
  · calc ∑ y ∈ hSr1.toFinset, (if (supportGraph b hb).dist x₀ y = r + 1 then b x y else 0)
        = ∑ _y ∈ hSr1.toFinset, (1 : ℝ) := Finset.sum_congr rfl fun y hy ↦ by
            have hyS : y ∈ graphSphere b hb x₀ (r + 1) := hSr1.mem_toFinset.mp hy
            have hdy : (supportGraph b hb).dist x₀ y = r + 1 :=
              (mem_graphSphere_iff b hb x₀ (r + 1) y).mp hyS
            simp [hdy, hadj r x hx y hyS]
      _ = (hSr1.toFinset.card : ℝ) := by simp
  · intro y hy
    have hnot : (supportGraph b hb).dist x₀ y ≠ r + 1 := fun h ↦
      hy (hSr1.mem_toFinset.mpr ((mem_graphSphere_iff b hb x₀ (r + 1) y).mpr h))
    simp [hnot]

/-- On a connected locally finite antitree, $k_-(x) = |S_r(x_0)|$ for $x \in S_{r+1}(x_0)$. -/
theorem IsAntitree.innerCurvature_eq_ncard_succ {hb : IsGraphWeight b} {m : X → ℝ} {x₀ : X}
    (hant : IsAntitree b hb m x₀) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {r : ℕ} {x : X}
    (hx : x ∈ graphSphere b hb x₀ (r + 1)) :
    innerCurvature b hb m x₀ x = ((graphSphere b hb x₀ r).ncard : ℝ) := by
  obtain ⟨hm1, _, hadj⟩ := (isAntitree_iff b hb m x₀).mp hant
  have hdx : (supportGraph b hb).dist x₀ x = r + 1 := (mem_graphSphere_iff b hb x₀ (r + 1) x).mp hx
  have hSr := finite_graphSphere hb hfin hconn x₀ r
  rw [innerCurvature_def, hm1 x, div_one, hdx, tsum_eq_sum (s := hSr.toFinset),
    Set.ncard_eq_toFinset_card _ hSr]
  · calc ∑ y ∈ hSr.toFinset, (if (supportGraph b hb).dist x₀ y + 1 = r + 1 then b x y else 0)
        = ∑ _y ∈ hSr.toFinset, (1 : ℝ) := Finset.sum_congr rfl fun y hy ↦ by
            have hyS : y ∈ graphSphere b hb x₀ r := hSr.mem_toFinset.mp hy
            have hdy : (supportGraph b hb).dist x₀ y = r :=
              (mem_graphSphere_iff b hb x₀ r y).mp hyS
            simp only [hdy, ↓reduceIte]
            rw [hb.symm, hadj r y hyS x hx]
      _ = (hSr.toFinset.card : ℝ) := by simp
  · intro y hy
    have hnot : (supportGraph b hb).dist x₀ y ≠ r := fun h ↦
      hy (hSr.mem_toFinset.mpr ((mem_graphSphere_iff b hb x₀ r y).mpr h))
    simp [hnot]

/-- On a connected locally finite antitree, $\partial B(r) = |S_r(x_0)| \cdot |S_{r+1}(x_0)|$. -/
theorem IsAntitree.sphereBoundaryFlux_eq_ncard_mul {hb : IsGraphWeight b} {m : X → ℝ} {x₀ : X}
    (hant : IsAntitree b hb m x₀) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) (r : ℕ) :
    sphereBoundaryFlux b hb x₀ r =
      ((graphSphere b hb x₀ r).ncard : ℝ) * ((graphSphere b hb x₀ (r + 1)).ncard : ℝ) := by
  have hadj := ((isAntitree_iff b hb m x₀).mp hant).2.2
  have hSr := finite_graphSphere hb hfin hconn x₀ r
  have hSr1 := finite_graphSphere hb hfin hconn x₀ (r + 1)
  rw [sphereBoundaryFlux_eq_sum hb x₀ r hSr hSr1,
    Set.ncard_eq_toFinset_card _ hSr, Set.ncard_eq_toFinset_card _ hSr1]
  calc ∑ x ∈ hSr.toFinset, ∑ y ∈ hSr1.toFinset, b x y
      = ∑ _x ∈ hSr.toFinset, ∑ _y ∈ hSr1.toFinset, (1 : ℝ) :=
          Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦
            hadj r x (hSr.mem_toFinset.mp hx) y (hSr1.mem_toFinset.mp hy)
    _ = (hSr.toFinset.card : ℝ) * (hSr1.toFinset.card : ℝ) := by simp

/-- Every connected locally finite antitree is a model graph. -/
theorem IsAntitree.isModelGraph {hb : IsGraphWeight b} {m : X → ℝ} {x₀ : X}
    (hant : IsAntitree b hb m x₀) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) : IsModelGraph b hb m x₀ := by
  rw [isModelGraph_iff]
  intro r x hx x' hx'
  refine ⟨by rw [hant.outerCurvature_eq_ncard hfin hconn hx,
    hant.outerCurvature_eq_ncard hfin hconn hx'], ?_⟩
  cases r with
  | zero =>
    rw [graphSphere_zero_of_connected hb hconn x₀, Set.mem_singleton_iff] at hx hx'
    subst hx; subst hx'; rfl
  | succ r =>
    rw [hant.innerCurvature_eq_ncard_succ hfin hconn hx,
      hant.innerCurvature_eq_ncard_succ hfin hconn hx']

/-- Every infinite connected locally finite antitree admits a geodesic ray $\gamma : \mathbb{N} \to
X$ with $\gamma(r) \in S_r(x_0)$ and $b(\gamma(r), \gamma(r + 1)) = 1$. -/
theorem IsAntitree.exists_geodesic_ray [Infinite X] {hb : IsGraphWeight b} {m : X → ℝ} {x₀ : X}
    (hant : IsAntitree b hb m x₀) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) :
    ∃ γ : ℕ → X, (∀ r, γ r ∈ graphSphere b hb x₀ r) ∧ ∀ r, b (γ r) (γ (r + 1)) = 1 := by
  have hadj := ((isAntitree_iff b hb m x₀).mp hant).2.2
  choose γ hγ using fun r ↦ nonempty_graphSphere_of_infinite hb hfin hconn x₀ r
  exact ⟨γ, hγ, fun r ↦ hadj r (γ r) (hγ r) (γ (r + 1)) (hγ (r + 1))⟩

private lemma antitree_componentCompl_eq_of_ge {hb : IsGraphWeight b} {m : X → ℝ} {x₀ : X}
    (hant : IsAntitree b hb m x₀) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) [Infinite X] (K : Finset X) :
    ∃ R : ℕ, (∀ v ∈ K, (supportGraph b hb).dist x₀ v < R) ∧
      ∀ ⦃u v : X⦄ (hu : u ∉ (K : Set X)) (hv : v ∉ (K : Set X)),
        R ≤ (supportGraph b hb).dist x₀ u → R ≤ (supportGraph b hb).dist x₀ v →
        (supportGraph b hb).componentComplMk hu = (supportGraph b hb).componentComplMk hv := by
  have hant_adj := ((isAntitree_iff b hb m x₀).mp hant).2.2
  let R : ℕ := (K.image fun v ↦ (supportGraph b hb).dist x₀ v).sup id + 1
  have hKlt : ∀ v ∈ K, (supportGraph b hb).dist x₀ v < R := fun v hv ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hv))
  have hnotK : ∀ w : X, R ≤ (supportGraph b hb).dist x₀ w → w ∉ (K : Set X) := fun w hw hmem ↦
    Nat.not_lt.mpr hw (hKlt w hmem)
  choose γ hγ using fun r ↦ nonempty_graphSphere_of_infinite hb hfin hconn x₀ r
  have hγ_dist : ∀ n : ℕ, (supportGraph b hb).dist x₀ (γ n) = n := fun n ↦
    (mem_graphSphere_iff b hb x₀ n (γ n)).mp (hγ n)
  have hγ_ge : ∀ n : ℕ, R ≤ n → R ≤ (supportGraph b hb).dist x₀ (γ n) := fun n hn ↦ by
    rw [hγ_dist n]; exact hn
  have hγ_reach : ∀ n : ℕ, (hn : R ≤ n) →
      (supportGraph b hb).componentComplMk (hnotK (γ n) (hγ_ge n hn)) =
        (supportGraph b hb).componentComplMk (hnotK (γ R) (hγ_ge R le_rfl)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hadj : (supportGraph b hb).Adj (γ k) (γ (k + 1)) := by
        rw [supportGraph_adj, hant_adj k (γ k) (hγ k) (γ (k + 1)) (hγ (k + 1))]
        norm_num
      have hstep := (supportGraph b hb).componentComplMk_eq_of_adj
        (hnotK (γ k) (hγ_ge k hk)) (hnotK (γ (k + 1)) (hγ_ge (k + 1) (by omega))) hadj
      exact hstep.symm.trans ih
  have hto_ray : ∀ w : X, (hw : w ∉ (K : Set X)) → (hRw : R ≤ (supportGraph b hb).dist x₀ w) →
      (supportGraph b hb).componentComplMk hw =
        (supportGraph b hb).componentComplMk (hnotK (γ R) (hγ_ge R le_rfl)) := by
    intro w hw hRw
    let r := (supportGraph b hb).dist x₀ w
    have hwS : w ∈ graphSphere b hb x₀ r := (mem_graphSphere_iff b hb x₀ r w).mpr rfl
    have hadj : (supportGraph b hb).Adj w (γ (r + 1)) := by
      rw [supportGraph_adj, hant_adj r w hwS (γ (r + 1)) (hγ (r + 1))]
      norm_num
    have hstep := (supportGraph b hb).componentComplMk_eq_of_adj hw
      (hnotK (γ (r + 1)) (hγ_ge (r + 1) (by omega))) hadj
    exact hstep.trans (hγ_reach (r + 1) (by omega))
  exact ⟨R, hKlt, fun u v hu hv hRu hRv ↦ (hto_ray u hu hRu).trans (hto_ray v hv hRv).symm⟩

/-- Every infinite connected locally finite antitree has a unique infinite complement component
outside every finite set $K \subseteq X$. -/
theorem IsAntitree.existsUnique_infinite_componentCompl [Infinite X] {hb : IsGraphWeight b}
    {m : X → ℝ} {x₀ : X} (hant : IsAntitree b hb m x₀) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) (K : Finset X) :
    ∃! C : (supportGraph b hb).ComponentCompl (K : Set X), (C : Set X).Infinite := by
  obtain ⟨R, hKlt, hsame⟩ := antitree_componentCompl_eq_of_ge hant hfin hconn K
  have hnotK : ∀ w : X, R ≤ (supportGraph b hb).dist x₀ w → w ∉ (K : Set X) := fun w hw hmem ↦
    Nat.not_lt.mpr hw (hKlt w hmem)
  obtain ⟨u₀, hu₀⟩ := nonempty_graphSphere_of_infinite hb hfin hconn x₀ R
  have hdu₀ : (supportGraph b hb).dist x₀ u₀ = R := (mem_graphSphere_iff b hb x₀ R u₀).mp hu₀
  let C₀ := (supportGraph b hb).componentComplMk (hnotK u₀ (le_of_eq hdu₀.symm))
  have hcompl_sub : (graphBall b hb x₀ R)ᶜ ⊆ (C₀ : Set X) := fun w hw ↦ by
    rw [Set.mem_compl_iff, mem_graphBall_iff] at hw
    have hRw : R ≤ (supportGraph b hb).dist x₀ w := by omega
    exact ⟨hnotK w hRw, hsame (hnotK w hRw) _ hRw (le_of_eq hdu₀.symm)⟩
  refine ⟨C₀, (finite_graphBall hb hfin hconn x₀ R).infinite_compl.mono hcompl_sub, fun C hC ↦ ?_⟩
  obtain ⟨v, hvC, hvB⟩ := (hC.sdiff (finite_graphBall hb hfin hconn x₀ R)).nonempty
  by_contra hne
  exact Set.disjoint_left.mp (SimpleGraph.ComponentCompl.pairwise_disjoint hne) hvC (hcompl_sub hvB)

/-- Every infinite connected locally finite antitree on `X : Type` has a unique graph end. -/
theorem IsAntitree.existsUnique_end {X : Type} [Infinite X] {b : X → X → ℝ}
    {hb : IsGraphWeight b} {m : X → ℝ} {x₀ : X} (hant : IsAntitree b hb m x₀)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) :
    ∃! e, e ∈ (supportGraph b hb).end := by
  have : (supportGraph b hb).LocallyFinite := fun x ↦
    Fintype.ofFinset ((hfin x).toFinset) fun y ↦ by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, SimpleGraph.mem_neighborSet,
        supportGraph_adj]
      exact ⟨fun hne ↦ lt_of_le_of_ne (hb.nonneg x y) (Ne.symm hne), ne_of_gt⟩
  have : Fact (supportGraph b hb).Preconnected := ⟨hconn.preconnected⟩
  obtain ⟨e₀, he₀⟩ := SimpleGraph.nonempty_ends_of_infinite (supportGraph b hb)
  refine ⟨e₀, he₀, fun e he ↦ funext fun K ↦ ?_⟩
  have h1 := SimpleGraph.end_componentCompl_infinite (supportGraph b hb) ⟨e, he⟩ K
  have h2 := SimpleGraph.end_componentCompl_infinite (supportGraph b hb) ⟨e₀, he₀⟩ K
  exact (hant.existsUnique_infinite_componentCompl hfin hconn K.unop).unique h1 h2

end AntitreeProperties

/-! ### The Concrete Cubic Antitree -/

section CubicAntitree

/-- Vertex type of the cubic antitree with $|S_r| = (r + 1)^3$. -/
abbrev CubicAntitreeVert : Type := Σ r : ℕ, Fin ((r + 1) ^ 3)

/-- The canonical root $\langle 0, 0 \rangle$ of the cubic antitree. -/
def cubicAntitreeRoot : CubicAntitreeVert := ⟨0, ⟨0, by norm_num⟩⟩

lemma cubicAntitreeRoot_fst : cubicAntitreeRoot.1 = 0 := by rfl

/-- Edge weight of the cubic antitree without spherical edges: $1$ iff $|u.1 - v.1| = 1$. -/
def cubicAntitreeWeight (u v : CubicAntitreeVert) : ℝ :=
  if u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 then 1 else 0

lemma cubicAntitreeWeight_def (u v : CubicAntitreeVert) :
    cubicAntitreeWeight u v = if u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 then 1 else 0 := by rfl

private lemma cubicAntitree_layer_finite (r : ℕ) : ({v : CubicAntitreeVert | v.1 = r}).Finite :=
  (Set.finite_range fun i : Fin ((r + 1) ^ 3) ↦ (⟨r, i⟩ : CubicAntitreeVert)).subset
    fun ⟨_, i⟩ hv ↦ by rw [Set.mem_ofPred_eq] at hv; subst hv; exact ⟨i, rfl⟩

/-- The cubic antitree weight is locally finite. -/
theorem isLocallyFiniteWeight_cubicAntitree : IsLocallyFiniteWeight cubicAntitreeWeight := fun u ↦
  ((cubicAntitree_layer_finite (u.1 - 1)).union (cubicAntitree_layer_finite (u.1 + 1))).subset
    fun v hv ↦ by
      rw [Set.mem_ofPred_eq, cubicAntitreeWeight_def] at hv
      have hcond : u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 := by by_contra hnot; exact hv (by simp [hnot])
      exact hcond.elim (fun h ↦ Or.inr (show v.1 = u.1 + 1 by omega))
        (fun h ↦ Or.inl (show v.1 = u.1 - 1 by omega))

/-- The cubic antitree weight satisfies `IsGraphWeight`. -/
theorem isGraphWeight_cubicAntitree : IsGraphWeight cubicAntitreeWeight :=
  ⟨fun _ _ ↦ by rw [cubicAntitreeWeight_def]; split_ifs <;> norm_num,
   fun u v ↦ by
     rw [cubicAntitreeWeight_def, cubicAntitreeWeight_def]
     by_cases h : u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 <;> [simp [h, h.symm]; simp [h, mt Or.symm h]],
   fun _ ↦ by rw [cubicAntitreeWeight_def]; simp,
   fun u ↦ summable_of_ne_finset_zero (s := (isLocallyFiniteWeight_cubicAntitree u).toFinset)
     fun v hv ↦ by
       by_contra hne
       exact hv ((isLocallyFiniteWeight_cubicAntitree u).mem_toFinset.mpr hne)⟩

/-- The cubic antitree vertex type is infinite. -/
scoped instance instInfiniteCubicAntitreeVert : Infinite CubicAntitreeVert :=
  Infinite.of_injective (fun r : ℕ ↦ (⟨r, ⟨0, by positivity⟩⟩ : CubicAntitreeVert))
    fun _ _ h ↦ congrArg Sigma.fst h

private lemma cubicAntitree_reachable_root : ∀ v : CubicAntitreeVert,
    (supportGraph cubicAntitreeWeight isGraphWeight_cubicAntitree).Reachable
      cubicAntitreeRoot v := fun ⟨r, i⟩ ↦ by
  induction r with
  | zero =>
    have hi : i = ⟨0, by norm_num⟩ := Fin.ext (by omega)
    subst hi
    exact .rfl
  | succ r ih =>
    have hadj : (supportGraph cubicAntitreeWeight isGraphWeight_cubicAntitree).Adj
        ⟨r, ⟨0, by positivity⟩⟩ ⟨r + 1, i⟩ := by
      rw [supportGraph_adj, cubicAntitreeWeight_def]; simp
    exact (ih ⟨0, by positivity⟩).trans hadj.reachable

/-- The support graph of the cubic antitree is connected. -/
theorem connected_cubicAntitree :
    (supportGraph cubicAntitreeWeight isGraphWeight_cubicAntitree).Connected :=
  SimpleGraph.Connected.mk fun u v ↦
    (cubicAntitree_reachable_root u).symm.trans (cubicAntitree_reachable_root v)

private lemma cubicAntitree_dist_root (v : CubicAntitreeVert) :
    (supportGraph cubicAntitreeWeight isGraphWeight_cubicAntitree).dist cubicAntitreeRoot v =
      v.1 := by
  have hle : (supportGraph cubicAntitreeWeight isGraphWeight_cubicAntitree).dist
      cubicAntitreeRoot v ≤ v.1 := by
    rcases v with ⟨r, i⟩
    induction r with
    | zero =>
      have hi : i = ⟨0, by norm_num⟩ := Fin.ext (by omega)
      subst hi
      simp [cubicAntitreeRoot]
    | succ r ih =>
      have hadj : (supportGraph cubicAntitreeWeight isGraphWeight_cubicAntitree).Adj
          ⟨r, ⟨0, by positivity⟩⟩ ⟨r + 1, i⟩ := by
        rw [supportGraph_adj, cubicAntitreeWeight_def]; simp
      have htri := connected_cubicAntitree.dist_triangle
        (u := cubicAntitreeRoot) (v := ⟨r, ⟨0, by positivity⟩⟩) (w := ⟨r + 1, i⟩)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at htri
      exact le_trans htri (Nat.add_le_add_right (ih _) 1)
  have hge : v.1 ≤
      (supportGraph cubicAntitreeWeight isGraphWeight_cubicAntitree).dist cubicAntitreeRoot v := by
    obtain ⟨p, hp⟩ := connected_cubicAntitree.exists_walk_length_eq_dist cubicAntitreeRoot v
    rw [← hp]
    have hwalk : ∀ {a b : CubicAntitreeVert}
        (q : (supportGraph cubicAntitreeWeight isGraphWeight_cubicAntitree).Walk a b),
        b.1 ≤ a.1 + q.length := fun q ↦ by
      induction q with
      | nil => simp
      | @cons x y z hxy q ih =>
        rw [supportGraph_adj, cubicAntitreeWeight_def] at hxy
        have hstep : x.1 + 1 = y.1 ∨ y.1 + 1 = x.1 := by by_contra hnot; simp [hnot] at hxy
        simp only [SimpleGraph.Walk.length_cons]; omega
    simpa [cubicAntitreeRoot_fst] using hwalk p
  exact le_antisymm hle hge

/-- Exact sphere characterization on the cubic antitree:
$S_r(\langle 0, 0 \rangle) = \{v \mid v.1 = r\}$. -/
theorem graphSphere_cubicAntitree (r : ℕ) :
    graphSphere cubicAntitreeWeight isGraphWeight_cubicAntitree cubicAntitreeRoot r =
      {v : CubicAntitreeVert | v.1 = r} := by
  ext v
  rw [mem_graphSphere_iff, cubicAntitree_dist_root]
  rfl

/-- The cubic antitree satisfies `IsAntitree`. -/
theorem isAntitree_cubicAntitree :
    IsAntitree cubicAntitreeWeight isGraphWeight_cubicAntitree (fun _ ↦ 1) cubicAntitreeRoot := by
  rw [isAntitree_iff]
  refine ⟨fun _ ↦ rfl, fun u v ↦ by rw [cubicAntitreeWeight_def]; split_ifs <;> simp,
    fun r x hx y hy ↦ ?_⟩
  rw [graphSphere_cubicAntitree] at hx hy
  have hx1 : x.1 = r := hx
  have hy1 : y.1 = r + 1 := hy
  rw [cubicAntitreeWeight_def]
  simp [hx1, hy1]

/-- The cubic antitree has no spherical edges. -/
theorem hasNoSphereEdges_cubicAntitree :
    HasNoSphereEdges cubicAntitreeWeight isGraphWeight_cubicAntitree cubicAntitreeRoot := by
  rw [hasNoSphereEdges_iff]
  intro r x hx y hy
  rw [graphSphere_cubicAntitree] at hx hy
  have hx1 : x.1 = r := hx
  have hy1 : y.1 = r := hy
  rw [cubicAntitreeWeight_def]
  simp [hx1, hy1]

private lemma cubicAntitree_ncard_sphere (r : ℕ) :
    (graphSphere cubicAntitreeWeight isGraphWeight_cubicAntitree cubicAntitreeRoot r).ncard =
      (r + 1) ^ 3 := by
  rw [graphSphere_cubicAntitree]
  have heq : ({v : CubicAntitreeVert | v.1 = r} : Set CubicAntitreeVert) =
      (fun i : Fin ((r + 1) ^ 3) ↦ (⟨r, i⟩ : CubicAntitreeVert)) '' Set.univ := by
    ext ⟨r', i⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun hr ↦ by subst hr; exact ⟨i, rfl⟩, fun ⟨_, hj⟩ ↦ (congrArg Sigma.fst hj).symm⟩
  rw [heq, Set.ncard_image_of_injective _ fun _ _ h ↦ by cases h; rfl, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The cubic antitree satisfies $\sum_{k=0}^\infty m(B_k) / \partial B(k) < \infty$. -/
theorem summable_cubicAntitree_ballMeasure_div_flux :
    Summable (fun k : ℕ ↦
      ballMeasure cubicAntitreeWeight isGraphWeight_cubicAntitree (fun _ ↦ 1)
          cubicAntitreeRoot k /
        sphereBoundaryFlux cubicAntitreeWeight isGraphWeight_cubicAntitree
          cubicAntitreeRoot k) := by
  have hdom : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2)⁻¹) :=
    ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective).congr
      fun k ↦ by simp [Nat.succ_eq_add_one]
  refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg
    (ballMeasure_pos isGraphWeight_cubicAntitree isLocallyFiniteWeight_cubicAntitree
      connected_cubicAntitree (fun _ ↦ by norm_num) cubicAntitreeRoot k).le
    (sphereBoundaryFlux_pos isGraphWeight_cubicAntitree isLocallyFiniteWeight_cubicAntitree
      connected_cubicAntitree cubicAntitreeRoot k).le) (fun k ↦ ?_) hdom
  have hB : ballMeasure cubicAntitreeWeight isGraphWeight_cubicAntitree (fun _ ↦ 1)
      cubicAntitreeRoot k ≤ ((k + 1 : ℝ) ^ 4) := by
    rw [ballMeasure_eq_sum_sphereMeasure isGraphWeight_cubicAntitree
      isLocallyFiniteWeight_cubicAntitree connected_cubicAntitree]
    calc ∑ j ∈ Finset.range (k + 1),
            sphereMeasure cubicAntitreeWeight isGraphWeight_cubicAntitree (fun _ ↦ 1)
              cubicAntitreeRoot j
        = ∑ j ∈ Finset.range (k + 1), ((j + 1 : ℝ) ^ 3) := Finset.sum_congr rfl fun j _ ↦ by
            rw [isAntitree_cubicAntitree.sphereMeasure_eq_ncard
              isLocallyFiniteWeight_cubicAntitree connected_cubicAntitree,
              cubicAntitree_ncard_sphere]
            push_cast; rfl
      _ ≤ ∑ _j ∈ Finset.range (k + 1), ((k + 1 : ℝ) ^ 3) := Finset.sum_le_sum fun j hj ↦ by
            have hjle : (j + 1 : ℝ) ≤ (k + 1 : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
            gcongr
      _ = (k + 1 : ℝ) ^ 4 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
              Nat.cast_one]
            ring
  have hflux : sphereBoundaryFlux cubicAntitreeWeight isGraphWeight_cubicAntitree
      cubicAntitreeRoot k = ((k + 1 : ℝ) ^ 3) * ((k + 2 : ℝ) ^ 3) := by
    rw [isAntitree_cubicAntitree.sphereBoundaryFlux_eq_ncard_mul
      isLocallyFiniteWeight_cubicAntitree connected_cubicAntitree,
      cubicAntitree_ncard_sphere, cubicAntitree_ncard_sphere]
    push_cast; ring
  have hflux_ge : (k + 1 : ℝ) ^ 6 ≤ sphereBoundaryFlux cubicAntitreeWeight
      isGraphWeight_cubicAntitree cubicAntitreeRoot k := by
    rw [hflux]
    have h3 : (k + 1 : ℝ) ^ 3 ≤ (k + 2 : ℝ) ^ 3 := by gcongr; linarith
    calc (k + 1 : ℝ) ^ 6 = (k + 1 : ℝ) ^ 3 * (k + 1 : ℝ) ^ 3 := by ring
      _ ≤ (k + 1 : ℝ) ^ 3 * (k + 2 : ℝ) ^ 3 := by gcongr
  rw [div_le_iff₀ (by rw [hflux]; positivity)]
  calc ballMeasure cubicAntitreeWeight isGraphWeight_cubicAntitree (fun _ ↦ 1) cubicAntitreeRoot k
      ≤ (k + 1 : ℝ) ^ 4 := hB
    _ = ((k + 1 : ℝ) ^ 2)⁻¹ * (k + 1 : ℝ) ^ 6 := by field_simp
    _ ≤ ((k + 1 : ℝ) ^ 2)⁻¹ * sphereBoundaryFlux cubicAntitreeWeight
        isGraphWeight_cubicAntitree cubicAntitreeRoot k := by gcongr

/-- The cubic antitree with unit vertex measure is stochastically incomplete. -/
theorem not_isStochasticallyComplete_cubicAntitree :
    ¬ IsStochasticallyComplete cubicAntitreeWeight (fun _ ↦ 1) := by
  rw [isStochasticallyComplete_iff_not_summable_ballMeasure_div_flux isGraphWeight_cubicAntitree
    isLocallyFiniteWeight_cubicAntitree connected_cubicAntitree (fun _ ↦ zero_lt_one)
    (isAntitree_cubicAntitree.isModelGraph isLocallyFiniteWeight_cubicAntitree
      connected_cubicAntitree)]
  exact not_not.mpr summable_cubicAntitree_ballMeasure_div_flux

end CubicAntitree

/-! ### Conformal Measure Perturbation on an Antitree (Example 3.9) -/

section Example39

variable {X : Type*} {b : X → X → ℝ}

/-- Conformal factor $\lambda : X \to \mathbb{R}$ along a geodesic ray $\gamma$: $\lambda(x) = 1$
outside $\mathrm{range}\,\gamma$, and $\lambda(x) = \max(1, \sqrt{g(x_0, x)^{-1}})$ on
$\mathrm{range}\,\gamma$, guaranteeing $\lambda \ge 1$ everywhere and
$\lambda(x)^2 g(x_0, x) \ge 1$ along $\gamma$. -/
noncomputable def example39Lambda (b : X → X → ℝ) (m : X → ℝ) (x₀ : X) (γ : ℕ → X) (x : X) : ℝ :=
  by classical
  exact if x ∈ Set.range γ then
    max 1 (Real.sqrt ((greenKernel b m x₀ x).toReal)⁻¹)
  else 1

lemma example39Lambda_def (b : X → X → ℝ) (m : X → ℝ) (x₀ : X) (γ : ℕ → X) (x : X) :
    example39Lambda b m x₀ γ x =
      by classical
      exact if x ∈ Set.range γ then
        max 1 (Real.sqrt ((greenKernel b m x₀ x).toReal)⁻¹)
      else 1 := by
  rfl

@[simp, grind =]
lemma example39Lambda_of_notMem_range (b : X → X → ℝ) (m : X → ℝ) (x₀ : X) (γ : ℕ → X) {x : X}
    (hx : x ∉ Set.range γ) :
    example39Lambda b m x₀ γ x = 1 := by
  classical
  rw [example39Lambda_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

lemma example39Lambda_of_mem_range (b : X → X → ℝ) (m : X → ℝ) (x₀ : X) (γ : ℕ → X) {x : X}
    (hx : x ∈ Set.range γ) :
    example39Lambda b m x₀ γ x = max 1 (Real.sqrt ((greenKernel b m x₀ x).toReal)⁻¹) := by
  classical
  rw [example39Lambda_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

lemma one_le_example39Lambda (b : X → X → ℝ) (m : X → ℝ) (x₀ : X) (γ : ℕ → X) (x : X) :
    1 ≤ example39Lambda b m x₀ γ x := by
  by_cases hx : x ∈ Set.range γ
  · rw [example39Lambda_of_mem_range b m x₀ γ hx]
    exact le_max_left 1 _
  · rw [example39Lambda_of_notMem_range b m x₀ γ hx]

/-- Conformally rescaled vertex measure $\tilde{m}(x) = \lambda(x)^2 m(x)$ along the geodesic ray
$\gamma$. -/
noncomputable def example39Measure (b : X → X → ℝ) (m : X → ℝ) (x₀ : X) (γ : ℕ → X) (x : X) : ℝ :=
  (example39Lambda b m x₀ γ x) ^ 2 * m x

lemma example39Measure_def (b : X → X → ℝ) (m : X → ℝ) (x₀ : X) (γ : ℕ → X) (x : X) :
    example39Measure b m x₀ γ x = (example39Lambda b m x₀ γ x) ^ 2 * m x := by
  rfl

@[simp, grind =]
lemma example39Measure_of_notMem_range (b : X → X → ℝ) (m : X → ℝ) (x₀ : X) (γ : ℕ → X) {x : X}
    (hx : x ∉ Set.range γ) :
    example39Measure b m x₀ γ x = m x := by
  simp [example39Measure_def, example39Lambda_of_notMem_range b m x₀ γ hx]

/-- Positivity of the conformally rescaled measure `example39Measure`. -/
theorem example39Measure_pos {m : X → ℝ} (hm : ∀ x, 0 < m x) (x₀ : X) (γ : ℕ → X) (x : X) :
    0 < example39Measure b m x₀ γ x := by
  rw [example39Measure_def]
  have hlam : 0 < example39Lambda b m x₀ γ x :=
    lt_of_lt_of_le zero_lt_one (one_le_example39Lambda b m x₀ γ x)
  exact mul_pos (sq_pos_of_pos hlam) (hm x)

/-- Conformal invariance of the Green kernel under `example39Measure`. -/
theorem greenKernel_example39Measure (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ x, 0 < m x) (x₀ : X)
    (γ : ℕ → X) (y : X) :
    greenKernel b (example39Measure b m x₀ γ) x₀ y = greenKernel b m x₀ y :=
  greenKernel_conformal hb hfin hconn (example39Measure_pos hm x₀ γ) hm x₀ y

private lemma ray_injective_of_mem_sphere {hb : IsGraphWeight b} {x₀ : X} {γ : ℕ → X}
    (hγ : ∀ r, γ r ∈ graphSphere b hb x₀ r) : Function.Injective γ := by
  intro i j hij
  have hi : (supportGraph b hb).dist x₀ (γ i) = i := (mem_graphSphere_iff b hb x₀ i (γ i)).mp (hγ i)
  have hj : (supportGraph b hb).dist x₀ (γ j) = j := (mem_graphSphere_iff b hb x₀ j (γ j)).mp (hγ j)
  rw [hij] at hi
  exact hi.symm.trans hj

private lemma notMem_range_of_mem_sphere_ne {hb : IsGraphWeight b} {x₀ : X} {γ : ℕ → X}
    (hγ : ∀ r, γ r ∈ graphSphere b hb x₀ r) {r : ℕ} {y : X}
    (hy : y ∈ graphSphere b hb x₀ r) (hne : y ≠ γ r) : y ∉ Set.range γ := by
  rintro ⟨j, rfl⟩
  have hdy : (supportGraph b hb).dist x₀ (γ j) = r :=
    (mem_graphSphere_iff b hb x₀ r (γ j)).mp hy
  have hdj : (supportGraph b hb).dist x₀ (γ j) = j :=
    (mem_graphSphere_iff b hb x₀ j (γ j)).mp (hγ j)
  have hjr : j = r := hdj.symm.trans hdy
  subst hjr
  exact hne rfl

/-- Any conformal measure $\tilde{m} = \lambda^2 m$ on a connected locally finite antitree with
$\lambda > 0$ everywhere and $g(x_0, \gamma(i)) \lambda(\gamma(i))^2 \ge 1$ along a geodesic ray
$\gamma$ satisfies the $L^1$-Liouville property. -/
theorem isL1Liouville_of_antitree_conformal (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    {x₀ : X} (hant : IsAntitree b hb m x₀) {γ : ℕ → X} (hγ : ∀ r, γ r ∈ graphSphere b hb x₀ r)
    {lam : X → ℝ} (hlam : ∀ x, 0 < lam x)
    (hge : ∀ i : ℕ, (1 : ℝ≥0∞) ≤ greenKernel b m x₀ (γ i) * ENNReal.ofReal ((lam (γ i)) ^ 2)) :
    IsL1Liouville b (fun x ↦ (lam x) ^ 2 * m x) := by
  have hm1 : ∀ x, m x = 1 := ((isAntitree_iff b hb m x₀).mp hant).1
  have hm : ∀ x, 0 < m x := fun x ↦ by rw [hm1 x]; exact zero_lt_one
  let m' : X → ℝ := fun x ↦ (lam x) ^ 2 * m x
  have hm' : ∀ x, 0 < m' x := fun x ↦ mul_pos (sq_pos_of_pos (hlam x)) (hm x)
  rw [isL1Liouville_iff_meanExitTime_eq_top hb hfin hconn hm' x₀]
  have hterm : ∀ i : ℕ, (1 : ℝ≥0∞) ≤ greenKernel b m' x₀ (γ i) * ENNReal.ofReal (m' (γ i)) := by
    intro i
    rw [greenKernel_conformal hb hfin hconn hm' hm x₀ (γ i)]
    simpa [m', hm1 (γ i)] using hge i
  have hle : (∑' _i : ℕ, (1 : ℝ≥0∞)) ≤ meanExitTime b m' x₀ := by
    rw [meanExitTime_def]
    calc
      (∑' _i : ℕ, (1 : ℝ≥0∞))
        ≤ ∑' i : ℕ, greenKernel b m' x₀ (γ i) * ENNReal.ofReal (m' (γ i)) :=
          tsum_le_tsum hterm
      _ ≤ ∑' y : X, greenKernel b m' x₀ y * ENNReal.ofReal (m' y) :=
          tsum_comp_le_tsum_of_injective (ray_injective_of_mem_sphere hγ)
            (fun y : X ↦ greenKernel b m' x₀ y * ENNReal.ofReal (m' y))
  have htop : (∑' _i : ℕ, (1 : ℝ≥0∞)) = ⊤ := by simp
  rw [htop] at hle
  exact top_le_iff.mp hle

/-- On a connected locally finite antitree with a geodesic ray $\gamma$, the conformally rescaled
graph $(X, b, \tilde{m})$ with $\tilde{m} = \mathrm{example39Measure}$ has the $L^1$-Liouville
property. -/
theorem example39_isL1Liouville (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} {x₀ : X}
    (hant : IsAntitree b hb m x₀) {γ : ℕ → X} (hγ : ∀ r, γ r ∈ graphSphere b hb x₀ r) :
    IsL1Liouville b (example39Measure b m x₀ γ) := by
  have hm1 : ∀ x, m x = 1 := ((isAntitree_iff b hb m x₀).mp hant).1
  have hm : ∀ x, 0 < m x := fun x ↦ by rw [hm1 x]; exact zero_lt_one
  refine isL1Liouville_of_antitree_conformal hb hfin hconn hant hγ
    (fun x ↦ lt_of_lt_of_le zero_lt_one (one_le_example39Lambda b m x₀ γ x)) fun i ↦ ?_
  have hg_pos : 0 < greenKernel b m x₀ (γ i) := greenKernel_pos hb hfin hm hconn x₀ (γ i)
  have hlam_pos : 0 < example39Lambda b m x₀ γ (γ i) :=
    lt_of_lt_of_le zero_lt_one (one_le_example39Lambda b m x₀ γ (γ i))
  by_cases htop : greenKernel b m x₀ (γ i) = ⊤
  · rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hlam_pos)).ne']
    exact le_top
  · have hg_real_pos : 0 < (greenKernel b m x₀ (γ i)).toReal :=
      ENNReal.toReal_pos hg_pos.ne' htop
    have hlam_ge : Real.sqrt ((greenKernel b m x₀ (γ i)).toReal)⁻¹ ≤
        example39Lambda b m x₀ γ (γ i) := by
      rw [example39Lambda_of_mem_range b m x₀ γ (Set.mem_range_self i)]
      exact le_max_right 1 _
    have hsq : ((greenKernel b m x₀ (γ i)).toReal)⁻¹ ≤ (example39Lambda b m x₀ γ (γ i)) ^ 2 := by
      calc
        ((greenKernel b m x₀ (γ i)).toReal)⁻¹
          = (Real.sqrt ((greenKernel b m x₀ (γ i)).toReal)⁻¹) ^ 2 :=
            (Real.sq_sqrt (inv_nonneg.mpr hg_real_pos.le)).symm
        _ ≤ (example39Lambda b m x₀ γ (γ i)) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hlam_ge 2
    have hprod : 1 ≤ (greenKernel b m x₀ (γ i)).toReal * (example39Lambda b m x₀ γ (γ i)) ^ 2 := by
      calc
        (1 : ℝ) = (greenKernel b m x₀ (γ i)).toReal * ((greenKernel b m x₀ (γ i)).toReal)⁻¹ :=
            (mul_inv_cancel₀ hg_real_pos.ne').symm
        _ ≤ (greenKernel b m x₀ (γ i)).toReal * (example39Lambda b m x₀ γ (γ i)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hg_real_pos.le
    calc
      (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal
            ((greenKernel b m x₀ (γ i)).toReal * (example39Lambda b m x₀ γ (γ i)) ^ 2) :=
          ENNReal.ofReal_le_ofReal hprod
      _ = greenKernel b m x₀ (γ i) * ENNReal.ofReal ((example39Lambda b m x₀ γ (γ i)) ^ 2) := by
          rw [ENNReal.ofReal_mul hg_real_pos.le, ENNReal.ofReal_toReal htop]

private lemma antitree_formalLaplacian_eq_sphere_sums (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    {x₀ : X} (hant : IsAntitree b hb m x₀) (hnose : HasNoSphereEdges b hb x₀)
    {r : ℕ} (hr : 1 ≤ r) {x : X} (hx : x ∈ graphSphere b hb x₀ r) (f : X → ℝ) :
    formalLaplacian b f x =
      (∑ y ∈ (finite_graphSphere hb hfin hconn x₀ (r - 1)).toFinset, (f x - f y)) +
      (∑ y ∈ (finite_graphSphere hb hfin hconn x₀ (r + 1)).toFinset, (f x - f y)) := by
  classical
  have hant_adj := ((isAntitree_iff b hb m x₀).mp hant).2.2
  have hno := (hasNoSphereEdges_iff b hb x₀).mp hnose
  have hSprev := finite_graphSphere hb hfin hconn x₀ (r - 1)
  have hSnext := finite_graphSphere hb hfin hconn x₀ (r + 1)
  have hdisj : Disjoint hSprev.toFinset hSnext.toFinset :=
    Finset.disjoint_left.mpr fun y h1 h2 ↦ Set.disjoint_left.mp
      (pairwise_disjoint_graphSphere hb x₀ (by omega : r - 1 ≠ r + 1))
      (hSprev.mem_toFinset.mp h1) (hSnext.mem_toFinset.mp h2)
  have hdx : (supportGraph b hb).dist x₀ x = r := (mem_graphSphere_iff b hb x₀ r x).mp hx
  rw [formalLaplacian_def, tsum_eq_sum (s := hSprev.toFinset ∪ hSnext.toFinset)]
  · rw [Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyS : y ∈ graphSphere b hb x₀ (r - 1) := hSprev.mem_toFinset.mp hy
      have hx' : x ∈ graphSphere b hb x₀ ((r - 1) + 1) := by
        rwa [show r - 1 + 1 = r by omega]
      rw [hb.symm, hant_adj (r - 1) y hyS x hx', one_mul]
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyS : y ∈ graphSphere b hb x₀ (r + 1) := hSnext.mem_toFinset.mp hy
      rw [hant_adj r x hx y hyS, one_mul]
  · intro y hy
    by_cases h0 : b x y = 0
    · simp [h0]
    · exfalso
      have hadj : (supportGraph b hb).Adj x y := lt_of_le_of_ne (hb.nonneg x y) (Ne.symm h0)
      have htri := dist_trichotomy_of_adj hb hconn x₀ hadj
      rw [hdx] at htri
      rcases htri with heq | hup | hdn
      · exact h0 (hno r x hx y ((mem_graphSphere_iff b hb x₀ r y).mpr heq))
      · exact hy (Finset.mem_union_right _
          (hSnext.mem_toFinset.mpr ((mem_graphSphere_iff b hb x₀ (r + 1) y).mpr hup)))
      · exact hy (Finset.mem_union_left _
          (hSprev.mem_toFinset.mpr ((mem_graphSphere_iff b hb x₀ (r - 1) y).mpr (by omega))))

private lemma antitree_ratio_combination [Infinite X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    {x₀ : X} (hant : IsAntitree b hb m x₀) {r : ℕ} (hr : 1 ≤ r) :
    let a : ℕ → ℝ := fun l ↦ ballMeasure b hb m x₀ l / sphereBoundaryFlux b hb x₀ l
    (((graphSphere b hb x₀ (r - 1)).ncard : ℝ) - 1) * a (r - 1) +
      (1 - ((graphSphere b hb x₀ (r + 1)).ncard : ℝ)) * a r =
        -1 + a r - a (r - 1) := by
  intro a
  have hne_prev : (graphSphere b hb x₀ (r - 1)).Nonempty :=
    nonempty_graphSphere_of_infinite hb hfin hconn x₀ (r - 1)
  have hne_r : (graphSphere b hb x₀ r).Nonempty :=
    nonempty_graphSphere_of_infinite hb hfin hconn x₀ r
  have hne_next : (graphSphere b hb x₀ (r + 1)).Nonempty :=
    nonempty_graphSphere_of_infinite hb hfin hconn x₀ (r + 1)
  have hs_prev_pos : (0 : ℝ) < ((graphSphere b hb x₀ (r - 1)).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (finite_graphSphere hb hfin hconn x₀ (r - 1))).mpr hne_prev
  have hs_r_pos : (0 : ℝ) < ((graphSphere b hb x₀ r).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (finite_graphSphere hb hfin hconn x₀ r)).mpr hne_r
  have hs_next_pos : (0 : ℝ) < ((graphSphere b hb x₀ (r + 1)).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (finite_graphSphere hb hfin hconn x₀ (r + 1))).mpr hne_next
  have hsucc : r - 1 + 1 = r := by omega
  have hB : ballMeasure b hb m x₀ r =
      ballMeasure b hb m x₀ (r - 1) + ((graphSphere b hb x₀ r).ncard : ℝ) := by
    have h := ballMeasure_succ hb hfin hconn m x₀ (r - 1)
    rw [hsucc, hant.sphereMeasure_eq_ncard hfin hconn r] at h
    exact h
  have hF_prev : sphereBoundaryFlux b hb x₀ (r - 1) =
      ((graphSphere b hb x₀ (r - 1)).ncard : ℝ) * ((graphSphere b hb x₀ r).ncard : ℝ) := by
    have h := hant.sphereBoundaryFlux_eq_ncard_mul hfin hconn (r - 1)
    rwa [hsucc] at h
  have hF_r : sphereBoundaryFlux b hb x₀ r =
      ((graphSphere b hb x₀ r).ncard : ℝ) * ((graphSphere b hb x₀ (r + 1)).ncard : ℝ) :=
    hant.sphereBoundaryFlux_eq_ncard_mul hfin hconn r
  simp only [a]
  rw [hF_prev, hF_r, hB]
  field_simp [hs_prev_pos.ne', hs_r_pos.ne', hs_next_pos.ne']
  ring

private lemma antitree_exists_off_ray_of_ratio_lt_one [Infinite X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    {x₀ : X} (hant : IsAntitree b hb m x₀) {γ : ℕ → X}
    (hγ : ∀ r, γ r ∈ graphSphere b hb x₀ r) {r : ℕ}
    (hlt : ballMeasure b hb m x₀ r / sphereBoundaryFlux b hb x₀ r < 1) :
    ∃ r' : ℕ, r ≤ r' ∧ ∃ x ∈ graphSphere b hb x₀ r', x ∉ Set.range γ := by
  classical
  have hB_ge : (1 : ℝ) ≤ ballMeasure b hb m x₀ r := by
    rw [hant.ballMeasure_eq_ncard hfin hconn r]
    have hpos : 0 < (graphBall b hb x₀ r).ncard :=
      (Set.ncard_pos (finite_graphBall hb hfin hconn x₀ r)).mpr ⟨x₀, mem_graphBall_self hb x₀ r⟩
    exact_mod_cast hpos
  have hflux_pos : 0 < sphereBoundaryFlux b hb x₀ r :=
    sphereBoundaryFlux_pos hb hfin hconn x₀ r
  have hflux_gt : (1 : ℝ) < sphereBoundaryFlux b hb x₀ r := by
    rw [div_lt_one hflux_pos] at hlt
    linarith
  rw [hant.sphereBoundaryFlux_eq_ncard_mul hfin hconn r] at hflux_gt
  have hprod_gt : 1 < (graphSphere b hb x₀ r).ncard * (graphSphere b hb x₀ (r + 1)).ncard := by
    exact_mod_cast hflux_gt
  have hex_r' : ∃ r' : ℕ, r ≤ r' ∧ 2 ≤ (graphSphere b hb x₀ r').ncard := by
    by_cases h1 : 2 ≤ (graphSphere b hb x₀ r).ncard
    · exact ⟨r, le_rfl, h1⟩
    · refine ⟨r + 1, Nat.le_succ r, ?_⟩
      have h1' : (graphSphere b hb x₀ r).ncard ≤ 1 := by omega
      by_contra h2
      have h2' : (graphSphere b hb x₀ (r + 1)).ncard ≤ 1 := by omega
      have : (graphSphere b hb x₀ r).ncard * (graphSphere b hb x₀ (r + 1)).ncard ≤ 1 * 1 :=
        Nat.mul_le_mul h1' h2'
      omega
  obtain ⟨r', hr', hcard⟩ := hex_r'
  have hSr' := finite_graphSphere hb hfin hconn x₀ r'
  rw [Set.ncard_eq_toFinset_card _ hSr'] at hcard
  have hex_ne : ∃ x ∈ hSr'.toFinset, x ≠ γ r' := by
    by_contra hall
    push Not at hall
    have hsub : hSr'.toFinset ⊆ {γ r'} := fun x hx ↦ Finset.mem_singleton.mpr (hall x hx)
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle
    omega
  obtain ⟨x, hx_mem, hx_ne⟩ := hex_ne
  have hxS : x ∈ graphSphere b hb x₀ r' := hSr'.mem_toFinset.mp hx_mem
  exact ⟨r', hr', x, hxS, notMem_range_of_mem_sphere_ne hγ hxS hx_ne⟩

/-- Stochastic incompleteness of any positive conformal measure change on a stochastically
incomplete antitree without spherical edges that leaves the measure unchanged outside a geodesic
ray $\gamma$, proved via violation of the weak Omori–Yau maximum principle. -/
theorem not_isStochasticallyComplete_of_antitree_conformal [Infinite X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    {x₀ : X} (hant : IsAntitree b hb m x₀) (hnose : HasNoSphereEdges b hb x₀)
    (hinc : ¬ IsStochasticallyComplete b m) {γ : ℕ → X}
    (hγ : ∀ r, γ r ∈ graphSphere b hb x₀ r) {m' : X → ℝ} (hm' : ∀ x, 0 < m' x)
    (hm'_off : ∀ x, x ∉ Set.range γ → m' x = m x) :
    ¬ IsStochasticallyComplete b m' := by
  classical
  have hm1 : ∀ x, m x = 1 := ((isAntitree_iff b hb m x₀).mp hant).1
  have hm : ∀ x, 0 < m x := fun x ↦ by rw [hm1 x]; exact zero_lt_one
  let a : ℕ → ℝ := fun l ↦ ballMeasure b hb m x₀ l / sphereBoundaryFlux b hb x₀ l
  have ha_pos : ∀ l, 0 < a l := fun l ↦
    div_pos (ballMeasure_pos hb hfin hconn hm x₀ l) (sphereBoundaryFlux_pos hb hfin hconn x₀ l)
  have hsumm : Summable a := by
    have hiff := isStochasticallyComplete_iff_not_summable_ballMeasure_div_flux hb hfin hconn hm
      (hant.isModelGraph hfin hconn)
    exact not_not.mp (hiff.not.mp hinc)
  let fstar : ℝ := ∑' l : ℕ, a l
  let ε : ℝ := 1 / 4
  have hε_pos : 0 < ε := by norm_num [ε]
  have htend0 : Tendsto a atTop (nhds 0) := hsumm.tendsto_atTop_zero
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend0) ε hε_pos
  have ha_lt : ∀ r ≥ N₁, a r < ε := fun r hr ↦ by
    have h := hN₁ r hr
    rw [Real.dist_eq, sub_zero, abs_of_pos (ha_pos r)] at h
    exact h
  have htendS : Tendsto (fun k ↦ ∑ l ∈ Finset.range k, a l) atTop (nhds fstar) :=
    hsumm.hasSum.tendsto_sum_nat
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp htendS) ε hε_pos
  let n : ℕ := max 2 (max N₁ (N₂ + 1))
  have hn2 : 2 ≤ n := le_max_left 2 _
  have hn1 : N₁ ≤ n := le_trans (le_max_left N₁ _) (le_max_right 2 _)
  have hn2_sub : N₂ ≤ n - 1 := by
    have : N₂ + 1 ≤ n := le_trans (le_max_right N₁ _) (le_max_right 2 _)
    omega
  have hsum_le_fstar : ∀ k : ℕ, ∑ l ∈ Finset.range k, a l ≤ fstar := fun k ↦
    hsumm.sum_le_tsum (Finset.range k) fun l _ ↦ (ha_pos l).le
  have htail : fstar - ε < ∑ l ∈ Finset.range (n - 1), a l := by
    have h := hN₂ (n - 1) hn2_sub
    rw [Real.dist_eq, abs_lt] at h
    linarith
  let f : X → ℝ := fun x ↦
    if x ∉ Set.range γ then ∑ l ∈ Finset.range ((supportGraph b hb).dist x₀ x), a l
    else if n - 1 ≤ (supportGraph b hb).dist x₀ x then fstar - ε
    else 0
  have hf_off : ∀ {y : X}, y ∉ Set.range γ →
      f y = ∑ l ∈ Finset.range ((supportGraph b hb).dist x₀ y), a l := fun hy ↦
    ite_eq_left_iff.mpr fun h ↦ absurd hy h
  have hf_on_ge : ∀ {i : ℕ}, n - 1 ≤ i → f (γ i) = fstar - ε := fun {i} hi ↦ by
    have hd : (supportGraph b hb).dist x₀ (γ i) = i :=
      (mem_graphSphere_iff b hb x₀ i (γ i)).mp (hγ i)
    have hmem : γ i ∈ Set.range γ := Set.mem_range_self i
    have h1 : f (γ i) = if n - 1 ≤ (supportGraph b hb).dist x₀ (γ i) then fstar - ε else 0 :=
      ite_eq_right_iff.mpr fun hnot ↦ absurd hmem hnot
    rw [h1, hd]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hi h
  have hf_le : ∀ x, f x ≤ fstar := fun x ↦ by
    by_cases hx : x ∉ Set.range γ
    · rw [hf_off hx]
      exact hsum_le_fstar _
    · have h1 : f x = if n - 1 ≤ (supportGraph b hb).dist x₀ x then fstar - ε else 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hx
      rw [h1]
      split_ifs
      · linarith
      · exact tsum_nonneg fun l ↦ (ha_pos l).le
  have hf_bdd : BddAbove (Set.range f) := ⟨fstar, by rintro _ ⟨x, rfl⟩; exact hf_le x⟩
  let α : ℝ := ∑ l ∈ Finset.range n, a l
  have hα_gt : fstar - ε < α := by
    have hsub : ∑ l ∈ Finset.range (n - 1), a l ≤ α :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun l _ _ ↦
        (ha_pos l).le
    linarith
  have hα_nn : 0 ≤ α := Finset.sum_nonneg fun l _ ↦ (ha_pos l).le
  rw [isStochasticallyComplete_iff_hasWeakOmoriYau hb hfin hm', not_hasWeakOmoriYau_iff]
  refine ⟨f, hf_bdd, α, ?_, 1 / 4, by norm_num, ?_⟩
  · have ha_succ : a (n + 1) < 1 := lt_trans (ha_lt (n + 1) (by omega)) (by norm_num [ε])
    obtain ⟨r', hr', x, hxS, hx_not⟩ :=
      antitree_exists_off_ray_of_ratio_lt_one hb hfin hconn hant hγ ha_succ
    refine ⟨x, ?_⟩
    have hdx : (supportGraph b hb).dist x₀ x = r' := (mem_graphSphere_iff b hb x₀ r' x).mp hxS
    rw [hf_off hx_not, hdx]
    have hle : ∑ l ∈ Finset.range (n + 1), a l ≤ ∑ l ∈ Finset.range r', a l :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr') fun l _ _ ↦ (ha_pos l).le
    rw [Finset.sum_range_succ] at hle
    linarith [ha_pos n]
  · intro x hgt
    set r := (supportGraph b hb).dist x₀ x with hr_def
    have hx_not_γ : x ∉ Set.range γ := by
      intro hxγ
      have h1 : f x = if n - 1 ≤ (supportGraph b hb).dist x₀ x then fstar - ε else 0 :=
        ite_eq_right_iff.mpr fun hnot ↦ absurd hxγ hnot
      have hfx_le : f x ≤ α := by
        rw [h1]
        split_ifs
        · exact hα_gt.le
        · exact hα_nn
      linarith
    have hfx : f x = ∑ l ∈ Finset.range r, a l := by rw [hf_off hx_not_γ, ← hr_def]
    have hr_gt_n : n < r := by
      by_contra hle
      have hrle : r ≤ n := not_lt.mp hle
      have hle_sum : f x ≤ α := by
        rw [hfx]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrle) fun l _ _ ↦
          (ha_pos l).le
      linarith
    have hr1 : 1 ≤ r := by omega
    have hxS : x ∈ graphSphere b hb x₀ r := (mem_graphSphere_iff b hb x₀ r x).mpr hr_def.symm
    have hlap_eq : weightedFormalLaplacian b m' f x = formalLaplacian b f x := by
      rw [weightedFormalLaplacian_def]
      dsimp only
      rw [hm'_off x hx_not_γ, hm1 x, inv_one, one_mul]
    rw [hlap_eq, antitree_formalLaplacian_eq_sphere_sums hb hfin hconn hant hnose hr1 hxS f]
    have hSprev := finite_graphSphere hb hfin hconn x₀ (r - 1)
    have hSnext := finite_graphSphere hb hfin hconn x₀ (r + 1)
    have hγ_prev_mem : γ (r - 1) ∈ hSprev.toFinset := hSprev.mem_toFinset.mpr (hγ (r - 1))
    have hγ_next_mem : γ (r + 1) ∈ hSnext.toFinset := hSnext.mem_toFinset.mpr (hγ (r + 1))
    have hf_prev_γ : f (γ (r - 1)) = fstar - ε := hf_on_ge (by omega)
    have hf_next_γ : f (γ (r + 1)) = fstar - ε := hf_on_ge (by omega)
    have hsum_prev : ∑ y ∈ hSprev.toFinset, (f x - f y) =
        (f x - (fstar - ε)) + (((graphSphere b hb x₀ (r - 1)).ncard : ℝ) - 1) * a (r - 1) := by
      rw [← Finset.add_sum_erase _ _ hγ_prev_mem, hf_prev_γ]
      congr 1
      have hcongr : ∑ y ∈ hSprev.toFinset.erase (γ (r - 1)), (f x - f y) =
          ∑ _y ∈ hSprev.toFinset.erase (γ (r - 1)), a (r - 1) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hy_ne : y ≠ γ (r - 1) := (Finset.mem_erase.mp hy).1
        have hyS : y ∈ graphSphere b hb x₀ (r - 1) :=
          hSprev.mem_toFinset.mp (Finset.mem_erase.mp hy).2
        have hy_not : y ∉ Set.range γ := notMem_range_of_mem_sphere_ne hγ hyS hy_ne
        have hdy : (supportGraph b hb).dist x₀ y = r - 1 :=
          (mem_graphSphere_iff b hb x₀ (r - 1) y).mp hyS
        have hfy : f y = ∑ l ∈ Finset.range (r - 1), a l := by rw [hf_off hy_not, hdy]
        have hfx_split : f x = (∑ l ∈ Finset.range (r - 1), a l) + a (r - 1) := by
          rw [hfx, ← Finset.sum_range_succ, Nat.sub_add_cancel hr1]
        rw [hfx_split, hfy]
        ring
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hγ_prev_mem,
        Set.ncard_eq_toFinset_card _ hSprev]
      have hpos_card : 1 ≤ hSprev.toFinset.card := Finset.card_pos.mpr ⟨_, hγ_prev_mem⟩
      rw [Nat.cast_sub hpos_card, Nat.cast_one]
    have hsum_next : ∑ y ∈ hSnext.toFinset, (f x - f y) =
        (f x - (fstar - ε)) + (1 - ((graphSphere b hb x₀ (r + 1)).ncard : ℝ)) * a r := by
      rw [← Finset.add_sum_erase _ _ hγ_next_mem, hf_next_γ]
      congr 1
      have hcongr : ∑ y ∈ hSnext.toFinset.erase (γ (r + 1)), (f x - f y) =
          ∑ _y ∈ hSnext.toFinset.erase (γ (r + 1)), (-a r) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hy_ne : y ≠ γ (r + 1) := (Finset.mem_erase.mp hy).1
        have hyS : y ∈ graphSphere b hb x₀ (r + 1) :=
          hSnext.mem_toFinset.mp (Finset.mem_erase.mp hy).2
        have hy_not : y ∉ Set.range γ := notMem_range_of_mem_sphere_ne hγ hyS hy_ne
        have hdy : (supportGraph b hb).dist x₀ y = r + 1 :=
          (mem_graphSphere_iff b hb x₀ (r + 1) y).mp hyS
        have hfy : f y = ∑ l ∈ Finset.range (r + 1), a l := by rw [hf_off hy_not, hdy]
        rw [hfx, hfy, Finset.sum_range_succ]
        ring
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hγ_next_mem,
        Set.ncard_eq_toFinset_card _ hSnext]
      have hpos_card : 1 ≤ hSnext.toFinset.card := Finset.card_pos.mpr ⟨_, hγ_next_mem⟩
      rw [Nat.cast_sub hpos_card, Nat.cast_one]
      ring
    rw [hsum_prev, hsum_next]
    have hcomb : (((graphSphere b hb x₀ (r - 1)).ncard : ℝ) - 1) * a (r - 1) +
        (1 - ((graphSphere b hb x₀ (r + 1)).ncard : ℝ)) * a r = -1 + a r - a (r - 1) :=
      antitree_ratio_combination hb hfin hconn hant hr1
    have ha_r_lt : a r < ε := ha_lt r (by omega)
    have ha_prev_pos : 0 < a (r - 1) := ha_pos (r - 1)
    have hfx_le_star : f x ≤ fstar := hf_le x
    calc
      f x - (fstar - ε) + (((graphSphere b hb x₀ (r - 1)).ncard : ℝ) - 1) * a (r - 1) +
          (f x - (fstar - ε) + (1 - ((graphSphere b hb x₀ (r + 1)).ncard : ℝ)) * a r)
        = ((((graphSphere b hb x₀ (r - 1)).ncard : ℝ) - 1) * a (r - 1) +
            (1 - ((graphSphere b hb x₀ (r + 1)).ncard : ℝ)) * a r) +
          (2 * f x - 2 * fstar + 2 * ε) := by ring
      _ = (-1 + a r - a (r - 1)) + (2 * f x - 2 * fstar + 2 * ε) := by rw [hcomb]
      _ ≤ -(1 / 4) := by
          dsimp only [ε] at ha_r_lt ⊢
          linarith only [ha_r_lt, ha_prev_pos, hfx_le_star]

/-- On a stochastically incomplete antitree without spherical edges, the conformally rescaled
measure `example39Measure` remains stochastically incomplete. -/
theorem example39_not_isStochasticallyComplete [Infinite X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    {x₀ : X} (hant : IsAntitree b hb m x₀) (hnose : HasNoSphereEdges b hb x₀)
    (hinc : ¬ IsStochasticallyComplete b m) {γ : ℕ → X}
    (hγ : ∀ r, γ r ∈ graphSphere b hb x₀ r) :
    ¬ IsStochasticallyComplete b (example39Measure b m x₀ γ) := by
  have hm : ∀ x, 0 < m x := fun x ↦ by
    rw [((isAntitree_iff b hb m x₀).mp hant).1 x]
    exact zero_lt_one
  exact not_isStochasticallyComplete_of_antitree_conformal hb hfin hconn hant hnose hinc hγ
    (example39Measure_pos hm x₀ γ)
    (fun x hx ↦ example39Measure_of_notMem_range b m x₀ γ hx)

/-- **Example 3.9** (universe-polymorphic form): on any infinite connected locally finite
stochastically incomplete antitree without spherical edges, the conformal measure
`example39Measure` along a geodesic ray yields a stochastically incomplete, $L^1$-Liouville graph
whose complement of every finite set has a unique infinite component. -/
theorem example39_not_isStochasticallyComplete_and_isL1Liouville [Infinite X]
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} {x₀ : X}
    (hant : IsAntitree b hb m x₀) (hnose : HasNoSphereEdges b hb x₀)
    (hinc : ¬ IsStochasticallyComplete b m) {γ : ℕ → X}
    (hγ : ∀ r, γ r ∈ graphSphere b hb x₀ r) :
    ¬ IsStochasticallyComplete b (example39Measure b m x₀ γ) ∧
      IsL1Liouville b (example39Measure b m x₀ γ) ∧
        ∀ K : Finset X,
          ∃! C : (supportGraph b hb).ComponentCompl (K : Set X), (C : Set X).Infinite :=
  ⟨example39_not_isStochasticallyComplete hb hfin hconn hant hnose hinc hγ,
   example39_isL1Liouville hb hfin hconn hant hγ,
   fun K ↦ hant.existsUnique_infinite_componentCompl hfin hconn K⟩

/-- **Example 3.9** (one-ended antitree counterexample): on any infinite connected locally finite
stochastically incomplete antitree on `X : Type` without spherical edges, the conformal measure
`example39Measure` along a geodesic ray yields a graph that is stochastically incomplete,
$L^1$-Liouville, and one-ended (both in the complement-component sense and via `SimpleGraph.end`).
-/
theorem example39_not_isStochasticallyComplete_and_isL1Liouville_and_oneEnded {X : Type}
    [Infinite X] {b : X → X → ℝ} (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} {x₀ : X}
    (hant : IsAntitree b hb m x₀) (hnose : HasNoSphereEdges b hb x₀)
    (hinc : ¬ IsStochasticallyComplete b m) {γ : ℕ → X}
    (hγ : ∀ r, γ r ∈ graphSphere b hb x₀ r) :
    ¬ IsStochasticallyComplete b (example39Measure b m x₀ γ) ∧
      IsL1Liouville b (example39Measure b m x₀ γ) ∧
        (∀ K : Finset X,
          ∃! C : (supportGraph b hb).ComponentCompl (K : Set X), (C : Set X).Infinite) ∧
        (∃! e, e ∈ (supportGraph b hb).end) :=
  ⟨example39_not_isStochasticallyComplete hb hfin hconn hant hnose hinc hγ,
   example39_isL1Liouville hb hfin hconn hant hγ,
   fun K ↦ hant.existsUnique_infinite_componentCompl hfin hconn K,
   hant.existsUnique_end hfin hconn⟩

/-- Concrete unconditional witness of a one-ended, infinite, connected, locally finite weighted
graph that is stochastically incomplete yet satisfies the $L^1$-Liouville property, built by
applying the conformal measure change `example39Measure` along a geodesic ray on the cubic
antitree `CubicAntitreeVert`. -/
theorem exists_not_isStochasticallyComplete_and_isL1Liouville_oneEnded :
    ∃ (V : Type) (b : V → V → ℝ) (hb : IsGraphWeight b) (m : V → ℝ),
      Infinite V ∧ IsLocallyFiniteWeight b ∧ (supportGraph b hb).Connected ∧ (∀ x, 0 < m x) ∧
        ¬ IsStochasticallyComplete b m ∧ IsL1Liouville b m ∧
          (∀ K : Finset V,
            ∃! C : (supportGraph b hb).ComponentCompl (K : Set V), (C : Set V).Infinite) ∧
          (∃! e, e ∈ (supportGraph b hb).end) := by
  obtain ⟨γ, hγ, _⟩ := isAntitree_cubicAntitree.exists_geodesic_ray
    isLocallyFiniteWeight_cubicAntitree connected_cubicAntitree
  let m' := example39Measure cubicAntitreeWeight (fun _ ↦ 1) cubicAntitreeRoot γ
  have hmain := example39_not_isStochasticallyComplete_and_isL1Liouville_and_oneEnded
    isGraphWeight_cubicAntitree isLocallyFiniteWeight_cubicAntitree connected_cubicAntitree
    isAntitree_cubicAntitree hasNoSphereEdges_cubicAntitree
    not_isStochasticallyComplete_cubicAntitree hγ
  exact ⟨CubicAntitreeVert, cubicAntitreeWeight, isGraphWeight_cubicAntitree, m',
    instInfiniteCubicAntitreeVert, isLocallyFiniteWeight_cubicAntitree, connected_cubicAntitree,
    example39Measure_pos (fun _ ↦ zero_lt_one) cubicAntitreeRoot γ,
    hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2⟩

end Example39

end Papers.arxiv_2305_01300
