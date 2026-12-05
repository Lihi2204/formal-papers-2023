module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew Ellison, "Realizing abstract simplicial complexes with specified edge lengths",
arXiv:2312.05376 (v1), https://arxiv.org/abs/2312.05376v1. Original paper copyright (c) 2023
Matthew Ellison, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Papers.arxiv_2312_05376.EdgeLengthPerturbation

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Enforcing Non-Self-Intersection for Simplicial Realizations

This module formalizes Section 3 of Matthew Ellison's paper on realizing abstract simplicial
complexes with prescribed edge lengths. Given a finite abstract simplicial complex $K$ and a
vertex configuration $\alpha : V \to \mathbb{R}^d$, each face $\sigma \in K$ is realized as the
convex hull of its vertex positions. Two faces $\sigma_1, \sigma_2 \in K$ are non-adjacent when
their vertex sets are disjoint, and the collision distance $\mathrm{CD}_\alpha(K)$ is the minimum
Euclidean distance between realized simplices of non-adjacent face pairs.

We prove:
1. Attainment of the pairwise simplex distance $d_\alpha(\sigma_1, \sigma_2)$ by compactness, and
   the equivalence between non-self-intersection (disjointness of all non-adjacent realized
   simplices) and strict positivity of $\mathrm{CD}_\alpha(K)$ whenever non-adjacent faces exist.
2. Bridge to Mathlib's `Geometry.SimplicialComplex`: an affinely independent, non-self-intersecting
   realization induces a genuine embedded geometric simplicial complex in $\mathbb{R}^d$.
3. Single-vertex Lipschitz stability of collision distance: moving vertex $v$ from $\alpha(v)$
   to $p$ satisfies
   $\mathrm{CD}_{\alpha[v \mapsto p]}(K) \ge \mathrm{CD}_\alpha(K) - \|p - \alpha(v)\|$.
4. Multi-vertex stability: if $\|\alpha^* - \alpha\| < \mathrm{CD}_\alpha(K) / \sqrt{|V|}$, then
   $\alpha^*$ is non-self-intersecting.
5. The main existence theorem: combining the four quantitative inequalities guarantees a
   non-self-intersecting realization $\alpha^*$ with $l^2(\alpha^*) = l^2_*$, together with an
   explicit joint non-vacuity witness on a non-degenerate triangle in $\mathbb{R}^2$.

## Main declarations

* `Papers.arxiv_2312_05376.NonAdjacent`: disjointness of the vertex sets of two faces of $K$.
* `Papers.arxiv_2312_05376.simplexImage`: convex hull in $\mathbb{R}^d$ of the vertices of a
  face under $\alpha$.
* `Papers.arxiv_2312_05376.simplexDistance`: minimum Euclidean distance $d_\alpha(\sigma_1,
  \sigma_2)$ between two realized simplices.
* `Papers.arxiv_2312_05376.NonSelfIntersecting` and
  `Papers.arxiv_2312_05376.collisionDistance`: non-self-intersection predicate and collision
  distance $\mathrm{CD}_\alpha(K)$.
* `Papers.arxiv_2312_05376.collisionDistance_sub_norm_le_updateVertexConfig`: single-vertex
  collision-distance perturbation bound.
* `Papers.arxiv_2312_05376.nonSelfIntersecting_of_norm_sub_lt`: multi-vertex collision-distance
  perturbation radius $\mathrm{CD}_\alpha(K) / \sqrt{|V|}$.
* `Papers.arxiv_2312_05376.exists_nonSelfIntersecting_realization`: main sufficient conditions
  for a non-self-intersecting realization with prescribed squared edge lengths.
* `Papers.arxiv_2312_05376.exists_nonSelfIntersecting_triangle_perturbation`: joint
  intended-domain witness on a non-degenerate triangle in $\mathbb{R}^2$.

## Source correspondence

Formalizes Section 3 (`\label{sec-self-intersection}`, lines 142–195) of Matthew Ellison,
*Realizing abstract simplicial complexes with specified edge lengths*, `arXiv:2312.05376v1`:

* Non-adjacent faces, $d_\alpha(\sigma_1, \sigma_2)$, $\mathrm{CD}_\alpha(\Sigma)$, and
  self-intersection iff $\mathrm{CD}_\alpha(\Sigma) = 0$ (lines 145–148) $\leftrightarrow$
  `NonAdjacent`, `simplexImage`, `simplexDistance`, `collisionDistance`, `NonSelfIntersecting`,
  and `nonSelfIntersecting_iff_collisionDistance_pos`.
* Single-vertex perturbation lemma (lines 149–169) $\leftrightarrow$
  `simplexDistance_le_simplexDistance_updateVertexConfig_add` and
  `collisionDistance_sub_norm_le_updateVertexConfig`.
* Multi-vertex perturbation lemma (lines 170–185) $\leftrightarrow$
  `collisionDistance_sub_sum_norm_le` and `nonSelfIntersecting_of_norm_sub_lt`.
* Main Theorem `\label{main}` (lines 187–195) $\leftrightarrow$
  `exists_nonSelfIntersecting_realization`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_05376

open scoped Papers.arxiv_2312_05376 RealInnerProductSpace

/-! ### Non-adjacent simplices and pairwise Euclidean simplex distance -/

section SimplexDistance

variable {V : Type*} {d : ℕ} {K : AbstractSimplicialComplex V}

/-- Two faces $\sigma_1, \sigma_2 \in K$ are non-adjacent when their vertex sets are disjoint. -/
def NonAdjacent (σ₁ σ₂ : TauCeti.SetLike.Face K) : Prop :=
  Disjoint σ₁.1 σ₂.1

@[simp, grind =]
theorem nonAdjacent_iff (σ₁ σ₂ : TauCeti.SetLike.Face K) :
    NonAdjacent σ₁ σ₂ ↔ Disjoint σ₁.1 σ₂.1 :=
  Iff.rfl

theorem NonAdjacent.symm {σ₁ σ₂ : TauCeti.SetLike.Face K} (h : NonAdjacent σ₁ σ₂) :
    NonAdjacent σ₂ σ₁ :=
  Disjoint.symm h

/-- The geometric realization in $\mathbb{R}^d$ of a face $\sigma \in K$ under vertex
configuration $\alpha$, defined as the convex hull of $\{\alpha(v) : v \in \sigma\}$. -/
def simplexImage (α : VertexConfig V d) (σ : TauCeti.SetLike.Face K) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (α '' (σ.1 : Set V))

theorem simplexImage_def (α : VertexConfig V d) (σ : TauCeti.SetLike.Face K) :
    simplexImage α σ = convexHull ℝ (α '' (σ.1 : Set V)) :=
  (rfl)

/-- Every realized simplex is convex. -/
theorem simplexImage_convex (α : VertexConfig V d) (σ : TauCeti.SetLike.Face K) :
    Convex ℝ (simplexImage α σ) :=
  convex_convexHull ℝ _

/-- Every realized simplex is nonempty. -/
theorem simplexImage_nonempty (α : VertexConfig V d) (σ : TauCeti.SetLike.Face K) :
    (simplexImage α σ).Nonempty := by
  obtain ⟨v, hv⟩ := K.isRelLowerSet_faces.prop_of_mem σ.2
  exact ⟨α v, subset_convexHull ℝ _ ⟨v, hv, rfl⟩⟩

/-- Every realized simplex is compact in $\mathbb{R}^d$. -/
theorem simplexImage_isCompact (α : VertexConfig V d) (σ : TauCeti.SetLike.Face K) :
    IsCompact (simplexImage α σ) :=
  ((σ.1.finite_toSet.image α).isCompact).convexHull

/-- Barycentric-coordinate characterization of membership in `simplexImage α σ`. -/
theorem mem_simplexImage_iff (α : VertexConfig V d) (σ : TauCeti.SetLike.Face K)
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ simplexImage α σ ↔
      ∃ w : V → ℝ, (∀ v ∈ σ.1, 0 ≤ w v) ∧ ∑ v ∈ σ.1, w v = 1 ∧ ∑ v ∈ σ.1, w v • α v = x := by
  classical
  constructor
  · intro hx
    have hx' : x ∈ convexHull ℝ ((σ.1.image α : Finset (EuclideanSpace ℝ (Fin d))) : Set _) := by
      simpa [simplexImage, Finset.coe_image] using hx
    obtain ⟨w', hw'0, hw'1, hw'x⟩ := Finset.mem_convexHull'.mp hx'
    let fib (v : V) : Finset V := σ.1.filter fun u ↦ α u = α v
    let w : V → ℝ := fun v ↦ w' (α v) / (fib v).card
    have hcard_pos {v : V} (hv : v ∈ σ.1) : (0 : ℝ) < (fib v).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩)
    have hfib_sum (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ σ.1.image α) :
        ∑ v ∈ σ.1 with α v = y, w v = w' y := by
      obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hy
      have hconst : ∀ v ∈ fib v₀, w v = w' (α v₀) / (fib v₀).card := by
        intro v hv
        have heq : α v = α v₀ := (Finset.mem_filter.mp hv).2
        simp [w, fib, heq]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel₀ _ (hcard_pos hv₀).ne']
    refine ⟨w, ?_, ?_, ?_⟩
    · intro v hv
      exact div_nonneg (hw'0 (α v) (Finset.mem_image_of_mem α hv)) (hcard_pos hv).le
    · rw [← Finset.sum_fiberwise_of_maps_to (g := α) (t := σ.1.image α)
        (fun v hv ↦ Finset.mem_image_of_mem α hv)]
      rw [Finset.sum_congr rfl hfib_sum, hw'1]
    · rw [← Finset.sum_fiberwise_of_maps_to (g := α) (t := σ.1.image α)
        (fun v hv ↦ Finset.mem_image_of_mem α hv)]
      have hfib_vec (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ σ.1.image α) :
          ∑ v ∈ σ.1 with α v = y, w v • α v = w' y • y := by
        have h1 : ∑ v ∈ σ.1 with α v = y, w v • α v =
            ∑ v ∈ σ.1 with α v = y, w v • y :=
          Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
        rw [h1, ← Finset.sum_smul, hfib_sum y hy]
      rw [Finset.sum_congr rfl hfib_vec, hw'x]
  · rintro ⟨w, hw0, hw1, hwx⟩
    refine mem_convexHull_of_exists_fintype (fun u : σ.1 ↦ w u.1) (fun u : σ.1 ↦ α u.1)
      (fun u ↦ hw0 u.1 u.2) ?_ (fun u ↦ ⟨u.1, u.2, rfl⟩) ?_
    · rw [Finset.sum_coe_sort]
      exact hw1
    · rw [Finset.sum_coe_sort (f := fun v ↦ w v • α v)]
      exact hwx

private def simplexDistSet (α : VertexConfig V d) (σ₁ σ₂ : TauCeti.SetLike.Face K) : Set ℝ :=
  { r : ℝ | ∃ x ∈ simplexImage α σ₁, ∃ y ∈ simplexImage α σ₂, dist x y = r }

private lemma simplexDistSet_nonempty (α : VertexConfig V d) (σ₁ σ₂ : TauCeti.SetLike.Face K) :
    (simplexDistSet α σ₁ σ₂).Nonempty := by
  obtain ⟨x, hx⟩ := simplexImage_nonempty α σ₁
  obtain ⟨y, hy⟩ := simplexImage_nonempty α σ₂
  exact ⟨dist x y, x, hx, y, hy, rfl⟩

private lemma simplexDistSet_bddBelow (α : VertexConfig V d) (σ₁ σ₂ : TauCeti.SetLike.Face K) :
    BddBelow (simplexDistSet α σ₁ σ₂) := by
  refine ⟨0, ?_⟩
  rintro r ⟨x, -, y, -, rfl⟩
  exact dist_nonneg

/-- The minimum Euclidean distance $d_\alpha(\sigma_1, \sigma_2)$ between the realizations of two
faces $\sigma_1, \sigma_2 \in K$ under $\alpha$. -/
noncomputable def simplexDistance (α : VertexConfig V d) (σ₁ σ₂ : TauCeti.SetLike.Face K) : ℝ :=
  sInf (simplexDistSet α σ₁ σ₂)

theorem simplexDistance_nonneg (α : VertexConfig V d) (σ₁ σ₂ : TauCeti.SetLike.Face K) :
    0 ≤ simplexDistance α σ₁ σ₂ :=
  le_csInf (simplexDistSet_nonempty α σ₁ σ₂) fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ dist_nonneg

theorem simplexDistance_le_dist (α : VertexConfig V d) {σ₁ σ₂ : TauCeti.SetLike.Face K}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ simplexImage α σ₁) (hy : y ∈ simplexImage α σ₂) :
    simplexDistance α σ₁ σ₂ ≤ dist x y :=
  csInf_le (simplexDistSet_bddBelow α σ₁ σ₂) ⟨x, hx, y, hy, rfl⟩

theorem le_simplexDistance_iff (α : VertexConfig V d) (σ₁ σ₂ : TauCeti.SetLike.Face K) {r : ℝ} :
    r ≤ simplexDistance α σ₁ σ₂ ↔
      ∀ x ∈ simplexImage α σ₁, ∀ y ∈ simplexImage α σ₂, r ≤ dist x y := by
  rw [simplexDistance, le_csInf_iff (simplexDistSet_bddBelow α σ₁ σ₂)
    (simplexDistSet_nonempty α σ₁ σ₂)]
  constructor
  · intro h x hx y hy
    exact h (dist x y) ⟨x, hx, y, hy, rfl⟩
  · rintro h _ ⟨x, hx, y, hy, rfl⟩
    exact h x hx y hy

/-- By compactness of realized simplices in $\mathbb{R}^d$, the infimum distance
$d_\alpha(\sigma_1, \sigma_2)$ is attained by a pair of points. -/
theorem exists_dist_eq_simplexDistance (α : VertexConfig V d) (σ₁ σ₂ : TauCeti.SetLike.Face K) :
    ∃ x ∈ simplexImage α σ₁, ∃ y ∈ simplexImage α σ₂,
      dist x y = simplexDistance α σ₁ σ₂ := by
  have hcomp : IsCompact ((simplexImage α σ₁) ×ˢ (simplexImage α σ₂)) :=
    (simplexImage_isCompact α σ₁).prod (simplexImage_isCompact α σ₂)
  have himg_eq :
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ dist p.1 p.2) ''
        ((simplexImage α σ₁) ×ˢ (simplexImage α σ₂)) = simplexDistSet α σ₁ σ₂ := by
    ext r
    simp only [Set.mem_image, Set.mem_prod, Prod.exists, simplexDistSet, Set.mem_ofPred_eq]
    tauto
  have hcomp_set : IsCompact (simplexDistSet α σ₁ σ₂) := by
    rw [← himg_eq]
    exact hcomp.image (continuous_fst.dist continuous_snd)
  exact hcomp_set.sInf_mem (simplexDistSet_nonempty α σ₁ σ₂)

/-- The distance $d_\alpha(\sigma_1, \sigma_2)$ is strictly positive if and only if the realized
simplices of $\sigma_1$ and $\sigma_2$ are disjoint. -/
theorem simplexDistance_pos_iff_disjoint (α : VertexConfig V d) (σ₁ σ₂ : TauCeti.SetLike.Face K) :
    0 < simplexDistance α σ₁ σ₂ ↔ Disjoint (simplexImage α σ₁) (simplexImage α σ₂) := by
  constructor
  · intro hpos
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hle := simplexDistance_le_dist α hx₁ hx₂
    rw [dist_self] at hle
    linarith
  · intro hdisj
    obtain ⟨x, hx, y, hy, hdist⟩ := exists_dist_eq_simplexDistance α σ₁ σ₂
    rw [← hdist, dist_pos]
    rintro rfl
    exact Set.disjoint_left.mp hdisj hx hy

/-- The distance $d_\alpha(\sigma_1, \sigma_2)$ vanishes if and only if the realized simplices
intersect. -/
theorem simplexDistance_eq_zero_iff_not_disjoint (α : VertexConfig V d)
    (σ₁ σ₂ : TauCeti.SetLike.Face K) :
    simplexDistance α σ₁ σ₂ = 0 ↔ ¬ Disjoint (simplexImage α σ₁) (simplexImage α σ₂) := by
  rw [← simplexDistance_pos_iff_disjoint]
  have hnonneg := simplexDistance_nonneg α σ₁ σ₂
  constructor <;> intro h <;> linarith

theorem simplexDistance_symm (α : VertexConfig V d) (σ₁ σ₂ : TauCeti.SetLike.Face K) :
    simplexDistance α σ₁ σ₂ = simplexDistance α σ₂ σ₁ := by
  refine le_antisymm ?_ ?_ <;>
  · rw [le_simplexDistance_iff]
    intro x hx y hy
    rw [dist_comm]
    exact simplexDistance_le_dist α hy hx

end SimplexDistance

/-! ### Collision distance, non-self-intersection, and embedded geometric complexes -/

section CollisionDistance

variable {V : Type*} {d : ℕ}

/-- A realization $\alpha$ of $K$ in $\mathbb{R}^d$ is non-self-intersecting when every pair of
non-adjacent faces has disjoint realized simplices. -/
def NonSelfIntersecting (K : AbstractSimplicialComplex V) (α : VertexConfig V d) : Prop :=
  ∀ σ₁ σ₂ : TauCeti.SetLike.Face K, NonAdjacent σ₁ σ₂ →
    Disjoint (simplexImage α σ₁) (simplexImage α σ₂)

/-- The finite set of pairs of non-adjacent faces of a finite abstract simplicial complex $K$. -/
noncomputable def nonAdjacentPairs [Finite V] (K : AbstractSimplicialComplex V) :
    Finset (TauCeti.SetLike.Face K × TauCeti.SetLike.Face K) := by
  classical
  have : Fintype (TauCeti.SetLike.Face K × TauCeti.SetLike.Face K) := Fintype.ofFinite _
  exact Finset.univ.filter fun p ↦ NonAdjacent p.1 p.2

@[simp]
theorem mem_nonAdjacentPairs [Finite V] (K : AbstractSimplicialComplex V)
    (p : TauCeti.SetLike.Face K × TauCeti.SetLike.Face K) :
    p ∈ nonAdjacentPairs K ↔ NonAdjacent p.1 p.2 := by
  classical
  simp [nonAdjacentPairs]

/-- If $V$ has at least two distinct vertices, then $K$ admits at least one pair of non-adjacent
faces (for instance, two distinct singleton vertices). -/
theorem nonAdjacentPairs_nonempty_of_nontrivial [Finite V] [Nontrivial V]
    (K : AbstractSimplicialComplex V) :
    (nonAdjacentPairs K).Nonempty := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  refine ⟨(⟨{u}, K.singleton_mem u⟩, ⟨{v}, K.singleton_mem v⟩), ?_⟩
  rw [mem_nonAdjacentPairs, nonAdjacent_iff]
  exact Finset.disjoint_singleton.mpr huv

private noncomputable def pairSimplexDist {K : AbstractSimplicialComplex V}
    (α : VertexConfig V d) (p : TauCeti.SetLike.Face K × TauCeti.SetLike.Face K) : ℝ :=
  simplexDistance α p.1 p.2

/-- The collision distance $\mathrm{CD}_\alpha(K)$ of a vertex configuration $\alpha$ is the
minimum Euclidean distance between realized simplices of non-adjacent faces of $K$ (and $0$ when
$K$ has no non-adjacent face pairs). -/
noncomputable def collisionDistance [Finite V] (K : AbstractSimplicialComplex V)
    (α : VertexConfig V d) : ℝ :=
  if h : (nonAdjacentPairs K).Nonempty then
    (nonAdjacentPairs K).inf' h (pairSimplexDist α)
  else 0

theorem collisionDistance_nonneg [Finite V] (K : AbstractSimplicialComplex V)
    (α : VertexConfig V d) :
    0 ≤ collisionDistance K α := by
  unfold collisionDistance
  split_ifs with h
  · rw [Finset.le_inf'_iff]
    intro p _
    exact simplexDistance_nonneg α p.1 p.2
  · exact le_rfl

theorem collisionDistance_le_simplexDistance [Finite V] (K : AbstractSimplicialComplex V)
    (α : VertexConfig V d) {σ₁ σ₂ : TauCeti.SetLike.Face K} (hadj : NonAdjacent σ₁ σ₂) :
    collisionDistance K α ≤ simplexDistance α σ₁ σ₂ := by
  have hmem : (σ₁, σ₂) ∈ nonAdjacentPairs K := (mem_nonAdjacentPairs K _).mpr hadj
  have hne : (nonAdjacentPairs K).Nonempty := ⟨(σ₁, σ₂), hmem⟩
  unfold collisionDistance
  split_ifs
  exact Finset.inf'_le (f := pairSimplexDist α) hmem

theorem le_collisionDistance_of_nonempty [Finite V] (K : AbstractSimplicialComplex V)
    (α : VertexConfig V d) (hne : (nonAdjacentPairs K).Nonempty) {r : ℝ}
    (hr : ∀ σ₁ σ₂ : TauCeti.SetLike.Face K, NonAdjacent σ₁ σ₂ → r ≤ simplexDistance α σ₁ σ₂) :
    r ≤ collisionDistance K α := by
  unfold collisionDistance
  split_ifs
  rw [Finset.le_inf'_iff]
  intro p hp
  exact hr p.1 p.2 ((mem_nonAdjacentPairs K p).mp hp)

/-- When $K$ has at least one pair of non-adjacent faces, $\alpha$ is non-self-intersecting if and
only if $\mathrm{CD}_\alpha(K) > 0$. -/
theorem nonSelfIntersecting_iff_collisionDistance_pos [Finite V]
    (K : AbstractSimplicialComplex V) (α : VertexConfig V d)
    (hne : (nonAdjacentPairs K).Nonempty) :
    NonSelfIntersecting K α ↔ 0 < collisionDistance K α := by
  constructor
  · intro hnsi
    unfold collisionDistance
    split_ifs
    rw [Finset.lt_inf'_iff]
    intro p hp
    exact (simplexDistance_pos_iff_disjoint α p.1 p.2).mpr
      (hnsi p.1 p.2 ((mem_nonAdjacentPairs K p).mp hp))
  · intro hpos σ₁ σ₂ hadj
    rw [← simplexDistance_pos_iff_disjoint]
    exact lt_of_lt_of_le hpos (collisionDistance_le_simplexDistance K α hadj)

/-- When $K$ has at least one pair of non-adjacent faces, $\alpha$ is self-intersecting if and
only if $\mathrm{CD}_\alpha(K) = 0$. -/
theorem not_nonSelfIntersecting_iff_collisionDistance_eq_zero [Finite V]
    (K : AbstractSimplicialComplex V) (α : VertexConfig V d)
    (hne : (nonAdjacentPairs K).Nonempty) :
    ¬ NonSelfIntersecting K α ↔ collisionDistance K α = 0 := by
  rw [nonSelfIntersecting_iff_collisionDistance_pos K α hne]
  have hnonneg := collisionDistance_nonneg K α
  constructor <;> intro h <;> linarith

private lemma sum_sdiff_add_sum_inter_self {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (s₁ s₂ : Finset α) (f : α → M) :
    (∑ v ∈ s₁ \ s₂, f v) + ∑ v ∈ s₁ ∩ s₂, f v = ∑ v ∈ s₁, f v := by
  rw [← Finset.sdiff_inter_self_left]
  exact Finset.sum_sdiff Finset.inter_subset_left

private lemma inter_simplexImage_subset_inter_face [DecidableEq V]
    {K : AbstractSimplicialComplex V} {α : VertexConfig V d} (hnsi : NonSelfIntersecting K α)
    (σ₁ σ₂ : TauCeti.SetLike.Face K) {x : EuclideanSpace ℝ (Fin d)}
    (hx₁ : x ∈ simplexImage α σ₁) (hx₂ : x ∈ simplexImage α σ₂) :
    ∃ hmem : σ₁.1 ∩ σ₂.1 ∈ K, x ∈ simplexImage α ⟨σ₁.1 ∩ σ₂.1, hmem⟩ := by
  classical
  obtain ⟨w₁, hw₁0, hw₁1, hw₁x⟩ := (mem_simplexImage_iff α σ₁).mp hx₁
  obtain ⟨w₂, hw₂0, hw₂1, hw₂x⟩ := (mem_simplexImage_iff α σ₂).mp hx₂
  let d₁ (v : V) : ℝ := max (w₁ v - w₂ v) 0
  let d₂ (v : V) : ℝ := max (w₂ v - w₁ v) 0
  let T₁ : Finset V := (σ₁.1 \ σ₂.1) ∪ ((σ₁.1 ∩ σ₂.1).filter fun v ↦ 0 < d₁ v)
  let T₂ : Finset V := (σ₂.1 \ σ₁.1) ∪ ((σ₁.1 ∩ σ₂.1).filter fun v ↦ 0 < d₂ v)
  let c₁ (v : V) : ℝ := if v ∈ σ₁.1 \ σ₂.1 then w₁ v else if v ∈ σ₁.1 ∩ σ₂.1 then d₁ v else 0
  let c₂ (v : V) : ℝ := if v ∈ σ₂.1 \ σ₁.1 then w₂ v else if v ∈ σ₁.1 ∩ σ₂.1 then d₂ v else 0
  have hc1_sdiff {v : V} (hv : v ∈ σ₁.1 \ σ₂.1) : c₁ v = w₁ v :=
    ite_eq_left_iff.mpr fun h ↦ (h hv).elim
  have hc1_inter {v : V} (hv : v ∈ σ₁.1 ∩ σ₂.1) : c₁ v = d₁ v := by
    have hnot : v ∉ σ₁.1 \ σ₂.1 := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hv).2
    dsimp only [c₁]
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), ite_eq_left_iff.mpr (fun h ↦ (h hv).elim)]
  have hc2_sdiff {v : V} (hv : v ∈ σ₂.1 \ σ₁.1) : c₂ v = w₂ v :=
    ite_eq_left_iff.mpr fun h ↦ (h hv).elim
  have hc2_inter {v : V} (hv : v ∈ σ₁.1 ∩ σ₂.1) : c₂ v = d₂ v := by
    have hnot : v ∉ σ₂.1 \ σ₁.1 := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hv).1
    dsimp only [c₂]
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), ite_eq_left_iff.mpr (fun h ↦ (h hv).elim)]
  have hd_sub (v : V) : w₁ v - d₁ v = w₂ v - d₂ v := by
    dsimp only [d₁, d₂]
    rcases le_total (w₁ v) (w₂ v) with hle | hle
    · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]
      ring
  have hsum_eq : ∑ v ∈ T₁, c₁ v = ∑ v ∈ T₂, c₂ v := by
    have hfilter1 :
        ∑ v ∈ (σ₁.1 ∩ σ₂.1).filter (fun v ↦ 0 < d₁ v), d₁ v = ∑ v ∈ σ₁.1 ∩ σ₂.1, d₁ v :=
      Finset.sum_filter_of_ne fun v _ hne ↦ by
        by_contra hle
        exact hne (le_antisymm (not_lt.mp hle) (le_max_right _ _))
    have hfilter2 :
        ∑ v ∈ (σ₁.1 ∩ σ₂.1).filter (fun v ↦ 0 < d₂ v), d₂ v = ∑ v ∈ σ₁.1 ∩ σ₂.1, d₂ v :=
      Finset.sum_filter_of_ne fun v _ hne ↦ by
        by_contra hle
        exact hne (le_antisymm (not_lt.mp hle) (le_max_right _ _))
    have h1 : ∑ v ∈ T₁, c₁ v = (∑ v ∈ σ₁.1 \ σ₂.1, w₁ v) + ∑ v ∈ σ₁.1 ∩ σ₂.1, d₁ v := by
      rw [Finset.sum_union (Finset.disjoint_left.mpr fun v hv1 hv2 ↦
        (Finset.mem_sdiff.mp hv1).2 (Finset.mem_inter.mp (Finset.mem_filter.mp hv2).1).2),
        Finset.sum_congr rfl (fun v hv ↦ hc1_sdiff hv),
        Finset.sum_congr rfl (fun v hv ↦ hc1_inter (Finset.mem_filter.mp hv).1), hfilter1]
    have h2 : ∑ v ∈ T₂, c₂ v = (∑ v ∈ σ₂.1 \ σ₁.1, w₂ v) + ∑ v ∈ σ₁.1 ∩ σ₂.1, d₂ v := by
      rw [Finset.sum_union (Finset.disjoint_left.mpr fun v hv1 hv2 ↦
        (Finset.mem_sdiff.mp hv1).2 (Finset.mem_inter.mp (Finset.mem_filter.mp hv2).1).1),
        Finset.sum_congr rfl (fun v hv ↦ hc2_sdiff hv),
        Finset.sum_congr rfl (fun v hv ↦ hc2_inter (Finset.mem_filter.mp hv).1), hfilter2]
    have hw1_split := sum_sdiff_add_sum_inter_self σ₁.1 σ₂.1 w₁
    have hw2_split := sum_sdiff_add_sum_inter_self σ₂.1 σ₁.1 w₂
    rw [Finset.inter_comm] at hw2_split
    have hI_diff : ∑ v ∈ σ₁.1 ∩ σ₂.1, (w₁ v - d₁ v) = ∑ v ∈ σ₁.1 ∩ σ₂.1, (w₂ v - d₂ v) :=
      Finset.sum_congr rfl fun v _ ↦ hd_sub v
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hI_diff
    linarith
  have hvec_eq : ∑ v ∈ T₁, c₁ v • α v = ∑ v ∈ T₂, c₂ v • α v := by
    have hfilter1 :
        ∑ v ∈ (σ₁.1 ∩ σ₂.1).filter (fun v ↦ 0 < d₁ v), d₁ v • α v =
          ∑ v ∈ σ₁.1 ∩ σ₂.1, d₁ v • α v :=
      Finset.sum_filter_of_ne fun v _ hne ↦ by
        by_contra hle
        have hd0 : d₁ v = 0 := le_antisymm (not_lt.mp hle) (le_max_right _ _)
        exact hne (by simp [hd0])
    have hfilter2 :
        ∑ v ∈ (σ₁.1 ∩ σ₂.1).filter (fun v ↦ 0 < d₂ v), d₂ v • α v =
          ∑ v ∈ σ₁.1 ∩ σ₂.1, d₂ v • α v :=
      Finset.sum_filter_of_ne fun v _ hne ↦ by
        by_contra hle
        have hd0 : d₂ v = 0 := le_antisymm (not_lt.mp hle) (le_max_right _ _)
        exact hne (by simp [hd0])
    have h1 : ∑ v ∈ T₁, c₁ v • α v =
        (∑ v ∈ σ₁.1 \ σ₂.1, w₁ v • α v) + ∑ v ∈ σ₁.1 ∩ σ₂.1, d₁ v • α v := by
      rw [Finset.sum_union (Finset.disjoint_left.mpr fun v hv1 hv2 ↦
        (Finset.mem_sdiff.mp hv1).2 (Finset.mem_inter.mp (Finset.mem_filter.mp hv2).1).2)]
      congr 1
      · exact Finset.sum_congr rfl fun v hv ↦ by rw [hc1_sdiff hv]
      · rw [Finset.sum_congr rfl (fun v hv ↦ by rw [hc1_inter (Finset.mem_filter.mp hv).1]),
          hfilter1]
    have h2 : ∑ v ∈ T₂, c₂ v • α v =
        (∑ v ∈ σ₂.1 \ σ₁.1, w₂ v • α v) + ∑ v ∈ σ₁.1 ∩ σ₂.1, d₂ v • α v := by
      rw [Finset.sum_union (Finset.disjoint_left.mpr fun v hv1 hv2 ↦
        (Finset.mem_sdiff.mp hv1).2 (Finset.mem_inter.mp (Finset.mem_filter.mp hv2).1).1)]
      congr 1
      · exact Finset.sum_congr rfl fun v hv ↦ by rw [hc2_sdiff hv]
      · rw [Finset.sum_congr rfl (fun v hv ↦ by rw [hc2_inter (Finset.mem_filter.mp hv).1]),
          hfilter2]
    have hw1_vec := sum_sdiff_add_sum_inter_self σ₁.1 σ₂.1 (fun v ↦ w₁ v • α v)
    have hw2_vec := sum_sdiff_add_sum_inter_self σ₂.1 σ₁.1 (fun v ↦ w₂ v • α v)
    rw [Finset.inter_comm] at hw2_vec
    have hI_vec : ∑ v ∈ σ₁.1 ∩ σ₂.1, (w₁ v - d₁ v) • α v =
        ∑ v ∈ σ₁.1 ∩ σ₂.1, (w₂ v - d₂ v) • α v :=
      Finset.sum_congr rfl fun v _ ↦ by rw [hd_sub v]
    simp_rw [sub_smul, Finset.sum_sub_distrib] at hI_vec
    rw [← hw1_vec] at hw₁x
    rw [← hw2_vec] at hw₂x
    rw [h1, h2]
    calc
      (∑ x ∈ σ₁.1 \ σ₂.1, w₁ x • α x) + ∑ x ∈ σ₁.1 ∩ σ₂.1, d₁ x • α x
        = x - ∑ x ∈ σ₁.1 ∩ σ₂.1, (w₁ x - d₁ x) • α x := by
            simp_rw [sub_smul, Finset.sum_sub_distrib]
            abel_nf
            rw [← hw₁x]
            abel
      _ = x - ∑ x ∈ σ₁.1 ∩ σ₂.1, (w₂ x - d₂ x) • α x := by
            simp_rw [sub_smul, Finset.sum_sub_distrib]
            rw [hI_vec]
      _ = (∑ x ∈ σ₂.1 \ σ₁.1, w₂ x • α x) + ∑ x ∈ σ₁.1 ∩ σ₂.1, d₂ x • α x := by
            simp_rw [sub_smul, Finset.sum_sub_distrib]
            abel_nf
            rw [← hw₂x]
            abel
  have hdisjT : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_union.mp hv1 with hvA | hvI1 <;>
      rcases Finset.mem_union.mp hv2 with hvB | hvI2
    · exact (Finset.mem_sdiff.mp hvA).2 (Finset.mem_sdiff.mp hvB).1
    · exact (Finset.mem_sdiff.mp hvA).2 (Finset.mem_inter.mp (Finset.mem_filter.mp hvI2).1).2
    · exact (Finset.mem_sdiff.mp hvB).2 (Finset.mem_inter.mp (Finset.mem_filter.mp hvI1).1).1
    · have hpos1 : 0 < w₁ v - w₂ v :=
        (lt_max_iff.mp (Finset.mem_filter.mp hvI1).2).resolve_right (lt_irrefl 0)
      have hpos2 : 0 < w₂ v - w₁ v :=
        (lt_max_iff.mp (Finset.mem_filter.mp hvI2).2).resolve_right (lt_irrefl 0)
      linarith
  have hc1_nonneg : ∀ v, 0 ≤ c₁ v := by
    intro v
    dsimp only [c₁]
    split_ifs with hv1 hv2
    · exact hw₁0 v (Finset.sdiff_subset hv1)
    · exact le_max_right _ _
    · exact le_rfl
  have hc2_nonneg : ∀ v, 0 ≤ c₂ v := by
    intro v
    dsimp only [c₂]
    split_ifs with hv1 hv2
    · exact hw₂0 v (Finset.sdiff_subset hv1)
    · exact le_max_right _ _
    · exact le_rfl
  have hS_zero : ∑ v ∈ T₁, c₁ v = 0 := by
    by_contra hSne
    have hSpos : 0 < ∑ v ∈ T₁, c₁ v :=
      lt_of_le_of_ne (Finset.sum_nonneg fun v _ ↦ hc1_nonneg v) (Ne.symm hSne)
    have hT1_ne : T₁.Nonempty := by
      by_contra hT1e
      rw [Finset.not_nonempty_iff_eq_empty] at hT1e
      simp [hT1e] at hSpos
    have hT2_ne : T₂.Nonempty := by
      by_contra hT2e
      rw [Finset.not_nonempty_iff_eq_empty] at hT2e
      rw [hsum_eq, hT2e, Finset.sum_empty] at hSpos
      exact lt_irrefl 0 hSpos
    have hT1_sub : T₁ ⊆ σ₁.1 := Finset.union_subset Finset.sdiff_subset
      ((Finset.filter_subset _ _).trans Finset.inter_subset_left)
    have hT2_sub : T₂ ⊆ σ₂.1 := Finset.union_subset Finset.sdiff_subset
      ((Finset.filter_subset _ _).trans Finset.inter_subset_right)
    let τ₁ : TauCeti.SetLike.Face K := ⟨T₁, (K.isRelLowerSet_faces σ₁.2).2 hT1_sub hT1_ne⟩
    let τ₂ : TauCeti.SetLike.Face K := ⟨T₂, (K.isRelLowerSet_faces σ₂.2).2 hT2_sub hT2_ne⟩
    set S := ∑ v ∈ T₁, c₁ v
    let p : EuclideanSpace ℝ (Fin d) := ∑ v ∈ T₁, (c₁ v / S) • α v
    have hp1 : p ∈ simplexImage α τ₁ := by
      refine (mem_simplexImage_iff α τ₁).mpr ⟨fun v ↦ c₁ v / S,
        fun v _ ↦ div_nonneg (hc1_nonneg v) hSpos.le, ?_, rfl⟩
      rw [← Finset.sum_div, div_self hSpos.ne']
    have hp2 : p ∈ simplexImage α τ₂ := by
      refine (mem_simplexImage_iff α τ₂).mpr ⟨fun v ↦ c₂ v / S,
        fun v _ ↦ div_nonneg (hc2_nonneg v) hSpos.le, ?_, ?_⟩
      · rw [← Finset.sum_div, ← hsum_eq, div_self hSpos.ne']
      · dsimp only [τ₂, p]
        simp_rw [div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
        rw [← hvec_eq]
    exact Set.disjoint_left.mp (hnsi τ₁ τ₂ hdisjT) hp1 hp2
  have hc1_zero : ∀ v ∈ T₁, c₁ v = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hc1_nonneg v).mp hS_zero
  have hw1_sdiff_zero : ∀ v ∈ σ₁.1 \ σ₂.1, w₁ v = 0 := by
    intro v hv
    have h := hc1_zero v (Finset.mem_union_left _ hv)
    rwa [hc1_sdiff hv] at h
  have hI_sum1 : ∑ v ∈ σ₁.1 ∩ σ₂.1, w₁ v = 1 := by
    have hsplit := sum_sdiff_add_sum_inter_self σ₁.1 σ₂.1 w₁
    have h0 : ∑ v ∈ σ₁.1 \ σ₂.1, w₁ v = 0 := Finset.sum_eq_zero hw1_sdiff_zero
    linarith
  have hI_ne : (σ₁.1 ∩ σ₂.1).Nonempty := by
    by_contra hIe
    rw [Finset.not_nonempty_iff_eq_empty] at hIe
    simp [hIe] at hI_sum1
  have hmem : σ₁.1 ∩ σ₂.1 ∈ K :=
    (K.isRelLowerSet_faces σ₁.2).2 Finset.inter_subset_left hI_ne
  refine ⟨hmem, (mem_simplexImage_iff α ⟨σ₁.1 ∩ σ₂.1, hmem⟩).mpr ⟨w₁, ?_, hI_sum1, ?_⟩⟩
  · intro v hv
    exact hw₁0 v (Finset.inter_subset_left hv)
  · have hsplit := sum_sdiff_add_sum_inter_self σ₁.1 σ₂.1 (fun v ↦ w₁ v • α v)
    have h0 : ∑ v ∈ σ₁.1 \ σ₂.1, w₁ v • α v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by simp [hw1_sdiff_zero v hv]
    rw [h0, zero_add] at hsplit
    exact hsplit.trans hw₁x

/-- Bridge to Mathlib's `Geometry.SimplicialComplex`: if $\alpha$ is injective on vertices, every
face of $K$ has affinely independent vertices, and $\alpha$ is non-self-intersecting, then the
image faces form a genuine embedded geometric simplicial complex in $\mathbb{R}^d$. -/
def toGeometrySimplicialComplex [DecidableEq V] (K : AbstractSimplicialComplex V)
    (α : VertexConfig V d) (hinj : Function.Injective α)
    (hindep : ∀ σ : TauCeti.SetLike.Face K,
      AffineIndependent ℝ (fun v : σ.1 ↦ α v.1))
    (hnsi : NonSelfIntersecting K α) :
    Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact Geometry.SimplicialComplex.ofErase
    { s : Finset (EuclideanSpace ℝ (Fin d)) |
        s = ∅ ∨ ∃ σ : TauCeti.SetLike.Face K, σ.1.image α.ofLp = s }
    (by
      rintro s (rfl | ⟨σ, rfl⟩)
      · exact affineIndependent_of_subsingleton ℝ _
      · let e : σ.1 ≃ (σ.1.image α.ofLp) :=
          (Equiv.Set.image α.ofLp (σ.1 : Set V) hinj).trans
            (Equiv.subtypeEquivRight fun y ↦ by simp)
        have hcomp : ((fun v : σ.1 ↦ α.ofLp v.1) ∘ e.symm) = Subtype.val := by
          funext y
          obtain ⟨v, hv, hvy⟩ := Finset.mem_image.mp y.2
          have he : e ⟨v, hv⟩ = y := Subtype.ext hvy
          have hsymm : e.symm y = ⟨v, hv⟩ := e.symm_apply_eq.mpr he.symm
          simp [hsymm, hvy]
        rw [← hcomp]
        exact (hindep σ).comp_embedding e.symm.toEmbedding)
    (by
      rintro s t hts (rfl | ⟨σ, rfl⟩)
      · exact Or.inl (Finset.subset_empty.mp hts)
      · rcases t.eq_empty_or_nonempty with rfl | htne
        · exact Or.inl rfl
        · right
          let τ : Finset V := σ.1.filter fun v ↦ α.ofLp v ∈ t
          have hτ_sub : τ ⊆ σ.1 := Finset.filter_subset _ _
          have hτ_img : τ.image α.ofLp = t := by
            ext y
            rw [Finset.mem_image]
            constructor
            · rintro ⟨v, hvτ, rfl⟩
              exact (Finset.mem_filter.mp hvτ).2
            · intro hyt
              obtain ⟨v, hvσ, rfl⟩ := Finset.mem_image.mp (hts hyt)
              exact ⟨v, Finset.mem_filter.mpr ⟨hvσ, hyt⟩, rfl⟩
          have hτ_ne : τ.Nonempty := by
            by_contra hτe
            rw [Finset.not_nonempty_iff_eq_empty] at hτe
            rw [hτe, Finset.image_empty] at hτ_img
            exact htne.ne_empty hτ_img.symm
          exact ⟨⟨τ, (K.isRelLowerSet_faces σ.2).2 hτ_sub hτ_ne⟩, hτ_img⟩)
    (by
      rintro s₁ (rfl | ⟨σ₁, rfl⟩) s₂ (rfl | ⟨σ₂, rfl⟩) x ⟨hx₁, hx₂⟩
      · simp at hx₁
      · simp at hx₁
      · simp at hx₂
      · have h1 : x ∈ simplexImage α σ₁ := by simpa [simplexImage, Finset.coe_image] using hx₁
        have h2 : x ∈ simplexImage α σ₂ := by simpa [simplexImage, Finset.coe_image] using hx₂
        obtain ⟨hmem, hx12⟩ := inter_simplexImage_subset_inter_face hnsi σ₁ σ₂ h1 h2
        have hsub : ((σ₁.1 ∩ σ₂.1).image α : Set (EuclideanSpace ℝ (Fin d))) ⊆
            (σ₁.1.image α : Set (EuclideanSpace ℝ (Fin d))) ∩
              (σ₂.1.image α : Set (EuclideanSpace ℝ (Fin d))) := by
          rw [← Finset.coe_inter]
          exact Finset.coe_subset.mpr (Finset.image_inter_subset α.ofLp σ₁.1 σ₂.1)
        have hx12' : x ∈ convexHull ℝ ((σ₁.1 ∩ σ₂.1).image α : Set (EuclideanSpace ℝ (Fin d))) := by
          simpa [simplexImage, Finset.coe_image] using hx12
        exact convexHull_mono hsub hx12')

end CollisionDistance

/-! ### Single-vertex and multi-vertex collision-distance perturbation bounds -/

section CollisionPerturbation

variable {V : Type*} {d : ℕ}

private lemma simplexImage_updateVertexConfig_of_notMem {K : AbstractSimplicialComplex V}
    (α : VertexConfig V d) {v : V} (p : EuclideanSpace ℝ (Fin d))
    {σ : TauCeti.SetLike.Face K} (hv : v ∉ σ.1) :
    simplexImage (updateVertexConfig α v p) σ = simplexImage α σ := by
  simp only [simplexImage]
  congr 1
  ext y
  simp only [Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
    exact ⟨u, hu, (updateVertexConfig_of_ne α p huv).symm⟩
  · rintro ⟨u, hu, rfl⟩
    have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
    exact ⟨u, hu, updateVertexConfig_of_ne α p huv⟩

/-- Moving a single vertex $v$ from $\alpha(v)$ to $p$ decreases the distance between two
non-adjacent simplices $\sigma_1, \sigma_2$ by at most $\|p - \alpha(v)\|$. -/
theorem simplexDistance_le_simplexDistance_updateVertexConfig_add
    {K : AbstractSimplicialComplex V} (α : VertexConfig V d) (v : V)
    (p : EuclideanSpace ℝ (Fin d)) {σ₁ σ₂ : TauCeti.SetLike.Face K}
    (hadj : NonAdjacent σ₁ σ₂) :
    simplexDistance α σ₁ σ₂ ≤
      simplexDistance (updateVertexConfig α v p) σ₁ σ₂ + ‖p - α v‖ := by
  classical
  have hsingle {τ₁ τ₂ : TauCeti.SetLike.Face K} (hv₂ : v ∉ τ₂.1) :
      simplexDistance α τ₁ τ₂ ≤
        simplexDistance (updateVertexConfig α v p) τ₁ τ₂ + ‖p - α v‖ := by
    obtain ⟨xStar, hxStar, yStar, hyStar, hdist⟩ :=
      exists_dist_eq_simplexDistance (updateVertexConfig α v p) τ₁ τ₂
    have hy : yStar ∈ simplexImage α τ₂ := by
      rwa [simplexImage_updateVertexConfig_of_notMem α p hv₂] at hyStar
    obtain ⟨w, hw0, hw1, hwxStar⟩ :=
      (mem_simplexImage_iff (updateVertexConfig α v p) τ₁).mp hxStar
    let x : EuclideanSpace ℝ (Fin d) := ∑ u ∈ τ₁.1, w u • α u
    have hx : x ∈ simplexImage α τ₁ := (mem_simplexImage_iff α τ₁).mpr ⟨w, hw0, hw1, rfl⟩
    have hdiff : xStar - x = if v ∈ τ₁.1 then w v • (p - α v) else 0 := by
      rw [← hwxStar]
      dsimp only [x]
      rw [← Finset.sum_sub_distrib]
      by_cases hv₁ : v ∈ τ₁.1
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hv₁).elim), Finset.sum_eq_single v]
        · simp [smul_sub]
        · intro u _ huv
          simp [huv]
        · intro h
          exact (h hv₁).elim
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hv₁ h).elim)]
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have huv : u ≠ v := fun h ↦ hv₁ (h ▸ hu)
        simp [huv]
    have hdist_x : dist x xStar ≤ ‖p - α v‖ := by
      rw [dist_comm, dist_eq_norm, hdiff]
      split_ifs with hv₁
      · rw [norm_smul, Real.norm_of_nonneg (hw0 v hv₁)]
        have hwv_le : w v ≤ 1 := by
          rw [← hw1]
          exact Finset.single_le_sum (fun u hu ↦ hw0 u hu) hv₁
        exact mul_le_of_le_one_left (norm_nonneg _) hwv_le
      · rw [norm_zero]
        exact norm_nonneg _
    calc
      simplexDistance α τ₁ τ₂ ≤ dist x yStar := simplexDistance_le_dist α hx hy
      _ ≤ dist x xStar + dist xStar yStar := dist_triangle x xStar yStar
      _ ≤ ‖p - α v‖ + simplexDistance (updateVertexConfig α v p) τ₁ τ₂ := by
          linarith [hdist_x, hdist]
      _ = simplexDistance (updateVertexConfig α v p) τ₁ τ₂ + ‖p - α v‖ := add_comm _ _
  by_cases hv₂ : v ∈ σ₂.1
  · have hv₁ : v ∉ σ₁.1 := fun h ↦ Finset.disjoint_left.mp hadj h hv₂
    rw [simplexDistance_symm α σ₁ σ₂,
      simplexDistance_symm (updateVertexConfig α v p) σ₁ σ₂]
    exact hsingle hv₁
  · exact hsingle hv₂

/-- Single-vertex collision-distance perturbation bound: moving vertex $v$ from $\alpha(v)$ to $p$
satisfies $\mathrm{CD}_{\alpha[v \mapsto p]}(K) \ge \mathrm{CD}_\alpha(K) - \|p - \alpha(v)\|$. -/
theorem collisionDistance_sub_norm_le_updateVertexConfig [Finite V]
    (K : AbstractSimplicialComplex V) (α : VertexConfig V d) (v : V)
    (p : EuclideanSpace ℝ (Fin d)) :
    collisionDistance K α - ‖p - α v‖ ≤
      collisionDistance K (updateVertexConfig α v p) := by
  by_cases hne : (nonAdjacentPairs K).Nonempty
  · refine le_collisionDistance_of_nonempty K (updateVertexConfig α v p) hne fun σ₁ σ₂ hadj ↦ ?_
    have h1 := collisionDistance_le_simplexDistance K α hadj
    have h2 := simplexDistance_le_simplexDistance_updateVertexConfig_add α v p hadj
    linarith
  · simp [collisionDistance, hne, norm_nonneg]

private noncomputable def patchConfig (α αStar : VertexConfig V d) (s : Finset V) :
    VertexConfig V d := by
  classical
  exact WithLp.toLp 2 fun v : V ↦ if v ∈ s then αStar v else α v

private lemma patchConfig_empty (α αStar : VertexConfig V d) :
    patchConfig α αStar ∅ = α := by
  ext v j
  simp [patchConfig]

private lemma patchConfig_univ [Fintype V] (α αStar : VertexConfig V d) :
    patchConfig α αStar Finset.univ = αStar := by
  ext v j
  simp [patchConfig]

private lemma patchConfig_insert [DecidableEq V] (α αStar : VertexConfig V d)
    {s : Finset V} {v : V} (hv : v ∉ s) :
    patchConfig α αStar (insert v s) =
      updateVertexConfig (patchConfig α αStar s) v (αStar v) := by
  ext w j
  rcases eq_or_ne w v with rfl | hwv
  · simp [patchConfig]
  · simp [patchConfig, hwv]

private lemma patchConfig_apply_of_notMem (α αStar : VertexConfig V d)
    {s : Finset V} {v : V} (hv : v ∉ s) :
    patchConfig α αStar s v = α v := by
  classical
  simp [patchConfig, hv]

/-- Multi-vertex collision-distance perturbation bound: changing $\alpha$ to $\alpha^*$ satisfies
$\mathrm{CD}_{\alpha^*}(K) \ge \mathrm{CD}_\alpha(K) -
\sum_{v \in V} \|\alpha^*(v) - \alpha(v)\|$. -/
theorem collisionDistance_sub_sum_norm_le [Fintype V] (K : AbstractSimplicialComplex V)
    (α αStar : VertexConfig V d) :
    collisionDistance K α - ∑ v : V, ‖αStar v - α v‖ ≤ collisionDistance K αStar := by
  classical
  have hfin (s : Finset V) :
      collisionDistance K α - ∑ v ∈ s, ‖αStar v - α v‖ ≤
        collisionDistance K (patchConfig α αStar s) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, sub_zero, patchConfig_empty]
    | @insert v s hv ih =>
      rw [Finset.sum_insert hv, patchConfig_insert α αStar hv]
      have hstep := collisionDistance_sub_norm_le_updateVertexConfig K
        (patchConfig α αStar s) v (αStar v)
      rw [patchConfig_apply_of_notMem α αStar hv] at hstep
      linarith
  simpa [patchConfig_univ] using hfin Finset.univ

/-- Cauchy–Schwarz bound
$\sum_{v \in V} \|\alpha^*(v) - \alpha(v)\| \le \sqrt{|V|} \|\alpha^* - \alpha\|$. -/
theorem sum_norm_sub_le_sqrt_card_mul_norm [Fintype V] (α αStar : VertexConfig V d) :
    ∑ v : V, ‖αStar v - α v‖ ≤ Real.sqrt (Fintype.card V) * ‖αStar - α‖ := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset V)
    (fun _ : V ↦ (1 : ℝ)) (fun v : V ↦ ‖αStar v - α v‖)
  have h1 : ∑ _v : V, (1 : ℝ) ^ 2 = (Fintype.card V : ℝ) := by simp
  have h2 : ∑ v : V, ‖αStar v - α v‖ ^ 2 = ‖αStar - α‖ ^ 2 := by
    symm
    exact PiLp.norm_sq_eq_of_L2 _ (αStar - α)
  rw [h1, h2, Real.sqrt_sq (norm_nonneg _)] at hcs
  simpa using hcs

/-- If $\alpha$ is non-self-intersecting and
$\|\alpha^* - \alpha\| < \mathrm{CD}_\alpha(K) / \sqrt{|V|}$,
then $\alpha^*$ is also non-self-intersecting. -/
theorem nonSelfIntersecting_of_norm_sub_lt [Fintype V] (K : AbstractSimplicialComplex V)
    {α αStar : VertexConfig V d}
    (hdist : ‖αStar - α‖ < collisionDistance K α / Real.sqrt (Fintype.card V)) :
    NonSelfIntersecting K αStar := by
  have hcd_pos : 0 < collisionDistance K α := by
    by_contra hle
    have hcd0 : collisionDistance K α = 0 :=
      le_antisymm (not_lt.mp hle) (collisionDistance_nonneg K α)
    rw [hcd0, zero_div] at hdist
    exact not_lt_of_ge (norm_nonneg _) hdist
  have hV_pos : 0 < Real.sqrt (Fintype.card V) := by
    by_contra hVle
    have hV0 : Real.sqrt (Fintype.card V) = 0 :=
      le_antisymm (not_lt.mp hVle) (Real.sqrt_nonneg _)
    rw [hV0, div_zero] at hdist
    exact not_lt_of_ge (norm_nonneg _) hdist
  have hne : (nonAdjacentPairs K).Nonempty := by
    by_contra hemp
    simp [collisionDistance, hemp] at hcd_pos
  have hmul : Real.sqrt (Fintype.card V) * ‖αStar - α‖ < collisionDistance K α := by
    rw [mul_comm]
    exact (lt_div_iff₀ hV_pos).mp hdist
  have hsum := sum_norm_sub_le_sqrt_card_mul_norm α αStar
  have hcd_star := collisionDistance_sub_sum_norm_le K α αStar
  rw [nonSelfIntersecting_iff_collisionDistance_pos K αStar hne]
  linarith

end CollisionPerturbation

/-! ### Main existence theorem for non-self-intersecting realizations -/

section MainTheorem

variable {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V) (d : ℕ)

/-- Main theorem: sufficient conditions for the existence of a
non-self-intersecting vertex configuration $\alpha^* \in (\mathbb{R}^d)^V$ realizing prescribed
squared edge lengths $l^2_* \in \mathbb{R}^{E(K)}$ from an initial non-self-intersecting
configuration $\alpha$:
1. $|E(K)| \le d|V|$,
2. $\sigma_{\min} = \sigma_{\min}(Dl^2(\alpha)) > 0$,
3. $\rho = \|l^2_* - l^2(\alpha)\| < \sigma_{\min}^2 / (16\sqrt{|E(K)|})$,
4. $\frac{\sigma_{\min} - \sqrt{\sigma_{\min}^2 - 16\rho\sqrt{|E(K)|}}}{8\sqrt{|E(K)|}} <
   \frac{1}{\sqrt{|V|}} \mathrm{CD}_\alpha(K)$. -/
theorem exists_nonSelfIntersecting_realization (α : VertexConfig V d) (lSqStar : EdgeSpace K)
    (_hnsi : NonSelfIntersecting K α)
    (hdim : Fintype.card (K.RealizationCell 1) ≤ d * Fintype.card V)
    (hσ : 0 < minSingularValue (edgeSqLengthDeriv K d α).toLinearMap)
    (hρ : ‖lSqStar - edgeSqLengthMap K d α‖ <
      minSingularValue (edgeSqLengthDeriv K d α).toLinearMap ^ 2 /
        (16 * Real.sqrt (Fintype.card (K.RealizationCell 1))))
    (hcd : (minSingularValue (edgeSqLengthDeriv K d α).toLinearMap -
        Real.sqrt (minSingularValue (edgeSqLengthDeriv K d α).toLinearMap ^ 2 -
          16 * ‖lSqStar - edgeSqLengthMap K d α‖ *
            Real.sqrt (Fintype.card (K.RealizationCell 1)))) /
        (8 * Real.sqrt (Fintype.card (K.RealizationCell 1))) <
      (1 / Real.sqrt (Fintype.card V)) * collisionDistance K α) :
    ∃ αStar : VertexConfig V d,
      edgeSqLengthMap K d αStar = lSqStar ∧ NonSelfIntersecting K αStar := by
  obtain ⟨αStar, hlen, hnorm⟩ := exists_realization_norm_sub_le K d α lSqStar hdim hσ hρ
  refine ⟨αStar, hlen, nonSelfIntersecting_of_norm_sub_lt K (α := α) ?_⟩
  have hlt : ‖αStar - α‖ < (1 / Real.sqrt (Fintype.card V)) * collisionDistance K α :=
    lt_of_le_of_lt hnorm hcd
  simpa [one_div, div_eq_inv_mul, mul_comm] using hlt

end MainTheorem

/-! ### Joint intended-domain non-vacuity witness on a non-degenerate 2D triangle -/

section SanityWitness

/-- The full $2$-simplex on three vertices `Fin 3`. -/
noncomputable def triComplex : AbstractSimplicialComplex (Fin 3) := ⊤

/-- Standard right-triangle vertex configuration $(0,0), (1,0), (0,1)$ in $\mathbb{R}^2$. -/
noncomputable def triInitConfig : VertexConfig (Fin 3) 2 :=
  WithLp.toLp 2 fun v : Fin 3 ↦
    WithLp.toLp 2 fun i : Fin 2 ↦
      if v = 1 ∧ i = 0 then (1 : ℝ) else if v = 2 ∧ i = 1 then (1 : ℝ) else 0

private lemma card_triComplex_edges :
    Fintype.card (triComplex.RealizationCell 1) = 3 := by
  have hbij : Fintype.card (triComplex.RealizationCell 1) =
      Fintype.card { s : Finset (Fin 3) // s.card = 2 } := by
    refine Fintype.card_congr
      { toFun := fun e ↦ ⟨e.1.1, e.2⟩
        invFun := fun s ↦
          ⟨⟨s.1, by simp [triComplex, TauCeti.AbstractSimplicialComplex.mem_top_iff,
            Finset.card_pos.mp (s.2 ▸ Nat.zero_lt_two)]⟩, s.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hbij, Fintype.card_subtype]
  decide

private lemma triInitConfig_simplexDistance_ge_half
    {σ₁ σ₂ : TauCeti.SetLike.Face triComplex} (hadj : NonAdjacent σ₁ σ₂) :
    (1 / 2 : ℝ) ≤ simplexDistance triInitConfig σ₁ σ₂ := by
  rw [le_simplexDistance_iff]
  intro x hx y hy
  obtain ⟨w₁, hw₁0, hw₁1, rfl⟩ := (mem_simplexImage_iff triInitConfig σ₁).mp hx
  obtain ⟨w₂, hw₂0, hw₂1, rfl⟩ := (mem_simplexImage_iff triInitConfig σ₂).mp hy
  let u (v : Fin 3) : ℝ := if v ∈ σ₁.1 then w₁ v else 0
  let z (v : Fin 3) : ℝ := if v ∈ σ₂.1 then w₂ v else 0
  have hu0 : ∀ v, 0 ≤ u v := fun v ↦ by
    dsimp only [u]; split_ifs with hv
    · exact hw₁0 v hv
    · exact le_rfl
  have hz0 : ∀ v, 0 ≤ z v := fun v ↦ by
    dsimp only [z]; split_ifs with hv
    · exact hw₂0 v hv
    · exact le_rfl
  have hu1 : u 0 + u 1 + u 2 = 1 := by
    have h := Fin.sum_univ_three u
    have hs : ∑ v : Fin 3, u v = ∑ v ∈ σ₁.1, w₁ v := by
      rw [← Finset.sum_subset (Finset.subset_univ σ₁.1)]
      · refine Finset.sum_congr rfl fun v hv ↦ by simp [u, hv]
      · intro v _ hv; simp [u, hv]
    linarith
  have hz1 : z 0 + z 1 + z 2 = 1 := by
    have h := Fin.sum_univ_three z
    have hs : ∑ v : Fin 3, z v = ∑ v ∈ σ₂.1, w₂ v := by
      rw [← Finset.sum_subset (Finset.subset_univ σ₂.1)]
      · refine Finset.sum_congr rfl fun v hv ↦ by simp [z, hv]
      · intro v _ hv; simp [z, hv]
    linarith
  have hdisj (v : Fin 3) : u v = 0 ∨ z v = 0 := by
    by_cases hv1 : v ∈ σ₁.1
    · right
      have hv2 : v ∉ σ₂.1 := Finset.disjoint_left.mp hadj hv1
      simp [z, hv2]
    · left
      simp [u, hv1]
  have hc0 : (∑ v ∈ σ₁.1, w₁ v • triInitConfig v) 0 - (∑ v ∈ σ₂.1, w₂ v • triInitConfig v) 0 =
      u 1 - z 1 := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : ∑ v ∈ σ₁.1, w₁ v * triInitConfig v 0 = ∑ v : Fin 3, u v * triInitConfig v 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ σ₁.1)]
      · refine Finset.sum_congr rfl fun v hv ↦ by simp [u, hv]
      · intro v _ hv; simp [u, hv]
    have h2 : ∑ v ∈ σ₂.1, w₂ v * triInitConfig v 0 = ∑ v : Fin 3, z v * triInitConfig v 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ σ₂.1)]
      · refine Finset.sum_congr rfl fun v hv ↦ by simp [z, hv]
      · intro v _ hv; simp [z, hv]
    rw [h1, h2, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [triInitConfig]
  have hc1 : (∑ v ∈ σ₁.1, w₁ v • triInitConfig v) 1 - (∑ v ∈ σ₂.1, w₂ v • triInitConfig v) 1 =
      u 2 - z 2 := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : ∑ v ∈ σ₁.1, w₁ v * triInitConfig v 1 = ∑ v : Fin 3, u v * triInitConfig v 1 := by
      rw [← Finset.sum_subset (Finset.subset_univ σ₁.1)]
      · refine Finset.sum_congr rfl fun v hv ↦ by simp [u, hv]
      · intro v _ hv; simp [u, hv]
    have h2 : ∑ v ∈ σ₂.1, w₂ v * triInitConfig v 1 = ∑ v : Fin 3, z v * triInitConfig v 1 := by
      rw [← Finset.sum_subset (Finset.subset_univ σ₂.1)]
      · refine Finset.sum_congr rfl fun v hv ↦ by simp [z, hv]
      · intro v _ hv; simp [z, hv]
    rw [h1, h2, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [triInitConfig]
  have hsq_ge : (1 / 2 : ℝ) ≤ (u 1 - z 1) ^ 2 + (u 2 - z 2) ^ 2 := by
    rcases hdisj 0 with hu0_eq | hz0_eq
    · rcases hdisj 1 with hu1_eq | hz1_eq <;> rcases hdisj 2 with hu2_eq | hz2_eq
      · linarith [hu1, hu0_eq, hu1_eq, hu2_eq]
      · nlinarith [hu1, hz1, hu0_eq, hu1_eq, hz2_eq, hu0 0, hu0 1, hu0 2, hz0 0, hz0 1, hz0 2]
      · nlinarith [hu1, hz1, hu0_eq, hz1_eq, hu2_eq, hu0 0, hu0 1, hu0 2, hz0 0, hz0 1, hz0 2]
      · simp only [hu0_eq, hz1_eq, hz2_eq, zero_add, sub_zero] at hu1 ⊢
        nlinarith [hu1, sq_nonneg (u 1 - u 2)]
    · rcases hdisj 1 with hu1_eq | hz1_eq <;> rcases hdisj 2 with hu2_eq | hz2_eq
      · simp only [hz0_eq, hu1_eq, hu2_eq, zero_add, zero_sub, neg_sq] at hz1 ⊢
        nlinarith [hz1, sq_nonneg (z 1 - z 2)]
      · nlinarith [hu1, hz1, hz0_eq, hu1_eq, hz2_eq, hu0 0, hu0 1, hu0 2, hz0 0, hz0 1, hz0 2]
      · nlinarith [hu1, hz1, hz0_eq, hz1_eq, hu2_eq, hu0 0, hu0 1, hu0 2, hz0 0, hz0 1, hz0 2]
      · linarith [hz1, hz0_eq, hz1_eq, hz2_eq]
  have hnorm_sq : (1 / 4 : ℝ) ≤ dist (∑ v ∈ σ₁.1, w₁ v • triInitConfig v)
      (∑ v ∈ σ₂.1, w₂ v • triInitConfig v) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply,
      PiLp.sub_apply, hc0, hc1]
    linarith
  nlinarith [dist_nonneg (x := ∑ v ∈ σ₁.1, w₁ v • triInitConfig v)
    (y := ∑ v ∈ σ₂.1, w₂ v • triInitConfig v)]

private lemma triInitConfig_minSingularValue_ge_two :
    (2 : ℝ) ≤ minSingularValue (edgeSqLengthDeriv triComplex 2 triInitConfig).toLinearMap := by
  set A := (edgeSqLengthDeriv triComplex 2 triInitConfig).toLinearMap
  have hfinE : Module.finrank ℝ (EdgeSpace triComplex) = 3 := by
    rw [finrank_edgeSpace, card_triComplex_edges]
  have hfinV : Module.finrank ℝ (VertexConfig (Fin 3) 2) = 6 := by
    rw [finrank_vertexConfig]
    decide
  let e₀₁ : triComplex.RealizationCell 1 :=
    ⟨⟨{0, 1}, by simp [triComplex, TauCeti.AbstractSimplicialComplex.mem_top_iff]⟩, by decide⟩
  let e₀₂ : triComplex.RealizationCell 1 :=
    ⟨⟨{0, 2}, by simp [triComplex, TauCeti.AbstractSimplicialComplex.mem_top_iff]⟩, by decide⟩
  let e₁₂ : triComplex.RealizationCell 1 :=
    ⟨⟨{1, 2}, by simp [triComplex, TauCeti.AbstractSimplicialComplex.mem_top_iff]⟩, by decide⟩
  have hfour_le (y : EdgeSpace triComplex) : 4 * ‖y‖ ^ 2 ≤ ‖LinearMap.adjoint A y‖ ^ 2 := by
    let y01 := y e₀₁
    let y02 := y e₀₂
    let y12 := y e₁₂
    let ε : VertexConfig (Fin 3) 2 :=
      WithLp.toLp 2 fun v : Fin 3 ↦
        WithLp.toLp 2 fun i : Fin 2 ↦
          if v = 0 then (if i = 0 then -2 * y01 else -2 * y02)
          else if v = 1 then (if i = 0 then 2 * y01 + 2 * y12 else -2 * y12)
          else (if i = 0 then -2 * y12 else 2 * y02 + 2 * y12)
    have hε_sq : ‖ε‖ ^ 2 =
        (-2 * y01) ^ 2 + (-2 * y02) ^ 2 + (2 * y01 + 2 * y12) ^ 2 +
          (-2 * y12) ^ 2 + (-2 * y12) ^ 2 + (2 * y02 + 2 * y12) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, ε]
      norm_num
      ring
    have hy_sq : ‖y‖ ^ 2 = y01 ^ 2 + y02 ^ 2 + y12 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have huniv : (Finset.univ : Finset (triComplex.RealizationCell 1)) = {e₀₁, e₀₂, e₁₂} := by
        ext e
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hsub : e.1.1 ⊆ ({0, 1, 2} : Finset (Fin 3)) := by intro x _; fin_cases x <;> simp
        have hcard := e.2
        have hcases : e.1.1 = {0, 1} ∨ e.1.1 = {0, 2} ∨ e.1.1 = {1, 2} := by
          revert hsub hcard
          generalize e.1.1 = s
          decide +revert
        rcases hcases with h | h | h
        · left; exact AbstractSimplicialComplex.RealizationCell.ext h
        · right; left; exact AbstractSimplicialComplex.RealizationCell.ext h
        · right; right; exact AbstractSimplicialComplex.RealizationCell.ext h
      have h01 : e₀₁ ≠ e₀₂ := by decide
      have h02 : e₀₁ ≠ e₁₂ := by decide
      have h12 : e₀₂ ≠ e₁₂ := by decide
      rw [huniv, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      ring
    have hAε : ⟪y, A ε⟫ = ‖ε‖ ^ 2 := by
      have huniv : (Finset.univ : Finset (triComplex.RealizationCell 1)) = {e₀₁, e₀₂, e₁₂} := by
        ext e
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hsub : e.1.1 ⊆ ({0, 1, 2} : Finset (Fin 3)) := by intro x _; fin_cases x <;> simp
        have hcard := e.2
        have hcases : e.1.1 = {0, 1} ∨ e.1.1 = {0, 2} ∨ e.1.1 = {1, 2} := by
          revert hsub hcard
          generalize e.1.1 = s
          decide +revert
        rcases hcases with h | h | h
        · left; exact AbstractSimplicialComplex.RealizationCell.ext h
        · right; left; exact AbstractSimplicialComplex.RealizationCell.ext h
        · right; right; exact AbstractSimplicialComplex.RealizationCell.ext h
      have h01 : e₀₁ ≠ e₀₂ := by decide
      have h02 : e₀₁ ≠ e₁₂ := by decide
      have h12 : e₀₂ ≠ e₁₂ := by decide
      have hAe01 : A ε e₀₁ = 8 * y01 + 4 * y12 := by
        change edgeSqLengthDeriv triComplex 2 triInitConfig ε e₀₁ = _
        rw [edgeSqLengthDeriv_apply_of_pair triComplex 2 triInitConfig ε e₀₁ (u := 0) (v := 1)
          (by ext x; simp [e₀₁])]
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [triInitConfig, ε]
        ring
      have hAe02 : A ε e₀₂ = 8 * y02 + 4 * y12 := by
        change edgeSqLengthDeriv triComplex 2 triInitConfig ε e₀₂ = _
        rw [edgeSqLengthDeriv_apply_of_pair triComplex 2 triInitConfig ε e₀₂ (u := 0) (v := 2)
          (by ext x; simp [e₀₂])]
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [triInitConfig, ε]
        ring
      have hAe12 : A ε e₁₂ = 2 * ((2 * y01 + 2 * y12) - (-2 * y12)) -
          2 * ((-2 * y12) - (2 * y02 + 2 * y12)) := by
        change edgeSqLengthDeriv triComplex 2 triInitConfig ε e₁₂ = _
        rw [edgeSqLengthDeriv_apply_of_pair triComplex 2 triInitConfig ε e₁₂ (u := 1) (v := 2)
          (by ext x; simp [e₁₂])]
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [triInitConfig, ε]
        ring
      rw [PiLp.inner_apply, huniv, Finset.sum_insert (by simp [h01, h02]),
        Finset.sum_insert (by simp [h12]), Finset.sum_singleton, hAe01, hAe02, hAe12, hε_sq]
      simp only [RCLike.inner_apply, conj_trivial]
      dsimp only [y01, y02, y12]
      ring
    have hcs := real_inner_le_norm (LinearMap.adjoint A y) ε
    rw [LinearMap.adjoint_inner_left, hAε] at hcs
    have hε_pos_or : 0 = ‖ε‖ ∨ 0 < ‖ε‖ := (norm_nonneg ε).eq_or_lt
    rcases hε_pos_or with hε0 | hεpos
    · rw [← hε0, sq, zero_mul] at hε_sq
      have hy01 : y01 = 0 := by nlinarith [sq_nonneg y01, sq_nonneg y02, sq_nonneg y12]
      have hy02 : y02 = 0 := by nlinarith [sq_nonneg y01, sq_nonneg y02, sq_nonneg y12]
      have hy12 : y12 = 0 := by nlinarith [sq_nonneg y01, sq_nonneg y02, sq_nonneg y12]
      rw [hy_sq, hy01, hy02, hy12]
      norm_num
    · have hnorm_le : ‖ε‖ ≤ ‖LinearMap.adjoint A y‖ := by
        nlinarith
      have hsq1 : 4 * ‖y‖ ^ 2 ≤ ‖ε‖ ^ 2 := by
        rw [hε_sq, hy_sq]
        nlinarith [sq_nonneg (y01 + y12), sq_nonneg (y02 + y12), sq_nonneg y12]
      nlinarith [norm_nonneg ε, norm_nonneg (LinearMap.adjoint A y)]
  have hσ_eq : minSingularValue A = (LinearMap.adjoint A).singularValues 2 := by
    rw [minSingularValue_eq_of_finrank_le A (by omega), hfinE, ← LinearMap.singularValues_adjoint]
  let idx : Fin (Module.finrank ℝ (EdgeSpace triComplex)) := ⟨2, by omega⟩
  let v₂ : EdgeSpace triComplex := (LinearMap.adjoint A).rightSingularBasis idx
  have hv₂_norm : ‖v₂‖ = 1 := (LinearMap.adjoint A).rightSingularBasis.orthonormal.1 idx
  have hnorm_v₂ : ‖(LinearMap.adjoint A) v₂‖ = minSingularValue A := by
    dsimp only [v₂]
    rw [LinearMap.norm_apply_rightSingularBasis, ← hσ_eq]
  have h4 := hfour_le v₂
  rw [hv₂_norm, one_pow, mul_one, hnorm_v₂] at h4
  nlinarith [minSingularValue_nonneg A]

/-- Intended-domain non-vacuity witness on a non-degenerate triangle in $\mathbb{R}^2$: all four
hypotheses of `exists_nonSelfIntersecting_realization` hold simultaneously when perturbing the
right triangle with vertices $(0,0), (1,0), (0,1)$ to target squared edge lengths
$(1, 1, 2 + 1/100)$. -/
theorem exists_nonSelfIntersecting_triangle_perturbation :
    let e₁₂ : triComplex.RealizationCell 1 :=
      ⟨⟨{1, 2}, by simp [triComplex, TauCeti.AbstractSimplicialComplex.mem_top_iff]⟩, by decide⟩
    let lSqStar : EdgeSpace triComplex :=
      edgeSqLengthMap triComplex 2 triInitConfig +
        (1 / 100 : ℝ) • EuclideanSpace.single e₁₂ (1 : ℝ)
    NonSelfIntersecting triComplex triInitConfig ∧
      (Fintype.card (triComplex.RealizationCell 1) ≤ 2 * Fintype.card (Fin 3)) ∧
      (0 < minSingularValue (edgeSqLengthDeriv triComplex 2 triInitConfig).toLinearMap) ∧
      (‖lSqStar - edgeSqLengthMap triComplex 2 triInitConfig‖ <
        minSingularValue (edgeSqLengthDeriv triComplex 2 triInitConfig).toLinearMap ^ 2 /
          (16 * Real.sqrt (Fintype.card (triComplex.RealizationCell 1)))) ∧
      ((minSingularValue (edgeSqLengthDeriv triComplex 2 triInitConfig).toLinearMap -
          Real.sqrt
            (minSingularValue (edgeSqLengthDeriv triComplex 2 triInitConfig).toLinearMap ^ 2 -
              16 * ‖lSqStar - edgeSqLengthMap triComplex 2 triInitConfig‖ *
                Real.sqrt (Fintype.card (triComplex.RealizationCell 1)))) /
          (8 * Real.sqrt (Fintype.card (triComplex.RealizationCell 1))) <
        (1 / Real.sqrt (Fintype.card (Fin 3))) * collisionDistance triComplex triInitConfig) ∧
      (∃ αStar : VertexConfig (Fin 3) 2,
        edgeSqLengthMap triComplex 2 αStar = lSqStar ∧ NonSelfIntersecting triComplex αStar) := by
  intro e₁₂ lSqStar
  have hne : (nonAdjacentPairs triComplex).Nonempty :=
    nonAdjacentPairs_nonempty_of_nontrivial triComplex
  have hcd_ge : (1 / 2 : ℝ) ≤ collisionDistance triComplex triInitConfig :=
    le_collisionDistance_of_nonempty triComplex triInitConfig hne fun _ _ hadj ↦
      triInitConfig_simplexDistance_ge_half hadj
  have hnsi : NonSelfIntersecting triComplex triInitConfig :=
    (nonSelfIntersecting_iff_collisionDistance_pos triComplex triInitConfig hne).mpr (by linarith)
  have hdim : Fintype.card (triComplex.RealizationCell 1) ≤ 2 * Fintype.card (Fin 3) := by
    rw [card_triComplex_edges]
    decide
  have hσ_ge := triInitConfig_minSingularValue_ge_two
  have hσ_pos :
      0 < minSingularValue (edgeSqLengthDeriv triComplex 2 triInitConfig).toLinearMap := by
    linarith
  have hρ_eq : ‖lSqStar - edgeSqLengthMap triComplex 2 triInitConfig‖ = 1 / 100 := by
    dsimp only [lSqStar]
    rw [add_sub_cancel_left, norm_smul, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
    norm_num
  have hsqE_le : Real.sqrt (Fintype.card (triComplex.RealizationCell 1)) ≤ 2 := by
    rw [card_triComplex_edges]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsqE_ge : (1 : ℝ) ≤ Real.sqrt (Fintype.card (triComplex.RealizationCell 1)) := by
    rw [card_triComplex_edges]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  set σ := minSingularValue (edgeSqLengthDeriv triComplex 2 triInitConfig).toLinearMap
  set sqE := Real.sqrt (Fintype.card (triComplex.RealizationCell 1))
  have hρ_lt : ‖lSqStar - edgeSqLengthMap triComplex 2 triInitConfig‖ < σ ^ 2 / (16 * sqE) := by
    rw [hρ_eq, lt_div_iff₀ (by positivity)]
    nlinarith
  have hsqV_le : Real.sqrt (Fintype.card (Fin 3)) ≤ 2 := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsqV_pos : 0 < Real.sqrt (Fintype.card (Fin 3)) := by positivity
  have hcd_ineq :
      (σ - Real.sqrt (σ ^ 2 - 16 * ‖lSqStar - edgeSqLengthMap triComplex 2 triInitConfig‖ * sqE)) /
        (8 * sqE) <
      (1 / Real.sqrt (Fintype.card (Fin 3))) * collisionDistance triComplex triInitConfig := by
    rw [hρ_eq]
    have hdisc : 0 ≤ σ ^ 2 - 16 * (1 / 100 : ℝ) * sqE := by nlinarith
    set s := Real.sqrt (σ ^ 2 - 16 * (1 / 100 : ℝ) * sqE)
    have hs_sq : s ^ 2 = σ ^ 2 - 16 * (1 / 100 : ℝ) * sqE := Real.sq_sqrt hdisc
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hnum_le : σ - s ≤ (1 / 10 : ℝ) * sqE := by
      have hprod : (σ - s) * (σ + s) = 16 * (1 / 100 : ℝ) * sqE := by linarith
      nlinarith
    have hquot_le : (σ - s) / (8 * sqE) ≤ 1 / 80 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hrhs_ge : (1 / 4 : ℝ) ≤ (1 / Real.sqrt (Fintype.card (Fin 3))) *
        collisionDistance triComplex triInitConfig := by
      rw [one_div_mul_eq_div, le_div_iff₀ hsqV_pos]
      nlinarith
    linarith
  exact ⟨hnsi, hdim, hσ_pos, hρ_lt, hcd_ineq,
    exists_nonSelfIntersecting_realization triComplex 2 triInitConfig lSqStar
      hnsi hdim hσ_pos hρ_lt hcd_ineq⟩

end SanityWitness

end Papers.arxiv_2312_05376
