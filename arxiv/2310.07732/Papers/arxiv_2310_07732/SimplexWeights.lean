module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shelby Cox, Mark Curiel, "The tropical
   polytope is the set of all weighted tropical Fermat-Weber points", arXiv:2310.07732v2,
   https://arxiv.org/abs/2310.07732. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.CenteredLogRatio
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2310_07732.Defs
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.LinearAlgebra.AffineSpace.Independent
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Products of Simplices, Bipartite Forests, and Fractional-Matching Barycenter Weights

This module formalizes the simplex-forest correspondence (`ex:covector-graphs`) and the
fractional-matching barycenter existence theorem (`thm:simplex-weights`) from Shelby Cox and
Mark Curiel, *The tropical polytope is the set of all weighted tropical Fermat–Weber points*
(`arXiv:2310.07732v2`, under standard Lean axioms):

1. **Product of Simplices and Vertex Set**:
   `intrinsicInterior_range_stdSimplex`, `simplexProduct`, `simplexProductVertex`,
   `simplexProductVertices`, `simplexProductCell`, convex-hull representation
   `simplexProduct_eq_convexHull`, compact-polyhedron and polytope structure, and the
   relative-interior formula `intrinsicInterior_simplexProduct`.
2. **Polyhedral Subdivisions and Interior Cells**:
   `IsSimplexProductSubdivision`, `IsInteriorProductCell`, equivalence with meeting
   `intrinsicInterior ℝ (simplexProduct m n)`, and equivalence for vertex-spanned cells with
   left-and-right bipartite vertex coverage.
3. **Bipartite Subgraph Correspondence and Simplex-Forest Example**:
   `bipartiteSubgraph`, `bipartiteSubgraph_isBipartite`, subgraph bijection with $K_{m,n}$,
   and the $m = n = 2$ spanning-tree 2-simplex example (`ex:covector-graphs`).
4. **Spanning-Forest Refinement and Fractional-Matching Weights**:
   `affineIndependent_iff_isAcyclic`, cycle-deletion spanning-forest refinement
   `exists_spanning_forest_subset`, explicit fractional-matching weights `forestEdgeWeight`
   (`eqn:lambda-defn`) and `forestLeftWeight` (`eqn:w-defn`), degree-sum identities
   (`eqn:right-sums`, `eqn:w-sum`), `exists_weightVector_mem_intrinsicInterior_simplexProductCell`,
   and `thm_simplex_weights`.
-/

public section

namespace Papers.arxiv_2310_07732

/-! ### 1. Product of simplices $\Delta^{m-1} \times \Delta^{n-1}$ and vertex set -/

section SimplexProduct

private lemma linearIndependent_single_one (k : ℕ) :
    LinearIndependent ℝ (fun i : Fin k ↦ Pi.single i (1 : ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hi := congrFun hg i
  simpa [Finset.sum_apply, Pi.single_apply] using hi

private lemma affineIndependent_single_one (k : ℕ) :
    AffineIndependent ℝ (fun i : Fin k ↦ Pi.single i (1 : ℝ)) :=
  (linearIndependent_single_one k).affineIndependent

/-- Relative interior of the canonical standard simplex
`Set.range (fun t : Convexity.StdSimplex ℝ (Fin k) ↦ ⇑t.weights)` is
`Convexity.openSimplex (Fin k)`. -/
theorem intrinsicInterior_range_stdSimplex (k : ℕ) :
    intrinsicInterior ℝ (Set.range fun t : Convexity.StdSimplex ℝ (Fin k) ↦ ⇑t.weights) =
      Convexity.openSimplex (Fin k) := by
  have hconv : (Set.range fun t : Convexity.StdSimplex ℝ (Fin k) ↦ ⇑t.weights) =
      convexHull ℝ (Set.range fun i : Fin k ↦ Pi.single i (1 : ℝ)) := by
    have himg : Set.range (fun i : Fin k ↦ Pi.single i (1 : ℝ)) =
        (fun i : Fin k ↦ Pi.single i (1 : ℝ)) '' Set.univ := by simp
    rw [himg]
    ext x
    rw [TauCeti.mem_convexHull_pi_single_iff,
      Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
    simp
  rw [hconv]
  ext x
  rw [(affineIndependent_single_one k).mem_intrinsicInterior_convexHull_iff,
    Convexity.mem_openSimplex_iff]
  constructor
  · rintro ⟨w, hw_pos, hw_sum, hcomb⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum] at hcomb
    have hwx : w = x := by
      ext i
      have hi := congrFun hcomb i
      simpa [Finset.sum_apply, Pi.single_apply] using hi
    subst hwx
    exact ⟨hw_pos, hw_sum⟩
  · rintro ⟨hx_pos, hx_sum⟩
    refine ⟨x, hx_pos, hx_sum, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hx_sum]
    ext i
    simp [Finset.sum_apply, Pi.single_apply]

/-- Product of standard simplices $\Delta^{m-1} \times \Delta^{n-1} \subseteq
\mathbb{R}^m \times \mathbb{R}^n$. -/
def simplexProduct (m n : ℕ) : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  (Set.range fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights) ×ˢ
    (Set.range fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)

/-- Defining formula for `simplexProduct`. -/
lemma simplexProduct_def (m n : ℕ) :
    simplexProduct m n =
      (Set.range fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights) ×ˢ
        (Set.range fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights) := by rfl

/-- Membership characterization for `simplexProduct`. -/
@[simp, grind =] lemma mem_simplexProduct_iff {m n : ℕ} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ simplexProduct m n ↔
      ((∀ i, 0 ≤ p.1 i) ∧ ∑ i, p.1 i = 1) ∧
        ((∀ j, 0 ≤ p.2 j) ∧ ∑ j, p.2 j = 1) := by
  simp only [simplexProduct_def, Set.mem_prod,
    Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]

/-- `simplexProduct m n` is convex. -/
lemma convex_simplexProduct (m n : ℕ) : Convex ℝ (simplexProduct m n) :=
  (Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin m)).prod
    (Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin n))

/-- Vertex $(\mathbf{e}_i, \mathbf{e}_j) \in \Delta^{m-1} \times \Delta^{n-1}$ indexed by
`p : Fin m × Fin n`. -/
def simplexProductVertex (m n : ℕ) (p : Fin m × Fin n) : (Fin m → ℝ) × (Fin n → ℝ) :=
  (Pi.single p.1 1, Pi.single p.2 1)

/-- Defining formula for `simplexProductVertex`. -/
lemma simplexProductVertex_def (m n : ℕ) (p : Fin m × Fin n) :
    simplexProductVertex m n p = (Pi.single p.1 1, Pi.single p.2 1) := by rfl

/-- First projection of `simplexProductVertex`. -/
@[simp, grind =] lemma simplexProductVertex_fst (m n : ℕ) (p : Fin m × Fin n) :
    (simplexProductVertex m n p).1 = Pi.single p.1 1 := by rfl

/-- Second projection of `simplexProductVertex`. -/
@[simp, grind =] lemma simplexProductVertex_snd (m n : ℕ) (p : Fin m × Fin n) :
    (simplexProductVertex m n p).2 = Pi.single p.2 1 := by rfl

/-- `simplexProductVertex m n` is injective. -/
lemma simplexProductVertex_injective (m n : ℕ) :
    Function.Injective (simplexProductVertex m n) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have hi : i₁ = i₂ := by
    have h1 := congrFun (congrArg Prod.fst h) i₁
    by_contra hne
    simp [hne] at h1
  have hj : j₁ = j₂ := by
    have h2 := congrFun (congrArg Prod.snd h) j₁
    by_contra hne
    simp [hne] at h2
  exact Prod.ext hi hj

/-- Every `simplexProductVertex m n p` belongs to `simplexProduct m n`. -/
lemma simplexProductVertex_mem_simplexProduct (m n : ℕ) (p : Fin m × Fin n) :
    simplexProductVertex m n p ∈ simplexProduct m n :=
  mem_simplexProduct_iff.mpr
    ⟨⟨fun i ↦ by by_cases h : i = p.1 <;> simp [h], by simp⟩,
     ⟨fun j ↦ by by_cases h : j = p.2 <;> simp [h], by simp⟩⟩

/-- Finite vertex set $\mathrm{Vert}(\Delta^{m-1} \times \Delta^{n-1})$. -/
noncomputable def simplexProductVertices (m n : ℕ) : Finset ((Fin m → ℝ) × (Fin n → ℝ)) := by
  classical exact Finset.univ.image (simplexProductVertex m n)

/-- Defining formula for `simplexProductVertices` as a set. -/
lemma coe_simplexProductVertices (m n : ℕ) :
    (simplexProductVertices m n : Set ((Fin m → ℝ) × (Fin n → ℝ))) =
      Set.range (simplexProductVertex m n) := by
  classical simp [simplexProductVertices]

/-- Membership characterization for `simplexProductVertices`. -/
@[simp, grind =] lemma mem_simplexProductVertices_iff {m n : ℕ}
    {v : (Fin m → ℝ) × (Fin n → ℝ)} :
    v ∈ simplexProductVertices m n ↔ ∃ p : Fin m × Fin n, simplexProductVertex m n p = v := by
  classical simp [simplexProductVertices]

/-- Polytope cell $\mathrm{conv}\{(\mathbf{e}_i, \mathbf{e}_j) \mid (i, j) \in A\} \subseteq
\Delta^{m-1} \times \Delta^{n-1}$ spanned by a subset of vertices `A`. -/
def simplexProductCell {m n : ℕ} (A : Finset (Fin m × Fin n)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  convexHull ℝ ((A : Set (Fin m × Fin n)).image (simplexProductVertex m n))

/-- Defining formula for `simplexProductCell`. -/
lemma simplexProductCell_def {m n : ℕ} (A : Finset (Fin m × Fin n)) :
    simplexProductCell A =
      convexHull ℝ ((A : Set (Fin m × Fin n)).image (simplexProductVertex m n)) := by rfl

/-- `simplexProductCell A` is convex. -/
lemma convex_simplexProductCell {m n : ℕ} (A : Finset (Fin m × Fin n)) :
    Convex ℝ (simplexProductCell A) :=
  convex_convexHull ℝ _

/-- `simplexProductCell A` is nonempty iff `A` is nonempty. -/
@[simp] lemma simplexProductCell_nonempty_iff {m n : ℕ} {A : Finset (Fin m × Fin n)} :
    (simplexProductCell A).Nonempty ↔ A.Nonempty := by
  rw [simplexProductCell_def, convexHull_nonempty_iff, Set.image_nonempty, Finset.coe_nonempty]

/-- `simplexProductCell` is monotone with respect to vertex-subset inclusion. -/
lemma simplexProductCell_mono {m n : ℕ} {A B : Finset (Fin m × Fin n)} (h : A ⊆ B) :
    simplexProductCell A ⊆ simplexProductCell B :=
  convexHull_mono (Set.image_mono (Finset.coe_subset.mpr h))

/-- Every vertex indexed by `e ∈ A` belongs to `simplexProductCell A`. -/
lemma simplexProductVertex_mem_simplexProductCell {m n : ℕ} {A : Finset (Fin m × Fin n)}
    {e : Fin m × Fin n} (he : e ∈ A) :
    simplexProductVertex m n e ∈ simplexProductCell A :=
  subset_convexHull ℝ _ ⟨e, he, rfl⟩

/-- Every `simplexProductCell A` is contained in `simplexProduct m n`. -/
lemma simplexProductCell_subset_simplexProduct {m n : ℕ} (A : Finset (Fin m × Fin n)) :
    simplexProductCell A ⊆ simplexProduct m n := by
  refine convexHull_min ?_ (convex_simplexProduct m n)
  rintro _ ⟨p, -, rfl⟩
  exact simplexProductVertex_mem_simplexProduct m n p

/-- Every `simplexProductCell A` is a convex polytope. -/
lemma isPolytope_simplexProductCell {m n : ℕ} (A : Finset (Fin m × Fin n)) :
    Convex.IsPolytope (simplexProductCell A) := by
  classical
  refine ⟨A.image (simplexProductVertex m n), ?_⟩
  rw [Finset.coe_image, simplexProductCell_def]

/-- `simplexProduct m n` equals the convex hull of all its vertices `Finset.univ`. -/
theorem simplexProduct_eq_convexHull (m n : ℕ) :
    simplexProduct m n = simplexProductCell (Finset.univ : Finset (Fin m × Fin n)) := by
  refine Set.Subset.antisymm ?_ (simplexProductCell_subset_simplexProduct Finset.univ)
  rintro ⟨x, y⟩ hxy
  obtain ⟨hx, hy⟩ := mem_simplexProduct_iff.mp hxy
  have hsum_wt : ∑ p : Fin m × Fin n, x p.1 * y p.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hy.2, mul_one, hx.2]
  have hcomb : ∑ p : Fin m × Fin n, (x p.1 * y p.2) • simplexProductVertex m n p = (x, y) := by
    ext i
    · simp only [Prod.fst_sum, Prod.smul_fst, simplexProductVertex_fst, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ a : Fin m, (∑ b : Fin n, if i = a then x a * y b else 0) =
          if i = a then x a else 0 := fun a ↦ by
        split_ifs with h
        · rw [← Finset.mul_sum, hy.2, mul_one]
        · exact Finset.sum_const_zero
      simp_rw [hinner]
      simp
    · simp only [Prod.snd_sum, Prod.smul_snd, simplexProductVertex_snd, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
      rw [Fintype.sum_prod_type_right]
      have hinner : ∀ b : Fin n, (∑ a : Fin m, if i = b then x a * y b else 0) =
          if i = b then y b else 0 := fun b ↦ by
        split_ifs with h
        · rw [← Finset.sum_mul, hx.2, one_mul]
        · exact Finset.sum_const_zero
      simp_rw [hinner]
      simp
  rw [← hcomb]
  exact (convex_simplexProductCell Finset.univ).sum_mem
    (fun p _ ↦ mul_nonneg (hx.1 p.1) (hy.1 p.2)) hsum_wt
    fun p hp ↦ simplexProductVertex_mem_simplexProductCell hp

/-- `simplexProduct m n` is a convex polytope. -/
theorem isPolytope_simplexProduct (m n : ℕ) : Convex.IsPolytope (simplexProduct m n) := by
  rw [simplexProduct_eq_convexHull]
  exact isPolytope_simplexProductCell Finset.univ

/-- For `0 < m` and `0 < n`, `simplexProduct m n` is nonempty. -/
lemma simplexProduct_nonempty {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (simplexProduct m n).Nonempty :=
  ⟨simplexProductVertex m n (⟨0, hm⟩, ⟨0, hn⟩),
    simplexProductVertex_mem_simplexProduct m n _⟩

/-- For `0 < m` and `0 < n`, `simplexProduct m n` is a compact convex polyhedron. -/
theorem isCompactPolyhedron_simplexProduct {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Convex.IsCompactPolyhedron (simplexProduct m n) :=
  Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
    ⟨simplexProduct_nonempty hm hn, isPolytope_simplexProduct m n⟩

/-- Relative interior of $\Delta^{m-1} \times \Delta^{n-1}$ as the product of open simplices
`Convexity.openSimplex (Fin m) ×ˢ Convexity.openSimplex (Fin n)`. -/
theorem intrinsicInterior_simplexProduct (m n : ℕ) :
    intrinsicInterior ℝ (simplexProduct m n) =
      Convexity.openSimplex (Fin m) ×ˢ Convexity.openSimplex (Fin n) := by
  rw [simplexProduct_def, intrinsicInterior_prod_eq, intrinsicInterior_range_stdSimplex,
    intrinsicInterior_range_stdSimplex]

end SimplexProduct

/-! ### 2. Polyhedral subdivisions of $\Delta^{m-1} \times \Delta^{n-1}$ and interior cells -/

section SubdivisionsAndInteriorCells

/-- A polyhedral subdivision `S` of the point configuration
$\mathrm{Vert}(\Delta^{m-1} \times \Delta^{n-1})$: a finite family of nonempty vertex-spanned
polytopes covering $\Delta^{m-1} \times \Delta^{n-1}$, closed under nonempty faces, and meeting in
common faces. -/
structure IsSimplexProductSubdivision (m n : ℕ)
    (S : Finset (Set ((Fin m → ℝ) × (Fin n → ℝ)))) : Prop where
  /-- Every cell in `S` is the convex hull of a nonempty subset of vertices of
  $\Delta^{m-1} \times \Delta^{n-1}$. -/
  vertex_spanned : ∀ C ∈ S, ∃ A : Finset (Fin m × Fin n), A.Nonempty ∧ C = simplexProductCell A
  /-- The union of all cells in `S` equals $\Delta^{m-1} \times \Delta^{n-1}$. -/
  union_eq : (⋃ C ∈ S, C) = simplexProduct m n
  /-- Every nonempty face of a cell in `S` belongs to `S`. -/
  face_closed : ∀ C ∈ S, ∀ F, Convex.IsFace C F → F.Nonempty → F ∈ S
  /-- Any two cells in `S` with nonempty intersection meet along a common face. -/
  inter_isFace : ∀ C₁ ∈ S, ∀ C₂ ∈ S, (C₁ ∩ C₂).Nonempty →
    Convex.IsFace C₁ (C₁ ∩ C₂) ∧ Convex.IsFace C₂ (C₁ ∩ C₂)

/-- Trivial polyhedral subdivision of $\Delta^{m-1} \times \Delta^{n-1}$ consisting of all its
nonempty faces. -/
noncomputable def trivialSimplexProductSubdivision (m n : ℕ) :
    Finset (Set ((Fin m → ℝ) × (Fin n → ℝ))) := by
  classical
  exact (isPolytope_simplexProduct m n).finite_faces.toFinset.filter Set.Nonempty

/-- For `0 < m` and `0 < n`, `trivialSimplexProductSubdivision m n` is a valid
`IsSimplexProductSubdivision`. -/
theorem isSimplexProductSubdivision_trivial {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    IsSimplexProductSubdivision m n (trivialSimplexProductSubdivision m n) := by
  classical
  have hP := isPolytope_simplexProduct m n
  have hmem_iff : ∀ F, F ∈ trivialSimplexProductSubdivision m n ↔
      Convex.IsFace (simplexProduct m n) F ∧ F.Nonempty := fun F ↦ by
    simp [trivialSimplexProductSubdivision]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨hCface, hCne⟩ := (hmem_iff C).mp hC
    have hCeq := Convex.IsFace.eq_convexHull_extremePoints hP hCface
    have hext_sub : (simplexProduct m n).extremePoints ℝ ⊆
        Set.range (simplexProductVertex m n) := by
      have hconv : simplexProduct m n = convexHull ℝ (Set.range (simplexProductVertex m n)) := by
        rw [simplexProduct_eq_convexHull, simplexProductCell_def, Finset.coe_univ, Set.image_univ]
      exact hconv ▸ extremePoints_convexHull_subset
    let A : Finset (Fin m × Fin n) := Finset.univ.filter fun p ↦
      simplexProductVertex m n p ∈ (simplexProduct m n).extremePoints ℝ ∩ C
    have himg : ((A : Set (Fin m × Fin n)).image (simplexProductVertex m n)) =
        (simplexProduct m n).extremePoints ℝ ∩ C := by
      ext x
      simp only [Set.mem_image, Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rintro ⟨p, hp, rfl⟩; exact hp, fun hx ↦ ?_⟩
      obtain ⟨p, rfl⟩ := hext_sub hx.1
      exact ⟨p, hx, rfl⟩
    have hCA : C = simplexProductCell A := by
      rw [simplexProductCell_def, himg, ← hCeq]
    refine ⟨A, ?_, hCA⟩
    rwa [← simplexProductCell_nonempty_iff, ← hCA]
  · refine Set.Subset.antisymm (Set.iUnion₂_subset fun C hC ↦ ((hmem_iff C).mp hC).1.subset) ?_
    refine Set.subset_iUnion₂_of_subset (simplexProduct m n)
      ((hmem_iff _).mpr ⟨Convex.isFace_self _, simplexProduct_nonempty hm hn⟩) Set.Subset.rfl
  · intro C hC F hCF hFne
    exact (hmem_iff F).mpr ⟨((hmem_iff C).mp hC).1.trans hP hCF, hFne⟩
  · intro C₁ hC₁ C₂ hC₂ _
    have h₁ := ((hmem_iff C₁).mp hC₁).1
    have h₂ := ((hmem_iff C₂).mp hC₂).1
    exact ⟨(h₁.inter h₂).mono h₁.subset Set.inter_subset_left,
      (h₁.inter h₂).mono h₂.subset Set.inter_subset_right⟩

/-- A nonempty subset `C` of $\Delta^{m-1} \times \Delta^{n-1}$ is an **interior cell** if it is
not contained in any facet of $\Delta^{m-1} \times \Delta^{n-1}$. -/
def IsInteriorProductCell (m n : ℕ) (C : Set ((Fin m → ℝ) × (Fin n → ℝ))) : Prop :=
  C.Nonempty ∧ C ⊆ simplexProduct m n ∧
    ∀ H, Convex.IsFacet (simplexProduct m n) H → ¬ C ⊆ H

/-- Defining formula for `IsInteriorProductCell`. -/
lemma isInteriorProductCell_def (m n : ℕ) (C : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    IsInteriorProductCell m n C = (C.Nonempty ∧ C ⊆ simplexProduct m n ∧
      ∀ H, Convex.IsFacet (simplexProduct m n) H → ¬ C ⊆ H) := by rfl

/-- Equivalence unfolding `IsInteriorProductCell`. -/
@[simp, grind =] lemma isInteriorProductCell_iff {m n : ℕ}
    {C : Set ((Fin m → ℝ) × (Fin n → ℝ))} :
    IsInteriorProductCell m n C ↔ C.Nonempty ∧ C ⊆ simplexProduct m n ∧
      ∀ H, Convex.IsFacet (simplexProduct m n) H → ¬ C ⊆ H := Iff.rfl

/-- A convex subset `C` of $\Delta^{m-1} \times \Delta^{n-1}$ is an interior cell iff it is
contained in $\Delta^{m-1} \times \Delta^{n-1}$ and meets the relative interior
`intrinsicInterior ℝ (simplexProduct m n)`. -/
theorem isInteriorProductCell_iff_inter_intrinsicInterior_nonempty {m n : ℕ}
    {C : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hC : Convex ℝ C) :
    IsInteriorProductCell m n C ↔
      C ⊆ simplexProduct m n ∧ (C ∩ intrinsicInterior ℝ (simplexProduct m n)).Nonempty := by
  let P := simplexProduct m n
  have hP : Convex.IsPolytope P := isPolytope_simplexProduct m n
  constructor
  · rintro ⟨hCne, hCP, hNoFacet⟩
    refine ⟨hCP, ?_⟩
    obtain ⟨x₀, hx₀⟩ := hCne.intrinsicInterior hC
    have hx₀C : x₀ ∈ C := intrinsicInterior_subset hx₀
    have hx₀P : x₀ ∈ P := hCP hx₀C
    have hF : Convex.IsFace P (Convex.minimalFace P x₀) := Convex.isFace_minimalFace hP hx₀P
    have hCF : C ⊆ Convex.minimalFace P x₀ := by
      intro y hy
      have hv : x₀ - y ∈ (affineSpan ℝ C).direction := by
        rw [direction_affineSpan]
        exact vsub_mem_vectorSpan ℝ hx₀C hy
      obtain ⟨ε, hεC, hεpos⟩ :=
        (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx₀ hv).filter_mono
          nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
      replace hεpos : 0 < ε := Set.mem_Ioi.mp hεpos
      let t : ℝ := (1 + ε)⁻¹
      have ht_pos : 0 < t := inv_pos.mpr (by linarith)
      have ht_lt : t < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have hcomb : (1 - t) • y + t • (x₀ + ε • (x₀ - y)) = x₀ := by
        have h1 : 1 + ε ≠ 0 := by linarith
        simp only [t, smul_add, smul_sub, smul_smul]
        match_scalars
        · field_simp; ring
        · field_simp
      exact hF.mem_left_of_open_combo (hCP hy) (hCP hεC) ⟨ht_pos, ht_lt⟩
        (hcomb.symm ▸ Convex.mem_minimalFace P x₀)
    by_cases hFP : Convex.minimalFace P x₀ = P
    · exact ⟨x₀, hx₀C,
        (Convex.eq_minimalFace_iff_mem_intrinsicInterior hP (Convex.isFace_self P) hx₀P).mp
          hFP.symm⟩
    · obtain ⟨H, hH, hFH⟩ :=
        Convex.exists_isFacet_superset hP hF (Convex.minimalFace_nonempty P x₀) hFP
      exact (hNoFacet H hH (hCF.trans hFH)).elim
  · rintro ⟨hCP, ⟨x, hxC, hxInt⟩⟩
    refine ⟨⟨x, hxC⟩, hCP, fun H hH hCH ↦ ?_⟩
    obtain ⟨hHface, -, hHneP, -⟩ := Convex.isFacet_iff.mp hH
    have hPmin : P = Convex.minimalFace P x :=
      (Convex.eq_minimalFace_iff_mem_intrinsicInterior hP (Convex.isFace_self P) (hCP hxC)).mpr
        hxInt
    have hPH : P ⊆ H := hPmin ▸ Convex.minimalFace_subset hHface (hCH hxC)
    exact hHneP (Set.Subset.antisymm hHface.subset hPH)

/-- For `0 < m`, a vertex-spanned cell `simplexProductCell A` is an interior cell of
$\Delta^{m-1} \times \Delta^{n-1}$ iff `A` covers every left vertex in `Fin m` and every right
vertex in `Fin n`. -/
theorem isInteriorProductCell_simplexProductCell_iff {m n : ℕ} (hm : 0 < m)
    {A : Finset (Fin m × Fin n)} :
    IsInteriorProductCell m n (simplexProductCell A) ↔
      (∀ i : Fin m, ∃ j : Fin n, (i, j) ∈ A) ∧ (∀ j : Fin n, ∃ i : Fin m, (i, j) ∈ A) := by
  rw [isInteriorProductCell_iff_inter_intrinsicInterior_nonempty (convex_simplexProductCell A)]
  constructor
  · rintro ⟨-, p, hpA, hpInt⟩
    rw [intrinsicInterior_simplexProduct, Set.mem_prod, Convexity.mem_openSimplex_iff,
      Convexity.mem_openSimplex_iff] at hpInt
    obtain ⟨⟨hp1_pos, -⟩, ⟨hp2_pos, -⟩⟩ := hpInt
    refine ⟨fun i₀ ↦ ?_, fun j₀ ↦ ?_⟩
    · by_contra hno
      push Not at hno
      have hzero : simplexProductCell A ⊆ {q : (Fin m → ℝ) × (Fin n → ℝ) | q.1 i₀ = 0} := by
        refine convexHull_min ?_ ?_
        · rintro _ ⟨⟨i, j⟩, hijA, rfl⟩
          have hne : i ≠ i₀ := fun h ↦ hno j (h ▸ hijA)
          simp [hne]
        · rintro x hx y hy a b _ _ _
          simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul] at hx hy ⊢
          rw [hx, hy, mul_zero, mul_zero, add_zero]
      exact (hp1_pos i₀).ne' (hzero hpA)
    · by_contra hno
      push Not at hno
      have hzero : simplexProductCell A ⊆ {q : (Fin m → ℝ) × (Fin n → ℝ) | q.2 j₀ = 0} := by
        refine convexHull_min ?_ ?_
        · rintro _ ⟨⟨i, j⟩, hijA, rfl⟩
          have hne : j ≠ j₀ := fun h ↦ hno i (h ▸ hijA)
          simp [hne]
        · rintro x hx y hy a b _ _ _
          simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul] at hx hy ⊢
          rw [hx, hy, mul_zero, mul_zero, add_zero]
      exact (hp2_pos j₀).ne' (hzero hpA)
  · rintro ⟨hleft, hright⟩
    refine ⟨simplexProductCell_subset_simplexProduct A, ?_⟩
    obtain ⟨j₀, hj₀⟩ := hleft ⟨0, hm⟩
    have hAne : A.Nonempty := ⟨(⟨0, hm⟩, j₀), hj₀⟩
    have hcard_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hAne.card_pos
    let p : (Fin m → ℝ) × (Fin n → ℝ) :=
      ∑ e ∈ A, (A.card : ℝ)⁻¹ • simplexProductVertex m n e
    have hpA : p ∈ simplexProductCell A :=
      (convex_simplexProductCell A).sum_mem (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le)
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
        fun e he ↦ simplexProductVertex_mem_simplexProductCell he
    obtain ⟨hp1, hp2⟩ := mem_simplexProduct_iff.mp (simplexProductCell_subset_simplexProduct A hpA)
    refine ⟨p, hpA, ?_⟩
    rw [intrinsicInterior_simplexProduct, Set.mem_prod, Convexity.mem_openSimplex_iff,
      Convexity.mem_openSimplex_iff]
    refine ⟨⟨fun i ↦ ?_, hp1.2⟩, ⟨fun j ↦ ?_, hp2.2⟩⟩
    · obtain ⟨j, hj⟩ := hleft i
      simp only [p, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hpos_ij : 0 < (A.card : ℝ)⁻¹ * (simplexProductVertex m n (i, j)).1 i := by
        simp [inv_pos.mpr hcard_pos]
      exact lt_of_lt_of_le hpos_ij
        (Finset.single_le_sum (f := fun e ↦ (A.card : ℝ)⁻¹ * (simplexProductVertex m n e).1 i)
          (fun e _ ↦ mul_nonneg (inv_nonneg.mpr hcard_pos.le)
            (by rw [simplexProductVertex_fst]; by_cases h : i = e.1 <;> simp [h])) hj)
    · obtain ⟨i, hi⟩ := hright j
      simp only [p, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hpos_ij : 0 < (A.card : ℝ)⁻¹ * (simplexProductVertex m n (i, j)).2 j := by
        simp [inv_pos.mpr hcard_pos]
      exact lt_of_lt_of_le hpos_ij
        (Finset.single_le_sum (f := fun e ↦ (A.card : ℝ)⁻¹ * (simplexProductVertex m n e).2 j)
          (fun e _ ↦ mul_nonneg (inv_nonneg.mpr hcard_pos.le)
            (by rw [simplexProductVertex_snd]; by_cases h : j = e.2 <;> simp [h])) hi)

end SubdivisionsAndInteriorCells

/-! ### 3. Bipartite subgraph correspondence -/

section BipartiteCorrespondence

/-- Bipartite subgraph of $K_{m,n}$ on `Fin m ⊕ Fin n` whose edges connect `Sum.inl i` and
`Sum.inr j` iff `(i, j) ∈ A`. -/
def bipartiteSubgraph {m n : ℕ} (A : Finset (Fin m × Fin n)) :
    SimpleGraph (Fin m ⊕ Fin n) where
  Adj
    | Sum.inl i, Sum.inr j => (i, j) ∈ A
    | Sum.inr j, Sum.inl i => (i, j) ∈ A
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Adjacency in `bipartiteSubgraph A` from left vertex `Sum.inl i` to right vertex `Sum.inr j`. -/
@[simp, grind =] lemma bipartiteSubgraph_adj_inl_inr {m n : ℕ} {A : Finset (Fin m × Fin n)}
    (i : Fin m) (j : Fin n) :
    (bipartiteSubgraph A).Adj (Sum.inl i) (Sum.inr j) ↔ (i, j) ∈ A := by
  change (i, j) ∈ A ↔ (i, j) ∈ A
  rfl

/-- Adjacency in `bipartiteSubgraph A` from right vertex `Sum.inr j` to left vertex `Sum.inl i`. -/
@[simp, grind =] lemma bipartiteSubgraph_adj_inr_inl {m n : ℕ} {A : Finset (Fin m × Fin n)}
    (j : Fin n) (i : Fin m) :
    (bipartiteSubgraph A).Adj (Sum.inr j) (Sum.inl i) ↔ (i, j) ∈ A := by
  change (i, j) ∈ A ↔ (i, j) ∈ A
  rfl

/-- Two left vertices are never adjacent in `bipartiteSubgraph A`. -/
@[simp] lemma bipartiteSubgraph_not_adj_inl_inl {m n : ℕ} {A : Finset (Fin m × Fin n)}
    (i i' : Fin m) : ¬ (bipartiteSubgraph A).Adj (Sum.inl i) (Sum.inl i') := by
  change ¬ False
  exact not_false

/-- Two right vertices are never adjacent in `bipartiteSubgraph A`. -/
@[simp] lemma bipartiteSubgraph_not_adj_inr_inr {m n : ℕ} {A : Finset (Fin m × Fin n)}
    (j j' : Fin n) : ¬ (bipartiteSubgraph A).Adj (Sum.inr j) (Sum.inr j') := by
  change ¬ False
  exact not_false

/-- Full characterization of adjacency in `bipartiteSubgraph A`. -/
lemma bipartiteSubgraph_adj_iff {m n : ℕ} {A : Finset (Fin m × Fin n)}
    (u v : Fin m ⊕ Fin n) :
    (bipartiteSubgraph A).Adj u v ↔
      ∃ (i : Fin m) (j : Fin n), (i, j) ∈ A ∧
        ((u = Sum.inl i ∧ v = Sum.inr j) ∨ (u = Sum.inr j ∧ v = Sum.inl i)) := by
  cases u with
  | inl i =>
    cases v with
    | inl i' => simp
    | inr j =>
      simp only [bipartiteSubgraph_adj_inl_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        false_and, or_false]
      exact ⟨fun h ↦ ⟨i, j, h, rfl, rfl⟩, by rintro ⟨_, _, h, rfl, rfl⟩; exact h⟩
  | inr j =>
    cases v with
    | inl i =>
      simp only [bipartiteSubgraph_adj_inr_inl, reduceCtorEq, false_and, Sum.inr.injEq,
        Sum.inl.injEq, false_or]
      exact ⟨fun h ↦ ⟨i, j, h, rfl, rfl⟩, by rintro ⟨_, _, h, rfl, rfl⟩; exact h⟩
    | inr j' => simp

/-- Monotonicity of `bipartiteSubgraph` with respect to edge-set inclusion. -/
lemma bipartiteSubgraph_mono {m n : ℕ} {A B : Finset (Fin m × Fin n)} (h : A ⊆ B) :
    bipartiteSubgraph A ≤ bipartiteSubgraph B := by
  intro u v hadj
  cases u <;> cases v <;> simp only [bipartiteSubgraph_adj_inl_inr,
    bipartiteSubgraph_adj_inr_inl, bipartiteSubgraph_not_adj_inl_inl,
    bipartiteSubgraph_not_adj_inr_inr] at hadj ⊢
  · exact h hadj
  · exact h hadj

/-- `bipartiteSubgraph A` is a subgraph of `completeBipartiteGraph (Fin m) (Fin n)`. -/
lemma bipartiteSubgraph_le_completeBipartiteGraph {m n : ℕ} (A : Finset (Fin m × Fin n)) :
    bipartiteSubgraph A ≤ completeBipartiteGraph (Fin m) (Fin n) := by
  intro u v hadj
  obtain ⟨i, j, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (bipartiteSubgraph_adj_iff u v).mp hadj <;> simp

/-- Explicit bipartition of `bipartiteSubgraph A` into `Set.range Sum.inl` and
`Set.range Sum.inr`. -/
theorem bipartiteSubgraph_isBipartiteWith {m n : ℕ} (A : Finset (Fin m × Fin n)) :
    (bipartiteSubgraph A).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by
    rw [Set.disjoint_iff]
    rintro _ ⟨⟨i, rfl⟩, ⟨j, h⟩⟩
    exact absurd h (by simp)
  mem_of_adj {u v} hadj := by
    obtain ⟨i, j, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (bipartiteSubgraph_adj_iff u v).mp hadj
    · exact Or.inl ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    · exact Or.inr ⟨⟨j, rfl⟩, ⟨i, rfl⟩⟩

/-- `bipartiteSubgraph A` is bipartite. -/
theorem bipartiteSubgraph_isBipartite {m n : ℕ} (A : Finset (Fin m × Fin n)) :
    (bipartiteSubgraph A).IsBipartite :=
  (bipartiteSubgraph_isBipartiteWith A).isBipartite

/-- Explicit bijection between subsets of `Fin m × Fin n` (indexing vertices of
$\Delta^{m-1} \times \Delta^{n-1}$) and subgraphs of $K_{m,n}$. -/
noncomputable def bipartiteSubgraphEquiv (m n : ℕ) :
    Finset (Fin m × Fin n) ≃
      {G : SimpleGraph (Fin m ⊕ Fin n) // G ≤ completeBipartiteGraph (Fin m) (Fin n)} where
  toFun A := ⟨bipartiteSubgraph A, bipartiteSubgraph_le_completeBipartiteGraph A⟩
  invFun G := by
    classical
    exact Finset.univ.filter fun p : Fin m × Fin n ↦ G.1.Adj (Sum.inl p.1) (Sum.inr p.2)
  left_inv A := by
    classical
    ext ⟨i, j⟩
    simp
  right_inv := by
    rintro ⟨G, hG⟩
    classical
    ext u v
    cases u with
    | inl i =>
      cases v with
      | inl i' =>
        simp only [bipartiteSubgraph_not_adj_inl_inl, false_iff]
        intro hadj
        have h := hG hadj
        simp at h
      | inr j => simp
    | inr j =>
      cases v with
      | inl i =>
        simp only [bipartiteSubgraph_adj_inr_inl, Finset.mem_filter, Finset.mem_univ, true_and]
        exact G.adj_comm (Sum.inl i) (Sum.inr j)
      | inr j' =>
        simp only [bipartiteSubgraph_not_adj_inr_inr, false_iff]
        intro hadj
        have h := hG hadj
        simp at h

/-- Applying `bipartiteSubgraphEquiv` yields `bipartiteSubgraph A`. -/
@[simp, grind =] lemma coe_bipartiteSubgraphEquiv_apply {m n : ℕ}
    (A : Finset (Fin m × Fin n)) :
    ((bipartiteSubgraphEquiv m n A :
        {G : SimpleGraph (Fin m ⊕ Fin n) // G ≤ completeBipartiteGraph (Fin m) (Fin n)}) :
      SimpleGraph (Fin m ⊕ Fin n)) = bipartiteSubgraph A := by rfl

end BipartiteCorrespondence

/-! ### 4. Simplex-forest correspondence, Example 2.16, spanning-forest refinement, and
Proposition 3.2 (`thm:simplex-weights`) -/

section SimplexWeights

private def dartPair {m n : ℕ} {A : Finset (Fin m × Fin n)}
    (d : (bipartiteSubgraph A).Dart) : Fin m × Fin n :=
  match h1 : d.fst, h2 : d.snd with
  | Sum.inl i, Sum.inr j => (i, j)
  | Sum.inr j, Sum.inl i => (i, j)
  | Sum.inl _, Sum.inl _ =>
    False.elim (bipartiteSubgraph_not_adj_inl_inl _ _ (h1 ▸ h2 ▸ d.adj))
  | Sum.inr _, Sum.inr _ =>
    False.elim (bipartiteSubgraph_not_adj_inr_inr _ _ (h1 ▸ h2 ▸ d.adj))

private def dartSign {m n : ℕ} {A : Finset (Fin m × Fin n)}
    (d : (bipartiteSubgraph A).Dart) : ℝ :=
  match d.fst with
  | Sum.inl _ => 1
  | Sum.inr _ => -1

private lemma dartPair_mem {m n : ℕ} {A : Finset (Fin m × Fin n)}
    (d : (bipartiteSubgraph A).Dart) : dartPair d ∈ A := by
  rcases d with ⟨⟨u, v⟩, hadj⟩
  cases u <;> cases v
  · exact (bipartiteSubgraph_not_adj_inl_inl _ _ hadj).elim
  · exact (bipartiteSubgraph_adj_inl_inr _ _).mp hadj
  · exact (bipartiteSubgraph_adj_inr_inl _ _).mp hadj
  · exact (bipartiteSubgraph_not_adj_inr_inr _ _ hadj).elim

private lemma dartSign_ne_zero {m n : ℕ} {A : Finset (Fin m × Fin n)}
    (d : (bipartiteSubgraph A).Dart) : dartSign d ≠ 0 := by
  rcases d with ⟨⟨u, v⟩, _⟩
  cases u <;> norm_num [dartSign]

private lemma dart_edge_eq {m n : ℕ} {A : Finset (Fin m × Fin n)}
    (d : (bipartiteSubgraph A).Dart) :
    d.edge = s(Sum.inl (dartPair d).1, Sum.inr (dartPair d).2) := by
  rcases d with ⟨⟨u, v⟩, hadj⟩
  cases u <;> cases v
  · exact (bipartiteSubgraph_not_adj_inl_inl _ _ hadj).elim
  · rfl
  · exact Sym2.eq_swap
  · exact (bipartiteSubgraph_not_adj_inr_inr _ _ hadj).elim

private def signedVertexEmbed (m n : ℕ) : Fin m ⊕ Fin n → (Fin m → ℝ) × (Fin n → ℝ)
  | Sum.inl i => (Pi.single i 1, 0)
  | Sum.inr j => (0, -Pi.single j 1)

private lemma dartSign_smul_vertex {m n : ℕ} {A : Finset (Fin m × Fin n)}
    (d : (bipartiteSubgraph A).Dart) :
    dartSign d • simplexProductVertex m n (dartPair d) =
      signedVertexEmbed m n d.fst - signedVertexEmbed m n d.snd := by
  rcases d with ⟨⟨u, v⟩, hadj⟩
  cases u <;> cases v
  · exact (bipartiteSubgraph_not_adj_inl_inl _ _ hadj).elim
  · ext k <;> simp [dartSign, dartPair, signedVertexEmbed]
  · ext k <;> simp [dartSign, dartPair, signedVertexEmbed]
  · exact (bipartiteSubgraph_not_adj_inr_inr _ _ hadj).elim

private lemma sum_darts_walk {m n : ℕ} {A : Finset (Fin m × Fin n)}
    {u v : Fin m ⊕ Fin n} (p : (bipartiteSubgraph A).Walk u v) :
    (p.darts.map (fun d ↦ dartSign d • simplexProductVertex m n (dartPair d))).sum =
      signedVertexEmbed m n u - signedVertexEmbed m n v := by
  induction p with
  | nil => simp
  | @cons u w v h q ih =>
    rw [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, dartSign_smul_vertex, ih]
    abel

private lemma nodup_map_dartPair_of_isTrail {m n : ℕ} {A : Finset (Fin m × Fin n)}
    {u v : Fin m ⊕ Fin n} {p : (bipartiteSubgraph A).Walk u v} (hp : p.IsTrail) :
    (p.darts.map dartPair).Nodup := by
  have hedges : p.edges =
      (p.darts.map dartPair).map (fun e : Fin m × Fin n ↦ s(Sum.inl e.1, Sum.inr e.2)) := by
    rw [SimpleGraph.Walk.edges_eq_map_darts, List.map_map]
    exact List.map_congr_left fun d _ ↦ dart_edge_eq d
  exact List.Nodup.of_map _ (hedges ▸ hp.edges_nodup)

private def listEdgeCoeff {m n : ℕ} {A : Finset (Fin m × Fin n)} :
    List ((bipartiteSubgraph A).Dart) → Fin m × Fin n → ℝ
  | [] => 0
  | d :: ds => Function.update (listEdgeCoeff ds) (dartPair d) (dartSign d)

private lemma listEdgeCoeff_eq_zero_of_not_mem {m n : ℕ} {A : Finset (Fin m × Fin n)}
    {L : List ((bipartiteSubgraph A).Dart)} {e : Fin m × Fin n}
    (he : e ∉ L.map dartPair) : listEdgeCoeff L e = 0 := by
  induction L with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at he
    rw [listEdgeCoeff, Function.update_of_ne he.1, ih he.2]

private lemma listEdgeCoeff_head {m n : ℕ} {A : Finset (Fin m × Fin n)}
    (d : (bipartiteSubgraph A).Dart) (ds : List ((bipartiteSubgraph A).Dart)) :
    listEdgeCoeff (d :: ds) (dartPair d) = dartSign d := by
  rw [listEdgeCoeff, Function.update_self]

private lemma sum_listEdgeCoeff_smul {m n : ℕ} {A B : Finset (Fin m × Fin n)}
    {L : List ((bipartiteSubgraph A).Dart)} (hsub : ∀ d ∈ L, dartPair d ∈ B)
    (hnd : (L.map dartPair).Nodup) :
    ∑ e ∈ B, listEdgeCoeff L e • simplexProductVertex m n e =
      (L.map (fun d ↦ dartSign d • simplexProductVertex m n (dartPair d))).sum := by
  induction L with
  | nil => simp [listEdgeCoeff]
  | cons d ds ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hdB : dartPair d ∈ B := hsub d List.mem_cons_self
    rw [← Finset.add_sum_erase B _ hdB, listEdgeCoeff_head]
    have herase : ∑ e ∈ B.erase (dartPair d),
        listEdgeCoeff (d :: ds) e • simplexProductVertex m n e =
        ∑ e ∈ B.erase (dartPair d), listEdgeCoeff ds e • simplexProductVertex m n e :=
      Finset.sum_congr rfl fun e he ↦ by
        rw [listEdgeCoeff, Function.update_of_ne (Finset.mem_erase.mp he).1]
    have hrestore : ∑ e ∈ B.erase (dartPair d),
        listEdgeCoeff ds e • simplexProductVertex m n e =
        ∑ e ∈ B, listEdgeCoeff ds e • simplexProductVertex m n e := by
      rw [← Finset.add_sum_erase B _ hdB, listEdgeCoeff_eq_zero_of_not_mem hnd.1, zero_smul,
        zero_add]
    rw [herase, hrestore, ih (fun d' hd' ↦ hsub d' (List.mem_cons_of_mem d hd')) hnd.2]
    simp

private lemma sum_eq_zero_of_sum_smul_vertex_eq_zero {m n : ℕ} {B : Finset (Fin m × Fin n)}
    {c : Fin m × Fin n → ℝ}
    (hsum : ∑ e ∈ B, c e • simplexProductVertex m n e = 0) :
    ∑ e ∈ B, c e = 0 := by
  have h1 : ∑ i : Fin m, (∑ e ∈ B, c e • simplexProductVertex m n e).1 i = 0 := by
    rw [hsum]; simp
  rw [← h1]
  simp only [Prod.fst_sum, Prod.smul_fst, simplexProductVertex_fst, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp [← Finset.mul_sum]

private lemma isAcyclic_not_adj_of_forall_exists_other {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsAcyclic)
    (hdeg : ∀ u v, G.Adj u v → ∃ w ≠ u, G.Adj v w)
    {u₀ v₀ : V} (hadj₀ : G.Adj u₀ v₀) : False := by
  cases nonempty_fintype V
  have hpath : ∀ k : ℕ, ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = k + 1 := by
    intro k
    induction k with
    | zero => exact ⟨u₀, v₀, hadj₀.toWalk, hadj₀.isPath_toWalk, rfl⟩
    | succ k ih =>
      obtain ⟨u, v, p, hp, hlen⟩ := ih
      cases p with
      | nil => simp at hlen
      | @cons u u₁ v h q =>
        obtain ⟨w, hw_ne, huw⟩ := hdeg u₁ u h.symm
        have hw_not_mem : w ∉ (SimpleGraph.Walk.cons h q).support := fun hmem ↦ by
          have heq := hG.eq_snd_of_adj_start hp huw hmem
          rw [SimpleGraph.Walk.snd_cons] at heq
          exact hw_ne heq
        exact ⟨w, v, SimpleGraph.Walk.cons huw.symm (SimpleGraph.Walk.cons h q),
          hp.cons hw_not_mem, by simp [hlen]⟩
  obtain ⟨u, v, p, hp, hlen⟩ := hpath (Fintype.card V)
  have hcard : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
  have hsup : p.support.length = p.length + 1 := p.length_support
  omega

/-- **Simplex-forest correspondence** (De Loera–Rambau–Santos, Lemma 6.2.8(a)):
a subset `A` of vertices of $\Delta^{m-1} \times \Delta^{n-1}$ is affinely independent iff its
associated bipartite subgraph `bipartiteSubgraph A` of $K_{m,n}$ is acyclic (a forest). -/
theorem affineIndependent_iff_isAcyclic {m n : ℕ} (A : Finset (Fin m × Fin n)) :
    (bipartiteSubgraph A).IsAcyclic ↔
      AffineIndependent ℝ (fun e : A ↦ simplexProductVertex m n e.1) := by
  constructor
  · intro hAcyc
    have hlin : LinearIndependent ℝ (fun e : A ↦ simplexProductVertex m n e.1) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      let c : Fin m × Fin n → ℝ := fun e ↦ if he : e ∈ A then g ⟨e, he⟩ else 0
      have hc_sum : ∑ e ∈ A, c e • simplexProductVertex m n e = 0 := by
        rw [← hg, ← Finset.sum_coe_sort A]
        exact Finset.sum_congr rfl fun e _ ↦ by simp [c, e.2]
      let A' : Finset (Fin m × Fin n) := A.filter fun e ↦ c e ≠ 0
      have hc_sum' : ∑ e ∈ A', c e • simplexProductVertex m n e = 0 := by
        rw [← hc_sum]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun e he he' ↦ ?_
        have hce : c e = 0 := not_not.mp fun hne ↦ he' (Finset.mem_filter.mpr ⟨he, hne⟩)
        rw [hce, zero_smul]
      have hA'empty : A' = ∅ := by
        by_contra hne
        obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hAcyc' : (bipartiteSubgraph A').IsAcyclic :=
          hAcyc.anti (bipartiteSubgraph_mono (Finset.filter_subset _ _))
        have hdeg : ∀ u v, (bipartiteSubgraph A').Adj u v →
            ∃ w ≠ u, (bipartiteSubgraph A').Adj v w := by
          intro u v hadj
          obtain ⟨i, j, hij, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
            (bipartiteSubgraph_adj_iff u v).mp hadj
          · by_contra hno
            push Not at hno
            have h2 := congrFun (congrArg Prod.snd hc_sum') j
            simp only [Prod.snd_sum, Prod.smul_snd, simplexProductVertex_snd, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
              Prod.snd_zero, Pi.zero_apply] at h2
            rw [Finset.sum_eq_single (i, j)] at h2
            · simp only [↓reduceIte] at h2
              exact (Finset.mem_filter.mp hij).2 h2
            · intro e heA' he_ne
              split_ifs with hej
              · exfalso
                have hadj_e : (bipartiteSubgraph A').Adj (Sum.inr j) (Sum.inl e.1) := by
                  rw [bipartiteSubgraph_adj_inr_inl]
                  exact hej ▸ heA'
                have h_inl_eq : (Sum.inl e.1 : Fin m ⊕ Fin n) = Sum.inl i := by
                  by_contra hne_u
                  exact hno (Sum.inl e.1) hne_u hadj_e
                exact he_ne (Prod.ext (Sum.inl.inj h_inl_eq) hej.symm)
              · rfl
            · intro hnot; exact (hnot hij).elim
          · by_contra hno
            push Not at hno
            have h1 := congrFun (congrArg Prod.fst hc_sum') i
            simp only [Prod.fst_sum, Prod.smul_fst, simplexProductVertex_fst, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
              Prod.fst_zero, Pi.zero_apply] at h1
            rw [Finset.sum_eq_single (i, j)] at h1
            · simp only [↓reduceIte] at h1
              exact (Finset.mem_filter.mp hij).2 h1
            · intro e heA' he_ne
              split_ifs with hei
              · exfalso
                have hadj_e : (bipartiteSubgraph A').Adj (Sum.inl i) (Sum.inr e.2) := by
                  rw [bipartiteSubgraph_adj_inl_inr]
                  exact hei ▸ heA'
                have h_inr_eq : (Sum.inr e.2 : Fin m ⊕ Fin n) = Sum.inr j := by
                  by_contra hne_u
                  exact hno (Sum.inr e.2) hne_u hadj_e
                exact he_ne (Prod.ext hei.symm (Sum.inr.inj h_inr_eq))
              · rfl
            · intro hnot; exact (hnot hij).elim
        exact isAcyclic_not_adj_of_forall_exists_other hAcyc' hdeg
          ((bipartiteSubgraph_adj_inl_inr e₀.1 e₀.2).mpr he₀)
      intro ⟨e, heA⟩
      by_contra hge
      have heA' : e ∈ A' := Finset.mem_filter.mpr ⟨heA, by simpa [c, heA] using hge⟩
      rw [hA'empty] at heA'
      exact Finset.notMem_empty e heA'
    exact hlin.affineIndependent
  · intro hAff
    by_contra hNotAcyc
    obtain ⟨u, p, hp⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hNotAcyc
    have hnd : (p.darts.map dartPair).Nodup := nodup_map_dartPair_of_isTrail hp.isTrail
    let c := listEdgeCoeff p.darts
    have hsum_vec : ∑ e ∈ A, c e • simplexProductVertex m n e = 0 := by
      rw [sum_listEdgeCoeff_smul (fun d _ ↦ dartPair_mem d) hnd, sum_darts_walk, sub_self]
    have hsum_sc : ∑ e ∈ A, c e = 0 := sum_eq_zero_of_sum_smul_vertex_eq_zero hsum_vec
    let w : A → ℝ := fun e ↦ c e.1
    have hw_sum : ∑ e : A, w e = 0 := by
      simpa [w] using (Finset.sum_coe_sort A c).trans hsum_sc
    have hw_lin : ∑ e : A, w e • simplexProductVertex m n e.1 = 0 := by
      simpa [w] using
        (Finset.sum_coe_sort A (fun e ↦ c e • simplexProductVertex m n e)).trans hsum_vec
    have hw_zero := affineIndependent_iff.mp hAff Finset.univ w hw_sum hw_lin
    cases hp_cons : p with
    | nil => exact hp.ne_nil hp_cons
    | @cons u v _ h q =>
      let d₀ : (bipartiteSubgraph A).Dart := ⟨(u, v), h⟩
      have hd₀ : c (dartPair d₀) = dartSign d₀ := by
        simpa [c, hp_cons, d₀] using listEdgeCoeff_head d₀ q.darts
      have hzero : c (dartPair d₀) = 0 :=
        hw_zero ⟨dartPair d₀, dartPair_mem d₀⟩ (Finset.mem_univ _)
      exact dartSign_ne_zero d₀ (hd₀.symm.trans hzero)

/-- Vertex subset $\{(\mathbf{e}_1, \mathbf{e}_1), (\mathbf{e}_1, \mathbf{e}_2),
(\mathbf{e}_2, \mathbf{e}_2)\}$ of the shaded 2-simplex in Example 2.16 (`ex:covector-graphs`)
for $m = n = 2$. -/
def covectorGraphExVertices : Finset (Fin 2 × Fin 2) :=
  {(0, 0), (0, 1), (1, 1)}

/-- Defining formula for `covectorGraphExVertices`. -/
lemma covectorGraphExVertices_def :
    covectorGraphExVertices = ({(0, 0), (0, 1), (1, 1)} : Finset (Fin 2 × Fin 2)) := by rfl

/-- In `ex:covector-graphs`, the top-left vertex `(0, 1)` ($(\mathbf{e}_1, \mathbf{e}_2)$)
corresponds to the edge between left vertex `0` ($l_1$) and right vertex `1` ($r_2$). -/
theorem covectorGraphEx_adj_topLeft :
    (0, 1) ∈ covectorGraphExVertices ∧
      (bipartiteSubgraph covectorGraphExVertices).Adj (Sum.inl 0) (Sum.inr 1) := by
  simp [covectorGraphExVertices_def]

/-- The three vertices of the shaded 2-simplex in Example 2.16 (`ex:covector-graphs`) are
affinely independent in $\mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem covectorGraphEx_affineIndependent :
    AffineIndependent ℝ
      (fun e : covectorGraphExVertices ↦ simplexProductVertex 2 2 e.1) := by
  have hlin : LinearIndependent ℝ
      (fun e : covectorGraphExVertices ↦ simplexProductVertex 2 2 e.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let f : Fin 2 × Fin 2 → ℝ := fun p ↦
      if hp : p ∈ covectorGraphExVertices then g ⟨p, hp⟩ else 0
    have hsum : ∑ p ∈ covectorGraphExVertices, f p • simplexProductVertex 2 2 p = 0 := by
      rw [← hg, ← Finset.sum_coe_sort covectorGraphExVertices]
      exact Finset.sum_congr rfl fun e _ ↦ by simp [f, e.2]
    rw [covectorGraphExVertices_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at hsum
    have hf11 : f (1, 1) = 0 := by
      simpa [simplexProductVertex_def] using congrFun (congrArg Prod.fst hsum) 1
    have hf00 : f (0, 0) = 0 := by
      simpa [simplexProductVertex_def] using congrFun (congrArg Prod.snd hsum) 0
    have hf01 : f (0, 1) = 0 := by
      have h := congrFun (congrArg Prod.fst hsum) 0
      simpa [simplexProductVertex_def, hf00] using h
    rintro ⟨⟨i, j⟩, hij⟩
    have hfij : f (i, j) = g ⟨(i, j), hij⟩ := by simp [f, hij]
    rw [← hfij]
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hj0 : j = 0
      · subst hj0; exact hf00
      · have hj1 : j = 1 := by omega
        subst hj1; exact hf01
    · have hi1 : i = 1 := by omega
      subst hi1
      by_cases hj0 : j = 0
      · subst hj0; simp [covectorGraphExVertices_def] at hij
      · have hj1 : j = 1 := by omega
        subst hj1; exact hf11
  exact hlin.affineIndependent

/-- The bipartite graph of `covectorGraphExVertices` in Example 2.16 is a spanning tree of
$K_{2,2}$. -/
theorem covectorGraphEx_isTree :
    (bipartiteSubgraph covectorGraphExVertices).IsTree := by
  let G := bipartiteSubgraph covectorGraphExVertices
  have hadj00 : G.Adj (Sum.inl 0) (Sum.inr 0) := by simp [G, covectorGraphExVertices_def]
  have hadj01 : G.Adj (Sum.inl 0) (Sum.inr 1) := by simp [G, covectorGraphExVertices_def]
  have hadj11 : G.Adj (Sum.inl 1) (Sum.inr 1) := by simp [G, covectorGraphExVertices_def]
  have hreach : ∀ v : Fin 2 ⊕ Fin 2, G.Reachable (Sum.inl 0) v := fun v ↦ by
    rcases v with i | j
    · fin_cases i
      · exact SimpleGraph.Reachable.refl _
      · exact hadj01.reachable.trans hadj11.symm.reachable
    · fin_cases j
      · exact hadj00.reachable
      · exact hadj01.reachable
  have hconn : G.Connected := SimpleGraph.Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)
  exact ⟨hconn, (affineIndependent_iff_isAcyclic _).mpr covectorGraphEx_affineIndependent⟩

private lemma dartPair_fst_eq_of_fst_inl {m n : ℕ} {A : Finset (Fin m × Fin n)}
    {d : (bipartiteSubgraph A).Dart} {i : Fin m} (h : d.fst = Sum.inl i) :
    (dartPair d).1 = i := by
  rcases d with ⟨⟨u, v⟩, hadj⟩
  change u = Sum.inl i at h; subst h
  cases v with
  | inl _ => exact (bipartiteSubgraph_not_adj_inl_inl _ _ hadj).elim
  | inr _ => rfl

private lemma dartPair_snd_eq_of_fst_inr {m n : ℕ} {A : Finset (Fin m × Fin n)}
    {d : (bipartiteSubgraph A).Dart} {j : Fin n} (h : d.fst = Sum.inr j) :
    (dartPair d).2 = j := by
  rcases d with ⟨⟨u, v⟩, hadj⟩
  change u = Sum.inr j at h; subst h
  cases v with
  | inl _ => rfl
  | inr _ => exact (bipartiteSubgraph_not_adj_inr_inr _ _ hadj).elim

private lemma dartPair_eq_of_fst_snd {m n : ℕ} {A : Finset (Fin m × Fin n)}
    (d : (bipartiteSubgraph A).Dart) {i : Fin m} {j : Fin n}
    (h : (d.fst = Sum.inl i ∧ d.snd = Sum.inr j) ∨
      (d.fst = Sum.inr j ∧ d.snd = Sum.inl i)) :
    dartPair d = (i, j) := by
  rcases d with ⟨⟨u, v⟩, hadj⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · change u = Sum.inl i at h1; change v = Sum.inr j at h2; subst h1 h2; rfl
  · change u = Sum.inr j at h1; change v = Sum.inl i at h2; subst h1 h2; rfl

private lemma exists_other_edge_of_walk_not_nil {m n : ℕ} {A : Finset (Fin m × Fin n)}
    {u w : Fin m ⊕ Fin n} {q : (bipartiteSubgraph A).Walk w u}
    (hq_nnil : ¬ q.Nil) (d₀ : (bipartiteSubgraph A).Dart)
    (hd₀_not_mem : d₀.edge ∉ q.edges) :
    ∃ d : (bipartiteSubgraph A).Dart, d.fst = w ∧ dartPair d ∈ A.erase (dartPair d₀) := by
  cases q with
  | nil => exact (hq_nnil SimpleGraph.Walk.Nil.nil).elim
  | @cons w z _ h₁ q₁ =>
    let d₁ : (bipartiteSubgraph A).Dart := ⟨(w, z), h₁⟩
    refine ⟨d₁, rfl, Finset.mem_erase.mpr ⟨fun heq ↦ hd₀_not_mem ?_, dartPair_mem d₁⟩⟩
    have hedge_eq : d₀.edge = d₁.edge := by rw [dart_edge_eq d₀, dart_edge_eq d₁, heq]
    rw [hedge_eq, SimpleGraph.Walk.edges_cons]
    exact List.mem_cons_self

/-- **Cycle-deletion spanning-forest refinement**: if `A` covers all left vertices in `Fin m` and
all right vertices in `Fin n`, there is a spanning forest `F ⊆ A` whose vertices have the exact
same `affineSpan` as `A`. -/
theorem exists_spanning_forest_subset {m n : ℕ} {A : Finset (Fin m × Fin n)}
    (hcov : (∀ i : Fin m, ∃ j : Fin n, (i, j) ∈ A) ∧ (∀ j : Fin n, ∃ i : Fin m, (i, j) ∈ A)) :
    ∃ F ⊆ A, (bipartiteSubgraph F).IsAcyclic ∧
      ((∀ i : Fin m, ∃ j : Fin n, (i, j) ∈ F) ∧ (∀ j : Fin n, ∃ i : Fin m, (i, j) ∈ F)) ∧
      affineSpan ℝ ((F : Set (Fin m × Fin n)).image (simplexProductVertex m n)) =
        affineSpan ℝ ((A : Set (Fin m × Fin n)).image (simplexProductVertex m n)) := by
  induction hk : A.card using Nat.strong_induction_on generalizing A with
  | _ k ih =>
    by_cases hAcyc : (bipartiteSubgraph A).IsAcyclic
    · exact ⟨A, Finset.Subset.rfl, hAcyc, hcov, rfl⟩
    · obtain ⟨u, p, hp⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hAcyc
      cases hp_eq : p with
      | nil => exact (hp.ne_nil hp_eq).elim
      | @cons u w _ h q =>
        have hp' : (SimpleGraph.Walk.cons h q).IsCycle := hp_eq ▸ hp
        have hq_nnil : ¬ q.Nil := SimpleGraph.Walk.not_nil_of_isCycle_cons hp'
        have huw_not_mem : s(u, w) ∉ q.edges :=
          ((SimpleGraph.Walk.cons_isCycle_iff q h).mp hp').2
        let d₀ : (bipartiteSubgraph A).Dart := ⟨(u, w), h⟩
        let e₀ : Fin m × Fin n := dartPair d₀
        have he₀A : e₀ ∈ A := dartPair_mem d₀
        let A₁ : Finset (Fin m × Fin n) := A.erase e₀
        obtain ⟨d_w, hdw_fst, hdw_mem⟩ :=
          exists_other_edge_of_walk_not_nil hq_nnil d₀ huw_not_mem
        have hqrev_nnil : ¬ q.reverse.Nil := fun hnil ↦
          hq_nnil (SimpleGraph.Walk.length_eq_zero_iff.mp
            (by simpa using SimpleGraph.Walk.length_eq_zero_iff.mpr hnil))
        have huw_not_mem_rev : d₀.edge ∉ q.reverse.edges := by
          rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
          exact huw_not_mem
        obtain ⟨d_u, hdu_fst, hdu_mem⟩ :=
          exists_other_edge_of_walk_not_nil hqrev_nnil d₀ huw_not_mem_rev
        have hcov_endpoints : (∃ j, (e₀.1, j) ∈ A₁) ∧ (∃ i, (i, e₀.2) ∈ A₁) := by
          obtain ⟨i₀, j₀, -, ⟨hu_eq, hw_eq⟩ | ⟨hu_eq, hw_eq⟩⟩ :=
            (bipartiteSubgraph_adj_iff u w).mp h
          · rw [show e₀ = (i₀, j₀) from dartPair_eq_of_fst_snd d₀ (Or.inl ⟨hu_eq, hw_eq⟩)]
            have h1 := dartPair_fst_eq_of_fst_inl (hdu_fst.trans hu_eq)
            have h2 := dartPair_snd_eq_of_fst_inr (hdw_fst.trans hw_eq)
            exact ⟨⟨(dartPair d_u).2, h1 ▸ hdu_mem⟩, ⟨(dartPair d_w).1, h2 ▸ hdw_mem⟩⟩
          · rw [show e₀ = (i₀, j₀) from dartPair_eq_of_fst_snd d₀ (Or.inr ⟨hu_eq, hw_eq⟩)]
            have h1 := dartPair_fst_eq_of_fst_inl (hdw_fst.trans hw_eq)
            have h2 := dartPair_snd_eq_of_fst_inr (hdu_fst.trans hu_eq)
            exact ⟨⟨(dartPair d_w).2, h1 ▸ hdw_mem⟩, ⟨(dartPair d_u).1, h2 ▸ hdu_mem⟩⟩
        have hcov₁ : (∀ i : Fin m, ∃ j : Fin n, (i, j) ∈ A₁) ∧
            (∀ j : Fin n, ∃ i : Fin m, (i, j) ∈ A₁) := by
          refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
          · by_cases hi : i = e₀.1
            · exact hi ▸ hcov_endpoints.1
            · obtain ⟨j, hj⟩ := hcov.1 i
              exact ⟨j, Finset.mem_erase.mpr ⟨fun heq ↦ hi (congrArg Prod.fst heq), hj⟩⟩
          · by_cases hj : j = e₀.2
            · exact hj ▸ hcov_endpoints.2
            · obtain ⟨i, hi⟩ := hcov.2 j
              exact ⟨i, Finset.mem_erase.mpr ⟨fun heq ↦ hj (congrArg Prod.snd heq), hi⟩⟩
        have hspan₁ :
            affineSpan ℝ ((A₁ : Set (Fin m × Fin n)).image (simplexProductVertex m n)) =
              affineSpan ℝ ((A : Set (Fin m × Fin n)).image (simplexProductVertex m n)) := by
          refine le_antisymm
            (affineSpan_mono ℝ (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset e₀ A))))
            (affineSpan_le.mpr ?_)
          rintro _ ⟨e, heA, rfl⟩
          by_cases he : e = e₀
          · subst he
            have hnd : ((SimpleGraph.Walk.cons h q).darts.map dartPair).Nodup :=
              nodup_map_dartPair_of_isTrail hp'.isTrail
            let c := listEdgeCoeff (SimpleGraph.Walk.cons h q).darts
            have hsum_vec : ∑ x ∈ A, c x • simplexProductVertex m n x = 0 := by
              rw [sum_listEdgeCoeff_smul (fun d _ ↦ dartPair_mem d) hnd, sum_darts_walk, sub_self]
            have hsum_sc : ∑ x ∈ A, c x = 0 := sum_eq_zero_of_sum_smul_vertex_eq_zero hsum_vec
            have hc₀ : c e₀ = dartSign d₀ := listEdgeCoeff_head d₀ q.darts
            have hc₀_ne : c e₀ ≠ 0 := hc₀ ▸ dartSign_ne_zero d₀
            have hsplit_sc : c e₀ + ∑ x ∈ A₁, c x = 0 := by
              simpa [A₁] using (Finset.add_sum_erase A c he₀A).trans hsum_sc
            have hsplit_vec : c e₀ • simplexProductVertex m n e₀ +
                ∑ x ∈ A₁, c x • simplexProductVertex m n x = 0 := by
              simpa [A₁] using
                (Finset.add_sum_erase A (fun x ↦ c x • simplexProductVertex m n x) he₀A).trans
                  hsum_vec
            let wgt : A₁ → ℝ := fun x ↦ -(c e₀)⁻¹ * c x.1
            have hwgt_sum : ∑ x : A₁, wgt x = 1 := by
              have h1 : ∑ x : A₁, wgt x = -(c e₀)⁻¹ * ∑ x ∈ A₁, c x := by
                simp only [wgt, ← Finset.mul_sum, Finset.sum_coe_sort]
              have h2 : ∑ x ∈ A₁, c x = -c e₀ := by linarith
              rw [h1, h2]
              field_simp
            have hwgt_comb : Finset.univ.affineCombination ℝ
                (fun x : A₁ ↦ simplexProductVertex m n x.1) wgt =
                simplexProductVertex m n e₀ := by
              rw [Finset.affineCombination_eq_linear_combination _ _ _ hwgt_sum]
              have h1 : ∑ x : A₁, wgt x • simplexProductVertex m n x.1 =
                  (-(c e₀)⁻¹) • ∑ x ∈ A₁, c x • simplexProductVertex m n x := by
                rw [Finset.smul_sum, ← Finset.sum_coe_sort A₁]
                exact Finset.sum_congr rfl fun x _ ↦ by simp [wgt, smul_smul]
              have h2 : ∑ x ∈ A₁, c x • simplexProductVertex m n x =
                  -(c e₀ • simplexProductVertex m n e₀) := eq_neg_of_add_eq_zero_right hsplit_vec
              rw [h1, h2, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hc₀_ne,
                one_smul]
            have hmem := affineCombination_mem_affineSpan hwgt_sum
              (fun x : A₁ ↦ simplexProductVertex m n x.1)
            have hrange : Set.range (fun x : A₁ ↦ simplexProductVertex m n x.1) =
                (A₁ : Set (Fin m × Fin n)).image (simplexProductVertex m n) := by
              ext y; simp
            rwa [hwgt_comb, hrange] at hmem
          · exact subset_affineSpan ℝ _ ⟨e, Finset.mem_erase.mpr ⟨he, heA⟩, rfl⟩
        have hcard_lt : A₁.card < k := hk ▸ Finset.card_erase_lt_of_mem he₀A
        obtain ⟨F, hFA₁, hFacyc, hFcov, hFspan⟩ := ih A₁.card hcard_lt hcov₁ rfl
        exact ⟨F, hFA₁.trans (Finset.erase_subset e₀ A), hFacyc, hFcov, hFspan.trans hspan₁⟩

/-- Equality of `affineSpan` on vertex subsets implies equality of `Convex.affineDim` and
inclusion of `intrinsicInterior` on `simplexProductCell`. -/
lemma affineDim_eq_and_intrinsicInterior_mono_of_affineSpan_eq {m n : ℕ}
    {F A : Finset (Fin m × Fin n)} (hFA : F ⊆ A)
    (hspan : affineSpan ℝ ((F : Set (Fin m × Fin n)).image (simplexProductVertex m n)) =
      affineSpan ℝ ((A : Set (Fin m × Fin n)).image (simplexProductVertex m n))) :
    Convex.affineDim (simplexProductCell F) = Convex.affineDim (simplexProductCell A) ∧
      intrinsicInterior ℝ (simplexProductCell F) ⊆
        intrinsicInterior ℝ (simplexProductCell A) := by
  have hspan_cell : affineSpan ℝ (simplexProductCell F) =
      affineSpan ℝ (simplexProductCell A) := by
    rw [simplexProductCell_def, simplexProductCell_def, affineSpan_convexHull,
      affineSpan_convexHull, hspan]
  refine ⟨?_, TauCeti.intrinsicInterior_mono_of_affineSpan_eq (simplexProductCell_mono hFA)
    hspan_cell⟩
  rw [Convex.affineDim_eq_finrank_direction_affineSpan,
    Convex.affineDim_eq_finrank_direction_affineSpan, hspan_cell]

/-- Fractional-matching edge weight $\lambda(e) = \frac{1}{n \cdot \deg(r(e))}$ (`eqn:lambda-defn`)
for a bipartite edge set `F`. -/
noncomputable def forestEdgeWeight {m n : ℕ} (F : Finset (Fin m × Fin n))
    (e : Fin m × Fin n) : ℝ :=
  ((n : ℝ) * ((F.filter fun e' ↦ e'.2 = e.2).card : ℝ))⁻¹

/-- Defining formula for `forestEdgeWeight`. -/
lemma forestEdgeWeight_def {m n : ℕ} (F : Finset (Fin m × Fin n)) (e : Fin m × Fin n) :
    forestEdgeWeight F e = ((n : ℝ) * ((F.filter fun e' ↦ e'.2 = e.2).card : ℝ))⁻¹ := by rfl

/-- Evaluation formula for `forestEdgeWeight`. -/
@[simp, grind =] lemma forestEdgeWeight_apply {m n : ℕ} (F : Finset (Fin m × Fin n))
    (e : Fin m × Fin n) :
    forestEdgeWeight F e = ((n : ℝ) * ((F.filter fun e' ↦ e'.2 = e.2).card : ℝ))⁻¹ := by rfl

/-- Left-vertex weight $w_i = \sum_{\ell(e) = i} \lambda(e)$ (`eqn:w-defn`) induced by
`forestEdgeWeight F`. -/
noncomputable def forestLeftWeight {m n : ℕ} (F : Finset (Fin m × Fin n)) (i : Fin m) : ℝ :=
  ∑ e ∈ F.filter (fun e' ↦ e'.1 = i), forestEdgeWeight F e

/-- Defining formula for `forestLeftWeight`. -/
lemma forestLeftWeight_def {m n : ℕ} (F : Finset (Fin m × Fin n)) (i : Fin m) :
    forestLeftWeight F i = ∑ e ∈ F.filter (fun e' ↦ e'.1 = i), forestEdgeWeight F e := by rfl

/-- Evaluation formula for `forestLeftWeight`. -/
@[simp, grind =] lemma forestLeftWeight_apply {m n : ℕ} (F : Finset (Fin m × Fin n))
    (i : Fin m) :
    forestLeftWeight F i = ∑ e ∈ F.filter (fun e' ↦ e'.1 = i), forestEdgeWeight F e := by rfl

/-- For `0 < n` and any edge `e ∈ F`, `forestEdgeWeight F e` is strictly positive. -/
lemma forestEdgeWeight_pos {m n : ℕ} (hn : 0 < n) {F : Finset (Fin m × Fin n)}
    {e : Fin m × Fin n} (he : e ∈ F) : 0 < forestEdgeWeight F e := by
  rw [forestEdgeWeight_apply, inv_pos]
  have hne : (F.filter fun e' ↦ e'.2 = e.2).Nonempty :=
    ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
  exact mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hne.card_pos)

/-- Right-degree sum identity (`eqn:right-sums`): if `F` covers right vertex `j`, the weights of
edges in `F` incident to `j` sum to $1 / n$. -/
theorem right_sum_forestEdgeWeight {m n : ℕ} {F : Finset (Fin m × Fin n)}
    (hright : ∀ j : Fin n, ∃ i : Fin m, (i, j) ∈ F) (j : Fin n) :
    ∑ e ∈ F.filter (fun e' ↦ e'.2 = j), forestEdgeWeight F e = (n : ℝ)⁻¹ := by
  set S := F.filter (fun e' ↦ e'.2 = j)
  obtain ⟨i, hi⟩ := hright j
  have hSne : S.Nonempty := ⟨(i, j), Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSne.card_pos.ne'
  have hconst : ∀ e ∈ S, forestEdgeWeight F e = ((n : ℝ) * (S.card : ℝ))⁻¹ := fun e he ↦ by
    have hej : e.2 = j := (Finset.mem_filter.mp he).2
    simp [forestEdgeWeight_apply, hej, S]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_inv_rev,
    mul_inv_cancel_left₀ hcard_ne]

/-- Total edge-weight sum over `F` equals `1` when `0 < n` and `F` covers all right vertices. -/
lemma sum_forestEdgeWeight_eq_one {m n : ℕ} (hn : 0 < n) {F : Finset (Fin m × Fin n)}
    (hright : ∀ j : Fin n, ∃ i : Fin m, (i, j) ∈ F) :
    ∑ e ∈ F, forestEdgeWeight F e = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  simp_rw [right_sum_forestEdgeWeight hright]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_ne]

/-- Weight-vector normalization (`eqn:w-sum`): for `0 < n` and `F` covering both left and right
vertices, `forestLeftWeight F` is a valid `IsWeightVector`. -/
theorem isWeightVector_forestLeftWeight {m n : ℕ} (hn : 0 < n)
    {F : Finset (Fin m × Fin n)}
    (hleft : ∀ i : Fin m, ∃ j : Fin n, (i, j) ∈ F)
    (hright : ∀ j : Fin n, ∃ i : Fin m, (i, j) ∈ F) :
    IsWeightVector (forestLeftWeight F) := by
  rw [isWeightVector_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hleft i
    rw [forestLeftWeight_apply]
    exact Finset.sum_pos (fun e he ↦ forestEdgeWeight_pos hn (Finset.mem_filter.mp he).1)
      ⟨(i, j), Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
  · simp only [forestLeftWeight_apply]
    rw [Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    exact sum_forestEdgeWeight_eq_one hn hright

/-- Convex combination of vertices in `F` with `forestEdgeWeight F` evaluates to
`(forestLeftWeight F, (n : ℝ)⁻¹ • (1 : Fin n → ℝ))`. -/
theorem sum_forestEdgeWeight_smul_vertex {m n : ℕ} {F : Finset (Fin m × Fin n)}
    (hright : ∀ j : Fin n, ∃ i : Fin m, (i, j) ∈ F) :
    ∑ e ∈ F, forestEdgeWeight F e • simplexProductVertex m n e =
      (forestLeftWeight F, (n : ℝ)⁻¹ • (1 : Fin n → ℝ)) := by
  ext k
  · simp only [Prod.fst_sum, Prod.smul_fst, simplexProductVertex_fst, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      forestLeftWeight_apply]
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext e; simp [eq_comm]) fun _ _ ↦ rfl
  · simp only [Prod.snd_sum, Prod.smul_snd, simplexProductVertex_snd, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Pi.one_apply]
    rw [← Finset.sum_filter]
    have hfilt : F.filter (fun x ↦ k = x.2) = F.filter (fun e' ↦ e'.2 = k) := by
      ext e; simp [eq_comm]
    rw [hfilt, right_sum_forestEdgeWeight hright k]

/-- For a spanning forest `F` of $K_{m,n}$ (`0 < n`),
`(forestLeftWeight F, (n : ℝ)⁻¹ • (1 : Fin n → ℝ))` belongs to the relative interior
`intrinsicInterior ℝ (simplexProductCell F)`. -/
theorem forestLeftWeight_mem_intrinsicInterior_simplexProductCell {m n : ℕ} (hn : 0 < n)
    {F : Finset (Fin m × Fin n)} (hAcyc : (bipartiteSubgraph F).IsAcyclic)
    (hright : ∀ j : Fin n, ∃ i : Fin m, (i, j) ∈ F) :
    (forestLeftWeight F, (n : ℝ)⁻¹ • (1 : Fin n → ℝ)) ∈
      intrinsicInterior ℝ (simplexProductCell F) := by
  have hAff : AffineIndependent ℝ (fun e : F ↦ simplexProductVertex m n e.1) :=
    (affineIndependent_iff_isAcyclic F).mp hAcyc
  have hcell : simplexProductCell F =
      convexHull ℝ (Set.range fun e : F ↦ simplexProductVertex m n e.1) := by
    rw [simplexProductCell_def]
    refine congrArg (convexHull ℝ) ?_
    ext x; simp
  rw [hcell, hAff.mem_intrinsicInterior_convexHull_iff]
  let w : F → ℝ := fun e ↦ forestEdgeWeight F e.1
  have hw_pos : ∀ e : F, 0 < w e := fun e ↦ forestEdgeWeight_pos hn e.2
  have hw_sum : ∑ e : F, w e = 1 := by
    simpa [w] using
      (Finset.sum_coe_sort F (forestEdgeWeight F)).trans (sum_forestEdgeWeight_eq_one hn hright)
  refine ⟨w, hw_pos, hw_sum, ?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
  simpa [w] using
    (Finset.sum_coe_sort F (fun e ↦ forestEdgeWeight F e • simplexProductVertex m n e)).trans
      (sum_forestEdgeWeight_smul_vertex hright)

/-- Cell-level form of Proposition 3.2: for any vertex subset `A` (`0 < m`, `0 < n`) spanning an
interior cell `simplexProductCell A` of $\Delta^{m-1} \times \Delta^{n-1}$, there exists a
normalized weight vector `w` with `(w, (n : ℝ)⁻¹ • (1 : Fin n → ℝ))` in
`intrinsicInterior ℝ (simplexProductCell A)`. -/
theorem exists_weightVector_mem_intrinsicInterior_simplexProductCell {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {A : Finset (Fin m × Fin n)}
    (hAint : IsInteriorProductCell m n (simplexProductCell A)) :
    ∃ w : Fin m → ℝ, IsWeightVector w ∧
      (w, (n : ℝ)⁻¹ • (1 : Fin n → ℝ)) ∈ intrinsicInterior ℝ (simplexProductCell A) := by
  have hcov := (isInteriorProductCell_simplexProductCell_iff hm).mp hAint
  obtain ⟨F, hFA, hFacyc, hFcov, hFspan⟩ := exists_spanning_forest_subset hcov
  have hmono := (affineDim_eq_and_intrinsicInterior_mono_of_affineSpan_eq hFA hFspan).2
  exact ⟨forestLeftWeight F, isWeightVector_forestLeftWeight hn hFcov.1 hFcov.2,
    hmono (forestLeftWeight_mem_intrinsicInterior_simplexProductCell hn hFacyc hFcov.2)⟩

/-- **Proposition 3.2 (`thm:simplex-weights`)**: given any polyhedral subdivision `S` of the
vertices of $\Delta^{m-1} \times \Delta^{n-1}$ (`0 < m`, `0 < n`) and any interior cell `C ∈ S`,
there exists a positive normalized weight vector `w : Fin m → ℝ` (`IsWeightVector w`) such that
`(w, (n : ℝ)⁻¹ • (1 : Fin n → ℝ))` lies in the relative interior `intrinsicInterior ℝ C`. -/
theorem thm_simplex_weights {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {S : Finset (Set ((Fin m → ℝ) × (Fin n → ℝ)))}
    (hS : IsSimplexProductSubdivision m n S)
    {C : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hCS : C ∈ S)
    (hCint : IsInteriorProductCell m n C) :
    ∃ w : Fin m → ℝ, IsWeightVector w ∧
      (w, (n : ℝ)⁻¹ • (1 : Fin n → ℝ)) ∈ intrinsicInterior ℝ C := by
  obtain ⟨A, -, rfl⟩ := hS.vertex_spanned C hCS
  exact exists_weightVector_mem_intrinsicInterior_simplexProductCell hm hn hCint

end SimplexWeights

end Papers.arxiv_2310_07732
