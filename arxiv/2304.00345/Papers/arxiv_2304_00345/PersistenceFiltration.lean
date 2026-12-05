module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong Chen, Jian Liu, Jie Wu, Guo-Wei Wei,
   "Persistent hyperdigraph homology and persistent hyperdigraph Laplacians", arXiv:2304.00345,
   https://arxiv.org/abs/2304.00345v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Papers.arxiv_2304_00345.Persistence

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-!
# Sublevel, Volume-Based, and Distance-Based Filtrations in Euclidean Space

Formalization of Sections 4.2 and 4.3 of `arXiv:2304.00345` under standard Lean axioms: sublevel,
volume-based, and distance-based filtrations with persistent homology, Laplacians, Hodge
decompositions, harmonic spaces, Fiedler values, and undirected reductions.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2304_00345

open AlgebraicTopology
open scoped Hypergraph InnerProductSpace Matrix

/-! ### 1. Sublevel filtrations on hyperdigraphs and hypergraphs -/

section SublevelFiltration
section SublevelHyperdigraph
variable {V : Type*} (H : Hyperdigraph V) (f : (Σ n, DirectedHyperedge V n) → ℝ)

/-- Sublevel hyperdigraph `H^f(a) = (V, {e ∈ E(H) | f e ≤ a})`. -/
def sublevelHyperdigraph (a : ℝ) : Hyperdigraph V where
  edgeSet := {e ∈ H.edgeSet | f e ≤ a}
/-- Membership characterization for `(sublevelHyperdigraph H f a).edgeSet`. -/
@[simp] theorem mem_sublevelHyperdigraph_edgeSet (a : ℝ) (e : Σ n, DirectedHyperedge V n) :
    e ∈ (sublevelHyperdigraph H f a).edgeSet ↔ e ∈ H.edgeSet ∧ f e ≤ a := Iff.rfl
/-- Degree-`p` edge membership characterization for `sublevelHyperdigraph H f a`. -/
theorem mem_sublevelHyperdigraph_edgesInDegree (a : ℝ) (p : ℕ) (e : DirectedHyperedge V p) :
    e ∈ (sublevelHyperdigraph H f a).edgesInDegree p ↔ e ∈ H.edgesInDegree p ∧ f ⟨p, e⟩ ≤ a :=
  Iff.rfl
/-- Sublevel persistence hyperdigraph `a ↦ sublevelHyperdigraph H f a`. -/
def sublevelPersistenceHyperdigraph : PersistenceHyperdigraph V where
  toFun := sublevelHyperdigraph H f
  mono' _ _ hab _ he := ⟨he.1, he.2.trans hab⟩
/-- Evaluation of `sublevelPersistenceHyperdigraph H f` at `a : ℝ`. -/
@[simp] theorem sublevelPersistenceHyperdigraph_apply (a : ℝ) :
    sublevelPersistenceHyperdigraph H f a = sublevelHyperdigraph H f a := rfl
/-- If `H` is undirected, then `sublevelPersistenceHyperdigraph H f` is undirected. -/
theorem sublevelPersistenceHyperdigraph_isUndirected (hH : H.IsUndirected) :
    (sublevelPersistenceHyperdigraph H f).IsUndirected := fun a _ _ he ↦
  hH ((mem_sublevelHyperdigraph_edgesInDegree H f a _ _).mp he).1
end SublevelHyperdigraph

section SublevelHypergraph
variable {V : Type*} (H : _root_.Hypergraph V) (f : Set V → ℝ)

/-- Sublevel hypergraph `H^f(a) = (V(H), {e ∈ E(H) | f e ≤ a})` on a hypergraph `H`. -/
def sublevelHypergraph (a : ℝ) : _root_.Hypergraph V where
  vertexSet := V(H)
  edgeSet := {e ∈ E(H) | f e ≤ a}
  subset_vertexSet_of_mem_edgeSet' _ he := H.subset_vertexSet_of_mem_edgeSet he.1
/-- Membership characterization for `E(sublevelHypergraph H f a)`. -/
@[simp] theorem mem_sublevelHypergraph_edgeSet (a : ℝ) (e : Set V) :
    e ∈ E(sublevelHypergraph H f a) ↔ e ∈ E(H) ∧ f e ≤ a := Iff.rfl
/-- Sublevel persistence hypergraph `a ↦ sublevelHypergraph H f a`. -/
def sublevelPersistenceHypergraph : PersistenceHypergraph V where
  toFun := sublevelHypergraph H f
  mono' _ _ hab := (_root_.Hypergraph.isSubhypergraph_iff).mpr
    ⟨Set.Subset.rfl, fun _ he ↦ ⟨he.1, he.2.trans hab⟩⟩
/-- Evaluation of `sublevelPersistenceHypergraph H f` at `a : ℝ`. -/
@[simp] theorem sublevelPersistenceHypergraph_apply (a : ℝ) :
    sublevelPersistenceHypergraph H f a = sublevelHypergraph H f a := rfl
end SublevelHypergraph
end SublevelFiltration

/-! ### 2. Euclidean volume-based filtration -/

section VolumeFiltration
section VolumeDefinitions
variable {V : Type*} [LinearOrder V] {d : ℕ} (coords : V → EuclideanSpace ℝ (Fin d))

/-- Difference-vector Gram matrix `Aᵀ A` of a directed `(p + 1)`-hyperedge under `coords`. -/
def edgeDiffGram {p : ℕ} (e : DirectedHyperedge V (p + 1)) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.gram ℝ fun i : Fin (p + 1) ↦
    coords (permCellEquivEmbedding V (p + 1) e i.succ) -
      coords (permCellEquivEmbedding V (p + 1) e 0)
/-- Matrix factorization `edgeDiffGram coords e = Aᵀ * A` with difference-vector columns. -/
theorem edgeDiffGram_eq_transpose_mul {p : ℕ} (e : DirectedHyperedge V (p + 1)) :
    let A : Matrix (Fin d) (Fin (p + 1)) ℝ := Matrix.of fun k i ↦
      (coords (permCellEquivEmbedding V (p + 1) e i.succ) -
        coords (permCellEquivEmbedding V (p + 1) e 0)) k
    edgeDiffGram coords e = Aᵀ * A := by
  intro A; ext i j; rw [edgeDiffGram, Matrix.gram_apply, PiLp.inner_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [A, mul_comm]
/-- Determinant of `edgeDiffGram coords e` is nonnegative via Gram positive semidefiniteness. -/
theorem det_edgeDiffGram_nonneg {p : ℕ} (e : DirectedHyperedge V (p + 1)) :
    0 ≤ (edgeDiffGram coords e).det := (Matrix.posSemidef_gram ℝ _).det_nonneg
/-- `|(edgeDiffGram coords e).det| = (edgeDiffGram coords e).det`. -/
@[simp] theorem abs_det_edgeDiffGram {p : ℕ} (e : DirectedHyperedge V (p + 1)) :
    |(edgeDiffGram coords e).det| = (edgeDiffGram coords e).det :=
  abs_of_nonneg (det_edgeDiffGram_nonneg coords e)
/-- Euclidean simplex volume of a directed hyperedge (`0` for `0`-hyperedges). -/
def hyperedgeVolume : (Σ n, DirectedHyperedge V n) → ℝ
  | ⟨0, _⟩ => 0
  | ⟨p + 1, e⟩ => (1 / ((p + 1).factorial : ℝ)) * Real.sqrt |(edgeDiffGram coords e).det|
/-- Volume of any directed `0`-hyperedge is `0`. -/
@[simp] theorem hyperedgeVolume_zero (e : DirectedHyperedge V 0) :
    hyperedgeVolume coords ⟨0, e⟩ = 0 := rfl
/-- Volume of a directed `(p + 1)`-hyperedge without absolute value via Gram PSD. -/
theorem hyperedgeVolume_succ_eq_sqrt_det {p : ℕ} (e : DirectedHyperedge V (p + 1)) :
    hyperedgeVolume coords ⟨p + 1, e⟩ =
      (1 / ((p + 1).factorial : ℝ)) * Real.sqrt (edgeDiffGram coords e).det := by
  change (1 / ((p + 1).factorial : ℝ)) * Real.sqrt |(edgeDiffGram coords e).det| = _
  rw [abs_det_edgeDiffGram]
/-- Volume-based filtration function `f(e) = ((p + 1)! * vol(e))^(1/(p + 1))` (`0` for `n = 0`). -/
def volumeFiltrationFun : (Σ n, DirectedHyperedge V n) → ℝ
  | ⟨0, _⟩ => 0
  | ⟨p + 1, e⟩ =>
      (((p + 1).factorial : ℝ) * hyperedgeVolume coords ⟨p + 1, e⟩) ^ (1 / ((p + 1 : ℕ) : ℝ))
/-- `volumeFiltrationFun` vanishes on directed `0`-hyperedges. -/
@[simp] theorem volumeFiltrationFun_zero (e : DirectedHyperedge V 0) :
    volumeFiltrationFun coords ⟨0, e⟩ = 0 := rfl
/-- Explicit formula `volumeFiltrationFun coords ⟨p + 1, e⟩ = |det(Aᵀ A)|^(1 / (2 * (p + 1)))`. -/
theorem volumeFiltrationFun_succ_eq {p : ℕ} (e : DirectedHyperedge V (p + 1)) :
    volumeFiltrationFun coords ⟨p + 1, e⟩ =
      |(edgeDiffGram coords e).det| ^ (1 / (2 * ((p + 1 : ℕ) : ℝ))) := by
  have hfac : ((p + 1).factorial : ℝ) ≠ 0 := by positivity
  change (((p + 1).factorial : ℝ) * ((1 / ((p + 1).factorial : ℝ)) *
    Real.sqrt |(edgeDiffGram coords e).det|)) ^ (1 / ((p + 1 : ℕ) : ℝ)) = _
  rw [← mul_assoc, mul_one_div_cancel hfac, one_mul, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (abs_nonneg _)]
  congr 1; field_simp
end VolumeDefinitions

section VolumeFiltrationConstructors
variable {V : Type*} [LinearOrder V] {d : ℕ}
/-- Euclidean volume-based persistence hyperdigraph. -/
def volumePersistenceHyperdigraph (H : Hyperdigraph V)
    (coords : V → EuclideanSpace ℝ (Fin d)) : PersistenceHyperdigraph V :=
  sublevelPersistenceHyperdigraph H (volumeFiltrationFun coords)
/-- Evaluation of `volumePersistenceHyperdigraph H coords` at `a : ℝ`. -/
@[simp] theorem volumePersistenceHyperdigraph_apply (H : Hyperdigraph V)
    (coords : V → EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    volumePersistenceHyperdigraph H coords a =
      sublevelHyperdigraph H (volumeFiltrationFun coords) a := rfl
/-- Persistent homology `H_p^{a,b}(H^f; R)` of `volumePersistenceHyperdigraph H coords`. -/
theorem volumePersistentHomology_eq_range (H : Hyperdigraph V)
    (coords : V → EuclideanSpace ℝ (Fin d)) {a b : ℝ} (hab : a ≤ b) (R : Type*) [Ring R]
    (p : ℕ) : PersistentHyperdigraphHomology (volumePersistenceHyperdigraph H coords) hab R p =
      LinearMap.range (persistentHyperdigraphHomologyMap
        (volumePersistenceHyperdigraph H coords) hab R p) := rfl
end VolumeFiltrationConstructors

section VolumePersistentLaplacian
variable {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
  (H : Hyperdigraph V) (coords : V → EuclideanSpace ℝ (Fin d)) {a b : ℝ} (hab : a ≤ b) (p : ℕ)

/-- Positive-degree formula for the volume-based persistent hyperdigraph Laplacian. -/
theorem volumePersistentLaplacian_succ :
    persistentHyperdigraphLaplacian (volumePersistenceHyperdigraph H coords) hab (p + 1) =
      persistentHyperdigraphBoundary (volumePersistenceHyperdigraph H coords) hab (p + 1) ∘L
        ContinuousLinearMap.adjoint (persistentHyperdigraphBoundary
          (volumePersistenceHyperdigraph H coords) hab (p + 1)) +
        ContinuousLinearMap.adjoint ((hyperdigraphHilbertComplex
          (volumePersistenceHyperdigraph H coords a)).d p) ∘L
          (hyperdigraphHilbertComplex (volumePersistenceHyperdigraph H coords a)).d p :=
  persistentHyperdigraphLaplacian_succ (volumePersistenceHyperdigraph H coords) hab p
/-- Orthogonal persistent Hodge decomposition for `volumePersistenceHyperdigraph H coords`. -/
theorem existsUnique_volumePersistent_hodge_decomposition
    (x : (hyperdigraphHilbertComplex (volumePersistenceHyperdigraph H coords a)).chain p) :
    ∃! hbc : LinearMap.ker (persistentHyperdigraphLaplacian (volumePersistenceHyperdigraph H coords)
        hab p).toLinearMap × LinearMap.range (persistentHyperdigraphBoundary
        (volumePersistenceHyperdigraph H coords) hab p).toLinearMap × LinearMap.range
        (ContinuousLinearMap.adjoint ((hyperdigraphHilbertComplex
          (volumePersistenceHyperdigraph H coords a)).outBoundary p)).toLinearMap,
      x = (hbc.1 : _) + (hbc.2.1 : _) + (hbc.2.2 : _) :=
  existsUnique_persistentHyperdigraph_hodge_decomposition _ hab p x
/-- Zero-eigenvalue multiplicity of the volume-based persistent Laplacian equals `β_p^{a,b}`. -/
theorem zeroEigenvalueCount_volumePersistentLaplacian_eq_betti : zeroEigenvalueCount
    (persistentHyperdigraphLaplacian (volumePersistenceHyperdigraph H coords) hab p)
    (isSymmetric_persistentHyperdigraphLaplacian (volumePersistenceHyperdigraph H coords) hab p) =
      persistentHyperdigraphBetti (volumePersistenceHyperdigraph H coords) hab ℝ p :=
  zeroEigenvalueCount_persistentHyperdigraphLaplacian_eq_persistentBetti _ hab p
/-- Linear isomorphism `ker Δ_p^{a,b} ≃ₗ[ℝ] ℋ_p^{a,b}` for the volume filtration. -/
def kerVolumePersistentLaplacianEquivHarmonicSpace : LinearMap.ker (persistentHyperdigraphLaplacian
    (volumePersistenceHyperdigraph H coords) hab p).toLinearMap ≃ₗ[ℝ]
      persistentHyperdigraphHarmonicSpace (volumePersistenceHyperdigraph H coords) hab p :=
  kerPersistentHyperdigraphLaplacianEquivHarmonicSpace _ hab p
/-- Persistent harmonic space isomorphism `ℋ_p^{a,b} ≃ₗ[ℝ] H_p^{a,b}` for volume filtration. -/
def volumePersistentHarmonicSpaceEquiv :
    persistentHyperdigraphHarmonicSpace (volumePersistenceHyperdigraph H coords) hab p ≃ₗ[ℝ]
      PersistentHyperdigraphHomology (volumePersistenceHyperdigraph H coords) hab ℝ p :=
  persistentHyperdigraphHarmonicSpaceEquiv (volumePersistenceHyperdigraph H coords) hab p
/-- Positivity and minimality of `persistentSmallestNonzeroEigenvalue` on volume filtration. -/
theorem volumePersistentSmallestNonzeroEigenvalue_pos_and_le (hlt : persistentHyperdigraphBetti
    (volumePersistenceHyperdigraph H coords) hab ℝ p < Module.finrank ℝ
      ((hyperdigraphHilbertComplex (volumePersistenceHyperdigraph H coords a)).chain p)) :
    0 < persistentSmallestNonzeroEigenvalue (volumePersistenceHyperdigraph H coords) hab p hlt ∧
      ∀ k, ascEigenvalue (persistentHyperdigraphLaplacian (volumePersistenceHyperdigraph H coords)
          hab p) (isSymmetric_persistentHyperdigraphLaplacian
          (volumePersistenceHyperdigraph H coords) hab p) k ≠ 0 →
        persistentSmallestNonzeroEigenvalue (volumePersistenceHyperdigraph H coords) hab p hlt ≤
          ascEigenvalue (persistentHyperdigraphLaplacian (volumePersistenceHyperdigraph H coords)
            hab p) (isSymmetric_persistentHyperdigraphLaplacian
            (volumePersistenceHyperdigraph H coords) hab p) k :=
  persistentSmallestNonzeroEigenvalue_pos_and_le (volumePersistenceHyperdigraph H coords) hab p hlt
end VolumePersistentLaplacian
end VolumeFiltration

/-! ### 3. Euclidean distance-based filtration -/

section DistanceFiltration
private theorem mem_cell_iff_exists_embedding {V : Type*} [LinearOrder V] {n : ℕ}
    (e : DirectedHyperedge V n) (u : V) :
    u ∈ (e.2.1.1 : Set V) ↔ ∃ i : Fin (n + 1), permCellEquivEmbedding V n e i = u := by
  rw [Finset.mem_coe, ← e.2.image_vertexEmbedding, Finset.mem_image]
  exact ⟨fun ⟨j, _, hj⟩ ↦ ⟨e.1.symm j, by simp [hj]⟩,
    fun ⟨i, hi⟩ ↦ ⟨e.1 i, Finset.mem_univ _, by simpa using hi⟩⟩

section DistanceDefinitions
variable {V : Type*} {d : ℕ}

section EdgeDist
variable [LinearOrder V] (coords : V → EuclideanSpace ℝ (Fin d))

/-- Maximum pairwise Euclidean distance between vertices of a directed hyperedge. -/
def edgeMaxPairwiseDist : (Σ n, DirectedHyperedge V n) → ℝ
  | ⟨n, e⟩ => Finset.univ.sup' Finset.univ_nonempty fun ij : Fin (n + 1) × Fin (n + 1) ↦
      dist (coords (permCellEquivEmbedding V n e ij.1))
        (coords (permCellEquivEmbedding V n e ij.2))
/-- `edgeMaxPairwiseDist` vanishes on directed `0`-hyperedges. -/
@[simp] theorem edgeMaxPairwiseDist_zero (e : DirectedHyperedge V 0) :
    edgeMaxPairwiseDist coords ⟨0, e⟩ = 0 := by
  refine le_antisymm ?_ (le_trans dist_nonneg (Finset.le_sup' (fun ij : Fin 1 × Fin 1 ↦
    dist (coords (permCellEquivEmbedding V 0 e ij.1))
      (coords (permCellEquivEmbedding V 0 e ij.2))) (Finset.mem_univ (0, 0))))
  rw [edgeMaxPairwiseDist, Finset.sup'_le_iff]; rintro ⟨i, j⟩ _; fin_cases i; fin_cases j; simp
/-- `edgeMaxPairwiseDist coords ⟨n, e⟩ ≤ a` iff all vertex pairs are at distance `≤ a`. -/
@[simp] theorem edgeMaxPairwiseDist_le_iff {n : ℕ} (e : DirectedHyperedge V n) (a : ℝ) :
    edgeMaxPairwiseDist coords ⟨n, e⟩ ≤ a ↔
      ∀ i j : Fin (n + 1), dist (coords (permCellEquivEmbedding V n e i))
        (coords (permCellEquivEmbedding V n e j)) ≤ a := by
  rw [edgeMaxPairwiseDist, Finset.sup'_le_iff]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h ⟨i, j⟩ _ ↦ h i j⟩
/-- Set-membership reformulation of `edgeMaxPairwiseDist_le_iff` showing permutation invariance. -/
theorem edgeMaxPairwiseDist_le_iff_mem_cell {n : ℕ} (e : DirectedHyperedge V n) (a : ℝ) :
    edgeMaxPairwiseDist coords ⟨n, e⟩ ≤ a ↔
      ∀ u ∈ (e.2.1.1 : Set V), ∀ v ∈ (e.2.1.1 : Set V), dist (coords u) (coords v) ≤ a := by
  rw [edgeMaxPairwiseDist_le_iff]
  exact ⟨fun h u hu v hv ↦ by
      obtain ⟨i, rfl⟩ := (mem_cell_iff_exists_embedding e u).mp hu
      obtain ⟨j, rfl⟩ := (mem_cell_iff_exists_embedding e v).mp hv; exact h i j,
    fun h i j ↦ h _ ((mem_cell_iff_exists_embedding e _).mpr ⟨i, rfl⟩)
      _ ((mem_cell_iff_exists_embedding e _).mpr ⟨j, rfl⟩)⟩
end EdgeDist

/-- Euclidean distance-based persistence hyperdigraph. -/
def distancePersistenceHyperdigraph [LinearOrder V] (H : Hyperdigraph V)
    (coords : V → EuclideanSpace ℝ (Fin d)) : PersistenceHyperdigraph V :=
  sublevelPersistenceHyperdigraph H (edgeMaxPairwiseDist coords)
/-- Evaluation of `distancePersistenceHyperdigraph H coords` at `a : ℝ`. -/
@[simp] theorem distancePersistenceHyperdigraph_apply [LinearOrder V] (H : Hyperdigraph V)
    (coords : V → EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    distancePersistenceHyperdigraph H coords a =
      sublevelHyperdigraph H (edgeMaxPairwiseDist coords) a := rfl
/-- Degree-`n` edge membership characterization for `distancePersistenceHyperdigraph H coords a`. -/
theorem mem_distancePersistenceHyperdigraph_edgesInDegree_iff [LinearOrder V]
    (H : Hyperdigraph V) (coords : V → EuclideanSpace ℝ (Fin d)) (a : ℝ) (n : ℕ)
    (e : DirectedHyperedge V n) :
    e ∈ (distancePersistenceHyperdigraph H coords a).edgesInDegree n ↔
      e ∈ H.edgesInDegree n ∧ ∀ i j : Fin (n + 1),
        dist (coords (permCellEquivEmbedding V n e i))
          (coords (permCellEquivEmbedding V n e j)) ≤ a := by
  rw [distancePersistenceHyperdigraph_apply, mem_sublevelHyperdigraph_edgesInDegree,
    edgeMaxPairwiseDist_le_iff]
/-- Euclidean distance-based sublevel hypergraph `H_a` (`∀ u ∈ e, ∀ v ∈ e, dist ... ≤ a`). -/
def distanceHypergraph (H : _root_.Hypergraph V) (coords : V → EuclideanSpace ℝ (Fin d))
    (a : ℝ) : _root_.Hypergraph V where
  vertexSet := V(H)
  edgeSet := {e ∈ E(H) | ∀ u ∈ e, ∀ v ∈ e, dist (coords u) (coords v) ≤ a}
  subset_vertexSet_of_mem_edgeSet' _ he := H.subset_vertexSet_of_mem_edgeSet he.1
/-- Vertex set of `distanceHypergraph H coords a` equals `V(H)`. -/
@[simp] theorem distanceHypergraph_vertexSet (H : _root_.Hypergraph V)
    (coords : V → EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    V(distanceHypergraph H coords a) = V(H) := rfl
/-- Membership characterization for `E(distanceHypergraph H coords a)`. -/
@[simp] theorem mem_distanceHypergraph_edgeSet (H : _root_.Hypergraph V)
    (coords : V → EuclideanSpace ℝ (Fin d)) (a : ℝ) (e : Set V) :
    e ∈ E(distanceHypergraph H coords a) ↔
      e ∈ E(H) ∧ ∀ u ∈ e, ∀ v ∈ e, dist (coords u) (coords v) ≤ a := Iff.rfl
/-- Euclidean distance-based persistence hypergraph `a ↦ distanceHypergraph H coords a`. -/
def distancePersistenceHypergraph (H : _root_.Hypergraph V)
    (coords : V → EuclideanSpace ℝ (Fin d)) : PersistenceHypergraph V where
  toFun := distanceHypergraph H coords
  mono' _ _ hab := (_root_.Hypergraph.isSubhypergraph_iff).mpr
    ⟨Set.Subset.rfl, fun _ he ↦ ⟨he.1, fun u hu v hv ↦ (he.2 u hu v hv).trans hab⟩⟩
/-- Evaluation of `distancePersistenceHypergraph H coords` at `a : ℝ`. -/
@[simp] theorem distancePersistenceHypergraph_apply (H : _root_.Hypergraph V)
    (coords : V → EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    distancePersistenceHypergraph H coords a = distanceHypergraph H coords a := rfl
/-- Reduction of `distancePersistenceHyperdigraph H coords` to `distancePersistenceHypergraph`. -/
theorem toPersistenceHypergraph_distancePersistenceHyperdigraph [LinearOrder V]
    (H : Hyperdigraph V) (coords : V → EuclideanSpace ℝ (Fin d)) :
    (distancePersistenceHyperdigraph H coords).toPersistenceHypergraph =
      distancePersistenceHypergraph (reducedHypergraph H) coords := by
  refine DFunLike.ext _ _ fun a ↦ ?_
  rw [PersistenceHyperdigraph.toPersistenceHypergraph_apply, distancePersistenceHyperdigraph_apply,
    distancePersistenceHypergraph_apply]; ext s
  · simp
  · simp only [mem_reducedHypergraph_edgeSet_iff, mem_sublevelHyperdigraph_edgeSet,
      mem_distanceHypergraph_edgeSet]
    exact ⟨fun ⟨n, σ, c, ⟨hc, hle⟩, hcs⟩ ↦
        ⟨⟨n, σ, c, hc, hcs⟩, hcs ▸ (edgeMaxPairwiseDist_le_iff_mem_cell coords (σ, c) a).mp hle⟩,
      fun ⟨⟨n, σ, c, hc, hcs⟩, hle⟩ ↦ ⟨n, σ, c,
        ⟨hc, (edgeMaxPairwiseDist_le_iff_mem_cell coords (σ, c) a).mpr (hcs ▸ hle)⟩, hcs⟩⟩
end DistanceDefinitions

section DistancePersistentBridges
variable {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}

section DistanceHyperdigraphBridges
variable (H : Hyperdigraph V) (coords : V → EuclideanSpace ℝ (Fin d)) {a b : ℝ} (hab : a ≤ b)
  (p : ℕ)

/-- Orthonormal-basis matrix formula for the distance-based persistent hyperdigraph Laplacian. -/
theorem toMatrix_distancePersistentLaplacian {ι₀ ι₁ ι₂ : Type*} [Fintype ι₀] [Fintype ι₁]
    [Fintype ι₂] [DecidableEq ι₁] (b₀ : OrthonormalBasis ι₀ ℝ
      (persistentHyperdigraphDomain (distancePersistenceHyperdigraph H coords) hab p))
    (b₁ : OrthonormalBasis ι₁ ℝ
      ((hyperdigraphHilbertComplex (distancePersistenceHyperdigraph H coords a)).chain p))
    (b₂ : OrthonormalBasis ι₂ ℝ
      ((hyperdigraphHilbertComplex (distancePersistenceHyperdigraph H coords a)).PrevChain p)) :
    (persistentHyperdigraphLaplacian (distancePersistenceHyperdigraph H coords) hab
        p).toLinearMap.toMatrix b₁.toBasis b₁.toBasis =
      (leftBoundaryMatrix (persistentHyperdigraphBoundary
        (distancePersistenceHyperdigraph H coords) hab p) b₀ b₁)ᵀ * leftBoundaryMatrix
        (persistentHyperdigraphBoundary (distancePersistenceHyperdigraph H coords) hab p) b₀ b₁ +
        leftBoundaryMatrix ((hyperdigraphHilbertComplex
          (distancePersistenceHyperdigraph H coords a)).outBoundary p) b₁ b₂ * (leftBoundaryMatrix
          ((hyperdigraphHilbertComplex (distancePersistenceHyperdigraph H coords a)).outBoundary p)
            b₁ b₂)ᵀ :=
  toMatrix_persistentHyperdigraphLaplacian (distancePersistenceHyperdigraph H coords) hab p b₀ b₁ b₂
/-- Orthogonal persistent Hodge decomposition for `distancePersistenceHyperdigraph H coords`. -/
theorem existsUnique_distancePersistent_hodge_decomposition
    (x : (hyperdigraphHilbertComplex (distancePersistenceHyperdigraph H coords a)).chain p) :
    ∃! hbc : LinearMap.ker (persistentHyperdigraphLaplacian
        (distancePersistenceHyperdigraph H coords) hab p).toLinearMap × LinearMap.range
        (persistentHyperdigraphBoundary (distancePersistenceHyperdigraph H coords) hab
          p).toLinearMap × LinearMap.range (ContinuousLinearMap.adjoint ((hyperdigraphHilbertComplex
          (distancePersistenceHyperdigraph H coords a)).outBoundary p)).toLinearMap,
      x = (hbc.1 : _) + (hbc.2.1 : _) + (hbc.2.2 : _) :=
  existsUnique_persistentHyperdigraph_hodge_decomposition _ hab p x
/-- Zero-eigenvalue count of distance persistent hyperdigraph Laplacian equals `β_p^{a,b}`. -/
theorem zeroEigenvalueCount_distancePersistentLaplacian_eq_betti : zeroEigenvalueCount
    (persistentHyperdigraphLaplacian (distancePersistenceHyperdigraph H coords) hab p)
    (isSymmetric_persistentHyperdigraphLaplacian (distancePersistenceHyperdigraph H coords)
      hab p) = persistentHyperdigraphBetti (distancePersistenceHyperdigraph H coords) hab ℝ p :=
  zeroEigenvalueCount_persistentHyperdigraphLaplacian_eq_persistentBetti _ hab p
/-- Canonical linear isomorphism `ker Δ_p^{a,b} ≃ₗ[ℝ] ℋ_p^{a,b}` for the distance filtration. -/
def kerDistancePersistentLaplacianEquivHarmonicSpace :
    LinearMap.ker (persistentHyperdigraphLaplacian
        (distancePersistenceHyperdigraph H coords) hab p).toLinearMap ≃ₗ[ℝ]
      persistentHyperdigraphHarmonicSpace (distancePersistenceHyperdigraph H coords) hab p :=
  kerPersistentHyperdigraphLaplacianEquivHarmonicSpace _ hab p
/-- Persistent harmonic space isomorphism `ℋ_p^{a,b} ≃ₗ[ℝ] H_p^{a,b}` for distance filtration. -/
def distancePersistentHarmonicSpaceEquiv :
    persistentHyperdigraphHarmonicSpace (distancePersistenceHyperdigraph H coords) hab p ≃ₗ[ℝ]
      PersistentHyperdigraphHomology (distancePersistenceHyperdigraph H coords) hab ℝ p :=
  persistentHyperdigraphHarmonicSpaceEquiv (distancePersistenceHyperdigraph H coords) hab p
/-- Positivity and minimality of `persistentSmallestNonzeroEigenvalue` on distance filtration. -/
theorem distancePersistentSmallestNonzeroEigenvalue_pos_and_le (hlt : persistentHyperdigraphBetti
    (distancePersistenceHyperdigraph H coords) hab ℝ p < Module.finrank ℝ
      ((hyperdigraphHilbertComplex (distancePersistenceHyperdigraph H coords a)).chain p)) :
    0 < persistentSmallestNonzeroEigenvalue (distancePersistenceHyperdigraph H coords) hab p hlt ∧
      ∀ k, ascEigenvalue (persistentHyperdigraphLaplacian (distancePersistenceHyperdigraph H
          coords) hab p) (isSymmetric_persistentHyperdigraphLaplacian
          (distancePersistenceHyperdigraph H coords) hab p) k ≠ 0 →
        persistentSmallestNonzeroEigenvalue (distancePersistenceHyperdigraph H coords) hab p hlt ≤
          ascEigenvalue (persistentHyperdigraphLaplacian (distancePersistenceHyperdigraph H
            coords) hab p) (isSymmetric_persistentHyperdigraphLaplacian
            (distancePersistenceHyperdigraph H coords) hab p) k :=
  persistentSmallestNonzeroEigenvalue_pos_and_le
    (distancePersistenceHyperdigraph H coords) hab p hlt
/-- Fiedler value characterization for `distancePersistenceHyperdigraph H coords`. -/
theorem zero_lt_fiedler_distancePersistentLaplacian_iff (hdim : 1 < Module.finrank ℝ
    ((hyperdigraphHilbertComplex (distancePersistenceHyperdigraph H coords a)).chain p)) :
    0 < ascEigenvalue (persistentHyperdigraphLaplacian (distancePersistenceHyperdigraph H coords)
        hab p) (isSymmetric_persistentHyperdigraphLaplacian
        (distancePersistenceHyperdigraph H coords) hab p) ⟨1, hdim⟩ ↔
      persistentHyperdigraphBetti (distancePersistenceHyperdigraph H coords) hab ℝ p ≤ 1 := by
  rw [← persistentBetti_inclusionChainHom_eq (distancePersistenceHyperdigraph H coords) hab p]
  exact zero_lt_ascEigenvalue_persistentLaplacian_one_iff_persistentBetti_le_one _ p hdim
end DistanceHyperdigraphBridges

section DistanceHypergraphBridges
variable (H : _root_.Hypergraph V) (coords : V → EuclideanSpace ℝ (Fin d)) {a b : ℝ} (hab : a ≤ b)
  (p : ℕ)

/-- Orthogonal persistent Hodge decomposition for `distancePersistenceHypergraph H coords`. -/
theorem existsUnique_distanceHypergraph_hodge_decomposition
    (x : (hypergraphHilbertComplex (distancePersistenceHypergraph H coords a)).chain p) :
    ∃! hbc : LinearMap.ker (persistentHypergraphLaplacian
        (distancePersistenceHypergraph H coords) hab p).toLinearMap × LinearMap.range
        (persistentHypergraphBoundary (distancePersistenceHypergraph H coords) hab
          p).toLinearMap × LinearMap.range (ContinuousLinearMap.adjoint ((hypergraphHilbertComplex
          (distancePersistenceHypergraph H coords a)).outBoundary p)).toLinearMap,
      x = (hbc.1 : _) + (hbc.2.1 : _) + (hbc.2.2 : _) :=
  existsUnique_persistentHypergraph_hodge_decomposition _ hab p x
/-- Zero-eigenvalue count of distance persistent hypergraph Laplacian equals `β_p^{a,b}`. -/
theorem zeroEigenvalueCount_distanceHypergraphLaplacian_eq_betti : zeroEigenvalueCount
    (persistentHypergraphLaplacian (distancePersistenceHypergraph H coords) hab p)
    (isSymmetric_persistentHypergraphLaplacian (distancePersistenceHypergraph H coords) hab p) =
      persistentHypergraphBetti (distancePersistenceHypergraph H coords) hab ℝ p :=
  zeroEigenvalueCount_persistentHypergraphLaplacian_eq_persistentBetti _ hab p
/-- Linear isomorphism `ker Δ_p^{a,b} ≃ₗ[ℝ] ℋ_p^{a,b}` for `distancePersistenceHypergraph`. -/
def kerDistanceHypergraphLaplacianEquivHarmonicSpace : LinearMap.ker
    (persistentHypergraphLaplacian (distancePersistenceHypergraph H coords) hab p).toLinearMap ≃ₗ[ℝ]
      persistentHypergraphHarmonicSpace (distancePersistenceHypergraph H coords) hab p :=
  (kerPersistentHypergraphLaplacianHomologyEquiv _ hab p).trans
    (persistentHypergraphHarmonicSpaceEquiv _ hab p).symm
/-- Persistent harmonic space isomorphism `ℋ_p^{a,b} ≃ₗ[ℝ] H_p^{a,b}` for distance hypergraph. -/
def distanceHypergraphHarmonicSpaceEquiv :
    persistentHypergraphHarmonicSpace (distancePersistenceHypergraph H coords) hab p ≃ₗ[ℝ]
      PersistentHypergraphHomology (distancePersistenceHypergraph H coords) hab ℝ p :=
  persistentHypergraphHarmonicSpaceEquiv (distancePersistenceHypergraph H coords) hab p
/-- Smallest nonzero eigenvalue of `persistentHypergraphLaplacian` on the distance filtration. -/
def distanceHypergraphSmallestNonzeroEigenvalue (hlt : persistentHypergraphBetti
    (distancePersistenceHypergraph H coords) hab ℝ p < Module.finrank ℝ
      ((hypergraphHilbertComplex (distancePersistenceHypergraph H coords a)).chain p)) : ℝ :=
  ascEigenvalue (persistentHypergraphLaplacian (distancePersistenceHypergraph H coords) hab p)
    (isSymmetric_persistentHypergraphLaplacian (distancePersistenceHypergraph H coords) hab p)
    ⟨persistentHypergraphBetti (distancePersistenceHypergraph H coords) hab ℝ p, hlt⟩
/-- Positivity and minimality of `distanceHypergraphSmallestNonzeroEigenvalue`. -/
theorem distanceHypergraphSmallestNonzeroEigenvalue_pos_and_le (hlt : persistentHypergraphBetti
    (distancePersistenceHypergraph H coords) hab ℝ p < Module.finrank ℝ
      ((hypergraphHilbertComplex (distancePersistenceHypergraph H coords a)).chain p)) :
    0 < distanceHypergraphSmallestNonzeroEigenvalue H coords hab p hlt ∧
      ∀ k, ascEigenvalue (persistentHypergraphLaplacian (distancePersistenceHypergraph H coords)
          hab p) (isSymmetric_persistentHypergraphLaplacian
          (distancePersistenceHypergraph H coords) hab p) k ≠ 0 →
        distanceHypergraphSmallestNonzeroEigenvalue H coords hab p hlt ≤ ascEigenvalue
          (persistentHypergraphLaplacian (distancePersistenceHypergraph H coords) hab p)
          (isSymmetric_persistentHypergraphLaplacian
            (distancePersistenceHypergraph H coords) hab p) k := by
  have hpos := isPositive_persistentHypergraphLaplacian
    (distancePersistenceHypergraph H coords) hab p
  have hker : Module.finrank ℝ (LinearMap.ker (persistentHypergraphLaplacian
      (distancePersistenceHypergraph H coords) hab p).toLinearMap) =
      persistentHypergraphBetti (distancePersistenceHypergraph H coords) hab ℝ p := by
    rw [← zeroEigenvalueCount_eq_finrank_ker _ (isSymmetric_persistentHypergraphLaplacian _ hab p)]
    exact zeroEigenvalueCount_distanceHypergraphLaplacian_eq_betti H coords hab p
  refine ⟨lt_of_le_of_ne (ascEigenvalue_nonneg _ _ hpos _) (Ne.symm fun h0 ↦ ?_),
    fun k hk ↦ monotone_ascEigenvalue _ _ (Fin.mk_le_of_le_val <| not_lt.mp fun hk' ↦ hk ?_)⟩
  · rw [distanceHypergraphSmallestNonzeroEigenvalue, ascEigenvalue_eq_zero_iff _ _ hpos, hker] at h0
    exact lt_irrefl _ h0
  · rwa [ascEigenvalue_eq_zero_iff _ _ hpos, hker]
end DistanceHypergraphBridges
end DistancePersistentBridges

section DistanceUndirectedReduction
variable {V : Type*} [LinearOrder V] {d : ℕ}

/-- Persistent homology equivalence for undirected `distancePersistenceHyperdigraph H coords`. -/
def undirectedDistancePersistentHomologyEquiv {H : Hyperdigraph V} (hH : H.IsUndirected)
    (coords : V → EuclideanSpace ℝ (Fin d)) {a b : ℝ} (hab : a ≤ b) (R : Type*) [Ring R]
    (p : ℕ) :
    PersistentHyperdigraphHomology (distancePersistenceHyperdigraph H coords) hab R p ≃ₗ[R]
      PersistentHypergraphHomology
        (distancePersistenceHypergraph (reducedHypergraph H) coords) hab R p := by
  rw [← toPersistenceHypergraph_distancePersistenceHyperdigraph H coords]
  exact undirectedPersistentHomologyEquiv (sublevelPersistenceHyperdigraph_isUndirected H _ hH)
    hab R p
/-- Persistent Betti equality for undirected `distancePersistenceHyperdigraph H coords`. -/
theorem distancePersistentBetti_eq_reduced_of_isUndirected {H : Hyperdigraph V}
    (hH : H.IsUndirected) (coords : V → EuclideanSpace ℝ (Fin d)) {a b : ℝ} (hab : a ≤ b)
    (K : Type*) [DivisionRing K] (p : ℕ) :
    persistentHyperdigraphBetti (distancePersistenceHyperdigraph H coords) hab K p =
      persistentHypergraphBetti
        (distancePersistenceHypergraph (reducedHypergraph H) coords) hab K p :=
  (undirectedDistancePersistentHomologyEquiv hH coords hab K p).finrank_eq

section FiniteDistanceUndirected
variable [Fintype V]

private theorem ascEigenvalue_hypergraphLaplacian_congr {m : ℕ} {Q₁ Q₂ : PersistenceHypergraph V}
    (hQ : Q₁ = Q₂) {a b : ℝ} (hab : a ≤ b) (p : ℕ) (k : Fin m)
    (hm₁ : m = Module.finrank ℝ ((hypergraphHilbertComplex (Q₁ a)).chain p))
    (hm₂ : m = Module.finrank ℝ ((hypergraphHilbertComplex (Q₂ a)).chain p)) :
    ascEigenvalue (persistentHypergraphLaplacian Q₁ hab p)
        (isSymmetric_persistentHypergraphLaplacian Q₁ hab p) (k.cast hm₁) =
      ascEigenvalue (persistentHypergraphLaplacian Q₂ hab p)
        (isSymmetric_persistentHypergraphLaplacian Q₂ hab p) (k.cast hm₂) := by subst hQ; rfl

/-- Ascending Laplacian eigenvalue equality for undirected distance persistence hyperdigraphs. -/
theorem ascEigenvalue_distancePersistentLaplacian_eq_reduced_of_isUndirected {H : Hyperdigraph V}
    (hH : H.IsUndirected) (coords : V → EuclideanSpace ℝ (Fin d)) {a b : ℝ} (hab : a ≤ b)
    (p : ℕ) (k : Fin (Module.finrank ℝ
      ((hyperdigraphHilbertComplex (distancePersistenceHyperdigraph H coords a)).chain p))) :
    ascEigenvalue (persistentHyperdigraphLaplacian (distancePersistenceHyperdigraph H coords) hab p)
        (isSymmetric_persistentHyperdigraphLaplacian
          (distancePersistenceHyperdigraph H coords) hab p) k =
      ascEigenvalue (persistentHypergraphLaplacian
          (distancePersistenceHypergraph (reducedHypergraph H) coords) hab p)
        (isSymmetric_persistentHypergraphLaplacian
          (distancePersistenceHypergraph (reducedHypergraph H) coords) hab p)
        (k.cast (by
          have h1 := (undirectedHyperdigraphHilbertChainEquiv
            (sublevelPersistenceHyperdigraph_isUndirected H (edgeMaxPairwiseDist coords) hH a)
              p).toLinearEquiv.finrank_eq
          rw [← toPersistenceHypergraph_distancePersistenceHyperdigraph H coords]; exact h1)) := by
  rw [ascEigenvalue_persistentHyperdigraphLaplacian_eq_reduced_of_isUndirected
    (P := distancePersistenceHyperdigraph H coords)
    (sublevelPersistenceHyperdigraph_isUndirected H _ hH) hab p k]
  exact ascEigenvalue_hypergraphLaplacian_congr
    (toPersistenceHypergraph_distancePersistenceHyperdigraph H coords) hab p k _ _
/-- Persistent harmonic isometry for undirected `distancePersistenceHyperdigraph H coords`. -/
def undirectedDistancePersistentHarmonicSpaceEquiv {H : Hyperdigraph V} (hH : H.IsUndirected)
    (coords : V → EuclideanSpace ℝ (Fin d)) {a b : ℝ} (hab : a ≤ b) (p : ℕ) :
    persistentHyperdigraphHarmonicSpace (distancePersistenceHyperdigraph H coords) hab p ≃ₗᵢ[ℝ]
      persistentHypergraphHarmonicSpace
        (distancePersistenceHypergraph (reducedHypergraph H) coords) hab p := by
  rw [← toPersistenceHypergraph_distancePersistenceHyperdigraph H coords]
  exact undirectedPersistentHarmonicSpaceEquiv
    (sublevelPersistenceHyperdigraph_isUndirected H _ hH) hab p
end FiniteDistanceUndirected
end DistanceUndirectedReduction
end DistanceFiltration
end Papers.arxiv_2304_00345
