module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Qiu, "Random Projections of Sparse
   Adjacency Matrices", arXiv:2309.01360, https://arxiv.org/abs/2309.01360. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Matrix.Block

/-!
# Core definitions and deterministic identities for random projections of sparse adjacency matrices

This module defines the directed-graph adjacency matrices, random spherical projections, graph
operations (edge queries, second-order queries, orthonormal basis change, aggregation, and
vertex-set extension), and Frobenius inner product from Sections 3, 4, and 7.1 of Frank Qiu,
"Random Projections of Sparse Adjacency Matrices" (`arXiv:2309.01360`).

## Main definitions

* `Papers.arxiv_2309_01360.adjacencyMatrix`: the `0`-`1` adjacency matrix `A_G` of a finite
  directed graph `E : Finset (V × V)` (`main.tex:77-83`).
* `Papers.arxiv_2309_01360.outDegree`, `inDegree`, `totalDegree`, `IsLoopless`, `IsOriented`,
  `HasMaxDegreeLe`: directed-graph degree and structural predicates.
* `Papers.arxiv_2309_01360.sphereSampleMeasure`: the product probability measure on
  `V → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` of i.i.d. uniform unit vectors on
  `𝕊^{d-1}`, built directly on `TauCeti.Probability.uniformSphereMeasure`.
* `Papers.arxiv_2309_01360.projMatrix` and `randomProjection`: the `d × |V|` spherical codebook
  matrix `P_V` and projected matrix `π_V(A) = P_V A P_Vᵀ` (`main.tex:84-88`).
* `Papers.arxiv_2309_01360.edgeQuery` and `secondOrderQuery`: projected first- and second-order
  edge queries `p_uᵀ M p_v` and `p_uᵀ π_V(A)² p_v` (`main.tex:91, 324-337`).
* `Papers.arxiv_2309_01360.graphInner`: the adjacency-matrix inner product
  `⟨A, B⟩ = tr(Aᵀ B)` (`main.tex:223`), identified with the canonical Frobenius inner product from
  `TauCeti.Analysis.Matrix.Frobenius`.

## Main results

* `Papers.arxiv_2309_01360.adjacencyMatrix_eq_sum_vecMulVec`: outer-product decomposition
  `A_G = ∑_{(i, j) ∈ E} e_i e_jᵀ` (`main.tex:63-65`).
* `Papers.arxiv_2309_01360.orthoBasisChange_eq_sum_vecMulVec`,
  `orthoBasisChange_edgeQuery`, `orthoBasisChange_pow`, `orthoBasisChange_pow_edgeQuery`: exact
  linear-algebraic graph operations under an orthogonal change of basis `A_B = B A Bᵀ`
  (`main.tex:68-73`).
* `Papers.arxiv_2309_01360.randomProjection_adjacencyMatrix_eq_sum`,
  `randomProjection_disjoint_union`, `edgeQuery_randomProjection_eq_sum`,
  `secondOrderQuery_randomProjection_eq_sum`: exact formulas for projected matrices, graph
  aggregation, and first- and second-order edge queries (`main.tex:88, 91, 115, 295, 345`).
* `Papers.arxiv_2309_01360.graphInner_adjacencyMatrix_eq_card_inter`,
  `frobenius_norm_sq_adjacencyMatrix`, `frobenius_norm_sq_sub_adjacencyMatrix`: Section 7.1
  identities `⟨A_G, A_H⟩ = |E_G ∩ E_H|`, `‖A_G‖_F² = |E_G|`, and `‖A_G - A_H‖_F² = |E_G Δ E_H|`
  (`main.tex:226-232`).
-/

public section

noncomputable section

open MeasureTheory Metric
open scoped BigOperators Matrix InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2309_01360

section GraphDefinitions

variable {V : Type*}

/-- The `0`-`1` adjacency matrix of a directed graph with finite edge set `E : Finset (V × V)`
(`main.tex:77-83`): entry `(i, j)` is `1` if `(i, j) ∈ E` and `0` otherwise. -/
def adjacencyMatrix [DecidableEq V] (E : Finset (V × V)) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if (i, j) ∈ E then (1 : ℝ) else 0

/-- Entrywise evaluation of `adjacencyMatrix`. -/
@[simp]
theorem adjacencyMatrix_apply [DecidableEq V] (E : Finset (V × V)) (i j : V) :
    adjacencyMatrix E i j = if (i, j) ∈ E then 1 else 0 := by
  rw [adjacencyMatrix, Matrix.of_apply]

/-- The adjacency matrix of the empty edge set is zero. -/
@[simp]
theorem adjacencyMatrix_empty [DecidableEq V] :
    adjacencyMatrix (∅ : Finset (V × V)) = 0 := by
  ext i j
  simp [adjacencyMatrix]

/-- Out-degree of vertex `v` in a directed graph with edge set `E`. -/
def outDegree [DecidableEq V] (E : Finset (V × V)) (v : V) : ℕ :=
  (E.filter fun e ↦ e.1 = v).card

/-- Characterization of `outDegree` as the cardinality of outgoing edges from `v`. -/
theorem outDegree_eq_card_filter [DecidableEq V] (E : Finset (V × V)) (v : V) :
    outDegree E v = (E.filter fun e ↦ e.1 = v).card := by
  rfl

/-- In-degree of vertex `v` in a directed graph with edge set `E`. -/
def inDegree [DecidableEq V] (E : Finset (V × V)) (v : V) : ℕ :=
  (E.filter fun e ↦ e.2 = v).card

/-- Characterization of `inDegree` as the cardinality of incoming edges into `v`. -/
theorem inDegree_eq_card_filter [DecidableEq V] (E : Finset (V × V)) (v : V) :
    inDegree E v = (E.filter fun e ↦ e.2 = v).card := by
  rfl

/-- Total degree (out-degree plus in-degree) of vertex `v` in a directed graph `E`. -/
def totalDegree [DecidableEq V] (E : Finset (V × V)) (v : V) : ℕ :=
  outDegree E v + inDegree E v

/-- Total degree equals out-degree plus in-degree. -/
theorem totalDegree_eq_add [DecidableEq V] (E : Finset (V × V)) (v : V) :
    totalDegree E v = outDegree E v + inDegree E v := by
  rfl

/-- Total degree is additive over edge-disjoint unions. -/
theorem totalDegree_union_of_disjoint [DecidableEq V] {E₁ E₂ : Finset (V × V)}
    (hdisj : Disjoint E₁ E₂) (v : V) :
    totalDegree (E₁ ∪ E₂) v = totalDegree E₁ v + totalDegree E₂ v := by
  simp only [totalDegree_eq_add, outDegree_eq_card_filter, inDegree_eq_card_filter,
    Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  omega

/-- A directed graph `E` is loopless if it contains no self-loop `(v, v)`. -/
def IsLoopless (E : Finset (V × V)) : Prop :=
  ∀ v : V, (v, v) ∉ E

/-- Characterization of `IsLoopless`. -/
theorem isLoopless_iff (E : Finset (V × V)) :
    IsLoopless E ↔ ∀ v : V, (v, v) ∉ E := by
  rfl

/-- A directed graph `E` is oriented (antisymmetric) if `(u, v) ∈ E` implies `(v, u) ∉ E`. -/
def IsOriented (E : Finset (V × V)) : Prop :=
  ∀ u v : V, (u, v) ∈ E → (v, u) ∉ E

/-- Characterization of `IsOriented`. -/
theorem isOriented_iff (E : Finset (V × V)) :
    IsOriented E ↔ ∀ u v : V, (u, v) ∈ E → (v, u) ∉ E := by
  rfl

/-- Every vertex of `E` has total degree at most `D`. -/
def HasMaxDegreeLe [DecidableEq V] (E : Finset (V × V)) (D : ℕ) : Prop :=
  ∀ v : V, totalDegree E v ≤ D

/-- Characterization of `HasMaxDegreeLe`. -/
theorem hasMaxDegreeLe_iff [DecidableEq V] (E : Finset (V × V)) (D : ℕ) :
    HasMaxDegreeLe E D ↔ ∀ v : V, totalDegree E v ≤ D := by
  rfl

/-- Every oriented directed graph is automatically loopless. -/
theorem IsOriented.isLoopless {E : Finset (V × V)} (h : IsOriented E) : IsLoopless E :=
  fun v hv ↦ h v v hv hv

/-- Every oriented directed graph forbids reverse edges. -/
theorem IsOriented.not_rev {E : Finset (V × V)} (h : IsOriented E) {u v : V} (huv : (u, v) ∈ E) :
    (v, u) ∉ E :=
  h u v huv

/-- Every loopless directed graph has no self-loops. -/
theorem IsLoopless.not_self {E : Finset (V × V)} (h : IsLoopless E) (v : V) :
    (v, v) ∉ E :=
  h v

/-- Every vertex has out-degree and in-degree bounded by its total degree. -/
theorem outDegree_le_totalDegree [DecidableEq V] (E : Finset (V × V)) (v : V) :
    outDegree E v ≤ totalDegree E v :=
  Nat.le_add_right _ _

/-- Every vertex has in-degree bounded by its total degree. -/
theorem inDegree_le_totalDegree [DecidableEq V] (E : Finset (V × V)) (v : V) :
    inDegree E v ≤ totalDegree E v :=
  Nat.le_add_left _ _

/-- Outer-product decomposition of the adjacency matrix (`main.tex:63-65`):
`A_G = ∑_{(i, j) ∈ E} e_i e_jᵀ`. -/
theorem adjacencyMatrix_eq_sum_vecMulVec [DecidableEq V] (E : Finset (V × V)) :
    adjacencyMatrix E =
      ∑ e ∈ E, Matrix.vecMulVec (Pi.single e.1 (1 : ℝ)) (Pi.single e.2 (1 : ℝ)) := by
  ext i j
  rw [adjacencyMatrix_apply, Matrix.sum_apply]
  simp only [Matrix.vecMulVec_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hij : (i, j) ∈ E
  · simp only [hij, ↓reduceIte]
    rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro e _ hne
      by_cases h1 : i = e.1
      · by_cases h2 : j = e.2
        · exfalso
          exact hne (Prod.ext h1.symm h2.symm)
        · simp [h2]
      · simp [h1]
    · intro hnot
      exact (hnot hij).elim
  · simp only [hij, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun e he ↦ ?_
    by_cases h1 : i = e.1
    · by_cases h2 : j = e.2
      · exfalso
        exact hij (by simpa [h1, h2] using he)
      · simp [h2]
    · simp [h1]

/-- For edge-disjoint directed graphs `E₁` and `E₂`, the adjacency matrix of their union is the
sum of their adjacency matrices (`main.tex:113-116`). -/
theorem adjacencyMatrix_union_of_disjoint [DecidableEq V] {E₁ E₂ : Finset (V × V)}
    (hdisj : Disjoint E₁ E₂) :
    adjacencyMatrix (E₁ ∪ E₂) = adjacencyMatrix E₁ + adjacencyMatrix E₂ := by
  ext i j
  simp only [adjacencyMatrix_apply, Matrix.add_apply, Finset.mem_union]
  by_cases h1 : (i, j) ∈ E₁
  · have h2 : (i, j) ∉ E₂ := Finset.disjoint_left.mp hdisj h1
    simp [h1, h2]
  · by_cases h2 : (i, j) ∈ E₂ <;> simp [h1, h2]

end GraphDefinitions

section OrthonormalBasisChange

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under an orthogonal matrix `B`, the transformed adjacency matrix `A_B = B A_G Bᵀ` equals the
sum of outer products of the columns of `B` over edges of `G` (`main.tex:68-71`). -/
theorem orthoBasisChange_eq_sum_vecMulVec (B : Matrix V V ℝ) (E : Finset (V × V)) :
    B * adjacencyMatrix E * Bᵀ =
      ∑ e ∈ E, Matrix.vecMulVec (B.col e.1) (B.col e.2) := by
  ext r s
  rw [Matrix.sum_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, adjacencyMatrix_apply,
    Matrix.vecMulVec_apply, Matrix.col_apply, mul_ite, mul_one, mul_zero]
  trans ∑ j : V, ∑ i : V, if (i, j) ∈ E then B r i * B s j else 0
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  · rw [Finset.sum_comm, ← Finset.sum_product']
    have hsub : E ⊆ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V) :=
      fun e _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      simp [he]
    · intro e _ hnot
      simp [hnot]

/-- Exact edge query in an orthonormal basis (`main.tex:72`): if `Bᵀ * B = 1`, then
`b_sᵀ (B A Bᵀ) b_t = A_{s, t}`. -/
theorem orthoBasisChange_edgeQuery {B : Matrix V V ℝ} (hB : Bᵀ * B = 1)
    (A : Matrix V V ℝ) (s t : V) :
    B.col s ⬝ᵥ ((B * A * Bᵀ) *ᵥ B.col t) = A s t := by
  have hcol (v : V) : Bᵀ *ᵥ B.col v = Pi.single v (1 : ℝ) := by
    ext i
    have hmul : (Bᵀ * B) i v = (1 : Matrix V V ℝ) i v := congrArg (fun M ↦ M i v) hB
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply,
      Matrix.one_apply, Pi.single_apply, eq_comm] using hmul
  calc
    B.col s ⬝ᵥ ((B * A * Bᵀ) *ᵥ B.col t)
        = (Bᵀ *ᵥ B.col s) ⬝ᵥ (A *ᵥ (Bᵀ *ᵥ B.col t)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec]
          congr 1
          exact (Matrix.mulVec_transpose B (B.col s)).symm
    _ = Pi.single s (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single t (1 : ℝ)) := by rw [hcol s, hcol t]
    _ = A s t := by simp [Matrix.mulVec_single]

/-- Matrix powers under an orthogonal change of basis (`main.tex:72`): if `Bᵀ * B = 1`, then
`(B A Bᵀ)^k = B A^k Bᵀ` for all `k ≥ 1`, and `b_iᵀ (B A Bᵀ)^k b_j = (A^k)_{i, j}`. -/
theorem orthoBasisChange_pow {B : Matrix V V ℝ} (hB : Bᵀ * B = 1) (A : Matrix V V ℝ) :
    ∀ k : ℕ, 1 ≤ k → (B * A * Bᵀ) ^ k = B * A ^ k * Bᵀ
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    rw [pow_succ, orthoBasisChange_pow hB A (k + 1) (by omega), pow_succ]
    calc
      B * A ^ (k + 1) * Bᵀ * (B * A * Bᵀ)
          = B * A ^ (k + 1) * (Bᵀ * B) * A * Bᵀ := by simp only [Matrix.mul_assoc]
      _ = B * (A ^ (k + 1) * A) * Bᵀ := by rw [hB, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Exact `k`-step walk query under an orthogonal change of basis (`main.tex:72`): for `k ≥ 1`
and `Bᵀ * B = 1`, `b_iᵀ (B A Bᵀ)^k b_j = (A^k)_{i, j}`. -/
theorem orthoBasisChange_pow_edgeQuery {B : Matrix V V ℝ} (hB : Bᵀ * B = 1)
    (A : Matrix V V ℝ) {k : ℕ} (hk : 1 ≤ k) (i j : V) :
    B.col i ⬝ᵥ (((B * A * Bᵀ) ^ k) *ᵥ B.col j) = (A ^ k) i j := by
  rw [orthoBasisChange_pow hB A k hk]
  exact orthoBasisChange_edgeQuery hB (A ^ k) i j

end OrthonormalBasisChange

section RandomProjection

variable {V : Type*}

/-- The canonical product probability measure on vertex codebooks
`V → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`, where each vertex `v : V` is assigned an
independent vector uniformly distributed on `𝕊^{d-1}` (`main.tex:84`). -/
def sphereSampleMeasure (V : Type*) [Fintype V] (d : ℕ) :
    Measure (V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  Measure.pi fun _ : V ↦ TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))

/-- The product-measure characterization of `sphereSampleMeasure`. -/
theorem sphereSampleMeasure_eq_pi (V : Type*) [Fintype V] (d : ℕ) :
    sphereSampleMeasure V d =
      Measure.pi fun _ : V ↦ TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
  by rfl

instance isProbabilityMeasure_sphereSampleMeasure [Fintype V] (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (sphereSampleMeasure V d) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by
      rw [finrank_euclideanSpace_fin]
      exact Nat.pos_of_ne_zero (NeZero.ne d))
  unfold sphereSampleMeasure
  infer_instance

/-- The `d × |V|` random projection matrix `P_V` whose `v`-th column is the unit vector
`P v ∈ 𝕊^{d-1}` (`main.tex:84`). -/
def projMatrix {d : ℕ} (P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Matrix (Fin d) V ℝ :=
  Matrix.of fun r v ↦ (P v : EuclideanSpace ℝ (Fin d)).ofLp r

/-- Entrywise evaluation of `projMatrix`. -/
@[simp]
theorem projMatrix_apply {d : ℕ} (P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (r : Fin d) (v : V) :
    projMatrix P r v = (P v : EuclideanSpace ℝ (Fin d)).ofLp r := by
  rw [projMatrix, Matrix.of_apply]

/-- The random projection `π_V(A) = P_V A P_Vᵀ ∈ ℝ^{d × d}` of an adjacency matrix `A`
(`main.tex:86`). -/
def randomProjection [Fintype V] {d : ℕ}
    (P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (A : Matrix V V ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  projMatrix P * A * (projMatrix P)ᵀ

/-- Projected edge query `p_uᵀ M p_v` for a projected matrix `M ∈ ℝ^{d × d}` (`main.tex:91`). -/
def edgeQuery {d : ℕ} (P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (M : Matrix (Fin d) (Fin d) ℝ) (u v : V) : ℝ :=
  (P u : EuclideanSpace ℝ (Fin d)).ofLp ⬝ᵥ (M *ᵥ (P v : EuclideanSpace ℝ (Fin d)).ofLp)

/-- Second-order projected edge query `p_uᵀ π_V(A)² p_w` (`main.tex:324-337`). -/
def secondOrderQuery [Fintype V] {d : ℕ}
    (P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (A : Matrix V V ℝ) (u w : V) : ℝ :=
  edgeQuery P (randomProjection P A ^ 2) u w

/-- The inner product of two unit vectors in `EuclideanSpace ℝ (Fin d)` equals the dot product of
their coordinate vectors. -/
theorem inner_eq_dotProduct {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Linearity of the random projection with respect to matrix addition (`main.tex:115`). -/
theorem randomProjection_add [Fintype V] {d : ℕ}
    (P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (A B : Matrix V V ℝ) :
    randomProjection P (A + B) = randomProjection P A + randomProjection P B := by
  simp [randomProjection, Matrix.mul_add, Matrix.add_mul]

/-- Linearity of the random projection with respect to matrix subtraction. -/
theorem randomProjection_sub [Fintype V] {d : ℕ}
    (P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (A B : Matrix V V ℝ) :
    randomProjection P (A - B) = randomProjection P A - randomProjection P B := by
  simp [randomProjection, Matrix.mul_sub, Matrix.sub_mul]

/-- The random projection of the zero matrix is zero. -/
@[simp]
theorem randomProjection_zero [Fintype V] {d : ℕ}
    (P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    randomProjection P (0 : Matrix V V ℝ) = 0 := by
  simp [randomProjection]

/-- Outer-product expansion of the random projection of a directed graph (`main.tex:88`):
`π_V(A_G) = ∑_{(i, j) ∈ E} p_i p_jᵀ`. -/
theorem randomProjection_adjacencyMatrix_eq_sum [Fintype V] [DecidableEq V] {d : ℕ}
    (P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (E : Finset (V × V)) :
    randomProjection P (adjacencyMatrix E) =
      ∑ e ∈ E, Matrix.vecMulVec (P e.1 : EuclideanSpace ℝ (Fin d)).ofLp
        (P e.2 : EuclideanSpace ℝ (Fin d)).ofLp := by
  ext r s
  rw [randomProjection, Matrix.sum_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, projMatrix_apply, adjacencyMatrix_apply,
    Matrix.vecMulVec_apply, mul_ite, mul_one, mul_zero]
  trans ∑ j : V, ∑ i : V,
      if (i, j) ∈ E then
        (P i : EuclideanSpace ℝ (Fin d)).ofLp r * (P j : EuclideanSpace ℝ (Fin d)).ofLp s
      else 0
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  · rw [Finset.sum_comm, ← Finset.sum_product']
    have hsub : E ⊆ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V) :=
      fun e _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      simp [he]
    · intro e _ hnot
      simp [hnot]

/-- Graph aggregation (`main.tex:115`): for edge-disjoint graphs `E₁` and `E₂` on a common vertex
set `V`, the projection of their union is the sum of their projections. -/
theorem randomProjection_disjoint_union [Fintype V] [DecidableEq V] {d : ℕ}
    (P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {E₁ E₂ : Finset (V × V)}
    (hdisj : Disjoint E₁ E₂) :
    randomProjection P (adjacencyMatrix (E₁ ∪ E₂)) =
      randomProjection P (adjacencyMatrix E₁) + randomProjection P (adjacencyMatrix E₂) := by
  rw [adjacencyMatrix_union_of_disjoint hdisj, randomProjection_add]

/-- Adding a new edge `(i, j) ∉ E` adds the rank-one outer product `p_i p_jᵀ` to the projection
(`main.tex:96`). -/
theorem randomProjection_insert_edge [Fintype V] [DecidableEq V] {d : ℕ}
    (P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {E : Finset (V × V)}
    {e : V × V} (he : e ∉ E) :
    randomProjection P (adjacencyMatrix (insert e E)) =
      randomProjection P (adjacencyMatrix E) +
        Matrix.vecMulVec (P e.1 : EuclideanSpace ℝ (Fin d)).ofLp
          (P e.2 : EuclideanSpace ℝ (Fin d)).ofLp := by
  rw [randomProjection_adjacencyMatrix_eq_sum, randomProjection_adjacencyMatrix_eq_sum,
    Finset.sum_insert he, add_comm]

/-- First-order edge query formula (`main.tex:91, 295`):
`p_uᵀ π_V(A_G) p_v = ∑_{(i, j) ∈ E} ⟨p_u, p_i⟩ ⟨p_v, p_j⟩`. -/
theorem edgeQuery_randomProjection_eq_sum [Fintype V] [DecidableEq V] {d : ℕ}
    (P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (E : Finset (V × V)) (u v : V) :
    edgeQuery P (randomProjection P (adjacencyMatrix E)) u v =
      ∑ e ∈ E,
        ⟪(P u : EuclideanSpace ℝ (Fin d)), (P e.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
          ⟪(P v : EuclideanSpace ℝ (Fin d)), (P e.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
  rw [edgeQuery, randomProjection_adjacencyMatrix_eq_sum]
  simp only [Matrix.sum_mulVec, dotProduct_sum, inner_eq_dotProduct]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Matrix.vecMulVec_mulVec, dotProduct_smul, op_smul_eq_smul, smul_eq_mul,
    dotProduct_comm]
  ring

/-- Second-order edge query formula (`main.tex:324-358`):
`p_uᵀ π_V(A_G)² p_w = ∑_{(i, j) ∈ E} ∑_{(r, s) ∈ E} ⟨p_u, p_i⟩ ⟨p_j, p_r⟩ ⟨p_s, p_w⟩`. -/
theorem secondOrderQuery_randomProjection_eq_sum [Fintype V] [DecidableEq V] {d : ℕ}
    (P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (E : Finset (V × V)) (u w : V) :
    secondOrderQuery P (adjacencyMatrix E) u w =
      ∑ e₁ ∈ E, ∑ e₂ ∈ E,
        ⟪(P u : EuclideanSpace ℝ (Fin d)), (P e₁.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
          ⟪(P e₁.2 : EuclideanSpace ℝ (Fin d)), (P e₂.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
          ⟪(P e₂.2 : EuclideanSpace ℝ (Fin d)), (P w : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
  rw [secondOrderQuery, pow_two, edgeQuery, randomProjection_adjacencyMatrix_eq_sum]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp only [Matrix.sum_mulVec, dotProduct_sum, inner_eq_dotProduct]
  refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
  rw [← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Trace formula for the random projection: `tr(π_V(A)) = ∑ i, ∑ j, A_{i, j} ⟨p_i, p_j⟩`. -/
theorem trace_randomProjection [Fintype V] {d : ℕ}
    (P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (A : Matrix V V ℝ) :
    (randomProjection P A).trace =
      ∑ i : V, ∑ j : V,
        A i j * ⟪(P i : EuclideanSpace ℝ (Fin d)), (P j : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
  rw [randomProjection, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, projMatrix_apply]
  calc
    ∑ r : Fin d, ∑ j : V,
        (∑ i : V, (P i : EuclideanSpace ℝ (Fin d)).ofLp r * A i j) *
          (P j : EuclideanSpace ℝ (Fin d)).ofLp r
        = ∑ r : Fin d, ∑ i : V, ∑ j : V,
            A i j * ((P i : EuclideanSpace ℝ (Fin d)).ofLp r *
              (P j : EuclideanSpace ℝ (Fin d)).ofLp r) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : V, ∑ j : V,
          A i j * ∑ r : Fin d,
            (P i : EuclideanSpace ℝ (Fin d)).ofLp r *
              (P j : EuclideanSpace ℝ (Fin d)).ofLp r := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ i : V, ∑ j : V,
          A i j * ⟪(P i : EuclideanSpace ℝ (Fin d)), (P j : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inner_eq_dotProduct, dotProduct]

/-- For a diagonal adjacency matrix (self-loop graph `A = 1`), the trace of the random projection
is identically `|V|`. -/
theorem trace_randomProjection_one [Fintype V] [DecidableEq V] {d : ℕ}
    (P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (randomProjection P (1 : Matrix V V ℝ)).trace = (Fintype.card V : ℝ) := by
  rw [trace_randomProjection]
  simp [Matrix.one_apply]

end RandomProjection

section GraphInnerProduct

variable {V : Type*} [Fintype V]

/-- The natural inner product on adjacency matrices (`main.tex:223`):
`⟨A, B⟩ := tr(Aᵀ B)`. -/
def graphInner (A B : Matrix V V ℝ) : ℝ :=
  (Aᵀ * B).trace

/-- The adjacency-matrix inner product coincides with the canonical Frobenius inner product from
`TauCeti.Analysis.Matrix.Frobenius` (`main.tex:232`). -/
theorem graphInner_eq_frobenius_inner (A B : Matrix V V ℝ) :
    graphInner A B = ⟪A, B⟫_ℝ := by
  rw [graphInner, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  rfl

/-- The diagonal of `graphInner` is the squared Frobenius norm (`main.tex:232`):
`tr(Aᵀ A) = ‖A‖_F²`. -/
theorem graphInner_self_eq_frobenius_norm_sq (A : Matrix V V ℝ) :
    graphInner A A = ‖A‖ ^ 2 := by
  rw [graphInner_eq_frobenius_inner, real_inner_self_eq_norm_sq]

/-- Section 7.1 (`main.tex:226-231`): the inner product of two directed-graph adjacency matrices
counts their shared edges: `⟨A_G, A_H⟩ = |E_G ∩ E_H|`. -/
theorem graphInner_adjacencyMatrix_eq_card_inter [DecidableEq V] (E₁ E₂ : Finset (V × V)) :
    graphInner (adjacencyMatrix E₁) (adjacencyMatrix E₂) = ((E₁ ∩ E₂).card : ℝ) := by
  rw [graphInner_eq_frobenius_inner, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [adjacencyMatrix_apply]
  rw [← Finset.sum_product']
  have hterm :
      (∑ p ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V),
        (if p ∈ E₁ then (1 : ℝ) else 0) * (if p ∈ E₂ then (1 : ℝ) else 0)) =
      ∑ p ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V),
        if p ∈ E₁ ∩ E₂ then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h1 : p ∈ E₁ <;> by_cases h2 : p ∈ E₂ <;> simp [h1, h2]
  rw [hterm, Finset.sum_boole]
  congr 2
  ext p
  simp

/-- Squared Frobenius norm of an adjacency matrix equals its edge count (`main.tex:232`):
`‖A_G‖_F² = |E_G|`. -/
theorem frobenius_norm_sq_adjacencyMatrix [DecidableEq V] (E : Finset (V × V)) :
    ‖adjacencyMatrix E‖ ^ 2 = (E.card : ℝ) := by
  rw [← graphInner_self_eq_frobenius_norm_sq, graphInner_adjacencyMatrix_eq_card_inter,
    Finset.inter_self]

/-- Squared Frobenius distance between two adjacency matrices equals the cardinality of their
symmetric difference (`main.tex:436-441`): `‖A_G - A_H‖_F² = |E_G Δ E_H|`. -/
theorem frobenius_norm_sq_sub_adjacencyMatrix [DecidableEq V] (E₁ E₂ : Finset (V × V)) :
    ‖adjacencyMatrix E₁ - adjacencyMatrix E₂‖ ^ 2 = ((symmDiff E₁ E₂).card : ℝ) := by
  rw [← graphInner_self_eq_frobenius_norm_sq, graphInner_eq_frobenius_inner,
    Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.sub_apply, adjacencyMatrix_apply]
  rw [← Finset.sum_product']
  have hterm :
      (∑ p ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V),
        ((if p ∈ E₁ then (1 : ℝ) else 0) - (if p ∈ E₂ then (1 : ℝ) else 0)) *
          ((if p ∈ E₁ then (1 : ℝ) else 0) - (if p ∈ E₂ then (1 : ℝ) else 0))) =
      ∑ p ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V),
        if p ∈ symmDiff E₁ E₂ then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h1 : p ∈ E₁ <;> by_cases h2 : p ∈ E₂ <;> simp [Finset.mem_symmDiff, h1, h2]
  rw [hterm, Finset.sum_boole]
  congr 2
  ext p
  simp

/-- Frobenius inner product of two projected adjacency matrices (`main.tex:408`):
`⟨π_V(A_G), π_V(A_H)⟩_F = ∑_{e ∈ E_G} ∑_{f ∈ E_H} ⟨p_{e.1}, p_{f.1}⟩ ⟨p_{e.2}, p_{f.2}⟩`. -/
theorem graphInner_randomProjection_eq_sum [DecidableEq V] {d : ℕ}
    (P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (E₁ E₂ : Finset (V × V)) :
    graphInner (randomProjection P (adjacencyMatrix E₁))
        (randomProjection P (adjacencyMatrix E₂)) =
      ∑ e₁ ∈ E₁, ∑ e₂ ∈ E₂,
        ⟪(P e₁.1 : EuclideanSpace ℝ (Fin d)), (P e₂.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
          ⟪(P e₁.2 : EuclideanSpace ℝ (Fin d)), (P e₂.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
  rw [graphInner_eq_frobenius_inner, Matrix.frobenius_real_inner_eq_sum_mul,
    randomProjection_adjacencyMatrix_eq_sum, randomProjection_adjacencyMatrix_eq_sum]
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
  calc
    ∑ r : Fin d, ∑ s : Fin d,
        (∑ e₁ ∈ E₁, (P e₁.1 : EuclideanSpace ℝ (Fin d)).ofLp r *
          (P e₁.2 : EuclideanSpace ℝ (Fin d)).ofLp s) *
        (∑ e₂ ∈ E₂, (P e₂.1 : EuclideanSpace ℝ (Fin d)).ofLp r *
          (P e₂.2 : EuclideanSpace ℝ (Fin d)).ofLp s)
        = ∑ e₁ ∈ E₁, ∑ e₂ ∈ E₂,
            (∑ r : Fin d, (P e₁.1 : EuclideanSpace ℝ (Fin d)).ofLp r *
              (P e₂.1 : EuclideanSpace ℝ (Fin d)).ofLp r) *
            (∑ s : Fin d, (P e₁.2 : EuclideanSpace ℝ (Fin d)).ofLp s *
              (P e₂.2 : EuclideanSpace ℝ (Fin d)).ofLp s) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          trans ∑ e₁ ∈ E₁, ∑ e₂ ∈ E₂, ∑ r : Fin d, ∑ s : Fin d,
              ((P e₁.1 : EuclideanSpace ℝ (Fin d)).ofLp r *
                (P e₁.2 : EuclideanSpace ℝ (Fin d)).ofLp s) *
              ((P e₂.1 : EuclideanSpace ℝ (Fin d)).ofLp r *
                (P e₂.2 : EuclideanSpace ℝ (Fin d)).ofLp s)
          · rw [Finset.sum_comm]
            trans ∑ r : Fin d, ∑ e₁ ∈ E₁, ∑ s : Fin d, ∑ e₂ ∈ E₂,
                ((P e₁.1 : EuclideanSpace ℝ (Fin d)).ofLp r *
                  (P e₁.2 : EuclideanSpace ℝ (Fin d)).ofLp s) *
                ((P e₂.1 : EuclideanSpace ℝ (Fin d)).ofLp r *
                  (P e₂.2 : EuclideanSpace ℝ (Fin d)).ofLp s)
            · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
              trans ∑ r : Fin d, ∑ e₂ ∈ E₂, ∑ s : Fin d,
                  ((P e₁.1 : EuclideanSpace ℝ (Fin d)).ofLp r *
                    (P e₁.2 : EuclideanSpace ℝ (Fin d)).ofLp s) *
                  ((P e₂.1 : EuclideanSpace ℝ (Fin d)).ofLp r *
                    (P e₂.2 : EuclideanSpace ℝ (Fin d)).ofLp s)
              · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
              · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
            ring
    _ = ∑ e₁ ∈ E₁, ∑ e₂ ∈ E₂,
          ⟪(P e₁.1 : EuclideanSpace ℝ (Fin d)), (P e₂.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪(P e₁.2 : EuclideanSpace ℝ (Fin d)), (P e₂.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
          refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
          rw [inner_eq_dotProduct, inner_eq_dotProduct, dotProduct, dotProduct]

/-- Squared Frobenius norm of a projected adjacency matrix (`main.tex:425`):
`‖π_V(A_G)‖_F² = ∑_{e₁ ∈ E} ∑_{e₂ ∈ E} ⟨p_{e₁.1}, p_{e₂.1}⟩ ⟨p_{e₁.2}, p_{e₂.2}⟩`. -/
theorem frobenius_norm_sq_randomProjection_eq_sum [DecidableEq V] {d : ℕ}
    (P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (E : Finset (V × V)) :
    ‖randomProjection P (adjacencyMatrix E)‖ ^ 2 =
      ∑ e₁ ∈ E, ∑ e₂ ∈ E,
        ⟪(P e₁.1 : EuclideanSpace ℝ (Fin d)), (P e₂.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
          ⟪(P e₁.2 : EuclideanSpace ℝ (Fin d)), (P e₂.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
  rw [← graphInner_self_eq_frobenius_norm_sq, graphInner_randomProjection_eq_sum]

omit [Fintype V] in
/-- Continuity of the coordinate inner product `(P ↦ ⟨P u, P v⟩)`. -/
@[fun_prop]
theorem continuous_inner_sphere_eval {d : ℕ} (u v : V) :
    Continuous (fun P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ⟪(P u : EuclideanSpace ℝ (Fin d)), (P v : EuclideanSpace ℝ (Fin d))⟫_ℝ) := by
  fun_prop

/-- Continuity of the projected first-order edge query as a function of the random codebook `P`. -/
@[fun_prop]
theorem continuous_edgeQuery_randomProjection [DecidableEq V] {d : ℕ}
    (E : Finset (V × V)) (u v : V) :
    Continuous (fun P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      edgeQuery P (randomProjection P (adjacencyMatrix E)) u v) := by
  simp_rw [edgeQuery_randomProjection_eq_sum]
  fun_prop

/-- Continuity of the projected second-order edge query as a function of the random codebook `P`. -/
@[fun_prop]
theorem continuous_secondOrderQuery_randomProjection [DecidableEq V] {d : ℕ}
    (E : Finset (V × V)) (u w : V) :
    Continuous (fun P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      secondOrderQuery P (adjacencyMatrix E) u w) := by
  simp_rw [secondOrderQuery_randomProjection_eq_sum]
  fun_prop

/-- Continuity of the projected Frobenius inner product as a function of the random codebook `P`. -/
@[fun_prop]
theorem continuous_graphInner_randomProjection [DecidableEq V] {d : ℕ}
    (E₁ E₂ : Finset (V × V)) :
    Continuous (fun P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      graphInner (randomProjection P (adjacencyMatrix E₁))
        (randomProjection P (adjacencyMatrix E₂))) := by
  simp_rw [graphInner_randomProjection_eq_sum]
  fun_prop

/-- Continuity of the projected squared Frobenius norm as a function of the random codebook `P`. -/
@[fun_prop]
theorem continuous_frobenius_norm_sq_randomProjection [DecidableEq V] {d : ℕ}
    (E : Finset (V × V)) :
    Continuous (fun P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ‖randomProjection P (adjacencyMatrix E)‖ ^ 2) := by
  simp_rw [frobenius_norm_sq_randomProjection_eq_sum]
  fun_prop

end GraphInnerProduct

end Papers.arxiv_2309_01360
