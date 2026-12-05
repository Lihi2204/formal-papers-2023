module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine Babecki, Stefan Steinerberger,
   Rekha R. Thomas, "Spectrahedral Geometry of Graph Sparsifiers", arXiv:2306.06204v1,
   https://arxiv.org/abs/2306.06204v1, DOI: https://doi.org/10.1137/23m1610069. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2306_06204.QuadraticForm

/-!
# Concrete $Q_k(x)$-Sparsifier Geometries: The $3$-Cube $Q_3$ and Weighted Triangle $K_3$

This module formalizes the two explicit band-limited quadratic-form sparsifier examples in
`Papers.«arxiv-2306.06204»` under standard Lean axioms:

1. **The $3$-dimensional hypercube $Q_3$ (`SimpleGraph.hypercubeGraph 3`)**: Walsh–Hadamard
   orthonormal eigenbasis `(q3Lam, q3Phi)` with eigenvalues `![0, 2, 2, 2, 4, 4, 4, 6]`, the
   three-equation parallel-class polyhedron $P_{Q_3}^{Q(x)}(4)$
   (`mem_qkWeightPolyhedron_q3_four_iff`), the explicit weighted spanning tree
   `(q3QkTree, q3QkTreeWeight)` (`isTree_q3QkTree`, `isQkSparsifier_q3QkTree`), absence of any
   shared non-constant eigenvector between $Q_3$ and `q3QkTree`
   (`q3QkTree_no_shared_nontrivial_eigenvector`, `not_isKIsospectralSubgraph_q3QkTree`), and
   rigorous rational bounds `7353 / 20000 < λ₂ < 1471 / 4000` (`≈ 0.3677` vs. `λ₂(Q_3) = 2`) on the
   algebraic connectivity of `q3QkTree` (`q3QkTree_second_eigenvalue_bounds`).
2. **Weighted complete graph $K_3$ (`triangleExampleWeight`)**: eigenbasis `(triangleLam,
   trianglePhi)` with eigenvalues `![0, 4, 6]`, the triangular $Q_2(x)$-sparsifier region
   `4 * a + b + c = 8` (`a, b, c ≥ 0`), the reduced minor determinant
   `-4 * a ^ 2 - b ^ 2 - 4 * a * b + 8 * a + 8 * b` (`≥ 0` on the triangle, vanishing precisely at
   the three rank-`1` disconnected corners `(0, 0), (0, 8), (2, 0)` and yielding spanning-tree
   $Q_2(x)$-sparsifiers along the three open sides), the line-segment $2$-isospectral set
   $\mathrm{Sp}_{K_3}(2)$ (`isospectralLaplacianSet_triangleExample`), and the non-$2$-isospectral
   connected $Q_2(x)$-sparsifier at `(1, 1, 3)` with eigenvalues `![0, 3, 7]` and common quadratic
   form `8 * β ^ 2` on `![α + β, α - β, α]`.

## Source correspondence

`main.tex`:
- `\label{ex: cube Qk(x)}` (`main.tex:1035–1110`): `q3VertexEquiv`, `q3Lam`, `q3Phi`,
  `isLaplacianEigenbasis_q3`, `mem_qkWeightPolyhedron_q3_four_iff`, `q3QkTree`, `q3QkTreeWeight`,
  `isTree_q3QkTree`, `isQkSparsifier_q3QkTree`, `q3QkTree_quadForm_on_lowEigen`,
  `q3QkTree_no_shared_nontrivial_eigenvector`, `not_isKIsospectralSubgraph_q3QkTree`,
  `q3QkTree_second_eigenvalue_bounds`.
- `\label{ex:triangle}` (`main.tex:1113–1171`): `triangleExampleWeight`, `triangleLam`,
  `trianglePhi`, `triangleParamLaplacian`, `isLaplacianEigenbasis_triangleExample`,
  `triangleParamLaplacian_mem_qkSparsifierLaplacianSet_iff`,
  `det_triangleParamLaplacian_reduced`, `triangleParamLaplacian_corners_and_open_sides`,
  `isospectralLaplacianSet_triangleExample`, `triangleAltWeight`,
  `isLaplacianEigenbasis_triangleAlt`, `isQkSparsifier_triangleAlt`,
  `not_isKIsospectralSubgraph_triangleAlt`, `weightedQuadForm_triangleExample_and_alt_eq_eight_sq`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06204

open Matrix SimpleGraph
open scoped BigOperators InnerProductSpace Matrix

/-! ### Radical Normalization Helpers -/

section RadicalHelpers

private lemma sqrt2_ne_zero : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
private lemma sqrt3_ne_zero : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
private lemma sq_sqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma sq_sqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma inv_sqrt2 : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
  field_simp [sqrt2_ne_zero]; rw [sq_sqrt2]
private lemma inv_sqrt3 : (Real.sqrt 3)⁻¹ = Real.sqrt 3 / 3 := by
  field_simp [sqrt3_ne_zero]; rw [sq_sqrt3]
private lemma sqrt6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num
private lemma sqrt8_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
private lemma inv_sqrt6 : (Real.sqrt 6)⁻¹ = Real.sqrt 2 * Real.sqrt 3 / 6 := by
  rw [sqrt6_eq, mul_inv, inv_sqrt2, inv_sqrt3]; ring
private lemma sq_inv_sqrt6 : (Real.sqrt 6)⁻¹ ^ 2 = 1 / 6 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma one_le_rank_of_ne_zero {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} {i j : n} (hij : A i j ≠ 0) : 1 ≤ A.rank := by
  classical
  let P : Matrix (Fin 1) n ℝ := Matrix.of fun _ r ↦ if r = i then (A i j)⁻¹ else 0
  let Q : Matrix n (Fin 1) ℝ := Matrix.of fun r _ ↦ if r = j then 1 else 0
  have hPAQ : P * (A * Q) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext a b; fin_cases a; fin_cases b
    simp [P, Q, Matrix.mul_apply, inv_mul_cancel₀ hij]
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = 1 := by simp
  calc 1 = (P * (A * Q)).rank := by rw [hPAQ, h1]
    _ ≤ (A * Q).rank := Matrix.rank_mul_le_right P (A * Q)
    _ ≤ A.rank := Matrix.rank_mul_le_left A Q

private lemma fin3_or (u : Fin 3) : u = 0 ∨ u = 1 ∨ u = 2 := by fin_cases u <;> simp

private lemma fin8_or (u : Fin 8) :
    u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by
  fin_cases u <;> simp

end RadicalHelpers

/-! ### Spanning-Tree $Q_4(x)$-Sparsifier of the $3$-Cube $Q_3$ -/

section CubeQ3Example

/-- Forward map of the explicit vertex bijection `Fin 8 ≃ (Fin 3 → Bool)` on $Q_3$. -/
def q3VertexFun : Fin 8 → (Fin 3 → Bool)
  | 0 => ![false, false, false]
  | 1 => ![true, false, false]
  | 2 => ![false, true, false]
  | 3 => ![false, false, true]
  | 4 => ![true, true, false]
  | 5 => ![true, false, true]
  | 6 => ![false, true, true]
  | 7 => ![true, true, true]

/-- Inverse map of the explicit vertex bijection `Fin 8 ≃ (Fin 3 → Bool)` on $Q_3$. -/
def q3VertexInv (x : Fin 3 → Bool) : Fin 8 :=
  match x 0, x 1, x 2 with
  | false, false, false => 0
  | true, false, false => 1
  | false, true, false => 2
  | false, false, true => 3
  | true, true, false => 4
  | true, false, true => 5
  | false, true, true => 6
  | true, true, true => 7

/-- Explicit vertex bijection `Fin 8 ≃ (Fin 3 → Bool)` matching the 1-indexed labeling `1..8` of
$Q_3$: `0↦(F,F,F)`, `1↦(T,F,F)`, `2↦(F,T,F)`, `3↦(F,F,T)`, `4↦(T,T,F)`, `5↦(T,F,T)`, `6↦(F,T,T)`,
`7↦(T,T,T)`. -/
def q3VertexEquiv : Fin 8 ≃ (Fin 3 → Bool) where
  toFun := q3VertexFun
  invFun := q3VertexInv
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    ext k; cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> fin_cases k <;>
      simp [q3VertexFun, q3VertexInv, h0, h1, h2]

/-- Ordered Laplacian eigenvalues `![0, 2, 2, 2, 4, 4, 4, 6]` of the $3$-cube $Q_3$. -/
def q3Lam : Fin 8 → ℝ := ![0, 2, 2, 2, 4, 4, 4, 6]

/-- Single-bit Walsh character `Bool → ℝ` sending `true ↦ -1` and `false ↦ 1`. -/
def walshSign (b : Bool) : ℝ := if b then -1 else 1

/-- Orthonormal Walsh–Hadamard Laplacian eigenbasis of `SimpleGraph.hypercubeGraph 3`, whose
$\lambda = 2$ eigenvectors `q3Phi 1`, `q3Phi 2`, `q3Phi 3` match the single-coordinate characters
on `q3VertexEquiv`. -/
noncomputable def q3Phi : Fin 8 → (Fin 3 → Bool) → ℝ
  | 0 => fun _ ↦ 1 / Real.sqrt 8
  | 1 => fun x ↦ walshSign (x 0) / Real.sqrt 8
  | 2 => fun x ↦ walshSign (x 1) / Real.sqrt 8
  | 3 => fun x ↦ walshSign (x 2) / Real.sqrt 8
  | 4 => fun x ↦ walshSign (x 0) * walshSign (x 1) / Real.sqrt 8
  | 5 => fun x ↦ walshSign (x 0) * walshSign (x 2) / Real.sqrt 8
  | 6 => fun x ↦ walshSign (x 1) * walshSign (x 2) / Real.sqrt 8
  | 7 => fun x ↦ walshSign (x 0) * walshSign (x 1) * walshSign (x 2) / Real.sqrt 8

private def q3HadInt : Fin 8 → Fin 8 → ℤ
  | 0 => ![1, 1, 1, 1, 1, 1, 1, 1]
  | 1 => ![1, -1, 1, 1, -1, -1, 1, -1]
  | 2 => ![1, 1, -1, 1, -1, 1, -1, -1]
  | 3 => ![1, 1, 1, -1, 1, -1, -1, -1]
  | 4 => ![1, -1, -1, 1, 1, -1, -1, 1]
  | 5 => ![1, -1, 1, -1, -1, 1, -1, 1]
  | 6 => ![1, 1, -1, -1, -1, -1, 1, 1]
  | 7 => ![1, -1, -1, -1, 1, 1, 1, -1]

private lemma q3Phi_equiv (i s : Fin 8) :
    q3Phi i (q3VertexEquiv s) = (q3HadInt i s : ℝ) / Real.sqrt 8 := by
  fin_cases i <;> fin_cases s <;>
    norm_num [q3Phi, q3VertexEquiv, q3VertexFun, walshSign, q3HadInt]

private lemma q3HadInt_dot (i j : Fin 8) :
    (∑ s : Fin 8, q3HadInt i s * q3HadInt j s) = if i = j then 8 else 0 := by
  revert i j; decide

private lemma q3_adj_equiv_iff (i j : Fin 8) :
    (hypercubeGraph 3).Adj (q3VertexEquiv i) (q3VertexEquiv j) ↔
      (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨ (i = 1 ∧ (j = 0 ∨ j = 4 ∨ j = 5)) ∨
      (i = 2 ∧ (j = 0 ∨ j = 4 ∨ j = 6)) ∨ (i = 3 ∧ (j = 0 ∨ j = 5 ∨ j = 6)) ∨
      (i = 4 ∧ (j = 1 ∨ j = 2 ∨ j = 7)) ∨ (i = 5 ∧ (j = 1 ∨ j = 3 ∨ j = 7)) ∨
      (i = 6 ∧ (j = 2 ∨ j = 3 ∨ j = 7)) ∨ (i = 7 ∧ (j = 4 ∨ j = 5 ∨ j = 6)) := by
  rw [SimpleGraph.hypercubeGraph_adj]
  revert i j; decide

private lemma dotProduct_q3Phi (i j : Fin 8) :
    q3Phi i ⬝ᵥ q3Phi j = if i = j then 1 else 0 := by
  have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hsum : ∑ s : Fin 8, q3Phi i (q3VertexEquiv s) * q3Phi j (q3VertexEquiv s) =
      ((∑ s : Fin 8, q3HadInt i s * q3HadInt j s : ℤ) : ℝ) / 8 := by
    simp only [q3Phi_equiv, Int.cast_sum, Int.cast_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [div_mul_div_comm, ← sq, h8]
  rw [dotProduct, ← q3VertexEquiv.sum_comp, hsum, q3HadInt_dot]
  split_ifs <;> norm_num

private def q3GraphLapFin : Matrix (Fin 8) (Fin 8) ℝ :=
  !![3, -1, -1, -1, 0, 0, 0, 0;
     -1, 3, 0, 0, -1, -1, 0, 0;
     -1, 0, 3, 0, -1, 0, -1, 0;
     -1, 0, 0, 3, 0, -1, -1, 0;
     0, -1, -1, 0, 3, 0, 0, -1;
     0, -1, 0, -1, 0, 3, 0, -1;
     0, 0, -1, -1, 0, 0, 3, -1;
     0, 0, 0, 0, -1, -1, -1, 3]

private lemma q3GraphLap_reindex (i j : Fin 8) :
    (hypercubeGraph 3).weightedLapMatrix (unitEdgeWeight (hypercubeGraph 3))
      (q3VertexEquiv i) (q3VertexEquiv j) = q3GraphLapFin i j := by
  by_cases hij : i = j
  · subst hij
    rw [weightedLapMatrix_apply_same, ← q3VertexEquiv.sum_comp]
    simp only [unitEdgeWeight_def, q3_adj_equiv_iff]
    fin_cases i <;> norm_num [Fin.sum_univ_eight, q3GraphLapFin]
  · rw [weightedLapMatrix_apply_of_ne _ _ (q3VertexEquiv.injective.ne hij)]
    simp only [unitEdgeWeight_def, q3_adj_equiv_iff]
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [q3GraphLapFin]

private lemma hypercubeGraph3_mulVec_q3Phi (i : Fin 8) :
    (hypercubeGraph 3).weightedLapMatrix (unitEdgeWeight (hypercubeGraph 3)) *ᵥ q3Phi i =
      q3Lam i • q3Phi i := by
  ext x; obtain ⟨s, rfl⟩ := q3VertexEquiv.surjective x
  rw [mulVec, dotProduct, ← q3VertexEquiv.sum_comp, Pi.smul_apply, smul_eq_mul, q3Phi_equiv]
  have hrow : (∑ t : Fin 8,
      (hypercubeGraph 3).weightedLapMatrix (unitEdgeWeight (hypercubeGraph 3))
        (q3VertexEquiv s) (q3VertexEquiv t) * q3Phi i (q3VertexEquiv t)) =
      (∑ t : Fin 8, q3GraphLapFin s t * (q3HadInt i t : ℝ)) / Real.sqrt 8 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [q3GraphLap_reindex, q3Phi_equiv, mul_div_assoc]
  have hint : ∑ t : Fin 8, q3GraphLapFin s t * (q3HadInt i t : ℝ) =
      q3Lam i * (q3HadInt i s : ℝ) := by
    fin_cases i <;> fin_cases s <;> norm_num [Fin.sum_univ_eight, q3GraphLapFin, q3HadInt, q3Lam]
  rw [hrow, hint, mul_div_assoc]

/-- `(q3Lam, q3Phi)` is an ordered Laplacian eigenbasis of `SimpleGraph.hypercubeGraph 3`. -/
theorem isLaplacianEigenbasis_q3 :
    IsLaplacianEigenbasis (hypercubeGraph 3) (unitEdgeWeight (hypercubeGraph 3)) q3Lam q3Phi := by
  refine ⟨⟨by simp, dotProduct_q3Phi, hypercubeGraph3_mulVec_q3Phi, fun i j hij ↦ ?_⟩,
    fun _ ↦ ⟨rfl, ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp [q3Lam] at hij ⊢ <;> norm_num
  · ext x; simp [q3Phi]

private lemma trace_symbolicLaplacian_q3
    (w_vec : EuclideanSpace ℝ (hypercubeGraph 3).edgeFinsetClassical) (i j : Fin 8) :
    let w := fun a b : Fin 8 ↦
      weightFnOfEdgeVec (hypercubeGraph 3) w_vec (q3VertexEquiv a) (q3VertexEquiv b)
    (i = 1 ∧ j = 1 →
      (symbolicLaplacian (hypercubeGraph 3) w_vec * vecMulVec (q3Phi i) (q3Phi j)).trace =
        (w 0 1 + w 2 4 + w 3 5 + w 6 7) / 2) ∧
    (i = 2 ∧ j = 2 →
      (symbolicLaplacian (hypercubeGraph 3) w_vec * vecMulVec (q3Phi i) (q3Phi j)).trace =
        (w 0 2 + w 1 4 + w 3 6 + w 5 7) / 2) ∧
    (i = 3 ∧ j = 3 →
      (symbolicLaplacian (hypercubeGraph 3) w_vec * vecMulVec (q3Phi i) (q3Phi j)).trace =
        (w 0 3 + w 1 5 + w 2 6 + w 4 7) / 2) ∧
    (1 ≤ i.1 → i.1 < j.1 → j.1 < 4 →
      (symbolicLaplacian (hypercubeGraph 3) w_vec * vecMulVec (q3Phi i) (q3Phi j)).trace = 0) := by
  intro w
  have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hLap : ∀ s t : Fin 8,
      symbolicLaplacian (hypercubeGraph 3) w_vec (q3VertexEquiv s) (q3VertexEquiv t) =
        if s = t then ∑ r : Fin 8,
          (if (hypercubeGraph 3).Adj (q3VertexEquiv r) (q3VertexEquiv s) then w r s else 0)
        else if (hypercubeGraph 3).Adj (q3VertexEquiv s) (q3VertexEquiv t) then -w s t else 0 := by
    intro s t; by_cases hst : s = t
    · subst hst
      simp only [↓reduceIte, symbolicLaplacian_def, weightedLapMatrix_apply_same]
      rw [← q3VertexEquiv.sum_comp]
    · simp only [hst, ↓reduceIte, symbolicLaplacian_def,
        weightedLapMatrix_apply_of_ne _ _ (q3VertexEquiv.injective.ne hst)]; rfl
  have htr : ∀ a b : Fin 8,
      (symbolicLaplacian (hypercubeGraph 3) w_vec * vecMulVec (q3Phi a) (q3Phi b)).trace =
        (∑ s : Fin 8, (q3HadInt b s : ℝ) *
          ∑ t : Fin 8, symbolicLaplacian (hypercubeGraph 3) w_vec
            (q3VertexEquiv s) (q3VertexEquiv t) * (q3HadInt a t : ℝ)) / 8 := by
    intro a b
    rw [trace, ← q3VertexEquiv.sum_comp]
    simp only [diag_apply, Matrix.mul_apply, vecMulVec_apply]
    have h1 : ∀ s : Fin 8,
        (∑ x : Fin 3 → Bool, symbolicLaplacian (hypercubeGraph 3) w_vec (q3VertexEquiv s) x *
          (q3Phi a x * q3Phi b (q3VertexEquiv s))) =
        ((q3HadInt b s : ℝ) * ∑ t : Fin 8, symbolicLaplacian (hypercubeGraph 3) w_vec
          (q3VertexEquiv s) (q3VertexEquiv t) * (q3HadInt a t : ℝ)) / 8 := fun s ↦ by
      rw [← q3VertexEquiv.sum_comp, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [q3Phi_equiv, q3Phi_equiv]
      calc symbolicLaplacian (hypercubeGraph 3) w_vec (q3VertexEquiv s) (q3VertexEquiv t) *
            ((q3HadInt a t : ℝ) / Real.sqrt 8 * ((q3HadInt b s : ℝ) / Real.sqrt 8))
          = (q3HadInt b s : ℝ) * (symbolicLaplacian (hypercubeGraph 3) w_vec
              (q3VertexEquiv s) (q3VertexEquiv t) * (q3HadInt a t : ℝ)) / Real.sqrt 8 ^ 2 := by ring
        _ = _ := by rw [h8]
    rw [Finset.sum_congr rfl fun s _ ↦ h1 s, ← Finset.sum_div]
  have hwsym : ∀ s t : Fin 8, w s t = w t s := fun s t ↦
    weightFnOfEdgeVec_symm (hypercubeGraph 3) w_vec (q3VertexEquiv s) (q3VertexEquiv t)
  have hexpand : ∀ a b : Fin 8,
      (symbolicLaplacian (hypercubeGraph 3) w_vec * vecMulVec (q3Phi a) (q3Phi b)).trace =
        (∑ s : Fin 8, (q3HadInt b s : ℝ) *
          ∑ t : Fin 8, (if s = t then ∑ r : Fin 8,
            (if (r = 0 ∧ (s = 1 ∨ s = 2 ∨ s = 3)) ∨ (r = 1 ∧ (s = 0 ∨ s = 4 ∨ s = 5)) ∨
              (r = 2 ∧ (s = 0 ∨ s = 4 ∨ s = 6)) ∨ (r = 3 ∧ (s = 0 ∨ s = 5 ∨ s = 6)) ∨
              (r = 4 ∧ (s = 1 ∨ s = 2 ∨ s = 7)) ∨ (r = 5 ∧ (s = 1 ∨ s = 3 ∨ s = 7)) ∨
              (r = 6 ∧ (s = 2 ∨ s = 3 ∨ s = 7)) ∨ (r = 7 ∧ (s = 4 ∨ s = 5 ∨ s = 6))
              then w r s else 0)
            else if (s = 0 ∧ (t = 1 ∨ t = 2 ∨ t = 3)) ∨ (s = 1 ∧ (t = 0 ∨ t = 4 ∨ t = 5)) ∨
              (s = 2 ∧ (t = 0 ∨ t = 4 ∨ t = 6)) ∨ (s = 3 ∧ (t = 0 ∨ t = 5 ∨ t = 6)) ∨
              (s = 4 ∧ (t = 1 ∨ t = 2 ∨ t = 7)) ∨ (s = 5 ∧ (t = 1 ∨ t = 3 ∨ t = 7)) ∨
              (s = 6 ∧ (t = 2 ∨ t = 3 ∨ t = 7)) ∨ (s = 7 ∧ (t = 4 ∨ t = 5 ∨ t = 6))
              then -w s t else 0) * (q3HadInt a t : ℝ)) / 8 := fun a b ↦ by
    rw [htr a b]; simp only [hLap, q3_adj_equiv_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩; rw [hexpand 1 1]
    norm_num [Fin.sum_univ_eight, q3HadInt]
    linear_combination (hwsym 1 0 + hwsym 4 2 + hwsym 5 3 + hwsym 7 6) / 4
  · rintro ⟨rfl, rfl⟩; rw [hexpand 2 2]
    norm_num [Fin.sum_univ_eight, q3HadInt]
    linear_combination (hwsym 2 0 + hwsym 4 1 + hwsym 6 3 + hwsym 7 5) / 4
  · rintro ⟨rfl, rfl⟩; rw [hexpand 3 3]
    norm_num [Fin.sum_univ_eight, q3HadInt]
    linear_combination (hwsym 3 0 + hwsym 5 1 + hwsym 6 2 + hwsym 7 4) / 4
  · intro hi1 hij hjk; rw [hexpand i j]
    fin_cases i <;> fin_cases j <;> simp at hi1 hij hjk
    · norm_num [Fin.sum_univ_eight, q3HadInt]
      rw [hwsym 2 0, hwsym 4 1, hwsym 6 3, hwsym 7 5]; ring
    · norm_num [Fin.sum_univ_eight, q3HadInt]
      rw [hwsym 3 0, hwsym 5 1, hwsym 6 2, hwsym 7 4]; ring
    · norm_num [Fin.sum_univ_eight, q3HadInt]
      rw [hwsym 3 0, hwsym 5 1, hwsym 6 2, hwsym 7 4]; ring

/-- **Parallel-class characterization of $P_{Q_3}^{Q(x)}(4)$**: an edge-weight vector lies in
`qkWeightPolyhedron (hypercubeGraph 3) q3Lam q3Phi 4` if and only if it is nonnegative and each of
the three parallel-edge classes of $Q_3$ sums to `4`. -/
theorem mem_qkWeightPolyhedron_q3_four_iff
    (w_vec : EuclideanSpace ℝ (hypercubeGraph 3).edgeFinsetClassical) :
    w_vec ∈ qkWeightPolyhedron (hypercubeGraph 3) q3Lam q3Phi 4 ↔
      (∀ e : (hypercubeGraph 3).edgeFinsetClassical, 0 ≤ w_vec.ofLp e) ∧
      (let w := fun a b : Fin 8 ↦
        weightFnOfEdgeVec (hypercubeGraph 3) w_vec (q3VertexEquiv a) (q3VertexEquiv b)
      w 0 1 + w 2 4 + w 3 5 + w 6 7 = 4 ∧
      w 0 2 + w 1 4 + w 3 6 + w 5 7 = 4 ∧
      w 0 3 + w 1 5 + w 2 6 + w 4 7 = 4) := by
  rw [mem_qkWeightPolyhedron_iff]
  refine and_congr_right fun _ ↦ ?_
  have h1 := (trace_symbolicLaplacian_q3 w_vec 1 1).1 ⟨rfl, rfl⟩
  have h2 := (trace_symbolicLaplacian_q3 w_vec 2 2).2.1 ⟨rfl, rfl⟩
  have h3 := (trace_symbolicLaplacian_q3 w_vec 3 3).2.2.1 ⟨rfl, rfl⟩
  constructor
  · rintro ⟨hd, _⟩
    have e1 := hd 1 (by decide) (by decide)
    have e2 := hd 2 (by decide) (by decide)
    have e3 := hd 3 (by decide) (by decide)
    rw [h1] at e1; rw [h2] at e2; rw [h3] at e3
    dsimp [q3Lam] at e1 e2 e3 ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨c1, c2, c3⟩
    refine ⟨fun i hi1 hik ↦ ?_, fun i j hi1 hij hjk ↦
      (trace_symbolicLaplacian_q3 w_vec i j).2.2.2 hi1 hij hjk⟩
    have hi : i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp at hi1 hik ⊢
    rcases hi with rfl | rfl | rfl
    · rw [h1]; dsimp [q3Lam]; linarith
    · rw [h2]; dsimp [q3Lam]; linarith
    · rw [h3]; dsimp [q3Lam]; linarith

/-- Edge-weight lookup table on `Fin 8` for `q3QkTreeWeight`. -/
def q3TreeRawWeight : Fin 8 → Fin 8 → ℝ
  | 0, 1 | 1, 0 => 3
  | 0, 3 | 3, 0 => 3
  | 0, 2 | 2, 0 => 2
  | 1, 4 | 4, 1 => 1
  | 2, 6 | 6, 2 => 1
  | 3, 5 | 5, 3 => 1
  | 5, 7 | 7, 5 => 1
  | _, _ => 0

/-- Boolean adjacency lookup table on `Fin 8` for `q3QkTree`. -/
def q3TreeFinAdj (i j : Fin 8) : Bool :=
  match i, j with
  | 0, 1 | 1, 0 | 0, 3 | 3, 0 | 0, 2 | 2, 0
  | 1, 4 | 4, 1 | 2, 6 | 6, 2 | 3, 5 | 5, 3 | 5, 7 | 7, 5 => true
  | _, _ => false

/-- The 7-edge spanning tree of $Q_3$ on `Fin 3 → Bool` with edges `(0,1)`, `(0,3)`, `(0,2)`,
`(1,4)`, `(2,6)`, `(3,5)`, and `(5,7)` under `q3VertexEquiv`. -/
def q3QkTree : SimpleGraph (Fin 3 → Bool) where
  Adj x y := q3TreeFinAdj (q3VertexEquiv.symm x) (q3VertexEquiv.symm y) = true
  symm := ⟨fun x y h ↦ by
    generalize q3VertexEquiv.symm x = i at h ⊢
    generalize q3VertexEquiv.symm y = j at h ⊢
    revert h; fin_cases i <;> fin_cases j <;> decide⟩
  loopless := ⟨fun x h ↦ by
    generalize q3VertexEquiv.symm x = i at h
    revert h; fin_cases i <;> decide⟩

/-- Decidable adjacency instance for `q3QkTree`. -/
instance instDecidableRelQ3QkTreeAdj : DecidableRel q3QkTree.Adj :=
  fun x y ↦ by dsimp only [q3QkTree]; infer_instance

/-- Positive edge weights on `q3QkTree` (`3` on `(0,1)` and `(0,3)`, `2` on `(0,2)`, `1` on
`(1,4)`, `(2,6)`, `(3,5)`, `(5,7)`, and `0` elsewhere). -/
def q3QkTreeWeight (x y : Fin 3 → Bool) : ℝ :=
  q3TreeRawWeight (q3VertexEquiv.symm x) (q3VertexEquiv.symm y)

/-- `q3QkTree` is a subgraph of `SimpleGraph.hypercubeGraph 3`. -/
theorem q3QkTree_le_hypercubeGraph : q3QkTree ≤ hypercubeGraph 3 := by
  intro x y h
  obtain ⟨i, rfl⟩ := q3VertexEquiv.surjective x
  obtain ⟨j, rfl⟩ := q3VertexEquiv.surjective y
  change q3TreeFinAdj _ _ = true at h
  rw [q3VertexEquiv.symm_apply_apply, q3VertexEquiv.symm_apply_apply] at h
  rw [q3_adj_equiv_iff]
  revert h; fin_cases i <;> fin_cases j <;> decide

/-- `q3QkTreeWeight` is a positive edge-weight function on `q3QkTree`. -/
theorem isPosEdgeWeight_q3QkTreeWeight : IsPosEdgeWeight q3QkTree q3QkTreeWeight := by
  refine ⟨fun x y ↦ ?_, fun x y h ↦ ?_, fun x y h ↦ ?_⟩ <;>
    obtain ⟨i, rfl⟩ := q3VertexEquiv.surjective x <;>
    obtain ⟨j, rfl⟩ := q3VertexEquiv.surjective y
  · dsimp only [q3QkTreeWeight]
    rw [q3VertexEquiv.symm_apply_apply, q3VertexEquiv.symm_apply_apply]
    fin_cases i <;> fin_cases j <;> rfl
  · change q3TreeFinAdj _ _ = true at h
    dsimp only [q3QkTreeWeight]
    rw [q3VertexEquiv.symm_apply_apply, q3VertexEquiv.symm_apply_apply] at h ⊢
    revert h; fin_cases i <;> fin_cases j <;> norm_num [q3TreeFinAdj, q3TreeRawWeight]
  · change ¬(q3TreeFinAdj _ _ = true) at h
    dsimp only [q3QkTreeWeight]
    rw [q3VertexEquiv.symm_apply_apply, q3VertexEquiv.symm_apply_apply] at h ⊢
    revert h; fin_cases i <;> fin_cases j <;> norm_num [q3TreeFinAdj, q3TreeRawWeight]

/-- `q3QkTree` is a spanning tree on `Fin 3 → Bool`. -/
theorem isTree_q3QkTree : q3QkTree.IsTree := by
  rw [isTree_iff_connected_and_card]
  have hreach : ∀ i : Fin 8, q3QkTree.Reachable (q3VertexEquiv i) (q3VertexEquiv 0) := by
    have a10 : q3QkTree.Adj (q3VertexEquiv 1) (q3VertexEquiv 0) := by decide
    have a20 : q3QkTree.Adj (q3VertexEquiv 2) (q3VertexEquiv 0) := by decide
    have a30 : q3QkTree.Adj (q3VertexEquiv 3) (q3VertexEquiv 0) := by decide
    have a41 : q3QkTree.Adj (q3VertexEquiv 4) (q3VertexEquiv 1) := by decide
    have a53 : q3QkTree.Adj (q3VertexEquiv 5) (q3VertexEquiv 3) := by decide
    have a62 : q3QkTree.Adj (q3VertexEquiv 6) (q3VertexEquiv 2) := by decide
    have a75 : q3QkTree.Adj (q3VertexEquiv 7) (q3VertexEquiv 5) := by decide
    intro i; fin_cases i
    · exact Reachable.refl _
    · exact a10.reachable
    · exact a20.reachable
    · exact a30.reachable
    · exact a41.reachable.trans a10.reachable
    · exact a53.reachable.trans a30.reachable
    · exact a62.reachable.trans a20.reachable
    · exact a75.reachable.trans (a53.reachable.trans a30.reachable)
  have hconn : q3QkTree.Connected := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨i, rfl⟩ := q3VertexEquiv.surjective x
    obtain ⟨j, rfl⟩ := q3VertexEquiv.surjective y
    exact (hreach i).trans (hreach j).symm
  have hcard2 : 2 * q3QkTree.edgeFinset.card = 14 := by
    rw [two_mul_card_edgeFinset]
    let pairEquiv : Fin 8 × Fin 8 ≃ (Fin 3 → Bool) × (Fin 3 → Bool) :=
      Equiv.prodCongr q3VertexEquiv q3VertexEquiv
    have hbij : (Finset.univ.filter fun p : (Fin 3 → Bool) × (Fin 3 → Bool) ↦
        q3QkTree.Adj p.1 p.2).card =
        (Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ q3TreeFinAdj p.1 p.2 = true).card := by
      refine Finset.card_bij (fun p _ ↦ pairEquiv.symm p)
        (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ pairEquiv.symm.injective h)
        (fun q hq ↦ ⟨pairEquiv q, ?_, ?_⟩)
      · rcases p with ⟨x, y⟩
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_univ _, hp.2⟩
      · rcases q with ⟨i, j⟩
        rw [Finset.mem_filter] at hq ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        change q3TreeFinAdj _ _ = true
        simpa [pairEquiv] using hq.2
      · exact pairEquiv.symm_apply_apply q
    rw [hbij]; decide
  have hedge : Nat.card q3QkTree.edgeSet = 7 := by
    rw [Nat.card_eq_fintype_card, ← q3QkTree.edgeFinset_card]; omega
  have hvert : Nat.card (Fin 3 → Bool) = 8 := by simp
  exact ⟨hconn, by omega⟩

/-- `(q3QkTree, q3QkTreeWeight)` is a spanning-tree `$Q_4(x)$-sparsifier` of $Q_3$. -/
theorem isQkSparsifier_q3QkTree :
    IsQkSparsifier (hypercubeGraph 3) (unitEdgeWeight (hypercubeGraph 3))
      q3Phi 4 q3QkTree q3QkTreeWeight := by
  rw [isQkSparsifier_iff_edgeVecOfWeightFn_mem isLaplacianEigenbasis_q3]
  refine ⟨q3QkTree_le_hypercubeGraph, isPosEdgeWeight_q3QkTreeWeight, ?_⟩
  rw [mem_qkWeightPolyhedron_q3_four_iff]
  have hw_eq : weightFnOfEdgeVec (hypercubeGraph 3)
      (edgeVecOfWeightFn (hypercubeGraph 3) q3QkTreeWeight) = q3QkTreeWeight :=
    weightFnOfEdgeVec_edgeVecOfWeightFn isPosEdgeWeight_q3QkTreeWeight.symm fun u v hna ↦
      isPosEdgeWeight_q3QkTreeWeight.eq_zero_of_not_adj fun hT ↦ hna (q3QkTree_le_hypercubeGraph hT)
  refine ⟨fun e ↦ ?_, ?_⟩
  · rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ u v =>
      rw [ofLp_edgeVecOfWeightFn_apply, sym2Weight_mk_of_symm isPosEdgeWeight_q3QkTreeWeight.symm]
      exact isPosEdgeWeight_q3QkTreeWeight.nonneg u v
  · rw [hw_eq]
    norm_num [q3QkTreeWeight, q3TreeRawWeight]

/-- Direct confirmation that $\phi_i^\top L_{\tilde G} \phi_j = 2 \delta_{ij}$ for
$i, j \in \{1, 2, 3\}$ (`0`-indexed for $2, 3, 4$). -/
theorem q3QkTree_quadForm_on_lowEigen {i j : Fin 8} (hi : 1 ≤ i.1 ∧ i.1 < 4)
    (hj : 1 ≤ j.1 ∧ j.1 < 4) :
    q3Phi i ⬝ᵥ (q3QkTree.weightedLapMatrix q3QkTreeWeight *ᵥ q3Phi j) =
      if i = j then 2 else 0 := by
  have hmem := (mem_qkWeightPolyhedron_iff.mp
    ((isQkSparsifier_iff_edgeVecOfWeightFn_mem isLaplacianEigenbasis_q3).mp
      isQkSparsifier_q3QkTree).2.2).2
  have hL : symbolicLaplacian (hypercubeGraph 3)
      (edgeVecOfWeightFn (hypercubeGraph 3) q3QkTreeWeight) =
      q3QkTree.weightedLapMatrix q3QkTreeWeight :=
    symbolicLaplacian_edgeVecOfWeightFn q3QkTree_le_hypercubeGraph isPosEdgeWeight_q3QkTreeWeight
  have htr : ∀ a b : Fin 8,
      q3Phi a ⬝ᵥ (q3QkTree.weightedLapMatrix q3QkTreeWeight *ᵥ q3Phi b) =
        (symbolicLaplacian (hypercubeGraph 3)
          (edgeVecOfWeightFn (hypercubeGraph 3) q3QkTreeWeight) *
          vecMulVec (q3Phi b) (q3Phi a)).trace := by
    intro a b; rw [hL]; simp only [trace, diag_apply, Matrix.mul_apply, vecMulVec_apply,
      dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [htr i j]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; rw [hmem.1 i hi.1 hi.2]
    fin_cases i <;> simp [q3Lam] at hi ⊢
  · simp only [hij, ↓reduceIte]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · rw [trace_symbolicLaplacian_mul_vecMulVec_comm, hmem.2 i j hi.1 hlt hj.2]
    · exact hmem.2 j i hj.1 hgt hi.2

private def q3TreeLapFin : Matrix (Fin 8) (Fin 8) ℝ :=
  !![8, -3, -2, -3, 0, 0, 0, 0;
     -3, 4, 0, 0, -1, 0, 0, 0;
     -2, 0, 3, 0, 0, 0, -1, 0;
     -3, 0, 0, 4, 0, -1, 0, 0;
     0, -1, 0, 0, 1, 0, 0, 0;
     0, 0, 0, -1, 0, 2, 0, -1;
     0, 0, -1, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, -1, 0, 1]

private lemma q3TreeLap_reindex (i j : Fin 8) :
    q3QkTree.weightedLapMatrix q3QkTreeWeight (q3VertexEquiv i) (q3VertexEquiv j) =
      q3TreeLapFin i j := by
  by_cases hij : i = j
  · subst hij
    rw [weightedLapMatrix_apply_same, ← q3VertexEquiv.sum_comp]
    have hadj : ∀ k : Fin 8,
        (if q3QkTree.Adj (q3VertexEquiv k) (q3VertexEquiv i)
          then q3QkTreeWeight (q3VertexEquiv k) (q3VertexEquiv i) else 0) =
        if q3TreeFinAdj k i = true then q3TreeRawWeight k i else 0 := fun k ↦ by
      change (if q3TreeFinAdj _ _ = true then q3TreeRawWeight _ _ else 0) = _
      rw [q3VertexEquiv.symm_apply_apply, q3VertexEquiv.symm_apply_apply]
    simp only [hadj]
    fin_cases i <;> norm_num [Fin.sum_univ_eight, q3TreeFinAdj, q3TreeRawWeight, q3TreeLapFin]
  · rw [weightedLapMatrix_apply_of_ne _ _ (q3VertexEquiv.injective.ne hij)]
    change (if q3TreeFinAdj _ _ = true then -q3TreeRawWeight _ _ else 0) = _
    rw [q3VertexEquiv.symm_apply_apply, q3VertexEquiv.symm_apply_apply]
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      norm_num [q3TreeFinAdj, q3TreeRawWeight, q3TreeLapFin]

private def q3GraphVec (u : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![3 * u 0 - u 1 - u 2 - u 3,
    -u 0 + 3 * u 1 - u 4 - u 5,
    -u 0 + 3 * u 2 - u 4 - u 6,
    -u 0 + 3 * u 3 - u 5 - u 6,
    -u 1 - u 2 + 3 * u 4 - u 7,
    -u 1 - u 3 + 3 * u 5 - u 7,
    -u 2 - u 3 + 3 * u 6 - u 7,
    -u 4 - u 5 - u 6 + 3 * u 7]

private def q3TreeVec (u : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![8 * u 0 - 3 * u 1 - 2 * u 2 - 3 * u 3,
    -3 * u 0 + 4 * u 1 - u 4,
    -2 * u 0 + 3 * u 2 - u 6,
    -3 * u 0 + 4 * u 3 - u 5,
    -u 1 + u 4,
    -u 3 + 2 * u 5 - u 7,
    -u 2 + u 6,
    -u 5 + u 7]

private lemma q3GraphLapFin_mulVec (u : Fin 8 → ℝ) : q3GraphLapFin *ᵥ u = q3GraphVec u := by
  ext i; rcases fin8_or i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mulVec, dotProduct, Fin.sum_univ_eight, q3GraphLapFin, q3GraphVec] <;> ring

private lemma q3TreeLapFin_mulVec (u : Fin 8 → ℝ) : q3TreeLapFin *ᵥ u = q3TreeVec u := by
  ext i; rcases fin8_or i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mulVec, dotProduct, Fin.sum_univ_eight, q3TreeLapFin, q3TreeVec] <;> ring

/-- **Absence of shared non-constant eigenvectors**: no nonzero vector orthogonal to `1` is
simultaneously an eigenvector of $L_{Q_3}$ and $L_{\tilde G}$. -/
theorem q3QkTree_no_shared_nontrivial_eigenvector (v : (Fin 3 → Bool) → ℝ) (hv : v ≠ 0)
    (horth : (1 : (Fin 3 → Bool) → ℝ) ⬝ᵥ v = 0) (μ ν : ℝ)
    (hG : (hypercubeGraph 3).weightedLapMatrix (unitEdgeWeight (hypercubeGraph 3)) *ᵥ v = μ • v)
    (hT : q3QkTree.weightedLapMatrix q3QkTreeWeight *ᵥ v = ν • v) : False := by
  let u : Fin 8 → ℝ := fun i ↦ v (q3VertexEquiv i)
  have hu_sum : ∑ i : Fin 8, u i = 0 := by
    rw [dotProduct, ← q3VertexEquiv.sum_comp] at horth
    simpa [u] using horth
  have huG : q3GraphLapFin *ᵥ u = μ • u := by
    ext i; have hi := congrFun hG (q3VertexEquiv i)
    rw [mulVec, dotProduct, ← q3VertexEquiv.sum_comp, Pi.smul_apply, smul_eq_mul] at hi
    simpa only [mulVec, dotProduct, q3GraphLap_reindex, Pi.smul_apply, smul_eq_mul, u] using hi
  have huT : q3TreeLapFin *ᵥ u = ν • u := by
    ext i; have hi := congrFun hT (q3VertexEquiv i)
    rw [mulVec, dotProduct, ← q3VertexEquiv.sum_comp, Pi.smul_apply, smul_eq_mul] at hi
    simpa only [mulVec, dotProduct, q3TreeLap_reindex, Pi.smul_apply, smul_eq_mul, u] using hi
  have hcomm1 : q3GraphVec (q3TreeVec u) = q3TreeVec (q3GraphVec u) := by
    rw [← q3TreeLapFin_mulVec u, huT, ← q3GraphLapFin_mulVec u, huG,
      ← q3GraphLapFin_mulVec _, ← q3TreeLapFin_mulVec _,
      mulVec_smul, mulVec_smul, huG, huT, smul_smul, smul_smul, mul_comm]
  have hL1 : q3GraphVec (q3TreeVec (q3TreeVec u)) = (μ * ν * ν) • u := by
    rw [← q3TreeLapFin_mulVec u, huT, ← q3TreeLapFin_mulVec (ν • u), mulVec_smul, huT,
      ← q3GraphLapFin_mulVec _, mulVec_smul, mulVec_smul, huG, smul_smul, smul_smul]
    congr 1; ring
  have hL2 : q3TreeVec (q3TreeVec (q3GraphVec u)) = (μ * ν * ν) • u := by
    rw [← q3GraphLapFin_mulVec u, huG, ← q3TreeLapFin_mulVec (μ • u), mulVec_smul, huT,
      ← q3TreeLapFin_mulVec _, mulVec_smul, mulVec_smul, huT, smul_smul, smul_smul]
  have hcomm2 : q3GraphVec (q3TreeVec (q3TreeVec u)) = q3TreeVec (q3TreeVec (q3GraphVec u)) :=
    hL1.trans hL2.symm
  have c0 := congrFun hcomm1 0; have c1 := congrFun hcomm1 1
  have c2 := congrFun hcomm1 2; have c3 := congrFun hcomm1 3
  have c4 := congrFun hcomm1 4; have c5 := congrFun hcomm1 5
  have d1 := congrFun hcomm2 1
  simp only [Fin.sum_univ_eight] at hu_sum
  dsimp only [q3GraphVec, q3TreeVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at c0 c1 c2 c3 c4 c5 d1
  have hu_zero : ∀ i : Fin 8, u i = 0 := fun i ↦ by
    rcases fin8_or i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      linarith only [hu_sum, c0, c1, c2, c3, c4, c5, d1]
  apply hv; ext x; obtain ⟨i, rfl⟩ := q3VertexEquiv.surjective x
  exact hu_zero i

/-- `(q3QkTree, q3QkTreeWeight)` is not $2$-isospectral to $Q_3$ under any Laplacian eigenbasis of
$Q_3$ (refuting the converse of quadratic-form preservation). -/
theorem not_isKIsospectralSubgraph_q3QkTree {lamG : Fin 8 → ℝ} {phiG : Fin 8 → (Fin 3 → Bool) → ℝ}
    (hBasisG : IsLaplacianEigenbasis (hypercubeGraph 3) (unitEdgeWeight (hypercubeGraph 3))
      lamG phiG) :
    ¬IsKIsospectralSubgraph (hypercubeGraph 3) (unitEdgeWeight (hypercubeGraph 3))
      lamG phiG 2 q3QkTree q3QkTreeWeight := by
  rintro ⟨_, _, lamT, phiT, hBasisT, hmatch⟩
  obtain ⟨_, hphi1⟩ := hmatch ⟨1, by decide⟩ (by decide)
  have h1_ne : phiG ⟨1, by decide⟩ ≠ 0 :=
    hBasisG.isOrderedEigenbasis.phi_ne_zero ⟨1, by decide⟩
  have hsum : (1 : (Fin 3 → Bool) → ℝ) ⬝ᵥ phiG ⟨1, by decide⟩ = 0 := by
    simpa [dotProduct] using hBasisG.sum_phi_eq_zero_of_pos (i := ⟨1, by decide⟩) (by decide)
  have hmulG := hBasisG.isOrderedEigenbasis.mulVec_phi ⟨1, by decide⟩
  have hmulT := hBasisT.mulVec_phi ⟨1, by decide⟩
  rw [hphi1] at hmulT
  exact q3QkTree_no_shared_nontrivial_eigenvector (phiG ⟨1, by decide⟩) h1_ne hsum
    (lamG ⟨1, by decide⟩) (lamT ⟨1, by decide⟩) hmulG hmulT

/-- **Second eigenvalue bounds for the $Q_3$ spanning-tree $Q_4(x)$-sparsifier**: for every
Laplacian eigenbasis `(lamT, phiT)` of `(q3QkTree, q3QkTreeWeight)`,
`7353 / 20000 < lamT 1 < 1471 / 4000` (`|lamT 1 - 0.3677| < 10⁻⁴`, vs. `q3Lam 1 = 2`). -/
theorem q3QkTree_second_eigenvalue_bounds {lamT : Fin 8 → ℝ} {phiT : Fin 8 → (Fin 3 → Bool) → ℝ}
    (hBasisT : IsLaplacianEigenbasis q3QkTree q3QkTreeWeight lamT phiT) :
    7353 / 20000 < lamT ⟨1, by decide⟩ ∧ lamT ⟨1, by decide⟩ < 1471 / 4000 := by
  let i1 : Fin 8 := ⟨1, by decide⟩
  refine ⟨?_, ?_⟩
  · -- Lower bound via exact tree-branch elimination on `v = phiT 1 ∘ q3VertexEquiv`
    by_contra! hle
    let μ := lamT i1
    have hμ0 : 0 ≤ μ := by
      have h0 := hBasisT.lam_zero (by decide)
      have hm := hBasisT.isOrderedEigenbasis.monotone_lam (show (⟨0, by decide⟩ : Fin 8) ≤ i1
        by decide)
      linarith
    let v : Fin 8 → ℝ := fun s ↦ phiT i1 (q3VertexEquiv s)
    have hv_norm : ∑ s : Fin 8, v s ^ 2 = 1 := by
      have h := hBasisT.isOrderedEigenbasis.dotProduct_phi_self i1
      rw [dotProduct, ← q3VertexEquiv.sum_comp] at h
      simpa only [sq, v] using h
    have hv_sum : ∑ s : Fin 8, v s = 0 := by
      have h := hBasisT.sum_phi_eq_zero_of_pos (i := i1) (by decide)
      rwa [← q3VertexEquiv.sum_comp] at h
    have hv_eig : ∀ s : Fin 8, q3TreeVec v s - μ * v s = 0 := fun s ↦ by
      have h := congrFun (hBasisT.isOrderedEigenbasis.mulVec_phi i1) (q3VertexEquiv s)
      rw [mulVec, dotProduct, ← q3VertexEquiv.sum_comp, Pi.smul_apply, smul_eq_mul] at h
      have h' : (q3TreeLapFin *ᵥ v) s = μ * v s := by
        simpa only [mulVec, dotProduct, q3TreeLap_reindex, v, μ] using h
      rw [q3TreeLapFin_mulVec] at h'
      linarith
    have r1 := hv_eig 1; have r2 := hv_eig 2; have r3 := hv_eig 3
    have r4 := hv_eig 4; have r5 := hv_eig 5; have r6 := hv_eig 6; have r7 := hv_eig 7
    simp only [Fin.sum_univ_eight] at hv_sum
    dsimp only [q3TreeVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at r1 r2 r3 r4 r5 r6 r7
    let b1 := μ ^ 2 - 5 * μ + 3
    let b2 := μ ^ 2 - 4 * μ + 2
    let b3 := -μ ^ 3 + 7 * μ ^ 2 - 12 * μ + 3
    have e1 : b1 * v 1 = 3 * (1 - μ) * v 0 := by
      dsimp only [b1]; linear_combination (1 - μ) * r1 + r4
    have e4 : b1 * v 4 = 3 * v 0 := by
      dsimp only [b1]; linear_combination r1 + (4 - μ) * r4
    have e2 : b2 * v 2 = 2 * (1 - μ) * v 0 := by
      dsimp only [b2]; linear_combination (1 - μ) * r2 + r6
    have e6 : b2 * v 6 = 2 * v 0 := by
      dsimp only [b2]; linear_combination r2 + (3 - μ) * r6
    have e3 : b3 * v 3 = 3 * (μ ^ 2 - 3 * μ + 1) * v 0 := by
      dsimp only [b3]; linear_combination (μ ^ 2 - 3 * μ + 1) * r3 + (1 - μ) * r5 + r7
    have e5 : b3 * v 5 = 3 * (1 - μ) * v 0 := by
      dsimp only [b3]; linear_combination (1 - μ) * r3 + (μ ^ 2 - 5 * μ + 4) * r5 + (4 - μ) * r7
    have e7 : b3 * v 7 = 3 * v 0 := by
      dsimp only [b3]; linear_combination r3 + (4 - μ) * r5 + (μ ^ 2 - 6 * μ + 7) * r7
    let S := -μ ^ 7 + 24 * μ ^ 6 - 206 * μ ^ 5 + 840 * μ ^ 4 - 1749 * μ ^ 3 +
      1824 * μ ^ 2 - 864 * μ + 144
    have hSv0 : S * v 0 = 0 := by
      dsimp only [b1, b2, b3, S] at e1 e4 e2 e6 e3 e5 e7 ⊢
      linear_combination (μ ^ 2 - 5 * μ + 3) * (μ ^ 2 - 4 * μ + 2) *
          (-μ ^ 3 + 7 * μ ^ 2 - 12 * μ + 3) * hv_sum -
        (μ ^ 2 - 4 * μ + 2) * (-μ ^ 3 + 7 * μ ^ 2 - 12 * μ + 3) * e1 -
        (μ ^ 2 - 4 * μ + 2) * (-μ ^ 3 + 7 * μ ^ 2 - 12 * μ + 3) * e4 -
        (μ ^ 2 - 5 * μ + 3) * (-μ ^ 3 + 7 * μ ^ 2 - 12 * μ + 3) * e2 -
        (μ ^ 2 - 5 * μ + 3) * (-μ ^ 3 + 7 * μ ^ 2 - 12 * μ + 3) * e6 -
        (μ ^ 2 - 5 * μ + 3) * (μ ^ 2 - 4 * μ + 2) * e3 -
        (μ ^ 2 - 5 * μ + 3) * (μ ^ 2 - 4 * μ + 2) * e5 -
        (μ ^ 2 - 5 * μ + 3) * (μ ^ 2 - 4 * μ + 2) * e7
    let t := 7353 / 20000 - μ
    have ht_nn : 0 ≤ t := by dsimp [t, μ]; linarith
    have hS_eq : S = t ^ 7 + 428529 / 20000 * t ^ 6 + 62358758789 / 400000000 * t ^ 5 +
        813185854528161 / 1600000000000 * t ^ 4 +
        24605612140785472167 / 32000000000000000 * t ^ 3 +
        1536788098773006858108147 / 3200000000000000000000 * t ^ 2 +
        5307387527213444569820291703 / 64000000000000000000000000 * t +
        1070643266225618704452718263 / 1280000000000000000000000000000 := by
      dsimp [S, t]; ring
    have hS_pos : 0 < S := by rw [hS_eq]; positivity
    have hv0 : v 0 = 0 := (mul_eq_zero.mp hSv0).resolve_left hS_pos.ne'
    have hμ_le : μ ≤ 7353 / 20000 := hle
    have hsq : 0 ≤ μ ^ 2 := sq_nonneg μ
    have hb1_pos : 0 < b1 := by dsimp only [b1]; linarith only [hμ0, hμ_le, hsq]
    have hb2_pos : 0 < b2 := by dsimp only [b2]; linarith only [hμ0, hμ_le, hsq]
    have hv1 : v 1 = 0 := (mul_eq_zero.mp (by rw [e1, hv0]; ring)).resolve_left hb1_pos.ne'
    have hv4 : v 4 = 0 := (mul_eq_zero.mp (by rw [e4, hv0]; ring)).resolve_left hb1_pos.ne'
    have hv2 : v 2 = 0 := (mul_eq_zero.mp (by rw [e2, hv0]; ring)).resolve_left hb2_pos.ne'
    have hv6 : v 6 = 0 := (mul_eq_zero.mp (by rw [e6, hv0]; ring)).resolve_left hb2_pos.ne'
    have hv357 : v 3 + v 5 + v 7 = 0 := by linarith only [hv_sum, hv0, hv1, hv2, hv4, hv6]
    have hv3_eq : (μ ^ 2 - 7 * μ + 9) * v 3 = 0 := by
      linear_combination (1 - μ) * hv357 + (2 - μ) * r3 - r7 + (6 - 3 * μ) * hv0
    have hq_pos : 0 < μ ^ 2 - 7 * μ + 9 := by linarith only [hμ0, hμ_le, hsq]
    have hv3 : v 3 = 0 := (mul_eq_zero.mp hv3_eq).resolve_left hq_pos.ne'
    have hv5 : v 5 = 0 := by rw [hv0, hv3] at r3; linarith only [r3]
    have hv7 : v 7 = 0 := by linarith only [hv357, hv3, hv5]
    simp only [Fin.sum_univ_eight, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7] at hv_norm
    norm_num at hv_norm
  · -- Upper bound via Rayleigh quotient on rational test vector `u_fin`
    let u_fin : Fin 8 → ℝ := ![11, 16, 21, -2, 25, -40, 33, -64]
    let u : (Fin 3 → Bool) → ℝ := fun x ↦ u_fin (q3VertexEquiv.symm x)
    have hu_norm : u ⬝ᵥ u = 8232 := by
      rw [dotProduct, ← q3VertexEquiv.sum_comp]
      simp only [u, Equiv.symm_apply_apply, Fin.sum_univ_eight, u_fin]
      norm_num
    have hu_quad : u ⬝ᵥ (q3QkTree.weightedLapMatrix q3QkTreeWeight *ᵥ u) = 3027 := by
      rw [dotProduct, ← q3VertexEquiv.sum_comp]
      have hmul : ∀ i : Fin 8,
          (q3QkTree.weightedLapMatrix q3QkTreeWeight *ᵥ u) (q3VertexEquiv i) =
            (q3TreeLapFin *ᵥ u_fin) i := fun i ↦ by
        rw [mulVec, dotProduct, ← q3VertexEquiv.sum_comp]
        simp only [q3TreeLap_reindex, u, Equiv.symm_apply_apply]; rfl
      simp only [hmul, q3TreeLapFin_mulVec, u, Equiv.symm_apply_apply, Fin.sum_univ_eight,
        q3TreeVec, u_fin, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have hu_phi0 : phiT 0 ⬝ᵥ u = 0 := by
      rw [show (0 : Fin 8) = ⟨0, by decide⟩ from rfl,
        hBasisT.phi_zero (by decide), dotProduct, ← q3VertexEquiv.sum_comp]
      simp only [u, Equiv.symm_apply_apply, Fin.sum_univ_eight]
      dsimp [u_fin]; ring
    have hexp_norm := hBasisT.isOrderedEigenbasis.dotProduct_eq_sum_dotProduct_phi u u
    have hexp_quad := hBasisT.isOrderedEigenbasis.quadForm_eq_sum u
    have hle_quad : lamT i1 * (u ⬝ᵥ u) ≤
        u ⬝ᵥ (q3QkTree.weightedLapMatrix q3QkTreeWeight *ᵥ u) := by
      rw [hexp_norm, hexp_quad, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj0 : j = 0
      · subst hj0; simp [hu_phi0]
      · have hj1 : i1 ≤ j := by fin_cases j <;> simp [i1] at hj0 ⊢
        have hmon := hBasisT.isOrderedEigenbasis.monotone_lam hj1
        rw [← sq]; exact mul_le_mul_of_nonneg_right hmon (sq_nonneg _)
    rw [hu_norm, hu_quad] at hle_quad
    linarith

end CubeQ3Example

/-! ### Weighted Triangle $K_3$: $Q_2(x)$-Sparsifier Polytope and $\mathrm{Sp}_G(2)$ -/

section WeightedTriangleExample

/-- Edge weights `w 0 1 = 1`, `w 0 2 = 2`, `w 1 2 = 2` on `(⊤ : SimpleGraph (Fin 3))`. -/
def triangleExampleWeight : Fin 3 → Fin 3 → ℝ
  | 0, 1 | 1, 0 => 1
  | 0, 2 | 2, 0 => 2
  | 1, 2 | 2, 1 => 2
  | _, _ => 0

/-- Ordered Laplacian eigenvalues `![0, 4, 6]` of `(⊤, triangleExampleWeight)`. -/
def triangleLam : Fin 3 → ℝ := ![0, 4, 6]

/-- Orthonormal eigenbasis of `(⊤, triangleExampleWeight)` with eigenvalues `0, 4, 6`. -/
noncomputable def trianglePhi : Fin 3 → Fin 3 → ℝ
  | 0 => fun _ ↦ 1 / Real.sqrt 3
  | 1 => (1 / Real.sqrt 2) • ![1, -1, 0]
  | 2 => (1 / Real.sqrt 6) • ![1, 1, -2]

/-- General `3 × 3` symmetric Laplacian matrix with edge weights `a` on `(0, 1)`, `b` on `(0, 2)`,
and `c` on `(1, 2)`. -/
def triangleParamLaplacian (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a + b, -a, -b; -a, a + c, -c; -b, -c, b + c]

/-- `triangleExampleWeight` is a positive edge-weight function on `(⊤ : SimpleGraph (Fin 3))`. -/
theorem isPosEdgeWeight_triangleExampleWeight :
    IsPosEdgeWeight (⊤ : SimpleGraph (Fin 3)) triangleExampleWeight := by
  refine ⟨fun u v ↦ by fin_cases u <;> fin_cases v <;> rfl,
    fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp [triangleExampleWeight] at h ⊢,
    fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp [triangleExampleWeight] at h ⊢⟩

/-- The weighted Laplacian of `(⊤, triangleExampleWeight)` is `triangleParamLaplacian 1 2 2`. -/
theorem weightedLapMatrix_triangleExample :
    (⊤ : SimpleGraph (Fin 3)).weightedLapMatrix triangleExampleWeight =
      triangleParamLaplacian 1 2 2 := by
  ext i j; by_cases hij : i = j
  · subst hij; fin_cases i <;>
      norm_num [weightedLapMatrix_apply_same, Fin.sum_univ_three, triangleExampleWeight,
        triangleParamLaplacian]
  · fin_cases i <;> fin_cases j <;> simp at hij <;>
      norm_num [weightedLapMatrix_apply_of_ne, hij, triangleExampleWeight, triangleParamLaplacian]

/-- `(triangleLam, trianglePhi)` is an ordered Laplacian eigenbasis of
`(⊤, triangleExampleWeight)`. -/
theorem isLaplacianEigenbasis_triangleExample :
    IsLaplacianEigenbasis (⊤ : SimpleGraph (Fin 3)) triangleExampleWeight
      triangleLam trianglePhi := by
  refine ⟨⟨by simp, fun i j ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩,
    fun _ ↦ ⟨rfl, by ext v; simp [trianglePhi]⟩⟩
  · by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      fin_cases i <;>
        (simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul, one_div,
          inv_sqrt2, inv_sqrt3, inv_sqrt6, trianglePhi]; ring_nf) <;>
        norm_num [sq_sqrt2, sq_sqrt3]
    · simp only [hij, ↓reduceIte]
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        (simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul, one_div,
          inv_sqrt2, inv_sqrt3, inv_sqrt6, trianglePhi]; ring)
  · rw [weightedLapMatrix_triangleExample]; ext v
    rcases fin3_or i with rfl | rfl | rfl <;> rcases fin3_or v with rfl | rfl | rfl <;>
      simp [mulVec, dotProduct, Fin.sum_univ_three, triangleParamLaplacian,
        triangleLam, trianglePhi, inv_sqrt2, inv_sqrt3, inv_sqrt6] <;> ring
  · fin_cases i <;> fin_cases j <;> simp [triangleLam] at hij ⊢; norm_num

/-- Symmetric edge-weight function on `Fin 3` with weights `a` on `(0,1)`, `b` on `(0,2)`, and `c`
on `(1,2)`. -/
def triangleParamWeightFn (a b c : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 1 | 1, 0 => a
  | 0, 2 | 2, 0 => b
  | 1, 2 | 2, 1 => c
  | _, _ => 0

private lemma symbolicLaplacian_edgeVec_triangleParam (a b c : ℝ) :
    symbolicLaplacian (⊤ : SimpleGraph (Fin 3))
      (edgeVecOfWeightFn (⊤ : SimpleGraph (Fin 3)) (triangleParamWeightFn a b c)) =
      triangleParamLaplacian a b c := by
  have hsym : ∀ u v, triangleParamWeightFn a b c u v = triangleParamWeightFn a b c v u :=
    fun u v ↦ by fin_cases u <;> fin_cases v <;> rfl
  have hna : ∀ u v, ¬(⊤ : SimpleGraph (Fin 3)).Adj u v → triangleParamWeightFn a b c u v = 0 :=
    fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp [triangleParamWeightFn] at h ⊢
  rw [symbolicLaplacian_def, weightFnOfEdgeVec_edgeVecOfWeightFn hsym hna]
  ext i j; by_cases hij : i = j
  · subst hij; rcases fin3_or i with rfl | rfl | rfl <;>
      simp [weightedLapMatrix_apply_same, Fin.sum_univ_three,
        triangleParamWeightFn, triangleParamLaplacian]
  · rw [weightedLapMatrix_apply_of_ne _ _ hij]
    simp only [top_adj, ne_eq, hij, not_false_eq_true, ↓reduceIte]
    rcases fin3_or i with rfl | rfl | rfl <;> rcases fin3_or j with rfl | rfl | rfl <;>
      simp [triangleParamWeightFn, triangleParamLaplacian] at hij ⊢

/-- **Characterization of $Q_2(x)$-sparsifier Laplacians on $K_3$**: `triangleParamLaplacian a b c`
lies in `qkSparsifierLaplacianSet` iff `0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 4 * a + b + c = 8`. -/
theorem triangleParamLaplacian_mem_qkSparsifierLaplacianSet_iff (a b c : ℝ) :
    triangleParamLaplacian a b c ∈
      qkSparsifierLaplacianSet (⊤ : SimpleGraph (Fin 3)) triangleExampleWeight trianglePhi 2 ↔
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 4 * a + b + c = 8 := by
  rw [qkSparsifierLaplacianSet_eq_image_qkWeightPolyhedron isLaplacianEigenbasis_triangleExample]
  let w₀ := edgeVecOfWeightFn (⊤ : SimpleGraph (Fin 3)) (triangleParamWeightFn a b c)
  have hL₀ : symbolicLaplacian (⊤ : SimpleGraph (Fin 3)) w₀ = triangleParamLaplacian a b c :=
    symbolicLaplacian_edgeVec_triangleParam a b c
  have hmem_iff : triangleParamLaplacian a b c ∈
      symbolicLaplacian (⊤ : SimpleGraph (Fin 3)) ''
        qkWeightPolyhedron (⊤ : SimpleGraph (Fin 3)) triangleLam trianglePhi 2 ↔
      w₀ ∈ qkWeightPolyhedron (⊤ : SimpleGraph (Fin 3)) triangleLam trianglePhi 2 := by
    rw [Set.mem_image]
    exact ⟨fun ⟨w₁, hw₁, hEq⟩ ↦ symbolicLaplacian_injective _ (hEq.trans hL₀.symm) ▸ hw₁,
      fun hw₀ ↦ ⟨w₀, hw₀, hL₀⟩⟩
  rw [hmem_iff, mem_qkWeightPolyhedron_iff]
  have htr : (symbolicLaplacian (⊤ : SimpleGraph (Fin 3)) w₀ *
      vecMulVec (trianglePhi 1) (trianglePhi 1)).trace = (4 * a + b + c) / 2 := by
    rw [hL₀]; simp only [trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, Fin.sum_univ_three]
    simp [triangleParamLaplacian, trianglePhi, inv_sqrt2]
    ring_nf; rw [sq_sqrt2]; ring
  have hsym : ∀ u v, triangleParamWeightFn a b c u v = triangleParamWeightFn a b c v u :=
    fun u v ↦ by fin_cases u <;> fin_cases v <;> rfl
  have hnn_iff : (∀ e : (⊤ : SimpleGraph (Fin 3)).edgeFinsetClassical, 0 ≤ w₀.ofLp e) ↔
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c := by
    constructor
    · intro h
      have h01 := h ⟨s(0, 1), ((⊤ : SimpleGraph (Fin 3)).mem_edgeFinsetClassical _).mpr (by decide)⟩
      have h02 := h ⟨s(0, 2), ((⊤ : SimpleGraph (Fin 3)).mem_edgeFinsetClassical _).mpr (by decide)⟩
      have h12 := h ⟨s(1, 2), ((⊤ : SimpleGraph (Fin 3)).mem_edgeFinsetClassical _).mpr (by decide)⟩
      simp only [w₀, ofLp_edgeVecOfWeightFn_apply, sym2Weight_mk_of_symm hsym,
        triangleParamWeightFn] at h01 h02 h12
      exact ⟨h01, h02, h12⟩
    · rintro ⟨ha, hb, hc⟩ ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
        simp only [w₀, ofLp_edgeVecOfWeightFn_apply, sym2Weight_mk_of_symm hsym]
        fin_cases u <;> fin_cases v <;> simp [triangleParamWeightFn, ha, hb, hc]
  rw [hnn_iff]
  refine ⟨fun ⟨⟨ha, hb, hc⟩, hd, _⟩ ↦ ⟨ha, hb, hc, ?_⟩,
    fun ⟨ha, hb, hc, heq⟩ ↦ ⟨⟨ha, hb, hc⟩, fun i hi1 hik ↦ ?_, fun i j hi1 hij hjk ↦ by omega⟩⟩
  · have h1 := hd 1 (by decide) (by decide)
    rw [htr] at h1; dsimp [triangleLam] at h1; linarith
  · have hi : i = 1 := by fin_cases i <;> simp at hi1 hik ⊢
    subst hi; rw [htr]; dsimp [triangleLam]; linarith

/-- **Reduced minor determinant on the $Q_2(x)$-sparsifier triangle**:
`det L'(a, b, 8 - 4a - b) = -4a^2 - b^2 - 4ab + 8a + 8b ≥ 0` on `0 ≤ a, 0 ≤ b, 0 ≤ 8 - 4a - b`,
vanishing on the triangle precisely at `(0, 0)`, `(0, 8)`, and `(2, 0)`. -/
theorem det_triangleParamLaplacian_reduced (a b : ℝ) :
    let d := ((triangleParamLaplacian a b (8 - 4 * a - b)).submatrix
      Fin.castSucc Fin.castSucc).det
    d = -4 * a ^ 2 - b ^ 2 - 4 * a * b + 8 * a + 8 * b ∧
    (0 ≤ a → 0 ≤ b → 0 ≤ 8 - 4 * a - b →
      0 ≤ d ∧ (d = 0 ↔ (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 8) ∨ (a = 2 ∧ b = 0))) := by
  intro d
  have hd : d = -4 * a ^ 2 - b ^ 2 - 4 * a * b + 8 * a + 8 * b := by
    simp only [d, Matrix.det_fin_two, Matrix.submatrix_apply, Fin.castSucc_zero, Fin.isValue,
      Fin.castSucc_one, triangleParamLaplacian]
    dsimp; ring
  have hkirch : d = a * b + (a + b) * (8 - 4 * a - b) := by rw [hd]; ring
  refine ⟨hd, fun ha hb hc ↦ ⟨by rw [hkirch]; positivity, ?_⟩⟩
  rw [hkirch]
  constructor
  · intro h0
    have hab0 : a * b = 0 := by nlinarith [mul_nonneg ha hb, mul_nonneg (add_nonneg ha hb) hc]
    have hac0 : (a + b) * (8 - 4 * a - b) = 0 := by linarith
    rcases mul_eq_zero.mp hab0 with rfl | rfl
    · simp only [zero_add] at hac0
      rcases mul_eq_zero.mp hac0 with rfl | hb8
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, by linarith⟩)
    · simp only [add_zero] at hac0
      rcases mul_eq_zero.mp hac0 with rfl | ha2
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨by linarith, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- **Boundary geometry of the $K_3$ triangle**: at the three corners `(0,0,8)`, `(0,8,0)`, and
`(2,0,0)` the Laplacian has rank `1` and a disconnected graph, while every point on the three open
sides gives a spanning-tree $Q_2(x)$-sparsifier. -/
theorem triangleParamLaplacian_corners_and_open_sides :
    (∀ a b c : ℝ,
      ((a = 0 ∧ b = 0 ∧ c = 8) ∨ (a = 0 ∧ b = 8 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 0)) →
        (triangleParamLaplacian a b c).rank = 1 ∧
          ¬(graphOfLaplacian (triangleParamLaplacian a b c)).Connected) ∧
    (∀ a b : ℝ,
      ((a = 0 ∧ 0 < b ∧ b < 8) ∨ (b = 0 ∧ 0 < a ∧ a < 2) ∨
        (8 - 4 * a - b = 0 ∧ 0 < a ∧ 0 < b)) →
        let L := triangleParamLaplacian a b (8 - 4 * a - b)
        (graphOfLaplacian L).IsTree ∧
          IsQkSparsifier (⊤ : SimpleGraph (Fin 3)) triangleExampleWeight trianglePhi 2
            (graphOfLaplacian L) (weightOfLaplacian L)) := by
  refine ⟨?_, ?_⟩
  · rintro a b c (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · have hvec : triangleParamLaplacian 0 0 8 = vecMulVec ![0, 8, -8] ![0, 1, -1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [triangleParamLaplacian, vecMulVec_apply]
      have hrle : (triangleParamLaplacian 0 0 8).rank ≤ 1 := by
        rw [hvec]; exact Matrix.rank_vecMulVec_le _ _
      have hrge : 1 ≤ (triangleParamLaplacian 0 0 8).rank :=
        one_le_rank_of_ne_zero (i := 1) (j := 1) (by norm_num [triangleParamLaplacian])
      refine ⟨by omega, fun hconn ↦ ?_⟩
      obtain ⟨p⟩ := hconn.preconnected 0 1
      cases p with
      | @cons _ w _ hadj _ => fin_cases w <;> simp [graphOfLaplacian_adj_iff,
          triangleParamLaplacian] at hadj
    · have hvec : triangleParamLaplacian 0 8 0 = vecMulVec ![8, 0, -8] ![1, 0, -1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [triangleParamLaplacian, vecMulVec_apply]
      have hrle : (triangleParamLaplacian 0 8 0).rank ≤ 1 := by
        rw [hvec]; exact Matrix.rank_vecMulVec_le _ _
      have hrge : 1 ≤ (triangleParamLaplacian 0 8 0).rank :=
        one_le_rank_of_ne_zero (i := 0) (j := 0) (by norm_num [triangleParamLaplacian])
      refine ⟨by omega, fun hconn ↦ ?_⟩
      obtain ⟨p⟩ := hconn.preconnected 1 0
      cases p with
      | @cons _ w _ hadj _ => fin_cases w <;> simp [graphOfLaplacian_adj_iff,
          triangleParamLaplacian] at hadj
    · have hvec : triangleParamLaplacian 2 0 0 = vecMulVec ![2, -2, 0] ![1, -1, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [triangleParamLaplacian, vecMulVec_apply]
      have hrle : (triangleParamLaplacian 2 0 0).rank ≤ 1 := by
        rw [hvec]; exact Matrix.rank_vecMulVec_le _ _
      have hrge : 1 ≤ (triangleParamLaplacian 2 0 0).rank :=
        one_le_rank_of_ne_zero (i := 0) (j := 0) (by norm_num [triangleParamLaplacian])
      refine ⟨by omega, fun hconn ↦ ?_⟩
      obtain ⟨p⟩ := hconn.preconnected 2 0
      cases p with
      | @cons _ w _ hadj _ => fin_cases w <;> simp [graphOfLaplacian_adj_iff,
          triangleParamLaplacian] at hadj
  · intro a b hside L
    have hbounds : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ 8 - 4 * a - b ∧
        ¬((a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 8) ∨ (a = 2 ∧ b = 0)) := by
      rcases hside with ⟨rfl, hb0, hb8⟩ | ⟨rfl, ha0, ha2⟩ | ⟨hc0, ha0, hb0⟩
      · exact ⟨le_rfl, hb0.le, by linarith, by rintro (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h2, _⟩) <;> linarith⟩
      · exact ⟨ha0.le, le_rfl, by linarith, by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;> linarith⟩
      · exact ⟨ha0.le, hb0.le, by linarith, by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩) <;> linarith⟩
    have hmem : L ∈ qkSparsifierLaplacianSet (⊤ : SimpleGraph (Fin 3))
        triangleExampleWeight trianglePhi 2 :=
      (triangleParamLaplacian_mem_qkSparsifierLaplacianSet_iff a b (8 - 4 * a - b)).mpr
        ⟨hbounds.1, hbounds.2.1, hbounds.2.2.1, by ring⟩
    obtain ⟨H, w', hQk, hLEq⟩ := hmem
    have hGH : graphOfLaplacian L = H := by
      rw [hLEq, hQk.isPosEdgeWeight.graphOfLaplacian_weightedLapMatrix]
    have hWH : weightOfLaplacian L = w' := by
      rw [hLEq, hQk.isPosEdgeWeight.weightOfLaplacian_weightedLapMatrix]
    let w₀ := edgeVecOfWeightFn (⊤ : SimpleGraph (Fin 3))
      (triangleParamWeightFn a b (8 - 4 * a - b))
    have hnn₀ : ∀ e : (⊤ : SimpleGraph (Fin 3)).edgeFinsetClassical, 0 ≤ w₀.ofLp e := by
      rintro ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
        rw [ofLp_edgeVecOfWeightFn_apply, sym2Weight_mk_of_symm (fun s t ↦ by
          fin_cases s <;> fin_cases t <;> rfl)]
        fin_cases u <;> fin_cases v <;>
          simp [triangleParamWeightFn, hbounds.1, hbounds.2.1, hbounds.2.2.1]
    have hLsym : symbolicLaplacian (⊤ : SimpleGraph (Fin 3)) w₀ = L :=
      symbolicLaplacian_edgeVec_triangleParam a b (8 - 4 * a - b)
    have hGw₀ : graphOfEdgeVec (⊤ : SimpleGraph (Fin 3)) w₀ = H := by
      have h1 := symbolicLaplacian_eq_weightedLapMatrix_graphOfEdgeVec hnn₀
      rw [hLsym, hLEq] at h1
      exact (eq_and_eq_of_weightedLapMatrix_eq hQk.isPosEdgeWeight
        (isPosEdgeWeight_weightFnOfEdgeVec_of_nonneg hnn₀) h1).1.symm
    have hdet_pos : 0 < (reducedSymbolicLaplacian (⊤ : SimpleGraph (Fin 3))
        (Fin.last 2) w₀).det := by
      rw [det_reducedSymbolicLaplacian_fin_last, hLsym]
      obtain ⟨_, hd_ge⟩ := det_triangleParamLaplacian_reduced a b
      have hge := hd_ge hbounds.1 hbounds.2.1 hbounds.2.2.1
      exact lt_of_le_of_ne hge.1 fun h0 ↦ hbounds.2.2.2 (hge.2.mp h0.symm)
    have hconn : (graphOfLaplacian L).Connected := by
      rw [hGH, ← hGw₀, connected_graphOfEdgeVec_iff_det_reducedSymbolicLaplacian_pos
        (Fin.last 2) hnn₀]
      exact hdet_pos
    have htree : (graphOfLaplacian L).IsTree := by
      classical
      rw [isTree_iff_connected_and_card]
      refine ⟨hconn, ?_⟩
      have hcard2 : 2 * (graphOfLaplacian L).edgeFinset.card = 4 := by
        rw [two_mul_card_edgeFinset]
        have hlt_iff : ∀ u v : Fin 3,
            (graphOfLaplacian L).Adj u v ↔
              ((u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0) ∧ 0 < a) ∨
              ((u = 0 ∧ v = 2 ∨ u = 2 ∧ v = 0) ∧ 0 < b) ∨
              ((u = 1 ∧ v = 2 ∨ u = 2 ∧ v = 1) ∧ 0 < 8 - 4 * a - b) := by
          intro u v; fin_cases u <;> fin_cases v <;>
            simp [graphOfLaplacian_adj_iff, L, triangleParamLaplacian]
        rcases hside with ⟨rfl, hb0, hb8⟩ | ⟨rfl, ha0, ha2⟩ | ⟨hc0, ha0, hb0⟩
        · have hc : 0 < 8 - b := by linarith
          have hf : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ (graphOfLaplacian L).Adj p.1 p.2) =
              {(0, 2), (2, 0), (1, 2), (2, 1)} := by
            ext ⟨u, v⟩; rw [Finset.mem_filter, hlt_iff]; fin_cases u <;> fin_cases v <;>
              simp [hb0, hc]
          rw [hf]; decide
        · have hc : 0 < 8 - 4 * a := by linarith
          have hf : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ (graphOfLaplacian L).Adj p.1 p.2) =
              {(0, 1), (1, 0), (1, 2), (2, 1)} := by
            ext ⟨u, v⟩; rw [Finset.mem_filter, hlt_iff]; fin_cases u <;> fin_cases v <;>
              simp [ha0, hc]
          rw [hf]; decide
        · have hf : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ (graphOfLaplacian L).Adj p.1 p.2) =
              {(0, 1), (1, 0), (0, 2), (2, 0)} := by
            ext ⟨u, v⟩; rw [Finset.mem_filter, hlt_iff]; fin_cases u <;> fin_cases v <;>
              simp [ha0, hb0, hc0]
          rw [hf]; decide
      have hedge : Nat.card (graphOfLaplacian L).edgeSet = 2 := by
        rw [Nat.card_eq_fintype_card, ← (graphOfLaplacian L).edgeFinset_card]; omega
      have hvert : Nat.card (Fin 3) = 3 := by simp
      omega
    exact ⟨htree, by rwa [hGH, hWH]⟩

/-- **Exact characterization of $\mathrm{Sp}_G(2)$ on the weighted triangle $K_3$**: the
$2$-isospectral Laplacians form the line segment indexed by `y ∈ [0, 8]` from `(0, 4, 4)` (`y = 8`)
to `(4 / 3, 4 / 3, 4 / 3)` (`y = 0`), passing through `(1, 2, 2)` at `y = 2`. -/
theorem isospectralLaplacianSet_triangleExample :
    isospectralLaplacianSet (⊤ : SimpleGraph (Fin 3)) triangleExampleWeight
      triangleLam trianglePhi 2 =
      {L | ∃ y ∈ Set.Icc (0 : ℝ) 8,
        L = triangleParamLaplacian ((8 - y) / 6) ((8 + 2 * y) / 6) ((8 + 2 * y) / 6)} := by
  rw [isospectralLaplacianSet_eq_pencilSet isLaplacianEigenbasis_triangleExample
    (by decide) (by decide)]
  have hF := isospectralFixedMatrix_two_eq isLaplacianEigenbasis_triangleExample (by decide)
  have hpencil : ∀ y : ℝ,
      isospectralPencilEval triangleLam trianglePhi 2 (by decide) (by decide) !![y] =
        triangleParamLaplacian ((8 - y) / 6) ((8 + 2 * y) / 6) ((8 + 2 * y) / 6) := fun y ↦ by
    ext s t; rw [isospectralPencilEval_apply, hF, highEigenMatrix_mul_mul_transpose_apply]
    rcases fin3_or s with rfl | rfl | rfl <;> rcases fin3_or t with rfl | rfl | rfl <;>
      simp [dotProduct, mulVec, triangleLam, trianglePhi, triangleParamLaplacian] <;>
      ring_nf <;> (rw [sq_inv_sqrt6]; ring)
  ext L; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨Y, hY_psd, rfl, hnonpos, _⟩
    have hY_eq : Y = !![Y 0 0] := by ext i j; fin_cases i; fin_cases j; rfl
    have hy0 : 0 ≤ Y 0 0 := by simpa [dotProduct, mulVec] using hY_psd.dotProduct_mulVec_nonneg ![1]
    have h01 := hnonpos 0 1 (by decide)
    rw [hY_eq, hpencil (Y 0 0)] at h01 ⊢
    simp [triangleParamLaplacian] at h01
    exact ⟨Y 0 0, ⟨hy0, by linarith⟩, rfl⟩
  · rintro ⟨y, ⟨hy0, hy8⟩, rfl⟩
    have hpsd : (!![y] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg
        (isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i; fin_cases j; rfl)) fun x ↦ ?_
      rw [star_trivial]; simp only [dotProduct, mulVec, Fin.sum_univ_one]
      dsimp; nlinarith [sq_nonneg (x 0)]
    refine ⟨!![y], hpsd, (hpencil y).symm, fun s t hadj ↦ ?_,
      fun _ _ hne hna ↦ False.elim (hna (by simp [hne]))⟩
    fin_cases s <;> fin_cases t <;> simp at hadj <;> simp [triangleParamLaplacian] <;> linarith

/-- Edge weights `(1, 1, 3)` on `(⊤ : SimpleGraph (Fin 3))` belonging to
$P_G^{Q(x)}(2) \setminus \mathrm{Sp}_G(2)$. -/
def triangleAltWeight : Fin 3 → Fin 3 → ℝ := triangleParamWeightFn 1 1 3

/-- Ordered Laplacian eigenvalues `![0, 3, 7]` of `(⊤, triangleAltWeight)`. -/
def triangleAltLam : Fin 3 → ℝ := ![0, 3, 7]

/-- Orthonormal eigenbasis of `(⊤, triangleAltWeight)` with eigenvalues `0, 3, 7`. -/
noncomputable def triangleAltPhi : Fin 3 → Fin 3 → ℝ
  | 0 => fun _ ↦ 1 / Real.sqrt 3
  | 1 => (1 / Real.sqrt 6) • ![2, -1, -1]
  | 2 => (1 / Real.sqrt 2) • ![0, -1, 1]

/-- `triangleAltWeight` is a positive edge-weight function on `(⊤ : SimpleGraph (Fin 3))`. -/
theorem isPosEdgeWeight_triangleAltWeight :
    IsPosEdgeWeight (⊤ : SimpleGraph (Fin 3)) triangleAltWeight := by
  refine ⟨fun u v ↦ by fin_cases u <;> fin_cases v <;> rfl,
    fun u v h ↦ by
      fin_cases u <;> fin_cases v <;> simp at h <;>
        norm_num [triangleAltWeight, triangleParamWeightFn],
    fun u v h ↦ by
      fin_cases u <;> fin_cases v <;> simp at h <;>
        norm_num [triangleAltWeight, triangleParamWeightFn]⟩

private lemma weightedLapMatrix_triangleAlt :
    (⊤ : SimpleGraph (Fin 3)).weightedLapMatrix triangleAltWeight =
      triangleParamLaplacian 1 1 3 := by
  ext i j; by_cases hij : i = j
  · subst hij; fin_cases i <;>
      norm_num [weightedLapMatrix_apply_same, Fin.sum_univ_three, triangleAltWeight,
        triangleParamWeightFn, triangleParamLaplacian]
  · fin_cases i <;> fin_cases j <;> simp at hij <;>
      norm_num [weightedLapMatrix_apply_of_ne, hij, triangleAltWeight, triangleParamWeightFn,
        triangleParamLaplacian]

/-- `(triangleAltLam, triangleAltPhi)` is an ordered Laplacian eigenbasis of
`(⊤, triangleAltWeight)`. -/
theorem isLaplacianEigenbasis_triangleAlt :
    IsLaplacianEigenbasis (⊤ : SimpleGraph (Fin 3)) triangleAltWeight
      triangleAltLam triangleAltPhi := by
  refine ⟨⟨by simp, fun i j ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩,
    fun _ ↦ ⟨rfl, by ext v; simp [triangleAltPhi]⟩⟩
  · by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      fin_cases i <;>
        (simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul, one_div,
          inv_sqrt2, inv_sqrt3, inv_sqrt6, triangleAltPhi]; ring_nf) <;>
        norm_num [sq_sqrt2, sq_sqrt3]
    · simp only [hij, ↓reduceIte]
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        (simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul, one_div,
          inv_sqrt2, inv_sqrt3, inv_sqrt6, triangleAltPhi]; ring)
  · rw [weightedLapMatrix_triangleAlt]; ext v
    rcases fin3_or i with rfl | rfl | rfl <;> rcases fin3_or v with rfl | rfl | rfl <;>
      simp [mulVec, dotProduct, Fin.sum_univ_three, triangleParamLaplacian,
        triangleAltLam, triangleAltPhi, inv_sqrt2, inv_sqrt3, inv_sqrt6] <;> ring
  · fin_cases i <;> fin_cases j <;> simp [triangleAltLam] at hij ⊢; norm_num

/-- `(⊤, triangleAltWeight)` at `(1, 1, 3)` is a `$Q_2(x)$-sparsifier` of
`(⊤, triangleExampleWeight)`. -/
theorem isQkSparsifier_triangleAlt :
    IsQkSparsifier (⊤ : SimpleGraph (Fin 3)) triangleExampleWeight trianglePhi 2
      (⊤ : SimpleGraph (Fin 3)) triangleAltWeight := by
  rw [← weightedLapMatrix_mem_qkSparsifierLaplacianSet_iff isPosEdgeWeight_triangleAltWeight,
    weightedLapMatrix_triangleAlt, triangleParamLaplacian_mem_qkSparsifierLaplacianSet_iff]
  norm_num

/-- `(⊤, triangleAltWeight)` at `(1, 1, 3)` is not $2$-isospectral to
`(⊤, triangleExampleWeight)`. -/
theorem not_isKIsospectralSubgraph_triangleAlt :
    ¬IsKIsospectralSubgraph (⊤ : SimpleGraph (Fin 3)) triangleExampleWeight
      triangleLam trianglePhi 2 (⊤ : SimpleGraph (Fin 3)) triangleAltWeight := by
  intro hIso
  have hmem := (weightedLapMatrix_mem_isospectralLaplacianSet_iff
    isPosEdgeWeight_triangleAltWeight).mpr hIso
  rw [weightedLapMatrix_triangleAlt, isospectralLaplacianSet_triangleExample] at hmem
  rcases hmem with ⟨y, _, hEq⟩
  have h02 := congrFun (congrFun hEq 0) 2
  have h12 := congrFun (congrFun hEq 1) 2
  simp [triangleParamLaplacian] at h02 h12
  linarith

/-- On `x = ![α + β, α - β, α] ∈ lowEigenSpan trianglePhi 2`, both quadratic forms evaluate to
`8 * β ^ 2` (`4 * (φ₂ᵀ x)^2 + 6 * (φ₃ᵀ x)^2 = 8 * β ^ 2 = 3 * (ψ₂ᵀ x)^2 + 7 * (ψ₃ᵀ x)^2`). -/
theorem weightedQuadForm_triangleExample_and_alt_eq_eight_sq (α β : ℝ) :
    ![α + β, α - β, α] ∈ lowEigenSpan trianglePhi 2 ∧
    weightedQuadForm (⊤ : SimpleGraph (Fin 3)) triangleExampleWeight ![α + β, α - β, α] =
      8 * β ^ 2 ∧
    weightedQuadForm (⊤ : SimpleGraph (Fin 3)) triangleAltWeight ![α + β, α - β, α] =
      8 * β ^ 2 := by
  have hmem : ![α + β, α - β, α] ∈ lowEigenSpan trianglePhi 2 := by
    have hexp : (![α + β, α - β, α] : Fin 3 → ℝ) =
        (Real.sqrt 3 * α) • trianglePhi 0 + (Real.sqrt 2 * β) • trianglePhi 1 := by
      ext v; rcases fin3_or v with rfl | rfl | rfl
      · dsimp [trianglePhi]; simp only [one_div, inv_sqrt2, inv_sqrt3]
        ring_nf; rw [sq_sqrt2, sq_sqrt3]; linarith
      · dsimp [trianglePhi]; simp only [one_div, inv_sqrt2, inv_sqrt3]
        ring_nf; rw [sq_sqrt2, sq_sqrt3]; linarith
      · dsimp [trianglePhi]; simp only [one_div, inv_sqrt3]
        ring_nf; rw [sq_sqrt3]; linarith
    rw [hexp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (phi_mem_lowEigenSpan trianglePhi (i := 0) (by decide)))
      (Submodule.smul_mem _ _ (phi_mem_lowEigenSpan trianglePhi (i := 1) (by decide)))
  refine ⟨hmem, ?_, ?_⟩
  · rw [weightedQuadForm_def, weightedLapMatrix_triangleExample]
    simp [dotProduct, mulVec, Fin.sum_univ_three, triangleParamLaplacian]; ring
  · rw [weightedQuadForm_def, weightedLapMatrix_triangleAlt]
    simp [dotProduct, mulVec, Fin.sum_univ_three, triangleParamLaplacian]; ring

end WeightedTriangleExample

end Papers.arxiv_2306_06204
