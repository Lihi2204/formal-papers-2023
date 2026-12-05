/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Normalized Laplacian
   eigenvalues of hypergraphs", arXiv:2303.13145, https://arxiv.org/abs/2303.13145. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.Hypergraph.Metric
public import PaperLib.Combinatorics.Hypergraph.SpectralTensor

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Foundational Definitions for Normalized Laplacian Eigenvalues of Hypergraphs

Core definitions, definitional unfolding lemmas, and basic `@[simp]` evaluation rules for the
normalized Laplacian of finite hypergraphs (`arXiv:2303.13145v3`, Sections 1–2 and 4).

## Main declarations

- **Standing assumptions, co-degrees, volumes, cuts, and Cheeger constant**:
  `Papers.arxiv_2303_13145.Hypergraph.HasCardGeTwoEdges`,
  `Papers.arxiv_2303_13145.Hypergraph.NoIsolated`, `Papers.arxiv_2303_13145.Hypergraph.coEdges`,
  `Papers.arxiv_2303_13145.Hypergraph.coEdgeFinset`,
  `Papers.arxiv_2303_13145.Hypergraph.coDegree`, `Papers.arxiv_2303_13145.Hypergraph.volume`,
  `Papers.arxiv_2303_13145.Hypergraph.cutMul`,
  `Papers.arxiv_2303_13145.Hypergraph.boundaryCard`,
  `Papers.arxiv_2303_13145.Hypergraph.cheegerFinsets`,
  `Papers.arxiv_2303_13145.Hypergraph.cheegerConst`.
- **Banerjee adjacency, Laplacian, normalized Laplacian, and isolated-vertex weight**:
  `Papers.arxiv_2303_13145.Hypergraph.banerjeeAdjMatrix`,
  `Papers.arxiv_2303_13145.Hypergraph.banerjeeBMatrix`,
  `Papers.arxiv_2303_13145.Hypergraph.degMatrix`,
  `Papers.arxiv_2303_13145.Hypergraph.sqrtDegMatrix`,
  `Papers.arxiv_2303_13145.Hypergraph.invSqrtDegMatrix`,
  `Papers.arxiv_2303_13145.Hypergraph.lapMatrix`,
  `Papers.arxiv_2303_13145.Hypergraph.normLapMatrix`,
  `Papers.arxiv_2303_13145.Hypergraph.modWeight`,
  `Papers.arxiv_2303_13145.Hypergraph.modSqrtMatrix`,
  `Papers.arxiv_2303_13145.Hypergraph.modInvSqrtMatrix`,
  `Papers.arxiv_2303_13145.Hypergraph.sqrtDegVec`,
  `Papers.arxiv_2303_13145.Hypergraph.modWeightSqrtVec`.
- **Eigenvalue indexing and Rayleigh functionals**:
  `Papers.arxiv_2303_13145.Hypergraph.normLapEig₀`,
  `Papers.arxiv_2303_13145.Hypergraph.normLapEig₀_def`,
  `Papers.arxiv_2303_13145.Hypergraph.normLapEig₁`,
  `Papers.arxiv_2303_13145.Hypergraph.normLapEig₁_def`,
  `Papers.arxiv_2303_13145.Hypergraph.normLapEig₁_eq`,
  `Papers.arxiv_2303_13145.Hypergraph.normLapEigInt`,
  `Papers.arxiv_2303_13145.Hypergraph.rayleighNum`,
  `Papers.arxiv_2303_13145.Hypergraph.rayleighDen`,
  `Papers.arxiv_2303_13145.Hypergraph.rayleighH`,
  `Papers.arxiv_2303_13145.Hypergraph.modRayleighDen`,
  `Papers.arxiv_2303_13145.Hypergraph.modRayleighH`.
-/

@[expose] public section

namespace Papers.arxiv_2303_13145

open scoped Matrix
open Finset _root_.Hypergraph

namespace Hypergraph

/-! ### 1. Standing Conditions, Co-Degrees, Volumes, Cuts, and Cheeger Constant -/

section BasicDefs

variable {V : Type*}

/-- A hypergraph has edges of size at least `2` if every hyperedge `e ∈ E(H)` is finite and has
natural cardinality at least `2`. -/
def HasCardGeTwoEdges (H : Hypergraph V) : Prop :=
  ∀ e ∈ E(H), e.Finite ∧ 2 ≤ e.ncard

/-- Definitional unfolding of `Hypergraph.HasCardGeTwoEdges`. -/
lemma hasCardGeTwoEdges_def (H : Hypergraph V) :
    HasCardGeTwoEdges H ↔ ∀ e ∈ E(H), e.Finite ∧ 2 ≤ e.ncard := Iff.rfl

/-- A hypergraph has no isolated vertices if no vertex in `V(H)` is isolated in `H`. -/
def NoIsolated (H : Hypergraph V) : Prop :=
  ∀ v ∈ V(H), ¬ H.IsIsolated v

/-- Definitional unfolding of `Hypergraph.NoIsolated`. -/
lemma noIsolated_def (H : Hypergraph V) :
    NoIsolated H ↔ ∀ v ∈ V(H), ¬ H.IsIsolated v := Iff.rfl

/-- The set of hyperedges of `H` containing both `u` and `v`. -/
def coEdges (H : Hypergraph V) (u v : V) : Set (Set V) :=
  {e ∈ E(H) | u ∈ e ∧ v ∈ e}

/-- Definitional unfolding of `Hypergraph.coEdges`. -/
lemma coEdges_def (H : Hypergraph V) (u v : V) :
    coEdges H u v = {e ∈ E(H) | u ∈ e ∧ v ∈ e} := rfl

@[simp, grind =]
theorem mem_coEdges_iff {H : Hypergraph V} {u v : V} {e : Set V} :
    e ∈ coEdges H u v ↔ e ∈ E(H) ∧ u ∈ e ∧ v ∈ e := Iff.rfl

/-- The co-degree of vertices `u` and `v` in `H`, i.e., the number of hyperedges containing
both. -/
noncomputable def coDegree (H : Hypergraph V) (u v : V) : ℕ :=
  (coEdges H u v).ncard

/-- Definitional unfolding of `Hypergraph.coDegree`. -/
lemma coDegree_def (H : Hypergraph V) (u v : V) :
    coDegree H u v = (coEdges H u v).ncard := rfl

@[simp]
theorem coDegree_self (H : Hypergraph V) (u : V) : coDegree H u u = H.degree u := by
  rw [coDegree_def, degree_def]
  congr 1; ext e; simp

/-- The volume `vol(S) = ∑ v ∈ S, d_H(v)` of a vertex subset `S : Finset V`. -/
noncomputable def volume (H : Hypergraph V) (S : Finset V) : ℕ :=
  ∑ v ∈ S, H.degree v

/-- Definitional unfolding of `Hypergraph.volume`. -/
lemma volume_def (H : Hypergraph V) (S : Finset V) : volume H S = ∑ v ∈ S, H.degree v := rfl

@[simp]
theorem volume_empty (H : Hypergraph V) : volume H ∅ = 0 := by simp [volume_def]

@[simp]
theorem volume_singleton (H : Hypergraph V) (u : V) : volume H {u} = H.degree u := by
  simp [volume_def]

end BasicDefs

section FintypeBasicDefs

variable {V : Type*} [Fintype V]

/-- The finset of hyperedges of `H` containing both `u` and `v`. -/
noncomputable def coEdgeFinset (H : Hypergraph V) (u v : V) : Finset (Finset V) := by
  classical exact H.edgeFinset.filter fun e ↦ u ∈ e ∧ v ∈ e

/-- Definitional unfolding of `Hypergraph.coEdgeFinset`. -/
lemma coEdgeFinset_def (H : Hypergraph V) (u v : V) :
    coEdgeFinset H u v = by classical exact H.edgeFinset.filter fun e ↦ u ∈ e ∧ v ∈ e := rfl

@[simp, grind =]
theorem mem_coEdgeFinset {H : Hypergraph V} {u v : V} {e : Finset V} :
    e ∈ coEdgeFinset H u v ↔ (e : Set V) ∈ E(H) ∧ u ∈ e ∧ v ∈ e := by
  classical simp [coEdgeFinset_def]

/-- The multiset edge count `m(X, Y) = ∑ e ∈ E(H), ∑ u ∈ e ∩ X, |e ∩ Y \ {u}|` between `X` and
`Y`. -/
noncomputable def cutMul (H : Hypergraph V) (X Y : Finset V) : ℕ := by
  classical exact ∑ e ∈ H.edgeFinset, ∑ u ∈ e.filter (· ∈ X), #(e.filter fun v ↦ v ∈ Y ∧ v ≠ u)

/-- Definitional unfolding of `Hypergraph.cutMul`. -/
lemma cutMul_def (H : Hypergraph V) (X Y : Finset V) :
    cutMul H X Y =
      by classical exact ∑ e ∈ H.edgeFinset, ∑ u ∈ e.filter (· ∈ X),
        #(e.filter fun v ↦ v ∈ Y ∧ v ≠ u) := rfl

@[simp]
theorem cutMul_empty_left (H : Hypergraph V) (Y : Finset V) : cutMul H ∅ Y = 0 := by
  classical simp [cutMul_def]

@[simp]
theorem cutMul_empty_right (H : Hypergraph V) (X : Finset V) : cutMul H X ∅ = 0 := by
  classical simp [cutMul_def]

/-- The edge boundary cardinality `|∂S| = ∑ e ∈ E(H), |e ∩ S| * |e ∩ Sᶜ|`. -/
noncomputable def boundaryCard (H : Hypergraph V) (S : Finset V) : ℕ := by
  classical exact ∑ e ∈ H.edgeFinset, #(e.filter (· ∈ S)) * #(e.filter (· ∈ Sᶜ))

/-- Definitional unfolding of `Hypergraph.boundaryCard`. -/
lemma boundaryCard_def (H : Hypergraph V) (S : Finset V) :
    boundaryCard H S =
      by classical exact ∑ e ∈ H.edgeFinset, #(e.filter (· ∈ S)) * #(e.filter (· ∈ Sᶜ)) := rfl

/-- The admissible Cheeger cut subsets `∅ ≠ S ⊂ univ` with `vol(S) ≤ vol(Sᶜ)`. -/
noncomputable def cheegerFinsets (H : Hypergraph V) : Finset (Finset V) := by
  classical exact Finset.univ.filter fun S ↦ S.Nonempty ∧ S ≠ Finset.univ ∧ volume H S ≤ volume H Sᶜ

/-- Definitional unfolding of `Hypergraph.cheegerFinsets`. -/
lemma cheegerFinsets_def (H : Hypergraph V) :
    cheegerFinsets H =
      by classical exact Finset.univ.filter fun S ↦
        S.Nonempty ∧ S ≠ Finset.univ ∧ volume H S ≤ volume H Sᶜ := rfl

@[simp, grind =]
theorem mem_cheegerFinsets_iff [DecidableEq V] {H : Hypergraph V} {S : Finset V} :
    S ∈ cheegerFinsets H ↔ S.Nonempty ∧ S ≠ Finset.univ ∧ volume H S ≤ volume H Sᶜ := by
  classical
  simp only [cheegerFinsets_def, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by convert h3⟩

/-- The Cheeger constant (isoperimetric number) `h(H)` of `H`. -/
noncomputable def cheegerConst (H : Hypergraph V) : ℝ :=
  sInf ((fun S : Finset V ↦ (boundaryCard H S : ℝ) / (volume H S : ℝ)) ''
    (cheegerFinsets H : Set (Finset V)))

/-- Definitional unfolding of `Hypergraph.cheegerConst`. -/
lemma cheegerConst_def (H : Hypergraph V) :
    cheegerConst H =
      sInf ((fun S : Finset V ↦ (boundaryCard H S : ℝ) / (volume H S : ℝ)) ''
        (cheegerFinsets H : Set (Finset V))) := rfl

end FintypeBasicDefs

/-! ### 2. Matrices, Weights, and Eigenvalue Indexing Definitions -/

section WeightAndBDefs

variable {V : Type*}

/-- Feng–Li adjacency matrix `B(H)` with off-diagonal entry `e_H(u, v)` and `0` diagonal. -/
noncomputable def banerjeeBMatrix (H : Hypergraph V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ by classical exact if u = v then 0 else (coDegree H u v : ℝ)

/-- Definitional unfolding of `Hypergraph.banerjeeBMatrix`. -/
lemma banerjeeBMatrix_def (H : Hypergraph V) :
    banerjeeBMatrix H =
      Matrix.of fun u v ↦ by classical exact if u = v then 0 else (coDegree H u v : ℝ) := rfl

@[simp, grind =]
theorem banerjeeBMatrix_apply_self (H : Hypergraph V) (u : V) :
    banerjeeBMatrix H u u = 0 := by
  classical simp [banerjeeBMatrix_def]

@[simp, grind =]
theorem banerjeeBMatrix_apply_of_ne (H : Hypergraph V) {u v : V} (hne : u ≠ v) :
    banerjeeBMatrix H u v = (coDegree H u v : ℝ) := by
  classical
  rw [banerjeeBMatrix_def, Matrix.of_apply]
  exact ite_eq_right hne

/-- The vector `D(H)^{1/2} 1_n = (√d_H(v))_v`. -/
noncomputable def sqrtDegVec (H : Hypergraph V) : V → ℝ :=
  fun v ↦ Real.sqrt (H.degree v)

/-- Definitional unfolding of `Hypergraph.sqrtDegVec`. -/
lemma sqrtDegVec_def (H : Hypergraph V) (v : V) :
    sqrtDegVec H v = Real.sqrt (H.degree v) := rfl

/-- Weight function `m(u) = 1` if `u` is isolated and `m(u) = d_H(u)` otherwise. -/
noncomputable def modWeight (H : Hypergraph V) (u : V) : ℕ :=
  if H.degree u = 0 then 1 else H.degree u

/-- Definitional unfolding of `Hypergraph.modWeight`. -/
lemma modWeight_def (H : Hypergraph V) (u : V) :
    modWeight H u = if H.degree u = 0 then 1 else H.degree u := rfl

/-- Vector `√m` with entries `√(modWeight H u)`. -/
noncomputable def modWeightSqrtVec (H : Hypergraph V) : V → ℝ :=
  fun u ↦ Real.sqrt (modWeight H u)

/-- Definitional unfolding of `Hypergraph.modWeightSqrtVec`. -/
lemma modWeightSqrtVec_def (H : Hypergraph V) (u : V) :
    modWeightSqrtVec H u = Real.sqrt (modWeight H u) := rfl

end WeightAndBDefs

section DiagonalMatrixDefs

variable {V : Type*} [DecidableEq V]

/-- The degree diagonal matrix `D(H)` of a hypergraph `H`. -/
noncomputable def degMatrix (H : Hypergraph V) : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ (H.degree v : ℝ)

/-- Definitional unfolding of `Hypergraph.degMatrix`. -/
lemma degMatrix_def (H : Hypergraph V) :
    degMatrix H = Matrix.diagonal fun v ↦ (H.degree v : ℝ) := rfl

/-- The square-root degree diagonal matrix `D(H)^{1/2}`. -/
noncomputable def sqrtDegMatrix (H : Hypergraph V) : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ Real.sqrt (H.degree v)

/-- Definitional unfolding of `Hypergraph.sqrtDegMatrix`. -/
lemma sqrtDegMatrix_def (H : Hypergraph V) :
    sqrtDegMatrix H = Matrix.diagonal fun v ↦ Real.sqrt (H.degree v) := rfl

/-- The Moore–Penrose inverse square-root degree matrix `D(H)^{-1/2}` (`0⁻¹ = 0` when
`d_H(v) = 0`). -/
noncomputable def invSqrtDegMatrix (H : Hypergraph V) : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ (Real.sqrt (H.degree v))⁻¹

/-- Definitional unfolding of `Hypergraph.invSqrtDegMatrix`. -/
lemma invSqrtDegMatrix_def (H : Hypergraph V) :
    invSqrtDegMatrix H = Matrix.diagonal fun v ↦ (Real.sqrt (H.degree v))⁻¹ := rfl

/-- The invertible diagonal matrix `M^{1/2}` with diagonal `√m(u)`. -/
noncomputable def modSqrtMatrix (H : Hypergraph V) : Matrix V V ℝ :=
  Matrix.diagonal fun u ↦ Real.sqrt (modWeight H u)

/-- Definitional unfolding of `Hypergraph.modSqrtMatrix`. -/
lemma modSqrtMatrix_def (H : Hypergraph V) :
    modSqrtMatrix H = Matrix.diagonal fun u ↦ Real.sqrt (modWeight H u) := rfl

/-- The inverse diagonal matrix `M^{-1/2}` with diagonal `(√m(u))⁻¹`. -/
noncomputable def modInvSqrtMatrix (H : Hypergraph V) : Matrix V V ℝ :=
  Matrix.diagonal fun u ↦ (Real.sqrt (modWeight H u))⁻¹

/-- Definitional unfolding of `Hypergraph.modInvSqrtMatrix`. -/
lemma modInvSqrtMatrix_def (H : Hypergraph V) :
    modInvSqrtMatrix H = Matrix.diagonal fun u ↦ (Real.sqrt (modWeight H u))⁻¹ := rfl

end DiagonalMatrixDefs

section BanerjeeAdjDefs

variable {V : Type*} [Fintype V]

/-- Banerjee's adjacency matrix `A(H)` of a finite hypergraph `H`. -/
noncomputable def banerjeeAdjMatrix (H : Hypergraph V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ by
    classical exact
      if u = v then 0
      else ∑ e ∈ H.incEdgeFinset u, if v ∈ e then ((#e : ℝ) - 1)⁻¹ else 0

/-- Definitional unfolding of `Hypergraph.banerjeeAdjMatrix`. -/
lemma banerjeeAdjMatrix_def (H : Hypergraph V) :
    banerjeeAdjMatrix H =
      Matrix.of fun u v ↦ by
        classical exact
          if u = v then 0
          else ∑ e ∈ H.incEdgeFinset u, if v ∈ e then ((#e : ℝ) - 1)⁻¹ else 0 := rfl

@[simp, grind =]
theorem banerjeeAdjMatrix_apply_self (H : Hypergraph V) (u : V) :
    banerjeeAdjMatrix H u u = 0 := by
  classical simp [banerjeeAdjMatrix_def]

/-- Formula for off-diagonal entries of `A(H)` over `coEdgeFinset H u v`. -/
theorem banerjeeAdjMatrix_apply_of_ne (H : Hypergraph V) {u v : V} (hne : u ≠ v) :
    banerjeeAdjMatrix H u v = ∑ e ∈ coEdgeFinset H u v, ((#e : ℝ) - 1)⁻¹ := by
  classical
  rw [banerjeeAdjMatrix_def, Matrix.of_apply, ite_eq_right hne, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e; simp [mem_coEdgeFinset, mem_incEdgeFinset, and_assoc]

/-- Banerjee's adjacency matrix `A(H)` is symmetric. -/
theorem isSymm_banerjeeAdjMatrix (H : Hypergraph V) : (banerjeeAdjMatrix H).IsSymm := by
  classical
  ext u v
  rw [Matrix.transpose_apply]
  by_cases huv : u = v
  · subst huv; rfl
  · rw [banerjeeAdjMatrix_apply_of_ne H (Ne.symm huv), banerjeeAdjMatrix_apply_of_ne H huv]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext e; simp [mem_coEdgeFinset, and_comm]

end BanerjeeAdjDefs

section SpectralMatrixDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The combinatorial Laplacian matrix `L(H) = D(H) - A(H)`. -/
noncomputable def lapMatrix (H : Hypergraph V) : Matrix V V ℝ :=
  degMatrix H - banerjeeAdjMatrix H

/-- Definitional unfolding of `Hypergraph.lapMatrix`. -/
lemma lapMatrix_def (H : Hypergraph V) :
    lapMatrix H = degMatrix H - banerjeeAdjMatrix H := rfl

/-- The Laplacian matrix `L(H)` is symmetric. -/
theorem isSymm_lapMatrix (H : Hypergraph V) : (lapMatrix H).IsSymm := by
  rw [lapMatrix_def, degMatrix_def]
  exact (Matrix.isSymm_diagonal _).sub (isSymm_banerjeeAdjMatrix H)

/-- The normalized Laplacian matrix `ℒ(H) = D(H)^{-1/2} L(H) D(H)^{-1/2}`. -/
noncomputable def normLapMatrix (H : Hypergraph V) : Matrix V V ℝ :=
  invSqrtDegMatrix H * lapMatrix H * invSqrtDegMatrix H

/-- Definitional unfolding of `Hypergraph.normLapMatrix`. -/
lemma normLapMatrix_def (H : Hypergraph V) :
    normLapMatrix H = invSqrtDegMatrix H * lapMatrix H * invSqrtDegMatrix H := rfl

/-- The normalized Laplacian matrix `ℒ(H)` is symmetric. -/
theorem isSymm_normLapMatrix (H : Hypergraph V) : (normLapMatrix H).IsSymm := by
  rw [normLapMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    invSqrtDegMatrix_def, (Matrix.isSymm_diagonal _).eq, (isSymm_lapMatrix H).eq,
    Matrix.mul_assoc]

/-- The normalized Laplacian matrix `ℒ(H)` is Hermitian. -/
theorem isHermitian_normLapMatrix (H : Hypergraph V) : (normLapMatrix H).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, isSymm_normLapMatrix H]

@[simp, grind =]
theorem normLapMatrix_apply_self (H : Hypergraph V) (u : V) :
    normLapMatrix H u u = if H.degree u = 0 then 0 else 1 := by
  rw [normLapMatrix_def, invSqrtDegMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [lapMatrix_def, Matrix.sub_apply, degMatrix_def, Matrix.diagonal_apply_eq,
    banerjeeAdjMatrix_apply_self, sub_zero]
  by_cases hdeg : H.degree u = 0
  · simp [hdeg]
  · have hpos : (0 : ℝ) < H.degree u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg)
    have hne : Real.sqrt (H.degree u) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [ite_eq_right hdeg]
    field_simp [hne]
    rw [Real.sq_sqrt hpos.le]

@[simp, grind =]
theorem normLapMatrix_apply_of_ne (H : Hypergraph V) {u v : V} (hne : u ≠ v) :
    normLapMatrix H u v =
      -(banerjeeAdjMatrix H u v) / Real.sqrt ((H.degree u : ℝ) * H.degree v) := by
  rw [normLapMatrix_def, invSqrtDegMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    lapMatrix_def, Matrix.sub_apply, degMatrix_def, Matrix.diagonal_apply_ne _ hne, zero_sub,
    Real.sqrt_mul (Nat.cast_nonneg _), div_eq_mul_inv, mul_inv]
  ring

/-- `0`-based decreasing eigenvalues `λ₀(H) ≥ ... ≥ λ_{n-1}(H)` of `ℒ(H)`. -/
noncomputable def normLapEig₀ (H : Hypergraph V) (i : Fin (Fintype.card V)) : ℝ :=
  (isHermitian_normLapMatrix H).eigenvalues₀ i

/-- Definitional unfolding of `Hypergraph.normLapEig₀`. -/
lemma normLapEig₀_def (H : Hypergraph V) (i : Fin (Fintype.card V)) :
    normLapEig₀ H i = (isHermitian_normLapMatrix H).eigenvalues₀ i := rfl

/-- `1`-based normalized Laplacian eigenvalues `λ₁(H) ≥ ... ≥ λ_n(H)` (`0` outside `[1, n]`). -/
noncomputable def normLapEig₁ (H : Hypergraph V) (i : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ Fintype.card V then normLapEig₀ H ⟨i - 1, by omega⟩ else 0

/-- Definitional unfolding of `Hypergraph.normLapEig₁`. -/
lemma normLapEig₁_def (H : Hypergraph V) (i : ℕ) :
    normLapEig₁ H i =
      if h : 1 ≤ i ∧ i ≤ Fintype.card V then normLapEig₀ H ⟨i - 1, by omega⟩ else 0 := rfl

/-- In-range evaluation of `normLapEig₁`. -/
theorem normLapEig₁_eq (H : Hypergraph V) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ Fintype.card V) :
    normLapEig₁ H i = normLapEig₀ H ⟨i - 1, by omega⟩ := by
  rw [normLapEig₁_def, dite_eq_left ⟨hi1, hin⟩]

/-- Extended integer-indexed normalized Laplacian eigenvalues (`k / (k - 1)` below `1`, `0` above
`n`). -/
noncomputable def normLapEigInt (H : Hypergraph V) (k : ℕ) (j : ℤ) : ℝ :=
  if j < 1 then (k : ℝ) / ((k : ℝ) - 1)
  else if (Fintype.card V : ℤ) < j then 0
  else normLapEig₁ H j.toNat

/-- Definitional unfolding of `Hypergraph.normLapEigInt`. -/
lemma normLapEigInt_def (H : Hypergraph V) (k : ℕ) (j : ℤ) :
    normLapEigInt H k j =
      if j < 1 then (k : ℝ) / ((k : ℝ) - 1)
      else if (Fintype.card V : ℤ) < j then 0
      else normLapEig₁ H j.toNat := rfl

@[simp]
theorem normLapEigInt_of_lt_one (H : Hypergraph V) (k : ℕ) {j : ℤ} (hj : j < 1) :
    normLapEigInt H k j = (k : ℝ) / ((k : ℝ) - 1) := by
  rw [normLapEigInt_def, ite_eq_left hj]

@[simp]
theorem normLapEigInt_of_card_lt (H : Hypergraph V) (k : ℕ) {j : ℤ}
    (hj1 : 1 ≤ j) (hj2 : (Fintype.card V : ℤ) < j) :
    normLapEigInt H k j = 0 := by
  rw [normLapEigInt_def, ite_eq_right (not_lt.mpr hj1), ite_eq_left hj2]

@[simp]
theorem normLapEigInt_of_nat (H : Hypergraph V) (k : ℕ) {i : ℕ} (hi1 : 1 ≤ i)
    (hin : i ≤ Fintype.card V) : normLapEigInt H k (i : ℤ) = normLapEig₁ H i := by
  rw [normLapEigInt_def, ite_eq_right (by omega), ite_eq_right (by omega), Int.toNat_natCast]

end SpectralMatrixDefs

/-! ### 3. Rayleigh Quotient Functional Definitions -/

section RayleighDefs

variable {V : Type*} [Fintype V]

/-- The unweighted hypergraph Rayleigh numerator
`∑ e ∈ E(H), (|e| - 1)⁻¹ * (2⁻¹ * ∑ u ∈ e, ∑ v ∈ e, (y u - y v) ^ 2)`. -/
noncomputable def rayleighNum (H : Hypergraph V) (y : V → ℝ) : ℝ :=
  ∑ e ∈ H.edgeFinset, ((#e : ℝ) - 1)⁻¹ * (2⁻¹ * ∑ u ∈ e, ∑ v ∈ e, (y u - y v) ^ 2)

/-- Definitional unfolding of `Hypergraph.rayleighNum`. -/
lemma rayleighNum_def (H : Hypergraph V) (y : V → ℝ) :
    rayleighNum H y =
      ∑ e ∈ H.edgeFinset, ((#e : ℝ) - 1)⁻¹ * (2⁻¹ * ∑ u ∈ e, ∑ v ∈ e, (y u - y v) ^ 2) := rfl

/-- Rayleigh denominator `∑ u, d_H(u) * y_u ^ 2`. -/
noncomputable def rayleighDen (H : Hypergraph V) (y : V → ℝ) : ℝ :=
  ∑ u : V, (H.degree u : ℝ) * y u ^ 2

/-- Definitional unfolding of `Hypergraph.rayleighDen`. -/
lemma rayleighDen_def (H : Hypergraph V) (y : V → ℝ) :
    rayleighDen H y = ∑ u : V, (H.degree u : ℝ) * y u ^ 2 := rfl

/-- Standard Rayleigh quotient `R_H(y) = rayleighNum H y / rayleighDen H y`. -/
noncomputable def rayleighH (H : Hypergraph V) (y : V → ℝ) : ℝ :=
  rayleighNum H y / rayleighDen H y

/-- Definitional unfolding of `Hypergraph.rayleighH`. -/
lemma rayleighH_def (H : Hypergraph V) (y : V → ℝ) :
    rayleighH H y = rayleighNum H y / rayleighDen H y := rfl

/-- Modified Rayleigh denominator `∑ u, m(u) * y_u ^ 2` accounting for isolated vertices. -/
noncomputable def modRayleighDen (H : Hypergraph V) (y : V → ℝ) : ℝ :=
  ∑ u : V, (modWeight H u : ℝ) * y u ^ 2

/-- Definitional unfolding of `Hypergraph.modRayleighDen`. -/
lemma modRayleighDen_def (H : Hypergraph V) (y : V → ℝ) :
    modRayleighDen H y = ∑ u : V, (modWeight H u : ℝ) * y u ^ 2 := rfl

/-- Modified Rayleigh functional `M_H(y) = rayleighNum H y / modRayleighDen H y`. -/
noncomputable def modRayleighH (H : Hypergraph V) (y : V → ℝ) : ℝ :=
  rayleighNum H y / modRayleighDen H y

/-- Definitional unfolding of `Hypergraph.modRayleighH`. -/
lemma modRayleighH_def (H : Hypergraph V) (y : V → ℝ) :
    modRayleighH H y = rayleighNum H y / modRayleighDen H y := rfl

end RayleighDefs

end Hypergraph

end Papers.arxiv_2303_13145
