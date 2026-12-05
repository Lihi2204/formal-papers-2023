module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shazia'Ayn Babul, Renaud Lambiotte, "SHEEP:
   Signed Hamiltonian Eigenvector Embedding for Proximity", arXiv:2302.07129 (v1),
   https://arxiv.org/abs/2302.07129. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07129.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spring/Anti-Spring Signed Graph Hamiltonian and Spherical Constraint

This module formalizes Section III of Babul and Lambiotte (`arXiv:2302.07129v1`), connecting the
spring/anti-spring signed graph Hamiltonian to the opposing and repelling Laplacians and proving
global minimization over the sphere `x ⬝ᵥ x = R` by the ground-state eigenvector.

## Main declarations

* **Laplacian quadratic forms and positive semidefiniteness**:
  `sum_opposing_quad_eq_two_mul_dotProduct_opposingLaplacian`,
  `dotProduct_opposingLaplacian_nonneg`, `posSemidef_opposingLaplacian`, and
  `sum_repelling_quad_eq_two_mul_dotProduct_repellingLaplacian`.
* **1D and `k`-dimensional spring/anti-spring Hamiltonians**:
  `springHamiltonian_one_eq_two_mul_dotProduct`, `normSpringHamiltonian_one_eq_dotProduct`,
  `springHamiltonian_eq_sum_coords`, and `normSpringHamiltonian_eq_sum_coords`.
* **Zero-mode and indefiniteness of the repelling Laplacian**:
  `groundStateEnergy_le_zero`, `exists_neg_dotProduct_repellingLaplacian_of_negEdge`,
  `exists_neg_dotProduct_repellingLaplacian_fin_two`, `exists_indefinite_repellingLaplacian`,
  and `exists_not_posSemidef_repellingLaplacian`.
* **Spectral diagonalization and spherical constraint minimization**:
  `dotProduct_repellingLaplacian_eq_sum_eigenvaluesInc`,
  `groundStateEnergy_mul_le_dotProduct_repellingLaplacian`,
  `exists_eigenvector_spherical_attainment`, and `exists_eigenvector_unit_sphere_attainment`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.07129v1`), Section III:
* Section III.A, Eq. (2): `springHamiltonian_eq_sum_coords`, `normSpringHamiltonian_eq_sum_coords`.
* Section III.B, Eqs. (3)–(6): `sum_opposing_quad_eq_two_mul_dotProduct_opposingLaplacian`,
  `posSemidef_opposingLaplacian`, `sum_repelling_quad_eq_two_mul_dotProduct_repellingLaplacian`,
  `springHamiltonian_one_eq_two_mul_dotProduct`, `normSpringHamiltonian_one_eq_dotProduct`,
  `groundStateEnergy_le_zero`, `exists_neg_dotProduct_repellingLaplacian_of_negEdge`,
  `exists_indefinite_repellingLaplacian`.
* Section III.C, Eqs. (7)–(9): `dotProduct_repellingLaplacian_eq_sum_eigenvaluesInc`,
  `groundStateEnergy_mul_le_dotProduct_repellingLaplacian`,
  `exists_eigenvector_spherical_attainment`, `exists_eigenvector_unit_sphere_attainment`.

## Formalization Notes

None; the factor of `2` in `sum_opposing_quad_eq_two_mul_dotProduct_opposingLaplacian`,
`sum_repelling_quad_eq_two_mul_dotProduct_repellingLaplacian`, and
`springHamiltonian_one_eq_two_mul_dotProduct` reflects the ordered-pair double sum convention
(`README.md#formalization-notes`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2302_07129

/-! ### 1. Quadratic Forms of the Opposing and Repelling Laplacians -/

section LaplacianQuadraticForms

variable {V : Type*} [Fintype V]

private lemma sum_symm_mul_sq_left (M : Matrix V V ℝ) (x : V → ℝ) :
    ∑ i : V, ∑ j : V, M i j * x i ^ 2 = ∑ i : V, (∑ j : V, M i j) * x i ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul]

private lemma sum_symm_mul_sq_right {M : Matrix V V ℝ} (hM : M.IsSymm) (x : V → ℝ) :
    ∑ i : V, ∑ j : V, M i j * x j ^ 2 = ∑ i : V, (∑ j : V, M i j) * x i ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact hM.apply j i

private lemma sum_posAdj_sub_sq (G : SimpleGraph.LoopedSignedGraph V) (x : V → ℝ) :
    ∑ i : V, ∑ j : V, posAdjMatrix G i j * (x i - x j) ^ 2 =
      2 * ∑ i : V, posDegree G i * x i ^ 2 -
        2 * ∑ i : V, ∑ j : V, posAdjMatrix G i j * x i * x j := by
  have h1 : ∀ i j : V, posAdjMatrix G i j * (x i - x j) ^ 2 =
      posAdjMatrix G i j * x i ^ 2 + posAdjMatrix G i j * x j ^ 2 -
        2 * (posAdjMatrix G i j * x i * x j) := fun i j ↦ by ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_symm_mul_sq_left, sum_symm_mul_sq_right (isSymm_posAdjMatrix G)]
  simp only [posDegree_def]
  ring

private lemma sum_negAdj_add_sq (G : SimpleGraph.LoopedSignedGraph V) (x : V → ℝ) :
    ∑ i : V, ∑ j : V, negAdjMatrix G i j * (x i + x j) ^ 2 =
      -2 * ∑ i : V, negDegree G i * x i ^ 2 +
        2 * ∑ i : V, ∑ j : V, negAdjMatrix G i j * x i * x j := by
  have h1 : ∀ i j : V, negAdjMatrix G i j * (x i + x j) ^ 2 =
      negAdjMatrix G i j * x i ^ 2 + negAdjMatrix G i j * x j ^ 2 +
        2 * (negAdjMatrix G i j * x i * x j) := fun i j ↦ by ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_symm_mul_sq_left, sum_symm_mul_sq_right (isSymm_negAdjMatrix G)]
  simp only [negDegree_def, neg_mul, Finset.sum_neg_distrib]
  ring

private lemma sum_negAdj_sub_sq (G : SimpleGraph.LoopedSignedGraph V) (x : V → ℝ) :
    ∑ i : V, ∑ j : V, negAdjMatrix G i j * (x i - x j) ^ 2 =
      -2 * ∑ i : V, negDegree G i * x i ^ 2 -
        2 * ∑ i : V, ∑ j : V, negAdjMatrix G i j * x i * x j := by
  have h1 : ∀ i j : V, negAdjMatrix G i j * (x i - x j) ^ 2 =
      negAdjMatrix G i j * x i ^ 2 + negAdjMatrix G i j * x j ^ 2 -
        2 * (negAdjMatrix G i j * x i * x j) := fun i j ↦ by ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_symm_mul_sq_left, sum_symm_mul_sq_right (isSymm_negAdjMatrix G)]
  simp only [negDegree_def, neg_mul, Finset.sum_neg_distrib]
  ring

variable [DecidableEq V]

private lemma dotProduct_opposingLaplacian_expand
    (G : SimpleGraph.LoopedSignedGraph V) (x : V → ℝ) :
    x ⬝ᵥ (opposingLaplacian G *ᵥ x) =
      ∑ i : V, posDegree G i * x i ^ 2 -
        ∑ i : V, ∑ j : V, posAdjMatrix G i j * x i * x j +
        ∑ i : V, negDegree G i * x i ^ 2 -
        ∑ i : V, ∑ j : V, negAdjMatrix G i j * x i * x j := by
  have hrow : ∀ i : V,
      x i * (opposingLaplacian G *ᵥ x) i =
        posDegree G i * x i ^ 2 - ∑ j : V, posAdjMatrix G i j * x i * x j +
          negDegree G i * x i ^ 2 - ∑ j : V, negAdjMatrix G i j * x i * x j := by
    intro i
    simp only [Matrix.mulVec, dotProduct, opposingLaplacian_def, Matrix.sub_apply,
      Matrix.add_apply, posDegreeMatrix_apply, negDegreeMatrix_apply, sub_mul, add_mul,
      ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    simp only [mul_sub, mul_add, Finset.mul_sum]
    have hpos : ∑ j : V, x i * (posAdjMatrix G i j * x j) =
        ∑ j : V, posAdjMatrix G i j * x i * x j :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    have hneg : ∑ j : V, x i * (negAdjMatrix G i j * x j) =
        ∑ j : V, negAdjMatrix G i j * x i * x j :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpos, hneg]
    ring
  simp only [dotProduct]
  simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]

private lemma dotProduct_repellingLaplacian_expand
    (G : SimpleGraph.LoopedSignedGraph V) (x : V → ℝ) :
    x ⬝ᵥ (repellingLaplacian G *ᵥ x) =
      ∑ i : V, posDegree G i * x i ^ 2 -
        ∑ i : V, ∑ j : V, posAdjMatrix G i j * x i * x j -
        ∑ i : V, negDegree G i * x i ^ 2 -
        ∑ i : V, ∑ j : V, negAdjMatrix G i j * x i * x j := by
  have hrow : ∀ i : V,
      x i * (repellingLaplacian G *ᵥ x) i =
        posDegree G i * x i ^ 2 - ∑ j : V, posAdjMatrix G i j * x i * x j -
          negDegree G i * x i ^ 2 - ∑ j : V, negAdjMatrix G i j * x i * x j := by
    intro i
    simp only [Matrix.mulVec, dotProduct, repellingLaplacian_def, Matrix.sub_apply,
      posDegreeMatrix_apply, negDegreeMatrix_apply, sub_mul, ite_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [mul_sub, Finset.mul_sum]
    have hpos : ∑ j : V, x i * (posAdjMatrix G i j * x j) =
        ∑ j : V, posAdjMatrix G i j * x i * x j :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    have hneg : ∑ j : V, x i * (negAdjMatrix G i j * x j) =
        ∑ j : V, negAdjMatrix G i j * x i * x j :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpos, hneg]
    ring
  simp only [dotProduct]
  simp_rw [hrow, Finset.sum_sub_distrib]

/-- Quadratic form identity for the opposing Laplacian (Eq. 5, under ordered-pair summation):
`∑_{i,j} A⁺_{ij} (x_i - x_j)² - ∑_{i,j} A⁻_{ij} (x_i + x_j)² = 2 xᵀ L_o x`. -/
theorem sum_opposing_quad_eq_two_mul_dotProduct_opposingLaplacian
    (G : SimpleGraph.LoopedSignedGraph V) (x : V → ℝ) :
    ∑ i : V, ∑ j : V, posAdjMatrix G i j * (x i - x j) ^ 2 -
      ∑ i : V, ∑ j : V, negAdjMatrix G i j * (x i + x j) ^ 2 =
    2 * (x ⬝ᵥ (opposingLaplacian G *ᵥ x)) := by
  rw [sum_posAdj_sub_sq, sum_negAdj_add_sq, dotProduct_opposingLaplacian_expand]
  ring

/-- The quadratic form `xᵀ L_o x` of the opposing Laplacian is everywhere nonnegative. -/
theorem dotProduct_opposingLaplacian_nonneg
    (G : SimpleGraph.LoopedSignedGraph V) (x : V → ℝ) :
    0 ≤ x ⬝ᵥ (opposingLaplacian G *ᵥ x) := by
  have h2 : 0 ≤ 2 * (x ⬝ᵥ (opposingLaplacian G *ᵥ x)) := by
    rw [← sum_opposing_quad_eq_two_mul_dotProduct_opposingLaplacian, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    refine add_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
      (Finset.sum_nonneg fun i _ ↦ ?_)
    · exact mul_nonneg (posAdjMatrix_nonneg G i j) (sq_nonneg _)
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      rw [← neg_mul]
      exact mul_nonneg (neg_negAdjMatrix_nonneg G i j) (sq_nonneg _)
  linarith

/-- The opposing Laplacian `L_o` is positive semidefinite (Section III.B). -/
theorem posSemidef_opposingLaplacian (G : SimpleGraph.LoopedSignedGraph V) :
    (opposingLaplacian G).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_opposingLaplacian G, fun x ↦ ?_⟩
  rw [star_trivial]
  exact dotProduct_opposingLaplacian_nonneg G x

/-- Quadratic form identity for the repelling Laplacian (Eq. 6, under ordered-pair summation):
`∑_{i,j} A⁺_{ij} (x_i - x_j)² + ∑_{i,j} A⁻_{ij} (x_i - x_j)² = 2 xᵀ L_r x`. -/
theorem sum_repelling_quad_eq_two_mul_dotProduct_repellingLaplacian
    (G : SimpleGraph.LoopedSignedGraph V) (x : V → ℝ) :
    ∑ i : V, ∑ j : V, posAdjMatrix G i j * (x i - x j) ^ 2 +
      ∑ i : V, ∑ j : V, negAdjMatrix G i j * (x i - x j) ^ 2 =
    2 * (x ⬝ᵥ (repellingLaplacian G *ᵥ x)) := by
  rw [sum_posAdj_sub_sq, sum_negAdj_sub_sq, dotProduct_repellingLaplacian_expand]
  ring

end LaplacianQuadraticForms

/-! ### 2. Spring/Anti-Spring Hamiltonian in 1D and `k`D -/

section HamiltonianSpectralBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For one-dimensional node positions `x : V → ℝ`, the spring/anti-spring Hamiltonian equals
`2 xᵀ L_r x` (Eqs. 2 and 6). -/
theorem springHamiltonian_one_eq_two_mul_dotProduct
    (G : SimpleGraph.LoopedSignedGraph V) (x : V → ℝ) :
    springHamiltonian G (fun i ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x i) =
      2 * (x ⬝ᵥ (repellingLaplacian G *ᵥ x)) := by
  rw [springHamiltonian_def, ← sum_repelling_quad_eq_two_mul_dotProduct_repellingLaplacian]
  have hnorm : ∀ i j : V,
      ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ x i) - (WithLp.toLp 2 fun _ : Fin 1 ↦ x j)‖ ^ 2 =
        (x i - x j) ^ 2 := fun i j ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]

/-- For one-dimensional node positions `x : V → ℝ`, the ordered-pair-normalized Hamiltonian equals
`xᵀ L_r x`. -/
theorem normSpringHamiltonian_one_eq_dotProduct
    (G : SimpleGraph.LoopedSignedGraph V) (x : V → ℝ) :
    normSpringHamiltonian G (fun i ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x i) =
      x ⬝ᵥ (repellingLaplacian G *ᵥ x) := by
  rw [normSpringHamiltonian_def, springHamiltonian_one_eq_two_mul_dotProduct]
  ring

/-- For `k`-dimensional node positions `x : V → EuclideanSpace ℝ (Fin k)`, the spring/anti-spring
Hamiltonian decomposes coordinatewise as `2 ∑_r (x^{(r)})ᵀ L_r x^{(r)}`. -/
theorem springHamiltonian_eq_sum_coords
    (G : SimpleGraph.LoopedSignedGraph V) {k : ℕ} (x : V → EuclideanSpace ℝ (Fin k)) :
    springHamiltonian G x =
      2 * ∑ r : Fin k,
        ((fun i ↦ (x i).ofLp r) ⬝ᵥ (repellingLaplacian G *ᵥ fun i ↦ (x i).ofLp r)) := by
  rw [springHamiltonian_def]
  have hnorm : ∀ i j : V, ‖x i - x j‖ ^ 2 = ∑ r : Fin k, ((x i).ofLp r - (x j).ofLp r) ^ 2 :=
    fun i j ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
  have hswap : ∀ M : Matrix V V ℝ,
      ∑ i : V, ∑ j : V, M i j * ∑ r : Fin k, ((x i).ofLp r - (x j).ofLp r) ^ 2 =
        ∑ r : Fin k, ∑ i : V, ∑ j : V, M i j * ((x i).ofLp r - (x j).ofLp r) ^ 2 := by
    intro M
    have hinner : ∀ i : V,
        ∑ j : V, M i j * ∑ r : Fin k, ((x i).ofLp r - (x j).ofLp r) ^ 2 =
          ∑ r : Fin k, ∑ j : V, M i j * ((x i).ofLp r - (x j).ofLp r) ^ 2 := by
      intro i
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [hinner]
    exact Finset.sum_comm
  simp_rw [hnorm]
  rw [hswap (posAdjMatrix G), hswap (negAdjMatrix G), ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact sum_repelling_quad_eq_two_mul_dotProduct_repellingLaplacian G (fun i ↦ (x i).ofLp r)

/-- Coordinatewise decomposition of the ordered-pair-normalized `k`-dimensional Hamiltonian:
`H_norm(x) = ∑_r (x^{(r)})ᵀ L_r x^{(r)}`. -/
theorem normSpringHamiltonian_eq_sum_coords
    (G : SimpleGraph.LoopedSignedGraph V) {k : ℕ} (x : V → EuclideanSpace ℝ (Fin k)) :
    normSpringHamiltonian G x =
      ∑ r : Fin k,
        ((fun i ↦ (x i).ofLp r) ⬝ᵥ (repellingLaplacian G *ᵥ fun i ↦ (x i).ofLp r)) := by
  rw [normSpringHamiltonian_def, springHamiltonian_eq_sum_coords]
  ring

end HamiltonianSpectralBridge

/-! ### 3. Zero-Mode and Indefiniteness of the Repelling Laplacian -/

section RepellingIndefiniteness

private lemma ne_of_isLoopless_of_matrixWeight_eq_neg_one {V : Type*}
    {G : SimpleGraph.LoopedSignedGraph V} (hloop : IsLoopless G)
    {i j : V} (hij : G.matrixWeight i j = -1) : i ≠ j := by
  rintro rfl
  have hii : G.matrixWeight i i = 0 := hloop i
  omega

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Because `L_r *ᵥ 1 = 0` (`repellingLaplacian_mulVec_one`), `0` is an eigenvalue of `L_r` and
the ground state energy satisfies `E⁰(G) ≤ 0` on every nonempty signed graph (Section III.B). -/
theorem groundStateEnergy_le_zero (G : SimpleGraph.LoopedSignedGraph V) [Nonempty V] :
    groundStateEnergy G ≤ 0 := by
  have hne : (1 : V → ℝ) ≠ 0 := by
    intro h
    obtain ⟨v⟩ := ‹Nonempty V›
    have hv := congrFun h v
    simp at hv
  have hray : Matrix.rayleighQuotient (repellingLaplacian G) (1 : V → ℝ) = 0 := by
    rw [Matrix.rayleighQuotient_def, repellingLaplacian_mulVec_one, dotProduct_zero, zero_div]
  calc groundStateEnergy G
      ≤ Matrix.rayleighQuotient (repellingLaplacian G) (1 : V → ℝ) :=
        (isHermitian_repellingLaplacian G).eigenvaluesInc_zero_le_rayleighQuotient hne
    _ = 0 := hray

private lemma neg_quad_bound_of_negEdge
    {G : SimpleGraph.LoopedSignedGraph V} {i j : V} (hne : i ≠ j)
    (hij : G.matrixWeight i j = -1) :
    ∑ a : V, ∑ b : V,
        negAdjMatrix G a b * ((Pi.single i (1 : ℝ) - Pi.single j 1 : V → ℝ) a -
          (Pi.single i (1 : ℝ) - Pi.single j 1 : V → ℝ) b) ^ 2 ≤ -8 := by
  set x : V → ℝ := Pi.single i (1 : ℝ) - Pi.single j 1
  have hnonpos : ∀ a b : V, negAdjMatrix G a b * (x a - x b) ^ 2 ≤ 0 := fun a b ↦
    mul_nonpos_of_nonpos_of_nonneg (by linarith [neg_negAdjMatrix_nonneg G a b]) (sq_nonneg _)
  have hji : G.matrixWeight j i = -1 := by rw [G.matrixWeight_symm, hij]
  have hxij : x i - x j = 2 := by simp [x, hne, hne.symm]; ring
  have hxji : x j - x i = -2 := by simp [x, hne, hne.symm]; ring
  have hneg_ij : negAdjMatrix G i j = -1 := by
    simp [negAdjMatrix_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply, hij]
  have hneg_ji : negAdjMatrix G j i = -1 := by
    simp [negAdjMatrix_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply, hji]
  have hrow_i : ∑ b : V, negAdjMatrix G i b * (x i - x b) ^ 2 ≤
      negAdjMatrix G i j * (x i - x j) ^ 2 := by
    have hle := Finset.single_le_sum
      (f := fun b : V ↦ -(negAdjMatrix G i b * (x i - x b) ^ 2))
      (fun b _ ↦ neg_nonneg.mpr (hnonpos i b)) (Finset.mem_univ j)
    rw [Finset.sum_neg_distrib] at hle
    linarith
  have hrow_j : ∑ b : V, negAdjMatrix G j b * (x j - x b) ^ 2 ≤
      negAdjMatrix G j i * (x j - x i) ^ 2 := by
    have hle := Finset.single_le_sum
      (f := fun b : V ↦ -(negAdjMatrix G j b * (x j - x b) ^ 2))
      (fun b _ ↦ neg_nonneg.mpr (hnonpos j b)) (Finset.mem_univ i)
    rw [Finset.sum_neg_distrib] at hle
    linarith
  have htwo : ∑ a : V, ∑ b : V, negAdjMatrix G a b * (x a - x b) ^ 2 ≤
      (∑ b : V, negAdjMatrix G i b * (x i - x b) ^ 2) +
        (∑ b : V, negAdjMatrix G j b * (x j - x b) ^ 2) := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonpos
      (f := fun a : V ↦ ∑ b : V, negAdjMatrix G a b * (x a - x b) ^ 2)
      (Finset.subset_univ ({i, j} : Finset V))
      (fun a _ _ ↦ Finset.sum_nonpos fun b _ ↦ hnonpos a b)
    rwa [Finset.sum_pair hne] at hsub
  rw [hneg_ij, hxij, show (-1 : ℝ) * 2 ^ 2 = -4 by norm_num] at hrow_i
  rw [hneg_ji, hxji, show (-1 : ℝ) * (-2) ^ 2 = -4 by norm_num] at hrow_j
  linarith

private lemma pos_quad_bound_of_negEdge
    {G : SimpleGraph.LoopedSignedGraph V} {i j : V} (hne : i ≠ j)
    (hij : G.matrixWeight i j = -1) :
    ∑ a : V, ∑ b : V,
        posAdjMatrix G a b * ((Pi.single i (1 : ℝ) - Pi.single j 1 : V → ℝ) a -
          (Pi.single i (1 : ℝ) - Pi.single j 1 : V → ℝ) b) ^ 2 ≤
      2 * (posDegree G i + posDegree G j) := by
  set x : V → ℝ := Pi.single i (1 : ℝ) - Pi.single j 1
  have hji : G.matrixWeight j i = -1 := by rw [G.matrixWeight_symm, hij]
  have hpos_ij : posAdjMatrix G i j = 0 := by
    simp [posAdjMatrix_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply, hij]
  have hpos_ji : posAdjMatrix G j i = 0 := by
    simp [posAdjMatrix_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply, hji]
  have hpt : ∀ a b : V,
      posAdjMatrix G a b * (x a - x b) ^ 2 ≤
        posAdjMatrix G a b *
          ((if a = i ∨ a = j then (1 : ℝ) else 0) + (if b = i ∨ b = j then 1 else 0)) := by
    intro a b
    by_cases hab1 : a = i ∧ b = j
    · rcases hab1 with ⟨hai, hbj⟩
      rw [hai, hbj, hpos_ij]
      simp
    by_cases hab2 : a = j ∧ b = i
    · rcases hab2 with ⟨haj, hbi⟩
      rw [haj, hbi, hpos_ji]
      simp
    refine mul_le_mul_of_nonneg_left ?_ (posAdjMatrix_nonneg G a b)
    by_cases hai : a = i
    · have hbj : b ≠ j := fun h ↦ hab1 ⟨hai, h⟩
      by_cases hbi : b = i
      · rw [hai, hbi]; simp
      · rw [hai]; simp [x, hne, hbi, hbj]
    by_cases haj : a = j
    · have hbi : b ≠ i := fun h ↦ hab2 ⟨haj, h⟩
      by_cases hbj : b = j
      · rw [haj, hbj]; simp
      · rw [haj]; simp [x, hne.symm, hbi, hbj]
    by_cases hbi : b = i
    · rw [hbi]; simp [x, hai, haj, hne]
    by_cases hbj : b = j
    · rw [hbj]; simp [x, hai, haj, hne.symm]
    simp [x, hai, haj, hbi, hbj]
  have hsum_left :
      ∑ a : V, ∑ b : V, posAdjMatrix G a b * (if a = i ∨ a = j then (1 : ℝ) else 0) =
        posDegree G i + posDegree G j := by
    have hrow : ∀ a : V,
        ∑ b : V, posAdjMatrix G a b * (if a = i ∨ a = j then (1 : ℝ) else 0) =
          if a = i ∨ a = j then posDegree G a else 0 := fun a ↦ by
      rw [← Finset.sum_mul, ← posDegree_def]
      split_ifs <;> ring
    simp_rw [hrow, Finset.sum_ite]
    have hfilt : (Finset.univ.filter fun a : V ↦ a = i ∨ a = j) = {i, j} := by
      ext a; simp
    rw [hfilt, Finset.sum_pair hne, Finset.sum_const_zero, add_zero]
  have hsum_right :
      ∑ a : V, ∑ b : V, posAdjMatrix G a b * (if b = i ∨ b = j then (1 : ℝ) else 0) =
        posDegree G i + posDegree G j := by
    rw [Finset.sum_comm]
    have hsym : ∀ b a : V, posAdjMatrix G a b = posAdjMatrix G b a :=
      fun b a ↦ (isSymm_posAdjMatrix G).apply b a
    simp_rw [hsym]
    exact hsum_left
  calc ∑ a : V, ∑ b : V, posAdjMatrix G a b * (x a - x b) ^ 2
      ≤ ∑ a : V, ∑ b : V, posAdjMatrix G a b *
          ((if a = i ∨ a = j then (1 : ℝ) else 0) + (if b = i ∨ b = j then 1 else 0)) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hpt a b
    _ = (∑ a : V, ∑ b : V, posAdjMatrix G a b * (if a = i ∨ a = j then (1 : ℝ) else 0)) +
          (∑ a : V, ∑ b : V, posAdjMatrix G a b * (if b = i ∨ b = j then (1 : ℝ) else 0)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
    _ = 2 * (posDegree G i + posDegree G j) := by
        rw [hsum_left, hsum_right]; ring

/-- If a loopless signed graph has a negative edge `(i, j)` whose endpoints have combined positive
degree `deg⁺_i + deg⁺_j < 4`, then `x = e_i - e_j` achieves `xᵀ L_r x < 0`. -/
theorem exists_neg_dotProduct_repellingLaplacian_of_negEdge
    {G : SimpleGraph.LoopedSignedGraph V} (hloop : IsLoopless G)
    {i j : V} (hij : G.matrixWeight i j = -1)
    (hdeg : posDegree G i + posDegree G j < 4) :
    ∃ x : V → ℝ, x ⬝ᵥ (repellingLaplacian G *ᵥ x) < 0 := by
  have hne : i ≠ j := ne_of_isLoopless_of_matrixWeight_eq_neg_one hloop hij
  refine ⟨Pi.single i (1 : ℝ) - Pi.single j 1, ?_⟩
  have h2 := sum_repelling_quad_eq_two_mul_dotProduct_repellingLaplacian G
    (Pi.single i (1 : ℝ) - Pi.single j 1)
  have hpos := pos_quad_bound_of_negEdge hne hij
  have hneg := neg_quad_bound_of_negEdge hne hij
  linarith

/-- On a 2-vertex loopless signed graph with a negative edge between `0` and `1`, the repelling
Laplacian takes a strictly negative quadratic form value. -/
theorem exists_neg_dotProduct_repellingLaplacian_fin_two
    {G : SimpleGraph.LoopedSignedGraph (Fin 2)} (hloop : IsLoopless G)
    (h01 : G.matrixWeight 0 1 = -1) :
    ∃ x : Fin 2 → ℝ, x ⬝ᵥ (repellingLaplacian G *ᵥ x) < 0 := by
  have h10 : G.matrixWeight 1 0 = -1 := by rw [G.matrixWeight_symm, h01]
  have h00 : G.matrixWeight 0 0 = 0 := hloop 0
  have h11 : G.matrixWeight 1 1 = 0 := hloop 1
  have hd0 : posDegree G 0 = 0 := by
    simp [posDegree_def, Fin.sum_univ_two, posAdjMatrix_apply,
      SimpleGraph.LoopedSignedGraph.interactionMatrix_apply, h00, h01]
  have hd1 : posDegree G 1 = 0 := by
    simp [posDegree_def, Fin.sum_univ_two, posAdjMatrix_apply,
      SimpleGraph.LoopedSignedGraph.interactionMatrix_apply, h10, h11]
  exact exists_neg_dotProduct_repellingLaplacian_of_negEdge hloop h01 (by linarith)

private def signedPathThreeMat : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -1
    else 0

private def signedPathThree : SimpleGraph.LoopedSignedGraph (Fin 3) :=
  SimpleGraph.LoopedSignedGraph.ofMatrix
    signedPathThreeMat
    (by decide)
    (by intro i j; fin_cases i <;> fin_cases j <;> decide)

private lemma signedPathThree_isLoopless : IsLoopless signedPathThree := by
  intro v
  fin_cases v <;>
    simp [SimpleGraph.LoopedSignedGraph.loopWeight_def,
      ← SimpleGraph.LoopedSignedGraph.interactionMatrix_apply, signedPathThree, signedPathThreeMat]

/-- Indefiniteness witness (Section III.B): on the 3-vertex signed path `0 --(+)-- 1 --(-)-- 2`,
the repelling Laplacian assumes both strictly positive and strictly negative quadratic form
values. -/
theorem exists_indefinite_repellingLaplacian :
    ∃ (G : SimpleGraph.LoopedSignedGraph (Fin 3)) (xPos xNeg : Fin 3 → ℝ),
      IsLoopless G ∧
      0 < xPos ⬝ᵥ (repellingLaplacian G *ᵥ xPos) ∧
      xNeg ⬝ᵥ (repellingLaplacian G *ᵥ xNeg) < 0 := by
  refine ⟨signedPathThree, ![1, 0, 0], ![0, 0, 1], signedPathThree_isLoopless, ?_, ?_⟩
  · have h2 := sum_repelling_quad_eq_two_mul_dotProduct_repellingLaplacian
      signedPathThree (![1, 0, 0])
    have hsum :
        ∑ i : Fin 3, ∑ j : Fin 3,
            posAdjMatrix signedPathThree i j * ((![1, 0, 0] : Fin 3 → ℝ) i - ![1, 0, 0] j) ^ 2 +
          ∑ i : Fin 3, ∑ j : Fin 3,
            negAdjMatrix signedPathThree i j * ((![1, 0, 0] : Fin 3 → ℝ) i - ![1, 0, 0] j) ^ 2 =
        2 := by
      simp only [Fin.sum_univ_three, posAdjMatrix_apply, negAdjMatrix_apply, signedPathThree,
        signedPathThreeMat, SimpleGraph.LoopedSignedGraph.interactionMatrix_ofMatrix,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    linarith
  · have h2 := sum_repelling_quad_eq_two_mul_dotProduct_repellingLaplacian
      signedPathThree (![0, 0, 1])
    have hsum :
        ∑ i : Fin 3, ∑ j : Fin 3,
            posAdjMatrix signedPathThree i j * ((![0, 0, 1] : Fin 3 → ℝ) i - ![0, 0, 1] j) ^ 2 +
          ∑ i : Fin 3, ∑ j : Fin 3,
            negAdjMatrix signedPathThree i j * ((![0, 0, 1] : Fin 3 → ℝ) i - ![0, 0, 1] j) ^ 2 =
        -2 := by
      simp only [Fin.sum_univ_three, posAdjMatrix_apply, negAdjMatrix_apply, signedPathThree,
        signedPathThreeMat, SimpleGraph.LoopedSignedGraph.interactionMatrix_ofMatrix,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    linarith

/-- The repelling Laplacian is in general indefinite: there exists a loopless signed graph `G`
such that neither `L_r(G)` nor `-L_r(G)` is positive semidefinite. -/
theorem exists_not_posSemidef_repellingLaplacian :
    ∃ G : SimpleGraph.LoopedSignedGraph (Fin 3),
      IsLoopless G ∧
      ¬ (repellingLaplacian G).PosSemidef ∧
      ¬ (-repellingLaplacian G).PosSemidef := by
  obtain ⟨G, xPos, xNeg, hloop, hpos, hneg⟩ := exists_indefinite_repellingLaplacian
  refine ⟨G, hloop, ?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    rintro ⟨_, hpsd⟩
    have hx := hpsd xNeg
    rw [star_trivial] at hx
    linarith
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    rintro ⟨_, hpsd⟩
    have hx := hpsd xPos
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at hx
    linarith

end RepellingIndefiniteness

/-! ### 4. Spectral Diagonalization and Spherical Constraint Minimization -/

section SphericalConstraint

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Orthogonal spectral expansion of the repelling Laplacian quadratic form in the ascending
eigenbasis `ascEigenbasis G` (Eq. 9). -/
theorem dotProduct_repellingLaplacian_eq_sum_eigenvaluesInc
    (G : SimpleGraph.LoopedSignedGraph V) (x : V → ℝ) :
    x ⬝ᵥ (repellingLaplacian G *ᵥ x) =
      ∑ r : Fin (Fintype.card V),
        (isHermitian_repellingLaplacian G).eigenvaluesInc r *
          ((ascEigenbasis G).repr (WithLp.toLp 2 x) r) ^ 2 := by
  set b := ascEigenbasis G
  set xe : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hlin : (repellingLaplacian G).toEuclideanLin xe =
      ∑ r : Fin (Fintype.card V),
        ((isHermitian_repellingLaplacian G).eigenvaluesInc r * b.repr xe r) • b r := by
    calc (repellingLaplacian G).toEuclideanLin xe
        = (repellingLaplacian G).toEuclideanLin (∑ r, b.repr xe r • b r) := by
          rw [b.sum_repr xe]
      _ = ∑ r, b.repr xe r • (repellingLaplacian G).toEuclideanLin (b r) := by
          rw [map_sum]; simp_rw [map_smul]
      _ = ∑ r, ((isHermitian_repellingLaplacian G).eigenvaluesInc r * b.repr xe r) • b r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have heig : (repellingLaplacian G).toEuclideanLin (b r) =
              (isHermitian_repellingLaplacian G).eigenvaluesInc r • b r := by
            ext i
            have hi := congrFun (repellingLaplacian_mulVec_ascEigenbasis G r) i
            simpa only [Matrix.toLpLin_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, b]
              using hi
          rw [heig, smul_smul, mul_comm]
  have hdot : x ⬝ᵥ (repellingLaplacian G *ᵥ x) =
      inner ℝ ((repellingLaplacian G).toEuclideanLin xe) xe := by
    simp only [dotProduct, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, xe]
  rw [hdot, hlin, sum_inner]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [real_inner_smul_left, ← b.repr_apply_apply xe r, sq, mul_assoc]

/-- Global lower bound on the sphere `x ⬝ᵥ x = R` (Eqs. 7–9): for any `x : V → ℝ` with
`x ⬝ᵥ x = R`, `E⁰(G) * R ≤ xᵀ L_r x`. -/
theorem groundStateEnergy_mul_le_dotProduct_repellingLaplacian
    (G : SimpleGraph.LoopedSignedGraph V) [Nonempty V] {R : ℝ}
    {x : V → ℝ} (hxR : x ⬝ᵥ x = R) :
    groundStateEnergy G * R ≤ x ⬝ᵥ (repellingLaplacian G *ᵥ x) := by
  by_cases hx : x = 0
  · subst hx
    simp only [dotProduct_zero, Matrix.mulVec_zero] at hxR ⊢
    rw [← hxR, mul_zero]
  · have hray : groundStateEnergy G ≤ Matrix.rayleighQuotient (repellingLaplacian G) x :=
      (isHermitian_repellingLaplacian G).eigenvaluesInc_zero_le_rayleighQuotient hx
    have hmul := (Matrix.le_rayleighQuotient_iff hx).mp hray
    rwa [hxR] at hmul

/-- Attainment of the spherical minimum `E⁰(G) * R` by a ground-state eigenvector of
`repellingLaplacian G` (Eqs. 7–8): for every `R ≥ 0`, there exists `ν : V → ℝ` with `ν ⬝ᵥ ν = R`,
`L_r *ᵥ ν = E⁰(G) • ν`, and `νᵀ L_r ν = E⁰(G) * R`. -/
theorem exists_eigenvector_spherical_attainment
    (G : SimpleGraph.LoopedSignedGraph V) [Nonempty V] {R : ℝ} (hR : 0 ≤ R) :
    ∃ ν : V → ℝ,
      ν ⬝ᵥ ν = R ∧
      repellingLaplacian G *ᵥ ν = groundStateEnergy G • ν ∧
      ν ⬝ᵥ (repellingLaplacian G *ᵥ ν) = groundStateEnergy G * R := by
  set u : EuclideanSpace ℝ V := ascEigenbasis G ⟨0, Fintype.card_pos⟩
  have hu_norm : ‖u‖ = 1 :=
    (ascEigenbasis G).orthonormal.norm_eq_one ⟨0, Fintype.card_pos⟩
  have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq u
    rw [hu_norm, one_pow] at hsq
    simp only [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self] at hsq ⊢
    exact hsq.symm
  refine ⟨Real.sqrt R • u.ofLp, ?_, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, hu_dot, smul_eq_mul, smul_eq_mul, mul_one,
      ← sq, Real.sq_sqrt hR]
  · rw [Matrix.mulVec_smul, repellingLaplacian_mulVec_ascEigenbasis, ← groundStateEnergy_def,
      smul_comm]
  · rw [Matrix.mulVec_smul, repellingLaplacian_mulVec_ascEigenbasis, ← groundStateEnergy_def,
      smul_comm, dotProduct_smul, smul_dotProduct, dotProduct_smul, hu_dot,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, ← sq, Real.sq_sqrt hR]

/-- Unit-sphere specialization (`R = 1`, Section III.C): there exists a unit eigenvector `ν`
(`ν ⬝ᵥ ν = 1`) of `repellingLaplacian G` achieving `νᵀ L_r ν = E⁰(G)`. -/
theorem exists_eigenvector_unit_sphere_attainment
    (G : SimpleGraph.LoopedSignedGraph V) [Nonempty V] :
    ∃ ν : V → ℝ,
      ν ⬝ᵥ ν = 1 ∧
      repellingLaplacian G *ᵥ ν = groundStateEnergy G • ν ∧
      ν ⬝ᵥ (repellingLaplacian G *ᵥ ν) = groundStateEnergy G := by
  obtain ⟨ν, hnorm, heig, hval⟩ := exists_eigenvector_spherical_attainment G zero_le_one
  exact ⟨ν, hnorm, heig, by simpa using hval⟩

end SphericalConstraint

end Papers.arxiv_2302_07129
