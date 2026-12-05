module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Blomquist, Scott R. West, Adam L.
   Binswanger, Maxime Theillard, "Stable nodal projection method on octree grids",
   arXiv:2306.09957 (v1), https://arxiv.org/abs/2306.09957v1, DOI:
   https://doi.org/10.1016/j.jcp.2023.112695. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09957.UniformPeriodicOps

import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Uniform Periodic Nodal Projection on Two-Dimensional Cartesian Grids

Formalization of the uniform periodic two-dimensional nodal projection analysis from
Matthew Blomquist, Scott R. West, Adam L. Binswanger, and Maxime Theillard,
*Stable nodal projection method on octree grids* (`main.tex`), building on
`Papers.arxiv_2306_09957.UniformPeriodicOps`.

## Main declarations

* `uniformNodalProjection`, `uniformNodalProjection_eq_interp`, `isSymm_uniformNodalProjection`,
  `isHermitian_uniformNodalProjection`, `dotProduct_uniformNodalProjection_self`,
  `norm_sq_uniformNodalProjection_mulVec_le_opNorm`, `norm_sq_uniformNodalProjection_mulVec_le`,
  `norm_uniformNodalProjection_mulVec_le`, `l2_opNorm_uniformNodalProjection_le_one`,
  `dotProduct_uniformNodalProjection_mulVec_nonneg`, `dotProduct_uniformNodalProjection_mulVec_le`,
  `posSemidef_uniformNodalProjection`, `eigenvalue_mem_Icc_of_mulVec_eq`,
  `eigenvalues_uniformNodalProjection_mem_Icc`, `spectrum_real_uniformNodalProjection_subset_Icc`,
  `uniformNodalProjection_mulVec_eq_self_iff`.
* `uniformNodalProjectionLimit`, `isSymm_uniformNodalProjectionLimit`,
  `uniformNodalProjectionLimit_mul_self`, `uniformNodalProjectionLimit_mulVec_eigenvectorBasis`,
  `uniformNodalProjectionLimit_mulVec_eq_self_iff`, `range_mulVec_uniformNodalProjectionLimit`,
  `tendsto_uniformNodalProjection_pow`, `tendsto_l2_opNorm_uniformNodalProjection_pow_sub`,
  `exists_tendsto_uniformNodalProjection_pow`.
* `threeGridNonDivFreeVel`, `nodalDiv_threeGridNonDivFreeVel_ne_zero`,
  `nodalDiv_uniformNodalProjection_threeGridNonDivFreeVel_ne_zero`,
  `uniformNodalProjection_three_not_idempotent`, `nodalDiv_two_eq_zero`,
  `nodalGrad_two_eq_zero`, `uniformNodalProjection_two_eq_one`, `twoGridCheckerboard`,
  `twoGridCheckerboard_spec`, `staggeredProjResidual_two_spec`.

## Source correspondence

* `main.tex`: `\label{eq:projoperdef}` (`uniformNodalProjection`),
  `\label{eq:projoperator_interp}` (`uniformNodalProjection_eq_interp`), and Section 3.2.1
  (Periodic domains).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_09957

open Filter Matrix
open scoped BigOperators Topology

/-! ### 5. Uniform Nodal Projection, Energy Identity, Contraction, and Spectrum -/

section UniformProjection

private lemma norm_sq_euclideanEquiv_symm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖(EuclideanSpace.equiv ι ℝ).symm v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

/-- The uniform periodic nodal projection operator `P_N = I - G_N L_N⁻¹ D_N` on
`Fin 2 × (ZMod N × ZMod N) → ℝ` with grid spacing `h : ℝ`. -/
noncomputable def uniformNodalProjection (N : ℕ) [NeZero N] (h : ℝ) :
    Matrix (Fin 2 × (ZMod N × ZMod N)) (Fin 2 × (ZMod N × ZMod N)) ℝ :=
  1 - nodalGrad N h * periodicLaplacianSolve N h * nodalDiv N h

/-- Definitional expansion of `uniformNodalProjection`. -/
theorem uniformNodalProjection_def (N : ℕ) [NeZero N] (h : ℝ) :
    uniformNodalProjection N h =
      1 - nodalGrad N h * periodicLaplacianSolve N h * nodalDiv N h := by rfl

/-- Interpolation factorization of the uniform nodal projection:
`P_N = I - I_E^N * G * L⁻¹ * D * I_N^E`. -/
theorem uniformNodalProjection_eq_interp (N : ℕ) [NeZero N] (h : ℝ) :
    uniformNodalProjection N h =
      1 - interpEdgeToNode N * staggeredGrad N h * periodicLaplacianSolve N h *
        staggeredDiv N h * interpNodeToEdge N := by
  rw [uniformNodalProjection_def, nodalGrad_eq_interpEdgeToNode_mul_staggeredGrad,
    nodalDiv_eq_staggeredDiv_mul_interpNodeToEdge]; simp only [Matrix.mul_assoc]

/-- Symmetry of `uniformNodalProjection N h`. -/
theorem isSymm_uniformNodalProjection (N : ℕ) [NeZero N] (h : ℝ) :
    (uniformNodalProjection N h).IsSymm := by
  rw [uniformNodalProjection_def, IsSymm, transpose_sub, transpose_one, transpose_mul,
    transpose_mul, nodalDiv_transpose, nodalGrad_transpose, (isSymm_periodicLaplacianSolve N h).eq]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

/-- Hermitian property of `uniformNodalProjection N h` as a real symmetric matrix. -/
theorem isHermitian_uniformNodalProjection (N : ℕ) [NeZero N] (h : ℝ) :
    (uniformNodalProjection N h).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_uniformNodalProjection N h)

private lemma nodalGrad_mulVec_dotProduct_eq (N : ℕ) [NeZero N] {h : ℝ} (hh : h ≠ 0)
    (X : Fin 2 × (ZMod N × ZMod N) → ℝ) :
    let Φ := periodicLaplacianSolve N h *ᵥ (nodalDiv N h *ᵥ X)
    X ⬝ᵥ (nodalGrad N h *ᵥ Φ) = (staggeredGrad N h *ᵥ Φ) ⬝ᵥ (staggeredGrad N h *ᵥ Φ) := by
  intro Φ
  have h1 : X ⬝ᵥ (nodalGrad N h *ᵥ Φ) = -((nodalDiv N h *ᵥ X) ⬝ᵥ Φ) := by
    rw [← neg_neg (nodalGrad N h), ← nodalDiv_transpose, neg_mulVec, dotProduct_neg,
      dotProduct_mulVec, vecMul_transpose]
  have hLΦ : staggeredLaplacian N h *ᵥ Φ = nodalDiv N h *ᵥ X := by
    dsimp [Φ]
    rw [nodalDiv_eq_staggeredDiv_mul_interpNodeToEdge, ← mulVec_mulVec, mulVec_mulVec,
      mulVec_mulVec, staggeredLaplacian_mul_solve_mul_staggeredDiv N hh]
  rw [h1, ← hLΦ, staggeredLaplacian_def, ← mulVec_mulVec, ← neg_neg (staggeredDiv N h),
    ← staggeredGrad_transpose, neg_mulVec, neg_dotProduct, neg_neg, dotProduct_comm _ Φ,
    dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

/-- Exact energy identity for `uniformNodalProjection N h`:
`‖P_N X‖² = ‖X‖² - 2 ‖G Φ‖² + ‖I_E^N G Φ‖²`, where `Φ = L⁻¹ D_N X`. -/
theorem dotProduct_uniformNodalProjection_self (N : ℕ) [NeZero N] {h : ℝ} (hh : h ≠ 0)
    (X : Fin 2 × (ZMod N × ZMod N) → ℝ) :
    let Φ := periodicLaplacianSolve N h *ᵥ (nodalDiv N h *ᵥ X)
    (uniformNodalProjection N h *ᵥ X) ⬝ᵥ (uniformNodalProjection N h *ᵥ X) =
      X ⬝ᵥ X - 2 * ((staggeredGrad N h *ᵥ Φ) ⬝ᵥ (staggeredGrad N h *ᵥ Φ)) +
        (interpEdgeToNode N *ᵥ (staggeredGrad N h *ᵥ Φ)) ⬝ᵥ
          (interpEdgeToNode N *ᵥ (staggeredGrad N h *ᵥ Φ)) := by
  intro Φ
  have hPX : uniformNodalProjection N h *ᵥ X = X - nodalGrad N h *ᵥ Φ := by
    rw [uniformNodalProjection_def, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  have hGΦ : nodalGrad N h *ᵥ Φ = interpEdgeToNode N *ᵥ (staggeredGrad N h *ᵥ Φ) := by
    rw [nodalGrad_eq_interpEdgeToNode_mul_staggeredGrad, ← mulVec_mulVec]
  rw [hPX, dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm (nodalGrad N h *ᵥ Φ) X,
    nodalGrad_mulVec_dotProduct_eq N hh X, hGΦ]; ring

/-- Energy inequality in terms of the `L²` operator norm of `interpEdgeToNode N`:
`‖P_N X‖² ≤ ‖X‖² - (2 - ‖I_E^N‖²) ‖G Φ‖²`. -/
theorem norm_sq_uniformNodalProjection_mulVec_le_opNorm (N : ℕ) [NeZero N] {h : ℝ} (hh : h ≠ 0)
    (X : Fin 2 × (ZMod N × ZMod N) → ℝ) :
    open scoped Matrix.Norms.L2Operator in
    let Φ := periodicLaplacianSolve N h *ᵥ (nodalDiv N h *ᵥ X)
    ‖(EuclideanSpace.equiv _ ℝ).symm (uniformNodalProjection N h *ᵥ X)‖ ^ 2 ≤
      ‖(EuclideanSpace.equiv _ ℝ).symm X‖ ^ 2 -
        (2 - ‖interpEdgeToNode N‖ ^ 2) *
          ‖(EuclideanSpace.equiv _ ℝ).symm (staggeredGrad N h *ᵥ Φ)‖ ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  intro Φ
  rw [norm_sq_euclideanEquiv_symm, norm_sq_euclideanEquiv_symm, norm_sq_euclideanEquiv_symm,
    dotProduct_uniformNodalProjection_self N hh X]
  have hop : (interpEdgeToNode N *ᵥ (staggeredGrad N h *ᵥ Φ)) ⬝ᵥ
      (interpEdgeToNode N *ᵥ (staggeredGrad N h *ᵥ Φ)) ≤
      ‖interpEdgeToNode N‖ ^ 2 * ((staggeredGrad N h *ᵥ Φ) ⬝ᵥ (staggeredGrad N h *ᵥ Φ)) := by
    have hle := Matrix.l2_opNorm_mulVec (interpEdgeToNode N)
      ((EuclideanSpace.equiv _ ℝ).symm (staggeredGrad N h *ᵥ Φ))
    have hsq : ‖(EuclideanSpace.equiv _ ℝ).symm
        (interpEdgeToNode N *ᵥ (staggeredGrad N h *ᵥ Φ))‖ ^ 2 ≤
        (‖interpEdgeToNode N‖ *
          ‖(EuclideanSpace.equiv _ ℝ).symm (staggeredGrad N h *ᵥ Φ)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by simpa using hle) 2
    rwa [mul_pow, norm_sq_euclideanEquiv_symm, norm_sq_euclideanEquiv_symm] at hsq
  linarith

/-- Sharp energy dissipation inequality: `‖P_N X‖² ≤ ‖X‖² - ‖G Φ‖²`. -/
theorem norm_sq_uniformNodalProjection_mulVec_le (N : ℕ) [NeZero N] {h : ℝ} (hh : h ≠ 0)
    (X : Fin 2 × (ZMod N × ZMod N) → ℝ) :
    let Φ := periodicLaplacianSolve N h *ᵥ (nodalDiv N h *ᵥ X)
    ‖(EuclideanSpace.equiv _ ℝ).symm (uniformNodalProjection N h *ᵥ X)‖ ^ 2 ≤
      ‖(EuclideanSpace.equiv _ ℝ).symm X‖ ^ 2 -
        ‖(EuclideanSpace.equiv _ ℝ).symm (staggeredGrad N h *ᵥ Φ)‖ ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  intro Φ
  have h1 := norm_sq_uniformNodalProjection_mulVec_le_opNorm N hh X
  have hnorm : ‖interpEdgeToNode N‖ ≤ 1 := l2_opNorm_interpEdgeToNode_le_one N
  have hsq : ‖interpEdgeToNode N‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (interpEdgeToNode N)]
  have hG_nn : 0 ≤ ‖(EuclideanSpace.equiv _ ℝ).symm (staggeredGrad N h *ᵥ Φ)‖ ^ 2 := sq_nonneg _
  nlinarith

private lemma uniformNodalProjection_zero (N : ℕ) [NeZero N] :
    uniformNodalProjection N 0 = 1 := by
  have hdiv : nodalDiv N 0 = 0 := by ext p ⟨c, q⟩; simp [nodalDiv_apply]
  rw [uniformNodalProjection_def, hdiv, Matrix.mul_zero, sub_zero]

/-- Euclidean `L²` contraction of `uniformNodalProjection N h`: `‖P_N X‖ ≤ ‖X‖` for all `h : ℝ`. -/
theorem norm_uniformNodalProjection_mulVec_le (N : ℕ) [NeZero N] (h : ℝ)
    (X : Fin 2 × (ZMod N × ZMod N) → ℝ) :
    ‖(EuclideanSpace.equiv _ ℝ).symm (uniformNodalProjection N h *ᵥ X)‖ ≤
      ‖(EuclideanSpace.equiv _ ℝ).symm X‖ := by
  by_cases hh : h = 0
  · subst hh; rw [uniformNodalProjection_zero, one_mulVec]
  · have hsq : ‖(EuclideanSpace.equiv _ ℝ).symm (uniformNodalProjection N h *ᵥ X)‖ ^ 2 ≤
        ‖(EuclideanSpace.equiv _ ℝ).symm X‖ ^ 2 := by
      have hle := norm_sq_uniformNodalProjection_mulVec_le N hh X
      have hG_nn : 0 ≤ ‖(EuclideanSpace.equiv _ ℝ).symm (staggeredGrad N h *ᵥ
          (periodicLaplacianSolve N h *ᵥ (nodalDiv N h *ᵥ X)))‖ ^ 2 := sq_nonneg _
      linarith
    exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Operator-norm contraction bound: `‖uniformNodalProjection N h‖ ≤ 1` in the `L²` spectral
operator norm. -/
theorem l2_opNorm_uniformNodalProjection_le_one (N : ℕ) [NeZero N] (h : ℝ) :
    open scoped Matrix.Norms.L2Operator in ‖uniformNodalProjection N h‖ ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]; simpa [Matrix.toLpLin_apply] using norm_uniformNodalProjection_mulVec_le N h x.ofLp

private lemma dotProduct_uniformNodalProjection_mulVec_eq (N : ℕ) [NeZero N] {h : ℝ} (hh : h ≠ 0)
    (X : Fin 2 × (ZMod N × ZMod N) → ℝ) :
    let Φ := periodicLaplacianSolve N h *ᵥ (nodalDiv N h *ᵥ X)
    X ⬝ᵥ (uniformNodalProjection N h *ᵥ X) =
      X ⬝ᵥ X - (staggeredGrad N h *ᵥ Φ) ⬝ᵥ (staggeredGrad N h *ᵥ Φ) := by
  intro Φ
  have hPX : uniformNodalProjection N h *ᵥ X = X - nodalGrad N h *ᵥ Φ := by
    rw [uniformNodalProjection_def, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [hPX, dotProduct_sub, nodalGrad_mulVec_dotProduct_eq N hh X]

/-- Positive semidefiniteness of the quadratic form: `0 ≤ X ⬝ᵥ (P_N *ᵥ X)`. -/
theorem dotProduct_uniformNodalProjection_mulVec_nonneg (N : ℕ) [NeZero N] (h : ℝ)
    (X : Fin 2 × (ZMod N × ZMod N) → ℝ) :
    0 ≤ X ⬝ᵥ (uniformNodalProjection N h *ᵥ X) := by
  by_cases hh : h = 0
  · subst hh; rw [uniformNodalProjection_zero, one_mulVec, ← norm_sq_euclideanEquiv_symm]
    exact sq_nonneg _
  · rw [dotProduct_uniformNodalProjection_mulVec_eq N hh X]
    have hle := norm_sq_uniformNodalProjection_mulVec_le N hh X; dsimp only at hle
    rw [norm_sq_euclideanEquiv_symm, norm_sq_euclideanEquiv_symm,
      norm_sq_euclideanEquiv_symm] at hle
    have hP_nn : 0 ≤ (uniformNodalProjection N h *ᵥ X) ⬝ᵥ (uniformNodalProjection N h *ᵥ X) := by
      rw [← norm_sq_euclideanEquiv_symm]; exact sq_nonneg _
    linarith

/-- Upper quadratic-form bound: `X ⬝ᵥ (P_N *ᵥ X) ≤ X ⬝ᵥ X`. -/
theorem dotProduct_uniformNodalProjection_mulVec_le (N : ℕ) [NeZero N] (h : ℝ)
    (X : Fin 2 × (ZMod N × ZMod N) → ℝ) :
    X ⬝ᵥ (uniformNodalProjection N h *ᵥ X) ≤ X ⬝ᵥ X := by
  by_cases hh : h = 0
  · subst hh; rw [uniformNodalProjection_zero, one_mulVec]
  · rw [dotProduct_uniformNodalProjection_mulVec_eq N hh X]
    have hG_nn : 0 ≤ (staggeredGrad N h *ᵥ
        (periodicLaplacianSolve N h *ᵥ (nodalDiv N h *ᵥ X))) ⬝ᵥ
        (staggeredGrad N h *ᵥ (periodicLaplacianSolve N h *ᵥ (nodalDiv N h *ᵥ X))) := by
      rw [← norm_sq_euclideanEquiv_symm]; exact sq_nonneg _
    linarith

/-- Positive semidefiniteness of `uniformNodalProjection N h`. -/
theorem posSemidef_uniformNodalProjection (N : ℕ) [NeZero N] (h : ℝ) :
    (uniformNodalProjection N h).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_uniformNodalProjection N h) fun X ↦ by
    simpa only [star_trivial] using dotProduct_uniformNodalProjection_mulVec_nonneg N h X

/-- Every real eigenvalue `μ` of `uniformNodalProjection N h` (via any nonzero eigenvector) lies
in `[0, 1]`. -/
theorem eigenvalue_mem_Icc_of_mulVec_eq (N : ℕ) [NeZero N] (h : ℝ) {μ : ℝ}
    {X : Fin 2 × (ZMod N × ZMod N) → ℝ} (hX : X ≠ 0)
    (hPX : uniformNodalProjection N h *ᵥ X = μ • X) :
    0 ≤ μ ∧ μ ≤ 1 := by
  have hnorm_pos : 0 < X ⬝ᵥ X := by
    rw [← norm_sq_euclideanEquiv_symm]
    exact pow_pos (norm_pos_iff.mpr fun h0 ↦
      hX ((EuclideanSpace.equiv _ ℝ).symm.injective (by simpa using h0))) 2
  have hdot : X ⬝ᵥ (uniformNodalProjection N h *ᵥ X) = μ * (X ⬝ᵥ X) := by
    rw [hPX, dotProduct_smul, smul_eq_mul]
  have hnn := dotProduct_uniformNodalProjection_mulVec_nonneg N h X
  have hle := dotProduct_uniformNodalProjection_mulVec_le N h X
  rw [hdot] at hnn hle
  refine ⟨?_, ?_⟩
  · by_contra hlt; push Not at hlt; linarith [mul_neg_of_neg_of_pos hlt hnorm_pos]
  · by_contra hgt; push Not at hgt; linarith [lt_mul_of_one_lt_left hnorm_pos hgt]

/-- Every eigenvalue of `(isHermitian_uniformNodalProjection N h).eigenvalues` lies in `[0, 1]`. -/
theorem eigenvalues_uniformNodalProjection_mem_Icc (N : ℕ) [NeZero N] (h : ℝ)
    (i : Fin 2 × (ZMod N × ZMod N)) :
    0 ≤ (isHermitian_uniformNodalProjection N h).eigenvalues i ∧
      (isHermitian_uniformNodalProjection N h).eigenvalues i ≤ 1 := by
  let hP := isHermitian_uniformNodalProjection N h
  have hv_ne : (⇑(hP.eigenvectorBasis i) : Fin 2 × (ZMod N × ZMod N) → ℝ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 <| hP.eigenvectorBasis.orthonormal.ne_zero i
  exact eigenvalue_mem_Icc_of_mulVec_eq N h hv_ne (hP.mulVec_eigenvectorBasis i)

/-- Every element of `spectrum ℝ (uniformNodalProjection N h)` lies in `[0, 1]`. -/
theorem spectrum_real_uniformNodalProjection_subset_Icc (N : ℕ) [NeZero N] (h : ℝ) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (uniformNodalProjection N h)) :
    0 ≤ μ ∧ μ ≤ 1 := by
  rw [(isHermitian_uniformNodalProjection N h).spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨i, rfl⟩ := hμ; exact eigenvalues_uniformNodalProjection_mem_Icc N h i

/-- Fixed-point characterization: `P_N *ᵥ X = X` if and only if `X` is discretely divergence-free
(`D_N *ᵥ X = 0`). -/
theorem uniformNodalProjection_mulVec_eq_self_iff (N : ℕ) [NeZero N] (h : ℝ)
    (X : Fin 2 × (ZMod N × ZMod N) → ℝ) :
    uniformNodalProjection N h *ᵥ X = X ↔ nodalDiv N h *ᵥ X = 0 := by
  constructor
  · intro hPX
    by_cases hh : h = 0
    · subst hh; have hdiv : nodalDiv N 0 = 0 := by ext p ⟨c, q⟩; simp [nodalDiv_apply]
      rw [hdiv, zero_mulVec]
    · have hdot := congrArg (dotProduct X) hPX
      rw [dotProduct_uniformNodalProjection_mulVec_eq N hh X] at hdot
      have hG0 : (staggeredGrad N h *ᵥ
          (periodicLaplacianSolve N h *ᵥ (nodalDiv N h *ᵥ X))) ⬝ᵥ
          (staggeredGrad N h *ᵥ (periodicLaplacianSolve N h *ᵥ (nodalDiv N h *ᵥ X))) = 0 := by
        linarith
      rw [← norm_sq_euclideanEquiv_symm, sq_eq_zero_iff, norm_eq_zero] at hG0
      have hG_vec : staggeredGrad N h *ᵥ
          (periodicLaplacianSolve N h *ᵥ (nodalDiv N h *ᵥ X)) = 0 := by
        simpa using congrArg WithLp.ofLp hG0
      calc nodalDiv N h *ᵥ X
          = (staggeredDiv N h * interpNodeToEdge N) *ᵥ X := by
              rw [nodalDiv_eq_staggeredDiv_mul_interpNodeToEdge]
        _ = (staggeredLaplacian N h * periodicLaplacianSolve N h * staggeredDiv N h) *ᵥ
              (interpNodeToEdge N *ᵥ X) := by
              rw [← mulVec_mulVec, staggeredLaplacian_mul_solve_mul_staggeredDiv N hh]
        _ = staggeredDiv N h *ᵥ (staggeredGrad N h *ᵥ
              (periodicLaplacianSolve N h *ᵥ (nodalDiv N h *ᵥ X))) := by
              rw [nodalDiv_eq_staggeredDiv_mul_interpNodeToEdge, staggeredLaplacian_def,
                Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
                ← mulVec_mulVec]
        _ = 0 := by rw [hG_vec, mulVec_zero]
  · intro hDX
    rw [uniformNodalProjection_def, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      hDX, mulVec_zero, mulVec_zero, sub_zero]

end UniformProjection

/-! ### 6. Spectral Convergence of Iterated Nodal Projections -/

section SpectralConvergence

/-- The orthogonal limit projection `P_∞` onto the discretely incompressible subspace
`{X | nodalDiv N h *ᵥ X = 0}`, defined from the spectral decomposition of
`uniformNodalProjection N h`. -/
noncomputable def uniformNodalProjectionLimit (N : ℕ) [NeZero N] (h : ℝ) :
    Matrix (Fin 2 × (ZMod N × ZMod N)) (Fin 2 × (ZMod N × ZMod N)) ℝ :=
  let hP := isHermitian_uniformNodalProjection N h
  Unitary.conjStarAlgAut ℝ _ hP.eigenvectorUnitary
    (Matrix.diagonal fun i ↦ if hP.eigenvalues i = 1 then (1 : ℝ) else 0)

/-- Definitional expansion of `uniformNodalProjectionLimit`. -/
theorem uniformNodalProjectionLimit_def (N : ℕ) [NeZero N] (h : ℝ) :
    uniformNodalProjectionLimit N h =
      Unitary.conjStarAlgAut ℝ _ (isHermitian_uniformNodalProjection N h).eigenvectorUnitary
        (Matrix.diagonal fun i ↦
          if (isHermitian_uniformNodalProjection N h).eigenvalues i = 1
          then (1 : ℝ) else 0) := by rfl

/-- Symmetry of the limit projection `uniformNodalProjectionLimit N h`. -/
theorem isSymm_uniformNodalProjectionLimit (N : ℕ) [NeZero N] (h : ℝ) :
    (uniformNodalProjectionLimit N h).IsSymm := by
  rw [uniformNodalProjectionLimit_def, Unitary.conjStarAlgAut_apply, IsSymm,
    Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_mul,
    transpose_mul, transpose_transpose, diagonal_transpose, ← Matrix.mul_assoc]

/-- Idempotence of the limit projection: `P_∞ * P_∞ = P_∞`. -/
theorem uniformNodalProjectionLimit_mul_self (N : ℕ) [NeZero N] (h : ℝ) :
    uniformNodalProjectionLimit N h * uniformNodalProjectionLimit N h =
      uniformNodalProjectionLimit N h := by
  rw [uniformNodalProjectionLimit_def, ← map_mul, diagonal_mul_diagonal]
  congr 2; ext i; split_ifs <;> ring

/-- Action of `uniformNodalProjectionLimit N h` on the orthonormal eigenbasis of
`uniformNodalProjection N h`. -/
theorem uniformNodalProjectionLimit_mulVec_eigenvectorBasis (N : ℕ) [NeZero N] (h : ℝ)
    (j : Fin 2 × (ZMod N × ZMod N)) :
    uniformNodalProjectionLimit N h *ᵥ
        ⇑((isHermitian_uniformNodalProjection N h).eigenvectorBasis j) =
      (if (isHermitian_uniformNodalProjection N h).eigenvalues j = 1 then (1 : ℝ) else 0) •
        ⇑((isHermitian_uniformNodalProjection N h).eigenvectorBasis j) := by
  let hP := isHermitian_uniformNodalProjection N h
  have hsingle : ∀ a : ℝ, Pi.single j (a * 1) = a • Pi.single j (1 : ℝ) := fun a ↦ by
    ext k; simp [Pi.single_apply]
  rw [uniformNodalProjectionLimit_def, Unitary.conjStarAlgAut_apply, ← mulVec_mulVec,
    ← mulVec_mulVec, hP.star_eigenvectorUnitary_mulVec j, Matrix.diagonal_mulVec_single,
    hsingle, mulVec_smul, hP.eigenvectorUnitary_mulVec j]

/-- Fixed points of `uniformNodalProjectionLimit N h` coincide with the discretely incompressible
modes `{X | nodalDiv N h *ᵥ X = 0}`. -/
theorem uniformNodalProjectionLimit_mulVec_eq_self_iff (N : ℕ) [NeZero N] (h : ℝ)
    (X : Fin 2 × (ZMod N × ZMod N) → ℝ) :
    uniformNodalProjectionLimit N h *ᵥ X = X ↔ nodalDiv N h *ᵥ X = 0 := by
  rw [← uniformNodalProjection_mulVec_eq_self_iff N h X]
  let hP := isHermitian_uniformNodalProjection N h
  let U := (hP.eigenvectorUnitary :
    Matrix (Fin 2 × (ZMod N × ZMod N)) (Fin 2 × (ZMod N × ZMod N)) ℝ)
  let y : Fin 2 × (ZMod N × ZMod N) → ℝ := (star U) *ᵥ X
  have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self hP.eigenvectorUnitary
  have hstar_mul_U : star U * U = 1 := Unitary.coe_star_mul_self hP.eigenvectorUnitary
  have hX_eq : X = U *ᵥ y := by dsimp [y]; rw [mulVec_mulVec, hU_mul_star, one_mulVec]
  have hU_inj : Function.Injective U.mulVec := fun a b hab ↦ by
    simpa [mulVec_mulVec, hstar_mul_U] using congrArg (star U).mulVec hab
  have hP_eq : uniformNodalProjection N h = U * Matrix.diagonal hP.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hP.spectral_theorem
  have hP_iff : uniformNodalProjection N h *ᵥ X = X ↔ ∀ i, y i ≠ 0 → hP.eigenvalues i = 1 := by
    conv_lhs => lhs; rw [hP_eq, ← mulVec_mulVec, ← mulVec_mulVec]
    change U *ᵥ (Matrix.diagonal hP.eigenvalues *ᵥ y) = X ↔ _
    conv_lhs => rhs; rw [hX_eq]
    rw [hU_inj.eq_iff]; simp only [funext_iff, mulVec_diagonal]
    refine ⟨fun h i hy ↦ mul_right_cancel₀ hy (by simpa using h i), fun h i ↦ ?_⟩
    by_cases hy : y i = 0
    · simp [hy]
    · simp [h i hy]
  have hPinf_eq : uniformNodalProjectionLimit N h =
      U * Matrix.diagonal (fun i ↦ if hP.eigenvalues i = 1 then (1 : ℝ) else 0) * star U := by
    rw [uniformNodalProjectionLimit_def, Unitary.conjStarAlgAut_apply]
  have hPinf_iff :
      uniformNodalProjectionLimit N h *ᵥ X = X ↔ ∀ i, y i ≠ 0 → hP.eigenvalues i = 1 := by
    conv_lhs => lhs; rw [hPinf_eq, ← mulVec_mulVec, ← mulVec_mulVec]
    change U *ᵥ (Matrix.diagonal (fun i ↦ if hP.eigenvalues i = 1 then (1 : ℝ) else 0) *ᵥ y) =
      X ↔ _
    conv_lhs => rhs; rw [hX_eq]
    rw [hU_inj.eq_iff]; simp only [funext_iff, mulVec_diagonal]
    refine ⟨fun h i hy ↦ ?_, fun h i ↦ ?_⟩
    · have hi := h i; by_contra hne; simp [hne] at hi; exact hy hi.symm
    · by_cases hy : y i = 0
      · simp [hy]
      · simp [h i hy]
  exact hPinf_iff.trans hP_iff.symm

/-- Exact range characterization of `uniformNodalProjectionLimit N h`:
`range (P_∞ *ᵥ ·) = {X | D_N *ᵥ X = 0}`. -/
theorem range_mulVec_uniformNodalProjectionLimit (N : ℕ) [NeZero N] (h : ℝ) :
    Set.range (uniformNodalProjectionLimit N h).mulVec = {X | nodalDiv N h *ᵥ X = 0} := by
  ext X; simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨?_, fun hDX ↦ ⟨X, (uniformNodalProjectionLimit_mulVec_eq_self_iff N h X).mpr hDX⟩⟩
  rintro ⟨Y, rfl⟩
  rw [← uniformNodalProjectionLimit_mulVec_eq_self_iff N h, mulVec_mulVec,
    uniformNodalProjectionLimit_mul_self]

private lemma tendsto_eigenvalue_pow (N : ℕ) [NeZero N] (h : ℝ)
    (i : Fin 2 × (ZMod N × ZMod N)) :
    Tendsto (fun k : ℕ ↦ (isHermitian_uniformNodalProjection N h).eigenvalues i ^ k) atTop
      (nhds (if (isHermitian_uniformNodalProjection N h).eigenvalues i = 1
        then (1 : ℝ) else 0)) := by
  obtain ⟨h0, h1⟩ := eigenvalues_uniformNodalProjection_mem_Icc N h i
  by_cases heq : (isHermitian_uniformNodalProjection N h).eigenvalues i = 1
  · simp [heq]
  · simpa [heq] using tendsto_pow_atTop_nhds_zero_of_lt_one h0 (lt_of_le_of_ne h1 heq)

private lemma uniformNodalProjection_pow_eq (N : ℕ) [NeZero N] (h : ℝ) (k : ℕ) :
    (uniformNodalProjection N h) ^ k =
      ((isHermitian_uniformNodalProjection N h).eigenvectorUnitary : Matrix _ _ ℝ) *
        Matrix.diagonal (fun i ↦ (isHermitian_uniformNodalProjection N h).eigenvalues i ^ k) *
        star ((isHermitian_uniformNodalProjection N h).eigenvectorUnitary : Matrix _ _ ℝ) := by
  set hP := isHermitian_uniformNodalProjection N h
  have hP_eq : uniformNodalProjection N h =
      Unitary.conjStarAlgAut ℝ _ hP.eigenvectorUnitary (Matrix.diagonal hP.eigenvalues) := by
    simpa [RCLike.ofReal_real_eq_id, Function.id_comp] using hP.spectral_theorem
  conv_lhs => rw [hP_eq]
  rw [← map_pow, diagonal_pow, Unitary.conjStarAlgAut_apply]; rfl

/-- Convergence of the iterated nodal projection `(P_N) ^ k → P_∞` as `k → ∞`. -/
theorem tendsto_uniformNodalProjection_pow (N : ℕ) [NeZero N] (h : ℝ) :
    Tendsto (fun k : ℕ ↦ (uniformNodalProjection N h) ^ k) atTop
      (nhds (uniformNodalProjectionLimit N h)) := by
  set hP := isHermitian_uniformNodalProjection N h
  let U := (hP.eigenvectorUnitary :
    Matrix (Fin 2 × (ZMod N × ZMod N)) (Fin 2 × (ZMod N × ZMod N)) ℝ)
  change Tendsto (fun k : ℕ ↦ fun a b ↦ ((uniformNodalProjection N h) ^ k) a b) atTop
    (nhds fun a b ↦ (uniformNodalProjectionLimit N h) a b)
  rw [tendsto_pi_nhds]; intro a; rw [tendsto_pi_nhds]; intro b
  have hpow : ∀ k : ℕ, ((uniformNodalProjection N h) ^ k) a b =
      ∑ i : Fin 2 × (ZMod N × ZMod N), U a i * (hP.eigenvalues i ^ k) * (star U) i b := by
    intro k
    rw [uniformNodalProjection_pow_eq N h k, Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]; rfl
  have hlim : (uniformNodalProjectionLimit N h) a b =
      ∑ i : Fin 2 × (ZMod N × ZMod N),
        U a i * (if hP.eigenvalues i = 1 then (1 : ℝ) else 0) * (star U) i b := by
    rw [uniformNodalProjectionLimit_def, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal]; rfl
  simp_rw [hpow, hlim]
  exact tendsto_finsetSum Finset.univ fun i _ ↦
    (tendsto_const_nhds.mul (tendsto_eigenvalue_pow N h i)).mul tendsto_const_nhds

/-- Operator-norm convergence `‖(P_N) ^ k - P_∞‖ → 0` as `k → ∞` in the `L²` spectral norm. -/
theorem tendsto_l2_opNorm_uniformNodalProjection_pow_sub (N : ℕ) [NeZero N] (h : ℝ) :
    open scoped Matrix.Norms.L2Operator in
    Tendsto (fun k : ℕ ↦ ‖(uniformNodalProjection N h) ^ k - uniformNodalProjectionLimit N h‖)
      atTop (nhds 0) := by
  open scoped Matrix.Norms.L2Operator in
  let hP := isHermitian_uniformNodalProjection N h
  let U := (hP.eigenvectorUnitary :
    Matrix (Fin 2 × (ZMod N × ZMod N)) (Fin 2 × (ZMod N × ZMod N)) ℝ)
  let d : ℕ → Fin 2 × (ZMod N × ZMod N) → ℝ := fun k i ↦
    hP.eigenvalues i ^ k - (if hP.eigenvalues i = 1 then (1 : ℝ) else 0)
  have hd_tendsto : Tendsto (fun k : ℕ ↦ (‖U‖ * ‖star U‖) * ‖d k‖) atTop (nhds 0) := by
    have hvec : Tendsto d atTop (nhds 0) := by
      rw [tendsto_pi_nhds]; intro i
      have hsub := (tendsto_eigenvalue_pow N h i).sub
        (tendsto_const_nhds (x := if hP.eigenvalues i = 1 then (1 : ℝ) else 0))
      simpa [d] using hsub
    simpa using tendsto_const_nhds.mul (tendsto_zero_iff_norm_tendsto_zero.mp hvec)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hd_tendsto
  have hdiff : (uniformNodalProjection N h) ^ k - uniformNodalProjectionLimit N h =
      U * Matrix.diagonal (d k) * star U := by
    rw [uniformNodalProjection_pow_eq N h k, uniformNodalProjectionLimit_def,
      Unitary.conjStarAlgAut_apply, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [d]
    · simp [hij]
  rw [hdiff]
  calc ‖U * Matrix.diagonal (d k) * star U‖
      ≤ ‖U * Matrix.diagonal (d k)‖ * ‖star U‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖U‖ * ‖Matrix.diagonal (d k)‖) * ‖star U‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = (‖U‖ * ‖star U‖) * ‖d k‖ := by rw [Matrix.l2_opNorm_diagonal]; ring

/-- Existence of the symmetric idempotent limit projection `P_∞` onto the discretely
incompressible subspace `{X | nodalDiv N h *ᵥ X = 0}`. -/
theorem exists_tendsto_uniformNodalProjection_pow (N : ℕ) [NeZero N] (h : ℝ) :
    ∃ P_inf : Matrix (Fin 2 × (ZMod N × ZMod N)) (Fin 2 × (ZMod N × ZMod N)) ℝ,
      P_inf.IsSymm ∧ P_inf * P_inf = P_inf ∧
        Set.range P_inf.mulVec = {X | nodalDiv N h *ᵥ X = 0} ∧
        Tendsto (fun k : ℕ ↦ (uniformNodalProjection N h) ^ k) atTop (nhds P_inf) :=
  ⟨uniformNodalProjectionLimit N h, isSymm_uniformNodalProjectionLimit N h,
    uniformNodalProjectionLimit_mul_self N h, range_mulVec_uniformNodalProjectionLimit N h,
    tendsto_uniformNodalProjection_pow N h⟩

end SpectralConvergence

/-! ### 7. Concrete Witnesses for `N = 3` and `N = 2` (`h = 1`) -/

section Witnesses

/-- A concrete horizontal-pulse velocity field on the `3 × 3` periodic grid with nonzero nodal
divergence. -/
def threeGridNonDivFreeVel : Fin 2 × (ZMod 3 × ZMod 3) → ℝ
  | ⟨0, _, j⟩ => if j = 0 then 1 else 0
  | ⟨1, _, _⟩ => 0

/-- Definitional expansion of `threeGridNonDivFreeVel`. -/
theorem threeGridNonDivFreeVel_def :
    threeGridNonDivFreeVel = fun e : Fin 2 × (ZMod 3 × ZMod 3) ↦
      match e with
      | ⟨0, _, j⟩ => if j = 0 then (1 : ℝ) else 0
      | ⟨1, _, _⟩ => 0 := by rfl

/-- Evaluation of `threeGridNonDivFreeVel` on the `0` block. -/
@[simp, grind =]
theorem threeGridNonDivFreeVel_zero (i j : ZMod 3) :
    threeGridNonDivFreeVel (0, (i, j)) = if j = 0 then 1 else 0 := by rfl

/-- Evaluation of `threeGridNonDivFreeVel` on the `1` block. -/
@[simp, grind =]
theorem threeGridNonDivFreeVel_one (i j : ZMod 3) :
    threeGridNonDivFreeVel (1, (i, j)) = 0 := by rfl

private lemma zmod3_cases (j : ZMod 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  fin_cases j
  · left; rfl
  · right; left; rfl
  · right; right; rfl

/-- `threeGridNonDivFreeVel` is not discretely divergence-free on the `3 × 3` grid. -/
theorem nodalDiv_threeGridNonDivFreeVel_ne_zero :
    nodalDiv 3 1 *ᵥ threeGridNonDivFreeVel ≠ 0 := by
  intro h0
  have hpt := congrFun h0 (0, 1)
  rw [nodalDiv_mulVec, Pi.zero_apply] at hpt
  have hj1 : (1 : ZMod 3) + 1 = 2 := rfl
  have hj2 : (1 : ZMod 3) - 1 = 0 := rfl
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  rw [hj1, hj2] at hpt; simp [h20] at hpt

/-- On the `3 × 3` periodic grid, `uniformNodalProjection 3 1 *ᵥ threeGridNonDivFreeVel` still has
nonzero nodal divergence. -/
theorem nodalDiv_uniformNodalProjection_threeGridNonDivFreeVel_ne_zero :
    nodalDiv 3 1 *ᵥ (uniformNodalProjection 3 1 *ᵥ threeGridNonDivFreeVel) ≠ 0 := by
  let w : ZMod 3 × ZMod 3 → ℝ := fun ⟨_, j⟩ ↦
    if j = 1 then -(1 / 2 : ℝ) else if j = 2 then 1 / 2 else 0
  let Φ : ZMod 3 × ZMod 3 → ℝ := fun ⟨_, j⟩ ↦
    if j = 1 then (1 / 6 : ℝ) else if j = 2 then -(1 / 6) else 0
  have hz3 : (0 : ZMod 3) + 1 = 1 ∧ (1 : ZMod 3) + 1 = 2 ∧ (2 : ZMod 3) + 1 = 0 ∧
      (0 : ZMod 3) - 1 = 2 ∧ (1 : ZMod 3) - 1 = 0 ∧ (2 : ZMod 3) - 1 = 1 ∧
      (0 : ZMod 3) ≠ 1 ∧ (0 : ZMod 3) ≠ 2 ∧ (1 : ZMod 3) ≠ 2 ∧
      (1 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 1 := by decide
  have hDw : nodalDiv 3 1 *ᵥ threeGridNonDivFreeVel = w := by
    ext ⟨i, j⟩; rw [nodalDiv_mulVec]
    rcases zmod3_cases j with rfl | rfl | rfl
    · simp [w, hz3]
    · simp [w, hz3]; norm_num
    · simp [w, hz3]
  have hshift : periodicLaplacianShift 3 *ᵥ (-Φ) = w := by
    ext ⟨i, j⟩
    rw [periodicLaplacianShift_def, add_mulVec, Pi.add_apply, Matrix.periodicLaplacian2D_mulVec]
    have hZ3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    have hsum : (Matrix.of (fun (_ _ : ZMod 3 × ZMod 3) ↦ (1 : ℝ)) *ᵥ (-Φ)) (i, j) = 0 := by
      rw [mulVec, dotProduct, Fintype.sum_prod_type]
      simp_rw [Matrix.of_apply, one_mul, Pi.neg_apply, hZ3]; simp [Φ, hz3]
    rw [hsum, add_zero]
    rcases zmod3_cases j with rfl | rfl | rfl <;> simp [Φ, w, hz3] <;> norm_num
  have hsolve : periodicLaplacianSolve 3 1 *ᵥ (nodalDiv 3 1 *ᵥ threeGridNonDivFreeVel) = Φ := by
    rw [hDw, ← hshift, periodicLaplacianSolve_def, smul_mulVec, mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_periodicLaplacianShift 3)), one_mulVec]; ext ⟨i, j⟩; simp
  have hPX : ∀ i j : ZMod 3, (uniformNodalProjection 3 1 *ᵥ threeGridNonDivFreeVel) (0, (i, j)) =
      if j = 0 then (5 / 6 : ℝ) else 1 / 12 := fun i j ↦ by
    rw [uniformNodalProjection_def, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      hsolve, Pi.sub_apply, nodalGrad_mulVec_zero, threeGridNonDivFreeVel_zero]
    rcases zmod3_cases j with rfl | rfl | rfl <;> simp [Φ, hz3] <;> norm_num
  have hPX1 : ∀ i j : ZMod 3,
      (uniformNodalProjection 3 1 *ᵥ threeGridNonDivFreeVel) (1, (i, j)) = 0 := fun i j ↦ by
    rw [uniformNodalProjection_def, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      hsolve, Pi.sub_apply, nodalGrad_mulVec_one, threeGridNonDivFreeVel_one]
    rcases zmod3_cases j with rfl | rfl | rfl <;> simp [Φ, hz3]
  intro h0; have hpt := congrFun h0 (0, 1)
  rw [nodalDiv_mulVec, Pi.zero_apply, hz3.2.1, hz3.2.2.2.2.1, hPX, hPX, hPX1, hPX1] at hpt
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  rw [ite_eq_right h20, ite_eq_left rfl] at hpt; norm_num at hpt

/-- On the `3 × 3` periodic grid with `h = 1`, `uniformNodalProjection 3 1` is not idempotent:
`P_3^2 ≠ P_3`. -/
theorem uniformNodalProjection_three_not_idempotent :
    uniformNodalProjection 3 1 * uniformNodalProjection 3 1 ≠ uniformNodalProjection 3 1 := by
  intro hidem
  have h1 : uniformNodalProjection 3 1 *ᵥ (uniformNodalProjection 3 1 *ᵥ threeGridNonDivFreeVel) =
      uniformNodalProjection 3 1 *ᵥ threeGridNonDivFreeVel := by rw [mulVec_mulVec, hidem]
  exact nodalDiv_uniformNodalProjection_threeGridNonDivFreeVel_ne_zero
    ((uniformNodalProjection_mulVec_eq_self_iff 3 1 _).mp h1)

/-- On the `2 × 2` periodic grid, the central-difference nodal divergence vanishes identically. -/
theorem nodalDiv_two_eq_zero : nodalDiv 2 1 = 0 := by
  ext ⟨i, j⟩ ⟨c, ⟨k, l⟩⟩; rw [nodalDiv_apply, Matrix.zero_apply]
  have hj : j + 1 = j - 1 := by fin_cases j <;> decide
  have hi : i + 1 = i - 1 := by fin_cases i <;> decide
  fin_cases c
  · simp [hj]
  · simp [hi]

/-- On the `2 × 2` periodic grid, the central-difference nodal gradient vanishes identically. -/
theorem nodalGrad_two_eq_zero : nodalGrad 2 1 = 0 := by
  have ht := congrArg Matrix.transpose nodalDiv_two_eq_zero
  rw [nodalDiv_transpose, transpose_zero, neg_eq_zero] at ht; exact ht

/-- On the `2 × 2` periodic grid with `h = 1`, `uniformNodalProjection 2 1 = 1`. -/
theorem uniformNodalProjection_two_eq_one : uniformNodalProjection 2 1 = 1 := by
  rw [uniformNodalProjection_def, nodalDiv_two_eq_zero, Matrix.mul_zero, sub_zero]

/-- The checkerboard potential `φ(i, j) = if i = j then 0 else 1` on `ZMod 2 × ZMod 2`. -/
def twoGridCheckerboard : ZMod 2 × ZMod 2 → ℝ
  | ⟨i, j⟩ => if i = j then 0 else 1

/-- Definitional expansion of `twoGridCheckerboard`. -/
theorem twoGridCheckerboard_def :
    twoGridCheckerboard =
      fun p : ZMod 2 × ZMod 2 ↦ if p.1 = p.2 then (0 : ℝ) else 1 := by rfl

/-- Entrywise evaluation of `twoGridCheckerboard`. -/
@[simp, grind =]
theorem twoGridCheckerboard_apply (i j : ZMod 2) :
    twoGridCheckerboard (i, j) = if i = j then 0 else 1 := by rfl

/-- `twoGridCheckerboard` is a non-constant potential vanishing at `(0, 0)` that lies in the
kernel of `nodalGrad 2 1`. -/
theorem twoGridCheckerboard_spec :
    twoGridCheckerboard (0, 0) = 0 ∧ twoGridCheckerboard ≠ 0 ∧
      nodalGrad 2 1 *ᵥ twoGridCheckerboard = 0 := by
  refine ⟨by simp, fun h0 ↦ ?_, by rw [nodalGrad_two_eq_zero, zero_mulVec]⟩
  have h01 := congrFun h0 (0, 1); have hne : (0 : ZMod 2) ≠ 1 := by decide
  simp [hne] at h01

/-- On `N = 2, h = 1`, `I_p := interpNodeToEdge 2 * interpEdgeToNode 2` and
`Q_E := staggeredGrad 2 1 * periodicLaplacianSolve 2 1 * staggeredDiv 2 1` satisfy
`(1 - I_p) * Q_E = Q_E ≠ 0`, `1 - I_p * Q_E = 1`, and
`spectralRadius ℂ (((1 - I_p) * Q_E).map Complex.ofReal) = 1`. -/
theorem staggeredProjResidual_two_spec :
    let I_p := interpNodeToEdge 2 * interpEdgeToNode 2
    let Q_E := staggeredGrad 2 1 * periodicLaplacianSolve 2 1 * staggeredDiv 2 1
    (1 - I_p) * Q_E = Q_E ∧ Q_E ≠ 0 ∧ 1 - I_p * Q_E = 1 ∧
      spectralRadius ℂ (((1 - I_p) * Q_E).map Complex.ofReal) = 1 := by
  intro I_p Q_E
  have hIpQ : I_p * Q_E = 0 := by
    dsimp [I_p, Q_E]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (interpEdgeToNode 2),
      ← nodalGrad_eq_interpEdgeToNode_mul_staggeredGrad, nodalGrad_two_eq_zero]
    simp
  have h1IpQ : (1 - I_p) * Q_E = Q_E := by rw [Matrix.sub_mul, Matrix.one_mul, hIpQ, sub_zero]
  have hM : 1 - I_p * Q_E = 1 := by rw [hIpQ, sub_zero]
  let φ : ZMod 2 × ZMod 2 → ℝ := fun ⟨_, j⟩ ↦ if j = 0 then 1 else 0
  let v := staggeredGrad 2 1 *ᵥ φ
  have hv_ne : v ≠ 0 := by
    intro h0; have hpt := congrFun h0 (0, (0, 0))
    dsimp [v] at hpt; rw [staggeredGrad_mulVec_zero] at hpt
    have h10 : (0 : ZMod 2) + 1 = 1 := rfl
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    simp [φ, h10, hne] at hpt
  have hQv : Q_E *ᵥ v = v := staggeredProjResidual_mulVec_staggeredGrad 2 one_ne_zero φ
  have hQ_ne : Q_E ≠ 0 := fun h0 ↦ by rw [h0, zero_mulVec] at hQv; exact hv_ne hQv.symm
  have hQQ : Q_E * Q_E = Q_E := staggeredProjResidual_mul_self 2 one_ne_zero
  have hspec : spectralRadius ℂ (Q_E.map Complex.ofReal) = 1 := by
    let Qℂ : Matrix (Fin 2 × (ZMod 2 × ZMod 2)) (Fin 2 × (ZMod 2 × ZMod 2)) ℂ :=
      Q_E.map Complex.ofReal
    have hQℂ_idem : Qℂ * Qℂ = Qℂ := by
      change Complex.ofRealHom.mapMatrix Q_E * Complex.ofRealHom.mapMatrix Q_E =
        Complex.ofRealHom.mapMatrix Q_E; rw [← map_mul, hQQ]
    have hvℂ_ne : Complex.ofReal ∘ v ≠ 0 := fun h0 ↦
      hv_ne (funext fun i ↦ Complex.ofReal_injective (congrFun h0 i))
    have hQℂv : Qℂ *ᵥ (Complex.ofReal ∘ v) = (1 : ℂ) • (Complex.ofReal ∘ v) := by
      ext i
      change (Q_E.map ⇑Complex.ofRealHom *ᵥ ⇑Complex.ofRealHom ∘ v) i =
        ((1 : ℂ) • (Complex.ofReal ∘ v)) i
      rw [← Complex.ofRealHom.map_mulVec Q_E v i, hQv, one_smul]; rfl
    have h1_mem : (1 : ℂ) ∈ spectrum ℂ Qℂ :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨_, hvℂ_ne, hQℂv⟩
    have hle : 1 ≤ spectralRadius ℂ Qℂ := by
      rw [spectralRadius_eq_of_unital]
      calc (1 : ENNReal) = (‖(1 : ℂ)‖₊ : ENNReal) := by simp
        _ ≤ ⨆ k ∈ spectrum ℂ Qℂ, (‖k‖₊ : ENNReal) :=
            le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ Qℂ) ↦ (‖k‖₊ : ENNReal)) (1 : ℂ) h1_mem
    have hge : spectralRadius ℂ Qℂ ≤ 1 := by
      rw [spectralRadius_eq_of_unital]; refine iSup₂_le fun μ hμ ↦ ?_
      obtain ⟨w, hw_ne, hQw⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
      have hsq : (μ ^ 2) • w = μ • w := by
        calc (μ ^ 2) • w = μ • (μ • w) := by rw [sq, mul_smul]
          _ = Qℂ *ᵥ (Qℂ *ᵥ w) := by rw [hQw, mulVec_smul, hQw]
          _ = μ • w := by rw [mulVec_mulVec, hQℂ_idem, hQw]
      have hμ_sq : μ ^ 2 = μ := sub_eq_zero.mp
        ((smul_eq_zero.mp (by rw [sub_smul, hsq, sub_self])).resolve_right hw_ne)
      have h01 : μ = 0 ∨ μ = 1 := by
        rcases mul_eq_zero.mp (by linear_combination hμ_sq : μ * (μ - 1) = 0) with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      rcases h01 with rfl | rfl <;> simp
    exact le_antisymm hge hle
  refine ⟨h1IpQ, hQ_ne, hM, ?_⟩; rw [h1IpQ]; exact hspec

end Witnesses

end Papers.arxiv_2306_09957
