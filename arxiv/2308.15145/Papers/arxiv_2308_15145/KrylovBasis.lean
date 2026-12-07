module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Ferrandi, Michiel E. Hochstenbach,
   "Limited memory gradient methods for unconstrained optimization", arXiv:2308.15145v2,
   https://arxiv.org/abs/2308.15145v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15145.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Mathlib.Data.Finset.NoncommProd

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Support

/-!
# Krylov Gradient Bases and Courant–Fischer Subspace Monotonicity

This module formalizes Section 2 (`\label{sec:eig}`, `lmsd2.tex:260-334`) of Ferrandi and
Hochstenbach: Courant–Fischer monotonicity of extreme Rayleigh quotients over nested subspaces,
the recursive product formula `\eqref{eq:recursivegrad}` for quadratic steepest descent gradients,
Proposition 1 via the upper-triangular transition matrix `\eqref{eq:li}`,
and Proposition 2 for the stored step and gradient-difference bases.

## Source correspondence

- Courant–Fischer monotonicity (`lmsd2.tex:268-274`): `courantFischer_subspaceSup_mono`,
  `courantFischer_unitSphere_sup_mono`, `courantFischer_subspaceInf_mono`,
  `courantFischer_unitSphere_inf_mono`.
- `\label{eq:recursivegrad}` (`lmsd2.tex:276-283`): `matrixKrylovSubspace`,
  `gradientTransitionPoly`, `grad_eq_aeval_gradientTransitionPoly_mulVec`,
  `grad_eq_noncommProd_mulVec`, `grad_eq_listProd_mulVec`,
  `grad_castSucc_mem_matrixKrylovSubspace`, `grad_mem_matrixKrylovSubspace_succ`.
- `\label{prop:li}` and `\label{eq:li}` (`lmsd2.tex:286-304`):
  `invariantSubspace_iff_linearIndependent_krylov`, `krylovBasisMatrix`,
  `krylovTransitionMatrix`, `gradMatrix_eq_krylovBasisMatrix_mul_krylovTransitionMatrix`,
  `isUpperTriangular_krylovTransitionMatrix`, `krylovTransitionMatrix_diag`,
  `det_krylovTransitionMatrix`, `prop_li_linearIndependent_gradients`,
  `eq_li_last_diag_sign_counterexample`.
- `\label{prop:bases}` and `\label{eq:sy-and-g}` (`lmsd2.tex:314-328`):
  `stepMatrix_eq_neg_gradMatrix_mul_inv`, `prop_bases_stepMatrix`,
  `prop_bases_stepMatrix_and_gradDiffMatrix`, `prop_bases_of_invariantSubspace`.

## Formalization Notes

- Bottom-right diagonal sign in `\eqref{eq:li}` (`lmsd2.tex:300`, `arXiv:2308.15145v2`):
  the proof of Proposition 1 displays the `(m, m)` diagonal entry of the
  transition matrix between `[g₁  g₂  …  gₘ]` and `[g₁  A g₁  …  A^{m-1} g₁]` as
  `(-1)^m ∏_{i=1}^{m-1} β_i`. Since the `(k, k)` diagonal entry (in 1-based indexing
  `k = 1, …, m`) is the coefficient of `A^{k-1}` in `∏_{i=1}^{k-1} (I - β_i A)`, the exact
  entry is `(-1)^{k-1} ∏_{i=1}^{k-1} β_i`, giving `(-1)^{m-1} ∏_{i=1}^{m-1} β_i` in the
  `(m, m)` position (consistent with `1, -β₁, β₁ β₂` for `k = 1, 2, 3`). The determinant up to
  sign and Proposition 1 are unaffected; a positive-definite `n = 2, m = 2` counterexample is
  formalized in `eq_li_last_diag_sign_counterexample`.
-/

public section

namespace Papers.arxiv_2308_15145

open Matrix Polynomial

/-! ### 1. Courant–Fischer Subspace Monotonicity (`lmsd2.tex:268-274`) -/

private lemma norm_toLp_sq_eq_dotProduct {n : ℕ} (v : Fin n → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self]

private lemma dotProduct_self_of_norm_eq_one {n : ℕ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : ‖z‖ = 1) : z.ofLp ⬝ᵥ z.ofLp = 1 := by
  have hsq := norm_toLp_sq_eq_dotProduct z.ofLp
  rwa [WithLp.toLp_ofLp, hz, one_pow, eq_comm] at hsq

private lemma ofLp_ne_zero_of_norm_eq_one {n : ℕ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : ‖z‖ = 1) : z.ofLp ≠ 0 := fun h ↦ by
  have h0 : z = 0 := WithLp.ofLp_injective 2 (by simpa only [WithLp.ofLp_zero] using h)
  rw [h0, norm_zero] at hz; norm_num at hz

private lemma rayleighQuotient_set_eq_unitSphere {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Submodule ℝ (Fin n → ℝ)) :
    {r : ℝ | ∃ x ∈ V, x ≠ 0 ∧ Matrix.rayleighQuotient A x = r} =
      {r : ℝ | ∃ z : EuclideanSpace ℝ (Fin n),
        z.ofLp ∈ V ∧ ‖z‖ = 1 ∧ z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = r} := by
  ext r; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨x, hxV, hx0, hr⟩
    set xe : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    have hnorm : ‖xe‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦
      hx0 (by simpa only [xe, WithLp.toLp_eq_zero] using h)
    set z : EuclideanSpace ℝ (Fin n) := ‖xe‖⁻¹ • xe
    have hz1 : ‖z‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm]
    refine ⟨z, by simpa only [z, WithLp.ofLp_smul] using V.smul_mem ‖xe‖⁻¹ hxV, hz1, ?_⟩
    have hsmul := Matrix.rayleighQuotient_smul A (inv_ne_zero hnorm) x
    change Matrix.rayleighQuotient A z.ofLp = Matrix.rayleighQuotient A x at hsmul
    rw [Matrix.rayleighQuotient_def, dotProduct_self_of_norm_eq_one hz1, div_one] at hsmul
    exact hsmul.trans hr
  · rintro ⟨z, hzV, hz1, hr⟩
    refine ⟨z.ofLp, hzV, ofLp_ne_zero_of_norm_eq_one hz1, ?_⟩
    rw [Matrix.rayleighQuotient_def, dotProduct_self_of_norm_eq_one hz1, div_one]
    exact hr

/-- Supremum of the Rayleigh quotient of `A` on nonzero vectors of `V` in unit-sphere form. -/
theorem subspaceSupNonZero_rayleighQuotient_eq_unitSphere {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Submodule ℝ (Fin n → ℝ)) :
    Matrix.subspaceSupNonZero (Matrix.rayleighQuotient A) V = sSup {r : ℝ | ∃ z :
      EuclideanSpace ℝ (Fin n), z.ofLp ∈ V ∧ ‖z‖ = 1 ∧ z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = r} := by
  rw [Matrix.subspaceSupNonZero_def, rayleighQuotient_set_eq_unitSphere]

/-- Infimum of the Rayleigh quotient of `A` on nonzero vectors of `V` in unit-sphere form. -/
theorem subspaceInfNonZero_rayleighQuotient_eq_unitSphere {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Submodule ℝ (Fin n → ℝ)) :
    Matrix.subspaceInfNonZero (Matrix.rayleighQuotient A) V = sInf {r : ℝ | ∃ z :
      EuclideanSpace ℝ (Fin n), z.ofLp ∈ V ∧ ‖z‖ = 1 ∧ z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = r} := by
  rw [Matrix.subspaceInfNonZero_def, rayleighQuotient_set_eq_unitSphere]

private lemma exists_rayleighQuotient_eq_eigenvaluesInc {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hH : A.IsHermitian) (k : Fin (Fintype.card (Fin n))) :
    ∃ x : Fin n → ℝ, x ≠ 0 ∧ Matrix.rayleighQuotient A x = hH.eigenvaluesInc k := by
  let j : Fin n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) k.rev
  let u : EuclideanSpace ℝ (Fin n) := hH.eigenvectorBasis j
  have hu1 : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
  refine ⟨u.ofLp, ofLp_ne_zero_of_norm_eq_one hu1, ?_⟩
  rw [Matrix.rayleighQuotient_def, hH.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul,
    dotProduct_self_of_norm_eq_one hu1, mul_one, div_one]
  dsimp only [Matrix.IsHermitian.eigenvalues]
  rw [Equiv.symm_apply_apply, Matrix.IsHermitian.eigenvaluesInc_def]

/-- The global supremum of `rayleighQuotient A` for real symmetric `A` equals `λ_n(A)`. -/
theorem subspaceSupNonZero_rayleighQuotient_top_eq_eigenvaluesInc_last {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    Matrix.subspaceSupNonZero (Matrix.rayleighQuotient A) ⊤ = (Matrix.isHermitian_iff_isSymm.mpr
      hA).eigenvaluesInc ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  obtain ⟨x, hx0, hrx⟩ := exists_rayleighQuotient_eq_eigenvaluesInc hH
    ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  rw [Matrix.subspaceSupNonZero_def]
  refine le_antisymm (csSup_le ⟨_, x, Submodule.mem_top, hx0, rfl⟩ ?_)
    (le_csSup (hH.bddAbove_rayleighQuotient ⊤) ⟨x, Submodule.mem_top, hx0, hrx⟩)
  rintro _ ⟨y, -, hy0, hr⟩; exact hr ▸ hH.rayleighQuotient_le_eigenvaluesInc_last hy0

/-- The global infimum of `rayleighQuotient A` for real symmetric `A` equals `λ_1(A)`. -/
theorem subspaceInfNonZero_rayleighQuotient_top_eq_eigenvaluesInc_zero {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    Matrix.subspaceInfNonZero (Matrix.rayleighQuotient A) ⊤ =
      (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  obtain ⟨x, hx0, hrx⟩ := exists_rayleighQuotient_eq_eigenvaluesInc hH ⟨0, Fintype.card_pos⟩
  rw [Matrix.subspaceInfNonZero_def]
  refine le_antisymm (csInf_le (hH.bddBelow_rayleighQuotient ⊤) ⟨x, Submodule.mem_top, hx0, hrx⟩)
    (le_csInf ⟨_, x, Submodule.mem_top, hx0, rfl⟩ ?_)
  rintro _ ⟨y, -, hy0, hr⟩; exact hr ▸ hH.eigenvaluesInc_zero_le_rayleighQuotient hy0

/-- **Courant–Fischer subspace monotonicity (supremum)** (`lmsd2.tex:269-271`). -/
theorem courantFischer_subspaceSup_mono {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {V W : Submodule ℝ (Fin n → ℝ)} (hVW : V ≤ W) (hV : ∃ v ∈ V, v ≠ 0) :
    Matrix.subspaceSupNonZero (Matrix.rayleighQuotient A) V ≤
        Matrix.subspaceSupNonZero (Matrix.rayleighQuotient A) W ∧
      Matrix.subspaceSupNonZero (Matrix.rayleighQuotient A) W ≤
        Matrix.subspaceSupNonZero (Matrix.rayleighQuotient A) ⊤ ∧
      Matrix.subspaceSupNonZero (Matrix.rayleighQuotient A) ⊤ =
        (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvaluesInc
          ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  obtain ⟨v, hvV, hv0⟩ := hV
  refine ⟨?_, ?_, subspaceSupNonZero_rayleighQuotient_top_eq_eigenvaluesInc_last hA⟩ <;>
    rw [Matrix.subspaceSupNonZero_def, Matrix.subspaceSupNonZero_def]
  · exact csSup_le_csSup (hH.bddAbove_rayleighQuotient W) ⟨_, v, hvV, hv0, rfl⟩
      fun _ ⟨x, hxV, hx0, hr⟩ ↦ ⟨x, hVW hxV, hx0, hr⟩
  · exact csSup_le_csSup (hH.bddAbove_rayleighQuotient ⊤) ⟨_, v, hVW hvV, hv0, rfl⟩
      fun _ ⟨x, _, hx0, hr⟩ ↦ ⟨x, Submodule.mem_top, hx0, hr⟩

/-- Unit-sphere form of `courantFischer_subspaceSup_mono` on `EuclideanSpace ℝ (Fin n)`. -/
theorem courantFischer_unitSphere_sup_mono {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {V W : Submodule ℝ (Fin n → ℝ)} (hVW : V ≤ W) (hV : ∃ v ∈ V, v ≠ 0) :
    sSup {r : ℝ | ∃ z : EuclideanSpace ℝ (Fin n), z.ofLp ∈ V ∧ ‖z‖ = 1 ∧
        z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = r} ≤
      sSup {r : ℝ | ∃ z : EuclideanSpace ℝ (Fin n), z.ofLp ∈ W ∧ ‖z‖ = 1 ∧
        z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = r} ∧
    sSup {r : ℝ | ∃ z : EuclideanSpace ℝ (Fin n), z.ofLp ∈ W ∧ ‖z‖ = 1 ∧
        z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = r} ≤
      sSup {r : ℝ | ∃ z : EuclideanSpace ℝ (Fin n), ‖z‖ = 1 ∧ z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = r} ∧
    sSup {r : ℝ | ∃ z : EuclideanSpace ℝ (Fin n), ‖z‖ = 1 ∧ z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = r} =
      (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvaluesInc
        ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  simpa only [subspaceSupNonZero_rayleighQuotient_eq_unitSphere, Submodule.mem_top, true_and] using
    courantFischer_subspaceSup_mono hA hVW hV

/-- **Courant–Fischer subspace monotonicity (infimum)** (`lmsd2.tex:273-274`). -/
theorem courantFischer_subspaceInf_mono {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {V W : Submodule ℝ (Fin n → ℝ)} (hVW : V ≤ W) (hV : ∃ v ∈ V, v ≠ 0) :
    (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvaluesInc ⟨0, Fintype.card_pos⟩ =
        Matrix.subspaceInfNonZero (Matrix.rayleighQuotient A) ⊤ ∧
      Matrix.subspaceInfNonZero (Matrix.rayleighQuotient A) ⊤ ≤
        Matrix.subspaceInfNonZero (Matrix.rayleighQuotient A) W ∧
      Matrix.subspaceInfNonZero (Matrix.rayleighQuotient A) W ≤
        Matrix.subspaceInfNonZero (Matrix.rayleighQuotient A) V := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  obtain ⟨v, hvV, hv0⟩ := hV
  refine ⟨(subspaceInfNonZero_rayleighQuotient_top_eq_eigenvaluesInc_zero hA).symm, ?_, ?_⟩ <;>
    rw [Matrix.subspaceInfNonZero_def, Matrix.subspaceInfNonZero_def]
  · exact csInf_le_csInf (hH.bddBelow_rayleighQuotient ⊤) ⟨_, v, hVW hvV, hv0, rfl⟩
      fun _ ⟨x, _, hx0, hr⟩ ↦ ⟨x, Submodule.mem_top, hx0, hr⟩
  · exact csInf_le_csInf (hH.bddBelow_rayleighQuotient W) ⟨_, v, hvV, hv0, rfl⟩
      fun _ ⟨x, hxV, hx0, hr⟩ ↦ ⟨x, hVW hxV, hx0, hr⟩

/-- Unit-sphere form of `courantFischer_subspaceInf_mono` on `EuclideanSpace ℝ (Fin n)`. -/
theorem courantFischer_unitSphere_inf_mono {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {V W : Submodule ℝ (Fin n → ℝ)} (hVW : V ≤ W) (hV : ∃ v ∈ V, v ≠ 0) :
    (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvaluesInc ⟨0, Fintype.card_pos⟩ =
        sInf {r : ℝ | ∃ z : EuclideanSpace ℝ (Fin n), ‖z‖ = 1 ∧ z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = r} ∧
      sInf {r : ℝ | ∃ z : EuclideanSpace ℝ (Fin n), ‖z‖ = 1 ∧ z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = r} ≤
        sInf {r : ℝ | ∃ z : EuclideanSpace ℝ (Fin n), z.ofLp ∈ W ∧ ‖z‖ = 1 ∧
          z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = r} ∧
      sInf {r : ℝ | ∃ z : EuclideanSpace ℝ (Fin n), z.ofLp ∈ W ∧ ‖z‖ = 1 ∧
          z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = r} ≤
        sInf {r : ℝ | ∃ z : EuclideanSpace ℝ (Fin n), z.ofLp ∈ V ∧ ‖z‖ = 1 ∧
          z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = r} := by
  simpa only [subspaceInfNonZero_rayleighQuotient_eq_unitSphere, Submodule.mem_top, true_and] using
    courantFischer_subspaceInf_mono hA hVW hV

/-! ### 2. Matrix Krylov Subspace and Recursive Gradient Formula (`lmsd2.tex:276-283`) -/

/-- The order-`m` matrix Krylov subspace `𝒦_m(A, v) = span {v, A v, …, A^{m-1} v}`. -/
def matrixKrylovSubspace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (m : ℕ) :
    Submodule ℝ (Fin n → ℝ) :=
  Module.End.krylovSubspace A.mulVecLin v m
theorem matrixKrylovSubspace_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (m : ℕ) :
    matrixKrylovSubspace A v m = Module.End.krylovSubspace A.mulVecLin v m := by rfl

/-- Iterating `A.mulVecLin` `k` times agrees with multiplying by `A ^ k`. -/
theorem mulVecLin_pow_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (v : Fin n → ℝ) :
    (A.mulVecLin ^ k) v = (A ^ k) *ᵥ v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, Matrix.mulVecLin_apply, ih, pow_succ', mulVec_mulVec]

/-- Evaluating a polynomial `p : ℝ[X]` at `A.mulVecLin` agrees with `(aeval A p) *ᵥ v`. -/
theorem aeval_mulVecLin_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ[X]) (v : Fin n → ℝ) :
    Polynomial.aeval A.mulVecLin p v = (Polynomial.aeval A p) *ᵥ v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, add_mulVec, hp, hq]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, LinearMap.smul_apply, smul_mulVec, mulVecLin_pow_apply]

/-- Finite-spanning characterization `𝒦_m(A, v) = span {A^k v | k < m}`. -/
@[simp] theorem matrixKrylovSubspace_eq_span {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (m : ℕ) :
    matrixKrylovSubspace A v m =
      Submodule.span ℝ (Set.range fun k : Fin m ↦ (A ^ (k : ℕ)) *ᵥ v) := by
  rw [matrixKrylovSubspace_def, Module.End.krylovSubspace_def]
  congr 1; ext x; simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, (mulVecLin_pow_apply A j v).symm.trans hx⟩,
    fun ⟨k, hk⟩ ↦ ⟨k.1, k.2, (mulVecLin_pow_apply A k.1 v).trans hk⟩⟩

/-- Image-over-`Set.univ` variant of `matrixKrylovSubspace_eq_span`. -/
theorem matrixKrylovSubspace_eq_span_image {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (m : ℕ) :
    matrixKrylovSubspace A v m =
      Submodule.span ℝ ((fun k : Fin m ↦ (A ^ (k : ℕ)) *ᵥ v) '' Set.univ) := by
  rw [matrixKrylovSubspace_eq_span, Set.image_univ]

/-- Polynomial membership characterization of `matrixKrylovSubspace`. -/
theorem mem_matrixKrylovSubspace_iff_exists_degreeLT {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {v x : Fin n → ℝ} {m : ℕ} : x ∈ matrixKrylovSubspace A v m ↔
      ∃ p ∈ Polynomial.degreeLT ℝ m, (Polynomial.aeval A p) *ᵥ v = x := by
  rw [matrixKrylovSubspace_def, Module.End.mem_krylovSubspace_iff_exists_degreeLT]
  simp_rw [aeval_mulVecLin_apply]

/-- Every power `(A ^ j) *ᵥ v` with `j < m` lies in `matrixKrylovSubspace A v m`. -/
theorem pow_mulVec_mem_matrixKrylovSubspace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    {j m : ℕ} (hj : j < m) : (A ^ j) *ᵥ v ∈ matrixKrylovSubspace A v m := by
  rw [matrixKrylovSubspace_eq_span]; exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩

/-- The gradient transition polynomial `∏_{i < k} (1 - βᵢ X)` over `ℝ[X]`. -/
noncomputable def gradientTransitionPoly {m : ℕ} (β : Fin m → ℝ) (k : ℕ) : ℝ[X] :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k), (1 - Polynomial.C (β i) * Polynomial.X)
theorem gradientTransitionPoly_def {m : ℕ} (β : Fin m → ℝ) (k : ℕ) : gradientTransitionPoly β k =
    ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k),
      (1 - Polynomial.C (β i) * Polynomial.X) := by rfl
@[simp] theorem gradientTransitionPoly_zero {m : ℕ} (β : Fin m → ℝ) :
    gradientTransitionPoly β 0 = 1 := by simp [gradientTransitionPoly_def]

theorem gradientTransitionPoly_succ {m : ℕ} (β : Fin m → ℝ) {k : ℕ} (hk : k < m) :
    gradientTransitionPoly β (k + 1) =
      (1 - Polynomial.C (β ⟨k, hk⟩) * Polynomial.X) * gradientTransitionPoly β k := by
  have hfilt : (Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k + 1)) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [gradientTransitionPoly_def, hfilt, Finset.prod_insert (by simp), ← gradientTransitionPoly_def]

private lemma card_filter_lt_eq {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k)).card = k := by
  calc (Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k)).card
      = (Finset.range k).card := Finset.card_bij (fun i _ ↦ (i : ℕ))
          (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun t ht ↦ ⟨⟨t, lt_of_lt_of_le (Finset.mem_range.mp ht) hk⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)
    _ = k := Finset.card_range k

private lemma card_filter_lt_le {m k : ℕ} :
    (Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k)).card ≤ k := by
  by_cases hk : k ≤ m
  · exact (card_filter_lt_eq hk).le
  · exact (Finset.card_filter_le _ _).trans ((Finset.card_fin m).le.trans (Nat.le_of_not_ge hk))

/-- Degree bound `(gradientTransitionPoly β k).natDegree ≤ k`. -/
theorem natDegree_gradientTransitionPoly_le {m : ℕ} (β : Fin m → ℝ) (k : ℕ) :
    (gradientTransitionPoly β k).natDegree ≤ k := by
  let f : Fin m → ℝ[X] := fun i ↦ 1 - Polynomial.C (β i) * Polynomial.X
  have h1 : ∀ i : Fin m, (f i).natDegree ≤ 1 := fun i ↦ (Polynomial.natDegree_sub_le _ _).trans
    (max_le (by simp) (by simpa using Polynomial.natDegree_C_mul_X_pow_le (β i) 1))
  calc (gradientTransitionPoly β k).natDegree
      ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k), (f i).natDegree :=
        Polynomial.natDegree_prod_le _ f
    _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k), (1 : ℕ) :=
        Finset.sum_le_sum fun i _ ↦ h1 i
    _ = (Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k)).card := by simp
    _ ≤ k := card_filter_lt_le

@[simp] theorem coeff_zero_gradientTransitionPoly {m : ℕ} (β : Fin m → ℝ) (k : ℕ) :
    (gradientTransitionPoly β k).coeff 0 = 1 := by
  rw [gradientTransitionPoly_def, Polynomial.coeff_zero_prod]
  exact Finset.prod_eq_one fun i _ ↦ by
    rw [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_zero, mul_zero, sub_zero]

/-- `gradientTransitionPoly β k` is always nonzero. -/
theorem gradientTransitionPoly_ne_zero {m : ℕ} (β : Fin m → ℝ) (k : ℕ) :
    gradientTransitionPoly β k ≠ 0 := fun h ↦ by
  have hc := congr_arg (fun p : ℝ[X] ↦ p.coeff 0) h
  rw [coeff_zero_gradientTransitionPoly, Polynomial.coeff_zero] at hc; exact one_ne_zero hc

/-- Any `gradientTransitionPoly β k` with `k < M` lies in `Polynomial.degreeLT ℝ M`. -/
theorem gradientTransitionPoly_mem_degreeLT {m : ℕ} (β : Fin m → ℝ) {k M : ℕ} (hk : k < M) :
    gradientTransitionPoly β k ∈ Polynomial.degreeLT ℝ M := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree (gradientTransitionPoly_ne_zero β k)]
  exact WithBot.coe_lt_coe.mpr ((natDegree_gradientTransitionPoly_le β k).trans_lt hk)

/-- The matrix factors `1 - a • A` and `1 - b • A` commute pairwise. -/
theorem commute_one_sub_smul_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) :
    Commute ((1 : Matrix (Fin n) (Fin n) ℝ) - a • A)
      ((1 : Matrix (Fin n) (Fin n) ℝ) - b • A) := by
  have hev : ∀ r : ℝ, Polynomial.aeval A ((1 : ℝ[X]) - Polynomial.C r * Polynomial.X) =
      (1 : Matrix (Fin n) (Fin n) ℝ) - r • A := fun r ↦ by
    simp only [map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [← hev a, ← hev b]; exact (Commute.all _ _).map (Polynomial.aeval A)

/-- Evaluating `gradientTransitionPoly β k` at `A` gives the `Finset.noncommProd` of
`1 - β i • A`. -/
theorem aeval_gradientTransitionPoly_eq_noncommProd {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (β : Fin m → ℝ) (k : ℕ) :
    Polynomial.aeval A (gradientTransitionPoly β k) =
      (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < k).noncommProd
        (fun i ↦ (1 : Matrix (Fin n) (Fin n) ℝ) - β i • A)
        (fun _ _ _ _ _ ↦ commute_one_sub_smul_matrix A _ _) := by
  rw [gradientTransitionPoly_def, ← Finset.noncommProd_eq_prod]
  refine (Finset.map_noncommProd _ (fun i ↦ (1 : ℝ[X]) - Polynomial.C (β i) * Polynomial.X)
    (fun _ _ _ _ _ ↦ Commute.all _ _)
    (Polynomial.aeval A : ℝ[X] →ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ)).trans
    (Finset.noncommProd_congr rfl (fun i _ ↦ ?_) _)
  simp only [map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- The ordered `List.ofFn` product of `1 - β i • A` agrees with `Finset.noncommProd`. -/
theorem listProd_one_sub_smul_eq_noncommProd {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (β : Fin m → ℝ) {k : ℕ} (hk : k ≤ m) :
    (List.ofFn fun i : Fin k ↦
        (1 : Matrix (Fin n) (Fin n) ℝ) - β ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ • A).prod =
      (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < k).noncommProd
        (fun i ↦ (1 : Matrix (Fin n) (Fin n) ℝ) - β i • A)
        (fun _ _ _ _ _ ↦ commute_one_sub_smul_matrix A _ _) := by
  rw [← aeval_gradientTransitionPoly_eq_noncommProd]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ', List.prod_concat]
    have hih : (List.ofFn fun i : Fin k ↦ (1 : Matrix (Fin n) (Fin n) ℝ) -
        β ⟨(i.castSucc : Fin (k + 1)).1, Nat.lt_of_lt_of_le i.castSucc.2 hk⟩ • A).prod =
        Polynomial.aeval A (gradientTransitionPoly β k) := ih (Nat.le_of_succ_le hk)
    rw [hih, gradientTransitionPoly_succ β hk, map_mul, map_sub, map_one, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul]
    have hcomm : Commute (Polynomial.aeval A (gradientTransitionPoly β k))
        ((1 : Matrix (Fin n) (Fin n) ℝ) - β ⟨k, hk⟩ • A) := by
      rw [aeval_gradientTransitionPoly_eq_noncommProd]
      exact (Finset.noncommProd_commute _ _ _ _ fun _ _ ↦ commute_one_sub_smul_matrix A _ _).symm
    exact hcomm.eq

/-- Recursive gradient formula `\eqref{eq:recursivegrad}` (`lmsd2.tex:278`) via `aeval`. -/
theorem grad_eq_aeval_gradientTransitionPoly_mulVec {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin (m + 1) → Fin n → ℝ} {β : Fin m → ℝ} (hchain : IsQuadGradientChain A g β)
    (k : Fin (m + 1)) : g k = (Polynomial.aeval A (gradientTransitionPoly β (k : ℕ))) *ᵥ g 0 := by
  rw [isQuadGradientChain_iff] at hchain; obtain ⟨kval, hklt⟩ := k; dsimp only
  induction kval with
  | zero =>
    change g 0 = (Polynomial.aeval A (gradientTransitionPoly β 0)) *ᵥ g 0
    rw [gradientTransitionPoly_zero, map_one, one_mulVec]
  | succ j ih =>
    have hjlt : j < m := by omega
    let jfin : Fin m := ⟨j, hjlt⟩
    change g jfin.succ = _
    rw [hchain jfin, show g jfin.castSucc = g ⟨j, Nat.lt_succ_of_lt hjlt⟩ from rfl,
      ih (Nat.lt_succ_of_lt hjlt), gradientTransitionPoly_succ β hjlt, map_mul, ← mulVec_mulVec,
      map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, sub_mulVec, one_mulVec, smul_mulVec]

/-- Recursive gradient formula `\eqref{eq:recursivegrad}` in `Finset.noncommProd` form. -/
theorem grad_eq_noncommProd_mulVec {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin (m + 1) → Fin n → ℝ} {β : Fin m → ℝ} (hchain : IsQuadGradientChain A g β)
    (k : Fin (m + 1)) :
    g k = ((Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < (k : ℕ)).noncommProd
        (fun i ↦ (1 : Matrix (Fin n) (Fin n) ℝ) - β i • A)
        (fun _ _ _ _ _ ↦ commute_one_sub_smul_matrix A _ _)) *ᵥ g 0 := by
  rw [grad_eq_aeval_gradientTransitionPoly_mulVec hchain k,
    aeval_gradientTransitionPoly_eq_noncommProd]

/-- Recursive gradient formula `\eqref{eq:recursivegrad}` in ordered `List.prod` form. -/
theorem grad_eq_listProd_mulVec {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin (m + 1) → Fin n → ℝ} {β : Fin m → ℝ} (hchain : IsQuadGradientChain A g β)
    (k : Fin (m + 1)) :
    g k = (List.ofFn fun i : Fin (k : ℕ) ↦ (1 : Matrix (Fin n) (Fin n) ℝ) -
        β ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ k.2)⟩ • A).prod *ᵥ g 0 := by
  rw [grad_eq_noncommProd_mulVec hchain k,
    listProd_one_sub_smul_eq_noncommProd A β (Nat.le_of_lt_succ k.2)]

/-- Each stored gradient `g k.castSucc` (`k : Fin m`) lies in `matrixKrylovSubspace A (g 0) m`. -/
theorem grad_castSucc_mem_matrixKrylovSubspace {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin (m + 1) → Fin n → ℝ} {β : Fin m → ℝ} (hchain : IsQuadGradientChain A g β)
    (k : Fin m) : g k.castSucc ∈ matrixKrylovSubspace A (g 0) m :=
  mem_matrixKrylovSubspace_iff_exists_degreeLT.mpr
    ⟨gradientTransitionPoly β (k : ℕ), gradientTransitionPoly_mem_degreeLT β k.isLt,
      (grad_eq_aeval_gradientTransitionPoly_mulVec hchain k.castSucc).symm⟩

/-- Every gradient `g k` (`k : Fin (m + 1)`) lies in `matrixKrylovSubspace A (g 0) (m + 1)`. -/
theorem grad_mem_matrixKrylovSubspace_succ {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin (m + 1) → Fin n → ℝ} {β : Fin m → ℝ} (hchain : IsQuadGradientChain A g β)
    (k : Fin (m + 1)) : g k ∈ matrixKrylovSubspace A (g 0) (m + 1) :=
  mem_matrixKrylovSubspace_iff_exists_degreeLT.mpr
    ⟨gradientTransitionPoly β (k : ℕ), gradientTransitionPoly_mem_degreeLT β k.isLt,
      (grad_eq_aeval_gradientTransitionPoly_mulVec hchain k).symm⟩

/-! ### 3. Proposition 1, Transition Matrix `\eqref{eq:li}`, and Errata Counterexample -/

/-- The invariant-subspace hypothesis of Proposition 1 (`lmsd2.tex:287-288`) is equivalent to
linear independence of `v, A v, …, A^{m-1} v`. -/
theorem invariantSubspace_iff_linearIndependent_krylov {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    (∀ U : Submodule ℝ (Fin n → ℝ), U.map A.mulVecLin ≤ U → v ∈ U → m ≤ Module.finrank ℝ U) ↔
      LinearIndependent ℝ (fun k : Fin m ↦ (A ^ (k : ℕ)) *ᵥ v) := by
  constructor
  · intro hinv
    let f : Module.End ℝ (Fin n → ℝ) := A.mulVecLin
    set K : Submodule ℝ (Fin n → ℝ) := Module.End.krylovSubmodule f v
    have hKinv : K ∈ f.invtSubmodule := Module.End.krylovSubmodule_mem_invtSubmodule f v
    have hmK : m ≤ Module.finrank ℝ K := hinv K
      ((Module.End.mem_invtSubmodule_iff_map_le f).mp hKinv)
      (Module.End.mem_krylovSubmodule_self f v)
    let fK : Module.End ℝ K := f.restrict hKinv
    let v₀ : K := ⟨v, Module.End.mem_krylovSubmodule_self f v⟩
    have hpow : ∀ j : ℕ, ((fK ^ j) v₀ : Fin n → ℝ) = (f ^ j) v := fun j ↦ by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]; exact congrArg f ih
    have hcyc : fK.IsCyclicVector v₀ := by
      rw [Module.End.isCyclicVector_def, eq_top_iff]; rintro ⟨x, hx⟩ -
      have hmap : (fK.krylovSubmodule v₀).map K.subtype = K :=
        Module.End.map_krylovSubmodule_of_intertwine (by ext; rfl) v₀
      rcases Submodule.mem_map.mp (hmap.symm ▸ hx) with ⟨y, hy, hyx⟩
      exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy
    have hli_d : LinearIndependent ℝ (fun i : Fin (Module.finrank ℝ K) ↦ (f ^ i.1) v) := by
      convert hcyc.krylovBasis.linearIndependent.map' K.subtype (Submodule.ker_subtype K) using 1
      ext i r; simp only [Function.comp_apply, Submodule.coe_subtype,
        Module.End.IsCyclicVector.krylovBasis_apply]; exact congrFun (hpow i.1).symm r
    simpa only [Function.comp_def, Fin.val_castLE, f, mulVecLin_pow_apply] using
      hli_d.comp (Fin.castLE hmK) (Fin.castLE_injective hmK)
  · intro hli U hUinv hvU
    have hmem : ∀ k : ℕ, (A ^ k) *ᵥ v ∈ U := fun k ↦ Nat.rec (by simpa using hvU)
      (fun k ih ↦ by rw [pow_succ', ← mulVec_mulVec]; exact hUinv ⟨(A ^ k) *ᵥ v, ih, rfl⟩) k
    have hsub : matrixKrylovSubspace A v m ≤ U := by
      rw [matrixKrylovSubspace_eq_span, Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hmem k.1
    have hfin : Module.finrank ℝ (matrixKrylovSubspace A v m) = m := by
      rw [matrixKrylovSubspace_eq_span, finrank_span_eq_card hli, Fintype.card_fin]
    exact hfin ▸ Submodule.finrank_mono hsub

/-- Under the invariant-subspace condition of Proposition 1, `𝒦_m(A, v)` has dimension `m`. -/
theorem finrank_matrixKrylovSubspace_eq_of_invariantSubspace {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ} (hinv : ∀ U : Submodule ℝ (Fin n → ℝ),
      U.map A.mulVecLin ≤ U → v ∈ U → m ≤ Module.finrank ℝ U) :
    Module.finrank ℝ (matrixKrylovSubspace A v m) = m := by
  rw [matrixKrylovSubspace_eq_span,
    finrank_span_eq_card ((invariantSubspace_iff_linearIndependent_krylov A v).mp hinv),
    Fintype.card_fin]

/-- The `n × m` Krylov basis matrix `[v  A v  …  A^{m-1} v]`. -/
def krylovBasisMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (m : ℕ) :
    Matrix (Fin n) (Fin m) ℝ := Matrix.of fun (i : Fin n) (j : Fin m) ↦ ((A ^ (j : ℕ)) *ᵥ v) i
theorem krylovBasisMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (m : ℕ) :
    krylovBasisMatrix A v m =
      Matrix.of fun (i : Fin n) (j : Fin m) ↦ ((A ^ (j : ℕ)) *ᵥ v) i := by rfl
@[simp] theorem krylovBasisMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (m : ℕ) (i : Fin n) (j : Fin m) : krylovBasisMatrix A v m i j = ((A ^ (j : ℕ)) *ᵥ v) i := by
  rfl
@[simp] theorem krylovBasisMatrix_col {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (m : ℕ) (j : Fin m) : (krylovBasisMatrix A v m).col j = (A ^ (j : ℕ)) *ᵥ v := by
  ext i; rw [Matrix.col_apply, krylovBasisMatrix_apply]

/-- The column space of `krylovBasisMatrix A v m` equals `matrixKrylovSubspace A v m`. -/
theorem range_mulVecLin_krylovBasisMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (m : ℕ) : LinearMap.range (krylovBasisMatrix A v m).mulVecLin = matrixKrylovSubspace A v m := by
  rw [Matrix.range_mulVecLin, matrixKrylovSubspace_eq_span,
    show (krylovBasisMatrix A v m).col = fun k : Fin m ↦ (A ^ (k : ℕ)) *ᵥ v from
      funext (krylovBasisMatrix_col A v m)]

/-- The `m × m` upper-triangular polynomial-coefficient transition matrix `M` in `\eqref{eq:li}`. -/
noncomputable def krylovTransitionMatrix {m : ℕ} (β : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun (i j : Fin m) ↦ (gradientTransitionPoly β (j : ℕ)).coeff (i : ℕ)
theorem krylovTransitionMatrix_def {m : ℕ} (β : Fin m → ℝ) : krylovTransitionMatrix β =
    Matrix.of fun (i j : Fin m) ↦ (gradientTransitionPoly β (j : ℕ)).coeff (i : ℕ) := by rfl
@[simp] theorem krylovTransitionMatrix_apply {m : ℕ} (β : Fin m → ℝ) (i j : Fin m) :
    krylovTransitionMatrix β i j = (gradientTransitionPoly β (j : ℕ)).coeff (i : ℕ) := by rfl

/-- Exact transition factorization `\eqref{eq:li}`: `G = [g₀  A g₀  …  A^{m-1} g₀] * M`. -/
theorem gradMatrix_eq_krylovBasisMatrix_mul_krylovTransitionMatrix {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {g : Fin (m + 1) → Fin n → ℝ} {β : Fin m → ℝ}
    (hchain : IsQuadGradientChain A g β) :
    gradMatrix g = krylovBasisMatrix A (g 0) m * krylovTransitionMatrix β := by
  ext r j; rw [gradMatrix_apply, grad_eq_aeval_gradientTransitionPoly_mulVec hchain j.castSucc]
  have hdeg : (gradientTransitionPoly β (j : ℕ)).natDegree < m :=
    (natDegree_gradientTransitionPoly_le β (j : ℕ)).trans_lt j.isLt
  rw [Fin.val_castSucc, Polynomial.as_sum_range_C_mul_X_pow' _ hdeg]
  simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.sum_mulVec,
    Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ← Fin.sum_univ_eq_sum_range, Matrix.mul_apply, krylovBasisMatrix_apply,
    krylovTransitionMatrix_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- `krylovTransitionMatrix β` is upper triangular. -/
theorem isUpperTriangular_krylovTransitionMatrix {m : ℕ} (β : Fin m → ℝ) :
    (krylovTransitionMatrix β).IsUpperTriangular := fun _ j hij ↦
  Polynomial.coeff_eq_zero_of_natDegree_lt
    ((natDegree_gradientTransitionPoly_le β (j : ℕ)).trans_lt hij)

/-- Exact diagonal entries `(krylovTransitionMatrix β) k k = (-1)^k ∏_{i < k} βᵢ`. -/
theorem krylovTransitionMatrix_diag {m : ℕ} (β : Fin m → ℝ) (k : Fin m) :
    krylovTransitionMatrix β k k = (-1 : ℝ) ^ (k : ℕ) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < (k : ℕ)), β i := by
  rw [krylovTransitionMatrix_apply, gradientTransitionPoly_def]
  have hdeg : ∀ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < (k : ℕ)),
      (1 - Polynomial.C (β i) * Polynomial.X).natDegree ≤ 1 := fun i _ ↦
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simp) (by simpa using Polynomial.natDegree_C_mul_X_pow_le (β i) 1))
  have hcard : (Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < (k : ℕ))).card = (k : ℕ) :=
    card_filter_lt_eq k.isLt.le
  have hcoeff := Polynomial.coeff_prod_of_natDegree_le
    (s := Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < (k : ℕ)))
    (fun i ↦ 1 - Polynomial.C (β i) * Polynomial.X) 1 hdeg
  rw [hcard, mul_one] at hcoeff; rw [hcoeff]
  have hfac : ∀ i : Fin m, (1 - Polynomial.C (β i) * Polynomial.X).coeff 1 = (-1 : ℝ) * β i :=
    fun i ↦ by rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_one]; simp
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, hcard]

private lemma card_filter_gt_eq {m : ℕ} (i : Fin m) :
    (Finset.univ.filter (fun k : Fin m ↦ (i : ℕ) < (k : ℕ))).card = m - 1 - (i : ℕ) := by
  rw [show m - 1 - (i : ℕ) = (Finset.Ico ((i : ℕ) + 1) m).card by rw [Nat.card_Ico]; omega]
  exact Finset.card_bij (fun k _ ↦ (k : ℕ))
    (fun k hk ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun t ht ↦ ⟨⟨t, (Finset.mem_Ico.mp ht).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp ht).1⟩, rfl⟩)

private lemma prod_pow_neg_one_fin {m : ℕ} :
    ∏ k : Fin m, (-1 : ℝ) ^ (k : ℕ) = (-1 : ℝ) ^ (m * (m - 1) / 2) := by
  have hpow : ∀ s : Finset (Fin m), ∏ k ∈ s, (-1 : ℝ) ^ (k : ℕ) = (-1 : ℝ) ^ ∑ k ∈ s, (k : ℕ) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]
  rw [hpow Finset.univ, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) m, Finset.sum_range_id m]

/-- Exact determinant of `krylovTransitionMatrix β`. -/
theorem det_krylovTransitionMatrix {m : ℕ} (β : Fin m → ℝ) :
    (krylovTransitionMatrix β).det = (-1 : ℝ) ^ (m * (m - 1) / 2) *
      ∏ i : Fin m, (if (i : ℕ) + 1 < m then (β i) ^ (m - 1 - (i : ℕ)) else 1) := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_krylovTransitionMatrix β)]
  simp_rw [krylovTransitionMatrix_diag, Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) prod_pow_neg_one_fin ?_
  rw [show (∏ k : Fin m, ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < (k : ℕ)), β i) =
      ∏ k : Fin m, ∏ i : Fin m, (if (i : ℕ) < (k : ℕ) then β i else 1) from
    Finset.prod_congr rfl fun k _ ↦ Finset.prod_filter _ β, Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [(Finset.prod_filter (fun k : Fin m ↦ (i : ℕ) < (k : ℕ)) (fun _ ↦ β i)).symm,
    Finset.prod_const, card_filter_gt_eq i]
  split_ifs with hlt; · rfl
  have := i.isLt; rw [show m - 1 - (i : ℕ) = 0 by omega, pow_zero]

/-- `krylovTransitionMatrix β` has nonzero determinant iff `β i ≠ 0` for all `i + 1 < m`. -/
theorem det_krylovTransitionMatrix_ne_zero_iff {m : ℕ} (β : Fin m → ℝ) :
    (krylovTransitionMatrix β).det ≠ 0 ↔ ∀ i : Fin m, (i : ℕ) + 1 < m → β i ≠ 0 := by
  rw [det_krylovTransitionMatrix, mul_ne_zero_iff,
    and_iff_right (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)), Finset.prod_ne_zero_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i _ ↦ ?_⟩
  · have hfac := h i (Finset.mem_univ i)
    rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hi).elim] at hfac
    exact (pow_ne_zero_iff (by omega)).mp hfac
  · split_ifs with hi; exacts [pow_ne_zero _ (h i hi), one_ne_zero]

/-- `krylovTransitionMatrix β` is invertible iff `β i ≠ 0` for all `i + 1 < m`. -/
theorem isUnit_krylovTransitionMatrix_iff {m : ℕ} (β : Fin m → ℝ) :
    IsUnit (krylovTransitionMatrix β) ↔ ∀ i : Fin m, (i : ℕ) + 1 < m → β i ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_krylovTransitionMatrix_ne_zero_iff]

private lemma linearIndependent_col_mul_of_isUnit {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hB : LinearIndependent ℝ B.col) (hM : IsUnit M) :
    LinearIndependent ℝ (B * M).col := by
  rw [← Matrix.mulVec_injective_iff] at hB ⊢
  simpa only [Function.comp_def, mulVec_mulVec] using
    hB.comp (Matrix.mulVec_injective_of_isUnit hM)

private lemma range_mulVecLin_mul_of_isUnit_right {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsUnit M) :
    LinearMap.range (B * M).mulVecLin = LinearMap.range B.mulVecLin := by
  have hMsurj : Function.Surjective M.mulVecLin := fun y ↦ ⟨M⁻¹ *ᵥ y, by
    rw [Matrix.mulVecLin_apply, mulVec_mulVec,
      Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM), one_mulVec]⟩
  rw [Matrix.mulVecLin_mul,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hMsurj)]

/-- **Proposition 1 (`\label{prop:li}`, `lmsd2.tex:286-304`)**: generalized from SPD `A` to any
square matrix `A`. If `g 0` lies in no `A`-invariant subspace of dimension `< m`,
`IsQuadGradientChain A g β`, and `β k ≠ 0` for `k + 1 < m`, then `g 0, …, g_{m-1}` are linearly
independent and span `matrixKrylovSubspace A (g 0) m`. -/
theorem prop_li_linearIndependent_gradients {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin (m + 1) → Fin n → ℝ} {β : Fin m → ℝ} (hinv : ∀ U : Submodule ℝ (Fin n → ℝ),
      U.map A.mulVecLin ≤ U → g 0 ∈ U → m ≤ Module.finrank ℝ U)
    (hchain : IsQuadGradientChain A g β) (hβ : ∀ k : Fin m, (k : ℕ) + 1 < m → β k ≠ 0) :
    LinearIndependent ℝ (fun k : Fin m ↦ g k.castSucc) ∧
      Submodule.span ℝ (Set.range fun k : Fin m ↦ g k.castSucc) =
        matrixKrylovSubspace A (g 0) m := by
  have hliK : LinearIndependent ℝ (krylovBasisMatrix A (g 0) m).col := by
    have hli := (invariantSubspace_iff_linearIndependent_krylov A (g 0)).mp hinv
    rwa [show (krylovBasisMatrix A (g 0) m).col = fun k : Fin m ↦ (A ^ (k : ℕ)) *ᵥ g 0 from
      funext (krylovBasisMatrix_col A (g 0) m)]
  have hunit : IsUnit (krylovTransitionMatrix β) := (isUnit_krylovTransitionMatrix_iff β).mpr hβ
  have hGcol : (gradMatrix g).col = fun k : Fin m ↦ g k.castSucc := by ext k i; simp
  have hGeq := gradMatrix_eq_krylovBasisMatrix_mul_krylovTransitionMatrix hchain
  refine ⟨?_, ?_⟩
  · rw [← hGcol, hGeq]; exact linearIndependent_col_mul_of_isUnit hliK hunit
  · rw [← hGcol, ← Matrix.range_mulVecLin, hGeq, range_mulVecLin_mul_of_isUnit_right hunit,
      range_mulVecLin_krylovBasisMatrix]

/-- Genuine SPD counterexample (`n = 2, m = 2`) showing that the bottom-right diagonal entry of the
transition matrix `M` in `\eqref{eq:li}` (`lmsd2.tex:300`) is `(-1)^(m-1) ∏ βᵢ`, not `(-1)^m ∏ βᵢ`.
-/
theorem eq_li_last_diag_sign_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let β : Fin 2 → ℝ := fun _ ↦ 1
    let g : Fin 3 → Fin 2 → ℝ := fun k ↦ match k with
      | 0 => ![1, 1] | 1 => ![0, -1] | 2 => ![0, 1]
    A.PosDef ∧
      (∀ U : Submodule ℝ (Fin 2 → ℝ), U.map A.mulVecLin ≤ U → g 0 ∈ U → 2 ≤ Module.finrank ℝ U) ∧
      IsQuadGradientChain A g β ∧ (∀ k : Fin 2, (k : ℕ) + 1 < 2 → β k ≠ 0) ∧
      (∃! M : Matrix (Fin 2) (Fin 2) ℝ, gradMatrix g = krylovBasisMatrix A (g 0) 2 * M) ∧
      ∀ M : Matrix (Fin 2) (Fin 2) ℝ, gradMatrix g = krylovBasisMatrix A (g 0) 2 * M →
        M 1 1 = -1 ∧ M 1 1 = (-1 : ℝ) ^ (2 - 1) * β 0 ∧ M 1 1 ≠ (-1 : ℝ) ^ 2 * β 0 := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let β : Fin 2 → ℝ := fun _ ↦ 1
  let g : Fin 3 → Fin 2 → ℝ := fun k ↦ match k with | 0 => ![1, 1] | 1 => ![0, -1] | 2 => ![0, 1]
  have hPos : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hinv : ∀ U : Submodule ℝ (Fin 2 → ℝ),
      U.map A.mulVecLin ≤ U → g 0 ∈ U → 2 ≤ Module.finrank ℝ U := by
    rw [invariantSubspace_iff_linearIndependent_krylov, Fintype.linearIndependent_iff]
    intro c hc; have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_mulVec, Fin.val_one, pow_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, A, g, Matrix.mulVec_diagonal,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    intro i; fin_cases i <;> assumption
  have hchain : IsQuadGradientChain A g β := by
    rw [isQuadGradientChain_iff]
    intro j; fin_cases j <;> ext i <;> fin_cases i <;>
      simp [A, β, g, Matrix.mulVec_diagonal] <;> norm_num
  have huniq : ∃! M : Matrix (Fin 2) (Fin 2) ℝ, gradMatrix g = krylovBasisMatrix A (g 0) 2 * M := by
    refine ⟨krylovTransitionMatrix β,
      gradMatrix_eq_krylovBasisMatrix_mul_krylovTransitionMatrix hchain, fun M hM ↦ ?_⟩
    have hKli : LinearIndependent ℝ (krylovBasisMatrix A (g 0) 2).col := by
      have hli := (invariantSubspace_iff_linearIndependent_krylov A (g 0)).mp hinv
      rwa [show (krylovBasisMatrix A (g 0) 2).col = fun k : Fin 2 ↦ (A ^ (k : ℕ)) *ᵥ g 0 from
        funext (krylovBasisMatrix_col A (g 0) 2)]
    have hKinj := Matrix.mulVec_injective_iff.mpr hKli
    have heq := hM.symm.trans (gradMatrix_eq_krylovBasisMatrix_mul_krylovTransitionMatrix hchain)
    ext i j; exact congrFun (hKinj (funext fun r ↦ congrFun (congrFun heq r) j)) i
  have hdiag : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, gradMatrix g = krylovBasisMatrix A (g 0) 2 * M →
      M 1 1 = -1 ∧ M 1 1 = (-1 : ℝ) ^ (2 - 1) * β 0 ∧ M 1 1 ≠ (-1 : ℝ) ^ 2 * β 0 := by
    intro M hM; have h01 := congrFun (congrFun hM 0) 1; have h11 := congrFun (congrFun hM 1) 1
    simp only [gradMatrix_apply, Matrix.mul_apply, krylovBasisMatrix_apply, Fin.sum_univ_two,
      Fin.val_zero, pow_zero, one_mulVec, Fin.val_one, pow_one, Matrix.mulVec_diagonal, A, g,
      Fin.castSucc_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      at h01 h11
    have hM11 : M 1 1 = -1 := by linarith
    exact ⟨hM11, by rw [hM11]; simp [β], by rw [hM11]; norm_num [β]⟩
  exact ⟨hPos, hinv, hchain, fun _ _ ↦ one_ne_zero, huniq, hdiag⟩

/-! ### 4. Proposition 2 (`\label{prop:bases}`, `lmsd2.tex:314-328`) -/

/-- Exact step-matrix identity `\eqref{eq:sy-and-g}` (`S = -(G * D⁻¹)`). -/
theorem stepMatrix_eq_neg_gradMatrix_mul_inv {n m : ℕ} (g : Fin (m + 1) → Fin n → ℝ)
    (α : Fin m → ℝ) : stepMatrix g α = -(gradMatrix g * (invStepDiag α)⁻¹) := stepMatrix_def g α

private lemma isUnit_neg_invStepDiag_inv {m : ℕ} {α : Fin m → ℝ} (hα : ∀ j, α j ≠ 0) :
    IsUnit (-(invStepDiag α)⁻¹) :=
  ⟨⟨-(invStepDiag α)⁻¹, -(invStepDiag α),
    by rw [neg_mul_neg, inv_mul_invStepDiag hα], by rw [neg_mul_neg, invStepDiag_mul_inv hα]⟩, rfl⟩

/-- **Proposition 2(i) (`\label{prop:bases}`, `lmsd2.tex:318`)**: if `G` forms a basis of
`𝒦_m(A, g₀)` and `αⱼ ≠ 0`, then the columns of `S` form a basis of `𝒦_m(A, g₀)`. -/
theorem prop_bases_stepMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin (m + 1) → Fin n → ℝ) {α : Fin m → ℝ} (hα : ∀ j, α j ≠ 0)
    (hG : LinearIndependent ℝ (fun j : Fin m ↦ (gradMatrix g)ᵀ j) ∧
      LinearMap.range (gradMatrix g).mulVecLin = matrixKrylovSubspace A (g 0) m) :
    LinearIndependent ℝ (fun j : Fin m ↦ (stepMatrix g α)ᵀ j) ∧
      LinearMap.range (stepMatrix g α).mulVecLin = matrixKrylovSubspace A (g 0) m := by
  have hunit := isUnit_neg_invStepDiag_inv hα
  have hS : stepMatrix g α = gradMatrix g * (-(invStepDiag α)⁻¹) := by
    rw [stepMatrix_eq_neg_gradMatrix_mul_inv, Matrix.mul_neg]
  refine ⟨?_, by rw [hS, range_mulVecLin_mul_of_isUnit_right hunit, hG.2]⟩
  change LinearIndependent ℝ (stepMatrix g α).col
  rw [hS]; exact linearIndependent_col_mul_of_isUnit hG.1 hunit

/-- **Proposition 2 (`\label{prop:bases}`, `lmsd2.tex:314-328`)**: if `A` is positive definite,
`IsQuadGradientChain A g (fun j ↦ (α j)⁻¹)`, `αⱼ ≠ 0`, and `G` forms a basis of `𝒦_m(A, g₀)`,
then (i) `S` forms a basis of `𝒦_m(A, g₀)` and (ii) `Y` forms a basis of `A 𝒦_m(A, g₀)`. -/
theorem prop_bases_stepMatrix_and_gradDiffMatrix {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {g : Fin (m + 1) → Fin n → ℝ} {α : Fin m → ℝ}
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0)
    (hG : LinearIndependent ℝ (fun j : Fin m ↦ (gradMatrix g)ᵀ j) ∧
      LinearMap.range (gradMatrix g).mulVecLin = matrixKrylovSubspace A (g 0) m) :
    (LinearIndependent ℝ (fun j : Fin m ↦ (stepMatrix g α)ᵀ j) ∧
        LinearMap.range (stepMatrix g α).mulVecLin = matrixKrylovSubspace A (g 0) m) ∧
      (LinearIndependent ℝ (fun j : Fin m ↦ (gradDiffMatrix g)ᵀ j) ∧
        LinearMap.range (gradDiffMatrix g).mulVecLin =
          (matrixKrylovSubspace A (g 0) m).map A.mulVecLin) := by
  have hS := prop_bases_stepMatrix A g hα hG
  have hYeq := gradDiffMatrix_eq_mul_stepMatrix hchain hα
  have hAinj : Function.Injective A.mulVecLin := Matrix.mulVec_injective_of_isUnit hA.isUnit
  have hAker := LinearMap.ker_eq_bot_of_injective hAinj
  refine ⟨hS, ⟨?_, by rw [hYeq, Matrix.mulVecLin_mul, LinearMap.range_comp, hS.2]⟩⟩
  have hcol : (fun j : Fin m ↦ (gradDiffMatrix g)ᵀ j) =
      A.mulVecLin ∘ (fun j : Fin m ↦ (stepMatrix g α)ᵀ j) := by
    ext j i
    simp only [Function.comp_apply, Matrix.mulVecLin_apply, hYeq, Matrix.transpose_apply,
      Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol]; exact hS.1.map' A.mulVecLin hAker

/-- Combined consequence of Propositions 1 and 2 under the invariant-subspace hypothesis on `g 0`.
-/
theorem prop_bases_of_invariantSubspace {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {g : Fin (m + 1) → Fin n → ℝ} {α : Fin m → ℝ} (hinv : ∀ U : Submodule ℝ (Fin n → ℝ),
      U.map A.mulVecLin ≤ U → g 0 ∈ U → m ≤ Module.finrank ℝ U)
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0) :
    (LinearIndependent ℝ (fun j : Fin m ↦ (gradMatrix g)ᵀ j) ∧
        LinearMap.range (gradMatrix g).mulVecLin = matrixKrylovSubspace A (g 0) m) ∧
      (LinearIndependent ℝ (fun j : Fin m ↦ (stepMatrix g α)ᵀ j) ∧
        LinearMap.range (stepMatrix g α).mulVecLin = matrixKrylovSubspace A (g 0) m) ∧
      (LinearIndependent ℝ (fun j : Fin m ↦ (gradDiffMatrix g)ᵀ j) ∧
        LinearMap.range (gradDiffMatrix g).mulVecLin =
          (matrixKrylovSubspace A (g 0) m).map A.mulVecLin) := by
  obtain ⟨hGli, hGspan⟩ :=
    prop_li_linearIndependent_gradients hinv hchain fun k _ ↦ inv_ne_zero (hα k)
  have hcol : (gradMatrix g).col = fun j : Fin m ↦ g j.castSucc := by ext j i; simp
  have hG : LinearIndependent ℝ (fun j : Fin m ↦ (gradMatrix g)ᵀ j) ∧
      LinearMap.range (gradMatrix g).mulVecLin = matrixKrylovSubspace A (g 0) m :=
    ⟨by change LinearIndependent ℝ (gradMatrix g).col; rwa [hcol],
      by rw [Matrix.range_mulVecLin, hcol, hGspan]⟩
  exact ⟨hG, prop_bases_stepMatrix_and_gradDiffMatrix hA hchain hα hG⟩

end Papers.arxiv_2308_15145
