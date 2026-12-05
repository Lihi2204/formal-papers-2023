module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chun Lau and Bahman Kalantari,
"On the Performance of a Novel Class of Linear System Solvers and Comparison with
State-of-The-Art Algorithms", arXiv:2304.12168 (v1), https://arxiv.org/abs/2304.12168.
Original paper copyright (c) 2023 Chun Lau and Bahman Kalantari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2304_12168.CenteringIterates

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# First-Order Centering Triangle Algorithm Spectral Orbits and Contraction

This module formalizes Definition 5 and parts (i)–(iii) of Theorem 3 in Section 3.4 (*"The Dynamics
of Iterations of First-Order CTA"*) of Chun Lau and Bahman Kalantari, *"On the Performance of a
Novel Class of Linear System Solvers and Comparison with State-of-The-Art Algorithms"*
(`arXiv:2304.12168v1`), under standard Lean axioms:

1. **Diagonal and spectral orbit representations (`ctaMoment_orthogonal_conj`,
   `ctaResidualStep_one_orthogonal_conj`, `ctaResidualSeq_one_orthogonal_conj`,
   `ctaResidualSeq_one_posDef_eigenvectorUnitary`)**: coordinatewise diagonal formulas and
   orthogonal spectral equivariance of first-order CTA orbits.
2. **Critical weights, unit critical vectors, and `ij`-critical lines (`ctaCritWeightLeft`,
   `ctaCritWeightRight`, `ctaCritVecPlus`, `ctaCritVecMinus`, `ctaCritLinePlus`,
   `ctaCritLineMinus`)**: unit-norm and inner-product identities for orthonormal eigenpairs.
3. **Homogeneity, squared-ratio contraction, Kantorovich bound, and eigenvector perturbations**:
   unit-sphere scaling, exact squared-ratio contraction across `H = U Λ Uᵀ`, Kantorovich single-step
   and multi-step contraction, global convergence to `0`, one-step vanishing on eigenvectors, and
   `2 √(κ ε / λ)` approximate-eigenvector bounds.

## Main declarations

- `Papers.arxiv_2304_12168.ctaResidualStep_one_diagonal`,
  `Papers.arxiv_2304_12168.ctaResidualSeq_one_orthogonal_conj`,
  `Papers.arxiv_2304_12168.ctaResidualSeq_one_posDef_eigenvectorUnitary`.
- `Papers.arxiv_2304_12168.ctaCritWeightLeft`, `Papers.arxiv_2304_12168.ctaCritWeightRight`,
  `Papers.arxiv_2304_12168.ctaCritVecPlus`, `Papers.arxiv_2304_12168.ctaCritVecMinus`,
  `Papers.arxiv_2304_12168.ctaCritLinePlus`, `Papers.arxiv_2304_12168.ctaCritLineMinus`.
- `Papers.arxiv_2304_12168.ctaResidualSeq_one_eq_norm_smul_inv`,
  `Papers.arxiv_2304_12168.norm_ctaResidualSeq_one_succ_sq_div_orthogonal_conj`,
  `Papers.arxiv_2304_12168.norm_ctaResidualStep_one_le_kantorovich`,
  `Papers.arxiv_2304_12168.tendsto_ctaResidualSeq_one_orthogonal_conj`,
  `Papers.arxiv_2304_12168.ctaResidualStep_one_of_eigenvector`,
  `Papers.arxiv_2304_12168.norm_ctaResidualStep_one_le_two_mul_sqrt_cond_of_approx_eigenvector`,
  `Papers.arxiv_2304_12168.norm_ctaResidualStep_one_sq_le_four_mul_opNorm_of_le_div_opNorm`.

## Source correspondence

- `main.tex` (`arXiv:2304.12168v1`), Section `\label{sec3xx}`:
  - Definition 5 (`\label{subseceq3.3}`, lines 420–441):
    `ctaResidualSeq_one_succ_diagonal`, `ctaResidualSeq_one_orthogonal_conj`, `ctaCritWeightLeft`,
    `ctaCritWeightRight`, `ctaCritVecPlus`, `ctaCritVecMinus`, `ctaCritLinePlus`,
    `ctaCritLineMinus`.
  - Theorem 3 (i)–(iii) (`\label{thmdynamic}`, lines 456–473, 496–523):
    `ctaResidualSeq_one_eq_norm_smul_inv`,
    `norm_ctaResidualSeq_one_succ_sq_div_orthogonal_conj`,
    `tendsto_ctaResidualSeq_one_orthogonal_conj`, `ctaResidualStep_one_of_eigenvector`,
    `norm_ctaResidualStep_one_le_two_mul_sqrt_cond_of_approx_eigenvector`,
    `norm_ctaResidualStep_one_sq_le_four_mul_opNorm_of_le_div_opNorm`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_12168

open Matrix
open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

/-! ### Diagonal First-Order Residual Orbits and Orthogonal Spectral Conjugation -/

section DiagonalAndConjugation
variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma isSymm_of_posSemidef_real' {k : Type*} {M : Matrix k k ℝ} (hM : M.PosSemidef) :
    M.IsSymm := by rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial, hM.isHermitian.eq]
private lemma isSymm_of_posDef_real' {k : Type*} {M : Matrix k k ℝ} (hM : M.PosDef) : M.IsSymm :=
  isSymm_of_posSemidef_real' hM.posSemidef
private lemma orthogonal_transpose_mul_self {U : Matrix m m ℝ}
    (hU : U ∈ Matrix.orthogonalGroup m ℝ) : Uᵀ * U = 1 :=
  (Matrix.mem_orthogonalGroup_iff' m ℝ).mp hU
private lemma orthogonal_mul_transpose_self {U : Matrix m m ℝ}
    (hU : U ∈ Matrix.orthogonalGroup m ℝ) : U * Uᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff m ℝ).mp hU

/-- Coordinate sum formula $\phi_k(y) = \sum_i \lambda_i^k y_i^2$ for `diagonal lam`. -/
@[simp, grind =] theorem ctaMoment_diagonal (lam : m → ℝ) (y : EuclideanSpace ℝ m) (k : ℕ) :
    ctaMoment (diagonal lam) y k = ∑ i : m, (lam i) ^ k * (y.ofLp i) ^ 2 := by
  rw [ctaMoment_eq_dotProduct, diagonal_pow, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mulVec_diagonal, Pi.pow_apply]; ring

/-- Explicit first-order moment $\phi_1(y) = \sum_i \lambda_i y_i^2$ for `diagonal lam`. -/
theorem ctaMoment_one_diagonal (lam : m → ℝ) (y : EuclideanSpace ℝ m) :
    ctaMoment (diagonal lam) y 1 = ∑ i : m, lam i * (y.ofLp i) ^ 2 := by simp
/-- Explicit second-order moment $\phi_2(y) = \sum_i \lambda_i^2 y_i^2$ for `diagonal lam`. -/
theorem ctaMoment_two_diagonal (lam : m → ℝ) (y : EuclideanSpace ℝ m) :
    ctaMoment (diagonal lam) y 2 = ∑ i : m, (lam i) ^ 2 * (y.ofLp i) ^ 2 :=
  ctaMoment_diagonal lam y 2

/-- Explicit first-order CTA residual step for `diagonal lam`:
$F_1(y) = y - (\phi_1(y) / \phi_2(y)) \Lambda y$. -/
theorem ctaResidualStep_one_diagonal (lam : m → ℝ) (y : EuclideanSpace ℝ m) :
    ctaResidualStep (diagonal lam) 1 y =
      y - (ctaMoment (diagonal lam) y 1 / ctaMoment (diagonal lam) y 2) •
        (diagonal lam).toEuclideanLin y := by
  rw [ctaResidualStep_one (isSymm_diagonal lam) y, ctaStep1Coeff_def]

/-- Coordinatewise formula for `ctaResidualStep (diagonal lam) 1 y`. -/
@[simp, grind =] theorem ctaResidualStep_one_diagonal_apply (lam : m → ℝ) (y : EuclideanSpace ℝ m)
    (i : m) :
    (ctaResidualStep (diagonal lam) 1 y).ofLp i =
      y.ofLp i - ((∑ j : m, lam j * (y.ofLp j) ^ 2) / (∑ j : m, (lam j) ^ 2 * (y.ofLp j) ^ 2)) *
        (lam i * y.ofLp i) := by
  rw [ctaResidualStep_one_diagonal, ctaMoment_one_diagonal, ctaMoment_two_diagonal,
    WithLp.ofLp_sub, WithLp.ofLp_smul]
  change y.ofLp i - _ * ((diagonal lam *ᵥ y.ofLp) i) = _; rw [mulVec_diagonal]

/-- Recursive step formula for the diagonal first-order residual orbit
$y_{k+1} = y_k - (y_k^T \Lambda y_k / y_k^T \Lambda^2 y_k) \Lambda y_k$. -/
theorem ctaResidualSeq_one_succ_diagonal (lam : m → ℝ) (y₀ : EuclideanSpace ℝ m) (k : ℕ) :
    let yk := ctaResidualSeq (diagonal lam) 1 y₀ k
    ctaResidualSeq (diagonal lam) 1 y₀ (k + 1) =
      yk - (ctaMoment (diagonal lam) yk 1 / ctaMoment (diagonal lam) yk 2) •
        (diagonal lam).toEuclideanLin yk := by
  dsimp only; rw [ctaResidualSeq_succ, ctaResidualStep_one_diagonal]

private lemma orthogonal_pow_conj {U M : Matrix m m ℝ} (hU : U ∈ Matrix.orthogonalGroup m ℝ)
    (k : ℕ) : (U * M * Uᵀ) ^ k = U * M ^ k * Uᵀ := by
  induction k with
  | zero => simp [orthogonal_mul_transpose_self hU]
  | succ k ih =>
    calc (U * M * Uᵀ) ^ (k + 1) = (U * M ^ k * Uᵀ) * (U * M * Uᵀ) := by rw [pow_succ, ih]
      _ = U * M ^ k * (Uᵀ * U) * M * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * M ^ (k + 1) * Uᵀ := by
          rw [orthogonal_transpose_mul_self hU, Matrix.mul_one, Matrix.mul_assoc U, ← pow_succ]

private lemma norm_transpose_toEuclideanLin_of_mem_orthogonalGroup {U : Matrix m m ℝ}
    (hU : U ∈ Matrix.orthogonalGroup m ℝ) (r : EuclideanSpace ℝ m) :
    ‖Uᵀ.toEuclideanLin r‖ = ‖r‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
    conjTranspose_eq_transpose_of_trivial, transpose_transpose, orthogonal_mul_transpose_self hU]
    using inner_toEuclideanLin_toEuclideanLin Uᵀ (1 : Matrix m m ℝ) r

private lemma norm_toEuclideanLin_of_mem_orthogonalGroup {U : Matrix m m ℝ}
    (hU : U ∈ Matrix.orthogonalGroup m ℝ) (y : EuclideanSpace ℝ m) :
    ‖U.toEuclideanLin y‖ = ‖y‖ := by
  have hUt_mem : Uᵀ ∈ Matrix.orthogonalGroup m ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff m ℝ, transpose_transpose]
    exact orthogonal_transpose_mul_self hU
  simpa only [transpose_transpose] using
    norm_transpose_toEuclideanLin_of_mem_orthogonalGroup hUt_mem y

/-- **Orthogonal conjugation invariance of CTA moments.** For `U ∈ Matrix.orthogonalGroup m ℝ` and
`M : Matrix m m ℝ`, `ctaMoment (U * M * Uᵀ) r k = ctaMoment M (Uᵀ.toEuclideanLin r) k`. -/
theorem ctaMoment_orthogonal_conj_matrix {U : Matrix m m ℝ} (hU : U ∈ Matrix.orthogonalGroup m ℝ)
    (M : Matrix m m ℝ) (r : EuclideanSpace ℝ m) (k : ℕ) :
    ctaMoment (U * M * Uᵀ) r k = ctaMoment M (Uᵀ.toEuclideanLin r) k := by
  rw [ctaMoment_def, ctaMoment_def, orthogonal_pow_conj hU k]
  have h := (inner_toEuclideanLin_toEuclideanLin Uᵀ (M ^ k) r).symm
  rwa [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at h

/-- **Spectral diagonalization invariance of CTA moments.** -/
theorem ctaMoment_orthogonal_conj {U : Matrix m m ℝ} (hU : U ∈ Matrix.orthogonalGroup m ℝ)
    (lam : m → ℝ) (r : EuclideanSpace ℝ m) (k : ℕ) :
    ctaMoment (U * diagonal lam * Uᵀ) r k =
      ctaMoment (diagonal lam) (Uᵀ.toEuclideanLin r) k :=
  ctaMoment_orthogonal_conj_matrix hU (diagonal lam) r k

/-- Orthogonal conjugation invariance of the first-order step coefficient `ctaStep1Coeff`. -/
theorem ctaStep1Coeff_orthogonal_conj {U : Matrix m m ℝ} (hU : U ∈ Matrix.orthogonalGroup m ℝ)
    (lam : m → ℝ) (r : EuclideanSpace ℝ m) :
    ctaStep1Coeff (U * diagonal lam * Uᵀ) r =
      ctaStep1Coeff (diagonal lam) (Uᵀ.toEuclideanLin r) := by
  rw [ctaStep1Coeff_def, ctaStep1Coeff_def, ctaMoment_orthogonal_conj hU,
    ctaMoment_orthogonal_conj hU]

/-- **Orthogonal equivariance of `ctaResidualStep 1`.** If `U ∈ Matrix.orthogonalGroup m ℝ`, then
$F_1^{U \Lambda U^T}(r) = U F_1^{\Lambda}(U^T r)$. -/
theorem ctaResidualStep_one_orthogonal_conj {U : Matrix m m ℝ}
    (hU : U ∈ Matrix.orthogonalGroup m ℝ) (lam : m → ℝ) (r : EuclideanSpace ℝ m) :
    ctaResidualStep (U * diagonal lam * Uᵀ) 1 r =
      U.toEuclideanLin (ctaResidualStep (diagonal lam) 1 (Uᵀ.toEuclideanLin r)) := by
  have hSymm : (U * diagonal lam * Uᵀ).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, (isSymm_diagonal lam).eq,
      Matrix.mul_assoc]
  have hr : U.toEuclideanLin (Uᵀ.toEuclideanLin r) = r := by
    rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      orthogonal_mul_transpose_self hU, toLpLin_one, LinearMap.id_apply]
  have hmul : (U * diagonal lam * Uᵀ).toEuclideanLin r =
      U.toEuclideanLin ((diagonal lam).toEuclideanLin (Uᵀ.toEuclideanLin r)) := by
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc]
  rw [ctaResidualStep_one hSymm r, ctaResidualStep_one (isSymm_diagonal lam),
    ctaStep1Coeff_orthogonal_conj hU, map_sub, map_smul, hr, hmul]

/-- **Orthogonal orbit equivariance of `ctaResidualSeq 1`.** For all `k : ℕ`, the `k`-th residual
of $H = U \Lambda U^T$ at `r₀` equals $U$ applied to the `k`-th residual of $\Lambda$ at
$y_0 = U^T r_0$. -/
theorem ctaResidualSeq_one_orthogonal_conj {U : Matrix m m ℝ}
    (hU : U ∈ Matrix.orthogonalGroup m ℝ) (lam : m → ℝ) (r₀ : EuclideanSpace ℝ m) (k : ℕ) :
    ctaResidualSeq (U * diagonal lam * Uᵀ) 1 r₀ k =
      U.toEuclideanLin (ctaResidualSeq (diagonal lam) 1 (Uᵀ.toEuclideanLin r₀) k) := by
  induction k with
  | zero =>
    rw [ctaResidualSeq_zero, ctaResidualSeq_zero, toEuclideanLin, ← LinearMap.comp_apply,
      ← toLpLin_mul_same, orthogonal_mul_transpose_self hU, toLpLin_one, LinearMap.id_apply]
  | succ k ih =>
    rw [ctaResidualSeq_succ, ctaResidualSeq_succ, ih, ctaResidualStep_one_orthogonal_conj hU]
    congr 2; rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      orthogonal_transpose_mul_self hU, toLpLin_one, LinearMap.id_apply]

/-- Canonical orthogonal-group membership of `(hHerm.eigenvectorUnitary : Matrix m m ℝ)`. -/
theorem eigenvectorUnitary_mem_orthogonalGroup {H : Matrix m m ℝ} (hHerm : H.IsHermitian) :
    (hHerm.eigenvectorUnitary : Matrix m m ℝ) ∈ Matrix.orthogonalGroup m ℝ :=
  hHerm.eigenvectorUnitary.prop

/-- Spectral factorization $H = U \mathrm{diag}(\lambda) U^T$ of a real Hermitian matrix `H`. -/
theorem spectral_conj_eigenvectorUnitary {H : Matrix m m ℝ} (hHerm : H.IsHermitian) :
    let U : Matrix m m ℝ := hHerm.eigenvectorUnitary
    H = U * diagonal hHerm.eigenvalues * Uᵀ := by
  intro U
  simpa only [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
    using hHerm.spectral_theorem

/-- **Canonical spectral orbit representation for symmetric matrices.** -/
theorem ctaResidualSeq_one_eigenvectorUnitary {H : Matrix m m ℝ} (hH : H.IsSymm)
    (r₀ : EuclideanSpace ℝ m) (k : ℕ) :
    let hHerm : H.IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hH.eq]
    let U : Matrix m m ℝ := hHerm.eigenvectorUnitary
    let lam : m → ℝ := hHerm.eigenvalues
    ctaResidualSeq H 1 r₀ k =
      U.toEuclideanLin (ctaResidualSeq (diagonal lam) 1 (Uᵀ.toEuclideanLin r₀) k) := by
  intro hHerm U lam
  conv_lhs => rw [spectral_conj_eigenvectorUnitary hHerm]
  exact ctaResidualSeq_one_orthogonal_conj (eigenvectorUnitary_mem_orthogonalGroup hHerm) lam r₀ k

/-- **Canonical spectral orbit representation for positive definite matrices.** -/
theorem ctaResidualSeq_one_posDef_eigenvectorUnitary {H : Matrix m m ℝ} (hH : H.PosDef)
    (r₀ : EuclideanSpace ℝ m) (k : ℕ) :
    let U : Matrix m m ℝ := hH.isHermitian.eigenvectorUnitary
    let lam : m → ℝ := hH.isHermitian.eigenvalues
    (∀ i : m, 0 < lam i) ∧ U ∈ Matrix.orthogonalGroup m ℝ ∧ H = U * diagonal lam * Uᵀ ∧
      ctaResidualSeq H 1 r₀ k =
        U.toEuclideanLin (ctaResidualSeq (diagonal lam) 1 (Uᵀ.toEuclideanLin r₀) k) := by
  intro U lam
  refine ⟨fun i ↦ hH.eigenvalues_pos i, eigenvectorUnitary_mem_orthogonalGroup hH.isHermitian,
    spectral_conj_eigenvectorUnitary hH.isHermitian, ?_⟩
  conv_lhs => rw [spectral_conj_eigenvectorUnitary hH.isHermitian]
  exact ctaResidualSeq_one_orthogonal_conj (eigenvectorUnitary_mem_orthogonalGroup hH.isHermitian)
    lam r₀ k

end DiagonalAndConjugation

/-! ### Critical Weights, Unit Critical Vectors, and `ij`-Critical Lines -/

section CriticalLines

/-- Left critical weight $\alpha_i = \sqrt{\lambda_j / (\lambda_i + \lambda_j)}$. -/
noncomputable def ctaCritWeightLeft (li lj : ℝ) : ℝ := Real.sqrt (lj / (li + lj))
/-- Definitional expansion of `ctaCritWeightLeft`. -/
theorem ctaCritWeightLeft_def (li lj : ℝ) :
    ctaCritWeightLeft li lj = Real.sqrt (lj / (li + lj)) := rfl

/-- Right critical weight $\alpha_j = \sqrt{\lambda_i / (\lambda_i + \lambda_j)}$. -/
noncomputable def ctaCritWeightRight (li lj : ℝ) : ℝ := Real.sqrt (li / (li + lj))
/-- Definitional expansion of `ctaCritWeightRight`. -/
theorem ctaCritWeightRight_def (li lj : ℝ) :
    ctaCritWeightRight li lj = Real.sqrt (li / (li + lj)) := rfl

/-- Swapping eigenvalues exchanges `ctaCritWeightLeft` and `ctaCritWeightRight`. -/
theorem ctaCritWeightLeft_swap (li lj : ℝ) :
    ctaCritWeightLeft lj li = ctaCritWeightRight li lj := by
  rw [ctaCritWeightLeft_def, ctaCritWeightRight_def, add_comm]

/-- Swapping eigenvalues exchanges `ctaCritWeightRight` and `ctaCritWeightLeft`. -/
theorem ctaCritWeightRight_swap (li lj : ℝ) :
    ctaCritWeightRight lj li = ctaCritWeightLeft li lj := by
  rw [ctaCritWeightRight_def, ctaCritWeightLeft_def, add_comm]

/-- Nonnegativity of `ctaCritWeightLeft`. -/
theorem ctaCritWeightLeft_nonneg (li lj : ℝ) : 0 ≤ ctaCritWeightLeft li lj := Real.sqrt_nonneg _
/-- Nonnegativity of `ctaCritWeightRight`. -/
theorem ctaCritWeightRight_nonneg (li lj : ℝ) : 0 ≤ ctaCritWeightRight li lj := Real.sqrt_nonneg _

/-- Strict positivity of `ctaCritWeightLeft` for positive eigenvalues. -/
theorem ctaCritWeightLeft_pos {li lj : ℝ} (hli : 0 < li) (hlj : 0 < lj) :
    0 < ctaCritWeightLeft li lj := Real.sqrt_pos.mpr (div_pos hlj (add_pos hli hlj))
/-- Strict positivity of `ctaCritWeightRight` for positive eigenvalues. -/
theorem ctaCritWeightRight_pos {li lj : ℝ} (hli : 0 < li) (hlj : 0 < lj) :
    0 < ctaCritWeightRight li lj := Real.sqrt_pos.mpr (div_pos hli (add_pos hli hlj))

/-- Square formula for `ctaCritWeightLeft`. -/
theorem ctaCritWeightLeft_sq {li lj : ℝ} (hli : 0 ≤ li) (hlj : 0 ≤ lj) :
    (ctaCritWeightLeft li lj) ^ 2 = lj / (li + lj) :=
  Real.sq_sqrt (div_nonneg hlj (add_nonneg hli hlj))
/-- Square formula for `ctaCritWeightRight`. -/
theorem ctaCritWeightRight_sq {li lj : ℝ} (hli : 0 ≤ li) (hlj : 0 ≤ lj) :
    (ctaCritWeightRight li lj) ^ 2 = li / (li + lj) :=
  Real.sq_sqrt (div_nonneg hli (add_nonneg hli hlj))

/-- **Pythagorean normalization of critical weights.** -/
theorem ctaCritWeightLeft_sq_add_ctaCritWeightRight_sq {li lj : ℝ} (hli : 0 < li) (hlj : 0 < lj) :
    (ctaCritWeightLeft li lj) ^ 2 + (ctaCritWeightRight li lj) ^ 2 = 1 := by
  rw [ctaCritWeightLeft_sq hli.le hlj.le, ctaCritWeightRight_sq hli.le hlj.le, ← add_div,
    add_comm lj li, div_self (add_pos hli hlj).ne']

section VectorsAndLines
variable {m : Type*}

/-- Positive critical unit-direction vector $r^+ = \alpha_i u_i + \alpha_j u_j$. -/
noncomputable def ctaCritVecPlus (li lj : ℝ) (ui uj : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  ctaCritWeightLeft li lj • ui + ctaCritWeightRight li lj • uj
/-- Definitional expansion of `ctaCritVecPlus`. -/
theorem ctaCritVecPlus_def (li lj : ℝ) (ui uj : EuclideanSpace ℝ m) :
    ctaCritVecPlus li lj ui uj =
      ctaCritWeightLeft li lj • ui + ctaCritWeightRight li lj • uj := rfl

/-- Negative critical unit-direction vector $r^- = \alpha_i u_i - \alpha_j u_j$. -/
noncomputable def ctaCritVecMinus (li lj : ℝ) (ui uj : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  ctaCritWeightLeft li lj • ui - ctaCritWeightRight li lj • uj
/-- Definitional expansion of `ctaCritVecMinus`. -/
theorem ctaCritVecMinus_def (li lj : ℝ) (ui uj : EuclideanSpace ℝ m) :
    ctaCritVecMinus li lj ui uj =
      ctaCritWeightLeft li lj • ui - ctaCritWeightRight li lj • uj := rfl

/-- Positive `ij`-critical line $\ell_{ij}^+ = \{\alpha r^+ : \alpha \in \mathbb{R}\}$. -/
noncomputable def ctaCritLinePlus (li lj : ℝ) (ui uj : EuclideanSpace ℝ m) :
    Set (EuclideanSpace ℝ m) :=
  Set.range fun α : ℝ ↦ α • ctaCritVecPlus li lj ui uj
/-- Definitional expansion of `ctaCritLinePlus`. -/
theorem ctaCritLinePlus_def (li lj : ℝ) (ui uj : EuclideanSpace ℝ m) :
    ctaCritLinePlus li lj ui uj = Set.range fun α : ℝ ↦ α • ctaCritVecPlus li lj ui uj := rfl
/-- Membership characterization for `ctaCritLinePlus`. -/
@[simp, grind =] theorem mem_ctaCritLinePlus_iff {li lj : ℝ} {ui uj r : EuclideanSpace ℝ m} :
    r ∈ ctaCritLinePlus li lj ui uj ↔ ∃ α : ℝ, α • ctaCritVecPlus li lj ui uj = r := Iff.rfl

/-- Negative `ij`-critical line $\ell_{ij}^- = \{\alpha r^- : \alpha \in \mathbb{R}\}$. -/
noncomputable def ctaCritLineMinus (li lj : ℝ) (ui uj : EuclideanSpace ℝ m) :
    Set (EuclideanSpace ℝ m) :=
  Set.range fun α : ℝ ↦ α • ctaCritVecMinus li lj ui uj
/-- Definitional expansion of `ctaCritLineMinus`. -/
theorem ctaCritLineMinus_def (li lj : ℝ) (ui uj : EuclideanSpace ℝ m) :
    ctaCritLineMinus li lj ui uj = Set.range fun α : ℝ ↦ α • ctaCritVecMinus li lj ui uj := rfl
/-- Membership characterization for `ctaCritLineMinus`. -/
@[simp, grind =] theorem mem_ctaCritLineMinus_iff {li lj : ℝ} {ui uj r : EuclideanSpace ℝ m} :
    r ∈ ctaCritLineMinus li lj ui uj ↔ ∃ α : ℝ, α • ctaCritVecMinus li lj ui uj = r := Iff.rfl

/-- The origin belongs to `ctaCritLinePlus`. -/
theorem zero_mem_ctaCritLinePlus (li lj : ℝ) (ui uj : EuclideanSpace ℝ m) :
    (0 : EuclideanSpace ℝ m) ∈ ctaCritLinePlus li lj ui uj := ⟨0, zero_smul ℝ _⟩
/-- The origin belongs to `ctaCritLineMinus`. -/
theorem zero_mem_ctaCritLineMinus (li lj : ℝ) (ui uj : EuclideanSpace ℝ m) :
    (0 : EuclideanSpace ℝ m) ∈ ctaCritLineMinus li lj ui uj := ⟨0, zero_smul ℝ _⟩
/-- `ctaCritVecPlus` belongs to `ctaCritLinePlus`. -/
theorem ctaCritVecPlus_mem_ctaCritLinePlus (li lj : ℝ) (ui uj : EuclideanSpace ℝ m) :
    ctaCritVecPlus li lj ui uj ∈ ctaCritLinePlus li lj ui uj := ⟨1, one_smul ℝ _⟩
/-- `ctaCritVecMinus` belongs to `ctaCritLineMinus`. -/
theorem ctaCritVecMinus_mem_ctaCritLineMinus (li lj : ℝ) (ui uj : EuclideanSpace ℝ m) :
    ctaCritVecMinus li lj ui uj ∈ ctaCritLineMinus li lj ui uj := ⟨1, one_smul ℝ _⟩

end VectorsAndLines

section NormProperties
variable {m : Type*} [Fintype m]

private lemma norm_linCombo_orthonormal_sq {ui uj : EuclideanSpace ℝ m}
    (hui : ‖ui‖ = 1) (huj : ‖uj‖ = 1) (horth : ⟪ui, uj⟫_ℝ = 0) (a b : ℝ) :
    ‖a • ui + b • uj‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have horth_smul : ⟪a • ui, b • uj⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_real horth_smul, ← sq, ← sq, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, hui, huj, mul_one, mul_one, sq_abs, sq_abs]

/-- **Unit norm of `ctaCritVecPlus` for positive eigenvalues and orthonormal vectors.** -/
theorem norm_ctaCritVecPlus {li lj : ℝ} (hli : 0 < li) (hlj : 0 < lj)
    {ui uj : EuclideanSpace ℝ m} (hui : ‖ui‖ = 1) (huj : ‖uj‖ = 1) (horth : ⟪ui, uj⟫_ℝ = 0) :
    ‖ctaCritVecPlus li lj ui uj‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [ctaCritVecPlus_def, norm_linCombo_orthonormal_sq hui huj horth,
    ctaCritWeightLeft_sq_add_ctaCritWeightRight_sq hli hlj, one_pow]

/-- **Unit norm of `ctaCritVecMinus` for positive eigenvalues and orthonormal vectors.** -/
theorem norm_ctaCritVecMinus {li lj : ℝ} (hli : 0 < li) (hlj : 0 < lj)
    {ui uj : EuclideanSpace ℝ m} (hui : ‖ui‖ = 1) (huj : ‖uj‖ = 1) (horth : ⟪ui, uj⟫_ℝ = 0) :
    ‖ctaCritVecMinus li lj ui uj‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [ctaCritVecMinus_def, sub_eq_add_neg, ← neg_smul,
    norm_linCombo_orthonormal_sq hui huj horth, neg_sq,
    ctaCritWeightLeft_sq_add_ctaCritWeightRight_sq hli hlj, one_pow]

/-- Critical unit vectors satisfy
`⟪ctaCritVecPlus li lj ui uj, ctaCritVecMinus li lj ui uj⟫_ℝ = (lj - li) / (lj + li)`. -/
theorem inner_ctaCritVecPlus_ctaCritVecMinus_eq_div {li lj : ℝ} (hli : 0 < li) (hlj : 0 < lj)
    {ui uj : EuclideanSpace ℝ m} (hui_norm : ‖ui‖ = 1) (huj_norm : ‖uj‖ = 1)
    (horth : ⟪ui, uj⟫_ℝ = 0) :
    ⟪ctaCritVecPlus li lj ui uj, ctaCritVecMinus li lj ui uj⟫_ℝ = (lj - li) / (lj + li) := by
  have horth_symm : ⟪uj, ui⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  rw [ctaCritVecPlus_def, ctaCritVecMinus_def, inner_add_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hui_norm, huj_norm, horth, horth_symm]
  have hL := ctaCritWeightLeft_sq hli.le hlj.le
  have hR := ctaCritWeightRight_sq hli.le hlj.le
  rw [add_comm li lj] at hL hR
  linear_combination hL - hR
end NormProperties
end CriticalLines

/-! ### Homogeneity, Squared-Ratio Identity, Kantorovich Contraction, and Global Convergence -/

section HomogeneityAndConvergence
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **Degree-`1` homogeneity of `ctaResidualStep 1`.** -/
theorem ctaResidualStep_one_smul (H : Matrix m m ℝ) (α : ℝ) (r : EuclideanSpace ℝ m) :
    ctaResidualStep H 1 (α • r) = α • ctaResidualStep H 1 r :=
  ctaResidualStep_smul H 1 α r

/-- **Degree-`1` homogeneity of `ctaResidualSeq 1`.** -/
theorem ctaResidualSeq_one_smul (H : Matrix m m ℝ) (α : ℝ) (r₀ : EuclideanSpace ℝ m) (k : ℕ) :
    ctaResidualSeq H 1 (α • r₀) k = α • ctaResidualSeq H 1 r₀ k :=
  ctaResidualSeq_smul H 1 α r₀ k

/-- **Unit-sphere scaling of the first-order residual orbit.** For nonzero `r₀`, the orbit at `r₀`
is `‖r₀‖` times the orbit at the unit vector `‖r₀‖⁻¹ • r₀`. -/
theorem ctaResidualSeq_one_eq_norm_smul_inv (H : Matrix m m ℝ) {r₀ : EuclideanSpace ℝ m}
    (hr₀ : r₀ ≠ 0) (k : ℕ) :
    ctaResidualSeq H 1 r₀ k = ‖r₀‖ • ctaResidualSeq H 1 (‖r₀‖⁻¹ • r₀) k := by
  rw [← ctaResidualSeq_one_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hr₀), one_smul]

/-- **Norm preservation along orthogonal spectral conjugation.** -/
theorem norm_ctaResidualSeq_one_orthogonal_conj {H U : Matrix m m ℝ} {lam : m → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup m ℝ) (hH_eq : H = U * diagonal lam * Uᵀ)
    (r₀ : EuclideanSpace ℝ m) (k : ℕ) :
    ‖ctaResidualSeq H 1 r₀ k‖ =
      ‖ctaResidualSeq (diagonal lam) 1 (Uᵀ.toEuclideanLin r₀) k‖ := by
  subst hH_eq
  rw [ctaResidualSeq_one_orthogonal_conj hU, norm_toEuclideanLin_of_mem_orthogonalGroup hU]

/-- **Exact squared-ratio contraction identity for symmetric matrices.** -/
theorem norm_ctaResidualSeq_one_succ_sq_div_isSymm {H : Matrix m m ℝ} (hH : H.IsSymm)
    {r₀ : EuclideanSpace ℝ m} {k : ℕ} (hrk : ctaResidualSeq H 1 r₀ k ≠ 0) :
    let rk := ctaResidualSeq H 1 r₀ k
    ‖ctaResidualSeq H 1 r₀ (k + 1)‖ ^ 2 / ‖rk‖ ^ 2 =
      1 - (ctaMoment H rk 1) ^ 2 / (ctaMoment H rk 2) * (1 / ‖rk‖ ^ 2) := by
  intro rk
  have hnorm_sq_ne : ‖rk‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hrk)
  rw [ctaResidualSeq_succ, norm_ctaResidualStep_one_sq hH rk, sub_div, div_self hnorm_sq_ne,
    mul_one_div, div_div]

/-- **Exact squared-ratio contraction identity for positive definite matrices.** -/
theorem norm_ctaResidualSeq_one_succ_sq_div_posDef {H : Matrix m m ℝ} (hH : H.PosDef)
    {r₀ : EuclideanSpace ℝ m} {k : ℕ} (hrk : ctaResidualSeq H 1 r₀ k ≠ 0) :
    let rk := ctaResidualSeq H 1 r₀ k
    ‖ctaResidualSeq H 1 r₀ (k + 1)‖ ^ 2 / ‖rk‖ ^ 2 =
      1 - (ctaMoment H rk 1) ^ 2 / (ctaMoment H rk 2) * (1 / ‖rk‖ ^ 2) :=
  norm_ctaResidualSeq_one_succ_sq_div_isSymm (isSymm_of_posDef_real' hH) hrk

/-- **Simultaneous squared-ratio contraction identity across orthogonal diagonalization.** -/
theorem norm_ctaResidualSeq_one_succ_sq_div_orthogonal_conj {H U : Matrix m m ℝ} {lam : m → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup m ℝ) (hH_eq : H = U * diagonal lam * Uᵀ)
    {r₀ : EuclideanSpace ℝ m} {k : ℕ} (hrk : ctaResidualSeq H 1 r₀ k ≠ 0) :
    let y₀ := Uᵀ.toEuclideanLin r₀
    let rk := ctaResidualSeq H 1 r₀ k
    let yk := ctaResidualSeq (diagonal lam) 1 y₀ k
    ‖ctaResidualSeq H 1 r₀ (k + 1)‖ ^ 2 / ‖rk‖ ^ 2 =
        1 - (ctaMoment H rk 1) ^ 2 / (ctaMoment H rk 2) * (1 / ‖rk‖ ^ 2) ∧
      1 - (ctaMoment H rk 1) ^ 2 / (ctaMoment H rk 2) * (1 / ‖rk‖ ^ 2) =
        ‖ctaResidualSeq (diagonal lam) 1 y₀ (k + 1)‖ ^ 2 / ‖yk‖ ^ 2 ∧
      ‖ctaResidualSeq (diagonal lam) 1 y₀ (k + 1)‖ ^ 2 / ‖yk‖ ^ 2 =
        1 - (ctaMoment (diagonal lam) yk 1) ^ 2 / (ctaMoment (diagonal lam) yk 2) *
          (1 / ‖yk‖ ^ 2) := by
  intro y₀ rk yk
  have hSymm : H.IsSymm := by
    rw [hH_eq, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
      (isSymm_diagonal lam).eq, Matrix.mul_assoc]
  have hnorm_k : ‖rk‖ = ‖yk‖ := norm_ctaResidualSeq_one_orthogonal_conj hU hH_eq r₀ k
  have hnorm_succ :
      ‖ctaResidualSeq H 1 r₀ (k + 1)‖ = ‖ctaResidualSeq (diagonal lam) 1 y₀ (k + 1)‖ :=
    norm_ctaResidualSeq_one_orthogonal_conj hU hH_eq r₀ (k + 1)
  have hyk_ne : yk ≠ 0 := fun hy0 ↦ hrk (norm_eq_zero.mp (by rw [hnorm_k, hy0, norm_zero]))
  have h1 := norm_ctaResidualSeq_one_succ_sq_div_isSymm hSymm hrk
  refine ⟨h1, by rw [← h1, hnorm_succ, hnorm_k],
    norm_ctaResidualSeq_one_succ_sq_div_isSymm (isSymm_diagonal lam) hyk_ne⟩

/-- Spectral extreme-eigenvalue characterization of `‖H‖`, `‖H⁻¹‖`, and `H.l2CondNumber` for
`H.PosDef`. -/
theorem posDef_opNorm_inv_and_cond_eq_eigenvalues [Nonempty m] {H : Matrix m m ℝ}
    (hH : H.PosDef) :
    let lam := hH.isHermitian.eigenvalues; let eigs := Set.range lam
    0 < sInf eigs ∧ sInf eigs ∈ eigs ∧ sSup eigs ∈ eigs ∧
      (∀ i : m, lam i ∈ Set.Icc (sInf eigs) (sSup eigs)) ∧
      ‖H‖ = sSup eigs ∧ ‖H⁻¹‖ = (sInf eigs)⁻¹ ∧ H.l2CondNumber = sSup eigs / sInf eigs := by
  intro lam eigs; let U := hH.isHermitian.eigenvectorUnitary
  have hfin : eigs.Finite := Set.finite_range _
  have hmem_L : sSup eigs ∈ eigs := IsCompact.sSup_mem hfin.isCompact (Set.range_nonempty _)
  have hmem_μ : sInf eigs ∈ eigs := IsCompact.sInf_mem hfin.isCompact (Set.range_nonempty _)
  have hμ_pos : 0 < sInf eigs := by rcases hmem_μ with ⟨i, hi⟩; exact hi ▸ hH.eigenvalues_pos i
  have hIcc : ∀ i : m, lam i ∈ Set.Icc (sInf eigs) (sSup eigs) := fun i ↦
    ⟨csInf_le hfin.bddBelow ⟨i, rfl⟩, le_csSup hfin.bddAbove ⟨i, rfl⟩⟩
  obtain ⟨i₀⟩ := ‹Nonempty m›
  have hμL : sInf eigs ≤ sSup eigs := (hIcc i₀).1.trans (hIcc i₀).2
  have hnormH : ‖H‖ = sSup eigs := by
    rw [hH.isHermitian.l2_opNorm_eq_norm_eigenvalues]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (hμ_pos.le.trans hμL)).mpr fun i ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (hH.posSemidef.eigenvalues_nonneg i)]; exact (hIcc i).2
    · rcases hmem_L with ⟨j, hj⟩
      rw [show sSup eigs = ‖hH.isHermitian.eigenvalues j‖ by
        rw [← hj, Real.norm_of_nonneg (hH.posSemidef.eigenvalues_nonneg j)]]
      exact norm_le_pi_norm _ j
  have hspec : H = (U : Matrix m m ℝ) * diagonal lam *
      ((star U : unitaryGroup m ℝ) : Matrix m m ℝ) := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
      RCLike.ofReal_real_eq_id, Function.id_comp] using hH.isHermitian.spectral_theorem
  have hU_star_mul : ((star U : unitaryGroup m ℝ) : Matrix m m ℝ) * (U : Matrix m m ℝ) = 1 :=
    Unitary.coe_star_mul_self U
  have hH_inv : H⁻¹ = (U : Matrix m m ℝ) * diagonal (fun i ↦ (lam i)⁻¹) *
      ((star U : unitaryGroup m ℝ) : Matrix m m ℝ) := Matrix.inv_eq_right_inv <| by
    have hmul : H * ((U : Matrix m m ℝ) * diagonal (fun i ↦ (lam i)⁻¹) *
        ((star U : unitaryGroup m ℝ) : Matrix m m ℝ)) =
        (U : Matrix m m ℝ) * (diagonal lam *
          (((star U : unitaryGroup m ℝ) : Matrix m m ℝ) * (U : Matrix m m ℝ)) *
          diagonal (fun i ↦ (lam i)⁻¹)) * ((star U : unitaryGroup m ℝ) : Matrix m m ℝ) := by
      conv_lhs => rw [hspec]
      simp only [Matrix.mul_assoc]
    have hdiag_inv : (diagonal fun i ↦ lam i * (lam i)⁻¹) = (1 : Matrix m m ℝ) := by
      rw [← diagonal_one]; congr 1; ext i; exact mul_inv_cancel₀ (hH.eigenvalues_pos i).ne'
    rw [hmul, hU_star_mul, Matrix.mul_one, diagonal_mul_diagonal, hdiag_inv,
      Matrix.mul_one, Unitary.coe_mul_star_self U]
  have hnormHinv : ‖H⁻¹‖ = (sInf eigs)⁻¹ := by
    rw [hH_inv, CStarRing.norm_mul_coe_unitary _ (star U), CStarRing.norm_coe_unitary_mul U,
      l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hμ_pos.le)).mpr fun i ↦ ?_) ?_
    · rw [norm_inv, Real.norm_of_nonneg (hH.posSemidef.eigenvalues_nonneg i)]
      exact inv_anti₀ hμ_pos (hIcc i).1
    · rcases hmem_μ with ⟨j, hj⟩
      rw [← hj, ← (show ‖(lam j)⁻¹‖ = (lam j)⁻¹ by
        rw [norm_inv, Real.norm_of_nonneg (hH.posSemidef.eigenvalues_nonneg j)])]
      exact norm_le_pi_norm (fun i : m ↦ (lam i)⁻¹) j
  exact ⟨hμ_pos, hmem_μ, hmem_L, hIcc, hnormH, hnormHinv,
    by rw [l2CondNumber_def, hnormH, hnormHinv, div_eq_mul_inv]⟩

/-- **Single-step Kantorovich contraction bound for `ctaResidualStep 1`.** On `[Nonempty m]`, for
positive definite `H`, $\|F_1(r)\| \le \frac{\kappa - 1}{\kappa + 1} \|r\|$ where
$\kappa = \kappa_2(H)$. -/
theorem norm_ctaResidualStep_one_le_kantorovich [Nonempty m] {H : Matrix m m ℝ} (hH : H.PosDef)
    (r : EuclideanSpace ℝ m) :
    ‖ctaResidualStep H 1 r‖ ≤ ((H.l2CondNumber - 1) / (H.l2CondNumber + 1)) * ‖r‖ := by
  obtain ⟨hμ_pos, -, -, hIcc, -, -, hcond⟩ := posDef_opNorm_inv_and_cond_eq_eigenvalues hH
  set lam := hH.isHermitian.eigenvalues
  set μ := sInf (Set.range lam); set L := sSup (Set.range lam)
  obtain ⟨i₀⟩ := ‹Nonempty m›
  have hμL : μ ≤ L := (hIcc i₀).1.trans (hIcc i₀).2
  have hsum_pos : 0 < L + μ := add_pos (hμ_pos.trans_le hμL) hμ_pos
  let U : Matrix m m ℝ := hH.isHermitian.eigenvectorUnitary
  have hU : U ∈ Matrix.orthogonalGroup m ℝ := hH.isHermitian.eigenvectorUnitary.prop
  have hspec : H = U * diagonal lam * Uᵀ := spectral_conj_eigenvectorUnitary hH.isHermitian
  let c : Fin 1 → ℝ := fun _ ↦ 2 / (L + μ)
  have hvar := norm_ctaResidualStep_le_sum H 1 r c
  rw [Fin.sum_univ_one, Fin.val_zero, zero_add, pow_one] at hvar
  let D : Matrix m m ℝ := diagonal fun i ↦ 1 - (2 / (L + μ)) * lam i
  let y : EuclideanSpace ℝ m := Uᵀ.toEuclideanLin r
  have hdiff : r - c 0 • H.toEuclideanLin r = U.toEuclideanLin (D.toEuclideanLin y) := by
    have hr : r = U.toEuclideanLin y := by
      rw [show y = Uᵀ.toEuclideanLin r from rfl, toEuclideanLin, ← LinearMap.comp_apply,
        ← toLpLin_mul_same, orthogonal_mul_transpose_self hU, toLpLin_one, LinearMap.id_apply]
    have hHr : H.toEuclideanLin r = U.toEuclideanLin ((diagonal lam).toEuclideanLin y) := by
      conv_lhs => rw [hspec]
      simp only [y, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc]
    rw [hHr]; nth_rw 1 [hr]; rw [← map_smul, ← map_sub]; congr 1
    apply WithLp.ofLp_injective 2; ext i
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    change y.ofLp i - c 0 * ((diagonal lam *ᵥ y.ofLp) i) = (D *ᵥ y.ofLp) i
    rw [mulVec_diagonal, show D = diagonal fun j ↦ 1 - (2 / (L + μ)) * lam j from rfl,
      mulVec_diagonal]; dsimp [c]; ring
  have hrate_eq : (L - μ) / (L + μ) = (H.l2CondNumber - 1) / (H.l2CondNumber + 1) := by
    rw [hcond]
    have hdiv_add : L / μ + 1 ≠ 0 :=
      (add_pos (div_pos (hμ_pos.trans_le hμL) hμ_pos) zero_lt_one).ne'
    field_simp [hμ_pos.ne', hsum_pos.ne', hdiv_add]
  have hdiag_le : ‖D‖ ≤ (L - μ) / (L + μ) := by
    rw [show D = diagonal fun i ↦ 1 - (2 / (L + μ)) * lam i from rfl, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (div_nonneg (sub_nonneg.mpr hμL) hsum_pos.le)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, show 1 - (2 / (L + μ)) * lam i = (L + μ - 2 * lam i) / (L + μ) by
      field_simp [hsum_pos.ne'], abs_div, abs_of_pos hsum_pos]
    refine div_le_div_of_nonneg_right (abs_le.mpr ?_) hsum_pos.le
    exact ⟨by linarith [(hIcc i).2], by linarith [(hIcc i).1]⟩
  calc ‖ctaResidualStep H 1 r‖ ≤ ‖r - c 0 • H.toEuclideanLin r‖ := hvar
    _ = ‖D.toEuclideanLin y‖ := by rw [hdiff, norm_toEuclideanLin_of_mem_orthogonalGroup hU]
    _ ≤ ‖D‖ * ‖y‖ := D.l2_opNorm_mulVec y
    _ ≤ ((L - μ) / (L + μ)) * ‖r‖ := by
          rw [show y = Uᵀ.toEuclideanLin r from rfl,
            norm_transpose_toEuclideanLin_of_mem_orthogonalGroup hU]
          exact mul_le_mul_of_nonneg_right hdiag_le (norm_nonneg r)
    _ = ((H.l2CondNumber - 1) / (H.l2CondNumber + 1)) * ‖r‖ := by rw [hrate_eq]

/-- **Multi-step Kantorovich contraction bound for `ctaResidualSeq 1`.** -/
theorem norm_ctaResidualSeq_one_le_kantorovich [Nonempty m] {H : Matrix m m ℝ} (hH : H.PosDef)
    (r₀ : EuclideanSpace ℝ m) (k : ℕ) :
    ‖ctaResidualSeq H 1 r₀ k‖ ≤
      ((H.l2CondNumber - 1) / (H.l2CondNumber + 1)) ^ k * ‖r₀‖ := by
  have h1le : 1 ≤ H.l2CondNumber := one_le_l2CondNumber hH.isUnit
  have hρ0 : 0 ≤ (H.l2CondNumber - 1) / (H.l2CondNumber + 1) :=
    div_nonneg (sub_nonneg.mpr h1le) (by linarith)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ctaResidualSeq_succ, pow_succ']
    exact (norm_ctaResidualStep_one_le_kantorovich hH _).trans
      ((mul_le_mul_of_nonneg_left ih hρ0).trans_eq (by ring))

/-- **Global convergence of `ctaResidualSeq 1` to `0` for positive definite `H`.** -/
theorem tendsto_ctaResidualSeq_one_posDef {H : Matrix m m ℝ} (hH : H.PosDef)
    (r₀ : EuclideanSpace ℝ m) :
    Filter.Tendsto (ctaResidualSeq H 1 r₀) Filter.atTop (nhds 0) := by
  rcases isEmpty_or_nonempty m with hm_empty | hm_nonempty
  · exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun _ ↦ Subsingleton.elim _ _)
  · rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
    have h1le : 1 ≤ H.l2CondNumber := one_le_l2CondNumber hH.isUnit
    set ρ := (H.l2CondNumber - 1) / (H.l2CondNumber + 1)
    have hρ0 : 0 ≤ ρ := div_nonneg (sub_nonneg.mpr h1le) (by linarith)
    have hρ1 : ρ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hpow : Filter.Tendsto (fun k : ℕ ↦ ρ ^ k * ‖r₀‖) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const ‖r₀‖
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_ctaResidualSeq_one_le_kantorovich hH r₀ k) hpow

/-- **Simultaneous convergence of `H` and `diagonal lam` residual orbits to `0`.** -/
theorem tendsto_ctaResidualSeq_one_orthogonal_conj {H U : Matrix m m ℝ} {lam : m → ℝ}
    (hH : H.PosDef) (hU : U ∈ Matrix.orthogonalGroup m ℝ) (hH_eq : H = U * diagonal lam * Uᵀ)
    (r₀ : EuclideanSpace ℝ m) :
    Filter.Tendsto (ctaResidualSeq H 1 r₀) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (ctaResidualSeq (diagonal lam) 1 (Uᵀ.toEuclideanLin r₀))
        Filter.atTop (nhds 0) := by
  have hr_lim := tendsto_ctaResidualSeq_one_posDef hH r₀
  refine ⟨hr_lim, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hr_lim ⊢; simp only [sub_zero] at hr_lim ⊢
  exact hr_lim.congr fun k ↦ norm_ctaResidualSeq_one_orthogonal_conj hU hH_eq r₀ k

end HomogeneityAndConvergence

/-! ### One-Step Convergence at Exact and Approximate Eigenvectors -/

section EigenvectorBounds
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- For any matrix `H` and nonzero eigenvalue `lam ≠ 0`, every vector satisfying
`H.toEuclideanLin r₀ = lam • r₀` is annihilated in one step by `ctaResidualStep 1`. -/
theorem ctaResidualStep_one_of_eigenvector_ne_zero {H : Matrix m m ℝ} {r₀ : EuclideanSpace ℝ m}
    {lam : ℝ} (hlam : lam ≠ 0) (heig : H.toEuclideanLin r₀ = lam • r₀) :
    ctaResidualStep H 1 r₀ = 0 := by
  have hle := norm_ctaResidualStep_le_sum H 1 r₀ (fun _ ↦ lam⁻¹)
  rw [Fin.sum_univ_one, Fin.val_zero, zero_add, pow_one, heig, smul_smul,
    inv_mul_cancel₀ hlam, one_smul, sub_self, norm_zero] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- **One-step exact vanishing on nonzero eigenvectors of a positive definite matrix.** -/
theorem ctaResidualStep_one_of_eigenvector {H : Matrix m m ℝ} (hH : H.PosDef)
    {r₀ : EuclideanSpace ℝ m} {lam : ℝ} (hr₀ : r₀ ≠ 0) (heig : H.toEuclideanLin r₀ = lam • r₀) :
    ctaResidualStep H 1 r₀ = 0 := by
  have hlam_pos : 0 < lam := by
    have hdot_pos : 0 < dotProduct r₀.ofLp (H *ᵥ r₀.ofLp) :=
      hH.dotProduct_mulVec_pos (fun h0 ↦ hr₀ (WithLp.ofLp_injective 2 h0))
    have hpos_inner : 0 < ⟪r₀, H.toEuclideanLin r₀⟫_ℝ := by
      rwa [← ctaMoment_one_eq_inner, ctaMoment_one_eq_dotProduct]
    rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq] at hpos_inner
    exact pos_of_mul_pos_left hpos_inner (sq_nonneg _)
  exact ctaResidualStep_one_of_eigenvector_ne_zero hlam_pos.ne' heig

/-- **One-step orbit vanishing on nonzero eigenvectors of a positive definite matrix.** -/
theorem ctaResidualSeq_one_apply_one_of_eigenvector {H : Matrix m m ℝ} (hH : H.PosDef)
    {r₀ : EuclideanSpace ℝ m} {lam : ℝ} (hr₀ : r₀ ≠ 0) (heig : H.toEuclideanLin r₀ = lam • r₀) :
    ctaResidualSeq H 1 r₀ 1 = 0 := by
  rw [ctaResidualSeq_succ, ctaResidualSeq_zero]
  exact ctaResidualStep_one_of_eigenvector hH hr₀ heig

/-- **Variational linear residual bound for an `ε`-approximate eigenvector.** -/
theorem norm_ctaResidualStep_one_le_div_of_approx_eigenvector {H : Matrix m m ℝ} {lam ε : ℝ}
    {r₀ e : EuclideanSpace ℝ m} (hlam : 0 < lam) (heig : H.toEuclideanLin r₀ = lam • r₀ + e)
    (he : ‖e‖ ≤ ε) : ‖ctaResidualStep H 1 r₀‖ ≤ ε / lam := by
  have hle := norm_ctaResidualStep_le_sum H 1 r₀ (fun _ ↦ lam⁻¹)
  rw [Fin.sum_univ_one, Fin.val_zero, zero_add, pow_one, heig, smul_add, smul_smul,
    inv_mul_cancel₀ hlam.ne', one_smul, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam)] at hle
  exact hle.trans ((mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hlam.le)).trans_eq (by ring))

/-- **Square-root residual bound for an `ε`-approximate unit eigenvector.** -/
theorem norm_ctaResidualStep_one_le_sqrt_div_of_approx_eigenvector {H : Matrix m m ℝ} {lam ε : ℝ}
    {r₀ e : EuclideanSpace ℝ m} (hlam : 0 < lam) (heig : H.toEuclideanLin r₀ = lam • r₀ + e)
    (hr₀ : ‖r₀‖ = 1) (he : ‖e‖ ≤ ε) :
    ‖ctaResidualStep H 1 r₀‖ ≤ Real.sqrt (ε / lam) := by
  have h1 : ‖ctaResidualStep H 1 r₀‖ ≤ 1 := (norm_ctaResidualStep_le_norm H 1 r₀).trans_eq hr₀
  have hdiv := norm_ctaResidualStep_one_le_div_of_approx_eigenvector hlam heig he
  refine Real.le_sqrt_of_sq_le ?_
  calc ‖ctaResidualStep H 1 r₀‖ ^ 2 = ‖ctaResidualStep H 1 r₀‖ * ‖ctaResidualStep H 1 r₀‖ := sq _
    _ ≤ 1 * (ε / lam) := mul_le_mul h1 hdiv (norm_nonneg _) zero_le_one
    _ = ε / lam := one_mul _

/-- **Unconditional condition-number residual bound for an `ε`-approximate unit eigenvector.** -/
theorem norm_ctaResidualStep_one_le_two_mul_sqrt_cond_of_approx_eigenvector [Nonempty m]
    {H : Matrix m m ℝ} (hH : H.PosDef) {lam ε : ℝ} {r₀ e : EuclideanSpace ℝ m}
    (hlam : 0 < lam) (heig : H.toEuclideanLin r₀ = lam • r₀ + e) (hr₀ : ‖r₀‖ = 1)
    (he : ‖e‖ ≤ ε) :
    ‖ctaResidualStep H 1 r₀‖ ≤ 2 * Real.sqrt (H.l2CondNumber * ε / lam) := by
  have h1le : 1 ≤ H.l2CondNumber := one_le_l2CondNumber hH.isUnit
  have hdiv0 : 0 ≤ ε / lam := div_nonneg ((norm_nonneg e).trans he) hlam.le
  have hcond_le : ε / lam ≤ 2 ^ 2 * (H.l2CondNumber * ε / lam) := by
    have hmul := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 2 ^ 2 * H.l2CondNumber) hdiv0
    linarith [show (2 ^ 2 * H.l2CondNumber) * (ε / lam) =
      2 ^ 2 * (H.l2CondNumber * ε / lam) by ring]
  calc ‖ctaResidualStep H 1 r₀‖
      ≤ Real.sqrt (ε / lam) :=
          norm_ctaResidualStep_one_le_sqrt_div_of_approx_eigenvector hlam heig hr₀ he
    _ ≤ Real.sqrt (2 ^ 2 * (H.l2CondNumber * ε / lam)) := Real.sqrt_le_sqrt hcond_le
    _ = 2 * Real.sqrt (H.l2CondNumber * ε / lam) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- **Moment-expansion operator-norm bound.** For symmetric `H`, if `0 < lam`, `lam ≤ ‖H‖`,
`H.toEuclideanLin r₀ = lam • r₀ + e`, `‖r₀‖ = 1`, `‖e‖ ≤ ε`, and `ε ≤ lam ^ 2 / (4 * ‖H‖)`, then
`0 < lam ^ 2 - 2 * ‖H‖ * ε` and the exact moment identity yields
`‖ctaResidualStep H 1 r₀‖ ^ 2 ≤ (2 * ‖H‖ * ε) / (lam ^ 2 - 2 * ‖H‖ * ε)` and
`(2 * ‖H‖ * ε) / (lam ^ 2 - 2 * ‖H‖ * ε) ≤ 4 * ‖H‖ * ε / lam ^ 2`. -/
theorem norm_ctaResidualStep_one_sq_le_four_mul_opNorm_of_le_div_opNorm
    {H : Matrix m m ℝ} (hH : H.IsSymm) {lam ε : ℝ} {r₀ e : EuclideanSpace ℝ m}
    (hlam : 0 < lam) (hlam_le : lam ≤ ‖H‖) (heig : H.toEuclideanLin r₀ = lam • r₀ + e)
    (hr₀ : ‖r₀‖ = 1) (he : ‖e‖ ≤ ε) (hε : ε ≤ lam ^ 2 / (4 * ‖H‖)) :
    0 < lam ^ 2 - 2 * ‖H‖ * ε ∧
      ‖ctaResidualStep H 1 r₀‖ ^ 2 ≤ (2 * ‖H‖ * ε) / (lam ^ 2 - 2 * ‖H‖ * ε) ∧
      (2 * ‖H‖ * ε) / (lam ^ 2 - 2 * ‖H‖ * ε) ≤ 4 * ‖H‖ * ε / lam ^ 2 := by
  have hε0 : 0 ≤ ε := (norm_nonneg e).trans he
  have hH_pos : 0 < ‖H‖ := hlam.trans_le hlam_le
  have h2Hε_le : 2 * ‖H‖ * ε ≤ lam ^ 2 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ 4 * ‖H‖)
    rw [mul_div_cancel₀ _ (by positivity)] at hmul; linarith
  have hden_pos : 0 < lam ^ 2 - 2 * ‖H‖ * ε := by linarith [sq_pos_of_pos hlam]
  have habs_re : |⟪r₀, e⟫_ℝ| ≤ ε := by
    simpa only [hr₀, one_mul] using (abs_real_inner_le_norm r₀ e).trans (by rwa [hr₀, one_mul])
  have habs_rHe : |⟪r₀, H.toEuclideanLin e⟫_ℝ| ≤ ‖H‖ * ε :=
    ((abs_real_inner_le_norm r₀ _).trans (by rw [hr₀, one_mul]; exact H.l2_opNorm_mulVec e)).trans
      (mul_le_mul_of_nonneg_left he hH_pos.le)
  have hφ1 : ctaMoment H r₀ 1 = lam + ⟪r₀, e⟫_ℝ := by
    rw [ctaMoment_one_eq_inner, heig, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hr₀, one_pow, mul_one]
  have hφ2_alt : ctaMoment H r₀ 2 = lam ^ 2 + lam * ⟪r₀, e⟫_ℝ + ⟪r₀, H.toEuclideanLin e⟫_ℝ := by
    have hH2 : (H ^ 2).toEuclideanLin r₀ = (lam ^ 2) • r₀ + lam • e + H.toEuclideanLin e := by
      rw [sq, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, ← toEuclideanLin, heig,
        map_add, map_smul, heig, smul_add, smul_smul, ← sq]
    rw [ctaMoment_def, hH2, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hr₀, one_pow, mul_one]
  have h3 : lam * ε ≤ ‖H‖ * ε := mul_le_mul_of_nonneg_right hlam_le hε0
  have hφ2_ge : lam ^ 2 - 2 * ‖H‖ * ε ≤ ctaMoment H r₀ 2 := by
    linarith [show -(lam * ε) ≤ lam * ⟪r₀, e⟫_ℝ by nlinarith [(abs_le.mp habs_re).1],
      (abs_le.mp habs_rHe).1]
  have hφ2_pos : 0 < ctaMoment H r₀ 2 := hden_pos.trans_le hφ2_ge
  have hnum_le : ctaMoment H r₀ 2 - (ctaMoment H r₀ 1) ^ 2 ≤ 2 * ‖H‖ * ε := by
    have hident : ctaMoment H r₀ 2 - (ctaMoment H r₀ 1) ^ 2 =
        -lam * ⟪r₀, e⟫_ℝ + ⟪r₀, H.toEuclideanLin e⟫_ℝ - ⟪r₀, e⟫_ℝ ^ 2 := by rw [hφ2_alt, hφ1]; ring
    linarith [show -lam * ⟪r₀, e⟫_ℝ ≤ lam * ε by nlinarith [(abs_le.mp habs_re).1],
      (abs_le.mp habs_rHe).2, sq_nonneg ⟪r₀, e⟫_ℝ]
  have hstep_sq : ‖ctaResidualStep H 1 r₀‖ ^ 2 =
      (ctaMoment H r₀ 2 - (ctaMoment H r₀ 1) ^ 2) / ctaMoment H r₀ 2 := by
    rw [norm_ctaResidualStep_one_sq hH, hr₀, one_pow]; field_simp [hφ2_pos.ne']
  refine ⟨hden_pos, hstep_sq ▸ div_le_div₀ (by positivity) hnum_le hden_pos hφ2_ge, ?_⟩
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by linarith : lam ^ 2 / 2 ≤ _)).trans_eq (by ring)

/-- **Unconditional pre-`κ` operator-norm squared residual bound.** -/
theorem norm_ctaResidualStep_one_sq_le_four_mul_opNorm_of_approx_eigenvector
    {H : Matrix m m ℝ} {lam ε : ℝ} {r₀ e : EuclideanSpace ℝ m}
    (hlam : 0 < lam) (hlam_le : lam ≤ ‖H‖) (heig : H.toEuclideanLin r₀ = lam • r₀ + e)
    (hr₀ : ‖r₀‖ = 1) (he : ‖e‖ ≤ ε) :
    ‖ctaResidualStep H 1 r₀‖ ^ 2 ≤ 4 * ‖H‖ * ε / lam ^ 2 := by
  have hε0 : 0 ≤ ε := (norm_nonneg e).trans he
  have h := norm_ctaResidualStep_one_le_sqrt_div_of_approx_eigenvector hlam heig hr₀ he
  have hsq : ‖ctaResidualStep H 1 r₀‖ ^ 2 ≤ ε / lam :=
    (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt (div_nonneg hε0 hlam.le))
  exact (hsq.trans_eq (by field_simp [hlam.ne'] : ε / lam = (lam * ε) / lam ^ 2)).trans
    (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg lam))

end EigenvectorBounds

end Papers.arxiv_2304_12168
