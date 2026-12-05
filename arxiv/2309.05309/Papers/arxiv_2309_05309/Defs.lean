module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Tsipinakis, Panos Parpas, "Simba: A
   Scalable Bilevel Preconditioned Gradient Method for Fast Evasion of Flat Areas and Saddle
   Points", arXiv:2309.05309v1, https://arxiv.org/abs/2309.05309. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Filter.Extr

/-!
# Multilevel Galerkin Models, Truncated-SVD Preconditioners, and Coordinate Sampling

This module formalizes under standard Lean axioms the Euclidean matrix-operator infrastructure,
full-rank bilevel transfer operators, standard Galerkin coarse quadratic models, truncated-SVD
eigenvalue-floored inverse-square-root preconditioners, the Simba coarse/fine search directions and
exponential-moving-average (EMA) momentum iteration, and uniform-sampling-without-replacement
coordinate restriction operators.

## Main declarations

- `Papers.arxiv_2309_05309.euclidCLM`, `Papers.arxiv_2309_05309.l2OpNorm`,
  `Papers.arxiv_2309_05309.opNormBound`, `Papers.arxiv_2309_05309.outerProd`,
  `Papers.arxiv_2309_05309.matrixOuterProd`: Euclidean matrix operators, $\ell_2$ norms, joint
  transfer norm bound $\omega$, and vector/matrix outer products.
- `Papers.arxiv_2309_05309.IsTransferPair`, `Papers.arxiv_2309_05309.coarseSearchDir`,
  `Papers.arxiv_2309_05309.galerkinCoarseModel`,
  `Papers.arxiv_2309_05309.coarseSearchDir_galerkin`,
  `Papers.arxiv_2309_05309.posDef_reduced_of_isTransferPair`,
  `Papers.arxiv_2309_05309.isMinOn_galerkinCoarseModel_iff`: full-rank transpose transfer pairs
  and unique global minimization of the Galerkin coarse model.
- `Papers.arxiv_2309_05309.sortedEigenvalues`, `Papers.arxiv_2309_05309.sortedEigenvectorBasis`,
  `Papers.arxiv_2309_05309.truncatedEigenvectorMatrix`,
  `Papers.arxiv_2309_05309.flooredEigenvalue`, `Papers.arxiv_2309_05309.regPrecond`,
  `Papers.arxiv_2309_05309.regSqrtPrecond`, `Papers.arxiv_2309_05309.regInvSqrtPrecond`:
  spectral ordering, leading-eigenvector matrix $\mathbf{U}_r$, floored eigenvalues, and
  truncated-SVD regularized preconditioners with spectral, Loewner, and exact rank-one action laws.
- `Papers.arxiv_2309_05309.simbaCoarsePrecond`, `Papers.arxiv_2309_05309.simbaCoarseModel`,
  `Papers.arxiv_2309_05309.simbaCoarseDir`, `Papers.arxiv_2309_05309.simbaFinePrecond`,
  `Papers.arxiv_2309_05309.simbaFineDir`, `Papers.arxiv_2309_05309.SimbaMomentumState`,
  `Papers.arxiv_2309_05309.simbaMomentumStep`, `Papers.arxiv_2309_05309.simbaMomentumIter`:
  Simba coarse/fine models, closed-form preconditioned directions, and EMA momentum iterates.
- `Papers.arxiv_2309_05309.coordRestriction`, `Papers.arxiv_2309_05309.coordProlongation`,
  `Papers.arxiv_2309_05309.CoordSample`,
  `Papers.arxiv_2309_05309.expectation_norm_coordSample_sq`,
  `Papers.arxiv_2309_05309.exists_coordSample_norm_sq_ge`: coordinate-sampling transfer operators,
  exact uniform-without-replacement expectation identity, and pigeonhole coarse-capture bound.

## Source correspondence

- `\label{alg: alg}`: `SimbaMomentumState`, `simbaMomentumStep`, `simbaMomentumIter`,
  `simbaMomentumStep_zero_beta`.
- `\label{eq: coarse model}`, `\label{eq:galerkinModel}`: `coarseSearchDir`, `galerkinCoarseModel`,
  `posDef_reduced_of_isTransferPair`, `isMinOn_galerkinCoarseModel_iff`, `coarseSearchDir_galerkin`.
- `\label{eq:coarseModelNew}`, `\label{eq: Q_l inverse}`:
  `flooredEigenvalue`, `flooredDiagMatrix`, `flooredSqrtDiagMatrix`, `flooredInvSqrtDiagMatrix`,
  `regPrecond`, `regSqrtPrecond`, `regInvSqrtPrecond`, `simbaCoarsePrecond`, `simbaCoarseModel`,
  `simbaCoarseDir`, `isMinOn_simbaCoarseModel_iff`, `coarseSearchDir_simbaCoarseModel`,
  `simbaFinePrecond`, `simbaFineDir`, `matrixOuterProd`.
- `\label{def: P}`: `coordRestriction`, `coordProlongation`, `isTransferPair_coordRestriction`,
  `CoordSample`, `expectation_norm_coordSample_sq`, `exists_coordSample_norm_sq_ge`,
  `exists_coordSample_norm_ge`.
- `\label{ass: P}`, `\label{ineq: bounds on full preconditioner}`: `IsTransferPair`, `opNormBound`,
  `inner_prolong_regInvSqrtPrecond_restrict_le`, `le_inner_prolong_regInvSqrtPrecond_restrict`,
  `posSemidef_sub_prolong_regInvSqrtPrecond_restrict`,
  `posSemidef_prolong_regInvSqrtPrecond_restrict_sub`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2309_05309

noncomputable section

/-! ### Euclidean matrix-operator infrastructure -/

section MatrixOperators

section Basic
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Continuous linear map on `EuclideanSpace` induced by a real matrix `A : Matrix ι κ ℝ`. -/
def euclidCLM (A : Matrix ι κ ℝ) : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
  A.toEuclideanLin.toContinuousLinearMap
theorem euclidCLM_def (A : Matrix ι κ ℝ) :
    euclidCLM A = A.toEuclideanLin.toContinuousLinearMap := rfl
@[simp, grind =] theorem ofLp_euclidCLM_apply (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    (euclidCLM A x).ofLp = A *ᵥ x.ofLp := rfl
@[simp, grind =] theorem euclidCLM_zero : euclidCLM (0 : Matrix ι κ ℝ) = 0 := by ext x i; simp

/-- `euclidCLM` preserves matrix addition. -/
theorem euclidCLM_add (A B : Matrix ι κ ℝ) : euclidCLM (A + B) = euclidCLM A + euclidCLM B := by
  ext x i; simp [Matrix.add_mulVec]

/-- `euclidCLM` preserves matrix subtraction. -/
theorem euclidCLM_sub (A B : Matrix ι κ ℝ) : euclidCLM (A - B) = euclidCLM A - euclidCLM B := by
  ext x i; simp [Matrix.sub_mulVec]

/-- `euclidCLM` preserves scalar multiplication. -/
theorem euclidCLM_smul (c : ℝ) (A : Matrix ι κ ℝ) : euclidCLM (c • A) = c • euclidCLM A := by
  ext x i; simp [Matrix.smul_mulVec]

/-- Euclidean $\ell_2$ operator norm $\|\mathbf{A}\|_2$ of a real matrix `A : Matrix ι κ ℝ`. -/
def l2OpNorm (A : Matrix ι κ ℝ) : ℝ := ‖euclidCLM A‖
theorem l2OpNorm_def (A : Matrix ι κ ℝ) : l2OpNorm A = ‖euclidCLM A‖ := rfl
@[simp, grind =] theorem l2OpNorm_zero : l2OpNorm (0 : Matrix ι κ ℝ) = 0 := by simp [l2OpNorm_def]

/-- The $\ell_2$ operator norm of any matrix is nonnegative. -/
theorem l2OpNorm_nonneg (A : Matrix ι κ ℝ) : 0 ≤ l2OpNorm A := norm_nonneg (euclidCLM A)

/-- Fundamental submultiplicative bound `‖euclidCLM A x‖ ≤ l2OpNorm A * ‖x‖`. -/
theorem norm_euclidCLM_le (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    ‖euclidCLM A x‖ ≤ l2OpNorm A * ‖x‖ := (euclidCLM A).le_opNorm x

/-- Characterization of upper bounds `l2OpNorm A ≤ C` for `0 ≤ C`. -/
theorem l2OpNorm_le_iff {A : Matrix ι κ ℝ} {C : ℝ} (hC : 0 ≤ C) :
    l2OpNorm A ≤ C ↔ ∀ x : EuclideanSpace ℝ κ, ‖euclidCLM A x‖ ≤ C * ‖x‖ :=
  ContinuousLinearMap.opNorm_le_iff hC

end Basic
@[simp, grind =] theorem euclidCLM_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    euclidCLM (1 : Matrix ι ι ℝ) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) := by ext x i; simp
private theorem inner_euclidCLM_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪x, euclidCLM A x⟫_ℝ = star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

section Mul
variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- Matrix multiplication corresponds to operator composition under `euclidCLM`. -/
theorem euclidCLM_mul (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) :
    euclidCLM (A * B) = (euclidCLM A).comp (euclidCLM B) := by ext x i; simp [Matrix.mulVec_mulVec]

/-- Pointwise form of `euclidCLM_mul`. -/
theorem euclidCLM_mul_apply (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) (x : EuclideanSpace ℝ μ) :
    euclidCLM (A * B) x = euclidCLM A (euclidCLM B x) := by
  rw [euclidCLM_mul, ContinuousLinearMap.comp_apply]

/-- Submultiplicativity of `l2OpNorm` under matrix multiplication. -/
theorem l2OpNorm_mul_le (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) :
    l2OpNorm (A * B) ≤ l2OpNorm A * l2OpNorm B := by
  rw [l2OpNorm_def, euclidCLM_mul]
  exact ContinuousLinearMap.opNorm_comp_le (euclidCLM A) (euclidCLM B)

end Mul

section Adjoint
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The Hilbert-space adjoint of `euclidCLM A` is `euclidCLM Aᵀ`. -/
theorem adjoint_euclidCLM (A : Matrix ι κ ℝ) : (euclidCLM A).adjoint = euclidCLM Aᵀ := by
  apply ContinuousLinearMap.coe_injective
  change ((euclidCLM A).adjoint : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) =
    (Aᵀ).toEuclideanLin
  rw [euclidCLM_def, ← LinearMap.adjoint_eq_toCLM_adjoint,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  simp [Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Adjoint relation for `euclidCLM` in the right slot of the Euclidean inner product. -/
theorem inner_euclidCLM_right (A : Matrix ι κ ℝ)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ⟪x, euclidCLM A y⟫_ℝ = ⟪euclidCLM Aᵀ x, y⟫_ℝ := by
  rw [← adjoint_euclidCLM, ContinuousLinearMap.adjoint_inner_left]

/-- Adjoint relation for `euclidCLM` in the left slot of the Euclidean inner product. -/
theorem inner_euclidCLM_left (A : Matrix ι κ ℝ)
    (x : EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ ι) :
    ⟪euclidCLM A x, y⟫_ℝ = ⟪x, euclidCLM Aᵀ y⟫_ℝ := by
  rw [real_inner_comm, inner_euclidCLM_right, real_inner_comm]

/-- Transposition preserves the Euclidean $\ell_2$ operator norm. -/
@[simp, grind =] theorem l2OpNorm_transpose (A : Matrix ι κ ℝ) : l2OpNorm Aᵀ = l2OpNorm A := by
  rw [l2OpNorm_def, ← adjoint_euclidCLM, ContinuousLinearMap.adjoint.norm_map, ← l2OpNorm_def]

end Adjoint

end MatrixOperators

section OuterProdAndOpNormBound
variable {n n_l : ℕ}

/-- Joint operator norm bound $\omega := \max\{\|\mathbf{R}\|_2, \|\mathbf{P}\|_2\}$. -/
def opNormBound (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ) : ℝ :=
  max (l2OpNorm R) (l2OpNorm P)
theorem opNormBound_def (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ) :
    opNormBound R P = max (l2OpNorm R) (l2OpNorm P) := rfl

/-- `l2OpNorm R` is bounded above by `opNormBound R P`. -/
theorem l2OpNorm_left_le_opNormBound (R : Matrix (Fin n_l) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n_l) ℝ) : l2OpNorm R ≤ opNormBound R P := le_max_left _ _

/-- `l2OpNorm P` is bounded above by `opNormBound R P`. -/
theorem l2OpNorm_right_le_opNormBound (R : Matrix (Fin n_l) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n_l) ℝ) : l2OpNorm P ≤ opNormBound R P := le_max_right _ _

/-- `opNormBound R P` is always nonnegative. -/
theorem opNormBound_nonneg (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ) :
    0 ≤ opNormBound R P := (l2OpNorm_nonneg R).trans (l2OpNorm_left_le_opNormBound R P)

/-- When `P = Rᵀ`, `opNormBound R P` equals `l2OpNorm R`. -/
theorem opNormBound_eq_of_transpose {R : Matrix (Fin n_l) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n_l) ℝ} (hP : P = Rᵀ) : opNormBound R P = l2OpNorm R := by
  rw [opNormBound_def, hP, l2OpNorm_transpose, max_self]

/-- Rank-one outer product matrix $\mathbf{v}\mathbf{v}^T$ of a Euclidean vector `v`. -/
def outerProd {ι : Type*} (v : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.vecMulVec v.ofLp v.ofLp
theorem outerProd_def {ι : Type*} (v : EuclideanSpace ℝ ι) :
    outerProd v = Matrix.vecMulVec v.ofLp v.ofLp := rfl
@[simp, grind =] theorem outerProd_apply {ι : Type*} (v : EuclideanSpace ℝ ι) (i j : ι) :
    outerProd v i j = v.ofLp i * v.ofLp j := rfl

/-- Matrix outer product $\mathbf{G}\mathbf{G}^T \in \mathbb{R}^{n_\ell \times n_\ell}$ of a
matrix-valued coarse gradient $\mathbf{G} \in \mathbb{R}^{n_\ell \times d}$. -/
def matrixOuterProd {d : ℕ} (G : Matrix (Fin n_l) (Fin d) ℝ) : Matrix (Fin n_l) (Fin n_l) ℝ :=
  G * Gᵀ
theorem matrixOuterProd_def {d : ℕ} (G : Matrix (Fin n_l) (Fin d) ℝ) :
    matrixOuterProd G = G * Gᵀ := rfl
@[simp, grind =] theorem matrixOuterProd_apply {d : ℕ} (G : Matrix (Fin n_l) (Fin d) ℝ)
    (i j : Fin n_l) : matrixOuterProd G i j = ∑ k : Fin d, G i k * G j k := by
  simp [matrixOuterProd_def, Matrix.mul_apply]

/-- Every matrix outer product `G * Gᵀ` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_matrixOuterProd {d : ℕ} (G : Matrix (Fin n_l) (Fin d) ℝ) :
    (matrixOuterProd G).IsHermitian := by
  ext i j; simp [matrixOuterProd_def, Matrix.mul_apply, mul_comm]

/-- Every matrix outer product `G * Gᵀ` is positive semidefinite. -/
theorem posSemidef_matrixOuterProd {d : ℕ} (G : Matrix (Fin n_l) (Fin d) ℝ) :
    (matrixOuterProd G).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_matrixOuterProd G) fun x ↦ ?_
  have h : star x ⬝ᵥ (matrixOuterProd G *ᵥ x) = (Gᵀ *ᵥ x) ⬝ᵥ (Gᵀ *ᵥ x) := by
    rw [matrixOuterProd_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, star_trivial,
      Matrix.mulVec_transpose]
  rw [h]; exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg ((Gᵀ *ᵥ x) k)

/-- Every vector outer product `outerProd v` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_outerProd {ι : Type*} (v : EuclideanSpace ℝ ι) :
    (outerProd v).IsHermitian := by ext i j; simp [mul_comm]

/-- Every finite-dimensional vector outer product `outerProd v` is positive semidefinite. -/
theorem posSemidef_outerProd {ι : Type*} [Finite ι] (v : EuclideanSpace ℝ ι) :
    (outerProd v).PosSemidef := by
  let _ := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_outerProd v) fun x ↦ ?_
  have h : star x ⬝ᵥ (outerProd v *ᵥ x) = (∑ i : ι, x i * v.ofLp i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, outerProd_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum, Finset.sum_mul, sq]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h]; exact sq_nonneg _

/-- Action of `euclidCLM (outerProd v)` on `x`: `euclidCLM (outerProd v) x = ⟪v, x⟫_ℝ • v`. -/
@[simp, grind =] theorem euclidCLM_outerProd_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v x : EuclideanSpace ℝ ι) : euclidCLM (outerProd v) x = ⟪v, x⟫_ℝ • v := by
  ext i
  simp only [ofLp_euclidCLM_apply, Matrix.mulVec, dotProduct, outerProd_apply, PiLp.smul_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic form of `outerProd v`: `⟪x, euclidCLM (outerProd v) x⟫_ℝ = ⟪v, x⟫_ℝ ^ 2`. -/
@[grind =] theorem inner_euclidCLM_outerProd_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v x : EuclideanSpace ℝ ι) : ⟪x, euclidCLM (outerProd v) x⟫_ℝ = ⟪v, x⟫_ℝ ^ 2 := by
  rw [euclidCLM_outerProd_apply, inner_smul_right, real_inner_comm x v, sq]

/-- Congruence equivariance of `outerProd`: `R * outerProd v * Rᵀ = outerProd (euclidCLM R v)`. -/
theorem mul_outerProd_mul_transpose (R : Matrix (Fin n_l) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : R * outerProd v * Rᵀ = outerProd (euclidCLM R v) := by
  ext i j
  simp only [Matrix.mul_apply, outerProd_apply, Matrix.transpose_apply, ofLp_euclidCLM_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

end OuterProdAndOpNormBound

/-! ### Transfer operators and standard Galerkin coarse model -/

section TransferAndGalerkin
variable {n n_l : ℕ}

/-- Full-rank transpose transfer-operator assumption on `R` and `P`: `P = Rᵀ` and `P.rank = n_l`. -/
def IsTransferPair (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ) : Prop :=
  P = Rᵀ ∧ P.rank = n_l
theorem isTransferPair_def (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ) :
    IsTransferPair R P ↔ P = Rᵀ ∧ P.rank = n_l := Iff.rfl
@[simp, grind =] theorem isTransferPair_iff (R : Matrix (Fin n_l) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n_l) ℝ) : IsTransferPair R P ↔ P = Rᵀ ∧ P.rank = n_l := Iff.rfl

/-- Full column rank `P.rank = n_l` implies injectivity of `P.mulVec`. -/
theorem injective_mulVec_of_isTransferPair {R : Matrix (Fin n_l) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n_l) ℝ} (hRP : IsTransferPair R P) : Function.Injective P.mulVec := by
  have hrank : Module.finrank ℝ (LinearMap.range P.mulVecLin) = n_l := hRP.2
  have hdim := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [hrank, Module.finrank_fin_fun] at hdim
  have hker0 : Module.finrank ℝ (LinearMap.ker P.mulVecLin) = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)

/-- Under `IsTransferPair R P`, the prolongation operator `euclidCLM P` is injective. -/
theorem injective_euclidCLM_of_isTransferPair {R : Matrix (Fin n_l) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n_l) ℝ} (hRP : IsTransferPair R P) :
    Function.Injective (euclidCLM P) := fun _ _ hxy ↦
  WithLp.ofLp_injective 2 (injective_mulVec_of_isTransferPair hRP (congr_arg WithLp.ofLp hxy))

/-- When `0 < n_l` and `IsTransferPair R P` holds, `0 < l2OpNorm R`. -/
theorem l2OpNorm_pos_of_isTransferPair {R : Matrix (Fin n_l) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n_l) ℝ} (hRP : IsTransferPair R P) (hn_l : 0 < n_l) :
    0 < l2OpNorm R := by
  rw [show l2OpNorm R = l2OpNorm P by rw [hRP.1, l2OpNorm_transpose]]
  let e0 : EuclideanSpace ℝ (Fin n_l) := EuclideanSpace.single ⟨0, hn_l⟩ (1 : ℝ)
  have he0 : e0 ≠ 0 := fun h0 ↦ by
    have h1 : e0.ofLp ⟨0, hn_l⟩ = 0 := by simp [h0]
    simp [e0] at h1
  have hPe0 : euclidCLM P e0 ≠ 0 := fun h0 ↦
    he0 (injective_euclidCLM_of_isTransferPair hRP (by rw [h0, map_zero]))
  nlinarith [norm_pos_iff.mpr hPe0, norm_euclidCLM_le P e0, norm_pos_iff.mpr he0]

/-- When `0 < n_l` and `IsTransferPair R P` holds, `0 < opNormBound R P`. -/
theorem opNormBound_pos_of_isTransferPair {R : Matrix (Fin n_l) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n_l) ℝ} (hRP : IsTransferPair R P) (hn_l : 0 < n_l) :
    0 < opNormBound R P :=
  (l2OpNorm_pos_of_isTransferPair hRP hn_l).trans_le (l2OpNorm_left_le_opNormBound R P)

/-- Fine-level search direction `d = P (y^* - y_0)` lifted from `y^*` and `y_0`. -/
def coarseSearchDir (P : Matrix (Fin n) (Fin n_l) ℝ)
    (yStar y0 : EuclideanSpace ℝ (Fin n_l)) : EuclideanSpace ℝ (Fin n) := euclidCLM P (yStar - y0)
theorem coarseSearchDir_def (P : Matrix (Fin n) (Fin n_l) ℝ)
    (yStar y0 : EuclideanSpace ℝ (Fin n_l)) :
    coarseSearchDir P yStar y0 = euclidCLM P (yStar - y0) := rfl
@[simp, grind =] theorem coarseSearchDir_self (P : Matrix (Fin n) (Fin n_l) ℝ)
    (y0 : EuclideanSpace ℝ (Fin n_l)) : coarseSearchDir P y0 y0 = 0 := by simp [coarseSearchDir_def]
@[simp, grind =] theorem ofLp_coarseSearchDir_apply (P : Matrix (Fin n) (Fin n_l) ℝ)
    (yStar y0 : EuclideanSpace ℝ (Fin n_l)) :
    (coarseSearchDir P yStar y0).ofLp = P *ᵥ (yStar.ofLp - y0.ofLp) := rfl

/-- Standard second-order Galerkin coarse quadratic model
`F(y) = ⟪R grad_x, y - y0⟫ + (1/2) ⟪(R hess_x P) (y - y0), y - y0⟫`. -/
def galerkinCoarseModel (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ)
    (grad_x : EuclideanSpace ℝ (Fin n)) (hess_x : Matrix (Fin n) (Fin n) ℝ)
    (y0 y : EuclideanSpace ℝ (Fin n_l)) : ℝ :=
  ⟪euclidCLM R grad_x, y - y0⟫_ℝ +
    (1 / 2 : ℝ) * ⟪euclidCLM (R * hess_x * P) (y - y0), y - y0⟫_ℝ
theorem galerkinCoarseModel_def (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ)
    (grad_x : EuclideanSpace ℝ (Fin n)) (hess_x : Matrix (Fin n) (Fin n) ℝ)
    (y0 y : EuclideanSpace ℝ (Fin n_l)) :
    galerkinCoarseModel R P grad_x hess_x y0 y =
      ⟪euclidCLM R grad_x, y - y0⟫_ℝ +
        (1 / 2 : ℝ) * ⟪euclidCLM (R * hess_x * P) (y - y0), y - y0⟫_ℝ := rfl
@[simp, grind =] theorem galerkinCoarseModel_self (R : Matrix (Fin n_l) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n_l) ℝ) (grad_x : EuclideanSpace ℝ (Fin n))
    (hess_x : Matrix (Fin n) (Fin n) ℝ) (y0 : EuclideanSpace ℝ (Fin n_l)) :
    galerkinCoarseModel R P grad_x hess_x y0 y0 = 0 := by simp [galerkinCoarseModel_def]
@[simp, grind =] theorem galerkinCoarseModel_add (R : Matrix (Fin n_l) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n_l) ℝ) (grad_x : EuclideanSpace ℝ (Fin n))
    (hess_x : Matrix (Fin n) (Fin n) ℝ) (y0 d : EuclideanSpace ℝ (Fin n_l)) :
    galerkinCoarseModel R P grad_x hess_x y0 (y0 + d) =
      ⟪euclidCLM R grad_x, d⟫_ℝ + (1 / 2 : ℝ) * ⟪euclidCLM (R * hess_x * P) d, d⟫_ℝ := by
  simp [galerkinCoarseModel_def]

/-- If `hess_x` is positive definite and `IsTransferPair R P` holds, `(R * hess_x * P).PosDef`. -/
theorem posDef_reduced_of_isTransferPair {R : Matrix (Fin n_l) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n_l) ℝ} {hess_x : Matrix (Fin n) (Fin n) ℝ}
    (hHess : hess_x.PosDef) (hRP : IsTransferPair R P) : (R * hess_x * P).PosDef := by
  rw [show R = Pᴴ by rw [hRP.1, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose]]
  exact hHess.conjTranspose_mul_mul_same (injective_mulVec_of_isTransferPair hRP)
private theorem isMinOn_posDef_quadratic_iff {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hAB : A * B = 1)
    (g y0 y : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun z ↦ ⟪g, z - y0⟫_ℝ + (1 / 2 : ℝ) * ⟪euclidCLM A (z - y0), z - y0⟫_ℝ)
      Set.univ y ↔ y = y0 - euclidCLM B g := by
  let yStar : EuclideanSpace ℝ (Fin d) := y0 - euclidCLM B g
  let F : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ ⟪g, z - y0⟫_ℝ + (1 / 2 : ℝ) * ⟪euclidCLM A (z - y0), z - y0⟫_ℝ
  have hAT : Aᵀ = A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hAu : euclidCLM A (yStar - y0) = -g := by
    rw [show yStar - y0 = -euclidCLM B g by simp [yStar], map_neg, ← euclidCLM_mul_apply, hAB,
      euclidCLM_one, ContinuousLinearMap.id_apply]
  have hExpand : ∀ z : EuclideanSpace ℝ (Fin d),
      F z = F yStar + (1 / 2 : ℝ) * ⟪euclidCLM A (z - yStar), z - yStar⟫_ℝ := fun z ↦ by
    have hsplit : z - y0 = (yStar - y0) + (z - yStar) := by abel
    have hsym : ⟪euclidCLM A (z - yStar), yStar - y0⟫_ℝ =
        ⟪euclidCLM A (yStar - y0), z - yStar⟫_ℝ := by
      rw [inner_euclidCLM_left, hAT, real_inner_comm]
    simp only [F]; conv_lhs => rw [hsplit]
    rw [inner_add_right, map_add, inner_add_left, inner_add_right, inner_add_right, hsym, hAu]
    simp only [inner_neg_left]; ring
  refine ⟨fun hMin ↦ ?_, ?_⟩
  · have hle : F y ≤ F yStar := hMin (Set.mem_univ yStar)
    rw [hExpand y] at hle; by_contra hne
    have hw : (y - yStar).ofLp ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0))
    have hpos : 0 < ⟪euclidCLM A (y - yStar), y - yStar⟫_ℝ := by
      rw [real_inner_comm, inner_euclidCLM_eq_dotProduct]; exact hA.dotProduct_mulVec_pos hw
    linarith
  · rintro rfl z _; change F yStar ≤ F z
    have hnn : 0 ≤ ⟪euclidCLM A (z - yStar), z - yStar⟫_ℝ := by
      rw [real_inner_comm, inner_euclidCLM_eq_dotProduct]
      exact hA.posSemidef.dotProduct_mulVec_nonneg (z - yStar).ofLp
    rw [hExpand z]; linarith

/-- When `(R * hess_x * P).PosDef`, the Galerkin coarse model has the unique global minimizer
`y^* = y_0 - (R * hess_x * P)⁻¹ (R grad_x)` on `ℝ^{n_l}`. -/
theorem isMinOn_galerkinCoarseModel_iff {R : Matrix (Fin n_l) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n_l) ℝ} (grad_x : EuclideanSpace ℝ (Fin n))
    {hess_x : Matrix (Fin n) (Fin n) ℝ} (hRed : (R * hess_x * P).PosDef)
    (y0 y : EuclideanSpace ℝ (Fin n_l)) :
    IsMinOn (galerkinCoarseModel R P grad_x hess_x y0) Set.univ y ↔
      y = y0 - euclidCLM (R * hess_x * P)⁻¹ (euclidCLM R grad_x) :=
  isMinOn_posDef_quadratic_iff hRed
    (Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hRed.det_pos.ne')) (euclidCLM R grad_x) y0 y

/-- Closed-form fine-space Galerkin search direction `-P (R * hess_x * P)⁻¹ (R grad_x)`. -/
theorem coarseSearchDir_galerkin (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ)
    (grad_x : EuclideanSpace ℝ (Fin n)) (hess_x : Matrix (Fin n) (Fin n) ℝ)
    (y0 : EuclideanSpace ℝ (Fin n_l)) :
    coarseSearchDir P (y0 - euclidCLM (R * hess_x * P)⁻¹ (euclidCLM R grad_x)) y0 =
      -euclidCLM P (euclidCLM (R * hess_x * P)⁻¹ (euclidCLM R grad_x)) := by
  simp [coarseSearchDir_def]

end TransferAndGalerkin

/-! ### Truncated-SVD eigenvalue-floored preconditioners -/

section TruncatedSVDPreconditioner

section SpectralOrdering
variable {d r : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}

/-- Eigenvalues of a real symmetric (Hermitian) `d × d` matrix sorted in nonincreasing order. -/
def sortedEigenvalues (hQ : Q.IsHermitian) : Fin d → ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ).eigenvalues finrank_euclideanSpace_fin
theorem sortedEigenvalues_def (hQ : Q.IsHermitian) :
    sortedEigenvalues hQ =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ).eigenvalues finrank_euclideanSpace_fin := rfl

/-- Orthonormal basis of eigenvectors of `Q` ordered consistently with `sortedEigenvalues`. -/
def sortedEigenvectorBasis (hQ : Q.IsHermitian) :
    OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ).eigenvectorBasis finrank_euclideanSpace_fin
theorem sortedEigenvectorBasis_def (hQ : Q.IsHermitian) :
    sortedEigenvectorBasis hQ =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ).eigenvectorBasis
        finrank_euclideanSpace_fin := rfl

/-- `sortedEigenvalues hQ` is antitone (sorted in nonincreasing order). -/
theorem sortedEigenvalues_antitone (hQ : Q.IsHermitian) : Antitone (sortedEigenvalues hQ) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ).eigenvalues_antitone finrank_euclideanSpace_fin

/-- Every `sortedEigenvectorBasis hQ i` is an eigenvector of `euclidCLM Q` with eigenvalue
`sortedEigenvalues hQ i`. -/
@[simp, grind =] theorem euclidCLM_sortedEigenvectorBasis (hQ : Q.IsHermitian) (i : Fin d) :
    euclidCLM Q (sortedEigenvectorBasis hQ i) =
      (sortedEigenvalues hQ i) • sortedEigenvectorBasis hQ i :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ).apply_eigenvectorBasis
    finrank_euclideanSpace_fin i

/-- Rayleigh-quotient formula for `sortedEigenvalues hQ i`. -/
theorem sortedEigenvalues_eq_inner (hQ : Q.IsHermitian) (i : Fin d) :
    sortedEigenvalues hQ i =
      ⟪sortedEigenvectorBasis hQ i, euclidCLM Q (sortedEigenvectorBasis hQ i)⟫_ℝ := by
  rw [euclidCLM_sortedEigenvectorBasis, inner_smul_right, real_inner_self_eq_norm_sq,
    (sortedEigenvectorBasis hQ).orthonormal.1 i, one_pow, mul_one]

/-- All sorted eigenvalues of a positive semidefinite matrix are nonnegative. -/
theorem sortedEigenvalues_nonneg_of_posSemidef (hQ : Q.PosSemidef) (i : Fin d) :
    0 ≤ sortedEigenvalues hQ.isHermitian i := by
  rw [sortedEigenvalues_eq_inner, inner_euclidCLM_eq_dotProduct]
  exact hQ.dotProduct_mulVec_nonneg _

/-- Every eigenvalue of the rank-one outer product `outerProd v` is at most `‖v‖ ^ 2`. -/
theorem sortedEigenvalues_outerProd_le (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    sortedEigenvalues (isHermitian_outerProd v) i ≤ ‖v‖ ^ 2 := by
  rw [sortedEigenvalues_eq_inner, inner_euclidCLM_outerProd_self, ← sq_abs]
  have hcs : |⟪v, sortedEigenvectorBasis (isHermitian_outerProd v) i⟫_ℝ| ≤ ‖v‖ := by
    simpa [(sortedEigenvectorBasis (isHermitian_outerProd v)).orthonormal.1 i] using
      abs_real_inner_le_norm v (sortedEigenvectorBasis (isHermitian_outerProd v) i)
  exact sq_le_sq.mpr (by simpa [abs_norm] using hcs)

/-- Matrix `U_r ∈ ℝ^{d × r}` whose columns are the leading `r` orthonormal eigenvectors of `Q`. -/
def truncatedEigenvectorMatrix (hQ : Q.IsHermitian) (hr : r ≤ d) : Matrix (Fin d) (Fin r) ℝ :=
  Matrix.of fun i j ↦ (sortedEigenvectorBasis hQ (Fin.castLE hr j)).ofLp i
theorem truncatedEigenvectorMatrix_def (hQ : Q.IsHermitian) (hr : r ≤ d) :
    truncatedEigenvectorMatrix hQ hr =
      Matrix.of fun i j ↦ (sortedEigenvectorBasis hQ (Fin.castLE hr j)).ofLp i := rfl
@[simp, grind =] theorem truncatedEigenvectorMatrix_apply (hQ : Q.IsHermitian) (hr : r ≤ d)
    (i : Fin d) (j : Fin r) :
    truncatedEigenvectorMatrix hQ hr i j =
      (sortedEigenvectorBasis hQ (Fin.castLE hr j)).ofLp i := rfl

/-- Orthonormal columns property `U_rᵀ * U_r = 1` of `truncatedEigenvectorMatrix`. -/
@[simp, grind =] theorem transpose_mul_truncatedEigenvectorMatrix (hQ : Q.IsHermitian)
    (hr : r ≤ d) : (truncatedEigenvectorMatrix hQ hr)ᵀ * truncatedEigenvectorMatrix hQ hr = 1 := by
  ext j k
  have hortho := orthonormal_iff_ite.mp (sortedEigenvectorBasis hQ).orthonormal
    (Fin.castLE hr j) (Fin.castLE hr k)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.castLE_inj] at hortho
  calc
    ((truncatedEigenvectorMatrix hQ hr)ᵀ * truncatedEigenvectorMatrix hQ hr) j k
      = ∑ i : Fin d, (sortedEigenvectorBasis hQ (Fin.castLE hr k)).ofLp i *
          (sortedEigenvectorBasis hQ (Fin.castLE hr j)).ofLp i := by
        simp [Matrix.mul_apply, mul_comm]
    _ = if j = k then 1 else 0 := hortho
    _ = (1 : Matrix (Fin r) (Fin r) ℝ) j k := by simp [Matrix.one_apply]

/-- Action of `truncatedEigenvectorMatrix` on the `k`-th standard basis vector of `ℝ^r`. -/
theorem euclidCLM_truncatedEigenvectorMatrix_single (hQ : Q.IsHermitian) (hr : r ≤ d)
    (k : Fin r) :
    euclidCLM (truncatedEigenvectorMatrix hQ hr) (EuclideanSpace.single k (1 : ℝ)) =
      sortedEigenvectorBasis hQ (Fin.castLE hr k) := by
  ext i; simp [Matrix.mulVec, dotProduct, PiLp.single_apply]

/-- Action of `(truncatedEigenvectorMatrix hQ hr)ᵀ` on a leading basis eigenvector (`j.1 < r`). -/
theorem euclidCLM_transpose_truncatedEigenvectorMatrix_of_lt (hQ : Q.IsHermitian) (hr : r ≤ d)
    {j : Fin d} (hj : j.1 < r) :
    euclidCLM (truncatedEigenvectorMatrix hQ hr)ᵀ (sortedEigenvectorBasis hQ j) =
      EuclideanSpace.single ⟨j.1, hj⟩ (1 : ℝ) := by
  ext k
  have hortho := orthonormal_iff_ite.mp (sortedEigenvectorBasis hQ).orthonormal
    (Fin.castLE hr k) j
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hortho
  have hiff : Fin.castLE hr k = j ↔ k = ⟨j.1, hj⟩ := by simp [Fin.ext_iff]
  calc
    (euclidCLM (truncatedEigenvectorMatrix hQ hr)ᵀ (sortedEigenvectorBasis hQ j)).ofLp k
      = ∑ i : Fin d, (sortedEigenvectorBasis hQ j).ofLp i *
          (sortedEigenvectorBasis hQ (Fin.castLE hr k)).ofLp i := by
        simp [Matrix.mulVec, dotProduct, mul_comm]
    _ = if Fin.castLE hr k = j then 1 else 0 := hortho
    _ = (EuclideanSpace.single ⟨j.1, hj⟩ (1 : ℝ)).ofLp k := by simp [hiff, PiLp.single_apply]

/-- Action of `(truncatedEigenvectorMatrix hQ hr)ᵀ` on a trailing basis eigenvector (`r ≤ j.1`). -/
theorem euclidCLM_transpose_truncatedEigenvectorMatrix_of_le (hQ : Q.IsHermitian) (hr : r ≤ d)
    {j : Fin d} (hj : r ≤ j.1) :
    euclidCLM (truncatedEigenvectorMatrix hQ hr)ᵀ (sortedEigenvectorBasis hQ j) = 0 := by
  ext k
  have hne : Fin.castLE hr k ≠ j := fun heq ↦ by
    have hval : k.1 = j.1 := congr_arg Fin.val heq
    have hklt : k.1 < r := k.2
    omega
  have hortho := (sortedEigenvectorBasis hQ).orthonormal.2 hne
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hortho
  calc
    (euclidCLM (truncatedEigenvectorMatrix hQ hr)ᵀ (sortedEigenvectorBasis hQ j)).ofLp k
      = ∑ i : Fin d, (sortedEigenvectorBasis hQ j).ofLp i *
          (sortedEigenvectorBasis hQ (Fin.castLE hr k)).ofLp i := by
        simp [Matrix.mulVec, dotProduct, mul_comm]
    _ = 0 := hortho

end SpectralOrdering

/-- Eigenvalue floor function `[\Lambda]_{i, m} = lam` if `lam ≥ m`, and `m` otherwise. -/
def flooredEigenvalue (lam m : ℝ) : ℝ := if lam ≥ m then lam else m
theorem flooredEigenvalue_def (lam m : ℝ) :
    flooredEigenvalue lam m = if lam ≥ m then lam else m := rfl
@[simp, grind =] theorem flooredEigenvalue_eq_max (lam m : ℝ) :
    flooredEigenvalue lam m = max lam m := by
  rw [flooredEigenvalue_def]; split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (le_of_not_ge h)).symm

/-- `flooredEigenvalue lam m` is bounded below by the floor parameter `m`. -/
theorem le_flooredEigenvalue (lam m : ℝ) : m ≤ flooredEigenvalue lam m := by simp

/-- When `0 < m`, `flooredEigenvalue lam m` is strictly positive. -/
theorem flooredEigenvalue_pos {lam m : ℝ} (hm : 0 < m) : 0 < flooredEigenvalue lam m :=
  hm.trans_le (le_flooredEigenvalue lam m)

/-- Upper bound on `flooredEigenvalue lam m` when both `lam ≤ M` and `m ≤ M`. -/
theorem flooredEigenvalue_le {lam m M : ℝ} (h1 : lam ≤ M) (h2 : m ≤ M) :
    flooredEigenvalue lam m ≤ M := by simp [h1, h2]

section RegularizedPreconditioners
variable {d r : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}

/-- Leading `r × r` diagonal matrix of `m`-floored eigenvalues of `Q`. -/
def flooredDiagMatrix (hQ : Q.IsHermitian) (hr : r ≤ d) (m : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal fun i ↦ flooredEigenvalue (sortedEigenvalues hQ (Fin.castLE hr i)) m
theorem flooredDiagMatrix_def (hQ : Q.IsHermitian) (hr : r ≤ d) (m : ℝ) :
    flooredDiagMatrix hQ hr m =
      Matrix.diagonal fun i ↦ flooredEigenvalue (sortedEigenvalues hQ (Fin.castLE hr i)) m := rfl
@[simp, grind =] theorem flooredDiagMatrix_apply (hQ : Q.IsHermitian) (hr : r ≤ d) (m : ℝ)
    (i j : Fin r) : flooredDiagMatrix hQ hr m i j =
      if i = j then max (sortedEigenvalues hQ (Fin.castLE hr i)) m else 0 := by
  simp [flooredDiagMatrix_def, Matrix.diagonal_apply]

/-- Leading `r × r` diagonal matrix of square-root `m`-floored eigenvalues of `Q`. -/
def flooredSqrtDiagMatrix (hQ : Q.IsHermitian) (hr : r ≤ d) (m : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal fun i ↦
    Real.sqrt (flooredEigenvalue (sortedEigenvalues hQ (Fin.castLE hr i)) m)
theorem flooredSqrtDiagMatrix_def (hQ : Q.IsHermitian) (hr : r ≤ d) (m : ℝ) :
    flooredSqrtDiagMatrix hQ hr m =
      Matrix.diagonal fun i ↦
        Real.sqrt (flooredEigenvalue (sortedEigenvalues hQ (Fin.castLE hr i)) m) := rfl
@[simp, grind =] theorem flooredSqrtDiagMatrix_apply (hQ : Q.IsHermitian) (hr : r ≤ d) (m : ℝ)
    (i j : Fin r) : flooredSqrtDiagMatrix hQ hr m i j =
      if i = j then Real.sqrt (max (sortedEigenvalues hQ (Fin.castLE hr i)) m) else 0 := by
  simp [flooredSqrtDiagMatrix_def, Matrix.diagonal_apply]

/-- Leading `r × r` diagonal matrix of inverse-square-root `m`-floored eigenvalues of `Q`. -/
def flooredInvSqrtDiagMatrix (hQ : Q.IsHermitian) (hr : r ≤ d) (m : ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal fun i ↦
    (Real.sqrt (flooredEigenvalue (sortedEigenvalues hQ (Fin.castLE hr i)) m))⁻¹
theorem flooredInvSqrtDiagMatrix_def (hQ : Q.IsHermitian) (hr : r ≤ d) (m : ℝ) :
    flooredInvSqrtDiagMatrix hQ hr m =
      Matrix.diagonal fun i ↦
        (Real.sqrt (flooredEigenvalue (sortedEigenvalues hQ (Fin.castLE hr i)) m))⁻¹ := rfl
@[simp, grind =] theorem flooredInvSqrtDiagMatrix_apply (hQ : Q.IsHermitian) (hr : r ≤ d) (m : ℝ)
    (i j : Fin r) : flooredInvSqrtDiagMatrix hQ hr m i j =
      if i = j then (Real.sqrt (max (sortedEigenvalues hQ (Fin.castLE hr i)) m))⁻¹ else 0 := by
  simp [flooredInvSqrtDiagMatrix_def, Matrix.diagonal_apply]

/-- Truncated-SVD regularized preconditioner $\widetilde{\mathbf{Q}}$ retaining the first `r`
`m`-floored eigenvalues and setting trailing eigenvalues equal to the `(r + 1)`-th. -/
def regPrecond (hQ : Q.IsHermitian) (hr : r + 1 ≤ d) (m : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let lamLast := flooredEigenvalue (sortedEigenvalues hQ ⟨r, hr⟩) m
  let U_r := truncatedEigenvectorMatrix hQ (Nat.le_of_succ_le hr)
  lamLast • (1 : Matrix (Fin d) (Fin d) ℝ) +
    U_r * (flooredDiagMatrix hQ (Nat.le_of_succ_le hr) m -
      lamLast • (1 : Matrix (Fin r) (Fin r) ℝ)) * U_rᵀ
theorem regPrecond_def (hQ : Q.IsHermitian) (hr : r + 1 ≤ d) (m : ℝ) :
    regPrecond hQ hr m =
      let lamLast := flooredEigenvalue (sortedEigenvalues hQ ⟨r, hr⟩) m
      let U_r := truncatedEigenvectorMatrix hQ (Nat.le_of_succ_le hr)
      lamLast • (1 : Matrix (Fin d) (Fin d) ℝ) +
        U_r * (flooredDiagMatrix hQ (Nat.le_of_succ_le hr) m -
          lamLast • (1 : Matrix (Fin r) (Fin r) ℝ)) * U_rᵀ := rfl

/-- Truncated-SVD regularized square-root preconditioner $\widetilde{\mathbf{Q}}^{1/2}$. -/
def regSqrtPrecond (hQ : Q.IsHermitian) (hr : r + 1 ≤ d) (m : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let lamLastSqrt := Real.sqrt (flooredEigenvalue (sortedEigenvalues hQ ⟨r, hr⟩) m)
  let U_r := truncatedEigenvectorMatrix hQ (Nat.le_of_succ_le hr)
  lamLastSqrt • (1 : Matrix (Fin d) (Fin d) ℝ) +
    U_r * (flooredSqrtDiagMatrix hQ (Nat.le_of_succ_le hr) m -
      lamLastSqrt • (1 : Matrix (Fin r) (Fin r) ℝ)) * U_rᵀ
theorem regSqrtPrecond_def (hQ : Q.IsHermitian) (hr : r + 1 ≤ d) (m : ℝ) :
    regSqrtPrecond hQ hr m =
      let lamLastSqrt := Real.sqrt (flooredEigenvalue (sortedEigenvalues hQ ⟨r, hr⟩) m)
      let U_r := truncatedEigenvectorMatrix hQ (Nat.le_of_succ_le hr)
      lamLastSqrt • (1 : Matrix (Fin d) (Fin d) ℝ) +
        U_r * (flooredSqrtDiagMatrix hQ (Nat.le_of_succ_le hr) m -
          lamLastSqrt • (1 : Matrix (Fin r) (Fin r) ℝ)) * U_rᵀ := rfl

/-- Truncated-SVD regularized inverse-square-root preconditioner $\widetilde{\mathbf{Q}}^{-1/2}$. -/
def regInvSqrtPrecond (hQ : Q.IsHermitian) (hr : r + 1 ≤ d) (m : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let lamLastInvSqrt := (Real.sqrt (flooredEigenvalue (sortedEigenvalues hQ ⟨r, hr⟩) m))⁻¹
  let U_r := truncatedEigenvectorMatrix hQ (Nat.le_of_succ_le hr)
  lamLastInvSqrt • (1 : Matrix (Fin d) (Fin d) ℝ) +
    U_r * (flooredInvSqrtDiagMatrix hQ (Nat.le_of_succ_le hr) m -
      lamLastInvSqrt • (1 : Matrix (Fin r) (Fin r) ℝ)) * U_rᵀ
theorem regInvSqrtPrecond_def (hQ : Q.IsHermitian) (hr : r + 1 ≤ d) (m : ℝ) :
    regInvSqrtPrecond hQ hr m =
      let lamLastInvSqrt := (Real.sqrt (flooredEigenvalue (sortedEigenvalues hQ ⟨r, hr⟩) m))⁻¹
      let U_r := truncatedEigenvectorMatrix hQ (Nat.le_of_succ_le hr)
      lamLastInvSqrt • (1 : Matrix (Fin d) (Fin d) ℝ) +
        U_r * (flooredInvSqrtDiagMatrix hQ (Nat.le_of_succ_le hr) m -
          lamLastInvSqrt • (1 : Matrix (Fin r) (Fin r) ℝ)) * U_rᵀ := rfl
private theorem isHermitian_spectralMod (hQ : Q.IsHermitian) (hr : r ≤ d)
    (diagFn : Fin r → ℝ) (c : ℝ) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ) +
      truncatedEigenvectorMatrix hQ hr *
        (Matrix.diagonal diagFn - c • (1 : Matrix (Fin r) (Fin r) ℝ)) *
        (truncatedEigenvectorMatrix hQ hr)ᵀ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
  simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_sub, Matrix.diagonal_transpose, Matrix.mul_assoc]
private theorem euclidCLM_spectralMod_basis (hQ : Q.IsHermitian) (hr : r ≤ d)
    (diagFn : Fin r → ℝ) (c : ℝ) (j : Fin d) :
    euclidCLM (c • (1 : Matrix (Fin d) (Fin d) ℝ) +
        truncatedEigenvectorMatrix hQ hr *
          (Matrix.diagonal diagFn - c • (1 : Matrix (Fin r) (Fin r) ℝ)) *
          (truncatedEigenvectorMatrix hQ hr)ᵀ)
      (sortedEigenvectorBasis hQ j) =
      (if hj : j.1 < r then diagFn ⟨j.1, hj⟩ else c) • sortedEigenvectorBasis hQ j := by
  rw [euclidCLM_add, add_apply, euclidCLM_smul, euclidCLM_one, smul_apply,
    ContinuousLinearMap.id_apply, euclidCLM_mul_apply, euclidCLM_mul_apply]
  split_ifs with hj
  · rw [euclidCLM_transpose_truncatedEigenvectorMatrix_of_lt hQ hr hj]
    have hdiag : euclidCLM (Matrix.diagonal diagFn - c • (1 : Matrix (Fin r) (Fin r) ℝ))
        (EuclideanSpace.single ⟨j.1, hj⟩ (1 : ℝ)) =
        (diagFn ⟨j.1, hj⟩ - c) • EuclideanSpace.single ⟨j.1, hj⟩ (1 : ℝ) := by
      ext k; simp [euclidCLM_sub, euclidCLM_smul, PiLp.single_apply, Matrix.diagonal_apply,
        Matrix.mulVec, dotProduct]
      split_ifs with hkj
      · subst hkj; ring
      · simp
    rw [hdiag, map_smul, euclidCLM_truncatedEigenvectorMatrix_single]
    have hcast : Fin.castLE hr ⟨j.1, hj⟩ = j := by ext; rfl
    rw [hcast, sub_smul, add_sub_cancel]
  · rw [euclidCLM_transpose_truncatedEigenvectorMatrix_of_le hQ hr (Nat.le_of_not_lt hj),
      map_zero, map_zero, add_zero]
private theorem repr_euclidCLM_of_basis_eig {M : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsHermitian) (hM : M.IsHermitian) {μ : Fin d → ℝ}
    (hAct : ∀ j : Fin d, euclidCLM M (sortedEigenvectorBasis hQ j) =
      μ j • sortedEigenvectorBasis hQ j)
    (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ((sortedEigenvectorBasis hQ).repr (euclidCLM M v)).ofLp j =
      μ j * ((sortedEigenvectorBasis hQ).repr v).ofLp j := by
  have hMT : Mᵀ = M := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
  rw [OrthonormalBasis.repr_apply_apply, inner_euclidCLM_right, hMT, hAct j,
    inner_smul_left, RCLike.conj_to_real, OrthonormalBasis.repr_apply_apply]
private theorem inner_euclidCLM_eq_sum_repr_sq {M : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsHermitian) (hM : M.IsHermitian) {μ : Fin d → ℝ}
    (hAct : ∀ j : Fin d, euclidCLM M (sortedEigenvectorBasis hQ j) =
      μ j • sortedEigenvectorBasis hQ j) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, euclidCLM M v⟫_ℝ =
      ∑ j : Fin d, μ j * (((sortedEigenvectorBasis hQ).repr v).ofLp j) ^ 2 := by
  rw [← (sortedEigenvectorBasis hQ).repr.inner_map_map v (euclidCLM M v), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, repr_euclidCLM_of_basis_eig hQ hM hAct v j]; ring
private theorem norm_sq_eq_sum_repr_sq (hQ : Q.IsHermitian) (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ∑ j : Fin d, (((sortedEigenvectorBasis hQ).repr v).ofLp j) ^ 2 := by
  rw [← (sortedEigenvectorBasis hQ).repr.norm_map v, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
private theorem posSemidef_of_isSymm_and_inner_nonneg {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hNonneg : ∀ v : EuclideanSpace ℝ (Fin d), 0 ≤ ⟪v, euclidCLM M v⟫_ℝ) :
    M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hM)
    fun x ↦ ?_
  simpa only [inner_euclidCLM_eq_dotProduct] using hNonneg (WithLp.toLp 2 x)

/-- `regPrecond hQ hr m` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_regPrecond (hQ : Q.IsHermitian) (hr : r + 1 ≤ d) (m : ℝ) :
    (regPrecond hQ hr m).IsHermitian := isHermitian_spectralMod hQ (Nat.le_of_succ_le hr) _ _

/-- `regSqrtPrecond hQ hr m` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_regSqrtPrecond (hQ : Q.IsHermitian) (hr : r + 1 ≤ d) (m : ℝ) :
    (regSqrtPrecond hQ hr m).IsHermitian := isHermitian_spectralMod hQ (Nat.le_of_succ_le hr) _ _

/-- `regInvSqrtPrecond hQ hr m` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_regInvSqrtPrecond (hQ : Q.IsHermitian) (hr : r + 1 ≤ d) (m : ℝ) :
    (regInvSqrtPrecond hQ hr m).IsHermitian :=
  isHermitian_spectralMod hQ (Nat.le_of_succ_le hr) _ _

/-- Exact action of `euclidCLM (regPrecond hQ hr m)` on `sortedEigenvectorBasis hQ j`. -/
@[simp, grind =] theorem euclidCLM_regPrecond_sortedEigenvectorBasis (hQ : Q.IsHermitian)
    (hr : r + 1 ≤ d) (m : ℝ) (j : Fin d) :
    euclidCLM (regPrecond hQ hr m) (sortedEigenvectorBasis hQ j) =
      flooredEigenvalue (sortedEigenvalues hQ (if j.1 < r then j else ⟨r, hr⟩)) m •
        sortedEigenvectorBasis hQ j := by
  dsimp only [regPrecond_def, flooredDiagMatrix_def]
  rw [euclidCLM_spectralMod_basis]; congr 1; split_ifs with hj <;> rfl

/-- Exact action of `euclidCLM (regSqrtPrecond hQ hr m)` on `sortedEigenvectorBasis hQ j`. -/
@[simp, grind =] theorem euclidCLM_regSqrtPrecond_sortedEigenvectorBasis (hQ : Q.IsHermitian)
    (hr : r + 1 ≤ d) (m : ℝ) (j : Fin d) :
    euclidCLM (regSqrtPrecond hQ hr m) (sortedEigenvectorBasis hQ j) =
      Real.sqrt (flooredEigenvalue (sortedEigenvalues hQ (if j.1 < r then j else ⟨r, hr⟩)) m) •
        sortedEigenvectorBasis hQ j := by
  dsimp only [regSqrtPrecond_def, flooredSqrtDiagMatrix_def]
  rw [euclidCLM_spectralMod_basis]; congr 1; split_ifs with hj <;> rfl

/-- Exact action of `euclidCLM (regInvSqrtPrecond hQ hr m)` on `sortedEigenvectorBasis hQ j`. -/
@[simp, grind =] theorem euclidCLM_regInvSqrtPrecond_sortedEigenvectorBasis (hQ : Q.IsHermitian)
    (hr : r + 1 ≤ d) (m : ℝ) (j : Fin d) :
    euclidCLM (regInvSqrtPrecond hQ hr m) (sortedEigenvectorBasis hQ j) =
      (Real.sqrt (flooredEigenvalue (sortedEigenvalues hQ (if j.1 < r then j else ⟨r, hr⟩)) m))⁻¹ •
        sortedEigenvectorBasis hQ j := by
  dsimp only [regInvSqrtPrecond_def, flooredInvSqrtDiagMatrix_def]
  rw [euclidCLM_spectralMod_basis]; congr 1; split_ifs with hj <;> rfl
private theorem matrix_eq_of_euclidCLM_basis {A B : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsHermitian)
    (h : ∀ j : Fin d, euclidCLM A (sortedEigenvectorBasis hQ j) =
      euclidCLM B (sortedEigenvectorBasis hQ j)) : A = B :=
  Matrix.toEuclideanLin.injective ((sortedEigenvectorBasis hQ).toBasis.ext h)

/-- For `0 < m`, `regSqrtPrecond` squares to `regPrecond`. -/
theorem regSqrtPrecond_mul_self (hQ : Q.IsHermitian) (hr : r + 1 ≤ d) {m : ℝ} (hm : 0 < m) :
    regSqrtPrecond hQ hr m * regSqrtPrecond hQ hr m = regPrecond hQ hr m := by
  refine matrix_eq_of_euclidCLM_basis hQ fun j ↦ ?_
  rw [euclidCLM_mul_apply, euclidCLM_regSqrtPrecond_sortedEigenvectorBasis, map_smul,
    euclidCLM_regSqrtPrecond_sortedEigenvectorBasis, smul_smul,
    euclidCLM_regPrecond_sortedEigenvectorBasis]
  congr 1; exact Real.mul_self_sqrt (flooredEigenvalue_pos hm).le

/-- For `0 < m`, `regSqrtPrecond * regInvSqrtPrecond = 1`. -/
theorem regSqrtPrecond_mul_regInvSqrtPrecond (hQ : Q.IsHermitian) (hr : r + 1 ≤ d)
    {m : ℝ} (hm : 0 < m) : regSqrtPrecond hQ hr m * regInvSqrtPrecond hQ hr m = 1 := by
  refine matrix_eq_of_euclidCLM_basis hQ fun j ↦ ?_
  rw [euclidCLM_mul_apply, euclidCLM_regInvSqrtPrecond_sortedEigenvectorBasis, map_smul,
    euclidCLM_regSqrtPrecond_sortedEigenvectorBasis, smul_smul, euclidCLM_one,
    ContinuousLinearMap.id_apply,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (flooredEigenvalue_pos hm)).ne', one_smul]

/-- For `0 < m`, `regInvSqrtPrecond * regSqrtPrecond = 1`. -/
theorem regInvSqrtPrecond_mul_regSqrtPrecond (hQ : Q.IsHermitian) (hr : r + 1 ≤ d)
    {m : ℝ} (hm : 0 < m) : regInvSqrtPrecond hQ hr m * regSqrtPrecond hQ hr m = 1 := by
  refine matrix_eq_of_euclidCLM_basis hQ fun j ↦ ?_
  rw [euclidCLM_mul_apply, euclidCLM_regSqrtPrecond_sortedEigenvectorBasis, map_smul,
    euclidCLM_regInvSqrtPrecond_sortedEigenvectorBasis, smul_smul, euclidCLM_one,
    ContinuousLinearMap.id_apply,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (flooredEigenvalue_pos hm)).ne', one_smul]
private theorem exists_repr_sq_pos (hQ : Q.IsHermitian) {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ≠ 0) : ∃ j0 : Fin d, 0 < (((sortedEigenvectorBasis hQ).repr v).ofLp j0) ^ 2 := by
  have hnorm : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  rw [norm_sq_eq_sum_repr_sq hQ v] at hnorm
  by_contra hle; push Not at hle
  linarith [Finset.sum_nonpos (s := Finset.univ) fun j _ ↦ hle j]
private theorem posDef_of_basis_eig_pos {M : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsHermitian) (hM : M.IsHermitian) {μ : Fin d → ℝ}
    (hAct : ∀ j : Fin d, euclidCLM M (sortedEigenvectorBasis hQ j) =
      μ j • sortedEigenvectorBasis hQ j) (hpos : ∀ j : Fin d, 0 < μ j) : M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hM fun x hx ↦ ?_
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  obtain ⟨j0, hj0⟩ := exists_repr_sq_pos hQ (v := v) (fun h0 ↦ hx (congr_arg WithLp.ofLp h0))
  have hsum_pos : 0 < ∑ j : Fin d, μ j * (((sortedEigenvectorBasis hQ).repr v).ofLp j) ^ 2 :=
    lt_of_lt_of_le (mul_pos (hpos j0) hj0)
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hpos j).le (sq_nonneg _)) (Finset.mem_univ j0))
  rwa [← inner_euclidCLM_eq_sum_repr_sq hQ hM hAct v, inner_euclidCLM_eq_dotProduct] at hsum_pos

/-- For `0 < m`, `regPrecond hQ hr m` is positive definite. -/
theorem posDef_regPrecond (hQ : Q.IsHermitian) (hr : r + 1 ≤ d) {m : ℝ} (hm : 0 < m) :
    (regPrecond hQ hr m).PosDef :=
  posDef_of_basis_eig_pos hQ (isHermitian_regPrecond hQ hr m)
    (euclidCLM_regPrecond_sortedEigenvectorBasis hQ hr m) (fun _ ↦ flooredEigenvalue_pos hm)

/-- For `0 < m`, `regSqrtPrecond hQ hr m` is positive definite. -/
theorem posDef_regSqrtPrecond (hQ : Q.IsHermitian) (hr : r + 1 ≤ d) {m : ℝ} (hm : 0 < m) :
    (regSqrtPrecond hQ hr m).PosDef :=
  posDef_of_basis_eig_pos hQ (isHermitian_regSqrtPrecond hQ hr m)
    (euclidCLM_regSqrtPrecond_sortedEigenvectorBasis hQ hr m)
    (fun _ ↦ Real.sqrt_pos.mpr (flooredEigenvalue_pos hm))

/-- For `0 < m`, `regInvSqrtPrecond hQ hr m` is positive definite. -/
theorem posDef_regInvSqrtPrecond (hQ : Q.IsHermitian) (hr : r + 1 ≤ d) {m : ℝ} (hm : 0 < m) :
    (regInvSqrtPrecond hQ hr m).PosDef :=
  posDef_of_basis_eig_pos hQ (isHermitian_regInvSqrtPrecond hQ hr m)
    (euclidCLM_regInvSqrtPrecond_sortedEigenvectorBasis hQ hr m)
    (fun _ ↦ inv_pos.mpr (Real.sqrt_pos.mpr (flooredEigenvalue_pos hm)))

/-- Spectral quadratic upper bound: for `0 < m`,
`⟪v, euclidCLM (regInvSqrtPrecond hQ hr m) v⟫_ℝ ≤ (1 / Real.sqrt m) * ‖v‖ ^ 2`. -/
theorem inner_euclidCLM_regInvSqrtPrecond_le (hQ : Q.IsHermitian) (hr : r + 1 ≤ d)
    {m : ℝ} (hm : 0 < m) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, euclidCLM (regInvSqrtPrecond hQ hr m) v⟫_ℝ ≤ (1 / Real.sqrt m) * ‖v‖ ^ 2 := by
  rw [inner_euclidCLM_eq_sum_repr_sq hQ (isHermitian_regInvSqrtPrecond hQ hr m)
      (euclidCLM_regInvSqrtPrecond_sortedEigenvectorBasis hQ hr m) v,
    norm_sq_eq_sum_repr_sq hQ v, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [one_div]
  exact inv_anti₀ (Real.sqrt_pos.mpr hm) (Real.sqrt_le_sqrt (le_flooredEigenvalue _ m))

/-- Norm bound `‖euclidCLM (regInvSqrtPrecond hQ hr m) v‖ ≤ (1 / Real.sqrt m) * ‖v‖` for `0 < m`. -/
theorem norm_euclidCLM_regInvSqrtPrecond_le (hQ : Q.IsHermitian) (hr : r + 1 ≤ d)
    {m : ℝ} (hm : 0 < m) (v : EuclideanSpace ℝ (Fin d)) :
    ‖euclidCLM (regInvSqrtPrecond hQ hr m) v‖ ≤ (1 / Real.sqrt m) * ‖v‖ := by
  have hsq : ‖euclidCLM (regInvSqrtPrecond hQ hr m) v‖ ^ 2 ≤ ((1 / Real.sqrt m) * ‖v‖) ^ 2 := by
    rw [← (sortedEigenvectorBasis hQ).repr.norm_map (euclidCLM (regInvSqrtPrecond hQ hr m) v),
      EuclideanSpace.norm_sq_eq, mul_pow, norm_sq_eq_sum_repr_sq hQ v, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, repr_euclidCLM_of_basis_eig hQ
      (isHermitian_regInvSqrtPrecond hQ hr m)
      (euclidCLM_regInvSqrtPrecond_sortedEigenvectorBasis hQ hr m) v j, mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) ?_ 2)
      (sq_nonneg _)
    rw [one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr hm) (Real.sqrt_le_sqrt (le_flooredEigenvalue _ m))
  have hrhs : 0 ≤ (1 / Real.sqrt m) * ‖v‖ := by positivity
  nlinarith [norm_nonneg (euclidCLM (regInvSqrtPrecond hQ hr m) v)]

/-- Operator-norm bound `l2OpNorm (regInvSqrtPrecond hQ hr m) ≤ 1 / Real.sqrt m` for `0 < m`. -/
theorem l2OpNorm_regInvSqrtPrecond_le (hQ : Q.IsHermitian) (hr : r + 1 ≤ d) {m : ℝ} (hm : 0 < m) :
    l2OpNorm (regInvSqrtPrecond hQ hr m) ≤ 1 / Real.sqrt m :=
  (l2OpNorm_le_iff (by positivity)).mpr (norm_euclidCLM_regInvSqrtPrecond_le hQ hr hm)

/-- Loewner lower bound `m • 1 ≼ regPrecond hQ hr m`. -/
theorem posSemidef_regPrecond_sub_smul_one (hQ : Q.IsHermitian) (hr : r + 1 ≤ d) (m : ℝ) :
    (regPrecond hQ hr m - m • 1).PosSemidef := by
  have h1 := Matrix.isHermitian_iff_isSymm.mp (isHermitian_regPrecond hQ hr m)
  refine posSemidef_of_isSymm_and_inner_nonneg
    (by simp [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, h1.eq]) fun v ↦ ?_
  rw [euclidCLM_sub, sub_apply, euclidCLM_smul, euclidCLM_one, inner_sub_right, smul_apply,
    ContinuousLinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq,
    inner_euclidCLM_eq_sum_repr_sq hQ (isHermitian_regPrecond hQ hr m)
      (euclidCLM_regPrecond_sortedEigenvectorBasis hQ hr m) v,
    norm_sq_eq_sum_repr_sq hQ v, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [← sub_mul]; exact mul_nonneg (sub_nonneg.mpr (le_flooredEigenvalue _ m)) (sq_nonneg _)

/-- Loewner upper bound `regPrecond hQ hr m ≼ M • 1` when `m ≤ M` and all eigenvalues of `Q` are
at most `M`. -/
theorem posSemidef_smul_one_sub_regPrecond (hQ : Q.IsHermitian) (hr : r + 1 ≤ d)
    {m M : ℝ} (hmM : m ≤ M) (hEig : ∀ i : Fin d, sortedEigenvalues hQ i ≤ M) :
    (M • 1 - regPrecond hQ hr m).PosSemidef := by
  have h1 := Matrix.isHermitian_iff_isSymm.mp (isHermitian_regPrecond hQ hr m)
  refine posSemidef_of_isSymm_and_inner_nonneg
    (by simp [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, h1.eq]) fun v ↦ ?_
  rw [euclidCLM_sub, sub_apply, euclidCLM_smul, euclidCLM_one, inner_sub_right, smul_apply,
    ContinuousLinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq,
    inner_euclidCLM_eq_sum_repr_sq hQ (isHermitian_regPrecond hQ hr m)
      (euclidCLM_regPrecond_sortedEigenvectorBasis hQ hr m) v,
    norm_sq_eq_sum_repr_sq hQ v, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [← sub_mul]
  exact mul_nonneg (sub_nonneg.mpr (flooredEigenvalue_le (hEig _) hmM)) (sq_nonneg _)

/-- Bounding `sortedEigenvalues hQ ⟨0, hd⟩ ≤ M` bounds every eigenvalue of `Q` by `M`. -/
theorem sortedEigenvalues_le_of_zero_le (hQ : Q.IsHermitian) (hd : 0 < d) {M : ℝ}
    (h0 : sortedEigenvalues hQ ⟨0, hd⟩ ≤ M) (i : Fin d) : sortedEigenvalues hQ i ≤ M :=
  (sortedEigenvalues_antitone hQ (Fin.mk_le_mk.mpr (Nat.zero_le i.1))).trans h0

/-- Spectral quadratic lower bound: when `0 < m ≤ M` and all eigenvalues of `Q` are at most `M`,
`(1 / Real.sqrt M) * ‖v‖ ^ 2 ≤ ⟪v, euclidCLM (regInvSqrtPrecond hQ hr m) v⟫_ℝ`. -/
theorem le_inner_euclidCLM_regInvSqrtPrecond (hQ : Q.IsHermitian) (hr : r + 1 ≤ d)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hEig : ∀ i : Fin d, sortedEigenvalues hQ i ≤ M)
    (v : EuclideanSpace ℝ (Fin d)) :
    (1 / Real.sqrt M) * ‖v‖ ^ 2 ≤ ⟪v, euclidCLM (regInvSqrtPrecond hQ hr m) v⟫_ℝ := by
  rw [inner_euclidCLM_eq_sum_repr_sq hQ (isHermitian_regInvSqrtPrecond hQ hr m)
      (euclidCLM_regInvSqrtPrecond_sortedEigenvectorBasis hQ hr m) v,
    norm_sq_eq_sum_repr_sq hQ v, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr (flooredEigenvalue_pos hm))
    (Real.sqrt_le_sqrt (flooredEigenvalue_le (hEig _) hmM))

/-- Full-space quadratic upper bound when `P = Rᵀ` and `0 < m`:
`⟪x, euclidCLM (P * regInvSqrtPrecond hQ hr m * R) x⟫_ℝ ≤ (1 / Real.sqrt m) * ‖euclidCLM R x‖ ^ 2`.
-/
theorem inner_prolong_regInvSqrtPrecond_restrict_le {n : ℕ}
    {R : Matrix (Fin d) (Fin n) ℝ} {P : Matrix (Fin n) (Fin d) ℝ} (hP : P = Rᵀ)
    (hQ : Q.IsHermitian) (hr : r + 1 ≤ d) {m : ℝ} (hm : 0 < m) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, euclidCLM (P * regInvSqrtPrecond hQ hr m * R) x⟫_ℝ ≤
      (1 / Real.sqrt m) * ‖euclidCLM R x‖ ^ 2 := by
  rw [euclidCLM_mul_apply, euclidCLM_mul_apply, inner_euclidCLM_right, hP,
    Matrix.transpose_transpose]
  exact inner_euclidCLM_regInvSqrtPrecond_le hQ hr hm (euclidCLM R x)

/-- Full-space quadratic lower bound when `P = Rᵀ`, `0 < m ≤ M`, and all eigenvalues of `Q` are
at most `M`. -/
theorem le_inner_prolong_regInvSqrtPrecond_restrict {n : ℕ}
    {R : Matrix (Fin d) (Fin n) ℝ} {P : Matrix (Fin n) (Fin d) ℝ} (hP : P = Rᵀ)
    (hQ : Q.IsHermitian) (hr : r + 1 ≤ d) {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hEig : ∀ i : Fin d, sortedEigenvalues hQ i ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    (1 / Real.sqrt M) * ‖euclidCLM R x‖ ^ 2 ≤
      ⟪x, euclidCLM (P * regInvSqrtPrecond hQ hr m * R) x⟫_ℝ := by
  rw [euclidCLM_mul_apply, euclidCLM_mul_apply, inner_euclidCLM_right, hP,
    Matrix.transpose_transpose]
  exact le_inner_euclidCLM_regInvSqrtPrecond hQ hr hm hmM hEig (euclidCLM R x)

/-- Full-space Loewner upper sandwich
`P * regInvSqrtPrecond hQ hr m * R ≼ (1 / Real.sqrt m) • (P * R)` when `P = Rᵀ` and `0 < m`. -/
theorem posSemidef_sub_prolong_regInvSqrtPrecond_restrict {n : ℕ}
    {R : Matrix (Fin d) (Fin n) ℝ} {P : Matrix (Fin n) (Fin d) ℝ} (hP : P = Rᵀ)
    (hQ : Q.IsHermitian) (hr : r + 1 ≤ d) {m : ℝ} (hm : 0 < m) :
    ((1 / Real.sqrt m) • (P * R) - P * regInvSqrtPrecond hQ hr m * R).PosSemidef := by
  have h1 := Matrix.isHermitian_iff_isSymm.mp (isHermitian_regInvSqrtPrecond hQ hr m)
  refine posSemidef_of_isSymm_and_inner_nonneg (by
    subst hP; simp [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.mul_assoc, h1.eq]) fun v ↦ ?_
  have hPR : ⟪v, euclidCLM (P * R) v⟫_ℝ = ‖euclidCLM R v‖ ^ 2 := by
    rw [euclidCLM_mul_apply, inner_euclidCLM_right, hP, Matrix.transpose_transpose,
      real_inner_self_eq_norm_sq]
  rw [euclidCLM_sub, sub_apply, inner_sub_right, euclidCLM_smul, smul_apply, inner_smul_right, hPR]
  exact sub_nonneg.mpr (inner_prolong_regInvSqrtPrecond_restrict_le hP hQ hr hm v)

/-- Full-space Loewner lower sandwich
`(1 / Real.sqrt M) • (P * R) ≼ P * regInvSqrtPrecond hQ hr m * R` when `P = Rᵀ`, `0 < m ≤ M`, and
all eigenvalues of `Q` are at most `M`. -/
theorem posSemidef_prolong_regInvSqrtPrecond_restrict_sub {n : ℕ}
    {R : Matrix (Fin d) (Fin n) ℝ} {P : Matrix (Fin n) (Fin d) ℝ} (hP : P = Rᵀ)
    (hQ : Q.IsHermitian) (hr : r + 1 ≤ d) {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hEig : ∀ i : Fin d, sortedEigenvalues hQ i ≤ M) :
    (P * regInvSqrtPrecond hQ hr m * R - (1 / Real.sqrt M) • (P * R)).PosSemidef := by
  have h1 := Matrix.isHermitian_iff_isSymm.mp (isHermitian_regInvSqrtPrecond hQ hr m)
  refine posSemidef_of_isSymm_and_inner_nonneg (by
    subst hP; simp [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.mul_assoc, h1.eq]) fun v ↦ ?_
  have hPR : ⟪v, euclidCLM (P * R) v⟫_ℝ = ‖euclidCLM R v‖ ^ 2 := by
    rw [euclidCLM_mul_apply, inner_euclidCLM_right, hP, Matrix.transpose_transpose,
      real_inner_self_eq_norm_sq]
  rw [euclidCLM_sub, sub_apply, inner_sub_right, euclidCLM_smul, smul_apply, inner_smul_right, hPR]
  exact sub_nonneg.mpr (le_inner_prolong_regInvSqrtPrecond_restrict hP hQ hr hm hmM hEig v)
private theorem outerProd_eig_of_repr_ne_zero (v : EuclideanSpace ℝ (Fin d)) {j : Fin d}
    (hc : ((sortedEigenvectorBasis (isHermitian_outerProd v)).repr v).ofLp j ≠ 0) :
    sortedEigenvalues (isHermitian_outerProd v) j = ‖v‖ ^ 2 := by
  apply mul_right_cancel₀ hc
  calc
    sortedEigenvalues (isHermitian_outerProd v) j *
        ((sortedEigenvectorBasis (isHermitian_outerProd v)).repr v).ofLp j
      = ((sortedEigenvectorBasis (isHermitian_outerProd v)).repr
          (euclidCLM (outerProd v) v)).ofLp j :=
        (repr_euclidCLM_of_basis_eig (isHermitian_outerProd v) (isHermitian_outerProd v)
          (euclidCLM_sortedEigenvectorBasis (isHermitian_outerProd v)) v j).symm
    _ = ‖v‖ ^ 2 * ((sortedEigenvectorBasis (isHermitian_outerProd v)).repr v).ofLp j := by
        rw [euclidCLM_outerProd_apply, real_inner_self_eq_norm_sq, map_smul, PiLp.smul_apply,
          smul_eq_mul]

/-- Exact leading eigenvalue of `outerProd v`: when `0 < d`,
`sortedEigenvalues (isHermitian_outerProd v) ⟨0, hd⟩ = ‖v‖ ^ 2`. -/
theorem sortedEigenvalues_outerProd_zero (v : EuclideanSpace ℝ (Fin d)) (hd : 0 < d) :
    sortedEigenvalues (isHermitian_outerProd v) ⟨0, hd⟩ = ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · subst hv
    have h0 : sortedEigenvalues (isHermitian_outerProd 0) ⟨0, hd⟩ ≤ 0 := by
      simpa using sortedEigenvalues_outerProd_le (0 : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩
    have hge : 0 ≤ sortedEigenvalues (isHermitian_outerProd 0) ⟨0, hd⟩ :=
      sortedEigenvalues_nonneg_of_posSemidef (posSemidef_outerProd 0) ⟨0, hd⟩
    rw [norm_zero, zero_pow two_ne_zero]; exact le_antisymm h0 hge
  · obtain ⟨k, hk⟩ := exists_repr_sq_pos (isHermitian_outerProd v) hv
    have hlk := outerProd_eig_of_repr_ne_zero (j := k) v (fun h0 ↦ by rw [h0] at hk; simp at hk)
    refine le_antisymm (sortedEigenvalues_outerProd_le v ⟨0, hd⟩) ?_
    rw [← hlk]
    exact sortedEigenvalues_antitone (isHermitian_outerProd v) (Fin.mk_le_mk.mpr (Nat.zero_le k.1))

/-- Exact rank-one action of `regInvSqrtPrecond (isHermitian_outerProd v) hr m` on `v`, yielding
`(Real.sqrt (max (‖v‖ ^ 2) m))⁻¹ • v`. -/
theorem euclidCLM_regInvSqrtPrecond_outerProd_self
    (v : EuclideanSpace ℝ (Fin d)) (hr : r + 1 ≤ d) (m : ℝ) :
    euclidCLM (regInvSqrtPrecond (isHermitian_outerProd v) hr m) v =
      (Real.sqrt (max (‖v‖ ^ 2) m))⁻¹ • v := by
  have hd : 0 < d := by omega
  let zeroFin : Fin d := ⟨0, hd⟩
  apply (sortedEigenvectorBasis (isHermitian_outerProd v)).repr.injective; ext j
  rw [repr_euclidCLM_of_basis_eig (isHermitian_outerProd v)
      (isHermitian_regInvSqrtPrecond (isHermitian_outerProd v) hr m)
      (euclidCLM_regInvSqrtPrecond_sortedEigenvectorBasis (isHermitian_outerProd v) hr m) v j,
    map_smul, PiLp.smul_apply, smul_eq_mul]
  by_cases hc : ((sortedEigenvectorBasis (isHermitian_outerProd v)).repr v).ofLp j = 0
  · rw [hc, mul_zero, mul_zero]
  · have hlj := outerProd_eig_of_repr_ne_zero v hc
    have hj0 : j = zeroFin := by
      by_contra hj_ne
      have hsum : (((sortedEigenvectorBasis (isHermitian_outerProd v)).repr v).ofLp zeroFin) ^ 2 +
          (((sortedEigenvectorBasis (isHermitian_outerProd v)).repr v).ofLp j) ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [norm_sq_eq_sum_repr_sq (isHermitian_outerProd v) v]
        exact Finset.add_le_sum (fun i _ ↦ sq_nonneg _)
          (Finset.mem_univ zeroFin) (Finset.mem_univ j) (Ne.symm hj_ne)
      have hsq_eq : ∀ i : Fin d,
          (((sortedEigenvectorBasis (isHermitian_outerProd v)).repr v).ofLp i) ^ 2 =
            sortedEigenvalues (isHermitian_outerProd v) i := fun i ↦ by
        rw [sortedEigenvalues_eq_inner, inner_euclidCLM_outerProd_self, real_inner_comm,
          OrthonormalBasis.repr_apply_apply]
      rw [hsq_eq zeroFin, hsq_eq j, sortedEigenvalues_outerProd_zero v hd, hlj] at hsum
      have hpos : 0 < ‖v‖ ^ 2 := by rw [← hlj, ← hsq_eq j]; exact sq_pos_of_ne_zero hc
      linarith
    subst hj0
    have hcond : (if zeroFin.1 < r then zeroFin else ⟨r, hr⟩) = zeroFin := by
      split_ifs with hr0
      · rfl
      · have hr_eq : r = 0 := by simp [zeroFin] at hr0; omega
        ext; simp [zeroFin, hr_eq]
    rw [hcond, sortedEigenvalues_outerProd_zero v hd, flooredEigenvalue_eq_max]

end RegularizedPreconditioners

end TruncatedSVDPreconditioner

/-! ### Simba coarse model, coarse/fine directions, and EMA momentum iteration -/

section SimbaAlgorithm
variable {n n_l r : ℕ}

/-- Simba coarse-level gradient outer-product preconditioner `Q_l = R * (G Gᵀ) * Rᵀ`. -/
def simbaCoarsePrecond (R : Matrix (Fin n_l) (Fin n) ℝ)
    (G : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n_l) (Fin n_l) ℝ := R * outerProd G * Rᵀ
theorem simbaCoarsePrecond_def (R : Matrix (Fin n_l) (Fin n) ℝ)
    (G : EuclideanSpace ℝ (Fin n)) : simbaCoarsePrecond R G = R * outerProd G * Rᵀ := rfl

/-- `simbaCoarsePrecond R G` equals `outerProd (euclidCLM R G)`. -/
theorem simbaCoarsePrecond_eq_outerProd (R : Matrix (Fin n_l) (Fin n) ℝ)
    (G : EuclideanSpace ℝ (Fin n)) : simbaCoarsePrecond R G = outerProd (euclidCLM R G) :=
  mul_outerProd_mul_transpose R G

/-- `simbaCoarsePrecond R G` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_simbaCoarsePrecond (R : Matrix (Fin n_l) (Fin n) ℝ)
    (G : EuclideanSpace ℝ (Fin n)) : (simbaCoarsePrecond R G).IsHermitian := by
  rw [simbaCoarsePrecond_eq_outerProd]; exact isHermitian_outerProd (euclidCLM R G)

/-- `simbaCoarsePrecond R G` is positive semidefinite. -/
theorem posSemidef_simbaCoarsePrecond (R : Matrix (Fin n_l) (Fin n) ℝ)
    (G : EuclideanSpace ℝ (Fin n)) : (simbaCoarsePrecond R G).PosSemidef := by
  rw [simbaCoarsePrecond_eq_outerProd]; exact posSemidef_outerProd (euclidCLM R G)

/-- Every eigenvalue of `simbaCoarsePrecond R G` is bounded above by `‖euclidCLM R G‖ ^ 2`. -/
theorem sortedEigenvalues_simbaCoarsePrecond_le (R : Matrix (Fin n_l) (Fin n) ℝ)
    (G : EuclideanSpace ℝ (Fin n)) (i : Fin n_l) :
    sortedEigenvalues (isHermitian_simbaCoarsePrecond R G) i ≤ ‖euclidCLM R G‖ ^ 2 := by
  have h1 : sortedEigenvalues (isHermitian_simbaCoarsePrecond R G) i =
      sortedEigenvalues (isHermitian_outerProd (euclidCLM R G)) i := by
    have := simbaCoarsePrecond_eq_outerProd R G; congr!
  rw [h1]; exact sortedEigenvalues_outerProd_le (euclidCLM R G) i

/-- Simba regularized coarse quadratic model
`F(y) = ⟪R G, y - y0⟫ + (1/2) ⟪Q̃_l^{1/2} (y - y0), y - y0⟫`. -/
def simbaCoarseModel (R : Matrix (Fin n_l) (Fin n) ℝ) (G : EuclideanSpace ℝ (Fin n))
    (hr : r + 1 ≤ n_l) (m : ℝ) (y0 y : EuclideanSpace ℝ (Fin n_l)) : ℝ :=
  ⟪euclidCLM R G, y - y0⟫_ℝ +
    (1 / 2 : ℝ) *
      ⟪euclidCLM (regSqrtPrecond (isHermitian_simbaCoarsePrecond R G) hr m) (y - y0), y - y0⟫_ℝ
theorem simbaCoarseModel_def (R : Matrix (Fin n_l) (Fin n) ℝ) (G : EuclideanSpace ℝ (Fin n))
    (hr : r + 1 ≤ n_l) (m : ℝ) (y0 y : EuclideanSpace ℝ (Fin n_l)) :
    simbaCoarseModel R G hr m y0 y =
      ⟪euclidCLM R G, y - y0⟫_ℝ +
        (1 / 2 : ℝ) *
          ⟪euclidCLM (regSqrtPrecond (isHermitian_simbaCoarsePrecond R G) hr m) (y - y0),
            y - y0⟫_ℝ := rfl
@[simp, grind =] theorem simbaCoarseModel_self (R : Matrix (Fin n_l) (Fin n) ℝ)
    (G : EuclideanSpace ℝ (Fin n)) (hr : r + 1 ≤ n_l) (m : ℝ) (y0 : EuclideanSpace ℝ (Fin n_l)) :
    simbaCoarseModel R G hr m y0 y0 = 0 := by simp [simbaCoarseModel_def]
@[simp, grind =] theorem simbaCoarseModel_add (R : Matrix (Fin n_l) (Fin n) ℝ)
    (G : EuclideanSpace ℝ (Fin n)) (hr : r + 1 ≤ n_l) (m : ℝ)
    (y0 d : EuclideanSpace ℝ (Fin n_l)) :
    simbaCoarseModel R G hr m y0 (y0 + d) =
      ⟪euclidCLM R G, d⟫_ℝ +
        (1 / 2 : ℝ) *
          ⟪euclidCLM (regSqrtPrecond (isHermitian_simbaCoarsePrecond R G) hr m) d, d⟫_ℝ := by
  simp [simbaCoarseModel_def]

/-- Simba coarse-level preconditioned search direction `-P Q̃_l^{-1/2} R G`. -/
def simbaCoarseDir (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ)
    (G : EuclideanSpace ℝ (Fin n)) (hr : r + 1 ≤ n_l) (m : ℝ) : EuclideanSpace ℝ (Fin n) :=
  -euclidCLM P
    (euclidCLM (regInvSqrtPrecond (isHermitian_simbaCoarsePrecond R G) hr m) (euclidCLM R G))
theorem simbaCoarseDir_def (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ)
    (G : EuclideanSpace ℝ (Fin n)) (hr : r + 1 ≤ n_l) (m : ℝ) :
    simbaCoarseDir R P G hr m =
      -euclidCLM P
        (euclidCLM (regInvSqrtPrecond (isHermitian_simbaCoarsePrecond R G) hr m)
          (euclidCLM R G)) := rfl

/-- Exact closed-form evaluation of `simbaCoarseDir R P G hr m` via the rank-one spectral action. -/
theorem simbaCoarseDir_eq_smul (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ)
    (G : EuclideanSpace ℝ (Fin n)) (hr : r + 1 ≤ n_l) (m : ℝ) :
    simbaCoarseDir R P G hr m =
      -(Real.sqrt (max (‖euclidCLM R G‖ ^ 2) m))⁻¹ • euclidCLM P (euclidCLM R G) := by
  rw [simbaCoarseDir_def]
  have hMat : regInvSqrtPrecond (isHermitian_simbaCoarsePrecond R G) hr m =
      regInvSqrtPrecond (isHermitian_outerProd (euclidCLM R G)) hr m := by
    have := simbaCoarsePrecond_eq_outerProd R G; congr!
  rw [hMat, euclidCLM_regInvSqrtPrecond_outerProd_self (euclidCLM R G) hr m, map_smul, neg_smul]

/-- For `0 < m`, `simbaCoarseModel` has the unique global minimizer `y_0 - Q̃_l^{-1/2} R G`. -/
theorem isMinOn_simbaCoarseModel_iff (R : Matrix (Fin n_l) (Fin n) ℝ)
    (G : EuclideanSpace ℝ (Fin n)) (hr : r + 1 ≤ n_l) {m : ℝ} (hm : 0 < m)
    (y0 y : EuclideanSpace ℝ (Fin n_l)) :
    IsMinOn (simbaCoarseModel R G hr m y0) Set.univ y ↔
      y = y0 - euclidCLM (regInvSqrtPrecond (isHermitian_simbaCoarsePrecond R G) hr m)
        (euclidCLM R G) :=
  isMinOn_posDef_quadratic_iff
    (posDef_regSqrtPrecond (isHermitian_simbaCoarsePrecond R G) hr hm)
    (regSqrtPrecond_mul_regInvSqrtPrecond (isHermitian_simbaCoarsePrecond R G) hr hm)
    (euclidCLM R G) y0 y

/-- Lifting the `simbaCoarseModel` minimizer via `coarseSearchDir P` gives `simbaCoarseDir`. -/
theorem coarseSearchDir_simbaCoarseModel (R : Matrix (Fin n_l) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n_l) ℝ) (G : EuclideanSpace ℝ (Fin n)) (hr : r + 1 ≤ n_l) (m : ℝ)
    (y0 : EuclideanSpace ℝ (Fin n_l)) :
    coarseSearchDir P
      (y0 - euclidCLM (regInvSqrtPrecond (isHermitian_simbaCoarsePrecond R G) hr m)
        (euclidCLM R G)) y0 = simbaCoarseDir R P G hr m := by
  simp [coarseSearchDir_def, simbaCoarseDir_def]

/-- Simba fine-level gradient outer-product preconditioner `Q = G Gᵀ`. -/
def simbaFinePrecond (G : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ := outerProd G
theorem simbaFinePrecond_def (G : EuclideanSpace ℝ (Fin n)) :
    simbaFinePrecond G = outerProd G := rfl
@[simp, grind =] theorem simbaFinePrecond_apply (G : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    simbaFinePrecond G i j = G.ofLp i * G.ofLp j := rfl

/-- `simbaFinePrecond G` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_simbaFinePrecond (G : EuclideanSpace ℝ (Fin n)) :
    (simbaFinePrecond G).IsHermitian := isHermitian_outerProd G

/-- `simbaFinePrecond G` is positive semidefinite. -/
theorem posSemidef_simbaFinePrecond (G : EuclideanSpace ℝ (Fin n)) :
    (simbaFinePrecond G).PosSemidef := posSemidef_outerProd G

/-- Every eigenvalue of `simbaFinePrecond G` is bounded above by `‖G‖ ^ 2`. -/
theorem sortedEigenvalues_simbaFinePrecond_le (G : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    sortedEigenvalues (isHermitian_simbaFinePrecond G) i ≤ ‖G‖ ^ 2 :=
  sortedEigenvalues_outerProd_le G i

/-- Simba fine-level preconditioned search direction `-Q̃^{-1/2} G`. -/
def simbaFineDir (G : EuclideanSpace ℝ (Fin n)) (hr : r + 1 ≤ n) (m : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  -euclidCLM (regInvSqrtPrecond (isHermitian_simbaFinePrecond G) hr m) G
theorem simbaFineDir_def (G : EuclideanSpace ℝ (Fin n)) (hr : r + 1 ≤ n) (m : ℝ) :
    simbaFineDir G hr m =
      -euclidCLM (regInvSqrtPrecond (isHermitian_simbaFinePrecond G) hr m) G := rfl

/-- Exact closed-form evaluation of `simbaFineDir G hr m`. -/
theorem simbaFineDir_eq_smul (G : EuclideanSpace ℝ (Fin n)) (hr : r + 1 ≤ n) (m : ℝ) :
    simbaFineDir G hr m = -(Real.sqrt (max (‖G‖ ^ 2) m))⁻¹ • G := by
  change -euclidCLM (regInvSqrtPrecond (isHermitian_outerProd G) hr m) G = _
  rw [euclidCLM_regInvSqrtPrecond_outerProd_self G hr m, neg_smul]

/-- With identity transfer operators (`R = 1`, `P = 1`), `simbaCoarseDir` reduces to `simbaFineDir`.
-/
@[simp, grind =] theorem simbaCoarseDir_one (G : EuclideanSpace ℝ (Fin n)) (hr : r + 1 ≤ n)
    (m : ℝ) :
    simbaCoarseDir (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) G hr m =
      simbaFineDir G hr m := by
  rw [simbaCoarseDir_eq_smul, simbaFineDir_eq_smul, euclidCLM_one, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply]

/-- State of the Simba iteration with EMA gradient momentum on `ℝ^n`. -/
@[ext] structure SimbaMomentumState (n : ℕ) where
  /-- Current parameter iterate `x ∈ ℝ^n`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Exponential moving average `G ∈ ℝ^n` of past and current gradients. -/
  gradEMA : EuclideanSpace ℝ (Fin n)

/-- Canonical zero state for `SimbaMomentumState`. -/
instance instInhabitedSimbaMomentumState (n : ℕ) : Inhabited (SimbaMomentumState n) :=
  ⟨{ x := 0, gradEMA := 0 }⟩

/-- One iteration step of Simba with EMA momentum parameter `beta` and step size `t`. -/
def simbaMomentumStep (grad_fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ)
    (hr : r + 1 ≤ n_l) (m beta t : ℝ) (state : SimbaMomentumState n) : SimbaMomentumState n :=
  let nextEMA := beta • state.gradEMA + grad_fn state.x
  { x := state.x + t • simbaCoarseDir R P nextEMA hr m, gradEMA := nextEMA }
theorem simbaMomentumStep_def (grad_fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ)
    (hr : r + 1 ≤ n_l) (m beta t : ℝ) (state : SimbaMomentumState n) :
    simbaMomentumStep grad_fn R P hr m beta t state =
      { x := state.x + t • simbaCoarseDir R P (beta • state.gradEMA + grad_fn state.x) hr m
        gradEMA := beta • state.gradEMA + grad_fn state.x } := rfl
@[simp, grind =] theorem simbaMomentumStep_x
    (grad_fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ)
    (hr : r + 1 ≤ n_l) (m beta t : ℝ) (state : SimbaMomentumState n) :
    (simbaMomentumStep grad_fn R P hr m beta t state).x =
      state.x + t • simbaCoarseDir R P (beta • state.gradEMA + grad_fn state.x) hr m := rfl
@[simp, grind =] theorem simbaMomentumStep_gradEMA
    (grad_fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ)
    (hr : r + 1 ≤ n_l) (m beta t : ℝ) (state : SimbaMomentumState n) :
    (simbaMomentumStep grad_fn R P hr m beta t state).gradEMA =
      beta • state.gradEMA + grad_fn state.x := rfl

/-- With `beta = 0`, `simbaMomentumStep` reduces to the momentum-free Simba coarse step. -/
@[simp, grind =] theorem simbaMomentumStep_zero_beta
    (grad_fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n_l) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n_l) ℝ)
    (hr : r + 1 ≤ n_l) (m t : ℝ) (state : SimbaMomentumState n) :
    simbaMomentumStep grad_fn R P hr m 0 t state =
      { x := state.x + t • simbaCoarseDir R P (grad_fn state.x) hr m
        gradEMA := grad_fn state.x } := by simp [simbaMomentumStep_def]

/-- Full iterate sequence `(x_k, G_k)` of Simba with EMA momentum initialized at `(x_0, 0)`. -/
def simbaMomentumIter (grad_fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : ℕ → Matrix (Fin n_l) (Fin n) ℝ) (P : ℕ → Matrix (Fin n) (Fin n_l) ℝ)
    (hr : r + 1 ≤ n_l) (m beta : ℝ) (t : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) : SimbaMomentumState n :=
  Nat.rec { x := x0, gradEMA := 0 }
    (fun j prev ↦ simbaMomentumStep grad_fn (R j) (P j) hr m beta (t j) prev) k
theorem simbaMomentumIter_def (grad_fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : ℕ → Matrix (Fin n_l) (Fin n) ℝ) (P : ℕ → Matrix (Fin n) (Fin n_l) ℝ)
    (hr : r + 1 ≤ n_l) (m beta : ℝ) (t : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    simbaMomentumIter grad_fn R P hr m beta t x0 k =
      Nat.rec { x := x0, gradEMA := 0 }
        (fun j prev ↦ simbaMomentumStep grad_fn (R j) (P j) hr m beta (t j) prev) k := rfl
@[simp, grind =] theorem simbaMomentumIter_zero
    (grad_fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : ℕ → Matrix (Fin n_l) (Fin n) ℝ) (P : ℕ → Matrix (Fin n) (Fin n_l) ℝ)
    (hr : r + 1 ≤ n_l) (m beta : ℝ) (t : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin n)) :
    simbaMomentumIter grad_fn R P hr m beta t x0 0 = { x := x0, gradEMA := 0 } := rfl
@[simp, grind =] theorem simbaMomentumIter_succ
    (grad_fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : ℕ → Matrix (Fin n_l) (Fin n) ℝ) (P : ℕ → Matrix (Fin n) (Fin n_l) ℝ)
    (hr : r + 1 ≤ n_l) (m beta : ℝ) (t : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    simbaMomentumIter grad_fn R P hr m beta t x0 (k + 1) =
      simbaMomentumStep grad_fn (R k) (P k) hr m beta (t k)
        (simbaMomentumIter grad_fn R P hr m beta t x0 k) := rfl

end SimbaAlgorithm

/-! ### Uniform-sampling-without-replacement coordinate restriction -/

section CoordinateSampling
variable {n n_l : ℕ}

/-- Coordinate restriction matrix `R ∈ ℝ^{n_l × n}` selecting rows `s i` of the identity matrix. -/
def coordRestriction (s : Fin n_l ↪ Fin n) : Matrix (Fin n_l) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j = s i then 1 else 0
theorem coordRestriction_def (s : Fin n_l ↪ Fin n) :
    coordRestriction s = Matrix.of fun i j ↦ if j = s i then 1 else 0 := rfl
@[simp, grind =] theorem coordRestriction_apply (s : Fin n_l ↪ Fin n) (i : Fin n_l) (j : Fin n) :
    coordRestriction s i j = if j = s i then 1 else 0 := rfl

/-- Coordinate prolongation matrix `P = Rᵀ ∈ ℝ^{n × n_l}` associated with `s : Fin n_l ↪ Fin n`. -/
def coordProlongation (s : Fin n_l ↪ Fin n) : Matrix (Fin n) (Fin n_l) ℝ := (coordRestriction s)ᵀ
theorem coordProlongation_def (s : Fin n_l ↪ Fin n) :
    coordProlongation s = (coordRestriction s)ᵀ := rfl
@[simp, grind =] theorem coordProlongation_apply (s : Fin n_l ↪ Fin n) (j : Fin n) (i : Fin n_l) :
    coordProlongation s j i = if j = s i then 1 else 0 := rfl

/-- Right-inverse identity `coordRestriction s * coordProlongation s = 1`. -/
@[simp, grind =] theorem coordRestriction_mul_coordProlongation (s : Fin n_l ↪ Fin n) :
    coordRestriction s * coordProlongation s = 1 := by
  ext i k; simp [Matrix.mul_apply, Matrix.one_apply, s.injective.eq_iff, eq_comm]

/-- Every coordinate-sampling pair `(coordRestriction s, coordProlongation s)` satisfies
`IsTransferPair`. -/
theorem isTransferPair_coordRestriction (s : Fin n_l ↪ Fin n) :
    IsTransferPair (coordRestriction s) (coordProlongation s) := by
  refine ⟨rfl, le_antisymm (Matrix.rank_le_width (coordProlongation s)) ?_⟩
  calc
    n_l = (1 : Matrix (Fin n_l) (Fin n_l) ℝ).rank := by simp
    _ = (coordRestriction s * coordProlongation s).rank := by
        rw [coordRestriction_mul_coordProlongation]
    _ ≤ (coordProlongation s).rank :=
        Matrix.rank_mul_le_right (coordRestriction s) (coordProlongation s)
@[simp, grind =] theorem mulVec_coordRestriction_apply (s : Fin n_l ↪ Fin n) (v : Fin n → ℝ)
    (i : Fin n_l) : (coordRestriction s *ᵥ v) i = v (s i) := by simp [Matrix.mulVec, dotProduct]

/-- Coordinate evaluation of `euclidCLM (coordRestriction s) x`. -/
@[grind =] theorem ofLp_euclidCLM_coordRestriction_apply (s : Fin n_l ↪ Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n_l) :
    (euclidCLM (coordRestriction s) x).ofLp i = x.ofLp (s i) := by simp

/-- Squared Euclidean norm of `euclidCLM (coordRestriction s) x`. -/
theorem norm_euclidCLM_coordRestriction_sq (s : Fin n_l ↪ Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖euclidCLM (coordRestriction s) x‖ ^ 2 = ∑ i : Fin n_l, (x.ofLp (s i)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Real.norm_eq_abs, sq_abs, ofLp_euclidCLM_coordRestriction_apply]

/-- Coordinate restriction is non-expansive: `‖euclidCLM (coordRestriction s) x‖ ≤ ‖x‖`. -/
theorem norm_euclidCLM_coordRestriction_le (s : Fin n_l ↪ Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖euclidCLM (coordRestriction s) x‖ ≤ ‖x‖ := by
  have hsq : ‖euclidCLM (coordRestriction s) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_euclidCLM_coordRestriction_sq,
      ← Finset.sum_map Finset.univ s (fun j ↦ (x.ofLp j) ^ 2), EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ ↦ sq_nonneg _)).trans_eq ?_
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (euclidCLM (coordRestriction s) x), norm_nonneg x]

/-- Coordinate prolongation is an isometry: `‖euclidCLM (coordProlongation s) y‖ = ‖y‖`. -/
@[simp, grind =] theorem norm_euclidCLM_coordProlongation (s : Fin n_l ↪ Fin n)
    (y : EuclideanSpace ℝ (Fin n_l)) : ‖euclidCLM (coordProlongation s) y‖ = ‖y‖ := by
  have hsq : ‖euclidCLM (coordProlongation s) y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_euclidCLM_left, coordProlongation_def,
      Matrix.transpose_transpose, ← coordProlongation_def, ← euclidCLM_mul_apply,
      coordRestriction_mul_coordProlongation, euclidCLM_one, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (euclidCLM (coordProlongation s) y), norm_nonneg y]

/-- When `0 < n_l`, `coordRestriction s` has exact $\ell_2$ operator norm `1`. -/
@[simp, grind =] theorem l2OpNorm_coordRestriction (hn_l : 0 < n_l) (s : Fin n_l ↪ Fin n) :
    l2OpNorm (coordRestriction s) = 1 := by
  refine le_antisymm ((l2OpNorm_le_iff zero_le_one).mpr fun x ↦ ?_) ?_
  · simpa using norm_euclidCLM_coordRestriction_le s x
  · rw [← l2OpNorm_transpose, ← coordProlongation_def]
    let y0 : EuclideanSpace ℝ (Fin n_l) := EuclideanSpace.single ⟨0, hn_l⟩ (1 : ℝ)
    have hy0 : ‖y0‖ = 1 := by simp [y0]
    have hle := norm_euclidCLM_le (coordProlongation s) y0
    rwa [norm_euclidCLM_coordProlongation, hy0, mul_one] at hle

/-- When `0 < n_l`, `opNormBound (coordRestriction s) (coordProlongation s) = 1`. -/
@[simp, grind =] theorem opNormBound_coordRestriction (hn_l : 0 < n_l) (s : Fin n_l ↪ Fin n) :
    opNormBound (coordRestriction s) (coordProlongation s) = 1 :=
  (opNormBound_eq_of_transpose (coordProlongation_def s)).trans (l2OpNorm_coordRestriction hn_l s)

/-- Sample space of `n_l`-element coordinate subsets drawn without replacement from `Fin n`. -/
abbrev CoordSample (n n_l : ℕ) : Type := {S : Finset (Fin n) // S.card = n_l}

/-- Canonical order-preserving index embedding `Fin n_l ↪ Fin n` of a coordinate sample `S`. -/
def CoordSample.toEmbedding (S : CoordSample n n_l) : Fin n_l ↪ Fin n :=
  (S.1.orderEmbOfFin S.2).toEmbedding
theorem CoordSample.toEmbedding_def (S : CoordSample n n_l) :
    S.toEmbedding = (S.1.orderEmbOfFin S.2).toEmbedding := rfl
@[simp, grind =] theorem CoordSample.map_univ_toEmbedding (S : CoordSample n n_l) :
    Finset.univ.map S.toEmbedding = S.1 := by
  rw [CoordSample.toEmbedding_def, Finset.map_orderEmbOfFin_univ]

/-- The number of `n_l`-coordinate samples without replacement from `Fin n` is `n.choose n_l`. -/
theorem card_coordSample (n n_l : ℕ) : Fintype.card (CoordSample n n_l) = Nat.choose n n_l := by
  rw [Fintype.card_subtype]
  have hfilter : Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = n_l) =
      (Finset.univ : Finset (Fin n)).powersetCard n_l := by ext S; simp [Finset.mem_powersetCard]
  rw [hfilter, Finset.card_powersetCard, Finset.card_fin]

/-- For `S : CoordSample n n_l`, `‖euclidCLM (coordRestriction S.toEmbedding) x‖ ^ 2` equals
`∑ j ∈ S.1, (x.ofLp j) ^ 2`. -/
theorem norm_coordSample_sq (S : CoordSample n n_l) (x : EuclideanSpace ℝ (Fin n)) :
    ‖euclidCLM (coordRestriction S.toEmbedding) x‖ ^ 2 = ∑ j ∈ S.1, (x.ofLp j) ^ 2 := by
  rw [norm_euclidCLM_coordRestriction_sq,
    ← Finset.sum_map Finset.univ S.toEmbedding (fun j ↦ (x.ofLp j) ^ 2),
    CoordSample.map_univ_toEmbedding]

/-- Exact double-counting sum identity over all `n_l`-coordinate samples without replacement. -/
theorem sum_norm_coordSample_sq (hn_l : 0 < n_l) (hle : n_l ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ S : CoordSample n n_l, ‖euclidCLM (coordRestriction S.toEmbedding) x‖ ^ 2 =
      (Nat.choose (n - 1) (n_l - 1) : ℝ) * ‖x‖ ^ 2 := by
  have hn : 0 < n := hn_l.trans_le hle
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_l.ne'
  simp only [norm_coordSample_sq, Nat.succ_sub_one]
  have hsub : (∑ S : CoordSample (n' + 1) (k' + 1), ∑ j ∈ S.1, (x.ofLp j) ^ 2) =
      ∑ S ∈ (Finset.univ : Finset (Fin (n' + 1))).powersetCard (k' + 1),
        ∑ j ∈ S, (x.ofLp j) ^ 2 := by
    symm; refine Finset.sum_subtype _ (fun S ↦ ?_) (fun S ↦ ∑ j ∈ S, (x.ofLp j) ^ 2)
    simp [Finset.mem_powersetCard]
  rw [hsub]
  calc
    ∑ S ∈ (Finset.univ : Finset (Fin (n' + 1))).powersetCard (k' + 1), ∑ j ∈ S, (x.ofLp j) ^ 2
      = ∑ S ∈ (Finset.univ : Finset (Fin (n' + 1))).powersetCard (k' + 1),
          ∑ j : Fin (n' + 1), if j ∈ S then (x.ofLp j) ^ 2 else 0 :=
        Finset.sum_congr rfl fun S _ ↦ by rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ j : Fin (n' + 1),
          ∑ S ∈ (Finset.univ : Finset (Fin (n' + 1))).powersetCard (k' + 1),
            if ({j} : Finset (Fin (n' + 1))) ⊆ S then (x.ofLp j) ^ 2 else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun S _ ↦ by
          simp [Finset.singleton_subset_iff]
    _ = ∑ j : Fin (n' + 1), (Nat.choose n' k' : ℝ) * (x.ofLp j) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard := Finset.card_filter_powersetCard_subset ({j} : Finset (Fin (n' + 1)))
          Finset.univ (k' + 1) (Finset.subset_univ _) (by simp)
        simp only [Finset.card_fin, Finset.card_singleton, Nat.add_sub_cancel] at hcard; rw [hcard]
    _ = (Nat.choose n' k' : ℝ) * ‖x‖ ^ 2 := by
        rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Exact uniform-sampling-without-replacement expectation identity: for `0 < n_l ≤ n`, the uniform
average of `‖euclidCLM (coordRestriction S.toEmbedding) x‖ ^ 2` equals `(n_l / n) * ‖x‖ ^ 2`. -/
theorem expectation_norm_coordSample_sq (hn_l : 0 < n_l) (hle : n_l ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (Fintype.card (CoordSample n n_l) : ℝ)⁻¹ *
        (∑ S : CoordSample n n_l, ‖euclidCLM (coordRestriction S.toEmbedding) x‖ ^ 2) =
      ((n_l : ℝ) / (n : ℝ)) * ‖x‖ ^ 2 := by
  rw [card_coordSample, sum_norm_coordSample_sq hn_l hle x]
  have hn : 0 < n := hn_l.trans_le hle
  have hchoose_pos : (0 : ℝ) < (Nat.choose n n_l : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hle)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbinom_nat : n * Nat.choose (n - 1) (n_l - 1) = Nat.choose n n_l * n_l := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (n_l - 1)
    rwa [Nat.sub_add_cancel (Nat.succ_le_of_lt hn),
      Nat.sub_add_cancel (Nat.succ_le_of_lt hn_l)] at h
  have hbinom : (n : ℝ) * (Nat.choose (n - 1) (n_l - 1) : ℝ) =
      (Nat.choose n n_l : ℝ) * (n_l : ℝ) := by exact_mod_cast hbinom_nat
  have hratio : (Nat.choose n n_l : ℝ)⁻¹ * (Nat.choose (n - 1) (n_l - 1) : ℝ) =
      (n_l : ℝ) / (n : ℝ) := by field_simp [hchoose_pos.ne', hn_pos.ne']; linarith
  rw [← mul_assoc, hratio]

/-- Pigeonhole coarse-capture existence (squared-norm form) for `0 < n_l ≤ n`. -/
theorem exists_coordSample_norm_sq_ge (hn_l : 0 < n_l) (hle : n_l ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ S : CoordSample n n_l,
      ((n_l : ℝ) / (n : ℝ)) * ‖x‖ ^ 2 ≤
        ‖euclidCLM (coordRestriction S.toEmbedding) x‖ ^ 2 := by
  have hcard_pos : 0 < Fintype.card (CoordSample n n_l) := by
    rw [card_coordSample]; exact Nat.choose_pos hle
  have hne_univ : (Finset.univ : Finset (CoordSample n n_l)).Nonempty :=
    Finset.card_pos.mp (by simpa using hcard_pos)
  by_contra hlt; push Not at hlt
  have hsum_lt : (∑ S : CoordSample n n_l, ‖euclidCLM (coordRestriction S.toEmbedding) x‖ ^ 2) <
      ∑ _S : CoordSample n n_l, ((n_l : ℝ) / (n : ℝ)) * ‖x‖ ^ 2 :=
    Finset.sum_lt_sum_of_nonempty hne_univ (fun S _ ↦ hlt S)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
  have havg_lt := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr (Nat.cast_pos.mpr hcard_pos))
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hcard_pos.ne'), one_mul,
    expectation_norm_coordSample_sq hn_l hle x] at havg_lt
  exact lt_irrefl _ havg_lt

/-- Pigeonhole coarse-capture existence (norm form) for `0 < n_l ≤ n`. -/
theorem exists_coordSample_norm_ge (hn_l : 0 < n_l) (hle : n_l ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ S : CoordSample n n_l,
      Real.sqrt ((n_l : ℝ) / (n : ℝ)) * ‖x‖ ≤
        ‖euclidCLM (coordRestriction S.toEmbedding) x‖ := by
  obtain ⟨S, hS⟩ := exists_coordSample_norm_sq_ge hn_l hle x; refine ⟨S, ?_⟩
  have hsq : (Real.sqrt ((n_l : ℝ) / (n : ℝ)) * ‖x‖) ^ 2 ≤
      ‖euclidCLM (coordRestriction S.toEmbedding) x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hS
  have hlhs : 0 ≤ Real.sqrt ((n_l : ℝ) / (n : ℝ)) * ‖x‖ := by positivity
  nlinarith [norm_nonneg (euclidCLM (coordRestriction S.toEmbedding) x)]

end CoordinateSampling

end

end Papers.arxiv_2309_05309
