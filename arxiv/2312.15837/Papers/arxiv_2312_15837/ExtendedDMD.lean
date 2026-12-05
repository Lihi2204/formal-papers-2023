module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zlatko Drmač, Igor Mezić, "A Data Driven
   Koopman–Schur Decomposition for Computational Analysis of Nonlinear Dynamics",
   arXiv:2312.15837, https://arxiv.org/abs/2312.15837, DOI: https://doi.org/10.1137/24m1672584.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.KhatriRao

/-!
# Extended Dynamic Mode Decomposition, the Kernel Trick, and the DMD Bridge

This module formalizes the finite-dimensional Extended Dynamic Mode Decomposition (EDMD) framework,
Rayleigh–Ritz compression via economy singular value decompositions, cross-product Gram matrices
and the kernel trick, spectral condition-number squaring, the exact transpose duality with Dynamic
Mode Decomposition (DMD), pointwise and kernel evaluation of approximate Koopman eigenfunctions,
and least-squares observable and snapshot modal reconstruction from Sections 3.1 and 3.3–3.6 of
Zlatko Drmač and Igor Mezić, *A Data Driven Koopman–Schur Decomposition for Computational Analysis
of Nonlinear Dynamics* (`arXiv:2312.15837`).

## Main declarations

- `Papers.arxiv_2312_15837.koopmanOp`, `Papers.arxiv_2312_15837.psiMatrix`,
  `Papers.arxiv_2312_15837.edmdCompression`, `Papers.arxiv_2312_15837.edmdResidual`:
  discrete-time Koopman composition operator, snapshot dictionary evaluation matrices,
  Moore–Penrose EDMD compression matrix $U_N = \Psi_x^\dagger \Psi_y$, empirical least-squares
  minimal-norm optimality, and exact Koopman action identity with residual.
- `Papers.arxiv_2312_15837.edmdRayleighQuotient`,
  `Papers.arxiv_2312_15837.edmdCompression_mul_V`,
  `Papers.arxiv_2312_15837.conjTranspose_V_mul_edmdCompression_mul_V_eq_kernel`:
  nullspace ambiguity removal, economy-SVD Rayleigh quotient $\widehat{U} = V^* U_N V$, exact
  invariant-subspace intertwining $U_N V = V \widehat{U}$, right-factor extraction
  $V = \Psi_x^* W \Sigma^{-1}$, and kernel-ready Rayleigh quotient formula.
- `Papers.arxiv_2312_15837.edmdGramXX`, `Papers.arxiv_2312_15837.edmdGramYX`,
  `Papers.arxiv_2312_15837.featureKernel`, `Papers.arxiv_2312_15837.spectralCondNum`,
  `Papers.arxiv_2312_15837.spectralCondNum_mul_conjTranspose_self`:
  cross-product Gram matrices $C_{xx} = \Psi_x \Psi_x^*$ and $C_{yx} = \Psi_y \Psi_x^*$,
  feature-space inner-product kernel identities, Moore–Penrose identity
  $(\Psi_x \Psi_x^*)^\dagger = (\Psi_x^\dagger)^* \Psi_x^\dagger$, and condition-number squaring
  $\kappa_2(\Psi_x \Psi_x^*) = \kappa_2(\Psi_x)^2$.
- `Papers.arxiv_2312_15837.coordBasis`, `Papers.arxiv_2312_15837.snapshotColMatrix`,
  `Papers.arxiv_2312_15837.dmdMatrix`, `Papers.arxiv_2312_15837.dmdRayleighQuotient`:
  coordinate-dictionary specialization $X = \Psi_x^T, Y = \Psi_y^T$, transpose duality
  $A_N = Y X^\dagger = U_N^T$ and $\widehat{A} = \widehat{U}^T$, Frobenius regression optimality,
  and Galerkin Ritz vector lifting.
- `Papers.arxiv_2312_15837.edmdEigenfunction`,
  `Papers.arxiv_2312_15837.koopmanOp_edmdEigenfunction_eq`,
  `Papers.arxiv_2312_15837.edmdEigenfunction_eq_kernel_dotProduct`,
  `Papers.arxiv_2312_15837.schmid_dmd_modes_eq`:
  Ritz eigenpair lifting, approximate Koopman eigenfunctions and Koopman residual equation,
  snapshot tabulation $\Phi_x = \Psi_x V S = W \Sigma S = C_{xx} W \Sigma^{-1} S$, arbitrary-point
  kernel evaluation, column-wise least-squares observable and snapshot reconstruction, transpose
  eigenvector duality, Schmid DMD mode specialization, and a concrete non-degenerate `Fin 2`
  coupled non-normal EDMD/DMD witness.

## Source correspondence

- Section 3.1 (`\label{SS=Num-Compress}`, `KSD.tex:268–345` in `arXiv:2312.15837`):
  `koopmanOp`, `psiMatrix`, `koopmanOp_psi_apply_eq_psiMatrix_comp`, `edmdCompression`,
  `empirical_residual_eq_norm_toEuclideanLin_sq`, `empirical_residual_le_iff_isLeastSquaresSol`,
  `existsUnique_isLeastSquaresSol_edmdCompression_col`, `existsUnique_empirical_residual_min_norm`,
  `edmdResidual`, `inner_toEuclideanLin_edmdResidual_eq_zero`,
  `koopmanOp_dotProduct_eq_edmdCompression_add_residual`,
  `koopmanOp_vecMul_eq_edmdCompression_add_residual`.
- Section 3.3 (`\label{SS=RQ_UN}`,
  `KSD.tex:406–444` in `arXiv:2312.15837`):
  `mul_edmdCompression_add_of_mul_eq_zero`, `pinv_pinv_mul_edmdCompression_add_mul_pinv`,
  `edmdRayleighQuotient`, `conjTranspose_V_mul_edmdCompression_mul_V_eq_inv_sigma`,
  `edmdCompression_mul_V`, `rightFactor_V_eq`,
  `conjTranspose_V_mul_edmdCompression_mul_V_eq_kernel`.
- Section 3.4 & 3.4.1 (`\label{SS=EDMD-kernek-trick}`,
  `KSD.tex:461–517` in `arXiv:2312.15837`):
  `edmdGramXX`, `edmdGramYX`, `featureKernel`, `isHermitian_edmdGramXX`,
  `edmdGramXX_eq_economySVD`, `edmdGramXX_psiMatrix_apply`, `edmdGramYX_psiMatrix_apply`,
  `spectralCondNum`, `pinv_mul_conjTranspose_self`, `spectralCondNum_mul_conjTranspose_self`,
  `coordBasis`, `snapshotColMatrix`, `dmdMatrix`,
  `dmdMatrix_transpose_eq_edmdCompression_transpose`, `dmdMatrix_frobenius_least_squares`,
  `dmdRayleighQuotient`, `dmdRayleighQuotient_eq_edmdRayleighQuotient_transpose`,
  `dmdRayleighQuotient_eq_mul_map_star_mul_inv_sigma`, `transpose_V_mul_dmdMatrix_eq`,
  `transpose_V_mul_dmdMatrix_mul_map_star_V_mul`.
- Sections 3.5 & 3.6 (`\label{SS=evaluate-fs}`,
  `KSD.tex:518–621` in `arXiv:2312.15837`):
  `edmdCompression_mulVec_V_of_eigenvector`, `edmdEigenfunction`,
  `koopmanOp_edmdEigenfunction_eq`, `psiMatrix_edmdEigenfunction_eq`,
  `mul_V_mul_eq_W_mul_diagonal`, `mul_V_mul_eq_gram_mul_W_mul_inv_sigma`,
  `edmdEigenfunction_eq_kernel_dotProduct`, `existsUnique_isLeastSquaresSol_phi_of_isUnit`,
  `phi_pinv_mul_transpose_eq`, `phi_pinv_mul_transpose_transpose_eq`,
  `transpose_eq_inv_transpose_mul_diagonal_mul_transpose`, `schmid_dmd_modes_eq`,
  `edmd_dmd_pipeline_fin_two_witness`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_15837

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix

/-! ### 1. Data-driven Koopman compression (Section 3.1) -/

section KoopmanAndPsiMatrix

variable {ι κ α β 𝕜 : Type*}

/-- Discrete-time Koopman composition operator $(\mathbb{U} f)(x) = f(F(x))$ induced by a
state-space map $F : \alpha \to \alpha$. -/
def koopmanOp (F : α → α) (f : α → β) : α → β := f ∘ F

theorem koopmanOp_def (F : α → α) (f : α → β) : koopmanOp F f = f ∘ F := rfl

@[simp, grind =]
theorem koopmanOp_apply (F : α → α) (f : α → β) (pt : α) : koopmanOp F f pt = f (F pt) := rfl

@[simp, grind =]
theorem koopmanOp_id (f : α → β) : koopmanOp id f = f := rfl

/-- Contravariant composition law $\mathbb{U}_{G \circ F} f = \mathbb{U}_F (\mathbb{U}_G f)$. -/
theorem koopmanOp_comp (F G : α → α) (f : α → β) :
    koopmanOp (G ∘ F) f = koopmanOp F (koopmanOp G f) := rfl

/-- Iterating the discrete-time Koopman operator $k$ times composes observables with $F^{[k]}$. -/
@[simp, grind =]
theorem koopmanOp_iterate_apply (F : α → α) (k : ℕ) (f : α → β) (pt : α) :
    ((koopmanOp F)^[k] f) pt = f (F^[k] pt) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, koopmanOp_apply, Function.iterate_succ_apply']

/-- Snapshot dictionary evaluation matrix $\Psi(\mathrm{pts})_{j, k} = \psi_k(\mathrm{pts}_j)$
tabulating observables $\psi : \kappa \to \alpha \to \mathbb{k}$ at sample points
$\mathrm{pts} : \iota \to \alpha$. -/
def psiMatrix (ψ : κ → α → 𝕜) (pts : ι → α) : Matrix ι κ 𝕜 :=
  Matrix.of fun j k ↦ ψ k (pts j)

theorem psiMatrix_def (ψ : κ → α → 𝕜) (pts : ι → α) :
    psiMatrix ψ pts = Matrix.of fun j k ↦ ψ k (pts j) := rfl

@[simp, grind =]
theorem psiMatrix_apply (ψ : κ → α → 𝕜) (pts : ι → α) (j : ι) (k : κ) :
    psiMatrix ψ pts j k = ψ k (pts j) := rfl

/-- Evaluating $\psi_i \circ F$ at snapshot $x_j$ yields the $(j, i)$ entry of
$\Psi_y = \mathrm{psiMatrix}\,\psi\,(F \circ x)$. -/
theorem comp_psi_apply_eq_psiMatrix_comp (F : α → α) (ψ : κ → α → 𝕜) (x : ι → α)
    (j : ι) (i : κ) : (ψ i ∘ F) (x j) = psiMatrix ψ (F ∘ x) j i := rfl

/-- Evaluating $(\mathbb{U}_F \psi_i)(x_j)$ yields the $(j, i)$ entry of
$\Psi_y = \mathrm{psiMatrix}\,\psi\,(F \circ x)$. -/
theorem koopmanOp_psi_apply_eq_psiMatrix_comp (F : α → α) (ψ : κ → α → 𝕜) (x : ι → α)
    (j : ι) (i : κ) : koopmanOp F (ψ i) (x j) = psiMatrix ψ (F ∘ x) j i := rfl

/-- Tabulating $\psi$ along mapped snapshots $F \circ x$ agrees with tabulating the Koopman-pushed
dictionary $k \mapsto \mathbb{U}_F \psi_k$ along $x$. -/
theorem psiMatrix_comp_eq_koopmanOp (F : α → α) (ψ : κ → α → 𝕜) (x : ι → α) :
    psiMatrix ψ (F ∘ x) = psiMatrix (fun k ↦ koopmanOp F (ψ k)) x := rfl

/-- Matrix-vector multiplication by `psiMatrix ψ pts` evaluates linear combinations of the
dictionary functions at each sample point. -/
theorem psiMatrix_mulVec_apply [Fintype κ] [NonUnitalNonAssocSemiring 𝕜]
    (ψ : κ → α → 𝕜) (pts : ι → α) (u : κ → 𝕜) (j : ι) :
    (psiMatrix ψ pts *ᵥ u) j = dotProduct (fun k ↦ ψ k (pts j)) u := rfl

/-- The Koopman operator distributes across finite `dotProduct` linear combinations of dictionary
functions. -/
theorem koopmanOp_dotProduct [Fintype κ] [NonUnitalNonAssocSemiring 𝕜]
    (F : α → α) (ψ : κ → α → 𝕜) (z : κ → 𝕜) (pt : α) :
    koopmanOp F (fun q ↦ dotProduct (fun k ↦ ψ k q) z) pt =
      dotProduct (fun k ↦ koopmanOp F (ψ k) pt) z := rfl

end KoopmanAndPsiMatrix

section EDMDCompression

variable {ι κ ν α 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]

/-- Data-driven EDMD compression matrix $U_N = \Psi_x^\dagger \Psi_y$ representing the compressed
Koopman operator in the dictionary basis via the Moore–Penrose pseudoinverse. -/
noncomputable def edmdCompression (Ψ_x Ψ_y : Matrix ι κ 𝕜) : Matrix κ κ 𝕜 :=
  Ψ_x.pinv * Ψ_y

theorem edmdCompression_def (Ψ_x Ψ_y : Matrix ι κ 𝕜) :
    edmdCompression Ψ_x Ψ_y = Ψ_x.pinv * Ψ_y := rfl

@[simp, grind =]
theorem edmdCompression_zero_left (Ψ_y : Matrix ι κ 𝕜) :
    edmdCompression (0 : Matrix ι κ 𝕜) Ψ_y = 0 := by
  rw [edmdCompression_def, pinv_zero, Matrix.zero_mul]

@[simp, grind =]
theorem edmdCompression_zero_right (Ψ_x : Matrix ι κ 𝕜) :
    edmdCompression Ψ_x (0 : Matrix ι κ 𝕜) = 0 := by
  rw [edmdCompression_def, Matrix.mul_zero]

/-- The $i$-th column of $U_N = \Psi_x^\dagger \Psi_y$ equals $\Psi_x^\dagger$ applied to the $i$-th
column of $\Psi_y$. -/
theorem edmdCompression_col (Ψ_x Ψ_y : Matrix ι κ 𝕜) (i : κ) :
    (edmdCompression Ψ_x Ψ_y).col i = Ψ_x.pinv *ᵥ Ψ_y.col i := by
  ext j
  simp [edmdCompression_def, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Pointwise residual functions $\rho_i(\mathrm{pt}) = \psi_i(F(\mathrm{pt})) -
\sum_{j} (U_N)_{j, i} \psi_j(\mathrm{pt})$ measuring lack of Koopman invariance of the dictionary
subspace. -/
noncomputable def edmdResidual (F : α → α) (ψ : κ → α → 𝕜) (Ψ_x Ψ_y : Matrix ι κ 𝕜)
    (pt : α) : κ → 𝕜 :=
  fun i ↦ ψ i (F pt) - ∑ j : κ, edmdCompression Ψ_x Ψ_y j i * ψ j pt

theorem edmdResidual_def (F : α → α) (ψ : κ → α → 𝕜) (Ψ_x Ψ_y : Matrix ι κ 𝕜) (pt : α) :
    edmdResidual F ψ Ψ_x Ψ_y pt =
      fun i ↦ ψ i (F pt) - ∑ j : κ, edmdCompression Ψ_x Ψ_y j i * ψ j pt := rfl

@[simp, grind =]
theorem edmdResidual_apply (F : α → α) (ψ : κ → α → 𝕜) (Ψ_x Ψ_y : Matrix ι κ 𝕜)
    (pt : α) (i : κ) :
    edmdResidual F ψ Ψ_x Ψ_y pt i =
      ψ i (F pt) - ∑ j : κ, edmdCompression Ψ_x Ψ_y j i * ψ j pt := rfl

/-- Basis-function Koopman decomposition
$\mathbb{U}_F \psi_i = \sum_j (U_N)_{j, i} \psi_j + \rho_i$. -/
theorem koopmanOp_psi_eq_sum_edmdCompression_add_edmdResidual (F : α → α) (ψ : κ → α → 𝕜)
    (Ψ_x Ψ_y : Matrix ι κ 𝕜) (pt : α) (i : κ) :
    koopmanOp F (ψ i) pt =
      (∑ j : κ, edmdCompression Ψ_x Ψ_y j i * ψ j pt) + edmdResidual F ψ Ψ_x Ψ_y pt i := by
  rw [edmdResidual_apply, koopmanOp_apply, add_sub_cancel]

/-- **Exact Koopman action identity on the dictionary span**: for every coefficient vector
$z : \kappa \to \mathbb{k}$ and state $\mathrm{pt} : \alpha$,
$\mathbb{U}_F (\psi(\cdot)^T z)(\mathrm{pt}) = \psi(\mathrm{pt})^T (U_N z) +
\rho(\mathrm{pt})^T z$. -/
theorem koopmanOp_dotProduct_eq_edmdCompression_add_residual (F : α → α) (ψ : κ → α → 𝕜)
    (Ψ_x Ψ_y : Matrix ι κ 𝕜) (z : κ → 𝕜) (pt : α) :
    koopmanOp F (fun q ↦ dotProduct (fun k ↦ ψ k q) z) pt =
      dotProduct (fun k ↦ ψ k pt) (edmdCompression Ψ_x Ψ_y *ᵥ z) +
        dotProduct (edmdResidual F ψ Ψ_x Ψ_y pt) z := by
  simp only [koopmanOp_apply, dotProduct, Matrix.mulVec, edmdResidual_apply, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  have hswap : (∑ x : κ, ∑ i : κ, ψ x pt * (edmdCompression Ψ_x Ψ_y x i * z i)) =
      ∑ i : κ, ∑ x : κ, edmdCompression Ψ_x Ψ_y x i * ψ x pt * z i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hswap, add_sub_cancel]

/-- Matrix-column form of the Koopman action identity for any coefficient matrix
$Z : \mathrm{Matrix}\,\kappa\,\nu\,\mathbb{k}$:
$\mathbb{U}_F (\psi(\cdot)^T Z)(\mathrm{pt}) = \psi(\mathrm{pt})^T (U_N Z) +
\rho(\mathrm{pt})^T Z$. -/
theorem koopmanOp_vecMul_eq_edmdCompression_add_residual (F : α → α) (ψ : κ → α → 𝕜)
    (Ψ_x Ψ_y : Matrix ι κ 𝕜) (Z : Matrix κ ν 𝕜) (pt : α) (j : ν) :
    koopmanOp F (fun q ↦ vecMul (fun k ↦ ψ k q) Z j) pt =
      vecMul (fun k ↦ ψ k pt) (edmdCompression Ψ_x Ψ_y * Z) j +
        vecMul (edmdResidual F ψ Ψ_x Ψ_y pt) Z j := by
  have hcol : (fun k ↦ (edmdCompression Ψ_x Ψ_y * Z) k j) = edmdCompression Ψ_x Ψ_y *ᵥ Z.col j := by
    ext k; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  change koopmanOp F (fun q ↦ dotProduct (fun k ↦ ψ k q) (Z.col j)) pt =
    dotProduct (fun k ↦ ψ k pt) (fun k ↦ (edmdCompression Ψ_x Ψ_y * Z) k j) +
      dotProduct (edmdResidual F ψ Ψ_x Ψ_y pt) (Z.col j)
  rw [hcol]
  exact koopmanOp_dotProduct_eq_edmdCompression_add_residual F ψ Ψ_x Ψ_y (Z.col j) pt

end EDMDCompression

section EDMDLeastSquares

variable {ι κ α 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Empirical mean-square residual identity rewriting the discrete Dirac-measure residual sum on
`Fin m` as a scaled squared Euclidean norm on `EuclideanSpace 𝕜 (Fin m)`. -/
theorem empirical_residual_eq_norm_toEuclideanLin_sq {m : ℕ} (Ψ_x Ψ_y : Matrix (Fin m) κ 𝕜)
    (i : κ) (u : κ → 𝕜) :
    (1 / (m : ℝ)) * ∑ j : Fin m, ‖(Ψ_x *ᵥ u) j - Ψ_y j i‖ ^ 2 =
      (1 / (m : ℝ)) *
        ‖Ψ_x.toEuclideanLin (WithLp.toLp 2 u) - WithLp.toLp 2 (fun j ↦ Ψ_y j i)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

/-- Empirical least-squares residual of a candidate coefficient vector $u$ for $\mathbb{U}_F \psi_i$
expressed directly in terms of `psiMatrix ψ x` and `psiMatrix ψ (F ∘ x)`. -/
theorem empirical_koopman_residual_eq_norm_toEuclideanLin_sq {m : ℕ} (F : α → α)
    (ψ : κ → α → 𝕜) (x : Fin m → α) (i : κ) (u : κ → 𝕜) :
    (1 / (m : ℝ)) * ∑ j : Fin m, ‖(∑ k : κ, u k * ψ k (x j)) - koopmanOp F (ψ i) (x j)‖ ^ 2 =
      (1 / (m : ℝ)) *
        ‖(psiMatrix ψ x).toEuclideanLin (WithLp.toLp 2 u) -
          WithLp.toLp 2 (fun j ↦ psiMatrix ψ (F ∘ x) j i)‖ ^ 2 := by
  rw [← empirical_residual_eq_norm_toEuclideanLin_sq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum : (∑ k : κ, u k * ψ k (x j)) = (psiMatrix ψ x *ᵥ u) j := by
    simp only [psiMatrix_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm (u k) (ψ k (x j))
  rw [hsum, koopmanOp_psi_apply_eq_psiMatrix_comp]

/-- For $m > 0$ snapshots, minimizing the empirical mean-square residual
$\frac{1}{m} \sum_{j=1}^m \|(\Psi_x u)_j - (\Psi_y)_{j, i}\|^2$ is equivalent to solving the
Euclidean least-squares problem `Ψ_x.IsLeastSquaresSol`. -/
theorem empirical_residual_le_iff_isLeastSquaresSol {m : ℕ} (hm : 0 < m)
    (Ψ_x Ψ_y : Matrix (Fin m) κ 𝕜) (i : κ) (u : κ → 𝕜) :
    (∀ v : κ → 𝕜,
      (1 / (m : ℝ)) * ∑ j : Fin m, ‖(Ψ_x *ᵥ u) j - Ψ_y j i‖ ^ 2 ≤
        (1 / (m : ℝ)) * ∑ j : Fin m, ‖(Ψ_x *ᵥ v) j - Ψ_y j i‖ ^ 2) ↔
      Ψ_x.IsLeastSquaresSol (WithLp.toLp 2 (fun j ↦ Ψ_y j i)) (WithLp.toLp 2 u) := by
  have hm_pos : (0 : ℝ) < 1 / (m : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hm)
  rw [Matrix.isLeastSquaresSol_iff]
  refine ⟨fun h y ↦ ?_, fun h v ↦ ?_⟩
  · have hspec := h y.ofLp
    rw [empirical_residual_eq_norm_toEuclideanLin_sq,
      empirical_residual_eq_norm_toEuclideanLin_sq, WithLp.toLp_ofLp,
      mul_le_mul_iff_right₀ hm_pos] at hspec
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hspec
  · rw [empirical_residual_eq_norm_toEuclideanLin_sq,
      empirical_residual_eq_norm_toEuclideanLin_sq, mul_le_mul_iff_right₀ hm_pos]
    exact pow_le_pow_left₀ (norm_nonneg _) (h (WithLp.toLp 2 v)) 2

/-- Every column of `edmdCompression Ψ_x Ψ_y` is a Euclidean least-squares minimizer for the
corresponding column of `Ψ_y`. -/
theorem isLeastSquaresSol_edmdCompression_col (Ψ_x Ψ_y : Matrix ι κ 𝕜) (i : κ) :
    Ψ_x.IsLeastSquaresSol (WithLp.toLp 2 (Ψ_y.col i))
      (WithLp.toLp 2 ((edmdCompression Ψ_x Ψ_y).col i)) := by
  classical
  rw [edmdCompression_col]
  exact Matrix.isLeastSquaresSol_pinv Ψ_x (WithLp.toLp 2 (Ψ_y.col i))

/-- **Minimal-norm least-squares characterization of $U_N = \Psi_x^\dagger \Psi_y$**: for each
column index $i : \kappa$, the $i$-th column of `edmdCompression Ψ_x Ψ_y` is the unique Euclidean
least-squares minimizer of minimal Euclidean norm for `(Ψ_x, Ψ_y.col i)`. -/
theorem existsUnique_isLeastSquaresSol_edmdCompression_col (Ψ_x Ψ_y : Matrix ι κ 𝕜) (i : κ) :
    (Ψ_x.IsLeastSquaresSol (WithLp.toLp 2 (Ψ_y.col i))
        (WithLp.toLp 2 ((edmdCompression Ψ_x Ψ_y).col i)) ∧
      ∀ y : EuclideanSpace 𝕜 κ,
        Ψ_x.IsLeastSquaresSol (WithLp.toLp 2 (Ψ_y.col i)) y →
          ‖WithLp.toLp 2 ((edmdCompression Ψ_x Ψ_y).col i)‖ ≤ ‖y‖) ∧
    ∀ x : EuclideanSpace 𝕜 κ,
      (Ψ_x.IsLeastSquaresSol (WithLp.toLp 2 (Ψ_y.col i)) x ∧
        ∀ y : EuclideanSpace 𝕜 κ,
          Ψ_x.IsLeastSquaresSol (WithLp.toLp 2 (Ψ_y.col i)) y → ‖x‖ ≤ ‖y‖) →
        x = WithLp.toLp 2 ((edmdCompression Ψ_x Ψ_y).col i) := by
  classical
  have huniq := Matrix.existsUnique_isLeastSquaresSol_norm_eq Ψ_x (WithLp.toLp 2 (Ψ_y.col i))
  have hcol : WithLp.toLp 2 ((edmdCompression Ψ_x Ψ_y).col i) =
      Ψ_x.pinv.toEuclideanLin (WithLp.toLp 2 (Ψ_y.col i)) := by
    rw [edmdCompression_col]; rfl
  rw [hcol]
  refine ⟨⟨Matrix.isLeastSquaresSol_pinv _ _, fun _ hy ↦ Matrix.norm_pinv_toEuclideanLin_le hy⟩,
    fun x hx ↦ ?_⟩
  rcases huniq with ⟨w, _, hw_uniq⟩
  exact (hw_uniq x hx).trans (hw_uniq _ ⟨Matrix.isLeastSquaresSol_pinv _ _,
    fun _ hy ↦ Matrix.norm_pinv_toEuclideanLin_le hy⟩).symm

/-- Empirical $L^2(\delta_m)$ orthogonality of the EDMD residual: at the training snapshots $x$,
the tabulated residual vector $(\rho_i(x_j))_{j \in \iota}$ is orthogonal in `EuclideanSpace 𝕜 ι`
to the range of `(psiMatrix ψ x).toEuclideanLin`. -/
theorem inner_toEuclideanLin_edmdResidual_eq_zero (F : α → α) (ψ : κ → α → 𝕜) (x : ι → α)
    (z : EuclideanSpace 𝕜 κ) (i : κ) :
    ⟪(psiMatrix ψ x).toEuclideanLin z,
      WithLp.toLp 2 (fun j ↦
        edmdResidual F ψ (psiMatrix ψ x) (psiMatrix ψ (F ∘ x)) (x j) i)⟫_𝕜 = 0 := by
  classical
  let Ψ_x := psiMatrix ψ x
  let Ψ_y := psiMatrix ψ (F ∘ x)
  have hres : WithLp.toLp 2 (fun j ↦ edmdResidual F ψ Ψ_x Ψ_y (x j) i) =
      (1 - Ψ_x * Ψ_x.pinv).toEuclideanLin (WithLp.toLp 2 (Ψ_y.col i)) := by
    ext j
    simp only [edmdResidual_apply, toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.col_apply, psiMatrix_apply, Function.comp_apply, Ψ_x, Ψ_y, Pi.sub_apply,
      WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
    congr 1
    calc (∑ k : κ, edmdCompression (psiMatrix ψ x) (psiMatrix ψ (F ∘ x)) k i * ψ k (x j))
        = ∑ k : κ, ψ k (x j) * (Ψ_x.pinv *ᵥ Ψ_y.col i) k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Matrix.col_apply (edmdCompression Ψ_x Ψ_y) i k, edmdCompression_col]
            exact mul_comm _ _
      _ = ((Ψ_x * Ψ_x.pinv) *ᵥ Ψ_y.col i) j := by
            rw [← Matrix.mulVec_mulVec]; rfl
  have hA : Ψ_xᴴ * (1 - Ψ_x * Ψ_x.pinv) = 0 := by
    calc Ψ_xᴴ * (1 - Ψ_x * Ψ_x.pinv)
        = Ψ_xᴴ - Ψ_xᴴ * (Ψ_x * Ψ_x.pinv) := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = Ψ_xᴴ - Ψ_xᴴ * (Ψ_x * Ψ_x.pinv)ᴴ := by rw [(isHermitian_mul_pinv Ψ_x).eq]
      _ = Ψ_xᴴ - (Ψ_x * Ψ_x.pinv * Ψ_x)ᴴ := by rw [← conjTranspose_mul]
      _ = 0 := by rw [mul_pinv_mul_self, sub_self]
  rw [hres, ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hA, map_zero,
    LinearMap.zero_apply, inner_zero_right]

end EDMDLeastSquares

/-- For $m > 0$ snapshots, the $i$-th column of `edmdCompression Ψ_x Ψ_y` is the unique
minimal-norm minimizer of the empirical residual
$\frac{1}{m} \sum_{j=1}^m \|(\Psi_x u)_j - (\Psi_y)_{j, i}\|^2$. -/
theorem existsUnique_empirical_residual_min_norm {m : ℕ} {κ 𝕜 : Type*} [RCLike 𝕜] [Fintype κ]
    (hm : 0 < m) (Ψ_x Ψ_y : Matrix (Fin m) κ 𝕜) (i : κ) :
    ∃! u : EuclideanSpace 𝕜 κ,
      (∀ v : κ → 𝕜,
        (1 / (m : ℝ)) * ∑ j : Fin m, ‖(Ψ_x *ᵥ u.ofLp) j - Ψ_y j i‖ ^ 2 ≤
          (1 / (m : ℝ)) * ∑ j : Fin m, ‖(Ψ_x *ᵥ v) j - Ψ_y j i‖ ^ 2) ∧
      (∀ w : EuclideanSpace 𝕜 κ,
        (∀ v : κ → 𝕜,
          (1 / (m : ℝ)) * ∑ j : Fin m, ‖(Ψ_x *ᵥ w.ofLp) j - Ψ_y j i‖ ^ 2 ≤
            (1 / (m : ℝ)) * ∑ j : Fin m, ‖(Ψ_x *ᵥ v) j - Ψ_y j i‖ ^ 2) → ‖u‖ ≤ ‖w‖) ∧
      u = WithLp.toLp 2 ((edmdCompression Ψ_x Ψ_y).col i) := by
  classical
  refine ⟨WithLp.toLp 2 ((edmdCompression Ψ_x Ψ_y).col i), ?_, fun _ hu ↦ hu.2.2⟩
  have hcol := existsUnique_isLeastSquaresSol_edmdCompression_col Ψ_x Ψ_y i
  refine ⟨(empirical_residual_le_iff_isLeastSquaresSol hm Ψ_x Ψ_y i _).mpr hcol.1.1, ?_, rfl⟩
  intro w hw
  have hw' : Ψ_x.IsLeastSquaresSol (WithLp.toLp 2 (Ψ_y.col i)) w := by
    have hmp := (empirical_residual_le_iff_isLeastSquaresSol hm Ψ_x Ψ_y i w.ofLp).mp hw
    rwa [WithLp.toLp_ofLp] at hmp
  exact hcol.1.2 w hw'

/-! ### 2. Nullspace ambiguity, economy SVD, and Rayleigh quotient (Section 3.3) -/

section NullspaceAndRayleighQuotient

variable {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]

/-- Applying $\Psi_x$ on the left to $U_N = \Psi_x^\dagger \Psi_y$ yields the orthogonal range
projection $(\Psi_x \Psi_x^\dagger) \Psi_y$. -/
theorem mul_edmdCompression_eq_rangeProj (Ψ_x Ψ_y : Matrix ι κ 𝕜) :
    Ψ_x * edmdCompression Ψ_x Ψ_y = (Ψ_x * Ψ_x.pinv) * Ψ_y := by
  rw [edmdCompression_def, Matrix.mul_assoc]

/-- **Nullspace ambiguity of the EDMD compression**: if $\Psi_x E = 0$, then $U_N + E$ has the same
action under $\Psi_x$ as $U_N$, equal to $(\Psi_x \Psi_x^\dagger) \Psi_y$. -/
theorem mul_edmdCompression_add_of_mul_eq_zero (Ψ_x Ψ_y : Matrix ι κ 𝕜) {E : Matrix κ κ 𝕜}
    (hE : Ψ_x * E = 0) :
    Ψ_x * (edmdCompression Ψ_x Ψ_y + E) = Ψ_x * edmdCompression Ψ_x Ψ_y ∧
      Ψ_x * (edmdCompression Ψ_x Ψ_y + E) = (Ψ_x * Ψ_x.pinv) * Ψ_y := by
  have h1 : Ψ_x * (edmdCompression Ψ_x Ψ_y + E) = Ψ_x * edmdCompression Ψ_x Ψ_y := by
    rw [Matrix.mul_add, hE, add_zero]
  exact ⟨h1, h1.trans (mul_edmdCompression_eq_rangeProj Ψ_x Ψ_y)⟩

/-- Every column of $U_N + E$ with $\Psi_x E = 0$ remains a Euclidean least-squares solution for the
corresponding column of $\Psi_y$. -/
theorem isLeastSquaresSol_edmdCompression_add_col_of_mul_eq_zero [DecidableEq κ]
    (Ψ_x Ψ_y : Matrix ι κ 𝕜) {E : Matrix κ κ 𝕜} (hE : Ψ_x * E = 0) (i : κ) :
    Ψ_x.IsLeastSquaresSol (WithLp.toLp 2 (Ψ_y.col i))
      (WithLp.toLp 2 ((edmdCompression Ψ_x Ψ_y + E).col i)) := by
  classical
  rw [Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq]
  ext j
  have hmat := (mul_edmdCompression_add_of_mul_eq_zero Ψ_x Ψ_y hE).2
  simpa only [toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.mul_apply] using
    congrArg (fun M ↦ M j i) hmat

/-- **Rayleigh-quotient removal of nullspace ambiguity**: for any perturbation $E$ satisfying
$\Psi_x E = 0$, $(\Psi_x^\dagger)^\dagger (U_N + E) \Psi_x^\dagger =
(\Psi_x \Psi_x^\dagger) \Psi_y \Psi_x^\dagger$. -/
theorem pinv_pinv_mul_edmdCompression_add_mul_pinv (Ψ_x Ψ_y : Matrix ι κ 𝕜) {E : Matrix κ κ 𝕜}
    (hE : Ψ_x * E = 0) :
    (Ψ_x.pinv).pinv * (edmdCompression Ψ_x Ψ_y + E) * Ψ_x.pinv =
      (Ψ_x * Ψ_x.pinv) * Ψ_y * Ψ_x.pinv := by
  rw [Matrix.pinv_pinv, (mul_edmdCompression_add_of_mul_eq_zero Ψ_x Ψ_y hE).2]

/-- Economy-SVD Rayleigh quotient $\widehat{U} = V^* U_N V \in \mathrm{Matrix}\,(\mathrm{Fin}\,r)\,
(\mathrm{Fin}\,r)\,\mathbb{k}$ associated with an economy SVD $D$ and shifted data matrix
$\Psi_y$. -/
noncomputable def edmdRayleighQuotient {r : ℕ} (D : Matrix.EconomySVD ι κ r 𝕜)
    (Ψ_y : Matrix ι κ 𝕜) : Matrix (Fin r) (Fin r) 𝕜 :=
  D.Vᴴ * edmdCompression D.eval Ψ_y * D.V

theorem edmdRayleighQuotient_def {r : ℕ} (D : Matrix.EconomySVD ι κ r 𝕜)
    (Ψ_y : Matrix ι κ 𝕜) :
    edmdRayleighQuotient D Ψ_y = D.Vᴴ * edmdCompression D.eval Ψ_y * D.V := rfl

/-- When $D$ is an economy SVD of $\Psi_x$, `edmdRayleighQuotient D Ψ_y` equals
$V^* (\mathrm{edmdCompression}\,\Psi_x\,\Psi_y) V$. -/
theorem edmdRayleighQuotient_eq_of_isEconomySVD {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) (Ψ_y : Matrix ι κ 𝕜) :
    edmdRayleighQuotient D Ψ_y = D.Vᴴ * edmdCompression Ψ_x Ψ_y * D.V := by
  rw [edmdRayleighQuotient_def, hD.2.2.2]

private lemma inv_sigma_mul_sigma {r : ℕ} (σ : Fin r → ℝ) (hσ : ∀ i, 0 < σ i) :
    Matrix.diagonal (fun i ↦ ((σ i : 𝕜))⁻¹) * Matrix.diagonal (fun i ↦ (σ i : 𝕜)) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
  exact inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr (hσ i).ne')

private lemma sigma_mul_inv_sigma {r : ℕ} (σ : Fin r → ℝ) (hσ : ∀ i, 0 < σ i) :
    Matrix.diagonal (fun i ↦ (σ i : 𝕜)) * Matrix.diagonal (fun i ↦ ((σ i : 𝕜))⁻¹) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
  exact mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr (hσ i).ne')

/-- **Factored Rayleigh quotient formula**: if $D$ is an economy SVD of $\Psi_x$, then
$V^* U_N V = \Sigma^{-1} W^* \Psi_y V$. -/
theorem conjTranspose_V_mul_edmdCompression_mul_V_eq_inv_sigma {r : ℕ}
    {D : Matrix.EconomySVD ι κ r 𝕜} {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x)
    (Ψ_y : Matrix ι κ 𝕜) :
    D.Vᴴ * edmdCompression Ψ_x Ψ_y * D.V =
      Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) * D.Wᴴ * Ψ_y * D.V := by
  rw [edmdCompression_def, hD.pinv_eq]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D.Vᴴ D.V, hD.2.1, Matrix.one_mul]

/-- `edmdRayleighQuotient` form of $V^* U_N V = \Sigma^{-1} W^* \Psi_y V$. -/
theorem edmdRayleighQuotient_eq_inv_sigma_mul {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) (Ψ_y : Matrix ι κ 𝕜) :
    edmdRayleighQuotient D Ψ_y =
      Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) * D.Wᴴ * Ψ_y * D.V := by
  rw [edmdRayleighQuotient_eq_of_isEconomySVD hD,
    conjTranspose_V_mul_edmdCompression_mul_V_eq_inv_sigma hD]

/-- **Exact invariant-subspace intertwining**: if $D$ is an economy SVD of $\Psi_x$, then
$U_N V = V (V^* U_N V)$ holds with zero truncation residual for every $\Psi_y$. -/
theorem edmdCompression_mul_V {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜} {Ψ_x : Matrix ι κ 𝕜}
    (hD : D.IsEconomySVD Ψ_x) (Ψ_y : Matrix ι κ 𝕜) :
    edmdCompression Ψ_x Ψ_y * D.V = D.V * (D.Vᴴ * edmdCompression Ψ_x Ψ_y * D.V) := by
  rw [conjTranspose_V_mul_edmdCompression_mul_V_eq_inv_sigma hD, edmdCompression_def, hD.pinv_eq]
  simp only [Matrix.mul_assoc]

/-- Intertwining identity $U_N V = V \widehat{U}$ stated directly in terms of
`edmdRayleighQuotient D Ψ_y`. -/
theorem edmdCompression_mul_V_eq_mul_edmdRayleighQuotient {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) (Ψ_y : Matrix ι κ 𝕜) :
    edmdCompression Ψ_x Ψ_y * D.V = D.V * edmdRayleighQuotient D Ψ_y := by
  rw [edmdRayleighQuotient_eq_of_isEconomySVD hD, ← edmdCompression_mul_V hD]

/-- Right singular vector extraction $V = \Psi_x^* W \Sigma^{-1}$ for an economy SVD $D$ of
$\Psi_x$. -/
theorem rightFactor_V_eq {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜} {Ψ_x : Matrix ι κ 𝕜}
    (hD : D.IsEconomySVD Ψ_x) :
    D.V = Ψ_xᴴ * D.W * Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) :=
  hD.rightFactor_eq.symm

/-- **Kernel-ready Rayleigh quotient formula**: if $D$ is an economy SVD of $\Psi_x$,
then $V^* U_N V = \Sigma^{-1} W^* (\Psi_y \Psi_x^*) W \Sigma^{-1}$, eliminating explicit dependence
on the ambient dictionary dimension $\kappa$. -/
theorem conjTranspose_V_mul_edmdCompression_mul_V_eq_kernel {r : ℕ}
    {D : Matrix.EconomySVD ι κ r 𝕜} {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x)
    (Ψ_y : Matrix ι κ 𝕜) :
    D.Vᴴ * edmdCompression Ψ_x Ψ_y * D.V =
      Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) * D.Wᴴ * (Ψ_y * Ψ_xᴴ) * D.W *
        Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) := by
  calc D.Vᴴ * edmdCompression Ψ_x Ψ_y * D.V
      = Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) * D.Wᴴ * Ψ_y * D.V :=
          conjTranspose_V_mul_edmdCompression_mul_V_eq_inv_sigma hD Ψ_y
    _ = Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) * D.Wᴴ * Ψ_y *
          (Ψ_xᴴ * D.W * Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹)) := by
          rw [← rightFactor_V_eq hD]
    _ = Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) * D.Wᴴ * (Ψ_y * Ψ_xᴴ) * D.W *
          Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) := by simp only [Matrix.mul_assoc]

/-- `edmdRayleighQuotient` form of the kernel-ready Rayleigh quotient formula. -/
theorem edmdRayleighQuotient_eq_kernel {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) (Ψ_y : Matrix ι κ 𝕜) :
    edmdRayleighQuotient D Ψ_y =
      Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) * D.Wᴴ * (Ψ_y * Ψ_xᴴ) * D.W *
        Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) := by
  rw [edmdRayleighQuotient_eq_of_isEconomySVD hD,
    conjTranspose_V_mul_edmdCompression_mul_V_eq_kernel hD]

end NullspaceAndRayleighQuotient

/-! ### 3. The kernel trick, condition-number squaring, and DMD connection (Section 3.4) -/

section KernelTrickAndConditioning

/-- Snapshot cross-product Gram matrix $C_{xx} = \Psi_x \Psi_x^*$. -/
def edmdGramXX {ι κ 𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] [Fintype κ]
    (Ψ_x : Matrix ι κ 𝕜) : Matrix ι ι 𝕜 := Ψ_x * Ψ_xᴴ

theorem edmdGramXX_def {ι κ 𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] [Fintype κ]
    (Ψ_x : Matrix ι κ 𝕜) : edmdGramXX Ψ_x = Ψ_x * Ψ_xᴴ := rfl

@[simp, grind =]
theorem edmdGramXX_apply {ι κ 𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] [Fintype κ]
    (Ψ_x : Matrix ι κ 𝕜) (i j : ι) :
    edmdGramXX Ψ_x i j = ∑ k : κ, Ψ_x i k * star (Ψ_x j k) := by
  simp [edmdGramXX_def, Matrix.mul_apply]

/-- Shifted snapshot cross-product matrix $C_{yx} = \Psi_y \Psi_x^*$. -/
def edmdGramYX {ι₁ ι₂ κ 𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] [Fintype κ]
    (Ψ_y : Matrix ι₁ κ 𝕜) (Ψ_x : Matrix ι₂ κ 𝕜) : Matrix ι₁ ι₂ 𝕜 := Ψ_y * Ψ_xᴴ

theorem edmdGramYX_def {ι₁ ι₂ κ 𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] [Fintype κ]
    (Ψ_y : Matrix ι₁ κ 𝕜) (Ψ_x : Matrix ι₂ κ 𝕜) : edmdGramYX Ψ_y Ψ_x = Ψ_y * Ψ_xᴴ := rfl

@[simp, grind =]
theorem edmdGramYX_apply {ι₁ ι₂ κ 𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] [Fintype κ]
    (Ψ_y : Matrix ι₁ κ 𝕜) (Ψ_x : Matrix ι₂ κ 𝕜) (i : ι₁) (j : ι₂) :
    edmdGramYX Ψ_y Ψ_x i j = ∑ k : κ, Ψ_y i k * star (Ψ_x j k) := by
  simp [edmdGramYX_def, Matrix.mul_apply]

@[simp, grind =]
theorem edmdGramYX_self {ι κ 𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] [Fintype κ]
    (Ψ_x : Matrix ι κ 𝕜) : edmdGramYX Ψ_x Ψ_x = edmdGramXX Ψ_x := rfl

/-- Feature-space sesquilinear kernel $\mathbf{f}(x, y) = \sum_{k} \psi_k(x) \overline{\psi_k(y)}$
matching the paper's first-argument-linear inner product $\langle \psi(x), \psi(y) \rangle$. -/
def featureKernel {κ α 𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] [Fintype κ]
    (ψ : κ → α → 𝕜) (pt₁ pt₂ : α) : 𝕜 := ∑ k : κ, ψ k pt₁ * star (ψ k pt₂)

theorem featureKernel_def {κ α 𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] [Fintype κ]
    (ψ : κ → α → 𝕜) :
    featureKernel ψ = fun pt₁ pt₂ ↦ ∑ k : κ, ψ k pt₁ * star (ψ k pt₂) := rfl

@[simp, grind =]
theorem featureKernel_apply {κ α 𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] [Fintype κ]
    (ψ : κ → α → 𝕜) (pt₁ pt₂ : α) :
    featureKernel ψ pt₁ pt₂ = ∑ k : κ, ψ k pt₁ * star (ψ k pt₂) := rfl

/-- Over `[RCLike 𝕜]`, `featureKernel ψ pt₁ pt₂` equals the `EuclideanSpace 𝕜 κ` inner product
$\langle \psi(\mathrm{pt}_2), \psi(\mathrm{pt}_1) \rangle_{\mathbb{k}}$ (since Mathlib's inner
product is conjugate-linear in its first argument). -/
theorem featureKernel_eq_inner_euclideanSpace {κ α 𝕜 : Type*} [RCLike 𝕜] [Fintype κ]
    (ψ : κ → α → 𝕜) (pt₁ pt₂ : α) :
    featureKernel ψ pt₁ pt₂ =
      ⟪WithLp.toLp 2 (fun k ↦ ψ k pt₂), WithLp.toLp 2 (fun k ↦ ψ k pt₁)⟫_𝕜 := by
  simp only [featureKernel_apply, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def]

/-- The snapshot Gram matrix $C_{xx} = \Psi_x \Psi_x^*$ is Hermitian. -/
theorem isHermitian_edmdGramXX {ι κ 𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] [Fintype κ]
    (Ψ_x : Matrix ι κ 𝕜) : (edmdGramXX Ψ_x).IsHermitian :=
  Matrix.isHermitian_mul_conjTranspose_self Ψ_x

/-- Over `[RCLike 𝕜]`, the snapshot Gram matrix $C_{xx} = \Psi_x \Psi_x^*$ is positive
semidefinite. -/
theorem posSemidef_edmdGramXX {ι κ 𝕜 : Type*} [RCLike 𝕜] [Finite ι] [Fintype κ]
    (Ψ_x : Matrix ι κ 𝕜) : (edmdGramXX Ψ_x).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose Ψ_x

/-- Spectral factorization $C_{xx} = W \Sigma^2 W^*$ of `edmdGramXX Ψ_x` from an economy SVD of
$\Psi_x$. -/
theorem edmdGramXX_eq_economySVD {ι κ 𝕜 : Type*} {r : ℕ} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    {D : Matrix.EconomySVD ι κ r 𝕜} {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) :
    edmdGramXX Ψ_x = D.W * Matrix.diagonal (fun i ↦ ((D.σ i ^ 2 : ℝ) : 𝕜)) * D.Wᴴ :=
  hD.mul_conjTranspose_self

/-- Kernel-trick entry formula $(C_{xx})_{i, j} = \mathbf{f}(x_i, x_j)$ for `psiMatrix ψ x`. -/
theorem edmdGramXX_psiMatrix_apply {ι κ α 𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] [Fintype κ]
    (ψ : κ → α → 𝕜) (x : ι → α) (i j : ι) :
    edmdGramXX (psiMatrix ψ x) i j = featureKernel ψ (x i) (x j) := by simp

/-- Kernel-trick entry formula $(C_{yx})_{i, j} = \mathbf{f}(y_i, x_j)$ for `psiMatrix ψ y` and
`psiMatrix ψ x`. -/
theorem edmdGramYX_psiMatrix_apply {ι₁ ι₂ κ α 𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] [Fintype κ]
    (ψ : κ → α → 𝕜) (y : ι₁ → α) (x : ι₂ → α) (i : ι₁) (j : ι₂) :
    edmdGramYX (psiMatrix ψ y) (psiMatrix ψ x) i j = featureKernel ψ (y i) (x j) := by simp

open scoped Matrix.Norms.L2Operator in
/-- Spectral $2$-norm condition number $\kappa_2(A) = \|A\|_2 \|A^\dagger\|_2$ of a general
rectangular matrix $A : \mathrm{Matrix}\,\iota\,\kappa\,\mathbb{k}$. -/
noncomputable def spectralCondNum {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ 𝕜) : ℝ :=
  ‖A‖ * ‖A.pinv‖

open scoped Matrix.Norms.L2Operator in
theorem spectralCondNum_def {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ 𝕜) :
    spectralCondNum A = ‖A‖ * ‖A.pinv‖ := rfl

/-- For square matrices $A : \mathrm{Matrix}\,\iota\,\iota\,\mathbb{k}$, `spectralCondNum A` equals
`‖Matrix.toEuclideanCLM A‖ * ‖Matrix.toEuclideanCLM A.pinv‖`. -/
theorem spectralCondNum_square_eq_toEuclideanCLM {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι 𝕜) :
    spectralCondNum A =
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) A‖ *
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) A.pinv‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [spectralCondNum_def, l2_opNorm_toEuclideanCLM, l2_opNorm_toEuclideanCLM]

@[simp, grind =]
theorem spectralCondNum_zero {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] :
    spectralCondNum (0 : Matrix ι κ 𝕜) = 0 := by
  open scoped Matrix.Norms.L2Operator in
  simp [spectralCondNum_def]

theorem spectralCondNum_nonneg {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ 𝕜) : 0 ≤ spectralCondNum A := by
  open scoped Matrix.Norms.L2Operator in
  exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- **Moore–Penrose pseudoinverse of $A A^*$**: for every matrix $A$, $(A A^*)^\dagger =
(A^\dagger)^* A^\dagger$. -/
theorem pinv_mul_conjTranspose_self {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    (A : Matrix ι κ 𝕜) : (A * Aᴴ).pinv = A.pinvᴴ * A.pinv := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hPA : Aᴴ * A.pinvᴴ = A.pinv * A := by
    rw [← conjTranspose_mul, (isHermitian_pinv_mul A).eq]
  have hAP : A.pinvᴴ * Aᴴ = A * A.pinv := by
    rw [← conjTranspose_mul, (isHermitian_mul_pinv A).eq]
  have h1' : Aᴴ * (A.pinvᴴ * Aᴴ) = Aᴴ := by
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using
      congrArg conjTranspose (mul_pinv_mul_self A)
  have h2' : A.pinvᴴ * (Aᴴ * A.pinvᴴ) = A.pinvᴴ := by
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using
      congrArg conjTranspose (pinv_mul_self_mul_pinv A)
  have hBG : (A * Aᴴ) * (A.pinvᴴ * A.pinv) = A * A.pinv := by
    calc (A * Aᴴ) * (A.pinvᴴ * A.pinv)
        = A * (Aᴴ * A.pinvᴴ) * A.pinv := by simp only [Matrix.mul_assoc]
      _ = (A * A.pinv * A) * A.pinv := by rw [hPA]; simp only [Matrix.mul_assoc]
      _ = A * A.pinv := by rw [mul_pinv_mul_self]
  have hGB : (A.pinvᴴ * A.pinv) * (A * Aᴴ) = A * A.pinv := by
    calc (A.pinvᴴ * A.pinv) * (A * Aᴴ)
        = A.pinvᴴ * ((A.pinv * A) * Aᴴ) := by simp only [Matrix.mul_assoc]
      _ = A.pinvᴴ * (Aᴴ * (A.pinvᴴ * Aᴴ)) := by rw [← hPA, Matrix.mul_assoc]
      _ = A * A.pinv := by rw [h1', hAP]
  rw [isMoorePenroseInverse_iff, hBG, hGB]
  refine ⟨?_, ?_, isHermitian_mul_pinv A, isHermitian_mul_pinv A⟩
  · calc A * A.pinv * (A * Aᴴ) = (A * A.pinv * A) * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = A * Aᴴ := by rw [mul_pinv_mul_self]
  · calc A * A.pinv * (A.pinvᴴ * A.pinv)
        = (A.pinvᴴ * (Aᴴ * A.pinvᴴ)) * A.pinv := by rw [← hAP]; simp only [Matrix.mul_assoc]
      _ = A.pinvᴴ * A.pinv := by rw [h2']

/-- **Spectral condition-number squaring**: forming the cross-product Gram matrix
$C_{xx} = \Psi_x \Psi_x^*$ squares the spectral $2$-norm condition number,
$\kappa_2(\Psi_x \Psi_x^*) = \kappa_2(\Psi_x)^2$. -/
theorem spectralCondNum_mul_conjTranspose_self {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (Ψ_x : Matrix ι κ 𝕜) :
    spectralCondNum (Ψ_x * Ψ_xᴴ) = (spectralCondNum Ψ_x) ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  rw [spectralCondNum_def, spectralCondNum_def]
  have h1 : ‖Ψ_x * Ψ_xᴴ‖ = ‖Ψ_x‖ * ‖Ψ_x‖ := by
    calc ‖Ψ_x * Ψ_xᴴ‖ = ‖(Ψ_xᴴ)ᴴ * Ψ_xᴴ‖ := by rw [conjTranspose_conjTranspose]
      _ = ‖Ψ_xᴴ‖ * ‖Ψ_xᴴ‖ := l2_opNorm_conjTranspose_mul_self Ψ_xᴴ
      _ = ‖Ψ_x‖ * ‖Ψ_x‖ := by rw [l2_opNorm_conjTranspose]
  have h2 : ‖(Ψ_x * Ψ_xᴴ).pinv‖ = ‖Ψ_x.pinv‖ * ‖Ψ_x.pinv‖ := by
    rw [pinv_mul_conjTranspose_self, l2_opNorm_conjTranspose_mul_self]
  rw [h1, h2]; ring

/-- `edmdGramXX` spelling of spectral condition-number squaring:
$\kappa_2(C_{xx}) = \kappa_2(\Psi_x)^2$. -/
theorem spectralCondNum_edmdGramXX {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (Ψ_x : Matrix ι κ 𝕜) :
    spectralCondNum (edmdGramXX Ψ_x) = (spectralCondNum Ψ_x) ^ 2 :=
  spectralCondNum_mul_conjTranspose_self Ψ_x

end KernelTrickAndConditioning

section DMDConnection

variable {ι κ ν 𝕜 : Type*}

private lemma conjTranspose_transpose_eq_map_star [Star 𝕜] (M : Matrix ι κ 𝕜) :
    Mᴴᵀ = M.map star := rfl

/-- Coordinate observable dictionary $\psi_i(x) = x_i$ used to recover standard DMD as a special
case of EDMD. -/
def coordBasis (i : ν) (x : ν → 𝕜) : 𝕜 := x i

theorem coordBasis_def (i : ν) : coordBasis (𝕜 := 𝕜) i = fun x ↦ x i := rfl

@[simp, grind =]
theorem coordBasis_apply (i : ν) (x : ν → 𝕜) : coordBasis i x = x i := rfl

@[simp, grind =]
theorem featureKernel_coordBasis [Semiring 𝕜] [StarRing 𝕜] [Fintype ν] (x y : ν → 𝕜) :
    featureKernel coordBasis x y = ∑ i : ν, x i * star (y i) := rfl

/-- Column-wise snapshot matrix $X = (x_1 \;\cdots\; x_m)$ whose $j$-th column is the $j$-th state
snapshot $x_j : \nu \to \mathbb{k}$. -/
def snapshotColMatrix (x : ι → ν → 𝕜) : Matrix ν ι 𝕜 := Matrix.of fun i j ↦ x j i

theorem snapshotColMatrix_def (x : ι → ν → 𝕜) :
    snapshotColMatrix x = Matrix.of fun i j ↦ x j i := rfl

@[simp, grind =]
theorem snapshotColMatrix_apply (x : ι → ν → 𝕜) (i : ν) (j : ι) :
    snapshotColMatrix x i j = x j i := rfl

@[simp]
theorem snapshotColMatrix_col (x : ι → ν → 𝕜) (j : ι) :
    (snapshotColMatrix x).col j = x j := rfl

/-- With coordinate observables `coordBasis`, the column snapshot matrix $X$ equals $\Psi_x^T$. -/
theorem snapshotColMatrix_eq_psiMatrix_transpose (x : ι → ν → 𝕜) :
    snapshotColMatrix x = (psiMatrix coordBasis x)ᵀ := rfl

@[simp, grind =]
theorem psiMatrix_coordBasis_eq_transpose (x : ι → ν → 𝕜) :
    psiMatrix coordBasis x = (snapshotColMatrix x)ᵀ := rfl

section RCLikeDMD

variable [RCLike 𝕜] [Fintype ι] [Fintype ν]

/-- Standard DMD operator matrix $A_n = Y X^\dagger \in \mathrm{Matrix}\,\nu\,\nu\,\mathbb{k}$. -/
noncomputable def dmdMatrix (X Y : Matrix ν ι 𝕜) : Matrix ν ν 𝕜 := Y * X.pinv

theorem dmdMatrix_def (X Y : Matrix ν ι 𝕜) : dmdMatrix X Y = Y * X.pinv := rfl

/-- **Exact DMD–EDMD transpose duality**: $A_N = \Psi_y^T (\Psi_x^T)^\dagger = U_N^T$. -/
theorem dmdMatrix_transpose_eq_edmdCompression_transpose [Fintype κ] (Ψ_x Ψ_y : Matrix ι κ 𝕜) :
    dmdMatrix Ψ_xᵀ Ψ_yᵀ = (edmdCompression Ψ_x Ψ_y)ᵀ := by
  rw [dmdMatrix_def, edmdCompression_def, Matrix.transpose_mul, Matrix.pinv_transpose_eq]

/-- Coordinate-dictionary specialization of DMD–EDMD transpose duality on snapshot matrices. -/
theorem dmdMatrix_snapshotColMatrix_eq_edmdCompression_transpose (x y : ι → ν → 𝕜) :
    dmdMatrix (snapshotColMatrix x) (snapshotColMatrix y) =
      (edmdCompression (psiMatrix coordBasis x) (psiMatrix coordBasis y))ᵀ :=
  dmdMatrix_transpose_eq_edmdCompression_transpose (psiMatrix coordBasis x) (psiMatrix coordBasis y)

/-- **Frobenius least-squares optimality and nullspace non-uniqueness of $A_n = Y X^\dagger$**:
for every $A \in \mathrm{Matrix}\,\nu\,\nu\,\mathbb{k}$, $\|Y - A_n X\|_F \le \|Y - A X\|_F$, and
for every $E$ satisfying $E X = 0$, $\|Y - (A_n + E) X\|_F = \|Y - A_n X\|_F$. -/
theorem dmdMatrix_frobenius_least_squares (X Y : Matrix ν ι 𝕜) :
    (open scoped Matrix.Norms.Frobenius in
      (∀ A : Matrix ν ν 𝕜, ‖Y - dmdMatrix X Y * X‖ ≤ ‖Y - A * X‖) ∧
        ∀ E : Matrix ν ν 𝕜, E * X = 0 →
          ‖Y - (dmdMatrix X Y + E) * X‖ = ‖Y - dmdMatrix X Y * X‖) := by
  classical
  open scoped Matrix.Norms.Frobenius in
  refine ⟨fun A ↦ ?_, fun E hE ↦ by rw [Matrix.add_mul, hE, add_zero]⟩
  have hsq_eq (B : Matrix ν ν 𝕜) :
      ‖Y - B * X‖ ^ 2 =
        ∑ i : ν, ‖Xᵀ.toEuclideanLin (WithLp.toLp 2 (Bᵀ.col i)) -
          WithLp.toLp 2 (Yᵀ.col i)‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hentry : (Y - B * X) i j =
        -((Xᵀ.toEuclideanLin (WithLp.toLp 2 (Bᵀ.col i)) - WithLp.toLp 2 (Yᵀ.col i)) j) := by
      change Y i j - (∑ k : ν, B i k * X k j) = -((∑ k : ν, X k j * B i k) - Y i j)
      rw [neg_sub]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm (B i k) (X k j)
    rw [Real.rpow_two, hentry, norm_neg]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hsq_eq, hsq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdmd_col : WithLp.toLp 2 ((dmdMatrix X Y)ᵀ.col i) =
      (Xᵀ).pinv.toEuclideanLin (WithLp.toLp 2 (Yᵀ.col i)) := by
    rw [dmdMatrix_def, Matrix.transpose_mul, ← Matrix.pinv_transpose_eq]
    ext k; simp [toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [hdmd_col]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (Matrix.isLeastSquaresSol_pinv Xᵀ (WithLp.toLp 2 (Yᵀ.col i)) (WithLp.toLp 2 (Aᵀ.col i))) 2

/-- Economy SVD of $X = \Psi_x^T$ induced by an economy SVD $D$ of $X^T$:
$X = \overline{V} \Sigma W^T$. -/
theorem eq_map_star_mul_diagonal_mul_transpose_of_isEconomySVD_transpose {r : ℕ}
    {D : Matrix.EconomySVD ι ν r 𝕜} {X : Matrix ν ι 𝕜} (hD : D.IsEconomySVD Xᵀ) :
    X = D.V.map star * Matrix.diagonal (fun i ↦ (D.σ i : 𝕜)) * D.Wᵀ := by
  calc X = Xᵀᵀ := (Matrix.transpose_transpose X).symm
    _ = (D.W * Matrix.diagonal (fun i ↦ (D.σ i : 𝕜)) * D.Vᴴ)ᵀ := by
          rw [hD.2.2.2, EconomySVD.eval_def]
    _ = (D.Vᴴ)ᵀ * (Matrix.diagonal (fun i ↦ (D.σ i : 𝕜)))ᵀ * D.Wᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = D.V.map star * Matrix.diagonal (fun i ↦ (D.σ i : 𝕜)) * D.Wᵀ := by
          rw [diagonal_transpose]; rfl

/-- DMD reduced Rayleigh quotient $\widehat{A} = V^T A_N \overline{V} \in
\mathrm{Matrix}\,(\mathrm{Fin}\,r)\,(\mathrm{Fin}\,r)\,\mathbb{k}$. -/
noncomputable def dmdRayleighQuotient {r : ℕ} (D : Matrix.EconomySVD ι ν r 𝕜)
    (X Y : Matrix ν ι 𝕜) : Matrix (Fin r) (Fin r) 𝕜 :=
  D.Vᵀ * dmdMatrix X Y * D.V.map star

theorem dmdRayleighQuotient_def {r : ℕ} (D : Matrix.EconomySVD ι ν r 𝕜)
    (X Y : Matrix ν ι 𝕜) :
    dmdRayleighQuotient D X Y = D.Vᵀ * dmdMatrix X Y * D.V.map star := rfl

/-- **Transpose duality of reduced Rayleigh quotients**: $\widehat{A} = (V^* U_N V)^T =
\widehat{U}^T$. -/
theorem dmdRayleighQuotient_eq_edmdRayleighQuotient_transpose {r : ℕ}
    (D : Matrix.EconomySVD ι ν r 𝕜) (Ψ_x Ψ_y : Matrix ι ν 𝕜) :
    dmdRayleighQuotient D Ψ_xᵀ Ψ_yᵀ = (D.Vᴴ * edmdCompression Ψ_x Ψ_y * D.V)ᵀ := by
  rw [dmdRayleighQuotient_def, dmdMatrix_transpose_eq_edmdCompression_transpose,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  rfl

/-- **Factored DMD Rayleigh quotient formula**: if $D$ is an economy SVD of $X^T$, then
$\widehat{A} = V^T Y \overline{W} \Sigma^{-1}$. -/
theorem dmdRayleighQuotient_eq_mul_map_star_mul_inv_sigma {r : ℕ}
    {D : Matrix.EconomySVD ι ν r 𝕜} {X : Matrix ν ι 𝕜} (hD : D.IsEconomySVD Xᵀ)
    (Y : Matrix ν ι 𝕜) :
    dmdRayleighQuotient D X Y =
      D.Vᵀ * Y * D.W.map star * Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) := by
  have htr :=
    congrArg Matrix.transpose (conjTranspose_V_mul_edmdCompression_mul_V_eq_inv_sigma hD Yᵀ)
  have hdmd : dmdRayleighQuotient D X Y = (D.Vᴴ * edmdCompression Xᵀ Yᵀ * D.V)ᵀ := by
    simpa only [Matrix.transpose_transpose] using
      dmdRayleighQuotient_eq_edmdRayleighQuotient_transpose D Xᵀ Yᵀ
  rw [hdmd, htr]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  rfl

/-- Exact left intertwining $V^T A_N = \widehat{A} V^T$ dual to $U_N V = V \widehat{U}$. -/
theorem transpose_V_mul_dmdMatrix_eq {r : ℕ} {D : Matrix.EconomySVD ι ν r 𝕜}
    {X : Matrix ν ι 𝕜} (hD : D.IsEconomySVD Xᵀ) (Y : Matrix ν ι 𝕜) :
    D.Vᵀ * dmdMatrix X Y = dmdRayleighQuotient D X Y * D.Vᵀ := by
  have htr := congrArg Matrix.transpose (edmdCompression_mul_V hD Yᵀ)
  have hdmd : dmdMatrix X Y = (edmdCompression Xᵀ Yᵀ)ᵀ := by
    simpa only [Matrix.transpose_transpose] using
      dmdMatrix_transpose_eq_edmdCompression_transpose Xᵀ Yᵀ
  have hrq : dmdRayleighQuotient D X Y = (D.Vᴴ * edmdCompression Xᵀ Yᵀ * D.V)ᵀ := by
    simpa only [Matrix.transpose_transpose] using
      dmdRayleighQuotient_eq_edmdRayleighQuotient_transpose D Xᵀ Yᵀ
  rw [hdmd, hrq]
  simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using htr

/-- **DMD Galerkin Ritz vector identity**: if $D$ is an economy SVD of $X^T$ and
$\widehat{A} G = G \Lambda$, then the Ritz vectors $\overline{V} G$ satisfy the projected eigenvalue
equation $V^T A_N (\overline{V} G) = G \Lambda = V^T (\overline{V} G) \Lambda$. -/
theorem transpose_V_mul_dmdMatrix_mul_map_star_V_mul {r : ℕ} {μ : Type*} [Fintype μ]
    {D : Matrix.EconomySVD ι ν r 𝕜} {X : Matrix ν ι 𝕜} (hD : D.IsEconomySVD Xᵀ)
    (Y : Matrix ν ι 𝕜) {G : Matrix (Fin r) μ 𝕜} {Λ : Matrix μ μ 𝕜}
    (hG : dmdRayleighQuotient D X Y * G = G * Λ) :
    D.Vᵀ * (dmdMatrix X Y * (D.V.map star * G)) = G * Λ ∧
      D.Vᵀ * ((D.V.map star * G) * Λ) = G * Λ := by
  have hVV : D.Vᵀ * D.V.map star = 1 := by
    have htr := congrArg Matrix.transpose hD.2.1
    simpa only [Matrix.transpose_mul, Matrix.transpose_one, conjTranspose_transpose_eq_map_star]
      using htr
  refine ⟨?_, ?_⟩
  · calc D.Vᵀ * (dmdMatrix X Y * (D.V.map star * G))
        = (D.Vᵀ * dmdMatrix X Y * D.V.map star) * G := by simp only [Matrix.mul_assoc]
      _ = dmdRayleighQuotient D X Y * G := by rw [dmdRayleighQuotient_def]
      _ = G * Λ := hG
  · calc D.Vᵀ * ((D.V.map star * G) * Λ)
        = (D.Vᵀ * D.V.map star) * G * Λ := by simp only [Matrix.mul_assoc]
      _ = G * Λ := by rw [hVV, Matrix.one_mul]

end RCLikeDMD

end DMDConnection

/-! ### 4. Approximate Koopman eigenfunctions and snapshot reconstruction (Sections 3.5 & 3.6) -/

section EigenfunctionDefs

variable {ι κ μ α 𝕜 : Type*} [CommSemiring 𝕜] [Fintype κ]

/-- Approximate Koopman eigenfunction $\phi(x) = \psi(x)^T (V s) = \sum_{k} \psi_k(x) (V s)_k$
associated with a reduced eigenvector $s : \mathrm{Fin}\,r \to \mathbb{k}$. -/
def edmdEigenfunction {r : ℕ} (ψ : κ → α → 𝕜) (D : Matrix.EconomySVD ι κ r 𝕜)
    (s : Fin r → 𝕜) (pt : α) : 𝕜 :=
  dotProduct (fun k ↦ ψ k pt) (D.V *ᵥ s)

theorem edmdEigenfunction_def {r : ℕ} (ψ : κ → α → 𝕜) (D : Matrix.EconomySVD ι κ r 𝕜)
    (s : Fin r → 𝕜) :
    edmdEigenfunction ψ D s = fun pt ↦ dotProduct (fun k ↦ ψ k pt) (D.V *ᵥ s) := rfl

@[simp, grind =]
theorem edmdEigenfunction_apply {r : ℕ} (ψ : κ → α → 𝕜) (D : Matrix.EconomySVD ι κ r 𝕜)
    (s : Fin r → 𝕜) (pt : α) :
    edmdEigenfunction ψ D s pt = dotProduct (fun k ↦ ψ k pt) (D.V *ᵥ s) := rfl

/-- Tabulating approximate eigenfunctions $\phi_k = \mathrm{edmdEigenfunction}\,\psi\,D\,(S_{:, k})$
at the snapshots $x$ yields the matrix product $\Phi_x = \Psi_x V S$. -/
theorem psiMatrix_edmdEigenfunction_eq {r : ℕ} (ψ : κ → α → 𝕜) (x : ι → α)
    (D : Matrix.EconomySVD ι κ r 𝕜) (S : Matrix (Fin r) μ 𝕜) :
    psiMatrix (fun k ↦ edmdEigenfunction ψ D (S.col k)) x = psiMatrix ψ x * D.V * S := by
  ext j k
  simp only [psiMatrix_apply, edmdEigenfunction_apply, dotProduct, Matrix.mulVec, Matrix.col_apply,
    Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

end EigenfunctionDefs

section ModalAlgebra

variable {ι ν 𝕜 : Type*} [CommRing 𝕜]

/-- Modal snapshot expansion: the $i$-th column of $\Gamma^T \Phi_x^T$ equals the linear
combination $\sum_{j=1}^r (\Phi_x)_{i, j} \gamma_j$ of the columns $\gamma_j$ of $\Gamma^T$. -/
theorem modal_col_sum_eq {r : ℕ} (Γ : Matrix (Fin r) ν 𝕜) (Φ_x : Matrix ι (Fin r) 𝕜) (i : ι) :
    (Γᵀ * Φ_xᵀ).col i = ∑ j : Fin r, Φ_x i j • (Γᵀ).col j := by
  ext a
  simp only [Matrix.col_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Right-eigenvector transpose identity**: if $\widehat{U} = S \mathrm{diag}(\omega) S^{-1}$,
then $\widehat{U}^T = S^{-T} \mathrm{diag}(\omega) S^T$. -/
theorem transpose_eq_inv_transpose_mul_diagonal_mul_transpose {r : ℕ}
    {U_hat S : Matrix (Fin r) (Fin r) 𝕜} {ω : Fin r → 𝕜}
    (hU : U_hat = S * Matrix.diagonal ω * S⁻¹) :
    U_hatᵀ = S⁻¹ᵀ * Matrix.diagonal ω * Sᵀ := by
  rw [hU, Matrix.transpose_mul, Matrix.transpose_mul, diagonal_transpose, Matrix.mul_assoc]

/-- Right-eigenvector equation $\widehat{U}^T S^{-T} = S^{-T} \mathrm{diag}(\omega)$ when
$\widehat{U} = S \mathrm{diag}(\omega) S^{-1}$ and `IsUnit S`. -/
theorem transpose_mul_inv_transpose_eq {r : ℕ} {U_hat S : Matrix (Fin r) (Fin r) 𝕜}
    {ω : Fin r → 𝕜} (hS : IsUnit S) (hU : U_hat = S * Matrix.diagonal ω * S⁻¹) :
    U_hatᵀ * S⁻¹ᵀ = S⁻¹ᵀ * Matrix.diagonal ω := by
  rw [transpose_eq_inv_transpose_mul_diagonal_mul_transpose hU, Matrix.mul_assoc,
    ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det S).mp hS),
    Matrix.transpose_one, Matrix.mul_one]

end ModalAlgebra

section EigenfunctionsAndReconstruction

variable {ι κ ν μ α 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]

/-- **Ritz eigenpair lifting from $\widehat{U}$ to $U_N$**: if $D$ is an economy SVD of $\Psi_x$
and $(V^* U_N V) s = \omega s$, then $U_N (V s) = \omega (V s)$. -/
theorem edmdCompression_mulVec_V_of_eigenvector {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) {Ψ_y : Matrix ι κ 𝕜}
    {s : Fin r → 𝕜} {ω : 𝕜}
    (hs : (D.Vᴴ * edmdCompression Ψ_x Ψ_y * D.V) *ᵥ s = ω • s) :
    edmdCompression Ψ_x Ψ_y *ᵥ (D.V *ᵥ s) = ω • (D.V *ᵥ s) := by
  rw [Matrix.mulVec_mulVec, edmdCompression_mul_V hD Ψ_y, ← Matrix.mulVec_mulVec, hs,
    Matrix.mulVec_smul]

/-- **Koopman eigenfunction residual identity**: if $D$ is an economy SVD of $\Psi_x$ and
$(V^* U_N V) s = \omega s$, then $(\mathbb{U}_F \phi)(\mathrm{pt}) = \omega \phi(\mathrm{pt}) +
\rho(\mathrm{pt})^T (V s)$. -/
theorem koopmanOp_edmdEigenfunction_eq {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) (F : α → α) (ψ : κ → α → 𝕜)
    {Ψ_y : Matrix ι κ 𝕜} {s : Fin r → 𝕜} {ω : 𝕜}
    (hs : (D.Vᴴ * edmdCompression Ψ_x Ψ_y * D.V) *ᵥ s = ω • s) (pt : α) :
    koopmanOp F (edmdEigenfunction ψ D s) pt =
      ω * edmdEigenfunction ψ D s pt + dotProduct (edmdResidual F ψ Ψ_x Ψ_y pt) (D.V *ᵥ s) := by
  conv_lhs => rw [edmdEigenfunction_def]
  rw [koopmanOp_dotProduct_eq_edmdCompression_add_residual F ψ Ψ_x Ψ_y (D.V *ᵥ s) pt,
    edmdCompression_mulVec_V_of_eigenvector hD hs, dotProduct_smul, smul_eq_mul,
    edmdEigenfunction_apply]

/-- **Snapshot eigenfunction tabulation via economy SVD**: if $D$ is an economy SVD of $\Psi_x$,
then $\Psi_x V S = W \Sigma S$. -/
theorem mul_V_mul_eq_W_mul_diagonal {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) (S : Matrix (Fin r) μ 𝕜) :
    Ψ_x * D.V * S = D.W * Matrix.diagonal (fun i ↦ (D.σ i : 𝕜)) * S := by
  have hPV : Ψ_x * D.V = D.W * Matrix.diagonal (fun i ↦ (D.σ i : 𝕜)) := by
    rw [hD.2.2.2, EconomySVD.eval_def, Matrix.mul_assoc, hD.2.1, Matrix.mul_one]
  rw [hPV]

/-- **Kernel-trick snapshot tabulation**: if $D$ is an economy SVD of $\Psi_x$, then
$\Psi_x V S = (\Psi_x \Psi_x^*) W \Sigma^{-1} S$. -/
theorem mul_V_mul_eq_gram_mul_W_mul_inv_sigma {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) (S : Matrix (Fin r) μ 𝕜) :
    Ψ_x * D.V * S =
      (Ψ_x * Ψ_xᴴ) * D.W * Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) * S := by
  calc Ψ_x * D.V * S
      = Ψ_x * (Ψ_xᴴ * D.W * Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹)) * S := by
          rw [← rightFactor_V_eq hD]
    _ = (Ψ_x * Ψ_xᴴ) * D.W * Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) * S := by
          simp only [Matrix.mul_assoc]

/-- **Arbitrary-point kernel evaluation of approximate eigenfunctions**: if $D$ is an economy SVD
of $\Psi_x = \mathrm{psiMatrix}\,\psi\,x$, then for every point $\mathrm{pt} : \alpha$,
$\phi(\mathrm{pt}) = (\mathbf{f}(\mathrm{pt}, x_1), \ldots, \mathbf{f}(\mathrm{pt}, x_m))
W \Sigma^{-1} s$. -/
theorem edmdEigenfunction_eq_kernel_dotProduct {r : ℕ} (ψ : κ → α → 𝕜) (x : ι → α)
    {D : Matrix.EconomySVD ι κ r 𝕜} (hD : D.IsEconomySVD (psiMatrix ψ x))
    (s : Fin r → 𝕜) (pt : α) :
    edmdEigenfunction ψ D s pt =
      dotProduct (fun j ↦ ∑ k : κ, ψ k pt * star (ψ k (x j)))
        ((D.W * Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹)) *ᵥ s) := by
  set w : ι → 𝕜 := (D.W * Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹)) *ᵥ s
  have hVs : D.V *ᵥ s = (psiMatrix ψ x)ᴴ *ᵥ w := by
    conv_lhs => rw [rightFactor_V_eq hD]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [edmdEigenfunction_apply, hVs]
  simp only [dotProduct, Matrix.mulVec, conjTranspose_apply, psiMatrix_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Column-wise least-squares optimality of observable reconstruction**
$\Gamma = \Phi_x^\dagger G$: for any
$\Phi_x \in \mathrm{Matrix}\,\iota\,(\mathrm{Fin}\,r)\,\mathbb{k}$ and
$G \in \mathrm{Matrix}\,\iota\,\mu\,\mathbb{k}$, each column $(\Phi_x^\dagger G)_{:, i}$ is a
Euclidean least-squares minimizer of $\|G_{:, i} - \Phi_x h\|_2$. -/
theorem isLeastSquaresSol_pinv_mul_col {r : ℕ} (Φ_x : Matrix ι (Fin r) 𝕜) (G : Matrix ι μ 𝕜)
    (i : μ) :
    Φ_x.IsLeastSquaresSol (WithLp.toLp 2 (G.col i))
      (WithLp.toLp 2 ((Φ_x.pinv * G).col i)) := by
  classical
  have hcol : WithLp.toLp 2 ((Φ_x.pinv * G).col i) =
      Φ_x.pinv.toEuclideanLin (WithLp.toLp 2 (G.col i)) := by
    ext k; simp [toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [hcol]
  exact Matrix.isLeastSquaresSol_pinv Φ_x (WithLp.toLp 2 (G.col i))

/-- When $\Phi_x = W \Sigma S$ with $D$ an economy SVD of $\Psi_x$ and `IsUnit S`, $\Phi_x$ has
full column rank $r$, so $(\Phi_x^\dagger G)_{:, i}$ is the **unique** Euclidean least-squares
minimizer of $\|G_{:, i} - \Phi_x h\|_2$. -/
theorem existsUnique_isLeastSquaresSol_phi_of_isUnit {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) {S : Matrix (Fin r) (Fin r) 𝕜}
    (hS : IsUnit S) (G : Matrix ι μ 𝕜) (i : μ) :
    let Φ_x := D.W * Matrix.diagonal (fun j ↦ (D.σ j : 𝕜)) * S
    ∃! h : EuclideanSpace 𝕜 (Fin r),
      Φ_x.IsLeastSquaresSol (WithLp.toLp 2 (G.col i)) h := by
  classical
  intro Φ_x
  refine ⟨WithLp.toLp 2 ((Φ_x.pinv * G).col i), isLeastSquaresSol_pinv_mul_col Φ_x G i,
    fun h hh ↦ ?_⟩
  have heq : Φ_x.toEuclideanLin h =
      Φ_x.toEuclideanLin (WithLp.toLp 2 ((Φ_x.pinv * G).col i)) :=
    (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hh).trans
      (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
        (isLeastSquaresSol_pinv_mul_col Φ_x G i)).symm
  have hleft : (S⁻¹ * Matrix.diagonal (fun j ↦ ((D.σ j : 𝕜))⁻¹) * D.Wᴴ) * Φ_x = 1 := by
    dsimp only [Φ_x]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.Wᴴ D.W, hD.1, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), inv_sigma_mul_sigma D.σ hD.2.2.1, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det S).mp hS)]
  apply WithLp.ofLp_injective 2
  have hmul : Φ_x *ᵥ h.ofLp = Φ_x *ᵥ (Φ_x.pinv * G).col i := congrArg WithLp.ofLp heq
  have hcancel := congrArg ((S⁻¹ * Matrix.diagonal (fun j ↦ ((D.σ j : 𝕜))⁻¹) * D.Wᴴ).mulVec) hmul
  simpa only [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec] using hcancel

/-- **Closed-form snapshot reconstruction matrix $\Gamma = \Phi_x^\dagger X^T =
S^{-1} \Sigma^{-1} W^* X^T$**: when $\Phi_x = W \Sigma S$ with $D$ an economy SVD of $\Psi_x$ and
`IsUnit S`. -/
theorem phi_pinv_mul_transpose_eq {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) {S : Matrix (Fin r) (Fin r) 𝕜}
    (hS : IsUnit S) (X : Matrix ν ι 𝕜) :
    (D.W * Matrix.diagonal (fun i ↦ (D.σ i : 𝕜)) * S).pinv * Xᵀ =
      S⁻¹ * Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) * D.Wᴴ * Xᵀ := by
  rw [Matrix.pinv_mul_diagonal_mul_of_isUnit hD.1 hD.2.2.1 hS]

/-- **Transposed Koopman mode matrix formula**: $(\Phi_x^\dagger X^T)^T =
X \overline{W} \Sigma^{-1} S^{-T}$ for $\Phi_x = W \Sigma S$ with `IsUnit S`. -/
theorem phi_pinv_mul_transpose_transpose_eq {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) {S : Matrix (Fin r) (Fin r) 𝕜}
    (hS : IsUnit S) (X : Matrix ν ι 𝕜) :
    ((D.W * Matrix.diagonal (fun i ↦ (D.σ i : 𝕜)) * S).pinv * Xᵀ)ᵀ =
      X * D.W.map star * Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) * S⁻¹ᵀ := by
  rw [phi_pinv_mul_transpose_eq hD hS X]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  rfl

/-- **Schmid DMD mode specialization**: in the DMD setting $\Psi_x = X^T$ with economy SVD
$hD : D.\mathrm{IsEconomySVD}\,X^T$ and invertible reduced eigenvector matrix $S$, the transposed
Koopman mode matrix $(\Phi_x^\dagger X^T)^T$ simplifies to $\overline{V} S^{-T}$. -/
theorem schmid_dmd_modes_eq {r : ℕ} [Fintype ν] {D : Matrix.EconomySVD ι ν r 𝕜}
    {X : Matrix ν ι 𝕜} (hD : D.IsEconomySVD Xᵀ) {S : Matrix (Fin r) (Fin r) 𝕜}
    (hS : IsUnit S) :
    ((D.W * Matrix.diagonal (fun i ↦ (D.σ i : 𝕜)) * S).pinv * Xᵀ)ᵀ = D.V.map star * S⁻¹ᵀ := by
  have hWW : D.Wᵀ * D.W.map star = 1 := by
    have htr := congrArg Matrix.transpose hD.1
    simpa only [Matrix.transpose_mul, Matrix.transpose_one, conjTranspose_transpose_eq_map_star]
      using htr
  rw [phi_pinv_mul_transpose_transpose_eq hD hS X]
  conv_lhs => rw [eq_map_star_mul_diagonal_mul_transpose_of_isEconomySVD_transpose hD]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D.Wᵀ (D.W.map star), hWW, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal _), sigma_mul_inv_sigma D.σ hD.2.2.1, Matrix.one_mul]

end EigenfunctionsAndReconstruction

/-! ### 5. Non-degenerate coupled `Fin 2` EDMD + DMD pipeline witness -/

section PipelineWitness

/-- **Non-degenerate coupled `Fin 2` EDMD + DMD pipeline witness**: on the coupled non-normal
linear system $F(x_0, x_1) = (3 x_0 + 5 x_1, -2 x_1)$ over $\mathbb{C}$ with snapshots
$x^{(0)} = (2, 0)$ and $x^{(1)} = (0, 1)$, distinct singular values $\sigma = (2, 1)$, and
non-orthogonal eigenvector matrix $S = \bigl(\begin{smallmatrix} 1 & 0 \\ 1 & 1
\end{smallmatrix}\bigr)$, all EDMD, kernel-Gram, condition-number squaring, DMD transpose, Koopman
eigenfunction, and Schmid mode reconstruction identities hold nontrivially. -/
theorem edmd_dmd_pipeline_fin_two_witness :
    let F : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun v ↦ ![3 * v 0 + 5 * v 1, -2 * v 1]
    let x : Fin 2 → Fin 2 → ℂ := ![![2, 0], ![0, 1]]
    let Ψ_x : Matrix (Fin 2) (Fin 2) ℂ := psiMatrix coordBasis x
    let Ψ_y : Matrix (Fin 2) (Fin 2) ℂ := psiMatrix coordBasis (F ∘ x)
    let X : Matrix (Fin 2) (Fin 2) ℂ := snapshotColMatrix x
    let Y : Matrix (Fin 2) (Fin 2) ℂ := snapshotColMatrix (F ∘ x)
    let D : Matrix.EconomySVD (Fin 2) (Fin 2) 2 ℂ := ⟨1, ![2, 1], 1⟩
    let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![1, 1]]
    let Φ_x : Matrix (Fin 2) (Fin 2) ℂ := D.W * Matrix.diagonal (fun i ↦ (D.σ i : ℂ)) * S
    D.IsEconomySVD Ψ_x ∧
      D.IsEconomySVD Xᵀ ∧
      IsUnit S ∧
      edmdCompression Ψ_x Ψ_y = Matrix.of ![![3, 0], ![5, -2]] ∧
      dmdMatrix X Y = Matrix.of ![![3, 5], ![0, -2]] ∧
      dmdMatrix X Y = (edmdCompression Ψ_x Ψ_y)ᵀ ∧
      edmdRayleighQuotient D Ψ_y = S * Matrix.diagonal ![3, -2] * S⁻¹ ∧
      spectralCondNum (edmdGramXX Ψ_x) = (spectralCondNum Ψ_x) ^ 2 ∧
      0 < spectralCondNum Ψ_x ∧
      (∀ pt : Fin 2 → ℂ,
        koopmanOp F (edmdEigenfunction coordBasis D (S.col 0)) pt =
          3 * edmdEigenfunction coordBasis D (S.col 0) pt) ∧
      ((Φ_x.pinv * Xᵀ)ᵀ = D.V.map star * S⁻¹ᵀ) := by
  intro F x Ψ_x Ψ_y X Y D S Φ_x
  have hΨx_diag : Ψ_x = Matrix.diagonal ![(2 : ℂ), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ψ_x, x]
  have hXT_eq : Xᵀ = Ψ_x := rfl
  have hSVD : D.IsEconomySVD Ψ_x := by
    refine ⟨by simp [D], by simp [D], fun i ↦ by fin_cases i <;> norm_num [D], ?_⟩
    rw [hΨx_diag, EconomySVD.eval_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  have hS_det : S.det = 1 := by rw [Matrix.det_fin_two]; simp [S]
  have hS_unit : IsUnit S := (isUnit_iff_isUnit_det S).mpr (hS_det ▸ isUnit_one)
  have hS_inv : S⁻¹ = Matrix.of ![![(1 : ℂ), 0], ![-1, 1]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  have hpinv : Ψ_x.pinv = Matrix.diagonal ![(2 : ℂ)⁻¹, 1] := by
    rw [hSVD.pinv_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  have hUN : edmdCompression Ψ_x Ψ_y = Matrix.of ![![(3 : ℂ), 0], ![5, -2]] := by
    rw [edmdCompression_def, hpinv]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Ψ_y, F, x, Matrix.diagonal_mul]
  have hdmd_tr : dmdMatrix X Y = (edmdCompression Ψ_x Ψ_y)ᵀ :=
    dmdMatrix_snapshotColMatrix_eq_edmdCompression_transpose x (F ∘ x)
  have hdmd : dmdMatrix X Y = Matrix.of ![![(3 : ℂ), 5], ![0, -2]] := by
    rw [hdmd_tr, hUN]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hRQ : edmdRayleighQuotient D Ψ_y = S * Matrix.diagonal ![(3 : ℂ), -2] * S⁻¹ := by
    rw [edmdRayleighQuotient_eq_of_isEconomySVD hSVD, hUN, hS_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [D, S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]
  have hcond_pos : 0 < spectralCondNum Ψ_x := by
    open scoped Matrix.Norms.L2Operator in
    rw [spectralCondNum_def]
    have h1 : 0 < ‖Ψ_x‖ := by
      rw [hΨx_diag, l2_opNorm_diagonal]
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < ‖(2 : ℂ)‖) (norm_le_pi_norm ![(2 : ℂ), 1] 0)
    have h2 : 0 < ‖Ψ_x.pinv‖ := by
      rw [hpinv, l2_opNorm_diagonal]
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < ‖(1 : ℂ)‖) (norm_le_pi_norm ![(2 : ℂ)⁻¹, 1] 1)
    exact mul_pos h1 h2
  have heigf (pt : Fin 2 → ℂ) :
      koopmanOp F (edmdEigenfunction coordBasis D (S.col 0)) pt =
        3 * edmdEigenfunction coordBasis D (S.col 0) pt := by
    simp only [koopmanOp_apply, edmdEigenfunction_apply, D, Matrix.one_mulVec, dotProduct,
      Fin.sum_univ_two, coordBasis_apply, Matrix.col_apply, S, F, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  exact ⟨hSVD, hXT_eq.symm ▸ hSVD, hS_unit, hUN, hdmd, hdmd_tr, hRQ,
    spectralCondNum_edmdGramXX Ψ_x, hcond_pos, heigf,
    schmid_dmd_modes_eq (hXT_eq.symm ▸ hSVD) hS_unit⟩

end PipelineWitness

end Papers.arxiv_2312_15837
end
