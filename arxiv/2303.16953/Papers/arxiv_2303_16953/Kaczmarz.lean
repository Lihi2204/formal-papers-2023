module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peijun Li, Ying Liang, Yuliang Wang, "A
   data-assisted two-stage method for the inverse random source problem", arXiv:2303.16953 (v1),
   https://arxiv.org/abs/2303.16953v1, DOI: https://doi.org/10.1137/23M1562561. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockKaczmarz
public import Papers.arxiv_2303_16953.ForwardProblem

/-!
# Regularized Block Kaczmarz Discretization, Minimal-Norm Convergence, and Semi-Convergence Bounds

This module formalizes the discretized integral operators of Section 3.1 and the deterministic
semi-convergence error analysis of Section 3.2 of Peijun Li, Ying Liang, and Yuliang Wang,
*A data-assisted two-stage method for the inverse random source problem* (`arXiv:2303.16953v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_16953.discretizedMeanRealBlock`,
  `Papers.arxiv_2303_16953.discretizedVarDiffBlock`,
  `Papers.arxiv_2303_16953.forall_block_mulVec_eq_iff_kaczmarzStack`: quadrature matrices
  discretizing the real-part mean and real-minus-imaginary variance integral kernels and stacking
  into `A *ᵥ q = p`.
- `Papers.arxiv_2303_16953.kmSweep`, `Papers.arxiv_2303_16953.kmIter`,
  `Papers.arxiv_2303_16953.kmIter_succ_eq_foldl`, `Papers.arxiv_2303_16953.kmIter_equivKM`:
  regularized block Kaczmarz outer iteration `q_γ^k` (`q_γ^0 = 0`) and its affine splitting form.
- `Papers.arxiv_2303_16953.minNormSolution`,
  `Papers.arxiv_2303_16953.minNormSolution_solves_and_minimal_of_surjective_mulVec`,
  `Papers.arxiv_2303_16953.kmIter_sub_minNormSolution_eq`,
  `Papers.arxiv_2303_16953.norm_kmIter_sub_minNormSolution_le`,
  `Papers.arxiv_2303_16953.kmIter_tendsto_minNormSolution`: Moore–Penrose minimal-norm solution
  `q† = A† p`, two-part error decomposition, and geometric noise-free convergence `q_γ^k → q†` as
  `k → ∞` for full-row-rank systems.
- `Papers.arxiv_2303_16953.lemma_norm_B_tilde`,
  `Papers.arxiv_2303_16953.lemma_norm_B_tilde_of_surjective_mulVec`,
  `Papers.arxiv_2303_16953.theorem_accumulated_error`,
  `Papers.arxiv_2303_16953.theorem_accumulated_error_of_surjective_mulVec`,
  `Papers.arxiv_2303_16953.corollary_error_regimes`,
  `Papers.arxiv_2303_16953.corollary_error_regimes_of_surjective_mulVec`,
  `Papers.arxiv_2303_16953.monotone_linear_error_bound`,
  `Papers.arxiv_2303_16953.strictMono_linear_error_bound`: projected spectral norm identity
  `‖B̃_γ‖ = √(1 - σ_γ²)`, geometric-sum accumulated data-error bound, linear and saturating
  semi-convergence regimes, and linear-regime monotonicity.

## Source correspondence

- `paper.tex` (`arXiv:2303.16953v1`):
  - Section 3.1 (, lines 191–204):
    -  (lines 192–195): `discretizedMeanRealBlock`, `discretizedVarDiffBlock`,
      `forall_block_mulVec_eq_iff_kaczmarzStack`.
    -  (lines 196–203): `kmSweep`, `kmIter`, `kmIter_zero`,
      `kmIter_succ_eq_foldl`.
  - Section 3.2 (Error analysis, lines 245–435):
    - Minimal-norm solution `q† = A† p`, error split, and noise-free convergence (lines 253–266):
      `minNormSolution`, `minNormSolution_solves_and_minimal_of_surjective_mulVec`,
      `kmIter_sub_minNormSolution_eq`, `norm_kmIter_sub_minNormSolution_le`,
      `kmIter_tendsto_minNormSolution`.
    - , ,  (lines 268–302):
      `kaczmarz_gram_splitting`, `kmIter_equivKM`,
      `toEuclideanLin_kaczmarzRangeProj_eq_starProjection_range`.
    -  (Lemma 3.1, lines 304–350): `lemma_norm_B_tilde`,
      `lemma_norm_B_tilde_of_surjective_mulVec`,
      `kaczmarzProjErrorOp_conjTranspose_mul_self_eq_one_sub_mul_proj`.
    - , , ,  (Theorem 3.2,
      lines 354–385): `kmDataError`, `kmDataError_succ`, `kmDataError_eq_sum_projErrorOp`,
      `l2_opNorm_sum_kaczmarzProjErrorOp_pow_le`, `theorem_accumulated_error`,
      `theorem_accumulated_error_of_surjective_mulVec`.
    - , ,  (Corollary 3.3,
      lines 389–431): `corollary_error_regimes`, `corollary_error_regimes_of_surjective_mulVec`.
    - Remark 3.4 (lines 433–435): `monotone_linear_error_bound`, `strictMono_linear_error_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16953

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ComplexOrder ENNReal Matrix Matrix.Norms.L2Operator NNReal Real
  RealInnerProductSpace Topology

/-! ### 1. Discretized Helmholtz Moment Operators -/

section SingleFrequencyBlocks
variable {r n : Type*} (κ : ℝ) (xPts : r → EuclideanSpace ℝ (Fin 2))
  (yPts : n → EuclideanSpace ℝ (Fin 2)) (weights : n → ℝ)

/-- Quadrature matrix of `Re G(x_i, y_l, κ)` for reconstructing the source mean `g`. -/
noncomputable def discretizedMeanRealBlock : Matrix r n ℝ :=
  Matrix.of fun i l ↦ weights l * (helmholtzGreen2D κ (xPts i) (yPts l)).re

/-- Definitional expansion of `discretizedMeanRealBlock`. -/
theorem discretizedMeanRealBlock_def : discretizedMeanRealBlock κ xPts yPts weights =
    Matrix.of fun i l ↦ weights l * (helmholtzGreen2D κ (xPts i) (yPts l)).re := by rfl

/-- Entry evaluation of `discretizedMeanRealBlock`. -/
@[simp, grind =]
theorem discretizedMeanRealBlock_apply (i : r) (l : n) :
    discretizedMeanRealBlock κ xPts yPts weights i l =
      weights l * (helmholtzGreen2D κ (xPts i) (yPts l)).re := by rfl

/-- Explicit Weber–Bessel `Y_0` entry formula for `discretizedMeanRealBlock`. -/
theorem discretizedMeanRealBlock_apply_bessel (i : r) (l : n) :
    discretizedMeanRealBlock κ xPts yPts weights i l =
      weights l * ((1 / 4 : ℝ) * Real.besselYInt 0 (κ * ‖xPts i - yPts l‖)) := by
  rw [discretizedMeanRealBlock_apply, re_helmholtzGreen2D]

/-- Quadrature action `(discretizedMeanRealBlock κ xPts yPts weights *ᵥ q) i`. -/
theorem discretizedMeanRealBlock_mulVec [Fintype n] (q : n → ℝ) (i : r) :
    (discretizedMeanRealBlock κ xPts yPts weights *ᵥ q) i =
      ∑ l : n, weights l * (helmholtzGreen2D κ (xPts i) (yPts l)).re * q l := by
  simp only [Matrix.mulVec, dotProduct, discretizedMeanRealBlock_apply]

/-- Quadrature matrix of `(Re G)² - (Im G)²` for reconstructing the source variance `h²`. -/
noncomputable def discretizedVarDiffBlock : Matrix r n ℝ :=
  Matrix.of fun i l ↦ weights l *
    ((helmholtzGreen2D κ (xPts i) (yPts l)).re ^ 2 -
      (helmholtzGreen2D κ (xPts i) (yPts l)).im ^ 2)

/-- Definitional expansion of `discretizedVarDiffBlock`. -/
theorem discretizedVarDiffBlock_def : discretizedVarDiffBlock κ xPts yPts weights =
    Matrix.of fun i l ↦ weights l * ((helmholtzGreen2D κ (xPts i) (yPts l)).re ^ 2 -
      (helmholtzGreen2D κ (xPts i) (yPts l)).im ^ 2) := by rfl

/-- Entry evaluation of `discretizedVarDiffBlock`. -/
@[simp, grind =]
theorem discretizedVarDiffBlock_apply (i : r) (l : n) :
    discretizedVarDiffBlock κ xPts yPts weights i l = weights l *
      ((helmholtzGreen2D κ (xPts i) (yPts l)).re ^ 2 -
        (helmholtzGreen2D κ (xPts i) (yPts l)).im ^ 2) := by rfl

/-- Absolute-square form of `discretizedVarDiffBlock_apply`. -/
theorem discretizedVarDiffBlock_apply_abs_sq (i : r) (l : n) :
    discretizedVarDiffBlock κ xPts yPts weights i l = weights l *
      (|(helmholtzGreen2D κ (xPts i) (yPts l)).re| ^ 2 -
        |(helmholtzGreen2D κ (xPts i) (yPts l)).im| ^ 2) := by
  rw [discretizedVarDiffBlock_apply, sq_abs, sq_abs]

/-- Quadrature action `(discretizedVarDiffBlock κ xPts yPts weights *ᵥ q) i`. -/
theorem discretizedVarDiffBlock_mulVec [Fintype n] (q : n → ℝ) (i : r) :
    (discretizedVarDiffBlock κ xPts yPts weights *ᵥ q) i =
      ∑ l : n, weights l * ((helmholtzGreen2D κ (xPts i) (yPts l)).re ^ 2 -
        (helmholtzGreen2D κ (xPts i) (yPts l)).im ^ 2) * q l := by
  simp only [Matrix.mulVec, dotProduct, discretizedVarDiffBlock_apply]
end SingleFrequencyBlocks

/-- Equivalence between `∀ j, A_j *ᵥ q = p_j` and the stacked linear system `A *ᵥ q = p`. -/
theorem forall_block_mulVec_eq_iff_kaczmarzStack {𝕜 ι n : Type*} {m : ι → Type*}
    [NonUnitalNonAssocSemiring 𝕜] [Fintype n] (blocks : ∀ j : ι, Matrix (m j) n 𝕜)
    (p : ∀ j : ι, m j → 𝕜) (q : n → 𝕜) :
    (∀ j : ι, blocks j *ᵥ q = p j) ↔
      Matrix.kaczmarzStack blocks *ᵥ q = fun idx ↦ p idx.1 idx.2 := by
  refine ⟨fun h ↦ funext fun ⟨j, i⟩ ↦ by rw [Matrix.kaczmarzStack_mulVec, h j], fun h j ↦ ?_⟩
  ext i; simpa [Matrix.kaczmarzStack_mulVec] using congrFun h ⟨j, i⟩

/-! ### 2. Regularized Block Kaczmarz Iteration, Minimal-Norm Solution, and Splitting -/

section KaczmarzScheme
variable {𝕜 ι n : Type*} {m : ι → Type*} [RCLike 𝕜] [Fintype n]

section CyclicSweep
variable [Fintype ι] [LinearOrder ι] [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
  (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) (p : ∀ j : ι, m j → 𝕜)

/-- One outer cyclic sweep of the regularized block Kaczmarz scheme across all blocks. -/
noncomputable def kmSweep (q : n → 𝕜) : n → 𝕜 := Matrix.kaczmarzCycleSweep blocks γ p q

/-- Definitional expansion of `kmSweep`. -/
theorem kmSweep_def : kmSweep blocks γ p = fun q ↦ Matrix.kaczmarzCycleSweep blocks γ p q := by
  rfl

/-- Evaluation of `kmSweep` as `Matrix.kaczmarzCycleSweep`. -/
@[simp, grind =]
theorem kmSweep_apply (q : n → 𝕜) :
    kmSweep blocks γ p q = Matrix.kaczmarzCycleSweep blocks γ p q := by rfl

/-- Regularized block Kaczmarz outer iterate `q_γ^k` starting from `q_γ^0 = 0`. -/
noncomputable def kmIter (k : ℕ) : n → 𝕜 := Matrix.kaczmarzIter blocks γ p 0 k

/-- Definitional expansion of `kmIter`. -/
theorem kmIter_def : kmIter blocks γ p = fun k ↦ Matrix.kaczmarzIter blocks γ p 0 k := by rfl

/-- Direct bridge between `kmIter` and `Matrix.kaczmarzIter` with `q₀ = 0`. -/
theorem kmIter_eq_kaczmarzIter (k : ℕ) :
    kmIter blocks γ p k = Matrix.kaczmarzIter blocks γ p 0 k := by rfl

/-- Zero initialization `q_γ^0 = 0` of `kmIter`. -/
@[simp, grind =]
theorem kmIter_zero : kmIter blocks γ p 0 = 0 := by rfl

/-- Outer-loop step `q_γ^{k+1} = kmSweep blocks γ p (q_γ^k)`. -/
@[simp, grind =]
theorem kmIter_succ (k : ℕ) :
    kmIter blocks γ p (k + 1) = kmSweep blocks γ p (kmIter blocks γ p k) := by rfl

/-- Affine fixed-point update `q_γ^{k+1} = B_γ *ᵥ q_γ^k + Aᴴ *ᵥ (M_γ *ᵥ p)` (`0 < γ`). -/
theorem kmIter_equivKM [DecidableEq n] {γ : ℝ} (hγ : 0 < γ) (p : ∀ j : ι, m j → 𝕜) (k : ℕ) :
    kmIter blocks γ p (k + 1) = Matrix.kaczmarzErrorOp blocks γ *ᵥ kmIter blocks γ p k +
      (Matrix.kaczmarzStack blocks)ᴴ *ᵥ
        (Matrix.kaczmarzPrecondInv blocks γ *ᵥ fun idx ↦ p idx.1 idx.2) := by
  rw [kmIter_succ, kmSweep_apply, Matrix.kaczmarzCycleSweep_eq blocks hγ]
end CyclicSweep

/-- Over `Fin M`, `kmIter blocks γ p (k + 1)` executes the explicit inner block loop from `0` to
`M - 1`. -/
theorem kmIter_succ_eq_foldl {M : ℕ} {mFin : Fin M → Type*}
    [∀ j, Fintype (mFin j)] [∀ j, DecidableEq (mFin j)]
    (blocks : ∀ j : Fin M, Matrix (mFin j) n 𝕜) (γ : ℝ) (p : ∀ j : Fin M, mFin j → 𝕜) (k : ℕ) :
    kmIter blocks γ p (k + 1) = Fin.foldl M
      (fun q j ↦ q + (blocks j)ᴴ *ᵥ (((γ : 𝕜) • 1 + blocks j * (blocks j)ᴴ)⁻¹ *ᵥ
        (p j - blocks j *ᵥ q))) (kmIter blocks γ p k) := by
  rw [kmIter_succ, kmSweep_apply, Matrix.kaczmarzCycleSweep_fin_eq_foldl]; rfl

/-- Moore–Penrose minimal-norm solution `q† = A† *ᵥ p` of `A *ᵥ q = p`. -/
noncomputable def minNormSolution [Fintype ι] [∀ j, Fintype (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (p : ∀ j : ι, m j → 𝕜) : n → 𝕜 :=
  (Matrix.kaczmarzStack blocks).pinv *ᵥ fun idx ↦ p idx.1 idx.2

/-- Definitional expansion of `minNormSolution`. -/
theorem minNormSolution_def [Fintype ι] [∀ j, Fintype (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (p : ∀ j : ι, m j → 𝕜) :
    minNormSolution blocks p =
      (Matrix.kaczmarzStack blocks).pinv *ᵥ fun idx ↦ p idx.1 idx.2 := by rfl

/-- Coordinate evaluation of `minNormSolution`. -/
@[simp, grind =]
theorem minNormSolution_apply [Fintype ι] [∀ j, Fintype (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (p : ∀ j : ι, m j → 𝕜) (i : n) :
    minNormSolution blocks p i =
      ((Matrix.kaczmarzStack blocks).pinv *ᵥ fun idx ↦ p idx.1 idx.2) i := by rfl

/-- `minNormSolution blocks p` lies in `range Aᴴ` (`P *ᵥ q† = q†`). -/
theorem kaczmarzRangeProj_mulVec_minNormSolution [Fintype ι] [∀ j, Fintype (m j)] [DecidableEq n]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (p : ∀ j : ι, m j → 𝕜) :
    Matrix.kaczmarzRangeProj blocks *ᵥ minNormSolution blocks p = minNormSolution blocks p := by
  rw [minNormSolution_def, Matrix.mulVec_mulVec, Matrix.kaczmarzRangeProj_def, Matrix.sub_mul,
    Matrix.one_mul, Matrix.nullSpaceProj_mul_pinv, sub_zero]

/-- When `Matrix.kaczmarzStack blocks` has surjective `mulVec`, `minNormSolution blocks p` solves
`blocks j *ᵥ q† = p j` for all `j` and minimizes `‖WithLp.toLp 2 z‖` among all solutions. -/
theorem minNormSolution_solves_and_minimal_of_surjective_mulVec
    [Fintype ι] [∀ j, Fintype (m j)] {blocks : ∀ j : ι, Matrix (m j) n 𝕜}
    (hsurj : Function.Surjective (Matrix.kaczmarzStack blocks).mulVec) (p : ∀ j : ι, m j → 𝕜) :
    (∀ j : ι, blocks j *ᵥ minNormSolution blocks p = p j) ∧
      ∀ z : n → 𝕜, (∀ j : ι, blocks j *ᵥ z = p j) →
        ‖WithLp.toLp 2 (minNormSolution blocks p)‖ ≤ ‖WithLp.toLp 2 z‖ := by
  classical
  let A := Matrix.kaczmarzStack blocks
  let pStack : (Σ j, m j) → 𝕜 := fun idx ↦ p idx.1 idx.2
  obtain ⟨x₀, hx₀⟩ := hsurj pStack
  have hd : ∃ u₀ : EuclideanSpace 𝕜 n, A.toEuclideanLin u₀ = WithLp.toLp 2 pStack :=
    ⟨WithLp.toLp 2 x₀, WithLp.ofLp_injective 2 hx₀⟩
  have hsol_stack : A *ᵥ minNormSolution blocks p = pStack := by
    rw [minNormSolution_def, Matrix.mulVec_mulVec]
    simpa using Matrix.toEuclideanLin_sub_pinv_sub_eq hd 0
  refine ⟨(forall_block_mulVec_eq_iff_kaczmarzStack blocks p _).mpr hsol_stack, fun z hz ↦ ?_⟩
  have hz_eucl : A.toEuclideanLin (WithLp.toLp 2 z) = WithLp.toLp 2 pStack :=
    WithLp.ofLp_injective 2 ((forall_block_mulVec_eq_iff_kaczmarzStack blocks p z).mp hz)
  simpa [minNormSolution_def, Matrix.toEuclideanLin] using
    Matrix.norm_sub_affine_proj_le A 0 hz_eucl

/-- Decomposition `(q̃_γ^k - q†) = (q̃_γ^k - q_γ^k) + (q_γ^k - q†)` of reconstruction error. -/
theorem kmIter_sub_minNormSolution_eq [Fintype ι] [LinearOrder ι]
    [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) (pTilde p : ∀ j : ι, m j → 𝕜) (k : ℕ) :
    kmIter blocks γ pTilde k - minNormSolution blocks p =
      (kmIter blocks γ pTilde k - kmIter blocks γ p k) +
        (kmIter blocks γ p k - minNormSolution blocks p) := by abel

/-- Hermitian splitting `(γ : 𝕜) • 1 + A * Aᴴ = D_γ + L + Lᴴ` of the regularized Gram matrix. -/
theorem kaczmarz_gram_splitting [LinearOrder ι] [∀ j, DecidableEq (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) :
    (γ : 𝕜) • 1 + Matrix.kaczmarzStack blocks * (Matrix.kaczmarzStack blocks)ᴴ =
      Matrix.kaczmarzDiag blocks γ + Matrix.kaczmarzStrictLower blocks +
        (Matrix.kaczmarzStrictLower blocks)ᴴ :=
  (Matrix.kaczmarzDiag_add_strictLower_add_conjTranspose blocks γ).symm

/-- `Matrix.kaczmarzRangeProj blocks` acts on `EuclideanSpace 𝕜 n` as the orthogonal projection
onto `LinearMap.range (Matrix.kaczmarzStack blocks)ᴴ.toEuclideanLin`. -/
theorem toEuclideanLin_kaczmarzRangeProj_eq_starProjection_range
    [Fintype ι] [DecidableEq ι] [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)] [DecidableEq n]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) :
    (Matrix.kaczmarzRangeProj blocks).toEuclideanLin =
      (LinearMap.range
        (Matrix.kaczmarzStack blocks)ᴴ.toEuclideanLin).starProjection.toLinearMap := by
  let A := Matrix.kaczmarzStack blocks
  have horth_range : (LinearMap.range Aᴴ.toEuclideanLin)ᗮ = LinearMap.ker A.toEuclideanLin := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint A]; ext x
    simp only [Submodule.mem_orthogonal, LinearMap.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, LinearMap.adjoint_inner_left, LinearMap.mem_ker]
    exact ⟨fun h ↦ inner_self_eq_zero.mp (h (A.toEuclideanLin x)),
      fun hx y ↦ by rw [hx, inner_zero_right]⟩
  have hrange_eq : LinearMap.range Aᴴ.toEuclideanLin = (LinearMap.ker A.toEuclideanLin)ᗮ := by
    rw [← horth_range, Submodule.orthogonal_orthogonal]
  simp only [show Matrix.kaczmarzStack blocks = A from rfl, hrange_eq]
  rw [Matrix.kaczmarzRangeProj_def, map_sub,
    Matrix.toEuclideanLin_nullSpaceProj_eq_starProjection_ker,
    Submodule.starProjection_orthogonal]
  ext x i; simp [A, Matrix.toEuclideanLin]
end KaczmarzScheme

/-! ### 3. Full Row Rank Analysis, Noise-Free Convergence, and Accumulated Error Bounds -/

section ErrorAnalysis
variable {𝕜 ι n : Type*} {m : ι → Type*} [RCLike 𝕜]

/-- Full row rank (`Function.Surjective A.mulVec`) on a nonempty row index `Nonempty (Σ j, m j)`
forces `Matrix.kaczmarzStack blocks ≠ 0`. -/
theorem kaczmarzStack_ne_zero_of_surjective_mulVec [Fintype n] [Nonempty (Σ j, m j)]
    {blocks : ∀ j : ι, Matrix (m j) n 𝕜}
    (hsurj : Function.Surjective (Matrix.kaczmarzStack blocks).mulVec) :
    Matrix.kaczmarzStack blocks ≠ 0 := by
  classical
  obtain ⟨idx₀⟩ := ‹Nonempty (Σ j, m j)›
  obtain ⟨x, hx⟩ := hsurj (fun idx ↦ if idx = idx₀ then 1 else 0)
  intro h0; have hval := congrFun hx idx₀
  rw [h0, Matrix.zero_mulVec, Pi.zero_apply] at hval; simp at hval

/-- Full row rank in matrix-rank form (`A.rank = Fintype.card (Σ j, m j)`) with
`Nonempty (Σ j, m j)` forces `Matrix.kaczmarzStack blocks ≠ 0`. -/
theorem kaczmarzStack_ne_zero_of_rank_eq_card [Fintype ι] [∀ j, Fintype (m j)] [Fintype n]
    [Nonempty (Σ j, m j)] {blocks : ∀ j : ι, Matrix (m j) n 𝕜}
    (hrank : (Matrix.kaczmarzStack blocks).rank = Fintype.card (Σ j, m j)) :
    Matrix.kaczmarzStack blocks ≠ 0 := by
  intro h0; rw [h0, Matrix.rank_zero] at hrank; exact Fintype.card_ne_zero hrank.symm

/-- Sharpness of `[Nonempty (Σ j, m j)]` for full-row-rank systems: on `ι = Fin 0`, `A` vacuously
has surjective `mulVec` and rank `0`, yet `A = 0` and `‖B̃_1‖ = 0 ≠ 1 = √(1 - σ_1²)`. -/
theorem exists_empty_row_surjective_mulVec_norm_projErrorOp_ne :
    ∃ (blocks : ∀ _ : Fin 0, Matrix (Fin 1) (Fin 1) ℝ),
      Function.Surjective (Matrix.kaczmarzStack blocks).mulVec ∧
      (Matrix.kaczmarzStack blocks).rank = Fintype.card (Σ _ : Fin 0, Fin 1) ∧
      Matrix.kaczmarzStack blocks = 0 ∧ ‖Matrix.kaczmarzProjErrorOp blocks 1‖ = 0 ∧
      (Matrix.kaczmarzNormOp blocks 1).minPosSingularValue = 0 ∧
      ‖Matrix.kaczmarzProjErrorOp blocks 1‖ ≠
        √(1 - (Matrix.kaczmarzNormOp blocks 1).minPosSingularValue ^ 2) := by
  let blocks : ∀ _ : Fin 0, Matrix (Fin 1) (Fin 1) ℝ := fun j ↦ Fin.elim0 j
  have hA0 : Matrix.kaczmarzStack blocks = 0 := by ext ⟨j, _⟩ _; exact Fin.elim0 j
  have hP0 : Matrix.kaczmarzRangeProj blocks = 0 := by
    rw [Matrix.kaczmarzRangeProj_def, hA0, Matrix.nullSpaceProj_zero, sub_self]
  have hB0 : Matrix.kaczmarzProjErrorOp blocks 1 = 0 := by
    rw [Matrix.kaczmarzProjErrorOp_def, hP0, Matrix.mul_zero]
  have hR0 : Matrix.kaczmarzNormOp blocks 1 = 0 := by
    rw [Matrix.kaczmarzNormOp_def, hA0, Matrix.mul_zero]
  refine ⟨blocks, fun _ ↦ ⟨0, by ext ⟨j, _⟩; exact Fin.elim0 j⟩,
    by rw [hA0, Matrix.rank_zero]; simp, hA0, ?_, ?_, ?_⟩
  · rw [hB0, norm_zero]
  · rw [hR0, Matrix.minPosSingularValue_zero]
  · rw [hB0, norm_zero, hR0, Matrix.minPosSingularValue_zero]; norm_num

section SpectralAndAccumulated
variable [Fintype ι] [LinearOrder ι] [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)] [Fintype n]
  (blocks : ∀ j : ι, Matrix (m j) n 𝕜)

/-- Accumulated data error `e^k = q̃_γ^k - q_γ^k` at outer iteration `k`. -/
noncomputable def kmDataError (γ : ℝ) (pTilde p : ∀ j : ι, m j → 𝕜) (k : ℕ) : n → 𝕜 :=
  kmIter blocks γ pTilde k - kmIter blocks γ p k

/-- Definitional expansion of `kmDataError`. -/
theorem kmDataError_def (γ : ℝ) (pTilde p : ∀ j : ι, m j → 𝕜) :
    kmDataError blocks γ pTilde p = fun k ↦ kmIter blocks γ pTilde k - kmIter blocks γ p k := by
  rfl

/-- Evaluation of `kmDataError` at iteration `k`. -/
@[simp, grind =]
theorem kmDataError_apply (γ : ℝ) (pTilde p : ∀ j : ι, m j → 𝕜) (k : ℕ) :
    kmDataError blocks γ pTilde p k = kmIter blocks γ pTilde k - kmIter blocks γ p k := by rfl

variable [DecidableEq n]

/-- Factored Gram identity `(B̃_γ)ᴴ * B̃_γ = (1 - R_γᴴ * R_γ) * P` for `0 < γ`. -/
theorem kaczmarzProjErrorOp_conjTranspose_mul_self_eq_one_sub_mul_proj {γ : ℝ} (hγ : 0 < γ) :
    (Matrix.kaczmarzProjErrorOp blocks γ)ᴴ * Matrix.kaczmarzProjErrorOp blocks γ =
      (1 - (Matrix.kaczmarzNormOp blocks γ)ᴴ * Matrix.kaczmarzNormOp blocks γ) *
        Matrix.kaczmarzRangeProj blocks := by
  rw [Matrix.kaczmarzProjErrorOp_conjTranspose_mul_self blocks hγ, Matrix.sub_mul, Matrix.one_mul]
  congr 1
  simp only [Matrix.kaczmarzNormOp_def, Matrix.mul_assoc, Matrix.kaczmarzStack_mul_rangeProj]

/-- Spectral contraction lemma for `B̃_γ`: when `0 < γ` and `Matrix.kaczmarzStack blocks ≠ 0`,
`0 < σ_γ ≤ 1` and `‖B̃_γ‖ = √(1 - σ_γ²)`. -/
theorem lemma_norm_B_tilde {γ : ℝ} (hγ : 0 < γ) (hA : Matrix.kaczmarzStack blocks ≠ 0) :
    let σ := (Matrix.kaczmarzNormOp blocks γ).minPosSingularValue
    0 < σ ∧ σ ≤ 1 ∧ ‖Matrix.kaczmarzProjErrorOp blocks γ‖ = √(1 - σ ^ 2) := by
  intro σ
  have hRne : Matrix.kaczmarzNormOp blocks γ ≠ 0 := fun hR0 ↦ by
    have hker := Matrix.ker_kaczmarzNormOp blocks hγ
    rw [hR0, map_zero, LinearMap.ker_zero] at hker
    exact hA ((Matrix.toEuclideanLin (m := Σ j, m j) (n := n) (𝕜 := 𝕜)).injective
      (by simpa using LinearMap.ker_eq_top.mp hker.symm))
  exact ⟨(Matrix.kaczmarzNormOp blocks γ).minPosSingularValue_pos_iff.mpr hRne,
    Matrix.minPosSingularValue_kaczmarzNormOp_le_one blocks hγ,
    Matrix.l2_opNorm_kaczmarzProjErrorOp_eq blocks hγ hA⟩

/-- Full-row-rank specialization of `lemma_norm_B_tilde` under `[Nonempty (Σ j, m j)]`. -/
theorem lemma_norm_B_tilde_of_surjective_mulVec [Nonempty (Σ j, m j)] {γ : ℝ} (hγ : 0 < γ)
    (hsurj : Function.Surjective (Matrix.kaczmarzStack blocks).mulVec) :
    let σ := (Matrix.kaczmarzNormOp blocks γ).minPosSingularValue
    0 < σ ∧ σ ≤ 1 ∧ ‖Matrix.kaczmarzProjErrorOp blocks γ‖ = √(1 - σ ^ 2) :=
  lemma_norm_B_tilde blocks hγ (kaczmarzStack_ne_zero_of_surjective_mulVec hsurj)

private lemma l2_opNorm_pow_le_of_matrix (M : Matrix n n 𝕜) (i : ℕ) : ‖M ^ i‖ ≤ ‖M‖ ^ i := by
  induction i with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simp [Matrix.toEuclideanLin]
  | succ i ih =>
    rw [pow_succ, pow_succ]
    exact (Matrix.l2_opNorm_mul (M ^ i) M).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg M))

/-- Exact noise-free residual formula `q_γ^k - q† = -(B̃_γ^k *ᵥ q†)` when `A` has full row rank
and `0 < γ`. -/
theorem kmIter_sub_minNormSolution_eq_neg_projErrorOp_pow {blocks : ∀ j : ι, Matrix (m j) n 𝕜}
    {γ : ℝ} (hγ : 0 < γ) (hsurj : Function.Surjective (Matrix.kaczmarzStack blocks).mulVec)
    (p : ∀ j : ι, m j → 𝕜) (k : ℕ) :
    kmIter blocks γ p k - minNormSolution blocks p =
      -((Matrix.kaczmarzProjErrorOp blocks γ ^ k) *ᵥ minNormSolution blocks p) := by
  set qStar := minNormSolution blocks p
  have hsol : ∀ j : ι, blocks j *ᵥ qStar = p j :=
    (minNormSolution_solves_and_minimal_of_surjective_mulVec hsurj p).1
  have hstep_fix : ∀ j : ι, Matrix.kaczmarzBlockStep (blocks j) γ (p j) qStar = qStar := fun j ↦ by
    rw [Matrix.kaczmarzBlockStep_def, hsol j, sub_self, Matrix.mulVec_zero, Matrix.mulVec_zero,
      add_zero]
  have hlist_fix : ∀ l : List ι, Matrix.kaczmarzListSweep blocks γ p l qStar = qStar := by
    intro l; induction l with
    | nil => rfl
    | cons j t ih => rw [Matrix.kaczmarzListSweep_def, List.foldl_cons, hstep_fix j]; exact ih
  have hsweep_fix : Matrix.kaczmarzCycleSweep blocks γ p qStar = qStar :=
    hlist_fix (Finset.univ.sort (· ≤ ·))
  have haff_fix := (Matrix.kaczmarzCycleSweep_eq blocks hγ p qStar).symm.trans hsweep_fix
  have hPq : Matrix.kaczmarzRangeProj blocks *ᵥ qStar = qStar :=
    kaczmarzRangeProj_mulVec_minNormSolution blocks p
  have hstep_proj : ∀ d : ℕ,
      Matrix.kaczmarzErrorOp blocks γ * Matrix.kaczmarzProjErrorOp blocks γ ^ d *
        Matrix.kaczmarzRangeProj blocks =
      Matrix.kaczmarzProjErrorOp blocks γ ^ (d + 1) := by
    intro d
    induction d with
    | zero => simp [Matrix.kaczmarzProjErrorOp_def]
    | succ d ihd =>
      have hcomm : Matrix.kaczmarzProjErrorOp blocks γ ^ d *
          Matrix.kaczmarzErrorOp blocks γ * Matrix.kaczmarzRangeProj blocks =
        Matrix.kaczmarzProjErrorOp blocks γ ^ d * Matrix.kaczmarzRangeProj blocks *
          Matrix.kaczmarzErrorOp blocks γ * Matrix.kaczmarzRangeProj blocks := by
        cases d with
        | zero =>
          simp [Matrix.kaczmarzRangeProj_mul_kaczmarzErrorOp,
            Matrix.kaczmarzProjErrorOp_def, Matrix.mul_assoc]
        | succ r =>
          rw [pow_succ, Matrix.kaczmarzProjErrorOp_def]
          simp only [Matrix.mul_assoc, Matrix.kaczmarzRangeProj_mul_self]
      calc Matrix.kaczmarzErrorOp blocks γ *
            Matrix.kaczmarzProjErrorOp blocks γ ^ (d + 1) * Matrix.kaczmarzRangeProj blocks
          = Matrix.kaczmarzErrorOp blocks γ *
              (Matrix.kaczmarzProjErrorOp blocks γ ^ d *
                Matrix.kaczmarzErrorOp blocks γ *
                Matrix.kaczmarzRangeProj blocks) *
              Matrix.kaczmarzRangeProj blocks := by
                rw [pow_succ, Matrix.kaczmarzProjErrorOp_def]
                simp only [Matrix.mul_assoc]
        _ = (Matrix.kaczmarzErrorOp blocks γ * Matrix.kaczmarzProjErrorOp blocks γ ^ d *
              Matrix.kaczmarzRangeProj blocks) *
              (Matrix.kaczmarzErrorOp blocks γ * Matrix.kaczmarzRangeProj blocks) := by
                rw [hcomm]
                simp only [Matrix.mul_assoc, Matrix.kaczmarzRangeProj_mul_self]
        _ = Matrix.kaczmarzProjErrorOp blocks γ ^ (d + 1 + 1) := by
              rw [ihd, ← Matrix.kaczmarzProjErrorOp_def, ← pow_succ]
  have hBP : ∀ i : ℕ, (Matrix.kaczmarzErrorOp blocks γ ^ i) *ᵥ qStar =
      (Matrix.kaczmarzProjErrorOp blocks γ ^ i) *ᵥ qStar := by
    intro i; induction i with
    | zero => simp
    | succ i ih =>
      calc (Matrix.kaczmarzErrorOp blocks γ ^ (i + 1)) *ᵥ qStar
          = Matrix.kaczmarzErrorOp blocks γ *ᵥ
              ((Matrix.kaczmarzErrorOp blocks γ ^ i) *ᵥ qStar) := by
                rw [pow_succ', ← Matrix.mulVec_mulVec]
        _ = Matrix.kaczmarzErrorOp blocks γ *ᵥ
              ((Matrix.kaczmarzProjErrorOp blocks γ ^ i) *ᵥ
                (Matrix.kaczmarzRangeProj blocks *ᵥ qStar)) := by
                rw [ih, hPq]
        _ = (Matrix.kaczmarzErrorOp blocks γ * Matrix.kaczmarzProjErrorOp blocks γ ^ i *
              Matrix.kaczmarzRangeProj blocks) *ᵥ qStar := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (Matrix.kaczmarzProjErrorOp blocks γ ^ (i + 1)) *ᵥ qStar := by
                rw [hstep_proj i]
  suffices hB : kmIter blocks γ p k - qStar = -((Matrix.kaczmarzErrorOp blocks γ ^ k) *ᵥ qStar) by
    rw [hB, hBP]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [kmIter_equivKM blocks hγ p k]
    have hsub : Matrix.kaczmarzErrorOp blocks γ *ᵥ kmIter blocks γ p k +
        (Matrix.kaczmarzStack blocks)ᴴ *ᵥ
          (Matrix.kaczmarzPrecondInv blocks γ *ᵥ fun idx ↦ p idx.1 idx.2) - qStar =
        Matrix.kaczmarzErrorOp blocks γ *ᵥ (kmIter blocks γ p k - qStar) := by
      conv_rhs => rw [Matrix.mulVec_sub]
      nth_rw 1 [← haff_fix]
      abel
    rw [hsub, ih, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← pow_succ']

/-- Quantitative geometric convergence bound `‖q_γ^k - q†‖₂ ≤ (1 - σ_γ²)^{k/2} ‖q†‖₂` for
noise-free full-row-rank systems (`0 < γ`). -/
theorem norm_kmIter_sub_minNormSolution_le [Nonempty (Σ j, m j)]
    {blocks : ∀ j : ι, Matrix (m j) n 𝕜} {γ : ℝ} (hγ : 0 < γ)
    (hsurj : Function.Surjective (Matrix.kaczmarzStack blocks).mulVec)
    (p : ∀ j : ι, m j → 𝕜) (k : ℕ) :
    let σ := (Matrix.kaczmarzNormOp blocks γ).minPosSingularValue
    ‖WithLp.toLp 2 (kmIter blocks γ p k - minNormSolution blocks p)‖ ≤
      (1 - σ ^ 2) ^ ((k : ℝ) / 2) * ‖WithLp.toLp 2 (minNormSolution blocks p)‖ := by
  intro σ
  obtain ⟨hσ_pos, hσ_le, hnorm_B⟩ := lemma_norm_B_tilde_of_surjective_mulVec blocks hγ hsurj
  have h1σ : 0 ≤ 1 - σ ^ 2 := by nlinarith
  have hpow_rpow : (√(1 - σ ^ 2)) ^ k = (1 - σ ^ 2) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1σ]; ring_nf
  rw [kmIter_sub_minNormSolution_eq_neg_projErrorOp_pow hγ hsurj p k, WithLp.toLp_neg, norm_neg]
  set Btilde := Matrix.kaczmarzProjErrorOp blocks γ
  set v := WithLp.toLp 2 (minNormSolution blocks p)
  have hle := (Btilde ^ k).l2_opNorm_mulVec v
  change ‖WithLp.toLp 2 ((Btilde ^ k) *ᵥ minNormSolution blocks p)‖ ≤ ‖Btilde ^ k‖ * ‖v‖ at hle
  calc ‖WithLp.toLp 2 ((Btilde ^ k) *ᵥ minNormSolution blocks p)‖
      ≤ ‖Btilde ^ k‖ * ‖v‖ := hle
    _ ≤ ‖Btilde‖ ^ k * ‖v‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_pow_le_of_matrix Btilde k) (norm_nonneg v)
    _ = (1 - σ ^ 2) ^ ((k : ℝ) / 2) * ‖v‖ := by rw [hnorm_B, hpow_rpow]

omit [DecidableEq n] in
/-- Noise-free convergence `q_γ^k → q†` as `k → ∞` for full-row-rank systems (`0 < γ`). -/
theorem kmIter_tendsto_minNormSolution [Nonempty (Σ j, m j)]
    {blocks : ∀ j : ι, Matrix (m j) n 𝕜} {γ : ℝ} (hγ : 0 < γ)
    (hsurj : Function.Surjective (Matrix.kaczmarzStack blocks).mulVec)
    (p : ∀ j : ι, m j → 𝕜) :
    Tendsto (fun k ↦ WithLp.toLp 2 (kmIter blocks γ p k)) atTop
      (𝓝 (WithLp.toLp 2 (minNormSolution blocks p))) := by
  classical
  rw [tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨hσ_pos, hσ_le, _⟩ := lemma_norm_B_tilde_of_surjective_mulVec blocks hγ hsurj
  set σ := (Matrix.kaczmarzNormOp blocks γ).minPosSingularValue
  have h1σ : 0 ≤ 1 - σ ^ 2 := by nlinarith
  have hr_lt : √(1 - σ ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]; nlinarith
  have htend : Tendsto (fun k : ℕ ↦ (√(1 - σ ^ 2)) ^ k *
      ‖WithLp.toLp 2 (minNormSolution blocks p)‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hr_lt).mul_const
      ‖WithLp.toLp 2 (minNormSolution blocks p)‖
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) htend
  have hpow_rpow : (√(1 - σ ^ 2)) ^ k = (1 - σ ^ 2) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1σ]; ring_nf
  rw [← WithLp.toLp_sub, hpow_rpow]
  exact norm_kmIter_sub_minNormSolution_le hγ hsurj p k

/-- One-step affine error recurrence `e^{k+1} = B_γ *ᵥ e^k + Aᴴ *ᵥ (M_γ *ᵥ (p̃ - p))`. -/
theorem kmDataError_succ {γ : ℝ} (hγ : 0 < γ) (pTilde p : ∀ j : ι, m j → 𝕜) (k : ℕ) :
    kmDataError blocks γ pTilde p (k + 1) =
      Matrix.kaczmarzErrorOp blocks γ *ᵥ kmDataError blocks γ pTilde p k +
        (Matrix.kaczmarzStack blocks)ᴴ *ᵥ (Matrix.kaczmarzPrecondInv blocks γ *ᵥ
          fun idx ↦ pTilde idx.1 idx.2 - p idx.1 idx.2) := by
  rw [kmDataError_apply, kmDataError_apply, kmIter_equivKM blocks hγ pTilde k,
    kmIter_equivKM blocks hγ p k, Matrix.mulVec_sub]
  have hdiff : (Matrix.kaczmarzStack blocks)ᴴ *ᵥ
        (Matrix.kaczmarzPrecondInv blocks γ *ᵥ fun idx ↦ pTilde idx.1 idx.2) -
      (Matrix.kaczmarzStack blocks)ᴴ *ᵥ
        (Matrix.kaczmarzPrecondInv blocks γ *ᵥ fun idx ↦ p idx.1 idx.2) =
      (Matrix.kaczmarzStack blocks)ᴴ *ᵥ (Matrix.kaczmarzPrecondInv blocks γ *ᵥ
        fun idx ↦ pTilde idx.1 idx.2 - p idx.1 idx.2) := by
    rw [← Matrix.mulVec_sub, ← Matrix.mulVec_sub]; rfl
  rw [← hdiff]; abel

/-- Projected geometric-sum identity `e^k = ∑_{i < k} B̃_γ^i *ᵥ (Aᴴ *ᵥ (M_γ *ᵥ (p̃ - p)))`. -/
theorem kmDataError_eq_sum_projErrorOp {γ : ℝ} (hγ : 0 < γ)
    (pTilde p : ∀ j : ι, m j → 𝕜) (k : ℕ) :
    kmDataError blocks γ pTilde p k =
      ∑ i ∈ Finset.range k, (Matrix.kaczmarzProjErrorOp blocks γ ^ i) *ᵥ
        ((Matrix.kaczmarzStack blocks)ᴴ *ᵥ (Matrix.kaczmarzPrecondInv blocks γ *ᵥ
          fun idx ↦ pTilde idx.1 idx.2 - p idx.1 idx.2)) := by
  rw [kmDataError_apply, kmIter_eq_kaczmarzIter, kmIter_eq_kaczmarzIter]
  exact Matrix.kaczmarzIter_sub_eq blocks hγ pTilde p 0 k

/-- Spectral operator-norm bound on `S_γ^k = ∑_{i < k} B̃_γ^i`. -/
theorem l2_opNorm_sum_kaczmarzProjErrorOp_pow_le {γ : ℝ} (hγ : 0 < γ)
    (hA : Matrix.kaczmarzStack blocks ≠ 0) (k : ℕ) :
    let σ := (Matrix.kaczmarzNormOp blocks γ).minPosSingularValue
    ‖∑ i ∈ Finset.range k, Matrix.kaczmarzProjErrorOp blocks γ ^ i‖ ≤
      (1 - (1 - σ ^ 2) ^ ((k : ℝ) / 2)) / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2)) := by
  intro σ; obtain ⟨hσ_pos, hσ_le, hnorm_B⟩ := lemma_norm_B_tilde blocks hγ hA
  set Btilde := Matrix.kaczmarzProjErrorOp blocks γ
  have h1σ : 0 ≤ 1 - σ ^ 2 := by nlinarith [hσ_pos, hσ_le]
  have hB_lt_one : ‖Btilde‖ < 1 := by
    rw [hnorm_B, Real.sqrt_lt' one_pos, one_pow]; nlinarith [hσ_pos, hσ_le]
  have hpow_rpow : (√(1 - σ ^ 2)) ^ k = (1 - σ ^ 2) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1σ]; ring_nf
  calc ‖∑ i ∈ Finset.range k, Btilde ^ i‖
      ≤ ∑ i ∈ Finset.range k, ‖Btilde ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range k, ‖Btilde‖ ^ i :=
        Finset.sum_le_sum fun i _ ↦ l2_opNorm_pow_le_of_matrix Btilde i
    _ = (1 - ‖Btilde‖ ^ k) / (1 - ‖Btilde‖) := by
        rw [geom_sum_eq hB_lt_one.ne k, ← neg_div_neg_eq, neg_sub, neg_sub]
    _ = (1 - (1 - σ ^ 2) ^ ((k : ℝ) / 2)) / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2)) := by
        rw [hnorm_B, hpow_rpow, Real.sqrt_eq_rpow]

/-- Accumulated data-error bound for the regularized block Kaczmarz iteration. -/
theorem theorem_accumulated_error {γ : ℝ} (hγ : 0 < γ) (hA : Matrix.kaczmarzStack blocks ≠ 0)
    (pTilde p : ∀ j : ι, m j → 𝕜) (k : ℕ) :
    let σ := (Matrix.kaczmarzNormOp blocks γ).minPosSingularValue
    ‖WithLp.toLp 2 (kmDataError blocks γ pTilde p k)‖ ≤
      ((1 - (1 - σ ^ 2) ^ ((k : ℝ) / 2)) / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2))) *
        ‖WithLp.toLp 2 ((Matrix.kaczmarzStack blocks)ᴴ *ᵥ (Matrix.kaczmarzPrecondInv blocks γ *ᵥ
          fun idx ↦ pTilde idx.1 idx.2 - p idx.1 idx.2))‖ := by
  intro σ; rw [kmDataError_apply, kmIter_eq_kaczmarzIter, kmIter_eq_kaczmarzIter]
  exact Matrix.norm_kaczmarzIter_sub_le blocks hγ hA pTilde p 0 k

/-- Full-row-rank specialization of `theorem_accumulated_error` under `[Nonempty (Σ j, m j)]`. -/
theorem theorem_accumulated_error_of_surjective_mulVec [Nonempty (Σ j, m j)] {γ : ℝ} (hγ : 0 < γ)
    (hsurj : Function.Surjective (Matrix.kaczmarzStack blocks).mulVec)
    (pTilde p : ∀ j : ι, m j → 𝕜) (k : ℕ) :
    let σ := (Matrix.kaczmarzNormOp blocks γ).minPosSingularValue
    ‖WithLp.toLp 2 (kmDataError blocks γ pTilde p k)‖ ≤
      ((1 - (1 - σ ^ 2) ^ ((k : ℝ) / 2)) / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2))) *
        ‖WithLp.toLp 2 ((Matrix.kaczmarzStack blocks)ᴴ *ᵥ (Matrix.kaczmarzPrecondInv blocks γ *ᵥ
          fun idx ↦ pTilde idx.1 idx.2 - p idx.1 idx.2))‖ := by
  exact theorem_accumulated_error blocks hγ
    (kaczmarzStack_ne_zero_of_surjective_mulVec hsurj) pTilde p k

/-- Two-regime accumulated error bounds (linear growth for `2 ≤ k ≤ 2 σ_γ⁻²` and uniform
saturation for `k > 2 σ_γ⁻²` and all `k : ℕ`). -/
theorem corollary_error_regimes {γ : ℝ} (hγ : 0 < γ) (hA : Matrix.kaczmarzStack blocks ≠ 0)
    (pTilde p : ∀ j : ι, m j → 𝕜) (k : ℕ) :
    let σ := (Matrix.kaczmarzNormOp blocks γ).minPosSingularValue
    let δ := ‖WithLp.toLp 2 ((Matrix.kaczmarzStack blocks)ᴴ *ᵥ
      (Matrix.kaczmarzPrecondInv blocks γ *ᵥ fun idx ↦ pTilde idx.1 idx.2 - p idx.1 idx.2))‖
    ((2 ≤ k ∧ (k : ℝ) ≤ 2 * (σ ^ 2)⁻¹) →
      ‖WithLp.toLp 2 (kmDataError blocks γ pTilde p k)‖ ≤
        (δ * σ ^ 2 / (2 * (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2)))) * (k : ℝ) ∧
      (δ * σ ^ 2 / (2 * (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2)))) * (k : ℝ) ≤
        δ / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2))) ∧
    (2 * (σ ^ 2)⁻¹ < (k : ℝ) → ‖WithLp.toLp 2 (kmDataError blocks γ pTilde p k)‖ ≤
      δ / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2))) ∧
    ‖WithLp.toLp 2 (kmDataError blocks γ pTilde p k)‖ ≤ δ / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2)) := by
  intro σ δ
  have hsat : ‖WithLp.toLp 2 (kmDataError blocks γ pTilde p k)‖ ≤
      δ / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2)) := by
    simpa [kmDataError_apply, kmIter_eq_kaczmarzIter, δ, σ, div_eq_mul_inv, mul_comm] using
      Matrix.norm_kaczmarzIter_sub_le_saturating blocks hγ hA pTilde p 0 k
  refine ⟨fun ⟨hk2, hk_le⟩ ↦ ?_, fun _ ↦ hsat, hsat⟩
  have hk_div : (k : ℝ) ≤ 2 / σ ^ 2 := by rwa [div_eq_mul_inv]
  obtain ⟨hlin, hcmp⟩ := Matrix.norm_kaczmarzIter_sub_le_linear blocks hγ hA pTilde p 0 hk2
  refine ⟨?_, ?_⟩
  · rw [kmDataError_apply, kmIter_eq_kaczmarzIter, kmIter_eq_kaczmarzIter]
    exact hlin.trans_eq (by dsimp only [δ, σ]; ring)
  calc (δ * σ ^ 2 / (2 * (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2)))) * (k : ℝ)
      = ((k : ℝ) * σ ^ 2 / (2 * (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2)))) * δ := by ring
    _ ≤ (1 / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2))) * δ := hcmp hk_div
    _ = δ / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2)) := by ring

/-- Full-row-rank specialization of `corollary_error_regimes` under `[Nonempty (Σ j, m j)]`. -/
theorem corollary_error_regimes_of_surjective_mulVec [Nonempty (Σ j, m j)] {γ : ℝ} (hγ : 0 < γ)
    (hsurj : Function.Surjective (Matrix.kaczmarzStack blocks).mulVec)
    (pTilde p : ∀ j : ι, m j → 𝕜) (k : ℕ) :
    let σ := (Matrix.kaczmarzNormOp blocks γ).minPosSingularValue
    let δ := ‖WithLp.toLp 2 ((Matrix.kaczmarzStack blocks)ᴴ *ᵥ
      (Matrix.kaczmarzPrecondInv blocks γ *ᵥ fun idx ↦ pTilde idx.1 idx.2 - p idx.1 idx.2))‖
    ((2 ≤ k ∧ (k : ℝ) ≤ 2 * (σ ^ 2)⁻¹) →
      ‖WithLp.toLp 2 (kmDataError blocks γ pTilde p k)‖ ≤
        (δ * σ ^ 2 / (2 * (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2)))) * (k : ℝ) ∧
      (δ * σ ^ 2 / (2 * (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2)))) * (k : ℝ) ≤
        δ / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2))) ∧
    (2 * (σ ^ 2)⁻¹ < (k : ℝ) → ‖WithLp.toLp 2 (kmDataError blocks γ pTilde p k)‖ ≤
      δ / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2))) ∧
    ‖WithLp.toLp 2 (kmDataError blocks γ pTilde p k)‖ ≤ δ / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2)) := by
  exact corollary_error_regimes blocks hγ
    (kaczmarzStack_ne_zero_of_surjective_mulVec hsurj) pTilde p k
end SpectralAndAccumulated

/-- Monotonicity in `k` of the linear-regime upper bound when `0 < σ` and `0 ≤ δ`. -/
theorem monotone_linear_error_bound {σ δ : ℝ} (hσ_pos : 0 < σ) (hδ : 0 ≤ δ) :
    Monotone (fun k : ℕ ↦ (δ * σ ^ 2 / (2 * (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2)))) * (k : ℝ)) := by
  intro k₁ k₂ hk
  have hdenom : 0 < 1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, sub_pos, Real.sqrt_lt' one_pos, one_pow]
    nlinarith [sq_pos_of_pos hσ_pos]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk)
    (div_nonneg (mul_nonneg hδ (sq_nonneg σ)) (mul_nonneg zero_le_two hdenom.le))

/-- Strict monotonicity in `k` of the linear-regime upper bound when `0 < σ` and `0 < δ`. -/
theorem strictMono_linear_error_bound {σ δ : ℝ} (hσ_pos : 0 < σ) (hδ : 0 < δ) :
    StrictMono (fun k : ℕ ↦ (δ * σ ^ 2 / (2 * (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2)))) * (k : ℝ)) := by
  intro k₁ k₂ hk
  have hdenom : 0 < 1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, sub_pos, Real.sqrt_lt' one_pos, one_pow]
    nlinarith [sq_pos_of_pos hσ_pos]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hk)
    (div_pos (mul_pos hδ (sq_pos_of_pos hσ_pos)) (mul_pos zero_lt_two hdenom))
end ErrorAnalysis

end Papers.arxiv_2303_16953
