module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juncai He, Xinliang Liu, Jinchao Xu, "MgNO:
   Efficient Parameterization of Linear Operators via Multigrid", arXiv:2310.19809 (v1),
   https://arxiv.org/abs/2310.19809v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19809.MultigridConvergence
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D

/-!
# Courant P₁ Dirichlet Poisson Multigrid Example (`arXiv:2310.19809v1`)

This module formalizes the Courant piecewise-linear finite-element Dirichlet Poisson multigrid
example, proving its exact 2D finite-difference matrix equivalence, discrete `L²(Ω)` energy-norm
identity, damped Richardson smoother polynomial factorization and contraction, restriction and
prolongation adjointness, prolongation injectivity, exact Galerkin coarse-grid relation
`R * A_f * P = A_c`, arbitrary-depth multilevel V-cycle preconditioner equivalence and contraction,
and quantitative `49 / 64` contraction rate on the two-level `3 × 3 → 1 × 1` hierarchy for
Juncai He, Xinliang Liu, and Jinchao Xu, *MgNO: Efficient Parameterization of Linear Operators via
Multigrid* (`arXiv:2310.19809v1`), under standard Lean axioms.

## Main declarations

- **Dirichlet Poisson matrix, SPD structure, and discrete `L²(Ω)` energy norm**:
  `Papers.arxiv_2310_19809.dirichletPoissonMatrix`, `Papers.arxiv_2310_19809.gridIdxUnitEquiv`,
  `Papers.arxiv_2310_19809.reindex_dirichletPoissonMatrix`,
  `Papers.arxiv_2310_19809.isSymm_dirichletPoissonMatrix`,
  `Papers.arxiv_2310_19809.posDef_dirichletPoissonMatrix`,
  `Papers.arxiv_2310_19809.inner_dirichletLaplacian2DCLM_eq_energyNorm_sq`.
- **Algebraic factorization and `A`-energy contraction of damped Richardson smoothing**:
  `Papers.arxiv_2310_19809.identityKernel2D`,
  `Papers.arxiv_2310_19809.richardsonSmootherMatrix`,
  `Papers.arxiv_2310_19809.one_sub_richardsonSmootherMatrix_mul_eq_sq`,
  `Papers.arxiv_2310_19809.dirichletMinEig`,
  `Papers.arxiv_2310_19809.energyQuad_richardsonSmoother_error_le`.
- **Courant P₁ transfer operators, adjointness, injectivity, and exact Galerkin identity**:
  `Papers.arxiv_2310_19809.courantRestrictLM`, `Papers.arxiv_2310_19809.courantProlongLM`,
  `Papers.arxiv_2310_19809.courantRestrictMatrix_eq_transpose`,
  `Papers.arxiv_2310_19809.courantProlongMatrix_mulVec_injective`,
  `Papers.arxiv_2310_19809.amgCoarseMatrix_courant_dirichletPoissonMatrix`.
- **Arbitrary-depth Courant P₁ V-cycle hierarchy, contraction, and two-level `49 / 64` bound**:
  `Papers.arxiv_2310_19809.dirichletGridDim`, `Papers.arxiv_2310_19809.dirichletPoissonVCycle`,
  `Papers.arxiv_2310_19809.dirichletPoissonMatrixHierarchy`,
  `Papers.arxiv_2310_19809.reindex_dirichletPoissonVCycle_matrix_eq_precond`,
  `Papers.arxiv_2310_19809.energyQuad_dirichletPoissonMatrixHierarchy_error_le`,
  `Papers.arxiv_2310_19809.energyNorm_sub_dirichletPoissonVCycle_iterSolve_zero_le`,
  `Papers.arxiv_2310_19809.dirichletTwoLevel_rate_le_49_div_64`,
  `Papers.arxiv_2310_19809.energyNorm_sub_dirichletPoissonTwoLevelVCycle_iterSolve_le`.

## Source correspondence

- `Appendix_Approx.tex` (Section C `\label{sec:app:approximate}`,
  lines 129--174) and `NOwNeuron.tex` (Section 3.1, lines 137--144).
-/

public section

namespace Papers.arxiv_2310_19809

open scoped InnerProductSpace Matrix

/-! ### 1. Exact 2D Dirichlet Laplacian Matrix and Discrete `L²(Ω)` Energy Norm -/

section DirichletMatrix

private theorem matrix_eq_of_mulVec_eq {I J : Type*} [Fintype J]
    {M N : Matrix I J ℝ} (h : ∀ v : J → ℝ, M *ᵥ v = N *ᵥ v) : M = N := by
  classical
  ext i j
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun (h (Pi.single j 1)) i

private theorem reindex_mulVec_apply {I₁ I₂ J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    (eI : I₁ ≃ I₂) (eJ : J₁ ≃ J₂) (M : Matrix I₁ J₁ ℝ) (v : J₂ → ℝ) (i : I₂) :
    (Matrix.reindex eI eJ M *ᵥ v) i = (M *ᵥ (v ∘ eJ)) (eI.symm i) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  exact Fintype.sum_equiv eJ.symm _ _ fun j ↦ by simp

private theorem reindex_mul {I₁ I₂ J₁ J₂ K₁ K₂ : Type*} [Fintype J₁] [Fintype J₂]
    (eI : I₁ ≃ I₂) (eJ : J₁ ≃ J₂) (eK : K₁ ≃ K₂)
    (M : Matrix I₁ J₁ ℝ) (N : Matrix J₁ K₁ ℝ) :
    Matrix.reindex eI eK (M * N) = Matrix.reindex eI eJ M * Matrix.reindex eJ eK N := by
  simp only [Matrix.reindex_apply]
  exact (Matrix.submatrix_mul_equiv M N eI.symm eJ.symm eK.symm).symm

private theorem reindex_add {I₁ I₂ J₁ J₂ : Type*} (eI : I₁ ≃ I₂) (eJ : J₁ ≃ J₂)
    (M N : Matrix I₁ J₁ ℝ) :
    Matrix.reindex eI eJ (M + N) = Matrix.reindex eI eJ M + Matrix.reindex eI eJ N := by
  ext; simp

private theorem reindex_sub {I₁ I₂ J₁ J₂ : Type*} (eI : I₁ ≃ I₂) (eJ : J₁ ≃ J₂)
    (M N : Matrix I₁ J₁ ℝ) :
    Matrix.reindex eI eJ (M - N) = Matrix.reindex eI eJ M - Matrix.reindex eI eJ N := by
  ext; simp

private theorem reindex_one {I₁ I₂ : Type*} [DecidableEq I₁] [DecidableEq I₂] (e : I₁ ≃ I₂) :
    Matrix.reindex e e (1 : Matrix I₁ I₁ ℝ) = 1 := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_one_equiv]

private theorem reindex_one_sub_mul {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] (e : I₁ ≃ I₂) (M N : Matrix I₁ I₁ ℝ) :
    Matrix.reindex e e (1 - M * N) = 1 - Matrix.reindex e e M * Matrix.reindex e e N := by
  rw [reindex_sub, reindex_one, reindex_mul e e e]

private theorem dotProduct_comp_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (u v : J → ℝ) : dotProduct (u ∘ e) (v ∘ e) = dotProduct u v := by
  simp only [dotProduct, Function.comp_apply]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private theorem energyQuad_reindex {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (e : I₁ ≃ I₂) (A : Matrix I₁ I₁ ℝ) (v : I₂ → ℝ) :
    Matrix.energyQuad (Matrix.reindex e e A) v = Matrix.energyQuad A (v ∘ e) := by
  rw [Matrix.energyQuad_apply, Matrix.energyQuad_apply]
  have hm : Matrix.reindex e e A *ᵥ v = (A *ᵥ (v ∘ e)) ∘ e.symm :=
    funext fun i ↦ reindex_mulVec_apply e e A v i
  have hd := dotProduct_comp_equiv e.symm (v ∘ e) (A *ᵥ (v ∘ e))
  have hv : (v ∘ e) ∘ e.symm = v := funext fun i ↦ by simp
  rw [hv, ← hm] at hd
  exact hd

private theorem energyQuad_reindex_error_eq {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] (e : I₁ ≃ I₂) (W A : Matrix I₁ I₁ ℝ) (x : I₂ → ℝ) :
    Matrix.energyQuad (Matrix.reindex e e A)
      ((1 - Matrix.reindex e e W * Matrix.reindex e e A) *ᵥ x) =
      Matrix.energyQuad A ((1 - W * A) *ᵥ (x ∘ e)) := by
  rw [← reindex_one_sub_mul e W A]
  have hm : Matrix.reindex e e (1 - W * A) *ᵥ x = ((1 - W * A) *ᵥ (x ∘ e)) ∘ e.symm :=
    funext fun i ↦ reindex_mulVec_apply e e (1 - W * A) x i
  rw [hm, energyQuad_reindex]; congr 1; ext idx; simp

private theorem padGrid2D_dirichlet_outside_zero {h w c : ℕ} (u : Grid2D h w c)
    (r s : ℤ) (k : Fin c) (hout : r < 0 ∨ (h : ℤ) ≤ r ∨ s < 0 ∨ (w : ℤ) ≤ s) :
    padGrid2D .dirichlet u r s k = 0 := by
  rw [padGrid2D_dirichlet_eq]
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem dite_succ_lt_eq {d : ℕ} (i : Fin d) (f : Fin d → ℝ) :
    (if hr : 0 ≤ (i.1 : ℤ) + 1 ∧ (i.1 : ℤ) + 1 < d then
      f ⟨((i.1 : ℤ) + 1).toNat, by omega⟩ else 0) =
      if h : i.1 + 1 < d then f ⟨i.1 + 1, h⟩ else 0 := by
  by_cases h : i.1 + 1 < d
  · rw [dite_eq_left (by omega), dite_eq_left h]; congr 1
  · rw [dite_eq_right (by omega), dite_eq_right h]

private theorem dite_sub_one_pos_eq {d : ℕ} (i : Fin d) (f : Fin d → ℝ) :
    (if hr : 0 ≤ (i.1 : ℤ) - 1 ∧ (i.1 : ℤ) - 1 < d then
      f ⟨((i.1 : ℤ) - 1).toNat, by omega⟩ else 0) =
      if h : 0 < i.1 then f ⟨i.1 - 1, by omega⟩ else 0 := by
  by_cases h : 0 < i.1
  · rw [dite_eq_left (by omega), dite_eq_left h]; congr 1; ext; dsimp; omega
  · rw [dite_eq_right (by omega), dite_eq_right h]

/-- Flattened matrix representation of the single-channel 2D Dirichlet 5-point Poisson convolution
`conv2D .dirichlet dirichletPoissonKernel2D` on `Grid2D d d 1`. -/
noncomputable def dirichletPoissonMatrix (d : ℕ) : Matrix (GridIdx d d 1) (GridIdx d d 1) ℝ :=
  grid2DLinToMatrix (conv2DLM .dirichlet dirichletPoissonKernel2D)

theorem dirichletPoissonMatrix_def (d : ℕ) :
    dirichletPoissonMatrix d =
      grid2DLinToMatrix (conv2DLM .dirichlet dirichletPoissonKernel2D) := by rfl

@[simp] theorem dirichletPoissonMatrix_mulVec (d : ℕ) (u : Grid2D d d 1) :
    dirichletPoissonMatrix d *ᵥ grid2DFlatEquiv d d 1 u =
      grid2DFlatEquiv d d 1 (conv2D .dirichlet dirichletPoissonKernel2D u) := by
  rw [dirichletPoissonMatrix_def, grid2DLinToMatrix_mulVec, conv2DLM_apply]

/-- Canonical equivalence identifying single-channel flattened indices `GridIdx d d 1` with
spatial grid coordinates `Fin d × Fin d`. -/
def gridIdxUnitEquiv (d : ℕ) : GridIdx d d 1 ≃ Fin d × Fin d where
  toFun idx := idx.1
  invFun p := (p, 0)
  left_inv idx := by rcases idx with ⟨p, k⟩; exact Prod.ext rfl (Subsingleton.elim 0 k)
  right_inv _ := rfl

@[simp] theorem gridIdxUnitEquiv_apply (d : ℕ) (idx : GridIdx d d 1) :
    gridIdxUnitEquiv d idx = idx.1 := by rfl

@[simp] theorem gridIdxUnitEquiv_symm_apply (d : ℕ) (p : Fin d × Fin d) :
    (gridIdxUnitEquiv d).symm p = (p, 0) := by rfl

private theorem gridIdx_eta {d : ℕ} (idx : GridIdx d d 1) : (idx.1, (0 : Fin 1)) = idx := by
  rcases idx with ⟨p, k⟩; exact Prod.ext rfl (Subsingleton.elim 0 k)

/-- Pointwise equivalence between single-channel Dirichlet 5-point convolution
`conv2D .dirichlet dirichletPoissonKernel2D` and the unit-spacing finite-difference Dirichlet
Laplacian stencil `NumericalAnalysis.dirichletLaplacian2DApply d d 1 1`. -/
theorem conv2D_dirichletPoissonKernel2D_apply (d : ℕ) (u : Grid2D d d 1) (p : Fin d × Fin d) :
    conv2D .dirichlet dirichletPoissonKernel2D u p 0 =
      NumericalAnalysis.dirichletLaplacian2DApply d d 1 1 (fun q ↦ u q 0) p := by
  rcases p with ⟨i, j⟩
  rw [conv2D_apply]
  simp only [Fin.sum_univ_three, Fin.sum_univ_one, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, dirichletPoissonKernel2D_apply, zero_mul,
    zero_add, add_zero]
  have hi_in : 0 ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) < d := by omega
  have hj_in : 0 ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) < d := by omega
  rw [show (i.1 : ℤ) + 1 - 1 = (i.1 : ℤ) by ring, show (j.1 : ℤ) + 1 - 1 = (j.1 : ℤ) by ring,
    show (i.1 : ℤ) + 2 - 1 = (i.1 : ℤ) + 1 by ring, show (j.1 : ℤ) + 2 - 1 = (j.1 : ℤ) + 1 by ring,
    padGrid2D_interior .dirichlet u i j 0,
    padGrid2D_dirichlet_eq u ((i.1 : ℤ) - 1) (j.1 : ℤ) 0,
    padGrid2D_dirichlet_eq u ((i.1 : ℤ) + 1) (j.1 : ℤ) 0,
    padGrid2D_dirichlet_eq u (i.1 : ℤ) ((j.1 : ℤ) - 1) 0,
    padGrid2D_dirichlet_eq u (i.1 : ℤ) ((j.1 : ℤ) + 1) 0]
  simp only [dite_eq_left hi_in, dite_eq_left hj_in, Int.toNat_natCast, Fin.eta]
  rw [dite_sub_one_pos_eq i (fun i' ↦ u (i', j) 0), dite_succ_lt_eq i (fun i' ↦ u (i', j) 0),
    dite_sub_one_pos_eq j (fun j' ↦ u (i, j') 0), dite_succ_lt_eq j (fun j' ↦ u (i, j') 0),
    NumericalAnalysis.dirichletLaplacian2DApply_def]; ring

/-- Reindexing `dirichletPoissonMatrix d` along `gridIdxUnitEquiv d` yields
`NumericalAnalysis.dirichletLaplacian2DMatrix d d 1 1` entry-by-entry. -/
theorem reindex_dirichletPoissonMatrix (d : ℕ) :
    Matrix.reindex (gridIdxUnitEquiv d) (gridIdxUnitEquiv d) (dirichletPoissonMatrix d) =
      NumericalAnalysis.dirichletLaplacian2DMatrix d d 1 1 := by
  refine matrix_eq_of_mulVec_eq fun v ↦ ?_
  ext p
  rw [reindex_mulVec_apply,
    NumericalAnalysis.mulVec_dirichletLaplacian2DMatrix_eq_dirichletLaplacian2DApply]
  let u : Grid2D d d 1 := fun q _ ↦ v q
  have hv : v ∘ gridIdxUnitEquiv d = grid2DFlatEquiv d d 1 u := by ext ⟨q, k⟩; simp [u]
  rw [hv, dirichletPoissonMatrix_mulVec, gridIdxUnitEquiv_symm_apply, grid2DFlatEquiv_apply,
    conv2D_dirichletPoissonKernel2D_apply]

/-- Expresses `dirichletPoissonMatrix d` as the `gridIdxUnitEquiv d`-reindexing of
`NumericalAnalysis.dirichletLaplacian2DMatrix d d 1 1`. -/
theorem dirichletPoissonMatrix_eq_reindex (d : ℕ) :
    dirichletPoissonMatrix d =
      Matrix.reindex (gridIdxUnitEquiv d).symm (gridIdxUnitEquiv d).symm
        (NumericalAnalysis.dirichletLaplacian2DMatrix d d 1 1) := by
  rw [← reindex_dirichletPoissonMatrix d]; ext i j; simp [gridIdx_eta i, gridIdx_eta j]

private theorem energyQuad_dirichletPoissonMatrix_eq_laplacian2D (d : ℕ)
    (x : GridIdx d d 1 → ℝ) :
    Matrix.energyQuad (dirichletPoissonMatrix d) x =
      Matrix.energyQuad (NumericalAnalysis.dirichletLaplacian2DMatrix d d 1 1)
        (x ∘ (gridIdxUnitEquiv d).symm) ∧
      dotProduct x x =
        dotProduct (x ∘ (gridIdxUnitEquiv d).symm) (x ∘ (gridIdxUnitEquiv d).symm) := by
  refine ⟨?_, (dotProduct_comp_equiv (gridIdxUnitEquiv d).symm x x).symm⟩
  rw [dirichletPoissonMatrix_eq_reindex d]
  exact energyQuad_reindex (gridIdxUnitEquiv d).symm
    (NumericalAnalysis.dirichletLaplacian2DMatrix d d 1 1) x

/-- `dirichletPoissonMatrix d` is symmetric for every spatial dimension `d : ℕ`. -/
theorem isSymm_dirichletPoissonMatrix (d : ℕ) : (dirichletPoissonMatrix d).IsSymm := by
  rw [Matrix.IsSymm, dirichletPoissonMatrix_eq_reindex d, Matrix.transpose_reindex,
    (NumericalAnalysis.isSymm_dirichletLaplacian2DMatrix d d 1 1).eq]

/-- `dirichletPoissonMatrix d` is symmetric positive definite for every `d : ℕ`. -/
theorem posDef_dirichletPoissonMatrix (d : ℕ) : (dirichletPoissonMatrix d).PosDef := by
  have hpd := NumericalAnalysis.posDef_dirichletLaplacian2DMatrix d d one_ne_zero one_ne_zero
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_dirichletPoissonMatrix d)) fun x hx ↦ ?_
  rw [star_trivial, ← Matrix.energyQuad_apply,
    (energyQuad_dirichletPoissonMatrix_eq_laplacian2D d x).1]
  refine hpd.energyQuad_pos fun hy0 ↦ hx ?_
  ext idx; simpa [gridIdx_eta idx] using congrFun hy0 (gridIdxUnitEquiv d idx)

/-- Uniform mesh size `h = 1 / (d + 1)` on `(0, 1)²` with `d × d` interior Dirichlet nodes. -/
noncomputable def dirichletMeshSize (d : ℕ) : ℝ := 1 / ((d : ℝ) + 1)

theorem dirichletMeshSize_def (d : ℕ) : dirichletMeshSize d = 1 / ((d : ℝ) + 1) := by rfl

theorem dirichletMeshSize_pos (d : ℕ) : 0 < dirichletMeshSize d := by
  rw [dirichletMeshSize_def]; positivity

theorem dirichletMeshArea_pos (d : ℕ) : 0 < dirichletMeshSize d * dirichletMeshSize d :=
  mul_pos (dirichletMeshSize_pos d) (dirichletMeshSize_pos d)

/-- Canonical `Fact` witness of positive cell area `h * h` for `h = dirichletMeshSize d`. -/
theorem fact_dirichletMeshArea_pos (d : ℕ) :
    Fact (0 < dirichletMeshSize d * dirichletMeshSize d) := ⟨dirichletMeshArea_pos d⟩

/-- Exact discrete `L²(Ω)` energy-norm identity for any positive square mesh spacing `h`: the
weighted `DiscreteL2Space` inner product `⟪u_L2, (-Δ_h) u_L2⟫` equals the Frobenius pairing
`grid2DInner u (conv2D .dirichlet dirichletPoissonKernel2D u)` and the squared `A`-energy norm
`(dirichletPoissonMatrix d).energyNorm (WithLp.toLp 2 (grid2DFlatEquiv d d 1 u)) ^ 2`. -/
theorem inner_dirichletLaplacian2DCLM_eq_grid2DInner (d : ℕ) (h : ℝ) [Fact (0 < h * h)]
    (u : Grid2D d d 1) :
    let u_L2 : NumericalAnalysis.DiscreteL2Space (Fin d × Fin d) (h * h) := ⟨fun p ↦ u p 0⟩
    ⟪u_L2, NumericalAnalysis.dirichletLaplacian2DCLM d d h h u_L2⟫_ℝ =
      grid2DInner u (conv2D .dirichlet dirichletPoissonKernel2D u) ∧
    ⟪u_L2, NumericalAnalysis.dirichletLaplacian2DCLM d d h h u_L2⟫_ℝ =
      (dirichletPoissonMatrix d).energyNorm (WithLp.toLp 2 (grid2DFlatEquiv d d 1 u)) ^ 2 := by
  dsimp only
  set u_L2 : NumericalAnalysis.DiscreteL2Space (Fin d × Fin d) (h * h) := ⟨fun p ↦ u p 0⟩
  have hh_pos : 0 < h * h := Fact.out
  have hh_ne : h ≠ 0 := fun h0 ↦ by subst h0; simp at hh_pos
  have h1 : ⟪u_L2, NumericalAnalysis.dirichletLaplacian2DCLM d d h h u_L2⟫_ℝ =
      grid2DInner u (conv2D .dirichlet dirichletPoissonKernel2D u) := by
    rw [NumericalAnalysis.DiscreteL2Space.inner_eq_sum, grid2DInner_def]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [NumericalAnalysis.dirichletLaplacian2DCLM_apply_eq_stencil,
      conv2D_dirichletPoissonKernel2D_apply, NumericalAnalysis.dirichletLaplacian2DApply_def,
      NumericalAnalysis.dirichletLaplacian2DApply_def]
    simp only [u_L2, NumericalAnalysis.DiscreteL2Space.mk_apply]; field_simp [hh_ne]
  exact ⟨h1, by rw [h1, Matrix.energyNorm_sq_eq_energyQuad
    (posDef_dirichletPoissonMatrix d).posSemidef, dirichletPoissonMatrix_def,
    energyQuad_conv2D_matrix]⟩

/-- Specialization of the discrete `L²(Ω)` energy-norm identity to the Courant mesh size
`h = 1 / (d + 1)` on `Ω = (0, 1)²`. -/
theorem inner_dirichletLaplacian2DCLM_eq_energyNorm_sq (d : ℕ) (u : Grid2D d d 1) :
    let h := dirichletMeshSize d
    have _ : Fact (0 < h * h) := fact_dirichletMeshArea_pos d
    let u_L2 : NumericalAnalysis.DiscreteL2Space (Fin d × Fin d) (h * h) := ⟨fun p ↦ u p 0⟩
    ⟪u_L2, NumericalAnalysis.dirichletLaplacian2DCLM d d h h u_L2⟫_ℝ =
      grid2DInner u (conv2D .dirichlet dirichletPoissonKernel2D u) ∧
    ⟪u_L2, NumericalAnalysis.dirichletLaplacian2DCLM d d h h u_L2⟫_ℝ =
      (dirichletPoissonMatrix d).energyNorm (WithLp.toLp 2 (grid2DFlatEquiv d d 1 u)) ^ 2 := by
  dsimp only
  have _ : Fact (0 < dirichletMeshSize d * dirichletMeshSize d) := fact_dirichletMeshArea_pos d
  exact inner_dirichletLaplacian2DCLM_eq_grid2DInner d (dirichletMeshSize d) u

end DirichletMatrix

/-! ### 2. Algebraic Factorization and Contraction of `richardsonPoissonKernel2D` -/

section RichardsonSmoother

/-- Single-channel `3 × 3` convolutional identity kernel (`1` at center `(1, 1)` and `0` elsewhere).
-/
def identityKernel2D : Kernel2D 3 3 1 1 := fun a b _ _ ↦ if a.1 = 1 ∧ b.1 = 1 then 1 else 0

theorem identityKernel2D_def :
    identityKernel2D = fun a b _ _ ↦ if a.1 = 1 ∧ b.1 = 1 then 1 else 0 := by rfl

@[simp] theorem identityKernel2D_apply (a b : Fin 3) (o i : Fin 1) :
    identityKernel2D a b o i = if a.1 = 1 ∧ b.1 = 1 then 1 else 0 := by rfl

@[simp] theorem conv2D_identityKernel2D (bc : BoundaryCond) {h w : ℕ} (u : Grid2D h w 1) :
    conv2D bc identityKernel2D u = u := by
  ext ⟨i, j⟩ k
  have hk : k = 0 := Subsingleton.elim k 0; subst hk
  rw [conv2D_apply]
  simp only [Fin.sum_univ_three, Fin.sum_univ_one, identityKernel2D_apply, Fin.val_zero,
    Fin.val_one, Fin.val_two]; norm_num
  exact padGrid2D_interior bc u i j 0

/-- Flattened matrix representation of the damped Richardson smoother convolution
`conv2D .dirichlet richardsonPoissonKernel2D` on `Grid2D d d 1`. -/
noncomputable def richardsonSmootherMatrix (d : ℕ) : Matrix (GridIdx d d 1) (GridIdx d d 1) ℝ :=
  grid2DLinToMatrix (conv2DLM .dirichlet richardsonPoissonKernel2D)

theorem richardsonSmootherMatrix_def (d : ℕ) :
    richardsonSmootherMatrix d =
      grid2DLinToMatrix (conv2DLM .dirichlet richardsonPoissonKernel2D) := by rfl

@[simp] theorem richardsonSmootherMatrix_mulVec (d : ℕ) (u : Grid2D d d 1) :
    richardsonSmootherMatrix d *ᵥ grid2DFlatEquiv d d 1 u =
      grid2DFlatEquiv d d 1 (conv2D .dirichlet richardsonPoissonKernel2D u) := by
  rw [richardsonSmootherMatrix_def, grid2DLinToMatrix_mulVec, conv2DLM_apply]

/-- Exact stencil decomposition `B = (1 / 4) I - (1 / 64) A` relating `richardsonPoissonKernel2D`
to `identityKernel2D` and `dirichletPoissonKernel2D`. -/
theorem richardsonPoissonKernel2D_eq :
    richardsonPoissonKernel2D =
      (1 / 4 : ℝ) • identityKernel2D - (1 / 64 : ℝ) • dirichletPoissonKernel2D := by
  ext a b o i; fin_cases o; fin_cases i
  fin_cases a <;> fin_cases b <;>
    simp [richardsonPoissonKernel2D_apply, identityKernel2D_apply, dirichletPoissonKernel2D_apply]
  norm_num

/-- Exact convolutional operator decomposition
`B * u = (1 / 4) • u - (1 / 64) • (A * u)` on every 2D Dirichlet grid. -/
theorem conv2D_richardsonPoissonKernel2D_eq {h w : ℕ} (u : Grid2D h w 1) :
    conv2D .dirichlet richardsonPoissonKernel2D u =
      (1 / 4 : ℝ) • u - (1 / 64 : ℝ) • conv2D .dirichlet dirichletPoissonKernel2D u := by
  ext ⟨i, j⟩ k; rw [richardsonPoissonKernel2D_eq]
  simp only [conv2D_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [← conv2D_apply .dirichlet identityKernel2D u i j k, conv2D_identityKernel2D,
    ← conv2D_apply .dirichlet dirichletPoissonKernel2D u i j k]

/-- Exact matrix decomposition `richardsonSmootherMatrix d = (1 / 4) • 1 - (1 / 64) • A` for every
`d : ℕ`. -/
theorem richardsonSmootherMatrix_eq (d : ℕ) :
    richardsonSmootherMatrix d =
      (1 / 4 : ℝ) • 1 - (1 / 64 : ℝ) • dirichletPoissonMatrix d := by
  refine matrix_eq_of_mulVec_eq fun v ↦ ?_
  let u : Grid2D d d 1 := (grid2DFlatEquiv d d 1).symm v
  have hv : v = grid2DFlatEquiv d d 1 u := by simp [u]
  rw [hv, richardsonSmootherMatrix_mulVec, conv2D_richardsonPoissonKernel2D_eq, map_sub, map_smul,
    map_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    dirichletPoissonMatrix_mulVec]

/-- Exact polynomial factorization `1 - B * A = (1 - (1 / 8) • A) ^ 2` of the single-step
Richardson error propagator, showing it equals two damped Richardson steps with weight `1 / 8`. -/
theorem one_sub_richardsonSmootherMatrix_mul_eq_sq (d : ℕ) :
    1 - richardsonSmootherMatrix d * dirichletPoissonMatrix d =
      (1 - (1 / 8 : ℝ) • dirichletPoissonMatrix d) ^ 2 := by
  rw [richardsonSmootherMatrix_eq d, sq]; ext i j
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

private theorem dotProduct_dirichletLaplacian1D_le_four (m : ℕ) (x : Fin m → ℝ) :
    dotProduct x (Matrix.dirichletLaplacian1D m 1 *ᵥ x) ≤ 4 * dotProduct x x := by
  set Q := Matrix.dstOneMatrix m
  have hQx : x ᵥ* Q = Q *ᵥ x := by
    rw [← Matrix.vecMul_transpose, (Matrix.isSymm_dstOneMatrix m).eq]
  rw [Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal]
  have hquad : dotProduct x ((Q * Matrix.diagonal (fun k ↦ (1 / 1 ^ 2 : ℝ) *
        Matrix.poissonTridiagEig m k) * Q) *ᵥ x) =
      ∑ k : Fin m, Matrix.poissonTridiagEig m k * (Q *ᵥ x) k ^ 2 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hQx]
    simp only [dotProduct, Matrix.mulVec_diagonal, one_pow, div_one, one_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnorm : dotProduct x x = ∑ k : Fin m, (Q *ᵥ x) k ^ 2 := by
    have hyy : dotProduct (Q *ᵥ x) (Q *ᵥ x) = dotProduct x x := by
      calc dotProduct (Q *ᵥ x) (Q *ᵥ x) = dotProduct (x ᵥ* Q) (Q *ᵥ x) := by rw [hQx]
        _ = dotProduct ((x ᵥ* Q) ᵥ* Q) x := Matrix.dotProduct_mulVec (x ᵥ* Q) Q x
        _ = dotProduct (x ᵥ* (Q * Q)) x := by rw [Matrix.vecMul_vecMul]
        _ = dotProduct x x := by rw [Matrix.dstOneMatrix_mul_self m, Matrix.vecMul_one]
    rw [← hyy]; simp only [dotProduct, sq]
  rw [hquad, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [Matrix.poissonTridiagEig_def]
  nlinarith [Real.sin_sq_le_one (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)))]

/-- Upper quadratic-form spectral bound `x ⬝ᵥ (A *ᵥ x) ≤ 8 * (x ⬝ᵥ x)` for the 2D 5-point
Dirichlet Poisson matrix `dirichletPoissonMatrix d` across all `d : ℕ`. -/
theorem energyQuad_dirichletPoissonMatrix_le_eight (d : ℕ) (x : GridIdx d d 1 → ℝ) :
    Matrix.energyQuad (dirichletPoissonMatrix d) x ≤ 8 * dotProduct x x := by
  obtain ⟨hquad, hxx⟩ := energyQuad_dirichletPoissonMatrix_eq_laplacian2D d x
  set y : Fin d × Fin d → ℝ := x ∘ (gridIdxUnitEquiv d).symm
  rw [hquad, hxx, Matrix.energyQuad_apply, NumericalAnalysis.dirichletLaplacian2DMatrix_def,
    Matrix.dotProduct_kroneckerSum_mulVec]
  have h1 : (∑ i₂ : Fin d, dotProduct (fun i₁ ↦ y (i₁, i₂))
      (Matrix.dirichletLaplacian1D d 1 *ᵥ fun i₁ ↦ y (i₁, i₂))) ≤
      4 * ∑ i₂ : Fin d, dotProduct (fun i₁ ↦ y (i₁, i₂)) (fun i₁ ↦ y (i₁, i₂)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i₂ _ ↦ dotProduct_dirichletLaplacian1D_le_four d _
  have h2 : (∑ i₁ : Fin d, dotProduct (fun i₂ ↦ y (i₁, i₂))
      (Matrix.dirichletLaplacian1D d 1 *ᵥ fun i₂ ↦ y (i₁, i₂))) ≤
      4 * ∑ i₁ : Fin d, dotProduct (fun i₂ ↦ y (i₁, i₂)) (fun i₂ ↦ y (i₁, i₂)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i₁ _ ↦ dotProduct_dirichletLaplacian1D_le_four d _
  have hy1 : (∑ i₂ : Fin d, dotProduct (fun i₁ ↦ y (i₁, i₂)) (fun i₁ ↦ y (i₁, i₂))) =
      dotProduct y y := by simp only [dotProduct, Fintype.sum_prod_type]; exact Finset.sum_comm
  have hy2 : (∑ i₁ : Fin d, dotProduct (fun i₂ ↦ y (i₁, i₂)) (fun i₂ ↦ y (i₁, i₂))) =
      dotProduct y y := by simp only [dotProduct, Fintype.sum_prod_type]
  linarith

/-- Smallest eigenvalue `λ_min(d) = 8 sin²(π / (2(d + 1)))` of the 2D 5-point Dirichlet Poisson
matrix `dirichletPoissonMatrix d`. -/
noncomputable def dirichletMinEig (d : ℕ) : ℝ :=
  8 * Real.sin (Real.pi / (2 * ((d : ℝ) + 1))) ^ 2

theorem dirichletMinEig_def (d : ℕ) :
    dirichletMinEig d = 8 * Real.sin (Real.pi / (2 * ((d : ℝ) + 1))) ^ 2 := by rfl

/-- Strict positivity `0 < dirichletMinEig d` for every `d : ℕ`. -/
theorem dirichletMinEig_pos (d : ℕ) : 0 < dirichletMinEig d := by
  rw [dirichletMinEig_def]
  have hpos : 0 < Real.pi / (2 * ((d : ℝ) + 1)) := by positivity
  have hlt : Real.pi / (2 * ((d : ℝ) + 1)) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  positivity

/-- Upper bound `dirichletMinEig d ≤ 8` for every `d : ℕ`. -/
theorem dirichletMinEig_le_eight (d : ℕ) : dirichletMinEig d ≤ 8 := by
  rw [dirichletMinEig_def]
  nlinarith [Real.sin_sq_le_one (Real.pi / (2 * ((d : ℝ) + 1)))]

/-- Sharper interior bound `dirichletMinEig d ≤ 4` for every nonempty grid `d ≥ 1`. -/
theorem dirichletMinEig_le_four {d : ℕ} (hd : 1 ≤ d) : dirichletMinEig d ≤ 4 := by
  rw [dirichletMinEig_def]
  have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < Real.pi / (2 * ((d : ℝ) + 1)) := by positivity
  have harg_le : Real.pi / (2 * ((d : ℝ) + 1)) ≤ Real.pi / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
  have hsin_nn : 0 ≤ Real.sin (Real.pi / (2 * ((d : ℝ) + 1))) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hpos.le (by linarith [Real.pi_pos])
  have hsin_le : Real.sin (Real.pi / (2 * ((d : ℝ) + 1))) ≤ Real.sin (Real.pi / 4) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hpos])
      (by linarith [Real.pi_pos]) harg_le
  have hsq : Real.sin (Real.pi / (2 * ((d : ℝ) + 1))) ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by
    rw [← Real.sin_pi_div_four]; exact pow_le_pow_left₀ hsin_nn hsin_le 2
  have hhalf : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  linarith

/-- Lower quadratic-form coercivity `dirichletMinEig d * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)` on
`dirichletPoissonMatrix d`. -/
theorem dirichletMinEig_mul_dotProduct_le (d : ℕ) (x : GridIdx d d 1 → ℝ) :
    dirichletMinEig d * dotProduct x x ≤ Matrix.energyQuad (dirichletPoissonMatrix d) x := by
  obtain ⟨hquad, hxx⟩ := energyQuad_dirichletPoissonMatrix_eq_laplacian2D d x
  rw [hquad, hxx, Matrix.energyQuad_apply, dirichletMinEig_def]
  linarith [NumericalAnalysis.dotProduct_dirichletLaplacian2DMatrix_ge d d 1 1
    (x ∘ (gridIdxUnitEquiv d).symm)]

private theorem sq_dotProduct_le {I : Type*} [Fintype I] (x y : I → ℝ) :
    dotProduct x y ^ 2 ≤ dotProduct x x * dotProduct y y := by
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i) : 0 ≤ dotProduct x x)
    with hzero | hpos
  · have hx0 : ∀ i : I, x i = 0 := fun i ↦ mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (x j)).mp hzero.symm
        i (Finset.mem_univ i))
    have hxy0 : dotProduct x y = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hx0 i, zero_mul]
    have hxx0 : dotProduct x x = 0 := hzero.symm; rw [hxy0, hxx0]; norm_num
  · let t : ℝ := dotProduct x y / dotProduct x x
    have hquad_nn : 0 ≤ dotProduct y y - 2 * t * dotProduct x y + t ^ 2 * dotProduct x x := by
      have h0 : 0 ≤ dotProduct (y - t • x) (y - t • x) :=
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((y - t • x) i)
      have hexp : dotProduct (y - t • x) (y - t • x) =
          dotProduct y y - 2 * t * dotProduct x y + t ^ 2 * dotProduct x x := by
        simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hpos' : 0 < dotProduct x x := hpos
    have hmul := mul_le_mul_of_nonneg_left hquad_nn hpos'.le
    have hident : dotProduct x x *
        (dotProduct y y - 2 * t * dotProduct x y + t ^ 2 * dotProduct x x) =
        dotProduct x x * dotProduct y y - dotProduct x y ^ 2 := by
      dsimp [t]; field_simp [ne_of_gt hpos']; ring
    linarith

private theorem dirichletMinEig_mul_energyQuad_le_dotProduct_mulVec (d : ℕ)
    (x : GridIdx d d 1 → ℝ) :
    dirichletMinEig d * Matrix.energyQuad (dirichletPoissonMatrix d) x ≤
      dotProduct (dirichletPoissonMatrix d *ᵥ x) (dirichletPoissonMatrix d *ᵥ x) := by
  set A := dirichletPoissonMatrix d
  have hnn : 0 ≤ dotProduct x x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  rcases eq_or_lt_of_le hnn with hzero | hpos
  · have hx0 : x = 0 := funext fun i ↦ mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (x j)).mp hzero.symm
        i (Finset.mem_univ i))
    subst hx0; simp
  · have hmul : dotProduct x x * (dirichletMinEig d * Matrix.energyQuad A x) ≤
        dotProduct x x * dotProduct (A *ᵥ x) (A *ᵥ x) := calc
      dotProduct x x * (dirichletMinEig d * Matrix.energyQuad A x)
        = (dirichletMinEig d * dotProduct x x) * Matrix.energyQuad A x := by ring
      _ ≤ Matrix.energyQuad A x * Matrix.energyQuad A x :=
        mul_le_mul_of_nonneg_right (dirichletMinEig_mul_dotProduct_le d x)
          ((posDef_dirichletPoissonMatrix d).energyQuad_nonneg x)
      _ = Matrix.energyQuad A x ^ 2 := (sq _).symm
      _ ≤ dotProduct x x * dotProduct (A *ᵥ x) (A *ᵥ x) := by
        rw [Matrix.energyQuad_apply]; exact sq_dotProduct_le x (A *ᵥ x)
    exact le_of_mul_le_mul_left hmul hpos

/-- Exact `A`-energy decrease identity for one damped step `S₀ = 1 - (1 / 8) • A`:
`energyQuad A x - energyQuad A (S₀ *ᵥ x) = (1 / 64) * (16 * (A x ⬝ᵥ A x) - energyQuad A (A x))`. -/
theorem energyQuad_sub_dampedStep_eq (d : ℕ) (x : GridIdx d d 1 → ℝ) :
    let A := dirichletPoissonMatrix d
    let S₀ := (1 : Matrix (GridIdx d d 1) (GridIdx d d 1) ℝ) - (1 / 8 : ℝ) • A
    Matrix.energyQuad A x - Matrix.energyQuad A (S₀ *ᵥ x) =
      (1 / 64 : ℝ) * (16 * dotProduct (A *ᵥ x) (A *ᵥ x) - Matrix.energyQuad A (A *ᵥ x)) := by
  dsimp only; set A := dirichletPoissonMatrix d; set y := A *ᵥ x
  have hsym : dotProduct x (A *ᵥ y) = dotProduct y y := by
    calc dotProduct x (A *ᵥ y) = dotProduct (x ᵥ* A) y := Matrix.dotProduct_mulVec x A y
      _ = dotProduct (x ᵥ* Aᵀ) y := by rw [(isSymm_dirichletPoissonMatrix d).eq]
      _ = dotProduct (A *ᵥ x) y := by rw [Matrix.vecMul_transpose]
  have hexp : Matrix.energyQuad A ((1 - (1 / 8 : ℝ) • A) *ᵥ x) =
      dotProduct x y - (1 / 4 : ℝ) * dotProduct y y + (1 / 64 : ℝ) * dotProduct y (A *ᵥ y) := by
    rw [Matrix.energyQuad_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_smul]
    simp only [y, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hsym]; ring
  rw [hexp, Matrix.energyQuad_apply, Matrix.energyQuad_apply]; dsimp only [y]; ring

/-- Single-step damped contraction `energyQuad A ((1 - (1 / 8) • A) *ᵥ x) ≤`
`(1 - dirichletMinEig d / 8) * energyQuad A x`. -/
theorem energyQuad_dampedStep_le (d : ℕ) (x : GridIdx d d 1 → ℝ) :
    let A := dirichletPoissonMatrix d
    Matrix.energyQuad A ((1 - (1 / 8 : ℝ) • A) *ᵥ x) ≤
      (1 - dirichletMinEig d / 8) * Matrix.energyQuad A x := by
  dsimp only; have hid := energyQuad_sub_dampedStep_eq d x; dsimp only at hid
  linarith [energyQuad_dirichletPoissonMatrix_le_eight d (dirichletPoissonMatrix d *ᵥ x),
    dirichletMinEig_mul_energyQuad_le_dotProduct_mulVec d x]

/-- Strict smoother contraction bound for `richardsonSmootherMatrix d`: for every `d : ℕ`,
`(1 - richardsonSmootherMatrix d * A)` contracts `Matrix.energyQuad A` by
`(1 - dirichletMinEig d / 8) ^ 2`, with `0 ≤ (1 - dirichletMinEig d / 8) ^ 2 < 1`. -/
theorem energyQuad_richardsonSmoother_error_le (d : ℕ) (x : GridIdx d d 1 → ℝ) :
    let A := dirichletPoissonMatrix d
    Matrix.energyQuad A ((1 - richardsonSmootherMatrix d * A) *ᵥ x) ≤
      (1 - dirichletMinEig d / 8) ^ 2 * Matrix.energyQuad A x := by
  dsimp only; rw [one_sub_richardsonSmootherMatrix_mul_eq_sq d]
  exact Matrix.energyQuad_pow_mulVec_le (by linarith [dirichletMinEig_le_eight d])
    (energyQuad_dampedStep_le d) 2 x

theorem richardsonSmoother_rate_bounds (d : ℕ) :
    0 ≤ (1 - dirichletMinEig d / 8) ^ 2 ∧ (1 - dirichletMinEig d / 8) ^ 2 < 1 :=
  ⟨sq_nonneg _, by nlinarith [dirichletMinEig_pos d, dirichletMinEig_le_eight d]⟩

end RichardsonSmoother

/-! ### 3. Courant P₁ Transfer Adjointness, Injectivity, and Exact Galerkin Identity -/

section CourantGalerkin

/-- Courant P₁ stride-2 unpadded restriction linear map from `Grid2D (2 * dc + 1) (2 * dc + 1) 1`
onto `Grid2D dc dc 1`. -/
noncomputable def courantRestrictLM (dc : ℕ) :
    Grid2D (2 * dc + 1) (2 * dc + 1) 1 →ₗ[ℝ] Grid2D dc dc 1 where
  toFun := conv2DStride2 .dirichlet 0 dc dc bilinearTransferKernel2D
  map_add' := conv2DStride2_add .dirichlet 0 dc dc bilinearTransferKernel2D
  map_smul' := conv2DStride2_smul .dirichlet 0 dc dc bilinearTransferKernel2D

theorem courantRestrictLM_def (dc : ℕ) (u : Grid2D (2 * dc + 1) (2 * dc + 1) 1) :
    courantRestrictLM dc u = conv2DStride2 .dirichlet 0 dc dc bilinearTransferKernel2D u := by rfl

@[simp] theorem courantRestrictLM_apply (dc : ℕ) (u : Grid2D (2 * dc + 1) (2 * dc + 1) 1)
    (p : Fin dc × Fin dc) (k : Fin 1) :
    courantRestrictLM dc u p k =
      conv2DStride2 .dirichlet 0 dc dc bilinearTransferKernel2D u p k := by rfl

/-- Courant P₁ stride-2 unpadded prolongation linear map from `Grid2D dc dc 1` into
`Grid2D (2 * dc + 1) (2 * dc + 1) 1`. -/
noncomputable def courantProlongLM (dc : ℕ) :
    Grid2D dc dc 1 →ₗ[ℝ] Grid2D (2 * dc + 1) (2 * dc + 1) 1 where
  toFun := convTranspose2DStride2 .dirichlet 0 (2 * dc + 1) (2 * dc + 1) bilinearTransferKernel2D
  map_add' :=
    convTranspose2DStride2_add .dirichlet 0 (2 * dc + 1) (2 * dc + 1) bilinearTransferKernel2D
  map_smul' :=
    convTranspose2DStride2_smul .dirichlet 0 (2 * dc + 1) (2 * dc + 1) bilinearTransferKernel2D

theorem courantProlongLM_def (dc : ℕ) (v : Grid2D dc dc 1) :
    courantProlongLM dc v =
      convTranspose2DStride2 .dirichlet 0 (2 * dc + 1) (2 * dc + 1)
        bilinearTransferKernel2D v := by rfl

@[simp] theorem courantProlongLM_apply (dc : ℕ) (v : Grid2D dc dc 1)
    (p : Fin (2 * dc + 1) × Fin (2 * dc + 1)) (k : Fin 1) :
    courantProlongLM dc v p k =
      convTranspose2DStride2 .dirichlet 0 (2 * dc + 1) (2 * dc + 1)
        bilinearTransferKernel2D v p k := by rfl

/-- Flattened restriction matrix representing `courantRestrictLM dc`. -/
noncomputable def courantRestrictMatrix (dc : ℕ) :
    Matrix (GridIdx dc dc 1) (GridIdx (2 * dc + 1) (2 * dc + 1) 1) ℝ :=
  LinearMap.toMatrix' ((grid2DFlatEquiv dc dc 1).toLinearMap.comp
    ((courantRestrictLM dc).comp (grid2DFlatEquiv (2 * dc + 1) (2 * dc + 1) 1).symm.toLinearMap))

@[simp] theorem courantRestrictMatrix_mulVec (dc : ℕ) (u : Grid2D (2 * dc + 1) (2 * dc + 1) 1) :
    courantRestrictMatrix dc *ᵥ grid2DFlatEquiv (2 * dc + 1) (2 * dc + 1) 1 u =
      grid2DFlatEquiv dc dc 1 (courantRestrictLM dc u) := by
  unfold courantRestrictMatrix; rw [LinearMap.toMatrix'_mulVec]; simp

/-- Flattened prolongation matrix representing `courantProlongLM dc`. -/
noncomputable def courantProlongMatrix (dc : ℕ) :
    Matrix (GridIdx (2 * dc + 1) (2 * dc + 1) 1) (GridIdx dc dc 1) ℝ :=
  LinearMap.toMatrix' ((grid2DFlatEquiv (2 * dc + 1) (2 * dc + 1) 1).toLinearMap.comp
    ((courantProlongLM dc).comp (grid2DFlatEquiv dc dc 1).symm.toLinearMap))

@[simp] theorem courantProlongMatrix_mulVec (dc : ℕ) (v : Grid2D dc dc 1) :
    courantProlongMatrix dc *ᵥ grid2DFlatEquiv dc dc 1 v =
      grid2DFlatEquiv (2 * dc + 1) (2 * dc + 1) 1 (courantProlongLM dc v) := by
  unfold courantProlongMatrix; rw [LinearMap.toMatrix'_mulVec]; simp

/-- Exact matrix adjointness `R = Pᵀ` between `courantRestrictMatrix dc` and
`courantProlongMatrix dc`. -/
theorem courantRestrictMatrix_eq_transpose (dc : ℕ) :
    courantRestrictMatrix dc = (courantProlongMatrix dc)ᵀ := by
  have hch : kernelChannelTranspose bilinearTransferKernel2D = bilinearTransferKernel2D := by
    ext a b i o; rw [kernelChannelTranspose_apply]; congr 1 <;> exact Subsingleton.elim _ _
  refine matrix_eq_of_mulVec_eq fun x ↦ ?_; ext idx_c; classical
  let u := (grid2DFlatEquiv (2 * dc + 1) (2 * dc + 1) 1).symm x
  let v := (grid2DFlatEquiv dc dc 1).symm (Pi.single idx_c 1)
  have hx : x = grid2DFlatEquiv (2 * dc + 1) (2 * dc + 1) 1 u := by simp [u]
  have hv : Pi.single idx_c (1 : ℝ) = grid2DFlatEquiv dc dc 1 v := by simp [v]
  have hadj := grid2DInner_conv2DStride2_dirichlet_eq 0 bilinearTransferKernel2D u v
  rw [hch, ← courantRestrictLM_def, ← courantProlongLM_def] at hadj
  have hd1 : (courantRestrictMatrix dc *ᵥ x) idx_c = grid2DInner (courantRestrictLM dc u) v := by
    have h0 : dotProduct (courantRestrictMatrix dc *ᵥ x) (Pi.single idx_c 1) =
        (courantRestrictMatrix dc *ᵥ x) idx_c := by simp
    rw [← h0, hx, courantRestrictMatrix_mulVec, hv, dotProduct_grid2DFlatEquiv]
  have hd2 : ((courantProlongMatrix dc)ᵀ *ᵥ x) idx_c = grid2DInner u (courantProlongLM dc v) := by
    have h0 : dotProduct ((courantProlongMatrix dc)ᵀ *ᵥ x) (Pi.single idx_c 1) =
        ((courantProlongMatrix dc)ᵀ *ᵥ x) idx_c := by simp
    rw [← h0, ← Matrix.vecMul_transpose, Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec,
      hv, courantProlongMatrix_mulVec, hx, dotProduct_grid2DFlatEquiv]
  linarith

/-- Nodal interpolation property at fine coarse-aligned vertices `(2 * ic + 1, 2 * jc + 1)`:
`courantProlongLM dc v` reproduces the exact coarse nodal value `v (ic, jc) 0`. -/
theorem courantProlongLM_apply_odd (dc : ℕ) (v : Grid2D dc dc 1) (ic jc : Fin dc) :
    courantProlongLM dc v
      (⟨2 * ic.1 + 1, by omega⟩, ⟨2 * jc.1 + 1, by omega⟩) 0 = v (ic, jc) 0 := by
  rw [courantProlongLM_apply, convTranspose2DStride2_dirichlet_apply, Finset.sum_eq_single ic]
  · rw [Finset.sum_eq_single jc]
    · simp only [Fin.sum_univ_one, Nat.cast_zero, add_zero]
      rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      have h1 : (⟨(((2 * ic.1 + 1 : ℕ) : ℤ) - (2 * ic.1 : ℤ)).toNat, by omega⟩ : Fin 3) = 1 := by
        ext; dsimp; omega
      have h2 : (⟨(((2 * jc.1 + 1 : ℕ) : ℤ) - (2 * jc.1 : ℤ)).toNat, by omega⟩ : Fin 3) = 1 := by
        ext; dsimp; omega
      rw [h1, h2]; simp [bilinearTransferKernel2D_apply]
    · intro jc' _ hjc'; simp only [Fin.sum_univ_one, Nat.cast_zero, add_zero]
      have hne : jc'.1 ≠ jc.1 := fun h ↦ hjc' (Fin.ext h)
      rw [dite_eq_left (by omega)]; exact dite_eq_right (by omega)
    · intro hjc; exact absurd (Finset.mem_univ jc) hjc
  · intro ic' _ hic'; refine Finset.sum_eq_zero fun jc' _ ↦ ?_
    simp only [Fin.sum_univ_one, Nat.cast_zero, add_zero]
    have hne : ic'.1 ≠ ic.1 := fun h ↦ hic' (Fin.ext h)
    exact dite_eq_right (by omega)
  · intro hic; exact absurd (Finset.mem_univ ic) hic

/-- Injectivity of `(courantProlongMatrix dc).mulVec` for every coarse dimension `dc : ℕ`. -/
theorem courantProlongMatrix_mulVec_injective (dc : ℕ) :
    Function.Injective (courantProlongMatrix dc).mulVec := fun x y hxy ↦ by
  let vx := (grid2DFlatEquiv dc dc 1).symm x; let vy := (grid2DFlatEquiv dc dc 1).symm y
  have hx : x = grid2DFlatEquiv dc dc 1 vx := by simp [vx]
  have hy : y = grid2DFlatEquiv dc dc 1 vy := by simp [vy]
  rw [hx, hy, courantProlongMatrix_mulVec, courantProlongMatrix_mulVec] at hxy
  have hgrid := (grid2DFlatEquiv (2 * dc + 1) (2 * dc + 1) 1).injective hxy
  ext ⟨⟨ic, jc⟩, k⟩; have hk : k = 0 := Subsingleton.elim k 0; subst hk
  have heval := congrFun (congrFun hgrid (⟨2 * ic.1 + 1, by omega⟩, ⟨2 * jc.1 + 1, by omega⟩)) 0
  rw [courantProlongLM_apply_odd, courantProlongLM_apply_odd] at heval; simpa [vx, vy] using heval

private noncomputable def courantMask (p q : ℤ) : ℝ :=
  if p = 1 ∧ q = 1 then 1
  else if (p = 0 ∧ q = 1) ∨ (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 0) ∨
      (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 0) ∨ (p = 2 ∧ q = 1) then 1 / 2 else 0

private noncomputable def galerkinWeight (di dj : ℤ) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ α : Fin 3, ∑ β : Fin 3,
    courantMask a.1 b.1 * dirichletPoissonKernel2D α β 0 0 *
      courantMask (2 * di + a.1 + α.1 - 1) (2 * dj + b.1 + β.1 - 1)

private theorem courantMask_eq_kernel (a b : Fin 3) :
    courantMask a.1 b.1 = bilinearTransferKernel2D a b 0 0 := by
  fin_cases a <;> fin_cases b <;> simp [courantMask, bilinearTransferKernel2D_apply]

private theorem courantMask_outside {p q : ℤ}
    (h : ¬ (0 ≤ p ∧ p < 3 ∧ 0 ≤ q ∧ q < 3)) : courantMask p q = 0 := by
  unfold courantMask; split_ifs <;> first | rfl | omega

private theorem galerkinWeight_eq (di dj : ℤ) :
    galerkinWeight di dj = if di = 0 ∧ dj = 0 then 4
      else if (di = -1 ∧ dj = 0) ∨ (di = 1 ∧ dj = 0) ∨
          (di = 0 ∧ dj = -1) ∨ (di = 0 ∧ dj = 1) then -1 else 0 := by
  by_cases hdi : di = -1 ∨ di = 0 ∨ di = 1
  · by_cases hdj : dj = -1 ∨ dj = 0 ∨ dj = 1
    · rcases hdi with rfl | rfl | rfl <;> rcases hdj with rfl | rfl | rfl <;>
        norm_num [galerkinWeight, Fin.sum_univ_three, courantMask, dirichletPoissonKernel2D_apply]
    · have h0 : galerkinWeight di dj = 0 :=
        Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
          Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ by
            have hb := b.isLt; have hβ := β.isLt
            rw [courantMask_outside (p := 2 * di + a.1 + α.1 - 1)
              (q := 2 * dj + b.1 + β.1 - 1) (by omega), mul_zero]
      rw [h0]; split_ifs <;> first | rfl | omega
  · have h0 : galerkinWeight di dj = 0 :=
      Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
        Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ by
          have ha := a.isLt; have hα := α.isLt
          rw [courantMask_outside (p := 2 * di + a.1 + α.1 - 1)
            (q := 2 * dj + b.1 + β.1 - 1) (by omega), mul_zero]
    rw [h0]; split_ifs <;> first | rfl | omega

private theorem galerkinWeight_split (di dj : ℤ) :
    galerkinWeight di dj =
      (if di = 0 ∧ dj = 0 then 4 else 0) + (if di = -1 ∧ dj = 0 then -1 else 0) +
      (if di = 1 ∧ dj = 0 then -1 else 0) + (if di = 0 ∧ dj = -1 then -1 else 0) +
      (if di = 0 ∧ dj = 1 then -1 else 0) := by
  rw [galerkinWeight_eq]; by_cases h0 : di = 0 ∧ dj = 0
  · rcases h0 with ⟨rfl, rfl⟩; norm_num
  · by_cases h1 : (di = -1 ∧ dj = 0) ∨ (di = 1 ∧ dj = 0) ∨
        (di = 0 ∧ dj = -1) ∨ (di = 0 ∧ dj = 1)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h0, ite_eq_right_iff.mpr fun hc ↦ absurd hc h1]
      push Not at h0 h1; rcases h1 with ⟨h1a, h1b, h1c, h1d⟩
      simp [show ¬ (di = 0 ∧ dj = 0) from fun c ↦ h0 c.1 c.2,
        show ¬ (di = -1 ∧ dj = 0) from fun c ↦ h1a c.1 c.2,
        show ¬ (di = 1 ∧ dj = 0) from fun c ↦ h1b c.1 c.2,
        show ¬ (di = 0 ∧ dj = -1) from fun c ↦ h1c c.1 c.2,
        show ¬ (di = 0 ∧ dj = 1) from fun c ↦ h1d c.1 c.2]

private theorem padGrid2D_courantProlongLM_eq (dc : ℕ) (v : Grid2D dc dc 1) (r s : ℤ) :
    padGrid2D .dirichlet (courantProlongLM dc v) r s 0 =
      ∑ ic : Fin dc, ∑ jc : Fin dc,
        courantMask (r - 2 * (ic.1 : ℤ)) (s - 2 * (jc.1 : ℤ)) * v (ic, jc) 0 := by
  rw [padGrid2D_dirichlet_eq]; by_cases hr : 0 ≤ r ∧ r < (2 * dc + 1 : ℕ)
  · by_cases hs : 0 ≤ s ∧ s < (2 * dc + 1 : ℕ)
    · rw [dite_eq_left hr, dite_eq_left hs, courantProlongLM_apply,
        convTranspose2DStride2_dirichlet_apply]
      refine Finset.sum_congr rfl fun ic _ ↦ Finset.sum_congr rfl fun jc _ ↦ ?_
      simp only [Fin.sum_univ_one, Nat.cast_zero, add_zero]
      have hr_cast : ((⟨r.toNat, by omega⟩ : Fin (2 * dc + 1)).1 : ℤ) = r := by dsimp; omega
      have hs_cast : ((⟨s.toNat, by omega⟩ : Fin (2 * dc + 1)).1 : ℤ) = s := by dsimp; omega
      by_cases hp : 0 ≤ r - 2 * (ic.1 : ℤ) ∧ r - 2 * (ic.1 : ℤ) < 3
      · by_cases hq : 0 ≤ s - 2 * (jc.1 : ℤ) ∧ s - 2 * (jc.1 : ℤ) < 3
        · rw [dite_eq_left (by omega), dite_eq_left (by omega)]
          let a : Fin 3 := ⟨(r - 2 * (ic.1 : ℤ)).toNat, by omega⟩
          let b : Fin 3 := ⟨(s - 2 * (jc.1 : ℤ)).toNat, by omega⟩
          have ha_eq : (⟨(((⟨r.toNat, by omega⟩ : Fin (2 * dc + 1)).1 : ℤ) - (2 * ic.1 : ℤ)).toNat,
              by omega⟩ : Fin 3) = a := by ext; dsimp [a]; omega
          have hb_eq : (⟨(((⟨s.toNat, by omega⟩ : Fin (2 * dc + 1)).1 : ℤ) - (2 * jc.1 : ℤ)).toNat,
              by omega⟩ : Fin 3) = b := by ext; dsimp [b]; omega
          rw [ha_eq, hb_eq, ← courantMask_eq_kernel a b,
            show (a.1 : ℤ) = r - 2 * (ic.1 : ℤ) by dsimp [a]; omega,
            show (b.1 : ℤ) = s - 2 * (jc.1 : ℤ) by dsimp [b]; omega]
        · rw [dite_eq_left (by omega), dite_eq_right (by omega), courantMask_outside (by omega),
            zero_mul]
      · rw [dite_eq_right (by omega), courantMask_outside (by omega), zero_mul]
    · rw [dite_eq_left hr, dite_eq_right hs]
      symm; refine Finset.sum_eq_zero fun ic _ ↦ Finset.sum_eq_zero fun jc _ ↦ ?_
      have hjc := jc.isLt; rw [courantMask_outside (by omega), zero_mul]
  · rw [dite_eq_right hr]
    symm; refine Finset.sum_eq_zero fun ic _ ↦ Finset.sum_eq_zero fun jc _ ↦ ?_
    have hic := ic.isLt; rw [courantMask_outside (by omega), zero_mul]

private theorem sum_fin3_sq_comm {I J : Type*} [Fintype I] [Fintype J]
    (f : Fin 3 → Fin 3 → I → J → ℝ) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ i : I, ∑ j : J, f a b i j) =
      ∑ i : I, ∑ j : J, ∑ a : Fin 3, ∑ b : Fin 3, f a b i j := by
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext i; arg 2; ext a; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]

private theorem sum_fin_ite_int_eq (dc : ℕ) (r : ℤ) (f : Fin dc → ℝ) :
    (∑ i : Fin dc, if (i.1 : ℤ) = r then f i else 0) =
      if hr : 0 ≤ r ∧ r < dc then f ⟨r.toNat, by omega⟩ else 0 := by
  by_cases hr : 0 ≤ r ∧ r < dc
  · rw [dite_eq_left hr]
    let i₀ : Fin dc := ⟨r.toNat, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · have hi₀ : (i₀.1 : ℤ) = r := by dsimp [i₀]; omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hi₀ h]
    · intro i _ hi
      exact ite_eq_right_iff.mpr fun heq ↦ absurd (by ext; dsimp [i₀]; omega) hi
    · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
  · rw [dite_eq_right hr]
    refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
    have hi := i.isLt; omega

/-- Operator-level Courant P₁ Galerkin identity: restricting the fine Dirichlet Poisson convolution
of a prolonged coarse grid reproduces the coarse Dirichlet Poisson convolution identically. -/
theorem courantRestrictLM_conv2D_courantProlongLM (dc : ℕ) (v : Grid2D dc dc 1) :
    courantRestrictLM dc
      (conv2D .dirichlet dirichletPoissonKernel2D (courantProlongLM dc v)) =
      conv2D .dirichlet dirichletPoissonKernel2D v := by
  ext ⟨ic', jc'⟩ k
  have hk : k = 0 := Subsingleton.elim k 0; subst hk
  have hlhs : courantRestrictLM dc
      (conv2D .dirichlet dirichletPoissonKernel2D (courantProlongLM dc v)) (ic', jc') 0 =
      ∑ ic : Fin dc, ∑ jc : Fin dc,
        galerkinWeight ((ic'.1 : ℤ) - (ic.1 : ℤ)) ((jc'.1 : ℤ) - (jc.1 : ℤ)) * v (ic, jc) 0 := by
    rw [courantRestrictLM_apply, conv2DStride2_apply]
    simp only [Fin.sum_univ_one, Nat.cast_zero, sub_zero]
    have hexpand : ∀ (a b : Fin 3),
        bilinearTransferKernel2D a b 0 0 *
          padGrid2D .dirichlet
            (conv2D .dirichlet dirichletPoissonKernel2D (courantProlongLM dc v))
            ((2 * ic'.1 : ℤ) + (a.1 : ℤ)) ((2 * jc'.1 : ℤ) + (b.1 : ℤ)) 0 =
          ∑ ic : Fin dc, ∑ jc : Fin dc,
            (∑ α : Fin 3, ∑ β : Fin 3,
              courantMask a.1 b.1 * dirichletPoissonKernel2D α β 0 0 *
                courantMask (2 * ((ic'.1 : ℤ) - (ic.1 : ℤ)) + a.1 + α.1 - 1)
                  (2 * ((jc'.1 : ℤ) - (jc.1 : ℤ)) + b.1 + β.1 - 1)) * v (ic, jc) 0 := by
      intro a b
      have ha := a.isLt; have hb := b.isLt; have hic' := ic'.isLt; have hjc' := jc'.isLt
      let i_f : Fin (2 * dc + 1) := ⟨2 * ic'.1 + a.1, by omega⟩
      let j_f : Fin (2 * dc + 1) := ⟨2 * jc'.1 + b.1, by omega⟩
      have hi_f : (i_f.1 : ℤ) = (2 * ic'.1 : ℤ) + (a.1 : ℤ) := by simp [i_f]
      have hj_f : (j_f.1 : ℤ) = (2 * jc'.1 : ℤ) + (b.1 : ℤ) := by simp [j_f]
      rw [← hi_f, ← hj_f, padGrid2D_interior, conv2D_apply]
      simp only [Fin.sum_univ_one, ← courantMask_eq_kernel a b]
      simp_rw [padGrid2D_courantProlongLM_eq, Finset.mul_sum]
      rw [sum_fin3_sq_comm]
      refine Finset.sum_congr rfl fun ic _ ↦ Finset.sum_congr rfl fun jc _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hr_shift : (i_f.1 : ℤ) + (α.1 : ℤ) - 1 - 2 * (ic.1 : ℤ) =
          2 * ((ic'.1 : ℤ) - (ic.1 : ℤ)) + (a.1 : ℤ) + (α.1 : ℤ) - 1 := by rw [hi_f]; ring
      have hs_shift : (j_f.1 : ℤ) + (β.1 : ℤ) - 1 - 2 * (jc.1 : ℤ) =
          2 * ((jc'.1 : ℤ) - (jc.1 : ℤ)) + (b.1 : ℤ) + (β.1 : ℤ) - 1 := by rw [hj_f]; ring
      rw [hr_shift, hs_shift]; ring
    simp_rw [hexpand]; rw [sum_fin3_sq_comm]
    refine Finset.sum_congr rfl fun ic _ ↦ Finset.sum_congr rfl fun jc _ ↦ ?_
    simp only [galerkinWeight, Finset.sum_mul]
  rw [hlhs, conv2D_dirichletPoissonKernel2D_apply, NumericalAnalysis.dirichletLaplacian2DApply_def]
  have hterm : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (c val : ℝ),
      (if P ∧ Q then c else 0) * val = if P then (if Q then c * val else 0) else 0 := by
    intro P Q _ _ c val; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
  have hsplit : ∀ (ic jc : Fin dc),
      galerkinWeight ((ic'.1 : ℤ) - (ic.1 : ℤ)) ((jc'.1 : ℤ) - (jc.1 : ℤ)) * v (ic, jc) 0 =
        (if (ic.1 : ℤ) = (ic'.1 : ℤ) then
          if (jc.1 : ℤ) = (jc'.1 : ℤ) then 4 * v (ic, jc) 0 else 0 else 0) +
        (if (ic.1 : ℤ) = (ic'.1 : ℤ) + 1 then
          if (jc.1 : ℤ) = (jc'.1 : ℤ) then -1 * v (ic, jc) 0 else 0 else 0) +
        (if (ic.1 : ℤ) = (ic'.1 : ℤ) - 1 then
          if (jc.1 : ℤ) = (jc'.1 : ℤ) then -1 * v (ic, jc) 0 else 0 else 0) +
        (if (ic.1 : ℤ) = (ic'.1 : ℤ) then
          if (jc.1 : ℤ) = (jc'.1 : ℤ) + 1 then -1 * v (ic, jc) 0 else 0 else 0) +
        (if (ic.1 : ℤ) = (ic'.1 : ℤ) then
          if (jc.1 : ℤ) = (jc'.1 : ℤ) - 1 then -1 * v (ic, jc) 0 else 0 else 0) := fun ic jc ↦ by
    rw [galerkinWeight_split]
    simp only [add_mul, hterm,
      show ((ic'.1 : ℤ) - (ic.1 : ℤ) = 0) ↔ (ic.1 : ℤ) = (ic'.1 : ℤ) by omega,
      show ((ic'.1 : ℤ) - (ic.1 : ℤ) = -1) ↔ (ic.1 : ℤ) = (ic'.1 : ℤ) + 1 by omega,
      show ((ic'.1 : ℤ) - (ic.1 : ℤ) = 1) ↔ (ic.1 : ℤ) = (ic'.1 : ℤ) - 1 by omega,
      show ((jc'.1 : ℤ) - (jc.1 : ℤ) = 0) ↔ (jc.1 : ℤ) = (jc'.1 : ℤ) by omega,
      show ((jc'.1 : ℤ) - (jc.1 : ℤ) = -1) ↔ (jc.1 : ℤ) = (jc'.1 : ℤ) + 1 by omega,
      show ((jc'.1 : ℤ) - (jc.1 : ℤ) = 1) ↔ (jc.1 : ℤ) = (jc'.1 : ℤ) - 1 by omega]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsum2 : ∀ (r s : ℤ) (g : Fin dc → Fin dc → ℝ),
      (∑ ic : Fin dc, ∑ jc : Fin dc,
        if (ic.1 : ℤ) = r then if (jc.1 : ℤ) = s then g ic jc else 0 else 0) =
      if hr : 0 ≤ r ∧ r < dc then
        if hs : 0 ≤ s ∧ s < dc then g ⟨r.toNat, by omega⟩ ⟨s.toNat, by omega⟩ else 0
      else 0 := fun r s g ↦ by
    have hinner : ∀ ic : Fin dc,
        (∑ jc : Fin dc, if (ic.1 : ℤ) = r then if (jc.1 : ℤ) = s then g ic jc else 0 else 0) =
        if (ic.1 : ℤ) = r then
          (if hs : 0 ≤ s ∧ s < dc then g ic ⟨s.toNat, by omega⟩ else 0)
        else 0 := fun ic ↦ by
      by_cases hic : (ic.1 : ℤ) = r
      · simp only [hic, ↓reduceIte]; exact sum_fin_ite_int_eq dc s (g ic)
      · simp [hic]
    simp_rw [hinner]; exact sum_fin_ite_int_eq dc r _
  rw [hsum2 (ic'.1 : ℤ) (jc'.1 : ℤ), hsum2 ((ic'.1 : ℤ) + 1) (jc'.1 : ℤ),
    hsum2 ((ic'.1 : ℤ) - 1) (jc'.1 : ℤ), hsum2 (ic'.1 : ℤ) ((jc'.1 : ℤ) + 1),
    hsum2 (ic'.1 : ℤ) ((jc'.1 : ℤ) - 1)]
  have hi_in : 0 ≤ (ic'.1 : ℤ) ∧ (ic'.1 : ℤ) < dc := by omega
  have hj_in : 0 ≤ (jc'.1 : ℤ) ∧ (jc'.1 : ℤ) < dc := by omega
  simp only [dite_eq_left hi_in, dite_eq_left hj_in, Int.toNat_natCast, Fin.eta]
  rw [dite_succ_lt_eq ic' (fun i ↦ -1 * v (i, jc') 0),
    dite_sub_one_pos_eq ic' (fun i ↦ -1 * v (i, jc') 0),
    dite_succ_lt_eq jc' (fun j ↦ -1 * v (ic', j) 0),
    dite_sub_one_pos_eq jc' (fun j ↦ -1 * v (ic', j) 0)]
  split_ifs <;> ring

/-- Exact Galerkin coarse-grid matrix relation `Pᵀ * A_f * P = A_c` for the Courant P₁ transfer
matrices and 2D 5-point Dirichlet Poisson matrices across all coarse grid dimensions `dc : ℕ`. -/
theorem amgCoarseMatrix_courant_dirichletPoissonMatrix (dc : ℕ) :
    Matrix.amgCoarseMatrix (courantProlongMatrix dc)ᵀ
      (dirichletPoissonMatrix (2 * dc + 1)) (courantProlongMatrix dc) =
      dirichletPoissonMatrix dc := by
  rw [Matrix.amgCoarseMatrix_def, ← courantRestrictMatrix_eq_transpose dc]
  refine matrix_eq_of_mulVec_eq fun y ↦ ?_
  let v := (grid2DFlatEquiv dc dc 1).symm y
  have hy : y = grid2DFlatEquiv dc dc 1 v := by simp [v]
  rw [hy, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    courantProlongMatrix_mulVec, dirichletPoissonMatrix_mulVec, courantRestrictMatrix_mulVec,
    courantRestrictLM_conv2D_courantProlongLM, dirichletPoissonMatrix_mulVec]

end CourantGalerkin

/-! ### 4. Multilevel V-Cycle Equivalence, Contraction, and Quantitative `3 × 3 → 1 × 1` Rate -/

section MultilevelVCycle

/-- Dyadic interior grid dimension sequence `d_0 = 1`, `d_{J+1} = 2 * d_J + 1` (`= 2^{J+1} - 1`). -/
@[expose] def dirichletGridDim : ℕ → ℕ
  | 0 => 1
  | J + 1 => 2 * dirichletGridDim J + 1

@[simp] theorem dirichletGridDim_zero : dirichletGridDim 0 = 1 := by rfl

@[simp] theorem dirichletGridDim_succ (J : ℕ) :
    dirichletGridDim (J + 1) = 2 * dirichletGridDim J + 1 := by rfl

theorem dirichletGridDim_pos (J : ℕ) : 1 ≤ dirichletGridDim J := by
  induction J with
  | zero => decide
  | succ k ih => rw [dirichletGridDim_succ]; omega

theorem dirichletGridDim_eq (J : ℕ) : dirichletGridDim J = 2 ^ (J + 1) - 1 := by
  induction J with
  | zero => rfl
  | succ k ih =>
    rw [dirichletGridDim_succ, ih]
    have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
    have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    omega

/-- Arbitrary-depth `(J + 1)`-level Courant P₁ Dirichlet Poisson V-cycle on
`Grid2D (dirichletGridDim J) (dirichletGridDim J) 1`, performing one pre-smoothing and one
post-smoothing Richardson step at fine levels and two Richardson steps on the `1 × 1` coarsest
grid. -/
noncomputable def dirichletPoissonVCycle :
    (J : ℕ) → MgCycleLevels (dirichletGridDim J) (dirichletGridDim J) 1
  | 0 => .coarsest .dirichlet dirichletPoissonKernel2D
      [richardsonPoissonKernel2D, richardsonPoissonKernel2D]
  | J + 1 => .fine .dirichlet .dirichlet .dirichlet 0 0 dirichletPoissonKernel2D
      [richardsonPoissonKernel2D] [richardsonPoissonKernel2D]
      bilinearTransferKernel2D bilinearTransferKernel2D (dirichletPoissonVCycle J)

@[simp] theorem dirichletPoissonVCycle_zero :
    dirichletPoissonVCycle 0 = .coarsest .dirichlet dirichletPoissonKernel2D
      [richardsonPoissonKernel2D, richardsonPoissonKernel2D] := by rfl

@[simp] theorem dirichletPoissonVCycle_succ (J : ℕ) :
    dirichletPoissonVCycle (J + 1) =
      .fine .dirichlet .dirichlet .dirichlet 0 0 dirichletPoissonKernel2D
        [richardsonPoissonKernel2D] [richardsonPoissonKernel2D]
        bilinearTransferKernel2D bilinearTransferKernel2D (dirichletPoissonVCycle J) := by rfl

/-- At `J = 1`, `dirichletPoissonVCycle 1` coincides identically with the concrete `3 × 3 → 1 × 1`
two-level cycle `dirichletPoissonTwoLevelVCycle`. -/
theorem dirichletPoissonVCycle_one :
    dirichletPoissonVCycle 1 = dirichletPoissonTwoLevelVCycle := by
  rw [dirichletPoissonTwoLevelVCycle_def]; rfl

@[simp] theorem dirichletPoissonVCycle_topBcA (J : ℕ) :
    (dirichletPoissonVCycle J).topBcA = .dirichlet := by cases J <;> simp

@[simp] theorem dirichletPoissonVCycle_topA (J : ℕ) :
    (dirichletPoissonVCycle J).topA = dirichletPoissonKernel2D := by cases J <;> simp

theorem dirichletPoissonVCycle_numLevels (J : ℕ) :
    (dirichletPoissonVCycle J).numLevels = J + 1 := by
  induction J with
  | zero => simp
  | succ k ih => simp [ih]

theorem dirichletPoissonVCycle_props (J : ℕ) :
    (dirichletPoissonVCycle J).IsSymmetricVCycle ∧
      (dirichletPoissonVCycle J).IsBoundedGeometric 2 3 1 ∧
      (dirichletPoissonVCycle J).coarsestHeight = 1 := by
  induction J with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨hsym, hgeom, hch⟩
    refine ⟨by simp [hsym], ?_, by simp [hch]⟩
    simp only [dirichletPoissonVCycle_succ, MgCycleLevels.isBoundedGeometric_fine]
    refine ⟨le_rfl, le_rfl, by decide, by decide, le_rfl, le_rfl, le_rfl, le_rfl,
      ?_, ?_, hgeom⟩ <;> simp

/-- Canonical equivalence flattening `GridIdx d d 1` onto `Fin (d * d)`. -/
def gridIdxFinEquiv (d : ℕ) : GridIdx d d 1 ≃ Fin (d * d) :=
  (gridIdxUnitEquiv d).trans finProdFinEquiv

/-- Flattened `Fin (d * d)` matrix of `dirichletPoissonMatrix d`. -/
noncomputable def dirichletFinMatrix (d : ℕ) : Matrix (Fin (d * d)) (Fin (d * d)) ℝ :=
  Matrix.reindex (gridIdxFinEquiv d) (gridIdxFinEquiv d) (dirichletPoissonMatrix d)

/-- Flattened `Fin (d * d)` matrix of `richardsonSmootherMatrix d`. -/
noncomputable def richardsonFinMatrix (d : ℕ) : Matrix (Fin (d * d)) (Fin (d * d)) ℝ :=
  Matrix.reindex (gridIdxFinEquiv d) (gridIdxFinEquiv d) (richardsonSmootherMatrix d)

/-- Preconditioner matrix of two consecutive Richardson smoothing steps `B + B * (1 - A * B)`. -/
noncomputable def richardsonTwoStepMatrix (d : ℕ) : Matrix (GridIdx d d 1) (GridIdx d d 1) ℝ :=
  richardsonSmootherMatrix d +
    richardsonSmootherMatrix d * (1 - dirichletPoissonMatrix d * richardsonSmootherMatrix d)

/-- Flattened `Fin (d * d)` matrix of `richardsonTwoStepMatrix d`. -/
noncomputable def richardsonTwoStepFinMatrix (d : ℕ) : Matrix (Fin (d * d)) (Fin (d * d)) ℝ :=
  Matrix.reindex (gridIdxFinEquiv d) (gridIdxFinEquiv d) (richardsonTwoStepMatrix d)

/-- Flattened `Fin ((2 * dc + 1)²) × Fin (dc²)` prolongation matrix of `courantProlongMatrix dc`. -/
noncomputable def courantFinProlongMatrix (dc : ℕ) :
    Matrix (Fin ((2 * dc + 1) * (2 * dc + 1))) (Fin (dc * dc)) ℝ :=
  Matrix.reindex (gridIdxFinEquiv (2 * dc + 1)) (gridIdxFinEquiv dc) (courantProlongMatrix dc)

/-- Multilevel `MgMatrixLevels` hierarchy matching `dirichletPoissonVCycle J` across all depths
`J : ℕ`. -/
noncomputable def dirichletPoissonMatrixHierarchy :
    (J : ℕ) → MgMatrixLevels (dirichletGridDim J * dirichletGridDim J)
  | 0 => .coarsest (dirichletFinMatrix (dirichletGridDim 0))
      (richardsonTwoStepFinMatrix (dirichletGridDim 0))
  | J + 1 =>
      let df := dirichletGridDim (J + 1)
      .fine (dirichletFinMatrix df) (richardsonFinMatrix df) (richardsonFinMatrix df)
        (courantFinProlongMatrix (dirichletGridDim J)) (dirichletPoissonMatrixHierarchy J)

@[simp] theorem dirichletPoissonMatrixHierarchy_topA (J : ℕ) :
    (dirichletPoissonMatrixHierarchy J).topA = dirichletFinMatrix (dirichletGridDim J) := by
  cases J with
  | zero => dsimp only [dirichletPoissonMatrixHierarchy]; rw [MgMatrixLevels.topA_coarsest]
  | succ k => dsimp only [dirichletPoissonMatrixHierarchy]; erw [MgMatrixLevels.topA_fine]

private theorem one_sub_richardsonTwoStepMatrix_mul (d : ℕ) :
    1 - richardsonTwoStepMatrix d * dirichletPoissonMatrix d =
      (1 - richardsonSmootherMatrix d * dirichletPoissonMatrix d) ^ 2 := by
  dsimp only [richardsonTwoStepMatrix]; rw [sq]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc]; abel

private theorem reindex_mgTwoLevelPrecond {I₁ I₂ J₁ J₂ : Type*}
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [Fintype J₁] [Fintype J₂]
    (eI : I₁ ≃ I₂) (eJ : J₁ ≃ J₂)
    (A B_pre B_post : Matrix I₁ I₁ ℝ) (P : Matrix I₁ J₁ ℝ) (W_c : Matrix J₁ J₁ ℝ) :
    Matrix.reindex eI eI (mgTwoLevelPrecond A B_pre B_post P W_c) =
      mgTwoLevelPrecond (Matrix.reindex eI eI A) (Matrix.reindex eI eI B_pre)
        (Matrix.reindex eI eI B_post) (Matrix.reindex eI eJ P) (Matrix.reindex eJ eJ W_c) := by
  rw [mgTwoLevelPrecond_def, mgTwoLevelPrecond_def]; dsimp only
  rw [reindex_add, reindex_add, reindex_mul eI eI eI B_post, reindex_one_sub_mul eI A,
    reindex_add, reindex_mul eI eI eI (P * W_c * Pᵀ), reindex_one_sub_mul eI A,
    reindex_mul eI eJ eI (P * W_c) Pᵀ, reindex_mul eI eJ eJ P W_c, Matrix.transpose_reindex]

/-- Exact convolutional-to-matrix preconditioner correspondence: reindexing the linear map matrix
of `dirichletPoissonVCycle J` along `gridIdxFinEquiv` equals
`(dirichletPoissonMatrixHierarchy J).precond` for every depth `J : ℕ`. -/
theorem reindex_dirichletPoissonVCycle_matrix_eq_precond (J : ℕ) :
    Matrix.reindex (gridIdxFinEquiv (dirichletGridDim J))
      (gridIdxFinEquiv (dirichletGridDim J))
      (grid2DLinToMatrix (dirichletPoissonVCycle J).toLinearMap) =
      (dirichletPoissonMatrixHierarchy J).precond := by
  induction J with
  | zero =>
    let d0 := dirichletGridDim 0
    dsimp only [dirichletPoissonMatrixHierarchy]
    rw [MgMatrixLevels.precond_coarsest]; dsimp only [richardsonTwoStepFinMatrix]
    congr 1; refine matrix_eq_of_mulVec_eq fun x ↦ ?_
    obtain ⟨f, rfl⟩ := (grid2DFlatEquiv d0 d0 1).surjective x
    rw [grid2DLinToMatrix_mulVec, MgCycleLevels.toLinearMap_apply,
      MgCycleLevels.evalZeroInit_def, dirichletPoissonVCycle_zero, MgCycleLevels.eval_coarsest]
    simp only [mgSmoothIter_cons, mgSmoothIter_nil, mgSmoothStep_def, conv2D_zero_grid, sub_zero,
      zero_add]
    dsimp only [d0, richardsonTwoStepMatrix]
    rw [map_add, ← richardsonSmootherMatrix_mulVec, ← richardsonSmootherMatrix_mulVec, map_sub,
      ← dirichletPoissonMatrix_mulVec, ← richardsonSmootherMatrix_mulVec, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  | succ k ih =>
    dsimp only [dirichletPoissonMatrixHierarchy]; erw [MgMatrixLevels.precond_fine]
    rw [← ih]; dsimp only [dirichletFinMatrix, richardsonFinMatrix, courantFinProlongMatrix]
    erw [← reindex_mgTwoLevelPrecond
      (gridIdxFinEquiv (dirichletGridDim (k + 1))) (gridIdxFinEquiv (dirichletGridDim k))]
    congr 1; refine matrix_eq_of_mulVec_eq fun x ↦ ?_
    obtain ⟨f, rfl⟩ :=
      (grid2DFlatEquiv (dirichletGridDim (k + 1)) (dirichletGridDim (k + 1)) 1).surjective x
    rw [grid2DLinToMatrix_mulVec, MgCycleLevels.toLinearMap_apply,
      MgCycleLevels.evalZeroInit_def, dirichletPoissonVCycle_succ, MgCycleLevels.eval_fine]
    dsimp only
    simp only [mgSmoothIter_cons, mgSmoothIter_nil, mgSmoothStep_def, conv2D_zero_grid, sub_zero,
      zero_add]
    revert f
    let dc := dirichletGridDim k
    let df := 2 * dc + 1
    let step (g : Grid2D df df 1) : Grid2D df df 1 :=
      conv2D .dirichlet richardsonPoissonKernel2D g +
        convTranspose2DStride2 .dirichlet 0 df df bilinearTransferKernel2D
          ((dirichletPoissonVCycle k).eval
            (conv2DStride2 .dirichlet 0 dc dc bilinearTransferKernel2D
              (g - conv2D .dirichlet dirichletPoissonKernel2D
                (conv2D .dirichlet richardsonPoissonKernel2D g))) 0)
    change ∀ f : Grid2D df df 1,
      grid2DFlatEquiv df df 1
        (step f + conv2D .dirichlet richardsonPoissonKernel2D
          (f - conv2D .dirichlet dirichletPoissonKernel2D (step f))) =
      mgTwoLevelPrecond (dirichletPoissonMatrix df) (richardsonSmootherMatrix df)
        (richardsonSmootherMatrix df) (courantProlongMatrix dc)
        (grid2DLinToMatrix (dirichletPoissonVCycle k).toLinearMap) *ᵥ grid2DFlatEquiv df df 1 f
    intro f; dsimp only [step]
    rw [← courantRestrictLM_def dc, ← MgCycleLevels.evalZeroInit_def,
      ← MgCycleLevels.toLinearMap_apply, ← courantProlongLM_def dc]
    set uPre := conv2D .dirichlet richardsonPoissonKernel2D f
    set fCoarse := courantRestrictLM dc (f - conv2D .dirichlet dirichletPoissonKernel2D uPre)
    set uCoarse := (dirichletPoissonVCycle k).toLinearMap fCoarse
    set uProl := uPre + courantProlongLM dc uCoarse
    have huPre_vec : grid2DFlatEquiv df df 1 uPre =
        richardsonSmootherMatrix df *ᵥ grid2DFlatEquiv df df 1 f := by
      dsimp [uPre]; rw [richardsonSmootherMatrix_mulVec]
    have hfCoarse_vec : grid2DFlatEquiv dc dc 1 fCoarse =
        (courantProlongMatrix dc)ᵀ *ᵥ
          ((1 - dirichletPoissonMatrix df * richardsonSmootherMatrix df) *ᵥ
            grid2DFlatEquiv df df 1 f) := by
      dsimp [fCoarse]
      rw [← courantRestrictMatrix_eq_transpose dc, ← courantRestrictMatrix_mulVec, map_sub,
        ← dirichletPoissonMatrix_mulVec, huPre_vec, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_mulVec]
    have huCoarse_vec : grid2DFlatEquiv dc dc 1 uCoarse =
        grid2DLinToMatrix (dirichletPoissonVCycle k).toLinearMap *ᵥ
          grid2DFlatEquiv dc dc 1 fCoarse := by dsimp [uCoarse]; rw [grid2DLinToMatrix_mulVec]
    let W₁ := richardsonSmootherMatrix df +
      courantProlongMatrix dc * grid2DLinToMatrix (dirichletPoissonVCycle k).toLinearMap *
        (courantProlongMatrix dc)ᵀ *
        (1 - dirichletPoissonMatrix df * richardsonSmootherMatrix df)
    have huProl_vec : grid2DFlatEquiv df df 1 uProl = W₁ *ᵥ grid2DFlatEquiv df df 1 f := by
      dsimp [uProl, W₁]; rw [map_add, huPre_vec, ← courantProlongMatrix_mulVec, huCoarse_vec,
        hfCoarse_vec]; simp only [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [mgTwoLevelPrecond_def]; change _ = (W₁ + richardsonSmootherMatrix df *
      (1 - dirichletPoissonMatrix df * W₁)) *ᵥ grid2DFlatEquiv df df 1 f
    rw [map_add, ← richardsonSmootherMatrix_mulVec, map_sub, ← dirichletPoissonMatrix_mulVec,
      huProl_vec]
    conv_rhs => rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec]

/-- Inverse-reindexed form of the convolutional-to-matrix V-cycle preconditioner identity. -/
theorem dirichletPoissonVCycle_matrix_eq_reindex_precond (J : ℕ) :
    grid2DLinToMatrix (dirichletPoissonVCycle J).toLinearMap =
      Matrix.reindex (gridIdxFinEquiv (dirichletGridDim J)).symm
        (gridIdxFinEquiv (dirichletGridDim J)).symm
        (dirichletPoissonMatrixHierarchy J).precond := by
  rw [← reindex_dirichletPoissonVCycle_matrix_eq_precond J]; ext i j; simp

/-- Squared `A`-energy contraction factor `(1 - dirichletMinEig d_J / 8) ^ 4` of one symmetric
V-cycle `dirichletPoissonVCycle J`. -/
noncomputable def dirichletVCycleRateSq (J : ℕ) : ℝ :=
  (1 - dirichletMinEig (dirichletGridDim J) / 8) ^ 4

theorem dirichletVCycleRateSq_def (J : ℕ) :
    dirichletVCycleRateSq J = (1 - dirichletMinEig (dirichletGridDim J) / 8) ^ 4 := by rfl

/-- For every depth `J : ℕ`, `0 ≤ dirichletVCycleRateSq J < 1`. -/
theorem dirichletVCycleRateSq_bounds (J : ℕ) :
    0 ≤ dirichletVCycleRateSq J ∧ dirichletVCycleRateSq J < 1 := by
  rw [dirichletVCycleRateSq_def]
  obtain ⟨_, hr1⟩ := richardsonSmoother_rate_bounds (dirichletGridDim J)
  rw [show (1 - dirichletMinEig (dirichletGridDim J) / 8) ^ 4 =
    ((1 - dirichletMinEig (dirichletGridDim J) / 8) ^ 2) ^ 2 by ring]
  exact ⟨sq_nonneg _, by nlinarith⟩

private theorem energyQuad_richardsonFinMatrix_error_le (d : ℕ) (x : Fin (d * d) → ℝ) :
    Matrix.energyQuad (dirichletFinMatrix d)
      ((1 - richardsonFinMatrix d * dirichletFinMatrix d) *ᵥ x) ≤
      (1 - dirichletMinEig d / 8) ^ 2 * Matrix.energyQuad (dirichletFinMatrix d) x := by
  rw [dirichletFinMatrix, richardsonFinMatrix, energyQuad_reindex_error_eq, energyQuad_reindex]
  exact energyQuad_richardsonSmoother_error_le d (x ∘ gridIdxFinEquiv d)

/-- Every level of `dirichletPoissonMatrixHierarchy J` contracts `Matrix.energyQuad` by
`dirichletVCycleRateSq J`. -/
theorem energyQuad_dirichletPoissonMatrixHierarchy_error_le (J : ℕ)
    (e : Fin (dirichletGridDim J * dirichletGridDim J) → ℝ) :
    Matrix.energyQuad (dirichletPoissonMatrixHierarchy J).topA
      ((dirichletPoissonMatrixHierarchy J).errorMatrix *ᵥ e) ≤
      dirichletVCycleRateSq J *
        Matrix.energyQuad (dirichletPoissonMatrixHierarchy J).topA e := by
  induction J with
  | zero =>
    let d0 := dirichletGridDim 0
    let e0 := gridIdxFinEquiv d0
    rw [MgMatrixLevels.errorMatrix_def, dirichletPoissonMatrixHierarchy_topA]
    dsimp only [dirichletPoissonMatrixHierarchy]
    rw [MgMatrixLevels.precond_coarsest]
    have h1 := (reindex_one_sub_mul e0
      (richardsonTwoStepMatrix d0) (dirichletPoissonMatrix d0)).symm
    change 1 - richardsonTwoStepFinMatrix d0 * dirichletFinMatrix d0 = _ at h1
    have h2 := (reindex_one_sub_mul e0
      (richardsonSmootherMatrix d0) (dirichletPoissonMatrix d0)).symm
    change 1 - richardsonFinMatrix d0 * dirichletFinMatrix d0 = _ at h2
    have hmat : 1 - richardsonTwoStepFinMatrix d0 * dirichletFinMatrix d0 =
        (1 - richardsonFinMatrix d0 * dirichletFinMatrix d0) ^ 2 := by
      rw [h1, one_sub_richardsonTwoStepMatrix_mul, sq, reindex_mul e0 e0 e0, ← h2]
      exact (sq _).symm
    rw [hmat, dirichletVCycleRateSq_def,
      show (1 - dirichletMinEig d0 / 8) ^ 4 = ((1 - dirichletMinEig d0 / 8) ^ 2) ^ 2 by ring]
    exact Matrix.energyQuad_pow_mulVec_le (sq_nonneg _)
      (energyQuad_richardsonFinMatrix_error_le d0) 2 e
  | succ k ih =>
    let dc := dirichletGridDim k
    let df := dirichletGridDim (k + 1)
    have hdf : df = 2 * dc + 1 := dirichletGridDim_succ k
    have hpd : (dirichletFinMatrix df).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (Matrix.isHermitian_iff_isSymm.mpr ?_) fun x hx ↦ ?_
      · rw [Matrix.IsSymm, dirichletFinMatrix, Matrix.transpose_reindex,
          (isSymm_dirichletPoissonMatrix df).eq]
      · rw [star_trivial, ← Matrix.energyQuad_apply, dirichletFinMatrix, energyQuad_reindex]
        refine (posDef_dirichletPoissonMatrix df).energyQuad_pos fun hy0 ↦ hx ?_
        ext i; simpa using congrFun hy0 ((gridIdxFinEquiv df).symm i)
    have hinj : Function.Injective (courantFinProlongMatrix dc).mulVec := fun x y hxy ↦ by
      have hsub : courantProlongMatrix dc *ᵥ (x ∘ gridIdxFinEquiv dc) =
          courantProlongMatrix dc *ᵥ (y ∘ gridIdxFinEquiv dc) := by
        ext idx_f
        have hi := congrFun hxy (gridIdxFinEquiv (2 * dc + 1) idx_f)
        rw [courantFinProlongMatrix, reindex_mulVec_apply, reindex_mulVec_apply] at hi
        simpa using hi
      ext j; simpa using congrFun (courantProlongMatrix_mulVec_injective dc hsub)
        ((gridIdxFinEquiv dc).symm j)
    have hgal : (dirichletPoissonMatrixHierarchy k).topA =
        Matrix.amgCoarseMatrix (courantFinProlongMatrix dc)ᵀ
          (dirichletFinMatrix (2 * dc + 1)) (courantFinProlongMatrix dc) := by
      rw [dirichletPoissonMatrixHierarchy_topA, Matrix.amgCoarseMatrix_def]
      dsimp only [dc, courantFinProlongMatrix, dirichletFinMatrix]
      rw [Matrix.transpose_reindex, ← reindex_mul, ← reindex_mul, ← Matrix.amgCoarseMatrix_def,
        amgCoarseMatrix_courant_dirichletPoissonMatrix]
    have hWc : ∀ z : Fin (dc * dc) → ℝ,
        Matrix.energyQuad
          (Matrix.amgCoarseMatrix (courantFinProlongMatrix dc)ᵀ
            (dirichletFinMatrix (2 * dc + 1)) (courantFinProlongMatrix dc))
          ((1 - (dirichletPoissonMatrixHierarchy k).precond *
            Matrix.amgCoarseMatrix (courantFinProlongMatrix dc)ᵀ
              (dirichletFinMatrix (2 * dc + 1)) (courantFinProlongMatrix dc)) *ᵥ z) ≤
          dirichletVCycleRateSq k *
            Matrix.energyQuad
              (Matrix.amgCoarseMatrix (courantFinProlongMatrix dc)ᵀ
                (dirichletFinMatrix (2 * dc + 1)) (courantFinProlongMatrix dc)) z :=
      fun z ↦ by simpa only [← hgal, ← MgMatrixLevels.errorMatrix_def] using ih z
    rw [MgMatrixLevels.errorMatrix_def, dirichletPoissonMatrixHierarchy_topA]
    dsimp only [dirichletPoissonMatrixHierarchy]; erw [MgMatrixLevels.precond_fine]
    have hbound := energyQuad_mgTwoLevelPrecond_error_le (hdf ▸ hpd) hinj
      (dirichletVCycleRateSq_bounds k).2.le hWc (sq_nonneg _)
      (energyQuad_richardsonFinMatrix_error_le (2 * dc + 1))
      (energyQuad_richardsonFinMatrix_error_le (2 * dc + 1)) e
    rw [show (1 - dirichletMinEig (2 * dc + 1) / 8) ^ 2 *
        (1 - dirichletMinEig (2 * dc + 1) / 8) ^ 2 = dirichletVCycleRateSq (k + 1) by
      rw [dirichletVCycleRateSq_def, dirichletGridDim_succ]; ring] at hbound
    exact hbound

/-- Explicit contraction constant `c_J = 1 / (1 - (1 - dirichletMinEig d_J / 8) ^ 2) > 1` such that
`1 - 1 / c_J = (1 - dirichletMinEig d_J / 8) ^ 2`. -/
noncomputable def dirichletVCycleConst (J : ℕ) : ℝ :=
  1 / (1 - (1 - dirichletMinEig (dirichletGridDim J) / 8) ^ 2)

theorem dirichletVCycleConst_def (J : ℕ) :
    dirichletVCycleConst J = 1 / (1 - (1 - dirichletMinEig (dirichletGridDim J) / 8) ^ 2) := by rfl

theorem one_lt_dirichletVCycleConst (J : ℕ) : 1 < dirichletVCycleConst J := by
  rw [dirichletVCycleConst_def]
  have hbase : 0 < 1 - dirichletMinEig (dirichletGridDim J) / 8 := by
    linarith [dirichletMinEig_le_four (dirichletGridDim_pos J)]
  have hr_pos : 0 < (1 - dirichletMinEig (dirichletGridDim J) / 8) ^ 2 := by positivity
  have hr_lt := (richardsonSmoother_rate_bounds (dirichletGridDim J)).2
  rw [lt_div_iff₀ (by linarith)]; linarith

theorem one_sub_inv_dirichletVCycleConst (J : ℕ) :
    1 - 1 / dirichletVCycleConst J = (1 - dirichletMinEig (dirichletGridDim J) / 8) ^ 2 := by
  rw [dirichletVCycleConst_def]
  have hne : 1 - (1 - dirichletMinEig (dirichletGridDim J) / 8) ^ 2 ≠ 0 := by
    linarith [(richardsonSmoother_rate_bounds (dirichletGridDim J)).2]
  field_simp [hne]; ring

private theorem energyQuad_dirichletPoissonVCycle_error_le (J : ℕ)
    (v : GridIdx (dirichletGridDim J) (dirichletGridDim J) 1 → ℝ) :
    let d := dirichletGridDim J
    let A := dirichletPoissonMatrix d
    let W_Mg := grid2DLinToMatrix (dirichletPoissonVCycle J).toLinearMap
    Matrix.energyQuad A ((1 - W_Mg * A) *ᵥ v) ≤
      (1 - 1 / dirichletVCycleConst J) ^ 2 * Matrix.energyQuad A v := by
  dsimp only
  let d := dirichletGridDim J
  let z : Fin (d * d) → ℝ := v ∘ (gridIdxFinEquiv d).symm
  have hv : z ∘ gridIdxFinEquiv d = v := by ext idx; simp [z]
  have hcontr := energyQuad_dirichletPoissonMatrixHierarchy_error_le J z
  rw [MgMatrixLevels.errorMatrix_def, dirichletPoissonMatrixHierarchy_topA,
    ← reindex_dirichletPoissonVCycle_matrix_eq_precond J, dirichletFinMatrix,
    energyQuad_reindex_error_eq, energyQuad_reindex, hv, dirichletVCycleRateSq_def] at hcontr
  rw [one_sub_inv_dirichletVCycleConst,
    show ((1 - dirichletMinEig d / 8) ^ 2) ^ 2 = (1 - dirichletMinEig d / 8) ^ 4 by ring]
  exact hcontr

/-- Single-cycle `A`-energy norm contraction `‖u - W_{Mg}(A * u)‖_A ≤ (1 - 1 / c_J) ‖u‖_A` for the
`(J + 1)`-level Courant P₁ Dirichlet V-cycle `dirichletPoissonVCycle J`. -/
theorem energyNorm_sub_dirichletPoissonVCycle_le (J : ℕ)
    (u : Grid2D (dirichletGridDim J) (dirichletGridDim J) 1) :
    let d := dirichletGridDim J
    let A := dirichletPoissonMatrix d
    A.energyNorm (WithLp.toLp 2 (grid2DFlatEquiv d d 1
      (u - (dirichletPoissonVCycle J).evalZeroInit
        (conv2D .dirichlet dirichletPoissonKernel2D u)))) ≤
      (1 - 1 / dirichletVCycleConst J) *
        A.energyNorm (WithLp.toLp 2 (grid2DFlatEquiv d d 1 u)) := by
  dsimp only
  let d := dirichletGridDim J
  have hvec : grid2DFlatEquiv d d 1
      (u - (dirichletPoissonVCycle J).evalZeroInit
        (conv2D .dirichlet dirichletPoissonKernel2D u)) =
      (1 - grid2DLinToMatrix (dirichletPoissonVCycle J).toLinearMap *
        dirichletPoissonMatrix d) *ᵥ grid2DFlatEquiv d d 1 u := by
    dsimp only [d]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      dirichletPoissonMatrix_mulVec, grid2DLinToMatrix_mulVec,
      MgCycleLevels.toLinearMap_apply, map_sub]
  have hr_nn : 0 ≤ 1 - 1 / dirichletVCycleConst J := by
    rw [one_sub_inv_dirichletVCycleConst]; exact sq_nonneg _
  have hq := energyQuad_dirichletPoissonVCycle_error_le J (grid2DFlatEquiv d d 1 u)
  dsimp only at hq
  rw [hvec, Matrix.energyNorm_eq_sqrt_energyQuad, Matrix.energyNorm_eq_sqrt_energyQuad]
  calc Real.sqrt (Matrix.energyQuad (dirichletPoissonMatrix d) _)
    _ ≤ Real.sqrt ((1 - 1 / dirichletVCycleConst J) ^ 2 *
          Matrix.energyQuad (dirichletPoissonMatrix d) (grid2DFlatEquiv d d 1 u)) :=
          Real.sqrt_le_sqrt hq
    _ = (1 - 1 / dirichletVCycleConst J) *
          Real.sqrt (Matrix.energyQuad (dirichletPoissonMatrix d) (grid2DFlatEquiv d d 1 u)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr_nn]

/-- Geometric `l`-iteration `A`-energy error decay `(1 - 1 / c_J) ^ l` for zero-initialized
V-cycle iterations `(dirichletPoissonVCycle J).iterSolve f 0 l`. -/
theorem energyNorm_sub_dirichletPoissonVCycle_iterSolve_zero_le (J : ℕ)
    {f u_star : Grid2D (dirichletGridDim J) (dirichletGridDim J) 1}
    (hsol : conv2D .dirichlet dirichletPoissonKernel2D u_star = f) (l : ℕ) :
    let d := dirichletGridDim J
    let A := dirichletPoissonMatrix d
    A.energyNorm (WithLp.toLp 2
        (grid2DFlatEquiv d d 1 (u_star - (dirichletPoissonVCycle J).iterSolve f 0 l))) ≤
      (1 - 1 / dirichletVCycleConst J) ^ l *
        A.energyNorm (WithLp.toLp 2 (grid2DFlatEquiv d d 1 u_star)) := by
  dsimp only
  let d := dirichletGridDim J
  have hf_vec : grid2DFlatEquiv d d 1 f =
      dirichletPoissonMatrix d *ᵥ grid2DFlatEquiv d d 1 u_star := by
    dsimp only [d]; rw [← hsol, dirichletPoissonMatrix_mulVec]
  have hiter := grid2DFlatEquiv_iterSolve (dirichletPoissonVCycle J) f 0 l
  rw [dirichletPoissonVCycle_topBcA, dirichletPoissonVCycle_topA, ← dirichletPoissonMatrix_def,
    hf_vec, map_zero] at hiter
  have hr_nn : 0 ≤ 1 - 1 / dirichletVCycleConst J := by
    rw [one_sub_inv_dirichletVCycleConst]; exact sq_nonneg _
  rw [map_sub, hiter, ← sub_zero (grid2DFlatEquiv d d 1 u_star), sub_mgMatrixIterSolve_eq]
  simp only [sub_zero]
  have hpow := Matrix.energyQuad_pow_mulVec_le (sq_nonneg (1 - 1 / dirichletVCycleConst J))
    (energyQuad_dirichletPoissonVCycle_error_le J) l (grid2DFlatEquiv d d 1 u_star)
  rw [← pow_mul, mul_comm 2 l, pow_mul] at hpow
  dsimp only [d] at hpow ⊢
  rw [Matrix.energyNorm_eq_sqrt_energyQuad, Matrix.energyNorm_eq_sqrt_energyQuad]
  calc Real.sqrt (Matrix.energyQuad (dirichletPoissonMatrix (dirichletGridDim J)) _)
    _ ≤ Real.sqrt (((1 - 1 / dirichletVCycleConst J) ^ l) ^ 2 *
          Matrix.energyQuad (dirichletPoissonMatrix (dirichletGridDim J))
            (grid2DFlatEquiv (dirichletGridDim J) (dirichletGridDim J) 1 u_star)) :=
          Real.sqrt_le_sqrt hpow
    _ = (1 - 1 / dirichletVCycleConst J) ^ l *
          Real.sqrt
            (Matrix.energyQuad (dirichletPoissonMatrix (dirichletGridDim J))
              (grid2DFlatEquiv (dirichletGridDim J) (dirichletGridDim J) 1 u_star)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hr_nn l)]

/-- Exact half-angle value `sin²(π / 8) = (2 - √2) / 4`. -/
theorem sin_pi_div_eight_sq : Real.sin (Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4 := by
  have hcos := Real.cos_two_mul' (Real.pi / 8)
  rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at hcos
  linarith [Real.sin_sq_add_cos_sq (Real.pi / 8)]

/-- Lower eigenvalue bound `1 ≤ dirichletMinEig 3` on the `3 × 3` interior Dirichlet grid. -/
theorem one_le_dirichletMinEig_three : 1 ≤ dirichletMinEig 3 := by
  rw [dirichletMinEig_def, show Real.pi / (2 * ((3 : ℕ) + 1 : ℝ)) = Real.pi / 8 by norm_num,
    sin_pi_div_eight_sq]
  have hsqrt : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
  linarith

/-- Explicit rational contraction rate bound `1 - 1 / c ≤ 49 / 64` for the two-level `3 × 3 → 1 × 1`
Courant P₁ Dirichlet V-cycle (`J = 1`). -/
theorem dirichletTwoLevel_rate_le_49_div_64 : 1 - 1 / dirichletVCycleConst 1 ≤ 49 / 64 := by
  rw [one_sub_inv_dirichletVCycleConst 1]; change (1 - dirichletMinEig 3 / 8) ^ 2 ≤ 49 / 64
  nlinarith [one_le_dirichletMinEig_three, dirichletMinEig_le_eight 3]

/-- Quantitative single-cycle contraction `≤ (49 / 64) ‖u‖_A` for `dirichletPoissonTwoLevelVCycle`
on `Grid2D 3 3 1`. -/
theorem energyNorm_sub_dirichletPoissonTwoLevelVCycle_le (u : Grid2D 3 3 1) :
    (dirichletPoissonMatrix 3).energyNorm (WithLp.toLp 2
      (grid2DFlatEquiv 3 3 1
        (u - dirichletPoissonTwoLevelVCycle.evalZeroInit
          (conv2D .dirichlet dirichletPoissonKernel2D u)))) ≤
      (49 / 64 : ℝ) *
        (dirichletPoissonMatrix 3).energyNorm (WithLp.toLp 2 (grid2DFlatEquiv 3 3 1 u)) := by
  have h1 := energyNorm_sub_dirichletPoissonVCycle_le 1 u; dsimp only at h1
  erw [dirichletPoissonVCycle_one] at h1
  exact le_trans h1
    (mul_le_mul_of_nonneg_right dirichletTwoLevel_rate_le_49_div_64
      (Matrix.energyNorm_nonneg _ _))

/-- Quantitative `l`-step iterative convergence `≤ (49 / 64) ^ l ‖u_star‖_A` for
`dirichletPoissonTwoLevelVCycle.iterSolve f 0 l` on `Grid2D 3 3 1`. -/
theorem energyNorm_sub_dirichletPoissonTwoLevelVCycle_iterSolve_le
    {f u_star : Grid2D 3 3 1}
    (hsol : conv2D .dirichlet dirichletPoissonKernel2D u_star = f) (l : ℕ) :
    (dirichletPoissonMatrix 3).energyNorm (WithLp.toLp 2
      (grid2DFlatEquiv 3 3 1 (u_star - dirichletPoissonTwoLevelVCycle.iterSolve f 0 l))) ≤
      (49 / 64 : ℝ) ^ l *
        (dirichletPoissonMatrix 3).energyNorm (WithLp.toLp 2 (grid2DFlatEquiv 3 3 1 u_star)) := by
  have hsol' : conv2D .dirichlet dirichletPoissonKernel2D
      (u_star : Grid2D (dirichletGridDim 1) (dirichletGridDim 1) 1) = f := hsol
  have h1 := energyNorm_sub_dirichletPoissonVCycle_iterSolve_zero_le 1 hsol' l; dsimp only at h1
  erw [dirichletPoissonVCycle_one] at h1
  have hr_nn : 0 ≤ 1 - 1 / dirichletVCycleConst 1 := by
    rw [one_sub_inv_dirichletVCycleConst]; exact sq_nonneg _
  exact le_trans h1 (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hr_nn dirichletTwoLevel_rate_le_49_div_64 l)
    (Matrix.energyNorm_nonneg _ _))

end MultilevelVCycle

end Papers.arxiv_2310_19809
