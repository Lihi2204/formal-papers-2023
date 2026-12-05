module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Kirsten, Luca Saluzzi, "A
   multilinear HJB-POD method for the optimal control of PDEs", arXiv:2305.08803 (v1),
   https://arxiv.org/abs/2305.08803. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HadamardProduct
public import Papers.arxiv_2305_08803.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Multilinear HO-POD-DEIM Model Reduction, Implementation Properties, and PDE Array Models

This module formalizes Sections 3.1, 3.2, 3.3, 4.1–4.3, and the semilinear PDE array
discretizations of Section 7 of Gerhard Kirsten and Luca Saluzzi, *A multilinear HJB-POD method
for the optimal control of PDEs* (`arXiv:2305.08803v1`).

## Main declarations

- `eq_modeProd_iff_reindex_modeUnfold_eq`, `eq_modeEndo_iff_modeUnfold_eq`,
  `kronecker_mulVec_vecLinearEquiv`, `modeKronOp_three_mulVec_eq_vecLinearEquiv`,
  `kronecker_transpose_eq`, `kronecker_mul_kronecker_eq`, `opNorm_toEuclideanCLM_kronecker`,
  `l2_opNorm_modeKronOp`, `opNorm_toEuclideanCLM_modeKronOp`: Section 3.1 tensor mode unfoldings,
  Kronecker-vectorization identities `\eqref{kronproperty}`–`\eqref{kronproperty2}`, and Euclidean
  spectral norm multiplicativity across `2` and `d` modes.
- `podReducedRHS_eq_transpose_mulVec`, `deimSelectionMatrix_transpose_mulVec_deimApproxNonlinear`,
  `deimApproxNonlinear_of_entrywise`: Section 3.2 vector POD-DEIM interpolation exactness and
  `O(|ρ|)` entrywise evaluation.
- `kroneckerModeSumMatrix_mulVec`, `arrayModeSumOp_fin_two_eq_sylvester`,
  `hoPodLift_eq_hoPodKronBasis_mulVec`, `hoPodProject_eq_transpose_hoPodKronBasis_mulVec`,
  `hoPodProject_comp_hoPodLift`, `hoPodKronBasis_transpose_mul_kroneckerModeSumMatrix_mul`,
  `arrayModeSumOp_hoPodReducedModeMatrix`, `satisfiesSingularValueCriterion`,
  `sq_frobeniusNorm_sub_hoPodLift_hoPodProject`,
  `hoDeimApprox_eq_hoPodKronBasis_mul_hoDeimKronProj_mulVec`,
  `multilinearContract_deimSelectionMatrix_of_entrywise`: Section 3.3 multilinear array
  discretization, Sylvester `d = 2` representation, HO-POD Galerkin compression `\eqref{ABC}`,
  STHOSVD truncation `\eqref{kselect}`, and HO-DEIM `\eqref{tensordeim}`–`\eqref{tensoreq}`.
- `shouldIncludeSnapshot`, `frobeniusNorm_sub_le_of_not_shouldIncludeSnapshot`,
  `tuckerNodeRecovery`, `fullTensorStorageSize`, `tuckerStorageSize`,
  `tuckerStorageSize_three_sixty_twenty_lt`, `arraySemiImplicitStep`,
  `arraySemiImplicitStep_eq_semiImplicitRedStep`,
  `forall_isArraySemiImplicitStep_iff_isSemiImplicitRedSeq`: Sections 4.1–4.3 snapshot selection
  `\eqref{snapcond}`, low-rank Tucker tree storage, and array vs. vectorized semi-implicit
  equivalence `\eqref{tensorlinearsystem}`.
- `advectionDiffusionModeMatrix`, `advectionDiffusionArrayRHS`, `quadraticRunningCost`,
  `quadraticFinalCost`, `allenCahnCubic`, `allenCahnArrayNonlinear`, `burgersConvectiveTerm`,
  `burgersArrayRHS`, `burgersRunningCost`, `burgersFinalCost`: Section 7 benchmark semilinear PDE
  array models (`\eqref{pde_1}`, `\eqref{pde1}`, `\eqref{hamburger3d}`, `\eqref{cost_test}`).

## Source correspondence

- `KS_JSC.tex` lines 450–636, 702–761, 1284–1568.
-/

public section

namespace Papers.arxiv_2305_08803

open Set
open scoped InnerProductSpace Matrix Kronecker Matrix.Norms.L2Operator

/-! ### 1. Tensor Mode Unfoldings & Kronecker–Vectorization Identities (Section 3.1) -/

section TensorBasics

/-- Row-index equivalence `Fin (Function.update n m p m) ≃ Fin p` for rectangular mode products. -/
def modeProdRowEquiv {d : ℕ} (n : Fin d → ℕ) (m : Fin d) (p : ℕ) :
    Fin (Function.update n m p m) ≃ Fin p :=
  finCongr (Function.update_self m p n)

/-- Column-index equivalence on inactive modes `j ≠ m` for rectangular mode products. -/
def modeProdColEquiv {d : ℕ} (n : Fin d → ℕ) (m : Fin d) (p : ℕ) :
    ((j : {j : Fin d // j ≠ m}) → Fin (Function.update n m p j.1)) ≃
      ((j : {j : Fin d // j ≠ m}) → Fin (n j.1)) :=
  Equiv.piCongrRight fun j ↦ finCongr (Function.update_of_ne j.2 p n)

private lemma modeUnfold_injective {d : ℕ} {n : Fin d → ℕ} (m : Fin d) :
    Function.Injective (Matrix.modeUnfold (R := ℝ) (n := n) m) := by
  intro Q₁ Q₂ hQ; ext idx
  have hval := congr_fun (congr_fun hQ (idx m)) (fun j ↦ idx j.1)
  have hidx : (fun j : Fin d ↦ if h : j = m then h ▸ idx m else idx j) = idx :=
    funext fun j ↦ by
      split_ifs with hj
      · subst hj; rfl
      · rfl
  simpa only [Matrix.modeUnfold_apply, hidx] using hval

/-- Mode-`m` unfolding of `Matrix.modeProd m M T` equals `M * Matrix.modeUnfold m T` (`KS_JSC.tex`
line 458). -/
theorem reindex_modeUnfold_modeProd {d : ℕ} {n : Fin d → ℕ} (m : Fin d) {p : ℕ}
    (M : Matrix (Fin p) (Fin (n m)) ℝ) (T : TensorIdx d n → ℝ) :
    Matrix.reindex (modeProdRowEquiv n m p) (modeProdColEquiv n m p)
        (Matrix.modeUnfold m (Matrix.modeProd m M T)) = M * Matrix.modeUnfold m T := by
  ext i rest
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.modeUnfold_apply, Matrix.modeProd_apply,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  · congr 1; simp [modeProdRowEquiv]
  · rw [Matrix.modeUnfold_apply]; congr 1; ext j
    by_cases hj : j = m
    · subst hj; simp
    · simp [Matrix.updateModeIndex_ne hj, modeProdColEquiv, hj]

/-- Rectangular mode-product unfolding equivalence `Q = T ×_m M ↔ Q_{(m)} = M T_{(m)}`
(`KS_JSC.tex` line 458). -/
theorem eq_modeProd_iff_reindex_modeUnfold_eq {d : ℕ} {n : Fin d → ℕ} (m : Fin d) {p : ℕ}
    (M : Matrix (Fin p) (Fin (n m)) ℝ) (T : TensorIdx d n → ℝ)
    (Q : TensorIdx d (Function.update n m p) → ℝ) :
    Q = Matrix.modeProd m M T ↔
      Matrix.reindex (modeProdRowEquiv n m p) (modeProdColEquiv n m p)
        (Matrix.modeUnfold m Q) = M * Matrix.modeUnfold m T := by
  rw [← reindex_modeUnfold_modeProd m M T]
  exact ⟨fun h ↦ h ▸ rfl, fun h ↦ modeUnfold_injective m ((Matrix.reindex _ _).injective h)⟩

/-- Square mode-`m` unfolding identity `(T ×_m M)_{(m)} = M T_{(m)}` (`KS_JSC.tex` line 458). -/
theorem modeUnfold_modeEndo {d : ℕ} {n : Fin d → ℕ} (m : Fin d)
    (M : Matrix (Fin (n m)) (Fin (n m)) ℝ) (T : TensorIdx d n → ℝ) :
    Matrix.modeUnfold m (Matrix.modeEndo m M T) = M * Matrix.modeUnfold m T := by
  rw [Matrix.modeEndo_def, Matrix.modeUnfold_multilinearContract, Matrix.singleModeEndo_same]
  have hone : (fun j : {j : Fin d // j ≠ m} ↦
      Matrix.singleModeEndo (Θ := fun k ↦ Fin (n k)) m M j.1) = fun _ ↦ (1 : Matrix _ _ ℝ) :=
    funext fun j ↦ Matrix.singleModeEndo_ne (Θ := fun k ↦ Fin (n k)) m M j.2
  rw [hone, Matrix.modeKronOp_one, Matrix.transpose_one, Matrix.mul_one]

/-- Square mode-product unfolding equivalence `Q = T ×_m M ↔ Q_{(m)} = M T_{(m)}` (`KS_JSC.tex`
line 458). -/
theorem eq_modeEndo_iff_modeUnfold_eq {d : ℕ} {n : Fin d → ℕ} (m : Fin d)
    (M : Matrix (Fin (n m)) (Fin (n m)) ℝ) (T Q : TensorIdx d n → ℝ) :
    Q = Matrix.modeEndo m M T ↔ Matrix.modeUnfold m Q = M * Matrix.modeUnfold m T := by
  rw [← modeUnfold_modeEndo m M T]
  exact ⟨fun h ↦ h ▸ rfl, fun h ↦ modeUnfold_injective m h⟩

/-- Kronecker–vectorization identity `(M ⊗ N) vec(X) = vec(N X Mᵀ)` (`\eqref{kronproperty}`,
`KS_JSC.tex` line 472). -/
theorem kronecker_mulVec_vecLinearEquiv {m₁ m₂ n₁ n₂ : Type*} [Fintype m₂] [Fintype n₂]
    (M : Matrix m₁ m₂ ℝ) (N : Matrix n₁ n₂ ℝ) (X : Matrix n₂ m₂ ℝ) :
    (M ⊗ₖ N) *ᵥ Matrix.vecLinearEquiv ℝ n₂ m₂ X =
      Matrix.vecLinearEquiv ℝ n₁ m₁ (N * X * Mᵀ) := by
  rw [Matrix.coe_vecLinearEquiv, Matrix.coe_vecLinearEquiv]
  exact Matrix.kronecker_mulVec_vec N X M

/-- Lateral-slice index equivalence `Fin n₂ × Fin n₁ ≃ ((j : {j : Fin 3 // j ≠ 2}) → Fin (n j))`
for third-mode unfolding (`KS_JSC.tex` lines 453–456). -/
def thirdOrderLateralEquiv (n₁ n₂ n₃ : ℕ) :
    (Fin n₂ × Fin n₁) ≃ ((j : {j : Fin 3 // j ≠ 2}) → Fin (![n₁, n₂, n₃] j.1)) where
  toFun p := fun ⟨j, hj⟩ ↦
    match j, hj with
    | 0, _ => p.2
    | 1, _ => p.1
    | 2, hj => False.elim (hj rfl)
  invFun rest := (rest ⟨1, by decide⟩, rest ⟨0, by decide⟩)
  left_inv p := by ext <;> rfl
  right_inv rest := by
    ext ⟨j, hj⟩; fin_cases j
    · rfl
    · rfl
    · exact False.elim (hj rfl)

/-- Colexicographic index equivalence `TensorIdx 3 ![n₁, n₂, n₃] ≃ Fin n₃ × (Fin n₂ × Fin n₁)`
(`KS_JSC.tex` lines 469, 477). -/
def thirdOrderVecEquiv (n₁ n₂ n₃ : ℕ) :
    TensorIdx 3 ![n₁, n₂, n₃] ≃ Fin n₃ × (Fin n₂ × Fin n₁) where
  toFun idx := (idx 2, (idx 1, idx 0))
  invFun p := fun | 0 => p.2.2 | 1 => p.2.1 | 2 => p.1
  left_inv idx := by ext j; fin_cases j <;> rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

/-- Heterogeneous 3-mode matrix family `(N, M, L)` on `![m₁, m₂, m₃]` and `![n₁, n₂, n₃]`
(`KS_JSC.tex` line 477). -/
def thirdOrderModeMatrices {m₁ m₂ m₃ n₁ n₂ n₃ : ℕ}
    (N : Matrix (Fin m₁) (Fin n₁) ℝ) (M : Matrix (Fin m₂) (Fin n₂) ℝ)
    (L : Matrix (Fin m₃) (Fin n₃) ℝ) :
    (k : Fin 3) → Matrix (Fin (![m₁, m₂, m₃] k)) (Fin (![n₁, n₂, n₃] k)) ℝ
  | 0 => N
  | 1 => M
  | 2 => L

/-- Transposed third-mode unfolding `X = 𝒳_{(3)}ᵀ` indexed on `(Fin n₂ × Fin n₁) × Fin n₃`
(`KS_JSC.tex` lines 453–456, 474). -/
def thirdOrderMode3UnfoldTranspose {n₁ n₂ n₃ : ℕ} (𝒳 : TensorIdx 3 ![n₁, n₂, n₃] → ℝ) :
    Matrix (Fin n₂ × Fin n₁) (Fin n₃) ℝ :=
  ((Matrix.modeUnfold (2 : Fin 3) 𝒳)ᵀ).submatrix (thirdOrderLateralEquiv n₁ n₂ n₃) (finCongr rfl)

/-- Coordinate evaluation of `thirdOrderMode3UnfoldTranspose`. -/
@[simp, grind =]
theorem thirdOrderMode3UnfoldTranspose_apply {n₁ n₂ n₃ : ℕ} (𝒳 : TensorIdx 3 ![n₁, n₂, n₃] → ℝ)
    (p : Fin n₂ × Fin n₁) (i₃ : Fin n₃) :
    thirdOrderMode3UnfoldTranspose 𝒳 p i₃ =
      𝒳 ((thirdOrderVecEquiv n₁ n₂ n₃).symm (i₃, p)) := by
  change Matrix.modeUnfold (2 : Fin 3) 𝒳 (finCongr rfl i₃) (thirdOrderLateralEquiv n₁ n₂ n₃ p) = _
  rw [Matrix.modeUnfold_apply]
  congr 1; ext j; fin_cases j <;> rfl

/-- Vectorization of `X = 𝒳_{(3)}ᵀ` agrees with colexicographic vectorization of `𝒳`. -/
theorem vecLinearEquiv_thirdOrderMode3UnfoldTranspose {n₁ n₂ n₃ : ℕ}
    (𝒳 : TensorIdx 3 ![n₁, n₂, n₃] → ℝ) :
    Matrix.vecLinearEquiv ℝ (Fin n₂ × Fin n₁) (Fin n₃) (thirdOrderMode3UnfoldTranspose 𝒳) =
      𝒳 ∘ (thirdOrderVecEquiv n₁ n₂ n₃).symm := by
  ext ⟨i₃, i₂, i₁⟩; simp [thirdOrderMode3UnfoldTranspose_apply]

/-- Third-order Kronecker–vec identity `(L ⊗ M ⊗ N) vec(𝒳) = vec((M ⊗ N) X Lᵀ)` in nested
Kronecker form (`\eqref{kronproperty2}`, `KS_JSC.tex` line 477). -/
theorem kronecker_three_mulVec_eq_vecLinearEquiv {m₁ m₂ m₃ n₁ n₂ n₃ : ℕ}
    (N : Matrix (Fin m₁) (Fin n₁) ℝ) (M : Matrix (Fin m₂) (Fin n₂) ℝ)
    (L : Matrix (Fin m₃) (Fin n₃) ℝ) (𝒳 : TensorIdx 3 ![n₁, n₂, n₃] → ℝ) :
    (L ⊗ₖ (M ⊗ₖ N)) *ᵥ (𝒳 ∘ (thirdOrderVecEquiv n₁ n₂ n₃).symm) =
      Matrix.vecLinearEquiv ℝ (Fin m₂ × Fin m₁) (Fin m₃)
        ((M ⊗ₖ N) * thirdOrderMode3UnfoldTranspose 𝒳 * Lᵀ) := by
  rw [← vecLinearEquiv_thirdOrderMode3UnfoldTranspose 𝒳]
  exact kronecker_mulVec_vecLinearEquiv L (M ⊗ₖ N) (thirdOrderMode3UnfoldTranspose 𝒳)

/-- Third-order Kronecker–vec identity linking `Matrix.modeKronOp (thirdOrderModeMatrices N M L)`
with `vec((M ⊗ N) X Lᵀ)` where `X = (Matrix.modeUnfold 2 𝒳)ᵀ` (`\eqref{kronproperty2}`,
`KS_JSC.tex` lines 476–478). -/
theorem modeKronOp_three_mulVec_eq_vecLinearEquiv {m₁ m₂ m₃ n₁ n₂ n₃ : ℕ}
    (N : Matrix (Fin m₁) (Fin n₁) ℝ) (M : Matrix (Fin m₂) (Fin n₂) ℝ)
    (L : Matrix (Fin m₃) (Fin n₃) ℝ) (𝒳 : TensorIdx 3 ![n₁, n₂, n₃] → ℝ) :
    (Matrix.modeKronOp (thirdOrderModeMatrices N M L) *ᵥ 𝒳) ∘
        (thirdOrderVecEquiv m₁ m₂ m₃).symm =
      Matrix.vecLinearEquiv ℝ (Fin m₂ × Fin m₁) (Fin m₃)
        ((M ⊗ₖ N) * thirdOrderMode3UnfoldTranspose 𝒳 * Lᵀ) := by
  rw [← kronecker_three_mulVec_eq_vecLinearEquiv N M L 𝒳]
  ext ⟨j₃, j₂, j₁⟩
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct]
  rw [← (thirdOrderVecEquiv n₁ n₂ n₃).sum_comp]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hprod : Matrix.modeKronOp (thirdOrderModeMatrices N M L)
      ((thirdOrderVecEquiv m₁ m₂ m₃).symm (j₃, j₂, j₁)) idx =
      N j₁ (idx 0) * M j₂ (idx 1) * L j₃ (idx 2) := by
    rw [Matrix.modeKronOp_apply, Fin.prod_univ_three]; rfl
  have hkron : (L ⊗ₖ (M ⊗ₖ N)) (j₃, j₂, j₁) (thirdOrderVecEquiv n₁ n₂ n₃ idx) =
      L j₃ (idx 2) * (M j₂ (idx 1) * N j₁ (idx 0)) := rfl
  have hsymm : (thirdOrderVecEquiv n₁ n₂ n₃).symm (thirdOrderVecEquiv n₁ n₂ n₃ idx) = idx :=
    (thirdOrderVecEquiv n₁ n₂ n₃).symm_apply_apply idx
  rw [hprod, hkron, hsymm]; ring

/-- Kronecker property (i): `(M ⊗ N)ᵀ = Mᵀ ⊗ Nᵀ` (`KS_JSC.tex` line 479). -/
theorem kronecker_transpose_eq {m₁ m₂ n₁ n₂ : Type*} (M : Matrix m₁ m₂ ℝ) (N : Matrix n₁ n₂ ℝ) :
    (M ⊗ₖ N)ᵀ = Mᵀ ⊗ₖ Nᵀ :=
  Matrix.transpose_kronecker M N

/-- Kronecker property (ii): `(M₁ ⊗ N₁)(M₂ ⊗ N₂) = (M₁ M₂) ⊗ (N₁ N₂)` (`KS_JSC.tex` line 479). -/
theorem kronecker_mul_kronecker_eq {m₁ m₂ m₃ n₁ n₂ n₃ : Type*} [Fintype m₂] [Fintype n₂]
    (M₁ : Matrix m₁ m₂ ℝ) (N₁ : Matrix n₁ n₂ ℝ) (M₂ : Matrix m₂ m₃ ℝ) (N₂ : Matrix n₂ n₃ ℝ) :
    (M₁ ⊗ₖ N₁) * (M₂ ⊗ₖ N₂) = (M₁ * M₂) ⊗ₖ (N₁ * N₂) :=
  (Matrix.mul_kronecker_mul M₁ M₂ N₁ N₂).symm

/-- Kronecker property (iii): Euclidean spectral norm multiplicativity `‖M ⊗ N‖₂ = ‖M‖₂ ‖N‖₂`
(`KS_JSC.tex` line 479). -/
theorem opNorm_toEuclideanCLM_kronecker {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (M : Matrix m m ℝ) (N : Matrix n n ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M ⊗ₖ N)‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) N‖ := by
  rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_toEuclideanCLM,
    Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_kronecker]

private lemma l2_opNorm_reindex_le {m m' n n' : Type*} [Fintype m] [Fintype m'] [Fintype n]
    [Fintype n'] [DecidableEq n] [DecidableEq n'] (e₁ : m ≃ m') (e₂ : n ≃ n')
    (M : Matrix m n ℝ) : ‖Matrix.reindex e₁ e₂ M‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun y' ↦ ?_
  let y : EuclideanSpace ℝ n := WithLp.toLp 2 (y'.ofLp ∘ e₂)
  have hy : ‖y‖ = ‖y'‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact e₂.sum_comp fun q ↦ ‖y'.ofLp q‖ ^ 2
  have hact : ‖(Matrix.reindex e₁ e₂ M).toEuclideanLin y'‖ = ‖M.toEuclideanLin y‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← e₁.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun v ↦ ‖v‖ ^ 2) ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rw [← e₂.sum_comp]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [y]
  change ‖(Matrix.reindex e₁ e₂ M).toEuclideanLin y'‖ ≤ ‖M‖ * ‖y'‖
  rw [hact, ← hy]; exact M.l2_opNorm_mulVec y

private lemma l2_opNorm_reindex {m m' n n' : Type*} [Fintype m] [Fintype m'] [Fintype n]
    [Fintype n'] [DecidableEq n] [DecidableEq n'] (e₁ : m ≃ m') (e₂ : n ≃ n')
    (M : Matrix m n ℝ) : ‖Matrix.reindex e₁ e₂ M‖ = ‖M‖ := by
  refine le_antisymm (l2_opNorm_reindex_le e₁ e₂ M) ?_
  simpa [Matrix.reindex_symm] using l2_opNorm_reindex_le e₁.symm e₂.symm (Matrix.reindex e₁ e₂ M)

private def zeroModeEquiv (Φ : Fin 0 → Type*) : ((m : Fin 0) → Φ m) ≃ Unit where
  toFun _ := ()
  invFun _ := fun m ↦ m.elim0
  left_inv _ := funext fun m ↦ m.elim0
  right_inv _ := rfl

private def succModeEquiv {d : ℕ} (Φ : Fin (d + 1) → Type*) :
    ((m : Fin (d + 1)) → Φ m) ≃ Φ 0 × ((m : Fin d) → Φ m.succ) where
  toFun f := (f 0, fun m ↦ f m.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv _ := funext fun m ↦ Fin.cases rfl (fun _ ↦ rfl) m
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- Rectangular `d`-mode Euclidean spectral norm multiplicativity
`‖modeKronOp A‖₂ = ∏_{m=0}^{d-1} ‖A_m‖₂` (`KS_JSC.tex` line 479). -/
theorem l2_opNorm_modeKronOp {d : ℕ} {Ω Θ : Fin d → Type*} [∀ m, Fintype (Ω m)]
    [∀ m, Fintype (Θ m)] [∀ m, DecidableEq (Θ m)] (A : (m : Fin d) → Matrix (Ω m) (Θ m) ℝ) :
    ‖Matrix.modeKronOp A‖ = ∏ m : Fin d, ‖A m‖ := by
  induction d with
  | zero =>
    have hEq : Matrix.modeKronOp A =
        Matrix.reindex (zeroModeEquiv Ω).symm (zeroModeEquiv Θ).symm (1 : Matrix Unit Unit ℝ) := by
      ext i j; simp [Matrix.modeKronOp_apply]
    have hone : ‖(1 : Matrix Unit Unit ℝ)‖ = 1 := by
      refine le_antisymm ?_ ?_
      · rw [Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
        have hy : (1 : Matrix Unit Unit ℝ).toEuclideanLin y = y := by ext; simp
        change ‖(1 : Matrix Unit Unit ℝ).toEuclideanLin y‖ ≤ 1 * ‖y‖
        rw [hy, one_mul]
      · let u : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
        have hu : ‖u‖ = 1 := by
          have hsq : ‖u‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [u]
          nlinarith [norm_nonneg u]
        have hact : (1 : Matrix Unit Unit ℝ).toEuclideanLin u = u := by ext; simp
        have hle := (1 : Matrix Unit Unit ℝ).l2_opNorm_mulVec u
        change ‖(1 : Matrix Unit Unit ℝ).toEuclideanLin u‖ ≤
          ‖(1 : Matrix Unit Unit ℝ)‖ * ‖u‖ at hle
        rw [hact, hu, mul_one] at hle
        exact hle
    rw [hEq, l2_opNorm_reindex, hone, Fin.prod_univ_zero]
  | succ d ih =>
    have hsplit : Matrix.reindex (succModeEquiv Ω) (succModeEquiv Θ) (Matrix.modeKronOp A) =
        A 0 ⊗ₖ Matrix.modeKronOp (fun m : Fin d ↦ A m.succ) := by
      ext ⟨i₀, i'⟩ ⟨j₀, j'⟩
      simp [succModeEquiv, Matrix.modeKronOp_apply, Fin.prod_univ_succ, Matrix.kroneckerMap_apply]
    rw [← l2_opNorm_reindex (succModeEquiv Ω) (succModeEquiv Θ) (Matrix.modeKronOp A), hsplit,
      Matrix.l2_opNorm_kronecker, ih (fun m ↦ A m.succ), Fin.prod_univ_succ]

/-- Square `d`-mode Euclidean spectral norm multiplicativity for `Matrix.toEuclideanCLM`
(`KS_JSC.tex` line 479). -/
theorem opNorm_toEuclideanCLM_modeKronOp {d : ℕ} {Θ : Fin d → Type*} [∀ m, Fintype (Θ m)]
    [∀ m, DecidableEq (Θ m)] (A : (m : Fin d) → Matrix (Θ m) (Θ m) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.modeKronOp A)‖ =
      ∏ m : Fin d, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A m)‖ := by
  rw [Matrix.l2_opNorm_toEuclideanCLM, l2_opNorm_modeKronOp]
  exact Finset.prod_congr rfl fun m _ ↦ (Matrix.l2_opNorm_toEuclideanCLM (A m)).symm

end TensorBasics

/-! ### 2. Vector POD-DEIM Properties (Section 3.2) -/

section VectorPodDeim

/-- Galerkin projection factorization `podReducedRHS V_k L f ŷ u s = V_kᵀ f_full(V_k ŷ, u, s)`
(`\eqref{eq2reduced}`, `KS_JSC.tex` line 506). -/
theorem podReducedRHS_eq_transpose_mulVec {ι κ U_sp : Type*} [Fintype ι] [Fintype κ]
    (V_k : Matrix ι κ ℝ) (L_mat : Matrix ι ι ℝ) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ))
    (yhat : κ → ℝ) (u : U_sp) (s : ℝ) :
    podReducedRHS V_k L_mat f_nl yhat u s =
      V_kᵀ *ᵥ semilinearRHS L_mat f_nl (V_k *ᵥ yhat) u s := by
  simp [podReducedRHS_def, semilinearRHS_def, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- DEIM interpolation exactness `Pᵀ \widetilde{f}(ŷ, u, s) = Pᵀ f(V_k ŷ, u, s)` (`KS_JSC.tex`
lines 516–518). -/
theorem deimSelectionMatrix_transpose_mulVec_deimApproxNonlinear {ι κ ρ U_sp : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype ρ] [DecidableEq ρ]
    (Φ_p : Matrix ι ρ ℝ) (p : ρ → ι) (hInv : IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * Φ_p))
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (V_k : Matrix ι κ ℝ) (yhat : κ → ℝ) (u : U_sp)
    (s : ℝ) :
    (Matrix.deimSelectionMatrix p)ᵀ *ᵥ deimApproxNonlinear Φ_p p f_nl V_k yhat u s =
      (Matrix.deimSelectionMatrix p)ᵀ *ᵥ f_nl (V_k *ᵥ yhat) u s := by
  rw [deimApproxNonlinear_def]
  exact Matrix.deimProj_interp_eq hInv (f_nl (V_k *ᵥ yhat) u s)

/-- Pointwise DEIM exactness at each selected interpolation index `p j` (`KS_JSC.tex` line 517). -/
theorem deimApproxNonlinear_apply_selected {ι κ ρ U_sp : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype ρ] [DecidableEq ρ]
    (Φ_p : Matrix ι ρ ℝ) (p : ρ → ι) (hInv : IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * Φ_p))
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (V_k : Matrix ι κ ℝ) (yhat : κ → ℝ) (u : U_sp)
    (s : ℝ) (j : ρ) :
    deimApproxNonlinear Φ_p p f_nl V_k yhat u s (p j) = f_nl (V_k *ᵥ yhat) u s (p j) := by
  have h := congr_fun
    (deimSelectionMatrix_transpose_mulVec_deimApproxNonlinear Φ_p p hInv f_nl V_k yhat u s) j
  simpa only [Matrix.transpose_deimSelectionMatrix_mulVec, Function.comp_apply] using h

/-- Elementwise DEIM evaluation `\widetilde{f}(ŷ, u, s) = Φ_p (Pᵀ Φ_p)⁻¹ f(Pᵀ V_k ŷ, u, s)`,
evaluating `φ` only at the `|ρ|` selected points `p j` (`KS_JSC.tex` lines 520–524). -/
theorem deimApproxNonlinear_of_entrywise {ι κ ρ U_sp : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype ρ] [DecidableEq ρ]
    (Φ_p : Matrix ι ρ ℝ) (p : ρ → ι) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ))
    (φ : ι → ℝ → U_sp → ℝ → ℝ) (V_k : Matrix ι κ ℝ) (yhat : κ → ℝ) (u : U_sp) (s : ℝ)
    (hf : ∀ y i, f_nl y u s i = φ i (y i) u s) :
    deimApproxNonlinear Φ_p p f_nl V_k yhat u s =
      (Φ_p * ((Matrix.deimSelectionMatrix p)ᵀ * Φ_p)⁻¹) *ᵥ
        (fun j ↦ φ (p j) ((((Matrix.deimSelectionMatrix p)ᵀ * V_k) *ᵥ yhat) j) u s) := by
  rw [deimApproxNonlinear_def, Matrix.deimProj_def, ← Matrix.mulVec_mulVec]
  congr 1; ext j
  rw [Matrix.transpose_deimSelectionMatrix_mulVec, Function.comp_apply, hf, ← Matrix.mulVec_mulVec,
    Matrix.transpose_deimSelectionMatrix_mulVec, Function.comp_apply]

end VectorPodDeim

/-! ### 3. Multilinear Array Discretization, HO-POD, and HO-DEIM (Section 3.3) -/

section MultilinearHOPodDeim

/-- Separable Kronecker-sum matrix action equals `arrayModeSumOp` (`L vec(𝒴) = vec(𝒜(𝒴))`,
`\eqref{A3}`, `KS_JSC.tex` lines 551–554). -/
theorem kroneckerModeSumMatrix_mulVec {d : ℕ} {n : Fin d → ℕ}
    (A : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ) (Y : TensorIdx d n → ℝ) :
    kroneckerModeSumMatrix A *ᵥ Y = arrayModeSumOp A Y := by
  rw [kroneckerModeSumMatrix_def, Matrix.sepKronOp_mulVec, arrayModeSumOp_def]
  exact Finset.sum_congr rfl fun m _ ↦ (Matrix.modeEndo_def m (A m) Y).symm

/-- Two-dimensional Sylvester operator representation `\mathcal{A}(\mathcal{Y}) = A_1 Y + Y A_2ᵀ`
for `d = 2` (`KS_JSC.tex` line 551, footnote 1). -/
theorem arrayModeSumOp_fin_two_eq_sylvester {n : Fin 2 → ℕ}
    (A : (m : Fin 2) → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (Y_mat : Matrix (Fin (n 0)) (Fin (n 1)) ℝ) (Y : TensorIdx 2 n → ℝ)
    (hY : ∀ idx : TensorIdx 2 n, Y idx = Y_mat (idx 0) (idx 1)) (idx : TensorIdx 2 n) :
    arrayModeSumOp A Y idx = (A 0 * Y_mat + Y_mat * (A 1)ᵀ) (idx 0) (idx 1) := by
  rw [arrayModeSumOp_def, Fin.sum_univ_two, Pi.add_apply, Matrix.add_apply,
    Matrix.modeEndo_apply, Matrix.modeEndo_apply, Matrix.mul_apply, Matrix.mul_apply]
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [hY]; simp
  · refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [hY]; simp [mul_comm]

/-- HO-POD multilinear lift equals multiplication by `hoPodKronBasis V` (`KS_JSC.tex` lines 569,
1014). -/
theorem hoPodLift_eq_hoPodKronBasis_mulVec {d : ℕ} {n k : Fin d → ℕ}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ) (Yhat : TensorIdx d k → ℝ) :
    hoPodLift V Yhat = hoPodKronBasis V *ᵥ Yhat := by
  rw [hoPodLift_def, hoPodKronBasis_def, Matrix.modeKronOp_mulVec]

/-- HO-POD multilinear projection equals multiplication by `(hoPodKronBasis V)ᵀ` (`KS_JSC.tex`
lines 575, 1014). -/
theorem hoPodProject_eq_transpose_hoPodKronBasis_mulVec {d : ℕ} {n k : Fin d → ℕ}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ) (X : TensorIdx d n → ℝ) :
    hoPodProject V X = (hoPodKronBasis V)ᵀ *ᵥ X := by
  rw [hoPodProject_def, hoPodKronBasis_def, Matrix.modeKronOp_transpose, Matrix.modeKronOp_mulVec]

/-- Under modewise column orthonormality `V_mᵀ V_m = I`, `(hoPodProject V ∘ hoPodLift V) Ŷ = Ŷ`. -/
theorem hoPodProject_comp_hoPodLift {d : ℕ} {n k : Fin d → ℕ}
    {V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ}
    (hV : ∀ m : Fin d, (V m).IsOrthonormalCols) (Yhat : TensorIdx d k → ℝ) :
    (hoPodProject V ∘ hoPodLift V) Yhat = Yhat := by
  simp only [Function.comp_apply, hoPodProject_def, hoPodLift_def,
    Matrix.multilinearContract_multilinearContract]
  rw [show (fun m : Fin d ↦ (V m)ᵀ * V m) = fun _ ↦ 1 from
    funext fun m ↦ Matrix.isOrthonormalCols_iff.mp (hV m), Matrix.multilinearContract_one]

/-- Pointwise form `hoPodProject V (hoPodLift V Ŷ) = Ŷ` under modewise orthonormal columns. -/
theorem hoPodProject_hoPodLift {d : ℕ} {n k : Fin d → ℕ}
    {V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ}
    (hV : ∀ m : Fin d, (V m).IsOrthonormalCols) (Yhat : TensorIdx d k → ℝ) :
    hoPodProject V (hoPodLift V Yhat) = Yhat :=
  hoPodProject_comp_hoPodLift hV Yhat

/-- Lifting the HO-POD projection contracts along `V_m V_mᵀ` (`\eqref{snapcond}`, `KS_JSC.tex`
line 711). -/
theorem hoPodLift_hoPodProject {d : ℕ} {n k : Fin d → ℕ}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ) (Y : TensorIdx d n → ℝ) :
    hoPodLift V (hoPodProject V Y) = Matrix.multilinearContract (fun m ↦ V m * (V m)ᵀ) Y := by
  rw [hoPodLift_def, hoPodProject_def, Matrix.multilinearContract_multilinearContract]

/-- Galerkin compression `V_Yᵀ L V_Y = kroneckerModeSumMatrix (hoPodReducedModeMatrix V A)` when
each `V_m` has orthonormal columns (`\eqref{ABC}`, `KS_JSC.tex` lines 585–587). -/
theorem hoPodKronBasis_transpose_mul_kroneckerModeSumMatrix_mul {d : ℕ} {n k : Fin d → ℕ}
    {V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ}
    (hV : ∀ m : Fin d, (V m).IsOrthonormalCols)
    (A : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ) :
    (hoPodKronBasis V)ᵀ * kroneckerModeSumMatrix A * hoPodKronBasis V =
      kroneckerModeSumMatrix (hoPodReducedModeMatrix V A) := by
  rw [hoPodKronBasis_def, kroneckerModeSumMatrix_def, kroneckerModeSumMatrix_def,
    Matrix.transpose_modeKronOp_mul_sepKronOp_mul_self]
  congr 1; funext m m'
  by_cases hm : m' = m
  · subst hm
    rw [Matrix.singleModeEndo_same, Matrix.singleModeEndo_same, hoPodReducedModeMatrix_def]
  · rw [Matrix.singleModeEndo_ne (Θ := fun j ↦ Fin (n j)) m (A m) hm,
      Matrix.singleModeEndo_ne (Θ := fun j ↦ Fin (k j)) m _ hm, Matrix.mul_one,
      Matrix.isOrthonormalCols_iff.mp (hV m')]

/-- Array-form Galerkin compression `\widehat{\mathcal{A}}(\widehat{\mathcal{Y}}) =
\mathcal{A}(\widehat{\mathcal{Y}} \bigtimes_m V_m) \bigtimes_m V_mᵀ` (`\eqref{ABC}`, `KS_JSC.tex`
lines 585–587). -/
theorem arrayModeSumOp_hoPodReducedModeMatrix {d : ℕ} {n k : Fin d → ℕ}
    {V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ}
    (hV : ∀ m : Fin d, (V m).IsOrthonormalCols)
    (A : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ) (Yhat : TensorIdx d k → ℝ) :
    arrayModeSumOp (hoPodReducedModeMatrix V A) Yhat =
      hoPodProject V (arrayModeSumOp A (hoPodLift V Yhat)) := by
  rw [← kroneckerModeSumMatrix_mulVec, ← kroneckerModeSumMatrix_mulVec,
    hoPodLift_eq_hoPodKronBasis_mulVec, hoPodProject_eq_transpose_hoPodKronBasis_mulVec,
    ← hoPodKronBasis_transpose_mul_kroneckerModeSumMatrix_mul hV A, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]

/-- Singular-value relative tail-energy truncation criterion `\eqref{kselect}` (`KS_JSC.tex`
lines 612–615). -/
def satisfiesSingularValueCriterion (σ : ℕ → ℝ) (k_m κ : ℕ) (τ : ℝ) : Prop :=
  k_m ≤ κ ∧ 0 < τ ∧ τ < 1 ∧
    Real.sqrt (∑ i ∈ Finset.Icc (k_m + 1) κ, σ i ^ 2) <
      τ * Real.sqrt (∑ i ∈ Finset.Icc 1 κ, σ i ^ 2)

/-- Definitional expansion of `satisfiesSingularValueCriterion`. -/
theorem satisfiesSingularValueCriterion_def (σ : ℕ → ℝ) (k_m κ : ℕ) (τ : ℝ) :
    satisfiesSingularValueCriterion σ k_m κ τ =
      (k_m ≤ κ ∧ 0 < τ ∧ τ < 1 ∧
        Real.sqrt (∑ i ∈ Finset.Icc (k_m + 1) κ, σ i ^ 2) <
          τ * Real.sqrt (∑ i ∈ Finset.Icc 1 κ, σ i ^ 2)) := by rfl

/-- Squared tail-energy characterization `∑_{i = k_m + 1}^κ σ_i² < τ² ∑_{i = 1}^κ σ_i²` of
`\eqref{kselect}` (`KS_JSC.tex` lines 612–615). -/
theorem satisfiesSingularValueCriterion_iff_sq (σ : ℕ → ℝ) (k_m κ : ℕ) (τ : ℝ) :
    satisfiesSingularValueCriterion σ k_m κ τ ↔
      k_m ≤ κ ∧ 0 < τ ∧ τ < 1 ∧
        (∑ i ∈ Finset.Icc (k_m + 1) κ, σ i ^ 2) < τ ^ 2 * ∑ i ∈ Finset.Icc 1 κ, σ i ^ 2 := by
  rw [satisfiesSingularValueCriterion_def]
  refine and_congr_right fun _ ↦ and_congr_right fun hτ ↦ and_congr_right fun _ ↦ ?_
  have htail_nn : 0 ≤ ∑ i ∈ Finset.Icc (k_m + 1) κ, σ i ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htot_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 κ, σ i ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · intro hlt
    have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt htail_nn, mul_pow, Real.sq_sqrt htot_nn] at hsq
  · intro hlt
    have hsq : Real.sqrt (∑ i ∈ Finset.Icc (k_m + 1) κ, σ i ^ 2) ^ 2 <
        (τ * Real.sqrt (∑ i ∈ Finset.Icc 1 κ, σ i ^ 2)) ^ 2 := by
      rwa [Real.sq_sqrt htail_nn, mul_pow, Real.sq_sqrt htot_nn]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

/-- Retained singular-value energy lower bound `(1 - τ²) ∑_{i=1}^κ σ_i² < ∑_{i=1}^{k_m} σ_i²`
under `satisfiesSingularValueCriterion` (`\eqref{kselect}`, `KS_JSC.tex` lines 612–615). -/
theorem retained_energy_gt_of_satisfiesSingularValueCriterion {σ : ℕ → ℝ} {k_m κ : ℕ} {τ : ℝ}
    (h : satisfiesSingularValueCriterion σ k_m κ τ) :
    (1 - τ ^ 2) * (∑ i ∈ Finset.Icc 1 κ, σ i ^ 2) < ∑ i ∈ Finset.Icc 1 k_m, σ i ^ 2 := by
  obtain ⟨hkm, -, -, hsq⟩ := (satisfiesSingularValueCriterion_iff_sq σ k_m κ τ).mp h
  have hunion : Finset.Icc 1 k_m ∪ Finset.Icc (k_m + 1) κ = Finset.Icc 1 κ := by
    ext i; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 k_m) (Finset.Icc (k_m + 1) κ) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂; simp only [Finset.mem_Icc] at hi₁ hi₂; omega
  have hsum := Finset.sum_union hdisj (f := fun i ↦ σ i ^ 2)
  rw [hunion] at hsum; linarith

/-- STHOSVD sequential Pythagorean Frobenius projection error identity for
`hoPodLift ∘ hoPodProject` (`KS_JSC.tex` lines 596–605, 711). -/
theorem sq_frobeniusNorm_sub_hoPodLift_hoPodProject {d : ℕ} {n k : Fin d → ℕ}
    {V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ}
    (hV : ∀ m : Fin d, (V m).IsOrthonormalCols) (Y : TensorIdx d n → ℝ) :
    Matrix.frobeniusNorm (Y - hoPodLift V (hoPodProject V Y)) ^ 2 =
      ∑ m : Fin d,
        Matrix.frobeniusNorm (Matrix.multilinearContract (Matrix.prefixProjMatrix V m.1) Y -
          Matrix.modeEndo m (V m * (V m)ᵀ)
            (Matrix.multilinearContract (Matrix.prefixProjMatrix V m.1) Y)) ^ 2 := by
  rw [hoPodLift_hoPodProject]
  exact Matrix.sq_frobeniusNorm_sub_multilinearContract_proj_eq_sum hV Y

private lemma modeKronOp_nonsing_inv {d : ℕ} {r : Fin d → ℕ}
    (M : (m : Fin d) → Matrix (Fin (r m)) (Fin (r m)) ℝ) :
    (Matrix.modeKronOp M)⁻¹ = Matrix.modeKronOp (fun m ↦ (M m)⁻¹) := by
  by_cases hall : ∀ m : Fin d, IsUnit (M m)
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.modeKronOp_mul, show (fun m : Fin d ↦ M m * (M m)⁻¹) = fun _ ↦ 1 from
      funext fun m ↦ Matrix.mul_nonsing_inv (M m) ((Matrix.isUnit_iff_isUnit_det _).mp (hall m)),
      Matrix.modeKronOp_one]
  · push Not at hall
    obtain ⟨m₀, hm₀⟩ := hall
    have hdet₀ : ¬ IsUnit (M m₀).det := mt (Matrix.isUnit_iff_isUnit_det (M m₀)).mpr hm₀
    have hinv₀ : (M m₀)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit (M m₀) hdet₀
    have hrhs : Matrix.modeKronOp (fun m ↦ (M m)⁻¹) = 0 := by
      ext i j; rw [Matrix.modeKronOp_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ m₀) (by simp [hinv₀])
    rw [hrhs]
    rcases isEmpty_or_nonempty (TensorIdx d r) with hemp | hne
    · exact Subsingleton.elim _ _
    · obtain ⟨idx₀⟩ := hne
      have hnot_inj : ¬ Function.Injective (M m₀).mulVec :=
        mt Matrix.mulVec_injective_iff_isUnit.mp hm₀
      rw [Function.Injective] at hnot_inj; push Not at hnot_inj
      obtain ⟨u, v, huv_eq, huv_ne⟩ := hnot_inj
      let v₀ : Fin (r m₀) → ℝ := u - v
      have hv₀_ne : v₀ ≠ 0 := sub_ne_zero.mpr huv_ne
      have hv₀_ker : M m₀ *ᵥ v₀ = 0 := by rw [Matrix.mulVec_sub, huv_eq, sub_self]
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv₀_ne
      let fac : (m : Fin d) → Fin (r m) → ℝ := fun m ↦
        if h : m = m₀ then h ▸ v₀ else Pi.single (idx₀ m) 1
      let w : TensorIdx d r → ℝ := Matrix.outerProd fac
      have hw_ne : w ≠ 0 := by
        intro hw
        have hval := congr_fun hw (Function.update idx₀ m₀ j₀)
        simp only [w, Matrix.outerProd_apply, Pi.zero_apply] at hval
        refine (Finset.prod_ne_zero_iff.mpr fun m _ ↦ ?_) hval
        by_cases hm : m = m₀
        · subst hm; simpa [fac] using hj₀
        · simp [fac, hm]
      have hw_ker : Matrix.modeKronOp M *ᵥ w = 0 := by
        rw [Matrix.modeKronOp_mulVec, Matrix.multilinearContract_outerProd]
        ext i; rw [Matrix.outerProd_apply, Pi.zero_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ m₀) (by simp [fac, hv₀_ker])
      have hnot_unit : ¬ IsUnit (Matrix.modeKronOp M) := by
        rw [← Matrix.mulVec_injective_iff_isUnit]
        intro hinj; exact hw_ne (hinj (by simpa using hw_ker))
      exact Matrix.nonsing_inv_apply_not_isUnit (Matrix.modeKronOp M)
        (mt (Matrix.isUnit_iff_isUnit_det _).mpr hnot_unit)

/-- Vectorization equivalence of HO-DEIM: `hoDeimApprox` equals `(V_Yᵀ \mathbb{P}) *ᵥ F_arr`
(`\eqref{tensordeim}`, `KS_JSC.tex` lines 619–628 and 1014–1022). -/
theorem hoDeimApprox_eq_hoPodKronBasis_mul_hoDeimKronProj_mulVec {d : ℕ} {n k r : Fin d → ℕ}
    {U_sp : Type*} (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ)
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m))
    (B : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (F_arr : (TensorIdx d n → ℝ) → (TensorIdx d n → ℝ) → U_sp → ℝ → (TensorIdx d n → ℝ))
    (Yhat : TensorIdx d k → ℝ) (u : U_sp) (s : ℝ) :
    hoDeimApprox V Φ p B F_arr Yhat u s =
      ((hoPodKronBasis V)ᵀ * hoDeimKronProj Φ p) *ᵥ
        F_arr (arrayModeSumOp B (hoPodLift V Yhat)) (hoPodLift V Yhat) u s := by
  rw [hoDeimApprox_def, ← Matrix.modeKronOp_mulVec]
  congr 1
  rw [hoPodKronBasis_def, hoDeimKronProj_def, Matrix.deimProj_def, hoDeimKronBasis_def,
    hoDeimKronSelection_def, Matrix.modeKronOp_transpose, Matrix.modeKronOp_transpose,
    Matrix.modeKronOp_mul, modeKronOp_nonsing_inv, ← Matrix.mul_assoc, Matrix.modeKronOp_mul,
    Matrix.modeKronOp_mul, Matrix.modeKronOp_mul]
  congr 1; funext m; simp only [hoDeimModeFactor_def, Matrix.mul_assoc]

/-- Contracting any tensor `X` along `(Matrix.deimSelectionMatrix (p m))ᵀ` in every mode extracts
the sub-tensor `j ↦ X (fun m ↦ p m (j m))` (`KS_JSC.tex` lines 632–635). -/
theorem multilinearContract_transpose_deimSelectionMatrix {d : ℕ} {n r : Fin d → ℕ}
    (p : (m : Fin d) → Fin (r m) → Fin (n m)) (X : TensorIdx d n → ℝ) (j : TensorIdx d r) :
    Matrix.multilinearContract (fun m ↦ (Matrix.deimSelectionMatrix (p m))ᵀ) X j =
      X (fun m ↦ p m (j m)) := by
  rw [Matrix.multilinearContract_apply,
    Finset.sum_eq_single (fun m ↦ p m (j m)) (fun θ _ hne ↦ ?_)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  · have hone : (∏ m : Fin d, (Matrix.deimSelectionMatrix (p m))ᵀ (j m) (p m (j m))) = 1 :=
      Finset.prod_eq_one fun m _ ↦ by simp [Matrix.deimSelectionMatrix_apply]
    rw [hone, one_mul]
  · obtain ⟨m, hm⟩ := Function.ne_iff.mp hne
    rw [Finset.prod_eq_zero (Finset.mem_univ m)
      (by simp [Matrix.deimSelectionMatrix_apply, hm]), zero_mul]

/-- Elementwise HO-DEIM sub-tensor commutation `\eqref{tensoreq}` (`KS_JSC.tex` lines 630–635). -/
theorem multilinearContract_deimSelectionMatrix_of_entrywise {d : ℕ} {n r : Fin d → ℕ}
    {U_sp : Type*} (p : (m : Fin d) → Fin (r m) → Fin (n m))
    (F_arr : (TensorIdx d n → ℝ) → (TensorIdx d n → ℝ) → U_sp → ℝ → (TensorIdx d n → ℝ))
    (φ : TensorIdx d n → ℝ → ℝ → U_sp → ℝ → ℝ) (Z W : TensorIdx d n → ℝ) (u : U_sp) (s : ℝ)
    (hF : ∀ Z' W' idx, F_arr Z' W' u s idx = φ idx (Z' idx) (W' idx) u s) :
    Matrix.multilinearContract (fun m ↦ (Matrix.deimSelectionMatrix (p m))ᵀ) (F_arr Z W u s) =
      fun j ↦ φ (fun m ↦ p m (j m))
        (Matrix.multilinearContract (fun m ↦ (Matrix.deimSelectionMatrix (p m))ᵀ) Z j)
        (Matrix.multilinearContract (fun m ↦ (Matrix.deimSelectionMatrix (p m))ᵀ) W j) u s := by
  ext j; simp only [multilinearContract_transpose_deimSelectionMatrix]; exact hF Z W _

/-- Full compressed HO-DEIM formula evaluating an entrywise nonlinearity `F_arr` only at the
`∏ m, r m` selected multi-indices (`\eqref{tensordeim}`–`\eqref{tensoreq}`, `KS_JSC.tex`
lines 619–635). -/
theorem hoDeimApprox_of_entrywise {d : ℕ} {n k r : Fin d → ℕ} {U_sp : Type*}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ)
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m))
    (B : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (F_arr : (TensorIdx d n → ℝ) → (TensorIdx d n → ℝ) → U_sp → ℝ → (TensorIdx d n → ℝ))
    (φ : TensorIdx d n → ℝ → ℝ → U_sp → ℝ → ℝ) (Yhat : TensorIdx d k → ℝ) (u : U_sp) (s : ℝ)
    (hF : ∀ Z' W' idx, F_arr Z' W' u s idx = φ idx (Z' idx) (W' idx) u s) :
    hoDeimApprox V Φ p B F_arr Yhat u s =
      Matrix.multilinearContract
        (fun m ↦ (V m)ᵀ * Φ m * ((Matrix.deimSelectionMatrix (p m))ᵀ * Φ m)⁻¹)
        (fun j ↦ φ (fun m ↦ p m (j m))
          (Matrix.multilinearContract (fun m ↦ (Matrix.deimSelectionMatrix (p m))ᵀ)
            (arrayModeSumOp B (hoPodLift V Yhat)) j)
          (Matrix.multilinearContract (fun m ↦ (Matrix.deimSelectionMatrix (p m))ᵀ)
            (hoPodLift V Yhat) j) u s) := by
  rw [hoDeimApprox_def, ← multilinearContract_deimSelectionMatrix_of_entrywise p F_arr φ _ _ u s hF,
    Matrix.multilinearContract_multilinearContract]
  congr 1; funext m; exact hoDeimModeFactor_def V Φ p m

end MultilinearHOPodDeim

/-! ### 4. Implementation Properties: Snapshot Selection, Tucker Storage & Array Simulation -/

section ImplementationProperties

/-- Relative Frobenius projection-error criterion `\eqref{snapcond}` for snapshot inclusion,
guarded by `0 < Matrix.frobeniusNorm Y` (`KS_JSC.tex` lines 710–712). -/
def shouldIncludeSnapshot {d : ℕ} {n k : Fin d → ℕ}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ) (Y : TensorIdx d n → ℝ) (τ : ℝ) : Prop :=
  0 < Matrix.frobeniusNorm Y ∧
    τ < Matrix.frobeniusNorm (Y - hoPodLift V (hoPodProject V Y)) / Matrix.frobeniusNorm Y

/-- Definitional expansion of `shouldIncludeSnapshot`. -/
theorem shouldIncludeSnapshot_def {d : ℕ} {n k : Fin d → ℕ}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ) (Y : TensorIdx d n → ℝ) (τ : ℝ) :
    shouldIncludeSnapshot V Y τ =
      (0 < Matrix.frobeniusNorm Y ∧
        τ < Matrix.frobeniusNorm (Y - hoPodLift V (hoPodProject V Y)) /
          Matrix.frobeniusNorm Y) := by rfl

/-- Division-free characterization of `shouldIncludeSnapshot` (`\eqref{snapcond}`, `KS_JSC.tex`
lines 710–712). -/
theorem shouldIncludeSnapshot_iff_mul_lt {d : ℕ} {n k : Fin d → ℕ}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ) (Y : TensorIdx d n → ℝ) (τ : ℝ) :
    shouldIncludeSnapshot V Y τ ↔
      τ * Matrix.frobeniusNorm Y < Matrix.frobeniusNorm (Y - hoPodLift V (hoPodProject V Y)) := by
  rw [shouldIncludeSnapshot_def]
  by_cases hY : Y = 0
  · subst hY; simp [hoPodProject_def, hoPodLift_def]
  · have hpos : 0 < Matrix.frobeniusNorm Y :=
      lt_of_le_of_ne (Matrix.frobeniusNorm_nonneg Y)
        (Ne.symm ((not_congr (Matrix.frobeniusNorm_eq_zero Y)).mpr hY))
    exact ⟨fun ⟨_, hlt⟩ ↦ (lt_div_iff₀ hpos).mp hlt, fun hlt ↦ ⟨hpos, (lt_div_iff₀ hpos).mpr hlt⟩⟩

/-- Every snapshot rejected by `shouldIncludeSnapshot` satisfies
`‖Y - Y ×_{m=1}^d V_m V_mᵀ‖_F ≤ τ ‖Y‖_F` (`\eqref{snapcond}`, `KS_JSC.tex` lines 710–712). -/
theorem frobeniusNorm_sub_le_of_not_shouldIncludeSnapshot {d : ℕ} {n k : Fin d → ℕ}
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ) (Y : TensorIdx d n → ℝ) (τ : ℝ)
    (hnot : ¬ shouldIncludeSnapshot V Y τ) :
    Matrix.frobeniusNorm (Y - hoPodLift V (hoPodProject V Y)) ≤ τ * Matrix.frobeniusNorm Y := by
  simpa only [not_lt] using (not_congr (shouldIncludeSnapshot_iff_mul_lt V Y τ)).mp hnot

/-- Exact nodal recovery from low-rank Tucker storage `T_node.eval = C ×_{m=1}^d U_m`
(`KS_JSC.tex` lines 719–725). -/
theorem tuckerNodeRecovery {d : ℕ} {n κ : Fin d → ℕ} (T_node : Matrix.TuckerDecomp d n κ ℝ) :
    T_node.eval = Matrix.multilinearContract T_node.factors T_node.core ∧
      T_node.eval = hoPodLift T_node.factors T_node.core :=
  ⟨Matrix.TuckerDecomp.eval_def T_node, (hoPodLift_def T_node.factors T_node.core).symm⟩

/-- Block-column recovery of the `j`-th tree node's mode-`m` factor `U_m^{(j)}` from concatenated
factor storage `\overline{U}_m = [U_m^{(1)}, …, U_m^{(L)}]` (`KS_JSC.tex` line 723). -/
private lemma concatColsFamily_tuckerFactors_block {d L : ℕ} {n κ : Fin d → ℕ}
    (T_nodes : Fin L → Matrix.TuckerDecomp d n κ ℝ) (j : Fin L) (m : Fin d) (i : Fin (n m))
    (c : Fin (κ m)) :
    Matrix.concatColsFamily (fun l ↦ (T_nodes l).factors m) i (finProdFinEquiv (j, c)) =
      (T_nodes j).factors m i c := by
  simp [Matrix.concatColsFamily_apply]

/-- Number of scalar entries `∏_{m=1}^d n_m` of one full-order tensor node (`KS_JSC.tex`
lines 443, 731). -/
def fullTensorStorageSize {d : ℕ} (n : Fin d → ℕ) : ℕ := ∏ m : Fin d, n m

/-- Definitional expansion of `fullTensorStorageSize`. -/
theorem fullTensorStorageSize_def {d : ℕ} (n : Fin d → ℕ) :
    fullTensorStorageSize n = ∏ m : Fin d, n m := by rfl

/-- Cardinality of `TensorIdx d n` equals `fullTensorStorageSize n`. -/
theorem card_tensorIdx_eq_fullTensorStorageSize {d : ℕ} (n : Fin d → ℕ) :
    Fintype.card (TensorIdx d n) = fullTensorStorageSize n := by
  change Fintype.card ((m : Fin d) → Fin (n m)) = _
  simp [fullTensorStorageSize_def]

/-- Number of scalar entries `(∏_{m=1}^d κ_m) + ∑_{m=1}^d n_m κ_m` required by one Tucker node
(`KS_JSC.tex` lines 721–731). -/
def tuckerStorageSize {d : ℕ} (n κ : Fin d → ℕ) : ℕ :=
  (∏ m : Fin d, κ m) + ∑ m : Fin d, n m * κ m

/-- Definitional expansion of `tuckerStorageSize`. -/
theorem tuckerStorageSize_def {d : ℕ} (n κ : Fin d → ℕ) :
    tuckerStorageSize n κ = (∏ m : Fin d, κ m) + ∑ m : Fin d, n m * κ m := by rfl

/-- Concrete storage reduction for the 3D viscous Burgers parameters `d = 3`, `n = (60, 60, 60)`,
`κ = (20, 20, 20)` (`KS_JSC.tex` line 1567): `11,600 < 216,000`. -/
theorem tuckerStorageSize_three_sixty_twenty_lt :
    tuckerStorageSize ![60, 60, 60] ![20, 20, 20] = 11600 ∧
      fullTensorStorageSize ![60, 60, 60] = 216000 ∧
      tuckerStorageSize ![60, 60, 60] ![20, 20, 20] < fullTensorStorageSize ![60, 60, 60] := by
  simp [tuckerStorageSize_def, fullTensorStorageSize_def, Fin.prod_univ_three, Fin.sum_univ_three]

/-- Explicit resolved one-step map
`(\widehat{\mathcal{I}} - Δt \widehat{\mathcal{A}})^{-1}` applied to
`\widehat{\mathcal{Y}} + Δt \widehat{\mathcal{F}}^{\mathrm{DEIM}}`
for the array semi-implicit Euler scheme (`\eqref{tensorlinearsystem}`,
`KS_JSC.tex` lines 758–760). -/
noncomputable def arraySemiImplicitStep {d : ℕ} {n k r : Fin d → ℕ} {U_sp : Type*} (dt : ℝ)
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ)
    (A B : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m))
    (F_arr : (TensorIdx d n → ℝ) → (TensorIdx d n → ℝ) → U_sp → ℝ → (TensorIdx d n → ℝ))
    (s : ℝ) (Yhat : TensorIdx d k → ℝ) (u : U_sp) : TensorIdx d k → ℝ :=
  (1 - dt • kroneckerModeSumMatrix (hoPodReducedModeMatrix V A))⁻¹ *ᵥ
    (Yhat + dt • hoDeimApprox V Φ p B F_arr Yhat u s)

/-- Definitional expansion of `arraySemiImplicitStep`. -/
theorem arraySemiImplicitStep_def {d : ℕ} {n k r : Fin d → ℕ} {U_sp : Type*} (dt : ℝ)
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ)
    (A B : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m))
    (F_arr : (TensorIdx d n → ℝ) → (TensorIdx d n → ℝ) → U_sp → ℝ → (TensorIdx d n → ℝ))
    (s : ℝ) (Yhat : TensorIdx d k → ℝ) (u : U_sp) :
    arraySemiImplicitStep dt V A B Φ p F_arr s Yhat u =
      (1 - dt • kroneckerModeSumMatrix (hoPodReducedModeMatrix V A))⁻¹ *ᵥ
        (Yhat + dt • hoDeimApprox V Φ p B F_arr Yhat u s) := by rfl

/-- Resolved one-step equivalence between `arraySemiImplicitStep` and `semiImplicitRedStep` when
each `V_m` has orthonormal columns (`\eqref{tensorlinearsystem}`, `KS_JSC.tex` lines 756–761). -/
theorem arraySemiImplicitStep_eq_semiImplicitRedStep {d : ℕ} {n k r : Fin d → ℕ} {U_sp : Type*}
    (dt : ℝ) {V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ}
    (hV : ∀ m : Fin d, (V m).IsOrthonormalCols)
    (A B : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m))
    (F_arr : (TensorIdx d n → ℝ) → (TensorIdx d n → ℝ) → U_sp → ℝ → (TensorIdx d n → ℝ))
    (s : ℝ) (Yhat : TensorIdx d k → ℝ) (u : U_sp) :
    arraySemiImplicitStep dt V A B Φ p F_arr s Yhat u =
      semiImplicitRedStep dt (kroneckerModeSumMatrix A) (hoPodKronBasis V) (hoDeimKronProj Φ p)
        (fun Y u' s' ↦ F_arr (arrayModeSumOp B Y) Y u' s') s Yhat u := by
  rw [arraySemiImplicitStep_def, semiImplicitRedStep_def,
    hoPodKronBasis_transpose_mul_kroneckerModeSumMatrix_mul hV A,
    ← hoPodLift_eq_hoPodKronBasis_mulVec,
    ← hoDeimApprox_eq_hoPodKronBasis_mul_hoDeimKronProj_mulVec]

/-- Exact equivalence between the array semi-implicit Euler linear system
`\eqref{tensorlinearsystem}` and the vectorized reduced semi-implicit scheme
`\eqref{semi_implicit_red}` when each `V_m` has orthonormal columns (`KS_JSC.tex` lines 756–761). -/
theorem forall_isArraySemiImplicitStep_iff_isSemiImplicitRedSeq {d : ℕ} {n k r : Fin d → ℕ}
    {U_sp : Type*} (dt : ℝ) {V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ}
    (hV : ∀ m : Fin d, (V m).IsOrthonormalCols)
    (A B : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m))
    (F_arr : (TensorIdx d n → ℝ) → (TensorIdx d n → ℝ) → U_sp → ℝ → (TensorIdx d n → ℝ))
    (u : ℕ → U_sp) (t_grid : ℕ → ℝ) (N_t : ℕ) (Yhat : ℕ → TensorIdx d k → ℝ) :
    (∀ j ∈ Finset.Icc 1 N_t,
      IsArraySemiImplicitStep dt V A B Φ p F_arr (u (j - 1)) (t_grid (j - 1))
        (Yhat (j - 1)) (Yhat j)) ↔
      IsSemiImplicitRedSeq dt (kroneckerModeSumMatrix A) (hoPodKronBasis V) (hoDeimKronProj Φ p)
        (fun Y u_val s_val ↦ F_arr (arrayModeSumOp B Y) Y u_val s_val) u t_grid N_t Yhat := by
  rw [isSemiImplicitRedSeq_iff]
  refine forall₂_congr fun j _ ↦ ?_
  rw [isArraySemiImplicitStep_iff, hoPodKronBasis_transpose_mul_kroneckerModeSumMatrix_mul hV A,
    kroneckerModeSumMatrix_mulVec, ← hoPodLift_eq_hoPodKronBasis_mulVec,
    ← hoDeimApprox_eq_hoPodKronBasis_mul_hoDeimKronProj_mulVec]
  constructor <;> intro h <;> ext idx
  · have hidx := congr_fun h idx
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hidx ⊢; linarith
  · have hidx := congr_fun h idx
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hidx ⊢; linarith

end ImplementationProperties

/-! ### 5. Benchmark Semilinear PDE Array Discretizations (Section 7) -/

section BenchmarkPDEs

/-- Directional advection-diffusion mode matrix `A_m = σ D2_m - c_m D1_m` (`\eqref{pde_1}`,
`KS_JSC.tex` lines 1287–1294). -/
def advectionDiffusionModeMatrix {d : ℕ} {n : Fin d → ℕ} (σ : ℝ) (c : Fin d → ℝ)
    (D1 D2 : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ) (m : Fin d) :
    Matrix (Fin (n m)) (Fin (n m)) ℝ :=
  σ • D2 m - c m • D1 m

/-- Definitional expansion of `advectionDiffusionModeMatrix`. -/
theorem advectionDiffusionModeMatrix_def {d : ℕ} {n : Fin d → ℕ} (σ : ℝ) (c : Fin d → ℝ)
    (D1 D2 : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ) (m : Fin d) :
    advectionDiffusionModeMatrix σ c D1 D2 m = σ • D2 m - c m • D1 m := by rfl

/-- Bilinear advection-diffusion array right-hand side `𝒜(𝒴) + u 𝒴` for Test 1 (`\eqref{pde_1}`,
`KS_JSC.tex` line 1289). -/
def advectionDiffusionArrayRHS {d : ℕ} {n : Fin d → ℕ} (σ : ℝ) (c : Fin d → ℝ)
    (D1 D2 : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ) (Y : TensorIdx d n → ℝ) (u : ℝ) :
    TensorIdx d n → ℝ :=
  arrayModeSumOp (advectionDiffusionModeMatrix σ c D1 D2) Y + u • Y

/-- Definitional expansion of `advectionDiffusionArrayRHS`. -/
theorem advectionDiffusionArrayRHS_def {d : ℕ} {n : Fin d → ℕ} (σ : ℝ) (c : Fin d → ℝ)
    (D1 D2 : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ) (Y : TensorIdx d n → ℝ) (u : ℝ) :
    advectionDiffusionArrayRHS σ c D1 D2 Y u =
      arrayModeSumOp (advectionDiffusionModeMatrix σ c D1 D2) Y + u • Y := by rfl

/-- Vectorization of `advectionDiffusionArrayRHS` has the exact bilinear control form
`L *ᵥ Y + u • Y` of Section 5.4 `\eqref{bilinear}` (`KS_JSC.tex` lines 937, 1304). -/
theorem advectionDiffusionArrayRHS_eq_bilinear {d : ℕ} {n : Fin d → ℕ} (σ : ℝ) (c : Fin d → ℝ)
    (D1 D2 : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ) (Y : TensorIdx d n → ℝ) (u s : ℝ) :
    advectionDiffusionArrayRHS σ c D1 D2 Y u =
      kroneckerModeSumMatrix (advectionDiffusionModeMatrix σ c D1 D2) *ᵥ Y + u • Y ∧
      advectionDiffusionArrayRHS σ c D1 D2 Y u =
        semilinearRHS (kroneckerModeSumMatrix (advectionDiffusionModeMatrix σ c D1 D2))
          (fun y u_val _ ↦ u_val • y) Y u s := by
  rw [advectionDiffusionArrayRHS_def, ← kroneckerModeSumMatrix_mulVec, semilinearRHS_def]
  exact ⟨rfl, rfl⟩

/-- Discrete quadratic `L²` tracking running cost `w ‖Y‖_F² + γ u²` for Tests 1 and 2
(`KS_JSC.tex` lines 1302, 1425). -/
noncomputable def quadraticRunningCost {d : ℕ} {n : Fin d → ℕ} (w γ : ℝ) (Y : TensorIdx d n → ℝ)
    (u _s : ℝ) : ℝ :=
  w * Matrix.frobeniusNorm Y ^ 2 + γ * u ^ 2

/-- Definitional expansion of `quadraticRunningCost`. -/
theorem quadraticRunningCost_def {d : ℕ} {n : Fin d → ℕ} (w γ : ℝ) (Y : TensorIdx d n → ℝ)
    (u s : ℝ) :
    quadraticRunningCost w γ Y u s = w * Matrix.frobeniusNorm Y ^ 2 + γ * u ^ 2 := by rfl

/-- Discrete quadratic `L²` terminal cost `w ‖Y‖_F²` for Tests 1 and 2 (`KS_JSC.tex` lines 1302,
1425). -/
noncomputable def quadraticFinalCost {d : ℕ} {n : Fin d → ℕ} (w : ℝ) (Y : TensorIdx d n → ℝ) : ℝ :=
  w * Matrix.frobeniusNorm Y ^ 2

/-- Definitional expansion of `quadraticFinalCost`. -/
theorem quadraticFinalCost_def {d : ℕ} {n : Fin d → ℕ} (w : ℝ) (Y : TensorIdx d n → ℝ) :
    quadraticFinalCost w Y = w * Matrix.frobeniusNorm Y ^ 2 := by rfl

/-- Under modewise column orthonormality, HO-POD reduced quadratic costs equal the quadratic costs
evaluated directly on the reduced tensor `Ŷ` without lifting (`KS_JSC.tex` lines 687–690). -/
theorem hoReducedQuadraticCosts_eq {d : ℕ} {n k : Fin d → ℕ}
    {V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ}
    (hV : ∀ m : Fin d, (V m).IsOrthonormalCols) (w γ : ℝ) (Yhat : TensorIdx d k → ℝ) (u s : ℝ) :
    hoReducedRunningCost V (quadraticRunningCost w γ) Yhat u s =
      quadraticRunningCost w γ Yhat u s ∧
      hoReducedFinalCost V (quadraticFinalCost w) Yhat = quadraticFinalCost w Yhat := by
  simp [hoReducedRunningCost_apply, hoReducedFinalCost_apply, quadraticRunningCost_def,
    quadraticFinalCost_def, hoPodLift_def,
    Matrix.frobeniusNorm_multilinearContract_of_isOrthonormalCols hV]

/-- Allen-Cahn cubic reaction term `y (1 - y²)` for Test 2 (`\eqref{pde1}`, `KS_JSC.tex`
line 1416). -/
def allenCahnCubic (y : ℝ) : ℝ := y * (1 - y ^ 2)

/-- Definitional expansion of `allenCahnCubic`. -/
theorem allenCahnCubic_def (y : ℝ) : allenCahnCubic y = y * (1 - y ^ 2) := by rfl

/-- Equilibrium roots of `allenCahnCubic`: `y (1 - y²) = 0 ↔ y = 0 ∨ y = 1 ∨ y = -1`
(`KS_JSC.tex` lines 1416, 1423). -/
theorem allenCahnCubic_eq_zero_iff (y : ℝ) :
    allenCahnCubic y = 0 ↔ y = 0 ∨ y = 1 ∨ y = -1 := by
  rw [allenCahnCubic_def]
  have hfac : y * (1 - y ^ 2) = y * (1 - y) * (1 + y) := by ring
  rw [hfac, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro ((rfl | h1) | h2)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- Derivative `allenCahnCubic'(0) = 1 > 0`, confirming that `y = 0` is an unstable equilibrium
(`KS_JSC.tex` line 1423). -/
theorem hasDerivAt_allenCahnCubic_zero : HasDerivAt allenCahnCubic 1 0 := by
  have h : HasDerivAt ((fun y : ℝ ↦ y) - (fun y : ℝ ↦ y ^ 3)) (1 - (3 : ℝ) * 0 ^ (3 - 1)) 0 :=
    (hasDerivAt_id' (0 : ℝ)).sub (hasDerivAt_pow 3 (0 : ℝ))
  have h1 : (1 : ℝ) - (3 : ℝ) * 0 ^ (3 - 1) = 1 := by norm_num
  rw [h1] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
    simp only [allenCahnCubic_def, Pi.sub_apply]; ring)

/-- Allen-Cahn entrywise array nonlinearity `idx ↦ allenCahnCubic (Y idx) + Y₀ idx * u`
(`\eqref{pde1}`, `KS_JSC.tex` line 1416). -/
def allenCahnArrayNonlinear {d : ℕ} {n : Fin d → ℕ} (Y₀ Y : TensorIdx d n → ℝ) (u : ℝ) :
    TensorIdx d n → ℝ :=
  fun idx ↦ allenCahnCubic (Y idx) + Y₀ idx * u

/-- Definitional expansion of `allenCahnArrayNonlinear`. -/
theorem allenCahnArrayNonlinear_def {d : ℕ} {n : Fin d → ℕ} (Y₀ Y : TensorIdx d n → ℝ) (u : ℝ) :
    allenCahnArrayNonlinear Y₀ Y u = fun idx ↦ allenCahnCubic (Y idx) + Y₀ idx * u := by rfl

/-- Allen-Cahn nonlinearity commutes with DEIM sub-tensor restriction `\eqref{tensoreq}`
(`KS_JSC.tex` lines 630–635, 1416). -/
theorem multilinearContract_deimSelectionMatrix_allenCahnArrayNonlinear {d : ℕ} {n r : Fin d → ℕ}
    (p : (m : Fin d) → Fin (r m) → Fin (n m)) (Y₀ Y : TensorIdx d n → ℝ) (u : ℝ) :
    Matrix.multilinearContract (fun m ↦ (Matrix.deimSelectionMatrix (p m))ᵀ)
        (allenCahnArrayNonlinear Y₀ Y u) =
      allenCahnArrayNonlinear
        (Matrix.multilinearContract (fun m ↦ (Matrix.deimSelectionMatrix (p m))ᵀ) Y₀)
        (Matrix.multilinearContract (fun m ↦ (Matrix.deimSelectionMatrix (p m))ᵀ) Y) u := by
  ext j; simp only [multilinearContract_transpose_deimSelectionMatrix, allenCahnArrayNonlinear_def]

/-- Convective array nonlinearity `ℱ_i = ∑_{m=1}^3 (𝒴_i ×_m B_{mi}) ∘ 𝒴_m` for component `i` of
the 3D coupled viscous Burgers' equation (`KS_JSC.tex` line 1549). -/
def burgersConvectiveTerm {n : Fin 3 → ℕ}
    (B : (m : Fin 3) → Fin 3 → Matrix (Fin (n m)) (Fin (n m)) ℝ) (i : Fin 3)
    (Y : Fin 3 → TensorIdx 3 n → ℝ) : TensorIdx 3 n → ℝ :=
  ∑ m : Fin 3, fun idx ↦ Matrix.modeEndo m (B m i) (Y i) idx * Y m idx

/-- Definitional expansion of `burgersConvectiveTerm`. -/
theorem burgersConvectiveTerm_def {n : Fin 3 → ℕ}
    (B : (m : Fin 3) → Fin 3 → Matrix (Fin (n m)) (Fin (n m)) ℝ) (i : Fin 3)
    (Y : Fin 3 → TensorIdx 3 n → ℝ) :
    burgersConvectiveTerm B i Y =
      ∑ m : Fin 3, fun idx ↦ Matrix.modeEndo m (B m i) (Y i) idx * Y m idx := by rfl

/-- DEIM sub-tensor restriction commutes with the Hadamard products in `burgersConvectiveTerm`
(`KS_JSC.tex` lines 630–635, 1549). -/
theorem multilinearContract_deimSelectionMatrix_burgersConvectiveTerm {n r : Fin 3 → ℕ}
    (p : (m : Fin 3) → Fin (r m) → Fin (n m))
    (B : (m : Fin 3) → Fin 3 → Matrix (Fin (n m)) (Fin (n m)) ℝ) (i : Fin 3)
    (Y : Fin 3 → TensorIdx 3 n → ℝ) :
    Matrix.multilinearContract (fun l ↦ (Matrix.deimSelectionMatrix (p l))ᵀ)
        (burgersConvectiveTerm B i Y) =
      ∑ m : Fin 3, fun j ↦
        Matrix.multilinearContract (fun l ↦ (Matrix.deimSelectionMatrix (p l))ᵀ)
          (Matrix.modeEndo m (B m i) (Y i)) j *
          Matrix.multilinearContract (fun l ↦ (Matrix.deimSelectionMatrix (p l))ᵀ) (Y m) j := by
  ext j
  rw [burgersConvectiveTerm_def, Matrix.multilinearContract_sum, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by
    simp only [multilinearContract_transpose_deimSelectionMatrix]

/-- Full semi-discrete array right-hand side `(1 / r) 𝒜(𝒴_i) - ℱ_i(𝒴) + u 𝒴_i` for component `i`
of the 3D coupled viscous Burgers' system (`\eqref{hamburger3d}`, `KS_JSC.tex` lines 1531–1551). -/
noncomputable def burgersArrayRHS {n : Fin 3 → ℕ} (r : ℝ)
    (D2 : (m : Fin 3) → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (B : (m : Fin 3) → Fin 3 → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (Y : Fin 3 → TensorIdx 3 n → ℝ) (u : ℝ) (i : Fin 3) : TensorIdx 3 n → ℝ :=
  (1 / r) • arrayModeSumOp D2 (Y i) - burgersConvectiveTerm B i Y + u • Y i

/-- Definitional expansion of `burgersArrayRHS`. -/
theorem burgersArrayRHS_def {n : Fin 3 → ℕ} (r : ℝ)
    (D2 : (m : Fin 3) → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (B : (m : Fin 3) → Fin 3 → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (Y : Fin 3 → TensorIdx 3 n → ℝ) (u : ℝ) (i : Fin 3) :
    burgersArrayRHS r D2 B Y u i =
      (1 / r) • arrayModeSumOp D2 (Y i) - burgersConvectiveTerm B i Y + u • Y i := by rfl

/-- Vectorization identity for `burgersArrayRHS` separating the viscous Kronecker-sum matrix
`(1 / r) • kroneckerModeSumMatrix D2` from the convective-control nonlinearity
(`\eqref{hamburger3d}`, `KS_JSC.tex` lines 1531–1551). -/
theorem burgersArrayRHS_eq_semilinearRHS {n : Fin 3 → ℕ} (r : ℝ)
    (D2 : (m : Fin 3) → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (B : (m : Fin 3) → Fin 3 → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (Y : Fin 3 → TensorIdx 3 n → ℝ) (u s : ℝ) (i : Fin 3) :
    burgersArrayRHS r D2 B Y u i =
      semilinearRHS ((1 / r) • kroneckerModeSumMatrix D2)
        (fun Yi u_val _ ↦ -burgersConvectiveTerm B i (Function.update Y i Yi) + u_val • Yi)
        (Y i) u s := by
  rw [burgersArrayRHS_def, semilinearRHS_def, Matrix.smul_mulVec, kroneckerModeSumMatrix_mulVec,
    Function.update_eq_self]
  abel

/-- Three-component discrete `L²` running cost `w ∑_{i=1}^3 ‖𝒴_i‖_F² + (1 / 10) u²` for Test 3
(`\eqref{cost_test}`, `KS_JSC.tex` line 1557). -/
noncomputable def burgersRunningCost {n : Fin 3 → ℕ} (w : ℝ) (Y : Fin 3 → TensorIdx 3 n → ℝ)
    (u _s : ℝ) : ℝ :=
  w * (∑ i : Fin 3, Matrix.frobeniusNorm (Y i) ^ 2) + (1 / 10 : ℝ) * u ^ 2

/-- Definitional expansion of `burgersRunningCost`. -/
theorem burgersRunningCost_def {n : Fin 3 → ℕ} (w : ℝ) (Y : Fin 3 → TensorIdx 3 n → ℝ)
    (u s : ℝ) :
    burgersRunningCost w Y u s =
      w * (∑ i : Fin 3, Matrix.frobeniusNorm (Y i) ^ 2) + (1 / 10 : ℝ) * u ^ 2 := by rfl

/-- Three-component discrete `L²` terminal cost `w ∑_{i=1}^3 ‖𝒴_i‖_F²` for Test 3
(`\eqref{cost_test}`, `KS_JSC.tex` line 1557). -/
noncomputable def burgersFinalCost {n : Fin 3 → ℕ} (w : ℝ) (Y : Fin 3 → TensorIdx 3 n → ℝ) : ℝ :=
  w * ∑ i : Fin 3, Matrix.frobeniusNorm (Y i) ^ 2

/-- Definitional expansion of `burgersFinalCost`. -/
theorem burgersFinalCost_def {n : Fin 3 → ℕ} (w : ℝ) (Y : Fin 3 → TensorIdx 3 n → ℝ) :
    burgersFinalCost w Y = w * ∑ i : Fin 3, Matrix.frobeniusNorm (Y i) ^ 2 := by rfl

/-- Componentwise HO-POD orthonormal lifting preserves `burgersRunningCost` and `burgersFinalCost`
(`\eqref{cost_test}`, `KS_JSC.tex` lines 1557, 1586–1590). -/
theorem burgersCosts_hoPodLift_eq {n : Fin 3 → ℕ} {k : Fin 3 → Fin 3 → ℕ}
    {V : (i : Fin 3) → (m : Fin 3) → Matrix (Fin (n m)) (Fin (k i m)) ℝ}
    (hV : ∀ i m, (V i m).IsOrthonormalCols) (w : ℝ)
    (Yhat : (i : Fin 3) → TensorIdx 3 (k i) → ℝ) (u s : ℝ) :
    burgersRunningCost w (fun i ↦ hoPodLift (V i) (Yhat i)) u s =
      w * (∑ i : Fin 3, Matrix.frobeniusNorm (Yhat i) ^ 2) + (1 / 10 : ℝ) * u ^ 2 ∧
      burgersFinalCost w (fun i ↦ hoPodLift (V i) (Yhat i)) =
        w * ∑ i : Fin 3, Matrix.frobeniusNorm (Yhat i) ^ 2 := by
  simp only [burgersRunningCost_def, burgersFinalCost_def, hoPodLift_def]
  have hsum : (∑ i : Fin 3, Matrix.frobeniusNorm (Matrix.multilinearContract (V i) (Yhat i)) ^ 2) =
      ∑ i : Fin 3, Matrix.frobeniusNorm (Yhat i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.frobeniusNorm_multilinearContract_of_isOrthonormalCols (hV i)]
  rw [hsum]; exact ⟨rfl, rfl⟩

end BenchmarkPDEs

end Papers.arxiv_2305_08803
