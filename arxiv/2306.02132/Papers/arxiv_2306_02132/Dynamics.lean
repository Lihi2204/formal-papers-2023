module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhen Li, Yang Tang, Yongqing Fan, and
Tingwen Huang, "Formation Control with Unknown Directions and General Coupling Coefficients",
arXiv:2306.02132 (v1), https://arxiv.org/abs/2306.02132v1. Original paper copyright (c) 2023
Zhen Li, Yang Tang, Yongqing Fan, and Tingwen Huang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Papers.arxiv_2306_02132.Preliminaries

/-!
# Planar $\mathrm{SO}(2)$ Misalignments and Discrete-Time Formation Error Dynamics

Formalization of Subsection II-B (equations `\label{eq1}`–`\label{eq7}`) and a four-agent
intended-domain witness for Zhen Li, Yang Tang, Yongqing Fan, and Tingwen Huang, *Formation Control
with Unknown Directions and General Coupling Coefficients* (`arXiv:2306.02132v1`), proved under
standard Lean axioms.

- **Planar $\mathrm{SO}(2)$ rotations**: `planarSkewJ`, `planarRot`,
  `planarRot_mem_specialOrthogonalGroup`, `sum_sq_planarRot_mulVec`,
  `maxColL1Norm_planarRot_sub_one`.
- **Stacked block rotations and centering projector**: `agentRotBlock`, `agentRotBlock_zero`,
  `agentRotBlock_transpose_mul_self`, `agentRotBlock_mul_transpose_self`,
  `agentRotBlock_mulVec_apply`, `agentRotBlock_transpose_mulVec_apply`,
  `sum_sq_agentRotBlock_mulVec`, `maxColL1Norm_agentRotBlock_sub_one`, `formationProj`,
  `transpose_formationProj`, `formationProj_mul_self`, `sum_sq_formationProj_mulVec_le`,
  `outLaplacian_mul_consensusProjMatrix`, `consensusProjMatrix_mul_outLaplacian_transpose`,
  `one_sub_outLaplacian_mul_consensusProjMatrix`, `outLaplacian_kronecker_mul_formationProj`,
  `formationProj_mul_outLaplacian_transpose_kronecker`.
- **Discrete-time formation dynamics**: `forwardDiff`, `forwardDiff_eq_iff`, `sensedMeasurement`,
  `sensedMeasurement_self`, `sensedMeasurement_eq_localFrame`, `formationControlInput`,
  `formationControlInput_eq_finsum_inNeighborSet`, `formationControlInput_eq_sum_inNeighbor`,
  `formationError`, `formationErrorVec`, `formationError_succ_eq`,
  `one_sub_smul_add_smul_formationProj_eq`, `formationErrorVec_succ_eq_outLaplacian`,
  `formationErrorVec_succ_eq`.
- **Non-vacuity witness**: `signedFourAgentMatrix`, `signedFourAgentMatrix_properties`.
-/

public section

namespace Papers.arxiv_2306_02132

open Matrix PaperLib.Matrix
open scoped Kronecker NNReal

/-! ### 1. Planar $\mathrm{SO}(2)$ Rotations -/

section PlanarSO2

/-- Standard planar skew-symmetric generator $J = \begin{bmatrix} 0 & -1 \\ 1 & 0 \end{bmatrix}$. -/
@[expose] def planarSkewJ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -1], ![1, 0]]

/-- Definitional expansion of `planarSkewJ`. -/
theorem planarSkewJ_def : planarSkewJ = Matrix.of ![![0, -1], ![1, 0]] := rfl

@[simp, grind =] theorem planarSkewJ_zero_zero : planarSkewJ 0 0 = 0 := rfl
@[simp, grind =] theorem planarSkewJ_zero_one : planarSkewJ 0 1 = -1 := rfl
@[simp, grind =] theorem planarSkewJ_one_zero : planarSkewJ 1 0 = 1 := rfl
@[simp, grind =] theorem planarSkewJ_one_one : planarSkewJ 1 1 = 0 := rfl

/-- The planar generator `planarSkewJ` is skew-symmetric. -/
@[simp] theorem transpose_planarSkewJ : planarSkewJᵀ = -planarSkewJ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Planar rotation matrix $R(\theta) = \cos\theta \, I_2 + \sin\theta \, J$. -/
@[expose] noncomputable def planarRot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.cos θ • 1 + Real.sin θ • planarSkewJ

/-- Definitional expansion of `planarRot`. -/
theorem planarRot_def (θ : ℝ) :
    planarRot θ = Real.cos θ • 1 + Real.sin θ • planarSkewJ := rfl

@[simp, grind =] theorem planarRot_zero_zero (θ : ℝ) : planarRot θ 0 0 = Real.cos θ := by
  simp [planarRot_def]

@[simp, grind =] theorem planarRot_zero_one (θ : ℝ) : planarRot θ 0 1 = -Real.sin θ := by
  simp [planarRot_def]

@[simp, grind =] theorem planarRot_one_zero (θ : ℝ) : planarRot θ 1 0 = Real.sin θ := by
  simp [planarRot_def]

@[simp, grind =] theorem planarRot_one_one (θ : ℝ) : planarRot θ 1 1 = Real.cos θ := by
  simp [planarRot_def]

/-- At zero misalignment angle, `planarRot 0` is the `2 × 2` identity matrix. -/
@[simp, grind =] theorem planarRot_zero : planarRot 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Transposing `planarRot θ` negates the angle: `(planarRot θ)ᵀ = planarRot (-θ)`. -/
theorem transpose_planarRot (θ : ℝ) : (planarRot θ)ᵀ = planarRot (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Every `planarRot θ` belongs to `Matrix.specialOrthogonalGroup (Fin 2) ℝ`. -/
theorem planarRot_mem_specialOrthogonalGroup (θ : ℝ) :
    planarRot θ ∈ specialOrthogonalGroup (Fin 2) ℝ := by
  rw [mem_specialOrthogonalGroup_fin_two_iff]
  refine ⟨by simp, by simp, by simp⟩

/-- Left orthogonality `(planarRot θ)ᵀ * planarRot θ = 1`. -/
@[simp] theorem planarRot_transpose_mul_self (θ : ℝ) :
    (planarRot θ)ᵀ * planarRot θ = 1 :=
  (mem_orthogonalGroup_iff' (Fin 2) ℝ).mp (planarRot_mem_specialOrthogonalGroup θ).1

/-- Right orthogonality `planarRot θ * (planarRot θ)ᵀ = 1`. -/
@[simp] theorem planarRot_mul_transpose_self (θ : ℝ) :
    planarRot θ * (planarRot θ)ᵀ = 1 :=
  (mem_orthogonalGroup_iff (Fin 2) ℝ).mp (planarRot_mem_specialOrthogonalGroup θ).1

/-- Euclidean norm-squared invariance under `planarRot θ`. -/
theorem sum_sq_planarRot_mulVec (θ : ℝ) (v : Fin 2 → ℝ) :
    ∑ a, ((planarRot θ *ᵥ v) a) ^ 2 = ∑ a, (v a) ^ 2 := by
  have hdot : (planarRot θ *ᵥ v) ⬝ᵥ (planarRot θ *ᵥ v) = v ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, planarRot_transpose_mul_self,
      one_mulVec]
  simpa only [dotProduct, sq] using hdot

/-- Explicit induced $\ell_1$ norm of `planarRot θ - 1`: `1 - Real.cos θ + |Real.sin θ|`. -/
theorem maxColL1Norm_planarRot_sub_one (θ : ℝ) :
    maxColL1Norm (planarRot θ - 1) = 1 - Real.cos θ + |Real.sin θ| := by
  rw [maxColL1Norm_eq_sup']
  have hcos : |Real.cos θ - 1| = 1 - Real.cos θ := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one θ))]; ring
  have hcol : ∀ j : Fin 2,
      (∑ i : Fin 2, |(planarRot θ - 1) i j|) = 1 - Real.cos θ + |Real.sin θ| := fun j ↦ by
    fin_cases j <;> simp [Fin.sum_univ_two, hcos, add_comm]
  simp_rw [hcol]
  exact Finset.sup'_const Finset.univ_nonempty _

end PlanarSO2

/-! ### 2. Stacked Block Rotations and Formation Centering Projector -/

section StackedMatrices

/-- Block-diagonal agent misalignment matrix $\mathcal{R}(\theta)$ on `ι × Fin 2`. -/
@[expose] noncomputable def agentRotBlock {ι : Type*} [DecidableEq ι] (θ : ι → ℝ) :
    Matrix (ι × Fin 2) (ι × Fin 2) ℝ :=
  (Matrix.blockDiagonal fun i ↦ planarRot (θ i)).submatrix Prod.swap Prod.swap

/-- Definitional expansion of `agentRotBlock`. -/
theorem agentRotBlock_def {ι : Type*} [DecidableEq ι] (θ : ι → ℝ) :
    agentRotBlock θ =
      (Matrix.blockDiagonal fun i ↦ planarRot (θ i)).submatrix Prod.swap Prod.swap := rfl

/-- Entrywise evaluation of `agentRotBlock`. -/
@[simp, grind =] theorem agentRotBlock_apply {ι : Type*} [DecidableEq ι] (θ : ι → ℝ)
    (ia jb : ι × Fin 2) :
    agentRotBlock θ ia jb = if ia.1 = jb.1 then planarRot (θ ia.1) ia.2 jb.2 else 0 := by
  simp [agentRotBlock_def, blockDiagonal_apply]

/-- Zero misalignment angles yield the identity stacked rotation matrix. -/
@[simp, grind =] theorem agentRotBlock_zero {ι : Type*} [DecidableEq ι] :
    agentRotBlock (fun _ : ι ↦ (0 : ℝ)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij; simp [Matrix.one_apply]
  · simp [hij]

/-- Left orthogonality `(agentRotBlock θ)ᵀ * agentRotBlock θ = 1`. -/
@[simp] theorem agentRotBlock_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → ℝ) : (agentRotBlock θ)ᵀ * agentRotBlock θ = 1 := by
  have hswap : (Prod.swap : ι × Fin 2 → Fin 2 × ι) = ⇑(Equiv.prodComm ι (Fin 2)) := rfl
  rw [agentRotBlock_def, transpose_submatrix, hswap, submatrix_mul_equiv, blockDiagonal_transpose,
    ← blockDiagonal_mul]
  simp only [planarRot_transpose_mul_self, ← Pi.one_def, blockDiagonal_one]
  exact submatrix_one_equiv _

/-- Right orthogonality `agentRotBlock θ * (agentRotBlock θ)ᵀ = 1`. -/
@[simp] theorem agentRotBlock_mul_transpose_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → ℝ) : agentRotBlock θ * (agentRotBlock θ)ᵀ = 1 := by
  have hswap : (Prod.swap : ι × Fin 2 → Fin 2 × ι) = ⇑(Equiv.prodComm ι (Fin 2)) := rfl
  rw [agentRotBlock_def, transpose_submatrix, hswap, submatrix_mul_equiv, blockDiagonal_transpose,
    ← blockDiagonal_mul]
  simp only [planarRot_mul_transpose_self, ← Pi.one_def, blockDiagonal_one]
  exact submatrix_one_equiv _

/-- Action of `agentRotBlock θ` on a stacked vector `x : ι × Fin 2 → ℝ` at `(i, a)`. -/
theorem agentRotBlock_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ι → ℝ)
    (x : ι × Fin 2 → ℝ) (i : ι) (a : Fin 2) :
    (agentRotBlock θ *ᵥ x) (i, a) = (planarRot (θ i) *ᵥ fun b ↦ x (i, b)) a := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, agentRotBlock_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Action of `(agentRotBlock θ)ᵀ` on a stacked vector `x : ι × Fin 2 → ℝ` at `(i, a)`. -/
theorem agentRotBlock_transpose_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ι → ℝ)
    (x : ι × Fin 2 → ℝ) (i : ι) (a : Fin 2) :
    ((agentRotBlock θ)ᵀ *ᵥ x) (i, a) = ((planarRot (θ i))ᵀ *ᵥ fun b ↦ x (i, b)) a := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, transpose_apply, agentRotBlock_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Euclidean norm-squared invariance under `agentRotBlock θ`. -/
theorem sum_sq_agentRotBlock_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ι → ℝ)
    (x : ι × Fin 2 → ℝ) :
    ∑ ia, ((agentRotBlock θ *ᵥ x) ia) ^ 2 = ∑ ia, (x ia) ^ 2 := by
  have hdot : (agentRotBlock θ *ᵥ x) ⬝ᵥ (agentRotBlock θ *ᵥ x) = x ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, agentRotBlock_transpose_mul_self,
      one_mulVec]
  simpa only [dotProduct, sq] using hdot

/-- Induced $\ell_1$ norm of `agentRotBlock θ - 1` on a nonempty finite agent set. -/
theorem maxColL1Norm_agentRotBlock_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (θ : ι → ℝ) :
    maxColL1Norm (agentRotBlock θ - 1) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : ι ↦ 1 - Real.cos (θ i) + |Real.sin (θ i)|) := by
  rw [maxColL1Norm_eq_sup']
  have hcol : ∀ jb : ι × Fin 2,
      (∑ ia : ι × Fin 2, |(agentRotBlock θ - 1) ia jb|) =
        1 - Real.cos (θ jb.1) + |Real.sin (θ jb.1)| := fun ⟨j, b⟩ ↦ by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · have hentry : ∀ a : Fin 2,
          (agentRotBlock θ - 1) (j, a) (j, b) = (planarRot (θ j) - 1) a b := fun a ↦ by
        simp [Matrix.one_apply]
      simp_rw [hentry]
      have hcos : |Real.cos (θ j) - 1| = 1 - Real.cos (θ j) := by
        rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one (θ j)))]; ring
      fin_cases b <;> simp [Fin.sum_univ_two, hcos, add_comm]
    · intro i _ hij; exact Finset.sum_eq_zero fun a _ ↦ by simp [hij]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  simp_rw [hcol]
  refine le_antisymm
    (Finset.sup'_le _ _ fun jb _ ↦
      Finset.le_sup' (fun i : ι ↦ 1 - Real.cos (θ i) + |Real.sin (θ i)|) (Finset.mem_univ jb.1))
    (Finset.sup'_le _ _ fun i _ ↦ ?_)
  exact Finset.le_sup'
    (fun jb : ι × Fin 2 ↦ 1 - Real.cos (θ jb.1) + |Real.sin (θ jb.1)|) (Finset.mem_univ (i, 0))

/-- Planar formation centering projector $\Lambda = \Pi_\iota \otimes I_2$ on `ι × Fin 2`. -/
@[expose] noncomputable def formationProj (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (ι × Fin 2) (ι × Fin 2) ℝ :=
  consensusProjMatrix ι ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional expansion of `formationProj`. -/
theorem formationProj_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    formationProj ι = consensusProjMatrix ι ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- The centering projector `formationProj ι` is symmetric. -/
@[simp] theorem transpose_formationProj (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (formationProj ι)ᵀ = formationProj ι := by
  rw [formationProj_def, ← kroneckerMap_transpose, transpose_consensusProjMatrix, transpose_one]

/-- The centering projector `formationProj ι` is idempotent. -/
@[simp] theorem formationProj_mul_self (ι : Type*) [Fintype ι] [DecidableEq ι] :
    formationProj ι * formationProj ι = formationProj ι := by
  rw [formationProj_def, ← mul_kronecker_mul, consensusProjMatrix_mul_self, Matrix.mul_one]

/-- As an orthogonal projection, `formationProj ι` does not increase Euclidean norm-squared. -/
theorem sum_sq_formationProj_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι × Fin 2 → ℝ) :
    ∑ ia, ((formationProj ι *ᵥ x) ia) ^ 2 ≤ ∑ ia, (x ia) ^ 2 := by
  set y : ι × Fin 2 → ℝ := formationProj ι *ᵥ x
  set z : ι × Fin 2 → ℝ := (1 - formationProj ι) *ᵥ x
  have horth : y ⬝ᵥ z = 0 := by
    calc y ⬝ᵥ z = x ⬝ᵥ ((formationProj ι)ᵀ *ᵥ ((1 - formationProj ι) *ᵥ x)) := by
          dsimp only [y]; rw [← vecMul_transpose, ← dotProduct_mulVec]
      _ = x ⬝ᵥ ((formationProj ι * (1 - formationProj ι)) *ᵥ x) := by
          rw [transpose_formationProj, mulVec_mulVec]
      _ = 0 := by simp [mul_sub]
  have hdecomp : x = y + z := by ext ia; simp [y, z, sub_mulVec]
  have hpyth : x ⬝ᵥ x = y ⬝ᵥ y + z ⬝ᵥ z := by
    calc x ⬝ᵥ x = (y + z) ⬝ᵥ (y + z) := by rw [← hdecomp]
      _ = y ⬝ᵥ y + (y ⬝ᵥ z + (z ⬝ᵥ y + z ⬝ᵥ z)) := by
          rw [add_dotProduct, dotProduct_add, dotProduct_add, add_assoc]
      _ = y ⬝ᵥ y + z ⬝ᵥ z := by rw [dotProduct_comm z y, horth]; ring
  have hz_nn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hle : y ⬝ᵥ y ≤ x ⬝ᵥ x := by linarith
  simpa only [dotProduct, sq, y] using hle

/-- Right multiplication of `A.outLaplacian` by `consensusProjMatrix ι` leaves `A.outLaplacian`
invariant, since `A.outLaplacian *ᵥ 1 = 0`. -/
theorem outLaplacian_mul_consensusProjMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    A.outLaplacian * consensusProjMatrix ι = A.outLaplacian := by
  rw [consensusProjMatrix_def, mul_sub, Matrix.mul_one, Matrix.mul_smul]
  have hzero : A.outLaplacian * Matrix.of (fun _ _ : ι ↦ (1 : ℝ)) = 0 := by
    ext i j
    simpa [Matrix.mul_apply, mulVec, dotProduct] using
      congrFun (A.outLaplacian_mulVec_const (1 : ℝ)) i
  rw [hzero, smul_zero, sub_zero]

/-- Left multiplication of `A.outLaplacianᵀ` by `consensusProjMatrix ι` leaves `A.outLaplacianᵀ`
invariant. -/
theorem consensusProjMatrix_mul_outLaplacian_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    consensusProjMatrix ι * A.outLaplacianᵀ = A.outLaplacianᵀ := by
  simpa [transpose_mul] using congrArg Matrix.transpose (outLaplacian_mul_consensusProjMatrix A)

/-- Centering identity `(1 - A.outLaplacian) * consensusProjMatrix ι =
consensusProjMatrix ι - A.outLaplacian`. -/
theorem one_sub_outLaplacian_mul_consensusProjMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    (1 - A.outLaplacian) * consensusProjMatrix ι = consensusProjMatrix ι - A.outLaplacian := by
  rw [sub_mul, Matrix.one_mul, outLaplacian_mul_consensusProjMatrix]

/-- Kronecker centering absorption:
`(A.outLaplacian ⊗ₖ 1) * formationProj ι = A.outLaplacian ⊗ₖ 1`. -/
theorem outLaplacian_kronecker_mul_formationProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    (A.outLaplacian ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * formationProj ι =
      A.outLaplacian ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [formationProj_def, ← mul_kronecker_mul, outLaplacian_mul_consensusProjMatrix, Matrix.mul_one]

/-- Kronecker centering absorption:
`formationProj ι * (A.outLaplacianᵀ ⊗ₖ 1) = A.outLaplacianᵀ ⊗ₖ 1`. -/
theorem formationProj_mul_outLaplacian_transpose_kronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    formationProj ι * (A.outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      A.outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [formationProj_def, ← mul_kronecker_mul, consensusProjMatrix_mul_outLaplacian_transpose,
    Matrix.one_mul]

end StackedMatrices

/-! ### 3. Discrete-Time Formation Dynamics -/

section FormationDynamics

/-- Discrete-time forward-difference operator $\Delta_{h_k} p_k = h_k^{-1} (p_{k+1} - p_k)$. -/
@[expose] noncomputable def forwardDiff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℕ → ℝ) (p : ℕ → E) (k : ℕ) : E :=
  (h k)⁻¹ • (p (k + 1) - p k)

/-- Definitional expansion of `forwardDiff`. -/
theorem forwardDiff_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℕ → ℝ) (p : ℕ → E) (k : ℕ) :
    forwardDiff h p k = (h k)⁻¹ • (p (k + 1) - p k) := rfl

/-- When `h k ≠ 0`, `forwardDiff h p k = v` is equivalent to `p (k + 1) = p k + h k • v`. -/
theorem forwardDiff_eq_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : ℕ → ℝ} {p : ℕ → E} {k : ℕ} {v : E} (hh : h k ≠ 0) :
    forwardDiff h p k = v ↔ p (k + 1) = p k + h k • v := by
  rw [forwardDiff_def, inv_smul_eq_iff₀ hh, sub_eq_iff_eq_add']

/-- Relative displacement error sensed by agent `i` with respect to neighbor `j` under misalignment
`θ`: `sensedMeasurement θ p_i p_j d_i d_j = (planarRot θ)ᵀ *ᵥ (p_j - p_i - (d_j - d_i))`. -/
@[expose] noncomputable def sensedMeasurement (θ : ℝ) (p_i p_j d_i d_j : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (planarRot θ)ᵀ *ᵥ (p_j - p_i - (d_j - d_i))

/-- Definitional expansion of `sensedMeasurement`. -/
theorem sensedMeasurement_def (θ : ℝ) (p_i p_j d_i d_j : Fin 2 → ℝ) :
    sensedMeasurement θ p_i p_j d_i d_j = (planarRot θ)ᵀ *ᵥ (p_j - p_i - (d_j - d_i)) := rfl

/-- Self-measurement vanishes identically. -/
@[simp, grind =] theorem sensedMeasurement_self (θ : ℝ) (p_i d_i : Fin 2 → ℝ) :
    sensedMeasurement θ p_i p_i d_i d_i = 0 := by simp [sensedMeasurement_def]

/-- Equivalence between `sensedMeasurement` and the local-frame relative displacement. -/
theorem sensedMeasurement_eq_localFrame {θ : ℝ} {p_i p_j d_i d_j p_ii p_ji d_ii d_ji : Fin 2 → ℝ}
    (hp : p_j - p_i = planarRot θ *ᵥ (p_ji - p_ii))
    (hd : d_j - d_i = planarRot θ *ᵥ (d_ji - d_ii)) :
    sensedMeasurement θ p_i p_j d_i d_j = p_ji - p_ii - (d_ji - d_ii) := by
  rw [sensedMeasurement_def, hp, hd, ← mulVec_sub, mulVec_mulVec, planarRot_transpose_mul_self,
    one_mulVec]

/-- Distributed formation control protocol
$u^i = \sum_j a^{ij} (R^i)^\top (p^j - p^i - (d^j - d^i))$ for agent `i`. -/
@[expose] noncomputable def formationControlInput {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (θ : ι → ℝ) (p d : ι → Fin 2 → ℝ) (i : ι) : Fin 2 → ℝ :=
  ∑ j, A i j • sensedMeasurement (θ i) (p i) (p j) (d i) (d j)

/-- Definitional expansion of `formationControlInput`. -/
theorem formationControlInput_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (θ : ι → ℝ) (p d : ι → Fin 2 → ℝ) (i : ι) :
    formationControlInput A θ p d i =
      ∑ j, A i j • sensedMeasurement (θ i) (p i) (p j) (d i) (d j) := rfl

/-- Summing `formationControlInput` over `j : ι` equals summing over `inNeighborSet A i`. -/
theorem formationControlInput_eq_finsum_inNeighborSet {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (θ : ι → ℝ) (p d : ι → Fin 2 → ℝ) (i : ι) :
    formationControlInput A θ p d i =
      ∑ᶠ j ∈ inNeighborSet A i, A i j • sensedMeasurement (θ i) (p i) (p j) (d i) (d j) := by
  classical
  rw [formationControlInput_def, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
  rw [Set.Finite.mem_toFinset, mem_inNeighborSet_iff, not_and_or, not_ne_iff, not_ne_iff] at hj
  rcases hj with rfl | hzero <;> simp [*]

/-- Filtered `Finset` form of `formationControlInput` over `j ≠ i ∧ A i j ≠ 0`. -/
theorem formationControlInput_eq_sum_inNeighbor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (θ : ι → ℝ) (p d : ι → Fin 2 → ℝ) (i : ι) :
    formationControlInput A θ p d i =
      ∑ j with j ≠ i ∧ A i j ≠ 0, A i j • sensedMeasurement (θ i) (p i) (p j) (d i) (d j) := by
  rw [formationControlInput_def]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, Decidable.not_not] at hj
  rcases hj with rfl | hzero <;> simp [*]

/-- Position formation error $\varepsilon^i = p^i - d^i \in \mathbb{R}^2$ of agent `i`. -/
@[expose] def formationError {ι : Type*} (p d : ι → Fin 2 → ℝ) (i : ι) : Fin 2 → ℝ := p i - d i

/-- Definitional expansion of `formationError`. -/
theorem formationError_def {ι : Type*} (p d : ι → Fin 2 → ℝ) (i : ι) :
    formationError p d i = p i - d i := rfl

/-- Coordinate evaluation of `formationError`. -/
@[simp, grind =] theorem formationError_apply {ι : Type*} (p d : ι → Fin 2 → ℝ) (i : ι)
    (a : Fin 2) : formationError p d i a = p i a - d i a := rfl

/-- Stacked `2N`-dimensional vector $\varepsilon \in \mathbb{R}^{\iota \times 2}$. -/
@[expose] def formationErrorVec {ι : Type*} (p d : ι → Fin 2 → ℝ) : ι × Fin 2 → ℝ :=
  fun ia ↦ p ia.1 ia.2 - d ia.1 ia.2

/-- Definitional expansion of `formationErrorVec`. -/
theorem formationErrorVec_def {ι : Type*} (p d : ι → Fin 2 → ℝ) :
    formationErrorVec p d = fun ia ↦ p ia.1 ia.2 - d ia.1 ia.2 := rfl

/-- Coordinate evaluation of `formationErrorVec`. -/
@[simp, grind =] theorem formationErrorVec_apply {ι : Type*} (p d : ι → Fin 2 → ℝ)
    (ia : ι × Fin 2) : formationErrorVec p d ia = p ia.1 ia.2 - d ia.1 ia.2 := rfl

/-- Agentwise discrete-time formation error recursion:
$\varepsilon^i_{k+1} = \varepsilon^i_k - h_k (R^i_k)^\top \sum_j \ell^{ij}_k \varepsilon^j_k$. -/
theorem formationError_succ_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ → Matrix ι ι ℝ) (θ : ℕ → ι → ℝ) (h : ℕ → ℝ) (p : ℕ → ι → Fin 2 → ℝ)
    (d : ι → Fin 2 → ℝ) (k : ℕ)
    (hp : ∀ i, p (k + 1) i = p k i + h k • formationControlInput (A k) (θ k) (p k) d i)
    (i : ι) :
    formationError (p (k + 1)) d i =
      formationError (p k) d i -
        h k • ((planarRot (θ k i))ᵀ *ᵥ
          ∑ j, (A k).outLaplacian i j • formationError (p k) d j) := by
  have hlap : ∑ j, (A k).outLaplacian i j • formationError (p k) d j =
      -∑ j, A k i j • (p k j - p k i - (d j - d i)) := by
    ext a
    simp only [Finset.sum_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, formationError_apply,
      smul_eq_mul]
    have hcoord := (A k).outLaplacian_mulVec_apply (fun j ↦ p k j a - d j a) i
    simp only [mulVec, dotProduct] at hcoord
    rw [hcoord, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hctrl : formationControlInput (A k) (θ k) (p k) d i =
      -((planarRot (θ k i))ᵀ *ᵥ ∑ j, (A k).outLaplacian i j • formationError (p k) d j) := by
    rw [hlap, mulVec_neg, neg_neg, formationControlInput_def]
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, sensedMeasurement_def, mulVec, dotProduct,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  ext a
  have hpi := congrFun (hp i) a
  have hctrl_a := congrFun hctrl a
  simp only [formationError_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
    smul_eq_mul] at hpi hctrl_a ⊢
  rw [hpi, hctrl_a]
  ring

/-- Matrix decomposition identity:
`(1 - c • (Rᵀ * Λ)) + c • (Rᵀ * ((1 - L) ⊗ₖ 1) * Λ) = 1 - c • (Rᵀ * (L ⊗ₖ 1))`. -/
theorem one_sub_smul_add_smul_formationProj_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (θ : ι → ℝ) (c : ℝ) :
    (1 - c • ((agentRotBlock θ)ᵀ * formationProj ι)) +
        c • ((agentRotBlock θ)ᵀ * ((1 - A.outLaplacian) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          formationProj ι) =
      1 - c • ((agentRotBlock θ)ᵀ * (A.outLaplacian ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  have hkron : ((1 - A.outLaplacian) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * formationProj ι =
      formationProj ι - (A.outLaplacian ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [formationProj_def, ← mul_kronecker_mul, one_sub_outLaplacian_mul_consensusProjMatrix,
      Matrix.mul_one]
    ext ia jb; simp [sub_mul]
  rw [Matrix.mul_assoc (agentRotBlock θ)ᵀ, hkron, mul_sub, smul_sub]
  abel

/-- Stacked vector form of the discrete-time formation error recursion in out-Laplacian
coordinates:
$\varepsilon_{k+1} =
  (I_{2N} - h_k \mathcal{R}_k^\top (\mathcal{L}_k \otimes I_2)) \varepsilon_k$. -/
theorem formationErrorVec_succ_eq_outLaplacian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ → Matrix ι ι ℝ) (θ : ℕ → ι → ℝ) (h : ℕ → ℝ) (p : ℕ → ι → Fin 2 → ℝ)
    (d : ι → Fin 2 → ℝ) (k : ℕ)
    (hp : ∀ i, p (k + 1) i = p k i + h k • formationControlInput (A k) (θ k) (p k) d i) :
    formationErrorVec (p (k + 1)) d =
      (1 - h k • ((agentRotBlock (θ k))ᵀ *
        ((A k).outLaplacian ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)))) *ᵥ
        formationErrorVec (p k) d := by
  have hvec : ((A k).outLaplacian ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
      formationErrorVec (p k) d =
      fun ib ↦ (∑ j, (A k).outLaplacian ib.1 j • formationError (p k) d j) ib.2 := by
    ext ⟨i, b⟩
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, formationErrorVec_apply,
      Finset.sum_apply, Pi.smul_apply, formationError_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hcb; simp [Matrix.one_apply_ne hcb.symm]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  ext ⟨i, a⟩
  have herr := congrFun (formationError_succ_eq A θ h p d k hp i) a
  simp only [formationError_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at herr
  rw [formationErrorVec_apply, herr, sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec,
    hvec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, formationErrorVec_apply,
    agentRotBlock_transpose_mulVec_apply]

/-- Stacked centered vector form of the discrete-time formation error recursion:
$\varepsilon_{k+1} = (I_{2N} - h_k \mathcal{R}_k^\top \Lambda)\varepsilon_k +
h_k \mathcal{R}_k^\top ((I_N - \mathcal{L}_k) \otimes I_2) \Lambda \varepsilon_k$. -/
theorem formationErrorVec_succ_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ → Matrix ι ι ℝ) (θ : ℕ → ι → ℝ) (h : ℕ → ℝ) (p : ℕ → ι → Fin 2 → ℝ)
    (d : ι → Fin 2 → ℝ) (k : ℕ)
    (hp : ∀ i, p (k + 1) i = p k i + h k • formationControlInput (A k) (θ k) (p k) d i) :
    formationErrorVec (p (k + 1)) d =
      ((1 - h k • ((agentRotBlock (θ k))ᵀ * formationProj ι)) +
        h k • ((agentRotBlock (θ k))ᵀ *
          ((1 - (A k).outLaplacian) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          formationProj ι)) *ᵥ
        formationErrorVec (p k) d := by
  rw [one_sub_smul_add_smul_formationProj_eq, formationErrorVec_succ_eq_outLaplacian A θ h p d k hp]

end FormationDynamics

/-! ### 4. Intended-Domain Non-Vacuity Witness on Four Planar Agents -/

section Witness

/-- Concrete `4`-agent signed coupling matrix with positive arcs `1 / 5` from `0, 1` and
competitive arcs `-2 / 25` on `(2, 3)` and `(3, 2)`. -/
@[expose] noncomputable def signedFourAgentMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1 / 5, 0, 0],
              ![1 / 5, 0, 0, 0],
              ![1 / 5, 1 / 5, 0, -(2 / 25)],
              ![1 / 5, 1 / 5, -(2 / 25), 0]]

/-- Definitional expansion of `signedFourAgentMatrix`. -/
theorem signedFourAgentMatrix_def :
    signedFourAgentMatrix =
      Matrix.of ![![0, 1 / 5, 0, 0],
                  ![1 / 5, 0, 0, 0],
                  ![1 / 5, 1 / 5, 0, -(2 / 25)],
                  ![1 / 5, 1 / 5, -(2 / 25), 0]] := rfl

/-- Entrywise evaluation of `signedFourAgentMatrix`. -/
@[simp, grind =] theorem signedFourAgentMatrix_apply (i j : Fin 4) :
    signedFourAgentMatrix i j =
      ![![0, 1 / 5, 0, 0],
        ![1 / 5, 0, 0, 0],
        ![1 / 5, 1 / 5, 0, -(2 / 25)],
        ![1 / 5, 1 / 5, -(2 / 25), 0]] i j := rfl

/-- Joint non-vacuity witness on `Fin 4`: `signedFourAgentMatrix` has both positive and negative
arcs, satisfies `IsGeneralCouplingMatrix (1 / 5) (2 / 25)`, is neighbor-shared (hence has
preconnected positive graph), and satisfies `ergodicCoeff (1 - outLaplacian) ≤ 24 / 25`. -/
theorem signedFourAgentMatrix_properties :
    (posEdgeSet signedFourAgentMatrix).Nonempty ∧
      (negEdgeSet signedFourAgentMatrix).Nonempty ∧
      IsGeneralCouplingMatrix (1 / 5) (2 / 25) signedFourAgentMatrix ∧
      IsNeighborShared signedFourAgentMatrix ∧
      (posUndirectedGraph signedFourAgentMatrix).Preconnected ∧
      ergodicCoeff (1 - signedFourAgentMatrix.outLaplacian) ≤ 24 / 25 := by
  have hpos_ne : (posEdgeSet signedFourAgentMatrix).Nonempty := ⟨(1, 0), by simp⟩
  have hneg_ne : (negEdgeSet signedFourAgentMatrix).Nonempty := ⟨(3, 2), by simp⟩
  have hgc : IsGeneralCouplingMatrix (1 / 5) (2 / 25) signedFourAgentMatrix := by
    rw [isGeneralCouplingMatrix_iff]
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
    · intro i; fin_cases i <;> simp [Fin.sum_univ_four, Finset.sum_filter] <;> norm_num
    · intro i; fin_cases i <;> simp [Fin.sum_univ_four, Finset.sum_filter] <;> norm_num
  have hns : IsNeighborShared signedFourAgentMatrix := by
    rw [isNeighborShared_iff]
    intro p q hpq
    fin_cases p <;> fin_cases q
    all_goals first
      | exact (hpq rfl).elim
      | refine ⟨0, ?_, ?_⟩ <;> (intro h; simp at h ⊢)
  have hbound : ergodicCoeff (1 - signedFourAgentMatrix.outLaplacian) ≤ 24 / 25 := by
    calc ergodicCoeff (1 - signedFourAgentMatrix.outLaplacian)
          ≤ 1 - 1 / 5 + 2 * (2 / 25) := ergodicCoeff_one_sub_outLaplacian_le hgc hns
      _ = 24 / 25 := by norm_num
  exact ⟨hpos_ne, hneg_ne, hgc, hns,
    preconnected_posUndirectedGraph_of_isNeighborShared hns, hbound⟩

end Witness

end Papers.arxiv_2306_02132
