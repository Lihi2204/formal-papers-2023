module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Chengkai Zhu, Keming He,
   Mingrui Jing, Xin Wang, "Virtual Quantum Markov Chains", arXiv:2312.02031,
   https://arxiv.org/abs/2312.02031, DOI: https://doi.org/10.1109/tit.2025.3568128. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02031.Defs
public import PaperLib.Analysis.Matrix.TraceNormDuality
public import PaperLib.Optimization.Conic.HermitianSemidefinite

import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Approximate Virtual Quantum Markov Chains and SDP Strong Duality

Formalizes Section 4 and Appendix C of "Virtual Quantum Markov Chains" (`arXiv:2312.02031`):

1. **Hölder observable expectation bound (Eq. (61))**: `abs_trace_observable_sub_le` and
   `abs_trace_observable_sub_le_approxVQMCDist`.
2. **Choi-action linear operator and adjoint contraction**: `choiRecoveryAction`,
   `dualChoiContraction`, `choiRecoveryAction_eq_idTensorLinearMap`,
   `choiRecoveryAction_eq_partialTraceB`, and `hermTraceInner_choiRecoveryAction`.
3. **Corrected Approximate-VQMC Primal and Dual SDPs**: `ApproxPrimalFeasible`, `approxPrimalOpt`,
   `ApproxDualFeasible`, `approxDualOpt`, `approxPrimalOpt_eq_half_approxVQMCDist`,
   `approxDual_weak_duality`, Slater strong duality `approxDualOpt_eq_approxPrimalOpt`, and
   primal HPTP attainment `exists_optimal_hptp_approxVQMCDist`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_02031

/-! ### 1. Hölder Observable Expectation Bound (Eq. (61)) -/

section HolderBound

/-- **Eq. (61) (`Eq:upperbound_approx_vqmc`)**: For any observable `O` and states `ρ, ρ_hat` on
`A × (B × C)`, `‖Tr(O ρ_hat) - Tr(O ρ)‖ ≤ ‖O‖_∞ · ‖ρ_hat - ρ‖₁`. -/
theorem abs_trace_observable_sub_le {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (O ρ ρ_hat : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    ‖CStarMatrix.trace (O * ρ_hat) - CStarMatrix.trace (O * ρ)‖ ≤
      ‖Matrix.toEuclideanCLM (n := A × (B × C)) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm O)‖ *
        (CStarMatrix.ofMatrix.symm (ρ_hat - ρ)).traceNorm := by
  have hsub : CStarMatrix.trace (O * ρ_hat) - CStarMatrix.trace (O * ρ) =
      (CStarMatrix.ofMatrix.symm O * CStarMatrix.ofMatrix.symm (ρ_hat - ρ)).trace := by
    rw [← CStarMatrix.trace_sub, ← mul_sub]
    exact congrArg Matrix.trace (CStarMatrix.ofMatrix_symm_mul O (ρ_hat - ρ))
  rw [hsub]
  exact Matrix.norm_trace_mul_le_opNorm_mul_traceNorm _ _

/-- **Eq. (61) at an optimal HPTP recovery map**: if `M` attains `approxVQMCDist ρ`, then
`‖Tr(O (id_A ⊗ M)(ρ_{AB})) - Tr(O ρ)‖ ≤ ‖O‖_∞ · approxVQMCDist ρ`. -/
theorem abs_trace_observable_sub_le_approxVQMCDist {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (O ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    {M : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ}
    (hopt : (CStarMatrix.ofMatrix.symm
      (idTensorLinearMap A M (partialTraceC A B C ρ) - ρ)).traceNorm = approxVQMCDist ρ) :
    ‖CStarMatrix.trace (O * idTensorLinearMap A M (partialTraceC A B C ρ)) -
        CStarMatrix.trace (O * ρ)‖ ≤
      ‖Matrix.toEuclideanCLM (n := A × (B × C)) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm O)‖ *
        approxVQMCDist ρ := by
  simpa [hopt] using abs_trace_observable_sub_le O ρ
    (idTensorLinearMap A M (partialTraceC A B C ρ))

end HolderBound

/-! ### 2. Choi-Action Linear Operator and Adjoint Contraction -/

section ChoiOperators

/-- Choi recovery action sending a Choi matrix `J` on `B × (B × C)` to the operator
`Tr_B[(ρ_{AB}^{T_B} ⊗ I_{B'C})(I_A ⊗ J)]` on `A × (B × C)`. -/
def choiRecoveryAction {A B C : Type*} [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    CStarMatrix (B × (B × C)) (B × (B × C)) ℂ →ₗ[ℂ]
      CStarMatrix (A × (B × C)) (A × (B × C)) ℂ where
  toFun J := CStarMatrix.ofMatrix (Matrix.of fun (a, bc) (a', bc') ↦
    ∑ b : B, ∑ b' : B, (partialTraceC A B C ρ) (a, b) (a', b') * J (b, bc) (b', bc'))
  map_add' J₁ J₂ := by
    ext ⟨a, bc⟩ ⟨a', bc'⟩
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c J := by
    ext ⟨a, bc⟩ ⟨a', bc'⟩
    simp only [CStarMatrix.smul_apply, smul_eq_mul, RingHom.id_apply, CStarMatrix.ofMatrix_apply,
      Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ by ring

theorem choiRecoveryAction_def {A B C : Type*} [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ) :
    choiRecoveryAction ρ J = CStarMatrix.ofMatrix (Matrix.of fun (a, bc) (a', bc') ↦
      ∑ b : B, ∑ b' : B, (partialTraceC A B C ρ) (a, b) (a', b') * J (b, bc) (b', bc')) := by
  ext ⟨a, bc⟩ ⟨a', bc'⟩
  change (∑ b : B, ∑ b' : B, (partialTraceC A B C ρ) (a, b) (a', b') * J (b, bc) (b', bc')) = _
  rfl

@[simp] theorem choiRecoveryAction_apply {A B C : Type*} [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ) (a a' : A) (bc bc' : B × C) :
    choiRecoveryAction ρ J (a, bc) (a', bc') =
      ∑ b : B, ∑ b' : B, (partialTraceC A B C ρ) (a, b) (a', b') * J (b, bc) (b', bc') := by
  change (∑ b : B, ∑ b' : B, (partialTraceC A B C ρ) (a, b) (a', b') * J (b, bc) (b', bc')) = _
  rfl

/-- When `J` is the flattened Choi matrix of `M`, `choiRecoveryAction ρ J` equals
`(id_A ⊗ M)(ρ_{AB})`. -/
theorem choiRecoveryAction_eq_idTensorLinearMap {A B C : Type*} [Fintype B] [Fintype C]
    [DecidableEq B] (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (M : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ) :
    choiRecoveryAction ρ (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix M)) =
      idTensorLinearMap A M (partialTraceC A B C ρ) := by
  ext ⟨a, bc⟩ ⟨a', bc'⟩
  rw [choiRecoveryAction_apply, idTensorLinearMap_apply]
  let X : CStarMatrix B B ℂ :=
    CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm (partialTraceC A B C ρ)).submatrix
      (a, ·) (a', ·))
  change (∑ b : B, ∑ b' : B, partialTraceC A B C ρ (a, b) (a', b') *
      M (CStarMatrix.stdBasis b b') bc bc') = M X bc bc'
  rw [CStarMatrix.apply_eq_sum_choiMatrix M X]
  simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
    CStarMatrix.choiMatrix_apply]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
  rfl

/-- Explicit partial-trace formula `Tr_B[(ρ_{AB}^{T_B} ⊗ I_{B'C})(I_A ⊗ J)]` matching Eq. (62)
and Appendix C. -/
theorem choiRecoveryAction_eq_partialTraceB {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ) :
    choiRecoveryAction ρ J = CStarMatrix.ofMatrix (Matrix.of fun (a, bc) (a', bc') ↦
      ∑ b : B, ((CStarMatrix.ofMatrix.symm (partialTransposeRight (partialTraceC A B C ρ)) ⊗ₖ
        (1 : Matrix (B × C) (B × C) ℂ)) *
        ((1 : Matrix A A ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm J).submatrix
          (prodAssocEquiv A B (B × C)) (prodAssocEquiv A B (B × C)))
        ((a, b), bc) ((a', b), bc')) := by
  ext ⟨a, bc⟩ ⟨a', bc'⟩
  rw [choiRecoveryAction_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  have hterm (b : B) :
      ((CStarMatrix.ofMatrix.symm (partialTransposeRight (partialTraceC A B C ρ)) ⊗ₖ
        (1 : Matrix (B × C) (B × C) ℂ)) *
        ((1 : Matrix A A ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm J).submatrix
          (prodAssocEquiv A B (B × C)) (prodAssocEquiv A B (B × C)))
        ((a, b), bc) ((a', b), bc') =
      ∑ b₁ : B, partialTraceC A B C ρ (a, b₁) (a', b) * J (b₁, bc) (b, bc') := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have h1 : ∀ x : A × B,
        ∑ y : B × C,
          (CStarMatrix.ofMatrix.symm (partialTransposeRight (partialTraceC A B C ρ)) ⊗ₖ
            (1 : Matrix (B × C) (B × C) ℂ)) ((a, b), bc) (x, y) *
          ((1 : Matrix A A ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm J).submatrix
            (prodAssocEquiv A B (B × C)) (prodAssocEquiv A B (B × C)) (x, y) ((a', b), bc') =
        if x.1 = a' then
          partialTraceC A B C ρ (a, x.2) (a', b) * J (x.2, bc) (b, bc')
        else 0 := by
      intro ⟨a₁, b₁⟩
      rw [Finset.sum_eq_single bc]
      · simp only [Matrix.kronecker_apply, CStarMatrix.ofMatrix_symm_apply,
          partialTransposeRight_apply, Matrix.one_apply, ↓reduceIte, mul_one,
          Matrix.submatrix_apply, prodAssocEquiv_apply]
        by_cases ha₁ : a₁ = a'
        · subst ha₁; simp
        · simp [ha₁]
      · intro y _ hy
        simp [Ne.symm hy]
      · intro hbc
        exact False.elim (hbc (Finset.mem_univ bc))
    simp_rw [h1, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a']
    · simp only [↓reduceIte]
    · intro a₁ _ ha₁
      exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ha₁
    · intro ha'; exact False.elim (ha' (Finset.mem_univ a'))
  simp_rw [hterm]
  exact Finset.sum_comm

/-- Dual contraction `Φ^*(R) = Tr_A[(R_{AB'C} ⊗ I_B)(ρ_{AB}^{T_B} ⊗ I_{B'C})]` on `B × (B × C)`. -/
def dualChoiContraction {A B C : Type*} [Fintype A] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    CStarMatrix (A × (B × C)) (A × (B × C)) ℂ →ₗ[ℂ]
      CStarMatrix (B × (B × C)) (B × (B × C)) ℂ where
  toFun R := CStarMatrix.ofMatrix (Matrix.of fun (b, bc) (b', bc') ↦
    ∑ a : A, ∑ a' : A, (partialTraceC A B C ρ) (a', b') (a, b) * R (a, bc) (a', bc'))
  map_add' R₁ R₂ := by
    ext ⟨b, bc⟩ ⟨b', bc'⟩
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c R := by
    ext ⟨b, bc⟩ ⟨b', bc'⟩
    simp only [CStarMatrix.smul_apply, smul_eq_mul, RingHom.id_apply, CStarMatrix.ofMatrix_apply,
      Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ by ring

theorem dualChoiContraction_def {A B C : Type*} [Fintype A] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (R : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    dualChoiContraction ρ R = CStarMatrix.ofMatrix (Matrix.of fun (b, bc) (b', bc') ↦
      ∑ a : A, ∑ a' : A, (partialTraceC A B C ρ) (a', b') (a, b) * R (a, bc) (a', bc')) := by
  ext ⟨b, bc⟩ ⟨b', bc'⟩
  change (∑ a : A, ∑ a' : A, (partialTraceC A B C ρ) (a', b') (a, b) * R (a, bc) (a', bc')) = _
  rfl

@[simp] theorem dualChoiContraction_apply {A B C : Type*} [Fintype A] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (R : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (b b' : B) (bc bc' : B × C) :
    dualChoiContraction ρ R (b, bc) (b', bc') =
      ∑ a : A, ∑ a' : A, (partialTraceC A B C ρ) (a', b') (a, b) * R (a, bc) (a', bc') := by
  change (∑ a : A, ∑ a' : A, (partialTraceC A B C ρ) (a', b') (a, b) * R (a, bc) (a', bc')) = _
  rfl

theorem choiRecoveryAction_conjTranspose {A B C : Type*} [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : IsSelfAdjoint ρ)
    (J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ) :
    (choiRecoveryAction ρ J).conjTranspose = choiRecoveryAction ρ J.conjTranspose := by
  ext ⟨a, bc⟩ ⟨a', bc'⟩
  have hpt : IsSelfAdjoint (partialTraceC A B C ρ) := by
    rw [isSelfAdjoint_iff, CStarMatrix.star_eq_conjTranspose, partialTraceC_conjTranspose,
      ← CStarMatrix.star_eq_conjTranspose, hρ.star_eq]
  rw [CStarMatrix.conjTranspose_apply, choiRecoveryAction_apply, choiRecoveryAction_apply]
  simp only [star_sum, star_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
  have hρ_entry : star (partialTraceC A B C ρ (a', b') (a, b)) =
      partialTraceC A B C ρ (a, b) (a', b') := by
    have hs := congrArg (fun Z : CStarMatrix (A × B) (A × B) ℂ ↦ Z (a, b) (a', b')) hpt.star_eq
    simpa [CStarMatrix.star_apply] using hs
  rw [hρ_entry, CStarMatrix.conjTranspose_apply, mul_comm]

theorem isSelfAdjoint_choiRecoveryAction {A B C : Type*} [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ}
    {J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ} :
    IsSelfAdjoint ρ → IsSelfAdjoint J → IsSelfAdjoint (choiRecoveryAction ρ J) := by
  intro hρ hJ
  rw [isSelfAdjoint_iff, CStarMatrix.star_eq_conjTranspose, choiRecoveryAction_conjTranspose hρ,
    ← CStarMatrix.star_eq_conjTranspose, hJ.star_eq]

theorem dualChoiContraction_conjTranspose {A B C : Type*} [Fintype A] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : IsSelfAdjoint ρ)
    (R : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    (dualChoiContraction ρ R).conjTranspose = dualChoiContraction ρ R.conjTranspose := by
  ext ⟨b, bc⟩ ⟨b', bc'⟩
  have hpt : IsSelfAdjoint (partialTraceC A B C ρ) := by
    rw [isSelfAdjoint_iff, CStarMatrix.star_eq_conjTranspose, partialTraceC_conjTranspose,
      ← CStarMatrix.star_eq_conjTranspose, hρ.star_eq]
  rw [CStarMatrix.conjTranspose_apply, dualChoiContraction_apply, dualChoiContraction_apply]
  simp only [star_sum, star_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
  have hρ_entry : star (partialTraceC A B C ρ (a, b) (a', b')) =
      partialTraceC A B C ρ (a', b') (a, b) := by
    have hs := congrArg (fun Z : CStarMatrix (A × B) (A × B) ℂ ↦ Z (a', b') (a, b)) hpt.star_eq
    simpa [CStarMatrix.star_apply] using hs
  rw [hρ_entry, CStarMatrix.conjTranspose_apply, mul_comm]

theorem isSelfAdjoint_dualChoiContraction {A B C : Type*} [Fintype A] [Fintype C]
    {ρ R : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ}
    (hρ : IsSelfAdjoint ρ) (hR : IsSelfAdjoint R) :
    IsSelfAdjoint (dualChoiContraction ρ R) := by
  rw [isSelfAdjoint_iff, CStarMatrix.star_eq_conjTranspose, dualChoiContraction_conjTranspose hρ,
    ← CStarMatrix.star_eq_conjTranspose, hR.star_eq]

theorem trace_mul_choiRecoveryAction {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ R : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ) :
    CStarMatrix.trace (R * choiRecoveryAction ρ J) =
      CStarMatrix.trace (dualChoiContraction ρ R * J) := by
  have lhs_eq :
      CStarMatrix.trace (R * choiRecoveryAction ρ J) =
      ∑ a : A, ∑ bc : B × C, ∑ a' : A, ∑ bc' : B × C, ∑ b : B, ∑ b' : B,
        (partialTraceC A B C ρ) (a', b) (a, b') * R (a, bc) (a', bc') * J (b, bc') (b', bc) := by
    rw [CStarMatrix.trace_def]
    change (∑ p : A × (B × C), ∑ q : A × (B × C),
      R p q * choiRecoveryAction ρ J q p) = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun bc _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun bc' _ ↦ ?_
    rw [choiRecoveryAction_apply]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ by ring
  have rhs_eq :
      CStarMatrix.trace (dualChoiContraction ρ R * J) =
      ∑ b' : B, ∑ bc' : B × C, ∑ b : B, ∑ bc : B × C, ∑ a : A, ∑ a' : A,
        (partialTraceC A B C ρ) (a', b) (a, b') * R (a, bc') (a', bc) * J (b, bc) (b', bc') := by
    rw [CStarMatrix.trace_def]
    change (∑ p : B × (B × C), ∑ q : B × (B × C),
      dualChoiContraction ρ R p q * J q p) = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun bc' _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun bc _ ↦ ?_
    rw [dualChoiContraction_apply]
    simp_rw [Finset.sum_mul]
  rw [lhs_eq, rhs_eq]
  let f : A → A → B → B → (B × C) → (B × C) → ℂ := fun a a' b b' bc bc' ↦
    (partialTraceC A B C ρ) (a', b) (a, b') * R (a, bc) (a', bc') * J (b, bc') (b', bc)
  change (∑ a : A, ∑ bc : B × C, ∑ a' : A, ∑ bc' : B × C, ∑ b : B, ∑ b' : B, f a a' b b' bc bc') =
      ∑ b' : B, ∑ bc' : B × C, ∑ b : B, ∑ bc : B × C, ∑ a : A, ∑ a' : A, f a a' b b' bc' bc
  have step1 (a : A) (bc : B × C) (a' : A) :
      (∑ bc' : B × C, ∑ b : B, ∑ b' : B, f a a' b b' bc bc') =
        ∑ b : B, ∑ b' : B, ∑ bc' : B × C, f a a' b b' bc bc' := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have step2 (a : A) (bc : B × C) :
      (∑ a' : A, ∑ b : B, ∑ b' : B, ∑ bc' : B × C, f a a' b b' bc bc') =
        ∑ b : B, ∑ b' : B, ∑ bc' : B × C, ∑ a' : A, f a a' b b' bc bc' := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have step3 (a : A) :
      (∑ bc : B × C, ∑ b : B, ∑ b' : B, ∑ bc' : B × C, ∑ a' : A, f a a' b b' bc bc') =
        ∑ b' : B, ∑ bc' : B × C, ∑ b : B, ∑ bc : B × C, ∑ a' : A, f a a' b b' bc bc' := by
    calc ∑ bc : B × C, ∑ b : B, ∑ b' : B, ∑ bc' : B × C, ∑ a' : A, f a a' b b' bc bc'
        = ∑ b : B, ∑ bc : B × C, ∑ b' : B, ∑ bc' : B × C, ∑ a' : A, f a a' b b' bc bc' :=
          Finset.sum_comm
      _ = ∑ b : B, ∑ b' : B, ∑ bc : B × C, ∑ bc' : B × C, ∑ a' : A, f a a' b b' bc bc' :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ b : B, ∑ b' : B, ∑ bc' : B × C, ∑ bc : B × C, ∑ a' : A, f a a' b b' bc bc' :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ b' : B, ∑ b : B, ∑ bc' : B × C, ∑ bc : B × C, ∑ a' : A, f a a' b b' bc bc' :=
          Finset.sum_comm
      _ = ∑ b' : B, ∑ bc' : B × C, ∑ b : B, ∑ bc : B × C, ∑ a' : A, f a a' b b' bc bc' :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  simp_rw [step1, step2, step3]
  calc ∑ a : A, ∑ b' : B, ∑ bc' : B × C, ∑ b : B, ∑ bc : B × C, ∑ a' : A, f a a' b b' bc bc'
      = ∑ b' : B, ∑ a : A, ∑ bc' : B × C, ∑ b : B, ∑ bc : B × C, ∑ a' : A, f a a' b b' bc bc' :=
        Finset.sum_comm
    _ = ∑ b' : B, ∑ bc' : B × C, ∑ a : A, ∑ b : B, ∑ bc : B × C, ∑ a' : A, f a a' b b' bc bc' :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ b' : B, ∑ bc' : B × C, ∑ b : B, ∑ a : A, ∑ bc : B × C, ∑ a' : A, f a a' b b' bc bc' :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ b' : B, ∑ bc' : B × C, ∑ b : B, ∑ bc : B × C, ∑ a : A, ∑ a' : A, f a a' b b' bc bc' :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ b' : B, ∑ bc' : B × C, ∑ b : B, ∑ bc : B × C, ∑ a : A, ∑ a' : A, f a a' b b' bc' bc := by
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        calc (∑ bc' : B × C, ∑ b : B, ∑ bc : B × C, ∑ a : A, ∑ a' : A, f a a' b b' bc bc')
            = ∑ b : B, ∑ bc' : B × C, ∑ bc : B × C, ∑ a : A, ∑ a' : A, f a a' b b' bc bc' :=
              Finset.sum_comm
          _ = ∑ b : B, ∑ bc : B × C, ∑ bc' : B × C, ∑ a : A, ∑ a' : A, f a a' b b' bc bc' :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ b : B, ∑ bc' : B × C, ∑ bc : B × C, ∑ a : A, ∑ a' : A, f a a' b b' bc' bc :=
              rfl
          _ = ∑ bc' : B × C, ∑ b : B, ∑ bc : B × C, ∑ a : A, ∑ a' : A, f a a' b b' bc' bc :=
              Finset.sum_comm

/-- Adjoint identity in `Matrix.hermTraceInner`:
`⟨R, choiRecoveryAction ρ J⟩ = ⟨dualChoiContraction ρ R, J⟩`. -/
theorem hermTraceInner_choiRecoveryAction {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ R : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ) :
    Matrix.hermTraceInner (CStarMatrix.ofMatrix.symm R)
        (CStarMatrix.ofMatrix.symm (choiRecoveryAction ρ J)) =
      Matrix.hermTraceInner (CStarMatrix.ofMatrix.symm (dualChoiContraction ρ R))
        (CStarMatrix.ofMatrix.symm J) := by
  have htr := congrArg Complex.re (trace_mul_choiRecoveryAction ρ R J)
  simpa [Matrix.hermTraceInner_def, CStarMatrix.trace_def, CStarMatrix.ofMatrix_symm_mul] using htr

/-- Explicit partial-trace formula `Tr_A[(R_{AB'C} ⊗ I_B)(ρ_{AB}^{T_B} ⊗ I_{B'C})]` matching
Appendix C (`main.tex:869`). -/
theorem dualChoiContraction_eq_partialTraceA {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq B] [DecidableEq C]
    (ρ R : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    dualChoiContraction ρ R = CStarMatrix.ofMatrix (Matrix.of fun (b, bc) (b', bc') ↦
      ∑ a : A, ∑ a' : A, ∑ bc₁ : B × C, ∑ b₁ : B,
        ((CStarMatrix.ofMatrix.symm R ⊗ₖ (1 : Matrix B B ℂ))
          ((a, bc), b) ((a', bc₁), b₁)) *
        ((CStarMatrix.ofMatrix.symm (partialTransposeRight (partialTraceC A B C ρ)) ⊗ₖ
          (1 : Matrix (B × C) (B × C) ℂ))
          ((a', b₁), bc₁) ((a, b'), bc'))) := by
  ext ⟨b, bc⟩ ⟨b', bc'⟩
  rw [dualChoiContraction_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [Finset.sum_eq_single bc']
  · rw [Finset.sum_eq_single b]
    · simp only [Matrix.kronecker_apply, CStarMatrix.ofMatrix_symm_apply, Matrix.one_apply,
        ↓reduceIte, mul_one, partialTransposeRight_apply]
      rw [mul_comm]
    · intro b₁ _ hb₁; simp [Ne.symm hb₁]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  · intro bc₁ _ hbc₁
    exact Finset.sum_eq_zero fun b₁ _ ↦ by simp [hbc₁]
  · intro hbc'; exact False.elim (hbc' (Finset.mem_univ bc'))

end ChoiOperators

/-! ### 3. Corrected Approximate-VQMC Primal & Dual SDPs and Slater Strong Duality -/

section ApproximateVQMC_SDP

/-- Primal feasibility predicate for the corrected approximate-VQMC SDP (Appendix C):
`0 ≤ S`, `J` is Hermitian, `Tr_{B'C} J = I_B`, and `0 ≤ S - (ρ - Φ(J))`. -/
def ApproxPrimalFeasible {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (S : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ) : Prop :=
  let _ := Classical.decEq B
  0 ≤ S ∧ IsSelfAdjoint J ∧
    CStarMatrix.partialTraceRightLinearMap B (B × C) J = 1 ∧
    0 ≤ S - (ρ - choiRecoveryAction ρ J)

theorem approxPrimalFeasible_def {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ S : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ) :
    ApproxPrimalFeasible ρ S J =
      (let _ := Classical.decEq B
      0 ≤ S ∧ IsSelfAdjoint J ∧
        CStarMatrix.partialTraceRightLinearMap B (B × C) J = 1 ∧
        0 ≤ S - (ρ - choiRecoveryAction ρ J)) := by rfl

theorem approxPrimalFeasible_iff {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq B] (ρ S : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ) :
    ApproxPrimalFeasible ρ S J ↔
      0 ≤ S ∧ IsSelfAdjoint J ∧
        CStarMatrix.partialTraceRightLinearMap B (B × C) J = 1 ∧
        0 ≤ S - (ρ - choiRecoveryAction ρ J) := by
  rw [approxPrimalFeasible_def, Subsingleton.elim (Classical.decEq B) ‹DecidableEq B›]

/-- Optimal value `inf { (Tr S).re | ApproxPrimalFeasible ρ S J }` of the corrected primal SDP. -/
def approxPrimalOpt {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) : ℝ :=
  sInf { r : ℝ | ∃ S J, ApproxPrimalFeasible ρ S J ∧ r = (CStarMatrix.trace S).re }

theorem approxPrimalOpt_def {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    approxPrimalOpt ρ =
      sInf { r : ℝ | ∃ S J, ApproxPrimalFeasible ρ S J ∧ r = (CStarMatrix.trace S).re } := by rfl

/-- Dual feasibility predicate for the corrected approximate-VQMC SDP (Appendix C):
`0 ≤ R ≤ 1`, `P` is Hermitian, and `P ⊗ I_{B'C} + Φ^*(R) = 0`. -/
def ApproxDualFeasible {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ R : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (P : CStarMatrix B B ℂ) : Prop :=
  let _ := Classical.decEq (A × (B × C))
  let _ := Classical.decEq (B × C)
  0 ≤ R ∧ R ≤ 1 ∧ IsSelfAdjoint P ∧
    CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm P ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) +
      dualChoiContraction ρ R = 0

theorem approxDualFeasible_def {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ R : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (P : CStarMatrix B B ℂ) :
    ApproxDualFeasible ρ R P =
      (let _ := Classical.decEq (A × (B × C))
      let _ := Classical.decEq (B × C)
      0 ≤ R ∧ R ≤ 1 ∧ IsSelfAdjoint P ∧
        CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm P ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) +
          dualChoiContraction ρ R = 0) := by rfl

theorem approxDualFeasible_iff {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq (A × (B × C))] [DecidableEq (B × C)]
    (ρ R : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (P : CStarMatrix B B ℂ) :
    ApproxDualFeasible ρ R P ↔
      0 ≤ R ∧ R ≤ 1 ∧ IsSelfAdjoint P ∧
        CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm P ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) +
          dualChoiContraction ρ R = 0 := by
  rw [approxDualFeasible_def,
    Subsingleton.elim (Classical.decEq (A × (B × C))) ‹DecidableEq (A × (B × C))›,
    Subsingleton.elim (Classical.decEq (B × C)) ‹DecidableEq (B × C)›]

/-- Optimal value `sup { (Tr P).re + (Tr(R ρ)).re | ApproxDualFeasible ρ R P }` of the corrected
dual SDP. -/
def approxDualOpt {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ R P, ApproxDualFeasible ρ R P ∧
    r = (CStarMatrix.trace P).re + (CStarMatrix.trace (R * ρ)).re }

theorem approxDualOpt_def {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    approxDualOpt ρ = sSup { r : ℝ | ∃ R P, ApproxDualFeasible ρ R P ∧
      r = (CStarMatrix.trace P).re + (CStarMatrix.trace (R * ρ)).re } := by rfl

private lemma trace_choiRecoveryAction_eq_of_partialTraceRight_eq_one {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq B]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    {J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ}
    (hJ : CStarMatrix.partialTraceRightLinearMap B (B × C) J = 1) :
    CStarMatrix.trace (choiRecoveryAction ρ J) = 1 := by
  let M : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ :=
    (CStarMatrix.choiEquiv (n := B) (A := CStarMatrix (B × C) (B × C) ℂ)).symm
      (CStarMatrix.blockNonUnitalStarAlgEquiv.symm J)
  have hchoi : CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix M) = J := by
    have h1 : CStarMatrix.choiMatrix M = CStarMatrix.blockNonUnitalStarAlgEquiv.symm J :=
      (CStarMatrix.choiEquiv (n := B) (A := CStarMatrix (B × C) (B × C) ℂ)).apply_symm_apply _
    rw [h1]
    exact CStarMatrix.blockNonUnitalStarAlgEquiv.apply_symm_apply J
  have htp : QuantumInformation.IsTracePreserving M := by
    rw [QuantumInformation.isTracePreserving_iff_choiMatrix, hchoi]
    exact hJ
  rw [← hchoi, choiRecoveryAction_eq_idTensorLinearMap]
  rw [isTracePreserving_idTensorLinearMap htp (partialTraceC A B C ρ), trace_partialTraceC,
    hρ.trace_eq_one]

private lemma cstarMatrix_le_one_iff {n : Type*} [Fintype n] [DecidableEq n]
    (R : CStarMatrix n n ℂ) :
    R ≤ 1 ↔ (1 - CStarMatrix.ofMatrix.symm R).PosSemidef := by
  rw [← sub_nonneg, CStarMatrix.nonneg_iff_posSemidef]
  have hsub : CStarMatrix.ofMatrix.symm ((1 : CStarMatrix n n ℂ) - R) =
      1 - CStarMatrix.ofMatrix.symm R := rfl
  rw [hsub]

private lemma isSelfAdjoint_densityMatrix {n : Type*} [Fintype n] {ρ : CStarMatrix n n ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) : IsSelfAdjoint ρ :=
  (CStarMatrix.isSelfAdjoint_iff_isHermitian ρ).mpr
    (CStarMatrix.nonneg_iff_posSemidef.mp hρ.nonneg).isHermitian

private lemma trace_kronecker_one_mul_cstar {B D : Type*} [Fintype B] [Fintype D] [DecidableEq D]
    (P : CStarMatrix B B ℂ) (J : CStarMatrix (B × D) (B × D) ℂ) :
    CStarMatrix.trace
        (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm P ⊗ₖ (1 : Matrix D D ℂ)) * J) =
      CStarMatrix.trace (P * CStarMatrix.partialTraceRightLinearMap B D J) := by
  simp only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
    CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply, Fintype.sum_prod_type,
    CStarMatrix.ofMatrix_apply, Matrix.kronecker_apply, Matrix.one_apply,
    CStarMatrix.partialTraceRightLinearMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hlhs : ∑ d : D, ∑ b' : B, ∑ d' : D,
      P b b' * (if d = d' then (1 : ℂ) else 0) * J (b', d') (b, d) =
      ∑ d : D, ∑ b' : B, P b b' * J (b', d) (b, d) := by
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [Finset.sum_eq_single d]
    · simp
    · intro d' _ hd'; simp [Ne.symm hd']
    · intro h; exact (h (Finset.mem_univ d)).elim
  rw [hlhs, Finset.sum_comm]

private lemma trace_idTensor_sub_eq_zero {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    {M : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ}
    (hM : QuantumInformation.IsTracePreserving M) :
    (CStarMatrix.ofMatrix.symm (idTensorLinearMap A M (partialTraceC A B C ρ) - ρ)).trace =
      0 := by
  have h1 := isTracePreserving_idTensorLinearMap hM (partialTraceC A B C ρ)
  rw [trace_partialTraceC, hρ.trace_eq_one] at h1
  change CStarMatrix.trace (idTensorLinearMap A M (partialTraceC A B C ρ) - ρ) = 0
  rw [CStarMatrix.trace_sub, h1, hρ.trace_eq_one, sub_self]

/-- Helper: any primal feasible `(S, J)` induces an HPTP map `M` with
`‖(id_A ⊗ M)(ρ_{AB}) - ρ‖₁ / 2 ≤ (Tr S).re`. -/
private lemma approxVQMCDist_div_two_le_of_primalFeasible {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    {S : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ}
    {J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ}
    (hfeas : ApproxPrimalFeasible ρ S J) :
    approxVQMCDist ρ / 2 ≤ (CStarMatrix.trace S).re := by
  classical
  obtain ⟨hS, hJ, hpt, hSA⟩ := (approxPrimalFeasible_iff ρ S J).mp hfeas
  let M : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ :=
    (CStarMatrix.choiEquiv (n := B) (A := CStarMatrix (B × C) (B × C) ℂ)).symm
      (CStarMatrix.blockNonUnitalStarAlgEquiv.symm J)
  have hchoi : CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix M) = J := by
    have h1 : CStarMatrix.choiMatrix M = CStarMatrix.blockNonUnitalStarAlgEquiv.symm J :=
      (CStarMatrix.choiEquiv (n := B) (A := CStarMatrix (B × C) (B × C) ℂ)).apply_symm_apply _
    rw [h1]
    exact CStarMatrix.blockNonUnitalStarAlgEquiv.apply_symm_apply J
  have hM : QuantumInformation.IsHPTP M := by
    rw [QuantumInformation.isHPTP_iff_choiMatrix, hchoi]
    exact ⟨hJ, hpt⟩
  let Δ : Matrix (A × (B × C)) (A × (B × C)) ℂ :=
    CStarMatrix.ofMatrix.symm (idTensorLinearMap A M (partialTraceC A B C ρ) - ρ)
  have hΔ_tr : Δ.trace = 0 := trace_idTensor_sub_eq_zero hρ hM.isTracePreserving
  have hSA' : (CStarMatrix.ofMatrix.symm S - (-Δ)).PosSemidef := by
    have heq : CStarMatrix.ofMatrix.symm S - (-Δ) =
        CStarMatrix.ofMatrix.symm (S - (ρ - choiRecoveryAction ρ J)) := by
      rw [← hchoi, choiRecoveryAction_eq_idTensorLinearMap]
      ext p q; simp [Δ]
    rw [heq]
    exact CStarMatrix.nonneg_iff_posSemidef.mp hSA
  have hhalf : (-Δ).traceNorm / 2 ≤ (CStarMatrix.trace S).re := by
    have h := Matrix.half_traceNorm_add_re_trace_le_of_posSemidef
      (CStarMatrix.nonneg_iff_posSemidef.mp hS) hSA'
    have hnegtr : (-Δ).trace = 0 := by rw [Matrix.trace_neg, hΔ_tr, neg_zero]
    rw [hnegtr, map_zero, add_zero] at h
    exact h
  rw [Matrix.traceNorm_neg] at hhalf
  have hdist : approxVQMCDist ρ ≤ Δ.traceNorm := approxVQMCDist_le_traceNorm ρ hM
  linarith

/-- Helper: for any HPTP map `M`, there exist primal feasible `(S, J)` with
`(Tr S).re = ‖(id_A ⊗ M)(ρ_{AB}) - ρ‖₁ / 2`. -/
private lemma exists_primalFeasible_of_isHPTP {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    {M : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ}
    (hM : QuantumInformation.IsHPTP M) :
    ∃ S J, ApproxPrimalFeasible ρ S J ∧
      (CStarMatrix.trace S).re =
        (CStarMatrix.ofMatrix.symm (idTensorLinearMap A M (partialTraceC A B C ρ) - ρ)).traceNorm /
          2 := by
  classical
  have hρ_sa : IsSelfAdjoint ρ := isSelfAdjoint_densityMatrix hρ
  let J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ :=
    CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix M)
  obtain ⟨hJ_sa, hJ_pt⟩ := (QuantumInformation.isHPTP_iff_choiMatrix M).mp hM
  let Δ : Matrix (A × (B × C)) (A × (B × C)) ℂ :=
    CStarMatrix.ofMatrix.symm (idTensorLinearMap A M (partialTraceC A B C ρ) - ρ)
  have hΔ_herm : Δ.IsHermitian := by
    rw [← CStarMatrix.isSelfAdjoint_iff_isHermitian]
    exact ((isHermitianPreserving_idTensorLinearMap A hM.isHermitianPreserving).map_isSelfAdjoint
      (by rw [isSelfAdjoint_iff, CStarMatrix.star_eq_conjTranspose, partialTraceC_conjTranspose,
        ← CStarMatrix.star_eq_conjTranspose, hρ_sa.star_eq])).sub hρ_sa
  have hΔ_tr : Δ.trace = 0 := trace_idTensor_sub_eq_zero hρ hM.isTracePreserving
  obtain ⟨Smat, hS_psd, hSA_psd, hStr⟩ :=
    hΔ_herm.neg.exists_posSemidef_sub_posSemidef_trace_eq
  rw [Matrix.trace_neg, hΔ_tr, neg_zero, map_zero, add_zero, Matrix.traceNorm_neg] at hStr
  let S : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ := CStarMatrix.ofMatrix Smat
  refine ⟨S, J, (approxPrimalFeasible_iff ρ S J).mpr ⟨?_, hJ_sa, hJ_pt, ?_⟩, ?_⟩
  · rwa [CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply]
  · rw [CStarMatrix.nonneg_iff_posSemidef]
    have heq : CStarMatrix.ofMatrix.symm (S - (ρ - choiRecoveryAction ρ J)) = Smat - (-Δ) := by
      rw [choiRecoveryAction_eq_idTensorLinearMap]
      ext p q; simp [S, Δ]
    rw [heq]
    exact hSA_psd
  · exact hStr

/-- For every density matrix `ρ`, `approxPrimalOpt ρ = approxVQMCDist ρ / 2`. -/
theorem approxPrimalOpt_eq_half_approxVQMCDist {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    approxPrimalOpt ρ = approxVQMCDist ρ / 2 := by
  classical
  obtain ⟨_, hmem₀⟩ := approxVQMCDistSet_nonempty hρ
  rw [mem_approxVQMCDistSet_iff] at hmem₀
  obtain ⟨M₀, hM₀, _⟩ := hmem₀
  obtain ⟨S₀, J₀, hfeas₀, _⟩ := exists_primalFeasible_of_isHPTP hρ hM₀
  have hP_ne : ({ r : ℝ | ∃ S J, ApproxPrimalFeasible ρ S J ∧
      r = (CStarMatrix.trace S).re }).Nonempty :=
    ⟨(CStarMatrix.trace S₀).re, S₀, J₀, hfeas₀, rfl⟩
  have hP_bdd : BddBelow { r : ℝ | ∃ S J, ApproxPrimalFeasible ρ S J ∧
      r = (CStarMatrix.trace S).re } :=
    ⟨approxVQMCDist ρ / 2, by
      rintro _ ⟨S, J, hfeas, rfl⟩; exact approxVQMCDist_div_two_le_of_primalFeasible hρ hfeas⟩
  refine le_antisymm ?_ ?_
  · rw [approxVQMCDist_def, div_eq_mul_inv]
    have hmul : approxPrimalOpt ρ * 2 ≤ sInf (approxVQMCDistSet ρ) := by
      refine le_csInf (approxVQMCDistSet_nonempty hρ) ?_
      intro d hd
      rw [mem_approxVQMCDistSet_iff] at hd
      obtain ⟨M, hM, rfl⟩ := hd
      obtain ⟨S, J, hfeas, htr⟩ := exists_primalFeasible_of_isHPTP hρ hM
      have hle : approxPrimalOpt ρ ≤ (CStarMatrix.trace S).re :=
        csInf_le hP_bdd ⟨S, J, hfeas, rfl⟩
      linarith
    linarith
  · rw [approxPrimalOpt_def]
    refine le_csInf hP_ne ?_
    rintro _ ⟨S, J, hfeas, rfl⟩
    exact approxVQMCDist_div_two_le_of_primalFeasible hρ hfeas

/-- **Weak Duality** for the corrected approximate-VQMC SDP (Appendix C):
every dual feasible `(R, P)` satisfies `(Tr P).re + (Tr(R ρ)).re ≤ (Tr S).re` for every
primal feasible `(S, J)`. -/
theorem approxDual_weak_duality {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ S R : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ}
    {J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ} {P : CStarMatrix B B ℂ}
    (hp : ApproxPrimalFeasible ρ S J) (hd : ApproxDualFeasible ρ R P) :
    (CStarMatrix.trace P).re + (CStarMatrix.trace (R * ρ)).re ≤ (CStarMatrix.trace S).re := by
  classical
  obtain ⟨hS, _, hpt, hSA⟩ := (approxPrimalFeasible_iff ρ S J).mp hp
  obtain ⟨hR, hR1, _, hPeq⟩ := (approxDualFeasible_iff ρ R P).mp hd
  have h1 : 0 ≤ Matrix.hermTraceInner (CStarMatrix.ofMatrix.symm (1 - R))
      (CStarMatrix.ofMatrix.symm S) :=
    (CStarMatrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hR1)).hermTraceInner_nonneg
      (CStarMatrix.nonneg_iff_posSemidef.mp hS)
  have h2 : 0 ≤ Matrix.hermTraceInner (CStarMatrix.ofMatrix.symm R)
      (CStarMatrix.ofMatrix.symm (S - (ρ - choiRecoveryAction ρ J))) :=
    (CStarMatrix.nonneg_iff_posSemidef.mp hR).hermTraceInner_nonneg
      (CStarMatrix.nonneg_iff_posSemidef.mp hSA)
  have hP_tr : (CStarMatrix.trace P).re =
      -Matrix.hermTraceInner (CStarMatrix.ofMatrix.symm (dualChoiContraction ρ R))
        (CStarMatrix.ofMatrix.symm J) := by
    have hmul0 := congrArg (fun Z ↦ (CStarMatrix.trace (Z * J)).re) hPeq
    have hZ : CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm P ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) * J +
        dualChoiContraction ρ R * J = 0 := by
      simpa [add_mul] using congrArg (· * J) hPeq
    have htr := congrArg (fun X ↦ (CStarMatrix.trace X).re) hZ
    rw [CStarMatrix.trace_add, CStarMatrix.trace_zero, Complex.add_re, Complex.zero_re,
      trace_kronecker_one_mul_cstar, hpt, mul_one] at htr
    have hinner : (CStarMatrix.trace (dualChoiContraction ρ R * J)).re =
        Matrix.hermTraceInner (CStarMatrix.ofMatrix.symm (dualChoiContraction ρ R))
          (CStarMatrix.ofMatrix.symm J) := by
      rw [Matrix.hermTraceInner_def, CStarMatrix.trace_def, CStarMatrix.ofMatrix_symm_mul]
    linarith
  have hadj := hermTraceInner_choiRecoveryAction ρ R J
  have hsum : Matrix.hermTraceInner (CStarMatrix.ofMatrix.symm (1 - R))
        (CStarMatrix.ofMatrix.symm S) +
      Matrix.hermTraceInner (CStarMatrix.ofMatrix.symm R)
        (CStarMatrix.ofMatrix.symm (S - (ρ - choiRecoveryAction ρ J))) =
      (CStarMatrix.trace S).re - ((CStarMatrix.trace P).re + (CStarMatrix.trace (R * ρ)).re) := by
    have h1' : Matrix.hermTraceInner (CStarMatrix.ofMatrix.symm (1 - R))
        (CStarMatrix.ofMatrix.symm S) =
        (CStarMatrix.trace S).re -
          Matrix.hermTraceInner (CStarMatrix.ofMatrix.symm R) (CStarMatrix.ofMatrix.symm S) := by
      have hs : CStarMatrix.ofMatrix.symm (1 - R) =
          1 - CStarMatrix.ofMatrix.symm R := rfl
      rw [hs, Matrix.hermTraceInner_sub_left, Matrix.hermTraceInner_def, Matrix.one_mul]
      rfl
    have h2' : Matrix.hermTraceInner (CStarMatrix.ofMatrix.symm R)
        (CStarMatrix.ofMatrix.symm (S - (ρ - choiRecoveryAction ρ J))) =
        Matrix.hermTraceInner (CStarMatrix.ofMatrix.symm R) (CStarMatrix.ofMatrix.symm S) -
          (CStarMatrix.trace (R * ρ)).re +
          Matrix.hermTraceInner (CStarMatrix.ofMatrix.symm R)
            (CStarMatrix.ofMatrix.symm (choiRecoveryAction ρ J)) := by
      have hsplit : CStarMatrix.ofMatrix.symm (S - (ρ - choiRecoveryAction ρ J)) =
          CStarMatrix.ofMatrix.symm S - CStarMatrix.ofMatrix.symm ρ +
            CStarMatrix.ofMatrix.symm (choiRecoveryAction ρ J) := by
        ext p q; simp; ring
      rw [hsplit, Matrix.hermTraceInner_add_right, Matrix.hermTraceInner_sub_right]
      have hRρ : Matrix.hermTraceInner (CStarMatrix.ofMatrix.symm R)
          (CStarMatrix.ofMatrix.symm ρ) = (CStarMatrix.trace (R * ρ)).re := by
        rw [Matrix.hermTraceInner_def, CStarMatrix.trace_def, CStarMatrix.ofMatrix_symm_mul]
      rw [hRρ]
    linarith
  linarith

private lemma hermFrobenius_isHermitian_fromMatrix {n : Type*}
    {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    IsSelfAdjoint (CStarMatrix.ofMatrix X) :=
  (CStarMatrix.isSelfAdjoint_iff_isHermitian (CStarMatrix.ofMatrix X)).mpr hX

private lemma isHermitian_partialTraceRight {m n : Type*} [Fintype n]
    {X : Matrix (m × n) (m × n) ℂ} (hX : X.IsHermitian) :
    X.partialTraceRight.IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, Matrix.partialTraceRight_apply,
    Matrix.partialTraceRight_apply, star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hs := congrFun (congrFun hX.eq (i, k)) (j, k)
  simpa [Matrix.conjTranspose_apply] using hs

private lemma isHermitian_kronecker_one {m n : Type*} [DecidableEq n]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    (A ⊗ₖ (1 : Matrix n n ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hA.eq, Matrix.conjTranspose_one]

private lemma hermTraceInner_partialTraceRight_kronecker_one {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m m ℂ)
    (B : Matrix (m × n) (m × n) ℂ) :
    Matrix.hermTraceInner A B.partialTraceRight =
      Matrix.hermTraceInner (A ⊗ₖ (1 : Matrix n n ℂ)) B := by
  have h := trace_kronecker_one_mul_cstar (CStarMatrix.ofMatrix A) (CStarMatrix.ofMatrix B)
  have hL : CStarMatrix.partialTraceRightLinearMap m n (CStarMatrix.ofMatrix B) =
      CStarMatrix.ofMatrix B.partialTraceRight := by
    ext i j; simp [CStarMatrix.partialTraceRightLinearMap_apply, Matrix.partialTraceRight_apply]
  rw [hL] at h
  have hre := congrArg Complex.re h
  simpa [Matrix.hermTraceInner_def, CStarMatrix.trace_def, CStarMatrix.ofMatrix_symm_mul] using
    hre.symm

section FrobeniusBound
open scoped Matrix.Norms.Frobenius

private lemma hermitian_add_posDef_of_frobenius {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    (H + ((‖H‖ + 1 : ℝ) • (1 : Matrix n n ℂ))).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (hH.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))) fun x hx ↦ ?_
  have hcomm : star x ⬝ᵥ H.mulVec x = star (star x ⬝ᵥ H.mulVec x) :=
    (hH.star_dotProduct_mulVec_comm x x).symm
  have him : (star x ⬝ᵥ H.mulVec x).im = 0 :=
    (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr hcomm.symm
  have h1 : (star x ⬝ᵥ ((‖H‖ + 1 : ℝ) • (1 : Matrix n n ℂ)).mulVec x) =
      (((‖H‖ + 1 : ℝ) * ∑ i : n, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    have hsm : ((‖H‖ + 1 : ℝ) • (1 : Matrix n n ℂ)).mulVec x =
        ((‖H‖ + 1 : ℝ) : ℂ) • x := by
      ext i; simp [Matrix.smul_mulVec]
    have hdot : star x ⬝ᵥ x = ((∑ i : n, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [hsm, dotProduct_smul, smul_eq_mul, hdot, ← Complex.ofReal_mul]
  have hxnorm : 0 < ∑ i : n, ‖x i‖ ^ 2 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i : n, x i ≠ 0 := by
      by_contra! h0; exact hx (funext h0)
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
  have hbound : |(star x ⬝ᵥ H.mulVec x).re| ≤ ‖H‖ * ∑ i : n, ‖x i‖ ^ 2 := by
    have hle1 : |(star x ⬝ᵥ H.mulVec x).re| ≤ ‖star x ⬝ᵥ H.mulVec x‖ :=
      Complex.abs_re_le_norm _
    have hcs1 : ‖star x ⬝ᵥ H.mulVec x‖ ≤
        (∑ i : n, ‖x i‖ ^ 2) ^ (1 / 2 : ℝ) * (∑ i : n, ‖(H.mulVec x) i‖ ^ 2) ^ (1 / 2 : ℝ) := by
      calc ‖star x ⬝ᵥ H.mulVec x‖
          = ‖∑ i : n, star (x i) * H.mulVec x i‖ := rfl
        _ ≤ ∑ i : n, ‖star (x i) * H.mulVec x i‖ := norm_sum_le _ _
        _ = ∑ i : n, ‖x i‖ * ‖H.mulVec x i‖ := by simp
        _ ≤ ((∑ i : n, ‖x i‖ ^ 2) * (∑ i : n, ‖H.mulVec x i‖ ^ 2)) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
        _ = _ := Real.mul_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hcs2 : ∑ i : n, ‖H.mulVec x i‖ ^ 2 ≤ ‖H‖ ^ 2 * ∑ i : n, ‖x i‖ ^ 2 := by
      have hterm (i : n) : ‖H.mulVec x i‖ ^ 2 ≤
          (∑ j : n, ‖H i j‖ ^ 2) * ∑ j : n, ‖x j‖ ^ 2 := by
        calc ‖H.mulVec x i‖ ^ 2
            = ‖∑ j : n, H i j * x j‖ ^ 2 := rfl
          _ ≤ (∑ j : n, ‖H i j‖ * ‖x j‖) ^ 2 := by
            gcongr
            calc ‖∑ j : n, H i j * x j‖ ≤ ∑ j : n, ‖H i j * x j‖ := norm_sum_le _ _
              _ = ∑ j : n, ‖H i j‖ * ‖x j‖ := by simp
          _ ≤ (∑ j : n, ‖H i j‖ ^ 2) * ∑ j : n, ‖x j‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      calc ∑ i : n, ‖H.mulVec x i‖ ^ 2
          ≤ ∑ i : n, (∑ j : n, ‖H i j‖ ^ 2) * ∑ j : n, ‖x j‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i : n, ∑ j : n, ‖H i j‖ ^ 2) * ∑ j : n, ‖x j‖ ^ 2 :=
            (Finset.sum_mul _ _ _).symm
        _ = ‖H‖ ^ 2 * ∑ j : n, ‖x j‖ ^ 2 := by
          simp_rw [Matrix.frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow]
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hcs3 : (∑ i : n, ‖(H.mulVec x) i‖ ^ 2) ^ (1 / 2 : ℝ) ≤
        ‖H‖ * (∑ i : n, ‖x i‖ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg H),
        ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt hcs2
    have hsq : (∑ i : n, ‖x i‖ ^ 2) ^ (1 / 2 : ℝ) *
        (‖H‖ * (∑ i : n, ‖x i‖ ^ 2) ^ (1 / 2 : ℝ)) = ‖H‖ * ∑ i : n, ‖x i‖ ^ 2 := by
      rw [← mul_assoc, mul_comm _ ‖H‖, mul_assoc, ← Real.sqrt_eq_rpow,
        Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc |(star x ⬝ᵥ H.mulVec x).re| ≤ ‖star x ⬝ᵥ H.mulVec x‖ := hle1
      _ ≤ (∑ i : n, ‖x i‖ ^ 2) ^ (1 / 2 : ℝ) *
          (∑ i : n, ‖(H.mulVec x) i‖ ^ 2) ^ (1 / 2 : ℝ) := hcs1
      _ ≤ (∑ i : n, ‖x i‖ ^ 2) ^ (1 / 2 : ℝ) *
          (‖H‖ * (∑ i : n, ‖x i‖ ^ 2) ^ (1 / 2 : ℝ)) := by
        gcongr
      _ = ‖H‖ * ∑ i : n, ‖x i‖ ^ 2 := hsq
  have hre : 0 < (star x ⬝ᵥ (H + ((‖H‖ + 1 : ℝ) • (1 : Matrix n n ℂ))).mulVec x).re := by
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, h1, Complex.ofReal_re]
    linarith [(abs_le.mp hbound).1]
  have him' : (star x ⬝ᵥ (H + ((‖H‖ + 1 : ℝ) • (1 : Matrix n n ℂ))).mulVec x).im = 0 := by
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_im, him, h1, Complex.ofReal_im, add_zero]
  rw [RCLike.pos_iff]
  exact ⟨hre, him'⟩

end FrobeniusBound

private lemma dualChoiContraction_one_eq {A B C : Type*} [Fintype A] [Fintype C]
    [DecidableEq A] [DecidableEq (B × C)] (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    dualChoiContraction ρ 1 = CStarMatrix.ofMatrix
      ((CStarMatrix.ofMatrix.symm (partialTraceAOfAB A B (partialTraceC A B C ρ)))ᵀ ⊗ₖ
        (1 : Matrix (B × C) (B × C) ℂ)) := by
  classical
  ext ⟨b, bc⟩ ⟨b', bc'⟩
  rw [dualChoiContraction_apply, CStarMatrix.ofMatrix_apply, Matrix.kronecker_apply,
    Matrix.transpose_apply, CStarMatrix.ofMatrix_symm_apply, partialTraceAOfAB_apply,
    Matrix.one_apply]
  by_cases hbc : bc = bc'
  · subst hbc
    simp only [↓reduceIte, mul_one]
    have hterm (a : A) :
        ∑ a' : A, partialTraceC A B C ρ (a', b') (a, b) *
            (1 : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (a, bc) (a', bc) =
          partialTraceC A B C ρ (a, b') (a, b) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'
        have hne : (a, bc) ≠ (a', bc) := fun h ↦ ha' (congrArg Prod.fst h).symm
        change _ * (if (a, bc) = (a', bc) then (1 : ℂ) else 0) = 0
        simp [hne]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    simp_rw [hterm]
  · simp only [hbc, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun a' _ ↦ ?_
    have hne : (a, bc) ≠ (a', bc') := fun h ↦ hbc (congrArg Prod.snd h)
    change _ * (if (a, bc) = (a', bc') then (1 : ℂ) else 0) = 0
    simp [hne]

/-- Helper establishing conic KKT optimality for the approximate-VQMC SDP pair: produces both a
dual optimal `(R*, P*)` and a primal optimal `(S*, J*)` with matching objective values. -/
private lemma exists_kkt_approxVQMC {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    ∃ (R : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (P : CStarMatrix B B ℂ)
      (S : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
      (J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ),
      ApproxDualFeasible ρ R P ∧ ApproxPrimalFeasible ρ S J ∧
        (CStarMatrix.trace P).re + (CStarMatrix.trace (R * ρ)).re = (CStarMatrix.trace S).re := by
  classical
  have hρ_sa : IsSelfAdjoint ρ := isSelfAdjoint_densityMatrix hρ
  have hρ_herm : (CStarMatrix.ofMatrix.symm ρ).IsHermitian :=
    (CStarMatrix.isSelfAdjoint_iff_isHermitian ρ).mp hρ_sa
  let _ : Nonempty A := ⟨hρ.nonempty.some.1⟩
  let _ : Nonempty B := ⟨hρ.nonempty.some.2.1⟩
  let _ : Nonempty C := ⟨hρ.nonempty.some.2.2⟩
  let NABC := A × (B × C)
  let NBC := B × (B × C)
  let dBC : ℝ := (Fintype.card (B × C) : ℝ)
  have hdBC_pos : 0 < dBC := Nat.cast_pos.mpr Fintype.card_pos
  let E := WithLp 2 (Matrix.HermFrobenius NABC × Matrix.HermFrobenius NABC)
  let F := WithLp 2 (Matrix.HermFrobenius NABC × Matrix.HermFrobenius NBC)
  let K : ProperCone ℝ E := (ProperCone.hermPsdCone NABC).prodLp (ProperCone.hermPsdCone NABC)
  let phiStar (R : Matrix.HermFrobenius NABC) : Matrix.HermFrobenius NBC :=
    Matrix.HermFrobenius.ofIsHermitian
      (CStarMatrix.ofMatrix.symm (dualChoiContraction ρ (CStarMatrix.ofMatrix R.toMatrix)))
      ((CStarMatrix.isSelfAdjoint_iff_isHermitian _).mp
        (isSelfAdjoint_dualChoiContraction hρ_sa
          (hermFrobenius_isHermitian_fromMatrix R.isHermitian_toMatrix)))
  let phi (J : Matrix.HermFrobenius NBC) : Matrix.HermFrobenius NABC :=
    Matrix.HermFrobenius.ofIsHermitian
      (CStarMatrix.ofMatrix.symm (choiRecoveryAction ρ (CStarMatrix.ofMatrix J.toMatrix)))
      ((CStarMatrix.isSelfAdjoint_iff_isHermitian _).mp
        (isSelfAdjoint_choiRecoveryAction hρ_sa
          (hermFrobenius_isHermitian_fromMatrix J.isHermitian_toMatrix)))
  let projBC (Y : Matrix.HermFrobenius NBC) : Matrix.HermFrobenius NBC :=
    Matrix.HermFrobenius.ofIsHermitian
      (Y.toMatrix - dBC⁻¹ • (Y.toMatrix.partialTraceRight ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)))
      (Y.isHermitian_toMatrix.sub
        ((isHermitian_kronecker_one (isHermitian_partialTraceRight Y.isHermitian_toMatrix)).smul
          (IsSelfAdjoint.all _)))
  let phiStarCLM : Matrix.HermFrobenius NABC →L[ℝ] Matrix.HermFrobenius NBC :=
    LinearMap.toContinuousLinearMap
      { toFun := phiStar
        map_add' R₁ R₂ := by
          apply Matrix.HermFrobenius.toMatrix_injective
          have hadd : CStarMatrix.ofMatrix (R₁.toMatrix + R₂.toMatrix) =
              CStarMatrix.ofMatrix R₁.toMatrix + CStarMatrix.ofMatrix R₂.toMatrix := rfl
          change CStarMatrix.ofMatrix.symm (dualChoiContraction ρ
            (CStarMatrix.ofMatrix (R₁.toMatrix + R₂.toMatrix))) = _
          rw [hadd, map_add]
          rfl
        map_smul' r R := by
          apply Matrix.HermFrobenius.toMatrix_injective
          have hsm : CStarMatrix.ofMatrix (r • R.toMatrix) =
              (r : ℂ) • CStarMatrix.ofMatrix R.toMatrix := by
            ext i j; simp [Complex.real_smul]
          simp only [RingHom.id_apply]
          have h1 : (r • phiStar R).toMatrix = r • CStarMatrix.ofMatrix.symm
              (dualChoiContraction ρ (CStarMatrix.ofMatrix R.toMatrix)) := rfl
          rw [h1]
          change CStarMatrix.ofMatrix.symm (dualChoiContraction ρ
            (CStarMatrix.ofMatrix (r • R.toMatrix))) = _
          rw [hsm, map_smul]
          ext i j
          rw [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.smul_apply, smul_eq_mul,
            Matrix.smul_apply, CStarMatrix.ofMatrix_symm_apply, Complex.real_smul] }
  let phiCLM : Matrix.HermFrobenius NBC →L[ℝ] Matrix.HermFrobenius NABC :=
    LinearMap.toContinuousLinearMap
      { toFun := phi
        map_add' J₁ J₂ := by
          apply Matrix.HermFrobenius.toMatrix_injective
          have hadd : CStarMatrix.ofMatrix (J₁.toMatrix + J₂.toMatrix) =
              CStarMatrix.ofMatrix J₁.toMatrix + CStarMatrix.ofMatrix J₂.toMatrix := rfl
          change CStarMatrix.ofMatrix.symm (choiRecoveryAction ρ
            (CStarMatrix.ofMatrix (J₁.toMatrix + J₂.toMatrix))) = _
          rw [hadd, map_add]
          rfl
        map_smul' r J := by
          apply Matrix.HermFrobenius.toMatrix_injective
          have hsm : CStarMatrix.ofMatrix (r • J.toMatrix) =
              (r : ℂ) • CStarMatrix.ofMatrix J.toMatrix := by
            ext i j; simp [Complex.real_smul]
          simp only [RingHom.id_apply]
          have h1 : (r • phi J).toMatrix = r • CStarMatrix.ofMatrix.symm
              (choiRecoveryAction ρ (CStarMatrix.ofMatrix J.toMatrix)) := rfl
          rw [h1]
          change CStarMatrix.ofMatrix.symm (choiRecoveryAction ρ
            (CStarMatrix.ofMatrix (r • J.toMatrix))) = _
          rw [hsm, map_smul]
          ext i j
          rw [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.smul_apply, smul_eq_mul,
            Matrix.smul_apply, CStarMatrix.ofMatrix_symm_apply, Complex.real_smul] }
  let projBCCLM : Matrix.HermFrobenius NBC →L[ℝ] Matrix.HermFrobenius NBC :=
    LinearMap.toContinuousLinearMap
      { toFun := projBC
        map_add' Y₁ Y₂ := by
          apply Matrix.HermFrobenius.toMatrix_injective
          ext ⟨b, bc⟩ ⟨b', bc'⟩
          simp only [projBC, Matrix.HermFrobenius.toMatrix_ofIsHermitian, map_add,
            Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
            Matrix.kronecker_apply, Matrix.partialTraceRight_apply, Finset.sum_add_distrib]
          ring
        map_smul' r Y := by
          apply Matrix.HermFrobenius.toMatrix_injective
          ext ⟨b, bc⟩ ⟨b', bc'⟩
          simp only [projBC, Matrix.HermFrobenius.toMatrix_ofIsHermitian, map_smul,
            Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
            Matrix.kronecker_apply, Matrix.partialTraceRight_apply, RingHom.id_apply,
            ← Finset.mul_sum]
          ring }
  have hadj_phiStar : phiStarCLM.adjoint = phiCLM := by
    apply ContinuousLinearMap.ext; intro J
    apply ext_inner_left ℝ; intro R
    rw [ContinuousLinearMap.adjoint_inner_right, Matrix.HermFrobenius.inner_eq_re_trace_mul,
      Matrix.HermFrobenius.inner_eq_re_trace_mul]
    exact (hermTraceInner_choiRecoveryAction ρ (CStarMatrix.ofMatrix R.toMatrix)
      (CStarMatrix.ofMatrix J.toMatrix)).symm
  have hadj_projBC : projBCCLM.adjoint = projBCCLM := by
    apply ContinuousLinearMap.ext; intro Z
    apply ext_inner_left ℝ; intro Y
    rw [ContinuousLinearMap.adjoint_inner_right, Matrix.HermFrobenius.inner_eq_re_trace_mul,
      Matrix.HermFrobenius.inner_eq_re_trace_mul]
    simp only [projBCCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, projBC, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
      ← Matrix.hermTraceInner_def, Matrix.hermTraceInner_sub_right,
      Matrix.hermTraceInner_sub_left, Matrix.hermTraceInner_smul_right,
      Matrix.hermTraceInner_smul_left]
    congr 1
    congr 1
    rw [Matrix.hermTraceInner_comm Y.toMatrix _,
      ← hermTraceInner_partialTraceRight_kronecker_one Z.toMatrix.partialTraceRight Y.toMatrix,
      Matrix.hermTraceInner_comm Z.toMatrix.partialTraceRight Y.toMatrix.partialTraceRight,
      hermTraceInner_partialTraceRight_kronecker_one]
  let Aop : E →L[ℝ] F :=
    LinearMap.toContinuousLinearMap
      { toFun X := WithLp.toLp 2
          (X.ofLp.1 + X.ofLp.2, projBCCLM (phiStarCLM X.ofLp.1))
        map_add' X₁ X₂ := by
          apply (WithLp.equiv 2 (Matrix.HermFrobenius NABC × Matrix.HermFrobenius NBC)).injective
          apply Prod.ext
          · change (X₁ + X₂).ofLp.1 + (X₁ + X₂).ofLp.2 =
              (X₁.ofLp.1 + X₁.ofLp.2) + (X₂.ofLp.1 + X₂.ofLp.2)
            rw [WithLp.ofLp_add]; simp [add_add_add_comm]
          · change projBCCLM (phiStarCLM (X₁ + X₂).ofLp.1) =
              projBCCLM (phiStarCLM X₁.ofLp.1) + projBCCLM (phiStarCLM X₂.ofLp.1)
            rw [WithLp.ofLp_add]; simp [map_add]
        map_smul' r X := by
          apply (WithLp.equiv 2 (Matrix.HermFrobenius NABC × Matrix.HermFrobenius NBC)).injective
          apply Prod.ext
          · change (r • X).ofLp.1 + (r • X).ofLp.2 = r • (X.ofLp.1 + X.ofLp.2)
            rw [WithLp.ofLp_smul]; simp [smul_add]
          · change projBCCLM (phiStarCLM (r • X).ofLp.1) = r • projBCCLM (phiStarCLM X.ofLp.1)
            rw [WithLp.ofLp_smul]; simp [map_smul] }
  have hAop_adj (y : F) :
      Aop.adjoint y = WithLp.toLp 2
        (y.ofLp.1 + phiCLM (projBCCLM y.ofLp.2), y.ofLp.1) := by
    apply ext_inner_left ℝ; intro X
    rw [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply,
      WithLp.prod_inner_apply]
    change inner ℝ (X.ofLp.1 + X.ofLp.2) y.ofLp.1 +
        inner ℝ (projBCCLM (phiStarCLM X.ofLp.1)) y.ofLp.2 =
      inner ℝ X.ofLp.1 (y.ofLp.1 + phiCLM (projBCCLM y.ofLp.2)) + inner ℝ X.ofLp.2 y.ofLp.1
    rw [inner_add_left, inner_add_right,
      ← ContinuousLinearMap.adjoint_inner_right projBCCLM, hadj_projBC,
      ← ContinuousLinearMap.adjoint_inner_right phiStarCLM, hadj_phiStar]
    ring
  let I_NABC : Matrix.HermFrobenius NABC :=
    Matrix.HermFrobenius.ofIsHermitian (1 : Matrix NABC NABC ℂ) Matrix.isHermitian_one
  let bVec : F := WithLp.toLp 2 (I_NABC, 0)
  let c₁Mat : Matrix NABC NABC ℂ :=
    -(CStarMatrix.ofMatrix.symm ρ) +
      dBC⁻¹ • CStarMatrix.ofMatrix.symm (choiRecoveryAction ρ 1)
  have hc₁_herm : c₁Mat.IsHermitian := by
    refine hρ_herm.neg.add ?_
    refine ((CStarMatrix.isSelfAdjoint_iff_isHermitian _).mp
      (isSelfAdjoint_choiRecoveryAction hρ_sa (IsSelfAdjoint.one _))).smul ?_
    exact IsSelfAdjoint.all _
  let c₁ : Matrix.HermFrobenius NABC := Matrix.HermFrobenius.ofIsHermitian c₁Mat hc₁_herm
  let cVec : E := WithLp.toLp 2 (c₁, 0)
  let X₀ : E := WithLp.toLp 2 ((1 / 2 : ℝ) • I_NABC, (1 / 2 : ℝ) • I_NABC)
  have hX₀_int : X₀ ∈ interior (K : Set E) := by
    rw [ProperCone.mem_interior_prodLp_iff]
    refine ⟨?_, ?_⟩ <;>
      · rw [ProperCone.mem_interior_hermPsdCone_iff]
        change ((1 / 2 : ℝ) • (1 : Matrix NABC NABC ℂ)).PosDef
        exact Matrix.PosDef.one.smul (by norm_num)
  have hX₀_eq : Aop X₀ = bVec := by
    apply (WithLp.equiv 2 (Matrix.HermFrobenius NABC × Matrix.HermFrobenius NBC)).injective
    apply Prod.ext
    · apply Matrix.HermFrobenius.toMatrix_injective
      have h12 : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
      change ((1 / 2 : ℝ) • I_NABC + (1 / 2 : ℝ) • I_NABC).toMatrix = I_NABC.toMatrix
      rw [← add_smul, h12, one_smul]
    · apply Matrix.HermFrobenius.toMatrix_injective
      change (projBC (phiStar ((1 / 2 : ℝ) • I_NABC))).toMatrix = 0
      have hmat : (phiStar ((1 / 2 : ℝ) • I_NABC)).toMatrix =
          (1 / 2 : ℝ) • ((CStarMatrix.ofMatrix.symm
            (partialTraceAOfAB A B (partialTraceC A B C ρ)))ᵀ ⊗ₖ
            (1 : Matrix (B × C) (B × C) ℂ)) := by
        have h1 := dualChoiContraction_one_eq ρ
        have h2 : CStarMatrix.ofMatrix.symm (dualChoiContraction ρ 1) =
            (CStarMatrix.ofMatrix.symm
              (partialTraceAOfAB A B (partialTraceC A B C ρ)))ᵀ ⊗ₖ
              (1 : Matrix (B × C) (B × C) ℂ) := by
          rw [h1, Equiv.symm_apply_apply]
        change CStarMatrix.ofMatrix.symm (dualChoiContraction ρ
            (CStarMatrix.ofMatrix ((1 / 2 : ℝ) • (1 : Matrix NABC NABC ℂ)))) = _
        have hsm : CStarMatrix.ofMatrix ((1 / 2 : ℝ) • (1 : Matrix NABC NABC ℂ)) =
            ((1 / 2 : ℝ) : ℂ) • (1 : CStarMatrix NABC NABC ℂ) := by
          ext i j; simp [CStarMatrix.one_apply, Matrix.one_apply, Complex.real_smul]
        rw [hsm, map_smul]
        ext i j; simp [Complex.real_smul, ← h2]
      ext p q
      simp only [projBC, Matrix.HermFrobenius.toMatrix_ofIsHermitian, hmat,
        Matrix.partialTraceRight_smul, Matrix.partialTraceRight_kronecker, Matrix.trace_one,
        Matrix.zero_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, sub_eq_zero]
      have hne : (dBC : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdBC_pos.ne'
      dsimp [dBC] at hne ⊢
      push_cast
      field_simp [hne]
  have hP : K.HasPrimalSlater Aop bVec := ⟨X₀, hX₀_int, hX₀_eq⟩
  let t₀ : ℝ := open scoped Matrix.Norms.Frobenius in ‖c₁Mat‖ + 1
  have ht₀_pos : 0 < t₀ :=
    open scoped Matrix.Norms.Frobenius in add_pos_of_nonneg_of_pos (norm_nonneg c₁Mat) one_pos
  let y₀ : F := WithLp.toLp 2 ((-t₀) • I_NABC, 0)
  have hD : K.HasDualSlater Aop cVec := by
    refine ⟨y₀, ?_⟩
    rw [(ProperCone.isSelfDual_prodLp_iff.mpr
        ⟨ProperCone.isSelfDual_hermPsdCone NABC,
          ProperCone.isSelfDual_hermPsdCone NABC⟩).innerDual_eq,
      ProperCone.mem_interior_prodLp_iff, ProperCone.mem_interior_hermPsdCone_iff,
      ProperCone.mem_interior_hermPsdCone_iff, hAop_adj]
    refine ⟨?_, ?_⟩
    · have hmat : ((cVec - WithLp.toLp 2 (((-t₀) • I_NABC + phiCLM (projBCCLM 0)),
          (-t₀) • I_NABC)).fst).toMatrix =
          c₁Mat + t₀ • (1 : Matrix NABC NABC ℂ) := by
        have hp : (WithLp.toLp 2 (((-t₀) • I_NABC + phiCLM (projBCCLM 0)),
            (-t₀) • I_NABC) : E).fst = (-t₀) • I_NABC := by
          change (-t₀) • I_NABC + phiCLM (projBCCLM 0) = (-t₀) • I_NABC
          rw [map_zero, map_zero, add_zero]
        change c₁.toMatrix - (WithLp.toLp 2 (((-t₀) • I_NABC + phiCLM (projBCCLM 0)),
          (-t₀) • I_NABC) : E).fst.toMatrix = _
        rw [hp, map_smul, neg_smul, sub_neg_eq_add]
        rfl
      rw [hmat]
      exact hermitian_add_posDef_of_frobenius c₁Mat hc₁_herm
    · have hmat : ((cVec - WithLp.toLp 2 (((-t₀) • I_NABC + phiCLM (projBCCLM 0)),
          (-t₀) • I_NABC)).snd).toMatrix = t₀ • (1 : Matrix NABC NABC ℂ) := by
        change (0 : Matrix.HermFrobenius NABC).toMatrix - ((-t₀) • I_NABC).toMatrix = _
        rw [map_zero, zero_sub, map_smul, neg_smul, neg_neg]
        rfl
      rw [hmat]
      exact Matrix.PosDef.one.smul ht₀_pos
  obtain ⟨_, _, _, xOpt, yOpt, hxOpt, hyOpt, hcompl⟩ :=
    ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater hP hD
  have hval_eq : inner ℝ cVec xOpt = inner ℝ bVec yOpt :=
    sub_eq_zero.mp ((ProperCone.sub_inner_eq_inner_dualSlack hxOpt.1).trans hcompl)
  let Rstar : CStarMatrix NABC NABC ℂ := CStarMatrix.ofMatrix xOpt.ofLp.1.toMatrix
  let PstarMat : Matrix B B ℂ :=
    -(dBC⁻¹ • (CStarMatrix.ofMatrix.symm (dualChoiContraction ρ Rstar)).partialTraceRight)
  let Pstar : CStarMatrix B B ℂ := CStarMatrix.ofMatrix PstarMat
  let Sstar : CStarMatrix NABC NABC ℂ := CStarMatrix.ofMatrix (-yOpt.ofLp.1.toMatrix)
  let JstarMat : Matrix NBC NBC ℂ :=
    dBC⁻¹ • (1 : Matrix NBC NBC ℂ) - (projBCCLM yOpt.ofLp.2).toMatrix
  let Jstar : CStarMatrix NBC NBC ℂ := CStarMatrix.ofMatrix JstarMat
  have hx_cone : xOpt.ofLp.1.toMatrix.PosSemidef ∧ xOpt.ofLp.2.toMatrix.PosSemidef := by
    have hmem := hxOpt.1.1
    rwa [ProperCone.mem_prodLp_iff, ProperCone.mem_hermPsdCone_iff,
      ProperCone.mem_hermPsdCone_iff] at hmem
  have hx_eq : xOpt.ofLp.1 + xOpt.ofLp.2 = I_NABC ∧
      projBCCLM (phiStarCLM xOpt.ofLp.1) = 0 := by
    have heq := hxOpt.1.2
    exact Prod.ext_iff.mp ((WithLp.equiv 2 _).symm.injective heq)
  have hy_cone : (cVec - Aop.adjoint yOpt).ofLp.1.toMatrix.PosSemidef ∧
      (cVec - Aop.adjoint yOpt).ofLp.2.toMatrix.PosSemidef := by
    have hmem := hyOpt.1
    rw [ProperCone.mem_dualFeasible_iff,
      (ProperCone.isSelfDual_prodLp_iff.mpr
        ⟨ProperCone.isSelfDual_hermPsdCone NABC,
          ProperCone.isSelfDual_hermPsdCone NABC⟩).innerDual_eq,
      ProperCone.mem_prodLp_iff, ProperCone.mem_hermPsdCone_iff,
      ProperCone.mem_hermPsdCone_iff] at hmem
    exact hmem
  have hR_nonneg : 0 ≤ Rstar := by
    rw [CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply]
    exact hx_cone.1
  have hR_le_one : Rstar ≤ 1 := by
    rw [cstarMatrix_le_one_iff]
    have h1 : 1 - CStarMatrix.ofMatrix.symm Rstar = xOpt.ofLp.2.toMatrix := by
      have hsum : xOpt.ofLp.1.toMatrix + xOpt.ofLp.2.toMatrix = (1 : Matrix NABC NABC ℂ) := by
        simpa [I_NABC] using congrArg Matrix.HermFrobenius.toMatrix hx_eq.1
      ext p q
      have hij := congrFun (congrFun hsum p) q
      simp only [Matrix.add_apply, Matrix.sub_apply, Equiv.symm_apply_apply, Rstar] at hij ⊢
      exact sub_eq_of_eq_add' hij.symm
    rw [h1]
    exact hx_cone.2
  have hP_sa : IsSelfAdjoint Pstar := by
    refine hermFrobenius_isHermitian_fromMatrix ?_
    refine (isHermitian_partialTraceRight ?_).smul (IsSelfAdjoint.all _) |>.neg
    exact (CStarMatrix.isSelfAdjoint_iff_isHermitian _).mp
      (isSelfAdjoint_dualChoiContraction hρ_sa
        (hermFrobenius_isHermitian_fromMatrix xOpt.ofLp.1.isHermitian_toMatrix))
  have hP_eq : CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm Pstar ⊗ₖ
      (1 : Matrix (B × C) (B × C) ℂ)) + dualChoiContraction ρ Rstar = 0 := by
    have hproj : (projBCCLM (phiStarCLM xOpt.ofLp.1)).toMatrix = 0 := by
      rw [hx_eq.2, map_zero]
    change CStarMatrix.ofMatrix.symm (dualChoiContraction ρ Rstar) -
        dBC⁻¹ • ((CStarMatrix.ofMatrix.symm (dualChoiContraction ρ Rstar)).partialTraceRight ⊗ₖ
          (1 : Matrix (B × C) (B × C) ℂ)) = 0 at hproj
    ext ⟨b, bc⟩ ⟨b', bc'⟩
    have hij := congrFun (congrFun hproj (b, bc)) (b', bc')
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.kronecker_apply, Matrix.zero_apply,
      Complex.real_smul, sub_eq_zero, CStarMatrix.ofMatrix_symm_apply] at hij
    rw [CStarMatrix.add_apply, CStarMatrix.ofMatrix_apply, Matrix.kronecker_apply,
      CStarMatrix.zero_apply]
    simp only [Pstar, Equiv.symm_apply_apply, PstarMat, Matrix.neg_apply, Matrix.smul_apply,
      Complex.real_smul]
    rw [hij]
    ring
  have hS_nonneg : 0 ≤ Sstar := by
    rw [CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply]
    have hs : -yOpt.ofLp.1.toMatrix = (cVec - Aop.adjoint yOpt).ofLp.2.toMatrix := by
      rw [hAop_adj, WithLp.ofLp_sub]
      change -yOpt.ofLp.1.toMatrix = (0 - yOpt.ofLp.1).toMatrix
      rw [zero_sub, map_neg]
    rw [hs]
    exact hy_cone.2
  have hJ_sa : IsSelfAdjoint Jstar := by
    refine hermFrobenius_isHermitian_fromMatrix ?_
    refine (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub
      (projBCCLM yOpt.ofLp.2).isHermitian_toMatrix
  have hJ_pt : CStarMatrix.partialTraceRightLinearMap B (B × C) Jstar = 1 := by
    ext b b'
    rw [CStarMatrix.partialTraceRightLinearMap_apply]
    have hpt1 : ∑ bc : B × C,
        (dBC⁻¹ • (1 : Matrix NBC NBC ℂ)) (b, bc) (b', bc) =
        (1 : Matrix B B ℂ) b b' := by
      simp only [Matrix.smul_apply, Complex.real_smul, Matrix.one_apply]
      by_cases hbb' : b = b'
      · subst hbb'
        simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hne : (dBC : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdBC_pos.ne'
        simp only [Complex.ofReal_inv]
        dsimp [dBC] at hne ⊢
        field_simp [hne]
      · simp [hbb']
    have hpt2 : ∑ bc : B × C, (projBCCLM yOpt.ofLp.2).toMatrix (b, bc) (b', bc) = 0 := by
      have htr1 : (projBCCLM yOpt.ofLp.2).toMatrix.partialTraceRight = 0 := by
        have hsub_eq : (projBCCLM yOpt.ofLp.2).toMatrix =
            yOpt.ofLp.2.toMatrix +
              (-(dBC⁻¹ • (yOpt.ofLp.2.toMatrix.partialTraceRight ⊗ₖ
                (1 : Matrix (B × C) (B × C) ℂ)))) :=
          sub_eq_add_neg _ _
        have hneg_pt : (-(dBC⁻¹ • (yOpt.ofLp.2.toMatrix.partialTraceRight ⊗ₖ
            (1 : Matrix (B × C) (B × C) ℂ)))).partialTraceRight =
            -(dBC⁻¹ • (yOpt.ofLp.2.toMatrix.partialTraceRight ⊗ₖ
              (1 : Matrix (B × C) (B × C) ℂ))).partialTraceRight := by
          ext i j; simp only [Matrix.partialTraceRight_apply, Matrix.neg_apply,
            Finset.sum_neg_distrib]
        have hcancel : dBC⁻¹ • ((Fintype.card (B × C) : ℂ) •
            yOpt.ofLp.2.toMatrix.partialTraceRight) =
            yOpt.ofLp.2.toMatrix.partialTraceRight := by
          ext i j
          have hne : (dBC : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdBC_pos.ne'
          simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
          dsimp [dBC] at hne ⊢
          push_cast
          field_simp [hne]
        rw [hsub_eq, Matrix.partialTraceRight_add, hneg_pt, Matrix.partialTraceRight_smul,
          Matrix.partialTraceRight_kronecker, Matrix.trace_one, hcancel, add_neg_cancel]
      have hij := congrFun (congrFun htr1 b) b'
      simpa [Matrix.partialTraceRight_apply] using hij
    simp only [Jstar, JstarMat, CStarMatrix.ofMatrix_apply, Matrix.sub_apply,
      Finset.sum_sub_distrib, hpt1, hpt2, sub_zero]
    rfl
  have hSA_nonneg : 0 ≤ Sstar - (ρ - choiRecoveryAction ρ Jstar) := by
    rw [CStarMatrix.nonneg_iff_posSemidef]
    have heq : CStarMatrix.ofMatrix.symm (Sstar - (ρ - choiRecoveryAction ρ Jstar)) =
        (cVec - Aop.adjoint yOpt).ofLp.1.toMatrix := by
      rw [hAop_adj]
      have hJsplit : CStarMatrix.ofMatrix JstarMat =
          ((dBC⁻¹ : ℂ) • (1 : CStarMatrix NBC NBC ℂ)) -
            CStarMatrix.ofMatrix (projBCCLM yOpt.ofLp.2).toMatrix := by
        ext p q
        change JstarMat p q =
          (dBC⁻¹ : ℂ) * (1 : CStarMatrix NBC NBC ℂ) p q - (projBCCLM yOpt.ofLp.2).toMatrix p q
        by_cases hpq : p = q <;> simp [JstarMat, hpq, Complex.real_smul, CStarMatrix.one_apply]
      have hphi_split : CStarMatrix.ofMatrix.symm (choiRecoveryAction ρ Jstar) =
          dBC⁻¹ • CStarMatrix.ofMatrix.symm (choiRecoveryAction ρ 1) -
            (phiCLM (projBCCLM yOpt.ofLp.2)).toMatrix := by
        change CStarMatrix.ofMatrix.symm (choiRecoveryAction ρ (CStarMatrix.ofMatrix JstarMat)) = _
        rw [hJsplit, map_sub, map_smul]
        ext p q; simp [phiCLM, phi, Complex.real_smul]
      change -yOpt.ofLp.1.toMatrix - (CStarMatrix.ofMatrix.symm ρ -
          CStarMatrix.ofMatrix.symm (choiRecoveryAction ρ Jstar)) =
        c₁Mat - (yOpt.ofLp.1 + phiCLM (projBCCLM yOpt.ofLp.2)).toMatrix
      rw [hphi_split, map_add]
      ext p q; simp [c₁Mat, Complex.real_smul]; ring
    rw [heq]
    exact hy_cone.1
  have hdual_feas : ApproxDualFeasible ρ Rstar Pstar :=
    (approxDualFeasible_iff ρ Rstar Pstar).mpr ⟨hR_nonneg, hR_le_one, hP_sa, hP_eq⟩
  have hprimal_feas : ApproxPrimalFeasible ρ Sstar Jstar :=
    (approxPrimalFeasible_iff ρ Sstar Jstar).mpr ⟨hS_nonneg, hJ_sa, hJ_pt, hSA_nonneg⟩
  have hP_tr_eq : (CStarMatrix.trace Pstar).re =
      -dBC⁻¹ * Matrix.hermTraceInner (CStarMatrix.ofMatrix.symm (choiRecoveryAction ρ 1))
        xOpt.ofLp.1.toMatrix := by
    have htr_re : (CStarMatrix.trace Pstar).re =
        -dBC⁻¹ * ((CStarMatrix.ofMatrix.symm
          (dualChoiContraction ρ Rstar)).partialTraceRight.trace).re := by
      change (PstarMat.trace).re = _
      simp only [PstarMat, Matrix.trace_neg, Matrix.trace_smul, Complex.neg_re,
        Complex.real_smul, neg_mul]
      simp
    rw [htr_re, Matrix.trace_partialTraceRight]
    have hinner : ((CStarMatrix.ofMatrix.symm (dualChoiContraction ρ Rstar)).trace).re =
        Matrix.hermTraceInner (CStarMatrix.ofMatrix.symm (choiRecoveryAction ρ 1))
          xOpt.ofLp.1.toMatrix := by
      have hadj := hermTraceInner_choiRecoveryAction ρ Rstar 1
      have h1 : CStarMatrix.ofMatrix.symm (1 : CStarMatrix NBC NBC ℂ) = 1 := rfl
      simp_rw [h1, Matrix.hermTraceInner_def] at hadj
      rw [Matrix.mul_one] at hadj
      rw [← hadj, Matrix.hermTraceInner_comm]
      rfl
    rw [hinner]
  have hobj_eq : (CStarMatrix.trace Pstar).re + (CStarMatrix.trace (Rstar * ρ)).re =
      (CStarMatrix.trace Sstar).re := by
    have hc_inner : inner ℝ cVec xOpt =
        -((CStarMatrix.trace (Rstar * ρ)).re + (CStarMatrix.trace Pstar).re) := by
      rw [WithLp.prod_inner_apply]
      change inner ℝ c₁ xOpt.ofLp.1 + inner ℝ (0 : Matrix.HermFrobenius NABC) xOpt.ofLp.2 = _
      rw [inner_zero_left, add_zero, Matrix.HermFrobenius.inner_eq_re_trace_mul,
        ← Matrix.hermTraceInner_def]
      have hc1_split : c₁.toMatrix =
          -(CStarMatrix.ofMatrix.symm ρ) +
            dBC⁻¹ • CStarMatrix.ofMatrix.symm (choiRecoveryAction ρ 1) := rfl
      rw [hc1_split, Matrix.hermTraceInner_add_left, Matrix.hermTraceInner_neg_left,
        Matrix.hermTraceInner_smul_left, hP_tr_eq]
      have hRρ : Matrix.hermTraceInner (CStarMatrix.ofMatrix.symm ρ) xOpt.ofLp.1.toMatrix =
          (CStarMatrix.trace (Rstar * ρ)).re := by
        rw [Matrix.hermTraceInner_comm, Matrix.hermTraceInner_def, CStarMatrix.trace_def,
          CStarMatrix.ofMatrix_symm_mul]
        rfl
      rw [hRρ]; ring
    have hb_inner : inner ℝ bVec yOpt = -(CStarMatrix.trace Sstar).re := by
      rw [WithLp.prod_inner_apply]
      change inner ℝ I_NABC yOpt.ofLp.1 + inner ℝ (0 : Matrix.HermFrobenius NBC) yOpt.ofLp.2 = _
      rw [inner_zero_left, add_zero, Matrix.HermFrobenius.inner_eq_re_trace_mul]
      change ((1 * yOpt.ofLp.1.toMatrix).trace).re = _
      rw [Matrix.one_mul]
      change ((yOpt.ofLp.1.toMatrix).trace).re = -((-yOpt.ofLp.1.toMatrix).trace).re
      simp
    linarith
  exact ⟨Rstar, Pstar, Sstar, Jstar, hdual_feas, hprimal_feas, hobj_eq⟩

/-- **Slater Strong Duality** for the corrected approximate-VQMC SDP (Appendix C):
`approxDualOpt ρ = approxPrimalOpt ρ` (which equals `approxVQMCDist ρ / 2`). -/
theorem approxDualOpt_eq_approxPrimalOpt {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    approxDualOpt ρ = approxPrimalOpt ρ := by
  obtain ⟨Rstar, Pstar, Sstar, Jstar, hdual, hprimal, hobj⟩ := exists_kkt_approxVQMC hρ
  have hP_bdd : BddBelow { r : ℝ | ∃ S J, ApproxPrimalFeasible ρ S J ∧
      r = (CStarMatrix.trace S).re } :=
    ⟨(CStarMatrix.trace Pstar).re + (CStarMatrix.trace (Rstar * ρ)).re, by
      rintro _ ⟨S, J, hp, rfl⟩; exact approxDual_weak_duality hp hdual⟩
  have hD_bdd : BddAbove { r : ℝ | ∃ R P, ApproxDualFeasible ρ R P ∧
      r = (CStarMatrix.trace P).re + (CStarMatrix.trace (R * ρ)).re } :=
    ⟨(CStarMatrix.trace Sstar).re, by
      rintro _ ⟨R, P, hd, rfl⟩; exact approxDual_weak_duality hprimal hd⟩
  have hP_le : approxPrimalOpt ρ ≤ (CStarMatrix.trace Sstar).re := by
    rw [approxPrimalOpt_def]
    exact csInf_le hP_bdd ⟨Sstar, Jstar, hprimal, rfl⟩
  have hD_ge : (CStarMatrix.trace Pstar).re + (CStarMatrix.trace (Rstar * ρ)).re ≤
      approxDualOpt ρ := by
    rw [approxDualOpt_def]
    exact le_csSup hD_bdd ⟨Rstar, Pstar, hdual, rfl⟩
  have hD_le : approxDualOpt ρ ≤ approxPrimalOpt ρ := by
    rw [approxDualOpt_def, approxPrimalOpt_def]
    refine csSup_le ⟨_, Rstar, Pstar, hdual, rfl⟩ ?_
    rintro _ ⟨R, P, hd, rfl⟩
    refine le_csInf ⟨_, Sstar, Jstar, hprimal, rfl⟩ ?_
    rintro _ ⟨S, J, hp, rfl⟩
    exact approxDual_weak_duality hp hd
  linarith

/-- **HPTP Attainment** for `approxVQMCDist ρ`: every tripartite density matrix `ρ` admits an HPTP
recovery map `M : M_B(ℂ) →ₗ M_{BC}(ℂ)` attaining `‖(id_A ⊗ M)(ρ_{AB}) - ρ‖₁ = approxVQMCDist ρ`. -/
theorem exists_optimal_hptp_approxVQMCDist {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    ∃ M : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ,
      QuantumInformation.IsHPTP M ∧
      (CStarMatrix.ofMatrix.symm (idTensorLinearMap A M (partialTraceC A B C ρ) - ρ)).traceNorm =
        approxVQMCDist ρ := by
  classical
  obtain ⟨Rstar, Pstar, Sstar, Jstar, hdual, hprimal, hobj⟩ := exists_kkt_approxVQMC hρ
  obtain ⟨_, hJstar_sa, hJstar_pt, _⟩ := (approxPrimalFeasible_iff ρ Sstar Jstar).mp hprimal
  let M : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ :=
    (CStarMatrix.choiEquiv (n := B) (A := CStarMatrix (B × C) (B × C) ℂ)).symm
      (CStarMatrix.blockNonUnitalStarAlgEquiv.symm Jstar)
  have hchoi : CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix M) = Jstar := by
    have h1 : CStarMatrix.choiMatrix M = CStarMatrix.blockNonUnitalStarAlgEquiv.symm Jstar :=
      (CStarMatrix.choiEquiv (n := B) (A := CStarMatrix (B × C) (B × C) ℂ)).apply_symm_apply _
    rw [h1]
    exact CStarMatrix.blockNonUnitalStarAlgEquiv.apply_symm_apply Jstar
  have hM : QuantumInformation.IsHPTP M := by
    rw [QuantumInformation.isHPTP_iff_choiMatrix, hchoi]
    exact ⟨hJstar_sa, hJstar_pt⟩
  have hP_bdd : BddBelow { r : ℝ | ∃ S J, ApproxPrimalFeasible ρ S J ∧
      r = (CStarMatrix.trace S).re } :=
    ⟨(CStarMatrix.trace Pstar).re + (CStarMatrix.trace (Rstar * ρ)).re, by
      rintro _ ⟨S, J, hp, rfl⟩; exact approxDual_weak_duality hp hdual⟩
  have hS_opt : (CStarMatrix.trace Sstar).re = approxPrimalOpt ρ := by
    refine le_antisymm ?_ (csInf_le hP_bdd ⟨Sstar, Jstar, hprimal, rfl⟩)
    rw [← hobj]
    refine le_csInf ⟨_, Sstar, Jstar, hprimal, rfl⟩ ?_
    rintro _ ⟨S, J, hp, rfl⟩
    exact approxDual_weak_duality hp hdual
  have hle_S :
      (CStarMatrix.ofMatrix.symm
          (idTensorLinearMap A M (partialTraceC A B C ρ) - ρ)).traceNorm / 2 ≤
        (CStarMatrix.trace Sstar).re := by
    obtain ⟨hS, _, _, hSA⟩ := (approxPrimalFeasible_iff ρ Sstar Jstar).mp hprimal
    let Δ : Matrix (A × (B × C)) (A × (B × C)) ℂ :=
      CStarMatrix.ofMatrix.symm (idTensorLinearMap A M (partialTraceC A B C ρ) - ρ)
    have hΔ_tr : Δ.trace = 0 := trace_idTensor_sub_eq_zero hρ hM.isTracePreserving
    have hSA' : (CStarMatrix.ofMatrix.symm Sstar - (-Δ)).PosSemidef := by
      have heq : CStarMatrix.ofMatrix.symm Sstar - (-Δ) =
          CStarMatrix.ofMatrix.symm (Sstar - (ρ - choiRecoveryAction ρ Jstar)) := by
        rw [← hchoi, choiRecoveryAction_eq_idTensorLinearMap]
        ext p q; simp [Δ]
      rw [heq]
      exact CStarMatrix.nonneg_iff_posSemidef.mp hSA
    have h := Matrix.half_traceNorm_add_re_trace_le_of_posSemidef
      (CStarMatrix.nonneg_iff_posSemidef.mp hS) hSA'
    have hnegtr : (-Δ).trace = 0 := by rw [Matrix.trace_neg, hΔ_tr, neg_zero]
    rw [hnegtr, map_zero, add_zero, Matrix.traceNorm_neg] at h
    exact h
  have hge_dist : approxVQMCDist ρ ≤
      (CStarMatrix.ofMatrix.symm
        (idTensorLinearMap A M (partialTraceC A B C ρ) - ρ)).traceNorm :=
    approxVQMCDist_le_traceNorm ρ hM
  rw [hS_opt, approxPrimalOpt_eq_half_approxVQMCDist hρ] at hle_S
  exact ⟨M, hM, by linarith⟩

end ApproximateVQMC_SDP

end Papers.arxiv_2312_02031
end
