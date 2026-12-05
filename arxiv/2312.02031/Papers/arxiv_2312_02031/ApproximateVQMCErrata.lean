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

public import Papers.arxiv_2312_02031.ApproximateVQMC

import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Errata and Witnesses for Approximate VQMC SDPs (Eq. (62))

Formalizes the three errata items for the printed Eq. (62) semidefinite programs in Section 4 /
Appendix C Eqs. (S14), (S17) of "Virtual Quantum Markov Chains" (`arXiv:2312.02031`):

1. **Missing `S ≥ 0` constraint in the printed Eq. (62) primal**: `PrintedApproxPrimalFeasible`,
   `printedApproxPrimalOpt`, `printedApproxPrimal_feasible_zero_trace`,
   `printedApproxPrimal_zero_le`, and `printedApproxPrimalOpt_eq_zero`, proving that without
   `0 ≤ S` the printed Eq. (62) primal optimum equals `0` for every density matrix `ρ`, even
   non-VQMCs with `approxVQMCDist ρ > 0`.
2. **Missing `R ≥ 0` constraint in the printed Eq. (62) dual**: `PrintedApproxDualFeasible`,
   `approxDiagNonVQMC`, `approxDiagNonVQMC_isDensityMatrix`, and
   `printedApproxDual_unbounded_above`, proving that without `0 ≤ R` the printed Eq. (62) dual
   objective is unbounded above on `approxDiagNonVQMC = (1/2)|000⟩⟨000| + (1/2)|101⟩⟨101|`.
3. **Factor-of-2 discrepancy and non-vacuity on 3-qubit GHZ**: `approxGHZState`,
   `approxGHZState_isDensityMatrix`, `approxVQMCDist_approxGHZState`,
   `approxPrimalOpt_approxGHZState`, `approxPrimalOpt_ne_approxVQMCDist_approxGHZState`, and
   `approxVQMCDist_factor_two_nonvacuous`, proving `approxVQMCDist approxGHZState = 1` and
   `approxPrimalOpt approxGHZState = 1 / 2`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_02031

/-! ### 1. Printed Eq. (62) Primal Without `0 ≤ S` Collapses to `0` -/

section PrintedPrimalCollapse

/-- Feasibility predicate for the printed Eq. (62) primal SDP omitting `0 ≤ S`:
`S` and `J` are Hermitian, `Tr_{B'C} J = I_B`, and `0 ≤ S - (ρ - Φ(J))`. -/
def PrintedApproxPrimalFeasible {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ S : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ) : Prop :=
  let _ := Classical.decEq B
  IsSelfAdjoint S ∧ IsSelfAdjoint J ∧
    CStarMatrix.partialTraceRightLinearMap B (B × C) J = 1 ∧
    0 ≤ S - (ρ - choiRecoveryAction ρ J)

theorem printedApproxPrimalFeasible_def {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ S : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ) :
    PrintedApproxPrimalFeasible ρ S J =
      (let _ := Classical.decEq B
      IsSelfAdjoint S ∧ IsSelfAdjoint J ∧
        CStarMatrix.partialTraceRightLinearMap B (B × C) J = 1 ∧
        0 ≤ S - (ρ - choiRecoveryAction ρ J)) := by rfl

theorem printedApproxPrimalFeasible_iff {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq B] (ρ S : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ) :
    PrintedApproxPrimalFeasible ρ S J ↔
      IsSelfAdjoint S ∧ IsSelfAdjoint J ∧
        CStarMatrix.partialTraceRightLinearMap B (B × C) J = 1 ∧
        0 ≤ S - (ρ - choiRecoveryAction ρ J) := by
  rw [printedApproxPrimalFeasible_def, Subsingleton.elim (Classical.decEq B) ‹DecidableEq B›]

/-- Optimal value `inf { (Tr S).re | PrintedApproxPrimalFeasible ρ S J }` of the printed
Eq. (62) primal SDP omitting `0 ≤ S`. -/
def printedApproxPrimalOpt {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) : ℝ :=
  sInf { r : ℝ | ∃ S J, PrintedApproxPrimalFeasible ρ S J ∧ r = (CStarMatrix.trace S).re }

theorem printedApproxPrimalOpt_def {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    printedApproxPrimalOpt ρ =
      sInf { r : ℝ | ∃ S J, PrintedApproxPrimalFeasible ρ S J ∧ r = (CStarMatrix.trace S).re } :=
  by rfl

private lemma trace_choiRecoveryAction_eq_one {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq B] {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ)
    {J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ}
    (hJ : CStarMatrix.partialTraceRightLinearMap B (B × C) J = 1) :
    CStarMatrix.trace (choiRecoveryAction ρ J) = 1 := by
  rw [CStarMatrix.trace_def, Matrix.trace]
  simp_rw [Matrix.diag_apply, CStarMatrix.ofMatrix_symm_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [choiRecoveryAction_apply]
  calc ∑ a : A, ∑ bc : B × C, ∑ b : B, ∑ b' : B,
          partialTraceC A B C ρ (a, b) (a, b') * J (b, bc) (b', bc)
      = ∑ a : A, ∑ b : B, ∑ b' : B,
          partialTraceC A B C ρ (a, b) (a, b') * ∑ bc : B × C, J (b, bc) (b', bc) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ ↦ (Finset.mul_sum ..).symm
    _ = ∑ a : A, ∑ b : B, ∑ b' : B,
          partialTraceC A B C ρ (a, b) (a, b') * (1 : CStarMatrix B B ℂ) b b' := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
          Finset.sum_congr rfl fun b' _ ↦ ?_
        have hbb := congrArg (fun M : CStarMatrix B B ℂ ↦ M b b') hJ
        rw [CStarMatrix.partialTraceRightLinearMap_apply] at hbb
        rw [hbb]
    _ = ∑ a : A, ∑ b : B, partialTraceC A B C ρ (a, b) (a, b) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [Ne.symm hb']
        · intro hb; exact (hb (Finset.mem_univ b)).elim
    _ = CStarMatrix.trace (partialTraceC A B C ρ) := by
        simp [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
          CStarMatrix.ofMatrix_symm_apply, Fintype.sum_prod_type]
    _ = 1 := by rw [trace_partialTraceC, hρ.trace_eq_one]

/-- **Erratum witness (missing `S ≥ 0`)**: for every density matrix `ρ`, taking the maximally
mixed Choi matrix `J₀ = d_{BC}⁻¹ I` and `S₀ = ρ - Φ(J₀)` gives a printed-primal feasible pair
with `(Tr S₀).re = 0`. -/
theorem printedApproxPrimal_feasible_zero_trace {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    let J₀ : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ :=
      ((Fintype.card (B × C) : ℝ)⁻¹ : ℂ) • 1
    let S₀ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ := ρ - choiRecoveryAction ρ J₀
    PrintedApproxPrimalFeasible ρ S₀ J₀ ∧ (CStarMatrix.trace S₀).re = 0 := by
  dsimp only
  let _ : Nonempty B := ⟨hρ.nonempty.some.2.1⟩
  let _ : Nonempty C := ⟨hρ.nonempty.some.2.2⟩
  have hdBC_ne : ((Fintype.card (B × C) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  set J₀ : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ :=
    ((Fintype.card (B × C) : ℝ)⁻¹ : ℂ) • 1
  set S₀ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ := ρ - choiRecoveryAction ρ J₀
  have hρ_sa : IsSelfAdjoint ρ :=
    (CStarMatrix.isSelfAdjoint_iff_isHermitian ρ).mpr
      (CStarMatrix.nonneg_iff_posSemidef.mp hρ.nonneg).isHermitian
  have hJ₀_sa : IsSelfAdjoint J₀ := by
    dsimp only [J₀]
    rw [isSelfAdjoint_iff, star_smul, star_one, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  have hS₀_sa : IsSelfAdjoint S₀ := hρ_sa.sub (isSelfAdjoint_choiRecoveryAction hρ_sa hJ₀_sa)
  have hJ₀_pt : CStarMatrix.partialTraceRightLinearMap B (B × C) J₀ = 1 := by
    ext b b'
    rw [CStarMatrix.partialTraceRightLinearMap_apply]
    by_cases hbb' : b = b'
    · rw [hbb']
      simp only [J₀, CStarMatrix.smul_apply, smul_eq_mul, CStarMatrix.one_apply, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      push_cast
      field_simp [hdBC_ne]
    · simp only [CStarMatrix.one_apply, hbb', ↓reduceIte]
      refine Finset.sum_eq_zero fun bc _ ↦ ?_
      have hne : (b, bc) ≠ (b', bc) := fun h ↦ hbb' (congrArg Prod.fst h)
      simp [J₀, hne]
  have hS₀_diff : 0 ≤ S₀ - (ρ - choiRecoveryAction ρ J₀) := by
    rw [sub_self]
  have hS₀_tr : CStarMatrix.trace S₀ = 0 := by
    rw [CStarMatrix.trace_sub, hρ.trace_eq_one,
      trace_choiRecoveryAction_eq_one hρ hJ₀_pt, sub_self]
  refine ⟨(printedApproxPrimalFeasible_iff ρ S₀ J₀).mpr
    ⟨hS₀_sa, hJ₀_sa, hJ₀_pt, hS₀_diff⟩, by rw [hS₀_tr, Complex.zero_re]⟩

/-- Every printed-primal feasible `(S, J)` has `(Tr S).re ≥ 0`, because `S - (ρ - Φ(J)) ≥ 0`
and `Tr(ρ - Φ(J)) = 0`. -/
theorem printedApproxPrimal_zero_le {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ S : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    {J : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ}
    (hfeas : PrintedApproxPrimalFeasible ρ S J) :
    0 ≤ (CStarMatrix.trace S).re := by
  classical
  obtain ⟨_, _, hJ_pt, hSA⟩ := (printedApproxPrimalFeasible_iff ρ S J).mp hfeas
  have hpsd := CStarMatrix.nonneg_iff_posSemidef.mp hSA
  have htr_nn : 0 ≤ (CStarMatrix.trace (S - (ρ - choiRecoveryAction ρ J))).re :=
    (RCLike.nonneg_iff.mp hpsd.trace_nonneg).1
  have htr_diff : CStarMatrix.trace (S - (ρ - choiRecoveryAction ρ J)) = CStarMatrix.trace S := by
    rw [CStarMatrix.trace_sub, CStarMatrix.trace_sub, hρ.trace_eq_one,
      trace_choiRecoveryAction_eq_one hρ hJ_pt, sub_self, sub_zero]
  simpa [htr_diff] using htr_nn

/-- **Printed Eq. (62) primal collapses to `0`**: for every density matrix `ρ`, omitting `0 ≤ S`
makes `printedApproxPrimalOpt ρ = 0` (even when `approxVQMCDist ρ > 0`). -/
theorem printedApproxPrimalOpt_eq_zero {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    printedApproxPrimalOpt ρ = 0 := by
  classical
  let J₀ : CStarMatrix (B × (B × C)) (B × (B × C)) ℂ :=
    ((Fintype.card (B × C) : ℝ)⁻¹ : ℂ) • 1
  let S₀ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ := ρ - choiRecoveryAction ρ J₀
  obtain ⟨hfeas₀, htr₀⟩ := printedApproxPrimal_feasible_zero_trace hρ
  rw [printedApproxPrimalOpt_def]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ⟨S₀, J₀, hfeas₀, htr₀.symm⟩
    rintro _ ⟨S, J, hfeas, rfl⟩
    exact printedApproxPrimal_zero_le hρ hfeas
  · refine le_csInf ⟨(CStarMatrix.trace S₀).re, S₀, J₀, hfeas₀, rfl⟩ ?_
    rintro _ ⟨S, J, hfeas, rfl⟩
    exact printedApproxPrimal_zero_le hρ hfeas

end PrintedPrimalCollapse

/-! ### 2. Printed Eq. (62) Dual Without `0 ≤ R` is Unbounded Above -/

section PrintedDualUnbounded

/-- Feasibility predicate for the printed Eq. (62) dual SDP omitting `0 ≤ R`:
`R` and `P` are Hermitian, `R ≤ 1`, and `P ⊗ I_{B'C} + Φ^*(R) = 0`. -/
def PrintedApproxDualFeasible {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ R : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (P : CStarMatrix B B ℂ) : Prop :=
  let _ := Classical.decEq (A × (B × C))
  let _ := Classical.decEq (B × C)
  IsSelfAdjoint R ∧ R ≤ 1 ∧ IsSelfAdjoint P ∧
    CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm P ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) +
      dualChoiContraction ρ R = 0

theorem printedApproxDualFeasible_def {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ R : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (P : CStarMatrix B B ℂ) :
    PrintedApproxDualFeasible ρ R P =
      (let _ := Classical.decEq (A × (B × C))
      let _ := Classical.decEq (B × C)
      IsSelfAdjoint R ∧ R ≤ 1 ∧ IsSelfAdjoint P ∧
        CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm P ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) +
          dualChoiContraction ρ R = 0) := by rfl

theorem printedApproxDualFeasible_iff {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq (A × (B × C))] [DecidableEq (B × C)]
    (ρ R : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (P : CStarMatrix B B ℂ) :
    PrintedApproxDualFeasible ρ R P ↔
      IsSelfAdjoint R ∧ R ≤ 1 ∧ IsSelfAdjoint P ∧
        CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm P ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) +
          dualChoiContraction ρ R = 0 := by
  rw [printedApproxDualFeasible_def,
    Subsingleton.elim (Classical.decEq (A × (B × C))) ‹DecidableEq (A × (B × C))›,
    Subsingleton.elim (Classical.decEq (B × C)) ‹DecidableEq (B × C)›]

/-- Non-VQMC 3-qubit classical diagonal state `(1/2)|000⟩⟨000| + (1/2)|101⟩⟨101|` on
`Fin 2 × (Fin 2 × Fin 2)`. -/
def approxDiagNonVQMC : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
  CStarMatrix.ofMatrix (Matrix.diagonal fun x ↦
    if x = (0, (0, 0)) ∨ x = (1, (0, 1)) then (1 / 2 : ℂ) else 0)

theorem approxDiagNonVQMC_def :
    approxDiagNonVQMC = CStarMatrix.ofMatrix (Matrix.diagonal fun x ↦
      if x = (0, (0, 0)) ∨ x = (1, (0, 1)) then (1 / 2 : ℂ) else 0) := by rfl

theorem approxDiagNonVQMC_isDensityMatrix : CStarMatrix.IsDensityMatrix approxDiagNonVQMC := by
  rw [CStarMatrix.isDensityMatrix_iff, CStarMatrix.nonneg_iff_posSemidef,
    approxDiagNonVQMC_def, Equiv.symm_apply_apply, CStarMatrix.trace_ofMatrix]
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_diagonal_iff]
    intro x
    split_ifs <;> simp
  · rw [Matrix.trace_diagonal, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num

/-- **Printed Eq. (62) dual without `0 ≤ R` is unbounded above**: on `approxDiagNonVQMC`, for
every real `M` there exist Hermitian `R, P` satisfying `R ≤ 1` and `P ⊗ I_{B'C} + Φ^*(R) = 0`
with `(Tr P).re + (Tr(R ρ)).re ≥ M`. -/
theorem printedApproxDual_unbounded_above (M : ℝ) :
    ∃ (R : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ)
      (P : CStarMatrix (Fin 2) (Fin 2) ℂ),
      PrintedApproxDualFeasible approxDiagNonVQMC R P ∧
        M ≤ (CStarMatrix.trace P).re + (CStarMatrix.trace (R * approxDiagNonVQMC)).re := by
  let t : ℝ := max M 0
  have ht0 : 0 ≤ t := le_max_right M 0
  have htM : M ≤ t := le_max_left M 0
  let rDiag : Fin 2 × (Fin 2 × Fin 2) → ℝ := fun x ↦
    if x = (0, (0, 0)) ∨ x = (1, (0, 1)) then 1
    else if x = (1, (0, 0)) ∨ x = (0, (0, 1)) then -2 * t - 1
    else -t
  let R : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun x ↦ (rDiag x : ℂ))
  let P : CStarMatrix (Fin 2) (Fin 2) ℂ :=
    CStarMatrix.ofMatrix (Matrix.diagonal ![((t : ℂ)), 0])
  have hR_sa : IsSelfAdjoint R := by
    rw [isSelfAdjoint_iff]
    ext p q
    simp only [R, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply]
    split_ifs with h1 h2 h2
    · subst h1; exact Complex.conj_ofReal _
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact star_zero _
  have hR_le_one : R ≤ 1 := by
    rw [← sub_nonneg, CStarMatrix.nonneg_iff_posSemidef]
    have h1R : CStarMatrix.ofMatrix.symm ((1 : CStarMatrix (Fin 2 × (Fin 2 × Fin 2))
        (Fin 2 × (Fin 2 × Fin 2)) ℂ) - R) =
        Matrix.diagonal fun x ↦ ((1 - rDiag x : ℝ) : ℂ) := by
      ext p q
      simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sub_apply, CStarMatrix.one_apply, R,
        CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply, Complex.ofReal_sub, Complex.ofReal_one]
      split_ifs <;> simp
    rw [h1R, Matrix.posSemidef_diagonal_iff]
    intro ⟨a, b, c⟩
    simp only [Complex.nonneg_iff, Complex.ofReal_im, and_true]
    rw [Complex.ofReal_re]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [rDiag] <;> linarith
  have hP_sa : IsSelfAdjoint P := by
    rw [isSelfAdjoint_iff]
    ext b b'
    fin_cases b <;> fin_cases b' <;> simp [P, CStarMatrix.star_apply]
  have hP_eq : CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm P ⊗ₖ
      (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) +
      dualChoiContraction approxDiagNonVQMC R = 0 := by
    ext ⟨b, b', c⟩ ⟨b₁, b₁', c₁⟩
    rw [CStarMatrix.add_apply, CStarMatrix.ofMatrix_apply, Matrix.kronecker_apply,
      Equiv.symm_apply_apply, dualChoiContraction_apply, CStarMatrix.zero_apply]
    by_cases hbc : (b', c) = (b₁', c₁)
    · rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
      simp only [Matrix.one_apply, ↓reduceIte, mul_one, partialTraceC_apply, Fin.sum_univ_two,
        approxDiagNonVQMC_def, R]
      fin_cases b <;> fin_cases b₁ <;> fin_cases b' <;> fin_cases c <;>
        simp [rDiag] <;> ring
    · have hzero : dualChoiContraction approxDiagNonVQMC R (b, (b', c)) (b₁, (b₁', c₁)) = 0 := by
        rw [dualChoiContraction_apply]
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun a' _ ↦ ?_
        have hne : (a, (b', c)) ≠ (a', (b₁', c₁)) := fun h ↦ hbc (congrArg Prod.snd h)
        simp [R, hne]
      rw [dualChoiContraction_apply] at hzero
      rw [hzero, add_zero]
      simp [hbc]
  have hobj :
      (CStarMatrix.trace P).re + (CStarMatrix.trace (R * approxDiagNonVQMC)).re = t + 1 := by
    have htrP : (CStarMatrix.trace P).re = t := by
      simp [P, CStarMatrix.trace_ofMatrix, Matrix.trace_diagonal, Fin.sum_univ_two]
    have htrR : (CStarMatrix.trace (R * approxDiagNonVQMC)).re = 1 := by
      have hmul : CStarMatrix.ofMatrix.symm (R * approxDiagNonVQMC) =
          Matrix.diagonal fun x ↦ (rDiag x : ℂ) *
            (if x = (0, (0, 0)) ∨ x = (1, (0, 1)) then (1 / 2 : ℂ) else 0) := by
        rw [CStarMatrix.ofMatrix_symm_mul]
        simp [R, approxDiagNonVQMC_def, Matrix.diagonal_mul_diagonal]
      rw [CStarMatrix.trace_def, hmul, Matrix.trace_diagonal, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [rDiag]
      norm_num
    linarith
  exact ⟨R, P, (printedApproxDualFeasible_iff approxDiagNonVQMC R P).mpr
    ⟨hR_sa, hR_le_one, hP_sa, hP_eq⟩, by linarith⟩

end PrintedDualUnbounded

/-! ### 3. Factor-of-2 Discrepancy and Non-Vacuity on 3-Qubit GHZ -/

section GHZDiscrepancy

private def ghzVec (s : ℝ) : Matrix (Fin 2 × (Fin 2 × Fin 2)) Unit ℂ :=
  Matrix.of fun p _ ↦
    if p = (0, (0, 0)) then 1 else if p = (1, (1, 1)) then (s : ℂ) else 0

private lemma ghzVec_mul_conjTranspose_apply (s : ℝ)
    (p q : Fin 2 × (Fin 2 × Fin 2)) :
    (ghzVec s * (ghzVec s)ᴴ) p q =
      (if p = (0, (0, 0)) then (1 : ℂ) else if p = (1, (1, 1)) then (s : ℂ) else 0) *
        (if q = (0, (0, 0)) then 1 else if q = (1, (1, 1)) then (s : ℂ) else 0) := by
  simp only [Matrix.mul_apply, Fintype.sum_unique, ghzVec, Matrix.of_apply,
    Matrix.conjTranspose_apply, apply_ite star, star_one, Complex.star_def, Complex.conj_ofReal,
    star_zero]

private lemma ghzVec_mul_conjTranspose_trace (s : ℝ) :
    (ghzVec s * (ghzVec s)ᴴ).trace = 1 + (s : ℂ) ^ 2 := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    ghzVec_mul_conjTranspose_apply]
  norm_num
  ring

/-- 3-qubit GHZ state `(|000⟩ + |111⟩)(⟨000| + ⟨111|) / 2` on `Fin 2 × (Fin 2 × Fin 2)`. -/
def approxGHZState : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun p q ↦
    if (p = (0, (0, 0)) ∨ p = (1, (1, 1))) ∧ (q = (0, (0, 0)) ∨ q = (1, (1, 1))) then
      (1 / 2 : ℂ)
    else 0)

theorem approxGHZState_def :
    approxGHZState = CStarMatrix.ofMatrix (Matrix.of fun p q ↦
      if (p = (0, (0, 0)) ∨ p = (1, (1, 1))) ∧ (q = (0, (0, 0)) ∨ q = (1, (1, 1))) then
        (1 / 2 : ℂ)
      else 0) := by rfl

private lemma approxGHZState_eq_ghzVec :
    approxGHZState = CStarMatrix.ofMatrix ((1 / 2 : ℝ) • (ghzVec 1 * (ghzVec 1)ᴴ)) := by
  ext p q
  rw [approxGHZState_def, CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.ofMatrix_apply,
    Matrix.smul_apply, Complex.real_smul, ghzVec_mul_conjTranspose_apply]
  fin_cases p <;> fin_cases q <;> norm_num

theorem approxGHZState_isDensityMatrix : CStarMatrix.IsDensityMatrix approxGHZState := by
  rw [CStarMatrix.isDensityMatrix_iff, CStarMatrix.nonneg_iff_posSemidef,
    approxGHZState_eq_ghzVec, Equiv.symm_apply_apply, CStarMatrix.trace_ofMatrix]
  refine ⟨(Matrix.posSemidef_self_mul_conjTranspose (ghzVec 1)).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 2), ?_⟩
  rw [Matrix.trace_smul, ghzVec_mul_conjTranspose_trace]
  norm_num

private def ghzRecoveryMap :
    CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ where
  toFun X := X 0 0 • CStarMatrix.stdBasis (0, 0) (0, 0) +
    X 1 1 • CStarMatrix.stdBasis (1, 1) (1, 1)
  map_add' X Y := by
    simp only [CStarMatrix.add_apply, add_smul]
    abel
  map_smul' c X := by
    simp only [CStarMatrix.smul_apply, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply]

private lemma ghzRecoveryMap_apply (X : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    ghzRecoveryMap X = X 0 0 • CStarMatrix.stdBasis (0, 0) (0, 0) +
      X 1 1 • CStarMatrix.stdBasis (1, 1) (1, 1) := rfl

private lemma ghzRecoveryMap_isHPTP : QuantumInformation.IsHPTP ghzRecoveryMap := by
  rw [QuantumInformation.isHPTP_iff]
  refine ⟨(QuantumInformation.isHermitianPreserving_iff_map_star ghzRecoveryMap).mpr ?_, ?_⟩
  · intro X
    ext ⟨b, c⟩ ⟨b', c'⟩
    fin_cases b <;> fin_cases c <;> fin_cases b' <;> fin_cases c' <;>
      simp [ghzRecoveryMap_apply, CStarMatrix.star_apply, CStarMatrix.stdBasis_apply]
  · intro X
    simp only [ghzRecoveryMap_apply, CStarMatrix.trace_add, CStarMatrix.trace_smul, smul_eq_mul,
      CStarMatrix.trace_stdBasis]
    simp [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
      CStarMatrix.ofMatrix_symm_apply, Fin.sum_univ_two]

private lemma approxVQMCDist_approxGHZState_le_one : approxVQMCDist approxGHZState ≤ 1 := by
  let Δ : Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
    CStarMatrix.ofMatrix.symm
      (idTensorLinearMap (Fin 2) ghzRecoveryMap (partialTraceC (Fin 2) (Fin 2) (Fin 2)
        approxGHZState) - approxGHZState)
  let XΔ : Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
    (1 / 4 : ℝ) • (ghzVec (-1) * (ghzVec (-1))ᴴ)
  let YΔ : Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
    (1 / 4 : ℝ) • (ghzVec 1 * (ghzVec 1)ᴴ)
  have hXΔ : XΔ.PosSemidef :=
    (Matrix.posSemidef_self_mul_conjTranspose (ghzVec (-1))).smul (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hYΔ : YΔ.PosSemidef :=
    (Matrix.posSemidef_self_mul_conjTranspose (ghzVec 1)).smul (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hΔ_eq : Δ = XΔ - YΔ := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [Δ, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sub_apply, idTensorLinearMap_apply,
      ghzRecoveryMap_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul,
      CStarMatrix.stdBasis_apply, approxGHZState_def, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
      XΔ, YΔ, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
      ghzVec_mul_conjTranspose_apply]
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      fin_cases a' <;> fin_cases b' <;> fin_cases c' <;> norm_num
  have hnorm : Δ.traceNorm ≤ 1 := by
    calc Δ.traceNorm = (XΔ + -YΔ).traceNorm := by rw [hΔ_eq, sub_eq_add_neg]
      _ ≤ XΔ.traceNorm + (-YΔ).traceNorm := Matrix.traceNorm_add_le _ _
      _ = XΔ.traceNorm + YΔ.traceNorm := by rw [Matrix.traceNorm_neg]
      _ = XΔ.trace.re + YΔ.trace.re := by
          rw [hXΔ.traceNorm_eq_re_trace, hYΔ.traceNorm_eq_re_trace]
          rfl
      _ = 1 := by
          simp only [XΔ, YΔ, Matrix.trace_smul, ghzVec_mul_conjTranspose_trace,
            Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
            sub_zero]
          norm_num
  exact (approxVQMCDist_le_traceNorm approxGHZState ghzRecoveryMap_isHPTP).trans hnorm

private lemma one_le_approxVQMCDist_approxGHZState : 1 ≤ approxVQMCDist approxGHZState := by
  let Doff : Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
    Matrix.diagonal fun p ↦ if p = (0, (0, 0)) ∨ p = (1, (1, 1)) then (0 : ℂ) else 1
  let R : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
    CStarMatrix.ofMatrix ((1 / 2 : ℝ) • (ghzVec 1 * (ghzVec 1)ᴴ) + (1 / 2 : ℝ) • Doff)
  let P : CStarMatrix (Fin 2) (Fin 2) ℂ := -(1 / 4 : ℂ) • 1
  have hDoff_psd : Doff.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro p; split_ifs <;> simp
  have hR_nonneg : 0 ≤ R := by
    rw [CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply]
    exact ((Matrix.posSemidef_self_mul_conjTranspose (ghzVec 1)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).add (hDoff_psd.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hR_le_one : R ≤ 1 := by
    rw [← sub_nonneg, CStarMatrix.nonneg_iff_posSemidef]
    have h1R : CStarMatrix.ofMatrix.symm ((1 : CStarMatrix (Fin 2 × (Fin 2 × Fin 2))
        (Fin 2 × (Fin 2 × Fin 2)) ℂ) - R) =
        (1 / 2 : ℝ) • (ghzVec (-1) * (ghzVec (-1))ᴴ) + (1 / 2 : ℝ) • Doff := by
      ext ⟨a, b, c⟩ ⟨a', b', c'⟩
      simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sub_apply, CStarMatrix.one_apply, R,
        CStarMatrix.ofMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
        ghzVec_mul_conjTranspose_apply, Doff, Matrix.diagonal_apply]
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        fin_cases a' <;> fin_cases b' <;> fin_cases c' <;> norm_num
    rw [h1R]
    exact ((Matrix.posSemidef_self_mul_conjTranspose (ghzVec (-1))).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).add (hDoff_psd.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hP_sa : IsSelfAdjoint P := by
    rw [isSelfAdjoint_iff]
    ext b b'
    fin_cases b <;> fin_cases b' <;> simp [P, CStarMatrix.star_apply]
  have hP_eq : CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm P ⊗ₖ
      (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) +
      dualChoiContraction approxGHZState R = 0 := by
    ext ⟨b, b', c⟩ ⟨b₁, b₁', c₁⟩
    rw [CStarMatrix.add_apply, CStarMatrix.ofMatrix_apply, Matrix.kronecker_apply,
      CStarMatrix.ofMatrix_symm_apply, dualChoiContraction_apply, CStarMatrix.zero_apply]
    by_cases hbc : (b', c) = (b₁', c₁)
    · rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
      simp only [P, CStarMatrix.smul_apply, smul_eq_mul, CStarMatrix.one_apply, Matrix.one_apply,
        ↓reduceIte, mul_one, partialTraceC_apply, Fin.sum_univ_two, approxGHZState_def,
        CStarMatrix.ofMatrix_apply, Matrix.of_apply, R, Matrix.add_apply, Matrix.smul_apply,
        Complex.real_smul, ghzVec_mul_conjTranspose_apply, Doff, Matrix.diagonal_apply]
      fin_cases b <;> fin_cases b₁ <;> fin_cases b' <;> fin_cases c <;> norm_num
    · have hzero : dualChoiContraction approxGHZState R (b, (b', c)) (b₁, (b₁', c₁)) = 0 := by
        rw [dualChoiContraction_apply]
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun a' _ ↦ ?_
        have hne : (a, (b', c)) ≠ (a', (b₁', c₁)) := fun h ↦ hbc (congrArg Prod.snd h)
        simp only [R, CStarMatrix.ofMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
          Complex.real_smul, ghzVec_mul_conjTranspose_apply, Doff, Matrix.diagonal_apply, hne,
          ↓reduceIte, mul_zero, add_zero]
        fin_cases a <;> fin_cases a'
        · fin_cases b' <;> fin_cases c <;> fin_cases b₁' <;> fin_cases c₁ <;> simp_all
        · simp [partialTraceC_apply, approxGHZState_def, Fin.sum_univ_two]
        · simp [partialTraceC_apply, approxGHZState_def, Fin.sum_univ_two]
        · fin_cases b' <;> fin_cases c <;> fin_cases b₁' <;> fin_cases c₁ <;> simp_all
      rw [dualChoiContraction_apply] at hzero
      rw [hzero, add_zero]
      simp [hbc]
  have hdual : ApproxDualFeasible approxGHZState R P :=
    (approxDualFeasible_iff approxGHZState R P).mpr ⟨hR_nonneg, hR_le_one, hP_sa, hP_eq⟩
  have hobj : (CStarMatrix.trace P).re + (CStarMatrix.trace (R * approxGHZState)).re = 1 / 2 := by
    have htrP : (CStarMatrix.trace P).re = -1 / 2 := by
      simp [P, CStarMatrix.trace_smul, CStarMatrix.trace_one, Fintype.card_fin]
      norm_num
    have htrRρ : CStarMatrix.trace (R * approxGHZState) = 1 := by
      rw [CStarMatrix.trace_def, Matrix.trace]
      simp_rw [Matrix.diag_apply, CStarMatrix.ofMatrix_symm_mul, Matrix.mul_apply]
      simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [R, approxGHZState_def, Equiv.symm_apply_apply, Matrix.add_apply,
        Matrix.smul_apply, Complex.real_smul, ghzVec_mul_conjTranspose_apply, Doff,
        Matrix.diagonal_apply, Matrix.of_apply]
      norm_num
    rw [htrP, htrRρ, Complex.one_re]
    norm_num
  have hle_opt : (CStarMatrix.trace P).re + (CStarMatrix.trace (R * approxGHZState)).re ≤
      approxPrimalOpt approxGHZState := by
    let J₀ : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
      CStarMatrix.ofMatrix (Matrix.diagonal fun _ ↦ (1 / 4 : ℂ))
    let S₀ : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
      approxGHZState + CStarMatrix.ofMatrix (Matrix.diagonal fun _ ↦ (1 / 8 : ℂ))
    have hS₀_nonneg : 0 ≤ S₀ := by
      rw [CStarMatrix.nonneg_iff_posSemidef]
      have hadd : CStarMatrix.ofMatrix.symm S₀ =
          CStarMatrix.ofMatrix.symm approxGHZState + Matrix.diagonal fun _ ↦ (1 / 8 : ℂ) := by
        ext p q; simp [S₀]
      rw [hadd]
      refine (CStarMatrix.nonneg_iff_posSemidef.mp approxGHZState_isDensityMatrix.nonneg).add ?_
      rw [Matrix.posSemidef_diagonal_iff]
      intro _; rw [Complex.nonneg_iff]; norm_num
    have hJ₀_sa : IsSelfAdjoint J₀ := by
      rw [isSelfAdjoint_iff]
      ext p q
      simp only [J₀, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply,
        eq_comm]
      split_ifs <;> norm_num
    have hJ₀_pt : CStarMatrix.partialTraceRightLinearMap (Fin 2) (Fin 2 × Fin 2) J₀ = 1 := by
      ext b b'
      rw [CStarMatrix.partialTraceRightLinearMap_apply]
      simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      fin_cases b <;> fin_cases b' <;> simp [J₀] <;> norm_num
    have hchoi_J₀ : choiRecoveryAction approxGHZState J₀ =
        CStarMatrix.ofMatrix (Matrix.diagonal fun _ ↦ (1 / 8 : ℂ)) := by
      ext ⟨a, b', c⟩ ⟨a', b₁', c₁⟩
      rw [choiRecoveryAction_apply, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply]
      simp only [Fin.sum_univ_two, partialTraceC_apply, approxGHZState_def, J₀]
      fin_cases a <;> fin_cases b' <;> fin_cases c <;>
        fin_cases a' <;> fin_cases b₁' <;> fin_cases c₁ <;> norm_num
    have hSA₀ : 0 ≤ S₀ - (approxGHZState - choiRecoveryAction approxGHZState J₀) := by
      rw [hchoi_J₀, CStarMatrix.nonneg_iff_posSemidef]
      have hdiff : CStarMatrix.ofMatrix.symm
          (S₀ - (approxGHZState - CStarMatrix.ofMatrix (Matrix.diagonal fun _ ↦ (1 / 8 : ℂ)))) =
          Matrix.diagonal fun _ ↦ (1 / 4 : ℂ) := by
        ext p q
        simp only [S₀, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sub_apply,
          CStarMatrix.add_apply, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply]
        split_ifs <;> norm_num
      rw [hdiff, Matrix.posSemidef_diagonal_iff]
      intro _; rw [Complex.nonneg_iff]; norm_num
    have hfeas₀ : ApproxPrimalFeasible approxGHZState S₀ J₀ :=
      (approxPrimalFeasible_iff approxGHZState S₀ J₀).mpr ⟨hS₀_nonneg, hJ₀_sa, hJ₀_pt, hSA₀⟩
    rw [approxPrimalOpt_def]
    refine le_csInf ⟨(CStarMatrix.trace S₀).re, S₀, J₀, hfeas₀, rfl⟩ ?_
    rintro _ ⟨S, J, hp, rfl⟩
    exact approxDual_weak_duality hp hdual
  have hprimal_eq := approxPrimalOpt_eq_half_approxVQMCDist approxGHZState_isDensityMatrix
  linarith

/-- On 3-qubit GHZ (`approxGHZState`), the exact approximate-VQMC trace-norm distance is `1`. -/
theorem approxVQMCDist_approxGHZState : approxVQMCDist approxGHZState = 1 :=
  le_antisymm approxVQMCDist_approxGHZState_le_one one_le_approxVQMCDist_approxGHZState

/-- On 3-qubit GHZ (`approxGHZState`), the corrected Eq. (62) SDP optimum is `1 / 2`
(half of `approxVQMCDist approxGHZState = 1`). -/
theorem approxPrimalOpt_approxGHZState : approxPrimalOpt approxGHZState = 1 / 2 := by
  rw [approxPrimalOpt_eq_half_approxVQMCDist approxGHZState_isDensityMatrix,
    approxVQMCDist_approxGHZState]

/-- **Factor-of-2 discrepancy witness**: on `approxGHZState`, `approxPrimalOpt` (`1 / 2`)
differs from `approxVQMCDist` (`1`), and also differs from `printedApproxPrimalOpt` (`0`). -/
theorem approxPrimalOpt_ne_approxVQMCDist_approxGHZState :
    approxPrimalOpt approxGHZState ≠ approxVQMCDist approxGHZState := by
  rw [approxPrimalOpt_approxGHZState, approxVQMCDist_approxGHZState]
  norm_num

/-- **Missing `S ≥ 0` strict discrepancy on 3-qubit GHZ**: the printed Eq. (62) primal optimum
(`0`) strictly underestimates the corrected SDP optimum (`1 / 2`). -/
theorem printedApproxPrimalOpt_ne_approxPrimalOpt_approxGHZState :
    printedApproxPrimalOpt approxGHZState ≠ approxPrimalOpt approxGHZState := by
  rw [printedApproxPrimalOpt_eq_zero approxGHZState_isDensityMatrix,
    approxPrimalOpt_approxGHZState]
  norm_num

/-- **Non-vacuity of the corrected factor-of-2 SDP identity**: there exists a genuine 3-qubit
density matrix (`approxGHZState`) with `0 < approxVQMCDist ρ` and
`approxPrimalOpt ρ = approxVQMCDist ρ / 2`. -/
theorem approxVQMCDist_factor_two_nonvacuous :
    ∃ ρ : CStarMatrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ,
      CStarMatrix.IsDensityMatrix ρ ∧ approxPrimalOpt ρ = approxVQMCDist ρ / 2 ∧
        0 < approxVQMCDist ρ :=
  ⟨approxGHZState, approxGHZState_isDensityMatrix,
    approxPrimalOpt_eq_half_approxVQMCDist approxGHZState_isDensityMatrix,
    by rw [approxVQMCDist_approxGHZState]; norm_num⟩

end GHZDiscrepancy

end Papers.arxiv_2312_02031
end
