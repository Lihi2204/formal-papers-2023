module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutian Tao, Eftychios Sifakis, "A Symmetric
   Multigrid-Preconditioned Krylov Subspace Solver for Stokes Equations", arXiv:2312.10615,
   https://arxiv.org/abs/2312.10615, DOI: https://doi.org/10.1016/j.camwa.2024.08.018. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10615.DiscreteDomain
public import Papers.arxiv_2312_10615.StationaryIteration
public import Papers.arxiv_2312_10615.DistributiveSmoother
public import Papers.arxiv_2312_10615.VankaSmoother
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Symmetric Multigrid V-Cycle Preconditioner and Multigrid-Preconditioned SQMR

This module formalizes the recursive multigrid V-cycle hierarchy, its closed-form preconditioner
operator from zero initial guess, the V-cycle symmetry theorem and its end-to-end Stokes
integrated-smoother instantiations, the Multigrid-Preconditioned SQMR (MG-SQMR) algorithm with its
Krylov subspace containment and quasi-residual identities, and a concrete two-level Stokes MAC
symmetry witness under standard Lean axioms.

## Main declarations

- **Recursive V-cycle hierarchy and preconditioner symmetry**:
  `VcycleHierarchy`, `vCycle`, `vCyclePrecondMatrix`, `vCycle_zero_init`,
  `VcycleHierarchy.IsSymmetricPrecond`, `VcycleHierarchy.isSymm_vCyclePrecondMatrix`, and
  end-to-end Stokes symmetry corollaries
  `VcycleHierarchy.isSymmetricPrecond_cons_penalty_additiveVanka`,
  `VcycleHierarchy.isSymm_vCyclePrecondMatrix_cons_penalty_additiveVanka`,
  `VcycleHierarchy.isSymmetricPrecond_cons_penalty_symMultVanka`, and
  `VcycleHierarchy.isSymmetricPrecond_cons_saddle_additiveVanka`.
- **Multigrid-Preconditioned SQMR**:
  `MgSqmrState`, `mgSqmrInit`, `mgSqmrStep`, `mgSqmrIter`, `mgSqmr_krylov_containment`,
  `mgSqmr_true_residual_rec`, and `mgSqmr_exact_of_quasi_residual_zero`.
- **Concrete two-level Stokes MAC witness**:
  `stokesTwoLevelCoarseInv`, `stokesTwoLevelFineMatrix`, `stokesTwoLevelSmoother`,
  `stokesTwoLevelRestrict`, `stokesTwoLevelProlong`, `stokesTwoLevelExample`,
  `stokesTwoLevelExample_isSymmetricPrecond`, and
  `stokesTwoLevelExample_vCyclePrecondMatrix_isSymm`.

## Source correspondence

- `MGPSQMR.tex` (`arXiv:2312.10615`):
  - Section 2, Algorithm 1 (`\label{alg:vcycle}`, lines 256–277): `VcycleHierarchy`, `vCycle`.
  - Section 3 (`\label{sec:smoother}`, lines 282–298): `vCyclePrecondMatrix`, `vCycle_zero_init`,
    `VcycleHierarchy.IsSymmetricPrecond`, and `VcycleHierarchy.isSymm_vCyclePrecondMatrix`.
  - Section 4 (`\label{sec: precond}`, lines 450–463) and Algorithm 4 (`\label{alg:mg-sqmr}`,
    lines 464–484): `MgSqmrState`, `mgSqmrInit`, `mgSqmrStep`, `mgSqmrIter`,
    `mgSqmr_krylov_containment`, `mgSqmr_true_residual_rec`, and
    `mgSqmr_exact_of_quasi_residual_zero`.
- Primary source identifier: `arXiv:2312.10615` (`v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_10615

open scoped Matrix

section VcyclePreconditioner

universe u v

/-- Recursive multigrid V-cycle hierarchy over a coefficient ring `R`, parameterized by the
index type of each grid level. -/
inductive VcycleHierarchy (R : Type v) : Type u → Type (max u v + 1)
  | /-- Coarsest grid level equipped with exact inverse operator `L₀_inv`. -/
    base {I₀ : Type u} [Fintype I₀] [DecidableEq I₀] (L₀_inv : Matrix I₀ I₀ R) :
      VcycleHierarchy R I₀
  | /-- Fine-to-coarse level transition with system matrix `L`, pre-smoother `S_pre`,
    post-smoother `S_post`, restriction `R_op`, prolongation `P_op`, and `coarse` hierarchy. -/
    cons {I_f I_c : Type u} [Fintype I_f] [DecidableEq I_f] [Fintype I_c] [DecidableEq I_c]
      (L : Matrix I_f I_f R) (S_pre S_post : Matrix I_f I_f R)
      (R_op : Matrix I_c I_f R) (P_op : Matrix I_f I_c R)
      (coarse : VcycleHierarchy R I_c) : VcycleHierarchy R I_f

/-- Recursive multigrid V-cycle procedure (`\label{alg:vcycle}`, lines 262–273): applies exact
inverse `L₀_inv` at the coarsest level, and otherwise executes pre-smoothing, residual
restriction, recursive coarse-grid V-cycle from zero initial guess, prolongation, coarse-grid
correction, and post-smoothing. -/
@[expose] def vCycle {R : Type v} [CommRing R] :
    ∀ {I : Type u}, VcycleHierarchy.{u} R I → (I → R) → (I → R) → (I → R)
  | _, @VcycleHierarchy.base _ _ _ _ L₀_inv, b, _ => L₀_inv *ᵥ b
  | _, @VcycleHierarchy.cons _ _ _ _ _ _ _ L S_pre S_post R_op P_op coarse, b, x₀ =>
    let x₁ := residualStep L S_pre b x₀
    let r := b - L *ᵥ x₁
    let r_c := R_op *ᵥ r
    let e_c := vCycle coarse r_c 0
    let e := P_op *ᵥ e_c
    let x₂ := x₁ + e
    residualStep L S_post b x₂

/-- Evaluation of `vCycle` at the coarsest level `.base L₀_inv`. -/
@[simp]
theorem vCycle_base {R : Type v} [CommRing R] {I₀ : Type u} [Fintype I₀] [DecidableEq I₀]
    (L₀_inv : Matrix I₀ I₀ R) (b x₀ : I₀ → R) :
    vCycle (.base L₀_inv) b x₀ = L₀_inv *ᵥ b :=
  rfl

/-- Evaluation of `vCycle` at a recursive level `.cons L S_pre S_post R_op P_op coarse`. -/
theorem vCycle_cons {R : Type v} [CommRing R] {I_f I_c : Type u}
    [Fintype I_f] [DecidableEq I_f] [Fintype I_c] [DecidableEq I_c]
    (L S_pre S_post : Matrix I_f I_f R) (R_op : Matrix I_c I_f R) (P_op : Matrix I_f I_c R)
    (coarse : VcycleHierarchy.{u} R I_c) (b x₀ : I_f → R) :
    vCycle (.cons L S_pre S_post R_op P_op coarse) b x₀ =
      residualStep L S_post b
        (residualStep L S_pre b x₀ +
          P_op *ᵥ vCycle coarse (R_op *ᵥ (b - L *ᵥ residualStep L S_pre b x₀)) 0) :=
  rfl

/-- Effective linear preconditioner matrix `W†` induced by a recursive multigrid V-cycle starting
from zero initial guess. -/
@[expose] def vCyclePrecondMatrix {R : Type v} [CommRing R] :
    ∀ {I : Type u}, VcycleHierarchy.{u} R I → Matrix I I R
  | _, @VcycleHierarchy.base _ _ _ _ L₀_inv => L₀_inv
  | _, @VcycleHierarchy.cons _ _ _ _ _ _ _ L S_pre S_post R_op P_op coarse =>
    S_post + (1 - S_post * L) *
      (S_pre + P_op * vCyclePrecondMatrix coarse * R_op * (1 - L * S_pre))

/-- Evaluation of `vCyclePrecondMatrix` at the coarsest level `.base L₀_inv`. -/
@[simp]
theorem vCyclePrecondMatrix_base {R : Type v} [CommRing R] {I₀ : Type u}
    [Fintype I₀] [DecidableEq I₀] (L₀_inv : Matrix I₀ I₀ R) :
    vCyclePrecondMatrix (.base L₀_inv) = L₀_inv :=
  rfl

/-- Evaluation of `vCyclePrecondMatrix` at a recursive level `.cons`. -/
@[simp]
theorem vCyclePrecondMatrix_cons {R : Type v} [CommRing R] {I_f I_c : Type u}
    [Fintype I_f] [DecidableEq I_f] [Fintype I_c] [DecidableEq I_c]
    (L S_pre S_post : Matrix I_f I_f R) (R_op : Matrix I_c I_f R) (P_op : Matrix I_f I_c R)
    (coarse : VcycleHierarchy.{u} R I_c) :
    vCyclePrecondMatrix (.cons L S_pre S_post R_op P_op coarse) =
      S_post + (1 - S_post * L) *
        (S_pre + P_op * vCyclePrecondMatrix coarse * R_op * (1 - L * S_pre)) :=
  rfl

/-- Executing a recursive V-cycle from zero initial guess `x₀ = 0` coincides with matrix-vector
multiplication by `vCyclePrecondMatrix H` (`\label{sec:smoother}`, line 285). -/
theorem vCycle_zero_init {R : Type v} [CommRing R] {I : Type u} [instI : Fintype I]
    (H : VcycleHierarchy.{u} R I) (b : I → R) :
    vCycle H b 0 = vCyclePrecondMatrix H *ᵥ b := by
  revert instI
  induction H with
  | @base I₀ inst₀ _ L₀_inv =>
    intro instI
    rw [Subsingleton.elim instI inst₀]
    rfl
  | @cons I_f I_c inst_f _ inst_c _ L S_pre S_post R_op P_op coarse ih =>
    intro instI
    cases Subsingleton.elim instI inst_f
    rw [vCycle_cons, vCyclePrecondMatrix_cons, ih (instI := inst_c)]
    have hx₁ : residualStep L S_pre b 0 = S_pre *ᵥ b := by
      rw [residualStep_apply, Matrix.mulVec_zero, sub_zero, zero_add]
    have hr : b - L *ᵥ (S_pre *ᵥ b) = (1 - L * S_pre) *ᵥ b := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    have hx₂ :
        S_pre *ᵥ b + P_op *ᵥ (vCyclePrecondMatrix coarse *ᵥ (R_op *ᵥ ((1 - L * S_pre) *ᵥ b))) =
          (S_pre + P_op * vCyclePrecondMatrix coarse * R_op * (1 - L * S_pre)) *ᵥ b := by
      rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, Matrix.mul_assoc]
    rw [hx₁, hr, hx₂, residualStep_eq_affineIter_one, Matrix.mulVec_mulVec, add_comm,
      ← Matrix.add_mulVec]

/-- Structural symmetry conditions on a V-cycle hierarchy (Section 3, lines 285–298):
the coarsest inverse is symmetric, and at every level the operator `L` is symmetric, post- and
pre-smoothers are transposes (`S_post = S_preᵀ`), and prolongation is a scalar multiple of
transposed restriction (`P_op = c • R_opᵀ`). -/
@[expose] def VcycleHierarchy.IsSymmetricPrecond {R : Type v} [CommRing R] :
    ∀ {I : Type u}, VcycleHierarchy.{u} R I → Prop
  | _, @VcycleHierarchy.base _ _ _ _ L₀_inv => L₀_inv.IsSymm
  | _, @VcycleHierarchy.cons _ _ _ _ _ _ _ L S_pre S_post R_op P_op coarse =>
    L.IsSymm ∧ S_post = S_preᵀ ∧ (∃ c : R, P_op = c • R_opᵀ) ∧ coarse.IsSymmetricPrecond

/-- Characterization of `IsSymmetricPrecond` on a `.base` level. -/
@[simp]
theorem VcycleHierarchy.isSymmetricPrecond_base_iff {R : Type*} [CommRing R] {I₀ : Type u}
    [Fintype I₀] [DecidableEq I₀] (L₀_inv : Matrix I₀ I₀ R) :
    (VcycleHierarchy.base L₀_inv).IsSymmetricPrecond ↔ L₀_inv.IsSymm :=
  Iff.rfl

/-- Characterization of `IsSymmetricPrecond` on a `.cons` level. -/
@[simp]
theorem VcycleHierarchy.isSymmetricPrecond_cons_iff {R : Type*} [CommRing R] {I_f I_c : Type u}
    [Fintype I_f] [DecidableEq I_f] [Fintype I_c] [DecidableEq I_c]
    (L S_pre S_post : Matrix I_f I_f R) (R_op : Matrix I_c I_f R) (P_op : Matrix I_f I_c R)
    (coarse : VcycleHierarchy.{u} R I_c) :
    (VcycleHierarchy.cons L S_pre S_post R_op P_op coarse).IsSymmetricPrecond ↔
      L.IsSymm ∧ S_post = S_preᵀ ∧ (∃ c : R, P_op = c • R_opᵀ) ∧ coarse.IsSymmetricPrecond :=
  Iff.rfl

/-- Symmetry of the V-cycle preconditioner matrix `vCyclePrecondMatrix H` under
`H.IsSymmetricPrecond` (Section 3, lines 285–298). -/
theorem VcycleHierarchy.isSymm_vCyclePrecondMatrix {R : Type*} [CommRing R] {I : Type u}
    {H : VcycleHierarchy.{u} R I} (hH : H.IsSymmetricPrecond) :
    (vCyclePrecondMatrix H).IsSymm := by
  induction H with
  | base L₀_inv =>
    exact (VcycleHierarchy.isSymmetricPrecond_base_iff L₀_inv).mp hH
  | cons L S_pre S_post R_op P_op coarse ih =>
    rcases hH with ⟨hL, hS, ⟨c, hP⟩, hCoarse⟩
    have hWc : (vCyclePrecondMatrix coarse).IsSymm := ih hCoarse
    rw [vCyclePrecondMatrix_cons, hS, hP]
    have hdecomp :
        S_preᵀ + (1 - S_preᵀ * L) *
            (S_pre + (c • R_opᵀ) * vCyclePrecondMatrix coarse * R_op * (1 - L * S_pre)) =
          symmetrizedOperator L S_pre S_preᵀ +
            c • ((1 - S_preᵀ * L) * R_opᵀ * vCyclePrecondMatrix coarse *
              R_op * (1 - L * S_pre)) := by
      rw [symmetrizedOperator_apply, Matrix.mul_add, sub_mul, one_mul, Matrix.mul_assoc]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      abel
    rw [hdecomp]
    refine (isSymm_symmetrizedOperator hL).add (Matrix.IsSymm.smul ?_ c)
    change ((1 - S_preᵀ * L) * R_opᵀ * vCyclePrecondMatrix coarse * R_op * (1 - L * S_pre))ᵀ =
      (1 - S_preᵀ * L) * R_opᵀ * vCyclePrecondMatrix coarse * R_op * (1 - L * S_pre)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hL.eq,
      Matrix.transpose_transpose, hWc.eq, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_mul, hL.eq, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]

private theorem isSymm_submatrix_equiv {I J R : Type*}
    {M : Matrix J J R} (hM : M.IsSymm) (e : I ≃ J) :
    (M.submatrix e e).IsSymm := by
  ext i k
  simp [hM.apply]

private theorem isSymm_blocks_diag {I₁ I₂ R : Type*}
    {L₁₁ : Matrix I₁ I₁ R} {L₁₂ : Matrix I₁ I₂ R}
    {L₂₁ : Matrix I₂ I₁ R} {L₂₂ : Matrix I₂ I₂ R}
    (hL : (Matrix.fromBlocks L₁₁ L₁₂ L₂₁ L₂₂).IsSymm) :
    L₁₁.IsSymm ∧ L₂₂.IsSymm := by
  have hLblocks :
      Matrix.fromBlocks L₁₁ᵀ L₂₁ᵀ L₁₂ᵀ L₂₂ᵀ = Matrix.fromBlocks L₁₁ L₁₂ L₂₁ L₂₂ := by
    rw [← Matrix.fromBlocks_transpose]
    exact hL.eq
  rcases Matrix.fromBlocks_inj.mp hLblocks with ⟨hL₁₁, _, _, hL₂₂⟩
  exact ⟨hL₁₁, hL₂₂⟩

/-- End-to-end Stokes V-cycle symmetry corollary with penalty-regularized Stokes operator
`penaltyStokesMatrix A B γ` reordered along $V_1 \sqcup V_2$, integrated smoother using
additive Vanka on $V_1$ and symmetric DGS on $V_2$, and `P_op = c • R_opᵀ`. -/
theorem VcycleHierarchy.isSymmetricPrecond_cons_penalty_additiveVanka
    {U P I₁ I₂ I_c R : Type u} [DecidableEq P]
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [Fintype I_c] [DecidableEq I_c]
    [CommRing R]
    {A : Matrix U U R} (hA : A.IsSymm) (B : Matrix P U R) (γ : R)
    (e : I₁ ⊕ I₂ ≃ U ⊕ P)
    {L₁₁ : Matrix I₁ I₁ R} {L₁₂ : Matrix I₁ I₂ R}
    {L₂₁ : Matrix I₂ I₁ R} {L₂₂ : Matrix I₂ I₂ R}
    (hpart : (penaltyStokesMatrix A B γ).submatrix e e = Matrix.fromBlocks L₁₁ L₁₂ L₂₁ L₂₂)
    {ι : Type*} [Fintype ι] {J : ι → Type*} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (C_vanka : ∀ i, Matrix (J i) I₁ R) (n₁ : ℕ)
    (M_dgs Gtilde : Matrix I₂ I₂ R) (n₂ : ℕ)
    (R_op : Matrix I_c (I₁ ⊕ I₂) R) (P_op : Matrix (I₁ ⊕ I₂) I_c R) (c : R)
    (hPR : P_op = c • R_opᵀ)
    {coarse : VcycleHierarchy.{u} R I_c} (hCoarse : coarse.IsSymmetricPrecond) :
    let L := Matrix.fromBlocks L₁₁ L₁₂ L₂₁ L₂₂
    let S := integratedSmoothOp L₁₁ L₁₂ L₂₁ L₂₂
      (additiveVankaOp L₁₁ C_vanka) n₁ (symDgsSingleStepOp L₂₂ M_dgs Gtilde) n₂
    (VcycleHierarchy.cons L S S R_op P_op coarse).IsSymmetricPrecond := by
  dsimp only
  have hL : (Matrix.fromBlocks L₁₁ L₁₂ L₂₁ L₂₂).IsSymm := by
    rw [← hpart]
    exact isSymm_submatrix_equiv (isSymm_penaltyStokesMatrix hA B γ) e
  obtain ⟨hL₁₁, hL₂₂⟩ := isSymm_blocks_diag hL
  have hS :
      (integratedSmoothOp L₁₁ L₁₂ L₂₁ L₂₂
        (additiveVankaOp L₁₁ C_vanka) n₁ (symDgsSingleStepOp L₂₂ M_dgs Gtilde) n₂).IsSymm :=
    isSymm_integratedSmoothOp hL
      (isSymm_additiveVankaOp hL₁₁ C_vanka) n₁
      (isSymm_symDgsSingleStepOp hL₂₂) n₂
  exact ⟨hL, hS.eq.symm, ⟨c, hPR⟩, hCoarse⟩

/-- Symmetry of `vCyclePrecondMatrix` for the penalty-regularized Stokes V-cycle with integrated
additive Vanka and symmetric DGS smoother. -/
theorem VcycleHierarchy.isSymm_vCyclePrecondMatrix_cons_penalty_additiveVanka
    {U P I₁ I₂ I_c R : Type u} [DecidableEq P]
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [Fintype I_c] [DecidableEq I_c]
    [CommRing R]
    {A : Matrix U U R} (hA : A.IsSymm) (B : Matrix P U R) (γ : R)
    (e : I₁ ⊕ I₂ ≃ U ⊕ P)
    {L₁₁ : Matrix I₁ I₁ R} {L₁₂ : Matrix I₁ I₂ R}
    {L₂₁ : Matrix I₂ I₁ R} {L₂₂ : Matrix I₂ I₂ R}
    (hpart : (penaltyStokesMatrix A B γ).submatrix e e = Matrix.fromBlocks L₁₁ L₁₂ L₂₁ L₂₂)
    {ι : Type*} [Fintype ι] {J : ι → Type*} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (C_vanka : ∀ i, Matrix (J i) I₁ R) (n₁ : ℕ)
    (M_dgs Gtilde : Matrix I₂ I₂ R) (n₂ : ℕ)
    (R_op : Matrix I_c (I₁ ⊕ I₂) R) (P_op : Matrix (I₁ ⊕ I₂) I_c R) (c : R)
    (hPR : P_op = c • R_opᵀ)
    {coarse : VcycleHierarchy.{u} R I_c} (hCoarse : coarse.IsSymmetricPrecond) :
    let L := Matrix.fromBlocks L₁₁ L₁₂ L₂₁ L₂₂
    let S := integratedSmoothOp L₁₁ L₁₂ L₂₁ L₂₂
      (additiveVankaOp L₁₁ C_vanka) n₁ (symDgsSingleStepOp L₂₂ M_dgs Gtilde) n₂
    (vCyclePrecondMatrix (VcycleHierarchy.cons L S S R_op P_op coarse)).IsSymm :=
  VcycleHierarchy.isSymm_vCyclePrecondMatrix
    (VcycleHierarchy.isSymmetricPrecond_cons_penalty_additiveVanka
      hA B γ e hpart C_vanka n₁ M_dgs Gtilde n₂ R_op P_op c hPR hCoarse)

/-- End-to-end Stokes V-cycle symmetry corollary with penalty-regularized Stokes operator
`penaltyStokesMatrix A B γ` reordered along $V_1 \sqcup V_2$, integrated smoother using
symmetric multiplicative Vanka on $V_1$ and symmetric DGS on $V_2$, and `P_op = c • R_opᵀ`. -/
theorem VcycleHierarchy.isSymmetricPrecond_cons_penalty_symMultVanka
    {U P I₁ I₂ I_c R : Type u} [DecidableEq P]
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [Fintype I_c] [DecidableEq I_c]
    [CommRing R]
    {A : Matrix U U R} (hA : A.IsSymm) (B : Matrix P U R) (γ : R)
    (e : I₁ ⊕ I₂ ≃ U ⊕ P)
    {L₁₁ : Matrix I₁ I₁ R} {L₁₂ : Matrix I₁ I₂ R}
    {L₂₁ : Matrix I₂ I₁ R} {L₂₂ : Matrix I₂ I₂ R}
    (hpart : (penaltyStokesMatrix A B γ).submatrix e e = Matrix.fromBlocks L₁₁ L₁₂ L₂₁ L₂₂)
    (ops : List (Matrix I₁ I₁ R)) (hops : ∀ K ∈ ops, K.IsSymm) (n₁ : ℕ)
    (M_dgs Gtilde : Matrix I₂ I₂ R) (n₂ : ℕ)
    (R_op : Matrix I_c (I₁ ⊕ I₂) R) (P_op : Matrix (I₁ ⊕ I₂) I_c R) (c : R)
    (hPR : P_op = c • R_opᵀ)
    {coarse : VcycleHierarchy.{u} R I_c} (hCoarse : coarse.IsSymmetricPrecond) :
    let L := Matrix.fromBlocks L₁₁ L₁₂ L₂₁ L₂₂
    let S := integratedSmoothOp L₁₁ L₁₂ L₂₁ L₂₂
      (symMultVankaSingleStepOp L₁₁ ops) n₁ (symDgsSingleStepOp L₂₂ M_dgs Gtilde) n₂
    (VcycleHierarchy.cons L S S R_op P_op coarse).IsSymmetricPrecond ∧
      (vCyclePrecondMatrix (VcycleHierarchy.cons L S S R_op P_op coarse)).IsSymm := by
  dsimp only
  have hL : (Matrix.fromBlocks L₁₁ L₁₂ L₂₁ L₂₂).IsSymm := by
    rw [← hpart]
    exact isSymm_submatrix_equiv (isSymm_penaltyStokesMatrix hA B γ) e
  obtain ⟨hL₁₁, hL₂₂⟩ := isSymm_blocks_diag hL
  have hS :
      (integratedSmoothOp L₁₁ L₁₂ L₂₁ L₂₂
        (symMultVankaSingleStepOp L₁₁ ops) n₁ (symDgsSingleStepOp L₂₂ M_dgs Gtilde) n₂).IsSymm :=
    isSymm_integratedSmoothOp hL
      (isSymm_symMultVankaSingleStepOp hL₁₁ hops) n₁
      (isSymm_symDgsSingleStepOp hL₂₂) n₂
  have hSym :
      (VcycleHierarchy.cons (Matrix.fromBlocks L₁₁ L₁₂ L₂₁ L₂₂)
        (integratedSmoothOp L₁₁ L₁₂ L₂₁ L₂₂
          (symMultVankaSingleStepOp L₁₁ ops) n₁ (symDgsSingleStepOp L₂₂ M_dgs Gtilde) n₂)
        (integratedSmoothOp L₁₁ L₁₂ L₂₁ L₂₂
          (symMultVankaSingleStepOp L₁₁ ops) n₁ (symDgsSingleStepOp L₂₂ M_dgs Gtilde) n₂)
        R_op P_op coarse).IsSymmetricPrecond :=
    ⟨hL, hS.eq.symm, ⟨c, hPR⟩, hCoarse⟩
  exact ⟨hSym, VcycleHierarchy.isSymm_vCyclePrecondMatrix hSym⟩

/-- End-to-end Stokes V-cycle symmetry corollary with unpenalized saddle-point Stokes operator
`stokesSaddleMatrix A B` reordered along $V_1 \sqcup V_2$, integrated smoother using additive
Vanka on $V_1$ and symmetric DGS on $V_2$, and `P_op = c • R_opᵀ`. -/
theorem VcycleHierarchy.isSymmetricPrecond_cons_saddle_additiveVanka
    {U P I₁ I₂ I_c R : Type u}
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [Fintype I_c] [DecidableEq I_c]
    [CommRing R]
    {A : Matrix U U R} (hA : A.IsSymm) (B : Matrix P U R)
    (e : I₁ ⊕ I₂ ≃ U ⊕ P)
    {L₁₁ : Matrix I₁ I₁ R} {L₁₂ : Matrix I₁ I₂ R}
    {L₂₁ : Matrix I₂ I₁ R} {L₂₂ : Matrix I₂ I₂ R}
    (hpart : (stokesSaddleMatrix A B).submatrix e e = Matrix.fromBlocks L₁₁ L₁₂ L₂₁ L₂₂)
    {ι : Type*} [Fintype ι] {J : ι → Type*} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (C_vanka : ∀ i, Matrix (J i) I₁ R) (n₁ : ℕ)
    (M_dgs Gtilde : Matrix I₂ I₂ R) (n₂ : ℕ)
    (R_op : Matrix I_c (I₁ ⊕ I₂) R) (P_op : Matrix (I₁ ⊕ I₂) I_c R) (c : R)
    (hPR : P_op = c • R_opᵀ)
    {coarse : VcycleHierarchy.{u} R I_c} (hCoarse : coarse.IsSymmetricPrecond) :
    let L := Matrix.fromBlocks L₁₁ L₁₂ L₂₁ L₂₂
    let S := integratedSmoothOp L₁₁ L₁₂ L₂₁ L₂₂
      (additiveVankaOp L₁₁ C_vanka) n₁ (symDgsSingleStepOp L₂₂ M_dgs Gtilde) n₂
    (VcycleHierarchy.cons L S S R_op P_op coarse).IsSymmetricPrecond ∧
      (vCyclePrecondMatrix (VcycleHierarchy.cons L S S R_op P_op coarse)).IsSymm := by
  dsimp only
  have hL : (Matrix.fromBlocks L₁₁ L₁₂ L₂₁ L₂₂).IsSymm := by
    rw [← hpart]
    exact isSymm_submatrix_equiv (isSymm_stokesSaddleMatrix hA B) e
  obtain ⟨hL₁₁, hL₂₂⟩ := isSymm_blocks_diag hL
  have hS :
      (integratedSmoothOp L₁₁ L₁₂ L₂₁ L₂₂
        (additiveVankaOp L₁₁ C_vanka) n₁ (symDgsSingleStepOp L₂₂ M_dgs Gtilde) n₂).IsSymm :=
    isSymm_integratedSmoothOp hL
      (isSymm_additiveVankaOp hL₁₁ C_vanka) n₁
      (isSymm_symDgsSingleStepOp hL₂₂) n₂
  have hSym :
      (VcycleHierarchy.cons (Matrix.fromBlocks L₁₁ L₁₂ L₂₁ L₂₂)
        (integratedSmoothOp L₁₁ L₁₂ L₂₁ L₂₂
          (additiveVankaOp L₁₁ C_vanka) n₁ (symDgsSingleStepOp L₂₂ M_dgs Gtilde) n₂)
        (integratedSmoothOp L₁₁ L₁₂ L₂₁ L₂₂
          (additiveVankaOp L₁₁ C_vanka) n₁ (symDgsSingleStepOp L₂₂ M_dgs Gtilde) n₂)
        R_op P_op coarse).IsSymmetricPrecond :=
    ⟨hL, hS.eq.symm, ⟨c, hPR⟩, hCoarse⟩
  exact ⟨hSym, VcycleHierarchy.isSymm_vCyclePrecondMatrix hSym⟩

end VcyclePreconditioner

section MultigridSqmr

universe u

/-- Iterate state of Algorithm 4 (Multigrid-Preconditioned SQMR),
storing the current solution iterate `x`, quasi-residual `s`, search direction `q`,
accumulated correction `d`, and scalar recurrence parameters `τ`, `ν`, and `ρ`. -/
@[ext]
structure MgSqmrState (I : Type u) where
  /-- Current solution approximation `x_j`. -/
  x : I → ℝ
  /-- Current quasi-residual vector `s_j`. -/
  s : I → ℝ
  /-- Current preconditioned search direction `q_j`. -/
  q : I → ℝ
  /-- Current accumulated solution update `d_j`. -/
  d : I → ℝ
  /-- Quasi-residual norm scaling parameter `τ_j`. -/
  τ : ℝ
  /-- Quasi-residual step ratio `ν_j`. -/
  ν : ℝ
  /-- Preconditioned quasi-residual inner product `ρ_j`. -/
  ρ : ℝ

/-- Initialization step (`j = 0`, line 469) of Multigrid-Preconditioned SQMR
from initial guess `x₀` with V-cycle hierarchy `H_precond`. -/
@[expose] noncomputable def mgSqmrInit {I : Type u} [Fintype I]
    (L : Matrix I I ℝ) (H_precond : VcycleHierarchy.{u} ℝ I) (b x₀ : I → ℝ) : MgSqmrState I :=
  let s₀ := b - L *ᵥ x₀
  let t := vCycle H_precond s₀ 0
  { x := x₀
    s := s₀
    q := t
    d := 0
    τ := ‖WithLp.toLp 2 t‖
    ν := 0
    ρ := dotProduct s₀ t }

/-- Field-level evaluation lemmas for `mgSqmrInit`. -/
@[simp]
theorem mgSqmrInit_x {I : Type u} [Fintype I]
    (L : Matrix I I ℝ) (H_precond : VcycleHierarchy.{u} ℝ I) (b x₀ : I → ℝ) :
    (mgSqmrInit L H_precond b x₀).x = x₀ :=
  rfl

/-- Initial quasi-residual `(mgSqmrInit L H_precond b x₀).s = b - L *ᵥ x₀`. -/
@[simp]
theorem mgSqmrInit_s {I : Type u} [Fintype I]
    (L : Matrix I I ℝ) (H_precond : VcycleHierarchy.{u} ℝ I) (b x₀ : I → ℝ) :
    (mgSqmrInit L H_precond b x₀).s = b - L *ᵥ x₀ :=
  rfl

/-- Initial search direction
`(mgSqmrInit L H_precond b x₀).q = vCycle H_precond (b - L *ᵥ x₀) 0`. -/
@[simp]
theorem mgSqmrInit_q {I : Type u} [Fintype I]
    (L : Matrix I I ℝ) (H_precond : VcycleHierarchy.{u} ℝ I) (b x₀ : I → ℝ) :
    (mgSqmrInit L H_precond b x₀).q = vCycle H_precond (b - L *ᵥ x₀) 0 :=
  rfl

/-- Initial accumulated step `(mgSqmrInit L H_precond b x₀).d = 0`. -/
@[simp]
theorem mgSqmrInit_d {I : Type u} [Fintype I]
    (L : Matrix I I ℝ) (H_precond : VcycleHierarchy.{u} ℝ I) (b x₀ : I → ℝ) :
    (mgSqmrInit L H_precond b x₀).d = 0 :=
  rfl

/-- Initial scalar `τ₀ = ‖WithLp.toLp 2 (vCycle H_precond (b - L *ᵥ x₀) 0)‖`. -/
@[simp]
theorem mgSqmrInit_τ {I : Type u} [Fintype I]
    (L : Matrix I I ℝ) (H_precond : VcycleHierarchy.{u} ℝ I) (b x₀ : I → ℝ) :
    (mgSqmrInit L H_precond b x₀).τ = ‖WithLp.toLp 2 (vCycle H_precond (b - L *ᵥ x₀) 0)‖ :=
  rfl

/-- Initial scalar `ν₀ = 0`. -/
@[simp]
theorem mgSqmrInit_ν {I : Type u} [Fintype I]
    (L : Matrix I I ℝ) (H_precond : VcycleHierarchy.{u} ℝ I) (b x₀ : I → ℝ) :
    (mgSqmrInit L H_precond b x₀).ν = 0 :=
  rfl

/-- Initial scalar `ρ₀ = dotProduct (b - L *ᵥ x₀) (vCycle H_precond (b - L *ᵥ x₀) 0)`. -/
@[simp]
theorem mgSqmrInit_ρ {I : Type u} [Fintype I]
    (L : Matrix I I ℝ) (H_precond : VcycleHierarchy.{u} ℝ I) (b x₀ : I → ℝ) :
    (mgSqmrInit L H_precond b x₀).ρ =
      dotProduct (b - L *ᵥ x₀) (vCycle H_precond (b - L *ᵥ x₀) 0) :=
  rfl

/-- Single iteration step (`j - 1 ↦ j`, lines 472–478) of Multigrid-Preconditioned SQMR. -/
@[expose] noncomputable def mgSqmrStep {I : Type u} [Fintype I]
    (L : Matrix I I ℝ) (H_precond : VcycleHierarchy.{u} ℝ I) (st : MgSqmrState I) :
    MgSqmrState I :=
  let t₁ := L *ᵥ st.q
  let σ := dotProduct st.q t₁
  let α := st.ρ / σ
  let s' := st.s - α • t₁
  let t₂ := vCycle H_precond s' 0
  let ν' := ‖WithLp.toLp 2 t₂‖ / st.τ
  let c := 1 / Real.sqrt (1 + ν' ^ 2)
  let τ' := st.τ * ν' * c
  let d' := (c ^ 2 * st.ν ^ 2) • st.d + (c ^ 2 * α) • st.q
  let x' := st.x + d'
  let ρ' := dotProduct s' t₂
  let β := ρ' / st.ρ
  let q' := t₂ + β • st.q
  { x := x'
    s := s'
    q := q'
    d := d'
    τ := τ'
    ν := ν'
    ρ := ρ' }

/-- Quasi-residual update formula in `mgSqmrStep`. -/
@[simp]
theorem mgSqmrStep_s {I : Type u} [Fintype I]
    (L : Matrix I I ℝ) (H_precond : VcycleHierarchy.{u} ℝ I) (st : MgSqmrState I) :
    (mgSqmrStep L H_precond st).s =
      st.s - (st.ρ / dotProduct st.q (L *ᵥ st.q)) • (L *ᵥ st.q) :=
  rfl

/-- Scalar `ν` update formula in `mgSqmrStep`. -/
@[simp]
theorem mgSqmrStep_ν {I : Type u} [Fintype I]
    (L : Matrix I I ℝ) (H_precond : VcycleHierarchy.{u} ℝ I) (st : MgSqmrState I) :
    (mgSqmrStep L H_precond st).ν =
      ‖WithLp.toLp 2 (vCycle H_precond (mgSqmrStep L H_precond st).s 0)‖ / st.τ :=
  rfl

/-- Scalar `τ` update formula in `mgSqmrStep`. -/
@[simp]
theorem mgSqmrStep_τ {I : Type u} [Fintype I]
    (L : Matrix I I ℝ) (H_precond : VcycleHierarchy.{u} ℝ I) (st : MgSqmrState I) :
    (mgSqmrStep L H_precond st).τ =
      st.τ * (mgSqmrStep L H_precond st).ν *
        (1 / Real.sqrt (1 + (mgSqmrStep L H_precond st).ν ^ 2)) :=
  rfl

/-- Step direction `d` update formula in `mgSqmrStep`. -/
@[simp]
theorem mgSqmrStep_d {I : Type u} [Fintype I]
    (L : Matrix I I ℝ) (H_precond : VcycleHierarchy.{u} ℝ I) (st : MgSqmrState I) :
    (mgSqmrStep L H_precond st).d =
      ((1 / Real.sqrt (1 + (mgSqmrStep L H_precond st).ν ^ 2)) ^ 2 * st.ν ^ 2) • st.d +
        ((1 / Real.sqrt (1 + (mgSqmrStep L H_precond st).ν ^ 2)) ^ 2 *
          (st.ρ / dotProduct st.q (L *ᵥ st.q))) • st.q :=
  rfl

/-- Iterate `x` update formula in `mgSqmrStep`. -/
@[simp]
theorem mgSqmrStep_x {I : Type u} [Fintype I]
    (L : Matrix I I ℝ) (H_precond : VcycleHierarchy.{u} ℝ I) (st : MgSqmrState I) :
    (mgSqmrStep L H_precond st).x = st.x + (mgSqmrStep L H_precond st).d :=
  rfl

/-- Scalar `ρ` update formula in `mgSqmrStep`. -/
@[simp]
theorem mgSqmrStep_ρ {I : Type u} [Fintype I]
    (L : Matrix I I ℝ) (H_precond : VcycleHierarchy.{u} ℝ I) (st : MgSqmrState I) :
    (mgSqmrStep L H_precond st).ρ =
      dotProduct (mgSqmrStep L H_precond st).s
        (vCycle H_precond (mgSqmrStep L H_precond st).s 0) :=
  rfl

/-- Search direction `q` update formula in `mgSqmrStep`. -/
@[simp]
theorem mgSqmrStep_q {I : Type u} [Fintype I]
    (L : Matrix I I ℝ) (H_precond : VcycleHierarchy.{u} ℝ I) (st : MgSqmrState I) :
    (mgSqmrStep L H_precond st).q =
      vCycle H_precond (mgSqmrStep L H_precond st).s 0 +
        ((mgSqmrStep L H_precond st).ρ / st.ρ) • st.q :=
  rfl

/-- `j`-th iterate state of Multigrid-Preconditioned SQMR starting from
initial guess `x₀`. -/
@[expose] noncomputable def mgSqmrIter {I : Type u} [Fintype I]
    (L : Matrix I I ℝ) (H_precond : VcycleHierarchy.{u} ℝ I) (b x₀ : I → ℝ) :
    ℕ → MgSqmrState I
  | 0 => mgSqmrInit L H_precond b x₀
  | j + 1 => mgSqmrStep L H_precond (mgSqmrIter L H_precond b x₀ j)

/-- Zero-step evaluation of `mgSqmrIter`. -/
@[simp]
theorem mgSqmrIter_zero {I : Type u} [Fintype I]
    (L : Matrix I I ℝ) (H_precond : VcycleHierarchy.{u} ℝ I) (b x₀ : I → ℝ) :
    mgSqmrIter L H_precond b x₀ 0 = mgSqmrInit L H_precond b x₀ :=
  rfl

/-- Successor-step evaluation of `mgSqmrIter`. -/
@[simp]
theorem mgSqmrIter_succ {I : Type u} [Fintype I]
    (L : Matrix I I ℝ) (H_precond : VcycleHierarchy.{u} ℝ I) (b x₀ : I → ℝ) (j : ℕ) :
    mgSqmrIter L H_precond b x₀ (j + 1) =
      mgSqmrStep L H_precond (mgSqmrIter L H_precond b x₀ j) :=
  rfl

private theorem apply_mem_krylovSubspace_succ {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (f : Module.End R M) (v : M) {k : ℕ} {z : M}
    (hz : z ∈ f.krylovSubspace v k) :
    f z ∈ f.krylovSubspace v (k + 1) := by
  have hmap : (f.krylovSubspace v k).map f ≤ f.krylovSubspace v (k + 1) := by
    rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    change f ((f ^ j) v) ∈ f.krylovSubspace v (k + 1)
    have hpow : f ((f ^ j) v) = (f ^ (j + 1)) v := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hpow]
    exact f.pow_apply_mem_krylovSubspace v (Nat.succ_lt_succ hj)
  exact hmap (Submodule.mem_map_of_mem hz)

/-- **Krylov subspace containment for MG-SQMR**:
at every iteration `j`, the preconditioned search direction `q_j`, accumulated step `d_j`, and
iterate displacement `x_j - x₀` all lie in the order-`(j + 1)` left-preconditioned Krylov subspace
$\mathcal{K}_{j+1}(W^\dagger L, W^\dagger (b - L x_0))$. -/
theorem mgSqmr_krylov_containment {I : Type u} [Fintype I]
    (L : Matrix I I ℝ) (H_precond : VcycleHierarchy.{u} ℝ I) (b x₀ : I → ℝ) (j : ℕ) :
    let W := vCyclePrecondMatrix H_precond
    let f : Module.End ℝ (I → ℝ) := (W * L).mulVecLin
    let v₀ := W *ᵥ (b - L *ᵥ x₀)
    (mgSqmrIter L H_precond b x₀ j).q ∈ f.krylovSubspace v₀ (j + 1) ∧
      (mgSqmrIter L H_precond b x₀ j).d ∈ f.krylovSubspace v₀ (j + 1) ∧
      (mgSqmrIter L H_precond b x₀ j).x - x₀ ∈ f.krylovSubspace v₀ (j + 1) := by
  dsimp only
  set W := vCyclePrecondMatrix H_precond
  set f : Module.End ℝ (I → ℝ) := (W * L).mulVecLin
  set v₀ := W *ᵥ (b - L *ᵥ x₀)
  suffices hinv :
      ∀ k : ℕ,
        W *ᵥ (mgSqmrIter L H_precond b x₀ k).s ∈ f.krylovSubspace v₀ (k + 1) ∧
          (mgSqmrIter L H_precond b x₀ k).q ∈ f.krylovSubspace v₀ (k + 1) ∧
          (mgSqmrIter L H_precond b x₀ k).d ∈ f.krylovSubspace v₀ (k + 1) ∧
          (mgSqmrIter L H_precond b x₀ k).x - x₀ ∈ f.krylovSubspace v₀ (k + 1) by
    obtain ⟨_, hq, hd, hx⟩ := hinv j
    exact ⟨hq, hd, hx⟩
  intro k
  induction k with
  | zero =>
    have hv₀ : v₀ ∈ f.krylovSubspace v₀ 1 := f.mem_krylovSubspace_self (Nat.le_refl 1)
    have hq₀ : (mgSqmrIter L H_precond b x₀ 0).q = v₀ := by
      rw [mgSqmrIter_zero, mgSqmrInit_q, vCycle_zero_init]
    have hs₀ : W *ᵥ (mgSqmrIter L H_precond b x₀ 0).s = v₀ := by
      rw [mgSqmrIter_zero, mgSqmrInit_s]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs₀]
      exact hv₀
    · rw [hq₀]
      exact hv₀
    · rw [mgSqmrIter_zero, mgSqmrInit_d]
      exact Submodule.zero_mem _
    · rw [mgSqmrIter_zero, mgSqmrInit_x, sub_self]
      exact Submodule.zero_mem _
  | succ k ih =>
    obtain ⟨hs_k, hq_k, hd_k, hx_k⟩ := ih
    set st := mgSqmrIter L H_precond b x₀ k
    set st' := mgSqmrIter L H_precond b x₀ (k + 1)
    have hmono : f.krylovSubspace v₀ (k + 1) ≤ f.krylovSubspace v₀ (k + 2) :=
      f.krylovSubspace_mono v₀ (Nat.le_succ (k + 1))
    have hfq : f st.q ∈ f.krylovSubspace v₀ (k + 2) :=
      apply_mem_krylovSubspace_succ f v₀ hq_k
    have hs_next :
        W *ᵥ st'.s = W *ᵥ st.s - (st.ρ / dotProduct st.q (L *ᵥ st.q)) • f st.q := by
      change W *ᵥ (mgSqmrStep L H_precond st).s = _
      rw [mgSqmrStep_s, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      rfl
    have hs'_mem : W *ᵥ st'.s ∈ f.krylovSubspace v₀ (k + 2) := by
      rw [hs_next]
      exact Submodule.sub_mem _ (hmono hs_k) (Submodule.smul_mem _ _ hfq)
    have ht₂ : vCycle H_precond st'.s 0 = W *ᵥ st'.s :=
      vCycle_zero_init H_precond st'.s
    have hq'_mem : st'.q ∈ f.krylovSubspace v₀ (k + 2) := by
      change (mgSqmrStep L H_precond st).q ∈ f.krylovSubspace v₀ (k + 2)
      rw [mgSqmrStep_q, show (mgSqmrStep L H_precond st).s = st'.s from rfl, ht₂]
      exact Submodule.add_mem _ hs'_mem (Submodule.smul_mem _ _ (hmono hq_k))
    have hd'_mem : st'.d ∈ f.krylovSubspace v₀ (k + 2) := by
      change (mgSqmrStep L H_precond st).d ∈ f.krylovSubspace v₀ (k + 2)
      rw [mgSqmrStep_d]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (hmono hd_k))
        (Submodule.smul_mem _ _ (hmono hq_k))
    have hx'_mem : st'.x - x₀ ∈ f.krylovSubspace v₀ (k + 2) := by
      have hdiff : st'.x - x₀ = (st.x - x₀) + st'.d := by
        change (mgSqmrStep L H_precond st).x - x₀ = (st.x - x₀) + (mgSqmrStep L H_precond st).d
        rw [mgSqmrStep_x]
        abel
      rw [hdiff]
      exact Submodule.add_mem _ (hmono hx_k) hd'_mem
    exact ⟨hs'_mem, hq'_mem, hd'_mem, hx'_mem⟩

private theorem mgSqmr_residual_and_quasi_invariant {I : Type u} [Fintype I]
    (L : Matrix I I ℝ) (H_precond : VcycleHierarchy.{u} ℝ I) (b x₀ : I → ℝ) (j : ℕ) :
    let st := mgSqmrIter L H_precond b x₀ j
    let st' := mgSqmrIter L H_precond b x₀ (j + 1)
    let c := 1 / Real.sqrt (1 + st'.ν ^ 2)
    b - L *ᵥ st.x = st.s + (st.ν ^ 2) • (L *ᵥ st.d) ∧
      b - L *ᵥ st'.x = (1 - c ^ 2) • (b - L *ᵥ st.x) + c ^ 2 • st'.s := by
  induction j with
  | zero =>
    dsimp only
    set st := mgSqmrIter L H_precond b x₀ 0
    set st' := mgSqmrIter L H_precond b x₀ 1
    set c := 1 / Real.sqrt (1 + st'.ν ^ 2)
    have hbase : b - L *ᵥ st.x = st.s + (st.ν ^ 2) • (L *ᵥ st.d) := by
      simp [st]
    have hstep : b - L *ᵥ st'.x = (1 - c ^ 2) • (b - L *ᵥ st.x) + c ^ 2 • st'.s := by
      set α := st.ρ / dotProduct st.q (L *ᵥ st.q)
      have hLd' : L *ᵥ st'.d = (c ^ 2 * α) • (L *ᵥ st.q) := by
        have hd' : st'.d = (c ^ 2 * α) • st.q := by
          have hν0 : st.ν = 0 := rfl
          have hraw : st'.d = (c ^ 2 * st.ν ^ 2) • st.d + (c ^ 2 * α) • st.q := rfl
          rw [hraw, hν0]
          simp
        rw [hd', Matrix.mulVec_smul]
      have hs' : st'.s = st.s - α • (L *ᵥ st.q) := rfl
      have hres' : b - L *ᵥ st'.x = st.s - (c ^ 2 * α) • (L *ᵥ st.q) := by
        have hx' : st'.x = st.x + st'.d := rfl
        rw [hx', Matrix.mulVec_add, ← sub_sub, show b - L *ᵥ st.x = st.s by simp [st], hLd']
      rw [hres', show b - L *ᵥ st.x = st.s by simp [st], hs', smul_sub, ← mul_smul]
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    exact ⟨hbase, hstep⟩
  | succ j ih =>
    dsimp only at ih ⊢
    obtain ⟨hinv_j, hrec_j⟩ := ih
    set st₀ := mgSqmrIter L H_precond b x₀ j
    set st := mgSqmrIter L H_precond b x₀ (j + 1)
    set st' := mgSqmrIter L H_precond b x₀ (j + 2)
    set c₀ := 1 / Real.sqrt (1 + st.ν ^ 2)
    set c := 1 / Real.sqrt (1 + st'.ν ^ 2)
    have hpos₀ : 0 < 1 + st.ν ^ 2 := by positivity
    have hc₀_sq : c₀ ^ 2 = 1 / (1 + st.ν ^ 2) := by
      dsimp only [c₀]
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos₀)]
    have hc₀_ne : c₀ ^ 2 ≠ 0 := by
      rw [hc₀_sq]
      exact one_div_ne_zero (ne_of_gt hpos₀)
    have h1mc₀ : 1 - c₀ ^ 2 = c₀ ^ 2 * st.ν ^ 2 := by
      rw [hc₀_sq]
      field_simp [ne_of_gt hpos₀]
      ring
    have hinv_next : b - L *ᵥ st.x = st.s + (st.ν ^ 2) • (L *ᵥ st.d) := by
      have hres_diff : b - L *ᵥ st₀.x = (b - L *ᵥ st.x) + L *ᵥ st.d := by
        have hx : st.x = st₀.x + st.d := rfl
        rw [hx, Matrix.mulVec_add]
        abel
      have h1 :
          b - L *ᵥ st.x = (1 - c₀ ^ 2) • ((b - L *ᵥ st.x) + L *ᵥ st.d) + c₀ ^ 2 • st.s := by
        rw [← hres_diff]
        exact hrec_j
      ext i
      have hi := congr_fun h1 i
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, smul_eq_mul,
        h1mc₀, hc₀_sq] at hi
      field_simp [ne_of_gt hpos₀] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hrec_next : b - L *ᵥ st'.x = (1 - c ^ 2) • (b - L *ᵥ st.x) + c ^ 2 • st'.s := by
      set α := st.ρ / dotProduct st.q (L *ᵥ st.q)
      have hLd' : L *ᵥ st'.d = (c ^ 2 * st.ν ^ 2) • (L *ᵥ st.d) + (c ^ 2 * α) • (L *ᵥ st.q) := by
        have hd' : st'.d = (c ^ 2 * st.ν ^ 2) • st.d + (c ^ 2 * α) • st.q := rfl
        rw [hd', Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      have hs' : st'.s = st.s - α • (L *ᵥ st.q) := rfl
      have hres' : b - L *ᵥ st'.x = (b - L *ᵥ st.x) - L *ᵥ st'.d := by
        have hx' : st'.x = st.x + st'.d := rfl
        rw [hx', Matrix.mulVec_add]
        abel
      rw [hres', hLd', hs', hinv_next]
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    exact ⟨hinv_next, hrec_next⟩

/-- **True residual recurrence for MG-SQMR**: at step `j + 1` with Givens
cosine `c = 1 / √(1 + ν_{j+1}^2)`, the true residual `b - L *ᵥ x_{j+1}` is the convex combination
`(1 - c^2) • (b - L *ᵥ x_j) + c^2 • s_{j+1}`. -/
theorem mgSqmr_true_residual_rec {I : Type u} [Fintype I]
    (L : Matrix I I ℝ) (H_precond : VcycleHierarchy.{u} ℝ I) (b x₀ : I → ℝ) (j : ℕ) :
    let c := 1 / Real.sqrt (1 + (mgSqmrIter L H_precond b x₀ (j + 1)).ν ^ 2)
    b - L *ᵥ (mgSqmrIter L H_precond b x₀ (j + 1)).x =
      (1 - c ^ 2) • (b - L *ᵥ (mgSqmrIter L H_precond b x₀ j).x) +
        c ^ 2 • (mgSqmrIter L H_precond b x₀ (j + 1)).s :=
  (mgSqmr_residual_and_quasi_invariant L H_precond b x₀ j).2

/-- **Exact convergence upon quasi-residual vanishing**: if the
quasi-residual `s_{j+1}` vanishes at step `j + 1`, then `x_{j+1}` is an exact solution
`L *ᵥ x_{j+1} = b`. -/
theorem mgSqmr_exact_of_quasi_residual_zero {I : Type u} [Fintype I]
    (L : Matrix I I ℝ) (H_precond : VcycleHierarchy.{u} ℝ I) (b x₀ : I → ℝ) (j : ℕ)
    (hs : (mgSqmrIter L H_precond b x₀ (j + 1)).s = 0) :
    L *ᵥ (mgSqmrIter L H_precond b x₀ (j + 1)).x = b := by
  set st := mgSqmrIter L H_precond b x₀ j
  set st' := mgSqmrIter L H_precond b x₀ (j + 1)
  have ht₂ : vCycle H_precond st'.s 0 = 0 := by
    rw [hs, vCycle_zero_init, Matrix.mulVec_zero]
  have hν : st'.ν = 0 := by
    change (mgSqmrStep L H_precond st).ν = 0
    rw [mgSqmrStep_ν, show (mgSqmrStep L H_precond st).s = st'.s from rfl, ht₂]
    simp
  have hc : 1 / Real.sqrt (1 + st'.ν ^ 2) = 1 := by
    rw [hν]
    simp
  have hrec := mgSqmr_true_residual_rec L H_precond b x₀ j
  dsimp only at hrec
  change b - L *ᵥ st'.x =
    (1 - (1 / Real.sqrt (1 + st'.ν ^ 2)) ^ 2) • (b - L *ᵥ st.x) +
      (1 / Real.sqrt (1 + st'.ν ^ 2)) ^ 2 • st'.s at hrec
  rw [hc, hs] at hrec
  simp only [one_pow, sub_self, zero_smul, smul_zero, add_zero] at hrec
  exact (sub_eq_zero.mp hrec).symm

end MultigridSqmr

section ConcreteStokesTwoLevelWitness

/-- Coarse-level symmetric inverse matrix on `Fin 2 ⊕ Fin 1` (two coarse velocity DOFs and one
coarse pressure DOF) for the two-level Stokes MAC witness. -/
@[expose] noncomputable def stokesTwoLevelCoarseInv : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  penaltyStokesMatrix (2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (Matrix.of ![![1, -1]]) (1 / 4 : ℝ)

/-- Unapplied definitional equation for `stokesTwoLevelCoarseInv`. -/
theorem stokesTwoLevelCoarseInv_def :
    stokesTwoLevelCoarseInv =
      penaltyStokesMatrix (2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (Matrix.of ![![1, -1]]) (1 / 4 : ℝ) :=
  rfl

/-- Symmetry of `stokesTwoLevelCoarseInv`. -/
theorem isSymm_stokesTwoLevelCoarseInv : stokesTwoLevelCoarseInv.IsSymm :=
  isSymm_penaltyStokesMatrix (Matrix.IsSymm.smul Matrix.isSymm_one 2) _ _

/-- Fine-level discrete velocity stiffness matrix `A_f` (1D/2D staggered Laplacian stencil with
diagonal `4` and off-diagonal `-1`) on 4 fine velocity DOFs. -/
@[expose] def stokesTwoLevelVelA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![4, -1, 0, 0], ![-1, 4, -1, 0], ![0, -1, 4, -1], ![0, 0, -1, 4]]

/-- Unapplied definitional equation for `stokesTwoLevelVelA`. -/
theorem stokesTwoLevelVelA_def :
    stokesTwoLevelVelA =
      Matrix.of ![![4, -1, 0, 0], ![-1, 4, -1, 0], ![0, -1, 4, -1], ![0, 0, -1, 4]] :=
  rfl

/-- Symmetry of `stokesTwoLevelVelA`. -/
theorem isSymm_stokesTwoLevelVelA : stokesTwoLevelVelA.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stokesTwoLevelVelA]

/-- Fine-level discrete divergence matrix `B_f` mapping 4 fine face velocities to 2 fine cell
pressures. -/
@[expose] def stokesTwoLevelDivB : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![-1, 1, 0, 0], ![0, -1, 1, 0]]

/-- Unapplied definitional equation for `stokesTwoLevelDivB`. -/
theorem stokesTwoLevelDivB_def :
    stokesTwoLevelDivB = Matrix.of ![![-1, 1, 0, 0], ![0, -1, 1, 0]] :=
  rfl

/-- Partition equivalence `Fin 3 ⊕ Fin 3 ≃ Fin 4 ⊕ Fin 2` separating the three boundary-proximal
DOFs (`V₁`) from the three interior DOFs (`V₂`). -/
@[expose] def stokesTwoLevelPartitionEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 4 ⊕ Fin 2 where
  toFun
    | .inl 0 => .inl 0
    | .inl 1 => .inl 3
    | .inl 2 => .inr 0
    | .inr 0 => .inl 1
    | .inr 1 => .inl 2
    | .inr 2 => .inr 1
  invFun
    | .inl 0 => .inl 0
    | .inl 1 => .inr 0
    | .inl 2 => .inr 1
    | .inl 3 => .inl 1
    | .inr 0 => .inl 2
    | .inr 1 => .inr 2
  left_inv x := by
    rcases x with i | i <;> fin_cases i <;> rfl
  right_inv y := by
    rcases y with i | i <;> fin_cases i <;> rfl

/-- Partitioned fine-level penalty Stokes matrix (`γ = 1 / 16`) reordered along $V_1 \sqcup V_2$. -/
@[expose] noncomputable def stokesTwoLevelFineMatrix : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  (penaltyStokesMatrix stokesTwoLevelVelA stokesTwoLevelDivB (1 / 16 : ℝ)).submatrix
    stokesTwoLevelPartitionEquiv stokesTwoLevelPartitionEquiv

/-- Unapplied definitional equation for `stokesTwoLevelFineMatrix`. -/
theorem stokesTwoLevelFineMatrix_def :
    stokesTwoLevelFineMatrix =
      (penaltyStokesMatrix stokesTwoLevelVelA stokesTwoLevelDivB (1 / 16 : ℝ)).submatrix
        stokesTwoLevelPartitionEquiv stokesTwoLevelPartitionEquiv :=
  rfl

/-- Overlapping Vanka subdomain selection matrices on the boundary-proximal block $V_1$. -/
@[expose] def stokesTwoLevelVankaSel : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ
  | 0 => Matrix.of ![![1, 0, 0], ![0, 0, 1]]
  | 1 => Matrix.of ![![0, 1, 0], ![0, 0, 1]]

/-- Unapplied definitional equation for `stokesTwoLevelVankaSel`. -/
theorem stokesTwoLevelVankaSel_def :
    stokesTwoLevelVankaSel = fun
      | 0 => Matrix.of ![![1, 0, 0], ![0, 0, 1]]
      | 1 => Matrix.of ![![0, 1, 0], ![0, 0, 1]] :=
  rfl

/-- Right-distributive transformation matrix `M_dgs` on the interior block $V_2$. -/
@[expose] def stokesTwoLevelDgsM : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, -1], ![0, 1, 1], ![0, 0, 2]]

/-- Unapplied definitional equation for `stokesTwoLevelDgsM`. -/
theorem stokesTwoLevelDgsM_def :
    stokesTwoLevelDgsM = Matrix.of ![![1, 0, -1], ![0, 1, 1], ![0, 0, 2]] :=
  rfl

/-- Lower-triangular DGS factor `Gtilde` of `L₂₂ * M_dgs` on the interior block $V_2$. -/
@[expose] noncomputable def stokesTwoLevelDgsGtilde : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if j ≤ i then (stokesTwoLevelFineMatrix.toBlocks₂₂ * stokesTwoLevelDgsM) i j else 0

/-- Unapplied definitional equation for `stokesTwoLevelDgsGtilde`. -/
theorem stokesTwoLevelDgsGtilde_def :
    stokesTwoLevelDgsGtilde =
      Matrix.of fun i j ↦
        if j ≤ i then (stokesTwoLevelFineMatrix.toBlocks₂₂ * stokesTwoLevelDgsM) i j else 0 :=
  rfl

/-- Integrated boundary–interior smoother operator on the fine level combining additive Vanka
on $V_1$ and symmetric DGS on $V_2$. -/
@[expose] noncomputable def stokesTwoLevelSmoother : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  integratedSmoothOp
    stokesTwoLevelFineMatrix.toBlocks₁₁
    stokesTwoLevelFineMatrix.toBlocks₁₂
    stokesTwoLevelFineMatrix.toBlocks₂₁
    stokesTwoLevelFineMatrix.toBlocks₂₂
    (additiveVankaOp stokesTwoLevelFineMatrix.toBlocks₁₁ stokesTwoLevelVankaSel) 1
    (symDgsSingleStepOp stokesTwoLevelFineMatrix.toBlocks₂₂
      stokesTwoLevelDgsM stokesTwoLevelDgsGtilde) 1

/-- Unapplied definitional equation for `stokesTwoLevelSmoother`. -/
theorem stokesTwoLevelSmoother_def :
    stokesTwoLevelSmoother =
      integratedSmoothOp
        stokesTwoLevelFineMatrix.toBlocks₁₁
        stokesTwoLevelFineMatrix.toBlocks₁₂
        stokesTwoLevelFineMatrix.toBlocks₂₁
        stokesTwoLevelFineMatrix.toBlocks₂₂
        (additiveVankaOp stokesTwoLevelFineMatrix.toBlocks₁₁ stokesTwoLevelVankaSel) 1
        (symDgsSingleStepOp stokesTwoLevelFineMatrix.toBlocks₂₂
          stokesTwoLevelDgsM stokesTwoLevelDgsGtilde) 1 :=
  rfl

/-- Fine-to-coarse restriction matrix `R_op` mapping `(Fin 3 ⊕ Fin 3)` to `(Fin 2 ⊕ Fin 1)`. -/
@[expose] noncomputable def stokesTwoLevelRestrict : Matrix (Fin 2 ⊕ Fin 1) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks
    (Matrix.of ![![(1 / 4 : ℝ), 0, 0], ![0, (1 / 4 : ℝ), 0]])
    (Matrix.of ![![(1 / 4 : ℝ), 0, 0], ![0, (1 / 4 : ℝ), 0]])
    (Matrix.of ![![0, 0, (1 / 4 : ℝ)]])
    (Matrix.of ![![0, 0, (1 / 4 : ℝ)]])

/-- Unapplied definitional equation for `stokesTwoLevelRestrict`. -/
theorem stokesTwoLevelRestrict_def :
    stokesTwoLevelRestrict =
      Matrix.fromBlocks
        (Matrix.of ![![(1 / 4 : ℝ), 0, 0], ![0, (1 / 4 : ℝ), 0]])
        (Matrix.of ![![(1 / 4 : ℝ), 0, 0], ![0, (1 / 4 : ℝ), 0]])
        (Matrix.of ![![0, 0, (1 / 4 : ℝ)]])
        (Matrix.of ![![0, 0, (1 / 4 : ℝ)]]) :=
  rfl

/-- Coarse-to-fine prolongation matrix `P_op = 4 • R_opᵀ` matching the 2D MAC scaling `c = 4`
(Section 2, line 247). -/
@[expose] noncomputable def stokesTwoLevelProlong : Matrix (Fin 3 ⊕ Fin 3) (Fin 2 ⊕ Fin 1) ℝ :=
  (4 : ℝ) • stokesTwoLevelRestrictᵀ

/-- Unapplied definitional equation for `stokesTwoLevelProlong`. -/
theorem stokesTwoLevelProlong_def :
    stokesTwoLevelProlong = (4 : ℝ) • stokesTwoLevelRestrictᵀ :=
  rfl

/-- Concrete non-degenerate two-level Stokes MAC multigrid V-cycle hierarchy combining the
penalty-regularized Stokes system, integrated additive Vanka + symmetric DGS smoother,
2D-scaled restriction/prolongation `P_op = 4 • R_opᵀ`, and symmetric coarse solver. -/
@[expose] noncomputable def stokesTwoLevelExample : VcycleHierarchy.{0} ℝ (Fin 3 ⊕ Fin 3) :=
  .cons stokesTwoLevelFineMatrix stokesTwoLevelSmoother stokesTwoLevelSmoother
    stokesTwoLevelRestrict stokesTwoLevelProlong (.base stokesTwoLevelCoarseInv)

/-- Unapplied definitional equation for `stokesTwoLevelExample`. -/
theorem stokesTwoLevelExample_def :
    stokesTwoLevelExample =
      .cons stokesTwoLevelFineMatrix stokesTwoLevelSmoother stokesTwoLevelSmoother
        stokesTwoLevelRestrict stokesTwoLevelProlong (.base stokesTwoLevelCoarseInv) :=
  rfl

/-- Non-degeneracy of the fine Stokes operator, restriction operator, and coarse inverse in
`stokesTwoLevelExample`. -/
theorem stokesTwoLevelExample_nondegenerate :
    stokesTwoLevelFineMatrix ≠ 0 ∧
      stokesTwoLevelRestrict ≠ 0 ∧
      stokesTwoLevelCoarseInv ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h00 := congr_fun (congr_fun h (.inl 0)) (.inl 0)
    simp [stokesTwoLevelFineMatrix, stokesTwoLevelPartitionEquiv, stokesTwoLevelVelA] at h00
  · intro h
    have h00 := congr_fun (congr_fun h (.inl 0)) (.inl 0)
    simp [stokesTwoLevelRestrict] at h00
  · intro h
    have h00 := congr_fun (congr_fun h (.inl 0)) (.inl 0)
    simp [stokesTwoLevelCoarseInv, Matrix.ofNat_apply] at h00

/-- Verification of `IsSymmetricPrecond` for `stokesTwoLevelExample`. -/
theorem stokesTwoLevelExample_isSymmetricPrecond :
    stokesTwoLevelExample.IsSymmetricPrecond := by
  have hblocks :
      Matrix.fromBlocks
        stokesTwoLevelFineMatrix.toBlocks₁₁
        stokesTwoLevelFineMatrix.toBlocks₁₂
        stokesTwoLevelFineMatrix.toBlocks₂₁
        stokesTwoLevelFineMatrix.toBlocks₂₂ =
      stokesTwoLevelFineMatrix :=
    Matrix.fromBlocks_toBlocks stokesTwoLevelFineMatrix
  have hpart :
      (penaltyStokesMatrix stokesTwoLevelVelA stokesTwoLevelDivB (1 / 16 : ℝ)).submatrix
        stokesTwoLevelPartitionEquiv stokesTwoLevelPartitionEquiv =
      Matrix.fromBlocks
        stokesTwoLevelFineMatrix.toBlocks₁₁
        stokesTwoLevelFineMatrix.toBlocks₁₂
        stokesTwoLevelFineMatrix.toBlocks₂₁
        stokesTwoLevelFineMatrix.toBlocks₂₂ := by
    rw [hblocks]
    rfl
  have hmain :=
    VcycleHierarchy.isSymmetricPrecond_cons_penalty_additiveVanka
      isSymm_stokesTwoLevelVelA stokesTwoLevelDivB (1 / 16 : ℝ)
      stokesTwoLevelPartitionEquiv hpart
      stokesTwoLevelVankaSel 1
      stokesTwoLevelDgsM stokesTwoLevelDgsGtilde 1
      stokesTwoLevelRestrict stokesTwoLevelProlong (4 : ℝ)
      stokesTwoLevelProlong_def
      ((VcycleHierarchy.isSymmetricPrecond_base_iff stokesTwoLevelCoarseInv).mpr
        isSymm_stokesTwoLevelCoarseInv)
  dsimp only at hmain
  rw [hblocks] at hmain
  exact hmain

/-- Symmetry of the induced two-level multigrid preconditioner matrix
`vCyclePrecondMatrix stokesTwoLevelExample`. -/
theorem stokesTwoLevelExample_vCyclePrecondMatrix_isSymm :
    (vCyclePrecondMatrix stokesTwoLevelExample).IsSymm :=
  VcycleHierarchy.isSymm_vCyclePrecondMatrix stokesTwoLevelExample_isSymmetricPrecond

end ConcreteStokesTwoLevelWitness

end Papers.arxiv_2312_10615
