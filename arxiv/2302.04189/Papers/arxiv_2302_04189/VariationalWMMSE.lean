module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Yuanwei Liu, Zhaolin Wang,
   Xidong Mu, Jian Chen, "Physical Layer Security in Near-Field Communications",
   arXiv:2302.04189 (v1), https://arxiv.org/abs/2302.04189v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04189.SystemModel

import PaperLib.Analysis.Matrix.CongruenceDiag
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Stage-I WMMSE Variational Log-Determinant Reformulation and Auxiliary Block Subproblems

This module formalizes the WMMSE variational log-determinant reformulation (Lemma 1), the
four-block BCD problem (13), and the closed-form solutions for the receiver filter block
$\{\mathbf{U}\}$ (Subproblem 1) and weight matrix block $\{\mathbf{V}_{\mathrm{U}},
\mathbf{V}_{\mathrm{E}}\}$ (Subproblem 2) in Section III-A of *Physical Layer Security in
Near-Field Communications* (`arXiv:2302.04189v1`):

1. **MSE matrix function $\mathbb{F}(\mathbf{U}, \mathbf{W})$ and MMSE receiver filter
   $\mathbf{U}^*$**:
   - The MSE matrix $\mathbb{F}(\mathbf{U}, \mathbf{W}) = (\mathbf{I} -
     \mathbf{U}^H\mathbf{H}\mathbf{W})(\mathbf{I} - \mathbf{U}^H\mathbf{H}\mathbf{W})^H +
     \mathbf{U}^H\mathbf{U}$ (`mseMatrix`) and the linear MMSE receiver filter
     $\mathbf{U}^* = (\mathbf{I} +
     \mathbf{H}\mathbf{W}\mathbf{W}^H\mathbf{H}^H)^{-1}\mathbf{H}\mathbf{W}$
     (`optimalReceiverFilter`).
   - Exact quadratic completion of squares in $\mathbf{U}$ (`mseMatrix_eq_add_quad`), the Woodbury
     inverse identity $\mathbb{F}(\mathbf{U}^*, \mathbf{W}) = (\mathbf{I} +
     \mathbf{W}^H\mathbf{H}^H\mathbf{H}\mathbf{W})^{-1}$ (`mseMatrix_optimalReceiverFilter_mul`),
     unconditional positive-definiteness of $\mathbb{F}(\mathbf{U}, \mathbf{W})$ for all
     $\mathbf{U}, \mathbf{W}$ (`posDef_mseMatrix`), and the Sylvester determinant identity
     $\det(\mathbb{F}(\mathbf{U}^*, \mathbf{W})^{-1}) = \det(\mathbf{I} +
     \mathbf{H}\mathbf{W}\mathbf{W}^H\mathbf{H}^H)$.
2. **Variational log-determinant equalities (Lemma 1) and BCD Subproblems 1–2**:
   - The Fenchel-type log-determinant variational equality for $-\log\det(\mathbf{E})$ over
     positive-definite $\mathbf{V} \succ \mathbf{0}$ (`lemma1_part2_le`, `lemma1_part2_eval_inv`,
     `lemma1_part2_eq_iff`, `lemma1_part2_isMaxOn`), uniquely attained at $\mathbf{V} =
     \mathbf{E}^{-1}$.
   - Subproblem 1 with respect to $\mathbf{U}$ (`subproblem_U_le`, `subproblem_U_eq_iff`), uniquely
     minimizing $\Re\mathrm{Tr}(\mathbf{V}_{\mathrm{U}} \mathbb{F}_{\mathrm{U}}(\mathbf{U},
     \mathbf{W}_{\mathrm{FD}}))$ at $\mathbf{U}^*$.
   - The joint variational characterization of
     $\log\det(\mathbf{I} + \mathbf{H}\mathbf{W}\mathbf{W}^H\mathbf{H}^H)$ over
     $\mathbf{V} \succ \mathbf{0}$ and $\mathbf{U}$ (`lemma1_part1_le`,
     `lemma1_part1_eval_optimal`, `lemma1_part1_eq_iff`) and Subproblem 2 with respect to
     $\{\mathbf{V}_{\mathrm{U}}, \mathbf{V}_{\mathrm{E}}\}$ (`subproblem_VU_le`,
     `subproblem_VU_eq_iff`, `subproblem_VE_le`, `subproblem_VE_eq_iff`).
   - The reformulated four-block BCD objective (`bcdAuxObjective`) and its exact supremum equality
     with the unclipped secrecy rate (in nats).

## Main declarations

- **MSE matrix & MMSE filter**: `mseMatrix`, `optimalReceiverFilter`,
  `mseMatrix_eq_add_quad`, `mseMatrix_optimalReceiverFilter_mul`,
  `posDef_mseMatrix_optimalReceiverFilter`, `posDef_mseMatrix`,
  `det_inv_mseMatrix_optimalReceiverFilter`.
- **Variational log-det lemma & Subproblems 1–2**: `logDetVarObj`, `lemma1_part2_le`,
  `lemma1_part2_eval_inv`, `lemma1_part2_eq_iff`, `lemma1_part2_isMaxOn`, `subproblem_U_le`,
  `subproblem_U_eq_iff`, `lemma1_part1_le`, `lemma1_part1_eval_optimal`, `lemma1_part1_eq_iff`,
  `optimalWeightU`, `optimalWeightE`, `subproblem_VU_le`, `subproblem_VU_eq_iff`,
  `subproblem_VE_le`, `subproblem_VE_eq_iff`, `bcdAuxObjective`, `bcdAuxObjective_le_natSecrecy`,
  `bcdAuxObjective_eval_optimal`.

## Source correspondence

- `NF_PLS.tex` (`arXiv:2302.04189v1`), Section III-A:
  - , ,  (WMMSE variational log-determinant equalities):
    `mseMatrix`, `logDetVarObj`, `lemma1_part1_le`, `lemma1_part1_eval_optimal`,
    `lemma1_part1_eq_iff`, `lemma1_part2_le`, `lemma1_part2_eval_inv`, `lemma1_part2_eq_iff`,
    `lemma1_part2_isMaxOn`.
  - ,  (reformulated four-block BCD problem):
    `bcdAuxObjective`, `bcdAuxObjective_le_natSecrecy`, `bcdAuxObjective_eval_optimal`.
  -  (Subproblem 1 optimal receiver filter $\mathbf{U}^*$):
    `optimalReceiverFilter`, `subproblem_U_le`, `subproblem_U_eq_iff`.
  - ,  (Subproblem 2 optimal weight matrices $\mathbf{V}_{\mathrm{U}}^*,
    \mathbf{V}_{\mathrm{E}}^*$): `optimalWeightU`, `optimalWeightE`, `subproblem_VU_le`,
    `subproblem_VU_eq_iff`, `subproblem_VE_le`, `subproblem_VE_eq_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2302_04189

open Matrix PaperLib
open scoped ComplexOrder Matrix

/-! ### 1. MSE Matrix Function $\mathbb{F}(\mathbf{U}, \mathbf{W})$ and MMSE Receiver Filter -/

section MSEMatrix

/-- The **mean-square error (MSE) matrix function**
$\mathbb{F}(\mathbf{U}, \mathbf{W}) = (\mathbf{I} - \mathbf{U}^H\mathbf{H}\mathbf{W})
(\mathbf{I} - \mathbf{U}^H\mathbf{H}\mathbf{W})^H + \mathbf{U}^H\mathbf{U}$. -/
def mseMatrix {mU m k : Type*} [Fintype mU] [Fintype m] [Fintype k] [DecidableEq k]
    (H : Matrix mU m ℂ) (U : Matrix mU k ℂ) (W : Matrix m k ℂ) : Matrix k k ℂ :=
  (1 - Uᴴ * H * W) * (1 - Uᴴ * H * W)ᴴ + Uᴴ * U

theorem mseMatrix_def {mU m k : Type*} [Fintype mU] [Fintype m] [Fintype k] [DecidableEq k]
    (H : Matrix mU m ℂ) (U : Matrix mU k ℂ) (W : Matrix m k ℂ) :
    mseMatrix H U W = (1 - Uᴴ * H * W) * (1 - Uᴴ * H * W)ᴴ + Uᴴ * U :=
  rfl

/-- The **optimal linear MMSE receiver filter**
$\mathbf{U}^* = (\mathbf{I} + \mathbf{H}\mathbf{W}\mathbf{W}^H\mathbf{H}^H)^{-1}
\mathbf{H}\mathbf{W}$. -/
noncomputable def optimalReceiverFilter {mU m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype m] [Fintype k]
    (H : Matrix mU m ℂ) (W : Matrix m k ℂ) : Matrix mU k ℂ :=
  (1 + H * W * Wᴴ * Hᴴ)⁻¹ * H * W

theorem optimalReceiverFilter_def {mU m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype m] [Fintype k]
    (H : Matrix mU m ℂ) (W : Matrix m k ℂ) :
    optimalReceiverFilter H W = (1 + H * W * Wᴴ * Hᴴ)⁻¹ * H * W :=
  rfl

/-- Grouping $\mathbf{A} = \mathbf{H}\mathbf{W}$, the optimal receiver filter is
$(\mathbf{I} + \mathbf{A}\mathbf{A}^H)^{-1}\mathbf{A}$. -/
theorem optimalReceiverFilter_eq_mul {mU m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype m] [Fintype k]
    (H : Matrix mU m ℂ) (W : Matrix m k ℂ) :
    optimalReceiverFilter H W = (1 + (H * W) * (H * W)ᴴ)⁻¹ * (H * W) := by
  simp only [optimalReceiverFilter_def, conjTranspose_mul, Matrix.mul_assoc]

/-- Expanded polynomial form of the MSE matrix in terms of $\mathbf{A} = \mathbf{H}\mathbf{W}$ and
$\mathbf{S} = \mathbf{I} + \mathbf{A}\mathbf{A}^H$. -/
theorem mseMatrix_eq_expanded {mU m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype m] [Fintype k] [DecidableEq k]
    (H : Matrix mU m ℂ) (U : Matrix mU k ℂ) (W : Matrix m k ℂ) :
    mseMatrix H U W =
      1 - Uᴴ * (H * W) - (H * W)ᴴ * U + Uᴴ * (1 + (H * W) * (H * W)ᴴ) * U := by
  rw [mseMatrix_def]
  simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- Evaluating the MSE matrix at the optimal receiver filter $\mathbf{U}^*$ yields
$\mathbf{I} - \mathbf{A}^H(\mathbf{I} + \mathbf{A}\mathbf{A}^H)^{-1}\mathbf{A}$ where
$\mathbf{A} = \mathbf{H}\mathbf{W}$. -/
theorem mseMatrix_optimalReceiverFilter_eq {mU m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype m] [Fintype k] [DecidableEq k]
    (H : Matrix mU m ℂ) (W : Matrix m k ℂ) :
    mseMatrix H (optimalReceiverFilter H W) W =
      1 - (H * W)ᴴ * (1 + (H * W) * (H * W)ᴴ)⁻¹ * (H * W) := by
  set A : Matrix mU k ℂ := H * W
  set S : Matrix mU mU ℂ := 1 + A * Aᴴ
  have hS : S.PosDef := posDef_one_add_mul_conjTranspose_self A
  have hSdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS.isUnit
  have hSinv_herm : S⁻¹.IsHermitian := hS.inv.isHermitian
  have hU : optimalReceiverFilter H W = S⁻¹ * A := optimalReceiverFilter_eq_mul H W
  have hUh : (optimalReceiverFilter H W)ᴴ = Aᴴ * S⁻¹ := by
    rw [hU, conjTranspose_mul, hSinv_herm.eq]
  rw [mseMatrix_eq_expanded]
  change 1 - (optimalReceiverFilter H W)ᴴ * A - Aᴴ * optimalReceiverFilter H W +
      (optimalReceiverFilter H W)ᴴ * S * optimalReceiverFilter H W =
    1 - Aᴴ * S⁻¹ * A
  rw [hUh, hU]
  have hcancel : Aᴴ * S⁻¹ * S * (S⁻¹ * A) = Aᴴ * S⁻¹ * A := by
    calc Aᴴ * S⁻¹ * S * (S⁻¹ * A)
        = Aᴴ * (S⁻¹ * S) * (S⁻¹ * A) := by simp only [Matrix.mul_assoc]
      _ = Aᴴ * S⁻¹ * A := by
          rw [S.nonsing_inv_mul hSdet, Matrix.mul_one, Matrix.mul_assoc]
  rw [hcancel, ← Matrix.mul_assoc Aᴴ S⁻¹ A]
  abel

/-- **Completion of squares for the MSE matrix**: for every receiver filter $\mathbf{U}$,
$\mathbb{F}(\mathbf{U}, \mathbf{W}) = \mathbb{F}(\mathbf{U}^*, \mathbf{W}) +
(\mathbf{U} - \mathbf{U}^*)^H (\mathbf{I} + \mathbf{H}\mathbf{W}\mathbf{W}^H\mathbf{H}^H)
(\mathbf{U} - \mathbf{U}^*)$. -/
theorem mseMatrix_eq_add_quad {mU m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype m] [Fintype k] [DecidableEq k]
    (H : Matrix mU m ℂ) (U : Matrix mU k ℂ) (W : Matrix m k ℂ) :
    mseMatrix H U W =
      mseMatrix H (optimalReceiverFilter H W) W +
        (U - optimalReceiverFilter H W)ᴴ * (1 + (H * W) * (H * W)ᴴ) *
          (U - optimalReceiverFilter H W) := by
  set A : Matrix mU k ℂ := H * W
  set S : Matrix mU mU ℂ := 1 + A * Aᴴ
  have hS : S.PosDef := posDef_one_add_mul_conjTranspose_self A
  have hSdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS.isUnit
  have hSinv_herm : S⁻¹.IsHermitian := hS.inv.isHermitian
  have hU : optimalReceiverFilter H W = S⁻¹ * A := optimalReceiverFilter_eq_mul H W
  have hUh : (optimalReceiverFilter H W)ᴴ = Aᴴ * S⁻¹ := by
    rw [hU, conjTranspose_mul, hSinv_herm.eq]
  have hSU : S * optimalReceiverFilter H W = A := by
    rw [hU, ← Matrix.mul_assoc, S.mul_nonsing_inv hSdet, Matrix.one_mul]
  have hUhS : (optimalReceiverFilter H W)ᴴ * S = Aᴴ := by
    rw [hUh, Matrix.mul_assoc, S.nonsing_inv_mul hSdet, Matrix.mul_one]
  have hquad :
      (U - optimalReceiverFilter H W)ᴴ * S * (U - optimalReceiverFilter H W) =
        Uᴴ * S * U - Uᴴ * A - Aᴴ * U + Aᴴ * S⁻¹ * A := by
    have h1 : Uᴴ * S * optimalReceiverFilter H W = Uᴴ * A := by
      rw [Matrix.mul_assoc, hSU]
    have h2 : (optimalReceiverFilter H W)ᴴ * S * U = Aᴴ * U := by
      rw [hUhS]
    have h3 : (optimalReceiverFilter H W)ᴴ * S * optimalReceiverFilter H W = Aᴴ * S⁻¹ * A := by
      rw [hUhS, hU, Matrix.mul_assoc]
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    rw [h1, h2, h3]
    abel
  rw [mseMatrix_eq_expanded, mseMatrix_optimalReceiverFilter_eq, hquad]
  abel

/-- **Woodbury matrix identity for the MMSE covariance**:
$(\mathbf{I}_K + (\mathbf{H}\mathbf{W})^H(\mathbf{H}\mathbf{W}))
\mathbb{F}(\mathbf{U}^*, \mathbf{W}) = \mathbf{I}_K$. -/
theorem one_add_conjTranspose_mul_mseMatrix_optimalReceiverFilter
    {mU m k : Type*} [Fintype mU] [DecidableEq mU] [Fintype m] [Fintype k] [DecidableEq k]
    (H : Matrix mU m ℂ) (W : Matrix m k ℂ) :
    (1 + (H * W)ᴴ * (H * W)) * mseMatrix H (optimalReceiverFilter H W) W = 1 := by
  set A : Matrix mU k ℂ := H * W
  set S : Matrix mU mU ℂ := 1 + A * Aᴴ
  have hS : S.PosDef := posDef_one_add_mul_conjTranspose_self A
  have hSdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS.isUnit
  rw [mseMatrix_optimalReceiverFilter_eq]
  have hfactor : (1 + Aᴴ * A) * (Aᴴ * S⁻¹ * A) = Aᴴ * A := by
    calc (1 + Aᴴ * A) * (Aᴴ * S⁻¹ * A)
        = Aᴴ * ((1 + A * Aᴴ) * S⁻¹) * A := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc]
      _ = Aᴴ * A := by
          rw [S.mul_nonsing_inv hSdet, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.mul_one, hfactor, add_sub_cancel_right]

/-- Right-multiplication form of the Woodbury MMSE identity:
$\mathbb{F}(\mathbf{U}^*, \mathbf{W})
(\mathbf{I}_K + (\mathbf{H}\mathbf{W})^H(\mathbf{H}\mathbf{W})) = \mathbf{I}_K$. -/
theorem mseMatrix_optimalReceiverFilter_mul
    {mU m k : Type*} [Fintype mU] [DecidableEq mU] [Fintype m] [Fintype k] [DecidableEq k]
    (H : Matrix mU m ℂ) (W : Matrix m k ℂ) :
    mseMatrix H (optimalReceiverFilter H W) W * (1 + (H * W)ᴴ * (H * W)) = 1 := by
  set A : Matrix mU k ℂ := H * W
  set S : Matrix mU mU ℂ := 1 + A * Aᴴ
  have hS : S.PosDef := posDef_one_add_mul_conjTranspose_self A
  have hSdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS.isUnit
  rw [mseMatrix_optimalReceiverFilter_eq]
  have hfactor : (Aᴴ * S⁻¹ * A) * (1 + Aᴴ * A) = Aᴴ * A := by
    calc (Aᴴ * S⁻¹ * A) * (1 + Aᴴ * A)
        = Aᴴ * (S⁻¹ * (1 + A * Aᴴ)) * A := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
      _ = Aᴴ * A := by
          rw [S.nonsing_inv_mul hSdet, Matrix.mul_one]
  rw [Matrix.sub_mul, Matrix.one_mul, hfactor, add_sub_cancel_right]

/-- At the optimal receiver filter $\mathbf{U}^*$, the MSE matrix equals
$(\mathbf{I}_K + (\mathbf{H}\mathbf{W})^H(\mathbf{H}\mathbf{W}))^{-1}$. -/
theorem mseMatrix_optimalReceiverFilter_eq_inv
    {mU m k : Type*} [Fintype mU] [DecidableEq mU] [Fintype m] [Fintype k] [DecidableEq k]
    (H : Matrix mU m ℂ) (W : Matrix m k ℂ) :
    mseMatrix H (optimalReceiverFilter H W) W = (1 + (H * W)ᴴ * (H * W))⁻¹ :=
  (inv_eq_right_inv (one_add_conjTranspose_mul_mseMatrix_optimalReceiverFilter H W)).symm

/-- The inverse of the MSE matrix at $\mathbf{U}^*$ is
$\mathbf{I}_K + (\mathbf{H}\mathbf{W})^H(\mathbf{H}\mathbf{W})$. -/
theorem inv_mseMatrix_optimalReceiverFilter
    {mU m k : Type*} [Fintype mU] [DecidableEq mU] [Fintype m] [Fintype k] [DecidableEq k]
    (H : Matrix mU m ℂ) (W : Matrix m k ℂ) :
    (mseMatrix H (optimalReceiverFilter H W) W)⁻¹ = 1 + (H * W)ᴴ * (H * W) :=
  inv_eq_right_inv (mseMatrix_optimalReceiverFilter_mul H W)

/-- The MSE matrix at the optimal receiver filter $\mathbf{U}^*$ is Hermitian positive definite. -/
theorem posDef_mseMatrix_optimalReceiverFilter
    {mU m k : Type*} [Fintype mU] [DecidableEq mU] [Fintype m] [Fintype k] [DecidableEq k]
    (H : Matrix mU m ℂ) (W : Matrix m k ℂ) :
    (mseMatrix H (optimalReceiverFilter H W) W).PosDef := by
  rw [mseMatrix_optimalReceiverFilter_eq_inv]
  exact (posDef_one_add_conjTranspose_mul_self (H * W)).inv

/-- For every receiver filter $\mathbf{U}$ and beamformer $\mathbf{W}$, the MSE matrix
$\mathbb{F}(\mathbf{U}, \mathbf{W})$ is Hermitian positive definite. -/
theorem posDef_mseMatrix {mU m k : Type*} [Fintype mU] [Fintype m] [Fintype k] [DecidableEq k]
    (H : Matrix mU m ℂ) (U : Matrix mU k ℂ) (W : Matrix m k ℂ) :
    (mseMatrix H U W).PosDef := by
  classical
  rw [mseMatrix_eq_add_quad H U W]
  refine (posDef_mseMatrix_optimalReceiverFilter H W).add_posSemidef ?_
  exact (posDef_one_add_mul_conjTranspose_self (H * W)).posSemidef.conjTranspose_mul_mul_same
    (U - optimalReceiverFilter H W)

/-- **Sylvester determinant identity for the MMSE matrix**:
$\det(\mathbb{F}(\mathbf{U}^*, \mathbf{W})^{-1}) =
\det(\mathbf{I} + \mathbf{H}\mathbf{W}\mathbf{W}^H\mathbf{H}^H)$. -/
theorem det_inv_mseMatrix_optimalReceiverFilter
    {mU m k : Type*} [Fintype mU] [DecidableEq mU] [Fintype m] [Fintype k] [DecidableEq k]
    (H : Matrix mU m ℂ) (W : Matrix m k ℂ) :
    (mseMatrix H (optimalReceiverFilter H W) W)⁻¹.det =
      (1 + (H * W) * (H * W)ᴴ).det := by
  rw [inv_mseMatrix_optimalReceiverFilter, det_one_add_mul_comm]

end MSEMatrix

/-! ### 2. Variational Log-Determinant Equalities (Lemma 1) and Subproblems 1–2 -/

section VariationalLogDet

/-- The **Fenchel log-determinant variational objective**
$\log(\Re\det\mathbf{V}) - \Re\mathrm{Tr}(\mathbf{V}\mathbf{E}) + \lvert n \rvert$. -/
noncomputable def logDetVarObj {n : Type*} [Fintype n] [DecidableEq n]
    (V E : Matrix n n ℂ) : ℝ :=
  Real.log (RCLike.re V.det) - RCLike.re (V * E).trace + Fintype.card n

theorem logDetVarObj_def {n : Type*} [Fintype n] [DecidableEq n]
    (V E : Matrix n n ℂ) :
    logDetVarObj V E =
      Real.log (RCLike.re V.det) - RCLike.re (V * E).trace + Fintype.card n :=
  rfl

/-- Exact bridge relating `logDetVarObj V E` to the Bregman log-determinant divergence
`Matrix.logDetDiv V E⁻¹`: for positive-definite $\mathbf{V}$ and $\mathbf{E}$,
$\mathrm{logDetVarObj}(\mathbf{V}, \mathbf{E}) = -\log(\Re\det\mathbf{E}) -
D_{\mathrm{LD}}(\mathbf{V}, \mathbf{E}^{-1})$. -/
theorem logDetVarObj_eq_neg_log_det_sub_logDetDiv {n : Type*} [Fintype n] [DecidableEq n]
    {V E : Matrix n n ℂ} (hV : V.PosDef) (hE : E.PosDef) :
    logDetVarObj V E = -Real.log (RCLike.re E.det) - Matrix.logDetDiv V E⁻¹ := by
  have hEdet : IsUnit E.det := (isUnit_iff_isUnit_det E).mp hE.isUnit
  have hdetEinv : RCLike.re E⁻¹.det = (RCLike.re E.det)⁻¹ := by
    have h := PaperLib.Matrix.PosDef.re_det_mul_inv_eq_div (PosDef.one (n := n) (R := ℂ)) hE
    simpa only [Matrix.one_mul, det_one, RCLike.one_re, one_div] using h
  have hdiv := PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hV hE.inv
  rw [E.nonsing_inv_nonsing_inv hEdet, hdetEinv, Real.log_inv] at hdiv
  rw [logDetVarObj_def, hdiv]
  ring

/-- **Variational upper bound for $-\log\det(\mathbf{E})$**: for any positive-definite matrices
$\mathbf{E} \succ \mathbf{0}$ and $\mathbf{V} \succ \mathbf{0}$,
$\log(\Re\det\mathbf{V}) - \Re\mathrm{Tr}(\mathbf{V}\mathbf{E}) + \lvert n \rvert \le
-\log(\Re\det\mathbf{E})$. -/
theorem lemma1_part2_le {n : Type*} [Fintype n] [DecidableEq n]
    {V E : Matrix n n ℂ} (hV : V.PosDef) (hE : E.PosDef) :
    logDetVarObj V E ≤ -Real.log (RCLike.re E.det) := by
  rw [logDetVarObj_eq_neg_log_det_sub_logDetDiv hV hE]
  linarith [PaperLib.Matrix.PosDef.logDetDiv_nonneg hV hE.inv]

/-- Evaluating the variational objective at $\mathbf{V} = \mathbf{E}^{-1}$ achieves
$-\log(\Re\det\mathbf{E})$. -/
@[simp]
theorem lemma1_part2_eval_inv {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℂ} (hE : E.PosDef) :
    logDetVarObj E⁻¹ E = -Real.log (RCLike.re E.det) := by
  rw [logDetVarObj_eq_neg_log_det_sub_logDetDiv hE.inv hE,
    PaperLib.Matrix.PosDef.logDetDiv_self hE.inv, sub_zero]

/-- For positive-definite $\mathbf{V}, \mathbf{E}$, the variational objective
$\mathrm{logDetVarObj}(\mathbf{V}, \mathbf{E})$ equals $-\log(\Re\det\mathbf{E})$ if and only if
$\mathbf{V} = \mathbf{E}^{-1}$. -/
theorem lemma1_part2_eq_iff {n : Type*} [Fintype n] [DecidableEq n]
    {V E : Matrix n n ℂ} (hV : V.PosDef) (hE : E.PosDef) :
    logDetVarObj V E = -Real.log (RCLike.re E.det) ↔ V = E⁻¹ := by
  rw [logDetVarObj_eq_neg_log_det_sub_logDetDiv hV hE, sub_eq_self,
    PaperLib.Matrix.PosDef.logDetDiv_eq_zero_iff hV hE.inv]

/-- The matrix $\mathbf{V}^* = \mathbf{E}^{-1}$ maximizes `logDetVarObj · E` over the
positive-definite cone $\{\mathbf{V} \mid \mathbf{V} \succ \mathbf{0}\}$. -/
theorem lemma1_part2_isMaxOn {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℂ} (hE : E.PosDef) :
    IsMaxOn (fun V ↦ logDetVarObj V E) {V : Matrix n n ℂ | V.PosDef} E⁻¹ := by
  intro V hV
  change logDetVarObj V E ≤ logDetVarObj E⁻¹ E
  rw [lemma1_part2_eval_inv hE]
  exact lemma1_part2_le hV hE

/-- **Subproblem 1 trace decomposition**: for any weight matrix $\mathbf{V}_{\mathrm{U}}$,
channel $\mathbf{H}$, beamformer $\mathbf{W}$, and receiver filter $\mathbf{U}$,
$\mathrm{Tr}(\mathbf{V}_{\mathrm{U}} \mathbb{F}(\mathbf{U}, \mathbf{W})) =
\mathrm{Tr}(\mathbf{V}_{\mathrm{U}} \mathbb{F}(\mathbf{U}^*, \mathbf{W})) +
\mathrm{Tr}((\mathbf{U} - \mathbf{U}^*)^H
(\mathbf{I} + \mathbf{H}\mathbf{W}\mathbf{W}^H\mathbf{H}^H)
(\mathbf{U} - \mathbf{U}^*) \mathbf{V}_{\mathrm{U}})$. -/
theorem trace_mul_mseMatrix_eq_add {mU m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype m] [Fintype k] [DecidableEq k]
    (H : Matrix mU m ℂ) (U : Matrix mU k ℂ) (W : Matrix m k ℂ) (V : Matrix k k ℂ) :
    (V * mseMatrix H U W).trace =
      (V * mseMatrix H (optimalReceiverFilter H W) W).trace +
        ((U - optimalReceiverFilter H W)ᴴ * (1 + (H * W) * (H * W)ᴴ) *
          (U - optimalReceiverFilter H W) * V).trace := by
  rw [mseMatrix_eq_add_quad H U W, Matrix.mul_add, trace_add,
    trace_mul_comm V ((U - optimalReceiverFilter H W)ᴴ * (1 + (H * W) * (H * W)ᴴ) *
      (U - optimalReceiverFilter H W))]

/-- **Subproblem 1 optimality inequality**: for fixed $\mathbf{V}_{\mathrm{U}} \succ \mathbf{0}$
and $\mathbf{W}$, the MMSE filter $\mathbf{U}^* = (\mathbf{I} +
\mathbf{H}\mathbf{W}\mathbf{W}^H\mathbf{H}^H)^{-1}\mathbf{H}\mathbf{W}$ minimizes
$\Re\mathrm{Tr}(\mathbf{V}_{\mathrm{U}} \mathbb{F}(\mathbf{U}, \mathbf{W}))$ over all
$\mathbf{U}$. -/
theorem subproblem_U_le {mU m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype m] [Fintype k] [DecidableEq k]
    {V : Matrix k k ℂ} (hV : V.PosDef)
    (H : Matrix mU m ℂ) (U : Matrix mU k ℂ) (W : Matrix m k ℂ) :
    RCLike.re (V * mseMatrix H (optimalReceiverFilter H W) W).trace ≤
      RCLike.re (V * mseMatrix H U W).trace := by
  rw [trace_mul_mseMatrix_eq_add H U W V, map_add]
  have hS : (1 + (H * W) * (H * W)ᴴ).PosDef := posDef_one_add_mul_conjTranspose_self (H * W)
  have hnonneg :
      (0 : ℂ) ≤ ((U - optimalReceiverFilter H W)ᴴ * (1 + (H * W) * (H * W)ᴴ) *
        (U - optimalReceiverFilter H W) * V).trace :=
    hS.posSemidef.trace_conjTranspose_mul_mul_mul_nonneg hV.posSemidef
      (U - optimalReceiverFilter H W)
  have hre :
      0 ≤ RCLike.re (((U - optimalReceiverFilter H W)ᴴ * (1 + (H * W) * (H * W)ᴴ) *
        (U - optimalReceiverFilter H W) * V).trace) :=
    (Complex.le_def.mp hnonneg).1
  linarith

/-- **Subproblem 1 uniqueness**: for $\mathbf{V}_{\mathrm{U}} \succ \mathbf{0}$,
$\Re\mathrm{Tr}(\mathbf{V}_{\mathrm{U}} \mathbb{F}(\mathbf{U}, \mathbf{W})) =
\Re\mathrm{Tr}(\mathbf{V}_{\mathrm{U}} \mathbb{F}(\mathbf{U}^*, \mathbf{W}))$ holds if and only if
$\mathbf{U} = \mathbf{U}^*$. -/
theorem subproblem_U_eq_iff {mU m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype m] [Fintype k] [DecidableEq k]
    {V : Matrix k k ℂ} (hV : V.PosDef)
    (H : Matrix mU m ℂ) (U : Matrix mU k ℂ) (W : Matrix m k ℂ) :
    RCLike.re (V * mseMatrix H U W).trace =
      RCLike.re (V * mseMatrix H (optimalReceiverFilter H W) W).trace ↔
      U = optimalReceiverFilter H W := by
  rw [trace_mul_mseMatrix_eq_add H U W V, map_add, add_eq_left]
  have hS : (1 + (H * W) * (H * W)ᴴ).PosDef := posDef_one_add_mul_conjTranspose_self (H * W)
  have hnonneg :
      (0 : ℂ) ≤ ((U - optimalReceiverFilter H W)ᴴ * (1 + (H * W) * (H * W)ᴴ) *
        (U - optimalReceiverFilter H W) * V).trace :=
    hS.posSemidef.trace_conjTranspose_mul_mul_mul_nonneg hV.posSemidef
      (U - optimalReceiverFilter H W)
  have him :
      (((U - optimalReceiverFilter H W)ᴴ * (1 + (H * W) * (H * W)ᴴ) *
        (U - optimalReceiverFilter H W) * V).trace).im = 0 :=
    (Complex.le_def.mp hnonneg).2.symm
  have hre_zero_iff :
      RCLike.re (((U - optimalReceiverFilter H W)ᴴ * (1 + (H * W) * (H * W)ᴴ) *
        (U - optimalReceiverFilter H W) * V).trace) = 0 ↔
        ((U - optimalReceiverFilter H W)ᴴ * (1 + (H * W) * (H * W)ᴴ) *
          (U - optimalReceiverFilter H W) * V).trace = 0 := by
    refine ⟨fun hre ↦ Complex.ext hre him, fun h0 ↦ by rw [h0, map_zero]⟩
  rw [hre_zero_iff, hS.trace_conjTranspose_mul_mul_mul_eq_zero_iff hV, sub_eq_zero]

/-- **Subproblem 2 optimal weight matrix $\mathbf{V}_{\mathrm{U}}^*$**:
$\mathbf{V}_{\mathrm{U}}^* =
(\mathbb{F}_{\mathrm{U}}(\mathbf{U}, \mathbf{W}_{\mathrm{FD}}))^{-1}$. -/
noncomputable def optimalWeightU {mU m k : Type*} [Fintype mU] [Fintype m]
    [Fintype k] [DecidableEq k]
    (H_BU : Matrix mU m ℂ) (U : Matrix mU k ℂ) (W_FD : Matrix m k ℂ) : Matrix k k ℂ :=
  (mseMatrix H_BU U W_FD)⁻¹

theorem optimalWeightU_def {mU m k : Type*} [Fintype mU] [Fintype m]
    [Fintype k] [DecidableEq k]
    (H_BU : Matrix mU m ℂ) (U : Matrix mU k ℂ) (W_FD : Matrix m k ℂ) :
    optimalWeightU H_BU U W_FD = (mseMatrix H_BU U W_FD)⁻¹ :=
  rfl

/-- The optimal weight matrix $\mathbf{V}_{\mathrm{U}}^*$ is always Hermitian positive definite. -/
theorem posDef_optimalWeightU {mU m k : Type*} [Fintype mU] [Fintype m]
    [Fintype k] [DecidableEq k]
    (H_BU : Matrix mU m ℂ) (U : Matrix mU k ℂ) (W_FD : Matrix m k ℂ) :
    (optimalWeightU H_BU U W_FD).PosDef :=
  (posDef_mseMatrix H_BU U W_FD).inv

/-- **Subproblem 2 optimal weight matrix $\mathbf{V}_{\mathrm{E}}^*$**:
$\mathbf{V}_{\mathrm{E}}^* = (\mathbf{I}_{M_{\mathrm{E}}} +
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}\mathbf{W}_{\mathrm{FD}}\mathbf{W}_{\mathrm{FD}}^H
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}^H)^{-1}$. -/
noncomputable def optimalWeightE {mE m k : Type*} [Fintype mE] [DecidableEq mE]
    [Fintype m] [Fintype k]
    (H_BE : Matrix mE m ℂ) (W_FD : Matrix m k ℂ) : Matrix mE mE ℂ :=
  (1 + (H_BE * W_FD) * (H_BE * W_FD)ᴴ)⁻¹

theorem optimalWeightE_def {mE m k : Type*} [Fintype mE] [DecidableEq mE]
    [Fintype m] [Fintype k]
    (H_BE : Matrix mE m ℂ) (W_FD : Matrix m k ℂ) :
    optimalWeightE H_BE W_FD = (1 + (H_BE * W_FD) * (H_BE * W_FD)ᴴ)⁻¹ :=
  rfl

/-- The optimal weight matrix $\mathbf{V}_{\mathrm{E}}^*$ is always Hermitian positive definite. -/
theorem posDef_optimalWeightE {mE m k : Type*} [Fintype mE] [DecidableEq mE]
    [Fintype m] [Fintype k]
    (H_BE : Matrix mE m ℂ) (W_FD : Matrix m k ℂ) :
    (optimalWeightE H_BE W_FD).PosDef :=
  (posDef_one_add_mul_conjTranspose_self (H_BE * W_FD)).inv

/-- **Subproblem 2 optimality for $\mathbf{V}_{\mathrm{U}}$**: for fixed $\mathbf{U}$ and
$\mathbf{W}_{\mathrm{FD}}$, $\mathbf{V}_{\mathrm{U}}^* =
(\mathbb{F}_{\mathrm{U}}(\mathbf{U}, \mathbf{W}_{\mathrm{FD}}))^{-1}$ maximizes
$\log(\Re\det\mathbf{V}_{\mathrm{U}}) -
\Re\mathrm{Tr}(\mathbf{V}_{\mathrm{U}}\mathbb{F}_{\mathrm{U}}(\mathbf{U}, \mathbf{W}_{\mathrm{FD}}))
+ K$ over all $\mathbf{V}_{\mathrm{U}} \succ \mathbf{0}$. -/
theorem subproblem_VU_le {mU m k : Type*} [Fintype mU] [Fintype m] [Fintype k] [DecidableEq k]
    {V_U : Matrix k k ℂ} (hVU : V_U.PosDef)
    (H_BU : Matrix mU m ℂ) (U : Matrix mU k ℂ) (W_FD : Matrix m k ℂ) :
    logDetVarObj V_U (mseMatrix H_BU U W_FD) ≤
      logDetVarObj (optimalWeightU H_BU U W_FD) (mseMatrix H_BU U W_FD) := by
  rw [optimalWeightU_def, lemma1_part2_eval_inv (posDef_mseMatrix H_BU U W_FD)]
  exact lemma1_part2_le hVU (posDef_mseMatrix H_BU U W_FD)

/-- **Subproblem 2 uniqueness for $\mathbf{V}_{\mathrm{U}}$**: equality holds if and only if
$\mathbf{V}_{\mathrm{U}} = \mathbf{V}_{\mathrm{U}}^*$. -/
theorem subproblem_VU_eq_iff {mU m k : Type*} [Fintype mU] [Fintype m] [Fintype k] [DecidableEq k]
    {V_U : Matrix k k ℂ} (hVU : V_U.PosDef)
    (H_BU : Matrix mU m ℂ) (U : Matrix mU k ℂ) (W_FD : Matrix m k ℂ) :
    logDetVarObj V_U (mseMatrix H_BU U W_FD) =
      logDetVarObj (optimalWeightU H_BU U W_FD) (mseMatrix H_BU U W_FD) ↔
      V_U = optimalWeightU H_BU U W_FD := by
  rw [optimalWeightU_def, lemma1_part2_eval_inv (posDef_mseMatrix H_BU U W_FD)]
  exact lemma1_part2_eq_iff hVU (posDef_mseMatrix H_BU U W_FD)

/-- **Subproblem 2 optimality for $\mathbf{V}_{\mathrm{E}}$**: for fixed $\mathbf{W}_{\mathrm{FD}}$,
$\mathbf{V}_{\mathrm{E}}^* = (\mathbf{I}_{M_{\mathrm{E}}} +
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}\mathbf{W}_{\mathrm{FD}}\mathbf{W}_{\mathrm{FD}}^H
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}^H)^{-1}$ maximizes
$\log(\Re\det\mathbf{V}_{\mathrm{E}}) - \Re\mathrm{Tr}(\mathbf{V}_{\mathrm{E}}
(\mathbf{I}_{M_{\mathrm{E}}} + \mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}\mathbf{W}_{\mathrm{FD}}
\mathbf{W}_{\mathrm{FD}}^H\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}^H)) + M_{\mathrm{E}}$ over all
$\mathbf{V}_{\mathrm{E}} \succ \mathbf{0}$. -/
theorem subproblem_VE_le {mE m k : Type*} [Fintype mE] [DecidableEq mE] [Fintype m] [Fintype k]
    {V_E : Matrix mE mE ℂ} (hVE : V_E.PosDef)
    (H_BE : Matrix mE m ℂ) (W_FD : Matrix m k ℂ) :
    logDetVarObj V_E (1 + (H_BE * W_FD) * (H_BE * W_FD)ᴴ) ≤
      logDetVarObj (optimalWeightE H_BE W_FD) (1 + (H_BE * W_FD) * (H_BE * W_FD)ᴴ) := by
  rw [optimalWeightE_def,
    lemma1_part2_eval_inv (posDef_one_add_mul_conjTranspose_self (H_BE * W_FD))]
  exact lemma1_part2_le hVE (posDef_one_add_mul_conjTranspose_self (H_BE * W_FD))

/-- **Subproblem 2 uniqueness for $\mathbf{V}_{\mathrm{E}}$**: equality holds if and only if
$\mathbf{V}_{\mathrm{E}} = \mathbf{V}_{\mathrm{E}}^*$. -/
theorem subproblem_VE_eq_iff {mE m k : Type*} [Fintype mE] [DecidableEq mE] [Fintype m] [Fintype k]
    {V_E : Matrix mE mE ℂ} (hVE : V_E.PosDef)
    (H_BE : Matrix mE m ℂ) (W_FD : Matrix m k ℂ) :
    logDetVarObj V_E (1 + (H_BE * W_FD) * (H_BE * W_FD)ᴴ) =
      logDetVarObj (optimalWeightE H_BE W_FD) (1 + (H_BE * W_FD) * (H_BE * W_FD)ᴴ) ↔
      V_E = optimalWeightE H_BE W_FD := by
  rw [optimalWeightE_def,
    lemma1_part2_eval_inv (posDef_one_add_mul_conjTranspose_self (H_BE * W_FD))]
  exact lemma1_part2_eq_iff hVE (posDef_one_add_mul_conjTranspose_self (H_BE * W_FD))

/-- **Joint WMMSE variational upper bound for $\log\det(\mathbf{I} +
\mathbf{H}\mathbf{W}\mathbf{W}^H\mathbf{H}^H)$**: for every positive-definite $\mathbf{V} \succ
\mathbf{0}$ and every receiver filter $\mathbf{U}$,
$\log(\Re\det\mathbf{V}) - \Re\mathrm{Tr}(\mathbf{V}\mathbb{F}(\mathbf{U}, \mathbf{W})) +
\lvert k \rvert \le \log(\Re\det(\mathbf{I} + \mathbf{H}\mathbf{W}\mathbf{W}^H\mathbf{H}^H))$. -/
theorem lemma1_part1_le {mU m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype m] [Fintype k] [DecidableEq k]
    {V : Matrix k k ℂ} (hV : V.PosDef)
    (H : Matrix mU m ℂ) (U : Matrix mU k ℂ) (W : Matrix m k ℂ) :
    logDetVarObj V (mseMatrix H U W) ≤
      Real.log (RCLike.re (1 + (H * W) * (H * W)ᴴ).det) := by
  have h1 : logDetVarObj V (mseMatrix H U W) ≤
      logDetVarObj V (mseMatrix H (optimalReceiverFilter H W) W) := by
    simp only [logDetVarObj_def]
    linarith [subproblem_U_le hV H U W]
  have h2 : logDetVarObj V (mseMatrix H (optimalReceiverFilter H W) W) ≤
      -Real.log (RCLike.re (mseMatrix H (optimalReceiverFilter H W) W).det) :=
    lemma1_part2_le hV (posDef_mseMatrix_optimalReceiverFilter H W)
  have hdet :
      -Real.log (RCLike.re (mseMatrix H (optimalReceiverFilter H W) W).det) =
        Real.log (RCLike.re (1 + (H * W) * (H * W)ᴴ).det) := by
    have hF := posDef_mseMatrix_optimalReceiverFilter H W
    have hinv_re :
        RCLike.re (mseMatrix H (optimalReceiverFilter H W) W)⁻¹.det =
          (RCLike.re (mseMatrix H (optimalReceiverFilter H W) W).det)⁻¹ := by
      have h := PaperLib.Matrix.PosDef.re_det_mul_inv_eq_div
        (PosDef.one (n := k) (R := ℂ)) hF
      simpa only [Matrix.one_mul, det_one, RCLike.one_re, one_div] using h
    rw [← Real.log_inv, ← hinv_re, det_inv_mseMatrix_optimalReceiverFilter]
  linarith

/-- Evaluating the joint WMMSE variational objective at the optimal receiver filter $\mathbf{U}^*$
and optimal weight matrix $\mathbf{V}^* = (\mathbb{F}(\mathbf{U}^*, \mathbf{W}))^{-1}$ achieves
$\log(\Re\det(\mathbf{I} + \mathbf{H}\mathbf{W}\mathbf{W}^H\mathbf{H}^H))$. -/
theorem lemma1_part1_eval_optimal {mU m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype m] [Fintype k] [DecidableEq k]
    (H : Matrix mU m ℂ) (W : Matrix m k ℂ) :
    logDetVarObj (optimalWeightU H (optimalReceiverFilter H W) W)
      (mseMatrix H (optimalReceiverFilter H W) W) =
      Real.log (RCLike.re (1 + (H * W) * (H * W)ᴴ).det) := by
  rw [optimalWeightU_def,
    lemma1_part2_eval_inv (posDef_mseMatrix_optimalReceiverFilter H W)]
  have hF := posDef_mseMatrix_optimalReceiverFilter H W
  have hinv_re :
      RCLike.re (mseMatrix H (optimalReceiverFilter H W) W)⁻¹.det =
        (RCLike.re (mseMatrix H (optimalReceiverFilter H W) W).det)⁻¹ := by
    have h := PaperLib.Matrix.PosDef.re_det_mul_inv_eq_div
      (PosDef.one (n := k) (R := ℂ)) hF
    simpa only [Matrix.one_mul, det_one, RCLike.one_re, one_div] using h
  rw [← Real.log_inv, ← hinv_re, det_inv_mseMatrix_optimalReceiverFilter]

/-- For positive-definite $\mathbf{V} \succ \mathbf{0}$ and any $\mathbf{U}$, the joint WMMSE
variational objective equals $\log(\Re\det(\mathbf{I} +
\mathbf{H}\mathbf{W}\mathbf{W}^H\mathbf{H}^H))$ if and only if
$\mathbf{U} = \mathbf{U}^*$ and $\mathbf{V} = (\mathbb{F}(\mathbf{U}^*, \mathbf{W}))^{-1}$. -/
theorem lemma1_part1_eq_iff {mU m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype m] [Fintype k] [DecidableEq k]
    {V : Matrix k k ℂ} (hV : V.PosDef)
    (H : Matrix mU m ℂ) (U : Matrix mU k ℂ) (W : Matrix m k ℂ) :
    logDetVarObj V (mseMatrix H U W) =
      Real.log (RCLike.re (1 + (H * W) * (H * W)ᴴ).det) ↔
      U = optimalReceiverFilter H W ∧
        V = optimalWeightU H (optimalReceiverFilter H W) W := by
  constructor
  · intro heq
    have h1 : logDetVarObj V (mseMatrix H U W) ≤
        logDetVarObj V (mseMatrix H (optimalReceiverFilter H W) W) := by
      simp only [logDetVarObj_def]
      linarith [subproblem_U_le hV H U W]
    have h2 : logDetVarObj V (mseMatrix H (optimalReceiverFilter H W) W) ≤
        Real.log (RCLike.re (1 + (H * W) * (H * W)ᴴ).det) :=
      lemma1_part1_le hV H (optimalReceiverFilter H W) W
    have heq1 : logDetVarObj V (mseMatrix H U W) =
        logDetVarObj V (mseMatrix H (optimalReceiverFilter H W) W) := by linarith
    have heq2 : logDetVarObj V (mseMatrix H (optimalReceiverFilter H W) W) =
        logDetVarObj (optimalWeightU H (optimalReceiverFilter H W) W)
          (mseMatrix H (optimalReceiverFilter H W) W) := by
      rw [lemma1_part1_eval_optimal]; linarith
    have htr_eq :
        RCLike.re (V * mseMatrix H U W).trace =
          RCLike.re (V * mseMatrix H (optimalReceiverFilter H W) W).trace := by
      simp only [logDetVarObj_def] at heq1; linarith
    exact ⟨(subproblem_U_eq_iff hV H U W).mp htr_eq,
      (subproblem_VU_eq_iff hV H (optimalReceiverFilter H W) W).mp heq2⟩
  · rintro ⟨rfl, rfl⟩
    exact lemma1_part1_eval_optimal H W

/-- The **four-block BCD auxiliary objective**
$\log\det(\mathbf{V}_{\mathrm{U}}) -
\mathrm{Tr}(\mathbf{V}_{\mathrm{U}}\mathbb{F}_{\mathrm{U}}(\mathbf{U}, \mathbf{W}_{\mathrm{FD}})) +
K + \log\det(\mathbf{V}_{\mathrm{E}}) -
\mathrm{Tr}(\mathbf{V}_{\mathrm{E}}(\mathbf{I}_{M_{\mathrm{E}}} +
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}\mathbf{W}_{\mathrm{FD}}\mathbf{W}_{\mathrm{FD}}^H
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}^H)) + M_{\mathrm{E}}$. -/
noncomputable def bcdAuxObjective {mU mE m k : Type*} [Fintype mU]
    [Fintype mE] [DecidableEq mE] [Fintype m] [Fintype k] [DecidableEq k]
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) (V_U : Matrix k k ℂ) (V_E : Matrix mE mE ℂ)
    (W_FD : Matrix m k ℂ) : ℝ :=
  logDetVarObj V_U (mseMatrix H_BU U W_FD) +
    logDetVarObj V_E (1 + (H_BE * W_FD) * (H_BE * W_FD)ᴴ)

theorem bcdAuxObjective_def {mU mE m k : Type*} [Fintype mU]
    [Fintype mE] [DecidableEq mE] [Fintype m] [Fintype k] [DecidableEq k]
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) (V_U : Matrix k k ℂ) (V_E : Matrix mE mE ℂ)
    (W_FD : Matrix m k ℂ) :
    bcdAuxObjective H_BU H_BE U V_U V_E W_FD =
      logDetVarObj V_U (mseMatrix H_BU U W_FD) +
        logDetVarObj V_E (1 + (H_BE * W_FD) * (H_BE * W_FD)ᴴ) :=
  rfl

/-- For any positive-definite $\mathbf{V}_{\mathrm{U}} \succ \mathbf{0}, \mathbf{V}_{\mathrm{E}}
\succ \mathbf{0}$ and any $\mathbf{U}$, the BCD auxiliary objective is a lower bound on the
natural-logarithm secrecy rate
$\log\det(\mathbf{I} + \mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}}\mathbf{W}_{\mathrm{FD}}
\mathbf{W}_{\mathrm{FD}}^H\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}}^H) -
\log\det(\mathbf{I} + \mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}\mathbf{W}_{\mathrm{FD}}
\mathbf{W}_{\mathrm{FD}}^H\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}^H)$. -/
theorem bcdAuxObjective_le_natSecrecy {mU mE m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype mE] [DecidableEq mE] [Fintype m] [Fintype k] [DecidableEq k]
    {V_U : Matrix k k ℂ} {V_E : Matrix mE mE ℂ}
    (hVU : V_U.PosDef) (hVE : V_E.PosDef)
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) (W_FD : Matrix m k ℂ) :
    bcdAuxObjective H_BU H_BE U V_U V_E W_FD ≤
      Real.log (RCLike.re (1 + (H_BU * W_FD) * (H_BU * W_FD)ᴴ).det) -
        Real.log (RCLike.re (1 + (H_BE * W_FD) * (H_BE * W_FD)ᴴ).det) := by
  rw [bcdAuxObjective_def, sub_eq_add_neg]
  exact add_le_add (lemma1_part1_le hVU H_BU U W_FD)
    (lemma1_part2_le hVE (posDef_one_add_mul_conjTranspose_self (H_BE * W_FD)))

/-- Evaluating `bcdAuxObjective` at the closed-form optimal auxiliary blocks
$\mathbf{U}^*, \mathbf{V}_{\mathrm{U}}^*, \mathbf{V}_{\mathrm{E}}^*$ recovers the exact
natural-logarithm secrecy rate. -/
theorem bcdAuxObjective_eval_optimal {mU mE m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype mE] [DecidableEq mE] [Fintype m] [Fintype k] [DecidableEq k]
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ) (W_FD : Matrix m k ℂ) :
    bcdAuxObjective H_BU H_BE
      (optimalReceiverFilter H_BU W_FD)
      (optimalWeightU H_BU (optimalReceiverFilter H_BU W_FD) W_FD)
      (optimalWeightE H_BE W_FD) W_FD =
      Real.log (RCLike.re (1 + (H_BU * W_FD) * (H_BU * W_FD)ᴴ).det) -
        Real.log (RCLike.re (1 + (H_BE * W_FD) * (H_BE * W_FD)ᴴ).det) := by
  rw [bcdAuxObjective_def, lemma1_part1_eval_optimal, optimalWeightE_def,
    lemma1_part2_eval_inv (posDef_one_add_mul_conjTranspose_self (H_BE * W_FD)),
    sub_eq_add_neg]

end VariationalLogDet

end Papers.arxiv_2302_04189
