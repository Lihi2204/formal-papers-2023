module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Jacek Gondzio, Filippo
   Zanetti, "A regularized Interior Point Method for sparse Optimal Transport on Graphs",
   arXiv:2307.05186, https://arxiv.org/abs/2307.05186v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2307_05186.Basic

import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning

/-!
# Primal Schur Inverse, Woodbury Operator-Norm Bounds, and Polynomial Newton Directions

First half of Section 3.1 (`Polynomial Complexity`, lines 709–873) of `arXiv:2307.05186v1`:

1. **Primal Schur matrix `H` and exact 3×3 block inverse `J⁻¹`**: definition of the symmetric
   positive-definite Schur matrix `primalSchurH`
   ($H = \rho I + \Theta^{-1} + \delta^{-1} A^\top A$),
   the 3×3 KKT Newton matrix `newtonKKTMatrix` ($J$) and its explicit block inverse
   `newtonKKTMatrixInv` ($J^{-1}$) via `Matrix.fromBlocks3`, the exact matrix identity
   `newtonKKTMatrix_mul_newtonKKTMatrixInv`, and closed-form vector recovery formulas for `dx`,
   `-dy`, and `ds` of any `IsInexactNewtonStep`.
2. **Sherman–Morrison–Woodbury identity and uniform `O(1)` operator-norm bounds**: exact
   Woodbury expansion `primalSchurH_inv_woodbury` using `Matrix.PosDef.woodbury_inv`, the paper's
   Woodbury operator-norm bound `l2_opNorm_primalSchurH_inv_le_woodbury`, the sharper SPD bound
   `l2_opNorm_primalSchurH_inv_le_inv_rho`, the scaling-product bound
   `l2_opNorm_invScaling_mul_primalSchurH_inv_le`, and the quadratic-form bound
   `vecNorm_primalSchurH_inv_mulVec_sqrt_scaling_le`.
3. **Polynomial Newton-direction bounds (Theorem 3, )**:
   dimension-independent constants `woodburyNormBound`, `invScalingSchurBound`, `schurConst`,
   `polyDxConst`, `polyDyConst`, `polyDsConst`, and
   `polyNewtonConst = polyDxConst + polyDyConst + polyDsConst` (depending solely on the operator
   norms `‖A‖`, `‖Aᵀ‖` and algorithm parameters, never on `Fintype.card n`), proving
   `poly_newton_direction_bound` (`stackedNorm3 dx dy ds ≤ C₆ * n * √μ`), together with a
   `Fin 2` non-vacuity witness.

## Main declarations

- Primal Schur matrix and 3×3 KKT block inverse:
  `Papers.arxiv_2307_05186.primalSchurH`,
  `Papers.arxiv_2307_05186.isSymm_primalSchurH`,
  `Papers.arxiv_2307_05186.posDef_primalSchurH`,
  `Papers.arxiv_2307_05186.isUnit_primalSchurH`,
  `Papers.arxiv_2307_05186.newtonKKTMatrix`,
  `Papers.arxiv_2307_05186.newtonKKTMatrixInv`,
  `Papers.arxiv_2307_05186.newtonKKTMatrix_mul_newtonKKTMatrixInv`,
  `Papers.arxiv_2307_05186.newtonKKTMatrix_inv_eq`,
  `Papers.arxiv_2307_05186.IsInexactNewtonStep.dx_eq_primalSchurH_inv`,
  `Papers.arxiv_2307_05186.IsInexactNewtonStep.neg_dy_eq_primalSchurH_inv`,
  `Papers.arxiv_2307_05186.IsInexactNewtonStep.ds_eq_primalSchurH_inv`.
- Woodbury identity and uniform operator-norm bounds:
  `Papers.arxiv_2307_05186.primalSchurH_inv_woodbury`,
  `Papers.arxiv_2307_05186.woodburyNormBound`,
  `Papers.arxiv_2307_05186.invScalingSchurBound`,
  `Papers.arxiv_2307_05186.schurConst`,
  `Papers.arxiv_2307_05186.l2_opNorm_primalSchurH_inv_le_woodbury`,
  `Papers.arxiv_2307_05186.l2_opNorm_primalSchurH_inv_le_inv_rho`,
  `Papers.arxiv_2307_05186.l2_opNorm_invScaling_mul_primalSchurH_inv_le`,
  `Papers.arxiv_2307_05186.vecNorm_primalSchurH_inv_mulVec_sqrt_scaling_le`.
- Polynomial Newton-direction bounds and witness:
  `Papers.arxiv_2307_05186.stackedNorm3`,
  `Papers.arxiv_2307_05186.polyDxConst`,
  `Papers.arxiv_2307_05186.polyDyConst`,
  `Papers.arxiv_2307_05186.polyDsConst`,
  `Papers.arxiv_2307_05186.polyNewtonConst`,
  `Papers.arxiv_2307_05186.poly_newton_direction_bound`,
  `Papers.arxiv_2307_05186.exists_newton_bounds_witness_fin_two`.

## Source correspondence

Corresponds to `arXiv:2307.05186v1`, Section 3.1 (`Polynomial Complexity`, lines 714–873):
- Lines 714–740: `primalSchurH`,
  `isSymm_primalSchurH`, `posDef_primalSchurH`, `isUnit_primalSchurH`, `newtonKKTMatrix`,
  `newtonKKTMatrixInv`, `newtonKKTMatrix_mul_newtonKKTMatrixInv`, `newtonKKTMatrix_inv_eq`,
  `IsInexactNewtonStep.dx_eq_primalSchurH_inv`,
  `IsInexactNewtonStep.neg_dy_eq_primalSchurH_inv`,
  `IsInexactNewtonStep.ds_eq_primalSchurH_inv`.
- Lemma (lines 744–769, ): `primalSchurH_inv_woodbury`,
  `woodburyNormBound`, `l2_opNorm_primalSchurH_inv_le_woodbury`,
  `l2_opNorm_primalSchurH_inv_le_inv_rho`.
- Corollary (lines 771–790): `invScalingSchurBound`, `schurConst`,
  `l2_opNorm_invScaling_mul_primalSchurH_inv_le`,
  `vecNorm_primalSchurH_inv_mulVec_sqrt_scaling_le`.
- Theorem 3 (, lines 801–873): `stackedNorm3`, `polyDxConst`,
  `polyDyConst`, `polyDsConst`, `polyNewtonConst`, `poly_newton_direction_bound`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2307_05186

open Optimization.InteriorPoint

/-! ### 1. Primal Schur Matrix `H` and Exact 3×3 Block Inverse `J⁻¹` -/

section PrimalSchurAndKKT

variable {m n : Type*}

/-- Primal Schur complement matrix `H = ρ • 1 + Θ⁻¹ + δ⁻¹ • (Aᵀ * A)` appearing in the exact
inverse of the 3×3 regularized KKT Newton system. -/
noncomputable def primalSchurH [Fintype m] [DecidableEq n] (A : Matrix m n ℝ) (ρ δ : ℝ)
    (x s : n → ℝ) : Matrix n n ℝ :=
  ρ • (1 : Matrix n n ℝ) + ipmScalingInvDiag x s + δ⁻¹ • (Aᵀ * A)

/-- Definitional unfolding of `primalSchurH`. -/
theorem primalSchurH_def [Fintype m] [DecidableEq n] (A : Matrix m n ℝ) (ρ δ : ℝ)
    (x s : n → ℝ) :
    primalSchurH A ρ δ x s = ρ • (1 : Matrix n n ℝ) + ipmScalingInvDiag x s + δ⁻¹ • (Aᵀ * A) :=
  rfl

/-- `primalSchurH A ρ δ x s` is symmetric. -/
theorem isSymm_primalSchurH [Fintype m] [DecidableEq n] (A : Matrix m n ℝ) (ρ δ : ℝ)
    (x s : n → ℝ) : (primalSchurH A ρ δ x s).IsSymm := by
  have hρ : (ρ • (1 : Matrix n n ℝ)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  have hAtA : (δ⁻¹ • (Aᵀ * A)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [primalSchurH_def]
  exact (hρ.add (isSymm_ipmScalingInvDiag x s)).add hAtA

/-- `primalSchurH A ρ δ x s` is positive definite whenever `0 < ρ`, `0 < δ`, and `x, s > 0`. -/
theorem posDef_primalSchurH [Fintype m] [Finite n] [DecidableEq n] (A : Matrix m n ℝ)
    {ρ δ : ℝ} {x s : n → ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ i, 0 < x i ∧ 0 < s i) :
    (primalSchurH A ρ δ x s).PosDef := by
  have hdiag : ρ • (1 : Matrix n n ℝ) + ipmScalingInvDiag x s =
      Matrix.diagonal (fun i ↦ ρ + s i / x i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [ipmScalingInvDiag_def]
    · simp [ipmScalingInvDiag_def, hij]
  have hpd1 : (ρ • (1 : Matrix n n ℝ) + ipmScalingInvDiag x s).PosDef := by
    rw [hdiag, Matrix.posDef_diagonal_iff]
    exact fun i ↦ add_pos hρ (div_pos (hxs i).2 (hxs i).1)
  have hpsd2 : (δ⁻¹ • (Aᵀ * A)).PosSemidef := by
    have hAtA : (Aᵀ * A).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self A
    exact hAtA.smul (inv_nonneg.mpr hδ.le)
  rw [primalSchurH_def]
  exact hpd1.add_posSemidef hpsd2

/-- `primalSchurH A ρ δ x s` is invertible whenever `0 < ρ`, `0 < δ`, and `x, s > 0`. -/
theorem isUnit_primalSchurH [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    {ρ δ : ℝ} {x s : n → ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ i, 0 < x i ∧ 0 < s i) :
    IsUnit (primalSchurH A ρ δ x s) :=
  (posDef_primalSchurH A hρ hδ hxs).isUnit

/-- The 3×3 regularized KKT Newton matrix `J` on `(n ⊕ m) ⊕ n` in the sign-flipped variable order
`[Δx, -Δy, Δs]ᵀ`. -/
def newtonKKTMatrix [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (ρ δ : ℝ)
    (x s : n → ℝ) : Matrix ((n ⊕ m) ⊕ n) ((n ⊕ m) ⊕ n) ℝ :=
  Matrix.fromBlocks3
    (ρ • (1 : Matrix n n ℝ)) Aᵀ (-1 : Matrix n n ℝ)
    A (-(δ • (1 : Matrix m m ℝ))) (0 : Matrix m n ℝ)
    (Matrix.diagonal s) (0 : Matrix n m ℝ) (Matrix.diagonal x)

/-- Definitional unfolding of `newtonKKTMatrix`. -/
theorem newtonKKTMatrix_def [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (ρ δ : ℝ)
    (x s : n → ℝ) :
    newtonKKTMatrix A ρ δ x s =
      Matrix.fromBlocks3
        (ρ • (1 : Matrix n n ℝ)) Aᵀ (-1 : Matrix n n ℝ)
        A (-(δ • (1 : Matrix m m ℝ))) (0 : Matrix m n ℝ)
        (Matrix.diagonal s) (0 : Matrix n m ℝ) (Matrix.diagonal x) := rfl

/-- Explicit 3×3 block inverse `J⁻¹` of `newtonKKTMatrix A ρ δ x s`, expressed in terms of
`H := primalSchurH A ρ δ x s`. -/
noncomputable def newtonKKTMatrixInv [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (ρ δ : ℝ) (x s : n → ℝ) :
    Matrix ((n ⊕ m) ⊕ n) ((n ⊕ m) ⊕ n) ℝ :=
  let Hi := (primalSchurH A ρ δ x s)⁻¹
  let Xi := Matrix.diagonal (fun i ↦ (x i)⁻¹)
  let Θi := ipmScalingInvDiag x s
  Matrix.fromBlocks3
    Hi (δ⁻¹ • (Hi * Aᵀ)) (Hi * Xi)
    (δ⁻¹ • (A * Hi)) ((δ⁻¹ ^ 2) • (A * Hi * Aᵀ) - δ⁻¹ • (1 : Matrix m m ℝ)) (δ⁻¹ • (A * Hi * Xi))
    (-(Θi * Hi)) (-(δ⁻¹ • (Θi * Hi * Aᵀ))) ((1 - Θi * Hi) * Xi)

/-- Definitional unfolding of `newtonKKTMatrixInv`. -/
theorem newtonKKTMatrixInv_def [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (ρ δ : ℝ) (x s : n → ℝ) :
    newtonKKTMatrixInv A ρ δ x s =
      let Hi := (primalSchurH A ρ δ x s)⁻¹
      let Xi := Matrix.diagonal (fun i ↦ (x i)⁻¹)
      let Θi := ipmScalingInvDiag x s
      Matrix.fromBlocks3
        Hi (δ⁻¹ • (Hi * Aᵀ)) (Hi * Xi)
        (δ⁻¹ • (A * Hi)) ((δ⁻¹ ^ 2) • (A * Hi * Aᵀ) - δ⁻¹ • (1 : Matrix m m ℝ))
        (δ⁻¹ • (A * Hi * Xi))
        (-(Θi * Hi)) (-(δ⁻¹ • (Θi * Hi * Aᵀ))) ((1 - Θi * Hi) * Xi) := rfl

private theorem diagonal_x_mul_ipmScalingInvDiag [Fintype n] [DecidableEq n]
    {x s : n → ℝ} (hx : ∀ i, x i ≠ 0) :
    Matrix.diagonal x * ipmScalingInvDiag x s = Matrix.diagonal s := by
  rw [ipmScalingInvDiag_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; exact mul_div_cancel₀ (s i) (hx i)

private theorem diagonal_x_mul_inv_diagonal_x [Fintype n] [DecidableEq n]
    {x : n → ℝ} (hx : ∀ i, x i ≠ 0) :
    Matrix.diagonal x * Matrix.diagonal (fun i ↦ (x i)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  exact mul_inv_cancel₀ (hx i)

/-- Exact 3×3 block matrix identity `J * J⁻¹ = 1` for `newtonKKTMatrix` and `newtonKKTMatrixInv`
whenever `0 < ρ`, `0 < δ`, and `x, s > 0`. -/
theorem newtonKKTMatrix_mul_newtonKKTMatrixInv [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) {ρ δ : ℝ} {x s : n → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ i, 0 < x i ∧ 0 < s i) :
    newtonKKTMatrix A ρ δ x s * newtonKKTMatrixInv A ρ δ x s = 1 := by
  have hHdet : IsUnit (primalSchurH A ρ δ x s).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_primalSchurH A hρ hδ hxs)
  have hHH : primalSchurH A ρ δ x s * (primalSchurH A ρ δ x s)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hHdet
  have hδne : δ ≠ 0 := hδ.ne'
  have hxne : ∀ i, x i ≠ 0 := fun i ↦ (hxs i).1.ne'
  set H := primalSchurH A ρ δ x s
  set Hi := H⁻¹
  set Xi := Matrix.diagonal (fun i ↦ (x i)⁻¹)
  set Θi := ipmScalingInvDiag x s
  have hXΘ : Matrix.diagonal x * Θi = Matrix.diagonal s := diagonal_x_mul_ipmScalingInvDiag hxne
  have hXXi : Matrix.diagonal x * Xi = 1 := diagonal_x_mul_inv_diagonal_x hxne
  have hHsplit : ρ • (1 : Matrix n n ℝ) + δ⁻¹ • (Aᵀ * A) + Θi = H := by
    rw [show H = ρ • (1 : Matrix n n ℝ) + Θi + δ⁻¹ • (Aᵀ * A) from rfl]; abel
  rw [newtonKKTMatrix_def, newtonKKTMatrixInv_def]
  dsimp only
  rw [Matrix.fromBlocks3_mul, ← Matrix.fromBlocks3_one, Matrix.fromBlocks3_ext_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      (ρ • (1 : Matrix n n ℝ)) * Hi + Aᵀ * (δ⁻¹ • (A * Hi)) +
          (-1 : Matrix n n ℝ) * -(Θi * Hi)
          = (ρ • (1 : Matrix n n ℝ) + δ⁻¹ • (Aᵀ * A) + Θi) * Hi := by
            simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
              Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = H * Hi := by rw [hHsplit]
      _ = 1 := hHH
  · have hstep : (ρ • (1 : Matrix n n ℝ)) * (δ⁻¹ • (Hi * Aᵀ)) +
        Aᵀ * ((δ⁻¹ ^ 2) • (A * Hi * Aᵀ) - δ⁻¹ • (1 : Matrix m m ℝ)) +
        (-1 : Matrix n n ℝ) * -(δ⁻¹ • (Θi * Hi * Aᵀ)) =
        δ⁻¹ • ((ρ • (1 : Matrix n n ℝ) + δ⁻¹ • (Aᵀ * A) + Θi) * Hi * Aᵀ - Aᵀ) := by
      simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_neg,
        smul_sub, smul_add, smul_smul, sq, Matrix.mul_assoc]
      abel
    rw [hstep, hHsplit, hHH, Matrix.one_mul, sub_self, smul_zero]
  · have hstep : (ρ • (1 : Matrix n n ℝ)) * (Hi * Xi) + Aᵀ * (δ⁻¹ • (A * Hi * Xi)) +
        (-1 : Matrix n n ℝ) * ((1 - Θi * Hi) * Xi) =
        ((ρ • (1 : Matrix n n ℝ) + δ⁻¹ • (Aᵀ * A) + Θi) * Hi - 1) * Xi := by
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.neg_mul, Matrix.mul_assoc]
      abel
    rw [hstep, hHsplit, hHH, sub_self, Matrix.zero_mul]
  · simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.zero_mul,
      add_zero, smul_neg, smul_smul, inv_mul_cancel₀ hδne, one_smul, add_neg_cancel]
  · have hδ2 : δ⁻¹ ^ 2 * δ = δ⁻¹ := by rw [sq, mul_assoc, inv_mul_cancel₀ hδne, mul_one]
    simp only [Matrix.mul_sub, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.zero_mul, add_zero, smul_neg, smul_smul, hδ2,
      inv_mul_cancel₀ hδne, one_smul, Matrix.mul_assoc]
    abel
  · simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.zero_mul,
      add_zero, smul_neg, smul_smul, inv_mul_cancel₀ hδne, one_smul, Matrix.mul_assoc,
      add_neg_cancel]
  · rw [Matrix.zero_mul, add_zero, Matrix.mul_neg, ← Matrix.mul_assoc, hXΘ, add_neg_cancel]
  · rw [Matrix.zero_mul, add_zero, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_smul,
      ← Matrix.mul_assoc (Matrix.diagonal x), ← Matrix.mul_assoc (Matrix.diagonal x), hXΘ,
      Matrix.mul_assoc, add_neg_cancel]
  · rw [Matrix.zero_mul, add_zero, ← Matrix.mul_assoc (Matrix.diagonal x), Matrix.mul_sub,
      Matrix.mul_one, ← Matrix.mul_assoc (Matrix.diagonal x), hXΘ, Matrix.sub_mul, hXXi,
      Matrix.mul_assoc (Matrix.diagonal s)]
    abel

/-- The matrix inverse of `newtonKKTMatrix A ρ δ x s` equals `newtonKKTMatrixInv A ρ δ x s`. -/
theorem newtonKKTMatrix_inv_eq [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) {ρ δ : ℝ} {x s : n → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ i, 0 < x i ∧ 0 < s i) :
    (newtonKKTMatrix A ρ δ x s)⁻¹ = newtonKKTMatrixInv A ρ δ x s :=
  Matrix.inv_eq_right_inv (newtonKKTMatrix_mul_newtonKKTMatrixInv A hρ hδ hxs)

/-- Reverse block inverse identity `J⁻¹ * J = 1`. -/
theorem newtonKKTMatrixInv_mul_newtonKKTMatrix [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) {ρ δ : ℝ} {x s : n → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ i, 0 < x i ∧ 0 < s i) :
    newtonKKTMatrixInv A ρ δ x s * newtonKKTMatrix A ρ δ x s = 1 :=
  mul_eq_one_comm.mp (newtonKKTMatrix_mul_newtonKKTMatrixInv A hρ hδ hxs)

/-- Any `IsInexactNewtonStep` satisfies the 3×3 block matrix equation
`newtonKKTMatrix A ρ δ x s *ᵥ vec3 dx (-dy) ds = vec3 ξd (ξp + ζ) ξc`. -/
theorem IsInexactNewtonStep.newtonKKTMatrix_mulVec [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} {σ : ℝ} {ζ : m → ℝ}
    {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (h : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds) :
    newtonKKTMatrix A ρ δ x s *ᵥ Matrix.vec3 dx (-dy) ds =
      Matrix.vec3 (rhsDual A c ρ xk x y s) (rhsPrimal A b δ yk x y + ζ) (rhsComp x s σ) := by
  rw [newtonKKTMatrix_def, Matrix.fromBlocks3_mulVec_vec3, Matrix.vec3_ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg, Matrix.neg_mulVec,
      sub_eq_add_neg] using h.dual_eq
  · simpa only [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg,
      Matrix.zero_mulVec, add_zero, neg_neg, smul_neg] using h.primal_eq
  · ext i
    simp only [Matrix.mulVec_diagonal, Matrix.zero_mulVec, Pi.add_apply, add_zero]
    exact h.comp_eq i

private theorem diagonal_inv_mulVec [Fintype n] [DecidableEq n] (x u : n → ℝ) :
    Matrix.diagonal (fun i ↦ (x i)⁻¹) *ᵥ u = fun i ↦ u i / x i := by
  ext i; simp only [Matrix.mulVec_diagonal, div_eq_inv_mul]

private theorem IsInexactNewtonStep.vec3_eq_newtonKKTMatrixInv_mulVec [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} {σ : ℝ} {ζ : m → ℝ}
    {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ i, 0 < x i ∧ 0 < s i)
    (h : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds) :
    dx = (primalSchurH A ρ δ x s)⁻¹ *ᵥ rhsDual A c ρ xk x y s +
        (δ⁻¹ • ((primalSchurH A ρ δ x s)⁻¹ * Aᵀ)) *ᵥ (rhsPrimal A b δ yk x y + ζ) +
        ((primalSchurH A ρ δ x s)⁻¹ * Matrix.diagonal (fun i ↦ (x i)⁻¹)) *ᵥ rhsComp x s σ ∧
      -dy = (δ⁻¹ • (A * (primalSchurH A ρ δ x s)⁻¹)) *ᵥ rhsDual A c ρ xk x y s +
        ((δ⁻¹ ^ 2) • (A * (primalSchurH A ρ δ x s)⁻¹ * Aᵀ) - δ⁻¹ • (1 : Matrix m m ℝ)) *ᵥ
          (rhsPrimal A b δ yk x y + ζ) +
        (δ⁻¹ • (A * (primalSchurH A ρ δ x s)⁻¹ * Matrix.diagonal (fun i ↦ (x i)⁻¹))) *ᵥ
          rhsComp x s σ ∧
      ds = (-(ipmScalingInvDiag x s * (primalSchurH A ρ δ x s)⁻¹)) *ᵥ rhsDual A c ρ xk x y s +
        (-(δ⁻¹ • (ipmScalingInvDiag x s * (primalSchurH A ρ δ x s)⁻¹ * Aᵀ))) *ᵥ
          (rhsPrimal A b δ yk x y + ζ) +
        ((1 - ipmScalingInvDiag x s * (primalSchurH A ρ δ x s)⁻¹) *
          Matrix.diagonal (fun i ↦ (x i)⁻¹)) *ᵥ rhsComp x s σ := by
  have hsol := congrArg (newtonKKTMatrixInv A ρ δ x s *ᵥ ·) h.newtonKKTMatrix_mulVec
  rw [Matrix.mulVec_mulVec, newtonKKTMatrixInv_mul_newtonKKTMatrix A hρ hδ hxs,
    Matrix.one_mulVec, newtonKKTMatrixInv_def] at hsol
  dsimp only at hsol
  rwa [Matrix.fromBlocks3_mulVec_vec3, Matrix.vec3_ext_iff] at hsol

/-- Explicit closed-form formula for the primal step `dx` of an inexact Newton step in terms of
`H⁻¹`. -/
theorem IsInexactNewtonStep.dx_eq_primalSchurH_inv [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} {σ : ℝ} {ζ : m → ℝ}
    {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ i, 0 < x i ∧ 0 < s i)
    (h : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds) :
    dx = (primalSchurH A ρ δ x s)⁻¹ *ᵥ rhsDual A c ρ xk x y s +
      δ⁻¹ • ((primalSchurH A ρ δ x s)⁻¹ *ᵥ (Aᵀ *ᵥ (rhsPrimal A b δ yk x y + ζ))) +
      (primalSchurH A ρ δ x s)⁻¹ *ᵥ (fun i ↦ rhsComp x s σ i / x i) := by
  classical
  simpa only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, diagonal_inv_mulVec] using
    (h.vec3_eq_newtonKKTMatrixInv_mulVec hρ hδ hxs).1

/-- Explicit closed-form formula for the negated dual step `-dy` of an inexact Newton step in terms
of `H⁻¹`. -/
theorem IsInexactNewtonStep.neg_dy_eq_primalSchurH_inv [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} {σ : ℝ} {ζ : m → ℝ}
    {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ i, 0 < x i ∧ 0 < s i)
    (h : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds) :
    -dy = δ⁻¹ • (A *ᵥ ((primalSchurH A ρ δ x s)⁻¹ *ᵥ rhsDual A c ρ xk x y s)) +
      ((δ⁻¹ ^ 2) • (A * (primalSchurH A ρ δ x s)⁻¹ * Aᵀ) - δ⁻¹ • (1 : Matrix m m ℝ)) *ᵥ
        (rhsPrimal A b δ yk x y + ζ) +
      δ⁻¹ • (A *ᵥ ((primalSchurH A ρ δ x s)⁻¹ *ᵥ (fun i ↦ rhsComp x s σ i / x i))) := by
  simpa only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, diagonal_inv_mulVec] using
    (h.vec3_eq_newtonKKTMatrixInv_mulVec hρ hδ hxs).2.1

/-- Explicit closed-form formula for the slack step `ds` of an inexact Newton step in terms of
`H⁻¹`. -/
theorem IsInexactNewtonStep.ds_eq_primalSchurH_inv [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} {σ : ℝ} {ζ : m → ℝ}
    {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ i, 0 < x i ∧ 0 < s i)
    (h : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds) :
    ds = -(ipmScalingInvDiag x s * (primalSchurH A ρ δ x s)⁻¹) *ᵥ rhsDual A c ρ xk x y s -
      δ⁻¹ • ((ipmScalingInvDiag x s * (primalSchurH A ρ δ x s)⁻¹ * Aᵀ) *ᵥ
        (rhsPrimal A b δ yk x y + ζ)) +
      (1 - ipmScalingInvDiag x s * (primalSchurH A ρ δ x s)⁻¹) *ᵥ
        (fun i ↦ rhsComp x s σ i / x i) := by
  classical
  have h3 := (h.vec3_eq_newtonKKTMatrixInv_mulVec hρ hδ hxs).2.2
  simp only [Matrix.neg_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    diagonal_inv_mulVec, sub_eq_add_neg] at h3 ⊢
  exact h3

end PrimalSchurAndKKT

/-! ### 2. Woodbury Identity and Uniform `O(1)` Operator-Norm Bounds -/

section WoodburyAndOpNorms

variable {m n p : Type*}

private theorem vecNorm_eq_euclidean_norm [Fintype n] (v : n → ℝ) :
    vecNorm v = ‖(WithLp.equiv 2 (n → ℝ)).symm v‖ := by
  have hsq : vecNorm v ^ 2 = ‖(WithLp.equiv 2 (n → ℝ)).symm v‖ ^ 2 := by
    rw [vecNorm_sq, EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.ge (vecNorm_nonneg v))

private theorem vecNorm_mulVec_le [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (v : n → ℝ) :
    vecNorm (M *ᵥ v) ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ * vecNorm v := by
  rw [vecNorm_eq_euclidean_norm (M *ᵥ v), vecNorm_eq_euclidean_norm v]
  simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
    WithLp.equiv_symm_apply, WithLp.ofLp_toLp] using
    M.toEuclideanLin.toContinuousLinearMap.le_opNorm ((WithLp.equiv 2 (n → ℝ)).symm v)

private theorem l2_opNorm_le_of_vecNorm_mulVec [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v : n → ℝ, vecNorm (M *ᵥ v) ≤ B * vecNorm v) :
    ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x ↦ ?_
  have hx := h (WithLp.equiv 2 (n → ℝ) x)
  rw [vecNorm_eq_euclidean_norm, vecNorm_eq_euclidean_norm] at hx
  simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
    WithLp.equiv_symm_apply, WithLp.equiv_apply, Equiv.symm_apply_apply] using hx

private theorem l2_opNorm_mul_le [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    ‖(A * B).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
  refine l2_opNorm_le_of_vecNorm_mulVec (A * B) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun v ↦ ?_
  calc
    vecNorm ((A * B) *ᵥ v) = vecNorm (A *ᵥ (B *ᵥ v)) := by rw [Matrix.mulVec_mulVec]
    _ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * vecNorm (B *ᵥ v) :=
      vecNorm_mulVec_le A (B *ᵥ v)
    _ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ *
        (‖B.toEuclideanLin.toContinuousLinearMap‖ * vecNorm v) :=
      mul_le_mul_of_nonneg_left (vecNorm_mulVec_le B v) (norm_nonneg _)
    _ = ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖B.toEuclideanLin.toContinuousLinearMap‖ *
        vecNorm v := by ring

private theorem l2_opNorm_sub_le [Fintype m] [Fintype n] [DecidableEq n] (A B : Matrix m n ℝ) :
    ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ + ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
  refine l2_opNorm_le_of_vecNorm_mulVec (A - B) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    fun v ↦ ?_
  have hsub : (A - B) *ᵥ v = A *ᵥ v + -(B *ᵥ v) := by rw [Matrix.sub_mulVec, sub_eq_add_neg]
  calc
    vecNorm ((A - B) *ᵥ v) = vecNorm (A *ᵥ v + -(B *ᵥ v)) := by rw [hsub]
    _ ≤ vecNorm (A *ᵥ v) + vecNorm (-(B *ᵥ v)) := vecNorm_add_le _ _
    _ = vecNorm (A *ᵥ v) + vecNorm (B *ᵥ v) := by rw [vecNorm_neg]
    _ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * vecNorm v +
        ‖B.toEuclideanLin.toContinuousLinearMap‖ * vecNorm v :=
      add_le_add (vecNorm_mulVec_le A v) (vecNorm_mulVec_le B v)
    _ = (‖A.toEuclideanLin.toContinuousLinearMap‖ + ‖B.toEuclideanLin.toContinuousLinearMap‖) *
        vecNorm v := by ring

private theorem l2_opNorm_smul_le [Fintype m] [Fintype n] [DecidableEq n]
    (c : ℝ) (A : Matrix m n ℝ) :
    ‖(c • A).toEuclideanLin.toContinuousLinearMap‖ ≤
      |c| * ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  refine l2_opNorm_le_of_vecNorm_mulVec (c • A) (mul_nonneg (abs_nonneg c) (norm_nonneg _))
    fun v ↦ ?_
  calc
    vecNorm ((c • A) *ᵥ v) = |c| * vecNorm (A *ᵥ v) := by rw [Matrix.smul_mulVec, vecNorm_smul]
    _ ≤ |c| * (‖A.toEuclideanLin.toContinuousLinearMap‖ * vecNorm v) :=
      mul_le_mul_of_nonneg_left (vecNorm_mulVec_le A v) (abs_nonneg c)
    _ = |c| * ‖A.toEuclideanLin.toContinuousLinearMap‖ * vecNorm v := by ring

private theorem l2_opNorm_one_le [Fintype n] [DecidableEq n] :
    ‖(1 : Matrix n n ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  refine l2_opNorm_le_of_vecNorm_mulVec (1 : Matrix n n ℝ) zero_le_one fun v ↦ ?_
  rw [Matrix.one_mulVec, one_mul]

private theorem l2_opNorm_diagonal_le [Fintype n] [DecidableEq n]
    (d : n → ℝ) {B : ℝ} (hB : 0 ≤ B) (hd : ∀ i, |d i| ≤ B) :
    ‖(Matrix.diagonal d).toEuclideanLin.toContinuousLinearMap‖ ≤ B := by
  refine l2_opNorm_le_of_vecNorm_mulVec (Matrix.diagonal d) hB fun v ↦ ?_
  have hsq : vecNorm (Matrix.diagonal d *ᵥ v) ^ 2 ≤ (B * vecNorm v) ^ 2 := by
    rw [vecNorm_sq, mul_pow, vecNorm_sq]
    simp only [Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdi : d i ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (d i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
    calc
      d i * v i * (d i * v i) = d i ^ 2 * (v i * v i) := by ring
      _ ≤ B ^ 2 * (v i * v i) := mul_le_mul_of_nonneg_right hdi (mul_self_nonneg (v i))
  exact le_of_sq_le_sq hsq (mul_nonneg hB (vecNorm_nonneg v))

private theorem dotProduct_le_vecNorm_mul [Fintype n] (u v : n → ℝ) :
    u ⬝ᵥ v ≤ vecNorm u * vecNorm v := by
  simpa only [dotProduct, vecNorm_def, sq] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ u v

private theorem l2_opNorm_inv_le_of_lower_quad [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) {c : ℝ} (hc : 0 < c)
    (hquad : ∀ z : n → ℝ, c * (z ⬝ᵥ z) ≤ z ⬝ᵥ (M *ᵥ z)) :
    ‖M⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ c⁻¹ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine l2_opNorm_le_of_vecNorm_mulVec M⁻¹ (inv_nonneg.mpr hc.le) fun v ↦ ?_
  set z := M⁻¹ *ᵥ v
  have hMz : M *ᵥ z = v := by
    rw [show z = M⁻¹ *ᵥ v from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet,
      Matrix.one_mulVec]
  have h1 : c * vecNorm z ^ 2 ≤ vecNorm z * vecNorm v := by
    rw [vecNorm_sq]
    exact (hquad z).trans (by rw [hMz]; exact dotProduct_le_vecNorm_mul z v)
  rcases eq_or_lt_of_le (vecNorm_nonneg z) with hz0 | hzpos
  · rw [← hz0]; exact mul_nonneg (inv_nonneg.mpr hc.le) (vecNorm_nonneg v)
  · have h2 : c * vecNorm z ≤ vecNorm v := by nlinarith
    rw [inv_mul_eq_div, le_div_iff₀ hc]; linarith

/-- Sherman–Morrison–Woodbury identity for `(primalSchurH A ρ δ x s)⁻¹`:
`H⁻¹ = D - δ⁻¹ • (D * Aᵀ * (1 + δ⁻¹ • (A * D * Aᵀ))⁻¹ * A * D)` where `D = regDiag ρ x s`,
valid whenever `0 < ρ`, `0 < δ`, and `x, s > 0`. -/
theorem primalSchurH_inv_woodbury [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) {ρ δ : ℝ} {x s : n → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ i, 0 < x i ∧ 0 < s i) :
    (primalSchurH A ρ δ x s)⁻¹ =
      regDiag ρ x s -
        δ⁻¹ • (regDiag ρ x s * Aᵀ *
          (1 + δ⁻¹ • (A * regDiag ρ x s * Aᵀ))⁻¹ * A * regDiag ρ x s) := by
  set D0 : Matrix n n ℝ := ρ • (1 : Matrix n n ℝ) + ipmScalingInvDiag x s
  set D : Matrix n n ℝ := regDiag ρ x s
  have hD0_inv : D0⁻¹ = D := by
    rw [show D0 = ipmScalingInvDiag x s + ρ • (1 : Matrix n n ℝ) from add_comm _ _]
    exact inv_ipmScalingInvDiag_add_smul_one hρ hxs
  have hD0_pd : D0.PosDef := by
    have hdiag : D0 = Matrix.diagonal (fun i ↦ ρ + s i / x i) := by
      ext i j; by_cases hij : i = j <;> simp [D0, ipmScalingInvDiag_def, hij]
    rw [hdiag, Matrix.posDef_diagonal_iff]
    exact fun i ↦ add_pos hρ (div_pos (hxs i).2 (hxs i).1)
  have hC_pd : (δ • (1 : Matrix m m ℝ)).PosDef := by
    have hdiag : δ • (1 : Matrix m m ℝ) = Matrix.diagonal (fun _ : m ↦ δ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.posDef_diagonal_iff]; exact fun _ ↦ hδ
  have hC_inv : (δ • (1 : Matrix m m ℝ))⁻¹ = δ⁻¹ • (1 : Matrix m m ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hδ.ne',
      one_smul]
  have hH_eq : primalSchurH A ρ δ x s = D0 + Aᵀ * (δ • (1 : Matrix m m ℝ))⁻¹ * Aᵀᵀ := by
    rw [primalSchurH_def, hC_inv, Matrix.transpose_transpose, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul]
  have hwood := hD0_pd.woodbury_inv hC_pd Aᵀ
  rw [← hH_eq, hD0_inv, Matrix.transpose_transpose] at hwood
  have hcap : (δ • (1 : Matrix m m ℝ) + A * D * Aᵀ)⁻¹ =
      δ⁻¹ • (1 + δ⁻¹ • (A * D * Aᵀ))⁻¹ := by
    have hfactor : δ • (1 : Matrix m m ℝ) + A * D * Aᵀ = δ • (1 + δ⁻¹ • (A * D * Aᵀ)) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
    have hM_pd : (1 + δ⁻¹ • (A * D * Aᵀ)).PosDef := by
      have hquad : (A * D * Aᵀ).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (posDef_regDiag hρ hxs).posSemidef.mul_mul_conjTranspose_same A
      exact Matrix.PosDef.one.add_posSemidef (hquad.smul (inv_nonneg.mpr hδ.le))
    have hM_det : IsUnit (1 + δ⁻¹ • (A * D * Aᵀ)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hM_pd.isUnit
    rw [hfactor]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul,
      Matrix.mul_nonsing_inv _ hM_det]
  rw [hwood, hcap]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Dimension-independent Woodbury upper-bound constant
`(1 / ρ) * (1 + (1 / (δ * ρ)) * nAT * nA)` for `‖H⁻¹‖`. -/
noncomputable def woodburyNormBound (nA nAT ρ δ : ℝ) : ℝ :=
  (1 / ρ) * (1 + (1 / (δ * ρ)) * nAT * nA)

/-- Definitional unfolding of `woodburyNormBound`. -/
theorem woodburyNormBound_def (nA nAT ρ δ : ℝ) :
    woodburyNormBound nA nAT ρ δ = (1 / ρ) * (1 + (1 / (δ * ρ)) * nAT * nA) := rfl

/-- Dimension-independent upper-bound constant `1 + (1 / (δ * ρ)) * nAT * nA` for `‖Θ⁻¹ H⁻¹‖`. -/
noncomputable def invScalingSchurBound (nA nAT ρ δ : ℝ) : ℝ :=
  1 + (1 / (δ * ρ)) * nAT * nA

/-- Definitional unfolding of `invScalingSchurBound`. -/
theorem invScalingSchurBound_def (nA nAT ρ δ : ℝ) :
    invScalingSchurBound nA nAT ρ δ = 1 + (1 / (δ * ρ)) * nAT * nA := rfl

/-- Combined uniform Schur constant `max (woodburyNormBound nA nAT ρ δ)
(invScalingSchurBound nA nAT ρ δ)`. -/
noncomputable def schurConst (nA nAT ρ δ : ℝ) : ℝ :=
  max (woodburyNormBound nA nAT ρ δ) (invScalingSchurBound nA nAT ρ δ)

/-- Definitional unfolding of `schurConst`. -/
theorem schurConst_def (nA nAT ρ δ : ℝ) :
    schurConst nA nAT ρ δ =
      max (woodburyNormBound nA nAT ρ δ) (invScalingSchurBound nA nAT ρ δ) := rfl

/-- `invScalingSchurBound nA nAT ρ δ ≥ 1` whenever `0 ≤ nA`, `0 ≤ nAT`, `0 < ρ`, and `0 < δ`. -/
theorem one_le_invScalingSchurBound {nA nAT ρ δ : ℝ} (hnA : 0 ≤ nA) (hnAT : 0 ≤ nAT)
    (hρ : 0 < ρ) (hδ : 0 < δ) : 1 ≤ invScalingSchurBound nA nAT ρ δ := by
  rw [invScalingSchurBound_def]
  have hterm : 0 ≤ (1 / (δ * ρ)) * nAT * nA :=
    mul_nonneg (mul_nonneg (div_nonneg zero_le_one (mul_pos hδ hρ).le) hnAT) hnA
  linarith

/-- `schurConst nA nAT ρ δ ≥ 1` whenever `0 ≤ nA`, `0 ≤ nAT`, `0 < ρ`, and `0 < δ`. -/
theorem one_le_schurConst {nA nAT ρ δ : ℝ} (hnA : 0 ≤ nA) (hnAT : 0 ≤ nAT)
    (hρ : 0 < ρ) (hδ : 0 < δ) : 1 ≤ schurConst nA nAT ρ δ :=
  (one_le_invScalingSchurBound hnA hnAT hρ hδ).trans (le_max_right _ _)

/-- `woodburyNormBound nA nAT ρ δ` is strictly positive whenever `0 ≤ nA`, `0 ≤ nAT`, `0 < ρ`,
and `0 < δ`. -/
theorem woodburyNormBound_pos {nA nAT ρ δ : ℝ} (hnA : 0 ≤ nA) (hnAT : 0 ≤ nAT)
    (hρ : 0 < ρ) (hδ : 0 < δ) : 0 < woodburyNormBound nA nAT ρ δ := by
  rw [woodburyNormBound_def]
  exact mul_pos (div_pos zero_lt_one hρ)
    (lt_of_lt_of_le zero_lt_one (one_le_invScalingSchurBound hnA hnAT hρ hδ))

/-- `schurConst nA nAT ρ δ` is strictly positive whenever `0 ≤ nA`, `0 ≤ nAT`, `0 < ρ`, and
`0 < δ`. -/
theorem schurConst_pos {nA nAT ρ δ : ℝ} (hnA : 0 ≤ nA) (hnAT : 0 ≤ nAT)
    (hρ : 0 < ρ) (hδ : 0 < δ) : 0 < schurConst nA nAT ρ δ :=
  lt_of_lt_of_le zero_lt_one (one_le_schurConst hnA hnAT hρ hδ)

private theorem l2_opNorm_regDiag_le [Fintype n] [DecidableEq n] {ρ : ℝ} {x s : n → ℝ}
    (hρ : 0 < ρ) (hxs : ∀ i, 0 < x i ∧ 0 < s i) :
    ‖(regDiag ρ x s).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 / ρ := by
  rw [regDiag_def]
  refine l2_opNorm_diagonal_le _ (div_nonneg zero_le_one hρ.le) fun i ↦ ?_
  have hpos : 0 < x i / (s i + ρ * x i) := by
    simpa only [regDiag_apply_same] using regDiag_diag_pos hρ hxs i
  have hlt : x i / (s i + ρ * x i) < 1 / ρ := by
    simpa only [regDiag_apply_same] using regDiag_diag_lt_inv_rho hρ hxs i
  rw [abs_of_pos hpos]; exact hlt.le

private theorem l2_opNorm_woodburyFactor_le [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) {ρ δ : ℝ} {x s : n → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ i, 0 < x i ∧ 0 < s i) :
    ‖(1 - δ⁻¹ • (Aᵀ * (1 + δ⁻¹ • (A * regDiag ρ x s * Aᵀ))⁻¹ * A *
        regDiag ρ x s)).toEuclideanLin.toContinuousLinearMap‖ ≤
      invScalingSchurBound ‖A.toEuclideanLin.toContinuousLinearMap‖
        ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ρ δ := by
  set D := regDiag ρ x s
  set M := (1 : Matrix m m ℝ) + δ⁻¹ • (A * D * Aᵀ)
  have hquad_psd : (A * D * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posDef_regDiag hρ hxs).posSemidef.mul_mul_conjTranspose_same A
  have hM_pd : M.PosDef := Matrix.PosDef.one.add_posSemidef (hquad_psd.smul (inv_nonneg.mpr hδ.le))
  have hMinv : ‖M⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    have hq : ∀ z : m → ℝ, (1 : ℝ) * (z ⬝ᵥ z) ≤ z ⬝ᵥ (M *ᵥ z) := fun z ↦ by
      rw [one_mul, show M = 1 + δ⁻¹ • (A * D * Aᵀ) from rfl, Matrix.add_mulVec, Matrix.one_mulVec,
        dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hnn : 0 ≤ z ⬝ᵥ ((A * D * Aᵀ) *ᵥ z) := by
        simpa only [star_trivial] using hquad_psd.dotProduct_mulVec_nonneg z
      linarith [mul_nonneg (inv_nonneg.mpr hδ.le) hnn]
    simpa only [inv_one] using l2_opNorm_inv_le_of_lower_quad hM_pd.isUnit zero_lt_one hq
  have hD_norm : ‖D.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 / ρ := l2_opNorm_regDiag_le hρ hxs
  have hprod : ‖(Aᵀ * M⁻¹ * A * D).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ * ‖A.toEuclideanLin.toContinuousLinearMap‖ *
        (1 / ρ) := by
    calc
      ‖(Aᵀ * M⁻¹ * A * D).toEuclideanLin.toContinuousLinearMap‖
          ≤ ‖(Aᵀ * M⁻¹ * A).toEuclideanLin.toContinuousLinearMap‖ *
            ‖D.toEuclideanLin.toContinuousLinearMap‖ := l2_opNorm_mul_le _ _
      _ ≤ (‖(Aᵀ * M⁻¹).toEuclideanLin.toContinuousLinearMap‖ *
            ‖A.toEuclideanLin.toContinuousLinearMap‖) * (1 / ρ) :=
          mul_le_mul (l2_opNorm_mul_le _ _) hD_norm (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ ((‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ *
            ‖M⁻¹.toEuclideanLin.toContinuousLinearMap‖) *
            ‖A.toEuclideanLin.toContinuousLinearMap‖) * (1 / ρ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (l2_opNorm_mul_le _ _) (norm_nonneg _))
            (div_nonneg zero_le_one hρ.le)
      _ ≤ ((‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ * 1) *
            ‖A.toEuclideanLin.toContinuousLinearMap‖) * (1 / ρ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hMinv (norm_nonneg _)) (norm_nonneg _))
            (div_nonneg zero_le_one hρ.le)
      _ = ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ *
          ‖A.toEuclideanLin.toContinuousLinearMap‖ * (1 / ρ) := by ring
  calc
    ‖(1 - δ⁻¹ • (Aᵀ * M⁻¹ * A * D)).toEuclideanLin.toContinuousLinearMap‖
        ≤ ‖(1 : Matrix n n ℝ).toEuclideanLin.toContinuousLinearMap‖ +
          ‖(δ⁻¹ • (Aᵀ * M⁻¹ * A * D)).toEuclideanLin.toContinuousLinearMap‖ :=
        l2_opNorm_sub_le _ _
    _ ≤ 1 + |δ⁻¹| * ‖(Aᵀ * M⁻¹ * A * D).toEuclideanLin.toContinuousLinearMap‖ :=
        add_le_add l2_opNorm_one_le (l2_opNorm_smul_le _ _)
    _ ≤ 1 + δ⁻¹ * (‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ *
          ‖A.toEuclideanLin.toContinuousLinearMap‖ * (1 / ρ)) := by
        rw [abs_of_pos (inv_pos.mpr hδ)]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hδ.le)) 1
    _ = invScalingSchurBound ‖A.toEuclideanLin.toContinuousLinearMap‖
          ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ρ δ := by
        rw [invScalingSchurBound_def]; field_simp

/-- Dimension-independent Woodbury operator-norm bound:
`‖H⁻¹‖ ≤ (1 / ρ) * (1 + (1 / (δ * ρ)) * ‖Aᵀ‖ * ‖A‖)` whenever `0 < ρ`, `0 < δ`, and `x, s > 0`. -/
theorem l2_opNorm_primalSchurH_inv_le_woodbury [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) {ρ δ : ℝ} {x s : n → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ i, 0 < x i ∧ 0 < s i) :
    ‖(primalSchurH A ρ δ x s)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤
      woodburyNormBound ‖A.toEuclideanLin.toContinuousLinearMap‖
        ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ρ δ := by
  have hfactor : (primalSchurH A ρ δ x s)⁻¹ =
      regDiag ρ x s *
        (1 - δ⁻¹ • (Aᵀ * (1 + δ⁻¹ • (A * regDiag ρ x s * Aᵀ))⁻¹ * A * regDiag ρ x s)) := by
    rw [primalSchurH_inv_woodbury A hρ hδ hxs, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
  rw [hfactor, woodburyNormBound_def, ← invScalingSchurBound_def]
  exact (l2_opNorm_mul_le _ _).trans (mul_le_mul (l2_opNorm_regDiag_le hρ hxs)
    (l2_opNorm_woodburyFactor_le A hρ hδ hxs) (norm_nonneg _) (div_nonneg zero_le_one hρ.le))

/-- **Sharper SPD bound on `‖H⁻¹‖`**: since `H ≥ ρ • 1`, we have `‖H⁻¹‖ ≤ 1 / ρ`. -/
theorem l2_opNorm_primalSchurH_inv_le_inv_rho [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {ρ δ : ℝ} {x s : n → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ i, 0 < x i ∧ 0 < s i) :
    ‖(primalSchurH A ρ δ x s)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 / ρ := by
  have hq : ∀ z : n → ℝ, ρ * (z ⬝ᵥ z) ≤ z ⬝ᵥ (primalSchurH A ρ δ x s *ᵥ z) := fun z ↦ by
    rw [primalSchurH_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h1 : 0 ≤ z ⬝ᵥ (ipmScalingInvDiag x s *ᵥ z) := by
      simp only [ipmScalingInvDiag_def, Matrix.mulVec_diagonal, dotProduct]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      nlinarith [(div_pos (hxs i).2 (hxs i).1).le, mul_self_nonneg (z i)]
    have h2 : 0 ≤ z ⬝ᵥ ((Aᵀ * A) *ᵥ z) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    linarith [mul_nonneg (inv_nonneg.mpr hδ.le) h2]
  simpa only [one_div] using
    l2_opNorm_inv_le_of_lower_quad (isUnit_primalSchurH A hρ hδ hxs) hρ hq

/-- Dimension-independent operator-norm bound on `Θ⁻¹ H⁻¹`:
`‖Θ⁻¹ H⁻¹‖ ≤ 1 + (1 / (δ * ρ)) * ‖Aᵀ‖ * ‖A‖` whenever `0 < ρ`, `0 < δ`, and `x, s > 0`. -/
theorem l2_opNorm_invScaling_mul_primalSchurH_inv_le [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) {ρ δ : ℝ} {x s : n → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ i, 0 < x i ∧ 0 < s i) :
    ‖(ipmScalingInvDiag x s * (primalSchurH A ρ δ x s)⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤
      invScalingSchurBound ‖A.toEuclideanLin.toContinuousLinearMap‖
        ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ρ δ := by
  have hfactor : ipmScalingInvDiag x s * (primalSchurH A ρ δ x s)⁻¹ =
      (ipmScalingInvDiag x s * regDiag ρ x s) *
        (1 - δ⁻¹ • (Aᵀ * (1 + δ⁻¹ • (A * regDiag ρ x s * Aᵀ))⁻¹ * A * regDiag ρ x s)) := by
    rw [primalSchurH_inv_woodbury A hρ hδ hxs, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_smul, Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
  have hΘD : ipmScalingInvDiag x s * regDiag ρ x s =
      Matrix.diagonal (fun i ↦ s i / (s i + ρ * x i)) := by
    rw [ipmScalingInvDiag_def, regDiag_def, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    have hxi : x i ≠ 0 := (hxs i).1.ne'
    have hden : s i + ρ * x i ≠ 0 := (add_pos (hxs i).2 (mul_pos hρ (hxs i).1)).ne'
    field_simp
  have hΘD_norm : ‖(ipmScalingInvDiag x s * regDiag ρ x s).toEuclideanLin.toContinuousLinearMap‖ ≤
      1 := by
    rw [hΘD]
    refine l2_opNorm_diagonal_le _ zero_le_one fun i ↦ ?_
    have hden : 0 < s i + ρ * x i := add_pos (hxs i).2 (mul_pos hρ (hxs i).1)
    rw [abs_of_pos (div_pos (hxs i).2 hden), div_le_one hden]
    linarith [mul_pos hρ (hxs i).1]
  rw [hfactor]
  simpa only [one_mul] using (l2_opNorm_mul_le _ _).trans
    (mul_le_mul hΘD_norm (l2_opNorm_woodburyFactor_le A hρ hδ hxs) (norm_nonneg _) zero_le_one)

/-- Quadratic-form bound on `H⁻¹ Θ⁻¹/²`: for any `w : n → ℝ`,
`vecNorm (H⁻¹ *ᵥ (fun i ↦ √(s i / x i) * w i)) ≤ (1 / (2 * √ρ)) * vecNorm w`. -/
theorem vecNorm_primalSchurH_inv_mulVec_sqrt_scaling_le [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {ρ δ : ℝ} {x s : n → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ i, 0 < x i ∧ 0 < s i) (w : n → ℝ) :
    vecNorm ((primalSchurH A ρ δ x s)⁻¹ *ᵥ (fun i ↦ Real.sqrt (s i / x i) * w i)) ≤
      (1 / (2 * Real.sqrt ρ)) * vecNorm w := by
  have hdet : IsUnit (primalSchurH A ρ δ x s).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_primalSchurH A hρ hδ hxs)
  set z : n → ℝ := (primalSchurH A ρ δ x s)⁻¹ *ᵥ (fun i ↦ Real.sqrt (s i / x i) * w i)
  set u : n → ℝ := fun i ↦ Real.sqrt (s i / x i) * z i
  have hHz : primalSchurH A ρ δ x s *ᵥ z = fun i ↦ Real.sqrt (s i / x i) * w i := by
    rw [show z = (primalSchurH A ρ δ x s)⁻¹ *ᵥ (fun i ↦ Real.sqrt (s i / x i) * w i) from rfl,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hrhs : z ⬝ᵥ (primalSchurH A ρ δ x s *ᵥ z) = u ⬝ᵥ w := by
    rw [hHz]; simp only [u, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlhs : ρ * vecNorm z ^ 2 + vecNorm u ^ 2 ≤ z ⬝ᵥ (primalSchurH A ρ δ x s *ᵥ z) := by
    rw [vecNorm_sq, vecNorm_sq, primalSchurH_def, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hΘ : z ⬝ᵥ (ipmScalingInvDiag x s *ᵥ z) = u ⬝ᵥ u := by
      simp only [ipmScalingInvDiag_def, Matrix.mulVec_diagonal, dotProduct, u]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsq : Real.sqrt (s i / x i) * Real.sqrt (s i / x i) = s i / x i :=
        Real.mul_self_sqrt (div_pos (hxs i).2 (hxs i).1).le
      calc
        z i * (s i / x i * z i)
            = (Real.sqrt (s i / x i) * Real.sqrt (s i / x i)) * (z i * z i) := by
          rw [hsq]; ring
        _ = Real.sqrt (s i / x i) * z i * (Real.sqrt (s i / x i) * z i) := by ring
    have hAtA : 0 ≤ z ⬝ᵥ ((Aᵀ * A) *ᵥ z) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    rw [hΘ]; linarith [mul_nonneg (inv_nonneg.mpr hδ.le) hAtA]
  have hcs : u ⬝ᵥ w ≤ vecNorm u * vecNorm w := dotProduct_le_vecNorm_mul u w
  have hquad : ρ * vecNorm z ^ 2 ≤ (1 / 4 : ℝ) * vecNorm w ^ 2 := by
    linarith [sq_nonneg (vecNorm u - vecNorm w / 2)]
  have hsq : vecNorm z ^ 2 ≤ ((1 / (2 * Real.sqrt ρ)) * vecNorm w) ^ 2 := by
    have hsqrt_sq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ.le
    have hdenom : (2 * Real.sqrt ρ) ^ 2 = 4 * ρ := by nlinarith
    rw [mul_pow, div_pow, one_pow, hdenom, div_mul_eq_mul_div,
      le_div_iff₀ (by linarith : 0 < 4 * ρ)]
    linarith
  exact le_of_sq_le_sq hsq
    (mul_nonneg (div_nonneg zero_le_one (by positivity)) (vecNorm_nonneg w))

end WoodburyAndOpNorms

/-! ### 3. Polynomial Newton-Direction Bounds (Theorem 3) -/

section PolynomialNewtonBounds

variable {m n : Type*}

/-- Euclidean norm of the stacked 3-block vector `[u, v, w]ᵀ` (`√(u ⬝ᵥ u + v ⬝ᵥ v + w ⬝ᵥ w)`). -/
noncomputable def stackedNorm3 [Fintype m] [Fintype n] (u : n → ℝ) (v : m → ℝ) (w : n → ℝ) : ℝ :=
  Real.sqrt (u ⬝ᵥ u + v ⬝ᵥ v + w ⬝ᵥ w)

/-- Definitional unfolding of `stackedNorm3`. -/
theorem stackedNorm3_def [Fintype m] [Fintype n] (u : n → ℝ) (v : m → ℝ) (w : n → ℝ) :
    stackedNorm3 u v w = Real.sqrt (u ⬝ᵥ u + v ⬝ᵥ v + w ⬝ᵥ w) := rfl

/-- `stackedNorm3 u v w` equals `vecNorm (Matrix.vec3 u v w)`. -/
@[simp, grind =] theorem stackedNorm3_eq_vecNorm_vec3 [Fintype m] [Fintype n]
    (u : n → ℝ) (v : m → ℝ) (w : n → ℝ) :
    stackedNorm3 u v w = vecNorm (Matrix.vec3 u v w) := by
  rw [stackedNorm3_def, vecNorm_def, Matrix.dotProduct_vec3]

/-- `stackedNorm3 u v w` is nonnegative. -/
theorem stackedNorm3_nonneg [Fintype m] [Fintype n] (u : n → ℝ) (v : m → ℝ) (w : n → ℝ) :
    0 ≤ stackedNorm3 u v w :=
  Real.sqrt_nonneg _

/-- `stackedNorm3 u v w` is bounded above by the sum of block Euclidean norms. -/
theorem stackedNorm3_le_sum [Fintype m] [Fintype n] (u : n → ℝ) (v : m → ℝ) (w : n → ℝ) :
    stackedNorm3 u v w ≤ vecNorm u + vecNorm v + vecNorm w := by
  have hsq : stackedNorm3 u v w ^ 2 ≤ (vecNorm u + vecNorm v + vecNorm w) ^ 2 := by
    have hnn : 0 ≤ u ⬝ᵥ u + v ⬝ᵥ v + w ⬝ᵥ w := by
      rw [← vecNorm_sq u, ← vecNorm_sq v, ← vecNorm_sq w]; positivity
    rw [stackedNorm3_def, Real.sq_sqrt hnn, ← vecNorm_sq u, ← vecNorm_sq v, ← vecNorm_sq w]
    nlinarith [vecNorm_nonneg u, vecNorm_nonneg v, vecNorm_nonneg w]
  exact le_of_sq_le_sq hsq (by linarith [vecNorm_nonneg u, vecNorm_nonneg v, vecNorm_nonneg w])

/-- Dimension-independent constant bounding `vecNorm dx / (n * √μ)` in terms of operator norms and
interior-point parameters. -/
noncomputable def polyDxConst (nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ : ℝ) : ℝ :=
  let C5 := schurConst nA nAT ρ δ
  C5 * Real.sqrt μ₀ / γD +
    C5 * nAT * (1 + γP * cInexact) * Real.sqrt μ₀ / (δ * γP) +
    C5 * (Real.sqrt γBar + σ / Real.sqrt γUnder)

/-- Definitional unfolding of `polyDxConst`. -/
theorem polyDxConst_def (nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ : ℝ) :
    polyDxConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ =
      schurConst nA nAT ρ δ * Real.sqrt μ₀ / γD +
        schurConst nA nAT ρ δ * nAT * (1 + γP * cInexact) * Real.sqrt μ₀ / (δ * γP) +
        schurConst nA nAT ρ δ * (Real.sqrt γBar + σ / Real.sqrt γUnder) := rfl

/-- Dimension-independent constant bounding `vecNorm dy / (n * √μ)` in terms of operator norms and
interior-point parameters. -/
noncomputable def polyDyConst (nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ : ℝ) : ℝ :=
  let C5 := schurConst nA nAT ρ δ
  nA * C5 * Real.sqrt μ₀ / (δ * γD) +
    (C5 * nAT * nA + δ) * (1 + γP * cInexact) * Real.sqrt μ₀ / (δ ^ 2 * γP) +
    C5 * nA / δ * (Real.sqrt γBar + σ / Real.sqrt γUnder)

/-- Definitional unfolding of `polyDyConst`. -/
theorem polyDyConst_def (nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ : ℝ) :
    polyDyConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ =
      nA * schurConst nA nAT ρ δ * Real.sqrt μ₀ / (δ * γD) +
        (schurConst nA nAT ρ δ * nAT * nA + δ) * (1 + γP * cInexact) * Real.sqrt μ₀ /
          (δ ^ 2 * γP) +
        schurConst nA nAT ρ δ * nA / δ * (Real.sqrt γBar + σ / Real.sqrt γUnder) := rfl

/-- Dimension-independent constant bounding `vecNorm ds / (n * √μ)` in terms of operator norms and
interior-point parameters. -/
noncomputable def polyDsConst (nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ : ℝ) : ℝ :=
  ρ * polyDxConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ +
    nAT * polyDyConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ +
    Real.sqrt μ₀ / γD

/-- Definitional unfolding of `polyDsConst`. -/
theorem polyDsConst_def (nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ : ℝ) :
    polyDsConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ =
      ρ * polyDxConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ +
        nAT * polyDyConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ +
        Real.sqrt μ₀ / γD := rfl

/-- Dimension-independent combined Newton-step constant
`polyDxConst + polyDyConst + polyDsConst` bounding `stackedNorm3 dx dy ds / (n * √μ)`. -/
noncomputable def polyNewtonConst (nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ : ℝ) : ℝ :=
  polyDxConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ +
    polyDyConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ +
    polyDsConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀

/-- Definitional unfolding of `polyNewtonConst`. -/
theorem polyNewtonConst_def (nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ : ℝ) :
    polyNewtonConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ =
      polyDxConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ +
        polyDyConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ +
        polyDsConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ := rfl

/-- `polyDxConst` is strictly positive under standard PS-IPM parameter hypotheses. -/
theorem polyDxConst_pos {nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ : ℝ}
    (hnA : 0 ≤ nA) (hnAT : 0 ≤ nAT) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hγBar : 1 < γBar) (hγUnder : 0 < γUnder) (hγP : 0 < γP) (hγD : 0 < γD)
    (hσ : 0 < σ) (hc : 0 ≤ cInexact) (hμ₀ : 0 < μ₀) :
    0 < polyDxConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ := by
  rw [polyDxConst_def]
  have hC5 : 0 < schurConst nA nAT ρ δ := schurConst_pos hnA hnAT hρ hδ
  have ht1 : 0 < schurConst nA nAT ρ δ * Real.sqrt μ₀ / γD :=
    div_pos (mul_pos hC5 (Real.sqrt_pos.mpr hμ₀)) hγD
  have ht2 : 0 ≤ schurConst nA nAT ρ δ * nAT * (1 + γP * cInexact) * Real.sqrt μ₀ / (δ * γP) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC5.le hnAT)
      (by linarith [mul_nonneg hγP.le hc])) (Real.sqrt_nonneg _)) (mul_pos hδ hγP).le
  have ht3 : 0 < schurConst nA nAT ρ δ * (Real.sqrt γBar + σ / Real.sqrt γUnder) :=
    mul_pos hC5 (add_pos (Real.sqrt_pos.mpr (by linarith))
      (div_pos hσ (Real.sqrt_pos.mpr hγUnder)))
  linarith

/-- `polyDyConst` is strictly positive under standard PS-IPM parameter hypotheses. -/
theorem polyDyConst_pos {nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ : ℝ}
    (hnA : 0 ≤ nA) (hnAT : 0 ≤ nAT) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hγBar : 1 < γBar) (hγUnder : 0 < γUnder) (hγP : 0 < γP) (hγD : 0 < γD)
    (hσ : 0 < σ) (hc : 0 ≤ cInexact) (hμ₀ : 0 < μ₀) :
    0 < polyDyConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ := by
  rw [polyDyConst_def]
  have hC5 : 0 < schurConst nA nAT ρ δ := schurConst_pos hnA hnAT hρ hδ
  have ht1 : 0 ≤ nA * schurConst nA nAT ρ δ * Real.sqrt μ₀ / (δ * γD) :=
    div_nonneg (mul_nonneg (mul_nonneg hnA hC5.le) (Real.sqrt_nonneg _)) (mul_pos hδ hγD).le
  have ht2 : 0 < (schurConst nA nAT ρ δ * nAT * nA + δ) * (1 + γP * cInexact) *
      Real.sqrt μ₀ / (δ ^ 2 * γP) := by
    have hnum1 : 0 < schurConst nA nAT ρ δ * nAT * nA + δ :=
      by linarith [mul_nonneg (mul_nonneg hC5.le hnAT) hnA]
    have hnum2 : 0 < 1 + γP * cInexact := by linarith [mul_nonneg hγP.le hc]
    exact div_pos (mul_pos (mul_pos hnum1 hnum2) (Real.sqrt_pos.mpr hμ₀))
      (mul_pos (sq_pos_of_pos hδ) hγP)
  have ht3 : 0 ≤ schurConst nA nAT ρ δ * nA / δ * (Real.sqrt γBar + σ / Real.sqrt γUnder) :=
    mul_nonneg (div_nonneg (mul_nonneg hC5.le hnA) hδ.le)
      (add_nonneg (Real.sqrt_nonneg _) (div_nonneg hσ.le (Real.sqrt_nonneg _)))
  have hγBar_pos : 0 < γBar := by linarith
  have hγU_nn : 0 ≤ γUnder := hγUnder.le
  linarith

/-- `polyDsConst` is strictly positive under standard PS-IPM parameter hypotheses. -/
theorem polyDsConst_pos {nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ : ℝ}
    (hnA : 0 ≤ nA) (hnAT : 0 ≤ nAT) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hγBar : 1 < γBar) (hγUnder : 0 < γUnder) (hγP : 0 < γP) (hγD : 0 < γD)
    (hσ : 0 < σ) (hc : 0 ≤ cInexact) (hμ₀ : 0 < μ₀) :
    0 < polyDsConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ := by
  rw [polyDsConst_def]
  have hdx := polyDxConst_pos hnA hnAT hρ hδ hγBar hγUnder hγP hγD hσ hc hμ₀
  have hdy := polyDyConst_pos hnA hnAT hρ hδ hγBar hγUnder hγP hγD hσ hc hμ₀
  have h3 : 0 < Real.sqrt μ₀ / γD := div_pos (Real.sqrt_pos.mpr hμ₀) hγD
  nlinarith

/-- `polyNewtonConst` is strictly positive under standard PS-IPM parameter hypotheses. -/
theorem polyNewtonConst_pos {nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ : ℝ}
    (hnA : 0 ≤ nA) (hnAT : 0 ≤ nAT) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hγBar : 1 < γBar) (hγUnder : 0 < γUnder) (hγP : 0 < γP) (hγD : 0 < γD)
    (hσ : 0 < σ) (hc : 0 ≤ cInexact) (hμ₀ : 0 < μ₀) :
    0 < polyNewtonConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ := by
  rw [polyNewtonConst_def]
  linarith [polyDxConst_pos hnA hnAT hρ hδ hγBar hγUnder hγP hγD hσ hc hμ₀,
    polyDyConst_pos hnA hnAT hρ hδ hγBar hγUnder hγP hγD hσ hc hμ₀,
    polyDsConst_pos hnA hnAT hρ hδ hγBar hγUnder hγP hγD hσ hc hμ₀]

private theorem inv_two_sqrt_le_schurConst {nA nAT ρ δ : ℝ} (hnA : 0 ≤ nA) (hnAT : 0 ≤ nAT)
    (hρ : 0 < ρ) (hδ : 0 < δ) :
    1 / (2 * Real.sqrt ρ) ≤ schurConst nA nAT ρ δ := by
  have hC5_ge1 : 1 ≤ schurConst nA nAT ρ δ := one_le_schurConst hnA hnAT hρ hδ
  have hinv_le_C5 : 1 / ρ ≤ schurConst nA nAT ρ δ := by
    have h1 : 1 / ρ ≤ woodburyNormBound nA nAT ρ δ := by
      rw [woodburyNormBound_def]
      calc
        1 / ρ = (1 / ρ) * 1 := (mul_one _).symm
        _ ≤ (1 / ρ) * invScalingSchurBound nA nAT ρ δ :=
          mul_le_mul_of_nonneg_left (one_le_invScalingSchurBound hnA hnAT hρ hδ)
            (div_nonneg zero_le_one hρ.le)
    exact h1.trans (le_max_left _ _)
  have hsqrt_le : Real.sqrt (1 / ρ) ≤ Real.sqrt (schurConst nA nAT ρ δ) :=
    Real.sqrt_le_sqrt hinv_le_C5
  have hsqrt_C5_le : Real.sqrt (schurConst nA nAT ρ δ) ≤ schurConst nA nAT ρ δ := by
    have hsq : Real.sqrt (schurConst nA nAT ρ δ) ^ 2 ≤ schurConst nA nAT ρ δ ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; nlinarith
    exact le_of_sq_le_sq hsq (by linarith)
  have hhalf : 1 / (2 * Real.sqrt ρ) ≤ Real.sqrt (1 / ρ) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hsp : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
    rw [div_le_div_iff₀ (by linarith) hsp]; linarith
  exact hhalf.trans (hsqrt_le.trans hsqrt_C5_le)

private theorem vecNorm_scaled_rhsComp_le [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {γBar γUnder γP γD σ : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (hγBar : 1 < γBar) (hγUnder : 0 < γUnder) (hσ : 0 < σ)
    (hnbhd : InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s) :
    vecNorm (fun i ↦ rhsComp x s σ i / Real.sqrt (x i * s i)) ≤
      (Real.sqrt γBar + σ / Real.sqrt γUnder) * (Fintype.card n : ℝ) *
        Real.sqrt (compMeasure x s) := by
  set μ := compMeasure x s
  have hμ : 0 < μ := hnbhd.compMeasure_pos
  have hn_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos (α := n)
  have hsqrt_n_le : Real.sqrt (Fintype.card n : ℝ) ≤ (Fintype.card n : ℝ) := by
    have hsq : Real.sqrt (Fintype.card n : ℝ) ^ 2 ≤ (Fintype.card n : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; nlinarith
    exact le_of_sq_le_sq hsq (by linarith)
  have hsplit : (fun i ↦ rhsComp x s σ i / Real.sqrt (x i * s i)) =
      (fun i ↦ σ * μ / Real.sqrt (x i * s i)) + (fun i ↦ -Real.sqrt (x i * s i)) := by
    ext i
    have hpos : 0 < x i * s i := mul_pos (hnbhd.x_pos i) (hnbhd.s_pos i)
    simp only [rhsComp_apply, Pi.add_apply]
    rw [sub_div, ← sub_eq_add_neg]
    congr 1
    rw [div_eq_iff (Real.sqrt_pos.mpr hpos).ne', Real.mul_self_sqrt hpos.le]
  have hterm1 : vecNorm (fun i ↦ σ * μ / Real.sqrt (x i * s i)) ≤
      (σ / Real.sqrt γUnder) * Real.sqrt (Fintype.card n : ℝ) * Real.sqrt μ := by
    have hsq : vecNorm (fun i ↦ σ * μ / Real.sqrt (x i * s i)) ^ 2 ≤
        ((σ / Real.sqrt γUnder) * Real.sqrt (Fintype.card n : ℝ) * Real.sqrt μ) ^ 2 := by
      rw [vecNorm_sq, mul_pow, mul_pow, div_pow, Real.sq_sqrt hγUnder.le,
        Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (Fintype.card n : ℝ)), Real.sq_sqrt hμ.le]
      simp only [dotProduct]
      calc
        ∑ i : n, σ * μ / Real.sqrt (x i * s i) * (σ * μ / Real.sqrt (x i * s i))
            = ∑ i : n, (σ * μ) ^ 2 / (x i * s i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [div_mul_div_comm, ← sq,
                Real.mul_self_sqrt (mul_pos (hnbhd.x_pos i) (hnbhd.s_pos i)).le]
        _ ≤ ∑ _i : n, (σ * μ) ^ 2 / (γUnder * μ) := Finset.sum_le_sum fun i _ ↦
              div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hγUnder hμ) (hnbhd.comp_lower i)
        _ = σ ^ 2 / γUnder * (Fintype.card n : ℝ) * μ := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              have hμne : μ ≠ 0 := hμ.ne'
              have hγne : γUnder ≠ 0 := hγUnder.ne'
              field_simp
    exact le_of_sq_le_sq hsq (by positivity)
  have hterm2 : vecNorm (fun i ↦ -Real.sqrt (x i * s i)) ≤
      Real.sqrt γBar * Real.sqrt (Fintype.card n : ℝ) * Real.sqrt μ := by
    rw [show (fun i ↦ -Real.sqrt (x i * s i)) = -(fun i ↦ Real.sqrt (x i * s i)) from rfl,
      vecNorm_neg]
    have hsq : vecNorm (fun i ↦ Real.sqrt (x i * s i)) ^ 2 ≤
        (Real.sqrt γBar * Real.sqrt (Fintype.card n : ℝ) * Real.sqrt μ) ^ 2 := by
      rw [vecNorm_sq, mul_pow, mul_pow, Real.sq_sqrt (by linarith),
        Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (Fintype.card n : ℝ)), Real.sq_sqrt hμ.le]
      simp only [dotProduct]
      calc
        ∑ i : n, Real.sqrt (x i * s i) * Real.sqrt (x i * s i)
            = ∑ i : n, x i * s i := Finset.sum_congr rfl fun i _ ↦
              Real.mul_self_sqrt (mul_pos (hnbhd.x_pos i) (hnbhd.s_pos i)).le
        _ ≤ ∑ _i : n, γBar * μ := Finset.sum_le_sum fun i _ ↦ hnbhd.comp_upper i
        _ = γBar * (Fintype.card n : ℝ) * μ := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
    exact le_of_sq_le_sq hsq (by positivity)
  calc
    vecNorm (fun i ↦ rhsComp x s σ i / Real.sqrt (x i * s i))
        ≤ vecNorm (fun i ↦ σ * μ / Real.sqrt (x i * s i)) +
          vecNorm (fun i ↦ -Real.sqrt (x i * s i)) := by rw [hsplit]; exact vecNorm_add_le _ _
    _ ≤ (Real.sqrt γBar + σ / Real.sqrt γUnder) * Real.sqrt (Fintype.card n : ℝ) *
          Real.sqrt μ := by linarith
    _ ≤ (Real.sqrt γBar + σ / Real.sqrt γUnder) * (Fintype.card n : ℝ) * Real.sqrt μ := by
        have hfac : 0 ≤ Real.sqrt γBar + σ / Real.sqrt γUnder := by positivity
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqrt_n_le hfac) (Real.sqrt_nonneg μ)

private theorem rhsComp_div_x_eq_sqrt_scaling {n : Type*} {x s : n → ℝ}
    (hxs : ∀ i, 0 < x i ∧ 0 < s i) (u : n → ℝ) :
    (fun i ↦ u i / x i) =
      fun i ↦ Real.sqrt (s i / x i) * (u i / Real.sqrt (x i * s i)) := by
  ext i
  have hx : 0 < x i := (hxs i).1
  have hs : 0 < s i := (hxs i).2
  rw [Real.sqrt_div hs.le, Real.sqrt_mul hx.le]
  have hxs_ne : Real.sqrt (x i) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hss_ne : Real.sqrt (s i) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  calc
    u i / x i = u i / (Real.sqrt (x i) * Real.sqrt (x i)) := by rw [Real.mul_self_sqrt hx.le]
    _ = Real.sqrt (s i) / Real.sqrt (x i) * (u i / (Real.sqrt (x i) * Real.sqrt (s i))) := by
      field_simp

/-- Polynomial-in-`n` bounds on `vecNorm dx`, `vecNorm dy`, `vecNorm ds`, and the stacked norm
`stackedNorm3 dx dy ds` for any inexact Newton step in the infeasible neighborhood
`InInfeasibleNbhd` with complementarity measure `μ ≤ μ₀` and primal residual perturbation
`vecNorm ζ ≤ cInexact * (x ⬝ᵥ s)`, using explicit `n`-independent constants `polyDxConst`,
`polyDyConst`, `polyDsConst`, and `polyNewtonConst`. -/
theorem poly_newton_direction_bound [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {γBar γUnder γP γD σ cInexact μ₀ : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    {ζ : m → ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hγBar : 1 < γBar) (hγUnder : 0 < γUnder)
    (hγP : 0 < γP) (hγD : 0 < γD) (hσ : 0 < σ) (hc : 0 ≤ cInexact) (hμ₀ : 0 < μ₀)
    (hnbhd : InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s)
    (hμle : compMeasure x s ≤ μ₀)
    (hstep : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds)
    (hζ : vecNorm ζ ≤ cInexact * (x ⬝ᵥ s)) :
    let nA := ‖A.toEuclideanLin.toContinuousLinearMap‖
    let nAT := ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖
    let nR := (Fintype.card n : ℝ)
    let rμ := Real.sqrt (compMeasure x s)
    vecNorm dx ≤ polyDxConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ * nR * rμ ∧
      vecNorm dy ≤ polyDyConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ * nR * rμ ∧
      vecNorm ds ≤ polyDsConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ * nR * rμ ∧
      stackedNorm3 dx dy ds ≤
        polyNewtonConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ * nR * rμ := by
  dsimp only
  set nA := ‖A.toEuclideanLin.toContinuousLinearMap‖
  set nAT := ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖
  set nR := (Fintype.card n : ℝ)
  set μ := compMeasure x s
  set rμ := Real.sqrt μ
  set C5 := schurConst nA nAT ρ δ
  have hnA : 0 ≤ nA := norm_nonneg _
  have hnAT : 0 ≤ nAT := norm_nonneg _
  have hμ_pos : 0 < μ := hnbhd.compMeasure_pos
  have hnR_pos : 0 < nR := Nat.cast_pos.mpr Fintype.card_pos
  have hxs_dot : x ⬝ᵥ s = nR * μ := by
    rw [show μ = compMeasure x s from rfl, compMeasure_eq_div,
      show (Fintype.card n : ℝ) = nR from rfl]
    field_simp [hnR_pos.ne']
  have hμ_le_sqrt : μ ≤ Real.sqrt μ₀ * rμ := by
    calc
      μ = rμ * rμ := (Real.mul_self_sqrt hμ_pos.le).symm
      _ ≤ Real.sqrt μ₀ * rμ :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hμle) (Real.sqrt_nonneg _)
  have hHinv_le : ‖(primalSchurH A ρ δ x s)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ C5 :=
    (l2_opNorm_primalSchurH_inv_le_woodbury A hρ hδ hnbhd.xs_pos).trans (le_max_left _ _)
  have hC5_pos : 0 < C5 := schurConst_pos hnA hnAT hρ hδ
  have hξd : vecNorm (rhsDual A c ρ xk x y s) ≤ nR * μ / γD := by
    rw [rhsDual_def, vecNorm_neg, le_div_iff₀ hγD, mul_comm, ← hxs_dot]; exact hnbhd.dual_bound
  have hξp : vecNorm (rhsPrimal A b δ yk x y) ≤ nR * μ / γP := by
    rw [rhsPrimal_def, vecNorm_neg, le_div_iff₀ hγP, mul_comm, ← hxs_dot]; exact hnbhd.primal_bound
  have hξpζ : vecNorm (rhsPrimal A b δ yk x y + ζ) ≤
      ((1 + γP * cInexact) / γP) * (nR * μ) := by
    calc
      vecNorm (rhsPrimal A b δ yk x y + ζ)
          ≤ vecNorm (rhsPrimal A b δ yk x y) + vecNorm ζ := vecNorm_add_le _ _
      _ ≤ nR * μ / γP + cInexact * (nR * μ) := add_le_add hξp (by rw [← hxs_dot]; exact hζ)
      _ = ((1 + γP * cInexact) / γP) * (nR * μ) := by field_simp [hγP.ne']
  have hcomp_term :
      vecNorm ((primalSchurH A ρ δ x s)⁻¹ *ᵥ (fun i ↦ rhsComp x s σ i / x i)) ≤
        C5 * (Real.sqrt γBar + σ / Real.sqrt γUnder) * nR * rμ := by
    rw [rhsComp_div_x_eq_sqrt_scaling hnbhd.xs_pos]
    calc
      vecNorm ((primalSchurH A ρ δ x s)⁻¹ *ᵥ
          fun i ↦ Real.sqrt (s i / x i) * (rhsComp x s σ i / Real.sqrt (x i * s i)))
          ≤ (1 / (2 * Real.sqrt ρ)) *
            vecNorm (fun i ↦ rhsComp x s σ i / Real.sqrt (x i * s i)) :=
          vecNorm_primalSchurH_inv_mulVec_sqrt_scaling_le A hρ hδ hnbhd.xs_pos _
      _ ≤ C5 * ((Real.sqrt γBar + σ / Real.sqrt γUnder) * nR * rμ) :=
          mul_le_mul (inv_two_sqrt_le_schurConst hnA hnAT hρ hδ)
            (vecNorm_scaled_rhsComp_le hγBar hγUnder hσ hnbhd) (vecNorm_nonneg _) hC5_pos.le
      _ = C5 * (Real.sqrt γBar + σ / Real.sqrt γUnder) * nR * rμ := by ring
  have hHξd : vecNorm ((primalSchurH A ρ δ x s)⁻¹ *ᵥ rhsDual A c ρ xk x y s) ≤
      C5 * (nR * μ / γD) :=
    (vecNorm_mulVec_le _ _).trans (mul_le_mul hHinv_le hξd (vecNorm_nonneg _) hC5_pos.le)
  have hdx_bound :
      vecNorm dx ≤ polyDxConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ * nR * rμ := by
    have h1 : vecNorm ((primalSchurH A ρ δ x s)⁻¹ *ᵥ rhsDual A c ρ xk x y s) ≤
        C5 * Real.sqrt μ₀ / γD * nR * rμ := by
      calc
        vecNorm ((primalSchurH A ρ δ x s)⁻¹ *ᵥ rhsDual A c ρ xk x y s)
            ≤ C5 * (nR * μ / γD) := hHξd
        _ ≤ C5 * (nR * (Real.sqrt μ₀ * rμ) / γD) := by gcongr
        _ = C5 * Real.sqrt μ₀ / γD * nR * rμ := by ring
    have h2 : vecNorm (δ⁻¹ • ((primalSchurH A ρ δ x s)⁻¹ *ᵥ
        (Aᵀ *ᵥ (rhsPrimal A b δ yk x y + ζ)))) ≤
        C5 * nAT * (1 + γP * cInexact) * Real.sqrt μ₀ / (δ * γP) * nR * rμ := by
      rw [vecNorm_smul, abs_of_pos (inv_pos.mpr hδ)]
      have hinner : vecNorm ((primalSchurH A ρ δ x s)⁻¹ *ᵥ
          (Aᵀ *ᵥ (rhsPrimal A b δ yk x y + ζ))) ≤
          C5 * nAT * (((1 + γP * cInexact) / γP) * (nR * μ)) := by
        calc
          vecNorm ((primalSchurH A ρ δ x s)⁻¹ *ᵥ (Aᵀ *ᵥ (rhsPrimal A b δ yk x y + ζ)))
              ≤ ‖(primalSchurH A ρ δ x s)⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
                vecNorm (Aᵀ *ᵥ (rhsPrimal A b δ yk x y + ζ)) := vecNorm_mulVec_le _ _
          _ ≤ C5 * (nAT * vecNorm (rhsPrimal A b δ yk x y + ζ)) :=
              mul_le_mul hHinv_le (vecNorm_mulVec_le Aᵀ _) (vecNorm_nonneg _) hC5_pos.le
          _ ≤ C5 * (nAT * (((1 + γP * cInexact) / γP) * (nR * μ))) := by gcongr
          _ = C5 * nAT * (((1 + γP * cInexact) / γP) * (nR * μ)) := by ring
      calc
        δ⁻¹ * vecNorm ((primalSchurH A ρ δ x s)⁻¹ *ᵥ (Aᵀ *ᵥ (rhsPrimal A b δ yk x y + ζ)))
            ≤ δ⁻¹ * (C5 * nAT * (((1 + γP * cInexact) / γP) * (nR * μ))) :=
            mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hδ.le)
        _ ≤ δ⁻¹ * (C5 * nAT * (((1 + γP * cInexact) / γP) * (nR * (Real.sqrt μ₀ * rμ)))) := by
            have hfac : 0 ≤ (1 + γP * cInexact) / γP :=
              div_nonneg (by linarith [mul_nonneg hγP.le hc]) hγP.le
            gcongr
        _ = C5 * nAT * (1 + γP * cInexact) * Real.sqrt μ₀ / (δ * γP) * nR * rμ := by
            field_simp [hδ.ne', hγP.ne']
    have hdx_eq := hstep.dx_eq_primalSchurH_inv hρ hδ hnbhd.xs_pos
    have htri1 := vecNorm_add_le
      ((primalSchurH A ρ δ x s)⁻¹ *ᵥ rhsDual A c ρ xk x y s +
        δ⁻¹ • ((primalSchurH A ρ δ x s)⁻¹ *ᵥ (Aᵀ *ᵥ (rhsPrimal A b δ yk x y + ζ))))
      ((primalSchurH A ρ δ x s)⁻¹ *ᵥ (fun i ↦ rhsComp x s σ i / x i))
    have htri2 := vecNorm_add_le ((primalSchurH A ρ δ x s)⁻¹ *ᵥ rhsDual A c ρ xk x y s)
      (δ⁻¹ • ((primalSchurH A ρ δ x s)⁻¹ *ᵥ (Aᵀ *ᵥ (rhsPrimal A b δ yk x y + ζ))))
    rw [hdx_eq]
    have hsum_eq : C5 * Real.sqrt μ₀ / γD * nR * rμ +
        C5 * nAT * (1 + γP * cInexact) * Real.sqrt μ₀ / (δ * γP) * nR * rμ +
        C5 * (Real.sqrt γBar + σ / Real.sqrt γUnder) * nR * rμ =
        polyDxConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ * nR * rμ := by
      rw [polyDxConst_def]; ring
    linarith
  have hdy_bound :
      vecNorm dy ≤ polyDyConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ * nR * rμ := by
    have h1 : vecNorm (δ⁻¹ • (A *ᵥ ((primalSchurH A ρ δ x s)⁻¹ *ᵥ
        rhsDual A c ρ xk x y s))) ≤
        nA * C5 * Real.sqrt μ₀ / (δ * γD) * nR * rμ := by
      rw [vecNorm_smul, abs_of_pos (inv_pos.mpr hδ)]
      calc
        δ⁻¹ * vecNorm (A *ᵥ ((primalSchurH A ρ δ x s)⁻¹ *ᵥ rhsDual A c ρ xk x y s))
            ≤ δ⁻¹ * (nA * vecNorm ((primalSchurH A ρ δ x s)⁻¹ *ᵥ rhsDual A c ρ xk x y s)) :=
            mul_le_mul_of_nonneg_left (vecNorm_mulVec_le A _) (inv_nonneg.mpr hδ.le)
        _ ≤ δ⁻¹ * (nA * (C5 * (nR * μ / γD))) := by gcongr
        _ ≤ δ⁻¹ * (nA * (C5 * (nR * (Real.sqrt μ₀ * rμ) / γD))) := by gcongr
        _ = nA * C5 * Real.sqrt μ₀ / (δ * γD) * nR * rμ := by field_simp [hδ.ne', hγD.ne']
    have h2 : vecNorm (((δ⁻¹ ^ 2) • (A * (primalSchurH A ρ δ x s)⁻¹ * Aᵀ) -
        δ⁻¹ • (1 : Matrix m m ℝ)) *ᵥ (rhsPrimal A b δ yk x y + ζ)) ≤
        (C5 * nAT * nA + δ) * (1 + γP * cInexact) * Real.sqrt μ₀ / (δ ^ 2 * γP) * nR * rμ := by
      have hop : ‖((δ⁻¹ ^ 2) • (A * (primalSchurH A ρ δ x s)⁻¹ * Aᵀ) -
          δ⁻¹ • (1 : Matrix m m ℝ)).toEuclideanLin.toContinuousLinearMap‖ ≤
          (C5 * nAT * nA + δ) / δ ^ 2 := by
        have hA_H_At :
            ‖(A * (primalSchurH A ρ δ x s)⁻¹ * Aᵀ).toEuclideanLin.toContinuousLinearMap‖ ≤
              nA * C5 * nAT := by
          calc
            ‖(A * (primalSchurH A ρ δ x s)⁻¹ * Aᵀ).toEuclideanLin.toContinuousLinearMap‖
                ≤ ‖(A * (primalSchurH A ρ δ x s)⁻¹).toEuclideanLin.toContinuousLinearMap‖ * nAT :=
                l2_opNorm_mul_le _ _
            _ ≤ (nA * ‖(primalSchurH A ρ δ x s)⁻¹.toEuclideanLin.toContinuousLinearMap‖) * nAT :=
                mul_le_mul_of_nonneg_right (l2_opNorm_mul_le _ _) hnAT
            _ ≤ (nA * C5) * nAT :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHinv_le hnA) hnAT
        calc
          ‖((δ⁻¹ ^ 2) • (A * (primalSchurH A ρ δ x s)⁻¹ * Aᵀ) -
              δ⁻¹ • (1 : Matrix m m ℝ)).toEuclideanLin.toContinuousLinearMap‖
              ≤ |δ⁻¹ ^ 2| *
                  ‖(A * (primalSchurH A ρ δ x s)⁻¹ * Aᵀ).toEuclideanLin.toContinuousLinearMap‖ +
                |δ⁻¹| * ‖(1 : Matrix m m ℝ).toEuclideanLin.toContinuousLinearMap‖ :=
              (l2_opNorm_sub_le _ _).trans
                (add_le_add (l2_opNorm_smul_le _ _) (l2_opNorm_smul_le _ _))
          _ ≤ δ⁻¹ ^ 2 * (nA * C5 * nAT) + δ⁻¹ * 1 := by
              rw [abs_of_pos (sq_pos_of_pos (inv_pos.mpr hδ)), abs_of_pos (inv_pos.mpr hδ)]
              exact add_le_add (mul_le_mul_of_nonneg_left hA_H_At (sq_nonneg _))
                (mul_le_mul_of_nonneg_left l2_opNorm_one_le (inv_nonneg.mpr hδ.le))
          _ = (C5 * nAT * nA + δ) / δ ^ 2 := by field_simp [hδ.ne']
      calc
        vecNorm (((δ⁻¹ ^ 2) • (A * (primalSchurH A ρ δ x s)⁻¹ * Aᵀ) -
            δ⁻¹ • (1 : Matrix m m ℝ)) *ᵥ (rhsPrimal A b δ yk x y + ζ))
            ≤ ((C5 * nAT * nA + δ) / δ ^ 2) * (((1 + γP * cInexact) / γP) * (nR * μ)) :=
            (vecNorm_mulVec_le _ _).trans (mul_le_mul hop hξpζ (vecNorm_nonneg _) (by positivity))
        _ ≤ ((C5 * nAT * nA + δ) / δ ^ 2) *
              (((1 + γP * cInexact) / γP) * (nR * (Real.sqrt μ₀ * rμ))) := by
            have h1c : 0 ≤ (1 + γP * cInexact) / γP :=
              div_nonneg (by linarith [mul_nonneg hγP.le hc]) hγP.le
            gcongr
        _ = (C5 * nAT * nA + δ) * (1 + γP * cInexact) * Real.sqrt μ₀ /
              (δ ^ 2 * γP) * nR * rμ := by field_simp [hδ.ne', hγP.ne']
    have h3 : vecNorm (δ⁻¹ • (A *ᵥ ((primalSchurH A ρ δ x s)⁻¹ *ᵥ
        (fun i ↦ rhsComp x s σ i / x i)))) ≤
        C5 * nA / δ * (Real.sqrt γBar + σ / Real.sqrt γUnder) * nR * rμ := by
      rw [vecNorm_smul, abs_of_pos (inv_pos.mpr hδ)]
      calc
        δ⁻¹ * vecNorm (A *ᵥ ((primalSchurH A ρ δ x s)⁻¹ *ᵥ (fun i ↦ rhsComp x s σ i / x i)))
            ≤ δ⁻¹ * (nA * vecNorm ((primalSchurH A ρ δ x s)⁻¹ *ᵥ
                (fun i ↦ rhsComp x s σ i / x i))) :=
            mul_le_mul_of_nonneg_left (vecNorm_mulVec_le A _) (inv_nonneg.mpr hδ.le)
        _ ≤ δ⁻¹ * (nA * (C5 * (Real.sqrt γBar + σ / Real.sqrt γUnder) * nR * rμ)) := by gcongr
        _ = C5 * nA / δ * (Real.sqrt γBar + σ / Real.sqrt γUnder) * nR * rμ := by
            field_simp [hδ.ne']
    have hdy_eq := hstep.neg_dy_eq_primalSchurH_inv hρ hδ hnbhd.xs_pos
    have htri1 := vecNorm_add_le
      (δ⁻¹ • (A *ᵥ ((primalSchurH A ρ δ x s)⁻¹ *ᵥ rhsDual A c ρ xk x y s)) +
        ((δ⁻¹ ^ 2) • (A * (primalSchurH A ρ δ x s)⁻¹ * Aᵀ) -
          δ⁻¹ • (1 : Matrix m m ℝ)) *ᵥ (rhsPrimal A b δ yk x y + ζ))
      (δ⁻¹ • (A *ᵥ ((primalSchurH A ρ δ x s)⁻¹ *ᵥ (fun i ↦ rhsComp x s σ i / x i))))
    have htri2 := vecNorm_add_le
      (δ⁻¹ • (A *ᵥ ((primalSchurH A ρ δ x s)⁻¹ *ᵥ rhsDual A c ρ xk x y s)))
      (((δ⁻¹ ^ 2) • (A * (primalSchurH A ρ δ x s)⁻¹ * Aᵀ) -
        δ⁻¹ • (1 : Matrix m m ℝ)) *ᵥ (rhsPrimal A b δ yk x y + ζ))
    rw [← vecNorm_neg dy, hdy_eq]
    have hsum_eq : nA * C5 * Real.sqrt μ₀ / (δ * γD) * nR * rμ +
        (C5 * nAT * nA + δ) * (1 + γP * cInexact) * Real.sqrt μ₀ / (δ ^ 2 * γP) * nR * rμ +
        C5 * nA / δ * (Real.sqrt γBar + σ / Real.sqrt γUnder) * nR * rμ =
        polyDyConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ * nR * rμ := by
      rw [polyDyConst_def]; ring
    linarith
  have hds_bound :
      vecNorm ds ≤ polyDsConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ * nR * rμ := by
    have hds_eq : ds = ρ • dx + -(Aᵀ *ᵥ dy) + -(rhsDual A c ρ xk x y s) := by
      ext i
      have hi := congrFun hstep.dual_eq i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    have hξd_sqrt : vecNorm (rhsDual A c ρ xk x y s) ≤ Real.sqrt μ₀ / γD * nR * rμ := by
      calc
        vecNorm (rhsDual A c ρ xk x y s) ≤ nR * μ / γD := hξd
        _ ≤ nR * (Real.sqrt μ₀ * rμ) / γD := by gcongr
        _ = Real.sqrt μ₀ / γD * nR * rμ := by ring
    calc
      vecNorm ds
          ≤ ρ * vecNorm dx + vecNorm (Aᵀ *ᵥ dy) + vecNorm (rhsDual A c ρ xk x y s) := by
            rw [hds_eq]
            have htri1 := vecNorm_add_le (ρ • dx + -(Aᵀ *ᵥ dy)) (-(rhsDual A c ρ xk x y s))
            have htri2 := vecNorm_add_le (ρ • dx) (-(Aᵀ *ᵥ dy))
            rw [vecNorm_smul, abs_of_pos hρ, vecNorm_neg] at htri2
            rw [vecNorm_neg] at htri1
            linarith
      _ ≤ ρ * (polyDxConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ * nR * rμ) +
            nAT * (polyDyConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ * nR * rμ) +
            Real.sqrt μ₀ / γD * nR * rμ := by
            have hAtdy :=
              (vecNorm_mulVec_le Aᵀ dy).trans (mul_le_mul_of_nonneg_left hdy_bound hnAT)
            linarith [mul_le_mul_of_nonneg_left hdx_bound hρ.le]
      _ = polyDsConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ * nR * rμ := by
            rw [polyDsConst_def]; ring
  refine ⟨hdx_bound, hdy_bound, hds_bound, ?_⟩
  calc
    stackedNorm3 dx dy ds ≤ vecNorm dx + vecNorm dy + vecNorm ds := stackedNorm3_le_sum dx dy ds
    _ ≤ polyDxConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ * nR * rμ +
          polyDyConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ * nR * rμ +
          polyDsConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ * nR * rμ := by linarith
    _ = polyNewtonConst nA nAT ρ δ γBar γUnder γP γD σ cInexact μ₀ * nR * rμ := by
          rw [polyNewtonConst_def]; ring

end PolynomialNewtonBounds

/-! ### 4. Concrete `Fin 2` Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness on `Fin 2` jointly inhabiting `primalSchurH` positive
definiteness, the exact Sherman–Morrison–Woodbury identity, and `poly_newton_direction_bound`. -/
theorem exists_newton_bounds_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b c xk yk x y s ζ dx dy ds : Fin 2 → ℝ)
      (ρ δ γBar γUnder γP γD σ cInexact μ₀ : ℝ),
      0 < ρ ∧ 0 < δ ∧ 1 < γBar ∧ 0 < γUnder ∧ γUnder < 1 ∧ 0 < γP ∧ 0 < γD ∧
      0 < σ ∧ σ < 1 ∧ 0 ≤ cInexact ∧ 0 < μ₀ ∧
      (primalSchurH A ρ δ x s).PosDef ∧
      (primalSchurH A ρ δ x s)⁻¹ =
        regDiag ρ x s -
          δ⁻¹ • (regDiag ρ x s * Aᵀ *
            (1 + δ⁻¹ • (A * regDiag ρ x s * Aᵀ))⁻¹ * A * regDiag ρ x s) ∧
      InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s ∧
      compMeasure x s ≤ μ₀ ∧
      IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds ∧
      vecNorm ζ ≤ cInexact * (x ⬝ᵥ s) ∧
      stackedNorm3 dx dy ds ≤
        polyNewtonConst ‖A.toEuclideanLin.toContinuousLinearMap‖
          ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ρ δ γBar γUnder γP γD σ cInexact μ₀ *
          (Fintype.card (Fin 2) : ℝ) * Real.sqrt (compMeasure x s) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : Fin 2 → ℝ := fun _ ↦ 1
  let c : Fin 2 → ℝ := fun _ ↦ 1
  let xk : Fin 2 → ℝ := fun _ ↦ 1
  let yk : Fin 2 → ℝ := 0
  let x : Fin 2 → ℝ := fun _ ↦ 1
  let y : Fin 2 → ℝ := 0
  let s : Fin 2 → ℝ := fun _ ↦ 1
  let ζ : Fin 2 → ℝ := 0
  let dx : Fin 2 → ℝ := fun _ ↦ -(1 / 6 : ℝ)
  let dy : Fin 2 → ℝ := fun _ ↦ (1 / 6 : ℝ)
  let ds : Fin 2 → ℝ := fun _ ↦ -(1 / 3 : ℝ)
  refine ⟨A, b, c, xk, yk, x, y, s, ζ, dx, dy, ds,
    1, 1, 2, 1 / 2, 1, 1, 1 / 2, 1 / 4, 1, ?_⟩
  have hxs : ∀ i : Fin 2, 0 < x i ∧ 0 < s i := fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩
  have hprimal : ppmPrimalResidual A b 1 yk x y = 0 := by
    ext i; simp [ppmPrimalResidual_apply, A, b, x, y, yk]
  have hdual : ppmDualResidual A c 1 xk x y s = 0 := by
    ext i; simp [ppmDualResidual_apply, A, c, x, xk, y, s]
  have hdot : x ⬝ᵥ s = 2 := by simp [x, s, dotProduct]
  have hcomp : compMeasure x s = 1 := by rw [compMeasure_eq_div, hdot]; norm_num
  have hnbhd : InInfeasibleNbhd A b c 1 1 xk yk 2 (1 / 2) 1 1 x y s := by
    rw [inInfeasibleNbhd_iff, hprimal, hdual, vecNorm_zero, hcomp, hdot]
    refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ ?_, by norm_num, by norm_num⟩
    simp only [x, s]; norm_num
  have hstep : IsInexactNewtonStep A b c 1 1 xk yk x y s (1 / 2) ζ dx dy ds := by
    rw [isInexactNewtonStep_iff, rhsDual_def, rhsPrimal_def, hdual, hprimal, neg_zero]
    refine ⟨?_, ?_, ?_⟩
    · ext i; simp [A, dx, dy, ds]; norm_num
    · ext i; simp [A, dx, dy, ζ]
    · intro i; simp only [x, s, dx, ds, rhsComp_apply, hcomp]; norm_num
  have hζ : vecNorm ζ ≤ (1 / 4 : ℝ) * (x ⬝ᵥ s) := by
    rw [show ζ = 0 from rfl, vecNorm_zero, hdot]; norm_num
  have hμle : compMeasure x s ≤ 1 := by rw [hcomp]
  have hnewton := poly_newton_direction_bound zero_lt_one zero_lt_one (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) zero_lt_one hnbhd hμle hstep hζ
  exact ⟨zero_lt_one, zero_lt_one, by norm_num, by norm_num, by norm_num, zero_lt_one,
    zero_lt_one, by norm_num, by norm_num, by norm_num, zero_lt_one,
    posDef_primalSchurH A zero_lt_one zero_lt_one hxs,
    primalSchurH_inv_woodbury A zero_lt_one zero_lt_one hxs,
    hnbhd, hμle, hstep, hζ, hnewton.2.2.2⟩

end Witness

end Papers.arxiv_2307_05186
