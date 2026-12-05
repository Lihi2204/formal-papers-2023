module

public import Papers.arxiv_2305_04932.MMatrixPreliminaries
public import Papers.arxiv_2305_04932.OperatorPreliminaries
public import Papers.arxiv_2305_04932.ZOperatorsAndStability

/-!
# Group Invertibility and Trivial Range Monotonicity of Lyapunov and Stein Operators

This module formalizes Section 3, Part 2 (`main.tex`, lines
658–1085) of A. M. Encinas, Samir Mondal, and K. C. Sivakumar, "On an Analogue of a Property of
Singular $M$-matrices, for the Lyapunov and the Stein Operators" (`arXiv:2305.04932v1`) under
standard Lean axioms:

1. **Adjoint identities**: `LinearMap.adjoint (lyapunovSymmMap A) = lyapunovSymmMap Aᵀ` and
   `LinearMap.adjoint (steinSymmMap A) = steinSymmMap Aᵀ`, plus skew-adjoint / self-adjoint
   specializations for `Aᵀ = -A` and `Aᵀ = A`.
2. **Polynomial operator identities and group invertibility (Theorem 3.15)**: algebraic relations
   $L_A^2(X) = -2 S_A(X)$, $L_A^3 = -4 L_A$, $S_A^2 = 2 S_A$, and $S_A^\# = \frac{1}{4} S_A$ for
   $A^2 = -I$ (with a `Fin 2` counterexample to $2 S_A$), $L_A^2(X) = 2(X + A X A^\top)$,
   $L_A^3 = 4 L_A$, and $S_A^2 = 2 S_A$ for $A^2 = I$, and group invertibility of $L_A$ and $S_A$
   when $A^2 = -I$, $A^2 = I$, $A^\top = -A$, or $A^\top = A$.
3. **Nonnegative stability, Schur semi-stability, and Remark 3.16**: `Matrix.IsNonnegativeStable`
   and `Matrix.IsSchurSemistable`, nilpotency inheritance for $L_A$ and failure of group
   invertibility and trivial range monotonicity for nonzero $L_A$ when $A$ is nilpotent, plus the
   `2 × 2` Jordan witness `!![1, 1; 0, 1]` for Schur semi-stability without trivial range
   monotonicity of $S_A$.
4. **Trivial range monotonicity, corollaries, and `2 × 2` examples (Theorem 3.17, Corollary 3.18,
   Examples 3.19–3.21)**: trivial range monotonicity of $L_A, S_A$ ($A^2 = -I$), $S_A$ ($A^2 = I$),
   and $L_A$ ($A^\top = -A$), inheritance to $A^{-1}$ and $A^\#$, and direct `Fin 2` verifications.

## Main declarations

* **Adjoint identities**: `Matrix.adjoint_lyapunovSymmMap`, `Matrix.adjoint_steinSymmMap`,
  `Matrix.adjoint_lyapunovSymmMap_of_transpose_eq_neg`,
  `Matrix.adjoint_steinSymmMap_of_transpose_eq_neg`, `Matrix.adjoint_lyapunovSymmMap_of_isSymm`,
  `Matrix.adjoint_steinSymmMap_of_isSymm`.
* **Theorem 3.15 & algebraic identities**: `Matrix.lyapunovSymmMap_sq_of_sq_eq_neg_one`,
  `Matrix.lyapunovSymmMap_cube_of_sq_eq_neg_one`, `Matrix.steinSymmMap_sq_of_sq_eq_neg_one`,
  `Matrix.drazinInverse_steinSymmMap_of_sq_eq_neg_one`,
  `Matrix.exists_sq_eq_neg_one_drazinInverse_steinSymmMap_ne_two_smul_fin_two`,
  `Matrix.lyapunovSymmMap_sq_of_sq_eq_one`, `Matrix.lyapunovSymmMap_cube_of_sq_eq_one`,
  `Matrix.steinSymmMap_sq_of_sq_eq_one`, `Matrix.drazinInverse_steinSymmMap_of_sq_eq_one`,
  `Matrix.isGroupInvertible_lyapunovSymmMap_and_steinSymmMap`.
* **Stability & Remark 3.16**: `Matrix.IsNonnegativeStable`, `Matrix.IsSchurSemistable`,
  `Matrix.IsNilpotent.isNilpotent_lyapunovSymmMap`,
  `Matrix.IsNilpotent.not_isGroupInvertible_lyapunovSymmMap`,
  `Matrix.IsNilpotent.not_isTriviallyRangeMonotoneOp_lyapunovSymmMap`,
  `Matrix.exists_isNilpotent_not_isTriviallyRangeMonotoneOp_lyapunovSymmMap_fin_two`,
  `Matrix.exists_isSchurSemistable_not_isTriviallyRangeMonotoneOp_steinSymmMap_fin_two`.
* **Theorem 3.17 & Corollary 3.18**:
  `Matrix.isTriviallyRangeMonotoneOp_lyapunovSymmMap_and_steinSymmMap_of_sq_eq_neg_one`,
  `Matrix.isTriviallyRangeMonotoneOp_steinSymmMap_of_sq_eq_one`,
  `Matrix.isTriviallyRangeMonotoneOp_lyapunovSymmMap_of_transpose_eq_neg`,
  `Matrix.isTriviallyRangeMonotoneOp_lyapunovSymmMap_and_steinSymmMap_inv_of_sq_eq_neg_one`,
  `Matrix.isTriviallyRangeMonotoneOp_steinSymmMap_inv_of_sq_eq_one`,
  `Matrix.isTriviallyRangeMonotoneOp_lyapunovSymmMap_drazinInverse_of_transpose_eq_neg`.
* **Examples 3.19–3.21**: `Matrix.symplecticFinTwo`, `Matrix.swapFinTwo`,
  `Matrix.isTriviallyRangeMonotoneOp_steinSymmMap_symplecticFinTwo`,
  `Matrix.isTriviallyRangeMonotoneOp_steinSymmMap_swapFinTwo`,
  `Matrix.isTriviallyRangeMonotoneOp_lyapunovSymmMap_symplecticFinTwo`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (lines 658–1085) of
`arXiv:2305.04932v1`: adjoint identities (line 658); Theorem 3.15 (`\label{gpinvexist}`, lines
661–713); stability definitions and Remark 3.16 (`\label{remlyapunov}`, lines 716–720); Theorem 3.17
(`\label{trangemonotone}`, lines 996–1017); Corollary 3.18 (lines 1021–1023); and Examples 3.19–3.21
(`\label{illus_st(a)}`, `\label{illus_st(b)}`, `\label{illus_lyst}`, lines 1027–1085).
-/

public section

namespace Papers.arxiv_2305_04932

open scoped _root_.Matrix
open _root_.Matrix

namespace Matrix

/-! ### 1. Adjoint identities for `lyapunovSymmMap` and `steinSymmMap` -/

section AdjointIdentities

variable {ι : Type*} [Fintype ι]

/-- With respect to the Frobenius inner product on `Matrix.SymmFrobenius ι`, the adjoint of the
Lyapunov operator `lyapunovSymmMap A` is `lyapunovSymmMap Aᵀ`. -/
theorem adjoint_lyapunovSymmMap (A : Matrix ι ι ℝ) :
    LinearMap.adjoint (lyapunovSymmMap A) = lyapunovSymmMap Aᵀ := by
  ext X : 1; refine ext_inner_right ℝ fun Y ↦ ?_
  rw [LinearMap.adjoint_inner_left, SymmFrobenius.inner_eq_trace_mul,
    SymmFrobenius.inner_eq_trace_mul, toMatrix_lyapunovSymmMap, toMatrix_lyapunovSymmMap,
    _root_.Matrix.transpose_transpose, _root_.Matrix.mul_add, _root_.Matrix.add_mul,
    _root_.Matrix.trace_add, _root_.Matrix.trace_add]
  rw [add_comm, ← _root_.Matrix.mul_assoc X.toMatrix Y.toMatrix Aᵀ,
    _root_.Matrix.trace_mul_comm (X.toMatrix * Y.toMatrix) Aᵀ, ← _root_.Matrix.mul_assoc,
    _root_.Matrix.mul_assoc X.toMatrix A Y.toMatrix]

/-- With respect to the Frobenius inner product on `Matrix.SymmFrobenius ι`, the adjoint of the
Stein operator `steinSymmMap A` is `steinSymmMap Aᵀ`. -/
theorem adjoint_steinSymmMap (A : Matrix ι ι ℝ) :
    LinearMap.adjoint (steinSymmMap A) = steinSymmMap Aᵀ := by
  ext X : 1; refine ext_inner_right ℝ fun Y ↦ ?_
  rw [LinearMap.adjoint_inner_left, SymmFrobenius.inner_eq_trace_mul,
    SymmFrobenius.inner_eq_trace_mul, toMatrix_steinSymmMap, toMatrix_steinSymmMap,
    _root_.Matrix.transpose_transpose, _root_.Matrix.mul_sub, _root_.Matrix.sub_mul,
    _root_.Matrix.trace_sub, _root_.Matrix.trace_sub]
  congr 1
  calc (X.toMatrix * (A * Y.toMatrix * Aᵀ)).trace
    _ = ((X.toMatrix * A) * (Y.toMatrix * Aᵀ)).trace := by simp only [_root_.Matrix.mul_assoc]
    _ = ((Y.toMatrix * Aᵀ) * (X.toMatrix * A)).trace := _root_.Matrix.trace_mul_comm _ _
    _ = (Y.toMatrix * (Aᵀ * X.toMatrix * A)).trace := by simp only [_root_.Matrix.mul_assoc]
    _ = (Aᵀ * X.toMatrix * A * Y.toMatrix).trace := _root_.Matrix.trace_mul_comm _ _

/-- When `Aᵀ = -A`, `lyapunovSymmMap A` is skew-adjoint on `Matrix.SymmFrobenius ι`. -/
theorem adjoint_lyapunovSymmMap_of_transpose_eq_neg {A : Matrix ι ι ℝ} (hA : Aᵀ = -A) :
    LinearMap.adjoint (lyapunovSymmMap A) = -lyapunovSymmMap A := by
  rw [adjoint_lyapunovSymmMap, hA, lyapunovSymmMap_neg]

/-- When `Aᵀ = -A`, `steinSymmMap A` is self-adjoint on `Matrix.SymmFrobenius ι`. -/
theorem adjoint_steinSymmMap_of_transpose_eq_neg {A : Matrix ι ι ℝ} (hA : Aᵀ = -A) :
    LinearMap.adjoint (steinSymmMap A) = steinSymmMap A := by
  rw [adjoint_steinSymmMap, hA, steinSymmMap_neg]

/-- When `Aᵀ = A`, `lyapunovSymmMap A` is self-adjoint on `Matrix.SymmFrobenius ι`. -/
theorem adjoint_lyapunovSymmMap_of_isSymm {A : Matrix ι ι ℝ} (hA : Aᵀ = A) :
    LinearMap.adjoint (lyapunovSymmMap A) = lyapunovSymmMap A := by rw [adjoint_lyapunovSymmMap, hA]

/-- When `Aᵀ = A`, `steinSymmMap A` is self-adjoint on `Matrix.SymmFrobenius ι`. -/
theorem adjoint_steinSymmMap_of_isSymm {A : Matrix ι ι ℝ} (hA : Aᵀ = A) :
    LinearMap.adjoint (steinSymmMap A) = steinSymmMap A := by rw [adjoint_steinSymmMap, hA]

end AdjointIdentities

/-! ### 2. Polynomial identities and group invertibility (Theorem 3.15) -/

section GroupInvertibility

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma transpose_sq_eq_of_sq_eq_pm_one {A : Matrix ι ι ℝ}
    (hA : A ^ 2 = 1 ∨ A ^ 2 = -1) : (Aᵀ) ^ 2 = A ^ 2 := by
  rw [← _root_.Matrix.transpose_pow]; rcases hA with h | h <;> simp [h]

private lemma toMatrix_lyapunovSymmMap_sq_general (A : Matrix ι ι ℝ) (X : SymmFrobenius ι) :
    ((lyapunovSymmMap A ^ 2) X).toMatrix =
      A ^ 2 * X.toMatrix + (2 : ℝ) • (A * X.toMatrix * Aᵀ) + X.toMatrix * (Aᵀ) ^ 2 := by
  rw [sq, mul_apply_eq_comp, toMatrix_lyapunovSymmMap, toMatrix_lyapunovSymmMap]; ext i j
  simp only [sq, _root_.Matrix.mul_add, _root_.Matrix.add_mul, _root_.Matrix.mul_assoc,
    _root_.Matrix.add_apply, _root_.Matrix.smul_apply, smul_eq_mul]; ring

private lemma steinSymmMap_sq_of_sq_eq_pm_one {A : Matrix ι ι ℝ}
    (hA : A ^ 2 = 1 ∨ A ^ 2 = -1) : steinSymmMap A ^ 2 = (2 : ℝ) • steinSymmMap A := by
  have hAT : (Aᵀ) ^ 2 = A ^ 2 := transpose_sq_eq_of_sq_eq_pm_one hA
  ext X : 1; apply SymmFrobenius.toMatrix_injective
  rw [sq, mul_apply_eq_comp, toMatrix_steinSymmMap, toMatrix_steinSymmMap,
    LinearMap.smul_apply, map_smul, toMatrix_steinSymmMap]
  have hmul : (X.toMatrix - A * X.toMatrix * Aᵀ) - A * (X.toMatrix - A * X.toMatrix * Aᵀ) * Aᵀ =
      X.toMatrix - A * X.toMatrix * Aᵀ - A * X.toMatrix * Aᵀ + A ^ 2 * X.toMatrix * (Aᵀ) ^ 2 := by
    simp only [sq, _root_.Matrix.mul_sub, _root_.Matrix.sub_mul, _root_.Matrix.mul_assoc]; abel
  rw [hmul, hAT]
  rcases hA with h | h <;> rw [h] <;> ext i j <;>
    simp only [_root_.Matrix.add_apply, _root_.Matrix.sub_apply, _root_.Matrix.neg_mul,
      _root_.Matrix.mul_neg, _root_.Matrix.one_mul, _root_.Matrix.mul_one,
      _root_.Matrix.neg_apply, _root_.Matrix.smul_apply, smul_eq_mul] <;> ring

/-- When `A ^ 2 = -1`, `(lyapunovSymmMap A ^ 2) X = (-2 : ℝ) • steinSymmMap A X`. -/
theorem lyapunovSymmMap_sq_of_sq_eq_neg_one {A : Matrix ι ι ℝ} (hA : A ^ 2 = -1)
    (X : SymmFrobenius ι) : (lyapunovSymmMap A ^ 2) X = (-2 : ℝ) • steinSymmMap A X := by
  have hAT : (Aᵀ) ^ 2 = -1 := by rw [transpose_sq_eq_of_sq_eq_pm_one (.inr hA), hA]
  apply SymmFrobenius.toMatrix_injective
  rw [toMatrix_lyapunovSymmMap_sq_general, hA, hAT, map_smul, toMatrix_steinSymmMap]
  ext i j
  simp only [_root_.Matrix.add_apply, _root_.Matrix.sub_apply, _root_.Matrix.neg_mul,
    _root_.Matrix.mul_neg, _root_.Matrix.one_mul, _root_.Matrix.mul_one, _root_.Matrix.neg_apply,
    _root_.Matrix.smul_apply, smul_eq_mul]
  ring

/-- When `A ^ 2 = -1`, `lyapunovSymmMap A ^ 3 = (-4 : ℝ) • lyapunovSymmMap A`. -/
theorem lyapunovSymmMap_cube_of_sq_eq_neg_one {A : Matrix ι ι ℝ} (hA : A ^ 2 = -1) :
    lyapunovSymmMap A ^ 3 = (-4 : ℝ) • lyapunovSymmMap A := by
  have hAT : (Aᵀ) ^ 2 = -1 := by rw [transpose_sq_eq_of_sq_eq_pm_one (.inr hA), hA]
  ext X : 1
  apply SymmFrobenius.toMatrix_injective
  rw [pow_succ', mul_apply_eq_comp, lyapunovSymmMap_sq_of_sq_eq_neg_one hA, map_smul, map_smul,
    toMatrix_lyapunovSymmMap, toMatrix_steinSymmMap, LinearMap.smul_apply, map_smul,
    toMatrix_lyapunovSymmMap]
  have hmul : A * (X.toMatrix - A * X.toMatrix * Aᵀ) + (X.toMatrix - A * X.toMatrix * Aᵀ) * Aᵀ =
      A * X.toMatrix - A ^ 2 * X.toMatrix * Aᵀ + X.toMatrix * Aᵀ - A * X.toMatrix * (Aᵀ) ^ 2 := by
    simp only [sq, _root_.Matrix.mul_sub, _root_.Matrix.sub_mul, _root_.Matrix.mul_assoc]; abel
  rw [hmul, hA, hAT]
  ext i j
  simp only [_root_.Matrix.add_apply, _root_.Matrix.sub_apply, _root_.Matrix.neg_mul,
    _root_.Matrix.mul_neg, _root_.Matrix.one_mul, _root_.Matrix.mul_one, _root_.Matrix.neg_apply,
    _root_.Matrix.smul_apply, smul_eq_mul]
  ring

/-- When `A ^ 2 = -1`, `steinSymmMap A ^ 2 = (2 : ℝ) • steinSymmMap A`. -/
theorem steinSymmMap_sq_of_sq_eq_neg_one {A : Matrix ι ι ℝ} (hA : A ^ 2 = -1) :
    steinSymmMap A ^ 2 = (2 : ℝ) • steinSymmMap A :=
  steinSymmMap_sq_of_sq_eq_pm_one (.inr hA)

/-- When `A ^ 2 = -1`, the group (Drazin) inverse of `steinSymmMap A` is
`(1 / 4 : ℝ) • steinSymmMap A`. -/
theorem drazinInverse_steinSymmMap_of_sq_eq_neg_one {A : Matrix ι ι ℝ} (hA : A ^ 2 = -1) :
    drazinInverse (steinSymmMap A) = (1 / 4 : ℝ) • steinSymmMap A := by
  rw [Module.End.drazinInverse_of_pow_eq_smul_of_ne_zero le_rfl
    (steinSymmMap_sq_of_sq_eq_neg_one hA) (by norm_num)]
  norm_num

/-- Concrete `Fin 2` witness documenting the typographic factor at line 689 of
`arXiv:2305.04932v1`: for `A = !![0, 1; -1, 0]`, `A ^ 2 = -1` and
`drazinInverse (steinSymmMap A) = (1 / 4 : ℝ) • steinSymmMap A`, whereas `(2 : ℝ) • steinSymmMap A`
fails `S_A * L * S_A = S_A`. -/
theorem exists_sq_eq_neg_one_drazinInverse_steinSymmMap_ne_two_smul_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A ^ 2 = -1 ∧
        drazinInverse (steinSymmMap A) = (1 / 4 : ℝ) • steinSymmMap A ∧
        steinSymmMap A * ((2 : ℝ) • steinSymmMap A) * steinSymmMap A ≠ steinSymmMap A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
  have hA2 : A ^ 2 = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, sq, _root_.Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨A, hA2, drazinInverse_steinSymmMap_of_sq_eq_neg_one hA2, fun heq ↦ ?_⟩
  have hsq := steinSymmMap_sq_of_sq_eq_neg_one hA2
  have hcalc : steinSymmMap A * ((2 : ℝ) • steinSymmMap A) * steinSymmMap A =
      (8 : ℝ) • steinSymmMap A := by
    calc steinSymmMap A * ((2 : ℝ) • steinSymmMap A) * steinSymmMap A
      _ = (2 : ℝ) • (steinSymmMap A ^ 2 * steinSymmMap A) := by
          simp only [sq, mul_smul_comm, smul_mul_assoc]
      _ = (8 : ℝ) • steinSymmMap A := by
          rw [hsq, smul_mul_assoc, ← sq, hsq, smul_smul, smul_smul]; norm_num
  rw [hcalc] at heq
  have h00 := congrArg (fun T : Module.End ℝ (SymmFrobenius (Fin 2)) ↦
    (T (SymmFrobenius.symmSingle 0 0)).toMatrix 0 0) heq
  simp only [A, LinearMap.smul_apply, map_smul, toMatrix_steinSymmMap,
    SymmFrobenius.toMatrix_symmSingle_self, _root_.Matrix.smul_apply, smul_eq_mul,
    _root_.Matrix.sub_apply, _root_.Matrix.mul_apply, _root_.Matrix.transpose_apply,
    Fin.sum_univ_two, _root_.Matrix.of_apply, _root_.Matrix.cons_val_zero,
    _root_.Matrix.cons_val_one, _root_.Matrix.cons_val_fin_one] at h00
  norm_num at h00

/-- Matrix form of `(lyapunovSymmMap A ^ 2) X` when `A ^ 2 = 1`:
`((lyapunovSymmMap A ^ 2) X).toMatrix = (2 : ℝ) • (X.toMatrix + A * X.toMatrix * Aᵀ)`. -/
theorem toMatrix_lyapunovSymmMap_sq_of_sq_eq_one {A : Matrix ι ι ℝ} (hA : A ^ 2 = 1)
    (X : SymmFrobenius ι) :
    ((lyapunovSymmMap A ^ 2) X).toMatrix = (2 : ℝ) • (X.toMatrix + A * X.toMatrix * Aᵀ) := by
  have hAT : (Aᵀ) ^ 2 = 1 := by rw [transpose_sq_eq_of_sq_eq_pm_one (.inl hA), hA]
  rw [toMatrix_lyapunovSymmMap_sq_general, hA, hAT]
  ext i j
  simp only [_root_.Matrix.add_apply, _root_.Matrix.one_mul, _root_.Matrix.mul_one,
    _root_.Matrix.smul_apply, smul_eq_mul]
  ring

/-- Operator form of `(lyapunovSymmMap A ^ 2) X` when `A ^ 2 = 1`. -/
theorem lyapunovSymmMap_sq_of_sq_eq_one {A : Matrix ι ι ℝ} (hA : A ^ 2 = 1)
    (X : SymmFrobenius ι) :
    (lyapunovSymmMap A ^ 2) X =
      (2 : ℝ) • (X + SymmFrobenius.ofIsSymm (A * X.toMatrix * Aᵀ) (by
        rw [_root_.Matrix.IsSymm, _root_.Matrix.transpose_mul, _root_.Matrix.transpose_mul,
          _root_.Matrix.transpose_transpose, X.transpose_toMatrix, _root_.Matrix.mul_assoc])) := by
  apply SymmFrobenius.toMatrix_injective
  rw [toMatrix_lyapunovSymmMap_sq_of_sq_eq_one hA, map_smul, map_add,
    SymmFrobenius.toMatrix_ofIsSymm]

/-- When `A ^ 2 = 1`, `lyapunovSymmMap A ^ 3 = (4 : ℝ) • lyapunovSymmMap A`. -/
theorem lyapunovSymmMap_cube_of_sq_eq_one {A : Matrix ι ι ℝ} (hA : A ^ 2 = 1) :
    lyapunovSymmMap A ^ 3 = (4 : ℝ) • lyapunovSymmMap A := by
  have hAT : (Aᵀ) ^ 2 = 1 := by rw [transpose_sq_eq_of_sq_eq_pm_one (.inl hA), hA]
  ext X : 1
  apply SymmFrobenius.toMatrix_injective
  rw [pow_succ', mul_apply_eq_comp, toMatrix_lyapunovSymmMap,
    toMatrix_lyapunovSymmMap_sq_of_sq_eq_one hA, LinearMap.smul_apply, map_smul,
    toMatrix_lyapunovSymmMap]
  have hmul : A * ((2 : ℝ) • (X.toMatrix + A * X.toMatrix * Aᵀ)) +
      ((2 : ℝ) • (X.toMatrix + A * X.toMatrix * Aᵀ)) * Aᵀ =
      (2 : ℝ) • (A * X.toMatrix + A ^ 2 * X.toMatrix * Aᵀ +
        X.toMatrix * Aᵀ + A * X.toMatrix * (Aᵀ) ^ 2) := by
    simp only [sq, _root_.Matrix.mul_smul, _root_.Matrix.smul_mul, _root_.Matrix.mul_add,
      _root_.Matrix.add_mul, _root_.Matrix.mul_assoc, smul_add]; abel
  rw [hmul, hA, hAT]
  ext i j
  simp only [_root_.Matrix.add_apply, _root_.Matrix.one_mul, _root_.Matrix.mul_one,
    _root_.Matrix.smul_apply, smul_eq_mul]
  ring

/-- When `A ^ 2 = 1`, `steinSymmMap A ^ 2 = (2 : ℝ) • steinSymmMap A`. -/
theorem steinSymmMap_sq_of_sq_eq_one {A : Matrix ι ι ℝ} (hA : A ^ 2 = 1) :
    steinSymmMap A ^ 2 = (2 : ℝ) • steinSymmMap A :=
  steinSymmMap_sq_of_sq_eq_pm_one (.inl hA)

/-- When `A ^ 2 = 1`, the group (Drazin) inverse of `steinSymmMap A` is
`(1 / 4 : ℝ) • steinSymmMap A`. -/
theorem drazinInverse_steinSymmMap_of_sq_eq_one {A : Matrix ι ι ℝ} (hA : A ^ 2 = 1) :
    drazinInverse (steinSymmMap A) = (1 / 4 : ℝ) • steinSymmMap A := by
  rw [Module.End.drazinInverse_of_pow_eq_smul_of_ne_zero le_rfl
    (steinSymmMap_sq_of_sq_eq_one hA) (by norm_num)]
  norm_num

/-- **Theorem 3.15(a)**: if `A ^ 2 = -1`, then both `lyapunovSymmMap A` and `steinSymmMap A`
are group invertible on `Matrix.SymmFrobenius ι`. -/
theorem isGroupInvertible_lyapunovSymmMap_and_steinSymmMap_of_sq_eq_neg_one {A : Matrix ι ι ℝ}
    (hA : A ^ 2 = -1) :
    IsGroupInvertible (lyapunovSymmMap A) ∧ IsGroupInvertible (steinSymmMap A) :=
  ⟨Module.End.isGroupInvertible_of_pow_eq_smul_of_ne_zero (by decide)
      (lyapunovSymmMap_cube_of_sq_eq_neg_one hA) (by norm_num),
    Module.End.isGroupInvertible_of_pow_eq_smul_of_ne_zero le_rfl
      (steinSymmMap_sq_of_sq_eq_neg_one hA) (by norm_num)⟩

/-- **Theorem 3.15(b)**: if `A ^ 2 = 1`, then both `lyapunovSymmMap A` and `steinSymmMap A`
are group invertible on `Matrix.SymmFrobenius ι`. -/
theorem isGroupInvertible_lyapunovSymmMap_and_steinSymmMap_of_sq_eq_one {A : Matrix ι ι ℝ}
    (hA : A ^ 2 = 1) :
    IsGroupInvertible (lyapunovSymmMap A) ∧ IsGroupInvertible (steinSymmMap A) :=
  ⟨Module.End.isGroupInvertible_of_pow_eq_smul_of_ne_zero (by decide)
      (lyapunovSymmMap_cube_of_sq_eq_one hA) (by norm_num),
    Module.End.isGroupInvertible_of_pow_eq_smul_of_ne_zero le_rfl
      (steinSymmMap_sq_of_sq_eq_one hA) (by norm_num)⟩

omit [DecidableEq ι] in
/-- **Theorem 3.15(c)**: if `Aᵀ = -A`, then both `lyapunovSymmMap A` and `steinSymmMap A`
are group invertible on `Matrix.SymmFrobenius ι`. -/
theorem isGroupInvertible_lyapunovSymmMap_and_steinSymmMap_of_transpose_eq_neg {A : Matrix ι ι ℝ}
    (hA : Aᵀ = -A) :
    IsGroupInvertible (lyapunovSymmMap A) ∧ IsGroupInvertible (steinSymmMap A) :=
  ⟨LinearMap.isGroupInvertible_of_adjoint_eq_neg_self
      (adjoint_lyapunovSymmMap_of_transpose_eq_neg hA),
    LinearMap.isGroupInvertible_of_adjoint_eq_self
      (adjoint_steinSymmMap_of_transpose_eq_neg hA)⟩

omit [DecidableEq ι] in
/-- **Theorem 3.15(d)**: if `Aᵀ = A`, then both `lyapunovSymmMap A` and `steinSymmMap A`
are group invertible on `Matrix.SymmFrobenius ι`. -/
theorem isGroupInvertible_lyapunovSymmMap_and_steinSymmMap_of_isSymm {A : Matrix ι ι ℝ}
    (hA : Aᵀ = A) :
    IsGroupInvertible (lyapunovSymmMap A) ∧ IsGroupInvertible (steinSymmMap A) :=
  ⟨LinearMap.isGroupInvertible_of_adjoint_eq_self (adjoint_lyapunovSymmMap_of_isSymm hA),
    LinearMap.isGroupInvertible_of_adjoint_eq_self (adjoint_steinSymmMap_of_isSymm hA)⟩

/-- **Theorem 3.15**: if `A ^ 2 = -1 ∨ A ^ 2 = 1 ∨ Aᵀ = -A ∨ Aᵀ = A`, then both
`lyapunovSymmMap A` and `steinSymmMap A` are group invertible on `Matrix.SymmFrobenius ι`. -/
theorem isGroupInvertible_lyapunovSymmMap_and_steinSymmMap {A : Matrix ι ι ℝ}
    (hA : A ^ 2 = -1 ∨ A ^ 2 = 1 ∨ Aᵀ = -A ∨ Aᵀ = A) :
    IsGroupInvertible (lyapunovSymmMap A) ∧ IsGroupInvertible (steinSymmMap A) := by
  rcases hA with h | h | h | h
  · exact isGroupInvertible_lyapunovSymmMap_and_steinSymmMap_of_sq_eq_neg_one h
  · exact isGroupInvertible_lyapunovSymmMap_and_steinSymmMap_of_sq_eq_one h
  · exact isGroupInvertible_lyapunovSymmMap_and_steinSymmMap_of_transpose_eq_neg h
  · exact isGroupInvertible_lyapunovSymmMap_and_steinSymmMap_of_isSymm h

end GroupInvertibility

/-! ### 3. Nonnegative stability, Schur semi-stability, and Remark 3.16 -/

section StabilityAndRemark

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `A : Matrix ι ι ℝ` is **nonnegative stable** if every complex eigenvalue
`μ ∈ spectrum ℂ (A.map Complex.ofRealHom)` satisfies `0 ≤ μ.re`. -/
def IsNonnegativeStable (A : Matrix ι ι ℝ) : Prop :=
  ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), 0 ≤ μ.re

/-- Definitional expansion of `Matrix.IsNonnegativeStable`. -/
theorem isNonnegativeStable_def (A : Matrix ι ι ℝ) :
    IsNonnegativeStable A ↔ ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), 0 ≤ μ.re := Iff.rfl

@[simp, grind =] theorem isNonnegativeStable_iff {A : Matrix ι ι ℝ} :
    IsNonnegativeStable A ↔ ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), 0 ≤ μ.re := Iff.rfl

/-- A real square matrix `A : Matrix ι ι ℝ` is **Schur semi-stable** if every complex eigenvalue
`μ ∈ spectrum ℂ (A.map Complex.ofRealHom)` lies in the closed unit disk (`‖μ‖ ≤ 1`). -/
def IsSchurSemistable (A : Matrix ι ι ℝ) : Prop :=
  ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ ≤ 1

/-- Definitional expansion of `Matrix.IsSchurSemistable`. -/
theorem isSchurSemistable_def (A : Matrix ι ι ℝ) :
    IsSchurSemistable A ↔ ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ ≤ 1 := Iff.rfl

@[simp, grind =] theorem isSchurSemistable_iff {A : Matrix ι ι ℝ} :
    IsSchurSemistable A ↔ ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ ≤ 1 := Iff.rfl

/-- Every positive stable matrix is nonnegative stable. -/
theorem IsPositiveStable.isNonnegativeStable {A : Matrix ι ι ℝ} (hA : IsPositiveStable A) :
    IsNonnegativeStable A := fun μ hμ ↦ (isPositiveStable_iff_forall_mem_spectrum.mp hA μ hμ).le

/-- Every Schur stable matrix is Schur semi-stable. -/
theorem IsSchurStable.isSchurSemistable {A : Matrix ι ι ℝ} (hA : A.IsSchurStable) :
    IsSchurSemistable A := fun μ hμ ↦
  ((isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hA) μ hμ).le

private lemma eq_zero_of_mem_spectrum_of_isNilpotent {A : Matrix ι ι ℝ} (hA : IsNilpotent A)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofRealHom)) : μ = 0 := by
  have hcoe : (A.map Complex.ofRealHom : Matrix ι ι ℂ) = A.map Complex.ofReal := by ext i j; rfl
  rw [hcoe, _root_.Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
  obtain ⟨v, hv, hmv⟩ := hμ
  obtain ⟨k, hk⟩ := hA
  have hpow : ∀ m : ℕ, ((A.map Complex.ofReal) ^ m) *ᵥ v = (μ ^ m) • v := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← _root_.Matrix.mulVec_mulVec, ih, _root_.Matrix.mulVec_smul, hmv,
        smul_smul, ← pow_succ]
  have hzero : ((A.map Complex.ofReal) ^ k) = 0 := by
    rw [← hcoe, ← _root_.Matrix.map_pow, hk]; ext i j; simp
  have hkv := hpow k
  rw [hzero, _root_.Matrix.zero_mulVec] at hkv
  rcases smul_eq_zero.mp hkv.symm with hμk | hv0
  · have hμ0 : ∀ m : ℕ, μ ^ m = 0 → μ = 0 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, mul_eq_zero]
        rintro (hm | h1)
        · exact ih hm
        · exact h1
    exact hμ0 k hμk
  · exact False.elim (hv hv0)

/-- Every nilpotent real square matrix is nonnegative stable. -/
theorem IsNilpotent.isNonnegativeStable {A : Matrix ι ι ℝ} (hA : IsNilpotent A) :
    IsNonnegativeStable A := fun μ hμ ↦ by rw [eq_zero_of_mem_spectrum_of_isNilpotent hA hμ]; simp

/-- Every nilpotent real square matrix is Schur semi-stable. -/
theorem IsNilpotent.isSchurSemistable {A : Matrix ι ι ℝ} (hA : IsNilpotent A) :
    IsSchurSemistable A := fun μ hμ ↦ by rw [eq_zero_of_mem_spectrum_of_isNilpotent hA hμ]; simp

/-- **Remark 3.16 (nilpotency of `lyapunovSymmMap A`)**: if `A : Matrix ι ι ℝ` is nilpotent, then
`lyapunovSymmMap A` is nilpotent on `Matrix.SymmFrobenius ι`. -/
theorem IsNilpotent.isNilpotent_lyapunovSymmMap {A : Matrix ι ι ℝ} (hA : IsNilpotent A) :
    IsNilpotent (lyapunovSymmMap A) := by
  obtain ⟨k, hk⟩ := hA
  let L : Module.End ℝ (Matrix ι ι ℝ) := LinearMap.mulLeft ℝ A
  let R : Module.End ℝ (Matrix ι ι ℝ) := LinearMap.mulRight ℝ Aᵀ
  have hcomm : Commute L R := by ext M i j; simp [L, R, _root_.Matrix.mul_assoc]
  have hLk : L ^ k = 0 := by
    ext M i j
    have hpow : ∀ m : ℕ, (L ^ m) M = A ^ m * M := fun m ↦ by
      induction m with
      | zero => simp [L]
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, ih]; simp [L, pow_succ', _root_.Matrix.mul_assoc]
    rw [hpow k, hk, _root_.Matrix.zero_mul, LinearMap.zero_apply]
  have hRk : R ^ k = 0 := by
    ext M i j
    have hpow : ∀ m : ℕ, (R ^ m) M = M * (Aᵀ) ^ m := fun m ↦ by
      induction m with
      | zero => simp [R]
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, ih]; simp [R, pow_succ, _root_.Matrix.mul_assoc]
    have hATk : (Aᵀ) ^ k = 0 := by
      rw [← _root_.Matrix.transpose_pow, hk, _root_.Matrix.transpose_zero]
    rw [hpow k, hATk, _root_.Matrix.mul_zero, LinearMap.zero_apply]
  obtain ⟨N, hN⟩ := hcomm.isNilpotent_add ⟨k, hLk⟩ ⟨k, hRk⟩
  refine ⟨N, ?_⟩
  ext X : 1
  apply SymmFrobenius.toMatrix_injective
  have hiter : ∀ m : ℕ, ((lyapunovSymmMap A ^ m) X).toMatrix = ((L + R) ^ m) X.toMatrix :=
    fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, toMatrix_lyapunovSymmMap, ih, pow_succ',
          mul_apply_eq_comp, LinearMap.add_apply]; rfl
  rw [hiter N, hN, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- If `A` is nilpotent and `lyapunovSymmMap A ≠ 0`, then `lyapunovSymmMap A` is not group
invertible. -/
theorem IsNilpotent.not_isGroupInvertible_lyapunovSymmMap {A : Matrix ι ι ℝ} (hA : IsNilpotent A)
    (hne : lyapunovSymmMap A ≠ 0) : ¬ IsGroupInvertible (lyapunovSymmMap A) := fun hG ↦ by
  obtain ⟨L, hTLT, _, hcomm⟩ := Module.End.isGroupInvertible_iff_exists_mul_and_comm.mp hG
  obtain ⟨N, hN⟩ := IsNilpotent.isNilpotent_lyapunovSymmMap hA
  have hpow : ∀ m : ℕ, lyapunovSymmMap A = lyapunovSymmMap A ^ (m + 1) * L ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      calc lyapunovSymmMap A
        _ = lyapunovSymmMap A ^ (m + 1) * L ^ m := ih
        _ = (lyapunovSymmMap A ^ m * (lyapunovSymmMap A * L * lyapunovSymmMap A)) * L ^ m := by
            rw [hTLT, ← pow_succ]
        _ = lyapunovSymmMap A ^ (m + 2) * L ^ (m + 1) := by
            rw [pow_succ, pow_succ', pow_succ']; simp only [mul_assoc, ← hcomm]
            rw [← mul_assoc (lyapunovSymmMap A ^ m), ← pow_succ, pow_succ', mul_assoc]
  have hzero := hpow N
  rw [pow_succ', hN, mul_zero, zero_mul] at hzero
  exact hne hzero

/-- If `A` is nilpotent and `lyapunovSymmMap A ≠ 0`, then `lyapunovSymmMap A` is not trivially
range monotone. -/
theorem IsNilpotent.not_isTriviallyRangeMonotoneOp_lyapunovSymmMap {A : Matrix ι ι ℝ}
    (hA : IsNilpotent A) (hne : lyapunovSymmMap A ≠ 0) :
    ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp (lyapunovSymmMap A) := fun htrm ↦
  IsNilpotent.not_isGroupInvertible_lyapunovSymmMap hA hne htrm.isGroupInvertible

/-- **Remark 3.16 (nilpotency witness on `Fin 2`)**: `A = !![0, 1; 0, 0]` is nilpotent (hence
nonnegative stable), `lyapunovSymmMap A` is nilpotent and nonzero, and `lyapunovSymmMap A` fails to
be group invertible or trivially range monotone. -/
theorem exists_isNilpotent_not_isTriviallyRangeMonotoneOp_lyapunovSymmMap_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      IsNilpotent A ∧ IsNonnegativeStable A ∧
        IsNilpotent (lyapunovSymmMap A) ∧ lyapunovSymmMap A ≠ 0 ∧
        ¬ IsGroupInvertible (lyapunovSymmMap A) ∧
        ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp (lyapunovSymmMap A) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  have hnil : IsNilpotent A := ⟨2, by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, sq, _root_.Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hne : lyapunovSymmMap A ≠ 0 := fun h0 ↦ by
    have happ := congrArg (fun T : Module.End ℝ (SymmFrobenius (Fin 2)) ↦
      (T (SymmFrobenius.symmSingle 1 1)).toMatrix 0 1) h0
    simp only [A, toMatrix_lyapunovSymmMap, SymmFrobenius.toMatrix_symmSingle_self,
      _root_.Matrix.add_apply, _root_.Matrix.mul_apply, _root_.Matrix.transpose_apply,
      Fin.sum_univ_two, _root_.Matrix.of_apply, _root_.Matrix.cons_val_zero,
      _root_.Matrix.cons_val_one, _root_.Matrix.cons_val_fin_one, LinearMap.zero_apply,
      map_zero, _root_.Matrix.zero_apply] at happ
    norm_num at happ
  exact ⟨A, hnil, IsNilpotent.isNonnegativeStable hnil,
    IsNilpotent.isNilpotent_lyapunovSymmMap hnil, hne,
    IsNilpotent.not_isGroupInvertible_lyapunovSymmMap hnil hne,
    IsNilpotent.not_isTriviallyRangeMonotoneOp_lyapunovSymmMap hnil hne⟩

/-- **Remark 3.16 & Example 3.2 (`\label{remstein}`)**: `A = !![1, 1; 0, 1]` is Schur semi-stable
(its sole eigenvalue is `1`), yet `steinSymmMap A` is not trivially range monotone. -/
theorem exists_isSchurSemistable_not_isTriviallyRangeMonotoneOp_steinSymmMap_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      IsSchurSemistable A ∧ ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap A) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  have hschur : IsSchurSemistable A := by
    rw [isSchurSemistable_iff]; intro μ hμ
    have hcoe : (A.map Complex.ofRealHom : Matrix (Fin 2) (Fin 2) ℂ) = A.map Complex.ofReal := by
      ext i j; rfl
    rw [hcoe, _root_.Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
    obtain ⟨v, hv, hmv⟩ := hμ
    have h0 := congrFun hmv 0; have h1 := congrFun hmv 1
    simp only [A, _root_.Matrix.map_apply, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      _root_.Matrix.of_apply, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
      _root_.Matrix.cons_val_fin_one, Complex.ofReal_one, Complex.ofReal_zero, one_mul,
      zero_mul, zero_add, Pi.smul_apply, smul_eq_mul] at h0 h1
    have hμ_eq : μ = 1 := by
      by_cases hv1 : v 1 = 0
      · have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
        rw [hv1, add_zero] at h0; exact mul_left_cancel₀ hv0 (by linear_combination -h0)
      · exact mul_left_cancel₀ hv1 (by linear_combination -h1)
    rw [hμ_eq]; simp
  refine ⟨A, hschur, fun htrm ↦ ?_⟩
  let X : SymmFrobenius (Fin 2) := -(SymmFrobenius.symmSingle 0 0)
  let Y : SymmFrobenius (Fin 2) := (1 / 2 : ℝ) • SymmFrobenius.symmSingle 0 1
  have hne01 : (0 : Fin 2) ≠ 1 := by decide
  have hSY : steinSymmMap A Y = X := by
    apply SymmFrobenius.toMatrix_injective; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A, X, Y, toMatrix_steinSymmMap, map_neg, map_smul,
        SymmFrobenius.toMatrix_symmSingle_self, SymmFrobenius.toMatrix_symmSingle_of_ne hne01,
        _root_.Matrix.neg_apply, _root_.Matrix.smul_apply, smul_eq_mul, _root_.Matrix.add_apply,
        _root_.Matrix.sub_apply, _root_.Matrix.mul_apply, _root_.Matrix.transpose_apply,
        _root_.Matrix.single_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
        _root_.Matrix.of_apply, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
        _root_.Matrix.cons_val_fin_one] <;> norm_num
  have hSX : steinSymmMap A X = 0 := by
    apply SymmFrobenius.toMatrix_injective; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A, X, toMatrix_steinSymmMap, map_neg, map_zero,
        SymmFrobenius.toMatrix_symmSingle_self, _root_.Matrix.neg_apply, _root_.Matrix.sub_apply,
        _root_.Matrix.mul_apply, _root_.Matrix.transpose_apply, _root_.Matrix.single_apply,
        Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, _root_.Matrix.of_apply,
        _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one, _root_.Matrix.cons_val_fin_one,
        _root_.Matrix.zero_apply] <;> norm_num
  have hX0 := htrm X (by rw [hSX, map_zero]; exact _root_.Matrix.PosSemidef.zero) ⟨Y, hSY⟩
  have hX00 := congrArg (fun M : SymmFrobenius (Fin 2) ↦ M.toMatrix 0 0) hX0
  simp [X, SymmFrobenius.toMatrix_symmSingle_self] at hX00

end StabilityAndRemark

/-! ### 4. Trivial range monotonicity (Theorem 3.17) -/

section TrivialRangeMonotonicityFintype

private lemma eq_zero_of_mem_range_of_ker_eq_zero_of_isGroupInvertible {ι : Type*} [Finite ι]
    {T : Module.End ℝ (SymmFrobenius ι)} (hG : IsGroupInvertible T)
    {X : SymmFrobenius ι} (hTX : T X = 0) (hX : X ∈ LinearMap.range T) : X = 0 := by
  cases nonempty_fintype ι
  have hcompl := Module.End.isGroupInvertible_iff_isCompl_range_ker.mp hG
  have hmem : X ∈ LinearMap.range T ⊓ LinearMap.ker T := ⟨hX, LinearMap.mem_ker.mpr hTX⟩
  rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem; exact hmem

/-- **Theorem 3.17(c)**: if `Aᵀ = -A`, then `lyapunovSymmMap A` is trivially range monotone on
`Matrix.SymmFrobenius ι`. -/
theorem isTriviallyRangeMonotoneOp_lyapunovSymmMap_of_transpose_eq_neg {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : Aᵀ = -A) :
    SymmFrobenius.IsTriviallyRangeMonotoneOp (lyapunovSymmMap A) := by
  classical
  rw [SymmFrobenius.isTriviallyRangeMonotoneOp_iff]; intro X hLX hX
  set Z : Matrix ι ι ℝ := (lyapunovSymmMap A X).toMatrix
  have htr : Z.trace = 0 := by
    change (A * X.toMatrix + X.toMatrix * Aᵀ).trace = 0
    rw [hA, _root_.Matrix.mul_neg, ← sub_eq_add_neg, _root_.Matrix.trace_sub,
      _root_.Matrix.trace_mul_comm A X.toMatrix, sub_self]
  exact eq_zero_of_mem_range_of_ker_eq_zero_of_isGroupInvertible
    (isGroupInvertible_lyapunovSymmMap_and_steinSymmMap_of_transpose_eq_neg hA).1
    (SymmFrobenius.toMatrix_injective (hLX.trace_eq_zero_iff.mp htr)) hX

end TrivialRangeMonotonicityFintype

section TrivialRangeMonotonicityDecidable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma stein_posSemidef_imp_zero_of_sq_eq_pm_one {A : Matrix ι ι ℝ}
    (hA : A ^ 2 = 1 ∨ A ^ 2 = -1) {Y : SymmFrobenius ι}
    (hS2 : ((steinSymmMap A ^ 2) Y).toMatrix.PosSemidef) : steinSymmMap A Y = 0 := by
  rw [steinSymmMap_sq_of_sq_eq_pm_one hA, LinearMap.smul_apply, map_smul] at hS2
  set Z : Matrix ι ι ℝ := (steinSymmMap A Y).toMatrix
  have hZ_psd : Z.PosSemidef := by
    have hhalf : ((1 / 2 : ℝ) • ((2 : ℝ) • Z)).PosSemidef := hS2.smul (by norm_num)
    simpa [smul_smul] using hhalf
  have hAT : (Aᵀ) ^ 2 = A ^ 2 := transpose_sq_eq_of_sq_eq_pm_one hA
  have hA2_conj : A ^ 2 * Y.toMatrix * (Aᵀ) ^ 2 = Y.toMatrix := by
    rw [hAT]; rcases hA with h1 | hm1 <;> simp [*]
  have hAZA_eq : A * Z * Aᵀ = -Z := by
    change A * (Y.toMatrix - A * Y.toMatrix * Aᵀ) * Aᵀ = -(Y.toMatrix - A * Y.toMatrix * Aᵀ)
    have hexp : A * (Y.toMatrix - A * Y.toMatrix * Aᵀ) * Aᵀ =
        A * Y.toMatrix * Aᵀ - A ^ 2 * Y.toMatrix * (Aᵀ) ^ 2 := by
      simp only [sq, _root_.Matrix.mul_sub, _root_.Matrix.sub_mul, _root_.Matrix.mul_assoc]
    rw [hexp, hA2_conj, neg_sub]
  have hnegZ_psd : (-Z).PosSemidef := by
    rw [← hAZA_eq, ← _root_.Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hZ_psd.mul_mul_conjTranspose_same A
  have htr : Z.trace = 0 := Finset.sum_eq_zero fun i _ ↦
    le_antisymm (neg_nonneg.mp hnegZ_psd.diag_nonneg) hZ_psd.diag_nonneg
  exact SymmFrobenius.toMatrix_injective (hZ_psd.trace_eq_zero_iff.mp htr)

/-- **Theorem 3.17(a) (Lyapunov operator)**: if `A ^ 2 = -1`, then `lyapunovSymmMap A` is
trivially range monotone on `Matrix.SymmFrobenius ι`. -/
theorem isTriviallyRangeMonotoneOp_lyapunovSymmMap_of_sq_eq_neg_one {A : Matrix ι ι ℝ}
    (hA : A ^ 2 = -1) : SymmFrobenius.IsTriviallyRangeMonotoneOp (lyapunovSymmMap A) := by
  rw [SymmFrobenius.isTriviallyRangeMonotoneOp_iff]
  intro X hLX ⟨Y, hYX⟩
  subst hYX
  have hL2 : ((lyapunovSymmMap A ^ 2) Y).toMatrix.PosSemidef := by
    simpa only [sq, mul_apply_eq_comp] using hLX
  rw [lyapunovSymmMap_sq_of_sq_eq_neg_one hA, map_smul] at hL2
  have hS_negY : (steinSymmMap A (-Y)).toMatrix.PosSemidef := by
    have hhalf : ((1 / 2 : ℝ) • ((-2 : ℝ) • (steinSymmMap A Y).toMatrix)).PosSemidef :=
      hL2.smul (by norm_num)
    have hneg : (-(steinSymmMap A Y).toMatrix).PosSemidef := by simpa [smul_smul] using hhalf
    rw [map_neg]; exact hneg
  have hS2_negY : ((steinSymmMap A ^ 2) (-Y)).toMatrix.PosSemidef := by
    rw [steinSymmMap_sq_of_sq_eq_neg_one hA, LinearMap.smul_apply, map_smul]
    exact hS_negY.smul (by norm_num)
  have hSY0 : steinSymmMap A Y = 0 := by
    have h := stein_posSemidef_imp_zero_of_sq_eq_pm_one (.inr hA) hS2_negY
    rwa [map_neg, neg_eq_zero] at h
  have hL3 : (lyapunovSymmMap A ^ 3) Y = 0 := by
    rw [pow_succ', mul_apply_eq_comp, lyapunovSymmMap_sq_of_sq_eq_neg_one hA, hSY0, smul_zero,
      map_zero]
  rw [lyapunovSymmMap_cube_of_sq_eq_neg_one hA, LinearMap.smul_apply, smul_eq_zero] at hL3
  exact hL3.resolve_left (by norm_num)

/-- **Theorem 3.17(a) (Stein operator)**: if `A ^ 2 = -1`, then `steinSymmMap A` is trivially
range monotone on `Matrix.SymmFrobenius ι`. -/
theorem isTriviallyRangeMonotoneOp_steinSymmMap_of_sq_eq_neg_one {A : Matrix ι ι ℝ}
    (hA : A ^ 2 = -1) : SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap A) := by
  rw [SymmFrobenius.isTriviallyRangeMonotoneOp_iff_sq]
  exact fun Y hS2 ↦ stein_posSemidef_imp_zero_of_sq_eq_pm_one (.inr hA) hS2

/-- **Theorem 3.17(a)**: if `A ^ 2 = -1`, then both `lyapunovSymmMap A` and `steinSymmMap A`
are trivially range monotone on `Matrix.SymmFrobenius ι`. -/
theorem isTriviallyRangeMonotoneOp_lyapunovSymmMap_and_steinSymmMap_of_sq_eq_neg_one
    {A : Matrix ι ι ℝ} (hA : A ^ 2 = -1) :
    SymmFrobenius.IsTriviallyRangeMonotoneOp (lyapunovSymmMap A) ∧
      SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap A) :=
  ⟨isTriviallyRangeMonotoneOp_lyapunovSymmMap_of_sq_eq_neg_one hA,
    isTriviallyRangeMonotoneOp_steinSymmMap_of_sq_eq_neg_one hA⟩

/-- **Theorem 3.17(b)**: if `A ^ 2 = 1`, then `steinSymmMap A` is trivially range monotone on
`Matrix.SymmFrobenius ι`. -/
theorem isTriviallyRangeMonotoneOp_steinSymmMap_of_sq_eq_one {A : Matrix ι ι ℝ}
    (hA : A ^ 2 = 1) : SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap A) := by
  rw [SymmFrobenius.isTriviallyRangeMonotoneOp_iff_sq]
  exact fun Y hS2 ↦ stein_posSemidef_imp_zero_of_sq_eq_pm_one (.inl hA) hS2

end TrivialRangeMonotonicityDecidable

/-! ### 5. Inverse and group-inverse corollaries (Corollary 3.18) -/

section Corollaries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `A ^ 2 = -1`, then `A` is invertible (`IsUnit A`) and `(A⁻¹) ^ 2 = -1`. -/
theorem isUnit_and_inv_sq_eq_neg_one_of_sq_eq_neg_one {A : Matrix ι ι ℝ} (hA : A ^ 2 = -1) :
    IsUnit A ∧ (A⁻¹) ^ 2 = -1 := by
  have hmul : A * (-A) = 1 := by rw [_root_.Matrix.mul_neg, ← sq, hA, neg_neg]
  have hmul' : (-A) * A = 1 := by rw [_root_.Matrix.neg_mul, ← sq, hA, neg_neg]
  refine ⟨⟨⟨A, -A, hmul, hmul'⟩, rfl⟩, ?_⟩
  rw [_root_.Matrix.inv_eq_right_inv hmul, sq, neg_mul_neg, ← sq, hA]

/-- **Corollary 3.18 (part 1)**: if `A ^ 2 = -1`, then `lyapunovSymmMap A⁻¹` and
`steinSymmMap A⁻¹` are trivially range monotone on `Matrix.SymmFrobenius ι`. -/
theorem isTriviallyRangeMonotoneOp_lyapunovSymmMap_and_steinSymmMap_inv_of_sq_eq_neg_one
    {A : Matrix ι ι ℝ} (hA : A ^ 2 = -1) :
    SymmFrobenius.IsTriviallyRangeMonotoneOp (lyapunovSymmMap A⁻¹) ∧
      SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap A⁻¹) :=
  isTriviallyRangeMonotoneOp_lyapunovSymmMap_and_steinSymmMap_of_sq_eq_neg_one
    (isUnit_and_inv_sq_eq_neg_one_of_sq_eq_neg_one hA).2

/-- If `A ^ 2 = 1`, then `A` is invertible (`IsUnit A`) and `(A⁻¹) ^ 2 = 1`. -/
theorem isUnit_and_inv_sq_eq_one_of_sq_eq_one {A : Matrix ι ι ℝ} (hA : A ^ 2 = 1) :
    IsUnit A ∧ (A⁻¹) ^ 2 = 1 := by
  have hmul : A * A = 1 := by rwa [← sq]
  refine ⟨⟨⟨A, A, hmul, hmul⟩, rfl⟩, ?_⟩
  rw [_root_.Matrix.inv_eq_right_inv hmul, hA]

/-- **Corollary 3.18 (part 2)**: if `A ^ 2 = 1`, then `steinSymmMap A⁻¹` is trivially range
monotone on `Matrix.SymmFrobenius ι`. -/
theorem isTriviallyRangeMonotoneOp_steinSymmMap_inv_of_sq_eq_one {A : Matrix ι ι ℝ}
    (hA : A ^ 2 = 1) : SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap A⁻¹) :=
  isTriviallyRangeMonotoneOp_steinSymmMap_of_sq_eq_one
    (isUnit_and_inv_sq_eq_one_of_sq_eq_one hA).2

/-- If `Aᵀ = -A`, then `A` is group invertible and `drazinInverse A` is also skew-symmetric
(`(drazinInverse A)ᵀ = -drazinInverse A`). -/
theorem isGroupInvertible_and_transpose_drazinInverse_eq_neg_of_transpose_eq_neg
    {A : Matrix ι ι ℝ} (hA : Aᵀ = -A) :
    _root_.IsGroupInvertible A ∧ (_root_.drazinInverse A)ᵀ = -_root_.drazinInverse A := by
  have hG : _root_.IsGroupInvertible A := by
    rw [isGroupInvertible_iff_ker_sq_eq]
    refine le_antisymm (fun v hv ↦ LinearMap.mem_ker.mpr ?_) fun v hv ↦ ?_
    · have h2 : A *ᵥ (A *ᵥ v) = 0 := by
        have hv' := LinearMap.mem_ker.mp hv
        rwa [sq, _root_.Matrix.mulVecLin_apply, ← _root_.Matrix.mulVec_mulVec] at hv'
      have h0 : v ⬝ᵥ (A *ᵥ (A *ᵥ v)) = 0 := by rw [h2, dotProduct_zero]
      rw [_root_.Matrix.dotProduct_mulVec, ← _root_.Matrix.mulVec_transpose, hA,
        _root_.Matrix.neg_mulVec, neg_dotProduct, neg_eq_zero] at h0
      exact dotProduct_self_eq_zero.mp h0
    · have h1 : A *ᵥ v = 0 := LinearMap.mem_ker.mp hv
      rw [LinearMap.mem_ker, sq, _root_.Matrix.mulVecLin_apply, ← _root_.Matrix.mulVec_mulVec,
        h1, _root_.Matrix.mulVec_zero]
  have hneg : _root_.drazinInverse (-A) = -_root_.drazinInverse A := by
    obtain ⟨hcomm, hrefl, houter⟩ := hG.isDrazinInverseOf_drazinInverse
    rw [pow_one] at houter
    refine (_root_.Matrix.eq_drazinInverse_of_group_inverse ?_ ?_ ?_).symm
    · simp only [_root_.Matrix.mul_neg, _root_.Matrix.neg_mul, neg_neg, houter]
    · simp only [_root_.Matrix.mul_neg, _root_.Matrix.neg_mul, neg_neg, hrefl]
    · simp only [_root_.Matrix.mul_neg, _root_.Matrix.neg_mul, hcomm.eq]
  refine ⟨hG, ?_⟩
  rw [← _root_.Matrix.drazinInverse_transpose, hA, hneg]

/-- **Corollary 3.18 (part 3)**: if `Aᵀ = -A`, then `lyapunovSymmMap (drazinInverse A)` is
trivially range monotone on `Matrix.SymmFrobenius ι`. -/
theorem isTriviallyRangeMonotoneOp_lyapunovSymmMap_drazinInverse_of_transpose_eq_neg
    {A : Matrix ι ι ℝ} (hA : Aᵀ = -A) :
    SymmFrobenius.IsTriviallyRangeMonotoneOp (lyapunovSymmMap (_root_.drazinInverse A)) :=
  isTriviallyRangeMonotoneOp_lyapunovSymmMap_of_transpose_eq_neg
    (isGroupInvertible_and_transpose_drazinInverse_eq_neg_of_transpose_eq_neg hA).2

end Corollaries

/-! ### 6. Illustrative `2 × 2` examples (Examples 3.19, 3.20, and 3.21) -/

section Examples

/-- The standard `2 × 2` skew-symmetric orthogonal matrix `!![0, 1; -1, 0]` (`A ^ 2 = -1`). -/
def symplecticFinTwo : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- The `2 × 2` coordinate-swap permutation matrix `!![0, 1; 1, 0]` (`A ^ 2 = 1`). -/
def swapFinTwo : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private lemma posSemidef_fin_two_diag_and_offDiag {p q : ℝ}
    (h : (!![p, q; q, -p] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef) : p = 0 ∧ q = 0 := by
  have h00 : 0 ≤ p := by
    simpa [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      h.dotProduct_mulVec_nonneg ![1, 0]
  have h11 : 0 ≤ -p := by
    simpa [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      h.dotProduct_mulVec_nonneg ![0, 1]
  have hpos : 0 ≤ p + q + (q + -p) := by
    simpa [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      h.dotProduct_mulVec_nonneg ![1, 1]
  have hneg : 0 ≤ p + -q + (-p + -q) := by
    simpa [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      h.dotProduct_mulVec_nonneg ![1, -1]
  exact ⟨by linarith, by linarith⟩

private lemma symmFrobenius_fin_two_eq_zero {X : SymmFrobenius (Fin 2)}
    (h00 : X.toMatrix 0 0 = 0) (h01 : X.toMatrix 0 1 = 0) (h11 : X.toMatrix 1 1 = 0) : X = 0 := by
  apply SymmFrobenius.toMatrix_injective; ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h11, X.toMatrix_apply_comm 1 0]

/-- Explicit matrix formula for `steinSymmMap symplecticFinTwo X` in Example 3.19:
for `X = !![a, b; b, c]`, `S_A(X) = !![a - c, 2 * b; 2 * b, c - a]`. -/
theorem toMatrix_steinSymmMap_symplecticFinTwo (X : SymmFrobenius (Fin 2)) :
    (steinSymmMap symplecticFinTwo X).toMatrix =
      !![X.toMatrix 0 0 - X.toMatrix 1 1, 2 * X.toMatrix 0 1;
         2 * X.toMatrix 0 1, X.toMatrix 1 1 - X.toMatrix 0 0] := by
  have h10 : X.toMatrix 1 0 = X.toMatrix 0 1 := X.toMatrix_apply_comm 1 0
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [symplecticFinTwo, toMatrix_steinSymmMap, _root_.Matrix.sub_apply,
      _root_.Matrix.mul_apply, _root_.Matrix.transpose_apply, Fin.sum_univ_two, Fin.zero_eta,
      Fin.mk_one, _root_.Matrix.of_apply, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
      _root_.Matrix.cons_val_fin_one, h10] <;> ring

/-- **Example 3.19 (`\label{illus_st(a)}`)**: direct verification that
`steinSymmMap symplecticFinTwo` is trivially range monotone on `Matrix.SymmFrobenius (Fin 2)`. -/
theorem isTriviallyRangeMonotoneOp_steinSymmMap_symplecticFinTwo :
    SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap symplecticFinTwo) := by
  rw [SymmFrobenius.isTriviallyRangeMonotoneOp_iff]; intro X hSX ⟨Y, hSY⟩
  have hSX' : (!![X.toMatrix 0 0 - X.toMatrix 1 1, 2 * X.toMatrix 0 1;
      2 * X.toMatrix 0 1, -(X.toMatrix 0 0 - X.toMatrix 1 1)] :
      Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    convert hSX using 1; rw [toMatrix_steinSymmMap_symplecticFinTwo]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  obtain ⟨hac, hb⟩ := posSemidef_fin_two_diag_and_offDiag hSX'
  have hY00 := congrArg (fun Z : SymmFrobenius (Fin 2) ↦ Z.toMatrix 0 0) hSY
  have hY11 := congrArg (fun Z : SymmFrobenius (Fin 2) ↦ Z.toMatrix 1 1) hSY
  rw [toMatrix_steinSymmMap_symplecticFinTwo] at hY00 hY11
  simp only [_root_.Matrix.of_apply, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
    _root_.Matrix.cons_val_fin_one] at hY00 hY11
  exact symmFrobenius_fin_two_eq_zero (by linarith) (by linarith) (by linarith)

/-- Explicit matrix formula for `steinSymmMap swapFinTwo X` in Example 3.20:
for `X = !![a, b; b, c]`, `S_A(X) = !![a - c, 0; 0, c - a]`. -/
theorem toMatrix_steinSymmMap_swapFinTwo (X : SymmFrobenius (Fin 2)) :
    (steinSymmMap swapFinTwo X).toMatrix =
      !![X.toMatrix 0 0 - X.toMatrix 1 1, 0; 0, X.toMatrix 1 1 - X.toMatrix 0 0] := by
  have h10 : X.toMatrix 1 0 = X.toMatrix 0 1 := X.toMatrix_apply_comm 1 0
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [swapFinTwo, toMatrix_steinSymmMap, _root_.Matrix.sub_apply,
      _root_.Matrix.mul_apply, _root_.Matrix.transpose_apply, Fin.sum_univ_two, Fin.zero_eta,
      Fin.mk_one, _root_.Matrix.of_apply, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
      _root_.Matrix.cons_val_fin_one, h10] <;> ring

/-- **Example 3.20 (`\label{illus_st(b)}`)**: direct verification that
`steinSymmMap swapFinTwo` is trivially range monotone on `Matrix.SymmFrobenius (Fin 2)`. -/
theorem isTriviallyRangeMonotoneOp_steinSymmMap_swapFinTwo :
    SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap swapFinTwo) := by
  rw [SymmFrobenius.isTriviallyRangeMonotoneOp_iff]; intro X hSX ⟨Y, hSY⟩
  have hSX' : (!![X.toMatrix 0 0 - X.toMatrix 1 1, 0;
      0, -(X.toMatrix 0 0 - X.toMatrix 1 1)] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    convert hSX using 1; rw [toMatrix_steinSymmMap_swapFinTwo]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  obtain ⟨hac, _⟩ := posSemidef_fin_two_diag_and_offDiag hSX'
  have hY00 := congrArg (fun Z : SymmFrobenius (Fin 2) ↦ Z.toMatrix 0 0) hSY
  have hY01 := congrArg (fun Z : SymmFrobenius (Fin 2) ↦ Z.toMatrix 0 1) hSY
  have hY11 := congrArg (fun Z : SymmFrobenius (Fin 2) ↦ Z.toMatrix 1 1) hSY
  rw [toMatrix_steinSymmMap_swapFinTwo] at hY00 hY01 hY11
  simp only [_root_.Matrix.of_apply, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
    _root_.Matrix.cons_val_fin_one] at hY00 hY01 hY11
  exact symmFrobenius_fin_two_eq_zero (by linarith) hY01.symm (by linarith)

/-- Explicit matrix formula for `lyapunovSymmMap symplecticFinTwo X` in Example 3.21:
for `X = !![a, b; b, c]`, `L_A(X) = !![2 * b, c - a; c - a, -2 * b]`. -/
theorem toMatrix_lyapunovSymmMap_symplecticFinTwo (X : SymmFrobenius (Fin 2)) :
    (lyapunovSymmMap symplecticFinTwo X).toMatrix =
      !![2 * X.toMatrix 0 1, X.toMatrix 1 1 - X.toMatrix 0 0;
         X.toMatrix 1 1 - X.toMatrix 0 0, -2 * X.toMatrix 0 1] := by
  have h10 : X.toMatrix 1 0 = X.toMatrix 0 1 := X.toMatrix_apply_comm 1 0
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [symplecticFinTwo, toMatrix_lyapunovSymmMap, _root_.Matrix.add_apply,
      _root_.Matrix.mul_apply, _root_.Matrix.transpose_apply, Fin.sum_univ_two, Fin.zero_eta,
      Fin.mk_one, _root_.Matrix.of_apply, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
      _root_.Matrix.cons_val_fin_one, h10] <;> ring

/-- **Example 3.21 (`\label{illus_lyst}`)**: direct verification that
`lyapunovSymmMap symplecticFinTwo` is trivially range monotone on `Matrix.SymmFrobenius (Fin 2)`. -/
theorem isTriviallyRangeMonotoneOp_lyapunovSymmMap_symplecticFinTwo :
    SymmFrobenius.IsTriviallyRangeMonotoneOp (lyapunovSymmMap symplecticFinTwo) := by
  rw [SymmFrobenius.isTriviallyRangeMonotoneOp_iff]; intro X hLX ⟨Y, hLY⟩
  have hLX' : (!![2 * X.toMatrix 0 1, X.toMatrix 1 1 - X.toMatrix 0 0;
      X.toMatrix 1 1 - X.toMatrix 0 0, -(2 * X.toMatrix 0 1)] :
      Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    convert hLX using 1; rw [toMatrix_lyapunovSymmMap_symplecticFinTwo]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  obtain ⟨hb, hac⟩ := posSemidef_fin_two_diag_and_offDiag hLX'
  have hY00 := congrArg (fun Z : SymmFrobenius (Fin 2) ↦ Z.toMatrix 0 0) hLY
  have hY11 := congrArg (fun Z : SymmFrobenius (Fin 2) ↦ Z.toMatrix 1 1) hLY
  rw [toMatrix_lyapunovSymmMap_symplecticFinTwo] at hY00 hY11
  simp only [_root_.Matrix.of_apply, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
    _root_.Matrix.cons_val_fin_one] at hY00 hY11
  exact symmFrobenius_fin_two_eq_zero (by linarith) (by linarith) (by linarith)

end Examples

end Matrix

end Papers.arxiv_2305_04932
