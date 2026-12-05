module

public import PaperLib.LinearAlgebra.Endomorphism.AscentDescent
public import PaperLib.Optimization.Conic.SemidefiniteCone

/-!
# Symmetric Operator Range Monotonicity, Standard Basis, Algebraic Actions, and Group Inverses

This module formalizes the operator-theoretic and symmetric-matrix foundations from Section 3 of
A. M. Encinas, Samir Mondal, and K. C. Sivakumar, "On an Analogue of a Property of Singular
$M$-matrices, for the Lyapunov and the Stein Operators" (`arXiv:2305.04932v1`) in Lean with
standard axioms:

1. **Range monotonicity and trivial range monotonicity on `Matrix.SymmFrobenius`**:
   `Matrix.SymmFrobenius.IsRangeMonotoneOp` and `Matrix.SymmFrobenius.IsTriviallyRangeMonotoneOp`
   with `ProperCone.psdCone` equivalences, squared-operator characterizations (`T ^ 2`), implied
   group invertibility via salience of `ProperCone.psdCone`, and range monotonicity of idempotent
   operators (since any idempotent endomorphism acts as the identity on its range).
2. **Standard upper-triangular basis of `Matrix.SymmFrobenius` and matrix action formulas**:
   explicit entry and outer-product formulas for `A * (symmSingle i j).toMatrix` and
   `A * (symmSingle i j).toMatrix * Aᵀ` (both diagonal `i = j` and off-diagonal `i ≠ j`), together
   with the coordinate equivalence `Matrix.SymmFrobenius.upperTriangularEquivFun` and standard
   basis `Matrix.SymmFrobenius.upperTriangularBasis` indexed by `{p : ι × ι // p.1 ≤ p.2}`.
3. **Symmetric-action algebraic characterizations**:
   matrix characterizations of `∀ X ∈ S^n, A X + X Aᵀ = 0` (`A = 0`),
   `∀ X ∈ S^n, A X + X Aᵀ = X` (`A = (1 / 2) • 1`), the squared Lyapunov identity
   `∀ X ∈ S^n, A^2 X + 2 A X Aᵀ + X (Aᵀ)^2 = A X + X Aᵀ` (establishing necessity of diagonal form
   with spectrum in `{0, 1 / 2}`, the sharp equivalence `A = 0 ∨ A = (1 / 2) • 1`, a `Fin 2`
   counterexample to sufficiency of mixed `{0, 1 / 2}` diagonal entries, the nonsingular corollary
   `A = (1 / 2) • 1`, and direct positive-semidefinite range monotonicity for all diagonal matrices
   with entries in `{0, 1 / 2}`), `∀ X ∈ S^n, A X Aᵀ = 0` (`A = 0`),
   `∀ X ∈ S^n, A X Aᵀ = X` (`A = 1 ∨ A = -1`), and
   `∀ X ∈ S^n, A X Aᵀ = A^2 X (Aᵀ)^2` (`A^2 = A ∨ A^2 = -A`, with nonsingular specialization
   `A = 1 ∨ A = -1`).
4. **Operator group inverses, normal operators, and generalized $k$-potent operators**:
   three-equation characterization and uniqueness of operator group inverses, Robert's four-way
   equivalence (`IsGroupInvertible T`, `IsCompl (range T) (ker T)`, `range (T^2) = range T`,
   `ker (T^2) = ker T`), group invertibility of normal, self-adjoint, and skew-adjoint operators on
   finite-dimensional inner product spaces, and `Module.End.IsGeneralizedPotent` together with its
   repaired group-invertibility criterion (`α ≠ 0 ∨ T = 0`), explicit group inverse formula when
   `α ≠ 0`, idempotent self-group-invertibility, and an explicit `Fin 2` counterexample on
   `Matrix.SymmFrobenius (Fin 2)` when `α = 0`.

## Main declarations

* `Module.End.apply_eq_self_of_mem_range_of_isIdempotentElem`,
  `Module.End.apply_eq_self_of_mem_range_of_sq_eq_self`,
  `Module.End.forall_mem_of_map_mem_of_mem_range_of_isIdempotentElem`,
  `Module.End.forall_mem_of_map_mem_of_mem_range_of_sq_eq_self`.
* `Matrix.SymmFrobenius.IsRangeMonotoneOp`, `Matrix.SymmFrobenius.isRangeMonotoneOp_def`,
  `Matrix.SymmFrobenius.isRangeMonotoneOp_iff`,
  `Matrix.SymmFrobenius.isRangeMonotoneOp_iff_psdCone`,
  `Matrix.SymmFrobenius.IsTriviallyRangeMonotoneOp`,
  `Matrix.SymmFrobenius.isTriviallyRangeMonotoneOp_def`,
  `Matrix.SymmFrobenius.isTriviallyRangeMonotoneOp_iff`,
  `Matrix.SymmFrobenius.isTriviallyRangeMonotoneOp_iff_psdCone`,
  `Matrix.SymmFrobenius.IsTriviallyRangeMonotoneOp.isRangeMonotoneOp`,
  `Matrix.SymmFrobenius.isRangeMonotoneOp_iff_sq`,
  `Matrix.SymmFrobenius.isTriviallyRangeMonotoneOp_iff_sq`,
  `IsIdempotentElem.isRangeMonotoneOp`, `Matrix.SymmFrobenius.isRangeMonotoneOp_of_sq_eq_self`,
  `Matrix.SymmFrobenius.IsRangeMonotoneOp.isGroupInvertible`,
  `Matrix.SymmFrobenius.IsTriviallyRangeMonotoneOp.isGroupInvertible`.
* `Matrix.SymmFrobenius.mul_toMatrix_symmSingle_self_apply`,
  `Matrix.SymmFrobenius.toMatrix_symmSingle_self_mul_transpose_apply`,
  `Matrix.SymmFrobenius.mul_toMatrix_symmSingle_apply_of_ne`,
  `Matrix.SymmFrobenius.mul_toMatrix_symmSingle_self_mul_transpose`,
  `Matrix.SymmFrobenius.mul_toMatrix_symmSingle_self_mul_transpose_apply`,
  `Matrix.SymmFrobenius.mul_toMatrix_symmSingle_mul_transpose_of_ne`,
  `Matrix.SymmFrobenius.mul_toMatrix_symmSingle_mul_transpose_apply_of_ne`,
  `Matrix.SymmFrobenius.upperTriangularEquivFun`, `Matrix.SymmFrobenius.upperTriangularBasis`,
  `Matrix.SymmFrobenius.sum_upperTriangularBasis`.
* `Matrix.forall_symmFrobenius_mul_add_transpose_eq_zero_iff`,
  `Matrix.forall_symmFrobenius_mul_add_transpose_eq_self_iff`,
  `Matrix.isDiag_zero_or_half_iff_diagonal_and_spectrum_complex`,
  `Matrix.isDiag_zero_or_half_iff_diagonal_and_spectrum_real`,
  `Matrix.isDiag_and_diag_zero_or_half_of_lyapunov_sq_eq`,
  `Matrix.exists_diagonal_and_spectrum_of_lyapunov_sq_eq`,
  `Matrix.forall_symmFrobenius_lyapunov_sq_eq_iff`,
  `Matrix.eq_half_smul_one_of_isUnit_of_lyapunov_sq_eq`,
  `Matrix.exists_diagonal_spectrum_not_lyapunov_sq_eq_fin_two`,
  `Matrix.posSemidef_lyapunov_of_sq_of_isDiag_zero_or_half`,
  `Matrix.forall_symmFrobenius_conj_eq_zero_iff`,
  `Matrix.forall_symmFrobenius_conj_eq_self_iff`,
  `Matrix.forall_symmFrobenius_conj_sq_eq_iff`,
  `Matrix.eq_one_or_neg_one_of_isUnit_of_sq_eq_self_or_neg`,
  `Matrix.eq_one_or_neg_one_of_isUnit_of_conj_sq_eq`.
* `Module.End.isDrazinInverseOf_one_iff_mul_and_comm`,
  `Module.End.isGroupInvertible_iff_exists_mul_and_comm`,
  `Module.End.eq_drazinInverse_of_group_inverse`, `Module.End.isGroupInvertible_tfae`,
  `Module.End.isGroupInvertible_iff_isCompl_range_ker`,
  `Module.End.isGroupInvertible_iff_range_sq_eq`, `Module.End.isGroupInvertible_iff_ker_sq_eq`,
  `LinearMap.ker_adjoint_eq_ker_of_isStarNormal`,
  `LinearMap.range_adjoint_eq_range_of_isStarNormal`,
  `LinearMap.isCompl_range_ker_of_isStarNormal`, `LinearMap.isCompl_ker_range_of_isStarNormal`,
  `LinearMap.isGroupInvertible_of_isStarNormal`, `LinearMap.isStarNormal_of_adjoint_eq_self`,
  `LinearMap.isGroupInvertible_of_adjoint_eq_self`,
  `LinearMap.isStarNormal_of_adjoint_eq_neg_self`,
  `LinearMap.isGroupInvertible_of_adjoint_eq_neg_self`, `Module.End.IsGeneralizedPotent`,
  `Module.End.isGeneralizedPotent_def`, `Module.End.isGeneralizedPotent_iff`,
  `Module.End.isDrazinInverseOf_one_of_pow_eq_smul_of_ne_zero`,
  `Module.End.isGroupInvertible_of_pow_eq_smul_of_ne_zero`,
  `Module.End.drazinInverse_of_pow_eq_smul_of_ne_zero`,
  `Module.End.isGroupInvertible_iff_of_pow_eq_smul`,
  `Module.End.isGroupInvertible_and_drazinInverse_eq_self_of_isIdempotentElem`,
  `Module.End.isGroupInvertible_and_drazinInverse_eq_self_of_sq_eq_self`,
  `Matrix.SymmFrobenius.exists_isGeneralizedPotent_not_isGroupInvertible_fin_two`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (lines 407–592 and 629–656) of
`arXiv:2305.04932v1`:
* Operator range monotonicity and trivial range monotonicity definitions and squared-operator
  equivalences (lines 408–410): `Matrix.SymmFrobenius.IsRangeMonotoneOp`,
  `Matrix.SymmFrobenius.IsTriviallyRangeMonotoneOp`,
  `Matrix.SymmFrobenius.isRangeMonotoneOp_iff_sq`,
  `Matrix.SymmFrobenius.isTriviallyRangeMonotoneOp_iff_sq`.
* Lemma 3.3 (`\label{idemrangemonotone}`, lines 460–464):
  `Module.End.apply_eq_self_of_mem_range_of_isIdempotentElem`,
  `Module.End.forall_mem_of_map_mem_of_mem_range_of_isIdempotentElem`,
  `IsIdempotentElem.isRangeMonotoneOp`, `Matrix.SymmFrobenius.isRangeMonotoneOp_of_sq_eq_self`.
* Standard symmetric basis $\{E_{ij}\}_{1 \le i \le j \le n}$ and multiplication formulas
  (line 468): `Matrix.SymmFrobenius.mul_toMatrix_symmSingle_self_apply`,
  `Matrix.SymmFrobenius.mul_toMatrix_symmSingle_apply_of_ne`,
  `Matrix.SymmFrobenius.mul_toMatrix_symmSingle_self_mul_transpose`,
  `Matrix.SymmFrobenius.mul_toMatrix_symmSingle_mul_transpose_of_ne`,
  `Matrix.SymmFrobenius.upperTriangularBasis`, `Matrix.SymmFrobenius.sum_upperTriangularBasis`.
* Algebraic characterizations underlying Lemma 3.4(b), Theorem 3.6 (`\label{Ly:ch}`), Lemma 3.7(c)
  (`\label{Ly:properties}`), Theorem 3.9 (`\label{St:ch}`), and Theorem 3.10(a)
  (`\label{idem_result}`) (lines 475–591):
  `Matrix.forall_symmFrobenius_mul_add_transpose_eq_zero_iff`,
  `Matrix.forall_symmFrobenius_mul_add_transpose_eq_self_iff`,
  `Matrix.isDiag_zero_or_half_iff_diagonal_and_spectrum_complex`,
  `Matrix.isDiag_zero_or_half_iff_diagonal_and_spectrum_real`,
  `Matrix.isDiag_and_diag_zero_or_half_of_lyapunov_sq_eq`,
  `Matrix.exists_diagonal_and_spectrum_of_lyapunov_sq_eq`,
  `Matrix.forall_symmFrobenius_lyapunov_sq_eq_iff`,
  `Matrix.eq_half_smul_one_of_isUnit_of_lyapunov_sq_eq`,
  `Matrix.exists_diagonal_spectrum_not_lyapunov_sq_eq_fin_two`,
  `Matrix.posSemidef_lyapunov_of_sq_of_isDiag_zero_or_half`,
  `Matrix.forall_symmFrobenius_conj_eq_zero_iff`,
  `Matrix.forall_symmFrobenius_conj_eq_self_iff`,
  `Matrix.forall_symmFrobenius_conj_sq_eq_iff`,
  `Matrix.eq_one_or_neg_one_of_isUnit_of_sq_eq_self_or_neg`,
  `Matrix.eq_one_or_neg_one_of_isUnit_of_conj_sq_eq`.
* Operator group inverse preliminaries and Theorem 3.11 (`\label{rob}`, lines 629–638):
  `Module.End.isGroupInvertible_iff_exists_mul_and_comm`,
  `Module.End.eq_drazinInverse_of_group_inverse`, `Module.End.isGroupInvertible_tfae`,
  `Module.End.isGroupInvertible_iff_isCompl_range_ker`,
  `Module.End.isGroupInvertible_iff_range_sq_eq`, `Module.End.isGroupInvertible_iff_ker_sq_eq`.
* Normal operator remark and Corollary 3.12 (lines 640–644):
  `LinearMap.ker_adjoint_eq_ker_of_isStarNormal`,
  `LinearMap.range_adjoint_eq_range_of_isStarNormal`,
  `LinearMap.isCompl_range_ker_of_isStarNormal`, `LinearMap.isGroupInvertible_of_isStarNormal`,
  `LinearMap.isGroupInvertible_of_adjoint_eq_self`,
  `LinearMap.isGroupInvertible_of_adjoint_eq_neg_self`.
* Definition 3.13 and Proposition 3.14 (`\label{idemtripo}`, lines 647–656):
  `Module.End.IsGeneralizedPotent`, `Module.End.isGroupInvertible_of_pow_eq_smul_of_ne_zero`,
  `Module.End.isGroupInvertible_iff_of_pow_eq_smul`,
  `Module.End.isGroupInvertible_and_drazinInverse_eq_self_of_sq_eq_self`,
  `Matrix.SymmFrobenius.exists_isGeneralizedPotent_not_isGroupInvertible_fin_two`.
-/

@[expose] public section

namespace Papers.arxiv_2305_04932

open _root_.Matrix
open scoped Matrix

/-! ### 1. Idempotent endomorphisms on their range and range monotonicity on `SymmFrobenius` -/

namespace Module.End

section Semiring

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- Every idempotent module endomorphism `T` acts as the identity on `LinearMap.range T`. -/
theorem apply_eq_self_of_mem_range_of_isIdempotentElem {T : Module.End R V}
    (hT : IsIdempotentElem T) {x : V} (hx : x ∈ LinearMap.range T) :
    T x = x := by
  rcases hx with ⟨y, rfl⟩
  exact LinearMap.congr_fun hT.eq y

/-- Every endomorphism `T` satisfying `T ^ 2 = T` acts as the identity on `LinearMap.range T`. -/
theorem apply_eq_self_of_mem_range_of_sq_eq_self {T : Module.End R V} (hT : T ^ 2 = T) {x : V}
    (hx : x ∈ LinearMap.range T) :
    T x = x :=
  apply_eq_self_of_mem_range_of_isIdempotentElem (by rwa [IsIdempotentElem, ← sq]) hx

/-- Subset range-monotonicity for idempotent endomorphisms: if `IsIdempotentElem T`, then for any
subset `C : Set V`, `T x ∈ C` and `x ∈ LinearMap.range T` imply `x ∈ C`. -/
theorem forall_mem_of_map_mem_of_mem_range_of_isIdempotentElem {T : Module.End R V}
    (hT : IsIdempotentElem T) (C : Set V) :
    ∀ x : V, T x ∈ C → x ∈ LinearMap.range T → x ∈ C := fun _ hTx hx ↦ by
  rwa [← apply_eq_self_of_mem_range_of_isIdempotentElem hT hx]

/-- Subset range-monotonicity for endomorphisms satisfying `T ^ 2 = T`: for any `C : Set V`,
`T x ∈ C` and `x ∈ LinearMap.range T` imply `x ∈ C`. -/
theorem forall_mem_of_map_mem_of_mem_range_of_sq_eq_self {T : Module.End R V} (hT : T ^ 2 = T)
    (C : Set V) :
    ∀ x : V, T x ∈ C → x ∈ LinearMap.range T → x ∈ C :=
  forall_mem_of_map_mem_of_mem_range_of_isIdempotentElem (by rwa [IsIdempotentElem, ← sq]) C

end Semiring

end Module.End

namespace Matrix.SymmFrobenius

open _root_.Matrix.SymmFrobenius

section RangeMonotoneDef

variable {ι : Type*}

/-- A linear operator `T` on `Matrix.SymmFrobenius ι` is **range monotone** if every
`X ∈ LinearMap.range T` with `(T X).toMatrix.PosSemidef` satisfies `X.toMatrix.PosSemidef`. -/
def IsRangeMonotoneOp (T : Module.End ℝ (SymmFrobenius ι)) : Prop :=
  ∀ X : SymmFrobenius ι, (T X).toMatrix.PosSemidef → X ∈ LinearMap.range T → X.toMatrix.PosSemidef

/-- Definitional expansion of `Matrix.SymmFrobenius.IsRangeMonotoneOp`. -/
theorem isRangeMonotoneOp_def (T : Module.End ℝ (SymmFrobenius ι)) :
    IsRangeMonotoneOp T ↔
      ∀ X : SymmFrobenius ι,
        (T X).toMatrix.PosSemidef → X ∈ LinearMap.range T → X.toMatrix.PosSemidef :=
  Iff.rfl

@[simp, grind =] theorem isRangeMonotoneOp_iff {T : Module.End ℝ (SymmFrobenius ι)} :
    IsRangeMonotoneOp T ↔
      ∀ X : SymmFrobenius ι,
        (T X).toMatrix.PosSemidef → X ∈ LinearMap.range T → X.toMatrix.PosSemidef :=
  Iff.rfl

/-- A linear operator `T` on `Matrix.SymmFrobenius ι` is **trivially range monotone** if `X = 0` is
the only element of `LinearMap.range T` with `(T X).toMatrix.PosSemidef`. -/
def IsTriviallyRangeMonotoneOp (T : Module.End ℝ (SymmFrobenius ι)) : Prop :=
  ∀ X : SymmFrobenius ι, (T X).toMatrix.PosSemidef → X ∈ LinearMap.range T → X = 0

/-- Definitional expansion of `Matrix.SymmFrobenius.IsTriviallyRangeMonotoneOp`. -/
theorem isTriviallyRangeMonotoneOp_def (T : Module.End ℝ (SymmFrobenius ι)) :
    IsTriviallyRangeMonotoneOp T ↔
      ∀ X : SymmFrobenius ι, (T X).toMatrix.PosSemidef → X ∈ LinearMap.range T → X = 0 :=
  Iff.rfl

@[simp, grind =] theorem isTriviallyRangeMonotoneOp_iff {T : Module.End ℝ (SymmFrobenius ι)} :
    IsTriviallyRangeMonotoneOp T ↔
      ∀ X : SymmFrobenius ι, (T X).toMatrix.PosSemidef → X ∈ LinearMap.range T → X = 0 :=
  Iff.rfl

/-- Every trivially range monotone operator on `Matrix.SymmFrobenius ι` is range monotone. -/
theorem IsTriviallyRangeMonotoneOp.isRangeMonotoneOp {T : Module.End ℝ (SymmFrobenius ι)}
    (hT : IsTriviallyRangeMonotoneOp T) :
    IsRangeMonotoneOp T := fun X hTX hX ↦ by
  rw [hT X hTX hX, map_zero]
  exact Matrix.PosSemidef.zero

/-- Squared-operator characterization of range monotonicity: `IsRangeMonotoneOp T` holds if and
only if `((T ^ 2) X).toMatrix.PosSemidef → (T X).toMatrix.PosSemidef` for all `X`. -/
theorem isRangeMonotoneOp_iff_sq {T : Module.End ℝ (SymmFrobenius ι)} :
    IsRangeMonotoneOp T ↔
      ∀ X : SymmFrobenius ι, ((T ^ 2) X).toMatrix.PosSemidef → (T X).toMatrix.PosSemidef := by
  rw [isRangeMonotoneOp_iff]
  constructor
  · intro h X hsq
    exact h (T X) (by simpa only [sq, _root_.mul_apply_eq_comp] using hsq) ⟨X, rfl⟩
  · rintro h _ hTX ⟨Y, rfl⟩
    exact h Y (by simpa only [sq, _root_.mul_apply_eq_comp] using hTX)

/-- Squared-operator characterization of trivial range monotonicity:
`IsTriviallyRangeMonotoneOp T` holds if and only if `((T ^ 2) X).toMatrix.PosSemidef → T X = 0` for
all `X`. -/
theorem isTriviallyRangeMonotoneOp_iff_sq {T : Module.End ℝ (SymmFrobenius ι)} :
    IsTriviallyRangeMonotoneOp T ↔
      ∀ X : SymmFrobenius ι, ((T ^ 2) X).toMatrix.PosSemidef → T X = 0 := by
  rw [isTriviallyRangeMonotoneOp_iff]
  constructor
  · intro h X hsq
    exact h (T X) (by simpa only [sq, _root_.mul_apply_eq_comp] using hsq) ⟨X, rfl⟩
  · rintro h _ hTX ⟨Y, rfl⟩
    exact h Y (by simpa only [sq, _root_.mul_apply_eq_comp] using hTX)

/-- Every idempotent linear operator (`IsIdempotentElem T`) on `Matrix.SymmFrobenius ι` is range
monotone. -/
theorem isRangeMonotoneOp_of_isIdempotentElem {T : Module.End ℝ (SymmFrobenius ι)}
    (hT : IsIdempotentElem T) :
    IsRangeMonotoneOp T :=
  Module.End.forall_mem_of_map_mem_of_mem_range_of_isIdempotentElem hT
    {X : SymmFrobenius ι | X.toMatrix.PosSemidef}

/-- Every linear operator `T` on `Matrix.SymmFrobenius ι` satisfying `T ^ 2 = T` is range
monotone. -/
theorem isRangeMonotoneOp_of_sq_eq_self {T : Module.End ℝ (SymmFrobenius ι)} (hT : T ^ 2 = T) :
    IsRangeMonotoneOp T :=
  isRangeMonotoneOp_of_isIdempotentElem (by rwa [IsIdempotentElem, ← sq])

end RangeMonotoneDef

section RangeMonotonePsdCone

variable {ι : Type*} [Fintype ι]

/-- `ProperCone.psdCone` formulation of `Matrix.SymmFrobenius.IsRangeMonotoneOp`. -/
theorem isRangeMonotoneOp_iff_psdCone {T : Module.End ℝ (SymmFrobenius ι)} :
    IsRangeMonotoneOp T ↔
      ∀ X : SymmFrobenius ι,
        T X ∈ ProperCone.psdCone ι → X ∈ LinearMap.range T → X ∈ ProperCone.psdCone ι :=
  Iff.rfl

/-- `ProperCone.psdCone` formulation of `Matrix.SymmFrobenius.IsTriviallyRangeMonotoneOp`. -/
theorem isTriviallyRangeMonotoneOp_iff_psdCone {T : Module.End ℝ (SymmFrobenius ι)} :
    IsTriviallyRangeMonotoneOp T ↔
      ∀ X : SymmFrobenius ι, T X ∈ ProperCone.psdCone ι → X ∈ LinearMap.range T → X = 0 :=
  Iff.rfl

end RangeMonotonePsdCone

section RangeMonotoneGroupInvertible

variable {ι : Type*} [Finite ι]

/-- Every range monotone linear operator on finite-dimensional `Matrix.SymmFrobenius ι` is group
invertible. -/
theorem IsRangeMonotoneOp.isGroupInvertible {T : Module.End ℝ (SymmFrobenius ι)}
    (hT : IsRangeMonotoneOp T) :
    IsGroupInvertible T := by
  let _ := Fintype.ofFinite ι
  have hker : LinearMap.ker (T ^ 2) = LinearMap.ker T := by
    refine le_antisymm (fun X hX ↦ LinearMap.mem_ker.mpr ?_) ?_
    · have h0 : (T ^ 2) X = 0 := LinearMap.mem_ker.mp hX
      have hpos : T X ∈ ProperCone.psdCone ι := by
        rw [ProperCone.mem_psdCone_iff]
        exact isRangeMonotoneOp_iff_sq.mp hT X (by rw [h0, map_zero]; exact Matrix.PosSemidef.zero)
      have hneg : -(T X) ∈ ProperCone.psdCone ι := by
        rw [← map_neg, ProperCone.mem_psdCone_iff]
        exact isRangeMonotoneOp_iff_sq.mp hT (-X)
          (by rw [map_neg, h0, neg_zero, map_zero]; exact Matrix.PosSemidef.zero)
      exact ProperCone.isSalient_psdCone ι hpos hneg
    · simpa only [pow_one] using LinearMap.ker_pow_le_succ T 1
  have ha : T.HasFiniteAscent := Module.End.hasFiniteAscent_of_isNoetherian T
  have hd : T.HasFiniteDescent := Module.End.hasFiniteDescent_of_isArtinian T
  have ha1 : T.ascent ≤ 1 :=
    (Module.End.ascent_le_natCast_iff T 1).mpr (by simpa only [Module.End.hasAscentAt_iff,
      pow_one] using hker.symm)
  exact Module.End.isGroupInvertible_iff_ascent_le_one_and_descent_le_one.mpr
    ⟨ha1, (Module.End.ascent_eq_descent ha hd) ▸ ha1⟩

/-- Every trivially range monotone linear operator on finite-dimensional `Matrix.SymmFrobenius ι`
is group invertible. -/
theorem IsTriviallyRangeMonotoneOp.isGroupInvertible {T : Module.End ℝ (SymmFrobenius ι)}
    (hT : IsTriviallyRangeMonotoneOp T) :
    IsGroupInvertible T :=
  hT.isRangeMonotoneOp.isGroupInvertible

end RangeMonotoneGroupInvertible

/-! ### 2. Symmetric matrix units `symmSingle` multiplication formulas and standard basis -/

section SymmSingleFormulasDecidable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Right-multiplying `A : Matrix ι ι ℝ` by `(symmSingle j j).toMatrix` extracts column `j` of `A`
in column `j` and `0` elsewhere. -/
@[simp, grind =] theorem mul_toMatrix_symmSingle_self_apply (A : Matrix ι ι ℝ) (j k l : ι) :
    (A * (symmSingle j j).toMatrix) k l = if l = j then A k j else 0 := by
  rw [toMatrix_symmSingle_self, Matrix.mul_apply]
  simp only [Matrix.single_apply]
  by_cases hlj : l = j
  · subst hlj
    rw [Finset.sum_eq_single l]
    · simp
    · intro m _ hml; simp [hml.symm]
    · intro hl; exact False.elim (hl (Finset.mem_univ l))
  · simp only [hlj, ↓reduceIte]
    exact Finset.sum_eq_zero fun m _ ↦ by
      have hne : ¬ (j = m ∧ j = l) := fun ⟨_, hjl⟩ ↦ hlj hjl.symm
      simp only [hne, ↓reduceIte, mul_zero]

/-- Left-multiplying `Aᵀ` by `(symmSingle j j).toMatrix` extracts column `j` of `A` in row `j` and
`0` elsewhere. -/
@[simp, grind =] theorem toMatrix_symmSingle_self_mul_transpose_apply (A : Matrix ι ι ℝ)
    (j k l : ι) :
    ((symmSingle j j).toMatrix * Aᵀ) k l = if k = j then A l j else 0 := by
  have h : (symmSingle j j).toMatrix * Aᵀ = (A * (symmSingle j j).toMatrix)ᵀ := by
    rw [Matrix.transpose_mul, transpose_toMatrix]
  rw [h, Matrix.transpose_apply, mul_toMatrix_symmSingle_self_apply]

/-- For `i ≠ j`, right-multiplying `A : Matrix ι ι ℝ` by `(symmSingle i j).toMatrix` places column
`j` of `A` in column `i`, column `i` of `A` in column `j`, and `0` in all other columns. -/
theorem mul_toMatrix_symmSingle_apply_of_ne (A : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) (k l : ι) :
    (A * (symmSingle i j).toMatrix) k l =
      if l = j then A k i else if l = i then A k j else 0 := by
  rw [toMatrix_symmSingle_of_ne hij, Matrix.mul_add, Matrix.add_apply, Matrix.mul_apply,
    Matrix.mul_apply]
  by_cases hlj : l = j
  · subst hlj
    have h1 : ∑ m : ι, A k m * (Matrix.single i l (1 : ℝ)) m l = A k i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro m _ hmi; simp [hmi.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have h2 : ∑ m : ι, A k m * (Matrix.single l i (1 : ℝ)) m l = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by simp [hij]
    simp [h1, h2]
  · by_cases hli : l = i
    · subst hli
      have h1 : ∑ m : ι, A k m * (Matrix.single l j (1 : ℝ)) m l = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by simp [hij.symm]
      have h2 : ∑ m : ι, A k m * (Matrix.single j l (1 : ℝ)) m l = A k j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro m _ hmj; simp [hmj.symm]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      simp [hij, h1, h2]
    · have h1 : ∑ m : ι, A k m * (Matrix.single i j (1 : ℝ)) m l = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by simp [Ne.symm hlj]
      have h2 : ∑ m : ι, A k m * (Matrix.single j i (1 : ℝ)) m l = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by simp [Ne.symm hli]
      simp [hlj, hli, h1, h2]

end SymmSingleFormulasDecidable

section SymmSingleFormulasConj

variable {ι : Type*} [Fintype ι]

/-- Entrywise formula `(A * (symmSingle j j).toMatrix * Aᵀ) k l = A k j * A l j`. -/
@[simp, grind =] theorem mul_toMatrix_symmSingle_self_mul_transpose_apply (A : Matrix ι ι ℝ)
    (j k l : ι) :
    (A * (symmSingle j j).toMatrix * Aᵀ) k l = A k j * A l j := by
  classical
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro m _ hmj; simp [hmj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Outer-product formula for `A * (symmSingle j j).toMatrix * Aᵀ` in terms of column `j` of `A`. -/
theorem mul_toMatrix_symmSingle_self_mul_transpose (A : Matrix ι ι ℝ) (j : ι) :
    A * (symmSingle j j).toMatrix * Aᵀ = Matrix.vecMulVec (fun k ↦ A k j) (fun l ↦ A l j) := by
  ext k l
  simp [Matrix.vecMulVec_apply]

/-- For `i ≠ j`, entry `(k, l)` of `A * (symmSingle i j).toMatrix * Aᵀ` equals
`A k i * A l j + A k j * A l i`. -/
theorem mul_toMatrix_symmSingle_mul_transpose_apply_of_ne (A : Matrix ι ι ℝ) {i j : ι}
    (hij : i ≠ j) (k l : ι) :
    (A * (symmSingle i j).toMatrix * Aᵀ) k l = A k i * A l j + A k j * A l i := by
  classical
  rw [Matrix.mul_apply]
  have hsum :
      ∑ m : ι, (A * (symmSingle i j).toMatrix) k m * Aᵀ m l =
        (A * (symmSingle i j).toMatrix) k i * Aᵀ i l +
          (A * (symmSingle i j).toMatrix) k j * Aᵀ j l := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest :
        ∑ m ∈ (Finset.univ.erase i).erase j,
          (A * (symmSingle i j).toMatrix) k m * Aᵀ m l = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
      have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      rw [mul_toMatrix_symmSingle_apply_of_ne A hij]
      simp [hmj, hmi]
    rw [hrest, add_zero]
  rw [hsum, mul_toMatrix_symmSingle_apply_of_ne A hij k i,
    mul_toMatrix_symmSingle_apply_of_ne A hij k j]
  simp only [hij, ↓reduceIte, Matrix.transpose_apply]
  ring

/-- Symmetrized outer-product formula for `A * (symmSingle i j).toMatrix * Aᵀ` when `i ≠ j`. -/
theorem mul_toMatrix_symmSingle_mul_transpose_of_ne (A : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) :
    A * (symmSingle i j).toMatrix * Aᵀ =
      Matrix.vecMulVec (fun k ↦ A k i) (fun l ↦ A l j) +
        Matrix.vecMulVec (fun k ↦ A k j) (fun l ↦ A l i) := by
  ext k l
  rw [mul_toMatrix_symmSingle_mul_transpose_apply_of_ne A hij, Matrix.add_apply,
    Matrix.vecMulVec_apply, Matrix.vecMulVec_apply]

end SymmSingleFormulasConj

section UpperTriangularBasis

/-- Linear isomorphism between `Matrix.SymmFrobenius ι` and functions on upper-triangular index
pairs `{p : ι × ι // p.1 ≤ p.2}` over any linearly ordered index type `ι`. -/
def upperTriangularEquivFun (ι : Type*) [LinearOrder ι] :
    SymmFrobenius ι ≃ₗ[ℝ] ({p : ι × ι // p.1 ≤ p.2} → ℝ) where
  toFun X p := X.toMatrix p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ofIsSymm
      (Matrix.of fun i j ↦ if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩)
      (by
        ext i j
        simp only [Matrix.transpose_apply, Matrix.of_apply]
        rcases lt_trichotomy i j with hij | rfl | hji
        · have h1 : i ≤ j := hij.le
          have h2 : ¬ j ≤ i := not_le_of_gt hij
          simp [h1, h2]
        · rfl
        · have h1 : j ≤ i := hji.le
          have h2 : ¬ i ≤ j := not_le_of_gt hji
          simp [h1, h2])
  left_inv X := by
    ext i j
    simp only [toMatrix_ofIsSymm, Matrix.of_apply]
    split_ifs with h
    · rfl
    · exact X.toMatrix_apply_comm j i
  right_inv f := by
    ext ⟨⟨i, j⟩, hij⟩
    simp [hij]

/-- Definitional forward map of `Matrix.SymmFrobenius.upperTriangularEquivFun`. -/
theorem upperTriangularEquivFun_def (ι : Type*) [LinearOrder ι] :
    ⇑(upperTriangularEquivFun ι) = fun X (p : {p : ι × ι // p.1 ≤ p.2}) ↦ X.toMatrix p.1.1 p.1.2 :=
  rfl

@[simp, grind =] theorem upperTriangularEquivFun_apply {ι : Type*} [LinearOrder ι]
    (X : SymmFrobenius ι) (p : {p : ι × ι // p.1 ≤ p.2}) :
    upperTriangularEquivFun ι X p = X.toMatrix p.1.1 p.1.2 :=
  rfl

@[simp] theorem toMatrix_upperTriangularEquivFun_symm_apply {ι : Type*} [LinearOrder ι]
    (f : {p : ι × ι // p.1 ≤ p.2} → ℝ) (i j : ι) :
    ((upperTriangularEquivFun ι).symm f).toMatrix i j =
      if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩ :=
  rfl

/-- Standard basis $\{E_{i j}\}_{i \le j}$ of `Matrix.SymmFrobenius ι` indexed by upper-triangular
pairs `{p : ι × ι // p.1 ≤ p.2}`, mapping `p` to `symmSingle p.1.1 p.1.2`. -/
noncomputable def upperTriangularBasis (ι : Type*) [Fintype ι] [LinearOrder ι] :
    Module.Basis {p : ι × ι // p.1 ≤ p.2} ℝ (SymmFrobenius ι) :=
  Module.Basis.ofEquivFun (upperTriangularEquivFun ι)

/-- Definitional construction of `Matrix.SymmFrobenius.upperTriangularBasis`. -/
theorem upperTriangularBasis_def (ι : Type*) [Fintype ι] [LinearOrder ι] :
    upperTriangularBasis ι = Module.Basis.ofEquivFun (upperTriangularEquivFun ι) :=
  rfl

@[simp, grind =] theorem upperTriangularBasis_apply {ι : Type*} [Fintype ι] [LinearOrder ι]
    (p : {p : ι × ι // p.1 ≤ p.2}) :
    upperTriangularBasis ι p = symmSingle p.1.1 p.1.2 := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  rw [upperTriangularBasis_def, Module.Basis.coe_ofEquivFun]
  ext k l
  rw [toMatrix_upperTriangularEquivFun_symm_apply, toMatrix_symmSingle_apply]
  by_cases hkl : k ≤ l
  · simp only [hkl, ↓reduceDIte, Pi.single_apply]
    have heq : (⟨(k, l), hkl⟩ : {p : ι × ι // p.1 ≤ p.2}) = ⟨(i, j), hij⟩ ↔
        (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
      rw [Subtype.mk.injEq, Prod.mk.injEq]
      refine ⟨fun h ↦ .inl h, ?_⟩
      rintro (h | ⟨hkj, hli⟩)
      · exact h
      · have hji : j ≤ i := hli ▸ hkj ▸ hkl
        have hij_eq : i = j := le_antisymm hij hji
        exact ⟨hkj.trans hij_eq.symm, hli.trans hij_eq⟩
    exact ite_congr (propext heq) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · simp only [hkl, ↓reduceDIte, Pi.single_apply]
    have hlk : l < k := lt_of_not_ge hkl
    have heq : (⟨(l, k), hlk.le⟩ : {p : ι × ι // p.1 ≤ p.2}) = ⟨(i, j), hij⟩ ↔
        (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
      rw [Subtype.mk.injEq, Prod.mk.injEq]
      refine ⟨fun ⟨hli, hkj⟩ ↦ .inr ⟨hkj, hli⟩, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨hkj, hli⟩)
      · exact False.elim ((not_le_of_gt hlk) hij)
      · exact ⟨hli, hkj⟩
    exact ite_congr (propext heq) (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp, grind =] theorem upperTriangularBasis_repr_apply {ι : Type*} [Fintype ι] [LinearOrder ι]
    (X : SymmFrobenius ι) (p : {p : ι × ι // p.1 ≤ p.2}) :
    (upperTriangularBasis ι).repr X p = X.toMatrix p.1.1 p.1.2 :=
  rfl

/-- Coordinate expansion of `X : Matrix.SymmFrobenius ι` along `upperTriangularBasis ι`. -/
theorem sum_upperTriangularBasis {ι : Type*} [Fintype ι] [LinearOrder ι] (X : SymmFrobenius ι) :
    (∑ p : {p : ι × ι // p.1 ≤ p.2}, X.toMatrix p.1.1 p.1.2 • symmSingle p.1.1 p.1.2) = X := by
  simpa only [upperTriangularBasis_repr_apply, upperTriangularBasis_apply] using
    (upperTriangularBasis ι).sum_repr X

end UpperTriangularBasis

end Matrix.SymmFrobenius

/-! ### 3. Symmetric-action algebraic characterizations on `Matrix ι ι ℝ` -/

namespace Matrix

open _root_.Matrix

section OffDiagHelper

variable {ι : Type*} [DecidableEq ι]

private lemma eq_diagonal_of_offDiag_eq_zero {A : Matrix ι ι ℝ}
    (hoff : ∀ i j : ι, i ≠ j → A i j = 0) :
    A = diagonal (fun i ↦ A i i) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, hoff i j hij]

end OffDiagHelper

section SymmetricActionFintypeOnly

variable {ι : Type*} [Fintype ι]

/-- `A * X + X * Aᵀ = 0` holds for every symmetric matrix `X` if and only if `A = 0`. -/
theorem forall_symmFrobenius_mul_add_transpose_eq_zero_iff {A : Matrix ι ι ℝ} :
    (∀ X : SymmFrobenius ι, A * X.toMatrix + X.toMatrix * Aᵀ = 0) ↔ A = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun h X ↦ by simp [h]⟩
  ext i j
  have hij := congrFun (congrFun (h (SymmFrobenius.symmSingle j j)) i) j
  simp only [Matrix.add_apply, SymmFrobenius.mul_toMatrix_symmSingle_self_apply,
    SymmFrobenius.toMatrix_symmSingle_self_mul_transpose_apply, ↓reduceIte, Matrix.zero_apply]
    at hij ⊢
  by_cases h_eq : i = j
  · subst h_eq; simp only [↓reduceIte] at hij; linarith
  · simp only [h_eq, ↓reduceIte, add_zero] at hij; exact hij

/-- Direct positive-semidefinite range monotonicity for diagonal matrices with entries in
`{0, 1 / 2}`: even when `A` has mixed `0` and `1 / 2` diagonal entries (so `L_A` is not
idempotent), positive semidefiniteness of `L_A (L_A Y)` forces the mixed off-diagonal entries of
`Y` to vanish, yielding `L_A Y = L_A (L_A Y)` and hence `(A * Y + Y * Aᵀ).PosSemidef`. -/
theorem posSemidef_lyapunov_of_sq_of_isDiag_zero_or_half {A : Matrix ι ι ℝ}
    (hoff : ∀ i j : ι, i ≠ j → A i j = 0) (hdiag : ∀ i : ι, A i i = 0 ∨ A i i = 1 / 2)
    {Y : SymmFrobenius ι}
    (hZ : (A * (A * Y.toMatrix + Y.toMatrix * Aᵀ) +
      (A * Y.toMatrix + Y.toMatrix * Aᵀ) * Aᵀ).PosSemidef) :
    (A * Y.toMatrix + Y.toMatrix * Aᵀ).PosSemidef := by
  classical
  set X : Matrix ι ι ℝ := A * Y.toMatrix + Y.toMatrix * Aᵀ
  set Z : Matrix ι ι ℝ := A * X + X * Aᵀ
  let d : ι → ℝ := fun k ↦ A k k
  have hAd : A = diagonal d := eq_diagonal_of_offDiag_eq_zero hoff
  have hAT : Aᵀ = diagonal d := by rw [hAd, diagonal_transpose]
  have hX_entry : ∀ i j : ι, X i j = (A i i + A j j) * Y.toMatrix i j := fun i j ↦ by
    change (A * Y.toMatrix + Y.toMatrix * Aᵀ) i j = (d i + d j) * Y.toMatrix i j
    rw [hAT, hAd]
    simp only [Matrix.add_apply, diagonal_mul, mul_diagonal]
    ring
  have hZ_entry : ∀ i j : ι, Z i j = (A i i + A j j) ^ 2 * Y.toMatrix i j := fun i j ↦ by
    change (A * X + X * Aᵀ) i j = (d i + d j) ^ 2 * Y.toMatrix i j
    rw [hAT, hAd]
    simp only [Matrix.add_apply, diagonal_mul, mul_diagonal, hX_entry]
    change d i * ((d i + d j) * Y.toMatrix i j) + (d i + d j) * Y.toMatrix i j * d j =
      (d i + d j) ^ 2 * Y.toMatrix i j
    ring
  have hZ_col_zero : ∀ k : ι, A k k = 0 → ∀ m : ι, Z m k = 0 := by
    intro k hk m
    have hZkk : star (Pi.single k (1 : ℝ)) ⬝ᵥ (Z *ᵥ Pi.single k 1) = 0 := by
      simp [hZ_entry k k, hk]
    have hcol := hZ.dotProduct_mulVec_zero_iff.mp hZkk
    simpa using congrFun hcol m
  suffices hXZ : X = Z by rwa [hXZ]
  ext i j
  rw [hX_entry, hZ_entry]
  rcases hdiag i with hi | hi <;> rcases hdiag j with hj | hj
  · simp [hi, hj]
  · have hZji : Z j i = 0 := hZ_col_zero i hi j
    rw [hZ_entry j i, hi, hj, Y.toMatrix_apply_comm j i] at hZji
    have hYij : Y.toMatrix i j = 0 := by linarith
    simp [hYij]
  · have hZij : Z i j = 0 := hZ_col_zero j hj i
    rw [hZ_entry i j, hi, hj] at hZij
    have hYij : Y.toMatrix i j = 0 := by linarith
    simp [hYij]
  · rw [hi, hj]; ring

/-- `A * X * Aᵀ = 0` holds for every symmetric matrix `X` if and only if `A = 0`. -/
theorem forall_symmFrobenius_conj_eq_zero_iff {A : Matrix ι ι ℝ} :
    (∀ X : SymmFrobenius ι, A * X.toMatrix * Aᵀ = 0) ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h X ↦ by simp [h]⟩
  ext i j
  have hij := congrFun (congrFun (h (SymmFrobenius.symmSingle j j)) i) i
  rw [SymmFrobenius.mul_toMatrix_symmSingle_self_mul_transpose_apply, Matrix.zero_apply] at hij
  exact mul_self_eq_zero.mp hij

end SymmetricActionFintypeOnly

section SymmetricActionCharacterizations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `A * X + X * Aᵀ = X` holds for every symmetric matrix `X` if and only if
`A = (1 / 2 : ℝ) • 1`. -/
theorem forall_symmFrobenius_mul_add_transpose_eq_self_iff {A : Matrix ι ι ℝ} :
    (∀ X : SymmFrobenius ι, A * X.toMatrix + X.toMatrix * Aᵀ = X.toMatrix) ↔
      A = (1 / 2 : ℝ) • 1 := by
  refine ⟨fun h ↦ ?_, fun h X ↦ ?_⟩
  · ext i j
    have hij := congrFun (congrFun (h (SymmFrobenius.symmSingle j j)) i) j
    rw [Matrix.add_apply, SymmFrobenius.mul_toMatrix_symmSingle_self_apply,
      SymmFrobenius.toMatrix_symmSingle_self_mul_transpose_apply,
      SymmFrobenius.toMatrix_symmSingle_self, Matrix.single_apply] at hij
    simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hij ⊢
    by_cases h_eq : i = j
    · subst h_eq; simp only [and_self, ↓reduceIte] at hij ⊢; linarith
    · have hji : j ≠ i := Ne.symm h_eq
      simpa [h_eq, hji] using hij
  · rw [h]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
    ring

/-- Equivalence of the entrywise diagonal `{0, 1 / 2}` condition with `A = diagonal d` and
`spectrum ℂ (A.map Complex.ofRealHom) ⊆ {0, 1 / 2}`. -/
theorem isDiag_zero_or_half_iff_diagonal_and_spectrum_complex {A : Matrix ι ι ℝ} :
    ((∀ i j : ι, i ≠ j → A i j = 0) ∧ ∀ i : ι, A i i = 0 ∨ A i i = 1 / 2) ↔
      (∃ d : ι → ℝ, A = diagonal d) ∧
        spectrum ℂ (A.map Complex.ofRealHom) ⊆ {0, (1 / 2 : ℂ)} := by
  constructor
  · rintro ⟨hoff, hdiag⟩
    let d : ι → ℝ := fun i ↦ A i i
    have hAd : A = diagonal d := eq_diagonal_of_offDiag_eq_zero hoff
    refine ⟨⟨d, hAd⟩, ?_⟩
    have hmap : A.map Complex.ofRealHom = diagonal (fun i : ι ↦ (d i : ℂ)) := by
      rw [hAd]; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hmap, spectrum_diagonal]
    rintro _ ⟨i, rfl⟩
    rcases hdiag i with hi | hi <;> simp [d, hi]
  · rintro ⟨⟨d, rfl⟩, hspec⟩
    have hmap : (diagonal d).map Complex.ofRealHom = diagonal (fun i : ι ↦ (d i : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hmap, spectrum_diagonal] at hspec
    refine ⟨fun i j hij ↦ by simp [hij], fun i ↦ ?_⟩
    rw [diagonal_apply_eq]
    have hi : (d i : ℂ) ∈ ({0, (1 / 2 : ℂ)} : Set ℂ) := hspec ⟨i, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with h0 | hhalf
    · exact .inl (Complex.ofReal_eq_zero.mp h0)
    · have hre := congrArg Complex.re hhalf
      norm_num at hre
      exact .inr hre

/-- Equivalence of the entrywise diagonal `{0, 1 / 2}` condition with `A = diagonal d` and
`spectrum ℝ A ⊆ {0, 1 / 2}`. -/
theorem isDiag_zero_or_half_iff_diagonal_and_spectrum_real {A : Matrix ι ι ℝ} :
    ((∀ i j : ι, i ≠ j → A i j = 0) ∧ ∀ i : ι, A i i = 0 ∨ A i i = 1 / 2) ↔
      (∃ d : ι → ℝ, A = diagonal d) ∧ spectrum ℝ A ⊆ {0, (1 / 2 : ℝ)} := by
  constructor
  · rintro ⟨hoff, hdiag⟩
    let d : ι → ℝ := fun i ↦ A i i
    have hAd : A = diagonal d := eq_diagonal_of_offDiag_eq_zero hoff
    refine ⟨⟨d, hAd⟩, ?_⟩
    rw [hAd, spectrum_diagonal]
    rintro _ ⟨i, rfl⟩
    rcases hdiag i with hi | hi <;> simp [d, hi]
  · rintro ⟨⟨d, rfl⟩, hspec⟩
    rw [spectrum_diagonal] at hspec
    refine ⟨fun i j hij ↦ by simp [hij], fun i ↦ ?_⟩
    simpa only [diagonal_apply_eq, Set.mem_insert_iff, Set.mem_singleton_iff] using hspec ⟨i, rfl⟩

/-- Necessity for the squared Lyapunov identity: if
`A ^ 2 * X + 2 • (A * X * Aᵀ) + X * (Aᵀ) ^ 2 = A * X + X * Aᵀ` for all symmetric `X`, then `A` is
diagonal and every diagonal entry of `A` lies in `{0, 1 / 2}`. -/
theorem isDiag_and_diag_zero_or_half_of_lyapunov_sq_eq {A : Matrix ι ι ℝ}
    (h : ∀ X : SymmFrobenius ι,
      A ^ 2 * X.toMatrix + (2 : ℝ) • (A * X.toMatrix * Aᵀ) + X.toMatrix * (Aᵀ) ^ 2 =
        A * X.toMatrix + X.toMatrix * Aᵀ) :
    (∀ i j : ι, i ≠ j → A i j = 0) ∧ ∀ i : ι, A i i = 0 ∨ A i i = 1 / 2 := by
  have hoff : ∀ i j : ι, i ≠ j → A i j = 0 := by
    intro i j hij
    have heq := congrFun (congrFun (h (SymmFrobenius.symmSingle j j)) i) i
    rw [← Matrix.transpose_pow] at heq
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      SymmFrobenius.mul_toMatrix_symmSingle_self_apply,
      SymmFrobenius.mul_toMatrix_symmSingle_self_mul_transpose_apply,
      SymmFrobenius.toMatrix_symmSingle_self_mul_transpose_apply, hij, ↓reduceIte] at heq
    nlinarith
  refine ⟨hoff, fun i ↦ ?_⟩
  let d : ι → ℝ := fun k ↦ A k k
  have hAd : A = diagonal d := eq_diagonal_of_offDiag_eq_zero hoff
  have hA2 : (A ^ 2) i i = A i i ^ 2 := by
    change (A ^ 2) i i = d i ^ 2
    rw [hAd, sq, diagonal_mul_diagonal, diagonal_apply_eq, sq]
  have heq := congrFun (congrFun (h (SymmFrobenius.symmSingle i i)) i) i
  rw [← Matrix.transpose_pow] at heq
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    SymmFrobenius.mul_toMatrix_symmSingle_self_apply,
    SymmFrobenius.mul_toMatrix_symmSingle_self_mul_transpose_apply,
    SymmFrobenius.toMatrix_symmSingle_self_mul_transpose_apply, ↓reduceIte, hA2] at heq
  have hprod : A i i * (2 * A i i - 1) = 0 := by ring_nf at heq ⊢; linarith
  rcases mul_eq_zero.mp hprod with h0 | h1
  · exact .inl h0
  · exact .inr (by linarith)

/-- Spectral form of necessity for the squared Lyapunov identity: if
`A ^ 2 * X + 2 • (A * X * Aᵀ) + X * (Aᵀ) ^ 2 = A * X + X * Aᵀ` for all symmetric `X`, then `A` is
diagonal and `spectrum ℂ (A.map Complex.ofRealHom) ⊆ {0, 1 / 2}`. -/
theorem exists_diagonal_and_spectrum_of_lyapunov_sq_eq {A : Matrix ι ι ℝ}
    (h : ∀ X : SymmFrobenius ι,
      A ^ 2 * X.toMatrix + (2 : ℝ) • (A * X.toMatrix * Aᵀ) + X.toMatrix * (Aᵀ) ^ 2 =
        A * X.toMatrix + X.toMatrix * Aᵀ) :
    (∃ d : ι → ℝ, A = diagonal d) ∧ spectrum ℂ (A.map Complex.ofRealHom) ⊆ {0, (1 / 2 : ℂ)} :=
  isDiag_zero_or_half_iff_diagonal_and_spectrum_complex.mp
    (isDiag_and_diag_zero_or_half_of_lyapunov_sq_eq h)

/-- **Sharp characterization of the squared Lyapunov identity**:
`A ^ 2 * X + 2 • (A * X * Aᵀ) + X * (Aᵀ) ^ 2 = A * X + X * Aᵀ` holds for every symmetric matrix
`X` if and only if `A = 0 ∨ A = (1 / 2 : ℝ) • 1`. -/
theorem forall_symmFrobenius_lyapunov_sq_eq_iff {A : Matrix ι ι ℝ} :
    (∀ X : SymmFrobenius ι,
      A ^ 2 * X.toMatrix + (2 : ℝ) • (A * X.toMatrix * Aᵀ) + X.toMatrix * (Aᵀ) ^ 2 =
        A * X.toMatrix + X.toMatrix * Aᵀ) ↔
      A = 0 ∨ A = (1 / 2 : ℝ) • 1 := by
  constructor
  · intro h
    rcases isEmpty_or_nonempty ι with hEmpty | ⟨⟨i₀⟩⟩
    · exact .inl (Subsingleton.elim A 0)
    · obtain ⟨hoff, hdiag⟩ := isDiag_and_diag_zero_or_half_of_lyapunov_sq_eq h
      let d : ι → ℝ := fun k ↦ A k k
      have hAd : A = diagonal d := eq_diagonal_of_offDiag_eq_zero hoff
      have hconst : ∀ j : ι, d j = d i₀ := by
        intro j
        rcases eq_or_ne i₀ j with rfl | hij
        · rfl
        · let E : SymmFrobenius ι := SymmFrobenius.symmSingle i₀ j
          have hE : E.toMatrix i₀ j = 1 := SymmFrobenius.toMatrix_symmSingle_apply_left i₀ j
          have heq := congrFun (congrFun (h E) i₀) j
          have hAT : Aᵀ = diagonal d := by rw [hAd, diagonal_transpose]
          have hA2 : A ^ 2 = diagonal (fun k ↦ d k ^ 2) := by
            rw [hAd, sq, diagonal_mul_diagonal]; ext k l; by_cases hkl : k = l <;> simp [hkl, sq]
          have hAT2 : (Aᵀ) ^ 2 = diagonal (fun k ↦ d k ^ 2) := by rw [hAT, ← hAd, hA2]
          rw [hA2, hAT2, hAT, hAd] at heq
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagonal_mul, mul_diagonal,
            hE, mul_one, one_mul] at heq
          have hi₀' : d i₀ = 0 ∨ d i₀ = 1 / 2 := hdiag i₀
          have hj' : d j = 0 ∨ d j = 1 / 2 := hdiag j
          rcases hi₀' with hi₀ | hi₀ <;> rcases hj' with hj | hj <;>
            rw [hi₀, hj] at heq ⊢ <;> norm_num at heq
      have hd₀ : d i₀ = 0 ∨ d i₀ = 1 / 2 := hdiag i₀
      rcases hd₀ with h0 | hhalf
      · left
        ext i j
        rw [hAd]
        by_cases hij : i = j
        · subst hij; simp [hconst i, h0]
        · simp [hij]
      · right
        ext i j
        rw [hAd]
        by_cases hij : i = j
        · subst hij; simp [hconst i, hhalf]
        · simp [hij]
  · rintro (rfl | rfl) X
    · simp
    · ext i j
      have hsq : (((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) ^ 2) = (1 / 4 : ℝ) • 1 := by
        rw [sq, smul_mul_smul_comm, mul_one]; norm_num
      have hT : (((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))ᵀ) = (1 / 2 : ℝ) • 1 := by simp
      rw [hT, hsq]
      simp only [Matrix.add_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
      ring

/-- Nonsingular specialization of the squared Lyapunov identity: if `A` is invertible (`IsUnit A`)
and satisfies `A ^ 2 * X + 2 • (A * X * Aᵀ) + X * (Aᵀ) ^ 2 = A * X + X * Aᵀ` for all symmetric
`X`, then `A = (1 / 2 : ℝ) • 1`. -/
theorem eq_half_smul_one_of_isUnit_of_lyapunov_sq_eq {A : Matrix ι ι ℝ} (hA : IsUnit A)
    (h : ∀ X : SymmFrobenius ι,
      A ^ 2 * X.toMatrix + (2 : ℝ) • (A * X.toMatrix * Aᵀ) + X.toMatrix * (Aᵀ) ^ 2 =
        A * X.toMatrix + X.toMatrix * Aᵀ) :
    A = (1 / 2 : ℝ) • 1 := by
  rcases forall_symmFrobenius_lyapunov_sq_eq_iff.mp h with rfl | hhalf
  · rcases isEmpty_or_nonempty ι with hEmpty | ⟨⟨i₀⟩⟩
    · exact Subsingleton.elim _ _
    · have _hne : Nonempty ι := ⟨i₀⟩
      have hdet : IsUnit (0 : Matrix ι ι ℝ).det := (isUnit_iff_isUnit_det _).mp hA
      rw [det_zero] at hdet
      exact False.elim (not_isUnit_zero hdet)
  · exact hhalf

/-- Concrete `2 × 2` counterexample showing that a diagonal matrix `A` with spectrum `{0, 1 / 2}`
need not satisfy the squared Lyapunov identity: `A = diag(1 / 2, 0)` is diagonal with complex and
real spectrum `{0, 1 / 2}`, yet fails the identity at `X = symmSingle 0 1`. -/
theorem exists_diagonal_spectrum_not_lyapunov_sq_eq_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (X : SymmFrobenius (Fin 2)),
      (∃ d : Fin 2 → ℝ, A = diagonal d) ∧
        spectrum ℂ (A.map Complex.ofRealHom) ⊆ {0, (1 / 2 : ℂ)} ∧
        spectrum ℝ A ⊆ {0, (1 / 2 : ℝ)} ∧
        A ^ 2 * X.toMatrix + (2 : ℝ) • (A * X.toMatrix * Aᵀ) + X.toMatrix * (Aᵀ) ^ 2 ≠
          A * X.toMatrix + X.toMatrix * Aᵀ := by
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 0
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal d
  have hcond : (∀ i j : Fin 2, i ≠ j → A i j = 0) ∧ ∀ i : Fin 2, A i i = 0 ∨ A i i = 1 / 2 := by
    refine ⟨fun i j hij ↦ by simp [A, hij], fun i ↦ ?_⟩
    fin_cases i <;> simp [A, d]
  refine ⟨A, SymmFrobenius.symmSingle 0 1, ⟨d, rfl⟩,
    (isDiag_zero_or_half_iff_diagonal_and_spectrum_complex.mp hcond).2,
    (isDiag_zero_or_half_iff_diagonal_and_spectrum_real.mp hcond).2, fun heq ↦ ?_⟩
  have h01 := congrFun (congrFun heq 0) 1
  have hAT : Aᵀ = diagonal d := diagonal_transpose d
  have hA2 : A ^ 2 = diagonal (fun k ↦ d k ^ 2) := by
    dsimp only [A]; rw [sq, diagonal_mul_diagonal]
    ext k l; by_cases hkl : k = l <;> simp [hkl, sq]
  have hAT2 : (Aᵀ) ^ 2 = diagonal (fun k ↦ d k ^ 2) := by rw [hAT, ← hA2]
  have hE : (SymmFrobenius.symmSingle (0 : Fin 2) 1).toMatrix 0 1 = 1 :=
    SymmFrobenius.toMatrix_symmSingle_apply_left 0 1
  rw [hA2, hAT2, hAT] at h01
  dsimp only [A] at h01
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagonal_mul, mul_diagonal, hE,
    d, ↓reduceIte, one_ne_zero] at h01
  norm_num at h01

/-- `A * X * Aᵀ = X` holds for every symmetric matrix `X` if and only if `A = 1 ∨ A = -1`. -/
theorem forall_symmFrobenius_conj_eq_self_iff {A : Matrix ι ι ℝ} :
    (∀ X : SymmFrobenius ι, A * X.toMatrix * Aᵀ = X.toMatrix) ↔ A = 1 ∨ A = -1 := by
  constructor
  · intro h
    rcases isEmpty_or_nonempty ι with hEmpty | ⟨⟨i₀⟩⟩
    · exact .inl (Subsingleton.elim A 1)
    · have hjj : ∀ j : ι, A j j = 1 ∨ A j j = -1 := fun j ↦ by
        have heq := congrFun (congrFun (h (SymmFrobenius.symmSingle j j)) j) j
        rw [SymmFrobenius.mul_toMatrix_symmSingle_self_mul_transpose_apply,
          SymmFrobenius.toMatrix_symmSingle_apply_left, ← sq] at heq
        exact sq_eq_one_iff.mp heq
      have hoff : ∀ i j : ι, i ≠ j → A i j = 0 := fun i j hij ↦ by
        have heq := congrFun (congrFun (h (SymmFrobenius.symmSingle j j)) i) j
        rw [SymmFrobenius.mul_toMatrix_symmSingle_self_mul_transpose_apply,
          SymmFrobenius.toMatrix_symmSingle_apply_of_ne (.inl hij) (.inl hij)] at heq
        have hne : A j j ≠ 0 := by rcases hjj j with hj | hj <;> linarith
        exact (mul_eq_zero.mp heq).resolve_right hne
      let d : ι → ℝ := fun k ↦ A k k
      have hAd : A = diagonal d := eq_diagonal_of_offDiag_eq_zero hoff
      have hconst : ∀ j : ι, d j = d i₀ := fun j ↦ by
        rcases eq_or_ne i₀ j with rfl | hij
        · rfl
        · have heq := congrFun (congrFun (h (SymmFrobenius.symmSingle i₀ j)) i₀) j
          rw [SymmFrobenius.mul_toMatrix_symmSingle_mul_transpose_apply_of_ne A hij,
            SymmFrobenius.toMatrix_symmSingle_apply_left, hoff i₀ j hij, zero_mul, add_zero] at heq
          change d i₀ * d j = 1 at heq
          have hi₀' : d i₀ = 1 ∨ d i₀ = -1 := hjj i₀
          have hj' : d j = 1 ∨ d j = -1 := hjj j
          rcases hi₀' with hi₀ | hi₀ <;> rcases hj' with hj | hj <;>
            rw [hi₀, hj] at heq ⊢ <;> norm_num at heq
      have hd₀ : d i₀ = 1 ∨ d i₀ = -1 := hjj i₀
      rcases hd₀ with h1 | hneg1
      · left
        ext i j
        rw [hAd]
        by_cases hij : i = j
        · subst hij; simp [hconst i, h1]
        · simp [hij]
      · right
        ext i j
        rw [hAd]
        by_cases hij : i = j
        · subst hij; simp [hconst i, hneg1]
        · simp [hij]
  · rintro (rfl | rfl) X <;> simp

/-- **Characterization of the squared Stein conjugation identity**:
`A * X * Aᵀ = A ^ 2 * X * (Aᵀ) ^ 2` holds for every symmetric matrix `X` if and only if
`A ^ 2 = A ∨ A ^ 2 = -A`. -/
theorem forall_symmFrobenius_conj_sq_eq_iff {A : Matrix ι ι ℝ} :
    (∀ X : SymmFrobenius ι, A * X.toMatrix * Aᵀ = A ^ 2 * X.toMatrix * (Aᵀ) ^ 2) ↔
      A ^ 2 = A ∨ A ^ 2 = -A := by
  constructor
  · intro h
    set B : Matrix ι ι ℝ := A ^ 2
    by_cases hBA : B = A
    · exact .inl hBA
    · right
      have hex : ∃ i₁ j₁ : ι, B i₁ j₁ ≠ A i₁ j₁ := by
        by_contra hall
        push Not at hall
        exact hBA (Matrix.ext hall)
      obtain ⟨i₁, j₁, hij₁⟩ := hex
      have hcol_prod : ∀ j k l : ι, A k j * A l j = B k j * B l j := fun j k l ↦ by
        have heq := congrFun (congrFun (h (SymmFrobenius.symmSingle j j)) k) l
        rw [← Matrix.transpose_pow] at heq
        change (A * (SymmFrobenius.symmSingle j j).toMatrix * Aᵀ) k l =
          (B * (SymmFrobenius.symmSingle j j).toMatrix * Bᵀ) k l at heq
        simpa only [SymmFrobenius.mul_toMatrix_symmSingle_self_mul_transpose_apply] using heq
      have hsq : ∀ i j : ι, B i j = A i j ∨ B i j = -A i j := fun i j ↦ by
        have h2 : B i j ^ 2 = A i j ^ 2 := by
          simpa only [sq] using (hcol_prod j i i).symm
        exact sq_eq_sq_iff_eq_or_eq_neg.mp h2
      have hcol_dichot : ∀ j : ι, (∀ k : ι, B k j = A k j) ∨ (∀ k : ι, B k j = -A k j) := by
        intro j
        by_cases hall0 : ∀ k : ι, A k j = 0
        · left; intro k
          rcases hsq k j with hpos | hneg
          · rw [hpos, hall0 k]
          · rw [hneg, hall0 k, neg_zero]
        · push Not at hall0
          obtain ⟨i₀, hi₀⟩ := hall0
          rcases hsq i₀ j with hpos | hneg
          · left; intro k
            have hp := hcol_prod j k i₀
            rw [hpos] at hp
            exact mul_right_cancel₀ hi₀ hp.symm
          · right; intro k
            have hp := hcol_prod j k i₀
            rw [hneg] at hp
            have hp' : (-B k j) * A i₀ j = A k j * A i₀ j := by linarith
            linarith [mul_right_cancel₀ hi₀ hp']
      have hcol₁ : ∀ k : ι, B k j₁ = -A k j₁ :=
        (hcol_dichot j₁).resolve_left fun hall ↦ hij₁ (hall i₁)
      have hAi₁j₁ : A i₁ j₁ ≠ 0 := fun h0 ↦ hij₁ (by rw [hcol₁ i₁, h0, neg_zero])
      ext i₂ j₂
      rw [Matrix.neg_apply]
      by_cases hAi₂j₂ : A i₂ j₂ = 0
      · rcases hsq i₂ j₂ with hpos | hneg
        · rw [hpos, hAi₂j₂, neg_zero]
        · rw [hneg, hAi₂j₂]
      · rcases eq_or_ne j₁ j₂ with rfl | hj₁₂
        · exact hcol₁ i₂
        · rcases hcol_dichot j₂ with hcol₂_pos | hcol₂_neg
          · exfalso
            have hcross : ∀ k l : ι, A k j₁ * A l j₂ + A k j₂ * A l j₁ = 0 := fun k l ↦ by
              have heq := congrFun (congrFun (h (SymmFrobenius.symmSingle j₁ j₂)) k) l
              rw [← Matrix.transpose_pow] at heq
              change (A * (SymmFrobenius.symmSingle j₁ j₂).toMatrix * Aᵀ) k l =
                (B * (SymmFrobenius.symmSingle j₁ j₂).toMatrix * Bᵀ) k l at heq
              rw [SymmFrobenius.mul_toMatrix_symmSingle_mul_transpose_apply_of_ne A hj₁₂,
                SymmFrobenius.mul_toMatrix_symmSingle_mul_transpose_apply_of_ne B hj₁₂,
                hcol₁ k, hcol₁ l, hcol₂_pos k, hcol₂_pos l] at heq
              linarith
            have h11 : A i₁ j₁ * A i₁ j₂ = 0 := by linarith [hcross i₁ i₁]
            have hAi₁j₂ : A i₁ j₂ = 0 := (mul_eq_zero.mp h11).resolve_left hAi₁j₁
            have h12 := hcross i₁ i₂
            rw [hAi₁j₂, zero_mul, add_zero] at h12
            exact mul_ne_zero hAi₁j₁ hAi₂j₂ h12
          · exact hcol₂_neg i₂
  · rintro (hpos | hneg) X
    · rw [← Matrix.transpose_pow, hpos]
    · rw [← Matrix.transpose_pow, hneg, Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.neg_mul, neg_neg]

/-- Nonsingular corollary of `A ^ 2 = A ∨ A ^ 2 = -A`: if `IsUnit A`, then `A = 1 ∨ A = -1`. -/
theorem eq_one_or_neg_one_of_isUnit_of_sq_eq_self_or_neg {A : Matrix ι ι ℝ} (hA : IsUnit A)
    (h : A ^ 2 = A ∨ A ^ 2 = -A) :
    A = 1 ∨ A = -1 := by
  rcases h with hpos | hneg
  · left; exact hA.mul_left_cancel (by simpa only [sq, Matrix.mul_one] using hpos)
  · right; exact hA.mul_left_cancel (by simpa only [sq, Matrix.mul_neg, Matrix.mul_one] using hneg)

/-- Nonsingular specialization of the squared Stein conjugation identity: if `IsUnit A` and
`A * X * Aᵀ = A ^ 2 * X * (Aᵀ) ^ 2` for all symmetric `X`, then `A = 1 ∨ A = -1`. -/
theorem eq_one_or_neg_one_of_isUnit_of_conj_sq_eq {A : Matrix ι ι ℝ} (hA : IsUnit A)
    (h : ∀ X : SymmFrobenius ι, A * X.toMatrix * Aᵀ = A ^ 2 * X.toMatrix * (Aᵀ) ^ 2) :
    A = 1 ∨ A = -1 :=
  eq_one_or_neg_one_of_isUnit_of_sq_eq_self_or_neg hA (forall_symmFrobenius_conj_sq_eq_iff.mp h)

end SymmetricActionCharacterizations

end Matrix

/-! ### 4. Operator group inverses, normal operators, and generalized $k$-potent operators -/

namespace Module.End

open _root_.Module.End

section GroupInverseAlgebra

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- Three-equation characterization of an operator group inverse: `IsDrazinInverseOf T L 1` holds
if and only if `T * L * T = T`, `L * T * L = L`, and `T * L = L * T`. -/
theorem isDrazinInverseOf_one_iff_mul_and_comm {T L : Module.End R V} :
    IsDrazinInverseOf T L 1 ↔ T * L * T = T ∧ L * T * L = L ∧ T * L = L * T := by
  rw [isDrazinInverseOf_iff, pow_one, Commute, SemiconjBy]
  exact ⟨fun ⟨hc, hLTL, hTLT⟩ ↦ ⟨hTLT, hLTL, hc⟩, fun ⟨hTLT, hLTL, hc⟩ ↦ ⟨hc, hLTL, hTLT⟩⟩

/-- A linear endomorphism `T` is group invertible if and only if there exists `L` satisfying
`T * L * T = T`, `L * T * L = L`, and `T * L = L * T`. -/
theorem isGroupInvertible_iff_exists_mul_and_comm {T : Module.End R V} :
    IsGroupInvertible T ↔
      ∃ L : Module.End R V, T * L * T = T ∧ L * T * L = L ∧ T * L = L * T := by
  simp only [isGroupInvertible_iff, isDrazinInverseOf_one_iff_mul_and_comm]

/-- Uniqueness of the operator group inverse: any endomorphism `L` satisfying `T * L * T = T`,
`L * T * L = L`, and `T * L = L * T` coincides with `drazinInverse T`. -/
theorem eq_drazinInverse_of_group_inverse {T L : Module.End R V} (hTLT : T * L * T = T)
    (hLTL : L * T * L = L) (hcomm : T * L = L * T) :
    L = drazinInverse T :=
  (isDrazinInverseOf_one_iff_mul_and_comm.mpr ⟨hTLT, hLTL, hcomm⟩).eq_drazinInverse

/-- Every idempotent endomorphism (`IsIdempotentElem T`) is group invertible with
`drazinInverse T = T`. -/
theorem isGroupInvertible_and_drazinInverse_eq_self_of_isIdempotentElem {T : Module.End R V}
    (hT : IsIdempotentElem T) :
    IsGroupInvertible T ∧ drazinInverse T = T :=
  ⟨hT.isGroupInvertible, hT.drazinInverse_eq_self⟩

/-- Every endomorphism satisfying `T ^ 2 = T` is group invertible with `drazinInverse T = T`. -/
theorem isGroupInvertible_and_drazinInverse_eq_self_of_sq_eq_self {T : Module.End R V}
    (hT : T ^ 2 = T) :
    IsGroupInvertible T ∧ drazinInverse T = T :=
  isGroupInvertible_and_drazinInverse_eq_self_of_isIdempotentElem (by rwa [IsIdempotentElem, ← sq])

end GroupInverseAlgebra

section RobertTheorem

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Robert's characterization of operator group invertibility** on a finite-dimensional vector
space `V` over a division ring `K`: the following are equivalent for `T : Module.End K V`:
1. `IsGroupInvertible T`;
2. `IsCompl (LinearMap.range T) (LinearMap.ker T)`;
3. `LinearMap.range (T ^ 2) = LinearMap.range T`;
4. `LinearMap.ker (T ^ 2) = LinearMap.ker T`. -/
theorem isGroupInvertible_tfae (T : Module.End K V) :
    List.TFAE
      [ IsGroupInvertible T,
        IsCompl (LinearMap.range T) (LinearMap.ker T),
        LinearMap.range (T ^ 2) = LinearMap.range T,
        LinearMap.ker (T ^ 2) = LinearMap.ker T ] := by
  have ha : T.HasFiniteAscent := hasFiniteAscent_of_isNoetherian T
  have hd : T.HasFiniteDescent := hasFiniteDescent_of_isArtinian T
  have heq : T.ascent = T.descent := ascent_eq_descent ha hd
  have ha1 : T.ascent ≤ 1 ↔ LinearMap.ker (T ^ 2) = LinearMap.ker T := by
    simpa only [Nat.cast_one, hasAscentAt_iff, pow_one, eq_comm] using ascent_le_natCast_iff T 1
  have hd1 : T.descent ≤ 1 ↔ LinearMap.range (T ^ 2) = LinearMap.range T := by
    simpa only [Nat.cast_one, hasDescentAt_iff, pow_one, eq_comm] using descent_le_natCast_iff T 1
  tfae_have 1 ↔ 2 := isGroupInvertible_iff_isCompl_ker_range.trans isCompl_comm
  tfae_have 1 → 3 := fun h ↦ (isGroupInvertible_iff_ker_sq_eq_and_range_sq_eq.mp h).2
  tfae_have 3 → 1 := fun hr ↦ by
    have hd_le : T.descent ≤ 1 := hd1.mpr hr
    exact isGroupInvertible_iff_ascent_le_one_and_descent_le_one.mpr ⟨heq ▸ hd_le, hd_le⟩
  tfae_have 1 → 4 := fun h ↦ (isGroupInvertible_iff_ker_sq_eq_and_range_sq_eq.mp h).1
  tfae_have 4 → 1 := fun hk ↦ by
    have ha_le : T.ascent ≤ 1 := ha1.mpr hk
    exact isGroupInvertible_iff_ascent_le_one_and_descent_le_one.mpr ⟨ha_le, heq ▸ ha_le⟩
  tfae_finish

/-- On a finite-dimensional vector space, `T` is group invertible iff `range T` and `ker T` are
complementary subspaces. -/
theorem isGroupInvertible_iff_isCompl_range_ker {T : Module.End K V} :
    IsGroupInvertible T ↔ IsCompl (LinearMap.range T) (LinearMap.ker T) :=
  (isGroupInvertible_tfae T).out 1 2

/-- On a finite-dimensional vector space, `T` is group invertible iff
`range (T ^ 2) = range T`. -/
theorem isGroupInvertible_iff_range_sq_eq {T : Module.End K V} :
    IsGroupInvertible T ↔ LinearMap.range (T ^ 2) = LinearMap.range T :=
  (isGroupInvertible_tfae T).out 1 3

/-- On a finite-dimensional vector space, `T` is group invertible iff `ker (T ^ 2) = ker T`. -/
theorem isGroupInvertible_iff_ker_sq_eq {T : Module.End K V} :
    IsGroupInvertible T ↔ LinearMap.ker (T ^ 2) = LinearMap.ker T :=
  (isGroupInvertible_tfae T).out 1 4

end RobertTheorem

end Module.End

namespace LinearMap

section NormalOperators

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V]

/-- For a normal linear operator `T` on a finite-dimensional inner product space,
`ker (adjoint T) = ker T`. -/
theorem ker_adjoint_eq_ker_of_isStarNormal {T : V →ₗ[𝕜] V} (hT : IsStarNormal T) :
    LinearMap.ker (LinearMap.adjoint T) = LinearMap.ker T := by
  have hcomm : T ∘ₗ LinearMap.adjoint T = LinearMap.adjoint T ∘ₗ T := by
    simpa only [LinearMap.star_eq_adjoint, Module.End.mul_eq_comp] using hT.star_comm_self.symm.eq
  calc LinearMap.ker (LinearMap.adjoint T)
    _ = LinearMap.ker (T ∘ₗ LinearMap.adjoint T) := (LinearMap.ker_self_comp_adjoint T).symm
    _ = LinearMap.ker (LinearMap.adjoint T ∘ₗ T) := congrArg LinearMap.ker hcomm
    _ = LinearMap.ker T := LinearMap.ker_adjoint_comp_self T

/-- For a normal linear operator `T` on a finite-dimensional inner product space,
`range (adjoint T) = range T`. -/
theorem range_adjoint_eq_range_of_isStarNormal {T : V →ₗ[𝕜] V} (hT : IsStarNormal T) :
    LinearMap.range (LinearMap.adjoint T) = LinearMap.range T := by
  have hcomm : LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T := by
    simpa only [LinearMap.star_eq_adjoint, Module.End.mul_eq_comp] using hT.star_comm_self.eq
  calc LinearMap.range (LinearMap.adjoint T)
    _ = LinearMap.range (LinearMap.adjoint T ∘ₗ T) := (LinearMap.range_adjoint_comp_self T).symm
    _ = LinearMap.range (T ∘ₗ LinearMap.adjoint T) := congrArg LinearMap.range hcomm
    _ = LinearMap.range T := LinearMap.range_self_comp_adjoint T

/-- For a normal linear operator `T` on a finite-dimensional inner product space, `range T` and
`ker T` are complementary subspaces. -/
theorem isCompl_range_ker_of_isStarNormal {T : V →ₗ[𝕜] V} (hT : IsStarNormal T) :
    IsCompl (LinearMap.range T) (LinearMap.ker T) := by
  have _hc : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  have horth : (LinearMap.range T)ᗮ = LinearMap.ker T :=
    (LinearMap.orthogonal_range T).trans (ker_adjoint_eq_ker_of_isStarNormal hT)
  exact horth ▸ (LinearMap.range T).isCompl_orthogonal

/-- Reversed-order complementarity `IsCompl (ker T) (range T)` for a normal linear operator `T` on
a finite-dimensional inner product space. -/
theorem isCompl_ker_range_of_isStarNormal {T : V →ₗ[𝕜] V} (hT : IsStarNormal T) :
    IsCompl (LinearMap.ker T) (LinearMap.range T) :=
  (isCompl_range_ker_of_isStarNormal hT).symm

/-- Every normal linear operator on a finite-dimensional inner product space is group invertible. -/
theorem isGroupInvertible_of_isStarNormal {T : V →ₗ[𝕜] V} (hT : IsStarNormal T) :
    IsGroupInvertible T :=
  Module.End.isGroupInvertible_iff_isCompl_ker_range.mpr (isCompl_ker_range_of_isStarNormal hT)

/-- Every self-adjoint linear operator (`adjoint T = T`) on a finite-dimensional inner product
space is normal. -/
theorem isStarNormal_of_adjoint_eq_self {T : V →ₗ[𝕜] V} (hT : LinearMap.adjoint T = T) :
    IsStarNormal T :=
  ⟨by rw [Commute, SemiconjBy, LinearMap.star_eq_adjoint, hT]⟩

/-- Every self-adjoint linear operator (`adjoint T = T`) on a finite-dimensional inner product
space is group invertible. -/
theorem isGroupInvertible_of_adjoint_eq_self {T : V →ₗ[𝕜] V} (hT : LinearMap.adjoint T = T) :
    IsGroupInvertible T :=
  isGroupInvertible_of_isStarNormal (isStarNormal_of_adjoint_eq_self hT)

/-- Every skew-adjoint linear operator (`adjoint T = -T`) on a finite-dimensional inner product
space is normal. -/
theorem isStarNormal_of_adjoint_eq_neg_self {T : V →ₗ[𝕜] V} (hT : LinearMap.adjoint T = -T) :
    IsStarNormal T :=
  ⟨by rw [Commute, SemiconjBy, LinearMap.star_eq_adjoint, hT, neg_mul, mul_neg]⟩

/-- Every skew-adjoint linear operator (`adjoint T = -T`) on a finite-dimensional inner product
space is group invertible. -/
theorem isGroupInvertible_of_adjoint_eq_neg_self {T : V →ₗ[𝕜] V}
    (hT : LinearMap.adjoint T = -T) :
    IsGroupInvertible T :=
  isGroupInvertible_of_isStarNormal (isStarNormal_of_adjoint_eq_neg_self hT)

end NormalOperators

end LinearMap

namespace Module.End

section GeneralizedPotentDef

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- A linear endomorphism `T : Module.End R V` is **generalized $k$-potent** if `2 ≤ k` and there
exists a scalar `α : R` such that `T ^ k = α • T`. -/
def IsGeneralizedPotent (T : Module.End R V) (k : ℕ) : Prop :=
  2 ≤ k ∧ ∃ α : R, T ^ k = α • T

/-- Definitional expansion of `Module.End.IsGeneralizedPotent`. -/
theorem isGeneralizedPotent_def (T : Module.End R V) (k : ℕ) :
    IsGeneralizedPotent T k ↔ 2 ≤ k ∧ ∃ α : R, T ^ k = α • T :=
  Iff.rfl

@[simp, grind =] theorem isGeneralizedPotent_iff {T : Module.End R V} {k : ℕ} :
    IsGeneralizedPotent T k ↔ 2 ≤ k ∧ ∃ α : R, T ^ k = α • T :=
  Iff.rfl

end GeneralizedPotentDef

section GeneralizedPotentField

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma pow_add_pred_of_pow_eq_smul {T : Module.End K V} {k m : ℕ} {α : K}
    (hk : 2 ≤ k) (hm : 1 ≤ m) (hpow : T ^ k = α • T) :
    T ^ (m + (k - 1)) = α • T ^ m := by
  have hexp : m + (k - 1) = (m - 1) + k := by omega
  have hm1 : (m - 1) + 1 = m := by omega
  rw [hexp, pow_add, hpow, mul_smul_comm, ← pow_succ, hm1]

/-- Explicit group inverse for a generalized $k$-potent endomorphism with nonzero scalar `α`:
if `2 ≤ k`, `T ^ k = α • T`, and `α ≠ 0`, then `(α ^ 2)⁻¹ • T ^ (2 * k - 3)` is the index-`1`
Drazin (group) inverse of `T`. -/
theorem isDrazinInverseOf_one_of_pow_eq_smul_of_ne_zero {T : Module.End K V} {k : ℕ} {α : K}
    (hk : 2 ≤ k) (hpow : T ^ k = α • T) (hα : α ≠ 0) :
    IsDrazinInverseOf T ((α ^ 2)⁻¹ • T ^ (2 * k - 3)) 1 := by
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  rw [isDrazinInverseOf_one_iff_mul_and_comm]
  refine ⟨?_, ?_, ((Commute.refl T).pow_right (2 * k - 3)).smul_right (α ^ 2)⁻¹⟩
  · have hexp : 1 + (2 * k - 3) + 1 = k + (k - 1) := by omega
    calc T * ((α ^ 2)⁻¹ • T ^ (2 * k - 3)) * T
      _ = (α ^ 2)⁻¹ • (T ^ 1 * T ^ (2 * k - 3) * T ^ 1) := by
          simp only [pow_one, mul_smul_comm, smul_mul_assoc]
      _ = (α ^ 2)⁻¹ • T ^ (k + (k - 1)) := by rw [← pow_add, ← pow_add, hexp]
      _ = (α ^ 2)⁻¹ • (α ^ 2 • T) := by
          rw [pow_add_pred_of_pow_eq_smul hk (by omega) hpow, hpow]
          simp only [smul_smul]; congr 1; ring
      _ = T := inv_smul_smul₀ hα2 T
  · have hexp : (2 * k - 3) + 1 + (2 * k - 3) = ((2 * k - 3) + (k - 1)) + (k - 1) := by omega
    calc ((α ^ 2)⁻¹ • T ^ (2 * k - 3)) * T * ((α ^ 2)⁻¹ • T ^ (2 * k - 3))
      _ = ((α ^ 2)⁻¹ * (α ^ 2)⁻¹) • (T ^ (2 * k - 3) * T ^ 1 * T ^ (2 * k - 3)) := by
          simp only [pow_one, smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = ((α ^ 2)⁻¹ * (α ^ 2)⁻¹) • T ^ (((2 * k - 3) + (k - 1)) + (k - 1)) := by
          rw [← pow_add, ← pow_add, hexp]
      _ = (α ^ 2)⁻¹ • T ^ (2 * k - 3) := by
          rw [pow_add_pred_of_pow_eq_smul hk (by omega) hpow,
            pow_add_pred_of_pow_eq_smul hk (by omega) hpow]
          simp only [smul_smul]; congr 1; field_simp

/-- **Repaired group invertibility for generalized $k$-potent operators**: if `2 ≤ k`,
`T ^ k = α • T`, and `α ≠ 0`, then `T` is group invertible. -/
theorem isGroupInvertible_of_pow_eq_smul_of_ne_zero {T : Module.End K V} {k : ℕ} {α : K}
    (hk : 2 ≤ k) (hpow : T ^ k = α • T) (hα : α ≠ 0) :
    IsGroupInvertible T :=
  ⟨(α ^ 2)⁻¹ • T ^ (2 * k - 3), isDrazinInverseOf_one_of_pow_eq_smul_of_ne_zero hk hpow hα⟩

/-- Group inverse formula for a generalized $k$-potent operator with nonzero scalar `α`: when
`2 ≤ k`, `T ^ k = α • T`, and `α ≠ 0`, `drazinInverse T = (α ^ 2)⁻¹ • T ^ (2 * k - 3)`. -/
theorem drazinInverse_of_pow_eq_smul_of_ne_zero {T : Module.End K V} {k : ℕ} {α : K}
    (hk : 2 ≤ k) (hpow : T ^ k = α • T) (hα : α ≠ 0) :
    drazinInverse T = (α ^ 2)⁻¹ • T ^ (2 * k - 3) :=
  (isDrazinInverseOf_one_of_pow_eq_smul_of_ne_zero hk hpow hα).eq_drazinInverse.symm

/-- **Sharp characterization of group invertibility for generalized $k$-potent operators**:
when `2 ≤ k` and `T ^ k = α • T`, `T` is group invertible if and only if `α ≠ 0 ∨ T = 0`. -/
theorem isGroupInvertible_iff_of_pow_eq_smul {T : Module.End K V} {k : ℕ} {α : K}
    (hk : 2 ≤ k) (hpow : T ^ k = α • T) :
    IsGroupInvertible T ↔ α ≠ 0 ∨ T = 0 := by
  constructor
  · intro hG
    by_cases hα : α = 0
    · right
      have hnil : IsNilpotent T := ⟨k, by simpa [hα] using hpow⟩
      rcases isGroupInvertible_iff_exists_mul_and_comm.mp hG with ⟨L, hTLT, hLTL, hcomm⟩
      have hL : L = 0 := (eq_drazinInverse_of_group_inverse hTLT hLTL hcomm).trans
        (drazinInverse_of_isNilpotent hnil)
      rw [hL, mul_zero, zero_mul] at hTLT
      exact hTLT.symm
    · exact .inl hα
  · rintro (hα | rfl)
    · exact isGroupInvertible_of_pow_eq_smul_of_ne_zero hk hpow hα
    · exact IsIdempotentElem.zero.isGroupInvertible

end GeneralizedPotentField

end Module.End

namespace Matrix.SymmFrobenius

open _root_.Matrix _root_.Matrix.SymmFrobenius

/-- Concrete `n = 2` counterexample on `Matrix.SymmFrobenius (Fin 2)` showing that a nonzero
generalized `2`-potent operator (`T ^ 2 = 0 • T` with `α = 0`) fails to be group invertible:
`T X = (X.toMatrix 0 1) • symmSingle 0 0` satisfies `IsGeneralizedPotent T 2`, `T ≠ 0`, and
`¬ IsGroupInvertible T`. -/
theorem exists_isGeneralizedPotent_not_isGroupInvertible_fin_two :
    ∃ T : Module.End ℝ (SymmFrobenius (Fin 2)),
      Module.End.IsGeneralizedPotent T 2 ∧ T ≠ 0 ∧ ¬ IsGroupInvertible T := by
  let T : Module.End ℝ (SymmFrobenius (Fin 2)) :=
    { toFun X := (X.toMatrix 0 1) • symmSingle 0 0
      map_add' X Y := by simp [add_smul]
      map_smul' r X := by simp [mul_smul] }
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    have happ : T (symmSingle 0 1) = 0 := LinearMap.congr_fun h0 (symmSingle 0 1)
    change ((symmSingle (0 : Fin 2) 1).toMatrix 0 1) • symmSingle 0 0 = 0 at happ
    rw [toMatrix_symmSingle_apply_left, one_smul] at happ
    exact symmSingle_ne_zero 0 0 happ
  have hT_sq : T ^ 2 = (0 : ℝ) • T := by
    ext X i j
    have h01 : (symmSingle (0 : Fin 2) 0).toMatrix 0 1 = 0 :=
      toMatrix_symmSingle_apply_of_ne (.inr one_ne_zero) (.inr one_ne_zero)
    simp [T, sq, h01]
  refine ⟨T, ⟨le_rfl, 0, hT_sq⟩, hT_ne, ?_⟩
  rw [Module.End.isGroupInvertible_iff_of_pow_eq_smul le_rfl hT_sq]
  rintro (h0 | hT0)
  · exact h0 rfl
  · exact hT_ne hT0

end Matrix.SymmFrobenius

end Papers.arxiv_2305_04932
