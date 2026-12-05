module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, "From DK-STP to Non-square
   General Linear Algebras and General Linear Groups", arXiv:2305.19794 (v1),
   https://arxiv.org/abs/2305.19794. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2305_19794.AlgebraicLaws
public import Papers.arxiv_2305_19794.BlockBridge
public import Papers.arxiv_2305_19794.DkDynamics
public import Papers.arxiv_2305_19794.GeneralLinearAlgebra
public import TauCeti.Analysis.Matrix.Normed
import PaperLib.Analysis.Matrix.RealExponential
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Non-Square Circle Monoid, Unit Manifold, Exponential Map, and General Linear Group

Formalizes Section 7.1 (labeled Section 9 in `DKSTP-2.tex`,
lines 2350–2581) of Daizhan Cheng, *From DK-STP to Non-square General Linear Algebras and General
Linear Groups*, `arXiv:2305.19794v1`, under standard Lean axioms.

## Main declarations

* `CircleMonoid`: the non-square circle monoid `g_{m×n}` under `A ∘ B = A + B + A ⋉ B` with
  identity `0`.
* `isUnit_circleMonoid_iff`, `invSystemMatrix`, `isUnit_circleMonoid_iff_existsUnique_invSystem`,
  `colStackEquiv_circleInv_eq_normal`: Jacobson unit criterion, linear-system characterization,
  and repaired normal equation for circle inverses.
* `CircleUnits`: the open unit manifold `M^0_{m×n}`.
* `circleExp`, `one_add_sqRestrict_circleExp`, `circleExp_add_smul`: the circle exponential
  `E_0` and its one-parameter subgroup law (`(9.9)`–`(9.11)`).
* `prop_9_7_not_pathConnected_component_witness`, `prop_9_8_range_circleExp_not_subgroup_witness`,
  `eq_9_14_finite_sum_erratum_witness`, `remark_9_5_sign_erratum_witness`: explicit counterexamples
  for the published errata in `r9.5`, `p9.7`, `p9.8`, and `p9.9`(ii).
-/

public section

namespace Papers.arxiv_2305_19794

open Matrix
open PaperLib.Matrix
open scoped Topology

section SqRestrictHelpers
variable {m n q : ℕ} {R : Type*}

@[simp, grind =] theorem sqRestrict_zero [Semiring R] :
    sqRestrict (0 : Matrix (Fin m) (Fin n) R) = 0 := by
  rw [sqRestrict_def, Matrix.zero_mul]

@[simp, grind =] theorem sqRestrict_add [Semiring R] (A B : Matrix (Fin m) (Fin n) R) :
    sqRestrict (A + B) = sqRestrict A + sqRestrict B := by
  rw [sqRestrict_def, sqRestrict_def, sqRestrict_def, Matrix.add_mul]

@[simp, grind =] theorem sqRestrict_neg [Ring R] (A : Matrix (Fin m) (Fin n) R) :
    sqRestrict (-A) = -sqRestrict A := by
  rw [sqRestrict_def, sqRestrict_def, Matrix.neg_mul]

@[simp, grind =] theorem sqRestrict_sub [Ring R] (A B : Matrix (Fin m) (Fin n) R) :
    sqRestrict (A - B) = sqRestrict A - sqRestrict B := by
  rw [sqRestrict_def, sqRestrict_def, sqRestrict_def, Matrix.sub_mul]

@[simp, grind =] theorem sqRestrict_smul {S : Type*} [Monoid S] [Semiring R]
    [DistribMulAction S R] [IsScalarTower S R R] (c : S) (A : Matrix (Fin m) (Fin n) R) :
    sqRestrict (c • A) = c • sqRestrict A := by
  rw [sqRestrict_def, sqRestrict_def, Matrix.smul_mul]

@[simp, grind =] theorem sqRestrict_self [CommSemiring R] [NeZero n]
    (A : Matrix (Fin n) (Fin n) R) : sqRestrict A = A := by
  rw [sqRestrict_def, bridgeLeft_self, Matrix.mul_one]

theorem dkStp_eq_sqRestrict_mul [CommSemiring R] (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin m) (Fin q) R) : dkStp A B = sqRestrict A * B := by
  rw [dkStp_eq_mul_bridgeLeft_mul, sqRestrict_def, Matrix.mul_assoc]

end SqRestrictHelpers

/-! ### 1. Circle multiplication and the monoid `g_{m×n}` -/

section CircleMonoidSec

/-- Circle multiplication `A ∘ B = A + B + A ⋉ B` on `m × n` matrices. -/
def circleMul {m n : ℕ} {R : Type*} [Semiring R]
    (A B : Matrix (Fin m) (Fin n) R) : Matrix (Fin m) (Fin n) R :=
  A + B + dkStp A B

/-- Definitional expansion of `circleMul`. -/
theorem circleMul_def {m n : ℕ} {R : Type*} [Semiring R]
    (A B : Matrix (Fin m) (Fin n) R) : circleMul A B = A + B + dkStp A B := by rfl

@[simp, grind =] theorem circleMul_zero {m n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin m) (Fin n) R) : circleMul A 0 = A := by
  simp [circleMul_def, dkStp_zero_right]

@[simp, grind =] theorem zero_circleMul {m n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin m) (Fin n) R) : circleMul 0 A = A := by
  simp [circleMul_def, dkStp_zero_left]

theorem circleMul_assoc {m n : ℕ} {R : Type*} [CommSemiring R]
    (A B C : Matrix (Fin m) (Fin n) R) :
    circleMul (circleMul A B) C = circleMul A (circleMul B C) := by
  simp only [circleMul_def, dkStp_add_left, dkStp_add_right, dkStp_assoc]
  abel

theorem one_add_sqRestrict_circleMul {m n : ℕ} {R : Type*} [CommSemiring R]
    (A B : Matrix (Fin m) (Fin n) R) :
    1 + sqRestrict (circleMul A B) = (1 + sqRestrict A) * (1 + sqRestrict B) := by
  simp only [circleMul_def, sqRestrict_add, sqRestrict_dkStp]
  noncomm_ring

/-- The non-square circle monoid `(M_{m×n}(R), ∘)` with identity `0`. -/
@[ext] structure CircleMonoid (m n : ℕ) (R : Type*) where
  /-- Underlying `m × n` matrix. -/
  toMatrix : Matrix (Fin m) (Fin n) R

instance {m n : ℕ} {R : Type*} [CommSemiring R] : Monoid (CircleMonoid m n R) where
  one := ⟨0⟩
  mul A B := ⟨circleMul A.toMatrix B.toMatrix⟩
  mul_assoc _ _ _ := CircleMonoid.ext (circleMul_assoc _ _ _)
  one_mul _ := CircleMonoid.ext (zero_circleMul _)
  mul_one _ := CircleMonoid.ext (circleMul_zero _)

@[simp, grind =] theorem CircleMonoid.toMatrix_one {m n : ℕ} {R : Type*} [CommSemiring R] :
    (1 : CircleMonoid m n R).toMatrix = 0 := by rfl

@[simp, grind =] theorem CircleMonoid.toMatrix_mul {m n : ℕ} {R : Type*} [CommSemiring R]
    (A B : CircleMonoid m n R) : (A * B).toMatrix = circleMul A.toMatrix B.toMatrix := by rfl

/-- Monoid homomorphism `A ↦ I_m + \Pi_A` from `CircleMonoid m n R` to `M_m(R)`. -/
def CircleMonoid.toSqRestrictHom {m n : ℕ} {R : Type*} [CommSemiring R] :
    CircleMonoid m n R →* Matrix (Fin m) (Fin m) R where
  toFun A := 1 + sqRestrict A.toMatrix
  map_one' := by simp [sqRestrict_zero]
  map_mul' _ _ := one_add_sqRestrict_circleMul _ _

@[simp, grind =] theorem CircleMonoid.toSqRestrictHom_apply {m n : ℕ} {R : Type*} [CommSemiring R]
    (A : CircleMonoid m n R) :
    CircleMonoid.toSqRestrictHom A = 1 + sqRestrict A.toMatrix := by rfl

/-- Square-case monoid isomorphism `CircleMonoid n n R ≃* Matrix (Fin n) (Fin n) R`,
`A ↦ 1 + A` (`n ≠ 0`). -/
def CircleMonoid.equivSquareMatrix {n : ℕ} [NeZero n] {R : Type*} [CommRing R] :
    CircleMonoid n n R ≃* Matrix (Fin n) (Fin n) R where
  toFun A := 1 + A.toMatrix
  invFun M := ⟨M - 1⟩
  left_inv A := CircleMonoid.ext (add_sub_cancel_left 1 A.toMatrix)
  right_inv M := add_sub_cancel 1 M
  map_mul' A B := by
    simpa [sqRestrict_self] using
      (CircleMonoid.toSqRestrictHom (m := n) (n := n) (R := R)).map_mul A B

@[simp, grind =] theorem CircleMonoid.equivSquareMatrix_apply {n : ℕ} [NeZero n] {R : Type*}
    [CommRing R] (A : CircleMonoid n n R) :
    CircleMonoid.equivSquareMatrix A = 1 + A.toMatrix := by rfl

@[simp, grind =] theorem CircleMonoid.equivSquareMatrix_symm_apply {n : ℕ} [NeZero n] {R : Type*}
    [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    (CircleMonoid.equivSquareMatrix.symm M).toMatrix = M - 1 := by rfl

/-- Uniqueness of two-sided inverses in `CircleMonoid`. -/
theorem CircleMonoid.unique_inv {m n : ℕ} {R : Type*} [CommSemiring R]
    {A B C : CircleMonoid m n R} (hBA : B * A = 1) (hAC : A * C = 1) : B = C :=
  left_inv_eq_right_inv hBA hAC

end CircleMonoidSec

/-! ### 2. Jacobson unit criterion, inverse linear system, and normal equations -/

section InverseCriteria

/-- Explicit circle inverse `A^{∘ -1} = -(I_m + \Pi_A)^{-1} A` over a field `F`. -/
noncomputable def circleInv {m n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin m) (Fin n) F) : Matrix (Fin m) (Fin n) F :=
  -(1 + sqRestrict A)⁻¹ * A

theorem circleInv_def {m n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin m) (Fin n) F) : circleInv A = -(1 + sqRestrict A)⁻¹ * A := by rfl

theorem circleMul_circleInv_of_isUnit {m n : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin m) (Fin n) F} (h : IsUnit (1 + sqRestrict A)) :
    circleMul A (circleInv A) = 0 := by
  have hdet : IsUnit (1 + sqRestrict A).det := (Matrix.isUnit_iff_isUnit_det _).mp h
  have hmul : (1 + sqRestrict A) * (1 + sqRestrict A)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  rw [circleMul_def, circleInv_def, Matrix.neg_mul, dkStp_eq_sqRestrict_mul, Matrix.mul_neg,
    ← Matrix.mul_assoc]
  calc A + -((1 + sqRestrict A)⁻¹ * A) + -(sqRestrict A * (1 + sqRestrict A)⁻¹ * A)
      = (1 - (1 + sqRestrict A) * (1 + sqRestrict A)⁻¹) * A := by
        simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
        abel
    _ = ((1 : Matrix (Fin m) (Fin m) F) - 1) * A := by rw [hmul]
    _ = 0 := by simp

theorem circleInv_circleMul_of_isUnit {m n : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin m) (Fin n) F} (h : IsUnit (1 + sqRestrict A)) :
    circleMul (circleInv A) A = 0 := by
  have hdet : IsUnit (1 + sqRestrict A).det := (Matrix.isUnit_iff_isUnit_det _).mp h
  have hmul : (1 + sqRestrict A)⁻¹ * (1 + sqRestrict A) = 1 := Matrix.nonsing_inv_mul _ hdet
  rw [circleMul_def, circleInv_def, Matrix.neg_mul, dkStp_eq_mul_bridgeLeft_mul]
  have hassoc : -((1 + sqRestrict A)⁻¹ * A) * bridgeLeft n m F * A =
      -((1 + sqRestrict A)⁻¹ * (sqRestrict A * A)) := by
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc ((1 + sqRestrict A)⁻¹) A _,
      ← sqRestrict_def, Matrix.mul_assoc]
  rw [hassoc]
  calc -((1 + sqRestrict A)⁻¹ * A) + A + -((1 + sqRestrict A)⁻¹ * (sqRestrict A * A))
      = (1 - (1 + sqRestrict A)⁻¹ * (1 + sqRestrict A)) * A := by
        simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
          Matrix.mul_assoc]
        abel
    _ = ((1 : Matrix (Fin m) (Fin m) F) - 1) * A := by rw [hmul]
    _ = 0 := by simp

/-- Jacobson unit criterion in `CircleMonoid`: `A` is invertible iff `I_m + \Pi_A` is a unit. -/
theorem isUnit_circleMonoid_iff {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) :
    IsUnit (⟨A⟩ : CircleMonoid m n R) ↔ IsUnit (1 + sqRestrict A) := by
  constructor
  · intro h
    exact h.map CircleMonoid.toSqRestrictHom
  · rintro ⟨u, hu⟩
    let V : Matrix (Fin m) (Fin m) R := (u⁻¹ : (Matrix (Fin m) (Fin m) R)ˣ)
    let B : Matrix (Fin m) (Fin n) R := -(V * A)
    have hUV : (1 + sqRestrict A) * V = 1 := by simpa [V, hu] using u.mul_inv
    have hVU : V * (1 + sqRestrict A) = 1 := by simpa [V, hu] using u.inv_mul
    refine ⟨⟨⟨A⟩, ⟨B⟩, CircleMonoid.ext ?_, CircleMonoid.ext ?_⟩, rfl⟩
    · rw [CircleMonoid.toMatrix_mul, circleMul_def, dkStp_eq_sqRestrict_mul]
      calc A + -(V * A) + sqRestrict A * -(V * A)
          = (1 - (1 + sqRestrict A) * V) * A := by
            simp only [Matrix.mul_neg, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul,
              Matrix.mul_assoc]
            abel
        _ = ((1 : Matrix (Fin m) (Fin m) R) - 1) * A := by rw [hUV]
        _ = 0 := by simp
    · rw [CircleMonoid.toMatrix_mul, circleMul_def, dkStp_eq_mul_bridgeLeft_mul]
      have hassoc : -(V * A) * bridgeLeft n m R * A = -(V * (sqRestrict A * A)) := by
        rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc V A _, ← sqRestrict_def,
          Matrix.mul_assoc]
      rw [hassoc]
      calc -(V * A) + A + -(V * (sqRestrict A * A))
          = (1 - V * (1 + sqRestrict A)) * A := by
            simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
              Matrix.mul_assoc]
            abel
        _ = ((1 : Matrix (Fin m) (Fin m) R) - 1) * A := by rw [hVU]
        _ = 0 := by simp

theorem isUnit_circleMonoid_iff_det_ne_zero {m n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin m) (Fin n) F) :
    IsUnit (⟨A⟩ : CircleMonoid m n F) ↔ (1 + sqRestrict A).det ≠ 0 := by
  rw [isUnit_circleMonoid_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Coefficient matrix `E_{m×n}(A)` of the linear system `(9.5)` determining `A^{∘ -1}`. -/
def invSystemMatrix {m n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin (n * m) ⊕ Fin (n * m)) (Fin (n * m)) R :=
  Matrix.fromRows (kroneckerReindex (1 : Matrix (Fin n) (Fin n) R) (sqRestrict A) + 1)
    (adMatrix A)

theorem invSystemMatrix_mulVec_colStack {m n : ℕ} {R : Type*} [CommRing R]
    (A X : Matrix (Fin m) (Fin n) R) :
    invSystemMatrix A *ᵥ colStackEquiv m n R X =
      Sum.elim (colStackEquiv m n R (dkStp A X + X))
        (colStackEquiv m n R (dkStp A X - dkStp X A)) := by
  rw [invSystemMatrix, Matrix.fromRows_mulVec]
  congr 1
  · rw [Matrix.add_mulVec, Matrix.one_mulVec, ← colStackEquiv_mul_left (sqRestrict A) X,
      ← dkStp_eq_sqRestrict_mul, map_add]
  · exact (colStack_ad_eq (⟨A⟩ : NonSquareLieAlgebra m n R) ⟨X⟩).symm

/-- Linear-system characterization of two-sided circle inverses (`(9.5)`). -/
theorem invSystemMatrix_mulVec_eq_iff {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) (x : Fin (n * m) → R) :
    invSystemMatrix A *ᵥ x = Sum.elim (-colStackEquiv m n R A) 0 ↔
      let Y : Matrix (Fin m) (Fin n) R := (colStackEquiv m n R).symm x
      (⟨A⟩ : CircleMonoid m n R) * ⟨Y⟩ = 1 ∧ (⟨Y⟩ : CircleMonoid m n R) * ⟨A⟩ = 1 := by
  let Y : Matrix (Fin m) (Fin n) R := (colStackEquiv m n R).symm x
  have hx : x = colStackEquiv m n R Y := ((colStackEquiv m n R).apply_symm_apply x).symm
  constructor
  · intro hy
    rw [hx, invSystemMatrix_mulVec_colStack] at hy
    have htop : colStackEquiv m n R (dkStp A Y + Y) = -colStackEquiv m n R A :=
      funext fun i ↦ congrFun hy (Sum.inl i)
    have hbot : colStackEquiv m n R (dkStp A Y - dkStp Y A) = 0 :=
      funext fun i ↦ congrFun hy (Sum.inr i)
    rw [← map_neg] at htop
    rw [← (colStackEquiv m n R).map_zero] at hbot
    have htop' : dkStp A Y + Y = -A := (colStackEquiv m n R).injective htop
    have hbot' : dkStp A Y - dkStp Y A = 0 := (colStackEquiv m n R).injective hbot
    have h1 : A + Y + dkStp A Y = 0 := by
      have := congrArg (A + ·) htop'
      simpa [add_assoc, add_comm] using this
    have h2 : Y + A + dkStp Y A = 0 := by
      have hcomm : dkStp A Y = dkStp Y A := sub_eq_zero.mp hbot'
      rw [← hcomm, add_comm Y A]
      exact h1
    exact ⟨CircleMonoid.ext h1, CircleMonoid.ext h2⟩
  · rintro ⟨h1, h2⟩
    have h1m : A + Y + dkStp A Y = 0 := congrArg CircleMonoid.toMatrix h1
    have h2m : Y + A + dkStp Y A = 0 := congrArg CircleMonoid.toMatrix h2
    have htop : dkStp A Y + Y = -A :=
      eq_neg_of_add_eq_zero_left (by simpa [add_assoc, add_comm] using h1m)
    have hbot : dkStp A Y - dkStp Y A = 0 := by
      apply sub_eq_zero.mpr
      have h1' : dkStp A Y = -(A + Y) :=
        eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using h1m)
      have h2' : dkStp Y A = -(A + Y) :=
        eq_neg_of_add_eq_zero_right (by simpa [add_assoc, add_comm A Y] using h2m)
      exact h1'.trans h2'.symm
    rw [hx, invSystemMatrix_mulVec_colStack, htop, hbot, map_neg, map_zero]

/-- Linear-system characterization of circle invertibility (`\label{p9.4}`(i)):
`A` is invertible in `CircleMonoid m n R` iff `(9.5)` has a unique solution `x`. -/
theorem isUnit_circleMonoid_iff_existsUnique_invSystem {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) :
    IsUnit (⟨A⟩ : CircleMonoid m n R) ↔
      ∃! x : Fin (n * m) → R,
        invSystemMatrix A *ᵥ x = Sum.elim (-colStackEquiv m n R A) 0 := by
  constructor
  · rintro ⟨u, hu⟩
    have hA : (⟨A⟩ : CircleMonoid m n R) = u := hu.symm
    let B : CircleMonoid m n R := ((u⁻¹ : (CircleMonoid m n R)ˣ) : CircleMonoid m n R)
    refine ⟨colStackEquiv m n R B.toMatrix, ?_, ?_⟩
    · dsimp only
      rw [invSystemMatrix_mulVec_eq_iff]
      simp only [LinearEquiv.symm_apply_apply]
      change (⟨A⟩ : CircleMonoid m n R) * B = 1 ∧ B * ⟨A⟩ = 1
      exact ⟨by simp [B, hA], by simp [B, hA]⟩
    · intro y hy
      rw [invSystemMatrix_mulVec_eq_iff] at hy
      have hYB : (⟨(colStackEquiv m n R).symm y⟩ : CircleMonoid m n R) = B :=
        CircleMonoid.unique_inv hy.2 (by simp [B, hA])
      have hmat : (colStackEquiv m n R).symm y = B.toMatrix :=
        congrArg CircleMonoid.toMatrix hYB
      simpa [hmat] using ((colStackEquiv m n R).apply_symm_apply y).symm
  · rintro ⟨x, hx, -⟩
    rw [invSystemMatrix_mulVec_eq_iff] at hx
    exact ⟨⟨⟨A⟩, ⟨(colStackEquiv m n R).symm x⟩, hx.1, hx.2⟩, rfl⟩

/-- Explicit solution recovery `(9.6)` (`\label{p9.4}`(ii)): any solution `x` to `(9.5)` over a
field `F` equals `V_c(A^{∘ -1})`. -/
theorem colStackEquiv_circleInv_eq_of_invSystem {m n : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin m) (Fin n) F} {x : Fin (n * m) → F}
    (hx : invSystemMatrix A *ᵥ x = Sum.elim (-colStackEquiv m n F A) 0) :
    colStackEquiv m n F (circleInv A) = x := by
  have hinv := (invSystemMatrix_mulVec_eq_iff A x).mp hx
  have hu : IsUnit (1 + sqRestrict A) :=
    (isUnit_circleMonoid_iff A).mp ⟨⟨⟨A⟩, ⟨(colStackEquiv m n F).symm x⟩, hinv.1, hinv.2⟩, rfl⟩
  have hci : (⟨circleInv A⟩ : CircleMonoid m n F) * ⟨A⟩ = 1 :=
    CircleMonoid.ext (circleInv_circleMul_of_isUnit hu)
  have heq : circleInv A = (colStackEquiv m n F).symm x :=
    congrArg CircleMonoid.toMatrix (CircleMonoid.unique_inv hci hinv.1)
  rw [heq, LinearEquiv.apply_symm_apply]

theorem invSystemMatrix_mulVec_eq_zero {m n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin m) (Fin n) R} (hA : IsUnit (⟨A⟩ : CircleMonoid m n R))
    {x : Fin (n * m) → R} (hx : invSystemMatrix A *ᵥ x = 0) : x = 0 := by
  obtain ⟨y, hy, huniq⟩ := (isUnit_circleMonoid_iff_existsUnique_invSystem A).mp hA
  have hyx : invSystemMatrix A *ᵥ (y + x) = Sum.elim (-colStackEquiv m n R A) 0 := by
    rw [Matrix.mulVec_add, hy, hx, add_zero]
  exact add_left_cancel ((huniq (y + x) hyx).trans (add_zero y).symm)

/-- Full column rank of `E_{m\times n}(A)` when `A` is circle-invertible. -/
theorem rank_invSystemMatrix {m n : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin m) (Fin n) F} (hA : IsUnit (⟨A⟩ : CircleMonoid m n F)) :
    (invSystemMatrix A).rank = n * m := by
  have hker : LinearMap.ker (invSystemMatrix A).mulVecLin = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun _ hx ↦ invSystemMatrix_mulVec_eq_zero hA hx
  have hrn := LinearMap.finrank_range_add_finrank_ker (invSystemMatrix A).mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  simpa [Matrix.rank] using hrn

/-- Converse rank criterion: `A` is circle-invertible over a field `F` iff
`\rank E_{m\times n}(A) = mn`. -/
theorem isUnit_circleMonoid_iff_rank_invSystemMatrix {m n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin m) (Fin n) F) :
    IsUnit (⟨A⟩ : CircleMonoid m n F) ↔ (invSystemMatrix A).rank = n * m := by
  refine ⟨rank_invSystemMatrix, fun hr ↦ ?_⟩
  by_contra hnu
  have hdet1 : (1 + A * bridgeLeft n m F).det = 0 := by
    have hnu' := hnu
    rw [isUnit_circleMonoid_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnu'
    simpa [sqRestrict_def] using hnu'
  have hdet2 : (1 + bridgeLeft n m F * A).det = 0 := by
    rwa [← Matrix.det_one_add_mul_comm]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet1
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet2
  let X : Matrix (Fin m) (Fin n) F := Matrix.of fun i j ↦ v i * w j
  have hXne : X ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw0
    intro h0
    have h0' := congrFun (congrFun h0 i₀) j₀
    exact mul_ne_zero hi₀ hj₀ (by simpa [X] using h0')
  have hv' : (A * bridgeLeft n m F) *ᵥ v = -v := by
    have h1 : v + (A * bridgeLeft n m F) *ᵥ v = 0 := by
      simpa [Matrix.add_mulVec, Matrix.one_mulVec] using hv
    exact eq_neg_of_add_eq_zero_right h1
  have hw' : w ᵥ* (bridgeLeft n m F * A) = -w := by
    have h1 : w + w ᵥ* (bridgeLeft n m F * A) = 0 := by
      simpa [Matrix.vecMul_add, Matrix.vecMul_one] using hw
    exact eq_neg_of_add_eq_zero_right h1
  have hdk1 : dkStp A X = -X := by
    ext i j
    rw [dkStp_eq_mul_bridgeLeft_mul, Matrix.mul_apply, Matrix.neg_apply]
    simp only [X, Matrix.of_apply]
    calc ∑ k : Fin m, (A * bridgeLeft n m F) i k * (v k * w j)
        = (∑ k : Fin m, (A * bridgeLeft n m F) i k * v k) * w j := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ((A * bridgeLeft n m F) *ᵥ v) i * w j := rfl
      _ = -v i * w j := by rw [hv', Pi.neg_apply]
      _ = -(v i * w j) := by ring
  have hdk2 : dkStp X A = -X := by
    ext i j
    rw [dkStp_eq_mul_bridgeLeft_mul, Matrix.mul_assoc, Matrix.mul_apply, Matrix.neg_apply]
    simp only [X, Matrix.of_apply]
    calc ∑ k : Fin n, v i * w k * (bridgeLeft n m F * A) k j
        = v i * ∑ k : Fin n, w k * (bridgeLeft n m F * A) k j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = v i * (w ᵥ* (bridgeLeft n m F * A)) j := rfl
      _ = v i * -w j := by rw [hw', Pi.neg_apply]
      _ = -(v i * w j) := by ring
  have hker_mem : colStackEquiv m n F X ∈ LinearMap.ker (invSystemMatrix A).mulVecLin := by
    change invSystemMatrix A *ᵥ colStackEquiv m n F X = 0
    rw [invSystemMatrix_mulVec_colStack, hdk1, hdk2, neg_add_cancel, sub_self, map_zero]
    ext k; cases k <;> rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker (invSystemMatrix A).mulVecLin
  change (invSystemMatrix A).rank +
      Module.finrank F (LinearMap.ker (invSystemMatrix A).mulVecLin) =
    Module.finrank F (Fin (n * m) → F) at hrn
  rw [hr, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  have hker0 : LinearMap.ker (invSystemMatrix A).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  rw [hker0, Submodule.mem_bot, (colStackEquiv m n F).map_eq_zero_iff] at hker_mem
  exact hXne hker_mem

/-- Positive definiteness of `E_{m\times n}(A)^T E_{m\times n}(A)` over `ℝ` when `A` is
circle-invertible. -/
theorem posDef_invSystemMatrix_transpose_mul {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsUnit (⟨A⟩ : CircleMonoid m n ℝ)) :
    ((invSystemMatrix A)ᵀ * invSystemMatrix A).PosDef := by
  have hsym : ((invSystemMatrix A)ᵀ * invSystemMatrix A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hne : invSystemMatrix A *ᵥ x ≠ 0 := fun h0 ↦
    hx (invSystemMatrix_mulVec_eq_zero hA h0)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩

/-- Invertibility of normal matrix `E_{m\times n}(A)^T E_{m\times n}(A)` when `A` is
circle-invertible. -/
theorem isUnit_invSystemMatrix_transpose_mul {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsUnit (⟨A⟩ : CircleMonoid m n ℝ)) :
    IsUnit ((invSystemMatrix A)ᵀ * invSystemMatrix A) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (posDef_invSystemMatrix_transpose_mul hA).det_pos.ne')

/-- Repaired normal equation (`(9.7)` in `\label{r9.5}`): restoring the minus sign on `-V_c(A)`
gives `V_c(A^{∘ -1}) = (E^T E)^{-1} E^T [-V_c(A); 0]`. -/
theorem colStackEquiv_circleInv_eq_normal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsUnit (⟨A⟩ : CircleMonoid m n ℝ)) :
    colStackEquiv m n ℝ (circleInv A) =
      ((invSystemMatrix A)ᵀ * invSystemMatrix A)⁻¹ *ᵥ
        ((invSystemMatrix A)ᵀ *ᵥ Sum.elim (-colStackEquiv m n ℝ A) 0) := by
  have hu : IsUnit (1 + sqRestrict A) := (isUnit_circleMonoid_iff A).mp hA
  have hinv : (⟨A⟩ : CircleMonoid m n ℝ) * ⟨circleInv A⟩ = 1 ∧
      (⟨circleInv A⟩ : CircleMonoid m n ℝ) * ⟨A⟩ = 1 :=
    ⟨CircleMonoid.ext (circleMul_circleInv_of_isUnit hu),
      CircleMonoid.ext (circleInv_circleMul_of_isUnit hu)⟩
  have hsys : invSystemMatrix A *ᵥ colStackEquiv m n ℝ (circleInv A) =
      Sum.elim (-colStackEquiv m n ℝ A) 0 := by
    rw [invSystemMatrix_mulVec_eq_iff, LinearEquiv.symm_apply_apply]
    exact hinv
  have hdet : IsUnit ((invSystemMatrix A)ᵀ * invSystemMatrix A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_invSystemMatrix_transpose_mul hA)
  calc colStackEquiv m n ℝ (circleInv A)
      = 1 *ᵥ colStackEquiv m n ℝ (circleInv A) := (Matrix.one_mulVec _).symm
    _ = (((invSystemMatrix A)ᵀ * invSystemMatrix A)⁻¹ *
          ((invSystemMatrix A)ᵀ * invSystemMatrix A)) *ᵥ colStackEquiv m n ℝ (circleInv A) := by
        rw [Matrix.nonsing_inv_mul _ hdet]
    _ = ((invSystemMatrix A)ᵀ * invSystemMatrix A)⁻¹ *ᵥ
          ((invSystemMatrix A)ᵀ *ᵥ (invSystemMatrix A *ᵥ colStackEquiv m n ℝ (circleInv A))) := by
        simp only [Matrix.mulVec_mulVec]
    _ = ((invSystemMatrix A)ᵀ * invSystemMatrix A)⁻¹ *ᵥ
          ((invSystemMatrix A)ᵀ *ᵥ Sum.elim (-colStackEquiv m n ℝ A) 0) := by
        rw [hsys]

/-- Erratum witness for `\label{r9.5}` (`(9.7)`): the published unsigned formula with `V_c(A)` on
the right-hand side disagrees with `V_c(A^{∘ -1})` at `m = n = 1, A = !![(1 : ℝ)]`. -/
theorem remark_9_5_sign_erratum_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    IsUnit (⟨A⟩ : CircleMonoid 1 1 ℝ) ∧
      colStackEquiv 1 1 ℝ (circleInv A) = ![-((1 / 2 : ℝ))] ∧
      ((invSystemMatrix A)ᵀ * invSystemMatrix A)⁻¹ *ᵥ
          ((invSystemMatrix A)ᵀ *ᵥ Sum.elim (colStackEquiv 1 1 ℝ A) 0) = ![(1 / 2 : ℝ)] ∧
      ((invSystemMatrix A)ᵀ * invSystemMatrix A)⁻¹ *ᵥ
          ((invSystemMatrix A)ᵀ *ᵥ Sum.elim (colStackEquiv 1 1 ℝ A) 0) ≠
        colStackEquiv 1 1 ℝ (circleInv A) := by
  intro A
  have hpi : sqRestrict A = !![(1 : ℝ)] := by
    rw [sqRestrict_def, bridgeLeft_self 1 ℝ, Matrix.mul_one]
  have h1pi : (1 + sqRestrict A : Matrix (Fin 1) (Fin 1) ℝ) = !![(2 : ℝ)] := by
    rw [hpi]; ext i j; fin_cases i; fin_cases j; norm_num
  have hu : IsUnit (1 + sqRestrict A) := by
    rw [Matrix.isUnit_iff_isUnit_det, h1pi, Matrix.det_fin_one]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hA : IsUnit (⟨A⟩ : CircleMonoid 1 1 ℝ) := (isUnit_circleMonoid_iff A).mpr hu
  have hci : colStackEquiv 1 1 ℝ (circleInv A) = ![-((1 / 2 : ℝ))] := by
    have h1pi_inv : (1 + sqRestrict A : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![(1 / 2 : ℝ)] := by
      rw [h1pi, Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one]
      ext i j; fin_cases i; fin_cases j; simp
    have hci_mat : circleInv A = !![-((1 / 2 : ℝ))] := by
      rw [circleInv_def, Matrix.neg_mul, h1pi_inv]
      ext i j; fin_cases i; fin_cases j; simp [A]
    rw [hci_mat]
    ext k
    have hk : k = 0 := Fin.ext (by omega)
    rw [colStackEquiv_apply, Subsingleton.elim (finProdFinEquiv.symm k).2 0,
      Subsingleton.elim (finProdFinEquiv.symm k).1 0, hk]
    simp
  have hbad : ((invSystemMatrix A)ᵀ * invSystemMatrix A)⁻¹ *ᵥ
      ((invSystemMatrix A)ᵀ *ᵥ Sum.elim (colStackEquiv 1 1 ℝ A) 0) = ![(1 / 2 : ℝ)] := by
    have hsys_neg : invSystemMatrix A *ᵥ (-(colStackEquiv 1 1 ℝ (circleInv A))) =
        Sum.elim (colStackEquiv 1 1 ℝ A) 0 := by
      have h1 : (⟨A⟩ : CircleMonoid 1 1 ℝ) * ⟨circleInv A⟩ = 1 :=
        CircleMonoid.ext (circleMul_circleInv_of_isUnit hu)
      have h2 : (⟨circleInv A⟩ : CircleMonoid 1 1 ℝ) * ⟨A⟩ = 1 :=
        CircleMonoid.ext (circleInv_circleMul_of_isUnit hu)
      have hpos : invSystemMatrix A *ᵥ colStackEquiv 1 1 ℝ (circleInv A) =
          Sum.elim (-colStackEquiv 1 1 ℝ A) 0 := by
        rw [invSystemMatrix_mulVec_eq_iff, LinearEquiv.symm_apply_apply]
        exact ⟨h1, h2⟩
      rw [Matrix.mulVec_neg, hpos]
      ext x; cases x <;> simp
    have hdet : IsUnit ((invSystemMatrix A)ᵀ * invSystemMatrix A).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_invSystemMatrix_transpose_mul hA)
    calc ((invSystemMatrix A)ᵀ * invSystemMatrix A)⁻¹ *ᵥ
          ((invSystemMatrix A)ᵀ *ᵥ Sum.elim (colStackEquiv 1 1 ℝ A) 0)
        = ((invSystemMatrix A)ᵀ * invSystemMatrix A)⁻¹ *ᵥ
            ((invSystemMatrix A)ᵀ *ᵥ
              (invSystemMatrix A *ᵥ -(colStackEquiv 1 1 ℝ (circleInv A)))) := by
          rw [hsys_neg]
      _ = (((invSystemMatrix A)ᵀ * invSystemMatrix A)⁻¹ *
            ((invSystemMatrix A)ᵀ * invSystemMatrix A)) *ᵥ
              -(colStackEquiv 1 1 ℝ (circleInv A)) := by
          simp only [Matrix.mulVec_mulVec]
      _ = -(colStackEquiv 1 1 ℝ (circleInv A)) := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = ![(1 / 2 : ℝ)] := by
          rw [hci]; ext k; fin_cases k; simp
  refine ⟨hA, hci, hbad, ?_⟩
  rw [hci, hbad]
  intro h
  have h0 := congrFun h 0
  norm_num at h0

end InverseCriteria

/-! ### 3. The open unit manifold `M^0_{m×n}` (`CircleUnits`) -/

section CircleUnitsSec

open scoped ContDiff Manifold

private lemma contDiff_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_matrix_det (m : ℕ) :
    ContDiff ℝ ∞ (fun M : Fin m → Fin m → ℝ ↦ Matrix.det (Matrix.of M)) := by
  have hfun : (fun M : Fin m → Fin m → ℝ ↦ Matrix.det (Matrix.of M)) =
      fun M ↦ ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin m, M (σ i) i := by
    ext M; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul ?_
  refine contDiff_finset_prod Finset.univ
    (fun (i : Fin m) (M : Fin m → Fin m → ℝ) ↦ M (σ i) i) fun i _ ↦ ?_
  exact (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i).comp
    (contDiff_apply ℝ (fun _ : Fin m ↦ Fin m → ℝ) (σ i))

private lemma contDiff_matrix_adjugate (m : ℕ) :
    ContDiff ℝ ∞ (fun M : Fin m → Fin m → ℝ ↦ fun i j ↦ Matrix.adjugate (Matrix.of M) i j) := by
  rw [contDiff_pi]; intro i
  rw [contDiff_pi]; intro j
  have hfun : (fun M : Fin m → Fin m → ℝ ↦ Matrix.adjugate (Matrix.of M) i j) =
      fun M ↦ Matrix.det (Matrix.of (Function.update M j (Pi.single i 1))) := by
    ext M
    rw [Matrix.adjugate_apply]
    congr 1
  rw [hfun]
  refine (contDiff_matrix_det m).comp ?_
  rw [contDiff_pi]; intro r
  by_cases hr : r = j
  · subst hr
    have hconst : ContDiff ℝ ∞
        (fun _ : Fin m → Fin m → ℝ ↦ (Pi.single i (1 : ℝ) : Fin m → ℝ)) :=
      contDiff_const
    simpa [Function.update_self] using hconst
  · simpa [Function.update_of_ne hr] using contDiff_apply ℝ (fun _ : Fin m ↦ Fin m → ℝ) r

private lemma contDiff_matrix_mul_pi (m k n : ℕ) :
    ContDiff ℝ ∞ (fun p : (Fin m → Fin k → ℝ) × (Fin k → Fin n → ℝ) ↦
      fun i j ↦ (Matrix.of p.1 * Matrix.of p.2) i j) := by
  rw [contDiff_pi]; intro i
  rw [contDiff_pi]; intro j
  simp_rw [Matrix.mul_apply, Matrix.of_apply]
  refine ContDiff.sum fun l _ ↦ ?_
  exact ((contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) l).comp
      ((contDiff_apply ℝ (fun _ : Fin m ↦ Fin k → ℝ) i).comp contDiff_fst)).mul
    ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).comp
      ((contDiff_apply ℝ (fun _ : Fin k ↦ Fin n → ℝ) l).comp contDiff_snd))

private lemma contDiff_sqRestrict (m n : ℕ) :
    ContDiff ℝ ∞ (fun A : Fin m → Fin n → ℝ ↦ fun i j ↦ sqRestrict (Matrix.of A) i j) := by
  have hbr : Matrix.of (fun r c ↦ bridgeLeft n m ℝ r c) = bridgeLeft n m ℝ :=
    Matrix.ext fun _ _ ↦ rfl
  have hfun : (fun A : Fin m → Fin n → ℝ ↦ fun i j ↦ sqRestrict (Matrix.of A) i j) =
      fun A i j ↦ (Matrix.of A * Matrix.of (fun r c ↦ bridgeLeft n m ℝ r c)) i j := by
    ext A i j; rw [hbr, sqRestrict_def]
  rw [hfun]
  exact (contDiff_matrix_mul_pi m n m).comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_circleMul_pi (m n : ℕ) :
    ContDiff ℝ ∞ (fun p : (Fin m → Fin n → ℝ) × (Fin m → Fin n → ℝ) ↦
      fun i j ↦ circleMul (Matrix.of p.1) (Matrix.of p.2) i j) := by
  have hfun : (fun p : (Fin m → Fin n → ℝ) × (Fin m → Fin n → ℝ) ↦
      fun i j ↦ circleMul (Matrix.of p.1) (Matrix.of p.2) i j) =
      fun p ↦ p.1 + p.2 +
        fun i j ↦ (Matrix.of (fun r c ↦ sqRestrict (Matrix.of p.1) r c) * Matrix.of p.2) i j := by
    ext p i j
    have hsq : Matrix.of (fun r c ↦ sqRestrict (Matrix.of p.1) r c) = sqRestrict (Matrix.of p.1) :=
      Matrix.ext fun _ _ ↦ rfl
    simp [circleMul_def, dkStp_eq_sqRestrict_mul, hsq]
  rw [hfun]
  exact (contDiff_fst.add contDiff_snd).add
    ((contDiff_matrix_mul_pi m m n).comp
      (((contDiff_sqRestrict m n).comp contDiff_fst).prodMk contDiff_snd))

private lemma contDiffAt_circleInv_pi {m n : ℕ} {A₀ : Fin m → Fin n → ℝ}
    (h₀ : (1 + sqRestrict (Matrix.of A₀)).det ≠ 0) :
    ContDiffAt ℝ ∞
      (fun A : Fin m → Fin n → ℝ ↦ fun i j ↦ circleInv (Matrix.of A) i j) A₀ := by
  have hM : ContDiff ℝ ∞ (fun A : Fin m → Fin n → ℝ ↦
      fun i j ↦ (1 + sqRestrict (Matrix.of A)) i j) := by
    have hfun : (fun A : Fin m → Fin n → ℝ ↦ fun i j ↦ (1 + sqRestrict (Matrix.of A)) i j) =
        (fun _ ↦ fun i j ↦ (1 : Matrix (Fin m) (Fin m) ℝ) i j) +
          fun A i j ↦ sqRestrict (Matrix.of A) i j := by
      ext A i j; simp
    rw [hfun]
    exact contDiff_const.add (contDiff_sqRestrict m n)
  have hdet : ContDiffAt ℝ ∞
      (fun A : Fin m → Fin n → ℝ ↦ (1 + sqRestrict (Matrix.of A)).det) A₀ := by
    have hfun : (fun A : Fin m → Fin n → ℝ ↦ (1 + sqRestrict (Matrix.of A)).det) =
        fun A ↦ Matrix.det (Matrix.of fun i j ↦ (1 + sqRestrict (Matrix.of A)) i j) := rfl
    rw [hfun]
    exact (contDiff_matrix_det m).contDiffAt.comp A₀ hM.contDiffAt
  have hdet_inv : ContDiffAt ℝ ∞
      (fun A : Fin m → Fin n → ℝ ↦ ((1 + sqRestrict (Matrix.of A)).det)⁻¹) A₀ :=
    hdet.inv h₀
  have hadj : ContDiffAt ℝ ∞
      (fun A : Fin m → Fin n → ℝ ↦ fun i j ↦ (1 + sqRestrict (Matrix.of A)).adjugate i j)
      A₀ := by
    have hfun : (fun A : Fin m → Fin n → ℝ ↦
        fun i j ↦ (1 + sqRestrict (Matrix.of A)).adjugate i j) =
        fun A i j ↦ Matrix.adjugate
          (Matrix.of fun r c ↦ (1 + sqRestrict (Matrix.of A)) r c) i j := rfl
    rw [hfun]
    exact (contDiff_matrix_adjugate m).contDiffAt.comp A₀ hM.contDiffAt
  have hinv_mat : ContDiffAt ℝ ∞
      (fun A : Fin m → Fin n → ℝ ↦ fun i j ↦ (1 + sqRestrict (Matrix.of A))⁻¹ i j) A₀ := by
    have hfun : (fun A : Fin m → Fin n → ℝ ↦
        fun i j ↦ (1 + sqRestrict (Matrix.of A))⁻¹ i j) =
        fun A ↦ ((1 + sqRestrict (Matrix.of A)).det)⁻¹ •
          fun i j ↦ (1 + sqRestrict (Matrix.of A)).adjugate i j := by
      ext A i j
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Pi.smul_apply, Pi.smul_apply,
        Matrix.smul_apply, smul_eq_mul]
    rw [hfun]
    exact hdet_inv.smul hadj
  have hprod : ContDiffAt ℝ ∞
      (fun A : Fin m → Fin n → ℝ ↦
        fun i j ↦ ((1 + sqRestrict (Matrix.of A))⁻¹ * Matrix.of A) i j) A₀ := by
    have hfun : (fun A : Fin m → Fin n → ℝ ↦
        fun i j ↦ ((1 + sqRestrict (Matrix.of A))⁻¹ * Matrix.of A) i j) =
        fun A i j ↦ (Matrix.of (fun r c ↦ (1 + sqRestrict (Matrix.of A))⁻¹ r c) *
          Matrix.of A) i j := rfl
    rw [hfun]
    exact (contDiff_matrix_mul_pi m m n).contDiffAt.comp A₀ (hinv_mat.prodMk contDiffAt_id)
  have hneg : (fun A : Fin m → Fin n → ℝ ↦ fun i j ↦ circleInv (Matrix.of A) i j) =
      fun A ↦ -(fun i j ↦ ((1 + sqRestrict (Matrix.of A))⁻¹ * Matrix.of A) i j) := by
    ext A i j; simp [circleInv_def, Matrix.neg_mul]
  rw [hneg]
  exact hprod.neg

/-- Set `M^0_{m×n} = \{A \in M_{m×n}(ℝ) \mid \det(I_m + \Pi_A) \neq 0\}` (`(9.8)`). -/
def circleUnitsSet (m n : ℕ) : Set (Fin m → Fin n → ℝ) :=
  {A | (1 + sqRestrict (Matrix.of A)).det ≠ 0}

theorem mem_circleUnitsSet_iff {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    A ∈ circleUnitsSet m n ↔ (1 + sqRestrict (Matrix.of A)).det ≠ 0 := Iff.rfl

theorem zero_mem_circleUnitsSet (m n : ℕ) : (0 : Fin m → Fin n → ℝ) ∈ circleUnitsSet m n := by
  have h0 : Matrix.of (0 : Fin m → Fin n → ℝ) = 0 := Matrix.ext fun _ _ ↦ rfl
  simp [circleUnitsSet, h0]

theorem circleUnitsSet_eq_isUnit (m n : ℕ) :
    circleUnitsSet m n = {A | IsUnit (⟨Matrix.of A⟩ : CircleMonoid m n ℝ)} := by
  ext A
  rw [mem_circleUnitsSet_iff, Set.mem_ofPred_eq, isUnit_circleMonoid_iff_det_ne_zero]

theorem isOpen_circleUnitsSet (m n : ℕ) : IsOpen (circleUnitsSet m n) := by
  have hdet : Continuous fun A : Fin m → Fin n → ℝ ↦ (1 + sqRestrict (Matrix.of A)).det := by
    have hM : Continuous fun A : Fin m → Fin n → ℝ ↦
        fun i j ↦ (1 + sqRestrict (Matrix.of A)) i j := by
      have hfun : (fun A : Fin m → Fin n → ℝ ↦ fun i j ↦ (1 + sqRestrict (Matrix.of A)) i j) =
          (fun _ ↦ fun i j ↦ (1 : Matrix (Fin m) (Fin m) ℝ) i j) +
            fun A i j ↦ sqRestrict (Matrix.of A) i j := by
        ext A i j; simp
      rw [hfun]
      exact continuous_const.add (contDiff_sqRestrict m n).continuous
    have hfun : (fun A : Fin m → Fin n → ℝ ↦ (1 + sqRestrict (Matrix.of A)).det) =
        fun A ↦ Matrix.det (Matrix.of fun i j ↦ (1 + sqRestrict (Matrix.of A)) i j) := rfl
    rw [hfun]
    exact (contDiff_matrix_det m).continuous.comp hM
  exact isOpen_ne_fun hdet continuous_const

/-- The open circle-unit Lie group `M^0_{m×n}` of invertible matrices in `CircleMonoid m n ℝ`. -/
@[ext] structure CircleUnits (m n : ℕ) where
  /-- Underlying `m × n` real matrix. -/
  toMatrix : Matrix (Fin m) (Fin n) ℝ
  /-- Nonsingularity invariant `\det(I_m + \Pi_A) \neq 0`. -/
  det_ne_zero : (1 + sqRestrict toMatrix).det ≠ 0

theorem CircleUnits.toMatrix_injective (m n : ℕ) :
    Function.Injective (CircleUnits.toMatrix : CircleUnits m n → Matrix (Fin m) (Fin n) ℝ) :=
  fun _ _ h ↦ CircleUnits.ext h

/-- Coordinate map from `CircleUnits m n` to `Fin m → Fin n → ℝ`. -/
def CircleUnits.coord {m n : ℕ} (A : CircleUnits m n) : Fin m → Fin n → ℝ :=
  fun i j ↦ A.toMatrix i j

theorem CircleUnits.coord_def {m n : ℕ} (A : CircleUnits m n) :
    A.coord = fun i j ↦ A.toMatrix i j := by rfl

@[simp, grind =] theorem CircleUnits.coord_apply {m n : ℕ} (A : CircleUnits m n)
    (i : Fin m) (j : Fin n) : A.coord i j = A.toMatrix i j := by rfl

theorem CircleUnits.coord_injective (m n : ℕ) :
    Function.Injective (CircleUnits.coord : CircleUnits m n → Fin m → Fin n → ℝ) :=
  fun _ _ h ↦ CircleUnits.ext (Matrix.ext fun i j ↦ congrFun (congrFun h i) j)

noncomputable instance (m n : ℕ) : Group (CircleUnits m n) where
  one := ⟨0, by simp [sqRestrict_zero]⟩
  mul A B := ⟨circleMul A.toMatrix B.toMatrix, by
    rw [one_add_sqRestrict_circleMul, Matrix.det_mul]
    exact mul_ne_zero A.det_ne_zero B.det_ne_zero⟩
  inv A := ⟨circleInv A.toMatrix, by
    have hu : IsUnit (1 + sqRestrict A.toMatrix) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr A.det_ne_zero)
    have hmul : (1 + sqRestrict A.toMatrix) * (1 + sqRestrict (circleInv A.toMatrix)) = 1 := by
      rw [← one_add_sqRestrict_circleMul, circleMul_circleInv_of_isUnit hu, sqRestrict_zero,
        add_zero]
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact right_ne_zero_of_mul_eq_one hdet⟩
  mul_assoc _ _ _ := CircleUnits.ext (circleMul_assoc _ _ _)
  one_mul _ := CircleUnits.ext (zero_circleMul _)
  mul_one _ := CircleUnits.ext (circleMul_zero _)
  inv_mul_cancel A := CircleUnits.ext <| circleInv_circleMul_of_isUnit <|
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr A.det_ne_zero)

instance (m n : ℕ) : Nonempty (CircleUnits m n) := ⟨1⟩

@[simp, grind =] theorem CircleUnits.toMatrix_one {m n : ℕ} :
    (1 : CircleUnits m n).toMatrix = 0 := by rfl

@[simp, grind =] theorem CircleUnits.toMatrix_mul {m n : ℕ} (A B : CircleUnits m n) :
    (A * B).toMatrix = circleMul A.toMatrix B.toMatrix := by rfl

@[simp, grind =] theorem CircleUnits.toMatrix_inv {m n : ℕ} (A : CircleUnits m n) :
    (A⁻¹).toMatrix = circleInv A.toMatrix := by rfl

instance (m n : ℕ) : TopologicalSpace (CircleUnits m n) :=
  TopologicalSpace.induced CircleUnits.coord inferInstance

instance (m n : ℕ) : T2Space (CircleUnits m n) :=
  Topology.IsEmbedding.t2Space ⟨⟨rfl⟩, CircleUnits.coord_injective m n⟩

/-- Open embedding of `CircleUnits m n` into `Fin m → Fin n → ℝ`. -/
theorem CircleUnits.isOpenEmbedding_coord (m n : ℕ) :
    Topology.IsOpenEmbedding (CircleUnits.coord : CircleUnits m n → Fin m → Fin n → ℝ) := by
  have hmem : ∀ A : CircleUnits m n, A.coord ∈ circleUnitsSet m n := fun A ↦ by
    have h : Matrix.of A.coord = A.toMatrix := Matrix.ext fun _ _ ↦ rfl
    rw [mem_circleUnitsSet_iff, h]
    exact A.det_ne_zero
  let e : CircleUnits m n ≃ₜ circleUnitsSet m n :=
    { toFun := fun A ↦ ⟨A.coord, hmem A⟩
      invFun := fun A ↦ ⟨Matrix.of A.1, A.2⟩
      left_inv := fun A ↦ CircleUnits.ext (Matrix.ext fun _ _ ↦ rfl)
      right_inv := fun A ↦ Subtype.ext rfl
      continuous_toFun := continuous_induced_dom.subtype_mk hmem
      continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val }
  have hcomp : (CircleUnits.coord : CircleUnits m n → Fin m → Fin n → ℝ) =
      Subtype.val ∘ (e : CircleUnits m n → circleUnitsSet m n) := rfl
  rw [hcomp]
  exact (isOpen_circleUnitsSet m n).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

noncomputable instance (m n : ℕ) : ChartedSpace (Fin m → Fin n → ℝ) (CircleUnits m n) :=
  (CircleUnits.isOpenEmbedding_coord m n).singletonChartedSpace

noncomputable instance (m n : ℕ) : IsManifold 𝓘(ℝ, Fin m → Fin n → ℝ) ∞ (CircleUnits m n) :=
  (CircleUnits.isOpenEmbedding_coord m n).isManifold_singleton

theorem CircleUnits.contMDiff_coord (m n : ℕ) :
    ContMDiff 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ) ∞
      (CircleUnits.coord : CircleUnits m n → Fin m → Fin n → ℝ) :=
  contMDiff_isOpenEmbedding (CircleUnits.isOpenEmbedding_coord m n)

/-- Smooth Lie group structure on `CircleUnits m n` (`M^0_{m×n}`). -/
noncomputable instance (m n : ℕ) :
    LieGroup 𝓘(ℝ, Fin m → Fin n → ℝ) ∞ (CircleUnits m n) where
  contMDiff_mul := by
    apply ContMDiff.of_comp_isOpenEmbedding (CircleUnits.isOpenEmbedding_coord m n)
    have hfun : (CircleUnits.coord : CircleUnits m n → Fin m → Fin n → ℝ) ∘
        (fun p : CircleUnits m n × CircleUnits m n ↦ p.1 * p.2) =
        (fun p : (Fin m → Fin n → ℝ) × (Fin m → Fin n → ℝ) ↦
          fun i j ↦ circleMul (Matrix.of p.1) (Matrix.of p.2) i j) ∘
          (fun p : CircleUnits m n × CircleUnits m n ↦ (p.1.coord, p.2.coord)) := by
      funext p
      ext i j
      have h1 : Matrix.of p.1.coord = p.1.toMatrix := Matrix.ext fun _ _ ↦ rfl
      have h2 : Matrix.of p.2.coord = p.2.toMatrix := Matrix.ext fun _ _ ↦ rfl
      change (p.1 * p.2).toMatrix i j = circleMul (Matrix.of p.1.coord) (Matrix.of p.2.coord) i j
      rw [h1, h2, CircleUnits.toMatrix_mul]
    rw [hfun]
    have hpair : ContMDiff
        (𝓘(ℝ, Fin m → Fin n → ℝ).prod 𝓘(ℝ, Fin m → Fin n → ℝ))
        𝓘(ℝ, (Fin m → Fin n → ℝ) × (Fin m → Fin n → ℝ)) ∞
        (fun p : CircleUnits m n × CircleUnits m n ↦ (p.1.coord, p.2.coord)) :=
      ((CircleUnits.contMDiff_coord m n).comp contMDiff_fst).prodMk_space
        ((CircleUnits.contMDiff_coord m n).comp contMDiff_snd)
    exact (contDiff_circleMul_pi m n).contMDiff.comp hpair
  contMDiff_inv := by
    apply ContMDiff.of_comp_isOpenEmbedding (CircleUnits.isOpenEmbedding_coord m n)
    have hfun : (CircleUnits.coord : CircleUnits m n → Fin m → Fin n → ℝ) ∘
        (fun A : CircleUnits m n ↦ A⁻¹) =
        (fun A : Fin m → Fin n → ℝ ↦
          fun i j ↦ circleInv (Matrix.of A) i j) ∘ CircleUnits.coord := by
      funext A
      ext i j
      have h1 : Matrix.of A.coord = A.toMatrix := Matrix.ext fun _ _ ↦ rfl
      change (A⁻¹).toMatrix i j = circleInv (Matrix.of A.coord) i j
      rw [h1, CircleUnits.toMatrix_inv]
    rw [hfun, ← contMDiffOn_univ]
    intro A _
    rw [contMDiffWithinAt_univ]
    have hdet : (1 + sqRestrict (Matrix.of A.coord)).det ≠ 0 := by
      have h1 : Matrix.of A.coord = A.toMatrix := Matrix.ext fun _ _ ↦ rfl
      rw [h1]
      exact A.det_ne_zero
    have hci : ContMDiffAt 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ) ∞
        (fun M : Fin m → Fin n → ℝ ↦ fun i j ↦ circleInv (Matrix.of M) i j) A.coord :=
      (contMDiffAt_iff_contDiffAt).mpr (contDiffAt_circleInv_pi hdet)
    exact hci.comp A ((CircleUnits.contMDiff_coord m n).contMDiffAt)

/-- Monoid inclusion `CircleUnits m n →* CircleMonoid m n ℝ`. -/
noncomputable def CircleUnits.toCircleMonoid {m n : ℕ} :
    CircleUnits m n →* CircleMonoid m n ℝ where
  toFun A := ⟨A.toMatrix⟩
  map_one' := CircleMonoid.ext CircleUnits.toMatrix_one
  map_mul' A B := CircleMonoid.ext (CircleUnits.toMatrix_mul A B)

/-- Group homomorphism `A ↦ I_m + \Pi_A` from `CircleUnits m n` to `GL(m, ℝ)`. -/
noncomputable def CircleUnits.toGLHom {m n : ℕ} :
    CircleUnits m n →* Matrix.GeneralLinearGroup (Fin m) ℝ where
  toFun A := Matrix.GeneralLinearGroup.mkOfDetNeZero (1 + sqRestrict A.toMatrix) A.det_ne_zero
  map_one' := by
    ext i j
    change (1 + sqRestrict (1 : CircleUnits m n).toMatrix) i j =
      (1 : Matrix (Fin m) (Fin m) ℝ) i j
    rw [CircleUnits.toMatrix_one, sqRestrict_zero, add_zero]
  map_mul' A B := by
    ext i j
    change (1 + sqRestrict (A * B).toMatrix) i j =
      ((1 + sqRestrict A.toMatrix) * (1 + sqRestrict B.toMatrix)) i j
    rw [CircleUnits.toMatrix_mul, one_add_sqRestrict_circleMul]

/-- Square-case group isomorphism `CircleUnits n n ≃* GL(n, ℝ)`, `A ↦ 1 + A` (`n ≠ 0`). -/
noncomputable def CircleUnits.equivGL {n : ℕ} [NeZero n] :
    CircleUnits n n ≃* Matrix.GeneralLinearGroup (Fin n) ℝ where
  toFun A := CircleUnits.toGLHom A
  invFun g := ⟨(g : Matrix (Fin n) (Fin n) ℝ) - 1, by
    rw [sqRestrict_self, add_sub_cancel]
    exact (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit |>.ne_zero⟩
  left_inv A := CircleUnits.ext <| by
    change (1 + sqRestrict A.toMatrix) - 1 = A.toMatrix
    rw [sqRestrict_self, add_sub_cancel_left]
  right_inv g := by
    ext i j
    change ((1 + sqRestrict ((g : Matrix (Fin n) (Fin n) ℝ) - 1) :
      Matrix (Fin n) (Fin n) ℝ) i j) = (g : Matrix (Fin n) (Fin n) ℝ) i j
    rw [sqRestrict_self, add_sub_cancel]
  map_mul' := CircleUnits.toGLHom.map_mul

end CircleUnitsSec

/-! ### 4. Circle exponential `E_0`, one-parameter group law, and errata witnesses -/

section CircleExpSec

open scoped ContDiff

/-- Circle exponential `E_0(A) = \sum_{k=1}^\infty \frac{1}{k!} A^{<k>}` (`(9.9)`). -/
noncomputable def circleExp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  ∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ • dkPow A (k + 1)

theorem circleExp_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    circleExp A = ∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ • dkPow A (k + 1) := by rfl

private def augBlock {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (sqRestrict A) A 0 0

private lemma augBlock_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    augBlock (A + B) = augBlock A + augBlock B := by
  simp only [augBlock, sqRestrict_add, Matrix.fromBlocks_add, add_zero]

private lemma augBlock_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    augBlock (c • A) = c • augBlock A := by
  simp only [augBlock, sqRestrict_smul, Matrix.fromBlocks_smul, smul_zero]

private lemma augBlock_pow_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    (augBlock A) ^ (k + 1) =
      Matrix.fromBlocks ((sqRestrict A) ^ (k + 1)) (dkPow A (k + 1)) 0 0 := by
  induction k with
  | zero => simp [augBlock]
  | succ k ih =>
    rw [pow_succ, ih, augBlock, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul]
    congr 1
    rw [dkPow_succ_eq_pow_mul, ← sqRestrict_def]

private lemma hasSum_exp_augBlock_inl_inr {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    HasSum (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ • dkPow A (k + 1) i j)
      (NormedSpace.exp (augBlock A) (Sum.inl i) (Sum.inr j)) := by
  have hexp := Matrix.exp_series_hasSum_exp_apply (augBlock A) (Sum.inl i) (Sum.inr j)
  have hshift := (hasSum_nat_add_iff' (f := fun k : ℕ ↦
    (k.factorial⁻¹ : ℚ) • ((augBlock A) ^ k) (Sum.inl i) (Sum.inr j)) 1).mpr hexp
  have h0 : ∑ k ∈ Finset.range 1,
      (k.factorial⁻¹ : ℚ) • ((augBlock A) ^ k) (Sum.inl i) (Sum.inr j) = 0 := by
    simp
  rw [h0, sub_zero] at hshift
  refine hshift.congr_fun fun k ↦ ?_
  rw [augBlock_pow_succ]
  simp [Rat.smul_def, smul_eq_mul]

theorem summable_circleExp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Summable fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ • dkPow A (k + 1) := by
  have hpi : ∀ i j, Summable fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ • dkPow A (k + 1) i j :=
    fun i j ↦ ⟨_, hasSum_exp_augBlock_inl_inr A i j⟩
  exact Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ hpi i j

private lemma exp_augBlock {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    NormedSpace.exp (augBlock A) =
      Matrix.fromBlocks (NormedSpace.exp (sqRestrict A)) (circleExp A) 0 1 := by
  ext a b
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      have h1 := Matrix.exp_series_hasSum_exp_apply (augBlock A) (Sum.inl i) (Sum.inl j)
      have h2 := Matrix.exp_series_hasSum_exp_apply (sqRestrict A) i j
      have hcongr : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((augBlock A) ^ k) (Sum.inl i) (Sum.inl j)) =
          fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((sqRestrict A) ^ k) i j := by
        ext k
        cases k with
        | zero => simp [Matrix.one_apply]
        | succ k => rw [augBlock_pow_succ]; simp
      rw [hcongr] at h1
      simpa using h1.unique h2
    | inr j =>
      have h12 := hasSum_exp_augBlock_inl_inr A i j
      have hsum : HasSum (fun k : ℕ ↦ (((k + 1).factorial : ℝ)⁻¹ • dkPow A (k + 1)) i j)
          (circleExp A i j) := by
        rw [circleExp_def]
        exact Pi.hasSum.mp (Pi.hasSum.mp (summable_circleExp A).hasSum i) j
      simpa using h12.unique hsum
  | inr i =>
    cases b with
    | inl j =>
      have h21 := Matrix.exp_series_hasSum_exp_apply (augBlock A) (Sum.inr i) (Sum.inl j)
      have hcongr : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((augBlock A) ^ k) (Sum.inr i) (Sum.inl j)) =
          0 := by
        ext k
        cases k with
        | zero => simp
        | succ k => rw [augBlock_pow_succ]; simp
      rw [hcongr] at h21
      simpa using h21.unique hasSum_zero
    | inr j =>
      have h22 := Matrix.exp_series_hasSum_exp_apply (augBlock A) (Sum.inr i) (Sum.inr j)
      have hcongr : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((augBlock A) ^ k) (Sum.inr i) (Sum.inr j)) =
          fun k ↦ if k = 0 then (1 : Matrix (Fin n) (Fin n) ℝ) i j else 0 := by
        ext k
        cases k with
        | zero => simp [Matrix.one_apply]
        | succ k => rw [augBlock_pow_succ]; simp
      rw [hcongr] at h22
      simpa using h22.unique (hasSum_ite_eq 0 ((1 : Matrix (Fin n) (Fin n) ℝ) i j))

theorem one_add_sqRestrict_circleExp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    1 + sqRestrict (circleExp A) = NormedSpace.exp (sqRestrict A) := by
  have hexp := exp_augBlock A
  have h12 : ∀ l : Fin n, ∀ i : Fin m,
      NormedSpace.exp (augBlock A) (Sum.inl i) (Sum.inr l) = circleExp A i l := fun l i ↦
    congrFun (congrFun (congrArg Matrix.toBlocks₁₂ hexp) i) l
  ext i j
  have hrow : ∀ l : Fin n, HasSum
      (fun k : ℕ ↦ (((k + 1).factorial : ℝ)⁻¹ • dkPow A (k + 1) i l) * bridgeLeft n m ℝ l j)
      (circleExp A i l * bridgeLeft n m ℝ l j) := fun l ↦ by
    have hl : HasSum (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ • dkPow A (k + 1) i l)
        (circleExp A i l) := by
      have h := hasSum_exp_augBlock_inl_inr A i l
      rwa [h12 l i] at h
    exact hl.mul_right _
  have hsum := hasSum_sum fun l (_ : l ∈ Finset.univ) ↦ hrow l
  have hexp_sq := (hasSum_nat_add_iff' (f := fun k : ℕ ↦
    (k.factorial⁻¹ : ℚ) • ((sqRestrict A) ^ k) i j) 1).mpr
    (Matrix.exp_series_hasSum_exp_apply (sqRestrict A) i j)
  have h0 : ∑ k ∈ Finset.range 1,
      (k.factorial⁻¹ : ℚ) • ((sqRestrict A) ^ k) i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
    simp
  rw [h0] at hexp_sq
  have hcongr : (fun k : ℕ ↦ ∑ l : Fin n,
      (((k + 1).factorial : ℝ)⁻¹ • dkPow A (k + 1) i l) * bridgeLeft n m ℝ l j) =
      fun k : ℕ ↦ ((k + 1).factorial⁻¹ : ℚ) • ((sqRestrict A) ^ (k + 1)) i j := by
    ext k
    have hmul : (∑ l : Fin n,
        (((k + 1).factorial : ℝ)⁻¹ • dkPow A (k + 1) i l) * bridgeLeft n m ℝ l j) =
        ((k + 1).factorial : ℝ)⁻¹ * (dkPow A (k + 1) * bridgeLeft n m ℝ) i j := by
      simp [Matrix.mul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [hmul, show (dkPow A (k + 1) * bridgeLeft n m ℝ) i j = (sqRestrict A ^ (k + 1)) i j from
      congrFun (congrFun (by rw [dkPow_succ_mul_bridge, sqRestrict_def]) i) j]
    simp [Rat.smul_def]
  rw [hcongr] at hsum
  have hsq : sqRestrict (circleExp A) i j = NormedSpace.exp (sqRestrict A) i j -
      (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
    rw [sqRestrict_def, Matrix.mul_apply]
    exact hsum.unique hexp_sq
  simp [Matrix.add_apply, hsq]

@[simp, grind =] theorem circleExp_zero {m n : ℕ} :
    circleExp (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  have h : augBlock (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
    simp [augBlock, sqRestrict_zero]
  have hexp := exp_augBlock (0 : Matrix (Fin m) (Fin n) ℝ)
  rw [h, NormedSpace.exp_zero, ← Matrix.fromBlocks_one] at hexp
  exact (Matrix.fromBlocks_inj.mp hexp).2.1.symm

theorem circleExp_add_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (s t : ℝ) :
    circleExp ((s + t) • A) = circleMul (circleExp (s • A)) (circleExp (t • A)) := by
  have hcomm : Commute (s • augBlock A) (t • augBlock A) :=
    (Commute.refl _).smul_left s |>.smul_right t
  have h1 := exp_augBlock ((s + t) • A)
  rw [augBlock_smul, add_smul, Matrix.exp_add_of_commute _ _ hcomm,
    ← augBlock_smul, ← augBlock_smul, exp_augBlock, exp_augBlock, Matrix.fromBlocks_multiply] at h1
  have h12 := (Matrix.fromBlocks_inj.mp h1).2.1
  rw [Matrix.mul_one, ← one_add_sqRestrict_circleExp, Matrix.add_mul, Matrix.one_mul,
    add_assoc] at h12
  simpa [circleMul_def, dkStp_eq_sqRestrict_mul, add_comm, add_left_comm,
    add_assoc] using h12.symm

section AugBlockHelpers

private def stdPow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  M ^ k

open scoped Matrix.Norms.Operator

private noncomputable def linftyPow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  let _ : Ring (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing.toRing
  M ^ k

private lemma linftyPow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (k : ℕ) : linftyPow M k = stdPow M k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hsucc : linftyPow M (k + 1) = linftyPow M k * M := by
      dsimp [linftyPow]
      rw [@pow_succ _ Matrix.linftyOpNormedRing.toRing.toMonoid M k]
    rw [hsucc, ih]
    exact (pow_succ M k).symm

private lemma exp_linfty_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    @NormedSpace.exp (Matrix ι ι ℝ) Matrix.linftyOpNormedRing.toRing
      (Matrix.linftyOpNormedRing.toSeminormedRing.toPseudoMetricSpace.toUniformSpace
        |>.toTopologicalSpace)
      _ M = NormedSpace.exp M := by
  have ht : (Matrix.linftyOpNormedRing (n := ι)
      (α := ℝ)).toSeminormedRing.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      Pi.topologicalSpace :=
    Matrix.linftyOpTopologicalSpace_eq ι ι ℝ
  have hs1 : @HasSum (Matrix ι ι ℝ) ℕ _
      ((Matrix.linftyOpNormedRing (n := ι)
        (α := ℝ)).toSeminormedRing.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
      (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • stdPow M k)
      (@NormedSpace.exp (Matrix ι ι ℝ) Matrix.linftyOpNormedRing.toRing
        (Matrix.linftyOpNormedRing.toSeminormedRing.toPseudoMetricSpace.toUniformSpace
          |>.toTopologicalSpace)
        _ M)
      (SummationFilter.unconditional ℕ) := by
    let _ : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
    have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) M
    rw [NormedSpace.expSeries_apply_eq'] at h
    have hpow : (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • M ^ n) =
        fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • stdPow M k :=
      funext fun k ↦ congrArg ((k.factorial : ℝ)⁻¹ • ·) (linftyPow_eq M k)
    rwa [hpow] at h
  have hs1' : @HasSum (Matrix ι ι ℝ) ℕ _ Pi.topologicalSpace
      (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • stdPow M k)
      (@NormedSpace.exp (Matrix ι ι ℝ) Matrix.linftyOpNormedRing.toRing
        (Matrix.linftyOpNormedRing.toSeminormedRing.toPseudoMetricSpace.toUniformSpace
          |>.toTopologicalSpace)
        _ M)
      (SummationFilter.unconditional ℕ) :=
    ht ▸ hs1
  ext i j
  have hs_entry := Pi.hasSum.mp (Pi.hasSum.mp hs1' i) j
  have hs2 := Matrix.exp_series_hasSum_exp_apply M i j
  have hcast : (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • stdPow M k) i j) =
      fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (M ^ k) i j := by
    ext k; simp [stdPow, Rat.smul_def, smul_eq_mul]
  rw [hcast] at hs_entry
  exact hs_entry.unique hs2

private lemma contDiff_circleExp_aux (m n : ℕ) :
    ContDiff ℝ ∞ (fun A : Fin m → Fin n → ℝ ↦ (fun i j ↦ circleExp (Matrix.of A) i j)) := by
  let augLM : (Fin m → Fin n → ℝ) →ₗ[ℝ] Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    { toFun := fun A ↦ augBlock (Matrix.of A)
      map_add' := fun A B ↦ augBlock_add (Matrix.of A) (Matrix.of B)
      map_smul' := fun c A ↦ augBlock_smul c (Matrix.of A) }
  let to12LM : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ →ₗ[ℝ] (Fin m → Fin n → ℝ) :=
    { toFun := fun M i j ↦ Matrix.toBlocks₁₂ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let augCLM := LinearMap.toContinuousLinearMap augLM
  have hto12_bound : ∀ M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ,
      ‖to12LM M‖ ≤ 1 * ‖M‖ := fun M ↦ by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg M)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg M)]
    intro j
    exact_mod_cast Matrix.nnNorm_apply_le_linfty_opNNNorm M (Sum.inl i) (Sum.inr j)
  let to12CLM := LinearMap.mkContinuous to12LM 1 hto12_bound
  have hexp : ContDiff ℝ ∞
      (@NormedSpace.exp (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ)
        Matrix.linftyOpNormedRing.toRing
        (Matrix.linftyOpNormedRing.toSeminormedRing.toPseudoMetricSpace.toUniformSpace
          |>.toTopologicalSpace)
        _) := by
    rw [contDiff_iff_contDiffAt]
    intro M
    exact (NormedSpace.exp_analytic (𝕂 := ℝ) M).contDiffAt
  have hfun : (fun A : Fin m → Fin n → ℝ ↦ (fun i j ↦ circleExp (Matrix.of A) i j)) =
      to12CLM ∘
        (@NormedSpace.exp (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ)
          Matrix.linftyOpNormedRing.toRing
          (Matrix.linftyOpNormedRing.toSeminormedRing.toPseudoMetricSpace.toUniformSpace
            |>.toTopologicalSpace)
          _) ∘
        augCLM := by
    ext A i j
    change circleExp (Matrix.of A) i j =
      Matrix.toBlocks₁₂
        (@NormedSpace.exp (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ)
          Matrix.linftyOpNormedRing.toRing
          (Matrix.linftyOpNormedRing.toSeminormedRing.toPseudoMetricSpace.toUniformSpace
            |>.toTopologicalSpace)
          _ (augBlock (Matrix.of A))) i j
    rw [exp_linfty_eq, exp_augBlock]
    rfl
  rw [hfun]
  exact to12CLM.contDiff.comp (hexp.comp augCLM.contDiff)

private lemma hasDerivAt_circleExp_smul_zero_aux {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ (fun i j ↦ circleExp (t • A) i j))
      (fun i j ↦ A i j) 0 := by
  let to12LM : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ →ₗ[ℝ] (Fin m → Fin n → ℝ) :=
    { toFun := fun M i j ↦ Matrix.toBlocks₁₂ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hto12_bound : ∀ M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ,
      ‖to12LM M‖ ≤ 1 * ‖M‖ := fun M ↦ by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg M)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg M)]
    intro j
    exact_mod_cast Matrix.nnNorm_apply_le_linfty_opNNNorm M (Sum.inl i) (Sum.inr j)
  let to12CLM := LinearMap.mkContinuous to12LM 1 hto12_bound
  have hd := to12CLM.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) (augBlock A) 0)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at hd
  have hcurve : (fun u : ℝ ↦ to12CLM
      (@NormedSpace.exp (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ)
        Matrix.linftyOpNormedRing.toRing
        (Matrix.linftyOpNormedRing.toSeminormedRing.toPseudoMetricSpace.toUniformSpace
          |>.toTopologicalSpace)
        _ (u • augBlock A))) =
      fun t : ℝ ↦ (fun i j ↦ circleExp (t • A) i j) := by
    ext t i j
    change Matrix.toBlocks₁₂
      (@NormedSpace.exp (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ)
        Matrix.linftyOpNormedRing.toRing
        (Matrix.linftyOpNormedRing.toSeminormedRing.toPseudoMetricSpace.toUniformSpace
          |>.toTopologicalSpace)
        _ (t • augBlock A)) i j = circleExp (t • A) i j
    rw [exp_linfty_eq, ← augBlock_smul, exp_augBlock]
    rfl
  have hto12_aug : to12CLM (augBlock A) = (fun i j ↦ A i j) := by
    ext i j
    change Matrix.toBlocks₁₂ (augBlock A) i j = A i j
    simp [augBlock]
  change HasDerivAt (fun u : ℝ ↦ to12CLM
      (@NormedSpace.exp (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ)
        Matrix.linftyOpNormedRing.toRing
        (Matrix.linftyOpNormedRing.toSeminormedRing.toPseudoMetricSpace.toUniformSpace
          |>.toTopologicalSpace)
        _ (u • augBlock A))) (to12CLM (augBlock A)) 0 at hd
  rw [hcurve, hto12_aug] at hd
  exact hd

end AugBlockHelpers

theorem contDiff_circleExp (m n : ℕ) :
    ContDiff ℝ ∞ (fun A : Fin m → Fin n → ℝ ↦ (fun i j ↦ circleExp (Matrix.of A) i j)) :=
  contDiff_circleExp_aux m n

theorem contDiff_circleExp_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ (fun i j ↦ circleExp (t • A) i j)) :=
  (contDiff_circleExp m n).comp (contDiff_id.smul contDiff_const)

theorem hasDerivAt_circleExp_smul_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ (fun i j ↦ circleExp (t • A) i j)) (fun i j ↦ A i j) 0 :=
  hasDerivAt_circleExp_smul_zero_aux A

theorem det_one_add_sqRestrict_circleExp_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 < (1 + sqRestrict (circleExp A)).det := by
  rw [one_add_sqRestrict_circleExp]
  exact Matrix.det_exp_pos (sqRestrict A)

theorem circleExp_mul_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    circleMul (circleExp A) (circleExp (-A)) = 0 := by
  have h := circleExp_add_smul A 1 (-1)
  simpa using h.symm

theorem circleExp_neg_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    circleMul (circleExp (-A)) (circleExp A) = 0 := by
  have h := circleExp_add_smul A (-1) 1
  simpa using h.symm

/-- Erratum witness for `\label{p9.7}`: `E_0(\mathcal{M}_{2\times 2})` is not a connected
component of `M^0_{2\times 2}`. For `A = \mathrm{diag}(-2, -3)`, `A` is joined to `0` by a path in
`M^0_{2\times 2}` with positive determinant everywhere, yet `A \notin \mathrm{range}(E_0)`. -/
theorem prop_9_7_not_pathConnected_component_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-2, -3]
    A ∈ connectedComponentIn (circleUnitsSet 2 2) 0 ∧
      A ∉ Set.range (circleExp (m := 2) (n := 2)) := by
  intro A
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, -2]
  have h1A : 1 + sqRestrict A = M := by
    rw [sqRestrict_self]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, M] <;> norm_num
  have hdet_pos : 0 < (1 + sqRestrict A).det := by
    rw [h1A, Matrix.det_diagonal]
    norm_num
  have hA_mem : (fun i j ↦ A i j) ∈ circleUnitsSet 2 2 := hdet_pos.ne'
  obtain ⟨γ, hγ⟩ := (Matrix.isPathConnected_posDet (ι := Fin 2)).joinedIn
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (by simp) M (by rw [← h1A]; exact hdet_pos)
  have hjoined : JoinedIn (circleUnitsSet 2 2) (0 : Fin 2 → Fin 2 → ℝ) (fun i j ↦ A i j) := by
    refine ⟨⟨⟨fun t i j ↦ (γ t - (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j, ?_⟩, ?_, ?_⟩, fun t ↦ ?_⟩
    · refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      exact ((continuous_apply j).comp ((continuous_apply i).comp γ.continuous)).sub
        continuous_const
    · ext i j; simp [γ.source]
    · ext i j; simp [γ.target, ← h1A]
    · have hpt : 0 < (1 + sqRestrict (Matrix.of fun i j ↦
          (γ t - (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j)).det := by
        have heq : (Matrix.of fun i j ↦ (γ t - (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j) =
            γ t - (1 : Matrix (Fin 2) (Fin 2) ℝ) := Matrix.ext fun _ _ ↦ rfl
        rw [heq, sqRestrict_self, add_sub_cancel]
        exact hγ t
      exact hpt.ne'
  refine ⟨?_, ?_⟩
  · rw [connectedComponentIn_eq_image (zero_mem_circleUnitsSet 2 2)]
    exact ⟨⟨fun i j ↦ A i j, hA_mem⟩,
      pathComponent_subset_component _ (mem_pathComponent_iff.mpr hjoined.joined_subtype), rfl⟩
  rintro ⟨B, hB⟩
  have hM : NormedSpace.exp (sqRestrict B) = M := by
    rw [← one_add_sqRestrict_circleExp, hB, h1A]
  obtain ⟨_, N, hN⟩ := (Matrix.mem_range_exp_iff_isUnit_and_exists_sq M).mp ⟨sqRestrict B, hM⟩
  have hcomm : N * M = M * N := by rw [hN, ← pow_succ, ← pow_succ']
  have h01 : N 0 1 = 0 := by
    have h := congrFun (congrFun hcomm 0) 1
    simp [M, Matrix.mul_apply, Fin.sum_univ_two] at h
    linarith
  have h10 : N 1 0 = 0 := by
    have h := congrFun (congrFun hcomm 1) 0
    simp [M, Matrix.mul_apply, Fin.sum_univ_two] at h
    linarith
  have h00 := congrFun (congrFun hN 0) 0
  simp only [M, sq, Matrix.mul_apply, Fin.sum_univ_two, h01, h10, mul_zero, add_zero,
    Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h00
  nlinarith [sq_nonneg (N 0 0)]

/-- Erratum witness for `\label{p9.8}`: `E_0(\mathcal{M}_{2\times 2})` is not closed under circle
multiplication and therefore is not a subgroup of `M^0_{2\times 2}`. -/
theorem prop_9_8_range_circleExp_not_subgroup_witness :
    ∃ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ,
      circleMul (circleExp B₁) (circleExp B₂) ∉ Set.range (circleExp (m := 2) (n := 2)) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, -2]
  have hdet_pos : 0 < M.det := by rw [Matrix.det_diagonal]; norm_num
  obtain ⟨B₁, B₂, hM⟩ := Matrix.exists_eq_exp_mul_exp_of_det_pos_fin hdet_pos
  refine ⟨B₁, B₂, ?_⟩
  have hprod : circleMul (circleExp B₁) (circleExp B₂) = Matrix.diagonal ![-2, -3] := by
    have hsq : (1 : Matrix (Fin 2) (Fin 2) ℝ) + circleMul (circleExp B₁) (circleExp B₂) = M := by
      calc (1 : Matrix (Fin 2) (Fin 2) ℝ) + circleMul (circleExp B₁) (circleExp B₂)
          = 1 + sqRestrict (circleMul (circleExp B₁) (circleExp B₂)) := by rw [sqRestrict_self]
        _ = (1 + sqRestrict (circleExp B₁)) * (1 + sqRestrict (circleExp B₂)) :=
            one_add_sqRestrict_circleMul _ _
        _ = NormedSpace.exp (sqRestrict B₁) * NormedSpace.exp (sqRestrict B₂) := by
            rw [one_add_sqRestrict_circleExp, one_add_sqRestrict_circleExp]
        _ = NormedSpace.exp B₁ * NormedSpace.exp B₂ := by rw [sqRestrict_self, sqRestrict_self]
        _ = M := hM.symm
    have heq := congrArg (· - (1 : Matrix (Fin 2) (Fin 2) ℝ)) hsq
    rw [add_sub_cancel_left] at heq
    rw [heq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M] <;> norm_num
  rw [hprod]
  exact prop_9_7_not_pathConnected_component_witness.2

/-- Erratum witness for `(9.14)` (`\label{p9.9}`(ii)): truncating the exponential series at `i = n`
disagrees with `E_0(A)` at `m = n = 1, A = !![(1 : ℝ)]`. -/
theorem eq_9_14_finite_sum_erratum_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    (∑ i ∈ Finset.Icc 1 1, (i.factorial : ℝ)⁻¹ • dkPow A i) ≠ circleExp A := by
  intro A
  have h1 : (∑ i ∈ Finset.Icc 1 1, (i.factorial : ℝ)⁻¹ • dkPow A i) = !![(1 : ℝ)] := by
    simp [Finset.Icc_self, dkPow_one, A]
  have h2 : 1 + circleExp A = !![Real.exp 1] := by
    have hs := one_add_sqRestrict_circleExp A
    simp_rw [sqRestrict_self] at hs
    have hdiag : (A : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ (1 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j; simp [A]
    rw [hs, hdiag, Matrix.exp_diagonal]
    ext i j; fin_cases i; fin_cases j; simp [← Real.exp_eq_exp_ℝ]
  intro h
  have h3 : (1 + circleExp A) 0 0 = 2 := by
    rw [← h, h1]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one]
    norm_num
  have h4 : (1 + circleExp A) 0 0 = Real.exp 1 := by
    rw [h2]; simp
  linarith [Real.exp_one_gt_d9]

end CircleExpSec

end Papers.arxiv_2305_19794
