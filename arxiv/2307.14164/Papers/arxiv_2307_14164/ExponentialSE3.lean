module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivesh Kumar, Andreas Mueller, Patrick
   Wensing, Frank Kirchner, "Towards Continuous Time Finite Horizon LQR Control in SE(3)",
   arXiv:2307.14164 (v1), https://arxiv.org/abs/2307.14164. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.NumberTheory.Bernoulli
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Canonical Screw Coordinates on `SE(3)`, Bernoulli `dexp` Series, and Exponential Map

Formalizes Section II.A (lines 105–157) and the `SO(3)`/`SE(3)` exponential map in Section II.B
(lines 158–185) of Shivesh Kumar, Andreas Mueller, Patrick Wensing, and Frank Kirchner,
*"Towards Continuous Time Finite Horizon LQR Control in SE(3)"* (`arXiv:2307.14164v1`):

1. **Preliminaries on right-trivialized differentials and Bernoulli series** (Section II.A,
   Equations (1)–(5): `\label{diff1}`, `\label{dexpSeries}`, `\label{dexpInvSeries}`,
   `\label{dexpMat}`, `\label{dexpInvMat}`): right-trivialized differential relation
   `(D_X exp)(Y) = dexp_X(Y) exp(X)`, operator and matrix partial sums of `dexp` and `dexp⁻¹`,
   intertwining under a Lie algebra vector-representation map `hat`, and the leading first-order
   Bernoulli truncation `1 - (1 / 2) • ad_X`.
2. **Rigid-body motion via the exponential map on `SO(3)` and `SE(3)`** (Section II.B, Equation (6)
   on lines 164–178 and Equation (7) `\label{SO3exp6}` on lines 180–183):
   `3 × 3` skew-symmetric matrix representation `skew3` on `ℝ³`, Cayley–Hamilton powers of
   `skew3`, trigonometric coefficients `alphaSO3`, `betaSO3`, `gammaSO3`, Rodrigues rotation
   formula `rodriguesExp`, its orthogonality `(rodriguesExp x)ᵀ * rodriguesExp x = 1`, unit
   determinant `(rodriguesExp x).det = 1`, membership in Mathlib's canonical
   `Matrix.specialOrthogonalGroup (Fin 3) ℝ` (`rodriguesExpSO3`), the `SO(3)` right-trivialized
   differential `dexpSO3` with exact `HasDerivAt` directional derivative
   `hasDerivAt_rodriguesExp_line` instantiating Equation (1)
   (`isRightTrivializedDexp_rodriguesExp`), and the homogeneous `SE(3)` exponential map
   `se3ExpHomog`.

## Main declarations

- `Papers.«arxiv-2307.14164».ScrewIdx`, `Papers.«arxiv-2307.14164».HomogIdx`,
  `Papers.«arxiv-2307.14164».rotPart`, `Papers.«arxiv-2307.14164».transPart`,
  `Papers.«arxiv-2307.14164».screwVec`.
- `Papers.«arxiv-2307.14164».IsRightTrivializedDexp`,
  `Papers.«arxiv-2307.14164».dexpOperatorPartialSum`,
  `Papers.«arxiv-2307.14164».dexpInvOperatorPartialSum`,
  `Papers.«arxiv-2307.14164».dexpMatrixPartialSum`,
  `Papers.«arxiv-2307.14164».dexpInvMatrixPartialSum`,
  `Papers.«arxiv-2307.14164».hat_dexpMatrixPartialSum_eq`,
  `Papers.«arxiv-2307.14164».hat_dexpInvMatrixPartialSum_eq`,
  `Papers.«arxiv-2307.14164».dexpInvMatrixPartialSum_two`.
- `Papers.«arxiv-2307.14164».skew3`, `Papers.«arxiv-2307.14164».skew3_transpose`,
  `Papers.«arxiv-2307.14164».skew3_mulVec_eq_crossProduct`,
  `Papers.«arxiv-2307.14164».skew3_commutator`,
  `Papers.«arxiv-2307.14164».skew3_mul_skew3_mul_skew3`,
  `Papers.«arxiv-2307.14164».skew3_pow_three`, `Papers.«arxiv-2307.14164».skew3_pow_four`,
  `Papers.«arxiv-2307.14164».skew3_quartic_cross_sum`.
- `Papers.«arxiv-2307.14164».normSq3`, `Papers.«arxiv-2307.14164».norm3`,
  `Papers.«arxiv-2307.14164».alphaSO3`, `Papers.«arxiv-2307.14164».betaSO3`,
  `Papers.«arxiv-2307.14164».gammaSO3`, `Papers.«arxiv-2307.14164».rodriguesExp`,
  `Papers.«arxiv-2307.14164».rodriguesExp_transpose_mul_self`,
  `Papers.«arxiv-2307.14164».rodriguesExp_mul_transpose_self`,
  `Papers.«arxiv-2307.14164».rodriguesExp_det`,
  `Papers.«arxiv-2307.14164».rodriguesExpSO3`,
  `Papers.«arxiv-2307.14164».dexpSO3`,
  `Papers.«arxiv-2307.14164».hasDerivAt_rodriguesExp_line`,
  `Papers.«arxiv-2307.14164».isRightTrivializedDexp_rodriguesExp`,
  `Papers.«arxiv-2307.14164».se3ExpTrans_eq_dexpSO3_mulVec`.
- `Papers.«arxiv-2307.14164».se3ExpTransPaper`, `Papers.«arxiv-2307.14164».se3ExpTrans`,
  `Papers.«arxiv-2307.14164».se3ExpHomog`,
  `Papers.«arxiv-2307.14164».se3ExpHomog_rotPart_zero`,
  `Papers.«arxiv-2307.14164».se3ExpTransPaper_ne_se3ExpTrans_counterexample`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.14164v1`), Section II.A–B:
- Eq. (1) `\label{diff1}` (main.tex:116–124): `Papers.«arxiv-2307.14164».IsRightTrivializedDexp`,
  `Papers.«arxiv-2307.14164».isRightTrivializedDexp_iff_eq_mul_inv`,
  `Papers.«arxiv-2307.14164».hasDerivAt_rodriguesExp_line`,
  `Papers.«arxiv-2307.14164».isRightTrivializedDexp_rodriguesExp`.
- Eqs. (2)–(5) `\label{dexpSeries}`, `\label{dexpInvSeries}`, `\label{dexpMat}`,
  `\label{dexpInvMat}` (main.tex:136–156): `Papers.«arxiv-2307.14164».dexpOperatorPartialSum`,
  `Papers.«arxiv-2307.14164».dexpInvOperatorPartialSum`,
  `Papers.«arxiv-2307.14164».dexpMatrixPartialSum`,
  `Papers.«arxiv-2307.14164».dexpInvMatrixPartialSum`,
  `Papers.«arxiv-2307.14164».hat_dexpMatrixPartialSum_eq`,
  `Papers.«arxiv-2307.14164».hat_dexpInvMatrixPartialSum_eq`,
  `Papers.«arxiv-2307.14164».dexpInvMatrixPartialSum_two`.
- Eq. (6) homogeneous `SE(3)` exponential and Eq. (7) `\label{SO3exp6}` (main.tex:164–185):
  `Papers.«arxiv-2307.14164».alphaSO3`, `Papers.«arxiv-2307.14164».betaSO3`,
  `Papers.«arxiv-2307.14164».rodriguesExp`,
  `Papers.«arxiv-2307.14164».rodriguesExp_transpose_mul_self`,
  `Papers.«arxiv-2307.14164».rodriguesExp_det`,
  `Papers.«arxiv-2307.14164».rodriguesExpSO3`,
  `Papers.«arxiv-2307.14164».dexpSO3`,
  `Papers.«arxiv-2307.14164».se3ExpTransPaper`, `Papers.«arxiv-2307.14164».se3ExpTrans`,
  `Papers.«arxiv-2307.14164».se3ExpHomog`,
  `Papers.«arxiv-2307.14164».se3ExpHomog_rotPart_zero`.
-/

public section

open Matrix Finset
open scoped Matrix

namespace Papers.arxiv_2307_14164

/-! ### 1. Screw Coordinates and Block Indices -/

/-- Index type `Fin 3 ⊕ Fin 3` for 6-dimensional screw coordinates `X = (x, y) ∈ ℝ³ × ℝ³ ≅ ℝ⁶`,
twists `V ∈ se(3)`, and wrenches `W ∈ se*(3)`. -/
abbrev ScrewIdx : Type := Fin 3 ⊕ Fin 3

/-- Index type `Fin 3 ⊕ Unit` for `4 × 4` homogeneous transformation matrices in `SE(3)`. -/
abbrev HomogIdx : Type := Fin 3 ⊕ Unit

/-- Rotational (angular) component `x ∈ ℝ³` of a 6D screw vector `X = (x, y) ∈ ℝ⁶`. -/
def rotPart (X : ScrewIdx → ℝ) : Fin 3 → ℝ := fun i ↦ X (Sum.inl i)

/-- Definitional formula for `rotPart`. -/
theorem rotPart_def (X : ScrewIdx → ℝ) : rotPart X = fun i ↦ X (Sum.inl i) := by rfl

@[simp, grind =]
lemma rotPart_apply (X : ScrewIdx → ℝ) (i : Fin 3) : rotPart X i = X (Sum.inl i) := by rfl

/-- Translational (linear) component `y ∈ ℝ³` of a 6D screw vector `X = (x, y) ∈ ℝ⁶`. -/
def transPart (X : ScrewIdx → ℝ) : Fin 3 → ℝ := fun i ↦ X (Sum.inr i)

/-- Definitional formula for `transPart`. -/
theorem transPart_def (X : ScrewIdx → ℝ) : transPart X = fun i ↦ X (Sum.inr i) := by rfl

@[simp, grind =]
lemma transPart_apply (X : ScrewIdx → ℝ) (i : Fin 3) : transPart X i = X (Sum.inr i) := by rfl

/-- Assembles a 6D screw coordinate vector `X = (x, y) ∈ ℝ⁶` from its rotational part `x ∈ ℝ³`
and translational part `y ∈ ℝ³`. -/
def screwVec (x y : Fin 3 → ℝ) : ScrewIdx → ℝ := Sum.elim x y

/-- Definitional formula for `screwVec`. -/
theorem screwVec_def (x y : Fin 3 → ℝ) : screwVec x y = Sum.elim x y := by rfl

@[simp, grind =]
lemma screwVec_inl (x y : Fin 3 → ℝ) (i : Fin 3) : screwVec x y (Sum.inl i) = x i := by rfl

@[simp, grind =]
lemma screwVec_inr (x y : Fin 3 → ℝ) (i : Fin 3) : screwVec x y (Sum.inr i) = y i := by rfl

@[simp, grind =]
lemma rotPart_screwVec (x y : Fin 3 → ℝ) : rotPart (screwVec x y) = x := by rfl

@[simp, grind =]
lemma transPart_screwVec (x y : Fin 3 → ℝ) : transPart (screwVec x y) = y := by rfl

@[simp, grind =]
lemma screwVec_rotPart_transPart (X : ScrewIdx → ℝ) :
    screwVec (rotPart X) (transPart X) = X := by
  ext (i | i) <;> rfl

@[simp, grind =]
lemma rotPart_zero : rotPart (0 : ScrewIdx → ℝ) = 0 := by rfl

@[simp, grind =]
lemma transPart_zero : transPart (0 : ScrewIdx → ℝ) = 0 := by rfl

@[simp, grind =]
lemma rotPart_add (X Y : ScrewIdx → ℝ) : rotPart (X + Y) = rotPart X + rotPart Y := by rfl

@[simp, grind =]
lemma transPart_add (X Y : ScrewIdx → ℝ) : transPart (X + Y) = transPart X + transPart Y := by rfl

@[simp, grind =]
lemma rotPart_neg (X : ScrewIdx → ℝ) : rotPart (-X) = -rotPart X := by rfl

@[simp, grind =]
lemma transPart_neg (X : ScrewIdx → ℝ) : transPart (-X) = -transPart X := by rfl

@[simp, grind =]
lemma rotPart_smul (c : ℝ) (X : ScrewIdx → ℝ) : rotPart (c • X) = c • rotPart X := by rfl

@[simp, grind =]
lemma transPart_smul (c : ℝ) (X : ScrewIdx → ℝ) : transPart (c • X) = c • transPart X := by rfl

@[simp, grind =]
lemma screwVec_zero : screwVec (0 : Fin 3 → ℝ) (0 : Fin 3 → ℝ) = 0 := by
  ext (i | i) <;> rfl

@[simp, grind =]
lemma screwVec_add (x₁ y₁ x₂ y₂ : Fin 3 → ℝ) :
    screwVec (x₁ + x₂) (y₁ + y₂) = screwVec x₁ y₁ + screwVec x₂ y₂ := by
  ext (i | i) <;> rfl

@[simp, grind =]
lemma screwVec_neg (x y : Fin 3 → ℝ) :
    screwVec (-x) (-y) = -screwVec x y := by
  ext (i | i) <;> rfl

@[simp, grind =]
lemma screwVec_smul (c : ℝ) (x y : Fin 3 → ℝ) :
    screwVec (c • x) (c • y) = c • screwVec x y := by
  ext (i | i) <;> rfl

/-! ### 2. Section II.A: Right-Trivialized Differential and Bernoulli Power Series -/

section Preliminaries

variable {ι : Type*} [Fintype ι]

/-- Right-trivialized differential relation `(D_X exp)(Y) = dexp_X(Y) * exp(X)` corresponding to
Equation (1) (`\label{diff1}`) of the paper in a matrix Lie group representation. -/
def IsRightTrivializedDexp (dexpXY dExpXY expX : Matrix ι ι ℝ) : Prop :=
  dExpXY = dexpXY * expX

/-- Definitional formula for `IsRightTrivializedDexp`. -/
theorem isRightTrivializedDexp_def (dexpXY dExpXY expX : Matrix ι ι ℝ) :
    IsRightTrivializedDexp dexpXY dExpXY expX = (dExpXY = dexpXY * expX) := by rfl

@[simp, grind =]
lemma isRightTrivializedDexp_iff (dexpXY dExpXY expX : Matrix ι ι ℝ) :
    IsRightTrivializedDexp dexpXY dExpXY expX ↔ dExpXY = dexpXY * expX := Iff.rfl

/-- Right-trivialization solves uniquely for `dexp_X(Y) = (D_X exp)(Y) * (exp X)⁻¹` whenever
`exp X` is invertible. -/
theorem isRightTrivializedDexp_iff_eq_mul_inv [DecidableEq ι]
    (dexpXY dExpXY expX : Matrix ι ι ℝ) (hexp : IsUnit expX.det) :
    IsRightTrivializedDexp dexpXY dExpXY expX ↔ dexpXY = dExpXY * expX⁻¹ := by
  rw [isRightTrivializedDexp_iff]
  constructor
  · intro h
    rw [h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hexp, Matrix.mul_one]
  · intro h
    rw [h, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hexp, Matrix.mul_one]

/-- `N`-term partial sum of the operator series expansion
`dexp_{\hat{X}}(\hat{Y}) = ∑_{i=0}^∞ (1 / (i + 1)!) ad_{\hat{X}}^i(\hat{Y})`
from Equation (2) (`\label{dexpSeries}`). -/
noncomputable def dexpOperatorPartialSum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (adOp : E →ₗ[ℝ] E) (N : ℕ) (Y : E) : E :=
  ∑ i ∈ Finset.range N, ((1 : ℝ) / ((i + 1).factorial : ℝ)) • (adOp ^ i) Y

/-- Definitional formula for `dexpOperatorPartialSum`. -/
theorem dexpOperatorPartialSum_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (adOp : E →ₗ[ℝ] E) (N : ℕ) (Y : E) :
    dexpOperatorPartialSum adOp N Y =
      ∑ i ∈ Finset.range N, ((1 : ℝ) / ((i + 1).factorial : ℝ)) • (adOp ^ i) Y := by rfl

/-- `N`-term partial sum of the inverse operator series expansion
`dexp_{\hat{X}}⁻¹(\hat{Y}) = ∑_{i=0}^∞ (B_i / i!) ad_{\hat{X}}^i(\hat{Y})`
from Equation (3) (`\label{dexpInvSeries}`), where `B_i = bernoulli i` are the Bernoulli numbers
with `B_1 = -1/2`. -/
noncomputable def dexpInvOperatorPartialSum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (adOp : E →ₗ[ℝ] E) (N : ℕ) (Y : E) : E :=
  ∑ i ∈ Finset.range N, ((bernoulli i : ℝ) / (i.factorial : ℝ)) • (adOp ^ i) Y

/-- Definitional formula for `dexpInvOperatorPartialSum`. -/
theorem dexpInvOperatorPartialSum_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (adOp : E →ₗ[ℝ] E) (N : ℕ) (Y : E) :
    dexpInvOperatorPartialSum adOp N Y =
      ∑ i ∈ Finset.range N, ((bernoulli i : ℝ) / (i.factorial : ℝ)) • (adOp ^ i) Y := by rfl

/-- `N`-term partial sum of the matrix series expansion
`dexp_X = ∑_{i=0}^∞ (1 / (i + 1)!) ad_X^i` from Equation (4) (`\label{dexpMat}`). -/
noncomputable def dexpMatrixPartialSum [DecidableEq ι] (adX : Matrix ι ι ℝ) (N : ℕ) :
    Matrix ι ι ℝ :=
  ∑ i ∈ Finset.range N, ((1 : ℝ) / ((i + 1).factorial : ℝ)) • adX ^ i

/-- Definitional formula for `dexpMatrixPartialSum`. -/
theorem dexpMatrixPartialSum_def [DecidableEq ι] (adX : Matrix ι ι ℝ) (N : ℕ) :
    dexpMatrixPartialSum adX N =
      ∑ i ∈ Finset.range N, ((1 : ℝ) / ((i + 1).factorial : ℝ)) • adX ^ i := by rfl

/-- `N`-term partial sum of the inverse matrix series expansion
`dexp_X⁻¹ = ∑_{i=0}^∞ (B_i / i!) ad_X^i` from Equation (5) (`\label{dexpInvMat}`). -/
noncomputable def dexpInvMatrixPartialSum [DecidableEq ι] (adX : Matrix ι ι ℝ) (N : ℕ) :
    Matrix ι ι ℝ :=
  ∑ i ∈ Finset.range N, ((bernoulli i : ℝ) / (i.factorial : ℝ)) • adX ^ i

/-- Definitional formula for `dexpInvMatrixPartialSum`. -/
theorem dexpInvMatrixPartialSum_def [DecidableEq ι] (adX : Matrix ι ι ℝ) (N : ℕ) :
    dexpInvMatrixPartialSum adX N =
      ∑ i ∈ Finset.range N, ((bernoulli i : ℝ) / (i.factorial : ℝ)) • adX ^ i := by rfl

/-- If the vector-to-Lie-algebra map `hat` intertwines the little adjoint matrix `adX` with the
adjoint operator `adOp` via `ad_{\hat{X}}(\hat{Y}) = \widehat{ad_X Y}` (main.tex:154–156), then all
powers `adOp ^ i` and `adX ^ i` are intertwined. -/
theorem hat_ad_pow_eq [DecidableEq ι] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hat : (ι → ℝ) →ₗ[ℝ] E) (adOp : E →ₗ[ℝ] E) (adX : Matrix ι ι ℝ)
    (hinter : ∀ Y : ι → ℝ, adOp (hat Y) = hat (adX *ᵥ Y)) (i : ℕ) (Y : ι → ℝ) :
    (adOp ^ i) (hat Y) = hat ((adX ^ i) *ᵥ Y) := by
  induction i generalizing Y with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, hinter, mulVec_mulVec, ← pow_succ']

private lemma sum_smul_pow_mulVec [DecidableEq ι] (c : ℕ → ℝ) (adX : Matrix ι ι ℝ) (N : ℕ)
    (Y : ι → ℝ) :
    (∑ i ∈ Finset.range N, c i • adX ^ i) *ᵥ Y =
      ∑ i ∈ Finset.range N, c i • ((adX ^ i) *ᵥ Y) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mulVec, smul_mulVec, ih]

/-- Equivalence of the operator series expansion (2) (`\label{dexpSeries}`) and the matrix series
expansion (4) (`\label{dexpMat}`) under `ad_{\hat{X}}(\hat{Y}) = \widehat{ad_X Y}`. -/
theorem hat_dexpMatrixPartialSum_eq [DecidableEq ι] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hat : (ι → ℝ) →ₗ[ℝ] E) (adOp : E →ₗ[ℝ] E) (adX : Matrix ι ι ℝ)
    (hinter : ∀ Y : ι → ℝ, adOp (hat Y) = hat (adX *ᵥ Y)) (N : ℕ) (Y : ι → ℝ) :
    hat (dexpMatrixPartialSum adX N *ᵥ Y) = dexpOperatorPartialSum adOp N (hat Y) := by
  rw [dexpMatrixPartialSum_def, dexpOperatorPartialSum_def, sum_smul_pow_mulVec, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, hat_ad_pow_eq hat adOp adX hinter i Y]

/-- Equivalence of the inverse operator series expansion (3) (`\label{dexpInvSeries}`) and the
inverse matrix series expansion (5) (`\label{dexpInvMat}`) under
`ad_{\hat{X}}(\hat{Y}) = \widehat{ad_X Y}`. -/
theorem hat_dexpInvMatrixPartialSum_eq [DecidableEq ι] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hat : (ι → ℝ) →ₗ[ℝ] E) (adOp : E →ₗ[ℝ] E) (adX : Matrix ι ι ℝ)
    (hinter : ∀ Y : ι → ℝ, adOp (hat Y) = hat (adX *ᵥ Y)) (N : ℕ) (Y : ι → ℝ) :
    hat (dexpInvMatrixPartialSum adX N *ᵥ Y) = dexpInvOperatorPartialSum adOp N (hat Y) := by
  rw [dexpInvMatrixPartialSum_def, dexpInvOperatorPartialSum_def, sum_smul_pow_mulVec, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, hat_ad_pow_eq hat adOp adX hinter i Y]

/-- Two-term truncation of the inverse `dexp` Bernoulli series (5) (`\label{dexpInvMat}`),
yielding `I - (1 / 2) ad_X` since `B_0 = 1` and `B_1 = -1/2`. -/
theorem dexpInvMatrixPartialSum_two [DecidableEq ι] (adX : Matrix ι ι ℝ) :
    dexpInvMatrixPartialSum adX 2 = 1 - (1 / 2 : ℝ) • adX := by
  rw [dexpInvMatrixPartialSum_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [bernoulli_zero, Rat.cast_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
    one_smul, bernoulli_one, Nat.factorial_one, pow_one]
  ext i j
  simp [sub_eq_add_neg]
  ring

end Preliminaries

/-! ### 3. Section II.B: `so(3)` Skew-Symmetric Operator, Rodrigues Formula, and `SE(3)` `dexp⁻¹` -/

/-- The `3 × 3` skew-symmetric matrix `\tilde{\mathbf{x}} ∈ so(3)` associated to `x ∈ ℝ³`, such
that `\tilde{\mathbf{x}} \mathbf{y} = \mathbf{x} × \mathbf{y}`. -/
def skew3 (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -x 2
    | 0, 2 => x 1
    | 1, 0 => x 2
    | 1, 1 => 0
    | 1, 2 => -x 0
    | 2, 0 => -x 1
    | 2, 1 => x 0
    | 2, 2 => 0

/-- Definitional formula for `skew3`. -/
theorem skew3_def (x : Fin 3 → ℝ) :
    skew3 x =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => -x 2
        | 0, 2 => x 1
        | 1, 0 => x 2
        | 1, 1 => 0
        | 1, 2 => -x 0
        | 2, 0 => -x 1
        | 2, 1 => x 0
        | 2, 2 => 0 := by rfl

@[simp, grind =]
lemma skew3_zero : skew3 (0 : Fin 3 → ℝ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew3]

@[simp, grind =]
lemma skew3_neg (x : Fin 3 → ℝ) : skew3 (-x) = -skew3 x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew3]

@[simp, grind =]
lemma skew3_add (x y : Fin 3 → ℝ) : skew3 (x + y) = skew3 x + skew3 y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew3] <;> ring

@[simp, grind =]
lemma skew3_sub (x y : Fin 3 → ℝ) : skew3 (x - y) = skew3 x - skew3 y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew3] <;> ring

@[simp, grind =]
lemma skew3_smul (c : ℝ) (x : Fin 3 → ℝ) : skew3 (c • x) = c • skew3 x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew3, mul_neg]

/-- Skew-symmetry `(\tilde{\mathbf{x}})^T = -\tilde{\mathbf{x}}` of `skew3 x`. -/
@[simp, grind =]
theorem skew3_transpose (x : Fin 3 → ℝ) : (skew3 x)ᵀ = -skew3 x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew3]

/-- Matrix-vector multiplication by `skew3 x` coincides with the 3D cross product
`\tilde{\mathbf{x}} \mathbf{y} = \mathbf{x} × \mathbf{y}`. -/
theorem skew3_mulVec_eq_crossProduct (x y : Fin 3 → ℝ) :
    skew3 x *ᵥ y = crossProduct x y := by
  ext i
  fin_cases i <;> simp [skew3, mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

/-- Lie bracket isomorphism
`[\tilde{\mathbf{x}}, \tilde{\mathbf{y}}] = \widetilde{\mathbf{x} × \mathbf{y}}` for `so(3)`. -/
theorem skew3_commutator (x y : Fin 3 → ℝ) :
    skew3 x * skew3 y - skew3 y * skew3 x = skew3 (crossProduct x y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skew3, Matrix.mul_apply, Fin.sum_univ_three, cross_apply] <;> ring

/-- Triple product identity
`\tilde{\mathbf{x}} \tilde{\mathbf{y}} \tilde{\mathbf{x}} =
-(\mathbf{x}^T \mathbf{y}) \tilde{\mathbf{x}}`
for `3 × 3` skew-symmetric matrices. -/
theorem skew3_mul_skew3_mul_skew3 (x y : Fin 3 → ℝ) :
    skew3 x * skew3 y * skew3 x = -(x ⬝ᵥ y) • skew3 x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skew3, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- Cubic Cayley–Hamilton identity
`\tilde{\mathbf{x}}^3 = -\|\mathbf{x}\|^2 \tilde{\mathbf{x}}` on `so(3)`. -/
theorem skew3_pow_three (x : Fin 3 → ℝ) :
    (skew3 x) ^ 3 = -(x ⬝ᵥ x) • skew3 x := by
  have h : (skew3 x) ^ 3 = skew3 x * skew3 x * skew3 x := by
    rw [pow_succ, pow_two]
  rw [h, skew3_mul_skew3_mul_skew3]

/-- Quartic Cayley–Hamilton identity
`\tilde{\mathbf{x}}^4 = -\|\mathbf{x}\|^2 \tilde{\mathbf{x}}^2` on `so(3)`. -/
theorem skew3_pow_four (x : Fin 3 → ℝ) :
    (skew3 x) ^ 4 = -(x ⬝ᵥ x) • (skew3 x) ^ 2 := by
  calc
    (skew3 x) ^ 4 = (skew3 x) ^ 3 * skew3 x := by rw [pow_succ]
    _ = (-(x ⬝ᵥ x) • skew3 x) * skew3 x := by rw [skew3_pow_three]
    _ = -(x ⬝ᵥ x) • (skew3 x) ^ 2 := by rw [smul_mul, ← pow_two]

/-- Quartic cross-power identity
`\tilde{\mathbf{x}}^3 \tilde{\mathbf{y}} +
\tilde{\mathbf{x}}^2 \tilde{\mathbf{y}} \tilde{\mathbf{x}} +
\tilde{\mathbf{x}} \tilde{\mathbf{y}} \tilde{\mathbf{x}}^2 +
\tilde{\mathbf{y}} \tilde{\mathbf{x}}^3 =
-\|\mathbf{x}\|^2 (\tilde{\mathbf{x}} \tilde{\mathbf{y}} + \tilde{\mathbf{y}} \tilde{\mathbf{x}}) -
2 (\mathbf{x}^T \mathbf{y}) \tilde{\mathbf{x}}^2`,
used to reduce the bottom-left block of `ad_X^4` on `SE(3)`. -/
theorem skew3_quartic_cross_sum (x y : Fin 3 → ℝ) :
    (skew3 x) ^ 3 * skew3 y + (skew3 x) ^ 2 * skew3 y * skew3 x +
      skew3 x * skew3 y * (skew3 x) ^ 2 + skew3 y * (skew3 x) ^ 3 =
      -(x ⬝ᵥ x) • (skew3 x * skew3 y + skew3 y * skew3 x) -
        (2 * (x ⬝ᵥ y)) • (skew3 x) ^ 2 := by
  have h1 : (skew3 x) ^ 3 * skew3 y = -(x ⬝ᵥ x) • (skew3 x * skew3 y) := by
    rw [skew3_pow_three, smul_mul]
  have h2 : skew3 y * (skew3 x) ^ 3 = -(x ⬝ᵥ x) • (skew3 y * skew3 x) := by
    rw [skew3_pow_three, Matrix.mul_smul]
  have h3 : (skew3 x) ^ 2 * skew3 y * skew3 x = -(x ⬝ᵥ y) • (skew3 x) ^ 2 := by
    calc
      (skew3 x) ^ 2 * skew3 y * skew3 x = skew3 x * (skew3 x * skew3 y * skew3 x) := by
        noncomm_ring
      _ = skew3 x * (-(x ⬝ᵥ y) • skew3 x) := by rw [skew3_mul_skew3_mul_skew3]
      _ = -(x ⬝ᵥ y) • (skew3 x) ^ 2 := by rw [Matrix.mul_smul, ← pow_two]
  have h4 : skew3 x * skew3 y * (skew3 x) ^ 2 = -(x ⬝ᵥ y) • (skew3 x) ^ 2 := by
    calc
      skew3 x * skew3 y * (skew3 x) ^ 2 = (skew3 x * skew3 y * skew3 x) * skew3 x := by
        noncomm_ring
      _ = (-(x ⬝ᵥ y) • skew3 x) * skew3 x := by rw [skew3_mul_skew3_mul_skew3]
      _ = -(x ⬝ᵥ y) • (skew3 x) ^ 2 := by rw [smul_mul, ← pow_two]
  rw [h1, h2, h3, h4]
  ext i j
  simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
  ring

/-- Squared Euclidean norm `\|\mathbf{x}\|^2 = \mathbf{x}^T \mathbf{x}` on `ℝ³`. -/
def normSq3 (x : Fin 3 → ℝ) : ℝ := x ⬝ᵥ x

/-- Definitional formula for `normSq3`. -/
theorem normSq3_def (x : Fin 3 → ℝ) : normSq3 x = x ⬝ᵥ x := by rfl

@[simp, grind =]
lemma normSq3_zero : normSq3 0 = 0 := by simp [normSq3]

@[simp, grind =]
lemma normSq3_neg (x : Fin 3 → ℝ) : normSq3 (-x) = normSq3 x := by simp [normSq3]

theorem normSq3_nonneg (x : Fin 3 → ℝ) : 0 ≤ normSq3 x := by
  rw [normSq3_def, dotProduct, Fin.sum_univ_three]
  nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]

/-- Euclidean norm `\|\mathbf{x}\| = \sqrt{\mathbf{x}^T \mathbf{x}}` on `ℝ³`. -/
noncomputable def norm3 (x : Fin 3 → ℝ) : ℝ := Real.sqrt (normSq3 x)

/-- Definitional formula for `norm3`. -/
theorem norm3_def (x : Fin 3 → ℝ) : norm3 x = Real.sqrt (normSq3 x) := by rfl

@[simp, grind =]
lemma norm3_zero : norm3 0 = 0 := by simp [norm3]

@[simp, grind =]
lemma norm3_neg (x : Fin 3 → ℝ) : norm3 (-x) = norm3 x := by simp [norm3]

theorem norm3_nonneg (x : Fin 3 → ℝ) : 0 ≤ norm3 x := Real.sqrt_nonneg _

@[simp, grind =]
theorem norm3_sq (x : Fin 3 → ℝ) : (norm3 x) ^ 2 = normSq3 x :=
  Real.sq_sqrt (normSq3_nonneg x)

/-- Trigonometric coefficient `\alpha(\mathbf{x}) := \mathrm{sinc}(\|\mathbf{x}\|)` from
Equation (7) (`\label{SO3exp6}`, main.tex:184). -/
noncomputable def alphaSO3 (x : Fin 3 → ℝ) : ℝ := Real.sinc (norm3 x)

/-- Definitional formula for `alphaSO3`. -/
theorem alphaSO3_def (x : Fin 3 → ℝ) : alphaSO3 x = Real.sinc (norm3 x) := by rfl

@[simp, grind =]
lemma alphaSO3_zero : alphaSO3 0 = 1 := by simp [alphaSO3]

@[simp, grind =]
lemma alphaSO3_neg (x : Fin 3 → ℝ) : alphaSO3 (-x) = alphaSO3 x := by simp [alphaSO3]

/-- Trigonometric coefficient `\beta(\mathbf{x}) := \mathrm{sinc}^2(\|\mathbf{x}\| / 2)` from
Equation (7) (`\label{SO3exp6}`, main.tex:184–185). -/
noncomputable def betaSO3 (x : Fin 3 → ℝ) : ℝ := (Real.sinc (norm3 x / 2)) ^ 2

/-- Definitional formula for `betaSO3`. -/
theorem betaSO3_def (x : Fin 3 → ℝ) : betaSO3 x = (Real.sinc (norm3 x / 2)) ^ 2 := by rfl

@[simp, grind =]
lemma betaSO3_zero : betaSO3 0 = 1 := by simp [betaSO3]

@[simp, grind =]
lemma betaSO3_neg (x : Fin 3 → ℝ) : betaSO3 (-x) = betaSO3 x := by simp [betaSO3]

theorem betaSO3_nonneg (x : Fin 3 → ℝ) : 0 ≤ betaSO3 x := sq_nonneg _

/-- Trigonometric coefficient `\gamma(\mathbf{x}) := \alpha(\mathbf{x}) / \beta(\mathbf{x})` from
main.tex:222. -/
noncomputable def gammaSO3 (x : Fin 3 → ℝ) : ℝ := alphaSO3 x / betaSO3 x

/-- Definitional formula for `gammaSO3`. -/
theorem gammaSO3_def (x : Fin 3 → ℝ) : gammaSO3 x = alphaSO3 x / betaSO3 x := by rfl

@[simp, grind =]
lemma gammaSO3_zero : gammaSO3 0 = 1 := by simp [gammaSO3]

@[simp, grind =]
lemma gammaSO3_neg (x : Fin 3 → ℝ) : gammaSO3 (-x) = gammaSO3 x := by simp [gammaSO3]

/-- Fundamental trigonometric identity
`\alpha(\mathbf{x})^2 + \tfrac{1}{4} \|\mathbf{x}\|^2 \beta(\mathbf{x})^2 = \beta(\mathbf{x})`,
valid unconditionally for all `x ∈ ℝ³`. -/
theorem alphaSO3_sq_add_quarter_normSq3_mul_betaSO3_sq (x : Fin 3 → ℝ) :
    (alphaSO3 x) ^ 2 + (normSq3 x / 4) * (betaSO3 x) ^ 2 = betaSO3 x := by
  rw [alphaSO3_def, betaSO3_def, ← norm3_sq]
  set r := norm3 x
  by_cases hr : r = 0
  · simp [hr]
  · have hr2 : r / 2 ≠ 0 := div_ne_zero hr two_ne_zero
    have hsin : Real.sin r = 2 * Real.sin (r / 2) * Real.cos (r / 2) := by
      have h2 : r = 2 * (r / 2) := by ring
      conv_lhs => rw [h2]
      exact Real.sin_two_mul (r / 2)
    have hsinc_r : Real.sinc r = Real.sinc (r / 2) * Real.cos (r / 2) := by
      rw [Real.sinc_of_ne_zero hr, Real.sinc_of_ne_zero hr2, hsin]
      field_simp
    have hsinc_r2 : (r / 2) * Real.sinc (r / 2) = Real.sin (r / 2) := by
      rw [Real.sinc_of_ne_zero hr2, mul_div_cancel₀ _ hr2]
    have hterm : (r ^ 2 / 4) * ((Real.sinc (r / 2)) ^ 2) ^ 2 =
        (Real.sinc (r / 2)) ^ 2 * (Real.sin (r / 2)) ^ 2 := by
      calc
        (r ^ 2 / 4) * ((Real.sinc (r / 2)) ^ 2) ^ 2 =
            (Real.sinc (r / 2)) ^ 2 * ((r / 2) * Real.sinc (r / 2)) ^ 2 := by ring
        _ = (Real.sinc (r / 2)) ^ 2 * (Real.sin (r / 2)) ^ 2 := by rw [hsinc_r2]
    rw [hsinc_r, mul_pow, hterm, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

/-- Quotient trigonometric identity
`\gamma(\mathbf{x})^2 + \|\mathbf{x}\|^2 / 4 = 1 / \beta(\mathbf{x})`
whenever `\beta(\mathbf{x}) ≠ 0`, relating the `SO(3)` and `SE(3)` directional derivative
coefficients. -/
theorem gammaSO3_sq_add_quarter_normSq3 {x : Fin 3 → ℝ} (hβ : betaSO3 x ≠ 0) :
    (gammaSO3 x) ^ 2 + normSq3 x / 4 = 1 / betaSO3 x := by
  have h := alphaSO3_sq_add_quarter_normSq3_mul_betaSO3_sq x
  rw [gammaSO3_def, div_pow]
  apply mul_right_cancel₀ (pow_ne_zero 2 hβ)
  calc
    ((alphaSO3 x) ^ 2 / (betaSO3 x) ^ 2 + normSq3 x / 4) * (betaSO3 x) ^ 2 =
        (alphaSO3 x) ^ 2 + (normSq3 x / 4) * (betaSO3 x) ^ 2 := by
      rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hβ)]
    _ = betaSO3 x := h
    _ = 1 / betaSO3 x * (betaSO3 x) ^ 2 := by
      rw [sq, ← mul_assoc, one_div_mul_cancel hβ, one_mul]

/-- Rodrigues rotation formula
`R(\mathbf{x}) = I + \alpha \tilde{\mathbf{x}} + \tfrac{1}{2} \beta \tilde{\mathbf{x}}^2`
from Equation (7) (`\label{SO3exp6}`, main.tex:181–182). -/
noncomputable def rodriguesExp (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + alphaSO3 x • skew3 x + (betaSO3 x / 2) • (skew3 x) ^ 2

/-- Definitional formula for `rodriguesExp`. -/
theorem rodriguesExp_def (x : Fin 3 → ℝ) :
    rodriguesExp x = 1 + alphaSO3 x • skew3 x + (betaSO3 x / 2) • (skew3 x) ^ 2 := by rfl

@[simp, grind =]
lemma rodriguesExp_zero : rodriguesExp 0 = 1 := by
  simp [rodriguesExp]

/-- Negating the rotation vector transposes the Rodrigues rotation matrix:
`R(-\mathbf{x}) = R(\mathbf{x})^T`. -/
theorem rodriguesExp_neg (x : Fin 3 → ℝ) :
    rodriguesExp (-x) = (rodriguesExp x)ᵀ := by
  have hsq : ((skew3 x) ^ 2)ᵀ = (skew3 x) ^ 2 := by
    rw [pow_two, transpose_mul, skew3_transpose, neg_mul_neg, ← pow_two]
  rw [rodriguesExp_def, rodriguesExp_def, transpose_add, transpose_add, transpose_one,
    transpose_smul, transpose_smul, skew3_transpose, hsq, alphaSO3_neg, betaSO3_neg, skew3_neg,
    neg_sq]

/-- Left orthogonality `R(\mathbf{x})^T R(\mathbf{x}) = I` of the Rodrigues rotation matrix (7)
(`\label{SO3exp6}`) for all `x ∈ ℝ³`. -/
theorem rodriguesExp_transpose_mul_self (x : Fin 3 → ℝ) :
    (rodriguesExp x)ᵀ * rodriguesExp x = 1 := by
  rw [← rodriguesExp_neg]
  have htrig := alphaSO3_sq_add_quarter_normSq3_mul_betaSO3_sq x
  rw [normSq3_def, dotProduct, Fin.sum_univ_three] at htrig
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rodriguesExp_def, skew3, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination (x 2 ^ 2 + x 1 ^ 2) * htrig
  · linear_combination (-(x 0 * x 1)) * htrig
  · linear_combination (-(x 0 * x 2)) * htrig
  · linear_combination (-(x 0 * x 1)) * htrig
  · linear_combination (x 2 ^ 2 + x 0 ^ 2) * htrig
  · linear_combination (-(x 1 * x 2)) * htrig
  · linear_combination (-(x 0 * x 2)) * htrig
  · linear_combination (-(x 1 * x 2)) * htrig
  · linear_combination (x 1 ^ 2 + x 0 ^ 2) * htrig

/-- Right orthogonality `R(\mathbf{x}) R(\mathbf{x})^T = I` of the Rodrigues rotation matrix (7)
(`\label{SO3exp6}`) for all `x ∈ ℝ³`. -/
theorem rodriguesExp_mul_transpose_self (x : Fin 3 → ℝ) :
    rodriguesExp x * (rodriguesExp x)ᵀ = 1 := by
  have h := rodriguesExp_transpose_mul_self (-x)
  have hneg := rodriguesExp_neg x
  rwa [hneg, transpose_transpose] at h

/-- Unit determinant `\det R(\mathbf{x}) = 1` of the Rodrigues rotation matrix (7)
(`\label{SO3exp6}`) for all `x ∈ ℝ³`. -/
theorem rodriguesExp_det (x : Fin 3 → ℝ) :
    (rodriguesExp x).det = 1 := by
  have htrig := alphaSO3_sq_add_quarter_normSq3_mul_betaSO3_sq x
  rw [normSq3_def, dotProduct, Fin.sum_univ_three] at htrig
  rw [Matrix.det_fin_three]
  simp only [rodriguesExp_def, skew3_def, pow_two, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue,
    smul_eq_mul, ↓reduceIte,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  linear_combination (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * htrig

/-- Membership of the Rodrigues rotation matrix (7) in Mathlib's canonical special orthogonal group
`SO(3) = Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rodriguesExp_mem_specialOrthogonalGroup (x : Fin 3 → ℝ) :
    rodriguesExp x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine ⟨?_, rodriguesExp_det x⟩
  change rodriguesExp x ∈ Matrix.unitaryGroup (Fin 3) ℝ
  rw [Matrix.mem_unitaryGroup_iff']
  simpa [Matrix.star_eq_conjTranspose] using rodriguesExp_transpose_mul_self x

/-- Canonical `SO(3)`-valued Rodrigues exponential map `\exp : \mathbb{R}^3 \to SO(3)` bundling
Equation (7) (`\label{SO3exp6}`) into `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
noncomputable def rodriguesExpSO3 (x : Fin 3 → ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨rodriguesExp x, rodriguesExp_mem_specialOrthogonalGroup x⟩

/-- Definitional formula for `rodriguesExpSO3`. -/
theorem rodriguesExpSO3_def (x : Fin 3 → ℝ) :
    rodriguesExpSO3 x = ⟨rodriguesExp x, rodriguesExp_mem_specialOrthogonalGroup x⟩ := by rfl

@[simp, grind =]
lemma coe_rodriguesExpSO3 (x : Fin 3 → ℝ) :
    (rodriguesExpSO3 x : Matrix (Fin 3) (Fin 3) ℝ) = rodriguesExp x := by rfl

/-- Closed-form right-trivialized differential `\mathbf{dexp}_{\mathbf{x}}` on `SO(3)`:
`I + \tfrac{1}{2}\beta \tilde{\mathbf{x}} +
\tfrac{1 - \alpha}{\|\mathbf{x}\|^2}\tilde{\mathbf{x}}^2`
for `x ≠ 0` and `I` at `x = 0`. -/
noncomputable def dexpSO3 (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if x = 0 then 1
  else 1 + (betaSO3 x / 2) • skew3 x +
    ((1 - alphaSO3 x) / normSq3 x) • (skew3 x) ^ 2

/-- Definitional formula for `dexpSO3`. -/
theorem dexpSO3_def (x : Fin 3 → ℝ) :
    dexpSO3 x =
      if x = 0 then 1
      else 1 + (betaSO3 x / 2) • skew3 x +
        ((1 - alphaSO3 x) / normSq3 x) • (skew3 x) ^ 2 := by
  rfl

@[simp, grind =]
lemma dexpSO3_zero : dexpSO3 0 = 1 := by simp [dexpSO3]

/-- Squared Euclidean norm on `ℝ³` vanishes if and only if the vector is zero. -/
theorem normSq3_eq_zero_iff (x : Fin 3 → ℝ) : normSq3 x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    have hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 0 := by
      simpa [normSq3_def, dotProduct, Fin.sum_univ_three, sq] using h0
    ext i
    fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Pi.zero_apply]
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  · rintro rfl
    exact normSq3_zero

/-- Vector triple-product expansion of `\tilde{\mathbf{x}}^2 \mathbf{y}`:
`\tilde{\mathbf{x}}^2 \mathbf{y} = (\mathbf{x}^T \mathbf{y})\mathbf{x} -
\|\mathbf{x}\|^2\mathbf{y}`. -/
theorem skew3_sq_mulVec (x y : Fin 3 → ℝ) :
    (skew3 x) ^ 2 *ᵥ y = (x ⬝ᵥ y) • x - normSq3 x • y := by
  ext i
  fin_cases i <;>
    simp [skew3_def, normSq3_def, pow_two, mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_three] <;> ring

private lemma hasDerivAt_mul_continuousAt_zero {h : ℝ → ℝ} (hc : ContinuousAt h 0) :
    HasDerivAt (fun t : ℝ ↦ t * h t) (h 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have heq : Set.EqOn (slope (fun t : ℝ ↦ t * h t) 0) h ({0}ᶜ) := by
    intro t ht
    have ht' : t ≠ 0 := ht
    simp [slope, vsub_eq_sub, ht']
  exact (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (Filter.eventually_iff_exists_mem.mpr ⟨{0}ᶜ, self_mem_nhdsWithin, fun t ht ↦ (heq ht).symm⟩)

private lemma betaSO3_half_eq_one_sub_cos_div {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    betaSO3 x / 2 = (1 - Real.cos (norm3 x)) / normSq3 x := by
  have hr2 : normSq3 x ≠ 0 := mt (normSq3_eq_zero_iff x).mp hx
  have hr_pos : 0 < norm3 x := Real.sqrt_pos.mpr (lt_of_le_of_ne (normSq3_nonneg x) hr2.symm)
  have hr_ne : norm3 x ≠ 0 := hr_pos.ne'
  have hr2_ne : norm3 x / 2 ≠ 0 := by positivity
  rw [betaSO3_def, Real.sinc_of_ne_zero hr2_ne, div_pow, ← norm3_sq x]
  have hcos : 1 - Real.cos (norm3 x) = 2 * Real.sin (norm3 x / 2) ^ 2 := by
    have h := Real.cos_two_mul' (norm3 x / 2)
    have h2 : 2 * (norm3 x / 2) = norm3 x := by ring
    rw [h2] at h
    linarith [Real.sin_sq_add_cos_sq (norm3 x / 2)]
  rw [hcos]
  field_simp [hr_ne]

private lemma skew3_dexpSO3_mul_rodriguesExp {x : Fin 3 → ℝ} (hx : x ≠ 0) (y : Fin 3 → ℝ) :
    ((x ⬝ᵥ y) * (1 - alphaSO3 x) / normSq3 x - (x ⬝ᵥ y) / 2 * betaSO3 x) • skew3 x +
        alphaSO3 x • skew3 y +
        ((x ⬝ᵥ y) * (alphaSO3 x - betaSO3 x) / normSq3 x) • (skew3 x) ^ 2 +
        (betaSO3 x / 2) • (skew3 x * skew3 y + skew3 y * skew3 x) =
      skew3 (dexpSO3 x *ᵥ y) * rodriguesExp x := by
  have hr2 : normSq3 x ≠ 0 := mt (normSq3_eq_zero_iff x).mp hx
  have htrig := alphaSO3_sq_add_quarter_normSq3_mul_betaSO3_sq x
  have hz : dexpSO3 x *ᵥ y =
      alphaSO3 x • y + (betaSO3 x / 2) • crossProduct x y +
        ((x ⬝ᵥ y) * (1 - alphaSO3 x) / normSq3 x) • x := by
    rw [dexpSO3_def]
    simp only [hx, ↓reduceIte, add_mulVec, one_mulVec, smul_mulVec, skew3_mulVec_eq_crossProduct,
      skew3_sq_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hr2]
    ring
  have hsz : skew3 (dexpSO3 x *ᵥ y) =
      alphaSO3 x • skew3 y + (betaSO3 x / 2) • (skew3 x * skew3 y - skew3 y * skew3 x) +
        ((x ⬝ᵥ y) * (1 - alphaSO3 x) / normSq3 x) • skew3 x := by
    rw [hz, skew3_add, skew3_add, skew3_smul, skew3_smul, skew3_smul, ← skew3_commutator]
  have hX3 : (skew3 x) ^ 2 * skew3 x = -(normSq3 x) • skew3 x := by
    rw [← pow_succ, skew3_pow_three, normSq3_def]
  have hX3' : skew3 x * (skew3 x) ^ 2 = -(normSq3 x) • skew3 x := by
    rw [pow_two, ← Matrix.mul_assoc, ← pow_two, hX3]
  have hXYX : skew3 x * skew3 y * skew3 x = -(x ⬝ᵥ y) • skew3 x := skew3_mul_skew3_mul_skew3 x y
  have hXYX2 : skew3 x * skew3 y * (skew3 x) ^ 2 = -(x ⬝ᵥ y) • (skew3 x) ^ 2 := by
    rw [pow_two, ← Matrix.mul_assoc, hXYX, smul_mul, ← pow_two]
  have hYX2_mul_X : (skew3 y * skew3 x) * (skew3 x) ^ 2 = -(normSq3 x) • (skew3 y * skew3 x) := by
    rw [Matrix.mul_assoc, hX3', Matrix.mul_smul]
  have hYX_mul_X : (skew3 y * skew3 x) * skew3 x = skew3 y * (skew3 x) ^ 2 := by
    rw [Matrix.mul_assoc, ← pow_two]
  rw [hsz, rodriguesExp_def]
  simp only [add_mul, mul_add, mul_one, smul_mul, Matrix.mul_smul, sub_mul, ← pow_two, hX3', hXYX,
    hXYX2, hYX2_mul_X, hYX_mul_X]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hr2]
  linear_combination
    (4 * (x ⬝ᵥ y) * ((skew3 x) ^ 2) i j - 4 * (skew3 y * skew3 x) i j * normSq3 x) * htrig

/-- **Analytic right-trivialized directional derivative of the Rodrigues exponential map** on
`SO(3)` (Equation (1) `\label{diff1}` instantiated on Equation (7) `\label{SO3exp6}`,
main.tex:116–133, 180–183): for every `\mathbf{x}, \mathbf{y} \in \mathbb{R}^3` (including
`\mathbf{x} = \mathbf{0}`),
`\frac{d}{dt}\big|_{t=0} R(\mathbf{x} + t\mathbf{y}) =
\widetilde{\mathbf{dexp}_{\mathbf{x}}\mathbf{y}} R(\mathbf{x})`. -/
theorem hasDerivAt_rodriguesExp_line (x y : Fin 3 → ℝ) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ rodriguesExp (x + t • y) i j)
      ((skew3 (dexpSO3 x *ᵥ y) * rodriguesExp x) i j) 0 := by
  by_cases hx : x = 0
  · subst hx
    have hfun : (fun t : ℝ ↦ rodriguesExp (0 + t • y) i j) =
        fun t ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
          t * (alphaSO3 (t • y) * skew3 y i j) +
          t * (t * ((betaSO3 (t • y) / 2) * ((skew3 y) ^ 2) i j)) := by
      ext t
      rw [zero_add, rodriguesExp_def, skew3_smul, smul_pow]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    have hcont_norm : Continuous fun t : ℝ ↦ norm3 (t • y) := by
      have hsq : Continuous fun t : ℝ ↦ normSq3 (t • y) := by
        have h : (fun t : ℝ ↦ normSq3 (t • y)) = fun t ↦ t ^ 2 * normSq3 y := by
          ext t; simp [normSq3_def, dotProduct, Fin.sum_univ_three]; ring
        rw [h]
        fun_prop
      exact Real.continuous_sqrt.comp hsq
    have hcont_α : Continuous fun t : ℝ ↦ alphaSO3 (t • y) :=
      Real.continuous_sinc.comp hcont_norm
    have hcont_β : Continuous fun t : ℝ ↦ betaSO3 (t • y) :=
      (Real.continuous_sinc.comp (hcont_norm.div_const 2)).pow 2
    have hd1 : HasDerivAt (fun t : ℝ ↦ t * (alphaSO3 (t • y) * skew3 y i j))
        (alphaSO3 ((0 : ℝ) • y) * skew3 y i j) 0 :=
      hasDerivAt_mul_continuousAt_zero (hcont_α.continuousAt.mul continuousAt_const)
    have hd2 : HasDerivAt (fun t : ℝ ↦ t * (t * ((betaSO3 (t • y) / 2) * ((skew3 y) ^ 2) i j)))
        (0 * ((betaSO3 ((0 : ℝ) • y) / 2) * ((skew3 y) ^ 2) i j)) 0 :=
      hasDerivAt_mul_continuousAt_zero
        (continuousAt_id.mul ((hcont_β.continuousAt.div_const 2).mul continuousAt_const))
    have htot :=
      ((hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).fun_add hd1).fun_add hd2
    refine htot.congr_deriv ?_
    simp
  · have hr2_ne : normSq3 x ≠ 0 := mt (normSq3_eq_zero_iff x).mp hx
    have hr2_pos : 0 < normSq3 x := lt_of_le_of_ne (normSq3_nonneg x) hr2_ne.symm
    have hr_pos : 0 < norm3 x := Real.sqrt_pos.mpr hr2_pos
    have hr_ne : norm3 x ≠ 0 := hr_pos.ne'
    have hf : HasDerivAt (fun t : ℝ ↦ normSq3 (x + t • y)) (2 * (x ⬝ᵥ y)) 0 := by
      have h : (fun t : ℝ ↦ normSq3 (x + t • y)) =
          fun t ↦ normSq3 x + 2 * (x ⬝ᵥ y) * t + normSq3 y * t ^ 2 := by
        ext t; simp [normSq3_def, dotProduct, Fin.sum_univ_three]; ring
      rw [h]
      have h1 : HasDerivAt (fun t : ℝ ↦ normSq3 x + 2 * (x ⬝ᵥ y) * t) (2 * (x ⬝ᵥ y)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (x ⬝ᵥ y))).const_add (normSq3 x)
      have h2 : HasDerivAt (fun t : ℝ ↦ normSq3 y * t ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (normSq3 y))
      simpa using h1.fun_add h2
    have hg : HasDerivAt (fun t : ℝ ↦ norm3 (x + t • y)) ((x ⬝ᵥ y) / norm3 x) 0 := by
      have h := hf.sqrt (by simpa using hr2_ne)
      refine h.congr_deriv ?_
      rw [zero_smul, add_zero, ← norm3_def]
      field_simp [hr_ne]
    have hne_ev : ∀ᶠ t : ℝ in nhds 0, x + t • y ≠ 0 := by
      have hpos_ev : ∀ᶠ t : ℝ in nhds 0, 0 < normSq3 (x + t • y) :=
        hf.continuousAt.eventually (Ioi_mem_nhds (by simpa using hr2_pos))
      filter_upwards [hpos_ev] with t ht
      exact fun h0 ↦ by rw [h0, normSq3_zero] at ht; exact lt_irrefl 0 ht
    have hα : HasDerivAt (fun t : ℝ ↦ alphaSO3 (x + t • y))
        ((x ⬝ᵥ y) * (1 - alphaSO3 x) / normSq3 x - (x ⬝ᵥ y) / 2 * betaSO3 x) 0 := by
      have hev : (fun t : ℝ ↦ alphaSO3 (x + t • y)) =ᶠ[nhds 0]
          fun t ↦ Real.sin (norm3 (x + t • y)) / norm3 (x + t • y) := by
        filter_upwards [hne_ev] with t ht
        have ht2 : normSq3 (x + t • y) ≠ 0 := mt (normSq3_eq_zero_iff _).mp ht
        have hnt : norm3 (x + t • y) ≠ 0 :=
          (Real.sqrt_pos.mpr (lt_of_le_of_ne (normSq3_nonneg _) ht2.symm)).ne'
        rw [alphaSO3_def, Real.sinc_of_ne_zero hnt]
      have hdiv := (hg.sin).div hg (by simpa using hr_ne)
      refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [zero_smul, add_zero]
      have hsin : Real.sin (norm3 x) = alphaSO3 x * norm3 x := by
        rw [alphaSO3_def, Real.sinc_of_ne_zero hr_ne, div_mul_cancel₀ _ hr_ne]
      have hcos : Real.cos (norm3 x) = 1 - normSq3 x * (betaSO3 x / 2) := by
        have hb := betaSO3_half_eq_one_sub_cos_div hx
        have hb' := congr_arg (normSq3 x * ·) hb
        rw [mul_div_cancel₀ _ hr2_ne] at hb'
        linarith
      rw [hsin, hcos, ← norm3_sq x]
      field_simp [hr_ne]
      ring
    have hβ2 : HasDerivAt (fun t : ℝ ↦ betaSO3 (x + t • y) / 2)
        ((x ⬝ᵥ y) * (alphaSO3 x - betaSO3 x) / normSq3 x) 0 := by
      have hev : (fun t : ℝ ↦ betaSO3 (x + t • y) / 2) =ᶠ[nhds 0]
          fun t ↦ (1 - Real.cos (norm3 (x + t • y))) / normSq3 (x + t • y) := by
        filter_upwards [hne_ev] with t ht
        exact betaSO3_half_eq_one_sub_cos_div ht
      have hnum : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos (norm3 (x + t • y)))
          (Real.sin (norm3 x) * ((x ⬝ᵥ y) / norm3 x)) 0 := by
        simpa using (hg.cos.const_sub 1)
      have hdiv := hnum.div hf (by simpa using hr2_ne)
      refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [zero_smul, add_zero]
      have hsin : Real.sin (norm3 x) = alphaSO3 x * norm3 x := by
        rw [alphaSO3_def, Real.sinc_of_ne_zero hr_ne, div_mul_cancel₀ _ hr_ne]
      have hcos : 1 - Real.cos (norm3 x) = normSq3 x * (betaSO3 x / 2) := by
        have hb := betaSO3_half_eq_one_sub_cos_div hx
        have hb' := congr_arg (normSq3 x * ·) hb
        rw [mul_div_cancel₀ _ hr2_ne] at hb'
        linarith
      rw [hsin, hcos]
      field_simp [hr_ne, hr2_ne]
    have hX : HasDerivAt (fun t : ℝ ↦ skew3 (x + t • y) i j) (skew3 y i j) 0 := by
      have h : (fun t : ℝ ↦ skew3 (x + t • y) i j) =
          fun t ↦ skew3 x i j + t * skew3 y i j := by
        ext t; rw [skew3_add, skew3_smul]; simp
      rw [h]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (skew3 y i j)).const_add (skew3 x i j)
    have hX2 : HasDerivAt (fun t : ℝ ↦ ((skew3 (x + t • y)) ^ 2) i j)
        ((skew3 x * skew3 y + skew3 y * skew3 x) i j) 0 := by
      have h : (fun t : ℝ ↦ ((skew3 (x + t • y)) ^ 2) i j) =
          fun t ↦ ((skew3 x) ^ 2) i j + t * (skew3 x * skew3 y + skew3 y * skew3 x) i j +
            t ^ 2 * ((skew3 y) ^ 2) i j := by
        ext t
        simp only [skew3_add, skew3_smul, pow_two, add_mul, mul_add, smul_mul, Matrix.mul_smul,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [h]
      have h1 : HasDerivAt
          (fun t : ℝ ↦ ((skew3 x) ^ 2) i j + t * (skew3 x * skew3 y + skew3 y * skew3 x) i j)
          ((skew3 x * skew3 y + skew3 y * skew3 x) i j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
          ((skew3 x * skew3 y + skew3 y * skew3 x) i j)).const_add (((skew3 x) ^ 2) i j)
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * ((skew3 y) ^ 2) i j) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (((skew3 y) ^ 2) i j)
      simpa using h1.fun_add h2
    have hfun : (fun t : ℝ ↦ rodriguesExp (x + t • y) i j) =
        fun t ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
          alphaSO3 (x + t • y) * skew3 (x + t • y) i j +
          (betaSO3 (x + t • y) / 2) * ((skew3 (x + t • y)) ^ 2) i j := by
      ext t
      rw [rodriguesExp_def]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hfun]
    have htot := ((hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).fun_add
      (hα.mul hX)).fun_add (hβ2.mul hX2)
    refine htot.congr_deriv ?_
    have halg := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j)
      (skew3_dexpSO3_mul_rodriguesExp hx y)
    simp only [zero_smul, add_zero, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at halg ⊢
    linarith

/-- **Instantiation of Equation (1) (`\label{diff1}`) on `SO(3)`**: the Rodrigues exponential map
`rodriguesExp` and its closed-form differential `dexpSO3` satisfy the right-trivialized
differential relation
`(\mathrm{D}_{\tilde{\mathbf{x}}}\exp)(\tilde{\mathbf{y}}) =
\widetilde{\mathbf{dexp}_{\mathbf{x}}\mathbf{y}} \exp(\tilde{\mathbf{x}})`
for every `\mathbf{x}, \mathbf{y} \in \mathbb{R}^3`. -/
theorem isRightTrivializedDexp_rodriguesExp (x y : Fin 3 → ℝ) :
    IsRightTrivializedDexp (skew3 (dexpSO3 x *ᵥ y))
      (Matrix.of fun i j ↦ deriv (fun t : ℝ ↦ rodriguesExp (x + t • y) i j) 0)
      (rodriguesExp x) := by
  rw [isRightTrivializedDexp_def]
  ext i j
  simp [(hasDerivAt_rodriguesExp_line x y i j).deriv]

/-- Translational column of `\exp(\hat{\mathbf{X}})` as printed in Equation (6) (main.tex:165–178)
with pitch parameter `h`:
`\tfrac{1}{\|\mathbf{x}\|^2}(I - R)\tilde{\mathbf{x}}\mathbf{y} + h\mathbf{y}` for `x ≠ 0` and
`y` for `x = 0`. -/
noncomputable def se3ExpTransPaper (h : ℝ) (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if x = 0 then y
  else (1 / normSq3 x) • ((1 - rodriguesExp x) *ᵥ (skew3 x *ᵥ y)) + h • y

/-- Definitional formula for `se3ExpTransPaper`. -/
theorem se3ExpTransPaper_def (h : ℝ) (x y : Fin 3 → ℝ) :
    se3ExpTransPaper h x y =
      if x = 0 then y
      else (1 / normSq3 x) • ((1 - rodriguesExp x) *ᵥ (skew3 x *ᵥ y)) + h • y := by rfl

@[simp, grind =]
lemma se3ExpTransPaper_zero_left (h : ℝ) (y : Fin 3 → ℝ) :
    se3ExpTransPaper h 0 y = y := by
  simp [se3ExpTransPaper]

/-- Canonical `SE(3)` exponential translational map
`V(\mathbf{x})\mathbf{y} =
\tfrac{1}{\|\mathbf{x}\|^2}(I - R(\mathbf{x}))\tilde{\mathbf{x}}\mathbf{y} +
\tfrac{\mathbf{x}^T\mathbf{y}}{\|\mathbf{x}\|^2}\mathbf{x}` for `x ≠ 0` and `y` for `x = 0`, where
the screw-pitch projection `h\mathbf{x}` lies along the rotation axis `\mathbf{x}`. -/
noncomputable def se3ExpTrans (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if x = 0 then y
  else (1 / normSq3 x) • ((1 - rodriguesExp x) *ᵥ (skew3 x *ᵥ y)) +
    ((x ⬝ᵥ y) / normSq3 x) • x

/-- Definitional formula for `se3ExpTrans`. -/
theorem se3ExpTrans_def (x y : Fin 3 → ℝ) :
    se3ExpTrans x y =
      if x = 0 then y
      else (1 / normSq3 x) • ((1 - rodriguesExp x) *ᵥ (skew3 x *ᵥ y)) +
        ((x ⬝ᵥ y) / normSq3 x) • x := by rfl

@[simp, grind =]
lemma se3ExpTrans_zero_left (y : Fin 3 → ℝ) :
    se3ExpTrans 0 y = y := by
  simp [se3ExpTrans]

/-- The canonical `SE(3)` exponential translational vector `se3ExpTrans x y` coincides with
`\mathbf{dexp}_{\mathbf{x}} \mathbf{y}` for all `\mathbf{x}, \mathbf{y} \in \mathbb{R}^3`. -/
theorem se3ExpTrans_eq_dexpSO3_mulVec (x y : Fin 3 → ℝ) :
    se3ExpTrans x y = dexpSO3 x *ᵥ y := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hr2 : normSq3 x ≠ 0 := mt (normSq3_eq_zero_iff x).mp hx
    have hprod : (1 - rodriguesExp x) * skew3 x =
        (normSq3 x * (betaSO3 x / 2)) • skew3 x - alphaSO3 x • (skew3 x) ^ 2 := by
      have hsub : 1 - rodriguesExp x =
          -(alphaSO3 x • skew3 x) - (betaSO3 x / 2) • (skew3 x) ^ 2 := by
        rw [rodriguesExp_def]
        abel
      rw [hsub, sub_mul, neg_mul, smul_mul, smul_mul, ← pow_two, ← pow_succ, skew3_pow_three,
        smul_smul, normSq3_def]
      ext i j
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hsq : ((x ⬝ᵥ y) / normSq3 x) • x =
        y + (1 / normSq3 x) • ((skew3 x) ^ 2 *ᵥ y) := by
      rw [skew3_sq_mulVec]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hr2]
      ring
    rw [se3ExpTrans_def, dexpSO3_def]
    simp only [hx, ↓reduceIte, mulVec_mulVec, hprod, hsq, sub_mulVec, add_mulVec, one_mulVec,
      smul_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hr2]
    ring

/-- When `y` is orthogonal to `x` (`x ⬝ᵥ y = 0`, zero screw pitch `h = 0`), the printed formula
`se3ExpTransPaper 0 x y` and the canonical `SE(3)` translation `se3ExpTrans x y` coincide. -/
theorem se3ExpTransPaper_zero_eq_se3ExpTrans_of_orthog {x y : Fin 3 → ℝ} (hxy : x ⬝ᵥ y = 0) :
    se3ExpTransPaper 0 x y = se3ExpTrans x y := by
  rw [se3ExpTransPaper_def, se3ExpTrans_def, hxy, zero_div, zero_smul, zero_smul]

/-- Homogeneous `4 × 4` matrix representation of `\exp(\hat{\mathbf{X}}) ∈ SE(3)` corresponding
to main.tex:165–178. -/
noncomputable def se3ExpHomog (X : ScrewIdx → ℝ) : Matrix HomogIdx HomogIdx ℝ :=
  Matrix.fromBlocks (rodriguesExp (rotPart X))
    (Matrix.of fun i (_ : Unit) ↦ se3ExpTrans (rotPart X) (transPart X) i)
    0 1

/-- Definitional formula for `se3ExpHomog`. -/
theorem se3ExpHomog_def (X : ScrewIdx → ℝ) :
    se3ExpHomog X =
      Matrix.fromBlocks (rodriguesExp (rotPart X))
        (Matrix.of fun i (_ : Unit) ↦ se3ExpTrans (rotPart X) (transPart X) i)
        0 1 := by rfl

/-- Pure-translation specialization of `\exp(\hat{\mathbf{X}})` at `\mathbf{x} = \mathbf{0}`
(main.tex:172–177):
`\exp(\widehat{(0, y)}) = \begin{pmatrix} I & y \\ 0 & 1 \end{pmatrix}`. -/
theorem se3ExpHomog_rotPart_zero (y : Fin 3 → ℝ) :
    se3ExpHomog (screwVec 0 y) =
      Matrix.fromBlocks 1 (Matrix.of fun i (_ : Unit) ↦ y i) 0 1 := by
  simp [se3ExpHomog_def]

/-- Counterexample witness for `README.md#formalization-notes` (main.tex:168): for non-zero
rotation `\mathbf{x} = (1, 0, 0)^T` and non-collinear translation `\mathbf{y} = (1, 1, 0)^T` with
non-zero screw pitch `h = (\mathbf{x}^T\mathbf{y}) / \|\mathbf{x}\|^2 = 1`, the printed formula
`se3ExpTransPaper h x y` (which adds `h\mathbf{y}` instead of `h\mathbf{x}`) differs from the
canonical `SE(3)` exponential translation `se3ExpTrans x y`. -/
theorem se3ExpTransPaper_ne_se3ExpTrans_counterexample :
    let x : Fin 3 → ℝ := ![1, 0, 0]
    let y : Fin 3 → ℝ := ![1, 1, 0]
    let h : ℝ := (x ⬝ᵥ y) / normSq3 x
    x ≠ 0 ∧ h ≠ 0 ∧ se3ExpTransPaper h x y ≠ se3ExpTrans x y := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h1 : (![1, 0, 0] : Fin 3 → ℝ) 0 = 0 := by rw [h0]; rfl
    norm_num at h1
  · simp [normSq3_def, dotProduct, Fin.sum_univ_three]
  · intro heq
    have h1 := congr_fun heq 1
    have hx : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := by
      intro h0
      have h10 : (![1, 0, 0] : Fin 3 → ℝ) 0 = 0 := by rw [h0]; rfl
      norm_num at h10
    simp [se3ExpTransPaper_def, se3ExpTrans_def, hx, normSq3_def, dotProduct,
      Fin.sum_univ_three] at h1

end Papers.arxiv_2307_14164
