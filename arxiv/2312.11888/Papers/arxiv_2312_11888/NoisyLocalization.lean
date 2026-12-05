module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Fang, Xiaolei Li, Lihua Xie,
   "Angle-Displacement Rigidity Theory with Application to Distributed Network Localization",
   arXiv:2312.11888 (v1), https://arxiv.org/abs/2312.11888, DOI:
   https://doi.org/10.1109/TAC.2020.3012630. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2312_11888.Localizability

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Noisy Network Localization and Perturbation Bounds

This module formalizes noisy measurement perturbation analysis (Theorem 10 `\label{perror}`, the
Henderson–Searle matrix inverse identity, the repaired perturbation error bound, and a genuine
localizable counterexample to Eq. `(48)`) under standard Lean axioms.

## Main declarations

- **Spectral operator norm & Theorem 10**: `l2OpNorm`, `l2OpNorm_nonneg`, `l2OpNorm_mul_le`,
  `l2OpNorm_mulVec_le`, `l2OpNorm_one`, `smallestEigenvalue`, `smallestEigenvalue_pos`,
  `smallestEigenvalue_mul_norm_le`, `l2OpNorm_inv_posDef`, `isUnit_add_of_posDef_of_l2OpNorm_lt`,
  `posDef_add_of_posDef_of_l2OpNorm_lt`, `noisyInfoFF_isUnit_of_l2OpNorm_lt` (Theorem 10).
- **Henderson–Searle & error bounds**: `henderson_searle_inv_add`, `noisy_estimate_error_eq`,
  `noisy_estimate_error_bound_repair`, `detDispWeights`, `eq48_counterexample`.

## Source correspondence

Formalized from `bare_jrnl.tex` (`arXiv:2312.11888v1`):
- Section V.B (Position Estimation Error Under Noisy Measurements, lines 1038–1087): Theorem 10
  (Eq. (38)), Henderson–Searle identity, and Eq. (39).

## Formalization notes

1. In the identity step of Eq. (39) (`bare_jrnl.tex`, lines 1081–1082), substituting
   `D_{ff}^{-1} D_{fa} p_a = -p_f` drops the minus sign on the second term inside the norm; the
   exact vector identity (`noisy_estimate_error_eq`) has
   `- D_{ff}^{-1} ΔD_{ff} (I + D_{ff}^{-1} ΔD_{ff})^{-1} p_f`.
2. In the final inequality of Eq. (39) (`bare_jrnl.tex`, line 1085), bounding
   `‖(I + D_{ff}^{-1} ΔD_{ff})^{-1}‖ * ‖D_{ff}^{-1}‖` above by
   `1 / (‖I + D_{ff}^{-1} ΔD_{ff}‖ * ‖D_{ff}‖)` reverses the spectral-norm inequality
   `1 / ‖M‖ ≤ ‖M⁻¹‖`. `noisy_estimate_error_bound_repair` proves the sharp denominator
   `λ_min(D_{ff}) - ‖ΔD_{ff}‖`, and `eq48_counterexample` refutes the final inequality of Eq. (39)
   on a genuine 6-node localizable 3-D network.
-/

@[expose] public section

open scoped InnerProductSpace EuclideanGeometry Matrix

namespace Papers.arxiv_2312_11888

/-! ### Section V.B: Spectral Operator Norm, Smallest Eigenvalue, and Theorem 10 -/

section SpectralPerturbation

/-- Euclidean $L^2$ spectral operator norm of a real matrix `A : Matrix m n ℝ`. -/
noncomputable def l2OpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖

/-- Definitional unfolding of `l2OpNorm`. -/
theorem l2OpNorm_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    l2OpNorm A = ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ :=
  rfl

/-- `l2OpNorm` is always nonnegative. -/
theorem l2OpNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : 0 ≤ l2OpNorm A :=
  norm_nonneg _

/-- `l2OpNorm` of the zero matrix is zero. -/
@[simp]
theorem l2OpNorm_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    l2OpNorm (0 : Matrix m n ℝ) = 0 := by
  simp [l2OpNorm_def]

/-- `l2OpNorm` is invariant under negation. -/
@[simp]
theorem l2OpNorm_neg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : l2OpNorm (-A) = l2OpNorm A := by
  rw [l2OpNorm_def, l2OpNorm_def, map_neg, map_neg, norm_neg]

/-- `l2OpNorm` agrees with the norm of `Matrix.toEuclideanCLM` on square matrices. -/
theorem l2OpNorm_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A‖ = l2OpNorm A := by
  rw [l2OpNorm_def]
  exact congrArg norm (ContinuousLinearMap.ext fun _ => rfl)

/-- On a nonempty finite index type, the identity matrix has `l2OpNorm` equal to `1`. -/
@[simp]
theorem l2OpNorm_one {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n] :
    l2OpNorm (1 : Matrix n n ℝ) = 1 := by
  have hid : (Matrix.toEuclideanLin (1 : Matrix n n ℝ)).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n) := by
    ext x i
    simp
  rw [l2OpNorm_def, hid]
  exact ContinuousLinearMap.norm_id

/-- Matrix-vector `L²` operator norm bound `‖A x‖₂ ≤ ‖A‖₂ ‖x‖₂` on Euclidean vectors. -/
theorem l2OpNorm_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖Matrix.toEuclideanLin A x‖ ≤ l2OpNorm A * ‖x‖ :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm x

/-- Matrix-vector `L²` operator norm bound `‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ l2OpNorm A * ‖toLp 2 x‖`. -/
theorem l2OpNorm_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ l2OpNorm A * ‖WithLp.toLp 2 x‖ :=
  l2OpNorm_toEuclideanLin_le A (WithLp.toLp 2 x)

/-- Upper bound criterion for `l2OpNorm`. -/
theorem l2OpNorm_le_bound {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : EuclideanSpace ℝ n, ‖Matrix.toEuclideanLin A x‖ ≤ C * ‖x‖) :
    l2OpNorm A ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC hbound

/-- Submultiplicativity of `l2OpNorm` under matrix multiplication. -/
theorem l2OpNorm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    l2OpNorm (A * B) ≤ l2OpNorm A * l2OpNorm B := by
  have hcomp : (Matrix.toEuclideanLin (A * B)).toContinuousLinearMap =
      (Matrix.toEuclideanLin A).toContinuousLinearMap.comp
        (Matrix.toEuclideanLin B).toContinuousLinearMap := by
    ext x i
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [l2OpNorm_def, hcomp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Smallest eigenvalue `λ_min(D)` of a nonempty real positive definite matrix `D`. -/
noncomputable def smallestEigenvalue {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (D : Matrix n n ℝ) (hD : D.PosDef) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hD.isHermitian.eigenvalues

/-- Definitional unfolding of `smallestEigenvalue`. -/
theorem smallestEigenvalue_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (D : Matrix n n ℝ) (hD : D.PosDef) :
    smallestEigenvalue D hD = Finset.univ.inf' Finset.univ_nonempty hD.isHermitian.eigenvalues :=
  rfl

/-- Every eigenvalue of `D` is at least `smallestEigenvalue D hD`. -/
theorem smallestEigenvalue_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (D : Matrix n n ℝ) (hD : D.PosDef) (i : n) :
    smallestEigenvalue D hD ≤ hD.isHermitian.eigenvalues i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- The smallest eigenvalue of a positive definite matrix is strictly positive. -/
theorem smallestEigenvalue_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (D : Matrix n n ℝ) (hD : D.PosDef) : 0 < smallestEigenvalue D hD :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hD.eigenvalues_pos i

private lemma orthonormalBasis_repr_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n ℝ} (hD : D.IsHermitian) (x : EuclideanSpace ℝ n) (i : n) :
    hD.eigenvectorBasis.repr (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) D x) i =
      hD.eigenvalues i * hD.eigenvectorBasis.repr x i := by
  let b := hD.eigenvectorBasis
  have hsym : (Matrix.toEuclideanLin D).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hD
  have hbi : Matrix.toEuclideanLin D (b i) = hD.eigenvalues i • b i := by
    ext j
    simpa [Matrix.toLpLin_apply] using congrFun (hD.mulVec_eigenvectorBasis i) j
  rw [b.repr_apply_apply]
  change ⟪b i, Matrix.toEuclideanLin D x⟫_ℝ = _
  rw [← hsym (b i) x, hbi, real_inner_smul_left, ← b.repr_apply_apply]

/-- Quadratic form lower bound `smallestEigenvalue D hD * ‖x‖ ^ 2 ≤ ⟪x, toEuclideanCLM D x⟫`. -/
theorem smallestEigenvalue_mul_norm_sq_le_inner {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (D : Matrix n n ℝ) (hD : D.PosDef) (x : EuclideanSpace ℝ n) :
    smallestEigenvalue D hD * ‖x‖ ^ 2 ≤ ⟪x, Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) D x⟫_ℝ := by
  let b := hD.isHermitian.eigenvectorBasis
  have hrep : ∀ i, b.repr (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) D x) i =
      hD.isHermitian.eigenvalues i * b.repr x i :=
    orthonormalBasis_repr_toEuclideanCLM hD.isHermitian x
  rw [← b.repr.inner_map_map x (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) D x),
    ← b.repr.norm_map x]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hrep,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    smallestEigenvalue D hD * (b.repr x i) ^ 2
      ≤ hD.isHermitian.eigenvalues i * (b.repr x i) ^ 2 :=
        mul_le_mul_of_nonneg_right (smallestEigenvalue_le D hD i) (sq_nonneg _)
    _ = hD.isHermitian.eigenvalues i * b.repr x i * b.repr x i := by ring

/-- Spectral lower bound `smallestEigenvalue D hD * ‖x‖ ≤ ‖Matrix.toEuclideanCLM D x‖`. -/
theorem smallestEigenvalue_mul_norm_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (D : Matrix n n ℝ) (hD : D.PosDef) (x : EuclideanSpace ℝ n) :
    smallestEigenvalue D hD * ‖x‖ ≤ ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) D x‖ := by
  let b := hD.isHermitian.eigenvectorBasis
  have hrep : ∀ i, b.repr (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) D x) i =
      hD.isHermitian.eigenvalues i * b.repr x i :=
    orthonormalBasis_repr_toEuclideanCLM hD.isHermitian x
  have hpos := smallestEigenvalue_pos D hD
  refine (sq_le_sq₀ (mul_nonneg hpos.le (norm_nonneg _)) (norm_nonneg _)).mp ?_
  rw [mul_pow, ← b.repr.norm_map x,
    ← b.repr.norm_map (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) D x),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Real.norm_eq_abs, sq_abs, hrep, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hpos.le (smallestEigenvalue_le D hD i) 2) (sq_nonneg _)

/-- For a nonempty positive definite matrix `D`, `l2OpNorm D⁻¹ = (smallestEigenvalue D hD)⁻¹`. -/
theorem l2OpNorm_inv_posDef {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (D : Matrix n n ℝ) (hD : D.PosDef) :
    l2OpNorm D⁻¹ = (smallestEigenvalue D hD)⁻¹ := by
  have hpos := smallestEigenvalue_pos D hD
  have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  refine le_antisymm ?_ ?_
  · refine l2OpNorm_le_bound D⁻¹ (inv_nonneg.mpr hpos.le) fun x => ?_
    change ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) D⁻¹ x‖ ≤ (smallestEigenvalue D hD)⁻¹ * ‖x‖
    have hcomp : Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) D
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) D⁻¹ x) = x := by
      have hm := congrArg (fun M : Matrix n n ℝ => (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) M) x)
        (Matrix.mul_nonsing_inv D hdet)
      simpa [map_mul, map_one] using hm
    have hlow := smallestEigenvalue_mul_norm_le D hD
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) D⁻¹ x)
    rw [hcomp] at hlow
    calc
      ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) D⁻¹ x‖
        = (smallestEigenvalue D hD)⁻¹ *
            (smallestEigenvalue D hD * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) D⁻¹ x‖) := by
            field_simp [hpos.ne']
      _ ≤ (smallestEigenvalue D hD)⁻¹ * ‖x‖ :=
          mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hpos.le)
  · obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty hD.isHermitian.eigenvalues
    let v : EuclideanSpace ℝ n := hD.isHermitian.eigenvectorBasis i₀
    have hv_norm : ‖v‖ = 1 := hD.isHermitian.eigenvectorBasis.orthonormal.norm_eq_one i₀
    have hDv : Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) D v = smallestEigenvalue D hD • v := by
      ext j
      simpa [v, smallestEigenvalue_def, hi₀, Matrix.toLpLin_apply] using
        congrFun (hD.isHermitian.mulVec_eigenvectorBasis i₀) j
    have hinv_v : Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) D⁻¹
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) D v) = v := by
      have hm := congrArg (fun M : Matrix n n ℝ => (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) M) v)
        (Matrix.nonsing_inv_mul D hdet)
      simpa [map_mul, map_one] using hm
    rw [hDv, map_smul] at hinv_v
    have hn : 1 = smallestEigenvalue D hD *
        ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) D⁻¹ v‖ := by
      simpa [hv_norm, norm_smul, Real.norm_of_nonneg hpos.le] using congrArg norm hinv_v.symm
    have hop : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) D⁻¹ v‖ ≤ l2OpNorm D⁻¹ := by
      calc
        ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) D⁻¹ v‖
          = ‖Matrix.toEuclideanLin D⁻¹ v‖ := rfl
        _ ≤ l2OpNorm D⁻¹ * ‖v‖ := l2OpNorm_toEuclideanLin_le D⁻¹ v
        _ = l2OpNorm D⁻¹ := by rw [hv_norm, mul_one]
    have hle1 : 1 ≤ smallestEigenvalue D hD * l2OpNorm D⁻¹ :=
      hn.trans_le (mul_le_mul_of_nonneg_left hop hpos.le)
    calc
      (smallestEigenvalue D hD)⁻¹ = (smallestEigenvalue D hD)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (smallestEigenvalue D hD)⁻¹ * (smallestEigenvalue D hD * l2OpNorm D⁻¹) :=
          mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hpos.le)
      _ = l2OpNorm D⁻¹ := by field_simp [hpos.ne']

/-- If `l2OpNorm X < 1`, then `1 + X` is a unit and `l2OpNorm (1 + X)⁻¹ ≤ (1 - l2OpNorm X)⁻¹`. -/
theorem isUnit_one_add_and_l2OpNorm_inv_le {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : l2OpNorm X < 1) :
    IsUnit (1 + X) ∧ l2OpNorm (1 + X)⁻¹ ≤ (1 - l2OpNorm X)⁻¹ := by
  have hT : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (-X)‖ < 1 := by
    simpa [l2OpNorm_toEuclideanCLM, l2OpNorm_neg] using hX
  have huM : IsUnit (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (1 + X)) := by
    simpa [map_add, map_one, map_neg, sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hT
  have hu : IsUnit (1 + X) := by
    let e := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)).toRingEquiv
    rcases huM with ⟨u, hu_eq⟩
    refine isUnit_iff_exists.mpr ⟨e.symm (↑u⁻¹), ?_, ?_⟩
    · apply e.injective
      rw [map_mul, map_one, e.apply_symm_apply]
      change Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (1 + X) * ↑u⁻¹ = 1
      rw [← hu_eq, Units.mul_inv]
    · apply e.injective
      rw [map_mul, map_one, e.apply_symm_apply]
      change ↑u⁻¹ * Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (1 + X) = 1
      rw [← hu_eq, Units.inv_mul]
  refine ⟨hu, ?_⟩
  have h1X_pos : 0 < 1 - l2OpNorm X := sub_pos.mpr hX
  refine l2OpNorm_le_bound _ (inv_nonneg.mpr h1X_pos.le) fun y => ?_
  let v := Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (1 + X)⁻¹ y
  have hy : Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (1 + X) v = y := by
    have hm := congrArg (fun M : Matrix n n ℝ => (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) M) y)
      (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu))
    simpa [v, map_mul, map_one] using hm
  have hv_le : ‖v‖ ≤ ‖y‖ + l2OpNorm X * ‖v‖ := by
    have hv_eq : v = y - Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) X v := by
      have : Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (1 + X) v =
          v + Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) X v := by simp [map_add, map_one]
      rw [hy] at this
      exact eq_sub_of_add_eq this.symm
    calc
      ‖v‖ = ‖y - Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) X v‖ := congrArg norm hv_eq
      _ ≤ ‖y‖ + ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) X v‖ := norm_sub_le _ _
      _ ≤ ‖y‖ + l2OpNorm X * ‖v‖ := add_le_add_right (l2OpNorm_toEuclideanLin_le X v) _
  have hsub_le : (1 - l2OpNorm X) * ‖v‖ ≤ ‖y‖ := by linarith
  calc
    ‖Matrix.toEuclideanLin (1 + X)⁻¹ y‖ = ‖v‖ := rfl
    _ = (1 - l2OpNorm X)⁻¹ * ((1 - l2OpNorm X) * ‖v‖) := by field_simp [h1X_pos.ne']
    _ ≤ (1 - l2OpNorm X)⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hsub_le (inv_nonneg.mpr h1X_pos.le)

/-- General matrix perturbation criterion: if `D.PosDef` and
`l2OpNorm ΔD < smallestEigenvalue D hD`, then `1 + D⁻¹ * ΔD` and `D + ΔD` are invertible. -/
theorem isUnit_add_of_posDef_of_l2OpNorm_lt {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D ΔD : Matrix n n ℝ} (hD : D.PosDef) (hΔ : l2OpNorm ΔD < smallestEigenvalue D hD) :
    IsUnit (1 + D⁻¹ * ΔD) ∧ IsUnit (D + ΔD) := by
  have hpos := smallestEigenvalue_pos D hD
  have hX : l2OpNorm (D⁻¹ * ΔD) < 1 := by
    calc
      l2OpNorm (D⁻¹ * ΔD) ≤ l2OpNorm D⁻¹ * l2OpNorm ΔD := l2OpNorm_mul_le _ _
      _ = (smallestEigenvalue D hD)⁻¹ * l2OpNorm ΔD := by rw [l2OpNorm_inv_posDef D hD]
      _ < (smallestEigenvalue D hD)⁻¹ * smallestEigenvalue D hD :=
          mul_lt_mul_of_pos_left hΔ (inv_pos.mpr hpos)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hu1 := (isUnit_one_add_and_l2OpNorm_inv_le hX).1
  have hfac : D * (1 + D⁻¹ * ΔD) = D + ΔD := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit), Matrix.one_mul]
  exact ⟨hu1, hfac ▸ hD.isUnit.mul hu1⟩

/-- If `D.PosDef`, `ΔD.IsHermitian`, and `l2OpNorm ΔD < smallestEigenvalue D hD`, then `D + ΔD`
remains positive definite. -/
theorem posDef_add_of_posDef_of_l2OpNorm_lt {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D ΔD : Matrix n n ℝ} (hD : D.PosDef) (hΔ_herm : ΔD.IsHermitian)
    (hΔ : l2OpNorm ΔD < smallestEigenvalue D hD) : (D + ΔD).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hD.isHermitian.add hΔ_herm) fun x hx => ?_
  let xLp : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hx_norm_pos : 0 < ‖xLp‖ := norm_pos_iff.mpr fun h0 => hx <| by
    ext i; exact congrArg (fun v : EuclideanSpace ℝ n => v i) h0
  have hquad : star x ⬝ᵥ (D + ΔD) *ᵥ x =
      ⟪xLp, Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) D xLp⟫_ℝ +
        ⟪xLp, Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) ΔD xLp⟫_ℝ := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.inner_toEuclideanCLM,
      Matrix.inner_toEuclideanCLM]
    simp [xLp]
  have h1 := smallestEigenvalue_mul_norm_sq_le_inner D hD xLp
  have h2 : |⟪xLp, Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) ΔD xLp⟫_ℝ| ≤
      l2OpNorm ΔD * ‖xLp‖ ^ 2 := by
    calc
      |⟪xLp, Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) ΔD xLp⟫_ℝ|
        ≤ ‖xLp‖ * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) ΔD xLp‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖xLp‖ * (l2OpNorm ΔD * ‖xLp‖) :=
          mul_le_mul_of_nonneg_left (l2OpNorm_toEuclideanLin_le ΔD xLp) (norm_nonneg _)
      _ = l2OpNorm ΔD * ‖xLp‖ ^ 2 := by ring
  have h2' : -(l2OpNorm ΔD * ‖xLp‖ ^ 2) ≤
      ⟪xLp, Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) ΔD xLp⟫_ℝ := (abs_le.mp h2).1
  have hgap : 0 < (smallestEigenvalue D hD - l2OpNorm ΔD) * ‖xLp‖ ^ 2 :=
    mul_pos (sub_pos.mpr hΔ) (sq_pos_of_pos hx_norm_pos)
  rw [hquad]
  linarith

/-- Positive definiteness of `infoFF G w μ isAnchor p` on a localizable network. -/
theorem infoFF_posDef_of_isLocalizable {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V × V × V → ℝ × ℝ)
    (μ : V × V × V × V × V → Fin 4 → ℝ) (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : dispFun G μ p = 0)
    (hloc : IsLocalizable G μ isAnchor p) :
    (infoFF G w μ isAnchor p).PosDef :=
  infoFF_posDef_of_isUnit G w μ isAnchor p
    ((isLocalizable_iff_isUnit_infoFF G w μ isAnchor hp).mp hloc)

/-- Theorem 10 (`\label{perror}` — Nonsingular Condition of `D_ff` with Noise):
if `(G, p)` is localizable and `l2OpNorm ΔD_ff < smallestEigenvalue D_ff`, then `D_ff + ΔD_ff`
is invertible (`IsUnit`). -/
theorem noisyInfoFF_isUnit_of_l2OpNorm_lt {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V × V × V → ℝ × ℝ)
    (μ : V × V × V × V × V → Fin 4 → ℝ) (isAnchor : V → Prop) [DecidablePred isAnchor]
    [Nonempty (FreeIdx V isAnchor)] {p : V → EuclideanSpace ℝ (Fin 3)}
    (hp : dispFun G μ p = 0) (hloc : IsLocalizable G μ isAnchor p)
    (ΔD_ff : Matrix (FreeIdx V isAnchor) (FreeIdx V isAnchor) ℝ)
    (hΔ : l2OpNorm ΔD_ff < smallestEigenvalue (infoFF G w μ isAnchor p)
      (infoFF_posDef_of_isLocalizable G w μ isAnchor hp hloc)) :
    IsUnit (infoFF G w μ isAnchor p + ΔD_ff) :=
  (isUnit_add_of_posDef_of_l2OpNorm_lt
    (infoFF_posDef_of_isLocalizable G w μ isAnchor hp hloc) hΔ).2

/-- Symmetric noisy perturbation preserves positive definiteness of `infoFF`. -/
theorem noisyInfoFF_posDef_of_l2OpNorm_lt {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V × V × V → ℝ × ℝ)
    (μ : V × V × V × V × V → Fin 4 → ℝ) (isAnchor : V → Prop) [DecidablePred isAnchor]
    [Nonempty (FreeIdx V isAnchor)] {p : V → EuclideanSpace ℝ (Fin 3)}
    (hp : dispFun G μ p = 0) (hloc : IsLocalizable G μ isAnchor p)
    (ΔD_ff : Matrix (FreeIdx V isAnchor) (FreeIdx V isAnchor) ℝ) (hΔ_herm : ΔD_ff.IsHermitian)
    (hΔ : l2OpNorm ΔD_ff < smallestEigenvalue (infoFF G w μ isAnchor p)
      (infoFF_posDef_of_isLocalizable G w μ isAnchor hp hloc)) :
    (infoFF G w μ isAnchor p + ΔD_ff).PosDef :=
  posDef_add_of_posDef_of_l2OpNorm_lt
    (infoFF_posDef_of_isLocalizable G w μ isAnchor hp hloc) hΔ_herm hΔ

end SpectralPerturbation

/-! ### Henderson–Searle Identity, Sharp Perturbation Bound, and Eq. (48) Counterexample -/

section HendersonSearleAndBounds

private lemma isUnit_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) : IsUnit A⁻¹ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  exact isUnit_iff_exists.mpr ⟨A, Matrix.nonsing_inv_mul A hdet, Matrix.mul_nonsing_inv A hdet⟩

private lemma isUnit_one_add_inv_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A ΔA : Matrix n n ℝ} (hA : IsUnit A) (hsum : IsUnit (A + ΔA)) :
    IsUnit (1 + A⁻¹ * ΔA) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hfac : 1 + A⁻¹ * ΔA = A⁻¹ * (A + ΔA) := by
    rw [Matrix.mul_add, Matrix.nonsing_inv_mul A hdet]
  rw [hfac]
  exact (isUnit_inv_of_isUnit hA).mul hsum

private lemma inv_add_eq_inv_one_add_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A ΔA : Matrix n n ℝ} (hA : IsUnit A) (hsum : IsUnit (A + ΔA)) :
    (A + ΔA)⁻¹ = (1 + A⁻¹ * ΔA)⁻¹ * A⁻¹ := by
  have hdetA := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdetSum := (Matrix.isUnit_iff_isUnit_det (A + ΔA)).mp hsum
  have hdetOne := (Matrix.isUnit_iff_isUnit_det (1 + A⁻¹ * ΔA)).mp
    (isUnit_one_add_inv_mul hA hsum)
  have hprod : ((1 + A⁻¹ * ΔA)⁻¹ * A⁻¹) * (A + ΔA) = 1 := by
    calc
      ((1 + A⁻¹ * ΔA)⁻¹ * A⁻¹) * (A + ΔA)
        = (1 + A⁻¹ * ΔA)⁻¹ * (A⁻¹ * (A + ΔA)) := Matrix.mul_assoc _ _ _
      _ = (1 + A⁻¹ * ΔA)⁻¹ * (1 + A⁻¹ * ΔA) := by
          rw [Matrix.mul_add, Matrix.nonsing_inv_mul A hdetA]
      _ = 1 := Matrix.nonsing_inv_mul _ hdetOne
  calc
    (A + ΔA)⁻¹ = 1 * (A + ΔA)⁻¹ := (Matrix.one_mul _).symm
    _ = (((1 + A⁻¹ * ΔA)⁻¹ * A⁻¹) * (A + ΔA)) * (A + ΔA)⁻¹ := by rw [hprod]
    _ = ((1 + A⁻¹ * ΔA)⁻¹ * A⁻¹) * ((A + ΔA) * (A + ΔA)⁻¹) := Matrix.mul_assoc _ _ _
    _ = (1 + A⁻¹ * ΔA)⁻¹ * A⁻¹ := by rw [Matrix.mul_nonsing_inv _ hdetSum, Matrix.mul_one]

/-- Henderson–Searle matrix inverse identity: when `A` and `A + ΔA` are invertible,
`(A + ΔA)⁻¹ = A⁻¹ - A⁻¹ * ΔA * (1 + A⁻¹ * ΔA)⁻¹ * A⁻¹`. -/
theorem henderson_searle_inv_add {n : Type*} [Fintype n] [DecidableEq n]
    {A ΔA : Matrix n n ℝ} (hA : IsUnit A) (hsum : IsUnit (A + ΔA)) :
    (A + ΔA)⁻¹ = A⁻¹ - A⁻¹ * ΔA * (1 + A⁻¹ * ΔA)⁻¹ * A⁻¹ := by
  have hdetOne := (Matrix.isUnit_iff_isUnit_det (1 + A⁻¹ * ΔA)).mp
    (isUnit_one_add_inv_mul hA hsum)
  have hid : (1 + A⁻¹ * ΔA) * (1 + A⁻¹ * ΔA)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdetOne
  have hsub : 1 - A⁻¹ * ΔA * (1 + A⁻¹ * ΔA)⁻¹ = (1 + A⁻¹ * ΔA)⁻¹ := by
    rw [Matrix.add_mul, Matrix.one_mul] at hid
    exact sub_eq_of_eq_add hid.symm
  calc
    (A + ΔA)⁻¹ = (1 + A⁻¹ * ΔA)⁻¹ * A⁻¹ := inv_add_eq_inv_one_add_mul_inv hA hsum
    _ = (1 - A⁻¹ * ΔA * (1 + A⁻¹ * ΔA)⁻¹) * A⁻¹ := by rw [hsub]
    _ = A⁻¹ - A⁻¹ * ΔA * (1 + A⁻¹ * ΔA)⁻¹ * A⁻¹ := by rw [Matrix.sub_mul, Matrix.one_mul]

/-- Exact noisy position estimation error vector identity (with the corrected minus sign on the
second term arising from `D_ff⁻¹ *ᵥ (D_fa *ᵥ p_a) = -p_f`). -/
theorem noisy_estimate_error_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {D_ff ΔD_ff : Matrix n n ℝ} (hD : IsUnit D_ff) (hsum : IsUnit (D_ff + ΔD_ff))
    (D_fa ΔD_fa : Matrix n m ℝ) (p_a : m → ℝ) :
    let p_f := -(D_ff⁻¹ *ᵥ (D_fa *ᵥ p_a))
    let pHat_f := -((D_ff + ΔD_ff)⁻¹ *ᵥ ((D_fa + ΔD_fa) *ᵥ p_a))
    pHat_f - p_f =
      -(1 + D_ff⁻¹ * ΔD_ff)⁻¹ *ᵥ (D_ff⁻¹ *ᵥ (ΔD_fa *ᵥ p_a)) -
        (D_ff⁻¹ * ΔD_ff) *ᵥ ((1 + D_ff⁻¹ * ΔD_ff)⁻¹ *ᵥ p_f) := by
  intro p_f pHat_f
  have h1 := inv_add_eq_inv_one_add_mul_inv hD hsum
  have h2 := henderson_searle_inv_add hD hsum
  have hsplit : pHat_f - p_f =
      -((D_ff + ΔD_ff)⁻¹ *ᵥ (ΔD_fa *ᵥ p_a)) +
        (-((D_ff + ΔD_ff)⁻¹ *ᵥ (D_fa *ᵥ p_a)) + D_ff⁻¹ *ᵥ (D_fa *ᵥ p_a)) := by
    dsimp [pHat_f, p_f]; rw [Matrix.add_mulVec, Matrix.mulVec_add]; abel
  have ht1 : -((D_ff + ΔD_ff)⁻¹ *ᵥ (ΔD_fa *ᵥ p_a)) =
      -(1 + D_ff⁻¹ * ΔD_ff)⁻¹ *ᵥ (D_ff⁻¹ *ᵥ (ΔD_fa *ᵥ p_a)) := by
    rw [h1, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
  have ht2 : -((D_ff + ΔD_ff)⁻¹ *ᵥ (D_fa *ᵥ p_a)) + D_ff⁻¹ *ᵥ (D_fa *ᵥ p_a) =
      -((D_ff⁻¹ * ΔD_ff) *ᵥ ((1 + D_ff⁻¹ * ΔD_ff)⁻¹ *ᵥ p_f)) := by
    rw [h2, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hneg_pf : D_ff⁻¹ *ᵥ (D_fa *ᵥ p_a) = -p_f := by simp [p_f]
    calc
      -(D_ff⁻¹ *ᵥ (D_fa *ᵥ p_a) -
          (D_ff⁻¹ * ΔD_ff) *ᵥ ((1 + D_ff⁻¹ * ΔD_ff)⁻¹ *ᵥ (D_ff⁻¹ *ᵥ (D_fa *ᵥ p_a)))) +
          D_ff⁻¹ *ᵥ (D_fa *ᵥ p_a)
        = (D_ff⁻¹ * ΔD_ff) *ᵥ ((1 + D_ff⁻¹ * ΔD_ff)⁻¹ *ᵥ (-p_f)) := by rw [hneg_pf]; abel
      _ = -((D_ff⁻¹ * ΔD_ff) *ᵥ ((1 + D_ff⁻¹ * ΔD_ff)⁻¹ *ᵥ p_f)) := by
            rw [Matrix.mulVec_neg, Matrix.mulVec_neg]
  rw [hsplit, ht1, ht2]
  abel

/-- Repaired sharp spectral upper bound on the noisy free-node estimation error:
under `l2OpNorm ΔD_ff < smallestEigenvalue D_ff hD`,
`‖p̂_f^* - p_f‖₂ ≤ (‖ΔD_fa‖₂ ‖p_a‖₂ + ‖ΔD_ff‖₂ ‖p_f‖₂) / (λ_min(D_ff) - ‖ΔD_ff‖₂)`. -/
theorem noisy_estimate_error_bound_repair {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n] {D_ff ΔD_ff : Matrix n n ℝ} (hD : D_ff.PosDef)
    (hΔ : l2OpNorm ΔD_ff < smallestEigenvalue D_ff hD)
    (D_fa ΔD_fa : Matrix n m ℝ) (p_a : m → ℝ) :
    let p_f := -(D_ff⁻¹ *ᵥ (D_fa *ᵥ p_a))
    let pHat_f := -((D_ff + ΔD_ff)⁻¹ *ᵥ ((D_fa + ΔD_fa) *ᵥ p_a))
    ‖WithLp.toLp 2 (pHat_f - p_f)‖ ≤
      (l2OpNorm ΔD_fa * ‖WithLp.toLp 2 p_a‖ + l2OpNorm ΔD_ff * ‖WithLp.toLp 2 p_f‖) /
        (smallestEigenvalue D_ff hD - l2OpNorm ΔD_ff) := by
  intro p_f pHat_f
  have hpos := smallestEigenvalue_pos D_ff hD
  have hu := isUnit_add_of_posDef_of_l2OpNorm_lt hD hΔ
  have hX : l2OpNorm (D_ff⁻¹ * ΔD_ff) < 1 := by
    calc
      l2OpNorm (D_ff⁻¹ * ΔD_ff) ≤ l2OpNorm D_ff⁻¹ * l2OpNorm ΔD_ff := l2OpNorm_mul_le _ _
      _ = (smallestEigenvalue D_ff hD)⁻¹ * l2OpNorm ΔD_ff := by rw [l2OpNorm_inv_posDef D_ff hD]
      _ < (smallestEigenvalue D_ff hD)⁻¹ * smallestEigenvalue D_ff hD :=
          mul_lt_mul_of_pos_left hΔ (inv_pos.mpr hpos)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hM_inv : l2OpNorm (1 + D_ff⁻¹ * ΔD_ff)⁻¹ * (smallestEigenvalue D_ff hD)⁻¹ ≤
      (smallestEigenvalue D_ff hD - l2OpNorm ΔD_ff)⁻¹ := by
    have hM1 := (isUnit_one_add_and_l2OpNorm_inv_le hX).2
    have hX_le : l2OpNorm (D_ff⁻¹ * ΔD_ff) ≤ (smallestEigenvalue D_ff hD)⁻¹ * l2OpNorm ΔD_ff := by
      rw [← l2OpNorm_inv_posDef D_ff hD]; exact l2OpNorm_mul_le _ _
    have h1 : 0 < 1 - (smallestEigenvalue D_ff hD)⁻¹ * l2OpNorm ΔD_ff := by
      have : (smallestEigenvalue D_ff hD)⁻¹ * l2OpNorm ΔD_ff < 1 := by
        calc
          (smallestEigenvalue D_ff hD)⁻¹ * l2OpNorm ΔD_ff
            < (smallestEigenvalue D_ff hD)⁻¹ * smallestEigenvalue D_ff hD :=
              mul_lt_mul_of_pos_left hΔ (inv_pos.mpr hpos)
          _ = 1 := inv_mul_cancel₀ hpos.ne'
      linarith
    have hM_norm := hM1.trans (inv_anti₀ h1 (by linarith))
    have hfac : smallestEigenvalue D_ff hD - l2OpNorm ΔD_ff =
        smallestEigenvalue D_ff hD * (1 - (smallestEigenvalue D_ff hD)⁻¹ * l2OpNorm ΔD_ff) := by
      field_simp [hpos.ne']
    calc
      l2OpNorm (1 + D_ff⁻¹ * ΔD_ff)⁻¹ * (smallestEigenvalue D_ff hD)⁻¹
        ≤ (1 - (smallestEigenvalue D_ff hD)⁻¹ * l2OpNorm ΔD_ff)⁻¹ *
            (smallestEigenvalue D_ff hD)⁻¹ :=
          mul_le_mul_of_nonneg_right hM_norm (inv_nonneg.mpr hpos.le)
      _ = (smallestEigenvalue D_ff hD - l2OpNorm ΔD_ff)⁻¹ := by rw [hfac, mul_inv, mul_comm]
  have herr := noisy_estimate_error_eq hD.isUnit hu.2 D_fa ΔD_fa p_a
  change pHat_f - p_f = _ at herr
  have h1 : ‖WithLp.toLp 2 (-(1 + D_ff⁻¹ * ΔD_ff)⁻¹ *ᵥ (D_ff⁻¹ *ᵥ (ΔD_fa *ᵥ p_a)))‖ ≤
      (l2OpNorm ΔD_fa * ‖WithLp.toLp 2 p_a‖) / (smallestEigenvalue D_ff hD - l2OpNorm ΔD_ff) := by
    rw [Matrix.neg_mulVec]
    change ‖-WithLp.toLp 2 ((1 + D_ff⁻¹ * ΔD_ff)⁻¹ *ᵥ (D_ff⁻¹ *ᵥ (ΔD_fa *ᵥ p_a)))‖ ≤ _
    rw [norm_neg]
    calc
      ‖WithLp.toLp 2 ((1 + D_ff⁻¹ * ΔD_ff)⁻¹ *ᵥ (D_ff⁻¹ *ᵥ (ΔD_fa *ᵥ p_a)))‖
        ≤ l2OpNorm (1 + D_ff⁻¹ * ΔD_ff)⁻¹ *
            (l2OpNorm D_ff⁻¹ * (l2OpNorm ΔD_fa * ‖WithLp.toLp 2 p_a‖)) :=
          (l2OpNorm_mulVec_le _ _).trans <| mul_le_mul_of_nonneg_left
            ((l2OpNorm_mulVec_le _ _).trans <| mul_le_mul_of_nonneg_left
              (l2OpNorm_mulVec_le _ _) (l2OpNorm_nonneg _)) (l2OpNorm_nonneg _)
      _ = (l2OpNorm (1 + D_ff⁻¹ * ΔD_ff)⁻¹ * (smallestEigenvalue D_ff hD)⁻¹) *
            (l2OpNorm ΔD_fa * ‖WithLp.toLp 2 p_a‖) := by
          rw [l2OpNorm_inv_posDef D_ff hD]; ring
      _ ≤ (smallestEigenvalue D_ff hD - l2OpNorm ΔD_ff)⁻¹ *
            (l2OpNorm ΔD_fa * ‖WithLp.toLp 2 p_a‖) :=
          mul_le_mul_of_nonneg_right hM_inv (mul_nonneg (l2OpNorm_nonneg _) (norm_nonneg _))
      _ = (l2OpNorm ΔD_fa * ‖WithLp.toLp 2 p_a‖) /
            (smallestEigenvalue D_ff hD - l2OpNorm ΔD_ff) := by rw [div_eq_inv_mul]
  have h2 : ‖WithLp.toLp 2 ((D_ff⁻¹ * ΔD_ff) *ᵥ ((1 + D_ff⁻¹ * ΔD_ff)⁻¹ *ᵥ p_f))‖ ≤
      (l2OpNorm ΔD_ff * ‖WithLp.toLp 2 p_f‖) / (smallestEigenvalue D_ff hD - l2OpNorm ΔD_ff) := by
    calc
      ‖WithLp.toLp 2 ((D_ff⁻¹ * ΔD_ff) *ᵥ ((1 + D_ff⁻¹ * ΔD_ff)⁻¹ *ᵥ p_f))‖
        ≤ (l2OpNorm D_ff⁻¹ * l2OpNorm ΔD_ff) *
            (l2OpNorm (1 + D_ff⁻¹ * ΔD_ff)⁻¹ * ‖WithLp.toLp 2 p_f‖) :=
          (l2OpNorm_mulVec_le _ _).trans <| mul_le_mul (l2OpNorm_mul_le _ _)
            (l2OpNorm_mulVec_le _ _) (norm_nonneg _)
            (mul_nonneg (l2OpNorm_nonneg _) (l2OpNorm_nonneg _))
      _ = (l2OpNorm (1 + D_ff⁻¹ * ΔD_ff)⁻¹ * (smallestEigenvalue D_ff hD)⁻¹) *
            (l2OpNorm ΔD_ff * ‖WithLp.toLp 2 p_f‖) := by
          rw [l2OpNorm_inv_posDef D_ff hD]; ring
      _ ≤ (smallestEigenvalue D_ff hD - l2OpNorm ΔD_ff)⁻¹ *
            (l2OpNorm ΔD_ff * ‖WithLp.toLp 2 p_f‖) :=
          mul_le_mul_of_nonneg_right hM_inv (mul_nonneg (l2OpNorm_nonneg _) (norm_nonneg _))
      _ = (l2OpNorm ΔD_ff * ‖WithLp.toLp 2 p_f‖) /
            (smallestEigenvalue D_ff hD - l2OpNorm ΔD_ff) := by rw [div_eq_inv_mul]
  have htri : ‖WithLp.toLp 2 (pHat_f - p_f)‖ ≤
      ‖WithLp.toLp 2 (-(1 + D_ff⁻¹ * ΔD_ff)⁻¹ *ᵥ (D_ff⁻¹ *ᵥ (ΔD_fa *ᵥ p_a)))‖ +
        ‖WithLp.toLp 2 ((D_ff⁻¹ * ΔD_ff) *ᵥ ((1 + D_ff⁻¹ * ΔD_ff)⁻¹ *ᵥ p_f))‖ := by
    rw [herr]; exact norm_sub_le (WithLp.toLp 2 _) (WithLp.toLp 2 _)
  calc
    ‖WithLp.toLp 2 (pHat_f - p_f)‖
      ≤ (l2OpNorm ΔD_fa * ‖WithLp.toLp 2 p_a‖) / (smallestEigenvalue D_ff hD - l2OpNorm ΔD_ff) +
          (l2OpNorm ΔD_ff * ‖WithLp.toLp 2 p_f‖) / (smallestEigenvalue D_ff hD - l2OpNorm ΔD_ff) :=
        htri.trans (add_le_add h1 h2)
    _ = (l2OpNorm ΔD_fa * ‖WithLp.toLp 2 p_a‖ + l2OpNorm ΔD_ff * ‖WithLp.toLp 2 p_f‖) /
          (smallestEigenvalue D_ff hD - l2OpNorm ΔD_ff) := by rw [add_div]

private lemma eq48_counterexample_of_spectral_gap {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n] {D_ff : Matrix n n ℝ} (hD : D_ff.PosDef)
    (D_fa : Matrix n m ℝ) (p_a : m → ℝ) (hp_a : WithLp.toLp 2 p_a ≠ 0)
    (v w_vec : n → ℝ) (hv : WithLp.toLp 2 v ≠ 0) (hw : WithLp.toLp 2 w_vec ≠ 0)
    (hgap : ‖WithLp.toLp 2 (D_ff *ᵥ v)‖ * ‖WithLp.toLp 2 w_vec‖ <
      ‖WithLp.toLp 2 (D_ff *ᵥ w_vec)‖ * ‖WithLp.toLp 2 v‖) :
    let ΔD_ff : Matrix n n ℝ := 0
    let ΔD_fa : Matrix n m ℝ := Matrix.of fun i j => (D_ff *ᵥ v) i * p_a j
    let p_f := -(D_ff⁻¹ *ᵥ (D_fa *ᵥ p_a))
    let pHat_f := -((D_ff + ΔD_ff)⁻¹ *ᵥ ((D_fa + ΔD_fa) *ᵥ p_a))
    l2OpNorm ΔD_ff < smallestEigenvalue D_ff hD ∧
      IsUnit (D_ff + ΔD_ff) ∧
      (l2OpNorm ΔD_fa * ‖WithLp.toLp 2 p_a‖ + l2OpNorm ΔD_ff * ‖WithLp.toLp 2 p_f‖) /
        (l2OpNorm (1 + D_ff⁻¹ * ΔD_ff) * l2OpNorm D_ff) < ‖WithLp.toLp 2 (pHat_f - p_f)‖ := by
  intro ΔD_ff ΔD_fa p_f pHat_f
  have hpos := smallestEigenvalue_pos D_ff hD
  have hΔ_lt : l2OpNorm ΔD_ff < smallestEigenvalue D_ff hD := by simpa [ΔD_ff] using hpos
  have hu := (isUnit_add_of_posDef_of_l2OpNorm_lt hD hΔ_lt).2
  have hv_pos : 0 < ‖WithLp.toLp 2 v‖ := norm_pos_iff.mpr hv
  have hw_pos : 0 < ‖WithLp.toLp 2 w_vec‖ := norm_pos_iff.mpr hw
  have ha_pos : 0 < ‖WithLp.toLp 2 p_a‖ := norm_pos_iff.mpr hp_a
  have hD_pos : 0 < l2OpNorm D_ff := by
    have h0 : 0 < ‖WithLp.toLp 2 (D_ff *ᵥ w_vec)‖ := by
      have hle : smallestEigenvalue D_ff hD * ‖WithLp.toLp 2 w_vec‖ ≤
          ‖WithLp.toLp 2 (D_ff *ᵥ w_vec)‖ :=
        smallestEigenvalue_mul_norm_le D_ff hD (WithLp.toLp 2 w_vec)
      nlinarith
    have hw_le := l2OpNorm_mulVec_le D_ff w_vec
    nlinarith
  have hD_gap : ‖WithLp.toLp 2 (D_ff *ᵥ v)‖ < l2OpNorm D_ff * ‖WithLp.toLp 2 v‖ := by
    have hw_le := l2OpNorm_mulVec_le D_ff w_vec
    have h2 : ‖WithLp.toLp 2 (D_ff *ᵥ v)‖ * ‖WithLp.toLp 2 w_vec‖ <
        (l2OpNorm D_ff * ‖WithLp.toLp 2 v‖) * ‖WithLp.toLp 2 w_vec‖ := by
      have h1 : ‖WithLp.toLp 2 (D_ff *ᵥ w_vec)‖ * ‖WithLp.toLp 2 v‖ ≤
          (l2OpNorm D_ff * ‖WithLp.toLp 2 w_vec‖) * ‖WithLp.toLp 2 v‖ :=
        mul_le_mul_of_nonneg_right hw_le (norm_nonneg _)
      linarith
    exact (mul_lt_mul_iff_left₀ hw_pos).mp h2
  have hΔfa_norm : l2OpNorm ΔD_fa ≤ ‖WithLp.toLp 2 (D_ff *ᵥ v)‖ * ‖WithLp.toLp 2 p_a‖ := by
    refine l2OpNorm_le_bound ΔD_fa (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun y => ?_
    have hvec : Matrix.toEuclideanLin ΔD_fa y =
        ⟪WithLp.toLp 2 p_a, y⟫_ℝ • WithLp.toLp 2 (D_ff *ᵥ v) := by
      ext i
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, ΔD_fa, Matrix.of_apply,
        PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm (p_a _)]
      ring
    rw [hvec, norm_smul, Real.norm_eq_abs]
    calc
      |⟪WithLp.toLp 2 p_a, y⟫_ℝ| * ‖WithLp.toLp 2 (D_ff *ᵥ v)‖
        ≤ (‖WithLp.toLp 2 p_a‖ * ‖y‖) * ‖WithLp.toLp 2 (D_ff *ᵥ v)‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ = ‖WithLp.toLp 2 (D_ff *ᵥ v)‖ * ‖WithLp.toLp 2 p_a‖ * ‖y‖ := by ring
  have hΔfa_pa : ΔD_fa *ᵥ p_a = (‖WithLp.toLp 2 p_a‖ ^ 2) • (D_ff *ᵥ v) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, ΔD_fa, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    rw [← real_inner_self_eq_norm_sq (WithLp.toLp 2 p_a)]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    simp_rw [mul_assoc, ← Finset.mul_sum, ← sq]
    ring
  have hdiff : pHat_f - p_f = -(‖WithLp.toLp 2 p_a‖ ^ 2) • v := by
    have herr := noisy_estimate_error_eq hD.isUnit hu D_fa ΔD_fa p_a
    change pHat_f - p_f = _ at herr
    have hdet := (Matrix.isUnit_iff_isUnit_det D_ff).mp hD.isUnit
    rw [herr]
    simp only [ΔD_ff, Matrix.mul_zero, add_zero, inv_one, Matrix.one_mulVec,
      Matrix.zero_mulVec, sub_zero, hΔfa_pa, Matrix.mulVec_smul, Matrix.neg_mulVec,
      neg_smul, smul_neg]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul D_ff hdet, Matrix.one_mulVec]
  have hlhs : ‖WithLp.toLp 2 (pHat_f - p_f)‖ = ‖WithLp.toLp 2 p_a‖ ^ 2 * ‖WithLp.toLp 2 v‖ := by
    rw [hdiff, neg_smul]
    change ‖-(‖WithLp.toLp 2 p_a‖ ^ 2 • WithLp.toLp 2 v)‖ = _
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨hΔ_lt, hu, ?_⟩
  rw [hlhs, show l2OpNorm (1 + D_ff⁻¹ * ΔD_ff) * l2OpNorm D_ff = l2OpNorm D_ff by simp [ΔD_ff],
    show l2OpNorm ΔD_ff = 0 by simp [ΔD_ff], zero_mul, add_zero, div_lt_iff₀ hD_pos]
  calc
    l2OpNorm ΔD_fa * ‖WithLp.toLp 2 p_a‖
      ≤ (‖WithLp.toLp 2 (D_ff *ᵥ v)‖ * ‖WithLp.toLp 2 p_a‖) * ‖WithLp.toLp 2 p_a‖ :=
        mul_le_mul_of_nonneg_right hΔfa_norm (norm_nonneg _)
    _ = ‖WithLp.toLp 2 (D_ff *ᵥ v)‖ * ‖WithLp.toLp 2 p_a‖ ^ 2 := by ring
    _ < (l2OpNorm D_ff * ‖WithLp.toLp 2 v‖) * ‖WithLp.toLp 2 p_a‖ ^ 2 :=
        mul_lt_mul_of_pos_right hD_gap (sq_pos_of_pos ha_pos)
    _ = ‖WithLp.toLp 2 p_a‖ ^ 2 * ‖WithLp.toLp 2 v‖ * l2OpNorm D_ff := by ring

private lemma det_vecCons_three (r0 r1 r2 : Fin 3 → ℝ) :
    Matrix.det ![r0, r1, r2] =
      r0 0 * r1 1 * r2 2 - r0 0 * r1 2 * r2 1 - r0 1 * r1 0 * r2 2 +
        r0 1 * r1 2 * r2 0 + r0 2 * r1 0 * r2 1 - r0 2 * r1 1 * r2 0 := by
  have h := Matrix.det_fin_three (![r0, r1, r2] : Matrix (Fin 3) (Fin 3) ℝ)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  linarith

/-- Explicit cofactor-determinant displacement weights for any 5-tuple in $\mathbb{R}^3$. -/
def detDispWeights {V : Type*} (p : V → EuclideanSpace ℝ (Fin 3))
    (t : V × V × V × V × V) : Fin 4 → ℝ :=
  let (i, j, k, h, l) := t
  let v0 := (p j - p i).ofLp
  let v1 := (p k - p i).ofLp
  let v2 := (p h - p i).ofLp
  let v3 := (p l - p i).ofLp
  ![Matrix.det ![v1, v2, v3], -Matrix.det ![v0, v2, v3],
    Matrix.det ![v0, v1, v3], -Matrix.det ![v0, v1, v2]]

/-- `detDispWeights` unconditionally produces a vanishing displacement residual. -/
theorem dispVecEval_detDispWeights {V : Type*} (p : V → EuclideanSpace ℝ (Fin 3))
    (t : V × V × V × V × V) :
    dispVecEval (detDispWeights p t) p t = 0 := by
  rcases t with ⟨i, j, k, h, l⟩
  ext a
  simp only [dispVecEval_def, detDispWeights, det_vecCons_three, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

private lemma dispMatrix_apply {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : V × V × V × V × V → Fin 4 → ℝ)
    (row : ↥(dispTupleFinset G) × Fin 3) (va : V × Fin 3) :
    dispMatrix G μ row va =
      let (i, j, k, h, l) := row.1.1
      let μt := μ row.1.1
      if row.2 = va.2 then (if va.1 = i then -(μt 0 + μt 1 + μt 2 + μt 3) else 0) +
        (if va.1 = j then μt 0 else 0) + (if va.1 = k then μt 1 else 0) +
        (if va.1 = h then μt 2 else 0) + (if va.1 = l then μt 3 else 0) else 0 := by
  rw [← anchorRigidityMatrix_inr_eq_dispMatrix G (fun _ => 0) μ (fun _ => False) (fun _ => 0),
    anchorRigidityMatrix_def, rigidityMatrixOn_def]
  simp only [Matrix.of_apply]

private def listAdj {n : ℕ} (edges : List (Fin n × Fin n)) (u v : Fin n) : Prop :=
  u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)

private instance {n : ℕ} (edges : List (Fin n × Fin n)) : DecidableRel (listAdj edges) :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)))

private def mkGraphFromEdges {n : ℕ} (edges : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj := listAdj edges
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def eq48Points : Fin 6 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![0, 0, 0] | 1 => WithLp.toLp 2 ![1, 0, 0]
  | 2 => WithLp.toLp 2 ![0, 1, 0] | 3 => WithLp.toLp 2 ![0, 0, 1]
  | 4 => WithLp.toLp 2 ![1, 1, 1] | 5 => WithLp.toLp 2 ![1, 2, 4]

private def eq48IsAnchor (v : Fin 6) : Prop := v.val < 4

private instance instDecidablePredEq48IsAnchor : DecidablePred eq48IsAnchor :=
  fun v => inferInstanceAs (Decidable (v.val < 4))

private def eq48Edges : List (Fin 6 × Fin 6) :=
  [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (1, 4), (2, 4), (3, 4),
    (0, 5), (1, 5), (2, 5), (3, 5)]

private def eq48Graph : SimpleGraph (Fin 6) := mkGraphFromEdges eq48Edges

private instance instDecidableRelEq48GraphAdj : DecidableRel eq48Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (listAdj eq48Edges u v))

private noncomputable def eq48AngleWeights : Fin 6 × Fin 6 × Fin 6 → ℝ × ℝ :=
  fun t => canonicalAnglePairWeights eq48Points t.1 t.2.1 t.2.2

private def eq48DispWeights : Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 → Fin 4 → ℝ :=
  detDispWeights eq48Points

private lemma eq48_dispTupleFinset_eq :
    dispTupleFinset eq48Graph =
      {(0, 1, 3, 4, 5), (1, 0, 2, 4, 5), (2, 1, 3, 4, 5),
       (3, 0, 2, 4, 5), (4, 0, 1, 2, 3), (5, 0, 1, 2, 3)} := by
  have hadj0 : ∀ v : Fin 6, eq48Graph.Adj 0 v ↔ v = 1 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by decide
  have hadj1 : ∀ v : Fin 6, eq48Graph.Adj 1 v ↔ v = 0 ∨ v = 2 ∨ v = 4 ∨ v = 5 := by decide
  have hadj2 : ∀ v : Fin 6, eq48Graph.Adj 2 v ↔ v = 1 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by decide
  have hadj3 : ∀ v : Fin 6, eq48Graph.Adj 3 v ↔ v = 0 ∨ v = 2 ∨ v = 4 ∨ v = 5 := by decide
  have hadj4 : ∀ v : Fin 6, eq48Graph.Adj 4 v ↔ v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by decide
  have hadj5 : ∀ v : Fin 6, eq48Graph.Adj 5 v ↔ v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by decide
  have hsorted4 : ∀ a b c d : Fin 6, a < b → b < c → c < d →
      ∀ s0 s1 s2 s3 : Fin 6, s0 < s1 → s1 < s2 → s2 < s3 →
      (a = s0 ∨ a = s1 ∨ a = s2 ∨ a = s3) → (b = s0 ∨ b = s1 ∨ b = s2 ∨ b = s3) →
      (c = s0 ∨ c = s1 ∨ c = s2 ∨ c = s3) → (d = s0 ∨ d = s1 ∨ d = s2 ∨ d = s3) →
      a = s0 ∧ b = s1 ∧ c = s2 ∧ d = s3 := by
    intro a b c d hab hbc hcd s0 s1 s2 s3 hs01 hs12 hs23 ha hb hc hd
    rcases a with ⟨a, _⟩; rcases b with ⟨b, _⟩; rcases c with ⟨c, _⟩; rcases d with ⟨d, _⟩
    rcases s0 with ⟨s0, _⟩; rcases s1 with ⟨s1, _⟩; rcases s2 with ⟨s2, _⟩; rcases s3 with ⟨s3, _⟩
    simp only [Fin.lt_def, Fin.mk.injEq] at hab hbc hcd hs01 hs12 hs23 ha hb hc hd ⊢; omega
  ext ⟨i, j, k, h, l⟩
  rw [mem_dispTupleFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hij, hik, hih, hil, hjk, hkh, hhl⟩
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij hik hih hil ⊢
    · rw [hadj0] at hij hik hih hil
      obtain ⟨rfl, rfl, rfl, rfl⟩ :=
        hsorted4 j k h l hjk hkh hhl 1 3 4 5 (by decide) (by decide) (by decide) hij hik hih hil
      exact Or.inl ⟨trivial, rfl, rfl, rfl, rfl⟩
    · rw [hadj1] at hij hik hih hil
      obtain ⟨rfl, rfl, rfl, rfl⟩ :=
        hsorted4 j k h l hjk hkh hhl 0 2 4 5 (by decide) (by decide) (by decide) hij hik hih hil
      exact Or.inr (Or.inl ⟨trivial, rfl, rfl, rfl, rfl⟩)
    · rw [hadj2] at hij hik hih hil
      obtain ⟨rfl, rfl, rfl, rfl⟩ :=
        hsorted4 j k h l hjk hkh hhl 1 3 4 5 (by decide) (by decide) (by decide) hij hik hih hil
      exact Or.inr (Or.inr (Or.inl ⟨trivial, rfl, rfl, rfl, rfl⟩))
    · rw [hadj3] at hij hik hih hil
      obtain ⟨rfl, rfl, rfl, rfl⟩ :=
        hsorted4 j k h l hjk hkh hhl 0 2 4 5 (by decide) (by decide) (by decide) hij hik hih hil
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, rfl, rfl, rfl, rfl⟩)))
    · rw [hadj4] at hij hik hih hil
      obtain ⟨rfl, rfl, rfl, rfl⟩ :=
        hsorted4 j k h l hjk hkh hhl 0 1 2 3 (by decide) (by decide) (by decide) hij hik hih hil
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, rfl, rfl, rfl, rfl⟩))))
    · rw [hadj5] at hij hik hih hil
      obtain ⟨rfl, rfl, rfl, rfl⟩ :=
        hsorted4 j k h l hjk hkh hhl 0 1 2 3 (by decide) (by decide) (by decide) hij hik hih hil
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, rfl, rfl, rfl, rfl⟩))))
  · rintro (⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩) <;>
      decide

private lemma eq48_dispWeights_tuple_eq :
    eq48DispWeights (0, 1, 3, 4, 5) = ![1, -2, -2, 1] ∧
    eq48DispWeights (1, 0, 2, 4, 5) = ![-2, 2, -4, 1] ∧
    eq48DispWeights (2, 1, 3, 4, 5) = ![4, -2, -6, 2] ∧
    eq48DispWeights (3, 0, 2, 4, 5) = ![-4, 1, 1, -1] ∧
    eq48DispWeights (4, 0, 1, 2, 3) = ![-2, 1, 1, 1] ∧
    eq48DispWeights (5, 0, 1, 2, 3) = ![-6, 1, 2, 4] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext idx; fin_cases idx <;>
        simp [eq48DispWeights, detDispWeights, det_vecCons_three, eq48Points]
      all_goals norm_num

private lemma eq48_assump : IsThreeDimLocNetworkAssump eq48Graph eq48IsAnchor eq48Points := by
  refine ⟨fun u v huv => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) huv
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) huv
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) huv
    fin_cases u <;> fin_cases v <;> simp [eq48Points] at h0 h1 h2 ⊢
  · fin_cases i <;> simp [eq48IsAnchor] at hi <;> decide
  · fin_cases i <;> simp [eq48IsAnchor] at hi <;> decide

private lemma eq48_anchorAngleDispFun_eq_zero :
    anchorAngleDispFun eq48Graph eq48AngleWeights eq48DispWeights eq48IsAnchor eq48Points = 0 := by
  rw [anchorAngleDispFun_def, angleDispFunOn_eq_zero_iff, angleFunOn_eq_zero_iff,
    dispFunOn_eq_zero_iff]
  exact ⟨fun ⟨i, j, k⟩ _ => (isAnglePairConstraint_canonicalAnglePairWeights _ i j k).1,
    fun t _ => dispVecEval_detDispWeights eq48Points t⟩

private lemma eq48_dispWeights_ne_zero :
    ∀ t ∈ dispTupleFinset eq48Graph, eq48DispWeights t ≠ 0 := by
  intro t ht
  rw [eq48_dispTupleFinset_eq] at ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := eq48_dispWeights_tuple_eq
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> intro hz <;>
    have h0' := congrFun hz 0 <;> simp_all

private lemma eq48_isLocalizable :
    IsLocalizable eq48Graph eq48DispWeights eq48IsAnchor eq48Points := by
  have hdisp0 : dispFun eq48Graph eq48DispWeights eq48Points = 0 :=
    ((angleDispFunOn_eq_zero_iff _ _ eq48AngleWeights eq48DispWeights eq48Points).mp
      eq48_anchorAngleDispFun_eq_zero).2
  rw [isLocalizable_iff_eq_of_sol eq48Graph eq48DispWeights hdisp0]
  intro q hq
  rw [isProblem1Sol_iff, dispFun_def, dispFunOn_eq_zero_iff] at hq
  have h4 := hq.1 (4, 0, 1, 2, 3) (by rw [eq48_dispTupleFinset_eq]; simp)
  have h5 := hq.1 (5, 0, 1, 2, 3) (by rw [eq48_dispTupleFinset_eq]; simp)
  obtain ⟨_, _, _, _, hμ4, hμ5⟩ := eq48_dispWeights_tuple_eq
  rw [hμ4, dispVecEval_def] at h4
  rw [hμ5, dispVecEval_def] at h5
  have ha0 : q 0 = eq48Points 0 := hq.2 0 (by decide)
  have ha1 : q 1 = eq48Points 1 := hq.2 1 (by decide)
  have ha2 : q 2 = eq48Points 2 := hq.2 2 (by decide)
  have ha3 : q 3 = eq48Points 3 := hq.2 3 (by decide)
  ext v a
  fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact congrArg (· a) ha0
  · exact congrArg (· a) ha1
  · exact congrArg (· a) ha2
  · exact congrArg (· a) ha3
  · have hfa := congrArg (· a) h4
    simp only [ha0, ha1, ha2, ha3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hfa
    fin_cases a <;> simp [eq48Points] at hfa ⊢ <;> linarith
  · have hfa := congrArg (· a) h5
    simp only [ha0, ha1, ha2, ha3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hfa
    fin_cases a <;> simp [eq48Points] at hfa ⊢ <;> linarith

private lemma eq48_infoFF_single_norm_sq (k : {v : Fin 6 // ¬ eq48IsAnchor v}) :
    let D_ff := infoFF eq48Graph eq48AngleWeights eq48DispWeights eq48IsAnchor eq48Points
    let x : FreeIdx (Fin 6) eq48IsAnchor → ℝ := Pi.single (k, 0) 1
    ‖WithLp.toLp 2 (D_ff *ᵥ x)‖ ^ 2 = if k.1 = 4 then 3725 else 425 := by
  intro D_ff x
  have hf : ∀ v : {v : Fin 6 // ¬ eq48IsAnchor v}, v = ⟨4, by decide⟩ ∨ v = ⟨5, by decide⟩ := by
    rintro ⟨v, hv⟩; fin_cases v <;> simp [eq48IsAnchor] at hv <;> simp
  let term : Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 → {v : Fin 6 // ¬ eq48IsAnchor v} → ℝ :=
    fun t v =>
      let (i, j, k', h, l) := t; let μt := eq48DispWeights t
      ((if v.1 = i then -(μt 0 + μt 1 + μt 2 + μt 3) else 0) +
        (if v.1 = j then μt 0 else 0) + (if v.1 = k' then μt 1 else 0) +
        (if v.1 = h then μt 2 else 0) + (if v.1 = l then μt 3 else 0)) *
      ((if k.1 = i then -(μt 0 + μt 1 + μt 2 + μt 3) else 0) +
        (if k.1 = j then μt 0 else 0) + (if k.1 = k' then μt 1 else 0) +
        (if k.1 = h then μt 2 else 0) + (if k.1 = l then μt 3 else 0))
  have hsingle : ∀ vf : FreeIdx (Fin 6) eq48IsAnchor,
      (D_ff *ᵥ x) vf = if vf.2 = 0 then ∑ t ∈ dispTupleFinset eq48Graph, term t vf.1 else 0 := by
    intro vf; dsimp only [D_ff]; rw [infoFF_eq_dispInfoFF]
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.transpose_apply, x, Pi.single_apply]
    rw [Finset.sum_eq_single (k, (0 : Fin 3))]
    · simp only [↓reduceIte, mul_one, Fintype.sum_prod_type]
      rcases vf with ⟨vf1, vf2⟩
      fin_cases vf2 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte,
        one_ne_zero]
      · rw [← Finset.sum_coe_sort (dispTupleFinset eq48Graph) (fun t => term t vf1)]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Fin.sum_univ_three]; simp only [dispMatrix_apply, ↓reduceIte, term]; norm_num
      · exact Finset.sum_eq_zero fun t _ => by rw [Fin.sum_univ_three]; simp [dispMatrix_apply]
      · exact Finset.sum_eq_zero fun t _ => by rw [Fin.sum_univ_three]; simp [dispMatrix_apply]
    · intro b _ hb; simp [hb]
    · simp
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := eq48_dispWeights_tuple_eq
  have hrow : ∀ v : {v : Fin 6 // ¬ eq48IsAnchor v}, (D_ff *ᵥ x) (v, 0) =
      if k.1 = 4 then (if v.1 = 4 then 58 else -19) else (if v.1 = 4 then -19 else 8) := by
    intro v; rw [hsingle (v, 0), eq48_dispTupleFinset_eq]
    rcases hf k with rfl | rfl <;> rcases hf v with rfl | rfl <;>
      simp [term, h0, h1, h2, h3, h4, h5] <;> norm_num
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_prod_type]
  have hfree : (Finset.univ : Finset {v : Fin 6 // ¬ eq48IsAnchor v}) =
      {⟨4, by decide⟩, ⟨5, by decide⟩} := by ext v; simp [hf v]
  have hother : ∀ v : {v : Fin 6 // ¬ eq48IsAnchor v}, ∀ a : Fin 3, a ≠ 0 →
      (D_ff *ᵥ x) (v, a) = 0 := fun v a ha => by rw [hsingle (v, a)]; simp [ha]
  rw [hfree, Finset.sum_pair (by decide)]
  simp only [Fin.sum_univ_three, hother _ 1 (by decide), hother _ 2 (by decide), mul_zero,
    add_zero, hrow ⟨4, by decide⟩, hrow ⟨5, by decide⟩]
  rcases hf k with rfl | rfl <;> norm_num

/-- Genuine localizable 3-D network counterexample refuting Eq. `(48)` under all standing
assumptions of the paper (`IsThreeDimLocNetworkAssump`, `anchorAngleDispFun = 0`,
`IsLocalizable`, and `l2OpNorm ΔD_ff < smallestEigenvalue D_ff`). -/
theorem eq48_counterexample :
    ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (isAnchor : V → Prop) (_ : DecidablePred isAnchor)
      (_ : Nonempty (FreeIdx V isAnchor)) (w : V × V × V → ℝ × ℝ)
      (μ : V × V × V × V × V → Fin 4 → ℝ) (p : V → EuclideanSpace ℝ (Fin 3))
      (ΔD_ff : Matrix (FreeIdx V isAnchor) (FreeIdx V isAnchor) ℝ)
      (ΔD_fa : Matrix (FreeIdx V isAnchor) (AnchorIdx V isAnchor) ℝ),
      IsThreeDimLocNetworkAssump G isAnchor p ∧
      anchorAngleDispFun G w μ isAnchor p = 0 ∧
      (∀ t ∈ dispTupleFinset G, μ t ≠ 0) ∧
      IsLocalizable G μ isAnchor p ∧
      ∃ hD : (infoFF G w μ isAnchor p).PosDef,
        l2OpNorm ΔD_ff < smallestEigenvalue (infoFF G w μ isAnchor p) hD ∧
        IsUnit (infoFF G w μ isAnchor p + ΔD_ff) ∧
        let D_ff := infoFF G w μ isAnchor p
        let D_fa := infoFA G w μ isAnchor p
        let p_a := anchorVec isAnchor p
        let p_f := -(D_ff⁻¹ *ᵥ (D_fa *ᵥ p_a))
        let pHat_f := -((D_ff + ΔD_ff)⁻¹ *ᵥ ((D_fa + ΔD_fa) *ᵥ p_a))
        (l2OpNorm ΔD_fa * ‖WithLp.toLp 2 p_a‖ + l2OpNorm ΔD_ff * ‖WithLp.toLp 2 p_f‖) /
          (l2OpNorm (1 + D_ff⁻¹ * ΔD_ff) * l2OpNorm D_ff) < ‖WithLp.toLp 2 (pHat_f - p_f)‖ := by
  have hdisp0 : dispFun eq48Graph eq48DispWeights eq48Points = 0 :=
    ((angleDispFunOn_eq_zero_iff _ _ eq48AngleWeights eq48DispWeights eq48Points).mp
      eq48_anchorAngleDispFun_eq_zero).2
  have hD := infoFF_posDef_of_isLocalizable eq48Graph eq48AngleWeights eq48DispWeights eq48IsAnchor
    hdisp0 eq48_isLocalizable
  let _ : Nonempty (FreeIdx (Fin 6) eq48IsAnchor) := ⟨(⟨4, by decide⟩, 0)⟩
  let v_vec : FreeIdx (Fin 6) eq48IsAnchor → ℝ := Pi.single (⟨5, by decide⟩, 0) 1
  let w_vec : FreeIdx (Fin 6) eq48IsAnchor → ℝ := Pi.single (⟨4, by decide⟩, 0) 1
  have hv_ne : WithLp.toLp 2 v_vec ≠ 0 := fun h0 => by
    have h1 := congrArg (fun x : EuclideanSpace ℝ _ => x.ofLp (⟨5, by decide⟩, 0)) h0
    simp [v_vec] at h1
  have hw_ne : WithLp.toLp 2 w_vec ≠ 0 := fun h0 => by
    have h1 := congrArg (fun x : EuclideanSpace ℝ _ => x.ofLp (⟨4, by decide⟩, 0)) h0
    simp [w_vec] at h1
  have ha_ne : WithLp.toLp 2 (anchorVec eq48IsAnchor eq48Points) ≠ 0 := fun h0 => by
    have h1 := congrArg (fun x : EuclideanSpace ℝ _ => x.ofLp (⟨1, by decide⟩, 0)) h0
    simp [anchorVec_apply, eq48Points] at h1
  have hunit_norm : ∀ k : {v : Fin 6 // ¬ eq48IsAnchor v},
      ‖WithLp.toLp 2 (Pi.single (k, (0 : Fin 3)) (1 : ℝ) :
        FreeIdx (Fin 6) eq48IsAnchor → ℝ)‖ = 1 := fun k => by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq]
    simp [Pi.single_apply]
  have hgap : ‖WithLp.toLp 2 (infoFF eq48Graph eq48AngleWeights eq48DispWeights eq48IsAnchor
        eq48Points *ᵥ v_vec)‖ * ‖WithLp.toLp 2 w_vec‖ <
      ‖WithLp.toLp 2 (infoFF eq48Graph eq48AngleWeights eq48DispWeights eq48IsAnchor
        eq48Points *ᵥ w_vec)‖ * ‖WithLp.toLp 2 v_vec‖ := by
    rw [hunit_norm ⟨5, by decide⟩, hunit_norm ⟨4, by decide⟩, mul_one, mul_one]
    refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [eq48_infoFF_single_norm_sq ⟨5, by decide⟩, eq48_infoFF_single_norm_sq ⟨4, by decide⟩]
    norm_num
  have hmain := eq48_counterexample_of_spectral_gap hD
    (infoFA eq48Graph eq48AngleWeights eq48DispWeights eq48IsAnchor eq48Points)
    (anchorVec eq48IsAnchor eq48Points) ha_ne v_vec w_vec hv_ne hw_ne hgap
  refine ⟨Fin 6, inferInstance, inferInstance, eq48Graph, inferInstance, eq48IsAnchor,
    inferInstance, inferInstance, eq48AngleWeights, eq48DispWeights, eq48Points,
    0, Matrix.of (fun i j => (infoFF eq48Graph eq48AngleWeights eq48DispWeights eq48IsAnchor
      eq48Points *ᵥ v_vec) i * anchorVec eq48IsAnchor eq48Points j),
    eq48_assump, eq48_anchorAngleDispFun_eq_zero, eq48_dispWeights_ne_zero, eq48_isLocalizable,
    hD, hmain.1, hmain.2.1, hmain.2.2⟩

end HendersonSearleAndBounds

end Papers.arxiv_2312_11888
