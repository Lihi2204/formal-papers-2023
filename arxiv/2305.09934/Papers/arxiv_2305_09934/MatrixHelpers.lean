module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingzhe Xu, Cheng Lu, Zhibin Deng, Ya-Feng
   Liu, "New semidefinite relaxations for a class of complex quadratic programming problems",
   arXiv:2305.09934, https://arxiv.org/abs/2305.09934, DOI:
   https://doi.org/10.1007/s10898-023-01290-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Matrix.Order

/-!
# Hermitian, Positive-Semidefinite, and Rank-One Matrix Helpers

This module provides shared matrix trace inner products, Hermitian quadratic forms, positive-
semidefinite trace and $2 \times 2$ principal minor inequalities, and rank-one outer product
identities used across the semidefinite relaxations of `arXiv:2305.09934v1`.

## Main declarations

- **Frobenius inner product and quadratic form**:
  `Papers.arxiv_2305_09934.frobInner`, `Papers.arxiv_2305_09934.frobInner_def`,
  `Papers.arxiv_2305_09934.frobInner_zero_left`,
  `Papers.arxiv_2305_09934.frobInner_zero_right`,
  `Papers.arxiv_2305_09934.frobInner_add_right`,
  `Papers.arxiv_2305_09934.frobInner_smul_right`,
  `Papers.arxiv_2305_09934.quadForm`, `Papers.arxiv_2305_09934.quadForm_def`,
  `Papers.arxiv_2305_09934.quadForm_zero`.
- **Hermitian and positive-semidefinite trace inequalities**:
  `Papers.arxiv_2305_09934.im_dotProduct_mulVec_eq_zero_of_isHermitian`,
  `Papers.arxiv_2305_09934.im_trace_conjTranspose_mul_eq_zero`,
  `Papers.arxiv_2305_09934.frobInner_nonneg_of_posSemidef`,
  `Papers.arxiv_2305_09934.trace_mul_nonneg_of_posSemidef_real`,
  `Papers.arxiv_2305_09934.frobInner_real_nonneg_of_posSemidef`,
  `Papers.arxiv_2305_09934.frobInner_le_of_posSemidef_of_re_diag_le`.
- **Diagonal and $2 \times 2$ principal minor bounds**:
  `Papers.arxiv_2305_09934.im_diag_eq_zero_of_isHermitian`,
  `Papers.arxiv_2305_09934.re_diag_nonneg_of_posSemidef`,
  `Papers.arxiv_2305_09934.norm_sq_apply_le_re_diag_mul_of_posSemidef`,
  `Papers.arxiv_2305_09934.norm_apply_le_sqrt_re_diag_mul_of_posSemidef`,
  `Papers.arxiv_2305_09934.diag_nonneg_of_posSemidef_real`,
  `Papers.arxiv_2305_09934.sq_apply_le_diag_mul_of_posSemidef_real`,
  `Papers.arxiv_2305_09934.abs_apply_le_sqrt_diag_mul_of_posSemidef_real`.
- **Rank-one outer products**:
  `Papers.arxiv_2305_09934.frobInner_vecMulVec_star`,
  `Papers.arxiv_2305_09934.quadForm_vecMulVec_star`,
  `Papers.arxiv_2305_09934.isHermitian_vecMulVec_star`,
  `Papers.arxiv_2305_09934.posSemidef_vecMulVec_star`,
  `Papers.arxiv_2305_09934.posSemidef_vecMulVec_self_real`,
  `Papers.arxiv_2305_09934.rank_vecMulVec_star_eq_one`,
  `Papers.arxiv_2305_09934.re_vecMulVec_star_diag`,
  `Papers.arxiv_2305_09934.re_trace_vecMulVec_star`.

## Source correspondence

Anchored to `CSDR.tex` (`arXiv:2305.09934v1`):

- Section 1 and Section 2: Frobenius inner product `Re(Tr(Aᴴ B))`, Hermitian quadratic forms
  `Re(xᴴ Q x)`,
  and positive-semidefinite principal minor bounds.
- Section 4 (`\label{ECSDP2}` and Eq. `(20)`) and Section 5: trace nonnegativity of
  positive-semidefinite matrix products, Frobenius
  diagonal bounds, and rank-one outer product identities.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_09934

open Matrix
open scoped ComplexOrder

/-! ### Frobenius inner product and quadratic form -/

section InnerAndQuadForm

/-- Real part of the Frobenius trace inner product `Re(Tr(Aᴴ * B))` of two complex square
matrices. -/
noncomputable def frobInner {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) : ℝ :=
  ((Aᴴ * B).trace).re

/-- Definitional equality for `Papers.arxiv_2305_09934.frobInner`. -/
lemma frobInner_def {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    frobInner A B = ((Aᴴ * B).trace).re := by rfl

/-- Zero left-argument simplification for `Papers.arxiv_2305_09934.frobInner`. -/
@[simp]
lemma frobInner_zero_left {ι : Type*} [Fintype ι] (B : Matrix ι ι ℂ) :
    frobInner 0 B = 0 := by
  simp [frobInner_def]

/-- Zero right-argument simplification for `Papers.arxiv_2305_09934.frobInner`. -/
@[simp]
lemma frobInner_zero_right {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobInner A 0 = 0 := by
  simp [frobInner_def]

/-- Right additivity of `Papers.arxiv_2305_09934.frobInner`. -/
lemma frobInner_add_right {ι : Type*} [Fintype ι] (A B C : Matrix ι ι ℂ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  rw [frobInner_def, frobInner_def, frobInner_def, Matrix.mul_add, Matrix.trace_add,
    Complex.add_re]

/-- Real scalar homogeneity in the second argument of `Papers.arxiv_2305_09934.frobInner`. -/
lemma frobInner_smul_right {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (c : ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_def, frobInner_def, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Real part of the Hermitian quadratic form `Re(xᴴ Q x)` of a complex matrix `Q` at `x`. -/
noncomputable def quadForm {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  (star x ⬝ᵥ (Q *ᵥ x)).re

/-- Definitional equality for `Papers.arxiv_2305_09934.quadForm`. -/
lemma quadForm_def {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℂ) (x : ι → ℂ) :
    quadForm Q x = (star x ⬝ᵥ (Q *ᵥ x)).re := by rfl

/-- Zero vector evaluation of `Papers.arxiv_2305_09934.quadForm`. -/
@[simp]
lemma quadForm_zero {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℂ) :
    quadForm Q 0 = 0 := by
  simp [quadForm_def]

/-- For a Hermitian matrix `Q`, the complex sesquilinear evaluation `star x ⬝ᵥ (Q *ᵥ x)` has zero
imaginary part. -/
theorem im_dotProduct_mulVec_eq_zero_of_isHermitian {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.IsHermitian) (x : ι → ℂ) :
    (star x ⬝ᵥ (Q *ᵥ x)).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (star x ⬝ᵥ (Q *ᵥ x)) = star x ⬝ᵥ (Q *ᵥ x)
  rw [← star_dotProduct, star_mulVec, hQ.eq, ← dotProduct_mulVec]

/-- For Hermitian matrices `A` and `B`, the trace `(Aᴴ * B).trace` has zero imaginary part. -/
theorem im_trace_conjTranspose_mul_eq_zero {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((Aᴴ * B).trace).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star ((Aᴴ * B).trace) = (Aᴴ * B).trace
  rw [← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    hA.eq, hB.eq, Matrix.trace_mul_comm B A]

end InnerAndQuadForm

/-! ### Positive-semidefinite trace and principal minor inequalities -/

section PosSemidefInequalities

/-- The Frobenius inner product of two complex positive-semidefinite matrices is nonnegative. -/
theorem frobInner_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ frobInner A B := by
  have hhad : (A ⊙ Bᵀ).PosSemidef := hA.hadamard hB.transpose
  have hsum : star (fun _ : ι ↦ (1 : ℂ)) ⬝ᵥ ((A ⊙ Bᵀ) *ᵥ fun _ : ι ↦ (1 : ℂ)) =
      (Aᴴ * B).trace := by
    rw [hA.isHermitian.eq]
    simp [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.mul_apply]
  rw [frobInner_def, ← hsum]
  exact hhad.re_dotProduct_nonneg (fun _ ↦ 1)

/-- The trace of `S * R` is nonnegative for real positive-semidefinite matrices `S` and `R`. -/
theorem trace_mul_nonneg_of_posSemidef_real {ι : Type*} [Fintype ι]
    {S R : Matrix ι ι ℝ} (hS : S.PosSemidef) (hR : R.PosSemidef) :
    0 ≤ (S * R).trace := by
  have hhad : (S ⊙ Rᵀ).PosSemidef := hS.hadamard hR.transpose
  have hsum : star (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ ((S ⊙ Rᵀ) *ᵥ fun _ : ι ↦ (1 : ℝ)) =
      (S * R).trace := by
    simp [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.mul_apply]
  rw [← hsum]
  exact hhad.dotProduct_mulVec_nonneg (fun _ ↦ 1)

/-- The trace inner product `(Sᵀ * R).trace` is nonnegative for real positive-semidefinite matrices
`S` and `R`. -/
theorem frobInner_real_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {S R : Matrix ι ι ℝ} (hS : S.PosSemidef) (hR : R.PosSemidef) :
    0 ≤ (Sᵀ * R).trace := by
  have hST : Sᵀ = S := hS.isHermitian
  rw [hST]
  exact trace_mul_nonneg_of_posSemidef_real hS hR

/-- Diagonal entries of a complex Hermitian matrix have zero imaginary part. -/
theorem im_diag_eq_zero_of_isHermitian {ι : Type*}
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (i : ι) :
    (X i i).im = 0 :=
  Complex.conj_eq_iff_im.mp (hX.apply i i)

/-- Diagonal entries of a complex positive-semidefinite matrix have nonnegative real part. -/
theorem re_diag_nonneg_of_posSemidef {ι : Type*}
    {X : Matrix ι ι ℂ} (hX : X.PosSemidef) (i : ι) :
    0 ≤ (X i i).re :=
  (Complex.nonneg_iff.mp hX.diag_nonneg).1

/-- For a complex positive-semidefinite matrix `X`, every entry satisfies the `2 × 2` principal
minor bound `‖X i j‖ ^ 2 ≤ (X i i).re * (X j j).re`. -/
theorem norm_sq_apply_le_re_diag_mul_of_posSemidef {ι : Type*}
    {X : Matrix ι ι ℂ} (hX : X.PosSemidef) (i j : ι) :
    ‖X i j‖ ^ 2 ≤ (X i i).re * (X j j).re := by
  have hsub : (X.submatrix ![i, j] ![i, j]).PosSemidef := hX.submatrix ![i, j]
  have hdet : 0 ≤ ((X.submatrix ![i, j] ![i, j]).det).re :=
    (Complex.nonneg_iff.mp hsub.det_nonneg).1
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  have hji : X j i = star (X i j) := (hX.isHermitian.apply j i).symm
  have hmul : X i j * X j i = ((‖X i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [hji, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  have him_i : (X i i).im = 0 := im_diag_eq_zero_of_isHermitian hX.isHermitian i
  have him_j : (X j j).im = 0 := im_diag_eq_zero_of_isHermitian hX.isHermitian j
  rw [hmul, Complex.sub_re, Complex.mul_re, him_i, him_j, mul_zero, sub_zero,
    Complex.ofReal_re] at hdet
  linarith

/-- Square-root form of the `2 × 2` principal minor bound for complex positive-semidefinite
matrices: `‖X i j‖ ≤ √((X i i).re * (X j j).re)`. -/
theorem norm_apply_le_sqrt_re_diag_mul_of_posSemidef {ι : Type*}
    {X : Matrix ι ι ℂ} (hX : X.PosSemidef) (i j : ι) :
    ‖X i j‖ ≤ Real.sqrt ((X i i).re * (X j j).re) :=
  Real.le_sqrt_of_sq_le (norm_sq_apply_le_re_diag_mul_of_posSemidef hX i j)

/-- Diagonal entries of a real positive-semidefinite matrix are nonnegative. -/
theorem diag_nonneg_of_posSemidef_real {ι : Type*}
    {R : Matrix ι ι ℝ} (hR : R.PosSemidef) (i : ι) :
    0 ≤ R i i :=
  hR.diag_nonneg

/-- For a real positive-semidefinite matrix `R`, every entry satisfies the `2 × 2` principal minor
bound `(R i j) ^ 2 ≤ R i i * R j j`. -/
theorem sq_apply_le_diag_mul_of_posSemidef_real {ι : Type*}
    {R : Matrix ι ι ℝ} (hR : R.PosSemidef) (i j : ι) :
    (R i j) ^ 2 ≤ R i i * R j j := by
  have hsub : (R.submatrix ![i, j] ![i, j]).PosSemidef := hR.submatrix ![i, j]
  have hdet : 0 ≤ (R.submatrix ![i, j] ![i, j]).det := hsub.det_nonneg
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  have hji : R j i = R i j := by simpa using (hR.isHermitian.apply j i).symm
  rw [hji, ← sq] at hdet
  linarith

/-- Square-root form of the `2 × 2` principal minor bound for real positive-semidefinite matrices:
`|R i j| ≤ √(R i i * R j j)`. -/
theorem abs_apply_le_sqrt_diag_mul_of_posSemidef_real {ι : Type*}
    {R : Matrix ι ι ℝ} (hR : R.PosSemidef) (i j : ι) :
    |R i j| ≤ Real.sqrt (R i i * R j j) :=
  Real.abs_le_sqrt (sq_apply_le_diag_mul_of_posSemidef_real hR i j)

/-- Upper bound on `frobInner Q X` for a positive-semidefinite matrix `X` whose diagonal real parts
are bounded above by `B`. -/
theorem frobInner_le_of_posSemidef_of_re_diag_le {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℂ) {X : Matrix ι ι ℂ} {B : ℝ}
    (hX : X.PosSemidef) (hB : ∀ i : ι, (X i i).re ≤ B) :
    frobInner Q X ≤ (∑ i : ι, ∑ j : ι, ‖Qᴴ i j‖) * max 0 B := by
  have hB0 : 0 ≤ max 0 B := le_max_left 0 B
  have hXnorm : ∀ j i : ι, ‖X j i‖ ≤ max 0 B := fun j i ↦ by
    have hsq := norm_sq_apply_le_re_diag_mul_of_posSemidef hX j i
    have hjB : (X j j).re ≤ max 0 B := (hB j).trans (le_max_right 0 B)
    have hiB : (X i i).re ≤ max 0 B := (hB i).trans (le_max_right 0 B)
    have hprod : (X j j).re * (X i i).re ≤ (max 0 B) ^ 2 := by
      rw [sq]
      exact mul_le_mul hjB hiB (re_diag_nonneg_of_posSemidef hX i) hB0
    exact (sq_le_sq₀ (norm_nonneg _) hB0).mp (hsq.trans hprod)
  rw [frobInner_def]
  calc
    ((Qᴴ * X).trace).re ≤ ‖(Qᴴ * X).trace‖ := Complex.re_le_norm _
    _ = ‖∑ i : ι, ∑ j : ι, Qᴴ i j * X j i‖ := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    _ ≤ ∑ i : ι, ‖∑ j : ι, Qᴴ i j * X j i‖ := norm_sum_le _ _
    _ ≤ ∑ i : ι, ∑ j : ι, ‖Qᴴ i j * X j i‖ :=
        Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
    _ = ∑ i : ι, ∑ j : ι, ‖Qᴴ i j‖ * ‖X j i‖ := by simp_rw [norm_mul]
    _ ≤ ∑ i : ι, ∑ j : ι, ‖Qᴴ i j‖ * max 0 B :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hXnorm j i) (norm_nonneg _)
    _ = (∑ i : ι, ∑ j : ι, ‖Qᴴ i j‖) * max 0 B := by simp_rw [← Finset.sum_mul]

end PosSemidefInequalities

/-! ### Rank-one outer products -/

section RankOneOuterProducts

private lemma trace_conjTranspose_mul_vecMulVec_star {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.IsHermitian) (x : ι → ℂ) :
    (Qᴴ * Matrix.vecMulVec x (star x)).trace = star x ⬝ᵥ (Q *ᵥ x) := by
  rw [hQ.eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For a Hermitian matrix `Q`, the Frobenius inner product of `Q` against the rank-one outer
product `x xᴴ` equals `quadForm Q x`. -/
theorem frobInner_vecMulVec_star {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.IsHermitian) (x : ι → ℂ) :
    frobInner Q (Matrix.vecMulVec x (star x)) = quadForm Q x := by
  rw [frobInner_def, quadForm_def, trace_conjTranspose_mul_vecMulVec_star hQ x]

/-- For any vector `h`, the Hermitian quadratic form of the rank-one outer product `h hᴴ` at `x`
equals the squared inner-product magnitude `‖star h ⬝ᵥ x‖ ^ 2`. -/
theorem quadForm_vecMulVec_star {ι : Type*} [Fintype ι] (h x : ι → ℂ) :
    quadForm (Matrix.vecMulVec h (star h)) x = ‖star h ⬝ᵥ x‖ ^ 2 := by
  rw [quadForm_def]
  have hdot : star x ⬝ᵥ (Matrix.vecMulVec h (star h) *ᵥ x) =
      star (star h ⬝ᵥ x) * (star h ⬝ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
      star_mul', star_star]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdot, mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-- The rank-one outer product `x xᴴ` of a complex vector `x` is Hermitian. -/
theorem isHermitian_vecMulVec_star {ι : Type*} (x : ι → ℂ) :
    (Matrix.vecMulVec x (star x)).IsHermitian := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

/-- The rank-one outer product `v vᴴ` over any `RCLike` field is positive semidefinite. -/
theorem posSemidef_vecMulVec_star {𝕜 ι : Type*} [RCLike 𝕜] [Finite ι] (v : ι → 𝕜) :
    (Matrix.vecMulVec v (star v)).PosSemidef := by
  let C : Matrix ι Unit 𝕜 := Matrix.of fun i _ ↦ v i
  have heq : Matrix.vecMulVec v (star v) = C * Cᴴ := by
    ext i j
    simp [C, Matrix.vecMulVec_apply, Matrix.mul_apply]
  rw [heq]
  exact Matrix.posSemidef_self_mul_conjTranspose C

/-- The rank-one outer product `r rᵀ` of a real vector `r` is positive semidefinite. -/
theorem posSemidef_vecMulVec_self_real {ι : Type*} [Finite ι] (r : ι → ℝ) :
    (Matrix.vecMulVec r r).PosSemidef := by
  simpa using posSemidef_vecMulVec_star r

/-- The rank-one outer product `x xᴴ` of a nonzero complex vector `x` has matrix rank `1`. -/
theorem rank_vecMulVec_star_eq_one {ι : Type*} [Fintype ι]
    {x : ι → ℂ} (hx : x ≠ 0) :
    (Matrix.vecMulVec x (star x)).rank = 1 := by
  classical
  refine le_antisymm (Matrix.rank_vecMulVec_le x (star x)) ?_
  have hex : ∃ i : ι, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  let v : ι → ℂ := (Matrix.vecMulVec x (star x)).mulVecLin (Pi.single i₀ 1)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hval : v i₀ = 0 := congrFun hv0 i₀
    have hcalc : v i₀ = x i₀ * star (x i₀) := by
      simp [v, Matrix.vecMulVec_apply]
    rw [hcalc, mul_eq_zero, star_eq_zero] at hval
    exact hi₀ (hval.elim id id)
  have hmem : v ∈ LinearMap.range (Matrix.vecMulVec x (star x)).mulVecLin :=
    ⟨Pi.single i₀ 1, rfl⟩
  have hbot : LinearMap.range (Matrix.vecMulVec x (star x)).mulVecLin ≠ ⊥ := by
    intro h_eq
    rw [h_eq, Submodule.mem_bot] at hmem
    exact hv_ne hmem
  exact Submodule.one_le_finrank_iff.mpr hbot

/-- Diagonal entry real part of `x xᴴ` equals `‖x i‖ ^ 2`. -/
lemma re_vecMulVec_star_diag {ι : Type*} (x : ι → ℂ) (i : ι) :
    ((Matrix.vecMulVec x (star x)) i i).re = ‖x i‖ ^ 2 := by
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Real part of the trace of `x xᴴ` equals `∑ i, ‖x i‖ ^ 2`. -/
theorem re_trace_vecMulVec_star {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    (Matrix.vecMulVec x (star x)).trace.re = ∑ i : ι, ‖x i‖ ^ 2 := by
  rw [Matrix.trace, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simpa only [Matrix.diag_apply] using re_vecMulVec_star_diag x i

end RankOneOuterProducts

end Papers.arxiv_2305_09934
