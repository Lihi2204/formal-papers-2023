module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doseon Kim, Sungyoon Cho, Wonjae Shin,
   Jeonghun Park, Dong Ku Kim, "Distributed Precoding for Satellite-Terrestrial Integrated
   Networks Without Sharing CSIT: A Rate-Splitting Approach", arXiv:2309.06325 (v4),
   https://arxiv.org/abs/2309.06325. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Hermitian Quadratic-Form and Rayleigh-Quotient Fréchet Calculus (`arXiv:2309.06325v4`)

Real-valued Hermitian quadratic forms `x ↦ Re (xᴴ M x)`, Euclidean squared norm `normSqVec`,
Wirtinger real-linear Riesz pairing `wirtingerFDeriv`, Fréchet derivatives of base-2 logarithmic
Rayleigh quotients, Euler's radial derivative identity for degree-0 homogeneous functionals, and
radial unit-sphere normalization `rayNormalize` used throughout Sections III and IV of
`arXiv:2309.06325v4` under standard Lean axioms.

## Main declarations

- `hermitianQuadForm`, `hermitianQuadForm_def`, `hermitianQuadForm_zero`,
  `hermitianQuadForm_add`, `hermitianQuadForm_sub`, `hermitianQuadForm_real_smul`,
  `hermitianQuadForm_sum`, `hermitianQuadForm_smul`, `hermitianQuadForm_eq_re_dotProduct_mulVec`,
  `complex_sum_eq_hermitianQuadForm`, `hermitianQuadForm_vecMulVec_self_star`,
  `hermitianQuadForm_nonneg_of_posSemidef`, `hermitianQuadForm_pos_of_posDef`
- `normSqVec`, `normSqVec_def`, `hermitianQuadForm_one`, `normSqVec_nonneg`,
  `normSqVec_eq_zero_iff`, `normSqVec_pos_of_ne_zero`, `normSqVec_smul`
- `wirtingerFDeriv`, `wirtingerFDeriv_apply`, `wirtingerFDeriv_zero`, `wirtingerFDeriv_add`,
  `wirtingerFDeriv_sub`, `wirtingerFDeriv_smul`, `wirtingerFDeriv_sum`,
  `wirtingerFDeriv_eq_zero_iff`, `wirtingerFDeriv_inj`, `wirtingerFDeriv_mulVec_self`
- `hasFDerivAt_hermitianQuadForm`, `fderiv_hermitianQuadForm_apply`, `hasFDerivAt_normSqVec`,
  `fderiv_normSqVec_self`
- `logRayleighQuotient`, `logRayleighQuotient_def`, `logRayleighQuotient_smul`,
  `hasFDerivAt_logRayleighQuotient`, `fderiv_logRayleighQuotient_apply`,
  `fderiv_logRayleighQuotient_eq_zero_iff`, `hasFDerivAt_logb_hermitianQuadForm`
- `euler_radial_deriv_of_posHom`, `rayNormalize`, `rayNormalize_def`, `normSqVec_rayNormalize`,
  `rayNormalize_eq_self_of_normSqVec_eq_one`

## Source correspondence

In `main.tex` (`arXiv:2309.06325v4`):
- Section III-A, Eqs. (27)–(31) (lines 593–623): Rayleigh-quotient quadratic forms and unit-sphere
  normalization `‖f̄‖² = 1`, `‖v̄‖² = 1`.
- Section IV-B, Lemma 1 (lines 920–968) and Appendix A (lines 1284–1335): Wirtinger / Fréchet
  derivatives of `log₂(xᴴ M x / xᴴ N x)` and `log₂(xᴴ L x)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_06325

open Filter Finset Matrix
open scoped ComplexOrder Topology

/-! ### 1. Real-Valued Hermitian Quadratic Forms and Squared Norm -/

/-- Real-valued Hermitian quadratic form `x ↦ Re (xᴴ M x)` on `ι → ℂ`. -/
def hermitianQuadForm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  (∑ i, ∑ j, star (x i) * M i j * x j).re

/-- Definitional unfolding of `hermitianQuadForm`. -/
theorem hermitianQuadForm_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (x : ι → ℂ) :
    hermitianQuadForm M x = (∑ i, ∑ j, star (x i) * M i j * x j).re := by rfl

/-- `hermitianQuadForm` of the zero matrix vanishes. -/
@[simp] theorem hermitianQuadForm_zero {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    hermitianQuadForm (0 : Matrix ι ι ℂ) x = 0 := by
  simp [hermitianQuadForm_def]

/-- Evaluation of `hermitianQuadForm M` at the zero vector vanishes. -/
@[simp] theorem hermitianQuadForm_apply_zero {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    hermitianQuadForm M (0 : ι → ℂ) = 0 := by
  simp [hermitianQuadForm_def]

/-- Additivity of `hermitianQuadForm` in the matrix argument. -/
theorem hermitianQuadForm_add {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℂ) (x : ι → ℂ) :
    hermitianQuadForm (M + N) x = hermitianQuadForm M x + hermitianQuadForm N x := by
  simp only [hermitianQuadForm_def, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib,
    Complex.add_re]

/-- Subtractivity of `hermitianQuadForm` in the matrix argument. -/
theorem hermitianQuadForm_sub {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℂ) (x : ι → ℂ) :
    hermitianQuadForm (M - N) x = hermitianQuadForm M x - hermitianQuadForm N x := by
  simp only [hermitianQuadForm_def, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib,
    Complex.sub_re]

/-- Real homogeneity of `hermitianQuadForm` in the matrix argument. -/
theorem hermitianQuadForm_real_smul {ι : Type*} [Fintype ι] (r : ℝ) (M : Matrix ι ι ℂ)
    (x : ι → ℂ) : hermitianQuadForm (r • M) x = r * hermitianQuadForm M x := by
  simp only [hermitianQuadForm_def, Matrix.smul_apply, Complex.real_smul]
  have h : ∑ i, ∑ j, star (x i) * ((r : ℂ) * M i j) * x j =
      (r : ℂ) * ∑ i, ∑ j, star (x i) * M i j * x j := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h, Complex.re_ofReal_mul]

/-- Complex-coerced real scalar homogeneity of `hermitianQuadForm`. -/
theorem hermitianQuadForm_ofReal_smul {ι : Type*} [Fintype ι] (r : ℝ) (M : Matrix ι ι ℂ)
    (x : ι → ℂ) : hermitianQuadForm ((r : ℂ) • M) x = r * hermitianQuadForm M x := by
  simpa [Complex.real_smul] using hermitianQuadForm_real_smul r M x

/-- Finite-sum linearity of `hermitianQuadForm` in the matrix argument. -/
theorem hermitianQuadForm_sum {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (f : κ → Matrix ι ι ℂ) (x : ι → ℂ) :
    hermitianQuadForm (∑ k ∈ s, f k) x = ∑ k ∈ s, hermitianQuadForm (f k) x := by
  simp only [hermitianQuadForm_def, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum,
    Complex.re_sum]
  have h1 : ∀ i : ι, (∑ j : ι, ∑ k ∈ s, (star (x i) * f k i j * x j).re) =
      ∑ k ∈ s, ∑ j : ι, (star (x i) * f k i j * x j).re := fun _ ↦ Finset.sum_comm
  simp_rw [h1]
  exact Finset.sum_comm

/-- Quadratic scaling of `hermitianQuadForm` under complex scalar multiplication. -/
theorem hermitianQuadForm_smul {ι : Type*} [Fintype ι] (c : ℂ) (M : Matrix ι ι ℂ) (x : ι → ℂ) :
    hermitianQuadForm M (c • x) = Complex.normSq c * hermitianQuadForm M x := by
  rw [hermitianQuadForm_def, hermitianQuadForm_def]
  have h : ∑ i, ∑ j, star ((c • x) i) * M i j * (c • x) j =
      (Complex.normSq c : ℂ) * ∑ i, ∑ j, star (x i) * M i j * x j := by
    simp only [Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : star c * c = (Complex.normSq c : ℂ) := by
      rw [RCLike.star_def, Complex.conj_mul']
      exact_mod_cast (Complex.normSq_eq_norm_sq c).symm
    calc (star (x i) * star c) * M i j * (c * x j)
        = (star c * c) * (star (x i) * M i j * x j) := by ring
      _ = (Complex.normSq c : ℂ) * (star (x i) * M i j * x j) := by rw [hc]
  rw [h, Complex.re_ofReal_mul]

/-- Equivalence between `hermitianQuadForm M x` and `(star x ⬝ᵥ (M *ᵥ x)).re`. -/
theorem hermitianQuadForm_eq_re_dotProduct_mulVec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (x : ι → ℂ) : hermitianQuadForm M x = (star x ⬝ᵥ (M *ᵥ x)).re := by
  rw [hermitianQuadForm_def]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]

/-- For Hermitian `M`, the complex quadratic form `xᴴ M x` equals its real part coerced to `ℂ`. -/
theorem complex_sum_eq_hermitianQuadForm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (x : ι → ℂ) :
    (∑ i, ∑ j, star (x i) * M i j * x j : ℂ) = (hermitianQuadForm M x : ℂ) := by
  rw [hermitianQuadForm_def]
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    have hconj : star (∑ i, ∑ j, star (x i) * M i j * x j) =
        ∑ i, ∑ j, star (x i) * M i j * x j := by
      simp only [star_sum, star_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hMji : star (M j i) = M i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM i) j
      rw [star_star, hMji]
      ring
    have him := congrArg Complex.im hconj
    rw [RCLike.star_def, Complex.conj_im] at him
    have him0 : (∑ i, ∑ j, starRingEnd ℂ (x i) * M i j * x j).im = 0 :=
      eq_zero_of_neg_eq him
    simpa only [RCLike.star_def] using him0

/-- Rank-one quadratic form identity: `hermitianQuadForm (vecMulVec a (star a)) x = ‖star a ⬝ᵥ x‖²`.
-/
theorem hermitianQuadForm_vecMulVec_self_star {ι : Type*} [Fintype ι] (a x : ι → ℂ) :
    hermitianQuadForm (Matrix.vecMulVec a (star a)) x = ‖star a ⬝ᵥ x‖ ^ 2 := by
  rw [hermitianQuadForm_def]
  have h : ∑ i, ∑ j, star (x i) * Matrix.vecMulVec a (star a) i j * x j =
      (star a ⬝ᵥ x) * star (star a ⬝ᵥ x) := by
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, dotProduct, star_sum, star_mul, star_star,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Nonnegativity of `hermitianQuadForm M x` for positive semidefinite `M`. -/
theorem hermitianQuadForm_nonneg_of_posSemidef {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.PosSemidef) (x : ι → ℂ) : 0 ≤ hermitianQuadForm M x := by
  rw [hermitianQuadForm_eq_re_dotProduct_mulVec]
  exact (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg x)).1

/-- Strict positivity of `hermitianQuadForm M x` for positive definite `M` and `x ≠ 0`. -/
theorem hermitianQuadForm_pos_of_posDef {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.PosDef) {x : ι → ℂ} (hx : x ≠ 0) : 0 < hermitianQuadForm M x := by
  rw [hermitianQuadForm_eq_re_dotProduct_mulVec]
  exact (Complex.pos_iff.mp (hM.dotProduct_mulVec_pos hx)).1

/-- Squared Euclidean norm `∑ i, ‖x i‖ ^ 2` on `ι → ℂ`. -/
noncomputable def normSqVec {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℝ :=
  ∑ i, ‖x i‖ ^ 2

/-- Definitional unfolding of `normSqVec`. -/
theorem normSqVec_def {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    normSqVec x = ∑ i, ‖x i‖ ^ 2 := by rfl

/-- `normSqVec` of the zero vector is zero. -/
@[simp] theorem normSqVec_zero {ι : Type*} [Fintype ι] :
    normSqVec (0 : ι → ℂ) = 0 := by
  simp [normSqVec_def]

/-- Nonnegativity of `normSqVec`. -/
theorem normSqVec_nonneg {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    0 ≤ normSqVec x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The quadratic form of the identity matrix equals `normSqVec`. -/
@[simp] theorem hermitianQuadForm_one {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℂ) :
    hermitianQuadForm (1 : Matrix ι ι ℂ) x = normSqVec x := by
  rw [hermitianQuadForm_def, normSqVec_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq, mul_one, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Positivity of `normSqVec x` whenever `x ≠ 0`. -/
theorem normSqVec_pos_of_ne_zero {ι : Type*} [Fintype ι] {x : ι → ℂ} (hx : x ≠ 0) :
    0 < normSqVec x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩

/-- `normSqVec x = 0` if and only if `x = 0`. -/
@[simp] theorem normSqVec_eq_zero_iff {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    normSqVec x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun hx ↦ by subst hx; exact normSqVec_zero⟩
  by_contra hx
  exact (normSqVec_pos_of_ne_zero hx).ne' h

/-- Scaling of `normSqVec` under complex scalar multiplication. -/
theorem normSqVec_smul {ι : Type*} [Fintype ι] (c : ℂ) (x : ι → ℂ) :
    normSqVec (c • x) = Complex.normSq c * normSqVec x := by
  classical
  rw [← hermitianQuadForm_one, hermitianQuadForm_smul, hermitianQuadForm_one]

/-! ### 2. Wirtinger Real-Linear Riesz Pairing and Fréchet Derivatives -/

/-- Real-linear Wirtinger pairing `h ↦ 2 * Re (∑ i, star (h i) * v i)` on `ι → ℂ`. -/
noncomputable def wirtingerFDeriv {ι : Type*} [Fintype ι] (v : ι → ℂ) : (ι → ℂ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ 2 * (∑ i, star (h i) * v i).re
      map_add' := fun h₁ h₂ ↦ by
        simp only [Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib, Complex.add_re]
        ring
      map_smul' := fun r h ↦ by
        have hsum : ∑ i, star ((r • h) i) * v i = (r : ℂ) * ∑ i, star (h i) * v i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Pi.smul_apply, Complex.real_smul, star_mul, RCLike.star_def,
            Complex.conj_ofReal]
          ring
        simp only [RingHom.id_apply, smul_eq_mul, hsum, Complex.re_ofReal_mul]
        ring }
    (2 * ∑ i, ‖v i‖)
    fun h ↦ by
      change |2 * (∑ i, star (h i) * v i).re| ≤ _
      have h2 : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
      rw [abs_mul, h2, mul_assoc]
      gcongr
      calc |(∑ i, star (h i) * v i).re|
          ≤ ‖∑ i, star (h i) * v i‖ := Complex.abs_re_le_norm _
        _ ≤ ∑ i, ‖star (h i) * v i‖ := norm_sum_le _ _
        _ = ∑ i, ‖h i‖ * ‖v i‖ := Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, norm_star]
        _ ≤ ∑ i, ‖h‖ * ‖v i‖ :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (norm_le_pi_norm h i)
              (norm_nonneg _)
        _ = (∑ i, ‖v i‖) * ‖h‖ := by rw [← Finset.mul_sum, mul_comm]

/-- Evaluation of `wirtingerFDeriv v` on `h`. -/
@[simp] theorem wirtingerFDeriv_apply {ι : Type*} [Fintype ι] (v h : ι → ℂ) :
    wirtingerFDeriv v h = 2 * (∑ i, star (h i) * v i).re := by rfl

/-- `wirtingerFDeriv 0 = 0`. -/
@[simp] theorem wirtingerFDeriv_zero {ι : Type*} [Fintype ι] :
    wirtingerFDeriv (0 : ι → ℂ) = 0 := by
  ext h
  simp

/-- Additivity of `wirtingerFDeriv` in the gradient vector. -/
@[simp] theorem wirtingerFDeriv_add {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    wirtingerFDeriv (u + v) = wirtingerFDeriv u + wirtingerFDeriv v := by
  ext h
  simp only [wirtingerFDeriv_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.add_re,
    FunLike.coe_add]

/-- Subtractivity of `wirtingerFDeriv` in the gradient vector. -/
@[simp] theorem wirtingerFDeriv_sub {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    wirtingerFDeriv (u - v) = wirtingerFDeriv u - wirtingerFDeriv v := by
  ext h
  simp only [wirtingerFDeriv_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Complex.sub_re,
    FunLike.coe_sub]

/-- Real scalar homogeneity of `wirtingerFDeriv` in the gradient vector. -/
@[simp] theorem wirtingerFDeriv_smul {ι : Type*} [Fintype ι] (r : ℝ) (v : ι → ℂ) :
    wirtingerFDeriv (r • v) = r • wirtingerFDeriv v := by
  ext h
  simp only [wirtingerFDeriv_apply, Pi.smul_apply, Complex.real_smul,
    FunLike.coe_smul, smul_eq_mul]
  have hsum : ∑ i, star (h i) * ((r : ℂ) * v i) = (r : ℂ) * ∑ i, star (h i) * v i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, Complex.re_ofReal_mul]
  ring

/-- Finite-sum linearity of `wirtingerFDeriv` in the gradient vector. -/
@[simp] theorem wirtingerFDeriv_sum {ι κ : Type*} [Fintype ι] (s : Finset κ) (v : κ → ι → ℂ) :
    wirtingerFDeriv (∑ k ∈ s, v k) = ∑ k ∈ s, wirtingerFDeriv (v k) := by
  ext h
  simp only [wirtingerFDeriv_apply, sum_apply, Finset.sum_apply, Finset.mul_sum, Complex.re_sum]
  exact Finset.sum_comm

/-- Riesz faithfulness: `wirtingerFDeriv v = 0 ↔ v = 0`. -/
@[simp] theorem wirtingerFDeriv_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    wirtingerFDeriv v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun hv ↦ by subst hv; exact wirtingerFDeriv_zero⟩
  have hv := DFunLike.congr_fun h v
  simp only [wirtingerFDeriv_apply, FunLike.coe_zero, Pi.zero_apply,
    Complex.re_sum] at hv
  have hsum : ∑ i, ‖v i‖ ^ 2 = 0 := by
    have hterm : ∀ i : ι, (star (v i) * v i).re = ‖v i‖ ^ 2 := fun i ↦ by
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    simp_rw [hterm] at hv
    linarith
  have hi : ∀ i ∈ Finset.univ, ‖v i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum
  ext i
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hi i (Finset.mem_univ i)))

/-- Injectivity of `wirtingerFDeriv`: `wirtingerFDeriv u = wirtingerFDeriv v ↔ u = v`. -/
@[simp] theorem wirtingerFDeriv_inj {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    wirtingerFDeriv u = wirtingerFDeriv v ↔ u = v := by
  rw [← sub_eq_zero, ← wirtingerFDeriv_sub, wirtingerFDeriv_eq_zero_iff, sub_eq_zero]

/-- Radial evaluation: `wirtingerFDeriv (M *ᵥ x) x = 2 * hermitianQuadForm M x`. -/
theorem wirtingerFDeriv_mulVec_self {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (x : ι → ℂ) : wirtingerFDeriv (M *ᵥ x) x = 2 * hermitianQuadForm M x := by
  rw [wirtingerFDeriv_apply, hermitianQuadForm_eq_re_dotProduct_mulVec]
  rfl

/-- Fréchet derivative of `hermitianQuadForm M` at `x` for Hermitian `M`. -/
theorem hasFDerivAt_hermitianQuadForm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (x : ι → ℂ) :
    HasFDerivAt (hermitianQuadForm M) (wirtingerFDeriv (M *ᵥ x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : ∀ h : ι → ℂ, hermitianQuadForm M (x + h) - hermitianQuadForm M x -
      wirtingerFDeriv (M *ᵥ x) h = hermitianQuadForm M h := by
    intro h
    have hexp : ∑ i, ∑ j, star ((x + h) i) * M i j * (x + h) j =
        (∑ i, ∑ j, star (x i) * M i j * x j) +
        (∑ i, ∑ j, star (h i) * M i j * x j) +
        (∑ i, ∑ j, star (x i) * M i j * h j) +
        (∑ i, ∑ j, star (h i) * M i j * h j) := by
      simp only [Pi.add_apply, star_add, add_mul, mul_add, Finset.sum_add_distrib]
      ring
    have hcross : (∑ i, ∑ j, star (x i) * M i j * h j).re =
        (∑ i, ∑ j, star (h i) * M i j * x j).re := by
      have hconj : star (∑ i, ∑ j, star (x i) * M i j * h j) =
          ∑ i, ∑ j, star (h i) * M i j * x j := by
        simp only [star_sum, star_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hMji : star (M j i) = M i j := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM i) j
        rw [star_star, hMji]
        ring
      rw [← Complex.conj_re, ← RCLike.star_def, hconj]
    have hmv : (∑ i, ∑ j, star (h i) * M i j * x j).re =
        (∑ i, star (h i) * (M *ᵥ x) i).re := by
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hermitianQuadForm_def, hermitianQuadForm_def, hermitianQuadForm_def,
      wirtingerFDeriv_apply, hexp]
    simp only [Complex.add_re, hcross, hmv]
    ring
  simp_rw [hrem]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let C : ℝ := ∑ i : ι, ∑ j : ι, ‖M i j‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [Metric.eventually_nhds_iff]
  refine ⟨ε / (C + 1), div_pos hε (by positivity), fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hnorm : ‖hermitianQuadForm M h‖ ≤ C * ‖h‖ * ‖h‖ := by
    rw [Real.norm_eq_abs, hermitianQuadForm_def]
    calc |(∑ i, ∑ j, star (h i) * M i j * h j).re|
        ≤ ‖∑ i, ∑ j, star (h i) * M i j * h j‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ i, ‖∑ j, star (h i) * M i j * h j‖ := norm_sum_le _ _
      _ ≤ ∑ i, ∑ j, ‖star (h i) * M i j * h j‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
      _ = ∑ i, ∑ j, ‖h i‖ * ‖M i j‖ * ‖h j‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, norm_mul, norm_star]
      _ ≤ ∑ i, ∑ j, ‖h‖ * ‖M i j‖ * ‖h‖ := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul (mul_le_mul_of_nonneg_right (norm_le_pi_norm h i) (norm_nonneg _))
            (norm_le_pi_norm h j) (norm_nonneg _) (by positivity)
      _ = C * ‖h‖ * ‖h‖ := by
          simp only [C, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hlt : C * ‖h‖ ≤ ε := by
    calc C * ‖h‖ ≤ (C + 1) * (ε / (C + 1)) :=
          mul_le_mul (by linarith) hh.le (norm_nonneg _) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  calc ‖hermitianQuadForm M h‖ ≤ (C * ‖h‖) * ‖h‖ := by linarith
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hlt (norm_nonneg _)

/-- Pointwise evaluation of `fderiv ℝ (hermitianQuadForm M) x h` for Hermitian `M`. -/
theorem fderiv_hermitianQuadForm_apply {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (x h : ι → ℂ) :
    fderiv ℝ (hermitianQuadForm M) x h = 2 * (∑ i, star (h i) * (M *ᵥ x) i).re := by
  rw [(hasFDerivAt_hermitianQuadForm hM x).fderiv, wirtingerFDeriv_apply]

/-- Fréchet derivative of `normSqVec` at `x`: `wirtingerFDeriv x`. -/
theorem hasFDerivAt_normSqVec {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    HasFDerivAt normSqVec (wirtingerFDeriv x) x := by
  classical
  have hfn : (normSqVec : (ι → ℂ) → ℝ) = hermitianQuadForm (1 : Matrix ι ι ℂ) :=
    funext fun y ↦ (hermitianQuadForm_one y).symm
  rw [hfn]
  simpa using hasFDerivAt_hermitianQuadForm (Matrix.isHermitian_one (n := ι)) x

/-- Radial evaluation `fderiv ℝ normSqVec x x = 2 * normSqVec x`. -/
theorem fderiv_normSqVec_self {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    fderiv ℝ normSqVec x x = 2 * normSqVec x := by
  classical
  rw [(hasFDerivAt_normSqVec x).fderiv]
  have h1x : (1 : Matrix ι ι ℂ) *ᵥ x = x := Matrix.one_mulVec x
  conv_lhs => arg 1; rw [← h1x]
  rw [wirtingerFDeriv_mulVec_self, hermitianQuadForm_one]

/-! ### 3. Base-2 Logarithmic Rayleigh Quotients & Radial Sphere Normalization -/

/-- Base-2 logarithmic Rayleigh quotient
`Real.logb 2 (hermitianQuadForm M x / hermitianQuadForm N x)`. -/
noncomputable def logRayleighQuotient {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℂ)
    (x : ι → ℂ) : ℝ :=
  Real.logb 2 (hermitianQuadForm M x / hermitianQuadForm N x)

/-- Definitional unfolding of `logRayleighQuotient`. -/
theorem logRayleighQuotient_def {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℂ) (x : ι → ℂ) :
    logRayleighQuotient M N x =
      Real.logb 2 (hermitianQuadForm M x / hermitianQuadForm N x) := by rfl

/-- Scale invariance of `logRayleighQuotient` under nonzero complex scalar multiplication. -/
theorem logRayleighQuotient_smul {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℂ) (x : ι → ℂ)
    {c : ℂ} (hc : c ≠ 0) : logRayleighQuotient M N (c • x) = logRayleighQuotient M N x := by
  rw [logRayleighQuotient_def, logRayleighQuotient_def, hermitianQuadForm_smul,
    hermitianQuadForm_smul, mul_div_mul_left _ _ (Complex.normSq_pos.mpr hc).ne']

/-- Fréchet derivative of `logRayleighQuotient M N` at `x`. -/
theorem hasFDerivAt_logRayleighQuotient {ι : Type*} [Fintype ι] {M N : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (hN : N.IsHermitian) {x : ι → ℂ}
    (hxM : hermitianQuadForm M x ≠ 0) (hxN : hermitianQuadForm N x ≠ 0) :
    HasFDerivAt (logRayleighQuotient M N)
      (wirtingerFDeriv ((Real.log 2)⁻¹ •
        ((hermitianQuadForm M x)⁻¹ • (M *ᵥ x) - (hermitianQuadForm N x)⁻¹ • (N *ᵥ x)))) x := by
  have h1 := hasFDerivAt_hermitianQuadForm hM x
  have h2 := hasFDerivAt_hermitianQuadForm hN x
  have hinv : HasFDerivAt (fun y ↦ (hermitianQuadForm N y)⁻¹)
      ((-(hermitianQuadForm N x ^ 2)⁻¹) • wirtingerFDeriv (N *ᵥ x)) x :=
    (hasDerivAt_inv hxN).comp_hasFDerivAt x h2
  have hdiv : HasFDerivAt (fun y ↦ hermitianQuadForm M y / hermitianQuadForm N y)
      (hermitianQuadForm M x • ((-(hermitianQuadForm N x ^ 2)⁻¹) • wirtingerFDeriv (N *ᵥ x)) +
        (hermitianQuadForm N x)⁻¹ • wirtingerFDeriv (M *ᵥ x)) x := by
    convert h1.mul hinv using 1
    ext y
    exact div_eq_mul_inv _ _
  have hq : hermitianQuadForm M x / hermitianQuadForm N x ≠ 0 := div_ne_zero hxM hxN
  have hlog : HasFDerivAt (logRayleighQuotient M N)
      ((Real.log 2)⁻¹ • ((hermitianQuadForm M x / hermitianQuadForm N x)⁻¹ •
        (hermitianQuadForm M x • ((-(hermitianQuadForm N x ^ 2)⁻¹) • wirtingerFDeriv (N *ᵥ x)) +
          (hermitianQuadForm N x)⁻¹ • wirtingerFDeriv (M *ᵥ x)))) x := by
    convert ((Real.hasDerivAt_log hq).comp_hasFDerivAt x hdiv).const_smul (Real.log 2)⁻¹ using 1
    ext y
    simp [logRayleighQuotient_def, Real.logb, div_eq_mul_inv, mul_comm]
  refine hlog.congr_fderiv ?_
  ext h
  simp only [wirtingerFDeriv_smul, wirtingerFDeriv_sub, FunLike.coe_smul, FunLike.coe_add,
    FunLike.coe_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  field_simp [hxM, hxN]
  ring

/-- Pointwise evaluation of `fderiv ℝ (logRayleighQuotient M N) x h`. -/
theorem fderiv_logRayleighQuotient_apply {ι : Type*} [Fintype ι] {M N : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (hN : N.IsHermitian) {x : ι → ℂ}
    (hxM : hermitianQuadForm M x ≠ 0) (hxN : hermitianQuadForm N x ≠ 0) (h : ι → ℂ) :
    fderiv ℝ (logRayleighQuotient M N) x h =
      (2 / Real.log 2) * (∑ i, star (h i) *
        ((hermitianQuadForm M x)⁻¹ • (M *ᵥ x) - (hermitianQuadForm N x)⁻¹ • (N *ᵥ x)) i).re := by
  rw [(hasFDerivAt_logRayleighQuotient hM hN hxM hxN).fderiv, wirtingerFDeriv_smul,
    FunLike.coe_smul, Pi.smul_apply, wirtingerFDeriv_apply, smul_eq_mul]
  ring

/-- Stationarity of `logRayleighQuotient M N` at `x`:
`fderiv ℝ (logRayleighQuotient M N) x = 0 ↔ (xᴴ M x)⁻¹ • (M *ᵥ x) = (xᴴ N x)⁻¹ • (N *ᵥ x)`. -/
theorem fderiv_logRayleighQuotient_eq_zero_iff {ι : Type*} [Fintype ι] {M N : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (hN : N.IsHermitian) {x : ι → ℂ}
    (hxM : hermitianQuadForm M x ≠ 0) (hxN : hermitianQuadForm N x ≠ 0) :
    fderiv ℝ (logRayleighQuotient M N) x = 0 ↔
      (hermitianQuadForm M x)⁻¹ • (M *ᵥ x) = (hermitianQuadForm N x)⁻¹ • (N *ᵥ x) := by
  rw [(hasFDerivAt_logRayleighQuotient hM hN hxM hxN).fderiv, wirtingerFDeriv_eq_zero_iff,
    smul_eq_zero, inv_eq_zero, or_iff_right (Real.log_pos one_lt_two).ne', sub_eq_zero]

/-- Fréchet derivative of `y ↦ Real.logb 2 (hermitianQuadForm L y)` at `x`. -/
theorem hasFDerivAt_logb_hermitianQuadForm {ι : Type*} [Fintype ι] {L : Matrix ι ι ℂ}
    (hL : L.IsHermitian) {x : ι → ℂ} (hxL : hermitianQuadForm L x ≠ 0) :
    HasFDerivAt (fun y ↦ Real.logb 2 (hermitianQuadForm L y))
      (wirtingerFDeriv ((Real.log 2)⁻¹ • ((hermitianQuadForm L x)⁻¹ • (L *ᵥ x)))) x := by
  have h1 := hasFDerivAt_hermitianQuadForm hL x
  have hlog : HasFDerivAt (fun y ↦ Real.logb 2 (hermitianQuadForm L y))
      ((Real.log 2)⁻¹ • ((hermitianQuadForm L x)⁻¹ • wirtingerFDeriv (L *ᵥ x))) x := by
    convert ((Real.hasDerivAt_log hxL).comp_hasFDerivAt x h1).const_smul (Real.log 2)⁻¹ using 1
    ext y
    simp [Real.logb, div_eq_mul_inv, mul_comm]
  refine hlog.congr_fderiv ?_
  rw [wirtingerFDeriv_smul, wirtingerFDeriv_smul]

/-- Euler's radial derivative identity: if `F` is positively homogeneous of degree 0 and
differentiable at `x`, then `fderiv ℝ F x x = 0`. -/
theorem euler_radial_deriv_of_posHom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → ℝ} {x : E} (hHom : ∀ r : ℝ, 0 < r → F ((r : ℂ) • x) = F x)
    (hDiff : DifferentiableAt ℝ F x) : fderiv ℝ F x x = 0 := by
  have hray : HasDerivAt (fun r : ℝ ↦ (r : ℂ) • x) x (1 : ℝ) := by
    convert (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).smul_const x using 1
    · rfl
    · rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul]
  have hcomp : HasDerivAt (fun r : ℝ ↦ F ((r : ℂ) • x)) (fderiv ℝ F x x) 1 := by
    have hf : HasFDerivAt F (fderiv ℝ F x) ((1 : ℂ) • x) := by
      simpa only [one_smul] using hDiff.hasFDerivAt
    exact hf.comp_hasDerivAt (1 : ℝ) hray
  have hev : (fun r : ℝ ↦ F ((r : ℂ) • x)) =ᶠ[𝓝 (1 : ℝ)] (fun _ : ℝ ↦ F x) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with r hr
    exact hHom r hr
  exact (hcomp.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const 1 (F x))

/-- Radial unit-sphere normalization `rayNormalize x = (Real.sqrt (normSqVec x))⁻¹ • x`. -/
noncomputable def rayNormalize {ι : Type*} [Fintype ι] (x : ι → ℂ) : ι → ℂ :=
  ((Real.sqrt (normSqVec x))⁻¹ : ℂ) • x

/-- Definitional unfolding of `rayNormalize`. -/
theorem rayNormalize_def {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    rayNormalize x = ((Real.sqrt (normSqVec x))⁻¹ : ℂ) • x := by rfl

private lemma normSq_inv_sqrt {r : ℝ} (hr : 0 ≤ r) :
    Complex.normSq ((Real.sqrt r)⁻¹ : ℂ) = r⁻¹ := by
  rw [← Complex.ofReal_inv, Complex.normSq_ofReal, ← sq, inv_pow, Real.sq_sqrt hr]

/-- `rayNormalize x` lies on the unit sphere whenever `x ≠ 0`. -/
@[simp] theorem normSqVec_rayNormalize {ι : Type*} [Fintype ι] {x : ι → ℂ} (hx : x ≠ 0) :
    normSqVec (rayNormalize x) = 1 := by
  classical
  have hn : 0 < normSqVec x := normSqVec_pos_of_ne_zero hx
  rw [rayNormalize_def, normSqVec_smul, normSq_inv_sqrt hn.le, inv_mul_cancel₀ hn.ne']

/-- `rayNormalize x` is nonzero whenever `x ≠ 0`. -/
theorem rayNormalize_ne_zero {ι : Type*} [Fintype ι] {x : ι → ℂ} (hx : x ≠ 0) :
    rayNormalize x ≠ 0 := by
  intro h0
  have h1 := normSqVec_rayNormalize hx
  rw [h0, normSqVec_zero] at h1
  norm_num at h1

/-- `rayNormalize` fixes every unit vector (`normSqVec x = 1`). -/
@[simp] theorem rayNormalize_eq_self_of_normSqVec_eq_one {ι : Type*} [Fintype ι] {x : ι → ℂ}
    (hx1 : normSqVec x = 1) : rayNormalize x = x := by
  rw [rayNormalize_def, hx1, Real.sqrt_one, Complex.ofReal_one, inv_one, one_smul]

end Papers.arxiv_2309_06325
