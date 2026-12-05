module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadil Oufkir, "Sample-Optimal Quantum
   Process Tomography with Non-Adaptive Incoherent Measurements", arXiv:2301.12925,
   https://arxiv.org/abs/2301.12925, DOI: https://doi.org/10.1109/ISIT54713.2023.10206538.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12925.GaussianConcentration
public import Papers.arxiv_2301_12925.GUEEnsemble
public import Papers.arxiv_2301_12925.HaarCalculus
public import Papers.arxiv_2301_12925.Lieb

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2301_12925.ChoiProjection
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Clamped GUE Ensemble, Unitary Averaging, and Traceless Covariance

Defines the spectrally clamped GUE matrix `clampedGUE D z = cfc clampOne (gueMatrix D z)` and its
traceless projection `clampedGUE₀ D z`, proves Frobenius 1-Lipschitzness and unitary equivariance
of real functional calculus, Gaussian Poincaré trace variance bound, second-moment lower bound
`E[Tr(X²)] ≥ D/2 - 1/(4D)`, and the exact traceless covariance bound
`E[(Tr(X₀ H).re)²] ≤ (2 / D) Tr(H²)`.
-/

public section

namespace Papers.arxiv_2301_12925

open Matrix Finset MeasureTheory Filter Topology Cslib.Quantum
open scoped BigOperators ENNReal Real Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

section MatrixHelpers

/-- For Hermitian `A`, `Re(Tr(A²)) = frobNorm A ^ 2`. -/
theorem isHermitian_trace_mul_self_eq_frobNorm_sq {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (A * A).trace.re = frobNorm A ^ 2 := by
  rw [frobNorm_sq, hA.eq]

/-- Operator norm of any unitary matrix is at most `1`. -/
theorem opNorm_unitary_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : ‖(U.1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul]
    exact ((Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U.1).mp U.2 v).le

/-- Every matrix entry has norm bounded by the L2 operator norm. -/
theorem norm_entry_le_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (i j : n) : ‖A i j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ n := EuclideanSpace.single j (1 : ℂ)
  have he : ‖e‖ = 1 := by simp [e]
  have h1 : ‖A i j‖ ≤ ‖(Matrix.toEuclideanLin A) e‖ := by
    have hcoord : ((Matrix.toEuclideanLin A) e).ofLp i = A i j := by
      change (A.mulVec e.ofLp) i = A i j
      simp [Matrix.mulVec, dotProduct, e]
    rw [← hcoord]
    exact PiLp.norm_apply_le _ i
  have h2 := Matrix.l2_opNorm_mulVec A e
  change ‖(Matrix.toEuclideanLin A) e‖ ≤ ‖A‖ * ‖e‖ at h2
  rw [he, mul_one] at h2
  exact h1.trans h2

/-- Real part of the trace of a continuous matrix-valued map is continuous. -/
theorem continuous_trace_re_of_continuous {X n : Type*} [TopologicalSpace X] [Fintype n]
    {F : X → Matrix n n ℂ} (hF : Continuous F) :
    Continuous (fun x ↦ (F x).trace.re) := by
  have hsum : ∀ s : Finset n, Continuous (fun x ↦ ∑ i ∈ s, (F x i i).re) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (Complex.continuous_re.comp ((continuous_apply a).comp
        ((continuous_apply a).comp hF))).add ih
  have heq : (fun x ↦ (F x).trace.re) = fun x ↦ ∑ i : n, (F x i i).re :=
    funext fun x ↦ by rw [Matrix.trace, Complex.re_sum]; rfl
  rw [heq]; exact hsum univ

/-- If `star z = z` in `ℂ`, then `z = (z.re : ℂ)`. -/
theorem complex_eq_ofReal_re_of_star_eq {z : ℂ} (hz : star z = z) : z = (z.re : ℂ) := by
  refine Complex.ext rfl ?_
  simp only [Complex.ofReal_im]
  have := congrArg Complex.im hz
  simp at this
  linarith

private theorem eq_zero_of_neg_eq_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x : E} (h : -x = x) : x = 0 := by
  have h2 : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    nth_rw 1 [← h]
    exact neg_add_cancel x
  have h3 := congrArg ((2 : ℝ)⁻¹ • ·) h2
  simpa [smul_smul] using h3

end MatrixHelpers

section ClampedGUE

private local instance instIsProbGaussPiClamp (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (gaussPi ι) :=
  isProbabilityMeasure_gaussPi ι

/-- Scalar clamping function `clampOne x = max (-1) (min 1 x)`. -/
def clampOne (x : ℝ) : ℝ := max (-1) (min 1 x)

theorem abs_clampOne_le_one (x : ℝ) : |clampOne x| ≤ 1 := by
  rw [abs_le, clampOne]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clampOne_neg (x : ℝ) : clampOne (-x) = -clampOne x := by
  simp only [clampOne]
  rcases le_total x (-1) with h1 | h1
  · rw [min_eq_left (by linarith), max_eq_right (by linarith),
      min_eq_right (by linarith), max_eq_left (by linarith)]
    norm_num
  · rcases le_total x 1 with h2 | h2
    · rw [min_eq_right (by linarith), max_eq_right (by linarith),
        min_eq_right h2, max_eq_right h1]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith),
        min_eq_left h2, max_eq_right (by norm_num)]

theorem abs_clampOne_sub_le (x y : ℝ) : |clampOne x - clampOne y| ≤ |x - y| := by
  simp only [clampOne]
  have h1 : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b ↦ by
    rw [abs_le]; simp only [min_def]
    split_ifs <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have h2 : ∀ a b : ℝ, |max (-1) a - max (-1) b| ≤ |a - b| := fun a b ↦ by
    rw [abs_le]; simp only [max_def]
    split_ifs <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  exact (h2 _ _).trans (h1 x y)

theorem clampOne_sq_ge (x : ℝ) : x ^ 2 - x ^ 4 / 4 ≤ clampOne x ^ 2 := by
  simp only [clampOne]
  rcases le_total x (-1) with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_left h1]
    nlinarith [sq_nonneg (x ^ 2 / 2 - 1)]
  · rcases le_total x 1 with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1]
      nlinarith [sq_nonneg (x ^ 2)]
    · rw [min_eq_left h2, max_eq_right (by norm_num)]
      nlinarith [sq_nonneg (x ^ 2 / 2 - 1)]

theorem clampOne_pow_four_le_sq (x : ℝ) : clampOne x ^ 4 ≤ clampOne x ^ 2 := by
  have h : clampOne x ^ 2 ≤ 1 := by
    nlinarith [abs_clampOne_le_one x, sq_abs (clampOne x), abs_nonneg (clampOne x)]
  nlinarith [sq_nonneg (clampOne x)]

/-- **Frobenius 1-Lipschitzness of functional calculus** for any 1-Lipschitz `f : ℝ → ℝ` on
Hermitian matrices: `‖f(A) - f(B)‖₂ ≤ ‖A - B‖₂`. -/
theorem frobNorm_cfc_sub_cfc_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {f : ℝ → ℝ} (hf : ∀ x y, |f x - f y| ≤ |x - y|) :
    frobNorm (cfc f A - cfc f B) ≤ frobNorm (A - B) := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let V : Matrix n n ℂ := hB.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2]
  have hUUh : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2]
  have hVhV : Vᴴ * V = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hB.eigenvectorUnitary.2]
  have hVVh : V * Vᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hB.eigenvectorUnitary.2]
  let W : Matrix n n ℂ := Uᴴ * V
  have hfrob_UV : ∀ M : Matrix n n ℂ, frobNorm (Uᴴ * M * V) = frobNorm M := fun M ↦ by
    have htr : ((Uᴴ * M * V)ᴴ * (Uᴴ * M * V)).trace = (Mᴴ * M).trace := by
      calc ((Uᴴ * M * V)ᴴ * (Uᴴ * M * V)).trace
          = (Vᴴ * Mᴴ * (U * Uᴴ) * M * V).trace := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
        _ = ((Vᴴ * (Mᴴ * M)) * V).trace := by
            rw [hUUh, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = ((V * Vᴴ) * (Mᴴ * M)).trace := by rw [Matrix.trace_mul_cycle]
        _ = (Mᴴ * M).trace := by rw [hVVh, Matrix.one_mul]
    have hsq : frobNorm (Uᴴ * M * V) ^ 2 = frobNorm M ^ 2 := by
      rw [frobNorm_sq, frobNorm_sq, htr]
    nlinarith [frobNorm_nonneg (Uᴴ * M * V), frobNorm_nonneg M]
  have hdiag_diff : ∀ g : ℝ → ℝ,
      Uᴴ * (cfc g A - cfc g B) * V =
        Matrix.diagonal (fun i ↦ (g (hA.eigenvalues i) : ℂ)) * W -
          W * Matrix.diagonal (fun j ↦ (g (hB.eigenvalues j) : ℂ)) := fun g ↦ by
    have h1 : cfc g A = U * Matrix.diagonal (fun i ↦ (g (hA.eigenvalues i) : ℂ)) * Uᴴ := by
      rw [hA.cfc_eq g, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
    have h2 : cfc g B = V * Matrix.diagonal (fun j ↦ (g (hB.eigenvalues j) : ℂ)) * Vᴴ := by
      rw [hB.cfc_eq g, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
    rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · calc Uᴴ * (U * Matrix.diagonal (fun i ↦ (g (hA.eigenvalues i) : ℂ)) * Uᴴ) * V
          = (Uᴴ * U) * Matrix.diagonal (fun i ↦ (g (hA.eigenvalues i) : ℂ)) * (Uᴴ * V) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i ↦ (g (hA.eigenvalues i) : ℂ)) * W := by
            rw [hUhU, Matrix.one_mul]
    · calc Uᴴ * (V * Matrix.diagonal (fun j ↦ (g (hB.eigenvalues j) : ℂ)) * Vᴴ) * V
          = (Uᴴ * V) * Matrix.diagonal (fun j ↦ (g (hB.eigenvalues j) : ℂ)) * (Vᴴ * V) := by
            simp only [Matrix.mul_assoc]
        _ = W * Matrix.diagonal (fun j ↦ (g (hB.eigenvalues j) : ℂ)) := by
            rw [hVhV, Matrix.mul_one]
  have hfrob_diag : ∀ g : ℝ → ℝ,
      frobNorm (cfc g A - cfc g B) ^ 2 =
        ∑ i : n, ∑ j : n, (g (hA.eigenvalues i) - g (hB.eigenvalues j)) ^ 2 *
          Complex.normSq (W i j) := fun g ↦ by
    rw [← hfrob_UV (cfc g A - cfc g B), hdiag_diff g, frobNorm_sq,
      re_trace_conjTranspose_mul_self]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have heq : (g (hA.eigenvalues i) : ℂ) * W i j - W i j * (g (hB.eigenvalues j) : ℂ) =
        (((g (hA.eigenvalues i) - g (hB.eigenvalues j) : ℝ) : ℂ)) * W i j := by
      push_cast; ring
    rw [heq, map_mul, Complex.normSq_ofReal, sq]
  have hid : frobNorm (A - B) ^ 2 =
      ∑ i : n, ∑ j : n, (hA.eigenvalues i - hB.eigenvalues j) ^ 2 *
        Complex.normSq (W i j) := by
    have h := hfrob_diag id
    rw [cfc_id_eq_self hA, cfc_id_eq_self hB] at h
    simpa only [id_eq] using h
  have hsq : frobNorm (cfc f A - cfc f B) ^ 2 ≤ frobNorm (A - B) ^ 2 := by
    rw [hfrob_diag f, hid]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
    have hle := hf (hA.eigenvalues i) (hB.eigenvalues j)
    have hsq' := pow_le_pow_left₀ (abs_nonneg _) hle 2
    simpa only [sq_abs] using hsq'
  nlinarith [frobNorm_nonneg (cfc f A - cfc f B), frobNorm_nonneg (A - B)]

/-- Unitary equivariance of real continuous functional calculus on Hermitian matrices. -/
theorem cfc_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (U : Matrix.unitaryGroup n ℂ) (f : ℝ → ℝ) :
    cfc f (U.1 * A * U.1ᴴ) = U.1 * cfc f A * U.1ᴴ := by
  let φ : Matrix n n ℂ ≃⋆ₐ[ℝ] Matrix n n ℂ := Unitary.conjStarAlgAut ℝ (Matrix n n ℂ) U
  have hcont : Continuous φ := by
    have heq : (φ : Matrix n n ℂ → Matrix n n ℂ) = fun M ↦ U.1 * M * U.1ᴴ := rfl
    rw [heq]
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hf : ContinuousOn f (spectrum ℝ A) := (Matrix.finite_real_spectrum (A := A)).continuousOn f
  have hmap := StarAlgHomClass.map_cfc φ f A hf hcont
  simpa [φ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hmap.symm

/-- The clamped GUE matrix `clampedGUE D z = clampOne(gueMatrix D z)`. -/
noncomputable def clampedGUE (D : ℕ) (z : Fin D × Fin D → ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  cfc clampOne (gueMatrix D z)

/-- The traceless clamped GUE matrix `X₀(z) = X(z) - (Tr(X(z)) / D) • 1`. -/
noncomputable def clampedGUE₀ (D : ℕ) (z : Fin D × Fin D → ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  clampedGUE D z - ((clampedGUE D z).trace * (D : ℂ)⁻¹) • (1 : Matrix (Fin D) (Fin D) ℂ)

theorem clampedGUE₀_eq (D : ℕ) (z : Fin D × Fin D → ℝ) :
    clampedGUE₀ D z =
      clampedGUE D z - ((clampedGUE D z).trace * (D : ℂ)⁻¹) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
  unfold clampedGUE₀; rfl

theorem clampedGUE_isHermitian (D : ℕ) (z : Fin D × Fin D → ℝ) :
    (clampedGUE D z).IsHermitian :=
  isHermitian_cfc (gueMatrix_isHermitian D z) clampOne

theorem clampedGUE_le_one (D : ℕ) (z : Fin D × Fin D → ℝ) :
    clampedGUE D z ≤ (1 : Matrix (Fin D) (Fin D) ℂ) := by
  have h1 : cfc (fun _ : ℝ ↦ (1 : ℝ)) (gueMatrix D z) = 1 := by
    rw [cfc_const_eq_smul_one (gueMatrix_isHermitian D z) 1]; simp
  rw [← h1]
  exact cfc_le_cfc_of_eigenvalues_le (gueMatrix_isHermitian D z) fun i ↦
    (abs_le.mp (abs_clampOne_le_one _)).2

theorem neg_one_le_clampedGUE (D : ℕ) (z : Fin D × Fin D → ℝ) :
    -(1 : Matrix (Fin D) (Fin D) ℂ) ≤ clampedGUE D z := by
  have h1 : cfc (fun _ : ℝ ↦ (-1 : ℝ)) (gueMatrix D z) = -1 := by
    rw [cfc_const_eq_smul_one (gueMatrix_isHermitian D z) (-1)]; simp
  rw [← h1]
  exact cfc_le_cfc_of_eigenvalues_le (gueMatrix_isHermitian D z) fun i ↦
    (abs_le.mp (abs_clampOne_le_one _)).1

/-- Operator norm of `clampedGUE D z` is at most `1`. -/
theorem clampedGUE_opNorm_le_one (D : ℕ) (z : Fin D × Fin D → ℝ) :
    ‖clampedGUE D z‖ ≤ 1 := by
  have hA := gueMatrix_isHermitian D z
  let U : Matrix.unitaryGroup (Fin D) ℂ := hA.eigenvectorUnitary
  let diagM : Matrix (Fin D) (Fin D) ℂ :=
    Matrix.diagonal (fun i ↦ (clampOne (hA.eigenvalues i) : ℂ))
  have heq : clampedGUE D z = U.1 * diagM * U.1ᴴ := by
    rw [clampedGUE, hA.cfc_eq clampOne, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
  have hU : ‖(U.1 : Matrix (Fin D) (Fin D) ℂ)‖ ≤ 1 := opNorm_unitary_le_one U
  have hUh : ‖U.1ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hU
  have hdiag : ‖diagM‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      simpa [Complex.norm_real, Real.norm_eq_abs] using abs_clampOne_le_one (hA.eigenvalues i)
  rw [heq]
  calc ‖U.1 * diagM * U.1ᴴ‖
      ≤ ‖U.1 * diagM‖ * ‖U.1ᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖U.1‖ * ‖diagM‖) * ‖U.1ᴴ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul hU hdiag (norm_nonneg _) zero_le_one) hUh
        (norm_nonneg _) (by norm_num)
    _ = 1 := by ring

/-- Operator norm of traceless `clampedGUE₀ D z` is at most `2`. -/
theorem clampedGUE₀_opNorm_le_two {D : ℕ} (hD : 0 < D) (z : Fin D × Fin D → ℝ) :
    ‖clampedGUE₀ D z‖ ≤ 2 := by
  have htr : ‖(clampedGUE D z).trace‖ ≤ D := by
    calc ‖(clampedGUE D z).trace‖
        ≤ ∑ i : Fin D, ‖clampedGUE D z i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin D, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
          (norm_entry_le_opNorm _ i i).trans (clampedGUE_opNorm_le_one D z)
      _ = D := by simp
  have hsmul : ‖((clampedGUE D z).trace * (D : ℂ)⁻¹) • (1 : Matrix (Fin D) (Fin D) ℂ)‖ ≤ 1 := by
    rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast]
    have hdiv : ‖(clampedGUE D z).trace‖ * (D : ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (Nat.cast_pos.mpr hD)]; exact htr
    exact (mul_le_mul hdiv opNorm_one_le (norm_nonneg _) zero_le_one).trans (by norm_num)
  rw [clampedGUE₀]
  exact (norm_sub_le _ _).trans (by linarith [clampedGUE_opNorm_le_one D z])

theorem clampedGUE_neg (D : ℕ) (z : Fin D × Fin D → ℝ) :
    clampedGUE D (-z) = -clampedGUE D z := by
  have hA := gueMatrix_isHermitian D z
  rw [clampedGUE, gueMatrix_neg]
  have hneg : -gueMatrix D z = cfc (fun x : ℝ ↦ -x) (gueMatrix D z) := by
    have := cfc_smul_eq_cfc hA (-1) id
    rw [cfc_id_eq_self hA] at this
    simpa [neg_one_smul] using this
  rw [hneg, cfc_comp_eq_cfc hA clampOne (fun x ↦ -x)]
  have hfun : (fun x : ℝ ↦ clampOne (-x)) = fun x : ℝ ↦ (-1 : ℝ) * clampOne x :=
    funext fun x ↦ by rw [clampOne_neg]; ring
  rw [hfun, ← cfc_smul_eq_cfc hA (-1) clampOne]
  simp [clampedGUE]

theorem clampedGUE_conj {D : ℕ} (hD : 0 < D) (U : Matrix.unitaryGroup (Fin D) ℂ)
    (z : Fin D × Fin D → ℝ) :
    clampedGUE D (gueConjMap D U z) = U.1 * clampedGUE D z * U.1ᴴ := by
  rw [clampedGUE, gueMatrix_gueConjMap hD U z, cfc_conj_unitary (gueMatrix_isHermitian D z) U]
  rfl

theorem clampedGUE₀_isHermitian (D : ℕ) (z : Fin D × Fin D → ℝ) :
    (clampedGUE₀ D z).IsHermitian := by
  have hH := clampedGUE_isHermitian D z
  have htr : star (clampedGUE D z).trace = (clampedGUE D z).trace := by
    rw [← Matrix.trace_conjTranspose, hH.eq]
  rw [clampedGUE₀, Matrix.IsHermitian, Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, star_mul', htr]
  simp

theorem clampedGUE₀_trace {D : ℕ} (hD : 0 < D) (z : Fin D × Fin D → ℝ) :
    (clampedGUE₀ D z).trace = 0 := by
  rw [clampedGUE₀, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hD.ne'), mul_one, sub_self]

theorem clampedGUE₀_conj {D : ℕ} (hD : 0 < D) (U : Matrix.unitaryGroup (Fin D) ℂ)
    (z : Fin D × Fin D → ℝ) :
    clampedGUE₀ D (gueConjMap D U z) = U.1 * clampedGUE₀ D z * U.1ᴴ := by
  have hUUh : U.1 * U.1ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp U.2]
  have hUhU : U.1ᴴ * U.1 = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp U.2]
  have htr : (U.1 * clampedGUE D z * U.1ᴴ).trace = (clampedGUE D z).trace := by
    rw [Matrix.trace_mul_cycle, hUhU, Matrix.one_mul]
  rw [clampedGUE₀, clampedGUE_conj hD U z, htr, clampedGUE₀, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUh]

theorem clampedGUE₀_neg (D : ℕ) (z : Fin D × Fin D → ℝ) :
    clampedGUE₀ D (-z) = -clampedGUE₀ D z := by
  simp only [clampedGUE₀, clampedGUE_neg, Matrix.trace_neg, neg_mul, neg_smul, sub_neg_eq_add]
  abel

/-- `z ↦ clampedGUE D z` is `(√D)⁻¹`-Lipschitz in Frobenius norm. -/
theorem frobNorm_clampedGUE_sub_le {D : ℕ} (hD : 0 < D) (z w : Fin D × Fin D → ℝ) :
    frobNorm (clampedGUE D z - clampedGUE D w) ≤ (Real.sqrt D)⁻¹ * eucNorm (z - w) := by
  calc frobNorm (clampedGUE D z - clampedGUE D w)
      ≤ frobNorm (gueMatrix D z - gueMatrix D w) :=
        frobNorm_cfc_sub_cfc_le (gueMatrix_isHermitian D z) (gueMatrix_isHermitian D w)
          abs_clampOne_sub_le
    _ = frobNorm (gueMatrix D (z - w)) := by rw [gueMatrix_sub]
    _ = (Real.sqrt D)⁻¹ * eucNorm (z - w) := frobNorm_gueMatrix hD (z - w)

/-- Continuity of `z ↦ clampedGUE D z`. -/
theorem continuous_clampedGUE {D : ℕ} (hD : 0 < D) : Continuous (clampedGUE D) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  rw [Metric.continuous_iff]
  intro z ε hε
  let M : ℝ := Real.sqrt (Fintype.card (Fin D × Fin D) : ℝ) * (Real.sqrt D)⁻¹
  have hM_nn : 0 ≤ M := by positivity
  refine ⟨ε / (M + 1), by positivity, fun w hw ↦ ?_⟩
  rw [dist_eq_norm] at hw ⊢
  have hent : ‖clampedGUE D w i j - clampedGUE D z i j‖ ≤
      frobNorm (clampedGUE D w - clampedGUE D z) := by
    have hsq : ‖clampedGUE D w i j - clampedGUE D z i j‖ ^ 2 ≤
        frobNorm (clampedGUE D w - clampedGUE D z) ^ 2 := by
      rw [frobNorm_sq, re_trace_conjTranspose_mul_self, ← Complex.normSq_eq_norm_sq]
      exact (Finset.single_le_sum
        (f := fun c ↦ Complex.normSq ((clampedGUE D w - clampedGUE D z) i c))
        (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum
          (f := fun r ↦ ∑ c, Complex.normSq ((clampedGUE D w - clampedGUE D z) r c))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ i))
    nlinarith [norm_nonneg (clampedGUE D w i j - clampedGUE D z i j),
      frobNorm_nonneg (clampedGUE D w - clampedGUE D z)]
  have hlip := (frobNorm_clampedGUE_sub_le hD w z).trans
    (mul_le_mul_of_nonneg_left (eucNorm_le_sqrt_card_mul_norm (w - z))
      (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  have hM_eq : (Real.sqrt D)⁻¹ * (Real.sqrt (Fintype.card (Fin D × Fin D) : ℝ) * ‖w - z‖) =
      M * ‖w - z‖ := by dsimp only [M]; ring
  calc ‖clampedGUE D w i j - clampedGUE D z i j‖
      ≤ M * ‖w - z‖ := by linarith
    _ ≤ (M + 1) * ‖w - z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hw (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

theorem continuous_clampedGUE₀ {D : ℕ} (hD : 0 < D) : Continuous (clampedGUE₀ D) := by
  have htr : Continuous (fun z : Fin D × Fin D → ℝ ↦ (clampedGUE D z).trace) := by
    have hsum : ∀ s : Finset (Fin D),
        Continuous (fun z : Fin D × Fin D → ℝ ↦ ∑ i ∈ s, clampedGUE D z i i) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((continuous_apply a).comp
          ((continuous_apply a).comp (continuous_clampedGUE hD))).add ih
    exact hsum univ
  exact (continuous_clampedGUE hD).sub ((htr.mul continuous_const).smul continuous_const)

theorem trace_clampedGUE_sq_le {D : ℕ} (z : Fin D × Fin D → ℝ) :
    (clampedGUE D z * clampedGUE D z).trace.re ≤ D := by
  rw [isHermitian_trace_mul_self_eq_frobNorm_sq (clampedGUE_isHermitian D z)]
  have hle := frobNorm_le_sqrt_card_mul_opNorm (clampedGUE D z)
  rw [Fintype.card_fin] at hle
  have h2 : frobNorm (clampedGUE D z) ≤ Real.sqrt D := by
    nlinarith [clampedGUE_opNorm_le_one D z, Real.sqrt_nonneg (D : ℝ)]
  have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) h2 2
  rwa [Real.sq_sqrt (Nat.cast_nonneg D)] at hsq

theorem trace_clampedGUE₀_sq_le {D : ℕ} (hD : 0 < D) (z : Fin D × Fin D → ℝ) :
    (clampedGUE₀ D z * clampedGUE₀ D z).trace.re ≤
      (clampedGUE D z * clampedGUE D z).trace.re := by
  have htr_re : (clampedGUE D z).trace = ((clampedGUE D z).trace.re : ℂ) :=
    complex_eq_ofReal_re_of_star_eq (by
      rw [← Matrix.trace_conjTranspose, (clampedGUE_isHermitian D z).eq])
  have hexp : (clampedGUE₀ D z * clampedGUE₀ D z).trace.re =
      (clampedGUE D z * clampedGUE D z).trace.re - ((clampedGUE D z).trace.re) ^ 2 / D := by
    rw [clampedGUE₀, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
      smul_smul]
    simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul]
    rw [htr_re]
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im]
    have hinv : ((D : ℂ)⁻¹).re = (D : ℝ)⁻¹ ∧ ((D : ℂ)⁻¹).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]; simp
    rw [hinv.1, hinv.2]; field_simp [Nat.cast_ne_zero.mpr hD.ne']; ring
  rw [hexp]; linarith [div_nonneg (sq_nonneg (clampedGUE D z).trace.re) (Nat.cast_nonneg D)]

theorem integrable_trace_clampedGUE_sq {D : ℕ} (hD : 0 < D) :
    Integrable (fun z ↦ (clampedGUE D z * clampedGUE D z).trace.re)
      (gaussPi (Fin D × Fin D)) := by
  refine (integrable_const (D : ℝ)).mono'
    (continuous_trace_re_of_continuous
      ((continuous_clampedGUE hD).mul (continuous_clampedGUE hD))).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  have hnn : 0 ≤ (clampedGUE D z * clampedGUE D z).trace.re := by
    rw [isHermitian_trace_mul_self_eq_frobNorm_sq (clampedGUE_isHermitian D z)]; exact sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact trace_clampedGUE_sq_le z

theorem integrable_trace_clampedGUE₀_sq {D : ℕ} (hD : 0 < D) :
    Integrable (fun z ↦ (clampedGUE₀ D z * clampedGUE₀ D z).trace.re)
      (gaussPi (Fin D × Fin D)) := by
  refine (integrable_const (D : ℝ)).mono'
    (continuous_trace_re_of_continuous
      ((continuous_clampedGUE₀ hD).mul (continuous_clampedGUE₀ hD))).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  have hnn : 0 ≤ (clampedGUE₀ D z * clampedGUE₀ D z).trace.re := by
    rw [isHermitian_trace_mul_self_eq_frobNorm_sq (clampedGUE₀_isHermitian D z)]; exact sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact (trace_clampedGUE₀_sq_le hD z).trans (trace_clampedGUE_sq_le z)

/-- `z ↦ (clampedGUE D z).trace.re` is `1`-Lipschitz in Euclidean norm. -/
theorem abs_trace_clampedGUE_sub_le {D : ℕ} (hD : 0 < D) (z w : Fin D × Fin D → ℝ) :
    |(clampedGUE D z).trace.re - (clampedGUE D w).trace.re| ≤ eucNorm (z - w) := by
  have htr : |(clampedGUE D z).trace.re - (clampedGUE D w).trace.re| ≤
      Real.sqrt D * frobNorm (clampedGUE D z - clampedGUE D w) := by
    rw [← Complex.sub_re, ← Matrix.trace_sub]
    calc |((clampedGUE D z - clampedGUE D w).trace).re|
        ≤ ‖(clampedGUE D z - clampedGUE D w).trace‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ i : Fin D, ‖(clampedGUE D z - clampedGUE D w) i i‖ := norm_sum_le _ _
      _ ≤ Real.sqrt D * Real.sqrt (∑ i : Fin D, ‖(clampedGUE D z - clampedGUE D w) i i‖ ^ 2) := by
          simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
            Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Fin D))
              (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖(clampedGUE D z - clampedGUE D w) i i‖)
      _ ≤ Real.sqrt D * frobNorm (clampedGUE D z - clampedGUE D w) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          rw [frobNorm_eq_sqrt_sum_normSq]
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [← Complex.normSq_eq_norm_sq]
          exact Finset.single_le_sum
            (f := fun j ↦ Complex.normSq ((clampedGUE D z - clampedGUE D w) i j))
            (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ i)
  calc |(clampedGUE D z).trace.re - (clampedGUE D w).trace.re|
      ≤ Real.sqrt D * ((Real.sqrt D)⁻¹ * eucNorm (z - w)) :=
        htr.trans (mul_le_mul_of_nonneg_left (frobNorm_clampedGUE_sub_le hD z w)
          (Real.sqrt_nonneg _))
    _ = eucNorm (z - w) := by
        rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD)).ne', one_mul]

/-- Oddness implies `E[clampedGUE D z] = 0`. -/
theorem integral_clampedGUE_eq_zero {D : ℕ} (hD : 0 < D) :
    (∫ z, clampedGUE D z ∂gaussPi (Fin D × Fin D)) = 0 := by
  have hmp := measurePreserving_neg_gaussPi (Fin D × Fin D)
  have h1 := integral_map (μ := gaussPi (Fin D × Fin D)) hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact (continuous_clampedGUE hD).aestronglyMeasurable)
  rw [hmp.map_eq] at h1
  simp_rw [clampedGUE_neg, integral_neg] at h1
  exact eq_zero_of_neg_eq_self h1.symm

/-- Oddness implies `E[clampedGUE D z ^ 3] = 0`. -/
theorem integral_clampedGUE_cube_eq_zero {D : ℕ} (hD : 0 < D) :
    (∫ z, clampedGUE D z ^ 3 ∂gaussPi (Fin D × Fin D)) = 0 := by
  have hmp := measurePreserving_neg_gaussPi (Fin D × Fin D)
  have hcont : Continuous (fun z ↦ clampedGUE D z ^ 3) := (continuous_clampedGUE hD).pow 3
  have h1 := integral_map (μ := gaussPi (Fin D × Fin D)) hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hcont.aestronglyMeasurable)
  rw [hmp.map_eq] at h1
  have hneg : ∀ z, clampedGUE D (-z) ^ 3 = -(clampedGUE D z ^ 3) := fun z ↦ by
    rw [clampedGUE_neg]; simp [pow_succ, pow_zero]
  simp_rw [hneg, integral_neg] at h1
  exact eq_zero_of_neg_eq_self h1.symm

/-- Oddness implies `E[clampedGUE₀ D z] = 0`. -/
theorem integral_clampedGUE₀_eq_zero {D : ℕ} (hD : 0 < D) :
    (∫ z, clampedGUE₀ D z ∂gaussPi (Fin D × Fin D)) = 0 := by
  have hmp := measurePreserving_neg_gaussPi (Fin D × Fin D)
  have h1 := integral_map (μ := gaussPi (Fin D × Fin D)) hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact (continuous_clampedGUE₀ hD).aestronglyMeasurable)
  rw [hmp.map_eq] at h1
  simp_rw [clampedGUE₀_neg, integral_neg] at h1
  exact eq_zero_of_neg_eq_self h1.symm

/-- Variance bound `E[(Tr(clampedGUE D z).re)²] ≤ π²` via Gaussian Poincaré inequality. -/
theorem integral_trace_clampedGUE_sq_le {D : ℕ} (hD : 0 < D) :
    (∫ z, ((clampedGUE D z).trace.re) ^ 2 ∂gaussPi (Fin D × Fin D)) ≤ Real.pi ^ 2 := by
  have hmp := measurePreserving_neg_gaussPi (Fin D × Fin D)
  have hlip : ∀ z w, |(clampedGUE D z).trace.re - (clampedGUE D w).trace.re| ≤
      1 * eucNorm (z - w) := fun z w ↦ by simpa using abs_trace_clampedGUE_sub_le hD z w
  have hmean : (∫ z, (clampedGUE D z).trace.re ∂gaussPi (Fin D × Fin D)) = 0 := by
    have hcont : Continuous (fun z ↦ (clampedGUE D z).trace.re) :=
      continuous_of_eucLipschitz zero_le_one hlip
    have h1 := integral_map (μ := gaussPi (Fin D × Fin D)) hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hcont.aestronglyMeasurable)
    rw [hmp.map_eq] at h1
    have hneg : ∀ z, (clampedGUE D (-z)).trace.re = -(clampedGUE D z).trace.re := fun z ↦ by
      rw [clampedGUE_neg, Matrix.trace_neg, Complex.neg_re]
    simp_rw [hneg, integral_neg] at h1
    linarith
  have hvar := gaussPi_lipschitz_var_le (fun z ↦ (clampedGUE D z).trace.re) zero_le_one hlip
  simpa only [hmean, sub_zero, one_pow, mul_one] using hvar

/-- Lower bound on the clamped second moment: `E[Tr(X²)] ≥ D / 2 - 1 / (4 D)`. -/
theorem integral_trace_clampedGUE_sq_ge {D : ℕ} (hD : 0 < D) :
    (D : ℝ) / 2 - (4 * (D : ℝ))⁻¹ ≤
      ∫ z, ((clampedGUE D z * clampedGUE D z).trace.re) ∂gaussPi (Fin D × Fin D) := by
  let μ := gaussPi (Fin D × Fin D)
  have hpt : ∀ z : Fin D × Fin D → ℝ,
      (gueMatrix D z * gueMatrix D z).trace.re - (gueMatrix D z ^ 4).trace.re / 4 ≤
        (clampedGUE D z * clampedGUE D z).trace.re := fun z ↦ by
    have hA := gueMatrix_isHermitian D z
    have hX2 : clampedGUE D z * clampedGUE D z =
        cfc (fun x : ℝ ↦ clampOne x ^ 2) (gueMatrix D z) := by
      rw [clampedGUE, cfc_mul_eq_cfc hA]
      congr 1; funext x; exact (sq _).symm
    have hG2 : gueMatrix D z * gueMatrix D z = cfc (fun x : ℝ ↦ x ^ 2) (gueMatrix D z) := by
      have := cfc_mul_eq_cfc hA id id
      rw [cfc_id_eq_self hA] at this
      rw [this]; congr 1; funext x; exact (sq _).symm
    have hG4 : gueMatrix D z ^ 4 = cfc (fun x : ℝ ↦ x ^ 4) (gueMatrix D z) := by
      have h4 : gueMatrix D z ^ 4 =
          (gueMatrix D z * gueMatrix D z) * (gueMatrix D z * gueMatrix D z) := by
        simp [pow_succ, pow_zero, Matrix.mul_assoc]
      rw [h4, hG2, cfc_mul_eq_cfc hA]
      congr 1; funext x; ring
    have hle : cfc (fun x : ℝ ↦ x ^ 2 - x ^ 4 / 4) (gueMatrix D z) ≤
        cfc (fun x : ℝ ↦ clampOne x ^ 2) (gueMatrix D z) :=
      cfc_le_cfc_of_eigenvalues_le hA fun i ↦ clampOne_sq_ge (hA.eigenvalues i)
    have hdiff : cfc (fun x : ℝ ↦ x ^ 2 - x ^ 4 / 4) (gueMatrix D z) =
        gueMatrix D z * gueMatrix D z - ((1 / 4 : ℝ) • (gueMatrix D z ^ 4)) := by
      rw [hG2, hG4, cfc_smul_eq_cfc hA, cfc_sub_eq_cfc hA]
      congr 1; funext x; ring
    rw [← hX2, hdiff] at hle
    have hpos : (clampedGUE D z * clampedGUE D z -
        (gueMatrix D z * gueMatrix D z - (1 / 4 : ℝ) • (gueMatrix D z ^ 4))).PosSemidef :=
      Matrix.le_iff.mp hle
    have htr := (Complex.nonneg_iff.mp hpos.trace_nonneg).1
    simp only [Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at htr
    linarith
  have hint_G2 : Integrable (fun z ↦ (gueMatrix D z * gueMatrix D z).trace.re) μ := by
    have hrew : (fun z ↦ (gueMatrix D z * gueMatrix D z).trace.re) =
        fun z ↦ (D : ℝ)⁻¹ * eucNorm z ^ 2 := funext fun z ↦ by
      rw [isHermitian_trace_mul_self_eq_frobNorm_sq (gueMatrix_isHermitian D z),
        frobNorm_gueMatrix_sq hD z]
    rw [hrew]; exact (integrable_eucNorm_pow_gaussPi (ι := Fin D × Fin D) 2).const_mul _
  have hint_G4 : Integrable (fun z ↦ (gueMatrix D z ^ 4).trace.re) μ := by
    refine ((integrable_eucNorm_pow_gaussPi (ι := Fin D × Fin D) 4).const_mul ((D : ℝ)⁻¹ ^ 2)).mono'
      (continuous_trace_re_of_continuous ((continuous_gueMatrix D).pow 4)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    have hA := gueMatrix_isHermitian D z
    have htr4 : (gueMatrix D z ^ 4).trace.re = ∑ i : Fin D, hA.eigenvalues i ^ 4 := by
      rw [hA.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [← Complex.ofReal_pow]
    have htr2 : (gueMatrix D z * gueMatrix D z).trace.re = ∑ i : Fin D, hA.eigenvalues i ^ 2 := by
      rw [← sq, hA.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [← Complex.ofReal_pow]
    have hnn : 0 ≤ (gueMatrix D z ^ 4).trace.re := by
      rw [htr4]; exact Finset.sum_nonneg fun i _ ↦ by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hle : ∑ i : Fin D, hA.eigenvalues i ^ 4 ≤ (∑ i : Fin D, hA.eigenvalues i ^ 2) ^ 2 := by
      have hterm : ∀ i : Fin D, hA.eigenvalues i ^ 4 ≤
          hA.eigenvalues i ^ 2 * ∑ j : Fin D, hA.eigenvalues j ^ 2 := fun i ↦ by
        have h1 : hA.eigenvalues i ^ 2 ≤ ∑ j : Fin D, hA.eigenvalues j ^ 2 :=
          Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        nlinarith [sq_nonneg (hA.eigenvalues i)]
      calc ∑ i : Fin D, hA.eigenvalues i ^ 4
          ≤ ∑ i : Fin D, hA.eigenvalues i ^ 2 * ∑ j : Fin D, hA.eigenvalues j ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i : Fin D, hA.eigenvalues i ^ 2) ^ 2 := by rw [← Finset.sum_mul, sq]
    have hsq2 : ∑ i : Fin D, hA.eigenvalues i ^ 2 = (D : ℝ)⁻¹ * eucNorm z ^ 2 := by
      rw [← htr2, isHermitian_trace_mul_self_eq_frobNorm_sq hA, frobNorm_gueMatrix_sq hD z]
    rw [htr4]
    rw [hsq2, mul_pow] at hle
    linarith [show (eucNorm z ^ 2) ^ 2 = eucNorm z ^ 4 by ring]
  have hint_sub : Integrable (fun z ↦ (gueMatrix D z * gueMatrix D z).trace.re -
      (gueMatrix D z ^ 4).trace.re / 4) μ := hint_G2.sub (hint_G4.div_const 4)
  have hint_mono := integral_mono hint_sub (integrable_trace_clampedGUE_sq hD) hpt
  rw [integral_sub hint_G2 (hint_G4.div_const 4), integral_div,
    integral_trace_gueMatrix_sq hD, integral_trace_gueMatrix_pow_four hD] at hint_mono
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have heq : (D : ℝ) - (2 * (D : ℝ) + (D : ℝ)⁻¹) / 4 = (D : ℝ) / 2 - (4 * (D : ℝ))⁻¹ := by
    field_simp [hDne]; ring
  linarith

end ClampedGUE

section UnitaryAveragingAndCovariance

private local instance instIsProbGaussPiCov (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (gaussPi ι) :=
  isProbabilityMeasure_gaussPi ι

/-- Unitary averaging identity for `clampedGUE`: for any bounded continuous function
`F : Matrix (Fin D) (Fin D) ℂ → E`, `E_z[F(X(z))] = E_z[E_{U ~ Haar}[F(U X(z) Uᴴ)]]`. -/
theorem integral_clampedGUE_eq_haar_avg {D : ℕ} (hD : 0 < D)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : Matrix (Fin D) (Fin D) ℂ → E) (hF_cont : Continuous F)
    {B : ℝ} (hB : ∀ (z : Fin D × Fin D → ℝ) (U : Matrix.unitaryGroup (Fin D) ℂ),
      ‖F (U.1 * clampedGUE D z * U.1ᴴ)‖ ≤ B) :
    (∫ z, F (clampedGUE D z) ∂gaussPi (Fin D × Fin D)) =
      ∫ z, (∫ U, F (U.1 * clampedGUE D z * U.1ᴴ) ∂unitaryHaar D) ∂gaussPi (Fin D × Fin D) := by
  let μ := gaussPi (Fin D × Fin D)
  let ν := unitaryHaar D
  have hcont_prod : Continuous (fun p : Matrix.unitaryGroup (Fin D) ℂ × (Fin D × Fin D → ℝ) ↦
      F (p.1.1 * clampedGUE D p.2 * p.1.1ᴴ)) := by
    have hU : Continuous (fun p : Matrix.unitaryGroup (Fin D) ℂ × (Fin D × Fin D → ℝ) ↦
        (p.1 : Matrix (Fin D) (Fin D) ℂ)) :=
      continuous_subtype_val.comp continuous_fst
    have hUh : Continuous (fun p : Matrix.unitaryGroup (Fin D) ℂ × (Fin D × Fin D → ℝ) ↦
        (p.1 : Matrix (Fin D) (Fin D) ℂ)ᴴ) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      exact continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hU))
    exact hF_cont.comp ((hU.mul ((continuous_clampedGUE hD).comp continuous_snd)).mul hUh)
  have hint_prod : Integrable (Function.uncurry fun (U : Matrix.unitaryGroup (Fin D) ℂ)
      (z : Fin D × Fin D → ℝ) ↦ F (U.1 * clampedGUE D z * U.1ᴴ)) (ν.prod μ) :=
    (integrable_const B).mono' hcont_prod.aestronglyMeasurable (ae_of_all _ fun ⟨U, z⟩ ↦ hB z U)
  have hconst_U : ∀ U : Matrix.unitaryGroup (Fin D) ℂ,
      (∫ z, F (U.1 * clampedGUE D z * U.1ᴴ) ∂μ) = ∫ z, F (clampedGUE D z) ∂μ := fun U ↦ by
    have hmp := measurePreserving_gueConjMap hD U
    have h1 := integral_map (μ := μ) hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact (hF_cont.comp (continuous_clampedGUE hD)).aestronglyMeasurable)
    rw [hmp.map_eq] at h1
    have h2 : (∫ z, F (U.1 * clampedGUE D z * U.1ᴴ) ∂μ) =
        ∫ z, (F ∘ clampedGUE D) (gueConjMap D U z) ∂μ :=
      integral_congr_ae (ae_of_all _ fun z ↦ by
        simp only [Function.comp_apply, clampedGUE_conj hD U z])
    exact h2.trans h1.symm
  have hswap := integral_integral_swap hint_prod
  rw [← hswap]
  simp_rw [hconst_U]
  rw [integral_const, probReal_univ, one_smul]

/-- Same unitary averaging identity for the traceless clamped GUE `clampedGUE₀`. -/
theorem integral_clampedGUE₀_eq_haar_avg {D : ℕ} (hD : 0 < D)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : Matrix (Fin D) (Fin D) ℂ → E) (hF_cont : Continuous F)
    {B : ℝ} (hB : ∀ (z : Fin D × Fin D → ℝ) (U : Matrix.unitaryGroup (Fin D) ℂ),
      ‖F (U.1 * clampedGUE₀ D z * U.1ᴴ)‖ ≤ B) :
    (∫ z, F (clampedGUE₀ D z) ∂gaussPi (Fin D × Fin D)) =
      ∫ z, (∫ U, F (U.1 * clampedGUE₀ D z * U.1ᴴ) ∂unitaryHaar D) ∂gaussPi (Fin D × Fin D) := by
  let μ := gaussPi (Fin D × Fin D)
  let ν := unitaryHaar D
  have hcont_prod : Continuous (fun p : Matrix.unitaryGroup (Fin D) ℂ × (Fin D × Fin D → ℝ) ↦
      F (p.1.1 * clampedGUE₀ D p.2 * p.1.1ᴴ)) := by
    have hU : Continuous (fun p : Matrix.unitaryGroup (Fin D) ℂ × (Fin D × Fin D → ℝ) ↦
        (p.1 : Matrix (Fin D) (Fin D) ℂ)) :=
      continuous_subtype_val.comp continuous_fst
    have hUh : Continuous (fun p : Matrix.unitaryGroup (Fin D) ℂ × (Fin D × Fin D → ℝ) ↦
        (p.1 : Matrix (Fin D) (Fin D) ℂ)ᴴ) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      exact continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hU))
    exact hF_cont.comp ((hU.mul ((continuous_clampedGUE₀ hD).comp continuous_snd)).mul hUh)
  have hint_prod : Integrable (Function.uncurry fun (U : Matrix.unitaryGroup (Fin D) ℂ)
      (z : Fin D × Fin D → ℝ) ↦ F (U.1 * clampedGUE₀ D z * U.1ᴴ)) (ν.prod μ) :=
    (integrable_const B).mono' hcont_prod.aestronglyMeasurable (ae_of_all _ fun ⟨U, z⟩ ↦ hB z U)
  have hconst_U : ∀ U : Matrix.unitaryGroup (Fin D) ℂ,
      (∫ z, F (U.1 * clampedGUE₀ D z * U.1ᴴ) ∂μ) = ∫ z, F (clampedGUE₀ D z) ∂μ := fun U ↦ by
    have hmp := measurePreserving_gueConjMap hD U
    have h1 := integral_map (μ := μ) hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact (hF_cont.comp (continuous_clampedGUE₀ hD)).aestronglyMeasurable)
    rw [hmp.map_eq] at h1
    have h2 : (∫ z, F (U.1 * clampedGUE₀ D z * U.1ᴴ) ∂μ) =
        ∫ z, (F ∘ clampedGUE₀ D) (gueConjMap D U z) ∂μ :=
      integral_congr_ae (ae_of_all _ fun z ↦ by
        simp only [Function.comp_apply, clampedGUE₀_conj hD U z])
    exact h2.trans h1.symm
  have hswap := integral_integral_swap hint_prod
  rw [← hswap]
  simp_rw [hconst_U]
  rw [integral_const, probReal_univ, one_smul]

/-- Haar expectation of `U A Uᴴ` for any matrix `A` is `(Tr A / D) • 1`. -/
private theorem haar_integral_conj_entry {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ)
    (a b : Fin D) :
    (∫ U : Matrix.unitaryGroup (Fin D) ℂ, (U.1 * A * U.1ᴴ) a b ∂unitaryHaar D) =
      if a = b then A.trace * (D : ℂ)⁻¹ else 0 := by
  have hexp : ∀ U : Matrix.unitaryGroup (Fin D) ℂ,
      (U.1 * A * U.1ᴴ) a b =
        ∑ r : Fin D, ∑ s : Fin D, A r s * (U.1 a r * star (U.1 b s)) := fun U ↦ by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  simp_rw [hexp]
  have hint : ∀ r s : Fin D, Integrable (fun U : Matrix.unitaryGroup (Fin D) ℂ ↦
      A r s * (U.1 a r * star (U.1 b s))) (unitaryHaar D) := fun r s ↦
    integrable_of_continuous_unitaryHaar <| continuous_const.mul <|
      (continuous_unitary_entry a r).mul (continuous_star.comp (continuous_unitary_entry b s))
  rw [integral_finsetSum univ fun r _ ↦ integrable_finsetSum univ fun s _ ↦ hint r s]
  have hrow : ∀ r : Fin D,
      (∫ U, ∑ s : Fin D, A r s * (U.1 a r * star (U.1 b s)) ∂unitaryHaar D) =
      if a = b then A r r * (D : ℂ)⁻¹ else 0 := fun r ↦ by
    rw [integral_finsetSum univ fun s _ ↦ hint r s]
    have hterm : ∀ s : Fin D,
        (∫ U, A r s * (U.1 a r * star (U.1 b s)) ∂unitaryHaar D) =
        A r s * (if a = b ∧ r = s then (D : ℂ)⁻¹ else 0) := fun s ↦ by
      rw [integral_const_mul, haar_entry_mul_conj a r b s]
    simp_rw [hterm]
    rw [Finset.sum_eq_single r (fun s _ hsr ↦ by simp [Ne.symm hsr]) (by simp)]
    by_cases hab : a = b <;> simp [hab]
  simp_rw [hrow]
  by_cases hab : a = b
  · simp [hab, ← Finset.sum_mul, Matrix.trace]
  · simp [hab]

/-- By unitary invariance, `E[X(z)²] = ((E[Tr(X²)] / D) : ℂ) • 1`. -/
theorem integral_clampedGUE_sq_entry {D : ℕ} (hD : 0 < D) (a b : Fin D) :
    (∫ z, (clampedGUE D z * clampedGUE D z) a b ∂gaussPi (Fin D × Fin D)) =
      if a = b then
        (((D : ℝ)⁻¹ * ∫ z, (clampedGUE D z * clampedGUE D z).trace.re
          ∂gaussPi (Fin D × Fin D) : ℝ) : ℂ)
      else 0 := by
  have hnorm_le : ∀ (z : Fin D × Fin D → ℝ) (U : Matrix.unitaryGroup (Fin D) ℂ),
      ‖(U.1 * clampedGUE D z * U.1ᴴ * (U.1 * clampedGUE D z * U.1ᴴ)) a b‖ ≤ 1 := fun z U ↦ by
    have hU := opNorm_unitary_le_one U
    have hUh : ‖U.1ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hU
    have hop : ‖U.1 * clampedGUE D z * U.1ᴴ‖ ≤ 1 :=
      (Matrix.l2_opNorm_mul _ _).trans <|
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans <|
          (mul_le_mul (mul_le_mul hU (clampedGUE_opNorm_le_one D z) (norm_nonneg _) zero_le_one)
            hUh (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have hsq : ‖(U.1 * clampedGUE D z * U.1ᴴ) * (U.1 * clampedGUE D z * U.1ᴴ)‖ ≤ 1 :=
      (Matrix.l2_opNorm_mul _ _).trans <|
        (mul_le_mul hop hop (norm_nonneg _) zero_le_one).trans (by norm_num)
    exact (norm_entry_le_opNorm _ a b).trans hsq
  have hcont_sq : Continuous (fun M : Matrix (Fin D) (Fin D) ℂ ↦ (M * M) a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp (continuous_id.mul continuous_id))
  have havg := integral_clampedGUE_eq_haar_avg hD
    (fun M : Matrix (Fin D) (Fin D) ℂ ↦ (M * M) a b) hcont_sq hnorm_le
  rw [havg]
  have hinner : ∀ z : Fin D × Fin D → ℝ,
      (∫ U, ((U.1 * clampedGUE D z * U.1ᴴ) * (U.1 * clampedGUE D z * U.1ᴴ)) a b ∂unitaryHaar D) =
      if a = b then (clampedGUE D z * clampedGUE D z).trace * (D : ℂ)⁻¹ else 0 := fun z ↦ by
    have hrew : ∀ U : Matrix.unitaryGroup (Fin D) ℂ,
        (U.1 * clampedGUE D z * U.1ᴴ) * (U.1 * clampedGUE D z * U.1ᴴ) =
        U.1 * (clampedGUE D z * clampedGUE D z) * U.1ᴴ := fun U ↦ by
      have hUhU : U.1ᴴ * U.1 = 1 := by
        rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp U.2]
      calc (U.1 * clampedGUE D z * U.1ᴴ) * (U.1 * clampedGUE D z * U.1ᴴ)
          = U.1 * clampedGUE D z * (U.1ᴴ * U.1) * clampedGUE D z * U.1ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U.1 * (clampedGUE D z * clampedGUE D z) * U.1ᴴ := by
            rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    simp_rw [hrew]
    exact haar_integral_conj_entry (clampedGUE D z * clampedGUE D z) a b
  simp_rw [hinner]
  by_cases hab : a = b
  · simp only [hab, ite_true]
    have hreal : ∀ z, (clampedGUE D z * clampedGUE D z).trace =
        (((clampedGUE D z * clampedGUE D z).trace.re : ℝ) : ℂ) := fun z ↦
      complex_eq_ofReal_re_of_star_eq (by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          (clampedGUE_isHermitian D z).eq])
    have hfun : (fun z ↦ (clampedGUE D z * clampedGUE D z).trace * (D : ℂ)⁻¹) =
        fun z ↦ (((clampedGUE D z * clampedGUE D z).trace.re : ℝ) : ℂ) * (D : ℂ)⁻¹ :=
      funext fun z ↦ congrArg (· * (D : ℂ)⁻¹) (hreal z)
    rw [hfun, integral_mul_const]
    have hcomp : (∫ z, (((clampedGUE D z * clampedGUE D z).trace.re : ℝ) : ℂ)
        ∂gaussPi (Fin D × Fin D)) =
        ((∫ z, (clampedGUE D z * clampedGUE D z).trace.re ∂gaussPi (Fin D × Fin D) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm (integrable_trace_clampedGUE_sq hD)
    rw [hcomp]
    push_cast; ring
  · simp [hab]

/-- Exact covariance of traceless `clampedGUE₀` entries via `haar_conj_sq_entry`:
`E[(X₀)_{ab} (X₀)_{ce}] = (E[Tr(X₀²)] / (D (D² - 1))) * (D δ_{ae} δ_{cb} - δ_{ab} δ_{ce})`. -/
theorem integral_clampedGUE₀_entry_mul {D : ℕ} (hD : 2 ≤ D) (a b c e : Fin D) :
    (∫ z, clampedGUE₀ D z a b * clampedGUE₀ D z c e ∂gaussPi (Fin D × Fin D)) =
      (((∫ z, (clampedGUE₀ D z * clampedGUE₀ D z).trace.re ∂gaussPi (Fin D × Fin D) : ℝ) : ℂ) /
        ((D : ℂ) * ((D : ℂ) ^ 2 - 1))) *
        ((D : ℂ) * (if a = e ∧ c = b then (1 : ℂ) else 0) -
          (if a = b ∧ c = e then (1 : ℂ) else 0)) := by
  have hDpos : 0 < D := by omega
  have hbound : ∀ (z : Fin D × Fin D → ℝ) (U : Matrix.unitaryGroup (Fin D) ℂ),
      ‖(U.1 * clampedGUE₀ D z * U.1ᴴ) a b * (U.1 * clampedGUE₀ D z * U.1ᴴ) c e‖ ≤ 4 := fun z U ↦ by
    have hU := opNorm_unitary_le_one U
    have hUh : ‖U.1ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hU
    have hconj : ‖U.1 * clampedGUE₀ D z * U.1ᴴ‖ ≤ 2 :=
      (Matrix.l2_opNorm_mul _ _).trans <|
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans <|
          (mul_le_mul (mul_le_mul hU (clampedGUE₀_opNorm_le_two hDpos z)
            (norm_nonneg _) zero_le_one) hUh (norm_nonneg _) (by norm_num)).trans (by norm_num)
    rw [norm_mul]
    have h1 := (norm_entry_le_opNorm _ a b).trans hconj
    have h2 := (norm_entry_le_opNorm _ c e).trans hconj
    nlinarith [norm_nonneg ((U.1 * clampedGUE₀ D z * U.1ᴴ) a b),
      norm_nonneg ((U.1 * clampedGUE₀ D z * U.1ᴴ) c e)]
  have hcont_F : Continuous (fun M : Matrix (Fin D) (Fin D) ℂ ↦ M a b * M c e) :=
    ((continuous_apply b).comp
      (continuous_apply a : Continuous fun M : Matrix (Fin D) (Fin D) ℂ ↦ M a)).mul
      ((continuous_apply e).comp
        (continuous_apply c : Continuous fun M : Matrix (Fin D) (Fin D) ℂ ↦ M c))
  have havg := integral_clampedGUE₀_eq_haar_avg hDpos
    (fun M : Matrix (Fin D) (Fin D) ℂ ↦ M a b * M c e) hcont_F hbound
  rw [havg]
  have hinner : ∀ z : Fin D × Fin D → ℝ,
      (∫ U, (U.1 * clampedGUE₀ D z * U.1ᴴ) a b *
          (U.1 * clampedGUE₀ D z * U.1ᴴ) c e ∂unitaryHaar D) =
      (((clampedGUE₀ D z * clampedGUE₀ D z).trace.re : ℝ) : ℂ) *
        (((D : ℂ) * (if a = e ∧ c = b then (1 : ℂ) else 0) -
          (if a = b ∧ c = e then (1 : ℂ) else 0)) / ((D : ℂ) * ((D : ℂ) ^ 2 - 1))) := fun z ↦ by
    rw [haar_conj_sq_entry hD (clampedGUE₀_isHermitian D z) a b c e, clampedGUE₀_trace hDpos z]
    have hreal : (clampedGUE₀ D z * clampedGUE₀ D z).trace =
        (((clampedGUE₀ D z * clampedGUE₀ D z).trace.re : ℝ) : ℂ) :=
      complex_eq_ofReal_re_of_star_eq (by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          (clampedGUE₀_isHermitian D z).eq])
    conv_lhs => rw [hreal]
    ring
  simp_rw [hinner]
  rw [integral_mul_const]
  have hcomp : (∫ z, (((clampedGUE₀ D z * clampedGUE₀ D z).trace.re : ℝ) : ℂ)
      ∂gaussPi (Fin D × Fin D)) =
      ((∫ z, (clampedGUE₀ D z * clampedGUE₀ D z).trace.re ∂gaussPi (Fin D × Fin D) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm (integrable_trace_clampedGUE₀_sq hDpos)
  rw [hcomp]; ring

/-- **Key covariance bound for traceless `clampedGUE₀`**: for any Hermitian `H` (`2 ≤ D`),
`E[(Tr(X₀ H).re)²] ≤ (2 / D) · Tr(H²)`. -/
theorem integral_sq_re_trace_clampedGUE₀_mul_le {D : ℕ} (hD : 2 ≤ D)
    {H : Matrix (Fin D) (Fin D) ℂ} (hH : H.IsHermitian) :
    (∫ z, ((clampedGUE₀ D z * H).trace.re) ^ 2 ∂gaussPi (Fin D × Fin D)) ≤
      (2 / (D : ℝ)) * (H * H).trace.re := by
  have hDpos : 0 < D := by omega
  let μ := gaussPi (Fin D × Fin D)
  have hreal : ∀ z, (clampedGUE₀ D z * H).trace = (((clampedGUE₀ D z * H).trace.re : ℝ) : ℂ) :=
    fun z ↦ complex_eq_ofReal_re_of_star_eq (by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq,
        (clampedGUE₀_isHermitian D z).eq, Matrix.trace_mul_comm])
  have hsq_eq : ∀ z, (((clampedGUE₀ D z * H).trace.re) ^ 2 : ℝ) =
      ((∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        (H b a * H e c) * (clampedGUE₀ D z a b * clampedGUE₀ D z c e))).re := fun z ↦ by
    have h1 : (((((clampedGUE₀ D z * H).trace.re) ^ 2 : ℝ) : ℂ)) =
        (clampedGUE₀ D z * H).trace * (clampedGUE₀ D z * H).trace := by
      rw [Complex.ofReal_pow, ← hreal z, sq]
    have h2 : (clampedGUE₀ D z * H).trace * (clampedGUE₀ D z * H).trace =
        ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
          (H b a * H e c) * (clampedGUE₀ D z a b * clampedGUE₀ D z c e) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
    rw [← Complex.ofReal_re (((clampedGUE₀ D z * H).trace.re) ^ 2), h1, h2]
  simp_rw [hsq_eq]
  have hint_t : ∀ a b c e : Fin D, Integrable (fun z ↦
      (H b a * H e c) * (clampedGUE₀ D z a b * clampedGUE₀ D z c e)) μ := fun a b c e ↦ by
    have hcont : Continuous (fun z ↦
        (H b a * H e c) * (clampedGUE₀ D z a b * clampedGUE₀ D z c e)) :=
      continuous_const.mul
        (((continuous_apply b).comp ((continuous_apply a).comp (continuous_clampedGUE₀ hDpos))).mul
          ((continuous_apply e).comp ((continuous_apply c).comp (continuous_clampedGUE₀ hDpos))))
    refine (integrable_const (‖H b a * H e c‖ * 4)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [norm_mul, norm_mul (clampedGUE₀ D z a b)]
    have h1 := (norm_entry_le_opNorm _ a b).trans (clampedGUE₀_opNorm_le_two hDpos z)
    have h2 := (norm_entry_le_opNorm _ c e).trans (clampedGUE₀_opNorm_le_two hDpos z)
    have hprod : ‖clampedGUE₀ D z a b‖ * ‖clampedGUE₀ D z c e‖ ≤ 4 := by
      nlinarith [norm_nonneg (clampedGUE₀ D z a b), norm_nonneg (clampedGUE₀ D z c e)]
    exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
  have hint_all : Integrable (fun z ↦ ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
      (H b a * H e c) * (clampedGUE₀ D z a b * clampedGUE₀ D z c e)) μ :=
    integrable_finsetSum univ fun a _ ↦ integrable_finsetSum univ fun b _ ↦
      integrable_finsetSum univ fun c _ ↦ integrable_finsetSum univ fun e _ ↦ hint_t a b c e
  have hre_int : (∫ z, (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
      (H b a * H e c) * (clampedGUE₀ D z a b * clampedGUE₀ D z c e)).re ∂μ) =
      (∫ z, ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        (H b a * H e c) * (clampedGUE₀ D z a b * clampedGUE₀ D z c e) ∂μ).re :=
    Complex.reCLM.integral_comp_comm hint_all
  change (∫ z, (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
      (H b a * H e c) * (clampedGUE₀ D z a b * clampedGUE₀ D z c e)).re ∂μ) ≤ _
  rw [hre_int]
  rw [integral_finsetSum univ fun a _ ↦ integrable_finsetSum univ fun b _ ↦
    integrable_finsetSum univ fun c _ ↦ integrable_finsetSum univ fun e _ ↦ hint_t a b c e]
  have hsum_eval : (∑ a : Fin D, ∫ z, ∑ b, ∑ c, ∑ e,
      (H b a * H e c) * (clampedGUE₀ D z a b * clampedGUE₀ D z c e) ∂μ) =
      (((∫ z, (clampedGUE₀ D z * clampedGUE₀ D z).trace.re ∂μ : ℝ) /
        ((D : ℝ) * ((D : ℝ) ^ 2 - 1))) : ℂ) *
        ((D : ℂ) * (H * H).trace - H.trace ^ 2) := by
    have ha : ∀ a : Fin D, (∫ z, ∑ b, ∑ c, ∑ e,
        (H b a * H e c) * (clampedGUE₀ D z a b * clampedGUE₀ D z c e) ∂μ) =
        (((∫ z, (clampedGUE₀ D z * clampedGUE₀ D z).trace.re ∂μ : ℝ) : ℂ) /
          ((D : ℂ) * ((D : ℂ) ^ 2 - 1))) *
        ∑ b, ∑ c, ∑ e, (H b a * H e c) *
          ((D : ℂ) * (if a = e ∧ c = b then (1 : ℂ) else 0) -
            (if a = b ∧ c = e then (1 : ℂ) else 0)) := fun a ↦ by
      rw [integral_finsetSum univ fun b _ ↦ integrable_finsetSum univ fun c _ ↦
        integrable_finsetSum univ fun e _ ↦ hint_t a b c e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_finsetSum univ fun c _ ↦ integrable_finsetSum univ fun e _ ↦ hint_t a b c e,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [integral_finsetSum univ fun e _ ↦ hint_t a b c e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [integral_const_mul, integral_clampedGUE₀_entry_mul hD a b c e]
      ring
    simp_rw [ha, ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    have hS1 : ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        H b a * H e c * ((D : ℂ) * (if a = e ∧ c = b then (1 : ℂ) else 0)) =
        (D : ℂ) * (H * H).trace := by
      have hinner : ∀ a b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
          H b a * H e c * ((D : ℂ) * (if a = e ∧ c = b then (1 : ℂ) else 0)) =
          (D : ℂ) * (H b a * H a b) := fun a b ↦ by
        rw [Finset.sum_eq_single b (fun c _ hcb ↦ Finset.sum_eq_zero fun e _ ↦ by simp [hcb])
          (by simp)]
        rw [Finset.sum_eq_single a (fun e _ hea ↦ by simp [Ne.symm hea]) (by simp)]
        simp; ring
      simp_rw [hinner, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have hS2 : ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        H b a * H e c * (if a = b ∧ c = e then (1 : ℂ) else 0) = H.trace ^ 2 := by
      have hinner : ∀ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
          H b a * H e c * (if a = b ∧ c = e then (1 : ℂ) else 0) =
          H a a * ∑ c : Fin D, H c c := fun a ↦ by
        rw [Finset.sum_eq_single a (fun b _ hba ↦ Finset.sum_eq_zero fun c _ ↦
          Finset.sum_eq_zero fun e _ ↦ by simp [Ne.symm hba]) (by simp)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_eq_single c (fun e _ hec ↦ by simp [Ne.symm hec]) (by simp)]
        simp
      simp_rw [hinner, ← Finset.sum_mul, sq, Matrix.trace, Matrix.diag_apply]
    rw [hS1, hS2]
    push_cast; ring
  rw [hsum_eval]
  have hH_tr_real : H.trace = ((H.trace.re : ℝ) : ℂ) :=
    complex_eq_ofReal_re_of_star_eq (by rw [← Matrix.trace_conjTranspose, hH.eq])
  have hH2_tr_real : (H * H).trace = (((H * H).trace.re : ℝ) : ℂ) :=
    complex_eq_ofReal_re_of_star_eq (by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq])
  conv_lhs => rw [hH_tr_real, hH2_tr_real]
  have hre_eval : ((((∫ z, (clampedGUE₀ D z * clampedGUE₀ D z).trace.re ∂μ : ℝ) : ℂ) /
      ((((D : ℝ) : ℂ)) * ((((D : ℝ) : ℂ)) ^ 2 - 1))) *
      ((D : ℂ) * ((H * H).trace.re : ℂ) - ((H.trace.re : ℂ)) ^ 2)).re =
      ((∫ z, (clampedGUE₀ D z * clampedGUE₀ D z).trace.re ∂μ) /
        ((D : ℝ) * ((D : ℝ) ^ 2 - 1))) *
        ((D : ℝ) * (H * H).trace.re - (H.trace.re) ^ 2) := by
    have heq : ((((∫ z, (clampedGUE₀ D z * clampedGUE₀ D z).trace.re ∂μ : ℝ) : ℂ) /
        ((((D : ℝ) : ℂ)) * ((((D : ℝ) : ℂ)) ^ 2 - 1))) *
        ((D : ℂ) * ((H * H).trace.re : ℂ) - ((H.trace.re : ℂ)) ^ 2)) =
        (((((∫ z, (clampedGUE₀ D z * clampedGUE₀ D z).trace.re ∂μ) /
          ((D : ℝ) * ((D : ℝ) ^ 2 - 1))) *
          ((D : ℝ) * (H * H).trace.re - (H.trace.re) ^ 2) : ℝ) : ℂ)) := by
      push_cast; rfl
    rw [heq, Complex.ofReal_re]
  rw [hre_eval]
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hden_pos : 0 < (D : ℝ) * ((D : ℝ) ^ 2 - 1) := by nlinarith
  have htrX0_nn : 0 ≤ ∫ z, (clampedGUE₀ D z * clampedGUE₀ D z).trace.re ∂μ :=
    integral_nonneg fun z ↦ by
      rw [isHermitian_trace_mul_self_eq_frobNorm_sq (clampedGUE₀_isHermitian D z)]
      exact sq_nonneg _
  have htrX0_le : (∫ z, (clampedGUE₀ D z * clampedGUE₀ D z).trace.re ∂μ) ≤ D := by
    calc (∫ z, (clampedGUE₀ D z * clampedGUE₀ D z).trace.re ∂μ)
        ≤ ∫ _z, (D : ℝ) ∂μ :=
          integral_mono (integrable_trace_clampedGUE₀_sq hDpos) (integrable_const _) fun z ↦
            (trace_clampedGUE₀_sq_le hDpos z).trans (trace_clampedGUE_sq_le z)
      _ = D := by rw [integral_const, probReal_univ, one_smul]
  have hH2_nn : 0 ≤ (H * H).trace.re := by
    rw [isHermitian_trace_mul_self_eq_frobNorm_sq hH]; exact sq_nonneg _
  have hcoef_le : (∫ z, (clampedGUE₀ D z * clampedGUE₀ D z).trace.re ∂μ) /
      ((D : ℝ) * ((D : ℝ) ^ 2 - 1)) * (D : ℝ) ≤ 2 / (D : ℝ) := by
    have h1 : (∫ z, (clampedGUE₀ D z * clampedGUE₀ D z).trace.re ∂μ) /
        ((D : ℝ) * ((D : ℝ) ^ 2 - 1)) * (D : ℝ) ≤
        (D : ℝ) / ((D : ℝ) * ((D : ℝ) ^ 2 - 1)) * (D : ℝ) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htrX0_le hden_pos.le) (by linarith)
    have h2 : (D : ℝ) / ((D : ℝ) * ((D : ℝ) ^ 2 - 1)) * (D : ℝ) ≤ 2 / (D : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hden_pos (by linarith)]
      nlinarith
    exact h1.trans h2
  calc ((∫ z, (clampedGUE₀ D z * clampedGUE₀ D z).trace.re ∂μ) /
        ((D : ℝ) * ((D : ℝ) ^ 2 - 1))) *
        ((D : ℝ) * (H * H).trace.re - (H.trace.re) ^ 2)
      ≤ ((∫ z, (clampedGUE₀ D z * clampedGUE₀ D z).trace.re ∂μ) /
          ((D : ℝ) * ((D : ℝ) ^ 2 - 1))) * ((D : ℝ) * (H * H).trace.re) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg H.trace.re])
          (div_nonneg htrX0_nn hden_pos.le)
    _ = ((∫ z, (clampedGUE₀ D z * clampedGUE₀ D z).trace.re ∂μ) /
          ((D : ℝ) * ((D : ℝ) ^ 2 - 1)) * (D : ℝ)) * (H * H).trace.re := by ring
    _ ≤ (2 / (D : ℝ)) * (H * H).trace.re := mul_le_mul_of_nonneg_right hcoef_le hH2_nn

end UnitaryAveragingAndCovariance

end Papers.arxiv_2301_12925
