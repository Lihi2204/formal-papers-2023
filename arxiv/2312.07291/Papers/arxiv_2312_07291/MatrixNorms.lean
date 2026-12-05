module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. D. Khoroshikh, V. G. Kurbatov, "An
   approximation of matrix exponential by a truncated Laguerre series", arXiv:2312.07291,
   https://arxiv.org/abs/2312.07291. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2312_07291.ScalarCoefficients
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Matrix Norms and Exponential Laguerre Series Definitions

Defines the Euclidean vector norm, Frobenius matrix norm, `ℓ²` operator norm, and `2`-norm
condition number, proves the Section 4 Frobenius/operator norm inequalities, and introduces the
matrix exponential kernel $H_A(t) = e^{tA}$, its generalized Laguerre coefficients
$S_{n,\tau,\alpha,A}$, its $N$-truncated Laguerre approximation $H_{N,\tau,\alpha,A}(t)$, and the
$L_2(0,\infty)$ Frobenius approximation error $\lVert H_A - H_{N,\tau,\alpha,A}\rVert_{L_2}$,
together with eigenvector preservation for $H_A(t)$.

## Main declarations

- `Papers.arxiv_2312_07291.euclideanNorm`, `Papers.arxiv_2312_07291.frobeniusNorm`,
  `Papers.arxiv_2312_07291.l2OpNorm`, `Papers.arxiv_2312_07291.condNumber2`: vector norm,
  Frobenius norm, `ℓ²` operator norm, and condition number.
- `Papers.arxiv_2312_07291.l2OpNorm_le_frobeniusNorm`,
  `Papers.arxiv_2312_07291.frobeniusNorm_mul_le_l2OpNorm_mul`,
  `Papers.arxiv_2312_07291.frobeniusNorm_mul_le_mul_l2OpNorm`,
  `Papers.arxiv_2312_07291.euclideanNorm_mulVec_le_frobeniusNorm`,
  `Papers.arxiv_2312_07291.frobeniusNorm_conj_le_condNumber2`: Section 4 norm bounds.
- `Papers.arxiv_2312_07291.IsStableMatrix`, `Papers.arxiv_2312_07291.leftHalfPlane`,
  `Papers.arxiv_2312_07291.matrixExpKernel`, `Papers.arxiv_2312_07291.matrixLaguerreCoeff`,
  `Papers.arxiv_2312_07291.matrixExpApprox`,
  `Papers.arxiv_2312_07291.matrixExpApproxErrorSq`,
  `Papers.arxiv_2312_07291.matrixExpApproxError`: matrix Laguerre expansion definitions.
- `Papers.arxiv_2312_07291.matrixExpKernel_mulVec_of_eigenvector`: eigenvector preservation for
  $H_A(t)$.

## Source correspondence

Corresponds to Section 2 (`\label{s:DS and IR}`, lines 169–210), Section 3 (lines 223–232), and
Section 4 norm inequalities (lines 387–398 and 508) of `LO.tex`
(`arXiv:2312.07291`).
-/

public section

open MeasureTheory Set Filter Topology TopologicalSpace Complex
open scoped Matrix

namespace Papers.arxiv_2312_07291

/-! ### Matrix norms and condition number -/

/-- Euclidean norm `‖v‖₂ = √(∑ i, ‖v i‖^2)` on `ι → ℂ`. -/
noncomputable def euclideanNorm {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  Real.sqrt (∑ i : ι, ‖v i‖ ^ 2)

/-- Definitional unfolding of `euclideanNorm`. -/
lemma euclideanNorm_def {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    euclideanNorm v = Real.sqrt (∑ i : ι, ‖v i‖ ^ 2) := by
  unfold euclideanNorm; rfl

/-- Frobenius norm `‖A‖_F = √(∑ i, ∑ j, ‖A i j‖^2)` on complex matrices. -/
noncomputable def frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2)

/-- Definitional unfolding of `frobeniusNorm`. -/
lemma frobeniusNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNorm A = Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) := by
  unfold frobeniusNorm; rfl

section L2NormDefs

open scoped Matrix.Norms.L2Operator

/-- Euclidean operator norm `‖A‖_{2→2}` induced by `ℓ²` norms. -/
noncomputable def l2OpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : ℝ :=
  ‖A‖

/-- Euclidean condition number `κ(T) = ‖T‖_{2→2} * ‖T⁻¹‖_{2→2}` of a square complex matrix. -/
noncomputable def condNumber2 {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ) : ℝ :=
  l2OpNorm T * l2OpNorm T⁻¹

end L2NormDefs

lemma frobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _

lemma frobeniusNorm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNorm A ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)

lemma frobeniusNorm_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : frobeniusNorm Aᴴ = frobeniusNorm A := by
  simp only [frobeniusNorm_def, Matrix.conjTranspose_apply, star_def, Complex.norm_conj]
  rw [Finset.sum_comm]

lemma euclideanNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ euclideanNorm v :=
  Real.sqrt_nonneg _

lemma euclideanNorm_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    euclideanNorm v ^ 2 = ∑ i : ι, ‖v i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)

lemma euclideanNorm_smul {ι : Type*} [Fintype ι] (c : ℂ) (v : ι → ℂ) :
    euclideanNorm (c • v) = ‖c‖ * euclideanNorm v := by
  rw [euclideanNorm_def, euclideanNorm_def, ← Real.sqrt_sq (norm_nonneg c),
    ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_pow]

lemma euclideanNorm_sq_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℂ} (hv : v ≠ 0) :
    0 < euclideanNorm v ^ 2 := by
  rw [euclideanNorm_sq]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
    ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

section L2NormProofs

open scoped Matrix.Norms.L2Operator

lemma l2OpNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : 0 ≤ l2OpNorm A :=
  norm_nonneg A

lemma condNumber2_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ) :
    0 ≤ condNumber2 T :=
  mul_nonneg (l2OpNorm_nonneg T) (l2OpNorm_nonneg T⁻¹)

/-- The `ℓ²` operator norm is bounded above by the Frobenius norm (`LO.tex` line 394). -/
theorem l2OpNorm_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : l2OpNorm A ≤ frobeniusNorm A := by
  rw [l2OpNorm, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobeniusNorm_nonneg A) fun x ↦ ?_
  have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap) A x‖ ^ 2 ≤ (frobeniusNorm A * ‖x‖) ^ 2 := by
    rw [mul_pow, frobeniusNorm_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    calc
      ∑ i : m, ‖(A *ᵥ x.ofLp) i‖ ^ 2
        ≤ ∑ i : m, (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖x.ofLp j‖ ^ 2) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have htri : ‖(A *ᵥ x.ofLp) i‖ ≤ ∑ j : n, ‖A i j‖ * ‖x.ofLp j‖ := by
              simpa [Matrix.mulVec, dotProduct, norm_mul] using
                norm_sum_le (Finset.univ : Finset n) fun j ↦ A i j * x.ofLp j
            calc
              ‖(A *ᵥ x.ofLp) i‖ ^ 2 ≤ (∑ j : n, ‖A i j‖ * ‖x.ofLp j‖) ^ 2 := by gcongr
              _ ≤ (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖x.ofLp j‖ ^ 2) :=
                    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2 := by
            rw [Finset.sum_mul]
  nlinarith [norm_nonneg (((Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans
    LinearMap.toContinuousLinearMap) A x), mul_nonneg (frobeniusNorm_nonneg A) (norm_nonneg x)]

/-- Submultiplicativity `‖A * B‖_F ≤ ‖A‖_{2→2} * ‖B‖_F` (`LO.tex` line 395). -/
theorem frobeniusNorm_mul_le_l2OpNorm_mul {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    frobeniusNorm (A * B) ≤ l2OpNorm A * frobeniusNorm B := by
  have hl2 : 0 ≤ l2OpNorm A := l2OpNorm_nonneg A
  have hsq : frobeniusNorm (A * B) ^ 2 ≤ (l2OpNorm A * frobeniusNorm B) ^ 2 := by
    rw [mul_pow, frobeniusNorm_sq, frobeniusNorm_sq, Finset.sum_comm,
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ ‖B i j‖ ^ 2),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let col : EuclideanSpace ℂ m := WithLp.toLp 2 (fun k ↦ B k j)
    have hcol_sq : ‖col‖ ^ 2 = ∑ k : m, ‖B k j‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
    have hvec : ‖(EuclideanSpace.equiv l ℂ).symm (A *ᵥ col.ofLp)‖ ^ 2 =
        ∑ i : l, ‖(A * B) i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [col, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hop : ‖(EuclideanSpace.equiv l ℂ).symm (A *ᵥ col.ofLp)‖ ≤ l2OpNorm A * ‖col‖ :=
      A.l2_opNorm_mulVec col
    rw [← hvec, ← hcol_sq, ← mul_pow]
    gcongr
  nlinarith [frobeniusNorm_nonneg (A * B), mul_nonneg hl2 (frobeniusNorm_nonneg B)]

/-- Submultiplicativity `‖A * B‖_F ≤ ‖A‖_F * ‖B‖_{2→2}` (`LO.tex` line 396). -/
theorem frobeniusNorm_mul_le_mul_l2OpNorm {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    frobeniusNorm (A * B) ≤ frobeniusNorm A * l2OpNorm B := by
  classical
  have hconj : l2OpNorm Bᴴ = l2OpNorm B := by
    rw [l2OpNorm, l2OpNorm, Matrix.l2_opNorm_conjTranspose]
  calc
    frobeniusNorm (A * B) = frobeniusNorm (A * B)ᴴ := (frobeniusNorm_conjTranspose (A * B)).symm
    _ = frobeniusNorm (Bᴴ * Aᴴ) := by rw [Matrix.conjTranspose_mul]
    _ ≤ l2OpNorm Bᴴ * frobeniusNorm Aᴴ := frobeniusNorm_mul_le_l2OpNorm_mul Bᴴ Aᴴ
    _ = frobeniusNorm A * l2OpNorm B := by rw [hconj, frobeniusNorm_conjTranspose, mul_comm]

/-- Euclidean matrix-vector bound `‖A *ᵥ v‖₂ ≤ ‖A‖_F * ‖v‖₂` (`LO.tex` line 397). -/
theorem euclideanNorm_mulVec_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (v : n → ℂ) :
    euclideanNorm (A *ᵥ v) ≤ frobeniusNorm A * euclideanNorm v := by
  classical
  let x : EuclideanSpace ℂ n := WithLp.toLp 2 v
  have hx : ‖x‖ = euclideanNorm v := by
    rw [PiLp.norm_eq_of_L2, euclideanNorm_def]
  have hy : ‖(EuclideanSpace.equiv m ℂ).symm (A *ᵥ x.ofLp)‖ = euclideanNorm (A *ᵥ v) := by
    rw [PiLp.norm_eq_of_L2, euclideanNorm_def]
    rfl
  calc
    euclideanNorm (A *ᵥ v) = ‖(EuclideanSpace.equiv m ℂ).symm (A *ᵥ x.ofLp)‖ := hy.symm
    _ ≤ l2OpNorm A * ‖x‖ := A.l2_opNorm_mulVec x
    _ ≤ frobeniusNorm A * euclideanNorm v := by
          rw [hx]
          exact mul_le_mul_of_nonneg_right (l2OpNorm_le_frobeniusNorm A) (euclideanNorm_nonneg v)

/-- Conjugation bound `‖T * B * T⁻¹‖_F ≤ κ(T) * ‖B‖_F` (`LO.tex` line 508). -/
theorem frobeniusNorm_conj_le_condNumber2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T B : Matrix ι ι ℂ) :
    frobeniusNorm (T * B * T⁻¹) ≤ condNumber2 T * frobeniusNorm B := by
  calc
    frobeniusNorm (T * B * T⁻¹) ≤ frobeniusNorm (T * B) * l2OpNorm T⁻¹ :=
      frobeniusNorm_mul_le_mul_l2OpNorm (T * B) T⁻¹
    _ ≤ (l2OpNorm T * frobeniusNorm B) * l2OpNorm T⁻¹ :=
      mul_le_mul_of_nonneg_right (frobeniusNorm_mul_le_l2OpNorm_mul T B) (l2OpNorm_nonneg T⁻¹)
    _ = condNumber2 T * frobeniusNorm B := by
      simp only [condNumber2]
      ring

end L2NormProofs

/-! ### Section 2: Matrix exponential, Laguerre coefficients, and approximation error -/

/-- A square complex matrix `A` is stable if its spectrum lies in `{λ : ℂ | λ.re < 0}`. -/
def IsStableMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : Prop :=
  ∀ lam ∈ spectrum ℂ A, lam.re < 0

lemma isStableMatrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} :
    IsStableMatrix A ↔ ∀ lam ∈ spectrum ℂ A, lam.re < 0 := by
  unfold IsStableMatrix; rfl

/-- The open left half-plane `{z : ℂ | z.re < 0}`. -/
def leftHalfPlane : Opens ℂ :=
  ⟨{z : ℂ | z.re < 0}, isOpen_lt continuous_re continuous_const⟩

lemma mem_leftHalfPlane_iff {z : ℂ} : z ∈ leftHalfPlane ↔ z.re < 0 := by
  unfold leftHalfPlane; rfl

lemma IsStableMatrix.subset_leftHalfPlane {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsStableMatrix A) : spectrum ℂ A ⊆ leftHalfPlane :=
  fun lam hlam ↦ mem_leftHalfPlane_iff.mpr (hA lam hlam)

/-- The matrix exponential kernel `H_A(t) = exp(t • A)`. -/
noncomputable def matrixExpKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((t : ℂ) • A)

/-- Definitional unfolding of `matrixExpKernel`. -/
lemma matrixExpKernel_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (t : ℝ) :
    matrixExpKernel A t = NormedSpace.exp ((t : ℂ) • A) := by
  unfold matrixExpKernel; rfl

section FrobeniusSection

open scoped Matrix.Norms.Frobenius

lemma frobeniusNorm_eq_norm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNorm A = ‖A‖ := by
  rw [frobeniusNorm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]

/-- The `n`-th matrix Laguerre coefficient
`S_{n,τ,α,A} = ∫_0^∞ H_A(t) l_{n,τ}^α(t) dt`. -/
noncomputable def matrixLaguerreCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (τ α : ℝ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∫ t : ℝ in Set.Ioi (0 : ℝ), (genLaguerreFun n τ α t : ℂ) • matrixExpKernel A t

/-- Definitional unfolding of `matrixLaguerreCoeff`. -/
lemma matrixLaguerreCoeff_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (τ α : ℝ) (A : Matrix ι ι ℂ) :
    matrixLaguerreCoeff n τ α A =
      ∫ t : ℝ in Set.Ioi (0 : ℝ), (genLaguerreFun n τ α t : ℂ) • matrixExpKernel A t := by
  unfold matrixLaguerreCoeff; rfl

/-- The `N`-truncated matrix Laguerre series
`H_{N,τ,α,A}(t) = ∑_{n=0}^N S_{n,τ,α,A} l_{n,τ}^α(t)`. -/
noncomputable def matrixExpApprox {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (τ α : ℝ) (A : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  ∑ n ∈ Finset.range (N + 1), (genLaguerreFun n τ α t : ℂ) • matrixLaguerreCoeff n τ α A

/-- Definitional unfolding of `matrixExpApprox`. -/
lemma matrixExpApprox_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (τ α : ℝ) (A : Matrix ι ι ℂ) (t : ℝ) :
    matrixExpApprox N τ α A t =
      ∑ n ∈ Finset.range (N + 1),
        (genLaguerreFun n τ α t : ℂ) • matrixLaguerreCoeff n τ α A := by
  unfold matrixExpApprox; rfl

/-- The squared `L₂(0, ∞)` Frobenius approximation error
`∫_0^∞ ‖H_A(t) - H_{N,τ,α,A}(t)‖_F^2 dt`. -/
noncomputable def matrixExpApproxErrorSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (τ α : ℝ) (A : Matrix ι ι ℂ) : ℝ :=
  ∫ t : ℝ in Set.Ioi (0 : ℝ), frobeniusNorm (matrixExpKernel A t - matrixExpApprox N τ α A t) ^ 2

/-- Definitional unfolding of `matrixExpApproxErrorSq`. -/
lemma matrixExpApproxErrorSq_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (τ α : ℝ) (A : Matrix ι ι ℂ) :
    matrixExpApproxErrorSq N τ α A =
      ∫ t : ℝ in Set.Ioi (0 : ℝ),
        frobeniusNorm (matrixExpKernel A t - matrixExpApprox N τ α A t) ^ 2 := by
  unfold matrixExpApproxErrorSq; rfl

/-- The `L₂(0, ∞)` Frobenius approximation error `‖H_A - H_{N,τ,α,A}‖_{L₂}`. -/
noncomputable def matrixExpApproxError {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (τ α : ℝ) (A : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (matrixExpApproxErrorSq N τ α A)

/-- Definitional unfolding of `matrixExpApproxError`. -/
lemma matrixExpApproxError_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (τ α : ℝ) (A : Matrix ι ι ℂ) :
    matrixExpApproxError N τ α A = Real.sqrt (matrixExpApproxErrorSq N τ α A) := by
  unfold matrixExpApproxError; rfl

lemma matrixExpKernel_continuous {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : Continuous (matrixExpKernel A) :=
  NormedSpace.exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)

/-- Continuous linear equivalence between nested `WithLp 2` matrices and `Matrix ι ι ℂ`, used to
commute Bochner integrals with bounded linear functionals without a Frobenius-topology diamond. -/
noncomputable def matrixL2Equiv (ι : Type*) :
    WithLp 2 (ι → WithLp 2 (ι → ℂ)) ≃L[ℂ] Matrix ι ι ℂ where
  toFun M i j := (M.ofLp i).ofLp j
  invFun M := WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ M i j
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦
    (PiLp.continuous_apply 2 _ j).comp (PiLp.continuous_apply 2 _ i)
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun j ↦
      (continuous_apply j).comp (continuous_apply i)

lemma norm_matrixL2Equiv_symm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    ‖(matrixL2Equiv ι).symm M‖ = ‖M‖ := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, PiLp.norm_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖WithLp.toLp 2 (fun j ↦ M i j)‖ ^ 2 = ∑ j : ι, ‖M i j‖ ^ (2 : ℝ)
  rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two]

/-- Commutativity of bounded `ℂ`-linear functionals on matrices with the Bochner integral over
`(0, ∞)` when dominated by an integrable scalar function. -/
lemma continuousLinearMap_integral_Ioi_comp_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ → ℂ} (hc : AEStronglyMeasurable c (volume.restrict (Set.Ioi (0 : ℝ))))
    {f : ℝ → Matrix ι ι ℂ} (hf : Continuous f)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioi (0 : ℝ)))
    (hbd : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), ‖c t • f t‖ ≤ g t)
    (L : Matrix ι ι ℂ →L[ℂ] ℂ) :
    L (∫ t : ℝ in Set.Ioi (0 : ℝ), c t • f t) =
      ∫ t : ℝ in Set.Ioi (0 : ℝ), L (c t • f t) := by
  let e := matrixL2Equiv ι
  have hmeas : AEStronglyMeasurable (fun t ↦ e.symm (c t • f t))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    simp only [map_smul]
    exact hc.smul (e.symm.continuous.comp hf).aestronglyMeasurable
  have hfL2 : IntegrableOn (fun t ↦ e.symm (c t • f t)) (Set.Ioi (0 : ℝ)) := by
    refine hg.mono' hmeas ?_
    filter_upwards [hbd] with t ht
    rwa [norm_matrixL2Equiv_symm]
  have h1 := (e : _ →L[ℂ] Matrix ι ι ℂ).integral_comp_comm (𝕜 := ℂ) hfL2
  have h2 := ((L.comp (e : _ →L[ℂ] Matrix ι ι ℂ)) : _ →L[ℂ] ℂ).integral_comp_comm
    (𝕜 := ℂ) hfL2
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] at h1 h2
  change ∫ t : ℝ in Set.Ioi (0 : ℝ), c t • f t =
    e (∫ t : ℝ in Set.Ioi (0 : ℝ), e.symm (c t • f t)) at h1
  rw [h1, ← h2]

/-- Eigenvector action of `H_A(t) = exp(t • A)` (`LO.tex` lines 224–231). -/
theorem matrixExpKernel_mulVec_of_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {lam : ℂ} {v : ι → ℂ} (hv : A *ᵥ v = lam • v) (t : ℝ) :
    matrixExpKernel A t *ᵥ v = expKernel lam t • v := by
  have hpow : ∀ k : ℕ, (((t : ℂ) • A) ^ k) *ᵥ v = ((lam * (t : ℂ)) ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.smul_mulVec, hv,
        smul_smul, smul_smul, pow_succ']
      congr 1; ring
  ext i
  let eval_i : Matrix ι ι ℂ →L[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun M ↦ (M *ᵥ v) i
          map_add' := fun M N ↦ by simp [Matrix.add_mulVec]
          map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec] }
      cont := by
        simp only [Matrix.mulVec, dotProduct]
        fun_prop }
  have hsum : HasSum
      (fun k : ℕ ↦ eval_i (NormedSpace.expSeries ℂ (Matrix ι ι ℂ) k (fun _ ↦ (t : ℂ) • A)))
      (eval_i (NormedSpace.exp ((t : ℂ) • A))) :=
    (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) ((t : ℂ) • A)).map eval_i eval_i.continuous
  have hterm : (fun k : ℕ ↦
      eval_i (NormedSpace.expSeries ℂ (Matrix ι ι ℂ) k (fun _ ↦ (t : ℂ) • A))) =
      fun k : ℕ ↦ NormedSpace.expSeries ℂ ℂ k (fun _ ↦ lam * (t : ℂ)) * v i := by
    ext k
    simp only [eval_i, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      NormedSpace.expSeries_apply_eq, Matrix.smul_mulVec, hpow k, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hterm] at hsum
  have hsc : HasSum (fun k : ℕ ↦ NormedSpace.expSeries ℂ ℂ k (fun _ ↦ lam * (t : ℂ)) * v i)
      (NormedSpace.exp (lam * (t : ℂ)) * v i) :=
    (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (lam * (t : ℂ))).mul_right (v i)
  have hunique := hsum.unique hsc
  rw [matrixExpKernel_def, expKernel_def, Pi.smul_apply, smul_eq_mul, Complex.exp_eq_exp_ℂ]
  exact hunique

end FrobeniusSection

end Papers.arxiv_2312_07291
