module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Dorchain, Riccardo Muolo, Timoteo
   Carletti, "Pattern reconstruction through generalized eigenvectors on defective networks",
   arXiv:2305.12930 (v2), https://arxiv.org/abs/2305.12930, DOI:
   https://doi.org/10.1209/0295-5075/acfbad. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Basic.Complex.Basic

/-!
# Pattern Reconstruction, Weighted Error, and Time-Average Commutation

This module formalizes the least-squares orthogonal projection pattern reconstruction method,
real-imaginary splitting of complex eigenmodes, weighted $L^1$ reconstruction error, and
commutation of pattern reconstruction with time-averaging for oscillatory patterns.

## Main declarations

- `centeredPattern`: centering a spatial profile $u \in \mathbb{R}^n$ around the homogeneous
  equilibrium $u_*$ via $p_i = u_i - u_*$.
- `gramMatrix`, `gramMatrix_posDef`, `gramMatrix_isUnit`: positive definiteness and invertibility
  of the Gram matrix $\mathbf{B}^\top \mathbf{B}$ for linearly independent columns.
- `leastSquaresCoeffs`, `patternProjection`: normal-equation least-squares coordinates
  $a = (\mathbf{B}^\top \mathbf{B})^{-1} \mathbf{B}^\top p$ and projected centered pattern
  $\pi_V(p) = \mathbf{B}(\mathbf{B}^\top \mathbf{B})^{-1}\mathbf{B}^\top p$.
- `patternProjection_residual_orthogonal`, `patternProjection_eq_starProjection`,
  `patternProjection_idempotent`, `patternProjection_minimizes_l2`,
  `patternProjection_monotone_l2`: orthogonality of the residual $p - \pi_V(p)$ to
  $\mathrm{Im}(\mathbf{B})$, equivalence with Mathlib's `Submodule.starProjection` on
  `EuclideanSpace ℝ (Fin n)`, idempotence, global $L^2$ residual optimality, and monotone
  non-increase of the $L^2$ residual when enlarging the spanning subspace $V$.
- `complexModeRealBasis`, `complexModeRealBasis_linearIndependent_of_nonreal_eigenvec`:
  splitting a complex eigenvector $v \in \mathbb{C}^n$ with non-real eigenvalue $\Lambda$
  ($\Im \Lambda \neq 0$) of a real matrix into two linearly independent real vectors
  $(\Re v, \Im v)$.
- `reconstructedPattern`, `weightedReconstructionError`, `weightedReconstructionError_nonneg`,
  `weightedReconstructionError_eq_zero_of_mem_range`: equilibrium-shifted reconstructed pattern
  $\tilde{u} = \pi_V(p) + u_*$, weighted $L^1$ reconstruction error
  $\varepsilon = \frac{d}{N_u}\frac{\|\hat{u} - \tilde{u}\|_1}{n}$, non-negativity, and exact
  vanishing when $p \in \mathrm{Im}(\mathbf{B})$.
- `timeAveragePattern`, `reconstructedPattern_timeAveragePattern`: time-averaged trajectory
  $\langle u_i \rangle = \frac{1}{T} \int_{t_0}^{t_0 + T} u_i(s)\,ds$ and exact commutation of
  affine pattern reconstruction with time-averaging.

## Source correspondence

- `CarlettiEtAlV2.tex:276-288` and `CarlettiEtAlV2.tex:355-373`: `centeredPattern`,
  `gramMatrix`, `gramMatrix_posDef`,
  `leastSquaresCoeffs`, `patternProjection`, `patternProjection_residual_orthogonal`,
  `patternProjection_eq_starProjection`, `patternProjection_idempotent`,
  `patternProjection_minimizes_l2`, `patternProjection_monotone_l2`, `complexModeRealBasis`,
  `complexModeRealBasis_linearIndependent_of_nonreal_eigenvec`, `reconstructedPattern`.
- `CarlettiEtAlV2.tex:376-380`: `weightedReconstructionError`,
  `weightedReconstructionError_nonneg`, `weightedReconstructionError_eq_zero_of_mem_range`.
- `CarlettiEtAlV2.tex:614-625`: `timeAveragePattern`, `reconstructedPattern_timeAveragePattern`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_12930

open scoped Matrix

public section

section NormalProjection

/-- Centered spatial perturbation $p_i = u_i - u_*$ obtained by subtracting the homogeneous
equilibrium $u_*$ from a network state $u \in \mathbb{R}^n$. -/
@[expose] def centeredPattern {n : ℕ} (u : Fin n → ℝ) (u_star : ℝ) : Fin n → ℝ :=
  fun i ↦ u i - u_star

/-- Definitional unfolding of `centeredPattern`. -/
theorem centeredPattern_def {n : ℕ} (u : Fin n → ℝ) (u_star : ℝ) :
    centeredPattern u u_star = fun i ↦ u i - u_star := rfl

/-- Coordinate evaluation of `centeredPattern`. -/
@[simp, grind =]
theorem centeredPattern_apply {n : ℕ} (u : Fin n → ℝ) (u_star : ℝ) (i : Fin n) :
    centeredPattern u u_star i = u i - u_star := rfl

/-- The $d \times d$ Gram matrix $\mathbf{B}^\top \mathbf{B}$ associated with a real $n \times d$
basis matrix $\mathbf{B}$. -/
@[expose] def gramMatrix {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Bᵀ * B

/-- Definitional unfolding of `gramMatrix`. -/
theorem gramMatrix_def {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℝ) :
    gramMatrix B = Bᵀ * B := rfl

/-- Entrywise evaluation of `gramMatrix`. -/
@[simp, grind =]
theorem gramMatrix_apply {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℝ) (j k : Fin d) :
    gramMatrix B j k = ∑ i, B i j * B i k := by
  simp [gramMatrix, Matrix.mul_apply]

/-- When the columns of $\mathbf{B}$ are linearly independent over $\mathbb{R}$, the Gram matrix
$\mathbf{B}^\top \mathbf{B}$ is positive definite. -/
theorem gramMatrix_posDef {n d : ℕ} {B : Matrix (Fin n) (Fin d) ℝ}
    (hB : LinearIndependent ℝ B.col) : (gramMatrix B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext j k
    simp [gramMatrix, Matrix.mul_apply, mul_comm]
  · intro x hx
    have hBx : B *ᵥ x ≠ 0 := by
      intro hzero
      apply hx
      ext j
      have hlin := Fintype.linearIndependent_iff.mp hB x
      have hsum : ∑ k, x k • B.col k = 0 := by
        ext i
        simpa [Matrix.mulVec, dotProduct, mul_comm] using congr_fun hzero i
      exact hlin hsum j
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, (B *ᵥ x) i₀ ≠ 0 := Function.ne_iff.mp hBx
    have hquad : star x ⬝ᵥ (gramMatrix B *ᵥ x) = ∑ i, (B *ᵥ x) i ^ 2 := by
      calc
        star x ⬝ᵥ ((Bᵀ * B) *ᵥ x) = x ⬝ᵥ (Bᵀ *ᵥ (B *ᵥ x)) := by
          rw [star_trivial, Matrix.mulVec_mulVec]
        _ = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
          rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
        _ = ∑ i, (B *ᵥ x) i ^ 2 := by
          simp [dotProduct, sq]
    rw [hquad]
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

/-- When the columns of $\mathbf{B}$ are linearly independent over $\mathbb{R}$, the Gram matrix
$\mathbf{B}^\top \mathbf{B}$ is a unit in the matrix ring. -/
theorem gramMatrix_isUnit {n d : ℕ} {B : Matrix (Fin n) (Fin d) ℝ}
    (hB : LinearIndependent ℝ B.col) : IsUnit (gramMatrix B) :=
  (gramMatrix_posDef hB).isUnit

/-- Normal-equation least-squares coefficient vector
$a = (\mathbf{B}^\top \mathbf{B})^{-1} \mathbf{B}^\top p$. -/
@[expose] noncomputable def leastSquaresCoeffs {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℝ)
    (p : Fin n → ℝ) : Fin d → ℝ :=
  (gramMatrix B)⁻¹ *ᵥ (Bᵀ *ᵥ p)

/-- Definitional unfolding of `leastSquaresCoeffs`. -/
theorem leastSquaresCoeffs_def {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℝ) (p : Fin n → ℝ) :
    leastSquaresCoeffs B p = (gramMatrix B)⁻¹ *ᵥ (Bᵀ *ᵥ p) := rfl

/-- Coordinate evaluation of `leastSquaresCoeffs`. -/
@[simp]
theorem leastSquaresCoeffs_apply {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℝ) (p : Fin n → ℝ)
    (j : Fin d) :
    leastSquaresCoeffs B p j = ((gramMatrix B)⁻¹ *ᵥ (Bᵀ *ᵥ p)) j := rfl

/-- Orthogonal projection $\pi_V(p) = \mathbf{B}(\mathbf{B}^\top \mathbf{B})^{-1}\mathbf{B}^\top p$
of a centered vector $p \in \mathbb{R}^n$ onto the column space $V = \mathrm{Im}(\mathbf{B})$. -/
@[expose] noncomputable def patternProjection {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℝ)
    (p : Fin n → ℝ) : Fin n → ℝ :=
  B *ᵥ leastSquaresCoeffs B p

/-- Definitional unfolding of `patternProjection`. -/
theorem patternProjection_def {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℝ) (p : Fin n → ℝ) :
    patternProjection B p = B *ᵥ leastSquaresCoeffs B p := rfl

/-- Coordinate evaluation of `patternProjection`. -/
@[simp]
theorem patternProjection_apply {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℝ) (p : Fin n → ℝ)
    (i : Fin n) :
    patternProjection B p i = (B *ᵥ leastSquaresCoeffs B p) i := rfl

/-- The projected vector $\pi_V(p)$ belongs to the column space $\mathrm{Im}(\mathbf{B})$. -/
theorem patternProjection_mem_range {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℝ) (p : Fin n → ℝ) :
    patternProjection B p ∈ LinearMap.range B.mulVecLin :=
  ⟨leastSquaresCoeffs B p, rfl⟩

/-- Normal-equation kernel condition $\mathbf{B}^\top (p - \pi_V(p)) = 0$ when $\mathbf{B}$ has
linearly independent columns. -/
theorem patternProjection_transpose_mulVec_sub {n d : ℕ} {B : Matrix (Fin n) (Fin d) ℝ}
    (hB : LinearIndependent ℝ B.col) (p : Fin n → ℝ) :
    Bᵀ *ᵥ (p - patternProjection B p) = 0 := by
  have hmul : gramMatrix B * (gramMatrix B)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (gramMatrix B) (gramMatrix_posDef hB).det_pos.ne'.isUnit
  rw [Matrix.mulVec_sub, patternProjection_def, leastSquaresCoeffs_def, Matrix.mulVec_mulVec,
    ← gramMatrix_def, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, sub_self]

/-- Euclidean orthogonality of the residual $p - \pi_V(p)$ to every vector in
$\mathrm{Im}(\mathbf{B})$ when $\mathbf{B}$ has linearly independent columns. -/
theorem patternProjection_sub_dotProduct_eq_zero {n d : ℕ} {B : Matrix (Fin n) (Fin d) ℝ}
    (hB : LinearIndependent ℝ B.col) (p : Fin n → ℝ) {w : Fin n → ℝ}
    (hw : w ∈ LinearMap.range B.mulVecLin) :
    (p - patternProjection B p) ⬝ᵥ w = 0 := by
  rcases hw with ⟨a, rfl⟩
  rw [Matrix.mulVecLin_apply, ← Matrix.dotProduct_transpose_mulVec,
    patternProjection_transpose_mulVec_sub hB, dotProduct_zero]

/-- Combined orthogonal decomposition summary: when $\mathbf{B}$ has linearly independent columns,
$\mathbf{B}^\top(p - \pi_V(p)) = 0$, $\pi_V(p) \in \mathrm{Im}(\mathbf{B})$, and
$(p - \pi_V(p)) \cdot w = 0$ for all $w \in \mathrm{Im}(\mathbf{B})$. -/
theorem patternProjection_residual_orthogonal {n d : ℕ} {B : Matrix (Fin n) (Fin d) ℝ}
    (hB : LinearIndependent ℝ B.col) (p : Fin n → ℝ) :
    Bᵀ *ᵥ (p - patternProjection B p) = 0 ∧
      patternProjection B p ∈ LinearMap.range B.mulVecLin ∧
      ∀ w ∈ LinearMap.range B.mulVecLin, (p - patternProjection B p) ⬝ᵥ w = 0 :=
  ⟨patternProjection_transpose_mulVec_sub hB p,
    patternProjection_mem_range B p,
    fun _ hw ↦ patternProjection_sub_dotProduct_eq_zero hB p hw⟩

/-- Identification of `patternProjection B p` with Mathlib's orthogonal projection
`Submodule.starProjection` onto the span of the columns of $\mathbf{B}$ inside
`EuclideanSpace ℝ (Fin n)`. -/
theorem patternProjection_eq_starProjection {n d : ℕ} {B : Matrix (Fin n) (Fin d) ℝ}
    (hB : LinearIndependent ℝ B.col) (p : Fin n → ℝ) :
    WithLp.toLp 2 (patternProjection B p) =
      (Submodule.span ℝ (Set.range (fun j ↦ WithLp.toLp 2 (B.col j)))).starProjection
        (WithLp.toLp 2 p) := by
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ (Set.range (fun j ↦ WithLp.toLp 2 (B.col j)))
  have hmem : WithLp.toLp 2 (patternProjection B p) ∈ K := by
    have hvec : patternProjection B p = ∑ j, leastSquaresCoeffs B p j • B.col j := by
      ext i
      simp [patternProjection, Matrix.mulVec, dotProduct, mul_comm]
    rw [hvec, WithLp.toLp_sum]
    refine Submodule.sum_mem K fun j _ ↦ ?_
    rw [WithLp.toLp_smul]
    exact Submodule.smul_mem K _ (Submodule.subset_span ⟨j, rfl⟩)
  have horth : ∀ w ∈ K,
      inner ℝ (WithLp.toLp 2 p - WithLp.toLp 2 (patternProjection B p)) w = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      rw [← WithLp.toLp_sub, EuclideanSpace.inner_toLp_toLp, star_trivial]
      have hcol : B.col j ∈ LinearMap.range B.mulVecLin := ⟨Pi.single j 1, by ext i; simp⟩
      rw [dotProduct_comm]
      exact patternProjection_sub_dotProduct_eq_zero hB p hcol
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem horth).symm

/-- Idempotence of `patternProjection` when $\mathbf{B}$ has linearly independent columns. -/
theorem patternProjection_idempotent {n d : ℕ} {B : Matrix (Fin n) (Fin d) ℝ}
    (hB : LinearIndependent ℝ B.col) (p : Fin n → ℝ) :
    patternProjection B (patternProjection B p) = patternProjection B p := by
  have hmul : (gramMatrix B)⁻¹ * gramMatrix B = 1 :=
    Matrix.nonsing_inv_mul (gramMatrix B) (gramMatrix_posDef hB).det_pos.ne'.isUnit
  have hinner : (gramMatrix B)⁻¹ *ᵥ (Bᵀ *ᵥ (B *ᵥ leastSquaresCoeffs B p)) =
      leastSquaresCoeffs B p := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← gramMatrix_def, hmul,
      Matrix.one_mulVec]
  rw [patternProjection_def, leastSquaresCoeffs_def, patternProjection_def, hinner]

/-- Global $L^2$ optimality of the orthogonal projection: for any coefficient vector
$a \in \mathbb{R}^d$, $\|p - \pi_V(p)\|_2^2 \le \|p - \mathbf{B}a\|_2^2$. -/
theorem patternProjection_minimizes_l2 {n d : ℕ} {B : Matrix (Fin n) (Fin d) ℝ}
    (hB : LinearIndependent ℝ B.col) (p : Fin n → ℝ) (a : Fin d → ℝ) :
    ∑ i, (p i - patternProjection B p i) ^ 2 ≤ ∑ i, (p i - (B *ᵥ a) i) ^ 2 := by
  set r : Fin n → ℝ := p - patternProjection B p
  set diff : Fin n → ℝ := patternProjection B p - B *ᵥ a
  have hdiff_mem : diff ∈ LinearMap.range B.mulVecLin :=
    ⟨leastSquaresCoeffs B p - a, by simp [diff, patternProjection, Matrix.mulVec_sub]⟩
  have horth : r ⬝ᵥ diff = 0 := patternProjection_sub_dotProduct_eq_zero hB p hdiff_mem
  have hdecomp : ∀ i, p i - (B *ᵥ a) i = r i + diff i := fun i ↦ by simp [r, diff]
  have hsum : ∑ i, (p i - (B *ᵥ a) i) ^ 2 =
      (∑ i, r i ^ 2) + 2 * (r ⬝ᵥ diff) + ∑ i, diff i ^ 2 := by
    calc
      ∑ i, (p i - (B *ᵥ a) i) ^ 2
          = ∑ i, (r i ^ 2 + 2 * (r i * diff i) + diff i ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hdecomp i]
        ring
      _ = (∑ i, r i ^ 2) + (∑ i, 2 * (r i * diff i)) + ∑ i, diff i ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (∑ i, r i ^ 2) + 2 * (r ⬝ᵥ diff) + ∑ i, diff i ^ 2 := by
        rw [dotProduct, Finset.mul_sum]
  rw [hsum, horth, mul_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- Monotonicity of the $L^2$ projection residual under subspace enlargement: adding generalized
eigenvectors ($V_1 \subseteq V_2$) cannot increase the $L^2$ approximation error. -/
theorem patternProjection_monotone_l2 {n d₁ d₂ : ℕ} {B₁ : Matrix (Fin n) (Fin d₁) ℝ}
    {B₂ : Matrix (Fin n) (Fin d₂) ℝ} (hB₁ : LinearIndependent ℝ B₁.col)
    (hB₂ : LinearIndependent ℝ B₂.col)
    (hsub : LinearMap.range B₁.mulVecLin ≤ LinearMap.range B₂.mulVecLin) (p : Fin n → ℝ) :
    ∑ i, (p i - patternProjection B₂ p i) ^ 2 ≤ ∑ i, (p i - patternProjection B₁ p i) ^ 2 := by
  have _ := patternProjection_eq_starProjection hB₁ p
  obtain ⟨a₂, ha₂⟩ := hsub (patternProjection_mem_range B₁ p)
  rw [Matrix.mulVecLin_apply] at ha₂
  rw [← ha₂]
  exact patternProjection_minimizes_l2 hB₂ p a₂

end NormalProjection

section ComplexModeSplitting

/-- Real $n \times 2$ matrix $(\Re v, \Im v)$ obtained by splitting a complex mode
$v \in \mathbb{C}^n$ into its real and imaginary parts. -/
@[expose] def complexModeRealBasis {n : ℕ} (v : Fin n → ℂ) : Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then (v i).re else (v i).im

/-- Definitional unfolding of `complexModeRealBasis`. -/
theorem complexModeRealBasis_def {n : ℕ} (v : Fin n → ℂ) :
    complexModeRealBasis v = Matrix.of fun i j ↦ if j = 0 then (v i).re else (v i).im := rfl

/-- Entrywise evaluation of `complexModeRealBasis`. -/
@[simp, grind =]
theorem complexModeRealBasis_apply {n : ℕ} (v : Fin n → ℂ) (i : Fin n) (j : Fin 2) :
    complexModeRealBasis v i j = if j = 0 then (v i).re else (v i).im := rfl

/-- If $v \neq 0$ is a complex eigenvector of a real matrix $\mathbf{A}$ with non-real eigenvalue
$\Lambda$ ($\Im \Lambda \neq 0$), then $\Re v$ and $\Im v$ are linearly independent over
$\mathbb{R}$. -/
theorem complexModeRealBasis_linearIndependent_of_nonreal_eigenvec {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {Λ : ℂ} (hΛ : Λ.im ≠ 0) {v : Fin n → ℂ} (hv0 : v ≠ 0)
    (heig : (A.map Complex.ofReal) *ᵥ v = Λ • v) :
    LinearIndependent ℝ (complexModeRealBasis v).col := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcomb : ∀ i : Fin n, g 0 * (v i).re + g 1 * (v i).im = 0 := fun i ↦ by
    have hi := congr_fun hg i
    simpa [Fin.sum_univ_two, complexModeRealBasis_apply] using hi
  by_contra hnot
  push Not at hnot
  let z : ℂ := ⟨g 1, g 0⟩
  have hz : z ≠ 0 := by
    intro hz0
    obtain ⟨j, hj⟩ := hnot
    have hg0 : g 0 = 0 := congr_arg Complex.im hz0
    have hg1 : g 1 = 0 := congr_arg Complex.re hz0
    fin_cases j <;> simp_all
  let w : Fin n → ℝ := fun i ↦ (z * v i).re
  have hzv : ∀ i : Fin n, z * v i = (w i : ℂ) := fun i ↦ by
    apply Complex.ext
    · rfl
    · simp only [w, z, Complex.mul_im, Complex.ofReal_im]
      linarith [hcomb i]
  have hw_eig : ∀ i : Fin n, ((A *ᵥ w) i : ℂ) = Λ * (w i : ℂ) := fun i ↦ by
    have heig_i := congr_fun heig i
    calc
      ((A *ᵥ w) i : ℂ) = ∑ k, (A i k : ℂ) * (w k : ℂ) := by
        simp [Matrix.mulVec, dotProduct]
      _ = ∑ k, (A i k : ℂ) * (z * v k) := by
        simp_rw [hzv]
      _ = z * ∑ k, (A i k : ℂ) * v k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = z * ((A.map Complex.ofReal) *ᵥ v) i := by
        simp [Matrix.mulVec, dotProduct]
      _ = z * (Λ * v i) := by
        rw [heig_i, Pi.smul_apply, smul_eq_mul]
      _ = Λ * (z * v i) := by ring
      _ = Λ * (w i : ℂ) := by rw [hzv]
  have hw_zero : ∀ i : Fin n, w i = 0 := fun i ↦ by
    have him := congr_arg Complex.im (hw_eig i)
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add] at him
    exact (mul_eq_zero.mp him.symm).resolve_left hΛ
  apply hv0
  ext i
  have hzi : z * v i = 0 := by
    rw [hzv i, hw_zero i, Complex.ofReal_zero]
  exact (mul_eq_zero.mp hzi).resolve_left hz

end ComplexModeSplitting

section ReconstructionAndTimeAverage

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ k ∈ s, IntervalIntegrable (f k) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ k ∈ s, f k x = ∑ k ∈ s, ∫ x in a..b, f k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) MeasureTheory.volume a b := by
      have hfn_s : (fun x ↦ ∑ j ∈ s, f j x) = ∑ j ∈ s, f j := by
        ext x
        rw [Finset.sum_apply]
      rw [hfn_s]
      exact IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfn : (fun x ↦ ∑ j ∈ insert k s, f j x) = fun x ↦ f k x + ∑ j ∈ s, f j x := by
      ext x
      exact Finset.sum_insert hk
    rw [hfn, Finset.sum_insert hk,
      intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s)) hsum_int,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Reconstructed spatial pattern $\tilde{u} = \pi_V(u - u_*) + u_*$ obtained by projecting the
centered pattern onto $V = \mathrm{Im}(\mathbf{B})$ and adding back the homogeneous equilibrium
$u_*$. -/
@[expose] noncomputable def reconstructedPattern {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℝ)
    (u : Fin n → ℝ) (u_star : ℝ) : Fin n → ℝ :=
  patternProjection B (centeredPattern u u_star) + fun _ ↦ u_star

/-- Definitional unfolding of `reconstructedPattern`. -/
theorem reconstructedPattern_def {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℝ) (u : Fin n → ℝ)
    (u_star : ℝ) :
    reconstructedPattern B u u_star =
      patternProjection B (centeredPattern u u_star) + fun _ ↦ u_star := rfl

/-- Coordinate evaluation of `reconstructedPattern`. -/
@[simp, grind =]
theorem reconstructedPattern_apply {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℝ) (u : Fin n → ℝ)
    (u_star : ℝ) (i : Fin n) :
    reconstructedPattern B u u_star i =
      patternProjection B (centeredPattern u u_star) i + u_star := rfl

/-- Exact recovery $\tilde{u} = u$ when the centered pattern $u - u_*$ lies in the subspace
$V = \mathrm{Im}(\mathbf{B})$ spanned by linearly independent columns of $\mathbf{B}$. -/
theorem reconstructedPattern_eq_self_of_mem_range {n d : ℕ} {B : Matrix (Fin n) (Fin d) ℝ}
    (hB : LinearIndependent ℝ B.col) {u : Fin n → ℝ} {u_star : ℝ}
    (hmem : centeredPattern u u_star ∈ LinearMap.range B.mulVecLin) :
    reconstructedPattern B u u_star = u := by
  rcases hmem with ⟨a, ha⟩
  rw [Matrix.mulVecLin_apply] at ha
  have hmul : (gramMatrix B)⁻¹ * gramMatrix B = 1 :=
    Matrix.nonsing_inv_mul (gramMatrix B) (gramMatrix_posDef hB).det_pos.ne'.isUnit
  have hinner : (gramMatrix B)⁻¹ *ᵥ (Bᵀ *ᵥ (B *ᵥ a)) = a := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← gramMatrix_def, hmul,
      Matrix.one_mulVec]
  have hproj : patternProjection B (centeredPattern u u_star) = centeredPattern u u_star := by
    rw [← ha, patternProjection_def, leastSquaresCoeffs_def, hinner]
  ext i
  rw [reconstructedPattern_apply, hproj, centeredPattern_apply, sub_add_cancel]

/-- Weighted $L^1$ reconstruction error
$\varepsilon = \frac{d}{N_u} \frac{\|\hat{u} - \tilde{u}\|_1}{n}$, weighting the node-averaged
$L^1$ discrepancy by the fraction $d / N_u$ of unstable modes retained. -/
@[expose] noncomputable def weightedReconstructionError {n : ℕ} (d N_u : ℕ)
    (u_hat u_tilde : Fin n → ℝ) : ℝ :=
  ((d : ℝ) / (N_u : ℝ)) * ((∑ i, |u_hat i - u_tilde i|) / (n : ℝ))

/-- Definitional unfolding of `weightedReconstructionError`. -/
theorem weightedReconstructionError_def {n : ℕ} (d N_u : ℕ) (u_hat u_tilde : Fin n → ℝ) :
    weightedReconstructionError d N_u u_hat u_tilde =
      ((d : ℝ) / (N_u : ℝ)) * ((∑ i, |u_hat i - u_tilde i|) / (n : ℝ)) := rfl

/-- Evaluation of `weightedReconstructionError`. -/
@[simp]
theorem weightedReconstructionError_apply {n : ℕ} (d N_u : ℕ) (u_hat u_tilde : Fin n → ℝ) :
    weightedReconstructionError d N_u u_hat u_tilde =
      ((d : ℝ) / (N_u : ℝ)) * ((∑ i, |u_hat i - u_tilde i|) / (n : ℝ)) := rfl

/-- Non-negativity of `weightedReconstructionError`. -/
theorem weightedReconstructionError_nonneg {n : ℕ} (d N_u : ℕ) (u_hat u_tilde : Fin n → ℝ) :
    0 ≤ weightedReconstructionError d N_u u_hat u_tilde := by
  rw [weightedReconstructionError_def]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg N_u))
    (div_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _) (Nat.cast_nonneg n))

/-- Vanishing of the weighted reconstruction error when the centered pattern belongs to
$\mathrm{Im}(\mathbf{B})$. -/
theorem weightedReconstructionError_eq_zero_of_mem_range {n d : ℕ} {B : Matrix (Fin n) (Fin d) ℝ}
    (hB : LinearIndependent ℝ B.col) (N_u : ℕ) {u : Fin n → ℝ} {u_star : ℝ}
    (hmem : centeredPattern u u_star ∈ LinearMap.range B.mulVecLin) :
    weightedReconstructionError d N_u u (reconstructedPattern B u u_star) = 0 := by
  rw [reconstructedPattern_eq_self_of_mem_range hB hmem, weightedReconstructionError_def]
  simp

/-- Time-averaged spatial pattern $\langle u_i \rangle = \frac{1}{T}\int_{t_0}^{t_0+T} u_i(s)\,ds$
over an interval $[t_0, t_0 + T]$. -/
@[expose] noncomputable def timeAveragePattern {n : ℕ} (u : ℝ → Fin n → ℝ) (t₀ T : ℝ)
    (i : Fin n) : ℝ :=
  T⁻¹ * ∫ s in t₀..(t₀ + T), u s i

/-- Definitional unfolding of `timeAveragePattern`. -/
theorem timeAveragePattern_def {n : ℕ} (u : ℝ → Fin n → ℝ) (t₀ T : ℝ) :
    timeAveragePattern u t₀ T = fun i ↦ T⁻¹ * ∫ s in t₀..(t₀ + T), u s i := rfl

/-- Coordinate evaluation of `timeAveragePattern`. -/
@[simp, grind =]
theorem timeAveragePattern_apply {n : ℕ} (u : ℝ → Fin n → ℝ) (t₀ T : ℝ) (i : Fin n) :
    timeAveragePattern u t₀ T i = T⁻¹ * ∫ s in t₀..(t₀ + T), u s i := rfl

/-- Commutation of pattern reconstruction with time-averaging: for any $T \neq 0$ and any
interval-integrable trajectory $u(s)$, reconstructing the time-averaged pattern equals the
time-average of the instantaneously reconstructed patterns. -/
theorem reconstructedPattern_timeAveragePattern {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℝ)
    (u : ℝ → Fin n → ℝ) (u_star t₀ T : ℝ) (hT : T ≠ 0)
    (hint : ∀ i, IntervalIntegrable (fun s ↦ u s i) MeasureTheory.volume t₀ (t₀ + T))
    (i : Fin n) :
    reconstructedPattern B (timeAveragePattern u t₀ T) u_star i =
      timeAveragePattern (fun s ↦ reconstructedPattern B (u s) u_star) t₀ T i := by
  have hint_c : ∀ k, IntervalIntegrable (fun s ↦ centeredPattern (u s) u_star k)
      MeasureTheory.volume t₀ (t₀ + T) := fun k ↦ (hint k).sub intervalIntegrable_const
  have hcent : ∀ k, centeredPattern (timeAveragePattern u t₀ T) u_star k =
      T⁻¹ * ∫ s in t₀..(t₀ + T), centeredPattern (u s) u_star k := fun k ↦ by
    simp only [centeredPattern_apply, timeAveragePattern_apply]
    rw [intervalIntegral.integral_sub (hint k) intervalIntegrable_const,
      intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hT, one_mul]
  let P : Matrix (Fin n) (Fin n) ℝ := (B * (gramMatrix B)⁻¹) * Bᵀ
  have hproj_eq : ∀ y : Fin n → ℝ, patternProjection B y = P *ᵥ y := fun y ↦ by
    rw [patternProjection_def, leastSquaresCoeffs_def, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
  have hint_term : ∀ k, IntervalIntegrable (fun s ↦ P i k * centeredPattern (u s) u_star k)
      MeasureTheory.volume t₀ (t₀ + T) := fun k ↦ (hint_c k).const_mul (P i k)
  have hint_proj : IntervalIntegrable
      (fun s ↦ patternProjection B (centeredPattern (u s) u_star) i)
      MeasureTheory.volume t₀ (t₀ + T) := by
    have hfn : (fun s ↦ patternProjection B (centeredPattern (u s) u_star) i) =
        ∑ k, fun s ↦ P i k * centeredPattern (u s) u_star k := by
      ext s
      rw [hproj_eq, Matrix.mulVec, dotProduct, Finset.sum_apply]
    rw [hfn]
    exact IntervalIntegrable.sum Finset.univ fun k _ ↦ hint_term k
  calc
    reconstructedPattern B (timeAveragePattern u t₀ T) u_star i
        = (P *ᵥ centeredPattern (timeAveragePattern u t₀ T) u_star) i + u_star := by
      rw [reconstructedPattern_apply, hproj_eq]
    _ = (∑ k, P i k * (T⁻¹ * ∫ s in t₀..(t₀ + T), centeredPattern (u s) u_star k)) + u_star := by
      simp only [Matrix.mulVec, dotProduct, hcent]
    _ = T⁻¹ * (∑ k, ∫ s in t₀..(t₀ + T), P i k * centeredPattern (u s) u_star k) + u_star := by
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
      ring
    _ = T⁻¹ * (∫ s in t₀..(t₀ + T), ∑ k, P i k * centeredPattern (u s) u_star k) +
          T⁻¹ * (∫ _ in t₀..(t₀ + T), u_star) := by
      rw [← intervalIntegral_finset_sum Finset.univ fun k _ ↦ hint_term k,
        intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hT, one_mul]
    _ = T⁻¹ * ((∫ s in t₀..(t₀ + T),
          patternProjection B (centeredPattern (u s) u_star) i) +
          ∫ _ in t₀..(t₀ + T), u_star) := by
      simp_rw [hproj_eq, Matrix.mulVec, dotProduct]
      ring
    _ = timeAveragePattern (fun s ↦ reconstructedPattern B (u s) u_star) t₀ T i := by
      rw [timeAveragePattern_apply]
      simp_rw [reconstructedPattern_apply]
      rw [intervalIntegral.integral_add hint_proj intervalIntegrable_const]

end ReconstructionAndTimeAverage

end

end Papers.arxiv_2305_12930
