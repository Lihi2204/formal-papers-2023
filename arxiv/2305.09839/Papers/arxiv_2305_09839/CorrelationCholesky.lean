module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Luís Peixoto Considera, Simon
   Thalabard, "Spontaneous stochasticity in the presence of intermittency", arXiv:2305.09839
   (v2), https://arxiv.org/abs/2305.09839. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Spatial Correlation Kernel and Two-Particle Cholesky Factorization

Formalizes the spatial two-point correlation kernel $C^{(\xi)}(r)$, the $2 \times 2$
two-particle correlation matrix $C_2(\xi, r)$, and its explicit lower-triangular Cholesky
factor $L(\xi, r)$ used to reformulate two-tracer advection in 1D multifractal Kraichnan flows
as an interacting two-particle stochastic differential equation under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_09839.correlationKernel`: the piecewise power-law and logarithmic
  correlation kernel $C^{(\xi)}(r)$ for $\xi \ge 0$ and $r > 0$.
- `Papers.arxiv_2305_09839.correlationKernel_nonneg`,
  `Papers.arxiv_2305_09839.correlationKernel_antitoneOn`, and
  `Papers.arxiv_2305_09839.correlationKernel_convexOn_Ioc`: nonnegativity, monotonicity on
  $(0, \infty)$, and Yaglom/Pólya convexity on $(0, 1]$ for $0 < \xi \le 1$.
- `Papers.arxiv_2305_09839.twoPointCorrelationMatrix`: the $2 \times 2$ correlation matrix
  $C_2(\xi, r)$ with unit diagonal and off-diagonal entry $1 - r^\xi$.
- `Papers.arxiv_2305_09839.twoPointCorrelationMatrix_det`,
  `Papers.arxiv_2305_09839.twoPointCorrelationMatrix_posSemidef`, and
  `Papers.arxiv_2305_09839.twoPointCorrelationMatrix_posDef`: determinant formula
  $r^\xi(2 - r^\xi)$, positive semidefiniteness for $0 \le r \le 1$, and positive definiteness
  for $0 < r \le 1$.
- `Papers.arxiv_2305_09839.choleskyFactor`: the explicit $2 \times 2$ lower-triangular
  Cholesky factor $L(\xi, r)$.
- `Papers.arxiv_2305_09839.choleskyFactor_mul_transpose`,
  `Papers.arxiv_2305_09839.choleskyFactor_unique`, and
  `Papers.arxiv_2305_09839.twoParticle_increment_cov_norm_sq`: verification that
  $L(\xi, r) L(\xi, r)^T = C_2(\xi, r)$, uniqueness among lower-triangular factors with
  positive diagonal, and the pair-separation increment variance
  $\|L(\xi, r)^T (-1, 1)^T\|^2 = 2 r^\xi$.

## Source correspondence

- Source: `main.tex` (`arXiv:2305.09839v2`), Eqs. (1), (6), (9)
  (labels `eq:correlation`, `eq:piecewise`, `eq:randompotentials`) and surrounding discussion.
-/

public section

namespace Papers.arxiv_2305_09839

open Matrix

/-! ### Piecewise Spatial Correlation Kernel -/

/-- Spatial two-point correlation kernel $C^{(\xi)}(r)$ from Eqs. (1) and (6):
$C^{(\xi)}(r) = (1 - r^\xi)\mathbf{1}_{r < 1}$ for $\xi > 0$,
$C^{(0)}(r) = \log(1 / r)\mathbf{1}_{r < 1}$ for $\xi = 0$, and $0$ for $r \ge 1$. -/
@[expose] noncomputable def correlationKernel (ξ r : ℝ) : ℝ :=
  if r < 1 then (if ξ = 0 then Real.log (1 / r) else 1 - r ^ ξ) else 0

/-- Defining equation for `correlationKernel`. -/
theorem correlationKernel_def (ξ r : ℝ) :
    correlationKernel ξ r =
      if r < 1 then (if ξ = 0 then Real.log (1 / r) else 1 - r ^ ξ) else 0 := by
  rfl

/-- At scales $r \ge 1$, the spatial correlation kernel vanishes. -/
@[simp]
theorem correlationKernel_of_one_le {ξ r : ℝ} (hr : 1 ≤ r) :
    correlationKernel ξ r = 0 := by
  simp [correlationKernel_def, not_lt.mpr hr]

/-- For Hurst exponent $\xi > 0$ and separation $r < 1$, $C^{(\xi)}(r) = 1 - r^\xi$. -/
@[simp]
theorem correlationKernel_of_pos_of_lt_one {ξ r : ℝ} (hξ : 0 < ξ) (hr : r < 1) :
    correlationKernel ξ r = 1 - r ^ ξ := by
  simp [correlationKernel_def, hr, hξ.ne']

/-- For $\xi = 0$ and separation $r < 1$, $C^{(0)}(r) = \log(1 / r)$. -/
theorem correlationKernel_zero_of_lt_one {r : ℝ} (hr : r < 1) :
    correlationKernel 0 r = Real.log (1 / r) := by
  simp [correlationKernel_def, hr]

/-- Nonnegativity of $C^{(\xi)}(r)$ for all $\xi \ge 0$ and $r > 0$. -/
theorem correlationKernel_nonneg {ξ r : ℝ} (hξ : 0 ≤ ξ) (hr : 0 < r) :
    0 ≤ correlationKernel ξ r := by
  by_cases hr₁ : r < 1
  · by_cases hξ₀ : ξ = 0
    · subst hξ₀
      rw [correlationKernel_zero_of_lt_one hr₁]
      exact Real.log_nonneg (one_le_one_div hr hr₁.le)
    · have hξpos : 0 < ξ := lt_of_le_of_ne hξ (Ne.symm hξ₀)
      rw [correlationKernel_of_pos_of_lt_one hξpos hr₁]
      have hpow : r ^ ξ ≤ 1 := Real.rpow_le_one hr.le hr₁.le hξ
      linarith
  · rw [correlationKernel_of_one_le (not_lt.mp hr₁)]

/-- Antitonicity (nonincreasing decay) of $r \mapsto C^{(\xi)}(r)$ on $(0, \infty)$ for
all $\xi \ge 0$. -/
theorem correlationKernel_antitoneOn {ξ : ℝ} (hξ : 0 ≤ ξ) :
    AntitoneOn (correlationKernel ξ) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  by_cases hr₂_lt : r₂ < 1
  · have hr₁_lt : r₁ < 1 := lt_of_le_of_lt hr₁₂ hr₂_lt
    by_cases hξ₀ : ξ = 0
    · subst hξ₀
      rw [correlationKernel_zero_of_lt_one hr₂_lt, correlationKernel_zero_of_lt_one hr₁_lt]
      exact Real.log_le_log (one_div_pos.mpr hr₂) (one_div_le_one_div_of_le hr₁ hr₁₂)
    · have hξpos : 0 < ξ := lt_of_le_of_ne hξ (Ne.symm hξ₀)
      rw [correlationKernel_of_pos_of_lt_one hξpos hr₂_lt,
        correlationKernel_of_pos_of_lt_one hξpos hr₁_lt]
      have hpow : r₁ ^ ξ ≤ r₂ ^ ξ := Real.rpow_le_rpow (le_of_lt hr₁) hr₁₂ hξ
      linarith
  · rw [correlationKernel_of_one_le (not_lt.mp hr₂_lt)]
    exact correlationKernel_nonneg hξ hr₁

/-- Yaglom/Pólya convexity condition: for $0 < \xi \le 1$, $r \mapsto C^{(\xi)}(r)$ is convex
on $(0, 1]$, guaranteeing that $C^{(\xi)}(|x - y|)$ defines a valid positive definite spatial
covariance kernel on $\mathbb{R}$. -/
theorem correlationKernel_convexOn_Ioc {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1) :
    ConvexOn ℝ (Set.Ioc 0 1) (correlationKernel ξ) := by
  have hconc : ConcaveOn ℝ (Set.Ici 0) (fun r : ℝ ↦ r ^ ξ) :=
    Real.concaveOn_rpow hξ₀.le hξ₁
  have heq : ∀ r ∈ Set.Ioc (0 : ℝ) 1, correlationKernel ξ r = 1 - r ^ ξ := by
    intro r hr
    rcases lt_or_eq_of_le hr.2 with hr_lt | rfl
    · exact correlationKernel_of_pos_of_lt_one hξ₀ hr_lt
    · simp
  refine ⟨convex_Ioc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  rw [heq x hx, heq y hy, heq (a * x + b * y) (convex_Ioc 0 1 hx hy ha hb hab)]
  have hxy : a * x ^ ξ + b * y ^ ξ ≤ (a * x + b * y) ^ ξ := by
    simpa only [smul_eq_mul] using hconc.2 (le_of_lt hx.1) (le_of_lt hy.1) ha hb hab
  have h1 : a * (1 - x ^ ξ) + b * (1 - y ^ ξ) = (a + b) - (a * x ^ ξ + b * y ^ ξ) := by ring
  rw [h1, hab]
  linarith

/-! ### Two-Particle Correlation Matrix -/

/-- The $2 \times 2$ spatial correlation matrix $C_2(\xi, r)$ for two particles at separation
$r \in [0, 1]$, with unit diagonal and off-diagonal entry $1 - r^\xi$. -/
@[expose] noncomputable def twoPointCorrelationMatrix (ξ r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else 1 - r ^ ξ

/-- Defining equation for `twoPointCorrelationMatrix`. -/
theorem twoPointCorrelationMatrix_def (ξ r : ℝ) :
    twoPointCorrelationMatrix ξ r =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else 1 - r ^ ξ := by
  rfl

/-- Relation between `twoPointCorrelationMatrix` and `correlationKernel` for $0 < \xi$ and
$r \le 1$: `twoPointCorrelationMatrix ξ r i j = correlationKernel ξ (if i = j then 0 else r)`. -/
theorem twoPointCorrelationMatrix_eq_correlationKernel {ξ r : ℝ} (hξ : 0 < ξ) (hr : r ≤ 1)
    (i j : Fin 2) :
    twoPointCorrelationMatrix ξ r i j = correlationKernel ξ (if i = j then 0 else r) := by
  rcases eq_or_ne i j with rfl | hij
  · simp [twoPointCorrelationMatrix_def, correlationKernel_of_pos_of_lt_one hξ zero_lt_one,
      hξ.ne']
  · simp only [twoPointCorrelationMatrix_def, Matrix.of_apply, hij, ↓reduceIte]
    rcases lt_or_eq_of_le hr with hr_lt | rfl
    · rw [correlationKernel_of_pos_of_lt_one hξ hr_lt]
    · simp

/-- Top-left entry of `twoPointCorrelationMatrix`. -/
@[simp]
theorem twoPointCorrelationMatrix_zero_zero (ξ r : ℝ) :
    twoPointCorrelationMatrix ξ r 0 0 = 1 := by
  simp [twoPointCorrelationMatrix_def]

/-- Top-right entry of `twoPointCorrelationMatrix`. -/
@[simp]
theorem twoPointCorrelationMatrix_zero_one (ξ r : ℝ) :
    twoPointCorrelationMatrix ξ r 0 1 = 1 - r ^ ξ := by
  simp [twoPointCorrelationMatrix_def]

/-- Bottom-left entry of `twoPointCorrelationMatrix`. -/
@[simp]
theorem twoPointCorrelationMatrix_one_zero (ξ r : ℝ) :
    twoPointCorrelationMatrix ξ r 1 0 = 1 - r ^ ξ := by
  simp [twoPointCorrelationMatrix_def]

/-- Bottom-right entry of `twoPointCorrelationMatrix`. -/
@[simp]
theorem twoPointCorrelationMatrix_one_one (ξ r : ℝ) :
    twoPointCorrelationMatrix ξ r 1 1 = 1 := by
  simp [twoPointCorrelationMatrix_def]

/-- Symmetry of the $2 \times 2$ correlation matrix $C_2(\xi, r)$. -/
theorem twoPointCorrelationMatrix_isSymm (ξ r : ℝ) :
    (twoPointCorrelationMatrix ξ r).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Determinant formula $\det C_2(\xi, r) = r^\xi (2 - r^\xi)$. -/
theorem twoPointCorrelationMatrix_det (ξ r : ℝ) :
    (twoPointCorrelationMatrix ξ r).det = r ^ ξ * (2 - r ^ ξ) := by
  rw [Matrix.det_fin_two]
  simp only [twoPointCorrelationMatrix_zero_zero, twoPointCorrelationMatrix_zero_one,
    twoPointCorrelationMatrix_one_zero, twoPointCorrelationMatrix_one_one]
  ring

/-! ### Explicit Cholesky Factor -/

/-- Explicit lower-triangular Cholesky factor $L(\xi, r)$ from Eq. (9) (`eq:randompotentials`):
$$L(\xi, r) = \begin{pmatrix} 1 & 0 \\ 1 - r^\xi & \sqrt{1 - (1 - r^\xi)^2} \end{pmatrix}.$$ -/
@[expose] noncomputable def choleskyFactor (ξ r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 1 - r ^ ξ
    | 1, 1 => Real.sqrt (1 - (1 - r ^ ξ) ^ 2)

/-- Defining equation for `choleskyFactor`. -/
theorem choleskyFactor_def (ξ r : ℝ) :
    choleskyFactor ξ r =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => 0
        | 1, 0 => 1 - r ^ ξ
        | 1, 1 => Real.sqrt (1 - (1 - r ^ ξ) ^ 2) := by
  rfl

/-- Top-left entry of `choleskyFactor`. -/
@[simp]
theorem choleskyFactor_zero_zero (ξ r : ℝ) :
    choleskyFactor ξ r 0 0 = 1 := by
  simp [choleskyFactor_def]

/-- Top-right entry of `choleskyFactor`. -/
@[simp]
theorem choleskyFactor_zero_one (ξ r : ℝ) :
    choleskyFactor ξ r 0 1 = 0 := by
  simp [choleskyFactor_def]

/-- Bottom-left entry of `choleskyFactor`. -/
@[simp]
theorem choleskyFactor_one_zero (ξ r : ℝ) :
    choleskyFactor ξ r 1 0 = 1 - r ^ ξ := by
  simp [choleskyFactor_def]

/-- Bottom-right entry of `choleskyFactor`. -/
@[simp]
theorem choleskyFactor_one_one (ξ r : ℝ) :
    choleskyFactor ξ r 1 1 = Real.sqrt (1 - (1 - r ^ ξ) ^ 2) := by
  simp [choleskyFactor_def]

/-- `choleskyFactor ξ r` is lower triangular for all $\xi, r \in \mathbb{R}$. -/
theorem choleskyFactor_isLowerTriangular (ξ r : ℝ) :
    Matrix.IsLowerTriangular (choleskyFactor ξ r) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · cases lt_irrefl _ hij
  · exact choleskyFactor_zero_one ξ r
  · exact absurd hij (by decide)
  · cases lt_irrefl _ hij

/-- The diagonal entries of `choleskyFactor ξ r` are always nonnegative. -/
theorem choleskyFactor_diag_nonneg (ξ r : ℝ) (i : Fin 2) :
    0 ≤ choleskyFactor ξ r i i := by
  fin_cases i
  · dsimp
    rw [choleskyFactor_zero_zero]
    exact zero_le_one
  · dsimp
    rw [choleskyFactor_one_one]
    exact Real.sqrt_nonneg _

private lemma one_sub_one_sub_rpow_sq_pos {ξ r : ℝ} (hξ : 0 < ξ) (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    0 < 1 - (1 - r ^ ξ) ^ 2 := by
  have hp₀ : 0 < r ^ ξ := Real.rpow_pos_of_pos hr₀ ξ
  have hp₁ : r ^ ξ ≤ 1 := Real.rpow_le_one hr₀.le hr₁ hξ.le
  have hfac : 1 - (1 - r ^ ξ) ^ 2 = r ^ ξ * (2 - r ^ ξ) := by ring
  rw [hfac]
  exact mul_pos hp₀ (by linarith)

private lemma one_sub_one_sub_rpow_sq_nonneg {ξ r : ℝ} (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    0 ≤ 1 - (1 - r ^ ξ) ^ 2 := by
  have hp₀ : 0 ≤ r ^ ξ := Real.rpow_nonneg hr₀ ξ
  have hp₁ : r ^ ξ ≤ 1 := Real.rpow_le_one hr₀ hr₁ hξ.le
  have hfac : 1 - (1 - r ^ ξ) ^ 2 = r ^ ξ * (2 - r ^ ξ) := by ring
  rw [hfac]
  exact mul_nonneg hp₀ (by linarith)

/-- For $\xi > 0$ and $0 < r \le 1$, the diagonal entries of `choleskyFactor ξ r` are strictly
positive. -/
theorem choleskyFactor_diag_pos {ξ r : ℝ} (hξ : 0 < ξ) (hr₀ : 0 < r) (hr₁ : r ≤ 1) (i : Fin 2) :
    0 < choleskyFactor ξ r i i := by
  fin_cases i
  · dsimp
    rw [choleskyFactor_zero_zero]
    exact zero_lt_one
  · dsimp
    rw [choleskyFactor_one_one, Real.sqrt_pos]
    exact one_sub_one_sub_rpow_sq_pos hξ hr₀ hr₁

/-- Cholesky factorization identity $L(\xi, r) L(\xi, r)^T = C_2(\xi, r)$ for $\xi > 0$ and
$0 \le r \le 1$. -/
theorem choleskyFactor_mul_transpose {ξ r : ℝ} (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    choleskyFactor ξ r * (choleskyFactor ξ r)ᵀ = twoPointCorrelationMatrix ξ r := by
  have hsq : Real.sqrt (1 - (1 - r ^ ξ) ^ 2) * Real.sqrt (1 - (1 - r ^ ξ) ^ 2) =
      1 - (1 - r ^ ξ) ^ 2 :=
    Real.mul_self_sqrt (one_sub_one_sub_rpow_sq_nonneg hξ hr₀ hr₁)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hsq]
  ring

/-- Positive semidefiniteness of $C_2(\xi, r)$ for $\xi > 0$ and $0 \le r \le 1$. -/
theorem twoPointCorrelationMatrix_posSemidef {ξ r : ℝ}
    (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    (twoPointCorrelationMatrix ξ r).PosSemidef := by
  rw [← choleskyFactor_mul_transpose hξ hr₀ hr₁]
  simpa [conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (choleskyFactor ξ r)

/-- Positive definiteness of $C_2(\xi, r)$ for $\xi > 0$ and $0 < r \le 1$. -/
theorem twoPointCorrelationMatrix_posDef {ξ r : ℝ}
    (hξ : 0 < ξ) (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    (twoPointCorrelationMatrix ξ r).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (twoPointCorrelationMatrix_isSymm ξ r)) ?_
  intro x hx
  have hrad : 0 < 1 - (1 - r ^ ξ) ^ 2 := one_sub_one_sub_rpow_sq_pos hξ hr₀ hr₁
  have hquad : star x ⬝ᵥ ((twoPointCorrelationMatrix ξ r) *ᵥ x) =
      (x 0 + (1 - r ^ ξ) * x 1) ^ 2 + (1 - (1 - r ^ ξ) ^ 2) * x 1 ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    ring
  rw [hquad]
  by_cases hx₁ : x 1 = 0
  · have hx₀ : x 0 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i <;> simp [h0, hx₁]
    rw [hx₁]
    have hpos : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx₀
    nlinarith
  · have hpos₁ : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx₁
    have hnonneg₀ : 0 ≤ (x 0 + (1 - r ^ ξ) * x 1) ^ 2 := sq_nonneg _
    nlinarith

/-- Uniqueness of the Cholesky factor: any lower-triangular matrix $M$ with strictly positive
diagonal satisfying $M M^T = C_2(\xi, r)$ equals `choleskyFactor ξ r`. -/
theorem choleskyFactor_unique {ξ r : ℝ} (hξ : 0 < ξ) (hr₀ : 0 < r) (hr₁ : r ≤ 1)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hL : Matrix.IsLowerTriangular M) (hdiag : ∀ i, 0 < M i i)
    (hM : M * Mᵀ = twoPointCorrelationMatrix ξ r) :
    M = choleskyFactor ξ r := by
  have hrad_pos : 0 < 1 - (1 - r ^ ξ) ^ 2 := one_sub_one_sub_rpow_sq_pos hξ hr₀ hr₁
  have h01 : M 0 1 = 0 := hL (by decide : (0 : Fin 2) < 1)
  have he00 : M 0 0 * M 0 0 + M 0 1 * M 0 1 = 1 := by
    have h := congr_fun (congr_fun hM 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h00 : M 0 0 = 1 := by
    have hd0 : 0 < M 0 0 := hdiag 0
    nlinarith
  have he10 : M 1 0 * M 0 0 + M 1 1 * M 0 1 = 1 - r ^ ξ := by
    have h := congr_fun (congr_fun hM 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h10 : M 1 0 = 1 - r ^ ξ := by
    rw [h00, h01] at he10
    linarith
  have he11 : M 1 0 * M 1 0 + M 1 1 * M 1 1 = 1 := by
    have h := congr_fun (congr_fun hM 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h11_sq : M 1 1 ^ 2 = 1 - (1 - r ^ ξ) ^ 2 := by
    rw [h10] at he11
    linarith [sq (M 1 1), sq (1 - r ^ ξ)]
  have h11_sq_pos : 0 < M 1 1 ^ 2 := h11_sq.symm ▸ hrad_pos
  have h11 : M 1 1 = Real.sqrt (1 - (1 - r ^ ξ) ^ 2) := by
    have hdiag1 : 0 ≤ M 1 1 := by
      have : 0 < M 1 1 := hdiag 1
      linarith [h11_sq_pos]
    rw [← h11_sq]
    exact (Real.sqrt_sq hdiag1).symm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

/-- Pair-separation increment covariance norm squared: for the difference vector
$d = (-1, 1)^T$, $\|L(\xi, r)^T d\|^2 = 2 r^\xi$ for all $\xi > 0$ and $0 \le r \le 1$. -/
theorem twoParticle_increment_cov_norm_sq {ξ r : ℝ} (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    let d : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
    dotProduct ((choleskyFactor ξ r)ᵀ.mulVec d) ((choleskyFactor ξ r)ᵀ.mulVec d) =
      2 * r ^ ξ := by
  intro d
  have hsq : Real.sqrt (1 - (1 - r ^ ξ) ^ 2) * Real.sqrt (1 - (1 - r ^ ξ) ^ 2) =
      1 - (1 - r ^ ξ) ^ 2 :=
    Real.mul_self_sqrt (one_sub_one_sub_rpow_sq_nonneg hξ hr₀ hr₁)
  simp only [d, dotProduct, mulVec, transpose_apply, Fin.sum_univ_two, Fin.isValue,
    ↓reduceIte, one_ne_zero, choleskyFactor_zero_zero, choleskyFactor_one_zero,
    choleskyFactor_zero_one, choleskyFactor_one_one]
  linarith

end Papers.arxiv_2305_09839

end
