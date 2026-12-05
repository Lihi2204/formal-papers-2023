module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Biljana Vojvodić, Nebojša Djurić, and
Vladimir Vladičić, "On recovering Dirac operators with two delays", arXiv:2308.08439 (v1),
https://arxiv.org/abs/2308.08439. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
# Core Definitions for Dirac Operators with Two Constant Delays

This module defines (under standard Lean axioms) the foundational matrices, potential predicate,
boundary value problems, Volterra delay operators, fundamental solutions, characteristic functions,
correlation kernels, delay-plane regions, and non-uniqueness potential families for the inverse
spectral theory of Dirac-type functional-differential systems with two constant delays on $[0, \pi]$
studied in `arXiv:2308.08439v1`.

## Main declarations

* **Matrices, fundamental free vector, and parity sign**:
  `diracMatrixB`, `diracPotentialMatrix`, `diracMatrixR`, `diracMatrixS`, `initialVec`,
  `diracFreeSol`, `paritySign`, together with determinant, unit, inverse, and conjugation
  identities including `diracPotentialMatrix_mul_inv_diracMatrixS` and
  `inv_diracMatrixS_mul_diracPotentialMatrix`.
* **Canonical $L^2$ Dirac potential predicate**:
  `potEntry1`, `potEntry2`, `IsDiracPotential`, and constructors `IsDiracPotential.zero` and
  `isDiracPotential_diracPotentialMatrix`.
* **Differential equation, boundary value problem, Volterra operators, and characteristic
  functions**:
  `IsDiracDelaySol`, `IsDiracBVPSol`, `IsDiracBVPEigenvalue`, `volterraDelayOp`, `twoDelayOp`,
  `IsDiracIntegralSol`, `fundamentalSol`, `charFun`.
* **Correlation integrals, integral kernels, and Fourier-type characteristic representations**:
  `alpha1`, `alpha2`, `alpha12PQ`, `alpha12QP`, `kernelK1`, `kernelG1`, `kernelK2`, `kernelG2`,
  `kernelK12`, `kernelK21`, `kernelG12`, `kernelG21`, `kernelK`, `kernelG`, `charIntegral1`,
  `charIntegral2`, `charIntegral`.
* **Inverse recovery auxiliaries, delay-parameter regions, and iso-quadrispectral family**:
  `theta1`, `theta2`, `theta3`, `theta4`, `delayRegionR`, `delayRegionR1`, `delayRegionR2`,
  `delayRegionS`, `delayRegionS1`, `delayRegionS2`, `recoveryA1`, `recoveryA2`, `recoveryB1`,
  `recoveryB2`, `hankelDelayOp`, `familyP2`, `familyQ2`, `familyPotP`, `familyPotQ`.

## Source correspondence

* Section 1 (`\label{sec:int}`, lines 103–149 of `DiracTwoDelays.tex`):
  `diracMatrixB`, `diracPotentialMatrix`, `paritySign`, `potEntry1`, `potEntry2`,
  `IsDiracPotential`, `IsDiracDelaySol`, `IsDiracBVPSol`, `IsDiracBVPEigenvalue`.
* Section 2 (`\label{a015}`, lines 153–285 of `DiracTwoDelays.tex`):
  `diracMatrixR`, `diracMatrixS`, `initialVec`, `diracFreeSol`, `volterraDelayOp`, `twoDelayOp`,
  `IsDiracIntegralSol`, `fundamentalSol`, `charFun`, `alpha1`, `alpha2`, `alpha12PQ`, `alpha12QP`,
  `kernelK1`, `kernelG1`, `kernelK2`, `kernelG2`, `kernelK12`, `kernelK21`, `kernelG12`,
  `kernelG21`, `kernelK`, `kernelG`, `charIntegral1`, `charIntegral2`, `charIntegral`.
* Section 3 (`\label{sec3}`, lines 328–411, 677–729, 815–822 of
  `DiracTwoDelays.tex`):
  `theta1`, `theta2`, `theta3`, `theta4`, `delayRegionR`, `delayRegionR1`, `delayRegionR2`,
  `delayRegionS`, `delayRegionS1`, `delayRegionS2`, `recoveryA1`, `recoveryA2`, `recoveryB1`,
  `recoveryB2`, `hankelDelayOp`, `familyP2`, `familyQ2`, `familyPotP`, `familyPotQ`.

## Formalization Notes

* Formalization notes on minor display-formula typos in `arXiv:2308.08439v1`:
  - In the unnumbered display for $G_2(x)$ (Section 2, line 264), $\alpha_{q_1 q_1}^1(x) +
    \alpha_{q_2 q_q}^2(x)$ is a typographical misprint for $\alpha_{q_1 q_1}^2(x) +
    \alpha_{q_2 q_2}^2(x)$ (written in its intended form in `\eqref{789}`, line 637);
    `kernelG2` uses `alpha2` on both diagonal terms.
  - In the unnumbered display for $B_2(x)$ on $(a_2, \pi - a_2)$ (Section 3, line 404),
    $\alpha_{p_2 p_1}^1(x)$ is a typographical misprint for $\alpha_{p_2 p_2}^1(x)$ (matching line
    392 and `\eqref{789}`, line 637); `recoveryB2` uses `alpha1 p₂ p₂`.
  - In `\eqref{23}` and `\eqref{24}` (Section 3, lines 359–360 and 381–382), $K^0 \mp K^1$ and
    $G^0 \mp G^1$ already carry a factor of $2$ on $A_k$ and $B_k$, so dividing by $2$ yields
    $+ A_k(x - a_1 / 2)$ and $+ B_k(x - a_2 / 2)$ without the extra $\frac{1}{2}$ factor
    (`potEntry1_add_half_eq_recovery`, `potEntry2_add_half_eq_recovery`,
    `potEntry1_second_add_half_eq_recovery`, `potEntry2_second_add_half_eq_recovery`).
  - In Remark 3.1 (line 820), $S_2 = S \setminus S_1$ includes the boundary $a_2 = \pi / 3$ since
    $S$ has $\pi / 3 \le a_2$ and $S_1$ has $2\pi / 5 \le a_2$; `delayRegionS2` is defined as
    `delayRegionS \ delayRegionS1`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2308_08439

/-! ### 1. Matrices, Free Fundamental Vector, and Parity Sign -/

private lemma matrix_fin2_ext {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma vec_fin2_ext {u v : Fin 2 → ℂ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma mul_of_fin2 (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    Matrix.of ![![a₁, b₁], ![c₁, d₁]] * Matrix.of ![![a₂, b₂], ![c₂, d₂]] =
      Matrix.of ![![a₁ * a₂ + b₁ * c₂, a₁ * b₂ + b₁ * d₂],
        ![c₁ * a₂ + d₁ * c₂, c₁ * b₂ + d₁ * d₂]] := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma mulVec_of_fin2 (a b c d u v : ℂ) :
    Matrix.of ![![a, b], ![c, d]] *ᵥ ![u, v] = ![a * u + b * v, c * u + d * v] := by
  refine vec_fin2_ext ?_ ?_ <;> (rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]; simp)

/-- The skew-symmetric $2 \times 2$ Dirac principal-symbol matrix
$B = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$. -/
def diracMatrixB : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![-1, 0]]

theorem diracMatrixB_def : diracMatrixB = Matrix.of ![![0, 1], ![-1, 0]] := by rfl

@[simp, grind =] theorem diracMatrixB_zero_zero : diracMatrixB 0 0 = 0 := by rfl
@[simp, grind =] theorem diracMatrixB_zero_one : diracMatrixB 0 1 = 1 := by rfl
@[simp, grind =] theorem diracMatrixB_one_zero : diracMatrixB 1 0 = -1 := by rfl
@[simp, grind =] theorem diracMatrixB_one_one : diracMatrixB 1 1 = 0 := by rfl

/-- The square of `diracMatrixB` is $-I_2$. -/
@[simp, grind =] theorem diracMatrixB_sq : diracMatrixB * diracMatrixB = -1 := by
  rw [diracMatrixB_def, mul_of_fin2]; refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp

/-- The determinant of `diracMatrixB` is $1$. -/
@[simp, grind =] theorem det_diracMatrixB : diracMatrixB.det = 1 := by simp [Matrix.det_fin_two]

/-- `diracMatrixB` is invertible in the $2 \times 2$ complex matrix ring. -/
theorem isUnit_diracMatrixB : IsUnit diracMatrixB := by rw [Matrix.isUnit_iff_isUnit_det]; simp

@[simp, grind =] theorem inv_diracMatrixB : diracMatrixB⁻¹ = -diracMatrixB := by
  apply Matrix.inv_eq_right_inv; rw [mul_neg, diracMatrixB_sq, neg_neg]
@[simp, grind =] theorem diracMatrixB_mulVec_zero (v : Fin 2 → ℂ) :
    (diracMatrixB *ᵥ v) 0 = v 1 := by
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]; simp
@[simp, grind =] theorem diracMatrixB_mulVec_one (v : Fin 2 → ℂ) :
    (diracMatrixB *ᵥ v) 1 = -v 0 := by
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]; simp

/-- Action of `diracMatrixB` on a two-component complex vector. -/
theorem diracMatrixB_mulVec (v : Fin 2 → ℂ) : diracMatrixB *ᵥ v = ![v 1, -v 0] := by
  exact vec_fin2_ext (diracMatrixB_mulVec_zero v) (diracMatrixB_mulVec_one v)

/-- The symmetric trace-free $2 \times 2$ Dirac potential matrix
$P(x) = \begin{bmatrix} p_1(x) & p_2(x) \\ p_2(x) & -p_1(x) \end{bmatrix}$ associated with scalar
coefficient functions $p_1, p_2 : \mathbb{R} \to \mathbb{C}$. -/
def diracPotentialMatrix (p₁ p₂ : ℝ → ℂ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![p₁ x, p₂ x], ![p₂ x, -p₁ x]]

theorem diracPotentialMatrix_def (p₁ p₂ : ℝ → ℂ) (x : ℝ) :
    diracPotentialMatrix p₁ p₂ x = Matrix.of ![![p₁ x, p₂ x], ![p₂ x, -p₁ x]] := by rfl
@[simp, grind =] theorem diracPotentialMatrix_zero_zero (p₁ p₂ : ℝ → ℂ) (x : ℝ) :
    diracPotentialMatrix p₁ p₂ x 0 0 = p₁ x := by rfl
@[simp, grind =] theorem diracPotentialMatrix_zero_one (p₁ p₂ : ℝ → ℂ) (x : ℝ) :
    diracPotentialMatrix p₁ p₂ x 0 1 = p₂ x := by rfl
@[simp, grind =] theorem diracPotentialMatrix_one_zero (p₁ p₂ : ℝ → ℂ) (x : ℝ) :
    diracPotentialMatrix p₁ p₂ x 1 0 = p₂ x := by rfl
@[simp, grind =] theorem diracPotentialMatrix_one_one (p₁ p₂ : ℝ → ℂ) (x : ℝ) :
    diracPotentialMatrix p₁ p₂ x 1 1 = -p₁ x := by rfl
@[simp, grind =] theorem diracPotentialMatrix_zero : diracPotentialMatrix 0 0 = 0 := by
  funext x; refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp

/-- Pointwise vanishing characterization for `diracPotentialMatrix`. -/
theorem diracPotentialMatrix_eq_zero_iff (p₁ p₂ : ℝ → ℂ) (x : ℝ) :
    diracPotentialMatrix p₁ p₂ x = 0 ↔ p₁ x = 0 ∧ p₂ x = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · simpa using And.intro (congr_arg (fun M ↦ M 0 0) h) (congr_arg (fun M ↦ M 0 1) h)
  · refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp [h1, h2]

/-- Additivity of `diracPotentialMatrix` in the potential entry pairs. -/
theorem diracPotentialMatrix_add (p₁ p₂ q₁ q₂ : ℝ → ℂ) :
    diracPotentialMatrix (p₁ + q₁) (p₂ + q₂) =
      diracPotentialMatrix p₁ p₂ + diracPotentialMatrix q₁ q₂ := by
  funext x; refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp [add_comm]

/-- Negation compatibility of `diracPotentialMatrix`. -/
theorem diracPotentialMatrix_neg (p₁ p₂ : ℝ → ℂ) :
    diracPotentialMatrix (-p₁) (-p₂) = -diracPotentialMatrix p₁ p₂ := by
  funext x; refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp

/-- Subtraction compatibility of `diracPotentialMatrix` in the potential entry pairs. -/
theorem diracPotentialMatrix_sub (p₁ p₂ q₁ q₂ : ℝ → ℂ) :
    diracPotentialMatrix (p₁ - q₁) (p₂ - q₂) =
      diracPotentialMatrix p₁ p₂ - diracPotentialMatrix q₁ q₂ := by
  funext x; refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp [sub_eq_add_neg, add_comm]

/-- Complex scalar-multiplication compatibility of `diracPotentialMatrix`. -/
theorem diracPotentialMatrix_smul (c : ℂ) (p₁ p₂ : ℝ → ℂ) :
    diracPotentialMatrix (c • p₁) (c • p₂) = c • diracPotentialMatrix p₁ p₂ := by
  funext x; refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp

/-- The free fundamental rotation-type $2 \times 2$ matrix
$R(x, \lambda) = \begin{bmatrix} \cos(\lambda x) & -\sin(\lambda x) \\
\sin(\lambda x) & \cos(\lambda x) \end{bmatrix}$. -/
def diracMatrixR (x : ℝ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![Complex.cos (lam * x), -Complex.sin (lam * x)],
    ![Complex.sin (lam * x), Complex.cos (lam * x)]]

theorem diracMatrixR_def (x : ℝ) (lam : ℂ) :
    diracMatrixR x lam = Matrix.of ![![Complex.cos (lam * x), -Complex.sin (lam * x)],
      ![Complex.sin (lam * x), Complex.cos (lam * x)]] := by rfl

@[simp, grind =] theorem diracMatrixR_zero_zero (x : ℝ) (lam : ℂ) :
    diracMatrixR x lam 0 0 = Complex.cos (lam * x) := by rfl
@[simp, grind =] theorem diracMatrixR_zero_one (x : ℝ) (lam : ℂ) :
    diracMatrixR x lam 0 1 = -Complex.sin (lam * x) := by rfl
@[simp, grind =] theorem diracMatrixR_one_zero (x : ℝ) (lam : ℂ) :
    diracMatrixR x lam 1 0 = Complex.sin (lam * x) := by rfl
@[simp, grind =] theorem diracMatrixR_one_one (x : ℝ) (lam : ℂ) :
    diracMatrixR x lam 1 1 = Complex.cos (lam * x) := by rfl

@[simp, grind =] theorem diracMatrixR_zero_left (lam : ℂ) : diracMatrixR 0 lam = 1 := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp

/-- Addition law $R(x + y, \lambda) = R(x, \lambda) R(y, \lambda)$ for `diracMatrixR`. -/
theorem diracMatrixR_add (x y : ℝ) (lam : ℂ) :
    diracMatrixR (x + y) lam = diracMatrixR x lam * diracMatrixR y lam := by
  rw [diracMatrixR_def x lam, diracMatrixR_def y lam, mul_of_fin2]
  have hxy : lam * ↑(x + y) = lam * x + lam * y := by push_cast; ring
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
    simp only [diracMatrixR_zero_zero, diracMatrixR_zero_one, diracMatrixR_one_zero,
      diracMatrixR_one_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hxy, Complex.cos_add, Complex.sin_add] <;> ring

/-- The auxiliary $2 \times 2$ propagator matrix
$S(x, \lambda) = \begin{bmatrix} \sin(\lambda x) & \cos(\lambda x) \\
-\cos(\lambda x) & \sin(\lambda x) \end{bmatrix}$. -/
def diracMatrixS (x : ℝ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![Complex.sin (lam * x), Complex.cos (lam * x)],
    ![-Complex.cos (lam * x), Complex.sin (lam * x)]]

theorem diracMatrixS_def (x : ℝ) (lam : ℂ) :
    diracMatrixS x lam = Matrix.of ![![Complex.sin (lam * x), Complex.cos (lam * x)],
      ![-Complex.cos (lam * x), Complex.sin (lam * x)]] := by rfl
@[simp, grind =] theorem diracMatrixS_zero_zero (x : ℝ) (lam : ℂ) :
    diracMatrixS x lam 0 0 = Complex.sin (lam * x) := by rfl
@[simp, grind =] theorem diracMatrixS_zero_one (x : ℝ) (lam : ℂ) :
    diracMatrixS x lam 0 1 = Complex.cos (lam * x) := by rfl
@[simp, grind =] theorem diracMatrixS_one_zero (x : ℝ) (lam : ℂ) :
    diracMatrixS x lam 1 0 = -Complex.cos (lam * x) := by rfl
@[simp, grind =] theorem diracMatrixS_one_one (x : ℝ) (lam : ℂ) :
    diracMatrixS x lam 1 1 = Complex.sin (lam * x) := by rfl
@[simp, grind =] theorem diracMatrixS_zero_left (lam : ℂ) : diracMatrixS 0 lam = diracMatrixB := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp

/-- The determinant of `diracMatrixR x lam` is $1$. -/
@[simp, grind =]
theorem det_diracMatrixR (x : ℝ) (lam : ℂ) : (diracMatrixR x lam).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [diracMatrixR_zero_zero, diracMatrixR_one_one, diracMatrixR_zero_one,
    diracMatrixR_one_zero]
  linear_combination Complex.cos_sq_add_sin_sq (lam * x)

/-- The determinant of `diracMatrixS x lam` is $1$. -/
@[simp, grind =]
theorem det_diracMatrixS (x : ℝ) (lam : ℂ) : (diracMatrixS x lam).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [diracMatrixS_zero_zero, diracMatrixS_one_one, diracMatrixS_zero_one,
    diracMatrixS_one_zero]
  linear_combination Complex.cos_sq_add_sin_sq (lam * x)

/-- `diracMatrixR x lam` is a unit in `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem isUnit_diracMatrixR (x : ℝ) (lam : ℂ) : IsUnit (diracMatrixR x lam) := by
  rw [Matrix.isUnit_iff_isUnit_det]; simp

/-- `diracMatrixS x lam` is a unit in `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem isUnit_diracMatrixS (x : ℝ) (lam : ℂ) : IsUnit (diracMatrixS x lam) := by
  rw [Matrix.isUnit_iff_isUnit_det]; simp

/-- The matrix inverse of `diracMatrixR x lam` is `diracMatrixR (-x) lam`. -/
theorem inv_diracMatrixR (x : ℝ) (lam : ℂ) :
    (diracMatrixR x lam)⁻¹ = diracMatrixR (-x) lam := by
  apply Matrix.inv_eq_right_inv; rw [← diracMatrixR_add, add_neg_cancel, diracMatrixR_zero_left]

/-- Explicit $2 \times 2$ formula for the inverse of `diracMatrixS x lam`. -/
theorem inv_diracMatrixS (x : ℝ) (lam : ℂ) :
    (diracMatrixS x lam)⁻¹ = Matrix.of ![![Complex.sin (lam * x), -Complex.cos (lam * x)],
      ![Complex.cos (lam * x), Complex.sin (lam * x)]] := by
  apply Matrix.inv_eq_right_inv
  rw [diracMatrixS_def, mul_of_fin2]
  have htrig := Complex.cos_sq_add_sin_sq (lam * x)
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
  · linear_combination htrig
  · ring
  · ring
  · linear_combination htrig

/-- Right multiplication of `diracMatrixR` by `diracMatrixB` gives `diracMatrixS`. -/
theorem diracMatrixR_mul_diracMatrixB (x : ℝ) (lam : ℂ) :
    diracMatrixR x lam * diracMatrixB = diracMatrixS x lam := by
  rw [diracMatrixR_def, diracMatrixB_def, diracMatrixS_def, mul_of_fin2]
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp

/-- Left multiplication of `diracMatrixR` by `diracMatrixB` gives `diracMatrixS`. -/
theorem diracMatrixB_mul_diracMatrixR (x : ℝ) (lam : ℂ) :
    diracMatrixB * diracMatrixR x lam = diracMatrixS x lam := by
  rw [diracMatrixB_def, diracMatrixR_def, diracMatrixS_def, mul_of_fin2]
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp

/-- Symmetry-conjugation identity $P(t) S(u, \lambda)^{-1} = S(u, \lambda) P(t)$ intertwining any
Dirac potential matrix with `diracMatrixS` and its inverse. -/
theorem diracPotentialMatrix_mul_inv_diracMatrixS (p₁ p₂ : ℝ → ℂ) (t u : ℝ) (lam : ℂ) :
    diracPotentialMatrix p₁ p₂ t * (diracMatrixS u lam)⁻¹ =
      diracMatrixS u lam * diracPotentialMatrix p₁ p₂ t := by
  rw [diracPotentialMatrix_def, inv_diracMatrixS, diracMatrixS_def, mul_of_fin2, mul_of_fin2]
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- Dual intertwining identity $S(u, \lambda)^{-1} P(t) = P(t) S(u, \lambda)$. -/
theorem inv_diracMatrixS_mul_diracPotentialMatrix (p₁ p₂ : ℝ → ℂ) (t u : ℝ) (lam : ℂ) :
    (diracMatrixS u lam)⁻¹ * diracPotentialMatrix p₁ p₂ t =
      diracPotentialMatrix p₁ p₂ t * diracMatrixS u lam := by
  rw [inv_diracMatrixS, diracPotentialMatrix_def, diracMatrixS_def, mul_of_fin2, mul_of_fin2]
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- Product identity $S(u, \lambda) S(v, \lambda)^{-1} = R(u - v, \lambda)$. -/
theorem diracMatrixS_mul_inv_diracMatrixS (u v : ℝ) (lam : ℂ) :
    diracMatrixS u lam * (diracMatrixS v lam)⁻¹ = diracMatrixR (u - v) lam := by
  rw [← diracMatrixR_mul_diracMatrixB u lam]
  have hinv : (diracMatrixS v lam)⁻¹ = -diracMatrixB * diracMatrixR (-v) lam := by
    apply Matrix.inv_eq_right_inv
    rw [← diracMatrixR_mul_diracMatrixB v lam]
    calc
      (diracMatrixR v lam * diracMatrixB) * (-diracMatrixB * diracMatrixR (-v) lam)
          = diracMatrixR v lam * (-(diracMatrixB * diracMatrixB)) * diracMatrixR (-v) lam := by
            noncomm_ring
      _ = diracMatrixR v lam * diracMatrixR (-v) lam := by simp [diracMatrixB_sq]
      _ = 1 := by rw [← diracMatrixR_add, add_neg_cancel, diracMatrixR_zero_left]
  calc
    (diracMatrixR u lam * diracMatrixB) * (diracMatrixS v lam)⁻¹
        = (diracMatrixR u lam * diracMatrixB) * (-diracMatrixB * diracMatrixR (-v) lam) := by
          rw [hinv]
    _ = diracMatrixR u lam * (-(diracMatrixB * diracMatrixB)) * diracMatrixR (-v) lam := by
          noncomm_ring
    _ = diracMatrixR u lam * diracMatrixR (-v) lam := by simp [diracMatrixB_sq]
    _ = diracMatrixR (u - v) lam := by rw [← diracMatrixR_add, sub_eq_add_neg]

/-- Canonical initial value vector $\begin{bmatrix} 0 \\ -1 \end{bmatrix}$ at $x = 0$ for the
fundamental Dirac solution. -/
def initialVec : Fin 2 → ℂ := ![0, -1]

theorem initialVec_def : initialVec = ![0, -1] := by rfl

@[simp, grind =] theorem initialVec_zero : initialVec 0 = 0 := by rfl
@[simp, grind =] theorem initialVec_one : initialVec 1 = -1 := by rfl

/-- Unperturbed fundamental Dirac vector $Y_0(x, \lambda) =
\begin{bmatrix} \sin(\lambda x) \\ -\cos(\lambda x) \end{bmatrix}$. -/
def diracFreeSol (x : ℝ) (lam : ℂ) : Fin 2 → ℂ :=
  ![Complex.sin (lam * x), -Complex.cos (lam * x)]

theorem diracFreeSol_def (x : ℝ) (lam : ℂ) :
    diracFreeSol x lam = ![Complex.sin (lam * x), -Complex.cos (lam * x)] := by rfl

@[simp, grind =] theorem diracFreeSol_apply_zero (x : ℝ) (lam : ℂ) :
    diracFreeSol x lam 0 = Complex.sin (lam * x) := by rfl
@[simp, grind =] theorem diracFreeSol_apply_one (x : ℝ) (lam : ℂ) :
    diracFreeSol x lam 1 = -Complex.cos (lam * x) := by rfl

/-- `diracMatrixR x lam` applied to `initialVec` produces `diracFreeSol x lam`. -/
theorem diracMatrixR_mulVec_initialVec (x : ℝ) (lam : ℂ) :
    diracMatrixR x lam *ᵥ initialVec = diracFreeSol x lam := by
  rw [diracMatrixR_def, initialVec_def, diracFreeSol_def, mulVec_of_fin2]
  refine vec_fin2_ext ?_ ?_ <;> simp

/-- At $x = 0$, the free fundamental solution evaluates to `initialVec`. -/
@[simp, grind =]
theorem diracFreeSol_zero (lam : ℂ) : diracFreeSol 0 lam = initialVec := by
  refine vec_fin2_ext ?_ ?_ <;> simp

/-- Propagator action $R(u, \lambda) Y_0(v, \lambda) = Y_0(u + v, \lambda)$. -/
theorem diracMatrixR_mulVec_diracFreeSol (u v : ℝ) (lam : ℂ) :
    diracMatrixR u lam *ᵥ diracFreeSol v lam = diracFreeSol (u + v) lam := by
  rw [← diracMatrixR_mulVec_initialVec v lam, Matrix.mulVec_mulVec, ← diracMatrixR_add,
    diracMatrixR_mulVec_initialVec]

/-- Action of `(diracMatrixS u lam)⁻¹` on `diracFreeSol v lam`. -/
theorem inv_diracMatrixS_mulVec_diracFreeSol (u v : ℝ) (lam : ℂ) :
    (diracMatrixS u lam)⁻¹ *ᵥ diracFreeSol v lam =
      ![Complex.cos (lam * (u - v)), -Complex.sin (lam * (u - v))] := by
  rw [inv_diracMatrixS, diracFreeSol_def, mulVec_of_fin2]
  refine vec_fin2_ext ?_ ?_
  · simp only [Fin.isValue, Matrix.cons_val_zero, mul_sub, Complex.cos_sub]; ring
  · simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, mul_sub, Complex.sin_sub]
    ring

/-- The parity sign $(-1)^m \in \mathbb{C}$ indexed by $m \in \mathrm{Fin}\, 2$. -/
def paritySign (m : Fin 2) : ℂ := (-1 : ℂ) ^ (m : ℕ)

theorem paritySign_def (m : Fin 2) : paritySign m = (-1 : ℂ) ^ (m : ℕ) := by rfl

@[simp, grind =] theorem paritySign_zero : paritySign 0 = 1 := by simp [paritySign]
@[simp, grind =] theorem paritySign_one : paritySign 1 = -1 := by simp [paritySign]

/-- For every $m \in \mathrm{Fin}\, 2$, `paritySign m * paritySign m = 1`. -/
@[simp, grind =]
theorem paritySign_sq (m : Fin 2) : paritySign m * paritySign m = 1 := by fin_cases m <;> simp

theorem paritySign_ne_zero (m : Fin 2) : paritySign m ≠ 0 := by fin_cases m <;> simp

/-! ### 2. Canonical $L^2$ Dirac Potential Predicate -/

/-- The $(0, 0)$ scalar potential entry $p_1(x) = P_{0, 0}(x)$ of a $2 \times 2$ matrix-valued
function $P$. -/
def potEntry1 (P : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x : ℝ) : ℂ := P x 0 0

/-- The $(0, 1)$ scalar potential entry $p_2(x) = P_{0, 1}(x)$ of a $2 \times 2$ matrix-valued
function $P$. -/
def potEntry2 (P : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x : ℝ) : ℂ := P x 0 1

theorem potEntry1_def (P : ℝ → Matrix (Fin 2) (Fin 2) ℂ) : potEntry1 P = fun x ↦ P x 0 0 := by rfl
theorem potEntry2_def (P : ℝ → Matrix (Fin 2) (Fin 2) ℂ) : potEntry2 P = fun x ↦ P x 0 1 := by rfl
theorem potEntry1_apply (P : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x : ℝ) : potEntry1 P x = P x 0 0 := by
  rfl
theorem potEntry2_apply (P : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x : ℝ) : potEntry2 P x = P x 0 1 := by
  rfl

@[simp, grind =] theorem potEntry1_diracPotentialMatrix (p₁ p₂ : ℝ → ℂ) :
    potEntry1 (diracPotentialMatrix p₁ p₂) = p₁ := by rfl
@[simp, grind =] theorem potEntry2_diracPotentialMatrix (p₁ p₂ : ℝ → ℂ) :
    potEntry2 (diracPotentialMatrix p₁ p₂) = p₂ := by rfl
@[simp, grind =] theorem potEntry1_zero : potEntry1 0 = 0 := by rfl
@[simp, grind =] theorem potEntry2_zero : potEntry2 0 = 0 := by rfl

/-- Canonical predicate stating that $P : \mathbb{R} \to M_2(\mathbb{C})$ is a Dirac delay potential
with delay threshold $a \in \mathbb{R}$: on $(0, \pi)$ it has the symmetric trace-free Dirac form
determined by its entries `potEntry1 P` and `potEntry2 P`, both entries belong to
$L^2([0, \pi]; \mathbb{C})$, and $P$ vanishes identically on $(0, a)$. -/
def IsDiracPotential (a : ℝ) (P : ℝ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (∀ x ∈ Set.Ioo 0 Real.pi, P x = diracPotentialMatrix (potEntry1 P) (potEntry2 P) x) ∧
    MeasureTheory.MemLp (potEntry1 P) 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) ∧
    MeasureTheory.MemLp (potEntry2 P) 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) ∧
    ∀ x ∈ Set.Ioo 0 a, P x = 0

/-- Unfolding equivalence for `IsDiracPotential`. -/
theorem isDiracPotential_iff (a : ℝ) (P : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    IsDiracPotential a P ↔
      (∀ x ∈ Set.Ioo 0 Real.pi, P x = diracPotentialMatrix (potEntry1 P) (potEntry2 P) x) ∧
        MeasureTheory.MemLp (potEntry1 P) 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) ∧
        MeasureTheory.MemLp (potEntry2 P) 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) ∧
        ∀ x ∈ Set.Ioo 0 a, P x = 0 := by rfl

/-- On $(0, \pi)$, a Dirac potential agrees with `diracPotentialMatrix` of its top-row entries. -/
theorem IsDiracPotential.eq_diracPotentialMatrix {a : ℝ} {P : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsDiracPotential a P) {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    P x = diracPotentialMatrix (potEntry1 P) (potEntry2 P) x := by exact hP.1 x hx

/-- First scalar potential entry belongs to $L^2([0, \pi])$. -/
theorem IsDiracPotential.memLp_potEntry1 {a : ℝ} {P : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsDiracPotential a P) :
    MeasureTheory.MemLp (potEntry1 P) 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) := by
  exact hP.2.1

/-- Second scalar potential entry belongs to $L^2([0, \pi])$. -/
theorem IsDiracPotential.memLp_potEntry2 {a : ℝ} {P : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsDiracPotential a P) :
    MeasureTheory.MemLp (potEntry2 P) 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) := by
  exact hP.2.2.1

/-- Vanishing of a Dirac potential on the initial delay interval $(0, a)$. -/
theorem IsDiracPotential.eq_zero_of_mem_Ioo {a : ℝ} {P : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsDiracPotential a P) {x : ℝ} (hx : x ∈ Set.Ioo 0 a) : P x = 0 := by exact hP.2.2.2 x hx
theorem IsDiracPotential.potEntry1_eq_zero_of_mem_Ioo {a : ℝ} {P : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsDiracPotential a P) {x : ℝ} (hx : x ∈ Set.Ioo 0 a) : potEntry1 P x = 0 := by
  simp [potEntry1, hP.eq_zero_of_mem_Ioo hx]
theorem IsDiracPotential.potEntry2_eq_zero_of_mem_Ioo {a : ℝ} {P : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsDiracPotential a P) {x : ℝ} (hx : x ∈ Set.Ioo 0 a) : potEntry2 P x = 0 := by
  simp [potEntry2, hP.eq_zero_of_mem_Ioo hx]

/-- First scalar potential entry of a Dirac potential is Bochner-integrable on $[0, \pi]$. -/
theorem IsDiracPotential.integrableOn_potEntry1 {a : ℝ} {P : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsDiracPotential a P) : MeasureTheory.IntegrableOn (potEntry1 P) (Set.Icc 0 Real.pi) :=
  have : Fact (MeasureTheory.volume (Set.Icc (0 : ℝ) Real.pi) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  hP.memLp_potEntry1.integrable one_le_two

/-- Second scalar potential entry of a Dirac potential is Bochner-integrable on $[0, \pi]$. -/
theorem IsDiracPotential.integrableOn_potEntry2 {a : ℝ} {P : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsDiracPotential a P) : MeasureTheory.IntegrableOn (potEntry2 P) (Set.Icc 0 Real.pi) :=
  have : Fact (MeasureTheory.volume (Set.Icc (0 : ℝ) Real.pi) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  hP.memLp_potEntry2.integrable one_le_two

/-- The identically zero matrix function is a Dirac potential for every delay $a \in \mathbb{R}$. -/
@[simp]
theorem IsDiracPotential.zero (a : ℝ) : IsDiracPotential a 0 := by
  refine ⟨fun x _ ↦ by simp, ?_, ?_, fun x _ ↦ rfl⟩ <;> simp

/-- Constructing `IsDiracPotential a (diracPotentialMatrix p₁ p₂)` from $L^2([0, \pi])$ membership
and vanishing of $p_1, p_2$ on $(0, a)$. -/
theorem isDiracPotential_diracPotentialMatrix {a : ℝ} {p₁ p₂ : ℝ → ℂ}
    (hp₁ : MeasureTheory.MemLp p₁ 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)))
    (hp₂ : MeasureTheory.MemLp p₂ 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)))
    (h0 : ∀ x ∈ Set.Ioo 0 a, p₁ x = 0 ∧ p₂ x = 0) :
    IsDiracPotential a (diracPotentialMatrix p₁ p₂) :=
  ⟨fun _ _ ↦ rfl, hp₁, hp₂, fun x hx ↦ (diracPotentialMatrix_eq_zero_iff p₁ p₂ x).mpr (h0 x hx)⟩

/-- Exact characterization of `IsDiracPotential a (diracPotentialMatrix p₁ p₂)`. -/
theorem isDiracPotential_diracPotentialMatrix_iff {a : ℝ} {p₁ p₂ : ℝ → ℂ} :
    IsDiracPotential a (diracPotentialMatrix p₁ p₂) ↔
      MeasureTheory.MemLp p₁ 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) ∧
        MeasureTheory.MemLp p₂ 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) ∧
        ∀ x ∈ Set.Ioo 0 a, p₁ x = 0 ∧ p₂ x = 0 := by
  refine ⟨fun h ↦ ⟨h.memLp_potEntry1, h.memLp_potEntry2, fun x hx ↦ ?_⟩,
    fun ⟨hp₁, hp₂, h0⟩ ↦ isDiracPotential_diracPotentialMatrix hp₁ hp₂ h0⟩
  exact (diracPotentialMatrix_eq_zero_iff p₁ p₂ x).mp (h.eq_zero_of_mem_Ioo hx)

/-! ### 3. Differential Equation, Volterra Delay Operators, Fundamental Solution, and BVP -/

/-- Carathéodory solution predicate on $[0, \pi]$ for the two-delay Dirac system
$B Y'(x) + (-1)^m P(x) Y(x - a_1) + Q(x) Y(x - a_2) = \lambda Y(x)$ a.e. on $(0, \pi)$. -/
def IsDiracDelaySol (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ : ℝ) (m : Fin 2) (lam : ℂ)
    (Y : ℝ → Fin 2 → ℂ) : Prop :=
  AbsolutelyContinuousOnInterval Y 0 Real.pi ∧
    ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi),
      diracMatrixB *ᵥ deriv Y x + paritySign m • (P x *ᵥ Y (x - a₁)) +
        Q x *ᵥ Y (x - a₂) = lam • Y x

/-- Boundary value problem solution predicate for $D_j(P, Q, m)$ (with 0-indexed boundary index
$j \in \mathrm{Fin}\, 2$ corresponding to $y_1(0) = y_{j + 1}(\pi) = 0$). -/
def IsDiracBVPSol (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ : ℝ) (m j : Fin 2) (lam : ℂ)
    (Y : ℝ → Fin 2 → ℂ) : Prop :=
  IsDiracDelaySol P Q a₁ a₂ m lam Y ∧ Y 0 0 = 0 ∧ Y Real.pi j = 0

/-- Spectral eigenvalue predicate for the boundary value problem $D_j(P, Q, m)$: existence of a
solution of `IsDiracBVPSol P Q a₁ a₂ m j lam` that is not identically zero on $[0, \pi]$. -/
def IsDiracBVPEigenvalue (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ : ℝ) (m j : Fin 2)
    (lam : ℂ) : Prop :=
  ∃ Y, IsDiracBVPSol P Q a₁ a₂ m j lam Y ∧ ∃ x ∈ Set.Icc 0 Real.pi, Y x ≠ 0

/-- Single-delay Volterra integral operator
$(\mathcal{V}_{P, a, \lambda} Z)(x) = \int_a^x P(t) S(x - t, \lambda)^{-1} Z(t - a)\,dt$. -/
def volterraDelayOp (P : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a : ℝ) (lam : ℂ)
    (Z : ℝ → Fin 2 → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  ∫ t in a..x, (P t * (diracMatrixS (x - t) lam)⁻¹) *ᵥ Z (t - a)

/-- Combined two-delay Volterra step operator
$(\mathcal{T}_{P, Q, a_1, a_2, m, \lambda} Z)(x) =
(-1)^m (\mathcal{V}_{P, a_1, \lambda} Z)(x) + (\mathcal{V}_{Q, a_2, \lambda} Z)(x)$. -/
def twoDelayOp (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ : ℝ) (m : Fin 2) (lam : ℂ)
    (Z : ℝ → Fin 2 → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  paritySign m • volterraDelayOp P a₁ lam Z x + volterraDelayOp Q a₂ lam Z x

/-- Integral-equation solution predicate on $[0, \pi]$ with initial-value vector
$C \in \mathbb{C}^2$: $Y$ is continuous on $[0, \pi]$ and satisfies
$Y(x) = R(x, \lambda) C + (\mathcal{T} Y)(x)$ for every $x \in [0, \pi]$. -/
def IsDiracIntegralSol (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ : ℝ) (m : Fin 2) (lam : ℂ)
    (C : Fin 2 → ℂ) (Y : ℝ → Fin 2 → ℂ) : Prop :=
  ContinuousOn Y (Set.Icc 0 Real.pi) ∧
    ∀ x ∈ Set.Icc 0 Real.pi, Y x = diracMatrixR x lam *ᵥ C + twoDelayOp P Q a₁ a₂ m lam Y x

/-- Fundamental vector-solution
$Y^m(x, \lambda) = (I + \mathcal{T} + \mathcal{T}^2) Y_0(x, \lambda)$ obtained by two Picard
iterations starting from `diracFreeSol` (exact on $[0, \pi]$ whenever $a_1, a_2 \ge \pi / 3$). -/
def fundamentalSol (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ : ℝ) (m : Fin 2) (lam : ℂ)
    (x : ℝ) : Fin 2 → ℂ :=
  let Y₀ := fun t ↦ diracFreeSol t lam
  Y₀ x + twoDelayOp P Q a₁ a₂ m lam Y₀ x +
    twoDelayOp P Q a₁ a₂ m lam (twoDelayOp P Q a₁ a₂ m lam Y₀) x

/-- Characteristic function $\Delta_j^m(\lambda) = y_j^m(\pi, \lambda)$ of the boundary value
problem $D_j(P, Q, m)$, where $j \in \mathrm{Fin}\, 2$ is the 0-indexed component at $x = \pi$. -/
def charFun (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ : ℝ) (m j : Fin 2) (lam : ℂ) : ℂ :=
  fundamentalSol P Q a₁ a₂ m lam Real.pi j

section SolAPI
variable {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ} {m j : Fin 2} {lam : ℂ}
  {C : Fin 2 → ℂ} {Y : ℝ → Fin 2 → ℂ}

theorem isDiracDelaySol_iff :
    IsDiracDelaySol P Q a₁ a₂ m lam Y ↔
      AbsolutelyContinuousOnInterval Y 0 Real.pi ∧
        ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi),
          diracMatrixB *ᵥ deriv Y x + paritySign m • (P x *ᵥ Y (x - a₁)) +
            Q x *ᵥ Y (x - a₂) = lam • Y x := by rfl

theorem IsDiracDelaySol.absolutelyContinuousOnInterval
    (hY : IsDiracDelaySol P Q a₁ a₂ m lam Y) : AbsolutelyContinuousOnInterval Y 0 Real.pi := by
  exact hY.1

/-- Every Carathéodory solution of the two-delay Dirac system is continuous on $[0, \pi]$. -/
theorem IsDiracDelaySol.continuousOn (hY : IsDiracDelaySol P Q a₁ a₂ m lam Y) :
    ContinuousOn Y (Set.Icc 0 Real.pi) := by
  simpa [Set.uIcc_of_le Real.pi_nonneg] using hY.1.continuousOn

theorem IsDiracDelaySol.ae_eq (hY : IsDiracDelaySol P Q a₁ a₂ m lam Y) :
    ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi),
      diracMatrixB *ᵥ deriv Y x + paritySign m • (P x *ᵥ Y (x - a₁)) +
        Q x *ᵥ Y (x - a₂) = lam • Y x := by exact hY.2

theorem isDiracBVPSol_iff :
    IsDiracBVPSol P Q a₁ a₂ m j lam Y ↔
      IsDiracDelaySol P Q a₁ a₂ m lam Y ∧ Y 0 0 = 0 ∧ Y Real.pi j = 0 := by rfl

theorem IsDiracBVPSol.isDiracDelaySol (hY : IsDiracBVPSol P Q a₁ a₂ m j lam Y) :
    IsDiracDelaySol P Q a₁ a₂ m lam Y := by exact hY.1
theorem IsDiracBVPSol.eval_zero_zero (hY : IsDiracBVPSol P Q a₁ a₂ m j lam Y) : Y 0 0 = 0 := by
  exact hY.2.1
theorem IsDiracBVPSol.eval_pi (hY : IsDiracBVPSol P Q a₁ a₂ m j lam Y) : Y Real.pi j = 0 := by
  exact hY.2.2

theorem isDiracBVPEigenvalue_iff :
    IsDiracBVPEigenvalue P Q a₁ a₂ m j lam ↔
      ∃ Y, IsDiracBVPSol P Q a₁ a₂ m j lam Y ∧ ∃ x ∈ Set.Icc 0 Real.pi, Y x ≠ 0 := by rfl

theorem isDiracIntegralSol_iff :
    IsDiracIntegralSol P Q a₁ a₂ m lam C Y ↔
      ContinuousOn Y (Set.Icc 0 Real.pi) ∧
        ∀ x ∈ Set.Icc 0 Real.pi,
          Y x = diracMatrixR x lam *ᵥ C + twoDelayOp P Q a₁ a₂ m lam Y x := by rfl

theorem IsDiracIntegralSol.continuousOn (hY : IsDiracIntegralSol P Q a₁ a₂ m lam C Y) :
    ContinuousOn Y (Set.Icc 0 Real.pi) := by exact hY.1

theorem IsDiracIntegralSol.eq_of_mem_Icc (hY : IsDiracIntegralSol P Q a₁ a₂ m lam C Y)
    {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    Y x = diracMatrixR x lam *ᵥ C + twoDelayOp P Q a₁ a₂ m lam Y x := by exact hY.2 x hx

end SolAPI

section OpAPI
variable (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a a₁ a₂ : ℝ) (m j : Fin 2) (lam : ℂ)
  (Z : ℝ → Fin 2 → ℂ)

theorem volterraDelayOp_def :
    volterraDelayOp P a lam Z =
      fun x ↦ ∫ t in a..x, (P t * (diracMatrixS (x - t) lam)⁻¹) *ᵥ Z (t - a) := by rfl

theorem volterraDelayOp_apply (x : ℝ) :
    volterraDelayOp P a lam Z x =
      ∫ t in a..x, (P t * (diracMatrixS (x - t) lam)⁻¹) *ᵥ Z (t - a) := by rfl

@[simp, grind =] theorem volterraDelayOp_same : volterraDelayOp P a lam Z a = 0 := by
  simp [volterraDelayOp]
@[simp, grind =] theorem volterraDelayOp_zero_left (x : ℝ) : volterraDelayOp 0 a lam Z x = 0 := by
  simp [volterraDelayOp]
@[simp, grind =] theorem volterraDelayOp_zero_right (x : ℝ) : volterraDelayOp P a lam 0 x = 0 := by
  simp [volterraDelayOp]

theorem twoDelayOp_def :
    twoDelayOp P Q a₁ a₂ m lam Z =
      fun x ↦ paritySign m • volterraDelayOp P a₁ lam Z x + volterraDelayOp Q a₂ lam Z x := by rfl

theorem twoDelayOp_apply (x : ℝ) :
    twoDelayOp P Q a₁ a₂ m lam Z x =
      paritySign m • volterraDelayOp P a₁ lam Z x + volterraDelayOp Q a₂ lam Z x := by rfl

@[simp, grind =] theorem twoDelayOp_zero_potentials (x : ℝ) :
    twoDelayOp 0 0 a₁ a₂ m lam Z x = 0 := by simp [twoDelayOp]
@[simp, grind =] theorem twoDelayOp_zero_right (x : ℝ) :
    twoDelayOp P Q a₁ a₂ m lam 0 x = 0 := by simp [twoDelayOp]

theorem fundamentalSol_def :
    fundamentalSol P Q a₁ a₂ m lam = fun x ↦
      let Y₀ := fun t ↦ diracFreeSol t lam
      Y₀ x + twoDelayOp P Q a₁ a₂ m lam Y₀ x +
        twoDelayOp P Q a₁ a₂ m lam (twoDelayOp P Q a₁ a₂ m lam Y₀) x := by rfl

theorem fundamentalSol_apply (x : ℝ) :
    fundamentalSol P Q a₁ a₂ m lam x =
      diracFreeSol x lam + twoDelayOp P Q a₁ a₂ m lam (fun t ↦ diracFreeSol t lam) x +
        twoDelayOp P Q a₁ a₂ m lam
          (twoDelayOp P Q a₁ a₂ m lam (fun t ↦ diracFreeSol t lam)) x := by rfl

@[simp, grind =] theorem fundamentalSol_zero_potentials (x : ℝ) :
    fundamentalSol 0 0 a₁ a₂ m lam x = diracFreeSol x lam := by simp [fundamentalSol]

theorem charFun_def :
    charFun P Q a₁ a₂ m j = fun lam ↦ fundamentalSol P Q a₁ a₂ m lam Real.pi j := by rfl
theorem charFun_apply :
    charFun P Q a₁ a₂ m j lam = fundamentalSol P Q a₁ a₂ m lam Real.pi j := by rfl
@[simp, grind =] theorem charFun_zero_potentials_zero :
    charFun 0 0 a₁ a₂ m 0 lam = Complex.sin (lam * Real.pi) := by simp [charFun]
@[simp, grind =] theorem charFun_zero_potentials_one :
    charFun 0 0 a₁ a₂ m 1 lam = -Complex.cos (lam * Real.pi) := by simp [charFun]

end OpAPI

/-- When $P$ vanishes on $(0, a)$, `volterraDelayOp P a lam Z` vanishes identically on $[0, a]$. -/
theorem IsDiracPotential.volterraDelayOp_eq_zero_of_mem_Icc
    {a : ℝ} {P : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hP : IsDiracPotential a P)
    (lam : ℂ) (Z : ℝ → Fin 2 → ℂ) {x : ℝ} (hx : x ∈ Set.Icc 0 a) :
    volterraDelayOp P a lam Z x = 0 := by
  rw [volterraDelayOp_apply, intervalIntegral.integral_symm, neg_eq_zero,
    intervalIntegral.integral_of_le hx.2]
  have hae : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Set.Ioc x a → (P t * (diracMatrixS (x - t) lam)⁻¹) *ᵥ Z (t - a) = 0 := by
    have hsingleton : ({a} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume := by
      simp [MeasureTheory.mem_ae_iff]
    filter_upwards [hsingleton] with t ht hmem
    simp [hP.eq_zero_of_mem_Ioo ⟨lt_of_le_of_lt hx.1 hmem.1, lt_of_le_of_ne hmem.2 ht⟩]
  rw [MeasureTheory.setIntegral_congr_ae measurableSet_Ioc (hae.mono fun t ht hmem ↦ ht hmem)]
  simp

/-! ### 4. Correlation Integrals, Kernels, and Characteristic Integral Representations -/

/-- First-delay correlation integral
$\alpha_{f, g}^1(x) = \int_{x + a_1}^\pi f(t) g(t - x)\,dt$. -/
def alpha1 (f g : ℝ → ℂ) (a₁ x : ℝ) : ℂ := ∫ t in (x + a₁)..Real.pi, f t * g (t - x)

/-- Second-delay correlation integral
$\alpha_{f, g}^2(x) = \int_{x + a_2}^\pi f(t) g(t - x)\,dt$. -/
def alpha2 (f g : ℝ → ℂ) (a₂ x : ℝ) : ℂ := ∫ t in (x + a₂)..Real.pi, f t * g (t - x)

/-- Mixed $(P, Q)$-order correlation integral
$\alpha_{f, g}^{12}(x) = \int_{x + (a_1 + a_2)/2}^\pi f(t) g(t - x - (a_1 - a_2)/2)\,dt$. -/
def alpha12PQ (f g : ℝ → ℂ) (a₁ a₂ x : ℝ) : ℂ :=
  ∫ t in (x + (a₁ + a₂) / 2)..Real.pi, f t * g (t - x - (a₁ - a₂) / 2)

/-- Mixed $(Q, P)$-order correlation integral
$\alpha_{f, g}^{21}(x) = \int_{x + (a_1 + a_2)/2}^\pi f(t) g(t - x - (a_2 - a_1)/2)\,dt$. -/
def alpha12QP (f g : ℝ → ℂ) (a₁ a₂ x : ℝ) : ℂ :=
  ∫ t in (x + (a₁ + a₂) / 2)..Real.pi, f t * g (t - x - (a₂ - a₁) / 2)

theorem alpha1_def (f g : ℝ → ℂ) (a₁ x : ℝ) :
    alpha1 f g a₁ x = ∫ t in (x + a₁)..Real.pi, f t * g (t - x) := by rfl
theorem alpha2_def (f g : ℝ → ℂ) (a₂ x : ℝ) :
    alpha2 f g a₂ x = ∫ t in (x + a₂)..Real.pi, f t * g (t - x) := by rfl
theorem alpha2_eq_alpha1 (f g : ℝ → ℂ) (a₂ x : ℝ) : alpha2 f g a₂ x = alpha1 f g a₂ x := by rfl

theorem alpha12PQ_def (f g : ℝ → ℂ) (a₁ a₂ x : ℝ) :
    alpha12PQ f g a₁ a₂ x =
      ∫ t in (x + (a₁ + a₂) / 2)..Real.pi, f t * g (t - x - (a₁ - a₂) / 2) := by rfl

theorem alpha12QP_def (f g : ℝ → ℂ) (a₁ a₂ x : ℝ) :
    alpha12QP f g a₁ a₂ x =
      ∫ t in (x + (a₁ + a₂) / 2)..Real.pi, f t * g (t - x - (a₂ - a₁) / 2) := by rfl

theorem alpha12QP_eq_alpha12PQ_swap (f g : ℝ → ℂ) (a₁ a₂ x : ℝ) :
    alpha12QP f g a₁ a₂ x = alpha12PQ f g a₂ a₁ x := by
  simp only [alpha12QP, alpha12PQ]; rw [add_comm a₁ a₂]

@[simp, grind =] theorem alpha1_zero_left (g : ℝ → ℂ) (a₁ x : ℝ) : alpha1 0 g a₁ x = 0 := by
  simp [alpha1]
@[simp, grind =] theorem alpha1_zero_right (f : ℝ → ℂ) (a₁ x : ℝ) : alpha1 f 0 a₁ x = 0 := by
  simp [alpha1]
@[simp, grind =] theorem alpha2_zero_left (g : ℝ → ℂ) (a₂ x : ℝ) : alpha2 0 g a₂ x = 0 := by
  simp [alpha2]
@[simp, grind =] theorem alpha2_zero_right (f : ℝ → ℂ) (a₂ x : ℝ) : alpha2 f 0 a₂ x = 0 := by
  simp [alpha2]
@[simp, grind =] theorem alpha12PQ_zero_left (g : ℝ → ℂ) (a₁ a₂ x : ℝ) :
    alpha12PQ 0 g a₁ a₂ x = 0 := by simp [alpha12PQ]
@[simp, grind =] theorem alpha12PQ_zero_right (f : ℝ → ℂ) (a₁ a₂ x : ℝ) :
    alpha12PQ f 0 a₁ a₂ x = 0 := by simp [alpha12PQ]
@[simp, grind =] theorem alpha12QP_zero_left (g : ℝ → ℂ) (a₁ a₂ x : ℝ) :
    alpha12QP 0 g a₁ a₂ x = 0 := by simp [alpha12QP]
@[simp, grind =] theorem alpha12QP_zero_right (f : ℝ → ℂ) (a₁ a₂ x : ℝ) :
    alpha12QP f 0 a₁ a₂ x = 0 := by simp [alpha12QP]

/-- First-delay cosine/sine kernel component $K_1^m(x)$ supported on
$(a_1 / 2, \pi - a_1 / 2)$. -/
def kernelK1 (P : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ : ℝ) (m : Fin 2) (x : ℝ) : ℂ :=
  (Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2)).indicator
    (fun y ↦ paritySign m * potEntry1 P (y + a₁ / 2) -
      (Set.Ioo a₁ (Real.pi - a₁)).indicator
        (fun z ↦ alpha1 (potEntry1 P) (potEntry2 P) a₁ z -
          alpha1 (potEntry2 P) (potEntry1 P) a₁ z) y) x

/-- First-delay complementary kernel component $G_1^m(x)$ supported on
$(a_1 / 2, \pi - a_1 / 2)$. -/
def kernelG1 (P : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ : ℝ) (m : Fin 2) (x : ℝ) : ℂ :=
  (Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2)).indicator
    (fun y ↦ paritySign m * potEntry2 P (y + a₁ / 2) -
      (Set.Ioo a₁ (Real.pi - a₁)).indicator
        (fun z ↦ alpha1 (potEntry1 P) (potEntry1 P) a₁ z +
          alpha1 (potEntry2 P) (potEntry2 P) a₁ z) y) x

/-- Second-delay kernel component $K_2(x)$ supported on $(a_2 / 2, \pi - a_2 / 2)$. -/
def kernelK2 (Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₂ : ℝ) (x : ℝ) : ℂ :=
  (Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2)).indicator
    (fun y ↦ potEntry1 Q (y + a₂ / 2) -
      (Set.Ioo a₂ (Real.pi - a₂)).indicator
        (fun z ↦ alpha2 (potEntry1 Q) (potEntry2 Q) a₂ z -
          alpha2 (potEntry2 Q) (potEntry1 Q) a₂ z) y) x

/-- Second-delay complementary kernel component $G_2(x)$ supported on
$(a_2 / 2, \pi - a_2 / 2)$. -/
def kernelG2 (Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₂ : ℝ) (x : ℝ) : ℂ :=
  (Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2)).indicator
    (fun y ↦ potEntry2 Q (y + a₂ / 2) -
      (Set.Ioo a₂ (Real.pi - a₂)).indicator
        (fun z ↦ alpha2 (potEntry1 Q) (potEntry1 Q) a₂ z +
          alpha2 (potEntry2 Q) (potEntry2 Q) a₂ z) y) x

/-- Mixed $(P, Q)$ kernel component $K_{12}^m(x)$ supported on
$((a_1 + a_2) / 2, \pi - (a_1 + a_2) / 2)$. -/
def kernelK12 (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ : ℝ) (m : Fin 2) (x : ℝ) : ℂ :=
  (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)).indicator
    (fun y ↦ paritySign m * alpha12PQ (potEntry2 P) (potEntry1 Q) a₁ a₂ y -
      paritySign m * alpha12PQ (potEntry1 P) (potEntry2 Q) a₁ a₂ y) x

/-- Mixed $(Q, P)$ kernel component $K_{21}^m(x)$ supported on
$((a_1 + a_2) / 2, \pi - (a_1 + a_2) / 2)$. -/
def kernelK21 (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ : ℝ) (m : Fin 2) (x : ℝ) : ℂ :=
  (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)).indicator
    (fun y ↦ paritySign m * alpha12QP (potEntry2 Q) (potEntry1 P) a₁ a₂ y -
      paritySign m * alpha12QP (potEntry1 Q) (potEntry2 P) a₁ a₂ y) x

/-- Mixed $(P, Q)$ complementary kernel component $G_{12}^m(x)$ supported on
$((a_1 + a_2) / 2, \pi - (a_1 + a_2) / 2)$. -/
def kernelG12 (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ : ℝ) (m : Fin 2) (x : ℝ) : ℂ :=
  (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)).indicator
    (fun y ↦ -paritySign m * alpha12PQ (potEntry1 P) (potEntry1 Q) a₁ a₂ y -
      paritySign m * alpha12PQ (potEntry2 P) (potEntry2 Q) a₁ a₂ y) x

/-- Mixed $(Q, P)$ complementary kernel component $G_{21}^m(x)$ supported on
$((a_1 + a_2) / 2, \pi - (a_1 + a_2) / 2)$. -/
def kernelG21 (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ : ℝ) (m : Fin 2) (x : ℝ) : ℂ :=
  (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)).indicator
    (fun y ↦ -paritySign m * alpha12QP (potEntry1 Q) (potEntry1 P) a₁ a₂ y -
      paritySign m * alpha12QP (potEntry2 Q) (potEntry2 P) a₁ a₂ y) x

/-- Total characteristic kernel $K^m(x) = K_1^m(x) + K_2(x) + K_{12}^m(x) + K_{21}^m(x)$. -/
def kernelK (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ : ℝ) (m : Fin 2) (x : ℝ) : ℂ :=
  kernelK1 P a₁ m x + kernelK2 Q a₂ x + kernelK12 P Q a₁ a₂ m x + kernelK21 P Q a₁ a₂ m x

/-- Total complementary characteristic kernel
$G^m(x) = G_1^m(x) + G_2(x) + G_{12}^m(x) + G_{21}^m(x)$. -/
def kernelG (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ : ℝ) (m : Fin 2) (x : ℝ) : ℂ :=
  kernelG1 P a₁ m x + kernelG2 Q a₂ x + kernelG12 P Q a₁ a₂ m x + kernelG21 P Q a₁ a₂ m x

section KernelAPI
variable (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ : ℝ) (m : Fin 2)

theorem kernelK1_def (x : ℝ) : kernelK1 P a₁ m x = (Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2)).indicator
    (fun y ↦ paritySign m * potEntry1 P (y + a₁ / 2) - (Set.Ioo a₁ (Real.pi - a₁)).indicator
      (fun z ↦ alpha1 (potEntry1 P) (potEntry2 P) a₁ z -
        alpha1 (potEntry2 P) (potEntry1 P) a₁ z) y) x := by rfl
theorem kernelG1_def (x : ℝ) : kernelG1 P a₁ m x = (Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2)).indicator
    (fun y ↦ paritySign m * potEntry2 P (y + a₁ / 2) - (Set.Ioo a₁ (Real.pi - a₁)).indicator
      (fun z ↦ alpha1 (potEntry1 P) (potEntry1 P) a₁ z +
        alpha1 (potEntry2 P) (potEntry2 P) a₁ z) y) x := by rfl
theorem kernelK2_def (x : ℝ) : kernelK2 Q a₂ x = (Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2)).indicator
    (fun y ↦ potEntry1 Q (y + a₂ / 2) - (Set.Ioo a₂ (Real.pi - a₂)).indicator
      (fun z ↦ alpha2 (potEntry1 Q) (potEntry2 Q) a₂ z -
        alpha2 (potEntry2 Q) (potEntry1 Q) a₂ z) y) x := by rfl
theorem kernelG2_def (x : ℝ) : kernelG2 Q a₂ x = (Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2)).indicator
    (fun y ↦ potEntry2 Q (y + a₂ / 2) - (Set.Ioo a₂ (Real.pi - a₂)).indicator
      (fun z ↦ alpha2 (potEntry1 Q) (potEntry1 Q) a₂ z +
        alpha2 (potEntry2 Q) (potEntry2 Q) a₂ z) y) x := by rfl
theorem kernelK12_def (x : ℝ) : kernelK12 P Q a₁ a₂ m x =
    (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)).indicator
      (fun y ↦ paritySign m * alpha12PQ (potEntry2 P) (potEntry1 Q) a₁ a₂ y -
        paritySign m * alpha12PQ (potEntry1 P) (potEntry2 Q) a₁ a₂ y) x := by rfl
theorem kernelK21_def (x : ℝ) : kernelK21 P Q a₁ a₂ m x =
    (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)).indicator
      (fun y ↦ paritySign m * alpha12QP (potEntry2 Q) (potEntry1 P) a₁ a₂ y -
        paritySign m * alpha12QP (potEntry1 Q) (potEntry2 P) a₁ a₂ y) x := by rfl
theorem kernelG12_def (x : ℝ) : kernelG12 P Q a₁ a₂ m x =
    (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)).indicator
      (fun y ↦ -paritySign m * alpha12PQ (potEntry1 P) (potEntry1 Q) a₁ a₂ y -
        paritySign m * alpha12PQ (potEntry2 P) (potEntry2 Q) a₁ a₂ y) x := by rfl
theorem kernelG21_def (x : ℝ) : kernelG21 P Q a₁ a₂ m x =
    (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)).indicator
      (fun y ↦ -paritySign m * alpha12QP (potEntry1 Q) (potEntry1 P) a₁ a₂ y -
        paritySign m * alpha12QP (potEntry2 Q) (potEntry2 P) a₁ a₂ y) x := by rfl
theorem kernelK_def (x : ℝ) : kernelK P Q a₁ a₂ m x =
    kernelK1 P a₁ m x + kernelK2 Q a₂ x + kernelK12 P Q a₁ a₂ m x + kernelK21 P Q a₁ a₂ m x := by
  rfl
theorem kernelG_def (x : ℝ) : kernelG P Q a₁ a₂ m x =
    kernelG1 P a₁ m x + kernelG2 Q a₂ x + kernelG12 P Q a₁ a₂ m x + kernelG21 P Q a₁ a₂ m x := by
  rfl

theorem kernelK1_of_mem {x : ℝ} (hx : x ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2)) :
    kernelK1 P a₁ m x = paritySign m * potEntry1 P (x + a₁ / 2) -
      (Set.Ioo a₁ (Real.pi - a₁)).indicator (fun z ↦ alpha1 (potEntry1 P) (potEntry2 P) a₁ z -
        alpha1 (potEntry2 P) (potEntry1 P) a₁ z) x := by exact Set.indicator_of_mem hx _
theorem kernelK1_of_notMem {x : ℝ} (hx : x ∉ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2)) :
    kernelK1 P a₁ m x = 0 := by exact Set.indicator_of_notMem hx _
theorem kernelG1_of_mem {x : ℝ} (hx : x ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2)) :
    kernelG1 P a₁ m x = paritySign m * potEntry2 P (x + a₁ / 2) -
      (Set.Ioo a₁ (Real.pi - a₁)).indicator (fun z ↦ alpha1 (potEntry1 P) (potEntry1 P) a₁ z +
        alpha1 (potEntry2 P) (potEntry2 P) a₁ z) x := by exact Set.indicator_of_mem hx _
theorem kernelG1_of_notMem {x : ℝ} (hx : x ∉ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2)) :
    kernelG1 P a₁ m x = 0 := by exact Set.indicator_of_notMem hx _
theorem kernelK2_of_mem {x : ℝ} (hx : x ∈ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2)) :
    kernelK2 Q a₂ x = potEntry1 Q (x + a₂ / 2) -
      (Set.Ioo a₂ (Real.pi - a₂)).indicator (fun z ↦ alpha2 (potEntry1 Q) (potEntry2 Q) a₂ z -
        alpha2 (potEntry2 Q) (potEntry1 Q) a₂ z) x := by exact Set.indicator_of_mem hx _
theorem kernelK2_of_notMem {x : ℝ} (hx : x ∉ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2)) :
    kernelK2 Q a₂ x = 0 := by exact Set.indicator_of_notMem hx _
theorem kernelG2_of_mem {x : ℝ} (hx : x ∈ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2)) :
    kernelG2 Q a₂ x = potEntry2 Q (x + a₂ / 2) -
      (Set.Ioo a₂ (Real.pi - a₂)).indicator (fun z ↦ alpha2 (potEntry1 Q) (potEntry1 Q) a₂ z +
        alpha2 (potEntry2 Q) (potEntry2 Q) a₂ z) x := by exact Set.indicator_of_mem hx _
theorem kernelG2_of_notMem {x : ℝ} (hx : x ∉ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2)) :
    kernelG2 Q a₂ x = 0 := by exact Set.indicator_of_notMem hx _
theorem kernelK12_of_mem {x : ℝ} (hx : x ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)) :
    kernelK12 P Q a₁ a₂ m x = paritySign m * alpha12PQ (potEntry2 P) (potEntry1 Q) a₁ a₂ x -
      paritySign m * alpha12PQ (potEntry1 P) (potEntry2 Q) a₁ a₂ x := by
  exact Set.indicator_of_mem hx _
theorem kernelK12_of_notMem {x : ℝ}
    (hx : x ∉ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)) :
    kernelK12 P Q a₁ a₂ m x = 0 := by exact Set.indicator_of_notMem hx _
theorem kernelK21_of_mem {x : ℝ} (hx : x ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)) :
    kernelK21 P Q a₁ a₂ m x = paritySign m * alpha12QP (potEntry2 Q) (potEntry1 P) a₁ a₂ x -
      paritySign m * alpha12QP (potEntry1 Q) (potEntry2 P) a₁ a₂ x := by
  exact Set.indicator_of_mem hx _
theorem kernelK21_of_notMem {x : ℝ}
    (hx : x ∉ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)) :
    kernelK21 P Q a₁ a₂ m x = 0 := by exact Set.indicator_of_notMem hx _
theorem kernelG12_of_mem {x : ℝ} (hx : x ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)) :
    kernelG12 P Q a₁ a₂ m x = -paritySign m * alpha12PQ (potEntry1 P) (potEntry1 Q) a₁ a₂ x -
      paritySign m * alpha12PQ (potEntry2 P) (potEntry2 Q) a₁ a₂ x := by
  exact Set.indicator_of_mem hx _
theorem kernelG12_of_notMem {x : ℝ}
    (hx : x ∉ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)) :
    kernelG12 P Q a₁ a₂ m x = 0 := by exact Set.indicator_of_notMem hx _
theorem kernelG21_of_mem {x : ℝ} (hx : x ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)) :
    kernelG21 P Q a₁ a₂ m x = -paritySign m * alpha12QP (potEntry1 Q) (potEntry1 P) a₁ a₂ x -
      paritySign m * alpha12QP (potEntry2 Q) (potEntry2 P) a₁ a₂ x := by
  exact Set.indicator_of_mem hx _
theorem kernelG21_of_notMem {x : ℝ}
    (hx : x ∉ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)) :
    kernelG21 P Q a₁ a₂ m x = 0 := by exact Set.indicator_of_notMem hx _
@[simp, grind =] theorem kernelK_zero_potentials (x : ℝ) : kernelK 0 0 a₁ a₂ m x = 0 := by
  simp [kernelK, kernelK1, kernelK2, kernelK12, kernelK21]
@[simp, grind =] theorem kernelG_zero_potentials (x : ℝ) : kernelG 0 0 a₁ a₂ m x = 0 := by
  simp [kernelG, kernelG1, kernelG2, kernelG12, kernelG21]

end KernelAPI

/-- First characteristic integral representation (`j = 0`):
$\sin(\lambda \pi) + \int_b^{\pi - b} K(x) \cos(\lambda(\pi - 2x))\,dx -
\int_b^{\pi - b} G(x) \sin(\lambda(\pi - 2x))\,dx$. -/
def charIntegral1 (K G : ℝ → ℂ) (b : ℝ) (lam : ℂ) : ℂ :=
  Complex.sin (lam * Real.pi) +
    (∫ x in b..(Real.pi - b), K x * Complex.cos (lam * (Real.pi - 2 * x))) -
    ∫ x in b..(Real.pi - b), G x * Complex.sin (lam * (Real.pi - 2 * x))

/-- Second characteristic integral representation (`j = 1`):
$-\cos(\lambda \pi) + \int_b^{\pi - b} K(x) \sin(\lambda(\pi - 2x))\,dx +
\int_b^{\pi - b} G(x) \cos(\lambda(\pi - 2x))\,dx$. -/
def charIntegral2 (K G : ℝ → ℂ) (b : ℝ) (lam : ℂ) : ℂ :=
  -Complex.cos (lam * Real.pi) +
    (∫ x in b..(Real.pi - b), K x * Complex.sin (lam * (Real.pi - 2 * x))) +
    ∫ x in b..(Real.pi - b), G x * Complex.cos (lam * (Real.pi - 2 * x))

/-- Unified characteristic integral representation indexed by $j \in \mathrm{Fin}\, 2$. -/
def charIntegral (K G : ℝ → ℂ) (b : ℝ) (j : Fin 2) : ℂ → ℂ :=
  Fin.cases (charIntegral1 K G b) (fun _ ↦ charIntegral2 K G b) j

theorem charIntegral1_def (K G : ℝ → ℂ) (b : ℝ) (lam : ℂ) :
    charIntegral1 K G b lam = Complex.sin (lam * Real.pi) +
      (∫ x in b..(Real.pi - b), K x * Complex.cos (lam * (Real.pi - 2 * x))) -
      ∫ x in b..(Real.pi - b), G x * Complex.sin (lam * (Real.pi - 2 * x)) := by rfl

theorem charIntegral2_def (K G : ℝ → ℂ) (b : ℝ) (lam : ℂ) :
    charIntegral2 K G b lam = -Complex.cos (lam * Real.pi) +
      (∫ x in b..(Real.pi - b), K x * Complex.sin (lam * (Real.pi - 2 * x))) +
      ∫ x in b..(Real.pi - b), G x * Complex.cos (lam * (Real.pi - 2 * x)) := by rfl

theorem charIntegral_def (K G : ℝ → ℂ) (b : ℝ) (j : Fin 2) :
    charIntegral K G b j = Fin.cases (charIntegral1 K G b) (fun _ ↦ charIntegral2 K G b) j := by
  rfl

@[simp, grind =] theorem charIntegral_zero (K G : ℝ → ℂ) (b : ℝ) :
    charIntegral K G b 0 = charIntegral1 K G b := by rfl
@[simp, grind =] theorem charIntegral_one (K G : ℝ → ℂ) (b : ℝ) :
    charIntegral K G b 1 = charIntegral2 K G b := by rfl
@[simp, grind =] theorem charIntegral1_zero_kernels (b : ℝ) (lam : ℂ) :
    charIntegral1 0 0 b lam = Complex.sin (lam * Real.pi) := by simp [charIntegral1]
@[simp, grind =] theorem charIntegral2_zero_kernels (b : ℝ) (lam : ℂ) :
    charIntegral2 0 0 b lam = -Complex.cos (lam * Real.pi) := by simp [charIntegral2]

/-! ### 5. Auxiliary Recovery Functions, Delay Regions, and Non-Uniqueness Family -/

/-- Even-part combination $\Theta_1(\lambda) = (\Delta_1(\lambda) + \Delta_1(-\lambda)) / 2$
extracting the cosine transform of $K$. -/
def theta1 (Δ₁ : ℂ → ℂ) (lam : ℂ) : ℂ := (Δ₁ lam + Δ₁ (-lam)) / 2

/-- Odd-part combination $\Theta_2(\lambda) = (\Delta_2(\lambda) - \Delta_2(-\lambda)) / 2$
extracting the sine transform of $K$. -/
def theta2 (Δ₂ : ℂ → ℂ) (lam : ℂ) : ℂ := (Δ₂ lam - Δ₂ (-lam)) / 2

/-- Shifted odd-part combination
$\Theta_3(\lambda) = (-\Delta_1(\lambda) + \Delta_1(-\lambda)) / 2 + \sin(\lambda \pi)$
extracting the sine transform of $G$. -/
def theta3 (Δ₁ : ℂ → ℂ) (lam : ℂ) : ℂ :=
  (-Δ₁ lam + Δ₁ (-lam)) / 2 + Complex.sin (lam * Real.pi)

/-- Shifted even-part combination
$\Theta_4(\lambda) = (\Delta_2(\lambda) + \Delta_2(-\lambda)) / 2 + \cos(\lambda \pi)$
extracting the cosine transform of $G$. -/
def theta4 (Δ₂ : ℂ → ℂ) (lam : ℂ) : ℂ :=
  (Δ₂ lam + Δ₂ (-lam)) / 2 + Complex.cos (lam * Real.pi)

theorem theta1_def (Δ₁ : ℂ → ℂ) (lam : ℂ) : theta1 Δ₁ lam = (Δ₁ lam + Δ₁ (-lam)) / 2 := by rfl
theorem theta2_def (Δ₂ : ℂ → ℂ) (lam : ℂ) : theta2 Δ₂ lam = (Δ₂ lam - Δ₂ (-lam)) / 2 := by rfl
theorem theta3_def (Δ₁ : ℂ → ℂ) (lam : ℂ) :
    theta3 Δ₁ lam = (-Δ₁ lam + Δ₁ (-lam)) / 2 + Complex.sin (lam * Real.pi) := by rfl
theorem theta4_def (Δ₂ : ℂ → ℂ) (lam : ℂ) :
    theta4 Δ₂ lam = (Δ₂ lam + Δ₂ (-lam)) / 2 + Complex.cos (lam * Real.pi) := by rfl

/-- `theta1` applied to `charIntegral1 K G b` recovers the cosine integral of $K$. -/
theorem theta1_charIntegral1 (K G : ℝ → ℂ) (b : ℝ) (lam : ℂ) :
    theta1 (charIntegral1 K G b) lam =
      ∫ x in b..(Real.pi - b), K x * Complex.cos (lam * (Real.pi - 2 * x)) := by
  simp only [theta1, charIntegral1, neg_mul, Complex.sin_neg, Complex.cos_neg, mul_neg]
  rw [intervalIntegral.integral_neg]; ring

/-- `theta2` applied to `charIntegral2 K G b` recovers the sine integral of $K$. -/
theorem theta2_charIntegral2 (K G : ℝ → ℂ) (b : ℝ) (lam : ℂ) :
    theta2 (charIntegral2 K G b) lam =
      ∫ x in b..(Real.pi - b), K x * Complex.sin (lam * (Real.pi - 2 * x)) := by
  simp only [theta2, charIntegral2, neg_mul, Complex.sin_neg, Complex.cos_neg, mul_neg]
  rw [intervalIntegral.integral_neg]; ring

/-- `theta3` applied to `charIntegral1 K G b` recovers the sine integral of $G$. -/
theorem theta3_charIntegral1 (K G : ℝ → ℂ) (b : ℝ) (lam : ℂ) :
    theta3 (charIntegral1 K G b) lam =
      ∫ x in b..(Real.pi - b), G x * Complex.sin (lam * (Real.pi - 2 * x)) := by
  simp only [theta3, charIntegral1, neg_mul, Complex.sin_neg, Complex.cos_neg, mul_neg]
  rw [intervalIntegral.integral_neg]; ring

/-- `theta4` applied to `charIntegral2 K G b` recovers the cosine integral of $G$. -/
theorem theta4_charIntegral2 (K G : ℝ → ℂ) (b : ℝ) (lam : ℂ) :
    theta4 (charIntegral2 K G b) lam =
      ∫ x in b..(Real.pi - b), G x * Complex.cos (lam * (Real.pi - 2 * x)) := by
  simp only [theta4, charIntegral2, neg_mul, Complex.sin_neg, Complex.cos_neg, mul_neg]
  rw [intervalIntegral.integral_neg]; ring

/-- Open delay-parameter region
$R = \{(a_1, a_2) \in \mathbb{R}^2 : \pi / 3 < a_1 < 2\pi / 5 \land \pi / 3 < a_2 < \pi \land
a_1 < a_2\}$. -/
def delayRegionR : Set (ℝ × ℝ) :=
  {p | Real.pi / 3 < p.1 ∧ p.1 < 2 * Real.pi / 5 ∧
    Real.pi / 3 < p.2 ∧ p.2 < Real.pi ∧ p.1 < p.2}

/-- Uniqueness subregion
$R_1 = \{(a_1, a_2) \in R : 2\pi / 5 < a_2 \land 2a_1 + a_2 / 2 \ge \pi\}$. -/
def delayRegionR1 : Set (ℝ × ℝ) :=
  {p ∈ delayRegionR | 2 * Real.pi / 5 < p.2 ∧ Real.pi ≤ 2 * p.1 + p.2 / 2}

/-- Non-uniqueness subregion
$R_2 = \{(a_1, a_2) \in R : a_2 < 2\pi / 3 \land 2a_1 + a_2 / 2 < \pi\}$. -/
def delayRegionR2 : Set (ℝ × ℝ) :=
  {p ∈ delayRegionR | p.2 < 2 * Real.pi / 3 ∧ 2 * p.1 + p.2 / 2 < Real.pi}

/-- Complementary delay-order region
$S = \{(a_1, a_2) \in \mathbb{R}^2 : \pi / 3 \le a_2 < a_1 < \pi\}$. -/
def delayRegionS : Set (ℝ × ℝ) := {p | Real.pi / 3 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 < Real.pi}

/-- Uniqueness subregion $S_1 = \{(a_1, a_2) \in S : 2\pi / 5 \le a_2 < a_1\}$. -/
def delayRegionS1 : Set (ℝ × ℝ) := {p ∈ delayRegionS | 2 * Real.pi / 5 ≤ p.2 ∧ p.2 < p.1}

/-- Non-uniqueness subregion $S_2 = S \setminus S_1$. -/
def delayRegionS2 : Set (ℝ × ℝ) := delayRegionS \ delayRegionS1

theorem mem_delayRegionR_iff (p : ℝ × ℝ) : p ∈ delayRegionR ↔
    Real.pi / 3 < p.1 ∧ p.1 < 2 * Real.pi / 5 ∧
      Real.pi / 3 < p.2 ∧ p.2 < Real.pi ∧ p.1 < p.2 := by rfl
theorem mem_delayRegionR1_iff (p : ℝ × ℝ) : p ∈ delayRegionR1 ↔
    p ∈ delayRegionR ∧ 2 * Real.pi / 5 < p.2 ∧ Real.pi ≤ 2 * p.1 + p.2 / 2 := by rfl
theorem mem_delayRegionR2_iff (p : ℝ × ℝ) : p ∈ delayRegionR2 ↔
    p ∈ delayRegionR ∧ p.2 < 2 * Real.pi / 3 ∧ 2 * p.1 + p.2 / 2 < Real.pi := by rfl

/-- Inside `delayRegionR`, membership in `delayRegionR1` is equivalent to
$\pi \le 2a_1 + a_2 / 2$. -/
theorem mem_delayRegionR1_iff_of_mem_delayRegionR {p : ℝ × ℝ} (hp : p ∈ delayRegionR) :
    p ∈ delayRegionR1 ↔ Real.pi ≤ 2 * p.1 + p.2 / 2 := by
  simp only [mem_delayRegionR1_iff, hp, true_and]
  exact ⟨And.right, fun h ↦ ⟨by linarith [hp.2.1], h⟩⟩

/-- Inside `delayRegionR`, membership in `delayRegionR2` is equivalent to
$2a_1 + a_2 / 2 < \pi$. -/
theorem mem_delayRegionR2_iff_of_mem_delayRegionR {p : ℝ × ℝ} (hp : p ∈ delayRegionR) :
    p ∈ delayRegionR2 ↔ 2 * p.1 + p.2 / 2 < Real.pi := by
  simp only [mem_delayRegionR2_iff, hp, true_and]
  exact ⟨And.right, fun h ↦ ⟨by linarith [hp.1], h⟩⟩

/-- Exact set-difference identity $R_2 = R \setminus R_1$. -/
theorem delayRegionR2_eq_sdiff : delayRegionR2 = delayRegionR \ delayRegionR1 := by
  ext p; by_cases hp : p ∈ delayRegionR
  · rw [Set.mem_sdiff, mem_delayRegionR2_iff_of_mem_delayRegionR hp,
      mem_delayRegionR1_iff_of_mem_delayRegionR hp]; simp [hp]
  · simp [mem_delayRegionR2_iff, hp]

/-- Partition identity $R = R_1 \cup R_2$. -/
theorem delayRegionR_eq_union : delayRegionR = delayRegionR1 ∪ delayRegionR2 := by
  ext p; rw [delayRegionR2_eq_sdiff, Set.mem_union, Set.mem_sdiff]
  by_cases hp1 : p ∈ delayRegionR1
  · exact ⟨fun _ ↦ Or.inl hp1, fun _ ↦ hp1.1⟩
  · simp [hp1]

theorem mem_delayRegionS_iff (p : ℝ × ℝ) :
    p ∈ delayRegionS ↔ Real.pi / 3 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 < Real.pi := by rfl
theorem mem_delayRegionS1_iff (p : ℝ × ℝ) :
    p ∈ delayRegionS1 ↔ 2 * Real.pi / 5 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 < Real.pi := by
  simp only [delayRegionS1, mem_delayRegionS_iff]
  exact ⟨fun ⟨⟨_, h2, h3⟩, h4, _⟩ ↦ ⟨h4, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨by linarith [Real.pi_pos], h2, h3⟩, h1, h2⟩⟩
theorem delayRegionS2_def : delayRegionS2 = delayRegionS \ delayRegionS1 := by rfl
theorem mem_delayRegionS2_iff (p : ℝ × ℝ) : p ∈ delayRegionS2 ↔
    Real.pi / 3 ≤ p.2 ∧ p.2 < 2 * Real.pi / 5 ∧ p.2 < p.1 ∧ p.1 < Real.pi := by
  simp only [delayRegionS2, Set.mem_sdiff, mem_delayRegionS_iff, mem_delayRegionS1_iff]
  exact ⟨fun ⟨⟨h1, h2, h3⟩, hn⟩ ↦ ⟨h1, lt_of_not_ge fun hge ↦ hn ⟨hge, h2, h3⟩, h2, h3⟩,
    fun ⟨h1, hlt, h2, h3⟩ ↦ ⟨⟨h1, h2, h3⟩, fun ⟨hge, _, _⟩ ↦ not_le_of_gt hlt hge⟩⟩

/-- Nonemptiness of the uniqueness region `delayRegionR1`. -/
theorem delayRegionR1_nonempty : delayRegionR1.Nonempty := by
  refine ⟨(3 * Real.pi / 8, Real.pi / 2), ?_⟩
  have hpi := Real.pi_pos
  rw [mem_delayRegionR1_iff, mem_delayRegionR_iff]
  exact ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
    by linarith, by linarith⟩

/-- Nonemptiness of the non-uniqueness region `delayRegionR2`. -/
theorem delayRegionR2_nonempty : delayRegionR2.Nonempty := by
  refine ⟨(7 * Real.pi / 20, 2 * Real.pi / 5), ?_⟩
  have hpi := Real.pi_pos
  rw [mem_delayRegionR2_iff, mem_delayRegionR_iff]
  exact ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
    by linarith, by linarith⟩

/-- Nonemptiness of `delayRegionS1`. -/
theorem delayRegionS1_nonempty : delayRegionS1.Nonempty := by
  refine ⟨(Real.pi / 2, 2 * Real.pi / 5), ?_⟩
  have hpi := Real.pi_pos; rw [mem_delayRegionS1_iff]; exact ⟨le_rfl, by linarith, by linarith⟩

/-- Nonemptiness of `delayRegionS2`. -/
theorem delayRegionS2_nonempty : delayRegionS2.Nonempty := by
  refine ⟨(Real.pi / 2, Real.pi / 3), ?_⟩
  have hpi := Real.pi_pos; rw [mem_delayRegionS2_iff]
  exact ⟨le_rfl, by linarith, by linarith, by linarith⟩

/-- Mixed-correlation recovery term $A_1(x)$ supported on
$((a_1 + a_2) / 2, \pi - (a_1 + a_2) / 2)$. -/
def recoveryA1 (p₁ p₂ q₁ q₂ : ℝ → ℂ) (a₁ a₂ x : ℝ) : ℂ :=
  (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)).indicator
    (fun y ↦ -alpha12PQ p₂ q₁ a₁ a₂ y + alpha12PQ p₁ q₂ a₁ a₂ y -
      alpha12QP q₂ p₁ a₁ a₂ y + alpha12QP q₁ p₂ a₁ a₂ y) x

/-- Mixed-correlation recovery term $A_2(x)$ supported on
$((a_1 + a_2) / 2, \pi - (a_1 + a_2) / 2)$. -/
def recoveryA2 (p₁ p₂ q₁ q₂ : ℝ → ℂ) (a₁ a₂ x : ℝ) : ℂ :=
  (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)).indicator
    (fun y ↦ alpha12PQ p₁ q₁ a₁ a₂ y + alpha12PQ p₂ q₂ a₁ a₂ y +
      alpha12QP q₁ p₁ a₁ a₂ y + alpha12QP q₂ p₂ a₁ a₂ y) x

/-- Self-correlation recovery term $B_1(x)$ combining the $(a_1, \pi - a_1)$ and
$(a_2, \pi - a_2)$ correlation differences. -/
def recoveryB1 (p₁ p₂ q₁ q₂ : ℝ → ℂ) (a₁ a₂ x : ℝ) : ℂ :=
  (Set.Ioo a₁ (Real.pi - a₁)).indicator (fun y ↦ alpha1 p₁ p₂ a₁ y - alpha1 p₂ p₁ a₁ y) x +
    (Set.Ioo a₂ (Real.pi - a₂)).indicator (fun y ↦ alpha2 q₁ q₂ a₂ y - alpha2 q₂ q₁ a₂ y) x

/-- Self-correlation recovery term $B_2(x)$ combining the $(a_1, \pi - a_1)$ and
$(a_2, \pi - a_2)$ diagonal correlation sums. -/
def recoveryB2 (p₁ p₂ q₁ q₂ : ℝ → ℂ) (a₁ a₂ x : ℝ) : ℂ :=
  (Set.Ioo a₁ (Real.pi - a₁)).indicator (fun y ↦ alpha1 p₁ p₁ a₁ y + alpha1 p₂ p₂ a₁ y) x +
    (Set.Ioo a₂ (Real.pi - a₂)).indicator (fun y ↦ alpha2 q₁ q₁ a₂ y + alpha2 q₂ q₂ a₂ y) x

section RecoveryAPI
variable (p₁ p₂ q₁ q₂ : ℝ → ℂ)

theorem recoveryA1_def (a₁ a₂ x : ℝ) : recoveryA1 p₁ p₂ q₁ q₂ a₁ a₂ x =
    (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)).indicator
      (fun y ↦ -alpha12PQ p₂ q₁ a₁ a₂ y + alpha12PQ p₁ q₂ a₁ a₂ y -
        alpha12QP q₂ p₁ a₁ a₂ y + alpha12QP q₁ p₂ a₁ a₂ y) x := by rfl
theorem recoveryA2_def (a₁ a₂ x : ℝ) : recoveryA2 p₁ p₂ q₁ q₂ a₁ a₂ x =
    (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)).indicator
      (fun y ↦ alpha12PQ p₁ q₁ a₁ a₂ y + alpha12PQ p₂ q₂ a₁ a₂ y +
        alpha12QP q₁ p₁ a₁ a₂ y + alpha12QP q₂ p₂ a₁ a₂ y) x := by rfl
theorem recoveryB1_def (a₁ a₂ x : ℝ) : recoveryB1 p₁ p₂ q₁ q₂ a₁ a₂ x =
    (Set.Ioo a₁ (Real.pi - a₁)).indicator (fun y ↦ alpha1 p₁ p₂ a₁ y - alpha1 p₂ p₁ a₁ y) x +
      (Set.Ioo a₂ (Real.pi - a₂)).indicator
        (fun y ↦ alpha2 q₁ q₂ a₂ y - alpha2 q₂ q₁ a₂ y) x := by rfl
theorem recoveryB2_def (a₁ a₂ x : ℝ) : recoveryB2 p₁ p₂ q₁ q₂ a₁ a₂ x =
    (Set.Ioo a₁ (Real.pi - a₁)).indicator (fun y ↦ alpha1 p₁ p₁ a₁ y + alpha1 p₂ p₂ a₁ y) x +
      (Set.Ioo a₂ (Real.pi - a₂)).indicator
        (fun y ↦ alpha2 q₁ q₁ a₂ y + alpha2 q₂ q₂ a₂ y) x := by rfl
theorem recoveryA1_of_mem (a₁ a₂ : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)) :
    recoveryA1 p₁ p₂ q₁ q₂ a₁ a₂ x = -alpha12PQ p₂ q₁ a₁ a₂ x + alpha12PQ p₁ q₂ a₁ a₂ x -
      alpha12QP q₂ p₁ a₁ a₂ x + alpha12QP q₁ p₂ a₁ a₂ x := by exact Set.indicator_of_mem hx _
theorem recoveryA1_of_notMem (a₁ a₂ : ℝ) {x : ℝ}
    (hx : x ∉ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)) :
    recoveryA1 p₁ p₂ q₁ q₂ a₁ a₂ x = 0 := by exact Set.indicator_of_notMem hx _
theorem recoveryA2_of_mem (a₁ a₂ : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)) :
    recoveryA2 p₁ p₂ q₁ q₂ a₁ a₂ x = alpha12PQ p₁ q₁ a₁ a₂ x + alpha12PQ p₂ q₂ a₁ a₂ x +
      alpha12QP q₁ p₁ a₁ a₂ x + alpha12QP q₂ p₂ a₁ a₂ x := by exact Set.indicator_of_mem hx _
theorem recoveryA2_of_notMem (a₁ a₂ : ℝ) {x : ℝ}
    (hx : x ∉ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)) :
    recoveryA2 p₁ p₂ q₁ q₂ a₁ a₂ x = 0 := by exact Set.indicator_of_notMem hx _

/-- Evaluation of `recoveryB1` on $(a_1, \pi - a_1) \setminus (a_2, \pi - a_2)$. -/
theorem recoveryB1_of_mem_of_notMem (a₁ a₂ : ℝ) {x : ℝ}
    (hx₁ : x ∈ Set.Ioo a₁ (Real.pi - a₁)) (hx₂ : x ∉ Set.Ioo a₂ (Real.pi - a₂)) :
    recoveryB1 p₁ p₂ q₁ q₂ a₁ a₂ x = alpha1 p₁ p₂ a₁ x - alpha1 p₂ p₁ a₁ x := by
  simp [recoveryB1, Set.indicator_of_mem hx₁, Set.indicator_of_notMem hx₂]

/-- Evaluation of `recoveryB2` on $(a_1, \pi - a_1) \setminus (a_2, \pi - a_2)$. -/
theorem recoveryB2_of_mem_of_notMem (a₁ a₂ : ℝ) {x : ℝ}
    (hx₁ : x ∈ Set.Ioo a₁ (Real.pi - a₁)) (hx₂ : x ∉ Set.Ioo a₂ (Real.pi - a₂)) :
    recoveryB2 p₁ p₂ q₁ q₂ a₁ a₂ x = alpha1 p₁ p₁ a₁ x + alpha1 p₂ p₂ a₁ x := by
  simp [recoveryB2, Set.indicator_of_mem hx₁, Set.indicator_of_notMem hx₂]

/-- Evaluation of `recoveryB1` on the inner interval $(a_2, \pi - a_2)$ when $a_1 \le a_2$. -/
theorem recoveryB1_of_mem_inner {a₁ a₂ x : ℝ} (ha : a₁ ≤ a₂)
    (hx : x ∈ Set.Ioo a₂ (Real.pi - a₂)) :
    recoveryB1 p₁ p₂ q₁ q₂ a₁ a₂ x =
      alpha1 p₁ p₂ a₁ x - alpha1 p₂ p₁ a₁ x + (alpha2 q₁ q₂ a₂ x - alpha2 q₂ q₁ a₂ x) := by
  have hx₁ : x ∈ Set.Ioo a₁ (Real.pi - a₁) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simp [recoveryB1, Set.indicator_of_mem hx₁, Set.indicator_of_mem hx]

/-- Evaluation of `recoveryB2` on the inner interval $(a_2, \pi - a_2)$ when $a_1 \le a_2$. -/
theorem recoveryB2_of_mem_inner {a₁ a₂ x : ℝ} (ha : a₁ ≤ a₂)
    (hx : x ∈ Set.Ioo a₂ (Real.pi - a₂)) :
    recoveryB2 p₁ p₂ q₁ q₂ a₁ a₂ x =
      alpha1 p₁ p₁ a₁ x + alpha1 p₂ p₂ a₁ x + (alpha2 q₁ q₁ a₂ x + alpha2 q₂ q₂ a₂ x) := by
  have hx₁ : x ∈ Set.Ioo a₁ (Real.pi - a₁) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simp [recoveryB2, Set.indicator_of_mem hx₁, Set.indicator_of_mem hx]

/-- Vanishing of `recoveryB1` outside $(a_1, \pi - a_1)$ when $a_1 \le a_2$. -/
theorem recoveryB1_of_notMem {a₁ a₂ x : ℝ} (ha : a₁ ≤ a₂)
    (hx : x ∉ Set.Ioo a₁ (Real.pi - a₁)) : recoveryB1 p₁ p₂ q₁ q₂ a₁ a₂ x = 0 := by
  have hx₂ : x ∉ Set.Ioo a₂ (Real.pi - a₂) := fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
  simp [recoveryB1, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx₂]

/-- Vanishing of `recoveryB2` outside $(a_1, \pi - a_1)$ when $a_1 \le a_2$. -/
theorem recoveryB2_of_notMem {a₁ a₂ x : ℝ} (ha : a₁ ≤ a₂)
    (hx : x ∉ Set.Ioo a₁ (Real.pi - a₁)) : recoveryB2 p₁ p₂ q₁ q₂ a₁ a₂ x = 0 := by
  have hx₂ : x ∉ Set.Ioo a₂ (Real.pi - a₂) := fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
  simp [recoveryB2, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx₂]

end RecoveryAPI

/-- Algebraic recovery of `potEntry1 P (y + a₁ / 2)` from `kernelK` and `recoveryA1` on
$(a_1 / 2, \pi - a_1 / 2)$. -/
theorem potEntry1_add_half_eq_recovery (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ : ℝ) {y : ℝ}
    (hy : y ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2)) :
    potEntry1 P (y + a₁ / 2) =
      (kernelK P Q a₁ a₂ 0 y - kernelK P Q a₁ a₂ 1 y) / 2 +
        recoveryA1 (potEntry1 P) (potEntry2 P) (potEntry1 Q) (potEntry2 Q) a₁ a₂ y := by
  rw [kernelK_def, kernelK_def, kernelK1_of_mem P a₁ 0 hy, kernelK1_of_mem P a₁ 1 hy]
  by_cases hm : y ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)
  · rw [kernelK12_of_mem P Q a₁ a₂ 0 hm, kernelK12_of_mem P Q a₁ a₂ 1 hm,
      kernelK21_of_mem P Q a₁ a₂ 0 hm, kernelK21_of_mem P Q a₁ a₂ 1 hm,
      recoveryA1_of_mem _ _ _ _ a₁ a₂ hm]
    simp only [paritySign_zero, paritySign_one, one_mul, neg_one_mul]; ring
  · rw [kernelK12_of_notMem P Q a₁ a₂ 0 hm, kernelK12_of_notMem P Q a₁ a₂ 1 hm,
      kernelK21_of_notMem P Q a₁ a₂ 0 hm, kernelK21_of_notMem P Q a₁ a₂ 1 hm,
      recoveryA1_of_notMem _ _ _ _ a₁ a₂ hm]
    simp only [paritySign_zero, paritySign_one, one_mul, neg_one_mul]; ring

/-- Algebraic recovery of `potEntry2 P (y + a₁ / 2)` from `kernelG` and `recoveryA2` on
$(a_1 / 2, \pi - a_1 / 2)$. -/
theorem potEntry2_add_half_eq_recovery (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ : ℝ) {y : ℝ}
    (hy : y ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2)) :
    potEntry2 P (y + a₁ / 2) =
      (kernelG P Q a₁ a₂ 0 y - kernelG P Q a₁ a₂ 1 y) / 2 +
        recoveryA2 (potEntry1 P) (potEntry2 P) (potEntry1 Q) (potEntry2 Q) a₁ a₂ y := by
  rw [kernelG_def, kernelG_def, kernelG1_of_mem P a₁ 0 hy, kernelG1_of_mem P a₁ 1 hy]
  by_cases hm : y ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)
  · rw [kernelG12_of_mem P Q a₁ a₂ 0 hm, kernelG12_of_mem P Q a₁ a₂ 1 hm,
      kernelG21_of_mem P Q a₁ a₂ 0 hm, kernelG21_of_mem P Q a₁ a₂ 1 hm,
      recoveryA2_of_mem _ _ _ _ a₁ a₂ hm]
    simp only [paritySign_zero, paritySign_one, one_mul, neg_one_mul, neg_neg]; ring
  · rw [kernelG12_of_notMem P Q a₁ a₂ 0 hm, kernelG12_of_notMem P Q a₁ a₂ 1 hm,
      kernelG21_of_notMem P Q a₁ a₂ 0 hm, kernelG21_of_notMem P Q a₁ a₂ 1 hm,
      recoveryA2_of_notMem _ _ _ _ a₁ a₂ hm]
    simp only [paritySign_zero, paritySign_one, one_mul, neg_one_mul]; ring

private lemma indicator_paritySign_sum_zero (s : Set ℝ) (f g : ℝ → ℂ) (y : ℝ) :
    s.indicator (fun z ↦ paritySign 0 * f z - paritySign 0 * g z) y +
      s.indicator (fun z ↦ paritySign 1 * f z - paritySign 1 * g z) y = 0 := by
  by_cases hy : y ∈ s <;> simp [hy]

private lemma indicator_neg_paritySign_sum_zero (s : Set ℝ) (f g : ℝ → ℂ) (y : ℝ) :
    s.indicator (fun z ↦ -paritySign 0 * f z - paritySign 0 * g z) y +
      s.indicator (fun z ↦ -paritySign 1 * f z - paritySign 1 * g z) y = 0 := by
  by_cases hy : y ∈ s <;> simp [hy]

/-- Algebraic recovery of `potEntry1 Q (y + a₂ / 2)` from `kernelK` and `recoveryB1` on
$(a_2 / 2, \pi - a_2 / 2)$ when $0 \le a_1$. -/
theorem potEntry1_second_add_half_eq_recovery (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {a₁ a₂ y : ℝ}
    (ha₁ : 0 ≤ a₁) (hy : y ∈ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2)) :
    potEntry1 Q (y + a₂ / 2) =
      (kernelK P Q a₁ a₂ 0 y + kernelK P Q a₁ a₂ 1 y) / 2 +
        recoveryB1 (potEntry1 P) (potEntry2 P) (potEntry1 Q) (potEntry2 Q) a₁ a₂ y := by
  have hK1 : (kernelK1 P a₁ 0 y + kernelK1 P a₁ 1 y) / 2 =
      -(Set.Ioo a₁ (Real.pi - a₁)).indicator
        (fun z ↦ alpha1 (potEntry1 P) (potEntry2 P) a₁ z -
          alpha1 (potEntry2 P) (potEntry1 P) a₁ z) y := by
    by_cases hy₁ : y ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2)
    · rw [kernelK1_of_mem P a₁ 0 hy₁, kernelK1_of_mem P a₁ 1 hy₁]
      simp only [paritySign_zero, paritySign_one, one_mul, neg_one_mul]; ring
    · have hnot : y ∉ Set.Ioo a₁ (Real.pi - a₁) := fun h ↦
        hy₁ ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [kernelK1_of_notMem P a₁ 0 hy₁, kernelK1_of_notMem P a₁ 1 hy₁,
        Set.indicator_of_notMem hnot]; ring
  have hK12 := indicator_paritySign_sum_zero (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2))
    (alpha12PQ (potEntry2 P) (potEntry1 Q) a₁ a₂) (alpha12PQ (potEntry1 P) (potEntry2 Q) a₁ a₂) y
  have hK21 := indicator_paritySign_sum_zero (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2))
    (alpha12QP (potEntry2 Q) (potEntry1 P) a₁ a₂) (alpha12QP (potEntry1 Q) (potEntry2 P) a₁ a₂) y
  rw [kernelK_def, kernelK_def, recoveryB1_def, kernelK2_of_mem Q a₂ hy, kernelK12_def,
    kernelK12_def, kernelK21_def, kernelK21_def]
  linear_combination -hK1 - hK12 / 2 - hK21 / 2

/-- Algebraic recovery of `potEntry2 Q (y + a₂ / 2)` from `kernelG` and `recoveryB2` on
$(a_2 / 2, \pi - a_2 / 2)$ when $0 \le a_1$. -/
theorem potEntry2_second_add_half_eq_recovery (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {a₁ a₂ y : ℝ}
    (ha₁ : 0 ≤ a₁) (hy : y ∈ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2)) :
    potEntry2 Q (y + a₂ / 2) =
      (kernelG P Q a₁ a₂ 0 y + kernelG P Q a₁ a₂ 1 y) / 2 +
        recoveryB2 (potEntry1 P) (potEntry2 P) (potEntry1 Q) (potEntry2 Q) a₁ a₂ y := by
  have hG1 : (kernelG1 P a₁ 0 y + kernelG1 P a₁ 1 y) / 2 =
      -(Set.Ioo a₁ (Real.pi - a₁)).indicator
        (fun z ↦ alpha1 (potEntry1 P) (potEntry1 P) a₁ z +
          alpha1 (potEntry2 P) (potEntry2 P) a₁ z) y := by
    by_cases hy₁ : y ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2)
    · rw [kernelG1_of_mem P a₁ 0 hy₁, kernelG1_of_mem P a₁ 1 hy₁]
      simp only [paritySign_zero, paritySign_one, one_mul, neg_one_mul]; ring
    · have hnot : y ∉ Set.Ioo a₁ (Real.pi - a₁) := fun h ↦
        hy₁ ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [kernelG1_of_notMem P a₁ 0 hy₁, kernelG1_of_notMem P a₁ 1 hy₁,
        Set.indicator_of_notMem hnot]; ring
  have hG12 := indicator_neg_paritySign_sum_zero
    (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2))
    (alpha12PQ (potEntry1 P) (potEntry1 Q) a₁ a₂) (alpha12PQ (potEntry2 P) (potEntry2 Q) a₁ a₂) y
  have hG21 := indicator_neg_paritySign_sum_zero
    (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2))
    (alpha12QP (potEntry1 Q) (potEntry1 P) a₁ a₂) (alpha12QP (potEntry2 Q) (potEntry2 P) a₁ a₂) y
  rw [kernelG_def, kernelG_def, recoveryB2_def, kernelG2_of_mem Q a₂ hy, kernelG12_def,
    kernelG12_def, kernelG21_def, kernelG21_def]
  linear_combination -hG1 - hG12 / 2 - hG21 / 2

/-- Hankel-type integral operator
$(M f)(x) = \int_{a_1 + a_2 / 2}^{\pi - x + a_2 / 2} f(t) h(t + x - a_2 / 2)\,dt$
governing the non-uniqueness family when $2a_1 + a_2 / 2 < \pi$. -/
def hankelDelayOp (h : ℝ → ℂ) (a₁ a₂ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in (a₁ + a₂ / 2)..(Real.pi - x + a₂ / 2), f t * h (t + x - a₂ / 2)

theorem hankelDelayOp_def (h : ℝ → ℂ) (a₁ a₂ : ℝ) (f : ℝ → ℂ) :
    hankelDelayOp h a₁ a₂ f =
      fun x ↦ ∫ t in (a₁ + a₂ / 2)..(Real.pi - x + a₂ / 2), f t * h (t + x - a₂ / 2) := by rfl

theorem hankelDelayOp_apply (h : ℝ → ℂ) (a₁ a₂ : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    hankelDelayOp h a₁ a₂ f x =
      ∫ t in (a₁ + a₂ / 2)..(Real.pi - x + a₂ / 2), f t * h (t + x - a₂ / 2) := by rfl

@[simp, grind =] theorem hankelDelayOp_zero_left (a₁ a₂ : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    hankelDelayOp 0 a₁ a₂ f x = 0 := by simp [hankelDelayOp]
@[simp, grind =] theorem hankelDelayOp_zero_right (h : ℝ → ℂ) (a₁ a₂ x : ℝ) :
    hankelDelayOp h a₁ a₂ 0 x = 0 := by simp [hankelDelayOp]

/-- Complex scalar homogeneity of `hankelDelayOp`. -/
theorem hankelDelayOp_smul (h : ℝ → ℂ) (a₁ a₂ : ℝ) (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    hankelDelayOp h a₁ a₂ (c • f) x = c * hankelDelayOp h a₁ a₂ f x := by
  simp only [hankelDelayOp, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact intervalIntegral.integral_const_mul c _

/-- Scalar off-diagonal potential function $p_2^\beta(x)$ in the iso-quadrispectral family, equal
to $\beta e_1(x)$ on $(a_1 + a_2 / 2, \pi - a_1)$, $h(x)$ on $(2a_1 + a_2 / 2, \pi)$, and $0$
elsewhere. -/
def familyP2 (h e₁ : ℝ → ℂ) (a₁ a₂ : ℝ) (β : ℂ) (x : ℝ) : ℂ :=
  (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)).indicator (fun y ↦ β * e₁ y) x +
    (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi).indicator h x

/-- Scalar off-diagonal potential function $q_2^\beta(x)$ in the iso-quadrispectral family, equal
to $\beta e_1(x)$ on $(a_1 + a_2 / 2, \pi - a_1)$ and $0$ elsewhere. -/
def familyQ2 (e₁ : ℝ → ℂ) (a₁ a₂ : ℝ) (β : ℂ) (x : ℝ) : ℂ :=
  (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)).indicator (fun y ↦ β * e₁ y) x

/-- First matrix potential $P_\beta(x) = \begin{bmatrix} 0 & p_2^\beta(x) \\ p_2^\beta(x) & 0
\end{bmatrix}$ in the iso-quadrispectral family. -/
def familyPotP (h e₁ : ℝ → ℂ) (a₁ a₂ : ℝ) (β : ℂ) : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
  diracPotentialMatrix 0 (familyP2 h e₁ a₁ a₂ β)

/-- Second matrix potential $Q_\beta(x) = \begin{bmatrix} 0 & q_2^\beta(x) \\ q_2^\beta(x) & 0
\end{bmatrix}$ in the iso-quadrispectral family. -/
def familyPotQ (e₁ : ℝ → ℂ) (a₁ a₂ : ℝ) (β : ℂ) : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
  diracPotentialMatrix 0 (familyQ2 e₁ a₁ a₂ β)

section FamilyAPI
variable (h e₁ : ℝ → ℂ) (a₁ a₂ : ℝ) (β : ℂ)

theorem familyP2_def (x : ℝ) :
    familyP2 h e₁ a₁ a₂ β x =
      (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)).indicator (fun y ↦ β * e₁ y) x +
        (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi).indicator h x := by rfl

theorem familyQ2_def (x : ℝ) :
    familyQ2 e₁ a₁ a₂ β x =
      (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)).indicator (fun y ↦ β * e₁ y) x := by rfl

theorem familyPotP_def : familyPotP h e₁ a₁ a₂ β = diracPotentialMatrix 0 (familyP2 h e₁ a₁ a₂ β) :=
  by rfl
theorem familyPotQ_def : familyPotQ e₁ a₁ a₂ β = diracPotentialMatrix 0 (familyQ2 e₁ a₁ a₂ β) := by
  rfl

@[simp, grind =] theorem potEntry1_familyPotP : potEntry1 (familyPotP h e₁ a₁ a₂ β) = 0 := by rfl
@[simp, grind =] theorem potEntry2_familyPotP :
    potEntry2 (familyPotP h e₁ a₁ a₂ β) = familyP2 h e₁ a₁ a₂ β := by rfl
@[simp, grind =] theorem potEntry1_familyPotQ : potEntry1 (familyPotQ e₁ a₁ a₂ β) = 0 := by rfl
@[simp, grind =] theorem potEntry2_familyPotQ :
    potEntry2 (familyPotQ e₁ a₁ a₂ β) = familyQ2 e₁ a₁ a₂ β := by rfl

end FamilyAPI

/-- Evaluation of `familyP2` on $(a_1 + a_2 / 2, \pi - a_1)$ when
$\pi - a_1 \le 2a_1 + a_2 / 2$. -/
theorem familyP2_of_mem_mid (h e₁ : ℝ → ℂ) {a₁ a₂ x : ℝ} (β : ℂ)
    (hsep : Real.pi - a₁ ≤ 2 * a₁ + a₂ / 2)
    (hx : x ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)) :
    familyP2 h e₁ a₁ a₂ β x = β * e₁ x := by
  have hx₂ : x ∉ Set.Ioo (2 * a₁ + a₂ / 2) Real.pi := fun hm ↦ by linarith [hx.2, hm.1]
  simp [familyP2, Set.indicator_of_mem hx, Set.indicator_of_notMem hx₂]

/-- Evaluation of `familyP2` on $(2a_1 + a_2 / 2, \pi)$ when
$\pi - a_1 \le 2a_1 + a_2 / 2$. -/
theorem familyP2_of_mem_tail (h e₁ : ℝ → ℂ) {a₁ a₂ x : ℝ} (β : ℂ)
    (hsep : Real.pi - a₁ ≤ 2 * a₁ + a₂ / 2)
    (hx : x ∈ Set.Ioo (2 * a₁ + a₂ / 2) Real.pi) :
    familyP2 h e₁ a₁ a₂ β x = h x := by
  have hx₁ : x ∉ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁) := fun hm ↦ by linarith [hm.2, hx.1]
  simp [familyP2, Set.indicator_of_notMem hx₁, Set.indicator_of_mem hx]

theorem familyP2_of_notMem (h e₁ : ℝ → ℂ) {a₁ a₂ x : ℝ} (β : ℂ)
    (hx₁ : x ∉ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))
    (hx₂ : x ∉ Set.Ioo (2 * a₁ + a₂ / 2) Real.pi) :
    familyP2 h e₁ a₁ a₂ β x = 0 := by
  simp [familyP2, Set.indicator_of_notMem hx₁, Set.indicator_of_notMem hx₂]

theorem familyQ2_of_mem (e₁ : ℝ → ℂ) {a₁ a₂ x : ℝ} (β : ℂ)
    (hx : x ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)) :
    familyQ2 e₁ a₁ a₂ β x = β * e₁ x := by exact Set.indicator_of_mem hx _

theorem familyQ2_of_notMem (e₁ : ℝ → ℂ) {a₁ a₂ x : ℝ} (β : ℂ)
    (hx : x ∉ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)) :
    familyQ2 e₁ a₁ a₂ β x = 0 := by exact Set.indicator_of_notMem hx _

/-- `familyPotP h e₁ a₁ a₂ β` satisfies `IsDiracPotential a₁` whenever $0 \le a_1$, $0 \le a_2$,
and $e_1, h$ belong to $L^2$ on their respective support intervals. -/
theorem isDiracPotential_familyPotP {h e₁ : ℝ → ℂ} {a₁ a₂ : ℝ} (β : ℂ)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (he₁ : MeasureTheory.MemLp e₁ 2
      (MeasureTheory.volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))))
    (hh : MeasureTheory.MemLp h 2
      (MeasureTheory.volume.restrict (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi))) :
    IsDiracPotential a₁ (familyPotP h e₁ a₁ a₂ β) := by
  refine isDiracPotential_diracPotentialMatrix MeasureTheory.MemLp.zero ?_ ?_
  · have h1 : MeasureTheory.MemLp
        ((Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)).indicator (fun y ↦ β * e₁ y)) 2
        MeasureTheory.volume := by
      rw [MeasureTheory.memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
      exact he₁.const_mul β
    have h2 : MeasureTheory.MemLp
        ((Set.Ioo (2 * a₁ + a₂ / 2) Real.pi).indicator h) 2 MeasureTheory.volume := by
      rwa [MeasureTheory.memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
    exact (h1.add h2).mono_measure MeasureTheory.Measure.restrict_le_self
  · intro x hx
    refine ⟨rfl, familyP2_of_notMem h e₁ β ?_ ?_⟩ <;> (intro hm; linarith [hx.2, hm.1])

/-- `familyPotQ e₁ a₁ a₂ β` satisfies `IsDiracPotential a₂` whenever $a_2 \le 2a_1$ and $e_1$
belongs to $L^2(a_1 + a_2 / 2, \pi - a_1)$. -/
theorem isDiracPotential_familyPotQ {e₁ : ℝ → ℂ} {a₁ a₂ : ℝ} (β : ℂ) (ha : a₂ ≤ 2 * a₁)
    (he₁ : MeasureTheory.MemLp e₁ 2
      (MeasureTheory.volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)))) :
    IsDiracPotential a₂ (familyPotQ e₁ a₁ a₂ β) := by
  refine isDiracPotential_diracPotentialMatrix MeasureTheory.MemLp.zero ?_ ?_
  · have h1 : MeasureTheory.MemLp
        ((Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)).indicator (fun y ↦ β * e₁ y)) 2
        MeasureTheory.volume := by
      rw [MeasureTheory.memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
      exact he₁.const_mul β
    exact h1.mono_measure MeasureTheory.Measure.restrict_le_self
  · intro x hx
    refine ⟨rfl, familyQ2_of_notMem e₁ β fun hm ↦ by linarith [hx.2, hm.1]⟩

end Papers.arxiv_2308_08439
