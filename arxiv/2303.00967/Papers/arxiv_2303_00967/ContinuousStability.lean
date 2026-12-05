module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamika P. Kekulthotuwage Don, Kevin
   Burrage, Kate J. Helmstedt, Pamela M. Burrage, "Stability switching in Lotka-Volterra and
   Ricker-type predator-prey systems with arbitrary step size", arXiv:2303.00967 (v1),
   https://arxiv.org/abs/2303.00967v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00967.ModelsAndEquilibria
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Continuous-Time Equilibrium Stability for Ricker-Type and Lotka–Volterra Systems

Linearized eigenvalue computations and nonlinear equilibrium stability classifications for the
continuous-time Ricker-type (`rickerVectorField`) and logistic Lotka–Volterra (`lvVectorField`)
predator–prey ODEs at the three equilibria $E_1 = (0, 0)$, $E_2 = (K, 0)$, and
$E_3 = (c / (\alpha \gamma), (r / \alpha)(1 - c / (K \alpha \gamma)))$.

## Main declarations

* **Extinction equilibrium $E_1$**: `Papers.arxiv_2303_00967.rickerJacobianMat_eq1`,
  `Papers.arxiv_2303_00967.lvJacobianMat_eq1`,
  `Papers.arxiv_2303_00967.isPlanarJacobianEigenvalue_rickerVectorField_eq1_iff`,
  `Papers.arxiv_2303_00967.isPlanarJacobianEigenvalue_lvVectorField_eq1_iff`,
  `Papers.arxiv_2303_00967.not_isLyapunovStable_rickerVectorField_eq1`,
  `Papers.arxiv_2303_00967.not_isLyapunovStable_lvVectorField_eq1`.
* **Predator-free equilibrium $E_2$**: `Papers.arxiv_2303_00967.rickerJacobianMat_eq2`,
  `Papers.arxiv_2303_00967.lvJacobianMat_eq2`,
  `Papers.arxiv_2303_00967.isPlanarJacobianEigenvalue_rickerVectorField_eq2_iff`,
  `Papers.arxiv_2303_00967.isPlanarJacobianEigenvalue_lvVectorField_eq2_iff`,
  `Papers.arxiv_2303_00967.isLocallyAsymptoticallyStable_rickerVectorField_eq2`,
  `Papers.arxiv_2303_00967.isLocallyAsymptoticallyStable_lvVectorField_eq2`,
  `Papers.arxiv_2303_00967.not_isLyapunovStable_rickerVectorField_eq2`,
  `Papers.arxiv_2303_00967.not_isLyapunovStable_lvVectorField_eq2`.
* **Coexistence equilibrium $E_3$**:
  `Papers.arxiv_2303_00967.rickerJacobianMat_eq3_eq_lvJacobianMat_eq3`,
  `Papers.arxiv_2303_00967.isPlanarJacobianEigenvalue_lvVectorField_eq3_iff_quad_eq_zero`,
  `Papers.arxiv_2303_00967.isPlanarJacobianEigenvalue_lvVectorField_eq3_iff_real`,
  `Papers.arxiv_2303_00967.isPlanarJacobianEigenvalue_lvVectorField_eq3_iff_complex`,
  `Papers.arxiv_2303_00967.oscillatoryFrequency_le_threshold`,
  `Papers.arxiv_2303_00967.isLocallyAsymptoticallyStable_rickerVectorField_eq3`,
  `Papers.arxiv_2303_00967.isLocallyAsymptoticallyStable_lvVectorField_eq3`,
  `Papers.arxiv_2303_00967.not_isLyapunovStable_rickerVectorField_eq3`,
  `Papers.arxiv_2303_00967.not_isLyapunovStable_lvVectorField_eq3`.

## Source correspondence

Formalizes the continuous-time Jacobian evaluations, characteristic equations, eigenvalue formulas,
and equilibrium stability classifications in Section 2 (, Equations
, , , ,
) and the continuous-time columns of Table 1 of
`arXiv:2303.00967v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_00967

open PaperLib

section EigenvalueHelpers

private lemma isPlanarJacobianEigenvalue_iff_of_mat_trace_det {W : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {z : ℝ × ℝ} {μ₁ μ₂ : ℂ}
    (hJ : Dynamics.planarJacobianMatrix W z = M)
    (hsum : μ₁ + μ₂ = (M.trace : ℂ)) (hprod : μ₁ * μ₂ = (M.det : ℂ)) (μ : ℂ) :
    Dynamics.IsPlanarJacobianEigenvalue W z μ ↔ μ = μ₁ ∨ μ = μ₂ := by
  rw [Dynamics.isPlanarJacobianEigenvalue_iff_quad_eq_zero,
    Dynamics.planarCharPolyB_apply, Dynamics.planarCharPolyC_apply, hJ]
  have hfac : μ ^ 2 + ((-M.trace : ℝ) : ℂ) * μ + (M.det : ℂ) = (μ - μ₁) * (μ - μ₂) := by
    push_cast
    rw [← hsum, ← hprod]
    ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma isPlanarJacobianEigenvalue_iff_of_mat_real_roots {W : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {z : ℝ × ℝ} {r₁ r₂ : ℝ}
    (hJ : Dynamics.planarJacobianMatrix W z = M)
    (hsum : r₁ + r₂ = M.trace) (hprod : r₁ * r₂ = M.det) (μ : ℂ) :
    Dynamics.IsPlanarJacobianEigenvalue W z μ ↔ μ = (r₁ : ℂ) ∨ μ = (r₂ : ℂ) :=
  isPlanarJacobianEigenvalue_iff_of_mat_trace_det hJ
    (by exact_mod_cast hsum) (by exact_mod_cast hprod) μ

private lemma upperTriangular_trace_det (a b d : ℝ) :
    (Matrix.of ![![a, b], ![0, d]]).trace = a + d ∧
      (Matrix.of ![![a, b], ![0, d]]).det = a * d := by
  constructor
  · simp [Matrix.trace_fin_two]
  · simp [Matrix.det_fin_two]

end EigenvalueHelpers

section ExtinctionEquilibrium

/-- Evaluation of the Ricker-type Jacobian matrix at $E_1 = (0, 0)$. -/
theorem rickerJacobianMat_eq1 (r K α γ c : ℝ) :
    rickerJacobianMat r K α γ c eq1 =
      Matrix.of ![![Real.exp r - 1, 0], ![0, Real.exp (-c) - 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Evaluation of the Lotka–Volterra Jacobian matrix at $E_1 = (0, 0)$. -/
theorem lvJacobianMat_eq1 (r K α γ c : ℝ) :
    lvJacobianMat r K α γ c eq1 = Matrix.of ![![r, 0], ![0, -c]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Trace of the Ricker-type Jacobian matrix at $E_1 = (0, 0)$. -/
theorem trace_rickerJacobianMat_eq1 (r K α γ c : ℝ) :
    (rickerJacobianMat r K α γ c eq1).trace = (Real.exp r - 1) + (Real.exp (-c) - 1) := by
  rw [rickerJacobianMat_eq1]
  exact (upperTriangular_trace_det _ _ _).1

/-- Determinant of the Ricker-type Jacobian matrix at $E_1 = (0, 0)$. -/
theorem det_rickerJacobianMat_eq1 (r K α γ c : ℝ) :
    (rickerJacobianMat r K α γ c eq1).det = (Real.exp r - 1) * (Real.exp (-c) - 1) := by
  rw [rickerJacobianMat_eq1]
  exact (upperTriangular_trace_det _ _ _).2

/-- Trace of the Lotka–Volterra Jacobian matrix at $E_1 = (0, 0)$. -/
theorem trace_lvJacobianMat_eq1 (r K α γ c : ℝ) :
    (lvJacobianMat r K α γ c eq1).trace = r + -c := by
  rw [lvJacobianMat_eq1]
  exact (upperTriangular_trace_det _ _ _).1

/-- Determinant of the Lotka–Volterra Jacobian matrix at $E_1 = (0, 0)$. -/
theorem det_lvJacobianMat_eq1 (r K α γ c : ℝ) :
    (lvJacobianMat r K α γ c eq1).det = r * -c := by
  rw [lvJacobianMat_eq1]
  exact (upperTriangular_trace_det _ _ _).2

/-- For $r > 0$ and $c > 0$, the determinant of the Ricker-type Jacobian at $E_1$ is strictly
negative. -/
theorem det_rickerJacobianMat_eq1_neg {r c : ℝ} (K α γ : ℝ) (hr : 0 < r) (hc : 0 < c) :
    (rickerJacobianMat r K α γ c eq1).det < 0 := by
  rw [det_rickerJacobianMat_eq1]
  have h1 : 0 < Real.exp r - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)
  have h2 : Real.exp (-c) - 1 < 0 := sub_neg.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  exact mul_neg_of_pos_of_neg h1 h2

/-- For $r > 0$ and $c > 0$, the determinant of the Lotka–Volterra Jacobian at $E_1$ is strictly
negative. -/
theorem det_lvJacobianMat_eq1_neg {r c : ℝ} (K α γ : ℝ) (hr : 0 < r) (hc : 0 < c) :
    (lvJacobianMat r K α γ c eq1).det < 0 := by
  rw [det_lvJacobianMat_eq1]
  exact mul_neg_of_pos_of_neg hr (neg_neg_of_pos hc)

/-- Complex Jacobian eigenvalues of the Ricker-type ODE at $E_1 = (0, 0)$ are precisely
$e^r - 1$ and $e^{-c} - 1$. -/
theorem isPlanarJacobianEigenvalue_rickerVectorField_eq1_iff (r K α γ c : ℝ) (μ : ℂ) :
    Dynamics.IsPlanarJacobianEigenvalue (rickerVectorField r K α γ c) eq1 μ ↔
      μ = ((Real.exp r - 1 : ℝ) : ℂ) ∨ μ = ((Real.exp (-c) - 1 : ℝ) : ℂ) :=
  isPlanarJacobianEigenvalue_iff_of_mat_real_roots
    (planarJacobianMatrix_rickerVectorField r K α γ c eq1)
    (trace_rickerJacobianMat_eq1 r K α γ c).symm
    (det_rickerJacobianMat_eq1 r K α γ c).symm μ

/-- Complex Jacobian eigenvalues of the Lotka–Volterra ODE at $E_1 = (0, 0)$ are precisely
$r$ and $-c$. -/
theorem isPlanarJacobianEigenvalue_lvVectorField_eq1_iff (r K α γ c : ℝ) (μ : ℂ) :
    Dynamics.IsPlanarJacobianEigenvalue (lvVectorField r K α γ c) eq1 μ ↔
      μ = (r : ℂ) ∨ μ = ((-c : ℝ) : ℂ) :=
  isPlanarJacobianEigenvalue_iff_of_mat_real_roots
    (planarJacobianMatrix_lvVectorField r K α γ c eq1)
    (trace_lvJacobianMat_eq1 r K α γ c).symm
    (det_lvJacobianMat_eq1 r K α γ c).symm μ

/-- For all $r > 0$ and $c > 0$, the extinction equilibrium $E_1 = (0, 0)$ is a saddle point and
hence not Lyapunov stable for the continuous-time Ricker-type ODE. -/
theorem not_isLyapunovStable_rickerVectorField_eq1 {r K α γ c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ¬ ODE.IsLyapunovStable (rickerVectorField r K α γ c) eq1 :=
  ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    (by ext <;> simp)
    ((contDiff_rickerVectorField r K α γ c).contDiffAt.of_le (by simp))
    (hasFDerivAt_rickerVectorField r K α γ c eq1)
    (det_rickerJacobianMat_eq1_neg K α γ hr hc)

/-- For all $r > 0$ and $c > 0$, the extinction equilibrium $E_1 = (0, 0)$ is a saddle point and
hence not locally asymptotically stable for the continuous-time Ricker-type ODE. -/
theorem not_isLocallyAsymptoticallyStable_rickerVectorField_eq1 {r K α γ c : ℝ}
    (hr : 0 < r) (hc : 0 < c) :
    ¬ ODE.IsLocallyAsymptoticallyStable (rickerVectorField r K α γ c) eq1 :=
  fun h ↦ not_isLyapunovStable_rickerVectorField_eq1 hr hc h.isLyapunovStable

/-- For all $r > 0$ and $c > 0$, the extinction equilibrium $E_1 = (0, 0)$ is a saddle point and
hence not Lyapunov stable for the continuous-time Lotka–Volterra ODE. -/
theorem not_isLyapunovStable_lvVectorField_eq1 {r K α γ c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ¬ ODE.IsLyapunovStable (lvVectorField r K α γ c) eq1 :=
  ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    (by ext <;> simp)
    ((contDiff_lvVectorField r K α γ c).contDiffAt.of_le (by simp))
    (hasFDerivAt_lvVectorField r K α γ c eq1)
    (det_lvJacobianMat_eq1_neg K α γ hr hc)

/-- For all $r > 0$ and $c > 0$, the extinction equilibrium $E_1 = (0, 0)$ is a saddle point and
hence not locally asymptotically stable for the continuous-time Lotka–Volterra ODE. -/
theorem not_isLocallyAsymptoticallyStable_lvVectorField_eq1 {r K α γ c : ℝ}
    (hr : 0 < r) (hc : 0 < c) :
    ¬ ODE.IsLocallyAsymptoticallyStable (lvVectorField r K α γ c) eq1 :=
  fun h ↦ not_isLyapunovStable_lvVectorField_eq1 hr hc h.isLyapunovStable

end ExtinctionEquilibrium

section PredatorFreeEquilibrium

/-- Evaluation of the Ricker-type Jacobian matrix at $E_2 = (K, 0)$. -/
theorem rickerJacobianMat_eq2 {r K α γ c : ℝ} (hK : K ≠ 0) :
    rickerJacobianMat r K α γ c (eq2 K) =
      Matrix.of ![![-r, -K * α], ![0, Real.exp (stabilityThreshold α γ K c) - 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [div_self hK] <;> field_simp

/-- Evaluation of the Lotka–Volterra Jacobian matrix at $E_2 = (K, 0)$. -/
theorem lvJacobianMat_eq2 {r K α γ c : ℝ} (hK : K ≠ 0) :
    lvJacobianMat r K α γ c (eq2 K) =
      Matrix.of ![![-r, -K * α], ![0, stabilityThreshold α γ K c]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [div_self hK] <;> field_simp

/-- Trace of the Ricker-type Jacobian matrix at $E_2 = (K, 0)$. -/
theorem trace_rickerJacobianMat_eq2 {r K α γ c : ℝ} (hK : K ≠ 0) :
    (rickerJacobianMat r K α γ c (eq2 K)).trace =
      -r + (Real.exp (stabilityThreshold α γ K c) - 1) := by
  rw [rickerJacobianMat_eq2 hK]
  exact (upperTriangular_trace_det _ _ _).1

/-- Determinant of the Ricker-type Jacobian matrix at $E_2 = (K, 0)$. -/
theorem det_rickerJacobianMat_eq2 {r K α γ c : ℝ} (hK : K ≠ 0) :
    (rickerJacobianMat r K α γ c (eq2 K)).det =
      -r * (Real.exp (stabilityThreshold α γ K c) - 1) := by
  rw [rickerJacobianMat_eq2 hK]
  exact (upperTriangular_trace_det _ _ _).2

/-- Trace of the Lotka–Volterra Jacobian matrix at $E_2 = (K, 0)$. -/
theorem trace_lvJacobianMat_eq2 {r K α γ c : ℝ} (hK : K ≠ 0) :
    (lvJacobianMat r K α γ c (eq2 K)).trace = -r + stabilityThreshold α γ K c := by
  rw [lvJacobianMat_eq2 hK]
  exact (upperTriangular_trace_det _ _ _).1

/-- Determinant of the Lotka–Volterra Jacobian matrix at $E_2 = (K, 0)$. -/
theorem det_lvJacobianMat_eq2 {r K α γ c : ℝ} (hK : K ≠ 0) :
    (lvJacobianMat r K α γ c (eq2 K)).det = -r * stabilityThreshold α γ K c := by
  rw [lvJacobianMat_eq2 hK]
  exact (upperTriangular_trace_det _ _ _).2

/-- Complex Jacobian eigenvalues of the Ricker-type ODE at $E_2 = (K, 0)$ are precisely
$-r$ and $e^\theta - 1$ where $\theta = \alpha \gamma K - c$. -/
theorem isPlanarJacobianEigenvalue_rickerVectorField_eq2_iff {r K α γ c : ℝ} (hK : K ≠ 0)
    (μ : ℂ) :
    Dynamics.IsPlanarJacobianEigenvalue (rickerVectorField r K α γ c) (eq2 K) μ ↔
      μ = ((-r : ℝ) : ℂ) ∨ μ = ((Real.exp (stabilityThreshold α γ K c) - 1 : ℝ) : ℂ) :=
  isPlanarJacobianEigenvalue_iff_of_mat_real_roots
    (planarJacobianMatrix_rickerVectorField r K α γ c (eq2 K))
    (trace_rickerJacobianMat_eq2 hK).symm
    (det_rickerJacobianMat_eq2 hK).symm μ

/-- Complex Jacobian eigenvalues of the Lotka–Volterra ODE at $E_2 = (K, 0)$ are precisely
$-r$ and $\theta = \alpha \gamma K - c$. -/
theorem isPlanarJacobianEigenvalue_lvVectorField_eq2_iff {r K α γ c : ℝ} (hK : K ≠ 0)
    (μ : ℂ) :
    Dynamics.IsPlanarJacobianEigenvalue (lvVectorField r K α γ c) (eq2 K) μ ↔
      μ = ((-r : ℝ) : ℂ) ∨ μ = ((stabilityThreshold α γ K c : ℝ) : ℂ) :=
  isPlanarJacobianEigenvalue_iff_of_mat_real_roots
    (planarJacobianMatrix_lvVectorField r K α γ c (eq2 K))
    (trace_lvJacobianMat_eq2 hK).symm
    (det_lvJacobianMat_eq2 hK).symm μ

/-- All Jacobian eigenvalues of the Ricker-type ODE at $E_2 = (K, 0)$ have strictly negative real
part if and only if $\theta < 0$. -/
theorem forall_eigenvalue_re_neg_rickerVectorField_eq2_iff {r K α γ c : ℝ}
    (hr : 0 < r) (hK : K ≠ 0) :
    (∀ μ : ℂ, Dynamics.IsPlanarJacobianEigenvalue (rickerVectorField r K α γ c) (eq2 K) μ →
      μ.re < 0) ↔ stabilityThreshold α γ K c < 0 := by
  simp only [isPlanarJacobianEigenvalue_rickerVectorField_eq2_iff hK, forall_eq_or_imp,
    forall_eq, Complex.ofReal_re, neg_lt_zero, hr, true_and, sub_neg, Real.exp_lt_one_iff]

/-- All Jacobian eigenvalues of the Lotka–Volterra ODE at $E_2 = (K, 0)$ have strictly negative
real part if and only if $\theta < 0$. -/
theorem forall_eigenvalue_re_neg_lvVectorField_eq2_iff {r K α γ c : ℝ}
    (hr : 0 < r) (hK : K ≠ 0) :
    (∀ μ : ℂ, Dynamics.IsPlanarJacobianEigenvalue (lvVectorField r K α γ c) (eq2 K) μ →
      μ.re < 0) ↔ stabilityThreshold α γ K c < 0 := by
  simp only [isPlanarJacobianEigenvalue_lvVectorField_eq2_iff hK, forall_eq_or_imp,
    forall_eq, Complex.ofReal_re, neg_lt_zero, hr, true_and]

/-- For $r > 0$, $K \neq 0$, and $\theta < 0$, the predator-free equilibrium $E_2 = (K, 0)$ is
locally asymptotically stable for the continuous-time Ricker-type ODE. -/
theorem isLocallyAsymptoticallyStable_rickerVectorField_eq2 {r K α γ c : ℝ}
    (hr : 0 < r) (hK : K ≠ 0) (hθ : stabilityThreshold α γ K c < 0) :
    ODE.IsLocallyAsymptoticallyStable (rickerVectorField r K α γ c) (eq2 K) := by
  have hexp : Real.exp (stabilityThreshold α γ K c) - 1 < 0 :=
    sub_neg.mpr (Real.exp_lt_one_iff.mpr hθ)
  refine ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (by ext <;> simp [div_self hK])
    (hasFDerivAt_rickerVectorField r K α γ c (eq2 K)) ?_ ?_
  · rw [trace_rickerJacobianMat_eq2 hK]
    linarith
  · rw [det_rickerJacobianMat_eq2 hK]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hr) hexp

/-- For $r > 0$, $K \neq 0$, and $\theta < 0$, the predator-free equilibrium $E_2 = (K, 0)$ is
locally asymptotically stable for the continuous-time Lotka–Volterra ODE. -/
theorem isLocallyAsymptoticallyStable_lvVectorField_eq2 {r K α γ c : ℝ}
    (hr : 0 < r) (hK : K ≠ 0) (hθ : stabilityThreshold α γ K c < 0) :
    ODE.IsLocallyAsymptoticallyStable (lvVectorField r K α γ c) (eq2 K) := by
  refine ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (by ext <;> simp [div_self hK])
    (hasFDerivAt_lvVectorField r K α γ c (eq2 K)) ?_ ?_
  · rw [trace_lvJacobianMat_eq2 hK]
    linarith
  · rw [det_lvJacobianMat_eq2 hK]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hr) hθ

/-- For $r > 0$, $K \neq 0$, and $\theta > 0$, the predator-free equilibrium $E_2 = (K, 0)$ is a
saddle point and hence not Lyapunov stable for the continuous-time Ricker-type ODE. -/
theorem not_isLyapunovStable_rickerVectorField_eq2 {r K α γ c : ℝ}
    (hr : 0 < r) (hK : K ≠ 0) (hθ : 0 < stabilityThreshold α γ K c) :
    ¬ ODE.IsLyapunovStable (rickerVectorField r K α γ c) (eq2 K) := by
  have hexp : 0 < Real.exp (stabilityThreshold α γ K c) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr hθ)
  refine ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    (by ext <;> simp [div_self hK])
    ((contDiff_rickerVectorField r K α γ c).contDiffAt.of_le (by simp))
    (hasFDerivAt_rickerVectorField r K α γ c (eq2 K)) ?_
  rw [det_rickerJacobianMat_eq2 hK]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) hexp

/-- For $r > 0$, $K \neq 0$, and $\theta > 0$, the predator-free equilibrium $E_2 = (K, 0)$ is a
saddle point and hence not Lyapunov stable for the continuous-time Lotka–Volterra ODE. -/
theorem not_isLyapunovStable_lvVectorField_eq2 {r K α γ c : ℝ}
    (hr : 0 < r) (hK : K ≠ 0) (hθ : 0 < stabilityThreshold α γ K c) :
    ¬ ODE.IsLyapunovStable (lvVectorField r K α γ c) (eq2 K) := by
  refine ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    (by ext <;> simp [div_self hK])
    ((contDiff_lvVectorField r K α γ c).contDiffAt.of_le (by simp))
    (hasFDerivAt_lvVectorField r K α γ c (eq2 K)) ?_
  rw [det_lvJacobianMat_eq2 hK]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) hθ

/-- When $\theta = 0$, $0$ is a Jacobian eigenvalue of the Ricker-type ODE at $E_2 = (K, 0)$, so
$E_2$ is non-hyperbolic. -/
theorem isPlanarJacobianEigenvalue_rickerVectorField_eq2_zero_of_threshold_eq_zero
    {r K α γ c : ℝ} (hK : K ≠ 0) (hθ : stabilityThreshold α γ K c = 0) :
    Dynamics.IsPlanarJacobianEigenvalue (rickerVectorField r K α γ c) (eq2 K) 0 := by
  rw [isPlanarJacobianEigenvalue_rickerVectorField_eq2_iff hK, hθ]
  right
  simp

/-- When $\theta = 0$, $0$ is a Jacobian eigenvalue of the Lotka–Volterra ODE at $E_2 = (K, 0)$, so
$E_2$ is non-hyperbolic. -/
theorem isPlanarJacobianEigenvalue_lvVectorField_eq2_zero_of_threshold_eq_zero
    {r K α γ c : ℝ} (hK : K ≠ 0) (hθ : stabilityThreshold α γ K c = 0) :
    Dynamics.IsPlanarJacobianEigenvalue (lvVectorField r K α γ c) (eq2 K) 0 := by
  rw [isPlanarJacobianEigenvalue_lvVectorField_eq2_iff hK, hθ]
  right
  simp

end PredatorFreeEquilibrium

section CoexistenceEquilibrium

private lemma preyRate_eq3 {r K α γ c : ℝ} (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    preyRate r K α (eq3 r K α γ c) = 0 :=
  ((preyRate_eq_zero_and_predatorRate_eq_zero_iff hK hα hγ (eq3 r K α γ c)).mpr rfl).1

private lemma predatorRate_eq3 {r K α γ c : ℝ} (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    predatorRate α γ c (eq3 r K α γ c) = 0 :=
  ((preyRate_eq_zero_and_predatorRate_eq_zero_iff hK hα hγ (eq3 r K α γ c)).mpr rfl).2

/-- At the coexistence equilibrium $E_3$, the continuous-time Ricker-type and Lotka–Volterra
Jacobian matrices coincide. -/
theorem rickerJacobianMat_eq3_eq_lvJacobianMat_eq3 {r K α γ c : ℝ}
    (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    rickerJacobianMat r K α γ c (eq3 r K α γ c) =
      lvJacobianMat r K α γ c (eq3 r K α γ c) := by
  have hX : r * (1 - c / (α * γ) / K) - α * (r / α * (1 - c / (K * α * γ))) = 0 := by
    simpa only [preyRate_apply, eq3_fst, eq3_snd] using preyRate_eq3 (r := r) (c := c) hK hα hγ
  have hY : α * γ * (c / (α * γ)) - c = 0 := by
    simpa only [predatorRate_apply, eq3_fst] using predatorRate_eq3 (r := r) (c := c) hK hα hγ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hX, hY]

/-- Explicit matrix formula for the Lotka–Volterra Jacobian matrix at $E_3$. -/
theorem lvJacobianMat_eq3 {r K α γ c : ℝ} (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    lvJacobianMat r K α γ c (eq3 r K α γ c) =
      Matrix.of ![![-coexistenceTrace r c α γ K, -(c / γ)],
                  ![r * γ * (1 - c / (α * γ * K)), 0]] := by
  have hX : r * (1 - c / (α * γ) / K) - α * (r / α * (1 - c / (K * α * γ))) = 0 := by
    simpa only [preyRate_apply, eq3_fst, eq3_snd] using preyRate_eq3 (r := r) (c := c) hK hα hγ
  have hY : α * γ * (c / (α * γ)) - c = 0 := by
    simpa only [predatorRate_apply, eq3_fst] using predatorRate_eq3 (r := r) (c := c) hK hα hγ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hX, hY, coexistenceTrace_apply] <;> field_simp

/-- Explicit matrix formula for the Ricker-type Jacobian matrix at $E_3$. -/
theorem rickerJacobianMat_eq3 {r K α γ c : ℝ} (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    rickerJacobianMat r K α γ c (eq3 r K α γ c) =
      Matrix.of ![![-coexistenceTrace r c α γ K, -(c / γ)],
                  ![r * γ * (1 - c / (α * γ * K)), 0]] := by
  rw [rickerJacobianMat_eq3_eq_lvJacobianMat_eq3 hK hα hγ, lvJacobianMat_eq3 hK hα hγ]

/-- Trace of the Lotka–Volterra Jacobian matrix at $E_3$ equals $-T$. -/
theorem trace_lvJacobianMat_eq3 {r K α γ c : ℝ} (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    (lvJacobianMat r K α γ c (eq3 r K α γ c)).trace = -coexistenceTrace r c α γ K := by
  rw [lvJacobianMat_eq3 hK hα hγ]
  simp [Matrix.trace_fin_two]

/-- Trace of the Ricker-type Jacobian matrix at $E_3$ equals $-T$. -/
theorem trace_rickerJacobianMat_eq3 {r K α γ c : ℝ} (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    (rickerJacobianMat r K α γ c (eq3 r K α γ c)).trace = -coexistenceTrace r c α γ K := by
  rw [rickerJacobianMat_eq3_eq_lvJacobianMat_eq3 hK hα hγ, trace_lvJacobianMat_eq3 hK hα hγ]

/-- Determinant of the Lotka–Volterra Jacobian matrix at $E_3$ equals $D = c(r - T)$. -/
theorem det_lvJacobianMat_eq3 {r K α γ c : ℝ} (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    (lvJacobianMat r K α γ c (eq3 r K α γ c)).det = coexistenceDet r c α γ K := by
  rw [lvJacobianMat_eq3 hK hα hγ]
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, coexistenceDet_apply, coexistenceTrace_apply]
  field_simp
  ring

/-- Determinant of the Ricker-type Jacobian matrix at $E_3$ equals $D = c(r - T)$. -/
theorem det_rickerJacobianMat_eq3 {r K α γ c : ℝ} (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    (rickerJacobianMat r K α γ c (eq3 r K α γ c)).det = coexistenceDet r c α γ K := by
  rw [rickerJacobianMat_eq3_eq_lvJacobianMat_eq3 hK hα hγ, det_lvJacobianMat_eq3 hK hα hγ]

/-- At $E_3$, the Ricker-type and Lotka–Volterra ODEs have the same complex Jacobian eigenvalues. -/
theorem isPlanarJacobianEigenvalue_rickerVectorField_eq3_iff_lvVectorField_eq3 {r K α γ c : ℝ}
    (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) (μ : ℂ) :
    Dynamics.IsPlanarJacobianEigenvalue (rickerVectorField r K α γ c) (eq3 r K α γ c) μ ↔
      Dynamics.IsPlanarJacobianEigenvalue (lvVectorField r K α γ c) (eq3 r K α γ c) μ := by
  simp only [Dynamics.isPlanarJacobianEigenvalue_iff_quad_eq_zero,
    Dynamics.planarCharPolyB_apply, Dynamics.planarCharPolyC_apply,
    planarJacobianMatrix_rickerVectorField, planarJacobianMatrix_lvVectorField,
    rickerJacobianMat_eq3_eq_lvJacobianMat_eq3 hK hα hγ]

/-- Characteristic quadratic equation $\mu^2 + T \mu + D = 0$ for the Lotka–Volterra Jacobian
eigenvalues at $E_3$. -/
theorem isPlanarJacobianEigenvalue_lvVectorField_eq3_iff_quad_eq_zero {r K α γ c : ℝ}
    (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) (μ : ℂ) :
    Dynamics.IsPlanarJacobianEigenvalue (lvVectorField r K α γ c) (eq3 r K α γ c) μ ↔
      μ ^ 2 + (coexistenceTrace r c α γ K : ℂ) * μ + (coexistenceDet r c α γ K : ℂ) = 0 := by
  rw [Dynamics.isPlanarJacobianEigenvalue_iff_quad_eq_zero,
    Dynamics.planarCharPolyB_apply, Dynamics.planarCharPolyC_apply,
    planarJacobianMatrix_lvVectorField, trace_lvJacobianMat_eq3 hK hα hγ,
    det_lvJacobianMat_eq3 hK hα hγ, neg_neg]

/-- Characteristic quadratic equation $\mu^2 + T \mu + D = 0$ for the Ricker-type Jacobian
eigenvalues at $E_3$. -/
theorem isPlanarJacobianEigenvalue_rickerVectorField_eq3_iff_quad_eq_zero {r K α γ c : ℝ}
    (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) (μ : ℂ) :
    Dynamics.IsPlanarJacobianEigenvalue (rickerVectorField r K α γ c) (eq3 r K α γ c) μ ↔
      μ ^ 2 + (coexistenceTrace r c α γ K : ℂ) * μ + (coexistenceDet r c α γ K : ℂ) = 0 :=
  (isPlanarJacobianEigenvalue_rickerVectorField_eq3_iff_lvVectorField_eq3 hK hα hγ μ).trans
    (isPlanarJacobianEigenvalue_lvVectorField_eq3_iff_quad_eq_zero hK hα hγ μ)

/-- Discriminant identity $T^2 - 4D = T(T - 4\theta)$ at $E_3$. -/
theorem discriminant_eq3_eq {r K α γ c : ℝ} (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    coexistenceTrace r c α γ K ^ 2 - 4 * coexistenceDet r c α γ K =
      coexistenceTrace r c α γ K *
        (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c) := by
  rw [coexistenceDet_eq_threshold_mul_trace hK hα hγ]
  ring

/-- Explicit real Jacobian eigenvalues $(-T \pm \sqrt{T(T - 4\theta)}) / 2$ of the Lotka–Volterra
ODE at $E_3$ when $T(T - 4\theta) \ge 0$. -/
theorem isPlanarJacobianEigenvalue_lvVectorField_eq3_iff_real {r K α γ c : ℝ}
    (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hdisc : 0 ≤ coexistenceTrace r c α γ K *
      (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c)) (μ : ℂ) :
    let T := coexistenceTrace r c α γ K
    let θ := stabilityThreshold α γ K c
    Dynamics.IsPlanarJacobianEigenvalue (lvVectorField r K α γ c) (eq3 r K α γ c) μ ↔
      μ = (((-T + Real.sqrt (T * (T - 4 * θ))) / 2 : ℝ) : ℂ) ∨
        μ = (((-T - Real.sqrt (T * (T - 4 * θ))) / 2 : ℝ) : ℂ) := by
  intro T θ
  let s := Real.sqrt (T * (T - 4 * θ))
  have hs_sq : s ^ 2 = T * (T - 4 * θ) := Real.sq_sqrt hdisc
  have hD : coexistenceDet r c α γ K = θ * T := coexistenceDet_eq_threshold_mul_trace hK hα hγ
  refine isPlanarJacobianEigenvalue_iff_of_mat_real_roots
    (planarJacobianMatrix_lvVectorField r K α γ c (eq3 r K α γ c)) ?_ ?_ μ
  · rw [trace_lvJacobianMat_eq3 hK hα hγ]
    change (-T + s) / 2 + (-T - s) / 2 = -T
    ring
  · rw [det_lvJacobianMat_eq3 hK hα hγ, hD]
    change ((-T + s) / 2) * ((-T - s) / 2) = θ * T
    linear_combination -(1 / 4 : ℝ) * hs_sq

/-- Explicit real Jacobian eigenvalues $(-T \pm \sqrt{T(T - 4\theta)}) / 2$ of the Ricker-type
ODE at $E_3$ when $T(T - 4\theta) \ge 0$. -/
theorem isPlanarJacobianEigenvalue_rickerVectorField_eq3_iff_real {r K α γ c : ℝ}
    (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hdisc : 0 ≤ coexistenceTrace r c α γ K *
      (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c)) (μ : ℂ) :
    let T := coexistenceTrace r c α γ K
    let θ := stabilityThreshold α γ K c
    Dynamics.IsPlanarJacobianEigenvalue (rickerVectorField r K α γ c) (eq3 r K α γ c) μ ↔
      μ = (((-T + Real.sqrt (T * (T - 4 * θ))) / 2 : ℝ) : ℂ) ∨
        μ = (((-T - Real.sqrt (T * (T - 4 * θ))) / 2 : ℝ) : ℂ) :=
  (isPlanarJacobianEigenvalue_rickerVectorField_eq3_iff_lvVectorField_eq3 hK hα hγ μ).trans
    (isPlanarJacobianEigenvalue_lvVectorField_eq3_iff_real hK hα hγ hdisc μ)

/-- Explicit complex-conjugate Jacobian eigenvalues $-T/2 \pm i \sqrt{T(4\theta - T)} / 2$ of the
Lotka–Volterra ODE at $E_3$ when $T \in (0, 4\theta)$. -/
theorem isPlanarJacobianEigenvalue_lvVectorField_eq3_iff_complex {r K α γ c : ℝ}
    (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hT0 : 0 < coexistenceTrace r c α γ K)
    (hT4 : coexistenceTrace r c α γ K < 4 * stabilityThreshold α γ K c) (μ : ℂ) :
    let T := coexistenceTrace r c α γ K
    let θ := stabilityThreshold α γ K c
    let ω := Real.sqrt (T * (4 * θ - T)) / 2
    Dynamics.IsPlanarJacobianEigenvalue (lvVectorField r K α γ c) (eq3 r K α γ c) μ ↔
      μ = ⟨-T / 2, ω⟩ ∨ μ = ⟨-T / 2, -ω⟩ := by
  intro T θ ω
  have hpos : 0 < T * (4 * θ - T) := mul_pos hT0 (sub_pos.mpr hT4)
  have hsq : Real.sqrt (T * (4 * θ - T)) ^ 2 = T * (4 * θ - T) := Real.sq_sqrt hpos.le
  have hD : coexistenceDet r c α γ K = θ * T := coexistenceDet_eq_threshold_mul_trace hK hα hγ
  refine isPlanarJacobianEigenvalue_iff_of_mat_trace_det
    (planarJacobianMatrix_lvVectorField r K α γ c (eq3 r K α γ c)) ?_ ?_ μ
  · rw [trace_lvJacobianMat_eq3 hK hα hγ]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re]
      ring
    · simp only [Complex.add_im, Complex.ofReal_im]
      ring
  · rw [det_lvJacobianMat_eq3 hK hα hγ, hD]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, ω]
      linear_combination (1 / 4 : ℝ) * hsq
    · simp only [Complex.mul_im, Complex.ofReal_im, ω]
      ring

/-- Explicit complex-conjugate Jacobian eigenvalues $-T/2 \pm i \sqrt{T(4\theta - T)} / 2$ of the
Ricker-type ODE at $E_3$ when $T \in (0, 4\theta)$. -/
theorem isPlanarJacobianEigenvalue_rickerVectorField_eq3_iff_complex {r K α γ c : ℝ}
    (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hT0 : 0 < coexistenceTrace r c α γ K)
    (hT4 : coexistenceTrace r c α γ K < 4 * stabilityThreshold α γ K c) (μ : ℂ) :
    let T := coexistenceTrace r c α γ K
    let θ := stabilityThreshold α γ K c
    let ω := Real.sqrt (T * (4 * θ - T)) / 2
    Dynamics.IsPlanarJacobianEigenvalue (rickerVectorField r K α γ c) (eq3 r K α γ c) μ ↔
      μ = ⟨-T / 2, ω⟩ ∨ μ = ⟨-T / 2, -ω⟩ :=
  (isPlanarJacobianEigenvalue_rickerVectorField_eq3_iff_lvVectorField_eq3 hK hα hγ μ).trans
    (isPlanarJacobianEigenvalue_lvVectorField_eq3_iff_complex hK hα hγ hT0 hT4 μ)

/-- For $\theta > 0$, the imaginary frequency $\omega = \sqrt{T(4\theta - T)} / 2$ of the
complex eigenvalues at $E_3$ satisfies $\omega \le \theta$. -/
theorem oscillatoryFrequency_le_threshold {T θ : ℝ} (hθ : 0 < θ) :
    Real.sqrt (T * (4 * θ - T)) / 2 ≤ θ := by
  have hsq_le : T * (4 * θ - T) ≤ (2 * θ) ^ 2 := by
    nlinarith [sq_nonneg (T - 2 * θ)]
  have hsqrt_le : Real.sqrt (T * (4 * θ - T)) ≤ 2 * θ := by
    calc Real.sqrt (T * (4 * θ - T))
        ≤ Real.sqrt ((2 * θ) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = 2 * θ := Real.sqrt_sq (by linarith)
  linarith

/-- For $\theta > 0$, the imaginary frequency $\omega = \sqrt{T(4\theta - T)} / 2$ attains its
maximum value $\theta$ if and only if $T = 2\theta$. -/
theorem oscillatoryFrequency_eq_threshold_iff {T θ : ℝ} (hθ : 0 < θ) :
    Real.sqrt (T * (4 * θ - T)) / 2 = θ ↔ T = 2 * θ := by
  constructor
  · intro heq
    have hsqrt : Real.sqrt (T * (4 * θ - T)) = 2 * θ := by linarith
    have hnonneg : 0 ≤ T * (4 * θ - T) := by
      by_contra hneg
      push Not at hneg
      rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at hsqrt
      linarith
    have hsq : T * (4 * θ - T) = (2 * θ) ^ 2 := by
      calc T * (4 * θ - T) = Real.sqrt (T * (4 * θ - T)) ^ 2 := (Real.sq_sqrt hnonneg).symm
        _ = (2 * θ) ^ 2 := by rw [hsqrt]
    have hdiff : (T - 2 * θ) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
  · rintro rfl
    have hval : 2 * θ * (4 * θ - 2 * θ) = (2 * θ) ^ 2 := by ring
    rw [hval, Real.sqrt_sq (by linarith)]
    ring

/-- When $\theta < 0$ and $T > 0$, the larger real root $(-T + \sqrt{T(T - 4\theta)}) / 2$ at $E_3$
is strictly positive while the smaller real root $(-T - \sqrt{T(T - 4\theta)}) / 2$ is strictly
negative. -/
theorem eq3_real_roots_saddle_signs {T θ : ℝ} (hT : 0 < T) (hθ : θ < 0) :
    0 < (-T + Real.sqrt (T * (T - 4 * θ))) / 2 ∧
      (-T - Real.sqrt (T * (T - 4 * θ))) / 2 < 0 := by
  have hpos : 0 < T * (T - 4 * θ) := by nlinarith
  have hgt : T < Real.sqrt (T * (T - 4 * θ)) := by
    calc T = Real.sqrt (T ^ 2) := (Real.sqrt_sq hT.le).symm
      _ < Real.sqrt (T * (T - 4 * θ)) := Real.sqrt_lt_sqrt (sq_nonneg T) (by nlinarith)
  exact ⟨by linarith, by linarith⟩

/-- For positive parameters with $\theta > 0$, the coexistence equilibrium $E_3$ is locally
asymptotically stable for the continuous-time Ricker-type ODE. -/
theorem isLocallyAsymptoticallyStable_rickerVectorField_eq3 {r K α γ c : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ) (hc : 0 < c)
    (hθ : 0 < stabilityThreshold α γ K c) :
    ODE.IsLocallyAsymptoticallyStable (rickerVectorField r K α γ c) (eq3 r K α γ c) := by
  have hT : 0 < coexistenceTrace r c α γ K := by
    rw [coexistenceTrace_apply]
    positivity
  refine ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    ((rickerVectorField_eq_zero_iff hr.ne' hK.ne' hα.ne' hγ.ne' hc.ne' _).mpr
      (Or.inr (Or.inr rfl)))
    (hasFDerivAt_rickerVectorField r K α γ c (eq3 r K α γ c)) ?_ ?_
  · rw [trace_rickerJacobianMat_eq3 hK.ne' hα.ne' hγ.ne']
    linarith
  · rw [det_rickerJacobianMat_eq3 hK.ne' hα.ne' hγ.ne',
      coexistenceDet_eq_threshold_mul_trace hK.ne' hα.ne' hγ.ne']
    exact mul_pos hθ hT

/-- For positive parameters with $\theta > 0$, the coexistence equilibrium $E_3$ is locally
asymptotically stable for the continuous-time Lotka–Volterra ODE. -/
theorem isLocallyAsymptoticallyStable_lvVectorField_eq3 {r K α γ c : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ) (hc : 0 < c)
    (hθ : 0 < stabilityThreshold α γ K c) :
    ODE.IsLocallyAsymptoticallyStable (lvVectorField r K α γ c) (eq3 r K α γ c) := by
  have hT : 0 < coexistenceTrace r c α γ K := by
    rw [coexistenceTrace_apply]
    positivity
  refine ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    ((lvVectorField_eq_zero_iff hr.ne' hK.ne' hα.ne' hγ.ne' hc.ne' _).mpr
      (Or.inr (Or.inr rfl)))
    (hasFDerivAt_lvVectorField r K α γ c (eq3 r K α γ c)) ?_ ?_
  · rw [trace_lvJacobianMat_eq3 hK.ne' hα.ne' hγ.ne']
    linarith
  · rw [det_lvJacobianMat_eq3 hK.ne' hα.ne' hγ.ne',
      coexistenceDet_eq_threshold_mul_trace hK.ne' hα.ne' hγ.ne']
    exact mul_pos hθ hT

/-- For positive parameters, all Jacobian eigenvalues of the Lotka–Volterra ODE at $E_3$ have
strictly negative real part if and only if $\theta > 0$. -/
theorem forall_eigenvalue_re_neg_lvVectorField_eq3_iff {r K α γ c : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ) (hc : 0 < c) :
    (∀ μ : ℂ, Dynamics.IsPlanarJacobianEigenvalue (lvVectorField r K α γ c) (eq3 r K α γ c) μ →
      μ.re < 0) ↔ 0 < stabilityThreshold α γ K c := by
  have hT : 0 < coexistenceTrace r c α γ K := by
    rw [coexistenceTrace_apply]
    positivity
  constructor
  · intro hall
    rcases lt_trichotomy (stabilityThreshold α γ K c) 0 with hneg | hzero | hpos
    · have hdisc : 0 ≤ coexistenceTrace r c α γ K *
          (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c) := by nlinarith
      let μ₀ : ℂ := (((-coexistenceTrace r c α γ K +
        Real.sqrt (coexistenceTrace r c α γ K *
          (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c))) / 2 : ℝ) : ℂ)
      have heig : Dynamics.IsPlanarJacobianEigenvalue
          (lvVectorField r K α γ c) (eq3 r K α γ c) μ₀ :=
        (isPlanarJacobianEigenvalue_lvVectorField_eq3_iff_real
          hK.ne' hα.ne' hγ.ne' hdisc μ₀).mpr (Or.inl rfl)
      have hre : 0 < μ₀.re := by
        dsimp only [μ₀]
        rw [Complex.ofReal_re]
        exact (eq3_real_roots_saddle_signs hT hneg).1
      linarith [hall μ₀ heig]
    · have heig : Dynamics.IsPlanarJacobianEigenvalue
          (lvVectorField r K α γ c) (eq3 r K α γ c) 0 := by
        rw [isPlanarJacobianEigenvalue_lvVectorField_eq3_iff_quad_eq_zero hK.ne' hα.ne' hγ.ne',
          coexistenceDet_eq_threshold_mul_trace hK.ne' hα.ne' hγ.ne', hzero]
        simp
      have hre := hall 0 heig
      simp at hre
    · exact hpos
  · intro hθ μ hμ
    rcases le_or_gt 0 (coexistenceTrace r c α γ K *
        (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c)) with hdisc | hdisc
    · have hlt_sq : coexistenceTrace r c α γ K *
          (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c) <
          coexistenceTrace r c α γ K ^ 2 := by nlinarith
      have hlt : Real.sqrt (coexistenceTrace r c α γ K *
          (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c)) <
          coexistenceTrace r c α γ K := by
        calc Real.sqrt (coexistenceTrace r c α γ K *
              (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c))
            < Real.sqrt (coexistenceTrace r c α γ K ^ 2) :=
              Real.sqrt_lt_sqrt hdisc hlt_sq
          _ = coexistenceTrace r c α γ K := Real.sqrt_sq hT.le
      rcases (isPlanarJacobianEigenvalue_lvVectorField_eq3_iff_real
          hK.ne' hα.ne' hγ.ne' hdisc μ).mp hμ with rfl | rfl <;>
        rw [Complex.ofReal_re] <;>
        linarith [Real.sqrt_nonneg (coexistenceTrace r c α γ K *
          (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c))]
    · have hT4 : coexistenceTrace r c α γ K < 4 * stabilityThreshold α γ K c := by
        nlinarith
      rcases (isPlanarJacobianEigenvalue_lvVectorField_eq3_iff_complex
          hK.ne' hα.ne' hγ.ne' hT hT4 μ).mp hμ with rfl | rfl <;>
        dsimp only <;> linarith

/-- For positive parameters, all Jacobian eigenvalues of the Ricker-type ODE at $E_3$ have
strictly negative real part if and only if $\theta > 0$. -/
theorem forall_eigenvalue_re_neg_rickerVectorField_eq3_iff {r K α γ c : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ) (hc : 0 < c) :
    (∀ μ : ℂ, Dynamics.IsPlanarJacobianEigenvalue (rickerVectorField r K α γ c) (eq3 r K α γ c) μ →
      μ.re < 0) ↔ 0 < stabilityThreshold α γ K c := by
  simp only [isPlanarJacobianEigenvalue_rickerVectorField_eq3_iff_lvVectorField_eq3
    hK.ne' hα.ne' hγ.ne']
  exact forall_eigenvalue_re_neg_lvVectorField_eq3_iff hr hK hα hγ hc

/-- For positive parameters with $\theta < 0$, the coexistence equilibrium $E_3$ is a saddle point
and hence not Lyapunov stable for the continuous-time Ricker-type ODE. -/
theorem not_isLyapunovStable_rickerVectorField_eq3 {r K α γ c : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ) (hc : 0 < c)
    (hθ : stabilityThreshold α γ K c < 0) :
    ¬ ODE.IsLyapunovStable (rickerVectorField r K α γ c) (eq3 r K α γ c) := by
  have hT : 0 < coexistenceTrace r c α γ K := by
    rw [coexistenceTrace_apply]
    positivity
  refine ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    ((rickerVectorField_eq_zero_iff hr.ne' hK.ne' hα.ne' hγ.ne' hc.ne' _).mpr
      (Or.inr (Or.inr rfl)))
    ((contDiff_rickerVectorField r K α γ c).contDiffAt.of_le (by simp))
    (hasFDerivAt_rickerVectorField r K α γ c (eq3 r K α γ c)) ?_
  rw [det_rickerJacobianMat_eq3 hK.ne' hα.ne' hγ.ne',
    coexistenceDet_eq_threshold_mul_trace hK.ne' hα.ne' hγ.ne']
  exact mul_neg_of_neg_of_pos hθ hT

/-- For positive parameters with $\theta < 0$, the coexistence equilibrium $E_3$ is a saddle point
and hence not Lyapunov stable for the continuous-time Lotka–Volterra ODE. -/
theorem not_isLyapunovStable_lvVectorField_eq3 {r K α γ c : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ) (hc : 0 < c)
    (hθ : stabilityThreshold α γ K c < 0) :
    ¬ ODE.IsLyapunovStable (lvVectorField r K α γ c) (eq3 r K α γ c) := by
  have hT : 0 < coexistenceTrace r c α γ K := by
    rw [coexistenceTrace_apply]
    positivity
  refine ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    ((lvVectorField_eq_zero_iff hr.ne' hK.ne' hα.ne' hγ.ne' hc.ne' _).mpr
      (Or.inr (Or.inr rfl)))
    ((contDiff_lvVectorField r K α γ c).contDiffAt.of_le (by simp))
    (hasFDerivAt_lvVectorField r K α γ c (eq3 r K α γ c)) ?_
  rw [det_lvJacobianMat_eq3 hK.ne' hα.ne' hγ.ne',
    coexistenceDet_eq_threshold_mul_trace hK.ne' hα.ne' hγ.ne']
  exact mul_neg_of_neg_of_pos hθ hT

/-- When $\theta = 0$, $0$ is a Jacobian eigenvalue of the Ricker-type ODE at $E_3$, so $E_3$ is
non-hyperbolic. -/
theorem isPlanarJacobianEigenvalue_rickerVectorField_eq3_zero_of_threshold_eq_zero
    {r K α γ c : ℝ} (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hθ : stabilityThreshold α γ K c = 0) :
    Dynamics.IsPlanarJacobianEigenvalue (rickerVectorField r K α γ c) (eq3 r K α γ c) 0 := by
  rw [isPlanarJacobianEigenvalue_rickerVectorField_eq3_iff_quad_eq_zero hK hα hγ,
    coexistenceDet_eq_threshold_mul_trace hK hα hγ, hθ]
  simp

/-- When $\theta = 0$, $0$ is a Jacobian eigenvalue of the Lotka–Volterra ODE at $E_3$, so $E_3$
is non-hyperbolic. -/
theorem isPlanarJacobianEigenvalue_lvVectorField_eq3_zero_of_threshold_eq_zero
    {r K α γ c : ℝ} (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hθ : stabilityThreshold α γ K c = 0) :
    Dynamics.IsPlanarJacobianEigenvalue (lvVectorField r K α γ c) (eq3 r K α γ c) 0 := by
  rw [isPlanarJacobianEigenvalue_lvVectorField_eq3_iff_quad_eq_zero hK hα hγ,
    coexistenceDet_eq_threshold_mul_trace hK hα hγ, hθ]
  simp

end CoexistenceEquilibrium

end Papers.arxiv_2303_00967
