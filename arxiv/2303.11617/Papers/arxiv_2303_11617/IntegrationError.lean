module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Magueresse and Santiago Badia, "Adaptive quadratures for nonlinear approximation of
low-dimensional PDEs using smooth neural networks", arXiv:2303.11617,
https://arxiv.org/abs/2303.11617. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.arxiv_2303_11617.ConvergenceRate
public import Papers.arxiv_2303_11617.MeshDecomposition
public import Papers.arxiv_2303_11617.NetworkApproximation
public import Papers.arxiv_2303_11617.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Adaptive Quadrature Integration Error Analysis (`arXiv:2303.11617`, §5.8)

Formalization of Sections 5.8 and 5.8.1–5.8.2 (`5.decomposition.tex`, lines 82–123) of
Magueresse and Badia (2023), *Adaptive quadratures for nonlinear approximation of low-dimensional
PDEs using smooth neural networks* (`arXiv:2303.11617`), under standard Lean axioms.

## Main declarations

- **Section 5.8 abstract error decomposition**: `bilinear_integration_error_triangle_of_sub`,
  `bilinear_integration_error_triangle`, `bilinear_integration_error_bound`,
  `bilinear_integration_error_bound_of_quad_exact`, `linear_integration_error_triangle`,
  `linear_integration_error_bound`, `weakEnergy_integration_error_bound`.
- **Section 5.8.1 Sobolev norms, Dirichlet weak bounds, and $L^\infty \to L^2$ bridge**:
  `h1NormSq`, `h1Norm`, `w1InfNorm`, `eLpNorm_two_le_eLpNorm_top_mul_sqrt_volume`,
  `toReal_eLpNorm_two_le_sqrt_volume_mul`, `h1Norm_le_sqrt_volume_mul_w1InfNorm`,
  `abs_dirichletWeakBilinear_le`, `abs_dirichletWeakLinear_le`,
  `dirichletWeakBilinear_integration_error_bound`.
- **Section 5.8.1 combined $L^2 / H^1 / W^{1,\infty}$ and quadrature error rates**:
  `exists_bound_deriv_of_inAsymptoticClass`, `exists_lipschitzWith_of_inAsymptoticClass`,
  `contDiff_one_of_inAsymptoticClass`, `approx_rate_nnRealize`,
  `approx_rate_nnRealize_reluSmoothSqrt`, `approx_rate_nnRealize_tanh`,
  `integration_error_dirichletWeak`, `integration_error_dirichletWeak_reluSmoothSqrt`,
  `integration_error_dirichletWeak_tanh`, `integration_error_weakEnergy_dirichletWeak`.
- **Section 5.8.2 strong-form vs CPWL observation**:
  `continuous_euclidLaplacian_of_contDiff`, `strongPoisson_wellPosed_of_contDiff`,
  `strongPoisson_wellPosed_reluSmoothSqrt`, `strongPoisson_wellPosed_tanh`,
  `not_differentiableAt_relu_zero`, `not_differentiableAt_hardTanh_one`,
  `not_differentiableAt_hardTanh_neg_one`, `not_differentiableAt_cpwlActivation_breakpoint`,
  `not_differentiableAt_nnRealize_relu_zero`.

## Source correspondence

- Section 5.8 (`5.decomposition.tex`, lines 82–97): `bilinear_integration_error_triangle`,
  `bilinear_integration_error_bound`, `bilinear_integration_error_bound_of_quad_exact`,
  `linear_integration_error_bound`, `weakEnergy_integration_error_bound`.
- Section 5.8.1 (`5.decomposition.tex`, lines 111–120): `h1Norm`, `w1InfNorm`,
  `exists_lipschitzWith_of_inAsymptoticClass`, `toReal_eLpNorm_two_le_sqrt_volume_mul`,
  `approx_rate_nnRealize`, `integration_error_dirichletWeak`,
  `integration_error_dirichletWeak_reluSmoothSqrt`, `integration_error_dirichletWeak_tanh`,
  `integration_error_weakEnergy_dirichletWeak`.
- Section 5.8.2 (`5.decomposition.tex`, lines 121–123): `strongPoisson_wellPosed_of_contDiff`,
  `strongPoisson_wellPosed_reluSmoothSqrt`, `strongPoisson_wellPosed_tanh`,
  `not_differentiableAt_relu_zero`, `not_differentiableAt_hardTanh_one`,
  `not_differentiableAt_cpwlActivation_breakpoint`, `not_differentiableAt_nnRealize_relu_zero`.

## Formalization Notes

See `README.md#formalization-notes`. In Section 5.8.1 (`5.decomposition.tex` L115), the
convergence rate uses an $L^\infty$-equidistributed CPWL candidate $\pi_n \in \mathcal{A}_n(\rho)$
(`prop_cpwl_exists_top`) with $n \ge z(\rho)$, avoiding the $L^2$-to-$L^\infty$ rate-transfer
gap in Proposition 1.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_11617

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Section 5.8: Abstract Integration Error Decomposition -/

section AbstractIntegrationError

/-- **Abstract bilinear integration error triangle inequality** from difference linearity
(`5.decomposition.tex` L86–88): for `I, Q : V → V → ℝ`, bounds `|I u u - Q u u|` by the five
difference and quadrature-residual terms. -/
theorem bilinear_integration_error_triangle_of_sub {V : Type*} [Sub V] (I Q : V → V → ℝ)
    (u v : V) (hIl : I u u - I v u = I (u - v) u) (hIr : I v u - I v v = I v (u - v))
    (hQl : Q u v - Q v v = Q (u - v) v) (hQr : Q u u - Q u v = Q u (u - v)) :
    |I u u - Q u u| ≤
      |I (u - v) u| + |I v (u - v)| + |I v v - Q v v| + |Q (u - v) v| + |Q u (u - v)| := by
  have hid : I u u - Q u u =
      I (u - v) u + I v (u - v) + (I v v - Q v v) - Q (u - v) v - Q u (u - v) := by
    rw [← hIl, ← hIr, ← hQl, ← hQr]; ring
  rw [hid]
  have h1 : |I (u - v) u + I v (u - v) + (I v v - Q v v) - Q (u - v) v - Q u (u - v)| ≤
      |I (u - v) u + I v (u - v) + (I v v - Q v v) - Q (u - v) v| + |Q u (u - v)| := by
    simpa [sub_eq_add_neg] using
      abs_add_le (I (u - v) u + I v (u - v) + (I v v - Q v v) - Q (u - v) v) (-Q u (u - v))
  have h2 : |I (u - v) u + I v (u - v) + (I v v - Q v v) - Q (u - v) v| ≤
      |I (u - v) u + I v (u - v) + (I v v - Q v v)| + |Q (u - v) v| := by
    simpa [sub_eq_add_neg] using
      abs_add_le (I (u - v) u + I v (u - v) + (I v v - Q v v)) (-Q (u - v) v)
  linarith [abs_add_le (I (u - v) u + I v (u - v)) (I v v - Q v v),
    abs_add_le (I (u - v) u) (I v (u - v))]

/-- **Bilinear integration error triangle inequality** for forms bi-additive on an `AddSubgroup`. -/
theorem bilinear_integration_error_triangle {V : Type*} [AddCommGroup V] (U : AddSubgroup V)
    (I Q : V → V → ℝ)
    (hI_add_l : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, I (x + y) z = I x z + I y z)
    (hI_add_r : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, I x (y + z) = I x y + I x z)
    (hQ_add_l : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Q (x + y) z = Q x z + Q y z)
    (hQ_add_r : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Q x (y + z) = Q x y + Q x z)
    {u v : V} (hu : u ∈ U) (hv : v ∈ U) :
    |I u u - Q u u| ≤
      |I (u - v) u| + |I v (u - v)| + |I v v - Q v v| + |Q (u - v) v| + |Q u (u - v)| := by
  have huv : u - v ∈ U := U.sub_mem hu hv
  refine bilinear_integration_error_triangle_of_sub I Q u v ?_ ?_ ?_ ?_
  · have := hI_add_l (u - v) huv v hv u hu; rw [sub_add_cancel] at this; linarith
  · have := hI_add_r v hv (u - v) huv v hv; rw [sub_add_cancel] at this; linarith
  · have := hQ_add_l (u - v) huv v hv v hv; rw [sub_add_cancel] at this; linarith
  · have := hQ_add_r u hu (u - v) huv v hv; rw [sub_add_cancel] at this; linarith

/-- **Section 5.8 bilinear integration error bound** (`5.decomposition.tex` L90–94):
given boundedness `|I x y| ≤ C_I * nI₁ x * nI₂ y` and `|Q x y| ≤ C_Q * nQ₁ x * nQ₂ y`,
`|I u u - Q u u| ≤ C_I * (nI₁ (u - v) * nI₂ u + nI₁ v * nI₂ (u - v)) +
  C_Q * (nQ₁ (u - v) * nQ₂ v + nQ₁ u * nQ₂ (u - v)) + |I v v - Q v v|`. -/
theorem bilinear_integration_error_bound {V : Type*} [Sub V] (I Q : V → V → ℝ)
    (nI₁ nI₂ nQ₁ nQ₂ : V → ℝ) {C_I C_Q : ℝ}
    (hI_bd : ∀ x y : V, |I x y| ≤ C_I * nI₁ x * nI₂ y)
    (hQ_bd : ∀ x y : V, |Q x y| ≤ C_Q * nQ₁ x * nQ₂ y)
    (u v : V) (hIl : I u u - I v u = I (u - v) u) (hIr : I v u - I v v = I v (u - v))
    (hQl : Q u v - Q v v = Q (u - v) v) (hQr : Q u u - Q u v = Q u (u - v)) :
    |I u u - Q u u| ≤
      C_I * (nI₁ (u - v) * nI₂ u + nI₁ v * nI₂ (u - v)) +
      C_Q * (nQ₁ (u - v) * nQ₂ v + nQ₁ u * nQ₂ (u - v)) + |I v v - Q v v| := by
  have htri := bilinear_integration_error_triangle_of_sub I Q u v hIl hIr hQl hQr
  linarith [hI_bd (u - v) u, hI_bd v (u - v), hQ_bd (u - v) v, hQ_bd u (u - v)]

/-- Specialization of `bilinear_integration_error_bound` when quadrature `Q` integrates `v`
exactly (`Q v v = I v v`), canceling the piecewise quadrature error term. -/
theorem bilinear_integration_error_bound_of_quad_exact {V : Type*} [Sub V] (I Q : V → V → ℝ)
    (nI₁ nI₂ nQ₁ nQ₂ : V → ℝ) {C_I C_Q : ℝ}
    (hI_bd : ∀ x y : V, |I x y| ≤ C_I * nI₁ x * nI₂ y)
    (hQ_bd : ∀ x y : V, |Q x y| ≤ C_Q * nQ₁ x * nQ₂ y)
    (u v : V) (hIl : I u u - I v u = I (u - v) u) (hIr : I v u - I v v = I v (u - v))
    (hQl : Q u v - Q v v = Q (u - v) v) (hQr : Q u u - Q u v = Q u (u - v))
    (hexact : Q v v = I v v) :
    |I u u - Q u u| ≤
      C_I * (nI₁ (u - v) * nI₂ u + nI₁ v * nI₂ (u - v)) +
      C_Q * (nQ₁ (u - v) * nQ₂ v + nQ₁ u * nQ₂ (u - v)) := by
  have h := bilinear_integration_error_bound I Q nI₁ nI₂ nQ₁ nQ₂ hI_bd hQ_bd u v hIl hIr hQl hQr
  rw [hexact, sub_self, abs_zero, add_zero] at h; exact h

/-- **Linear-form integration error triangle inequality** (`5.decomposition.tex` L84–85). -/
theorem linear_integration_error_triangle {V : Type*} [Sub V] (ℓI ℓQ : V → ℝ) (u v : V)
    (hI : ℓI u - ℓI v = ℓI (u - v)) (hQ : ℓQ u - ℓQ v = ℓQ (u - v)) :
    |ℓI u - ℓQ u| ≤ |ℓI (u - v)| + |ℓI v - ℓQ v| + |ℓQ (u - v)| := by
  have hid : ℓI u - ℓQ u = ℓI (u - v) + (ℓI v - ℓQ v) - ℓQ (u - v) := by
    rw [← hI, ← hQ]; ring
  rw [hid]
  calc |ℓI (u - v) + (ℓI v - ℓQ v) - ℓQ (u - v)|
      ≤ |ℓI (u - v) + (ℓI v - ℓQ v)| + |ℓQ (u - v)| := by
        simpa [sub_eq_add_neg] using
          abs_add_le (ℓI (u - v) + (ℓI v - ℓQ v)) (-ℓQ (u - v))
    _ ≤ (|ℓI (u - v)| + |ℓI v - ℓQ v|) + |ℓQ (u - v)| :=
        add_le_add (abs_add_le _ _) le_rfl

/-- **Linear-form integration error bound**:
`|ℓI u - ℓQ u| ≤ C_ℓI * nI (u - v) + C_ℓQ * nQ (u - v) + |ℓI v - ℓQ v|`. -/
theorem linear_integration_error_bound {V : Type*} [Sub V] (ℓI ℓQ : V → ℝ) (nI nQ : V → ℝ)
    {C_ℓI C_ℓQ : ℝ} (hI_bd : ∀ x : V, |ℓI x| ≤ C_ℓI * nI x)
    (hQ_bd : ∀ x : V, |ℓQ x| ≤ C_ℓQ * nQ x)
    (u v : V) (hI : ℓI u - ℓI v = ℓI (u - v)) (hQ : ℓQ u - ℓQ v = ℓQ (u - v)) :
    |ℓI u - ℓQ u| ≤ C_ℓI * nI (u - v) + C_ℓQ * nQ (u - v) + |ℓI v - ℓQ v| := by
  have htri := linear_integration_error_triangle ℓI ℓQ u v hI hQ
  linarith [hI_bd (u - v), hQ_bd (u - v)]

/-- **Weak energy integration error bound**:
`|weakEnergy I ℓI u - weakEnergy Q ℓQ u| ≤ (1 / 2) * |I u u - Q u u| + |ℓI u - ℓQ u|`. -/
theorem weakEnergy_integration_error_bound {V : Type*} (I Q : V → V → ℝ) (ℓI ℓQ : V → ℝ)
    (u : V) :
    |weakEnergy I ℓI u - weakEnergy Q ℓQ u| ≤ (1 / 2 : ℝ) * |I u u - Q u u| + |ℓI u - ℓQ u| := by
  rw [weakEnergy_def, weakEnergy_def]
  have hid : (1 / 2 : ℝ) * I u u - ℓI u - ((1 / 2 : ℝ) * Q u u - ℓQ u) =
      (1 / 2 : ℝ) * (I u u - Q u u) - (ℓI u - ℓQ u) := by ring
  rw [hid]
  calc |(1 / 2 : ℝ) * (I u u - Q u u) - (ℓI u - ℓQ u)|
      ≤ |(1 / 2 : ℝ) * (I u u - Q u u)| + |-(ℓI u - ℓQ u)| := by
        simpa [sub_eq_add_neg] using
          abs_add_le ((1 / 2 : ℝ) * (I u u - Q u u)) (-(ℓI u - ℓQ u))
    _ = (1 / 2 : ℝ) * |I u u - Q u u| + |ℓI u - ℓQ u| := by
        rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

end AbstractIntegrationError

/-! ### Section 5.8.1: Sobolev $H^1(\Omega)$ and $W^{1,\infty}(\Omega)$ Norms & Dirichlet Bounds -/

section SobolevNormsAndBridge

/-- Squared $H^1(\Omega)$ norm `‖u‖_{L²(Ω)}² + ‖∇u‖_{L²(Ω)}²`. -/
def h1NormSq {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (eLpNorm u 2 (volume.restrict Ω)).toReal ^ 2 +
    (eLpNorm (fun x ↦ ‖gradient u x‖) 2 (volume.restrict Ω)).toReal ^ 2

theorem h1NormSq_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    h1NormSq Ω u = (eLpNorm u 2 (volume.restrict Ω)).toReal ^ 2 +
      (eLpNorm (fun x ↦ ‖gradient u x‖) 2 (volume.restrict Ω)).toReal ^ 2 := rfl

/-- $H^1(\Omega)$ norm `(‖u‖_{L²(Ω)}² + ‖∇u‖_{L²(Ω)}²) ^ (1 / 2)`. -/
def h1Norm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Real.sqrt (h1NormSq Ω u)

theorem h1Norm_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : h1Norm Ω u = Real.sqrt (h1NormSq Ω u) := rfl

theorem h1Norm_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ h1Norm Ω u := Real.sqrt_nonneg _

theorem h1NormSq_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ h1NormSq Ω u := by
  rw [h1NormSq_def]; positivity

/-- $W^{1,\infty}(\Omega)$ norm `‖u‖_{L^∞(Ω)} + ‖∇u‖_{L^∞(Ω)}`. -/
def w1InfNorm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (eLpNorm u ⊤ (volume.restrict Ω)).toReal +
    (eLpNorm (fun x ↦ ‖gradient u x‖) ⊤ (volume.restrict Ω)).toReal

theorem w1InfNorm_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    w1InfNorm Ω u = (eLpNorm u ⊤ (volume.restrict Ω)).toReal +
      (eLpNorm (fun x ↦ ‖gradient u x‖) ⊤ (volume.restrict Ω)).toReal := rfl

theorem w1InfNorm_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ w1InfNorm Ω u := by
  rw [w1InfNorm_def]; exact add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem eLpNorm_two_le_h1Norm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    (eLpNorm u 2 (volume.restrict Ω)).toReal ≤ h1Norm Ω u := by
  rw [h1Norm_def, h1NormSq_def]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem eLpNorm_gradient_two_le_h1Norm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    (eLpNorm (fun x ↦ ‖gradient u x‖) 2 (volume.restrict Ω)).toReal ≤ h1Norm Ω u := by
  rw [h1Norm_def, h1NormSq_def]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

theorem h1Norm_le_sum_two {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    h1Norm Ω u ≤ (eLpNorm u 2 (volume.restrict Ω)).toReal +
      (eLpNorm (fun x ↦ ‖gradient u x‖) 2 (volume.restrict Ω)).toReal := by
  rw [h1Norm_def, h1NormSq_def]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm u 2 (volume.restrict Ω)),
    ENNReal.toReal_nonneg (a := eLpNorm (fun x ↦ ‖gradient u x‖) 2 (volume.restrict Ω))]

theorem eLpNorm_top_le_w1InfNorm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    (eLpNorm u ⊤ (volume.restrict Ω)).toReal ≤ w1InfNorm Ω u := by
  rw [w1InfNorm_def]; exact le_add_of_nonneg_right ENNReal.toReal_nonneg

theorem eLpNorm_gradient_top_le_w1InfNorm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    (eLpNorm (fun x ↦ ‖gradient u x‖) ⊤ (volume.restrict Ω)).toReal ≤ w1InfNorm Ω u := by
  rw [w1InfNorm_def]; exact le_add_of_nonneg_left ENNReal.toReal_nonneg

/-- Bounded-domain $L^\infty \to L^2$ comparison in `ℝ≥0∞` (`5.decomposition.tex` L116). -/
theorem eLpNorm_two_le_eLpNorm_top_mul_sqrt_volume {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    eLpNorm f 2 (volume.restrict Ω) ≤
      eLpNorm f ⊤ (volume.restrict Ω) * ENNReal.ofReal (Real.sqrt (volume.real Ω)) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := f) (μ := volume.restrict Ω)
    (p := 2) (q := ⊤) le_top (by norm_num)
  have hvol_lt : volume Ω < ⊤ := hΩ.measure_lt_top
  have hpow : (volume.restrict Ω Set.univ) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (⊤ : ℝ≥0∞).toReal) =
      ENNReal.ofReal (Real.sqrt (volume.real Ω)) := by
    rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, ENNReal.toReal_top, div_zero, sub_zero,
      Real.sqrt_eq_rpow, Measure.real_def,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal hvol_lt.ne]
  rwa [hpow] at h

/-- Bounded-domain $L^\infty \to L^2$ real norm comparison:
`‖f‖_{L^2(Ω)} ≤ √(|Ω|) * ‖f‖_{L^∞(Ω)}` (`5.decomposition.tex` L116). -/
theorem toReal_eLpNorm_two_le_sqrt_volume_mul {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (htop : eLpNorm f ⊤ (volume.restrict Ω) ≠ ⊤) :
    (eLpNorm f 2 (volume.restrict Ω)).toReal ≤
      Real.sqrt (volume.real Ω) * (eLpNorm f ⊤ (volume.restrict Ω)).toReal := by
  have h := eLpNorm_two_le_eLpNorm_top_mul_sqrt_volume hΩ f
  have hfin : eLpNorm f ⊤ (volume.restrict Ω) * ENNReal.ofReal (Real.sqrt (volume.real Ω)) ≠ ⊤ :=
    ENNReal.mul_ne_top htop ENNReal.ofReal_ne_top
  have htr := ENNReal.toReal_mono hfin h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), mul_comm] at htr

/-- Finite $L^\infty(\Omega)$ norm on bounded `Ω` implies $L^2(\Omega)$ membership. -/
theorem memLp_two_of_eLpNorm_top_ne_top {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (htop : eLpNorm f ⊤ (volume.restrict Ω) ≠ ⊤) :
    MemLp f 2 (volume.restrict Ω) :=
  (eLpNorm_two_le_eLpNorm_top_mul_sqrt_volume hΩ f).trans_lt
    (ENNReal.mul_lt_top htop.lt_top ENNReal.ofReal_lt_top)

/-- Bounded-domain $W^{1,\infty}(\Omega) \to H^1(\Omega)$ norm comparison:
`‖u‖_{H^1(Ω)} ≤ √(|Ω|) * ‖u‖_{W^{1,∞}(Ω)}`. -/
theorem h1Norm_le_sqrt_volume_mul_w1InfNorm {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : eLpNorm u ⊤ (volume.restrict Ω) ≠ ⊤)
    (hgu : eLpNorm (fun x ↦ ‖gradient u x‖) ⊤ (volume.restrict Ω) ≠ ⊤) :
    h1Norm Ω u ≤ Real.sqrt (volume.real Ω) * w1InfNorm Ω u := by
  have h1 := toReal_eLpNorm_two_le_sqrt_volume_mul hΩ hu
  have h2 := toReal_eLpNorm_two_le_sqrt_volume_mul hΩ hgu
  let V := Real.sqrt (volume.real Ω)
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hw := w1InfNorm_nonneg Ω u
  have hu_r : 0 ≤ (eLpNorm u ⊤ (volume.restrict Ω)).toReal := ENNReal.toReal_nonneg
  have hgu_r : 0 ≤ (eLpNorm (fun x ↦ ‖gradient u x‖) ⊤ (volume.restrict Ω)).toReal :=
    ENNReal.toReal_nonneg
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (mul_nonneg hV hw))
  rw [h1NormSq_def, w1InfNorm_def]
  have ha : (eLpNorm u 2 (volume.restrict Ω)).toReal ^ 2 ≤
      (V * (eLpNorm u ⊤ (volume.restrict Ω)).toReal) ^ 2 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
  have hb : (eLpNorm (fun x ↦ ‖gradient u x‖) 2 (volume.restrict Ω)).toReal ^ 2 ≤
      (V * (eLpNorm (fun x ↦ ‖gradient u x‖) ⊤ (volume.restrict Ω)).toReal) ^ 2 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg h2 2
  have hcross : 0 ≤ (V * (eLpNorm u ⊤ (volume.restrict Ω)).toReal) *
      (V * (eLpNorm (fun x ↦ ‖gradient u x‖) ⊤ (volume.restrict Ω)).toReal) :=
    mul_nonneg (mul_nonneg hV hu_r) (mul_nonneg hV hgu_r)
  calc (eLpNorm u 2 (volume.restrict Ω)).toReal ^ 2 +
        (eLpNorm (fun x ↦ ‖gradient u x‖) 2 (volume.restrict Ω)).toReal ^ 2
      ≤ (V * (eLpNorm u ⊤ (volume.restrict Ω)).toReal) ^ 2 +
        (V * (eLpNorm (fun x ↦ ‖gradient u x‖) ⊤ (volume.restrict Ω)).toReal) ^ 2 :=
        add_le_add ha hb
    _ ≤ (V * ((eLpNorm u ⊤ (volume.restrict Ω)).toReal +
        (eLpNorm (fun x ↦ ‖gradient u x‖) ⊤ (volume.restrict Ω)).toReal)) ^ 2 := by
        linarith [show (V * ((eLpNorm u ⊤ (volume.restrict Ω)).toReal +
            (eLpNorm (fun x ↦ ‖gradient u x‖) ⊤ (volume.restrict Ω)).toReal)) ^ 2 =
          (V * (eLpNorm u ⊤ (volume.restrict Ω)).toReal) ^ 2 +
            (V * (eLpNorm (fun x ↦ ‖gradient u x‖) ⊤ (volume.restrict Ω)).toReal) ^ 2 +
            2 * ((V * (eLpNorm u ⊤ (volume.restrict Ω)).toReal) *
              (V * (eLpNorm (fun x ↦ ‖gradient u x‖) ⊤ (volume.restrict Ω)).toReal)) by ring]

/-- Measurability of `gradient u` on `EuclideanSpace ℝ (Fin d)` for any function `u`. -/
lemma measurable_gradient {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (gradient u) :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.measurable).comp
    (measurable_fderiv ℝ u)

/-- Almost-everywhere strong measurability of `x ↦ ‖gradient u x‖` on any `Ω`. -/
lemma aestronglyMeasurable_gradient_norm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    AEStronglyMeasurable (fun x ↦ ‖gradient u x‖) (volume.restrict Ω) :=
  (continuous_norm.measurable.comp (measurable_gradient u)).aestronglyMeasurable

lemma memLp_gradient_two_of_eLpNorm_top_ne_top {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (htop : eLpNorm (fun x ↦ ‖gradient u x‖) ⊤ (volume.restrict Ω) ≠ ⊤) :
    MemLp (fun x ↦ ‖gradient u x‖) 2 (volume.restrict Ω) :=
  memLp_two_of_eLpNorm_top_ne_top hΩ htop

private lemma integral_norm_mul_le_eLpNorm_two {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, |f x| * |g x| ∂μ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have h_le := MeasureTheory.eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm
    (ContinuousLinearMap.mul ℝ ℝ) hf.abs.aestronglyMeasurable hg.abs.aestronglyMeasurable
    (p := 2) (q := 2) (r := 1)
  have hmul_norm : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
  have hint : Integrable (fun x ↦ |f x| * |g x|) μ := hf.abs.integrable_mul hg.abs
  have heq : ENNReal.ofReal (∫ x, |f x| * |g x| ∂μ) =
      eLpNorm (fun x ↦ ContinuousLinearMap.mul ℝ ℝ |f x| |g x|) 1 μ := by
    rw [show (∫ x, |f x| * |g x| ∂μ) = ∫ x, ‖|f x| * |g x|‖ ∂μ from
        integral_congr_ae (ae_of_all _ fun x ↦
          (Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))).symm),
      eLpNorm_one_eq_lintegral_eNorm, ofReal_integral_norm_eq_lintegral_eNorm hint]
    · refine lintegral_congr fun x ↦ ?_
      simp [ContinuousLinearMap.mul_apply']
    · exact hint.aestronglyMeasurable
  have h1 : ENNReal.ofReal (∫ x, |f x| * |g x| ∂μ) ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
    refine heq.trans_le (h_le.trans ?_)
    have hf_abs : eLpNorm |f| 2 μ = eLpNorm f 2 μ :=
      eLpNorm_congr_norm_ae hf.abs.aestronglyMeasurable hf.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by simp)
    have hg_abs : eLpNorm |g| 2 μ = eLpNorm g 2 μ :=
      eLpNorm_congr_norm_ae hg.abs.aestronglyMeasurable hg.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by simp)
    rw [hf_abs, hg_abs]
    calc ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm f 2 μ * eLpNorm g 2 μ
        ≤ 1 * eLpNorm f 2 μ * eLpNorm g 2 μ := by gcongr
      _ = eLpNorm f 2 μ * eLpNorm g 2 μ := by rw [one_mul]
  have hfin : eLpNorm f 2 μ * eLpNorm g 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top
  rw [← ENNReal.ofReal_toReal hfin, ENNReal.toReal_mul,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at h1
  exact h1

/-- Cauchy–Schwarz bound for `l2Inner μ f g` via `L²(μ)` norms. -/
theorem l2Inner_le_eLpNorm_two {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |l2Inner μ f g| ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  rw [l2Inner_def, ← Real.norm_eq_abs]
  calc ‖∫ x, f x * g x ∂μ‖ ≤ ∫ x, ‖f x * g x‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x, |f x| * |g x| ∂μ := integral_congr_ae (ae_of_all μ fun x ↦ by simp)
    _ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := integral_norm_mul_le_eLpNorm_two hf hg

/-- **Boundedness of `dirichletWeakBilinear` in $H^1(\Omega)$** (`5.decomposition.tex` L113):
`|dirichletWeakBilinear (volume.restrict Ω) u v| ≤ h1Norm Ω u * h1Norm Ω v`. -/
theorem abs_dirichletWeakBilinear_le {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLp (fun x ↦ ‖gradient u x‖) 2 (volume.restrict Ω))
    (hv : MemLp (fun x ↦ ‖gradient v x‖) 2 (volume.restrict Ω)) :
    |dirichletWeakBilinear (volume.restrict Ω) u v| ≤
        (eLpNorm (fun x ↦ ‖gradient u x‖) 2 (volume.restrict Ω)).toReal *
          (eLpNorm (fun x ↦ ‖gradient v x‖) 2 (volume.restrict Ω)).toReal ∧
      |dirichletWeakBilinear (volume.restrict Ω) u v| ≤ h1Norm Ω u * h1Norm Ω v := by
  have hint_prod : Integrable (fun x ↦ |‖gradient u x‖| * |‖gradient v x‖|) (volume.restrict Ω) :=
    hu.abs.integrable_mul hv.abs
  have h1 : |dirichletWeakBilinear (volume.restrict Ω) u v| ≤
      (eLpNorm (fun x ↦ ‖gradient u x‖) 2 (volume.restrict Ω)).toReal *
        (eLpNorm (fun x ↦ ‖gradient v x‖) 2 (volume.restrict Ω)).toReal := by
    rw [dirichletWeakBilinear_def, ← Real.norm_eq_abs]
    calc ‖∫ x, ⟪gradient u x, gradient v x⟫_ℝ ∂(volume.restrict Ω)‖
        ≤ ∫ x, ‖⟪gradient u x, gradient v x⟫_ℝ‖ ∂(volume.restrict Ω) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, |‖gradient u x‖| * |‖gradient v x‖| ∂(volume.restrict Ω) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint_prod
            (ae_of_all _ fun x ↦ ?_)
          simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (gradient u x) (gradient v x)
      _ ≤ (eLpNorm (fun x ↦ ‖gradient u x‖) 2 (volume.restrict Ω)).toReal *
            (eLpNorm (fun x ↦ ‖gradient v x‖) 2 (volume.restrict Ω)).toReal :=
          integral_norm_mul_le_eLpNorm_two hu hv
  exact ⟨h1, h1.trans (mul_le_mul (eLpNorm_gradient_two_le_h1Norm Ω u)
    (eLpNorm_gradient_two_le_h1Norm Ω v) ENNReal.toReal_nonneg (h1Norm_nonneg Ω u))⟩

/-- Boundedness of `dirichletWeakLinear` in $H^1(\Omega)$. -/
theorem abs_dirichletWeakLinear_le {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {f v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hv : MemLp v 2 (volume.restrict Ω)) :
    |dirichletWeakLinear (volume.restrict Ω) f v| ≤
      (eLpNorm f 2 (volume.restrict Ω)).toReal * h1Norm Ω v := by
  rw [dirichletWeakLinear_def]
  exact (l2Inner_le_eLpNorm_two hf hv).trans
    (mul_le_mul_of_nonneg_left (eLpNorm_two_le_h1Norm Ω v) ENNReal.toReal_nonneg)

private lemma integrable_inner_gradient {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLp (fun x ↦ ‖gradient u x‖) 2 (volume.restrict Ω))
    (hv : MemLp (fun x ↦ ‖gradient v x‖) 2 (volume.restrict Ω)) :
    Integrable (fun x ↦ ⟪gradient u x, gradient v x⟫_ℝ) (volume.restrict Ω) := by
  have hcont : Continuous
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ⟪p.1, p.2⟫_ℝ) :=
    continuous_fst.inner continuous_snd
  have hm : AEStronglyMeasurable (fun x ↦ ⟪gradient u x, gradient v x⟫_ℝ) (volume.restrict Ω) :=
    (hcont.measurable.comp
      ((measurable_gradient u).prodMk (measurable_gradient v))).aestronglyMeasurable
  refine (hu.integrable_mul hv).mono' hm (ae_of_all _ fun x ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (gradient u x) (gradient v x)

private lemma gradient_sub_ae {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ᵐ x ∂μ, DifferentiableAt ℝ u x) (hv : ∀ᵐ x ∂μ, DifferentiableAt ℝ v x) :
    ∀ᵐ x ∂μ, gradient (fun z ↦ u z - v z) x = gradient u x - gradient v x := by
  filter_upwards [hu, hv] with x hux hvx
  rw [gradient, gradient, gradient, show (fun z ↦ u z - v z) = u - v from rfl,
    fderiv_sub hux hvx, map_sub]

/-- Difference linearity on the left for `dirichletWeakBilinear` on a.e.-differentiable $H^1$
functions. -/
theorem dirichletWeakBilinear_sub_left {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {u v w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hdu : ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ u x)
    (hdv : ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ v x)
    (hu : MemLp (fun x ↦ ‖gradient u x‖) 2 (volume.restrict Ω))
    (hv : MemLp (fun x ↦ ‖gradient v x‖) 2 (volume.restrict Ω))
    (hw : MemLp (fun x ↦ ‖gradient w x‖) 2 (volume.restrict Ω)) :
    dirichletWeakBilinear (volume.restrict Ω) u w -
        dirichletWeakBilinear (volume.restrict Ω) v w =
      dirichletWeakBilinear (volume.restrict Ω) (fun x ↦ u x - v x) w := by
  rw [dirichletWeakBilinear_def, dirichletWeakBilinear_def, dirichletWeakBilinear_def,
    ← integral_sub (integrable_inner_gradient Ω hu hw) (integrable_inner_gradient Ω hv hw)]
  refine integral_congr_ae ((gradient_sub_ae hdu hdv).mono fun x hx ↦ ?_)
  dsimp only; rw [hx, inner_sub_left]

/-- Difference linearity on the right for `dirichletWeakBilinear` on a.e.-differentiable $H^1$
functions. -/
theorem dirichletWeakBilinear_sub_right {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {u v w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hdu : ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ u x)
    (hdv : ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ v x)
    (hu : MemLp (fun x ↦ ‖gradient u x‖) 2 (volume.restrict Ω))
    (hv : MemLp (fun x ↦ ‖gradient v x‖) 2 (volume.restrict Ω))
    (hw : MemLp (fun x ↦ ‖gradient w x‖) 2 (volume.restrict Ω)) :
    dirichletWeakBilinear (volume.restrict Ω) w u -
        dirichletWeakBilinear (volume.restrict Ω) w v =
      dirichletWeakBilinear (volume.restrict Ω) w (fun x ↦ u x - v x) := by
  rw [dirichletWeakBilinear_def, dirichletWeakBilinear_def, dirichletWeakBilinear_def,
    ← integral_sub (integrable_inner_gradient Ω hw hu) (integrable_inner_gradient Ω hw hv)]
  refine integral_congr_ae ((gradient_sub_ae hdu hdv).mono fun x hx ↦ ?_)
  dsimp only; rw [hx, inner_sub_right]

/-- Difference linearity for `dirichletWeakLinear` on $L^2(\Omega)$ functions. -/
theorem dirichletWeakLinear_sub {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {f u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω))
    (hu : MemLp u 2 (volume.restrict Ω)) (hv : MemLp v 2 (volume.restrict Ω)) :
    dirichletWeakLinear (volume.restrict Ω) f u - dirichletWeakLinear (volume.restrict Ω) f v =
      dirichletWeakLinear (volume.restrict Ω) f (fun x ↦ u x - v x) := by
  rw [dirichletWeakLinear_def, dirichletWeakLinear_def, dirichletWeakLinear_def]
  exact (l2Inner_sub_right (hf.integrable_mul hu) (hf.integrable_mul hv)).symm

/-- **Dirichlet weak integration error bound** (`5.decomposition.tex` L90–94, L113):
bounds `|dirichletWeakBilinear (volume.restrict Ω) u u - Q u u|` using $H^1(\Omega)$ norms for the
continuous bilinear form and $W^{1,\infty}(\Omega)$ norms for the quadrature `Q` on an
`AddSubgroup` `U` containing `u` and `v`. -/
theorem dirichletWeakBilinear_integration_error_bound {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : AddSubgroup (EuclideanSpace ℝ (Fin d) → ℝ))
    (Q : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    {C_Q : ℝ}
    (hQ_add_l : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Q (x + y) z = Q x z + Q y z)
    (hQ_add_r : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Q x (y + z) = Q x y + Q x z)
    (hQ_bd : ∀ x ∈ U, ∀ y ∈ U, |Q x y| ≤ C_Q * w1InfNorm Ω x * w1InfNorm Ω y)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (huU : u ∈ U) (hvU : v ∈ U)
    (hdu : ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ u x)
    (hdv : ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ v x)
    (hgu : MemLp (fun x ↦ ‖gradient u x‖) 2 (volume.restrict Ω))
    (hgv : MemLp (fun x ↦ ‖gradient v x‖) 2 (volume.restrict Ω)) :
    |dirichletWeakBilinear (volume.restrict Ω) u u - Q u u| ≤
      (h1Norm Ω (fun x ↦ u x - v x) * h1Norm Ω u + h1Norm Ω v * h1Norm Ω (fun x ↦ u x - v x)) +
      C_Q * (w1InfNorm Ω (fun x ↦ u x - v x) * w1InfNorm Ω v +
        w1InfNorm Ω u * w1InfNorm Ω (fun x ↦ u x - v x)) +
      |dirichletWeakBilinear (volume.restrict Ω) v v - Q v v| := by
  let I := dirichletWeakBilinear (volume.restrict Ω)
  have huvU : (fun x ↦ u x - v x) ∈ U := U.sub_mem huU hvU
  have hguv : MemLp (fun x ↦ ‖gradient (fun z ↦ u z - v z) x‖) 2 (volume.restrict Ω) := by
    refine (hgu.add hgv).mono' (aestronglyMeasurable_gradient_norm Ω _) ?_
    filter_upwards [gradient_sub_ae hdu hdv] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hx]
    exact norm_sub_le (gradient u x) (gradient v x)
  have hIl := dirichletWeakBilinear_sub_left Ω hdu hdv hgu hgv hgu (w := u)
  have hIr := dirichletWeakBilinear_sub_right Ω hdu hdv hgu hgv hgv (w := v)
  have hQl : Q u v - Q v v = Q (fun x ↦ u x - v x) v := by
    have hadd := hQ_add_l (fun x ↦ u x - v x) huvU v hvU v hvU
    rw [show (fun x ↦ u x - v x) + v = u from funext fun x ↦ sub_add_cancel _ _] at hadd
    linarith
  have hQr : Q u u - Q u v = Q u (fun x ↦ u x - v x) := by
    have hadd := hQ_add_r u huU (fun x ↦ u x - v x) huvU v hvU
    rw [show (fun x ↦ u x - v x) + v = u from funext fun x ↦ sub_add_cancel _ _] at hadd
    linarith
  have htri : |I u u - Q u u| ≤
      |I (fun x ↦ u x - v x) u| + |I v (fun x ↦ u x - v x)| + |I v v - Q v v| +
        |Q (fun x ↦ u x - v x) v| + |Q u (fun x ↦ u x - v x)| :=
    bilinear_integration_error_triangle_of_sub I Q u v hIl hIr hQl hQr
  have b1 := (abs_dirichletWeakBilinear_le Ω hguv hgu).2
  have b2 := (abs_dirichletWeakBilinear_le Ω hgv hguv).2
  have q1 := hQ_bd (fun x ↦ u x - v x) huvU v hvU
  have q2 := hQ_bd u huU (fun x ↦ u x - v x) huvU
  change |I u u - Q u u| ≤ _
  linarith

end SobolevNormsAndBridge

/-! ### Section 5.8.1: $\mathcal{A}^\alpha$ Lipschitz Regularity & $O(n^{-1})$ Integration Bounds -/

section ConvergenceRatesAndIntegration

open NeuralNetwork (ANN)

/-- Every `ρ ∈ \mathcal{A}^\alpha` (`α > 0`) has globally bounded first derivative `deriv ρ` on `ℝ`
(`5.decomposition.tex` L116). -/
theorem exists_bound_deriv_of_inAsymptoticClass {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) : ∃ M : ℝ, ∀ t : ℝ, |deriv ρ t| ≤ M := by
  have htop := tendsto_deriv_atTop_slantSlopePos hα hρ
  have hbot := tendsto_deriv_atBot_slantSlopeNeg hα hρ
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (htop.eventually (Metric.ball_mem_nhds _ zero_lt_one))
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (hbot.eventually (Metric.ball_mem_nhds _ zero_lt_one))
  let A : ℝ := min R₂ R₁
  let B : ℝ := max R₂ R₁
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc (a := A) (b := B)).bddAbove_image hρ.continuous_deriv.abs.continuousOn
  refine ⟨max M₀ (max (|slantSlopePos ρ| + 1) (|slantSlopeNeg ρ| + 1)), fun t ↦ ?_⟩
  by_cases ht₁ : R₁ ≤ t
  · have hb := hR₁ t ht₁; rw [Real.dist_eq] at hb
    have htri : |deriv ρ t| ≤ |deriv ρ t - slantSlopePos ρ| + |slantSlopePos ρ| := by
      simpa using abs_add_le (deriv ρ t - slantSlopePos ρ) (slantSlopePos ρ)
    exact (htri.trans (by linarith)).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  · by_cases ht₂ : t ≤ R₂
    · have hb := hR₂ t ht₂; rw [Real.dist_eq] at hb
      have htri : |deriv ρ t| ≤ |deriv ρ t - slantSlopeNeg ρ| + |slantSlopeNeg ρ| := by
        simpa using abs_add_le (deriv ρ t - slantSlopeNeg ρ) (slantSlopeNeg ρ)
      exact (htri.trans (by linarith)).trans (le_trans (le_max_right _ _) (le_max_right _ _))
    · have htA : A ≤ t := le_trans (min_le_left _ _) (not_le.mp ht₂).le
      have htB : t ≤ B := le_trans (not_le.mp ht₁).le (le_max_right _ _)
      exact (hM₀ ⟨t, ⟨htA, htB⟩, rfl⟩).trans (le_max_left _ _)

/-- Every `ρ ∈ \mathcal{A}^\alpha` (`α > 0`) has globally Lipschitz `ρ` and `deriv ρ` on `ℝ`
(`5.decomposition.tex` L116). -/
theorem exists_lipschitzWith_of_inAsymptoticClass {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) :
    ∃ K_ρ K_ρ' : ℝ≥0, LipschitzWith K_ρ ρ ∧ LipschitzWith K_ρ' (deriv ρ) := by
  obtain ⟨M₁, hM₁⟩ := exists_bound_deriv_of_inAsymptoticClass hα hρ
  obtain ⟨M₂, hM₂⟩ := hρ.exists_bound_secondDeriv
  let K₁ : ℝ≥0 := ⟨max M₁ 0, le_max_right _ _⟩
  let K₂ : ℝ≥0 := ⟨max M₂ 0, le_max_right _ _⟩
  refine ⟨K₁, K₂, lipschitzWith_of_nnNorm_deriv_le hρ.diff_one fun t ↦ ?_,
    lipschitzWith_of_nnNorm_deriv_le hρ.diff_two fun t ↦ ?_⟩
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]; exact (hM₁ t).trans (le_max_left _ _)
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]; exact (hM₂.2 t).trans (le_max_left _ _)

private lemma eLpNorm_top_continuous_ne_top_of_bounded {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    eLpNorm f ⊤ (volume.restrict Ω) ≠ ⊤ := by
  obtain ⟨C, hC⟩ := hΩ.isCompact_closure.bddAbove_image hf.abs.continuousOn
  refine ne_top_of_le_ne_top ?_
    (eLpNorm_mono_measure f (Measure.restrict_mono subset_closure le_rfl))
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  refine (eLpNormEssSup_lt_top_of_ae_bound (C := C) ?_).ne
  rw [ae_restrict_iff' isClosed_closure.measurableSet]
  exact ae_of_all _ fun x hx ↦ by simpa [Real.norm_eq_abs] using hC ⟨x, hx, rfl⟩

private lemma toReal_eLpNorm_sub_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : eLpNorm f ⊤ μ ≠ ⊤) (hg : eLpNorm g ⊤ μ ≠ ⊤) :
    (eLpNorm (fun x ↦ f x - g x) ⊤ μ).toReal ≤
      (eLpNorm f ⊤ μ).toReal + (eLpNorm g ⊤ μ).toReal := by
  have hle := eLpNorm_sub_le (f := f) (g := g) (μ := μ) (p := ⊤) le_top
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) hle).trans_eq
    (ENNReal.toReal_add hf hg)

private lemma eLpNorm_gradient_nnRealize_bound {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) (Ω : Set (EuclideanSpace ℝ (Fin d))) {σ : ℝ → ℝ} {K_σ : ℝ≥0}
    (hσ : LipschitzWith K_σ σ) {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hder : ∀ t : ℝ, |deriv σ t| ≤ M₀) :
    eLpNorm (fun x ↦ ‖gradient (nnRealize Φ hin hout σ) x‖) ⊤ (volume.restrict Ω) ≤
      ENNReal.ofReal (Real.sqrt d * (prop2CTheta Φ Φ.length * M₀ ^ Φ.hiddenLength)) := by
  have hm_top : eLpNorm (deriv σ) ⊤ volume ≤ ENNReal.ofReal M₀ := by
    rw [eLpNorm_exponent_top (aestronglyMeasurable_deriv σ volume)]
    exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun t ↦ by
      simpa [Real.norm_eq_abs] using hder t)
  have hM'_le : (eLpNorm (deriv σ) ⊤ volume).toReal ≤ M₀ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm_top).trans_eq (ENNReal.toReal_ofReal hM₀)
  refine (eLpNorm_gradient_nnRealize_le Φ hin hout Ω hσ).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ENNReal.toReal_nonneg hM'_le _) (prop2CTheta_nonneg Φ Φ.length))
    (Real.sqrt_nonneg d)

/-- Any activation function `ρ ∈ \mathcal{A}^\alpha` is `C^1` on `ℝ`. -/
theorem contDiff_one_of_inAsymptoticClass {α : ℝ} {ρ : ℝ → ℝ}
    (hρ : InAsymptoticClass α ρ) : ContDiff ℝ 1 ρ :=
  contDiff_one_iff_deriv.mpr ⟨hρ.diff_one, hρ.continuous_deriv⟩

/-- **Combined approximation rate for smooth vs CPWL neural networks** (`5.decomposition.tex`
L113–120): for `ρ ∈ \mathcal{A}^\alpha` satisfying global `L^∞` tangent bounds
`HasTangentBounds ρ P ⊤ A B`, any network `Φ`, and bounded `Ω ⊆ ℝ^d`, there exist
`n`-independent constants such that for all `n ≥ P.z`, there is `π ∈ cpwlApproxSpace ρ n`
achieving `O(n⁻²)` error on values (`L^∞(Ω)` and `L^2(Ω)`), `O(n⁻¹)` error on gradients
(`L^∞(Ω)` and `L^2(Ω)`), `O(n⁻¹)` error in `W^{1,∞}(Ω)` and `H^1(Ω)`, and uniform-in-`n`
bounds in `W^{1,∞}(Ω)` and `H^1(Ω)` on both `u_ρ` and `u_π`. -/
theorem approx_rate_nnRealize {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    {α : ℝ} (hα : 0 < α) {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ)
    (P : CompatiblePartition ρ) {A B : ℝ} (htb : HasTangentBounds ρ P ⊤ A B) :
    ∃ C_v_inf C_v_2 C_g_inf C_g_2 C_w1 C_h1 B_w1 B_h1 : ℝ,
      0 ≤ C_v_inf ∧ 0 ≤ C_v_2 ∧ 0 ≤ C_g_inf ∧ 0 ≤ C_g_2 ∧
      0 ≤ C_w1 ∧ 0 ≤ C_h1 ∧ 0 ≤ B_w1 ∧ 0 ≤ B_h1 ∧
      ∀ {n : ℕ}, P.z ≤ n →
        ∃ π ∈ cpwlApproxSpace ρ n,
          let u_ρ := nnRealize Φ hin hout ρ
          let u_π := nnRealize Φ hin hout π
          TauCeti.IsPiecewiseAffineOn π Set.univ ∧ Continuous π ∧
          (∃ K_π : ℝ≥0, LipschitzWith K_π π) ∧
          (∀ᵐ x ∂volume, DifferentiableAt ℝ u_ρ x ∧ DifferentiableAt ℝ u_π x) ∧
          MemLp u_ρ 2 (volume.restrict Ω) ∧ MemLp u_π 2 (volume.restrict Ω) ∧
          MemLp (fun x ↦ ‖gradient u_ρ x‖) 2 (volume.restrict Ω) ∧
          MemLp (fun x ↦ ‖gradient u_π x‖) 2 (volume.restrict Ω) ∧
          eLpNorm u_ρ ⊤ (volume.restrict Ω) ≠ ⊤ ∧
          eLpNorm u_π ⊤ (volume.restrict Ω) ≠ ⊤ ∧
          eLpNorm (fun x ↦ ‖gradient u_ρ x‖) ⊤ (volume.restrict Ω) ≠ ⊤ ∧
          eLpNorm (fun x ↦ ‖gradient u_π x‖) ⊤ (volume.restrict Ω) ≠ ⊤ ∧
          (eLpNorm (fun x ↦ u_ρ x - u_π x) ⊤ (volume.restrict Ω)).toReal ≤
            C_v_inf / (n : ℝ) ^ 2 ∧
          (eLpNorm (fun x ↦ u_ρ x - u_π x) 2 (volume.restrict Ω)).toReal ≤
            C_v_2 / (n : ℝ) ^ 2 ∧
          (eLpNorm (fun x ↦ ‖gradient (fun z ↦ u_ρ z - u_π z) x‖) ⊤
            (volume.restrict Ω)).toReal ≤ C_g_inf / (n : ℝ) ∧
          (eLpNorm (fun x ↦ ‖gradient (fun z ↦ u_ρ z - u_π z) x‖) 2
            (volume.restrict Ω)).toReal ≤ C_g_2 / (n : ℝ) ∧
          w1InfNorm Ω (fun x ↦ u_ρ x - u_π x) ≤ C_w1 / (n : ℝ) ∧
          h1Norm Ω (fun x ↦ u_ρ x - u_π x) ≤ C_h1 / (n : ℝ) ∧
          w1InfNorm Ω u_ρ ≤ B_w1 ∧ h1Norm Ω u_ρ ≤ B_h1 ∧
          w1InfNorm Ω u_π ≤ B_w1 ∧ h1Norm Ω u_π ≤ B_h1 := by
  obtain ⟨M₀_raw, hM₀_raw⟩ := exists_bound_deriv_of_inAsymptoticClass hα hρ
  obtain ⟨K_ρ, K_ρ', hKρ, hKρ'⟩ := exists_lipschitzWith_of_inAsymptoticClass hα hρ
  let M₀ : ℝ := max M₀_raw 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hder_ρ : ∀ t : ℝ, |deriv ρ t| ≤ M₀ := fun t ↦ (hM₀_raw t).trans (le_max_left _ _)
  let u_ρ := nnRealize Φ hin hout ρ
  have huρ_cont : Continuous u_ρ := continuous_nnRealize Φ hin hout hρ.continuous
  have huρ_top_ne : eLpNorm u_ρ ⊤ (volume.restrict Ω) ≠ ⊤ :=
    eLpNorm_top_continuous_ne_top_of_bounded hΩ huρ_cont
  have huρ_grad_bd := eLpNorm_gradient_nnRealize_bound Φ hin hout Ω hKρ hM₀ hder_ρ
  have huρ_grad_ne : eLpNorm (fun x ↦ ‖gradient u_ρ x‖) ⊤ (volume.restrict Ω) ≠ ⊤ :=
    (huρ_grad_bd.trans_lt ENNReal.ofReal_lt_top).ne
  have hr_half : 1 / (2 + α) < (1 / 2 : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hNhalf_ne : eLpNorm (deriv (deriv ρ)) (1 / 2) volume ≠ ⊤ := by
    rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by simp]
    exact (memLp_secondDeriv hα hρ hr_half).eLpNorm_lt_top.ne
  have hNtop_ne : eLpNorm (deriv (deriv ρ)) ⊤ volume ≠ ⊤ :=
    (memLp_secondDeriv_top hρ).eLpNorm_lt_top.ne
  let Z : ℝ := (P.z * max P.nonLinearCount 1 : ℝ)
  let Nhalf : ℝ := (eLpNorm (deriv (deriv ρ)) (1 / 2) volume).toReal
  let Ntop : ℝ := (eLpNorm (deriv (deriv ρ)) ⊤ volume).toReal
  let D₀ : ℝ := Z ^ 2 * A * Nhalf
  let D₁ : ℝ := Z * B * Nhalf ^ (1 / 2 : ℝ) * Ntop ^ (1 / 2 : ℝ)
  have hD₀ : 0 ≤ D₀ := mul_nonneg (mul_nonneg (sq_nonneg Z) htb.nonneg_A) ENNReal.toReal_nonneg
  have hD₁ : 0 ≤ D₁ := mul_nonneg (mul_nonneg (mul_nonneg (by positivity) htb.nonneg_B)
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  let M_ρ' : ℝ := (eLpNorm (deriv ρ) ⊤ volume).toReal
  let C₁ : ℝ := prop2C1 Φ K_ρ Φ.length
  let C₂_max : ℝ := prop2C2 Φ K_ρ K_ρ' M_ρ' M₀ Φ.length
  let C₃_max : ℝ := prop2C3 Φ M_ρ' M₀ Φ.length
  have hC₁ : 0 ≤ C₁ := prop2C1_nonneg Φ K_ρ.coe_nonneg Φ.length
  have hC₂m : 0 ≤ C₂_max := prop2C2_nonneg Φ K_ρ.coe_nonneg K_ρ'.coe_nonneg
    ENNReal.toReal_nonneg hM₀ Φ.length
  have hC₃m : 0 ≤ C₃_max := prop2C3_nonneg Φ ENNReal.toReal_nonneg hM₀ Φ.length
  let C_v_inf : ℝ := C₁ * D₀
  let C_g_inf : ℝ := Real.sqrt d * C₂_max * D₀ + Real.sqrt d * C₃_max * D₁
  let V : ℝ := Real.sqrt (volume.real Ω)
  let C_v_2 : ℝ := V * C_v_inf
  let C_g_2 : ℝ := V * C_g_inf
  let C_w1 : ℝ := C_v_inf + C_g_inf
  let C_h1 : ℝ := V * C_w1
  let B_grad : ℝ := Real.sqrt d * (prop2CTheta Φ Φ.length * M₀ ^ Φ.hiddenLength)
  let B_w1 : ℝ := ((eLpNorm u_ρ ⊤ (volume.restrict Ω)).toReal + C_v_inf) + B_grad
  let B_h1 : ℝ := V * B_w1
  have hCvinf : 0 ≤ C_v_inf := mul_nonneg hC₁ hD₀
  have hCginf : 0 ≤ C_g_inf := add_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC₂m) hD₀)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC₃m) hD₁)
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hBgrad : 0 ≤ B_grad := mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (prop2CTheta_nonneg Φ Φ.length) (pow_nonneg hM₀ _))
  have hBw1 : 0 ≤ B_w1 := add_nonneg (add_nonneg ENNReal.toReal_nonneg hCvinf) hBgrad
  refine ⟨C_v_inf, C_v_2, C_g_inf, C_g_2, C_w1, C_h1, B_w1, B_h1,
    hCvinf, mul_nonneg hV hCvinf, hCginf, mul_nonneg hV hCginf, add_nonneg hCvinf hCginf,
    mul_nonneg hV (add_nonneg hCvinf hCginf), hBw1, mul_nonneg hV hBw1, fun {n} hn ↦ ?_⟩
  obtain ⟨π, hπ_mem, hπ_pa, hπ_cont, -, hπ_lip_gen, hπ_val, hπ_der⟩ :=
    prop_cpwl_exists_top hα hρ P htb hn
  obtain ⟨hder_π, hM₀_nonneg, hKπ⟩ := hπ_lip_gen hder_ρ
  let K_π : ℝ≥0 := ⟨M₀, hM₀_nonneg⟩
  have h2_le_n : 2 ≤ n := P.z_ge_two.trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hNhalf_eq : eLpNorm (deriv (deriv ρ)) (1 / 2) volume = ENNReal.ofReal Nhalf :=
    (ENNReal.ofReal_toReal hNhalf_ne).symm
  have hNtop_eq : eLpNorm (deriv (deriv ρ)) ⊤ volume = ENNReal.ofReal Ntop :=
    (ENNReal.ofReal_toReal hNtop_ne).symm
  have hρπ_val_le : eLpNorm (fun t ↦ ρ t - π t) ⊤ volume ≤ ENNReal.ofReal (D₀ / (n : ℝ) ^ 2) := by
    refine hπ_val.trans_eq ?_
    rw [hNhalf_eq, ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (sq_nonneg Z) htb.nonneg_A)
      (sq_nonneg _))]
    congr 1; dsimp [D₀, Z]; ring
  have hρπ_der_le : eLpNorm (fun t ↦ deriv ρ t - deriv π t) ⊤ volume ≤
      ENNReal.ofReal (D₁ / (n : ℝ)) := by
    refine hπ_der.trans_eq ?_
    rw [hNhalf_eq, hNtop_eq, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (by positivity) htb.nonneg_B) hn_pos.le),
      ← ENNReal.ofReal_mul (mul_nonneg
        (div_nonneg (mul_nonneg (by positivity) htb.nonneg_B) hn_pos.le)
        (Real.rpow_nonneg ENNReal.toReal_nonneg _))]
    congr 1; dsimp [D₁, Z]; ring
  have hρπ_val_ne : eLpNorm (fun t ↦ ρ t - π t) ⊤ volume ≠ ⊤ :=
    (hρπ_val_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hpn := prop_nns Φ hin hout Ω hKρ hKρ' hKπ hρπ_val_ne
  obtain ⟨hdiff, hval_le, -, hgrad_le, _⟩ := hpn
  let u_π := nnRealize Φ hin hout π
  have huπ_cont : Continuous u_π := continuous_nnRealize Φ hin hout hπ_cont
  have huπ_top_ne : eLpNorm u_π ⊤ (volume.restrict Ω) ≠ ⊤ :=
    eLpNorm_top_continuous_ne_top_of_bounded hΩ huπ_cont
  have huπ_grad_bd := eLpNorm_gradient_nnRealize_bound Φ hin hout Ω hKπ hM₀ hder_π
  have huπ_grad_ne : eLpNorm (fun x ↦ ‖gradient u_π x‖) ⊤ (volume.restrict Ω) ≠ ⊤ :=
    (huπ_grad_bd.trans_lt ENNReal.ofReal_lt_top).ne
  have hu_v_le : eLpNorm (fun x ↦ u_ρ x - u_π x) ⊤ (volume.restrict Ω) ≤
      ENNReal.ofReal (C_v_inf / (n : ℝ) ^ 2) := by
    refine hval_le.trans ((mul_le_mul_of_nonneg_left hρπ_val_le bot_le).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hC₁]; congr 1; dsimp [C_v_inf]; ring
  have hu_v_real : (eLpNorm (fun x ↦ u_ρ x - u_π x) ⊤ (volume.restrict Ω)).toReal ≤
      C_v_inf / (n : ℝ) ^ 2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu_v_le).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg hCvinf (sq_nonneg _)))
  have hu_v_ne : eLpNorm (fun x ↦ u_ρ x - u_π x) ⊤ (volume.restrict Ω) ≠ ⊤ :=
    (hu_v_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hu_v_2 : (eLpNorm (fun x ↦ u_ρ x - u_π x) 2 (volume.restrict Ω)).toReal ≤
      C_v_2 / (n : ℝ) ^ 2 := by
    refine (toReal_eLpNorm_two_le_sqrt_volume_mul hΩ hu_v_ne).trans ?_
    exact (mul_le_mul_of_nonneg_left hu_v_real hV).trans_eq (by dsimp [C_v_2]; ring)
  have hMπ_le : (eLpNorm (deriv π) ⊤ volume).toReal ≤ M₀ := by
    have ht : eLpNorm (deriv π) ⊤ volume ≤ ENNReal.ofReal M₀ := by
      rw [eLpNorm_exponent_top (aestronglyMeasurable_deriv π volume)]
      exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun t ↦ by
        simpa [Real.norm_eq_abs] using hder_π t)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq (ENNReal.toReal_ofReal hM₀)
  have hC₂_le : prop2C2 Φ K_ρ K_ρ' M_ρ' (eLpNorm (deriv π) ⊤ volume).toReal Φ.length ≤ C₂_max :=
    prop2C2_mono Φ K_ρ.coe_nonneg le_rfl K_ρ'.coe_nonneg le_rfl ENNReal.toReal_nonneg le_rfl
      ENNReal.toReal_nonneg hMπ_le Φ.length
  have hC₃_le : prop2C3 Φ M_ρ' (eLpNorm (deriv π) ⊤ volume).toReal Φ.length ≤ C₃_max :=
    prop2C3_mono Φ ENNReal.toReal_nonneg le_rfl ENNReal.toReal_nonneg hMπ_le Φ.length
  have hgrad_congr : eLpNorm (fun x ↦ ‖gradient (fun z ↦ u_ρ z - u_π z) x‖) ⊤
        (volume.restrict Ω) =
      eLpNorm (fun x ↦ ‖gradient u_ρ x - gradient u_π x‖) ⊤ (volume.restrict Ω) := by
    have hae := gradient_sub_ae (μ := volume.restrict Ω) (u := u_ρ) (v := u_π)
      (ae_restrict_of_ae (s := Ω) (hdiff.mono fun _ h ↦ h.1))
      (ae_restrict_of_ae (s := Ω) (hdiff.mono fun _ h ↦ h.2))
    refine eLpNorm_congr_ae (hae.mono fun x hx ↦ ?_)
    dsimp only; rw [hx]
  have hD₀_div : D₀ / (n : ℝ) ^ 2 ≤ D₀ / (n : ℝ) :=
    div_le_div_of_nonneg_left hD₀ hn_pos hn_le_sq
  have hgrad_top_le : eLpNorm (fun x ↦ ‖gradient (fun z ↦ u_ρ z - u_π z) x‖) ⊤
        (volume.restrict Ω) ≤ ENNReal.ofReal (C_g_inf / (n : ℝ)) := by
    rw [hgrad_congr]
    refine hgrad_le.trans ?_
    have h1 : ENNReal.ofReal (Real.sqrt d *
          prop2C2 Φ K_ρ K_ρ' M_ρ' (eLpNorm (deriv π) ⊤ volume).toReal Φ.length) *
          eLpNorm (fun t ↦ ρ t - π t) ⊤ volume ≤
        ENNReal.ofReal (Real.sqrt d * C₂_max * (D₀ / (n : ℝ))) := by
      refine (mul_le_mul (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hC₂_le
        (Real.sqrt_nonneg _))) (hρπ_val_le.trans (ENNReal.ofReal_le_ofReal hD₀_div))
        bot_le bot_le).trans_eq ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) hC₂m)]
    have h2 : ENNReal.ofReal (Real.sqrt d *
          prop2C3 Φ M_ρ' (eLpNorm (deriv π) ⊤ volume).toReal Φ.length) *
          eLpNorm (fun t ↦ deriv ρ t - deriv π t) ⊤ volume ≤
        ENNReal.ofReal (Real.sqrt d * C₃_max * (D₁ / (n : ℝ))) := by
      refine (mul_le_mul (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hC₃_le
        (Real.sqrt_nonneg _))) hρπ_der_le bot_le bot_le).trans_eq ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) hC₃m)]
    refine (add_le_add h1 h2).trans_eq ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC₂m)
        (div_nonneg hD₀ hn_pos.le)) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC₃m)
        (div_nonneg hD₁ hn_pos.le))]
    congr 1; dsimp [C_g_inf]; ring
  have hgrad_top_ne : eLpNorm (fun x ↦ ‖gradient (fun z ↦ u_ρ z - u_π z) x‖) ⊤
      (volume.restrict Ω) ≠ ⊤ := (hgrad_top_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hgrad_top_real : (eLpNorm (fun x ↦ ‖gradient (fun z ↦ u_ρ z - u_π z) x‖) ⊤
      (volume.restrict Ω)).toReal ≤ C_g_inf / (n : ℝ) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hgrad_top_le).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg hCginf hn_pos.le))
  have hgrad_2_real : (eLpNorm (fun x ↦ ‖gradient (fun z ↦ u_ρ z - u_π z) x‖) 2
      (volume.restrict Ω)).toReal ≤ C_g_2 / (n : ℝ) := by
    refine (toReal_eLpNorm_two_le_sqrt_volume_mul hΩ hgrad_top_ne).trans ?_
    exact (mul_le_mul_of_nonneg_left hgrad_top_real hV).trans_eq (by dsimp [C_g_2]; ring)
  have hw1_err : w1InfNorm Ω (fun x ↦ u_ρ x - u_π x) ≤ C_w1 / (n : ℝ) := by
    rw [w1InfNorm_def]
    have hvd := div_le_div_of_nonneg_left hCvinf hn_pos hn_le_sq
    refine (add_le_add (hu_v_real.trans hvd) hgrad_top_real).trans_eq ?_
    dsimp [C_w1]; ring
  have hh1_err : h1Norm Ω (fun x ↦ u_ρ x - u_π x) ≤ C_h1 / (n : ℝ) := by
    refine (h1Norm_le_sqrt_volume_mul_w1InfNorm hΩ hu_v_ne hgrad_top_ne).trans ?_
    exact (mul_le_mul_of_nonneg_left hw1_err hV).trans_eq (by dsimp [C_h1]; ring)
  have huρ_grad_real : (eLpNorm (fun x ↦ ‖gradient u_ρ x‖) ⊤ (volume.restrict Ω)).toReal ≤
      B_grad := (ENNReal.toReal_mono ENNReal.ofReal_ne_top huρ_grad_bd).trans_eq
    (ENNReal.toReal_ofReal hBgrad)
  have huπ_grad_real : (eLpNorm (fun x ↦ ‖gradient u_π x‖) ⊤ (volume.restrict Ω)).toReal ≤
      B_grad := (ENNReal.toReal_mono ENNReal.ofReal_ne_top huπ_grad_bd).trans_eq
    (ENNReal.toReal_ofReal hBgrad)
  have huρ_w1 : w1InfNorm Ω u_ρ ≤ B_w1 := by
    rw [w1InfNorm_def]; exact add_le_add (le_add_of_nonneg_right hCvinf) huρ_grad_real
  have huρ_h1 : h1Norm Ω u_ρ ≤ B_h1 :=
    (h1Norm_le_sqrt_volume_mul_w1InfNorm hΩ huρ_top_ne huρ_grad_ne).trans
      (mul_le_mul_of_nonneg_left huρ_w1 hV)
  have huπ_top_real : (eLpNorm u_π ⊤ (volume.restrict Ω)).toReal ≤
      (eLpNorm u_ρ ⊤ (volume.restrict Ω)).toReal + C_v_inf := by
    have hsub : u_π = fun x ↦ u_ρ x - (u_ρ x - u_π x) := funext fun x ↦ by ring
    rw [hsub]
    refine (toReal_eLpNorm_sub_le huρ_top_ne hu_v_ne).trans ?_
    gcongr
    exact hu_v_real.trans (div_le_self hCvinf (one_le_pow₀ h1_le_n))
  have huπ_w1 : w1InfNorm Ω u_π ≤ B_w1 := by
    rw [w1InfNorm_def]; exact add_le_add huπ_top_real huπ_grad_real
  have huπ_h1 : h1Norm Ω u_π ≤ B_h1 :=
    (h1Norm_le_sqrt_volume_mul_w1InfNorm hΩ huπ_top_ne huπ_grad_ne).trans
      (mul_le_mul_of_nonneg_left huπ_w1 hV)
  refine ⟨π, hπ_mem, hπ_pa, hπ_cont, ⟨K_π, hKπ⟩, hdiff,
    memLp_two_of_eLpNorm_top_ne_top hΩ huρ_top_ne,
    memLp_two_of_eLpNorm_top_ne_top hΩ huπ_top_ne,
    memLp_gradient_two_of_eLpNorm_top_ne_top hΩ huρ_grad_ne,
    memLp_gradient_two_of_eLpNorm_top_ne_top hΩ huπ_grad_ne,
    huρ_top_ne, huπ_top_ne, huρ_grad_ne, huπ_grad_ne,
    hu_v_real, hu_v_2, hgrad_top_real, hgrad_2_real, hw1_err, hh1_err,
    huρ_w1, huρ_h1, huπ_w1, huπ_h1⟩

/-- Bundled $L^\infty$, $L^2$, gradient, $W^{1,\infty}$, and $H^1$ approximation bounds between
`nnRealize Φ hin hout ρ` and a CPWL candidate `nnRealize Φ hin hout π`. -/
def ApproxRateNNProps {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ π : ℝ → ℝ)
    (C_v_inf C_v_2 C_g_inf C_g_2 C_w1 C_h1 B_w1 B_h1 : ℝ) (n : ℕ) : Prop :=
  let u_ρ := nnRealize Φ hin hout ρ
  let u_π := nnRealize Φ hin hout π
  (eLpNorm (fun x ↦ u_ρ x - u_π x) ⊤ (volume.restrict Ω)).toReal ≤ C_v_inf / (n : ℝ) ^ 2 ∧
  (eLpNorm (fun x ↦ u_ρ x - u_π x) 2 (volume.restrict Ω)).toReal ≤ C_v_2 / (n : ℝ) ^ 2 ∧
  (eLpNorm (fun x ↦ ‖gradient (fun z ↦ u_ρ z - u_π z) x‖) ⊤
    (volume.restrict Ω)).toReal ≤ C_g_inf / (n : ℝ) ∧
  (eLpNorm (fun x ↦ ‖gradient (fun z ↦ u_ρ z - u_π z) x‖) 2
    (volume.restrict Ω)).toReal ≤ C_g_2 / (n : ℝ) ∧
  w1InfNorm Ω (fun x ↦ u_ρ x - u_π x) ≤ C_w1 / (n : ℝ) ∧
  h1Norm Ω (fun x ↦ u_ρ x - u_π x) ≤ C_h1 / (n : ℝ) ∧
  w1InfNorm Ω u_π ≤ B_w1 ∧ h1Norm Ω u_π ≤ B_h1

theorem ApproxRateNNProps_def {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ π : ℝ → ℝ)
    (C_v_inf C_v_2 C_g_inf C_g_2 C_w1 C_h1 B_w1 B_h1 : ℝ) (n : ℕ) :
    ApproxRateNNProps Φ hin hout Ω ρ π C_v_inf C_v_2 C_g_inf C_g_2 C_w1 C_h1 B_w1 B_h1 n =
      (let u_ρ := nnRealize Φ hin hout ρ
       let u_π := nnRealize Φ hin hout π
       (eLpNorm (fun x ↦ u_ρ x - u_π x) ⊤ (volume.restrict Ω)).toReal ≤ C_v_inf / (n : ℝ) ^ 2 ∧
       (eLpNorm (fun x ↦ u_ρ x - u_π x) 2 (volume.restrict Ω)).toReal ≤ C_v_2 / (n : ℝ) ^ 2 ∧
       (eLpNorm (fun x ↦ ‖gradient (fun z ↦ u_ρ z - u_π z) x‖) ⊤
         (volume.restrict Ω)).toReal ≤ C_g_inf / (n : ℝ) ∧
       (eLpNorm (fun x ↦ ‖gradient (fun z ↦ u_ρ z - u_π z) x‖) 2
         (volume.restrict Ω)).toReal ≤ C_g_2 / (n : ℝ) ∧
       w1InfNorm Ω (fun x ↦ u_ρ x - u_π x) ≤ C_w1 / (n : ℝ) ∧
       h1Norm Ω (fun x ↦ u_ρ x - u_π x) ≤ C_h1 / (n : ℝ) ∧
       w1InfNorm Ω u_π ≤ B_w1 ∧ h1Norm Ω u_π ≤ B_h1) := rfl

private lemma approx_rate_nnRealize_exists_prop {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    {α : ℝ} (hα : 0 < α) {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ)
    (P : CompatiblePartition ρ) {n₀ : ℕ} (hz : P.z = n₀) {A B : ℝ}
    (htb : HasTangentBounds ρ P ⊤ A B) :
    ∃ C_v_inf C_v_2 C_g_inf C_g_2 C_w1 C_h1 B_w1 B_h1 : ℝ,
      0 ≤ C_v_inf ∧ 0 ≤ C_v_2 ∧ 0 ≤ C_g_inf ∧ 0 ≤ C_g_2 ∧
      0 ≤ C_w1 ∧ 0 ≤ C_h1 ∧ 0 ≤ B_w1 ∧ 0 ≤ B_h1 ∧
      ∀ {n : ℕ}, n₀ ≤ n →
        ∃ π ∈ cpwlApproxSpace ρ n,
          ApproxRateNNProps Φ hin hout Ω ρ π
            C_v_inf C_v_2 C_g_inf C_g_2 C_w1 C_h1 B_w1 B_h1 n := by
  subst hz
  obtain ⟨C₁, C₂, C₃, C₄, C₅, C₆, B₁, B₂, h1, h2, h3, h4, h5, h6, h7, h8, hex⟩ :=
    approx_rate_nnRealize Φ hin hout hΩ hα hρ P htb
  refine ⟨C₁, C₂, C₃, C₄, C₅, C₆, B₁, B₂, h1, h2, h3, h4, h5, h6, h7, h8, fun {n} hn ↦ ?_⟩
  obtain ⟨π, hmem, -, -, -, -, -, -, -, -, -, -, -, -, hv1, hv2, hg1, hg2, hw, hh, _, _,
    bp1, bp2⟩ := hex hn
  exact ⟨π, hmem, hv1, hv2, hg1, hg2, hw, hh, bp1, bp2⟩

/-- Specialization of `approx_rate_nnRealize` to `reluSmoothSqrt ε` (`ε > 0`, `2 ≤ n`). -/
theorem approx_rate_nnRealize_reluSmoothSqrt {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C_v_inf C_v_2 C_g_inf C_g_2 C_w1 C_h1 B_w1 B_h1 : ℝ,
      0 ≤ C_v_inf ∧ 0 ≤ C_v_2 ∧ 0 ≤ C_g_inf ∧ 0 ≤ C_g_2 ∧
      0 ≤ C_w1 ∧ 0 ≤ C_h1 ∧ 0 ≤ B_w1 ∧ 0 ≤ B_h1 ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∃ π ∈ cpwlApproxSpace (reluSmoothSqrt ε) n,
          ApproxRateNNProps Φ hin hout Ω (reluSmoothSqrt ε) π
            C_v_inf C_v_2 C_g_inf C_g_2 C_w1 C_h1 B_w1 B_h1 n := by
  obtain ⟨A, B, htb⟩ := exists_hasTangentBounds_reluSmoothSqrt hε (p := ⊤) (by simp)
  exact approx_rate_nnRealize_exists_prop Φ hin hout hΩ zero_lt_one
    (inAsymptoticClass_reluSmoothSqrt hε) (compatiblePartition_reluSmoothSqrt hε) (n₀ := 2) rfl htb

/-- Specialization of `approx_rate_nnRealize` to `Real.tanh` (`3 ≤ n`). -/
theorem approx_rate_nnRealize_tanh {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω) :
    ∃ C_v_inf C_v_2 C_g_inf C_g_2 C_w1 C_h1 B_w1 B_h1 : ℝ,
      0 ≤ C_v_inf ∧ 0 ≤ C_v_2 ∧ 0 ≤ C_g_inf ∧ 0 ≤ C_g_2 ∧
      0 ≤ C_w1 ∧ 0 ≤ C_h1 ∧ 0 ≤ B_w1 ∧ 0 ≤ B_h1 ∧
      ∀ {n : ℕ}, 3 ≤ n →
        ∃ π ∈ cpwlApproxSpace Real.tanh n,
          ApproxRateNNProps Φ hin hout Ω Real.tanh π
            C_v_inf C_v_2 C_g_inf C_g_2 C_w1 C_h1 B_w1 B_h1 n := by
  obtain ⟨A, B, htb⟩ := exists_hasTangentBounds_tanh_of_pos (p := ⊤) (by simp)
  exact approx_rate_nnRealize_exists_prop Φ hin hout hΩ zero_lt_one
    (inAsymptoticClass_tanh zero_lt_one) compatiblePartition_tanh (n₀ := 3) rfl htb

/-- Universal Dirichlet weak bilinear integration error inequality for `u_ρ` vs `u_π` over all
bi-additive, `W^{1,∞}`-bounded quadrature forms `Q` on `AddSubgroup U` containing `u_ρ, u_π`. -/
def DirichletWeakQuadBound {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ π : ℝ → ℝ) (C_Q C_err : ℝ) (n : ℕ) : Prop :=
  let u_ρ := nnRealize Φ hin hout ρ
  let u_π := nnRealize Φ hin hout π
  ∀ (U : AddSubgroup (EuclideanSpace ℝ (Fin d) → ℝ))
    (Q : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ),
    u_ρ ∈ U → u_π ∈ U →
    (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Q (x + y) z = Q x z + Q y z) →
    (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Q x (y + z) = Q x y + Q x z) →
    (∀ x ∈ U, ∀ y ∈ U, |Q x y| ≤ C_Q * w1InfNorm Ω x * w1InfNorm Ω y) →
    |dirichletWeakBilinear (volume.restrict Ω) u_ρ u_ρ - Q u_ρ u_ρ| ≤
      C_err / (n : ℝ) + |dirichletWeakBilinear (volume.restrict Ω) u_π u_π - Q u_π u_π|

theorem DirichletWeakQuadBound_def {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ π : ℝ → ℝ) (C_Q C_err : ℝ) (n : ℕ) :
    DirichletWeakQuadBound Φ hin hout Ω ρ π C_Q C_err n =
      (let u_ρ := nnRealize Φ hin hout ρ
       let u_π := nnRealize Φ hin hout π
       ∀ (U : AddSubgroup (EuclideanSpace ℝ (Fin d) → ℝ))
         (Q : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ),
         u_ρ ∈ U → u_π ∈ U →
         (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Q (x + y) z = Q x z + Q y z) →
         (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Q x (y + z) = Q x y + Q x z) →
         (∀ x ∈ U, ∀ y ∈ U, |Q x y| ≤ C_Q * w1InfNorm Ω x * w1InfNorm Ω y) →
         |dirichletWeakBilinear (volume.restrict Ω) u_ρ u_ρ - Q u_ρ u_ρ| ≤
           C_err / (n : ℝ) + |dirichletWeakBilinear (volume.restrict Ω) u_π u_π - Q u_π u_π|) :=
  rfl

/-- **Adaptive quadrature Dirichlet weak bilinear integration error rate** (`5.decomposition.tex`
L84–94, L113–120): for any smooth activation `ρ ∈ \mathcal{A}^\alpha` satisfying global
`HasTangentBounds ρ P ⊤ A B`, network `Φ`, bounded domain `Ω`, and quadrature boundedness constant
`C_Q ≥ 0`, there is an `n`-independent constant `C_err ≥ 0` such that for all `n ≥ P.z`, a CPWL
candidate `π ∈ cpwlApproxSpace ρ n` satisfies
`|I u_ρ u_ρ - Q u_ρ u_ρ| ≤ C_err / n + |I u_π u_π - Q u_π u_π|` for every bi-additive,
`W^{1,∞}`-bounded form `Q` on any `AddSubgroup U` containing `u_ρ` and `u_π`. -/
theorem integration_error_dirichletWeak {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    {α : ℝ} (hα : 0 < α) {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ)
    (P : CompatiblePartition ρ) {A B : ℝ} (htb : HasTangentBounds ρ P ⊤ A B)
    {C_Q : ℝ} (hCQ : 0 ≤ C_Q) :
    ∃ C_err : ℝ, 0 ≤ C_err ∧
      ∀ {n : ℕ}, P.z ≤ n →
        ∃ π ∈ cpwlApproxSpace ρ n,
          DirichletWeakQuadBound Φ hin hout Ω ρ π C_Q C_err n := by
  obtain ⟨_, _, _, _, C_w1, C_h1, B_w1, B_h1, _, _, _, _, hCw, hCh, hBw, hBh, hex⟩ :=
    approx_rate_nnRealize Φ hin hout hΩ hα hρ P htb
  refine ⟨2 * B_h1 * C_h1 + 2 * C_Q * B_w1 * C_w1, by positivity, fun {n} hn ↦ ?_⟩
  obtain ⟨π, hmem, -, -, -, hdiff, _, _, hgρ, hgπ, -, -, -, -, _, _, _, _, hw_err, hh_err,
    hρ_w1, hρ_h1, hπ_w1, hπ_h1⟩ := hex hn
  refine ⟨π, hmem, fun U Q huρ huπ hQ_l hQ_r hQ_bd ↦ ?_⟩
  have hbd := dirichletWeakBilinear_integration_error_bound Ω U Q hQ_l hQ_r hQ_bd huρ huπ
    (ae_restrict_of_ae (hdiff.mono fun _ h ↦ h.1))
    (ae_restrict_of_ae (hdiff.mono fun _ h ↦ h.2)) hgρ hgπ
  have h1 : h1Norm Ω (fun x ↦ nnRealize Φ hin hout ρ x - nnRealize Φ hin hout π x) *
        h1Norm Ω (nnRealize Φ hin hout ρ) +
      h1Norm Ω (nnRealize Φ hin hout π) *
        h1Norm Ω (fun x ↦ nnRealize Φ hin hout ρ x - nnRealize Φ hin hout π x) ≤
      (2 * B_h1 * C_h1) / (n : ℝ) := by
    have ha := mul_le_mul hh_err hρ_h1 (h1Norm_nonneg _ _) (div_nonneg hCh (Nat.cast_nonneg n))
    have hb := mul_le_mul hπ_h1 hh_err (h1Norm_nonneg _ _) hBh
    linarith [show (C_h1 / (n : ℝ)) * B_h1 + B_h1 * (C_h1 / (n : ℝ)) =
      (2 * B_h1 * C_h1) / (n : ℝ) by ring]
  have h2 : C_Q * (w1InfNorm Ω (fun x ↦ nnRealize Φ hin hout ρ x - nnRealize Φ hin hout π x) *
        w1InfNorm Ω (nnRealize Φ hin hout π) +
      w1InfNorm Ω (nnRealize Φ hin hout ρ) *
        w1InfNorm Ω (fun x ↦ nnRealize Φ hin hout ρ x - nnRealize Φ hin hout π x)) ≤
      (2 * C_Q * B_w1 * C_w1) / (n : ℝ) := by
    have ha := mul_le_mul hw_err hπ_w1 (w1InfNorm_nonneg _ _) (div_nonneg hCw (Nat.cast_nonneg n))
    have hb := mul_le_mul hρ_w1 hw_err (w1InfNorm_nonneg _ _) hBw
    have hs := mul_le_mul_of_nonneg_left (add_le_add ha hb) hCQ
    exact hs.trans_eq (by ring)
  calc |dirichletWeakBilinear (volume.restrict Ω) (nnRealize Φ hin hout ρ)
          (nnRealize Φ hin hout ρ) - Q (nnRealize Φ hin hout ρ) (nnRealize Φ hin hout ρ)|
      ≤ (h1Norm Ω _ * h1Norm Ω _ + h1Norm Ω _ * h1Norm Ω _) +
          C_Q * (w1InfNorm Ω _ * w1InfNorm Ω _ + w1InfNorm Ω _ * w1InfNorm Ω _) +
          |dirichletWeakBilinear (volume.restrict Ω) (nnRealize Φ hin hout π)
            (nnRealize Φ hin hout π) - Q (nnRealize Φ hin hout π) (nnRealize Φ hin hout π)| := hbd
    _ ≤ (2 * B_h1 * C_h1) / (n : ℝ) + (2 * C_Q * B_w1 * C_w1) / (n : ℝ) +
          |dirichletWeakBilinear (volume.restrict Ω) (nnRealize Φ hin hout π)
            (nnRealize Φ hin hout π) - Q (nnRealize Φ hin hout π) (nnRealize Φ hin hout π)| := by
          gcongr
    _ = (2 * B_h1 * C_h1 + 2 * C_Q * B_w1 * C_w1) / (n : ℝ) +
          |dirichletWeakBilinear (volume.restrict Ω) (nnRealize Φ hin hout π)
            (nnRealize Φ hin hout π) - Q (nnRealize Φ hin hout π) (nnRealize Φ hin hout π)| := by
          ring

/-- Specialization of `integration_error_dirichletWeak` to `reluSmoothSqrt ε` (`ε > 0`, `2 ≤ n`). -/
theorem integration_error_dirichletWeak_reluSmoothSqrt {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    {ε : ℝ} (hε : 0 < ε) {C_Q : ℝ} (hCQ : 0 ≤ C_Q) :
    ∃ C_err : ℝ, 0 ≤ C_err ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∃ π ∈ cpwlApproxSpace (reluSmoothSqrt ε) n,
          DirichletWeakQuadBound Φ hin hout Ω (reluSmoothSqrt ε) π C_Q C_err n := by
  obtain ⟨A, B, htb⟩ := exists_hasTangentBounds_reluSmoothSqrt hε (p := ⊤) (by simp)
  exact integration_error_dirichletWeak Φ hin hout hΩ zero_lt_one
    (inAsymptoticClass_reluSmoothSqrt hε) (compatiblePartition_reluSmoothSqrt hε) htb hCQ

/-- Specialization of `integration_error_dirichletWeak` to `Real.tanh` (`3 ≤ n`). -/
theorem integration_error_dirichletWeak_tanh {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    {C_Q : ℝ} (hCQ : 0 ≤ C_Q) :
    ∃ C_err : ℝ, 0 ≤ C_err ∧
      ∀ {n : ℕ}, 3 ≤ n →
        ∃ π ∈ cpwlApproxSpace Real.tanh n,
          DirichletWeakQuadBound Φ hin hout Ω Real.tanh π C_Q C_err n := by
  obtain ⟨A, B, htb⟩ := exists_hasTangentBounds_tanh_of_pos (p := ⊤) (by simp)
  exact integration_error_dirichletWeak Φ hin hout hΩ zero_lt_one
    (inAsymptoticClass_tanh zero_lt_one) compatiblePartition_tanh htb hCQ

/-- **Weak energy integration error rate** for the Dirichlet Poisson problem (`5.decomposition.tex`
§5.8 & §5.8.1): combines the bilinear `O(n⁻¹)` bound and the linear-form `O(n⁻¹)` (in fact `O(n⁻²)`)
bound into `|weakEnergy I ℓI u_ρ - weakEnergy Q ℓQ u_ρ| ≤ C_J / n + ...`. -/
theorem integration_error_weakEnergy_dirichletWeak {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    {α : ℝ} (hα : 0 < α) {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ)
    (P : CompatiblePartition ρ) {A B : ℝ} (htb : HasTangentBounds ρ P ⊤ A B)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    {C_Q C_ℓQ : ℝ} (hCQ : 0 ≤ C_Q) (hCℓQ : 0 ≤ C_ℓQ) :
    ∃ C_J : ℝ, 0 ≤ C_J ∧
      ∀ {n : ℕ}, P.z ≤ n →
        ∃ π ∈ cpwlApproxSpace ρ n,
          let u_ρ := nnRealize Φ hin hout ρ
          let u_π := nnRealize Φ hin hout π
          let I := dirichletWeakBilinear (volume.restrict Ω)
          let ℓI := dirichletWeakLinear (volume.restrict Ω) f
          ∀ (U : AddSubgroup (EuclideanSpace ℝ (Fin d) → ℝ))
            (Q : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
            (ℓQ : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ),
            u_ρ ∈ U → u_π ∈ U →
            (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Q (x + y) z = Q x z + Q y z) →
            (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Q x (y + z) = Q x y + Q x z) →
            (∀ x ∈ U, ∀ y ∈ U, |Q x y| ≤ C_Q * w1InfNorm Ω x * w1InfNorm Ω y) →
            (∀ x ∈ U, ∀ y ∈ U, ℓQ (x + y) = ℓQ x + ℓQ y) →
            (∀ x ∈ U, |ℓQ x| ≤ C_ℓQ * w1InfNorm Ω x) →
            |weakEnergy I ℓI u_ρ - weakEnergy Q ℓQ u_ρ| ≤
              C_J / (n : ℝ) +
                ((1 / 2 : ℝ) * |I u_π u_π - Q u_π u_π| + |ℓI u_π - ℓQ u_π|) := by
  obtain ⟨_, C_v_2, _, _, C_w1, C_h1, B_w1, B_h1, _, hCv2, _, _, hCw, hCh, hBw, hBh, hex⟩ :=
    approx_rate_nnRealize Φ hin hout hΩ hα hρ P htb
  let N_f := (eLpNorm f 2 (volume.restrict Ω)).toReal
  let C_bilin := 2 * B_h1 * C_h1 + 2 * C_Q * B_w1 * C_w1
  let C_lin := N_f * C_v_2 + C_ℓQ * C_w1
  let C_J := (1 / 2 : ℝ) * C_bilin + C_lin
  refine ⟨C_J, by positivity, fun {n} hn ↦ ?_⟩
  obtain ⟨π, hmem, -, -, -, hdiff, huρ2, huπ2, hgρ, hgπ, -, -, -, -, _, hu_v_2, _, _,
    hw_err, hh_err, hρ_w1, hρ_h1, hπ_w1, hπ_h1⟩ := hex hn
  have h2_le_n : 2 ≤ n := P.z_ge_two.trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  refine ⟨π, hmem, fun U Q ℓQ huρ huπ hQ_l hQ_r hQ_bd hℓQ_add hℓQ_bd ↦ ?_⟩
  let u_ρ := nnRealize Φ hin hout ρ
  let u_π := nnRealize Φ hin hout π
  let I := dirichletWeakBilinear (volume.restrict Ω)
  let ℓI := dirichletWeakLinear (volume.restrict Ω) f
  have hBbd := dirichletWeakBilinear_integration_error_bound Ω U Q hQ_l hQ_r hQ_bd huρ huπ
    (ae_restrict_of_ae (hdiff.mono fun _ h ↦ h.1))
    (ae_restrict_of_ae (hdiff.mono fun _ h ↦ h.2)) hgρ hgπ
  have hbilin_le : |I u_ρ u_ρ - Q u_ρ u_ρ| ≤ C_bilin / (n : ℝ) + |I u_π u_π - Q u_π u_π| := by
    have h1 : h1Norm Ω (fun x ↦ u_ρ x - u_π x) * h1Norm Ω u_ρ +
        h1Norm Ω u_π * h1Norm Ω (fun x ↦ u_ρ x - u_π x) ≤ (2 * B_h1 * C_h1) / (n : ℝ) := by
      have ha := mul_le_mul hh_err hρ_h1 (h1Norm_nonneg _ _) (div_nonneg hCh hn_pos.le)
      have hb := mul_le_mul hπ_h1 hh_err (h1Norm_nonneg _ _) hBh
      linarith [show (C_h1 / (n : ℝ)) * B_h1 + B_h1 * (C_h1 / (n : ℝ)) =
        (2 * B_h1 * C_h1) / (n : ℝ) by ring]
    have h2 : C_Q * (w1InfNorm Ω (fun x ↦ u_ρ x - u_π x) * w1InfNorm Ω u_π +
        w1InfNorm Ω u_ρ * w1InfNorm Ω (fun x ↦ u_ρ x - u_π x)) ≤
        (2 * C_Q * B_w1 * C_w1) / (n : ℝ) := by
      have ha := mul_le_mul hw_err hπ_w1 (w1InfNorm_nonneg _ _) (div_nonneg hCw hn_pos.le)
      have hb := mul_le_mul hρ_w1 hw_err (w1InfNorm_nonneg _ _) hBw
      have hs := mul_le_mul_of_nonneg_left (add_le_add ha hb) hCQ
      exact hs.trans_eq (by ring)
    change |I u_ρ u_ρ - Q u_ρ u_ρ| ≤ C_bilin / (n : ℝ) + |I u_π u_π - Q u_π u_π|
    linarith [show C_bilin / (n : ℝ) =
      (2 * B_h1 * C_h1) / (n : ℝ) + (2 * C_Q * B_w1 * C_w1) / (n : ℝ) by dsimp [C_bilin]; ring]
  have hℓI_sub : ℓI u_ρ - ℓI u_π = ℓI (fun x ↦ u_ρ x - u_π x) :=
    dirichletWeakLinear_sub Ω hf huρ2 huπ2
  have hℓQ_sub : ℓQ u_ρ - ℓQ u_π = ℓQ (fun x ↦ u_ρ x - u_π x) := by
    have hadd := hℓQ_add (fun x ↦ u_ρ x - u_π x) (U.sub_mem huρ huπ) u_π huπ
    rw [show (fun x ↦ u_ρ x - u_π x) + u_π = u_ρ from funext fun x ↦ sub_add_cancel _ _] at hadd
    linarith
  have hLtri : |ℓI u_ρ - ℓQ u_ρ| ≤
      |ℓI (fun x ↦ u_ρ x - u_π x)| + |ℓI u_π - ℓQ u_π| + |ℓQ (fun x ↦ u_ρ x - u_π x)| :=
    linear_integration_error_triangle ℓI ℓQ u_ρ u_π hℓI_sub hℓQ_sub
  have hℓI_diff : |ℓI (fun x ↦ u_ρ x - u_π x)| ≤ N_f * (C_v_2 / (n : ℝ)) := by
    rw [show ℓI (fun x ↦ u_ρ x - u_π x) = dirichletWeakLinear (volume.restrict Ω) f
      (fun x ↦ u_ρ x - u_π x) from rfl, dirichletWeakLinear_def]
    refine (l2Inner_le_eLpNorm_two hf (huρ2.sub huπ2)).trans ?_
    exact mul_le_mul_of_nonneg_left (hu_v_2.trans (div_le_div_of_nonneg_left hCv2 hn_pos hn_le_sq))
      ENNReal.toReal_nonneg
  have hℓQ_diff : |ℓQ (fun x ↦ u_ρ x - u_π x)| ≤ C_ℓQ * (C_w1 / (n : ℝ)) :=
    (hℓQ_bd _ (U.sub_mem huρ huπ)).trans (mul_le_mul_of_nonneg_left hw_err hCℓQ)
  have hlin_le : |ℓI u_ρ - ℓQ u_ρ| ≤ C_lin / (n : ℝ) + |ℓI u_π - ℓQ u_π| := by
    linarith [show C_lin / (n : ℝ) = N_f * (C_v_2 / (n : ℝ)) + C_ℓQ * (C_w1 / (n : ℝ)) by
      dsimp [C_lin]; ring]
  have hwe := weakEnergy_integration_error_bound I Q ℓI ℓQ u_ρ
  linarith [show C_J / (n : ℝ) = (1 / 2 : ℝ) * (C_bilin / (n : ℝ)) + C_lin / (n : ℝ) by
    dsimp [C_J]; ring]

end ConvergenceRatesAndIntegration

/-! ### Section 5.8.2: Strong-Form Well-Posedness for Smooth Activations vs CPWL Failure -/

section StrongFormVsCPWL

open NeuralNetwork (ANN ANNChain AffineLayer)

/-- The Euclidean Laplacian `euclidLaplacian u` is continuous whenever `ContDiff ℝ 2 u`. -/
theorem continuous_euclidLaplacian_of_contDiff {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) : Continuous (euclidLaplacian u) := by
  rw [show euclidLaplacian u = fun x ↦ ∑ i : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) from
    funext (euclidLaplacian_def u)]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  have hfd1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) le_rfl
  have hdir : ContDiff ℝ 1 (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) :=
    hfd1.clm_apply contDiff_const
  have hfd2 : Continuous (fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1))) :=
    (hdir.fderiv_right (m := 0) le_rfl).continuous
  exact hfd2.clm_apply continuous_const

/-- Bundled $C^2$ regularity, $L^2(\Omega)$-integrable Laplacian, and residual-energy
well-posedness of a strong-form Poisson neural-network ansatz. -/
def StrongPoissonWellPosed {d : ℕ} {X_Γ : Type*} [MeasurableSpace X_Γ]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (μ_Γ : Measure X_Γ) (γ : X_Γ → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (g : X_Γ → ℝ) (β : ℝ)
    (u_ρ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 2 u_ρ ∧ Continuous (euclidLaplacian u_ρ) ∧
    MemLp (euclidLaplacian u_ρ) 2 (volume.restrict Ω) ∧
    0 ≤ strongPoissonResidual (volume.restrict Ω) μ_Γ γ f g β u_ρ ∧
    strongPoissonResidual (volume.restrict Ω) μ_Γ γ f g β u_ρ =
      weakEnergy (strongPoissonBilinear (volume.restrict Ω) μ_Γ γ β)
        (strongPoissonLinear (volume.restrict Ω) μ_Γ γ f g β) u_ρ +
        (1 / 2 : ℝ) * (l2NormSq (volume.restrict Ω) f + β * l2NormSq μ_Γ g)

theorem StrongPoissonWellPosed_def {d : ℕ} {X_Γ : Type*} [MeasurableSpace X_Γ]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (μ_Γ : Measure X_Γ) (γ : X_Γ → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (g : X_Γ → ℝ) (β : ℝ)
    (u_ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    StrongPoissonWellPosed Ω μ_Γ γ f g β u_ρ =
      (ContDiff ℝ 2 u_ρ ∧ Continuous (euclidLaplacian u_ρ) ∧
        MemLp (euclidLaplacian u_ρ) 2 (volume.restrict Ω) ∧
        0 ≤ strongPoissonResidual (volume.restrict Ω) μ_Γ γ f g β u_ρ ∧
        strongPoissonResidual (volume.restrict Ω) μ_Γ γ f g β u_ρ =
          weakEnergy (strongPoissonBilinear (volume.restrict Ω) μ_Γ γ β)
            (strongPoissonLinear (volume.restrict Ω) μ_Γ γ f g β) u_ρ +
            (1 / 2 : ℝ) * (l2NormSq (volume.restrict Ω) f + β * l2NormSq μ_Γ g)) := rfl

/-- **Strong-form Poisson well-posedness for $C^2$ activations** (`5.decomposition.tex` L121–123):
if `ContDiff ℝ 2 ρ`, `Ω ⊆ ℝ^d` is bounded, and `(f, g, γ)` satisfy boundary and forcing `L^2`
conditions, then `u_ρ = nnRealize Φ hin hout ρ` satisfies `ContDiff ℝ 2 u_ρ`, continuous
`euclidLaplacian u_ρ`, `MemLp (euclidLaplacian u_ρ) 2 (volume.restrict Ω)`, nonnegative
`strongPoissonResidual`, and the exact `weakEnergy` identity. -/
theorem strongPoisson_wellPosed_of_contDiff {d : ℕ} {X_Γ : Type*} [MeasurableSpace X_Γ]
    (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    (μ_Γ : Measure X_Γ) (γ : X_Γ → EuclideanSpace ℝ (Fin d))
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : X_Γ → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hf : MemLp f 2 (volume.restrict Ω))
    (huΓ : MemLp (fun y ↦ nnRealize Φ hin hout ρ (γ y)) 2 μ_Γ)
    (hg : MemLp g 2 μ_Γ) :
    StrongPoissonWellPosed Ω μ_Γ γ f g β (nnRealize Φ hin hout ρ) := by
  let u_ρ := nnRealize Φ hin hout ρ
  have hu_c2 : ContDiff ℝ 2 u_ρ := contDiff_nnRealize Φ hin hout hρ
  have hlap_cont : Continuous (euclidLaplacian u_ρ) := continuous_euclidLaplacian_of_contDiff hu_c2
  have hlap_top : eLpNorm (euclidLaplacian u_ρ) ⊤ (volume.restrict Ω) ≠ ⊤ :=
    eLpNorm_top_continuous_ne_top_of_bounded hΩ hlap_cont
  have hlap_2 : MemLp (euclidLaplacian u_ρ) 2 (volume.restrict Ω) :=
    memLp_two_of_eLpNorm_top_ne_top hΩ hlap_top
  have hres_nonneg : 0 ≤ strongPoissonResidual (volume.restrict Ω) μ_Γ γ f g β u_ρ := by
    rw [strongPoissonResidual_def]
    exact add_nonneg (mul_nonneg (by norm_num) (l2NormSq_nonneg _ _))
      (mul_nonneg (div_nonneg hβ (by norm_num)) (l2NormSq_nonneg _ _))
  exact ⟨hu_c2, hlap_cont, hlap_2, hres_nonneg,
    strongPoissonResidual_eq_weakEnergy_add_const _ μ_Γ γ f g β hlap_2 hf huΓ hg⟩

/-- Specialization of `strongPoisson_wellPosed_of_contDiff` to `reluSmoothSqrt ε` (`ε > 0`). -/
theorem strongPoisson_wellPosed_reluSmoothSqrt {d : ℕ} {X_Γ : Type*} [MeasurableSpace X_Γ]
    (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    (μ_Γ : Measure X_Γ) (γ : X_Γ → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : X_Γ → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hf : MemLp f 2 (volume.restrict Ω))
    (huΓ : MemLp (fun y ↦ nnRealize Φ hin hout (reluSmoothSqrt ε) (γ y)) 2 μ_Γ)
    (hg : MemLp g 2 μ_Γ) :
    StrongPoissonWellPosed Ω μ_Γ γ f g β (nnRealize Φ hin hout (reluSmoothSqrt ε)) :=
  strongPoisson_wellPosed_of_contDiff Φ hin hout hΩ μ_Γ γ
    ((contDiff_reluSmoothSqrt hε).of_le le_top) hβ hf huΓ hg

/-- Specialization of `strongPoisson_wellPosed_of_contDiff` to `Real.tanh`. -/
theorem strongPoisson_wellPosed_tanh {d : ℕ} {X_Γ : Type*} [MeasurableSpace X_Γ]
    (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    (μ_Γ : Measure X_Γ) (γ : X_Γ → EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : X_Γ → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hf : MemLp f 2 (volume.restrict Ω))
    (huΓ : MemLp (fun y ↦ nnRealize Φ hin hout Real.tanh (γ y)) 2 μ_Γ)
    (hg : MemLp g 2 μ_Γ) :
    StrongPoissonWellPosed Ω μ_Γ γ f g β (nnRealize Φ hin hout Real.tanh) :=
  strongPoisson_wellPosed_of_contDiff Φ hin hout hΩ μ_Γ γ
    ((NeuralNetwork.contDiff_tanh (k := ⊤)).of_le le_top) hβ hf huΓ hg

/-- Any `CPWLActivation` fails to be differentiable at a breakpoint whose left and right slopes
differ (`5.decomposition.tex` L122–123). -/
theorem not_differentiableAt_cpwlActivation_breakpoint (a : CPWLActivation)
    (k : Fin (a.numPieces - 1))
    (hne : a.slopes ⟨k.1, by have := a.one_le; have := k.isLt; omega⟩ ≠
      a.slopes ⟨k.1 + 1, by have := a.one_le; have := k.isLt; omega⟩) :
    ¬ DifferentiableAt ℝ a.eval (a.breakpoints k) := by
  intro hd
  have h1le := a.one_le
  have hklt := k.isLt
  let x : ℝ := a.breakpoints k
  let i₀ : Fin a.numPieces := ⟨k.1, by omega⟩
  let i₁ : Fin a.numPieces := ⟨k.1 + 1, by omega⟩
  have hx0 : x ∈ a.pieceInterval i₀ := ⟨fun j hj ↦ (a.strictMono (Fin.mk_lt_mk.mpr hj)).le,
    fun j hj ↦ a.strictMono.monotone (Fin.mk_le_mk.mpr hj)⟩
  have hx1 : x ∈ a.pieceInterval i₁ := ⟨fun j hj ↦ a.strictMono.monotone
    (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hj)), fun j hj ↦ (a.strictMono (Fin.mk_lt_mk.mpr
    (by dsimp [i₁] at hj; omega))).le⟩
  have heq_left : a.eval =ᶠ[𝓝[<] x] fun t ↦ a.slopes i₀ * t + a.intercepts i₀ := by
    let l : ℝ := if hk0 : k.1 = 0 then x - 1 else a.breakpoints ⟨k.1 - 1, by omega⟩
    have hl : l < x := by
      dsimp [l]; split_ifs with hk0
      · linarith
      · exact a.strictMono (Fin.mk_lt_mk.mpr (by omega))
    filter_upwards [Ioo_mem_nhdsLT hl] with t ht
    refine a.eval_eq_on_pieceInterval ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hj_le : j ≤ ⟨k.1 - 1, by omega⟩ := Fin.mk_le_mk.mpr (by dsimp [i₀] at hj; omega)
      have hk_ne : k.1 ≠ 0 := by dsimp [i₀] at hj; omega
      have hlj : a.breakpoints ⟨k.1 - 1, by omega⟩ = l := by simp [l, hk_ne]
      exact (a.strictMono.monotone hj_le).trans (hlj.symm ▸ ht.1.le)
    · exact ht.2.le.trans (a.strictMono.monotone (Fin.mk_le_mk.mpr hj))
  have heq_right : a.eval =ᶠ[𝓝[>] x] fun t ↦ a.slopes i₁ * t + a.intercepts i₁ := by
    let r : ℝ := if hkr : k.1 + 1 < a.numPieces - 1 then
      a.breakpoints ⟨k.1 + 1, hkr⟩ else x + 1
    have hr : x < r := by
      dsimp [r]; split_ifs with hkr
      · exact a.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
      · linarith
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    refine a.eval_eq_on_pieceInterval ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · exact (a.strictMono.monotone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hj))).trans ht.1.le
    · have hkr : k.1 + 1 < a.numPieces - 1 := by dsimp [i₁] at hj; omega
      have hrj : r = a.breakpoints ⟨k.1 + 1, hkr⟩ := by simp [r, hkr]
      exact ht.2.le.trans (hrj.symm ▸ a.strictMono.monotone (Fin.mk_le_mk.mpr hj))
  have hdl : HasDerivWithinAt a.eval (a.slopes i₀) (Set.Iio x) x := by
    have haff : HasDerivAt (fun t ↦ a.slopes i₀ * t + a.intercepts i₀) (a.slopes i₀) x := by
      simpa using ((hasDerivAt_id' x).const_mul (a.slopes i₀)).add_const (a.intercepts i₀)
    exact haff.hasDerivWithinAt.congr_of_eventuallyEq heq_left (a.eval_eq_on_pieceInterval hx0)
  have hdr : HasDerivWithinAt a.eval (a.slopes i₁) (Set.Ioi x) x := by
    have haff : HasDerivAt (fun t ↦ a.slopes i₁ * t + a.intercepts i₁) (a.slopes i₁) x := by
      simpa using ((hasDerivAt_id' x).const_mul (a.slopes i₁)).add_const (a.intercepts i₁)
    exact haff.hasDerivWithinAt.congr_of_eventuallyEq heq_right (a.eval_eq_on_pieceInterval hx1)
  have hd_l := hd.hasDerivAt.hasDerivWithinAt (s := Set.Iio x)
  have hd_r := hd.hasDerivAt.hasDerivWithinAt (s := Set.Ioi x)
  have heq_l : deriv a.eval x = a.slopes i₀ :=
    (uniqueDiffWithinAt_Iio x).eq_deriv (Set.Iio x) hd_l hdl
  have heq_r : deriv a.eval x = a.slopes i₁ :=
    (uniqueDiffWithinAt_Ioi x).eq_deriv (Set.Ioi x) hd_r hdr
  exact hne (heq_l.symm.trans heq_r)

/-- `NeuralNetwork.relu` fails to be differentiable at `0` (`5.decomposition.tex` L122–123). -/
theorem not_differentiableAt_relu_zero : ¬ DifferentiableAt ℝ NeuralNetwork.relu 0 := by
  intro hd
  have hdl : HasDerivWithinAt NeuralNetwork.relu 0 (Set.Iio 0) 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_
      NeuralNetwork.relu_zero
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact NeuralNetwork.relu_eq_zero_of_nonpos (le_of_lt ht)
  have hdr : HasDerivWithinAt NeuralNetwork.relu 1 (Set.Ioi 0) 0 := by
    refine (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_
      NeuralNetwork.relu_zero
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact NeuralNetwork.relu_eq_self_of_nonneg (le_of_lt ht)
  have h0 : deriv NeuralNetwork.relu 0 = 0 :=
    (uniqueDiffWithinAt_Iio 0).eq_deriv (Set.Iio 0)
      (hd.hasDerivAt.hasDerivWithinAt (s := Set.Iio 0)) hdl
  have h1 : deriv NeuralNetwork.relu 0 = 1 :=
    (uniqueDiffWithinAt_Ioi 0).eq_deriv (Set.Ioi 0)
      (hd.hasDerivAt.hasDerivWithinAt (s := Set.Ioi 0)) hdr
  linarith

/-- `hardTanh` fails to be differentiable at `1` (`5.decomposition.tex` L122–123). -/
theorem not_differentiableAt_hardTanh_one : ¬ DifferentiableAt ℝ hardTanh 1 := by
  intro hd
  have hdl : HasDerivWithinAt hardTanh 1 (Set.Iio 1) 1 := by
    refine (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_
      (hardTanh_of_one_le le_rfl)
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with t ht
    exact hardTanh_of_mem_Icc ht.1.le ht.2.le
  have hdr : HasDerivWithinAt hardTanh 0 (Set.Ioi 1) 1 := by
    refine (hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_
      (hardTanh_of_one_le le_rfl)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hardTanh_of_one_le (le_of_lt ht)
  have h1 : deriv hardTanh 1 = 1 :=
    (uniqueDiffWithinAt_Iio 1).eq_deriv (Set.Iio 1)
      (hd.hasDerivAt.hasDerivWithinAt (s := Set.Iio 1)) hdl
  have h0 : deriv hardTanh 1 = 0 :=
    (uniqueDiffWithinAt_Ioi 1).eq_deriv (Set.Ioi 1)
      (hd.hasDerivAt.hasDerivWithinAt (s := Set.Ioi 1)) hdr
  linarith

/-- `hardTanh` fails to be differentiable at `-1` (`5.decomposition.tex` L122–123). -/
theorem not_differentiableAt_hardTanh_neg_one : ¬ DifferentiableAt ℝ hardTanh (-1) := by
  intro hd
  have hdl : HasDerivWithinAt hardTanh 0 (Set.Iio (-1)) (-1) := by
    refine (hasDerivAt_const (-1 : ℝ) (-1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_
      (hardTanh_of_le_neg_one le_rfl)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hardTanh_of_le_neg_one (le_of_lt ht)
  have hdr : HasDerivWithinAt hardTanh 1 (Set.Ioi (-1)) (-1) := by
    refine (hasDerivAt_id (-1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_
      (hardTanh_of_le_neg_one le_rfl)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)] with t ht
    exact hardTanh_of_mem_Icc ht.1.le ht.2.le
  have h0 : deriv hardTanh (-1) = 0 :=
    (uniqueDiffWithinAt_Iio (-1)).eq_deriv (Set.Iio (-1))
      (hd.hasDerivAt.hasDerivWithinAt (s := Set.Iio (-1))) hdl
  have h1 : deriv hardTanh (-1) = 1 :=
    (uniqueDiffWithinAt_Ioi (-1)).eq_deriv (Set.Ioi (-1))
      (hd.hasDerivAt.hasDerivWithinAt (s := Set.Ioi (-1))) hdr
  linarith

/-- Concrete 1D `[1, 1, 1]` network activated by `NeuralNetwork.relu` failing differentiability at
`0`, witnessing why `π_{n, p}[u]` is not in `C^2` (`5.decomposition.tex` L122–123). -/
theorem not_differentiableAt_nnRealize_relu_zero :
    ∃ (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
      Φ.dims = [1, 1, 1] ∧ Φ.HasPosDims ∧
      ¬ DifferentiableAt ℝ (nnRealize Φ hin hout NeuralNetwork.relu) 0 := by
  let L : AffineLayer 1 1 := ⟨1, 0⟩
  let Φ : ANN := ⟨1, 1, ANNChain.cons L (ANNChain.single L)⟩
  refine ⟨Φ, rfl, rfl, rfl, by simp [Φ], fun hd ↦ ?_⟩
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hrelu : (fun t : ℝ ↦ NeuralNetwork.relu t) =
      fun t : ℝ ↦ nnRealize Φ rfl rfl NeuralNetwork.relu (t • e) := by
    ext t
    have hte : t • e = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := by
      ext i; fin_cases i; simp [e]
    rw [hte]
    simp [Φ, L, AffineLayer.eval_def, Matrix.mulVec, dotProduct]
  have hdiff0 : DifferentiableAt ℝ NeuralNetwork.relu 0 := by
    rw [show NeuralNetwork.relu = fun t : ℝ ↦ NeuralNetwork.relu t from rfl, hrelu]
    have h0 : (0 : ℝ) • e = (0 : EuclideanSpace ℝ (Fin 1)) := zero_smul ℝ e
    exact (h0 ▸ hd).comp (0 : ℝ) (differentiableAt_id.smul_const e)
  exact not_differentiableAt_relu_zero hdiff0

end StrongFormVsCPWL

end Papers.arxiv_2303_11617

