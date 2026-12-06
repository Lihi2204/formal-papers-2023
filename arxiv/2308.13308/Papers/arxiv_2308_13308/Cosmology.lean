module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Savvopoulos, Panayiotis Stavrinos,
   "Anisotropic Conformal Dark Gravity on the Lorentz Tangent Bundle Spacetime",
   arXiv:2308.13308 (v1), https://arxiv.org/abs/2308.13308, DOI:
   https://doi.org/10.1103/PhysRevD.108.044048. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13308.Defs
public import Papers.arxiv_2308_13308.RicciCurvature
public import Papers.arxiv_2308_13308.FieldEquations
public import Papers.arxiv_2308_13308.FLRWBase

import Papers.arxiv_2308_13308.AdaptedCalculus
import Papers.arxiv_2308_13308.Curvature
import Papers.arxiv_2308_13308.FLRWRicci
import Papers.arxiv_2308_13308.FLRWConformalRicci

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# 4D Anisotropic Conformal FLRW Fluid Stress–Energy and True Friedmann Equations

Formalizes the true FLRW fluid energy–momentum tensor and generalized Friedmann equations deduced
from the bundle Einstein field equations in Section 5.1 (`apssamp.tex`, lines 501--550,
Eqs. (504)--(546)) of *Anisotropic Conformal Dark Gravity on the Lorentz Tangent Bundle Spacetime*
(`arXiv:2308.13308v1`) under standard Lean axioms. The paper's stated Friedmann-like expressions
and linear cosmological model are in `CosmologyPaperEqs` and `CosmologyLinear`.

## Main declarations

* FLRW fluid stress–energy and traces: `flrwFluidStress`, `horizStressTrace_flrwFluid`,
  `vertStressTrace_flrwFluid`, `bundleStressTrace_flrwFluid`.
* True effective dark energy and generalized horizontal Friedmann equations: `rhoDETrue`,
  `pDETrue`, `horizFriedmann1_true`, `horizFriedmann_spatial_true`,
  `horizFriedmann_spatial_raychaudhuri_true`, `horizFriedmann2_true`, `horizFriedmannHubble1_true`,
  `horizFriedmannHubble2_true`, `horizFriedmann_grLimit_true`.
* True isotropic vertical `f(x, y⁰)` equations: `vertEq00_flrw_true`,
  `vertEq00_flrw_timeOnly_true`, `vertEq00_flrw_timeOnly_harmonic_true`.

## Source correspondence

* `apssamp.tex` (Sec. 5.1, lines 501--550): FLRW fluid stress–energy `T_{μν}, W_{ab}`, traces,
  generalized Friedmann equations, GR limit, and isotropic `f(x, y⁰)` field equation.

## Formalization Notes

* Line 544 states `S_{00} = 0` for `f(x, y⁰)`, whereas
  `vertRicci_flrw_timeOnly_00 = -(3/2) ∂̄_{00} f`; `vertEq00_flrw_timeOnly_harmonic_true` shows that
  Eq. (546) holds once `∂̄_{00} f = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_13308

open Filter Matrix Set Topology

/-! ### Private Helpers -/

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

private lemma deriv_div_self {a : ℝ → ℝ} {t : ℝ} (ha2 : ContDiffAt ℝ 2 a t) (ha : a t ≠ 0) :
    deriv (fun s ↦ deriv a s / a s) t = deriv (deriv a) t / a t - (deriv a t / a t) ^ 2 := by
  rw [(ha2.differentiableAt_deriv_two.hasDerivAt.fun_div
    (ha2.differentiableAt (by norm_num)).hasDerivAt ha).deriv]; field_simp [ha]

private lemma exp_neg_mul_exp (r : ℝ) : Real.exp (-r) * Real.exp r = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma sum_flrwMetricInv_diag {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0) (hr : x 1 ≠ 0)
    (hsin : Real.sin (x 2) ≠ 0) (F : Fin 4 → Fin 4 → ℝ) :
    ∑ i : Fin 4, ∑ j : Fin 4, metricInv (flrwBaseMetric a κ) x i j * F i j =
      -F 0 0 + metricInv (flrwBaseMetric a κ) x 1 1 * F 1 1 +
        metricInv (flrwBaseMetric a κ) x 2 2 * F 2 2 +
        metricInv (flrwBaseMetric a κ) x 3 3 * F 3 3 := by
  have hrow (i : Fin 4) : ∑ j : Fin 4, metricInv (flrwBaseMetric a κ) x i j * F i j =
      metricInv (flrwBaseMetric a κ) x i i * F i i := Finset.sum_eq_single i
    (fun j _ hji ↦ by rw [flrwMetricInv_of_ne ha hk hr hsin hji.symm, zero_mul])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)
  simp only [hrow, Fin.sum_univ_four, flrwMetricInv_zero_zero ha hk hr hsin]; ring

private lemma adaptedDeriv_const_zero
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (mu : Fin 4) (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    adaptedDeriv N (fun _ ↦ (0 : ℝ)) mu q = 0 := by
  simp [adaptedDeriv_def, horizPartial_apply, vertPartial_apply]

/-! ### FLRW Fluid Stress–Energy Tensor and True Bundle Friedmann Equations -/

section TrueFLRWFriedmann

section FluidStress
variable (a : ℝ → ℝ) (κ : ℝ)
  (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
  (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (rho pr : ℝ)

/-- FLRW fluid stress–energy matrix `diag(ρ, g_{11} p, g_{22} p, g_{33} p)` (Eqs. (504)-(511)). -/
@[nolint defsWithUnderscore]
def flrwFluidStress : Fin 4 → Fin 4 → ℝ :=
  Matrix.diagonal ![rho, conformalMetricMatrix (flrwBaseMetric a κ) f p 1 1 * pr,
    conformalMetricMatrix (flrwBaseMetric a κ) f p 2 2 * pr,
    conformalMetricMatrix (flrwBaseMetric a κ) f p 3 3 * pr]

/-- Definitional formula for `flrwFluidStress`. -/
theorem flrwFluidStress_def : flrwFluidStress a κ f p rho pr =
    Matrix.diagonal ![rho, conformalMetricMatrix (flrwBaseMetric a κ) f p 1 1 * pr,
      conformalMetricMatrix (flrwBaseMetric a κ) f p 2 2 * pr,
      conformalMetricMatrix (flrwBaseMetric a κ) f p 3 3 * pr] := by rfl

/-- Temporal diagonal entry `(0, 0)` of `flrwFluidStress`. -/
@[simp] theorem flrwFluidStress_zero_zero : flrwFluidStress a κ f p rho pr 0 0 = rho := by
  simp [flrwFluidStress_def]

/-- Spatial diagonal entries `(i, i)` (`i ≠ 0`) of `flrwFluidStress`. -/
theorem flrwFluidStress_spatial_diag {i : Fin 4} (hi : i ≠ 0) :
    flrwFluidStress a κ f p rho pr i i =
      conformalMetricMatrix (flrwBaseMetric a κ) f p i i * pr := by
  rw [flrwFluidStress_def]; fin_cases i <;> first | exact absurd rfl hi | simp

/-- Off-diagonal entries (`i ≠ j`) of `flrwFluidStress` vanish. -/
@[simp] theorem flrwFluidStress_of_ne {i j : Fin 4} (hne : i ≠ j) :
    flrwFluidStress a κ f p rho pr i j = 0 := by
  simp [flrwFluidStress_def, Matrix.diagonal_apply_ne _ hne]

/-- Complete entrywise characterization of `flrwFluidStress`. -/
theorem flrwFluidStress_eq_diag :
    flrwFluidStress a κ f p rho pr 0 0 = rho ∧
      (∀ ⦃i : Fin 4⦄, i ≠ 0 → flrwFluidStress a κ f p rho pr i i =
        conformalMetricMatrix (flrwBaseMetric a κ) f p i i * pr) ∧
      (∀ ⦃i j : Fin 4⦄, i ≠ j → flrwFluidStress a κ f p rho pr i j = 0) :=
  ⟨flrwFluidStress_zero_zero a κ f p rho pr,
    fun _ hi ↦ flrwFluidStress_spatial_diag a κ f p rho pr hi,
    fun _ _ hne ↦ flrwFluidStress_of_ne a κ f p rho pr hne⟩
end FluidStress

private lemma flrwStressTrace_aux {a : ℝ → ℝ} {κ : ℝ}
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0) (hr : p.1 1 ≠ 0)
    (hsin : Real.sin (p.1 2) ≠ 0) (rho pr : ℝ) :
    ∑ i : Fin 4, ∑ j : Fin 4, conformalMetricInv (flrwBaseMetric a κ) f p i j *
        flrwFluidStress a κ f p rho pr i j = -Real.exp (-f p) * rho + 3 * pr := by
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, conformalMetricInv_apply, conformalMetricMatrix_apply,
    metricMatrix_flrwBaseMetric, flrwMetricInv_eq_diagonal ha hk hr hsin,
    flrwFluidStress_def, Matrix.diagonal_apply]
  norm_num [Fin.ext_iff]; rw [Real.exp_neg]
  field_simp [ha, hk, hr, hsin, Real.exp_ne_zero (f p)]; ring

/-- Trace of the FLRW horizontal fluid energy–momentum tensor: `T = -e^{-f} ρ + 3 p`. -/
theorem horizStressTrace_flrwFluid {a : ℝ → ℝ} {κ : ℝ}
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0) (hr : p.1 1 ≠ 0)
    (hsin : Real.sin (p.1 2) ≠ 0) (rho pr : ℝ) :
    horizStressTrace (flrwBaseMetric a κ) f p (flrwFluidStress a κ f p rho pr) =
      -Real.exp (-f p) * rho + 3 * pr := by
  rw [horizStressTrace_def]; exact flrwStressTrace_aux f ha hk hr hsin rho pr

/-- Trace of the FLRW vertical fluid energy–momentum tensor: `W = -e^{-f} φ + 3 ψ`. -/
theorem vertStressTrace_flrwFluid {a : ℝ → ℝ} {κ : ℝ}
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0) (hr : p.1 1 ≠ 0)
    (hsin : Real.sin (p.1 2) ≠ 0) (phi ps : ℝ) :
    vertStressTrace (flrwBaseMetric a κ) f p (flrwFluidStress a κ f p phi ps) =
      -Real.exp (-f p) * phi + 3 * ps := by
  rw [vertStressTrace_def]; exact flrwStressTrace_aux f ha hk hr hsin phi ps

/-- Total FLRW bundle fluid stress–energy trace: `𝒯 = -e^{-f}(ρ + φ) + 3(p + ψ)`. -/
theorem bundleStressTrace_flrwFluid {a : ℝ → ℝ} {κ : ℝ}
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0) (hr : p.1 1 ≠ 0)
    (hsin : Real.sin (p.1 2) ≠ 0) (rho pr phi ps : ℝ) :
    bundleStressTrace (flrwBaseMetric a κ) f p
        (flrwFluidStress a κ f p rho pr) (flrwFluidStress a κ f p phi ps) =
      -Real.exp (-f p) * (rho + phi) + 3 * (pr + ps) := by
  rw [bundleStressTrace_def, horizStressTrace_flrwFluid f ha hk hr hsin rho pr,
    vertStressTrace_flrwFluid f ha hk hr hsin phi ps]; ring

private lemma horizEinsteinTensor_flrw_00 {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0)
    (hf : ContDiffAt ℝ 2 f p) (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p) :
    horizEinsteinTensor (flrwBaseMetric a κ) N f p 0 0 =
      3 * (deriv a (p.1 0) / a (p.1 0)) ^ 2 + 3 * (κ / a (p.1 0) ^ 2) -
        (3 / 2 : ℝ) * vertLaplacianF (flrwBaseMetric a κ) f p -
        (3 / 4 : ℝ) * vertGradSqF (flrwBaseMetric a κ) f p -
        (horizLaplacianF (flrwBaseMetric a κ) N f p +
          horizCovDerivF (flrwBaseMetric a κ) N f p 0 0) +
        2⁻¹ * adaptedDeriv N f 0 p ^ 2 - 4⁻¹ * horizGradSqF (flrwBaseMetric a κ) N f p := by
  rw [horizEinsteinTensor_def, horizRicci_flrw_diag_eq N ha2 ha hk hr hsin hf hN 0,
    baseRicci_flrw_00 ha2 ha hk hr hsin,
    repairedRicciL_eq_symmCore N (flrwBaseMetric_eventually_isSymm a κ p.1) hf hN 0 0,
    repairedRicciM_def, bundleScalarR_flrw N ha2 ha hk hr hsin hf hN,
    baseScalarK_flrw ha2 ha hk hr hsin, conformalMetricMatrix_apply,
    metricMatrix_flrwBaseMetric, flrwCoordMatrix_zero_zero]; norm_num
  linear_combination (2⁻¹ * (6 * (deriv (deriv a) (p.1 0) / a (p.1 0) + (deriv a (p.1 0) /
    a (p.1 0)) ^ 2 + κ / a (p.1 0) ^ 2) - 3 * (horizLaplacianF (flrwBaseMetric a κ) N f p +
    vertLaplacianF (flrwBaseMetric a κ) f p) - (3 / 2 : ℝ) * (horizGradSqF (flrwBaseMetric a κ)
    N f p + vertGradSqF (flrwBaseMetric a κ) f p))) * exp_neg_mul_exp (f p)

private lemma flrw_spatial_baseRicci_ratio {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) {i : Fin 4} (hi : i ≠ 0) :
    metricInv (flrwBaseMetric a κ) x i i * baseRicci (flrwBaseMetric a κ) x i i =
      deriv (deriv a) (x 0) / a (x 0) + 2 * (deriv a (x 0) / a (x 0)) ^ 2 +
        2 * (κ / a (x 0) ^ 2) := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · exact absurd rfl hi
  · rw [flrwMetricInv_one_one ha hk hr hsin, baseRicci_flrw_11 ha2 ha hk hr hsin]
    field_simp [ha, hk]
  · rw [flrwMetricInv_two_two ha hk hr hsin, baseRicci_flrw_22 ha2 ha hk hr hsin]
    field_simp [ha, hr]
  · rw [flrwMetricInv_three_three ha hk hr hsin, baseRicci_flrw_33 ha2 ha hk hr hsin]
    field_simp [ha, hr, hsin]

private lemma flrw_metricInv_mul_metricMatrix_diag {a : ℝ → ℝ} {κ : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) (i : Fin 4) :
    metricInv (flrwBaseMetric a κ) x i i * metricMatrix (flrwBaseMetric a κ) x i i = 1 := by
  rw [metricMatrix_flrwBaseMetric]
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · rw [flrwMetricInv_zero_zero ha hk hr hsin, flrwCoordMatrix_zero_zero]; ring
  · rw [flrwMetricInv_one_one ha hk hr hsin, flrwCoordMatrix_one_one]; field_simp [ha, hk]
  · rw [flrwMetricInv_two_two ha hk hr hsin, flrwCoordMatrix_two_two]; field_simp [ha, hr]
  · rw [flrwMetricInv_three_three ha hk hr hsin, flrwCoordMatrix_three_three]
    field_simp [ha, hr, hsin]

private lemma flrw_spatial_horizEinsteinTensor_div {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0)
    (hf : ContDiffAt ℝ 2 f p) (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p)
    {i : Fin 4} (hi : i ≠ 0) :
    metricInv (flrwBaseMetric a κ) p.1 i i * horizEinsteinTensor (flrwBaseMetric a κ) N f p i i =
      -2 * (deriv (deriv a) (p.1 0) / a (p.1 0)) - (deriv a (p.1 0) / a (p.1 0)) ^ 2 -
        κ / a (p.1 0) ^ 2 + horizLaplacianF (flrwBaseMetric a κ) N f p +
        (3 / 2 : ℝ) * vertLaplacianF (flrwBaseMetric a κ) f p +
        4⁻¹ * horizGradSqF (flrwBaseMetric a κ) N f p +
        (3 / 4 : ℝ) * vertGradSqF (flrwBaseMetric a κ) f p -
        metricInv (flrwBaseMetric a κ) p.1 i i * horizCovDerivF (flrwBaseMetric a κ) N f p i i +
        2⁻¹ * metricInv (flrwBaseMetric a κ) p.1 i i * adaptedDeriv N f i p ^ 2 := by
  have hinv := flrw_metricInv_mul_metricMatrix_diag ha hk hr hsin i
  have heh : Real.exp (-f p) * Real.exp (f p) * (metricInv (flrwBaseMetric a κ) p.1 i i *
      metricMatrix (flrwBaseMetric a κ) p.1 i i) = 1 := by rw [exp_neg_mul_exp, hinv, one_mul]
  rw [horizEinsteinTensor_def, mul_sub, horizRicci_flrw_diag_eq N ha2 ha hk hr hsin hf hN i,
    mul_add, mul_add, flrw_spatial_baseRicci_ratio ha2 ha hk hr hsin hi,
    repairedRicciL_eq_symmCore N (flrwBaseMetric_eventually_isSymm a κ p.1) hf hN i i,
    repairedRicciM_def, bundleScalarR_flrw N ha2 ha hk hr hsin hf hN,
    baseScalarK_flrw ha2 ha hk hr hsin, conformalMetricMatrix_apply]; simp only [Nat.cast_ofNat]
  linear_combination -(horizLaplacianF (flrwBaseMetric a κ) N f p / 2 +
      horizGradSqF (flrwBaseMetric a κ) N f p / 2) * hinv - 2⁻¹ *
    (6 * (deriv (deriv a) (p.1 0) / a (p.1 0) + (deriv a (p.1 0) / a (p.1 0)) ^ 2 +
      κ / a (p.1 0) ^ 2) - 3 * (horizLaplacianF (flrwBaseMetric a κ) N f p +
      vertLaplacianF (flrwBaseMetric a κ) f p) - (3 / 2 : ℝ) *
      (horizGradSqF (flrwBaseMetric a κ) N f p + vertGradSqF (flrwBaseMetric a κ) f p)) * heh

section TrueDE
variable (γ : EuclideanSpace ℝ (Fin 4) →
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
  (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
  (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
  (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))

/-- True effective geometric dark energy density `ρ_DE` from the horizontal bundle Einstein
field equations. -/
@[nolint defsWithUnderscore]
def rhoDETrue : ℝ := horizLaplacianF γ N f p + horizCovDerivF γ N f p 0 0 -
  2⁻¹ * adaptedDeriv N f 0 p ^ 2 + 4⁻¹ * horizGradSqF γ N f p +
  (3 / 2 : ℝ) * vertLaplacianF γ f p + (3 / 4 : ℝ) * vertGradSqF γ f p

/-- Definitional formula for `rhoDETrue`. -/
theorem rhoDE_true_def : rhoDETrue γ N f p = horizLaplacianF γ N f p +
    horizCovDerivF γ N f p 0 0 - 2⁻¹ * adaptedDeriv N f 0 p ^ 2 +
    4⁻¹ * horizGradSqF γ N f p + (3 / 2 : ℝ) * vertLaplacianF γ f p +
    (3 / 4 : ℝ) * vertGradSqF γ f p := by rfl

/-- True effective geometric dark energy pressure `p_DE` from the horizontal bundle Einstein
field equations. -/
@[nolint defsWithUnderscore]
def pDETrue : ℝ := -(2 / 3 : ℝ) * horizLaplacianF γ N f p + 3⁻¹ * horizCovDerivF γ N f p 0 0 -
  6⁻¹ * adaptedDeriv N f 0 p ^ 2 - (5 / 12 : ℝ) * horizGradSqF γ N f p -
  (3 / 2 : ℝ) * vertLaplacianF γ f p - (3 / 4 : ℝ) * vertGradSqF γ f p

/-- Definitional formula for `pDETrue`. -/
theorem pDE_true_def : pDETrue γ N f p = -(2 / 3 : ℝ) * horizLaplacianF γ N f p +
    3⁻¹ * horizCovDerivF γ N f p 0 0 - 6⁻¹ * adaptedDeriv N f 0 p ^ 2 -
    (5 / 12 : ℝ) * horizGradSqF γ N f p - (3 / 2 : ℝ) * vertLaplacianF γ f p -
    (3 / 4 : ℝ) * vertGradSqF γ f p := by rfl
end TrueDE

section TrueFriedmannRegular
variable {a : ℝ → ℝ} {κ : ℝ}
  (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
  {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
  {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {rho pr : ℝ}
  (ha2 : ContDiffAt ℝ 2 a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
  (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0)
  (hf : ContDiffAt ℝ 2 f p) (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p)
  (hfeH : ∀ alpha gamma : Fin 4,
    horizEinsteinTensor (flrwBaseMetric a κ) N f p alpha gamma =
      flrwFluidStress a κ f p rho pr alpha gamma)

include ha2 ha hk hr hsin hf hN hfeH

/-- True first generalized horizontal Friedmann equation from the horizontal bundle Einstein
field equations. -/
theorem horizFriedmann1_true :
    (deriv a (p.1 0) / a (p.1 0)) ^ 2 + κ / a (p.1 0) ^ 2 -
        2⁻¹ * vertLaplacianF (flrwBaseMetric a κ) f p -
        4⁻¹ * vertGradSqF (flrwBaseMetric a κ) f p -
        3⁻¹ * (horizLaplacianF (flrwBaseMetric a κ) N f p +
          horizCovDerivF (flrwBaseMetric a κ) N f p 0 0) +
        6⁻¹ * adaptedDeriv N f 0 p ^ 2 - 12⁻¹ * horizGradSqF (flrwBaseMetric a κ) N f p =
      rho / 3 := by
  have h00 := hfeH 0 0
  rw [horizEinsteinTensor_flrw_00 N ha2 ha hk hr hsin hf hN, flrwFluidStress_zero_zero] at h00
  linarith

/-- Exact true `(i, i)` horizontal field equation (`i ≠ 0`) divided by `γ_{ii}`. -/
theorem horizFriedmann_spatial_true {i : Fin 4} (hi : i ≠ 0) :
    -2 * (deriv (deriv a) (p.1 0) / a (p.1 0)) - (deriv a (p.1 0) / a (p.1 0)) ^ 2 -
        κ / a (p.1 0) ^ 2 + horizLaplacianF (flrwBaseMetric a κ) N f p +
        (3 / 2 : ℝ) * vertLaplacianF (flrwBaseMetric a κ) f p +
        4⁻¹ * horizGradSqF (flrwBaseMetric a κ) N f p +
        (3 / 4 : ℝ) * vertGradSqF (flrwBaseMetric a κ) f p -
        metricInv (flrwBaseMetric a κ) p.1 i i * horizCovDerivF (flrwBaseMetric a κ) N f p i i +
        2⁻¹ * metricInv (flrwBaseMetric a κ) p.1 i i * adaptedDeriv N f i p ^ 2 =
      Real.exp (f p) * pr := by
  have hii := congrArg (metricInv (flrwBaseMetric a κ) p.1 i i * ·) (hfeH i i)
  rwa [flrw_spatial_horizEinsteinTensor_div N ha2 ha hk hr hsin hf hN hi,
    flrwFluidStress_spatial_diag a κ f p rho pr hi, conformalMetricMatrix_apply,
    show metricInv (flrwBaseMetric a κ) p.1 i i * (Real.exp (f p) *
      metricMatrix (flrwBaseMetric a κ) p.1 i i * pr) = Real.exp (f p) * pr by
        linear_combination (Real.exp (f p) * pr) *
          flrw_metricInv_mul_metricMatrix_diag ha hk hr hsin i] at hii

/-- True `(i, i)` spatial acceleration equation (`i ≠ 0`). -/
theorem horizFriedmann_spatial_raychaudhuri_true {i : Fin 4} (hi : i ≠ 0) :
    deriv (deriv a) (p.1 0) / a (p.1 0) - 3⁻¹ * horizLaplacianF (flrwBaseMetric a κ) N f p +
        6⁻¹ * horizCovDerivF (flrwBaseMetric a κ) N f p 0 0 - 12⁻¹ * adaptedDeriv N f 0 p ^ 2 -
        12⁻¹ * horizGradSqF (flrwBaseMetric a κ) N f p -
        2⁻¹ * vertLaplacianF (flrwBaseMetric a κ) f p -
        4⁻¹ * vertGradSqF (flrwBaseMetric a κ) f p +
        2⁻¹ * metricInv (flrwBaseMetric a κ) p.1 i i *
          horizCovDerivF (flrwBaseMetric a κ) N f p i i -
        4⁻¹ * metricInv (flrwBaseMetric a κ) p.1 i i * adaptedDeriv N f i p ^ 2 =
      -(rho + 3 * Real.exp (f p) * pr) / 6 := by
  linarith [horizFriedmann1_true N ha2 ha hk hr hsin hf hN hfeH,
    horizFriedmann_spatial_true N ha2 ha hk hr hsin hf hN hfeH hi]

/-- True second generalized horizontal Friedmann (Raychaudhuri) equation. -/
theorem horizFriedmann2_true :
    deriv (deriv a) (p.1 0) / a (p.1 0) - 6⁻¹ * horizLaplacianF (flrwBaseMetric a κ) N f p +
        3⁻¹ * horizCovDerivF (flrwBaseMetric a κ) N f p 0 0 - 6⁻¹ * adaptedDeriv N f 0 p ^ 2 -
        6⁻¹ * horizGradSqF (flrwBaseMetric a κ) N f p -
        2⁻¹ * vertLaplacianF (flrwBaseMetric a κ) f p -
        4⁻¹ * vertGradSqF (flrwBaseMetric a κ) f p =
      -(rho + 3 * Real.exp (f p) * pr) / 6 := by
  have hsp (i : Fin 4) (hi : i ≠ 0) :=
    horizFriedmann_spatial_true N ha2 ha hk hr hsin hf hN hfeH hi
  have h1 := horizFriedmann1_true N ha2 ha hk hr hsin hf hN hfeH
  have hlap := sum_flrwMetricInv_diag ha hk hr hsin (horizCovDerivF (flrwBaseMetric a κ) N f p)
  rw [← horizLaplacianF_def] at hlap
  have hgrad := sum_flrwMetricInv_diag ha hk hr hsin
    (fun i j ↦ adaptedDeriv N f i p * adaptedDeriv N f j p)
  rw [show (∑ i : Fin 4, ∑ j : Fin 4, metricInv (flrwBaseMetric a κ) p.1 i j *
      (adaptedDeriv N f i p * adaptedDeriv N f j p)) = horizGradSqF (flrwBaseMetric a κ) N f p by
    rw [horizGradSqF_def]; congr 1; ext i; congr 1; ext j; ring] at hgrad
  simp only [← sq] at hgrad; linarith [hsp 1 (by decide), hsp 2 (by decide), hsp 3 (by decide)]

/-- First true Hubble-form Friedmann equation `3 H² + 3 κ / a² = ρ + ρ_DE`. -/
theorem horizFriedmannHubble1_true :
    3 * (deriv a (p.1 0) / a (p.1 0)) ^ 2 + 3 * κ / a (p.1 0) ^ 2 =
      rho + rhoDETrue (flrwBaseMetric a κ) N f p := by
  rw [rhoDE_true_def, mul_div_assoc 3 κ _]
  linarith [horizFriedmann1_true N ha2 ha hk hr hsin hf hN hfeH]

/-- Second true Hubble-form Friedmann equation `2 Ḣ + 3 H² + κ / a² = -(e^f p + p_DE)`. -/
theorem horizFriedmannHubble2_true :
    2 * deriv (fun t ↦ deriv a t / a t) (p.1 0) +
        3 * (deriv a (p.1 0) / a (p.1 0)) ^ 2 + κ / a (p.1 0) ^ 2 =
      -(Real.exp (f p) * pr + pDETrue (flrwBaseMetric a κ) N f p) := by
  rw [pDE_true_def, deriv_div_self ha2 ha]
  linarith [horizFriedmann1_true N ha2 ha hk hr hsin hf hN hfeH,
    horizFriedmann2_true N ha2 ha hk hr hsin hf hN hfeH]
end TrueFriedmannRegular

/-- General-relativity limit of the true horizontal bundle field equations for `f = 0`. -/
theorem horizFriedmann_grLimit_true {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {rho pr : ℝ}
    (ha2 : ContDiffAt ℝ 2 a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0)
    (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p)
    (hfeH : ∀ alpha gamma : Fin 4,
      horizEinsteinTensor (flrwBaseMetric a κ) N (fun _ ↦ 0) p alpha gamma =
        flrwFluidStress a κ (fun _ ↦ 0) p rho pr alpha gamma) :
    ((deriv a (p.1 0) / a (p.1 0)) ^ 2 + κ / a (p.1 0) ^ 2 = rho / 3) ∧
      (deriv (deriv a) (p.1 0) / a (p.1 0) = -(rho + 3 * pr) / 6) := by
  have hcov (i j : Fin 4) :
      horizCovDerivF (flrwBaseMetric a κ) N (fun _ ↦ (0 : ℝ)) p i j = 0 := by
    rw [horizCovDerivF_def, show (fun q ↦ adaptedDeriv N (fun _ ↦ (0 : ℝ)) j q) =
      fun _ ↦ 0 from funext (adaptedDeriv_const_zero N j)]; simp [adaptedDeriv_const_zero]
  have h1 := horizFriedmann1_true N ha2 ha hk hr hsin contDiffAt_const hN hfeH
  have h2 := horizFriedmann2_true N ha2 ha hk hr hsin contDiffAt_const hN hfeH
  simp [vertLaplacianF_def, vertGradSqF_def, horizLaplacianF_def, horizGradSqF_def, hcov,
    adaptedDeriv_const_zero, Real.exp_zero] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- True vertical `(0, 0)` field equation: `6 S_{00} = 5 φ - ρ + 3 e^f (p + ψ)`. -/
theorem vertEq00_flrw_true {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {rho pr phi ps : ℝ}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0) (hr : p.1 1 ≠ 0)
    (hsin : Real.sin (p.1 2) ≠ 0)
    (hfe : SatisfiesBundleFieldEqs (flrwBaseMetric a κ) N f p
      (flrwFluidStress a κ f p rho pr) (flrwFluidStress a κ f p phi ps)) :
    6 * vertRicci (flrwBaseMetric a κ) f p 0 0 =
      5 * phi - rho + 3 * Real.exp (f p) * (pr + ps) := by
  have hV00 := ((satisfiesBundleFieldEqs_iff _ _ _ _ _ _).mp hfe).2 0 0
  rw [vertEinsteinTensor_def, conformalMetricMatrix_apply, metricMatrix_flrwBaseMetric,
    flrwCoordMatrix_zero_zero, flrwFluidStress_zero_zero,
    bundleScalarR_eq_of_fieldEqs (flrwBaseMetric_isSymm a κ p.1)
      (flrwBaseMetric_nondegenerate ha hk hr hsin) (by norm_num : 1 < 4) hfe,
    bundleStressTrace_flrwFluid f ha hk hr hsin rho pr phi ps] at hV00
  norm_num at hV00; linear_combination 6 * hV00 - (rho + phi) * exp_neg_mul_exp (f p)

/-- Vertical `(0, 0)` equation for `f(x, y) = g(x, y⁰)`:
`-9 ∂̄_{00} f = 5 φ - ρ + 3 e^f (p + ψ)`. -/
theorem vertEq00_flrw_timeOnly_true {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    {g : EuclideanSpace ℝ (Fin 4) × ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {rho pr phi ps : ℝ}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0) (hr : p.1 1 ≠ 0)
    (hsin : Real.sin (p.1 2) ≠ 0) (hg : ContDiffAt ℝ 2 (fun u ↦ g (p.1, u)) (p.2 0))
    (hfe : SatisfiesBundleFieldEqs (flrwBaseMetric a κ) N (fun q ↦ g (q.1, q.2 0)) p
      (flrwFluidStress a κ (fun q ↦ g (q.1, q.2 0)) p rho pr)
      (flrwFluidStress a κ (fun q ↦ g (q.1, q.2 0)) p phi ps)) :
    -9 * vertPartial (vertPartial (fun q ↦ g (q.1, q.2 0)) 0) 0 p =
      5 * phi - rho + 3 * Real.exp (g (p.1, p.2 0)) * (pr + ps) := by
  have h6 := vertEq00_flrw_true N ha hk hr hsin hfe
  rw [vertRicci_flrw_timeOnly_00 ha hk hr hsin hg] at h6; linarith

/-- When `∂̄_{00} f = 0` for `f(x, y) = g(x, y⁰)`, `ρ - 5 φ = 3 e^f (p + ψ)` (Eq. (546)). -/
theorem vertEq00_flrw_timeOnly_harmonic_true {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    {g : EuclideanSpace ℝ (Fin 4) × ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {rho pr phi ps : ℝ}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0) (hr : p.1 1 ≠ 0)
    (hsin : Real.sin (p.1 2) ≠ 0) (hg : ContDiffAt ℝ 2 (fun u ↦ g (p.1, u)) (p.2 0))
    (h00 : vertPartial (vertPartial (fun q ↦ g (q.1, q.2 0)) 0) 0 p = 0)
    (hfe : SatisfiesBundleFieldEqs (flrwBaseMetric a κ) N (fun q ↦ g (q.1, q.2 0)) p
      (flrwFluidStress a κ (fun q ↦ g (q.1, q.2 0)) p rho pr)
      (flrwFluidStress a κ (fun q ↦ g (q.1, q.2 0)) p phi ps)) :
    rho - 5 * phi = 3 * Real.exp (g (p.1, p.2 0)) * (pr + ps) := by
  have h := vertEq00_flrw_timeOnly_true N ha hk hr hsin hg hfe
  rw [h00, mul_zero] at h; linarith

end TrueFLRWFriedmann

end Papers.arxiv_2308_13308
