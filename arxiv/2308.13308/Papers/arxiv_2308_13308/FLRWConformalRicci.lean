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
public import Papers.arxiv_2308_13308.AdaptedCalculus
public import Papers.arxiv_2308_13308.Curvature
public import Papers.arxiv_2308_13308.RicciCurvature
public import Papers.arxiv_2308_13308.FLRWBase
public import Papers.arxiv_2308_13308.FLRWRicci

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# 4D Anisotropic Conformal FLRW Ricci Tensors, Scalars, and Isotropic Reduction

Formalizes the 4-dimensional FLRW conformal adapted differential operators, horizontal and
vertical Ricci curvature components (`R_{νρ}`, `S_{bc}`), conformal curvature scalars (`R`, `S`,
`ℛ`), the isotropic vertical reduction `f(x, y) = g(x, y⁰)`, and the paper's stated Section 5
coordinate expressions from Section 5 (`\label{secFRW}`, Eqs. (457)--(498) and line 544) of
*Anisotropic Conformal Dark Gravity on the Lorentz Tangent Bundle Spacetime*
(`arXiv:2308.13308v1`) under standard Lean axioms.

## Main declarations

* FLRW differential operators: `horizCovDerivF_flrw_00`..`33`, `horizLaplacianF_flrw`,
  `horizGradSqF_flrw`, `vertLaplacianF_flrw`, `vertGradSqF_flrw`.
* True FLRW conformal Ricci tensors and scalars: `repairedRicciL_flrw_00`..`33`,
  `repairedRicciM_flrw_00`..`33`, `horizRicci_flrw_diag_eq`, `horizRicci_flrw_00`..`33`,
  `horizRicci_flrw_symm`, `vertRicci_flrw_of_ne`, `vertRicci_flrw_00`..`33`,
  `horizScalarR_flrw`, `horizScalarR_flrw_coord`, `vertScalarS_flrw`, `vertScalarS_flrw_coord`,
  `bundleScalarR_flrw`, `bundleScalarR_flrw_coord`.
* Isotropic vertical reduction `f(x, y) = g(x, y⁰)`: `vertPartial_timeOnly_eq_zero`,
  `vertPartial2_timeOnly_eq_zero`, `vertRicci_flrw_timeOnly_of_ne`, `vertRicci_flrw_timeOnly_00`,
  `vertRicci_flrw_timeOnly_diag`, `vertScalarS_flrw_timeOnly`.
* Paper's stated Section 5 expressions and equivalences/comparisons: `paperFRW_L00`..`33`,
  `paperFRW_M00`..`33`, `paperFRW_R00`..`33`, `paperFRW_S00`..`33`, `paperFRW_S_offdiag`,
  `paperFRW_K`, `paperFRW_L`, `paperFRW_M`, `paperFRW_STilde`, `paperFRW_R`, `paperFRW_S`,
  `paperFRW_bundleR`, `paperFRW_L_eq`, `paperFRW_M_eq`, `paperFRW_STilde_eq`, `paperFRW_R_eq`,
  `paperFRW_S_eq`, `paperFRW_bundleR_eq_operators`, and comparison identities.

## Source correspondence

* `apssamp.tex` (Section 5 `\label{secFRW}`, Eqs. (457)--(498) and line 544): anisotropic
  conformal FLRW Ricci components, scalar curvatures, and isotropic `f(x, y⁰)` reduction.

## Formalization Notes

* Eqs. (464)--(471), (477)--(483), (488)--(497), and line 544 inherit the Section 2 discrepancies
  together with Section 5-specific errors: `paperFRW_L00` has `2 κ a² r / (1 - κ r²)²` instead of
  `-3` on `δ_{00} f` and `(2 - κ r²)` instead of `(2 - 3 κ r²)` on `δ_1 f`; `paperFRW_L11..33`
  omit `-3 δ_{ii} f` and carry altered lower-order coefficients (`paperFRW_L22` has
  `-cot θ δ_3 f` for `-cot θ δ_2 f`); `paperFRW_S00` prints `(∂̄_3 f)^3`; `paperFRW_STilde`
  (Eq. (497)) has the opposite sign on `Δ_V f` compared to `paperVertScalarSTilde` (Eq. (283));
  and line 544 gives `S_{00} = 0` rather than `-(3/2) ∂̄_{00} f`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_13308

open Filter Matrix Set Topology FinslerGeometry
open scoped ContDiff

/-! ### Private Helpers -/

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

private lemma partialDeriv_eq_deriv_line
    {f : EuclideanSpace ℝ (Fin 4) → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hf : DifferentiableAt ℝ f x) (mu : Fin 4) {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ f (x + s • EuclideanSpace.single mu 1)) d 0) :
    partialDeriv f x mu = d := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single mu (1 : ℝ))
      (EuclideanSpace.single mu 1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single mu (1 : ℝ)))
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single mu (1 : ℝ)) := by
    simpa [zero_smul, add_zero] using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 hline).unique hd

private lemma partialDeriv_const_on_coord {φ : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} {mu : Fin 4}
    (hconst : ∀ s : ℝ, φ (x + s • EuclideanSpace.single mu 1) = φ x) :
    partialDeriv φ x mu = 0 := by
  by_cases hd : DifferentiableAt ℝ φ x
  · refine partialDeriv_eq_deriv_line hd mu ?_
    simp_rw [hconst]
    exact hasDerivAt_const (0 : ℝ) (φ x)
  · simp [partialDeriv_apply, fderiv_zero_of_not_differentiableAt hd]

private lemma sum_flrwMetricInv_mul
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0) (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (F : Fin 4 → Fin 4 → ℝ) :
    ∑ i : Fin 4, ∑ j : Fin 4, metricInv (flrwBaseMetric a κ) x i j * F i j =
      -F 0 0 + ((1 - κ * x 1 ^ 2) / a (x 0) ^ 2) * F 1 1 + (1 / (x 1 * a (x 0)) ^ 2) * F 2 2 +
        (1 / (x 1 * a (x 0) * Real.sin (x 2)) ^ 2) * F 3 3 := by
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, flrwMetricInv_eq_diagonal ha hk hr hsin, Matrix.diagonal_apply]
  norm_num [Fin.ext_iff]

private lemma sum_flrwMetricInv_mul_sq
    {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0) (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (G : Fin 4 → ℝ) :
    ∑ i : Fin 4, ∑ j : Fin 4, metricInv (flrwBaseMetric a κ) x i j * G i * G j =
      -(G 0 ^ 2) + ((1 - κ * x 1 ^ 2) / a (x 0) ^ 2) * G 1 ^ 2 +
        (1 / (x 1 * a (x 0)) ^ 2) * G 2 ^ 2 +
        (1 / (x 1 * a (x 0) * Real.sin (x 2)) ^ 2) * G 3 ^ 2 := by
  have hrew : ∑ i : Fin 4, ∑ j : Fin 4, metricInv (flrwBaseMetric a κ) x i j * G i * G j =
      ∑ i : Fin 4, ∑ j : Fin 4, metricInv (flrwBaseMetric a κ) x i j * (G i * G j) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, sum_flrwMetricInv_mul ha hk hr hsin]; ring

/-! ### 1. FLRW Adapted Differential Operators -/

section FLRWOperators

/-- `(0, 0)` component of the base-covariant adapted horizontal Hessian `∇_0 (δ_0 f)` for FLRW. -/
theorem horizCovDerivF_flrw_00 {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    horizCovDerivF (flrwBaseMetric a κ) N f p 0 0 =
      adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p := by
  rw [horizCovDerivF_def, Fin.sum_univ_four]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring

/-- `(1, 1)` component of the base-covariant adapted horizontal Hessian `∇_1 (δ_1 f)` for FLRW. -/
theorem horizCovDerivF_flrw_11 {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    horizCovDerivF (flrwBaseMetric a κ) N f p 1 1 =
      adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p -
        (a (p.1 0) * deriv a (p.1 0) / (1 - κ * p.1 1 ^ 2)) * adaptedDeriv N f 0 p -
        (κ * p.1 1 / (1 - κ * p.1 1 ^ 2)) * adaptedDeriv N f 1 p := by
  rw [horizCovDerivF_def, Fin.sum_univ_four]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring

/-- `(2, 2)` component of the base-covariant adapted horizontal Hessian `∇_2 (δ_2 f)` for FLRW. -/
theorem horizCovDerivF_flrw_22 {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    horizCovDerivF (flrwBaseMetric a κ) N f p 2 2 =
      adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p -
        p.1 1 ^ 2 * a (p.1 0) * deriv a (p.1 0) * adaptedDeriv N f 0 p +
        p.1 1 * (1 - κ * p.1 1 ^ 2) * adaptedDeriv N f 1 p := by
  rw [horizCovDerivF_def, Fin.sum_univ_four]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring

/-- `(3, 3)` component of the base-covariant adapted horizontal Hessian `∇_3 (δ_3 f)` for FLRW. -/
theorem horizCovDerivF_flrw_33 {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    horizCovDerivF (flrwBaseMetric a κ) N f p 3 3 =
      adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p -
        p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * a (p.1 0) * deriv a (p.1 0) * adaptedDeriv N f 0 p +
        p.1 1 * (1 - κ * p.1 1 ^ 2) * Real.sin (p.1 2) ^ 2 * adaptedDeriv N f 1 p +
        Real.sin (p.1 2) * Real.cos (p.1 2) * adaptedDeriv N f 2 p := by
  rw [horizCovDerivF_def, Fin.sum_univ_four]
  simp only [baseChristoffel_flrw_eq hdiff ha hk hr hsin]; ring

/-- Explicit coordinate formula for the 4D FLRW adapted horizontal Laplacian `Δ_H f`. -/
theorem horizLaplacianF_flrw {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    horizLaplacianF (flrwBaseMetric a κ) N f p =
      -adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p +
        ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) *
          adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p +
        (1 / (p.1 1 * a (p.1 0)) ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p +
        (1 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) *
          adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p -
        3 * (deriv a (p.1 0) / a (p.1 0)) * adaptedDeriv N f 0 p +
        ((2 - 3 * κ * p.1 1 ^ 2) / (p.1 1 * a (p.1 0) ^ 2)) * adaptedDeriv N f 1 p +
        (Real.cos (p.1 2) / (p.1 1 ^ 2 * a (p.1 0) ^ 2 * Real.sin (p.1 2))) *
          adaptedDeriv N f 2 p := by
  rw [horizLaplacianF_def, sum_flrwMetricInv_mul ha hk hr hsin,
    horizCovDerivF_flrw_00 N f hdiff ha hk hr hsin,
    horizCovDerivF_flrw_11 N f hdiff ha hk hr hsin,
    horizCovDerivF_flrw_22 N f hdiff ha hk hr hsin,
    horizCovDerivF_flrw_33 N f hdiff ha hk hr hsin]
  have hk' : 1 - p.1 1 ^ 2 * κ ≠ 0 := by rwa [mul_comm]
  field_simp [ha, hk, hk', hr, hsin]; ring

/-- Explicit coordinate formula for the 4D FLRW adapted horizontal squared gradient `|∇_H f|²`. -/
theorem horizGradSqF_flrw {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    horizGradSqF (flrwBaseMetric a κ) N f p =
      -(adaptedDeriv N f 0 p ^ 2) +
        ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N f 1 p ^ 2 +
        (1 / (p.1 1 * a (p.1 0)) ^ 2) * adaptedDeriv N f 2 p ^ 2 +
        (1 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) * adaptedDeriv N f 3 p ^ 2 := by
  rw [horizGradSqF_def]
  exact sum_flrwMetricInv_mul_sq ha hk hr hsin (fun i ↦ adaptedDeriv N f i p)

/-- Explicit coordinate formula for the 4D FLRW vertical Laplacian `Δ_V f`. -/
theorem vertLaplacianF_flrw {a : ℝ → ℝ} {κ : ℝ}
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    vertLaplacianF (flrwBaseMetric a κ) f p =
      -vertPartial (vertPartial f 0) 0 p +
        ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * vertPartial (vertPartial f 1) 1 p +
        (1 / (p.1 1 * a (p.1 0)) ^ 2) * vertPartial (vertPartial f 2) 2 p +
        (1 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) * vertPartial (vertPartial f 3) 3 p := by
  rw [vertLaplacianF_def]
  exact sum_flrwMetricInv_mul ha hk hr hsin (fun i j ↦ vertPartial (vertPartial f j) i p)

/-- Explicit coordinate formula for the 4D FLRW vertical squared gradient `|∇_V f|²`. -/
theorem vertGradSqF_flrw {a : ℝ → ℝ} {κ : ℝ}
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    vertGradSqF (flrwBaseMetric a κ) f p =
      -(vertPartial f 0 p ^ 2) +
        ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * vertPartial f 1 p ^ 2 +
        (1 / (p.1 1 * a (p.1 0)) ^ 2) * vertPartial f 2 p ^ 2 +
        (1 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) * vertPartial f 3 p ^ 2 := by
  rw [vertGradSqF_def]
  exact sum_flrwMetricInv_mul_sq ha hk hr hsin (fun i ↦ vertPartial f i p)

end FLRWOperators

/-! ### 2. True FLRW Conformal Ricci Tensors and Scalar Curvatures -/

section TrueFLRWConformalRicci

/-- `(0, 0)` component of the repaired linear horizontal Ricci correction `𝓛_{00}` for FLRW. -/
theorem repairedRicciL_flrw_00 {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0)
    (hf : ContDiffAt ℝ 2 f p) (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p) :
    repairedRicciL (flrwBaseMetric a κ) N f p 0 0 =
      -3 * adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p +
        ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) *
          adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p +
        (1 / (p.1 1 * a (p.1 0)) ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p +
        (1 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) *
          adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p -
        3 * (deriv a (p.1 0) / a (p.1 0)) * adaptedDeriv N f 0 p +
        ((2 - 3 * κ * p.1 1 ^ 2) / (p.1 1 * a (p.1 0) ^ 2)) * adaptedDeriv N f 1 p +
        (Real.cos (p.1 2) / (p.1 1 ^ 2 * a (p.1 0) ^ 2 * Real.sin (p.1 2))) *
          adaptedDeriv N f 2 p := by
  rw [repairedRicciL_eq_symmCore N (flrwBaseMetric_eventually_isSymm a κ p.1) hf hN,
    metricMatrix_flrwBaseMetric, horizCovDerivF_flrw_00 N f hdiff ha hk hr hsin,
    horizLaplacianF_flrw N f hdiff ha hk hr hsin]
  simp only [Nat.cast_ofNat, flrwCoordMatrix_zero_zero]; ring

/-- `(1, 1)` component of the repaired linear horizontal Ricci correction `𝓛_{11}` for FLRW. -/
theorem repairedRicciL_flrw_11 {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0)
    (hf : ContDiffAt ℝ 2 f p) (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p) :
    repairedRicciL (flrwBaseMetric a κ) N f p 1 1 =
      (a (p.1 0) ^ 2 / (1 - κ * p.1 1 ^ 2)) *
          adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p -
        3 * adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p -
        (1 / (p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2))) *
          adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p -
        (1 / (p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * (1 - κ * p.1 1 ^ 2))) *
          adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p +
        (5 * a (p.1 0) * deriv a (p.1 0) / (1 - κ * p.1 1 ^ 2)) * adaptedDeriv N f 0 p +
        ((-2 + 5 * κ * p.1 1 ^ 2) / (p.1 1 * (1 - κ * p.1 1 ^ 2))) * adaptedDeriv N f 1 p -
        (Real.cos (p.1 2) / (p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2) * Real.sin (p.1 2))) *
          adaptedDeriv N f 2 p := by
  rw [repairedRicciL_eq_symmCore N (flrwBaseMetric_eventually_isSymm a κ p.1) hf hN,
    metricMatrix_flrwBaseMetric, horizCovDerivF_flrw_11 N f hdiff ha hk hr hsin,
    horizLaplacianF_flrw N f hdiff ha hk hr hsin]
  simp only [Nat.cast_ofNat, flrwCoordMatrix_one_one]
  have hk' : 1 - p.1 1 ^ 2 * κ ≠ 0 := by rwa [mul_comm]
  field_simp [ha, hk, hk', hr, hsin]; ring

/-- `(2, 2)` component of the repaired linear horizontal Ricci correction `𝓛_{22}` for FLRW. -/
theorem repairedRicciL_flrw_22 {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0)
    (hf : ContDiffAt ℝ 2 f p) (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p) :
    repairedRicciL (flrwBaseMetric a κ) N f p 2 2 =
      p.1 1 ^ 2 * a (p.1 0) ^ 2 * adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p -
        p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p -
        3 * adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p -
        (1 / Real.sin (p.1 2) ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p +
        5 * p.1 1 ^ 2 * a (p.1 0) * deriv a (p.1 0) * adaptedDeriv N f 0 p -
        p.1 1 * (4 - 5 * κ * p.1 1 ^ 2) * adaptedDeriv N f 1 p -
        (Real.cos (p.1 2) / Real.sin (p.1 2)) * adaptedDeriv N f 2 p := by
  rw [repairedRicciL_eq_symmCore N (flrwBaseMetric_eventually_isSymm a κ p.1) hf hN,
    metricMatrix_flrwBaseMetric, horizCovDerivF_flrw_22 N f hdiff ha hk hr hsin,
    horizLaplacianF_flrw N f hdiff ha hk hr hsin]
  simp only [Nat.cast_ofNat, flrwCoordMatrix_two_two]
  have hk' : 1 - p.1 1 ^ 2 * κ ≠ 0 := by rwa [mul_comm]
  field_simp [ha, hk, hk', hr, hsin]; ring

/-- `(3, 3)` component of the repaired linear horizontal Ricci correction `𝓛_{33}` for FLRW. -/
theorem repairedRicciL_flrw_33 {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0)
    (hf : ContDiffAt ℝ 2 f p) (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p) :
    repairedRicciL (flrwBaseMetric a κ) N f p 3 3 =
      p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * a (p.1 0) ^ 2 *
          adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p -
        p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * (1 - κ * p.1 1 ^ 2) *
          adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p -
        Real.sin (p.1 2) ^ 2 * adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p -
        3 * adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p +
        5 * p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * a (p.1 0) * deriv a (p.1 0) *
          adaptedDeriv N f 0 p -
        p.1 1 * (4 - 5 * κ * p.1 1 ^ 2) * Real.sin (p.1 2) ^ 2 * adaptedDeriv N f 1 p -
        3 * Real.sin (p.1 2) * Real.cos (p.1 2) * adaptedDeriv N f 2 p := by
  rw [repairedRicciL_eq_symmCore N (flrwBaseMetric_eventually_isSymm a κ p.1) hf hN,
    metricMatrix_flrwBaseMetric, horizCovDerivF_flrw_33 N f hdiff ha hk hr hsin,
    horizLaplacianF_flrw N f hdiff ha hk hr hsin]
  simp only [Nat.cast_ofNat, flrwCoordMatrix_three_three]
  have hk' : 1 - p.1 1 ^ 2 * κ ≠ 0 := by rwa [mul_comm]
  field_simp [ha, hk, hk', hr, hsin]; ring

/-- `(0, 0)` component of the repaired quadratic horizontal Ricci correction `M_{00}` for FLRW. -/
theorem repairedRicciM_flrw_00 {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    repairedRicciM (flrwBaseMetric a κ) N f p 0 0 =
      2 * (((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N f 1 p ^ 2 +
        (1 / (p.1 1 * a (p.1 0)) ^ 2) * adaptedDeriv N f 2 p ^ 2 +
        (1 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) * adaptedDeriv N f 3 p ^ 2) := by
  rw [repairedRicciM_def, metricMatrix_flrwBaseMetric, horizGradSqF_flrw N f ha hk hr hsin]
  simp only [Nat.cast_ofNat, flrwCoordMatrix_zero_zero]; ring

/-- `(1, 1)` component of the repaired quadratic horizontal Ricci correction `M_{11}` for FLRW. -/
theorem repairedRicciM_flrw_11 {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    repairedRicciM (flrwBaseMetric a κ) N f p 1 1 =
      2 * ((a (p.1 0) ^ 2 / (1 - κ * p.1 1 ^ 2)) * adaptedDeriv N f 0 p ^ 2 -
        (1 / (p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2))) * adaptedDeriv N f 2 p ^ 2 -
        (1 / (p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * (1 - κ * p.1 1 ^ 2))) *
          adaptedDeriv N f 3 p ^ 2) := by
  rw [repairedRicciM_def, metricMatrix_flrwBaseMetric, horizGradSqF_flrw N f ha hk hr hsin]
  simp only [Nat.cast_ofNat, flrwCoordMatrix_one_one]
  have hk' : 1 - p.1 1 ^ 2 * κ ≠ 0 := by rwa [mul_comm]
  field_simp [ha, hk, hk', hr, hsin]; ring

/-- `(2, 2)` component of the repaired quadratic horizontal Ricci correction `M_{22}` for FLRW. -/
theorem repairedRicciM_flrw_22 {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    repairedRicciM (flrwBaseMetric a κ) N f p 2 2 =
      2 * (p.1 1 ^ 2 * a (p.1 0) ^ 2 * adaptedDeriv N f 0 p ^ 2 -
        p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2) * adaptedDeriv N f 1 p ^ 2 -
        (1 / Real.sin (p.1 2) ^ 2) * adaptedDeriv N f 3 p ^ 2) := by
  rw [repairedRicciM_def, metricMatrix_flrwBaseMetric, horizGradSqF_flrw N f ha hk hr hsin]
  simp only [Nat.cast_ofNat, flrwCoordMatrix_two_two]
  field_simp [ha, hk, hr, hsin]; ring

/-- `(3, 3)` component of the repaired quadratic horizontal Ricci correction `M_{33}` for FLRW. -/
theorem repairedRicciM_flrw_33 {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    repairedRicciM (flrwBaseMetric a κ) N f p 3 3 =
      2 * (p.1 1 ^ 2 * a (p.1 0) ^ 2 * Real.sin (p.1 2) ^ 2 * adaptedDeriv N f 0 p ^ 2 -
        p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2) * Real.sin (p.1 2) ^ 2 * adaptedDeriv N f 1 p ^ 2 -
        Real.sin (p.1 2) ^ 2 * adaptedDeriv N f 2 p ^ 2) := by
  rw [repairedRicciM_def, metricMatrix_flrwBaseMetric, horizGradSqF_flrw N f ha hk hr hsin]
  simp only [Nat.cast_ofNat, flrwCoordMatrix_three_three]
  field_simp [ha, hk, hr, hsin]; ring

/-- Diagonal conformal decomposition `R_{ii} = K_{ii} + 2⁻¹ 𝓛_{ii} + 4⁻¹ M_{ii}` for FLRW. -/
theorem horizRicci_flrw_diag_eq {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0)
    (hf : ContDiffAt ℝ 2 f p) (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p) (i : Fin 4) :
    horizRicci (flrwBaseMetric a κ) N f p i i =
      baseRicci (flrwBaseMetric a κ) p.1 i i +
        2⁻¹ * repairedRicciL (flrwBaseMetric a κ) N f p i i +
        4⁻¹ * repairedRicciM (flrwBaseMetric a κ) N f p i i :=
  horizRicci_eq_decomp N (contDiffAt_flrwBaseMetric ha2 hk)
    (flrwBaseMetric_eventually_isSymm a κ p.1) (flrwBaseMetric_nondegenerate ha hk hr hsin)
    hf hN i i

/-- Explicit `(0, 0)` component of the FLRW horizontal Ricci tensor `R_{00}`. -/
theorem horizRicci_flrw_00 {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0)
    (hf : ContDiffAt ℝ 2 f p) (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p) :
    horizRicci (flrwBaseMetric a κ) N f p 0 0 =
      -3 * deriv (deriv a) (p.1 0) / a (p.1 0) +
        2⁻¹ * (-3 * adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p +
          ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) *
            adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p +
          (1 / (p.1 1 * a (p.1 0)) ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p +
          (1 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) *
            adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p -
          3 * (deriv a (p.1 0) / a (p.1 0)) * adaptedDeriv N f 0 p +
          ((2 - 3 * κ * p.1 1 ^ 2) / (p.1 1 * a (p.1 0) ^ 2)) * adaptedDeriv N f 1 p +
          (Real.cos (p.1 2) / (p.1 1 ^ 2 * a (p.1 0) ^ 2 * Real.sin (p.1 2))) *
            adaptedDeriv N f 2 p) +
        2⁻¹ * (((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N f 1 p ^ 2 +
          (1 / (p.1 1 * a (p.1 0)) ^ 2) * adaptedDeriv N f 2 p ^ 2 +
          (1 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) * adaptedDeriv N f 3 p ^ 2) := by
  have hdiff := ha2.differentiableAt (by norm_num)
  rw [horizRicci_flrw_diag_eq N ha2 ha hk hr hsin hf hN 0, baseRicci_flrw_00 ha2 ha hk hr hsin,
    repairedRicciL_flrw_00 N hdiff ha hk hr hsin hf hN, repairedRicciM_flrw_00 N f ha hk hr hsin]
  ring

/-- Explicit `(1, 1)` component of the FLRW horizontal Ricci tensor `R_{11}`. -/
theorem horizRicci_flrw_11 {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0)
    (hf : ContDiffAt ℝ 2 f p) (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p) :
    horizRicci (flrwBaseMetric a κ) N f p 1 1 =
      (a (p.1 0) * deriv (deriv a) (p.1 0) + 2 * deriv a (p.1 0) ^ 2 + 2 * κ) /
          (1 - κ * p.1 1 ^ 2) +
        2⁻¹ * ((a (p.1 0) ^ 2 / (1 - κ * p.1 1 ^ 2)) *
            adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p -
          3 * adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p -
          (1 / (p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2))) *
            adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p -
          (1 / (p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * (1 - κ * p.1 1 ^ 2))) *
            adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p +
          (5 * a (p.1 0) * deriv a (p.1 0) / (1 - κ * p.1 1 ^ 2)) * adaptedDeriv N f 0 p +
          ((-2 + 5 * κ * p.1 1 ^ 2) / (p.1 1 * (1 - κ * p.1 1 ^ 2))) * adaptedDeriv N f 1 p -
          (Real.cos (p.1 2) / (p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2) * Real.sin (p.1 2))) *
            adaptedDeriv N f 2 p) +
        2⁻¹ * ((a (p.1 0) ^ 2 / (1 - κ * p.1 1 ^ 2)) * adaptedDeriv N f 0 p ^ 2 -
          (1 / (p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2))) * adaptedDeriv N f 2 p ^ 2 -
          (1 / (p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * (1 - κ * p.1 1 ^ 2))) *
            adaptedDeriv N f 3 p ^ 2) := by
  have hdiff := ha2.differentiableAt (by norm_num)
  rw [horizRicci_flrw_diag_eq N ha2 ha hk hr hsin hf hN 1, baseRicci_flrw_11 ha2 ha hk hr hsin,
    repairedRicciL_flrw_11 N hdiff ha hk hr hsin hf hN, repairedRicciM_flrw_11 N f ha hk hr hsin]
  ring

/-- Explicit `(2, 2)` component of the FLRW horizontal Ricci tensor `R_{22}`. -/
theorem horizRicci_flrw_22 {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0)
    (hf : ContDiffAt ℝ 2 f p) (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p) :
    horizRicci (flrwBaseMetric a κ) N f p 2 2 =
      p.1 1 ^ 2 * (a (p.1 0) * deriv (deriv a) (p.1 0) + 2 * deriv a (p.1 0) ^ 2 + 2 * κ) +
        2⁻¹ * (p.1 1 ^ 2 * a (p.1 0) ^ 2 * adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p -
          p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p -
          3 * adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p -
          (1 / Real.sin (p.1 2) ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p +
          5 * p.1 1 ^ 2 * a (p.1 0) * deriv a (p.1 0) * adaptedDeriv N f 0 p -
          p.1 1 * (4 - 5 * κ * p.1 1 ^ 2) * adaptedDeriv N f 1 p -
          (Real.cos (p.1 2) / Real.sin (p.1 2)) * adaptedDeriv N f 2 p) +
        2⁻¹ * (p.1 1 ^ 2 * a (p.1 0) ^ 2 * adaptedDeriv N f 0 p ^ 2 -
          p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2) * adaptedDeriv N f 1 p ^ 2 -
          (1 / Real.sin (p.1 2) ^ 2) * adaptedDeriv N f 3 p ^ 2) := by
  have hdiff := ha2.differentiableAt (by norm_num)
  rw [horizRicci_flrw_diag_eq N ha2 ha hk hr hsin hf hN 2, baseRicci_flrw_22 ha2 ha hk hr hsin,
    repairedRicciL_flrw_22 N hdiff ha hk hr hsin hf hN, repairedRicciM_flrw_22 N f ha hk hr hsin]
  ring

/-- Explicit `(3, 3)` component of the FLRW horizontal Ricci tensor `R_{33}`. -/
theorem horizRicci_flrw_33 {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0)
    (hf : ContDiffAt ℝ 2 f p) (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p) :
    horizRicci (flrwBaseMetric a κ) N f p 3 3 =
      p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 *
          (a (p.1 0) * deriv (deriv a) (p.1 0) + 2 * deriv a (p.1 0) ^ 2 + 2 * κ) +
        2⁻¹ * (p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * a (p.1 0) ^ 2 *
            adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p -
          p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * (1 - κ * p.1 1 ^ 2) *
            adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p -
          Real.sin (p.1 2) ^ 2 * adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p -
          3 * adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p +
          5 * p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * a (p.1 0) * deriv a (p.1 0) *
            adaptedDeriv N f 0 p -
          p.1 1 * (4 - 5 * κ * p.1 1 ^ 2) * Real.sin (p.1 2) ^ 2 * adaptedDeriv N f 1 p -
          3 * Real.sin (p.1 2) * Real.cos (p.1 2) * adaptedDeriv N f 2 p) +
        2⁻¹ * (p.1 1 ^ 2 * a (p.1 0) ^ 2 * Real.sin (p.1 2) ^ 2 * adaptedDeriv N f 0 p ^ 2 -
          p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2) * Real.sin (p.1 2) ^ 2 * adaptedDeriv N f 1 p ^ 2 -
          Real.sin (p.1 2) ^ 2 * adaptedDeriv N f 2 p ^ 2) := by
  have hdiff := ha2.differentiableAt (by norm_num)
  rw [horizRicci_flrw_diag_eq N ha2 ha hk hr hsin hf hN 3, baseRicci_flrw_33 ha2 ha hk hr hsin,
    repairedRicciL_flrw_33 N hdiff ha hk hr hsin hf hN, repairedRicciM_flrw_33 N f ha hk hr hsin]
  ring

/-- Symmetry of the FLRW horizontal Ricci tensor `R_{νρ} = R_{ρν}` when the nonlinear connection
is integrable at `(p, nu, rho)`. -/
theorem horizRicci_flrw_symm {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0)
    (hf : ContDiffAt ℝ 2 f p) (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p)
    {nu rho : Fin 4} (hR : ∀ c : Fin 4, nonlinIntegrability N p c nu rho = 0) :
    horizRicci (flrwBaseMetric a κ) N f p nu rho =
      horizRicci (flrwBaseMetric a κ) N f p rho nu :=
  horizRicci_symm_of_integrable N (contDiffAt_flrwBaseMetric ha2 hk)
    (flrwBaseMetric_eventually_isSymm a κ p.1) (flrwBaseMetric_nondegenerate ha hk hr hsin)
    hf hN hR

/-- Off-diagonal components (`b ≠ c`) of the 4D FLRW vertical Ricci tensor `S_{bc}`. -/
theorem vertRicci_flrw_of_ne {a : ℝ → ℝ} {κ : ℝ}
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0) (hr : p.1 1 ≠ 0)
    (hsin : Real.sin (p.1 2) ≠ 0) (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2)
    {b c : Fin 4} (hbc : b ≠ c) :
    vertRicci (flrwBaseMetric a κ) f p b c =
      -(vertPartial (vertPartial f b) c p - 2⁻¹ * vertPartial f b p * vertPartial f c p) := by
  rw [vertRicci_eq_decomp (flrwBaseMetric_isSymm a κ p.1)
      (flrwBaseMetric_nondegenerate ha hk hr hsin) hf b c,
    metricMatrix_flrwBaseMetric, flrwCoordMatrix_of_ne a κ p.1 hbc]
  norm_num

/-- Explicit `(0, 0)` component of the 4D FLRW vertical Ricci tensor `S_{00}`. -/
theorem vertRicci_flrw_00 {a : ℝ → ℝ} {κ : ℝ}
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0) (hr : p.1 1 ≠ 0)
    (hsin : Real.sin (p.1 2) ≠ 0) (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2) :
    vertRicci (flrwBaseMetric a κ) f p 0 0 =
      -(3 / 2 : ℝ) * vertPartial (vertPartial f 0) 0 p +
        2⁻¹ * (((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) *
            (vertPartial (vertPartial f 1) 1 p + vertPartial f 1 p ^ 2) +
          (1 / (p.1 1 * a (p.1 0)) ^ 2) *
            (vertPartial (vertPartial f 2) 2 p + vertPartial f 2 p ^ 2) +
          (1 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) *
            (vertPartial (vertPartial f 3) 3 p + vertPartial f 3 p ^ 2)) := by
  rw [vertRicci_eq_decomp (flrwBaseMetric_isSymm a κ p.1)
      (flrwBaseMetric_nondegenerate ha hk hr hsin) hf 0 0,
    metricMatrix_flrwBaseMetric, vertLaplacianF_flrw f ha hk hr hsin,
    vertGradSqF_flrw f ha hk hr hsin]
  simp only [Nat.cast_ofNat, flrwCoordMatrix_zero_zero]; ring

/-- Explicit `(1, 1)` component of the 4D FLRW vertical Ricci tensor `S_{11}`. -/
theorem vertRicci_flrw_11 {a : ℝ → ℝ} {κ : ℝ}
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0) (hr : p.1 1 ≠ 0)
    (hsin : Real.sin (p.1 2) ≠ 0) (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2) :
    vertRicci (flrwBaseMetric a κ) f p 1 1 =
      2⁻¹ * ((a (p.1 0) ^ 2 / (1 - κ * p.1 1 ^ 2)) *
            (vertPartial (vertPartial f 0) 0 p + vertPartial f 0 p ^ 2) -
          (1 / (p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2))) *
            (vertPartial (vertPartial f 2) 2 p + vertPartial f 2 p ^ 2) -
          (1 / (p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * (1 - κ * p.1 1 ^ 2))) *
            (vertPartial (vertPartial f 3) 3 p + vertPartial f 3 p ^ 2)) -
        (3 / 2 : ℝ) * vertPartial (vertPartial f 1) 1 p := by
  rw [vertRicci_eq_decomp (flrwBaseMetric_isSymm a κ p.1)
      (flrwBaseMetric_nondegenerate ha hk hr hsin) hf 1 1,
    metricMatrix_flrwBaseMetric, vertLaplacianF_flrw f ha hk hr hsin,
    vertGradSqF_flrw f ha hk hr hsin]
  simp only [Nat.cast_ofNat, flrwCoordMatrix_one_one]
  have hk' : 1 - p.1 1 ^ 2 * κ ≠ 0 := by rwa [mul_comm]
  field_simp [ha, hk, hk', hr, hsin]; ring

/-- Explicit `(2, 2)` component of the 4D FLRW vertical Ricci tensor `S_{22}`. -/
theorem vertRicci_flrw_22 {a : ℝ → ℝ} {κ : ℝ}
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0) (hr : p.1 1 ≠ 0)
    (hsin : Real.sin (p.1 2) ≠ 0) (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2) :
    vertRicci (flrwBaseMetric a κ) f p 2 2 =
      2⁻¹ * (p.1 1 ^ 2 * a (p.1 0) ^ 2 *
            (vertPartial (vertPartial f 0) 0 p + vertPartial f 0 p ^ 2) -
          p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2) *
            (vertPartial (vertPartial f 1) 1 p + vertPartial f 1 p ^ 2) -
          (1 / Real.sin (p.1 2) ^ 2) *
            (vertPartial (vertPartial f 3) 3 p + vertPartial f 3 p ^ 2)) -
        (3 / 2 : ℝ) * vertPartial (vertPartial f 2) 2 p := by
  rw [vertRicci_eq_decomp (flrwBaseMetric_isSymm a κ p.1)
      (flrwBaseMetric_nondegenerate ha hk hr hsin) hf 2 2,
    metricMatrix_flrwBaseMetric, vertLaplacianF_flrw f ha hk hr hsin,
    vertGradSqF_flrw f ha hk hr hsin]
  simp only [Nat.cast_ofNat, flrwCoordMatrix_two_two]
  field_simp [ha, hk, hr, hsin]; ring

/-- Explicit `(3, 3)` component of the 4D FLRW vertical Ricci tensor `S_{33}`. -/
theorem vertRicci_flrw_33 {a : ℝ → ℝ} {κ : ℝ}
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0) (hr : p.1 1 ≠ 0)
    (hsin : Real.sin (p.1 2) ≠ 0) (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2) :
    vertRicci (flrwBaseMetric a κ) f p 3 3 =
      2⁻¹ * (p.1 1 ^ 2 * a (p.1 0) ^ 2 * Real.sin (p.1 2) ^ 2 *
            (vertPartial (vertPartial f 0) 0 p + vertPartial f 0 p ^ 2) -
          p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2) * Real.sin (p.1 2) ^ 2 *
            (vertPartial (vertPartial f 1) 1 p + vertPartial f 1 p ^ 2) -
          Real.sin (p.1 2) ^ 2 *
            (vertPartial (vertPartial f 2) 2 p + vertPartial f 2 p ^ 2)) -
        (3 / 2 : ℝ) * vertPartial (vertPartial f 3) 3 p := by
  rw [vertRicci_eq_decomp (flrwBaseMetric_isSymm a κ p.1)
      (flrwBaseMetric_nondegenerate ha hk hr hsin) hf 3 3,
    metricMatrix_flrwBaseMetric, vertLaplacianF_flrw f ha hk hr hsin,
    vertGradSqF_flrw f ha hk hr hsin]
  simp only [Nat.cast_ofNat, flrwCoordMatrix_three_three]
  field_simp [ha, hk, hr, hsin]; ring

/-- Operator decomposition of the 4D FLRW horizontal scalar curvature `R`. -/
theorem horizScalarR_flrw {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0)
    (hf : ContDiffAt ℝ 2 f p) (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p) :
    horizScalarR (flrwBaseMetric a κ) N f p =
      Real.exp (-f p) * (baseScalarK (flrwBaseMetric a κ) p.1 -
        3 * horizLaplacianF (flrwBaseMetric a κ) N f p -
        (3 / 2 : ℝ) * horizGradSqF (flrwBaseMetric a κ) N f p) := by
  rw [horizScalarR_eq_decomp N (contDiffAt_flrwBaseMetric ha2 hk)
    (flrwBaseMetric_eventually_isSymm a κ p.1) (flrwBaseMetric_nondegenerate ha hk hr hsin) hf hN]
  norm_num

/-- Explicit coordinate formula for the 4D FLRW horizontal scalar curvature `R`. -/
theorem horizScalarR_flrw_coord {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0)
    (hf : ContDiffAt ℝ 2 f p) (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p) :
    horizScalarR (flrwBaseMetric a κ) N f p =
      Real.exp (-f p) *
        (6 * (deriv (deriv a) (p.1 0) / a (p.1 0) + (deriv a (p.1 0) / a (p.1 0)) ^ 2 +
            κ / a (p.1 0) ^ 2) -
          3 * (-adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p +
            ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) *
              adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p +
            (1 / (p.1 1 * a (p.1 0)) ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p +
            (1 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) *
              adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p -
            3 * (deriv a (p.1 0) / a (p.1 0)) * adaptedDeriv N f 0 p +
            ((2 - 3 * κ * p.1 1 ^ 2) / (p.1 1 * a (p.1 0) ^ 2)) * adaptedDeriv N f 1 p +
            (Real.cos (p.1 2) / (p.1 1 ^ 2 * a (p.1 0) ^ 2 * Real.sin (p.1 2))) *
              adaptedDeriv N f 2 p) -
          (3 / 2 : ℝ) * (-(adaptedDeriv N f 0 p ^ 2) +
            ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N f 1 p ^ 2 +
            (1 / (p.1 1 * a (p.1 0)) ^ 2) * adaptedDeriv N f 2 p ^ 2 +
            (1 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) * adaptedDeriv N f 3 p ^ 2)) := by
  have hdiff := ha2.differentiableAt (by norm_num)
  rw [horizScalarR_flrw N ha2 ha hk hr hsin hf hN, baseScalarK_flrw ha2 ha hk hr hsin,
    horizLaplacianF_flrw N f hdiff ha hk hr hsin, horizGradSqF_flrw N f ha hk hr hsin]

/-- Operator decomposition of the 4D FLRW vertical scalar curvature `S`. -/
theorem vertScalarS_flrw {a : ℝ → ℝ} {κ : ℝ}
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0) (hr : p.1 1 ≠ 0)
    (hsin : Real.sin (p.1 2) ≠ 0) (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2) :
    vertScalarS (flrwBaseMetric a κ) f p =
      Real.exp (-f p) * (-3 * vertLaplacianF (flrwBaseMetric a κ) f p -
        (3 / 2 : ℝ) * vertGradSqF (flrwBaseMetric a κ) f p) := by
  rw [vertScalarS_eq_decomp (flrwBaseMetric_isSymm a κ p.1)
    (flrwBaseMetric_nondegenerate ha hk hr hsin) hf]
  norm_num

/-- Explicit coordinate formula for the 4D FLRW vertical scalar curvature `S`. -/
theorem vertScalarS_flrw_coord {a : ℝ → ℝ} {κ : ℝ}
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0) (hr : p.1 1 ≠ 0)
    (hsin : Real.sin (p.1 2) ≠ 0) (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2) :
    vertScalarS (flrwBaseMetric a κ) f p =
      Real.exp (-f p) *
        (-3 * (-vertPartial (vertPartial f 0) 0 p +
            ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * vertPartial (vertPartial f 1) 1 p +
            (1 / (p.1 1 * a (p.1 0)) ^ 2) * vertPartial (vertPartial f 2) 2 p +
            (1 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) *
              vertPartial (vertPartial f 3) 3 p) -
          (3 / 2 : ℝ) * (-(vertPartial f 0 p ^ 2) +
            ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * vertPartial f 1 p ^ 2 +
            (1 / (p.1 1 * a (p.1 0)) ^ 2) * vertPartial f 2 p ^ 2 +
            (1 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) * vertPartial f 3 p ^ 2)) := by
  rw [vertScalarS_flrw ha hk hr hsin hf, vertLaplacianF_flrw f ha hk hr hsin,
    vertGradSqF_flrw f ha hk hr hsin]

/-- Operator decomposition of the 4D FLRW total bundle scalar curvature `ℛ = R + S`. -/
theorem bundleScalarR_flrw {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0)
    (hf : ContDiffAt ℝ 2 f p) (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p) :
    bundleScalarR (flrwBaseMetric a κ) N f p =
      Real.exp (-f p) * (baseScalarK (flrwBaseMetric a κ) p.1 -
        3 * (horizLaplacianF (flrwBaseMetric a κ) N f p +
          vertLaplacianF (flrwBaseMetric a κ) f p) -
        (3 / 2 : ℝ) *
          (horizGradSqF (flrwBaseMetric a κ) N f p + vertGradSqF (flrwBaseMetric a κ) f p)) := by
  rw [bundleScalarR_eq_decomp N (contDiffAt_flrwBaseMetric ha2 hk)
    (flrwBaseMetric_eventually_isSymm a κ p.1) (flrwBaseMetric_nondegenerate ha hk hr hsin) hf hN]
  norm_num

/-- Explicit coordinate formula for the 4D FLRW total bundle scalar curvature `ℛ`. -/
theorem bundleScalarR_flrw_coord {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0)
    (hf : ContDiffAt ℝ 2 f p) (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p) :
    bundleScalarR (flrwBaseMetric a κ) N f p =
      Real.exp (-f p) *
        (6 * (deriv (deriv a) (p.1 0) / a (p.1 0) + (deriv a (p.1 0) / a (p.1 0)) ^ 2 +
            κ / a (p.1 0) ^ 2) -
          3 * (-adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p +
            ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) *
              adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p +
            (1 / (p.1 1 * a (p.1 0)) ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p +
            (1 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) *
              adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p -
            3 * (deriv a (p.1 0) / a (p.1 0)) * adaptedDeriv N f 0 p +
            ((2 - 3 * κ * p.1 1 ^ 2) / (p.1 1 * a (p.1 0) ^ 2)) * adaptedDeriv N f 1 p +
            (Real.cos (p.1 2) / (p.1 1 ^ 2 * a (p.1 0) ^ 2 * Real.sin (p.1 2))) *
              adaptedDeriv N f 2 p +
            (-vertPartial (vertPartial f 0) 0 p +
              ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * vertPartial (vertPartial f 1) 1 p +
              (1 / (p.1 1 * a (p.1 0)) ^ 2) * vertPartial (vertPartial f 2) 2 p +
              (1 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) *
                vertPartial (vertPartial f 3) 3 p)) -
          (3 / 2 : ℝ) * (-(adaptedDeriv N f 0 p ^ 2) +
            ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N f 1 p ^ 2 +
            (1 / (p.1 1 * a (p.1 0)) ^ 2) * adaptedDeriv N f 2 p ^ 2 +
            (1 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) * adaptedDeriv N f 3 p ^ 2 +
            (-(vertPartial f 0 p ^ 2) +
              ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * vertPartial f 1 p ^ 2 +
              (1 / (p.1 1 * a (p.1 0)) ^ 2) * vertPartial f 2 p ^ 2 +
              (1 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) * vertPartial f 3 p ^ 2))) := by
  have hdiff := ha2.differentiableAt (by norm_num)
  rw [bundleScalarR_flrw N ha2 ha hk hr hsin hf hN, baseScalarK_flrw ha2 ha hk hr hsin,
    horizLaplacianF_flrw N f hdiff ha hk hr hsin, horizGradSqF_flrw N f ha hk hr hsin,
    vertLaplacianF_flrw f ha hk hr hsin, vertGradSqF_flrw f ha hk hr hsin]

end TrueFLRWConformalRicci

/-! ### 3. Isotropic Vertical Reduction `f(x, y) = g(x, y⁰)` (`apssamp.tex` line 544) -/

section IsotropicVerticalReduction

private lemma contDiffAt_timeOnly {g : EuclideanSpace ℝ (Fin 4) × ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hg : ContDiffAt ℝ 2 (fun u ↦ g (p.1, u)) (p.2 0)) :
    ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin 4) ↦ g (p.1, w 0)) p.2 :=
  ContDiffAt.comp (g := fun u ↦ g (p.1, u)) (f := fun w : EuclideanSpace ℝ (Fin 4) ↦ w 0)
    p.2 hg (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.contDiffAt

/-- For `f(x, y) = g(x, y⁰)`, all spatial vertical partials `∂̄_c f` (`c ≠ 0`) vanish. -/
theorem vertPartial_timeOnly_eq_zero (g : EuclideanSpace ℝ (Fin 4) × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) {c : Fin 4} (hc : c ≠ 0) :
    vertPartial (fun q ↦ g (q.1, q.2 0)) c p = 0 := by
  rw [vertPartial_def]
  refine partialDeriv_const_on_coord fun s ↦ ?_
  simp [hc.symm]

/-- For `f(x, y) = g(x, y⁰)`, all mixed and spatial second vertical partials `∂̄_c ∂̄_b f`
(`b ≠ 0 ∨ c ≠ 0`) vanish. -/
theorem vertPartial2_timeOnly_eq_zero (g : EuclideanSpace ℝ (Fin 4) × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) {b c : Fin 4}
    (hbc : b ≠ 0 ∨ c ≠ 0) :
    vertPartial (vertPartial (fun q ↦ g (q.1, q.2 0)) b) c p = 0 := by
  rcases hbc with hb | hc
  · have hzero : (fun w ↦ vertPartial (fun q ↦ g (q.1, q.2 0)) b (p.1, w)) = fun _ ↦ 0 := by
      ext w; exact vertPartial_timeOnly_eq_zero g (p.1, w) hb
    rw [vertPartial_apply, hzero]; simp
  · rw [vertPartial_def]
    refine partialDeriv_const_on_coord fun s ↦ ?_
    simp only [vertPartial_apply]
    have hshift : (fun w : EuclideanSpace ℝ (Fin 4) ↦
        g (p.1, (w + s • EuclideanSpace.single c (1 : ℝ)) 0)) =
        fun w ↦ g (p.1, w 0) := by
      ext w; simp [hc.symm]
    rw [← fderiv_comp_add_right (s • EuclideanSpace.single c (1 : ℝ)), hshift]

/-- For `f(x, y) = g(x, y⁰)`, all off-diagonal components (`b ≠ c`) of `vertRicci` vanish. -/
theorem vertRicci_flrw_timeOnly_of_ne {a : ℝ → ℝ} {κ : ℝ}
    {g : EuclideanSpace ℝ (Fin 4) × ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0) (hr : p.1 1 ≠ 0)
    (hsin : Real.sin (p.1 2) ≠ 0) (hg : ContDiffAt ℝ 2 (fun u ↦ g (p.1, u)) (p.2 0))
    {b c : Fin 4} (hbc : b ≠ c) :
    vertRicci (flrwBaseMetric a κ) (fun q ↦ g (q.1, q.2 0)) p b c = 0 := by
  rw [vertRicci_flrw_of_ne ha hk hr hsin (contDiffAt_timeOnly hg) hbc]
  have h2 : vertPartial (vertPartial (fun q ↦ g (q.1, q.2 0)) b) c p = 0 := by
    refine vertPartial2_timeOnly_eq_zero g p ?_
    by_cases hb : b = 0
    · subst hb; exact Or.inr hbc.symm
    · exact Or.inl hb
  have h1 : vertPartial (fun q ↦ g (q.1, q.2 0)) b p *
      vertPartial (fun q ↦ g (q.1, q.2 0)) c p = 0 := by
    by_cases hb : b = 0
    · subst hb; rw [vertPartial_timeOnly_eq_zero g p hbc.symm, mul_zero]
    · rw [vertPartial_timeOnly_eq_zero g p hb, zero_mul]
  rw [h2, mul_assoc, h1]; ring

private lemma vertPartial_timeOnly_spatial_eq_zero (g : EuclideanSpace ℝ (Fin 4) × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    vertPartial (fun q ↦ g (q.1, q.2 0)) 1 p = 0 ∧
      vertPartial (fun q ↦ g (q.1, q.2 0)) 2 p = 0 ∧
      vertPartial (fun q ↦ g (q.1, q.2 0)) 3 p = 0 ∧
      vertPartial (vertPartial (fun q ↦ g (q.1, q.2 0)) 1) 1 p = 0 ∧
      vertPartial (vertPartial (fun q ↦ g (q.1, q.2 0)) 2) 2 p = 0 ∧
      vertPartial (vertPartial (fun q ↦ g (q.1, q.2 0)) 3) 3 p = 0 :=
  ⟨vertPartial_timeOnly_eq_zero g p (by decide),
    vertPartial_timeOnly_eq_zero g p (by decide),
    vertPartial_timeOnly_eq_zero g p (by decide),
    vertPartial2_timeOnly_eq_zero g p (Or.inl (by decide)),
    vertPartial2_timeOnly_eq_zero g p (Or.inl (by decide)),
    vertPartial2_timeOnly_eq_zero g p (Or.inl (by decide))⟩

/-- For `f(x, y) = g(x, y⁰)`, the `(0, 0)` vertical Ricci component is `-(3/2) ∂̄_{00} f`
(in contrast to the paper's `S_{00} = 0` at line 544). -/
theorem vertRicci_flrw_timeOnly_00 {a : ℝ → ℝ} {κ : ℝ}
    {g : EuclideanSpace ℝ (Fin 4) × ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0) (hr : p.1 1 ≠ 0)
    (hsin : Real.sin (p.1 2) ≠ 0) (hg : ContDiffAt ℝ 2 (fun u ↦ g (p.1, u)) (p.2 0)) :
    vertRicci (flrwBaseMetric a κ) (fun q ↦ g (q.1, q.2 0)) p 0 0 =
      -(3 / 2 : ℝ) * vertPartial (vertPartial (fun q ↦ g (q.1, q.2 0)) 0) 0 p := by
  rcases vertPartial_timeOnly_spatial_eq_zero g p with ⟨h1, h2, h3, h11, h22, h33⟩
  rw [vertRicci_flrw_00 ha hk hr hsin (contDiffAt_timeOnly hg), h1, h2, h3, h11, h22, h33]
  ring

/-- For `f(x, y) = g(x, y⁰)` and spatial index `i ≠ 0`,
`S_{ii} = 2⁻¹ γ_{ii} (∂̄_{00} f + (∂̄_0 f)²)`. -/
theorem vertRicci_flrw_timeOnly_diag {a : ℝ → ℝ} {κ : ℝ}
    {g : EuclideanSpace ℝ (Fin 4) × ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0) (hr : p.1 1 ≠ 0)
    (hsin : Real.sin (p.1 2) ≠ 0) (hg : ContDiffAt ℝ 2 (fun u ↦ g (p.1, u)) (p.2 0))
    {i : Fin 4} (hi : i ≠ 0) :
    vertRicci (flrwBaseMetric a κ) (fun q ↦ g (q.1, q.2 0)) p i i =
      2⁻¹ * metricMatrix (flrwBaseMetric a κ) p.1 i i *
        (vertPartial (vertPartial (fun q ↦ g (q.1, q.2 0)) 0) 0 p +
          vertPartial (fun q ↦ g (q.1, q.2 0)) 0 p ^ 2) := by
  have hf := contDiffAt_timeOnly hg
  rcases vertPartial_timeOnly_spatial_eq_zero g p with ⟨h1, h2, h3, h11, h22, h33⟩
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · exact absurd rfl hi
  · rw [vertRicci_flrw_11 ha hk hr hsin hf, metricMatrix_flrwBaseMetric]
    change _ = 2⁻¹ * flrwCoordMatrix a κ p.1 1 1 * _
    rw [flrwCoordMatrix_one_one, h11, h22, h33, h2, h3]; ring
  · rw [vertRicci_flrw_22 ha hk hr hsin hf, metricMatrix_flrwBaseMetric]
    change _ = 2⁻¹ * flrwCoordMatrix a κ p.1 2 2 * _
    rw [flrwCoordMatrix_two_two, h11, h22, h33, h1, h3]; ring
  · rw [vertRicci_flrw_33 ha hk hr hsin hf, metricMatrix_flrwBaseMetric]
    change _ = 2⁻¹ * flrwCoordMatrix a κ p.1 3 3 * _
    rw [flrwCoordMatrix_three_three, h11, h22, h33, h1, h2]; ring

/-- For `f(x, y) = g(x, y⁰)`, the vertical scalar curvature reduces to
`S = (3/2) exp(-f) (2 ∂̄_{00} f + (∂̄_0 f)²)`. -/
theorem vertScalarS_flrw_timeOnly {a : ℝ → ℝ} {κ : ℝ}
    {g : EuclideanSpace ℝ (Fin 4) × ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0) (hr : p.1 1 ≠ 0)
    (hsin : Real.sin (p.1 2) ≠ 0) (hg : ContDiffAt ℝ 2 (fun u ↦ g (p.1, u)) (p.2 0)) :
    vertScalarS (flrwBaseMetric a κ) (fun q ↦ g (q.1, q.2 0)) p =
      (3 / 2 : ℝ) * Real.exp (-g (p.1, p.2 0)) *
        (2 * vertPartial (vertPartial (fun q ↦ g (q.1, q.2 0)) 0) 0 p +
          vertPartial (fun q ↦ g (q.1, q.2 0)) 0 p ^ 2) := by
  rcases vertPartial_timeOnly_spatial_eq_zero g p with ⟨h1, h2, h3, h11, h22, h33⟩
  rw [vertScalarS_flrw_coord ha hk hr hsin (contDiffAt_timeOnly hg), h1, h2, h3, h11, h22, h33]
  ring

end IsotropicVerticalReduction

/-! ### 4. Paper's Stated Section 5 Expressions and Equivalences (`apssamp.tex` lines 457--497) -/

section PaperFLRWExpressions

section PaperFLRWDefs

variable (a : ℝ → ℝ) (κ : ℝ)
  (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
  (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
  (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))

/-- Paper's stated `𝓛_{00}` in `apssamp.tex` Eq. (464). -/
def paperFRW_L00 : ℝ :=
  (2 * κ * a (p.1 0) ^ 2 * p.1 1 / (1 - κ * p.1 1 ^ 2) ^ 2) *
      adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p +
    ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p +
    (1 / (p.1 1 ^ 2 * a (p.1 0) ^ 2)) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p +
    (1 / (p.1 1 ^ 2 * a (p.1 0) ^ 2 * Real.sin (p.1 2) ^ 2)) *
      adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p -
    (3 * deriv a (p.1 0) / a (p.1 0)) * adaptedDeriv N f 0 p +
    ((2 - κ * p.1 1 ^ 2) / (p.1 1 * a (p.1 0) ^ 2)) * adaptedDeriv N f 1 p +
    ((Real.cos (p.1 2) / Real.sin (p.1 2)) / (p.1 1 ^ 2 * a (p.1 0) ^ 2)) * adaptedDeriv N f 2 p

/-- Definitional formula for `paperFRW_L00`. -/
theorem paperFRW_L00_def : paperFRW_L00 a κ N f p =
    (2 * κ * a (p.1 0) ^ 2 * p.1 1 / (1 - κ * p.1 1 ^ 2) ^ 2) *
        adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p +
      ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p +
      (1 / (p.1 1 ^ 2 * a (p.1 0) ^ 2)) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p +
      (1 / (p.1 1 ^ 2 * a (p.1 0) ^ 2 * Real.sin (p.1 2) ^ 2)) *
        adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p -
      (3 * deriv a (p.1 0) / a (p.1 0)) * adaptedDeriv N f 0 p +
      ((2 - κ * p.1 1 ^ 2) / (p.1 1 * a (p.1 0) ^ 2)) * adaptedDeriv N f 1 p +
      ((Real.cos (p.1 2) / Real.sin (p.1 2)) / (p.1 1 ^ 2 * a (p.1 0) ^ 2)) *
        adaptedDeriv N f 2 p := by rfl

/-- Paper's stated `M_{00}` in `apssamp.tex` Eq. (465). -/
def paperFRW_M00 : ℝ :=
  2 * adaptedDeriv N f 0 p ^ 2 - (1 - κ * p.1 1 ^ 2) * (adaptedDeriv N f 1 p / a (p.1 0)) ^ 2 -
    (adaptedDeriv N f 2 p / (p.1 1 * a (p.1 0))) ^ 2 -
    (adaptedDeriv N f 3 p / (p.1 1 * a (p.1 0) * Real.sin (p.1 2))) ^ 2

/-- Definitional formula for `paperFRW_M00`. -/
theorem paperFRW_M00_def : paperFRW_M00 a κ N f p =
    2 * adaptedDeriv N f 0 p ^ 2 - (1 - κ * p.1 1 ^ 2) * (adaptedDeriv N f 1 p / a (p.1 0)) ^ 2 -
      (adaptedDeriv N f 2 p / (p.1 1 * a (p.1 0))) ^ 2 -
      (adaptedDeriv N f 3 p / (p.1 1 * a (p.1 0) * Real.sin (p.1 2))) ^ 2 := by rfl

/-- Paper's stated `𝓛_{11}` in `apssamp.tex` Eq. (466). -/
def paperFRW_L11 : ℝ :=
  (a (p.1 0) ^ 2 * adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p) / (1 - κ * p.1 1 ^ 2) -
    adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p / ((1 - κ * p.1 1 ^ 2) * p.1 1 ^ 2) -
    adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p /
      (p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * (1 - κ * p.1 1 ^ 2)) +
    (4 * a (p.1 0) * deriv a (p.1 0) / (1 - κ * p.1 1 ^ 2)) * adaptedDeriv N f 0 p -
    (2 / p.1 1) * adaptedDeriv N f 1 p -
    ((Real.cos (p.1 2) / Real.sin (p.1 2)) / (p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2))) *
      adaptedDeriv N f 2 p

/-- Definitional formula for `paperFRW_L11`. -/
theorem paperFRW_L11_def : paperFRW_L11 a κ N f p =
    (a (p.1 0) ^ 2 * adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p) / (1 - κ * p.1 1 ^ 2) -
      adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p / ((1 - κ * p.1 1 ^ 2) * p.1 1 ^ 2) -
      adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p /
        (p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * (1 - κ * p.1 1 ^ 2)) +
      (4 * a (p.1 0) * deriv a (p.1 0) / (1 - κ * p.1 1 ^ 2)) * adaptedDeriv N f 0 p -
      (2 / p.1 1) * adaptedDeriv N f 1 p -
      ((Real.cos (p.1 2) / Real.sin (p.1 2)) / (p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2))) *
        adaptedDeriv N f 2 p := by rfl

/-- Paper's stated `M_{11}` in `apssamp.tex` Eq. (467). -/
def paperFRW_M11 : ℝ :=
  -(a (p.1 0) ^ 2 * adaptedDeriv N f 0 p ^ 2 / (1 - κ * p.1 1 ^ 2)) +
    2 * adaptedDeriv N f 1 p ^ 2 +
    adaptedDeriv N f 2 p ^ 2 / ((1 - κ * p.1 1 ^ 2) * p.1 1 ^ 2) +
    adaptedDeriv N f 3 p ^ 2 / (p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * (1 - κ * p.1 1 ^ 2))

/-- Definitional formula for `paperFRW_M11`. -/
theorem paperFRW_M11_def : paperFRW_M11 a κ N f p =
    -(a (p.1 0) ^ 2 * adaptedDeriv N f 0 p ^ 2 / (1 - κ * p.1 1 ^ 2)) +
      2 * adaptedDeriv N f 1 p ^ 2 +
      adaptedDeriv N f 2 p ^ 2 / ((1 - κ * p.1 1 ^ 2) * p.1 1 ^ 2) +
      adaptedDeriv N f 3 p ^ 2 /
        (p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * (1 - κ * p.1 1 ^ 2)) := by rfl

/-- Paper's stated `𝓛_{22}` in `apssamp.tex` Eq. (468), including the printed `-cot θ δ_3 f`. -/
def paperFRW_L22 : ℝ :=
  p.1 1 ^ 2 * a (p.1 0) ^ 2 * adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p -
    p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p -
    adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p / Real.sin (p.1 2) ^ 2 +
    4 * p.1 1 ^ 2 * a (p.1 0) * deriv a (p.1 0) * adaptedDeriv N f 0 p -
    p.1 1 * (3 - 4 * κ * p.1 1 ^ 2) * adaptedDeriv N f 1 p -
    (Real.cos (p.1 2) / Real.sin (p.1 2)) * adaptedDeriv N f 3 p

/-- Definitional formula for `paperFRW_L22`. -/
theorem paperFRW_L22_def : paperFRW_L22 a κ N f p =
    p.1 1 ^ 2 * a (p.1 0) ^ 2 * adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p -
      p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p -
      adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p / Real.sin (p.1 2) ^ 2 +
      4 * p.1 1 ^ 2 * a (p.1 0) * deriv a (p.1 0) * adaptedDeriv N f 0 p -
      p.1 1 * (3 - 4 * κ * p.1 1 ^ 2) * adaptedDeriv N f 1 p -
      (Real.cos (p.1 2) / Real.sin (p.1 2)) * adaptedDeriv N f 3 p := by rfl

/-- Paper's stated `M_{22}` in `apssamp.tex` Eq. (469). -/
def paperFRW_M22 : ℝ :=
  -(p.1 1 ^ 2 * a (p.1 0) ^ 2 * adaptedDeriv N f 0 p ^ 2) +
    p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2) * adaptedDeriv N f 1 p ^ 2 + 2 * adaptedDeriv N f 2 p ^ 2 +
    adaptedDeriv N f 3 p ^ 2 / Real.sin (p.1 2) ^ 2

/-- Definitional formula for `paperFRW_M22`. -/
theorem paperFRW_M22_def : paperFRW_M22 a κ N f p =
    -(p.1 1 ^ 2 * a (p.1 0) ^ 2 * adaptedDeriv N f 0 p ^ 2) +
      p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2) * adaptedDeriv N f 1 p ^ 2 + 2 * adaptedDeriv N f 2 p ^ 2 +
      adaptedDeriv N f 3 p ^ 2 / Real.sin (p.1 2) ^ 2 := by rfl

/-- Paper's stated `𝓛_{33}` in `apssamp.tex` Eq. (470). -/
def paperFRW_L33 : ℝ :=
  p.1 1 ^ 2 * a (p.1 0) ^ 2 * Real.sin (p.1 2) ^ 2 *
      adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p -
    p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * (1 - κ * p.1 1 ^ 2) *
      adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p -
    Real.sin (p.1 2) ^ 2 * adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p +
    4 * p.1 1 ^ 2 * a (p.1 0) * deriv a (p.1 0) * Real.sin (p.1 2) ^ 2 * adaptedDeriv N f 0 p -
    p.1 1 * (3 - 4 * κ * p.1 1 ^ 2) * Real.sin (p.1 2) ^ 2 * adaptedDeriv N f 1 p -
    2 * Real.sin (p.1 2) * Real.cos (p.1 2) * adaptedDeriv N f 2 p

/-- Definitional formula for `paperFRW_L33`. -/
theorem paperFRW_L33_def : paperFRW_L33 a κ N f p =
    p.1 1 ^ 2 * a (p.1 0) ^ 2 * Real.sin (p.1 2) ^ 2 *
        adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p -
      p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * (1 - κ * p.1 1 ^ 2) *
        adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p -
      Real.sin (p.1 2) ^ 2 * adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p +
      4 * p.1 1 ^ 2 * a (p.1 0) * deriv a (p.1 0) * Real.sin (p.1 2) ^ 2 * adaptedDeriv N f 0 p -
      p.1 1 * (3 - 4 * κ * p.1 1 ^ 2) * Real.sin (p.1 2) ^ 2 * adaptedDeriv N f 1 p -
      2 * Real.sin (p.1 2) * Real.cos (p.1 2) * adaptedDeriv N f 2 p := by rfl

/-- Paper's stated `M_{33}` in `apssamp.tex` Eq. (471). -/
def paperFRW_M33 : ℝ :=
  -(p.1 1 ^ 2 * a (p.1 0) ^ 2 * Real.sin (p.1 2) ^ 2 * adaptedDeriv N f 0 p ^ 2) +
    p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * (1 - κ * p.1 1 ^ 2) * adaptedDeriv N f 1 p ^ 2 +
    Real.sin (p.1 2) ^ 2 * adaptedDeriv N f 2 p ^ 2 + 2 * adaptedDeriv N f 3 p ^ 2

/-- Definitional formula for `paperFRW_M33`. -/
theorem paperFRW_M33_def : paperFRW_M33 a κ N f p =
    -(p.1 1 ^ 2 * a (p.1 0) ^ 2 * Real.sin (p.1 2) ^ 2 * adaptedDeriv N f 0 p ^ 2) +
      p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * (1 - κ * p.1 1 ^ 2) * adaptedDeriv N f 1 p ^ 2 +
      Real.sin (p.1 2) ^ 2 * adaptedDeriv N f 2 p ^ 2 + 2 * adaptedDeriv N f 3 p ^ 2 := by rfl

/-- Paper's stated `R_{00}` in `apssamp.tex` Eq. (457). -/
def paperFRW_R00 : ℝ :=
  -3 * deriv (deriv a) (p.1 0) / a (p.1 0) + 2⁻¹ * paperFRW_L00 a κ N f p +
    4⁻¹ * paperFRW_M00 a κ N f p

/-- Definitional formula for `paperFRW_R00`. -/
theorem paperFRW_R00_def : paperFRW_R00 a κ N f p =
    -3 * deriv (deriv a) (p.1 0) / a (p.1 0) + 2⁻¹ * paperFRW_L00 a κ N f p +
      4⁻¹ * paperFRW_M00 a κ N f p := by rfl

/-- Paper's stated `R_{11}` in `apssamp.tex` Eq. (458). -/
def paperFRW_R11 : ℝ :=
  (a (p.1 0) * deriv (deriv a) (p.1 0) + 2 * deriv a (p.1 0) ^ 2 + 2 * κ) / (1 - κ * p.1 1 ^ 2) +
    2⁻¹ * paperFRW_L11 a κ N f p + 4⁻¹ * paperFRW_M11 a κ N f p

/-- Definitional formula for `paperFRW_R11`. -/
theorem paperFRW_R11_def : paperFRW_R11 a κ N f p =
    (a (p.1 0) * deriv (deriv a) (p.1 0) + 2 * deriv a (p.1 0) ^ 2 + 2 * κ) /
        (1 - κ * p.1 1 ^ 2) +
      2⁻¹ * paperFRW_L11 a κ N f p + 4⁻¹ * paperFRW_M11 a κ N f p := by rfl

/-- Paper's stated `R_{22}` in `apssamp.tex` Eq. (459). -/
def paperFRW_R22 : ℝ :=
  p.1 1 ^ 2 * (a (p.1 0) * deriv (deriv a) (p.1 0) + 2 * deriv a (p.1 0) ^ 2 + 2 * κ) +
    2⁻¹ * paperFRW_L22 a κ N f p + 4⁻¹ * paperFRW_M22 a κ N f p

/-- Definitional formula for `paperFRW_R22`. -/
theorem paperFRW_R22_def : paperFRW_R22 a κ N f p =
    p.1 1 ^ 2 * (a (p.1 0) * deriv (deriv a) (p.1 0) + 2 * deriv a (p.1 0) ^ 2 + 2 * κ) +
      2⁻¹ * paperFRW_L22 a κ N f p + 4⁻¹ * paperFRW_M22 a κ N f p := by rfl

/-- Paper's stated `R_{33}` in `apssamp.tex` Eq. (460). -/
def paperFRW_R33 : ℝ :=
  p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 *
      (a (p.1 0) * deriv (deriv a) (p.1 0) + 2 * deriv a (p.1 0) ^ 2 + 2 * κ) +
    2⁻¹ * paperFRW_L33 a κ N f p + 4⁻¹ * paperFRW_M33 a κ N f p

/-- Definitional formula for `paperFRW_R33`. -/
theorem paperFRW_R33_def : paperFRW_R33 a κ N f p =
    p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 *
        (a (p.1 0) * deriv (deriv a) (p.1 0) + 2 * deriv a (p.1 0) ^ 2 + 2 * κ) +
      2⁻¹ * paperFRW_L33 a κ N f p + 4⁻¹ * paperFRW_M33 a κ N f p := by rfl

/-- Paper's stated `S_{00}` in `apssamp.tex` Eq. (477), including the cubic `(∂̄_3 f)^3`. -/
def paperFRW_S00 : ℝ :=
  2⁻¹ * (((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * vertPartial (vertPartial f 1) 1 p +
      vertPartial (vertPartial f 2) 2 p / (p.1 1 ^ 2 * a (p.1 0) ^ 2) +
      vertPartial (vertPartial f 3) 3 p / (p.1 1 ^ 2 * a (p.1 0) ^ 2 * Real.sin (p.1 2) ^ 2)) -
    4⁻¹ * (((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * vertPartial f 1 p ^ 2 +
      vertPartial f 2 p ^ 2 / (p.1 1 ^ 2 * a (p.1 0) ^ 2) +
      vertPartial f 3 p ^ 3 / (p.1 1 ^ 2 * a (p.1 0) ^ 2 * Real.sin (p.1 2) ^ 2))

/-- Definitional formula for `paperFRW_S00`. -/
theorem paperFRW_S00_def : paperFRW_S00 a κ f p =
    2⁻¹ * (((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * vertPartial (vertPartial f 1) 1 p +
        vertPartial (vertPartial f 2) 2 p / (p.1 1 ^ 2 * a (p.1 0) ^ 2) +
        vertPartial (vertPartial f 3) 3 p / (p.1 1 ^ 2 * a (p.1 0) ^ 2 * Real.sin (p.1 2) ^ 2)) -
      4⁻¹ * (((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * vertPartial f 1 p ^ 2 +
        vertPartial f 2 p ^ 2 / (p.1 1 ^ 2 * a (p.1 0) ^ 2) +
        vertPartial f 3 p ^ 3 / (p.1 1 ^ 2 * a (p.1 0) ^ 2 * Real.sin (p.1 2) ^ 2)) := by rfl

/-- Paper's stated `S_{11}` in `apssamp.tex` Eq. (478). -/
def paperFRW_S11 : ℝ :=
  2⁻¹ * (a (p.1 0) ^ 2 * vertPartial (vertPartial f 0) 0 p / (1 - κ * p.1 1 ^ 2) -
      vertPartial (vertPartial f 2) 2 p / (p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2)) -
      vertPartial (vertPartial f 3) 3 p /
        (p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * (1 - κ * p.1 1 ^ 2))) -
    4⁻¹ * ((a (p.1 0) * vertPartial f 0 p) ^ 2 / (1 - κ * p.1 1 ^ 2) -
      vertPartial f 2 p ^ 2 / (p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2)) -
      vertPartial f 3 p ^ 2 / (p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * (1 - κ * p.1 1 ^ 2)))

/-- Definitional formula for `paperFRW_S11`. -/
theorem paperFRW_S11_def : paperFRW_S11 a κ f p =
    2⁻¹ * (a (p.1 0) ^ 2 * vertPartial (vertPartial f 0) 0 p / (1 - κ * p.1 1 ^ 2) -
        vertPartial (vertPartial f 2) 2 p / (p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2)) -
        vertPartial (vertPartial f 3) 3 p /
          (p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * (1 - κ * p.1 1 ^ 2))) -
      4⁻¹ * ((a (p.1 0) * vertPartial f 0 p) ^ 2 / (1 - κ * p.1 1 ^ 2) -
        vertPartial f 2 p ^ 2 / (p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2)) -
        vertPartial f 3 p ^ 2 /
          (p.1 1 ^ 2 * Real.sin (p.1 2) ^ 2 * (1 - κ * p.1 1 ^ 2))) := by rfl

/-- Paper's stated `S_{22}` in `apssamp.tex` Eq. (479). -/
def paperFRW_S22 : ℝ :=
  2⁻¹ * (p.1 1 ^ 2 * a (p.1 0) ^ 2 * vertPartial (vertPartial f 0) 0 p -
      p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2) * vertPartial (vertPartial f 1) 1 p -
      vertPartial (vertPartial f 3) 3 p / Real.sin (p.1 2) ^ 2) -
    4⁻¹ * ((p.1 1 * a (p.1 0) * vertPartial f 0 p) ^ 2 -
      (1 - κ * p.1 1 ^ 2) * (p.1 1 * vertPartial f 1 p) ^ 2 -
      vertPartial f 3 p ^ 2 / Real.sin (p.1 2) ^ 2)

/-- Definitional formula for `paperFRW_S22`. -/
theorem paperFRW_S22_def : paperFRW_S22 a κ f p =
    2⁻¹ * (p.1 1 ^ 2 * a (p.1 0) ^ 2 * vertPartial (vertPartial f 0) 0 p -
        p.1 1 ^ 2 * (1 - κ * p.1 1 ^ 2) * vertPartial (vertPartial f 1) 1 p -
        vertPartial (vertPartial f 3) 3 p / Real.sin (p.1 2) ^ 2) -
      4⁻¹ * ((p.1 1 * a (p.1 0) * vertPartial f 0 p) ^ 2 -
        (1 - κ * p.1 1 ^ 2) * (p.1 1 * vertPartial f 1 p) ^ 2 -
        vertPartial f 3 p ^ 2 / Real.sin (p.1 2) ^ 2) := by rfl

/-- Paper's stated `S_{33}` in `apssamp.tex` Eqs. (480)--(482). -/
def paperFRW_S33 : ℝ :=
  2⁻¹ * ((p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2 * vertPartial (vertPartial f 0) 0 p -
      (p.1 1 * Real.sin (p.1 2)) ^ 2 * (1 - κ * p.1 1 ^ 2) * vertPartial (vertPartial f 1) 1 p -
      Real.sin (p.1 2) ^ 2 * vertPartial (vertPartial f 2) 2 p) -
    4⁻¹ * ((p.1 1 * a (p.1 0) * Real.sin (p.1 2) * vertPartial f 0 p) ^ 2 -
      (1 - κ * p.1 1 ^ 2) * (p.1 1 * Real.sin (p.1 2) * vertPartial f 1 p) ^ 2 -
      (Real.sin (p.1 2) * vertPartial f 2 p) ^ 2)

/-- Definitional formula for `paperFRW_S33`. -/
theorem paperFRW_S33_def : paperFRW_S33 a κ f p =
    2⁻¹ * ((p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2 * vertPartial (vertPartial f 0) 0 p -
        (p.1 1 * Real.sin (p.1 2)) ^ 2 * (1 - κ * p.1 1 ^ 2) * vertPartial (vertPartial f 1) 1 p -
        Real.sin (p.1 2) ^ 2 * vertPartial (vertPartial f 2) 2 p) -
      4⁻¹ * ((p.1 1 * a (p.1 0) * Real.sin (p.1 2) * vertPartial f 0 p) ^ 2 -
        (1 - κ * p.1 1 ^ 2) * (p.1 1 * Real.sin (p.1 2) * vertPartial f 1 p) ^ 2 -
        (Real.sin (p.1 2) * vertPartial f 2 p) ^ 2) := by rfl

/-- Paper's stated off-diagonal vertical Ricci tensor `S_{bc}` (`b ≠ c`) in Eq. (483). -/
def paperFRW_S_offdiag (b c : Fin 4) : ℝ :=
  4⁻¹ * (2 * vertPartial (vertPartial f b) c p - vertPartial f c p * vertPartial f b p)

/-- Definitional formula for `paperFRW_S_offdiag`. -/
theorem paperFRW_S_offdiag_def (b c : Fin 4) : paperFRW_S_offdiag f p b c =
    4⁻¹ * (2 * vertPartial (vertPartial f b) c p -
      vertPartial f c p * vertPartial f b p) := by rfl

/-- Paper's stated FLRW base scalar curvature `K` in `apssamp.tex` Eq. (494). -/
def paperFRW_K (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  6 * (deriv (deriv a) (x 0) / a (x 0) + (deriv a (x 0) / a (x 0)) ^ 2 + κ / a (x 0) ^ 2)

/-- Definitional formula for `paperFRW_K`. -/
theorem paperFRW_K_def (x : EuclideanSpace ℝ (Fin 4)) : paperFRW_K a κ x =
    6 * (deriv (deriv a) (x 0) / a (x 0) + (deriv a (x 0) / a (x 0)) ^ 2 +
      κ / a (x 0) ^ 2) := by rfl

/-- Paper's stated linear horizontal scalar piece `𝓛` in `apssamp.tex` Eq. (495). -/
def paperFRW_L : ℝ :=
  3 * (adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p -
    ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p -
    adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p / (p.1 1 * a (p.1 0)) ^ 2 -
    adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p /
      (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2 +
    3 * (deriv a (p.1 0) / a (p.1 0)) * adaptedDeriv N f 0 p -
    ((2 - 3 * κ * p.1 1 ^ 2) / (p.1 1 * a (p.1 0) ^ 2)) * adaptedDeriv N f 1 p -
    ((Real.cos (p.1 2) / Real.sin (p.1 2)) / (p.1 1 * a (p.1 0)) ^ 2) * adaptedDeriv N f 2 p)

/-- Definitional formula for `paperFRW_L`. -/
theorem paperFRW_L_def : paperFRW_L a κ N f p =
    3 * (adaptedDeriv N (fun q ↦ adaptedDeriv N f 0 q) 0 p -
      ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N (fun q ↦ adaptedDeriv N f 1 q) 1 p -
      adaptedDeriv N (fun q ↦ adaptedDeriv N f 2 q) 2 p / (p.1 1 * a (p.1 0)) ^ 2 -
      adaptedDeriv N (fun q ↦ adaptedDeriv N f 3 q) 3 p /
        (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2 +
      3 * (deriv a (p.1 0) / a (p.1 0)) * adaptedDeriv N f 0 p -
      ((2 - 3 * κ * p.1 1 ^ 2) / (p.1 1 * a (p.1 0) ^ 2)) * adaptedDeriv N f 1 p -
      ((Real.cos (p.1 2) / Real.sin (p.1 2)) / (p.1 1 * a (p.1 0)) ^ 2) *
        adaptedDeriv N f 2 p) := by rfl

/-- Paper's stated quadratic horizontal scalar piece `M` in `apssamp.tex` Eq. (496). -/
def paperFRW_M : ℝ :=
  -3 * (adaptedDeriv N f 0 p ^ 2 -
    ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N f 1 p ^ 2 -
    adaptedDeriv N f 2 p ^ 2 / (p.1 1 * a (p.1 0)) ^ 2 -
    adaptedDeriv N f 3 p ^ 2 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2)

/-- Definitional formula for `paperFRW_M`. -/
theorem paperFRW_M_def : paperFRW_M a κ N f p =
    -3 * (adaptedDeriv N f 0 p ^ 2 -
      ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * adaptedDeriv N f 1 p ^ 2 -
      adaptedDeriv N f 2 p ^ 2 / (p.1 1 * a (p.1 0)) ^ 2 -
      adaptedDeriv N f 3 p ^ 2 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) := by rfl

/-- Paper's stated auxiliary vertical scalar `S̃` in `apssamp.tex` Eq. (497). -/
def paperFRW_STilde : ℝ :=
  -2 * (vertPartial (vertPartial f 0) 0 p -
      ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * vertPartial (vertPartial f 1) 1 p -
      vertPartial (vertPartial f 2) 2 p / (p.1 1 * a (p.1 0)) ^ 2 -
      vertPartial (vertPartial f 3) 3 p / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) -
    vertPartial f 0 p ^ 2 + ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * vertPartial f 1 p ^ 2 +
    vertPartial f 2 p ^ 2 / (p.1 1 * a (p.1 0)) ^ 2 +
    vertPartial f 3 p ^ 2 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2

/-- Definitional formula for `paperFRW_STilde`. -/
theorem paperFRW_STilde_def : paperFRW_STilde a κ f p =
    -2 * (vertPartial (vertPartial f 0) 0 p -
        ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * vertPartial (vertPartial f 1) 1 p -
        vertPartial (vertPartial f 2) 2 p / (p.1 1 * a (p.1 0)) ^ 2 -
        vertPartial (vertPartial f 3) 3 p / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2) -
      vertPartial f 0 p ^ 2 + ((1 - κ * p.1 1 ^ 2) / a (p.1 0) ^ 2) * vertPartial f 1 p ^ 2 +
      vertPartial f 2 p ^ 2 / (p.1 1 * a (p.1 0)) ^ 2 +
      vertPartial f 3 p ^ 2 / (p.1 1 * a (p.1 0) * Real.sin (p.1 2)) ^ 2 := by rfl

/-- Paper's stated horizontal scalar curvature `R = e^{-f}(K + 1/2 𝓛 + 1/4 M)` in Eq. (492). -/
def paperFRW_R : ℝ :=
  Real.exp (-f p) * (paperFRW_K a κ p.1 + 2⁻¹ * paperFRW_L a κ N f p +
    4⁻¹ * paperFRW_M a κ N f p)

/-- Definitional formula for `paperFRW_R`. -/
theorem paperFRW_R_def : paperFRW_R a κ N f p = Real.exp (-f p) *
    (paperFRW_K a κ p.1 + 2⁻¹ * paperFRW_L a κ N f p + 4⁻¹ * paperFRW_M a κ N f p) := by rfl

/-- Paper's stated vertical scalar curvature `S = (3/4) e^{-f} S̃` in Eq. (493). -/
def paperFRW_S : ℝ := (3 / 4 : ℝ) * Real.exp (-f p) * paperFRW_STilde a κ f p

/-- Definitional formula for `paperFRW_S`. -/
theorem paperFRW_S_def :
    paperFRW_S a κ f p = (3 / 4 : ℝ) * Real.exp (-f p) * paperFRW_STilde a κ f p := by rfl

/-- Paper's stated total bundle scalar curvature `ℛ` in `apssamp.tex` Eq. (488). -/
def paperFRW_bundleR : ℝ :=
  Real.exp (-f p) * (paperFRW_K a κ p.1 + 2⁻¹ * paperFRW_L a κ N f p +
    4⁻¹ * paperFRW_M a κ N f p + (3 / 4 : ℝ) * paperFRW_STilde a κ f p)

/-- Definitional formula for `paperFRW_bundleR`. -/
theorem paperFRW_bundleR_def : paperFRW_bundleR a κ N f p =
    Real.exp (-f p) * (paperFRW_K a κ p.1 + 2⁻¹ * paperFRW_L a κ N f p +
      4⁻¹ * paperFRW_M a κ N f p + (3 / 4 : ℝ) * paperFRW_STilde a κ f p) := by rfl

end PaperFLRWDefs

section PaperFLRWEquiv

/-- Equivalence of `paperFRW_K` with `baseScalarK (flrwBaseMetric a κ)`. -/
theorem paperFRW_K_eq {a : ℝ → ℝ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (x 0)) (ha : a (x 0) ≠ 0) (hk : 1 - κ * x 1 ^ 2 ≠ 0)
    (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    paperFRW_K a κ x = baseScalarK (flrwBaseMetric a κ) x := by
  rw [paperFRW_K_def, baseScalarK_flrw ha2 ha hk hr hsin]

/-- Equivalence of `paperFRW_L` with `-3 * horizLaplacianF`. -/
theorem paperFRW_L_eq {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    paperFRW_L a κ N f p = -3 * horizLaplacianF (flrwBaseMetric a κ) N f p := by
  rw [paperFRW_L_def, horizLaplacianF_flrw N f hdiff ha hk hr hsin]
  have ha2' : a (p.1 0) ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hr2 : p.1 1 ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hsin' : Real.sin (p.1 2) ≠ 0 := hsin
  field_simp [ha, ha2', hr, hr2, hsin']; ring

/-- Equivalence of `paperFRW_M` with `3 * horizGradSqF`. -/
theorem paperFRW_M_eq {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    paperFRW_M a κ N f p = 3 * horizGradSqF (flrwBaseMetric a κ) N f p := by
  rw [paperFRW_M_def, horizGradSqF_flrw N f ha hk hr hsin]; ring

/-- Equivalence of `paperFRW_STilde` with `2 * vertLaplacianF + vertGradSqF`. -/
theorem paperFRW_STilde_eq {a : ℝ → ℝ} {κ : ℝ}
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    paperFRW_STilde a κ f p =
      2 * vertLaplacianF (flrwBaseMetric a κ) f p + vertGradSqF (flrwBaseMetric a κ) f p := by
  rw [paperFRW_STilde_def, vertLaplacianF_flrw f ha hk hr hsin, vertGradSqF_flrw f ha hk hr hsin]
  ring

/-- Operator form of `paperFRW_R` in terms of `baseScalarK`, `horizLaplacianF`, and
`horizGradSqF`. -/
theorem paperFRW_R_eq {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    paperFRW_R a κ N f p =
      Real.exp (-f p) * (baseScalarK (flrwBaseMetric a κ) p.1 -
        (3 / 2 : ℝ) * horizLaplacianF (flrwBaseMetric a κ) N f p +
        (3 / 4 : ℝ) * horizGradSqF (flrwBaseMetric a κ) N f p) := by
  have hdiff := ha2.differentiableAt (by norm_num)
  rw [paperFRW_R_def, paperFRW_K_eq ha2 ha hk hr hsin, paperFRW_L_eq N f hdiff ha hk hr hsin,
    paperFRW_M_eq N f ha hk hr hsin]
  ring

/-- Operator form of `paperFRW_S` in terms of `vertLaplacianF` and `vertGradSqF`. -/
theorem paperFRW_S_eq {a : ℝ → ℝ} {κ : ℝ}
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    paperFRW_S a κ f p =
      (3 / 4 : ℝ) * Real.exp (-f p) *
        (2 * vertLaplacianF (flrwBaseMetric a κ) f p + vertGradSqF (flrwBaseMetric a κ) f p) := by
  rw [paperFRW_S_def, paperFRW_STilde_eq f ha hk hr hsin]

/-- Additive splitting `paperFRW_bundleR = paperFRW_R + paperFRW_S` (Eq. (488)). -/
theorem paperFRW_bundleR_eq (a : ℝ → ℝ) (κ : ℝ)
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    paperFRW_bundleR a κ N f p = paperFRW_R a κ N f p + paperFRW_S a κ f p := by
  rw [paperFRW_bundleR_def, paperFRW_R_def, paperFRW_S_def]; ring

/-- Operator form of `paperFRW_bundleR` in terms of `baseScalarK`, `horizLaplacianF`,
`horizGradSqF`, `vertLaplacianF`, and `vertGradSqF`. -/
theorem paperFRW_bundleR_eq_operators {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    paperFRW_bundleR a κ N f p =
      Real.exp (-f p) * (baseScalarK (flrwBaseMetric a κ) p.1 -
        (3 / 2 : ℝ) * horizLaplacianF (flrwBaseMetric a κ) N f p +
        (3 / 4 : ℝ) * horizGradSqF (flrwBaseMetric a κ) N f p +
        (3 / 2 : ℝ) * vertLaplacianF (flrwBaseMetric a κ) f p +
        (3 / 4 : ℝ) * vertGradSqF (flrwBaseMetric a κ) f p) := by
  rw [paperFRW_bundleR_eq, paperFRW_R_eq N f ha2 ha hk hr hsin, paperFRW_S_eq f ha hk hr hsin]
  ring

/-- Discrepancy between true `horizScalarR` and `paperFRW_R` (Eq. (492)). -/
theorem horizScalarR_flrw_sub_paperFRW_R {a : ℝ → ℝ} {κ : ℝ}
    (N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha2 : ContDiffAt ℝ 2 a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0)
    (hf : ContDiffAt ℝ 2 f p) (hN : ∀ c k, DifferentiableAt ℝ (fun q ↦ N q c k) p) :
    horizScalarR (flrwBaseMetric a κ) N f p - paperFRW_R a κ N f p =
      Real.exp (-f p) * (-(3 / 2 : ℝ) * horizLaplacianF (flrwBaseMetric a κ) N f p -
        (9 / 4 : ℝ) * horizGradSqF (flrwBaseMetric a κ) N f p) := by
  rw [horizScalarR_flrw N ha2 ha hk hr hsin hf hN, paperFRW_R_eq N f ha2 ha hk hr hsin]
  ring

/-- Sign discrepancy between `paperFRW_STilde` (Eq. (497)) and the 4D specialization of
`paperVertScalarSTilde` (Eq. (283)). -/
theorem paperFRW_STilde_sub_paperVertScalarSTilde {a : ℝ → ℝ} {κ : ℝ}
    (f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    paperFRW_STilde a κ f p - paperVertScalarSTilde (flrwBaseMetric a κ) f p =
      4 * vertLaplacianF (flrwBaseMetric a κ) f p := by
  rw [paperFRW_STilde_eq f ha hk hr hsin, paperVertScalarSTilde_def]
  norm_num; ring

/-- Discrepancy between true `vertScalarS` and `paperFRW_S` (Eq. (493)). -/
theorem vertScalarS_flrw_sub_paperFRW_S {a : ℝ → ℝ} {κ : ℝ}
    {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0) (hr : p.1 1 ≠ 0)
    (hsin : Real.sin (p.1 2) ≠ 0) (hf : ContDiffAt ℝ 2 (fun w ↦ f (p.1, w)) p.2) :
    vertScalarS (flrwBaseMetric a κ) f p - paperFRW_S a κ f p =
      Real.exp (-f p) * (-(9 / 2 : ℝ) * vertLaplacianF (flrwBaseMetric a κ) f p -
        (9 / 4 : ℝ) * vertGradSqF (flrwBaseMetric a κ) f p) := by
  rw [vertScalarS_flrw ha hk hr hsin hf, paperFRW_S_eq f ha hk hr hsin]; ring

/-- Evaluation of `paperFRW_S00` on `f(x, y) = g(x, y⁰)` yields `0` (matching line 544's
`S_{00} = 0`, in contrast to the true `-(3/2) ∂̄_{00} f` in `vertRicci_flrw_timeOnly_00`). -/
theorem paperFRW_S00_timeOnly_eq_zero (a : ℝ → ℝ) (κ : ℝ)
    (g : EuclideanSpace ℝ (Fin 4) × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    paperFRW_S00 a κ (fun q ↦ g (q.1, q.2 0)) p = 0 := by
  rcases vertPartial_timeOnly_spatial_eq_zero g p with ⟨h1, h2, h3, h11, h22, h33⟩
  rw [paperFRW_S00_def, h1, h2, h3, h11, h22, h33]
  ring

end PaperFLRWEquiv

end PaperFLRWExpressions

end Papers.arxiv_2308_13308
