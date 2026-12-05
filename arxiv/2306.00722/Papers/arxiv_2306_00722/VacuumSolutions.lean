module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sjors Heefer, Christian Pfeifer, Antonio
   Reggio, Andrea Fuster, "A Cosmological Unicorn Solution to Finsler Gravity", arXiv:2306.00722
   (v1), https://arxiv.org/abs/2306.00722v1, DOI: https://doi.org/10.1103/PhysRevD.108.064051.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00722.FundamentalTensor
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Vacuum Unicorn Solutions, Curvature Flatness, and Propositions 5 and 6

Nonlinear curvature tensor, Finsler Ricci scalar and Ricci tensor, geodesic spray identities,
exact evaluation of the weakly Landsberg vacuum field equation, and complete characterization of
Ricci-flat and Pfeifer--Wohlfarth vacuum solutions within the modified unicorn spacetime family
from Heefer, Pfeifer, Reggio, and Fuster, *A Cosmological Unicorn Solution to Finsler Gravity*
(`arXiv:2306.00722v1`), Sec. 4.3--4.4, proved under standard Lean axioms.

## Main declarations

- **Logarithmic scale derivative and nonlinear curvature**: `logDerivScale`,
  `deriv_log_abs_comp_eq`, `deriv_deriv_log_abs_eq`, `unicornReducedConn`,
  `nonlinearConnCoeff_modifiedUnicornMetric_eq_logDerivScale_mul`,
  `unicornReducedConn_bracket_eq_zero`, `nonlinearCurvature_modifiedUnicornMetric`,
  `nonlinearCurvature_vacuumUnicornMetric`.
- **Spray identities and Finsler Ricci curvature**: `unicornSprayFactor`,
  `coordDerivY_unicornSprayFactor_zero`, `coordDerivY_geodesicSpray_zero_zero`,
  `coordDerivY_two_geodesicSpray_zero_zero`, `coordDerivY_zero_succ_geodesicSpray_zero`,
  `coordDerivY_zero_succ_unicornSprayFactor`, `coordDerivY_two_unicornSprayFactor_zero`,
  `sum_spatial_mul_coordDerivY_geodesicSpray_zero`,
  `sum_spatial_mul_coordDerivY_unicornSprayFactor`, `sum_coordDerivY_geodesicSpray_diag`,
  `sum_coordDerivY_geodesicSpray_mul_swap`, `two_mul_sum_geodesicSpray_mul_coordDerivY_div`,
  `sum_coordDerivX_geodesicSpray_diag`, `sum_vel_mul_coordDerivX_div_geodesicSpray`,
  `finslerRicciScalar_modifiedUnicornMetric`, `coordDerivY_two_finslerRicciScalar_zero`,
  `finslerRicciTensor_modifiedUnicornMetric_{zero_zero,zero_succ,succ_zero,succ_succ}`.
- **Weakly Landsberg vacuum and Propositions 5 and 6**:
  `weaklyLandsbergVacuumLHS_modifiedUnicornMetric_signedRoot`,
  `weaklyLandsbergVacuumLHS_modifiedUnicornMetric`,
  `weaklyLandsbergVacuumLHS_eq40_typo_counterexample`, `unicornSmoothDomain_nonempty`,
  `modifiedUnicornMetric_inj_of_nondegenerate`,
  `contDiff_two_ne_zero_log_second_deriv_eq_zero_iff`,
  `contDiff_two_pos_log_second_deriv_eq_zero_iff`,
  `contDiffOn_Ioo_pos_log_second_deriv_eq_zero_iff`, `isRicciFlatAt_vacuumUnicornMetric`,
  `isWeaklyLandsbergVacuumAt_vacuumUnicornMetric`, `isRicciFlat_modifiedUnicornMetric_iff`,
  `isRicciFlat_modifiedUnicornMetric_on_smoothDomain_iff`,
  `isWeaklyLandsbergVacuum_modifiedUnicornMetric_iff`,
  `isWeaklyLandsbergVacuum_modifiedUnicornMetric_on_smoothDomain_iff`.

## Source correspondence

- `Revision4__journal_proofs_corrections_.tex` (`arXiv:2306.00722v1`): Sec. 2.1 Eq. (7) &
  Sec. 4.4 (`nonlinearCurvature_*`); Sec. 4.3 Prop. 5 (,
  Eqs. (31)--(39): `unicornSprayFactor`, `finslerRicciScalar_modifiedUnicornMetric`,
  `finslerRicciTensor_modifiedUnicornMetric_*`, `isRicciFlat_modifiedUnicornMetric_iff`);
  Sec. 4.3 Prop. 6 (, Eq. (40):
  `weaklyLandsbergVacuumLHS_modifiedUnicornMetric`,
  `isWeaklyLandsbergVacuum_modifiedUnicornMetric_iff`).

## Formalization Notes

- **Sec. 4.3, Eq. (40) (line 526 of `arXiv:2306.00722v1`)**: Eq. (40) prints
  `-5 y^0 \sqrt{|\phi|}` in the degree-3 bracket, whereas direct contraction yields
  `-5 (y^0)^2 \sqrt{|\phi|}` (`weaklyLandsbergVacuumLHS_modifiedUnicornMetric`, witness
  `weaklyLandsbergVacuumLHS_eq40_typo_counterexample`); Proposition 6 holds without change.
-/

public section

open Filter Set Matrix
open scoped Topology ContDiff

namespace Papers.arxiv_2306_00722

/-! ### 1. Logarithmic Scale Derivative and Nonlinear Curvature -/

section NonlinearCurvature

private lemma coordDerivX_of_hasFDerivAt
    {ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {g : EuclideanSpace ℝ (Fin 4) → ℝ} {L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ}
    {μ : Fin 4} {x y : EuclideanSpace ℝ (Fin 4)}
    (hg : HasFDerivAt g L x) (heq : ∀ᶠ z in 𝓝 x, ψ z y = g z) :
    coordDerivX ψ μ x y = L (EuclideanSpace.single μ 1) := by
  rw [coordDerivX_def, (Filter.EventuallyEq.hasFDerivAt_iff heq |>.mpr hg).fderiv]

private lemma coordDerivY_of_hasFDerivAt
    {ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {g : EuclideanSpace ℝ (Fin 4) → ℝ} {L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ}
    {μ : Fin 4} {x y : EuclideanSpace ℝ (Fin 4)}
    (hg : HasFDerivAt g L y) (heq : ∀ᶠ w in 𝓝 y, ψ x w = g w) :
    coordDerivY ψ μ x y = L (EuclideanSpace.single μ 1) := by
  rw [coordDerivY_def, (Filter.EventuallyEq.hasFDerivAt_iff heq |>.mpr hg).fderiv]

private lemma coordDerivY_eventually_const_mul
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {x y : EuclideanSpace ℝ (Fin 4)} (c : ℝ) (μ : Fin 4)
    (heq : ∀ᶠ w in 𝓝 y, ψ₁ x w = c * ψ₂ x w) :
    coordDerivY ψ₁ μ x y = c * coordDerivY ψ₂ μ x y := by
  have heq' : (fun w ↦ ψ₁ x w) =ᶠ[𝓝 y] c • fun w ↦ ψ₂ x w := heq
  rw [coordDerivY_def, heq'.fderiv_eq, coordDerivY_def, fderiv_const_smul_field]; simp

private lemma sign_sq_of_ne_zero {r : ℝ} (hr : r ≠ 0) : Real.sign r ^ 2 = 1 := by
  rcases lt_trichotomy r 0 with h | rfl | h <;>
    [simp [Real.sign_of_neg h]; exact absurd rfl hr; simp [Real.sign_of_pos h]]

private lemma sign_mul_abs_eq (r : ℝ) : Real.sign r * |r| = r := by
  rcases lt_trichotomy r 0 with h | rfl | h <;>
    [(rw [Real.sign_of_neg h, abs_of_neg h]; ring); simp;
      (rw [Real.sign_of_pos h, abs_of_pos h]; ring)]

private lemma sign_mul_self_eq_abs (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with h | rfl | h <;>
    [(rw [Real.sign_of_neg h, abs_of_neg h]; ring); simp;
      (rw [Real.sign_of_pos h, abs_of_pos h]; ring)]

private lemma sign_mul_eq (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · simp [Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb),
      Real.sign_of_neg ha, Real.sign_of_neg hb]
  · simp
  · simp [Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb),
      Real.sign_of_neg ha, Real.sign_of_pos hb]
  · simp
  · simp
  · simp
  · simp [Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb),
      Real.sign_of_pos ha, Real.sign_of_neg hb]
  · simp
  · simp [Real.sign_of_pos (mul_pos ha hb), Real.sign_of_pos ha, Real.sign_of_pos hb]

private lemma eventually_sign_comp_eq {g : EuclideanSpace ℝ (Fin 4) → ℝ} (hg : Continuous g)
    {y : EuclideanSpace ℝ (Fin 4)} (hy : g y ≠ 0) :
    ∀ᶠ w in 𝓝 y, Real.sign (g w) = Real.sign (g y) := by
  rcases lt_trichotomy (g y) 0 with hneg | hzero | hpos
  · filter_upwards [(isOpen_gt' (0 : ℝ)).preimage hg |>.mem_nhds hneg] with w hw
    rw [Real.sign_of_neg hw, Real.sign_of_neg hneg]
  · exact absurd hzero hy
  · filter_upwards [(isOpen_lt' (0 : ℝ)).preimage hg |>.mem_nhds hpos] with w hw
    rw [Real.sign_of_pos hw, Real.sign_of_pos hpos]

private lemma eventually_sign_coord0_eq {y : EuclideanSpace ℝ (Fin 4)} (hy0 : y 0 ≠ 0) :
    ∀ᶠ w in 𝓝 y, Real.sign (w 0) = Real.sign (y 0) :=
  eventually_sign_comp_eq (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous hy0

private lemma eventually_sign_quad_eq {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) :
    ∀ᶠ w in 𝓝 y, Real.sign (ϕ (spatialVec w)) = Real.sign (ϕ (spatialVec y)) :=
  eventually_sign_comp_eq ((continuous_quadraticForm_fin3 ϕ).comp continuous_spatialVec) hϕy

private lemma single_zero_zero : (EuclideanSpace.single 0 (1 : ℝ) :
    EuclideanSpace ℝ (Fin 4)) 0 = 1 := by simp
private lemma single_zero_succ (j : Fin 3) : (EuclideanSpace.single 0 (1 : ℝ) :
    EuclideanSpace ℝ (Fin 4)) j.succ = 0 := by simp
private lemma single_succ_zero (i : Fin 3) : (EuclideanSpace.single i.succ (1 : ℝ) :
    EuclideanSpace ℝ (Fin 4)) 0 = 0 := by simp
private lemma single_succ_succ (i j : Fin 3) : (EuclideanSpace.single i.succ (1 : ℝ) :
    EuclideanSpace ℝ (Fin 4)) j.succ = if j = i then 1 else 0 := by simp [Fin.succ_inj]
private lemma single_coord_zero (μ : Fin 4) : (EuclideanSpace.single μ (1 : ℝ) :
    EuclideanSpace ℝ (Fin 4)) 0 = if μ = 0 then 1 else 0 :=
  Fin.cases (by simp) (fun _ ↦ by simp [Fin.succ_ne_zero]) μ

/-- Logarithmic derivative `f'(t) / f(t)` of a conformal time scale factor `f : ℝ → ℝ`. -/
noncomputable def logDerivScale (f : ℝ → ℝ) (t : ℝ) : ℝ := deriv f t / f t

theorem logDerivScale_def (f : ℝ → ℝ) : logDerivScale f = fun t ↦ deriv f t / f t := by rfl

@[simp, grind =] theorem logDerivScale_apply (f : ℝ → ℝ) (t : ℝ) :
    logDerivScale f t = deriv f t / f t := by rfl

/-- First derivative of `s ↦ log |f s|` at a point where `f` is differentiable and nonzero. -/
theorem deriv_log_abs_comp_eq {f : ℝ → ℝ} {t : ℝ}
    (hf_diff : DifferentiableAt ℝ f t) (hf : f t ≠ 0) :
    deriv (fun s ↦ Real.log |f s|) t = deriv f t / f t := by
  rw [show (fun s ↦ Real.log |f s|) = fun s ↦ Real.log (f s) from funext fun s ↦ Real.log_abs _,
    (hf_diff.hasDerivAt.log hf).deriv]

/-- Second derivative identity `(∂_t² log |f|)(t) = ∂_t(f' / f)(t)` for `C²` nonvanishing `f`. -/
theorem deriv_deriv_log_abs_eq {f : ℝ → ℝ} {t : ℝ}
    (hf_cd : ContDiffAt ℝ 2 f t) (hf : f t ≠ 0) :
    deriv (fun u ↦ deriv (fun s ↦ Real.log |f s|) u) t =
      deriv (fun u ↦ deriv f u / f u) t :=
  Filter.EventuallyEq.deriv_eq <|
    Filter.Eventually.mono
      ((hf_cd.eventually_differentiableAt (by norm_num)).and
        ((hf_cd.differentiableAt (by norm_num)).continuousAt.eventually_ne hf))
      fun _ ⟨hd, hne⟩ ↦ deriv_log_abs_comp_eq hd hne

private lemma coordDerivX_scaleFactor_mul {f : ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {x y : EuclideanSpace ℝ (Fin 4)} (A : ℝ) (μ : Fin 4)
    (hf_cd : ContDiffAt ℝ 2 f (x 0)) (hf : f (x 0) ≠ 0)
    (hψ : ∀ {z : EuclideanSpace ℝ (Fin 4)}, DifferentiableAt ℝ f (z 0) → f (z 0) ≠ 0 →
      ψ z y = A * (deriv f (z 0) / f (z 0))) :
    coordDerivX ψ μ x y =
      A * deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0) *
        (if μ = 0 then 1 else 0) := by
  have hf_diff : DifferentiableAt ℝ f (x 0) := hf_cd.differentiableAt (by norm_num)
  have hproj0 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.continuousAt
  have hd0 : HasDerivAt (fun u ↦ deriv f u / f u)
      (deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0)) (x 0) := by
    rw [deriv_deriv_log_abs_eq hf_cd hf]
    exact (hf_cd.differentiableAt_deriv_two.div hf_diff hf).hasDerivAt
  have hd := (hd0.comp_hasFDerivAt x
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := x))).const_smul A
  rw [coordDerivX_of_hasFDerivAt hd (by
    filter_upwards [hproj0.tendsto.eventually (hf_cd.eventually_differentiableAt (by norm_num)),
      hproj0.tendsto.eventually (hf_diff.continuousAt.eventually_ne hf)] with z hz_d hz_ne
    exact hψ hz_d hz_ne)]
  simp only [FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, single_coord_zero, smul_eq_mul]
  ring

/-- Velocity-only reduced Cartan connection coefficients `N̄^μ_ν(y)` satisfying
`N^μ_ν(x, y) = (f'(x^0) / f(x^0)) N̄^μ_ν(y)` on `unicornSmoothDomain ϕ`. -/
noncomputable def unicornReducedConn (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) : ℝ :=
  Fin.cases (Fin.cases (y 0) (fun j ↦ -unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y j) ν)
    (fun i ↦ Fin.cases (y i.succ) (fun j ↦
      (y 0 + Real.sign (y 0) * unicornSignedRoot ϕ y) * (if i = j then 1 else 0) +
        Real.sign (y 0) * y i.succ * unicornSpatialGrad ϕ y j) ν) μ

theorem unicornReducedConn_def (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) :
    unicornReducedConn ϕ y μ ν =
      Fin.cases (Fin.cases (y 0) (fun j ↦ -unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y j) ν)
        (fun i ↦ Fin.cases (y i.succ) (fun j ↦
          (y 0 + Real.sign (y 0) * unicornSignedRoot ϕ y) * (if i = j then 1 else 0) +
            Real.sign (y 0) * y i.succ * unicornSpatialGrad ϕ y j) ν) μ := by rfl

@[simp, grind =] theorem unicornReducedConn_zero_zero (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) :
    unicornReducedConn ϕ y 0 0 = y 0 := by simp [unicornReducedConn_def]

@[simp, grind =] theorem unicornReducedConn_zero_succ (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (j : Fin 3) :
    unicornReducedConn ϕ y 0 j.succ = -unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y j := by
  simp [unicornReducedConn_def]

@[simp, grind =] theorem unicornReducedConn_succ_zero (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    unicornReducedConn ϕ y i.succ 0 = y i.succ := by simp [unicornReducedConn_def]

@[simp, grind =] theorem unicornReducedConn_succ_succ (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (i j : Fin 3) :
    unicornReducedConn ϕ y i.succ j.succ =
      (y 0 + Real.sign (y 0) * unicornSignedRoot ϕ y) * (if i = j then 1 else 0) +
        Real.sign (y 0) * y i.succ * unicornSpatialGrad ϕ y j := by
  simp [unicornReducedConn_def]

private lemma unicornReducedConn_col_zero (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4) : unicornReducedConn ϕ y ρ 0 = y ρ :=
  Fin.cases (by simp) (fun _ ↦ by simp) ρ

/-- Factorization `N^μ_ν(x, y) = (f'(x^0) / f(x^0)) N̄^μ_ν(y)` of the Cartan nonlinear connection
coefficients on `unicornSmoothDomain ϕ`. -/
theorem nonlinearConnCoeff_modifiedUnicornMetric_eq_logDerivScale_mul {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) (μ ν : Fin 4) :
    nonlinearConnCoeff (modifiedUnicornMetric f ϕ) x y μ ν =
      logDerivScale f (x 0) * unicornReducedConn ϕ y μ ν := by
  rw [logDerivScale_apply]
  refine Fin.cases ?_ (fun i ↦ ?_) μ <;> refine Fin.cases ?_ (fun j ↦ ?_) ν
  · simp [nonlinearConnCoeff_modifiedUnicornMetric_zero_zero hf_diff hf hϕ hy]
  · simp [nonlinearConnCoeff_modifiedUnicornMetric_zero_succ hf_diff hf hϕ hy j]; ring
  · simp [nonlinearConnCoeff_modifiedUnicornMetric_succ_zero hf_diff hf hϕ hy i]
  · simp [nonlinearConnCoeff_modifiedUnicornMetric_succ_succ hf_diff hf hϕ hy i j]

private lemma sum_sign_spatialQuadMatrix_mul_spatial {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) (j : Fin 3) :
    ∑ l : Fin 3, Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ j l * y l.succ =
      unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y j := by
  have h1 : ∑ l : Fin 3, spatialQuadMatrix ϕ j l * y l.succ =
      Real.sqrt |ϕ (spatialVec y)| * unicornSpatialGrad ϕ y j := by
    rw [unicornSpatialGrad_def,
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr (abs_pos.mpr hϕy)).ne']
  calc ∑ l : Fin 3, Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ j l * y l.succ
    _ = Real.sign (ϕ (spatialVec y)) * ∑ l : Fin 3, spatialQuadMatrix ϕ j l * y l.succ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y j := by
      rw [h1, ← sign_mul_unicornSignedRoot ϕ y]
      linear_combination unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y j * sign_sq_of_ne_zero hϕy

private lemma coordDerivY_unicornReducedConn_col_zero (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) (ρ α : Fin 4) :
    coordDerivY (fun _ w ↦ unicornReducedConn ϕ w ρ 0) α x y = if ρ = α then 1 else 0 := by
  rw [coordDerivY_of_hasFDerivAt ((EuclideanSpace.proj (𝕜 := ℝ) ρ).hasFDerivAt (x := y))
    (Filter.Eventually.of_forall fun w ↦ unicornReducedConn_col_zero ϕ w ρ)]
  change (EuclideanSpace.single α (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) ρ = if ρ = α then 1 else 0
  simp

private lemma coordDerivY_unicornReducedConn_zero_succ {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) (b : Fin 3) (α : Fin 4) :
    coordDerivY (fun _ w ↦ unicornReducedConn ϕ w 0 b.succ) α x y =
      Fin.cases 0 (fun k ↦ -Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ b k) α := by
  have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 4) | ϕ (spatialVec w) ≠ 0} :=
    isOpen_compl_singleton.preimage ((continuous_quadraticForm_fin3 ϕ).comp continuous_spatialVec)
  have hd : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 4) ↦
        ∑ k : Fin 3, (-Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ b k) * w k.succ)
      (∑ k : Fin 3, (-Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ b k) •
        EuclideanSpace.proj (𝕜 := ℝ) k.succ) y :=
    HasFDerivAt.fun_sum fun k _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) k.succ).hasFDerivAt
      (x := y)).const_smul (-Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ b k)
  rw [coordDerivY_of_hasFDerivAt hd (by
    filter_upwards [hopen.mem_nhds hϕy, eventually_sign_quad_eq hϕy] with w hw hsign
    rw [unicornReducedConn_zero_succ, neg_mul, ← sum_sign_spatialQuadMatrix_mul_spatial hw b,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hsign]; ring)]
  refine Fin.cases ?_ (fun k ↦ ?_) α <;> simp [Fin.succ_inj]

private lemma coordDerivY_unicornReducedConn_succ_succ {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ unicornSmoothDomain ϕ) (i b : Fin 3) (α : Fin 4) :
    coordDerivY (fun _ w ↦ unicornReducedConn ϕ w i.succ b.succ) α x y =
      Fin.cases (if i = b then 1 else 0) (fun k ↦
        Real.sign (y 0) * unicornSpatialGrad ϕ y k * (if i = b then 1 else 0) +
          Real.sign (y 0) * (if i = k then 1 else 0) * unicornSpatialGrad ϕ y b +
          Real.sign (y 0) * y i.succ * (unicornSignedRoot ϕ y)⁻¹ *
            (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ b k -
              unicornSpatialGrad ϕ y b * unicornSpatialGrad ϕ y k)) α := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨hy0, hϕy, _⟩; set σ := Real.sign (y 0)
  have hd_left := (((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := y)).add
    ((hasFDerivAt_unicornSignedRoot hϕy).const_smul σ)).const_smul (if i = b then (1 : ℝ) else 0)
  have hd_right := (((EuclideanSpace.proj (𝕜 := ℝ) i.succ).hasFDerivAt (x := y)).const_smul σ).mul
    (hasFDerivAt_unicornSpatialGrad hϕy b)
  rw [coordDerivY_of_hasFDerivAt (hd_left.add hd_right) (by
    filter_upwards [eventually_sign_coord0_eq hy0] with w hw
    simp only [unicornReducedConn_succ_succ, hw, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
      PiLp.proj_apply, smul_eq_mul]; ring)]
  refine Fin.cases ?_ (fun k ↦ ?_) α
  · split_ifs <;> simp [Fin.succ_ne_zero]
  · rw [Fin.cases_succ]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
      PiLp.proj_apply, smul_eq_mul, single_succ_zero, single_succ_succ, mul_zero, zero_add,
      mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hib : i = b <;> by_cases hik : i = k <;> simp [hib, hik]
    · subst hib hik; simp; ring
    · subst hib; simp [hik]; ring
    · subst hik; simp [hib]; ring
    · ring

private lemma euler_unicornReducedConn {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ unicornSmoothDomain ϕ) (ρ ν : Fin 4) :
    ∑ α : Fin 4, y α * coordDerivY (fun _ w ↦ unicornReducedConn ϕ w ρ ν) α x y =
      unicornReducedConn ϕ y ρ ν := by
  have hϕy := (mem_unicornSmoothDomain_iff.mp hy).2.1
  have hC1 := sum_unicornSpatialGrad_mul_spatial hϕy
  refine Fin.cases ?_ (fun b ↦ ?_) ν
  · simp_rw [coordDerivY_unicornReducedConn_col_zero, unicornReducedConn_col_zero]
    simp [Finset.sum_ite_eq]
  · refine Fin.cases ?_ (fun i ↦ ?_) ρ
    · simp_rw [coordDerivY_unicornReducedConn_zero_succ hϕy b]
      rw [Fin.sum_univ_succ, unicornReducedConn_zero_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
      have h5 := sum_sign_spatialQuadMatrix_mul_spatial hϕy b
      simp only [Fin.sum_univ_three] at h5 ⊢; linear_combination -h5
    · simp_rw [coordDerivY_unicornReducedConn_succ_succ hy i b]
      rw [Fin.sum_univ_succ, unicornReducedConn_succ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ]
      have h5 := sum_sign_spatialQuadMatrix_mul_spatial hϕy b
      have hyi : ∑ k : Fin 3, y k.succ * (if i = k then (1 : ℝ) else 0) = y i.succ := by
        simp [Finset.sum_ite_eq]
      simp only [Fin.sum_univ_three] at hC1 h5 hyi ⊢; field_simp [unicornSignedRoot_ne_zero hϕy]
      linear_combination
        (if i = b then (1 : ℝ) else 0) * Real.sign (y 0) * unicornSignedRoot ϕ y * hC1 +
        Real.sign (y 0) * unicornSpatialGrad ϕ y b * unicornSignedRoot ϕ y * hyi +
        Real.sign (y 0) * y i.succ * h5 -
        Real.sign (y 0) * y i.succ * unicornSpatialGrad ϕ y b * hC1

private lemma reducedConn_spatial_op_zero_symm {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ unicornSmoothDomain ϕ) (a b : Fin 3) :
    (∑ α : Fin 4, unicornReducedConn ϕ y α a.succ *
        coordDerivY (fun _ w ↦ unicornReducedConn ϕ w 0 b.succ) α x y) =
      ∑ α : Fin 4, unicornReducedConn ϕ y α b.succ *
        coordDerivY (fun _ w ↦ unicornReducedConn ϕ w 0 a.succ) α x y := by
  have hϕy := (mem_unicornSmoothDomain_iff.mp hy).2.1
  have eval_side : ∀ p q : Fin 3,
      ∑ α : Fin 4, unicornReducedConn ϕ y α p.succ *
          coordDerivY (fun _ w ↦ unicornReducedConn ϕ w 0 q.succ) α x y =
        -(y 0 + Real.sign (y 0) * unicornSignedRoot ϕ y) *
          Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ q p -
          Real.sign (y 0) * unicornSignedRoot ϕ y *
            unicornSpatialGrad ϕ y p * unicornSpatialGrad ϕ y q := fun p q ↦ by
    simp_rw [coordDerivY_unicornReducedConn_zero_succ hϕy q]; rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add, unicornReducedConn_succ_succ]
    have h5 := sum_sign_spatialQuadMatrix_mul_spatial hϕy q
    have hkr : ∑ k : Fin 3, (if k = p then (1 : ℝ) else 0) * spatialQuadMatrix ϕ q k =
        spatialQuadMatrix ϕ q p := by simp
    simp only [Fin.sum_univ_three] at h5 hkr ⊢
    linear_combination -(y 0 + Real.sign (y 0) * unicornSignedRoot ϕ y) *
      Real.sign (ϕ (spatialVec y)) * hkr - Real.sign (y 0) * unicornSpatialGrad ϕ y p * h5
  rw [eval_side a b, eval_side b a, Matrix.IsSymm.apply (isSymm_spatialQuadMatrix ϕ) a b]; ring

private lemma reducedConn_spatial_op_succ_symm {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ unicornSmoothDomain ϕ) (i a b : Fin 3) :
    (∑ α : Fin 4, unicornReducedConn ϕ y α a.succ *
        coordDerivY (fun _ w ↦ unicornReducedConn ϕ w i.succ b.succ) α x y) =
      ∑ α : Fin 4, unicornReducedConn ϕ y α b.succ *
        coordDerivY (fun _ w ↦ unicornReducedConn ϕ w i.succ a.succ) α x y := by
  have hσ2 : Real.sign (y 0) ^ 2 = 1 := sign_sq_of_ne_zero (mem_unicornSmoothDomain_iff.mp hy).1
  have eval_side : ∀ p q : Fin 3,
      ∑ α : Fin 4, unicornReducedConn ϕ y α p.succ *
          coordDerivY (fun _ w ↦ unicornReducedConn ϕ w i.succ q.succ) α x y =
        (y 0 + Real.sign (y 0) * unicornSignedRoot ϕ y) * Real.sign (y 0) *
          (unicornSpatialGrad ϕ y p * (if i = q then 1 else 0) +
            (if i = p then 1 else 0) * unicornSpatialGrad ϕ y q +
            y i.succ * (unicornSignedRoot ϕ y)⁻¹ *
              (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ q p -
                unicornSpatialGrad ϕ y q * unicornSpatialGrad ϕ y p)) +
          y i.succ * unicornSpatialGrad ϕ y p * unicornSpatialGrad ϕ y q := fun p q ↦ by
    have heul := euler_unicornReducedConn (x := x) hy i.succ q.succ
    rw [Fin.sum_univ_succ, unicornReducedConn_succ_succ] at heul
    simp_rw [coordDerivY_unicornReducedConn_succ_succ hy i q] at heul ⊢
    rw [Fin.sum_univ_succ, unicornReducedConn_zero_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, unicornReducedConn_succ_succ] at heul ⊢
    let d_k : Fin 3 → ℝ := fun k ↦
      Real.sign (y 0) * unicornSpatialGrad ϕ y k * (if i = q then 1 else 0) +
        Real.sign (y 0) * (if i = k then 1 else 0) * unicornSpatialGrad ϕ y q +
        Real.sign (y 0) * y i.succ * (unicornSignedRoot ϕ y)⁻¹ *
          (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ q k -
            unicornSpatialGrad ϕ y q * unicornSpatialGrad ϕ y k)
    change y 0 * (if i = q then 1 else 0) + ∑ k : Fin 3, y k.succ * d_k k = _ at heul
    have hdel : ∑ k : Fin 3, (if k = p then (1 : ℝ) else 0) * d_k k = d_k p := by simp
    change -unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y p * (if i = q then 1 else 0) +
      ∑ k : Fin 3, ((y 0 + Real.sign (y 0) * unicornSignedRoot ϕ y) * (if k = p then 1 else 0) +
        Real.sign (y 0) * y k.succ * unicornSpatialGrad ϕ y p) * d_k k = _
    simp only [Fin.sum_univ_three] at heul hdel ⊢; dsimp only [d_k] at heul hdel ⊢
    linear_combination (y 0 + Real.sign (y 0) * unicornSignedRoot ϕ y) * hdel +
      Real.sign (y 0) * unicornSpatialGrad ϕ y p * heul +
      (unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y p * (if i = q then 1 else 0) +
        y i.succ * unicornSpatialGrad ϕ y p * unicornSpatialGrad ϕ y q) * hσ2
  rw [eval_side a b, eval_side b a, Matrix.IsSymm.apply (isSymm_spatialQuadMatrix ϕ) a b]; ring

/-- Exact vanishing of the quadratic nonlinear connection commutator
`∑ α, (N̄^α_μ ∂̄_α N̄^ρ_ν - N̄^α_ν ∂̄_α N̄^ρ_μ) = 0` for all `ρ, μ, ν : Fin 4` on
`unicornSmoothDomain ϕ`. -/
theorem unicornReducedConn_bracket_eq_zero {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ unicornSmoothDomain ϕ) (ρ μ ν : Fin 4) :
    ∑ α : Fin 4,
      (unicornReducedConn ϕ y α μ *
          coordDerivY (fun _ w ↦ unicornReducedConn ϕ w ρ ν) α x y -
        unicornReducedConn ϕ y α ν *
          coordDerivY (fun _ w ↦ unicornReducedConn ϕ w ρ μ) α x y) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  refine Fin.cases ?_ (fun a ↦ ?_) μ
  · simp_rw [unicornReducedConn_col_zero (y := y), coordDerivY_unicornReducedConn_col_zero]
    rw [euler_unicornReducedConn hy ρ ν]; simp [mul_ite]
  · refine Fin.cases ?_ (fun b ↦ ?_) ν
    · simp_rw [unicornReducedConn_col_zero (y := y), coordDerivY_unicornReducedConn_col_zero]
      rw [euler_unicornReducedConn hy ρ a.succ]; simp [mul_ite]
    · exact Fin.cases (reducedConn_spatial_op_zero_symm hy a b)
        (fun i ↦ reducedConn_spatial_op_succ_symm hy i a b) ρ

/-- Closed-form evaluation of all `64` components of the nonlinear curvature tensor `R^ρ_{μν}`
for `modifiedUnicornMetric f ϕ` on `unicornSmoothDomain ϕ`. -/
theorem nonlinearCurvature_modifiedUnicornMetric {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_cd : ContDiffAt ℝ 2 f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) (ρ μ ν : Fin 4) :
    nonlinearCurvature (modifiedUnicornMetric f ϕ) x y ρ μ ν =
      deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0) *
        ((if μ = 0 then 1 else 0) * unicornReducedConn ϕ y ρ ν -
          (if ν = 0 then 1 else 0) * unicornReducedConn ϕ y ρ μ) := by
  have hf_diff : DifferentiableAt ℝ f (x 0) := hf_cd.differentiableAt (by norm_num)
  have hdx : ∀ τ σ : Fin 4,
      coordDerivX (fun z w ↦ nonlinearConnCoeff (modifiedUnicornMetric f ϕ) z w ρ σ) τ x y =
        unicornReducedConn ϕ y ρ σ *
          deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0) *
          (if τ = 0 then 1 else 0) := fun τ σ ↦
    coordDerivX_scaleFactor_mul (unicornReducedConn ϕ y ρ σ) τ hf_cd hf fun hz_diff hz_ne ↦ by
      rw [nonlinearConnCoeff_modifiedUnicornMetric_eq_logDerivScale_mul hz_diff hz_ne hϕ hy,
        logDerivScale_apply, mul_comm]
  have hdy : ∀ α σ : Fin 4,
      coordDerivY (fun z w ↦ nonlinearConnCoeff (modifiedUnicornMetric f ϕ) z w ρ σ) α x y =
        logDerivScale f (x 0) *
          coordDerivY (fun _ w ↦ unicornReducedConn ϕ w ρ σ) α x y := fun α σ ↦
    coordDerivY_eventually_const_mul (logDerivScale f (x 0)) α <| by
      filter_upwards [(isOpen_unicornSmoothDomain ϕ).mem_nhds hy] with w hw
      exact nonlinearConnCoeff_modifiedUnicornMetric_eq_logDerivScale_mul hf_diff hf hϕ hw ρ σ
  rw [nonlinearCurvature_def, horizDeriv_def, horizDeriv_def, hdx μ ν, hdx ν μ]
  simp_rw [nonlinearConnCoeff_modifiedUnicornMetric_eq_logDerivScale_mul hf_diff hf hϕ hy, hdy]
  have hbr := unicornReducedConn_bracket_eq_zero (x := x) hy ρ μ ν
  simp only [Fin.sum_univ_four] at hbr ⊢; linear_combination -logDerivScale f (x 0) ^ 2 * hbr

private lemma contDiff_two_exp_scale (c₁ c₂ : ℝ) :
    ContDiff ℝ 2 (fun t ↦ c₁ * Real.exp (c₂ * t)) :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private lemma deriv_deriv_log_abs_exp_scale {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₂ t : ℝ) :
    deriv (fun u ↦ deriv (fun s ↦ Real.log |c₁ * Real.exp (c₂ * s)|) u) t = 0 := by
  have hlog : (fun s : ℝ ↦ Real.log |c₁ * Real.exp (c₂ * s)|) =
      fun s ↦ Real.log |c₁| + c₂ * s := funext fun s ↦ by
    rw [abs_mul, abs_of_pos (Real.exp_pos _),
      Real.log_mul (abs_ne_zero.mpr hc₁) (Real.exp_ne_zero _), Real.log_exp]
  have hd1 : (fun u : ℝ ↦ deriv (fun s ↦ Real.log |c₁ * Real.exp (c₂ * s)|) u) =
      fun _ ↦ c₂ := funext fun u ↦ by
    rw [hlog]; exact (((hasDerivAt_const u (Real.log |c₁|)).add
      ((hasDerivAt_id u).const_mul c₂)).deriv).trans (by ring)
  rw [hd1, deriv_const]

/-- Exact nonlinear curvature flatness `R^ρ_{μν} = 0` of `vacuumUnicornMetric c₁ c₂ ϕ` on
`unicornSmoothDomain ϕ` whenever `c₁ ≠ 0` and `ϕ` is nondegenerate. -/
theorem nonlinearCurvature_vacuumUnicornMetric {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₂ : ℝ)
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} (hϕ : ϕ.Nondegenerate)
    (x : EuclideanSpace ℝ (Fin 4)) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ unicornSmoothDomain ϕ) (ρ μ ν : Fin 4) :
    nonlinearCurvature (vacuumUnicornMetric c₁ c₂ ϕ) x y ρ μ ν = 0 := by
  rw [show vacuumUnicornMetric c₁ c₂ ϕ = modifiedUnicornMetric (fun t ↦ c₁ * Real.exp (c₂ * t)) ϕ
      from funext₂ (vacuumUnicornMetric_def c₁ c₂ ϕ),
    nonlinearCurvature_modifiedUnicornMetric (contDiff_two_exp_scale c₁ c₂).contDiffAt
      (mul_ne_zero hc₁ (Real.exp_ne_zero _)) hϕ hy,
    deriv_deriv_log_abs_exp_scale hc₁ c₂ (x 0), zero_mul]

end NonlinearCurvature

/-! ### 2. Geodesic Spray Identities and Finsler Ricci Curvature -/

section SprayAndRicci

/-- Spatial geodesic spray factor
`P(x, y) = 2 (|y^0| + sgn(ϕ(ŷ)) √|ϕ(ŷ)|) sgn(y^0) (f'(x^0) / f(x^0))` satisfying
`G^{i+1}(x, y) = P(x, y) y^{i+1}`. -/
noncomputable def unicornSprayFactor (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  2 * unicornDenom ϕ y * Real.sign (y 0) * (deriv f (x 0) / f (x 0))

theorem unicornSprayFactor_def (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) :
    unicornSprayFactor f ϕ x y =
      2 * unicornDenom ϕ y * Real.sign (y 0) * (deriv f (x 0) / f (x 0)) := by rfl

/-- Spatial geodesic spray components expressed in terms of `unicornSprayFactor`. -/
theorem geodesicSpray_modifiedUnicornMetric_succ_eq_sprayFactor {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) (i : Fin 3) :
    geodesicSpray (modifiedUnicornMetric f ϕ) x y i.succ =
      unicornSprayFactor f ϕ x y * y i.succ := by
  rw [geodesicSpray_modifiedUnicornMetric_succ hf_diff hf hϕ hy i, unicornSprayFactor_def]

private lemma coordDerivY_geodesicSpray_eq {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0)
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) (ρ μ : Fin 4) :
    coordDerivY (fun z w ↦ geodesicSpray (modifiedUnicornMetric f ϕ) z w ρ) μ x y =
      2 * (deriv f (x 0) / f (x 0)) * unicornReducedConn ϕ y ρ μ := by
  have h := nonlinearConnCoeff_eq_half_coordDerivY_geodesicSpray (modifiedUnicornMetric f ϕ) x y
    (differentiableAt_sprayCoeff_modifiedUnicornMetric hf_diff hf hϕ hy) ρ μ
  rw [nonlinearConnCoeff_modifiedUnicornMetric_eq_logDerivScale_mul hf_diff hf hϕ hy,
    logDerivScale_apply] at h; linarith

private lemma hasFDerivAt_unicornSprayFactor (f : ℝ → ℝ) {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    (x : EuclideanSpace ℝ (Fin 4)) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ unicornSmoothDomain ϕ) :
    HasFDerivAt (unicornSprayFactor f ϕ x)
      ((2 * (deriv f (x 0) / f (x 0))) • (EuclideanSpace.proj (𝕜 := ℝ) 0 +
        Real.sign (y 0) •
          ∑ j : Fin 3, unicornSpatialGrad ϕ y j • EuclideanSpace.proj (𝕜 := ℝ) j.succ)) y := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨hy0, hϕy, _⟩
  have hd := (((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := y)).add
    ((hasFDerivAt_unicornSignedRoot hϕy).const_smul (Real.sign (y 0)))).const_smul
    (2 * (deriv f (x 0) / f (x 0)))
  refine Filter.EventuallyEq.hasFDerivAt_iff ?_ |>.mpr hd
  filter_upwards [eventually_sign_coord0_eq hy0] with w hw
  have hw0 : |w 0| * Real.sign (w 0) = w 0 := mul_comm (|w 0|) _ ▸ sign_mul_abs_eq (w 0)
  simp only [unicornSprayFactor_def, unicornDenom_eq_abs_add_unicornSignedRoot, ← hw,
    Pi.smul_apply, Pi.add_apply, PiLp.proj_apply, smul_eq_mul]
  linear_combination 2 * (deriv f (x 0) / f (x 0)) * hw0

private lemma coordDerivY_unicornSprayFactor_succ (f : ℝ → ℝ) {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    (x : EuclideanSpace ℝ (Fin 4)) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ unicornSmoothDomain ϕ) (i : Fin 3) :
    coordDerivY (unicornSprayFactor f ϕ) i.succ x y =
      2 * Real.sign (y 0) * unicornSpatialGrad ϕ y i * (deriv f (x 0) / f (x 0)) := by
  rw [coordDerivY_def, (hasFDerivAt_unicornSprayFactor f x hy).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, add_apply, FunLike.coe_sum, Finset.sum_apply,
    PiLp.proj_apply, single_succ_zero, single_succ_succ, smul_eq_mul, zero_add, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring

/-- Time velocity derivative `∂̄_0 P = 2 f'(x^0) / f(x^0)` of `unicornSprayFactor`. -/
theorem coordDerivY_unicornSprayFactor_zero (f : ℝ → ℝ) {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    (x : EuclideanSpace ℝ (Fin 4)) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ unicornSmoothDomain ϕ) :
    coordDerivY (unicornSprayFactor f ϕ) 0 x y = 2 * (deriv f (x 0) / f (x 0)) := by
  rw [coordDerivY_def, (hasFDerivAt_unicornSprayFactor f x hy).fderiv]; simp [Fin.succ_ne_zero]

/-- Time velocity derivative `∂̄_0 G^0 = 2 y^0 f'(x^0) / f(x^0)` of the geodesic spray. -/
theorem coordDerivY_geodesicSpray_zero_zero {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0)
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) :
    coordDerivY (fun z w ↦ geodesicSpray (modifiedUnicornMetric f ϕ) z w 0) 0 x y =
      2 * y 0 * (deriv f (x 0) / f (x 0)) := by
  rw [coordDerivY_geodesicSpray_eq hf_diff hf hϕ hy, unicornReducedConn_zero_zero]; ring

/-- Second time velocity derivative `∂̄_0² G^0 = 2 f'(x^0) / f(x^0)` of the geodesic spray. -/
theorem coordDerivY_two_geodesicSpray_zero_zero {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0)
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) :
    coordDerivY
        (fun z w ↦ coordDerivY (fun z' w' ↦ geodesicSpray (modifiedUnicornMetric f ϕ) z' w' 0)
          0 z w) 0 x y =
      2 * (deriv f (x 0) / f (x 0)) := by
  have hd := ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := y)).const_smul
    (2 * (deriv f (x 0) / f (x 0)))
  rw [coordDerivY_of_hasFDerivAt hd (by
    filter_upwards [(isOpen_unicornSmoothDomain ϕ).mem_nhds hy] with w hw
    simp only [coordDerivY_geodesicSpray_zero_zero hf_diff hf hϕ hw, Pi.smul_apply,
      PiLp.proj_apply, smul_eq_mul]; ring)]; simp

private lemma coordDerivY_geodesicSpray_zero_succ {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0)
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) (i : Fin 3) :
    coordDerivY (fun z w ↦ geodesicSpray (modifiedUnicornMetric f ϕ) z w 0) i.succ x y =
      -2 * unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y i * (deriv f (x 0) / f (x 0)) := by
  rw [coordDerivY_geodesicSpray_eq hf_diff hf hϕ hy, unicornReducedConn_zero_succ]; ring

/-- Mixed time-spatial velocity derivative `∂̄_0 ∂̄_{i+1} G^0 = 0` of the geodesic spray. -/
theorem coordDerivY_zero_succ_geodesicSpray_zero {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0)
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) (i : Fin 3) :
    coordDerivY
        (fun z w ↦ coordDerivY (fun z' w' ↦ geodesicSpray (modifiedUnicornMetric f ϕ) z' w' 0)
          i.succ z w) 0 x y = 0 := by
  have hϕy := (mem_unicornSmoothDomain_iff.mp hy).2.1
  have hd : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 4) ↦ -2 * (deriv f (x 0) / f (x 0)) *
        ∑ l : Fin 3, Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ i l * w l.succ)
      ((-2 * (deriv f (x 0) / f (x 0))) •
        ∑ l : Fin 3, (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ i l) •
          EuclideanSpace.proj (𝕜 := ℝ) l.succ) y :=
    (HasFDerivAt.fun_sum fun l _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) l.succ).hasFDerivAt (x := y)).const_smul
        (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ i l)).const_smul
      (-2 * (deriv f (x 0) / f (x 0)))
  rw [coordDerivY_of_hasFDerivAt hd (by
    filter_upwards [(isOpen_unicornSmoothDomain ϕ).mem_nhds hy, eventually_sign_quad_eq hϕy]
      with w hw hsign
    have h5 := sum_sign_spatialQuadMatrix_mul_spatial (mem_unicornSmoothDomain_iff.mp hw).2.1 i
    rw [coordDerivY_geodesicSpray_zero_succ hf_diff hf hϕ hw i]
    have h5' : ∑ l : Fin 3, Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ i l * w l.succ =
        unicornSignedRoot ϕ w * unicornSpatialGrad ϕ w i := by
      rw [← h5]; exact Finset.sum_congr rfl fun l _ ↦ by rw [hsign]
    linear_combination -2 * (deriv f (x 0) / f (x 0)) * h5'.symm)]; simp

/-- Mixed time-spatial velocity derivative `∂̄_0 ∂̄_{i+1} P = 0` of `unicornSprayFactor`. -/
theorem coordDerivY_zero_succ_unicornSprayFactor (f : ℝ → ℝ) {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    (x : EuclideanSpace ℝ (Fin 4)) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ unicornSmoothDomain ϕ) (i : Fin 3) :
    coordDerivY (fun z w ↦ coordDerivY (unicornSprayFactor f ϕ) i.succ z w) 0 x y = 0 := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨hy0, hϕy, _⟩
  have hd := (hasFDerivAt_unicornSpatialGrad hϕy i).const_smul
    (2 * Real.sign (y 0) * (deriv f (x 0) / f (x 0)))
  rw [coordDerivY_of_hasFDerivAt hd (by
    filter_upwards [(isOpen_unicornSmoothDomain ϕ).mem_nhds hy, eventually_sign_coord0_eq hy0]
      with w hw hsign0
    simp only [coordDerivY_unicornSprayFactor_succ f x hw i, hsign0, Pi.smul_apply, smul_eq_mul]
    ring)]; simp

/-- Second time velocity derivative `∂̄_0² P = 0` of `unicornSprayFactor`. -/
theorem coordDerivY_two_unicornSprayFactor_zero (f : ℝ → ℝ) {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    (x : EuclideanSpace ℝ (Fin 4)) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ unicornSmoothDomain ϕ) :
    coordDerivY (fun z w ↦ coordDerivY (unicornSprayFactor f ϕ) 0 z w) 0 x y = 0 := by
  have heq : (fun w ↦ coordDerivY (unicornSprayFactor f ϕ) 0 x w) =ᶠ[𝓝 y]
      fun _ ↦ 2 * (deriv f (x 0) / f (x 0)) :=
    Filter.Eventually.mono ((isOpen_unicornSmoothDomain ϕ).mem_nhds hy) fun w hw ↦
      coordDerivY_unicornSprayFactor_zero f x hw
  rw [coordDerivY_def, heq.fderiv_eq]; simp

/-- Spatial Euler contraction `∑ i, y^{i+1} ∂̄_{i+1} G^0 = -2 |ϕ(ŷ)| f'(x^0) / f(x^0)`. -/
theorem sum_spatial_mul_coordDerivY_geodesicSpray_zero {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) :
    ∑ i : Fin 3,
        y i.succ * coordDerivY (fun z w ↦ geodesicSpray (modifiedUnicornMetric f ϕ) z w 0)
          i.succ x y =
      -2 * |ϕ (spatialVec y)| * (deriv f (x 0) / f (x 0)) := by
  have hC1 := sum_unicornSpatialGrad_mul_spatial (mem_unicornSmoothDomain_iff.mp hy).2.1
  simp_rw [coordDerivY_geodesicSpray_zero_succ hf_diff hf hϕ hy]
  rw [← unicornSignedRoot_sq ϕ y]; simp only [Fin.sum_univ_three] at hC1 ⊢
  linear_combination -2 * unicornSignedRoot ϕ y * (deriv f (x 0) / f (x 0)) * hC1

/-- Spatial Euler contraction
`∑ i, y^{i+1} ∂̄_{i+1} P = 2 sgn(ϕ(ŷ) y^0) √|ϕ(ŷ)| f'(x^0) / f(x^0)`. -/
theorem sum_spatial_mul_coordDerivY_unicornSprayFactor (f : ℝ → ℝ)
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} (x : EuclideanSpace ℝ (Fin 4))
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ unicornSmoothDomain ϕ) :
    ∑ i : Fin 3, y i.succ * coordDerivY (unicornSprayFactor f ϕ) i.succ x y =
      2 * Real.sign (ϕ (spatialVec y) * y 0) * Real.sqrt |ϕ (spatialVec y)| *
        (deriv f (x 0) / f (x 0)) := by
  have hC1 := sum_unicornSpatialGrad_mul_spatial (mem_unicornSmoothDomain_iff.mp hy).2.1
  simp_rw [coordDerivY_unicornSprayFactor_succ f x hy]
  rw [sign_mul_eq, show 2 * (Real.sign (ϕ (spatialVec y)) * Real.sign (y 0)) *
      Real.sqrt |ϕ (spatialVec y)| = 2 * Real.sign (y 0) * unicornSignedRoot ϕ y by
    rw [unicornSignedRoot_def]; ring]
  simp only [Fin.sum_univ_three] at hC1 ⊢
  linear_combination 2 * Real.sign (y 0) * (deriv f (x 0) / f (x 0)) * hC1

/-- Velocity divergence `∑ μ, ∂̄_μ G^μ = 4 P` of the geodesic spray in spacetime dimension `4`. -/
theorem sum_coordDerivY_geodesicSpray_diag {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0)
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) :
    ∑ μ : Fin 4, coordDerivY (fun z w ↦ geodesicSpray (modifiedUnicornMetric f ϕ) z w μ) μ x y =
      4 * unicornSprayFactor f ϕ x y := by
  have hC1 := sum_unicornSpatialGrad_mul_spatial (mem_unicornSmoothDomain_iff.mp hy).2.1
  simp_rw [coordDerivY_geodesicSpray_eq hf_diff hf hϕ hy]
  rw [Fin.sum_univ_succ, unicornSprayFactor_def, unicornDenom_eq_abs_add_unicornSignedRoot]
  have hy0 : |y 0| * Real.sign (y 0) = y 0 := mul_comm (|y 0|) _ ▸ sign_mul_abs_eq (y 0)
  simp only [unicornReducedConn_zero_zero, unicornReducedConn_succ_succ, ite_true,
    Fin.sum_univ_three] at hC1 ⊢
  linear_combination 2 * (deriv f (x 0) / f (x 0)) * Real.sign (y 0) * hC1 -
    8 * (deriv f (x 0) / f (x 0)) * hy0

/-- First quadratic spray trace identity `∑ μ, ∑ ρ, (∂̄_μ G^ρ) (∂̄_ρ G^μ) = 4 P²`. -/
theorem sum_coordDerivY_geodesicSpray_mul_swap {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0)
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) :
    ∑ μ : Fin 4, ∑ ρ : Fin 4,
        coordDerivY (fun z w ↦ geodesicSpray (modifiedUnicornMetric f ϕ) z w ρ) μ x y *
          coordDerivY (fun z w ↦ geodesicSpray (modifiedUnicornMetric f ϕ) z w μ) ρ x y =
      4 * unicornSprayFactor f ϕ x y ^ 2 := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨hy0, hϕy, _⟩
  have hσ2 : Real.sign (y 0) ^ 2 = 1 := sign_sq_of_ne_zero hy0
  have hC1 := sum_unicornSpatialGrad_mul_spatial hϕy
  simp_rw [coordDerivY_geodesicSpray_eq hf_diff hf hϕ hy]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; conv_lhs => enter [2, 2, i]; rw [Fin.sum_univ_succ]
  simp only [unicornReducedConn_zero_zero, unicornReducedConn_zero_succ,
    unicornReducedConn_succ_zero, unicornReducedConn_succ_succ]
  rw [unicornSprayFactor_def, unicornDenom_eq_abs_add_unicornSignedRoot]
  have hy0_eq : |y 0| * Real.sign (y 0) = y 0 := mul_comm (|y 0|) _ ▸ sign_mul_abs_eq (y 0)
  let c := 2 * (deriv f (x 0) / f (x 0))
  have hsp : ∑ i : Fin 3, ∑ j : Fin 3,
        (c * ((y 0 + Real.sign (y 0) * unicornSignedRoot ϕ y) * (if j = i then 1 else 0) +
          Real.sign (y 0) * y j.succ * unicornSpatialGrad ϕ y i)) *
        (c * ((y 0 + Real.sign (y 0) * unicornSignedRoot ϕ y) * (if i = j then 1 else 0) +
          Real.sign (y 0) * y i.succ * unicornSpatialGrad ϕ y j)) =
      c ^ 2 * (3 * (y 0 + Real.sign (y 0) * unicornSignedRoot ϕ y) ^ 2 +
        2 * (y 0 + Real.sign (y 0) * unicornSignedRoot ϕ y) * Real.sign (y 0) *
          unicornSignedRoot ϕ y + unicornSignedRoot ϕ y ^ 2) := by
    simp only [Fin.sum_univ_three] at hC1 ⊢
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp only [ite_true, h01, h01.symm, h02, h02.symm, h12, h12.symm, ite_false]; dsimp only [c]
    linear_combination
      c ^ 2 * (2 * (y 0 + Real.sign (y 0) * unicornSignedRoot ϕ y) * Real.sign (y 0) +
        Real.sign (y 0) ^ 2 * (unicornSpatialGrad ϕ y 0 * y (Fin.succ 0) +
          unicornSpatialGrad ϕ y 1 * y (Fin.succ 1) +
          unicornSpatialGrad ϕ y 2 * y (Fin.succ 2) + unicornSignedRoot ϕ y)) * hC1 +
      c ^ 2 * unicornSignedRoot ϕ y ^ 2 * hσ2
  rw [Finset.sum_add_distrib, hsp]; simp only [Fin.sum_univ_three] at hC1 ⊢; dsimp only [c]
  linear_combination -8 * (deriv f (x 0) / f (x 0)) ^ 2 * unicornSignedRoot ϕ y * hC1 +
    4 * (deriv f (x 0) / f (x 0)) ^ 2 * unicornSignedRoot ϕ y ^ 2 * hσ2 -
    16 * (deriv f (x 0) / f (x 0)) ^ 2 * (y 0 + Real.sign (y 0) * unicornSignedRoot ϕ y +
      (|y 0| + unicornSignedRoot ϕ y) * Real.sign (y 0)) * hy0_eq

/-- Second quadratic spray trace identity `2 ∑ ρ, G^ρ ∂̄_ρ (∑ μ, ∂̄_μ G^μ) = 4 P²`. -/
theorem two_mul_sum_geodesicSpray_mul_coordDerivY_div {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) :
    2 * ∑ ρ : Fin 4, geodesicSpray (modifiedUnicornMetric f ϕ) x y ρ *
        coordDerivY
          (fun z w ↦ ∑ μ : Fin 4,
            coordDerivY (fun z' w' ↦ geodesicSpray (modifiedUnicornMetric f ϕ) z' w' μ) μ z w)
          ρ x y =
      4 * unicornSprayFactor f ϕ x y ^ 2 := by
  have hσ2 : Real.sign (y 0) ^ 2 = 1 := sign_sq_of_ne_zero (mem_unicornSmoothDomain_iff.mp hy).1
  have hddiv : ∀ ρ : Fin 4,
      coordDerivY
          (fun z w ↦ ∑ μ : Fin 4,
            coordDerivY (fun z' w' ↦ geodesicSpray (modifiedUnicornMetric f ϕ) z' w' μ) μ z w)
          ρ x y = 4 * coordDerivY (unicornSprayFactor f ϕ) ρ x y := fun ρ ↦
    coordDerivY_eventually_const_mul 4 ρ <| by
      filter_upwards [(isOpen_unicornSmoothDomain ϕ).mem_nhds hy] with w hw
      exact sum_coordDerivY_geodesicSpray_diag hf_diff hf hϕ hw
  simp_rw [hddiv]; rw [Fin.sum_univ_succ,
    geodesicSpray_modifiedUnicornMetric_zero hf_diff hf hϕ hy,
    coordDerivY_unicornSprayFactor_zero f x hy]
  simp_rw [geodesicSpray_modifiedUnicornMetric_succ_eq_sprayFactor hf_diff hf hϕ hy]
  have hsp : ∑ i : Fin 3, unicornSprayFactor f ϕ x y * y i.succ *
        (4 * coordDerivY (unicornSprayFactor f ϕ) i.succ x y) =
      4 * unicornSprayFactor f ϕ x y *
        ∑ i : Fin 3, y i.succ * coordDerivY (unicornSprayFactor f ϕ) i.succ x y := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsp, sum_spatial_mul_coordDerivY_unicornSprayFactor f x hy, sign_mul_eq,
    show 2 * (Real.sign (ϕ (spatialVec y)) * Real.sign (y 0)) * Real.sqrt |ϕ (spatialVec y)| =
      2 * Real.sign (y 0) * unicornSignedRoot ϕ y by rw [unicornSignedRoot_def]; ring,
    ← unicornSignedRoot_sq ϕ y, unicornSprayFactor_def, unicornDenom_eq_abs_add_unicornSignedRoot]
  have hy0_sq : |y 0| ^ 2 = y 0 ^ 2 := sq_abs (y 0)
  linear_combination
    16 * (deriv f (x 0) / f (x 0)) ^ 2 * (unicornSignedRoot ϕ y ^ 2 - y 0 ^ 2) * hσ2 -
      16 * (deriv f (x 0) / f (x 0)) ^ 2 * Real.sign (y 0) ^ 2 * hy0_sq

/-- Base-space divergence `∑ μ, ∂_μ G^μ = (∂_0² log |f|) ((y^0)² - |ϕ(ŷ)|)` of the geodesic
spray. -/
theorem sum_coordDerivX_geodesicSpray_diag {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_cd : ContDiffAt ℝ 2 f (x 0)) (hf : f (x 0) ≠ 0)
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) :
    ∑ μ : Fin 4, coordDerivX (fun z w ↦ geodesicSpray (modifiedUnicornMetric f ϕ) z w μ) μ x y =
      deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0) *
        (y 0 ^ 2 - |ϕ (spatialVec y)|) := by
  rw [Fin.sum_univ_succ]
  have h0 := coordDerivX_scaleFactor_mul (y 0 ^ 2 - |ϕ (spatialVec y)|) 0 hf_cd hf
    (ψ := fun z w ↦ geodesicSpray (modifiedUnicornMetric f ϕ) z w 0)
    fun hz_diff hz_ne ↦ geodesicSpray_modifiedUnicornMetric_zero hz_diff hz_ne hϕ hy
  have hsucc : ∀ i : Fin 3,
      coordDerivX (fun z w ↦ geodesicSpray (modifiedUnicornMetric f ϕ) z w i.succ) i.succ x y =
        0 := fun i ↦ by
    rw [coordDerivX_scaleFactor_mul (2 * unicornDenom ϕ y * Real.sign (y 0) * y i.succ) i.succ
      hf_cd hf fun hz_diff hz_ne ↦ by
        rw [geodesicSpray_modifiedUnicornMetric_succ hz_diff hz_ne hϕ hy i]; ring]
    simp [Fin.succ_ne_zero]
  simp only [h0, hsucc, ite_true, Finset.sum_const_zero, add_zero]; ring

/-- Directional base-space derivative `∑ ν, y^ν ∂_ν (∑ μ, ∂̄_μ G^μ) = 4 y^0 (∂_0² log |f|) P̄`. -/
theorem sum_vel_mul_coordDerivX_div_geodesicSpray {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_cd : ContDiffAt ℝ 2 f (x 0)) (hf : f (x 0) ≠ 0)
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) :
    ∑ ν : Fin 4, y ν *
        coordDerivX
          (fun z w ↦ ∑ μ : Fin 4,
            coordDerivY (fun z' w' ↦ geodesicSpray (modifiedUnicornMetric f ϕ) z' w' μ) μ z w)
          ν x y =
      4 * y 0 * deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0) *
        (2 * unicornDenom ϕ y * Real.sign (y 0)) := by
  have hdx : ∀ ν : Fin 4,
      coordDerivX
          (fun z w ↦ ∑ μ : Fin 4,
            coordDerivY (fun z' w' ↦ geodesicSpray (modifiedUnicornMetric f ϕ) z' w' μ) μ z w)
          ν x y =
        (4 * (2 * unicornDenom ϕ y * Real.sign (y 0))) *
          deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0) *
          (if ν = 0 then 1 else 0) := fun ν ↦
    coordDerivX_scaleFactor_mul (4 * (2 * unicornDenom ϕ y * Real.sign (y 0))) ν hf_cd hf
      fun hz_diff hz_ne ↦ by
        rw [sum_coordDerivY_geodesicSpray_diag hz_diff hz_ne hϕ hy, unicornSprayFactor_def]; ring
  simp_rw [hdx]; rw [Fin.sum_univ_succ]
  simp only [ite_true, Fin.succ_ne_zero, ite_false, mul_zero, Finset.sum_const_zero, add_zero]
  ring

/-- Finsler Ricci scalar
`Ric(x, y) = -(∂_0² log |f|) (3 (y^0)² + 4 |y^0| sgn(ϕ(ŷ)) √|ϕ(ŷ)| + |ϕ(ŷ)|)`. -/
theorem finslerRicciScalar_modifiedUnicornMetric {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_cd : ContDiffAt ℝ 2 f (x 0)) (hf : f (x 0) ≠ 0)
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) :
    finslerRicciScalar (modifiedUnicornMetric f ϕ) x y =
      -deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0) *
        (3 * y 0 ^ 2 + 4 * |y 0| * unicornSignedRoot ϕ y + |ϕ (spatialVec y)|) := by
  have hC1 := sum_unicornSpatialGrad_mul_spatial (mem_unicornSmoothDomain_iff.mp hy).2.1
  set L := deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0)
  rw [finslerRicciScalar_def]; simp_rw [nonlinearCurvature_modifiedUnicornMetric hf_cd hf hϕ hy]
  change ∑ ρ : Fin 4, ∑ ν : Fin 4,
      L * ((if ρ = 0 then 1 else 0) * unicornReducedConn ϕ y ρ ν -
        (if ν = 0 then 1 else 0) * unicornReducedConn ϕ y ρ ρ) * y ν = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; conv_lhs => enter [2, 2, i]; rw [Fin.sum_univ_succ]
  simp only [ite_true, Fin.succ_ne_zero, ite_false, unicornReducedConn_zero_zero,
    unicornReducedConn_zero_succ, unicornReducedConn_succ_zero, unicornReducedConn_succ_succ,
    one_mul, zero_mul, mul_one, mul_zero, sub_self, sub_zero, zero_sub, Finset.sum_const_zero,
    add_zero]
  rw [← unicornSignedRoot_sq ϕ y]; simp only [Fin.sum_univ_three] at hC1 ⊢
  linear_combination -L * (unicornSignedRoot ϕ y + Real.sign (y 0) * y 0) * hC1 -
    4 * L * unicornSignedRoot ϕ y * (sign_mul_self_eq_abs (y 0))

private lemma hasFDerivAt_finslerRicciScalar {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_cd : ContDiffAt ℝ 2 f (x 0)) (hf : f (x 0) ≠ 0)
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) :
    HasFDerivAt (finslerRicciScalar (modifiedUnicornMetric f ϕ) x)
      ((-deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0)) •
        ((6 * y 0 + 4 * Real.sign (y 0) * unicornSignedRoot ϕ y) •
            EuclideanSpace.proj (𝕜 := ℝ) 0 +
          ∑ j : Fin 3,
            ((4 * |y 0| + 2 * unicornSignedRoot ϕ y) * unicornSpatialGrad ϕ y j) •
              EuclideanSpace.proj (𝕜 := ℝ) j.succ)) y := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨hy0, hϕy, _⟩
  set L := deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0)
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := y)
  have hds := hasFDerivAt_unicornSignedRoot hϕy
  have hd := ((((hp0.mul hp0).const_smul (3 : ℝ)).add
    ((hp0.const_smul (4 * Real.sign (y 0))).mul hds)).add (hds.mul hds)).const_smul (-L)
  have heq : finslerRicciScalar (modifiedUnicornMetric f ϕ) x =ᶠ[𝓝 y]
      fun w ↦ -L * (3 * (w 0 * w 0) + (4 * Real.sign (y 0)) * w 0 * unicornSignedRoot ϕ w +
        unicornSignedRoot ϕ w * unicornSignedRoot ϕ w) := by
    filter_upwards [(isOpen_unicornSmoothDomain ϕ).mem_nhds hy, eventually_sign_coord0_eq hy0]
      with w hw hsign0
    rw [finslerRicciScalar_modifiedUnicornMetric hf_cd hf hϕ hw, ← unicornSignedRoot_sq ϕ w,
      ← sign_mul_self_eq_abs (w 0), hsign0]; ring
  convert heq.hasFDerivAt_iff.mpr hd using 1; ext v
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul,
    Fin.sum_univ_three]
  rw [← sign_mul_self_eq_abs (y 0)]; ring

private lemma coordDerivY_finslerRicciScalar_zero {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_cd : ContDiffAt ℝ 2 f (x 0)) (hf : f (x 0) ≠ 0)
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) :
    coordDerivY (finslerRicciScalar (modifiedUnicornMetric f ϕ)) 0 x y =
      -deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0) *
        (6 * y 0 + 4 * Real.sign (y 0) * unicornSignedRoot ϕ y) := by
  rw [coordDerivY_def, (hasFDerivAt_finslerRicciScalar hf_cd hf hϕ hy).fderiv]
  simp [Fin.succ_ne_zero]

private lemma coordDerivY_finslerRicciScalar_succ {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_cd : ContDiffAt ℝ 2 f (x 0)) (hf : f (x 0) ≠ 0)
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) (j : Fin 3) :
    coordDerivY (finslerRicciScalar (modifiedUnicornMetric f ϕ)) j.succ x y =
      -deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0) *
        ((4 * |y 0| + 2 * unicornSignedRoot ϕ y) * unicornSpatialGrad ϕ y j) := by
  rw [coordDerivY_def, (hasFDerivAt_finslerRicciScalar hf_cd hf hϕ hy).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, add_apply, FunLike.coe_sum, Finset.sum_apply,
    PiLp.proj_apply, single_succ_zero, single_succ_succ, smul_eq_mul, mul_zero, zero_add,
    mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma coordDerivY_ricci_zero_apply {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_cd : ContDiffAt ℝ 2 f (x 0)) (hf : f (x 0) ≠ 0)
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) (μ : Fin 4) :
    coordDerivY
        (fun z w ↦ coordDerivY (finslerRicciScalar (modifiedUnicornMetric f ϕ)) 0 z w) μ x y =
      Fin.cases (-6 * deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0))
        (fun i ↦ -4 * deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0) *
          Real.sign (y 0) * unicornSpatialGrad ϕ y i) μ := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨hy0, hϕy, _⟩
  set L := deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0)
  have hd := ((((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := y)).const_smul (6 : ℝ)).add
    ((hasFDerivAt_unicornSignedRoot hϕy).const_smul (4 * Real.sign (y 0)))).const_smul (-L)
  rw [coordDerivY_of_hasFDerivAt hd (by
    filter_upwards [(isOpen_unicornSmoothDomain ϕ).mem_nhds hy, eventually_sign_coord0_eq hy0]
      with w hw hsign0
    simp only [coordDerivY_finslerRicciScalar_zero hf_cd hf hϕ hw, hsign0, Pi.smul_apply,
      Pi.add_apply, PiLp.proj_apply, smul_eq_mul]; ring)]
  refine Fin.cases ?_ (fun i ↦ ?_) μ <;>
    simp only [Fin.cases_zero, Fin.cases_succ, FunLike.coe_smul, Pi.smul_apply, add_apply,
      FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply, single_zero_zero, single_zero_succ,
      single_succ_zero, single_succ_succ, smul_eq_mul, mul_one, mul_zero, zero_add, mul_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] <;> ring

private lemma coordDerivY_ricci_succ_apply {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_cd : ContDiffAt ℝ 2 f (x 0)) (hf : f (x 0) ≠ 0)
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) (j : Fin 3) (μ : Fin 4) :
    coordDerivY
        (fun z w ↦ coordDerivY (finslerRicciScalar (modifiedUnicornMetric f ϕ)) j.succ z w)
        μ x y =
      Fin.cases
        (-4 * deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0) *
          Real.sign (y 0) * unicornSpatialGrad ϕ y j)
        (fun i ↦ -2 * deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0) *
          (((2 * |y 0| + unicornSignedRoot ϕ y) / unicornSignedRoot ϕ y) *
              Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ i j -
            (2 * |y 0| / unicornSignedRoot ϕ y) *
              unicornSpatialGrad ϕ y i * unicornSpatialGrad ϕ y j)) μ := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨hy0, hϕy, _⟩
  set L := deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0)
  have hd_left := ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := y)).mul
    (hasFDerivAt_unicornSpatialGrad hϕy j)
  have hd_right : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 4) ↦
        ∑ l : Fin 3, Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ j l * w l.succ)
      (∑ l : Fin 3, (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ j l) •
        EuclideanSpace.proj (𝕜 := ℝ) l.succ) y :=
    HasFDerivAt.fun_sum fun l _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) l.succ).hasFDerivAt
      (x := y)).const_smul (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ j l)
  have hd := (hd_left.const_smul (-4 * L * Real.sign (y 0))).sub (hd_right.const_smul (2 * L))
  rw [coordDerivY_of_hasFDerivAt hd (by
    filter_upwards [(isOpen_unicornSmoothDomain ϕ).mem_nhds hy, eventually_sign_coord0_eq hy0,
      eventually_sign_quad_eq hϕy] with w hw hsign0 hsignϕ
    have h5 : ∑ l : Fin 3, Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ j l * w l.succ =
        unicornSignedRoot ϕ w * unicornSpatialGrad ϕ w j := by
      rw [← sum_sign_spatialQuadMatrix_mul_spatial (mem_unicornSmoothDomain_iff.mp hw).2.1 j]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [hsignϕ]
    rw [coordDerivY_finslerRicciScalar_succ hf_cd hf hϕ hw j, ← sign_mul_self_eq_abs (w 0),
      hsign0]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, PiLp.proj_apply, smul_eq_mul, h5]; ring)]
  refine Fin.cases ?_ (fun i ↦ ?_) μ
  · simp only [Fin.cases_zero, sub_apply, FunLike.coe_smul, Pi.smul_apply, add_apply,
      FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply, single_zero_zero, single_zero_succ,
      smul_eq_mul, mul_one, mul_zero, Finset.sum_const_zero, sub_zero]; ring
  · simp only [Fin.cases_succ, sub_apply, FunLike.coe_smul, Pi.smul_apply, add_apply,
      FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply, single_succ_zero, single_succ_succ,
      smul_eq_mul, mul_zero, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Matrix.IsSymm.apply (isSymm_spatialQuadMatrix ϕ) i j]
    field_simp [unicornSignedRoot_ne_zero hϕy]
    linear_combination -4 * L * (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ i j -
      unicornSpatialGrad ϕ y j * unicornSpatialGrad ϕ y i) * (sign_mul_self_eq_abs (y 0))

/-- Second time velocity derivative `∂̄_0² Ric(x, y) = -6 (∂_0² log |f|)(x^0)`. -/
theorem coordDerivY_two_finslerRicciScalar_zero {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_cd : ContDiffAt ℝ 2 f (x 0)) (hf : f (x 0) ≠ 0)
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) :
    coordDerivY
        (fun z w ↦ coordDerivY (finslerRicciScalar (modifiedUnicornMetric f ϕ)) 0 z w) 0 x y =
      -6 * deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0) :=
  coordDerivY_ricci_zero_apply hf_cd hf hϕ hy 0

/-- `(0, 0)`-entry `R_{00}(x, y) = -3 (∂_0² log |f|)(x^0)` of `finslerRicciTensor`. -/
theorem finslerRicciTensor_modifiedUnicornMetric_zero_zero {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_cd : ContDiffAt ℝ 2 f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) :
    finslerRicciTensor (modifiedUnicornMetric f ϕ) x y 0 0 =
      -3 * deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0) := by
  rw [finslerRicciTensor_def, coordDerivY_two_finslerRicciScalar_zero hf_cd hf hϕ hy]; ring

/-- `(0, j.succ)`-entry of `finslerRicciTensor` for `modifiedUnicornMetric f ϕ`. -/
theorem finslerRicciTensor_modifiedUnicornMetric_zero_succ {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_cd : ContDiffAt ℝ 2 f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) (j : Fin 3) :
    finslerRicciTensor (modifiedUnicornMetric f ϕ) x y 0 j.succ =
      -2 * deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0) *
        Real.sign (y 0) * unicornSpatialGrad ϕ y j := by
  rw [finslerRicciTensor_def, coordDerivY_ricci_succ_apply hf_cd hf hϕ hy j 0]; simp; ring

/-- `(i.succ, 0)`-entry of `finslerRicciTensor` for `modifiedUnicornMetric f ϕ`. -/
theorem finslerRicciTensor_modifiedUnicornMetric_succ_zero {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_cd : ContDiffAt ℝ 2 f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) (i : Fin 3) :
    finslerRicciTensor (modifiedUnicornMetric f ϕ) x y i.succ 0 =
      -2 * deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0) *
        Real.sign (y 0) * unicornSpatialGrad ϕ y i := by
  rw [finslerRicciTensor_def, coordDerivY_ricci_zero_apply hf_cd hf hϕ hy i.succ]; simp; ring

/-- `(i.succ, j.succ)`-entry of `finslerRicciTensor` for `modifiedUnicornMetric f ϕ`. -/
theorem finslerRicciTensor_modifiedUnicornMetric_succ_succ {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_cd : ContDiffAt ℝ 2 f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) (i j : Fin 3) :
    finslerRicciTensor (modifiedUnicornMetric f ϕ) x y i.succ j.succ =
      -deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0) *
        (((2 * |y 0| + unicornSignedRoot ϕ y) / unicornSignedRoot ϕ y) *
            Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ i j -
          (2 * |y 0| / unicornSignedRoot ϕ y) *
            unicornSpatialGrad ϕ y i * unicornSpatialGrad ϕ y j) := by
  rw [finslerRicciTensor_def, coordDerivY_ricci_succ_apply hf_cd hf hϕ hy j i.succ]; simp; ring

end SprayAndRicci

/-! ### 3. Weakly Landsberg Vacuum Field Equation and Propositions 5 and 6 -/

section VacuumFieldEquationsAndSolutions

private lemma sum_inv_spatialQuadMatrix_mul_self {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    (hϕ : ϕ.Nondegenerate) :
    ∑ i : Fin 3, ∑ j : Fin 3, (spatialQuadMatrix ϕ)⁻¹ i j * spatialQuadMatrix ϕ i j = 3 := by
  have hmul : (spatialQuadMatrix ϕ)⁻¹ * spatialQuadMatrix ϕ = 1 := Matrix.nonsing_inv_mul _
    (Matrix.isUnit_iff_isUnit_det _ |>.mp ((isUnit_spatialQuadMatrix_iff ϕ).mpr hϕ))
  have hdiag : ∀ i : Fin 3,
      ∑ j : Fin 3, (spatialQuadMatrix ϕ)⁻¹ i j * spatialQuadMatrix ϕ i j = 1 := fun i ↦
    calc ∑ j : Fin 3, (spatialQuadMatrix ϕ)⁻¹ i j * spatialQuadMatrix ϕ i j
      _ = ∑ j : Fin 3, (spatialQuadMatrix ϕ)⁻¹ i j * spatialQuadMatrix ϕ j i :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Matrix.IsSymm.apply (isSymm_spatialQuadMatrix ϕ) i j]
      _ = ((spatialQuadMatrix ϕ)⁻¹ * spatialQuadMatrix ϕ) i i := Matrix.mul_apply.symm
      _ = 1 := by rw [hmul, Matrix.one_apply_eq]
  simp_rw [hdiag]; norm_num

/-- Closed-form weakly Landsberg vacuum expression `Ric - (F² / 3) g^{μν} R_{μν}` in terms of
`|y^0|` and `unicornSignedRoot ϕ y`. -/
theorem weaklyLandsbergVacuumLHS_modifiedUnicornMetric_signedRoot {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_cd : ContDiffAt ℝ 2 f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) :
    weaklyLandsbergVacuumLHS (modifiedUnicornMetric f ϕ) x y =
      (-deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0) /
        (3 * unicornSignedRoot ϕ y)) *
        (-4 * |y 0| ^ 3 - 5 * y 0 ^ 2 * unicornSignedRoot ϕ y +
          unicornSignedRoot ϕ y ^ 3) := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨hy0, hϕy, hden⟩
  set L := deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0)
  set t := |y 0|; set s := unicornSignedRoot ϕ y; set D := unicornDenom ϕ y
  have hs_ne : s ≠ 0 := unicornSignedRoot_ne_zero hϕy
  have hD_eq : D = t + s := unicornDenom_eq_abs_add_unicornSignedRoot ϕ y
  have hσ2 : Real.sign (y 0) ^ 2 = 1 := sign_sq_of_ne_zero hy0
  have hε2 : Real.sign (ϕ (spatialVec y)) ^ 2 = 1 := sign_sq_of_ne_zero hϕy
  have ht2 : y 0 ^ 2 = t ^ 2 := (sq_abs (y 0)).symm
  have hs2 : |ϕ (spatialVec y)| = s ^ 2 := (unicornSignedRoot_sq ϕ y).symm
  have hC1 := sum_unicornSpatialGrad_mul_spatial hϕy
  have hFscale : modifiedUnicornMetric f ϕ x y ^ 2 / 3 *
        (f (x 0) ^ 2 * Real.exp (2 * t / D))⁻¹ = D ^ 2 / 3 := by
    have hexp_sq : Real.exp (t / D) ^ 2 = Real.exp (2 * t / D) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [modifiedUnicornMetric_of_denom_ne_zero f ϕ x y hden, modifiedUnicornPreMetric_def]
    change (f (x 0) * D * Real.exp (t / D)) ^ 2 / 3 *
      (f (x 0) ^ 2 * Real.exp (2 * t / D))⁻¹ = D ^ 2 / 3
    rw [mul_pow, mul_pow, hexp_sq]; field_simp [hf, Real.exp_ne_zero (2 * t / D)]
  have hpull : (modifiedUnicornMetric f ϕ x y ^ 2 / 3) *
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          ((f (x 0) ^ 2 * Real.exp (2 * t / D))⁻¹ • unicornReducedMetricInv ϕ y) μ ν *
            finslerRicciTensor (modifiedUnicornMetric f ϕ) x y μ ν =
      (D ^ 2 / 3) * ∑ μ : Fin 4, ∑ ν : Fin 4,
        unicornReducedMetricInv ϕ y μ ν *
          finslerRicciTensor (modifiedUnicornMetric f ϕ) x y μ ν := by
    rw [← hFscale, mul_assoc]; congr 1; simp_rw [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul,
      mul_assoc]
  have h0j_sum : ∀ f3 : Fin 3 → ℝ, (∀ k, f3 k = -(2 * s * Real.sign (y 0) / D ^ 2) * y k.succ *
        (-2 * L * Real.sign (y 0) * unicornSpatialGrad ϕ y k)) →
      ∑ k : Fin 3, f3 k = 4 * L * s ^ 2 / D ^ 2 := fun f3 hf3 ↦ by
    simp_rw [hf3]; simp only [Fin.sum_univ_three] at hC1 ⊢
    linear_combination (4 * L * s * Real.sign (y 0) ^ 2 / D ^ 2) * hC1 +
      (4 * L * s ^ 2 / D ^ 2) * hσ2
  have h0j : ∑ j : Fin 3, unicornReducedMetricInv ϕ y 0 j.succ *
        finslerRicciTensor (modifiedUnicornMetric f ϕ) x y 0 j.succ = 4 * L * s ^ 2 / D ^ 2 :=
    h0j_sum _ fun j ↦ by
      rw [unicornReducedMetricInv_zero_succ,
        finslerRicciTensor_modifiedUnicornMetric_zero_succ hf_cd hf hϕ hy]
  have hi0 : ∑ i : Fin 3, unicornReducedMetricInv ϕ y i.succ 0 *
        finslerRicciTensor (modifiedUnicornMetric f ϕ) x y i.succ 0 = 4 * L * s ^ 2 / D ^ 2 :=
    h0j_sum _ fun i ↦ by
      rw [unicornReducedMetricInv_succ_zero,
        finslerRicciTensor_modifiedUnicornMetric_succ_zero hf_cd hf hϕ hy]
  have hij : ∑ i : Fin 3, ∑ j : Fin 3, unicornReducedMetricInv ϕ y i.succ j.succ *
        finslerRicciTensor (modifiedUnicornMetric f ϕ) x y i.succ j.succ =
      -L * ((4 * t + 3 * s) / s + 2 * (t + 2 * s) * s / D ^ 2) := by
    have hM_tr := sum_inv_spatialQuadMatrix_mul_self hϕ
    have hu_quad := sum_inv_spatialQuadMatrix_unicornSpatialGrad_quad hϕ hϕy
    have hy_M : ∑ i : Fin 3, ∑ j : Fin 3, Real.sign (ϕ (spatialVec y)) *
          spatialQuadMatrix ϕ i j * y i.succ * y j.succ = s ^ 2 := by
      rw [← hs2, ← sign_mul_self_eq_abs (ϕ (spatialVec y)), quad_eq_sum_spatialQuadMatrix]
      simp_rw [Finset.mul_sum, spatialVec_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hy_u : ∑ i : Fin 3, ∑ j : Fin 3,
          unicornSpatialGrad ϕ y i * unicornSpatialGrad ϕ y j * y i.succ * y j.succ = s ^ 2 := by
      simp only [Fin.sum_univ_three] at hC1 ⊢
      linear_combination (unicornSpatialGrad ϕ y 0 * y (Fin.succ 0) +
        unicornSpatialGrad ϕ y 1 * y (Fin.succ 1) +
        unicornSpatialGrad ϕ y 2 * y (Fin.succ 2) + s) * hC1
    let A₁ := -L * ((2 * t + s) / s); let A₂ := L * (2 * t / s)
    let B := 2 * (t + 2 * s) / (s * D ^ 2)
    have hrew : ∀ i j : Fin 3, unicornReducedMetricInv ϕ y i.succ j.succ *
          finslerRicciTensor (modifiedUnicornMetric f ϕ) x y i.succ j.succ =
        (Real.sign (ϕ (spatialVec y)) * (spatialQuadMatrix ϕ)⁻¹ i j + B * y i.succ * y j.succ) *
          (A₁ * Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ i j +
            A₂ * unicornSpatialGrad ϕ y i * unicornSpatialGrad ϕ y j) := fun i j ↦ by
      rw [unicornReducedMetricInv_succ_succ,
        finslerRicciTensor_modifiedUnicornMetric_succ_succ hf_cd hf hϕ hy]
      dsimp only [A₁, A₂, B, L, t, s, D]; ring
    simp_rw [hrew]
    rw [show ∑ i : Fin 3, ∑ j : Fin 3,
          (Real.sign (ϕ (spatialVec y)) * (spatialQuadMatrix ϕ)⁻¹ i j + B * y i.succ * y j.succ) *
          (A₁ * Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ i j +
            A₂ * unicornSpatialGrad ϕ y i * unicornSpatialGrad ϕ y j) =
        3 * A₁ + A₂ + B * (A₁ + A₂) * s ^ 2 from by
      simp only [Fin.sum_univ_three] at hM_tr hu_quad hy_M hy_u ⊢
      linear_combination A₁ * Real.sign (ϕ (spatialVec y)) ^ 2 * hM_tr + 3 * A₁ * hε2 +
        A₂ * hu_quad + B * A₁ * hy_M + B * A₂ * hy_u]
    dsimp only [A₁, A₂, B]; field_simp [hs_ne, hden]; ring
  have htrace : ∑ μ : Fin 4, ∑ ν : Fin 4, unicornReducedMetricInv ϕ y μ ν *
        finslerRicciTensor (modifiedUnicornMetric f ϕ) x y μ ν =
      ((t ^ 2 + s ^ 2) / D ^ 2) * (-3 * L) + 8 * L * s ^ 2 / D ^ 2 +
        (-L * ((4 * t + 3 * s) / s + 2 * (t + 2 * s) * s / D ^ 2)) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; conv_lhs => enter [2, 2, i]; rw [Fin.sum_univ_succ]
    rw [Finset.sum_add_distrib, h0j, hi0, hij, unicornReducedMetricInv_zero_zero,
      finslerRicciTensor_modifiedUnicornMetric_zero_zero hf_cd hf hϕ hy]
    dsimp only [L, t, s, D]; ring
  rw [weaklyLandsbergVacuumLHS_def, fundamentalMatrix_modifiedUnicornMetric_inv hf hϕ hy,
    finslerRicciScalar_modifiedUnicornMetric hf_cd hf hϕ hy]
  change -L * (3 * y 0 ^ 2 + 4 * t * s + |ϕ (spatialVec y)|) - _ =
    (-L / (3 * s)) * (-4 * t ^ 3 - 5 * y 0 ^ 2 * s + s ^ 3)
  rw [hpull, htrace, ht2, hs2]; rw [hD_eq] at hden ⊢; field_simp [hs_ne, hden]; ring

/-- Repaired closed-form evaluation of `weaklyLandsbergVacuumLHS (modifiedUnicornMetric f ϕ) x y`
on `unicornSmoothDomain ϕ`, with homogeneous degree-`3` middle term `-5 (y^0)² √|ϕ(ŷ)|`. -/
theorem weaklyLandsbergVacuumLHS_modifiedUnicornMetric {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_cd : ContDiffAt ℝ 2 f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) :
    weaklyLandsbergVacuumLHS (modifiedUnicornMetric f ϕ) x y =
      (-deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0) /
        (3 * Real.sqrt |ϕ (spatialVec y)|)) *
        (-4 * Real.sign (ϕ (spatialVec y)) * |y 0| ^ 3 -
          5 * y 0 ^ 2 * Real.sqrt |ϕ (spatialVec y)| +
          |ϕ (spatialVec y)| ^ ((3 : ℝ) / 2)) := by
  have hϕy := (mem_unicornSmoothDomain_iff.mp hy).2.1
  have hpos : 0 < |ϕ (spatialVec y)| := abs_pos.mpr hϕy
  have hrpow : |ϕ (spatialVec y)| ^ ((3 : ℝ) / 2) = Real.sqrt |ϕ (spatialVec y)| ^ 3 := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    linear_combination Real.sqrt |ϕ (spatialVec y)| * (Real.sq_sqrt hpos.le).symm
  rw [weaklyLandsbergVacuumLHS_modifiedUnicornMetric_signedRoot hf_cd hf hϕ hy, hrpow,
    unicornSignedRoot_def]
  rcases sq_eq_one_iff.mp (sign_sq_of_ne_zero hϕy) with hε | hε <;> rw [hε]
  · field_simp [(Real.sqrt_pos.mpr hpos).ne']
  · field_simp [(Real.sqrt_pos.mpr hpos).ne']; ring

/-- Genuine cosmological-signature `(-, -, -)` witness showing that the non-homogeneous term
`-5 y^0 √|ϕ|` does not equal `weaklyLandsbergVacuumLHS` on `unicornSmoothDomain ϕ`. -/
theorem weaklyLandsbergVacuumLHS_eq40_typo_counterexample :
    let ϕ : QuadraticForm ℝ (Fin 3 → ℝ) :=
      QuadraticMap.weightedSumSquares ℝ (fun _ : Fin 3 ↦ (-1 : ℝ))
    let f : ℝ → ℝ := fun t ↦ Real.exp (t ^ 2 / 2)
    let x : EuclideanSpace ℝ (Fin 4) := 0
    let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![2, 1, 0, 0]
    ϕ.Nondegenerate ∧ ContDiff ℝ 2 f ∧ (∀ t, 0 < f t) ∧ y ∈ unicornSmoothDomain ϕ ∧
      weaklyLandsbergVacuumLHS (modifiedUnicornMetric f ϕ) x y ≠
        (-deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0) /
          (3 * Real.sqrt |ϕ (spatialVec y)|)) *
          (-4 * Real.sign (ϕ (spatialVec y)) * |y 0| ^ 3 -
            5 * y 0 * Real.sqrt |ϕ (spatialVec y)| +
            |ϕ (spatialVec y)| ^ ((3 : ℝ) / 2)) := by
  dsimp only
  set ϕ : QuadraticForm ℝ (Fin 3 → ℝ) :=
    QuadraticMap.weightedSumSquares ℝ (fun _ : Fin 3 ↦ (-1 : ℝ))
  set f : ℝ → ℝ := fun t ↦ Real.exp (t ^ 2 / 2)
  set x : EuclideanSpace ℝ (Fin 4) := 0
  set y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![2, 1, 0, 0]
  have hM : spatialQuadMatrix ϕ = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ϕ, spatialQuadMatrix_apply, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
        QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three] <;> norm_num
  have hϕ : ϕ.Nondegenerate := (isUnit_spatialQuadMatrix_iff ϕ).mp (hM ▸ isUnit_one.neg)
  have hf_cd : ContDiff ℝ 2 f := Real.contDiff_exp.comp ((contDiff_id.pow 2).div_const 2)
  have hϕy : ϕ (spatialVec y) = -1 := by
    simp [ϕ, y, spatialVec_apply, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]
  have hy : y ∈ unicornSmoothDomain ϕ := by
    rw [mem_unicornSmoothDomain_iff, unicornDenom_def, show y 0 = 2 from rfl, hϕy]
    exact ⟨by norm_num, by norm_num,
      by rw [Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]; norm_num⟩
  have hL : deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0) = 1 := by
    rw [show (fun s : ℝ ↦ Real.log |f s|) = fun s ↦ s ^ 2 / 2 from
        funext fun s ↦ by simp [f, abs_of_pos (Real.exp_pos _), Real.log_exp],
      show (fun t : ℝ ↦ deriv (fun s ↦ s ^ 2 / 2) t) = fun t ↦ t from
        funext fun t ↦ (((hasDerivAt_pow 2 t).div_const 2).deriv).trans (by ring),
      show x 0 = 0 by simp [x], deriv_id'']
  refine ⟨hϕ, hf_cd, fun _ ↦ Real.exp_pos _, hy, ?_⟩
  rw [weaklyLandsbergVacuumLHS_modifiedUnicornMetric hf_cd.contDiffAt (Real.exp_pos _).ne' hϕ hy,
    hL, show y 0 = 2 from rfl, hϕy, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]; norm_num

/-- Nonemptiness of `unicornSmoothDomain ϕ` for every nondegenerate spatial quadratic form `ϕ`. -/
theorem unicornSmoothDomain_nonempty {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    (hϕ : ϕ.Nondegenerate) : (unicornSmoothDomain ϕ).Nonempty := by
  have hex : ∃ v : Fin 3 → ℝ, ϕ v ≠ 0 := by
    by_contra h_all; push Not at h_all
    have hM : spatialQuadMatrix ϕ = 0 := by
      ext i j; simp [spatialQuadMatrix_apply, QuadraticMap.polarBilin_apply_apply,
        QuadraticMap.polar, h_all]
    exact not_isUnit_zero (hM ▸ (isUnit_spatialQuadMatrix_iff ϕ).mpr hϕ)
  rcases hex with ⟨v, hv⟩
  refine ⟨WithLp.toLp 2 (Fin.cons (Real.sqrt |ϕ v| + 1) v), ?_⟩
  have hy0_pos : 0 < Real.sqrt |ϕ v| + 1 := by positivity
  have hsp : spatialVec (WithLp.toLp 2 (Fin.cons (Real.sqrt |ϕ v| + 1) v)) = v := by
    ext i; simp [spatialVec_apply]
  rw [mem_unicornSmoothDomain_iff, unicornDenom_def, hsp]; refine ⟨by simp [hy0_pos.ne'], hv, ?_⟩
  simp only [Fin.cons_zero, abs_of_pos hy0_pos]
  rcases sq_eq_one_iff.mp (sign_sq_of_ne_zero hv) with hε | hε <;>
    [(rw [hε]; positivity); (rw [hε]; norm_num)]

/-- Injectivity of `f ↦ modifiedUnicornMetric f ϕ` when `ϕ` is nondegenerate. -/
theorem modifiedUnicornMetric_inj_of_nondegenerate {f₁ f₂ : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} (hϕ : ϕ.Nondegenerate) :
    modifiedUnicornMetric f₁ ϕ = modifiedUnicornMetric f₂ ϕ ↔ f₁ = f₂ := by
  refine ⟨fun hF ↦ funext fun t ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases unicornSmoothDomain_nonempty hϕ with ⟨y₀, hy₀⟩
  have hden := (mem_unicornSmoothDomain_iff.mp hy₀).2.2
  let x : EuclideanSpace ℝ (Fin 4) := t • EuclideanSpace.single 0 1
  have hval := congr_fun (congr_fun hF x) y₀
  rw [modifiedUnicornMetric_of_denom_ne_zero _ _ _ _ hden,
    modifiedUnicornMetric_of_denom_ne_zero _ _ _ _ hden, modifiedUnicornPreMetric_def,
    modifiedUnicornPreMetric_def, show x 0 = t by simp [x]] at hval
  exact mul_right_cancel₀ (mul_ne_zero hden (Real.exp_ne_zero (|y₀ 0| / unicornDenom ϕ y₀)))
    (by simpa [mul_assoc] using hval)

private lemma contDiffOn_ne_zero_log_second_deriv_eq_zero_iff {S : Set ℝ}
    (hS_open : IsOpen S) (hS_conn : IsPreconnected S) {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    {f : ℝ → ℝ} (hf_cd : ContDiffOn ℝ 2 f S) (hf_ne : ∀ t ∈ S, f t ≠ 0) :
    (∀ t ∈ S, deriv (fun u ↦ deriv (fun s ↦ Real.log |f s|) u) t = 0) ↔
      ∃ c₁ ≠ 0, ∃ c₂ : ℝ, ∀ t ∈ S, f t = c₁ * Real.exp (c₂ * t) := by
  constructor
  · intro hlog
    have hc_at : ∀ t ∈ S, ContDiffAt ℝ 2 f t := fun t ht ↦ hf_cd.contDiffAt (hS_open.mem_nhds ht)
    have hd_f : ∀ t ∈ S, DifferentiableAt ℝ f t :=
      fun t ht ↦ (hc_at t ht).differentiableAt (by norm_num)
    let g : ℝ → ℝ := fun u ↦ deriv f u / f u
    have hd_g : DifferentiableOn ℝ g S := fun t ht ↦
      (((hc_at t ht).differentiableAt_deriv_two).div (hd_f t ht)
        (hf_ne t ht)).differentiableWithinAt
    have hg_zero : EqOn (deriv g) 0 S := fun t ht ↦ by
      change deriv (fun u ↦ deriv f u / f u) t = 0
      rw [← deriv_deriv_log_abs_eq (hc_at t ht) (hf_ne t ht), hlog t ht]
    let c₂ : ℝ := g t₀
    have hg_const : ∀ t ∈ S, deriv f t = c₂ * f t := fun t ht ↦
      (div_eq_iff (hf_ne t ht)).mp
        (IsOpen.is_const_of_deriv_eq_zero hS_open hS_conn hd_g hg_zero ht ht₀)
    let k : ℝ → ℝ := fun t ↦ f t * Real.exp (-c₂ * t)
    have hk_d : ∀ t ∈ S, HasDerivAt k 0 t := fun t ht ↦
      ((hd_f t ht).hasDerivAt.fun_mul (((hasDerivAt_id t).const_mul (-c₂)).exp)).congr_deriv
        (by dsimp; rw [hg_const t ht]; ring)
    have hk_const : ∀ t ∈ S, k t = k t₀ := fun t ht ↦
      IsOpen.is_const_of_deriv_eq_zero hS_open hS_conn
        (fun s hs ↦ (hk_d s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hk_d s hs).deriv) ht ht₀
    refine ⟨k t₀, mul_ne_zero (hf_ne t₀ ht₀) (Real.exp_ne_zero _), c₂, fun t ht ↦ ?_⟩
    calc f t = f t * Real.exp (-c₂ * t + c₂ * t) := by simp
      _ = k t * Real.exp (c₂ * t) := by rw [Real.exp_add]; ring
      _ = k t₀ * Real.exp (c₂ * t) := by rw [hk_const t ht]
  · rintro ⟨c₁, hc₁, c₂, hf_eq⟩ t ht
    have hev1 : (fun u ↦ deriv (fun s ↦ Real.log |f s|) u) =ᶠ[𝓝 t]
        fun u ↦ deriv (fun s ↦ Real.log |c₁ * Real.exp (c₂ * s)|) u := by
      filter_upwards [hS_open.mem_nhds ht] with u hu
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [hS_open.mem_nhds hu] with s hs
      exact congrArg (fun r ↦ Real.log |r|) (hf_eq s hs)
    rw [hev1.deriv_eq, deriv_deriv_log_abs_exp_scale hc₁ c₂ t]

/-- Global characterization of nonvanishing `C²` solutions to `∂_t² log |f| = 0` on `ℝ`. -/
theorem contDiff_two_ne_zero_log_second_deriv_eq_zero_iff {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 2 f) (hf_ne : ∀ t, f t ≠ 0) :
    (∀ t, deriv (fun u ↦ deriv (fun s ↦ Real.log |f s|) u) t = 0) ↔
      ∃ c₁ ≠ 0, ∃ c₂ : ℝ, ∀ t, f t = c₁ * Real.exp (c₂ * t) := by
  simpa using contDiffOn_ne_zero_log_second_deriv_eq_zero_iff isOpen_univ
    PreconnectedSpace.isPreconnected_univ (mem_univ (0 : ℝ))
    (contDiffOn_univ.mpr hf_cd) (fun t _ ↦ hf_ne t)

/-- Global characterization of positive `C²` solutions to `∂_t² log |f| = 0` on `ℝ`. -/
theorem contDiff_two_pos_log_second_deriv_eq_zero_iff {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 2 f) (hf_pos : ∀ t, 0 < f t) :
    (∀ t, deriv (fun u ↦ deriv (fun s ↦ Real.log |f s|) u) t = 0) ↔
      ∃ c₁ > 0, ∃ c₂ : ℝ, ∀ t, f t = c₁ * Real.exp (c₂ * t) := by
  rw [contDiff_two_ne_zero_log_second_deriv_eq_zero_iff hf_cd fun t ↦ (hf_pos t).ne']
  exact ⟨fun ⟨c₁, _, c₂, hf_eq⟩ ↦ ⟨c₁, by simpa [hf_eq 0] using hf_pos 0, c₂, hf_eq⟩,
    fun ⟨c₁, hc₁, c₂, hf_eq⟩ ↦ ⟨c₁, hc₁.ne', c₂, hf_eq⟩⟩

/-- Open-interval characterization of positive `C²` solutions to `∂_t² log |f| = 0`. -/
theorem contDiffOn_Ioo_pos_log_second_deriv_eq_zero_iff {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cd : ContDiffOn ℝ 2 f (Ioo a b)) (hf_pos : ∀ t ∈ Ioo a b, 0 < f t) :
    (∀ t ∈ Ioo a b, deriv (fun u ↦ deriv (fun s ↦ Real.log |f s|) u) t = 0) ↔
      ∃ c₁ > 0, ∃ c₂ : ℝ, ∀ t ∈ Ioo a b, f t = c₁ * Real.exp (c₂ * t) := by
  have ht₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  rw [contDiffOn_ne_zero_log_second_deriv_eq_zero_iff isOpen_Ioo isPreconnected_Ioo ht₀ hf_cd
    fun t ht ↦ (hf_pos t ht).ne']
  exact ⟨fun ⟨c₁, _, c₂, hf_eq⟩ ↦ ⟨c₁, pos_of_mul_pos_left
    (by simpa [hf_eq _ ht₀] using hf_pos ((a + b) / 2) ht₀) (Real.exp_pos _).le, c₂, hf_eq⟩,
    fun ⟨c₁, hc₁, c₂, hf_eq⟩ ↦ ⟨c₁, hc₁.ne', c₂, hf_eq⟩⟩

/-- Every `vacuumUnicornMetric c₁ c₂ ϕ` with `c₁ ≠ 0` and nondegenerate `ϕ` is Ricci-flat on
`unicornSmoothDomain ϕ`. -/
theorem isRicciFlatAt_vacuumUnicornMetric {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₂ : ℝ)
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} (hϕ : ϕ.Nondegenerate)
    (x : EuclideanSpace ℝ (Fin 4)) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ unicornSmoothDomain ϕ) :
    IsRicciFlatAt (vacuumUnicornMetric c₁ c₂ ϕ) x y :=
  isRicciFlatAt_of_nonlinearCurvature_zero _ x y
    (nonlinearCurvature_vacuumUnicornMetric hc₁ c₂ hϕ x hy)

/-- Every `vacuumUnicornMetric c₁ c₂ ϕ` with `c₁ ≠ 0` and nondegenerate `ϕ` solves the weakly
Landsberg vacuum field equation on `unicornSmoothDomain ϕ`. -/
theorem isWeaklyLandsbergVacuumAt_vacuumUnicornMetric {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₂ : ℝ)
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} (hϕ : ϕ.Nondegenerate)
    (x : EuclideanSpace ℝ (Fin 4)) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ unicornSmoothDomain ϕ) :
    IsWeaklyLandsbergVacuumAt (vacuumUnicornMetric c₁ c₂ ϕ) x y := by
  have hRic : ∀ᶠ w in 𝓝 y, finslerRicciScalar (vacuumUnicornMetric c₁ c₂ ϕ) x w = 0 :=
    Filter.Eventually.mono ((isOpen_unicornSmoothDomain ϕ).mem_nhds hy) fun w hw ↦
      isRicciFlatAt_iff.mp (isRicciFlatAt_vacuumUnicornMetric hc₁ c₂ hϕ x hw)
  rw [isWeaklyLandsbergVacuumAt_iff, weaklyLandsbergVacuumLHS_def, hRic.self_of_nhds, sub_eq_zero]
  simp [finslerRicciTensor_eq_zero_of_eventually_ricci_zero _ x y hRic]

/-- Characterization of Ricci-flat modified unicorn spacetimes on any nonempty open velocity cone
`U ⊆ unicornSmoothDomain ϕ`: `modifiedUnicornMetric f ϕ` is Ricci-flat on `ℝ⁴ × U` iff
`f(x^0) = c₁ exp(c₂ x^0)` with `c₁ > 0`. -/
theorem isRicciFlat_modifiedUnicornMetric_iff {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 2 f)
    (hf_pos : ∀ t, 0 < f t) {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} (hϕ : ϕ.Nondegenerate)
    {U : Set (EuclideanSpace ℝ (Fin 4))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_sub : U ⊆ unicornSmoothDomain ϕ) :
    (∀ x : EuclideanSpace ℝ (Fin 4), ∀ y ∈ U,
      IsRicciFlatAt (modifiedUnicornMetric f ϕ) x y) ↔
      ∃ c₁ > 0, ∃ c₂ : ℝ, ∀ t, f t = c₁ * Real.exp (c₂ * t) := by
  rw [← contDiff_two_pos_log_second_deriv_eq_zero_iff hf_cd hf_pos]; constructor
  · intro hRic t; rcases hU_ne with ⟨y₀, hy₀U⟩
    let x : EuclideanSpace ℝ (Fin 4) := t • EuclideanSpace.single 0 1
    have hev : ∀ᶠ w in 𝓝 y₀, finslerRicciScalar (modifiedUnicornMetric f ϕ) x w = 0 :=
      Filter.Eventually.mono (hU_open.mem_nhds hy₀U) fun w hw ↦ isRicciFlatAt_iff.mp (hRic x w hw)
    have h00 := finslerRicciTensor_eq_zero_of_eventually_ricci_zero
      (modifiedUnicornMetric f ϕ) x y₀ hev 0 0
    rw [finslerRicciTensor_modifiedUnicornMetric_zero_zero hf_cd.contDiffAt (hf_pos (x 0)).ne'
      hϕ (hU_sub hy₀U), show x 0 = t by simp [x]] at h00; linarith
  · intro hlog x y hyU
    rw [isRicciFlatAt_iff, finslerRicciScalar_modifiedUnicornMetric hf_cd.contDiffAt
      (hf_pos (x 0)).ne' hϕ (hU_sub hyU), hlog (x 0), neg_zero, zero_mul]

/-- Characterization of Ricci-flat modified unicorn spacetimes on the full regularity cone
`unicornSmoothDomain ϕ`. -/
theorem isRicciFlat_modifiedUnicornMetric_on_smoothDomain_iff {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 2 f) (hf_pos : ∀ t, 0 < f t)
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} (hϕ : ϕ.Nondegenerate) :
    (∀ x : EuclideanSpace ℝ (Fin 4), ∀ y ∈ unicornSmoothDomain ϕ,
      IsRicciFlatAt (modifiedUnicornMetric f ϕ) x y) ↔
      ∃ c₁ > 0, ∃ c₂ : ℝ, ∀ t, f t = c₁ * Real.exp (c₂ * t) :=
  isRicciFlat_modifiedUnicornMetric_iff hf_cd hf_pos hϕ (isOpen_unicornSmoothDomain ϕ)
    (unicornSmoothDomain_nonempty hϕ) Subset.rfl

/-- Characterization of modified unicorn vacuum solutions on any nonempty open velocity subset
`U ⊆ unicornSmoothDomain ϕ`: `modifiedUnicornMetric f ϕ` solves the weakly Landsberg vacuum field
equation on `ℝ⁴ × U` if and only if it belongs to the `vacuumUnicornMetric c₁ c₂ ϕ` family with
`c₁ > 0`. -/
theorem isWeaklyLandsbergVacuum_modifiedUnicornMetric_iff {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 2 f) (hf_pos : ∀ t, 0 < f t)
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} (hϕ : ϕ.Nondegenerate)
    {U : Set (EuclideanSpace ℝ (Fin 4))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_sub : U ⊆ unicornSmoothDomain ϕ) :
    (∀ x : EuclideanSpace ℝ (Fin 4), ∀ y ∈ U,
      IsWeaklyLandsbergVacuumAt (modifiedUnicornMetric f ϕ) x y) ↔
      ∃ c₁ > 0, ∃ c₂ : ℝ, modifiedUnicornMetric f ϕ = vacuumUnicornMetric c₁ c₂ ϕ := by
  constructor
  · intro hVac; rcases hU_ne with ⟨y₀, hy₀U⟩
    rcases mem_unicornSmoothDomain_iff.mp (hU_sub hy₀U) with ⟨hy₀0, hϕy₀, _⟩
    let s₀ := unicornSignedRoot ϕ y₀; have hs₀_ne : s₀ ≠ 0 := unicornSignedRoot_ne_zero hϕy₀
    let γ : ℝ → EuclideanSpace ℝ (Fin 4) :=
      fun r ↦ y₀ + (r * Real.sign (y₀ 0)) • EuclideanSpace.single 0 1
    have hnhds : γ ⁻¹' U ∈ 𝓝 (0 : ℝ) := (hU_open.preimage (continuous_const.add
      ((continuous_id.mul continuous_const).smul continuous_const))).mem_nhds
      (by simpa [γ] using hy₀U)
    rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε_pos, hball⟩
    let h := ε / 4; have hh_pos : 0 < h := by positivity
    have hγ_sp : ∀ r : ℝ, unicornSignedRoot ϕ (γ r) = s₀ := fun r ↦ by
      simp [s₀, unicornSignedRoot_def, show spatialVec (γ r) = spatialVec y₀ by
        ext i; simp [γ, spatialVec_apply]]
    have hγ_abs0 : ∀ {r : ℝ}, 0 ≤ r → |(γ r) 0| = |y₀ 0| + r := fun {r} hr0 ↦ by
      have hcoord : (γ r) 0 = Real.sign (y₀ 0) * (|y₀ 0| + r) := by
        simp only [γ, PiLp.add_apply, WithLp.ofLp_smul, Pi.smul_apply, single_zero_zero,
          smul_eq_mul, mul_one]; linear_combination (sign_mul_abs_eq (y₀ 0)).symm
      rw [hcoord, abs_mul, abs_of_pos (add_pos_of_pos_of_nonneg (abs_pos.mpr hy₀0) hr0)]
      rcases sq_eq_one_iff.mp (sign_sq_of_ne_zero hy₀0) with hσ | hσ <;> simp [hσ]
    have hlog_zero : ∀ t, deriv (fun u ↦ deriv (fun s ↦ Real.log |f s|) u) t = 0 := fun t ↦ by
      let x : EuclideanSpace ℝ (Fin 4) := t • EuclideanSpace.single 0 1
      set L := deriv (fun u ↦ deriv (fun s ↦ Real.log |f s|) u) t
      let P : ℝ → ℝ := fun u ↦ -4 * u ^ 3 - 5 * u ^ 2 * s₀ + s₀ ^ 3
      have heval : ∀ {r : ℝ}, 0 ≤ r → r < ε → (-L / (3 * s₀)) * P (|y₀ 0| + r) = 0 :=
        fun {r} hr0 hrε ↦ by
          have hyrU : γ r ∈ U := hball
            (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr0]; exact hrε)
          have h0 := isWeaklyLandsbergVacuumAt_iff.mp (hVac x (γ r) hyrU)
          rw [weaklyLandsbergVacuumLHS_modifiedUnicornMetric_signedRoot hf_cd.contDiffAt
            (hf_pos (x 0)).ne' hϕ (hU_sub hyrU), show x 0 = t by simp [x], hγ_sp r,
            ← sq_abs ((γ r) 0), hγ_abs0 hr0] at h0; exact h0
      have he0 := heval le_rfl hε_pos; have he1 := heval hh_pos.le (by dsimp [h]; linarith)
      have he2 := heval (by positivity : 0 ≤ 2 * h) (by dsimp [h]; linarith)
      have he3 := heval (by positivity : 0 ≤ 3 * h) (by dsimp [h]; linarith)
      have hdiff : (-L / (3 * s₀)) * (-24 * h ^ 3) = 0 := by
        dsimp only [P] at he0 he1 he2 he3; linear_combination he3 - 3 * he2 + 3 * he1 - he0
      exact mul_eq_zero.mp (by linear_combination hdiff :
        L * ((-1 / (3 * s₀)) * (-24 * h ^ 3)) = 0) |>.resolve_right (mul_ne_zero
          (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hs₀_ne))
          (mul_ne_zero (by norm_num) (pow_ne_zero 3 hh_pos.ne')))
    rcases (contDiff_two_pos_log_second_deriv_eq_zero_iff hf_cd hf_pos).mp hlog_zero with
      ⟨c₁, hc₁, c₂, hf_eq⟩
    exact ⟨c₁, hc₁, c₂, funext₂ fun z w ↦ by
      rw [show f = fun t ↦ c₁ * Real.exp (c₂ * t) from funext hf_eq, vacuumUnicornMetric_def]⟩
  · rintro ⟨c₁, hc₁, c₂, hF⟩ x y hyU
    rw [hF]; exact isWeaklyLandsbergVacuumAt_vacuumUnicornMetric hc₁.ne' c₂ hϕ x (hU_sub hyU)

/-- Characterization of modified unicorn vacuum solutions on `unicornSmoothDomain ϕ`. -/
theorem isWeaklyLandsbergVacuum_modifiedUnicornMetric_on_smoothDomain_iff {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 2 f) (hf_pos : ∀ t, 0 < f t)
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} (hϕ : ϕ.Nondegenerate) :
    (∀ x : EuclideanSpace ℝ (Fin 4), ∀ y ∈ unicornSmoothDomain ϕ,
      IsWeaklyLandsbergVacuumAt (modifiedUnicornMetric f ϕ) x y) ↔
      ∃ c₁ > 0, ∃ c₂ : ℝ, modifiedUnicornMetric f ϕ = vacuumUnicornMetric c₁ c₂ ϕ :=
  isWeaklyLandsbergVacuum_modifiedUnicornMetric_iff hf_cd hf_pos hϕ
    (isOpen_unicornSmoothDomain ϕ) (unicornSmoothDomain_nonempty hϕ) Subset.rfl

end VacuumFieldEquationsAndSolutions

end Papers.arxiv_2306_00722
