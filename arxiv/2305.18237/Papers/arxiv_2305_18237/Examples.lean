module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Kazan, Mustafa Altın, Dae Won Yoon,
   "Timelike General Rotational Surfaces in Minkowski 4-Space with Density", arXiv:2305.18237
   (v1), https://arxiv.org/abs/2305.18237. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18237.WeightedMinimalODE
public import Papers.arxiv_2305_18237.WeightedFlatODE

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Examples and Errata Counterexamples (`(ex1)`–`(ex21)`)

This module formalizes all six explicit examples of timelike general rotational surfaces
$\mathcal{S}_1$ and $\mathcal{S}_2$ in $\mathbb{E}_1^4$ with density
$e^{\lambda_1 x^2 + \lambda_2 y^2 + \lambda_3 z^2 + \lambda_4 t^2}$ from *Timelike General
Rotational Surfaces in Minkowski 4-Space with Density* (`arXiv:2305.18237v1`, Kazan, Altın, and
Yoon, 2023), together with compiling counterexamples to the sign-omission errata in `(s9)`–`(s10)`
and `(ex3)` / `(ex17)`.

## Main declarations

- **Example 1 (`(ex1)`–`(ex3)`, repaired for $\mathcal{S}_1$)**: `example1_regular`,
  `example1_param`, `example1_weightedMeanCurv`, `example1_weightedMeanCurv_symm`,
  `example1_weightedMinimal` (minimal for $e^{-x^2-y^2-z^2+t^2}$), and counterexamples
  `erratum_s9_s10_counterexample`, `example1_paper_erratum_counterexample`.
- **Example 2 (`(ex4)`–`(ex6)`)**: `example2_regular`, `example2_param`,
  `example2_weightedMeanCurv`, `example2_weightedMeanCurv_symm`, `example2_weightedMinimal`.
- **Example 3 (`(ex7)`–`(ex8)`)**: `example3_regular`, `example3_param`,
  `example3_weightedGaussCurv`, `example3_weightedFlat`.
- **Example 4 (`(ex10)`–`(ex11)`)**: `example4_regular`, `example4_param`,
  `example4_weightedGaussCurv`, `example4_weightedFlat`.
- **Example 5 (`(ex13)`–`(ex18)`)**: `example5_regular`, `example5_param`,
  `example5_weightedMeanCurv`, `example5_weightedGaussCurv`,
  `example5_weightedMeanCurv_symm_eq`, `example5_weightedGaussCurv_symm_eq`, and
  `example5_erratum_at_zero`.
- **Example 6 (`(ex19)`–`(ex21)`)**: `example6_regular`, `example6_param`,
  `example6_weightedMeanCurv`, `example6_weightedGaussCurv`,
  `example6_weightedMeanCurv_symm_eq`, `example6_weightedGaussCurv_symm_eq`.
-/

@[expose] public section

open PseudoEuclidean Real

namespace Papers.arxiv_2305_18237

noncomputable section

/-! ### Derivative Helpers for Trigonometric, Hyperbolic, Exponential, and Rational Profiles -/

private lemma deriv_sin_at (u : ℝ) : deriv Real.sin u = cos u :=
  (Real.hasDerivAt_sin u).deriv

private lemma secondDeriv_sin_at (u : ℝ) : deriv (deriv Real.sin) u = -sin u := by
  have hfun : deriv Real.sin = Real.cos := funext deriv_sin_at
  rw [hfun]
  exact (Real.hasDerivAt_cos u).deriv

private lemma deriv_cos_at (u : ℝ) : deriv Real.cos u = -sin u :=
  (Real.hasDerivAt_cos u).deriv

private lemma secondDeriv_cos_at (u : ℝ) : deriv (deriv Real.cos) u = -cos u := by
  have hfun : deriv Real.cos = fun x ↦ -sin x := funext deriv_cos_at
  rw [hfun]
  exact ((Real.hasDerivAt_sin u).neg).deriv

private lemma deriv_sinh_at (u : ℝ) : deriv Real.sinh u = cosh u :=
  (Real.hasDerivAt_sinh u).deriv

private lemma secondDeriv_sinh_at (u : ℝ) : deriv (deriv Real.sinh) u = sinh u := by
  have hfun : deriv Real.sinh = Real.cosh := funext deriv_sinh_at
  rw [hfun]
  exact (Real.hasDerivAt_cosh u).deriv

private lemma deriv_cosh_at (u : ℝ) : deriv Real.cosh u = sinh u :=
  (Real.hasDerivAt_cosh u).deriv

private lemma secondDeriv_cosh_at (u : ℝ) : deriv (deriv Real.cosh) u = cosh u := by
  have hfun : deriv Real.cosh = Real.sinh := funext deriv_cosh_at
  rw [hfun]
  exact (Real.hasDerivAt_sinh u).deriv

private lemma hasDerivAt_sq' (u : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
  have h : HasDerivAt (fun x : ℝ ↦ x * x) (1 * u + u * 1) u :=
    (hasDerivAt_id' u).mul (hasDerivAt_id' u)
  have hfn : (fun x : ℝ ↦ x * x) = fun x : ℝ ↦ x ^ 2 := funext fun x ↦ by ring
  rw [hfn] at h
  convert h using 1
  ring

private lemma deriv_cube_at (c u : ℝ) : deriv (fun x : ℝ ↦ c * x ^ 3) u = 3 * c * u ^ 2 := by
  have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (1 * u ^ 2 + u * (2 * u)) u := by
    have hmul : HasDerivAt (fun x : ℝ ↦ x * x ^ 2) (1 * u ^ 2 + u * (2 * u)) u :=
      (hasDerivAt_id' u).mul (hasDerivAt_sq' u)
    have hfn : (fun x : ℝ ↦ x * x ^ 2) = fun x : ℝ ↦ x ^ 3 := funext fun x ↦ by ring
    rwa [hfn] at hmul
  have h := (h3.const_mul c).deriv
  linarith [show c * (1 * u ^ 2 + u * (2 * u)) = 3 * c * u ^ 2 by ring]

private lemma secondDeriv_cube_at (c u : ℝ) :
    deriv (deriv (fun x : ℝ ↦ c * x ^ 3)) u = 6 * c * u := by
  have hfun : deriv (fun x : ℝ ↦ c * x ^ 3) = fun x : ℝ ↦ 3 * c * x ^ 2 :=
    funext (deriv_cube_at c)
  rw [hfun]
  have h := ((hasDerivAt_sq' u).const_mul (3 * c)).deriv
  linarith [show 3 * c * (2 * u) = 6 * c * u by ring]

private lemma deriv_exp_two_at (c u : ℝ) :
    deriv (fun x : ℝ ↦ c * Real.exp (2 * x)) u = 2 * c * Real.exp (2 * u) := by
  have h : HasDerivAt (fun x : ℝ ↦ c * Real.exp (2 * x))
      (c * (Real.exp (2 * u) * (2 * 1))) u :=
    ((Real.hasDerivAt_exp (2 * u)).comp u ((hasDerivAt_id' u).const_mul 2)).const_mul c
  rw [h.deriv]
  ring

private lemma secondDeriv_exp_two_at (c u : ℝ) :
    deriv (deriv (fun x : ℝ ↦ c * Real.exp (2 * x))) u = 4 * c * Real.exp (2 * u) := by
  have hfun : deriv (fun x : ℝ ↦ c * Real.exp (2 * x)) = fun x : ℝ ↦ 2 * c * Real.exp (2 * x) :=
    funext (deriv_exp_two_at c)
  rw [hfun]
  have h := deriv_exp_two_at (2 * c) u
  linarith

private lemma hasDerivAt_tan' {u : ℝ} (hcos : cos u ≠ 0) :
    HasDerivAt Real.tan (1 / cos u ^ 2) u := by
  have hquot : HasDerivAt (fun x ↦ sin x / cos x)
      ((cos u * cos u - sin u * -sin u) / cos u ^ 2) u :=
    (Real.hasDerivAt_sin u).div (Real.hasDerivAt_cos u) hcos
  have hfn : (fun x ↦ sin x / cos x) = Real.tan := funext fun x ↦ (tan_eq_sin_div_cos x).symm
  rw [hfn] at hquot
  have hval : (cos u * cos u - sin u * -sin u) / cos u ^ 2 = 1 / cos u ^ 2 := by
    have := cos_sq_add_sin_sq u
    congr 1; linarith
  rwa [hval] at hquot

private lemma deriv_tan_at {u : ℝ} (hcos : cos u ≠ 0) :
    deriv Real.tan u = (cos u)⁻¹ ^ 2 := by
  simpa [one_div, inv_pow] using (hasDerivAt_tan' hcos).deriv

private lemma deriv_sec_at {u : ℝ} (hcos : cos u ≠ 0) :
    deriv (fun x ↦ (cos x)⁻¹) u = (cos u)⁻¹ * tan u := by
  have h : HasDerivAt (fun x ↦ (cos x)⁻¹) (-(-sin u) / cos u ^ 2) u :=
    (Real.hasDerivAt_cos u).inv hcos
  rw [h.deriv, tan_eq_sin_div_cos]
  field_simp [hcos]

private lemma secondDeriv_tan_at {u : ℝ} (hcos : cos u ≠ 0) :
    deriv (deriv Real.tan) u = 2 * tan u * (cos u)⁻¹ ^ 2 := by
  have hsec : HasDerivAt (fun x ↦ (cos x)⁻¹) (-(-sin u) / cos u ^ 2) u :=
    (Real.hasDerivAt_cos u).inv hcos
  have hmul : HasDerivAt (fun x ↦ (cos x)⁻¹ * (cos x)⁻¹)
      (-(-sin u) / cos u ^ 2 * (cos u)⁻¹ + (cos u)⁻¹ * (-(-sin u) / cos u ^ 2)) u :=
    hsec.mul hsec
  have h1 : HasDerivAt (fun x ↦ (cos x)⁻¹ ^ 2)
      (-(-sin u) / cos u ^ 2 * (cos u)⁻¹ + (cos u)⁻¹ * (-(-sin u) / cos u ^ 2)) u := by
    have hfn : (fun x ↦ (cos x)⁻¹ * (cos x)⁻¹) = fun x ↦ (cos x)⁻¹ ^ 2 :=
      funext fun x ↦ (sq _).symm
    rwa [hfn] at hmul
  have h2 : deriv (fun x ↦ (cos x)⁻¹ ^ 2) u = 2 * tan u * (cos u)⁻¹ ^ 2 := by
    rw [h1.deriv, tan_eq_sin_div_cos]
    field_simp [hcos]
    ring
  have hcongr : deriv Real.tan =ᶠ[nhds u] fun x ↦ (cos x)⁻¹ ^ 2 := by
    filter_upwards [continuous_cos.continuousAt.eventually_ne hcos] with x hx
    exact deriv_tan_at hx
  rw [hcongr.deriv_eq, h2]

private lemma secondDeriv_sec_at {u : ℝ} (hcos : cos u ≠ 0) :
    deriv (deriv (fun x ↦ (cos x)⁻¹)) u = (cos u)⁻¹ * ((cos u)⁻¹ ^ 2 + tan u ^ 2) := by
  have hsec : HasDerivAt (fun x ↦ (cos x)⁻¹) (-(-sin u) / cos u ^ 2) u :=
    (Real.hasDerivAt_cos u).inv hcos
  have hmul : HasDerivAt (fun x ↦ (cos x)⁻¹ * tan x)
      (-(-sin u) / cos u ^ 2 * tan u + (cos u)⁻¹ * (1 / cos u ^ 2)) u :=
    hsec.mul (hasDerivAt_tan' hcos)
  have h2 : deriv (fun x ↦ (cos x)⁻¹ * tan x) u =
      (cos u)⁻¹ * ((cos u)⁻¹ ^ 2 + tan u ^ 2) := by
    rw [hmul.deriv, tan_eq_sin_div_cos]
    field_simp [hcos]
    ring
  have hcongr : deriv (fun x ↦ (cos x)⁻¹) =ᶠ[nhds u] fun x ↦ (cos x)⁻¹ * tan x := by
    filter_upwards [continuous_cos.continuousAt.eventually_ne hcos] with x hx
    exact deriv_sec_at hx
  rw [hcongr.deriv_eq, h2]

private lemma sin_sq_eq (u : ℝ) : sin u ^ 2 = 1 - cos u ^ 2 := by
  linarith [cos_sq_add_sin_sq u]

/-! ### Example 1 (`(ex1)`–`(ex3)`, repaired for $\mathcal{S}_1$) and Errata Counterexamples -/

/-- Example 1 regularity on $u \in (-\pi/4, \pi/4)$ for $\mathcal{S}_1$ with $f(u) = \sin u$,
$g(u) = \cos u$, $\alpha = \beta = 1$. -/
theorem example1_regular {u : ℝ} (hu1 : -(π / 4) < u) (hu2 : u < π / 4) :
    IsRotRegularAt .first 1 1 Real.sin Real.cos u := by
  refine ⟨by norm_num, by norm_num, Real.contDiff_sin.contDiffAt, Real.contDiff_cos.contDiffAt,
    ?_, ?_⟩
  · have hcos2 : 0 < cos (2 * u) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hid : cos (2 * u) = cos u ^ 2 - sin u ^ 2 := by rw [two_mul, cos_add]; ring
    linarith
  · rw [deriv_sin_at, deriv_cos_at]
    have := cos_sq_add_sin_sq u
    linarith

/-- **Equation `(ex1)`**: parametrization of the Example 1 surface $\mathcal{S}_1$. -/
theorem example1_param (u v : ℝ) :
    rotSurface .first 1 1 Real.sin Real.cos ![u, v] =
      ![sin u * cos v, sin u * sin v, cos u * cosh v, cos u * sinh v] := by
  simp [rotSurface_first]

/-- **Repaired equation `(ex2)`**: weighted mean curvature $H_\phi^{\mathcal{S}_1}$ of the
Example 1 surface (`+2` instead of `-2` inside the inner parenthesis due to the $\mathcal{S}_1$
sign factor `(-1)^1 = -1` in `(s9)`–`(s10)`). -/
theorem example1_weightedMeanCurv {lam : Fin 4 → ℝ} {u v : ℝ}
    (hu1 : -(π / 4) < u) (hu2 : u < π / 4) :
    weightedMeanCurv (densityExp lam) (rotSurface .first 1 1 Real.sin Real.cos)
        (rotNormal1 .first 1 1 Real.sin Real.cos)
        (rotNormal2 .first 1 1 Real.sin Real.cos) ![u, v] =
      (1 / 2 : ℝ) *
        Real.sqrt
          ((((lam 0 + lam 1 + (lam 0 - lam 1) * cos (2 * v)) * sin u ^ 2 + 2 +
                (lam 2 - lam 3 + (lam 2 + lam 3) * cosh (2 * v)) * cos u ^ 2) ^ 2 *
              cos (2 * u) ^ 2 +
            (1 / 8 : ℝ) * sin (2 * u) * sin (4 * u) *
              ((lam 0 - lam 1) * sin (2 * v) - (lam 2 + lam 3) * sinh (2 * v)) ^ 2) *
            (cos (2 * u))⁻¹ ^ 2) := by
  have hreg := example1_regular hu1 hu2
  rw [weightedMeanCurv_rotSurface hreg, rotWeightedMeanCurvExpr_def]
  simp only [RotType.sign_first, deriv_sin_at, secondDeriv_sin_at, deriv_cos_at,
    secondDeriv_cos_at]
  have hcos2 : cos (2 * u) = cos u ^ 2 - sin u ^ 2 := by rw [two_mul, cos_add]; ring
  have hsin2 : sin (2 * u) = 2 * sin u * cos u := by rw [two_mul, sin_add]; ring
  have hsin4 : sin (4 * u) = 2 * sin (2 * u) * cos (2 * u) := by
    rw [show (4 : ℝ) * u = 2 * u + 2 * u by ring, sin_add]; ring
  have hcos2_pos : 0 < cos (2 * u) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos2_ne : cos (2 * u) ≠ 0 := hcos2_pos.ne'
  have hsp : (- -1 * cos u ^ 2 + (-sin u) ^ 2 : ℝ) = 1 := by
    linarith [cos_sq_add_sin_sq u]
  have hrad : (1 ^ 2 * sin u ^ 2 + -1 * (1 ^ 2 * cos u ^ 2) : ℝ) = -cos (2 * u) := by linarith
  have hrad2 : (-1 * (1 ^ 2 * sin u ^ 2) + 1 ^ 2 * cos u ^ 2 : ℝ) = cos (2 * u) := by linarith
  rw [hsp, hrad, hrad2]
  have hden : 4 * (-cos (2 * u)) ^ 2 * 1 ^ 3 = 4 * cos (2 * u) ^ 2 := by ring
  rw [hden, show (4 : ℝ) * cos (2 * u) ^ 2 = (2 * cos (2 * u)) ^ 2 by ring,
    Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith),
    inv_pow, ← div_eq_mul_inv, Real.sqrt_div' _ (sq_nonneg (cos (2 * u))),
    Real.sqrt_sq hcos2_pos.le, hsin4, hsin2, hcos2]
  field_simp [hcos2_ne]
  congr 1; congr 1
  simp only [sin_sq_eq]
  ring

/-- **Repaired equation `(ex3)`**: under symmetric density
$e^{\lambda(x^2+y^2)+\mu(z^2-t^2)}$, the weighted mean curvature of Example 1 is
$|1 + \lambda\sin^2 u + \mu\cos^2 u|$ (with `+1` instead of `-1`). -/
theorem example1_weightedMeanCurv_symm {lam mu : ℝ} {u v : ℝ}
    (hu1 : -(π / 4) < u) (hu2 : u < π / 4) :
    weightedMeanCurv (densityExp (symmDensityLam lam mu))
        (rotSurface .first 1 1 Real.sin Real.cos)
        (rotNormal1 .first 1 1 Real.sin Real.cos)
        (rotNormal2 .first 1 1 Real.sin Real.cos) ![u, v] =
      |1 + lam * sin u ^ 2 + mu * cos u ^ 2| := by
  have hreg := example1_regular hu1 hu2
  rw [weightedMeanCurv_rotSurface_symm hreg, rotSymmWeightedMeanCurvExpr_def]
  simp only [RotType.sign_first, deriv_sin_at, secondDeriv_sin_at, deriv_cos_at,
    secondDeriv_cos_at]
  have hcos2 : 0 < cos (2 * u) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos2_id : cos (2 * u) = cos u ^ 2 - sin u ^ 2 := by rw [two_mul, cos_add]; ring
  have hsp : (- -1 * cos u ^ 2 + (-sin u) ^ 2 : ℝ) = 1 := by
    linarith [cos_sq_add_sin_sq u]
  have hrad : (-1 * (1 ^ 2 * sin u ^ 2) + 1 ^ 2 * cos u ^ 2 : ℝ) = cos (2 * u) := by linarith
  rw [hsp, hrad]
  have hden : 2 * cos (2 * u) * (1 : ℝ) ^ (3 / 2 : ℝ) = 2 * cos (2 * u) := by norm_num
  rw [hden, show |1 + lam * sin u ^ 2 + mu * cos u ^ 2| =
      |2 * cos (2 * u) * (1 + lam * sin u ^ 2 + mu * cos u ^ 2)| / (2 * cos (2 * u)) by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hcos2]
    field_simp [hcos2.ne']]
  rw [← abs_neg]
  congr 1; congr 1
  rw [hcos2_id]
  linear_combination
    (2 * cos u ^ 2 - 2 * sin u ^ 2 + 2 * mu * cos u ^ 4 - 2 * mu * sin u ^ 2 * cos u ^ 2 +
      2 * lam * sin u ^ 2 * cos u ^ 2 - 2 * lam * sin u ^ 4) * cos_sq_add_sin_sq u

/-- Example 1 is weighted minimal in $\mathbb{E}_1^4$ with density
$e^{-x^2-y^2-z^2+t^2}$ ($\lambda = \mu = -1$). -/
theorem example1_weightedMinimal (u v : ℝ) (hu1 : -(π / 4) < u) (hu2 : u < π / 4) :
    IsWeightedMinimalAt (densityExp (symmDensityLam (-1) (-1)))
      (rotSurface .first 1 1 Real.sin Real.cos)
      (rotNormal1 .first 1 1 Real.sin Real.cos)
      (rotNormal2 .first 1 1 Real.sin Real.cos) ![u, v] := by
  have hreg := example1_regular hu1 hu2
  have hfr := isPseudoOrthonormalFrame_rotFrame (v := v) hreg
  have h1 : minkowski31Inner (rotNormal1 .first 1 1 Real.sin Real.cos ![u, v])
      (rotNormal1 .first 1 1 Real.sin Real.cos ![u, v]) = 1 := by
    rw [minkowski31Inner_def]; simpa using hfr.2 2 2
  have h2 : minkowski31Inner (rotNormal2 .first 1 1 Real.sin Real.cos ![u, v])
      (rotNormal2 .first 1 1 Real.sin Real.cos ![u, v]) = 1 := by
    rw [minkowski31Inner_def]; simpa using hfr.2 3 3
  have h12 : minkowski31Inner (rotNormal1 .first 1 1 Real.sin Real.cos ![u, v])
      (rotNormal2 .first 1 1 Real.sin Real.cos ![u, v]) = 0 := by
    rw [minkowski31Inner_def]; simpa using hfr.2 2 3
  rw [isWeightedMinimalAt_iff_weightedMeanCurv_eq_zero h1 h2 h12,
    example1_weightedMeanCurv_symm hu1 hu2, abs_eq_zero]
  have htrig := cos_sq_add_sin_sq u
  linarith

/-- **Errata counterexample for `(s9)`–`(s10)`**: on Example 1 at $(u, v) = (0, 0)$, the true
unweighted mean curvature $H_1^{\mathcal{S}_1}$ equals $+1$ and $\overrightarrow{H^{\mathcal{S}_1}}
= (0, 0, -1, 0)$, whereas the paper's `(s9)`–`(s10)` (without $(-1)^i$) gives $-1$ and
$(0, 0, +1, 0)$. -/
theorem erratum_s9_s10_counterexample :
    meanCurv minkowski31Sign (rotSurface .first 1 1 Real.sin Real.cos)
        (rotNormal1 .first 1 1 Real.sin Real.cos) ![0, 0] = 1 ∧
      meanCurvVec (rotSurface .first 1 1 Real.sin Real.cos)
        (rotNormal1 .first 1 1 Real.sin Real.cos)
        (rotNormal2 .first 1 1 Real.sin Real.cos) ![0, 0] = ![0, 0, -1, 0] := by
  have hreg : IsRotRegularAt .first 1 1 Real.sin Real.cos 0 :=
    example1_regular (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  refine ⟨?_, ?_⟩
  · rw [← rotNormal_first .first 1 1 Real.sin Real.cos, meanCurv_rotNormal_rotSurface hreg,
      rotMeanCurvExpr_eq_of_eq]
    simp only [RotType.sign_first, deriv_sin_at, secondDeriv_sin_at, deriv_cos_at,
      secondDeriv_cos_at, sin_zero, cos_zero]
    norm_num
  · rw [meanCurvVec_rotSurface hreg, rotMeanCurvExpr_eq_of_eq,
      rotNormal_first, rotNormal1_first]
    simp only [RotType.sign_first, deriv_sin_at, secondDeriv_sin_at, deriv_cos_at,
      secondDeriv_cos_at, sin_zero, cos_zero]
    ext i; fin_cases i <;> norm_num

/-- **Errata counterexample for `(ex3)`**: on Example 1 with density $e^{x^2+y^2+z^2-t^2}$
($\lambda = \mu = 1$) at $(u, v) = (0, 0)$, the true weighted mean curvature is $2 \neq 0$,
disproving the paper's `(ex3)` formula $|-1 + \lambda\sin^2 u + \mu\cos^2 u|$ and its claim
that `(ex1)` is weighted minimal for $e^{x^2+y^2+z^2-t^2}$. -/
theorem example1_paper_erratum_counterexample :
    weightedMeanCurv (densityExp (symmDensityLam 1 1))
        (rotSurface .first 1 1 Real.sin Real.cos)
        (rotNormal1 .first 1 1 Real.sin Real.cos)
        (rotNormal2 .first 1 1 Real.sin Real.cos) ![0, 0] = 2 ∧
      ¬ IsWeightedMinimalAt (densityExp (symmDensityLam 1 1))
        (rotSurface .first 1 1 Real.sin Real.cos)
        (rotNormal1 .first 1 1 Real.sin Real.cos)
        (rotNormal2 .first 1 1 Real.sin Real.cos) ![0, 0] := by
  have hu1 : -(π / 4) < (0 : ℝ) := by linarith [Real.pi_pos]
  have hu2 : (0 : ℝ) < π / 4 := by linarith [Real.pi_pos]
  have hfr := isPseudoOrthonormalFrame_rotFrame (v := (0 : ℝ)) (example1_regular hu1 hu2)
  have h1 : minkowski31Inner (rotNormal1 .first 1 1 Real.sin Real.cos ![0, 0])
      (rotNormal1 .first 1 1 Real.sin Real.cos ![0, 0]) = 1 := by
    rw [minkowski31Inner_def]; simpa using hfr.2 2 2
  have h2 : minkowski31Inner (rotNormal2 .first 1 1 Real.sin Real.cos ![0, 0])
      (rotNormal2 .first 1 1 Real.sin Real.cos ![0, 0]) = 1 := by
    rw [minkowski31Inner_def]; simpa using hfr.2 3 3
  have h12 : minkowski31Inner (rotNormal1 .first 1 1 Real.sin Real.cos ![0, 0])
      (rotNormal2 .first 1 1 Real.sin Real.cos ![0, 0]) = 0 := by
    rw [minkowski31Inner_def]; simpa using hfr.2 2 3
  have hval : weightedMeanCurv (densityExp (symmDensityLam 1 1))
      (rotSurface .first 1 1 Real.sin Real.cos)
      (rotNormal1 .first 1 1 Real.sin Real.cos)
      (rotNormal2 .first 1 1 Real.sin Real.cos) ![0, 0] = 2 := by
    rw [example1_weightedMeanCurv_symm hu1 hu2]
    norm_num
  refine ⟨hval, ?_⟩
  rw [isWeightedMinimalAt_iff_weightedMeanCurv_eq_zero h1 h2 h12, hval]
  norm_num

/-! ### Example 2 (`(ex4)`–`(ex6)`) -/

/-- Example 2 regularity on all of $\mathbb{R}^2$ for $\mathcal{S}_2$ with $f(u) = \cosh u$,
$g(u) = \sinh u$, $\alpha = 3$, $\beta = 2$. -/
theorem example2_regular (u : ℝ) :
    IsRotRegularAt .second 3 2 Real.cosh Real.sinh u := by
  refine ⟨by norm_num, by norm_num, Real.contDiff_cosh.contDiffAt, Real.contDiff_sinh.contDiffAt,
    ?_, ?_⟩
  · rw [deriv_cosh_at, deriv_sinh_at]
    have := cosh_sq_sub_sinh_sq u
    linarith
  · have h1 : 1 ≤ cosh u ^ 2 := by nlinarith [Real.one_le_cosh u]
    have h2 : 0 ≤ sinh u ^ 2 := sq_nonneg _
    linarith

/-- **Equation `(ex4)`**: parametrization of the Example 2 surface $\mathcal{S}_2$. -/
theorem example2_param (u v : ℝ) :
    rotSurface .second 3 2 Real.cosh Real.sinh ![u, v] =
      ![cosh u * cos (3 * v), cosh u * sin (3 * v),
        sinh u * sinh (2 * v), sinh u * cosh (2 * v)] := by
  simp [rotSurface_second]

/-- **Equation `(ex5)`**: weighted mean curvature $H_\phi^{\mathcal{S}_2}$ of Example 2. -/
theorem example2_weightedMeanCurv (lam : Fin 4 → ℝ) (u v : ℝ) :
    weightedMeanCurv (densityExp lam) (rotSurface .second 3 2 Real.cosh Real.sinh)
        (rotNormal1 .second 3 2 Real.cosh Real.sinh)
        (rotNormal2 .second 3 2 Real.cosh Real.sinh) ![u, v] =
      (1 / 2 : ℝ) *
        Real.sqrt
          ((2 + (lam 0 + lam 1 + (lam 0 - lam 1) * cos (6 * v)) * cosh u ^ 2 +
              (-lam 2 + lam 3 + (lam 2 + lam 3) * cosh (4 * v)) * sinh u ^ 2) ^ 2 +
            (2 * (lam 0 - lam 1) * sin (6 * v) + 3 * (lam 2 + lam 3) * sinh (4 * v)) ^ 2 *
              cosh u ^ 2 * sinh u ^ 2 / (9 * cosh u ^ 2 + 4 * sinh u ^ 2)) := by
  have hreg := example2_regular u
  rw [weightedMeanCurv_rotSurface hreg, rotWeightedMeanCurvExpr_def]
  simp only [RotType.sign_second, deriv_cosh_at, secondDeriv_cosh_at, deriv_sinh_at,
    secondDeriv_sinh_at]
  have hhyp : cosh u ^ 2 - sinh u ^ 2 = 1 := cosh_sq_sub_sinh_sq u
  have hsp : (-1 * sinh u ^ 2 + cosh u ^ 2 : ℝ) = 1 := by linarith
  have hrad : (3 ^ 2 * cosh u ^ 2 + 1 * (2 ^ 2 * sinh u ^ 2) : ℝ) =
      9 * cosh u ^ 2 + 4 * sinh u ^ 2 := by ring
  have hrad2 : (1 * (3 ^ 2 * cosh u ^ 2) + 2 ^ 2 * sinh u ^ 2 : ℝ) =
      9 * cosh u ^ 2 + 4 * sinh u ^ 2 := by ring
  have hR_pos : 0 < 9 * cosh u ^ 2 + 4 * sinh u ^ 2 := by
    have h1 : 1 ≤ cosh u ^ 2 := by nlinarith [Real.one_le_cosh u]
    have h2 : 0 ≤ sinh u ^ 2 := sq_nonneg _
    linarith
  have hR_ne : 9 * cosh u ^ 2 + 4 * sinh u ^ 2 ≠ 0 := hR_pos.ne'
  rw [hsp, hrad, hrad2, show (4 : ℝ) * (9 * cosh u ^ 2 + 4 * sinh u ^ 2) ^ 2 * 1 ^ 3 =
      (2 * (9 * cosh u ^ 2 + 4 * sinh u ^ 2)) ^ 2 by ring,
    Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith),
    show ∀ x : ℝ, x / (2 * (9 * cosh u ^ 2 + 4 * sinh u ^ 2)) =
      (1 / 2 : ℝ) * (x / (9 * cosh u ^ 2 + 4 * sinh u ^ 2)) from fun x ↦ by
      field_simp [hR_ne]]
  conv_lhs =>
    arg 2
    arg 2
    rw [← Real.sqrt_sq hR_pos.le]
  conv_lhs =>
    arg 2
    rw [← Real.sqrt_div (by positivity)]
  congr 2
  rw [show (2 : ℝ) * (3 * v) = 6 * v by ring, show (2 : ℝ) * (2 * v) = 4 * v by ring]
  have hdiff : sinh u ^ 2 - 1 * cosh u ^ 2 = -1 := by linarith
  have hdiff2 : sinh u ^ 2 - cosh u ^ 2 = -1 := by linarith
  have hR_rhs : cosh u ^ 2 * 3 ^ 2 + sinh u ^ 2 * 2 ^ 2 = 9 * cosh u ^ 2 + 4 * sinh u ^ 2 := by
    ring
  rw [hdiff]
  field_simp [hR_ne]
  rw [hdiff2, hR_rhs]
  ring

/-- **Equation `(ex6)`**: under symmetric density $e^{\lambda(x^2+y^2)+\mu(z^2-t^2)}$, the
weighted mean curvature of Example 2 is $|1 + \lambda\cosh^2 u - \mu\sinh^2 u|$. -/
theorem example2_weightedMeanCurv_symm (lam mu u v : ℝ) :
    weightedMeanCurv (densityExp (symmDensityLam lam mu))
        (rotSurface .second 3 2 Real.cosh Real.sinh)
        (rotNormal1 .second 3 2 Real.cosh Real.sinh)
        (rotNormal2 .second 3 2 Real.cosh Real.sinh) ![u, v] =
      |1 + lam * cosh u ^ 2 - mu * sinh u ^ 2| := by
  have hreg := example2_regular u
  rw [weightedMeanCurv_rotSurface_symm hreg, rotSymmWeightedMeanCurvExpr_def]
  simp only [RotType.sign_second, deriv_cosh_at, secondDeriv_cosh_at, deriv_sinh_at,
    secondDeriv_sinh_at]
  have hhyp : cosh u ^ 2 - sinh u ^ 2 = 1 := cosh_sq_sub_sinh_sq u
  have hsp : (-1 * sinh u ^ 2 + cosh u ^ 2 : ℝ) = 1 := by linarith
  have hR : 0 < 9 * cosh u ^ 2 + 4 * sinh u ^ 2 := by
    have h1 : 1 ≤ cosh u ^ 2 := by nlinarith [Real.one_le_cosh u]
    have h2 : 0 ≤ sinh u ^ 2 := sq_nonneg _
    linarith
  have hrad : (1 * (3 ^ 2 * cosh u ^ 2) + 2 ^ 2 * sinh u ^ 2 : ℝ) =
      9 * cosh u ^ 2 + 4 * sinh u ^ 2 := by ring
  rw [hsp, hrad]
  have hden : 2 * (9 * cosh u ^ 2 + 4 * sinh u ^ 2) * (1 : ℝ) ^ (3 / 2 : ℝ) =
      2 * (9 * cosh u ^ 2 + 4 * sinh u ^ 2) := by norm_num
  rw [hden, show |1 + lam * cosh u ^ 2 - mu * sinh u ^ 2| =
      |-(2 * (9 * cosh u ^ 2 + 4 * sinh u ^ 2) * (1 + lam * cosh u ^ 2 - mu * sinh u ^ 2))| /
        (2 * (9 * cosh u ^ 2 + 4 * sinh u ^ 2)) by
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hR]
    field_simp [hR.ne']]
  congr 1; congr 1
  have hdiff : sinh u ^ 2 - 1 * cosh u ^ 2 = -1 := by linarith
  have hdiff2 : sinh u * sinh u - cosh u * cosh u = -1 := by linarith
  rw [hdiff, hdiff2]
  ring

/-- Example 2 is weighted minimal in $\mathbb{E}_1^4$ with density
$e^{-x^2-y^2-z^2+t^2}$ ($\lambda = \mu = -1$) on all of $\mathbb{R}^2$. -/
theorem example2_weightedMinimal (u v : ℝ) :
    IsWeightedMinimalAt (densityExp (symmDensityLam (-1) (-1)))
      (rotSurface .second 3 2 Real.cosh Real.sinh)
      (rotNormal1 .second 3 2 Real.cosh Real.sinh)
      (rotNormal2 .second 3 2 Real.cosh Real.sinh) ![u, v] := by
  have hreg := example2_regular u
  have hfr := isPseudoOrthonormalFrame_rotFrame (v := v) hreg
  have h1 : minkowski31Inner (rotNormal1 .second 3 2 Real.cosh Real.sinh ![u, v])
      (rotNormal1 .second 3 2 Real.cosh Real.sinh ![u, v]) = 1 := by
    rw [minkowski31Inner_def]; simpa using hfr.2 2 2
  have h2 : minkowski31Inner (rotNormal2 .second 3 2 Real.cosh Real.sinh ![u, v])
      (rotNormal2 .second 3 2 Real.cosh Real.sinh ![u, v]) = 1 := by
    rw [minkowski31Inner_def]; simpa using hfr.2 3 3
  have h12 : minkowski31Inner (rotNormal1 .second 3 2 Real.cosh Real.sinh ![u, v])
      (rotNormal2 .second 3 2 Real.cosh Real.sinh ![u, v]) = 0 := by
    rw [minkowski31Inner_def]; simpa using hfr.2 2 3
  rw [isWeightedMinimalAt_iff_weightedMeanCurv_eq_zero h1 h2 h12,
    example2_weightedMeanCurv_symm, abs_eq_zero]
  have hhyp := cosh_sq_sub_sinh_sq u
  linarith

/-! ### Example 3 (`(ex7)`–`(ex8)`) and Example 4 (`(ex10)`–`(ex11)`) -/

/-- Example 3 regularity on $u \neq 0$ for $\mathcal{S}_1$ with $f(u) = u^3$, $g(u) = 2u^3$,
$\alpha = 1$, $\beta = 2$. -/
theorem example3_regular {u : ℝ} (hu : u ≠ 0) :
    IsRotRegularAt .first 1 2 (fun x : ℝ ↦ 1 * x ^ 3) (fun x : ℝ ↦ 2 * x ^ 3) u := by
  refine ⟨by norm_num, by norm_num,
    ((contDiff_const (c := (1 : ℝ))).mul (contDiff_id.pow 3)).contDiffAt,
    ((contDiff_const (c := (2 : ℝ))).mul (contDiff_id.pow 3)).contDiffAt, ?_, ?_⟩
  · have hu6 : 0 < u ^ 6 := by positivity
    linarith [show (-(1 ^ 2 * (1 * u ^ 3) ^ 2) + 2 ^ 2 * (2 * u ^ 3) ^ 2 : ℝ) = 15 * u ^ 6 by ring]
  · rw [deriv_cube_at, deriv_cube_at]
    have hu4 : 0 < u ^ 4 := by positivity
    linarith [show (- -1 * (3 * 1 * u ^ 2) ^ 2 + (3 * 2 * u ^ 2) ^ 2 : ℝ) = 45 * u ^ 4 by ring]

/-- **Equation `(ex7)`**: parametrization of the Example 3 surface $\mathcal{S}_1$. -/
theorem example3_param (u v : ℝ) :
    rotSurface .first 1 2 (fun x : ℝ ↦ 1 * x ^ 3) (fun x : ℝ ↦ 2 * x ^ 3) ![u, v] =
      ![u ^ 3 * cos v, u ^ 3 * sin v, 2 * u ^ 3 * cosh (2 * v), 2 * u ^ 3 * sinh (2 * v)] := by
  simp [rotSurface_first]

/-- **Equation `(ex8)`**: weighted Gaussian curvature $K_\phi^{\mathcal{S}_1} = -2\delta =
-2(\lambda_1+\lambda_2+\lambda_3-\lambda_4)$ of Example 3, and weighted flatness when
$\lambda_1+\lambda_2+\lambda_3=\lambda_4$. -/
theorem example3_weightedGaussCurv (lam : Fin 4 → ℝ) {u : ℝ} (v : ℝ) (hu : u ≠ 0) :
    weightedGaussCurv (densityExp lam)
        (rotSurface .first 1 2 (fun x : ℝ ↦ 1 * x ^ 3) (fun x : ℝ ↦ 2 * x ^ 3))
        (rotNormal1 .first 1 2 (fun x : ℝ ↦ 1 * x ^ 3) (fun x : ℝ ↦ 2 * x ^ 3))
        (rotNormal2 .first 1 2 (fun x : ℝ ↦ 1 * x ^ 3) (fun x : ℝ ↦ 2 * x ^ 3)) ![u, v] =
      -2 * densityDelta lam := by
  have hreg := example3_regular hu
  rw [weightedGaussCurv_rotSurface hreg, rotWeightedGaussCurvExpr_def]
  simp only [RotType.sign_first, deriv_cube_at, secondDeriv_cube_at]
  have hG_ne : (1 ^ 2 * (1 * u ^ 3) ^ 2 + -1 * (2 ^ 2 * (2 * u ^ 3) ^ 2) : ℝ) ≠ 0 := by
    have : (1 ^ 2 * (1 * u ^ 3) ^ 2 + -1 * (2 ^ 2 * (2 * u ^ 3) ^ 2) : ℝ) = -15 * u ^ 6 := by ring
    rw [this]; positivity
  have hs_ne : (- -1 * (3 * 1 * u ^ 2) ^ 2 + (3 * 2 * u ^ 2) ^ 2 : ℝ) ≠ 0 := by
    have : (- -1 * (3 * 1 * u ^ 2) ^ 2 + (3 * 2 * u ^ 2) ^ 2 : ℝ) = 45 * u ^ 4 := by ring
    rw [this]; positivity
  field_simp [hG_ne, hs_ne]
  ring

theorem example3_weightedFlat {lam : Fin 4 → ℝ} {u : ℝ} (v : ℝ) (hu : u ≠ 0)
    (hdelta : lam 0 + lam 1 + lam 2 = lam 3) :
    IsWeightedFlatAt (densityExp lam)
      (rotSurface .first 1 2 (fun x : ℝ ↦ 1 * x ^ 3) (fun x : ℝ ↦ 2 * x ^ 3))
      (rotNormal1 .first 1 2 (fun x : ℝ ↦ 1 * x ^ 3) (fun x : ℝ ↦ 2 * x ^ 3))
      (rotNormal2 .first 1 2 (fun x : ℝ ↦ 1 * x ^ 3) (fun x : ℝ ↦ 2 * x ^ 3)) ![u, v] := by
  rw [IsWeightedFlatAt_def, example3_weightedGaussCurv lam v hu, densityDelta_def]
  linarith

/-- Example 4 regularity on all of $\mathbb{R}^2$ for $\mathcal{S}_2$ with $f(u) = e^{2u}$,
$g(u) = 3e^{2u}$, $\alpha = 3$, $\beta = 2$. -/
theorem example4_regular (u : ℝ) :
    IsRotRegularAt .second 3 2 (fun x : ℝ ↦ 1 * Real.exp (2 * x))
      (fun x : ℝ ↦ 3 * Real.exp (2 * x)) u := by
  have hexp_cd : ContDiffAt ℝ 2 (fun x : ℝ ↦ Real.exp (2 * x)) u :=
    ((Real.contDiff_exp (n := 2)).comp ((contDiff_const (c := (2 : ℝ))).mul contDiff_id)).contDiffAt
  refine ⟨by norm_num, by norm_num, (contDiffAt_const (c := (1 : ℝ))).mul hexp_cd,
    (contDiffAt_const (c := (3 : ℝ))).mul hexp_cd, ?_, ?_⟩
  · rw [deriv_exp_two_at, deriv_exp_two_at]
    have hexp : 0 < Real.exp (2 * u) ^ 2 := sq_pos_of_pos (Real.exp_pos _)
    linarith [show (-1 * (2 * 1 * Real.exp (2 * u)) ^ 2 + (2 * 3 * Real.exp (2 * u)) ^ 2 : ℝ) =
        32 * Real.exp (2 * u) ^ 2 by ring]
  · have hexp : 0 < Real.exp (2 * u) ^ 2 := sq_pos_of_pos (Real.exp_pos _)
    linarith [show (3 ^ 2 * (1 * Real.exp (2 * u)) ^ 2 + 2 ^ 2 * (3 * Real.exp (2 * u)) ^ 2 : ℝ) =
        45 * Real.exp (2 * u) ^ 2 by ring]

/-- **Equation `(ex10)`**: parametrization of the Example 4 surface $\mathcal{S}_2$. -/
theorem example4_param (u v : ℝ) :
    rotSurface .second 3 2 (fun x : ℝ ↦ 1 * Real.exp (2 * x))
        (fun x : ℝ ↦ 3 * Real.exp (2 * x)) ![u, v] =
      ![Real.exp (2 * u) * cos (3 * v), Real.exp (2 * u) * sin (3 * v),
        3 * Real.exp (2 * u) * sinh (2 * v), 3 * Real.exp (2 * u) * cosh (2 * v)] := by
  simp [rotSurface_second]

/-- **Equation `(ex11)`**: weighted Gaussian curvature $K_\phi^{\mathcal{S}_2} = -2\delta =
-2(\lambda_1+\lambda_2+\lambda_3-\lambda_4)$ of Example 4, and weighted flatness when
$\lambda_1+\lambda_2+\lambda_3=\lambda_4$. -/
theorem example4_weightedGaussCurv (lam : Fin 4 → ℝ) (u v : ℝ) :
    weightedGaussCurv (densityExp lam)
        (rotSurface .second 3 2 (fun x : ℝ ↦ 1 * Real.exp (2 * x))
          (fun x : ℝ ↦ 3 * Real.exp (2 * x)))
        (rotNormal1 .second 3 2 (fun x : ℝ ↦ 1 * Real.exp (2 * x))
          (fun x : ℝ ↦ 3 * Real.exp (2 * x)))
        (rotNormal2 .second 3 2 (fun x : ℝ ↦ 1 * Real.exp (2 * x))
          (fun x : ℝ ↦ 3 * Real.exp (2 * x))) ![u, v] =
      -2 * densityDelta lam := by
  have hreg := example4_regular u
  rw [weightedGaussCurv_rotSurface hreg, rotWeightedGaussCurvExpr_def]
  simp only [RotType.sign_second, deriv_exp_two_at, secondDeriv_exp_two_at]
  have hexp : 0 < Real.exp (2 * u) := Real.exp_pos _
  have hG_ne : (3 ^ 2 * (1 * Real.exp (2 * u)) ^ 2 +
      1 * (2 ^ 2 * (3 * Real.exp (2 * u)) ^ 2) : ℝ) ≠ 0 := by
    have : (3 ^ 2 * (1 * Real.exp (2 * u)) ^ 2 +
        1 * (2 ^ 2 * (3 * Real.exp (2 * u)) ^ 2) : ℝ) = 45 * Real.exp (2 * u) ^ 2 := by ring
    rw [this]; positivity
  have hs_ne : (-1 * (2 * 1 * Real.exp (2 * u)) ^ 2 +
      (2 * 3 * Real.exp (2 * u)) ^ 2 : ℝ) ≠ 0 := by
    have : (-1 * (2 * 1 * Real.exp (2 * u)) ^ 2 +
        (2 * 3 * Real.exp (2 * u)) ^ 2 : ℝ) = 32 * Real.exp (2 * u) ^ 2 := by ring
    rw [this]; positivity
  field_simp [hG_ne, hs_ne]
  ring

theorem example4_weightedFlat {lam : Fin 4 → ℝ} (u v : ℝ)
    (hdelta : lam 0 + lam 1 + lam 2 = lam 3) :
    IsWeightedFlatAt (densityExp lam)
      (rotSurface .second 3 2 (fun x : ℝ ↦ 1 * Real.exp (2 * x))
        (fun x : ℝ ↦ 3 * Real.exp (2 * x)))
      (rotNormal1 .second 3 2 (fun x : ℝ ↦ 1 * Real.exp (2 * x))
        (fun x : ℝ ↦ 3 * Real.exp (2 * x)))
      (rotNormal2 .second 3 2 (fun x : ℝ ↦ 1 * Real.exp (2 * x))
        (fun x : ℝ ↦ 3 * Real.exp (2 * x))) ![u, v] := by
  rw [IsWeightedFlatAt_def, example4_weightedGaussCurv lam u v, densityDelta_def]
  linarith

/-! ### Example 5 (`(ex13)`–`(ex18)`) and Example 6 (`(ex19)`–`(ex21)`) -/

private lemma contDiffAt_tan' {u : ℝ} (hcos : cos u ≠ 0) : ContDiffAt ℝ 2 Real.tan u := by
  have hfn : Real.tan = fun x ↦ sin x / cos x := funext tan_eq_sin_div_cos
  rw [hfn]
  exact ((Real.contDiff_sin.contDiffAt).div (Real.contDiff_cos.contDiffAt) hcos).of_le le_top

/-- Example 5 regularity for $\mathcal{S}_1$ with $f(u) = \tan u$, $g(u) = \sec u$. -/
theorem example5_regular {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β) (hcos : cos u ≠ 0)
    (hrad : 0 < β ^ 2 * (cos u)⁻¹ ^ 2 - α ^ 2 * tan u ^ 2) :
    IsRotRegularAt .first α β Real.tan (fun x ↦ (cos x)⁻¹) u := by
  refine ⟨hα, hβ, contDiffAt_tan' hcos,
    ((Real.contDiff_cos.contDiffAt).inv hcos).of_le le_top, ?_, ?_⟩
  · linarith
  · rw [deriv_tan_at hcos, deriv_sec_at hcos]
    have h1 : 0 < (cos u)⁻¹ ^ 4 := by positivity
    have h2 : 0 ≤ ((cos u)⁻¹ * tan u) ^ 2 := sq_nonneg _
    linarith

/-- **Equation `(ex13)`**: parametrization of the Example 5 surface $\mathcal{S}_1$. -/
theorem example5_param (α β u v : ℝ) :
    rotSurface .first α β Real.tan (fun x ↦ (cos x)⁻¹) ![u, v] =
      ![tan u * cos (α * v), tan u * sin (α * v),
        (cos u)⁻¹ * cosh (β * v), (cos u)⁻¹ * sinh (β * v)] := by
  simp [rotSurface_first]

/-- **Repaired equation `(ex14)`**: weighted mean curvature $H_\phi^{\mathcal{S}_1}$ of Example 5
for general parameters $\alpha, \beta$ and density $e^{\phi}$ (with $+4\tan^2 u - 2(\tan^2 u +
\sec^2 u)$ and $-(\tan^2 u + \sec^2 u)(\alpha^2\tan^2 u\sec u + \beta^2\sec^3 u)\sec^2 u$ inside
the first inner factor due to `(-1)^1 = -1`). -/
theorem example5_weightedMeanCurv (lam : Fin 4 → ℝ) {α β u : ℝ} (v : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hcos : cos u ≠ 0)
    (hrad : 0 < β ^ 2 * (cos u)⁻¹ ^ 2 - α ^ 2 * tan u ^ 2) :
    weightedMeanCurv (densityExp lam) (rotSurface .first α β Real.tan (fun x ↦ (cos x)⁻¹))
        (rotNormal1 .first α β Real.tan (fun x ↦ (cos x)⁻¹))
        (rotNormal2 .first α β Real.tan (fun x ↦ (cos x)⁻¹)) ![u, v] =
      Real.sqrt
        ((((α ^ 2 * tan u ^ 2 - β ^ 2 * (cos u)⁻¹ ^ 2) * (cos u)⁻¹ ^ 3 / 2 *
              ((cos (2 * u) - 3) * (lam 0 + lam 1 + (lam 0 - lam 1) * cos (2 * α * v)) *
                  tan u ^ 2 * (cos u)⁻¹ ^ 2 +
                4 * tan u ^ 2 - 2 * (tan u ^ 2 + (cos u)⁻¹ ^ 2)) +
            (tan u ^ 2 + (cos u)⁻¹ ^ 2) * (α ^ 2 * tan u ^ 2 - β ^ 2 * (cos u)⁻¹ ^ 2) *
              (lam 2 - lam 3 + (lam 2 + lam 3) * cosh (2 * β * v)) * (cos u)⁻¹ ^ 5 -
            (tan u ^ 2 + (cos u)⁻¹ ^ 2) *
              (α ^ 2 * tan u ^ 2 * (cos u)⁻¹ + β ^ 2 * (cos u)⁻¹ ^ 3) * (cos u)⁻¹ ^ 2) ^ 2 +
          (tan u ^ 2 * (cos u)⁻¹ ^ 8 * (β ^ 2 * (cos u)⁻¹ ^ 2 - α ^ 2 * tan u ^ 2) *
              (β * (lam 1 - lam 0) * sin (2 * α * v) +
                α * (lam 2 + lam 3) * sinh (2 * β * v)) ^ 2) *
            (tan u ^ 2 + (cos u)⁻¹ ^ 2) ^ 3) /
          (4 * (tan u ^ 2 + (cos u)⁻¹ ^ 2) ^ 3 *
            (β ^ 2 * (cos u)⁻¹ ^ 2 - α ^ 2 * tan u ^ 2) ^ 2 * (cos u)⁻¹ ^ 6)) := by
  have hreg := example5_regular hα hβ hcos hrad
  rw [weightedMeanCurv_rotSurface hreg, rotWeightedMeanCurvExpr_def]
  simp only [RotType.sign_first, deriv_tan_at hcos, secondDeriv_tan_at hcos,
    deriv_sec_at hcos, secondDeriv_sec_at hcos]
  have hcos2 : cos (2 * u) - 3 = -2 * cos u ^ 2 * (tan u ^ 2 + (cos u)⁻¹ ^ 2) := by
    have htrig := cos_sq_add_sin_sq u
    rw [two_mul, cos_add, tan_eq_sin_div_cos]
    field_simp [hcos]
    linear_combination 1 * htrig
  have hsp : (- -1 * ((cos u)⁻¹ ^ 2) ^ 2 + ((cos u)⁻¹ * tan u) ^ 2 : ℝ) =
      (cos u)⁻¹ ^ 2 * (tan u ^ 2 + (cos u)⁻¹ ^ 2) := by ring
  have hsec_tan : (cos u)⁻¹ ^ 2 - tan u ^ 2 = 1 := by
    rw [tan_eq_sin_div_cos]
    have := cos_sq_add_sin_sq u
    field_simp [hcos]; linarith
  have hR_ne : β ^ 2 * (cos u)⁻¹ ^ 2 - α ^ 2 * tan u ^ 2 ≠ 0 := hrad.ne'
  have hG_ne : α ^ 2 * tan u ^ 2 + -1 * (β ^ 2 * (cos u)⁻¹ ^ 2) ≠ 0 := by linarith
  have hsum_ne : tan u ^ 2 + (cos u)⁻¹ ^ 2 ≠ 0 := by positivity
  rw [hsp, hcos2]
  set S : ℝ := tan u ^ 2 + (cos u)⁻¹ ^ 2
  set R : ℝ := β ^ 2 * (cos u)⁻¹ ^ 2 - α ^ 2 * tan u ^ 2
  have hG_eq : α ^ 2 * tan u ^ 2 + -1 * (β ^ 2 * (cos u)⁻¹ ^ 2) = -R := by dsimp [R]; ring
  have hG_eq2 : α ^ 2 * tan u ^ 2 - β ^ 2 * (cos u)⁻¹ ^ 2 = -R := by dsimp [R]; ring
  have hG_eq3 : -1 * (α ^ 2 * tan u ^ 2) + β ^ 2 * (cos u)⁻¹ ^ 2 = R := by dsimp [R]; ring
  have hlin : α ^ 2 * tan u ^ 2 * (cos u)⁻¹ + β ^ 2 * (cos u)⁻¹ ^ 3 =
      (cos u)⁻¹ * (α ^ 2 * tan u ^ 2 + β ^ 2 * (cos u)⁻¹ ^ 2) := by ring
  have hlin2 : α ^ 2 * tan u * ((cos u)⁻¹ * tan u) + β ^ 2 * (cos u)⁻¹ * (cos u)⁻¹ ^ 2 =
      (cos u)⁻¹ * (α ^ 2 * tan u ^ 2 + β ^ 2 * (cos u)⁻¹ ^ 2) := by ring
  have hsub :
      -2 * cos u ^ 2 * S * (lam 0 + lam 1 + (lam 0 - lam 1) * cos (2 * α * v)) *
          tan u ^ 2 * (cos u)⁻¹ ^ 2 + 4 * tan u ^ 2 - 2 * S =
        -2 * S * ((lam 0 + lam 1 + (lam 0 - lam 1) * cos (2 * α * v)) * tan u ^ 2) - 2 := by
    have hcs : cos u ^ 2 * (cos u)⁻¹ ^ 2 = 1 := by field_simp [hcos]
    have hdiff : (cos u)⁻¹ ^ 2 - tan u ^ 2 = 1 := hsec_tan
    have hS : S = tan u ^ 2 + (cos u)⁻¹ ^ 2 := rfl
    linear_combination
      -2 * S * (lam 0 + lam 1 + (lam 0 - lam 1) * cos (2 * α * v)) * tan u ^ 2 * hcs -
      2 * hdiff - 2 * hS
  have hsp_S : (((cos u)⁻¹ ^ 2) ^ 2 - -1 * ((cos u)⁻¹ * tan u) ^ 2 : ℝ) = (cos u)⁻¹ ^ 2 * S := by
    dsimp [S]; ring
  rw [hG_eq, hG_eq2, hG_eq3, hlin, hlin2, hsub, hsp_S,
    show (2 : ℝ) * (α * v) = 2 * α * v by ring, show (2 : ℝ) * (β * v) = 2 * β * v by ring]
  clear_value S R
  have h2 :
      (cos u)⁻¹ ^ 2 * ((cos u)⁻¹ * ((cos u)⁻¹ ^ 2 + tan u ^ 2)) -
          2 * tan u * (cos u)⁻¹ ^ 2 * ((cos u)⁻¹ * tan u) =
        (cos u)⁻¹ ^ 3 := by
    linear_combination (cos u)⁻¹ ^ 3 * hsec_tan
  rw [h2]
  have hT1 :
      (-R * (-1 * (lam 0 + lam 1 + (lam 0 - lam 1) * cos (2 * α * v)) *
              tan u * ((cos u)⁻¹ * tan u) * ((cos u)⁻¹ ^ 2 * S) +
            -1 * (cos u)⁻¹ ^ 3) +
          ((-1 * (lam 3 - lam 2) + (lam 2 + lam 3) * cosh (2 * β * v)) * -R *
              (cos u)⁻¹ ^ 2 * (cos u)⁻¹ +
            -1 * ((cos u)⁻¹ * (α ^ 2 * tan u ^ 2 + β ^ 2 * (cos u)⁻¹ ^ 2))) *
          ((cos u)⁻¹ ^ 2 * S)) =
      (-R * (cos u)⁻¹ ^ 3 / 2 *
          (-2 * S * ((lam 0 + lam 1 + (lam 0 - lam 1) * cos (2 * α * v)) * tan u ^ 2) - 2) +
        S * -R * (lam 2 - lam 3 + (lam 2 + lam 3) * cosh (2 * β * v)) * (cos u)⁻¹ ^ 5 -
        S * ((cos u)⁻¹ * (α ^ 2 * tan u ^ 2 + β ^ 2 * (cos u)⁻¹ ^ 2)) * (cos u)⁻¹ ^ 2) := by
    ring
  rw [hT1]
  congr 1
  field_simp [hR_ne, hcos, hsum_ne]
  ring

/-- **Equation `(ex15)`**: weighted Gaussian curvature $K_\phi^{\mathcal{S}_1}$ of Example 5. -/
theorem example5_weightedGaussCurv (lam : Fin 4 → ℝ) {α β u : ℝ} (v : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hcos : cos u ≠ 0)
    (hrad : 0 < β ^ 2 * (cos u)⁻¹ ^ 2 - α ^ 2 * tan u ^ 2) :
    weightedGaussCurv (densityExp lam) (rotSurface .first α β Real.tan (fun x ↦ (cos x)⁻¹))
        (rotNormal1 .first α β Real.tan (fun x ↦ (cos x)⁻¹))
        (rotNormal2 .first α β Real.tan (fun x ↦ (cos x)⁻¹)) ![u, v] =
      (α ^ 2 - β ^ 2) * (α ^ 2 * tan u ^ 4 + β ^ 2 * (cos u)⁻¹ ^ 4) /
        ((tan u ^ 2 + (cos u)⁻¹ ^ 2) ^ 2 * (β ^ 2 * (cos u)⁻¹ ^ 2 - α ^ 2 * tan u ^ 2) ^ 2) -
      2 * densityDelta lam := by
  have hreg := example5_regular hα hβ hcos hrad
  rw [weightedGaussCurv_rotSurface hreg, rotWeightedGaussCurvExpr_def]
  simp only [RotType.sign_first, deriv_tan_at hcos, secondDeriv_tan_at hcos,
    deriv_sec_at hcos, secondDeriv_sec_at hcos]
  have hG_ne : α ^ 2 * tan u ^ 2 + -1 * (β ^ 2 * (cos u)⁻¹ ^ 2) ≠ 0 := by linarith
  have hR_ne : β ^ 2 * (cos u)⁻¹ ^ 2 - α ^ 2 * tan u ^ 2 ≠ 0 := hrad.ne'
  have hsp : (- -1 * ((cos u)⁻¹ ^ 2) ^ 2 + ((cos u)⁻¹ * tan u) ^ 2 : ℝ) =
      (cos u)⁻¹ ^ 2 * (tan u ^ 2 + (cos u)⁻¹ ^ 2) := by ring
  have hsum_ne : tan u ^ 2 + (cos u)⁻¹ ^ 2 ≠ 0 := by positivity
  rw [div_sub' (mul_ne_zero (pow_ne_zero 2 hsum_ne) (pow_ne_zero 2 hR_ne)),
    hsp, tan_eq_sin_div_cos]
  field_simp [hG_ne, hR_ne, hcos, hsum_ne]
  rw [show sin u ^ 4 = (sin u ^ 2) ^ 2 by ring, sin_sq_eq]
  ring

/-- **Repaired equation `(ex17)`**: for $\alpha = \beta > 0$ and symmetric density
$e^{\lambda(x^2+y^2)+\mu(z^2-t^2)}$, the weighted mean curvature of Example 5 is
$|(7\lambda - 12\mu + 4(\mu - 2(\lambda - 1))\cos(2u) + \lambda\cos(4u) - 8)\sec u| /
(2\sqrt{2(3 - \cos(2u))^3})$. -/
theorem example5_weightedMeanCurv_symm_eq (lam mu : ℝ) {α u : ℝ} (v : ℝ)
    (hα : 0 < α) (hcos : cos u ≠ 0) :
    weightedMeanCurv (densityExp (symmDensityLam lam mu))
        (rotSurface .first α α Real.tan (fun x ↦ (cos x)⁻¹))
        (rotNormal1 .first α α Real.tan (fun x ↦ (cos x)⁻¹))
        (rotNormal2 .first α α Real.tan (fun x ↦ (cos x)⁻¹)) ![u, v] =
      |(7 * lam - 12 * mu + 4 * (mu - 2 * (lam - 1)) * cos (2 * u) +
            lam * cos (4 * u) - 8) * (cos u)⁻¹| /
        (2 * Real.sqrt (2 * (3 - cos (2 * u)) ^ 3)) := by
  have hsec_tan : (cos u)⁻¹ ^ 2 - tan u ^ 2 = 1 := by
    rw [tan_eq_sin_div_cos]
    have := cos_sq_add_sin_sq u
    field_simp [hcos]; linarith
  have hrad : 0 < α ^ 2 * (cos u)⁻¹ ^ 2 - α ^ 2 * tan u ^ 2 := by
    have : α ^ 2 * (cos u)⁻¹ ^ 2 - α ^ 2 * tan u ^ 2 =
        α ^ 2 * ((cos u)⁻¹ ^ 2 - tan u ^ 2) := by ring
    rw [this, hsec_tan, mul_one]; positivity
  have hreg := example5_regular hα hα hcos hrad
  rw [weightedMeanCurv_rotSurface_symm hreg, rotSymmWeightedMeanCurvExpr_def]
  simp only [RotType.sign_first, deriv_tan_at hcos, secondDeriv_tan_at hcos,
    deriv_sec_at hcos, secondDeriv_sec_at hcos]
  have hcos2 : cos (2 * u) = 2 * cos u ^ 2 - 1 := by
    rw [two_mul, cos_add, ← cos_sq_add_sin_sq u]; ring
  have hcos4 : cos (4 * u) = 2 * cos (2 * u) ^ 2 - 1 := by
    rw [show (4 : ℝ) * u = 2 * u + 2 * u by ring, cos_add, ← cos_sq_add_sin_sq (2 * u)]; ring
  have h3c : 0 < 3 - cos (2 * u) := by linarith [Real.cos_le_one (2 * u)]
  have hsp : (- -1 * ((cos u)⁻¹ ^ 2) ^ 2 + ((cos u)⁻¹ * tan u) ^ 2 : ℝ) =
      (cos u)⁻¹ ^ 2 * ((cos u)⁻¹ ^ 2 + tan u ^ 2) := by ring
  have hst : (cos u)⁻¹ ^ 2 + tan u ^ 2 = (3 - cos (2 * u)) / (2 * cos u ^ 2) := by
    rw [hcos2, tan_eq_sin_div_cos]
    have := cos_sq_add_sin_sq u
    field_simp [hcos]; linarith
  have hrad_eq : (-1 * (α ^ 2 * tan u ^ 2) + α ^ 2 * (cos u)⁻¹ ^ 2 : ℝ) = α ^ 2 := by
    linear_combination α ^ 2 * hsec_tan
  rw [hsp, hst, hrad_eq]
  have hpow : ((cos u)⁻¹ ^ 2 * ((3 - cos (2 * u)) / (2 * cos u ^ 2))) ^ (3 / 2 : ℝ) =
      ((cos u)⁻¹ ^ 2 * ((3 - cos (2 * u)) / (2 * cos u ^ 2))) *
        Real.sqrt ((cos u)⁻¹ ^ 2 * ((3 - cos (2 * u)) / (2 * cos u ^ 2))) := by
    have hpos : 0 ≤ (cos u)⁻¹ ^ 2 * ((3 - cos (2 * u)) / (2 * cos u ^ 2)) := by positivity
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add_of_nonneg hpos (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
    norm_num
  have hsqrt_eq : Real.sqrt ((cos u)⁻¹ ^ 2 * ((3 - cos (2 * u)) / (2 * cos u ^ 2))) =
      Real.sqrt (2 * (3 - cos (2 * u))) / (2 * cos u ^ 2) := by
    rw [show (cos u)⁻¹ ^ 2 * ((3 - cos (2 * u)) / (2 * cos u ^ 2)) =
        (2 * (3 - cos (2 * u))) / (2 * cos u ^ 2) ^ 2 by field_simp [hcos],
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  have hsqrt3 : Real.sqrt (2 * (3 - cos (2 * u)) ^ 3) =
      (3 - cos (2 * u)) * Real.sqrt (2 * (3 - cos (2 * u))) := by
    rw [show 2 * (3 - cos (2 * u)) ^ 3 = (3 - cos (2 * u)) ^ 2 * (2 * (3 - cos (2 * u))) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq h3c.le]
  rw [hpow, hsqrt_eq, hsqrt3]
  have hden_eq :
      2 * α ^ 2 * ((cos u)⁻¹ ^ 2 * ((3 - cos (2 * u)) / (2 * cos u ^ 2)) *
        (Real.sqrt (2 * (3 - cos (2 * u))) / (2 * cos u ^ 2))) =
      (α ^ 2 / (4 * cos u ^ 6)) *
        (2 * ((3 - cos (2 * u)) * Real.sqrt (2 * (3 - cos (2 * u))))) := by
    field_simp [hcos]
    ring
  have hnum_eq :
      ((-1 * (α ^ 2 * tan u * ((cos u)⁻¹ * tan u) + α ^ 2 * (cos u)⁻¹ * (cos u)⁻¹ ^ 2) -
              2 * -1 * mu * (α ^ 2 * tan u ^ 2 + -1 * (α ^ 2 * (cos u)⁻¹ ^ 2)) *
                (cos u)⁻¹ ^ 2 * (cos u)⁻¹) *
            (((cos u)⁻¹ ^ 2) ^ 2 - -1 * ((cos u)⁻¹ * tan u) ^ 2) +
          (α ^ 2 * tan u ^ 2 + -1 * (α ^ 2 * (cos u)⁻¹ ^ 2)) *
            (2 * -1 * lam * (((cos u)⁻¹ ^ 2) ^ 2 - -1 * ((cos u)⁻¹ * tan u) ^ 2) *
                tan u * ((cos u)⁻¹ * tan u) +
              -1 * ((cos u)⁻¹ ^ 2 * ((cos u)⁻¹ * ((3 - cos (2 * u)) / (2 * cos u ^ 2))) -
                2 * tan u * (cos u)⁻¹ ^ 2 * ((cos u)⁻¹ * tan u)))) =
        (α ^ 2 / (4 * cos u ^ 6)) *
          ((7 * lam - 12 * mu + 4 * (mu - 2 * (lam - 1)) * cos (2 * u) +
            lam * cos (4 * u) - 8) * (cos u)⁻¹) := by
    rw [hcos4, hcos2, tan_eq_sin_div_cos]
    field_simp [hα.ne', hcos]
    simp only [sin_sq_eq]
    ring
  rw [hnum_eq, hden_eq, abs_mul,
    abs_of_pos (by positivity : 0 < α ^ 2 / (4 * cos u ^ 6))]
  field_simp [hα.ne', hcos, h3c.ne']

/-- **Evaluation of repaired `(ex17)` at $u = 0$**: for $\alpha = \beta > 0$, the weighted mean
curvature of Example 5 at $u = 0$ is $|\mu|$. -/
theorem example5_weightedMeanCurv_symm_at_zero (lam mu : ℝ) {α : ℝ} (v : ℝ) (hα : 0 < α) :
    weightedMeanCurv (densityExp (symmDensityLam lam mu))
        (rotSurface .first α α Real.tan (fun x ↦ (cos x)⁻¹))
        (rotNormal1 .first α α Real.tan (fun x ↦ (cos x)⁻¹))
        (rotNormal2 .first α α Real.tan (fun x ↦ (cos x)⁻¹)) ![0, v] =
      |mu| := by
  rw [example5_weightedMeanCurv_symm_eq lam mu v hα (by simp)]
  norm_num
  have hlin : 7 * lam - 12 * mu + 4 * (mu - 2 * (lam - 1)) + lam - 8 = -8 * mu := by ring
  have hsqrt : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hlin, hsqrt, abs_mul, show |(-8 : ℝ)| = 8 by norm_num]
  ring

/-- **Equation `(ex18)`**: for $\alpha = \beta > 0$ and symmetric density
$e^{\lambda(x^2+y^2)+\mu(z^2-t^2)}$, the weighted Gaussian curvature of Example 5 is
$-4(\lambda + \mu)$. -/
theorem example5_weightedGaussCurv_symm_eq (lam mu : ℝ) {α u : ℝ} (v : ℝ)
    (hα : 0 < α) (hcos : cos u ≠ 0) :
    weightedGaussCurv (densityExp (symmDensityLam lam mu))
        (rotSurface .first α α Real.tan (fun x ↦ (cos x)⁻¹))
        (rotNormal1 .first α α Real.tan (fun x ↦ (cos x)⁻¹))
        (rotNormal2 .first α α Real.tan (fun x ↦ (cos x)⁻¹)) ![u, v] =
      -4 * (lam + mu) := by
  have hsec_tan : (cos u)⁻¹ ^ 2 - tan u ^ 2 = 1 := by
    rw [tan_eq_sin_div_cos]
    have := cos_sq_add_sin_sq u
    field_simp [hcos]; linarith
  have hrad : 0 < α ^ 2 * (cos u)⁻¹ ^ 2 - α ^ 2 * tan u ^ 2 := by
    have : α ^ 2 * (cos u)⁻¹ ^ 2 - α ^ 2 * tan u ^ 2 =
        α ^ 2 * ((cos u)⁻¹ ^ 2 - tan u ^ 2) := by ring
    rw [this, hsec_tan, mul_one]; positivity
  rw [example5_weightedGaussCurv (symmDensityLam lam mu) v hα hα hcos hrad, densityDelta_def]
  simp only [symmDensityLam_zero, symmDensityLam_one, symmDensityLam_two, symmDensityLam_three,
    sub_self, zero_mul]
  ring

/-- Example 6 regularity for $\mathcal{S}_2$ with $f(u) = \sec u$, $g(u) = \tan u$. -/
theorem example6_regular {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β) (hcos : cos u ≠ 0) :
    IsRotRegularAt .second α β (fun x ↦ (cos x)⁻¹) Real.tan u := by
  refine ⟨hα, hβ, ((Real.contDiff_cos.contDiffAt).inv hcos).of_le le_top,
    contDiffAt_tan' hcos, ?_, ?_⟩
  · rw [deriv_sec_at hcos, deriv_tan_at hcos]
    have hsec_tan : (cos u)⁻¹ ^ 2 - tan u ^ 2 = 1 := by
      rw [tan_eq_sin_div_cos]
      have := cos_sq_add_sin_sq u
      field_simp [hcos]; linarith
    have hid : ((cos u)⁻¹ * tan u) ^ 2 - ((cos u)⁻¹ ^ 2) ^ 2 =
        -((cos u)⁻¹ ^ 2 * ((cos u)⁻¹ ^ 2 - tan u ^ 2)) := by ring
    rw [hid, hsec_tan, mul_one, Left.neg_neg_iff]
    positivity
  · have h1 : 0 < α ^ 2 * (cos u)⁻¹ ^ 2 := by positivity
    have h2 : 0 ≤ β ^ 2 * tan u ^ 2 := by positivity
    linarith

/-- **Equation `(ex19)`**: parametrization of the Example 6 surface $\mathcal{S}_2$. -/
theorem example6_param (α β u v : ℝ) :
    rotSurface .second α β (fun x ↦ (cos x)⁻¹) Real.tan ![u, v] =
      ![(cos u)⁻¹ * cos (α * v), (cos u)⁻¹ * sin (α * v),
        tan u * sinh (β * v), tan u * cosh (β * v)] := by
  simp [rotSurface_second]

/-- **Equation `(exy1)`**: weighted mean curvature $H_\phi^{\mathcal{S}_2}$ of Example 6 for
general parameters $\alpha, \beta$ and density $e^\phi$. -/
theorem example6_weightedMeanCurv (lam : Fin 4 → ℝ) {α β u : ℝ} (v : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hcos : cos u ≠ 0) :
    weightedMeanCurv (densityExp lam) (rotSurface .second α β (fun x ↦ (cos x)⁻¹) Real.tan)
        (rotNormal1 .second α β (fun x ↦ (cos x)⁻¹) Real.tan)
        (rotNormal2 .second α β (fun x ↦ (cos x)⁻¹) Real.tan) ![u, v] =
      (1 / 2 : ℝ) *
        Real.sqrt
          ((β * (lam 0 - lam 1) * sin (2 * α * v) +
                α * (lam 2 + lam 3) * sinh (2 * β * v)) ^ 2 *
              sin u ^ 2 /
              (cos u ^ 4 * (α ^ 2 * (cos u)⁻¹ ^ 2 + β ^ 2 * tan u ^ 2)) +
            ((-lam 2 + lam 3) * tan u ^ 2 +
              (lam 0 + lam 1 + (lam 0 - lam 1) * cos (2 * α * v)) * (cos u)⁻¹ ^ 2 +
              (lam 2 + lam 3) * tan u ^ 2 * cosh (2 * β * v) + 2) ^ 2) := by
  have hreg := example6_regular hα hβ hcos
  rw [weightedMeanCurv_rotSurface hreg, rotWeightedMeanCurvExpr_def]
  simp only [RotType.sign_second, deriv_sec_at hcos, secondDeriv_sec_at hcos,
    deriv_tan_at hcos, secondDeriv_tan_at hcos]
  have hsec_tan : (cos u)⁻¹ ^ 2 - tan u ^ 2 = 1 := by
    rw [tan_eq_sin_div_cos]
    have := cos_sq_add_sin_sq u
    field_simp [hcos]; linarith
  have hsp : (-1 * ((cos u)⁻¹ * tan u) ^ 2 + ((cos u)⁻¹ ^ 2) ^ 2 : ℝ) = (cos u)⁻¹ ^ 2 := by
    linear_combination (cos u)⁻¹ ^ 2 * hsec_tan
  have hG_pos : 0 < α ^ 2 * (cos u)⁻¹ ^ 2 + β ^ 2 * tan u ^ 2 := by
    have h1 : 0 < α ^ 2 * (cos u)⁻¹ ^ 2 := by positivity
    have h2 : 0 ≤ β ^ 2 * tan u ^ 2 := by positivity
    linarith
  have hG_ne : α ^ 2 * (cos u)⁻¹ ^ 2 + β ^ 2 * tan u ^ 2 ≠ 0 := hG_pos.ne'
  rw [hsp, show (1 / 2 : ℝ) *
      Real.sqrt
        ((β * (lam 0 - lam 1) * sin (2 * α * v) +
              α * (lam 2 + lam 3) * sinh (2 * β * v)) ^ 2 *
            sin u ^ 2 /
            (cos u ^ 4 * (α ^ 2 * (cos u)⁻¹ ^ 2 + β ^ 2 * tan u ^ 2)) +
          ((-lam 2 + lam 3) * tan u ^ 2 +
            (lam 0 + lam 1 + (lam 0 - lam 1) * cos (2 * α * v)) * (cos u)⁻¹ ^ 2 +
            (lam 2 + lam 3) * tan u ^ 2 * cosh (2 * β * v) + 2) ^ 2) =
      Real.sqrt
        ((1 / 4 : ℝ) *
          ((β * (lam 0 - lam 1) * sin (2 * α * v) +
                α * (lam 2 + lam 3) * sinh (2 * β * v)) ^ 2 *
              sin u ^ 2 /
              (cos u ^ 4 * (α ^ 2 * (cos u)⁻¹ ^ 2 + β ^ 2 * tan u ^ 2)) +
            ((-lam 2 + lam 3) * tan u ^ 2 +
              (lam 0 + lam 1 + (lam 0 - lam 1) * cos (2 * α * v)) * (cos u)⁻¹ ^ 2 +
              (lam 2 + lam 3) * tan u ^ 2 * cosh (2 * β * v) + 2) ^ 2)) by
    rw [Real.sqrt_mul (by norm_num), show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
  congr 1
  rw [tan_eq_sin_div_cos]
  field_simp [hcos, hG_ne]
  simp only [sin_sq_eq]
  ring

/-- **Equation `(exy2)`**: weighted Gaussian curvature $K_\phi^{\mathcal{S}_2}$ of Example 6 for
general parameters $\alpha, \beta$ and density $e^\phi$. -/
theorem example6_weightedGaussCurv (lam : Fin 4 → ℝ) {α β u : ℝ} (v : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hcos : cos u ≠ 0) :
    weightedGaussCurv (densityExp lam) (rotSurface .second α β (fun x ↦ (cos x)⁻¹) Real.tan)
        (rotNormal1 .second α β (fun x ↦ (cos x)⁻¹) Real.tan)
        (rotNormal2 .second α β (fun x ↦ (cos x)⁻¹) Real.tan) ![u, v] =
      (4 * (α ^ 2 + β ^ 2) * (α ^ 2 + β ^ 2 * sin u ^ 4) -
          2 * densityDelta lam * (2 * α ^ 2 + β ^ 2 * (1 - cos (2 * u))) ^ 2) /
        (2 * α ^ 2 + β ^ 2 * (1 - cos (2 * u))) ^ 2 := by
  have hreg := example6_regular hα hβ hcos
  rw [weightedGaussCurv_rotSurface hreg, rotWeightedGaussCurvExpr_def]
  simp only [RotType.sign_second, deriv_sec_at hcos, secondDeriv_sec_at hcos,
    deriv_tan_at hcos, secondDeriv_tan_at hcos]
  have hsec_tan : (cos u)⁻¹ ^ 2 - tan u ^ 2 = 1 := by
    rw [tan_eq_sin_div_cos]
    have := cos_sq_add_sin_sq u
    field_simp [hcos]; linarith
  have hcos2 : 1 - cos (2 * u) = 2 * sin u ^ 2 := by
    rw [two_mul, cos_add, ← cos_sq_add_sin_sq u]; ring
  have hsp : (-1 * ((cos u)⁻¹ * tan u) ^ 2 + ((cos u)⁻¹ ^ 2) ^ 2 : ℝ) = (cos u)⁻¹ ^ 2 := by
    linear_combination (cos u)⁻¹ ^ 2 * hsec_tan
  have hG_pos : 0 < α ^ 2 * (cos u)⁻¹ ^ 2 + β ^ 2 * tan u ^ 2 := by
    have h1 : 0 < α ^ 2 * (cos u)⁻¹ ^ 2 := by positivity
    have h2 : 0 ≤ β ^ 2 * tan u ^ 2 := by positivity
    linarith
  have hden2 : 0 < 2 * α ^ 2 + β ^ 2 * (1 - cos (2 * u)) := by
    rw [hcos2]; positivity
  rw [hsp, hcos2, tan_eq_sin_div_cos]
  field_simp [hcos, hG_pos.ne', hden2.ne']
  rw [show sin u ^ 4 = (sin u ^ 2) ^ 2 by ring, sin_sq_eq]
  ring

/-- **Equation `(ex20)`**: for $\alpha = \beta > 0$ and symmetric density
$e^{\lambda(x^2+y^2)+\mu(z^2-t^2)}$, the weighted mean curvature of Example 6 is
$|(\mu + 1)\cos(2u) + 2\lambda - \mu + 1| / (2\cos^2 u)$. -/
theorem example6_weightedMeanCurv_symm_eq (lam mu : ℝ) {α u : ℝ} (v : ℝ)
    (hα : 0 < α) (hcos : cos u ≠ 0) :
    weightedMeanCurv (densityExp (symmDensityLam lam mu))
        (rotSurface .second α α (fun x ↦ (cos x)⁻¹) Real.tan)
        (rotNormal1 .second α α (fun x ↦ (cos x)⁻¹) Real.tan)
        (rotNormal2 .second α α (fun x ↦ (cos x)⁻¹) Real.tan) ![u, v] =
      |(mu + 1) * cos (2 * u) + 2 * lam - mu + 1| / (2 * cos u ^ 2) := by
  rw [example6_weightedMeanCurv (symmDensityLam lam mu) v hα hα hcos]
  simp only [symmDensityLam_zero, symmDensityLam_one, symmDensityLam_two, symmDensityLam_three,
    sub_self, add_neg_cancel, zero_mul, mul_zero, zero_pow two_ne_zero, zero_div, add_zero,
    zero_add]
  have hcos2 : cos (2 * u) = 2 * cos u ^ 2 - 1 := by
    rw [two_mul, cos_add, ← cos_sq_add_sin_sq u]; ring
  have hinner :
      (-mu + -mu) * tan u ^ 2 + (lam + lam) * (cos u)⁻¹ ^ 2 + 2 =
      ((mu + 1) * cos (2 * u) + 2 * lam - mu + 1) / cos u ^ 2 := by
    rw [hcos2, tan_eq_sin_div_cos]
    field_simp [hcos]
    simp only [sin_sq_eq]
    ring
  rw [hinner, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (sq_pos_of_ne_zero hcos)]
  ring

/-- **Equation `(ex21)`**: for $\alpha = \beta > 0$ and symmetric density
$e^{\lambda(x^2+y^2)+\mu(z^2-t^2)}$, the weighted Gaussian curvature of Example 6 is
$(4(6(\lambda + \mu) - 1)\cos(2u) + (1 - 2(\lambda + \mu))\cos(4u) - 38(\lambda + \mu) + 11) /
(\cos(2u) - 3)^2$. -/
theorem example6_weightedGaussCurv_symm_eq (lam mu : ℝ) {α u : ℝ} (v : ℝ)
    (hα : 0 < α) (hcos : cos u ≠ 0) :
    weightedGaussCurv (densityExp (symmDensityLam lam mu))
        (rotSurface .second α α (fun x ↦ (cos x)⁻¹) Real.tan)
        (rotNormal1 .second α α (fun x ↦ (cos x)⁻¹) Real.tan)
        (rotNormal2 .second α α (fun x ↦ (cos x)⁻¹) Real.tan) ![u, v] =
      (4 * (6 * (lam + mu) - 1) * cos (2 * u) +
          (1 - 2 * (lam + mu)) * cos (4 * u) - 38 * (lam + mu) + 11) /
        (cos (2 * u) - 3) ^ 2 := by
  rw [example6_weightedGaussCurv (symmDensityLam lam mu) v hα hα hcos, densityDelta_def]
  simp only [symmDensityLam_zero, symmDensityLam_one, symmDensityLam_two, symmDensityLam_three]
  have hcos2 : cos (2 * u) = 2 * cos u ^ 2 - 1 := by
    rw [two_mul, cos_add, ← cos_sq_add_sin_sq u]; ring
  have hcos4 : cos (4 * u) = 2 * cos (2 * u) ^ 2 - 1 := by
    rw [show (4 : ℝ) * u = 2 * u + 2 * u by ring, cos_add, ← cos_sq_add_sin_sq (2 * u)]; ring
  have hden1 : 2 * α ^ 2 + α ^ 2 * (1 - cos (2 * u)) = α ^ 2 * (3 - cos (2 * u)) := by ring
  have h3c : cos (2 * u) - 3 ≠ 0 := by linarith [Real.cos_le_one (2 * u)]
  rw [hden1, hcos4, hcos2]
  field_simp [hα.ne', h3c]
  rw [show sin u ^ 4 = (sin u ^ 2) ^ 2 by ring, sin_sq_eq]
  ring

/-! ### Additional Errata Counterexamples for Constant-Profile Theorems 2 and 3 -/

/-- **Errata counterexample for `(s18)`–`(s24)` (Theorem 2)**: on the regular $\mathcal{S}_1$
surface with $\alpha = \beta = 1$, $f(u) = 1$, $g(u) = 2u$, and density $e^{x^2+y^2+z^2-t^2}$
($\lambda = \mu = 1$) at $(u, v) = (1, 0)$, the true weighted mean curvature equals $5/6$ and the
repaired parametrization `rotWeightedMeanCurvParamConstF` recovers `![1, 0, 2, 0]`, whereas the
paper's `(s18)` yields $7/6$ and its `(s21)` yields an imaginary radical $\sqrt{-2}$. -/
theorem erratum_s18_s24_counterexample :
    IsRotRegularAt .first 1 1 (fun _ ↦ 1) (fun x ↦ 2 * x) 1 ∧
      weightedMeanCurv (densityExp (symmDensityLam 1 1))
          (rotSurface .first 1 1 (fun _ ↦ 1) (fun x ↦ 2 * x))
          (rotNormal1 .first 1 1 (fun _ ↦ 1) (fun x ↦ 2 * x))
          (rotNormal2 .first 1 1 (fun _ ↦ 1) (fun x ↦ 2 * x)) ![1, 0] = 5 / 6 ∧
      rotWeightedMeanCurvParamConstF .first false 1 1 1 1 1 (5 / 6) 0 = ![1, 0, 2, 0] := by
  have hderiv : deriv (fun x : ℝ ↦ 2 * x) 1 = 2 := by
    have h : HasDerivAt (fun x : ℝ ↦ 2 * x) (2 * 1) 1 := (hasDerivAt_id' 1).const_mul 2
    simp [h.deriv]
  have hreg : IsRotRegularAt .first 1 1 (fun _ ↦ 1) (fun x ↦ 2 * x) 1 := by
    refine ⟨by norm_num, by norm_num, contDiff_const.contDiffAt,
      (contDiff_const.mul contDiff_id).contDiffAt, ?_, ?_⟩
    · norm_num
    · rw [deriv_const', hderiv]; norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hreg, ?_, ?_⟩
  · rw [weightedMeanCurv_rotSurface_const_fst hreg, rotSymmWeightedMeanCurvConstFExpr_def]
    simp only [RotType.sign_first]
    norm_num
  · rw [rotWeightedMeanCurvParamConstF_def]
    simp only [rotSurface_first, RotType.sign_first, Bool.false_eq_true, ↓reduceIte]
    have hnum : (1 : ℝ) * (1 + 2 * -1 * (5 / 6) * 1 + 2 * 1 ^ 2 * 1) = 4 / 3 := by norm_num
    have hden : (-2 : ℝ) * (5 / 6 + -1 * 1 * 1) = 1 / 3 := by norm_num
    rw [hnum, hden, ← Real.sqrt_div (by norm_num),
      show (4 / 3 : ℝ) / (1 / 3) = 4 by norm_num, hsqrt4]
    ext i; fin_cases i <;> norm_num

/-- **Errata counterexample for `(s25)`–`(s29)` (Theorem 3)**: on the regular $\mathcal{S}_1$
surface with $\alpha = \beta = 1$, $f(u) = u$, $g(u) = -2$, and density
$e^{x^2+y^2-(z^2-t^2)}$ ($\lambda = 1, \mu = -1$) at $(u, v) = (1, 0)$, the true weighted mean
curvature equals $5/3$ and the repaired parametrization `rotWeightedMeanCurvParamConstG` recovers
`![1, 0, -2, 0]`, whereas the paper's `(s25)` yields $7/3$ and its `(s29)` yields
$f(1) = \sqrt{7} \neq 1$. -/
theorem erratum_s25_s29_counterexample :
    IsRotRegularAt .first 1 1 id (fun _ ↦ -2) 1 ∧
      weightedMeanCurv (densityExp (symmDensityLam 1 (-1)))
          (rotSurface .first 1 1 id (fun _ ↦ -2))
          (rotNormal1 .first 1 1 id (fun _ ↦ -2))
          (rotNormal2 .first 1 1 id (fun _ ↦ -2)) ![1, 0] = 5 / 3 ∧
      rotWeightedMeanCurvParamConstG false 1 (-1) 1 1 (-2) (5 / 3) 0 = ![1, 0, -2, 0] := by
  have hreg : IsRotRegularAt .first 1 1 id (fun _ ↦ -2) 1 := by
    refine ⟨by norm_num, by norm_num, contDiff_id.contDiffAt, contDiff_const.contDiffAt, ?_, ?_⟩
    · simp only [id_eq]; norm_num
    · simp only [deriv_const']; norm_num
  refine ⟨hreg, ?_, ?_⟩
  · rw [weightedMeanCurv_rotSurface1_const_snd hreg, rotSymmWeightedMeanCurvConstGFirstExpr_def]
    simp only [id_eq]
    norm_num
  · rw [rotWeightedMeanCurvParamConstG_def]
    simp only [rotSurface_first, Bool.false_eq_true, ↓reduceIte]
    have hnum : (-2 : ℝ) * (1 - 2 * (5 / 3) * (-2) + 2 * (-2) ^ 2 * (-1)) = 2 / 3 := by norm_num
    have hden : (2 : ℝ) * (-(5 / 3) + (-2) * (-1)) = 2 / 3 := by norm_num
    rw [hnum, hden, div_self (Real.sqrt_ne_zero'.mpr (by norm_num))]
    ext i; fin_cases i <;> norm_num

end

end Papers.arxiv_2305_18237

