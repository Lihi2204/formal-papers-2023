module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Phillips, Charles Matthews,
   Benedict Leimkuhler, "Numerical Methods with Coordinate Transforms for Efficient Brownian
   Dynamics Simulations", arXiv:2307.02913, https://arxiv.org/abs/2307.02913. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2307_02913.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Concrete One-Dimensional and Multivariate Brownian Dynamics Examples

Formalizes, under standard Lean axioms, the concrete examples from Sections 5 and 6 of Dominic
Phillips, Charles Matthews, and Benedict Leimkuhler, *Numerics with Coordinate Transforms for
Efficient Brownian Dynamics Simulations* (`arXiv:2307.02913`, 2023).

## Main declarations

* `section5Potential`, `section5Diffusion`, `section5Lamperti`, `section5LampertiInv`:
  1D potential, diffusion $1 + |x|$, closed-form Lamperti map/inverse, and effective potentials.
* `stokesEinsteinScalar`, `stokesEinsteinTensor`: $n$-dimensional Stokes–Einstein tensor,
  time-rescaling generator reduction, and anisotropic `mvCombinedMatrix` factorization.
* `quadrupleWellPotential`, `moroCardinScalar`, `moroCardinTensor`: 2D quadruple-well
  potential, Moro–Cardin diffusion tensor ($A = 5, \sigma = 3/10$), and time-rescaling identities.

## Source correspondence

* Section 5 (`sec:NumericalExp1D`, `main.tex` L473–490): `section5Potential`, `section5Diffusion`,
  `section5Lamperti`, `section5LampertiInv`, `bdLampertiPotential1D_section5`,
  `timeRescaledPotential1D_section5`.
* Section 6 (`sec:MultivariateExperiments`, `main.tex` L855–873): `stokesEinsteinScalar`,
  `stokesEinsteinTensor`, `timeRescaledPotential_stokesEinstein`,
  `anisotropicStokesEinstein_eq_mvCombinedMatrix`, `quadrupleWellPotential`, `moroCardinScalar`,
  `moroCardinTensor`, `mvTimeRescaledPotential_moroCardin`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

namespace Papers.arxiv_2307_02913

/-! ### 1. Section 5 One-Dimensional Unbounded-Diffusion Example -/

section Section5Example

/-- One-dimensional metastable benchmark potential $V(x) = \frac{x^2}{2} + \sin(1 + 3x)$. -/
noncomputable def section5Potential (x : ℝ) : ℝ := x ^ 2 / 2 + Real.sin (1 + 3 * x)

lemma section5Potential_def :
    section5Potential = fun x ↦ x ^ 2 / 2 + Real.sin (1 + 3 * x) := by rfl

@[simp, grind =] lemma section5Potential_apply (x : ℝ) :
    section5Potential x = x ^ 2 / 2 + Real.sin (1 + 3 * x) := by rfl

/-- `section5Potential` is $C^2(\mathbb{R})$. -/
theorem contDiff_section5Potential : ContDiff ℝ 2 section5Potential := by
  rw [section5Potential_def]; exact ((contDiff_id.pow 2).div_const 2).add
    (Real.contDiff_sin.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))

/-- Pointwise derivative of `section5Potential`: $V'(x) = x + 3\cos(1 + 3x)$. -/
theorem hasDerivAt_section5Potential (x : ℝ) :
    HasDerivAt section5Potential (x + 3 * Real.cos (1 + 3 * x)) x := by
  rw [section5Potential_def]
  have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) x x := by
    refine ((hasDerivAt_pow 2 x).div_const 2).congr_deriv ?_; ring
  have harg : HasDerivAt (fun z : ℝ ↦ (1 : ℝ) + 3 * z) 3 x := by
    refine (((hasDerivAt_id x).const_mul 3).const_add 1).congr_deriv ?_; ring
  have h2 : HasDerivAt (fun z ↦ Real.sin (1 + 3 * z)) (3 * Real.cos (1 + 3 * x)) x := by
    refine ((Real.hasDerivAt_sin (1 + 3 * x)).comp x harg).congr_deriv ?_; ring
  exact h1.add h2

/-- Piecewise-linear unbounded diffusion coefficient $D(x) = 1 + |x|$. -/
def section5Diffusion (x : ℝ) : ℝ := 1 + |x|
lemma section5Diffusion_def : section5Diffusion = fun x ↦ 1 + |x| := by rfl
@[simp, grind =] lemma section5Diffusion_apply (x : ℝ) : section5Diffusion x = 1 + |x| := by rfl

/-- Lower bound $1 \le D(x)$ for `section5Diffusion`. -/
theorem one_le_section5Diffusion (x : ℝ) : 1 ≤ section5Diffusion x := by
  rw [section5Diffusion_apply]; linarith [abs_nonneg x]

/-- Strict positivity $0 < D(x)$ for `section5Diffusion`. -/
theorem section5Diffusion_pos (x : ℝ) : 0 < section5Diffusion x :=
  lt_of_lt_of_le zero_lt_one (one_le_section5Diffusion x)

/-- Continuity of `section5Diffusion` on $\mathbb{R}$. -/
theorem continuous_section5Diffusion : Continuous section5Diffusion := by
  rw [section5Diffusion_def]; fun_prop

/-- Closed-form Lamperti map $y(x) = 2\,\mathrm{sgn}(x)(\sqrt{1 + |x|} - 1)$ at $x_0 = 0$. -/
noncomputable def section5Lamperti (x : ℝ) : ℝ := 2 * Real.sign x * (Real.sqrt (1 + |x|) - 1)

lemma section5Lamperti_def :
    section5Lamperti = fun x ↦ 2 * Real.sign x * (Real.sqrt (1 + |x|) - 1) := by rfl

@[simp, grind =] lemma section5Lamperti_apply (x : ℝ) :
    section5Lamperti x = 2 * Real.sign x * (Real.sqrt (1 + |x|) - 1) := by rfl

lemma section5Lamperti_zero : section5Lamperti 0 = 0 := by simp [section5Lamperti_apply]

/-- Piecewise branch representation of `section5Lamperti` separating $x \ge 0$ and $x < 0$. -/
theorem section5Lamperti_eq_ite (x : ℝ) :
    section5Lamperti x =
      if 0 ≤ x then 2 * (Real.sqrt (1 + x) - 1) else -2 * (Real.sqrt (1 - x) - 1) := by
  rw [section5Lamperti_apply]
  obtain hx | rfl | hx := lt_trichotomy x 0
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx.not_ge), Real.sign_of_neg hx,
      abs_of_neg hx, ← sub_eq_add_neg]; ring
  · simp
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx.le h), Real.sign_of_pos hx, abs_of_pos hx]; ring

/-- Closed-form inverse Lamperti map $x(y) = \frac{y}{4}(|y| + 4)$ for $D(x) = 1 + |x|$. -/
noncomputable def section5LampertiInv (y : ℝ) : ℝ := y / 4 * (|y| + 4)
lemma section5LampertiInv_def : section5LampertiInv = fun y ↦ y / 4 * (|y| + 4) := by rfl
@[simp, grind =] lemma section5LampertiInv_apply (y : ℝ) :
    section5LampertiInv y = y / 4 * (|y| + 4) := by rfl
lemma section5LampertiInv_zero : section5LampertiInv 0 = 0 := by simp [section5LampertiInv_apply]

/-- Exact value of `section5Diffusion (section5LampertiInv y)` in the Lamperti potential. -/
theorem section5Diffusion_section5LampertiInv (y : ℝ) :
    section5Diffusion (section5LampertiInv y) = 1 + |y| + y ^ 2 / 4 := by
  rw [section5Diffusion_apply, section5LampertiInv_apply, abs_mul, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by positivity : 0 < |y| + 4)]
  nlinarith [sq_abs y]

private lemma sqrt_inv_eq_rpow (d : ℝ) (hd : 0 < d) : 1 / Real.sqrt d = d ^ (-(1 / 2 : ℝ)) := by
  rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hd.le]

private lemma hasDerivAt_lampertiR {z : ℝ} (hz : -1 < z) :
    HasDerivAt (fun u : ℝ ↦ 2 * (Real.sqrt (1 + u) - 1)) (1 / Real.sqrt (1 + z)) z := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 z := by simpa using (hasDerivAt_id z).const_add 1
  exact (((h1.sqrt (by linarith)).sub_const 1).const_mul 2).congr_deriv (by ring)

private lemma hasDerivAt_lampertiL {z : ℝ} (hz : z < 1) :
    HasDerivAt (fun u : ℝ ↦ -2 * (Real.sqrt (1 - u) - 1)) (1 / Real.sqrt (1 - z)) z := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) z := by simpa using (hasDerivAt_id z).const_sub 1
  exact (((h1.sqrt (by linarith)).sub_const 1).const_mul (-2)).congr_deriv (by ring)

/-- Everywhere differentiability of `section5Lamperti` on $\mathbb{R}$ (including $x = 0$) with
derivative $y'(x) = (1 + |x|)^{-1/2}$. -/
theorem hasDerivAt_section5Lamperti (x : ℝ) :
    HasDerivAt section5Lamperti ((section5Diffusion x) ^ (-(1 / 2 : ℝ))) x := by
  have hEqR : Set.EqOn section5Lamperti (fun u ↦ 2 * (Real.sqrt (1 + u) - 1)) (Set.Ici 0) :=
    fun z hz ↦ by
      have hz' : 0 ≤ z := hz
      rw [section5Lamperti_eq_ite, ite_eq_left_iff.mpr (fun h ↦ absurd hz' h)]
  have hEqL : Set.EqOn section5Lamperti (fun u ↦ -2 * (Real.sqrt (1 - u) - 1)) (Set.Iic 0) :=
    fun z hz ↦ by
      rcases eq_or_lt_of_le hz with rfl | hlt
      · simp
      · rw [section5Lamperti_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.not_ge)]
  obtain hx | rfl | hx := lt_trichotomy x 0
  · have h' := hasDerivAt_lampertiL (by linarith : x < 1)
    rw [sqrt_inv_eq_rpow _ (by linarith),
      show 1 - x = section5Diffusion x by rw [section5Diffusion_apply, abs_of_neg hx]; ring] at h'
    exact h'.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx) fun z h ↦ hEqL h.le)
  · have hR0 : HasDerivWithinAt (fun u : ℝ ↦ 2 * (Real.sqrt (1 + u) - 1)) 1 (Set.Ici 0) 0 := by
      simpa using (hasDerivAt_lampertiR (by norm_num : (-1 : ℝ) < 0)).hasDerivWithinAt
    have hL0 : HasDerivWithinAt (fun u : ℝ ↦ -2 * (Real.sqrt (1 - u) - 1)) 1 (Set.Iic 0) 0 := by
      simpa using (hasDerivAt_lampertiL (by norm_num : (0 : ℝ) < 1)).hasDerivWithinAt
    have huniv : Set.Ici (0 : ℝ) ∪ Set.Iic 0 = Set.univ := Set.Ici_union_Iic
    simpa [section5Diffusion_apply] using hasDerivWithinAt_univ.mp
      (huniv ▸ (hR0.congr hEqR (hEqR Set.self_mem_Ici)).union
        (hL0.congr hEqL (hEqL Set.self_mem_Iic)))
  · have h' := hasDerivAt_lampertiR (by linarith : (-1 : ℝ) < x)
    rw [sqrt_inv_eq_rpow _ (by linarith),
      show 1 + x = section5Diffusion x by rw [section5Diffusion_apply, abs_of_pos hx]] at h'
    exact h'.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun z h ↦ hEqR h.le)

/-- Exact FTC identification `bdLampertiMap1D section5Diffusion 0 x = section5Lamperti x`. -/
theorem bdLampertiMap1D_section5 (x : ℝ) :
    bdLampertiMap1D section5Diffusion 0 x = section5Lamperti x := by
  rw [bdLampertiMap1D_apply, ProbabilityTheory.lampertiTransform_apply]
  have hint : (fun u ↦ (Real.sqrt (section5Diffusion u))⁻¹) =
      fun u ↦ (section5Diffusion u) ^ (-(1 / 2 : ℝ)) := by
    ext u; simpa [one_div] using sqrt_inv_eq_rpow (section5Diffusion u) (section5Diffusion_pos u)
  have hcont : Continuous (fun u ↦ (Real.sqrt (section5Diffusion u))⁻¹) :=
    (continuous_section5Diffusion.sqrt).inv₀
      fun u ↦ (Real.sqrt_pos.mpr (section5Diffusion_pos u)).ne'
  rw [hint, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_section5Lamperti u) (hint ▸ hcont.intervalIntegrable 0 x),
    section5Lamperti_zero, sub_zero]

/-- Pointwise derivative of `bdLampertiMap1D section5Diffusion 0` on $\mathbb{R}$. -/
theorem hasDerivAt_bdLampertiMap1D_section5 (x : ℝ) :
    HasDerivAt (bdLampertiMap1D section5Diffusion 0) ((section5Diffusion x) ^ (-(1 / 2 : ℝ))) x :=
  (hasDerivAt_section5Lamperti x).congr_of_eventuallyEq
    (Filter.Eventually.of_forall bdLampertiMap1D_section5)

/-- Left-inverse identity `section5LampertiInv (section5Lamperti x) = x`. -/
theorem section5LampertiInv_comp_section5Lamperti (x : ℝ) :
    section5LampertiInv (section5Lamperti x) = x := by
  rw [section5LampertiInv_apply, section5Lamperti_eq_ite]
  split_ifs with hx
  · have h1 : 1 ≤ Real.sqrt (1 + x) := Real.one_le_sqrt.mpr (by linarith)
    rw [abs_of_nonneg (by linarith)]; nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 + x)]
  · have h1 : 1 ≤ Real.sqrt (1 - x) := Real.one_le_sqrt.mpr (by linarith)
    rw [abs_of_nonpos (by linarith)]; nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 - x)]

/-- Right-inverse identity `section5Lamperti (section5LampertiInv y) = y`. -/
theorem section5Lamperti_comp_section5LampertiInv (y : ℝ) :
    section5Lamperti (section5LampertiInv y) = y := by
  have hdiff := section5Diffusion_section5LampertiInv y
  rw [section5Diffusion_apply] at hdiff
  have hsq : 1 + |section5LampertiInv y| = (1 + |y| / 2) ^ 2 := by
    rw [hdiff]; nlinarith [sq_abs y]
  rw [section5Lamperti_apply, hsq, Real.sqrt_sq (by positivity)]
  obtain hy | rfl | hy := lt_trichotomy y 0
  · have hx : section5LampertiInv y < 0 := by
      rw [section5LampertiInv_apply]; nlinarith [abs_nonneg y]
    rw [Real.sign_of_neg hx, abs_of_neg hy]; ring
  · simp
  · have hx : 0 < section5LampertiInv y := by rw [section5LampertiInv_apply]; positivity
    rw [Real.sign_of_pos hx, abs_of_pos hy]; ring

/-- Identification `bdLampertiInv1D section5Diffusion 0 y = section5LampertiInv y`. -/
theorem bdLampertiInv1D_section5 (y : ℝ) :
    bdLampertiInv1D section5Diffusion 0 y = section5LampertiInv y := by
  rw [bdLampertiInv1D_apply, ProbabilityTheory.lampertiInv_apply,
    show ProbabilityTheory.lampertiTransform (fun z ↦ Real.sqrt (section5Diffusion z)) 0 =
      section5Lamperti from
      funext fun z ↦ by rw [← bdLampertiMap1D_apply, bdLampertiMap1D_section5]]
  exact congrFun (Function.invFun_eq_of_injective_of_rightInverse
    (Function.LeftInverse.injective section5LampertiInv_comp_section5Lamperti)
    section5Lamperti_comp_section5LampertiInv) y

/-- Closed-form Lamperti effective potential for $D(x) = 1 + |x|$ and `section5Potential`. -/
theorem bdLampertiPotential1D_section5 (kT y : ℝ) :
    bdLampertiPotential1D section5Diffusion section5Potential kT 0 y =
      section5Potential (y / 4 * (|y| + 4)) - (kT / 2) * Real.log |1 + |y| + y ^ 2 / 4| := by
  have habs : |1 + |y| + y ^ 2 / 4| = 1 + |y| + y ^ 2 / 4 := abs_of_pos (by positivity)
  rw [bdLampertiPotential1D_apply, bdLampertiInv1D_section5,
    section5Diffusion_section5LampertiInv, habs, section5LampertiInv_apply]

/-- Unit transformed diffusion $\hat{D}(y) = 1$ under the Lamperti transform for
$D(x) = 1 + |x|$. -/
theorem coordTransformDiffusion1D_section5 (y : ℝ) :
    coordTransformDiffusion1D section5Diffusion (bdLampertiMap1D section5Diffusion 0)
      (bdLampertiInv1D section5Diffusion 0) y = 1 := by
  rw [coordTransformDiffusion1D_apply, (hasDerivAt_bdLampertiMap1D_section5 _).deriv]
  set x := bdLampertiInv1D section5Diffusion 0 y
  have hx : 0 < section5Diffusion x := section5Diffusion_pos x
  rw [← sqrt_inv_eq_rpow _ hx, one_div, inv_pow, Real.sq_sqrt hx.le, mul_inv_cancel₀ hx.ne']

/-- Closed-form time-rescaling effective potential for $g(x) = (1 + |x|)^{-1}$ and
`section5Potential`. -/
theorem timeRescaledPotential1D_section5 (kT x : ℝ) :
    timeRescaledPotential1D section5Potential (fun z ↦ (section5Diffusion z)⁻¹) kT x =
      section5Potential x - kT * Real.log (1 + |x|) := by
  rw [timeRescaledPotential1D_apply, section5Diffusion_apply, Real.log_inv]; ring

/-- Unit transformed diffusion $\hat{D}(x) = 1$ for $g(x) = (1 + |x|)^{-1}$. -/
theorem timeRescaledDiffusion1D_section5 (x : ℝ) :
    timeRescaledDiffusion1D section5Diffusion (fun z ↦ (section5Diffusion z)⁻¹) x = 1 := by
  rw [timeRescaledDiffusion1D_apply, inv_mul_cancel₀ (section5Diffusion_pos x).ne']

end Section5Example

/-! ### 2. Section 6 Stokes–Einstein and Anisotropic Stokes–Einstein Diffusion -/

section StokesEinsteinExample

/-- Scalar Stokes–Einstein diffusion coefficient $D_{\mathrm{SE}} = \frac{k_B T}{6\pi\eta r}$. -/
noncomputable def stokesEinsteinScalar (kB T η r : ℝ) : ℝ := kB * T / (6 * Real.pi * η * r)
lemma stokesEinsteinScalar_def :
    stokesEinsteinScalar = fun kB T η r ↦ kB * T / (6 * Real.pi * η * r) := by rfl
@[simp, grind =] lemma stokesEinsteinScalar_apply (kB T η r : ℝ) :
    stokesEinsteinScalar kB T η r = kB * T / (6 * Real.pi * η * r) := by rfl

/-- Positivity of `stokesEinsteinScalar` when $k_B, T, \eta, r > 0$. -/
theorem stokesEinsteinScalar_pos {kB T η r : ℝ} (hkB : 0 < kB) (hT : 0 < T)
    (hη : 0 < η) (hr : 0 < r) : 0 < stokesEinsteinScalar kB T η r := by
  rw [stokesEinsteinScalar_apply]; have hpi : 0 < Real.pi := Real.pi_pos; positivity

/-- Isotropic $n$-dimensional Stokes–Einstein diffusion tensor. -/
noncomputable def stokesEinsteinTensor {ι : Type*} [DecidableEq ι] (kB T η r : ℝ) :
    Matrix ι ι ℝ := stokesEinsteinScalar kB T η r • (1 : Matrix ι ι ℝ)
lemma stokesEinsteinTensor_def {ι : Type*} [DecidableEq ι] :
    (stokesEinsteinTensor : ℝ → ℝ → ℝ → ℝ → Matrix ι ι ℝ) =
      fun kB T η r ↦ stokesEinsteinScalar kB T η r • (1 : Matrix ι ι ℝ) := by rfl
@[simp, grind =] lemma stokesEinsteinTensor_apply {ι : Type*} [DecidableEq ι] (kB T η r : ℝ) :
    (stokesEinsteinTensor kB T η r : Matrix ι ι ℝ) =
      stokesEinsteinScalar kB T η r • (1 : Matrix ι ι ℝ) := by rfl

/-- Symmetry of `stokesEinsteinTensor`. -/
theorem stokesEinsteinTensor_isSymm {ι : Type*} [DecidableEq ι] (kB T η r : ℝ) :
    (stokesEinsteinTensor kB T η r : Matrix ι ι ℝ).IsSymm := by
  ext i j; simp [stokesEinsteinTensor_apply, Matrix.one_apply, eq_comm]

/-- Positive definiteness of `stokesEinsteinTensor` when $k_B, T, \eta, r > 0$. -/
theorem stokesEinsteinTensor_posDef {ι : Type*} [DecidableEq ι] {kB T η r : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hη : 0 < η) (hr : 0 < r) :
    (stokesEinsteinTensor kB T η r : Matrix ι ι ℝ).PosDef :=
  Matrix.PosDef.one.smul (stokesEinsteinScalar_pos hkB hT hη hr)

private lemma hasDerivAt_coord_update {ι : Type*} [Finite ι] [DecidableEq ι] (i : ι)
    {f : (ι → ℝ) → ℝ} {x : ι → ℝ} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ ↦ f (Function.update x i t))
      (ProbabilityTheory.coordPartial i f x) (x i) := by
  cases nonempty_fintype ι
  rw [ProbabilityTheory.coordPartial_eq_deriv_update]
  have hf' : DifferentiableAt ℝ f (Function.update x i (x i)) := by rwa [Function.update_eq_self]
  exact (DifferentiableAt.comp (x i) hf'
    ((ProbabilityTheory.differentiable_update_coord x i) (x i))).hasDerivAt

private lemma coordPartial_sq_at {ι : Type*} [Finite ι] [DecidableEq ι] (i : ι)
    {f : (ι → ℝ) → ℝ} {x : ι → ℝ} (hf : DifferentiableAt ℝ f x) :
    ProbabilityTheory.coordPartial i (fun z ↦ f z ^ 2) x =
      2 * f x * ProbabilityTheory.coordPartial i f x := by
  rw [ProbabilityTheory.coordPartial_eq_deriv_update]
  simpa [Function.update_eq_self, mul_comm, mul_assoc] using
    ((hasDerivAt_coord_update i hf).fun_pow 2).deriv

private lemma coordPartial_sub_const_mul_log_at {ι : Type*} [Finite ι] [DecidableEq ι] (i : ι)
    {V Dscalar : (ι → ℝ) → ℝ} {kT : ℝ} {x : ι → ℝ} (hV : DifferentiableAt ℝ V x)
    (hD : DifferentiableAt ℝ Dscalar x) (hD_pos : 0 < Dscalar x) :
    ProbabilityTheory.coordPartial i (fun z ↦ V z - 2 * kT * Real.log (Dscalar z)) x =
      ProbabilityTheory.coordPartial i V x -
        2 * kT * (ProbabilityTheory.coordPartial i Dscalar x / Dscalar x) := by
  rw [ProbabilityTheory.coordPartial_eq_deriv_update]
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (Dscalar (Function.update x i t)))
      (ProbabilityTheory.coordPartial i Dscalar x / Dscalar x) (x i) := by
    simpa [Function.update_eq_self] using
      (hasDerivAt_coord_update i hD).log (by simpa [Function.update_eq_self] using hD_pos.ne')
  exact ((hasDerivAt_coord_update i hV).sub (hlog.const_mul (2 * kT))).deriv

/-- Pointwise time-rescaling identity for isotropic multivariate Brownian dynamics generators. -/
theorem mvBdGenerator_isotropic_timeRescale {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Dscalar V : (ι → ℝ) → ℝ) (kT : ℝ) (f : (ι → ℝ) → ℝ) {x : ι → ℝ}
    (hD_pos : 0 < Dscalar x) (hD_diff : DifferentiableAt ℝ Dscalar x)
    (hV_diff : DifferentiableAt ℝ V x) :
    (Dscalar x ^ 2)⁻¹ * mvBdGenerator (fun z ↦ Dscalar z • (1 : Matrix ι ι ℝ)) V kT f x =
      mvBdGenerator (fun _ ↦ (1 : Matrix ι ι ℝ))
        (mvTimeRescaledPotential V Dscalar 1 kT) kT f x := by
  let Dmat : (ι → ℝ) → Matrix ι ι ℝ := fun z ↦ Dscalar z • (1 : Matrix ι ι ℝ)
  have hDDT : ∀ z, mvDiffusionTensor Dmat z = (Dscalar z ^ 2) • (1 : Matrix ι ι ℝ) := fun z ↦ by
    rw [mvDiffusionTensor_apply, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← sq, mul_one]
  have hdiv : ∀ i : ι, rowMatrixDiv (mvDiffusionTensor Dmat) x i =
      2 * Dscalar x * ProbabilityTheory.coordPartial i Dscalar x := fun i ↦ by
    rw [rowMatrixDiv_apply]
    have hterm : ∀ j : ι,
        ProbabilityTheory.coordPartial j (fun z ↦ mvDiffusionTensor Dmat z i j) x =
          if j = i then 2 * Dscalar x * ProbabilityTheory.coordPartial i Dscalar x else 0 :=
      fun j ↦ by
        rw [show (fun z ↦ mvDiffusionTensor Dmat z i j) =
          fun z ↦ Dscalar z ^ 2 * (1 : Matrix ι ι ℝ) i j by
            ext z; rw [hDDT z, Matrix.smul_apply, smul_eq_mul]]
        by_cases hj : j = i
        · subst hj; simp [coordPartial_sq_at j hD_diff]
        · simp [hj, Ne.symm hj]
    simp_rw [hterm]; simp
  have hdrift : ∀ i : ι, (Dscalar x ^ 2)⁻¹ * mvBdDrift Dmat V kT x i =
      mvBdDrift (fun _ ↦ (1 : Matrix ι ι ℝ))
        (mvTimeRescaledPotential V Dscalar 1 kT) kT x i := fun i ↦ by
    rw [mvBdDrift_apply, hDDT x, hdiv i, mvBdDrift_one, mvUnitBdDrift_apply]
    have hsum : (∑ j : ι, ((Dscalar x ^ 2 • (1 : Matrix ι ι ℝ)) i j) *
        ProbabilityTheory.coordPartial j V x) =
        Dscalar x ^ 2 * ProbabilityTheory.coordPartial i V x := by
      simp [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hpot : ProbabilityTheory.coordPartial i (mvTimeRescaledPotential V Dscalar 1 kT) x =
        ProbabilityTheory.coordPartial i V x -
          2 * kT * (ProbabilityTheory.coordPartial i Dscalar x / Dscalar x) := by
      rw [show mvTimeRescaledPotential V Dscalar 1 kT =
        fun z ↦ V z - 2 * kT * Real.log (Dscalar z) by
          ext z; rw [mvTimeRescaledPotential_apply, Matrix.one_mulVec]]
      exact coordPartial_sub_const_mul_log_at i hV_diff hD_diff hD_pos
    rw [hsum, hpot]; field_simp [hD_pos.ne']; ring
  have hcov : ∀ i j : ι, (Dscalar x ^ 2)⁻¹ * mvBdCov Dmat kT x i j =
      mvBdCov (fun _ ↦ (1 : Matrix ι ι ℝ)) kT x i j := fun i j ↦ by
    simp only [mvBdCov_apply, hDDT x, mvDiffusionTensor_apply, Matrix.transpose_one, mul_one,
      Matrix.smul_apply, smul_eq_mul]; field_simp [hD_pos.ne']
  rw [mvBdGenerator_apply, mvBdGenerator_apply,
    ProbabilityTheory.multivariateDiffusionGenerator_apply,
    ProbabilityTheory.multivariateDiffusionGenerator_apply, mul_add, Finset.mul_sum, ← mul_assoc,
    mul_comm ((Dscalar x ^ 2)⁻¹) (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, hdrift i])
    (congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, hcov i j]))

/-- Position-dependent `stokesEinsteinTensor` has isotropic form $D(x)\mathbf{1}_n$. -/
theorem stokesEinsteinTensor_eq_timeRescalingForm {ι : Type*} [DecidableEq ι]
    (kB : ℝ) (Tpos ηpos : (ι → ℝ) → ℝ) (r : ℝ) :
    (fun x ↦ (stokesEinsteinTensor kB (Tpos x) (ηpos x) r : Matrix ι ι ℝ)) =
      fun x ↦ stokesEinsteinScalar kB (Tpos x) (ηpos x) r • (1 : Matrix ι ι ℝ) := by
  funext x; rw [stokesEinsteinTensor_apply]

/-- Time-rescaled effective potential for position-dependent Stokes–Einstein diffusion. -/
theorem timeRescaledPotential_stokesEinstein {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V Tpos ηpos : (ι → ℝ) → ℝ) (kB r kT : ℝ) (y : ι → ℝ) :
    mvTimeRescaledPotential V (fun x ↦ stokesEinsteinScalar kB (Tpos x) (ηpos x) r) 1 kT y =
      V y - 2 * kT * Real.log (kB * Tpos y / (6 * Real.pi * ηpos y * r)) := by
  rw [mvTimeRescaledPotential_apply, Matrix.one_mulVec, stokesEinsteinScalar_apply]

/-- Time-rescaling generator identity for position-dependent Stokes–Einstein diffusion. -/
theorem mvBdGenerator_stokesEinstein_timeRescale {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V Tpos ηpos : (ι → ℝ) → ℝ) (kB r kT : ℝ) (f : (ι → ℝ) → ℝ) {x : ι → ℝ}
    (hkB : 0 < kB) (hr : 0 < r) (hT_pos : 0 < Tpos x) (hη_pos : 0 < ηpos x)
    (hT_diff : DifferentiableAt ℝ Tpos x) (hη_diff : DifferentiableAt ℝ ηpos x)
    (hV_diff : DifferentiableAt ℝ V x) :
    (stokesEinsteinScalar kB (Tpos x) (ηpos x) r ^ 2)⁻¹ *
        mvBdGenerator (fun z ↦ stokesEinsteinTensor kB (Tpos z) (ηpos z) r) V kT f x =
      mvBdGenerator (fun _ ↦ (1 : Matrix ι ι ℝ))
        (mvTimeRescaledPotential V (fun z ↦ stokesEinsteinScalar kB (Tpos z) (ηpos z) r) 1 kT)
        kT f x := by
  have heq : (fun z ↦ stokesEinsteinScalar kB (Tpos z) (ηpos z) r) =
      fun z ↦ (kB / (6 * Real.pi * r)) * (Tpos z * (ηpos z)⁻¹) := by
    ext z; rw [stokesEinsteinScalar_apply]; ring
  have hD_diff : DifferentiableAt ℝ (fun z ↦ stokesEinsteinScalar kB (Tpos z) (ηpos z) r) x := by
    rw [heq]; exact (hT_diff.mul (hη_diff.inv hη_pos.ne')).const_mul (kB / (6 * Real.pi * r))
  simpa only [stokesEinsteinTensor_def] using mvBdGenerator_isotropic_timeRescale
    (fun z ↦ stokesEinsteinScalar kB (Tpos z) (ηpos z) r) V kT f
    (stokesEinsteinScalar_pos hkB hT_pos hη_pos hr) hD_diff hV_diff

/-- Anisotropic Stokes–Einstein factorization (`main.tex` L861). -/
theorem anisotropicStokesEinstein_eq_mvCombinedMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (kB : ℝ) (Tpos ηpos : (ι → ℝ) → ℝ) (r : ℝ) (d : ι → ℝ → ℝ) (x : ι → ℝ) :
    stokesEinsteinTensor kB (Tpos x) (ηpos x) r * Matrix.diagonal (fun i ↦ d i (x i)) =
      mvCombinedMatrix (fun z ↦ stokesEinsteinScalar kB (Tpos z) (ηpos z) r) 1 d x := by
  ext i j
  rw [Matrix.mul_diagonal, stokesEinsteinTensor_apply, Matrix.smul_apply, smul_eq_mul,
    mvCombinedMatrix_apply]

/-- Positive definiteness of the anisotropic Stokes–Einstein diffusion tensor. -/
theorem anisotropicStokesEinstein_posDef {ι : Type*} [DecidableEq ι]
    {kB : ℝ} {Tpos ηpos : (ι → ℝ) → ℝ} {r : ℝ} {d : ι → ℝ → ℝ} {x : ι → ℝ}
    (hkB : 0 < kB) (hT : 0 < Tpos x) (hη : 0 < ηpos x) (hr : 0 < r)
    (hd : ∀ i, 0 < d i (x i)) :
    (mvCombinedMatrix (fun z ↦ stokesEinsteinScalar kB (Tpos z) (ηpos z) r) 1 d x).PosDef := by
  have heq : mvCombinedMatrix (fun z ↦ stokesEinsteinScalar kB (Tpos z) (ηpos z) r) 1 d x =
      stokesEinsteinScalar kB (Tpos x) (ηpos x) r • Matrix.diagonal (fun i ↦ d i (x i)) := by
    ext i j; by_cases hij : i = j <;> simp [mvCombinedMatrix_apply, hij]
  rw [heq]; exact (Matrix.PosDef.diagonal hd).smul (stokesEinsteinScalar_pos hkB hT hη hr)

/-- Combined effective potential for anisotropic Stokes–Einstein diffusion (`main.tex` L861). -/
theorem mvCombinedPotential_stokesEinstein {ι : Type*} [Fintype ι]
    (V Tpos ηpos : (ι → ℝ) → ℝ) (kB r : ℝ) (d : ι → ℝ → ℝ) (kT : ℝ) (x₀ y : ι → ℝ) :
    mvCombinedPotential V (fun x ↦ stokesEinsteinScalar kB (Tpos x) (ηpos x) r) d kT x₀ y =
      V (mvComponentLampertiInv d x₀ y) -
        2 * kT * Real.log (kB * Tpos (mvComponentLampertiInv d x₀ y) /
          (6 * Real.pi * ηpos (mvComponentLampertiInv d x₀ y) * r)) -
        kT * ∑ i : ι, Real.log (d i (mvComponentLampertiInv d x₀ y i)) := by
  rw [mvCombinedPotential_apply, stokesEinsteinScalar_apply]

end StokesEinsteinExample

/-! ### 3. Section 6 2D Quadruple-Well Potential and Moro–Cardin Diffusion Tensor -/

section QuadrupleWellAndMoroCardin

/-- Two-dimensional quadruple-well potential (`main.tex` L866):
$V(x, y) = \sqrt{\frac{17}{16} - 2x^2 + x^4} + \sqrt{\frac{17}{16} - 2y^2 + y^4}$. -/
noncomputable def quadrupleWellPotential (x : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (17 / 16 - 2 * x 0 ^ 2 + x 0 ^ 4) + Real.sqrt (17 / 16 - 2 * x 1 ^ 2 + x 1 ^ 4)
lemma quadrupleWellPotential_def : quadrupleWellPotential = fun x : Fin 2 → ℝ ↦
    Real.sqrt (17 / 16 - 2 * x 0 ^ 2 + x 0 ^ 4) +
      Real.sqrt (17 / 16 - 2 * x 1 ^ 2 + x 1 ^ 4) := by rfl
@[simp, grind =] lemma quadrupleWellPotential_apply (x : Fin 2 → ℝ) : quadrupleWellPotential x =
    Real.sqrt (17 / 16 - 2 * x 0 ^ 2 + x 0 ^ 4) +
      Real.sqrt (17 / 16 - 2 * x 1 ^ 2 + x 1 ^ 4) := by rfl

private lemma one_div_sixteen_le_quadWellRadicand (t : ℝ) :
    (1 / 16 : ℝ) ≤ 17 / 16 - 2 * t ^ 2 + t ^ 4 := by
  linarith [sq_nonneg (t ^ 2 - 1),
    show (17 / 16 : ℝ) - 2 * t ^ 2 + t ^ 4 = (t ^ 2 - 1) ^ 2 + 1 / 16 by ring]

private lemma one_fourth_le_sqrt_quadWellRadicand (t : ℝ) :
    (1 / 4 : ℝ) ≤ Real.sqrt (17 / 16 - 2 * t ^ 2 + t ^ 4) := by
  have h := Real.sqrt_le_sqrt (one_div_sixteen_le_quadWellRadicand t)
  rwa [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h

/-- The 2D quadruple-well potential is $C^2$ on $\mathbb{R}^2$. -/
theorem contDiff_quadrupleWellPotential : ContDiff ℝ 2 quadrupleWellPotential := by
  rw [quadrupleWellPotential_def]
  have hterm : ∀ i : Fin 2,
      ContDiff ℝ 2 (fun x : Fin 2 → ℝ ↦ Real.sqrt (17 / 16 - 2 * x i ^ 2 + x i ^ 4)) := fun i ↦
    let hc : ContDiff ℝ 2 (fun x : Fin 2 → ℝ ↦ x i) := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) i
    ((contDiff_const.sub (contDiff_const.mul (hc.pow 2))).add (hc.pow 4)).sqrt fun x ↦ by
      linarith [one_div_sixteen_le_quadWellRadicand (x i)]
  exact (hterm 0).add (hterm 1)

/-- Global lower bound $1/2 \le V(x)$ for `quadrupleWellPotential`. -/
theorem one_half_le_quadrupleWellPotential (x : Fin 2 → ℝ) :
    (1 / 2 : ℝ) ≤ quadrupleWellPotential x := by
  rw [quadrupleWellPotential_apply]
  linarith [one_fourth_le_sqrt_quadWellRadicand (x 0), one_fourth_le_sqrt_quadWellRadicand (x 1)]

/-- Characterization of the four global minima $(\pm 1, \pm 1)$ of `quadrupleWellPotential`. -/
theorem quadrupleWellPotential_eq_one_half_iff (x : Fin 2 → ℝ) :
    quadrupleWellPotential x = 1 / 2 ↔ |x 0| = 1 ∧ |x 1| = 1 := by
  constructor
  · intro h
    rw [quadrupleWellPotential_apply] at h
    have h0 := one_fourth_le_sqrt_quadWellRadicand (x 0)
    have h1 := one_fourth_le_sqrt_quadWellRadicand (x 1)
    have hr : ∀ t : ℝ, Real.sqrt (17 / 16 - 2 * t ^ 2 + t ^ 4) = 1 / 4 → |t| = 1 := fun t ht ↦ by
      have hsq : Real.sqrt (17 / 16 - 2 * t ^ 2 + t ^ 4) ^ 2 = (1 / 4 : ℝ) ^ 2 := by rw [ht]
      rw [Real.sq_sqrt (by linarith [one_div_sixteen_le_quadWellRadicand t])] at hsq
      have ht2 : t ^ 2 = 1 := by nlinarith [show (t ^ 2 - 1) ^ 2 = 0 by linarith]
      rwa [← sq_abs, sq_eq_one_iff, or_iff_left (by linarith [abs_nonneg t])] at ht2
    exact ⟨hr (x 0) (by linarith), hr (x 1) (by linarith)⟩
  · rintro ⟨h0, h1⟩
    rw [quadrupleWellPotential_apply, show x 0 ^ 4 = (x 0 ^ 2) ^ 2 by ring,
      show x 1 ^ 4 = (x 1 ^ 2) ^ 2 by ring, ← sq_abs (x 0), ← sq_abs (x 1), h0, h1, one_pow,
      show (17 / 16 : ℝ) - 2 * 1 + 1 ^ 2 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

/-- Non-constancy / strict elevation at the central barrier: $1/2 < V(0)$. -/
theorem one_half_lt_quadrupleWellPotential_zero : (1 / 2 : ℝ) < quadrupleWellPotential 0 := by
  refine lt_of_le_of_ne (one_half_le_quadrupleWellPotential 0) fun h ↦ ?_
  have hmin := (quadrupleWellPotential_eq_one_half_iff 0).mp h.symm; norm_num at hmin

/-- Scalar factor of the 2D Moro–Cardin diffusion tensor (`main.tex` L871). -/
noncomputable def moroCardinScalar (A σ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (1 + A * Real.exp (-((x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2))))⁻¹
lemma moroCardinScalar_def (A σ : ℝ) : moroCardinScalar A σ =
    fun x : Fin 2 → ℝ ↦ (1 + A * Real.exp (-((x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2))))⁻¹ := by rfl
@[simp, grind =] lemma moroCardinScalar_apply (A σ : ℝ) (x : Fin 2 → ℝ) : moroCardinScalar A σ x =
    (1 + A * Real.exp (-((x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2))))⁻¹ := by rfl

/-- Isotropic 2D Moro–Cardin diffusion tensor $d_{\mathrm{MC}}(x, y) \mathbf{1}_2$. -/
noncomputable def moroCardinTensor (A σ : ℝ) (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  moroCardinScalar A σ x • (1 : Matrix (Fin 2) (Fin 2) ℝ)
lemma moroCardinTensor_def (A σ : ℝ) : moroCardinTensor A σ =
    fun x : Fin 2 → ℝ ↦ moroCardinScalar A σ x • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl
@[simp, grind =] lemma moroCardinTensor_apply (A σ : ℝ) (x : Fin 2 → ℝ) :
    moroCardinTensor A σ x = moroCardinScalar A σ x • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

private lemma one_lt_moroCardinDenom {A : ℝ} (hA : 0 < A) (σ : ℝ) (x : Fin 2 → ℝ) :
    1 < 1 + A * Real.exp (-((x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2))) := by
  linarith [mul_pos hA (Real.exp_pos (-((x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2))))]

/-- Lower bound $(1 + A)^{-1} \le d_{\mathrm{MC}}(x)$ when $A, \sigma > 0$. -/
theorem inv_one_add_le_moroCardinScalar {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) (x : Fin 2 → ℝ) :
    (1 + A)⁻¹ ≤ moroCardinScalar A σ x := by
  rw [moroCardinScalar_apply]
  have hexp : Real.exp (-((x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (by positivity) (by positivity)))
  exact inv_anti₀ (by linarith [one_lt_moroCardinDenom hA σ x]) (by nlinarith)

/-- Strict upper bound $d_{\mathrm{MC}}(x) < 1$ when $A > 0$. -/
theorem moroCardinScalar_lt_one {A : ℝ} (hA : 0 < A) (σ : ℝ) (x : Fin 2 → ℝ) :
    moroCardinScalar A σ x < 1 := by
  rw [moroCardinScalar_apply]; exact inv_lt_one_of_one_lt₀ (one_lt_moroCardinDenom hA σ x)

/-- Combined two-sided bounds $(1 + A)^{-1} \le d_{\mathrm{MC}}(x) < 1$ for $A, \sigma > 0$. -/
theorem moroCardinScalar_bounds {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) (x : Fin 2 → ℝ) :
    (1 + A)⁻¹ ≤ moroCardinScalar A σ x ∧ moroCardinScalar A σ x < 1 :=
  ⟨inv_one_add_le_moroCardinScalar hA hσ x, moroCardinScalar_lt_one hA σ x⟩

/-- Strict positivity $0 < d_{\mathrm{MC}}(x)$ when $A, \sigma > 0$. -/
theorem moroCardinScalar_pos {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) (x : Fin 2 → ℝ) :
    0 < moroCardinScalar A σ x :=
  lt_of_lt_of_le (inv_pos.mpr (by linarith)) (inv_one_add_le_moroCardinScalar hA hσ x)

/-- Origin value $d_{\mathrm{MC}}(0) = (1 + A)^{-1}$ attaining the minimum diffusion norm. -/
theorem moroCardinScalar_zero (A σ : ℝ) : moroCardinScalar A σ 0 = (1 + A)⁻¹ := by
  simp [moroCardinScalar_apply]

/-- The scalar Moro–Cardin diffusion profile is $C^2$ on $\mathbb{R}^2$ when $A > 0$. -/
theorem contDiff_moroCardinScalar {A : ℝ} (hA : 0 < A) (σ : ℝ) :
    ContDiff ℝ 2 (moroCardinScalar A σ) := by
  rw [moroCardinScalar_def]
  have hx0 : ContDiff ℝ 2 (fun x : Fin 2 → ℝ ↦ x 0) := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0
  have hx1 : ContDiff ℝ 2 (fun x : Fin 2 → ℝ ↦ x 1) := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1
  have hexp := (((hx0.pow 2).add (hx1.pow 2)).div_const (2 * σ ^ 2)).neg.exp
  exact (contDiff_const.add (contDiff_const.mul hexp)).inv fun x ↦
    (lt_trans zero_lt_one (one_lt_moroCardinDenom hA σ x)).ne'

/-- Symmetry of `moroCardinTensor`. -/
theorem moroCardinTensor_isSymm (A σ : ℝ) (x : Fin 2 → ℝ) : (moroCardinTensor A σ x).IsSymm := by
  ext i j; simp [moroCardinTensor_apply, Matrix.one_apply, eq_comm]

/-- Positive definiteness of `moroCardinTensor` when $A, \sigma > 0$. -/
theorem moroCardinTensor_posDef {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) (x : Fin 2 → ℝ) :
    (moroCardinTensor A σ x).PosDef := Matrix.PosDef.one.smul (moroCardinScalar_pos hA hσ x)

/-- Exact time-rescaled potential for `quadrupleWellPotential` with `moroCardinScalar`. -/
theorem mvTimeRescaledPotential_moroCardin (A σ kT : ℝ) (y : Fin 2 → ℝ) :
    mvTimeRescaledPotential quadrupleWellPotential (moroCardinScalar A σ) 1 kT y =
      quadrupleWellPotential y +
        2 * kT * Real.log (1 + A * Real.exp (-((y 0 ^ 2 + y 1 ^ 2) / (2 * σ ^ 2)))) := by
  rw [mvTimeRescaledPotential_apply, Matrix.one_mulVec, moroCardinScalar_apply, Real.log_inv]
  ring

/-- Time-rescaling generator reduction for `quadrupleWellPotential` with `moroCardinTensor`. -/
theorem mvBdGenerator_moroCardin_timeRescale {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ)
    (kT : ℝ) (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    (moroCardinScalar A σ x ^ 2)⁻¹ *
        mvBdGenerator (moroCardinTensor A σ) quadrupleWellPotential kT f x =
      mvBdGenerator (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (mvTimeRescaledPotential quadrupleWellPotential (moroCardinScalar A σ) 1 kT) kT f x := by
  simpa only [moroCardinTensor_def] using mvBdGenerator_isotropic_timeRescale
    (moroCardinScalar A σ) quadrupleWellPotential kT f (moroCardinScalar_pos hA hσ x)
    ((contDiff_moroCardinScalar hA σ).differentiable (by norm_num) x)
    (contDiff_quadrupleWellPotential.differentiable (by norm_num) x)

/-- Benchmark specialization ($A = 5$, $\sigma = 3/10$): uniform bounds $1/6 \le d < 1$. -/
theorem moroCardinScalar_paper_bounds (x : Fin 2 → ℝ) :
    (1 / 6 : ℝ) ≤ moroCardinScalar 5 (3 / 10) x ∧ moroCardinScalar 5 (3 / 10) x < 1 := by
  simpa [show (1 + (5 : ℝ))⁻¹ = 1 / 6 by norm_num] using
    moroCardinScalar_bounds (A := 5) (σ := 3 / 10) (by norm_num) (by norm_num) x

/-- Benchmark specialization ($A = 5$, $\sigma = 3/10$): origin value $1/6$. -/
theorem moroCardinScalar_paper_zero : moroCardinScalar 5 (3 / 10) 0 = 1 / 6 := by
  rw [moroCardinScalar_zero]; norm_num

/-- Benchmark specialization ($A = 5$, $\sigma = 3/10$): $C^2(\mathbb{R}^2)$ regularity. -/
theorem contDiff_moroCardinScalar_paper : ContDiff ℝ 2 (moroCardinScalar 5 (3 / 10)) :=
  contDiff_moroCardinScalar (by norm_num) (3 / 10)

/-- Benchmark specialization ($A = 5$, $\sigma = 3/10$): positive definiteness. -/
theorem moroCardinTensor_paper_posDef (x : Fin 2 → ℝ) : (moroCardinTensor 5 (3 / 10) x).PosDef :=
  moroCardinTensor_posDef (A := 5) (σ := 3 / 10) (by norm_num) (by norm_num) x

/-- Benchmark specialization ($A = 5$, $\sigma = 3/10$): time-rescaled effective potential. -/
theorem mvTimeRescaledPotential_moroCardin_paper (kT : ℝ) (y : Fin 2 → ℝ) :
    mvTimeRescaledPotential quadrupleWellPotential (moroCardinScalar 5 (3 / 10)) 1 kT y =
      quadrupleWellPotential y +
        2 * kT * Real.log
          (1 + 5 * Real.exp (-((y 0 ^ 2 + y 1 ^ 2) / (2 * (3 / 10 : ℝ) ^ 2)))) :=
  mvTimeRescaledPotential_moroCardin 5 (3 / 10) kT y

end QuadrupleWellAndMoroCardin

end Papers.arxiv_2307_02913
