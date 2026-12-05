module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Iakunin, Luis Vega, "Reconnection of
   infinitely thin antiparallel vortices and coherent structures", arXiv:2305.08613,
   https://arxiv.org/abs/2305.08613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2305_08613.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues

/-!
# Periodic Initial Filament, Eye-Shaped Vortex, RNDF, and Localized Fluid Impulse

This module formalizes the sinusoidal initial reconnection configuration of Section 6
(`results.tex`, line 49) and the analytical constructions and symmetry properties of Section 7
(`eye_shaped_vortex.tex`) of Iakunin and Vega (`arXiv:2305.08613v2`): the non-planar reflected
eye-shaped vortex with corners, Riemann's non-differentiable function (RNDF), localized fluid
impulse around a corner or reconnection region, origin-shift invariance for periodic loops, local
induction reflection equivariance, and planarity of the corner fluid-impulse trajectory.

## Main declarations

* `Papers.«arxiv-2305.08613».perturbedInitialVortex`, `perturbedInitialVortex_def`,
  `contDiff_perturbedInitialVortex`, `one_le_norm_deriv_perturbedInitialVortex`,
  `periodic_deriv_perturbedInitialVortex`, `initialStretchedModulus_perturbedInitialVortex`:
  perturbed antiparallel initial curve (`\label{eq:initial_condition}`) and its regularity,
  `2π`-periodic tangent, and initial stretched-modulus invariant.
* `Papers.«arxiv-2305.08613».eyeVortexRadicand`, `eyeVortexRadicand_def`,
  `eyeShapedVortexHalf`, `eyeShapedVortexHalf_def`, `eyeVortexRadicand_pos_iff`,
  `eyeVortexRadicand_benchmark_pos`: half-arch parameterization (`\label{eq:eye_vortex}`),
  half-angle positivity criterion `tan(θ / 2) < b`, and benchmark parameter check.
* `Papers.«arxiv-2305.08613».eyeShapedVortex`, `eyeShapedVortex_def`,
  `periodic_eyeShapedVortex`, `continuous_eyeShapedVortex`, `eyeShapedVortex_eq_half`,
  `eyeShapedVortex_eq_reflectX1_half`, `eyeShapedVortex_neg`, `eyeShapedVortex_not_coplanar`,
  `hasDerivWithinAt_eyeShapedVortex_zero_Ici`, `hasDerivWithinAt_eyeShapedVortex_zero_Iic`,
  `eyeShapedVortex_corner_opening_cos`, `errata_eyeShapedVortex_corner_angle_counterexample`,
  `repairedEyeShapedVortexHalf`, `repairedEyeShapedVortexHalf_def`, `repairedEyeShapedVortex`,
  `repairedEyeShapedVortex_def`, `repairedEyeShapedVortex_properties`,
  `repairedEyeShapedVortex_not_coplanar`,
  `hasDerivWithinAt_repairedEyeShapedVortex_zero_Ici`,
  `hasDerivWithinAt_repairedEyeShapedVortex_zero_Iic`, `eyeVortex_inclination_cos`,
  `repairedEyeShapedVortex_corner_opening_cos`: full `2π`-periodic reflected eye-shaped vortex,
  genuine 3D non-planarity, corner-angle analysis and benchmark counterexample on the printed
  `-c cos s` parameterization, and exact corner-angle `θ` realization on the repaired `-c |sin s|`
  parameterization.
* `Papers.«arxiv-2305.08613».riemannNDF`, `riemannNDF_def`, `summable_riemannNDF_term`,
  `continuous_riemannNDF`, `periodic_riemannNDF`, `riemannNDF_zero`: Riemann's non-differentiable
  function (`\label{eq:rndf}`) and its uniform convergence, continuity, `2π`-periodicity, and value
  `π² / 6` at `t = 0`.
* `Papers.«arxiv-2305.08613».fluidImpulse`, `fluidImpulse_def`, `fluidImpulse_sub_origin`,
  `fluidImpulse_origin_indep_of_periodic`, `liaVelocity_neg_eq_reflectX1`,
  `fluidImpulse_apply_zero_of_reflectX1`, `intervalIntegrable_eyeShapedVortex_impulse`,
  `fluidImpulse_eyeShapedVortex_apply_zero`, `fluidImpulse_eyeShapedVortex_two_pi_apply_two`,
  `intervalIntegrable_repairedEyeShapedVortex_impulse`,
  `fluidImpulse_repairedEyeShapedVortex_apply_zero`: localized fluid impulse
  (`\label{eq:fluid_impulse}`), origin-shift formula, LIA reflection equivariance, and vanishing
  first component `ℱ₁ = 0` alongside non-vanishing enclosed-area component `ℱ₃ = 4 b` on the
  eye-shaped vortex.

## Source correspondence

* `results.tex` (`arXiv:2305.08613v2`), lines 47–52
  (`\label{eq:initial_condition}`).
* `eye_shaped_vortex.tex` (`arXiv:2305.08613v2`), lines 24–29 (`\label{eq:rndf}`), lines 46–48
  (benchmark `θ = π / 6`, `b = 0.4`), lines 62–100 (`\label{eq:fluid_impulse}`, origin-shift remark,
  and planarity `ℱ₁(t) = 0`), and `eye_shaped_details.tex` (`\label{eq:eye_vortex}`).

## Formalization notes

* In `eye_shaped_details.tex` (`arXiv:2305.08613v2`) (`\label{eq:eye_vortex}`),
  writing `-c cos s` rather than `-c sin s` on `[0, π]` gives `d/ds (-c cos s)|_{s=0} = 0`, so the
  outgoing branch tangents of `eyeShapedVortex b θ` at the corner `s = 0` are `(b, 1, 0)` and
  `(-b, 1, 0)` with opening-angle cosine `(1 - b²) / (1 + b²)` independent of `θ`
  (`eyeShapedVortex_corner_opening_cos`), differing from `cos θ` at the benchmark `b = 2 / 5`,
  `θ = π / 6` (`errata_eyeShapedVortex_corner_angle_counterexample`). Replacing `cos s` by `sin s`
  on `[0, π]` (`repairedEyeShapedVortex`, `x₃(s) = -c |sin s|`) yields outgoing corner tangents
  `(b, 1, -c)` and `(-b, 1, -c)` at `s = 0` whose opening-angle cosine equals `cos θ`
  (`repairedEyeShapedVortex_corner_opening_cos`).
-/

public section

namespace Papers.arxiv_2305_08613

open Filter MeasureTheory

section PerturbedInitialVortex

private lemma vec3Mk_eq_basis (x y z : ℝ) : vec3Mk x y z = x • e₁ + y • e₂ + z • e₃ := by
  apply vec3_ext <;> simp

/-- Sinusoidally perturbed initial filament `X(s, 0) = (b - δ cos s, -δ cos s, s - π)` used for
reconnection simulations (`\label{eq:initial_condition}`, `results.tex` line 49). -/
noncomputable def perturbedInitialVortex (b δ s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3Mk (b - δ * Real.cos s) (-δ * Real.cos s) (s - Real.pi)

lemma perturbedInitialVortex_def (b δ s : ℝ) :
    perturbedInitialVortex b δ s =
      vec3Mk (b - δ * Real.cos s) (-δ * Real.cos s) (s - Real.pi) := by rfl

/-- Smoothness (`C^∞`) of `perturbedInitialVortex b δ`. -/
theorem contDiff_perturbedInitialVortex (b δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (perturbedInitialVortex b δ) := by
  have heq : perturbedInitialVortex b δ =
      fun s ↦ (b - δ * Real.cos s) • e₁ + (-δ * Real.cos s) • e₂ + (s - Real.pi) • e₃ :=
    funext fun s ↦ vec3Mk_eq_basis _ _ _
  rw [heq]; fun_prop

/-- Explicit tangent vector `(δ sin s, δ sin s, 1)` of `perturbedInitialVortex b δ`. -/
theorem deriv_perturbedInitialVortex (b δ s : ℝ) :
    deriv (perturbedInitialVortex b δ) s = vec3Mk (δ * Real.sin s) (δ * Real.sin s) 1 := by
  have h0 : HasDerivAt (fun s ↦ b - δ * Real.cos s) (δ * Real.sin s) s :=
    ((hasDerivAt_const s b).sub ((Real.hasDerivAt_cos s).const_mul δ)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun s ↦ -δ * Real.cos s) (δ * Real.sin s) s :=
    ((Real.hasDerivAt_cos s).const_mul (-δ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s ↦ s - Real.pi) 1 s :=
    ((hasDerivAt_id s).sub_const Real.pi).congr_deriv (by ring)
  exact (hasDerivAt_vec3Mk h0 h1 h2).deriv

/-- Uniform regularity lower bound `1 ≤ ‖∂_s (perturbedInitialVortex b δ)(s)‖` for all `s`. -/
theorem one_le_norm_deriv_perturbedInitialVortex (b δ s : ℝ) :
    1 ≤ ‖deriv (perturbedInitialVortex b δ) s‖ := by
  have hsq : 1 ≤ ‖deriv (perturbedInitialVortex b δ) s‖ ^ 2 := by
    rw [deriv_perturbedInitialVortex, norm_sq_vec3]; simp
    nlinarith [sq_nonneg (δ * Real.sin s)]
  rw [← Real.sqrt_one, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- `2π`-periodicity of the tangent vector of `perturbedInitialVortex b δ`. -/
theorem periodic_deriv_perturbedInitialVortex (b δ : ℝ) :
    Function.Periodic (deriv (perturbedInitialVortex b δ)) (2 * Real.pi) :=
  fun s ↦ by simp [deriv_perturbedInitialVortex, Real.sin_add_two_pi]

/-- Explicit closed form of `initialStretchedModulus` for `perturbedInitialVortex b δ`. -/
theorem initialStretchedModulus_perturbedInitialVortex (ε r_c b δ s : ℝ) :
    initialStretchedModulus ε r_c (perturbedInitialVortex b δ) s =
      Real.sqrt (2 * δ ^ 2 * Real.sin s ^ 2 + 1) *
        ((b - δ * Real.cos s) ^ 2 + r_c ^ 2) ^ (ε / 2) := by
  rw [initialStretchedModulus_def, deriv_perturbedInitialVortex,
    ← Real.sqrt_sq (norm_nonneg _), norm_sq_vec3]
  congr 2
  · simp; ring
  · simp [perturbedInitialVortex]

end PerturbedInitialVortex

section EyeShapedVortex

/-- Expression `(1 + cos θ) / (1 - cos θ) - 1 / b²` beneath the square root in the vertical
amplitude of the eye-shaped vortex (`\label{eq:eye_vortex}`, `eye_shaped_vortex.tex` line 17). -/
noncomputable def eyeVortexRadicand (b θ : ℝ) : ℝ :=
  (1 + Real.cos θ) / (1 - Real.cos θ) - 1 / b ^ 2

lemma eyeVortexRadicand_def (b θ : ℝ) :
    eyeVortexRadicand b θ = (1 + Real.cos θ) / (1 - Real.cos θ) - 1 / b ^ 2 := by rfl

/-- Half-arch `(0, π]` parameterization of the eye-shaped vortex (`\label{eq:eye_vortex}`,
`eye_shaped_vortex.tex` lines 16–18). -/
noncomputable def eyeShapedVortexHalf (b θ s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3Mk (b * Real.sin s) (s - Real.pi / 2)
    (-b * Real.sqrt (eyeVortexRadicand b θ) * Real.cos s)

lemma eyeShapedVortexHalf_def (b θ s : ℝ) :
    eyeShapedVortexHalf b θ s =
      vec3Mk (b * Real.sin s) (s - Real.pi / 2)
        (-b * Real.sqrt (eyeVortexRadicand b θ) * Real.cos s) := by rfl

/-- Domain positivity criterion (`eye_shaped_vortex.tex`, lines 21–22): for `b > 0` and
`θ ∈ (0, π)`, the square-root radicand is strictly positive if and only if `tan(θ / 2) < b`. -/
theorem eyeVortexRadicand_pos_iff {b θ : ℝ} (hb : 0 < b) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < eyeVortexRadicand b θ ↔ Real.tan (θ / 2) < b := by
  have hθ2_pos : 0 < θ / 2 := half_pos hθ.1
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hθ2_pos (by linarith [hθ.2, Real.pi_pos])
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [hθ.2]⟩
  have htan_pos : 0 < Real.tan (θ / 2) := by
    rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos
  have hcos2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
    exact Real.cos_two_mul (θ / 2)
  have hquot : (1 + Real.cos θ) / (1 - Real.cos θ) = 1 / Real.tan (θ / 2) ^ 2 := by
    have h1mc : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      linarith [hcos2, Real.sin_sq_add_cos_sq (θ / 2)]
    have h1pc : 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 := by linarith [hcos2]
    rw [h1pc, h1mc, Real.tan_eq_sin_div_cos]; field_simp [hsin_pos.ne', hcos_pos.ne']
  rw [eyeVortexRadicand_def, hquot, sub_pos,
    one_div_lt_one_div (sq_pos_of_pos hb) (sq_pos_of_pos htan_pos)]
  exact sq_lt_sq₀ htan_pos.le hb.le

/-- Positivity of `eyeVortexRadicand` at the paper's benchmark parameters `b = 2 / 5`,
`θ = π / 6` (`eye_shaped_vortex.tex`, line 47). -/
theorem eyeVortexRadicand_benchmark_pos :
    0 < eyeVortexRadicand (2 / 5) (Real.pi / 6) := by
  rw [eyeVortexRadicand_def, Real.cos_pi_div_six, sub_pos]
  have hs3_lt : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
  have hs3_gt : (21 : ℝ) / (29 / 2) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 21 / (29 / 2))]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private noncomputable def eyeVortexY (s : ℝ) : ℝ :=
  Real.pi / 2 - |s - 2 * Real.pi * (⌊s / (2 * Real.pi)⌋ : ℝ) - Real.pi|

private lemma periodic_eyeVortexY : Function.Periodic eyeVortexY (2 * Real.pi) := by
  intro s
  have h2pi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  dsimp only [eyeVortexY]
  rw [show (s + 2 * Real.pi) / (2 * Real.pi) = s / (2 * Real.pi) + 1 by field_simp [h2pi],
    Int.floor_add_one]
  push_cast; congr 2; ring

private lemma eyeVortexY_eq_on_Ioo_two_pi {s : ℝ} (hs : s ∈ Set.Ioo 0 (2 * Real.pi)) :
    eyeVortexY s = Real.pi / 2 - |s - Real.pi| := by
  have hfl : ⌊s / (2 * Real.pi)⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by simpa using (div_pos hs.1 Real.two_pi_pos).le,
      by simpa [div_lt_one Real.two_pi_pos] using hs.2⟩
  simp [eyeVortexY, hfl]

private lemma eyeVortexY_zero : eyeVortexY 0 = -Real.pi / 2 := by
  simp [eyeVortexY, abs_of_pos Real.pi_pos]; ring

private lemma eyeVortexY_eq_on_Icc_zero_pi {s : ℝ} (hs : s ∈ Set.Icc 0 Real.pi) :
    eyeVortexY s = s - Real.pi / 2 := by
  rcases eq_or_lt_of_le hs.1 with rfl | hpos
  · rw [eyeVortexY_zero]; ring
  · rw [eyeVortexY_eq_on_Ioo_two_pi ⟨hpos, by linarith [hs.2, Real.pi_pos]⟩,
      abs_of_nonpos (by linarith [hs.2])]; ring

private lemma eyeVortexY_eq_on_Icc_pi_two_pi {s : ℝ}
    (hs : s ∈ Set.Icc Real.pi (2 * Real.pi)) :
    eyeVortexY s = (2 * Real.pi - s) - Real.pi / 2 := by
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · have h := periodic_eyeVortexY 0
    rw [zero_add, eyeVortexY_zero] at h; rw [h]; ring
  · rw [eyeVortexY_eq_on_Ioo_two_pi ⟨by linarith [hs.1, Real.pi_pos], hlt⟩,
      abs_of_nonneg (by linarith [hs.1])]; ring

private lemma eyeVortexY_eq_abs_on_Ioo_pi {s : ℝ} (hs : s ∈ Set.Ioo (-Real.pi) Real.pi) :
    eyeVortexY s = |s| - Real.pi / 2 := by
  rcases le_or_gt 0 s with hnonneg | hneg
  · rw [eyeVortexY_eq_on_Icc_zero_pi ⟨hnonneg, hs.2.le⟩, abs_of_nonneg hnonneg]
  · rw [(periodic_eyeVortexY s).symm,
      eyeVortexY_eq_on_Icc_pi_two_pi ⟨by linarith [hs.1], by linarith⟩, abs_of_neg hneg]; ring

private lemma eyeVortexY_neg (s : ℝ) : eyeVortexY (-s) = eyeVortexY s := by
  let p := 2 * Real.pi
  let k : ℤ := ⌊s / p⌋
  let u : ℝ := s - p * (k : ℝ)
  have hu0 : 0 ≤ u := by
    have hle := Int.floor_le (s / p)
    rwa [le_div_iff₀ Real.two_pi_pos, mul_comm, ← sub_nonneg] at hle
  have hu_lt : u < p := by
    have hlt := Int.lt_floor_add_one (s / p)
    rw [div_lt_iff₀ Real.two_pi_pos] at hlt; dsimp [u, k]; linarith
  have hs_shift : eyeVortexY s = eyeVortexY u := by
    simpa [u, p, sub_eq_add_neg, mul_comm] using (periodic_eyeVortexY.int_mul (-k) s).symm
  have hns_shift : eyeVortexY (-s) = eyeVortexY (-u) := by
    have hper := (periodic_eyeVortexY.int_mul k (-s)).symm
    rwa [show -s + (k : ℝ) * p = -u by dsimp [u]; ring] at hper
  rw [hs_shift, hns_shift]
  rcases eq_or_lt_of_le hu0 with hu_eq | hu_pos
  · rw [← hu_eq, neg_zero]
  · rw [← periodic_eyeVortexY (-u), show -u + 2 * Real.pi = p - u by dsimp [p]; ring,
      eyeVortexY_eq_on_Ioo_two_pi ⟨by linarith, by linarith⟩,
      eyeVortexY_eq_on_Ioo_two_pi ⟨hu_pos, hu_lt⟩, ← abs_neg (p - u - Real.pi)]
    congr 2; dsimp [p]; ring

private lemma continuous_eyeVortexY : Continuous eyeVortexY := by
  rw [continuous_iff_continuousAt]; intro s
  let p := 2 * Real.pi
  let k : ℤ := ⌊s / p⌋
  let u : ℝ := s - p * (k : ℝ)
  have hu_lt : u < p := by
    have hlt := Int.lt_floor_add_one (s / p)
    rw [div_lt_iff₀ Real.two_pi_pos] at hlt; dsimp [u, k]; linarith
  have hshift : eyeVortexY = fun x ↦ eyeVortexY (x - p * (k : ℝ)) := funext fun x ↦ by
    simpa [p, sub_eq_add_neg, mul_comm] using (periodic_eyeVortexY.int_mul (-k) x).symm
  suffices hu_cont : ContinuousAt eyeVortexY u by
    rw [hshift]
    exact ContinuousAt.comp (g := eyeVortexY) (f := fun x ↦ x - p * (k : ℝ)) hu_cont
      (continuousAt_id.sub continuousAt_const)
  rcases lt_or_ge u (Real.pi / 2) with hsmall | hlarge
  · have hev : eyeVortexY =ᶠ[nhds u] fun x ↦ |x| - Real.pi / 2 :=
      Filter.eventually_of_mem
        (Ioo_mem_nhds (by linarith [Int.floor_le (s / p),
          (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (s / p)), Real.pi_pos])
          (by linarith [Real.pi_pos]))
        fun _ hx ↦ eyeVortexY_eq_abs_on_Ioo_pi hx
    exact (continuous_abs.sub continuous_const).continuousAt.congr hev.symm
  · have hev : eyeVortexY =ᶠ[nhds u] fun x ↦ Real.pi / 2 - |x - Real.pi| :=
      Filter.eventually_of_mem (Ioo_mem_nhds (by linarith [Real.pi_pos]) hu_lt)
        fun _ hx ↦ eyeVortexY_eq_on_Ioo_two_pi hx
    exact (continuous_const.sub (continuous_id.sub continuous_const).abs).continuousAt.congr
      hev.symm

/-- Full `2π`-periodic closed eye-shaped vortex curve obtained from `eyeShapedVortexHalf` on
`[0, π]` by reflection across `x₁ = 0` on `[π, 2π]` (`\label{eq:eye_vortex}`,
`eye_shaped_vortex.tex` lines 16–21). -/
noncomputable def eyeShapedVortex (b θ s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3Mk (b * Real.sin s)
    (Real.pi / 2 - |s - 2 * Real.pi * (⌊s / (2 * Real.pi)⌋ : ℝ) - Real.pi|)
    (-b * Real.sqrt (eyeVortexRadicand b θ) * Real.cos s)

lemma eyeShapedVortex_def (b θ s : ℝ) :
    eyeShapedVortex b θ s =
      vec3Mk (b * Real.sin s)
        (Real.pi / 2 - |s - 2 * Real.pi * (⌊s / (2 * Real.pi)⌋ : ℝ) - Real.pi|)
        (-b * Real.sqrt (eyeVortexRadicand b θ) * Real.cos s) := by rfl

private lemma eyeShapedVortex_eq_eyeVortexY (b θ s : ℝ) :
    eyeShapedVortex b θ s =
      vec3Mk (b * Real.sin s) (eyeVortexY s)
        (-b * Real.sqrt (eyeVortexRadicand b θ) * Real.cos s) := by rfl

/-- `2π`-periodicity of `eyeShapedVortex b θ`. -/
theorem periodic_eyeShapedVortex (b θ : ℝ) :
    Function.Periodic (eyeShapedVortex b θ) (2 * Real.pi) :=
  fun s ↦ by simp only [eyeShapedVortex_eq_eyeVortexY, Real.sin_add_two_pi, periodic_eyeVortexY s,
    Real.cos_add_two_pi]

/-- Global continuity of the closed curve `eyeShapedVortex b θ`. -/
theorem continuous_eyeShapedVortex (b θ : ℝ) : Continuous (eyeShapedVortex b θ) := by
  have heq : eyeShapedVortex b θ = fun s ↦
      (b * Real.sin s) • e₁ + eyeVortexY s • e₂ +
        (-b * Real.sqrt (eyeVortexRadicand b θ) * Real.cos s) • e₃ :=
    funext fun s ↦ (eyeShapedVortex_eq_eyeVortexY b θ s).trans (vec3Mk_eq_basis _ _ _)
  rw [heq]
  exact ((((continuous_const.mul Real.continuous_sin).smul continuous_const).add
    (continuous_eyeVortexY.smul continuous_const)).add
    ((continuous_const.mul Real.continuous_cos).smul continuous_const))

/-- On `[0, π]`, `eyeShapedVortex b θ` agrees with the printed formula `eyeShapedVortexHalf b θ`. -/
theorem eyeShapedVortex_eq_half {b θ s : ℝ} (hs : s ∈ Set.Icc 0 Real.pi) :
    eyeShapedVortex b θ s = eyeShapedVortexHalf b θ s := by
  rw [eyeShapedVortex_eq_eyeVortexY, eyeVortexY_eq_on_Icc_zero_pi hs, eyeShapedVortexHalf_def]

/-- On `[π, 2π]`, `eyeShapedVortex b θ` is the reflection across `x₁ = 0` of
`eyeShapedVortexHalf b θ (2π - s)`. -/
theorem eyeShapedVortex_eq_reflectX1_half {b θ s : ℝ}
    (hs : s ∈ Set.Icc Real.pi (2 * Real.pi)) :
    eyeShapedVortex b θ s = reflectX1 (eyeShapedVortexHalf b θ (2 * Real.pi - s)) := by
  rw [eyeShapedVortex_eq_eyeVortexY, eyeVortexY_eq_on_Icc_pi_two_pi hs, eyeShapedVortexHalf_def]
  apply vec3_ext <;> simp [Real.sin_two_pi_sub, Real.cos_two_pi_sub]

/-- Reflection symmetry `X(-s) = reflectX1 (X(s))` of `eyeShapedVortex b θ` across `x₁ = 0`. -/
theorem eyeShapedVortex_neg (b θ s : ℝ) :
    eyeShapedVortex b θ (-s) = reflectX1 (eyeShapedVortex b θ s) := by
  rw [eyeShapedVortex_eq_eyeVortexY, eyeShapedVortex_eq_eyeVortexY, eyeVortexY_neg]
  apply vec3_ext <;> simp

/-- Reflection symmetry `X(2π - s) = reflectX1 (X(s))` of `eyeShapedVortex b θ`. -/
theorem eyeShapedVortex_two_pi_sub (b θ s : ℝ) :
    eyeShapedVortex b θ (2 * Real.pi - s) = reflectX1 (eyeShapedVortex b θ s) := by
  rw [show 2 * Real.pi - s = -s + 2 * Real.pi by ring, periodic_eyeShapedVortex b θ (-s),
    eyeShapedVortex_neg]

/-- Nonzero scalar triple product among the points `s = 0, π / 3, π / 2, 3π / 2` of
`eyeShapedVortex b θ` whenever `b > 0` and `eyeVortexRadicand b θ > 0`. -/
theorem eyeShapedVortex_scalarTriple_ne_zero {b θ : ℝ}
    (hb : 0 < b) (hrad : 0 < eyeVortexRadicand b θ) :
    let X := eyeShapedVortex b θ
    inner ℝ (X (Real.pi / 3) - X 0)
      (vec3Cross (X (Real.pi / 2) - X 0) (X (3 * Real.pi / 2) - X 0)) ≠ 0 := by
  intro X
  have hp0 : X 0 = eyeShapedVortexHalf b θ 0 :=
    eyeShapedVortex_eq_half ⟨le_rfl, Real.pi_pos.le⟩
  have hp1 : X (Real.pi / 3) = eyeShapedVortexHalf b θ (Real.pi / 3) :=
    eyeShapedVortex_eq_half ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hp2 : X (Real.pi / 2) = eyeShapedVortexHalf b θ (Real.pi / 2) :=
    eyeShapedVortex_eq_half ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hp3 : X (3 * Real.pi / 2) = reflectX1 (eyeShapedVortexHalf b θ (Real.pi / 2)) := by
    have h := eyeShapedVortex_eq_reflectX1_half (b := b) (θ := θ) (s := 3 * Real.pi / 2)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rwa [show 2 * Real.pi - 3 * Real.pi / 2 = Real.pi / 2 by ring] at h
  have hval : inner ℝ (X (Real.pi / 3) - X 0)
      (vec3Cross (X (Real.pi / 2) - X 0) (X (3 * Real.pi / 2) - X 0)) =
      -(Real.pi * b ^ 2 * Real.sqrt (eyeVortexRadicand b θ) / 6) := by
    rw [hp0, hp1, hp2, hp3, inner_vec3]
    simp [eyeShapedVortexHalf_def, Real.cos_pi_div_three]; ring
  rw [hval]
  exact neg_ne_zero.mpr (div_pos (mul_pos (mul_pos Real.pi_pos (sq_pos_of_pos hb))
    (Real.sqrt_pos.mpr hrad)) (by norm_num)).ne'

/-- Non-planarity of `eyeShapedVortex b θ` in `ℝ³` (`eye_shaped_vortex.tex`, lines 7–8): no
affine plane `{x | ⟨n, x⟩ = d}` with `n ≠ 0` contains the curve when `b > 0` and
`eyeVortexRadicand b θ > 0`. -/
theorem eyeShapedVortex_not_coplanar {b θ : ℝ}
    (hb : 0 < b) (hrad : 0 < eyeVortexRadicand b θ) :
    ¬ ∃ (n : EuclideanSpace ℝ (Fin 3)) (d : ℝ),
      n ≠ 0 ∧ ∀ s, inner ℝ n (eyeShapedVortex b θ s) = d := by
  rintro ⟨n, d, hn_ne, hplane⟩
  let X := eyeShapedVortex b θ
  have horth : ∀ s, inner ℝ n (X s - X 0) = 0 := fun s ↦ by
    rw [inner_sub_right, hplane s, hplane 0, sub_self]
  have h1 := horth (Real.pi / 2)
  have h2 := horth (3 * Real.pi / 2)
  have h3 := horth (Real.pi / 3)
  have hp0 : X 0 = eyeShapedVortexHalf b θ 0 := eyeShapedVortex_eq_half ⟨le_rfl, Real.pi_pos.le⟩
  have hp1 : X (Real.pi / 3) = eyeShapedVortexHalf b θ (Real.pi / 3) :=
    eyeShapedVortex_eq_half ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hp2 : X (Real.pi / 2) = eyeShapedVortexHalf b θ (Real.pi / 2) :=
    eyeShapedVortex_eq_half ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hp3 : X (3 * Real.pi / 2) = reflectX1 (eyeShapedVortexHalf b θ (Real.pi / 2)) := by
    have h := eyeShapedVortex_eq_reflectX1_half (b := b) (θ := θ) (s := 3 * Real.pi / 2)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rwa [show 2 * Real.pi - 3 * Real.pi / 2 = Real.pi / 2 by ring] at h
  rw [hp0, hp2, inner_vec3] at h1
  rw [hp0, hp3, inner_vec3] at h2
  rw [hp0, hp1, inner_vec3] at h3
  simp only [eyeShapedVortexHalf_def, PiLp.sub_apply, reflectX1_apply_zero, reflectX1_apply_one,
    reflectX1_apply_two, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two, Real.sin_zero,
    Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.cos_pi_div_three] at h1 h2 h3
  have hc_pos : 0 < b * Real.sqrt (eyeVortexRadicand b θ) := mul_pos hb (Real.sqrt_pos.mpr hrad)
  have hn0 : n 0 = 0 := (mul_eq_zero.mp (show 2 * b * n 0 = 0 by linarith)).resolve_left
    (mul_pos two_pos hb).ne'
  rw [hn0] at h1 h3
  have hn2 : n 2 = 0 := (mul_eq_zero.mp
    (show -(b * Real.sqrt (eyeVortexRadicand b θ) / 6) * n 2 = 0 by linarith)).resolve_left
    (neg_ne_zero.mpr (div_pos hc_pos (by norm_num)).ne')
  rw [hn2] at h1
  have hn1 : n 1 = 0 := (mul_eq_zero.mp (show n 1 * (Real.pi / 2) = 0 by linarith)).resolve_right
    (half_pos Real.pi_pos).ne'
  exact hn_ne (vec3_ext hn0 hn1 hn2)

/-- Right-hand tangent vector `(b, 1, 0)` of `eyeShapedVortex b θ` at the corner `s = 0`. -/
theorem hasDerivWithinAt_eyeShapedVortex_zero_Ici (b θ : ℝ) :
    HasDerivWithinAt (eyeShapedVortex b θ) (vec3Mk b 1 0) (Set.Ici 0) 0 := by
  have hd : HasDerivAt (eyeShapedVortexHalf b θ) (vec3Mk b 1 0) 0 :=
    hasDerivAt_vec3Mk (by simpa using (Real.hasDerivAt_sin 0).const_mul b)
      (by simpa using (hasDerivAt_id (0 : ℝ)).sub_const (Real.pi / 2))
      (by simpa using (Real.hasDerivAt_cos 0).const_mul (-b * Real.sqrt (eyeVortexRadicand b θ)))
  have hnhds : Set.Icc (0 : ℝ) Real.pi ∈ nhdsWithin 0 (Set.Ici 0) := by
    rw [← Set.Ici_inter_Iic]
    exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds Real.pi_pos))
  exact hd.hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem hnhds fun _ hs ↦ eyeShapedVortex_eq_half hs)
    (eyeShapedVortex_eq_half ⟨le_rfl, Real.pi_pos.le⟩)

/-- Left-hand tangent vector `(b, -1, 0)` of `eyeShapedVortex b θ` at the corner `s = 0`. -/
theorem hasDerivWithinAt_eyeShapedVortex_zero_Iic (b θ : ℝ) :
    HasDerivWithinAt (eyeShapedVortex b θ) (vec3Mk b (-1) 0) (Set.Iic 0) 0 := by
  let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
    vec3Mk (b * Real.sin s) (-s - Real.pi / 2)
      (-b * Real.sqrt (eyeVortexRadicand b θ) * Real.cos s)
  have hd : HasDerivAt g (vec3Mk b (-1) 0) 0 :=
    hasDerivAt_vec3Mk (by simpa using (Real.hasDerivAt_sin 0).const_mul b)
      (by simpa using (hasDerivAt_id (0 : ℝ)).neg.sub_const (Real.pi / 2))
      (by simpa using (Real.hasDerivAt_cos 0).const_mul (-b * Real.sqrt (eyeVortexRadicand b θ)))
  have heq : Set.EqOn (eyeShapedVortex b θ) g (Set.Icc (-(Real.pi / 2)) 0) := fun s hs ↦ by
    rw [eyeShapedVortex_eq_eyeVortexY, eyeVortexY_eq_abs_on_Ioo_pi
      ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2, Real.pi_pos]⟩, abs_of_nonpos hs.2]
  have hnhds : Set.Icc (-(Real.pi / 2)) (0 : ℝ) ∈ nhdsWithin 0 (Set.Iic 0) := by
    rw [← Set.Ici_inter_Iic]
    exact inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds (neg_lt_zero.mpr (half_pos Real.pi_pos))))
      self_mem_nhdsWithin
  exact hd.hasDerivWithinAt.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds heq)
    (heq ⟨by linarith [Real.pi_pos], le_rfl⟩)

/-- Opening-angle cosine between the outgoing branch tangents `derivWithin ... (Ici 0) 0` and
`-derivWithin ... (Iic 0) 0` of the printed `eyeShapedVortex b θ` at the corner `s = 0`:
because `(-c cos s)'|_{s=0} = 0`, it equals `(1 - b²) / (1 + b²)` independent of `θ`. -/
theorem eyeShapedVortex_corner_opening_cos (b θ : ℝ) :
    let v_pos := derivWithin (eyeShapedVortex b θ) (Set.Ici 0) 0
    let v_neg := -derivWithin (eyeShapedVortex b θ) (Set.Iic 0) 0
    inner ℝ v_pos v_neg / (‖v_pos‖ * ‖v_neg‖) = (1 - b ^ 2) / (1 + b ^ 2) := by
  intro v_pos v_neg
  have hvp : v_pos = vec3Mk b 1 0 :=
    (hasDerivWithinAt_eyeShapedVortex_zero_Ici b θ).derivWithin (uniqueDiffWithinAt_Ici 0)
  have hvn : v_neg = vec3Mk (-b) 1 0 := by
    dsimp only [v_neg]
    rw [(hasDerivWithinAt_eyeShapedVortex_zero_Iic b θ).derivWithin (uniqueDiffWithinAt_Iic 0)]
    apply vec3_ext <;> simp
  have hnsq1 : ‖vec3Mk b 1 0‖ ^ 2 = 1 + b ^ 2 := by rw [norm_sq_vec3]; simp; ring
  have hnsq2 : ‖vec3Mk (-b) 1 0‖ ^ 2 = 1 + b ^ 2 := by rw [norm_sq_vec3]; simp; ring
  have hneq : ‖vec3Mk (-b) 1 0‖ = ‖vec3Mk b 1 0‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnsq2.trans hnsq1.symm)
  rw [hvp, hvn, hneq, ← sq, hnsq1, inner_vec3]
  simp; ring

/-- Benchmark counterexample (`b = 2 / 5`, `θ = π / 6`, `eye_shaped_vortex.tex` lines 16–20, 47,
67): `eyeVortexRadicand (2 / 5) (π / 6) > 0`, yet the corner opening-angle cosine of the printed
`eyeShapedVortex (2 / 5) (π / 6)` at `s = 0` is `21 / 29 ≠ cos(π / 6)`. -/
theorem errata_eyeShapedVortex_corner_angle_counterexample :
    let v_pos := derivWithin (eyeShapedVortex (2 / 5) (Real.pi / 6)) (Set.Ici 0) 0
    let v_neg := -derivWithin (eyeShapedVortex (2 / 5) (Real.pi / 6)) (Set.Iic 0) 0
    0 < eyeVortexRadicand (2 / 5) (Real.pi / 6) ∧
      inner ℝ v_pos v_neg / (‖v_pos‖ * ‖v_neg‖) = 21 / 29 ∧
      inner ℝ v_pos v_neg / (‖v_pos‖ * ‖v_neg‖) ≠ Real.cos (Real.pi / 6) := by
  intro v_pos v_neg
  have hcos : inner ℝ v_pos v_neg / (‖v_pos‖ * ‖v_neg‖) = 21 / 29 := by
    rw [eyeShapedVortex_corner_opening_cos]; norm_num
  refine ⟨eyeVortexRadicand_benchmark_pos, hcos, ?_⟩
  rw [hcos, Real.cos_pi_div_six]
  intro heq
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq
  norm_num [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq

/-- Repaired half-arch `[0, π]` parameterization of the eye-shaped vortex replacing `cos s` by
`sin s` in `x₃` so that the corner at `s = 0` has opening angle `θ`. -/
noncomputable def repairedEyeShapedVortexHalf (b θ s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3Mk (b * Real.sin s) (s - Real.pi / 2)
    (-b * Real.sqrt (eyeVortexRadicand b θ) * Real.sin s)

lemma repairedEyeShapedVortexHalf_def (b θ s : ℝ) :
    repairedEyeShapedVortexHalf b θ s =
      vec3Mk (b * Real.sin s) (s - Real.pi / 2)
        (-b * Real.sqrt (eyeVortexRadicand b θ) * Real.sin s) := by rfl

/-- Repaired full `2π`-periodic reflected eye-shaped vortex obtained from
`repairedEyeShapedVortexHalf` on `[0, π]` by `reflectX1` across `x₁ = 0` on `[π, 2π]`. -/
noncomputable def repairedEyeShapedVortex (b θ s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3Mk (b * Real.sin s)
    (Real.pi / 2 - |s - 2 * Real.pi * (⌊s / (2 * Real.pi)⌋ : ℝ) - Real.pi|)
    (-b * Real.sqrt (eyeVortexRadicand b θ) * |Real.sin s|)

lemma repairedEyeShapedVortex_def (b θ s : ℝ) :
    repairedEyeShapedVortex b θ s =
      vec3Mk (b * Real.sin s)
        (Real.pi / 2 - |s - 2 * Real.pi * (⌊s / (2 * Real.pi)⌋ : ℝ) - Real.pi|)
        (-b * Real.sqrt (eyeVortexRadicand b θ) * |Real.sin s|) := by rfl

private lemma repairedEyeShapedVortex_eq_eyeVortexY (b θ s : ℝ) :
    repairedEyeShapedVortex b θ s =
      vec3Mk (b * Real.sin s) (eyeVortexY s)
        (-b * Real.sqrt (eyeVortexRadicand b θ) * |Real.sin s|) := by rfl

/-- `2π`-periodicity, global continuity, half-arch agreement on `[0, π]`, and `reflectX1`
reflection symmetry of `repairedEyeShapedVortex b θ`. -/
theorem repairedEyeShapedVortex_properties (b θ : ℝ) :
    Function.Periodic (repairedEyeShapedVortex b θ) (2 * Real.pi) ∧
      Continuous (repairedEyeShapedVortex b θ) ∧
      (∀ s ∈ Set.Icc 0 Real.pi,
        repairedEyeShapedVortex b θ s = repairedEyeShapedVortexHalf b θ s) ∧
      (∀ s ∈ Set.Icc Real.pi (2 * Real.pi),
        repairedEyeShapedVortex b θ s =
          reflectX1 (repairedEyeShapedVortexHalf b θ (2 * Real.pi - s))) ∧
      (∀ s, repairedEyeShapedVortex b θ (-s) = reflectX1 (repairedEyeShapedVortex b θ s)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s
    simp only [repairedEyeShapedVortex_eq_eyeVortexY, Real.sin_add_two_pi, periodic_eyeVortexY s]
  · have heq : repairedEyeShapedVortex b θ = fun s ↦
        (b * Real.sin s) • e₁ + eyeVortexY s • e₂ +
          (-b * Real.sqrt (eyeVortexRadicand b θ) * |Real.sin s|) • e₃ :=
      funext fun s ↦ (repairedEyeShapedVortex_eq_eyeVortexY b θ s).trans (vec3Mk_eq_basis _ _ _)
    rw [heq]
    exact ((((continuous_const.mul Real.continuous_sin).smul continuous_const).add
      (continuous_eyeVortexY.smul continuous_const)).add
      ((continuous_const.mul Real.continuous_sin.abs).smul continuous_const))
  · intro s hs
    rw [repairedEyeShapedVortex_eq_eyeVortexY, eyeVortexY_eq_on_Icc_zero_pi hs,
      repairedEyeShapedVortexHalf_def, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hs)]
  · intro s hs
    have h2s : 2 * Real.pi - s ∈ Set.Icc 0 Real.pi := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hsin : |Real.sin s| = Real.sin (2 * Real.pi - s) := by
      have hs_eq : Real.sin (2 * Real.pi - s) = -Real.sin s := by simp [Real.sin_two_pi_sub]
      have hnn := Real.sin_nonneg_of_mem_Icc h2s
      rw [hs_eq, abs_of_nonpos (by linarith)]
    rw [repairedEyeShapedVortex_eq_eyeVortexY, eyeVortexY_eq_on_Icc_pi_two_pi hs,
      repairedEyeShapedVortexHalf_def, hsin]
    apply vec3_ext <;> simp [Real.sin_two_pi_sub]
  · intro s
    rw [repairedEyeShapedVortex_eq_eyeVortexY, repairedEyeShapedVortex_eq_eyeVortexY,
      eyeVortexY_neg]
    apply vec3_ext <;> simp

/-- Genuine 3D non-planarity of `repairedEyeShapedVortex b θ` whenever `b > 0` and
`eyeVortexRadicand b θ > 0`. -/
theorem repairedEyeShapedVortex_not_coplanar {b θ : ℝ}
    (hb : 0 < b) (hrad : 0 < eyeVortexRadicand b θ) :
    ¬ ∃ (n : EuclideanSpace ℝ (Fin 3)) (d : ℝ),
      n ≠ 0 ∧ ∀ s, inner ℝ n (repairedEyeShapedVortex b θ s) = d := by
  rintro ⟨n, d, hn_ne, hplane⟩
  let X := repairedEyeShapedVortex b θ
  obtain ⟨_, _, hhalf, hrefl, _⟩ := repairedEyeShapedVortex_properties b θ
  have horth : ∀ s, inner ℝ n (X s - X 0) = 0 := fun s ↦ by
    rw [inner_sub_right, hplane s, hplane 0, sub_self]
  have h1 := horth (Real.pi / 2)
  have h2 := horth (3 * Real.pi / 2)
  have h3 := horth (Real.pi / 6)
  have hp0 : X 0 = repairedEyeShapedVortexHalf b θ 0 := hhalf 0 ⟨le_rfl, Real.pi_pos.le⟩
  have hp1 : X (Real.pi / 6) = repairedEyeShapedVortexHalf b θ (Real.pi / 6) :=
    hhalf _ ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hp2 : X (Real.pi / 2) = repairedEyeShapedVortexHalf b θ (Real.pi / 2) :=
    hhalf _ ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hp3 : X (3 * Real.pi / 2) = reflectX1 (repairedEyeShapedVortexHalf b θ (Real.pi / 2)) := by
    have h := hrefl (3 * Real.pi / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rwa [show 2 * Real.pi - 3 * Real.pi / 2 = Real.pi / 2 by ring] at h
  rw [hp0, hp2, inner_vec3] at h1
  rw [hp0, hp3, inner_vec3] at h2
  rw [hp0, hp1, inner_vec3] at h3
  simp only [repairedEyeShapedVortexHalf_def, PiLp.sub_apply, reflectX1_apply_zero,
    reflectX1_apply_one, reflectX1_apply_two, vec3Mk_apply_zero, vec3Mk_apply_one,
    vec3Mk_apply_two, Real.sin_zero, Real.sin_pi_div_two, Real.sin_pi_div_six] at h1 h2 h3
  have hc_pos : 0 < b * Real.sqrt (eyeVortexRadicand b θ) := mul_pos hb (Real.sqrt_pos.mpr hrad)
  have hn0 : n 0 = 0 := (mul_eq_zero.mp (show 2 * b * n 0 = 0 by linarith)).resolve_left
    (mul_pos two_pos hb).ne'
  rw [hn0] at h1 h3
  have hn1 : n 1 = 0 := (mul_eq_zero.mp (show (Real.pi / 12) * n 1 = 0 by linarith)).resolve_left
    (div_pos Real.pi_pos (by norm_num)).ne'
  rw [hn1] at h1
  have hn2 : n 2 = 0 := (mul_eq_zero.mp
    (show -(b * Real.sqrt (eyeVortexRadicand b θ)) * n 2 = 0 by linarith)).resolve_left
    (neg_ne_zero.mpr hc_pos.ne')
  exact hn_ne (vec3_ext hn0 hn1 hn2)

/-- Right-hand tangent vector `(b, 1, -c)` of `repairedEyeShapedVortex b θ` at `s = 0`. -/
theorem hasDerivWithinAt_repairedEyeShapedVortex_zero_Ici (b θ : ℝ) :
    HasDerivWithinAt (repairedEyeShapedVortex b θ)
      (vec3Mk b 1 (-b * Real.sqrt (eyeVortexRadicand b θ))) (Set.Ici 0) 0 := by
  have hd : HasDerivAt (repairedEyeShapedVortexHalf b θ)
      (vec3Mk b 1 (-b * Real.sqrt (eyeVortexRadicand b θ))) 0 :=
    hasDerivAt_vec3Mk (by simpa using (Real.hasDerivAt_sin 0).const_mul b)
      (by simpa using (hasDerivAt_id (0 : ℝ)).sub_const (Real.pi / 2))
      (by simpa using (Real.hasDerivAt_sin 0).const_mul (-b * Real.sqrt (eyeVortexRadicand b θ)))
  have hnhds : Set.Icc (0 : ℝ) Real.pi ∈ nhdsWithin 0 (Set.Ici 0) := by
    rw [← Set.Ici_inter_Iic]
    exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds Real.pi_pos))
  exact hd.hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem hnhds fun s hs ↦ (repairedEyeShapedVortex_properties b θ).2.2.1 s hs)
    ((repairedEyeShapedVortex_properties b θ).2.2.1 0 ⟨le_rfl, Real.pi_pos.le⟩)

/-- Left-hand tangent vector `(b, -1, c)` of `repairedEyeShapedVortex b θ` at the corner `s = 0`. -/
theorem hasDerivWithinAt_repairedEyeShapedVortex_zero_Iic (b θ : ℝ) :
    HasDerivWithinAt (repairedEyeShapedVortex b θ)
      (vec3Mk b (-1) (b * Real.sqrt (eyeVortexRadicand b θ))) (Set.Iic 0) 0 := by
  let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
    vec3Mk (b * Real.sin s) (-s - Real.pi / 2)
      (b * Real.sqrt (eyeVortexRadicand b θ) * Real.sin s)
  have hd : HasDerivAt g (vec3Mk b (-1) (b * Real.sqrt (eyeVortexRadicand b θ))) 0 :=
    hasDerivAt_vec3Mk (by simpa using (Real.hasDerivAt_sin 0).const_mul b)
      (by simpa using (hasDerivAt_id (0 : ℝ)).neg.sub_const (Real.pi / 2))
      (by simpa using (Real.hasDerivAt_sin 0).const_mul (b * Real.sqrt (eyeVortexRadicand b θ)))
  have heq : Set.EqOn (repairedEyeShapedVortex b θ) g (Set.Icc (-(Real.pi / 2)) 0) := fun s hs ↦ by
    have hsin_le : Real.sin s ≤ 0 := by
      have h := Real.sin_nonneg_of_mem_Icc
        (x := -s) ⟨by linarith [hs.2], by linarith [hs.1, Real.pi_pos]⟩
      rw [Real.sin_neg] at h; linarith
    rw [repairedEyeShapedVortex_eq_eyeVortexY, eyeVortexY_eq_abs_on_Ioo_pi
      ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2, Real.pi_pos]⟩, abs_of_nonpos hs.2,
      abs_of_nonpos hsin_le]
    dsimp only [g]
    apply vec3_ext
    · simp
    · simp
    · simp
  have hnhds : Set.Icc (-(Real.pi / 2)) (0 : ℝ) ∈ nhdsWithin 0 (Set.Iic 0) := by
    rw [← Set.Ici_inter_Iic]
    exact inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds (neg_lt_zero.mpr (half_pos Real.pi_pos))))
      self_mem_nhdsWithin
  exact hd.hasDerivWithinAt.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds heq)
    (heq ⟨by linarith [Real.pi_pos], le_rfl⟩)

/-- Three-dimensional inclination identity explaining the vertical amplitude
`c = b √((1 + cos θ) / (1 - cos θ) - 1 / b²)` in `\label{eq:eye_vortex}`: the reflected slope
vectors `(b, 1, -c)` and `(-b, 1, -c)` form angle `θ`. -/
theorem eyeVortex_inclination_cos {b θ : ℝ}
    (hb : 0 < b) (hθ : θ ∈ Set.Ioo 0 Real.pi) (hrad : 0 < eyeVortexRadicand b θ) :
    let c := b * Real.sqrt (eyeVortexRadicand b θ)
    inner ℝ (vec3Mk b 1 (-c)) (vec3Mk (-b) 1 (-c)) /
      (‖vec3Mk b 1 (-c)‖ * ‖vec3Mk (-b) 1 (-c)‖) = Real.cos θ := by
  intro c
  have h1mc_pos : 0 < 1 - Real.cos θ := sub_pos.mpr <| by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      (Set.Ioo_subset_Icc_self hθ) hθ.1
  have hc_sq : c ^ 2 = b ^ 2 * (1 + Real.cos θ) / (1 - Real.cos θ) - 1 := by
    dsimp only [c]; rw [mul_pow, Real.sq_sqrt hrad.le, eyeVortexRadicand_def]
    field_simp [hb.ne', h1mc_pos.ne']
  have hnsq1 : ‖vec3Mk b 1 (-c)‖ ^ 2 = 2 * b ^ 2 / (1 - Real.cos θ) := by
    rw [norm_sq_vec3]; simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two, one_pow,
      neg_sq]
    rw [hc_sq]; field_simp [h1mc_pos.ne']; ring
  have hnsq2 : ‖vec3Mk (-b) 1 (-c)‖ ^ 2 = 2 * b ^ 2 / (1 - Real.cos θ) := by
    rw [norm_sq_vec3]; simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two, one_pow,
      neg_sq]
    rw [hc_sq]; field_simp [h1mc_pos.ne']; ring
  have hnorm_eq : ‖vec3Mk (-b) 1 (-c)‖ = ‖vec3Mk b 1 (-c)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnsq2.trans hnsq1.symm)
  rw [hnorm_eq, ← sq, hnsq1, inner_vec3]
  simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
  have hnum : b * -b + 1 * 1 + -c * -c = 2 * b ^ 2 * Real.cos θ / (1 - Real.cos θ) := by
    rw [neg_mul_neg, ← sq c, hc_sq]; field_simp [h1mc_pos.ne']; ring
  rw [hnum]; field_simp [hb.ne', h1mc_pos.ne']

/-- Connected corner-angle theorem on `repairedEyeShapedVortex b θ`: at the corner `s = 0`, the
opening-angle cosine between its outgoing one-sided tangents `derivWithin ... (Ici 0) 0` and
`-derivWithin ... (Iic 0) 0` equals `cos θ`. -/
theorem repairedEyeShapedVortex_corner_opening_cos {b θ : ℝ}
    (hb : 0 < b) (hθ : θ ∈ Set.Ioo 0 Real.pi) (hrad : 0 < eyeVortexRadicand b θ) :
    let v_pos := derivWithin (repairedEyeShapedVortex b θ) (Set.Ici 0) 0
    let v_neg := -derivWithin (repairedEyeShapedVortex b θ) (Set.Iic 0) 0
    inner ℝ v_pos v_neg / (‖v_pos‖ * ‖v_neg‖) = Real.cos θ := by
  intro v_pos v_neg
  have hvp : v_pos = vec3Mk b 1 (-b * Real.sqrt (eyeVortexRadicand b θ)) :=
    (hasDerivWithinAt_repairedEyeShapedVortex_zero_Ici b θ).derivWithin (uniqueDiffWithinAt_Ici 0)
  have hvn : v_neg = vec3Mk (-b) 1 (-b * Real.sqrt (eyeVortexRadicand b θ)) := by
    dsimp only [v_neg]
    rw [(hasDerivWithinAt_repairedEyeShapedVortex_zero_Iic b θ).derivWithin
      (uniqueDiffWithinAt_Iic 0)]
    apply vec3_ext <;> simp
  rw [hvp, hvn, show -b * Real.sqrt (eyeVortexRadicand b θ) =
      -(b * Real.sqrt (eyeVortexRadicand b θ)) by ring]
  exact eyeVortex_inclination_cos hb hθ hrad

end EyeShapedVortex

section RiemannNDF

/-- Riemann's non-differentiable function `ℛ(t) = ∑_{k=1}^∞ e^{i t k²} / k²`
(`\label{eq:rndf}`, `eye_shaped_vortex.tex` line 27), indexed without zero denominators via
`k + 1`. -/
noncomputable def riemannNDF (t : ℝ) : ℂ :=
  ∑' k : ℕ, Complex.exp (Complex.I * (t : ℂ) * ((k + 1 : ℕ) : ℂ) ^ 2) / ((k + 1 : ℕ) : ℂ) ^ 2

lemma riemannNDF_def (t : ℝ) :
    riemannNDF t =
      ∑' k : ℕ,
        Complex.exp (Complex.I * (t : ℂ) * ((k + 1 : ℕ) : ℂ) ^ 2) / ((k + 1 : ℕ) : ℂ) ^ 2 := by
  rfl

private lemma hasSum_inv_nat_succ_sq :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two

private lemma norm_riemannNDF_term (t : ℝ) (k : ℕ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * ((k + 1 : ℕ) : ℂ) ^ 2) / ((k + 1 : ℕ) : ℂ) ^ 2‖ =
      1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
  have hexp : Complex.I * (t : ℂ) * ((k + 1 : ℕ) : ℂ) ^ 2 =
      ((t * ((k + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_div, hexp, Complex.norm_exp_ofReal_mul_I, norm_pow, Complex.norm_natCast]

/-- Absolute summability of the series defining `riemannNDF t` for every `t : ℝ`. -/
theorem summable_riemannNDF_term (t : ℝ) :
    Summable fun k : ℕ ↦
      Complex.exp (Complex.I * (t : ℂ) * ((k + 1 : ℕ) : ℂ) ^ 2) / ((k + 1 : ℕ) : ℂ) ^ 2 :=
  Summable.of_norm <| by simp_rw [norm_riemannNDF_term]; exact hasSum_inv_nat_succ_sq.summable

/-- Global continuity of `riemannNDF` by uniform Weierstrass M-test against `∑ 1 / (k + 1)²`. -/
theorem continuous_riemannNDF : Continuous riemannNDF :=
  continuous_tsum (fun _ ↦ by fun_prop) hasSum_inv_nat_succ_sq.summable
    fun k t ↦ (norm_riemannNDF_term t k).le

/-- `2π`-periodicity of `riemannNDF`. -/
theorem periodic_riemannNDF : Function.Periodic riemannNDF (2 * Real.pi) := by
  intro t; simp only [riemannNDF_def]; congr 1; ext k; congr 1
  have harg : Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) * ((k + 1 : ℕ) : ℂ) ^ 2 =
      Complex.I * (t : ℂ) * ((k + 1 : ℕ) : ℂ) ^ 2 +
        (((k + 1) ^ 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Evaluation `riemannNDF 0 = π² / 6` via Euler's Basel identity. -/
theorem riemannNDF_zero : riemannNDF 0 = (Real.pi ^ 2 / 6 : ℂ) := by
  rw [riemannNDF_def]
  have hterm : (fun k : ℕ ↦
      Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * ((k + 1 : ℕ) : ℂ) ^ 2) /
        ((k + 1 : ℕ) : ℂ) ^ 2) =
      fun k : ℕ ↦ ((1 / ((k + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) := funext fun _ ↦ by simp
  rw [hterm, (Complex.hasSum_ofReal.mpr hasSum_inv_nat_succ_sq).tsum_eq]
  push_cast; rfl

end RiemannNDF

section FluidImpulseAndPlanarity

/-- Localized fluid impulse `(1 / 2) ∫_{-l/2}^{l/2} (γ(q) - X₀) ∧ γ'(q) dq` over an arc-parameter
window of length `l` (`\label{eq:fluid_impulse}`, `eye_shaped_vortex.tex` line 65). -/
noncomputable def fluidImpulse (l : ℝ) (X₀ : EuclideanSpace ℝ (Fin 3))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • ∫ q in (-l / 2)..(l / 2), vec3Cross (γ q - X₀) (deriv γ q)

lemma fluidImpulse_def (l : ℝ) (X₀ : EuclideanSpace ℝ (Fin 3))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    fluidImpulse l X₀ γ =
      (1 / 2 : ℝ) • ∫ q in (-l / 2)..(l / 2), vec3Cross (γ q - X₀) (deriv γ q) := by rfl

private lemma ae_uIoo_of_uIoc (a b : ℝ) :
    ∀ᵐ q ∂(volume.restrict (Set.uIoc a b)), q ∈ Set.uIoo a b := by
  rw [ae_restrict_iff' measurableSet_uIoc]
  have hnull : volume ({a, b} : Set ℝ) = 0 :=
    ((Set.countable_singleton b).insert a).measure_zero volume
  refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) fun q hq hmem ↦ ?_
  have hqa : q ≠ a := fun h ↦ hq (Set.mem_insert_iff.mpr (Or.inl h))
  have hqb : q ≠ b := fun h ↦ hq (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr h)))
  rcases le_total a b with hab | hba
  · rw [Set.uIoc_of_le hab] at hmem; rw [Set.uIoo_of_le hab]
    exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hqb⟩
  · rw [Set.uIoc_of_ge hba] at hmem; rw [Set.uIoo_of_ge hba]
    exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hqa⟩

private lemma continuous_vec3Cross_uncurry :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      vec3Cross p.1 p.2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ vec3Cross p.1 p.2) =
      fun p ↦ (p.1 1 * p.2 2 - p.1 2 * p.2 1) • e₁ +
        (p.1 2 * p.2 0 - p.1 0 * p.2 2) • e₂ +
        (p.1 0 * p.2 1 - p.1 1 * p.2 0) • e₃ :=
    funext fun p ↦ (vec3Cross_eq_vec3Mk p.1 p.2).trans (vec3Mk_eq_basis _ _ _)
  rw [heq]
  have hc0₁ : Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.1 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_fst
  have hc1₁ : Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.1 1 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_fst
  have hc2₁ : Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.1 2 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_fst
  have hc0₂ : Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.2 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_snd
  have hc1₂ : Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.2 1 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_snd
  have hc2₂ : Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.2 2 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_snd
  fun_prop

private lemma intervalIntegrable_cross_deriv_of_contDiffOn {a b : ℝ} (hab : a ≠ b)
    {X₀ : EuclideanSpace ℝ (Fin 3)} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 1 γ (Set.uIcc a b)) :
    IntervalIntegrable (fun q ↦ vec3Cross (γ q - X₀) (deriv γ q)) volume a b := by
  let s := Set.uIcc a b
  have hlt : min a b < max a b := min_lt_max.mpr hab
  have hcont_d : ContinuousOn (derivWithin γ s) s :=
    hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have hcont_cross : ContinuousOn (fun q ↦ vec3Cross (γ q - X₀) (derivWithin γ s q)) s :=
    continuous_vec3Cross_uncurry.comp_continuousOn
      ((hγ.continuousOn.sub continuousOn_const).prodMk hcont_d)
  refine hcont_cross.intervalIntegrable.congr_ae ?_
  filter_upwards [ae_uIoo_of_uIoc a b] with q hq
  have hnhds : s ∈ nhds q := by
    rcases le_total a b with hle | hge
    · rw [Set.uIoo_of_le hle] at hq; simpa [s, Set.uIcc_of_le hle] using Icc_mem_nhds hq.1 hq.2
    · rw [Set.uIoo_of_ge hge] at hq; simpa [s, Set.uIcc_of_ge hge] using Icc_mem_nhds hq.1 hq.2
  rw [derivWithin_of_mem_nhds hnhds]

private noncomputable def vec3CrossLeftCLM (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := vec3Cross u
      map_add' := vec3Cross_add_right u
      map_smul' := fun _ _ ↦ by simp }

/-- Origin-shift identity for `fluidImpulse` (`eye_shaped_vortex.tex`, lines 69–71): shifting the
reference point from `X₀` to `X₁` changes `fluidImpulse` by
`(1 / 2) (X₀ - X₁) ∧ (γ(l/2) - γ(-l/2))`. -/
theorem fluidImpulse_sub_origin {l : ℝ} {X₀ X₁ : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 1 γ (Set.uIcc (-l / 2) (l / 2))) :
    fluidImpulse l X₁ γ - fluidImpulse l X₀ γ =
      (1 / 2 : ℝ) • vec3Cross (X₀ - X₁) (γ (l / 2) - γ (-l / 2)) := by
  by_cases hab : -l / 2 = l / 2
  · simp [fluidImpulse_def, hab]
  let a := -l / 2
  let b := l / 2
  have hint1 := intervalIntegrable_cross_deriv_of_contDiffOn hab (X₀ := X₁) hγ
  have hint0 := intervalIntegrable_cross_deriv_of_contDiffOn hab (X₀ := X₀) hγ
  have hint_deriv : IntervalIntegrable (deriv γ) volume a b := by
    let s := Set.uIcc a b
    have hcont_d : ContinuousOn (derivWithin γ s) s :=
      hγ.continuousOn_derivWithin (uniqueDiffOn_Icc (min_lt_max.mpr hab)) le_rfl
    refine hcont_d.intervalIntegrable.congr_ae ?_
    filter_upwards [ae_uIoo_of_uIoc a b] with q hq
    have hnhds : s ∈ nhds q := by
      rcases le_total a b with hle | hge
      · rw [Set.uIoo_of_le hle] at hq; simpa [s, Set.uIcc_of_le hle] using Icc_mem_nhds hq.1 hq.2
      · rw [Set.uIoo_of_ge hge] at hq; simpa [s, Set.uIcc_of_ge hge] using Icc_mem_nhds hq.1 hq.2
    exact derivWithin_of_mem_nhds hnhds
  have hdiff_uIoo : ∀ q ∈ Set.uIoo a b, DifferentiableAt ℝ γ q := fun q hq ↦ by
    have hnhds : Set.uIcc a b ∈ nhds q := by
      rcases le_total a b with hle | hge
      · rw [Set.uIoo_of_le hle] at hq; simpa [Set.uIcc_of_le hle] using Icc_mem_nhds hq.1 hq.2
      · rw [Set.uIoo_of_ge hge] at hq; simpa [Set.uIcc_of_ge hge] using Icc_mem_nhds hq.1 hq.2
    exact (hγ.contDiffAt hnhds).differentiableAt one_ne_zero
  have hftc : ∫ q in a..b, deriv γ q = γ b - γ a :=
    intervalIntegral.integral_deriv_eq_sub_uIoo hγ.continuousOn hdiff_uIoo hint_deriv
  rw [fluidImpulse_def, fluidImpulse_def, ← smul_sub, ← intervalIntegral.integral_sub hint1 hint0]
  have hsub_cross : (fun q ↦ vec3Cross (γ q - X₁) (deriv γ q) -
      vec3Cross (γ q - X₀) (deriv γ q)) =
      fun q ↦ vec3CrossLeftCLM (X₀ - X₁) (deriv γ q) := funext fun q ↦ by
    rw [← vec3Cross_sub_left, show (γ q - X₁) - (γ q - X₀) = X₀ - X₁ by abel]; rfl
  rw [hsub_cross, ContinuousLinearMap.intervalIntegral_comp_comm _ hint_deriv, hftc]; rfl

/-- Strict origin-independence of `fluidImpulse` over a full period `l` of a `C¹` `l`-periodic
closed filament (`eye_shaped_vortex.tex`, lines 70–71). -/
theorem fluidImpulse_origin_indep_of_periodic {l : ℝ} {X₀ X₁ : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 1 γ (Set.uIcc (-l / 2) (l / 2)))
    (hper : Function.Periodic γ l) :
    fluidImpulse l X₁ γ = fluidImpulse l X₀ γ := by
  have hsub := fluidImpulse_sub_origin (X₀ := X₀) (X₁ := X₁) hγ
  have hend : γ (l / 2) = γ (-l / 2) := by
    have h := hper (-l / 2)
    rwa [show -l / 2 + l = l / 2 by ring] at h
  rw [hend, sub_self, vec3Cross_zero_right, smul_zero, sub_eq_zero] at hsub
  exact hsub

private lemma deriv_reflectX1_comp' (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    deriv (fun q ↦ reflectX1 (γ q)) s = reflectX1 (deriv γ s) := by
  by_cases hγ : DifferentiableAt ℝ γ s
  · exact deriv_reflectX1 hγ
  · have hnot : ¬ DifferentiableAt ℝ (fun q ↦ reflectX1 (γ q)) s := fun hg ↦
      hγ (by simpa only [reflectX1_reflectX1] using
        (hasDerivAt_reflectX1 hg.hasDerivAt).differentiableAt)
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hγ,
      reflectX1_zero]

private lemma deriv_comp_neg_vec3 (f : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    deriv (fun q ↦ f (-q)) s = -deriv f (-s) := by
  by_cases hf : DifferentiableAt ℝ f (-s)
  · exact ((hf.hasDerivAt.scomp s (hasDerivAt_id s).neg).congr_deriv (by simp)).deriv
  · have hnot : ¬ DifferentiableAt ℝ (fun q ↦ f (-q)) s := fun hg ↦
      hf (by
        have hg' : DifferentiableAt ℝ (fun q ↦ f (-q)) (- -s) := by
          simpa only [neg_neg] using hg
        have hc := (hg'.hasDerivAt.scomp (-s) (hasDerivAt_neg (-s))).differentiableAt
        simpa only [Function.comp_def, neg_neg] using hc)
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hf, neg_zero]

private lemma deriv_neg_eq_neg_reflectX1 {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ q, γ (-q) = reflectX1 (γ q)) (s : ℝ) :
    deriv γ (-s) = -reflectX1 (deriv γ s) := by
  have h := congrArg (fun f ↦ deriv f s) (funext hγ)
  rw [deriv_comp_neg_vec3, deriv_reflectX1_comp'] at h
  rw [← neg_neg (deriv γ (-s)), h]

/-- Reflection equivariance of the local self-induction velocity `liaVelocity` for any curve
satisfying `γ(-q) = reflectX1 (γ q)`. -/
theorem liaVelocity_neg_eq_reflectX1 {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ q, γ (-q) = reflectX1 (γ q)) (s : ℝ) :
    liaVelocity γ (-s) = reflectX1 (liaVelocity γ s) := by
  have hd1_all : ∀ q, deriv γ (-q) = -reflectX1 (deriv γ q) := deriv_neg_eq_neg_reflectX1 hγ
  have hd2 : deriv (deriv γ) (-s) = reflectX1 (deriv (deriv γ) s) := by
    have h := congrArg (fun f ↦ deriv f s) (funext hd1_all)
    have hneg_r : deriv (fun q ↦ -reflectX1 (deriv γ q)) s = -reflectX1 (deriv (deriv γ) s) := by
      change deriv (-(fun q ↦ reflectX1 (deriv γ q))) s = _
      rw [deriv.neg, deriv_reflectX1_comp']
    rw [deriv_comp_neg_vec3, hneg_r] at h
    exact neg_inj.mp h
  have hnorm : ‖deriv γ (-s)‖ = ‖deriv γ s‖ := by rw [hd1_all s, norm_neg, norm_reflectX1]
  have hcross : vec3Cross (-reflectX1 (deriv γ s)) (reflectX1 (deriv (deriv γ) s)) =
      reflectX1 (vec3Cross (deriv γ s) (deriv (deriv γ) s)) := by
    apply vec3_ext <;> simp <;> ring
  rw [liaVelocity_def, liaVelocity_def, hnorm, hd1_all s, hd2, hcross, reflectX1_smul]

/-- Planarity of the localized fluid impulse (`eye_shaped_vortex.tex`, line 99, `ℱ₁(t) = 0`):
for any `x₁`-reflection-symmetric curve `γ(-q) = reflectX1 (γ q)` and any reference origin `X₀`,
the first component of `fluidImpulse l X₀ γ` vanishes. -/
theorem fluidImpulse_apply_zero_of_reflectX1 {l : ℝ} {X₀ : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ q, γ (-q) = reflectX1 (γ q))
    (hint : IntervalIntegrable (fun q ↦ vec3Cross (γ q - X₀) (deriv γ q)) volume (-l / 2) (l / 2)) :
    fluidImpulse l X₀ γ 0 = 0 := by
  let proj0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  have hproj : fluidImpulse l X₀ γ 0 =
      (1 / 2 : ℝ) * ∫ q in (-l / 2)..(l / 2), (vec3Cross (γ q - X₀) (deriv γ q)) 0 := by
    have h := proj0.intervalIntegral_comp_comm hint
    change (1 / 2 : ℝ) * proj0 (∫ q in (-l / 2)..(l / 2), vec3Cross (γ q - X₀) (deriv γ q)) = _
    rw [← h]; rfl
  rw [hproj]
  let g : ℝ → ℝ := fun q ↦ (vec3Cross (γ q - X₀) (deriv γ q)) 0
  have hodd : ∀ q, g (-q) = -g q := fun q ↦ by
    dsimp only [g]; rw [hγ q, deriv_neg_eq_neg_reflectX1 hγ q]; simp
  have hint_neg : ∫ q in (-l / 2)..(l / 2), g (-q) = ∫ q in (-l / 2)..(l / 2), g q := by
    simp [neg_div, intervalIntegral.integral_comp_neg]
  have hodd_eq : ∫ q in (-l / 2)..(l / 2), g (-q) = -(∫ q in (-l / 2)..(l / 2), g q) := by
    simp_rw [hodd]; exact intervalIntegral.integral_neg
  have hzero : ∫ q in (-l / 2)..(l / 2), g q = 0 := by linarith [hint_neg, hodd_eq]
  change (1 / 2 : ℝ) * ∫ q in (-l / 2)..(l / 2), g q = 0
  rw [hzero, mul_zero]

private lemma eyeVortexY_shift_Ico (q : ℝ) :
    ∃ k : ℤ, 0 ≤ q - (2 * Real.pi) * (k : ℝ) ∧ q - (2 * Real.pi) * (k : ℝ) < 2 * Real.pi ∧
      eyeVortexY = fun x ↦ eyeVortexY (x - (2 * Real.pi) * (k : ℝ)) := by
  let p := 2 * Real.pi
  let k : ℤ := ⌊q / p⌋
  refine ⟨k, ?_, ?_, funext fun x ↦ ?_⟩
  · have hle := Int.floor_le (q / p)
    rwa [le_div_iff₀ Real.two_pi_pos, mul_comm, ← sub_nonneg] at hle
  · have hlt := Int.lt_floor_add_one (q / p)
    rw [div_lt_iff₀ Real.two_pi_pos] at hlt; dsimp [k]; linarith
  · simpa [p, sub_eq_add_neg, mul_comm] using (periodic_eyeVortexY.int_mul (-k) x).symm

private lemma abs_eyeVortexY_le_half_pi (q : ℝ) : |eyeVortexY q| ≤ Real.pi / 2 := by
  obtain ⟨k, hu0, hu_lt, hshift⟩ := eyeVortexY_shift_Ico q
  let u := q - (2 * Real.pi) * (k : ℝ)
  have heq : eyeVortexY q = eyeVortexY u := congrFun hshift q
  rw [heq]
  rcases le_or_gt u Real.pi with hle_pi | hgt_pi
  · rw [eyeVortexY_eq_on_Icc_zero_pi ⟨hu0, hle_pi⟩, abs_le]; constructor <;> linarith
  · rw [eyeVortexY_eq_on_Icc_pi_two_pi ⟨hgt_pi.le, hu_lt.le⟩, abs_le]
    exact ⟨by linarith [hu_lt], by linarith⟩

private lemma norm_deriv_eyeVortexY_le_one (q : ℝ) : ‖deriv eyeVortexY q‖ ≤ 1 := by
  obtain ⟨k, _, hu_lt, hshift⟩ := eyeVortexY_shift_Ico q
  let u : ℝ := q - (2 * Real.pi) * (k : ℝ)
  have hdu : deriv eyeVortexY q = deriv eyeVortexY u := by
    conv_lhs => rw [hshift]
    simpa [u] using deriv_comp_sub_const eyeVortexY ((2 * Real.pi) * (k : ℝ)) q
  rw [hdu]
  rcases lt_or_ge u (Real.pi / 2) with hsmall | hlarge
  · have hmem : Set.Ioo (-Real.pi) Real.pi ∈ nhds u :=
      Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hlip : LipschitzOnWith 1 eyeVortexY (Set.Ioo (-Real.pi) Real.pi) :=
      lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
          eyeVortexY_eq_abs_on_Ioo_pi hx, eyeVortexY_eq_abs_on_Ioo_pi hy,
          show |x| - Real.pi / 2 - (|y| - Real.pi / 2) = |x| - |y| by ring]
        exact abs_abs_sub_abs_le x y
    simpa using norm_deriv_le_of_lipschitzOn hmem hlip
  · have hmem : Set.Ioo 0 (2 * Real.pi) ∈ nhds u :=
      Ioo_mem_nhds (by linarith [Real.pi_pos]) hu_lt
    have hlip : LipschitzOnWith 1 eyeVortexY (Set.Ioo 0 (2 * Real.pi)) :=
      lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
          eyeVortexY_eq_on_Ioo_two_pi hx, eyeVortexY_eq_on_Ioo_two_pi hy,
          show Real.pi / 2 - |x - Real.pi| - (Real.pi / 2 - |y - Real.pi|) =
            |y - Real.pi| - |x - Real.pi| by ring]
        simpa [sub_sub_sub_cancel_right, abs_sub_comm] using
          abs_abs_sub_abs_le (y - Real.pi) (x - Real.pi)
    simpa using norm_deriv_le_of_lipschitzOn hmem hlip

private lemma norm_deriv_eyeShapedVortex_le (b θ q : ℝ) :
    ‖deriv (eyeShapedVortex b θ) q‖ ≤
      Real.sqrt (b ^ 2 + 1 + (b * Real.sqrt (eyeVortexRadicand b θ)) ^ 2) := by
  let c := b * Real.sqrt (eyeVortexRadicand b θ)
  by_cases hdiff : DifferentiableAt ℝ (eyeShapedVortex b θ) q
  · have hf0 : (fun x ↦ eyeShapedVortex b θ x 0) = fun x ↦ b * Real.sin x :=
      funext fun x ↦ by simp [eyeShapedVortex_eq_eyeVortexY]
    have hf1 : (fun x ↦ eyeShapedVortex b θ x 1) = eyeVortexY :=
      funext fun x ↦ by simp [eyeShapedVortex_eq_eyeVortexY]
    have hf2 : (fun x ↦ eyeShapedVortex b θ x 2) = fun x ↦ -c * Real.cos x :=
      funext fun x ↦ by simp [eyeShapedVortex_eq_eyeVortexY, c]
    have hd0 : deriv (eyeShapedVortex b θ) q 0 = b * Real.cos q := by
      rw [deriv_vec3_apply hdiff 0, hf0]
      exact ((Real.hasDerivAt_sin q).const_mul b).deriv
    have hd1_sq : deriv (eyeShapedVortex b θ) q 1 ^ 2 ≤ 1 := by
      rw [deriv_vec3_apply hdiff 1, hf1, ← sq_abs]
      have hle := norm_deriv_eyeVortexY_le_one q
      rw [Real.norm_eq_abs] at hle
      nlinarith [abs_nonneg (deriv eyeVortexY q)]
    have hd2 : deriv (eyeShapedVortex b θ) q 2 = c * Real.sin q := by
      rw [deriv_vec3_apply hdiff 2, hf2]
      have hd2' : HasDerivAt (fun x ↦ -c * Real.cos x) (c * Real.sin q) q :=
        ((Real.hasDerivAt_cos q).const_mul (-c)).congr_deriv (by ring)
      exact hd2'.deriv
    rw [← Real.sqrt_sq (norm_nonneg _)]
    apply Real.sqrt_le_sqrt
    rw [norm_sq_vec3, hd0, hd2]
    nlinarith [Real.cos_sq_le_one q, Real.sin_sq_le_one q, sq_nonneg b, sq_nonneg c]
  · rw [deriv_zero_of_not_differentiableAt hdiff, norm_zero]; positivity

/-- Interval integrability of the fluid-impulse integrand along `eyeShapedVortex b θ` on every
interval `[a, b']`. -/
theorem intervalIntegrable_eyeShapedVortex_impulse (b θ a b' : ℝ)
    (X₀ : EuclideanSpace ℝ (Fin 3)) :
    IntervalIntegrable
      (fun q ↦ vec3Cross (eyeShapedVortex b θ q - X₀) (deriv (eyeShapedVortex b θ) q))
      volume a b' := by
  rw [intervalIntegrable_iff]
  have hmeas : AEStronglyMeasurable
      (fun q ↦ vec3Cross (eyeShapedVortex b θ q - X₀) (deriv (eyeShapedVortex b θ) q)) volume :=
    continuous_vec3Cross_uncurry.comp_aestronglyMeasurable₂
      ((continuous_eyeShapedVortex b θ).sub continuous_const).aestronglyMeasurable
      (aestronglyMeasurable_deriv (eyeShapedVortex b θ) volume)
  let c := b * Real.sqrt (eyeVortexRadicand b θ)
  let Mγ := |b| + Real.pi / 2 + |c| + ‖X₀‖
  let Md := Real.sqrt (b ^ 2 + 1 + c ^ 2)
  refine MeasureTheory.Measure.integrableOn_of_bounded (M := Mγ * Md) measure_Ioc_lt_top.ne hmeas
    (Filter.Eventually.of_forall fun q ↦ ?_)
  have hnorm_γ : ‖eyeShapedVortex b θ q - X₀‖ ≤ Mγ := by
    have hsq : ‖eyeShapedVortex b θ q‖ ^ 2 ≤ (|b| + Real.pi / 2 + |c|) ^ 2 := by
      rw [norm_sq_vec3, eyeShapedVortex_eq_eyeVortexY]
      simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
      have hy_abs := abs_eyeVortexY_le_half_pi q
      have hy_sq : eyeVortexY q ^ 2 ≤ (Real.pi / 2) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (eyeVortexY q), Real.pi_pos]
      have h0_sq : (b * Real.sin q) ^ 2 ≤ |b| ^ 2 := by
        rw [mul_pow, sq_abs]; nlinarith [Real.sin_sq_le_one q, sq_nonneg b]
      have h2_sq : (-c * Real.cos q) ^ 2 ≤ |c| ^ 2 := by
        rw [mul_pow, neg_sq, sq_abs]; nlinarith [Real.cos_sq_le_one q, sq_nonneg c]
      nlinarith [abs_nonneg b, abs_nonneg c, Real.pi_pos]
    have h1 : ‖eyeShapedVortex b θ q‖ ≤ |b| + Real.pi / 2 + |c| := by
      rw [← Real.sqrt_sq (norm_nonneg _),
        ← Real.sqrt_sq (by positivity : 0 ≤ |b| + Real.pi / 2 + |c|)]
      exact Real.sqrt_le_sqrt hsq
    calc ‖eyeShapedVortex b θ q - X₀‖
        ≤ ‖eyeShapedVortex b θ q‖ + ‖X₀‖ := norm_sub_le _ _
      _ ≤ Mγ := by dsimp [Mγ]; linarith
  exact (norm_vec3Cross_le _ _).trans
    (mul_le_mul hnorm_γ (norm_deriv_eyeShapedVortex_le b θ q) (norm_nonneg _) (by positivity))

/-- Planarity of the corner fluid impulse `ℱ₁ = 0` on `eyeShapedVortex b θ` for every integration
window length `l` (`eye_shaped_vortex.tex`, lines 70 and 99). -/
theorem fluidImpulse_eyeShapedVortex_apply_zero (b θ l : ℝ) :
    fluidImpulse l (eyeShapedVortex b θ 0) (eyeShapedVortex b θ) 0 = 0 :=
  fluidImpulse_apply_zero_of_reflectX1 (eyeShapedVortex_neg b θ)
    (intervalIntegrable_eyeShapedVortex_impulse b θ (-l / 2) (l / 2) (eyeShapedVortex b θ 0))

/-- Non-vacuity and enclosed-area evaluation of `fluidImpulse` over the full period `2π` of
`eyeShapedVortex b θ`: its third component equals `4 b` (nonzero whenever `b ≠ 0`). -/
theorem fluidImpulse_eyeShapedVortex_two_pi_apply_two (b θ : ℝ) :
    fluidImpulse (2 * Real.pi) (eyeShapedVortex b θ 0) (eyeShapedVortex b θ) 2 = 4 * b := by
  let γ := eyeShapedVortex b θ
  let X₀ := γ 0
  let proj2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hend : -(2 * Real.pi) / 2 = -Real.pi ∧ 2 * Real.pi / 2 = Real.pi := ⟨by ring, by ring⟩
  have hint_full := intervalIntegrable_eyeShapedVortex_impulse b θ (-Real.pi) Real.pi X₀
  have hproj : fluidImpulse (2 * Real.pi) X₀ γ 2 =
      (1 / 2 : ℝ) * ∫ q in (-Real.pi)..Real.pi, (vec3Cross (γ q - X₀) (deriv γ q)) 2 := by
    rw [fluidImpulse_def, hend.1, hend.2]
    have h := proj2.intervalIntegral_comp_comm hint_full
    change (1 / 2 : ℝ) * proj2 (∫ q in (-Real.pi)..Real.pi, vec3Cross (γ q - X₀) (deriv γ q)) = _
    rw [← h]; rfl
  rw [hproj]
  let g : ℝ → ℝ := fun q ↦ (vec3Cross (γ q - X₀) (deriv γ q)) 2
  have hX0_0 : X₀ 0 = 0 := by simp [X₀, γ, eyeShapedVortex]
  have hX0_1 : X₀ 1 = -Real.pi / 2 := by
    simp [X₀, γ, eyeShapedVortex_eq_eyeVortexY, eyeVortexY_zero]
  have heven : ∀ q, g (-q) = g q := fun q ↦ by
    have hd1 := deriv_neg_eq_neg_reflectX1 (eyeShapedVortex_neg b θ) q
    dsimp only [g, γ]
    rw [eyeShapedVortex_neg b θ q, hd1]; simp [hX0_0]; ring
  have hint_g_left : IntervalIntegrable g volume (-Real.pi) 0 := by
    have h := intervalIntegrable_eyeShapedVortex_impulse b θ (-Real.pi) 0 X₀
    exact ⟨proj2.integrable_comp h.1, proj2.integrable_comp h.2⟩
  have hint_g_right : IntervalIntegrable g volume 0 Real.pi := by
    have h := intervalIntegrable_eyeShapedVortex_impulse b θ 0 Real.pi X₀
    exact ⟨proj2.integrable_comp h.1, proj2.integrable_comp h.2⟩
  have hsplit : ∫ q in (-Real.pi)..Real.pi, g q =
      (∫ q in (-Real.pi)..0, g q) + ∫ q in (0 : ℝ)..Real.pi, g q :=
    (intervalIntegral.integral_add_adjacent_intervals hint_g_left hint_g_right).symm
  have hleft_eq : ∫ q in (-Real.pi)..0, g q = ∫ q in (0 : ℝ)..Real.pi, g q := by
    have hc := intervalIntegral.integral_comp_neg g (a := 0) (b := Real.pi)
    simp only [neg_zero] at hc; simp_rw [heven] at hc; exact hc.symm
  have hright_eval : ∫ q in (0 : ℝ)..Real.pi, g q = 4 * b := by
    have hae : ∀ᵐ q ∂(volume.restrict (Set.uIoc 0 Real.pi)),
        g q = b * Real.sin q - b * q * Real.cos q := by
      filter_upwards [ae_uIoo_of_uIoc 0 Real.pi] with q hq
      rw [Set.uIoo_of_le Real.pi_pos.le] at hq
      have hev : γ =ᶠ[nhds q] eyeShapedVortexHalf b θ :=
        Filter.eventually_of_mem (Ioo_mem_nhds hq.1 hq.2)
          fun _ hx ↦ eyeShapedVortex_eq_half ⟨hx.1.le, hx.2.le⟩
      have hd : deriv γ q = vec3Mk (b * Real.cos q) 1
          (b * Real.sqrt (eyeVortexRadicand b θ) * Real.sin q) := by
        rw [hev.deriv_eq]
        have hd0 : HasDerivAt (fun q ↦ b * Real.sin q) (b * Real.cos q) q :=
          ((Real.hasDerivAt_sin q).const_mul b).congr_deriv (by ring)
        have hd1 : HasDerivAt (fun q ↦ q - Real.pi / 2) 1 q :=
          (hasDerivAt_id q).sub_const (Real.pi / 2)
        have hd2 : HasDerivAt (fun q ↦ -b * Real.sqrt (eyeVortexRadicand b θ) * Real.cos q)
            (b * Real.sqrt (eyeVortexRadicand b θ) * Real.sin q) q :=
          ((Real.hasDerivAt_cos q).const_mul
            (-b * Real.sqrt (eyeVortexRadicand b θ))).congr_deriv (by ring)
        exact (hasDerivAt_vec3Mk hd0 hd1 hd2).deriv
      dsimp only [g, γ]
      rw [eyeShapedVortex_eq_half ⟨hq.1.le, hq.2.le⟩]
      change (vec3Cross (_ - X₀) (deriv γ q)) 2 = _
      rw [hd]; simp [eyeShapedVortexHalf_def, hX0_0, hX0_1]; ring
    rw [intervalIntegral.integral_congr_ae_restrict hae]
    let F : ℝ → ℝ := fun q ↦ -2 * b * Real.cos q - b * q * Real.sin q
    have hF_deriv : ∀ q ∈ Set.uIcc 0 Real.pi,
        HasDerivAt F (b * Real.sin q - b * q * Real.cos q) q := by
      intro q _
      have h1 : HasDerivAt (fun q ↦ -2 * b * Real.cos q) (2 * b * Real.sin q) q :=
        ((Real.hasDerivAt_cos q).const_mul (-2 * b)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun q ↦ b * q * Real.sin q)
          (b * Real.sin q + b * q * Real.cos q) q :=
        (((hasDerivAt_id' q).const_mul b).mul (Real.hasDerivAt_sin q)).congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by ring)
    have hcont : Continuous (fun q ↦ b * Real.sin q - b * q * Real.cos q) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hcont.intervalIntegrable 0 Real.pi)]
    simp [F]; ring
  change (1 / 2 : ℝ) * ∫ q in (-Real.pi)..Real.pi, g q = 4 * b
  rw [hsplit, hleft_eq, hright_eval]; ring

/-- Interval integrability of the fluid-impulse integrand along `repairedEyeShapedVortex b θ`
on every interval `[a, b']`. -/
theorem intervalIntegrable_repairedEyeShapedVortex_impulse (b θ a b' : ℝ)
    (X₀ : EuclideanSpace ℝ (Fin 3)) :
    IntervalIntegrable
      (fun q ↦ vec3Cross (repairedEyeShapedVortex b θ q - X₀)
        (deriv (repairedEyeShapedVortex b θ) q))
      volume a b' := by
  let X := repairedEyeShapedVortex b θ
  let c := b * Real.sqrt (eyeVortexRadicand b θ)
  rw [intervalIntegrable_iff]
  have hmeas : AEStronglyMeasurable
      (fun q ↦ vec3Cross (X q - X₀) (deriv X q)) volume :=
    continuous_vec3Cross_uncurry.comp_aestronglyMeasurable₂
      ((repairedEyeShapedVortex_properties b θ).2.1.sub continuous_const).aestronglyMeasurable
      (aestronglyMeasurable_deriv X volume)
  let Mγ := |b| + Real.pi / 2 + |c| + ‖X₀‖
  let Md := Real.sqrt (b ^ 2 + 1 + c ^ 2)
  refine MeasureTheory.Measure.integrableOn_of_bounded (M := Mγ * Md) measure_Ioc_lt_top.ne hmeas
    (Filter.Eventually.of_forall fun q ↦ ?_)
  have hnorm_γ : ‖X q - X₀‖ ≤ Mγ := by
    have hsq : ‖X q‖ ^ 2 ≤ (|b| + Real.pi / 2 + |c|) ^ 2 := by
      dsimp only [X]
      rw [norm_sq_vec3, repairedEyeShapedVortex_eq_eyeVortexY]
      simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
      have hy_abs := abs_eyeVortexY_le_half_pi q
      have hy_sq : eyeVortexY q ^ 2 ≤ (Real.pi / 2) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (eyeVortexY q), Real.pi_pos]
      have h0_sq : (b * Real.sin q) ^ 2 ≤ |b| ^ 2 := by
        rw [mul_pow, sq_abs]; nlinarith [Real.sin_sq_le_one q, sq_nonneg b]
      have h2_sq : (-c * |Real.sin q|) ^ 2 ≤ |c| ^ 2 := by
        rw [mul_pow, neg_sq, sq_abs, sq_abs]
        nlinarith [Real.sin_sq_le_one q, sq_nonneg c]
      nlinarith [abs_nonneg b, abs_nonneg c, Real.pi_pos]
    have h1 : ‖X q‖ ≤ |b| + Real.pi / 2 + |c| := by
      rw [← Real.sqrt_sq (norm_nonneg _),
        ← Real.sqrt_sq (by positivity : 0 ≤ |b| + Real.pi / 2 + |c|)]
      exact Real.sqrt_le_sqrt hsq
    calc ‖X q - X₀‖
        ≤ ‖X q‖ + ‖X₀‖ := norm_sub_le _ _
      _ ≤ Mγ := by dsimp [Mγ]; linarith
  have hnorm_d : ‖deriv X q‖ ≤ Md := by
    by_cases hdiff : DifferentiableAt ℝ X q
    · have hf0 : (fun x ↦ X x 0) = fun x ↦ b * Real.sin x :=
        funext fun x ↦ by simp [X, repairedEyeShapedVortex_eq_eyeVortexY]
      have hf1 : (fun x ↦ X x 1) = eyeVortexY :=
        funext fun x ↦ by simp [X, repairedEyeShapedVortex_eq_eyeVortexY]
      have hf2 : (fun x ↦ X x 2) = fun x ↦ -c * |Real.sin x| :=
        funext fun x ↦ by simp [X, repairedEyeShapedVortex_eq_eyeVortexY, c]
      have hd0 : deriv X q 0 = b * Real.cos q := by
        rw [deriv_vec3_apply hdiff 0, hf0]
        exact ((Real.hasDerivAt_sin q).const_mul b).deriv
      have hd1_sq : deriv X q 1 ^ 2 ≤ 1 := by
        rw [deriv_vec3_apply hdiff 1, hf1, ← sq_abs]
        have hle := norm_deriv_eyeVortexY_le_one q
        rw [Real.norm_eq_abs] at hle
        nlinarith [abs_nonneg (deriv eyeVortexY q)]
      have hd2_sq : deriv X q 2 ^ 2 ≤ c ^ 2 := by
        rw [deriv_vec3_apply hdiff 2, hf2]
        have hlip : LipschitzWith ‖c‖₊ (fun x ↦ -c * |Real.sin x|) := by
          refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
          rw [Real.dist_eq, show -c * |Real.sin x| - -c * |Real.sin y| =
            (-c) * (|Real.sin x| - |Real.sin y|) by ring, abs_mul, abs_neg, coe_nnNorm,
            Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
          exact (abs_abs_sub_abs_le _ _).trans (Real.abs_sin_sub_sin_le x y)
        have hdle := norm_deriv_le_of_lipschitz (x₀ := q) hlip
        rw [Real.norm_eq_abs, coe_nnNorm, Real.norm_eq_abs] at hdle
        rw [← sq_abs (deriv (fun x ↦ -c * |Real.sin x|) q), ← sq_abs c]
        nlinarith [abs_nonneg (deriv (fun x ↦ -c * |Real.sin x|) q), abs_nonneg c]
      rw [← Real.sqrt_sq (norm_nonneg _)]
      apply Real.sqrt_le_sqrt
      rw [norm_sq_vec3, hd0]
      nlinarith [Real.cos_sq_le_one q, sq_nonneg b]
    · rw [deriv_zero_of_not_differentiableAt hdiff, norm_zero]; positivity
  exact (norm_vec3Cross_le _ _).trans (mul_le_mul hnorm_γ hnorm_d (norm_nonneg _) (by positivity))

/-- Planarity of the corner fluid impulse `ℱ₁ = 0` on `repairedEyeShapedVortex b θ` for every
integration window length `l` (`eye_shaped_vortex.tex`, lines 70 and 99). -/
theorem fluidImpulse_repairedEyeShapedVortex_apply_zero (b θ l : ℝ) :
    fluidImpulse l (repairedEyeShapedVortex b θ 0) (repairedEyeShapedVortex b θ) 0 = 0 :=
  fluidImpulse_apply_zero_of_reflectX1 (repairedEyeShapedVortex_properties b θ).2.2.2.2
    (intervalIntegrable_repairedEyeShapedVortex_impulse b θ (-l / 2) (l / 2)
      (repairedEyeShapedVortex b θ 0))

end FluidImpulseAndPlanarity

end Papers.arxiv_2305_08613

end
