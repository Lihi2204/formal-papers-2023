module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Chern, Sadashige Ishida, "Area
   formula for spherical polygons via prequantization", arXiv:2303.14555,
   https://arxiv.org/abs/2303.14555, DOI: https://doi.org/10.1137/23m1565255. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Papers.arxiv_2303_14555.Dihedral

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spherical Cardioid Cusp Asymptotics and Non-Frenet Exponential-Spiral Curve

Benchmark singular curves on `S²` and in `ℝ³` illustrating the breakdown of classical
exterior-angle summation under uniform vertex refinement under standard Lean axioms:

1. **Spherical cardioid**: stereographic lift of the planar cardioid to `S²`, its smoothness and
   `2π`-periodicity, its cusp velocity vanishing and one-sided unit-tangent reversal (`±e₀`)
   across `t = 0`, superlinear `O(1 / n)` decay of cusp-adjacent chord lengths multiplied by `n`,
   and the exact formula `-cos(4π / n) → -1` for the inner product of adjacent normalized
   edge-normal cross products.
2. **Non-Frenet exponential-spiral space curve**: smooth regular curve in `ℝ³` reparametrized on
   `[0, 2π]` via `tan((t - π) / 2)`, closing continuously at the origin as `s → ±∞`, with regular
   derivative for `s ≥ 2`, unit velocity spiraling asymptotically to `-e₂ = (0, 0, -1)` as
   `s → +∞`, and infinitely many strict sign reversals in its transverse velocity component along
   `s_k = log(k π)`.

## Main declarations

- `planarCardioid`, `stereoFromPlane`, `sphericalCardioid`, `uniformGridAngle`: planar cardioid,
  inverse stereographic map `ℝ² → S²`, composite spherical cardioid, and uniform grid angles
  `2π i / n`.
- `periodic_planarCardioid`, `periodic_sphericalCardioid`, `contMDiff_stereoFromPlane`,
  `contMDiff_sphericalCardioid`, `sphericalCardioid_zero`, `deriv_coe_sphericalCardioid`,
  `deriv_sphericalCardioid_zero`: periodicity, manifold smoothness, south-pole cusp value, and
  explicit velocity formula vanishing at `t = 0`.
- `deriv_fst_planarCardioid_pos_of_mem_Ioo`, `deriv_fst_planarCardioid_neg_of_mem_Ioo`,
  `deriv_sphericalCardioid_coord0_pos`, `deriv_sphericalCardioid_coord0_neg`,
  `tendsto_unitTangent_sphericalCardioid_right`, `tendsto_unitTangent_sphericalCardioid_left`:
  first-coordinate velocity sign flip and opposite one-sided unit-tangent limits `±sphereI` across
  the cusp `t = 0`.
- `tendsto_mul_norm_sphericalCardioid_right`, `tendsto_mul_norm_sphericalCardioid_left`,
  `normalizedCross`, `cross_sphericalCardioid_left_ne_zero`,
  `cross_sphericalCardioid_right_ne_zero`, `inner_normalized_cross_sphericalCardioid_cusp`,
  `tendsto_inner_normalized_cross_sphericalCardioid_cusp`: superlinear edge-length decay and exact
  `-cos(4π / n) → -1` edge-normal dot product at the cusp.
- `nonFrenetCurveLine`, `nonFrenetReparam`, `nonFrenetCurve`, `pos_denom_nonFrenetCurveLine`,
  `contDiff_nonFrenetCurveLine`, `tendsto_nonFrenetCurveLine_atTop`,
  `tendsto_nonFrenetCurveLine_atBot`, `bijOn_nonFrenetReparam`, `continuousOn_nonFrenetCurve`:
  smooth exponential-spiral space curve on `ℝ` and its closed reparametrization on `[0, 2π]`.
- `deriv_nonFrenetCurveLine_coord2`, `deriv_nonFrenetCurveLine_ne_zero_of_two_le`,
  `nonFrenetUnitVelocity`, `tendsto_nonFrenetUnitVelocity_atTop`,
  `deriv_nonFrenetCurveLine_coord1_log_mul_pi`, `nonFrenetUnitVelocity_coord1_pos_of_even`,
  `nonFrenetUnitVelocity_coord1_neg_of_odd`,
  `exists_infinite_sign_changes_nonFrenetUnitVelocity`: regularity for `s ≥ 2`, asymptotic tangent
  convergence to `-sphereK`, and infinite angular oscillation along `log(k π)`.

## Source correspondence

- `main.tex` (`arXiv:2303.14555`):
  - Uniform division (`main.tex:1022–1023`): `uniformGridAngle`.
  - `\label{sec:SphericalCardioid}` (`main.tex:1039–1070`): `planarCardioid`, `stereoFromPlane`,
    `sphericalCardioid`, `sphericalCardioid_zero`, `deriv_sphericalCardioid_zero`,
    `deriv_sphericalCardioid_coord0_pos`, `deriv_sphericalCardioid_coord0_neg`,
    `tendsto_unitTangent_sphericalCardioid_right`, `tendsto_unitTangent_sphericalCardioid_left`,
    `tendsto_mul_norm_sphericalCardioid_right`, `tendsto_mul_norm_sphericalCardioid_left`,
    `inner_normalized_cross_sphericalCardioid_cusp`,
    `tendsto_inner_normalized_cross_sphericalCardioid_cusp`.
  - `\label{sec:NonFrenet}` (`main.tex:1167–1182`): `nonFrenetCurveLine`, `nonFrenetReparam`,
    `nonFrenetCurve`, `contDiff_nonFrenetCurveLine`, `tendsto_nonFrenetCurveLine_atTop`,
    `tendsto_nonFrenetCurveLine_atBot`, `deriv_nonFrenetCurveLine_ne_zero_of_two_le`,
    `nonFrenetUnitVelocity`, `tendsto_nonFrenetUnitVelocity_atTop`,
    `exists_infinite_sign_changes_nonFrenetUnitVelocity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_14555

noncomputable section

open Filter Metric
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Part 1: Spherical cardioid and cusp asymptotics -/

/-- Parametric planar cardioid `t ↦ (2(1 - cos t) cos t, 2(1 - cos t) sin t)` in `ℝ × ℝ`. -/
def planarCardioid (t : ℝ) : ℝ × ℝ :=
  (2 * (1 - Real.cos t) * Real.cos t, 2 * (1 - Real.cos t) * Real.sin t)

theorem planarCardioid_apply (t : ℝ) :
    planarCardioid t = (2 * (1 - Real.cos t) * Real.cos t, 2 * (1 - Real.cos t) * Real.sin t) := by
  rfl

@[simp]
theorem fst_planarCardioid (t : ℝ) : (planarCardioid t).1 = 2 * (1 - Real.cos t) * Real.cos t := by
  rfl

@[simp]
theorem snd_planarCardioid (t : ℝ) : (planarCardioid t).2 = 2 * (1 - Real.cos t) * Real.sin t := by
  rfl

private lemma sq_planarCardioid_sum (t : ℝ) :
    (planarCardioid t).1 ^ 2 + (planarCardioid t).2 ^ 2 = (2 * (1 - Real.cos t)) ^ 2 := by
  simp only [fst_planarCardioid, snd_planarCardioid]
  linear_combination (2 * (1 - Real.cos t)) ^ 2 * Real.cos_sq_add_sin_sq t

/-- Inverse stereographic projection `ℝ × ℝ → S²` sending `(x, y)` to
`(x² + y² + 1)⁻¹ • (2x, 2y, x² + y² - 1)`. -/
def stereoFromPlane (p : ℝ × ℝ) : S² :=
  ⟨(p.1 ^ 2 + p.2 ^ 2 + 1)⁻¹ • WithLp.toLp 2 ![2 * p.1, 2 * p.2, p.1 ^ 2 + p.2 ^ 2 - 1], by
    have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 + 1 := by positivity
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Real.norm_eq_abs, sq_abs]
    have hsq : (2 * p.1) ^ 2 + (2 * p.2) ^ 2 + (p.1 ^ 2 + p.2 ^ 2 - 1) ^ 2 =
        (p.1 ^ 2 + p.2 ^ 2 + 1) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hpos.le, inv_mul_cancel₀ hpos.ne']⟩

theorem coe_stereoFromPlane (p : ℝ × ℝ) :
    (stereoFromPlane p).1 =
      (p.1 ^ 2 + p.2 ^ 2 + 1)⁻¹ • WithLp.toLp 2 ![2 * p.1, 2 * p.2, p.1 ^ 2 + p.2 ^ 2 - 1] := by
  rfl

/-- Spherical cardioid on `S²` obtained by lifting `planarCardioid` along `stereoFromPlane`. -/
def sphericalCardioid (t : ℝ) : S² :=
  stereoFromPlane (planarCardioid t)

theorem sphericalCardioid_apply (t : ℝ) :
    sphericalCardioid t = stereoFromPlane (planarCardioid t) := by
  rfl

/-- Uniform grid angle `t_i = 2π i / n` discretizing `[0, 2π)` into `n` vertices. -/
def uniformGridAngle (n i : ℕ) : ℝ :=
  2 * Real.pi * (i : ℝ) / (n : ℝ)

theorem uniformGridAngle_apply (n i : ℕ) :
    uniformGridAngle n i = 2 * Real.pi * (i : ℝ) / (n : ℝ) := by
  rfl

@[simp]
theorem uniformGridAngle_zero (n : ℕ) : uniformGridAngle n 0 = 0 := by
  simp [uniformGridAngle_apply]

/-- Explicit ambient coordinates of `sphericalCardioid t` in terms of `r = 2(1 - cos t)`. -/
theorem coe_sphericalCardioid (t : ℝ) :
    (sphericalCardioid t).1 =
      let r := 2 * (1 - Real.cos t)
      (r ^ 2 + 1)⁻¹ • WithLp.toLp 2 ![2 * r * Real.cos t, 2 * r * Real.sin t, r ^ 2 - 1] := by
  rw [sphericalCardioid_apply, coe_stereoFromPlane, sq_planarCardioid_sum]
  simp only [fst_planarCardioid, snd_planarCardioid]
  congr 2; ext i; fin_cases i <;> simp <;> ring

/-- `planarCardioid` is `2π`-periodic. -/
theorem periodic_planarCardioid : Function.Periodic planarCardioid (2 * Real.pi) := fun t ↦ by
  simp [planarCardioid_apply, Real.cos_periodic t, Real.sin_periodic t]

/-- `sphericalCardioid` is `2π`-periodic. -/
theorem periodic_sphericalCardioid : Function.Periodic sphericalCardioid (2 * Real.pi) :=
  fun t ↦ congrArg stereoFromPlane (periodic_planarCardioid t)

private lemma contDiff_toLp3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω}
    {f₀ f₁ f₂ : E → ℝ} (h₀ : ContDiff ℝ k f₀) (h₁ : ContDiff ℝ k f₁) (h₂ : ContDiff ℝ k f₂) :
    ContDiff ℝ k (fun x ↦ WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x]) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi' fun i ↦ ?_)
  fin_cases i
  · simpa using h₀
  · simpa using h₁
  · simpa using h₂

private lemma hasDerivAt_toLp3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![f₀ s, f₁ s, f₂ s]) (WithLp.toLp 2 ![d₀, d₁, d₂]) t := by
  have hpi : HasDerivAt (fun s : ℝ ↦ (![f₀ s, f₁ s, f₂ s] : Fin 3 → ℝ)) ![d₀, d₁, d₂] t := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · simpa using h₀
    · simpa using h₁
    · simpa using h₂
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    hpi)

/-- `stereoFromPlane` is smooth of arbitrary order `k : ℕ∞ω` from `ℝ × ℝ` into `S²`. -/
theorem contMDiff_stereoFromPlane {k : ℕ∞ω} : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) k stereoFromPlane := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hden : ContDiff ℝ k (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 + 1) :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).add contDiff_const
  have hvec : ContDiff ℝ k
      (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![2 * p.1, 2 * p.2, p.1 ^ 2 + p.2 ^ 2 - 1]) :=
    contDiff_toLp3 (contDiff_const.mul contDiff_fst) (contDiff_const.mul contDiff_snd)
      (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).sub contDiff_const)
  have hamb : ContDiff ℝ k (fun p : ℝ × ℝ ↦ (stereoFromPlane p).1) :=
    (hden.inv fun p ↦ by positivity).smul hvec
  exact hamb.contMDiff.codRestrict_sphere _

/-- `planarCardioid` is smooth of arbitrary order `k : ℕ∞ω`. -/
theorem contDiff_planarCardioid {k : ℕ∞ω} : ContDiff ℝ k planarCardioid := by
  have hr : ContDiff ℝ k (fun t : ℝ ↦ 2 * (1 - Real.cos t)) :=
    contDiff_const.mul (contDiff_const.sub Real.contDiff_cos)
  exact (hr.mul Real.contDiff_cos).prodMk (hr.mul Real.contDiff_sin)

/-- `sphericalCardioid` is smooth of arbitrary order `k : ℕ∞ω` as a map `ℝ → S²`. -/
theorem contMDiff_sphericalCardioid {k : ℕ∞ω} : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) k sphericalCardioid :=
  contMDiff_stereoFromPlane.comp contDiff_planarCardioid.contMDiff

/-- At `t = 0`, `sphericalCardioid` passes through the south pole `-sphereK = (0, 0, -1)`. -/
@[simp]
theorem sphericalCardioid_zero : sphericalCardioid 0 = -sphereK := by
  apply Subtype.ext
  rw [coe_sphericalCardioid, coe_neg_sphere, coe_sphereK]
  ext i; fin_cases i <;> simp

/-- `HasDerivAt` for the ambient curve `t ↦ (sphericalCardioid t).1` in `EuclideanSpace ℝ (Fin 3)`.
-/
theorem hasDerivAt_coe_sphericalCardioid (t : ℝ) :
    HasDerivAt (fun s ↦ (sphericalCardioid s).1)
      (let r := 2 * (1 - Real.cos t)
       ((r ^ 2 + 1) ^ 2)⁻¹ • WithLp.toLp 2
        ![4 * Real.sin t * (1 - r - r ^ 2),
          2 * r * (3 - r - r ^ 2),
          8 * r * Real.sin t]) t := by
  set rF : ℝ → ℝ := fun s ↦ 2 * (1 - Real.cos s)
  set dF : ℝ → ℝ := fun s ↦ rF s ^ 2 + 1
  have hr : HasDerivAt rF (2 * Real.sin t) t := by
    refine (((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).const_mul 2).congr_deriv ?_
    ring
  have hr_sq : HasDerivAt (fun s ↦ rF s ^ 2) (4 * rF t * Real.sin t) t :=
    (hr.pow 2).congr_deriv (by ring)
  have hd : HasDerivAt dF (4 * rF t * Real.sin t) t := hr_sq.add_const 1
  have hd_ne : dF t ≠ 0 := by dsimp [dF]; positivity
  have hs2 : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq t
  have hf₀ : HasDerivAt (fun s ↦ 2 * rF s * Real.cos s / dF s)
      (4 * Real.sin t * (1 - rF t - rF t ^ 2) / dF t ^ 2) t := by
    have hnum : HasDerivAt (fun s ↦ 2 * rF s * Real.cos s)
        (4 * Real.sin t * (1 - rF t)) t := by
      have heq : (fun s ↦ 2 * rF s * Real.cos s) = fun s ↦ 2 * rF s - rF s ^ 2 := by
        ext s; dsimp [rF]; ring
      rw [heq]
      exact ((hr.const_mul 2).sub hr_sq).congr_deriv (by ring)
    refine (hnum.div hd hd_ne).congr_deriv ?_
    dsimp [dF]; field_simp [hd_ne]; ring
  have hf₁ : HasDerivAt (fun s ↦ 2 * rF s * Real.sin s / dF s)
      (2 * rF t * (3 - rF t - rF t ^ 2) / dF t ^ 2) t := by
    have hnum : HasDerivAt (fun s ↦ 2 * rF s * Real.sin s) (2 * rF t * (3 - rF t)) t := by
      refine ((hr.const_mul 2).mul (Real.hasDerivAt_sin t)).congr_deriv ?_
      dsimp [rF]
      linear_combination 4 * Real.sin_sq_add_cos_sq t
    refine (hnum.div hd hd_ne).congr_deriv ?_
    dsimp [dF]; field_simp [hd_ne]
    rw [hs2]; dsimp [rF]; ring
  have hf₂ : HasDerivAt (fun s ↦ (rF s ^ 2 - 1) / dF s)
      (8 * rF t * Real.sin t / dF t ^ 2) t := by
    refine ((hr_sq.sub_const 1).div hd hd_ne).congr_deriv ?_
    dsimp [dF]; field_simp [hd_ne]; ring
  have hvec := hasDerivAt_toLp3 hf₀ hf₁ hf₂
  have hfun : (fun s ↦ (sphericalCardioid s).1) = fun s ↦ WithLp.toLp 2
      ![2 * rF s * Real.cos s / dF s, 2 * rF s * Real.sin s / dF s, (rF s ^ 2 - 1) / dF s] := by
    ext s i; rw [coe_sphericalCardioid]; fin_cases i <;> simp [rF, dF, div_eq_inv_mul]
  rw [hfun]
  refine hvec.congr_deriv ?_
  ext i; fin_cases i <;> simp [rF, dF, div_eq_inv_mul]

/-- Explicit derivative formula for `t ↦ (sphericalCardioid t).1`. -/
theorem deriv_coe_sphericalCardioid (t : ℝ) :
    deriv (fun s ↦ (sphericalCardioid s).1) t =
      let r := 2 * (1 - Real.cos t)
      ((r ^ 2 + 1) ^ 2)⁻¹ • WithLp.toLp 2
        ![4 * Real.sin t * (1 - r - r ^ 2),
          2 * r * (3 - r - r ^ 2),
          8 * r * Real.sin t] :=
  (hasDerivAt_coe_sphericalCardioid t).deriv

/-- Cusp singularity: the velocity of `sphericalCardioid` vanishes at `t = 0`. -/
@[simp]
theorem deriv_sphericalCardioid_zero : deriv (fun t ↦ (sphericalCardioid t).1) 0 = 0 := by
  rw [deriv_coe_sphericalCardioid]
  ext i; fin_cases i <;> simp

private lemma deriv_fst_planarCardioid (t : ℝ) :
    deriv (fun s ↦ (planarCardioid s).1) t = 2 * Real.sin t * (2 * Real.cos t - 1) := by
  have hr : HasDerivAt (fun s ↦ 2 * (1 - Real.cos s)) (2 * Real.sin t) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).const_mul 2).congr_deriv (by ring)
  exact ((hr.mul (Real.hasDerivAt_cos t)).congr_deriv (by ring)).deriv

/-- For `t ∈ (0, π / 3)`, the `x`-velocity of `planarCardioid` is strictly positive. -/
theorem deriv_fst_planarCardioid_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 3)) :
    0 < deriv (fun s ↦ (planarCardioid s).1) t := by
  rw [deriv_fst_planarCardioid]
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [Real.pi_pos, ht.2])
  have hcos : 1 / 2 < Real.cos t := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨ht.1.le, by linarith [Real.pi_pos, ht.2]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ ht.2
  nlinarith

/-- For `t ∈ (-π / 3, 0)`, the `x`-velocity of `planarCardioid` is strictly negative. -/
theorem deriv_fst_planarCardioid_neg_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-(Real.pi / 3)) 0) :
    deriv (fun s ↦ (planarCardioid s).1) t < 0 := by
  rw [deriv_fst_planarCardioid]
  have hsin : Real.sin t < 0 := by
    have hp : 0 < Real.sin (-t) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [Real.pi_pos, ht.1])
    simpa [Real.sin_neg] using hp
  have hcos : 1 / 2 < Real.cos t := by
    rw [← Real.cos_neg t, ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by linarith [ht.2], by linarith [Real.pi_pos, ht.1]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [ht.1])
  nlinarith

private lemma one_sub_r_sub_r_sq_pos {t : ℝ} (ht : |t| < Real.pi / 4) :
    let r := 2 * (1 - Real.cos t)
    0 < 1 - r - r ^ 2 := by
  dsimp only
  have hcos : Real.sqrt 2 / 2 < Real.cos t := by
    rw [← Real.cos_abs t, ← Real.cos_pi_div_four]
    exact Real.strictAntiOn_cos ⟨abs_nonneg t, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ ht
  have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
  set r := 2 * (1 - Real.cos t)
  have hr_nonneg : 0 ≤ r := by dsimp [r]; linarith
  have hr_lt : r < 2 - Real.sqrt 2 := by dsimp [r]; linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hgt : (7 : ℝ) < 5 * Real.sqrt 2 := by
    have hsq : (7 : ℝ) ^ 2 < (5 * Real.sqrt 2) ^ 2 := by nlinarith
    nlinarith [Real.sqrt_nonneg 2]
  nlinarith

/-- First-coordinate velocity sign right of the cusp: for `t ∈ (0, π / 4)`, the `x`-coordinate of
`deriv (fun s ↦ (sphericalCardioid s).1) t` is strictly positive. -/
theorem deriv_sphericalCardioid_coord0_pos {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 4)) :
    0 < WithLp.ofLp (deriv (fun s ↦ (sphericalCardioid s).1) t) 0 := by
  rw [deriv_coe_sphericalCardioid]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [Real.pi_pos, ht.2])
  have hpol : 0 < 1 - 2 * (1 - Real.cos t) - (2 * (1 - Real.cos t)) ^ 2 :=
    one_sub_r_sub_r_sq_pos (by rw [abs_of_pos ht.1]; exact ht.2)
  positivity

/-- First-coordinate velocity sign left of the cusp: for `t ∈ (-π / 4, 0)`, the `x`-coordinate of
`deriv (fun s ↦ (sphericalCardioid s).1) t` is strictly negative. -/
theorem deriv_sphericalCardioid_coord0_neg {t : ℝ} (ht : t ∈ Set.Ioo (-(Real.pi / 4)) 0) :
    WithLp.ofLp (deriv (fun s ↦ (sphericalCardioid s).1) t) 0 < 0 := by
  rw [deriv_coe_sphericalCardioid]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
  have hsin : Real.sin t < 0 := by
    have hp : 0 < Real.sin (-t) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [Real.pi_pos, ht.1])
    simpa [Real.sin_neg] using hp
  have hpol : 0 < 1 - 2 * (1 - Real.cos t) - (2 * (1 - Real.cos t)) ^ 2 :=
    one_sub_r_sub_r_sq_pos (by rw [abs_of_neg ht.2]; linarith [ht.1])
  have hden : 0 < (((2 * (1 - Real.cos t)) ^ 2 + 1) ^ 2)⁻¹ := by positivity
  exact mul_neg_of_pos_of_neg hden (mul_neg_of_neg_of_pos (by linarith) hpol)

private def cardioidRescaledVel (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let r := 2 * (1 - Real.cos t)
  ((r ^ 2 + 1) ^ 2)⁻¹ • WithLp.toLp 2
    ![1 - r - r ^ 2, Real.sin t / (1 + Real.cos t) * (3 - r - r ^ 2), 2 * r]

private lemma deriv_coe_sphericalCardioid_eq_mul_rescaled {t : ℝ} (hc : 1 + Real.cos t ≠ 0) :
    deriv (fun s ↦ (sphericalCardioid s).1) t = (4 * Real.sin t) • cardioidRescaledVel t := by
  rw [deriv_coe_sphericalCardioid]
  dsimp only [cardioidRescaledVel]
  set r := 2 * (1 - Real.cos t)
  have hr_eq : 2 * r = 4 * Real.sin t * (Real.sin t / (1 + Real.cos t)) := by
    have hsc : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by
      linear_combination Real.sin_sq_add_cos_sq t
    dsimp [r]; field_simp [hc]; rw [hsc]; ring
  ext i; fin_cases i
  · dsimp; ring
  · dsimp; rw [hr_eq]; ring
  · dsimp; ring

private lemma tendsto_cardioidRescaledVel_zero :
    Tendsto cardioidRescaledVel (𝓝 0) (𝓝 sphereI.1) := by
  have hcont : ContinuousAt cardioidRescaledVel 0 := by
    unfold cardioidRescaledVel
    have hr : ContinuousAt (fun t : ℝ ↦ 2 * (1 - Real.cos t)) 0 := by fun_prop
    have hden : ContinuousAt (fun t : ℝ ↦ (((2 * (1 - Real.cos t)) ^ 2 + 1) ^ 2)⁻¹) 0 :=
      ContinuousAt.inv₀ (by fun_prop) (by positivity)
    have hdiv : ContinuousAt (fun t : ℝ ↦ Real.sin t / (1 + Real.cos t)) 0 :=
      Real.continuous_sin.continuousAt.div (by fun_prop) (by simp)
    have hvec : ContinuousAt (fun t : ℝ ↦ WithLp.toLp 2
        ![1 - 2 * (1 - Real.cos t) - (2 * (1 - Real.cos t)) ^ 2,
          Real.sin t / (1 + Real.cos t) *
            (3 - 2 * (1 - Real.cos t) - (2 * (1 - Real.cos t)) ^ 2),
          2 * (2 * (1 - Real.cos t))]) 0 := by
      rw [← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.continuousAt.comp ?_
      rw [continuousAt_pi]
      intro i; fin_cases i
      · exact (continuousAt_const.sub hr).sub (hr.pow 2)
      · exact hdiv.mul ((continuousAt_const.sub hr).sub (hr.pow 2))
      · exact continuousAt_const.mul hr
    exact hden.smul hvec
  have h0 : cardioidRescaledVel 0 = sphereI.1 := by
    ext i; fin_cases i <;> simp [cardioidRescaledVel, coe_sphereI]
  simpa [h0] using hcont.tendsto

/-- Right-hand unit-tangent limit at the cusp: as `t → 0⁺`, the normalized velocity of
`sphericalCardioid` converges to `sphereI = (1, 0, 0)`. -/
theorem tendsto_unitTangent_sphericalCardioid_right :
    Tendsto (fun t ↦ ‖deriv (fun s ↦ (sphericalCardioid s).1) t‖⁻¹ •
      deriv (fun s ↦ (sphericalCardioid s).1) t) (𝓝[>] 0) (𝓝 sphereI.1) := by
  have hnorm_tend : Tendsto (fun t ↦ ‖cardioidRescaledVel t‖⁻¹ • cardioidRescaledVel t)
      (𝓝[>] 0) (𝓝 sphereI.1) := by
    have hw : Tendsto cardioidRescaledVel (𝓝[>] 0) (𝓝 sphereI.1) :=
      tendsto_cardioidRescaledVel_zero.mono_left nhdsWithin_le_nhds
    have hni : ‖sphereI.1‖ = 1 := mem_sphere_zero_iff_norm.mp sphereI.2
    simpa [hni] using ((hw.norm.inv₀ (by rw [hni]; exact one_ne_zero)).smul hw)
  refine hnorm_tend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with t ht
  have hsin0 : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [Real.pi_pos, ht.2])
  have hsin : 0 < 4 * Real.sin t := by positivity
  have hcos : 0 < 1 + Real.cos t := by
    have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩; linarith
  rw [deriv_coe_sphericalCardioid_eq_mul_rescaled hcos.ne', norm_smul, Real.norm_eq_abs,
    abs_of_pos hsin, mul_inv, smul_smul]
  congr 1
  rw [mul_right_comm, inv_mul_cancel₀ hsin.ne', one_mul]

/-- Left-hand unit-tangent limit at the cusp: as `t → 0⁻`, the normalized velocity of
`sphericalCardioid` converges to `-sphereI = (-1, 0, 0)`. -/
theorem tendsto_unitTangent_sphericalCardioid_left :
    Tendsto (fun t ↦ ‖deriv (fun s ↦ (sphericalCardioid s).1) t‖⁻¹ •
      deriv (fun s ↦ (sphericalCardioid s).1) t) (𝓝[<] 0) (𝓝 (-sphereI.1)) := by
  have hnorm_tend : Tendsto (fun t ↦ -(‖cardioidRescaledVel t‖⁻¹ • cardioidRescaledVel t))
      (𝓝[<] 0) (𝓝 (-sphereI.1)) := by
    have hw : Tendsto cardioidRescaledVel (𝓝[<] 0) (𝓝 sphereI.1) :=
      tendsto_cardioidRescaledVel_zero.mono_left nhdsWithin_le_nhds
    have hni : ‖sphereI.1‖ = 1 := mem_sphere_zero_iff_norm.mp sphereI.2
    simpa [hni] using ((hw.norm.inv₀ (by rw [hni]; exact one_ne_zero)).smul hw).neg
  refine hnorm_tend.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr (half_pos Real.pi_pos))] with t ht
  have hsin0 : Real.sin t < 0 := by
    have hp : 0 < Real.sin (-t) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [Real.pi_pos, ht.1])
    simpa [Real.sin_neg] using hp
  have hsin : 4 * Real.sin t < 0 := by linarith
  have hcos : 0 < 1 + Real.cos t := by
    have := Real.cos_pos_of_mem_Ioo ⟨ht.1, by linarith [Real.pi_pos, ht.2]⟩; linarith
  rw [deriv_coe_sphericalCardioid_eq_mul_rescaled hcos.ne', norm_smul, Real.norm_eq_abs,
    abs_of_neg hsin, neg_mul, inv_neg, mul_inv, smul_smul, ← neg_smul]
  congr 1
  rw [neg_mul, mul_right_comm, inv_mul_cancel₀ hsin.ne, one_mul]

/-- Chord-length identity from the south pole `-sphereK` to `stereoFromPlane p`. -/
theorem norm_stereoFromPlane_sub_neg_sphereK (p : ℝ × ℝ) :
    ‖(stereoFromPlane p).1 - (-sphereK).1‖ ^ 2 =
      4 * (p.1 ^ 2 + p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2 + 1) := by
  have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 + 1 := by positivity
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three, coe_stereoFromPlane,
    coe_neg_sphere, coe_sphereK]
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.sub_apply, Pi.smul_apply,
    Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, smul_eq_mul, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  field_simp [hpos.ne']; ring

/-- Quadratic cusp chord bound: `‖γ(t) - γ(0)‖ ≤ 2 t²` for every `t : ℝ`. -/
theorem norm_sphericalCardioid_sub_zero_le (t : ℝ) :
    ‖(sphericalCardioid t).1 - (sphericalCardioid 0).1‖ ≤ 2 * t ^ 2 := by
  have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (t / 2)
    have hs := Real.sin_sq_add_cos_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h2
    linarith
  have hsin_le : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs (t / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  have hr_le : 2 * (1 - Real.cos t) ≤ t ^ 2 := by linarith
  have hr_nonneg : 0 ≤ 2 * (1 - Real.cos t) := by linarith [Real.cos_le_one t]
  have hsq : ‖(sphericalCardioid t).1 - (sphericalCardioid 0).1‖ ^ 2 ≤ (2 * t ^ 2) ^ 2 := by
    rw [sphericalCardioid_zero, sphericalCardioid_apply, norm_stereoFromPlane_sub_neg_sphereK,
      sq_planarCardioid_sum]
    set r := 2 * (1 - Real.cos t)
    have h1 : 4 * r ^ 2 / (r ^ 2 + 1) ≤ 4 * r ^ 2 :=
      div_le_self (by positivity) (by linarith [sq_nonneg r])
    have h2 : 4 * r ^ 2 ≤ (2 * t ^ 2) ^ 2 := by
      have : r ^ 2 ≤ (t ^ 2) ^ 2 := pow_le_pow_left₀ hr_nonneg hr_le 2
      linarith
    exact h1.trans h2
  exact le_of_sq_le_sq hsq (by positivity)

/-- Superlinear decay of the right cusp-adjacent edge length: `n * ‖γ(2π / n) - γ(0)‖ → 0` as
`n → ∞`. -/
theorem tendsto_mul_norm_sphericalCardioid_right :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * ‖(sphericalCardioid (2 * Real.pi / (n : ℝ))).1 - (sphericalCardioid 0).1‖)
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun n : ℕ ↦ 8 * Real.pi ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _)) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc
    (n : ℝ) * ‖(sphericalCardioid (2 * Real.pi / (n : ℝ))).1 - (sphericalCardioid 0).1‖
        ≤ (n : ℝ) * (2 * (2 * Real.pi / (n : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left (norm_sphericalCardioid_sub_zero_le _) hn_pos.le
    _ = 8 * Real.pi ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']; ring

/-- Superlinear decay of the left cusp-adjacent edge length:
`n * ‖γ(2π(n - 1) / n) - γ(0)‖ → 0` as `n → ∞`. -/
theorem tendsto_mul_norm_sphericalCardioid_left :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) *
        ‖(sphericalCardioid (2 * Real.pi * ((n : ℝ) - 1) / (n : ℝ))).1 - (sphericalCardioid 0).1‖)
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun n : ℕ ↦ 8 * Real.pi ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _)) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have harg : 2 * Real.pi * ((n : ℝ) - 1) / (n : ℝ) = -(2 * Real.pi / (n : ℝ)) + 2 * Real.pi := by
    field_simp [hn_pos.ne']; ring
  rw [harg, periodic_sphericalCardioid]
  calc
    (n : ℝ) * ‖(sphericalCardioid (-(2 * Real.pi / (n : ℝ)))).1 - (sphericalCardioid 0).1‖
        ≤ (n : ℝ) * (2 * (-(2 * Real.pi / (n : ℝ))) ^ 2) :=
      mul_le_mul_of_nonneg_left (norm_sphericalCardioid_sub_zero_le _) hn_pos.le
    _ = 8 * Real.pi ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']; ring

/-- Normalized edge-normal vector `(p × q) / ‖p × q‖` in `EuclideanSpace ℝ (Fin 3)`. -/
def normalizedCross (p q : S²) : EuclideanSpace ℝ (Fin 3) :=
  let w := WithLp.toLp 2 (WithLp.ofLp p.1 ⨯₃ WithLp.ofLp q.1)
  ‖w‖⁻¹ • w

theorem normalizedCross_def (p q : S²) :
    normalizedCross p q =
      ‖WithLp.toLp 2 (WithLp.ofLp p.1 ⨯₃ WithLp.ofLp q.1)‖⁻¹ •
        WithLp.toLp 2 (WithLp.ofLp p.1 ⨯₃ WithLp.ofLp q.1) := by
  rfl

/-- Exact algebraic formula for the cross product `γ(t) × γ(0)`. -/
theorem cross_sphericalCardioid_zero_eq (t : ℝ) :
    WithLp.toLp 2 (WithLp.ofLp (sphericalCardioid t).1 ⨯₃ WithLp.ofLp (sphericalCardioid 0).1) =
      let r := 2 * (1 - Real.cos t)
      (2 * r / (r ^ 2 + 1)) • WithLp.toLp 2 ![-Real.sin t, Real.cos t, 0] := by
  rw [sphericalCardioid_zero, coe_sphericalCardioid, coe_neg_sphere, coe_sphereK]
  ext i; fin_cases i <;> simp [cross_apply, div_eq_inv_mul] <;> ring

private lemma cross_zero_sphericalCardioid_eq (t : ℝ) :
    WithLp.toLp 2 (WithLp.ofLp (sphericalCardioid 0).1 ⨯₃ WithLp.ofLp (sphericalCardioid t).1) =
      let r := 2 * (1 - Real.cos t)
      (2 * r / (r ^ 2 + 1)) • WithLp.toLp 2 ![Real.sin t, -Real.cos t, 0] := by
  rw [← cross_anticomm (WithLp.ofLp (sphericalCardioid t).1) (WithLp.ofLp (sphericalCardioid 0).1),
    WithLp.toLp_neg, cross_sphericalCardioid_zero_eq]
  ext i; fin_cases i <;> simp

private lemma one_sub_cos_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo 0 (2 * Real.pi)) :
    0 < 1 - Real.cos t := by
  have hsin : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (t / 2)
    have hs := Real.sin_sq_add_cos_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h2
    linarith
  rw [hcos]; positivity

private lemma norm_planarUnitVec {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![a, b, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Real.norm_eq_abs, sq_abs]
  rw [show a ^ 2 + b ^ 2 + 0 ^ 2 = 1 by linarith, Real.sqrt_one]

/-- For every `n ≥ 2`, the left cusp-adjacent cross product `γ(2π(n - 1) / n) × γ(0)` is nonzero.
-/
theorem cross_sphericalCardioid_left_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    WithLp.toLp 2 (WithLp.ofLp
        (sphericalCardioid (2 * Real.pi * ((n : ℝ) - 1) / (n : ℝ))).1 ⨯₃
      WithLp.ofLp (sphericalCardioid 0).1) ≠ 0 := by
  set t := 2 * Real.pi * ((n : ℝ) - 1) / (n : ℝ)
  have hn_ge : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have ht : t ∈ Set.Ioo 0 (2 * Real.pi) :=
    ⟨div_pos (mul_pos (by positivity) (by linarith)) (by positivity),
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])⟩
  have hc : 0 < 2 * (2 * (1 - Real.cos t)) / ((2 * (1 - Real.cos t)) ^ 2 + 1) := by
    have := one_sub_cos_pos_of_mem_Ioo ht; positivity
  have hnorm1 : ‖(WithLp.toLp 2 ![-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    norm_planarUnitVec (by linear_combination Real.sin_sq_add_cos_sq t)
  rw [cross_sphericalCardioid_zero_eq, ← norm_pos_iff, norm_smul, hnorm1, mul_one,
    Real.norm_eq_abs, abs_of_pos hc]
  exact hc

/-- For every `n ≥ 2`, the right cusp-adjacent cross product `γ(0) × γ(2π / n)` is nonzero. -/
theorem cross_sphericalCardioid_right_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    WithLp.toLp 2 (WithLp.ofLp (sphericalCardioid 0).1 ⨯₃
      WithLp.ofLp (sphericalCardioid (2 * Real.pi / (n : ℝ))).1) ≠ 0 := by
  set t := 2 * Real.pi / (n : ℝ)
  have hn_ge : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have ht : t ∈ Set.Ioo 0 (2 * Real.pi) :=
    ⟨div_pos (by positivity) (by positivity),
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])⟩
  have hc : 0 < 2 * (2 * (1 - Real.cos t)) / ((2 * (1 - Real.cos t)) ^ 2 + 1) := by
    have := one_sub_cos_pos_of_mem_Ioo ht; positivity
  have hnorm1 : ‖(WithLp.toLp 2 ![Real.sin t, -Real.cos t, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    norm_planarUnitVec (by linear_combination Real.sin_sq_add_cos_sq t)
  rw [cross_zero_sphericalCardioid_eq, ← norm_pos_iff, norm_smul, hnorm1, mul_one,
    Real.norm_eq_abs, abs_of_pos hc]
  exact hc

/-- Exact formula `-cos(4π / n)` for the inner product of the two normalized edge normals adjacent
to the cusp `γ(0)` for every `n ≥ 2`. -/
theorem inner_normalized_cross_sphericalCardioid_cusp {n : ℕ} (hn : 2 ≤ n) :
    ⟪normalizedCross (sphericalCardioid (2 * Real.pi * ((n : ℝ) - 1) / (n : ℝ)))
        (sphericalCardioid 0),
      normalizedCross (sphericalCardioid 0)
        (sphericalCardioid (2 * Real.pi / (n : ℝ)))⟫_ℝ =
      -Real.cos (4 * Real.pi / (n : ℝ)) := by
  set t₁ := 2 * Real.pi / (n : ℝ)
  set tL := 2 * Real.pi * ((n : ℝ) - 1) / (n : ℝ)
  have hn_ge : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have ht₁ : t₁ ∈ Set.Ioo 0 (2 * Real.pi) :=
    ⟨div_pos (by positivity) hn_pos, (div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos])⟩
  have htL : tL ∈ Set.Ioo 0 (2 * Real.pi) :=
    ⟨div_pos (mul_pos (by positivity) (by linarith)) hn_pos,
      (div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos])⟩
  have hcL : 0 < 2 * (2 * (1 - Real.cos tL)) / ((2 * (1 - Real.cos tL)) ^ 2 + 1) := by
    have := one_sub_cos_pos_of_mem_Ioo htL; positivity
  have hc₁ : 0 < 2 * (2 * (1 - Real.cos t₁)) / ((2 * (1 - Real.cos t₁)) ^ 2 + 1) := by
    have := one_sub_cos_pos_of_mem_Ioo ht₁; positivity
  have hnormL : ‖(WithLp.toLp 2 ![-Real.sin tL, Real.cos tL, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    norm_planarUnitVec (by linear_combination Real.sin_sq_add_cos_sq tL)
  have hnormR : ‖(WithLp.toLp 2 ![Real.sin t₁, -Real.cos t₁, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    norm_planarUnitVec (by linear_combination Real.sin_sq_add_cos_sq t₁)
  have hnL : normalizedCross (sphericalCardioid tL) (sphericalCardioid 0) =
      WithLp.toLp 2 ![-Real.sin tL, Real.cos tL, 0] := by
    rw [normalizedCross_def, cross_sphericalCardioid_zero_eq, norm_smul, hnormL, mul_one,
      Real.norm_eq_abs, abs_of_pos hcL, inv_smul_smul₀ hcL.ne']
  have hnR : normalizedCross (sphericalCardioid 0) (sphericalCardioid t₁) =
      WithLp.toLp 2 ![Real.sin t₁, -Real.cos t₁, 0] := by
    rw [normalizedCross_def, cross_zero_sphericalCardioid_eq, norm_smul, hnormR, mul_one,
      Real.norm_eq_abs, abs_of_pos hc₁, inv_smul_smul₀ hc₁.ne']
  have htL_eq : tL = (2 : ℕ) * Real.pi - t₁ := by
    dsimp [tL, t₁]; field_simp [hn_pos.ne']
  have hsinL : Real.sin tL = -Real.sin t₁ := by
    rw [htL_eq, Real.sin_nat_mul_pi_sub]; norm_num
  have hcosL : Real.cos tL = Real.cos t₁ := by
    rw [htL_eq, Real.cos_nat_mul_pi_sub]; norm_num
  rw [hnL, hnR, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, hsinL, hcosL]
  have hcos2 : Real.cos (4 * Real.pi / (n : ℝ)) = Real.cos t₁ ^ 2 - Real.sin t₁ ^ 2 := by
    have h := Real.cos_two_mul t₁
    have hs := Real.sin_sq_add_cos_sq t₁
    rw [show 2 * t₁ = 4 * Real.pi / (n : ℝ) by dsimp [t₁]; ring] at h
    linarith
  rw [hcos2]; simp; ring

/-- As `n → ∞`, the inner product of the two normalized cusp-adjacent edge normals converges to
`-1`. -/
theorem tendsto_inner_normalized_cross_sphericalCardioid_cusp :
    Tendsto (fun n : ℕ ↦
      ⟪normalizedCross (sphericalCardioid (2 * Real.pi * ((n : ℝ) - 1) / (n : ℝ)))
          (sphericalCardioid 0),
        normalizedCross (sphericalCardioid 0)
          (sphericalCardioid (2 * Real.pi / (n : ℝ)))⟫_ℝ) atTop (𝓝 (-1)) := by
  have harg : Tendsto (fun n : ℕ ↦ 4 * Real.pi / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcos : Tendsto (fun n : ℕ ↦ -Real.cos (4 * Real.pi / (n : ℝ))) atTop (𝓝 (-1)) := by
    simpa using (Real.continuous_cos.continuousAt.tendsto.comp harg).neg
  refine hcos.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  exact (inner_normalized_cross_sphericalCardioid_cusp hn).symm

/-! ### Part 2: Non-Frenet exponential-spiral space curve -/

/-- Smooth exponential-spiral curve
`s ↦ (e^{-2s²} + s²)⁻¹ • (e^{-s²} cos(e^s), e^{-s²} sin(e^s), s)` in
`EuclideanSpace ℝ (Fin 3)`. -/
def nonFrenetCurveLine (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (Real.exp (-2 * s ^ 2) + s ^ 2)⁻¹ •
    WithLp.toLp 2 ![Real.exp (-s ^ 2) * Real.cos (Real.exp s),
      Real.exp (-s ^ 2) * Real.sin (Real.exp s), s]

theorem nonFrenetCurveLine_apply (s : ℝ) :
    nonFrenetCurveLine s =
      (Real.exp (-2 * s ^ 2) + s ^ 2)⁻¹ •
        WithLp.toLp 2 ![Real.exp (-s ^ 2) * Real.cos (Real.exp s),
          Real.exp (-s ^ 2) * Real.sin (Real.exp s), s] := by
  rfl

/-- Tangent reparametrization `t ↦ tan((t - π) / 2)` mapping `(0, 2π)` diffeomorphically onto `ℝ`.
-/
def nonFrenetReparam (t : ℝ) : ℝ :=
  Real.tan ((t - Real.pi) / 2)

theorem nonFrenetReparam_apply (t : ℝ) : nonFrenetReparam t = Real.tan ((t - Real.pi) / 2) := by
  rfl

/-- Closed non-Frenet curve on `[0, 2π]`, equal to `0` at `t = 0` and `t = 2π` and to
`nonFrenetCurveLine (nonFrenetReparam t)` on `(0, 2π)`. -/
def nonFrenetCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if t = 0 ∨ t = 2 * Real.pi then 0 else nonFrenetCurveLine (nonFrenetReparam t)

theorem nonFrenetCurve_apply (t : ℝ) :
    nonFrenetCurve t =
      if t = 0 ∨ t = 2 * Real.pi then 0 else nonFrenetCurveLine (nonFrenetReparam t) := by
  rfl

@[simp]
theorem nonFrenetCurve_zero : nonFrenetCurve 0 = 0 := by simp [nonFrenetCurve_apply]

@[simp]
theorem nonFrenetCurve_two_pi : nonFrenetCurve (2 * Real.pi) = 0 := by simp [nonFrenetCurve_apply]

/-- On the open interval `(0, 2π)`, `nonFrenetCurve` agrees with
`nonFrenetCurveLine ∘ nonFrenetReparam`. -/
theorem nonFrenetCurve_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo 0 (2 * Real.pi)) :
    nonFrenetCurve t = nonFrenetCurveLine (nonFrenetReparam t) :=
  ite_eq_right_iff.mpr fun h ↦ h.elim (fun h0 ↦ (ht.1.ne' h0).elim) (fun h2 ↦ (ht.2.ne h2).elim)

/-- Strict positivity of the denominator `e^{-2s²} + s²` for all `s : ℝ`. -/
theorem pos_denom_nonFrenetCurveLine (s : ℝ) : 0 < Real.exp (-2 * s ^ 2) + s ^ 2 :=
  add_pos_of_pos_of_nonneg (Real.exp_pos _) (sq_nonneg s)

/-- `nonFrenetCurveLine` is `C^∞`-smooth on `ℝ`. -/
theorem contDiff_nonFrenetCurveLine : ContDiff ℝ ∞ nonFrenetCurveLine := by
  have hexp1 : ContDiff ℝ ∞ (fun s : ℝ ↦ Real.exp (-s ^ 2)) :=
    Real.contDiff_exp.comp (contDiff_id.pow 2).neg
  have hexp2 : ContDiff ℝ ∞ (fun s : ℝ ↦ Real.exp (-2 * s ^ 2)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2))
  have hden : ContDiff ℝ ∞ (fun s : ℝ ↦ (Real.exp (-2 * s ^ 2) + s ^ 2)⁻¹) :=
    (hexp2.add (contDiff_id.pow 2)).inv fun s ↦ (pos_denom_nonFrenetCurveLine s).ne'
  exact hden.smul (contDiff_toLp3
    (hexp1.mul (Real.contDiff_cos.comp Real.contDiff_exp))
    (hexp1.mul (Real.contDiff_sin.comp Real.contDiff_exp))
    contDiff_id)

/-- Exact Euclidean norm identity `‖nonFrenetCurveLine s‖ = (√(e^{-2s²} + s²))⁻¹`. -/
theorem norm_nonFrenetCurveLine (s : ℝ) :
    ‖nonFrenetCurveLine s‖ = (Real.sqrt (Real.exp (-2 * s ^ 2) + s ^ 2))⁻¹ := by
  set D := Real.exp (-2 * s ^ 2) + s ^ 2
  have hpos : 0 < D := pos_denom_nonFrenetCurveLine s
  rw [nonFrenetCurveLine_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Real.norm_eq_abs, sq_abs]
  have hexp_sq : Real.exp (-s ^ 2) ^ 2 = Real.exp (-2 * s ^ 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hsum : (Real.exp (-s ^ 2) * Real.cos (Real.exp s)) ^ 2 +
      (Real.exp (-s ^ 2) * Real.sin (Real.exp s)) ^ 2 + s ^ 2 = D := by
    dsimp [D]
    calc
      (Real.exp (-s ^ 2) * Real.cos (Real.exp s)) ^ 2 +
          (Real.exp (-s ^ 2) * Real.sin (Real.exp s)) ^ 2 + s ^ 2
          = Real.exp (-s ^ 2) ^ 2 *
              (Real.cos (Real.exp s) ^ 2 + Real.sin (Real.exp s) ^ 2) + s ^ 2 := by ring
      _ = Real.exp (-2 * s ^ 2) + s ^ 2 := by rw [hexp_sq, Real.cos_sq_add_sin_sq, mul_one]
  rw [hsum]
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hpos
  calc D⁻¹ * Real.sqrt D
      = (Real.sqrt D * Real.sqrt D)⁻¹ * Real.sqrt D := by rw [Real.mul_self_sqrt hpos.le]
    _ = (Real.sqrt D)⁻¹ := by rw [mul_inv, inv_mul_cancel_right₀ hsqrt_pos.ne']

/-- As `s → +∞`, `nonFrenetCurveLine s → 0`. -/
theorem tendsto_nonFrenetCurveLine_atTop : Tendsto nonFrenetCurveLine atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
    (Eventually.of_forall fun s ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with s hs
  have hs_pos : 0 < s := by positivity
  rw [norm_nonFrenetCurveLine]
  refine inv_anti₀ hs_pos ?_
  calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs_pos.le).symm
    _ ≤ Real.sqrt (Real.exp (-2 * s ^ 2) + s ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [Real.exp_pos (-2 * s ^ 2)])

/-- As `s → -∞`, `nonFrenetCurveLine s → 0`. -/
theorem tendsto_nonFrenetCurveLine_atBot : Tendsto nonFrenetCurveLine atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hupper : Tendsto (fun s : ℝ ↦ (-s)⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun s ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_le_atBot (-1 : ℝ)] with s hs
  have hns_pos : 0 < -s := by linarith
  rw [norm_nonFrenetCurveLine]
  refine inv_anti₀ hns_pos ?_
  calc -s = Real.sqrt ((-s) ^ 2) := (Real.sqrt_sq hns_pos.le).symm
    _ ≤ Real.sqrt (Real.exp (-2 * s ^ 2) + s ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [Real.exp_pos (-2 * s ^ 2)])

/-- `nonFrenetReparam` maps `(0, 2π)` bijectively onto `ℝ`. -/
theorem bijOn_nonFrenetReparam :
    Set.BijOn nonFrenetReparam (Set.Ioo 0 (2 * Real.pi)) Set.univ := by
  refine ⟨fun _ _ ↦ Set.mem_univ _, fun t₁ ht₁ t₂ ht₂ h ↦ ?_, fun y _ ↦ ?_⟩
  · have h1 : (t₁ - Real.pi) / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
    have h2 : (t₂ - Real.pi) / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
    linarith [Real.strictMonoOn_tan.injOn h1 h2 h]
  · refine ⟨2 * Real.arctan y + Real.pi,
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan y], by linarith [Real.arctan_lt_pi_div_two y]⟩,
      ?_⟩
    rw [nonFrenetReparam_apply, show (2 * Real.arctan y + Real.pi - Real.pi) / 2 = Real.arctan y
      by ring, Real.tan_arctan]

/-- `nonFrenetReparam` is `C^∞`-smooth on `(0, 2π)`. -/
theorem contDiffOn_nonFrenetReparam :
    ContDiffOn ℝ ∞ nonFrenetReparam (Set.Ioo 0 (2 * Real.pi)) := by
  intro t ht
  have hcos : Real.cos ((t - Real.pi) / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne'
  have hlin : ContDiffAt ℝ ∞ (fun s : ℝ ↦ (s - Real.pi) / 2) t :=
    (contDiffAt_id.sub contDiffAt_const).div_const 2
  have htan : ContDiffAt ℝ ∞ nonFrenetReparam t := by
    have hfun : nonFrenetReparam = fun s ↦ Real.sin ((s - Real.pi) / 2) /
        Real.cos ((s - Real.pi) / 2) := by
      ext s; simp [nonFrenetReparam_apply, Real.tan_eq_sin_div_cos]
    rw [hfun]
    exact (Real.contDiff_sin.contDiffAt.comp t hlin).div
      (Real.contDiff_cos.contDiffAt.comp t hlin) hcos
  exact htan.contDiffWithinAt

/-- The closed curve `nonFrenetCurve` is continuous on the compact interval `[0, 2π]`. -/
theorem continuousOn_nonFrenetCurve : ContinuousOn nonFrenetCurve (Set.Icc 0 (2 * Real.pi)) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [ContinuousWithinAt, nonFrenetCurve_zero]
    have hlin : Tendsto (fun s : ℝ ↦ (s - Real.pi) / 2) (𝓝[>] 0) (𝓝[>] (-(Real.pi / 2))) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun s : ℝ ↦ (s - Real.pi) / 2) := by continuity
        simpa [neg_div] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [Set.mem_Ioi] at hs ⊢; linarith
    have hgt : Tendsto nonFrenetCurve (𝓝[>] 0) (𝓝 0) := by
      refine (tendsto_nonFrenetCurveLine_atBot.comp
        (Real.tendsto_tan_neg_pi_div_two.comp hlin)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi)] with s hs
      exact (nonFrenetCurve_of_mem_Ioo hs).symm
    have hpt : Tendsto nonFrenetCurve (𝓝[{0}] 0) (𝓝 0) := by
      rw [nhdsWithin_singleton]
      exact (tendsto_pure_nhds _ _).trans_eq (by simp)
    have hunion : Tendsto nonFrenetCurve (𝓝[Set.Ioi 0 ∪ {0}] 0) (𝓝 0) := by
      rw [nhdsWithin_union]; exact hgt.sup hpt
    exact hunion.mono_left (nhdsWithin_mono 0 fun s hs ↦
      (eq_or_lt_of_le hs.1).elim (Or.inr ∘ Eq.symm) Or.inl)
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · rw [ContinuousWithinAt, nonFrenetCurve_two_pi]
      have hlin : Tendsto (fun s : ℝ ↦ (s - Real.pi) / 2)
          (𝓝[<] (2 * Real.pi)) (𝓝[<] (Real.pi / 2)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc : Continuous (fun s : ℝ ↦ (s - Real.pi) / 2) := by continuity
          have heq : (2 * Real.pi - Real.pi) / 2 = Real.pi / 2 := by ring
          exact heq ▸ (hc.tendsto (2 * Real.pi)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          simp only [Set.mem_Iio] at hs ⊢; linarith
      have hlt : Tendsto nonFrenetCurve (𝓝[<] (2 * Real.pi)) (𝓝 0) := by
        refine (tendsto_nonFrenetCurveLine_atTop.comp
          (Real.tendsto_tan_pi_div_two.comp hlin)).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < 2 * Real.pi)] with s hs
        exact (nonFrenetCurve_of_mem_Ioo hs).symm
      have hpt : Tendsto nonFrenetCurve (𝓝[{2 * Real.pi}] (2 * Real.pi)) (𝓝 0) := by
        rw [nhdsWithin_singleton]
        exact (tendsto_pure_nhds _ _).trans_eq (by simp)
      have hunion : Tendsto nonFrenetCurve
          (𝓝[Set.Iio (2 * Real.pi) ∪ {2 * Real.pi}] (2 * Real.pi)) (𝓝 0) := by
        rw [nhdsWithin_union]; exact hlt.sup hpt
      exact hunion.mono_left (nhdsWithin_mono _ fun s hs ↦
        (eq_or_lt_of_le hs.2).elim Or.inr Or.inl)
    · have hmem : Set.Ioo 0 (2 * Real.pi) ∈ 𝓝 t := Ioo_mem_nhds ht_pos ht_lt
      have hc : ContinuousAt (fun s ↦ nonFrenetCurveLine (nonFrenetReparam s)) t :=
        (contDiff_nonFrenetCurveLine.continuous.comp_continuousOn
          contDiffOn_nonFrenetReparam.continuousOn).continuousAt hmem
      exact (hc.congr (by
        filter_upwards [hmem] with s hs
        exact (nonFrenetCurve_of_mem_Ioo hs).symm)).continuousWithinAt

/-! ### Velocity, regularity for `s ≥ 2`, asymptotic tangent, and infinite oscillation -/

private def nonFrenetDenom (s : ℝ) : ℝ :=
  Real.exp (-2 * s ^ 2) + s ^ 2

private lemma hasDerivAt_nonFrenetDenom (s : ℝ) :
    HasDerivAt nonFrenetDenom ((-4 * s) * Real.exp (-2 * s ^ 2) + 2 * s) s := by
  unfold nonFrenetDenom
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s :=
    ((hasDerivAt_id' s).pow 2).congr_deriv (by ring)
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * u ^ 2))
      ((-4 * s) * Real.exp (-2 * s ^ 2)) s :=
    ((hsq.const_mul (-2)).exp).congr_deriv (by ring)
  exact hexp.add hsq

private lemma hasDerivAt_nonFrenetCurveLine (s : ℝ) :
    HasDerivAt nonFrenetCurveLine
      (let D := Real.exp (-2 * s ^ 2) + s ^ 2
       let D' := (-4 * s) * Real.exp (-2 * s ^ 2) + 2 * s
       let u₀ := Real.exp (-s ^ 2) * Real.cos (Real.exp s)
       let u₀' := Real.exp (-s ^ 2) *
         (-2 * s * Real.cos (Real.exp s) - Real.exp s * Real.sin (Real.exp s))
       let u₁ := Real.exp (-s ^ 2) * Real.sin (Real.exp s)
       let u₁' := Real.exp (-s ^ 2) *
         (-2 * s * Real.sin (Real.exp s) + Real.exp s * Real.cos (Real.exp s))
       (D ^ 2)⁻¹ • WithLp.toLp 2
        ![u₀' * D - u₀ * D',
          u₁' * D - u₁ * D',
          -s ^ 2 + (1 + 4 * s ^ 2) * Real.exp (-2 * s ^ 2)]) s := by
  have hD := hasDerivAt_nonFrenetDenom s
  have hD_ne : nonFrenetDenom s ≠ 0 := (pos_denom_nonFrenetCurveLine s).ne'
  have hexp1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2)) ((-2 * s) * Real.exp (-s ^ 2)) s := by
    have hsq : HasDerivAt (fun u : ℝ ↦ -u ^ 2) (-2 * s) s :=
      (((hasDerivAt_id' s).pow 2).neg).congr_deriv (by ring)
    exact hsq.exp.congr_deriv (by ring)
  have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (Real.exp u))
      (-Real.sin (Real.exp s) * Real.exp s) s :=
    (Real.hasDerivAt_exp s).cos
  have hsin : HasDerivAt (fun u : ℝ ↦ Real.sin (Real.exp u))
      (Real.cos (Real.exp s) * Real.exp s) s :=
    (Real.hasDerivAt_exp s).sin
  have hu₀_num : HasDerivAt (fun u ↦ Real.exp (-u ^ 2) * Real.cos (Real.exp u))
      (Real.exp (-s ^ 2) *
        (-2 * s * Real.cos (Real.exp s) - Real.exp s * Real.sin (Real.exp s))) s :=
    (hexp1.mul hcos).congr_deriv (by ring)
  have hu₁_num : HasDerivAt (fun u ↦ Real.exp (-u ^ 2) * Real.sin (Real.exp u))
      (Real.exp (-s ^ 2) *
        (-2 * s * Real.sin (Real.exp s) + Real.exp s * Real.cos (Real.exp s))) s :=
    (hexp1.mul hsin).congr_deriv (by ring)
  have hu₀ := hu₀_num.div hD hD_ne
  have hu₁ := hu₁_num.div hD hD_ne
  have hc₂ : HasDerivAt (fun u ↦ u / nonFrenetDenom u)
      ((-s ^ 2 + (1 + 4 * s ^ 2) * Real.exp (-2 * s ^ 2)) / nonFrenetDenom s ^ 2) s := by
    refine ((hasDerivAt_id' s).div hD hD_ne).congr_deriv ?_
    unfold nonFrenetDenom; field_simp [hD_ne]; ring
  have hvec := hasDerivAt_toLp3 hu₀ hu₁ hc₂
  have hfun : nonFrenetCurveLine = fun u ↦ WithLp.toLp 2
      ![Real.exp (-u ^ 2) * Real.cos (Real.exp u) / nonFrenetDenom u,
        Real.exp (-u ^ 2) * Real.sin (Real.exp u) / nonFrenetDenom u,
        u / nonFrenetDenom u] := by
    ext u i; rw [nonFrenetCurveLine_apply]; fin_cases i <;> simp [nonFrenetDenom, div_eq_inv_mul]
  rw [hfun]
  refine hvec.congr_deriv ?_
  ext i; fin_cases i <;> simp [nonFrenetDenom, div_eq_inv_mul]

/-- Explicit third-coordinate derivative formula for `nonFrenetCurveLine`. -/
theorem deriv_nonFrenetCurveLine_coord2 (s : ℝ) :
    WithLp.ofLp (deriv nonFrenetCurveLine s) 2 =
      (-s ^ 2 + (1 + 4 * s ^ 2) * Real.exp (-2 * s ^ 2)) /
        (Real.exp (-2 * s ^ 2) + s ^ 2) ^ 2 := by
  rw [(hasDerivAt_nonFrenetCurveLine s).deriv]
  simp [div_eq_inv_mul]

/-- For every `s ≥ 2`, the third coordinate of `deriv nonFrenetCurveLine s` is strictly negative.
-/
theorem deriv_nonFrenetCurveLine_coord2_neg_of_two_le {s : ℝ} (hs : 2 ≤ s) :
    WithLp.ofLp (deriv nonFrenetCurveLine s) 2 < 0 := by
  rw [deriv_nonFrenetCurveLine_coord2]
  have hs2 : 4 ≤ s ^ 2 := by nlinarith
  have hexp_ge : 2 * s ^ 2 + 1 ≤ Real.exp (2 * s ^ 2) := Real.add_one_le_exp (2 * s ^ 2)
  have hmul0 : s ^ 2 * (2 * s ^ 2 + 1) ≤ s ^ 2 * Real.exp (2 * s ^ 2) :=
    mul_le_mul_of_nonneg_left hexp_ge (by positivity)
  have hpoly : 1 + 4 * s ^ 2 < s ^ 2 * Real.exp (2 * s ^ 2) := by nlinarith
  have hmul : (1 + 4 * s ^ 2) * Real.exp (-2 * s ^ 2) <
      s ^ 2 * Real.exp (2 * s ^ 2) * Real.exp (-2 * s ^ 2) :=
    mul_lt_mul_of_pos_right hpoly (Real.exp_pos _)
  have hexp_cancel : Real.exp (2 * s ^ 2) * Real.exp (-2 * s ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  rw [mul_assoc, hexp_cancel, mul_one] at hmul
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (pos_denom_nonFrenetCurveLine s))

/-- Regularity on `[2, ∞)`: for every `s ≥ 2`, `deriv nonFrenetCurveLine s ≠ 0`. -/
theorem deriv_nonFrenetCurveLine_ne_zero_of_two_le {s : ℝ} (hs : 2 ≤ s) :
    deriv nonFrenetCurveLine s ≠ 0 := fun h0 ↦ by
  have := deriv_nonFrenetCurveLine_coord2_neg_of_two_le hs
  simp [h0] at this

/-- Unit velocity map `s ↦ deriv nonFrenetCurveLine s / ‖deriv nonFrenetCurveLine s‖` on `S²`,
defaulting to `-sphereK` at any stationary parameter. -/
def nonFrenetUnitVelocity (s : ℝ) : S² :=
  if h : deriv nonFrenetCurveLine s ≠ 0 then
    ⟨‖deriv nonFrenetCurveLine s‖⁻¹ • deriv nonFrenetCurveLine s, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
  else
    -sphereK

/-- Ambient vector formula for `nonFrenetUnitVelocity s` whenever
`deriv nonFrenetCurveLine s ≠ 0`. -/
theorem coe_nonFrenetUnitVelocity_of_ne_zero {s : ℝ} (h : deriv nonFrenetCurveLine s ≠ 0) :
    (nonFrenetUnitVelocity s).1 =
      ‖deriv nonFrenetCurveLine s‖⁻¹ • deriv nonFrenetCurveLine s := by
  have hd : nonFrenetUnitVelocity s =
      ⟨‖deriv nonFrenetCurveLine s‖⁻¹ • deriv nonFrenetCurveLine s, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩ := by
    unfold nonFrenetUnitVelocity
    exact dite_eq_left_of_eq_true (eq_true h)
  exact congrArg Subtype.val hd

/-- For `s ≥ 2`, `nonFrenetUnitVelocity s` equals the normalized velocity vector. -/
@[simp]
theorem coe_nonFrenetUnitVelocity_of_two_le {s : ℝ} (hs : 2 ≤ s) :
    (nonFrenetUnitVelocity s).1 =
      ‖deriv nonFrenetCurveLine s‖⁻¹ • deriv nonFrenetCurveLine s :=
  coe_nonFrenetUnitVelocity_of_ne_zero (deriv_nonFrenetCurveLine_ne_zero_of_two_le hs)

private lemma transverse_quotient_bound {s a b : ℝ} (hs : 2 ≤ s) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    let D := Real.exp (-2 * s ^ 2) + s ^ 2
    let D' := (-4 * s) * Real.exp (-2 * s ^ 2) + 2 * s
    |s ^ 2 * ((D ^ 2)⁻¹ *
      (Real.exp (-s ^ 2) * (-2 * s * a + Real.exp s * b) * D -
        Real.exp (-s ^ 2) * a * D'))| ≤ 9 * Real.exp (-s) := by
  intro D D'
  have hs_pos : 0 < s := by linarith
  have hexp_le1 : Real.exp (-2 * s ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hD_pos : 0 < D := pos_denom_nonFrenetCurveLine s
  have hD_ge : s ^ 2 ≤ D := by dsimp [D]; linarith [Real.exp_pos (-2 * s ^ 2)]
  have hD_le : D ≤ 2 * s ^ 2 := by dsimp [D]; nlinarith
  have hD'_abs : |D'| ≤ 3 * s ^ 2 := by
    have h1 : -4 * s ≤ D' := by dsimp [D']; nlinarith [Real.exp_pos (-2 * s ^ 2)]
    have h2 : D' ≤ 2 * s := by dsimp [D']; nlinarith [Real.exp_pos (-2 * s ^ 2)]
    rw [abs_le]; constructor <;> nlinarith
  have hexp_s : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hexp_prod : Real.exp (-s ^ 2) * Real.exp s ≤ Real.exp (-s) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hexp_sq : Real.exp (-s ^ 2) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by nlinarith)
  have hD2_ge : s ^ 4 ≤ D ^ 2 := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) hD_ge 2
  have hfac : s ^ 2 * (D ^ 2)⁻¹ ≤ (s ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < D ^ 2)]
    calc s ^ 2 = (s ^ 2)⁻¹ * s ^ 4 := by field_simp [hs_pos.ne']
      _ ≤ (s ^ 2)⁻¹ * D ^ 2 := mul_le_mul_of_nonneg_left hD2_ge (by positivity)
  set u := Real.exp (-s ^ 2) * a
  set u' := Real.exp (-s ^ 2) * (-2 * s * a + Real.exp s * b)
  have hu : |u| ≤ Real.exp (-s) := by
    dsimp [u]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le ha).trans hexp_sq
  have hu' : |u'| ≤ 3 * Real.exp (-s) := by
    dsimp [u']; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have htrig : |-2 * s * a + Real.exp s * b| ≤ 3 * Real.exp s := by
      rw [abs_le] at ha hb ⊢
      constructor <;> nlinarith [Real.exp_pos s]
    calc Real.exp (-s ^ 2) * |-2 * s * a + Real.exp s * b|
        ≤ Real.exp (-s ^ 2) * (3 * Real.exp s) :=
          mul_le_mul_of_nonneg_left htrig (Real.exp_pos _).le
      _ = 3 * (Real.exp (-s ^ 2) * Real.exp s) := by ring
      _ ≤ 3 * Real.exp (-s) := by linarith
  have hnum : |u' * D - u * D'| ≤ 9 * s ^ 2 * Real.exp (-s) := by
    calc |u' * D - u * D'|
        ≤ |u' * D| + |u * D'| := abs_sub _ _
      _ = |u'| * D + |u| * |D'| := by rw [abs_mul u' D, abs_mul u D', abs_of_pos hD_pos]
      _ ≤ 3 * Real.exp (-s) * (2 * s ^ 2) + Real.exp (-s) * (3 * s ^ 2) := by gcongr
      _ = 9 * s ^ 2 * Real.exp (-s) := by ring
  change |s ^ 2 * ((D ^ 2)⁻¹ * (u' * D - u * D'))| ≤ 9 * Real.exp (-s)
  rw [← mul_assoc, abs_mul, abs_of_pos (by positivity : 0 < s ^ 2 * (D ^ 2)⁻¹)]
  calc s ^ 2 * (D ^ 2)⁻¹ * |u' * D - u * D'|
      ≤ (s ^ 2)⁻¹ * (9 * s ^ 2 * Real.exp (-s)) := by gcongr
    _ = 9 * Real.exp (-s) := by field_simp [hs_pos.ne']

/-- Asymptotic tangent limit: as `s → +∞`, `nonFrenetUnitVelocity s` converges to
`-sphereK = (0, 0, -1)`. -/
theorem tendsto_nonFrenetUnitVelocity_atTop :
    Tendsto (fun s ↦ (nonFrenetUnitVelocity s).1) atTop (𝓝 (-sphereK.1)) := by
  set W : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ (s ^ 2) • deriv nonFrenetCurveLine s
  have hexp0 : Tendsto (fun s : ℝ ↦ Real.exp (-s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hexp2 : Tendsto (fun s : ℝ ↦ Real.exp (-2 * s ^ 2)) atTop (𝓝 0) := by
    have h2sq : Tendsto (fun s : ℝ ↦ 2 * s ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h2sq)).congr fun s ↦ ?_
    dsimp; congr 1; ring
  have hW₀ : Tendsto (fun s ↦ WithLp.ofLp (W s) 0) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hexp0.const_mul 9) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with s hs
    have hb := transverse_quotient_bound hs (Real.abs_cos_le_one (Real.exp s))
      (by rw [abs_neg]; exact Real.abs_sin_le_one (Real.exp s))
    rw [Real.norm_eq_abs]
    convert hb using 2
    simp only [W, (hasDerivAt_nonFrenetCurveLine s).deriv, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero]
    ring
  have hW₁ : Tendsto (fun s ↦ WithLp.ofLp (W s) 1) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hexp0.const_mul 9) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with s hs
    have hb := transverse_quotient_bound hs (Real.abs_sin_le_one (Real.exp s))
      (Real.abs_cos_le_one (Real.exp s))
    rw [Real.norm_eq_abs]
    convert hb using 2
    simp only [W, (hasDerivAt_nonFrenetCurveLine s).deriv, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hW₂ : Tendsto (fun s ↦ WithLp.ofLp (W s) 2) atTop (𝓝 (-1)) := by
    have hinv2 : Tendsto (fun s : ℝ ↦ (s ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
    have hnum : Tendsto (fun s : ℝ ↦ -1 + ((s ^ 2)⁻¹ + 4) * Real.exp (-2 * s ^ 2))
        atTop (𝓝 (-1)) := by
      simpa using (tendsto_const_nhds (x := (-1 : ℝ))).add
        ((hinv2.add (tendsto_const_nhds (x := (4 : ℝ)))).mul hexp2)
    have hden : Tendsto (fun s : ℝ ↦ (Real.exp (-2 * s ^ 2) * (s ^ 2)⁻¹ + 1) ^ 2)
        atTop (𝓝 1) := by
      simpa using ((hexp2.mul hinv2).add (tendsto_const_nhds (x := (1 : ℝ)))).pow 2
    have hdiv : Tendsto (fun s ↦ (-1 + ((s ^ 2)⁻¹ + 4) * Real.exp (-2 * s ^ 2)) /
        (Real.exp (-2 * s ^ 2) * (s ^ 2)⁻¹ + 1) ^ 2) atTop (𝓝 (-1)) := by
      convert hnum.div hden one_ne_zero using 1; norm_num
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with s hs
    have hs0 : s ≠ 0 := by linarith
    have hD0 : Real.exp (-2 * s ^ 2) + s ^ 2 ≠ 0 := (pos_denom_nonFrenetCurveLine s).ne'
    have hD1 : Real.exp (-2 * s ^ 2) * (s ^ 2)⁻¹ + 1 ≠ 0 := by positivity
    simp only [W, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, deriv_nonFrenetCurveLine_coord2]
    field_simp [hs0, hD0, hD1]
  have hW : Tendsto W atTop (𝓝 (-sphereK.1)) := by
    have hpi : Tendsto (fun s ↦ WithLp.ofLp (W s)) atTop (𝓝 (WithLp.ofLp (-sphereK.1))) := by
      rw [tendsto_pi_nhds]
      intro i; fin_cases i
      · simpa [coe_sphereK] using hW₀
      · simpa [coe_sphereK] using hW₁
      · simpa [coe_sphereK] using hW₂
    exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.continuousAt.tendsto.comp hpi).congr
      fun _ ↦ rfl
  have hnk : ‖-sphereK.1‖ = 1 := by rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp sphereK.2
  have hnormW : Tendsto (fun s ↦ ‖W s‖⁻¹ • W s) atTop (𝓝 (-sphereK.1)) := by
    simpa [hnk] using ((hW.norm.inv₀ (by rw [hnk]; exact one_ne_zero)).smul hW)
  refine hnormW.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with s hs
  have hs2 : 0 < s ^ 2 := by positivity
  rw [coe_nonFrenetUnitVelocity_of_two_le hs]
  simp only [W, norm_smul, Real.norm_eq_abs, abs_of_pos hs2, smul_smul]
  congr 1; field_simp [hs2.ne']

/-- Exact evaluation of the `y`-coordinate of `deriv nonFrenetCurveLine` at `s_k = log(k π)` for
`k ≥ 1`: all auxiliary quotient terms vanish because `sin(k π) = 0`. -/
theorem deriv_nonFrenetCurveLine_coord1_log_mul_pi {k : ℕ} (hk : 1 ≤ k) :
    let s := Real.log ((k : ℝ) * Real.pi)
    WithLp.ofLp (deriv nonFrenetCurveLine s) 1 =
      Real.exp (-s ^ 2) * ((k : ℝ) * Real.pi) * (-1 : ℝ) ^ k /
        (Real.exp (-2 * s ^ 2) + s ^ 2) := by
  dsimp only
  set s := Real.log ((k : ℝ) * Real.pi)
  have hk_pos : 0 < (k : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos
  have hexp_s : Real.exp s = (k : ℝ) * Real.pi := Real.exp_log hk_pos
  have hsin : Real.sin (Real.exp s) = 0 := by rw [hexp_s, Real.sin_nat_mul_pi]
  have hcos : Real.cos (Real.exp s) = (-1 : ℝ) ^ k := by rw [hexp_s, Real.cos_nat_mul_pi]
  have hD : Real.exp (-2 * s ^ 2) + s ^ 2 ≠ 0 := (pos_denom_nonFrenetCurveLine s).ne'
  rw [(hasDerivAt_nonFrenetCurveLine s).deriv]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  rw [hsin, hcos, hexp_s]
  field_simp [hD]; ring

private lemma two_le_log_mul_pi_of_eight_le {k : ℕ} (hk : 8 ≤ k) :
    2 ≤ Real.log ((k : ℝ) * Real.pi) := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2)]
    have h2 : (1 / 2 : ℝ) * Real.exp (1 / 2) ≤ Real.exp (-1 / 2) * Real.exp (1 / 2) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    rw [← Real.exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.exp_zero] at h2
    linarith
  have hexp2 : Real.exp 2 ≤ 16 := by
    have h4 := Real.exp_nat_mul (1 / 2 : ℝ) 4
    norm_num at h4
    rw [h4]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 4).trans (by norm_num)
  have hk_ge : (8 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hk_pi : Real.exp 2 < (k : ℝ) * Real.pi := by nlinarith [Real.pi_gt_three]
  rw [← Real.log_exp 2]
  exact (Real.log_lt_log (Real.exp_pos 2) hk_pi).le

/-- For every even `k ≥ 8`, the `y`-coordinate of `nonFrenetUnitVelocity (log(k π))` is strictly
positive. -/
theorem nonFrenetUnitVelocity_coord1_pos_of_even {k : ℕ} (hk : 8 ≤ k) (heven : Even k) :
    0 < WithLp.ofLp (nonFrenetUnitVelocity (Real.log ((k : ℝ) * Real.pi))).1 1 := by
  set s := Real.log ((k : ℝ) * Real.pi)
  have hs : 2 ≤ s := two_le_log_mul_pi_of_eight_le hk
  have hn : 0 < ‖deriv nonFrenetCurveLine s‖ :=
    norm_pos_iff.mpr (deriv_nonFrenetCurveLine_ne_zero_of_two_le hs)
  have hk1 : 1 ≤ k := by omega
  have hk_pos : 0 < (k : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hk1) Real.pi_pos
  rw [coe_nonFrenetUnitVelocity_of_two_le hs, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    deriv_nonFrenetCurveLine_coord1_log_mul_pi hk1, heven.neg_one_pow, mul_one]
  exact mul_pos (inv_pos.mpr hn)
    (div_pos (mul_pos (Real.exp_pos _) hk_pos) (pos_denom_nonFrenetCurveLine s))

/-- For every odd `k ≥ 8`, the `y`-coordinate of `nonFrenetUnitVelocity (log(k π))` is strictly
negative. -/
theorem nonFrenetUnitVelocity_coord1_neg_of_odd {k : ℕ} (hk : 8 ≤ k) (hodd : Odd k) :
    WithLp.ofLp (nonFrenetUnitVelocity (Real.log ((k : ℝ) * Real.pi))).1 1 < 0 := by
  set s := Real.log ((k : ℝ) * Real.pi)
  have hs : 2 ≤ s := two_le_log_mul_pi_of_eight_le hk
  have hn : 0 < ‖deriv nonFrenetCurveLine s‖ :=
    norm_pos_iff.mpr (deriv_nonFrenetCurveLine_ne_zero_of_two_le hs)
  have hk1 : 1 ≤ k := by omega
  have hk_pos : 0 < (k : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hk1) Real.pi_pos
  rw [coe_nonFrenetUnitVelocity_of_two_le hs, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    deriv_nonFrenetCurveLine_coord1_log_mul_pi hk1, hodd.neg_one_pow]
  have hdiv : Real.exp (-s ^ 2) * ((k : ℝ) * Real.pi) * (-1) /
      (Real.exp (-2 * s ^ 2) + s ^ 2) < 0 :=
    div_neg_of_neg_of_pos (by nlinarith [Real.exp_pos (-s ^ 2)]) (pos_denom_nonFrenetCurveLine s)
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hn) hdiv

/-- Infinite oscillatory spiral of `nonFrenetUnitVelocity`: beyond any threshold `S : ℝ`, there
exist `S ≤ s₁ < s₂` at which the `y`-coordinate of `nonFrenetUnitVelocity` switches strictly from
positive to negative. -/
theorem exists_infinite_sign_changes_nonFrenetUnitVelocity (S : ℝ) :
    ∃ s₁ s₂ : ℝ, S ≤ s₁ ∧ s₁ < s₂ ∧
      0 < WithLp.ofLp (nonFrenetUnitVelocity s₁).1 1 ∧
      WithLp.ofLp (nonFrenetUnitVelocity s₂).1 1 < 0 := by
  let m : ℕ := max 4 ⌈Real.exp S⌉₊
  have hm4 : 4 ≤ m := le_max_left _ _
  have hm_exp : Real.exp S ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  let k₁ : ℕ := 2 * m
  let k₂ : ℕ := 2 * m + 1
  have hk₁8 : 8 ≤ k₁ := by omega
  have hk₂8 : 8 ≤ k₂ := by omega
  have hk₁_pos : 0 < (k₁ : ℝ) * Real.pi := mul_pos (by positivity) Real.pi_pos
  have hexp_lt : Real.exp S < (k₁ : ℝ) * Real.pi := by
    have hm_ge : (4 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm4
    have : (k₁ : ℝ) = 2 * (m : ℝ) := by dsimp [k₁]; push_cast; ring
    rw [this]; nlinarith [Real.pi_gt_three]
  refine ⟨Real.log ((k₁ : ℝ) * Real.pi), Real.log ((k₂ : ℝ) * Real.pi), ?_, ?_, ?_, ?_⟩
  · rw [← Real.log_exp S]
    exact (Real.log_lt_log (Real.exp_pos S) hexp_lt).le
  · refine Real.log_lt_log hk₁_pos ?_
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega)) Real.pi_pos
  · exact nonFrenetUnitVelocity_coord1_pos_of_even hk₁8 ⟨m, by omega⟩
  · exact nonFrenetUnitVelocity_coord1_neg_of_odd hk₂8 ⟨m, rfl⟩

end

end Papers.arxiv_2303_14555
