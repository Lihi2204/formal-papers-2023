module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiba Nassar, Krzysztof Podgórski, "Splinets
   1.5.0 -- Periodic Splinets", arXiv:2302.07552v1, https://arxiv.org/abs/2302.07552. Original
   paper copyright (c) 2023 Hiba Nassar and Krzysztof Podgórski, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07552.PeriodicSplinet
public import Papers.arxiv_2302_07552.Visualization
public import Papers.arxiv_2302_07552.Efficiency

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 6: Circular Wind Data Representation and Splinet Projection

This module formalizes the mathematical model and splinet projection properties of Section 6
("Application -- Wind dataset", lines 335–413) of Hiba Nassar and Krzysztof
Podgórski, *Splinets 1.5.0 -- Periodic Splinets* (`arXiv:2302.07552v1`).

1. **Circular angle parametrizations**: Bijective affine conversions `degToUnit` / `unitToDeg`
   between azimuth degrees `θ ∈ (0, 360]` and normalized circular coordinates `u ∈ (0, 1]`, as
   well as `degToRad` / `radToDeg` between `(0, 360]` and `(0, 2π]`.
2. **Four-variate daily circular functional time series (`WindDailySample`, `WindTimeSeries`)**:
   Models the 64-day bivariate height (`10m` and `50m`) circular functional process
   `X_i(θ) = (f_i^(10)(θ), v_i^(10)(θ), f_i^(50)(θ), v_i^(50)(θ))`, `i = 1, …, 64`, and its
   componentwise orthogonal projection `projectWindSample` / `projectWindTimeSeries` onto periodic
   splinets (`project()` in the `Splinets` R-package, lines 370–383).
3. **Sample-mean commutation (`splinetProject_sampleMean`)**: Proves that the `M`-day sample
   average commutes with `splinetProject ψ` and `splinetCoeffs ψ` (connecting the 64 daily curves in
   Figure 10 top panels to their 64-day averages in the bottom panels), and
   bounds the Parseval energy of the sample mean by the average Parseval energy.
4. **Exact Section 6 dyadic spline space parameters**:
   - Wind-direction histogram basis (lines 371–374, Figure 8): order `k = 3`,
     `N = 2` dyadic levels, dimension `n = 12` (`9` regular + `3` extra periodic splines),
     relative total support `9` (vs `6` regular), and `57` deduplicated inner products (`66`
     upper bound, `51` one-sided Gram–Schmidt, vs `78` naive).
   - Wind-speed scatter basis (line 394, Figure 9): order `k = 4`, `N = 3`
     dyadic levels, dimension `n = 32` (`28` regular + `4` extra periodic splines), relative total
     support `16` (vs `12` regular), and `256` deduplicated inner products (`272` upper bound,
     `220` one-sided Gram–Schmidt, vs `528` naive).

## Main declarations

* `degToUnit`, `unitToDeg`, `unitToDeg_degToUnit`, `degToUnit_unitToDeg`, `degToUnit_mem_Ioc`:
  circular degree-to-unit-circle parametrization.
* `degToRad`, `radToDeg`, `radToDeg_degToRad`, `degToRad_radToDeg`, `degToRad_mem_Ioc`,
  `polarVisMap_fst_degToUnit_eq_degToRad`: degree-to-radian conversion and polar map link.
* `projectWindSample`, `projectWindTimeSeries`, `splinetProject_sampleMean`,
  `splinetCoeffs_sampleMean`, `norm_sq_splinetProject_sampleMean_le`,
  `windSampleMean_project_comm`: componentwise `project()` operator and sample-mean commutation
  for `WindDailySample` / `WindTimeSeries` (from `Defs.lean`).
* `windHistogram_dim`, `windHistogram_relTotalSupport`, `windHistogram_innerProds`: exact
  Section 6 histogram splinet parameters (`k = 3, N = 2, n = 12`).
* `windSpeed_dim`, `windSpeed_relTotalSupport`, `windSpeed_innerProds`: exact Section 6
  wind-speed splinet parameters (`k = 4, N = 3, n = 32`).
* `exists_windTimeSeries_sixtyFourDay_witness`: concrete 64-day `L²((0, 1])` witness.

## Source correspondence

`ARXIVPeriodic_Splinets.tex` (`arXiv:2302.07552v1`), Section 6:
* Azimuth degrees `(0, 360)` to `[0, 1]` circular parametrization (lines 338, 352, 387):
  `degToUnit`, `unitToDeg`, `degToUnit_mem_Ioc`, `degToRad`, `radToDeg`, `degToRad_mem_Ioc`,
  `polarVisMap_fst_degToUnit_eq_degToRad`.
* Four-variate 64-day functional time series `X_i(θ)` (lines 352–358): `WindDailySample`,
  `WindTimeSeries`, `projectWindSample`, `projectWindTimeSeries`.
* Histogram basis `k = 3, N = 2, n = 12` (lines 371–374): `windHistogram_dim`,
  `windHistogram_relTotalSupport`, `windHistogram_innerProds`.
* Wind-speed basis `k = 4, N = 3, n = 32` (line 394): `windSpeed_dim`,
  `windSpeed_relTotalSupport`, `windSpeed_innerProds`.
* 64-day functional averages in Figure 10 (lines 405–411): `sampleMean`,
  `splinetProject_sampleMean`, `windSampleMean_project_comm`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_07552

open scoped RealInnerProductSpace

/-! ### 1. Circular Degree-to-Unit and Degree-to-Radian Parametrizations -/

/-- Map circular azimuth degrees `θ ∈ (0, 360]` to normalized unit-circle coordinates `u ∈ (0, 1]`
via `u = θ / 360`. -/
noncomputable def degToUnit (θ : ℝ) : ℝ :=
  θ / 360

/-- Inverse map from normalized unit-circle coordinates `u ∈ (0, 1]` to azimuth degrees
`θ ∈ (0, 360]` via `θ = 360 * u`. -/
noncomputable def unitToDeg (u : ℝ) : ℝ :=
  360 * u

@[simp]
theorem unitToDeg_degToUnit (θ : ℝ) : unitToDeg (degToUnit θ) = θ := by
  unfold unitToDeg degToUnit
  ring

@[simp]
theorem degToUnit_unitToDeg (u : ℝ) : degToUnit (unitToDeg u) = u := by
  unfold degToUnit unitToDeg
  ring

/-- `degToUnit` maps the half-open degree interval `(0, 360]` into `(0, 1]`. -/
theorem degToUnit_mem_Ioc {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 360) :
    degToUnit θ ∈ Set.Ioc 0 1 := by
  unfold degToUnit
  rcases hθ with ⟨h0, h360⟩
  exact ⟨by linarith, by linarith⟩

/-- `degToUnit` maps `[0, 360]` into `[0, 1]`. -/
theorem degToUnit_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc 0 360) :
    degToUnit θ ∈ Set.Icc 0 1 := by
  unfold degToUnit
  rcases hθ with ⟨h0, h360⟩
  exact ⟨by linarith, by linarith⟩

/-- Map circular azimuth degrees `θ ∈ (0, 360]` to radians `φ ∈ (0, 2π]` via `φ = 2π * θ / 360`. -/
noncomputable def degToRad (θ : ℝ) : ℝ :=
  2 * Real.pi * θ / 360

/-- Inverse map from radians `φ ∈ (0, 2π]` to azimuth degrees `θ ∈ (0, 360]`. -/
noncomputable def radToDeg (φ : ℝ) : ℝ :=
  360 * φ / (2 * Real.pi)

theorem radToDeg_degToRad (θ : ℝ) : radToDeg (degToRad θ) = θ := by
  unfold radToDeg degToRad
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

theorem degToRad_radToDeg (φ : ℝ) : degToRad (radToDeg φ) = φ := by
  unfold degToRad radToDeg
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- `degToRad` maps the half-open degree interval `(0, 360]` into `(0, 2π]`. -/
theorem degToRad_mem_Ioc {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 360) :
    degToRad θ ∈ Set.Ioc 0 (2 * Real.pi) := by
  unfold degToRad
  rcases hθ with ⟨h0, h360⟩
  have h2pi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  refine ⟨div_pos (mul_pos h2pi h0) (by norm_num), ?_⟩
  rw [div_le_iff₀ (by norm_num)]
  exact mul_le_mul_of_nonneg_left h360 h2pi.le

/-- The angular coordinate of `polarVisMap` on normalized degree `degToUnit θ` equals
`degToRad θ`. -/
theorem polarVisMap_fst_degToUnit_eq_degToRad (M θ y : ℝ) :
    (polarVisMap M (degToUnit θ, y)).1 = degToRad θ := by
  unfold degToUnit degToRad
  rw [polarVisMap_fst]
  dsimp only
  ring

/-! ### 2. Four-Variate Circular Functional Time Series & Sample-Mean Commutation -/

section FunctionalProjections

variable {H_f H_v : Type*} [NormedAddCommGroup H_f] [InnerProductSpace ℝ H_f]
  [NormedAddCommGroup H_v] [InnerProductSpace ℝ H_v]

/-- Componentwise periodic splinet projection `X̂_i = project(X_i)` of a daily four-variate wind
sample using a direction splinet `ψ_f` and a wind-speed splinet `ψ_v` (lines 370–383). -/
noncomputable def projectWindSample {ι_f ι_v : Type*} [Fintype ι_f] [Fintype ι_v]
    (ψ_f : ι_f → H_f) (ψ_v : ι_v → H_v) (X : WindDailySample H_f H_v) :
    WindDailySample H_f H_v where
  dir10 := splinetProject ψ_f X.dir10
  speed10 := splinetProject ψ_v X.speed10
  dir50 := splinetProject ψ_f X.dir50
  speed50 := splinetProject ψ_v X.speed50

/-- Componentwise periodic splinet projection of an `M`-day circular functional time series. -/
noncomputable def projectWindTimeSeries {M : ℕ} {ι_f ι_v : Type*} [Fintype ι_f] [Fintype ι_v]
    (ψ_f : ι_f → H_f) (ψ_v : ι_v → H_v) (X : WindTimeSeries M H_f H_v) :
    WindTimeSeries M H_f H_v :=
  fun i ↦ projectWindSample ψ_f ψ_v (X i)

/-- **Sample-mean commutation with `splinetProject` (Figure 10)**: projecting the
`M`-day average of functional observations coincides with the `M`-day average of their individual
periodic splinet projections. -/
theorem splinetProject_sampleMean {M : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι] (ψ : ι → H) (g : Fin M → H) :
    splinetProject ψ (sampleMean g) = sampleMean (fun i ↦ splinetProject ψ (g i)) := by
  rw [sampleMean_apply, sampleMean_apply, Finset.smul_sum, splinetProject_sum_smul,
    Finset.smul_sum]

/-- Sample-mean commutation for the splinet decomposition coefficients `splinetCoeffs`
(`onsp$coeff`). -/
theorem splinetCoeffs_sampleMean {M : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : Type*} (ψ : ι → H) (g : Fin M → H) (j : ι) :
    splinetCoeffs ψ (sampleMean g) j = sampleMean (fun i ↦ splinetCoeffs ψ (g i) j) := by
  simp only [sampleMean_apply, splinetCoeffs_def, inner_smul_left, RCLike.conj_to_real, sum_inner,
    smul_eq_mul]

/-- **Parseval energy bound for the sample mean**: for `M ≥ 1` and an orthonormal splinet `ψ`,
`‖splinetProject ψ (sampleMean g)‖ ^ 2 ≤ sampleMean (fun i ↦ ‖splinetProject ψ (g i)‖ ^ 2)`. -/
theorem norm_sq_splinetProject_sampleMean_le {M : ℕ} (hM : 1 ≤ M) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]
    {ψ : ι → H} (hψ : Orthonormal ℝ ψ) (g : Fin M → H) :
    ‖splinetProject ψ (sampleMean g)‖ ^ 2 ≤
      sampleMean (fun i ↦ ‖splinetProject ψ (g i)‖ ^ 2) := by
  rw [norm_sq_splinetProject hψ]
  simp only [splinetCoeffs_sampleMean]
  simp only [sampleMean_apply, smul_eq_mul]
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  have hcs : ∀ j : ι,
      ((M : ℝ)⁻¹ * ∑ i : Fin M, splinetCoeffs ψ (g i) j) ^ 2 ≤
        (M : ℝ)⁻¹ * ∑ i : Fin M, (splinetCoeffs ψ (g i) j) ^ 2 := by
    intro j
    have hsum_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
      (fun _ : Fin M ↦ (1 : ℝ)) (fun i : Fin M ↦ splinetCoeffs ψ (g i) j)
    simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hsum_cs
    have hmul : ((∑ i : Fin M, splinetCoeffs ψ (g i) j) ^ 2) * ((M : ℝ)⁻¹) ^ 2 ≤
        ((M : ℝ) * ∑ i : Fin M, (splinetCoeffs ψ (g i) j) ^ 2) * ((M : ℝ)⁻¹) ^ 2 :=
      mul_le_mul_of_nonneg_right hsum_cs (sq_nonneg _)
    calc
      ((M : ℝ)⁻¹ * ∑ i : Fin M, splinetCoeffs ψ (g i) j) ^ 2
          = (∑ i : Fin M, splinetCoeffs ψ (g i) j) ^ 2 * ((M : ℝ)⁻¹) ^ 2 := by ring
      _ ≤ ((M : ℝ) * ∑ i : Fin M, (splinetCoeffs ψ (g i) j) ^ 2) * ((M : ℝ)⁻¹) ^ 2 := hmul
      _ = (M : ℝ)⁻¹ * ∑ i : Fin M, (splinetCoeffs ψ (g i) j) ^ 2 := by
          field_simp [hMne]
  calc
    ∑ j : ι, ((M : ℝ)⁻¹ * ∑ i : Fin M, splinetCoeffs ψ (g i) j) ^ 2
        ≤ ∑ j : ι, (M : ℝ)⁻¹ * ∑ i : Fin M, (splinetCoeffs ψ (g i) j) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hcs j
    _ = (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ j : ι, (splinetCoeffs ψ (g i) j) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (M : ℝ)⁻¹ * ∑ i : Fin M, ‖splinetProject ψ (g i)‖ ^ 2 := by
          simp only [norm_sq_splinetProject hψ]

/-- The `M`-day wind sample mean commutes componentwise with periodic splinet projection
`projectWindSample`. -/
theorem windSampleMean_project_comm {M : ℕ} {ι_f ι_v : Type*} [Fintype ι_f] [Fintype ι_v]
    (ψ_f : ι_f → H_f) (ψ_v : ι_v → H_v) (X : WindTimeSeries M H_f H_v) :
    projectWindSample ψ_f ψ_v (windSampleMean X) =
      windSampleMean (projectWindTimeSeries ψ_f ψ_v X) := by
  ext <;> simp only [projectWindSample, projectWindTimeSeries,
    windSampleMean_dir10, windSampleMean_speed10, windSampleMean_dir50, windSampleMean_speed50,
    splinetProject_sampleMean]

end FunctionalProjections

/-! ### 3. Exact Section 6 Dyadic Splinet Parameters (`k = 3, N = 2` and `k = 4, N = 3`) -/

/-- **Wind-direction histogram splinet (Section 6, lines 371–374, Figure 8)**:
order `k = 3`, `N = 2` dyadic levels yields dimension `n = 3 * 2^2 = 12` (`9` regular + `3` extra
periodic splines). -/
theorem windHistogram_dim : 3 * 2 ^ 2 = 12 := by norm_num

/-- Relative total support (Remark 1) of the histogram periodic splinet
(`N = 2, k = 3, n = 12`): `9` (vs `6` for the regular splinet). -/
theorem windHistogram_relTotalSupport :
    regularSplinetRelTotalSupport (3 * 2 ^ 2) 3 = 6 ∧
      periodicSplinetRelTotalSupport (3 * 2 ^ 2) 3 = 9 := by
  have ⟨h1, h2⟩ := periodicSplinetRelTotalSupport_dyadic (by decide : 1 ≤ 3) 2
  exact ⟨by rw [h1]; norm_num, by rw [h2]; norm_num⟩

/-- Proposition 1 inner-product count for the histogram periodic splinet (`N = 2, k = 3, n = 12`):
`57` deduplicated inner products (`66` upper bound, `51` one-sided Gram–Schmidt) vs
`78 = 12 * 13 / 2` naive inner products. -/
theorem windHistogram_innerProds :
    dyadicPeriodicSplinetTotal 2 3 = 57 ∧
      dyadicPeriodicSplinetUpperBound 2 3 = 66 ∧
      oneSidedGSPeriodicTotal 12 3 = 51 ∧
      12 * 13 / 2 = 78 := by
  decide

/-- **Wind-speed scatter splinet (Section 6, line 394, Figure 9)**:
order `k = 4`, `N = 3` dyadic levels yields dimension `n = 4 * 2^3 = 32` (`28` regular + `4` extra
periodic splines). -/
theorem windSpeed_dim : 4 * 2 ^ 3 = 32 := by norm_num

/-- Relative total support (Remark 1) of the wind-speed periodic splinet
(`N = 3, k = 4, n = 32`): `16` (vs `12` for the regular splinet). -/
theorem windSpeed_relTotalSupport :
    regularSplinetRelTotalSupport (4 * 2 ^ 3) 4 = 12 ∧
      periodicSplinetRelTotalSupport (4 * 2 ^ 3) 4 = 16 := by
  have ⟨h1, h2⟩ := periodicSplinetRelTotalSupport_dyadic (by decide : 1 ≤ 4) 3
  exact ⟨by rw [h1]; norm_num, by rw [h2]; norm_num⟩

/-- Proposition 1 inner-product count for the wind-speed periodic splinet (`N = 3, k = 4, n = 32`):
`256` deduplicated inner products (`272` upper bound, `220` one-sided Gram–Schmidt) vs
`528 = 32 * 33 / 2` naive inner products (more than `2×` reduction). -/
theorem windSpeed_innerProds :
    dyadicPeriodicSplinetTotal 3 4 = 256 ∧
      dyadicPeriodicSplinetUpperBound 3 4 = 272 ∧
      oneSidedGSPeriodicTotal 32 4 = 220 ∧
      32 * 33 / 2 = 528 := by
  decide

/-- Concrete 64-day circular functional wind time-series witness in `L²((0, 1])` pairing the
`12`-dimensional cubic direction splinet (`k = 3, N = 2`) with the `32`-dimensional quartic
wind-speed splinet (`k = 4, N = 3`) over uniform knot partitions of `(0, 1]`. -/
theorem exists_windTimeSeries_sixtyFourDay_witness :
    let ξ_f : ℕ → ℝ := fun j ↦ (j : ℝ) / 12
    let ξ_v : ℕ → ℝ := fun j ↦ (j : ℝ) / 32
    ∃ (hξ_f : StrictMonoOn ξ_f (Set.Iic 12)) (hξ_v : StrictMonoOn ξ_v (Set.Iic 32)),
      ξ_f 0 = 0 ∧ ξ_f 12 = 1 ∧ ξ_v 0 = 0 ∧ ξ_v 32 = 1 ∧
      let ψ_f := BSpline.periodicDyadicSplinetLp (n := 11) (k := 3) (N := 2) hξ_f (by decide)
      let ψ_v := BSpline.periodicDyadicSplinetLp (n := 31) (k := 4) (N := 3) hξ_v (by decide)
      ∃ X : WindTimeSeries 64
          (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ_f 0) (ξ_f 12))))
          (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ_v 0) (ξ_v 32)))),
        Orthonormal ℝ ψ_f ∧
        Orthonormal ℝ ψ_v ∧
        (windSampleMean X).dir10 ≠ 0 ∧
        (windSampleMean X).speed10 ≠ 0 ∧
        projectWindSample ψ_f ψ_v (windSampleMean X) =
          windSampleMean (projectWindTimeSeries ψ_f ψ_v X) ∧
        projectWindSample ψ_f ψ_v (windSampleMean X) = windSampleMean X := by
  intro ξ_f ξ_v
  have hξ_f : StrictMonoOn ξ_f (Set.Iic 12) := fun _ _ _ _ h ↦
    div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (by norm_num)
  have hξ_v : StrictMonoOn ξ_v (Set.Iic 32) := fun _ _ _ _ h ↦
    div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (by norm_num)
  have hf0 : ξ_f 0 = 0 := by norm_num [ξ_f]
  have hf12 : ξ_f 12 = 1 := by norm_num [ξ_f]
  have hv0 : ξ_v 0 = 0 := by norm_num [ξ_v]
  have hv32 : ξ_v 32 = 1 := by norm_num [ξ_v]
  have hon_f := BSpline.orthonormal_periodicDyadicSplinetLp
    (n := 11) (k := 3) (N := 2) hξ_f (by decide) (by decide)
  have hon_v := BSpline.orthonormal_periodicDyadicSplinetLp
    (n := 31) (k := 4) (N := 3) hξ_v (by decide) (by decide)
  let ψ_f := BSpline.periodicDyadicSplinetLp (n := 11) (k := 3) (N := 2) hξ_f (by decide)
  let ψ_v := BSpline.periodicDyadicSplinetLp (n := 31) (k := 4) (N := 3) hξ_v (by decide)
  let f₀ := periodicBSplineLp (n := 11) hξ_f 3 0
  let v₀ := periodicBSplineLp (n := 31) hξ_v 4 0
  let X : WindTimeSeries 64 _ _ := fun _ ↦ ⟨f₀, v₀, f₀, v₀⟩
  have hf₀_ne : f₀ ≠ 0 :=
    (BSpline.linearIndependent_periodicBSplineLp (n := 11) (k := 3) (by decide) hξ_f).ne_zero 0
  have hv₀_ne : v₀ ≠ 0 :=
    (BSpline.linearIndependent_periodicBSplineLp (n := 31) (k := 4) (by decide) hξ_v).ne_zero 0
  have hmean : windSampleMean X = ⟨f₀, v₀, f₀, v₀⟩ := by
    have hsm : ∀ {H : Type} [AddCommMonoid H] [Module ℝ H] (z : H),
        sampleMean (fun _ : Fin 64 ↦ z) = z := fun z ↦ by
      rw [sampleMean_apply, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul]
      norm_num
    apply WindDailySample.ext
    · rw [windSampleMean_dir10]; exact hsm f₀
    · rw [windSampleMean_speed10]; exact hsm v₀
    · rw [windSampleMean_dir50]; exact hsm f₀
    · rw [windSampleMean_speed50]; exact hsm v₀
  have hf₀_mem : f₀ ∈ Submodule.span ℝ (Set.range ψ_f) := by
    rw [BSpline.span_periodicDyadicSplinetLp hξ_f (by decide) (by decide)]
    exact BSpline.periodicBSplineLp_mem_periodicSplineLpSubspace hξ_f 3 0
  have hv₀_mem : v₀ ∈ Submodule.span ℝ (Set.range ψ_v) := by
    rw [BSpline.span_periodicDyadicSplinetLp hξ_v (by decide) (by decide)]
    exact BSpline.periodicBSplineLp_mem_periodicSplineLpSubspace hξ_v 4 0
  have hproj_mean : projectWindSample ψ_f ψ_v (windSampleMean X) = windSampleMean X := by
    rw [hmean]
    apply WindDailySample.ext
    · exact splinetProject_of_mem_span hon_f hf₀_mem
    · exact splinetProject_of_mem_span hon_v hv₀_mem
    · exact splinetProject_of_mem_span hon_f hf₀_mem
    · exact splinetProject_of_mem_span hon_v hv₀_mem
  exact ⟨hξ_f, hξ_v, hf0, hf12, hv0, hv32, X, hon_f, hon_v,
    fun h ↦ hf₀_ne (by rw [hmean] at h; exact h),
    fun h ↦ hv₀_ne (by rw [hmean] at h; exact h),
    windSampleMean_project_comm ψ_f ψ_v X, hproj_mean⟩

end Papers.arxiv_2302_07552
