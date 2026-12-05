module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Litvinenko, Dmitry Logashenko,
   Raul Tempone, Ekaterina Vasilyeva, Gabriel Wittum, "Uncertainty quantification in coastal
   aquifers using the multilevel Monte Carlo method", arXiv:2302.07804 (v1),
   https://arxiv.org/abs/2302.07804v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2302_07804.HenryPDE
public import Papers.arxiv_2302_07804.MeshComplexity
public import Papers.arxiv_2302_07804.MLMCTheory

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Stochastic Henry Problem: Random Fields, Quantities of Interest, and MLMC Witness

Formalization of Section 4 and Section 3 of
Litvinenko, Logashenko, Tempone, Vasilyeva, and Wittum, *"Uncertainty quantification in coastal
aquifers using the multilevel Monte Carlo method"* (`arXiv:2302.07804v1`), in Lean with standard
axioms:

1. **Freshwater integral QoI**: `freshwaterThreshold`,
   `freshwaterIntegralQoI`, nonnegativity, upper bound `≤ 2`, and values `2` (`c = 0`) and `0`
   (`c = 1`).
2. **Two-layer stochastic porosity, permeability, and recharge (`\ref{eq:poro_2levels}`,
   `\ref{eq:poro_2levels_C}`)**: `henryLayerFactor`, `henryRandomPorosity`,
   `henryRandomRecharge`, `henryRandomPermeability`, `parameterCube`, uniform bounds, and
   `sampleParameterPoint`.
3. **Uniform cube probability space, moments, and strict Jensen gap**: `uniformIntervalMeasure`,
   `uniformCubeMeasure`, probability instances, coordinate moments, recharge mean/variance,
   spatial porosity expectation, and `henryRandomPermeability_integral_lt`.
4. **Threshold-hitting time QoIs and stochastic Henry MLMC complexity**: `earliestThresholdStep`,
   `earliestThresholdTime`, threshold antitonicity, `stochasticHenry_mlmc_complexity`,
   `stochasticHenry_spatial_mlmc_complexity`, `stochasticHenry_mlmc_witness`, and
   `henryLevelWork_spacetime_exponent_sharp`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_07804

open Finset MeasureTheory Set
open scoped ENNReal

/-! ### Freshwater Integral Quantity of Interest -/

section FreshwaterQoI

/-- Critical salt mass fraction threshold `0.012178` defining fresh water. -/
def freshwaterThreshold : ℝ := 0.012178

/-- Definitional unfolding of `freshwaterThreshold`. -/
theorem freshwaterThreshold_def : freshwaterThreshold = 0.012178 := rfl

/-- Freshwater integral QoI
$Q_{FW}(c) = \int_{\mathcal{D}} \mathbf{1}_{\{y : c(y) \le 0.012178\}}(x)\,\mathrm{d}x$
on `henryDomain2D`. -/
def freshwaterIntegralQoI (c : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ x in henryDomain2D, Set.indicator {y | c y ≤ freshwaterThreshold} (fun _ ↦ (1 : ℝ)) x

/-- Definitional unfolding of `freshwaterIntegralQoI`. -/
theorem freshwaterIntegralQoI_def (c : EuclideanSpace ℝ (Fin 2) → ℝ) : freshwaterIntegralQoI c =
    ∫ x in henryDomain2D, Set.indicator {y | c y ≤ freshwaterThreshold} (fun _ ↦ (1 : ℝ)) x := rfl

/-- Evaluation formula for `freshwaterIntegralQoI`. -/
@[simp, grind =]
theorem freshwaterIntegralQoI_apply (c : EuclideanSpace ℝ (Fin 2) → ℝ) : freshwaterIntegralQoI c =
    ∫ x in henryDomain2D, Set.indicator {y | c y ≤ freshwaterThreshold} (fun _ ↦ (1 : ℝ)) x := rfl

/-- Nonnegativity of `freshwaterIntegralQoI c`. -/
theorem freshwaterIntegralQoI_nonneg (c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ freshwaterIntegralQoI c := by
  rw [freshwaterIntegralQoI_def]
  exact integral_nonneg fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

/-- Upper bound `freshwaterIntegralQoI c ≤ 2` by the Lebesgue area `2` of `henryDomain2D`. -/
theorem freshwaterIntegralQoI_le_two (c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    freshwaterIntegralQoI c ≤ 2 := by
  rw [freshwaterIntegralQoI_def]
  let f := Set.indicator {y | c y ≤ freshwaterThreshold} (fun _ ↦ (1 : ℝ))
  change ∫ x in henryDomain2D, f x ≤ 2
  by_cases hf : IntegrableOn f henryDomain2D
  · have hfin : Fact (volume henryDomain2D < ⊤) := ⟨isCompact_henryDomain2D.measure_lt_top⟩
    have hmono := integral_mono hf (integrable_const (1 : ℝ))
      fun x ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x
    have hconst : ∫ _ in henryDomain2D, (1 : ℝ) = 2 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, volume_real_henryDomain2D]
    linarith
  · rw [integral_undef hf]; norm_num

/-- On pure fresh water (`c = 0` on `henryDomain2D`), `freshwaterIntegralQoI c = 2`. -/
theorem freshwaterIntegralQoI_zero_eq_two {c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc : ∀ x ∈ henryDomain2D, c x = 0) : freshwaterIntegralQoI c = 2 := by
  rw [freshwaterIntegralQoI_def, setIntegral_congr_fun measurableSet_henryDomain2D
    (fun x hx ↦ Set.indicator_of_mem (by
      change c x ≤ freshwaterThreshold; rw [hc x hx, freshwaterThreshold_def]; norm_num) _),
    setIntegral_const, smul_eq_mul, mul_one, volume_real_henryDomain2D]

/-- On pure brine (`c = 1` on `henryDomain2D`), `freshwaterIntegralQoI c = 0`. -/
theorem freshwaterIntegralQoI_one_eq_zero {c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc : ∀ x ∈ henryDomain2D, c x = 1) : freshwaterIntegralQoI c = 0 := by
  rw [freshwaterIntegralQoI_def, setIntegral_congr_fun measurableSet_henryDomain2D
    (fun x hx ↦ Set.indicator_of_notMem (by
      change ¬ (c x ≤ freshwaterThreshold); rw [hc x hx, freshwaterThreshold_def]; norm_num) _),
    integral_zero]

end FreshwaterQoI

/-! ### Two-Layer Stochastic Porosity Field, Permeability, and Recharge -/

section StochasticFields

/-- Piecewise-constant vertical layer multiplier $C_0(\xi_1)$:
$1 + 0.2 \xi_1$ for $y < -0.75$ and $1 - 0.2 \xi_1$ for $y \ge -0.75$. -/
def henryLayerFactor (y ξ₁ : ℝ) : ℝ := if y < -0.75 then 1 + 0.2 * ξ₁ else 1 - 0.2 * ξ₁

/-- Definitional unfolding of `henryLayerFactor`. -/
theorem henryLayerFactor_def (y ξ₁ : ℝ) :
    henryLayerFactor y ξ₁ = if y < -0.75 then 1 + 0.2 * ξ₁ else 1 - 0.2 * ξ₁ := rfl

/-- Evaluation formula for `henryLayerFactor`. -/
@[simp, grind =]
theorem henryLayerFactor_apply (y ξ₁ : ℝ) :
    henryLayerFactor y ξ₁ = if y < -0.75 then 1 + 0.2 * ξ₁ else 1 - 0.2 * ξ₁ := rfl

/-- Two-layer stochastic porosity field $\phi(\mathbf{x}, \boldsymbol{\xi})$ parameterized by
$\boldsymbol{\xi} \in [-1, 1]^3$. -/
def henryRandomPorosity (x : EuclideanSpace ℝ (Fin 2)) (ξ : Fin 3 → ℝ) : ℝ :=
  0.35 * (1 + 0.15 * (ξ 1 * Real.cos (Real.pi * x 0 / 2) +
    ξ 1 * Real.sin (2 * Real.pi * x 1) + ξ 0 * Real.cos (2 * Real.pi * x 0))) *
    henryLayerFactor (x 1) (ξ 0)

/-- Definitional unfolding of `henryRandomPorosity`. -/
theorem henryRandomPorosity_def (x : EuclideanSpace ℝ (Fin 2)) (ξ : Fin 3 → ℝ) :
    henryRandomPorosity x ξ = 0.35 * (1 + 0.15 * (ξ 1 * Real.cos (Real.pi * x 0 / 2) +
      ξ 1 * Real.sin (2 * Real.pi * x 1) + ξ 0 * Real.cos (2 * Real.pi * x 0))) *
      henryLayerFactor (x 1) (ξ 0) := rfl

/-- Evaluation formula for `henryRandomPorosity`. -/
@[simp, grind =]
theorem henryRandomPorosity_apply (x : EuclideanSpace ℝ (Fin 2)) (ξ : Fin 3 → ℝ) :
    henryRandomPorosity x ξ = 0.35 * (1 + 0.15 * (ξ 1 * Real.cos (Real.pi * x 0 / 2) +
      ξ 1 * Real.sin (2 * Real.pi * x 1) + ξ 0 * Real.cos (2 * Real.pi * x 0))) *
      henryLayerFactor (x 1) (ξ 0) := rfl

/-- Uncertain freshwater recharge flux $\hat{q}_{\mathrm{in}}(\xi_3) =
-6.6 \cdot 10^{-2} (1 + 0.5 \xi_3)$. -/
def henryRandomRecharge (ξ : Fin 3 → ℝ) : ℝ := -6.6e-2 * (1 + 0.5 * ξ 2)

/-- Definitional unfolding of `henryRandomRecharge`. -/
theorem henryRandomRecharge_def (ξ : Fin 3 → ℝ) :
    henryRandomRecharge ξ = -6.6e-2 * (1 + 0.5 * ξ 2) := rfl

/-- Evaluation formula for `henryRandomRecharge`. -/
@[simp, grind =]
theorem henryRandomRecharge_apply (ξ : Fin 3 → ℝ) :
    henryRandomRecharge ξ = -6.6e-2 * (1 + 0.5 * ξ 2) := rfl

/-- Stochastic Kozeny--Carman scalar permeability field $K(\phi(\mathbf{x}, \boldsymbol{\xi}))$.
-/
def henryRandomPermeability (p : HenryParams) (x : EuclideanSpace ℝ (Fin 2)) (ξ : Fin 3 → ℝ) : ℝ :=
  henryKozenyCarman p (henryRandomPorosity x ξ)

/-- Definitional unfolding of `henryRandomPermeability`. -/
theorem henryRandomPermeability_def (p : HenryParams) (x : EuclideanSpace ℝ (Fin 2))
    (ξ : Fin 3 → ℝ) :
    henryRandomPermeability p x ξ = henryKozenyCarman p (henryRandomPorosity x ξ) := rfl

/-- Evaluation formula for `henryRandomPermeability`. -/
@[simp, grind =]
theorem henryRandomPermeability_apply (p : HenryParams) (x : EuclideanSpace ℝ (Fin 2))
    (ξ : Fin 3 → ℝ) :
    henryRandomPermeability p x ξ = henryKozenyCarman p (henryRandomPorosity x ξ) := rfl

/-- Three-dimensional stochastic parameter cube $[-1, 1]^3$. -/
def parameterCube : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ ↦ Set.Icc (-1 : ℝ) 1)

/-- Definitional unfolding of `parameterCube`. -/
theorem parameterCube_def : parameterCube = Set.univ.pi (fun _ ↦ Set.Icc (-1 : ℝ) 1) := rfl

/-- Coordinatewise characterization of membership in `parameterCube`. -/
@[simp, grind =]
theorem mem_parameterCube_iff {ξ : Fin 3 → ℝ} :
    ξ ∈ parameterCube ↔ ∀ i : Fin 3, -1 ≤ ξ i ∧ ξ i ≤ 1 := by
  rw [parameterCube_def, Set.mem_univ_pi]; rfl

/-- Uniform two-sided bounds `0.8 ≤ henryLayerFactor y ξ₁ ≤ 1.2` for `ξ₁ ∈ [-1, 1]`. -/
theorem henryLayerFactor_bounds {y ξ₁ : ℝ} (hξ : ξ₁ ∈ Set.Icc (-1 : ℝ) 1) :
    0.8 ≤ henryLayerFactor y ξ₁ ∧ henryLayerFactor y ξ₁ ≤ 1.2 := by
  obtain ⟨hlo, hhi⟩ := hξ; rw [henryLayerFactor_def]; split_ifs <;> constructor <;> linarith
private lemma abs_mul_trig_le_one {a b : ℝ} (ha : -1 ≤ a ∧ a ≤ 1) (hb : |b| ≤ 1) :
    |a * b| ≤ 1 := by
  rw [abs_mul]; have ha_abs : |a| ≤ 1 := abs_le.mpr ha; nlinarith [abs_nonneg a, abs_nonneg b]

/-- Uniform two-sided bounds `0.154 ≤ henryRandomPorosity x ξ ≤ 0.609` on `parameterCube`. -/
theorem henryRandomPorosity_bounds (x : EuclideanSpace ℝ (Fin 2)) {ξ : Fin 3 → ℝ}
    (hξ : ξ ∈ parameterCube) :
    0.154 ≤ henryRandomPorosity x ξ ∧ henryRandomPorosity x ξ ≤ 0.609 := by
  rw [mem_parameterCube_iff] at hξ; have h0 := hξ 0; have h1 := hξ 1
  obtain ⟨ht1_lo, ht1_hi⟩ :=
    abs_le.mp (abs_mul_trig_le_one h1 (Real.abs_cos_le_one (Real.pi * x 0 / 2)))
  obtain ⟨ht2_lo, ht2_hi⟩ :=
    abs_le.mp (abs_mul_trig_le_one h1 (Real.abs_sin_le_one (2 * Real.pi * x 1)))
  obtain ⟨ht3_lo, ht3_hi⟩ :=
    abs_le.mp (abs_mul_trig_le_one h0 (Real.abs_cos_le_one (2 * Real.pi * x 0)))
  set base : ℝ := 0.35 * (1 + 0.15 * (ξ 1 * Real.cos (Real.pi * x 0 / 2) +
    ξ 1 * Real.sin (2 * Real.pi * x 1) + ξ 0 * Real.cos (2 * Real.pi * x 0)))
  have hbase_lo : 0.1925 ≤ base := by dsimp [base]; linarith
  have hbase_hi : base ≤ 0.5075 := by dsimp [base]; linarith
  obtain ⟨hl_lo, hl_hi⟩ := henryLayerFactor_bounds (y := x 1) h0; rw [henryRandomPorosity_def]
  change 0.154 ≤ base * henryLayerFactor (x 1) (ξ 0) ∧ base * henryLayerFactor (x 1) (ξ 0) ≤ 0.609
  exact ⟨by nlinarith, by nlinarith⟩

/-- Strict open unit-interval inclusion `henryRandomPorosity x ξ ∈ (0, 1)` on `parameterCube`. -/
theorem henryRandomPorosity_mem_Ioo (x : EuclideanSpace ℝ (Fin 2)) {ξ : Fin 3 → ℝ}
    (hξ : ξ ∈ parameterCube) : henryRandomPorosity x ξ ∈ Set.Ioo 0 1 := by
  obtain ⟨hlo, hhi⟩ := henryRandomPorosity_bounds x hξ; exact ⟨by linarith, by linarith⟩

/-- Uniform positivity and Kozeny--Carman two-sided bounds for `henryRandomPermeability p x ξ`
on `parameterCube` for physical parameters `p`. -/
theorem henryRandomPermeability_bounds {p : HenryParams} (hp : IsPhysicalHenryParams p)
    (x : EuclideanSpace ℝ (Fin 2)) {ξ : Fin 3 → ℝ} (hξ : ξ ∈ parameterCube) :
    0 < henryKozenyCarman p 0.154 ∧ henryKozenyCarman p 0.154 ≤ henryRandomPermeability p x ξ ∧
      henryRandomPermeability p x ξ ≤ henryKozenyCarman p 0.609 := by
  have hpos := henryKozenyCarman_pos hp (by norm_num : (0 : ℝ) < 0.154) (by norm_num)
  have hmono := (henryKozenyCarman_strictMonoOn hp).monotoneOn
  obtain ⟨hlo, hhi⟩ := henryRandomPorosity_bounds x hξ
  have hmem := henryRandomPorosity_mem_Ioo x hξ
  rw [henryRandomPermeability_def]; exact ⟨hpos, hmono ⟨by norm_num, by norm_num⟩ hmem hlo,
    hmono hmem ⟨by norm_num, by norm_num⟩ hhi⟩

/-- Uniform two-sided bounds `-0.099 ≤ henryRandomRecharge ξ ≤ -0.033` on `parameterCube`. -/
theorem henryRandomRecharge_bounds {ξ : Fin 3 → ℝ} (hξ : ξ ∈ parameterCube) :
    -0.099 ≤ henryRandomRecharge ξ ∧ henryRandomRecharge ξ ≤ -0.033 := by
  rw [mem_parameterCube_iff] at hξ; have h2 := hξ 2; rw [henryRandomRecharge_def]
  constructor <;> linarith

/-- Benchmark realization $\boldsymbol{\xi}^* = (-0.5898, -0.7257, -0.9616)$ in $[-1, 1]^3$. -/
def sampleParameterPoint : Fin 3 → ℝ := ![-0.5898, -0.7257, -0.9616]

/-- Definitional unfolding of `sampleParameterPoint`. -/
theorem sampleParameterPoint_def : sampleParameterPoint = ![-0.5898, -0.7257, -0.9616] := rfl

/-- Coordinate evaluation of `sampleParameterPoint`. -/
@[simp, grind =]
theorem sampleParameterPoint_apply (i : Fin 3) :
    sampleParameterPoint i = (![-0.5898, -0.7257, -0.9616] : Fin 3 → ℝ) i := rfl

/-- Membership of the benchmark point `sampleParameterPoint` in `parameterCube`. -/
theorem sampleParameterPoint_mem_cube : sampleParameterPoint ∈ parameterCube := by
  rw [mem_parameterCube_iff]; intro i; fin_cases i <;> norm_num

end StochasticFields

/-! ### Uniform Cube Probability Space, Exact Moments, and Jensen Gap -/

section UniformProbabilityAndMoments

open ProbabilityTheory

/-- Uniform probability measure $\frac{1}{2} \lambda|_{[-1, 1]}$ on $[-1, 1]$. -/
def uniformIntervalMeasure : MeasureTheory.Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)

/-- Definitional unfolding of `uniformIntervalMeasure`. -/
theorem uniformIntervalMeasure_def : uniformIntervalMeasure =
    (1 / 2 : ℝ≥0∞) • MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1) := rfl

/-- Evaluation formula for `uniformIntervalMeasure` on measurable sets. -/
@[simp, grind =]
theorem uniformIntervalMeasure_apply (s : Set ℝ) :
    uniformIntervalMeasure s = (1 / 2 : ℝ≥0∞) * volume (s ∩ Set.Icc (-1 : ℝ) 1) := by
  rw [uniformIntervalMeasure_def, smul_apply, Measure.restrict_apply' measurableSet_Icc,
    smul_eq_mul]

/-- Product uniform probability measure on $[-1, 1]^3$. -/
def uniformCubeMeasure : MeasureTheory.Measure (Fin 3 → ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin 3 ↦ uniformIntervalMeasure)

/-- Definitional unfolding of `uniformCubeMeasure`. -/
theorem uniformCubeMeasure_def :
    uniformCubeMeasure = MeasureTheory.Measure.pi (fun _ : Fin 3 ↦ uniformIntervalMeasure) := rfl

/-- `uniformIntervalMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_uniformIntervalMeasure :
    MeasureTheory.IsProbabilityMeasure uniformIntervalMeasure := by
  refine ⟨?_⟩; rw [uniformIntervalMeasure_apply, Set.univ_inter, Real.volume_Icc,
    show (1 : ℝ) - -1 = 2 by norm_num, ENNReal.ofReal_ofNat, one_div,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- `uniformCubeMeasure` is a probability measure on `Fin 3 → ℝ`. -/
theorem isProbabilityMeasure_uniformCubeMeasure :
    MeasureTheory.IsProbabilityMeasure uniformCubeMeasure := by
  have hprob := isProbabilityMeasure_uniformIntervalMeasure
  exact ⟨by rw [uniformCubeMeasure_def, Measure.pi_univ]; simp⟩
private lemma integral_pow_uniformIntervalMeasure (n : ℕ) : ∫ t, t ^ n ∂uniformIntervalMeasure =
      (1 / 2 : ℝ) * (((1 : ℝ) ^ (n + 1) - (-1 : ℝ) ^ (n + 1)) / ((n : ℝ) + 1)) := by
  rw [uniformIntervalMeasure_def, integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
  norm_num [smul_eq_mul]
private lemma integrable_pow_uniformIntervalMeasure (n : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ n) uniformIntervalMeasure := by
  rw [uniformIntervalMeasure_def]
  exact (continuous_pow n).integrableOn_Icc.smul_measure (by norm_num)

/-- First moment of the uniform distribution on `[-1, 1]`: $\int_{-1}^1 t\,\frac{\mathrm{d}t}{2}
= 0$. -/
theorem integral_id_uniformIntervalMeasure : ∫ t, t ∂uniformIntervalMeasure = 0 := by
  simpa using integral_pow_uniformIntervalMeasure 1

/-- Second moment of the uniform distribution on `[-1, 1]`:
$\int_{-1}^1 t^2\,\frac{\mathrm{d}t}{2} = \frac{1}{3}$. -/
theorem integral_sq_uniformIntervalMeasure : ∫ t, t ^ 2 ∂uniformIntervalMeasure = 1 / 3 := by
  rw [integral_pow_uniformIntervalMeasure 2]; norm_num
private lemma integral_coord_pow_uniformCubeMeasure (i : Fin 3) (n : ℕ) :
    ∫ ξ, (ξ i) ^ n ∂uniformCubeMeasure = ∫ t, t ^ n ∂uniformIntervalMeasure := by
  have hprob := isProbabilityMeasure_uniformIntervalMeasure
  have hmp : MeasurePreserving (Function.eval i : (Fin 3 → ℝ) → ℝ)
      uniformCubeMeasure uniformIntervalMeasure :=
    measurePreserving_eval (fun _ : Fin 3 ↦ uniformIntervalMeasure) i
  have hmap := hmp.map_eq; have hi : ∫ ξ : Fin 3 → ℝ, (ξ i) ^ n ∂uniformCubeMeasure =
      ∫ t, t ^ n ∂(Measure.map (Function.eval i : (Fin 3 → ℝ) → ℝ) uniformCubeMeasure) :=
    (integral_map (measurable_pi_apply i :
      Measurable (Function.eval i : (Fin 3 → ℝ) → ℝ)).aemeasurable
      ((congrArg (fun m ↦ AEStronglyMeasurable (fun t : ℝ ↦ t ^ n) m) hmap.symm).mp
        (continuous_pow n).aestronglyMeasurable)).symm
  rwa [hmap] at hi
private lemma integrable_coord_pow_uniformCubeMeasure (i : Fin 3) (n : ℕ) :
    Integrable (fun ξ : Fin 3 → ℝ ↦ (ξ i) ^ n) uniformCubeMeasure := by
  have hprob := isProbabilityMeasure_uniformIntervalMeasure
  exact (measurePreserving_eval (fun _ : Fin 3 ↦ uniformIntervalMeasure)
    i).integrable_comp_of_integrable (integrable_pow_uniformIntervalMeasure n)
private lemma integrable_coord_uniformCubeMeasure (i : Fin 3) :
    Integrable (fun ξ : Fin 3 → ℝ ↦ ξ i) uniformCubeMeasure := by
  simpa using integrable_coord_pow_uniformCubeMeasure i 1

/-- First coordinate moment under `uniformCubeMeasure`: $\mathbb{E}[\xi_i] = 0$. -/
theorem integral_coord_uniformCubeMeasure (i : Fin 3) : ∫ ξ, ξ i ∂uniformCubeMeasure = 0 := by
  rw [show (fun ξ : Fin 3 → ℝ ↦ ξ i) = fun ξ ↦ (ξ i) ^ 1 by ext ξ; simp,
    integral_coord_pow_uniformCubeMeasure i 1, integral_pow_uniformIntervalMeasure 1]; norm_num

/-- Second coordinate moment under `uniformCubeMeasure`: $\mathbb{E}[\xi_i^2] = \frac{1}{3}$. -/
theorem integral_coord_sq_uniformCubeMeasure (i : Fin 3) :
    ∫ ξ, (ξ i) ^ 2 ∂uniformCubeMeasure = 1 / 3 := by
  rw [integral_coord_pow_uniformCubeMeasure i 2, integral_sq_uniformIntervalMeasure]
private lemma iIndepFun_coord_uniformCubeMeasure :
    iIndepFun (fun (i : Fin 3) (ξ : Fin 3 → ℝ) ↦ ξ i) uniformCubeMeasure := by
  have hprob := isProbabilityMeasure_uniformIntervalMeasure
  exact iIndepFun_pi (X := fun (_ : Fin 3) (t : ℝ) ↦ t) (fun _ ↦ measurable_id.aemeasurable)
private lemma integrable_coord_mul_ne_uniformCubeMeasure {i j : Fin 3} (hij : i ≠ j) :
    Integrable (fun ξ : Fin 3 → ℝ ↦ ξ i * ξ j) uniformCubeMeasure :=
  IndepFun.integrable_mul (iIndepFun_coord_uniformCubeMeasure.indepFun hij)
    (integrable_coord_uniformCubeMeasure i) (integrable_coord_uniformCubeMeasure j)

/-- Orthogonality of distinct coordinates under `uniformCubeMeasure`:
$\mathbb{E}[\xi_i \xi_j] = 0$ for $i \neq j$. -/
theorem integral_coord_mul_ne_uniformCubeMeasure {i j : Fin 3} (hij : i ≠ j) :
    ∫ ξ, ξ i * ξ j ∂uniformCubeMeasure = 0 := by
  change ∫ ξ, ((fun ξ : Fin 3 → ℝ ↦ ξ i) * (fun ξ : Fin 3 → ℝ ↦ ξ j)) ξ ∂uniformCubeMeasure = 0
  rw [IndepFun.integral_mul_eq_mul_integral (iIndepFun_coord_uniformCubeMeasure.indepFun hij)
    (integrable_coord_uniformCubeMeasure i).aestronglyMeasurable
    (integrable_coord_uniformCubeMeasure j).aestronglyMeasurable,
    integral_coord_uniformCubeMeasure i, integral_coord_uniformCubeMeasure j, mul_zero]
private lemma variance_coord2_uniformCubeMeasure :
    variance (fun ξ : Fin 3 → ℝ ↦ ξ 2) uniformCubeMeasure = 1 / 3 := by
  have hprob := isProbabilityMeasure_uniformCubeMeasure
  rw [variance_eq_integral (measurable_pi_apply 2).aemeasurable,
    integral_coord_uniformCubeMeasure 2]
  simp only [sub_zero, integral_coord_sq_uniformCubeMeasure 2]

/-- Expectation of the stochastic recharge flux under `uniformCubeMeasure`:
$\mathbb{E}[\hat{q}_{\mathrm{in}}] = -6.6 \cdot 10^{-2}$. -/
theorem integral_henryRandomRecharge_eq :
    ∫ ξ, henryRandomRecharge ξ ∂uniformCubeMeasure = -6.6e-2 := by
  have hprob := isProbabilityMeasure_uniformCubeMeasure
  have heq : (fun ξ : Fin 3 → ℝ ↦ henryRandomRecharge ξ) =
      fun ξ ↦ (-6.6e-2 : ℝ) + (-3.3e-2 : ℝ) * ξ 2 := by ext ξ; rw [henryRandomRecharge_def]; ring
  rw [heq, integral_add (integrable_const _) ((integrable_coord_uniformCubeMeasure 2).const_mul _),
    integral_const, integral_const_mul, integral_coord_uniformCubeMeasure 2]; simp

/-- Variance of the stochastic recharge flux under `uniformCubeMeasure`:
$\mathrm{Var}(\hat{q}_{\mathrm{in}}) = \frac{(3.3 \cdot 10^{-2})^2}{3}$. -/
theorem variance_henryRandomRecharge_eq :
    ProbabilityTheory.variance henryRandomRecharge uniformCubeMeasure = (3.3e-2) ^ 2 / 3 := by
  have hprob := isProbabilityMeasure_uniformCubeMeasure
  have heq : henryRandomRecharge = fun ξ : Fin 3 → ℝ ↦ (-3.3e-2 : ℝ) * ξ 2 + (-6.6e-2 : ℝ) := by
    ext ξ; rw [henryRandomRecharge_def]; ring
  have hmeas : AEStronglyMeasurable (fun ξ : Fin 3 → ℝ ↦ (-3.3e-2 : ℝ) * ξ 2) uniformCubeMeasure :=
    (measurable_const.mul (measurable_pi_apply (2 : Fin 3))).aestronglyMeasurable
  rw [heq, variance_add_const hmeas (-6.6e-2), variance_const_mul (-3.3e-2)
    (fun ξ : Fin 3 → ℝ ↦ ξ 2) uniformCubeMeasure, variance_coord2_uniformCubeMeasure]; norm_num

private noncomputable def porosityC1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  0.35 * 0.15 * Real.cos (2 * Real.pi * x 0)

private noncomputable def porosityC2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  0.35 * 0.15 * (Real.cos (Real.pi * x 0 / 2) + Real.sin (2 * Real.pi * x 1))

private noncomputable def porositySigma (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 1 < -0.75 then 0.2 else -0.2

private noncomputable def porosityPoly (x : EuclideanSpace ℝ (Fin 2)) (ξ : Fin 3 → ℝ) : ℝ :=
  0.35 + (0.35 * porositySigma x + porosityC1 x) * ξ 0 + porosityC2 x * ξ 1 +
    (porosityC1 x * porositySigma x) * (ξ 0) ^ 2 + (porosityC2 x * porositySigma x) * (ξ 0 * ξ 1)
private lemma henryRandomPorosity_eq_poly (x : EuclideanSpace ℝ (Fin 2)) :
    (fun ξ ↦ henryRandomPorosity x ξ) = porosityPoly x := by
  ext ξ; rw [henryRandomPorosity_def, henryLayerFactor_def]
  unfold porosityPoly porosityC1 porosityC2 porositySigma
  by_cases hx : x 1 < -0.75 <;> simp only [hx, ↓reduceIte] <;> ring
private lemma continuous_henryRandomPorosity (x : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun ξ : Fin 3 → ℝ ↦ henryRandomPorosity x ξ) := by
  rw [henryRandomPorosity_eq_poly x]; unfold porosityPoly; fun_prop
private lemma ae_mem_parameterCube : ∀ᵐ ξ ∂uniformCubeMeasure, ξ ∈ parameterCube := by
  have hprob := isProbabilityMeasure_uniformIntervalMeasure
  have hcoord : ∀ i : Fin 3, ∀ᵐ ξ ∂uniformCubeMeasure, ξ i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i; rw [ae_iff]
    have hpre : {ξ : Fin 3 → ℝ | ¬ (ξ i ∈ Set.Icc (-1 : ℝ) 1)} =
        (Function.eval i) ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ := rfl
    have hmp : MeasurePreserving (Function.eval i : (Fin 3 → ℝ) → ℝ)
        uniformCubeMeasure uniformIntervalMeasure :=
      measurePreserving_eval (fun _ : Fin 3 ↦ uniformIntervalMeasure) i
    rw [hpre, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Icc.compl, hmp.map_eq,
      uniformIntervalMeasure_apply, Set.compl_inter_self, measure_empty, mul_zero]
  rw [parameterCube_def]; simp only [Set.mem_univ_pi, ae_all_iff]; exact hcoord
private lemma integrable_henryRandomPorosity (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun ξ ↦ henryRandomPorosity x ξ) uniformCubeMeasure := by
  have hprob := isProbabilityMeasure_uniformCubeMeasure
  refine Integrable.of_bound (continuous_henryRandomPorosity x).aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_parameterCube] with ξ hξ
  obtain ⟨hlo, hhi⟩ := henryRandomPorosity_bounds x hξ; rw [Real.norm_of_nonneg (by linarith)]
  linarith

/-- Exact spatial expectation of the two-layer stochastic porosity field under `uniformCubeMeasure`:
$\mathbb{E}[\phi(\mathbf{x}, \cdot)] = 0.35 (1 \pm 0.01 \cos(2\pi x_0))$ with $+$ for
$x_1 < -0.75$ and $-$ for $x_1 \ge -0.75$. -/
theorem integral_henryRandomPorosity_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ ξ, henryRandomPorosity x ξ ∂uniformCubeMeasure =
      0.35 * (1 + (if x 1 < -0.75 then 0.01 else -0.01) * Real.cos (2 * Real.pi * x 0)) := by
  have hprob := isProbabilityMeasure_uniformCubeMeasure
  have h0 := integrable_coord_uniformCubeMeasure 0; have h1 := integrable_coord_uniformCubeMeasure 1
  have h02 := integrable_coord_pow_uniformCubeMeasure 0 2
  have h01 := integrable_coord_mul_ne_uniformCubeMeasure (by decide : (0 : Fin 3) ≠ 1)
  have ha : Integrable (fun ξ : Fin 3 → ℝ ↦
      0.35 + (0.35 * porositySigma x + porosityC1 x) * ξ 0) uniformCubeMeasure :=
    (integrable_const _).add (h0.const_mul _)
  have hb : Integrable (fun ξ : Fin 3 → ℝ ↦ 0.35 +
      (0.35 * porositySigma x + porosityC1 x) * ξ 0 + porosityC2 x * ξ 1) uniformCubeMeasure :=
    ha.add (h1.const_mul _)
  have hc : Integrable (fun ξ : Fin 3 → ℝ ↦ 0.35 + (0.35 * porositySigma x + porosityC1 x) * ξ 0 +
      porosityC2 x * ξ 1 + (porosityC1 x * porositySigma x) * (ξ 0) ^ 2) uniformCubeMeasure :=
    hb.add (h02.const_mul _)
  rw [henryRandomPorosity_eq_poly x]; unfold porosityPoly
  rw [integral_add hc (h01.const_mul _), integral_add hb (h02.const_mul _),
    integral_add ha (h1.const_mul _), integral_add (integrable_const _) (h0.const_mul _),
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_coord_uniformCubeMeasure 0, integral_coord_uniformCubeMeasure 1,
    integral_coord_sq_uniformCubeMeasure 0,
    integral_coord_mul_ne_uniformCubeMeasure (by decide : (0 : Fin 3) ≠ 1)]
  simp only [probReal_univ, smul_eq_mul, mul_zero, add_zero]; unfold porosityC1 porositySigma
  by_cases hx : x 1 < -0.75 <;> simp only [hx, ↓reduceIte] <;> ring
private lemma henryRandomPorosity_not_ae_const (x : EuclideanSpace ℝ (Fin 2)) :
    ¬ ∃ c : ℝ, (fun ξ ↦ henryRandomPorosity x ξ) =ᵐ[uniformCubeMeasure] fun _ ↦ c := by
  rintro ⟨c, hc⟩; have hprob := isProbabilityMeasure_uniformCubeMeasure
  have h0 := integrable_coord_uniformCubeMeasure 0; have h1 := integrable_coord_uniformCubeMeasure 1
  have h02 := integrable_coord_pow_uniformCubeMeasure 0 2
  have h01 := integrable_coord_mul_ne_uniformCubeMeasure (by decide : (0 : Fin 3) ≠ 1)
  have h03 := integrable_coord_pow_uniformCubeMeasure 0 3
  have hind02_1 : IndepFun (fun ξ : Fin 3 → ℝ ↦ (ξ 0) ^ 2) (fun ξ : Fin 3 → ℝ ↦ ξ 1)
      uniformCubeMeasure :=
    (iIndepFun_coord_uniformCubeMeasure.indepFun
      (by decide : (0 : Fin 3) ≠ 1)).comp (measurable_id.pow_const 2) measurable_id
  have h021 : Integrable (fun ξ : Fin 3 → ℝ ↦ (ξ 0) ^ 2 * ξ 1) uniformCubeMeasure :=
    IndepFun.integrable_mul hind02_1 h02 h1
  have hzero : ∫ ξ, henryRandomPorosity x ξ * ξ 0 ∂uniformCubeMeasure = 0 := by
    rw [integral_congr_ae (hc.mono fun ξ (hξ : henryRandomPorosity x ξ = c) ↦
      show henryRandomPorosity x ξ * ξ 0 = c * ξ 0 from hξ ▸ rfl), integral_const_mul,
      integral_coord_uniformCubeMeasure 0, mul_zero]
  have h03_int : ∫ ξ, (ξ 0) ^ 3 ∂uniformCubeMeasure = 0 := by
    rw [integral_coord_pow_uniformCubeMeasure 0 3, integral_pow_uniformIntervalMeasure 3]; norm_num
  have h021_int : ∫ ξ, (ξ 0) ^ 2 * ξ 1 ∂uniformCubeMeasure = 0 := by
    change ∫ ξ, ((fun ξ : Fin 3 → ℝ ↦ (ξ 0) ^ 2) * (fun ξ : Fin 3 → ℝ ↦ ξ 1)) ξ
      ∂uniformCubeMeasure = 0
    rw [IndepFun.integral_mul_eq_mul_integral hind02_1 h02.aestronglyMeasurable
      h1.aestronglyMeasurable, integral_coord_sq_uniformCubeMeasure 0,
      integral_coord_uniformCubeMeasure 1, mul_zero]
  have ha : Integrable (fun ξ : Fin 3 → ℝ ↦
      0.35 * ξ 0 + (0.35 * porositySigma x + porosityC1 x) * (ξ 0) ^ 2) uniformCubeMeasure :=
    (h0.const_mul _).add (h02.const_mul _)
  have hb : Integrable (fun ξ : Fin 3 → ℝ ↦ 0.35 * ξ 0 +
      (0.35 * porositySigma x + porosityC1 x) * (ξ 0) ^ 2 + porosityC2 x * (ξ 0 * ξ 1))
      uniformCubeMeasure := ha.add (h01.const_mul _)
  have hc_int : Integrable (fun ξ : Fin 3 → ℝ ↦ 0.35 * ξ 0 +
      (0.35 * porositySigma x + porosityC1 x) * (ξ 0) ^ 2 + porosityC2 x * (ξ 0 * ξ 1) +
        (porosityC1 x * porositySigma x) * (ξ 0) ^ 3) uniformCubeMeasure := hb.add (h03.const_mul _)
  have hval : ∫ ξ, henryRandomPorosity x ξ * ξ 0 ∂uniformCubeMeasure =
      (0.35 * porositySigma x + porosityC1 x) / 3 := by
    rw [show (fun ξ ↦ henryRandomPorosity x ξ * ξ 0) = fun ξ ↦ 0.35 * ξ 0 +
        (0.35 * porositySigma x + porosityC1 x) * (ξ 0) ^ 2 + porosityC2 x * (ξ 0 * ξ 1) +
        (porosityC1 x * porositySigma x) * (ξ 0) ^ 3 +
        (porosityC2 x * porositySigma x) * ((ξ 0) ^ 2 * ξ 1) from
      funext fun ξ ↦ by rw [congrFun (henryRandomPorosity_eq_poly x) ξ]; unfold porosityPoly; ring]
    rw [integral_add hc_int (h021.const_mul _), integral_add hb (h03.const_mul _),
      integral_add ha (h01.const_mul _), integral_add (h0.const_mul _) (h02.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_coord_uniformCubeMeasure 0,
      integral_coord_sq_uniformCubeMeasure 0,
      integral_coord_mul_ne_uniformCubeMeasure (by decide : (0 : Fin 3) ≠ 1), h03_int, h021_int]
    ring
  have hcos := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * x 0))
  rw [hzero] at hval; unfold porosityC1 porositySigma at hval
  by_cases hx : x 1 < -0.75 <;> simp only [hx, ↓reduceIte] at hval <;> linarith
private lemma measurable_henryRandomPermeability (p : HenryParams) (x : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun ξ : Fin 3 → ℝ ↦ henryRandomPermeability p x ξ) := by
  rw [show (fun ξ ↦ henryRandomPermeability p x ξ) = fun ξ ↦ kozenyCarmanKappa p *
      ((henryRandomPorosity x ξ) ^ 3 / (1 - (henryRandomPorosity x ξ) ^ 2)) from
    funext fun ξ ↦ by rw [henryRandomPermeability_def, henryKozenyCarman_apply]]
  have hc := (continuous_henryRandomPorosity x).measurable
  exact ((hc.pow_const 3).div (measurable_const.sub (hc.pow_const 2))).const_mul _

/-- **Strict Jensen gap for random Kozeny--Carman permeability**: for physical parameters `p`
and every spatial point `x`,
$K(\mathbb{E}[\phi(\mathbf{x}, \cdot)]) < \mathbb{E}[K(\phi(\mathbf{x}, \cdot))]$
under `uniformCubeMeasure`. -/
theorem henryRandomPermeability_integral_lt {p : HenryParams}
    (hp : IsPhysicalHenryParams p) (x : EuclideanSpace ℝ (Fin 2)) :
    henryKozenyCarman p (∫ ξ, henryRandomPorosity x ξ ∂uniformCubeMeasure) <
      ∫ ξ, henryRandomPermeability p x ξ ∂uniformCubeMeasure := by
  have hprob := isProbabilityMeasure_uniformCubeMeasure
  have hint_perm : Integrable (fun ξ ↦ henryRandomPermeability p x ξ) uniformCubeMeasure := by
    refine Integrable.of_bound (measurable_henryRandomPermeability p x).aestronglyMeasurable
      (henryKozenyCarman p 0.609) ?_
    filter_upwards [ae_mem_parameterCube] with ξ hξ
    obtain ⟨hpos, hlo, hhi⟩ := henryRandomPermeability_bounds hp x hξ
    rw [Real.norm_of_nonneg (le_trans hpos.le hlo)]; exact hhi
  exact henryKozenyCarman_integral_lt hp
    (ae_mem_parameterCube.mono fun ξ hξ ↦ henryRandomPorosity_mem_Ioo x hξ)
    (integrable_henryRandomPorosity x) hint_perm (henryRandomPorosity_not_ae_const x)

end UniformProbabilityAndMoments

/-! ### Earliest Threshold-Hitting Time QoIs and Stochastic Henry MLMC Complexity -/

section ThresholdHittingAndMLMC

open ProbabilityTheory

/-- Earliest discrete time step $k \in \mathbb{N}$ at which a trajectory $f(k)$ drops strictly
below threshold $\theta$: $\inf \{k \in \mathbb{N} \mid f(k) < \theta\}$. -/
def earliestThresholdStep (f : ℕ → ℝ) (θ : ℝ) : ℕ := sInf {k : ℕ | f k < θ}

/-- Definitional unfolding of `earliestThresholdStep`. -/
theorem earliestThresholdStep_def (f : ℕ → ℝ) (θ : ℝ) :
    earliestThresholdStep f θ = sInf {k : ℕ | f k < θ} := rfl

/-- Evaluation formula for `earliestThresholdStep`. -/
@[simp, grind =]
theorem earliestThresholdStep_apply (f : ℕ → ℝ) (θ : ℝ) :
    earliestThresholdStep f θ = sInf {k : ℕ | f k < θ} := rfl

/-- Earliest physical time $t^* = k^* \tau$ at which a discrete time series $f(k)$ with time step
$\tau$ drops strictly below threshold $\theta$. -/
def earliestThresholdTime (τ : ℝ) (f : ℕ → ℝ) (θ : ℝ) : ℝ := (earliestThresholdStep f θ : ℝ) * τ

/-- Definitional unfolding of `earliestThresholdTime`. -/
theorem earliestThresholdTime_def (τ : ℝ) (f : ℕ → ℝ) (θ : ℝ) :
    earliestThresholdTime τ f θ = (earliestThresholdStep f θ : ℝ) * τ := rfl

/-- Evaluation formula for `earliestThresholdTime`. -/
@[simp, grind =]
theorem earliestThresholdTime_apply (τ : ℝ) (f : ℕ → ℝ) (θ : ℝ) :
    earliestThresholdTime τ f θ = (earliestThresholdStep f θ : ℝ) * τ := rfl

/-- Attainment of the threshold inequality $f(k^*) < \theta$ at
$k^* = \mathrm{earliestThresholdStep}\;f\;\theta$ whenever the threshold is crossed. -/
theorem earliestThresholdStep_lt {f : ℕ → ℝ} {θ : ℝ} (h : ∃ k, f k < θ) :
    f (earliestThresholdStep f θ) < θ := by
  rw [earliestThresholdStep_def]; exact Nat.sInf_mem (s := {k : ℕ | f k < θ}) h

/-- Minimality of `earliestThresholdStep f θ`: any step $k$ with $f(k) < \theta$ satisfies
`earliestThresholdStep f θ ≤ k`. -/
theorem earliestThresholdStep_le {f : ℕ → ℝ} {θ : ℝ} {k : ℕ} (hk : f k < θ) :
    earliestThresholdStep f θ ≤ k := by rw [earliestThresholdStep_def]; exact Nat.sInf_le hk

/-- Antitonicity of `earliestThresholdStep` with respect to the threshold $\theta$: a higher
threshold $\theta_1 \le \theta_2$ is crossed no later than $\theta_1$. -/
theorem earliestThresholdStep_antitone_threshold {f : ℕ → ℝ} {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂)
    (h : ∃ k, f k < θ₁) : earliestThresholdStep f θ₂ ≤ earliestThresholdStep f θ₁ :=
  earliestThresholdStep_le (lt_of_lt_of_le (earliestThresholdStep_lt h) hθ)

/-- Nonnegativity of `earliestThresholdTime τ f θ` for nonnegative time step `0 ≤ τ`. -/
theorem earliestThresholdTime_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (f : ℕ → ℝ) (θ : ℝ) :
    0 ≤ earliestThresholdTime τ f θ := by
  rw [earliestThresholdTime_def]; exact mul_nonneg (Nat.cast_nonneg _) hτ

/-- **Stochastic Henry MLMC complexity theorem** for the 2D adaptive space-time work hierarchy
`henryLevelWork c_work r₀ ℓ` (with spatial dimension $d = 2$, linear solver complexity
$\gamma = 1$, and space-time work exponent $(d + 1)\gamma = 3$): under weak bias decay
$|\mathbb{E}[g_\ell - g]| \le c_1 2^{-\alpha \ell}$ and variance decay
$V_\ell \le c_2 2^{-\beta \ell}$ with $\alpha, \beta > 0$ and
$\alpha \ge \frac{1}{2}\min(\beta, 3)$,
for every $\varepsilon \in (0, e^{-1})$ some level $L$ and sample allocation $\{m_\ell\}_{\ell=0}^L$
achieve $\mathrm{MSE} < \varepsilon^2$ at total work bounded by
$\varepsilon^{-2}$ ($3 < \beta$), $\varepsilon^{-2}(\log \varepsilon)^2$ ($\beta = 3$), or
$\varepsilon^{-(2 + (3 - \beta)/\alpha)}$ ($\beta < 3$). -/
theorem stochasticHenry_mlmc_complexity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α β c₁ c₂ c_work : ℝ} {r₀ : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc_work : 0 < c_work) (hr₀ : 0 < r₀) (hαMin : min β 3 / 2 ≤ α)
    {g : Ω → ℝ} {gHat : ℕ → Ω → ℝ} {Ydiff : ℕ → ℕ → Ω → ℝ} {V : ℕ → ℝ}
    (hintG : Integrable g μ) (hintGHat : ∀ ℓ, Integrable (gHat ℓ) μ)
    (hmem : ∀ ℓ i, MemLp (Ydiff ℓ i) 2 μ)
    (hindep : Pairwise (fun p q : LevelSampleIdx ↦
      ProbabilityTheory.IndepFun (Ydiff p.1 p.2) (Ydiff q.1 q.2) μ))
    (hmean : ∀ ℓ i, ∫ ω, Ydiff ℓ i ω ∂μ = ∫ ω, ProbabilityTheory.mlmcLevelDiff gHat ℓ ω ∂μ)
    (hvar : ∀ ℓ i, ProbabilityTheory.variance (Ydiff ℓ i) μ = V ℓ)
    (hB : ∀ ℓ, |∫ ω, (gHat ℓ ω - g ω) ∂μ| ≤ c₁ * (2 : ℝ) ^ (-α * (ℓ : ℝ)))
    (hV : ∀ ℓ, V ℓ ≤ c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ))) :
    ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)), ∃ L : ℕ, ∃ m : ℕ → ℕ, (∀ ℓ ≤ L, 1 ≤ m ℓ) ∧
        ProbabilityTheory.meanSquaredError (mlmcFullEstimator L m Ydiff) (∫ ω, g ω ∂μ) μ < ε ^ 2 ∧
        ProbabilityTheory.mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) (henryLevelWork c_work r₀) ≤
          c₄ * (if (3 : ℝ) < β then ε ^ (-(2 : ℝ))
            else if β = 3 then ε ^ (-(2 : ℝ)) * (Real.log ε) ^ 2
            else ε ^ (-(2 + (3 - β) / α))) := by
  have hc₃ : 0 < c_work * 1122 * (r₀ : ℝ) := by positivity
  have hαMin' : min β ((1 : ℝ) * ((3 : ℕ) : ℝ)) / 2 ≤ α := by simpa using hαMin
  have hS : ∀ ℓ, 0 ≤ henryLevelWork c_work r₀ ℓ ∧ henryLevelWork c_work r₀ ℓ ≤
      (c_work * 1122 * (r₀ : ℝ)) * (2 : ℝ) ^ (((3 : ℕ) : ℝ) * (1 : ℝ) * (ℓ : ℝ)) := fun ℓ ↦ by
    have hexp : ((2 : ℝ) + 1) * (1 : ℝ) * (ℓ : ℝ) = ((3 : ℕ) : ℝ) * (1 : ℝ) * (ℓ : ℝ) := by norm_num
    simpa only [hexp] using henryLevelWork_nonneg_and_le hc_work.le r₀ ℓ
  simpa using costMLMC_theorem (d := 3) (by norm_num) hα hβ one_pos hc₁ hc₂ hc₃ hαMin'
    hintG hintGHat hmem hindep hmean hvar hB hV hS

/-- **Fixed-time-step spatial 2D MLMC complexity theorem** ($d = 2, \gamma = 1$): when the number
of time steps $r_0 > 0$ is held fixed across mesh levels (`S_ℓ = c_work * n_ℓ * r₀`), spatial
refinement alone scales as $O(2^{2\ell})$ and `costMLMC_theorem` with $d = 2, \gamma = 1$ gives
the three regimes $2 < \beta$, $\beta = 2$, and $\beta < 2$ under
$\alpha \ge \frac{1}{2}\min(\beta, 2)$. -/
theorem stochasticHenry_spatial_mlmc_complexity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α β c₁ c₂ c_work : ℝ} {r₀ : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc_work : 0 < c_work) (hr₀ : 0 < r₀) (hαMin : min β 2 / 2 ≤ α)
    {g : Ω → ℝ} {gHat : ℕ → Ω → ℝ} {Ydiff : ℕ → ℕ → Ω → ℝ} {V : ℕ → ℝ}
    (hintG : Integrable g μ) (hintGHat : ∀ ℓ, Integrable (gHat ℓ) μ)
    (hmem : ∀ ℓ i, MemLp (Ydiff ℓ i) 2 μ)
    (hindep : Pairwise (fun p q : LevelSampleIdx ↦
      ProbabilityTheory.IndepFun (Ydiff p.1 p.2) (Ydiff q.1 q.2) μ))
    (hmean : ∀ ℓ i, ∫ ω, Ydiff ℓ i ω ∂μ = ∫ ω, ProbabilityTheory.mlmcLevelDiff gHat ℓ ω ∂μ)
    (hvar : ∀ ℓ i, ProbabilityTheory.variance (Ydiff ℓ i) μ = V ℓ)
    (hB : ∀ ℓ, |∫ ω, (gHat ℓ ω - g ω) ∂μ| ≤ c₁ * (2 : ℝ) ^ (-α * (ℓ : ℝ)))
    (hV : ∀ ℓ, V ℓ ≤ c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ))) :
    ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)), ∃ L : ℕ, ∃ m : ℕ → ℕ, (∀ ℓ ≤ L, 1 ≤ m ℓ) ∧
        ProbabilityTheory.meanSquaredError (mlmcFullEstimator L m Ydiff) (∫ ω, g ω ∂μ) μ < ε ^ 2 ∧
        ProbabilityTheory.mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ))
          (fun ℓ ↦ c_work * (henryGridDofs ℓ : ℝ) * (r₀ : ℝ)) ≤
          c₄ * (if (2 : ℝ) < β then ε ^ (-(2 : ℝ))
            else if β = 2 then ε ^ (-(2 : ℝ)) * (Real.log ε) ^ 2
            else ε ^ (-(2 + (2 - β) / α))) := by
  have hc₃ : 0 < c_work * 1122 * (r₀ : ℝ) := by positivity
  have hαMin' : min β ((1 : ℝ) * ((2 : ℕ) : ℝ)) / 2 ≤ α := by simpa using hαMin
  have hS : ∀ ℓ, 0 ≤ c_work * (henryGridDofs ℓ : ℝ) * (r₀ : ℝ) ∧
      c_work * (henryGridDofs ℓ : ℝ) * (r₀ : ℝ) ≤
        (c_work * 1122 * (r₀ : ℝ)) * (2 : ℝ) ^ (((2 : ℕ) : ℝ) * (1 : ℝ) * (ℓ : ℝ)) := by
    intro ℓ; refine ⟨by positivity, ?_⟩
    have h_upper : (henryGridDofs ℓ : ℝ) ≤ 1122 * (4 : ℝ) ^ ℓ :=
      by exact_mod_cast upper_bound_henryGridDofs ℓ
    have hpow : (2 : ℝ) ^ (((2 : ℕ) : ℝ) * (1 : ℝ) * (ℓ : ℝ)) = (4 : ℝ) ^ ℓ := by
      rw [show ((2 : ℕ) : ℝ) * (1 : ℝ) * (ℓ : ℝ) = (2 : ℝ) * (ℓ : ℝ) by norm_num,
        Real.rpow_mul zero_le_two, Real.rpow_natCast]; norm_num
    rw [hpow]; calc c_work * (henryGridDofs ℓ : ℝ) * (r₀ : ℝ)
        ≤ c_work * (1122 * (4 : ℝ) ^ ℓ) * (r₀ : ℝ) := by gcongr
      _ = (c_work * 1122 * (r₀ : ℝ)) * (4 : ℝ) ^ ℓ := by ring
  simpa using costMLMC_theorem (d := 2) (by norm_num) hα hβ one_pos hc₁ hc₂ hc₃ hαMin'
    hintG hintGHat hmem hindep hmean hvar hB hV hS

private noncomputable def henryLinearFront (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  freshwaterThreshold * (x 0 / θ)
private lemma freshwaterIntegralQoI_henryLinearFront {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ ≤ 2) :
    freshwaterIntegralQoI (henryLinearFront θ) = θ := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let B : Set (EuclideanSpace ℝ (Fin 2)) :=
    e ⁻¹' Set.Icc (![0, -1] : Fin 2 → ℝ) (![θ, 0] : Fin 2 → ℝ)
  have hset : henryDomain2D ∩ {y | henryLinearFront θ y ≤ freshwaterThreshold} = B := by
    ext x; simp only [B, Set.mem_inter_iff, mem_henryDomain2D_iff, Set.mem_preimage, Set.mem_Icc,
      Pi.le_def, Fin.forall_fin_two]
    change (0 ≤ x 0 ∧ x 0 ≤ 2 ∧ -1 ≤ x 1 ∧ x 1 ≤ 0) ∧
        freshwaterThreshold * (x 0 / θ) ≤ freshwaterThreshold ↔
      (0 ≤ x 0 ∧ -1 ≤ x 1) ∧ (x 0 ≤ θ ∧ x 1 ≤ 0)
    have hfw : 0 < freshwaterThreshold := by rw [freshwaterThreshold_def]; norm_num
    rw [mul_le_iff_le_one_right hfw, div_le_one hθ0]
    exact ⟨fun ⟨⟨a, _, c, d⟩, e⟩ ↦ ⟨⟨a, c⟩, e, d⟩,
      fun ⟨⟨a, c⟩, e, d⟩ ↦ ⟨⟨a, le_trans e hθ2, c, d⟩, e⟩⟩
  have hvol : volume B = volume (Set.Icc (![0, -1] : Fin 2 → ℝ) ![θ, 0]) :=
    (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      isClosed_Icc.measurableSet.nullMeasurableSet
  rw [freshwaterIntegralQoI_def, ← integral_indicator measurableSet_henryDomain2D,
    Set.indicator_indicator, hset,
    integral_indicator (isClosed_Icc.measurableSet.preimage e.continuous.measurable),
    setIntegral_const, smul_eq_mul, mul_one, measureReal_def, hvol, Real.volume_Icc_pi,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    sub_zero, sub_neg_eq_add, zero_add, ENNReal.toReal_ofReal hθ0.le, ENNReal.ofReal_one, mul_one]
private lemma infinitePi_eval_integral {X : Type} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (p : LevelSampleIdx) {f : X → ℝ} (hf : AEStronglyMeasurable f ν) :
    ∫ ω : LevelSampleIdx → X, f (ω p) ∂Measure.infinitePi (fun _ ↦ ν) = ∫ x, f x ∂ν := by
  have hmap := (measurePreserving_eval_infinitePi (fun _ : LevelSampleIdx ↦ ν) p).map_eq
  have hi : ∫ ω : LevelSampleIdx → X, f (ω p) ∂Measure.infinitePi (fun _ ↦ ν) =
      ∫ x, f x ∂(Measure.map (Function.eval p : (LevelSampleIdx → X) → X)
        (Measure.infinitePi (fun _ ↦ ν))) :=
    (integral_map (measurable_pi_apply p :
      Measurable (Function.eval p : (LevelSampleIdx → X) → X)).aemeasurable
      ((congrArg (fun m ↦ AEStronglyMeasurable f m) hmap.symm).mp hf)).symm
  rwa [hmap] at hi
private lemma infinitePi_mlmc_indep {X : Type} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] (f : ℕ → X → ℝ) (hf : ∀ ℓ, MemLp (f ℓ) 2 ν) :
    let μ : Measure (LevelSampleIdx → X) := Measure.infinitePi (fun _ ↦ ν)
    let Ydiff : ℕ → ℕ → (LevelSampleIdx → X) → ℝ := fun ℓ i ω ↦ f ℓ (ω ⟨ℓ, i⟩)
    (∀ ℓ i, MemLp (Ydiff ℓ i) 2 μ) ∧
      Pairwise (fun p q : LevelSampleIdx ↦ IndepFun (Ydiff p.1 p.2) (Ydiff q.1 q.2) μ) ∧
      (∀ ℓ i, ∫ ω, Ydiff ℓ i ω ∂μ = ∫ x, f ℓ x ∂ν) ∧
      (∀ ℓ i, variance (Ydiff ℓ i) μ = variance (f ℓ) ν) := by
  intro μ Ydiff; have hmp : ∀ p : LevelSampleIdx, MeasurePreserving (Function.eval p) μ ν :=
    fun p ↦ measurePreserving_eval_infinitePi (fun _ ↦ ν) p
  have hind_coord : iIndepFun (fun (p : LevelSampleIdx) ω ↦ ω p) μ :=
    iIndepFun_infinitePi (X := fun (_ : LevelSampleIdx) (x : X) ↦ x) (fun _ ↦ measurable_id)
  refine ⟨fun ℓ i ↦ (hf ℓ).comp_measurePreserving (hmp ⟨ℓ, i⟩), fun p q hpq ↦ ?_,
    fun ℓ i ↦ infinitePi_eval_integral ⟨ℓ, i⟩ (hf ℓ).aestronglyMeasurable, fun ℓ i ↦ ?_⟩
  · have hp_m := (hf p.1).aestronglyMeasurable.aemeasurable
    have hq_m := (hf q.1).aestronglyMeasurable.aemeasurable
    exact ((hind_coord.indepFun hpq).comp hp_m.measurable_mk hq_m.measurable_mk).congr
      ((hmp p).quasiMeasurePreserving.ae_eq_comp hp_m.ae_eq_mk).symm
      ((hmp q).quasiMeasurePreserving.ae_eq_comp hq_m.ae_eq_mk).symm
  · have hmap := (hmp ⟨ℓ, i⟩).map_eq
    have hv : variance (f ℓ)
        (Measure.map (Function.eval (⟨ℓ, i⟩ : LevelSampleIdx) : (LevelSampleIdx → X) → X) μ) =
        variance (f ℓ ∘ (Function.eval (⟨ℓ, i⟩ : LevelSampleIdx) :
          (LevelSampleIdx → X) → X)) μ :=
      variance_map ((congrArg (fun m ↦ AEMeasurable (f ℓ) m) hmap.symm).mp
          (hf ℓ).aestronglyMeasurable.aemeasurable)
        (measurable_pi_apply (⟨ℓ, i⟩ : LevelSampleIdx) :
          Measurable (Function.eval (⟨ℓ, i⟩ : LevelSampleIdx) :
            (LevelSampleIdx → X) → X)).aemeasurable
    rw [hmap] at hv; exact hv.symm

private noncomputable def witnessThetaBase (x₀ : EuclideanSpace ℝ (Fin 2)) (ξ : Fin 3 → ℝ) : ℝ :=
  let κ_max := henryKozenyCarman standardHenryParams 0.609
  1 + (henryRandomRecharge ξ + 6.6e-2) + (henryRandomPermeability standardHenryParams x₀ ξ -
    henryKozenyCarman standardHenryParams 0.35) / (2 * κ_max)
private lemma witnessThetaBase_bounds (x₀ : EuclideanSpace ℝ (Fin 2)) {ξ : Fin 3 → ℝ}
    (hξ : ξ ∈ parameterCube) :
    0.467 ≤ witnessThetaBase x₀ ξ ∧ witnessThetaBase x₀ ξ ≤ 1.533 := by
  let κ_max := henryKozenyCarman standardHenryParams 0.609
  have hκ_pos := henryKozenyCarman_pos isPhysicalHenryParams_standardHenryParams
    (by norm_num : (0 : ℝ) < 0.609) (by norm_num)
  obtain ⟨hr_lo, hr_hi⟩ := henryRandomRecharge_bounds hξ; obtain ⟨hp_pos, hp_lo, hp_hi⟩ :=
    henryRandomPermeability_bounds isPhysicalHenryParams_standardHenryParams x₀ hξ
  have hp_hi' : henryRandomPermeability standardHenryParams x₀ ξ ≤ κ_max := hp_hi
  have h35_pos := henryKozenyCarman_pos isPhysicalHenryParams_standardHenryParams
    (by norm_num : (0 : ℝ) < 0.35) (by norm_num)
  have h35_le : henryKozenyCarman standardHenryParams 0.35 ≤ κ_max :=
    (henryKozenyCarman_strictMonoOn isPhysicalHenryParams_standardHenryParams).monotoneOn
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hdiv_lo : -0.5 ≤ (henryRandomPermeability standardHenryParams x₀ ξ -
      henryKozenyCarman standardHenryParams 0.35) / (2 * κ_max) :=
    (by rw [le_div_iff₀ (by positivity)]; nlinarith)
  have hdiv_hi : (henryRandomPermeability standardHenryParams x₀ ξ -
      henryKozenyCarman standardHenryParams 0.35) / (2 * κ_max) ≤ 0.5 :=
    (by rw [div_le_iff₀ (by positivity)]; nlinarith)
  change 0.467 ≤ 1 + (henryRandomRecharge ξ + 6.6e-2) +
      (henryRandomPermeability standardHenryParams x₀ ξ -
        henryKozenyCarman standardHenryParams 0.35) / (2 * κ_max) ∧
    1 + (henryRandomRecharge ξ + 6.6e-2) +
      (henryRandomPermeability standardHenryParams x₀ ξ -
        henryKozenyCarman standardHenryParams 0.35) / (2 * κ_max) ≤ 1.533
  exact ⟨by linarith, by linarith⟩
private lemma witness_var0_pos {α β : ℝ} (x₀ : EuclideanSpace ℝ (Fin 2)) :
    let θ₀ : (Fin 3 → ℝ) → ℝ := fun ξ ↦
      witnessThetaBase x₀ ξ + (1 / 4 : ℝ) * (2 : ℝ) ^ (-α * ((0 : ℕ) : ℝ)) +
        (1 / 8 : ℝ) * (2 : ℝ) ^ (-(β / 2) * ((0 : ℕ) : ℝ)) * ξ 2
    Measurable θ₀ → MemLp θ₀ 2 uniformCubeMeasure →
      0 < variance θ₀ uniformCubeMeasure := by
  intro θ₀ hmeas hmem; have hprob := isProbabilityMeasure_uniformCubeMeasure
  have h_ne0 : variance θ₀ uniformCubeMeasure ≠ 0 := by
    intro hv0; set c₀_mean : ℝ := ∫ y, θ₀ y ∂uniformCubeMeasure
    have hint_sq0 : Integrable (fun ξ ↦ (θ₀ ξ - c₀_mean) ^ 2) uniformCubeMeasure :=
      (memLp_two_iff_integrable_sq (hmeas.sub_const c₀_mean).aestronglyMeasurable).mp
        (hmem.sub (memLp_const c₀_mean))
    rw [variance_eq_integral hmeas.aemeasurable,
      integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ξ ↦ sq_nonneg _) hint_sq0] at hv0
    have hae_const : θ₀ =ᵐ[uniformCubeMeasure] fun _ ↦ c₀_mean :=
      hv0.mono fun ξ hξ ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hξ)
    let κ_max := henryKozenyCarman standardHenryParams 0.609
    let f0 : (Fin 3 → ℝ) → ℝ := fun ξ ↦ 1 + (henryRandomPermeability standardHenryParams x₀ ξ -
      henryKozenyCarman standardHenryParams 0.35) / (2 * κ_max) + (1 / 4 : ℝ)
    have hθ0_eq : θ₀ = fun ξ ↦ f0 ξ + (0.092 : ℝ) * ξ 2 := funext fun ξ ↦ by
      dsimp only [θ₀, witnessThetaBase, f0]; rw [henryRandomRecharge_def]
      simp only [Nat.cast_zero, mul_zero, Real.rpow_zero]; ring
    let perm_xy : (({0, 1} : Finset (Fin 3)) → ℝ) → ℝ := fun p ↦
      henryKozenyCarman standardHenryParams (0.35 * (1 + 0.15 *
        (p ⟨1, by decide⟩ * Real.cos (Real.pi * x₀ 0 / 2) + p ⟨1, by decide⟩ *
          Real.sin (2 * Real.pi * x₀ 1) + p ⟨0, by decide⟩ * Real.cos (2 * Real.pi * x₀ 0))) *
        henryLayerFactor (x₀ 1) (p ⟨0, by decide⟩))
    have hperm_meas : Measurable perm_xy := by
      dsimp only [perm_xy]; simp only [henryKozenyCarman_apply]
      by_cases hx : x₀ 1 < -0.75 <;> simp only [henryLayerFactor_def, hx, ↓reduceIte] <;> fun_prop
    have h_indep0 : IndepFun f0 (fun ξ : Fin 3 → ℝ ↦ ξ 2) uniformCubeMeasure :=
      (iIndepFun_coord_uniformCubeMeasure.indepFun_finset ({0, 1} : Finset (Fin 3))
        ({2} : Finset (Fin 3)) (by decide) (fun i ↦ measurable_pi_apply i)).comp
        (by fun_prop : Measurable fun p : (({0, 1} : Finset (Fin 3)) → ℝ) ↦ 1 + (perm_xy p -
          henryKozenyCarman standardHenryParams 0.35) / (2 * κ_max) + (1 / 4 : ℝ))
        (measurable_pi_apply (⟨2, by decide⟩ : ({2} : Finset (Fin 3))))
    have h2 := integrable_coord_uniformCubeMeasure 2
    have hf0_int : Integrable f0 uniformCubeMeasure :=
      ((MemLp.integrable one_le_two hmem).sub (h2.const_mul (0.092 : ℝ))).congr
        (ae_of_all _ fun ξ ↦ show θ₀ ξ - (0.092 : ℝ) * ξ 2 = f0 ξ from by rw [hθ0_eq]; ring)
    have hmul_zero : ∫ ξ, θ₀ ξ * ξ 2 ∂uniformCubeMeasure = 0 := by
      rw [integral_congr_ae (hae_const.mono fun ξ (hξ : θ₀ ξ = c₀_mean) ↦
        show θ₀ ξ * ξ 2 = c₀_mean * ξ 2 from hξ ▸ rfl), integral_const_mul,
        integral_coord_uniformCubeMeasure 2, mul_zero]
    have hf02_int : Integrable (fun ξ : Fin 3 → ℝ ↦ f0 ξ * ξ 2) uniformCubeMeasure :=
      IndepFun.integrable_mul h_indep0 hf0_int h2
    have hf02_eq : ∫ ξ, f0 ξ * ξ 2 ∂uniformCubeMeasure = 0 := by
      change ∫ ξ, (f0 * (fun ξ : Fin 3 → ℝ ↦ ξ 2)) ξ ∂uniformCubeMeasure = 0
      rw [IndepFun.integral_mul_eq_mul_integral h_indep0 hf0_int.aestronglyMeasurable
        h2.aestronglyMeasurable, integral_coord_uniformCubeMeasure 2, mul_zero]
    have hmul_val : ∫ ξ, θ₀ ξ * ξ 2 ∂uniformCubeMeasure = (0.092 : ℝ) / 3 := by
      rw [show (fun ξ ↦ θ₀ ξ * ξ 2) = fun ξ ↦ f0 ξ * ξ 2 + (0.092 : ℝ) * (ξ 2) ^ 2 from
          funext fun ξ ↦ by rw [hθ0_eq]; ring,
        integral_add hf02_int ((integrable_coord_pow_uniformCubeMeasure 2 2).const_mul _),
        hf02_eq, zero_add, integral_const_mul, integral_coord_sq_uniformCubeMeasure 2]; ring
    linarith
  exact lt_of_le_of_ne (variance_nonneg _ _) h_ne0.symm
private lemma witness_levelDiff_var_zero {α β : ℝ} (x₀ : EuclideanSpace ℝ (Fin 2))
    {gHat_cube : ℕ → (Fin 3 → ℝ) → ℝ} {θ_level : ℕ → (Fin 3 → ℝ) → ℝ}
    (hθ0 : θ_level 0 = fun ξ ↦ witnessThetaBase x₀ ξ + (1 / 4 : ℝ) * (2 : ℝ) ^
      (-α * ((0 : ℕ) : ℝ)) + (1 / 8 : ℝ) * (2 : ℝ) ^ (-(β / 2) * ((0 : ℕ) : ℝ)) * ξ 2)
    (hmeas : Measurable (θ_level 0)) (hae : gHat_cube 0 =ᵐ[uniformCubeMeasure] θ_level 0)
    (hmem : MemLp (gHat_cube 0) 2 uniformCubeMeasure)
    (hbd : ∀ ξ, 0 ≤ gHat_cube 0 ξ ∧ gHat_cube 0 ξ ≤ 2) :
    let V0 := variance (mlmcLevelDiff gHat_cube 0) uniformCubeMeasure
    0 < V0 ∧ V0 ≤ max 4 ((1 / 192 : ℝ) * (2 : ℝ) ^ β) * (2 : ℝ) ^ (-β * ((0 : ℕ) : ℝ)) := by
  intro V0; have hprob := isProbabilityMeasure_uniformCubeMeasure
  have hdiff0 := funext (mlmcLevelDiff_zero gHat_cube)
  have hV0_le : V0 ≤ max 4 ((1 / 192 : ℝ) * (2 : ℝ) ^ β) := by
    have hv_le : variance (gHat_cube 0) uniformCubeMeasure ≤
        ∫ ξ, (gHat_cube 0 ξ) ^ 2 ∂uniformCubeMeasure := by
      rw [variance_eq_sub hmem]; simp only [Pi.pow_apply]
      linarith [sq_nonneg (∫ ξ, gHat_cube 0 ξ ∂uniformCubeMeasure)]
    have hsq_le : ∫ ξ, (gHat_cube 0 ξ) ^ 2 ∂uniformCubeMeasure ≤ 4 := by
      simpa using integral_mono ((memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem)
        (integrable_const (4 : ℝ)) fun ξ ↦ by obtain ⟨h0, h2⟩ := hbd ξ; nlinarith
    have hv0_le4 : V0 ≤ 4 := (by dsimp only [V0]; rw [hdiff0]; linarith)
    exact le_trans hv0_le4 (le_max_left _ _)
  have hV0_pos : 0 < V0 := by
    have hvar_eq : V0 = variance (θ_level 0) uniformCubeMeasure :=
      (by dsimp only [V0]; rw [hdiff0]; exact variance_congr hae)
    rw [hvar_eq, hθ0]; exact witness_var0_pos x₀ (hθ0 ▸ hmeas) (hθ0 ▸ (hmem.ae_eq hae))
  exact ⟨hV0_pos, by simpa using hV0_le⟩
private lemma witness_levelDiff_var_succ {α β : ℝ} {gHat_cube : ℕ → (Fin 3 → ℝ) → ℝ}
    {θ_level : ℕ → (Fin 3 → ℝ) → ℝ}
    (hθ_def : ∀ ℓ ξ, θ_level ℓ ξ = θ_level 0 ξ - ((1 / 4 : ℝ) * (2 : ℝ) ^ (-α * ((0 : ℕ) : ℝ)) +
        (1 / 8 : ℝ) * (2 : ℝ) ^ (-(β / 2) * ((0 : ℕ) : ℝ)) * ξ 2) +
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-α * (ℓ : ℝ)) +
      (1 / 8 : ℝ) * (2 : ℝ) ^ (-(β / 2) * (ℓ : ℝ)) * ξ 2)
    (hgHat_eq : ∀ (ℓ : ℕ) {ξ : Fin 3 → ℝ}, ξ ∈ parameterCube → gHat_cube ℓ ξ = θ_level ℓ ξ)
    (hβ : 0 < β) (k : ℕ) :
    let V := variance (mlmcLevelDiff gHat_cube (k + 1)) uniformCubeMeasure
    0 < V ∧ V ≤ max 4 ((1 / 192 : ℝ) * (2 : ℝ) ^ β) * (2 : ℝ) ^ (-β * ((k + 1 : ℕ) : ℝ)) := by
  intro V; have hprob := isProbabilityMeasure_uniformCubeMeasure
  let a_k : ℝ := (1 / 4 : ℝ) * ((2 : ℝ) ^ (-α * ((k + 1 : ℕ) : ℝ)) - (2 : ℝ) ^ (-α * (k : ℝ)))
  let b_k : ℝ := (1 / 8 : ℝ) *
    ((2 : ℝ) ^ (-(β / 2) * ((k + 1 : ℕ) : ℝ)) - (2 : ℝ) ^ (-(β / 2) * (k : ℝ)))
  have hae_diff : mlmcLevelDiff gHat_cube (k + 1) =ᵐ[uniformCubeMeasure]
      fun ξ ↦ b_k * ξ 2 + a_k := by
    filter_upwards [ae_mem_parameterCube] with ξ hξ
    rw [mlmcLevelDiff_succ, hgHat_eq (k + 1) hξ, hgHat_eq k hξ, hθ_def (k + 1) ξ, hθ_def k ξ]
    dsimp only [a_k, b_k]; ring
  have hmeas_b : AEStronglyMeasurable (fun ξ : Fin 3 → ℝ ↦ b_k * ξ 2) uniformCubeMeasure :=
    (measurable_const.mul (measurable_pi_apply (2 : Fin 3))).aestronglyMeasurable
  have hVk_eq : V = b_k ^ 2 * (1 / 3) := by
    dsimp only [V]; rw [variance_congr hae_diff, variance_add_const hmeas_b a_k,
      variance_const_mul b_k (fun ξ : Fin 3 → ℝ ↦ ξ 2) uniformCubeMeasure,
      variance_coord2_uniformCubeMeasure]
  have hlt_pow := Real.rpow_lt_rpow_of_exponent_lt one_lt_two
    (show -(β / 2) * ((k + 1 : ℕ) : ℝ) < -(β / 2) * (k : ℝ) by push_cast; linarith)
  have hb_neg : b_k < 0 := (by dsimp only [b_k]; linarith); have hb_ne : b_k ≠ 0 := hb_neg.ne
  have hb_abs : |b_k| ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ (-(β / 2) * (k : ℝ)) := by
    rw [abs_of_neg hb_neg]
    have hp_pos := Real.rpow_pos_of_pos zero_lt_two (-(β / 2) * ((k + 1 : ℕ) : ℝ))
    dsimp only [b_k]; linarith
  have hb_sq : b_k ^ 2 ≤ (1 / 64 : ℝ) * (2 : ℝ) ^ (-β * (k : ℝ)) := by
    have h1 : b_k ^ 2 ≤ ((1 / 8 : ℝ) * (2 : ℝ) ^ (-(β / 2) * (k : ℝ))) ^ 2 :=
      (by rw [← sq_abs b_k]; exact pow_le_pow_left₀ (abs_nonneg _) hb_abs 2)
    have h2 : ((1 / 8 : ℝ) * (2 : ℝ) ^ (-(β / 2) * (k : ℝ))) ^ 2 =
        (1 / 64 : ℝ) * (2 : ℝ) ^ (-β * (k : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two]
      norm_num; congr 2; ring
    linarith
  have hpow_rel : (2 : ℝ) ^ (-β * (k : ℝ)) = (2 : ℝ) ^ β * (2 : ℝ) ^ (-β * ((k + 1 : ℕ) : ℝ)) :=
    (by rw [← Real.rpow_add zero_lt_two]; congr 1; push_cast; ring)
  have hVk_le : V ≤ max 4 ((1 / 192 : ℝ) * (2 : ℝ) ^ β) * (2 : ℝ) ^ (-β * ((k + 1 : ℕ) : ℝ)) := by
    have h1 : V ≤ ((1 / 192 : ℝ) * (2 : ℝ) ^ β) * (2 : ℝ) ^ (-β * ((k + 1 : ℕ) : ℝ)) := by
      rw [hVk_eq]
      calc b_k ^ 2 * (1 / 3) ≤ ((1 / 64 : ℝ) * (2 : ℝ) ^ (-β * (k : ℝ))) * (1 / 3) := by gcongr
        _ = ((1 / 192 : ℝ) * (2 : ℝ) ^ β) * (2 : ℝ) ^ (-β * ((k + 1 : ℕ) : ℝ)) := by
          rw [hpow_rel]; ring
    exact le_trans h1
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg zero_le_two _))
  exact ⟨by rw [hVk_eq]; positivity, hVk_le⟩
private lemma memLp_freshwaterLinearFront (f : (Fin 3 → ℝ) → ℝ)
    (hf : AEStronglyMeasurable (fun ξ ↦ freshwaterIntegralQoI (henryLinearFront (f ξ)))
      uniformCubeMeasure) :
    MemLp (fun ξ ↦ freshwaterIntegralQoI (henryLinearFront (f ξ))) 2 uniformCubeMeasure := by
  have hprob := isProbabilityMeasure_uniformCubeMeasure
  exact MemLp.of_bound hf 2 (ae_of_all _ fun ξ ↦ by
    rw [Real.norm_of_nonneg (freshwaterIntegralQoI_nonneg _)]; exact freshwaterIntegralQoI_le_two _)

/-- **Concrete, non-degenerate intended-domain witness for `stochasticHenry_mlmc_complexity`**:
on the infinite-product probability space over `uniformCubeMeasure` combining `standardHenryParams`,
`henryDomain2D`, `henryRandomPorosity`, `henryRandomPermeability`, `henryRandomRecharge`,
`freshwaterIntegralQoI`, and `henryLevelWork 1 188`, for every variance decay rate `β > 0`
(with `α = max 1 (β / 2)`), all hypotheses and complexity bounds of
`stochasticHenry_mlmc_complexity` are jointly satisfied with strictly positive level variances. -/
theorem stochasticHenry_mlmc_witness {β : ℝ} (hβ : 0 < β) : let α : ℝ := max 1 (β / 2)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (c₁ c₂ c_work : ℝ) (r₀ : ℕ)
      (g : Ω → ℝ) (gHat : ℕ → Ω → ℝ) (Ydiff : ℕ → ℕ → Ω → ℝ) (V : ℕ → ℝ),
      0 < α ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c_work ∧ 0 < r₀ ∧ min β 3 / 2 ≤ α ∧
      Integrable g μ ∧ (∀ ℓ, Integrable (gHat ℓ) μ) ∧ (∀ ℓ i, MemLp (Ydiff ℓ i) 2 μ) ∧
      Pairwise (fun p q : LevelSampleIdx ↦
        ProbabilityTheory.IndepFun (Ydiff p.1 p.2) (Ydiff q.1 q.2) μ) ∧
      (∀ ℓ i, ∫ ω, Ydiff ℓ i ω ∂μ = ∫ ω, ProbabilityTheory.mlmcLevelDiff gHat ℓ ω ∂μ) ∧
      (∀ ℓ i, ProbabilityTheory.variance (Ydiff ℓ i) μ = V ℓ) ∧
      (∀ ℓ, |∫ ω, (gHat ℓ ω - g ω) ∂μ| ≤ c₁ * (2 : ℝ) ^ (-α * (ℓ : ℝ))) ∧
      (∀ ℓ, 0 < V ℓ ∧ V ℓ ≤ c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ))) ∧
      ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)), ∃ L : ℕ, ∃ m : ℕ → ℕ, (∀ ℓ ≤ L, 1 ≤ m ℓ) ∧
          ProbabilityTheory.meanSquaredError (mlmcFullEstimator L m Ydiff) (∫ ω, g ω ∂μ) μ < ε ^ 2 ∧
          ProbabilityTheory.mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) (henryLevelWork c_work r₀) ≤
            c₄ * (if (3 : ℝ) < β then ε ^ (-(2 : ℝ))
              else if β = 3 then ε ^ (-(2 : ℝ)) * (Real.log ε) ^ 2
              else ε ^ (-(2 + (3 - β) / α))) := by
  intro α; have hα : 0 < α := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hαMin : min β 3 / 2 ≤ α :=
    le_trans (div_le_div_of_nonneg_right (min_le_left β 3) zero_le_two) (le_max_right _ _)
  have hprob_cube := isProbabilityMeasure_uniformCubeMeasure
  let Ω : Type := LevelSampleIdx → (Fin 3 → ℝ)
  let μ : Measure Ω := Measure.infinitePi (fun _ : LevelSampleIdx ↦ uniformCubeMeasure)
  let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, -0.5]
  let θ_base := witnessThetaBase x₀; let θ_level : ℕ → (Fin 3 → ℝ) → ℝ := fun ℓ ξ ↦ θ_base ξ +
    (1 / 4 : ℝ) * (2 : ℝ) ^ (-α * (ℓ : ℝ)) + (1 / 8 : ℝ) * (2 : ℝ) ^ (-(β / 2) * (ℓ : ℝ)) * ξ 2
  have hθ_level_bounds : ∀ (ℓ : ℕ) {ξ : Fin 3 → ℝ}, ξ ∈ parameterCube →
      0 < θ_level ℓ ξ ∧ θ_level ℓ ξ ≤ 2 := fun ℓ {ξ} hξ ↦ by
    obtain ⟨hb_lo, hb_hi⟩ := witnessThetaBase_bounds x₀ hξ
    rw [mem_parameterCube_iff] at hξ; obtain ⟨h2_lo, h2_hi⟩ := hξ 2
    have hp1_pos := Real.rpow_pos_of_pos zero_lt_two (-α * (ℓ : ℝ))
    have hp1_le : (2 : ℝ) ^ (-α * (ℓ : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (Nat.cast_nonneg _))
    have hp2_pos := Real.rpow_pos_of_pos zero_lt_two (-(β / 2) * (ℓ : ℝ))
    have hp2_le : (2 : ℝ) ^ (-(β / 2) * (ℓ : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      one_le_two (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
        (Nat.cast_nonneg _))
    exact ⟨by dsimp only [θ_level]; nlinarith, by dsimp only [θ_level]; nlinarith⟩
  let g_cube : (Fin 3 → ℝ) → ℝ := fun ξ ↦ freshwaterIntegralQoI (henryLinearFront (θ_base ξ))
  let gHat_cube : ℕ → (Fin 3 → ℝ) → ℝ :=
    fun ℓ ξ ↦ freshwaterIntegralQoI (henryLinearFront (θ_level ℓ ξ))
  have hg_eq : ∀ {ξ : Fin 3 → ℝ}, ξ ∈ parameterCube → g_cube ξ = θ_base ξ := fun {ξ} hξ ↦
    freshwaterIntegralQoI_henryLinearFront (by linarith [(witnessThetaBase_bounds x₀ hξ).1])
      (by linarith [(witnessThetaBase_bounds x₀ hξ).2])
  have hgHat_eq : ∀ (ℓ : ℕ) {ξ : Fin 3 → ℝ}, ξ ∈ parameterCube →
      gHat_cube ℓ ξ = θ_level ℓ ξ := fun ℓ {ξ} hξ ↦
    freshwaterIntegralQoI_henryLinearFront (hθ_level_bounds ℓ hξ).1 (hθ_level_bounds ℓ hξ).2
  have hmeas_θ_base : Measurable θ_base := (measurable_const.add (((by
    rw [show henryRandomRecharge = fun ξ : Fin 3 → ℝ ↦ -6.6e-2 * (1 + 0.5 * ξ 2) from
      funext henryRandomRecharge_def]; fun_prop : Measurable henryRandomRecharge).add_const
    _))).add (((measurable_henryRandomPermeability standardHenryParams x₀).sub_const _).div_const _)
  have hmeas_θ_level : ∀ ℓ : ℕ, Measurable (θ_level ℓ) :=
    fun ℓ ↦ (hmeas_θ_base.add_const _).add ((measurable_pi_apply 2).const_mul _)
  have hae_g_cube : g_cube =ᵐ[uniformCubeMeasure] θ_base :=
    ae_mem_parameterCube.mono fun _ hξ ↦ hg_eq hξ
  have hae_gHat_cube : ∀ ℓ : ℕ, gHat_cube ℓ =ᵐ[uniformCubeMeasure] θ_level ℓ :=
    fun ℓ ↦ ae_mem_parameterCube.mono fun _ hξ ↦ hgHat_eq ℓ hξ
  have hmem_g_cube := memLp_freshwaterLinearFront θ_base
    (hmeas_θ_base.aestronglyMeasurable.congr hae_g_cube.symm)
  have hmem_gHat_cube : ∀ ℓ : ℕ, MemLp (gHat_cube ℓ) 2 uniformCubeMeasure := fun ℓ ↦
    memLp_freshwaterLinearFront (θ_level ℓ)
      ((hmeas_θ_level ℓ).aestronglyMeasurable.congr (hae_gHat_cube ℓ).symm)
  have hmem_diff_cube : ∀ ℓ : ℕ,
      MemLp (mlmcLevelDiff gHat_cube ℓ) 2 uniformCubeMeasure := fun ℓ ↦ by
    rcases ℓ with _ | k
    · rw [show mlmcLevelDiff gHat_cube 0 = gHat_cube 0 from
        funext (mlmcLevelDiff_zero gHat_cube)]; exact hmem_gHat_cube 0
    · rw [show mlmcLevelDiff gHat_cube (k + 1) = gHat_cube (k + 1) - gHat_cube k from
        funext fun ξ ↦ mlmcLevelDiff_succ gHat_cube k ξ]
      exact (hmem_gHat_cube (k + 1)).sub (hmem_gHat_cube k)
  obtain ⟨hmem, hindep, hmean_cube, hvar⟩ :=
    infinitePi_mlmc_indep (mlmcLevelDiff gHat_cube) hmem_diff_cube
  let g : Ω → ℝ := fun ω ↦ g_cube (ω ⟨0, 0⟩)
  let gHat : ℕ → Ω → ℝ := fun ℓ ω ↦ gHat_cube ℓ (ω ⟨0, 0⟩)
  let Ydiff : ℕ → ℕ → Ω → ℝ := fun ℓ i ω ↦ mlmcLevelDiff gHat_cube ℓ (ω ⟨ℓ, i⟩)
  let V : ℕ → ℝ := fun ℓ ↦ variance (mlmcLevelDiff gHat_cube ℓ) uniformCubeMeasure
  let c₂ : ℝ := max 4 ((1 / 192 : ℝ) * (2 : ℝ) ^ β)
  have hc₂ : 0 < c₂ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hmp0 := measurePreserving_eval_infinitePi (fun _ : LevelSampleIdx ↦ uniformCubeMeasure)
    (⟨0, 0⟩ : LevelSampleIdx)
  have hintG : Integrable g μ := (hmem_g_cube.comp_measurePreserving hmp0).integrable one_le_two
  have hintGHat : ∀ ℓ, Integrable (gHat ℓ) μ :=
    fun ℓ ↦ ((hmem_gHat_cube ℓ).comp_measurePreserving hmp0).integrable one_le_two
  have hmean : ∀ ℓ i, ∫ ω, Ydiff ℓ i ω ∂μ = ∫ ω, mlmcLevelDiff gHat ℓ ω ∂μ := by
    intro ℓ i; have hint_c := MemLp.integrable one_le_two (hmem_diff_cube ℓ)
    have hdiff_eq : mlmcLevelDiff gHat ℓ = fun ω : Ω ↦ mlmcLevelDiff gHat_cube ℓ (ω ⟨0, 0⟩) := by
      rcases ℓ with _ | k <;> ext ω <;> simp [mlmcLevelDiff_zero, mlmcLevelDiff_succ, gHat]
    rw [hmean_cube ℓ i, hdiff_eq, infinitePi_eval_integral ⟨0, 0⟩ hint_c.aestronglyMeasurable]
  have hB : ∀ ℓ, |∫ ω, (gHat ℓ ω - g ω) ∂μ| ≤ 1 * (2 : ℝ) ^ (-α * (ℓ : ℝ)) := by
    intro ℓ; have hint_diff : Integrable (fun ξ ↦ gHat_cube ℓ ξ - g_cube ξ) uniformCubeMeasure :=
      MemLp.integrable one_le_two ((hmem_gHat_cube ℓ).sub hmem_g_cube)
    have hae_sub : (fun ξ ↦ gHat_cube ℓ ξ - g_cube ξ) =ᵐ[uniformCubeMeasure] fun ξ ↦
        (1 / 4 : ℝ) * (2 : ℝ) ^ (-α * (ℓ : ℝ)) +
          (1 / 8 : ℝ) * (2 : ℝ) ^ (-(β / 2) * (ℓ : ℝ)) * ξ 2 :=
      ae_mem_parameterCube.mono fun ξ hξ ↦ by
        dsimp only; rw [hgHat_eq ℓ hξ, hg_eq hξ]; dsimp only [θ_level]; ring
    have hint_rhs : ∫ ξ, ((1 / 4 : ℝ) * (2 : ℝ) ^ (-α * (ℓ : ℝ)) + (1 / 8 : ℝ) *
        (2 : ℝ) ^ (-(β / 2) * (ℓ : ℝ)) * ξ 2) ∂uniformCubeMeasure =
        (1 / 4 : ℝ) * (2 : ℝ) ^ (-α * (ℓ : ℝ)) := by
      rw [integral_add (integrable_const _) ((integrable_coord_uniformCubeMeasure 2).const_mul _),
        integral_const, integral_const_mul, integral_coord_uniformCubeMeasure 2]; simp
    change |∫ ω, (fun ξ ↦ gHat_cube ℓ ξ - g_cube ξ) (ω ⟨0, 0⟩) ∂μ| ≤ _
    rw [infinitePi_eval_integral ⟨0, 0⟩ hint_diff.aestronglyMeasurable,
      integral_congr_ae hae_sub, hint_rhs, abs_of_nonneg (by positivity)]
    linarith [Real.rpow_nonneg zero_le_two (-α * (ℓ : ℝ))]
  have hV : ∀ ℓ, 0 < V ℓ ∧ V ℓ ≤ c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)) := fun ℓ ↦ by
    rcases ℓ with _ | k
    · exact witness_levelDiff_var_zero x₀ rfl (hmeas_θ_level 0) (hae_gHat_cube 0) (hmem_gHat_cube 0)
        (fun ξ ↦ ⟨freshwaterIntegralQoI_nonneg _, freshwaterIntegralQoI_le_two _⟩)
    · exact witness_levelDiff_var_succ (fun ℓ ξ ↦ by dsimp only [θ_level]; ring) hgHat_eq hβ k
  obtain ⟨c₄, hc₄_pos, hmlmc⟩ := stochasticHenry_mlmc_complexity hα hβ one_pos hc₂
    one_pos (by norm_num : 0 < 188) hαMin hintG hintGHat hmem hindep hmean hvar hB
    (fun ℓ ↦ (hV ℓ).2)
  exact ⟨Ω, inferInstance, μ, inferInstance, 1, c₂, 1, 188, g, gHat, Ydiff, V,
    hα, one_pos, hc₂, one_pos, by norm_num, hαMin, hintG, hintGHat, hmem, hindep, hmean, hvar,
    hB, hV, c₄, hc₄_pos, hmlmc⟩

private noncomputable def rademacherStepProb : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)
private lemma rademacher_memLp_linear (a b : ℝ) :
    MemLp (fun t : ℝ ↦ a * t + b) 2 rademacherStepProb :=
  (memLp_two_iff_integrable_sq
    (by fun_prop : Continuous fun t : ℝ ↦ a * t + b).aestronglyMeasurable).mpr
    (((integrable_dirac (by simp)).smul_measure (by norm_num)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by norm_num)))
private lemma integral_rademacherStepProb (f : ℝ → ℝ) :
    ∫ x, f x ∂rademacherStepProb = (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f (-1) := by
  have hi : ∀ y : ℝ, Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac y) :=
    fun y ↦ (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [rademacherStepProb, integral_add_measure (hi 1) (hi (-1)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]; norm_num
private lemma rademacher_linear_integral (a b : ℝ) :
    ∫ t : ℝ, a * t + b ∂rademacherStepProb = b := by
  have hprob_rad : IsProbabilityMeasure rademacherStepProb :=
    ⟨by simp [rademacherStepProb, ENNReal.inv_two_add_inv_two]⟩
  have hi : Integrable (fun t : ℝ ↦ a * t) rademacherStepProb :=
    (by simpa using (rademacher_memLp_linear a 0).integrable one_le_two)
  have hid : ∫ t : ℝ, t ∂rademacherStepProb = 0 := (by rw [integral_rademacherStepProb]; norm_num)
  rw [integral_add hi (integrable_const b), integral_const_mul, hid, mul_zero, zero_add,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
private lemma rademacher_linear_variance (a b : ℝ) :
    variance (fun t : ℝ ↦ a * t + b) rademacherStepProb = a ^ 2 := by
  have hprob_rad : IsProbabilityMeasure rademacherStepProb :=
    ⟨by simp [rademacherStepProb, ENNReal.inv_two_add_inv_two]⟩
  have hmem_id : MemLp (id : ℝ → ℝ) 2 rademacherStepProb :=
    (rademacher_memLp_linear 1 0).ae_eq (ae_of_all _ fun t ↦ by simp)
  have hvar_id : variance (id : ℝ → ℝ) rademacherStepProb = 1 := by
    rw [variance_eq_sub hmem_id]; simp only [Pi.pow_apply, id_eq, integral_rademacherStepProb]
    norm_num
  have hmeas1 : AEStronglyMeasurable (fun t : ℝ ↦ a * t) rademacherStepProb :=
    (measurable_const.mul measurable_id).aestronglyMeasurable
  rw [variance_add_const hmeas1 b]; change variance (fun t : ℝ ↦ a * id t) rademacherStepProb = _
  rw [variance_const_mul a (id : ℝ → ℝ) rademacherStepProb, hvar_id, mul_one]
private lemma henryLevelWork_lower_bound {c_work : ℝ} {r₀ : ℕ} (hc : 0 ≤ c_work) (ℓ : ℕ) :
    1024 * c_work * (r₀ : ℝ) * (2 : ℝ) ^ (3 * ℓ) ≤ henryLevelWork c_work r₀ ℓ := by
  have h_low : (1024 * 4 ^ ℓ : ℝ) ≤ (henryGridDofs ℓ : ℝ) :=
    (by exact_mod_cast (lower_bound_henryGridDofs ℓ).le)
  have hpow : (2 : ℝ) ^ (3 * ℓ) = (4 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ :=
    (by rw [pow_mul, show (2 : ℝ) ^ 3 = 4 * 2 by norm_num, mul_pow])
  rw [henryLevelWork_def, henryTimeSteps_def, hpow]; push_cast
  have h1 : c_work * (1024 * (4 : ℝ) ^ ℓ) * ((r₀ : ℝ) * (2 : ℝ) ^ ℓ) ≤
      c_work * (henryGridDofs ℓ : ℝ) * ((r₀ : ℝ) * (2 : ℝ) ^ ℓ) := by gcongr
  linarith
private lemma work_lower_bound_of_bias {c₄ ε : ℝ} {L : ℕ} (hε : 0 < ε) (hc₄ : 0 < c₄)
    (hc₄_ε : c₄ * ε ≤ 1) {m : ℕ → ℕ} (hm : ∀ ℓ ≤ L, 1 ≤ m ℓ)
    (hbias : ((2 : ℝ) ^ (-(L : ℝ))) ^ 2 < ε ^ 2) :
    c₄ * ε ^ (-(2 : ℝ)) <
      ProbabilityTheory.mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) (henryLevelWork 1 188) := by
  have h2L_lt : (2 : ℝ) ^ (-(L : ℝ)) < ε :=
    (by nlinarith [Real.rpow_pos_of_pos zero_lt_two (-(L : ℝ))])
  have hinv : ε⁻¹ < (2 : ℝ) ^ L := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at h2L_lt
    exact inv_lt_of_inv_lt₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ L) h2L_lt
  have h1 := henryLevelWork_lower_bound zero_le_one (r₀ := 188) L
  have hpow3 : (ε⁻¹) ^ 3 < (2 : ℝ) ^ (3 * L) :=
    (by rw [pow_mul']; exact pow_lt_pow_left₀ hinv (inv_nonneg.mpr hε.le) (by norm_num))
  have hmul := mul_lt_mul_of_pos_left hpow3 (by norm_num : (0 : ℝ) < 1024 * 188)
  have hrhs : (1024 * 188 : ℝ) * (2 : ℝ) ^ (3 * L) =
      1024 * 1 * ((188 : ℕ) : ℝ) * (2 : ℝ) ^ (3 * L) := by norm_num
  have hrpow_neg2 : ε ^ (-(2 : ℝ)) = (ε⁻¹) ^ 2 :=
    (by rw [Real.rpow_neg hε.le, show (2 : ℝ) = (2 : ℕ) by rfl, Real.rpow_natCast, inv_pow])
  have hle3 : c₄ * (ε⁻¹) ^ 2 ≤ (ε⁻¹) ^ 3 := by
    calc c₄ * (ε⁻¹) ^ 2 = (c₄ * ε) * (ε⁻¹) ^ 3 := by field_simp [hε.ne']
      _ ≤ 1 * (ε⁻¹) ^ 3 := mul_le_mul_of_nonneg_right hc₄_ε (by positivity)
      _ = (ε⁻¹) ^ 3 := one_mul _
  have hpos3 : 0 < (ε⁻¹) ^ 3 := pow_pos (inv_pos.mpr hε) 3
  have hterm_L : henryLevelWork 1 188 L ≤
      ProbabilityTheory.mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) (henryLevelWork 1 188) := by
    rw [ProbabilityTheory.mlmcTotalCost_apply]
    exact le_trans (le_mul_of_one_le_left
      (henryLevelWork_nonneg_and_le zero_le_one 188 L).1 (by exact_mod_cast hm L le_rfl))
      (single_le_sum (f := fun ℓ ↦ (m ℓ : ℝ) * henryLevelWork 1 188 ℓ) (fun ℓ _ ↦ mul_nonneg
        (Nat.cast_nonneg _) (henryLevelWork_nonneg_and_le zero_le_one 188 ℓ).1)
        (mem_range.mpr (Nat.lt_succ_self L)))
  rw [hrpow_neg2]; linarith

/-- **Space-time work exponent sharpness theorem**:
1. For every `c_work > 0` and `r₀ > 0`, the 2D adaptive space-time work `henryLevelWork c_work r₀ ℓ`
   grows as $\Theta(8^\ell) = \Theta(2^{3\ell})$ and cannot be bounded by $c_3 2^{(2 \cdot 1)\ell}$
   for any constant $c_3$.
2. On a genuine Rademacher infinite-product probability space with $\alpha = 1$, $\beta = 5/2 > 2$
   (satisfying $\alpha \ge \frac{1}{2}\min(\beta, 2)$), and $r_0 = 188, c_{\mathrm{work}} = 1$,
   no uniform constant $c_4 > 0$ achieves $\mathcal{O}(\varepsilon^{-2})$ total work across
   $\varepsilon \in (0, e^{-1})$, confirming that the `(d + 1)γ = 3` exponent in
   `stochasticHenry_mlmc_complexity` cannot be replaced by the spatial-only exponent `dγ = 2`. -/
theorem henryLevelWork_spacetime_exponent_sharp :
    (∀ {c_work : ℝ} {r₀ : ℕ}, 0 < c_work → 0 < r₀ → ¬ ∃ c₃ : ℝ, ∀ ℓ : ℕ,
        henryLevelWork c_work r₀ ℓ ≤ c₃ * (2 : ℝ) ^ ((2 : ℝ) * 1 * (ℓ : ℝ))) ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
      (g : Ω → ℝ) (gHat : ℕ → Ω → ℝ) (Ydiff : ℕ → ℕ → Ω → ℝ) (V : ℕ → ℝ),
      IsProbabilityMeasure μ ∧ Integrable g μ ∧ (∀ ℓ, Integrable (gHat ℓ) μ) ∧
      (∀ ℓ i, MemLp (Ydiff ℓ i) 2 μ) ∧
      Pairwise (fun p q : LevelSampleIdx ↦
        ProbabilityTheory.IndepFun (Ydiff p.1 p.2) (Ydiff q.1 q.2) μ) ∧
      (∀ ℓ i, ∫ ω, Ydiff ℓ i ω ∂μ = ∫ ω, ProbabilityTheory.mlmcLevelDiff gHat ℓ ω ∂μ) ∧
      (∀ ℓ i, ProbabilityTheory.variance (Ydiff ℓ i) μ = V ℓ) ∧
      (∀ ℓ, |∫ ω, (gHat ℓ ω - g ω) ∂μ| ≤ 1 * (2 : ℝ) ^ (-(1 : ℝ) * (ℓ : ℝ))) ∧
      (∀ ℓ, V ℓ ≤ 1 * (2 : ℝ) ^ (-(5 / 2 : ℝ) * (ℓ : ℝ))) ∧
      ¬ ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)), ∃ L : ℕ, ∃ m : ℕ → ℕ, (∀ ℓ ≤ L, 1 ≤ m ℓ) ∧
          ProbabilityTheory.meanSquaredError (mlmcFullEstimator L m Ydiff) (∫ ω, g ω ∂μ) μ < ε ^ 2 ∧
          ProbabilityTheory.mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ))
            (henryLevelWork 1 188) ≤ c₄ * ε ^ (-(2 : ℝ))) := by
  refine ⟨?_, ?_⟩
  · rintro c_work r₀ hc hr₀ ⟨c₃, hc₃⟩; have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := Nat.cast_pos.mpr hr₀
    obtain ⟨ℓ, hℓ⟩ := pow_unbounded_of_one_lt (c₃ / (1024 * c_work * (r₀ : ℝ))) one_lt_two
    have h1 := henryLevelWork_lower_bound (c_work := c_work) (r₀ := r₀) hc.le ℓ; have h2 := hc₃ ℓ
    rw [show (2 : ℝ) ^ ((2 : ℝ) * 1 * (ℓ : ℝ)) = (2 : ℝ) ^ (2 * ℓ) from
      by rw [← Real.rpow_natCast]; congr 1; push_cast; ring] at h2
    have hpow3 : (2 : ℝ) ^ (3 * ℓ) = (2 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ ℓ :=
      (by rw [← pow_add]; congr 1; omega)
    have hlt_mul : c₃ < (1024 * c_work * (r₀ : ℝ)) * (2 : ℝ) ^ ℓ :=
      (by rwa [div_lt_iff₀' (by positivity)] at hℓ)
    have hlt_full : c₃ * (2 : ℝ) ^ (2 * ℓ) < 1024 * c_work * (r₀ : ℝ) * (2 : ℝ) ^ (3 * ℓ) :=
      (by rw [hpow3]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (2 * ℓ)])
    linarith
  · have hprob_rad : IsProbabilityMeasure rademacherStepProb :=
      ⟨by simp [rademacherStepProb, ENNReal.inv_two_add_inv_two]⟩
    let Ω : Type := LevelSampleIdx → ℝ
    let μ : Measure Ω := Measure.infinitePi (fun _p : LevelSampleIdx ↦ rademacherStepProb)
    let g : Ω → ℝ := fun _ ↦ 0; let gHat : ℕ → Ω → ℝ := fun ℓ _ ↦ (2 : ℝ) ^ (-(ℓ : ℝ))
    let f_rad : ℕ → ℝ → ℝ := fun ℓ t ↦ (2 : ℝ) ^ (-(5 / 4 : ℝ) * (ℓ : ℝ)) * t +
      (if ℓ = 0 then 1 else (2 : ℝ) ^ (-(ℓ : ℝ)) - (2 : ℝ) ^ (-((ℓ - 1 : ℕ) : ℝ)))
    obtain ⟨hmem, hindep, hmean_rad, hvar_rad⟩ :=
      infinitePi_mlmc_indep f_rad (fun ℓ ↦ rademacher_memLp_linear _ _)
    let Ydiff : ℕ → ℕ → Ω → ℝ := fun ℓ i ω ↦ f_rad ℓ (ω ⟨ℓ, i⟩)
    let V : ℕ → ℝ := fun ℓ ↦ variance (f_rad ℓ) rademacherStepProb
    have hmean : ∀ ℓ i, ∫ ω, Ydiff ℓ i ω ∂μ = ∫ ω, mlmcLevelDiff gHat ℓ ω ∂μ := fun ℓ i ↦ by
      rw [hmean_rad ℓ i, rademacher_linear_integral]; rcases ℓ with _ | k
      · simp [mlmcLevelDiff_zero, gHat]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_one_sub_one,
          mlmcLevelDiff_succ, gHat, integral_const, probReal_univ, smul_eq_mul]; ring
    have hB : ∀ ℓ, |∫ ω, (gHat ℓ ω - g ω) ∂μ| ≤ 1 * (2 : ℝ) ^ (-(1 : ℝ) * (ℓ : ℝ)) := fun ℓ ↦ by
      simp only [gHat, g, sub_zero, integral_const, probReal_univ, smul_eq_mul, one_mul, neg_mul]
      rw [abs_of_nonneg (Real.rpow_nonneg zero_le_two _)]
    have hV : ∀ ℓ, V ℓ ≤ 1 * (2 : ℝ) ^ (-(5 / 2 : ℝ) * (ℓ : ℝ)) := fun ℓ ↦ by
      dsimp only [V, f_rad]; rw [rademacher_linear_variance, one_mul,
        ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two,
        show (-(5 / 4 : ℝ) * (ℓ : ℝ)) * ((2 : ℕ) : ℝ) = -(5 / 2 : ℝ) * (ℓ : ℝ) by ring]
    refine ⟨Ω, inferInstance, μ, g, gHat, Ydiff, V, inferInstance, integrable_const 0,
      fun ℓ ↦ integrable_const _, hmem, hindep, hmean, hvar_rad, hB, hV, ?_⟩
    rintro ⟨c₄, hc₄_pos, hfor⟩; let ε : ℝ := min (Real.exp (-2)) (1 / c₄)
    have hε_pos : 0 < ε := lt_min (Real.exp_pos (-2)) (one_div_pos.mpr hc₄_pos)
    have hε_lt_exp : ε < Real.exp (-1) :=
      lt_of_le_of_lt (min_le_left _ _) (Real.exp_lt_exp.mpr (by norm_num))
    obtain ⟨L, m, hm, hmse, hcost⟩ := hfor ε ⟨hε_pos, hε_lt_exp⟩
    have hmse_eq := meanSquaredError_mlmcFullEstimator_eq L (m := m) g (fun ℓ _ i _ ↦ hmem ℓ i)
    have hint_est : ∫ ω, mlmcFullEstimator L m Ydiff ω ∂μ = (2 : ℝ) ^ (-(L : ℝ)) := by
      rw [integral_mlmcFullEstimator_eq L hm (fun ℓ _ ↦ integrable_const _)
        (fun ℓ _ i _ ↦ MemLp.integrable one_le_two (hmem ℓ i)) (fun ℓ _ i _ ↦ hmean ℓ i)]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hbias_sq : ((2 : ℝ) ^ (-(L : ℝ))) ^ 2 < ε ^ 2 := by
      have hvar_nn := variance_nonneg (mlmcFullEstimator L m Ydiff) μ
      have hint_g0 : ∫ ω, g ω ∂μ = 0 := (by simp only [g, integral_const, smul_zero])
      rw [hmse_eq, hint_est, hint_g0, sub_zero] at hmse; linarith
    linarith [work_lower_bound_of_bias hε_pos hc₄_pos
      ((le_div_iff₀' hc₄_pos).mp (min_le_right _ _)) hm hbias_sq]

end ThresholdHittingAndMLMC

end Papers.arxiv_2302_07804

end
