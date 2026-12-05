module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gladwin James V., Thomas Xavier, Nicy
   Sebastian, "Stress-strength reliability estimation for type-1 pathway generated exponential
   distribution with applications to AIDS incubation time", arXiv:2303.05060 (v1),
   https://arxiv.org/abs/2303.05060v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.HazardAging
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import TauCeti.Probability.Density

import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Type-1 Pathway Generated Exponential (PGE-1) Distribution

Defines Mathai's scalar pathway densities, the Mathai--Princy pathway-generated family of
densities, and the Type-1 Pathway Generated Exponential ($\mathrm{PGE\text{-}1}$) distribution
with parameters $(a, \delta, \lambda, \eta, q)$, together with its cumulative distribution
function, survival function, hazard rate function, canonical probability measure on `ℝ`, and
exponential-distribution reductions.

## Main declarations

- `Papers.arxiv_2303_05060.pathwayPdf1`, `pathwayPdf2`, `pathwayPdf3`: scalar pathway density
  functions for $q < 1$, $q > 1$, and $q \to 1$, with limiting reductions
  `tendsto_pathwayPdf1_nhdsWithin_Iio_one` and `tendsto_pathwayPdf2_nhdsWithin_Ioi_one`.
- `Papers.arxiv_2303_05060.pathwayGenPdf1`, `pathwayGenPdf2`, `pathwayGenPdf3`: pathway-generated
  densities from a continuous baseline distribution $(G, g)$.
- `Papers.arxiv_2303_05060.pge1UpperBound`, `pge1Pdf`, `pge1Cdf`, `pge1Survival`,
  `pge1Hazard`: right-truncated support endpoint and distribution functions of
  $\mathrm{PGE\text{-}1}(a, \delta, \lambda, \eta, q)$.
- `Papers.arxiv_2303_05060.pge1Measure`, `isProbabilityMeasure_pge1Measure`: canonical
  Lebesgue-density probability measure on `ℝ` realizing the distribution, with
  `cdf_pge1Measure_eq`, `survivalFun_pge1Measure_eq`, and `hazardRate_pge1Measure_eq`.
- `Papers.arxiv_2303_05060.pge1_exp_reduction_density` and
  `Papers.arxiv_2303_05060.pge1Hazard_const_special`: exponential specialization at $\delta = 1$,
  $a(1-q) = 1$, and constant hazard rate $(2\eta + 1)\lambda$ at $\delta = 1, a = 2, q = 1/2$.

## Source correspondence

Compiled from `TPE.tex` (`arXiv:2303.05060v1`):
- Equations `\label{p2.1}`, `\label{p2.3}` (Section 1): `pathwayPdf1`,
  `pathwayPdf2`, `pathwayPdf3`, `tendsto_pathwayPdf1_nhdsWithin_Iio_one`,
  `tendsto_pathwayPdf2_nhdsWithin_Ioi_one`.
- Definition `\label{p.1,p.2,p.3}` (Section 1): `pathwayGenPdf1`, `pathwayGenPdf2`,
  `pathwayGenPdf3`.
- Definition `\label{pe.4,pe.1}` (Section 2): `pge1UpperBound`, `pge1Cdf`, `pge1Pdf`,
  `pge1Measure`, `isProbabilityMeasure_pge1Measure`, `pge1_exp_reduction_density`.
- Equations `\label{Surv}` and `\label{H}` (Section 2): `pge1Survival`, `pge1Hazard`,
  `pge1Hazard_eq_pdf_div_survival`, `hazardRate_pge1Measure_eq`, `pge1Hazard_const_special`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2303_05060

/-! ### Pathway model and pathway-generated density families -/

/-- Type-1 scalar pathway probability density (`q < 1`) on `{x > 0 | 1 - a*(1 - q)*x^δ > 0}`,
extended by `0` outside its support. -/
noncomputable def pathwayPdf1 (a δ η q x : ℝ) : ℝ :=
  if 0 < x ∧ 0 < 1 - a * (1 - q) * x ^ δ then
    a * δ * (η + 1 - q) * x ^ (δ - 1) * (1 - a * (1 - q) * x ^ δ) ^ (η / (1 - q))
  else 0

/-- Definitional unfolding of `pathwayPdf1`. -/
theorem pathwayPdf1_def (a δ η q : ℝ) :
    pathwayPdf1 a δ η q = fun x ↦
      if 0 < x ∧ 0 < 1 - a * (1 - q) * x ^ δ then
        a * δ * (η + 1 - q) * x ^ (δ - 1) * (1 - a * (1 - q) * x ^ δ) ^ (η / (1 - q))
      else 0 := by rfl

/-- Evaluation formula for `pathwayPdf1`. -/
@[simp]
theorem pathwayPdf1_apply (a δ η q x : ℝ) :
    pathwayPdf1 a δ η q x =
      if 0 < x ∧ 0 < 1 - a * (1 - q) * x ^ δ then
        a * δ * (η + 1 - q) * x ^ (δ - 1) * (1 - a * (1 - q) * x ^ δ) ^ (η / (1 - q))
      else 0 := by rfl

/-- Type-2 scalar pathway probability density (`q > 1`) on `{x > 0 | 1 + a*(q - 1)*x^δ > 0}`,
extended by `0` outside its support. -/
noncomputable def pathwayPdf2 (a δ η q x : ℝ) : ℝ :=
  if 0 < x ∧ 0 < 1 + a * (q - 1) * x ^ δ then
    a * δ * (η + 1 - q) * x ^ (δ - 1) * (1 + a * (q - 1) * x ^ δ) ^ (-η / (q - 1))
  else 0

/-- Definitional unfolding of `pathwayPdf2`. -/
theorem pathwayPdf2_def (a δ η q : ℝ) :
    pathwayPdf2 a δ η q = fun x ↦
      if 0 < x ∧ 0 < 1 + a * (q - 1) * x ^ δ then
        a * δ * (η + 1 - q) * x ^ (δ - 1) * (1 + a * (q - 1) * x ^ δ) ^ (-η / (q - 1))
      else 0 := by rfl

/-- Evaluation formula for `pathwayPdf2`. -/
@[simp]
theorem pathwayPdf2_apply (a δ η q x : ℝ) :
    pathwayPdf2 a δ η q x =
      if 0 < x ∧ 0 < 1 + a * (q - 1) * x ^ δ then
        a * δ * (η + 1 - q) * x ^ (δ - 1) * (1 + a * (q - 1) * x ^ δ) ^ (-η / (q - 1))
      else 0 := by rfl

/-- Limiting generalized-gamma pathway density (`q → 1`) on `{x > 0}`, extended by `0` outside. -/
noncomputable def pathwayPdf3 (a δ η x : ℝ) : ℝ :=
  if 0 < x then a * δ * η * x ^ (δ - 1) * Real.exp (-a * η * x ^ δ) else 0

/-- Definitional unfolding of `pathwayPdf3`. -/
theorem pathwayPdf3_def (a δ η : ℝ) :
    pathwayPdf3 a δ η = fun x ↦
      if 0 < x then a * δ * η * x ^ (δ - 1) * Real.exp (-a * η * x ^ δ) else 0 := by rfl

/-- Evaluation formula for `pathwayPdf3`. -/
@[simp]
theorem pathwayPdf3_apply (a δ η x : ℝ) :
    pathwayPdf3 a δ η x =
      if 0 < x then a * δ * η * x ^ (δ - 1) * Real.exp (-a * η * x ^ δ) else 0 := by rfl

private lemma tendsto_rpow_one_sub_mul_Iio_one {c η : ℝ} (hc : 0 < c) :
    Tendsto (fun q : ℝ ↦ (1 - c * (1 - q)) ^ (η / (1 - q))) (𝓝[<] 1)
      (𝓝 (Real.exp (-c * η))) := by
  have h1 : Tendsto (fun q : ℝ ↦ 1 - q) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have : Tendsto (fun q : ℝ ↦ 1 - q) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact sub_pos.mpr hq
  have h2 : Tendsto (fun u : ℝ ↦ (1 - c * u) ^ (η / u)) (𝓝[>] 0) (𝓝 (Real.exp (-c * η))) := by
    have hlog_deriv : HasDerivAt (fun u : ℝ ↦ Real.log (1 - c * u)) (-c) 0 := by
      have hd : HasDerivAt (fun u : ℝ ↦ 1 - c * u) (-(c * 1)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_mul c).const_sub 1
      have h10 : (1 - c * (0 : ℝ)) ≠ 0 := by norm_num
      simpa using hd.log h10
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun x hx ↦ ne_of_gt hx
    have hslope : Tendsto (fun u : ℝ ↦ Real.log (1 - c * u) / u) (𝓝[>] 0) (𝓝 (-c)) := by
      have h0 := hlog_deriv.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hsub)
      refine h0.congr fun u ↦ ?_
      simp [div_eq_mul_inv, mul_comm]
    have hexp_arg : Tendsto (fun u : ℝ ↦ η / u * Real.log (1 - c * u)) (𝓝[>] 0)
        (𝓝 (-c * η)) := by
      have hmul : Tendsto (fun u : ℝ ↦ η * (Real.log (1 - c * u) / u)) (𝓝[>] 0) (𝓝 (η * -c)) :=
        hslope.const_mul η
      have h_eq : η * -c = -c * η := by ring
      rw [h_eq] at hmul
      exact hmul.congr fun u ↦ by ring
    have hexp := (Real.continuous_exp.tendsto (-c * η)).comp hexp_arg
    refine hexp.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hc)] with u hu
    have hcu : 0 < 1 - c * u := by
      have hmul : c * u < c * c⁻¹ := mul_lt_mul_of_pos_left hu.2 hc
      rw [mul_inv_cancel₀ hc.ne'] at hmul
      linarith
    rw [Function.comp_apply, Real.rpow_def_of_pos hcu]
    congr 1
    ring
  exact h2.comp h1

private lemma tendsto_rpow_one_add_mul_Ioi_one {c η : ℝ} (hc : 0 < c) :
    Tendsto (fun q : ℝ ↦ (1 + c * (q - 1)) ^ (-η / (q - 1))) (𝓝[>] 1)
      (𝓝 (Real.exp (-c * η))) := by
  have h1 : Tendsto (fun q : ℝ ↦ q - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have : Tendsto (fun q : ℝ ↦ q - 1) (𝓝 1) (𝓝 (1 - 1)) := tendsto_id.sub tendsto_const_nhds
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact sub_pos.mpr hq
  have h2 : Tendsto (fun u : ℝ ↦ (1 + c * u) ^ (-η / u)) (𝓝[>] 0) (𝓝 (Real.exp (-c * η))) := by
    have hlog_deriv : HasDerivAt (fun u : ℝ ↦ Real.log (1 + c * u)) c 0 := by
      have hd : HasDerivAt (fun u : ℝ ↦ 1 + c * u) (c * 1) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add 1
      have h10 : (1 + c * (0 : ℝ)) ≠ 0 := by norm_num
      simpa using hd.log h10
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun x hx ↦ ne_of_gt hx
    have hslope : Tendsto (fun u : ℝ ↦ Real.log (1 + c * u) / u) (𝓝[>] 0) (𝓝 c) := by
      have h0 := hlog_deriv.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hsub)
      refine h0.congr fun u ↦ ?_
      simp [div_eq_mul_inv, mul_comm]
    have hexp_arg : Tendsto (fun u : ℝ ↦ -η / u * Real.log (1 + c * u)) (𝓝[>] 0)
        (𝓝 (-c * η)) := by
      have hmul : Tendsto (fun u : ℝ ↦ -η * (Real.log (1 + c * u) / u)) (𝓝[>] 0) (𝓝 (-η * c)) :=
        hslope.const_mul (-η)
      have h_eq : -η * c = -c * η := by ring
      rw [h_eq] at hmul
      exact hmul.congr fun u ↦ by ring
    have hexp := (Real.continuous_exp.tendsto (-c * η)).comp hexp_arg
    refine hexp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    have hcu : 0 < 1 + c * u := by positivity
    rw [Function.comp_apply, Real.rpow_def_of_pos hcu]
    congr 1
    ring
  exact h2.comp h1

/-- As `q → 1⁻`, the type-1 scalar pathway density `pathwayPdf1` converges pointwise to
`pathwayPdf3`. -/
theorem tendsto_pathwayPdf1_nhdsWithin_Iio_one {a δ η x : ℝ}
    (ha : 0 < a) (hx : 0 < x) :
    Tendsto (fun q : ℝ ↦ pathwayPdf1 a δ η q x) (𝓝[<] 1) (𝓝 (pathwayPdf3 a δ η x)) := by
  have hc : 0 < a * x ^ δ := mul_pos ha (Real.rpow_pos_of_pos hx δ)
  have hpow := tendsto_rpow_one_sub_mul_Iio_one (c := a * x ^ δ) (η := η) hc
  have hcont : Continuous (fun q : ℝ ↦ a * δ * (η + 1 - q) * x ^ (δ - 1)) := by fun_prop
  have hpref : Tendsto (fun q : ℝ ↦ a * δ * (η + 1 - q) * x ^ (δ - 1)) (𝓝[<] 1)
      (𝓝 (a * δ * η * x ^ (δ - 1))) := by
    simpa [add_sub_cancel_right] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hprod := hpref.mul hpow
  have h_target : pathwayPdf3 a δ η x =
      a * δ * η * x ^ (δ - 1) * Real.exp (-(a * x ^ δ) * η) := by
    rw [pathwayPdf3_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    congr 2
    ring
  rw [h_target]
  refine hprod.congr' ?_
  have hmem : Set.Ioo (1 - (a * x ^ δ)⁻¹) 1 ∈ 𝓝[<] (1 : ℝ) :=
    Ioo_mem_nhdsLT (sub_lt_self 1 (inv_pos.mpr hc))
  filter_upwards [hmem] with q hq
  have hpos : 0 < 1 - a * (1 - q) * x ^ δ := by
    have h1q : 1 - q < (a * x ^ δ)⁻¹ := by linarith [hq.1]
    have hmul : (a * x ^ δ) * (1 - q) < (a * x ^ δ) * (a * x ^ δ)⁻¹ :=
      mul_lt_mul_of_pos_left h1q hc
    rw [mul_inv_cancel₀ hc.ne'] at hmul
    linarith [show a * (1 - q) * x ^ δ = (a * x ^ δ) * (1 - q) by ring]
  rw [pathwayPdf1_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, hpos⟩ h]
  congr 1
  congr 1
  ring

/-- As `q → 1⁺`, the type-2 scalar pathway density `pathwayPdf2` converges pointwise to
`pathwayPdf3`. -/
theorem tendsto_pathwayPdf2_nhdsWithin_Ioi_one {a δ η x : ℝ}
    (ha : 0 < a) (hx : 0 < x) :
    Tendsto (fun q : ℝ ↦ pathwayPdf2 a δ η q x) (𝓝[>] 1) (𝓝 (pathwayPdf3 a δ η x)) := by
  have hc : 0 < a * x ^ δ := mul_pos ha (Real.rpow_pos_of_pos hx δ)
  have hpow := tendsto_rpow_one_add_mul_Ioi_one (c := a * x ^ δ) (η := η) hc
  have hcont : Continuous (fun q : ℝ ↦ a * δ * (η + 1 - q) * x ^ (δ - 1)) := by fun_prop
  have hpref : Tendsto (fun q : ℝ ↦ a * δ * (η + 1 - q) * x ^ (δ - 1)) (𝓝[>] 1)
      (𝓝 (a * δ * η * x ^ (δ - 1))) := by
    simpa [add_sub_cancel_right] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hprod := hpref.mul hpow
  have h_target : pathwayPdf3 a δ η x =
      a * δ * η * x ^ (δ - 1) * Real.exp (-(a * x ^ δ) * η) := by
    rw [pathwayPdf3_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    congr 2
    ring
  rw [h_target]
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q (hq : 1 < q)
  have hpos : 0 < 1 + a * (q - 1) * x ^ δ := by
    have : 0 < a * (q - 1) * x ^ δ := mul_pos (mul_pos ha (sub_pos.mpr hq))
      (Real.rpow_pos_of_pos hx δ)
    linarith
  rw [pathwayPdf2_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, hpos⟩ h]
  congr 1
  congr 1
  ring

/-- Type-1 pathway-generated density (`q < 1`) generated from a continuous distribution with
cumulative distribution function `G` and density `g`. -/
noncomputable def pathwayGenPdf1 (G g : ℝ → ℝ) (a δ η q y : ℝ) : ℝ :=
  if 0 < G y ∧ 0 < 1 - a * (1 - q) * G y ^ δ then
    (η + 1 - q) * a * δ * g y * G y ^ (δ - 1) * (1 - a * (1 - q) * G y ^ δ) ^ (η / (1 - q))
  else 0

/-- Definitional unfolding of `pathwayGenPdf1`. -/
theorem pathwayGenPdf1_def (G g : ℝ → ℝ) (a δ η q : ℝ) :
    pathwayGenPdf1 G g a δ η q = fun y ↦
      if 0 < G y ∧ 0 < 1 - a * (1 - q) * G y ^ δ then
        (η + 1 - q) * a * δ * g y * G y ^ (δ - 1) * (1 - a * (1 - q) * G y ^ δ) ^ (η / (1 - q))
      else 0 := by rfl

/-- Evaluation formula for `pathwayGenPdf1`. -/
@[simp]
theorem pathwayGenPdf1_apply (G g : ℝ → ℝ) (a δ η q y : ℝ) :
    pathwayGenPdf1 G g a δ η q y =
      if 0 < G y ∧ 0 < 1 - a * (1 - q) * G y ^ δ then
        (η + 1 - q) * a * δ * g y * G y ^ (δ - 1) * (1 - a * (1 - q) * G y ^ δ) ^ (η / (1 - q))
      else 0 := by rfl

/-- Type-2 pathway-generated density (`q > 1`) generated from `(G, g)`. -/
noncomputable def pathwayGenPdf2 (G g : ℝ → ℝ) (a δ η q y : ℝ) : ℝ :=
  if 0 < G y ∧ 0 < 1 + a * (q - 1) * G y ^ δ then
    (η + 1 - q) * a * δ * g y * G y ^ (δ - 1) * (1 + a * (q - 1) * G y ^ δ) ^ (-η / (q - 1))
  else 0

/-- Evaluation formula for `pathwayGenPdf2`. -/
@[simp]
theorem pathwayGenPdf2_apply (G g : ℝ → ℝ) (a δ η q y : ℝ) :
    pathwayGenPdf2 G g a δ η q y =
      if 0 < G y ∧ 0 < 1 + a * (q - 1) * G y ^ δ then
        (η + 1 - q) * a * δ * g y * G y ^ (δ - 1) * (1 + a * (q - 1) * G y ^ δ) ^ (-η / (q - 1))
      else 0 := by rfl

/-- Limiting (`q → 1`) pathway-generated density generated from `(G, g)`. -/
noncomputable def pathwayGenPdf3 (G g : ℝ → ℝ) (a δ η y : ℝ) : ℝ :=
  if 0 < G y then η * a * δ * g y * G y ^ (δ - 1) * Real.exp (-a * η * G y ^ δ) else 0

/-- Evaluation formula for `pathwayGenPdf3`. -/
@[simp]
theorem pathwayGenPdf3_apply (G g : ℝ → ℝ) (a δ η y : ℝ) :
    pathwayGenPdf3 G g a δ η y =
      if 0 < G y then η * a * δ * g y * G y ^ (δ - 1) * Real.exp (-a * η * G y ^ δ) else 0 := by
  rfl

/-! ### Type-1 Pathway Generated Exponential (PGE-1) distribution -/

/-- Upper support endpoint `b = -(1 / lam) * log (1 - (a * (1 - q)) ^ (-(1 / δ)))` of the
right-truncated `PGE-1(a, δ, lam, η, q)` distribution. -/
noncomputable def pge1UpperBound (a δ lam q : ℝ) : ℝ :=
  -(1 / lam) * Real.log (1 - (a * (1 - q)) ^ (-(1 / δ)))

/-- Definitional unfolding of `pge1UpperBound`. -/
theorem pge1UpperBound_def (a δ lam q : ℝ) :
    pge1UpperBound a δ lam q = -(1 / lam) * Real.log (1 - (a * (1 - q)) ^ (-(1 / δ))) := by rfl

/-- For positive `a`, `q < 1`, and `δ > 0`, the truncation condition
`(a * (1 - q)) ^ (-(1 / δ)) < 1` is equivalent to `1 < a * (1 - q)`. -/
theorem rpow_neg_inv_lt_one_iff {a δ q : ℝ} (ha : 0 < a) (hq : q < 1) (hδ : 0 < δ) :
    (a * (1 - q)) ^ (-(1 / δ)) < 1 ↔ 1 < a * (1 - q) := by
  have haq : 0 < a * (1 - q) := mul_pos ha (sub_pos.mpr hq)
  rw [Real.rpow_neg haq.le, inv_lt_one_iff₀]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Real.one_lt_rpow h (one_div_pos.mpr hδ))⟩
  rcases h with hle | hgt
  · exact absurd (Real.rpow_pos_of_pos haq (1 / δ)) (not_lt.mpr hle)
  · by_contra hle
    push Not at hle
    exact not_lt.mpr (Real.rpow_le_one haq.le hle (one_div_nonneg.mpr hδ.le)) hgt

/-- Positivity of the right-truncation endpoint `pge1UpperBound a δ lam q` on the valid
parameter region. -/
theorem pge1UpperBound_pos {a q : ℝ} (δ : ℝ) {lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1) :
    0 < pge1UpperBound a δ lam q := by
  have haq : 0 < a * (1 - q) := mul_pos ha (sub_pos.mpr hq)
  have hrpos : 0 < (a * (1 - q)) ^ (-(1 / δ)) := Real.rpow_pos_of_pos haq _
  have h1m : 0 < 1 - (a * (1 - q)) ^ (-(1 / δ)) := sub_pos.mpr htrunc
  have h1mlt : 1 - (a * (1 - q)) ^ (-(1 / δ)) < 1 := by linarith
  have hlog : Real.log (1 - (a * (1 - q)) ^ (-(1 / δ))) < 0 := Real.log_neg h1m h1mlt
  rw [pge1UpperBound_def]
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (one_div_pos.mpr hlam)) hlog

/-- For `x ∈ (0, pge1UpperBound a δ lam q)`, the base term
`1 - a * (1 - q) * (1 - exp (-lam * x)) ^ δ` lies strictly inside `(0, 1)`. -/
theorem pge1Base_pos_and_lt_one {a δ lam q x : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam)
    (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx0 : 0 < x) (hxb : x < pge1UpperBound a δ lam q) :
    0 < 1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ ∧
      1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ < 1 := by
  have haq : 0 < a * (1 - q) := mul_pos ha (sub_pos.mpr hq)
  have hu_pos : 0 < 1 - Real.exp (-lam * x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hpow_pos : 0 < a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ :=
    mul_pos haq (Real.rpow_pos_of_pos hu_pos δ)
  refine ⟨?_, by linarith⟩
  have h1m : 0 < 1 - (a * (1 - q)) ^ (-(1 / δ)) := sub_pos.mpr htrunc
  have hneg_lx : Real.log (1 - (a * (1 - q)) ^ (-(1 / δ))) < -lam * x := by
    rw [pge1UpperBound_def] at hxb
    have h1 : x * lam < -(1 / lam) * Real.log (1 - (a * (1 - q)) ^ (-(1 / δ))) * lam :=
      mul_lt_mul_of_pos_right hxb hlam
    have h2 : -(1 / lam) * Real.log (1 - (a * (1 - q)) ^ (-(1 / δ))) * lam =
        -Real.log (1 - (a * (1 - q)) ^ (-(1 / δ))) := by
      field_simp [hlam.ne']
    linarith
  have hexp_gt : 1 - (a * (1 - q)) ^ (-(1 / δ)) < Real.exp (-lam * x) := by
    calc 1 - (a * (1 - q)) ^ (-(1 / δ))
        = Real.exp (Real.log (1 - (a * (1 - q)) ^ (-(1 / δ)))) := (Real.exp_log h1m).symm
      _ < Real.exp (-lam * x) := Real.exp_lt_exp.mpr hneg_lx
  have hu_lt : 1 - Real.exp (-lam * x) < (a * (1 - q)) ^ (-(1 / δ)) := by linarith
  have hpow_lt : (1 - Real.exp (-lam * x)) ^ δ < ((a * (1 - q)) ^ (-(1 / δ))) ^ δ :=
    Real.rpow_lt_rpow hu_pos.le hu_lt hδ
  rw [← Real.rpow_mul haq.le, show -(1 / δ) * δ = -1 by field_simp [hδ.ne'],
    Real.rpow_neg_one] at hpow_lt
  have hprod_lt : a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ < 1 := by
    calc a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ
        < a * (1 - q) * (a * (1 - q))⁻¹ := mul_lt_mul_of_pos_left hpow_lt haq
      _ = 1 := mul_inv_cancel₀ haq.ne'
  linarith

/-- Probability density function of the `PGE-1(a, δ, lam, η, q)` distribution on
`(0, pge1UpperBound a δ lam q)`, extended by `0` outside its support. -/
noncomputable def pge1Pdf (a δ lam η q x : ℝ) : ℝ :=
  if 0 < x ∧ x < pge1UpperBound a δ lam q then
    (η + 1 - q) * a * δ * lam * Real.exp (-lam * x) * (1 - Real.exp (-lam * x)) ^ (δ - 1) *
      (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ (η / (1 - q))
  else 0

/-- Definitional unfolding of `pge1Pdf`. -/
theorem pge1Pdf_def (a δ lam η q : ℝ) :
    pge1Pdf a δ lam η q = fun x ↦
      if 0 < x ∧ x < pge1UpperBound a δ lam q then
        (η + 1 - q) * a * δ * lam * Real.exp (-lam * x) * (1 - Real.exp (-lam * x)) ^ (δ - 1) *
          (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ (η / (1 - q))
      else 0 := by rfl

/-- Evaluation formula for `pge1Pdf`. -/
@[simp]
theorem pge1Pdf_apply (a δ lam η q x : ℝ) :
    pge1Pdf a δ lam η q x =
      if 0 < x ∧ x < pge1UpperBound a δ lam q then
        (η + 1 - q) * a * δ * lam * Real.exp (-lam * x) * (1 - Real.exp (-lam * x)) ^ (δ - 1) *
          (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ (η / (1 - q))
      else 0 := by rfl

/-- Specializing `pathwayGenPdf1` to the exponential baseline `G(x) = 1 - exp (-lam * x)` with
density `g(x) = lam * exp (-lam * x)` yields `pge1Pdf` on `(0, pge1UpperBound a δ lam q)`. -/
theorem pathwayGenPdf1_exp_eq_pge1Pdf {a δ lam η q x : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hlam : 0 < lam) (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx0 : 0 < x) (hxb : x < pge1UpperBound a δ lam q) :
    pathwayGenPdf1 (fun t ↦ 1 - Real.exp (-lam * t)) (fun t ↦ lam * Real.exp (-lam * t))
      a δ η q x = pge1Pdf a δ lam η q x := by
  have hu : 0 < 1 - Real.exp (-lam * x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hbase := (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc hx0 hxb).1
  rw [pathwayGenPdf1_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hu, hbase⟩ h,
    pge1Pdf_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx0, hxb⟩ h]
  ring

/-- Cumulative distribution function of `PGE-1(a, δ, lam, η, q)` on `ℝ`. -/
noncomputable def pge1Cdf (a δ lam η q x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if x < pge1UpperBound a δ lam q then
    1 - (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ (η / (1 - q) + 1)
  else 1

/-- Definitional unfolding of `pge1Cdf`. -/
theorem pge1Cdf_def (a δ lam η q : ℝ) :
    pge1Cdf a δ lam η q = fun x ↦
      if x ≤ 0 then 0
      else if x < pge1UpperBound a δ lam q then
        1 - (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ (η / (1 - q) + 1)
      else 1 := by rfl

/-- Evaluation formula for `pge1Cdf`. -/
@[simp]
theorem pge1Cdf_apply (a δ lam η q x : ℝ) :
    pge1Cdf a δ lam η q x =
      if x ≤ 0 then 0
      else if x < pge1UpperBound a δ lam q then
        1 - (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ (η / (1 - q) + 1)
      else 1 := by rfl

/-- Survival function `S(x) = 1 - F(x)` of `PGE-1(a, δ, lam, η, q)` on `ℝ`. -/
noncomputable def pge1Survival (a δ lam η q x : ℝ) : ℝ :=
  if x ≤ 0 then 1
  else if x < pge1UpperBound a δ lam q then
    (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ (η / (1 - q) + 1)
  else 0

/-- Evaluation formula for `pge1Survival`. -/
@[simp]
theorem pge1Survival_apply (a δ lam η q x : ℝ) :
    pge1Survival a δ lam η q x =
      if x ≤ 0 then 1
      else if x < pge1UpperBound a δ lam q then
        (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ (η / (1 - q) + 1)
      else 0 := by rfl

/-- `pge1Survival` equals `1 - pge1Cdf` everywhere on `ℝ`. -/
theorem pge1Survival_eq_one_sub_pge1Cdf (a δ lam η q x : ℝ) :
    pge1Survival a δ lam η q x = 1 - pge1Cdf a δ lam η q x := by
  rw [pge1Survival_apply, pge1Cdf_apply]
  split_ifs <;> ring

/-- Hazard rate function `h(x) = f(x) / S(x)` of `PGE-1(a, δ, lam, η, q)` on its support. -/
noncomputable def pge1Hazard (a δ lam η q x : ℝ) : ℝ :=
  if 0 < x ∧ x < pge1UpperBound a δ lam q then
    ((η + 1 - q) * a * δ * lam * Real.exp (-lam * x) * (1 - Real.exp (-lam * x)) ^ (δ - 1)) /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ)
  else 0

/-- Evaluation formula for `pge1Hazard`. -/
@[simp]
theorem pge1Hazard_apply (a δ lam η q x : ℝ) :
    pge1Hazard a δ lam η q x =
      if 0 < x ∧ x < pge1UpperBound a δ lam q then
        ((η + 1 - q) * a * δ * lam * Real.exp (-lam * x) * (1 - Real.exp (-lam * x)) ^ (δ - 1)) /
          (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ)
      else 0 := by rfl

/-- On `(0, pge1UpperBound a δ lam q)`, `pge1Hazard` equals `pge1Pdf / pge1Survival`. -/
theorem pge1Hazard_eq_pdf_div_survival {a δ lam η q x : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hlam : 0 < lam) (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx0 : 0 < x) (hxb : x < pge1UpperBound a δ lam q) :
    pge1Hazard a δ lam η q x = pge1Pdf a δ lam η q x / pge1Survival a δ lam η q x := by
  have hbase := (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc hx0 hxb).1
  rw [pge1Hazard_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx0, hxb⟩ h,
    pge1Pdf_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx0, hxb⟩ h,
    pge1Survival_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx0),
    ite_eq_left_iff.mpr fun h ↦ absurd hxb h, Real.rpow_add hbase, Real.rpow_one]
  set B := 1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ
  have hBp : B ^ (η / (1 - q)) ≠ 0 := (Real.rpow_pos_of_pos hbase _).ne'
  field_simp [hbase.ne', hBp]

/-- Strict positivity of `pge1Pdf` on `(0, pge1UpperBound a δ lam q)`. -/
theorem pge1Pdf_pos {a δ lam η q x : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hη : 0 < η)
    (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx0 : 0 < x) (hxb : x < pge1UpperBound a δ lam q) :
    0 < pge1Pdf a δ lam η q x := by
  rw [pge1Pdf_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx0, hxb⟩ h]
  have h1 : 0 < η + 1 - q := by linarith
  have hu : 0 < 1 - Real.exp (-lam * x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hbase := (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc hx0 hxb).1
  positivity

/-- Nonnegativity of `pge1Pdf` everywhere on `ℝ`. -/
theorem pge1Pdf_nonneg {a δ lam η q : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hη : 0 < η)
    (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1) (x : ℝ) :
    0 ≤ pge1Pdf a δ lam η q x := by
  by_cases hx : 0 < x ∧ x < pge1UpperBound a δ lam q
  · exact (pge1Pdf_pos ha hδ hlam hη hq htrunc hx.1 hx.2).le
  · simp [pge1Pdf_apply, hx]

/-- On the open support `(0, pge1UpperBound a δ lam q)`, the derivative of `pge1Cdf` is
`pge1Pdf`. -/
theorem hasDerivAt_pge1Cdf {a δ lam η q x : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam)
    (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx0 : 0 < x) (hxb : x < pge1UpperBound a δ lam q) :
    HasDerivAt (pge1Cdf a δ lam η q) (pge1Pdf a δ lam η q x) x := by
  have hu : 0 < 1 - Real.exp (-lam * x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hbase := (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc hx0 hxb).1
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hd_u : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-lam * t)) (lam * Real.exp (-lam * x)) x := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ -lam * t) (-lam * 1) x :=
      (hasDerivAt_id x).const_mul (-lam)
    exact (hd1.exp.const_sub 1).congr_deriv (by ring)
  have hd_pow1 := hd_u.rpow_const (p := δ) (Or.inl hu.ne')
  have hd_base := (hd_pow1.const_mul (a * (1 - q))).const_sub 1
  have hd_outer := (hd_base.rpow_const (p := η / (1 - q) + 1) (Or.inl hbase.ne')).const_sub 1
  have h_eq_nhds : pge1Cdf a δ lam η q =ᶠ[𝓝 x]
      fun t : ℝ ↦ 1 - (1 - a * (1 - q) * (1 - Real.exp (-lam * t)) ^ δ) ^ (η / (1 - q) + 1) := by
    filter_upwards [Ioo_mem_nhds hx0 hxb] with t ht
    rw [pge1Cdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht.1),
      ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]
  refine (hd_outer.congr_of_eventuallyEq h_eq_nhds).congr_deriv ?_
  rw [pge1Pdf_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx0, hxb⟩ h]
  have hexp_simp : η / (1 - q) + 1 - 1 = η / (1 - q) := add_sub_cancel_right _ _
  have hcoef : (η / (1 - q) + 1) * (1 - q) = η + 1 - q := by field_simp [h1q]; ring
  rw [hexp_simp]
  calc -(-(a * (1 - q) * (lam * Real.exp (-lam * x) * δ * (1 - Real.exp (-lam * x)) ^ (δ - 1))) *
        (η / (1 - q) + 1) *
        (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ (η / (1 - q)))
      = ((η / (1 - q) + 1) * (1 - q)) * a * δ * lam * Real.exp (-lam * x) *
          (1 - Real.exp (-lam * x)) ^ (δ - 1) *
          (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ (η / (1 - q)) := by ring
    _ = (η + 1 - q) * a * δ * lam * Real.exp (-lam * x) * (1 - Real.exp (-lam * x)) ^ (δ - 1) *
          (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ (η / (1 - q)) := by rw [hcoef]

/-- Continuity of `pge1Cdf` on all of `ℝ` (including at the boundary points `0` and
`pge1UpperBound a δ lam q`). -/
theorem continuous_pge1Cdf {a δ lam η q : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam)
    (hη : 0 < η) (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1) :
    Continuous (pge1Cdf a δ lam η q) := by
  set b := pge1UpperBound a δ lam q
  have hb : 0 < b := pge1UpperBound_pos δ ha hlam hq htrunc
  have haq : 0 < a * (1 - q) := mul_pos ha (sub_pos.mpr hq)
  have hexp_pos : 0 < η / (1 - q) + 1 := by
    have : 0 < η / (1 - q) := div_pos hη (sub_pos.mpr hq)
    linarith
  let g : ℝ → ℝ := fun x ↦
    1 - (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ (η / (1 - q) + 1)
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun x : ℝ ↦ 1 - Real.exp (-lam * x)) := by fun_prop
    have h2 : Continuous (fun x : ℝ ↦ (1 - Real.exp (-lam * x)) ^ δ) :=
      h1.rpow_const fun _ ↦ Or.inr hδ.le
    have h3 : Continuous (fun x : ℝ ↦ 1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) :=
      continuous_const.sub (continuous_const.mul h2)
    exact continuous_const.sub (h3.rpow_const fun _ ↦ Or.inr hexp_pos.le)
  have hg0 : g 0 = 0 := by
    simp [g, Real.zero_rpow hδ.ne']
  have hgb : g b = 1 := by
    have h1m : 0 < 1 - (a * (1 - q)) ^ (-(1 / δ)) := sub_pos.mpr htrunc
    have hexpb : Real.exp (-lam * b) = 1 - (a * (1 - q)) ^ (-(1 / δ)) := by
      have : -lam * b = Real.log (1 - (a * (1 - q)) ^ (-(1 / δ))) := by
        dsimp [b]
        rw [pge1UpperBound_def]
        field_simp [hlam.ne']
      rw [this, Real.exp_log h1m]
    have hub : 1 - Real.exp (-lam * b) = (a * (1 - q)) ^ (-(1 / δ)) := by linarith
    have hpowb : a * (1 - q) * (1 - Real.exp (-lam * b)) ^ δ = 1 := by
      rw [hub, ← Real.rpow_mul haq.le, show -(1 / δ) * δ = -1 by field_simp [hδ.ne'],
        Real.rpow_neg_one, mul_inv_cancel₀ haq.ne']
    dsimp [g]
    rw [hpowb, sub_self, Real.zero_rpow hexp_pos.ne', sub_zero]
  let h_inner : ℝ → ℝ := fun x ↦ if b ≤ x then 1 else g x
  have hh_cont : Continuous h_inner := by
    refine Continuous.if_le continuous_const hg_cont continuous_const continuous_id ?_
    intro x hbx
    rw [← hbx, hgb]
  have hpge_eq : pge1Cdf a δ lam η q = fun x ↦ if x ≤ 0 then 0 else h_inner x := by
    ext x
    rw [pge1Cdf_apply]
    by_cases hx0 : x ≤ 0
    · simp [hx0]
    · simp only [hx0, ↓reduceIte, h_inner]
      by_cases hbx : b ≤ x
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hbx),
          ite_eq_left_iff.mpr fun h ↦ absurd hbx h]
      · have hlt : x < b := not_le.mp hbx
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hbx]
  rw [hpge_eq]
  refine Continuous.if_le continuous_const hh_cont continuous_id continuous_const ?_
  intro x hx0
  rw [hx0]
  dsimp [h_inner]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hb), hg0]

/-- Measurability of `pge1Pdf a δ lam η q`. -/
theorem measurable_pge1Pdf (a δ lam η q : ℝ) : Measurable (pge1Pdf a δ lam η q) := by
  rw [pge1Pdf_def]
  refine Measurable.ite (measurableSet_Ioi.inter measurableSet_Iio) ?_ measurable_const
  fun_prop

/-- Fundamental Theorem of Calculus: for `0 ≤ t ≤ pge1UpperBound a δ lam q`, the integral of
`pge1Pdf` over `0..t` equals `pge1Cdf` at `t`. -/
theorem integral_pge1Pdf_zero_to {a δ lam η q t : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam)
    (hη : 0 < η) (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (ht0 : 0 ≤ t) (htb : t ≤ pge1UpperBound a δ lam q) :
    ∫ x in (0 : ℝ)..t, pge1Pdf a δ lam η q x = pge1Cdf a δ lam η q t := by
  rw [TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg ht0
    (continuous_pge1Cdf ha hδ hlam hη hq htrunc).continuousOn
    (fun x hx ↦ hasDerivAt_pge1Cdf ha hδ hlam hq htrunc hx.1 (hx.2.trans_le htb))
    (fun x _ ↦ pge1Pdf_nonneg ha hδ hlam hη hq htrunc x)]
  simp [pge1Cdf_apply]

/-- Integrability of `pge1Pdf a δ lam η q` with respect to Lebesgue measure on `ℝ`. -/
theorem integrable_pge1Pdf {a δ lam η q : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam)
    (hη : 0 < η) (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1) :
    Integrable (pge1Pdf a δ lam η q) volume := by
  set b := pge1UpperBound a δ lam q
  have hb : 0 < b := pge1UpperBound_pos δ ha hlam hq htrunc
  have hsupp : Function.support (pge1Pdf a δ lam η q) ⊆ Set.Ioc 0 b := by
    intro x hx
    rw [Function.mem_support, pge1Pdf_apply] at hx
    split_ifs at hx with h
    · exact ⟨h.1, h.2.le⟩
    · exact absurd rfl hx
  rw [← integrableOn_iff_integrable_of_support_subset hsupp,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
  by_contra hnot
  have hzero : ∫ x in (0 : ℝ)..b, pge1Pdf a δ lam η q x = 0 :=
    intervalIntegral.integral_undef hnot
  have hone : ∫ x in (0 : ℝ)..b, pge1Pdf a δ lam η q x = 1 := by
    rw [integral_pge1Pdf_zero_to ha hδ hlam hη hq htrunc hb.le le_rfl, pge1Cdf_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hb),
      ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl b)]
  linarith

/-- Total integral of `pge1Pdf` over `ℝ` equals `1`. -/
theorem integral_pge1Pdf_eq_one {a δ lam η q : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam)
    (hη : 0 < η) (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1) :
    ∫ x, pge1Pdf a δ lam η q x = 1 := by
  set b := pge1UpperBound a δ lam q
  have hb : 0 < b := pge1UpperBound_pos δ ha hlam hq htrunc
  have hsupp : ∀ x ∉ Set.Ioc 0 b, pge1Pdf a δ lam η q x = 0 := by
    intro x hx
    have hnot : ¬ (0 < x ∧ x < b) := fun h ↦ hx ⟨h.1, h.2.le⟩
    rw [pge1Pdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le hb.le,
    integral_pge1Pdf_zero_to ha hδ hlam hη hq htrunc hb.le le_rfl,
    pge1Cdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hb),
    ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl b)]

/-- Canonical probability measure on `ℝ` for the `PGE-1(a, δ, lam, η, q)` distribution, defined via
Lebesgue density `pge1Pdf`. -/
noncomputable def pge1Measure (a δ lam η q : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (pge1Pdf a δ lam η q x)

/-- Definitional unfolding of `pge1Measure`. -/
theorem pge1Measure_def (a δ lam η q : ℝ) :
    pge1Measure a δ lam η q = volume.withDensity fun x ↦ ENNReal.ofReal (pge1Pdf a δ lam η q x) :=
  by rfl

/-- `pge1Measure` is a probability measure on `ℝ` for valid `PGE-1` parameters. -/
theorem isProbabilityMeasure_pge1Measure {a δ lam η q : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hlam : 0 < lam) (hη : 0 < η) (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1) :
    IsProbabilityMeasure (pge1Measure a δ lam η q) := by
  constructor
  rw [pge1Measure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_pge1Pdf ha hδ hlam hη hq htrunc)
      (ae_of_all _ (pge1Pdf_nonneg ha hδ hlam hη hq htrunc)),
    integral_pge1Pdf_eq_one ha hδ hlam hη hq htrunc, ENNReal.ofReal_one]

/-- The Mathlib `cdf` of `pge1Measure` coincides everywhere with `pge1Cdf`. -/
theorem cdf_pge1Measure_eq {a δ lam η q : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam)
    (hη : 0 < η) (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1) (x : ℝ) :
    cdf (pge1Measure a δ lam η q) x = pge1Cdf a δ lam η q x := by
  have hp : IsProbabilityMeasure (pge1Measure a δ lam η q) :=
    isProbabilityMeasure_pge1Measure ha hδ hlam hη hq htrunc
  have hint := integrable_pge1Pdf ha hδ hlam hη hq htrunc
  have hnn := pge1Pdf_nonneg ha hδ hlam hη hq htrunc
  rw [cdf_eq_real, pge1Measure_def,
    TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hnn) measurableSet_Iic
      hint.aemeasurable.restrict]
  set b := pge1UpperBound a δ lam q
  by_cases hx0 : x ≤ 0
  · rw [pge1Cdf_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx0 h]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hnot : ¬ (0 < y ∧ y < b) := fun h ↦ by linarith [mem_Iic.mp hy, h.1]
    rw [pge1Pdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  · push Not at hx0
    by_cases hxb : x < b
    · have hsplit : ∫ y in Set.Iic x, pge1Pdf a δ lam η q y =
          ∫ y in Set.Ioc 0 x, pge1Pdf a δ lam η q y := by
        rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioc]
        congr 1 with y
        by_cases hy0 : 0 < y
        · by_cases hyx : y ≤ x
          · simp [Set.indicator, hy0, hyx]
          · simp [Set.indicator, hyx]
        · simp [Set.indicator, hy0, pge1Pdf_apply]
      rw [hsplit, ← intervalIntegral.integral_of_le hx0.le,
        integral_pge1Pdf_zero_to ha hδ hlam hη hq htrunc hx0.le hxb.le]
    · push Not at hxb
      rw [pge1Cdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx0),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hxb)]
      have hcompl : ∀ y ∉ Set.Iic x, pge1Pdf a δ lam η q y = 0 := by
        intro y hy
        have hxy : x < y := not_le.mp hy
        have hnot : ¬ (0 < y ∧ y < b) := fun h ↦ by linarith [h.2]
        rw [pge1Pdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
        integral_pge1Pdf_eq_one ha hδ hlam hη hq htrunc]

/-- The canonical `ProbabilityTheory.survivalFun` of `pge1Measure` coincides everywhere with
`pge1Survival`. -/
theorem survivalFun_pge1Measure_eq {a δ lam η q : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam)
    (hη : 0 < η) (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1) (x : ℝ) :
    survivalFun (pge1Measure a δ lam η q) x = pge1Survival a δ lam η q x := by
  rw [survivalFun_def, cdf_pge1Measure_eq ha hδ hlam hη hq htrunc, pge1Survival_eq_one_sub_pge1Cdf]

/-- The canonical `ProbabilityTheory.hazardRate` of `pge1Measure` coincides on
`(0, pge1UpperBound a δ lam q)` with `pge1Hazard`. -/
theorem hazardRate_pge1Measure_eq {a δ lam η q x : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam)
    (hη : 0 < η) (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx0 : 0 < x) (hxb : x < pge1UpperBound a δ lam q) :
    hazardRate (pge1Measure a δ lam η q) x = pge1Hazard a δ lam η q x := by
  have hd : HasDerivAt (cdf (pge1Measure a δ lam η q)) (pge1Pdf a δ lam η q x) x := by
    have heq : cdf (pge1Measure a δ lam η q) = pge1Cdf a δ lam η q :=
      funext (cdf_pge1Measure_eq ha hδ hlam hη hq htrunc)
    rw [heq]
    exact hasDerivAt_pge1Cdf ha hδ hlam hq htrunc hx0 hxb
  have hS : 0 < survivalFun (pge1Measure a δ lam η q) x := by
    rw [survivalFun_pge1Measure_eq ha hδ hlam hη hq htrunc, pge1Survival_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx0),
      ite_eq_left_iff.mpr fun h ↦ absurd hxb h]
    exact Real.rpow_pos_of_pos (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc hx0 hxb).1 _
  rw [hazardRate_eq_div_of_hasDerivAt hd hS, survivalFun_pge1Measure_eq ha hδ hlam hη hq htrunc,
    pge1Hazard_eq_pdf_div_survival ha hδ hlam hq htrunc hx0 hxb]

/-! ### Exponential specialization and constant-hazard case -/

/-- At boundary parameters `δ = 1` and `a * (1 - q) = 1` (approached from the untruncated limit on
`x > 0`), the algebraic density expression in `\eqref{pe.1}` reduces identically to the exponential
density `((a * η + 1) * lam) * exp (-((a * η + 1) * lam) * x)` of rate `(a * η + 1) * lam`. -/
theorem pge1_exp_reduction_density {a lam η q x : ℝ} (hq : q < 1) (haq : a * (1 - q) = 1) :
    (η + 1 - q) * a * 1 * lam * Real.exp (-lam * x) * (1 - Real.exp (-lam * x)) ^ ((1 : ℝ) - 1) *
      (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ (1 : ℝ)) ^ (η / (1 - q)) =
    ((a * η + 1) * lam) * Real.exp (-((a * η + 1) * lam) * x) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne'
  have ha_eq : a = (1 - q)⁻¹ := eq_inv_of_mul_eq_one_left haq
  have hpref : (η + 1 - q) * a = a * η + 1 := by
    calc (η + 1 - q) * a = a * η + a * (1 - q) := by ring
      _ = a * η + 1 := by rw [haq]
  have hexp_pow : (Real.exp (-lam * x)) ^ (η / (1 - q)) = Real.exp (-a * η * lam * x) := by
    rw [← Real.exp_mul, ha_eq]
    congr 1
    field_simp [h1q]
  rw [sub_self, Real.rpow_zero, mul_one, Real.rpow_one, haq, one_mul, sub_sub_cancel, hexp_pow]
  calc (η + 1 - q) * a * 1 * lam * Real.exp (-lam * x) * Real.exp (-a * η * lam * x)
      = ((η + 1 - q) * a) * lam * (Real.exp (-lam * x) * Real.exp (-a * η * lam * x)) := by ring
    _ = ((a * η + 1) * lam) * Real.exp (-lam * x + -a * η * lam * x) := by
        rw [hpref, ← Real.exp_add]
    _ = ((a * η + 1) * lam) * Real.exp (-((a * η + 1) * lam) * x) := by
        congr 2; ring

/-- At `δ = 1`, `a = 2`, and `q = 1 / 2` (so `a * (1 - q) = 1`), the algebraic hazard rate formula
`\eqref{H}` simplifies identically to the constant `(2 * η + 1) * lam` for every `x ∈ ℝ`. -/
theorem pge1Hazard_const_special (lam η x : ℝ) :
    ((η + 1 - (1 / 2 : ℝ)) * 2 * 1 * lam * Real.exp (-lam * x) *
        (1 - Real.exp (-lam * x)) ^ ((1 : ℝ) - 1)) /
      (1 - 2 * (1 - (1 / 2 : ℝ)) * (1 - Real.exp (-lam * x)) ^ (1 : ℝ)) =
    (2 * η + 1) * lam := by
  have hexp_ne : Real.exp (-lam * x) ≠ 0 := (Real.exp_pos _).ne'
  rw [sub_self, Real.rpow_zero, mul_one, Real.rpow_one]
  have hden : 1 - 2 * (1 - (1 / 2 : ℝ)) * (1 - Real.exp (-lam * x)) = Real.exp (-lam * x) := by
    ring
  rw [hden]
  field_simp [hexp_ne]
  ring

/-! ### Stress-strength reliability parameter -/

/-- Stress-strength reliability `R = P(X > Y) = (η₂ + 1 - q) / (η₁ + η₂ + 2 * (1 - q))` for
independent `PGE-1(a, δ, lam, η₁, q)` strength `X` and `PGE-1(a, δ, lam, η₂, q)` stress `Y`. -/
noncomputable def pge1StressStrength (η₁ η₂ q : ℝ) : ℝ :=
  (η₂ + 1 - q) / (η₁ + η₂ + 2 * (1 - q))

/-- Definitional unfolding of `pge1StressStrength`. -/
theorem pge1StressStrength_def (η₁ η₂ q : ℝ) :
    pge1StressStrength η₁ η₂ q = (η₂ + 1 - q) / (η₁ + η₂ + 2 * (1 - q)) := by rfl

/-- Evaluation formula for `pge1StressStrength`. -/
@[simp]
theorem pge1StressStrength_apply (η₁ η₂ q : ℝ) :
    pge1StressStrength η₁ η₂ q = (η₂ + 1 - q) / (η₁ + η₂ + 2 * (1 - q)) := by rfl

/-- For `η₁ > 0`, `η₂ > 0`, and `q < 1`, the stress-strength reliability lies strictly in
`(0, 1)`. -/
theorem pge1StressStrength_mem_Ioo {η₁ η₂ q : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hq : q < 1) :
    0 < pge1StressStrength η₁ η₂ q ∧ pge1StressStrength η₁ η₂ q < 1 := by
  rw [pge1StressStrength_apply]
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  have hnum : 0 < η₂ + 1 - q := by linarith
  have hden : 0 < η₁ + η₂ + 2 * (1 - q) := by linarith
  refine ⟨div_pos hnum hden, ?_⟩
  rw [div_lt_one hden]
  linarith

end Papers.arxiv_2303_05060
