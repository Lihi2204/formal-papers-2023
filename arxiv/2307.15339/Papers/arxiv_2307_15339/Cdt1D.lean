module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Gong, Shiying Li, Naqib Sad Pathan,
   Mohammad Shifat-E-Rabbi, Gustavo K. Rohde, Abu Hasnat Mohammad Rubaiyat, Sumati Thareja, "The
   Radon Signed Cumulative Distribution Transform and its applications in classification of
   Signed Images", arXiv:2307.15339 (v1), https://arxiv.org/abs/2307.15339. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Basic
public import Papers.arxiv_2307_15339.Diffeo1D
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Cumulative Distribution Transform (CDT)

This module formalizes Section 2.2 (`\label{prelim_b}`) and the quantile formulation of the
one-dimensional Cumulative Distribution Transform (eqs. (2.8)–(2.9)) from `arXiv:2307.15339v1`
under standard Lean axioms:

1. **Normalized 1D density measures**: `normDensityMeasure` (with `Measure.dirac 0` convention
   at nonpositive mass) and uniform reference densities `uniformRef1D` (eq. (2.3)).
2. **One-dimensional CDT**: `cdt1D` (`F_s† ∘ F_r`), generalized inverse `genInv`, defining
   integral equation (eq. (2.1)), mutual inverse and local/global derivative reconstruction
   (eq. (2.2)), $L^1$ density uniqueness (`ae_eq_of_cdt1D_ae_eq`), diffeomorphism composition
   (Property II-B.1), and quadratic 2-Wasserstein isometric embedding (Property II-B.2,
   eq. `\label{eq: cdtembedding}`, in both normalized-measure and weighted Lebesgue forms).

## Main declarations

- `Papers.«arxiv-2307.15339».normDensityMeasure`, `Papers.«arxiv-2307.15339».uniformRef1D`
- `Papers.«arxiv-2307.15339».cdt1D`, `Papers.«arxiv-2307.15339».genInv`,
  `Papers.«arxiv-2307.15339».setIntegral_Iic_cdt1D`,
  `Papers.«arxiv-2307.15339».deriv_cdt1D_inv_mul`,
  `Papers.«arxiv-2307.15339».genInv_cdt1D_mul_deriv_eq_of_differentiableAt`,
  `Papers.«arxiv-2307.15339».ae_eq_of_cdt1D_ae_eq`
- `Papers.«arxiv-2307.15339».cdt1D_comp_diffeo`,
  `Papers.«arxiv-2307.15339».cdt1D_comp_diffeo_ite`,
  `Papers.«arxiv-2307.15339».cdt1D_comp_diffeo_ite_ae`
- `Papers.«arxiv-2307.15339».wassersteinEDist_sq_eq_integral_cdt1D`,
  `Papers.«arxiv-2307.15339».wassersteinEDist_sq_eq_weighted_integral_cdt1D`

## Source correspondence

- `arXiv:2307.15339v1`, Section 2.2 (`\label{prelim_b}`, eqs. `\label{CDT_integral}`, (2.2),
  (2.3), Property II-B.1, Property II-B.2 `\label{eq: cdtembedding}`) and Section 2.5
  eqs. `\label{cumulation}`–`\label{CDT_probs}`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2307_15339

section NormDensityAndCdt

/-- Probability measure on `ℝ` obtained by normalizing a nonnegative density `p : ℝ → ℝ` by its
total integral when positive, and defaulting to `Measure.dirac 0` when `∫ u, p u ≤ 0`. -/
noncomputable def normDensityMeasure (p : ℝ → ℝ) : Measure ℝ :=
  if 0 < ∫ u : ℝ, p u then
    volume.withDensity (fun t ↦ ENNReal.ofReal (p t / ∫ u : ℝ, p u))
  else
    Measure.dirac 0

/-- Definitional unfolding of `normDensityMeasure`. -/
theorem normDensityMeasure_def (p : ℝ → ℝ) :
    normDensityMeasure p =
      if 0 < ∫ u : ℝ, p u then
        volume.withDensity (fun t ↦ ENNReal.ofReal (p t / ∫ u : ℝ, p u))
      else
        Measure.dirac 0 := rfl

/-- When `0 < ∫ u, p u`, `normDensityMeasure p` has Lebesgue density `p t / ∫ u, p u`. -/
theorem normDensityMeasure_of_pos {p : ℝ → ℝ} (hp : 0 < ∫ u : ℝ, p u) :
    normDensityMeasure p = volume.withDensity (fun t ↦ ENNReal.ofReal (p t / ∫ u : ℝ, p u)) := by
  rw [normDensityMeasure_def]
  split_ifs
  rfl

/-- When `∫ u, p u ≤ 0`, `normDensityMeasure p` equals `Measure.dirac 0`. -/
theorem normDensityMeasure_of_nonpos {p : ℝ → ℝ} (hp : ∫ u : ℝ, p u ≤ 0) :
    normDensityMeasure p = Measure.dirac 0 := by
  rw [normDensityMeasure_def]
  split_ifs with h
  · exact absurd hp (not_le_of_gt h)
  · rfl

/-- `normDensityMeasure 0` equals `Measure.dirac 0`. -/
@[simp]
theorem normDensityMeasure_zero : normDensityMeasure (0 : ℝ → ℝ) = Measure.dirac 0 :=
  normDensityMeasure_of_nonpos (by simp)

/-- Rescaling `p` by a positive constant `c > 0` leaves `normDensityMeasure` invariant. -/
theorem normDensityMeasure_const_mul {c : ℝ} (hc : 0 < c) (p : ℝ → ℝ) :
    normDensityMeasure (fun t ↦ c * p t) = normDensityMeasure p := by
  have hint : (∫ u : ℝ, c * p u) = c * ∫ u : ℝ, p u := integral_const_mul c p
  by_cases hp : 0 < ∫ u : ℝ, p u
  · have hcp : 0 < ∫ u : ℝ, c * p u := hint ▸ mul_pos hc hp
    rw [normDensityMeasure_of_pos hcp, normDensityMeasure_of_pos hp]
    congr 1 with t
    rw [hint, mul_div_mul_left (p t) (∫ u : ℝ, p u) hc.ne']
  · have hp_le : ∫ u : ℝ, p u ≤ 0 := le_of_not_gt hp
    have hcp_le : ∫ u : ℝ, c * p u ≤ 0 := hint ▸ mul_nonpos_of_nonneg_of_nonpos hc.le hp_le
    rw [normDensityMeasure_of_nonpos hcp_le, normDensityMeasure_of_nonpos hp_le]

/-- For every nonnegative integrable function `p : ℝ → ℝ`, `normDensityMeasure p` is a
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_normDensityMeasure {p : ℝ → ℝ} (hp_nonneg : ∀ t, 0 ≤ p t)
    (hp_int : Integrable p) : IsProbabilityMeasure (normDensityMeasure p) := by
  by_cases hp : 0 < ∫ u : ℝ, p u
  · rw [normDensityMeasure_of_pos hp]
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hdiv_int : Integrable (fun t ↦ p t / ∫ u : ℝ, p u) := hp_int.div_const _
    have hdiv_nonneg : ∀ t, 0 ≤ p t / ∫ u : ℝ, p u := fun t ↦
      div_nonneg (hp_nonneg t) hp.le
    rw [← ofReal_integral_eq_lintegral_ofReal hdiv_int (ae_of_all _ hdiv_nonneg),
      integral_div, div_self hp.ne', ENNReal.ofReal_one]
  · rw [normDensityMeasure_of_nonpos (le_of_not_gt hp)]
    infer_instance

/-- When `0 < ∫ u, p u`, `normDensityMeasure p` has no atoms (`NullSingletonClass`). -/
theorem nullSingletonClass_normDensityMeasure {p : ℝ → ℝ} (hp : 0 < ∫ u : ℝ, p u) :
    NullSingletonClass (normDensityMeasure p) := by
  rw [normDensityMeasure_of_pos hp]
  exact ⟨fun x ↦ withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩

/-- Exact formula for `cdf (normDensityMeasure p) x` when `p ≥ 0` is integrable with positive
integral. -/
theorem cdf_normDensityMeasure_eq {p : ℝ → ℝ} (hp_nonneg : ∀ t, 0 ≤ p t)
    (hp_int : Integrable p) (hp_pos : 0 < ∫ u : ℝ, p u) (x : ℝ) :
    cdf (normDensityMeasure p) x = (∫ t in Set.Iic x, p t) / ∫ u : ℝ, p u := by
  have hprob := isProbabilityMeasure_normDensityMeasure hp_nonneg hp_int
  rw [cdf_eq_real, Measure.real_def, normDensityMeasure_of_pos hp_pos,
    withDensity_apply _ measurableSet_Iic]
  have hdiv_int : IntegrableOn (fun t ↦ p t / ∫ u : ℝ, p u) (Set.Iic x) :=
    (hp_int.div_const _).integrableOn
  have hdiv_nonneg : ∀ t, 0 ≤ p t / ∫ u : ℝ, p u := fun t ↦
    div_nonneg (hp_nonneg t) hp_pos.le
  rw [← ofReal_integral_eq_lintegral_ofReal hdiv_int (ae_of_all _ hdiv_nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ ↦ hdiv_nonneg t),
    integral_div]

/-- Continuity of `cdf (normDensityMeasure p)` for nonnegative integrable `p` with positive
integral. -/
theorem continuous_cdf_normDensityMeasure {p : ℝ → ℝ} (hp_nonneg : ∀ t, 0 ≤ p t)
    (hp_int : Integrable p) (hp_pos : 0 < ∫ u : ℝ, p u) :
    Continuous (cdf (normDensityMeasure p)) := by
  have hprob := isProbabilityMeasure_normDensityMeasure hp_nonneg hp_int
  have hnull := nullSingletonClass_normDensityMeasure hp_pos
  exact Measure.continuous_cdf_of_noAtoms _

/-- For any nonnegative integrable `r` with `0 < ∫ u, r u`, `cdf (normDensityMeasure r) x` lies
in `(0, 1)` for `normDensityMeasure r`-almost every `x`. -/
theorem ae_cdf_normDensityMeasure_mem_Ioo {r : ℝ → ℝ} (hr_nonneg : ∀ t, 0 ≤ r t)
    (hr_int : Integrable r) (hr_pos : 0 < ∫ u : ℝ, r u) :
    ∀ᵐ x ∂(normDensityMeasure r), cdf (normDensityMeasure r) x ∈ Set.Ioo (0 : ℝ) 1 := by
  set μr := normDensityMeasure r
  have hr_prob := isProbabilityMeasure_normDensityMeasure hr_nonneg hr_int
  have hr_null := nullSingletonClass_normDensityMeasure hr_pos
  have hmap : Measure.map (cdf μr) μr = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    rw [Measure.cdf_map_eq_volume_restrict μr, MeasureTheory.restrict_Ioo_eq_restrict_Icc]
  have hae_vol : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), u ∈ Set.Ioo (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  rw [← hmap] at hae_vol
  exact ae_of_ae_map (monotone_cdf μr).measurable.aemeasurable hae_vol

/-- Any strictly positive integrable density `p : ℝ → ℝ` has strictly positive total integral. -/
theorem integral_pos_of_pos_of_integrable {p : ℝ → ℝ} (hp_pos : ∀ t, 0 < p t)
    (hp_int : Integrable p) : 0 < ∫ u : ℝ, p u := by
  rw [integral_pos_iff_support_of_nonneg (fun t ↦ (hp_pos t).le) hp_int]
  have hsupp : Function.support p = Set.univ :=
    Set.ext fun t ↦ ⟨fun _ ↦ Set.mem_univ t, fun _ ↦ (hp_pos t).ne'⟩
  rw [hsupp]
  exact Measure.measure_univ_pos.mpr (NeZero.ne volume)

/-- Strict monotonicity of `cdf (normDensityMeasure p)` for everywhere-positive integrable `p`. -/
theorem strictMono_cdf_normDensityMeasure {p : ℝ → ℝ} (hp_pos : ∀ t, 0 < p t)
    (hp_int : Integrable p) : StrictMono (cdf (normDensityMeasure p)) := by
  have hp_nonneg : ∀ t, 0 ≤ p t := fun t ↦ (hp_pos t).le
  have hp_int_pos : 0 < ∫ u : ℝ, p u := integral_pos_of_pos_of_integrable hp_pos hp_int
  intro a b hab
  rw [cdf_normDensityMeasure_eq hp_nonneg hp_int hp_int_pos a,
    cdf_normDensityMeasure_eq hp_nonneg hp_int hp_int_pos b,
    div_lt_div_iff_of_pos_right hp_int_pos]
  have hsplit : (∫ t in Set.Iic a, p t) + (∫ t in Set.Ioc a b, p t) = ∫ t in Set.Iic b, p t := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hp_int.integrableOn hp_int.integrableOn, Set.Iic_union_Ioc_eq_Iic hab.le]
  have hioc_pos : 0 < ∫ t in Set.Ioc a b, p t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hp_nonneg) hp_int.integrableOn]
    have hsupp : Function.support p ∩ Set.Ioc a b = Set.Ioc a b :=
      Set.inter_eq_right.mpr fun t _ ↦ (hp_pos t).ne'
    rw [hsupp, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  linarith

/-- For everywhere-positive integrable `r : ℝ → ℝ`, `cdf (normDensityMeasure r) x ∈ (0, 1)` for
all `x : ℝ`. -/
theorem cdf_normDensityMeasure_mem_Ioo {r : ℝ → ℝ} (hr_pos : ∀ t, 0 < r t)
    (hr_int : Integrable r) (x : ℝ) : cdf (normDensityMeasure r) x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨(isCdf_cdf _).pos_of_strictMono (strictMono_cdf_normDensityMeasure hr_pos hr_int) x,
    (isCdf_cdf _).lt_one_of_strictMono (strictMono_cdf_normDensityMeasure hr_pos hr_int) x⟩

/-- Normalized uniform reference density `(b - a)⁻¹` on `(a, b)` (eq. (2.3) when `b - a = 1`). -/
noncomputable def uniformRef1D (a b : ℝ) (x : ℝ) : ℝ :=
  Set.indicator (Set.Ioo a b) (fun _ ↦ (b - a)⁻¹) x

/-- Definitional unfolding of `uniformRef1D`. -/
theorem uniformRef1D_def (a b : ℝ) :
    uniformRef1D a b = Set.indicator (Set.Ioo a b) (fun _ ↦ (b - a)⁻¹) := rfl

/-- Nonnegativity of `uniformRef1D a b` for `a < b`. -/
theorem uniformRef1D_nonneg {a b : ℝ} (hab : a < b) (x : ℝ) : 0 ≤ uniformRef1D a b x :=
  Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (sub_pos.mpr hab).le) x

/-- Integrability of `uniformRef1D a b` for all `a, b : ℝ`. -/
theorem integrable_uniformRef1D (a b : ℝ) : Integrable (uniformRef1D a b) := by
  rw [uniformRef1D_def, integrable_indicator_iff measurableSet_Ioo]
  exact integrableOn_const (by simp [Real.volume_Ioo])

/-- Unit total integral `∫ x, uniformRef1D a b x = 1` for `a < b`. -/
theorem integral_uniformRef1D {a b : ℝ} (hab : a < b) : (∫ x : ℝ, uniformRef1D a b x) = 1 := by
  rw [uniformRef1D_def, integral_indicator measurableSet_Ioo, setIntegral_const,
    Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hab).le, smul_eq_mul,
    mul_inv_cancel₀ (sub_pos.mpr hab).ne']

/-- One-dimensional Cumulative Distribution Transform (CDT) of `s` with respect to reference
density `r`, defined via the upper quantile `F_s†(F_r(x))` of their normalized probability
measures (eq. `CDT_probs`, `main.tex:486`). -/
noncomputable def cdt1D (s r : ℝ → ℝ) (x : ℝ) : ℝ :=
  (normDensityMeasure s).upperQuantile (cdf (normDensityMeasure r) x)

/-- Function-level unfolding of `cdt1D`. -/
theorem cdt1D_def (s r : ℝ → ℝ) :
    cdt1D s r = fun x ↦ (normDensityMeasure s).upperQuantile (cdf (normDensityMeasure r) x) := rfl

/-- Pointwise evaluation of `cdt1D`. -/
@[simp, grind =]
theorem cdt1D_apply (s r : ℝ → ℝ) (x : ℝ) :
    cdt1D s r x = (normDensityMeasure s).upperQuantile (cdf (normDensityMeasure r) x) := rfl

/-- Rescaling the signal `s` by `c > 0` leaves `cdt1D s r` unchanged. -/
theorem cdt1D_const_mul_left {c : ℝ} (hc : 0 < c) (s r : ℝ → ℝ) (x : ℝ) :
    cdt1D (fun t ↦ c * s t) r x = cdt1D s r x := by
  rw [cdt1D_apply, normDensityMeasure_const_mul hc, cdt1D_apply]

/-- Rescaling the reference `r` by `c > 0` leaves `cdt1D s r` unchanged. -/
theorem cdt1D_const_mul_right {c : ℝ} (hc : 0 < c) (s r : ℝ → ℝ) (x : ℝ) :
    cdt1D s (fun t ↦ c * r t) x = cdt1D s r x := by
  rw [cdt1D_apply, normDensityMeasure_const_mul hc, cdt1D_apply]

/-- The upper quantile of `Measure.dirac 0` vanishes on `(0, 1)`. -/
theorem upperQuantile_dirac_zero {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (Measure.dirac (0 : ℝ)).upperQuantile u = 0 := by
  rw [Measure.upperQuantile_def]
  have hset : {x : ℝ | u < cdf (Measure.dirac (0 : ℝ)) x} = Set.Ici 0 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, cdf_eq_real, Measure.real_def]
    by_cases hx : 0 ≤ x
    · rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_mem hx, Pi.one_apply,
        ENNReal.toReal_one]
      exact iff_of_true hu1 hx
    · rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_notMem hx, ENNReal.toReal_zero]
      exact iff_of_false (not_lt_of_gt hu0) hx
  rw [hset, csInf_Ici]

/-- Whenever `cdf (normDensityMeasure r) x ∈ (0, 1)`, `cdt1D 0 r x = 0`. -/
theorem cdt1D_zero_left_of_mem_Ioo {r : ℝ → ℝ} {x : ℝ}
    (hx : cdf (normDensityMeasure r) x ∈ Set.Ioo (0 : ℝ) 1) :
    cdt1D 0 r x = 0 := by
  rw [cdt1D_apply, normDensityMeasure_zero]
  exact upperQuantile_dirac_zero hx.1 hx.2

/-- For any positive reference density `r`, the CDT of the zero signal is identically `0`. -/
theorem cdt1D_zero_left {r : ℝ → ℝ} (hr_pos : ∀ t, 0 < r t) (hr_int : Integrable r) (x : ℝ) :
    cdt1D 0 r x = 0 :=
  cdt1D_zero_left_of_mem_Ioo (cdf_normDensityMeasure_mem_Ioo hr_pos hr_int x)

/-- The CDT of a positive reference `r` with respect to itself is the identity `x ↦ x`. -/
theorem cdt1D_self {r : ℝ → ℝ} (hr_pos : ∀ t, 0 < r t) (hr_int : Integrable r) (x : ℝ) :
    cdt1D r r x = x := by
  obtain ⟨hu0, hu1⟩ := cdf_normDensityMeasure_mem_Ioo hr_pos hr_int x
  rw [cdt1D_apply, ← upperInvCdf_cdf_eq_upperQuantile _ hu0 hu1]
  exact upperInvCdf_apply_self_of_strictMono (strictMono_cdf_normDensityMeasure hr_pos hr_int) x

/-- Defining CDF equation `F_s(cdt1D s r x) = F_r(x)` at any `x` with `F_r(x) ∈ (0, 1)`. -/
theorem cdf_cdt1D_eq_of_mem_Ioo {s r : ℝ → ℝ} (hs_nonneg : ∀ t, 0 ≤ s t) (hs_int : Integrable s)
    (hs_pos : 0 < ∫ u : ℝ, s u) {x : ℝ}
    (hx : cdf (normDensityMeasure r) x ∈ Set.Ioo (0 : ℝ) 1) :
    cdf (normDensityMeasure s) (cdt1D s r x) = cdf (normDensityMeasure r) x := by
  have hprob := isProbabilityMeasure_normDensityMeasure hs_nonneg hs_int
  have hnull := nullSingletonClass_normDensityMeasure hs_pos
  rw [cdt1D_apply]
  exact Measure.cdf_upperQuantile (normDensityMeasure s) hx.1 hx.2

/-- Defining CDF equation for 1D CDT: `F_s(cdt1D s r x) = F_r(x)` whenever `s ≥ 0` has positive
integral and `r > 0`. -/
theorem cdf_cdt1D_eq {s r : ℝ → ℝ} (hs_nonneg : ∀ t, 0 ≤ s t) (hs_int : Integrable s)
    (hs_pos : 0 < ∫ u : ℝ, s u) (hr_pos : ∀ t, 0 < r t) (hr_int : Integrable r) (x : ℝ) :
    cdf (normDensityMeasure s) (cdt1D s r x) = cdf (normDensityMeasure r) x :=
  cdf_cdt1D_eq_of_mem_Ioo hs_nonneg hs_int hs_pos (cdf_normDensityMeasure_mem_Ioo hr_pos hr_int x)

/-- Defining integral equation for normalized 1D CDT (eq. `CDT_integral`, `main.tex:315`):
`∫_{-∞}^{cdt1D s r x} s(u) du = ∫_{-∞}^{x} r(u) du`. -/
theorem setIntegral_Iic_cdt1D {s r : ℝ → ℝ} (hs_nonneg : ∀ t, 0 ≤ s t) (hs_int : Integrable s)
    (hs_one : ∫ u : ℝ, s u = 1) (hr_pos : ∀ t, 0 < r t) (hr_int : Integrable r)
    (hr_one : ∫ u : ℝ, r u = 1) (x : ℝ) :
    (∫ u in Set.Iic (cdt1D s r x), s u) = ∫ u in Set.Iic x, r u := by
  have hs_pos : 0 < ∫ u : ℝ, s u := hs_one.symm ▸ zero_lt_one
  have hr_int_pos : 0 < ∫ u : ℝ, r u := hr_one.symm ▸ zero_lt_one
  have hcdf := cdf_cdt1D_eq hs_nonneg hs_int hs_pos hr_pos hr_int x
  rw [cdf_normDensityMeasure_eq hs_nonneg hs_int hs_pos,
    cdf_normDensityMeasure_eq (fun t ↦ (hr_pos t).le) hr_int hr_int_pos, hs_one, hr_one,
    div_one, div_one] at hcdf
  exact hcdf

/-- Mutual inverse property `cdt1D r s (cdt1D s r x) = x` for strictly positive integrable
densities `s` and `r`. -/
theorem cdt1D_symm_apply {s r : ℝ → ℝ} (hs_pos : ∀ t, 0 < s t) (hs_int : Integrable s)
    (hr_pos : ∀ t, 0 < r t) (hr_int : Integrable r) (x : ℝ) :
    cdt1D r s (cdt1D s r x) = x := by
  have hs_nonneg : ∀ t, 0 ≤ s t := fun t ↦ (hs_pos t).le
  have hs_int_pos : 0 < ∫ u : ℝ, s u := integral_pos_of_pos_of_integrable hs_pos hs_int
  rw [cdt1D_apply, cdf_cdt1D_eq hs_nonneg hs_int hs_int_pos hr_pos hr_int x]
  exact cdt1D_self hr_pos hr_int x

/-- Continuity of `cdt1D s r` for strictly positive integrable densities `s` and `r`. -/
theorem continuous_cdt1D {s r : ℝ → ℝ} (hs_pos : ∀ t, 0 < s t) (hs_int : Integrable s)
    (hr_pos : ∀ t, 0 < r t) (hr_int : Integrable r) : Continuous (cdt1D s r) := by
  have hs_nonneg : ∀ t, 0 ≤ s t := fun t ↦ (hs_pos t).le
  have hs_int_pos : 0 < ∫ u : ℝ, s u := integral_pos_of_pos_of_integrable hs_pos hs_int
  have hmono : StrictMono (cdt1D s r) := by
    intro x y hxy
    by_contra! hle
    have hcdf := monotone_cdf (normDensityMeasure s) hle
    rw [cdf_cdt1D_eq hs_nonneg hs_int hs_int_pos hr_pos hr_int x,
      cdf_cdt1D_eq hs_nonneg hs_int hs_int_pos hr_pos hr_int y] at hcdf
    exact (strictMono_cdf_normDensityMeasure hr_pos hr_int hxy).not_ge hcdf
  have hsurj : Function.Surjective (cdt1D s r) := fun y ↦
    ⟨cdt1D r s y, cdt1D_symm_apply hr_pos hr_int hs_pos hs_int y⟩
  exact (hmono.orderIsoOfSurjective (cdt1D s r) hsurj).continuous

/-- Derivative of `x ↦ cdf (normDensityMeasure p) x` equals `p x / ∫ u, p u` at points where `p`
is continuous. -/
theorem hasDerivAt_cdf_normDensityMeasure {p : ℝ → ℝ} (hp_nonneg : ∀ t, 0 ≤ p t)
    (hp_int : Integrable p) (hp_pos : 0 < ∫ u : ℝ, p u) {x : ℝ} (hx : ContinuousAt p x) :
    HasDerivAt (cdf (normDensityMeasure p)) (p x / ∫ u : ℝ, p u) x := by
  have hdiv : HasDerivAt (fun z : ℝ ↦ (∫ t in (0 : ℝ)..z, p t) + ∫ t in Set.Iic (0 : ℝ), p t)
      (p x) x :=
    (intervalIntegral.integral_hasDerivAt_right hp_int.integrableOn.intervalIntegrable
      hp_int.aestronglyMeasurable.stronglyMeasurableAtFilter hx).add_const _
  have hfun : (cdf (normDensityMeasure p) : ℝ → ℝ) =
      fun z : ℝ ↦ ((∫ t in (0 : ℝ)..z, p t) + ∫ t in Set.Iic (0 : ℝ), p t) / ∫ u : ℝ, p u := by
    ext z
    rw [cdf_normDensityMeasure_eq hp_nonneg hp_int hp_pos z]
    congr 1
    rw [← intervalIntegral.integral_Iic_sub_Iic hp_int.integrableOn hp_int.integrableOn]
    ring
  rw [hfun]
  exact hdiv.div_const (∫ u : ℝ, p u)

private theorem continuousAt_upperQuantile_of_pos {r : ℝ → ℝ} (hr_pos : ∀ t, 0 < r t)
    (hr_int : Integrable r) {u₀ : ℝ} (hu0 : 0 < u₀) (hu1 : u₀ < 1) :
    ContinuousAt (normDensityMeasure r).upperQuantile u₀ := by
  have hr_nonneg : ∀ t, 0 ≤ r t := fun t ↦ (hr_pos t).le
  have hr_int_pos : 0 < ∫ u : ℝ, r u := integral_pos_of_pos_of_integrable hr_pos hr_int
  have hprob := isProbabilityMeasure_normDensityMeasure hr_nonneg hr_int
  have hnull := nullSingletonClass_normDensityMeasure hr_int_pos
  have hstrict := strictMono_cdf_normDensityMeasure hr_pos hr_int
  set x := (normDensityMeasure r).upperQuantile u₀
  have hFx : cdf (normDensityMeasure r) x = u₀ :=
    Measure.cdf_upperQuantile (normDensityMeasure r) hu0 hu1
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hlt1 : cdf (normDensityMeasure r) (x - ε) < u₀ := hFx ▸ hstrict (sub_lt_self x hε)
  have hlt2 : u₀ < cdf (normDensityMeasure r) (x + ε) := hFx ▸ hstrict (lt_add_of_pos_right x hε)
  refine ⟨min (u₀ - cdf (normDensityMeasure r) (x - ε))
    (cdf (normDensityMeasure r) (x + ε) - u₀), lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2), ?_⟩
  intro u hu
  rw [Real.dist_eq, abs_lt] at hu ⊢
  have hu_lo : cdf (normDensityMeasure r) (x - ε) < u := by
    linarith [min_le_left (u₀ - cdf (normDensityMeasure r) (x - ε))
      (cdf (normDensityMeasure r) (x + ε) - u₀)]
  have hu_hi : u < cdf (normDensityMeasure r) (x + ε) := by
    linarith [min_le_right (u₀ - cdf (normDensityMeasure r) (x - ε))
      (cdf (normDensityMeasure r) (x + ε) - u₀)]
  have hu0' : 0 < u := (cdf_nonneg (normDensityMeasure r) (x - ε)).trans_lt hu_lo
  have hu1' : u < 1 := hu_hi.trans_le (cdf_le_one (normDensityMeasure r) (x + ε))
  have hFu : cdf (normDensityMeasure r) ((normDensityMeasure r).upperQuantile u) = u :=
    Measure.cdf_upperQuantile (normDensityMeasure r) hu0' hu1'
  rw [← hFu] at hu_lo hu_hi
  have hx1 : x - ε < (normDensityMeasure r).upperQuantile u := hstrict.lt_iff_lt.mp hu_lo
  have hx2 : (normDensityMeasure r).upperQuantile u < x + ε := hstrict.lt_iff_lt.mp hu_hi
  exact ⟨by linarith, by linarith⟩

/-- Inverse CDT derivative reconstruction `(cdt1D r s)'(y) * r(cdt1D r s y) = s(y)` for
continuous positive normalized densities `s` and `r` (eq. (2.2), `main.tex:319`). -/
theorem deriv_cdt1D_inv_mul {s r : ℝ → ℝ} (hs_pos : ∀ t, 0 < s t) (hs_int : Integrable s)
    (hs_one : ∫ u : ℝ, s u = 1) (hr_pos : ∀ t, 0 < r t) (hr_int : Integrable r)
    (hr_one : ∫ u : ℝ, r u = 1) {y : ℝ} (hsy : ContinuousAt s y)
    (hry : ContinuousAt r (cdt1D r s y)) :
    deriv (cdt1D r s) y * r (cdt1D r s y) = s y := by
  have hs_nonneg : ∀ t, 0 ≤ s t := fun t ↦ (hs_pos t).le
  have hr_nonneg : ∀ t, 0 ≤ r t := fun t ↦ (hr_pos t).le
  have hs_int_pos : 0 < ∫ u : ℝ, s u := hs_one.symm ▸ zero_lt_one
  have hr_int_pos : 0 < ∫ u : ℝ, r u := hr_one.symm ▸ zero_lt_one
  obtain ⟨hu0, hu1⟩ := cdf_normDensityMeasure_mem_Ioo hs_pos hs_int y
  set u₀ := cdf (normDensityMeasure s) y
  set x := cdt1D r s y
  have hFr : HasDerivAt (cdf (normDensityMeasure r)) (r x) x := by
    simpa only [hr_one, div_one] using
      hasDerivAt_cdf_normDensityMeasure hr_nonneg hr_int hr_int_pos hry
  have hFs : HasDerivAt (cdf (normDensityMeasure s)) (s y) y := by
    simpa only [hs_one, div_one] using
      hasDerivAt_cdf_normDensityMeasure hs_nonneg hs_int hs_int_pos hsy
  have hq_cont : ContinuousAt (normDensityMeasure r).upperQuantile u₀ :=
    continuousAt_upperQuantile_of_pos hr_pos hr_int hu0 hu1
  have hinv_eq : ∀ᶠ u in 𝓝 u₀,
      cdf (normDensityMeasure r) ((normDensityMeasure r).upperQuantile u) = u := by
    filter_upwards [Ioo_mem_nhds hu0 hu1] with u hu
    have hprob := isProbabilityMeasure_normDensityMeasure hr_nonneg hr_int
    have hnull := nullSingletonClass_normDensityMeasure hr_int_pos
    exact Measure.cdf_upperQuantile (normDensityMeasure r) hu.1 hu.2
  have hq_deriv : HasDerivAt (normDensityMeasure r).upperQuantile (r x)⁻¹ u₀ :=
    HasDerivAt.of_local_left_inverse hq_cont hFr (hr_pos x).ne' hinv_eq
  have hcomp : HasDerivAt (cdt1D r s) ((r x)⁻¹ * s y) y :=
    hq_deriv.comp y hFs
  rw [hcomp.deriv, mul_comm (r x)⁻¹ (s y), inv_mul_cancel_right₀ (hr_pos x).ne']

/-- CDT composition property at any `x` with `F_r(x) ∈ (0, 1)`. -/
theorem cdt1D_comp_diffeo_of_mem_Ioo (g : IncreasingDiffeo1D) {s r : ℝ → ℝ}
    (hs_nonneg : ∀ t, 0 ≤ s t) (hs_int : Integrable s) (hs_pos : 0 < ∫ u : ℝ, s u) {x : ℝ}
    (hx : cdf (normDensityMeasure r) x ∈ Set.Ioo (0 : ℝ) 1) :
    cdt1D (fun t ↦ deriv g t * s (g t)) r x = g.symm (cdt1D s r x) := by
  let sg : ℝ → ℝ := fun t ↦ deriv g t * s (g t)
  have hsg_nonneg : ∀ t, 0 ≤ sg t := fun t ↦ mul_nonneg (g.deriv_pos t).le (hs_nonneg (g t))
  have hsg_int : Integrable sg := (g.integrable_deriv_mul_iff s).mpr hs_int
  have hint_eq : (∫ u : ℝ, sg u) = ∫ u : ℝ, s u := g.integral_deriv_mul s
  have hsg_pos : 0 < ∫ u : ℝ, sg u := hint_eq ▸ hs_pos
  have hcdf_eq : ∀ y : ℝ, cdf (normDensityMeasure sg) y = cdf (normDensityMeasure s) (g y) := by
    intro y
    rw [cdf_normDensityMeasure_eq hsg_nonneg hsg_int hsg_pos y,
      cdf_normDensityMeasure_eq hs_nonneg hs_int hs_pos (g y), hint_eq,
      g.setIntegral_Iic_deriv_mul y s]
  set u := cdf (normDensityMeasure r) x
  have hset : {y : ℝ | u < cdf (normDensityMeasure sg) y} =
      g.toBijection.symm '' {z : ℝ | u < cdf (normDensityMeasure s) z} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image, hcdf_eq]
    exact ⟨fun hy ↦ ⟨g y, hy, g.toBijection.symm_apply_apply y⟩,
      fun ⟨z, hz, hy⟩ ↦ hy ▸ (g.toBijection.apply_symm_apply z).symm ▸ hz⟩
  rw [cdt1D_apply, Measure.upperQuantile_def, hset, ← g.toBijection.symm_csInf
    (Measure.nonempty_setOf_lt_cdf _ hx.2) (Measure.bddBelow_setOf_lt_cdf _ hx.1)]
  rw [← Measure.upperQuantile_def, IncreasingDiffeo1D.toBijection_symm_apply]
  rfl

/-- CDT composition property (Property II-B.1) for positive-mass densities: for
`g : IncreasingDiffeo1D`, `cdt1D (fun t ↦ deriv g t * s (g t)) r x = g.symm (cdt1D s r x)`. -/
theorem cdt1D_comp_diffeo (g : IncreasingDiffeo1D) {s r : ℝ → ℝ} (hs_nonneg : ∀ t, 0 ≤ s t)
    (hs_int : Integrable s) (hs_pos : 0 < ∫ u : ℝ, s u) (hr_pos : ∀ t, 0 < r t)
    (hr_int : Integrable r) (x : ℝ) :
    cdt1D (fun t ↦ deriv g t * s (g t)) r x = g.symm (cdt1D s r x) :=
  cdt1D_comp_diffeo_of_mem_Ioo g hs_nonneg hs_int hs_pos
    (cdf_normDensityMeasure_mem_Ioo hr_pos hr_int x)

/-- CDT composition property when `∫ u, s u ≤ 0` and `g 0 = 0`. -/
theorem cdt1D_comp_diffeo_of_nonpos (g : IncreasingDiffeo1D) (hg0 : g 0 = 0) {s r : ℝ → ℝ}
    (hs_nonpos : ∫ u : ℝ, s u ≤ 0) (hr_pos : ∀ t, 0 < r t) (hr_int : Integrable r) (x : ℝ) :
    cdt1D (fun t ↦ deriv g t * s (g t)) r x = g.symm (cdt1D s r x) := by
  have hint_eq : (∫ u : ℝ, deriv g u * s (g u)) = ∫ u : ℝ, s u := g.integral_deriv_mul s
  have hsg_nonpos : (∫ u : ℝ, deriv g u * s (g u)) ≤ 0 := hint_eq ▸ hs_nonpos
  obtain ⟨hu0, hu1⟩ := cdf_normDensityMeasure_mem_Ioo hr_pos hr_int x
  have hs_zero : cdt1D s r x = 0 := by
    rw [cdt1D_apply, normDensityMeasure_of_nonpos hs_nonpos]
    exact upperQuantile_dirac_zero hu0 hu1
  have hsg_zero : cdt1D (fun t ↦ deriv g t * s (g t)) r x = 0 := by
    rw [cdt1D_apply, normDensityMeasure_of_nonpos hsg_nonpos]
    exact upperQuantile_dirac_zero hu0 hu1
  rw [hsg_zero, hs_zero, ← IncreasingDiffeo1D.toBijection_symm_apply]
  exact (g.toBijection.eq_iff_eq_symm 0 0).mp hg0

/-- Piecewise CDT composition formula at any `x` with `F_r(x) ∈ (0, 1)`. -/
theorem cdt1D_comp_diffeo_ite_of_mem_Ioo (g : IncreasingDiffeo1D) {s r : ℝ → ℝ}
    (hs_nonneg : ∀ t, 0 ≤ s t) (hs_int : Integrable s) {x : ℝ}
    (hx : cdf (normDensityMeasure r) x ∈ Set.Ioo (0 : ℝ) 1) :
    cdt1D (fun t ↦ deriv g t * s (g t)) r x =
      if 0 < ∫ u : ℝ, s u then g.symm (cdt1D s r x) else 0 := by
  split_ifs with hs_pos
  · exact cdt1D_comp_diffeo_of_mem_Ioo g hs_nonneg hs_int hs_pos hx
  · have hs_nonpos : ∫ u : ℝ, s u ≤ 0 := le_of_not_gt hs_pos
    have hint_eq : (∫ u : ℝ, deriv g u * s (g u)) = ∫ u : ℝ, s u := g.integral_deriv_mul s
    rw [cdt1D_apply, normDensityMeasure_of_nonpos (hint_eq ▸ hs_nonpos)]
    exact upperQuantile_dirac_zero hx.1 hx.2

/-- Unconditional CDT composition formula for any nonnegative integrable signal `s` and
everywhere-positive reference `r`: returns `g.symm (cdt1D s r x)` when `0 < ∫ s` and `0`
when `∫ s = 0`. -/
theorem cdt1D_comp_diffeo_ite (g : IncreasingDiffeo1D) {s r : ℝ → ℝ}
    (hs_nonneg : ∀ t, 0 ≤ s t) (hs_int : Integrable s) (hr_pos : ∀ t, 0 < r t)
    (hr_int : Integrable r) (x : ℝ) :
    cdt1D (fun t ↦ deriv g t * s (g t)) r x =
      if 0 < ∫ u : ℝ, s u then g.symm (cdt1D s r x) else 0 :=
  cdt1D_comp_diffeo_ite_of_mem_Ioo g hs_nonneg hs_int
    (cdf_normDensityMeasure_mem_Ioo hr_pos hr_int x)

/-- Almost-everywhere CDT composition formula for any nonnegative integrable reference `r` with
`0 < ∫ u, r u`. -/
theorem cdt1D_comp_diffeo_ite_ae (g : IncreasingDiffeo1D) {s r : ℝ → ℝ}
    (hs_nonneg : ∀ t, 0 ≤ s t) (hs_int : Integrable s) (hr_nonneg : ∀ t, 0 ≤ r t)
    (hr_int : Integrable r) (hr_pos : 0 < ∫ u : ℝ, r u) :
    ∀ᵐ x ∂(normDensityMeasure r),
      cdt1D (fun t ↦ deriv g t * s (g t)) r x =
        if 0 < ∫ u : ℝ, s u then g.symm (cdt1D s r x) else 0 := by
  filter_upwards [ae_cdf_normDensityMeasure_mem_Ioo hr_nonneg hr_int hr_pos] with x hx
  exact cdt1D_comp_diffeo_ite_of_mem_Ioo g hs_nonneg hs_int hx

private theorem upperQuantile_ae_eq_quantile (μ : Measure ℝ) :
    μ.upperQuantile =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] μ.quantile := by
  refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
  filter_upwards [(Measure.monotoneOn_quantile μ).countable_not_continuousWithinAt.ae_notMem
    volume] with u hcu hu
  have hc : ContinuousAt μ.quantile u := by
    by_contra h
    exact hcu ⟨hu, fun h' ↦ h (h'.continuousAt (Ioo_mem_nhds hu.1 hu.2))⟩
  exact Measure.upperQuantile_eq_quantile_of_continuousWithinAt μ hc.continuousWithinAt

/-- Unconditional `ENNReal` Wasserstein-2 embedding for 1D CDT (Property II-B.2):
`∫⁻ x, ‖cdt1D s₁ r x - cdt1D s₂ r x‖ₑ ^ 2 ∂(normDensityMeasure r) = W_2(μ₁, μ₂)^2`. -/
theorem lintegral_enorm_sub_sq_cdt1D {s₁ s₂ r : ℝ → ℝ} (hs₁_nonneg : ∀ t, 0 ≤ s₁ t)
    (hs₁_int : Integrable s₁) (hs₂_nonneg : ∀ t, 0 ≤ s₂ t) (hs₂_int : Integrable s₂)
    (hr_nonneg : ∀ t, 0 ≤ r t) (hr_int : Integrable r) (hr_pos : 0 < ∫ u : ℝ, r u) :
    (∫⁻ x : ℝ, ‖cdt1D s₁ r x - cdt1D s₂ r x‖ₑ ^ (2 : ℝ) ∂(normDensityMeasure r)) =
      TauCeti.wassersteinEDist 2 (normDensityMeasure s₁) (normDensityMeasure s₂) ^ (2 : ℝ) := by
  set μ₁ := normDensityMeasure s₁
  set μ₂ := normDensityMeasure s₂
  set μr := normDensityMeasure r
  have h1 := isProbabilityMeasure_normDensityMeasure hs₁_nonneg hs₁_int
  have h2 := isProbabilityMeasure_normDensityMeasure hs₂_nonneg hs₂_int
  have hr := isProbabilityMeasure_normDensityMeasure hr_nonneg hr_int
  have hnull := nullSingletonClass_normDensityMeasure hr_pos
  have hW2 : TauCeti.wassersteinEDist 2 μ₁ μ₂ ^ (2 : ℝ) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μ₁.quantile u - μ₂.quantile u‖ₑ ^ (2 : ℝ) := by
    simpa using TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub
      (p := (2 : ℝ≥0∞)) one_le_two μ₁ μ₂
  have hae : (fun u ↦ ‖μ₁.upperQuantile u - μ₂.upperQuantile u‖ₑ ^ (2 : ℝ)) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun u ↦ ‖μ₁.quantile u - μ₂.quantile u‖ₑ ^ (2 : ℝ) := by
    filter_upwards [upperQuantile_ae_eq_quantile μ₁, upperQuantile_ae_eq_quantile μ₂] with u h1 h2
    rw [h1, h2]
  have hmeas : Measurable (fun u : ℝ ↦ ‖μ₁.upperQuantile u - μ₂.upperQuantile u‖ₑ ^ (2 : ℝ)) :=
    ((Measure.measurable_upperQuantile μ₁).sub
      (Measure.measurable_upperQuantile μ₂)).eNorm.pow_const 2
  have hmap : Measure.map (cdf μr) μr = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    rw [Measure.cdf_map_eq_volume_restrict μr, MeasureTheory.restrict_Ioo_eq_restrict_Icc]
  rw [hW2, ← lintegral_congr_ae hae, ← hmap, lintegral_map hmeas (cdf μr).mono.measurable]
  rfl

/-- `MemLp 2` membership of `cdt1D s r` under finite second moment of `s`. -/
theorem memLp_cdt1D_two {s r : ℝ → ℝ} (hs_nonneg : ∀ t, 0 ≤ s t) (hs_int : Integrable s)
    (hs_mom : Integrable (fun t : ℝ ↦ s t * t ^ 2)) (hr_nonneg : ∀ t, 0 ≤ r t)
    (hr_int : Integrable r) (hr_pos : 0 < ∫ u : ℝ, r u) :
    MemLp (cdt1D s r) 2 (normDensityMeasure r) := by
  have hs_prob := isProbabilityMeasure_normDensityMeasure hs_nonneg hs_int
  have hr_prob := isProbabilityMeasure_normDensityMeasure hr_nonneg hr_int
  have hr_null := nullSingletonClass_normDensityMeasure hr_pos
  have haesm : AEStronglyMeasurable (cdt1D s r) (normDensityMeasure r) :=
    ((Measure.measurable_upperQuantile _).comp
      (monotone_cdf (normDensityMeasure r)).measurable).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top haesm]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  by_cases hs_pos : 0 < ∫ u : ℝ, s u
  · set μs := normDensityMeasure s
    set μr := normDensityMeasure r
    have hmeas1 : Measurable (fun u : ℝ ↦ ‖μs.upperQuantile u‖ₑ ^ (2 : ℝ)) :=
      (Measure.measurable_upperQuantile μs).eNorm.pow_const 2
    have hmap_r : Measure.map (cdf μr) μr = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
      rw [Measure.cdf_map_eq_volume_restrict μr, MeasureTheory.restrict_Ioo_eq_restrict_Icc]
    have hae1 : (fun u : ℝ ↦ ‖μs.upperQuantile u‖ₑ ^ (2 : ℝ)) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)] fun u : ℝ ↦ ‖μs.quantile u‖ₑ ^ (2 : ℝ) := by
      filter_upwards [upperQuantile_ae_eq_quantile μs] with u hu
      rw [hu]
    have hmeas2 : Measurable (fun y : ℝ ↦ ‖y‖ₑ ^ (2 : ℝ)) :=
      measurable_id.eNorm.pow_const 2
    calc (∫⁻ x : ℝ, ‖cdt1D s r x‖ₑ ^ (2 : ℝ) ∂μr)
        = ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μs.upperQuantile u‖ₑ ^ (2 : ℝ) := by
          rw [← hmap_r, lintegral_map hmeas1 (cdf μr).mono.measurable]
          rfl
      _ = ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μs.quantile u‖ₑ ^ (2 : ℝ) := lintegral_congr_ae hae1
      _ = ∫⁻ y : ℝ, ‖y‖ₑ ^ (2 : ℝ) ∂μs := by
          conv_rhs => rw [← Measure.map_quantile_volume_Ioo μs]
          rw [lintegral_map hmeas2 (Measure.measurable_quantile μs)]
      _ = ∫⁻ y : ℝ, ENNReal.ofReal (s y * y ^ 2 / ∫ u : ℝ, s u) := by
          dsimp only [μs]
          rw [normDensityMeasure_of_pos hs_pos,
            lintegral_withDensity_eq_lintegral_mul₀
              ((hs_int.aemeasurable.div_const _).ennreal_ofReal) hmeas2.aemeasurable]
          congr 1 with y
          rw [Pi.mul_apply, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
            ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg y), Real.norm_eq_abs,
            sq_abs, ← ENNReal.ofReal_mul (div_nonneg (hs_nonneg y) hs_pos.le)]
          congr 1
          ring
      _ < ⊤ := by
          have hint : Integrable (fun y : ℝ ↦ s y * y ^ 2 / ∫ u : ℝ, s u) := hs_mom.div_const _
          have hnn : ∀ y : ℝ, 0 ≤ s y * y ^ 2 / ∫ u : ℝ, s u := fun y ↦
            div_nonneg (mul_nonneg (hs_nonneg y) (sq_nonneg y)) hs_pos.le
          rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
          exact ENNReal.ofReal_lt_top
  · have hzero : (fun x : ℝ ↦ ‖cdt1D s r x‖ₑ ^ (2 : ℝ)) =ᵐ[normDensityMeasure r] 0 := by
      filter_upwards [ae_cdf_normDensityMeasure_mem_Ioo hr_nonneg hr_int hr_pos] with x hx
      rw [Pi.zero_apply, cdt1D_apply, normDensityMeasure_of_nonpos (le_of_not_gt hs_pos),
        upperQuantile_dirac_zero hx.1 hx.2, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
    rw [lintegral_congr_ae hzero, Pi.zero_def, lintegral_zero]
    simp

/-- Real-valued quadratic Wasserstein embedding
`W_2^2(μ₁, μ₂) = ∫ (cdt1D s₁ r - cdt1D s₂ r)^2 ∂μ_r`
for nonnegative signals with finite second moments (Property II-B.2). -/
theorem wassersteinEDist_sq_eq_integral_cdt1D {s₁ s₂ r : ℝ → ℝ}
    (hs₁_nonneg : ∀ t, 0 ≤ s₁ t) (hs₁_int : Integrable s₁)
    (hs₁_mom : Integrable (fun t : ℝ ↦ s₁ t * t ^ 2))
    (hs₂_nonneg : ∀ t, 0 ≤ s₂ t) (hs₂_int : Integrable s₂)
    (hs₂_mom : Integrable (fun t : ℝ ↦ s₂ t * t ^ 2))
    (hr_nonneg : ∀ t, 0 ≤ r t) (hr_int : Integrable r) (hr_pos : 0 < ∫ u : ℝ, r u) :
    (TauCeti.wassersteinEDist 2 (normDensityMeasure s₁) (normDensityMeasure s₂)).toReal ^ 2 =
      ∫ x : ℝ, (cdt1D s₁ r x - cdt1D s₂ r x) ^ 2 ∂(normDensityMeasure r) := by
  have hm1 := memLp_cdt1D_two hs₁_nonneg hs₁_int hs₁_mom hr_nonneg hr_int hr_pos
  have hm2 := memLp_cdt1D_two hs₂_nonneg hs₂_int hs₂_mom hr_nonneg hr_int hr_pos
  have hsub : MemLp (fun x ↦ cdt1D s₁ r x - cdt1D s₂ r x) 2 (normDensityMeasure r) := hm1.sub hm2
  have hsq_int : Integrable (fun x : ℝ ↦ (cdt1D s₁ r x - cdt1D s₂ r x) ^ 2)
      (normDensityMeasure r) := hsub.integrable_sq
  have hlin : (∫⁻ x : ℝ, ‖cdt1D s₁ r x - cdt1D s₂ r x‖ₑ ^ (2 : ℝ) ∂(normDensityMeasure r)) =
      ENNReal.ofReal (∫ x : ℝ, (cdt1D s₁ r x - cdt1D s₂ r x) ^ 2 ∂(normDensityMeasure r)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun x ↦ sq_nonneg _)]
    congr 1 with x
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  have heq := lintegral_enorm_sub_sq_cdt1D hs₁_nonneg hs₁_int hs₂_nonneg hs₂_int
    hr_nonneg hr_int hr_pos
  rw [hlin] at heq
  have htoReal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal (integral_nonneg fun x ↦ sq_nonneg _), ← ENNReal.toReal_rpow,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at htoReal
  exact htoReal.symm

/-- Conversion from `∫ x, f x ∂(normDensityMeasure r)` to Lebesgue integral `∫ x, f x * r x`
when `r` is a probability density (`∫ u, r u = 1`). -/
theorem integral_normDensityMeasure_eq_mul {r : ℝ → ℝ} (hr_nonneg : ∀ t, 0 ≤ r t)
    (hr_int : Integrable r) (hr_one : ∫ u : ℝ, r u = 1) (f : ℝ → ℝ) :
    (∫ x : ℝ, f x ∂(normDensityMeasure r)) = ∫ x : ℝ, f x * r x := by
  have hr_pos : 0 < ∫ u : ℝ, r u := hr_one.symm ▸ zero_lt_one
  rw [normDensityMeasure_of_pos hr_pos]
  have hdens : (fun t ↦ ENNReal.ofReal (r t / ∫ u : ℝ, r u)) = fun t ↦ ENNReal.ofReal (r t) := by
    ext t
    rw [hr_one, div_one]
  rw [hdens, integral_withDensity_eq_integral_toReal_smul₀ hr_int.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hr_nonneg x), smul_eq_mul, mul_comm]

/-- Weighted Lebesgue integral form of Property II-B.2 (`\label{eq: cdtembedding}`,
`main.tex:353`): for a normalized reference probability density `r` (`∫ r = 1`),
`W_2^2(μ₁, μ₂) = ∫ x, ((cdt1D s₁ r x - cdt1D s₂ r x) * √(r x))^2`. -/
theorem wassersteinEDist_sq_eq_weighted_integral_cdt1D {s₁ s₂ r : ℝ → ℝ}
    (hs₁_nonneg : ∀ t, 0 ≤ s₁ t) (hs₁_int : Integrable s₁)
    (hs₁_mom : Integrable (fun t : ℝ ↦ s₁ t * t ^ 2))
    (hs₂_nonneg : ∀ t, 0 ≤ s₂ t) (hs₂_int : Integrable s₂)
    (hs₂_mom : Integrable (fun t : ℝ ↦ s₂ t * t ^ 2))
    (hr_nonneg : ∀ t, 0 ≤ r t) (hr_int : Integrable r) (hr_one : ∫ u : ℝ, r u = 1) :
    (TauCeti.wassersteinEDist 2 (normDensityMeasure s₁) (normDensityMeasure s₂)).toReal ^ 2 =
      ∫ x : ℝ, ((cdt1D s₁ r x - cdt1D s₂ r x) * Real.sqrt (r x)) ^ 2 := by
  have hr_pos : 0 < ∫ u : ℝ, r u := hr_one.symm ▸ zero_lt_one
  rw [wassersteinEDist_sq_eq_integral_cdt1D hs₁_nonneg hs₁_int hs₁_mom hs₂_nonneg hs₂_int
      hs₂_mom hr_nonneg hr_int hr_pos,
    integral_normDensityMeasure_eq_mul hr_nonneg hr_int hr_one]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [mul_pow, Real.sq_sqrt (hr_nonneg x)]

end NormDensityAndCdt

section GenInvAndUniqueness

private theorem pushforward_cdt1D_eq {p r : ℝ → ℝ} (hp_nonneg : ∀ t, 0 ≤ p t)
    (hp_int : Integrable p) (hr_nonneg : ∀ t, 0 ≤ r t) (hr_int : Integrable r)
    (hr_pos : 0 < ∫ u : ℝ, r u) :
    (normDensityMeasure r).map (cdt1D p r) = normDensityMeasure p := by
  set μp := normDensityMeasure p
  set μr := normDensityMeasure r
  have hp_prob := isProbabilityMeasure_normDensityMeasure hp_nonneg hp_int
  have hr_prob := isProbabilityMeasure_normDensityMeasure hr_nonneg hr_int
  have hr_null := nullSingletonClass_normDensityMeasure hr_pos
  have hcomp : cdt1D p r = μp.upperQuantile ∘ cdf μr := rfl
  have hmeas_q : Measurable μp.upperQuantile := Measure.measurable_upperQuantile μp
  have hmeas_c : Measurable (cdf μr) := (monotone_cdf μr).measurable
  rw [hcomp, ← Measure.map_map hmeas_q hmeas_c, Measure.cdf_map_eq_volume_restrict μr,
    ← MeasureTheory.restrict_Ioo_eq_restrict_Icc,
    Measure.map_congr (upperQuantile_ae_eq_quantile μp), Measure.map_quantile_volume_Ioo μp]

/-- Two nonnegative integrable densities `p₁, p₂` with equal total integrals and `μ_r`-a.e.
equal 1D CDTs are Lebesgue-a.e. equal. -/
theorem ae_eq_of_cdt1D_ae_eq {p₁ p₂ r : ℝ → ℝ} (hp₁_nonneg : ∀ t, 0 ≤ p₁ t)
    (hp₁_int : Integrable p₁) (hp₂_nonneg : ∀ t, 0 ≤ p₂ t) (hp₂_int : Integrable p₂)
    (hr_nonneg : ∀ t, 0 ≤ r t) (hr_int : Integrable r) (hr_pos : 0 < ∫ u : ℝ, r u)
    (hmass : (∫ u : ℝ, p₁ u) = ∫ u : ℝ, p₂ u)
    (hcdt : cdt1D p₁ r =ᵐ[normDensityMeasure r] cdt1D p₂ r) :
    p₁ =ᵐ[volume] p₂ := by
  by_cases hp₁_pos : 0 < ∫ u : ℝ, p₁ u
  · have hp₂_pos : 0 < ∫ u : ℝ, p₂ u := hmass ▸ hp₁_pos
    have hmap1 := pushforward_cdt1D_eq hp₁_nonneg hp₁_int hr_nonneg hr_int hr_pos
    have hmap2 := pushforward_cdt1D_eq hp₂_nonneg hp₂_int hr_nonneg hr_int hr_pos
    have hmeas_eq : normDensityMeasure p₁ = normDensityMeasure p₂ := by
      rw [← hmap1, ← hmap2]
      exact Measure.map_congr hcdt
    rw [normDensityMeasure_of_pos hp₁_pos, normDensityMeasure_of_pos hp₂_pos] at hmeas_eq
    let f₁ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (p₁ t / ∫ u : ℝ, p₁ u)
    let f₂ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (p₂ t / ∫ u : ℝ, p₂ u)
    have hf₁_meas : AEMeasurable f₁ volume := (hp₁_int.aemeasurable.div_const _).ennreal_ofReal
    have hf₂_meas : AEMeasurable f₂ volume := (hp₂_int.aemeasurable.div_const _).ennreal_ofReal
    have hrn1 : (volume.withDensity f₁).rnDeriv volume =ᵐ[volume] f₁ :=
      Measure.rnDeriv_withDensity₀ volume hf₁_meas
    have hrn2 : (volume.withDensity f₂).rnDeriv volume =ᵐ[volume] f₂ :=
      Measure.rnDeriv_withDensity₀ volume hf₂_meas
    have hmeas_eq' : volume.withDensity f₁ = volume.withDensity f₂ := hmeas_eq
    have hrn_eq : f₁ =ᵐ[volume] f₂ :=
      hrn1.symm.trans
        ((congrArg (fun μ ↦ Measure.rnDeriv μ volume) hmeas_eq').eventuallyEq.trans hrn2)
    filter_upwards [hrn_eq] with t ht
    dsimp only [f₁, f₂] at ht
    rw [ENNReal.ofReal_eq_ofReal_iff (div_nonneg (hp₁_nonneg t) hp₁_pos.le)
      (div_nonneg (hp₂_nonneg t) hp₂_pos.le), hmass, div_eq_inv_mul, div_eq_inv_mul] at ht
    exact mul_left_cancel₀ (inv_ne_zero hp₂_pos.ne') ht
  · have hp₁_zero_int : (∫ u : ℝ, p₁ u) = 0 :=
      le_antisymm (le_of_not_gt hp₁_pos) (integral_nonneg hp₁_nonneg)
    have hp₂_zero_int : (∫ u : ℝ, p₂ u) = 0 := hmass ▸ hp₁_zero_int
    have hp₁_ae : p₁ =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hp₁_nonneg) hp₁_int).mp hp₁_zero_int
    have hp₂_ae : p₂ =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hp₂_nonneg) hp₂_int).mp hp₂_zero_int
    exact hp₁_ae.trans hp₂_ae.symm

/-- Generalized inverse `f†(y) = inf {x : y < f x}` (`main.tex:490`, matching
`ProbabilityTheory.upperInvCdf` on CDFs via `IsCdf.upperInvCdf_eq_sInf_lt`). -/
noncomputable def genInv (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf {x : ℝ | y < f x}

/-- Function-level unfolding of `genInv`. -/
theorem genInv_def (f : ℝ → ℝ) : genInv f = fun y ↦ sInf {x : ℝ | y < f x} := rfl

/-- Pointwise evaluation of `genInv`. -/
@[simp, grind =]
theorem genInv_apply (f : ℝ → ℝ) (y : ℝ) : genInv f y = sInf {x : ℝ | y < f x} := rfl

/-- The generalized inverse of the zero function vanishes identically. -/
theorem genInv_zero_apply (y : ℝ) : genInv (0 : ℝ → ℝ) y = 0 := by
  rw [genInv_apply]
  by_cases hy : y < 0
  · simp [hy]
  · simp [hy]

/-- Function-level vanishing of `genInv 0`. -/
@[simp]
theorem genInv_zero : genInv (0 : ℝ → ℝ) = 0 :=
  funext genInv_zero_apply

/-- For a zero-mass signal (`∫ u, p u ≤ 0`) and positive `r`, `genInv (cdt1D p r) = 0`. -/
theorem genInv_cdt1D_eq_of_nonpos {p r : ℝ → ℝ} (hp_nonpos : ∫ u : ℝ, p u ≤ 0)
    (hr_pos : ∀ t, 0 < r t) (hr_int : Integrable r) : genInv (cdt1D p r) = 0 := by
  have hcdt : cdt1D p r = 0 := by
    ext x
    obtain ⟨hu0, hu1⟩ := cdf_normDensityMeasure_mem_Ioo hr_pos hr_int x
    rw [cdt1D_apply, normDensityMeasure_of_nonpos hp_nonpos, upperQuantile_dirac_zero hu0 hu1]
    rfl
  rw [hcdt, genInv_zero]

private theorem setOf_lt_cdt1D_subset {p r : ℝ → ℝ} (hp_nonneg : ∀ t, 0 ≤ p t)
    (hp_int : Integrable p) (hp_pos : 0 < ∫ u : ℝ, p u) (hr_pos : ∀ t, 0 < r t)
    (hr_int : Integrable r) (t : ℝ) :
    {x : ℝ | cdf (normDensityMeasure p) t < cdf (normDensityMeasure r) x} ⊆
        {x : ℝ | t < cdt1D p r x} ∧
      {x : ℝ | t < cdt1D p r x} ⊆
        {x : ℝ | cdf (normDensityMeasure p) t ≤ cdf (normDensityMeasure r) x} := by
  have hp_prob := isProbabilityMeasure_normDensityMeasure hp_nonneg hp_int
  have hp_cdf : IsCdf (cdf (normDensityMeasure p)) := inferInstance
  have hp_cont : Continuous (cdf (normDensityMeasure p)) :=
    continuous_cdf_normDensityMeasure hp_nonneg hp_int hp_pos
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨hr0, hr1⟩ := cdf_normDensityMeasure_mem_Ioo hr_pos hr_int x
    rw [Set.mem_ofPred_eq, cdt1D_apply,
      ← upperInvCdf_cdf_eq_upperQuantile (normDensityMeasure p) hr0 hr1]
    exact hp_cdf.lt_upperInvCdf_of_lt hp_cont hr0 hr1 hx
  · obtain ⟨hr0, hr1⟩ := cdf_normDensityMeasure_mem_Ioo hr_pos hr_int x
    rw [Set.mem_ofPred_eq, cdt1D_apply,
      ← upperInvCdf_cdf_eq_upperQuantile (normDensityMeasure p) hr0 hr1] at hx
    exact (hp_cdf.le_upperInvCdf_iff hp_cont hr0 hr1).mp hx.le

/-- When `0 < ∫ p`, `r > 0`, and `F_p(t) ∈ (0, 1)`, `genInv (cdt1D p r) t = cdt1D r p t`. -/
theorem genInv_cdt1D_eq_of_cdf_mem_Ioo {p r : ℝ → ℝ} (hp_nonneg : ∀ t, 0 ≤ p t)
    (hp_int : Integrable p) (hp_pos : 0 < ∫ u : ℝ, p u) (hr_pos : ∀ t, 0 < r t)
    (hr_int : Integrable r) {t : ℝ} (ht : cdf (normDensityMeasure p) t ∈ Set.Ioo (0 : ℝ) 1) :
    genInv (cdt1D p r) t = cdt1D r p t := by
  have hsub := setOf_lt_cdt1D_subset hp_nonneg hp_int hp_pos hr_pos hr_int t
  have hr_nonneg : ∀ u, 0 ≤ r u := fun u ↦ (hr_pos u).le
  have hr_int_pos : 0 < ∫ u : ℝ, r u := integral_pos_of_pos_of_integrable hr_pos hr_int
  have hprob := isProbabilityMeasure_normDensityMeasure hr_nonneg hr_int
  have hnull := nullSingletonClass_normDensityMeasure hr_int_pos
  have hstrict := strictMono_cdf_normDensityMeasure hr_pos hr_int
  set x₀ := cdt1D r p t
  have hFx₀ : cdf (normDensityMeasure r) x₀ = cdf (normDensityMeasure p) t := by
    dsimp only [x₀]
    rw [cdt1D_apply]
    exact Measure.cdf_upperQuantile (normDensityMeasure r) ht.1 ht.2
  have hIoi : Set.Ioi x₀ ⊆ {x : ℝ | t < cdt1D p r x} := fun x hx ↦
    hsub.1 (by dsimp only [Set.mem_ofPred_eq]; rw [← hFx₀]; exact hstrict hx)
  have hIci : {x : ℝ | t < cdt1D p r x} ⊆ Set.Ici x₀ := fun x hx ↦ by
    have hle := hsub.2 hx
    dsimp only [Set.mem_ofPred_eq] at hle
    rw [← hFx₀] at hle
    exact hstrict.le_iff_le.mp hle
  have hne : {x : ℝ | t < cdt1D p r x}.Nonempty := ⟨x₀ + 1, hIoi (lt_add_one x₀)⟩
  rw [genInv_apply]
  refine le_antisymm ?_ (le_csInf hne fun x hx ↦ hIci hx)
  exact le_of_forall_gt_imp_ge_of_dense fun y hy ↦ csInf_le ⟨x₀, fun x hx ↦ hIci hx⟩ (hIoi hy)

/-- When `0 < ∫ p`, `r > 0`, and `F_p(t) = 0`, `genInv (cdt1D p r) t = 0`. -/
theorem genInv_cdt1D_eq_zero_of_cdf_eq_zero {p r : ℝ → ℝ} (hp_nonneg : ∀ t, 0 ≤ p t)
    (hp_int : Integrable p) (hp_pos : 0 < ∫ u : ℝ, p u) (hr_pos : ∀ t, 0 < r t)
    (hr_int : Integrable r) {t : ℝ} (ht : cdf (normDensityMeasure p) t = 0) :
    genInv (cdt1D p r) t = 0 := by
  have hsub := setOf_lt_cdt1D_subset hp_nonneg hp_int hp_pos hr_pos hr_int t
  have huniv : {x : ℝ | t < cdt1D p r x} = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ hsub.1 ?_
    rw [Set.mem_ofPred_eq, ht]
    exact (cdf_normDensityMeasure_mem_Ioo hr_pos hr_int x).1
  rw [genInv_apply, huniv, Real.sInf_univ]

/-- When `0 < ∫ p`, `r > 0`, and `F_p(t) = 1`, `genInv (cdt1D p r) t = 0`. -/
theorem genInv_cdt1D_eq_zero_of_cdf_eq_one {p r : ℝ → ℝ} (hp_nonneg : ∀ t, 0 ≤ p t)
    (hp_int : Integrable p) (hp_pos : 0 < ∫ u : ℝ, p u) (hr_pos : ∀ t, 0 < r t)
    (hr_int : Integrable r) {t : ℝ} (ht : cdf (normDensityMeasure p) t = 1) :
    genInv (cdt1D p r) t = 0 := by
  have hsub := setOf_lt_cdt1D_subset hp_nonneg hp_int hp_pos hr_pos hr_int t
  have hempty : {x : ℝ | t < cdt1D p r x} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
    have hle := hsub.2 hx
    rw [Set.mem_ofPred_eq, ht] at hle
    exact (cdf_normDensityMeasure_mem_Ioo hr_pos hr_int x).2.not_ge hle
  rw [genInv_apply, hempty, Real.sInf_empty]

/-- Pointwise derivative of `cdt1D r p` at `t` when `p ≥ 0`, `0 < ∫ p`, `F_p(t) ∈ (0, 1)`,
and `p` (resp. `r`) is continuous at `t` (resp. `cdt1D r p t`). -/
theorem hasDerivAt_cdt1D_of_cdf_mem_Ioo {p r : ℝ → ℝ} (hp_nonneg : ∀ u, 0 ≤ p u)
    (hp_int : Integrable p) (hp_pos : 0 < ∫ u : ℝ, p u) (hr_pos : ∀ u, 0 < r u)
    (hr_int : Integrable r) {t : ℝ} (ht : cdf (normDensityMeasure p) t ∈ Set.Ioo (0 : ℝ) 1)
    (hpt : ContinuousAt p t) (hrt : ContinuousAt r (cdt1D r p t)) :
    HasDerivAt (cdt1D r p) (((∫ u : ℝ, r u) / r (cdt1D r p t)) * (p t / ∫ u : ℝ, p u)) t := by
  have hr_nonneg : ∀ u, 0 ≤ r u := fun u ↦ (hr_pos u).le
  have hr_int_pos : 0 < ∫ u : ℝ, r u := integral_pos_of_pos_of_integrable hr_pos hr_int
  set u₀ := cdf (normDensityMeasure p) t
  set x := cdt1D r p t
  have hFr : HasDerivAt (cdf (normDensityMeasure r)) (r x / ∫ u : ℝ, r u) x :=
    hasDerivAt_cdf_normDensityMeasure hr_nonneg hr_int hr_int_pos hrt
  have hFp : HasDerivAt (cdf (normDensityMeasure p)) (p t / ∫ u : ℝ, p u) t :=
    hasDerivAt_cdf_normDensityMeasure hp_nonneg hp_int hp_pos hpt
  have hq_cont : ContinuousAt (normDensityMeasure r).upperQuantile u₀ :=
    continuousAt_upperQuantile_of_pos hr_pos hr_int ht.1 ht.2
  have hinv_eq : ∀ᶠ u in 𝓝 u₀,
      cdf (normDensityMeasure r) ((normDensityMeasure r).upperQuantile u) = u := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    have hprob := isProbabilityMeasure_normDensityMeasure hr_nonneg hr_int
    have hnull := nullSingletonClass_normDensityMeasure hr_int_pos
    exact Measure.cdf_upperQuantile (normDensityMeasure r) hu.1 hu.2
  have hFr_ne : r x / ∫ u : ℝ, r u ≠ 0 := div_ne_zero (hr_pos x).ne' hr_int_pos.ne'
  have hq_deriv : HasDerivAt (normDensityMeasure r).upperQuantile ((r x / ∫ u : ℝ, r u)⁻¹) u₀ :=
    HasDerivAt.of_local_left_inverse hq_cont hFr hFr_ne hinv_eq
  rw [inv_div] at hq_deriv
  exact hq_deriv.comp t hFp

/-- Derivative and differentiability of `genInv (cdt1D p r)` at `t` when `p ≥ 0`, `0 < ∫ p`,
`F_p(t) ∈ (0, 1)`, and `p, r` are continuous at `t` and `cdt1D r p t`. -/
theorem hasDerivAt_genInv_cdt1D_of_cdf_mem_Ioo {p r : ℝ → ℝ} (hp_nonneg : ∀ u, 0 ≤ p u)
    (hp_int : Integrable p) (hp_pos : 0 < ∫ u : ℝ, p u) (hr_pos : ∀ u, 0 < r u)
    (hr_int : Integrable r) {t : ℝ} (ht : cdf (normDensityMeasure p) t ∈ Set.Ioo (0 : ℝ) 1)
    (hpt : ContinuousAt p t) (hrt : ContinuousAt r (cdt1D r p t)) :
    HasDerivAt (genInv (cdt1D p r))
      (((∫ u : ℝ, r u) / r (cdt1D r p t)) * (p t / ∫ u : ℝ, p u)) t := by
  have hd := hasDerivAt_cdt1D_of_cdf_mem_Ioo hp_nonneg hp_int hp_pos hr_pos hr_int ht hpt hrt
  have hp_cont := continuous_cdf_normDensityMeasure hp_nonneg hp_int hp_pos
  have hnhd : ∀ᶠ u in 𝓝 t, genInv (cdt1D p r) u = cdt1D r p u := by
    have hmem : (cdf (normDensityMeasure p)) ⁻¹' Set.Ioo (0 : ℝ) 1 ∈ 𝓝 t :=
      (isOpen_Ioo.preimage hp_cont).mem_nhds ht
    filter_upwards [hmem] with u hu
    exact genInv_cdt1D_eq_of_cdf_mem_Ioo hp_nonneg hp_int hp_pos hr_pos hr_int hu
  exact hd.congr_of_eventuallyEq hnhd

/-- Automatic differentiability of `genInv (cdt1D p r)` at `t` when `F_p(t) ∈ (0, 1)`. -/
theorem differentiableAt_genInv_cdt1D_of_cdf_mem_Ioo {p r : ℝ → ℝ} (hp_nonneg : ∀ u, 0 ≤ p u)
    (hp_int : Integrable p) (hp_pos : 0 < ∫ u : ℝ, p u) (hr_pos : ∀ u, 0 < r u)
    (hr_int : Integrable r) {t : ℝ} (ht : cdf (normDensityMeasure p) t ∈ Set.Ioo (0 : ℝ) 1)
    (hpt : ContinuousAt p t) (hrt : ContinuousAt r (cdt1D r p t)) :
    DifferentiableAt ℝ (genInv (cdt1D p r)) t :=
  (hasDerivAt_genInv_cdt1D_of_cdf_mem_Ioo hp_nonneg hp_int hp_pos hr_pos hr_int ht hpt
    hrt).differentiableAt

/-- Automatic differentiability of `genInv (cdt1D p r)` at `t` when `p` vanishes on a
neighborhood of `t`. -/
theorem differentiableAt_genInv_cdt1D_of_eventually_eq_zero {p r : ℝ → ℝ}
    (hp_nonneg : ∀ u, 0 ≤ p u) (hp_int : Integrable p) (hr_pos : ∀ u, 0 < r u)
    (hr_int : Integrable r) {t : ℝ} (hp0 : p =ᶠ[𝓝 t] 0) :
    DifferentiableAt ℝ (genInv (cdt1D p r)) t := by
  by_cases hp_pos : 0 < ∫ u : ℝ, p u
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hp0
    have hp_cdf := isProbabilityMeasure_normDensityMeasure hp_nonneg hp_int
    have hF_const : ∀ u ∈ Metric.ball t δ,
        cdf (normDensityMeasure p) u = cdf (normDensityMeasure p) t := by
      intro u hu
      have hsub_zero : ∀ a b : ℝ, a ∈ Metric.ball t δ → b ∈ Metric.ball t δ → a ≤ b →
          (∫ x in Set.Ioc a b, p x) = 0 := by
        intro a b ha hb _
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        have hx_ball : x ∈ Metric.ball t δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha hb ⊢
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        exact hδ hx_ball
      have hset : ∀ a b : ℝ, a ∈ Metric.ball t δ → b ∈ Metric.ball t δ → a ≤ b →
          cdf (normDensityMeasure p) b = cdf (normDensityMeasure p) a := by
        intro a b ha hb hab
        rw [cdf_normDensityMeasure_eq hp_nonneg hp_int hp_pos b,
          cdf_normDensityMeasure_eq hp_nonneg hp_int hp_pos a]
        have hsplit : (∫ x in Set.Iic a, p x) + (∫ x in Set.Ioc a b, p x) =
            ∫ x in Set.Iic b, p x := by
          rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            hp_int.integrableOn hp_int.integrableOn, Set.Iic_union_Ioc_eq_Iic hab]
        rw [← hsplit, hsub_zero a b ha hb hab, add_zero]
      rcases le_total u t with hut | htu
      · exact (hset u t hu (Metric.mem_ball_self hδ_pos) hut).symm
      · exact hset t u (Metric.mem_ball_self hδ_pos) hu htu
    have hgen_const : ∀ᶠ u in 𝓝 t, genInv (cdt1D p r) u = genInv (cdt1D p r) t := by
      filter_upwards [Metric.ball_mem_nhds t hδ_pos] with u hu
      have hFeq := hF_const u hu
      have hmem := (isCdf_cdf (normDensityMeasure p)).mem_Icc t
      rcases eq_or_lt_of_le hmem.1 with h0 | h0
      · rw [genInv_cdt1D_eq_zero_of_cdf_eq_zero hp_nonneg hp_int hp_pos hr_pos hr_int
            (hFeq.trans h0.symm),
          genInv_cdt1D_eq_zero_of_cdf_eq_zero hp_nonneg hp_int hp_pos hr_pos hr_int h0.symm]
      · rcases eq_or_lt_of_le hmem.2 with h1 | h1
        · rw [genInv_cdt1D_eq_zero_of_cdf_eq_one hp_nonneg hp_int hp_pos hr_pos hr_int
              (hFeq.trans h1),
            genInv_cdt1D_eq_zero_of_cdf_eq_one hp_nonneg hp_int hp_pos hr_pos hr_int h1]
        · rw [genInv_cdt1D_eq_of_cdf_mem_Ioo hp_nonneg hp_int hp_pos hr_pos hr_int
              (hFeq ▸ ⟨h0, h1⟩),
            genInv_cdt1D_eq_of_cdf_mem_Ioo hp_nonneg hp_int hp_pos hr_pos hr_int ⟨h0, h1⟩,
            cdt1D_apply, cdt1D_apply, hFeq]
    exact (differentiableAt_const (genInv (cdt1D p r) t)).congr_of_eventuallyEq hgen_const
  · rw [genInv_cdt1D_eq_of_nonpos (le_of_not_gt hp_pos) hr_pos hr_int]
    exact differentiableAt_const 0

private lemma cdf_eventually_eq_zero_of_continuousAt_genInv {p r : ℝ → ℝ}
    (hp_nonneg : ∀ u, 0 ≤ p u) (hp_int : Integrable p) (hp_pos : 0 < ∫ u : ℝ, p u)
    (hr_pos : ∀ u, 0 < r u) (hr_int : Integrable r) {t : ℝ}
    (hF0 : cdf (normDensityMeasure p) t = 0)
    (hcont : ContinuousAt (genInv (cdt1D p r)) t) :
    ∀ᶠ u in 𝓝 t, cdf (normDensityMeasure p) u = 0 := by
  have hgt : genInv (cdt1D p r) t = 0 :=
    genInv_cdt1D_eq_zero_of_cdf_eq_zero hp_nonneg hp_int hp_pos hr_pos hr_int hF0
  have hnhd1 : ∀ᶠ u in 𝓝 t, (-1 : ℝ) < genInv (cdt1D p r) u := by
    have hlt : genInv (cdt1D p r) t ∈ Set.Ioi (-1 : ℝ) := by rw [hgt]; norm_num
    exact hcont.eventually (isOpen_Ioi.mem_nhds hlt)
  have hr_m1 := cdf_normDensityMeasure_mem_Ioo hr_pos hr_int (-1)
  have hp_cont := continuous_cdf_normDensityMeasure hp_nonneg hp_int hp_pos
  have hnhd2 : ∀ᶠ u in 𝓝 t, cdf (normDensityMeasure p) u < cdf (normDensityMeasure r) (-1) := by
    have hlt : cdf (normDensityMeasure p) t < cdf (normDensityMeasure r) (-1) := by
      rw [hF0]; exact hr_m1.1
    exact hp_cont.continuousAt.eventually (isOpen_Iio.mem_nhds hlt)
  have hp_prob := isProbabilityMeasure_normDensityMeasure hp_nonneg hp_int
  filter_upwards [hnhd1, hnhd2] with u hu1 hu2
  refine le_antisymm ?_ (cdf_nonneg _ u)
  by_contra! hpos_u
  have hu_mem : cdf (normDensityMeasure p) u ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hpos_u, hu2.trans hr_m1.2⟩
  have hgu := genInv_cdt1D_eq_of_cdf_mem_Ioo hp_nonneg hp_int hp_pos hr_pos hr_int hu_mem
  have hr_nonneg : ∀ z, 0 ≤ r z := fun z ↦ (hr_pos z).le
  have hr_int_pos : 0 < ∫ z : ℝ, r z := integral_pos_of_pos_of_integrable hr_pos hr_int
  have hr_prob := isProbabilityMeasure_normDensityMeasure hr_nonneg hr_int
  have hr_null := nullSingletonClass_normDensityMeasure hr_int_pos
  have hFu : cdf (normDensityMeasure r) (genInv (cdt1D p r) u) =
      cdf (normDensityMeasure p) u := by
    rw [hgu, cdt1D_apply]
    exact Measure.cdf_upperQuantile (normDensityMeasure r) hu_mem.1 hu_mem.2
  have hlt_r : cdf (normDensityMeasure r) (genInv (cdt1D p r) u) <
      cdf (normDensityMeasure r) (-1) := hFu.trans_lt hu2
  exact hlt_r.not_ge (monotone_cdf (normDensityMeasure r) hu1.le)

private lemma cdf_eventually_eq_one_of_continuousAt_genInv {p r : ℝ → ℝ}
    (hp_nonneg : ∀ u, 0 ≤ p u) (hp_int : Integrable p) (hp_pos : 0 < ∫ u : ℝ, p u)
    (hr_pos : ∀ u, 0 < r u) (hr_int : Integrable r) {t : ℝ}
    (hF1 : cdf (normDensityMeasure p) t = 1)
    (hcont : ContinuousAt (genInv (cdt1D p r)) t) :
    ∀ᶠ u in 𝓝 t, cdf (normDensityMeasure p) u = 1 := by
  have hgt : genInv (cdt1D p r) t = 0 :=
    genInv_cdt1D_eq_zero_of_cdf_eq_one hp_nonneg hp_int hp_pos hr_pos hr_int hF1
  have hnhd1 : ∀ᶠ u in 𝓝 t, genInv (cdt1D p r) u < 1 := by
    have hlt : genInv (cdt1D p r) t ∈ Set.Iio (1 : ℝ) := by rw [hgt]; norm_num
    exact hcont.eventually (isOpen_Iio.mem_nhds hlt)
  have hr_1 := cdf_normDensityMeasure_mem_Ioo hr_pos hr_int 1
  have hp_cont := continuous_cdf_normDensityMeasure hp_nonneg hp_int hp_pos
  have hnhd2 : ∀ᶠ u in 𝓝 t, cdf (normDensityMeasure r) 1 < cdf (normDensityMeasure p) u := by
    have hlt : cdf (normDensityMeasure r) 1 < cdf (normDensityMeasure p) t := by
      rw [hF1]; exact hr_1.2
    exact hp_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds hlt)
  have hp_prob := isProbabilityMeasure_normDensityMeasure hp_nonneg hp_int
  filter_upwards [hnhd1, hnhd2] with u hu1 hu2
  refine le_antisymm (cdf_le_one _ u) ?_
  by_contra! hlt_u
  have hu_mem : cdf (normDensityMeasure p) u ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hr_1.1.trans hu2, hlt_u⟩
  have hgu := genInv_cdt1D_eq_of_cdf_mem_Ioo hp_nonneg hp_int hp_pos hr_pos hr_int hu_mem
  have hr_nonneg : ∀ z, 0 ≤ r z := fun z ↦ (hr_pos z).le
  have hr_int_pos : 0 < ∫ z : ℝ, r z := integral_pos_of_pos_of_integrable hr_pos hr_int
  have hr_prob := isProbabilityMeasure_normDensityMeasure hr_nonneg hr_int
  have hr_null := nullSingletonClass_normDensityMeasure hr_int_pos
  have hFu : cdf (normDensityMeasure r) (genInv (cdt1D p r) u) =
      cdf (normDensityMeasure p) u := by
    rw [hgu, cdt1D_apply]
    exact Measure.cdf_upperQuantile (normDensityMeasure r) hu_mem.1 hu_mem.2
  have hlt_r : cdf (normDensityMeasure r) 1 <
      cdf (normDensityMeasure r) (genInv (cdt1D p r) u) := hu2.trans_eq hFu.symm
  exact hlt_r.not_ge (monotone_cdf (normDensityMeasure r) hu1.le)

/-- General local density recovery via `genInv (cdt1D p r)`: whenever `p ≥ 0` is integrable,
`r > 0` is integrable, `p` is continuous at `t`, `r` is continuous at `genInv (cdt1D p r) t`, and
`genInv (cdt1D p r)` is continuous at `t` (in particular, differentiable at `t`), we have
`(∫ p / ∫ r) * r (genInv (cdt1D p r) t) * deriv (genInv (cdt1D p r)) t = p t`. -/
theorem genInv_cdt1D_mul_deriv_eq_of_continuousAt {p r : ℝ → ℝ}
    (hr_pos : ∀ u, 0 < r u) (hr_int : Integrable r) (hp_nonneg : ∀ u, 0 ≤ p u)
    (hp_int : Integrable p) {t : ℝ} (hpt : ContinuousAt p t)
    (hrt : ContinuousAt r (genInv (cdt1D p r) t))
    (hcont : ContinuousAt (genInv (cdt1D p r)) t) :
    ((∫ u : ℝ, p u) / ∫ u : ℝ, r u) * r (genInv (cdt1D p r) t) *
        deriv (genInv (cdt1D p r)) t = p t := by
  have hr_int_pos : 0 < ∫ u : ℝ, r u := integral_pos_of_pos_of_integrable hr_pos hr_int
  by_cases hp_pos : 0 < ∫ u : ℝ, p u
  · have hp_prob := isProbabilityMeasure_normDensityMeasure hp_nonneg hp_int
    have hmem := (isCdf_cdf (normDensityMeasure p)).mem_Icc t
    rcases eq_or_lt_of_le hmem.1 with h0 | h0
    · have hnhdF := cdf_eventually_eq_zero_of_continuousAt_genInv hp_nonneg hp_int hp_pos
        hr_pos hr_int h0.symm hcont
      have hnhd_g : ∀ᶠ u in 𝓝 t, genInv (cdt1D p r) u = 0 :=
        hnhdF.mono fun u hu ↦
          genInv_cdt1D_eq_zero_of_cdf_eq_zero hp_nonneg hp_int hp_pos hr_pos hr_int hu
      have hdg : HasDerivAt (genInv (cdt1D p r)) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hnhd_g
      have hFp := hasDerivAt_cdf_normDensityMeasure hp_nonneg hp_int hp_pos hpt
      have hdF : HasDerivAt (cdf (normDensityMeasure p)) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hnhdF
      have hp0 : p t / ∫ u : ℝ, p u = 0 := hFp.unique hdF
      have hpt0 : p t = 0 := (div_eq_zero_iff.mp hp0).resolve_right hp_pos.ne'
      rw [hdg.deriv, mul_zero, hpt0]
    · rcases eq_or_lt_of_le hmem.2 with h1 | h1
      · have hnhdF := cdf_eventually_eq_one_of_continuousAt_genInv hp_nonneg hp_int hp_pos
          hr_pos hr_int h1 hcont
        have hnhd_g : ∀ᶠ u in 𝓝 t, genInv (cdt1D p r) u = 0 :=
          hnhdF.mono fun u hu ↦
            genInv_cdt1D_eq_zero_of_cdf_eq_one hp_nonneg hp_int hp_pos hr_pos hr_int hu
        have hdg : HasDerivAt (genInv (cdt1D p r)) 0 t :=
          (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hnhd_g
        have hFp := hasDerivAt_cdf_normDensityMeasure hp_nonneg hp_int hp_pos hpt
        have hdF : HasDerivAt (cdf (normDensityMeasure p)) 0 t :=
          (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hnhdF
        have hp0 : p t / ∫ u : ℝ, p u = 0 := hFp.unique hdF
        have hpt0 : p t = 0 := (div_eq_zero_iff.mp hp0).resolve_right hp_pos.ne'
        rw [hdg.deriv, mul_zero, hpt0]
      · have ht_ioo : cdf (normDensityMeasure p) t ∈ Set.Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
        have hgeq := genInv_cdt1D_eq_of_cdf_mem_Ioo hp_nonneg hp_int hp_pos hr_pos hr_int ht_ioo
        rw [hgeq] at hrt ⊢
        have hdg := hasDerivAt_genInv_cdt1D_of_cdf_mem_Ioo hp_nonneg hp_int hp_pos hr_pos hr_int
          ht_ioo hpt hrt
        rw [hdg.deriv]
        have hr_ne : r (cdt1D r p t) ≠ 0 := (hr_pos _).ne'
        field_simp [hr_int_pos.ne', hp_pos.ne', hr_ne]
  · have hp_zero_int : (∫ u : ℝ, p u) = 0 :=
      le_antisymm (le_of_not_gt hp_pos) (integral_nonneg hp_nonneg)
    have hp_ae : p =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hp_nonneg) hp_int).mp hp_zero_int
    have hpt0 : p t = 0 := by
      by_contra hne
      have hpos_t : 0 < p t := lt_of_le_of_ne (hp_nonneg t) (Ne.symm hne)
      have hball : ∀ᶠ u in 𝓝 t, 0 < p u := hpt.eventually (isOpen_Ioi.mem_nhds hpos_t)
      obtain ⟨δ, hδ, hδ_pos⟩ := Metric.eventually_nhds_iff.mp hball
      have hsub : Metric.ball t δ ⊆ {u | p u ≠ 0} := fun u hu ↦ (hδ_pos hu).ne'
      have hm_pos : 0 < volume (Metric.ball t δ) := Metric.measure_ball_pos volume t hδ
      have hm_zero : volume {u | p u ≠ 0} = 0 := ae_iff.mp hp_ae
      exact hm_pos.ne' (measure_mono_null hsub hm_zero)
    rw [hp_zero_int, zero_div, zero_mul, zero_mul, hpt0]

/-- Local density recovery via `genInv (cdt1D p r)` assuming differentiability at `t`
(matching the condition of `main.tex:524`). -/
theorem genInv_cdt1D_mul_deriv_eq_of_differentiableAt {p r : ℝ → ℝ}
    (hr_pos : ∀ u, 0 < r u) (hr_int : Integrable r) (hp_nonneg : ∀ u, 0 ≤ p u)
    (hp_int : Integrable p) {t : ℝ} (hpt : ContinuousAt p t)
    (hrt : ContinuousAt r (genInv (cdt1D p r) t))
    (hdiff : DifferentiableAt ℝ (genInv (cdt1D p r)) t) :
    ((∫ u : ℝ, p u) / ∫ u : ℝ, r u) * r (genInv (cdt1D p r) t) *
        deriv (genInv (cdt1D p r)) t = p t :=
  genInv_cdt1D_mul_deriv_eq_of_continuousAt hr_pos hr_int hp_nonneg hp_int hpt hrt
    hdiff.continuousAt

end GenInvAndUniqueness

end Papers.arxiv_2307_15339

