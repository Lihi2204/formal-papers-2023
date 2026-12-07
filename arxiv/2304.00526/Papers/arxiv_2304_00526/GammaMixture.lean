module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nomvelo Karabo Sibisi, "Stable Densities, Fractional Integrals and the Mittag-Leffler Function",
arXiv:2304.00526v3 (2023), https://arxiv.org/abs/2304.00526v3. Original paper copyright (c) 2023
Nomvelo Karabo Sibisi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2304_00526.FractionalStable

import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Gamma Mixtures of Fractional Stable Densities and Three-Parameter Laws

This module formalizes Section 3 (Main Contribution, Part 2: Definition 1 — Gamma-scale mixtures
of fractional integrals of conditional stable densities and their three-parameter representing
measures) of Nomvelo Karabo Sibisi, *Stable Densities, Fractional Integrals and the Mittag-Leffler
Function* (`arXiv:2304.00526v3`).

## Main declarations

- **Gamma mixture and three-parameter representing measure** (Definition 1): `rlMixture`,
  `threeParamDensity`, `threeParamMeasure`, `threeParamMeasureNNReal`,
  `measurable_threeParamDensity`, `threeParamDensity_eq_unitScale`,
  `threeParamMeasure_Iic_zero`, `threeParamMeasure_Iio_zero`,
  `integrableOn_threeParamDensity`, `integral_threeParamDensity_eq`,
  `isFiniteMeasure_threeParamMeasure`, and `isFiniteMeasure_threeParamMeasureNNReal`.
- **Mixture integral representations, scaling, and complete monotonicity**:
  `integrableOn_rlStable_mul_unnormGammaDensity`, `rlMixture_eq_integral_gammaMeasure`,
  `rlMixture_eq_integral_explicit`, `rlMixture_eq_integral_unitScale`, `rlMixture_nonneg`,
  `rlMixture_zero`, `rlMixture_scale_x`, `rlMixture_at_one_eq_laplace`,
  `representsLaplace_threeParamMeasureNNReal`, `isContinuousCompletelyMonotoneOnIoi_rlMixture_one`,
  and `isCompletelyMonotoneOnIoi_rlMixture_one`.
- **Continuity and Laplace transform of the Gamma mixture**: `continuousOn_rlMixture_Ioi`,
  `integrableOn_exp_neg_mul_rlMixture`, and `laplace_rlMixture`.

## Source correspondence

* `MittagLeffler-RL.tex`:
  - `\label{def:RLmixture}`, `\label{eq:RLmixture}`–`\label{eq:R3par2}`: `rlMixture`,
    `threeParamDensity`, `threeParamMeasure`, `threeParamMeasureNNReal`,
    `threeParamDensity_eq_unitScale`, `rlMixture_eq_integral_gammaMeasure`,
    `rlMixture_eq_integral_explicit`, `rlMixture_eq_integral_unitScale`,
    `rlMixture_at_one_eq_laplace`, `representsLaplace_threeParamMeasureNNReal`,
    `isContinuousCompletelyMonotoneOnIoi_rlMixture_one`,
    `isCompletelyMonotoneOnIoi_rlMixture_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_00526

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. Gamma Mixture and Three-Parameter Representing Measure (Definition 1) -/

/-- Gamma-scale mixture of fractional integrals of the conditional stable density:
$M_{\alpha, \mu}^\nu(x \mid \lambda) =
\int_0^\infty \{I_+^\nu f_\alpha(\cdot \mid t)\}(x)\,g(t \mid \mu, \lambda)\,dt$. -/
noncomputable def rlMixture (α ν μ lam x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), rlStable α ν t x * unnormGammaDensity μ lam t

/-- Density of the three-parameter representing distribution $dR_{\alpha, \mu}^\nu(t)$ on
$(0, \infty)$: $r_{\alpha, \mu}^\nu(t) = \Gamma(\mu)^{-1} \{I_+^\nu f_\alpha(\cdot \mid t)\}(1)
t^{\mu - 1}$ for $t > 0$ (and $0$ for $t \le 0$). -/
noncomputable def threeParamDensity (α ν μ t : ℝ) : ℝ :=
  if 0 < t then (Real.Gamma μ)⁻¹ * rlStable α ν t 1 * t ^ (μ - 1) else 0

/-- Three-parameter representing measure $dR_{\alpha, \mu}^\nu(t)$ on $\mathbb{R}$. -/
noncomputable def threeParamMeasure (α ν μ : ℝ) : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (threeParamDensity α ν μ t))

/-- Three-parameter representing measure on $\mathbb{R}_{\ge 0}$ for the Hausdorff–Bernstein–Widder
Laplace-transform interface. -/
noncomputable def threeParamMeasureNNReal (α ν μ : ℝ) : Measure ℝ≥0 :=
  toNNRealMeasure (threeParamMeasure α ν μ)

/-- Definitional unfolding of `rlMixture`. -/
lemma rlMixture_def (α ν μ lam x : ℝ) :
    rlMixture α ν μ lam x = ∫ t in Ioi (0 : ℝ), rlStable α ν t x * unnormGammaDensity μ lam t :=
  rfl

/-- Definitional unfolding of `threeParamDensity`. -/
lemma threeParamDensity_def (α ν μ t : ℝ) :
    threeParamDensity α ν μ t =
      if 0 < t then (Real.Gamma μ)⁻¹ * rlStable α ν t 1 * t ^ (μ - 1) else 0 := rfl

/-- Definitional unfolding of `threeParamMeasure`. -/
lemma threeParamMeasure_def (α ν μ : ℝ) :
    threeParamMeasure α ν μ =
      volume.withDensity (fun t ↦ ENNReal.ofReal (threeParamDensity α ν μ t)) := rfl

/-- Definitional unfolding of `threeParamMeasureNNReal`. -/
lemma threeParamMeasureNNReal_def (α ν μ : ℝ) :
    threeParamMeasureNNReal α ν μ = toNNRealMeasure (threeParamMeasure α ν μ) := rfl

@[simp, grind =]
lemma threeParamDensity_of_pos {α ν μ t : ℝ} (ht : 0 < t) :
    threeParamDensity α ν μ t = (Real.Gamma μ)⁻¹ * rlStable α ν t 1 * t ^ (μ - 1) := by
  rw [threeParamDensity_def, ite_eq_left ht]

@[simp, grind =]
lemma threeParamDensity_of_nonpos {α ν μ t : ℝ} (ht : t ≤ 0) :
    threeParamDensity α ν μ t = 0 := by
  rw [threeParamDensity_def, ite_eq_right (not_lt.mpr ht)]

lemma threeParamDensity_nonneg {α ν μ : ℝ} (hα1 : α ≤ 1) (hν : 0 ≤ ν) (hαν : α = 1 → 0 < ν)
    (hμ : 0 < μ) (t : ℝ) : 0 ≤ threeParamDensity α ν μ t := by
  by_cases ht : 0 < t
  · rw [threeParamDensity_of_pos ht]
    have hG : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
    have hrl : 0 ≤ rlStable α ν t 1 := rlStable_nonneg hα1 hν hαν ht 1
    positivity
  · rw [threeParamDensity_of_nonpos (not_lt.mp ht)]

/-- Measurability of `threeParamDensity α ν μ` for $0 < \alpha \le 1$ and $\nu \ge 0$ (with
$\nu > 0$ when $\alpha = 1$). -/
theorem measurable_threeParamDensity {α ν : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hν : 0 ≤ ν)
    (hαν : α = 1 → 0 < ν) (μ : ℝ) : Measurable (threeParamDensity α ν μ) := by
  have hrl : Measurable (fun t : ℝ ↦ if 0 < t then rlStable α ν t 1 else 0) := by
    have h := (measurable_uncurry_rlStable hα0 hα1 hν hαν).comp
      (measurable_id.prodMk measurable_const : Measurable fun t : ℝ ↦ (t, (1 : ℝ)))
    have heq : (fun t : ℝ ↦ if 0 < t then rlStable α ν t 1 else 0) =
        ((fun p : ℝ × ℝ ↦ if 0 < p.1 ∧ 0 < p.2 then rlStable α ν p.1 p.2 else 0) ∘
          fun t : ℝ ↦ (t, (1 : ℝ))) := by
      ext t
      simp
    rw [heq]
    exact h
  have hmul : Measurable (fun t : ℝ ↦
      if 0 < t then (Real.Gamma μ)⁻¹ * (if 0 < t then rlStable α ν t 1 else 0) * t ^ (μ - 1)
      else 0) :=
    Measurable.ite measurableSet_Ioi
      ((measurable_const.mul hrl).mul (measurable_id.pow_const (μ - 1)))
      measurable_const
  have heq : threeParamDensity α ν μ = fun t : ℝ ↦
      if 0 < t then (Real.Gamma μ)⁻¹ * (if 0 < t then rlStable α ν t 1 else 0) * t ^ (μ - 1)
      else 0 := by
    ext t
    by_cases ht : 0 < t
    · simp [ht]
    · simp [threeParamDensity_of_nonpos (not_lt.mp ht), ht]
  rw [heq]
  exact hmul

/-- Unit-scale density form of `threeParamDensity` (`eq:R3par2`): for $0 < \alpha \le 1$,
$\nu \ge 0$ (with $\nu > 0$ when $\alpha = 1$), $\mu > 0$, and $t > 0$,
$r_{\alpha, \mu}^\nu(t) = \Gamma(\mu)^{-1} \{I_+^\nu f_\alpha(\cdot \mid 1)\}(t^{-1/\alpha})
t^{\mu + (\nu - 1)/\alpha - 1}$. -/
theorem threeParamDensity_eq_unitScale {α ν μ t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hν : 0 ≤ ν)
    (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) (ht : 0 < t) :
    threeParamDensity α ν μ t =
      (Real.Gamma μ)⁻¹ * rlStable α ν 1 (t ^ (-(1 / α))) * t ^ (μ + (ν - 1) / α - 1) := by
  have hGne : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
  rw [threeParamDensity_of_pos ht, rlStable_scale hα0 hα1 hν hαν ht zero_le_one, one_mul]
  have hpow : t ^ ((ν - 1) / α) * t ^ (μ - 1) = t ^ (μ + (ν - 1) / α - 1) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  calc (Real.Gamma μ)⁻¹ * (t ^ ((ν - 1) / α) * rlStable α ν 1 (t ^ (-(1 / α)))) * t ^ (μ - 1)
      = (Real.Gamma μ)⁻¹ * rlStable α ν 1 (t ^ (-(1 / α))) * (t ^ ((ν - 1) / α) * t ^ (μ - 1)) *
          (Real.Gamma μ * (Real.Gamma μ)⁻¹) := by
          rw [mul_inv_cancel₀ hGne, mul_one]; ring
    _ = (Real.Gamma μ)⁻¹ * rlStable α ν 1 (t ^ (-(1 / α))) * t ^ (μ + (ν - 1) / α - 1) := by
          rw [hpow, mul_inv_cancel₀ hGne, mul_one]

/-- `threeParamMeasure α ν μ` assigns zero mass to $(-\infty, 0]$. -/
theorem threeParamMeasure_Iic_zero (α ν μ : ℝ) : threeParamMeasure α ν μ (Iic 0) = 0 := by
  rw [threeParamMeasure_def, withDensity_apply _ measurableSet_Iic]
  refine (setLIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ 0) fun t ht ↦ ?_).trans
    lintegral_zero
  simp [threeParamDensity_of_nonpos ht]

/-- `threeParamMeasure α ν μ` assigns zero mass to $(-\infty, 0)$. -/
theorem threeParamMeasure_Iio_zero (α ν μ : ℝ) : threeParamMeasure α ν μ (Iio 0) = 0 :=
  measure_mono_null Iio_subset_Iic_self (threeParamMeasure_Iic_zero α ν μ)

private lemma setLIntegral_comp_mul_left_Ioi_of_aemeasurable {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) {c : ℝ} (hc : 0 < c) :
    ∫⁻ t in Ioi (0 : ℝ), f (c * t) = ENNReal.ofReal c⁻¹ * ∫⁻ u in Ioi (0 : ℝ), f u := by
  have hcmul : Measurable (fun t : ℝ ↦ c * t) := by fun_prop
  have hsmul : (volume.map (fun t : ℝ ↦ c * t)) = ENNReal.ofReal c⁻¹ • volume := by
    have h := Measure.map_addHaar_smul (volume : Measure ℝ) hc.ne'
    simpa only [smul_eq_mul, Module.finrank_self, pow_one, abs_inv, abs_of_pos hc] using h
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  have hcomp : ∫⁻ t, (Ioi (0 : ℝ)).indicator (fun y ↦ f (c * y)) t =
      ∫⁻ t, (Ioi (0 : ℝ)).indicator f (c * t) := by
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : 0 < t
    · simp [mem_Ioi, ht, mul_pos hc ht]
    · have hct : ¬ 0 < c * t := fun h ↦ ht (pos_of_mul_pos_right h hc.le)
      simp [mem_Ioi, ht, hct]
  rw [hcomp, ← lintegral_map (hf.indicator measurableSet_Ioi) hcmul, hsmul,
    lintegral_smul_measure (μ := volume) (c := ENNReal.ofReal c⁻¹)
      ((Ioi (0 : ℝ)).indicator f)]
  simp only [smul_eq_mul, lintegral_indicator measurableSet_Ioi]


private lemma lintegral_threeParamDensity_eq {α ν μ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hν : 0 ≤ ν) (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (threeParamDensity α ν μ t) =
      ENNReal.ofReal (Real.Gamma (ν + α * μ))⁻¹ := by
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (Real.exp (-p.2) *
      ((if 0 < p.1 ∧ 0 < p.2 then rlStable α ν p.1 p.2 else 0) * unnormGammaDensity μ 0 p.1))
  have hF_meas : Measurable F := by
    refine Measurable.ennreal_ofReal ?_
    exact (Real.measurable_exp.comp measurable_snd.neg).mul
      ((measurable_uncurry_rlStable hα0 hα1 hν hαν).mul
        ((measurable_unnormGammaDensity μ 0).comp measurable_fst))
  let h : ℝ → ℝ≥0∞ := fun x ↦
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (rlStable α ν t x * unnormGammaDensity μ 0 t)
  have hh1 : h 1 = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (threeParamDensity α ν μ t) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [threeParamDensity_of_pos ht, unnormGammaDensity_of_pos ht, zero_mul, neg_zero,
      Real.exp_zero, mul_one]
    congr 1
    ring
  have hh_scale : ∀ {x : ℝ}, 0 < x → h x = ENNReal.ofReal (x ^ (ν + α * μ - 1)) * h 1 := by
    intro x hx
    set c : ℝ := x ^ α
    have hc : 0 < c := Real.rpow_pos_of_pos hx α
    have hfun_eq : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (rlStable α ν (c * t) x * unnormGammaDensity μ 0 (c * t)) =
          ENNReal.ofReal (c ^ ((ν - 1) / α + (μ - 1))) *
            ENNReal.ofReal (rlStable α ν t 1 * unnormGammaDensity μ 0 t) := fun t (ht : 0 < t) ↦ by
      have hct : 0 < c * t := mul_pos hc ht
      have hrl_s : rlStable α ν (c * t) x = c ^ ((ν - 1) / α) * rlStable α ν t 1 :=
        rlStable_mul_rpow_eq hα0 hα1 hν hαν hx ht
      have hgam_s : unnormGammaDensity μ 0 (c * t) = c ^ (μ - 1) * unnormGammaDensity μ 0 t := by
        rw [unnormGammaDensity_of_pos hct, unnormGammaDensity_of_pos ht, zero_mul, zero_mul,
          neg_zero, Real.exp_zero, mul_one, mul_one, Real.mul_rpow hc.le ht.le]
        ring
      have hpow_c : c ^ ((ν - 1) / α) * c ^ (μ - 1) = c ^ ((ν - 1) / α + (μ - 1)) :=
        (Real.rpow_add hc _ _).symm
      rw [hrl_s, hgam_s, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
      congr 1
      rw [← hpow_c]
      ring
    have hf_meas : Measurable (fun u : ℝ ↦
        ENNReal.ofReal ((if 0 < u ∧ 0 < x then rlStable α ν u x else 0) *
          unnormGammaDensity μ 0 u)) :=
      (((measurable_uncurry_rlStable hα0 hα1 hν hαν).comp
        (measurable_id.prodMk measurable_const)).mul
        (measurable_unnormGammaDensity μ 0)).ennreal_ofReal
    have hchg := setLIntegral_comp_mul_left_Ioi_of_aemeasurable hf_meas hc
    have hchg' : ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (rlStable α ν (c * t) x * unnormGammaDensity μ 0 (c * t)) =
        ENNReal.ofReal c⁻¹ * h x := by
      have h1 : ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (rlStable α ν (c * t) x * unnormGammaDensity μ 0 (c * t)) =
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((if 0 < c * t ∧ 0 < x then
            rlStable α ν (c * t) x else 0) * unnormGammaDensity μ 0 (c * t)) :=
        setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
          simp [mul_pos hc ht, hx]
      have h2 : h x = ∫⁻ u in Ioi (0 : ℝ),
          ENNReal.ofReal ((if 0 < u ∧ 0 < x then rlStable α ν u x else 0) *
            unnormGammaDensity μ 0 u) :=
        setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by simp [hu, hx]
      rw [h1, hchg, ← h2]
    have hlhs : ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (rlStable α ν (c * t) x * unnormGammaDensity μ 0 (c * t)) =
        ENNReal.ofReal (c ^ ((ν - 1) / α + (μ - 1))) * h 1 := by
      rw [setLIntegral_congr_fun measurableSet_Ioi hfun_eq,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hsolve :
        h x = ENNReal.ofReal c * (ENNReal.ofReal (c ^ ((ν - 1) / α + (μ - 1))) * h 1) := by
      have hmul_c := congrArg (ENNReal.ofReal c * ·) hchg'
      change ENNReal.ofReal c *
          (∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (rlStable α ν (c * t) x * unnormGammaDensity μ 0 (c * t))) =
        ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * h x) at hmul_c
      have hcancel : ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * h x) = h x := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
          ENNReal.ofReal_one, one_mul]
      rw [hcancel, hlhs] at hmul_c
      exact hmul_c.symm
    rw [hsolve, ← mul_assoc, ← ENNReal.ofReal_mul hc.le]
    congr 2
    dsimp only [c]
    rw [← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    congr 1
    field_simp [hα0.ne']
    ring
  have hway1 : ∫⁻ x in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), F (t, x) =
      ENNReal.ofReal (Real.Gamma (ν + α * μ)) * h 1 := by
    have hinner : ∀ x ∈ Ioi (0 : ℝ),
        (∫⁻ t in Ioi (0 : ℝ), F (t, x)) =
          ENNReal.ofReal (Real.exp (-x) * x ^ (ν + α * μ - 1)) * h 1 := fun x (hx : 0 < x) ↦ by
      have hcongr : ∫⁻ t in Ioi (0 : ℝ), F (t, x) =
          ENNReal.ofReal (Real.exp (-x)) * h x := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        simp only [F, ite_eq_left (And.intro ht hx)]
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [hcongr, hh_scale hx, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      lintegral_mul_const _ (by fun_prop)]
    congr 1
    have hpos_arg : 0 < ν + α * μ := by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (Real.GammaIntegral_convergent hpos_arg)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) ↦ by positivity),
      ← Real.Gamma_eq_integral hpos_arg]
  have hway2 : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ), F (t, x) = 1 := by
    have hinner : ∀ t ∈ Ioi (0 : ℝ),
        (∫⁻ x in Ioi (0 : ℝ), F (t, x)) =
          ENNReal.ofReal (Real.exp (-t) * unnormGammaDensity μ 0 t) := fun t (ht : 0 < t) ↦ by
      have hcongr : ∫⁻ x in Ioi (0 : ℝ), F (t, x) =
          ENNReal.ofReal (unnormGammaDensity μ 0 t) *
            ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(1 * x)) * rlStable α ν t x) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
        simp only [F, ite_eq_left (And.intro ht hx), one_mul]
        rw [← ENNReal.ofReal_mul (unnormGammaDensity_nonneg hμ 0 t)]
        congr 1
        ring
      have hint_x := integrableOn_exp_neg_mul_rlStable hα1 hν hαν ht one_pos
      have hlap_x := laplace_rlStable hα0 hα1 hν hαν ht one_pos
      have hlap_x' :
          ∫ x in Ioi (0 : ℝ), Real.exp (-(1 * x)) * rlStable α ν t x = Real.exp (-t) := by
        simpa only [Real.one_rpow, one_mul, mul_one] using hlap_x
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_x
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦
            mul_nonneg (Real.exp_pos _).le (rlStable_nonneg hα1 hν hαν ht x)),
        hlap_x', ← ENNReal.ofReal_mul (unnormGammaDensity_nonneg hμ 0 t), mul_comm]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hint_t := integrableOn_exp_neg_mul_unnormGammaDensity hμ le_rfl one_pos
    have hlap_t := integral_exp_neg_mul_unnormGammaDensity hμ le_rfl one_pos
    simp only [one_mul, zero_add, Real.one_rpow] at hint_t hlap_t
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
        mul_nonneg (Real.exp_pos _).le (unnormGammaDensity_nonneg hμ 0 t)),
      hlap_t, ENNReal.ofReal_one]
  have hswap : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ), F (t, x) =
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), F (t, x) :=
    lintegral_lintegral_swap hF_meas.aemeasurable
  have heq : ENNReal.ofReal (Real.Gamma (ν + α * μ)) * h 1 = 1 := by
    rw [← hway1, ← hswap, hway2]
  have hGpos : 0 < Real.Gamma (ν + α * μ) := Real.Gamma_pos_of_pos (by positivity)
  have hmul_inv := congrArg (ENNReal.ofReal (Real.Gamma (ν + α * μ))⁻¹ * ·) heq
  change ENNReal.ofReal (Real.Gamma (ν + α * μ))⁻¹ *
      (ENNReal.ofReal (Real.Gamma (ν + α * μ)) * h 1) =
    ENNReal.ofReal (Real.Gamma (ν + α * μ))⁻¹ * 1 at hmul_inv
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hGpos.le), inv_mul_cancel₀ hGpos.ne',
    ENNReal.ofReal_one, one_mul, mul_one] at hmul_inv
  rw [← hh1, hmul_inv]

/-- Half-line integrability of `threeParamDensity α ν μ` on $(0, \infty)$ for $0 < \alpha \le 1$,
$\nu \ge 0$ (with $\nu > 0$ when $\alpha = 1$), and $\mu > 0$. -/
theorem integrableOn_threeParamDensity {α ν μ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hν : 0 ≤ ν)
    (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) :
    IntegrableOn (threeParamDensity α ν μ) (Ioi (0 : ℝ)) volume := by
  refine ⟨(measurable_threeParamDensity hα0 hα1 hν hαν μ).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : ∫⁻ t in Ioi (0 : ℝ), ‖threeParamDensity α ν μ t‖ₑ =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (threeParamDensity α ν μ t) :=
    setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦
      Real.eNorm_eq_ofReal (threeParamDensity_nonneg hα1 hν hαν hμ t)
  rw [heq, lintegral_threeParamDensity_eq hα0 hα1 hν hαν hμ]
  exact ENNReal.ofReal_lt_top

/-- Exact total mass of `threeParamDensity α ν μ` on $(0, \infty)$:
$\int_0^\infty r_{\alpha, \mu}^\nu(t)\,dt = \Gamma(\nu + \alpha \mu)^{-1}$. -/
theorem integral_threeParamDensity_eq {α ν μ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hν : 0 ≤ ν)
    (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) :
    ∫ t in Ioi (0 : ℝ), threeParamDensity α ν μ t = (Real.Gamma (ν + α * μ))⁻¹ := by
  have hint := integrableOn_threeParamDensity hα0 hα1 hν hαν hμ
  have hof := ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ threeParamDensity_nonneg hα1 hν hαν hμ t)
  rw [lintegral_threeParamDensity_eq hα0 hα1 hν hαν hμ] at hof
  have hnn1 : 0 ≤ ∫ t in Ioi (0 : ℝ), threeParamDensity α ν μ t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ ↦ threeParamDensity_nonneg hα1 hν hαν hμ t
  have hnn2 : 0 ≤ (Real.Gamma (ν + α * μ))⁻¹ :=
    inv_nonneg.mpr (Real.Gamma_pos_of_pos (by positivity)).le
  exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hof

/-- `threeParamMeasure α ν μ` is a finite measure for $0 < \alpha \le 1$, $\nu \ge 0$ (with
$\nu > 0$ when $\alpha = 1$), and $\mu > 0$. -/
theorem isFiniteMeasure_threeParamMeasure {α ν μ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hν : 0 ≤ ν)
    (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) :
    IsFiniteMeasure (threeParamMeasure α ν μ) := by
  refine ⟨?_⟩
  rw [threeParamMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hsplit : ∫⁻ t, ENNReal.ofReal (threeParamDensity α ν μ t) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (threeParamDensity α ν μ t) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : 0 < t
    · simp [ht]
    · simp [ht, threeParamDensity_of_nonpos (not_lt.mp ht)]
  rw [hsplit, lintegral_threeParamDensity_eq hα0 hα1 hν hαν hμ]
  exact ENNReal.ofReal_lt_top

/-- `threeParamMeasureNNReal α ν μ` is a finite measure on $\mathbb{R}_{\ge 0}$. -/
theorem isFiniteMeasure_threeParamMeasureNNReal {α ν μ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hν : 0 ≤ ν) (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) :
    IsFiniteMeasure (threeParamMeasureNNReal α ν μ) := by
  let _ := isFiniteMeasure_threeParamMeasure hα0 hα1 hν hαν hμ
  rw [threeParamMeasureNNReal_def]
  infer_instance

/-- Integrability of the mixture integrand $t \mapsto \{I_+^\nu f_\alpha(\cdot \mid t)\}(x)
g(t \mid \mu, \lambda)$ on $(0, \infty)$ for $0 < \alpha \le 1$, $\nu \ge 0$ (with $\nu > 0$
when $\alpha = 1$), $\mu > 0$, $\lambda \ge 0$, and $x > 0$. -/
theorem integrableOn_rlStable_mul_unnormGammaDensity {α ν μ lam x : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hν : 0 ≤ ν) (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) (hlam : 0 ≤ lam) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ rlStable α ν t x * unnormGammaDensity μ lam t)
      (Ioi (0 : ℝ)) volume := by
  set c : ℝ := x ^ α
  have hc : 0 < c := Real.rpow_pos_of_pos hx α
  have hmeas_rl : Measurable (fun t : ℝ ↦ if 0 < t then rlStable α ν t x else 0) := by
    have h := (measurable_uncurry_rlStable hα0 hα1 hν hαν).comp
      (measurable_id.prodMk measurable_const : Measurable fun t : ℝ ↦ (t, x))
    have heq : (fun t : ℝ ↦ if 0 < t then rlStable α ν t x else 0) =
        ((fun p : ℝ × ℝ ↦ if 0 < p.1 ∧ 0 < p.2 then rlStable α ν p.1 p.2 else 0) ∘
          fun t : ℝ ↦ (t, x)) := by
      ext t
      simp [hx]
    rw [heq]
    exact h
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ rlStable α ν t x * unnormGammaDensity μ lam t)
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine (hmeas_rl.mul (measurable_unnormGammaDensity μ lam)).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    simp [ht]
  have hbase_t : IntegrableOn (fun t : ℝ ↦ threeParamDensity α ν μ (t * c⁻¹))
      (Ioi (0 : ℝ)) volume := by
    have hind := ((integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_threeParamDensity hα0 hα1 hν hαν hμ)).comp_mul_right' (inv_ne_zero hc.ne')
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine hind.congr (ae_of_all _ fun t ↦ ?_)
    by_cases ht : 0 < t
    · simp [mem_Ioi, ht, mul_pos ht (inv_pos.mpr hc)]
    · have htc : ¬ 0 < t * c⁻¹ := fun h ↦ ht (pos_of_mul_pos_left h (inv_nonneg.mpr hc.le))
      simp [mem_Ioi, ht, htc]
  have hdom : IntegrableOn
      (fun t : ℝ ↦ c ^ ((ν - 1) / α + (μ - 1)) * threeParamDensity α ν μ (t * c⁻¹))
      (Ioi (0 : ℝ)) volume := hbase_t.const_mul _
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have htc : 0 < t * c⁻¹ := mul_pos ht (inv_pos.mpr hc)
  have hnn : 0 ≤ rlStable α ν t x * unnormGammaDensity μ lam t :=
    mul_nonneg (rlStable_nonneg hα1 hν hαν ht x) (unnormGammaDensity_nonneg hμ lam t)
  rw [Real.norm_of_nonneg hnn]
  have hle_exp : unnormGammaDensity μ lam t ≤ unnormGammaDensity μ 0 t := by
    rw [unnormGammaDensity_of_pos ht, unnormGammaDensity_of_pos ht, zero_mul, neg_zero,
      Real.exp_zero, mul_one]
    have hG : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith))
  calc rlStable α ν t x * unnormGammaDensity μ lam t
      ≤ rlStable α ν t x * unnormGammaDensity μ 0 t :=
        mul_le_mul_of_nonneg_left hle_exp (rlStable_nonneg hα1 hν hαν ht x)
    _ = c ^ ((ν - 1) / α + (μ - 1)) * threeParamDensity α ν μ (t * c⁻¹) := by
        have ht_eq : t = c * (t * c⁻¹) := by field_simp [hc.ne']
        have hrl_s : rlStable α ν t x = c ^ ((ν - 1) / α) * rlStable α ν (t * c⁻¹) 1 := by
          conv_lhs => rw [ht_eq]
          exact rlStable_mul_rpow_eq hα0 hα1 hν hαν hx htc
        have hgam_s :
            unnormGammaDensity μ 0 t = c ^ (μ - 1) * (Real.Gamma μ)⁻¹ * (t * c⁻¹) ^ (μ - 1) := by
          rw [unnormGammaDensity_of_pos ht, zero_mul, neg_zero, Real.exp_zero, mul_one]
          conv_lhs => rw [ht_eq]
          rw [Real.mul_rpow hc.le htc.le]
          ring
        rw [hrl_s, hgam_s, threeParamDensity_of_pos htc, Real.rpow_add hc]
        ring

/-- Measure-integral form of `rlMixture` (`eq:RLmixture`):
$M_{\alpha, \mu}^\nu(x \mid \lambda) =
\int \{I_+^\nu f_\alpha(\cdot \mid t)\}(x)\,dG(t \mid \mu, \lambda)$. -/
theorem rlMixture_eq_integral_gammaMeasure {α ν μ lam x : ℝ} (hμ : 0 < μ) :
    rlMixture α ν μ lam x = ∫ t, rlStable α ν t x ∂(unnormGammaMeasure μ lam) := by
  rw [rlMixture_def, unnormGammaMeasure_def,
    integral_withDensity_ofReal_eq_setIntegral_Ioi (measurable_unnormGammaDensity μ lam)
      (unnormGammaDensity_nonneg hμ lam) (fun _ ht ↦ unnormGammaDensity_of_nonpos ht)]

/-- Explicit integral form of `rlMixture` (`eq:RLmixture1`): for $\mu > 0$ and $\lambda \ge 0$,
$M_{\alpha, \mu}^\nu(x \mid \lambda) =
\Gamma(\mu)^{-1} \int_0^\infty \{I_+^\nu f_\alpha(\cdot \mid t)\}(x)\,t^{\mu - 1}
e^{-\lambda t}\,dt$. -/
theorem rlMixture_eq_integral_explicit {α ν μ lam x : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam) :
    rlMixture α ν μ lam x =
      (Real.Gamma μ)⁻¹ *
        ∫ t in Ioi (0 : ℝ), rlStable α ν t x * t ^ (μ - 1) * Real.exp (-(lam * t)) := by
  have hGne : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
  rw [rlMixture_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hle : Real.exp (-(lam * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam ht.le))
  have hunit : Real.Gamma μ * (Real.Gamma μ)⁻¹ = 1 := mul_inv_cancel₀ hGne
  rw [unnormGammaDensity_of_pos ht]
  calc rlStable α ν t x * ((Real.Gamma μ)⁻¹ * t ^ (μ - 1) * Real.exp (-(lam * t)))
      = (Real.Gamma μ)⁻¹ *
          (rlStable α ν t x * t ^ (μ - 1) * min (Real.exp (-(lam * t))) 1) *
          (Real.Gamma μ * (Real.Gamma μ)⁻¹) := by
          rw [min_eq_left hle, hunit, mul_one]; ring
    _ = (Real.Gamma μ)⁻¹ * (rlStable α ν t x * t ^ (μ - 1) * Real.exp (-(lam * t))) := by
          rw [min_eq_left hle, hunit, mul_one]

/-- Unit-scale integral form of `rlMixture` (`eq:RLmixture2`): for $0 < \alpha \le 1$,
$\nu \ge 0$ (with $\nu > 0$ when $\alpha = 1$), $\mu > 0$, $\lambda \ge 0$, and $x \ge 0$,
$M_{\alpha, \mu}^\nu(x \mid \lambda) = \Gamma(\mu)^{-1} \int_0^\infty
\{I_+^\nu f_\alpha(\cdot \mid 1)\}(x t^{-1/\alpha}) t^{\mu + (\nu - 1)/\alpha - 1}
e^{-\lambda t}\,dt$. -/
theorem rlMixture_eq_integral_unitScale {α ν μ lam x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hν : 0 ≤ ν) (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    rlMixture α ν μ lam x =
      (Real.Gamma μ)⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          rlStable α ν 1 (x * t ^ (-(1 / α))) * t ^ (μ + (ν - 1) / α - 1) *
            Real.exp (-(lam * t)) := by
  rw [rlMixture_eq_integral_explicit hμ hlam]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [rlStable_scale hα0 hα1 hν hαν ht hx]
  have hpow : t ^ ((ν - 1) / α) * t ^ (μ - 1) = t ^ (μ + (ν - 1) / α - 1) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  rw [← hpow]
  ring

/-- Nonnegativity of `rlMixture α ν μ lam x`. -/
theorem rlMixture_nonneg {α ν μ : ℝ} (hα1 : α ≤ 1) (hν : 0 ≤ ν) (hαν : α = 1 → 0 < ν)
    (hμ : 0 < μ) (lam x : ℝ) : 0 ≤ rlMixture α ν μ lam x := by
  rw [rlMixture_def]
  exact setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦
    mul_nonneg (rlStable_nonneg hα1 hν hαν ht x) (unnormGammaDensity_nonneg hμ lam t)

/-- Vanishing of `rlMixture α ν μ lam 0 = 0` for $0 < \alpha \le 1$ and $\nu \ge 0$. -/
@[simp, grind =]
theorem rlMixture_zero {α ν : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hν : 0 ≤ ν) (μ lam : ℝ) :
    rlMixture α ν μ lam 0 = 0 := by
  rw [rlMixture_def]
  have hzero : ∫ t in Ioi (0 : ℝ), rlStable α ν t 0 * unnormGammaDensity μ lam t =
      ∫ _ in Ioi (0 : ℝ), (0 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      rw [rlStable_zero_right hα0 hα1 hν ht, zero_mul]
  rw [hzero, integral_zero]

/-- Homogeneity in $x$ for `rlMixture`: for $0 < \alpha \le 1$, $\nu \ge 0$ (with $\nu > 0$ when
$\alpha = 1$), $\mu > 0$, $\lambda \ge 0$, and $x > 0$,
$M_{\alpha, \mu}^\nu(x \mid \lambda) =
x^{\nu + \alpha \mu - 1} M_{\alpha, \mu}^\nu(1 \mid \lambda x^\alpha)$. -/
theorem rlMixture_scale_x {α ν μ lam x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hν : 0 ≤ ν)
    (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) (hlam : 0 ≤ lam) (hx : 0 < x) :
    rlMixture α ν μ lam x = x ^ (ν + α * μ - 1) * rlMixture α ν μ (lam * x ^ α) 1 := by
  set c : ℝ := x ^ α
  have hc : 0 < c := Real.rpow_pos_of_pos hx α
  have hG : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
  rw [rlMixture_def, rlMixture_def]
  have hchg := MeasureTheory.integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ rlStable α ν t x * unnormGammaDensity μ lam t) 0 hc
  simp only [mul_zero, smul_eq_mul] at hchg
  have hsolve : ∫ t in Ioi (0 : ℝ), rlStable α ν t x * unnormGammaDensity μ lam t =
      c * ∫ u in Ioi (0 : ℝ), rlStable α ν (c * u) x * unnormGammaDensity μ lam (c * u) := by
    have hmul := congrArg (c * ·) hchg
    change c * ∫ u in Ioi (0 : ℝ), rlStable α ν (c * u) x * unnormGammaDensity μ lam (c * u) =
        c * (c⁻¹ * ∫ t in Ioi (0 : ℝ), rlStable α ν t x * unnormGammaDensity μ lam t) at hmul
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul
    exact hmul.symm
  rw [hsolve, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  have hcu : 0 < c * u := mul_pos hc hu
  have hrl_s : rlStable α ν (c * u) x = c ^ ((ν - 1) / α) * rlStable α ν u 1 :=
    rlStable_mul_rpow_eq hα0 hα1 hν hαν hx hu
  have hgam_s : unnormGammaDensity μ lam (c * u) =
      c ^ (μ - 1) * unnormGammaDensity μ (lam * c) u := by
    rw [unnormGammaDensity_of_pos hcu, unnormGammaDensity_of_pos hu, Real.mul_rpow hc.le hu.le]
    have hle : Real.exp (-(lam * (c * u))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam hcu.le))
    have hunit : Real.Gamma μ * (Real.Gamma μ)⁻¹ = 1 := mul_inv_cancel₀ hG.ne'
    have hexp : lam * (c * u) = lam * c * u := by ring
    calc (Real.Gamma μ)⁻¹ * (c ^ (μ - 1) * u ^ (μ - 1)) * Real.exp (-(lam * (c * u)))
        = (c ^ (μ - 1) * ((Real.Gamma μ)⁻¹ * u ^ (μ - 1) * min (Real.exp (-(lam * c * u))) 1)) *
            (Real.Gamma μ * (Real.Gamma μ)⁻¹) := by
            rw [hexp, min_eq_left (by simpa only [hexp] using hle), hunit, mul_one]; ring
      _ = c ^ (μ - 1) * ((Real.Gamma μ)⁻¹ * u ^ (μ - 1) * Real.exp (-(lam * c * u))) := by
            rw [min_eq_left (by simpa only [hexp] using hle), hunit, mul_one]
  have hpow_c : c * c ^ ((ν - 1) / α) * c ^ (μ - 1) = x ^ (ν + α * μ - 1) := by
    have h1 : c * c ^ ((ν - 1) / α) * c ^ (μ - 1) = c ^ (1 + (ν - 1) / α + (μ - 1)) := by
      rw [Real.rpow_add hc, Real.rpow_add hc, Real.rpow_one]
    rw [h1]
    dsimp only [c]
    rw [← Real.rpow_mul hx.le]
    congr 1
    field_simp [hα0.ne']
    ring
  rw [hrl_s, hgam_s, ← hpow_c]
  ring

/-- Laplace-transform representation of $M_{\alpha, \mu}^\nu(1 \mid \lambda)$ (`eq:mix3par`):
for $0 < \alpha \le 1$, $\nu \ge 0$ (with $\nu > 0$ when $\alpha = 1$), $\mu > 0$, and
$\lambda \in \mathbb{R}$,
$M_{\alpha, \mu}^\nu(1 \mid \lambda) = \int e^{-\lambda t}\,dR_{\alpha, \mu}^\nu(t)$. -/
theorem rlMixture_at_one_eq_laplace {α ν μ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hν : 0 ≤ ν)
    (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) (lam : ℝ) :
    rlMixture α ν μ lam 1 = ∫ t, Real.exp (-(lam * t)) ∂(threeParamMeasure α ν μ) := by
  rw [threeParamMeasure_def,
    integral_withDensity_ofReal_eq_setIntegral_Ioi
      (measurable_threeParamDensity hα0 hα1 hν hαν μ)
      (threeParamDensity_nonneg hα1 hν hαν hμ)
      (fun _ ht ↦ threeParamDensity_of_nonpos ht),
    rlMixture_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [unnormGammaDensity_of_pos ht, threeParamDensity_of_pos ht]
  ring

/-- `threeParamMeasureNNReal α ν μ` represents `lam ↦ rlMixture α ν μ lam 1` via
`TauCeti.RepresentsLaplace`. -/
theorem representsLaplace_threeParamMeasureNNReal {α ν μ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hν : 0 ≤ ν) (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) :
    TauCeti.RepresentsLaplace (threeParamMeasureNNReal α ν μ)
      (fun lam ↦ rlMixture α ν μ lam 1) := by
  rw [TauCeti.representsLaplace_iff]
  refine ⟨isFiniteMeasure_threeParamMeasureNNReal hα0 hα1 hν hαν hμ, fun lam _ ↦ ?_⟩
  rw [threeParamMeasureNNReal_def,
    laplaceTransform_toNNRealMeasure (threeParamMeasure_Iio_zero α ν μ),
    rlMixture_at_one_eq_laplace hα0 hα1 hν hαν hμ lam]

/-- Complete monotonicity on $[0, \infty)$ (continuous on $[0, \infty)$ and completely monotone
on $(0, \infty)$) of $\lambda \mapsto M_{\alpha, \mu}^\nu(1 \mid \lambda)$. -/
theorem isContinuousCompletelyMonotoneOnIoi_rlMixture_one {α ν μ : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hν : 0 ≤ ν) (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun lam ↦ rlMixture α ν μ lam 1) :=
  (representsLaplace_threeParamMeasureNNReal hα0 hα1 hν hαν hμ).isContinuousCompletelyMonotoneOnIoi

/-- Complete monotonicity on $(0, \infty)$ of $\lambda \mapsto M_{\alpha, \mu}^\nu(1 \mid \lambda)$.
-/
theorem isCompletelyMonotoneOnIoi_rlMixture_one {α ν μ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hν : 0 ≤ ν) (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) :
    TauCeti.IsCompletelyMonotoneOnIoi (fun lam ↦ rlMixture α ν μ lam 1) :=
  (isContinuousCompletelyMonotoneOnIoi_rlMixture_one hα0 hα1 hν hαν hμ).isCompletelyMonotoneOnIoi

/-- Continuity of $x \mapsto M_{\alpha, \mu}^\nu(x \mid \lambda)$ on $(0, \infty)$ for
$0 < \alpha \le 1$, $\nu \ge 0$ (with $\nu > 0$ when $\alpha = 1$), $\mu > 0$, and
$\lambda \ge 0$. -/
theorem continuousOn_rlMixture_Ioi {α ν μ lam : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hν : 0 ≤ ν)
    (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) (hlam : 0 ≤ lam) :
    ContinuousOn (rlMixture α ν μ lam) (Ioi (0 : ℝ)) := by
  have hcm := isContinuousCompletelyMonotoneOnIoi_rlMixture_one hα0 hα1 hν hαν hμ
  have hcont_one : ContinuousOn (fun u ↦ rlMixture α ν μ u 1) (Ici (0 : ℝ)) := hcm.continuousOn
  have hpow1 : ContinuousOn (fun x : ℝ ↦ x ^ (ν + α * μ - 1)) (Ioi (0 : ℝ)) :=
    continuousOn_id.rpow_const fun x (hx : 0 < x) ↦ Or.inl hx.ne'
  have harg : ContinuousOn (fun x : ℝ ↦ lam * x ^ α) (Ioi (0 : ℝ)) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun x (hx : 0 < x) ↦ Or.inl hx.ne')
  have hmaps : MapsTo (fun x : ℝ ↦ lam * x ^ α) (Ioi (0 : ℝ)) (Ici (0 : ℝ)) := fun x (hx : 0 < x) ↦
    mul_nonneg hlam (Real.rpow_nonneg hx.le α)
  refine (hpow1.mul (hcont_one.comp harg hmaps)).congr fun x (hx : 0 < x) ↦ ?_
  exact rlMixture_scale_x hα0 hα1 hν hαν hμ hlam hx

private lemma lintegral_exp_neg_mul_rlMixture {α ν μ lam s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hν : 0 ≤ ν) (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) (hlam : 0 ≤ lam) (hs : 0 < s) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x)) * rlMixture α ν μ lam x) =
      ENNReal.ofReal (s ^ (-ν) / (lam + s ^ α) ^ μ) := by
  let G : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (Real.exp (-(s * p.1)) *
      ((if 0 < p.2 ∧ 0 < p.1 then rlStable α ν p.2 p.1 else 0) * unnormGammaDensity μ lam p.2))
  have hG_meas : Measurable G := by
    refine Measurable.ennreal_ofReal ?_
    exact (Real.measurable_exp.comp (measurable_const.mul measurable_fst).neg).mul
      (((measurable_uncurry_rlStable hα0 hα1 hν hαν).comp
          (measurable_snd.prodMk measurable_fst)).mul
        ((measurable_unnormGammaDensity μ lam).comp measurable_snd))
  have hleft : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x)) * rlMixture α ν μ lam x) =
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), G (x, t) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have hint_t := integrableOn_rlStable_mul_unnormGammaDensity hα0 hα1 hν hαν hμ hlam hx
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, rlMixture_def,
      ofReal_integral_eq_lintegral_ofReal hint_t
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦
          mul_nonneg (rlStable_nonneg hα1 hν hαν ht x) (unnormGammaDensity_nonneg hμ lam t)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp only [G, ite_eq_left (And.intro ht hx)]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hright : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ), G (x, t) =
      ENNReal.ofReal (s ^ (-ν) / (lam + s ^ α) ^ μ) := by
    have hinner : ∀ t ∈ Ioi (0 : ℝ),
        (∫⁻ x in Ioi (0 : ℝ), G (x, t)) =
          ENNReal.ofReal (s ^ (-ν)) *
            ENNReal.ofReal (Real.exp (-(s ^ α * t)) * unnormGammaDensity μ lam t) :=
        fun t (ht : 0 < t) ↦ by
      have hcongr : ∫⁻ x in Ioi (0 : ℝ), G (x, t) =
          ENNReal.ofReal (unnormGammaDensity μ lam t) *
            ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x)) * rlStable α ν t x) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
        simp only [G, ite_eq_left (And.intro ht hx)]
        rw [← ENNReal.ofReal_mul (unnormGammaDensity_nonneg hμ lam t)]
        congr 1
        ring
      have hint_x := integrableOn_exp_neg_mul_rlStable hα1 hν hαν ht hs
      have hlap_x := laplace_rlStable hα0 hα1 hν hαν ht hs
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_x
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦
            mul_nonneg (Real.exp_pos _).le (rlStable_nonneg hα1 hν hαν ht x)),
        hlap_x, ← ENNReal.ofReal_mul (unnormGammaDensity_nonneg hμ lam t),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
      congr 1
      rw [mul_left_comm, mul_comm (unnormGammaDensity μ lam t), mul_comm t (s ^ α)]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs α
    have hint_t := integrableOn_exp_neg_mul_unnormGammaDensity hμ hlam hsα
    have hlap_t := integral_exp_neg_mul_unnormGammaDensity hμ hlam hsα
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
          mul_nonneg (Real.exp_pos _).le (unnormGammaDensity_nonneg hμ lam t)),
      hlap_t, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _),
      Real.rpow_neg (by positivity : 0 ≤ lam + s ^ α), div_eq_mul_inv]
  rw [hleft, lintegral_lintegral_swap hG_meas.aemeasurable, hright]

/-- Exponential integrability of `rlMixture α ν μ lam` on $(0, \infty)$ for all $s > 0$. -/
theorem integrableOn_exp_neg_mul_rlMixture {α ν μ lam s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hν : 0 ≤ ν) (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) (hlam : 0 ≤ lam) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * rlMixture α ν μ lam x)
      (Ioi (0 : ℝ)) volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-(s * x)) * rlMixture α ν μ lam x)
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
      (continuousOn_rlMixture_Ioi hα0 hα1 hν hαν hμ hlam)).aestronglyMeasurable measurableSet_Ioi
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have heq : ∫⁻ x in Ioi (0 : ℝ), ‖Real.exp (-(s * x)) * rlMixture α ν μ lam x‖ₑ =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x)) * rlMixture α ν μ lam x) :=
    setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦
      Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le (rlMixture_nonneg hα1 hν hαν hμ lam x))
  rw [heq, lintegral_exp_neg_mul_rlMixture hα0 hα1 hν hαν hμ hlam hs]
  exact ENNReal.ofReal_lt_top

/-- Exact Laplace transform of `rlMixture α ν μ lam` for all $s > 0$:
$\int_0^\infty e^{-sx} M_{\alpha, \mu}^\nu(x \mid \lambda)\,dx =
s^{-\nu} / (\lambda + s^\alpha)^\mu$. -/
theorem laplace_rlMixture {α ν μ lam s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hν : 0 ≤ ν)
    (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) (hlam : 0 ≤ lam) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * rlMixture α ν μ lam x =
      s ^ (-ν) / (lam + s ^ α) ^ μ := by
  have hint := integrableOn_exp_neg_mul_rlMixture hα0 hα1 hν hαν hμ hlam hs
  have hof := ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦
      mul_nonneg (Real.exp_pos _).le (rlMixture_nonneg hα1 hν hαν hμ lam x))
  rw [lintegral_exp_neg_mul_rlMixture hα0 hα1 hν hαν hμ hlam hs] at hof
  have hnn1 : 0 ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * rlMixture α ν μ lam x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ ↦
      mul_nonneg (Real.exp_pos _).le (rlMixture_nonneg hα1 hν hαν hμ lam x)
  have hnn2 : 0 ≤ s ^ (-ν) / (lam + s ^ α) ^ μ := by positivity
  exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hof


end Papers.arxiv_2304_00526
