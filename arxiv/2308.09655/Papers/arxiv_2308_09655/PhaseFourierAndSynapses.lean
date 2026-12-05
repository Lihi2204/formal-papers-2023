module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Coombes, Mustafa Sayli, Rüdiger
   Thul, Rachel Nicks, Mason A Porter, Yi Ming Lai, "Oscillatory Networks: Insights from
   Piecewise-Linear Modeling", arXiv:2308.09655v1, https://arxiv.org/abs/2308.09655v1, DOI:
   https://doi.org/10.1137/22m1534365. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2308_09655.PhaseNetworks

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Fourier Representations of Phase Interactions and Alpha-Synapse Filtering

This module formalizes the Fourier-analytic interaction representations and synaptic filtering
results from Section 4 of Stephen Coombes, Mustafa Şayli, Rüdiger Thul, Rachel Nicks,
Mason A. Porter, and Yi Ming Lai, *"Oscillatory networks: Insights from piecewise-linear
modeling"* (`arXiv:2308.09655`):

1. **Fourier expansions of `phaseInteractionFn`** (Section 4, lines 797, 825–827): exact
   `fourierCoeffOn` convolution formula for separable Hadamard coupling
   (`fourierCoeff_phaseInteractionFn_separable`), coordinate-projected diffusive voltage coupling
   (`voltageDiffG`), exact nonzero Fourier modes (`fourierCoeff_phaseInteractionFn_voltageDiff`),
   and pointwise Fourier series representation
   $H(\theta) = \sum_{n \in \mathbb{Z}} \mathcal{Z}^v_n v_{-n} (e^{-i n \theta} - 1)$
   (`hasSum_phaseInteractionFn_voltageDiff`).
2. **Causal alpha-function synaptic filtering** (Section 4.2, `\label{eventsynapse}`,
   `\label{alphafunction}`, lines 1006–1040): the alpha filter (`alphaFilter`), unit $L^1$
   normalization (`alphaFilter_integral_eq_one`), exact Fourier transform
   $\alpha^2 / (\alpha + 2\pi i k)^2$ (`alphaFilter_fourier_eq`), event-driven synaptic
   phase-interaction function (`synapticH`), phase-coordinate representation
   (`synapticH_eq_phase_integral`), $2\pi$-periodicity (`periodic_synapticH`), exact complex
   `fourierCoeffOn` coefficients (`fourierCoeff_synapticH_eq`), and $\alpha \to \infty$ pulsatile
   limit (`tendsto_synapticH_atTop`).

## Main declarations

- `fourierCoeff_phaseInteractionFn_separable`, `voltageDiffG`, `voltageDiffG_apply`,
  `fourierCoeff_phaseInteractionFn_voltageDiff`, `hasSum_phaseInteractionFn_voltageDiff`,
  `erratum_fourierCoeff_phaseInteractionFn_index_sign`,
  `erratum_phaseInteractionFn_voltageDiff_two_pi_exp`
- `alphaFilter`, `alphaFilter_def`, `alphaFilter_of_nonneg`, `alphaFilter_of_neg`,
  `measurable_alphaFilter`, `integrableOn_alphaFilter`, `alphaFilter_integral_eq_one`,
  `alphaFilter_fourier_eq`, `synapticH`, `synapticH_def`, `synapticH_eq_phase_integral`,
  `periodic_synapticH`, `fourierCoeff_synapticH_eq`, `tendsto_synapticH_atTop`

## Source correspondence

- `\label{sec:phaseoscnetworks}` (`SIAMRevMaintex-arxiv.tex`, lines 795–830):
  `fourierCoeff_phaseInteractionFn_separable`, `voltageDiffG`,
  `fourierCoeff_phaseInteractionFn_voltageDiff`, `hasSum_phaseInteractionFn_voltageDiff`,
  `erratum_fourierCoeff_phaseInteractionFn_index_sign`,
  `erratum_phaseInteractionFn_voltageDiff_two_pi_exp`.
- `\label{eventsynapse}`, `\label{alphafunction}` (`SIAMRevMaintex-arxiv.tex`, Section 4.2,
  lines 1006–1048): `alphaFilter`, `integrableOn_alphaFilter`, `alphaFilter_integral_eq_one`,
  `alphaFilter_fourier_eq`, `synapticH`, `synapticH_eq_phase_integral`, `periodic_synapticH`,
  `fourierCoeff_synapticH_eq`, `tendsto_synapticH_atTop`.

## Formalization notes

Two minor sign/scaling discrepancies in `arXiv:2308.09655` Section 4 are documented with
counterexamples and repaired statements (see `README.md#formalization-notes`):
1. Line 797: for separable Hadamard coupling $G(x_i, x_j) = G^{\mathrm{in}}(x_j) \odot
   G^{\mathrm{res}}(x_i)$, the $n$-th Fourier coefficient of $H(\theta) = T^{-1} \int_0^T
   \mathcal{Z}(t) \cdot G(x^\gamma(t), x^\gamma(t + \theta T / (2\pi)))\,dt$ has index signs
   $\sum_k (\mathcal{Z}_k G^{\mathrm{res}}_k)_{-n} G^{\mathrm{in}}_{k, n}$ (matching
   $H_n = \mathcal{Z}^v_{-n} v_n$ for $n \neq 0$) rather than the swapped signs
   $(\mathcal{Z}_k G^{\mathrm{res}}_k)_n G^{\mathrm{in}}_{k, -n}$
   (`fourierCoeff_phaseInteractionFn_separable`, `fourierCoeff_phaseInteractionFn_voltageDiff`,
   `erratum_fourierCoeff_phaseInteractionFn_index_sign`).
2. Line 827: the voltage-difference Fourier series writes $e^{-2\pi \mathrm{i} n \theta} - 1$
   (which vanishes identically at integer $\theta$ such as $\theta = 1 \in [0, 2\pi)$) alongside
   $2\pi$-periodic $H(\theta)$ on $\theta \in [0, 2\pi)$, whereas the exact $2\pi$-periodic
   expansion is $\sum_{n \in \mathbb{Z}} \mathcal{Z}^v_n v_{-n} (e^{-\mathrm{i} n \theta} - 1)$
   (`hasSum_phaseInteractionFn_voltageDiff`, `erratum_phaseInteractionFn_voltageDiff_two_pi_exp`).
-/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2308_09655

private lemma fourierCoeffOn_real_eq (g : ℝ → ℝ) (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (g θ : ℂ)) n =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (g θ : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
  rw [fourierCoeffOn_eq_integral (fun θ ↦ (g θ : ℂ)) n Real.two_pi_pos, sub_zero,
    one_div, Complex.real_smul, ← Complex.ofReal_inv]
  refine congrArg (_ * ·) (intervalIntegral.integral_congr fun θ _ ↦ ?_)
  rw [smul_eq_mul, fourier_coe_apply, mul_comm]
  congr 1
  push_cast
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  field_simp [h2pi]

/-! ### 1. Fourier Expansions of Period-Averaged Phase Interactions (Section 4) -/

section FourierPhaseInteraction

private lemma phaseInteractionFn_eq_phase_integral {m : ℕ} {T : ℝ} (hT : 0 < T)
    (Z : ℝ → Fin m → ℝ) (G : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ)
    (xγ : ℝ → Fin m → ℝ) (θ : ℝ) :
    phaseInteractionFn T Z G xγ θ = (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Z (φ * T / (2 * Real.pi)) ⬝ᵥ G (xγ (φ * T / (2 * Real.pi)))
        (xγ ((φ + θ) * T / (2 * Real.pi))) := by
  let c : ℝ := T / (2 * Real.pi)
  have hc : 0 < c := div_pos hT Real.two_pi_pos
  have hint : ∫ φ in (0 : ℝ)..(2 * Real.pi), Z (c * φ) ⬝ᵥ G (xγ (c * φ)) (xγ (c * (φ + θ))) =
      c⁻¹ * ∫ t in (0 : ℝ)..T, Z t ⬝ᵥ G (xγ t) (xγ (t + θ * T / (2 * Real.pi))) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun t ↦ Z t ⬝ᵥ G (xγ t) (xγ (t + θ * T / (2 * Real.pi)))) hc.ne'
      (a := 0) (b := 2 * Real.pi)
    have hmul : c * (2 * Real.pi) = T := by
      simp only [c]; field_simp [Real.two_pi_pos.ne']
    rw [mul_zero, hmul, smul_eq_mul] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    congr 2; congr 1; simp only [c]; field_simp [Real.two_pi_pos.ne']
  rw [phaseInteractionFn_def, Dynamics.periodAverage_def]
  have hcongr : ∫ φ in (0 : ℝ)..(2 * Real.pi), Z (φ * T / (2 * Real.pi)) ⬝ᵥ
        G (xγ (φ * T / (2 * Real.pi))) (xγ ((φ + θ) * T / (2 * Real.pi))) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), Z (c * φ) ⬝ᵥ G (xγ (c * φ)) (xγ (c * (φ + θ))) := by
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    simp only [c]; rw [show φ * T / (2 * Real.pi) = T / (2 * Real.pi) * φ by ring,
      show (φ + θ) * T / (2 * Real.pi) = T / (2 * Real.pi) * (φ + θ) by ring]
  rw [hcongr, hint, ← mul_assoc,
    show (2 * Real.pi)⁻¹ * c⁻¹ = T⁻¹ by simp only [c]; field_simp [hT.ne', Real.two_pi_pos.ne']]

private lemma fourierCoeffOn_periodAvg_mul {u v : ℝ → ℝ}
    (hu : Continuous u) (hu_per : Function.Periodic u (2 * Real.pi))
    (hv : Continuous v) (hv_per : Function.Periodic v (2 * Real.pi)) (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos
        (fun θ ↦ (((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), u φ * v (φ + θ) : ℝ) : ℂ))
        n =
      fourierCoeffOn Real.two_pi_pos (fun φ ↦ (u φ : ℂ)) (-n) *
        fourierCoeffOn Real.two_pi_pos (fun φ ↦ (v φ : ℂ)) n := by
  have hbd_u : ∃ Cu : ℝ, 0 ≤ Cu ∧ ∀ x, |u x| ≤ Cu := by
    have hbdd : Bornology.IsBounded (Set.range u) := by
      rw [← hu_per.image_Icc Real.two_pi_pos 0]; exact (isCompact_Icc.image hu).isBounded
    obtain ⟨M, hM⟩ := hbdd.exists_norm_le
    exact ⟨max M 0, le_max_right M 0, fun x ↦ (Real.norm_eq_abs _ ▸ hM (u x) ⟨x, rfl⟩).trans
      (le_max_left M 0)⟩
  have hbd_v : ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ x, |v x| ≤ Cv := by
    have hbdd : Bornology.IsBounded (Set.range v) := by
      rw [← hv_per.image_Icc Real.two_pi_pos 0]; exact (isCompact_Icc.image hv).isBounded
    obtain ⟨M, hM⟩ := hbdd.exists_norm_le
    exact ⟨max M 0, le_max_right M 0, fun x ↦ (Real.norm_eq_abs _ ▸ hM (v x) ⟨x, rfl⟩).trans
      (le_max_left M 0)⟩
  obtain ⟨Cu, _, hCu⟩ := hbd_u
  obtain ⟨Cv, _, hCv⟩ := hbd_v
  let G : ℝ → ℝ → ℂ := fun θ φ ↦
    (u φ : ℂ) * (v (φ + θ) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))
  have hG_cont : Continuous (Function.uncurry G) :=
    ((Complex.continuous_ofReal.comp (hu.comp continuous_snd)).mul
      (Complex.continuous_ofReal.comp (hv.comp (continuous_snd.add continuous_fst)))).mul
      (by fun_prop)
  let μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hG_prod : Integrable (Function.uncurry G) (μ.prod μ) := by
    refine (integrable_const (Cu * Cv)).mono' hG_cont.aestronglyMeasurable
      (Eventually.of_forall fun ⟨θ, φ⟩ ↦ ?_)
    have hexp_norm : ‖Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
      rw [show -Complex.I * (n : ℂ) * (θ : ℂ) = (((-(n : ℝ) * θ : ℝ) : ℂ)) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    simp only [Function.uncurry_apply_pair, G, norm_mul, hexp_norm, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul (hCu φ) (hCv (φ + θ)) (abs_nonneg _) (by linarith [abs_nonneg (u φ), hCu φ])
  have hswap : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..(2 * Real.pi), G θ φ =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..(2 * Real.pi), G θ φ := by
    simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact MeasureTheory.integral_integral_swap hG_prod
  have hinner : ∀ φ : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi), G θ φ =
      (u φ : ℂ) * Complex.exp (-Complex.I * ((-n : ℤ) : ℂ) * (φ : ℂ)) *
        ((2 * Real.pi : ℂ) * fourierCoeffOn Real.two_pi_pos (fun x ↦ (v x : ℂ)) n) := fun φ ↦ by
    let g : ℝ → ℂ := fun y ↦ (v y : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))
    have hg_per : Function.Periodic g (2 * Real.pi) := fun y ↦ by
      simp only [g, hv_per y]; congr 1
      rw [show -Complex.I * (n : ℂ) * ((y + 2 * Real.pi : ℝ) : ℂ) =
        -Complex.I * (n : ℂ) * (y : ℂ) + ((-n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
          push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hrew : ∀ θ : ℝ, G θ φ =
        ((u φ : ℂ) * Complex.exp (-Complex.I * ((-n : ℤ) : ℂ) * (φ : ℂ))) * g (φ + θ) := fun θ ↦ by
      simp only [G, g]
      have hexp : Complex.exp (-Complex.I * ((-n : ℤ) : ℂ) * (φ : ℂ)) *
          Complex.exp (-Complex.I * (n : ℂ) * ((φ + θ : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (u φ : ℂ) * (v (φ + θ) : ℂ) * hexp.symm
    simp_rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_left]
    have hper_int : ∫ y in (φ + 0)..(φ + 2 * Real.pi), g y =
        ∫ y in (0 : ℝ)..(2 * Real.pi), g y := by
      rw [add_zero, hg_per.intervalIntegral_add_eq φ 0, zero_add]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    have hcoeff : ∫ y in (0 : ℝ)..(2 * Real.pi), g y =
        (2 * (Real.pi : ℂ)) * fourierCoeffOn Real.two_pi_pos (fun x ↦ (v x : ℂ)) n := by
      rw [fourierCoeffOn_real_eq, ← mul_assoc,
        show (2 * (Real.pi : ℂ)) * ((2 * Real.pi : ℝ)⁻¹ : ℂ) = 1 by push_cast; field_simp [h2pi],
        one_mul]
    rw [hper_int, hcoeff]
  rw [fourierCoeffOn_real_eq]
  have hpoint : ∀ θ : ℝ,
      (((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), u φ * v (φ + θ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), G θ φ := fun θ ↦ by
    have hm_pt := intervalIntegral.integral_mul_const (μ := volume)
      (Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))
      (fun φ : ℝ ↦ ((u φ * v (φ + θ) : ℝ) : ℂ)) (a := 0) (b := 2 * Real.pi)
    rw [Complex.ofReal_mul, Complex.ofReal_inv, ← intervalIntegral.integral_ofReal, mul_assoc,
      ← hm_pt]
    congr 1; refine intervalIntegral.integral_congr fun φ _ ↦ ?_; simp [G]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul, hswap]
  simp_rw [hinner]
  have hm := intervalIntegral.integral_mul_const (μ := volume)
    ((2 * Real.pi : ℂ) * fourierCoeffOn Real.two_pi_pos (fun x ↦ (v x : ℂ)) n)
    (fun φ ↦ (u φ : ℂ) * Complex.exp (-Complex.I * ((-n : ℤ) : ℂ) * (φ : ℂ)))
    (a := 0) (b := 2 * Real.pi)
  rw [hm, fourierCoeffOn_real_eq, fourierCoeffOn_real_eq]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  push_cast; field_simp [h2pi]

/-- **Fourier coefficients of `phaseInteractionFn` for separable coupling** (Section 4, line 797):
for $T > 0$ and continuous $T$-periodic $x^\gamma, \mathcal{Z}, G^{\mathrm{in}}, G^{\mathrm{res}}$,
the $n$-th Fourier coefficient of $H$ for $G(x_i, x_j) = G^{\mathrm{in}}(x_j) \odot
G^{\mathrm{res}}(x_i)$ equals $\sum_{k=0}^{m-1} (\mathcal{Z}_k G^{\mathrm{res}}_k)_{-n}
G^{\mathrm{in}}_{k, n}$. -/
theorem fourierCoeff_phaseInteractionFn_separable {m : ℕ} {T : ℝ} (hT : 0 < T)
    {Z : ℝ → Fin m → ℝ} {Gin Gres : (Fin m → ℝ) → Fin m → ℝ} {xγ : ℝ → Fin m → ℝ}
    (hZ : Continuous Z) (hZ_per : Function.Periodic Z T)
    (hGin : Continuous Gin) (hGres : Continuous Gres)
    (hxγ : Continuous xγ) (hxγ_per : Function.Periodic xγ T) (n : ℤ) :
    let a : Fin m → ℝ → ℝ := fun k φ ↦
      Z (φ * T / (2 * Real.pi)) k * Gres (xγ (φ * T / (2 * Real.pi))) k
    let b : Fin m → ℝ → ℝ := fun k φ ↦ Gin (xγ (φ * T / (2 * Real.pi))) k
    fourierCoeffOn Real.two_pi_pos
        (fun θ ↦ (phaseInteractionFn T Z (separableCoupling Gin Gres) xγ θ : ℂ)) n =
      ∑ k : Fin m,
        fourierCoeffOn Real.two_pi_pos (fun φ ↦ (a k φ : ℂ)) (-n) *
          fourierCoeffOn Real.two_pi_pos (fun φ ↦ (b k φ : ℂ)) n := by
  intro a b
  have ha_cont : ∀ k : Fin m, Continuous (a k) := fun k ↦
    ((continuous_apply k).comp (hZ.comp (by fun_prop))).mul
      ((continuous_apply k).comp (hGres.comp (hxγ.comp (by fun_prop))))
  have hb_cont : ∀ k : Fin m, Continuous (b k) := fun k ↦
    (continuous_apply k).comp (hGin.comp (hxγ.comp (by fun_prop)))
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hshift_per : ∀ (f : ℝ → Fin m → ℝ) (hf : Function.Periodic f T) (φ : ℝ),
      f ((φ + 2 * Real.pi) * T / (2 * Real.pi)) = f (φ * T / (2 * Real.pi)) := fun f hf φ ↦ by
    rw [show (φ + 2 * Real.pi) * T / (2 * Real.pi) = φ * T / (2 * Real.pi) + T by
      field_simp [h2pi_ne], hf _]
  have ha_per : ∀ k : Fin m, Function.Periodic (a k) (2 * Real.pi) := fun k φ ↦ by
    dsimp only [a]; rw [hshift_per Z hZ_per φ, hshift_per xγ hxγ_per φ]
  have hb_per : ∀ k : Fin m, Function.Periodic (b k) (2 * Real.pi) := fun k φ ↦ by
    dsimp only [b]; rw [hshift_per xγ hxγ_per φ]
  let hk : Fin m → ℝ → ℂ := fun k θ ↦
    (((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), a k φ * b k (φ + θ) : ℝ) : ℂ)
  have hfn_eq : (fun θ ↦ (phaseInteractionFn T Z (separableCoupling Gin Gres) xγ θ : ℂ)) =
      fun θ ↦ ∑ k : Fin m, hk k θ := by
    funext θ
    rw [phaseInteractionFn_eq_phase_integral hT]
    have hdot : ∀ φ : ℝ,
        Z (φ * T / (2 * Real.pi)) ⬝ᵥ separableCoupling Gin Gres (xγ (φ * T / (2 * Real.pi)))
          (xγ ((φ + θ) * T / (2 * Real.pi))) =
        ∑ k : Fin m, a k φ * b k (φ + θ) := fun φ ↦ by
      simp only [dotProduct, separableCoupling_apply, a, b]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hdot]
    rw [intervalIntegral.integral_finsetSum (f := fun k φ ↦ a k φ * b k (φ + θ)) fun k _ ↦
      ((ha_cont k).mul ((hb_cont k).comp (continuous_id.add continuous_const))).intervalIntegrable
        0 (2 * Real.pi), Finset.mul_sum]
    simp [hk]
  have hk_cont : ∀ k : Fin m, Continuous (hk k) := fun k ↦ by
    refine Complex.continuous_ofReal.comp (continuous_const.mul ?_)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((ha_cont k).comp continuous_snd |>.mul
        ((hb_cont k).comp (continuous_snd.add continuous_fst))) 0 (2 * Real.pi)
  have hsum_coeff : ∀ s : Finset (Fin m),
      fourierCoeffOn Real.two_pi_pos (fun θ ↦ ∑ k ∈ s, hk k θ) n =
        ∑ k ∈ s, fourierCoeffOn Real.two_pi_pos (hk k) n := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      simp [fourierCoeffOn_eq_integral]
    | @insert k s hks ih =>
      simp_rw [Finset.sum_insert hks]
      have h1 : IntervalIntegrable (hk k) volume 0 (2 * Real.pi) :=
        (hk_cont k).intervalIntegrable 0 (2 * Real.pi)
      have h2 : IntervalIntegrable (fun θ ↦ ∑ j ∈ s, hk j θ) volume 0 (2 * Real.pi) :=
        (continuous_finsetSum s fun j _ ↦ hk_cont j).intervalIntegrable 0 (2 * Real.pi)
      rw [TauCeti.fourierCoeffOn_add Real.two_pi_pos h1 h2, ih]
  rw [hfn_eq, hsum_coeff Finset.univ]
  exact Finset.sum_congr rfl fun k _ ↦
    fourierCoeffOn_periodAvg_mul (ha_cont k) (ha_per k) (hb_cont k) (hb_per k) n

/-- Coordinate-projected diffusive voltage coupling
$G(x_i, x_j)_k = \delta_{k, k_0} ((x_j)_{k_0} - (x_i)_{k_0})$ (Section 4, line 826). -/
def voltageDiffG {m : ℕ} (k₀ : Fin m) (xi xj : Fin m → ℝ) (k : Fin m) : ℝ :=
  if k = k₀ then xj k₀ - xi k₀ else 0

@[simp] theorem voltageDiffG_apply {m : ℕ} (k₀ : Fin m) (xi xj : Fin m → ℝ) (k : Fin m) :
    voltageDiffG k₀ xi xj k = if k = k₀ then xj k₀ - xi k₀ else 0 := rfl

private lemma phaseInteractionFn_voltageDiff_eq {m : ℕ} {T : ℝ} (hT : 0 < T)
    (k₀ : Fin m) {Z xγ : ℝ → Fin m → ℝ} (hZ : Continuous Z) (hxγ : Continuous xγ) (θ : ℝ) :
    let Zv : ℝ → ℝ := fun φ ↦ Z (φ * T / (2 * Real.pi)) k₀
    let v : ℝ → ℝ := fun φ ↦ xγ (φ * T / (2 * Real.pi)) k₀
    phaseInteractionFn T Z (voltageDiffG k₀) xγ θ =
      (2 * Real.pi)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi), Zv φ * v (φ + θ)) -
        (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), Zv φ * v φ := by
  intro Zv v
  rw [phaseInteractionFn_eq_phase_integral hT]
  have hZvr : Continuous Zv := (continuous_apply k₀).comp (hZ.comp (by fun_prop))
  have hvr : Continuous v := (continuous_apply k₀).comp (hxγ.comp (by fun_prop))
  have hdot : ∀ φ : ℝ,
      Z (φ * T / (2 * Real.pi)) ⬝ᵥ voltageDiffG k₀ (xγ (φ * T / (2 * Real.pi)))
        (xγ ((φ + θ) * T / (2 * Real.pi))) = Zv φ * v (φ + θ) - Zv φ * v φ := fun φ ↦ by
    simp only [dotProduct, voltageDiffG_apply, Zv, v]
    rw [Finset.sum_eq_single k₀]
    · simp; ring
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_univ k₀) hm
  simp_rw [hdot]
  have hi1 : IntervalIntegrable (fun φ ↦ Zv φ * v (φ + θ)) volume 0 (2 * Real.pi) :=
    (hZvr.mul (hvr.comp (continuous_id.add continuous_const))).intervalIntegrable 0 (2 * Real.pi)
  have hi2 : IntervalIntegrable (fun φ ↦ Zv φ * v φ) volume 0 (2 * Real.pi) :=
    (hZvr.mul hvr).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_sub hi1 hi2, mul_sub]

/-- **Nonzero Fourier coefficients of `phaseInteractionFn` for diffusive voltage coupling**
(Section 4, lines 826–827): for $n \neq 0$,
$H_n = \mathcal{Z}^v_{-n} v_n$. -/
theorem fourierCoeff_phaseInteractionFn_voltageDiff {m : ℕ} {T : ℝ} (hT : 0 < T)
    (k₀ : Fin m) {Z xγ : ℝ → Fin m → ℝ}
    (hZ : Continuous Z) (hZ_per : Function.Periodic Z T)
    (hxγ : Continuous xγ) (hxγ_per : Function.Periodic xγ T) {n : ℤ} (hn : n ≠ 0) :
    let Zv : ℝ → ℂ := fun φ ↦ (Z (φ * T / (2 * Real.pi)) k₀ : ℂ)
    let v : ℝ → ℂ := fun φ ↦ (xγ (φ * T / (2 * Real.pi)) k₀ : ℂ)
    fourierCoeffOn Real.two_pi_pos
        (fun θ ↦ (phaseInteractionFn T Z (voltageDiffG k₀) xγ θ : ℂ)) n =
      fourierCoeffOn Real.two_pi_pos Zv (-n) * fourierCoeffOn Real.two_pi_pos v n := by
  intro Zv v
  let Zvr : ℝ → ℝ := fun φ ↦ Z (φ * T / (2 * Real.pi)) k₀
  let vr : ℝ → ℝ := fun φ ↦ xγ (φ * T / (2 * Real.pi)) k₀
  have hZvr : Continuous Zvr := (continuous_apply k₀).comp (hZ.comp (by fun_prop))
  have hvr : Continuous vr := (continuous_apply k₀).comp (hxγ.comp (by fun_prop))
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hshift : ∀ (f : ℝ → Fin m → ℝ) (hf : Function.Periodic f T) (φ : ℝ),
      f ((φ + 2 * Real.pi) * T / (2 * Real.pi)) = f (φ * T / (2 * Real.pi)) := fun f hf φ ↦ by
    rw [show (φ + 2 * Real.pi) * T / (2 * Real.pi) = φ * T / (2 * Real.pi) + T by
      field_simp [h2pi_ne], hf _]
  have hZvr_per : Function.Periodic Zvr (2 * Real.pi) := fun φ ↦ by
    dsimp only [Zvr]; rw [hshift Z hZ_per φ]
  have hvr_per : Function.Periodic vr (2 * Real.pi) := fun φ ↦ by
    dsimp only [vr]; rw [hshift xγ hxγ_per φ]
  let c : ℝ := (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), Zvr φ * vr φ
  let h1 : ℝ → ℝ := fun θ ↦ (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), Zvr φ * vr (φ + θ)
  have hfn_eq : (fun θ ↦ (phaseInteractionFn T Z (voltageDiffG k₀) xγ θ : ℂ)) =
      fun θ ↦ (h1 θ : ℂ) - (c : ℂ) := by
    funext θ
    rw [phaseInteractionFn_voltageDiff_eq hT k₀ hZ hxγ θ, Complex.ofReal_sub]
  have hh1_cont : Continuous (fun θ ↦ (h1 θ : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        ((hZvr.comp continuous_snd).mul (hvr.comp (continuous_snd.add continuous_fst)))
        0 (2 * Real.pi)))
  have hc_coeff : fourierCoeffOn Real.two_pi_pos (fun _ : ℝ ↦ (c : ℂ)) n = 0 := by
    have h0 := TauCeti.fourierCoeffOn_fourier Real.two_pi_pos 0 n
    rw [sub_zero, Pi.single_eq_of_ne hn] at h0
    have h1 : (fun t : ℝ ↦ fourier 0 (t : AddCircle (2 * Real.pi))) = fun _ : ℝ ↦ (1 : ℂ) := by
      funext t; simp
    rw [h1] at h0
    rw [show (fun _ : ℝ ↦ (c : ℂ)) = fun _ : ℝ ↦ (c : ℂ) * (1 : ℂ) by funext; simp,
      fourierCoeffOn.const_mul, h0, mul_zero]
  rw [hfn_eq, TauCeti.fourierCoeffOn_sub Real.two_pi_pos
    (hh1_cont.intervalIntegrable 0 (2 * Real.pi))
    (continuous_const.intervalIntegrable 0 (2 * Real.pi)),
    hc_coeff, sub_zero]
  exact fourierCoeffOn_periodAvg_mul hZvr hZvr_per hvr hvr_per n

/-- **Fourier series of `phaseInteractionFn` for diffusive voltage coupling**
(Section 4, lines 826–827, in exact $2\pi$-periodic convention): for $T > 0$ and continuous
$T$-periodic $x^\gamma, \mathcal{Z}$,
$H(\theta) = \sum_{n \in \mathbb{Z}} \mathcal{Z}^v_n v_{-n} (e^{-\mathrm{i} n \theta} - 1)$
pointwise for all $\theta \in \mathbb{R}$. -/
theorem hasSum_phaseInteractionFn_voltageDiff {m : ℕ} {T : ℝ} (hT : 0 < T)
    (k₀ : Fin m) {Z xγ : ℝ → Fin m → ℝ}
    (hZ : Continuous Z) (hZ_per : Function.Periodic Z T)
    (hxγ : Continuous xγ) (hxγ_per : Function.Periodic xγ T) (θ : ℝ) :
    let Zv : ℝ → ℂ := fun φ ↦ (Z (φ * T / (2 * Real.pi)) k₀ : ℂ)
    let v : ℝ → ℂ := fun φ ↦ (xγ (φ * T / (2 * Real.pi)) k₀ : ℂ)
    HasSum (fun n : ℤ ↦ fourierCoeffOn Real.two_pi_pos Zv n *
        fourierCoeffOn Real.two_pi_pos v (-n) *
        (Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) - 1))
      (phaseInteractionFn T Z (voltageDiffG k₀) xγ θ : ℂ) := by
  intro Zv v
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let H : ℝ → ℂ := fun ψ ↦ (phaseInteractionFn T Z (voltageDiffG k₀) xγ ψ : ℂ)
  have hH_per : Function.Periodic H (2 * Real.pi) := fun ψ ↦ by
    dsimp only [H]; rw [periodic_phaseInteractionFn Z (voltageDiffG k₀) hxγ_per ψ]
  have hZvr : Continuous (fun φ ↦ Z (φ * T / (2 * Real.pi)) k₀) :=
    (continuous_apply k₀).comp (hZ.comp (by fun_prop))
  have hvr : Continuous (fun φ ↦ xγ (φ * T / (2 * Real.pi)) k₀) :=
    (continuous_apply k₀).comp (hxγ.comp (by fun_prop))
  have hH_cont : Continuous H := by
    have hrew : H = fun ψ ↦ (((2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Z (φ * T / (2 * Real.pi)) k₀ *
            (xγ ((φ + ψ) * T / (2 * Real.pi)) k₀ - xγ (φ * T / (2 * Real.pi)) k₀) : ℝ) : ℂ) := by
      funext ψ; dsimp only [H]; rw [phaseInteractionFn_eq_phase_integral hT]
      congr 2; refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      simp only [dotProduct, voltageDiffG_apply]
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hk; simp [hk]
      · intro hm; exact absurd (Finset.mem_univ k₀) hm
    rw [hrew]
    refine Complex.continuous_ofReal.comp (continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by fun_prop) 0 (2 * Real.pi)))
  let Hlift : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨hH_per.lift, continuous_coinduced_dom.mpr hH_cont⟩
  have hH_coeff : ∀ n : ℤ, fourierCoeff Hlift n = fourierCoeffOn Real.two_pi_pos H n := fun n ↦ by
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn (0 : ℝ) Hlift n]
    simp only [Hlift, ContinuousMap.coe_mk, zero_add, Function.Periodic.lift_coe]
  have hmem_Zv : MemLp Zv 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    ((Complex.continuous_ofReal.comp hZvr).continuousOn.memLp_top_restrict_of_subset_isCompact
      isCompact_uIcc measurableSet_Ioc
      (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc)).mono_exponent le_top
  have hmem_v : MemLp v 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    ((Complex.continuous_ofReal.comp hvr).continuousOn.memLp_top_restrict_of_subset_isCompact
      isCompact_uIcc measurableSet_Ioc
      (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc)).mono_exponent le_top
  have hs_Zv : Summable (fun n : ℤ ↦ ‖fourierCoeffOn Real.two_pi_pos Zv (-n)‖ ^ 2) :=
    (Equiv.neg ℤ).summable_iff.mpr (hasSum_sq_fourierCoeffOn Real.two_pi_pos hmem_Zv).summable
  have hs_v : Summable (fun n : ℤ ↦ ‖fourierCoeffOn Real.two_pi_pos v n‖ ^ 2) :=
    (hasSum_sq_fourierCoeffOn Real.two_pi_pos hmem_v).summable
  have hs_norm : Summable (fun n : ℤ ↦ ‖fourierCoeff Hlift n‖) := by
    let g : ℤ → ℝ := fun n ↦
      (‖fourierCoeffOn Real.two_pi_pos Zv (-n)‖ ^ 2 + ‖fourierCoeffOn Real.two_pi_pos v n‖ ^ 2) / 2
    have hg : Summable g := (hs_Zv.add hs_v).div_const 2
    have hs_tail : Summable (fun n : ℤ ↦ ‖fourierCoeffOn Real.two_pi_pos Zv (-n) *
        fourierCoeffOn Real.two_pi_pos v n‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hg
      rw [norm_mul]; dsimp only [g]
      linarith [two_mul_le_add_sq ‖fourierCoeffOn Real.two_pi_pos Zv (-n)‖
        ‖fourierCoeffOn Real.two_pi_pos v n‖]
    have h0_sum : Summable (fun n : ℤ ↦ if n = 0 then ‖fourierCoeff Hlift 0‖ else 0) :=
      summable_of_ne_finset_zero (s := ({0} : Finset ℤ)) fun n hn ↦ by
        simp only [Finset.mem_singleton] at hn; simp [hn]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (h0_sum.add hs_tail)
    by_cases hn0 : n = 0
    · subst hn0; simp only [↓reduceIte, le_add_iff_nonneg_right, norm_nonneg]
    · simp only [hn0, ↓reduceIte, zero_add]
      rw [hH_coeff n, fourierCoeff_phaseInteractionFn_voltageDiff hT k₀ hZ hZ_per hxγ hxγ_per hn0]
  have hsum_lift : Summable (fourierCoeff Hlift) := hs_norm.of_norm
  have hpt_θ := has_pointwise_sum_fourier_series_of_summable hsum_lift (θ : AddCircle (2 * Real.pi))
  have hpt_0 :=
    has_pointwise_sum_fourier_series_of_summable hsum_lift ((0 : ℝ) : AddCircle (2 * Real.pi))
  have hH0 : Hlift ((0 : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
    simp only [Hlift, ContinuousMap.coe_mk, Function.Periodic.lift_coe, H]
    rw [phaseInteractionFn_def, Dynamics.periodAverage_def]
    have h0 : ∀ t : ℝ, Z t ⬝ᵥ voltageDiffG k₀ (xγ t) (xγ (t + 0 * T / (2 * Real.pi))) = 0 :=
      fun t ↦ by simp [dotProduct, voltageDiffG_apply]
    simp only [h0, intervalIntegral.integral_zero, mul_zero, Complex.ofReal_zero]
  rw [hH0] at hpt_0
  have hsub := hpt_θ.sub hpt_0
  rw [sub_zero] at hsub
  have hHθ : Hlift (θ : AddCircle (2 * Real.pi)) = H θ := by
    simp [Hlift, H]
  rw [hHθ] at hsub
  have hterm_eq : (fun n : ℤ ↦ fourierCoeff Hlift n • fourier n (θ : AddCircle (2 * Real.pi)) -
        fourierCoeff Hlift n • fourier n ((0 : ℝ) : AddCircle (2 * Real.pi))) =
      fun n : ℤ ↦ fourierCoeffOn Real.two_pi_pos Zv (-n) *
        fourierCoeffOn Real.two_pi_pos v n *
        (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) - 1) := by
    funext n
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    have hfθ : fourier n (θ : AddCircle (2 * Real.pi)) =
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
      rw [fourier_coe_apply]; congr 1; push_cast; field_simp [h2pi]
    have hf0 : fourier n ((0 : ℝ) : AddCircle (2 * Real.pi)) = 1 := by simp
    rw [smul_eq_mul, smul_eq_mul, hfθ, hf0, ← mul_sub]
    by_cases hn : n = 0
    · subst hn; simp
    · rw [hH_coeff n, fourierCoeff_phaseInteractionFn_voltageDiff hT k₀ hZ hZ_per hxγ hxγ_per hn]
  rw [hterm_eq] at hsub
  refine ((Equiv.neg ℤ).hasSum_iff).mp ?_
  have hf : ((fun n : ℤ ↦ fourierCoeffOn Real.two_pi_pos Zv n *
        fourierCoeffOn Real.two_pi_pos v (-n) *
        (Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) - 1)) ∘ ⇑(Equiv.neg ℤ)) =
      fun n : ℤ ↦ fourierCoeffOn Real.two_pi_pos Zv (-n) *
        fourierCoeffOn Real.two_pi_pos v n *
        (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) - 1) := by
    funext n
    simp only [Function.comp_apply, Equiv.neg_apply, neg_neg, Int.cast_neg]
    congr 1; congr 1; congr 1; ring
  rw [hf]
  exact hsub

private lemma fourierCoeffOn_cos_and_sin (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun t : ℝ ↦ (Real.cos t : ℂ)) n =
      (1 / 2 : ℂ) * (if n = 1 then 1 else 0) +
        (1 / 2 : ℂ) * (if n = -1 then 1 else 0) ∧
    fourierCoeffOn Real.two_pi_pos (fun t : ℝ ↦ (Real.sin t : ℂ)) n =
      (-Complex.I / 2) * (if n = 1 then 1 else 0) +
        (Complex.I / 2) * (if n = -1 then 1 else 0) := by
  let e1 : ℝ → ℂ := fun t ↦ fourier 1 (t : AddCircle (2 * Real.pi))
  let em1 : ℝ → ℂ := fun t ↦ fourier (-1) (t : AddCircle (2 * Real.pi))
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have he1 : ∀ t : ℝ, e1 t = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := fun t ↦ by
    dsimp only [e1]; rw [fourier_coe_apply]
    rw [show 2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑t / ((2 * Real.pi : ℝ) : ℂ) =
        (t : ℂ) * Complex.I by push_cast; field_simp [h2pi], Complex.exp_ofReal_mul_I]
  have hem1 : ∀ t : ℝ, em1 t = (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := fun t ↦ by
    dsimp only [em1]; rw [fourier_coe_apply]
    rw [show 2 * ↑Real.pi * Complex.I * ↑(-1 : ℤ) * ↑t / ((2 * Real.pi : ℝ) : ℂ) =
        ((-t : ℝ) : ℂ) * Complex.I by push_cast; field_simp [h2pi],
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hcos_eq : (fun t : ℝ ↦ (Real.cos t : ℂ)) =
      fun t ↦ (1 / 2 : ℂ) * e1 t + (1 / 2 : ℂ) * em1 t := by
    funext t; rw [he1 t, hem1 t]; ring
  have hsin_eq : (fun t : ℝ ↦ (Real.sin t : ℂ)) =
      fun t ↦ (-Complex.I / 2) * e1 t + (Complex.I / 2) * em1 t := by
    funext t; rw [he1 t, hem1 t]; ring_nf; rw [Complex.I_sq]; ring
  have hi1 : IntervalIntegrable e1 volume 0 (2 * Real.pi) :=
    ((fourier 1).continuous.comp continuous_quotient_mk').intervalIntegrable 0 (2 * Real.pi)
  have him1 : IntervalIntegrable em1 volume 0 (2 * Real.pi) :=
    ((fourier (-1)).continuous.comp continuous_quotient_mk').intervalIntegrable 0 (2 * Real.pi)
  have hc1 : fourierCoeffOn Real.two_pi_pos e1 n = if n = 1 then 1 else 0 := by
    have h := TauCeti.fourierCoeffOn_fourier Real.two_pi_pos 1 n
    rwa [sub_zero, Pi.single_apply] at h
  have hcm1 : fourierCoeffOn Real.two_pi_pos em1 n = if n = -1 then 1 else 0 := by
    have h := TauCeti.fourierCoeffOn_fourier Real.two_pi_pos (-1) n
    rwa [sub_zero, Pi.single_apply] at h
  refine ⟨?_, ?_⟩
  · rw [hcos_eq, TauCeti.fourierCoeffOn_add Real.two_pi_pos (hi1.const_mul _) (him1.const_mul _),
      fourierCoeffOn.const_mul, fourierCoeffOn.const_mul, hc1, hcm1]
  · rw [hsin_eq, TauCeti.fourierCoeffOn_add Real.two_pi_pos (hi1.const_mul _) (him1.const_mul _),
      fourierCoeffOn.const_mul, fourierCoeffOn.const_mul, hc1, hcm1]

private lemma phaseInteractionFn_cos_sin_voltageDiff_eq (θ : ℝ) :
    phaseInteractionFn (2 * Real.pi) (fun t ↦ ![Real.cos t]) (voltageDiffG (0 : Fin 1))
        (fun t ↦ ![Real.sin t]) θ = (1 / 2) * Real.sin θ := by
  let Z : ℝ → Fin 1 → ℝ := fun t ↦ ![Real.cos t]
  let xγ : ℝ → Fin 1 → ℝ := fun t ↦ ![Real.sin t]
  have hZ : Continuous Z := continuous_pi fun i ↦ by fin_cases i; exact Real.continuous_cos
  have hxγ : Continuous xγ := continuous_pi fun i ↦ by fin_cases i; exact Real.continuous_sin
  have hZ_per : Function.Periodic Z (2 * Real.pi) :=
    fun t ↦ funext fun i ↦ by fin_cases i; exact Real.cos_periodic t
  have hxγ_per : Function.Periodic xγ (2 * Real.pi) :=
    fun t ↦ funext fun i ↦ by fin_cases i; exact Real.sin_periodic t
  have hsum := hasSum_phaseInteractionFn_voltageDiff Real.two_pi_pos (0 : Fin 1) hZ hZ_per
    hxγ hxγ_per θ
  let Zv : ℝ → ℂ := fun φ ↦ (Z (φ * (2 * Real.pi) / (2 * Real.pi)) 0 : ℂ)
  let v : ℝ → ℂ := fun φ ↦ (xγ (φ * (2 * Real.pi) / (2 * Real.pi)) 0 : ℂ)
  have hZv : Zv = fun φ ↦ (Real.cos φ : ℂ) := by
    funext φ; dsimp only [Zv, Z]; rw [mul_div_cancel_right₀ φ Real.two_pi_pos.ne']; rfl
  have hv : v = fun φ ↦ (Real.sin φ : ℂ) := by
    funext φ; dsimp only [v, xγ]; rw [mul_div_cancel_right₀ φ Real.two_pi_pos.ne']; rfl
  let term : ℤ → ℂ := fun n ↦ fourierCoeffOn Real.two_pi_pos Zv n *
    fourierCoeffOn Real.two_pi_pos v (-n) * (Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) - 1)
  have hfin : HasSum term (∑ n ∈ ({1, -1} : Finset ℤ), term n) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      dsimp only [term]
      rw [hZv, (fourierCoeffOn_cos_and_sin n).1]
      simp [hn.1, hn.2]
  have hpair : ∑ n ∈ ({1, -1} : Finset ℤ), term n = (((1 / 2) * Real.sin θ : ℝ) : ℂ) := by
    rw [Finset.sum_pair (by decide : (1 : ℤ) ≠ -1)]
    dsimp only [term]
    rw [hZv, hv, (fourierCoeffOn_cos_and_sin 1).1, (fourierCoeffOn_cos_and_sin (-1)).1,
      (fourierCoeffOn_cos_and_sin (-1)).2, show -(-1 : ℤ) = (1 : ℤ) by ring,
      (fourierCoeffOn_cos_and_sin 1).2]
    have hexp1 : Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * (θ : ℂ)) =
        (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      rw [show -Complex.I * ((1 : ℤ) : ℂ) * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hexpm1 : Complex.exp (-Complex.I * ((-1 : ℤ) : ℂ) * (θ : ℂ)) =
        (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [show -Complex.I * ((-1 : ℤ) : ℂ) * (θ : ℂ) = (θ : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I]
    rw [hexp1, hexpm1]
    norm_num
    ring_nf; rw [Complex.I_sq]; ring
  rw [hpair] at hfin
  exact Complex.ofReal_injective (hsum.unique hfin)

/-- For $m = 1$, $T = 2\pi$, $\mathcal{Z}(t) = [\cos t]$, and $x^\gamma(t) = [\sin t]$, the mode
$n = 1$ Fourier coefficient of `phaseInteractionFn` equals $-\mathrm{i} / 4 = \mathcal{Z}^v_{-1}
v_1$ for both Hadamard separable coupling $G^{\mathrm{in}}(x) = [x_0]$,
$G^{\mathrm{res}}(x) = [1]$ and diffusive voltage coupling `voltageDiffG 0`, whereas the
swapped-index product $\mathcal{Z}^v_1 v_{-1}$ equals $+\mathrm{i} / 4 \neq -\mathrm{i} / 4$. -/
theorem erratum_fourierCoeff_phaseInteractionFn_index_sign :
    let Z : ℝ → Fin 1 → ℝ := fun t ↦ ![Real.cos t]
    let xγ : ℝ → Fin 1 → ℝ := fun t ↦ ![Real.sin t]
    let Gin : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x ↦ ![x 0]
    let Gres : (Fin 1 → ℝ) → Fin 1 → ℝ := fun _ ↦ ![1]
    let Zv : ℝ → ℂ := fun φ ↦ (Z (φ * (2 * Real.pi) / (2 * Real.pi)) 0 : ℂ)
    let v : ℝ → ℂ := fun φ ↦ (xγ (φ * (2 * Real.pi) / (2 * Real.pi)) 0 : ℂ)
    Continuous Z ∧ Function.Periodic Z (2 * Real.pi) ∧
    Continuous xγ ∧ Function.Periodic xγ (2 * Real.pi) ∧
    (∀ θ : ℝ, phaseInteractionFn (2 * Real.pi) Z (voltageDiffG 0) xγ θ =
      (1 / 2) * Real.sin θ) ∧
    fourierCoeffOn Real.two_pi_pos
        (fun θ ↦ (phaseInteractionFn (2 * Real.pi) Z (separableCoupling Gin Gres) xγ θ : ℂ)) 1 =
      -Complex.I / 4 ∧
    fourierCoeffOn Real.two_pi_pos
        (fun θ ↦ (phaseInteractionFn (2 * Real.pi) Z (voltageDiffG 0) xγ θ : ℂ)) 1 =
      -Complex.I / 4 ∧
    fourierCoeffOn Real.two_pi_pos Zv (-1) * fourierCoeffOn Real.two_pi_pos v 1 =
      -Complex.I / 4 ∧
    fourierCoeffOn Real.two_pi_pos Zv 1 * fourierCoeffOn Real.two_pi_pos v (-1) =
      Complex.I / 4 ∧
    Complex.I / 4 ≠ -Complex.I / 4 ∧
    fourierCoeffOn Real.two_pi_pos
        (fun θ ↦ (phaseInteractionFn (2 * Real.pi) Z (separableCoupling Gin Gres) xγ θ : ℂ)) 1 ≠
      fourierCoeffOn Real.two_pi_pos Zv 1 * fourierCoeffOn Real.two_pi_pos v (-1) ∧
    fourierCoeffOn Real.two_pi_pos
        (fun θ ↦ (phaseInteractionFn (2 * Real.pi) Z (voltageDiffG 0) xγ θ : ℂ)) 1 ≠
      fourierCoeffOn Real.two_pi_pos Zv 1 * fourierCoeffOn Real.two_pi_pos v (-1) := by
  intro Z xγ Gin Gres Zv v
  have hZ : Continuous Z := continuous_pi fun i ↦ by fin_cases i; exact Real.continuous_cos
  have hxγ : Continuous xγ := continuous_pi fun i ↦ by fin_cases i; exact Real.continuous_sin
  have hGin : Continuous Gin := continuous_pi fun i ↦ by fin_cases i; exact continuous_apply 0
  have hGres : Continuous Gres := continuous_const
  have hZ_per : Function.Periodic Z (2 * Real.pi) :=
    fun t ↦ funext fun i ↦ by fin_cases i; exact Real.cos_periodic t
  have hxγ_per : Function.Periodic xγ (2 * Real.pi) :=
    fun t ↦ funext fun i ↦ by fin_cases i; exact Real.sin_periodic t
  have hZv : Zv = fun φ ↦ (Real.cos φ : ℂ) := by
    funext φ; dsimp only [Zv, Z]; rw [mul_div_cancel_right₀ φ Real.two_pi_pos.ne']; rfl
  have hv : v = fun φ ↦ (Real.sin φ : ℂ) := by
    funext φ; dsimp only [v, xγ]; rw [mul_div_cancel_right₀ φ Real.two_pi_pos.ne']; rfl
  have htrue_prod : fourierCoeffOn Real.two_pi_pos Zv (-1) *
      fourierCoeffOn Real.two_pi_pos v 1 = -Complex.I / 4 := by
    rw [hZv, hv, (fourierCoeffOn_cos_and_sin (-1)).1, (fourierCoeffOn_cos_and_sin 1).2]
    norm_num
    ring
  have hswap_prod : fourierCoeffOn Real.two_pi_pos Zv 1 *
      fourierCoeffOn Real.two_pi_pos v (-1) = Complex.I / 4 := by
    rw [hZv, hv, (fourierCoeffOn_cos_and_sin 1).1, (fourierCoeffOn_cos_and_sin (-1)).2]
    norm_num
    ring
  have hsep : fourierCoeffOn Real.two_pi_pos
      (fun θ ↦ (phaseInteractionFn (2 * Real.pi) Z (separableCoupling Gin Gres) xγ θ : ℂ)) 1 =
      -Complex.I / 4 := by
    rw [fourierCoeff_phaseInteractionFn_separable Real.two_pi_pos hZ hZ_per hGin hGres hxγ hxγ_per
      1, Fintype.sum_unique]
    dsimp only
    have ha0 : (fun φ : ℝ ↦ ((Z (φ * (2 * Real.pi) / (2 * Real.pi)) default *
        Gres (xγ (φ * (2 * Real.pi) / (2 * Real.pi))) default : ℝ) : ℂ)) = Zv := by
      funext φ; simp [Zv, Z, Gres]
    have hb0 : (fun φ : ℝ ↦ (Gin (xγ (φ * (2 * Real.pi) / (2 * Real.pi))) default : ℂ)) = v := by
      funext φ; simp [v, xγ, Gin]
    rw [ha0, hb0, htrue_prod]
  have hvdiff : fourierCoeffOn Real.two_pi_pos
      (fun θ ↦ (phaseInteractionFn (2 * Real.pi) Z (voltageDiffG 0) xγ θ : ℂ)) 1 =
      -Complex.I / 4 := by
    rw [fourierCoeff_phaseInteractionFn_voltageDiff Real.two_pi_pos 0 hZ hZ_per hxγ hxγ_per
      one_ne_zero]
    exact htrue_prod
  have hne : Complex.I / 4 ≠ -Complex.I / 4 := fun h ↦
    Complex.I_ne_zero (by linear_combination 2 * h)
  refine ⟨hZ, hZ_per, hxγ, hxγ_per, phaseInteractionFn_cos_sin_voltageDiff_eq, hsep, hvdiff,
    htrue_prod, hswap_prod, hne, ?_, ?_⟩
  · rw [hsep, hswap_prod]; exact hne.symm
  · rw [hvdiff, hswap_prod]; exact hne.symm

/-- For $m = 1$, $T = 2\pi$, $\mathcal{Z}(t) = [\cos t]$, and $x^\gamma(t) = [\sin t]$ at phase
shift $\theta = 1 \in [0, 2\pi)$, every term with factor $e^{-2\pi \mathrm{i} n \theta} - 1$
vanishes so the series with $-2\pi \mathrm{i} n \theta$ exponent sums to $0$, whereas
$H(1) = \frac{1}{2}\sin 1 \neq 0$. -/
theorem erratum_phaseInteractionFn_voltageDiff_two_pi_exp :
    let Z : ℝ → Fin 1 → ℝ := fun t ↦ ![Real.cos t]
    let xγ : ℝ → Fin 1 → ℝ := fun t ↦ ![Real.sin t]
    let Zv : ℝ → ℂ := fun φ ↦ (Z (φ * (2 * Real.pi) / (2 * Real.pi)) 0 : ℂ)
    let v : ℝ → ℂ := fun φ ↦ (xγ (φ * (2 * Real.pi) / (2 * Real.pi)) 0 : ℂ)
    (0 ≤ (1 : ℝ) ∧ (1 : ℝ) < 2 * Real.pi) ∧
    (∀ n : ℤ, fourierCoeffOn Real.two_pi_pos Zv n * fourierCoeffOn Real.two_pi_pos v (-n) *
      (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (1 : ℂ)) - 1) = 0) ∧
    HasSum (fun n : ℤ ↦ fourierCoeffOn Real.two_pi_pos Zv n *
        fourierCoeffOn Real.two_pi_pos v (-n) *
        (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (1 : ℂ)) - 1)) 0 ∧
    (phaseInteractionFn (2 * Real.pi) Z (voltageDiffG 0) xγ 1 : ℂ) =
      (((1 / 2) * Real.sin 1 : ℝ) : ℂ) ∧
    (((1 / 2) * Real.sin 1 : ℝ) : ℂ) ≠ 0 ∧
    ¬ HasSum (fun n : ℤ ↦ fourierCoeffOn Real.two_pi_pos Zv n *
        fourierCoeffOn Real.two_pi_pos v (-n) *
        (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (1 : ℂ)) - 1))
      (phaseInteractionFn (2 * Real.pi) Z (voltageDiffG 0) xγ 1 : ℂ) := by
  intro Z xγ Zv v
  have hmem : 0 ≤ (1 : ℝ) ∧ (1 : ℝ) < 2 * Real.pi :=
    ⟨zero_le_one, by linarith [Real.two_le_pi]⟩
  have hterm : ∀ n : ℤ, fourierCoeffOn Real.two_pi_pos Zv n *
      fourierCoeffOn Real.two_pi_pos v (-n) *
      (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (1 : ℂ)) - 1) = 0 := fun n ↦ by
    have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (1 : ℂ)) = 1 := by
      rw [show -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (1 : ℂ) =
          ((-n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-n)
    rw [hexp, sub_self, mul_zero]
  have hsum0 : HasSum (fun n : ℤ ↦ fourierCoeffOn Real.two_pi_pos Zv n *
      fourierCoeffOn Real.two_pi_pos v (-n) *
      (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (1 : ℂ)) - 1)) 0 := by
    simp_rw [hterm]
    exact hasSum_zero
  have hval : (phaseInteractionFn (2 * Real.pi) Z (voltageDiffG 0) xγ 1 : ℂ) =
      (((1 / 2) * Real.sin 1 : ℝ) : ℂ) :=
    congrArg Complex.ofReal (phaseInteractionFn_cos_sin_voltageDiff_eq 1)
  have hsin_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  have hne0 : (((1 / 2) * Real.sin 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  refine ⟨hmem, hterm, hsum0, hval, hne0, fun hbad ↦ hne0 ?_⟩
  rw [hval] at hbad
  exact hbad.unique hsum0

end FourierPhaseInteraction

/-! ### 2. Synaptic Alpha-Function Filtering (Section 4.2) -/

section SynapticAlphaFilter

/-- Causal alpha-function synaptic filter $\eta_\alpha(t) = \alpha^2 t e^{-\alpha t} \Theta(t)$. -/
noncomputable def alphaFilter (α t : ℝ) : ℝ := if 0 ≤ t then α ^ 2 * t * Real.exp (-α * t) else 0

theorem alphaFilter_def (α t : ℝ) :
    alphaFilter α t = if 0 ≤ t then α ^ 2 * t * Real.exp (-α * t) else 0 := rfl
theorem alphaFilter_of_nonneg {α t : ℝ} (ht : 0 ≤ t) :
    alphaFilter α t = α ^ 2 * t * Real.exp (-α * t) := by simp [alphaFilter_def, ht]
theorem alphaFilter_of_neg {α t : ℝ} (ht : t < 0) : alphaFilter α t = 0 := by
  rw [alphaFilter_def]; split_ifs <;> [linarith; rfl]

/-- `alphaFilter α` is everywhere nonnegative on $\mathbb{R}$. -/
theorem alphaFilter_nonneg (α t : ℝ) : 0 ≤ alphaFilter α t := by
  rw [alphaFilter_def]; split_ifs with ht
  · exact mul_nonneg (mul_nonneg (sq_nonneg α) ht) (Real.exp_pos _).le
  · exact le_rfl

/-- `alphaFilter α` is measurable on $\mathbb{R}$. -/
theorem measurable_alphaFilter (α : ℝ) : Measurable (alphaFilter α) :=
  Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

private lemma hasDerivAt_alphaAntideriv (α t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -(α * s + 1) * Real.exp (-α * s))
      (α ^ 2 * t * Real.exp (-α * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -(α * s + 1)) (-α) t :=
    (((hasDerivAt_id' t).const_mul α).add_const (1 : ℝ)).neg.congr_deriv (by ring)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-α * s)) (Real.exp (-α * t) * (-α)) t :=
    (((hasDerivAt_id' t).const_mul (-α)).exp).congr_deriv (by ring)
  exact (hlin.mul hexp).congr_deriv (by ring)

private lemma tendsto_mul_exp_neg_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ t * Real.exp (-α * t)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ ↦ α⁻¹ * ((α * t) ^ 1 * Real.exp (-(α * t)))) atTop (𝓝 (α⁻¹ * 0)) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hα)).const_mul α⁻¹
  rw [mul_zero] at h0; refine h0.congr fun t ↦ ?_
  rw [pow_one, show -(α * t) = -α * t by ring]; field_simp [hα.ne']

private lemma tendsto_exp_neg_mul_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
  (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)).congr
    fun _ ↦ by simp [neg_mul]

private lemma tendsto_alphaAntideriv_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun s : ℝ ↦ -(α * s + 1) * Real.exp (-α * s)) atTop (𝓝 0) := by
  have hsum :=
    (((tendsto_mul_exp_neg_atTop hα).const_mul α).add (tendsto_exp_neg_mul_atTop hα)).neg
  rw [mul_zero, add_zero, neg_zero] at hsum; exact hsum.congr fun _ ↦ by ring

/-- For $\alpha > 0$, `alphaFilter α` is integrable on $(0, \infty)$. -/
theorem integrableOn_alphaFilter {α : ℝ} (hα : 0 < α) : IntegrableOn (alphaFilter α) (Set.Ioi 0) :=
  (integrableOn_Ioi_deriv_of_nonneg' (fun t _ ↦ hasDerivAt_alphaAntideriv α t)
    (fun _ ht ↦ mul_nonneg (mul_nonneg (sq_nonneg α) ht.out.le) (Real.exp_pos _).le)
    (tendsto_alphaAntideriv_atTop hα)).congr_fun
    (fun _ ht ↦ (alphaFilter_of_nonneg ht.out.le).symm) measurableSet_Ioi

/-- **Unit normalization of `alphaFilter`**: for $\alpha > 0$,
$\int_0^\infty \eta_\alpha(t)\,dt = 1$. -/
theorem alphaFilter_integral_eq_one {α : ℝ} (hα : 0 < α) :
    ∫ t in Set.Ioi (0 : ℝ), alphaFilter α t = 1 := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ alphaFilter_of_nonneg ht.out.le,
    integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ ↦ hasDerivAt_alphaAntideriv α t)
      (fun _ ht ↦ mul_nonneg (mul_nonneg (sq_nonneg α) ht.out.le) (Real.exp_pos _).le)
      (tendsto_alphaAntideriv_atTop hα)]; simp

/-- **Exact Fourier transform of `alphaFilter`** (Section 4.2, lines 1020, 1024, 1028): for
$\alpha > 0$ and $k \in \mathbb{R}$,
$\int_0^\infty e^{-2\pi i k t} \eta_\alpha(t)\,dt = \alpha^2 / (\alpha + 2\pi i k)^2$. -/
theorem alphaFilter_fourier_eq {α : ℝ} (hα : 0 < α) (k : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ))) *
          (alphaFilter α t : ℂ) =
      (α : ℂ) ^ 2 / ((α : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ^ 2 := by
  set z : ℂ := (α : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
  have hz_ne : z ≠ 0 := fun hz0 ↦ by
    have hre : z.re = 0 := by rw [hz0, Complex.zero_re]
    have hre2 : z.re = α := by simp [z]
    linarith
  let F : ℝ → ℂ := fun t ↦ -((z * (t : ℂ) + 1) / z ^ 2) * Complex.exp (-z * (t : ℂ))
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F ((t : ℂ) * Complex.exp (-z * (t : ℂ))) t := by
    intro t _
    have ht : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ -((z * (s : ℂ) + 1) / z ^ 2)) (-(z / z ^ 2)) t :=
      (((ht.const_mul z).add_const (1 : ℂ)).div_const (z ^ 2)).neg.congr_deriv (by ring)
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-z * (s : ℂ)))
        (Complex.exp (-z * (t : ℂ)) * (-z)) t :=
      (Complex.hasDerivAt_exp (-z * (t : ℂ))).comp t ((ht.const_mul (-z)).congr_deriv (by ring))
    exact (hlin.mul hexp).congr_deriv (by field_simp [hz_ne]; ring)
  have hnorm_exp : ∀ t : ℝ, ‖Complex.exp (-z * (t : ℂ))‖ = Real.exp (-α * t) := fun t ↦ by
    rw [Complex.norm_exp]; congr 1; simp [z]
  have hint_core : IntegrableOn (fun t : ℝ ↦ (t : ℂ) * Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) := by
    refine ((integrableOn_alphaFilter hα).const_mul (α ^ 2)⁻¹).mono' (by fun_prop) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t ht ↦ le_of_eq ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.out.le, hnorm_exp t,
      alphaFilter_of_nonneg ht.out.le]; field_simp [hα.ne']
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmaj := ((tendsto_mul_exp_neg_atTop hα).const_mul (‖z‖ / ‖z‖ ^ 2)).add
      ((tendsto_exp_neg_mul_atTop hα).const_mul (1 / ‖z‖ ^ 2))
    rw [mul_zero, mul_zero, add_zero] at hmaj
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    simp only [F, norm_mul, norm_neg, norm_div, norm_pow, hnorm_exp]
    have htri : ‖z * (t : ℂ) + 1‖ ≤ ‖z‖ * t + 1 :=
      (norm_add_le _ _).trans_eq (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht,
        norm_one])
    calc (‖z * (t : ℂ) + 1‖ / ‖z‖ ^ 2) * Real.exp (-α * t)
        ≤ ((‖z‖ * t + 1) / ‖z‖ ^ 2) * Real.exp (-α * t) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htri (sq_nonneg ‖z‖))
            (Real.exp_pos _).le
      _ = (‖z‖ / ‖z‖ ^ 2) * (t * Real.exp (-α * t)) +
            (1 / ‖z‖ ^ 2) * Real.exp (-α * t) := by ring
  have hint_eq := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_core htend
  rw [show (0 : ℂ) - F 0 = 1 / z ^ 2 by simp [F]] at hint_eq
  have hcongr : ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ))) *
          (alphaFilter α t : ℂ) =
      ∫ t in Set.Ioi (0 : ℝ), (α : ℂ) ^ 2 * ((t : ℂ) * Complex.exp (-z * (t : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [alphaFilter_of_nonneg ht.out.le]; push_cast
    have hexp_eq : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ))) *
        Complex.exp (-(α : ℂ) * (t : ℂ)) = Complex.exp (-z * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; simp only [z]; ring
    linear_combination (α : ℂ) ^ 2 * (t : ℂ) * hexp_eq
  rw [hcongr, integral_const_mul, hint_eq, mul_one_div]

/-- Event-driven synaptic phase-interaction function
$H(\theta) = T^{-1} \int_0^\infty \mathcal{Z}^v((2\pi / T) t - \theta) \eta_\alpha(t)\,dt$. -/
noncomputable def synapticH (T α : ℝ) (Zv : ℝ → ℝ) (θ : ℝ) : ℝ :=
  T⁻¹ * ∫ t in Set.Ioi (0 : ℝ), Zv ((2 * Real.pi / T) * t - θ) * alphaFilter α t

theorem synapticH_def (T α : ℝ) (Zv : ℝ → ℝ) (θ : ℝ) :
    synapticH T α Zv θ =
      T⁻¹ * ∫ t in Set.Ioi (0 : ℝ), Zv ((2 * Real.pi / T) * t - θ) * alphaFilter α t := rfl

/-- Change-of-variables representation $H(\theta) = (2\pi)^{-1} \int_0^\infty \mathcal{Z}^v(u -
\theta) \eta_\alpha(u / \omega)\,du$ with $\omega = 2\pi / T$ (Section 4.2, line 1014). -/
theorem synapticH_eq_phase_integral {T : ℝ} (hT : 0 < T) (α : ℝ) (Zv : ℝ → ℝ) (θ : ℝ) :
    synapticH T α Zv θ = (2 * Real.pi)⁻¹ *
      ∫ u in Set.Ioi (0 : ℝ), Zv (u - θ) * alphaFilter α (u / (2 * Real.pi / T)) := by
  set ω : ℝ := 2 * Real.pi / T
  have hω : 0 < ω := div_pos Real.two_pi_pos hT
  let g : ℝ → ℝ := fun u ↦ Zv (u - θ) * alphaFilter α (u / ω)
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), Zv (ω * t - θ) * alphaFilter α t =
      ∫ t in Set.Ioi (0 : ℝ), g (ω * t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      simp only [g, mul_div_cancel_left₀ t hω.ne']
  rw [synapticH_def, hcongr, integral_comp_mul_left_Ioi g 0 hω, mul_zero, smul_eq_mul, ← mul_assoc]
  congr 1; simp only [ω]; field_simp [hT.ne', Real.two_pi_pos.ne']

/-- If $\mathcal{Z}^v$ is $2\pi$-periodic, then `synapticH T α Zv` is $2\pi$-periodic. -/
theorem periodic_synapticH (T α : ℝ) {Zv : ℝ → ℝ} (hZv : Function.Periodic Zv (2 * Real.pi)) :
    Function.Periodic (synapticH T α Zv) (2 * Real.pi) := by
  intro θ; rw [synapticH_def, synapticH_def]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [show (2 * Real.pi / T) * t - (θ + 2 * Real.pi) =
    ((2 * Real.pi / T) * t - θ) - 2 * Real.pi by ring, hZv.sub_eq]

private lemma exists_abs_le_of_continuous_periodic {Zv : ℝ → ℝ} (hcont : Continuous Zv)
    (hper : Function.Periodic Zv (2 * Real.pi)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |Zv x| ≤ C := by
  have hbdd : Bornology.IsBounded (Set.range Zv) := by
    rw [← hper.image_Icc Real.two_pi_pos 0]; exact (isCompact_Icc.image hcont).isBounded
  obtain ⟨M, hM⟩ := hbdd.exists_norm_le
  exact ⟨max M 0, le_max_right M 0, fun x ↦
    (Real.norm_eq_abs _ ▸ hM (Zv x) ⟨x, rfl⟩).trans (le_max_left M 0)⟩

/-- **Exact complex Fourier coefficients of `synapticH`** (Section 4.2, line 1028): for $T > 0$,
$\alpha > 0$, and continuous $2\pi$-periodic $\mathcal{Z}^v : \mathbb{R} \to \mathbb{R}$,
$H_n = \alpha^2 \mathcal{Z}^v_{-n} / (T (\alpha + 2\pi i n / T)^2)$ for all $n \in \mathbb{Z}$. -/
theorem fourierCoeff_synapticH_eq {T α : ℝ} (hT : 0 < T) (hα : 0 < α) {Zv : ℝ → ℝ}
    (hcont : Continuous Zv) (hper : Function.Periodic Zv (2 * Real.pi)) (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun θ ↦ (synapticH T α Zv θ : ℂ)) n =
      ((α : ℂ) ^ 2 * fourierCoeffOn Real.two_pi_pos (fun θ ↦ (Zv θ : ℂ)) (-n)) /
        ((T : ℂ) * ((α : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (T : ℂ)) ^ 2) := by
  obtain ⟨C, _, hC⟩ := exists_abs_le_of_continuous_periodic hcont hper
  set ω : ℝ := 2 * Real.pi / T
  let F : ℝ → ℝ → ℂ := fun θ t ↦
    (Zv (ω * t - θ) : ℂ) * (alphaFilter α t : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))
  have hF_meas : Measurable (Function.uncurry F) := by
    have h1 : Measurable fun p : ℝ × ℝ ↦ (Zv (ω * p.2 - p.1) : ℂ) :=
      Complex.continuous_ofReal.measurable.comp
        (hcont.measurable.comp ((measurable_const.mul measurable_snd).sub measurable_fst))
    have h2 : Measurable fun p : ℝ × ℝ ↦ (alphaFilter α p.2 : ℂ) :=
      Complex.continuous_ofReal.measurable.comp ((measurable_alphaFilter α).comp measurable_snd)
    have h3 : Measurable fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * (n : ℂ) * (p.1 : ℂ)) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (-Complex.I * (n : ℂ) * (p.1 : ℂ))).measurable
    exact (h1.mul h2).mul h3
  have hF_prod : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc 0 (2 * Real.pi))).prod (volume.restrict (Set.Ioi 0))) := by
    rw [Set.uIoc_of_le Real.two_pi_pos.le]
    refine ((integrable_const C).mul_prod (integrableOn_alphaFilter hα).norm).mono'
      hF_meas.aestronglyMeasurable (Eventually.of_forall fun ⟨θ, t⟩ ↦ ?_)
    let x : ℝ := -((n : ℝ) * θ)
    have hexp_norm : ‖Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
      rw [show -Complex.I * (n : ℂ) * (θ : ℂ) = (x : ℂ) * Complex.I by simp [x]; ring,
        Complex.norm_exp_ofReal_mul_I]
    simp only [Function.uncurry_apply_pair, F, norm_mul, hexp_norm, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _)
  have hpoint : ∀ θ : ℝ,
      (synapticH T α Zv θ : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
        ((T⁻¹ : ℝ) : ℂ) * ∫ t in Set.Ioi (0 : ℝ), F θ t := fun θ ↦ by
    rw [synapticH_def, Complex.ofReal_mul, ← integral_complex_ofReal, mul_assoc,
      ← integral_mul_const]
    exact congrArg (((T⁻¹ : ℝ) : ℂ) * ·)
      (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [F, ω, mul_assoc])
  have hinner : ∀ t : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ t =
      (2 * (Real.pi : ℂ)) * fourierCoeffOn Real.two_pi_pos (fun θ ↦ (Zv θ : ℂ)) (-n) *
        (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) / T : ℝ) * (t : ℂ))) *
          (alphaFilter α t : ℂ)) := fun t ↦ by
    let g : ℝ → ℂ := fun u ↦ (Zv u : ℂ) * Complex.exp (-Complex.I * ((-n : ℤ) : ℂ) * (u : ℂ))
    have hg_per : Function.Periodic g (2 * Real.pi) := fun u ↦ by
      simp only [g, hper u]; congr 1
      rw [show -Complex.I * ((-n : ℤ) : ℂ) * ((u + 2 * Real.pi : ℝ) : ℂ) =
        -Complex.I * ((-n : ℤ) : ℂ) * (u : ℂ) + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
          push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hrew : ∀ θ : ℝ, F θ t =
        (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) / T : ℝ) * (t : ℂ))) *
          (alphaFilter α t : ℂ)) * g (ω * t - θ) := fun θ ↦ by
      simp only [F, g]
      have hexp : Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) / T : ℝ) * (t : ℂ))) *
            Complex.exp (-Complex.I * ((-n : ℤ) : ℂ) * ((ω * t - θ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; simp only [ω]; push_cast; field_simp [hT.ne']; ring
      rw [hexp]; ring
    simp_rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left]
    have hper_int :
        ∫ u in (ω * t - 2 * Real.pi)..(ω * t - 0), g u = ∫ u in (0 : ℝ)..(2 * Real.pi), g u := by
      rw [show ω * t - 0 = (ω * t - 2 * Real.pi) + 2 * Real.pi by ring,
        hg_per.intervalIntegral_add_eq (ω * t - 2 * Real.pi) 0, zero_add]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    have hcoeff : ∫ u in (0 : ℝ)..(2 * Real.pi), g u =
        (2 * (Real.pi : ℂ)) * fourierCoeffOn Real.two_pi_pos (fun θ ↦ (Zv θ : ℂ)) (-n) := by
      rw [fourierCoeffOn_real_eq, ← mul_assoc,
        show (2 * (Real.pi : ℂ)) * ((2 * Real.pi : ℝ)⁻¹ : ℂ) = 1 by push_cast; field_simp [h2pi],
        one_mul]
    rw [hper_int, hcoeff]; ring
  rw [fourierCoeffOn_real_eq]
  simp_rw [hpoint, intervalIntegral.integral_const_mul]
  rw [intervalIntegral_integral_swap hF_prod]
  simp_rw [hinner]
  rw [integral_const_mul, alphaFilter_fourier_eq hα ((n : ℝ) / T)]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hT_c : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hz_ne : ((α : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (T : ℂ)) ≠ 0 := fun hz0 ↦ by
    have hre : ((α : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (T : ℂ)).re = 0 := by
      rw [hz0, Complex.zero_re]
    have hre_calc : ((α : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (T : ℂ)).re = α := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (T : ℂ) =
        ((2 * Real.pi * (n : ℝ) / T : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp
    linarith
  rw [show ((α : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) / T : ℝ) : ℂ)) =
    (α : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (T : ℂ) by push_cast; ring]
  push_cast; field_simp [h2pi, hT_c, hz_ne]

/-- **Pulsatile fast-synapse limit** (Section 4.2, lines 1034–1036): for $T > 0$, continuous
$2\pi$-periodic $\mathcal{Z}^v : \mathbb{R} \to \mathbb{R}$, and $\theta \in \mathbb{R}$,
$\lim_{\alpha \to \infty} H_\alpha(\theta) = T^{-1} \mathcal{Z}^v(-\theta)$. -/
theorem tendsto_synapticH_atTop {T : ℝ} (hT : 0 < T) {Zv : ℝ → ℝ}
    (hcont : Continuous Zv) (hper : Function.Periodic Zv (2 * Real.pi)) (θ : ℝ) :
    Tendsto (fun α : ℝ ↦ synapticH T α Zv θ) atTop (𝓝 (T⁻¹ * Zv (-θ))) := by
  obtain ⟨C, _, hC⟩ := exists_abs_le_of_continuous_periodic hcont hper
  set ω : ℝ := 2 * Real.pi / T
  have hω : 0 < ω := div_pos Real.two_pi_pos hT
  let F : ℝ → ℝ → ℝ := fun α u ↦ Zv (ω * (u / α) - θ) * (u * Real.exp (-u))
  have hrescaled : ∀ {α : ℝ}, 0 < α →
      synapticH T α Zv θ = T⁻¹ * ∫ u in Set.Ioi (0 : ℝ), F α u := fun {α} hα ↦ by
    rw [synapticH_eq_phase_integral hT]
    let g : ℝ → ℝ := fun u ↦ Zv (u - θ) * alphaFilter α (u / ω)
    have hcomp := integral_comp_mul_left_Ioi g 0 (div_pos hω hα)
    rw [mul_zero, smul_eq_mul] at hcomp
    have hg_eq : ∫ v in Set.Ioi (0 : ℝ), g ((ω / α) * v) =
        α * ∫ v in Set.Ioi (0 : ℝ), F α v := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
      have hv_div : 0 ≤ v / α := div_nonneg hv.out.le hα.le
      have harg1 : (ω / α) * v / ω = v / α := by field_simp [hω.ne', hα.ne']
      have harg2 : (ω / α) * v = ω * (v / α) := by ring
      dsimp only [g, F]
      rw [harg1, harg2, alphaFilter_of_nonneg hv_div]
      rw [show -α * (v / α) = -v by field_simp [hα.ne']]
      field_simp [hα.ne']
    have heq_int : ∫ u in Set.Ioi (0 : ℝ), g u =
        ω * ∫ v in Set.Ioi (0 : ℝ), F α v := by
      have h1 : ∫ u in Set.Ioi (0 : ℝ), g u =
          (ω / α) * ∫ v in Set.Ioi (0 : ℝ), g ((ω / α) * v) := by
        rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (div_pos hω hα).ne', one_mul]
      rw [h1, hg_eq, ← mul_assoc, div_mul_cancel₀ ω hα.ne']
    rw [show (∫ u in Set.Ioi (0 : ℝ), Zv (u - θ) * alphaFilter α (u / ω)) =
        ∫ u in Set.Ioi (0 : ℝ), g u from rfl, heq_int, ← mul_assoc]
    congr 1; simp only [ω]; field_simp [hT.ne', Real.two_pi_pos.ne']
  have hdct : Tendsto (fun α : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ), F α u) atTop
      (𝓝 (∫ u in Set.Ioi (0 : ℝ), Zv (-θ) * (u * Real.exp (-u)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ C * ‖alphaFilter 1 u‖) ?_ ?_
      ((integrableOn_alphaFilter zero_lt_one).norm.const_mul C) ?_
    · exact Eventually.of_forall fun α ↦ (by fun_prop : Continuous (F α)).aestronglyMeasurable
    · refine Eventually.of_forall fun α ↦ ?_
      rw [ae_restrict_iff' measurableSet_Ioi]; refine Eventually.of_forall fun u hu ↦ ?_
      simp only [F, norm_mul, Real.norm_eq_abs, alphaFilter_of_nonneg hu.out.le, one_pow, one_mul,
        neg_one_mul]
      exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
    · refine Eventually.of_forall fun u ↦ ?_
      have hdiv : Tendsto (fun α : ℝ ↦ u / α) atTop (𝓝 0) := by
        have h0 := tendsto_inv_atTop_zero.const_mul u; rw [mul_zero] at h0
        exact h0.congr fun α ↦ (div_eq_mul_inv u α).symm
      have harg : Tendsto (fun α : ℝ ↦ ω * (u / α) - θ) atTop (𝓝 (-θ)) := by
        have h0 := (hdiv.const_mul ω).sub_const θ; rwa [mul_zero, zero_sub] at h0
      exact ((hcont.tendsto (-θ)).comp harg).mul tendsto_const_nhds
  have hlim_int : ∫ u in Set.Ioi (0 : ℝ), Zv (-θ) * (u * Real.exp (-u)) = Zv (-θ) := by
    rw [show (∫ u in Set.Ioi (0 : ℝ), Zv (-θ) * (u * Real.exp (-u))) =
        Zv (-θ) * ∫ u in Set.Ioi (0 : ℝ), alphaFilter 1 u by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ hu ↦
        by simp [alphaFilter_of_nonneg hu.out.le],
      alphaFilter_integral_eq_one zero_lt_one, mul_one]
  rw [hlim_int] at hdct; refine (hdct.const_mul T⁻¹).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα; exact (hrescaled hα).symm

end SynapticAlphaFilter

end Papers.arxiv_2308_09655
