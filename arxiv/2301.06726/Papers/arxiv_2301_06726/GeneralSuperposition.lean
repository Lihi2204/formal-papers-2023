module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kotaro Sakuraba, Wataru Kurebayashi, Masato Hisakado, Shintaro Mori,
"Self-exciting negative binomial distribution process and critical properties of intensity
distribution", arXiv:2301.06726v2 (20230501.v2.2.tex), https://arxiv.org/abs/2301.06726.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2301_06726.FiniteSuperposition
public import TauCeti.Probability.Distributions.InverseGamma.Basic

import PaperLib.Analysis.LaplaceTransform.WienerIkehara.CarrChmaj
import PaperLib.Analysis.LaplaceTransform.WienerIkehara.IkeharaDelange
import TauCeti.Probability.Distributions.InverseGamma.Moments

/-!
# General Exponential Superposition and Power-Law Memory Kernels

Formalization of Sections 3.D and 4.d of Sakuraba, Kurebayashi, Hisakado, and Mori
(`arXiv:2301.06726v2`, `20230501.v2.2.tex`), re-exporting finite exponential superpositions from
`Papers.«arxiv-2301.06726».FiniteSuperposition`.

## Main declarations

- `HawkesNBD.contSuperpositionKernel`, `HawkesNBD.integral_Ioi_contSuperpositionKernel_eq_one`,
  `HawkesNBD.contSuperpositionAlpha`, `HawkesNBD.contSuperpositionExcessExponent`,
  `HawkesNBD.tendsto_contSuperpositionExcessExponent_zero`,
  `HawkesNBD.cgf_gammaMeasure_critical_contSuperposition_eq`,
  `HawkesNBD.tendsto_cgf_gammaMeasure_sub_log_contSuperposition`,
  `HawkesNBD.tendsto_critical_density_contSuperposition_tauberian`,
  `HawkesNBD.tendsto_critical_density_gammaMeasure_contSuperposition_tauberian`,
  `HawkesNBD.tendsto_critical_cumulative_contSuperposition_ikehara_delange`,
  `HawkesNBD.tendsto_critical_cumulative_gammaMeasure_contSuperposition_ikehara_delange`.
- `HawkesNBD.powerLawMemoryKernel`, `HawkesNBD.powerLawMemoryKernel_eq_integral_gammaMeasure`,
  `HawkesNBD.powerLawMemoryKernel_eq_integral_inverseGammaMeasure`,
  `HawkesNBD.integral_Ioi_powerLawMemoryKernel_eq_one`, `HawkesNBD.powerLawAlpha`,
  `HawkesNBD.powerLawAlpha_eq`, `HawkesNBD.not_integrable_id_inverseGammaMeasure_powerLaw`,
  `HawkesNBD.powerLawExcessExponent`, `HawkesNBD.tendsto_powerLawExcessExponent_zero`,
  `HawkesNBD.tendsto_critical_cumulative_gammaMeasure_powerLaw_ikehara_delange`,
  `HawkesNBD.section4d_powerLaw_gamma11_witness`.

## Source correspondence

In `20230501.v2.2.tex` (lines 721--755, 956--1006):
- `\label{General}`, `\eqref{eq:alpha}`, and small-`\omega` limit (line 733):
  `HawkesNBD.contSuperpositionKernel`, `HawkesNBD.integral_Ioi_contSuperpositionKernel_eq_one`,
  `HawkesNBD.contSuperpositionAlpha`, `HawkesNBD.contSuperpositionExcessExponent`,
  `HawkesNBD.tendsto_contSuperpositionExcessExponent_zero`,
  `HawkesNBD.cgf_gammaMeasure_critical_contSuperposition_eq`,
  `HawkesNBD.tendsto_cgf_gammaMeasure_sub_log_contSuperposition`,
  `HawkesNBD.tendsto_critical_density_contSuperposition_tauberian`,
  `HawkesNBD.tendsto_critical_density_gammaMeasure_contSuperposition_tauberian`,
  `HawkesNBD.tendsto_critical_cumulative_contSuperposition_ikehara_delange`,
  `HawkesNBD.tendsto_critical_cumulative_gammaMeasure_contSuperposition_ikehara_delange`.
- `\eqref{eq:power}`: `HawkesNBD.powerLawMemoryKernel`,
  `HawkesNBD.powerLawMemoryKernel_eq_integral_gammaMeasure`,
  `HawkesNBD.powerLawMemoryKernel_eq_integral_inverseGammaMeasure`,
  `HawkesNBD.integral_Ioi_powerLawMemoryKernel_eq_one`.
- `\eqref{eq:power2}`: `HawkesNBD.powerLawAlpha`, `HawkesNBD.powerLawAlpha_eq`,
  `HawkesNBD.not_integrable_id_inverseGammaMeasure_powerLaw`, `HawkesNBD.powerLaw_exponent_eq`,
  `HawkesNBD.powerLawExcessExponent`, `HawkesNBD.tendsto_powerLawExcessExponent_zero`,
  `HawkesNBD.tendsto_critical_cumulative_gammaMeasure_powerLaw_ikehara_delange`,
  `HawkesNBD.section4d_powerLaw_gamma11_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_06726
namespace HawkesNBD

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Matrix Topology

/-! ### 4. Continuous superposition and power-law memory kernels -/

section ContinuousAndPowerLaw

/-- Continuous superposition memory kernel:
$h(t) = \frac{1}{n} \int_0^\infty n(\tau) \frac{1}{\tau} \mathrm{e}^{-t/\tau}\,\mathrm{d}\tau$,
where $n = \int_0^\infty n(\tau)\,\mathrm{d}\tau$. -/
noncomputable def contSuperpositionKernel (nFun : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ τ in Ioi (0 : ℝ), nFun τ * (1 / τ) * Real.exp (-t / τ)) /
    (∫ τ in Ioi (0 : ℝ), nFun τ)

/-- Definitional unfolding lemma for `HawkesNBD.contSuperpositionKernel`. -/
lemma contSuperpositionKernel_def (nFun : ℝ → ℝ) (t : ℝ) :
    contSuperpositionKernel nFun t =
      (∫ τ in Ioi (0 : ℝ), nFun τ * (1 / τ) * Real.exp (-t / τ)) /
        (∫ τ in Ioi (0 : ℝ), nFun τ) := rfl

/-- Normalization $\int_0^\infty h(t)\,\mathrm{d}t = 1$ for any nonnegative integrable weight
`nFun` on `(0, ∞)` with positive total branching ratio $n = \int_0^\infty n(\tau)\,\mathrm{d}\tau$,
proved via Tonelli/Fubini on `(0, ∞) × (0, ∞)`. -/
theorem integral_Ioi_contSuperpositionKernel_eq_one {nFun : ℝ → ℝ}
    (hn_nonneg : ∀ τ ∈ Ioi (0 : ℝ), 0 ≤ nFun τ)
    (hn_int : IntegrableOn nFun (Ioi 0))
    (hn_pos : 0 < ∫ τ in Ioi (0 : ℝ), nFun τ) :
    ∫ t in Ioi (0 : ℝ), contSuperpositionKernel nFun t = 1 := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let g : ℝ → ℝ → ℝ := fun τ t ↦ nFun τ * (1 / τ) * Real.exp (-t / τ)
  have hkern : Measurable fun z : ℝ × ℝ ↦ (1 / z.1) * Real.exp (-z.2 / z.1) := by fun_prop
  have hf_meas : AEStronglyMeasurable (Function.uncurry g) (μ.prod μ) :=
    (hn_int.aestronglyMeasurable.comp_fst.mul hkern.aestronglyMeasurable).congr
      (Eventually.of_forall fun z ↦ by dsimp [Function.uncurry, g]; ring)
  have hinner : ∀ τ ∈ Ioi (0 : ℝ),
      Integrable (fun t ↦ g τ t) μ ∧ ∫ t, g τ t ∂μ = nFun τ := fun τ hτ ↦ by
    rw [show (fun t ↦ g τ t) = fun t ↦ (nFun τ * (1 / τ)) * Real.exp (-τ⁻¹ * t) by
      ext t; dsimp [g]; rw [show -t / τ = -τ⁻¹ * t by ring, mul_assoc]]
    exact ⟨(integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hτ)) 0).const_mul _, by
      rw [integral_const_mul, show (∫ t, Real.exp (-τ⁻¹ * t) ∂μ) = τ by
        simpa [μ, neg_zero, Real.exp_zero, inv_inv] using
          integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hτ)) 0]
      field_simp [hτ.ne']⟩
  have hf_prod_int : Integrable (Function.uncurry g) (μ.prod μ) := by
    rw [integrable_prod_iff hf_meas]
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ; exact (hinner τ hτ).1,
      hn_int.congr_fun_ae ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hnn : ∀ t, ‖Function.uncurry g (τ, t)‖ = g τ t := fun t ↦ Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (hn_nonneg τ hτ) (one_div_nonneg.mpr hτ.le)) (Real.exp_pos _).le)
    simp_rw [hnn]; exact (hinner τ hτ).2.symm
  rw [show (∫ t in Ioi (0 : ℝ), contSuperpositionKernel nFun t) =
      (∫ t, ∫ τ, g τ t ∂μ ∂μ) / (∫ τ in Ioi (0 : ℝ), nFun τ) by
    simpa [contSuperpositionKernel_def, μ, g] using
      integral_div (∫ τ in Ioi (0 : ℝ), nFun τ) (fun t ↦ ∫ τ in Ioi (0 : ℝ), g τ t),
    (integral_integral_swap hf_prod_int).symm, show (∫ τ, ∫ t, g τ t ∂μ ∂μ) =
      ∫ τ in Ioi (0 : ℝ), nFun τ by
    exact integral_congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ; exact (hinner τ hτ).2),
    div_self hn_pos.ne']

/-- Effective relaxation scale $\alpha = \int_0^\infty n(\tau)\,\tau\,\mathrm{d}\tau$ for a
continuous superposition of exponential kernels (`\eqref{eq:alpha}`). -/
noncomputable def contSuperpositionAlpha (nFun : ℝ → ℝ) : ℝ := ∫ τ in Ioi (0 : ℝ), nFun τ * τ

lemma contSuperpositionAlpha_def (nFun : ℝ → ℝ) :
    contSuperpositionAlpha nFun = ∫ τ in Ioi (0 : ℝ), nFun τ * τ := rfl

/-- Excess-intensity power-law exponent $1 - \frac{2\nu_0 \alpha}{\omega + 1}$ for a continuous
exponential superposition kernel (`\eqref{eq:alpha}`, line 733). -/
noncomputable def contSuperpositionExcessExponent (ν₀ : ℝ) (nFun : ℝ → ℝ) (ω : ℝ) : ℝ :=
  1 - 2 * ν₀ * contSuperpositionAlpha nFun / (ω + 1)

/-- Definitional unfolding lemma for `HawkesNBD.contSuperpositionExcessExponent`. -/
lemma contSuperpositionExcessExponent_def (ν₀ : ℝ) (nFun : ℝ → ℝ) (ω : ℝ) :
    contSuperpositionExcessExponent ν₀ nFun ω =
      1 - 2 * ν₀ * contSuperpositionAlpha nFun / (ω + 1) := rfl

/-- Small-$\omega$ limit of `contSuperpositionExcessExponent` (Section 3.D, line 733): as
$\omega \to 0^+$, the excess-intensity exponent converges to the Poisson--Hawkes limit
$1 - 2\nu_0 \alpha$. -/
theorem tendsto_contSuperpositionExcessExponent_zero (ν₀ : ℝ) (nFun : ℝ → ℝ) :
    Tendsto (contSuperpositionExcessExponent ν₀ nFun) (𝓝[>] 0)
      (𝓝 (1 - 2 * ν₀ * contSuperpositionAlpha nFun)) := by
  have hfn : contSuperpositionExcessExponent ν₀ nFun =
      fun ω : ℝ ↦ 1 - 2 * ν₀ * contSuperpositionAlpha nFun / (ω + 1) := rfl
  have hcont :
      ContinuousAt (fun ω : ℝ ↦ 1 - 2 * ν₀ * contSuperpositionAlpha nFun / (ω + 1)) 0 :=
    continuousAt_const.sub
      (continuousAt_const.div (continuousAt_id.add continuousAt_const) (by norm_num))
  rw [hfn]
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Exact cumulant-generating function of `gammaMeasure (2 * ν₀ * α / (ω + 1)) ε` at `-s` for a
continuous exponential superposition kernel (`\eqref{eq:alpha}`). -/
theorem cgf_gammaMeasure_critical_contSuperposition_eq {nFun : ℝ → ℝ} {ν₀ ω ε s : ℝ}
    (hα : 0 < contSuperpositionAlpha nFun) (hν₀ : 0 < ν₀) (hω : 0 ≤ ω) (hε : 0 < ε)
    (hs : -ε < s) :
    cgf id (gammaMeasure (2 * ν₀ * contSuperpositionAlpha nFun / (ω + 1)) ε) (-s) =
      -(2 * ν₀ * contSuperpositionAlpha nFun / (ω + 1)) * Real.log (1 + s / ε) := by
  rw [TauCeti.Probability.cgf_id_gammaMeasure (by positivity) hε (t := -s) (by linarith),
    neg_div, sub_neg_eq_add]

/-- Small-cutoff limit $\varepsilon \to 0^+$ of the renormalized log-Laplace transform of
`gammaMeasure (2 * ν₀ * α / (ω + 1)) ε` for a continuous superposition kernel (`\eqref{eq:alpha}`).
-/
theorem tendsto_cgf_gammaMeasure_sub_log_contSuperposition {nFun : ℝ → ℝ} {ν₀ ω s : ℝ}
    (hα : 0 < contSuperpositionAlpha nFun) (hν₀ : 0 < ν₀) (hω : 0 ≤ ω) (hs : 0 < s) :
    Tendsto (fun ε : ℝ ↦
        cgf id (gammaMeasure (2 * ν₀ * contSuperpositionAlpha nFun / (ω + 1)) ε) (-s) -
          (2 * ν₀ * contSuperpositionAlpha nFun / (ω + 1)) * Real.log ε)
      (𝓝[>] 0) (𝓝 (-(2 * ν₀ * contSuperpositionAlpha nFun / (ω + 1)) * Real.log s)) := by
  set a : ℝ := 2 * ν₀ * contSuperpositionAlpha nFun / (ω + 1)
  have hcont : ContinuousAt (fun ε : ℝ ↦ -a * Real.log (ε + s)) 0 :=
    continuousAt_const.mul ((continuousAt_id.add continuousAt_const).log
      (by simp [hs.ne'] : (0 : ℝ) + s ≠ 0))
  have hlim : Tendsto (fun ε : ℝ ↦ -a * Real.log (ε + s)) (𝓝[>] 0) (𝓝 (-a * Real.log s)) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [cgf_gammaMeasure_critical_contSuperposition_eq hα hν₀ hω hε (by linarith),
    show 1 + s / ε = (ε + s) / ε by field_simp, Real.log_div (by linarith) hε.ne']; ring

private lemma integrableOn_exp_gammaPDFReal_cont {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ σ ∈ Ioo (-ε) 0,
      IntegrableOn (fun ξ : ℝ ↦ Real.exp (-σ * ξ) * gammaPDFReal a ε ξ) (Ioi 0) :=
  fun σ hσ ↦ by
    have hint := TauCeti.Probability.integrable_exp_mul_id_gammaMeasure ha hε
      (t := -σ) (by linarith [hσ.1])
    rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi ha hε] at hint
    refine hint.congr_fun (fun ξ (hξ : 0 < ξ) ↦ ?_) measurableSet_Ioi
    dsimp only [smul_eq_mul]; rw [TauCeti.Probability.gammaPDFReal_of_nonneg hξ.le]; ring

private lemma antitoneOn_gammaPDFReal_of_le_cont {a ε : ℝ} {S : Set ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hS_conv : Convex ℝ S) (hS_pos : S ⊆ Ioi 0)
    (hle : ∀ ξ ∈ S, a - 1 ≤ ε * ξ) : AntitoneOn (gammaPDFReal a ε) S := by
  have hf_anti : AntitoneOn (fun ξ : ℝ ↦ ξ ^ (a - 1) * Real.exp (-(ε * ξ))) S := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun ξ : ℝ ↦ ξ ^ (a - 2) * Real.exp (-(ε * ξ)) * (a - 1 - ε * ξ)) hS_conv
      ((continuousOn_id.rpow_const fun ξ hξ ↦ Or.inl (hS_pos hξ).ne').mul (by fun_prop))
      (fun ξ hξ ↦ by
        have hξ_pos : 0 < ξ := hS_pos (interior_subset hξ)
        have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (a - 1)) ((a - 1) * ξ ^ (a - 2)) ξ := by
          simpa [show a - 1 - 1 = a - 2 by ring] using
            (hasDerivAt_id ξ).rpow_const (p := a - 1) (Or.inl hξ_pos.ne')
        have hexp :
            HasDerivAt (fun x : ℝ ↦ Real.exp (-(ε * x))) (-ε * Real.exp (-(ε * ξ))) ξ := by
          have hlin : HasDerivAt (fun x : ℝ ↦ -(ε * x)) (-ε) ξ :=
            (((hasDerivAt_id ξ).const_mul ε).neg).congr_deriv (by ring)
          exact (hlin.exp).congr_deriv (by ring)
        have hpow_mul : ξ ^ (a - 2) * ξ = ξ ^ (a - 1) := by
          calc ξ ^ (a - 2) * ξ = ξ ^ (a - 2) * ξ ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = ξ ^ (a - 1) := by rw [← Real.rpow_add hξ_pos]; congr 1; ring
        refine ((hpow.mul hexp).congr_deriv ?_).hasDerivWithinAt; rw [← hpow_mul]; ring)
      (fun ξ hξ ↦ mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Real.rpow_pos_of_pos (hS_pos (interior_subset hξ)) _).le (Real.exp_pos _).le)
        (sub_nonpos.mpr (hle ξ (interior_subset hξ))))
  intro x hx y hy hxy
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg (hS_pos hx).le,
    TauCeti.Probability.gammaPDFReal_of_nonneg (hS_pos hy).le, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf_anti hx hy hxy)
    (div_nonneg (Real.rpow_pos_of_pos hε a).le (Real.Gamma_pos_of_pos ha).le)

/-- General Carr--Chmaj Tauberian bridge for the critical continuous exponential superposition
kernel (`\eqref{eq:alpha}`). -/
theorem tendsto_critical_density_contSuperposition_tauberian {nFun : ℝ → ℝ}
    {ν₀ ω ε ξ₀ : ℝ} {P : ℝ → ℝ} {ℋ : ℂ → ℂ}
    (hα : 0 < contSuperpositionAlpha nFun) (hν₀ : 0 < ν₀) (hω : 0 ≤ ω) (hε : 0 < ε)
    (hP_nonneg : ∀ ξ ∈ Ioi (0 : ℝ), 0 ≤ P ξ) (hP_anti : AntitoneOn P (Ici ξ₀))
    (hP_int : ∀ σ ∈ Ioo (-ε) 0, IntegrableOn (fun ξ : ℝ ↦ Real.exp (-σ * ξ) * P ξ) (Ioi 0))
    (hℋ_anal : AnalyticOnNhd ℂ ℋ {z : ℂ | -ε ≤ z.re ∧ z.re < 0})
    (hℋ_eq : ∀ z : ℂ, -ε < z.re → z.re < 0 →
      (∫ ξ : ℝ in Ioi 0, (P ξ : ℂ) * Complex.exp (-z * ξ)) =
        ℋ z /
          ((ε : ℂ) + z) ^ (((2 * ν₀ * contSuperpositionAlpha nFun / (ω + 1) : ℝ)) : ℂ)) :
    Tendsto (fun lam : ℝ ↦
        P lam /
          (lam ^ (-1 + 2 * ν₀ * contSuperpositionAlpha nFun / (ω + 1)) * Real.exp (-ε * lam)))
      atTop (𝓝 ((ℋ (-ε)).re / Real.Gamma (2 * ν₀ * contSuperpositionAlpha nFun / (ω + 1)))) := by
  set a : ℝ := 2 * ν₀ * contSuperpositionAlpha nFun / (ω + 1)
  have ha_pos : 0 < a := by positivity
  have htaub := LaplaceTransform.carr_chmaj_tauberian_eventually_antitone (φ := P) (l := -1 + a)
    (ϑ₀ := ε) (δ := ε) (ξ₀ := ξ₀) (by linarith) hε hε hP_nonneg hP_anti
    (by simpa only [neg_add_cancel] using hP_int) (by simpa only [neg_add_cancel] using hℋ_anal)
    fun z hz1 hz2 ↦ by rw [hℋ_eq z hz1 (by linarith)]; congr 2; push_cast; ring
  simpa [show -1 + a + 1 = a by ring] using htaub

/-- Carr--Chmaj Tauberian theorem verified directly on the critical continuous-superposition
Gamma law `gammaMeasure (2 * ν₀ * α / (ω + 1)) ε`. -/
theorem tendsto_critical_density_gammaMeasure_contSuperposition_tauberian {nFun : ℝ → ℝ}
    {ν₀ ω ε : ℝ} (hα : 0 < contSuperpositionAlpha nFun)
    (hν₀ : 0 < ν₀) (hω : 0 ≤ ω) (hε : 0 < ε) :
    let a := 2 * ν₀ * contSuperpositionAlpha nFun / (ω + 1)
    Tendsto (fun lam : ℝ ↦ gammaPDFReal a ε lam / (lam ^ (-1 + a) * Real.exp (-ε * lam)))
      atTop (𝓝 (ε ^ a / Real.Gamma a)) := by
  intro a
  have ha_pos : 0 < a := by positivity
  let ξ₀ : ℝ := max 1 ((a - 1) / ε)
  have htaub := tendsto_critical_density_contSuperposition_tauberian
    (P := gammaPDFReal a ε) (ℋ := fun _ : ℂ ↦ (ε : ℂ) ^ (a : ℂ)) hα hν₀ hω hε
    (fun ξ _ ↦ ProbabilityTheory.gammaPDFReal_nonneg ha_pos hε ξ)
    (antitoneOn_gammaPDFReal_of_le_cont ha_pos hε (convex_Ici ξ₀)
      (fun ξ hξ ↦ lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hξ))
      (fun ξ hξ ↦ (div_le_iff₀ hε).mp ((le_max_right 1 _).trans hξ) |>.trans_eq (mul_comm ξ ε)))
    (integrableOn_exp_gammaPDFReal_cont ha_pos hε) (fun _ _ ↦ analyticAt_const)
    fun z hz1 _ ↦ gammaPDFReal_critical_laplace_eq ha_pos hε hz1
  have hre : (((ε : ℂ) ^ (a : ℂ)).re) = ε ^ a := by
    rw [← Complex.ofReal_cpow hε.le, Complex.ofReal_re]
  simpa only [hre] using htaub

/-- Ikehara--Delange cumulative Tauberian bridge (without monotonicity assumptions) for critical
continuous-superposition intensity densities with algebraic Laplace singularity at `-ε`. -/
theorem tendsto_critical_cumulative_contSuperposition_ikehara_delange {nFun : ℝ → ℝ}
    {ν₀ ω ε : ℝ} {P : ℝ → ℝ} {ℋ : ℂ → ℂ}
    (hα : 0 < contSuperpositionAlpha nFun) (hν₀ : 0 < ν₀) (hω : 0 ≤ ω) (hε : 0 < ε)
    (hP_nonneg : ∀ ξ ∈ Ioi (0 : ℝ), 0 ≤ P ξ)
    (hP_int : ∀ σ ∈ Ioo (-ε) 0, IntegrableOn (fun ξ : ℝ ↦ Real.exp (-σ * ξ) * P ξ) (Ioi 0))
    (hℋ_anal : AnalyticOnNhd ℂ ℋ {z : ℂ | -ε ≤ z.re ∧ z.re < 0})
    (hℋ_eq : ∀ z : ℂ, -ε < z.re → z.re < 0 →
      (∫ ξ : ℝ in Ioi 0, (P ξ : ℂ) * Complex.exp (-z * ξ)) =
        ℋ z /
          ((ε : ℂ) + z) ^ (((2 * ν₀ * contSuperpositionAlpha nFun / (ω + 1) : ℝ)) : ℂ)) :
    Tendsto (fun Λ : ℝ ↦
        (∫ t in Ioc 0 Λ, Real.exp ((1 + ε) * t) * P t) /
          (Λ ^ (-1 + 2 * ν₀ * contSuperpositionAlpha nFun / (ω + 1)) * Real.exp Λ))
      atTop (𝓝 ((ℋ (-ε)).re / Real.Gamma (2 * ν₀ * contSuperpositionAlpha nFun / (ω + 1)))) := by
  set a : ℝ := 2 * ν₀ * contSuperpositionAlpha nFun / (ω + 1)
  have ha_pos : 0 < a := by positivity
  have hlim := LaplaceTransform.tendsto_weighted_integral_of_laplace_algebraic_singularity
    (φ := P) (l := -1 + a) (ϑ₀ := ε) (δ := ε) (by linarith) hε hP_nonneg
    (by simpa only [neg_add_cancel] using hP_int) (by simpa only [neg_add_cancel] using hℋ_anal)
    fun z hz1 hz2 ↦ by rw [hℋ_eq z hz1 (by linarith)]; congr 2; push_cast; ring
  simpa [show -1 + a + 1 = a by ring] using hlim

/-- Ikehara--Delange cumulative Tauberian theorem verified directly on the critical
continuous-superposition Gamma law `gammaMeasure (2 * ν₀ * α / (ω + 1)) ε`. -/
theorem tendsto_critical_cumulative_gammaMeasure_contSuperposition_ikehara_delange
    {nFun : ℝ → ℝ} {ν₀ ω ε : ℝ}
    (hα : 0 < contSuperpositionAlpha nFun) (hν₀ : 0 < ν₀) (hω : 0 ≤ ω) (hε : 0 < ε) :
    let a := 2 * ν₀ * contSuperpositionAlpha nFun / (ω + 1)
    Tendsto (fun Λ : ℝ ↦
        (∫ t in Ioc 0 Λ, Real.exp ((1 + ε) * t) * gammaPDFReal a ε t) /
          (Λ ^ (-1 + a) * Real.exp Λ))
      atTop (𝓝 (ε ^ a / Real.Gamma a)) := by
  intro a
  have ha_pos : 0 < a := by positivity
  have hlim := tendsto_critical_cumulative_contSuperposition_ikehara_delange
    (P := gammaPDFReal a ε) (ℋ := fun _ : ℂ ↦ (ε : ℂ) ^ (a : ℂ)) hα hν₀ hω hε
    (fun ξ _ ↦ ProbabilityTheory.gammaPDFReal_nonneg ha_pos hε ξ)
    (integrableOn_exp_gammaPDFReal_cont ha_pos hε) (fun _ _ ↦ analyticAt_const)
    fun z hz1 _ ↦ gammaPDFReal_critical_laplace_eq ha_pos hε hz1
  have hre : (((ε : ℂ) ^ (a : ℂ)).re) = ε ^ a := by
    rw [← Complex.ofReal_cpow hε.le, Complex.ofReal_re]
  simpa only [hre] using hlim

/-- Power-law memory kernel $h(t) = \gamma (1 + t)^{-(\gamma + 1)}$ (`\eqref{eq:power}`). -/
noncomputable def powerLawMemoryKernel (γ t : ℝ) : ℝ := γ * (1 + t) ^ (-(γ + 1))

lemma powerLawMemoryKernel_def (γ t : ℝ) :
    powerLawMemoryKernel γ t = γ * (1 + t) ^ (-(γ + 1)) := rfl

/-- Strict positivity of `powerLawMemoryKernel` for `γ > 0` and `t ≥ 0`. -/
theorem powerLawMemoryKernel_pos {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) :
    0 < powerLawMemoryKernel γ t := by
  rw [powerLawMemoryKernel_def]; exact mul_pos hγ (Real.rpow_pos_of_pos (by linarith) _)

/-- Gamma-mixture representation of the power-law memory kernel:
$\gamma (1 + t)^{-(\gamma + 1)} = \int_0^\infty r \mathrm{e}^{-r t} f_\gamma(r)\,\mathrm{d}r$. -/
theorem powerLawMemoryKernel_eq_integral_gammaPDFReal {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) :
    powerLawMemoryKernel γ t =
      ∫ r in Ioi (0 : ℝ), r * Real.exp (-r * t) * gammaPDFReal γ 1 r := by
  have h1t : 0 < 1 + t := by linarith
  have hcongr : (∫ r in Ioi (0 : ℝ), r * Real.exp (-r * t) * gammaPDFReal γ 1 r) =
      (Real.Gamma γ)⁻¹ * ∫ r in Ioi (0 : ℝ), r ^ ((γ + 1) - 1) * Real.exp (-((1 + t) * r)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hr.le, Real.one_rpow, one_div, one_mul,
      show r * Real.exp (-r * t) * ((Real.Gamma γ)⁻¹ * r ^ (γ - 1) * Real.exp (-r)) =
        (Real.Gamma γ)⁻¹ * ((r * r ^ (γ - 1)) * (Real.exp (-r * t) * Real.exp (-r))) by ring,
      show r * r ^ (γ - 1) = r ^ ((γ + 1) - 1) by
        nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add hr]; congr 1; ring,
      ← Real.exp_add, show -r * t + -r = -((1 + t) * r) by ring]
  rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) h1t, Real.Gamma_add_one hγ.ne',
    one_div, Real.inv_rpow h1t.le, ← Real.rpow_neg h1t.le, powerLawMemoryKernel_def]
  field_simp [(Real.Gamma_pos_of_pos hγ).ne']

/-- Gamma-measure expectation form of `powerLawMemoryKernel` (`\eqref{eq:power}`). -/
theorem powerLawMemoryKernel_eq_integral_gammaMeasure {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) :
    powerLawMemoryKernel γ t = ∫ r : ℝ, r * Real.exp (-r * t) ∂(gammaMeasure γ 1) := by
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hγ one_pos,
    powerLawMemoryKernel_eq_integral_gammaPDFReal hγ ht]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hr.le, smul_eq_mul]; ring

/-- Inverse-gamma-measure expectation form of `powerLawMemoryKernel` (`\eqref{eq:power}`). -/
theorem powerLawMemoryKernel_eq_integral_inverseGammaMeasure {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) :
    powerLawMemoryKernel γ t =
      ∫ τ : ℝ, (1 / τ) * Real.exp (-t / τ) ∂(inverseGammaMeasure γ 1) := by
  rw [TauCeti.Probability.inverseGammaMeasure_of_pos hγ one_pos,
    integral_map measurable_inv.aemeasurable (by fun_prop),
    powerLawMemoryKernel_eq_integral_gammaMeasure hγ ht]
  refine integral_congr_ae ?_; filter_upwards with r; simp [div_eq_mul_inv, inv_inv, mul_comm]

private lemma integral_inverseGammaMeasure_eq_integral_Ioi (γ : ℝ) (g : ℝ → ℝ) :
    (∫ τ : ℝ, g τ ∂(inverseGammaMeasure γ 1)) =
      ∫ τ in Ioi (0 : ℝ), inverseGammaPDFReal γ 1 τ * g τ := by
  rw [TauCeti.Probability.inverseGammaMeasure_eq_withDensity]
  have hwd : (∫ τ : ℝ, g τ ∂volume.withDensity (inverseGammaPDF γ 1)) =
      ∫ τ : ℝ, inverseGammaPDFReal γ 1 τ * g τ := by
    rw [show inverseGammaPDF γ 1 = fun τ ↦ ENNReal.ofReal (inverseGammaPDFReal γ 1 τ) from
      funext (inverseGammaPDF_eq_ofReal γ 1)]
    exact TauCeti.Probability.integral_withDensity_ofReal
      (TauCeti.Probability.measurable_inverseGammaPDFReal γ 1).aemeasurable
      (ae_of_all _ (TauCeti.Probability.inverseGammaPDFReal_nonneg γ 1)) g
  rw [hwd, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici (0 : ℝ)) (fun τ hτ ↦ by
    rw [TauCeti.Probability.inverseGammaPDFReal_of_nonpos (le_of_not_ge hτ), zero_mul]),
    integral_Ici_eq_integral_Ioi]

private lemma integral_Ioi_inverseGammaPDFReal_eq_one {γ : ℝ} (hγ : 0 < γ) :
    ∫ τ in Ioi (0 : ℝ), inverseGammaPDFReal γ 1 τ = 1 := by
  have _ := TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure hγ one_pos
  have h1 : (∫ τ : ℝ, (1 : ℝ) ∂inverseGammaMeasure γ 1) = 1 := by simp
  rw [integral_inverseGammaMeasure_eq_integral_Ioi] at h1; simpa using h1

/-- Inverse-gamma Lebesgue density form of `powerLawMemoryKernel` (`\eqref{eq:power}`). -/
theorem powerLawMemoryKernel_eq_integral_inverseGammaPDFReal {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) :
    powerLawMemoryKernel γ t =
      ∫ τ in Ioi (0 : ℝ), (1 / τ) * Real.exp (-t / τ) * inverseGammaPDFReal γ 1 τ := by
  rw [powerLawMemoryKernel_eq_integral_inverseGammaMeasure hγ ht,
    integral_inverseGammaMeasure_eq_integral_Ioi]
  exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by ring

/-- `contSuperpositionKernel` with weight `inverseGammaPDFReal γ 1` equals `powerLawMemoryKernel`.
-/
theorem contSuperpositionKernel_inverseGammaPDFReal_eq {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) :
    contSuperpositionKernel (inverseGammaPDFReal γ 1) t = powerLawMemoryKernel γ t := by
  rw [contSuperpositionKernel_def, integral_Ioi_inverseGammaPDFReal_eq_one hγ, div_one,
    powerLawMemoryKernel_eq_integral_inverseGammaPDFReal hγ ht]
  exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by ring

/-- Normalization $\int_0^\infty \gamma (1 + t)^{-(\gamma + 1)}\,\mathrm{d}t = 1$ for `γ > 0`. -/
theorem integral_Ioi_powerLawMemoryKernel_eq_one {γ : ℝ} (hγ : 0 < γ) :
    ∫ t in Ioi (0 : ℝ), powerLawMemoryKernel γ t = 1 := by
  have _ := TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure hγ one_pos
  have hpdf_int : IntegrableOn (inverseGammaPDFReal γ 1) (Ioi 0) := by
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (inverseGammaMeasure γ 1) := integrable_const 1
    rw [TauCeti.Probability.inverseGammaMeasure_eq_withDensity,
      show inverseGammaPDF γ 1 = fun τ ↦ ENNReal.ofReal (inverseGammaPDFReal γ 1 τ) from
        funext (inverseGammaPDF_eq_ofReal γ 1),
      TauCeti.Probability.integrable_withDensity_ofReal_iff
        (TauCeti.Probability.measurable_inverseGammaPDFReal γ 1).aemeasurable
        (ae_of_all _ (TauCeti.Probability.inverseGammaPDFReal_nonneg γ 1))] at h1
    simpa using h1.integrableOn (s := Ioi 0)
  rw [← integral_Ioi_contSuperpositionKernel_eq_one
    (fun τ _ ↦ TauCeti.Probability.inverseGammaPDFReal_nonneg γ 1 τ) hpdf_int
    (by rw [integral_Ioi_inverseGammaPDFReal_eq_one hγ]; exact one_pos)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦
    (contSuperpositionKernel_inverseGammaPDFReal_eq hγ ht.le).symm

/-- Effective critical scale $\alpha(\gamma) = \int \tau\,\mathrm{d}\mathrm{InvGamma}(\gamma, 1)$
for the power-law memory kernel (`\eqref{eq:power2}`). -/
noncomputable def powerLawAlpha (γ : ℝ) : ℝ := ∫ τ : ℝ, τ ∂(inverseGammaMeasure γ 1)

lemma powerLawAlpha_def (γ : ℝ) : powerLawAlpha γ = ∫ τ : ℝ, τ ∂(inverseGammaMeasure γ 1) := rfl

/-- Exact evaluation `\eqref{eq:power2}`: $\alpha(\gamma) = \frac{1}{\gamma - 1}$ for $\gamma > 1$.
-/
theorem powerLawAlpha_eq {γ : ℝ} (hγ : 1 < γ) : powerLawAlpha γ = 1 / (γ - 1) :=
  TauCeti.Probability.integral_id_inverseGammaMeasure one_pos hγ

/-- Equivalence between `powerLawAlpha γ` and `contSuperpositionAlpha (inverseGammaPDFReal γ 1)`.
-/
theorem powerLawAlpha_eq_contSuperpositionAlpha (γ : ℝ) :
    powerLawAlpha γ = contSuperpositionAlpha (inverseGammaPDFReal γ 1) := by
  rw [powerLawAlpha_def, integral_inverseGammaMeasure_eq_integral_Ioi, contSuperpositionAlpha_def]

/-- Sharp failure of integrability (`α` diverges) for `0 < γ ≤ 1`. -/
theorem not_integrable_id_inverseGammaMeasure_powerLaw {γ : ℝ} (hγ : 0 < γ) (hγ_le : γ ≤ 1) :
    ¬ Integrable id (inverseGammaMeasure γ 1) :=
  TauCeti.Probability.not_integrable_id_inverseGammaMeasure hγ one_pos hγ_le

/-- Power-law exponent formula (`γ > 1`):
$1 - \frac{2\nu_0 \alpha(\gamma)}{\omega + 1} = 1 - \frac{2\nu_0}{(\omega + 1)(\gamma - 1)}$. -/
theorem powerLaw_exponent_eq {γ : ℝ} (hγ : 1 < γ) (ν₀ ω : ℝ) :
    1 - 2 * ν₀ * powerLawAlpha γ / (ω + 1) = 1 - 2 * ν₀ / ((ω + 1) * (γ - 1)) := by
  rw [powerLawAlpha_eq hγ, one_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

/-- Small-cutoff CGF scaling for the Gamma model associated with `powerLawAlpha γ` (`γ > 1`). -/
theorem tendsto_cgf_gammaMeasure_sub_log_powerLaw {γ ν₀ ω s : ℝ}
    (hγ : 1 < γ) (hν₀ : 0 < ν₀) (hω : 0 ≤ ω) (hs : 0 < s) :
    Tendsto (fun ε : ℝ ↦
        cgf id (gammaMeasure (2 * ν₀ * powerLawAlpha γ / (ω + 1)) ε) (-s) -
          (2 * ν₀ * powerLawAlpha γ / (ω + 1)) * Real.log ε)
      (𝓝[>] 0) (𝓝 (-(2 * ν₀ / ((ω + 1) * (γ - 1))) * Real.log s)) := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hω1 : ω + 1 ≠ 0 := by linarith
  have hα_pos : 0 < powerLawAlpha γ := by rw [powerLawAlpha_eq hγ]; positivity
  set a : ℝ := 2 * ν₀ * powerLawAlpha γ / (ω + 1)
  have ha_eq : a = 2 * ν₀ / ((ω + 1) * (γ - 1)) := by
    dsimp [a]; rw [powerLawAlpha_eq hγ]; field_simp [hω1, hγ1]
  have hcont : ContinuousAt (fun ε : ℝ ↦ -a * Real.log (ε + s)) 0 :=
    continuousAt_const.mul ((continuousAt_id.add continuousAt_const).log
      (by simp [hs.ne'] : (0 : ℝ) + s ≠ 0))
  have hlim : Tendsto (fun ε : ℝ ↦ -a * Real.log (ε + s)) (𝓝[>] 0) (𝓝 (-a * Real.log s)) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [ha_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [TauCeti.Probability.cgf_id_gammaMeasure (by positivity) hε (t := -s) (by linarith),
    neg_div, sub_neg_eq_add, show 1 + s / ε = (ε + s) / ε by field_simp,
    Real.log_div (by linarith) hε.ne']
  dsimp only [a]; rw [powerLawAlpha_eq hγ]; field_simp [hω1, hγ1]; ring

/-- Carr--Chmaj Tauberian bridge for the critical power-law Gamma model (`γ > 1`). -/
theorem tendsto_critical_density_gammaMeasure_powerLaw_tauberian {γ ν₀ ω ε : ℝ}
    (hγ : 1 < γ) (hν₀ : 0 < ν₀) (hω : 0 ≤ ω) (hε : 0 < ε) :
    let a := 2 * ν₀ / ((ω + 1) * (γ - 1))
    Tendsto (fun lam : ℝ ↦ gammaPDFReal a ε lam / (lam ^ (-1 + a) * Real.exp (-ε * lam)))
      atTop (𝓝 (ε ^ a / Real.Gamma a)) := by
  intro a
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hω1 : ω + 1 ≠ 0 := by linarith
  have hα_pos : 0 < powerLawAlpha γ := by
    rw [powerLawAlpha_eq hγ]; exact div_pos one_pos (by linarith)
  rw [show a = 2 * ν₀ * expKernelAlpha ![1] ![powerLawAlpha γ] / (ω + 1) by
    simp only [expKernelAlpha_def, Fin.sum_univ_one, Matrix.cons_val_zero, one_mul,
      powerLawAlpha_eq hγ]
    dsimp [a]; field_simp [hγ1, hω1]]
  exact tendsto_critical_density_gammaMeasure_K_tauberian (nVec := ![1])
    (τVec := ![powerLawAlpha γ]) (Fin.forall_fin_one.mpr hα_pos)
    (Fin.forall_fin_one.mpr zero_le_one) (by simp) hν₀ hω hε

/-- Ikehara--Delange cumulative Tauberian bridge verified directly on the critical power-law
Gamma law `gammaMeasure (2 * ν₀ / ((ω + 1) * (γ - 1))) ε` (`γ > 1`). -/
theorem tendsto_critical_cumulative_gammaMeasure_powerLaw_ikehara_delange {γ ν₀ ω ε : ℝ}
    (hγ : 1 < γ) (hν₀ : 0 < ν₀) (hω : 0 ≤ ω) (hε : 0 < ε) :
    let a := 2 * ν₀ / ((ω + 1) * (γ - 1))
    Tendsto (fun Λ : ℝ ↦
        (∫ t in Ioc 0 Λ, Real.exp ((1 + ε) * t) * gammaPDFReal a ε t) /
          (Λ ^ (-1 + a) * Real.exp Λ))
      atTop (𝓝 (ε ^ a / Real.Gamma a)) := by
  intro a
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hω1 : ω + 1 ≠ 0 := by linarith
  have hα_pos : 0 < contSuperpositionAlpha (inverseGammaPDFReal γ 1) := by
    rw [← powerLawAlpha_eq_contSuperpositionAlpha, powerLawAlpha_eq hγ]
    exact div_pos one_pos (by linarith)
  have hlim := tendsto_critical_cumulative_gammaMeasure_contSuperposition_ikehara_delange
    hα_pos hν₀ hω hε
  rwa [show 2 * ν₀ * contSuperpositionAlpha (inverseGammaPDFReal γ 1) / (ω + 1) = a by
    rw [← powerLawAlpha_eq_contSuperpositionAlpha, powerLawAlpha_eq hγ]
    dsimp [a]; field_simp [hγ1, hω1]] at hlim

/-- Concrete Section 4.d witness for the power-law memory kernel at `γ = 11`. -/
theorem section4d_powerLaw_gamma11_witness (ν₀ ω ε t : ℝ)
    (hν₀ : 0 < ν₀) (hω : 0 ≤ ω) (hε : 0 < ε) (ht : 0 ≤ t) :
    powerLawAlpha 11 = 1 / 10 ∧
    1 - 2 * ν₀ * powerLawAlpha 11 / (ω + 1) = 1 - 2 * ν₀ / (10 * (ω + 1)) ∧
    1 - 2 * (1 / 100 : ℝ) * powerLawAlpha 11 / (1 + 1) = 999 / 1000 ∧
    1 - 2 * (1 / 5 : ℝ) * powerLawAlpha 11 / (1 + 1) = 49 / 50 ∧
    1 - 2 * (1 : ℝ) * powerLawAlpha 11 / (1 + 1) = 9 / 10 ∧
    |1 - 2 * (1 / 100 : ℝ) * powerLawAlpha 11 / (1 / 100 + 1) - 99802 / 100000| < 1 / 100000 ∧
    |1 - 2 * (1 : ℝ) * powerLawAlpha 11 / (10 + 1) - 982 / 1000| < 2 / 10000 ∧
    powerLawMemoryKernel 11 t =
      ∫ τ : ℝ, (1 / τ) * Real.exp (-t / τ) ∂(inverseGammaMeasure 11 1) ∧
    (∫ x in Ioi (0 : ℝ), powerLawMemoryKernel 11 x) = 1 ∧
    Tendsto (fun lam : ℝ ↦ gammaPDFReal (2 * ν₀ / (10 * (ω + 1))) ε lam /
        (lam ^ (-1 + 2 * ν₀ / (10 * (ω + 1))) * Real.exp (-ε * lam)))
      atTop (𝓝 (ε ^ (2 * ν₀ / (10 * (ω + 1))) / Real.Gamma (2 * ν₀ / (10 * (ω + 1))))) := by
  have h11 : (1 : ℝ) < 11 := by norm_num
  have hω1 : ω + 1 ≠ 0 := by linarith
  have hα : powerLawAlpha 11 = 1 / 10 := by rw [powerLawAlpha_eq h11]; norm_num
  have htaub := tendsto_critical_density_gammaMeasure_powerLaw_tauberian h11 hν₀ hω hε
  rw [show 2 * ν₀ / ((ω + 1) * (11 - 1)) = 2 * ν₀ / (10 * (ω + 1)) by ring] at htaub
  refine ⟨hα, by rw [hα]; field_simp [hω1],
    by rw [hα]; norm_num, by rw [hα]; norm_num, by rw [hα]; norm_num,
    by rw [hα]; norm_num, by rw [hα]; norm_num,
    powerLawMemoryKernel_eq_integral_inverseGammaMeasure (by norm_num) ht,
    integral_Ioi_powerLawMemoryKernel_eq_one (by norm_num), htaub⟩


/-- Excess-intensity power-law exponent $1 - \frac{2\nu_0}{(\omega + 1)(\gamma - 1)}$ for the
power-law memory kernel. -/
noncomputable def powerLawExcessExponent (ν₀ γ ω : ℝ) : ℝ :=
  1 - 2 * ν₀ / ((ω + 1) * (γ - 1))

/-- Definitional unfolding lemma for `HawkesNBD.powerLawExcessExponent`. -/
lemma powerLawExcessExponent_def (ν₀ γ ω : ℝ) :
    powerLawExcessExponent ν₀ γ ω = 1 - 2 * ν₀ / ((ω + 1) * (γ - 1)) := rfl

/-- Small-$\omega$ limit of `powerLawExcessExponent`: as $\omega \to 0^+$, the excess-intensity
exponent converges to $1 - \frac{2\nu_0}{\gamma - 1}$. -/
theorem tendsto_powerLawExcessExponent_zero (ν₀ γ : ℝ) :
    Tendsto (powerLawExcessExponent ν₀ γ) (𝓝[>] 0) (𝓝 (1 - 2 * ν₀ / (γ - 1))) := by
  by_cases hγ : γ - 1 = 0
  · have hfn : powerLawExcessExponent ν₀ γ = fun _ ↦ 1 := by
      ext ω; rw [powerLawExcessExponent_def, hγ, mul_zero, div_zero, sub_zero]
    rw [hfn, hγ, div_zero, sub_zero]
    exact tendsto_const_nhds
  · have hfn : powerLawExcessExponent ν₀ γ = fun ω : ℝ ↦ 1 - 2 * ν₀ / ((ω + 1) * (γ - 1)) := rfl
    have hcont : ContinuousAt (fun ω : ℝ ↦ 1 - 2 * ν₀ / ((ω + 1) * (γ - 1))) 0 :=
      continuousAt_const.sub (continuousAt_const.div
        ((continuousAt_id.add continuousAt_const).mul continuousAt_const)
        (by simpa using hγ))
    rw [hfn]
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

end ContinuousAndPowerLaw

end HawkesNBD
end Papers.arxiv_2301_06726
