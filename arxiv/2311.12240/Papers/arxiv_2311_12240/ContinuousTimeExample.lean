module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Dahlenburg, G. Pagnini, "Sturm-Liouville
   systems for the survival probability in first-passage time problems", arXiv:2311.12240 (v1),
   https://arxiv.org/abs/2311.12240v1, DOI: https://doi.org/10.1098/rspa.2023.0485. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12240.DiscreteTimeExample
public import TauCeti.Analysis.Fourier.ExpNegAbs

/-!
# Continuous-Time Random Walk (CTRW) Example and Sturm--Liouville System

Formalization of Section 4 of Dahlenburg & Pagnini (`arXiv:2311.12240v1`):
- Waiting-time survival probability `\Psi(t) = 1 - \int_0^t \psi(\tau)\,d\tau`, the Laplace
  identity `s\widetilde{\Psi}(s) = 1 - \widetilde{\psi}(s)`, and the discrete-time deterministic
  waiting-time specialization.
- The CTRW Wiener--Hopf integral equation (`\eqref{WHctrw}`–`\eqref{WHctrw2}`), Fourier transform
  `\widehat{k}(\omega) = 1/(1 + \omega^2)` of the exponential jump kernel, algebraic Fourier
  relation (`\eqref{lambdaeq0}`), and three-pole residue inversion (`\eqref{lambdaeq1}`).
- The CTRW renewal expansion (`\eqref{lambdactrw}`), Markovian waiting-time specialization
  (`\eqref{ass:M}`), continuous-time Sparre Andersen formula `\widetilde{\Lambda}_+(0, s) =
  1/\sqrt{s(1+s)}` (`\eqref{SActrw}`), and small-`s` asymptotic `\widetilde{\Lambda}_+(0, s)
  \sim 1/\sqrt{s}` for general finite-mean waiting-time densities.
- Determination of `\widetilde{\Lambda}_-(0, s)` (`\eqref{lambdaO}`), closed-form Markovian
  CTRW survival Laplace transform `\widetilde{\Lambda}_+(\xi, s)` (`\eqref{lambdafinal}`),
  boundary values (`\eqref{BC:CTRW}`), agreement with the Kou--Wang formula, and direct
  verification of `\eqref{WHctrw}`.
- The CTRW Sturm--Liouville differential equation (`\eqref{SLS_CTRW2}`–`\eqref{SLS_CTRW3}`) and
  its double Laplace transform solution (`\eqref{SLS_CTRW4}`).

## Main declarations

- `Papers.arxiv_2311_12240.waitingSurvival`: waiting-time survival probability `\Psi(t)`.
- `Papers.arxiv_2311_12240.laplace_waitingSurvival_eq`:
  `s\widetilde{\Psi}(s) = 1 - \widetilde{\psi}(s)`.
- `Papers.arxiv_2311_12240.fourier_expKernel`:
  `\int_{\mathbb{R}} e^{i\omega x} k(x)\,dx = 1/(1 + \omega^2)`.
- `Papers.arxiv_2311_12240.ctrw_wienerHopf_fourier_algebra` and
  `Papers.arxiv_2311_12240.ctrw_residue_inversion_eq`: Fourier-space Wiener--Hopf equation
  (`\eqref{lambdaeq0}`) and three-pole residue expansion (`\eqref{lambdaeq1}`).
- `Papers.arxiv_2311_12240.ctrw_markov_origin_laplace` and
  `Papers.arxiv_2311_12240.tendsto_sqrt_mul_ctrw_origin_general`: continuous-time Sparre
  Andersen formula (`\eqref{SActrw}`) and small-`s` asymptotic.
- `Papers.arxiv_2311_12240.ctrw_markov_neg_origin_eq`,
  `Papers.arxiv_2311_12240.ctrwMarkovLaplaceSol`,
  `Papers.arxiv_2311_12240.ctrwMarkovLaplaceSol_solves_wienerHopf`, and
  `Papers.arxiv_2311_12240.kouWang_laplace_eq`: closed-form Markovian CTRW survival transform
  (`\eqref{lambdaO}`–`\eqref{BC:CTRW}`) and Kou--Wang identity.
- `Papers.arxiv_2311_12240.ctrw_sturmLiouville_general`,
  `Papers.arxiv_2311_12240.ctrwMarkovLaplaceSol_ode`, and
  `Papers.arxiv_2311_12240.doubleLaplace_ctrwMarkovLaplaceSol_eq`: CTRW Sturm--Liouville
  equations (`\eqref{SLS_CTRW2}`–`\eqref{SLS_CTRW4}`).

## Source correspondence

`manuscript.tex`:
- `\eqref{WHctrw}`, `\eqref{WHctrw2}`: `waitingSurvival`, `laplace_waitingSurvival_eq`,
  `IsCtrwWienerHopf`.
- `\eqref{lambdaeq0}`, `\eqref{lambdaeq1}`: `fourier_expKernel`, `ctrwWienerHopfFourier`,
  `ctrw_wienerHopf_fourier_algebra`, `ctrwResInversion`, `ctrw_residue_inversion_eq`.
- `\eqref{lambdactrw}`, `\eqref{ass:M}`, `\eqref{SActrw}`: `ctrwRenewalLaplace`,
  `markovWaitingDensity`, `markovWaitingLaplace`, `ctrw_markov_origin_laplace`,
  `tendsto_sqrt_mul_ctrw_markov_origin`, `tendsto_sqrt_mul_ctrw_origin_general`.
- `\eqref{lambdaO}`, `\eqref{lambdafinal}`, `\eqref{BC:CTRW}`: `ctrw_markov_neg_origin_eq`,
  `ctrwMarkovLaplaceSol`, `ctrwMarkovLaplaceSol_zero`, `deriv_ctrwMarkovLaplaceSol_zero`,
  `kouWang_laplace_eq`, `ctrwMarkovLaplaceSol_solves_wienerHopf`.
- `\eqref{SLS_CTRW2}`, `\eqref{SLS_CTRW3}`, `\eqref{SLS_CTRW4}`: `ctrw_sturmLiouville_general`,
  `ctrwMarkovLaplaceSol_ode`, `doubleLaplace_ctrwMarkovLaplaceSol_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter LaplaceTransform MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2311_12240

section WaitingTime

/-- Waiting-time survival probability `\Psi(t) = 1 - \int_0^t \psi(\tau)\,d\tau` for a CTRW
waiting-time density `\psi`. -/
noncomputable def waitingSurvival (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - ∫ τ in (0 : ℝ)..t, ψ τ

/-- Definitional expansion of `waitingSurvival`. -/
theorem waitingSurvival_def (ψ : ℝ → ℝ) (t : ℝ) :
    waitingSurvival ψ t = 1 - ∫ τ in (0 : ℝ)..t, ψ τ :=
  rfl

@[simp, grind =]
theorem waitingSurvival_zero (ψ : ℝ → ℝ) : waitingSurvival ψ 0 = 1 := by
  simp [waitingSurvival]

/-- Fundamental Laplace identity `s \widetilde{\Psi}(s) = 1 - \widetilde{\psi}(s)` (line 695)
relating the Laplace transforms of a continuous waiting-time density `\psi` and its survival
function `\Psi(t) = 1 - \int_0^t \psi(\tau)\,d\tau`. -/
theorem laplace_waitingSurvival_eq {ψ : ℝ → ℝ} {s : ℂ}
    (hψ_cont : ContinuousOn ψ (Ici 0))
    (hΨ_cont : ContinuousOn (waitingSurvival ψ) (Ici 0))
    (hΨ_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (waitingSurvival ψ t : ℂ))
      (Ioi 0) volume)
    (hψ_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (ψ t : ℂ)) (Ioi 0) volume) :
    s * complexLaplace (fun t : ℝ ↦ (waitingSurvival ψ t : ℂ)) s =
      1 - complexLaplace (fun t : ℝ ↦ (ψ t : ℂ)) s := by
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (waitingSurvival ψ) (-ψ t) t := fun t ht ↦ by
    have hcont_at : ContinuousAt ψ t :=
      (hψ_cont t ht.le).continuousAt
        (Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht) Ioi_subset_Ici_self)
    have hftc : HasDerivAt (fun x : ℝ ↦ ∫ τ in (0 : ℝ)..x, ψ τ) (ψ t) t :=
      intervalIntegral.integral_hasDerivAt_right
        ((hψ_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le)
        ((hψ_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
        hcont_at
    exact hftc.const_sub (1 : ℝ)
  have hlap := complexLaplace_deriv_eq
    (f := fun t : ℝ ↦ (waitingSurvival ψ t : ℂ))
    (f' := fun t : ℝ ↦ (-ψ t : ℂ))
    (Complex.continuous_ofReal.comp_continuousOn hΨ_cont)
    (fun t ht ↦ by simpa [Complex.ofReal_neg] using (hderiv t ht).ofReal_comp)
    hΨ_int
    (by simpa [Complex.ofReal_neg] using hψ_int.neg)
  have hneg : complexLaplace (fun t : ℝ ↦ (-ψ t : ℂ)) s =
      -complexLaplace (fun t : ℝ ↦ (ψ t : ℂ)) s := by
    simp [complexLaplace_def, integral_neg]
  rw [hneg, waitingSurvival_zero] at hlap
  push_cast at hlap
  linear_combination -hlap

/-- CTRW Wiener--Hopf integral equation (`\eqref{WHctrw}`):
`\widetilde{\Lambda}(\xi, s) = \widetilde{\Psi}(s) + \widetilde{\psi}(s)
\int_0^\infty k(z - \xi) \widetilde{\Lambda}(z, s) \, dz`. -/
def IsCtrwWienerHopf (k : ℝ → ℝ) (ψ_lap Ψ_lap : ℝ) (Λ_lap : ℝ → ℝ) : Prop :=
  ∀ ξ ∈ Ioi (0 : ℝ), Λ_lap ξ = Ψ_lap + ψ_lap * ∫ z in Ioi (0 : ℝ), k (z - ξ) * Λ_lap z

end WaitingTime

/-! ### 1. Exponential kernel Fourier transform and residue inversion
(`\eqref{lambdaeq0}`–`\eqref{lambdaeq1}`) -/

section CtrwFourierResidue

/-- Fourier transform of the exponential jump kernel `k(x) = \frac{1}{2} e^{-|x|}` (line 747):
`\widehat{k}(\omega) = \int_{\mathbb{R}} e^{i\omega x} k(x) \, dx = \frac{1}{1 + \omega^2}`. -/
theorem fourier_expKernel (ω : ℝ) :
    (∫ x : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (expKernel x : ℂ)) =
      1 / (1 + (ω : ℂ) ^ 2) := by
  have htau := TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs zero_lt_one ω
  have hcongr : (∫ x : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (expKernel x : ℂ)) =
      (1 / 2 : ℂ) * ∫ x : ℝ, Complex.exp ((ω : ℂ) * (x : ℂ) * Complex.I) *
        (Real.exp (-(1 * |x|)) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [expKernel_def]
    push_cast
    have hexp : Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) =
        Complex.exp ((ω : ℂ) * (x : ℂ) * Complex.I) := by
      congr 1; ring
    rw [hexp]
    ring_nf
  rw [hcongr, htau]
  push_cast
  ring

/-- Negative half-line Fourier transform (line 749): for `\omega \in \mathbb{R}`,
`\int_{-\infty}^0 e^{i\omega x} (\widetilde{\Lambda}_-(0, s) e^x) \, dx =
\frac{\widetilde{\Lambda}_-(0, s)}{1 + i\omega}`. -/
theorem fourier_negHalf_exp (Λ_neg0 : ℂ) (ω : ℝ) :
    (∫ x in Iic (0 : ℝ), Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (Λ_neg0 * Complex.exp x)) =
      Λ_neg0 / (1 + Complex.I * (ω : ℂ)) := by
  let a : ℂ := 1 + Complex.I * (ω : ℂ)
  have ha_re : a.re = 1 := by simp [a]
  have ha_ne : a ≠ 0 := by intro h; simp [h] at ha_re
  have hcongr : (∫ x in Iic (0 : ℝ),
      Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (Λ_neg0 * Complex.exp x)) =
      Λ_neg0 * ∫ x in Iic (0 : ℝ), Complex.exp (a * (x : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun x _ ↦ ?_
    have hm : Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * Complex.exp (x : ℂ) =
        Complex.exp (a * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp [a]; ring
    calc Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (Λ_neg0 * Complex.exp (x : ℂ))
        = Λ_neg0 * (Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * Complex.exp (x : ℂ)) := by ring
      _ = Λ_neg0 * Complex.exp (a * (x : ℂ)) := by rw [hm]
  rw [hcongr]
  have hderiv : ∀ t ∈ Iio (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ Complex.exp (a * (x : ℂ)) / a) (Complex.exp (a * (t : ℂ))) t :=
    fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ a * (x : ℂ)) a t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a
      refine ((Complex.hasDerivAt_exp (a * (t : ℂ))).comp t h1 |>.div_const a).congr_deriv ?_
      field_simp [ha_ne]
  have hcont : ContinuousWithinAt (fun x : ℝ ↦ Complex.exp (a * (x : ℂ)) / a) (Iic 0) 0 := by
    have hc : Continuous (fun x : ℝ ↦ Complex.exp (a * (x : ℂ)) / a) := by fun_prop
    exact hc.continuousWithinAt
  have hlim : Tendsto (fun x : ℝ ↦ Complex.exp (a * (x : ℂ)) / a) atBot (𝓝 0) := by
    have hre : Tendsto (fun x : ℝ ↦ (a * (x : ℂ)).re) atBot atBot := by
      have heq : (fun x : ℝ ↦ (a * (x : ℂ)).re) = id := by
        ext x; simp [ha_re]
      rw [heq]
      exact tendsto_id
    have hexp : Tendsto (fun x : ℝ ↦ Complex.exp (a * (x : ℂ))) atBot (𝓝 0) :=
      Complex.tendsto_exp_nhds_zero_iff.mpr hre
    simpa using hexp.div_const a
  have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (a * (t : ℂ))) (Iic 0) volume := by
    have hnorm : IntegrableOn (fun t : ℝ ↦ Real.exp (1 * t)) (Iic 0) volume := by
      have hpos0 : IntegrableOn ((fun t : ℝ ↦ Real.exp (1 * t)) ∘ Neg.neg) (Ioi 0) volume := by
        refine (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).congr_fun (fun x _ ↦ ?_)
          measurableSet_Ioi
        dsimp only [Function.comp_apply]
        congr 1; ring
      have hpre : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi 0 := by ext x; simp
      have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (f := fun t : ℝ ↦ Real.exp (1 * t))
        (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Iio 0) |>.mp
        (by rw [hpre]; exact hpos0)
      rw [integrableOn_Iic_iff_integrableOn_Iio]
      exact h1
    refine hnorm.mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    rw [Complex.norm_exp]; simp [ha_re]
  have hres := integral_Iic_of_hasDerivAt_of_tendsto hcont hderiv hint hlim
  rw [hres]
  simp [a, div_eq_mul_inv]

/-- Fourier-space Wiener--Hopf expression (`\eqref{lambdaeq0}`):
`\widehat{\widetilde{\Lambda}}_+(\omega, s)` in terms of `\widetilde{\Lambda}_-(0, s)` and
`\widetilde{\Psi}(s)`. -/
noncomputable def ctrwWienerHopfFourier (s Λ_neg0 Ψ_lap ω : ℂ) : ℂ :=
  -(ω * (1 - Complex.I * ω) * Λ_neg0 + Complex.I * (1 + ω ^ 2) * Ψ_lap) /
    (ω * (s * Ψ_lap + ω ^ 2))

/-- Algebraic verification of `\eqref{lambdaeq0}`: when
`1 - \widetilde{\psi}(s) = s\widetilde{\Psi}(s)`, `ctrwWienerHopfFourier` solves
`(1 - \widetilde{\psi}(s)/(1+\omega^2)) \widehat{\widetilde{\Lambda}}_+(\omega, s) +
\widetilde{\Lambda}_-(0, s)/(1 + i\omega) = -i\widetilde{\Psi}(s)/\omega`. -/
theorem ctrw_wienerHopf_fourier_algebra {s ψ_lap Ψ_lap Λ_neg0 ω : ℂ}
    (hrel : 1 - ψ_lap = s * Ψ_lap)
    (hω : ω ≠ 0) (h1iω : 1 + Complex.I * ω ≠ 0) (h1ω2 : 1 + ω ^ 2 ≠ 0)
    (hpole : s * Ψ_lap + ω ^ 2 ≠ 0) :
    (1 - ψ_lap / (1 + ω ^ 2)) * ctrwWienerHopfFourier s Λ_neg0 Ψ_lap ω +
        Λ_neg0 / (1 + Complex.I * ω) =
      -Complex.I * Ψ_lap / ω := by
  have hfac : 1 + ω ^ 2 = (1 + Complex.I * ω) * (1 - Complex.I * ω) := by
    calc 1 + ω ^ 2 = 1 - (Complex.I ^ 2) * ω ^ 2 := by rw [Complex.I_sq]; ring
      _ = (1 + Complex.I * ω) * (1 - Complex.I * ω) := by ring
  have h1mω : 1 - Complex.I * ω ≠ 0 := by
    intro h0; apply h1ω2; rw [hfac, h0, mul_zero]
  dsimp only [ctrwWienerHopfFourier]
  have h1 : 1 - ψ_lap / (1 + ω ^ 2) = (s * Ψ_lap + ω ^ 2) / (1 + ω ^ 2) := by
    rw [one_sub_div h1ω2]
    congr 1
    linear_combination hrel
  rw [h1]
  have hcancel1 : ((s * Ψ_lap + ω ^ 2) / (1 + ω ^ 2)) *
      (-(ω * (1 - Complex.I * ω) * Λ_neg0 + Complex.I * (1 + ω ^ 2) * Ψ_lap) /
        (ω * (s * Ψ_lap + ω ^ 2))) =
      -(ω * (1 - Complex.I * ω) * Λ_neg0 + Complex.I * (1 + ω ^ 2) * Ψ_lap) /
        (ω * (1 + ω ^ 2)) := by
    field_simp [h1ω2, hω, hpole]
  rw [hcancel1]
  have hden : ω * (1 + ω ^ 2) ≠ 0 := mul_ne_zero hω h1ω2
  apply mul_right_cancel₀ hden
  have h1 : (-(ω * (1 - Complex.I * ω) * Λ_neg0 + Complex.I * (1 + ω ^ 2) * Ψ_lap) /
        (ω * (1 + ω ^ 2)) + Λ_neg0 / (1 + Complex.I * ω)) * (ω * (1 + ω ^ 2)) =
      -(ω * (1 - Complex.I * ω) * Λ_neg0 + Complex.I * (1 + ω ^ 2) * Ψ_lap) +
        Λ_neg0 * ω * (1 - Complex.I * ω) := by
    rw [add_mul, div_mul_cancel₀ _ hden]
    congr 1
    rw [hfac]
    field_simp [h1iω]
  have h2 : (-Complex.I * Ψ_lap / ω) * (ω * (1 + ω ^ 2)) =
      -Complex.I * Ψ_lap * (1 + ω ^ 2) := by
    field_simp [hω]
  rw [h1, h2]
  ring

/-- Three-pole Fourier inversion formula (`\eqref{lambdaeq1}`) for the CTRW survival Laplace
transform `\widetilde{\Lambda}_+(\xi, s)` in terms of `\widetilde{\Lambda}_-(0, s)` and
`\widetilde{\Psi}(s)`. -/
noncomputable def ctrwResInversion (s Λ_neg0 Ψ_lap ξ : ℝ) : ℝ :=
  1 / s -
    ((√(s * Ψ_lap) * (√(s * Ψ_lap) + 1)) / (2 * s * Ψ_lap) * Λ_neg0 +
      (1 - s * Ψ_lap) / (2 * s)) * Real.exp (ξ * √(s * Ψ_lap)) -
    ((√(s * Ψ_lap) * (√(s * Ψ_lap) - 1)) / (2 * s * Ψ_lap) * Λ_neg0 +
      (1 - s * Ψ_lap) / (2 * s)) * Real.exp (-ξ * √(s * Ψ_lap))

/-- Counter-clockwise three-pole residue evaluation of
`e^{-i\omega\xi} \widehat{\widetilde{\Lambda}}_+(\omega, s)` at `\omega = 0`,
`\omega = +i\sqrt{s\widetilde{\Psi}(s)}`, and `\omega = -i\sqrt{s\widetilde{\Psi}(s)}` yields
`ctrwResInversion` (`\eqref{lambdaeq1}`). -/
theorem ctrw_residue_inversion_eq {s Λ_neg0 Ψ_lap ξ : ℝ} (hs : 0 < s) (hΨ : 0 < Ψ_lap) :
    let β : ℝ := √(s * Ψ_lap)
    let res0 : ℝ := -1 / s
    let resPos : ℝ :=
      ((β + 1) / (2 * β) * Λ_neg0 + (1 - s * Ψ_lap) / (2 * s)) * Real.exp (ξ * β)
    let resNeg : ℝ :=
      ((β - 1) / (2 * β) * Λ_neg0 + (1 - s * Ψ_lap) / (2 * s)) * Real.exp (-ξ * β);
    -(res0 + resPos + resNeg) = ctrwResInversion s Λ_neg0 Ψ_lap ξ := by
  intro β res0 resPos resNeg
  have hsΨ : 0 < s * Ψ_lap := mul_pos hs hΨ
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr hsΨ
  have hβ_sq : β ^ 2 = s * Ψ_lap := Real.sq_sqrt hsΨ.le
  have hfrac1 : (β + 1) / (2 * β) = (β * (β + 1)) / (2 * s * Ψ_lap) := by
    have h2 : 2 * s * Ψ_lap = 2 * β ^ 2 := by linarith
    rw [h2]
    field_simp [hβ_pos.ne']
  have hfrac2 : (β - 1) / (2 * β) = (β * (β - 1)) / (2 * s * Ψ_lap) := by
    have h2 : 2 * s * Ψ_lap = 2 * β ^ 2 := by linarith
    rw [h2]
    field_simp [hβ_pos.ne']
  dsimp only [res0, resPos, resNeg, ctrwResInversion]
  change -(-1 / s + ((β + 1) / (2 * β) * Λ_neg0 + (1 - s * Ψ_lap) / (2 * s)) * Real.exp (ξ * β) +
    ((β - 1) / (2 * β) * Λ_neg0 + (1 - s * Ψ_lap) / (2 * s)) * Real.exp (-ξ * β)) =
    1 / s - ((β * (β + 1)) / (2 * s * Ψ_lap) * Λ_neg0 + (1 - s * Ψ_lap) / (2 * s)) *
      Real.exp (ξ * β) -
    ((β * (β - 1)) / (2 * s * Ψ_lap) * Λ_neg0 + (1 - s * Ψ_lap) / (2 * s)) * Real.exp (-ξ * β)
  rw [hfrac1, hfrac2]
  ring

end CtrwFourierResidue

/-! ### 2. Renewal series, Markovian specialization, and Sparre Andersen CTRW limit -/

section CtrwRenewal

/-- CTRW renewal expansion (`\eqref{lambdactrw}`):
`\widetilde{\Lambda}_+(\xi, s) = \widetilde{\Psi}(s)
\sum_{n=0}^\infty \phi_n(\xi) [\widetilde{\psi}(s)]^n`. -/
noncomputable def ctrwRenewalLaplace (ϕ : ℕ → ℝ → ℝ) (ψ_lap Ψ_lap ξ : ℝ) : ℝ :=
  Ψ_lap * ∑' n : ℕ, ϕ n ξ * ψ_lap ^ n

/-- Definitional expansion of `ctrwRenewalLaplace`. -/
theorem ctrwRenewalLaplace_def (ϕ : ℕ → ℝ → ℝ) (ψ_lap Ψ_lap ξ : ℝ) :
    ctrwRenewalLaplace ϕ ψ_lap Ψ_lap ξ = Ψ_lap * ∑' n : ℕ, ϕ n ξ * ψ_lap ^ n :=
  rfl

/-- Markovian exponential waiting-time density `\psi_{\mathrm{M}}(\tau) = e^{-\tau}`
(`\eqref{ass:M}`). -/
noncomputable def markovWaitingDensity (τ : ℝ) : ℝ :=
  Real.exp (-τ)

/-- Markovian waiting-time Laplace transform `\widetilde{\psi}_{\mathrm{M}}(s) =
\widetilde{\Psi}_{\mathrm{M}}(s) = \frac{1}{1 + s}` (`\eqref{ass:M}`). -/
noncomputable def markovWaitingLaplace (s : ℝ) : ℝ :=
  1 / (1 + s)

/-- Laplace transform of `\psi_{\mathrm{M}}(\tau) = e^{-\tau}` equals `1 / (1 + s)` for `0 < s.re`
(`\eqref{ass:M}`). -/
theorem complexLaplace_markovWaitingDensity {s : ℂ} (hs : 0 < s.re) :
    complexLaplace (fun τ : ℝ ↦ (markovWaitingDensity τ : ℂ)) s = 1 / (1 + s) := by
  have heq : (fun τ : ℝ ↦ (markovWaitingDensity τ : ℂ)) =
      fun τ : ℝ ↦ (Real.exp (-1 * τ) : ℂ) := by
    ext τ; simp [markovWaitingDensity]
  rw [heq, complexLaplace_exp_neg_mul zero_lt_one hs]
  push_cast
  ring

/-- Continuous-time Sparre Andersen formula (`\eqref{SActrw}`) in the Markovian case:
`\widetilde{\Lambda}_+(0, s) = \widetilde{\Psi}_{\mathrm{M}}(s) /
\sqrt{s\widetilde{\Psi}_{\mathrm{M}}(s)} = 1 / \sqrt{s(1+s)}` for `s > 0`. -/
theorem ctrw_markov_origin_laplace {ϕ : ℕ → ℝ → ℝ}
    (h0 : ∀ n : ℕ, ϕ n 0 = centralBinomProb n) {s : ℝ} (hs : 0 < s) :
    ctrwRenewalLaplace ϕ (markovWaitingLaplace s) (markovWaitingLaplace s) 0 =
      markovWaitingLaplace s / √(s * markovWaitingLaplace s) ∧
      ctrwRenewalLaplace ϕ (markovWaitingLaplace s) (markovWaitingLaplace s) 0 =
        1 / √(s * (1 + s)) := by
  have hs1 : 0 < 1 + s := by linarith
  have hψ_pos : 0 < markovWaitingLaplace s := div_pos zero_lt_one hs1
  have hψ_lt1 : markovWaitingLaplace s < 1 := by
    rw [markovWaitingLaplace, div_lt_one hs1]; linarith
  have hmem : markovWaitingLaplace s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hψ_lt1⟩
  have h1m : 1 - markovWaitingLaplace s = s * markovWaitingLaplace s := by
    dsimp only [markovWaitingLaplace]
    field_simp [hs1.ne']
    ring
  have heval : ctrwRenewalLaplace ϕ (markovWaitingLaplace s) (markovWaitingLaplace s) 0 =
      markovWaitingLaplace s / √(s * markovWaitingLaplace s) := by
    rw [ctrwRenewalLaplace_def]
    have hcongr : (∑' n : ℕ, ϕ n 0 * markovWaitingLaplace s ^ n) =
        ∑' n : ℕ, centralBinomProb n * markovWaitingLaplace s ^ n :=
      tsum_congr fun n ↦ by rw [h0 n]
    rw [hcongr, tsum_centralBinomProb_mul_pow_eq_inv_sqrt hmem, h1m, div_eq_mul_inv]
  refine ⟨heval, ?_⟩
  rw [heval]
  have hsq1 : √(s * markovWaitingLaplace s) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hs hψ_pos)).ne'
  have hsq2 : √(s * (1 + s)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hs hs1)).ne'
  have hsq_id : √(s * markovWaitingLaplace s) * √(s * (1 + s)) = s := by
    rw [← Real.sqrt_mul (mul_nonneg hs.le hψ_pos.le)]
    have hinner : s * markovWaitingLaplace s * (s * (1 + s)) = s ^ 2 := by
      dsimp only [markovWaitingLaplace]
      field_simp [hs1.ne']
    rw [hinner, Real.sqrt_sq hs.le]
  rw [div_eq_div_iff hsq1 hsq2, one_mul]
  have h1 : markovWaitingLaplace s * √(s * (1 + s)) = √(s * (1 + s)) / (1 + s) := by
    dsimp only [markovWaitingLaplace]; ring
  rw [h1, div_eq_iff hs1.ne']
  calc √(s * (1 + s))
      = (√(s * markovWaitingLaplace s) * √(s * (1 + s))) / s * √(s * (1 + s)) := by
          rw [hsq_id, div_self hs.ne', one_mul]
    _ = √(s * markovWaitingLaplace s) * (√(s * (1 + s)) ^ 2 / s) := by ring
    _ = √(s * markovWaitingLaplace s) * (1 + s) := by
          rw [Real.sq_sqrt (mul_nonneg hs.le hs1.le)]
          field_simp [hs.ne']

/-- Small-`s` asymptotic `\lim_{s \to 0^+} \sqrt{s} \, \widetilde{\Lambda}_+(0, s) = 1`
(line 816) in the Markovian case. -/
theorem tendsto_sqrt_mul_ctrw_markov_origin {ϕ : ℕ → ℝ → ℝ}
    (h0 : ∀ n : ℕ, ϕ n 0 = centralBinomProb n) :
    Tendsto (fun s : ℝ ↦ √s *
      ctrwRenewalLaplace ϕ (markovWaitingLaplace s) (markovWaitingLaplace s) 0)
      (𝓝[>] 0) (𝓝 1) := by
  have hlim : Tendsto (fun s : ℝ ↦ 1 / √(1 + s)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun s : ℝ ↦ 1 / √(1 + s)) 0 := by
      fun_prop (disch := norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_pos : 0 < s := hs
  have hs1_pos : 0 < 1 + s := by linarith
  have hsq_s : √s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  have hsq_1s : √(1 + s) ≠ 0 := (Real.sqrt_pos.mpr hs1_pos).ne'
  rw [(ctrw_markov_origin_laplace h0 hs_pos).2, Real.sqrt_mul hs_pos.le]
  field_simp [hsq_s, hsq_1s]

/-- General finite-mean small-`s` asymptotic (lines 820–824): for any waiting-time Laplace
transforms `\widetilde{\psi}(s)` and `\widetilde{\Psi}(s)` satisfying
`s \widetilde{\Psi}(s) = 1 - \widetilde{\psi}(s)`, `\widetilde{\psi}(s) \in (-1, 1)` for small
`s > 0`, and `\lim_{s \to 0^+} \frac{1 - \widetilde{\psi}(s)}{s} = 1`
(i.e., `\widetilde{\psi}(s) = 1 - s + o(s)`), we have
`\lim_{s \to 0^+} \sqrt{s} \, \widetilde{\Lambda}_+(0, s) = 1`. -/
theorem tendsto_sqrt_mul_ctrw_origin_general {ϕ : ℕ → ℝ → ℝ}
    (h0 : ∀ n : ℕ, ϕ n 0 = centralBinomProb n)
    {ψ_lap Ψ_lap : ℝ → ℝ}
    (hrel : ∀ᶠ s in 𝓝[>] 0, s * Ψ_lap s = 1 - ψ_lap s)
    (hmem : ∀ᶠ s in 𝓝[>] 0, ψ_lap s ∈ Ioo (-1 : ℝ) 1)
    (hmean : Tendsto (fun s : ℝ ↦ (1 - ψ_lap s) / s) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun s : ℝ ↦ √s * ctrwRenewalLaplace ϕ (ψ_lap s) (Ψ_lap s) 0) (𝓝[>] 0) (𝓝 1) := by
  have hsqrt : Tendsto (fun s : ℝ ↦ √((1 - ψ_lap s) / s)) (𝓝[>] 0) (𝓝 1) := by
    simpa using hmean.sqrt
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hrel, hmem] with s hs hrel_s hmem_s
  have hs_pos : 0 < s := hs
  have h1m_pos : 0 < 1 - ψ_lap s := sub_pos.mpr hmem_s.2
  rw [ctrwRenewalLaplace_def]
  have hcongr : (∑' n : ℕ, ϕ n 0 * ψ_lap s ^ n) = ∑' n : ℕ, centralBinomProb n * ψ_lap s ^ n :=
    tsum_congr fun n ↦ by rw [h0 n]
  rw [hcongr, tsum_centralBinomProb_mul_pow_eq_inv_sqrt hmem_s, Real.sqrt_div h1m_pos.le]
  have hΨ_eq : Ψ_lap s = (1 - ψ_lap s) / s := by
    rw [eq_div_iff hs_pos.ne', mul_comm]; exact hrel_s
  rw [hΨ_eq]
  have hsq_s : √s * √s = s := Real.mul_self_sqrt hs_pos.le
  have hsq_1m : √(1 - ψ_lap s) * √(1 - ψ_lap s) = 1 - ψ_lap s := Real.mul_self_sqrt h1m_pos.le
  have hsq_s_ne : √s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  have hsq_1m_ne : √(1 - ψ_lap s) ≠ 0 := (Real.sqrt_pos.mpr h1m_pos).ne'
  field_simp [hs_pos.ne', hsq_s_ne, hsq_1m_ne]
  nlinarith [hsq_s, hsq_1m]

end CtrwRenewal

/-! ### 3. Determination of `\widetilde{\Lambda}_-(0, s)` and closed-form Markovian CTRW solution -/

section CtrwMarkovSolution

/-- Determination of `\widetilde{\Lambda}_-(0, s)` (`\eqref{lambdaO}`): equating the `\xi = 0`
residue formula (`\eqref{lambdaeq1}`) to the Sparre Andersen value (`\eqref{SActrw}`) uniquely
fixes `\widetilde{\Lambda}_-(0, s) = (\sqrt{s} - \sqrt{1 + s}) / (\sqrt{s}(1 + s))`. -/
theorem ctrw_markov_neg_origin_eq {s Λ_neg0 : ℝ} (hs : 0 < s)
    (hmatch : ctrwResInversion s Λ_neg0 (markovWaitingLaplace s) 0 = 1 / √(s * (1 + s))) :
    Λ_neg0 = markovWaitingLaplace s *
        ((√(s * markovWaitingLaplace s) - 1) / √(s * markovWaitingLaplace s)) ∧
      Λ_neg0 = (√s - √(1 + s)) / (√s * (1 + s)) := by
  have hs1 : 0 < 1 + s := by linarith
  have hψ_pos : 0 < markovWaitingLaplace s := div_pos zero_lt_one hs1
  set β : ℝ := √(s * markovWaitingLaplace s)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (mul_pos hs hψ_pos)
  have hβ_sq : β ^ 2 = s * markovWaitingLaplace s := Real.sq_sqrt (mul_nonneg hs.le hψ_pos.le)
  have h0_eval : ctrwResInversion s Λ_neg0 (markovWaitingLaplace s) 0 =
      markovWaitingLaplace s - Λ_neg0 := by
    dsimp only [ctrwResInversion]
    change 1 / s - ((β * (β + 1)) / (2 * s * markovWaitingLaplace s) * Λ_neg0 +
        (1 - s * markovWaitingLaplace s) / (2 * s)) * Real.exp (0 * β) -
      ((β * (β - 1)) / (2 * s * markovWaitingLaplace s) * Λ_neg0 +
        (1 - s * markovWaitingLaplace s) / (2 * s)) * Real.exp (-0 * β) =
      markovWaitingLaplace s - Λ_neg0
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]
    have h2 : 2 * s * markovWaitingLaplace s = 2 * β ^ 2 := by linarith
    rw [h2]
    field_simp [hs.ne', hβ_pos.ne']
    linarith [hβ_sq]
  rw [h0_eval] at hmatch
  have hsq_id : β * √(s * (1 + s)) = s := by
    dsimp only [β]
    rw [← Real.sqrt_mul (mul_nonneg hs.le hψ_pos.le)]
    have hinner : s * markovWaitingLaplace s * (s * (1 + s)) = s ^ 2 := by
      dsimp only [markovWaitingLaplace]
      field_simp [hs1.ne']
    rw [hinner, Real.sqrt_sq hs.le]
  have h1 : Λ_neg0 = markovWaitingLaplace s * ((β - 1) / β) := by
    have hsq2 : √(s * (1 + s)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hs hs1)).ne'
    have hΛ : Λ_neg0 = markovWaitingLaplace s - 1 / √(s * (1 + s)) := by linarith
    rw [hΛ]
    have hterm : 1 / √(s * (1 + s)) = markovWaitingLaplace s / β := by
      rw [div_eq_div_iff hsq2 hβ_pos.ne', one_mul]
      have hsq_prod : markovWaitingLaplace s * (s * (1 + s)) = s := by
        dsimp only [markovWaitingLaplace]
        field_simp [hs1.ne']
      have hsq_rhs : (markovWaitingLaplace s * √(s * (1 + s))) * √(s * (1 + s)) = s := by
        rw [mul_assoc, Real.mul_self_sqrt (mul_nonneg hs.le hs1.le), hsq_prod]
      exact mul_right_cancel₀ hsq2 (hsq_id.trans hsq_rhs.symm)
    rw [hterm]
    field_simp [hβ_pos.ne']
  refine ⟨h1, ?_⟩
  rw [h1]
  have hsq_s : √s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hsq_s1 : √(1 + s) ≠ 0 := (Real.sqrt_pos.mpr hs1).ne'
  have hβ_eq : β = √s / √(1 + s) := by
    dsimp only [β, markovWaitingLaplace]
    rw [mul_one_div, Real.sqrt_div hs.le]
  rw [hβ_eq]
  dsimp only [markovWaitingLaplace]
  field_simp [hs1.ne', hsq_s, hsq_s1]

/-- Closed-form Laplace transform of the CTRW survival probability in the Markovian case
(`\eqref{lambdafinal}`):
`\widetilde{\Lambda}_+(\xi, s) = \frac{1}{s}(1 - (1 - \beta(s)) e^{-\xi \beta(s)})`
where `\beta(s) = \sqrt{s\widetilde{\Psi}_{\mathrm{M}}(s)}`. -/
noncomputable def ctrwMarkovLaplaceSol (s ξ : ℝ) : ℝ :=
  (1 / s) * (1 - (1 - √(s * markovWaitingLaplace s)) *
    Real.exp (-ξ * √(s * markovWaitingLaplace s)))

/-- Definitional expansion of `ctrwMarkovLaplaceSol`. -/
theorem ctrwMarkovLaplaceSol_def (s ξ : ℝ) :
    ctrwMarkovLaplaceSol s ξ =
      (1 / s) * (1 - (1 - √(s * markovWaitingLaplace s)) *
        Real.exp (-ξ * √(s * markovWaitingLaplace s))) :=
  rfl

/-- Substituting `\eqref{lambdaO}` into `\eqref{lambdaeq1}` cancels the growing exponential and
yields `ctrwMarkovLaplaceSol` (`\eqref{lambdafinal}`). -/
theorem ctrwResInversion_eq_ctrwMarkovLaplaceSol {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    ctrwResInversion s
      (markovWaitingLaplace s *
        ((√(s * markovWaitingLaplace s) - 1) / √(s * markovWaitingLaplace s)))
      (markovWaitingLaplace s) ξ = ctrwMarkovLaplaceSol s ξ := by
  have hs1 : 0 < 1 + s := by linarith
  have hψ_pos : 0 < markovWaitingLaplace s := div_pos zero_lt_one hs1
  set β : ℝ := √(s * markovWaitingLaplace s)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (mul_pos hs hψ_pos)
  have hβ_sq : β ^ 2 = s * markovWaitingLaplace s := Real.sq_sqrt (mul_nonneg hs.le hψ_pos.le)
  dsimp only [ctrwResInversion, ctrwMarkovLaplaceSol]
  change 1 / s - ((β * (β + 1)) / (2 * s * markovWaitingLaplace s) *
      (markovWaitingLaplace s * ((β - 1) / β)) +
      (1 - s * markovWaitingLaplace s) / (2 * s)) * Real.exp (ξ * β) -
    ((β * (β - 1)) / (2 * s * markovWaitingLaplace s) *
      (markovWaitingLaplace s * ((β - 1) / β)) +
      (1 - s * markovWaitingLaplace s) / (2 * s)) * Real.exp (-ξ * β) =
    (1 / s) * (1 - (1 - β) * Real.exp (-ξ * β))
  have hψ_eq : markovWaitingLaplace s = β ^ 2 / s := by
    rw [eq_div_iff hs.ne', hβ_sq, mul_comm]
  have hneg_mul : -ξ * β = -(ξ * β) := by ring
  rw [hψ_eq, hneg_mul]
  field_simp [hs.ne', hβ_pos.ne']
  ring

/-- Boundary value at `\xi = 0` (`\eqref{BC:CTRW}`):
`\widetilde{\Lambda}_+(0, s) = \frac{\sqrt{1 - \widetilde{\psi}_{\mathrm{M}}(s)}}{s}`. -/
@[simp, grind =]
theorem ctrwMarkovLaplaceSol_zero {s : ℝ} (hs : 0 < s) :
    ctrwMarkovLaplaceSol s 0 = √(1 - markovWaitingLaplace s) / s := by
  have hs1 : 0 < 1 + s := by linarith
  have h1m : 1 - markovWaitingLaplace s = s * markovWaitingLaplace s := by
    dsimp only [markovWaitingLaplace]
    field_simp [hs1.ne']
    ring
  rw [ctrwMarkovLaplaceSol_def, neg_zero, zero_mul, Real.exp_zero, mul_one, h1m]
  ring

/-- Derivative of `ctrwMarkovLaplaceSol s` with respect to `\xi`. -/
theorem hasDerivAt_ctrwMarkovLaplaceSol (s ξ : ℝ) :
    HasDerivAt (ctrwMarkovLaplaceSol s)
      ((1 / s) * (1 - √(s * markovWaitingLaplace s)) * √(s * markovWaitingLaplace s) *
        Real.exp (-ξ * √(s * markovWaitingLaplace s))) ξ := by
  set β : ℝ := √(s * markovWaitingLaplace s)
  have hlin : HasDerivAt (fun x : ℝ ↦ -x * β) (-β) ξ := by
    simpa using (hasDerivAt_id' ξ).neg.mul_const β
  have hcomp := (hlin.exp.const_mul (1 - β)).const_sub (1 : ℝ) |>.const_mul (1 / s)
  refine hcomp.congr_deriv ?_
  ring

/-- Boundary derivative at `\xi = 0` (`\eqref{BC:CTRW}`):
`\widetilde{\Lambda}'_+(0, s) =
(\sqrt{1 - \widetilde{\psi}_{\mathrm{M}}(s)} - 1 + \widetilde{\psi}_{\mathrm{M}}(s)) / s`. -/
theorem deriv_ctrwMarkovLaplaceSol_zero {s : ℝ} (hs : 0 < s) :
    deriv (ctrwMarkovLaplaceSol s) 0 =
      (√(1 - markovWaitingLaplace s) - 1 + markovWaitingLaplace s) / s := by
  have hs1 : 0 < 1 + s := by linarith
  have hψ_pos : 0 < markovWaitingLaplace s := div_pos zero_lt_one hs1
  have h1m : 1 - markovWaitingLaplace s = s * markovWaitingLaplace s := by
    dsimp only [markovWaitingLaplace]
    field_simp [hs1.ne']
    ring
  have hsq : √(s * markovWaitingLaplace s) ^ 2 = s * markovWaitingLaplace s :=
    Real.sq_sqrt (mul_nonneg hs.le hψ_pos.le)
  rw [(hasDerivAt_ctrwMarkovLaplaceSol s 0).deriv, neg_zero, zero_mul, Real.exp_zero, mul_one, h1m]
  field_simp [hs.ne']
  linarith [hsq]

/-- Agreement with the Kou--Wang first-passage formula (line 854):
`\widetilde{\lambda}(\xi, s) := 1 - s \widetilde{\Lambda}_+(\xi, s) =
(1 - \sqrt{s\widetilde{\Psi}_{\mathrm{M}}(s)}) e^{-\xi\sqrt{s\widetilde{\Psi}_{\mathrm{M}}(s)}}`. -/
theorem kouWang_laplace_eq {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    1 - s * ctrwMarkovLaplaceSol s ξ =
      (1 - √(s * markovWaitingLaplace s)) * Real.exp (-ξ * √(s * markovWaitingLaplace s)) := by
  rw [ctrwMarkovLaplaceSol_def]
  field_simp [hs.ne']
  ring

/-- Direct verification that `ctrwMarkovLaplaceSol s` solves the CTRW Wiener--Hopf integral
equation (`\eqref{WHctrw}`) for the exponential jump kernel `k(x) = \frac{1}{2} e^{-|x|}` and
Markovian waiting times `\psi_{\mathrm{M}}(\tau) = e^{-\tau}` (`s > 0`, `\xi \ge 0`). -/
theorem ctrwMarkovLaplaceSol_solves_wienerHopf {s ξ : ℝ} (hs : 0 < s) (hξ : 0 ≤ ξ) :
    ctrwMarkovLaplaceSol s ξ =
      markovWaitingLaplace s + markovWaitingLaplace s *
        ∫ z in Ioi (0 : ℝ), expKernel (z - ξ) * ctrwMarkovLaplaceSol s z := by
  have hs1 : 0 < 1 + s := by linarith
  have hψ_pos : 0 < markovWaitingLaplace s := div_pos zero_lt_one hs1
  have hψ_lt1 : markovWaitingLaplace s < 1 := by
    rw [markovWaitingLaplace, div_lt_one hs1]; linarith
  set β : ℝ := √(s * markovWaitingLaplace s)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (mul_pos hs hψ_pos)
  have hβ_sq : β ^ 2 = s * markovWaitingLaplace s := Real.sq_sqrt (mul_nonneg hs.le hψ_pos.le)
  have h1m : 1 - markovWaitingLaplace s = s * markovWaitingLaplace s := by
    dsimp only [markovWaitingLaplace]
    field_simp [hs1.ne']
    ring
  have hβ_lt1 : β < 1 := by
    have : β ^ 2 < 1 := by linarith
    nlinarith
  have h1β : 1 - β ≠ 0 := by linarith
  have h1b2 : 1 - β ^ 2 = markovWaitingLaplace s := by linarith
  set A : ℝ := -(1 - β) / s
  set B : ℝ := 1 / s
  have hrew : ctrwMarkovLaplaceSol s = fun z : ℝ ↦ A * Real.exp (-β * z) + B := by
    ext z
    dsimp only [ctrwMarkovLaplaceSol, A, B]
    change (1 / s) * (1 - (1 - β) * Real.exp (-z * β)) = (-(1 - β) / s) * Real.exp (-β * z) + 1 / s
    have hmul : -z * β = -β * z := by ring
    rw [hmul]
    ring
  rw [hrew]
  have hint := integral_expKernel_mul_exp_add_const (A := A) (B := B) hβ_pos hβ_lt1.ne hξ
  rw [hint, h1b2]
  have hcancel : A / (2 * (1 - β)) + B / 2 = 0 := by
    dsimp only [A, B]
    field_simp [hs.ne', h1β]
    ring
  rw [hcancel, zero_mul, sub_zero]
  dsimp only [A, B]
  field_simp [hs.ne', hψ_pos.ne']
  rw [← h1m]
  ring

end CtrwMarkovSolution

/-! ### 4. CTRW Sturm--Liouville system and double Laplace transform
(`\eqref{SLS_CTRW2}`–`\eqref{SLS_CTRW4}`) -/

section CtrwSturmLiouville

/-- General CTRW Sturm--Liouville differential equation (`\eqref{SLS_CTRW2}`): if `\phi_0 \equiv 1`
and `\mathcal{L}[\phi_{n+1}](z) = -\phi_n(z)` for every `n \ge 0`, then the CTRW renewal
transform `\widetilde{\Lambda}_+(z, s) = \widetilde{\Psi}(s)
\sum_{n=0}^\infty \phi_n(z) [\widetilde{\psi}(s)]^n` satisfies
`\mathcal{L}[\widetilde{\Lambda}_+(\cdot, s)](z) =
-\widetilde{\psi}(s) \widetilde{\Lambda}_+(z, s) + q(z) \widetilde{\Psi}(s)`. -/
theorem ctrw_sturmLiouville_general {p q : ℝ → ℝ} {ϕ : ℕ → ℝ → ℝ} {ψ_lap Ψ_lap z : ℝ}
    (h0 : ∀ x : ℝ, ϕ 0 x = 1)
    (hLϕ : ∀ n : ℕ, sturmLiouvilleOp p q (ϕ (n + 1)) z = -ϕ n z)
    (hsum : Summable (fun n : ℕ ↦ ϕ n z * ψ_lap ^ n))
    (hL_tsum : sturmLiouvilleOp p q (ctrwRenewalLaplace ϕ ψ_lap Ψ_lap) z =
      Ψ_lap * ∑' n : ℕ, sturmLiouvilleOp p q (ϕ n) z * ψ_lap ^ n) :
    sturmLiouvilleOp p q (ctrwRenewalLaplace ϕ ψ_lap Ψ_lap) z =
      -ψ_lap * ctrwRenewalLaplace ϕ ψ_lap Ψ_lap z + q z * Ψ_lap := by
  have hsum_L : Summable (fun n : ℕ ↦ sturmLiouvilleOp p q (ϕ n) z * ψ_lap ^ n) := by
    rw [← summable_nat_add_iff 1]
    have hshift : (fun n : ℕ ↦ sturmLiouvilleOp p q (ϕ (n + 1)) z * ψ_lap ^ (n + 1)) =
        fun n : ℕ ↦ -ψ_lap * (ϕ n z * ψ_lap ^ n) := by
      ext n; rw [hLϕ n, pow_succ]; ring
    rw [hshift]
    exact hsum.mul_left (-ψ_lap)
  have hL0 : sturmLiouvilleOp p q (ϕ 0) z = q z := by
    rw [sturmLiouvilleOp_def]
    have hϕ0_eq : ϕ 0 = fun _ : ℝ ↦ (1 : ℝ) := funext h0
    rw [hϕ0_eq]
    simp [deriv_const]
  rw [hL_tsum, hsum_L.tsum_eq_zero_add, ctrwRenewalLaplace_def, pow_zero, mul_one, hL0]
  have hshift_sum : (∑' n : ℕ, sturmLiouvilleOp p q (ϕ (n + 1)) z * ψ_lap ^ (n + 1)) =
      -ψ_lap * ∑' n : ℕ, ϕ n z * ψ_lap ^ n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [hLϕ n, pow_succ]; ring
  rw [hshift_sum]
  ring

/-- Markovian exponential-kernel CTRW Sturm--Liouville ODE (`\eqref{SLS_CTRW3}`):
`\frac{d^2}{dz^2}\widetilde{\Lambda}_+(z, s) - \widetilde{\Lambda}_+(z, s) =
-\widetilde{\psi}_{\mathrm{M}}(s)\widetilde{\Lambda}_+(z, s) - \widetilde{\Psi}_{\mathrm{M}}(s)`
for `s > 0`. -/
theorem ctrwMarkovLaplaceSol_ode {s : ℝ} (hs : 0 < s) (z : ℝ) :
    deriv (deriv (ctrwMarkovLaplaceSol s)) z - ctrwMarkovLaplaceSol s z =
      -markovWaitingLaplace s * ctrwMarkovLaplaceSol s z - markovWaitingLaplace s := by
  have hs1 : 0 < 1 + s := by linarith
  have hψ_pos : 0 < markovWaitingLaplace s := div_pos zero_lt_one hs1
  set β : ℝ := √(s * markovWaitingLaplace s)
  have hβ_sq : β ^ 2 = s * markovWaitingLaplace s := Real.sq_sqrt (mul_nonneg hs.le hψ_pos.le)
  have h1m : 1 - markovWaitingLaplace s = s * markovWaitingLaplace s := by
    dsimp only [markovWaitingLaplace]
    field_simp [hs1.ne']
    ring
  have hd1 : deriv (ctrwMarkovLaplaceSol s) =
      fun x : ℝ ↦ (1 / s) * (1 - β) * β * Real.exp (-x * β) := by
    ext x; exact (hasDerivAt_ctrwMarkovLaplaceSol s x).deriv
  have hd2 : HasDerivAt (deriv (ctrwMarkovLaplaceSol s))
      (-(1 / s) * (1 - β) * β ^ 2 * Real.exp (-z * β)) z := by
    rw [hd1]
    have hlin : HasDerivAt (fun x : ℝ ↦ -x * β) (-β) z := by
      simpa using (hasDerivAt_id' z).neg.mul_const β
    refine (hlin.exp.const_mul ((1 / s) * (1 - β) * β)).congr_deriv ?_
    ring
  rw [hd2.deriv]
  dsimp only [ctrwMarkovLaplaceSol]
  change -(1 / s) * (1 - β) * β ^ 2 * Real.exp (-z * β) -
    (1 / s) * (1 - (1 - β) * Real.exp (-z * β)) =
    -markovWaitingLaplace s * ((1 / s) * (1 - (1 - β) * Real.exp (-z * β))) -
      markovWaitingLaplace s
  rw [hβ_sq, ← h1m]
  field_simp [hs.ne']
  linear_combination -h1m

/-- Double Laplace transform of `ctrwMarkovLaplaceSol` in `z \mapsto v` (`\eqref{SLS_CTRW4}`):
`\widetilde{\widetilde{\Lambda}_+}(v, s) =
\frac{(v + 1)\sqrt{1 - \widetilde{\psi}_{\mathrm{M}}(s)}}{v s (v +
\sqrt{1 - \widetilde{\psi}_{\mathrm{M}}(s)})}` for `s > 0` and `0 < v.re`. -/
theorem doubleLaplace_ctrwMarkovLaplaceSol_eq {s : ℝ} (hs : 0 < s) {v : ℂ} (hv : 0 < v.re) :
    complexLaplace (fun z : ℝ ↦ (ctrwMarkovLaplaceSol s z : ℂ)) v =
      ((v + 1) * (√(1 - markovWaitingLaplace s) : ℂ)) /
        (v * (s : ℂ) * (v + (√(1 - markovWaitingLaplace s) : ℂ))) := by
  have hs1 : 0 < 1 + s := by linarith
  have hψ_pos : 0 < markovWaitingLaplace s := div_pos zero_lt_one hs1
  have h1m : 1 - markovWaitingLaplace s = s * markovWaitingLaplace s := by
    dsimp only [markovWaitingLaplace]
    field_simp [hs1.ne']
    ring
  set β : ℝ := √(s * markovWaitingLaplace s)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (mul_pos hs hψ_pos)
  have hβ_eq : √(1 - markovWaitingLaplace s) = β := by rw [h1m]
  have hv_ne : v ≠ 0 := by intro h; simp [h] at hv
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hvβ_ne : v + (β : ℂ) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hrew : (fun z : ℝ ↦ (ctrwMarkovLaplaceSol s z : ℂ)) =
      (fun z : ℝ ↦ ((1 / s : ℝ) : ℂ) * (1 : ℂ)) -
      (fun z : ℝ ↦ (((1 - β) / s : ℝ) : ℂ) * (Real.exp (-β * z) : ℂ)) := by
    ext z
    dsimp only [ctrwMarkovLaplaceSol, Pi.sub_apply]
    change (((1 / s) * (1 - (1 - β) * Real.exp (-z * β)) : ℝ) : ℂ) =
      ((1 / s : ℝ) : ℂ) * 1 - (((1 - β) / s : ℝ) : ℂ) * (Real.exp (-β * z) : ℂ)
    push_cast
    have hmul : -(z : ℂ) * (β : ℂ) = -(β : ℂ) * (z : ℂ) := by ring
    rw [hmul]
    ring
  have hint1 : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-v * t) * (((1 / s : ℝ) : ℂ) * (1 : ℂ))) (Ioi 0) volume := by
    have hnorm : IntegrableOn (fun t : ℝ ↦ |1 / s| * Real.exp (-v.re * t)) (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hv) 0).const_mul _
    refine hnorm.mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, norm_mul, norm_one, mul_one, Complex.norm_exp, Complex.norm_real, mul_comm]
    simp
  have hint2 : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-v * t) *
        ((((1 - β) / s : ℝ) : ℂ) * (Real.exp (-β * t) : ℂ))) (Ioi 0) volume := by
    have hvβ_re : 0 < (v + (β : ℂ)).re := by simp; linarith
    have hnorm : IntegrableOn
        (fun t : ℝ ↦ |(1 - β) / s| * Real.exp (-(v + (β : ℂ)).re * t)) (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hvβ_re) 0).const_mul _
    refine hnorm.mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), ← mul_assoc, mul_comm (Real.exp (-v * ↑t).re),
      mul_assoc, ← Real.exp_add]
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.add_re]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (abs_nonneg _)
    congr 1; ring
  rw [hrew, complexLaplace_sub hint1 hint2, complexLaplace_const_mul, complexLaplace_const_mul,
    complexLaplace_one hv, complexLaplace_exp_neg_mul hβ_pos hv, hβ_eq]
  push_cast
  field_simp [hv_ne, hs_ne, hvβ_ne]
  ring

end CtrwSturmLiouville

end Papers.arxiv_2311_12240
