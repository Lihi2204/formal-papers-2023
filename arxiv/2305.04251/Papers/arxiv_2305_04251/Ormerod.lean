module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianni Pagnini and Claudio Runfola,
   "Mellin definition of the fractional Laplacian", arXiv:2305.04251v1 (main.tex, 2023-05-07),
   https://arxiv.org/abs/2305.04251v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2305_04251.RadialSchwartz

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Ormerod's Functional Equation Relating Fourier and Mellin Transforms of Radial Functions

This module proves **Theorem `\ref{Th2}` (Ormerod, 1979)** (`\eqref{eq:th2}`) and the repaired
integral identity (`\eqref{eq:identity}`) from Gianni Pagnini and Claudio Runfola, *Mellin
definition of the fractional Laplacian* (`arXiv:2305.04251`,
`main.tex`, Section 3.1).

The proof proceeds via Gaussian subordination (heat-kernel Plancherel duality):
1. For any `f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)` and `0 < t`, Fourier duality for the Schwartz
   Gaussian `x ↦ exp (-t ‖x‖²)` gives
   `∫ x, f x * exp (-t ‖x‖²) =
     ∫ κ, paperFourierPrimeSchwartz f κ * (π / t)^(n/2) * exp (-π² ‖κ‖² / t)`.
2. Multiplying by `t ^ ((n - s) / 2 - 1)` and integrating over `t ∈ (0, ∞)` for `0 < s.re < n`
   justifies Fubini–Tonelli on both sides via polar coordinates and Euler's Gamma integral, yielding
   the strip form `ormerod_mellin_fourierPrime_strip` and the repaired integral form
   `ormerod_integral_identity_strip`.
3. Analytic continuation across the punctured complex plane (away from the even nonpositive integer
   poles of `Γ(s / 2)` and `Γ((n - s) / 2)`) gives `ormerod_mellin_fourierPrime_mero` and its
   Gamma-normalized form `ormerod_div_Gamma_half`.
4. Finally, evaluation on the canonical radial Gaussian `gaussianPi n` provides a non-vacuity
   verification (`ormerod_gaussianPi`) together with concrete refutation witnesses for two
   inaccuracies in the paper's prose: the genuine pole of `mellinRadialMero` at `s = -2 ≠ 0`
   (`ormerod_gaussianPi_pole_neg_two`, `not_continuousAt_mellinRadialMero_gaussianPi_neg_two`) and
   the missing `- 1` in the printed exponent `r ^ (n - s)` of `\eqref{eq:identity}`
   (`ormerod_identity_printed_exponent_ne`).

## Main declarations

- `Papers.«arxiv-2305.04251».integral_mul_gaussian_eq_paperFourierPrime`: Gaussian Plancherel
  bridge for Schwartz functions on `EuclideanSpace ℝ (Fin n)`.
- `Papers.«arxiv-2305.04251».ormerod_mellin_fourierPrime_strip`: Theorem `\ref{Th2}` on the open
  vertical strip `0 < s.re < n`.
- `Papers.«arxiv-2305.04251».ormerod_integral_identity_strip`: Repaired `\eqref{eq:identity}` with
  exponent `(n : ℂ) - s - 1` on `0 < s.re < n`.
- `Papers.«arxiv-2305.04251».ormerod_mellin_fourierPrime_mero`: Meromorphic continuation of
  Theorem `\ref{Th2}` (`\eqref{eq:th2}`) away from `s ∈ -2ℕ` and `n - s ∈ -2ℕ`.
- `Papers.«arxiv-2305.04251».ormerod_div_Gamma_half`: Gamma-normalized form of Ormerod's equation.
- `Papers.«arxiv-2305.04251».ormerod_gaussianPi`: Non-vacuity evaluation on `gaussianPi n`.
- `Papers.«arxiv-2305.04251».ormerod_gaussianPi_pole_neg_two` and
  `Papers.«arxiv-2305.04251».not_continuousAt_mellinRadialMero_gaussianPi_neg_two`: Refutation
  witness showing `mellinRadialMero (radialProfileCLM hn (gaussianPi n))` has a pole at `s = -2`.
- `Papers.«arxiv-2305.04251».ormerod_identity_printed_exponent_ne`: Refutation witness showing the
  printed exponent `r ^ (n - s)` in `\eqref{eq:identity}` fails at `n = 2`, `s = 1`,
  `f = gaussianPi 2`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2305_04251

open SchwartzMap

/-! ### Private analytic and measure-theoretic helpers -/

section Helpers

private lemma nontrivial_euclideanSpace_of_pos {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨radialUnitVec n hn, 0, fun h ↦ by
    have h1 := norm_radialUnitVec hn
    rw [h, norm_zero] at h1
    exact zero_ne_one h1⟩⟩

private lemma ae_ne_zero_euclideanSpace {n : ℕ} (hn : 0 < n) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos hn
  rw [ae_iff]
  simp

private lemma ofReal_rpow_cpow {r a : ℝ} (hr : 0 < r) (w : ℂ) :
    ((r ^ a : ℝ) : ℂ) ^ w = (r : ℂ) ^ ((a : ℂ) * w) := by
  have hra : 0 < r ^ a := Real.rpow_pos_of_pos hr a
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hra.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.ofReal_log hra.le, Real.log_rpow hr, ← Complex.ofReal_log hr.le]
  congr 1
  push_cast
  ring

private lemma ofReal_pow_sub_one_mul_cpow {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ((r ^ (n - 1) : ℝ) : ℂ) * (r : ℂ) ^ z = (r : ℂ) ^ (((n : ℂ) - 1) + z) := by
  have hcast : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]
  rw [Complex.ofReal_pow, ← Complex.cpow_natCast, hcast,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr.ne')]

private lemma integral_cpow_mul_exp_neg_div_Ioi {a : ℂ} {r : ℝ} (ha : 0 < a.re) (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-(a + 1)) * Complex.exp (-((r : ℂ) / (t : ℂ))) =
      (1 / (r : ℂ)) ^ a * Complex.Gamma a := by
  rw [← Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hr,
    ← integral_comp_rpow_Ioi (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * Complex.exp (-((r : ℂ) * (t : ℂ))))
      (p := -1) (by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [abs_neg, abs_one, one_mul, Complex.real_smul,
    show (-1 - 1 : ℝ) = (-2 : ℝ) by norm_num,
    Complex.ofReal_cpow ht.le, ofReal_rpow_cpow ht (a - 1),
    ← mul_assoc, ← Complex.cpow_add _ _ ht0]
  have hexp : ((-2 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * (a - 1) = -(a + 1) := by
    push_cast; ring
  rw [hexp, Real.rpow_neg_one, Complex.ofReal_inv, div_eq_mul_inv]

private lemma isOpen_compl_even_neg_nat :
    IsOpen {s : ℂ | ∀ k : ℕ, s ≠ -(2 * k : ℂ)} := by
  rw [Metric.isOpen_iff]
  intro s₀ hs₀
  let M : ℕ := Nat.floor (‖s₀‖ / 2) + 1
  have hM : ‖s₀‖ < 2 * (M : ℝ) := by
    have hlt : ‖s₀‖ / 2 < (M : ℝ) := by
      dsimp only [M]
      push_cast
      exact Nat.lt_floor_add_one (‖s₀‖ / 2)
    linarith
  let r₀ : ℝ := 2 * (M : ℝ) - ‖s₀‖
  have hr₀ : 0 < r₀ := sub_pos.mpr hM
  have hM_ne : (Finset.range M).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let r : ℝ := min r₀ ((Finset.range M).inf' hM_ne fun k ↦ dist s₀ (-(2 * (k : ℂ))))
  have hr_pos : 0 < r := by
    refine lt_min hr₀ ((Finset.lt_inf'_iff hM_ne).mpr fun k _ ↦ ?_)
    exact dist_pos.mpr (hs₀ k)
  refine ⟨r, hr_pos, fun s hs k ↦ ?_⟩
  rw [Metric.mem_ball] at hs
  by_cases hk : k < M
  · have hdist : r ≤ dist s₀ (-(2 * (k : ℂ))) :=
      (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr hk))
    intro heq
    rw [heq, dist_comm] at hs
    exact (hs.trans_le hdist).false
  · have hkM : M ≤ k := Nat.le_of_not_lt hk
    have hle : 2 * (M : ℝ) ≤ 2 * (k : ℝ) := by gcongr
    have hnorm_s : ‖s‖ < 2 * (k : ℝ) := by
      calc ‖s‖ = ‖s₀ + (s - s₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖s₀‖ + ‖s - s₀‖ := norm_add_le _ _
        _ = ‖s₀‖ + dist s s₀ := by rw [dist_eq_norm]
        _ < ‖s₀‖ + r := add_lt_add_right hs _
        _ ≤ ‖s₀‖ + r₀ := add_le_add_right (min_le_left _ _) _
        _ = 2 * (M : ℝ) := by simp [r₀]
        _ ≤ 2 * (k : ℝ) := hle
    intro heq
    rw [heq, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_natCast] at hnorm_s
    exact lt_irrefl _ hnorm_s

private lemma half_ne_neg_nat {z : ℂ} (hz : ∀ k : ℕ, z ≠ -(2 * k : ℂ)) (m : ℕ) :
    z / 2 ≠ -(m : ℂ) := by
  intro hm
  apply hz m
  have h2 := congrArg (· * (2 : ℂ)) hm
  simpa only [div_mul_cancel₀ _ (two_ne_zero : (2 : ℂ) ≠ 0), neg_mul, mul_comm] using h2

end Helpers

/-! ### Gaussian Plancherel bridge -/

section GaussianBridge

/-- Gaussian-subordination Plancherel duality on `EuclideanSpace ℝ (Fin n)`: for any Schwartz
function `f` and any `0 < t`, pairing `f` against `x ↦ exp (-t ‖x‖²)` equals pairing
`paperFourierPrimeSchwartz f` against `(π / t)^(n / 2) exp (-π² ‖κ‖² / t)`. -/
theorem integral_mul_gaussian_eq_paperFourierPrime {n : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {t : ℝ} (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin n), f x * Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2) =
      ∫ κ : EuclideanSpace ℝ (Fin n),
        paperFourierPrimeSchwartz f κ *
          ((Real.pi / (t : ℂ)) ^ ((n : ℂ) / 2) *
            Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ))) := by
  have ht_re : 0 < ((t : ℂ)).re := by simpa using ht
  let g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := SchwartzMap.gaussian ht_re
  have hplanch : ∫ κ, 𝓕⁻ f κ * 𝓕 g κ = ∫ x, f x * 𝓕⁻ (𝓕 g) x :=
    SchwartzMap.integral_fourierInv_mul_eq f (𝓕 g)
  rw [FourierTransform.fourierInv_fourier_eq] at hplanch
  have hlhs : (∫ x : EuclideanSpace ℝ (Fin n), f x * Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2)) =
      ∫ x, f x * g x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [g]
  rw [hlhs, ← hplanch]
  refine integral_congr_ae (Eventually.of_forall fun κ ↦ ?_)
  have hfg : 𝓕 g κ = 𝓕⁻ g (-κ) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
      neg_neg]
  dsimp only
  rw [paperFourierPrimeSchwartz_def, hfg, SchwartzMap.fourierInv_gaussian ht_re (-κ),
    norm_neg, finrank_euclideanSpace_fin]

private lemma integrable_lhs_prod {n : ℕ} (hn : 0 < n)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hf : IsRadial (f : EuclideanSpace ℝ (Fin n) → ℂ))
    {s : ℂ} (hs₀ : 0 < s.re) (hsn : s.re < n) :
    Integrable
      (Function.uncurry fun (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) ↦
        (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
          (f x * Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2)))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hre : 0 < (((n : ℂ) - s) / 2).re := by
    have : (((n : ℂ) - s) / 2).re = ((n : ℝ) - s.re) / 2 := by
      simp [Complex.div_ofNat_re]
    linarith
  have hre_sub : (((n : ℂ) - s) / 2 - 1).re = ((n : ℝ) - s.re) / 2 - 1 := by
    simp [Complex.div_ofNat_re]
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) ↦
        (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
          (f x * Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2)))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have h1 : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (p.2 : ℂ) ^ (((n : ℂ) - s) / 2 - 1) :=
      (Complex.measurable_ofReal.comp measurable_snd).pow_const _
    have h2 : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ f p.1 :=
      f.continuous.measurable.comp measurable_fst
    have h3 : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        Complex.exp (-(p.2 : ℂ) * (‖p.1‖ : ℂ) ^ 2) := by
      refine Complex.continuous_exp.measurable.comp ?_
      have hnorm_m : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (‖p.1‖ : ℂ) :=
        Complex.measurable_ofReal.comp (continuous_norm.measurable.comp measurable_fst)
      exact ((Complex.measurable_ofReal.comp measurable_snd).neg).mul (hnorm_m.pow_const 2)
    exact (h1.mul (h2.mul h3)).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  have hnorm_eq : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 < t →
      ‖(t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) * (f x * Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2))‖ =
        ‖f x‖ * (t ^ (((n : ℝ) - s.re) / 2 - 1) * Real.exp (-(‖x‖ ^ 2 * t))) := by
    intro x t ht
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, hre_sub, Complex.norm_exp]
    have hre_exp : (-(t : ℂ) * (‖x‖ : ℂ) ^ 2).re = -(‖x‖ ^ 2 * t) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [hre_exp]
    ring
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_ne_zero_euclideanSpace hn] with x hx
    have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hdom : IntegrableOn
        (fun t : ℝ ↦ ‖f x‖ * (t ^ (((n : ℝ) - s.re) / 2 - 1) * Real.exp (-(‖x‖ ^ 2 * t))))
        (Ioi 0) :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < ((n : ℝ) - s.re) / 2)
        hnorm_pos).const_mul ‖f x‖
    have hmeas_x : AEStronglyMeasurable
        (fun t : ℝ ↦ (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
          (f x * Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2)))
        (volume.restrict (Ioi 0)) := by
      have hm1 : Measurable fun t : ℝ ↦ (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) :=
        Complex.measurable_ofReal.pow_const _
      have hm2 : Measurable fun t : ℝ ↦ Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2) :=
        Complex.continuous_exp.measurable.comp
          (Complex.measurable_ofReal.neg.mul measurable_const)
      exact (hm1.mul (measurable_const.mul hm2)).aestronglyMeasurable
    refine hdom.mono' hmeas_x ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact (hnorm_eq x t ht).le
  · have hradial : IsRadial (fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖x‖ ^ (s.re - (n : ℝ)) * ‖f x‖) :=
      (isRadial_iff _).mpr fun x y hxy ↦ by
        simp only [hxy, (isRadial_iff _).mp hf x y hxy]
    have hmellin_int : IntegrableOn
        (fun r : ℝ ↦ (r ^ (n - 1) : ℝ) •
          radialProfile hn (fun x : EuclideanSpace ℝ (Fin n) ↦
            ‖x‖ ^ (s.re - (n : ℝ)) * ‖f x‖) r) (Ioi 0) := by
      have hm : IntegrableOn
          (fun r : ℝ ↦ ‖(r : ℂ) ^ (s - 1) • radialProfileCLM hn f r‖) (Ioi 0) :=
        (mellinConvergent_schwartz_of_re_pos (radialProfileCLM hn f) hs₀).norm
      refine hm.congr_fun (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]
      have hnorm_smul : ‖r • radialUnitVec n hn‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, norm_radialUnitVec hn, mul_one]
      simp only [radialProfile_apply, smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr,
        Complex.sub_re, Complex.one_re, hnorm_smul, radialProfileCLM_apply]
      rw [← mul_assoc, ← Real.rpow_natCast r (n - 1), hcast, ← Real.rpow_add hr]
      congr 2
      ring
    have hint_rad : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        Real.Gamma (((n : ℝ) - s.re) / 2) * (‖x‖ ^ (s.re - (n : ℝ)) * ‖f x‖)) :=
      ((integrable_radial_iff hn hradial).mpr hmellin_int).const_mul _
    refine hint_rad.congr ?_
    filter_upwards [ae_ne_zero_euclideanSpace hn] with x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx
    have hcongr : ∫ t in Ioi (0 : ℝ),
        ‖(t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) * (f x * Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2))‖ =
        ‖f x‖ * ∫ t in Ioi (0 : ℝ),
          t ^ (((n : ℝ) - s.re) / 2 - 1) * Real.exp (-(‖x‖ ^ 2 * t)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ hnorm_eq x t ht
    simp only [Function.uncurry_apply_pair]
    rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < ((n : ℝ) - s.re) / 2)
      hnorm_pos]
    have hpow : (1 / ‖x‖ ^ 2) ^ (((n : ℝ) - s.re) / 2) = ‖x‖ ^ (s.re - (n : ℝ)) := by
      rw [one_div, Real.inv_rpow hnorm_pos.le, ← Real.rpow_neg hnorm_pos.le,
        ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hnx.le]
      congr 1
      push_cast
      ring
    rw [hpow]
    ring

private lemma integrable_rhs_prod {n : ℕ} (hn : 0 < n)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hf : IsRadial (f : EuclideanSpace ℝ (Fin n) → ℂ))
    {s : ℂ} (hs₀ : 0 < s.re) (hsn : s.re < n) :
    Integrable
      (Function.uncurry fun (κ : EuclideanSpace ℝ (Fin n)) (t : ℝ) ↦
        (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
          (paperFourierPrimeSchwartz f κ *
            ((Real.pi / (t : ℂ)) ^ ((n : ℂ) / 2) *
              Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ)))))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun (κ : EuclideanSpace ℝ (Fin n)) (t : ℝ) ↦
        (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
          (paperFourierPrimeSchwartz f κ *
            ((Real.pi / (t : ℂ)) ^ ((n : ℂ) / 2) *
              Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ)))))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have h1 : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (p.2 : ℂ) ^ (((n : ℂ) - s) / 2 - 1) :=
      (Complex.measurable_ofReal.comp measurable_snd).pow_const _
    have h2 : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        paperFourierPrimeSchwartz f p.1 :=
      (paperFourierPrimeSchwartz f).continuous.measurable.comp measurable_fst
    have h3 : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ((Real.pi : ℂ) / (p.2 : ℂ)) ^ ((n : ℂ) / 2) :=
      (measurable_const.div (Complex.measurable_ofReal.comp measurable_snd)).pow_const _
    have h4 : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖p.1‖ : ℂ) ^ 2 / (p.2 : ℂ)) := by
      refine Complex.continuous_exp.measurable.comp ?_
      exact (measurable_const.mul
        ((Complex.measurable_ofReal.comp (continuous_norm.measurable.comp measurable_fst)).pow_const
          2)).div (Complex.measurable_ofReal.comp measurable_snd)
    exact (h1.mul (h2.mul (h3.mul h4))).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  have hnorm_eq : ∀ (κ : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 < t →
      ‖(t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
          (paperFourierPrimeSchwartz f κ *
            ((Real.pi / (t : ℂ)) ^ ((n : ℂ) / 2) *
              Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ))))‖ =
        (Real.pi ^ ((n : ℝ) / 2) * ‖paperFourierPrimeSchwartz f κ‖) *
          (t ^ (-(s.re / 2 + 1)) * Real.exp (-(Real.pi ^ 2 * ‖κ‖ ^ 2 / t))) := by
    intro κ t ht
    have hdiv_pos : 0 < Real.pi / t := div_pos Real.pi_pos ht
    have hdiv_eq : (Real.pi : ℂ) / (t : ℂ) = ((Real.pi / t : ℝ) : ℂ) := by push_cast; rfl
    have hre1 : (((n : ℂ) - s) / 2 - 1).re = ((n : ℝ) - s.re) / 2 - 1 := by
      simp [Complex.div_ofNat_re]
    have hre2 : ((n : ℂ) / 2).re = (n : ℝ) / 2 := by simp [Complex.div_ofNat_re]
    have hre_exp : (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ)).re =
        -(Real.pi ^ 2 * ‖κ‖ ^ 2 / t) := by
      have : -(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ) =
          ((-(Real.pi ^ 2 * ‖κ‖ ^ 2 / t) : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, hre1,
      hdiv_eq, Complex.norm_cpow_eq_rpow_re_of_pos hdiv_pos, hre2, Complex.norm_exp, hre_exp,
      Real.div_rpow Real.pi_pos.le ht.le]
    have ht_combine : t ^ (((n : ℝ) - s.re) / 2 - 1) / t ^ ((n : ℝ) / 2) =
        t ^ (-(s.re / 2 + 1)) := by
      rw [← Real.rpow_sub ht]
      congr 1
      ring
    calc t ^ (((n : ℝ) - s.re) / 2 - 1) *
          (‖paperFourierPrimeSchwartz f κ‖ *
            (Real.pi ^ ((n : ℝ) / 2) / t ^ ((n : ℝ) / 2) *
              Real.exp (-(Real.pi ^ 2 * ‖κ‖ ^ 2 / t))))
        = (Real.pi ^ ((n : ℝ) / 2) * ‖paperFourierPrimeSchwartz f κ‖) *
            ((t ^ (((n : ℝ) - s.re) / 2 - 1) / t ^ ((n : ℝ) / 2)) *
              Real.exp (-(Real.pi ^ 2 * ‖κ‖ ^ 2 / t))) := by ring
      _ = _ := by rw [ht_combine]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_ne_zero_euclideanSpace hn] with κ hκ
    have hr_pos : 0 < Real.pi ^ 2 * ‖κ‖ ^ 2 :=
      mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos (norm_pos_iff.mpr hκ))
    have hdom : IntegrableOn
        (fun t : ℝ ↦ (Real.pi ^ ((n : ℝ) / 2) * ‖paperFourierPrimeSchwartz f κ‖) *
          (t ^ (-(s.re / 2 + 1)) * Real.exp (-(Real.pi ^ 2 * ‖κ‖ ^ 2 / t))))
        (Ioi 0) :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi (by linarith : 0 < s.re / 2) hr_pos).const_mul
        _
    have hmeas_κ : AEStronglyMeasurable
        (fun t : ℝ ↦ (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
          (paperFourierPrimeSchwartz f κ *
            ((Real.pi / (t : ℂ)) ^ ((n : ℂ) / 2) *
              Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ)))))
        (volume.restrict (Ioi 0)) := by
      have hm1 : Measurable fun t : ℝ ↦ (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) :=
        Complex.measurable_ofReal.pow_const _
      have hm2 : Measurable fun t : ℝ ↦ ((Real.pi : ℂ) / (t : ℂ)) ^ ((n : ℂ) / 2) :=
        (measurable_const.div Complex.measurable_ofReal).pow_const _
      have hm3 : Measurable fun t : ℝ ↦
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ)) :=
        Complex.continuous_exp.measurable.comp (measurable_const.div Complex.measurable_ofReal)
      exact (hm1.mul (measurable_const.mul (hm2.mul hm3))).aestronglyMeasurable
    refine hdom.mono' hmeas_κ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact (hnorm_eq κ t ht).le
  · have hrad_fp : IsRadial (paperFourierPrimeSchwartz f : EuclideanSpace ℝ (Fin n) → ℂ) := by
      rw [coe_paperFourierPrimeSchwartz]
      exact hf.paperFourierPrime
    have hradial : IsRadial (fun κ : EuclideanSpace ℝ (Fin n) ↦
        ‖κ‖ ^ (-s.re) * ‖paperFourierPrimeSchwartz f κ‖) :=
      (isRadial_iff _).mpr fun κ₁ κ₂ hκ ↦ by
        simp only [hκ, (isRadial_iff _).mp hrad_fp κ₁ κ₂ hκ]
    have hns_re : 0 < ((n : ℂ) - s).re := by simp [hsn]
    have hmellin_int : IntegrableOn
        (fun r : ℝ ↦ (r ^ (n - 1) : ℝ) •
          radialProfile hn (fun κ : EuclideanSpace ℝ (Fin n) ↦
            ‖κ‖ ^ (-s.re) * ‖paperFourierPrimeSchwartz f κ‖) r) (Ioi 0) := by
      have hm : IntegrableOn
          (fun r : ℝ ↦ ‖(r : ℂ) ^ (((n : ℂ) - s) - 1) •
            radialProfileCLM hn (paperFourierPrimeSchwartz f) r‖) (Ioi 0) :=
        (mellinConvergent_schwartz_of_re_pos
          (radialProfileCLM hn (paperFourierPrimeSchwartz f)) hns_re).norm
      refine hm.congr_fun (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]
      have hnorm_smul : ‖r • radialUnitVec n hn‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, norm_radialUnitVec hn, mul_one]
      simp only [radialProfile_apply, smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr,
        Complex.sub_re, Complex.natCast_re, Complex.one_re, hnorm_smul, radialProfileCLM_apply]
      rw [← mul_assoc, ← Real.rpow_natCast r (n - 1), hcast, ← Real.rpow_add hr]
      congr 2
      ring
    have hint_rad : Integrable (fun κ : EuclideanSpace ℝ (Fin n) ↦
        (Real.pi ^ ((n : ℝ) / 2 - s.re) * Real.Gamma (s.re / 2)) *
          (‖κ‖ ^ (-s.re) * ‖paperFourierPrimeSchwartz f κ‖)) :=
      ((integrable_radial_iff hn hradial).mpr hmellin_int).const_mul _
    refine hint_rad.congr ?_
    filter_upwards [ae_ne_zero_euclideanSpace hn] with κ hκ
    have hnκ : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
    have hr_pos : 0 < Real.pi ^ 2 * ‖κ‖ ^ 2 :=
      mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hnκ)
    have hcongr : ∫ t in Ioi (0 : ℝ),
        ‖(t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
            (paperFourierPrimeSchwartz f κ *
              ((Real.pi / (t : ℂ)) ^ ((n : ℂ) / 2) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ))))‖ =
        (Real.pi ^ ((n : ℝ) / 2) * ‖paperFourierPrimeSchwartz f κ‖) *
          ∫ t in Ioi (0 : ℝ), t ^ (-(s.re / 2 + 1)) * Real.exp (-(Real.pi ^ 2 * ‖κ‖ ^ 2 / t)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ hnorm_eq κ t ht
    simp only [Function.uncurry_apply_pair]
    rw [hcongr, TauCeti.integral_rpow_mul_exp_neg_div_Ioi (by linarith : 0 < s.re / 2) hr_pos]
    have hpow : (1 / (Real.pi ^ 2 * ‖κ‖ ^ 2)) ^ (s.re / 2) =
        Real.pi ^ (-s.re) * ‖κ‖ ^ (-s.re) := by
      rw [one_div, Real.inv_rpow hr_pos.le, Real.mul_rpow (sq_nonneg Real.pi) (sq_nonneg ‖κ‖),
        mul_inv, ← Real.rpow_neg (sq_nonneg Real.pi), ← Real.rpow_neg (sq_nonneg ‖κ‖),
        ← Real.rpow_natCast Real.pi 2, ← Real.rpow_natCast ‖κ‖ 2,
        ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_mul hnκ.le]
      congr 2 <;> (push_cast; ring)
    rw [hpow]
    have hpi_comb : Real.pi ^ ((n : ℝ) / 2) * Real.pi ^ (-s.re) =
        Real.pi ^ ((n : ℝ) / 2 - s.re) := by
      rw [← Real.rpow_add Real.pi_pos, sub_eq_add_neg]
    rw [← hpi_comb]
    ring

end GaussianBridge

/-! ### Theorem `\ref{Th2}` (Ormerod, 1979) on the vertical strip `0 < s.re < n` -/

section StripTheorem

/-- **Theorem `\ref{Th2}` (Ormerod, 1979)** on the open vertical strip `0 < s.re < n`: for a
radial Schwartz function `f` on `EuclideanSpace ℝ (Fin n)` (`0 < n`),
`mellin (radialProfile hn f) s` equals `π^(n/2 - s) * (Γ(s/2) / Γ((n-s)/2))` times
`mellin (radialProfile hn (paperFourierPrimeSchwartz f)) (n - s)`. -/
theorem ormerod_mellin_fourierPrime_strip {n : ℕ} (hn : 0 < n)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hf : IsRadial (f : EuclideanSpace ℝ (Fin n) → ℂ))
    {s : ℂ} (hs₀ : 0 < s.re) (hsn : s.re < n) :
    mellin (radialProfile hn (f : EuclideanSpace ℝ (Fin n) → ℂ)) s =
      (Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) *
        (Complex.Gamma (s / 2) / Complex.Gamma (((n : ℂ) - s) / 2)) *
        mellin (radialProfile hn (paperFourierPrimeSchwartz f :
          EuclideanSpace ℝ (Fin n) → ℂ)) ((n : ℂ) - s) := by
  have hs2_re : 0 < (s / 2).re := by
    have : (s / 2).re = s.re / 2 := by simp [Complex.div_ofNat_re]
    linarith
  have hns2_re : 0 < (((n : ℂ) - s) / 2).re := by
    have : (((n : ℂ) - s) / 2).re = ((n : ℝ) - s.re) / 2 := by simp [Complex.div_ofNat_re]
    linarith
  -- Step 1: Equate the two double integrals in `t`-outer order via Gaussian Plancherel duality.
  have hdouble_eq :
      (∫ x : EuclideanSpace ℝ (Fin n), ∫ t in Ioi (0 : ℝ),
          (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
            (f x * Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2))) =
      ∫ κ : EuclideanSpace ℝ (Fin n), ∫ t in Ioi (0 : ℝ),
        (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
          (paperFourierPrimeSchwartz f κ *
            ((Real.pi / (t : ℂ)) ^ ((n : ℂ) / 2) *
              Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ)))) := by
    rw [integral_integral_swap (integrable_lhs_prod hn f hf hs₀ hsn),
      integral_integral_swap (integrable_rhs_prod hn f hf hs₀ hsn)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [integral_const_mul, integral_const_mul, integral_mul_gaussian_eq_paperFourierPrime f ht]
  -- Step 2: Evaluate the LHS double integral in `x`-outer order.
  have hlhs_eval :
      (∫ x : EuclideanSpace ℝ (Fin n), ∫ t in Ioi (0 : ℝ),
          (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
            (f x * Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2))) =
      Complex.Gamma (((n : ℂ) - s) / 2) * (sphereArea n : ℂ) *
        mellin (radialProfile hn (f : EuclideanSpace ℝ (Fin n) → ℂ)) s := by
    have hinner :
        (∫ x : EuclideanSpace ℝ (Fin n), ∫ t in Ioi (0 : ℝ),
            (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
              (f x * Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2))) =
        Complex.Gamma (((n : ℂ) - s) / 2) *
          ∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ : ℂ) ^ (s - (n : ℂ)) * f x := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_ne_zero_euclideanSpace hn] with x hx
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx
      have hrew : (∫ t in Ioi (0 : ℝ),
            (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
              (f x * Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2))) =
          f x * ∫ t in Ioi (0 : ℝ),
            (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
              Complex.exp (-(((‖x‖ ^ 2 : ℝ) : ℂ) * (t : ℂ))) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        push_cast
        ring_nf
      rw [hrew, Complex.integral_cpow_mul_exp_neg_mul_Ioi hns2_re hnorm_pos]
      have hpow : (1 / ((‖x‖ ^ 2 : ℝ) : ℂ)) ^ (((n : ℂ) - s) / 2) =
          (‖x‖ : ℂ) ^ (s - (n : ℂ)) := by
        have hinv : (1 / ((‖x‖ ^ 2 : ℝ) : ℂ)) = ((‖x‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by
          rw [Real.rpow_neg hnx.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, one_div, Complex.ofReal_inv]
        rw [hinv, ofReal_rpow_cpow hnx]
        congr 1
        push_cast
        ring
      rw [hpow]
      ring
    rw [hinner]
    have hrad_lhs : IsRadial (fun x : EuclideanSpace ℝ (Fin n) ↦
        (‖x‖ : ℂ) ^ (s - (n : ℂ)) * f x) :=
      (isRadial_iff _).mpr fun x y hxy ↦ by
        simp only [hxy, (isRadial_iff _).mp hf x y hxy]
    rw [integral_radial_eq_sphereArea_mul hn hrad_lhs, Complex.real_smul, ← mul_assoc]
    congr 1
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hnorm_smul : ‖r • radialUnitVec n hn‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_radialUnitVec hn, mul_one]
    simp only [radialProfile_apply, hnorm_smul, Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc, ofReal_pow_sub_one_mul_cpow hn hr]
    congr 2
    ring
  -- Step 3: Evaluate the RHS double integral in `κ`-outer order.
  have hrhs_eval :
      (∫ κ : EuclideanSpace ℝ (Fin n), ∫ t in Ioi (0 : ℝ),
          (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
            (paperFourierPrimeSchwartz f κ *
              ((Real.pi / (t : ℂ)) ^ ((n : ℂ) / 2) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ))))) =
      (Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) * Complex.Gamma (s / 2) * (sphereArea n : ℂ) *
        mellin (radialProfile hn (paperFourierPrimeSchwartz f :
          EuclideanSpace ℝ (Fin n) → ℂ)) ((n : ℂ) - s) := by
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hinner :
        (∫ κ : EuclideanSpace ℝ (Fin n), ∫ t in Ioi (0 : ℝ),
            (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
              (paperFourierPrimeSchwartz f κ *
                ((Real.pi / (t : ℂ)) ^ ((n : ℂ) / 2) *
                  Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ))))) =
        ((Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) * Complex.Gamma (s / 2)) *
          ∫ κ : EuclideanSpace ℝ (Fin n),
            (‖κ‖ : ℂ) ^ (-s) * paperFourierPrimeSchwartz f κ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_ne_zero_euclideanSpace hn] with κ hκ
      have hnκ : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
      have hr_pos : 0 < Real.pi ^ 2 * ‖κ‖ ^ 2 :=
        mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hnκ)
      have hrew : (∫ t in Ioi (0 : ℝ),
            (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
              (paperFourierPrimeSchwartz f κ *
                ((Real.pi / (t : ℂ)) ^ ((n : ℂ) / 2) *
                  Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ))))) =
          ((Real.pi : ℂ) ^ ((n : ℂ) / 2) * paperFourierPrimeSchwartz f κ) *
            ∫ t in Ioi (0 : ℝ),
              (t : ℂ) ^ (-(s / 2 + 1)) *
                Complex.exp (-(((Real.pi ^ 2 * ‖κ‖ ^ 2 : ℝ) : ℂ) / (t : ℂ))) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        have hpi_t : ((Real.pi : ℂ) / (t : ℂ)) ^ ((n : ℂ) / 2) =
            (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (t : ℂ) ^ (-((n : ℂ) / 2)) := by
          have hdiv : (Real.pi : ℂ) / (t : ℂ) = ((Real.pi : ℝ) : ℂ) * ((t ^ (-1 : ℝ) : ℝ) : ℂ) := by
            rw [Real.rpow_neg_one, Complex.ofReal_inv, div_eq_mul_inv]
          rw [hdiv, Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le (Real.rpow_nonneg ht.le _),
            ofReal_rpow_cpow ht]
          congr 2
          push_cast
          ring
        have ht_comb : (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) * (t : ℂ) ^ (-((n : ℂ) / 2)) =
            (t : ℂ) ^ (-(s / 2 + 1)) := by
          rw [← Complex.cpow_add _ _ ht0]
          congr 1
          ring
        have hexp_eq : -(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ) =
            -(((Real.pi ^ 2 * ‖κ‖ ^ 2 : ℝ) : ℂ) / (t : ℂ)) := by
          push_cast
          ring
        rw [hpi_t, hexp_eq]
        calc (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
              (paperFourierPrimeSchwartz f κ *
                ((Real.pi : ℂ) ^ ((n : ℂ) / 2) * (t : ℂ) ^ (-((n : ℂ) / 2)) *
                  Complex.exp (-(((Real.pi ^ 2 * ‖κ‖ ^ 2 : ℝ) : ℂ) / (t : ℂ)))))
            = ((Real.pi : ℂ) ^ ((n : ℂ) / 2) * paperFourierPrimeSchwartz f κ) *
                (((t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) * (t : ℂ) ^ (-((n : ℂ) / 2))) *
                  Complex.exp (-(((Real.pi ^ 2 * ‖κ‖ ^ 2 : ℝ) : ℂ) / (t : ℂ)))) := by ring
          _ = _ := by rw [ht_comb]
      rw [hrew, integral_cpow_mul_exp_neg_div_Ioi hs2_re hr_pos]
      have hpow : (1 / ((Real.pi ^ 2 * ‖κ‖ ^ 2 : ℝ) : ℂ)) ^ (s / 2) =
          (Real.pi : ℂ) ^ (-s) * (‖κ‖ : ℂ) ^ (-s) := by
        have hinv : (1 / ((Real.pi ^ 2 * ‖κ‖ ^ 2 : ℝ) : ℂ)) =
            ((Real.pi ^ (-2 : ℝ) : ℝ) : ℂ) * ((‖κ‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by
          rw [Real.rpow_neg Real.pi_pos.le, Real.rpow_neg hnκ.le,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
          push_cast
          field_simp
        rw [hinv, Complex.mul_cpow_ofReal_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
            (Real.rpow_nonneg hnκ.le _), ofReal_rpow_cpow Real.pi_pos, ofReal_rpow_cpow hnκ]
        congr 2 <;> (push_cast; ring)
      rw [hpow]
      have hpi_comb : (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (Real.pi : ℂ) ^ (-s) =
          (Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) := by
        rw [← Complex.cpow_add _ _ hpi0, sub_eq_add_neg]
      calc ((Real.pi : ℂ) ^ ((n : ℂ) / 2) * paperFourierPrimeSchwartz f κ) *
            ((Real.pi : ℂ) ^ (-s) * (‖κ‖ : ℂ) ^ (-s) * Complex.Gamma (s / 2))
          = (((Real.pi : ℂ) ^ ((n : ℂ) / 2) * (Real.pi : ℂ) ^ (-s)) * Complex.Gamma (s / 2)) *
              ((‖κ‖ : ℂ) ^ (-s) * paperFourierPrimeSchwartz f κ) := by ring
        _ = _ := by rw [hpi_comb]
    rw [hinner]
    have hrad_fp : IsRadial (paperFourierPrimeSchwartz f : EuclideanSpace ℝ (Fin n) → ℂ) := by
      rw [coe_paperFourierPrimeSchwartz]
      exact hf.paperFourierPrime
    have hrad_rhs : IsRadial (fun κ : EuclideanSpace ℝ (Fin n) ↦
        (‖κ‖ : ℂ) ^ (-s) * paperFourierPrimeSchwartz f κ) :=
      (isRadial_iff _).mpr fun κ₁ κ₂ hκ ↦ by
        simp only [hκ, (isRadial_iff _).mp hrad_fp κ₁ κ₂ hκ]
    rw [integral_radial_eq_sphereArea_mul hn hrad_rhs, Complex.real_smul, ← mul_assoc]
    congr 1
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hnorm_smul : ‖r • radialUnitVec n hn‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_radialUnitVec hn, mul_one]
    simp only [radialProfile_apply, hnorm_smul, Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc, ofReal_pow_sub_one_mul_cpow hn hr]
    congr 2
    ring
  -- Step 4: Cancel `sphereArea n ≠ 0` and divide by `Γ((n - s) / 2) ≠ 0`.
  rw [hlhs_eval, hrhs_eval] at hdouble_eq
  have hS : (sphereArea n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sphereArea_pos hn).ne'
  have hG : Complex.Gamma (((n : ℂ) - s) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hns2_re
  have hmul_ne : Complex.Gamma (((n : ℂ) - s) / 2) * (sphereArea n : ℂ) ≠ 0 :=
    mul_ne_zero hG hS
  have hdiv : mellin (radialProfile hn (f : EuclideanSpace ℝ (Fin n) → ℂ)) s =
      ((Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) * Complex.Gamma (s / 2) * (sphereArea n : ℂ) *
        mellin (radialProfile hn (paperFourierPrimeSchwartz f :
          EuclideanSpace ℝ (Fin n) → ℂ)) ((n : ℂ) - s)) /
      (Complex.Gamma (((n : ℂ) - s) / 2) * (sphereArea n : ℂ)) :=
    eq_div_of_mul_eq hmul_ne (by linear_combination hdouble_eq)
  rw [hdiv]
  field_simp [hS, hG]

/-- Repaired integral form of `\eqref{eq:identity}` on `0 < s.re < n`: the printed exponent
`r ^ (n - s)` on the right-hand side of `\eqref{eq:identity}` is corrected to `r ^ (n - s - 1)`. -/
theorem ormerod_integral_identity_strip {n : ℕ} (hn : 0 < n)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hf : IsRadial (f : EuclideanSpace ℝ (Fin n) → ℂ))
    {s : ℂ} (hs₀ : 0 < s.re) (hsn : s.re < n) :
    ∫ r in Set.Ioi (0 : ℝ),
        (r : ℂ) ^ (s - 1) * radialProfile hn (f : EuclideanSpace ℝ (Fin n) → ℂ) r =
      (Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) *
        (Complex.Gamma (s / 2) / Complex.Gamma (((n : ℂ) - s) / 2)) *
        ∫ r in Set.Ioi (0 : ℝ),
          (r : ℂ) ^ ((n : ℂ) - s - 1) *
            radialProfile hn (paperFourierPrimeSchwartz f : EuclideanSpace ℝ (Fin n) → ℂ) r := by
  simpa only [mellin, smul_eq_mul] using ormerod_mellin_fourierPrime_strip hn f hf hs₀ hsn

end StripTheorem

/-! ### Meromorphic continuation of Theorem `\ref{Th2}` (`\eqref{eq:th2}`) -/

section MeromorphicTheorem

/-- **Theorem `\ref{Th2}` (Ormerod, 1979)** (`\eqref{eq:th2}`), meromorphically continued to all
`s : ℂ` avoiding the nonpositive even integers `s = -2k` and `n - s = -2k`. -/
theorem ormerod_mellin_fourierPrime_mero {n : ℕ} (hn : 0 < n)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hf : IsRadial (f : EuclideanSpace ℝ (Fin n) → ℂ))
    {s : ℂ} (hs_left : ∀ k : ℕ, s ≠ -(2 * k : ℂ))
    (hs_right : ∀ k : ℕ, (n : ℂ) - s ≠ -(2 * k : ℂ)) :
    mellinRadialMero (radialProfileCLM hn f) s =
      (Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) *
        (Complex.Gamma (s / 2) / Complex.Gamma (((n : ℂ) - s) / 2)) *
        mellinRadialMero (radialProfileCLM hn (paperFourierPrimeSchwartz f)) ((n : ℂ) - s) := by
  let U₀ : Set ℂ := {z : ℂ | ∀ k : ℕ, z ≠ -(2 * k : ℂ)}
  let U : Set ℂ := {z : ℂ | (∀ k : ℕ, z ≠ -(2 * k : ℂ)) ∧ (∀ k : ℕ, (n : ℂ) - z ≠ -(2 * k : ℂ))}
  let lhs : ℂ → ℂ := mellinRadialMero (radialProfileCLM hn f)
  let rhs : ℂ → ℂ := fun z ↦
    (Real.pi : ℂ) ^ ((n : ℂ) / 2 - z) *
      (Complex.Gamma (z / 2) / Complex.Gamma (((n : ℂ) - z) / 2)) *
      mellinRadialMero (radialProfileCLM hn (paperFourierPrimeSchwartz f)) ((n : ℂ) - z)
  have hU₀_open : IsOpen U₀ := isOpen_compl_even_neg_nat
  have hU_open : IsOpen U :=
    hU₀_open.inter (hU₀_open.preimage (continuous_const.sub continuous_id))
  have hlhs_an : AnalyticOnNhd ℂ lhs U :=
    (analyticOnNhd_mellinRadialMero_of_even
      (radialProfileCLM_even hn hf)).mono fun _ hz ↦ hz.1
  have hrhs_an : AnalyticOnNhd ℂ rhs U := by
    have hrad_fp : IsRadial (paperFourierPrimeSchwartz f : EuclideanSpace ℝ (Fin n) → ℂ) := by
      rw [coe_paperFourierPrimeSchwartz]
      exact hf.paperFourierPrime
    have hG_an_U₀ : AnalyticOnNhd ℂ (fun w : ℂ ↦ Complex.Gamma (w / 2)) U₀ := by
      have hG_diff : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.Gamma (w / 2)) U₀ := fun w hw ↦
        ((Complex.differentiableAt_Gamma (w / 2) (half_ne_neg_nat hw)).comp w
          (differentiableAt_id.div_const 2)).differentiableWithinAt
      exact hG_diff.analyticOnNhd hU₀_open
    have hm_fp_an : AnalyticOnNhd ℂ
        (mellinRadialMero (radialProfileCLM hn (paperFourierPrimeSchwartz f))) U₀ :=
      analyticOnNhd_mellinRadialMero_of_even (radialProfileCLM_even hn hrad_fp)
    have hsub_an : ∀ z : ℂ, AnalyticAt ℂ (fun w : ℂ ↦ (n : ℂ) - w) z := fun z ↦
      analyticAt_const.sub analyticAt_id
    intro z hz
    have hpi_an : AnalyticAt ℂ (fun w : ℂ ↦ (Real.pi : ℂ) ^ ((n : ℂ) / 2 - w)) z := by
      have hdiff : Differentiable ℂ (fun w : ℂ ↦ (Real.pi : ℂ) ^ ((n : ℂ) / 2 - w)) := fun w ↦
        (differentiableAt_const _ |>.sub differentiableAt_id).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      exact (hdiff.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)
    have hG_num : AnalyticAt ℂ (fun w : ℂ ↦ Complex.Gamma (w / 2)) z := hG_an_U₀ z hz.1
    have hG_den : AnalyticAt ℂ (fun w : ℂ ↦ Complex.Gamma (((n : ℂ) - w) / 2)) z :=
      (hG_an_U₀ ((n : ℂ) - z) hz.2).comp (hsub_an z)
    have hG_den_ne : Complex.Gamma (((n : ℂ) - z) / 2) ≠ 0 :=
      Complex.Gamma_ne_zero (half_ne_neg_nat hz.2)
    have hm_comp : AnalyticAt ℂ
        (fun w : ℂ ↦ mellinRadialMero (radialProfileCLM hn (paperFourierPrimeSchwartz f))
          ((n : ℂ) - w)) z :=
      (hm_fp_an ((n : ℂ) - z) hz.2).comp (hsub_an z)
    exact (hpi_an.mul (hG_num.div hG_den hG_den_ne)).mul hm_comp
  have hU_pre : IsPreconnected U := by
    have hcompl : U =
        ((Set.range fun k : ℕ ↦ -(2 * (k : ℂ))) ∪
          (Set.range fun k : ℕ ↦ (n : ℂ) + 2 * (k : ℂ)))ᶜ := by
      ext z
      simp only [U, mem_ofPred_eq, mem_compl_iff, mem_union, mem_range, not_or, not_exists]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun k hk ↦ h1 k hk.symm, fun k hk ↦ h2 k (by linear_combination hk)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun k hk ↦ h1 k hk.symm, fun k hk ↦ h2 k (by linear_combination hk)⟩⟩
    rw [hcompl]
    have hcnt : ((Set.range fun k : ℕ ↦ -(2 * (k : ℂ))) ∪
        (Set.range fun k : ℕ ↦ (n : ℂ) + 2 * (k : ℂ))).Countable :=
      (Set.countable_range _).union (Set.countable_range _)
    exact (hcnt.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  let z₀ : ℂ := (1 / 2 : ℂ)
  have hz₀_re : z₀.re = 1 / 2 := by simp [z₀]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hz₀_strip : 0 < z₀.re ∧ z₀.re < (n : ℝ) := ⟨by linarith, by linarith⟩
  have hz₀_mem : z₀ ∈ U := by
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hre := congrArg Complex.re hk
      simp only [hz₀_re, Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
        Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    · have hre := congrArg Complex.re hk
      simp only [Complex.sub_re, Complex.natCast_re, hz₀_re, Complex.neg_re, Complex.mul_re,
        Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
  have hev : lhs =ᶠ[𝓝 z₀] rhs := by
    have hS_open : IsOpen {z : ℂ | 0 < z.re ∧ z.re < (n : ℝ)} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    filter_upwards [hS_open.mem_nhds hz₀_strip] with z ⟨hz0, hzn⟩
    have hnz_pos : 0 < ((n : ℂ) - z).re := by simp [hzn]
    dsimp only [lhs, rhs]
    rw [mellinRadialMero_eq_mellin _ hz0, mellinRadialMero_eq_mellin _ hnz_pos,
      coe_radialProfileCLM, coe_radialProfileCLM]
    exact ormerod_mellin_fourierPrime_strip hn f hf hz0 hzn
  exact hlhs_an.eqOn_of_preconnected_of_eventuallyEq hrhs_an hU_pre hz₀_mem hev ⟨hs_left, hs_right⟩

/-- Gamma-normalized form of Ormerod's functional equation: dividing
`ormerod_mellin_fourierPrime_mero` by `Γ(s / 2)` yields the symmetric ratio identity away from
`s ∈ -2ℕ` and `n - s ∈ -2ℕ`. -/
theorem ormerod_div_Gamma_half {n : ℕ} (hn : 0 < n)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hf : IsRadial (f : EuclideanSpace ℝ (Fin n) → ℂ))
    {s : ℂ} (hs_left : ∀ k : ℕ, s ≠ -(2 * k : ℂ))
    (hs_right : ∀ k : ℕ, (n : ℂ) - s ≠ -(2 * k : ℂ)) :
    mellinRadialMero (radialProfileCLM hn f) s / Complex.Gamma (s / 2) =
      (Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) *
        (mellinRadialMero (radialProfileCLM hn (paperFourierPrimeSchwartz f)) ((n : ℂ) - s) /
          Complex.Gamma (((n : ℂ) - s) / 2)) := by
  have hGs : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero (half_ne_neg_nat hs_left)
  have hGns : Complex.Gamma (((n : ℂ) - s) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero (half_ne_neg_nat hs_right)
  rw [ormerod_mellin_fourierPrime_mero hn f hf hs_left hs_right]
  field_simp [hGs, hGns]

end MeromorphicTheorem

/-! ### Gaussian non-vacuity verification and refutation witnesses -/

section VerificationAndRefutations

/-- Non-vacuity verification of Theorem `\ref{Th2}` on the canonical radial Gaussian
`gaussianPi n`: on `0 < s.re < n`, Ormerod's identity holds and both sides evaluate explicitly to
`(1 / 2) * π ^ (-s / 2) * Γ(s / 2)`. -/
theorem ormerod_gaussianPi {n : ℕ} (hn : 0 < n) {s : ℂ} (hs₀ : 0 < s.re) (hsn : s.re < n) :
    mellin (radialProfile hn (gaussianPi n : EuclideanSpace ℝ (Fin n) → ℂ)) s =
      (Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) *
        (Complex.Gamma (s / 2) / Complex.Gamma (((n : ℂ) - s) / 2)) *
        mellin (radialProfile hn (paperFourierPrimeSchwartz (gaussianPi n) :
          EuclideanSpace ℝ (Fin n) → ℂ)) ((n : ℂ) - s) ∧
    mellin (radialProfile hn (gaussianPi n : EuclideanSpace ℝ (Fin n) → ℂ)) s =
      (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) :=
  ⟨ormerod_mellin_fourierPrime_strip hn (gaussianPi n) (isRadial_gaussianPi n) hs₀ hsn,
    mellin_radialProfile_gaussianPi hn hs₀⟩

/-- Refutation witness for the prose claim in Theorem `\ref{Th2}` that `\mathcal{M} f(s)` has an
analytic continuation valid for all `s ≠ 0`: for `f = gaussianPi n` (`0 < n`), the meromorphic
continuation `mellinRadialMero (radialProfileCLM hn (gaussianPi n))` has a genuine pole at
`s = -2 ≠ 0`, with norm tending to `∞` along `𝓝[≠] (-2)`. -/
theorem ormerod_gaussianPi_pole_neg_two {n : ℕ} (hn : 0 < n) :
    Tendsto (fun s : ℂ ↦ ‖mellinRadialMero (radialProfileCLM hn (gaussianPi n)) s‖)
      (𝓝[≠] (-2 : ℂ)) atTop := by
  let F : ℂ → ℂ := mellinRadialMero (radialProfileCLM hn (gaussianPi n))
  -- Punctured ball of radius `1` around `-2` avoids all nonpositive even integers `-(2k)`.
  have hball_mem : Metric.ball (-2 : ℂ) 1 \ {(-2 : ℂ)} ∈ 𝓝[≠] (-2 : ℂ) :=
    inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (-2 : ℂ) zero_lt_one)) self_mem_nhdsWithin
  have h_avoid : ∀ s ∈ Metric.ball (-2 : ℂ) 1 \ {(-2 : ℂ)}, ∀ k : ℕ, s ≠ -(2 * k : ℂ) := by
    intro s ⟨hs_ball, hs_ne⟩ k hk
    rw [Metric.mem_ball, dist_eq_norm] at hs_ball
    rw [hk] at hs_ball hs_ne
    have hnorm_ge : ‖-(2 * (k : ℂ)) - (-2 : ℂ)‖ = |(2 : ℝ) - 2 * (k : ℝ)| := by
      have heq : -(2 * (k : ℂ)) - (-2 : ℂ) = (((2 : ℝ) - 2 * (k : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_ge] at hs_ball
    rcases eq_or_ne k 1 with rfl | hk1
    · exact hs_ne (by norm_num)
    · have hk_cases : k = 0 ∨ 2 ≤ k := by omega
      rcases hk_cases with rfl | hk2
      · norm_num at hs_ball
      · have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hle : (2 : ℝ) - 2 * (k : ℝ) ≤ -2 := by linarith
        rw [abs_of_nonpos (by linarith)] at hs_ball
        linarith
  -- Compute the residue limit `(s + 2) * F s → -π` as `s → -2` in `𝓝[≠] (-2)`.
  have hshift : Tendsto (fun s : ℂ ↦ s / 2 + 1) (𝓝[≠] (-2 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun s : ℂ ↦ s / 2 + 1) (-2 : ℂ) :=
        (continuousAt_id.div_const 2).add continuousAt_const
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ (-2 : ℂ))
      intro h0
      apply hs
      have h2 := congrArg (fun w : ℂ ↦ (w - 1) * 2) h0
      ring_nf at h2 ⊢
      exact h2
  have hG_res : Tendsto (fun s : ℂ ↦ (s / 2 + 1) * Complex.Gamma (s / 2 + 1))
      (𝓝[≠] (-2 : ℂ)) (𝓝 (1 : ℂ)) :=
    Complex.tendsto_self_mul_Gamma_nhds_zero.comp hshift
  have hhalf : Tendsto (fun s : ℂ ↦ s / 2) (𝓝[≠] (-2 : ℂ)) (𝓝 (-1 : ℂ)) := by
    have hcont : ContinuousAt (fun s : ℂ ↦ s / 2) (-2 : ℂ) := continuousAt_id.div_const 2
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hpi_lim : Tendsto (fun s : ℂ ↦ (Real.pi : ℂ) ^ (-s / 2)) (𝓝[≠] (-2 : ℂ))
      (𝓝 (Real.pi : ℂ)) := by
    have hcont : ContinuousAt (fun s : ℂ ↦ (Real.pi : ℂ) ^ (-s / 2)) (-2 : ℂ) :=
      ((differentiableAt_id.neg.div_const 2).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).continuousAt
    have hval : (Real.pi : ℂ) ^ (-(-2 : ℂ) / 2) = (Real.pi : ℂ) := by
      have : -(-2 : ℂ) / 2 = 1 := by norm_num
      rw [this, Complex.cpow_one]
    simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hmul_lim : Tendsto (fun s : ℂ ↦ (s + 2) * F s) (𝓝[≠] (-2 : ℂ)) (𝓝 (-(Real.pi : ℂ))) := by
    have hprod : Tendsto
        (fun s : ℂ ↦ (Real.pi : ℂ) ^ (-s / 2) *
          (((s / 2 + 1) * Complex.Gamma (s / 2 + 1)) / (s / 2)))
        (𝓝[≠] (-2 : ℂ)) (𝓝 ((Real.pi : ℂ) * ((1 : ℂ) / (-1 : ℂ)))) :=
      hpi_lim.mul (hG_res.div hhalf (by norm_num))
    have hval : (Real.pi : ℂ) * ((1 : ℂ) / (-1 : ℂ)) = -(Real.pi : ℂ) := by ring
    rw [hval] at hprod
    refine hprod.congr' ?_
    filter_upwards [hball_mem] with s hs
    have hs0 : s ≠ 0 := by simpa using h_avoid s hs 0
    have hs_ne0 : s / 2 ≠ 0 := div_ne_zero hs0 two_ne_zero
    dsimp only [F]
    rw [mellinRadialMero_radialProfile_gaussianPi hn (h_avoid s hs),
      Complex.Gamma_add_one (s / 2) hs_ne0]
    field_simp [hs0]
  have hnorm_num : Tendsto (fun s : ℂ ↦ ‖(s + 2) * F s‖) (𝓝[≠] (-2 : ℂ)) (𝓝 Real.pi) := by
    simpa [abs_of_nonneg Real.pi_pos.le] using hmul_lim.norm
  have hnorm_den : Tendsto (fun s : ℂ ↦ ‖s + 2‖) (𝓝[≠] (-2 : ℂ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun s : ℂ ↦ ‖s + 2‖) (-2 : ℂ) :=
        (continuousAt_id.add continuousAt_const).norm
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ (-2 : ℂ))
      rw [mem_Ioi, norm_pos_iff]
      intro h0
      exact hs (eq_neg_of_add_eq_zero_left h0)
  have hdiv_top : Tendsto (fun s : ℂ ↦ ‖(s + 2) * F s‖ * ‖s + 2‖⁻¹) (𝓝[≠] (-2 : ℂ)) atTop :=
    Filter.Tendsto.pos_mul_atTop Real.pi_pos hnorm_num (tendsto_inv_nhdsGT_zero.comp hnorm_den)
  refine hdiv_top.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ (-2 : ℂ))
  have hs2 : ‖s + 2‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ hs (eq_neg_of_add_eq_zero_left h0)
  rw [norm_mul, mul_comm ‖s + 2‖ _, mul_assoc, mul_inv_cancel₀ hs2, mul_one]

/-- Immediate corollary of `ormerod_gaussianPi_pole_neg_two`: `mellinRadialMero` of the canonical
radial Gaussian `gaussianPi n` is not continuous (hence not analytic) at `s = -2 ≠ 0`. -/
theorem not_continuousAt_mellinRadialMero_gaussianPi_neg_two {n : ℕ} (hn : 0 < n) :
    ¬ ContinuousAt (mellinRadialMero (radialProfileCLM hn (gaussianPi n))) (-2 : ℂ) := by
  intro hcont
  have hnorm : Tendsto (fun s : ℂ ↦ ‖mellinRadialMero (radialProfileCLM hn (gaussianPi n)) s‖)
      (𝓝[≠] (-2 : ℂ)) (𝓝 ‖mellinRadialMero (radialProfileCLM hn (gaussianPi n)) (-2 : ℂ)‖) :=
    (hcont.norm.tendsto).mono_left nhdsWithin_le_nhds
  exact not_tendsto_nhds_of_tendsto_atTop (ormerod_gaussianPi_pole_neg_two hn) _ hnorm

/-- Refutation witness for the printed exponent `r ^ (n - s)` in `\eqref{eq:identity}`: at `n = 2`,
`s = 1`, and `f = gaussianPi 2`, the left-hand side equals `1 / 2` while the printed right-hand
side (with `r ^ (n - s)` in place of `r ^ (n - s - 1)`) equals `1 / (2 * π) ≠ 1 / 2`. -/
theorem ormerod_identity_printed_exponent_ne :
    (∫ r in Set.Ioi (0 : ℝ),
        (r : ℂ) ^ ((1 : ℂ) - 1) *
          radialProfile two_pos (gaussianPi 2 : EuclideanSpace ℝ (Fin 2) → ℂ) r) ≠
      (Real.pi : ℂ) ^ ((2 : ℂ) / 2 - 1) *
        (Complex.Gamma ((1 : ℂ) / 2) / Complex.Gamma (((2 : ℂ) - 1) / 2)) *
        ∫ r in Set.Ioi (0 : ℝ),
          (r : ℂ) ^ ((2 : ℂ) - 1) *
            radialProfile two_pos (paperFourierPrimeSchwartz (gaussianPi 2) :
              EuclideanSpace ℝ (Fin 2) → ℂ) r := by
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlhs : (∫ r in Set.Ioi (0 : ℝ),
        (r : ℂ) ^ ((1 : ℂ) - 1) *
          radialProfile two_pos (gaussianPi 2 : EuclideanSpace ℝ (Fin 2) → ℂ) r) = (1 / 2 : ℂ) := by
    have hm : mellin (radialProfile two_pos (gaussianPi 2 : EuclideanSpace ℝ (Fin 2) → ℂ)) 1 =
        (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (-(1 : ℂ) / 2) * Complex.Gamma ((1 : ℂ) / 2) :=
      mellin_radialProfile_gaussianPi two_pos (by simp : (0 : ℝ) < (1 : ℂ).re)
    simp only [mellin, smul_eq_mul] at hm
    rw [hm, Complex.Gamma_one_half_eq, mul_assoc, ← Complex.cpow_add _ _ hpi0]
    have hzero : -(1 : ℂ) / 2 + (1 : ℂ) / 2 = 0 := by ring
    rw [hzero, Complex.cpow_zero, mul_one]
  have hfp_eq : radialProfile two_pos (paperFourierPrimeSchwartz (gaussianPi 2) :
        EuclideanSpace ℝ (Fin 2) → ℂ) =
      radialProfile two_pos (gaussianPi 2 : EuclideanSpace ℝ (Fin 2) → ℂ) := by
    ext r
    simp only [radialProfile_apply, paperFourierPrimeSchwartz_apply, paperFourierPrime_gaussianPi]
  have hrhs_int : (∫ r in Set.Ioi (0 : ℝ),
        (r : ℂ) ^ ((2 : ℂ) - 1) *
          radialProfile two_pos (paperFourierPrimeSchwartz (gaussianPi 2) :
            EuclideanSpace ℝ (Fin 2) → ℂ) r) = 1 / (2 * (Real.pi : ℂ)) := by
    rw [hfp_eq]
    have hm : mellin (radialProfile two_pos (gaussianPi 2 : EuclideanSpace ℝ (Fin 2) → ℂ)) 2 =
        (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (-(2 : ℂ) / 2) * Complex.Gamma ((2 : ℂ) / 2) :=
      mellin_radialProfile_gaussianPi two_pos (by simp : (0 : ℝ) < (2 : ℂ).re)
    simp only [mellin, smul_eq_mul] at hm
    rw [hm]
    have h1 : (2 : ℂ) / 2 = 1 := by norm_num
    have hneg1 : -(2 : ℂ) / 2 = -1 := by norm_num
    rw [h1, hneg1, Complex.Gamma_one, Complex.cpow_neg_one, mul_one]
    field_simp [hpi0]
  have hpref : (Real.pi : ℂ) ^ ((2 : ℂ) / 2 - 1) *
      (Complex.Gamma ((1 : ℂ) / 2) / Complex.Gamma (((2 : ℂ) - 1) / 2)) = 1 := by
    have h0 : (2 : ℂ) / 2 - 1 = 0 := by norm_num
    have hsub : ((2 : ℂ) - 1) / 2 = (1 : ℂ) / 2 := by norm_num
    have hGne : Complex.Gamma ((1 : ℂ) / 2) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by norm_num)
    rw [h0, hsub, Complex.cpow_zero, div_self hGne, mul_one]
  rw [hlhs, hpref, one_mul, hrhs_int]
  intro heq
  have hpi1 : (Real.pi : ℂ) = 1 := by
    have hmul := congrArg (fun z : ℂ ↦ z * (2 * (Real.pi : ℂ))) heq
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have h2pi : 2 * (Real.pi : ℂ) ≠ 0 := mul_ne_zero h2 hpi0
    field_simp [h2, hpi0] at hmul
    exact hmul
  have hpi_real : Real.pi = 1 := Complex.ofReal_inj.mp hpi1
  linarith [Real.two_le_pi]

end VerificationAndRefutations

end Papers.arxiv_2305_04251
