module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Cioslowski, Oliver M. Brown, Tomasz
   Maciazek, "Natural orbitals and their occupation numbers for free anyons in the magnetic
   gauge", arXiv:2309.14023 (v1), https://arxiv.org/abs/2309.14023v1, DOI:
   https://doi.org/10.1103/PhysRevA.109.023316. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.BesselZero
public import Papers.arxiv_2309_14023.AsymptoticConsistency
public import Papers.arxiv_2309_14023.BesselOrthogonality
public import Papers.arxiv_2309_14023.RadialFredholm
public import Papers.arxiv_2309_14023.Wavefunction

import PaperLib.Analysis.SpecialFunctions.BesselMcMahon
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Asymptotic Natural Orbitals and Power-Law Decay of Natural Amplitudes

Formalization of the closing derivations of Section 3 (Eqs. (30)–(38)), the Table 1 endpoint and
boundary-behavior analysis of `\mathcal{D}(\alpha)`, and the radial node count of the asymptotic
natural orbitals from Cioslowski, Brown, and Maciążek, *Natural orbitals and their occupation
numbers for free anyons in the magnetic gauge* (`arXiv:2309.14023v1`).

## Main declarations

* `asympNormConst`, `asympAmplitude`, `asympRadialPart`, `asympNaturalOrbital`: asymptotic
  natural orbital normalization `\mathcal{C}_{nl}`, radial envelope `f_{nl}(r)`, radial profile,
  and full 2D orbital `\phi_{nl}(z)` (Eqs. (35)–(36), (38)).
* `asympAmplitude_pos`, `tendsto_asympAmplitude_nhdsGT_zero`: strict positivity and finite
  positive origin limit of the radial envelope.
* `asympRadialPart_eq_zero_iff`, `asympNaturalOrbital_eq_zero_iff`,
  `asympRadialPart_zeroSet_bijOn`, `asympRadialPart_zeroSet_ncard`: exact characterization and
  count of the `n - 1` positive radial nodes (`n ≥ 1`), together with
  `erratum_fig4_caption_node_count` addressing the Fig. 4 caption claim of `n` axis crossings.
* `integral_conj_asympNaturalOrbital_mul`: exact `L²(ℂ)` orthonormality across all sectors
  `l₁, l₂ : ℤ` and indices `n₁, n₂ ≥ 1` (Eqs. (30), (38)).
* `erratum_eq32_missing_tail_factor`: verification that Eq. (32) omits a factor
  `\sqrt{\mathcal{I}_\infty(\alpha)}` relative to Eqs. (35)–(36).
* `asympNaturalAmplitudeOfCoupling`, `asympNaturalAmplitude`, `naturalAmplitudeLimitConst`,
  `cuspPhaseCoupling_true_tail_eq_naturalAmplitudeLimitConst`,
  `tendsto_asympNaturalAmplitude_mul_rpow`, `tendsto_asympOccupationNumber_mul_rpow`: the exact
  Gamma identity and large-`n` power-law asymptotics
  `|\sigma_{nl}| n^{\alpha+2} → \mathcal{D}(\alpha)` and
  `\nu_{nl} n^{4+2\alpha} → \mathcal{D}(\alpha)^2` (Eq. (37)).
* `erratum_cusp_factor_half_NA`: verification that using the printed cusp coupling
  `\mathcal{B}(\alpha)` instead of `2 \mathcal{B}(\alpha)` in Eq. (34) produces
  `\mathcal{D}(\alpha) / 2`.
* `naturalAmplitudeLimitConst_one`, `continuousAt_naturalAmplitudeLimitConst_one`,
  `tendsto_naturalAmplitudeLimitConst_nhdsGT_zero`: exact fermion-limit evaluation at `\alpha = 1`
  (Table 1), continuity at `\alpha = 1`, and vanishing limit as `\alpha → 0⁺`.

## Source correspondence

*  (Eq. (30)): `integral_conj_asympNaturalOrbital_mul`.
*  (Eq. (32)): `erratum_eq32_missing_tail_factor`.
* Eqs. (33)–(36): `asympNormConst`, `asympAmplitude`, `asympNaturalAmplitude`,
  `asympNaturalAmplitude_solves_consistency`.
*  (Eq. (37)): `naturalAmplitudeLimitConst`,
  `tendsto_asympNaturalAmplitude_mul_rpow`, `tendsto_asympOccupationNumber_mul_rpow`.
*  (Eq. (38)): `asympNaturalOrbital`,
  `asympNaturalOrbital_eq_expanded`.
* Table 1 & : `naturalAmplitudeLimitConst_one`,
  `naturalAmplitudeLimitConst_one_bounds`, `asympRadialPart_zeroSet_ncard`,
  `erratum_fig4_caption_node_count`.

## Formalization Notes

*  (Eq. (32)): with `f_{nl}` and `\mathcal{C}_{nl}` defined by Eqs. (35)–(36),
  `\sqrt{r e^{-r^2} / (g(r) g'(r))} f_{nl}(r)` equals
  `\mathcal{C}_{nl} \sqrt{\mathcal{I}_\infty(\alpha)}`, not `\mathcal{C}_{nl}`
  (`erratum_eq32_missing_tail_factor`).
* Eq. (34) vs Eq. (37): solving Eq. (34) with the printed cusp coupling `\mathcal{B}(\alpha)`
  yields asymptotic constant `\mathcal{D}(\alpha) / 2`, whereas the corrected coupling
  `2 \mathcal{B}(\alpha)` yields `\mathcal{D}(\alpha)` (`erratum_cusp_factor_half_NA`).
* Fig. 4 caption: states that the `l = 0` natural orbitals cross the axis `n`
  times, whereas both the main text (lines 180, 333) and the asymptotic orbitals have `n - 1`
  positive radial nodes (`erratum_fig4_caption_node_count`).
-/

namespace Papers.arxiv_2309_14023

open scoped Real ComplexConjugate Topology
open MeasureTheory Set Filter

public section

/-! ### Auxiliary Bessel derivative and error-function image lemmas -/

private lemma deriv_besselJ_int_eq_neg_one_pow (l : ℤ) (x : ℝ) :
    deriv (Real.besselJ (l : ℝ)) x =
      if 0 ≤ l then deriv (Real.besselJ (l.natAbs : ℝ)) x
      else (-1 : ℝ) ^ (l.natAbs : ℤ) * deriv (Real.besselJ (l.natAbs : ℝ)) x := by
  split_ifs with hl
  · have hcast : (l : ℝ) = (l.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hl]
    rw [hcast]
  · have hneg : l = -(l.natAbs : ℤ) := by omega
    have hfun : Real.besselJ (l : ℝ) =
        fun y : ℝ ↦ (-1 : ℝ) ^ (l.natAbs : ℤ) * Real.besselJ (l.natAbs : ℝ) y := by
      ext y
      have h := Real.besselJ_neg_int (l.natAbs : ℤ) y
      simpa only [← hneg, Int.cast_natCast] using h
    have hd : DifferentiableAt ℝ (Real.besselJ (l.natAbs : ℝ)) x :=
      ((Real.contDiff_besselJ_int (l.natAbs : ℤ)).differentiable (by simp)).differentiableAt
    rw [hfun, deriv_const_mul _ hd]

private lemma deriv_besselJ_int_besselJNatZero_ne_zero (l : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    deriv (Real.besselJ (l : ℝ)) (Real.besselJNatZero l.natAbs n) ≠ 0 := by
  have hne := Real.deriv_besselJ_besselJNatZero_ne_zero l.natAbs hn
  rw [deriv_besselJ_int_eq_neg_one_pow]
  split_ifs
  · exact hne
  · exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) hne

private lemma abs_deriv_besselJ_int_besselJNatZero (l : ℤ) (n : ℕ) :
    |deriv (Real.besselJ (l : ℝ)) (Real.besselJNatZero l.natAbs n)| =
      |deriv (Real.besselJ (l.natAbs : ℝ)) (Real.besselJNatZero l.natAbs n)| := by
  rw [deriv_besselJ_int_eq_neg_one_pow]
  split_ifs
  · rfl
  · rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

private lemma besselJ_int_eq_zero_iff (l : ℤ) (x : ℝ) :
    Real.besselJ (l : ℝ) x = 0 ↔ Real.besselJ (l.natAbs : ℝ) x = 0 := by
  rcases le_or_gt 0 l with hl | hl
  · have hcast : (l : ℝ) = (l.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hl]
    rw [hcast]
  · have hneg : l = -(l.natAbs : ℤ) := by omega
    have h := Real.besselJ_neg_int (l.natAbs : ℤ) x
    have hJ : Real.besselJ (l : ℝ) x =
        (-1 : ℝ) ^ (l.natAbs : ℤ) * Real.besselJ (l.natAbs : ℝ) x := by
      simpa only [← hneg, Int.cast_natCast] using h
    rw [hJ, mul_eq_zero]
    simp [zpow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)]

private lemma erfPhaseFun_image_Ioi {α : ℝ} (hα : -2 < α) :
    erfPhaseFun α '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
  ext u
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨erfPhaseFun_pos hα hr, erfPhaseFun_lt_one α r⟩
  · intro hu
    refine ⟨erfPhaseInverse α u, ?_, erfPhaseFun_comp_erfPhaseInverse hα ⟨by linarith [hu.1], hu.2⟩⟩
    by_contra hle
    rw [Set.mem_Ioi, not_lt] at hle
    have hmono := (erfPhaseFun_strictMono hα).monotone hle
    rw [erfPhaseFun_comp_erfPhaseInverse hα ⟨by linarith [hu.1], hu.2⟩, erfPhaseFun_zero] at hmono
    linarith [hu.1]

/-! ### Asymptotic natural orbitals and radial envelope (Eqs. (35)–(36), (38)) -/

/-- Normalization factor
`\mathcal{C}_{nl} = \frac{1}{|J_l'(\mu_n)|} \sqrt{\frac{2}{\pi \sqrt{\pi (\alpha + 2)}}}`
of the asymptotic natural orbital (Eq. (36)). -/
noncomputable def asympNormConst (α : ℝ) (l : ℤ) (n : ℕ) : ℝ :=
  (1 / |deriv (Real.besselJ (l : ℝ)) (Real.besselJNatZero l.natAbs n)|) *
    Real.sqrt (2 / (Real.pi * Real.sqrt (Real.pi * (α + 2))))

@[simp]
theorem asympNormConst_apply (α : ℝ) (l : ℤ) (n : ℕ) :
    asympNormConst α l n =
      (1 / |deriv (Real.besselJ (l : ℝ)) (Real.besselJNatZero l.natAbs n)|) *
        Real.sqrt (2 / (Real.pi * Real.sqrt (Real.pi * (α + 2)))) := by
  unfold asympNormConst; rfl

theorem asympNormConst_pos {α : ℝ} (hα : -2 < α) (l : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    0 < asympNormConst α l n := by
  rw [asympNormConst_apply]
  have hd : 0 < |deriv (Real.besselJ (l : ℝ)) (Real.besselJNatZero l.natAbs n)| :=
    abs_pos.mpr (deriv_besselJ_int_besselJNatZero_ne_zero l hn)
  have hα2 : 0 < α + 2 := by linarith
  have hsq : 0 < Real.pi * Real.sqrt (Real.pi * (α + 2)) :=
    mul_pos Real.pi_pos (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hα2))
  exact mul_pos (one_div_pos.mpr hd) (Real.sqrt_pos.mpr (div_pos two_pos hsq))

/-- Asymptotic radial envelope function
`f_{nl}(r) = \mathcal{C}_{nl} \sqrt{\mathrm{erf}(r/\sqrt{\alpha+2})/r} \,
e^{-r^2/(2(\alpha+2))} e^{r^2/2}` (Eq. (35)). -/
noncomputable def asympAmplitude (α : ℝ) (l : ℤ) (n : ℕ) (r : ℝ) : ℝ :=
  asympNormConst α l n * Real.sqrt (erfPhaseFun α r / r) *
    Real.exp (-(r ^ 2) / (2 * (α + 2))) * Real.exp (r ^ 2 / 2)

@[simp]
theorem asympAmplitude_apply (α : ℝ) (l : ℤ) (n : ℕ) (r : ℝ) :
    asympAmplitude α l n r =
      asympNormConst α l n * Real.sqrt (erfPhaseFun α r / r) *
        Real.exp (-(r ^ 2) / (2 * (α + 2))) * Real.exp (r ^ 2 / 2) := by
  unfold asympAmplitude; rfl

theorem asympAmplitude_pos {α : ℝ} (hα : -2 < α) (l : ℤ) {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr : 0 < r) : 0 < asympAmplitude α l n r := by
  rw [asympAmplitude_apply]
  have hc := asympNormConst_pos hα l hn
  have hsq : 0 < Real.sqrt (erfPhaseFun α r / r) :=
    Real.sqrt_pos.mpr (div_pos (erfPhaseFun_pos hα hr) hr)
  positivity

/-- Finite positive origin limit of `asympAmplitude α l n` as `r → 0⁺` (Section 3, L266). -/
theorem tendsto_asympAmplitude_nhdsGT_zero {α : ℝ} (hα : -2 < α) (l : ℤ) (n : ℕ) :
    Tendsto (asympAmplitude α l n) (𝓝[>] 0)
      (𝓝 (asympNormConst α l n * Real.sqrt (2 / Real.sqrt (Real.pi * (α + 2))))) := by
  have hg := (tendsto_erfPhaseFun_div_nhdsGT_zero hα).sqrt
  have hexp1 : Tendsto (fun r : ℝ ↦ Real.exp (-(r ^ 2) / (2 * (α + 2)))) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun r : ℝ ↦ Real.exp (-(r ^ 2) / (2 * (α + 2)))) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hexp2 : Tendsto (fun r : ℝ ↦ Real.exp (r ^ 2 / 2)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun r : ℝ ↦ Real.exp (r ^ 2 / 2)) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hprod := (((hg.const_mul (asympNormConst α l n)).mul hexp1).mul hexp2)
  rw [mul_one, mul_one] at hprod
  exact hprod.congr fun r ↦ (asympAmplitude_apply α l n r).symm

/-- Asymptotic radial wavefunction
`\psi_{nl}(r) e^{-r^2/2} = \mathcal{C}_{nl} \sqrt{\mathrm{erf}(r/\sqrt{\alpha+2})/r} \,
e^{-r^2/(2(\alpha+2))} J_l(\mu_n \, \mathrm{erf}(r/\sqrt{\alpha+2}))` (Eq. (38)). -/
noncomputable def asympRadialPart (α : ℝ) (l : ℤ) (n : ℕ) (r : ℝ) : ℝ :=
  asympNormConst α l n * Real.sqrt (erfPhaseFun α r / r) *
    Real.exp (-(r ^ 2) / (2 * (α + 2))) *
    Real.besselJ (l : ℝ) (Real.besselJNatZero l.natAbs n * erfPhaseFun α r)

@[simp]
theorem asympRadialPart_apply (α : ℝ) (l : ℤ) (n : ℕ) (r : ℝ) :
    asympRadialPart α l n r =
      asympNormConst α l n * Real.sqrt (erfPhaseFun α r / r) *
        Real.exp (-(r ^ 2) / (2 * (α + 2))) *
        Real.besselJ (l : ℝ) (Real.besselJNatZero l.natAbs n * erfPhaseFun α r) := by
  unfold asympRadialPart; rfl

/-- Asymptotic natural orbital `\phi_{nl}(z)` (Eq. (38), ). -/
noncomputable def asympNaturalOrbital (α : ℝ) (l : ℤ) (n : ℕ) (z : ℂ) : ℂ :=
  sectorOrbital l (fun r ↦ ((besselAnsatz l.natAbs (asympAmplitude α l n) (erfPhaseFun α)
    (Real.besselJNatZero l.natAbs n) r *
    (if 0 ≤ l then (1 : ℝ) else (-1 : ℝ) ^ (l.natAbs : ℤ)) : ℝ) : ℂ)) z

@[simp]
theorem asympNaturalOrbital_apply (α : ℝ) (l : ℤ) (n : ℕ) (z : ℂ) :
    asympNaturalOrbital α l n z =
      Complex.exp (Complex.I * l * Complex.arg z) *
        (asympRadialPart α l n ‖z‖ : ℂ) := by
  unfold asympNaturalOrbital
  rw [sectorOrbital_apply, besselAnsatz_apply, asympRadialPart_apply, asympAmplitude_apply]
  have hexp : Real.exp (‖z‖ ^ 2 / 2) * Real.exp (-‖z‖ ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, show ‖z‖ ^ 2 / 2 + -‖z‖ ^ 2 / 2 = 0 by ring, Real.exp_zero]
  have hJ : Real.besselJ (l : ℝ) (Real.besselJNatZero l.natAbs n * erfPhaseFun α ‖z‖) =
      Real.besselJ (l.natAbs : ℝ) (Real.besselJNatZero l.natAbs n * erfPhaseFun α ‖z‖) *
        if 0 ≤ l then (1 : ℝ) else (-1 : ℝ) ^ (l.natAbs : ℤ) := by
    split_ifs with hl
    · have hcast : (l : ℝ) = (l.natAbs : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hl]
      rw [hcast, mul_one]
    · have hneg : l = -(l.natAbs : ℤ) := by omega
      have h := Real.besselJ_neg_int (l.natAbs : ℤ)
        (Real.besselJNatZero l.natAbs n * erfPhaseFun α ‖z‖)
      simpa only [← hneg, Int.cast_natCast, mul_comm] using h
  rw [hJ]
  have hreal : (asympNormConst α l n * Real.sqrt (erfPhaseFun α ‖z‖ / ‖z‖) *
      Real.exp (-(‖z‖ ^ 2) / (2 * (α + 2))) * Real.exp (‖z‖ ^ 2 / 2) *
      Real.besselJ (l.natAbs : ℝ) (Real.besselJNatZero l.natAbs n * erfPhaseFun α ‖z‖) *
      (if 0 ≤ l then (1 : ℝ) else (-1 : ℝ) ^ (l.natAbs : ℤ))) *
      Real.exp (-‖z‖ ^ 2 / 2) =
      asympNormConst α l n * Real.sqrt (erfPhaseFun α ‖z‖ / ‖z‖) *
        Real.exp (-(‖z‖ ^ 2) / (2 * (α + 2))) *
        (Real.besselJ (l.natAbs : ℝ) (Real.besselJNatZero l.natAbs n * erfPhaseFun α ‖z‖) *
          if 0 ≤ l then (1 : ℝ) else (-1 : ℝ) ^ (l.natAbs : ℤ)) := by
    calc _ = (asympNormConst α l n * Real.sqrt (erfPhaseFun α ‖z‖ / ‖z‖) *
            Real.exp (-(‖z‖ ^ 2) / (2 * (α + 2))) *
            (Real.besselJ (l.natAbs : ℝ) (Real.besselJNatZero l.natAbs n * erfPhaseFun α ‖z‖) *
              if 0 ≤ l then (1 : ℝ) else (-1 : ℝ) ^ (l.natAbs : ℤ))) *
            (Real.exp (‖z‖ ^ 2 / 2) * Real.exp (-‖z‖ ^ 2 / 2)) := by ring
      _ = _ := by rw [hexp, mul_one]
  calc Complex.exp (Complex.I * ↑l * ↑(Complex.arg z)) *
        ↑(asympNormConst α l n * Real.sqrt (erfPhaseFun α ‖z‖ / ‖z‖) *
            Real.exp (-(‖z‖ ^ 2) / (2 * (α + 2))) * Real.exp (‖z‖ ^ 2 / 2) *
            Real.besselJ (l.natAbs : ℝ) (Real.besselJNatZero l.natAbs n * erfPhaseFun α ‖z‖) *
            if 0 ≤ l then (1 : ℝ) else (-1 : ℝ) ^ (l.natAbs : ℤ)) *
        ↑(Real.exp (-‖z‖ ^ 2 / 2))
      = Complex.exp (Complex.I * ↑l * ↑(Complex.arg z)) *
        (((asympNormConst α l n * Real.sqrt (erfPhaseFun α ‖z‖ / ‖z‖) *
            Real.exp (-(‖z‖ ^ 2) / (2 * (α + 2))) * Real.exp (‖z‖ ^ 2 / 2) *
            Real.besselJ (l.natAbs : ℝ) (Real.besselJNatZero l.natAbs n * erfPhaseFun α ‖z‖) *
            if 0 ≤ l then (1 : ℝ) else (-1 : ℝ) ^ (l.natAbs : ℤ)) *
            Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) := by push_cast; ring
    _ = _ := by rw [hreal]

/-- Explicit expanded form matching Eq. (38). -/
theorem asympNaturalOrbital_eq_expanded (α : ℝ) (l : ℤ) (n : ℕ) (z : ℂ) :
    asympNaturalOrbital α l n z =
      (asympNormConst α l n : ℂ) *
        (Real.sqrt (erfPhaseFun α ‖z‖ / ‖z‖) : ℂ) *
        (Real.exp (-(‖z‖ ^ 2) / (2 * (α + 2))) : ℂ) *
        (Real.besselJ (l : ℝ) (Real.besselJNatZero l.natAbs n * erfPhaseFun α ‖z‖) : ℂ) *
        Complex.exp (Complex.I * l * Complex.arg z) := by
  rw [asympNaturalOrbital_apply, asympRadialPart_apply]
  push_cast; ring

/-- Sector-orbital form in terms of `asympAmplitude` and `Real.besselJ (l : ℝ)`. -/
theorem asympNaturalOrbital_eq_sectorOrbital (α : ℝ) (l : ℤ) (n : ℕ) (z : ℂ) :
    asympNaturalOrbital α l n z =
      sectorOrbital l (fun r ↦ ((asympAmplitude α l n r *
        Real.besselJ (l : ℝ) (Real.besselJNatZero l.natAbs n * erfPhaseFun α r) : ℝ) : ℂ)) z := by
  rw [asympNaturalOrbital_apply, sectorOrbital_apply, asympRadialPart_apply, asympAmplitude_apply]
  have hexp : Real.exp (‖z‖ ^ 2 / 2) * Real.exp (-‖z‖ ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, show ‖z‖ ^ 2 / 2 + -‖z‖ ^ 2 / 2 = 0 by ring, Real.exp_zero]
  calc Complex.exp (Complex.I * ↑l * ↑(Complex.arg z)) *
        ↑(asympNormConst α l n * Real.sqrt (erfPhaseFun α ‖z‖ / ‖z‖) *
            Real.exp (-(‖z‖ ^ 2) / (2 * (α + 2))) *
            Real.besselJ (l : ℝ) (Real.besselJNatZero l.natAbs n * erfPhaseFun α ‖z‖))
      = Complex.exp (Complex.I * ↑l * ↑(Complex.arg z)) *
        ((asympNormConst α l n * Real.sqrt (erfPhaseFun α ‖z‖ / ‖z‖) *
            Real.exp (-(‖z‖ ^ 2) / (2 * (α + 2))) *
            Real.besselJ (l : ℝ) (Real.besselJNatZero l.natAbs n * erfPhaseFun α ‖z‖) *
            (Real.exp (‖z‖ ^ 2 / 2) * Real.exp (-‖z‖ ^ 2 / 2)) : ℝ) : ℂ) := by
          rw [hexp, mul_one]
    _ = _ := by push_cast; ring

/-! ### Exact `n - 1` radial nodes (Section 3, L180, L333, and Fig. 4 caption) -/

/-- Exact `k`-th positive radial node (`0 ≤ k < n - 1`) of `asympRadialPart α l n`. -/
noncomputable def asympRadialNode (α : ℝ) (l : ℤ) (n k : ℕ) : ℝ :=
  erfPhaseInverse α (Real.besselJNatZero l.natAbs (k + 1) / Real.besselJNatZero l.natAbs n)

@[simp]
theorem asympRadialNode_apply (α : ℝ) (l : ℤ) (n k : ℕ) :
    asympRadialNode α l n k =
      erfPhaseInverse α
        (Real.besselJNatZero l.natAbs (k + 1) / Real.besselJNatZero l.natAbs n) := by
  unfold asympRadialNode; rfl

/-- Characterization of the positive zeros of `asympRadialPart α l n` on `r ∈ (0, ∞)` as
`r = erfPhaseInverse α (μ_m / μ_n)` for `1 ≤ m < n`. -/
theorem asympRadialPart_eq_zero_iff {α : ℝ} (hα : -2 < α) (l : ℤ) {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr : 0 < r) :
    asympRadialPart α l n r = 0 ↔
      ∃ m : ℕ, 1 ≤ m ∧ m < n ∧
        r = erfPhaseInverse α
          (Real.besselJNatZero l.natAbs m / Real.besselJNatZero l.natAbs n) := by
  have hc := asympNormConst_pos hα l hn
  have hsq : 0 < Real.sqrt (erfPhaseFun α r / r) :=
    Real.sqrt_pos.mpr (div_pos (erfPhaseFun_pos hα hr) hr)
  have hexp : 0 < Real.exp (-(r ^ 2) / (2 * (α + 2))) := Real.exp_pos _
  have hpre : 0 < asympNormConst α l n * Real.sqrt (erfPhaseFun α r / r) *
      Real.exp (-(r ^ 2) / (2 * (α + 2))) := by positivity
  have hμn : 0 < Real.besselJNatZero l.natAbs n := Real.besselJNatZero_pos l.natAbs hn
  have harg_pos : 0 < Real.besselJNatZero l.natAbs n * erfPhaseFun α r :=
    mul_pos hμn (erfPhaseFun_pos hα hr)
  rw [asympRadialPart_apply, mul_eq_zero, or_iff_right hpre.ne', besselJ_int_eq_zero_iff,
    Real.besselJ_natCast_eq_zero_iff_exists_besselJNatZero l.natAbs harg_pos]
  constructor
  · rintro ⟨m, hm1, hm_eq⟩
    have hlt1 : erfPhaseFun α r < 1 := erfPhaseFun_lt_one α r
    have hμm_lt : Real.besselJNatZero l.natAbs m < Real.besselJNatZero l.natAbs n := by
      rw [← hm_eq]
      exact mul_lt_of_lt_one_right hμn hlt1
    have hm_lt : m < n := (Real.strictMono_besselJNatZero l.natAbs).lt_iff_lt.mp hμm_lt
    have hg_eq :
        erfPhaseFun α r = Real.besselJNatZero l.natAbs m / Real.besselJNatZero l.natAbs n :=
      eq_div_of_mul_eq hμn.ne' (by linarith)
    refine ⟨m, hm1, hm_lt, ?_⟩
    rw [← hg_eq, erfPhaseInverse_comp_erfPhaseFun hα r]
  · rintro ⟨m, hm1, hm_lt, hr_eq⟩
    refine ⟨m, hm1, ?_⟩
    have hμm_pos : 0 < Real.besselJNatZero l.natAbs m := Real.besselJNatZero_pos l.natAbs hm1
    have hμm_lt : Real.besselJNatZero l.natAbs m < Real.besselJNatZero l.natAbs n :=
      (Real.strictMono_besselJNatZero l.natAbs) hm_lt
    have hmem :
        Real.besselJNatZero l.natAbs m / Real.besselJNatZero l.natAbs n ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by have := div_pos hμm_pos hμn; linarith, (div_lt_one hμn).mpr hμm_lt⟩
    rw [hr_eq, erfPhaseFun_comp_erfPhaseInverse hα hmem, mul_div_cancel₀ _ hμn.ne']

/-- Exact zero locus of `asympNaturalOrbital α l n z` for `z ≠ 0`. -/
theorem asympNaturalOrbital_eq_zero_iff {α : ℝ} (hα : -2 < α) (l : ℤ) {n : ℕ} (hn : 1 ≤ n)
    {z : ℂ} (hz : z ≠ 0) :
    asympNaturalOrbital α l n z = 0 ↔
      ∃ m : ℕ, 1 ≤ m ∧ m < n ∧
        ‖z‖ = erfPhaseInverse α
          (Real.besselJNatZero l.natAbs m / Real.besselJNatZero l.natAbs n) := by
  rw [asympNaturalOrbital_apply, mul_eq_zero, Complex.ofReal_eq_zero,
    or_iff_right (Complex.exp_ne_zero _)]
  exact asympRadialPart_eq_zero_iff hα l hn (norm_pos_iff.mpr hz)

/-- Bijection between `Set.Iio (n - 1)` and the positive zeros of `asympRadialPart α l n`. -/
theorem asympRadialPart_zeroSet_bijOn {α : ℝ} (hα : -2 < α) (l : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    Set.BijOn (asympRadialNode α l n) (Set.Iio (n - 1))
      {r : ℝ | 0 < r ∧ asympRadialPart α l n r = 0} := by
  have hμn : 0 < Real.besselJNatZero l.natAbs n := Real.besselJNatZero_pos l.natAbs hn
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [Set.mem_Iio] at hk
    have hlt_n : k + 1 < n := by omega
    have hμk_pos : 0 < Real.besselJNatZero l.natAbs (k + 1) :=
      Real.besselJNatZero_pos l.natAbs (by omega)
    have hμk_lt : Real.besselJNatZero l.natAbs (k + 1) < Real.besselJNatZero l.natAbs n :=
      Real.strictMono_besselJNatZero l.natAbs hlt_n
    have hmem : Real.besselJNatZero l.natAbs (k + 1) / Real.besselJNatZero l.natAbs n ∈
        Set.Ioo (0 : ℝ) 1 := ⟨div_pos hμk_pos hμn, (div_lt_one hμn).mpr hμk_lt⟩
    have hr_pos : 0 < asympRadialNode α l n k := by
      rw [asympRadialNode_apply]
      by_contra hle
      rw [not_lt] at hle
      have hmono := (erfPhaseFun_strictMono hα).monotone hle
      rw [erfPhaseFun_comp_erfPhaseInverse hα ⟨by linarith [hmem.1], hmem.2⟩,
        erfPhaseFun_zero] at hmono
      linarith [hmem.1]
    refine ⟨hr_pos, (asympRadialPart_eq_zero_iff hα l hn hr_pos).mpr ⟨k + 1, by omega, hlt_n, rfl⟩⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Set.mem_Iio] at hk₁ hk₂
    rw [asympRadialNode_apply, asympRadialNode_apply] at heq
    have hg := congrArg (erfPhaseFun α) heq
    have hmem₁ : Real.besselJNatZero l.natAbs (k₁ + 1) / Real.besselJNatZero l.natAbs n ∈
        Set.Ioo (-1 : ℝ) 1 := by
      have hp := Real.besselJNatZero_pos l.natAbs (by omega : 1 ≤ k₁ + 1)
      have hl := Real.strictMono_besselJNatZero l.natAbs (by omega : k₁ + 1 < n)
      exact ⟨by linarith [div_pos hp hμn], (div_lt_one hμn).mpr hl⟩
    have hmem₂ : Real.besselJNatZero l.natAbs (k₂ + 1) / Real.besselJNatZero l.natAbs n ∈
        Set.Ioo (-1 : ℝ) 1 := by
      have hp := Real.besselJNatZero_pos l.natAbs (by omega : 1 ≤ k₂ + 1)
      have hl := Real.strictMono_besselJNatZero l.natAbs (by omega : k₂ + 1 < n)
      exact ⟨by linarith [div_pos hp hμn], (div_lt_one hμn).mpr hl⟩
    rw [erfPhaseFun_comp_erfPhaseInverse hα hmem₁,
      erfPhaseFun_comp_erfPhaseInverse hα hmem₂] at hg
    have hμ_eq := mul_right_cancel₀ (inv_ne_zero hμn.ne') hg
    have hinj := (Real.strictMono_besselJNatZero l.natAbs).injective hμ_eq
    omega
  · rintro r ⟨hr_pos, hr_zero⟩
    obtain ⟨m, hm1, hm_lt, rfl⟩ := (asympRadialPart_eq_zero_iff hα l hn hr_pos).mp hr_zero
    refine ⟨m - 1, Set.mem_Iio.mpr (by omega), ?_⟩
    rw [asympRadialNode_apply, Nat.sub_add_cancel hm1]

/-- Exact radial node count: the `n`-th asymptotic natural orbital (`n ≥ 1`) has `n - 1` positive
radial nodes (Section 3, L180, L333). -/
theorem asympRadialPart_zeroSet_ncard {α : ℝ} (hα : -2 < α) (l : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    {r : ℝ | 0 < r ∧ asympRadialPart α l n r = 0}.ncard = n - 1 := by
  rw [← (asympRadialPart_zeroSet_bijOn hα l hn).ncard_eq,
    show (Set.Iio (n - 1) : Set ℕ) = (Finset.range (n - 1) : Set ℕ) by ext; simp,
    Set.ncard_coe_finset, Finset.card_range]

/-- Finite positive origin limit of the `l = 0` radial orbital `asympRadialPart α 0 n` as
`r → 0⁺`. -/
theorem tendsto_asympRadialPart_zero_nhdsGT_zero {α : ℝ} (hα : -2 < α) (n : ℕ) :
    Tendsto (asympRadialPart α 0 n) (𝓝[>] 0)
      (𝓝 (asympNormConst α 0 n * Real.sqrt (2 / Real.sqrt (Real.pi * (α + 2))))) := by
  have hg := (tendsto_erfPhaseFun_div_nhdsGT_zero hα).sqrt
  have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-(r ^ 2) / (2 * (α + 2)))) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun r : ℝ ↦ Real.exp (-(r ^ 2) / (2 * (α + 2)))) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hJ : Tendsto (fun r : ℝ ↦
      Real.besselJ ((0 : ℤ) : ℝ) (Real.besselJNatZero 0 n * erfPhaseFun α r)) (𝓝[>] 0) (𝓝 1) := by
    have hJcont : Continuous (Real.besselJ ((0 : ℕ) : ℝ)) := by
      simpa using Real.continuous_besselJ_int 0
    have herf : Continuous (erfPhaseFun α) := by
      have h_eq : erfPhaseFun α = fun r ↦ TauCeti.Real.erf (r / Real.sqrt (α + 2)) := by
        ext r; exact erfPhaseFun_apply α r
      rw [h_eq]
      exact (continuous_iff_continuousAt.mpr fun x ↦
        (TauCeti.Real.hasDerivAt_erf x).continuousAt).comp
        (continuous_id.div_const (Real.sqrt (α + 2)))
    have hcont : Continuous (fun r : ℝ ↦
        Real.besselJ ((0 : ℕ) : ℝ) (Real.besselJNatZero 0 n * erfPhaseFun α r)) :=
      hJcont.comp (continuous_const.mul herf)
    have h0 : Real.besselJ ((0 : ℕ) : ℝ) (Real.besselJNatZero 0 n * erfPhaseFun α 0) = 1 := by
      rw [erfPhaseFun_zero, mul_zero, Real.besselJ_natCast_eq_pow_mul_besselJReduced,
        zero_div, pow_zero, one_mul, zero_pow two_ne_zero, Real.besselJReduced_zero,
        Nat.factorial_zero, Nat.cast_one, inv_one]
    have ht : Tendsto (fun r : ℝ ↦
        Real.besselJ ((0 : ℕ) : ℝ) (Real.besselJNatZero 0 n * erfPhaseFun α r))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have ht' := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [h0] at ht'
    simpa only [Int.cast_zero, Nat.cast_zero] using ht
  have hprod := (((hg.const_mul (asympNormConst α 0 n)).mul hexp).mul hJ)
  rw [mul_one, mul_one] at hprod
  exact hprod.congr fun r ↦ (asympRadialPart_apply α 0 n r).symm

/-- Erratum verification for Fig. 4 caption: the `l = 0` orbitals for `n = 1`
and `n = 6` have `0` and `5` positive radial nodes respectively (and strictly positive limit as
`r → 0⁺`), rather than `n` axis crossings as stated in the Fig. 4 caption. -/
theorem erratum_fig4_caption_node_count {α : ℝ} (hα : -2 < α) :
    {r : ℝ | 0 < r ∧ asympRadialPart α 0 1 r = 0}.ncard = 0 ∧
      {r : ℝ | 0 < r ∧ asympRadialPart α 0 1 r = 0}.ncard ≠ 1 ∧
      {r : ℝ | 0 < r ∧ asympRadialPart α 0 6 r = 0}.ncard = 5 ∧
      {r : ℝ | 0 < r ∧ asympRadialPart α 0 6 r = 0}.ncard ≠ 6 ∧
      (∀ n : ℕ, 1 ≤ n →
        0 < asympNormConst α 0 n * Real.sqrt (2 / Real.sqrt (Real.pi * (α + 2)))) := by
  have h1 := asympRadialPart_zeroSet_ncard hα 0 (le_refl 1)
  have h6 := asympRadialPart_zeroSet_ncard hα 0 (by omega : 1 ≤ 6)
  refine ⟨h1, by omega, h6, by omega, fun n hn ↦ ?_⟩
  have hα2 : 0 < α + 2 := by linarith
  exact mul_pos (asympNormConst_pos hα 0 hn)
    (Real.sqrt_pos.mpr (div_pos two_pos (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hα2))))

/-! ### Exact `L²(ℂ)` orthonormality and Eq. (32) erratum -/

/-- Exact `L²(ℂ)` orthonormality of the asymptotic natural orbitals `\phi_{nl}(z)` across all
angular momentum sectors `l₁, l₂ : ℤ` and indices `n₁, n₂ ≥ 1` (Eqs. (30), (38)). -/
theorem integral_conj_asympNaturalOrbital_mul {α : ℝ} (hα : -2 < α) (l₁ l₂ : ℤ) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    (∫ z : ℂ, starRingEnd ℂ (asympNaturalOrbital α l₁ n₁ z) * asympNaturalOrbital α l₂ n₂ z) =
      if l₁ = l₂ ∧ n₁ = n₂ then 1 else 0 := by
  let ψ : ℤ → ℕ → ℝ → ℝ := fun l n r ↦
    asympAmplitude α l n r * Real.besselJ (l : ℝ) (Real.besselJNatZero l.natAbs n * erfPhaseFun α r)
  have hsec : ∀ l n z, asympNaturalOrbital α l n z =
      sectorOrbital l (fun r ↦ (ψ l n r : ℂ)) z := fun l n z ↦ by
    simpa [ψ] using asympNaturalOrbital_eq_sectorOrbital α l n z
  simp_rw [hsec]
  rw [sectorOrbital_inner_eq_radial l₁ l₂ (ψ l₁ n₁) (ψ l₂ n₂)]
  by_cases hl : l₁ = l₂
  · subst hl
    simp only [true_and, ↓reduceIte]
    have hα2 : 0 < α + 2 := by linarith
    have hsq_pos : 0 < Real.sqrt (Real.pi * (α + 2)) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos hα2)
    have hint_eq : (∫ r in Set.Ioi (0 : ℝ), r * ψ l₁ n₁ r * ψ l₁ n₂ r * Real.exp (-r ^ 2)) =
        (asympNormConst α l₁ n₁ * asympNormConst α l₁ n₂ *
          (Real.sqrt (Real.pi * (α + 2)) / 2)) *
          ∫ r in Set.Ioi (0 : ℝ),
            deriv (erfPhaseFun α) r *
              (erfPhaseFun α r *
                Real.besselJ (l₁ : ℝ) (Real.besselJNatZero l₁.natAbs n₁ * erfPhaseFun α r) *
                Real.besselJ (l₁ : ℝ) (Real.besselJNatZero l₁.natAbs n₂ * erfPhaseFun α r)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      have hd : deriv (erfPhaseFun α) r =
          2 / Real.sqrt (Real.pi * (α + 2)) * Real.exp (-r ^ 2 / (α + 2)) :=
        (hasDerivAt_erfPhaseFun hα r).deriv
      have hsq_erf : Real.sqrt (erfPhaseFun α r / r) * Real.sqrt (erfPhaseFun α r / r) =
          erfPhaseFun α r / r :=
        Real.mul_self_sqrt (div_nonneg (erfPhaseFun_pos hα hr).le hr.le)
      have hexp : Real.exp (-(r ^ 2) / (2 * (α + 2))) * Real.exp (r ^ 2 / 2) *
          (Real.exp (-(r ^ 2) / (2 * (α + 2))) * Real.exp (r ^ 2 / 2)) * Real.exp (-r ^ 2) =
          Real.exp (-r ^ 2 / (α + 2)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; field_simp [hα2.ne']; ring
      have hprod : r * (Real.sqrt (erfPhaseFun α r / r) * Real.sqrt (erfPhaseFun α r / r)) =
          erfPhaseFun α r := by
        rw [hsq_erf, mul_div_cancel₀ _ hr.ne']
      calc r * ψ l₁ n₁ r * ψ l₁ n₂ r * Real.exp (-r ^ 2)
          = asympNormConst α l₁ n₁ * asympNormConst α l₁ n₂ *
              (r * (Real.sqrt (erfPhaseFun α r / r) * Real.sqrt (erfPhaseFun α r / r))) *
              (Real.exp (-(r ^ 2) / (2 * (α + 2))) * Real.exp (r ^ 2 / 2) *
                (Real.exp (-(r ^ 2) / (2 * (α + 2))) * Real.exp (r ^ 2 / 2)) * Real.exp (-r ^ 2)) *
              Real.besselJ (l₁ : ℝ) (Real.besselJNatZero l₁.natAbs n₁ * erfPhaseFun α r) *
              Real.besselJ (l₁ : ℝ) (Real.besselJNatZero l₁.natAbs n₂ * erfPhaseFun α r) := by
            dsimp [ψ]; rw [asympAmplitude_apply, asympAmplitude_apply]; ring
        _ = asympNormConst α l₁ n₁ * asympNormConst α l₁ n₂ *
              (Real.sqrt (Real.pi * (α + 2)) / 2) *
              (deriv (erfPhaseFun α) r * (erfPhaseFun α r *
                Real.besselJ (l₁ : ℝ) (Real.besselJNatZero l₁.natAbs n₁ * erfPhaseFun α r) *
                Real.besselJ (l₁ : ℝ) (Real.besselJNatZero l₁.natAbs n₂ * erfPhaseFun α r))) := by
            rw [hprod, hexp, hd]
            field_simp [hsq_pos.ne']
    have hcov : (∫ r in Set.Ioi (0 : ℝ),
        deriv (erfPhaseFun α) r * (erfPhaseFun α r *
          Real.besselJ (l₁ : ℝ) (Real.besselJNatZero l₁.natAbs n₁ * erfPhaseFun α r) *
          Real.besselJ (l₁ : ℝ) (Real.besselJNatZero l₁.natAbs n₂ * erfPhaseFun α r))) =
        ∫ u in Set.Ioo (0 : ℝ) 1,
          u * Real.besselJ (l₁ : ℝ) (Real.besselJNatZero l₁.natAbs n₁ * u) *
            Real.besselJ (l₁ : ℝ) (Real.besselJNatZero l₁.natAbs n₂ * u) := by
      have hcov' := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        (s := Set.Ioi (0 : ℝ)) (f := erfPhaseFun α) (f' := deriv (erfPhaseFun α))
        (g := fun u : ℝ ↦
          u * Real.besselJ (l₁ : ℝ) (Real.besselJNatZero l₁.natAbs n₁ * u) *
            Real.besselJ (l₁ : ℝ) (Real.besselJNatZero l₁.natAbs n₂ * u))
        measurableSet_Ioi
        (fun r _ ↦ (hasDerivAt_erfPhaseFun hα r).hasDerivWithinAt.congr_deriv
          (hasDerivAt_erfPhaseFun hα r).deriv.symm)
        ((erfPhaseFun_strictMono hα).strictMonoOn (Set.Ioi 0)).injOn
      rw [erfPhaseFun_image_Ioi hα] at hcov'
      rw [hcov']
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      have hd_pos : 0 < deriv (erfPhaseFun α) r := by
        rw [(hasDerivAt_erfPhaseFun hα r).deriv]
        positivity
      rw [smul_eq_mul, abs_of_pos hd_pos]
    have hint_unit : (∫ u in Set.Ioo (0 : ℝ) 1,
        u * Real.besselJ (l₁ : ℝ) (Real.besselJNatZero l₁.natAbs n₁ * u) *
          Real.besselJ (l₁ : ℝ) (Real.besselJNatZero l₁.natAbs n₂ * u)) =
        if n₁ = n₂ then
          (deriv (Real.besselJ (l₁.natAbs : ℝ)) (Real.besselJNatZero l₁.natAbs n₁)) ^ 2 / 2
        else 0 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      exact integral_mul_besselJNatZero_int_mul_eq l₁ hn₁ hn₂
    rw [hint_eq, hcov, hint_unit]
    by_cases hn : n₁ = n₂
    · subst hn
      simp only [↓reduceIte, asympNormConst_apply, abs_deriv_besselJ_int_besselJNatZero]
      have hJ_ne : |deriv (Real.besselJ (l₁.natAbs : ℝ)) (Real.besselJNatZero l₁.natAbs n₁)| ≠ 0 :=
        abs_ne_zero.mpr (Real.deriv_besselJ_besselJNatZero_ne_zero l₁.natAbs hn₁)
      have hsq_sqrt : Real.sqrt (2 / (Real.pi * Real.sqrt (Real.pi * (α + 2)))) ^ 2 =
          2 / (Real.pi * Real.sqrt (Real.pi * (α + 2))) :=
        Real.sq_sqrt (div_nonneg zero_le_two (mul_nonneg Real.pi_pos.le hsq_pos.le))
      have hval : 2 * Real.pi * ((1 / |deriv (Real.besselJ (l₁.natAbs : ℝ))
              (Real.besselJNatZero l₁.natAbs n₁)| *
            Real.sqrt (2 / (Real.pi * Real.sqrt (Real.pi * (α + 2))))) *
            (1 / |deriv (Real.besselJ (l₁.natAbs : ℝ)) (Real.besselJNatZero l₁.natAbs n₁)| *
            Real.sqrt (2 / (Real.pi * Real.sqrt (Real.pi * (α + 2))))) *
            (Real.sqrt (Real.pi * (α + 2)) / 2) *
            ((deriv (Real.besselJ (l₁.natAbs : ℝ)) (Real.besselJNatZero l₁.natAbs n₁)) ^ 2 /
              2)) = 1 := by
        have hmul_sq :
            Real.sqrt (2 / (Real.pi * Real.sqrt (Real.pi * (α + 2)))) *
              Real.sqrt (2 / (Real.pi * Real.sqrt (Real.pi * (α + 2)))) =
              2 / (Real.pi * Real.sqrt (Real.pi * (α + 2))) := by
          rw [← sq, hsq_sqrt]
        have habs_sq :
            |deriv (Real.besselJ (l₁.natAbs : ℝ)) (Real.besselJNatZero l₁.natAbs n₁)| ^ 2 =
              (deriv (Real.besselJ (l₁.natAbs : ℝ)) (Real.besselJNatZero l₁.natAbs n₁)) ^ 2 :=
          sq_abs _
        calc 2 * Real.pi * ((1 / |deriv (Real.besselJ (l₁.natAbs : ℝ))
                  (Real.besselJNatZero l₁.natAbs n₁)| *
                Real.sqrt (2 / (Real.pi * Real.sqrt (Real.pi * (α + 2))))) *
                (1 / |deriv (Real.besselJ (l₁.natAbs : ℝ)) (Real.besselJNatZero l₁.natAbs n₁)| *
                Real.sqrt (2 / (Real.pi * Real.sqrt (Real.pi * (α + 2))))) *
                (Real.sqrt (Real.pi * (α + 2)) / 2) *
                ((deriv (Real.besselJ (l₁.natAbs : ℝ)) (Real.besselJNatZero l₁.natAbs n₁)) ^ 2 /
                  2))
            = 2 * Real.pi * ((1 / |deriv (Real.besselJ (l₁.natAbs : ℝ))
                  (Real.besselJNatZero l₁.natAbs n₁)| ^ 2) *
                (Real.sqrt (2 / (Real.pi * Real.sqrt (Real.pi * (α + 2)))) *
                  Real.sqrt (2 / (Real.pi * Real.sqrt (Real.pi * (α + 2))))) *
                (Real.sqrt (Real.pi * (α + 2)) / 2) *
                ((deriv (Real.besselJ (l₁.natAbs : ℝ)) (Real.besselJNatZero l₁.natAbs n₁)) ^ 2 /
                  2)) := by ring
          _ = 2 * Real.pi * ((1 / (deriv (Real.besselJ (l₁.natAbs : ℝ))
                  (Real.besselJNatZero l₁.natAbs n₁)) ^ 2) *
                (2 / (Real.pi * Real.sqrt (Real.pi * (α + 2)))) *
                (Real.sqrt (Real.pi * (α + 2)) / 2) *
                ((deriv (Real.besselJ (l₁.natAbs : ℝ)) (Real.besselJNatZero l₁.natAbs n₁)) ^ 2 /
                  2)) := by rw [habs_sq, hmul_sq]
          _ = 1 := by
            have hd2 : deriv (Real.besselJ (l₁.natAbs : ℝ))
                (Real.besselJNatZero l₁.natAbs n₁) ≠ 0 :=
              Real.deriv_besselJ_besselJNatZero_ne_zero l₁.natAbs hn₁
            field_simp [Real.pi_ne_zero, hsq_pos.ne', hd2]
      rw [hval, Complex.ofReal_one]
    · simp [hn]
  · simp [hl]

/-- Erratum verification for Eq. (32): with `f_{nl}` and `\mathcal{C}_{nl}`
from Eqs. (35)–(36), `\sqrt{r e^{-r^2} / (g(r) g'(r))} f_{nl}(r)` equals
`\mathcal{C}_{nl} \sqrt{\mathcal{I}_\infty(\alpha)}`, and strictly exceeds `\mathcal{C}_{nl}`
whenever `0 ≤ α`. -/
theorem erratum_eq32_missing_tail_factor {α : ℝ} (hα : -2 < α) (l : ℤ) {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr : 0 < r) :
    Real.sqrt (r * Real.exp (-r ^ 2) / (erfPhaseFun α r * deriv (erfPhaseFun α) r)) *
        asympAmplitude α l n r =
      asympNormConst α l n * Real.sqrt (gaussianTailIntegral α) ∧
      (0 ≤ α →
        Real.sqrt (r * Real.exp (-r ^ 2) / (erfPhaseFun α r * deriv (erfPhaseFun α) r)) *
          asympAmplitude α l n r ≠ asympNormConst α l n) := by
  have hα2 : 0 < α + 2 := by linarith
  have hsq_pos : 0 < Real.sqrt (Real.pi * (α + 2)) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos hα2)
  have hd : deriv (erfPhaseFun α) r =
      2 / Real.sqrt (Real.pi * (α + 2)) * Real.exp (-r ^ 2 / (α + 2)) :=
    (hasDerivAt_erfPhaseFun hα r).deriv
  have hg : 0 < erfPhaseFun α r := erfPhaseFun_pos hα hr
  have hident : Real.sqrt (r * Real.exp (-r ^ 2) / (erfPhaseFun α r * deriv (erfPhaseFun α) r)) *
      asympAmplitude α l n r =
      asympNormConst α l n * Real.sqrt (gaussianTailIntegral α) := by
    rw [asympAmplitude_apply, hd, gaussianTailIntegral_eq hα]
    have hexp_sq : Real.exp (-(r ^ 2)) / Real.exp (-r ^ 2 / (α + 2)) =
        (Real.exp (r ^ 2 / (2 * (α + 2))) * Real.exp (-(r ^ 2 / 2))) ^ 2 := by
      rw [← Real.exp_sub, ← Real.exp_add, ← Real.exp_nat_mul]
      congr 1; push_cast; field_simp [hα2.ne']; ring
    have h1 : r * Real.exp (-r ^ 2) /
        (erfPhaseFun α r * (2 / Real.sqrt (Real.pi * (α + 2)) * Real.exp (-r ^ 2 / (α + 2)))) *
        (erfPhaseFun α r / r) =
        (Real.sqrt (Real.pi * (α + 2)) / 2) *
          (Real.exp (-(r ^ 2)) / Real.exp (-r ^ 2 / (α + 2))) := by
      have hrexp : Real.exp (-r ^ 2 / (α + 2)) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hr.ne', hg.ne', hsq_pos.ne', hrexp]
    have hexp_prod : Real.sqrt (Real.exp (-(r ^ 2)) / Real.exp (-r ^ 2 / (α + 2))) *
        Real.exp (-(r ^ 2) / (2 * (α + 2))) * Real.exp (r ^ 2 / 2) = 1 := by
      rw [hexp_sq, Real.sqrt_sq (by positivity), mul_assoc, ← Real.exp_add, ← Real.exp_add]
      have hzero : r ^ 2 / (2 * (α + 2)) + -(r ^ 2 / 2) +
          (-(r ^ 2) / (2 * (α + 2)) + r ^ 2 / 2) = 0 := by ring
      rw [← Real.exp_add]
      convert Real.exp_zero using 2
    calc Real.sqrt (r * Real.exp (-r ^ 2) /
          (erfPhaseFun α r * (2 / Real.sqrt (Real.pi * (α + 2)) * Real.exp (-r ^ 2 / (α + 2))))) *
          (asympNormConst α l n * Real.sqrt (erfPhaseFun α r / r) *
            Real.exp (-(r ^ 2) / (2 * (α + 2))) * Real.exp (r ^ 2 / 2))
        = asympNormConst α l n *
            (Real.sqrt (r * Real.exp (-r ^ 2) / (erfPhaseFun α r *
                (2 / Real.sqrt (Real.pi * (α + 2)) * Real.exp (-r ^ 2 / (α + 2))))) *
              Real.sqrt (erfPhaseFun α r / r)) *
            Real.exp (-(r ^ 2) / (2 * (α + 2))) * Real.exp (r ^ 2 / 2) := by ring
      _ = asympNormConst α l n *
            Real.sqrt ((Real.sqrt (Real.pi * (α + 2)) / 2) *
              (Real.exp (-(r ^ 2)) / Real.exp (-r ^ 2 / (α + 2)))) *
            Real.exp (-(r ^ 2) / (2 * (α + 2))) * Real.exp (r ^ 2 / 2) := by
          rw [← Real.sqrt_mul (by positivity), h1]
      _ = asympNormConst α l n * Real.sqrt (Real.sqrt (Real.pi * (α + 2)) / 2) *
            (Real.sqrt (Real.exp (-(r ^ 2)) / Real.exp (-r ^ 2 / (α + 2))) *
              Real.exp (-(r ^ 2) / (2 * (α + 2))) * Real.exp (r ^ 2 / 2)) := by
          rw [Real.sqrt_mul (by positivity)]; ring
      _ = asympNormConst α l n * Real.sqrt (Real.sqrt (Real.pi * (α + 2)) / 2) := by
          rw [hexp_prod, mul_one]
  refine ⟨hident, fun hα0 ↦ ?_⟩
  rw [hident]
  have hc_pos := asympNormConst_pos hα l hn
  have htail_gt : 1 < Real.sqrt (gaussianTailIntegral α) := by
    rw [gaussianTailIntegral_eq hα]
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [one_pow, lt_div_iff₀ zero_lt_two]
    refine Real.lt_sqrt_of_sq_lt ?_
    nlinarith [Real.pi_gt_three]
  intro heq
  have hmul : asympNormConst α l n * 1 =
      asympNormConst α l n * Real.sqrt (gaussianTailIntegral α) := by
    linarith
  exact htail_gt.ne (mul_left_cancel₀ hc_pos.ne' hmul)

/-! ### Asymptotic natural amplitudes and `D(α)` (Eqs. (34), (37), Table 1) -/

/-- Asymptotic natural amplitude `\sigma_{nl}` obtained by solving Eq. (34) for a given cusp
coupling constant `B`. -/
noncomputable def asympNaturalAmplitudeOfCoupling (B α : ℝ) (l : ℤ) (n : ℕ) : ℝ :=
  -cuspPhaseCoupling B α * (gaussianTailIntegral α / Real.besselJNatZero l.natAbs n) ^ (α + 2)

@[simp]
theorem asympNaturalAmplitudeOfCoupling_apply (B α : ℝ) (l : ℤ) (n : ℕ) :
    asympNaturalAmplitudeOfCoupling B α l n =
      -cuspPhaseCoupling B α *
        (gaussianTailIntegral α / Real.besselJNatZero l.natAbs n) ^ (α + 2) := by
  unfold asympNaturalAmplitudeOfCoupling; rfl

/-- Asymptotic natural amplitude `\sigma_{nl}` using the corrected cusp coupling constant
`2 \mathcal{B}(\alpha)` (`cuspCouplingConstTrue α`). -/
noncomputable def asympNaturalAmplitude (α : ℝ) (l : ℤ) (n : ℕ) : ℝ :=
  asympNaturalAmplitudeOfCoupling (cuspCouplingConstTrue α) α l n

@[simp]
theorem asympNaturalAmplitude_apply (α : ℝ) (l : ℤ) (n : ℕ) :
    asympNaturalAmplitude α l n =
      asympNaturalAmplitudeOfCoupling (cuspCouplingConstTrue α) α l n := by
  unfold asympNaturalAmplitude; rfl

/-- Closed-form power-law prefactor `\mathcal{D}(\alpha)` in Eq. (37):
`\mathcal{D}(\alpha) = \frac{(2\pi)^{-\alpha/2} (\alpha+2)^{\alpha/2+1}}
{\sin(\pi\alpha/2) \Gamma(-\alpha/2)^2 \sqrt{\Gamma(\alpha+1)}}`. -/
noncomputable def naturalAmplitudeLimitConst (α : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(α / 2)) * (α + 2) ^ (α / 2 + 1) /
    (Real.sin (Real.pi * α / 2) * Real.Gamma (-(α / 2)) ^ 2 * Real.sqrt (Real.Gamma (α + 1)))

@[simp]
theorem naturalAmplitudeLimitConst_apply (α : ℝ) :
    naturalAmplitudeLimitConst α =
      (2 * Real.pi) ^ (-(α / 2)) * (α + 2) ^ (α / 2 + 1) /
        (Real.sin (Real.pi * α / 2) * Real.Gamma (-(α / 2)) ^ 2 *
          Real.sqrt (Real.Gamma (α + 1))) := by
  unfold naturalAmplitudeLimitConst; rfl

private lemma cuspCouplingConst_pos_of_Ioo {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < cuspCouplingConst α := by
  have hg1 : Real.Gamma (-(1 + α) / 2) < 0 := by
    have hrec := Real.Gamma_add_one (s := -(1 + α) / 2) (by linarith)
    have hpos : 0 < Real.Gamma (-(1 + α) / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
    nlinarith
  have hg2 : Real.Gamma (-α / 2) < 0 := by
    have hrec := Real.Gamma_add_one (s := -α / 2) (by linarith)
    have hpos : 0 < Real.Gamma (-α / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
    nlinarith
  have hquot : 0 < Real.Gamma (-(1 + α) / 2) / (2 * Real.Gamma (-α / 2)) :=
    div_pos_of_neg_of_neg hg1 (by linarith)
  have hsqrt : 0 < Real.sqrt (1 / ((2 : ℝ) ^ α * Real.pi * Real.Gamma (α + 1))) :=
    Real.sqrt_pos.mpr (div_pos one_pos
      (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos α) Real.pi_pos)
        (Real.Gamma_pos_of_pos (by linarith))))
  rw [cuspCouplingConst_apply]
  exact mul_pos hsqrt hquot

private lemma cuspPhaseCoupling_true_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < cuspPhaseCoupling (cuspCouplingConstTrue α) α := by
  have hB : 0 < cuspCouplingConstTrue α := by
    rw [cuspCouplingConstTrue_apply]
    exact mul_pos two_pos (cuspCouplingConst_pos_of_Ioo hα0 hα1)
  have hcos : 0 < Real.cos (Real.pi * α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hG : 0 < Real.Gamma (α + 2) := Real.Gamma_pos_of_pos (by linarith)
  rw [cuspPhaseCoupling_apply]
  positivity

/-- The asymptotic natural amplitude `asympNaturalAmplitude α l n` satisfies the reduced consistency
equation `reducedConsistencyEq` with phase `erfPhaseInverse α` on `u₁ ∈ (0, 1)` (Eq. (34)). -/
theorem asympNaturalAmplitude_solves_consistency {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (l : ℤ)
    {n : ℕ} (hn : 1 ≤ n) :
    ∀ u₁ ∈ Set.Ioo (0 : ℝ) 1,
      reducedConsistencyEq α (Real.besselJNatZero l.natAbs n)
        (asympNaturalAmplitude α l n) (cuspCouplingConstTrue α)
        (asympAmplitude α l n) (erfPhaseInverse α) u₁ := by
  have hα2 : 0 < α + 2 := by linarith
  have hμ_pos : 0 < Real.besselJNatZero l.natAbs n := Real.besselJNatZero_pos l.natAbs hn
  have htail_pos : 0 < gaussianTailIntegral α := by
    rw [gaussianTailIntegral_eq (by linarith)]; positivity
  have hC_pos := cuspPhaseCoupling_true_pos hα0 hα1
  have hB_ne : cuspCouplingConstTrue α ≠ 0 := by
    rw [cuspCouplingConstTrue_apply]
    exact (mul_pos two_pos (cuspCouplingConst_pos_of_Ioo hα0 hα1)).ne'
  have hσ_neg : asympNaturalAmplitude α l n < 0 := by
    rw [asympNaturalAmplitude_apply, asympNaturalAmplitudeOfCoupling_apply]
    have hp : 0 < (gaussianTailIntegral α / Real.besselJNatZero l.natAbs n) ^ (α + 2) := by
      positivity
    nlinarith
  have hpos : 0 < -cuspPhaseCoupling (cuspCouplingConstTrue α) α / asympNaturalAmplitude α l n :=
    div_pos_of_neg_of_neg (neg_lt_zero.mpr hC_pos) hσ_neg
  have hκ_eq : Real.besselJNatZero l.natAbs n =
      (-cuspPhaseCoupling (cuspCouplingConstTrue α) α / asympNaturalAmplitude α l n) ^
          (1 / (α + 2)) *
        gaussianTailIntegral α := by
    have hdiv : -cuspPhaseCoupling (cuspCouplingConstTrue α) α / asympNaturalAmplitude α l n =
        (Real.besselJNatZero l.natAbs n / gaussianTailIntegral α) ^ (α + 2) := by
      rw [asympNaturalAmplitude_apply, asympNaturalAmplitudeOfCoupling_apply,
        Real.div_rpow hμ_pos.le htail_pos.le, Real.div_rpow htail_pos.le hμ_pos.le]
      have h1 : (Real.besselJNatZero l.natAbs n) ^ (α + 2) ≠ 0 :=
        (Real.rpow_pos_of_pos hμ_pos _).ne'
      have h2 : (gaussianTailIntegral α) ^ (α + 2) ≠ 0 :=
        (Real.rpow_pos_of_pos htail_pos _).ne'
      field_simp [hC_pos.ne', h1, h2]
    rw [hdiv, ← Real.rpow_mul (div_pos hμ_pos htail_pos).le, mul_one_div_cancel hα2.ne',
      Real.rpow_one, div_mul_cancel₀ _ htail_pos.ne']
  exact reducedConsistencyEq_of_erfPhase (by linarith) hB_ne hμ_pos hpos hκ_eq _

/-- Positivity of `naturalAmplitudeLimitConst α` on `(0, 1]`. -/
theorem naturalAmplitudeLimitConst_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    0 < naturalAmplitudeLimitConst α := by
  have hsin : 0 < Real.sin (Real.pi * α / 2) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    nlinarith [Real.pi_pos]
  have hGneg : Real.Gamma (-(α / 2)) ≠ 0 := by
    have hrec := Real.Gamma_add_one (s := -(α / 2)) (by linarith)
    have hpos : 0 < Real.Gamma (-(α / 2) + 1) := Real.Gamma_pos_of_pos (by linarith)
    intro h0; rw [h0, mul_zero] at hrec; exact hpos.ne' hrec
  have hGsq : 0 < Real.Gamma (-(α / 2)) ^ 2 := sq_pos_of_ne_zero hGneg
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [naturalAmplitudeLimitConst_apply]
  positivity

/-- Exact Gamma/Legendre-duplication identity equating Eq. (34)'s prefactor (with corrected
cusp coupling `2 \mathcal{B}(\alpha)`) to `\mathcal{D}(\alpha)` in Eq. (37) (`0 < α < 1`). -/
theorem cuspPhaseCoupling_true_tail_eq_naturalAmplitudeLimitConst {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    cuspPhaseCoupling (cuspCouplingConstTrue α) α * (gaussianTailIntegral α / Real.pi) ^ (α + 2) =
      naturalAmplitudeLimitConst α := by
  have hα2 : 0 < α + 2 := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG_half : 0 < Real.Gamma ((α + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG_mhalf : 0 < Real.Gamma ((1 - α) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG_1half : 0 < Real.Gamma (1 + α / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hsin : 0 < Real.sin (Real.pi * α / 2) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    nlinarith [Real.pi_pos]
  have hcos : 0 < Real.cos (Real.pi * α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hrec1 : Real.Gamma (-(1 + α) / 2) = -(2 / (1 + α)) * Real.Gamma ((1 - α) / 2) := by
    have h := Real.Gamma_add_one (s := -(1 + α) / 2) (by linarith)
    rw [show -(1 + α) / 2 + 1 = (1 - α) / 2 by ring] at h
    field_simp [show 1 + α ≠ 0 by linarith] at h ⊢
    linarith
  have hrec2 : Real.Gamma (α + 2) = (α + 1) * Real.Gamma (α + 1) := by
    rw [show α + 2 = (α + 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hrefl1 : Real.Gamma ((1 + α) / 2) * Real.Gamma ((1 - α) / 2) =
      Real.pi / Real.cos (Real.pi * α / 2) := by
    have h := Real.Gamma_mul_Gamma_one_sub ((1 + α) / 2)
    rw [show 1 - (1 + α) / 2 = (1 - α) / 2 by ring,
      show Real.pi * ((1 + α) / 2) = Real.pi * α / 2 + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two] at h
    exact h
  have hrefl2 : Real.Gamma (-(α / 2)) * Real.Gamma (1 + α / 2) =
      -(Real.pi / Real.sin (Real.pi * α / 2)) := by
    have h := Real.Gamma_mul_Gamma_one_sub (-(α / 2))
    rw [show 1 - -(α / 2) = 1 + α / 2 by ring,
      show Real.pi * -(α / 2) = -(Real.pi * α / 2) by ring, Real.sin_neg, div_neg] at h
    exact h
  have hdup : Real.Gamma ((α + 1) / 2) * Real.Gamma (1 + α / 2) =
      Real.Gamma (α + 1) * (2 : ℝ) ^ (-α) * Real.sqrt Real.pi := by
    have h := Real.Gamma_mul_Gamma_add_half ((α + 1) / 2)
    rw [show (α + 1) / 2 + 1 / 2 = 1 + α / 2 by ring,
      show 2 * ((α + 1) / 2) = α + 1 by ring,
      show 1 - (α + 1) = -α by ring] at h
    exact h
  have hGneg_ne : Real.Gamma (-(α / 2)) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hrefl2
    exact (div_ne_zero hpi.ne' hsin.ne') (neg_eq_zero.mp hrefl2.symm)
  have hGamma_neg_half_eq :
      (Real.Gamma (-(1 + α) / 2) / Real.Gamma (-(α / 2))) * Real.Gamma (α + 2) *
          Real.cos (Real.pi * α / 2) =
        2 * (2 : ℝ) ^ α * Real.pi ^ (3 / 2 : ℝ) /
          (Real.sin (Real.pi * α / 2) * Real.Gamma (-(α / 2)) ^ 2) := by
    have h1 : Real.Gamma ((1 - α) / 2) * Real.cos (Real.pi * α / 2) =
        Real.pi / Real.Gamma ((α + 1) / 2) := by
      have hcomm : (1 + α) / 2 = (α + 1) / 2 := by ring
      rw [hcomm] at hrefl1
      refine (eq_div_iff hG_half.ne').mpr ?_
      calc Real.Gamma ((1 - α) / 2) * Real.cos (Real.pi * α / 2) * Real.Gamma ((α + 1) / 2)
          = (Real.Gamma ((α + 1) / 2) * Real.Gamma ((1 - α) / 2)) *
              Real.cos (Real.pi * α / 2) := by ring
        _ = Real.pi := by rw [hrefl1, div_mul_cancel₀ _ hcos.ne']
    have hinv_pair : (Real.Gamma ((α + 1) / 2) * Real.Gamma (-(α / 2)))⁻¹ =
        (Real.Gamma (-(α / 2)) * Real.Gamma (1 + α / 2)) /
          ((Real.Gamma ((α + 1) / 2) * Real.Gamma (1 + α / 2)) * Real.Gamma (-(α / 2)) ^ 2) := by
      field_simp [hG_half.ne', hGneg_ne, hG_1half.ne']
    have hpi_pow : Real.pi * Real.pi / Real.sqrt Real.pi = Real.pi ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc Real.pi * Real.pi / Real.pi ^ (1 / 2 : ℝ)
          = Real.pi ^ (1 : ℝ) * Real.pi ^ (1 : ℝ) * Real.pi ^ (-(1 / 2 : ℝ)) := by
            rw [Real.rpow_one, Real.rpow_neg hpi.le, div_eq_mul_inv]
        _ = Real.pi ^ ((1 : ℝ) + 1 + -(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hpi, ← Real.rpow_add hpi]
        _ = Real.pi ^ (3 / 2 : ℝ) := by norm_num
    have hsplit : (Real.Gamma (-(1 + α) / 2) / Real.Gamma (-(α / 2))) * Real.Gamma (α + 2) *
          Real.cos (Real.pi * α / 2) =
        (-(2 / (1 + α)) * (α + 1) * Real.Gamma (α + 1) * Real.pi) *
          (Real.Gamma ((α + 1) / 2) * Real.Gamma (-(α / 2)))⁻¹ := by
      rw [hrec1, hrec2]
      calc (-(2 / (1 + α)) * Real.Gamma ((1 - α) / 2) / Real.Gamma (-(α / 2))) *
            ((α + 1) * Real.Gamma (α + 1)) * Real.cos (Real.pi * α / 2)
          = (-(2 / (1 + α)) * (α + 1) * Real.Gamma (α + 1)) *
              (Real.Gamma ((1 - α) / 2) * Real.cos (Real.pi * α / 2)) *
              (Real.Gamma (-(α / 2)))⁻¹ := by ring
        _ = (-(2 / (1 + α)) * (α + 1) * Real.Gamma (α + 1)) *
              (Real.pi / Real.Gamma ((α + 1) / 2)) * (Real.Gamma (-(α / 2)))⁻¹ := by rw [h1]
        _ = (-(2 / (1 + α)) * (α + 1) * Real.Gamma (α + 1) * Real.pi) *
              (Real.Gamma ((α + 1) / 2) * Real.Gamma (-(α / 2)))⁻¹ := by
              rw [mul_inv]; ring
    rw [hsplit, hinv_pair, hrefl2, hdup]
    calc (-(2 / (1 + α)) * (α + 1) * Real.Gamma (α + 1) * Real.pi) *
          (-(Real.pi / Real.sin (Real.pi * α / 2)) /
            (Real.Gamma (α + 1) * (2 : ℝ) ^ (-α) * Real.sqrt Real.pi *
              Real.Gamma (-(α / 2)) ^ 2))
        = 2 * (Real.pi * Real.pi / Real.sqrt Real.pi) /
            (Real.sin (Real.pi * α / 2) * Real.Gamma (-(α / 2)) ^ 2 * (2 : ℝ) ^ (-α)) := by
          field_simp [show 1 + α ≠ 0 by linarith, hG1.ne', hsin.ne', hGneg_ne,
            (Real.sqrt_pos.mpr hpi).ne', (Real.rpow_pos_of_pos two_pos (-α)).ne']
          ring
      _ = 2 * (2 : ℝ) ^ α * Real.pi ^ (3 / 2 : ℝ) /
            (Real.sin (Real.pi * α / 2) * Real.Gamma (-(α / 2)) ^ 2) := by
          rw [hpi_pow, Real.rpow_neg two_pos.le]
          field_simp [(Real.rpow_pos_of_pos two_pos α).ne']
  have hsqrt_factor :
      Real.sqrt (1 / ((2 : ℝ) ^ α * Real.pi * Real.Gamma (α + 1))) =
        (2 : ℝ) ^ (-(α / 2)) * Real.pi ^ (-(1 / 2 : ℝ)) / Real.sqrt (Real.Gamma (α + 1)) := by
    have h2 : Real.sqrt ((2 : ℝ) ^ α) = (2 : ℝ) ^ (α / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le, mul_one_div]
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), h2, Real.sqrt_eq_rpow Real.pi, Real.rpow_neg two_pos.le,
      Real.rpow_neg hpi.le]
    field_simp [(Real.rpow_pos_of_pos two_pos (α / 2)).ne',
      (Real.rpow_pos_of_pos hpi (1 / 2)).ne', (Real.sqrt_pos.mpr hG1).ne']
  have htail_factor :
      (gaussianTailIntegral α / Real.pi) ^ (α + 2) =
        (1 / 4 : ℝ) * (2 : ℝ) ^ (-α) * Real.pi ^ (-(1 + α / 2)) * (α + 2) ^ (α / 2 + 1) := by
    rw [gaussianTailIntegral_eq (by linarith)]
    have hbase : Real.sqrt (Real.pi * (α + 2)) / 2 / Real.pi =
        (2 : ℝ)⁻¹ * Real.pi ^ (-(1 / 2 : ℝ)) * (α + 2) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul hpi.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      have hpi_inv : Real.pi ^ (1 / 2 : ℝ) / Real.pi = Real.pi ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hpi.le]
        calc Real.pi ^ (1 / 2 : ℝ) / Real.pi
            = Real.pi ^ (1 / 2 : ℝ) / (Real.pi ^ (1 / 2 : ℝ) * Real.pi ^ (1 / 2 : ℝ)) := by
              rw [← Real.rpow_add hpi, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num,
                Real.rpow_one]
          _ = (Real.pi ^ (1 / 2 : ℝ))⁻¹ := by
              field_simp [(Real.rpow_pos_of_pos hpi (1 / 2)).ne']
      calc Real.pi ^ (1 / 2 : ℝ) * (α + 2) ^ (1 / 2 : ℝ) / 2 / Real.pi
          = (2 : ℝ)⁻¹ * (Real.pi ^ (1 / 2 : ℝ) / Real.pi) * (α + 2) ^ (1 / 2 : ℝ) := by ring
        _ = _ := by rw [hpi_inv]
    rw [hbase, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le,
      ← Real.rpow_mul hpi.le, ← Real.rpow_mul hα2.le]
    have h2pow : (2 : ℝ) ^ (-(α + 2)) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-α) := by
      rw [show -(α + 2) = (-2 : ℝ) + (-α) by ring, Real.rpow_add two_pos]
      norm_num
    have hpipow : Real.pi ^ (-(1 / 2 : ℝ) * (α + 2)) = Real.pi ^ (-(1 + α / 2)) := by
      congr 1; ring
    have hapow : (α + 2) ^ ((1 / 2 : ℝ) * (α + 2)) = (α + 2) ^ (α / 2 + 1) := by
      congr 1; ring
    rw [h2pow, hpipow, hapow]
  rw [cuspPhaseCoupling_apply, cuspCouplingConstTrue_apply, cuspCouplingConst_apply,
    hsqrt_factor, htail_factor, naturalAmplitudeLimitConst_apply]
  have h2_comb : (2 : ℝ) ^ (-(α / 2)) * (2 : ℝ) ^ α * (2 : ℝ) ^ (-α) = (2 : ℝ) ^ (-(α / 2)) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1; ring
  have hpi_comb : Real.pi ^ (-(1 / 2 : ℝ)) * Real.pi ^ (3 / 2 : ℝ) * Real.pi ^ (-(1 + α / 2)) =
      Real.pi ^ (-(α / 2)) := by
    rw [← Real.rpow_add hpi, ← Real.rpow_add hpi]
    congr 1; ring
  have h2pi_eq : (2 : ℝ) ^ (-(α / 2)) * Real.pi ^ (-(α / 2)) = (2 * Real.pi) ^ (-(α / 2)) := by
    rw [← Real.mul_rpow two_pos.le hpi.le]
  rw [show -α / 2 = -(α / 2) by ring]
  calc 2 * (2 * ((2 : ℝ) ^ (-(α / 2)) * Real.pi ^ (-(1 / 2 : ℝ)) / Real.sqrt (Real.Gamma (α + 1)) *
          (Real.Gamma (-(1 + α) / 2) / (2 * Real.Gamma (-(α / 2)))))) *
        Real.Gamma (α + 2) * Real.cos (Real.pi * α / 2) *
        ((1 / 4 : ℝ) * (2 : ℝ) ^ (-α) * Real.pi ^ (-(1 + α / 2)) * (α + 2) ^ (α / 2 + 1))
      = 2 * ((Real.Gamma (-(1 + α) / 2) / Real.Gamma (-(α / 2))) * Real.Gamma (α + 2) *
          Real.cos (Real.pi * α / 2)) *
          ((2 : ℝ) ^ (-(α / 2)) * Real.pi ^ (-(1 / 2 : ℝ)) / Real.sqrt (Real.Gamma (α + 1))) *
          ((1 / 4 : ℝ) * (2 : ℝ) ^ (-α) * Real.pi ^ (-(1 + α / 2)) * (α + 2) ^ (α / 2 + 1)) := by
          ring
    _ = 2 * (2 * (2 : ℝ) ^ α * Real.pi ^ (3 / 2 : ℝ) /
          (Real.sin (Real.pi * α / 2) * Real.Gamma (-(α / 2)) ^ 2)) *
          ((2 : ℝ) ^ (-(α / 2)) * Real.pi ^ (-(1 / 2 : ℝ)) / Real.sqrt (Real.Gamma (α + 1))) *
          ((1 / 4 : ℝ) * (2 : ℝ) ^ (-α) * Real.pi ^ (-(1 + α / 2)) * (α + 2) ^ (α / 2 + 1)) := by
          rw [hGamma_neg_half_eq]
    _ = ((2 : ℝ) ^ (-(α / 2)) * (2 : ℝ) ^ α * (2 : ℝ) ^ (-α)) *
          (Real.pi ^ (-(1 / 2 : ℝ)) * Real.pi ^ (3 / 2 : ℝ) * Real.pi ^ (-(1 + α / 2))) *
          (α + 2) ^ (α / 2 + 1) /
          (Real.sin (Real.pi * α / 2) * Real.Gamma (-(α / 2)) ^ 2 *
            Real.sqrt (Real.Gamma (α + 1))) := by
          ring
    _ = (2 * Real.pi) ^ (-(α / 2)) * (α + 2) ^ (α / 2 + 1) /
          (Real.sin (Real.pi * α / 2) * Real.Gamma (-(α / 2)) ^ 2 *
            Real.sqrt (Real.Gamma (α + 1))) := by
          rw [h2_comb, hpi_comb, h2pi_eq]

private lemma tendsto_abs_asympNaturalAmplitudeOfCoupling_mul_rpow {B α : ℝ}
    (hB : 0 ≤ cuspPhaseCoupling B α) (hα2 : -2 < α) (l : ℤ) :
    Tendsto (fun n : ℕ ↦ |asympNaturalAmplitudeOfCoupling B α l n| * (n : ℝ) ^ (α + 2))
      atTop (𝓝 (cuspPhaseCoupling B α * (gaussianTailIntegral α / Real.pi) ^ (α + 2))) := by
  have hα2_pos : 0 < α + 2 := by linarith
  have htail_pos : 0 < gaussianTailIntegral α := by
    rw [gaussianTailIntegral_eq hα2]; positivity
  have hmcm := Real.tendsto_besselJNatZero_div_mul_pi_atTop l.natAbs
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) * Real.pi / Real.besselJNatZero l.natAbs n) ^ (α + 2))
      atTop (𝓝 1) := by
    have hdiv := hmcm.inv₀ one_ne_zero
    rw [inv_one] at hdiv
    have hcongr : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.pi / Real.besselJNatZero l.natAbs n)
        atTop (𝓝 1) :=
      hdiv.congr (fun n ↦ by simp [inv_div])
    have hrpow := hcongr.rpow_const (p := α + 2) (Or.inl one_ne_zero)
    simpa only [Real.one_rpow] using hrpow
  have hlim := hinv.const_mul (cuspPhaseCoupling B α * (gaussianTailIntegral α / Real.pi) ^ (α + 2))
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hμ_pos : 0 < Real.besselJNatZero l.natAbs n := Real.besselJNatZero_pos l.natAbs hn
  have hterm_nn : 0 ≤ cuspPhaseCoupling B α *
      (gaussianTailIntegral α / Real.besselJNatZero l.natAbs n) ^ (α + 2) :=
    mul_nonneg hB (Real.rpow_nonneg (div_pos htail_pos hμ_pos).le _)
  rw [asympNaturalAmplitudeOfCoupling_apply, neg_mul, abs_neg, abs_of_nonneg hterm_nn]
  have hrpow_id : (gaussianTailIntegral α / Real.besselJNatZero l.natAbs n) ^ (α + 2) *
      (n : ℝ) ^ (α + 2) =
      (gaussianTailIntegral α / Real.pi) ^ (α + 2) *
        ((n : ℝ) * Real.pi / Real.besselJNatZero l.natAbs n) ^ (α + 2) := by
    rw [← Real.mul_rpow (div_pos htail_pos hμ_pos).le hn_pos.le,
      ← Real.mul_rpow (div_pos htail_pos Real.pi_pos).le
        (div_pos (mul_pos hn_pos Real.pi_pos) hμ_pos).le]
    congr 1
    field_simp [Real.pi_ne_zero, hμ_pos.ne']
  calc cuspPhaseCoupling B α * (gaussianTailIntegral α / Real.pi) ^ (α + 2) *
        ((n : ℝ) * Real.pi / Real.besselJNatZero l.natAbs n) ^ (α + 2)
      = cuspPhaseCoupling B α *
          ((gaussianTailIntegral α / Real.pi) ^ (α + 2) *
            ((n : ℝ) * Real.pi / Real.besselJNatZero l.natAbs n) ^ (α + 2)) := by ring
    _ = cuspPhaseCoupling B α *
          ((gaussianTailIntegral α / Real.besselJNatZero l.natAbs n) ^ (α + 2) *
            (n : ℝ) ^ (α + 2)) := by rw [← hrpow_id]
    _ = cuspPhaseCoupling B α *
          (gaussianTailIntegral α / Real.besselJNatZero l.natAbs n) ^ (α + 2) *
          (n : ℝ) ^ (α + 2) := by ring

/-- Power-law asymptotic `\lim_{n \to \infty} |\sigma_{nl}| n^{\alpha + 2} = \mathcal{D}(\alpha)`
for `0 < α < 1` (, Eq. (37)). -/
theorem tendsto_asympNaturalAmplitude_mul_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (l : ℤ) :
    Tendsto (fun n : ℕ ↦ |asympNaturalAmplitude α l n| * (n : ℝ) ^ (α + 2))
      atTop (𝓝 (naturalAmplitudeLimitConst α)) := by
  have h := tendsto_abs_asympNaturalAmplitudeOfCoupling_mul_rpow
    (cuspPhaseCoupling_true_pos hα0 hα1).le (by linarith) l
  rw [cuspPhaseCoupling_true_tail_eq_naturalAmplitudeLimitConst hα0 hα1] at h
  exact h.congr fun n ↦ by simp [asympNaturalAmplitude_apply]

/-- Power-law decay of the natural occupation numbers `\nu_{nl} = \sigma_{nl}^2`:
`\lim_{n \to \infty} \sigma_{nl}^2 n^{4 + 2\alpha} = \mathcal{D}(\alpha)^2` (Abstract). -/
theorem tendsto_asympOccupationNumber_mul_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (l : ℤ) :
    Tendsto (fun n : ℕ ↦ (asympNaturalAmplitude α l n) ^ 2 * (n : ℝ) ^ (4 + 2 * α))
      atTop (𝓝 (naturalAmplitudeLimitConst α ^ 2)) := by
  have hsq := (tendsto_asympNaturalAmplitude_mul_rpow hα0 hα1 l).pow 2
  refine hsq.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [mul_pow, sq_abs, ← Real.rpow_natCast ((n : ℝ) ^ (α + 2)) 2, ← Real.rpow_mul hn_pos.le]
  congr 2; norm_num; ring

/-- Erratum verification for Eq. (34) vs Eq. (37): using the paper's printed cusp coupling
`\mathcal{B}(\alpha)` (which omits the factor of `2` from the second hypergeometric term in
`\eqref{eq:I_beta}`) yields half of the published constant `\mathcal{D}(\alpha) / 2`. -/
theorem erratum_cusp_factor_half_NA {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (l : ℤ) :
    Tendsto (fun n : ℕ ↦
        |asympNaturalAmplitudeOfCoupling (cuspCouplingConst α) α l n| * (n : ℝ) ^ (α + 2))
      atTop (𝓝 (naturalAmplitudeLimitConst α / 2)) ∧
      naturalAmplitudeLimitConst α / 2 ≠ naturalAmplitudeLimitConst α := by
  have hB : 0 ≤ cuspPhaseCoupling (cuspCouplingConst α) α := by
    have hc := cuspPhaseCoupling_true_pos hα0 hα1
    rw [cuspPhaseCoupling_apply, cuspCouplingConstTrue_apply] at hc
    rw [cuspPhaseCoupling_apply]
    linarith
  have hlim := tendsto_abs_asympNaturalAmplitudeOfCoupling_mul_rpow hB (by linarith) l
  have hhalf : cuspPhaseCoupling (cuspCouplingConst α) α *
      (gaussianTailIntegral α / Real.pi) ^ (α + 2) = naturalAmplitudeLimitConst α / 2 := by
    have htrue := cuspPhaseCoupling_true_tail_eq_naturalAmplitudeLimitConst hα0 hα1
    rw [cuspPhaseCoupling_apply, cuspCouplingConstTrue_apply] at htrue
    rw [cuspPhaseCoupling_apply]
    linarith
  rw [hhalf] at hlim
  exact ⟨hlim, fun heq ↦ (naturalAmplitudeLimitConst_pos hα0 hα1.le).ne' (by linarith)⟩

/-! ### Fermion endpoint `α = 1` (Table 1) and boson limit `α → 0⁺` -/

/-- Exact value of `\mathcal{D}(1) = 3 \sqrt{3} / (4 \pi \sqrt{2 \pi})` in Table 1. -/
theorem naturalAmplitudeLimitConst_one :
    naturalAmplitudeLimitConst 1 =
      3 * Real.sqrt 3 / (4 * Real.pi * Real.sqrt (2 * Real.pi)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hGneg : Real.Gamma (-(1 / 2 : ℝ)) = -2 * Real.sqrt Real.pi := by
    have h := Real.Gamma_add_one (s := -(1 / 2 : ℝ)) (by norm_num)
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h
    linarith
  have hG2 : Real.Gamma (1 + 1 : ℝ) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hnum1 : (2 * Real.pi) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (by positivity)]
  have hnum2 : (1 + 2 : ℝ) ^ (1 / 2 + 1 : ℝ) = 3 * Real.sqrt 3 := by
    rw [show (1 + 2 : ℝ) = 3 by norm_num, show (1 / 2 + 1 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one, Real.sqrt_eq_rpow]
  rw [naturalAmplitudeLimitConst_apply, hnum1, hnum2, hGneg, hG2, Real.sqrt_one, mul_one,
    show Real.pi * 1 / 2 = Real.pi / 2 by ring, Real.sin_pi_div_two, one_mul,
    show (-2 * Real.sqrt Real.pi) ^ 2 = 4 * Real.pi by rw [mul_pow, Real.sq_sqrt hpi.le]; norm_num]
  rw [inv_mul_eq_div, div_div, mul_comm (Real.sqrt (2 * Real.pi)) (4 * Real.pi)]

/-- Numerical bounds verifying Table 1 (`\alpha = 1`: `\mathcal{D}(1) = 0.164961\dots`):
`0.1649 < \mathcal{D}(1) < 0.1650`. -/
theorem naturalAmplitudeLimitConst_one_bounds :
    (0.1649 : ℝ) < naturalAmplitudeLimitConst 1 ∧ naturalAmplitudeLimitConst 1 < 0.1650 := by
  rw [naturalAmplitudeLimitConst_one]
  have hpos : 0 < 3 * Real.sqrt 3 / (4 * Real.pi * Real.sqrt (2 * Real.pi)) := by positivity
  have hsq : (3 * Real.sqrt 3 / (4 * Real.pi * Real.sqrt (2 * Real.pi))) ^ 2 =
      27 / (32 * Real.pi ^ 3) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpow_lo : (3.1415 : ℝ) ^ 3 < Real.pi ^ 3 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
  have hpow_hi : Real.pi ^ 3 < (3.1416 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by norm_num)
  constructor
  · have hlt : (0.1649 : ℝ) ^ 2 < 27 / (32 * Real.pi ^ 3) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    rw [← hsq] at hlt
    exact lt_of_pow_lt_pow_left₀ 2 hpos.le hlt
  · have hlt : 27 / (32 * Real.pi ^ 3) < (0.1650 : ℝ) ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    rw [← hsq] at hlt
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hlt

/-- Continuity of `naturalAmplitudeLimitConst` at the fermion endpoint `\alpha = 1`. -/
theorem continuousAt_naturalAmplitudeLimitConst_one :
    ContinuousAt naturalAmplitudeLimitConst 1 := by
  have hc1 : ContinuousAt (fun α : ℝ ↦ (2 * Real.pi) ^ (-(α / 2))) 1 :=
    continuousAt_const.rpow (continuous_id.div_const 2).neg.continuousAt
      (Or.inl (by positivity))
  have hc2 : ContinuousAt (fun α : ℝ ↦ (α + 2) ^ (α / 2 + 1)) 1 :=
    (continuous_id.add continuous_const).continuousAt.rpow
      ((continuous_id.div_const 2).add continuous_const).continuousAt (Or.inl (by norm_num))
  have hc3 : ContinuousAt (fun α : ℝ ↦ Real.sin (Real.pi * α / 2)) 1 :=
    (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const 2)).continuousAt
  have hc4 : ContinuousAt (fun α : ℝ ↦ Real.Gamma (-(α / 2)) ^ 2) 1 := by
    have hG : ContinuousAt Real.Gamma (-(1 / 2 : ℝ)) :=
      (Real.differentiableAt_Gamma fun m h ↦ by
        rcases m with _ | m
        · norm_num at h
        · have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          linarith).continuousAt
    have hg : ContinuousAt (fun α : ℝ ↦ Real.Gamma (-(α / 2))) 1 :=
      hG.comp (g := Real.Gamma) (f := fun α : ℝ ↦ -(α / 2))
        (continuousAt_id.div_const 2).neg
    exact hg.pow 2
  have hc5 : ContinuousAt (fun α : ℝ ↦ Real.sqrt (Real.Gamma (α + 1))) 1 := by
    have hG : ContinuousAt Real.Gamma (1 + 1 : ℝ) :=
      (Real.differentiableAt_Gamma fun m h ↦ by
        have hnn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith).continuousAt
    have hg : ContinuousAt (fun α : ℝ ↦ Real.Gamma (α + 1)) 1 :=
      hG.comp (g := Real.Gamma) (f := fun α : ℝ ↦ α + 1)
        (continuousAt_id.add continuousAt_const)
    exact hg.sqrt
  have hden_ne : Real.sin (Real.pi * 1 / 2) * Real.Gamma (-(1 / 2 : ℝ)) ^ 2 *
      Real.sqrt (Real.Gamma (1 + 1)) ≠ 0 := by
    have h := naturalAmplitudeLimitConst_pos zero_lt_one le_rfl
    rw [naturalAmplitudeLimitConst_apply] at h
    intro h0
    rw [h0, div_zero] at h
    exact lt_irrefl 0 h
  have heq : naturalAmplitudeLimitConst =
      fun α : ℝ ↦ ((2 * Real.pi) ^ (-(α / 2)) * (α + 2) ^ (α / 2 + 1)) /
        (Real.sin (Real.pi * α / 2) * Real.Gamma (-(α / 2)) ^ 2 *
          Real.sqrt (Real.Gamma (α + 1))) := by
    ext α; exact naturalAmplitudeLimitConst_apply α
  rw [heq]
  exact (hc1.mul hc2).div ((hc3.mul hc4).mul hc5) hden_ne

/-- Vanishing boson limit `\lim_{\alpha \to 0^+} \mathcal{D}(\alpha) = 0`. -/
theorem tendsto_naturalAmplitudeLimitConst_nhdsGT_zero :
    Tendsto naturalAmplitudeLimitConst (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun α : ℝ ↦ (2 * Real.pi) ^ (-(α / 2))) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun α : ℝ ↦ (2 * Real.pi) ^ (-(α / 2))) 0 :=
      continuousAt_const.rpow (continuous_id.div_const 2).neg.continuousAt
        (Or.inl (by positivity))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun α : ℝ ↦ (α + 2) ^ (α / 2 + 1)) (𝓝[>] 0) (𝓝 2) := by
    have hc : ContinuousAt (fun α : ℝ ↦ (α + 2) ^ (α / 2 + 1)) 0 :=
      (continuous_id.add continuous_const).continuousAt.rpow
        ((continuous_id.div_const 2).add continuous_const).continuousAt (Or.inl (by norm_num))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsin_div : Tendsto (fun α : ℝ ↦ Real.sin (Real.pi * α / 2) / (α / 2))
      (𝓝[>] 0) (𝓝 Real.pi) := by
    have hlin : HasDerivAt (fun α : ℝ ↦ Real.pi * α / 2) (Real.pi / 2) 0 := by
      have h0 := ((hasDerivAt_id (0 : ℝ)).const_mul Real.pi).div_const 2
      simpa only [id_eq, mul_one] using h0
    have hd : HasDerivAt (fun α : ℝ ↦ Real.sin (Real.pi * α / 2)) (Real.pi / 2) 0 := by
      have hs := (Real.hasDerivAt_sin (Real.pi * 0 / 2)).comp 0 hlin
      simpa [Function.comp_def, mul_zero, zero_div, Real.cos_zero, one_mul] using hs
    rw [hasDerivAt_iff_tendsto_slope] at hd
    have hslope := hd.mono_left
      (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦ hx.ne')
    have h2 : Tendsto (fun α : ℝ ↦ 2 * slope (fun α : ℝ ↦ Real.sin (Real.pi * α / 2)) 0 α)
        (𝓝[>] 0) (𝓝 Real.pi) := by
      simpa only [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring] using hslope.const_mul 2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [slope_def_field, mul_zero, zero_div, Real.sin_zero, sub_zero, sub_zero]
    field_simp [hα.ne']
  have hG1 : Tendsto (fun α : ℝ ↦ Real.Gamma (1 - α / 2)) (𝓝[>] 0) (𝓝 1) := by
    have hG : ContinuousAt Real.Gamma (1 : ℝ) :=
      (Real.differentiableAt_Gamma fun m h ↦ by
        have hnn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith).continuousAt
    have hc : ContinuousAt (fun α : ℝ ↦ Real.Gamma (1 - α / 2)) 0 :=
      hG.comp_of_eq (continuousAt_const.sub (continuousAt_id.div_const 2)) (by norm_num)
    simpa [Real.Gamma_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hG2 : Tendsto (fun α : ℝ ↦ Real.sqrt (Real.Gamma (α + 1))) (𝓝[>] 0) (𝓝 1) := by
    have hG : ContinuousAt Real.Gamma (1 : ℝ) :=
      (Real.differentiableAt_Gamma fun m h ↦ by
        have hnn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith).continuousAt
    have hc : ContinuousAt (fun α : ℝ ↦ Real.sqrt (Real.Gamma (α + 1))) 0 :=
      (hG.comp_of_eq (continuousAt_id.add continuousAt_const) (by norm_num)).sqrt
    simpa [Real.Gamma_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun α : ℝ ↦ (Real.sin (Real.pi * α / 2) / (α / 2)) *
      Real.Gamma (1 - α / 2) ^ 2 * Real.sqrt (Real.Gamma (α + 1))) (𝓝[>] 0) (𝓝 Real.pi) := by
    simpa [one_pow, mul_one] using (hsin_div.mul (hG1.pow 2)).mul hG2
  have hhalf : Tendsto (fun α : ℝ ↦ α / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun α : ℝ ↦ α / 2) := continuous_id.div_const 2
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun α : ℝ ↦ (α / 2) *
      (((2 * Real.pi) ^ (-(α / 2)) * (α + 2) ^ (α / 2 + 1)) /
        ((Real.sin (Real.pi * α / 2) / (α / 2)) * Real.Gamma (1 - α / 2) ^ 2 *
          Real.sqrt (Real.Gamma (α + 1)))))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 * (1 * 2 / Real.pi))) :=
    hhalf.mul ((h1.mul h2).div hden Real.pi_ne_zero)
  rw [zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with α hα
  have hα0 : 0 < α := hα.1
  have hGrec : Real.Gamma (-(α / 2)) = Real.Gamma (1 - α / 2) / (-(α / 2)) := by
    have h := Real.Gamma_add_one (s := -(α / 2)) (by linarith)
    rw [show -(α / 2) + 1 = 1 - α / 2 by ring] at h
    exact eq_div_of_mul_eq (by linarith) (by linarith [h])
  rw [naturalAmplitudeLimitConst_apply, hGrec]
  have hsin_ne : Real.sin (Real.pi * α / 2) ≠ 0 := by
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    nlinarith [hα.2, Real.pi_pos]
  have hG1_ne : Real.Gamma (1 - α / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hα.2])).ne'
  have hsqG_ne : Real.sqrt (Real.Gamma (α + 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (Real.Gamma_pos_of_pos (by linarith))).ne'
  field_simp [hα0.ne', hsin_ne, hG1_ne, hsqG_ne]

end

end Papers.arxiv_2309_14023
