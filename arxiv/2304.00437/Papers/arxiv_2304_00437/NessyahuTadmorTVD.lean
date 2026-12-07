module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jingcheng Lu and Eitan Tadmor, "Revisting high-resolution schemes with van Albada slope limiter",
arXiv:2304.00437 (v2), https://arxiv.org/abs/2304.00437. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2304_00437.CentralSchemes
public import Papers.arxiv_2304_00437.Limiters

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# TVD Stability of the Scalar Nessyahu–Tadmor Scheme with van Albada Limiter

Formalizes the total-variation diminishing (TVD) stability analysis for the fully discrete scalar
Nessyahu–Tadmor (NT) central scheme equipped with the smooth van Albada slope limiter from
Section 3.2.1 of Lu and Tadmor (arXiv:2304.00437v2), together with the Jacobian-free minmod
flux-slope companion bound from Section 2.1 and concrete non-degenerate witnesses:

1. **Exact NT–van Albada CFL constant and algebraic characterization**: defines
   `ntVanAlbadaCFLBound = (-1 + √(3/2 + 3√2/4)) / (1 + √2)`, proves positivity, establishes the
   exact quadratic identity and equivalence with
   `cfl * (1 + ((1 + √2) / 2) * cfl) + √2 / 8 ≤ 1 / 2` for `0 ≤ cfl`, encloses the constant in
   `(248 / 1000, 249 / 1000) ⊂ (24 / 100, 25 / 100)` (confirming the truncated `≈ 0.24` bound), and
   proves that `cfl = 1 / 2` violates both the quadratic bound (`not_cfl_quadratic_le_half_half`)
   and `ntVanAlbadaCFLBound` (`not_half_le_ntVanAlbadaCFLBound`).
2. **Scalar NT–van Albada scheme and step-by-step increment estimates**: defines `ntVanAlbadaStep`
   with exact flux-Jacobian predictor slopes `a (u j) * vanAlbadaSlope u j`, links it to
   `ntConservativeStep` via `ntModifiedFlux`, and proves the multiplicative decomposition and
   the three term-by-term bounds (`ntVanAlbada_est_flux_diff`, `ntVanAlbada_est_midpoint_diff`,
   `ntVanAlbada_est_slope_diff`) culminating in `ntVanAlbada_increment_bound` and
   `ntVanAlbada_modifiedFlux_bound`.
3. **TVD stability, 0.24 CFL corollary, Remark 3.4 non-sharpness, and multi-step iteration**: proves
   bounded-TV preservation (`hasBoundedDiscreteTV_ntVanAlbadaStep`), the single-step TVD inequality
   (`discreteTotalVariation_ntVanAlbadaStep_le`), its conservative, `deriv f`, and conservative
   `0.24` CFL forms (`discreteTotalVariation_ntVanAlbadaConservativeStep_le`,
   `discreteTotalVariation_ntVanAlbadaStep_deriv_le`,
   `discreteTotalVariation_ntVanAlbadaStep_le_of_cfl_24`), exact TV preservation at `CFL = 1 / 2`
   for linear advection (`ntVanAlbadaStep_id_half`,
   `discreteTotalVariation_ntVanAlbadaStep_id_half`, Remark 3.4), and multi-step iteration
   preservation (`hasBoundedDiscreteTV_ntVanAlbadaStep_iterate`,
   `discreteTotalVariation_ntVanAlbadaStep_iterate_le`) for all `0 ≤ lam`.
4. **Periodic Nessyahu–Tadmor scheme and TVD stability**: defines `ntMidpointPeriodic`,
   `ntStepPeriodic`, and `ntVanAlbadaStepPeriodic` on `Fin N → ℝ` (`[NeZero N]`) and proves
   `periodicTotalVariation_ntVanAlbadaStep_le` via
   `NumericalAnalysis.periodicTotalVariation_le_of_hartenIncremental`.
5. **Jacobian-free flux-slope variant & witnesses**: defines `minmodFluxSlope`, proves TVD
   stability for the minmod flux-slope variant, and provides non-degenerate witnesses on
   $\mathbb{Z}$ and `Fin 4`.

## Main declarations

- `Papers.arxiv_2304_00437`:
  - CFL bound & characterization: `ntVanAlbadaCFLBound`, `ntVanAlbadaCFLBound_def`,
    `ntVanAlbadaCFLBound_pos`, `ntVanAlbadaCFLBound_quadratic_eq`, `cfl_quadratic_le_half_iff`,
    `cfl_quadratic_le_half_of_le`, `ntVanAlbadaCFLBound_mem_Ioo`, `ntVanAlbadaCFLBound_gt_and_lt`,
    `not_cfl_quadratic_le_half_half`, `not_half_le_ntVanAlbadaCFLBound`.
  - Scheme & increment estimates: `ntVanAlbadaStep`, `ntVanAlbadaStep_def`,
    `ntVanAlbadaStep_apply`, `ntVanAlbadaStep_eq_ntConservativeStep`, `ntVanAlbadaStep_const`,
    `ntVanAlbada_est_flux_diff`, `ntVanAlbada_est_midpoint_diff`, `ntVanAlbada_est_slope_diff`,
    `ntVanAlbada_decomp`, `ntVanAlbada_est_flux_diff_div`, `ntVanAlbada_est_midpoint_diff_div`,
    `ntVanAlbada_est_slope_diff_div`, `ntVanAlbada_decomp_div`, `ntVanAlbada_increment_bound`,
    `ntVanAlbada_midpoint_mem_Icc`, `ntVanAlbada_increment_bound_of_mem_Icc`,
    `ntVanAlbada_modifiedFlux_bound`.
  - TVD stability & Remark 3.4: `hasBoundedDiscreteTV_ntVanAlbadaStep`,
    `discreteTotalVariation_ntVanAlbadaStep_le`,
    `hasBoundedDiscreteTV_ntVanAlbadaStep_of_mem_Icc`,
    `discreteTotalVariation_ntVanAlbadaStep_le_of_mem_Icc`,
    `discreteTotalVariation_ntVanAlbadaConservativeStep_le`,
    `discreteTotalVariation_ntVanAlbadaStep_deriv_le`,
    `discreteTotalVariation_ntVanAlbadaStep_le_of_cfl_24`, `ntVanAlbadaStep_id_half`,
    `discreteTotalVariation_ntVanAlbadaStep_id_half`,
    `hasBoundedDiscreteTV_ntVanAlbadaStep_iterate`,
    `discreteTotalVariation_ntVanAlbadaStep_iterate_le`.
  - Periodic & minmod variants & witnesses: `ntMidpointPeriodic`, `ntMidpointPeriodic_def`,
    `ntMidpointPeriodic_apply`, `ntStepPeriodic`, `ntStepPeriodic_def`, `ntStepPeriodic_apply`,
    `ntVanAlbadaStepPeriodic`, `ntVanAlbadaStepPeriodic_def`, `ntVanAlbadaStepPeriodic_apply`,
    `periodicTotalVariation_ntVanAlbadaStep_le`, `minmodFluxSlope`, `minmodFluxSlope_def`,
    `hasBoundedDiscreteTV_ntVanAlbadaStep_minmodFlux`,
    `discreteTotalVariation_ntVanAlbadaStep_minmodFlux_le`,
    `discreteTotalVariation_ntVanAlbadaStep_minmodFlux_le_of_cflBound`,
    `hasBoundedDiscreteTV_ntPulse`, `discreteTotalVariation_ntPulse`, `vanAlbadaSlope_ntPulse_zero`,
    `discreteTotalVariation_ntVanAlbadaStep_sin_pulse`,
    `discreteTotalVariation_ntVanAlbadaStep_linear_unitStep`,
    `periodicTotalVariation_ntVanAlbadaStep_sin_witness`,
    `discreteTotalVariation_ntVanAlbadaStep_burgers_pulse`.

## Source correspondence

Corresponds to `Lu+Tadmor-VA_limiter-r.tex` (arXiv:2304.00437v2):
- Section 2.1: `ntVanAlbadaStep`,
  `ntVanAlbadaStepPeriodic`, `minmodFluxSlope`, `hasBoundedDiscreteTV_ntVanAlbadaStep_minmodFlux`,
  `discreteTotalVariation_ntVanAlbadaStep_minmodFlux_le`.
- Section 3.2.1: `ntVanAlbadaCFLBound`, `ntVanAlbadaCFLBound_pos`,
  `ntVanAlbadaCFLBound_quadratic_eq`, `cfl_quadratic_le_half_iff`, `cfl_quadratic_le_half_of_le`,
  `ntVanAlbadaCFLBound_mem_Ioo`, `ntVanAlbadaCFLBound_gt_and_lt`,
  `not_cfl_quadratic_le_half_half`, `discreteTotalVariation_ntVanAlbadaStep_deriv_le`,
  `discreteTotalVariation_ntVanAlbadaStep_le_of_cfl_24`.
- Section 3.2.1: `ntVanAlbada_decomp`, `ntVanAlbada_est_flux_diff`,
  `ntVanAlbada_est_midpoint_diff`, `ntVanAlbada_est_slope_diff`, `ntVanAlbada_decomp_div`,
  `ntVanAlbada_est_flux_diff_div`, `ntVanAlbada_est_midpoint_diff_div`,
  `ntVanAlbada_est_slope_diff_div`, `ntVanAlbada_increment_bound`,
  `ntVanAlbada_midpoint_mem_Icc`, `ntVanAlbada_increment_bound_of_mem_Icc`,
  `ntVanAlbada_modifiedFlux_bound`.
- Section 3.2.1: `hasBoundedDiscreteTV_ntVanAlbadaStep`,
  `discreteTotalVariation_ntVanAlbadaStep_le`,
  `hasBoundedDiscreteTV_ntVanAlbadaStep_of_mem_Icc`,
  `discreteTotalVariation_ntVanAlbadaStep_le_of_mem_Icc`,
  `discreteTotalVariation_ntVanAlbadaConservativeStep_le`,
  `hasBoundedDiscreteTV_ntVanAlbadaStep_iterate`,
  `discreteTotalVariation_ntVanAlbadaStep_iterate_le`,
  `periodicTotalVariation_ntVanAlbadaStep_le`.
- Section 3.2.1 (Remark 3.4, non-sharpness of `\label{eq:NT CFL}` up to `CFL ≤ 1/2`):
  `not_half_le_ntVanAlbadaCFLBound`, `ntVanAlbadaStep_id_half`,
  `discreteTotalVariation_ntVanAlbadaStep_id_half`.
- Section 4.2 (1D Burgers' equation flux $f(u) = u^2 / 2$):
  `discreteTotalVariation_ntVanAlbadaStep_burgers_pulse`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_00437

open NumericalAnalysis.FiniteVolume

/-! ### 1. Exact NT–van Albada CFL Constant and Algebraic Characterization -/

section CFLBound

/-- Exact sufficient CFL bound for TVD stability of the scalar Nessyahu–Tadmor scheme with the
van Albada limiter and exact flux derivative:
$\frac{-1 + \sqrt{3/2 + 3\sqrt{2}/4}}{1 + \sqrt{2}} \approx 0.2486$. -/
noncomputable def ntVanAlbadaCFLBound : ℝ :=
  (-1 + Real.sqrt (3 / 2 + 3 * Real.sqrt 2 / 4)) / (1 + Real.sqrt 2)

theorem ntVanAlbadaCFLBound_def :
    ntVanAlbadaCFLBound =
      (-1 + Real.sqrt (3 / 2 + 3 * Real.sqrt 2 / 4)) / (1 + Real.sqrt 2) := rfl

/-- Strict positivity of `ntVanAlbadaCFLBound`. -/
theorem ntVanAlbadaCFLBound_pos : 0 < ntVanAlbadaCFLBound := by
  rw [ntVanAlbadaCFLBound_def]
  have hrad : (1 : ℝ) < 3 / 2 + 3 * Real.sqrt 2 / 4 := by
    have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two; linarith
  have hsqrt : (1 : ℝ) < Real.sqrt (3 / 2 + 3 * Real.sqrt 2 / 4) :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hrad
  exact div_pos (by linarith) (by positivity)

/-- Exact quadratic equation satisfied by `ntVanAlbadaCFLBound`:
$r \bigl(1 + \frac{1 + \sqrt{2}}{2} r\bigr) + \frac{\sqrt{2}}{8} = \frac{1}{2}$. -/
theorem ntVanAlbadaCFLBound_quadratic_eq :
    ntVanAlbadaCFLBound * (1 + ((1 + Real.sqrt 2) / 2) * ntVanAlbadaCFLBound) +
      Real.sqrt 2 / 8 = 1 / 2 := by
  set s : ℝ := Real.sqrt 2
  set d : ℝ := 3 / 2 + 3 * s / 4
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hd_nonneg : 0 ≤ d := by have hs : 0 ≤ s := Real.sqrt_nonneg 2; dsimp only [d]; linarith
  have h1s_ne : 1 + s ≠ 0 := by positivity
  have hr : (1 + s) * ntVanAlbadaCFLBound + 1 = Real.sqrt d := by
    rw [ntVanAlbadaCFLBound_def]
    change (1 + s) * ((-1 + Real.sqrt d) / (1 + s)) + 1 = Real.sqrt d
    rw [mul_div_cancel₀ _ h1s_ne]; ring
  have hsq : ((1 + s) * ntVanAlbadaCFLBound + 1) ^ 2 = d := by rw [hr, Real.sq_sqrt hd_nonneg]
  have hdiff : ((1 + s) * ntVanAlbadaCFLBound + 1) ^ 2 - 1 = (1 + s) * (1 - s / 4) := by
    rw [hsq]; dsimp only [d]; nlinarith [hs_sq]
  have hred := mul_left_cancel₀ h1s_ne (show (1 + s) * (ntVanAlbadaCFLBound *
      ((1 + s) * ntVanAlbadaCFLBound + 2)) = (1 + s) * (1 - s / 4) by linarith [hdiff])
  linarith

private lemma cfl_quadratic_sub_half (cfl : ℝ) :
    cfl * (1 + ((1 + Real.sqrt 2) / 2) * cfl) + Real.sqrt 2 / 8 - 1 / 2 =
      (cfl - ntVanAlbadaCFLBound) *
        (1 + ((1 + Real.sqrt 2) / 2) * (cfl + ntVanAlbadaCFLBound)) := by
  linear_combination ntVanAlbadaCFLBound_quadratic_eq

/-- Equivalence between the quadratic NT–van Albada CFL inequality and `cfl ≤ ntVanAlbadaCFLBound`
for all `0 ≤ cfl`. -/
theorem cfl_quadratic_le_half_iff {cfl : ℝ} (hcfl0 : 0 ≤ cfl) :
    cfl * (1 + ((1 + Real.sqrt 2) / 2) * cfl) + Real.sqrt 2 / 8 ≤ 1 / 2 ↔
      cfl ≤ ntVanAlbadaCFLBound := by
  have hfac_pos : 0 < 1 + ((1 + Real.sqrt 2) / 2) * (cfl + ntVanAlbadaCFLBound) := by
    have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hr : 0 < ntVanAlbadaCFLBound := ntVanAlbadaCFLBound_pos; nlinarith
  rw [← sub_nonpos, cfl_quadratic_sub_half, mul_nonpos_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ absurd h2 (not_le.mpr hfac_pos)) (fun ⟨h1,
    _⟩ ↦ sub_nonpos.mp h1),
    fun h1 ↦ Or.inr ⟨sub_nonpos.mpr h1, hfac_pos.le⟩⟩

/-- Sufficiency direction of `cfl_quadratic_le_half_iff`: any `0 ≤ cfl ≤ ntVanAlbadaCFLBound`
satisfies `cfl * (1 + ((1 + Real.sqrt 2) / 2) * cfl) + Real.sqrt 2 / 8 ≤ 1 / 2`. -/
theorem cfl_quadratic_le_half_of_le {cfl : ℝ} (hcfl0 : 0 ≤ cfl)
    (hcfl : cfl ≤ ntVanAlbadaCFLBound) :
    cfl * (1 + ((1 + Real.sqrt 2) / 2) * cfl) + Real.sqrt 2 / 8 ≤ 1 / 2 :=
  (cfl_quadratic_le_half_iff hcfl0).mpr hcfl

private lemma cfl_quadratic_lt_half_iff {cfl : ℝ} (hcfl0 : 0 ≤ cfl) :
    cfl * (1 + ((1 + Real.sqrt 2) / 2) * cfl) + Real.sqrt 2 / 8 < 1 / 2 ↔
      cfl < ntVanAlbadaCFLBound := by
  have hfac_pos : 0 < 1 + ((1 + Real.sqrt 2) / 2) * (cfl + ntVanAlbadaCFLBound) := by
    have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hr : 0 < ntVanAlbadaCFLBound := ntVanAlbadaCFLBound_pos; nlinarith
  rw [← sub_neg, cfl_quadratic_sub_half, mul_neg_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ absurd h2 (not_lt.mpr hfac_pos.le)) (fun ⟨h1,
    _⟩ ↦ sub_neg.mp h1),
    fun h1 ↦ Or.inr ⟨sub_neg.mpr h1, hfac_pos⟩⟩

/-- Sharp enclosure `(248 / 1000 : ℝ) < ntVanAlbadaCFLBound` and
`ntVanAlbadaCFLBound < (249 / 1000 : ℝ)`. -/
theorem ntVanAlbadaCFLBound_mem_Ioo :
    (248 / 1000 : ℝ) < ntVanAlbadaCFLBound ∧ ntVanAlbadaCFLBound < (249 / 1000 : ℝ) := by
  have hs_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor
  · rw [← cfl_quadratic_lt_half_iff (by norm_num)]
    have hsq : (Real.sqrt 2 * ((248 / 1000 : ℝ) ^ 2 / 2 + 1 / 8)) ^ 2 <
        (1 / 2 - 248 / 1000 - (248 / 1000 : ℝ) ^ 2 / 2) ^ 2 := by rw [mul_pow, hs_sq]; norm_num
    linarith [lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq]
  · by_contra hle; push Not at hle
    have hq := cfl_quadratic_le_half_of_le (by norm_num) hle
    have hsq : (1 / 2 - 249 / 1000 - (249 / 1000 : ℝ) ^ 2 / 2) ^ 2 <
        (Real.sqrt 2 * ((249 / 1000 : ℝ) ^ 2 / 2 + 1 / 8)) ^ 2 := by rw [mul_pow, hs_sq]; norm_num
    linarith [lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq]

/-- Two-decimal enclosure `(24 / 100 : ℝ) < ntVanAlbadaCFLBound` and
`ntVanAlbadaCFLBound < (25 / 100 : ℝ)`, showing that `0.24` is a conservative truncation of
`ntVanAlbadaCFLBound`. -/
theorem ntVanAlbadaCFLBound_gt_and_lt :
    (24 / 100 : ℝ) < ntVanAlbadaCFLBound ∧ ntVanAlbadaCFLBound < (25 / 100 : ℝ) :=
  ⟨lt_trans (by norm_num) ntVanAlbadaCFLBound_mem_Ioo.1,
    lt_trans ntVanAlbadaCFLBound_mem_Ioo.2 (by norm_num)⟩

/-- Sharpness counterexample: `cfl = 1 / 2` violates the quadratic NT–van Albada CFL condition. -/
theorem not_cfl_quadratic_le_half_half :
    ¬ ((1 / 2 : ℝ) * (1 + ((1 + Real.sqrt 2) / 2) * (1 / 2 : ℝ)) + Real.sqrt 2 / 8 ≤ 1 / 2) := by
  rw [cfl_quadratic_le_half_iff (by norm_num)]; linarith [ntVanAlbadaCFLBound_gt_and_lt.2]

end CFLBound

/-! ### 2. Scalar Nessyahu–Tadmor Step with van Albada Limiter and Intermediate Estimates -/

section NTVanAlbadaEstimates

/-- One time step of the scalar Nessyahu–Tadmor central scheme with van Albada reconstructed
slopes $u'_j = \psi_{\mathrm{vA}}(\Delta u_{j-1/2}, \Delta u_{j+1/2})$ and exact flux-derivative
predictor slopes $f'_j = a(u_j)\,u'_j$. -/
noncomputable def ntVanAlbadaStep (f a : ℝ → ℝ) (lam : ℝ) (u : ℤ → ℝ) : ℤ → ℝ :=
  ntStep f lam u (vanAlbadaSlope u) (fun j ↦ a (u j) * vanAlbadaSlope u j)

theorem ntVanAlbadaStep_def (f a : ℝ → ℝ) (lam : ℝ) (u : ℤ → ℝ) :
    ntVanAlbadaStep f a lam u =
      ntStep f lam u (vanAlbadaSlope u) (fun j ↦ a (u j) * vanAlbadaSlope u j) := rfl

@[simp, grind =]
theorem ntVanAlbadaStep_apply (f a : ℝ → ℝ) (lam : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    ntVanAlbadaStep f a lam u j =
      ntStep f lam u (vanAlbadaSlope u) (fun k ↦ a (u k) * vanAlbadaSlope u k) j := rfl

/-- For nonzero mesh ratio `lam ≠ 0`, `ntVanAlbadaStep` agrees identically with the conservative
staggered form `ntConservativeStep` using `ntModifiedFlux`. -/
theorem ntVanAlbadaStep_eq_ntConservativeStep {lam : ℝ} (hlam : lam ≠ 0) (f a : ℝ → ℝ)
    (u : ℤ → ℝ) :
    ntVanAlbadaStep f a lam u =
      ntConservativeStep lam u
        (ntModifiedFlux f lam u (vanAlbadaSlope u) (fun j ↦ a (u j) * vanAlbadaSlope u j)) :=
  ntStep_eq_ntConservativeStep hlam f u (vanAlbadaSlope u)
    (fun j ↦ a (u j) * vanAlbadaSlope u j)

/-- A spatially constant discrete profile is preserved by `ntVanAlbadaStep`. -/
theorem ntVanAlbadaStep_const (f a : ℝ → ℝ) (lam c : ℝ) (j : ℤ) :
    ntVanAlbadaStep f a lam (fun _ ↦ c) j = c := by
  have hslope : vanAlbadaSlope (fun _ ↦ c) = 0 := funext (vanAlbadaSlope_const c)
  have hfslope : (fun k : ℤ ↦ a c * (0 : ℤ → ℝ) k) = 0 := by funext k; simp
  rw [ntVanAlbadaStep_apply, hslope, hfslope, ntStep_const]

private lemma ntStep_cfl_of_increment_bound {f : ℝ → ℝ} {lam : ℝ} {u u' f' : ℤ → ℝ}
    (hu : HasBoundedDiscreteTV u)
    (hinc : ∀ j : ℤ,
      |lam * (f (ntMidpoint lam u f' (j + 1)) - f (ntMidpoint lam u f' j)) +
        (1 / 8 : ℝ) * (u' (j + 1) - u' j)| ≤ (1 / 2 : ℝ) * |u (j + 1) - u j|) :
    HasBoundedDiscreteTV (ntStep f lam u u' f') ∧
      discreteTotalVariation (ntStep f lam u u' f') ≤ discreteTotalVariation u := by
  have hstep : ntStep f lam u u' f' =
      ntConservativeStep 1 u (fun j ↦ lam * f (ntMidpoint lam u f' j) + (1 / 8 : ℝ) * u' j) := by
    funext j; rw [ntStep_apply, ntConservativeStep_apply]; simp only [smul_eq_mul, one_mul]; ring
  rw [hstep]
  have hcfl : ∀ j : ℤ,
      |(1 : ℝ) * ((lam * f (ntMidpoint lam u f' (j + 1)) + (1 / 8 : ℝ) * u' (j + 1)) -
        (lam * f (ntMidpoint lam u f' j) + (1 / 8 : ℝ) * u' j))| ≤
        (1 / 2 : ℝ) * |u (j + 1) - u j| := fun j ↦ by
    rw [one_mul, show (lam * f (ntMidpoint lam u f' (j + 1)) + (1 / 8 : ℝ) * u' (j + 1)) -
        (lam * f (ntMidpoint lam u f' j) + (1 / 8 : ℝ) * u' j) =
        lam * (f (ntMidpoint lam u f' (j + 1)) - f (ntMidpoint lam u f' j)) +
          (1 / 8 : ℝ) * (u' (j + 1) - u' j) by ring]
    exact hinc j
  exact ⟨hasBoundedDiscreteTV_ntConservativeStep hu hcfl,
    discreteTotalVariation_ntConservativeStep_le hu hcfl⟩

private lemma abs_sub_le_of_hasDerivAt_bound_on {f a : ℝ → ℝ} {I : Set ℝ} {M : ℝ}
    (hI : Convex ℝ I) (hf : ∀ x ∈ I, HasDerivAt f (a x) x) (ha : ∀ x ∈ I, |a x| ≤ M)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |f y - f x| ≤ M * |y - x| := by
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hf t ht).hasDerivWithinAt)
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using ha t ht)
      hI hx hy

private lemma abs_sub_le_of_hasDerivAt_bound {f a : ℝ → ℝ} {M : ℝ}
    (hf : ∀ x, HasDerivAt f (a x) x) (ha : ∀ x, |a x| ≤ M) (x y : ℝ) :
    |f y - f x| ≤ M * |y - x| :=
  abs_sub_le_of_hasDerivAt_bound_on convex_univ (fun t _ ↦ hf t) (fun t _ ↦ ha t)
    (Set.mem_univ x) (Set.mem_univ y)

/-- First intermediate estimate: for `0 ≤ lam`, `∀ x, HasDerivAt f (a x) x`, and
`∀ x, |a x| ≤ M`, the physical flux difference across adjacent predictor midpoints satisfies
`lam * |f (u_{j+1}^{n+1/2}) - f (u_j^{n+1/2})| ≤ (lam * M) * |u_{j+1}^{n+1/2} - u_j^{n+1/2}|`. -/
theorem ntVanAlbada_est_flux_diff {f a : ℝ → ℝ} {lam M : ℝ} (u : ℤ → ℝ)
    (hlam : 0 ≤ lam) (hf : ∀ x, HasDerivAt f (a x) x) (ha : ∀ x, |a x| ≤ M) (j : ℤ) :
    lam * |f (ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) (j + 1)) -
        f (ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) j)| ≤
      (lam * M) * |ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) (j + 1) -
        ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) j| := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_sub_le_of_hasDerivAt_bound hf ha _ _) hlam

/-- Second intermediate estimate: for `0 ≤ lam` and `∀ x, |a x| ≤ M`, the adjacent predictor
midpoint difference satisfies
`|u_{j+1}^{n+1/2} - u_j^{n+1/2}| ≤ (1 + ((1 + √2) / 2) * (lam * M)) * |u (j + 1) - u j|`. -/
theorem ntVanAlbada_est_midpoint_diff {a : ℝ → ℝ} {lam M : ℝ} (u : ℤ → ℝ)
    (hlam : 0 ≤ lam) (ha : ∀ x, |a x| ≤ M) (j : ℤ) :
    |ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) (j + 1) -
        ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) j| ≤
      (1 + ((1 + Real.sqrt 2) / 2) * (lam * M)) * |u (j + 1) - u j| := by
  let f' : ℤ → ℝ := fun k ↦ a (u k) * vanAlbadaSlope u k
  have hM : 0 ≤ M := (abs_nonneg _).trans (ha (u j))
  have hs_succ : |vanAlbadaSlope u (j + 1)| ≤ ((1 + Real.sqrt 2) / 2) * |u (j + 1) - u j| := by
    rw [vanAlbadaSlope_def, add_sub_cancel_right]; exact abs_vanAlbada_le_left _ _
  have hs_curr : |vanAlbadaSlope u j| ≤ ((1 + Real.sqrt 2) / 2) * |u (j + 1) - u j| := by
    rw [vanAlbadaSlope_def]; exact abs_vanAlbada_le_right _ _
  have hmid_eq : ntMidpoint lam u f' (j + 1) - ntMidpoint lam u f' j =
      (u (j + 1) - u j) - (lam / 2) * (f' (j + 1) - f' j) := by
    rw [ntMidpoint_apply, ntMidpoint_apply]; simp only [smul_eq_mul]; ring
  calc |ntMidpoint lam u f' (j + 1) - ntMidpoint lam u f' j|
    _ ≤ |u (j + 1) - u j| + (lam / 2) * (|f' (j + 1)| + |f' j|) := by
        rw [hmid_eq]
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_of_nonneg (div_nonneg hlam zero_le_two)]
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) (div_nonneg hlam zero_le_two)
    _ ≤ |u (j + 1) - u j| + (lam / 2) *
          (M * (((1 + Real.sqrt 2) / 2) * |u (j + 1) - u j|) +
            M * (((1 + Real.sqrt 2) / 2) * |u (j + 1) - u j|)) := by
        gcongr
        · dsimp only [f']; rw [abs_mul]; exact mul_le_mul (ha (u (j + 1))) hs_succ (abs_nonneg _) hM
        · dsimp only [f']; rw [abs_mul]; exact mul_le_mul (ha (u j)) hs_curr (abs_nonneg _) hM
    _ = (1 + ((1 + Real.sqrt 2) / 2) * (lam * M)) * |u (j + 1) - u j| := by ring

/-- Third intermediate estimate:
`(1 / 8 : ℝ) * |vanAlbadaSlope u (j + 1) - vanAlbadaSlope u j| ≤ (√2 / 8) * |u (j + 1) - u j|`. -/
theorem ntVanAlbada_est_slope_diff (u : ℤ → ℝ) (j : ℤ) :
    (1 / 8 : ℝ) * |vanAlbadaSlope u (j + 1) - vanAlbadaSlope u j| ≤
      (Real.sqrt 2 / 8) * |u (j + 1) - u j| := by
  rw [show Real.sqrt 2 / 8 = (1 / 8 : ℝ) * Real.sqrt 2 by ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_vanAlbadaSlope_sub_le u j) (by norm_num)

private lemma abs_nt_increment_le {f : ℝ → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (u u' f' : ℤ → ℝ)
    (j : ℤ) :
    |lam * (f (ntMidpoint lam u f' (j + 1)) - f (ntMidpoint lam u f' j)) +
        (1 / 8 : ℝ) * (u' (j + 1) - u' j)| ≤
      lam * |f (ntMidpoint lam u f' (j + 1)) - f (ntMidpoint lam u f' j)| +
        (1 / 8 : ℝ) * |u' (j + 1) - u' j| := by
  simpa [abs_mul, abs_of_nonneg hlam] using abs_add_le
    (lam * (f (ntMidpoint lam u f' (j + 1)) - f (ntMidpoint lam u f' j)))
    ((1 / 8 : ℝ) * (u' (j + 1) - u' j))

/-- Decomposition of the scaled modified-flux difference for `0 ≤ lam` and `lam ≠ 0`. -/
theorem ntVanAlbada_decomp {f a : ℝ → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hlam_ne : lam ≠ 0)
    (u : ℤ → ℝ) (j : ℤ) :
    |lam * (ntModifiedFlux f lam u (vanAlbadaSlope u)
          (fun k ↦ a (u k) * vanAlbadaSlope u k) (j + 1) -
        ntModifiedFlux f lam u (vanAlbadaSlope u)
          (fun k ↦ a (u k) * vanAlbadaSlope u k) j)| ≤
      lam * |f (ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) (j + 1)) -
          f (ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) j)| +
        (1 / 8 : ℝ) * |vanAlbadaSlope u (j + 1) - vanAlbadaSlope u j| := by
  let f' : ℤ → ℝ := fun k ↦ a (u k) * vanAlbadaSlope u k
  have hrewrite :
      lam * (ntModifiedFlux f lam u (vanAlbadaSlope u) f' (j + 1) -
          ntModifiedFlux f lam u (vanAlbadaSlope u) f' j) =
        lam * (f (ntMidpoint lam u f' (j + 1)) - f (ntMidpoint lam u f' j)) +
          (1 / 8 : ℝ) * (vanAlbadaSlope u (j + 1) - vanAlbadaSlope u j) := by
    rw [ntModifiedFlux_apply, ntModifiedFlux_apply]; simp only [smul_eq_mul]
    field_simp [hlam_ne]; ring
  rw [hrewrite]; exact abs_nt_increment_le hlam u (vanAlbadaSlope u) f' j

/-- Quotient form of the first intermediate estimate (`\eqref{eq:NT est I}`):
$\lambda \left|\frac{f(u_{j+1}^{n+1/2}) - f(u_j^{n+1/2})}{u_{j+1}^{n+1/2} -
  u_j^{n+1/2}}\right| \le \lambda M$. -/
theorem ntVanAlbada_est_flux_diff_div {f a : ℝ → ℝ} {lam M : ℝ} (u : ℤ → ℝ)
    (hlam : 0 ≤ lam) (hf : ∀ x, HasDerivAt f (a x) x) (ha : ∀ x, |a x| ≤ M) (j : ℤ) :
    lam * |(f (ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) (j + 1)) -
          f (ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) j)) /
        (ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) (j + 1) -
          ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) j)| ≤
      lam * M := by
  set dm := ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) (j + 1) -
    ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) j
  by_cases hdm : dm = 0
  · rw [hdm, div_zero, abs_zero, mul_zero]; exact mul_nonneg hlam ((abs_nonneg _).trans (ha (u j)))
  · rw [abs_div, ← mul_div_assoc, div_le_iff₀ (abs_pos.mpr hdm)]
    exact ntVanAlbada_est_flux_diff u hlam hf ha j

/-- Quotient form of the second intermediate estimate (`\eqref{eq:NT est II}`):
$\left|\frac{u_{j+1}^{n+1/2} - u_j^{n+1/2}}{\Delta u_{j+1/2}}\right| \le 1 + \frac{1 +
  \sqrt{2}}{2}(\lambda M)$. -/
theorem ntVanAlbada_est_midpoint_diff_div {a : ℝ → ℝ} {lam M : ℝ} (u : ℤ → ℝ)
    (hlam : 0 ≤ lam) (ha : ∀ x, |a x| ≤ M) (j : ℤ) (hu : u (j + 1) - u j ≠ 0) :
    |(ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) (j + 1) -
        ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) j) /
      (u (j + 1) - u j)| ≤
      1 + ((1 + Real.sqrt 2) / 2) * (lam * M) := by
  rw [abs_div]; exact (div_le_iff₀ (abs_pos.mpr hu)).mpr (ntVanAlbada_est_midpoint_diff u hlam ha j)

/-- Quotient form of the third intermediate estimate (`\eqref{eq:NT est III}`):
$\frac{1}{8}\left|\frac{\Delta u'_{j+1/2}}{\Delta u_{j+1/2}}\right| \le \frac{\sqrt{2}}{8}$. -/
theorem ntVanAlbada_est_slope_diff_div (u : ℤ → ℝ) (j : ℤ) (hu : u (j + 1) - u j ≠ 0) :
    (1 / 8 : ℝ) * |(vanAlbadaSlope u (j + 1) - vanAlbadaSlope u j) / (u (j + 1) - u j)| ≤
      Real.sqrt 2 / 8 := by
  rw [abs_div, ← mul_div_assoc]
  exact (div_le_iff₀ (abs_pos.mpr hu)).mpr (ntVanAlbada_est_slope_diff u j)

/-- Quotient form of the modified-flux decomposition (`\eqref{eq:NT decomp}`) for `0 ≤ lam`,
`lam ≠ 0`, and `u (j + 1) - u j ≠ 0`. -/
theorem ntVanAlbada_decomp_div {f a : ℝ → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hlam_ne : lam ≠ 0)
    (u : ℤ → ℝ) (j : ℤ) (hu : u (j + 1) - u j ≠ 0) :
    lam * |(ntModifiedFlux f lam u (vanAlbadaSlope u)
          (fun k ↦ a (u k) * vanAlbadaSlope u k) (j + 1) -
        ntModifiedFlux f lam u (vanAlbadaSlope u)
          (fun k ↦ a (u k) * vanAlbadaSlope u k) j) / (u (j + 1) - u j)| ≤
      (lam * |(f (ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) (j + 1)) -
            f (ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) j)) /
          (ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) (j + 1) -
            ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) j)|) *
        |(ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) (j + 1) -
            ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) j) /
          (u (j + 1) - u j)| +
        (1 / 8 : ℝ) * |(vanAlbadaSlope u (j + 1) - vanAlbadaSlope u j) /
          (u (j + 1) - u j)| := by
  let f' : ℤ → ℝ := fun k ↦ a (u k) * vanAlbadaSlope u k
  set dg := ntModifiedFlux f lam u (vanAlbadaSlope u) f' (j + 1) -
    ntModifiedFlux f lam u (vanAlbadaSlope u) f' j
  set df := f (ntMidpoint lam u f' (j + 1)) - f (ntMidpoint lam u f' j)
  set dm := ntMidpoint lam u f' (j + 1) - ntMidpoint lam u f' j
  set ds := vanAlbadaSlope u (j + 1) - vanAlbadaSlope u j
  set du := u (j + 1) - u j
  have hfac : lam * |df| = (lam * |df / dm|) * |dm| := by
    by_cases hdm : dm = 0
    · have hdf0 : df = 0 := by dsimp only [df]; rw [sub_eq_zero.mp hdm, sub_self]
      rw [hdf0, hdm, abs_zero, mul_zero, mul_zero]
    · rw [abs_div, mul_assoc, div_mul_cancel₀ _ (abs_ne_zero.mpr hdm)]
  have hdu_pos : 0 < |du| := abs_pos.mpr hu
  rw [abs_div, ← mul_div_assoc, div_le_iff₀ hdu_pos]
  calc lam * |dg|
    _ = |lam * dg| := by rw [abs_mul, abs_of_nonneg hlam]
    _ ≤ lam * |df| + (1 / 8 : ℝ) * |ds| := ntVanAlbada_decomp hlam hlam_ne u j
    _ = (lam * |df / dm|) * |dm| + (1 / 8 : ℝ) * |ds| := by rw [hfac]
    _ = ((lam * |df / dm|) * |dm / du| + (1 / 8 : ℝ) * |ds / du|) * |du| := by
        rw [abs_div dm du, abs_div ds du]; field_simp [hdu_pos.ne']

private lemma nt_pointwise_increment_bound_on {f a : ℝ → ℝ} {I : Set ℝ} {lam M : ℝ}
    (hI : Convex ℝ I) (hlam : 0 ≤ lam)
    (hf : ∀ x ∈ I, HasDerivAt f (a x) x) (ha : ∀ x ∈ I, |a x| ≤ M)
    (hcfl : lam * M ≤ ntVanAlbadaCFLBound) (u₀ u₁ s₀ s₁ : ℝ)
    (hu₀ : u₀ ∈ I) (hu₁ : u₁ ∈ I)
    (hm₀ : u₀ - (lam / 2) * (a u₀ * s₀) ∈ I) (hm₁ : u₁ - (lam / 2) * (a u₁ * s₁) ∈ I)
    (hs₀ : |s₀| ≤ ((1 + Real.sqrt 2) / 2) * |u₁ - u₀|)
    (hs₁ : |s₁| ≤ ((1 + Real.sqrt 2) / 2) * |u₁ - u₀|)
    (hs_diff : |s₁ - s₀| ≤ Real.sqrt 2 * |u₁ - u₀|) :
    |lam * (f (u₁ - (lam / 2) * (a u₁ * s₁)) - f (u₀ - (lam / 2) * (a u₀ * s₀))) +
        (1 / 8 : ℝ) * (s₁ - s₀)| ≤ (1 / 2 : ℝ) * |u₁ - u₀| := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (ha u₀ hu₀)
  have hcfl_nn : 0 ≤ lam * M := mul_nonneg hlam hM
  have hmid : |(u₁ - (lam / 2) * (a u₁ * s₁)) - (u₀ - (lam / 2) * (a u₀ * s₀))| ≤
      (1 + ((1 + Real.sqrt 2) / 2) * (lam * M)) * |u₁ - u₀| := by
    have heq : (u₁ - (lam / 2) * (a u₁ * s₁)) - (u₀ - (lam / 2) * (a u₀ * s₀)) =
        (u₁ - u₀) - (lam / 2) * (a u₁ * s₁ - a u₀ * s₀) := by ring
    calc |(u₁ - (lam / 2) * (a u₁ * s₁)) - (u₀ - (lam / 2) * (a u₀ * s₀))|
      _ ≤ |u₁ - u₀| + (lam / 2) * (|a u₁ * s₁| + |a u₀ * s₀|) := by
          rw [heq]; refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
          rw [abs_mul, abs_of_nonneg (div_nonneg hlam zero_le_two)]
          exact mul_le_mul_of_nonneg_left (abs_sub _ _) (div_nonneg hlam zero_le_two)
      _ ≤ |u₁ - u₀| + (lam / 2) * (M * (((1 + Real.sqrt 2) / 2) * |u₁ - u₀|) +
            M * (((1 + Real.sqrt 2) / 2) * |u₁ - u₀|)) := by
          gcongr
          · rw [abs_mul]; exact mul_le_mul (ha u₁ hu₁) hs₁ (abs_nonneg _) hM
          · rw [abs_mul]; exact mul_le_mul (ha u₀ hu₀) hs₀ (abs_nonneg _) hM
      _ = (1 + ((1 + Real.sqrt 2) / 2) * (lam * M)) * |u₁ - u₀| := by ring
  have h1 : lam * |f (u₁ - (lam / 2) * (a u₁ * s₁)) - f (u₀ - (lam / 2) * (a u₀ * s₀))| ≤
      (lam * M) * ((1 + ((1 + Real.sqrt 2) / 2) * (lam * M)) * |u₁ - u₀|) :=
    calc lam * |f (u₁ - (lam / 2) * (a u₁ * s₁)) - f (u₀ - (lam / 2) * (a u₀ * s₀))|
      _ ≤ lam * (M * |(u₁ - (lam / 2) * (a u₁ * s₁)) - (u₀ - (lam / 2) * (a u₀ * s₀))|) :=
          mul_le_mul_of_nonneg_left
            (abs_sub_le_of_hasDerivAt_bound_on hI hf ha hm₀ hm₁) hlam
      _ = (lam * M) * |(u₁ - (lam / 2) * (a u₁ * s₁)) - (u₀ - (lam / 2) * (a u₀ * s₀))| := by
          ring
      _ ≤ (lam * M) * ((1 + ((1 + Real.sqrt 2) / 2) * (lam * M)) * |u₁ - u₀|) :=
          mul_le_mul_of_nonneg_left hmid hcfl_nn
  have h3 : (1 / 8 : ℝ) * |s₁ - s₀| ≤ (Real.sqrt 2 / 8) * |u₁ - u₀| := by
    rw [show Real.sqrt 2 / 8 = (1 / 8 : ℝ) * Real.sqrt 2 by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left hs_diff (by norm_num)
  have htri : |lam * (f (u₁ - (lam / 2) * (a u₁ * s₁)) - f (u₀ - (lam / 2) * (a u₀ * s₀))) +
        (1 / 8 : ℝ) * (s₁ - s₀)| ≤
      lam * |f (u₁ - (lam / 2) * (a u₁ * s₁)) - f (u₀ - (lam / 2) * (a u₀ * s₀))| +
        (1 / 8 : ℝ) * |s₁ - s₀| := by
    simpa [abs_mul, abs_of_nonneg hlam] using abs_add_le
      (lam * (f (u₁ - (lam / 2) * (a u₁ * s₁)) - f (u₀ - (lam / 2) * (a u₀ * s₀))))
      ((1 / 8 : ℝ) * (s₁ - s₀))
  have hquad :=
    mul_le_mul_of_nonneg_right (cfl_quadratic_le_half_of_le hcfl_nn hcfl) (abs_nonneg (u₁ - u₀))
  linarith

private lemma nt_pointwise_increment_bound {f a : ℝ → ℝ} {lam M : ℝ}
    (hlam : 0 ≤ lam) (hf : ∀ x, HasDerivAt f (a x) x) (ha : ∀ x, |a x| ≤ M)
    (hcfl : lam * M ≤ ntVanAlbadaCFLBound) (u₀ u₁ s₀ s₁ : ℝ)
    (hs₀ : |s₀| ≤ ((1 + Real.sqrt 2) / 2) * |u₁ - u₀|)
    (hs₁ : |s₁| ≤ ((1 + Real.sqrt 2) / 2) * |u₁ - u₀|)
    (hs_diff : |s₁ - s₀| ≤ Real.sqrt 2 * |u₁ - u₀|) :
    |lam * (f (u₁ - (lam / 2) * (a u₁ * s₁)) - f (u₀ - (lam / 2) * (a u₀ * s₀))) +
        (1 / 8 : ℝ) * (s₁ - s₀)| ≤ (1 / 2 : ℝ) * |u₁ - u₀| :=
  nt_pointwise_increment_bound_on convex_univ hlam (fun x _ ↦ hf x) (fun x _ ↦ ha x)
    hcfl u₀ u₁ s₀ s₁ (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
    hs₀ hs₁ hs_diff

/-- Generalized CFL bound directly on the effective flux-and-slope increment for all `0 ≤ lam`,
including `lam = 0`. -/
theorem ntVanAlbada_increment_bound {f a : ℝ → ℝ} {lam M : ℝ} (u : ℤ → ℝ)
    (hlam : 0 ≤ lam) (hf : ∀ x, HasDerivAt f (a x) x) (ha : ∀ x, |a x| ≤ M)
    (hcfl : lam * M ≤ ntVanAlbadaCFLBound) (j : ℤ) :
    |lam * (f (ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) (j + 1)) -
          f (ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) j)) +
        (1 / 8 : ℝ) * (vanAlbadaSlope u (j + 1) - vanAlbadaSlope u j)| ≤
      (1 / 2 : ℝ) * |u (j + 1) - u j| := by
  simpa only [ntMidpoint_apply, smul_eq_mul] using
    nt_pointwise_increment_bound hlam hf ha hcfl (u j) (u (j + 1))
      (vanAlbadaSlope u j) (vanAlbadaSlope u (j + 1))
      (by rw [vanAlbadaSlope_def]; exact abs_vanAlbada_le_right _ _)
      (by rw [vanAlbadaSlope_def, add_sub_cancel_right]; exact abs_vanAlbada_le_left _ _)
      (abs_vanAlbadaSlope_sub_le u j)

/-- Local invariant-interval enclosure for the Nessyahu–Tadmor midpoint predictor: when
`u k ∈ Set.Icc lo hi` for all `k : ℤ`, `0 ≤ lam`, `0 ≤ M`, and `|a x| ≤ M` on the enlarged
convex interval `Set.Icc (lo - r) (hi + r)` with
`r = (lam / 2) * M * ((1 + Real.sqrt 2) / 2) * (hi - lo)`, every predictor midpoint
`ntMidpoint lam u (fun j ↦ a (u j) * vanAlbadaSlope u j) k` lies in `Set.Icc (lo - r) (hi + r)`. -/
theorem ntVanAlbada_midpoint_mem_Icc {a : ℝ → ℝ} {lam lo hi M : ℝ} {u : ℤ → ℝ}
    (hlam : 0 ≤ lam) (hM : 0 ≤ M) (hu_mem : ∀ k : ℤ, u k ∈ Set.Icc lo hi)
    (ha : ∀ x ∈ Set.Icc (lo - (lam / 2) * M * ((1 + Real.sqrt 2) / 2) * (hi - lo))
        (hi + (lam / 2) * M * ((1 + Real.sqrt 2) / 2) * (hi - lo)),
      |a x| ≤ M) (k : ℤ) :
    ntMidpoint lam u (fun j ↦ a (u j) * vanAlbadaSlope u j) k ∈
      Set.Icc (lo - (lam / 2) * M * ((1 + Real.sqrt 2) / 2) * (hi - lo))
        (hi + (lam / 2) * M * ((1 + Real.sqrt 2) / 2) * (hi - lo)) := by
  set r : ℝ := (lam / 2) * M * ((1 + Real.sqrt 2) / 2) * (hi - lo)
  have hk : lo ≤ u k ∧ u k ≤ hi := hu_mem k
  have hk1 : lo ≤ u (k + 1) ∧ u (k + 1) ≤ hi := hu_mem (k + 1)
  have hlohi : 0 ≤ hi - lo := sub_nonneg.mpr (hk.1.trans hk.2)
  have hdu : |u (k + 1) - u k| ≤ hi - lo :=
    abs_le.mpr ⟨by linarith [hk1.1, hk.2], by linarith [hk1.2, hk.1]⟩
  have hslope : |vanAlbadaSlope u k| ≤ ((1 + Real.sqrt 2) / 2) * (hi - lo) := by
    rw [vanAlbadaSlope_def]
    exact (abs_vanAlbada_le_right _ _).trans (mul_le_mul_of_nonneg_left hdu (by positivity))
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have ha_uk : |a (u k)| ≤ M := ha (u k) ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hstep : |(lam / 2) * (a (u k) * vanAlbadaSlope u k)| ≤ r := by
    rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hlam zero_le_two)]
    calc (lam / 2) * (|a (u k)| * |vanAlbadaSlope u k|)
      _ ≤ (lam / 2) * (M * (((1 + Real.sqrt 2) / 2) * (hi - lo))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul ha_uk hslope (abs_nonneg _) hM)
            (div_nonneg hlam zero_le_two)
      _ = r := by dsimp only [r]; ring
  rw [ntMidpoint_apply, smul_eq_mul]
  rcases abs_le.mp hstep with ⟨hlo_s, hhi_s⟩
  exact ⟨by linarith [hk.1], by linarith [hk.2]⟩

/-- Localized CFL increment bound on the convex invariant interval `Set.Icc (lo - r) (hi + r)`
with `r = (lam / 2) * M * ((1 + Real.sqrt 2) / 2) * (hi - lo)`, handling fluxes whose
derivative is only locally bounded (such as Burgers' flux $f(u) = u^2 / 2$). -/
theorem ntVanAlbada_increment_bound_of_mem_Icc {f a : ℝ → ℝ} {lam lo hi M : ℝ} {u : ℤ → ℝ}
    (hlam : 0 ≤ lam) (hM : 0 ≤ M) (hu_mem : ∀ k : ℤ, u k ∈ Set.Icc lo hi)
    (hf : ∀ x ∈ Set.Icc (lo - (lam / 2) * M * ((1 + Real.sqrt 2) / 2) * (hi - lo))
        (hi + (lam / 2) * M * ((1 + Real.sqrt 2) / 2) * (hi - lo)),
      HasDerivAt f (a x) x)
    (ha : ∀ x ∈ Set.Icc (lo - (lam / 2) * M * ((1 + Real.sqrt 2) / 2) * (hi - lo))
        (hi + (lam / 2) * M * ((1 + Real.sqrt 2) / 2) * (hi - lo)),
      |a x| ≤ M)
    (hcfl : lam * M ≤ ntVanAlbadaCFLBound) (j : ℤ) :
    |lam * (f (ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) (j + 1)) -
          f (ntMidpoint lam u (fun k ↦ a (u k) * vanAlbadaSlope u k) j)) +
        (1 / 8 : ℝ) * (vanAlbadaSlope u (j + 1) - vanAlbadaSlope u j)| ≤
      (1 / 2 : ℝ) * |u (j + 1) - u j| := by
  set r : ℝ := (lam / 2) * M * ((1 + Real.sqrt 2) / 2) * (hi - lo)
  have hlohi : 0 ≤ hi - lo := sub_nonneg.mpr ((hu_mem j).1.trans (hu_mem j).2)
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hm_mem : ∀ k : ℤ,
      ntMidpoint lam u (fun i ↦ a (u i) * vanAlbadaSlope u i) k ∈ Set.Icc (lo - r) (hi + r) :=
    ntVanAlbada_midpoint_mem_Icc hlam hM hu_mem ha
  simpa only [ntMidpoint_apply, smul_eq_mul] using
    nt_pointwise_increment_bound_on (convex_Icc (lo - r) (hi + r)) hlam hf ha hcfl
      (u j) (u (j + 1)) (vanAlbadaSlope u j) (vanAlbadaSlope u (j + 1))
      ⟨by linarith [(hu_mem j).1], by linarith [(hu_mem j).2]⟩
      ⟨by linarith [(hu_mem (j + 1)).1], by linarith [(hu_mem (j + 1)).2]⟩
      (by simpa [ntMidpoint_apply] using hm_mem j)
      (by simpa [ntMidpoint_apply] using hm_mem (j + 1))
      (by rw [vanAlbadaSlope_def]; exact abs_vanAlbada_le_right _ _)
      (by rw [vanAlbadaSlope_def, add_sub_cancel_right]; exact abs_vanAlbada_le_left _ _)
      (abs_vanAlbadaSlope_sub_le u j)

/-- Generalized CFL bound on the modified flux `ntModifiedFlux` for all `0 ≤ lam`:
`|\lambda (g_{j+1} - g_j)| \le \frac{1}{2} |u_{j+1} - u_j|`. -/
theorem ntVanAlbada_modifiedFlux_bound {f a : ℝ → ℝ} {lam M : ℝ} (u : ℤ → ℝ)
    (hlam : 0 ≤ lam) (hf : ∀ x, HasDerivAt f (a x) x) (ha : ∀ x, |a x| ≤ M)
    (hcfl : lam * M ≤ ntVanAlbadaCFLBound) (j : ℤ) :
    |lam * (ntModifiedFlux f lam u (vanAlbadaSlope u)
          (fun k ↦ a (u k) * vanAlbadaSlope u k) (j + 1) -
        ntModifiedFlux f lam u (vanAlbadaSlope u)
          (fun k ↦ a (u k) * vanAlbadaSlope u k) j)| ≤
      (1 / 2 : ℝ) * |u (j + 1) - u j| := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp only [zero_mul, abs_zero]; exact mul_nonneg (by norm_num) (abs_nonneg _)
  · let f' : ℤ → ℝ := fun k ↦ a (u k) * vanAlbadaSlope u k
    have hrewrite :
        lam * (ntModifiedFlux f lam u (vanAlbadaSlope u) f' (j + 1) -
            ntModifiedFlux f lam u (vanAlbadaSlope u) f' j) =
          lam * (f (ntMidpoint lam u f' (j + 1)) - f (ntMidpoint lam u f' j)) +
            (1 / 8 : ℝ) * (vanAlbadaSlope u (j + 1) - vanAlbadaSlope u j) := by
      rw [ntModifiedFlux_apply, ntModifiedFlux_apply]; simp only [smul_eq_mul]
      field_simp [hlam_pos.ne']; ring
    rw [hrewrite]; exact ntVanAlbada_increment_bound u hlam hf ha hcfl j

end NTVanAlbadaEstimates

/-! ### 3. Main TVD Stability Theorem and Multi-Step Iteration -/

section MainTVD

/-- Bounded discrete total variation is preserved by one step of `ntVanAlbadaStep` for all
`0 ≤ lam` under the NT–van Albada CFL condition `lam * M ≤ ntVanAlbadaCFLBound`. -/
theorem hasBoundedDiscreteTV_ntVanAlbadaStep {f a : ℝ → ℝ} {lam M : ℝ} {u : ℤ → ℝ}
    (hlam : 0 ≤ lam) (hf : ∀ x, HasDerivAt f (a x) x) (ha : ∀ x, |a x| ≤ M)
    (hcfl : lam * M ≤ ntVanAlbadaCFLBound) (hu : HasBoundedDiscreteTV u) :
    HasBoundedDiscreteTV (ntVanAlbadaStep f a lam u) :=
  (ntStep_cfl_of_increment_bound hu
    (ntVanAlbada_increment_bound u hlam hf ha hcfl)).1

/-- Total-variation diminishing (TVD) stability of the scalar Nessyahu–Tadmor scheme with the
van Albada slope limiter and exact flux derivative: for `0 ≤ lam`, `∀ x, HasDerivAt f (a x) x`,
`∀ x, |a x| ≤ M`, `lam * M ≤ ntVanAlbadaCFLBound`, and `HasBoundedDiscreteTV u`, one step
satisfies `discreteTotalVariation (ntVanAlbadaStep f a lam u) ≤ discreteTotalVariation u`. -/
theorem discreteTotalVariation_ntVanAlbadaStep_le {f a : ℝ → ℝ} {lam M : ℝ} {u : ℤ → ℝ}
    (hlam : 0 ≤ lam) (hf : ∀ x, HasDerivAt f (a x) x) (ha : ∀ x, |a x| ≤ M)
    (hcfl : lam * M ≤ ntVanAlbadaCFLBound) (hu : HasBoundedDiscreteTV u) :
    discreteTotalVariation (ntVanAlbadaStep f a lam u) ≤ discreteTotalVariation u :=
  (ntStep_cfl_of_increment_bound hu
    (ntVanAlbada_increment_bound u hlam hf ha hcfl)).2

/-- Localized convex-interval bounded-TV preservation for `ntVanAlbadaStep`: when
`u k ∈ Set.Icc lo hi` for all `k : ℤ`, `0 ≤ lam`, `0 ≤ M`, and `f` satisfies
`HasDerivAt f (a x) x` and `|a x| ≤ M` on the enlarged convex interval
`Set.Icc (lo - r) (hi + r)` with `r = (lam / 2) * M * ((1 + Real.sqrt 2) / 2) * (hi - lo)`,
`lam * M ≤ ntVanAlbadaCFLBound` and `HasBoundedDiscreteTV u` imply
`HasBoundedDiscreteTV (ntVanAlbadaStep f a lam u)`. -/
theorem hasBoundedDiscreteTV_ntVanAlbadaStep_of_mem_Icc
    {f a : ℝ → ℝ} {lam lo hi M : ℝ} {u : ℤ → ℝ}
    (hlam : 0 ≤ lam) (hM : 0 ≤ M) (hu_mem : ∀ k : ℤ, u k ∈ Set.Icc lo hi)
    (hf : ∀ x ∈ Set.Icc (lo - (lam / 2) * M * ((1 + Real.sqrt 2) / 2) * (hi - lo))
        (hi + (lam / 2) * M * ((1 + Real.sqrt 2) / 2) * (hi - lo)),
      HasDerivAt f (a x) x)
    (ha : ∀ x ∈ Set.Icc (lo - (lam / 2) * M * ((1 + Real.sqrt 2) / 2) * (hi - lo))
        (hi + (lam / 2) * M * ((1 + Real.sqrt 2) / 2) * (hi - lo)),
      |a x| ≤ M)
    (hcfl : lam * M ≤ ntVanAlbadaCFLBound) (hu : HasBoundedDiscreteTV u) :
    HasBoundedDiscreteTV (ntVanAlbadaStep f a lam u) :=
  (ntStep_cfl_of_increment_bound hu
    (ntVanAlbada_increment_bound_of_mem_Icc hlam hM hu_mem hf ha hcfl)).1

/-- Localized convex-interval TVD stability for the Nessyahu–Tadmor scheme with van Albada
slopes: when `u k ∈ Set.Icc lo hi` for all `k : ℤ`, `0 ≤ lam`, `0 ≤ M`, and `f` satisfies
`HasDerivAt f (a x) x` and `|a x| ≤ M` on the enlarged convex interval `Set.Icc (lo - r) (hi + r)`
with `r = (lam / 2) * M * ((1 + Real.sqrt 2) / 2) * (hi - lo)`, the CFL condition
`lam * M ≤ ntVanAlbadaCFLBound` and `HasBoundedDiscreteTV u` imply
`discreteTotalVariation (ntVanAlbadaStep f a lam u) ≤ discreteTotalVariation u`. -/
theorem discreteTotalVariation_ntVanAlbadaStep_le_of_mem_Icc
    {f a : ℝ → ℝ} {lam lo hi M : ℝ} {u : ℤ → ℝ}
    (hlam : 0 ≤ lam) (hM : 0 ≤ M) (hu_mem : ∀ k : ℤ, u k ∈ Set.Icc lo hi)
    (hf : ∀ x ∈ Set.Icc (lo - (lam / 2) * M * ((1 + Real.sqrt 2) / 2) * (hi - lo))
        (hi + (lam / 2) * M * ((1 + Real.sqrt 2) / 2) * (hi - lo)),
      HasDerivAt f (a x) x)
    (ha : ∀ x ∈ Set.Icc (lo - (lam / 2) * M * ((1 + Real.sqrt 2) / 2) * (hi - lo))
        (hi + (lam / 2) * M * ((1 + Real.sqrt 2) / 2) * (hi - lo)),
      |a x| ≤ M)
    (hcfl : lam * M ≤ ntVanAlbadaCFLBound) (hu : HasBoundedDiscreteTV u) :
    discreteTotalVariation (ntVanAlbadaStep f a lam u) ≤ discreteTotalVariation u :=
  (ntStep_cfl_of_increment_bound hu
    (ntVanAlbada_increment_bound_of_mem_Icc hlam hM hu_mem hf ha hcfl)).2

/-- Staggered conservative TVD stability for the Nessyahu–Tadmor scheme with van Albada slopes:
for `0 < lam`, `ntConservativeStep` with `ntModifiedFlux`, `vanAlbadaSlope`, and
`f'_j = a(u_j) u'_j` is TVD under `lam * M ≤ ntVanAlbadaCFLBound`. -/
theorem discreteTotalVariation_ntVanAlbadaConservativeStep_le
    {f a : ℝ → ℝ} {lam M : ℝ} {u : ℤ → ℝ}
    (hlam : 0 < lam) (hf : ∀ x, HasDerivAt f (a x) x) (ha : ∀ x, |a x| ≤ M)
    (hcfl : lam * M ≤ ntVanAlbadaCFLBound) (hu : HasBoundedDiscreteTV u) :
    discreteTotalVariation
        (ntConservativeStep lam u
          (ntModifiedFlux f lam u (vanAlbadaSlope u)
            (fun j ↦ a (u j) * vanAlbadaSlope u j))) ≤
      discreteTotalVariation u := by
  rw [← ntVanAlbadaStep_eq_ntConservativeStep hlam.ne']
  exact discreteTotalVariation_ntVanAlbadaStep_le hlam.le hf ha hcfl hu

/-- Nessyahu–Tadmor van Albada TVD stability with `a := deriv f` and supremum wave-speed CFL
condition `lam * (⨆ x : ℝ, |deriv f x|) ≤ ntVanAlbadaCFLBound`. -/
theorem discreteTotalVariation_ntVanAlbadaStep_deriv_le
    {f : ℝ → ℝ} {lam : ℝ} {u : ℤ → ℝ}
    (hlam : 0 ≤ lam) (hf : Differentiable ℝ f)
    (hbdd : BddAbove (Set.range fun x ↦ |deriv f x|))
    (hcfl : lam * (⨆ x : ℝ, |deriv f x|) ≤ ntVanAlbadaCFLBound)
    (hu : HasBoundedDiscreteTV u) :
    discreteTotalVariation (ntVanAlbadaStep f (deriv f) lam u) ≤ discreteTotalVariation u :=
  discreteTotalVariation_ntVanAlbadaStep_le hlam (fun x ↦ (hf x).hasDerivAt)
    (fun x ↦ le_ciSup hbdd x) hcfl hu

/-- Conservative two-decimal CFL corollary matching the truncated `\approx 0.24` bound in
`\eqref{eq:NT CFL}`: if `0 ≤ lam`, `∀ x, HasDerivAt f (a x) x`, `∀ x, |a x| ≤ M`,
`lam * M ≤ 24 / 100`, and `HasBoundedDiscreteTV u`, then `ntVanAlbadaStep f a lam u` is TVD. -/
theorem discreteTotalVariation_ntVanAlbadaStep_le_of_cfl_24
    {f a : ℝ → ℝ} {lam M : ℝ} {u : ℤ → ℝ}
    (hlam : 0 ≤ lam) (hf : ∀ x, HasDerivAt f (a x) x) (ha : ∀ x, |a x| ≤ M)
    (hcfl : lam * M ≤ 24 / 100) (hu : HasBoundedDiscreteTV u) :
    discreteTotalVariation (ntVanAlbadaStep f a lam u) ≤ discreteTotalVariation u :=
  discreteTotalVariation_ntVanAlbadaStep_le hlam hf ha
    (hcfl.trans ntVanAlbadaCFLBound_gt_and_lt.1.le) hu

/-- Remark 3.4 (non-sharpness of `\eqref{eq:NT CFL}`): `1 / 2` strictly exceeds
`ntVanAlbadaCFLBound`. -/
theorem not_half_le_ntVanAlbadaCFLBound : ¬ ((1 / 2 : ℝ) ≤ ntVanAlbadaCFLBound) := by
  linarith [ntVanAlbadaCFLBound_gt_and_lt.2]

/-- Remark 3.4: for linear advection `f = id` and `a ≡ 1` at `lam = 1 / 2` (which exceeds
`ntVanAlbadaCFLBound`), the NT–van Albada scheme reduces to exact grid shift
`ntVanAlbadaStep id (fun _ ↦ (1 : ℝ)) (1 / 2) u j = u j`. -/
theorem ntVanAlbadaStep_id_half (u : ℤ → ℝ) (j : ℤ) :
    ntVanAlbadaStep id (fun _ ↦ (1 : ℝ)) (1 / 2) u j = u j := by
  rw [ntVanAlbadaStep_apply, ntStep_apply, ntMidpoint_apply, ntMidpoint_apply]
  simp only [id_eq, one_mul, smul_eq_mul]
  ring

/-- Remark 3.4: at `lam = 1 / 2 > ntVanAlbadaCFLBound`, linear advection `f = id`, `a ≡ 1`
preserves discrete total variation identically for every `u : ℤ → ℝ`. -/
theorem discreteTotalVariation_ntVanAlbadaStep_id_half (u : ℤ → ℝ) :
    discreteTotalVariation (ntVanAlbadaStep id (fun _ ↦ (1 : ℝ)) (1 / 2) u) =
      discreteTotalVariation u := by
  have hfun : ntVanAlbadaStep id (fun _ ↦ (1 : ℝ)) (1 / 2) u = u :=
    funext (ntVanAlbadaStep_id_half u)
  rw [hfun]

/-- Preservation of `HasBoundedDiscreteTV` over arbitrary `n : ℕ` iterations of `ntVanAlbadaStep`
under `0 ≤ lam`, `∀ x, HasDerivAt f (a x) x`, `∀ x, |a x| ≤ M`,
`lam * M ≤ ntVanAlbadaCFLBound`, and `HasBoundedDiscreteTV u`. -/
theorem hasBoundedDiscreteTV_ntVanAlbadaStep_iterate {f a : ℝ → ℝ} {lam M : ℝ} {u : ℤ → ℝ}
    (hlam : 0 ≤ lam) (hf : ∀ x, HasDerivAt f (a x) x) (ha : ∀ x, |a x| ≤ M)
    (hcfl : lam * M ≤ ntVanAlbadaCFLBound) (hu : HasBoundedDiscreteTV u) (n : ℕ) :
    HasBoundedDiscreteTV ((ntVanAlbadaStep f a lam)^[n] u) := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hasBoundedDiscreteTV_ntVanAlbadaStep hlam hf ha hcfl ih

/-- Multi-step TVD stability over arbitrary `n : ℕ` iterations of `ntVanAlbadaStep` under
`0 ≤ lam`, `∀ x, HasDerivAt f (a x) x`, `∀ x, |a x| ≤ M`, `lam * M ≤ ntVanAlbadaCFLBound`,
and `HasBoundedDiscreteTV u`:
`discreteTotalVariation ((ntVanAlbadaStep f a lam)^[n] u) ≤ discreteTotalVariation u`. -/
theorem discreteTotalVariation_ntVanAlbadaStep_iterate_le {f a : ℝ → ℝ} {lam M : ℝ}
    {u : ℤ → ℝ} (hlam : 0 ≤ lam) (hf : ∀ x, HasDerivAt f (a x) x) (ha : ∀ x, |a x| ≤ M)
    (hcfl : lam * M ≤ ntVanAlbadaCFLBound) (hu : HasBoundedDiscreteTV u) (n : ℕ) :
    discreteTotalVariation ((ntVanAlbadaStep f a lam)^[n] u) ≤ discreteTotalVariation u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (discreteTotalVariation_ntVanAlbadaStep_le hlam hf ha hcfl
      (hasBoundedDiscreteTV_ntVanAlbadaStep_iterate hlam hf ha hcfl hu n)).trans ih

end MainTVD

/-! ### 4. Jacobian-Free Minmod Flux-Slope Companion Variant -/

section MinmodFluxVariant

/-- Jacobian-free minmod numerical flux slope
$f'_j = \mathrm{minmod}(f(u_j) - f(u_{j - 1}), f(u_{j + 1}) - f(u_j))$. -/
noncomputable def minmodFluxSlope (f : ℝ → ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  minmod (f (u j) - f (u (j - 1))) (f (u (j + 1)) - f (u j))

theorem minmodFluxSlope_def (f : ℝ → ℝ) (u : ℤ → ℝ) (j : ℤ) :
    minmodFluxSlope f u j = minmod (f (u j) - f (u (j - 1))) (f (u (j + 1)) - f (u j)) := rfl

private lemma ntVanAlbada_minmodFlux_increment_bound {f : ℝ → ℝ} {lam M : ℝ} (u : ℤ → ℝ)
    (hlam : 0 ≤ lam) (hLip : ∀ x y, |f y - f x| ≤ M * |y - x|)
    (hcfl : (lam * M) * (1 + lam * M) + Real.sqrt 2 / 8 ≤ 1 / 2) (j : ℤ) :
    |lam * (f (ntMidpoint lam u (minmodFluxSlope f u) (j + 1)) -
          f (ntMidpoint lam u (minmodFluxSlope f u) j)) +
        (1 / 8 : ℝ) * (vanAlbadaSlope u (j + 1) - vanAlbadaSlope u j)| ≤
      (1 / 2 : ℝ) * |u (j + 1) - u j| := by
  let f' : ℤ → ℝ := minmodFluxSlope f u
  have hM : 0 ≤ M := by
    have h1 : |f 1 - f 0| ≤ M * 1 := by simpa using hLip 0 1
    linarith [abs_nonneg (f 1 - f 0)]
  have hcfl_nn : 0 ≤ lam * M := mul_nonneg hlam hM
  have hf'_succ : |f' (j + 1)| ≤ M * |u (j + 1) - u j| :=
    (abs_minmod_le_left _ _).trans (by rw [add_sub_cancel_right]; exact hLip (u j) (u (j + 1)))
  have hf'_curr : |f' j| ≤ M * |u (j + 1) - u j| :=
    (abs_minmod_le_right _ _).trans (hLip (u j) (u (j + 1)))
  have hmid : |ntMidpoint lam u f' (j + 1) - ntMidpoint lam u f' j| ≤
      (1 + lam * M) * |u (j + 1) - u j| := by
    have hmid_eq : ntMidpoint lam u f' (j + 1) - ntMidpoint lam u f' j =
        (u (j + 1) - u j) - (lam / 2) * (f' (j + 1) - f' j) := by
      rw [ntMidpoint_apply, ntMidpoint_apply]; simp only [smul_eq_mul]; ring
    calc |ntMidpoint lam u f' (j + 1) - ntMidpoint lam u f' j|
      _ ≤ |u (j + 1) - u j| + (lam / 2) * (|f' (j + 1)| + |f' j|) := by
          rw [hmid_eq]
          refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
          rw [abs_mul, abs_of_nonneg (div_nonneg hlam zero_le_two)]
          exact mul_le_mul_of_nonneg_left (abs_sub _ _) (div_nonneg hlam zero_le_two)
      _ ≤ |u (j + 1) - u j| + (lam / 2) * (M * |u (j + 1) - u j| + M * |u (j + 1) - u j|) := by
          gcongr
      _ = (1 + lam * M) * |u (j + 1) - u j| := by ring
  have h1 : lam * |f (ntMidpoint lam u f' (j + 1)) - f (ntMidpoint lam u f' j)| ≤
      (lam * M) * |ntMidpoint lam u f' (j + 1) - ntMidpoint lam u f' j| := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hLip _ _) hlam
  calc |lam * (f (ntMidpoint lam u f' (j + 1)) - f (ntMidpoint lam u f' j)) +
          (1 / 8 : ℝ) * (vanAlbadaSlope u (j + 1) - vanAlbadaSlope u j)|
    _ ≤ lam * |f (ntMidpoint lam u f' (j + 1)) - f (ntMidpoint lam u f' j)| +
          (1 / 8 : ℝ) * |vanAlbadaSlope u (j + 1) - vanAlbadaSlope u j| :=
        abs_nt_increment_le hlam u (vanAlbadaSlope u) f' j
    _ ≤ (lam * M) * ((1 + lam * M) * |u (j + 1) - u j|) + (Real.sqrt 2 / 8) * |u (j + 1) - u j| :=
        add_le_add (h1.trans (mul_le_mul_of_nonneg_left hmid hcfl_nn))
          (ntVanAlbada_est_slope_diff u j)
    _ = ((lam * M) * (1 + lam * M) + Real.sqrt 2 / 8) * |u (j + 1) - u j| := by ring
    _ ≤ (1 / 2 : ℝ) * |u (j + 1) - u j| := mul_le_mul_of_nonneg_right hcfl (abs_nonneg _)

/-- Bounded discrete total variation is preserved by one step of the Jacobian-free NT scheme
combining `vanAlbadaSlope` with `minmodFluxSlope` under `M`-Lipschitz flux and
`(lam * M) * (1 + lam * M) + √2 / 8 ≤ 1 / 2`. -/
theorem hasBoundedDiscreteTV_ntVanAlbadaStep_minmodFlux {f : ℝ → ℝ} {lam M : ℝ} {u : ℤ → ℝ}
    (hlam : 0 ≤ lam) (hLip : ∀ x y, |f y - f x| ≤ M * |y - x|)
    (hcfl : (lam * M) * (1 + lam * M) + Real.sqrt 2 / 8 ≤ 1 / 2)
    (hu : HasBoundedDiscreteTV u) :
    HasBoundedDiscreteTV (ntStep f lam u (vanAlbadaSlope u) (minmodFluxSlope f u)) :=
  (ntStep_cfl_of_increment_bound hu (ntVanAlbada_minmodFlux_increment_bound u hlam hLip hcfl)).1

/-- TVD stability of the Jacobian-free NT scheme combining `vanAlbadaSlope` with
`minmodFluxSlope` under `M`-Lipschitz flux and `(lam * M) * (1 + lam * M) + √2 / 8 ≤ 1 / 2`. -/
theorem discreteTotalVariation_ntVanAlbadaStep_minmodFlux_le {f : ℝ → ℝ} {lam M : ℝ} {u : ℤ → ℝ}
    (hlam : 0 ≤ lam) (hLip : ∀ x y, |f y - f x| ≤ M * |y - x|)
    (hcfl : (lam * M) * (1 + lam * M) + Real.sqrt 2 / 8 ≤ 1 / 2)
    (hu : HasBoundedDiscreteTV u) :
    discreteTotalVariation (ntStep f lam u (vanAlbadaSlope u) (minmodFluxSlope f u)) ≤
      discreteTotalVariation u :=
  (ntStep_cfl_of_increment_bound hu (ntVanAlbada_minmodFlux_increment_bound u hlam hLip hcfl)).2

/-- Specialization of `discreteTotalVariation_ntVanAlbadaStep_minmodFlux_le` to differentiable
fluxes satisfying `0 ≤ lam`, `∀ x, HasDerivAt f (a x) x`, `∀ x, |a x| ≤ M`,
`lam * M ≤ ntVanAlbadaCFLBound`, and `HasBoundedDiscreteTV u`. -/
theorem discreteTotalVariation_ntVanAlbadaStep_minmodFlux_le_of_cflBound
    {f a : ℝ → ℝ} {lam M : ℝ} {u : ℤ → ℝ}
    (hlam : 0 ≤ lam) (hf : ∀ x, HasDerivAt f (a x) x) (ha : ∀ x, |a x| ≤ M)
    (hcfl : lam * M ≤ ntVanAlbadaCFLBound) (hu : HasBoundedDiscreteTV u) :
    discreteTotalVariation (ntStep f lam u (vanAlbadaSlope u) (minmodFluxSlope f u)) ≤
      discreteTotalVariation u := by
  have hcfl_nn : 0 ≤ lam * M := mul_nonneg hlam ((abs_nonneg _).trans (ha 0))
  have hs_ge : (1 : ℝ) ≤ (1 + Real.sqrt 2) / 2 := by
    have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hquad : (lam * M) * (1 + lam * M) + Real.sqrt 2 / 8 ≤ 1 / 2 := by
    have hmul : lam * M ≤ ((1 + Real.sqrt 2) / 2) * (lam * M) := le_mul_of_one_le_left hcfl_nn hs_ge
    have hmul2 : (lam * M) * (1 + lam * M) ≤
        (lam * M) * (1 + ((1 + Real.sqrt 2) / 2) * (lam * M)) :=
      mul_le_mul_of_nonneg_left (by linarith) hcfl_nn
    linarith [cfl_quadratic_le_half_of_le hcfl_nn hcfl]
  exact discreteTotalVariation_ntVanAlbadaStep_minmodFlux_le hlam
    (abs_sub_le_of_hasDerivAt_bound hf ha) hquad hu

end MinmodFluxVariant

/-! ### 5. Periodic Nessyahu–Tadmor Scheme and TVD Stability -/

section PeriodicNT

/-- Periodic midpoint predictor state $u_j^{n+1/2} = \bar{u}_j^n - \frac{\lambda}{2} f'_j$ on
`Fin N`. -/
noncomputable def ntMidpointPeriodic {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} (lam : ℝ) (u f' : Fin N → E) (j : Fin N) : E :=
  u j - (lam / 2) • f' j

theorem ntMidpointPeriodic_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} (lam : ℝ) (u f' : Fin N → E) :
    ntMidpointPeriodic lam u f' = fun j ↦ u j - (lam / 2) • f' j := rfl

@[simp, grind =]
theorem ntMidpointPeriodic_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} (lam : ℝ) (u f' : Fin N → E) (j : Fin N) :
    ntMidpointPeriodic lam u f' j = u j - (lam / 2) • f' j := rfl

/-- Periodic second-order staggered Nessyahu–Tadmor update on `Fin N` (`[NeZero N]`). -/
noncomputable def ntStepPeriodic {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} [NeZero N] (f : E → E) (lam : ℝ) (u u' f' : Fin N → E) (j : Fin N) : E :=
  (1 / 2 : ℝ) • (u j + u (NumericalAnalysis.periodicNext j)) +
    (1 / 8 : ℝ) • (u' j - u' (NumericalAnalysis.periodicNext j)) -
    lam • (f (ntMidpointPeriodic lam u f' (NumericalAnalysis.periodicNext j)) -
      f (ntMidpointPeriodic lam u f' j))

theorem ntStepPeriodic_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} [NeZero N] (f : E → E) (lam : ℝ) (u u' f' : Fin N → E) :
    ntStepPeriodic f lam u u' f' = fun j ↦
      (1 / 2 : ℝ) • (u j + u (NumericalAnalysis.periodicNext j)) +
        (1 / 8 : ℝ) • (u' j - u' (NumericalAnalysis.periodicNext j)) -
        lam • (f (ntMidpointPeriodic lam u f' (NumericalAnalysis.periodicNext j)) -
          f (ntMidpointPeriodic lam u f' j)) := rfl

@[simp, grind =]
theorem ntStepPeriodic_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} [NeZero N] (f : E → E) (lam : ℝ) (u u' f' : Fin N → E) (j : Fin N) :
    ntStepPeriodic f lam u u' f' j =
      (1 / 2 : ℝ) • (u j + u (NumericalAnalysis.periodicNext j)) +
        (1 / 8 : ℝ) • (u' j - u' (NumericalAnalysis.periodicNext j)) -
        lam • (f (ntMidpointPeriodic lam u f' (NumericalAnalysis.periodicNext j)) -
          f (ntMidpointPeriodic lam u f' j)) := rfl

/-- One periodic step of the scalar Nessyahu–Tadmor scheme with van Albada reconstructed slopes
`vanAlbadaSlopePeriodic` and exact flux-derivative predictor slopes `f'_j = a(u_j) u'_j`. -/
noncomputable def ntVanAlbadaStepPeriodic {N : ℕ} [NeZero N]
    (f a : ℝ → ℝ) (lam : ℝ) (u : Fin N → ℝ) : Fin N → ℝ :=
  ntStepPeriodic f lam u (vanAlbadaSlopePeriodic u) (fun j ↦ a (u j) * vanAlbadaSlopePeriodic u j)

theorem ntVanAlbadaStepPeriodic_def {N : ℕ} [NeZero N]
    (f a : ℝ → ℝ) (lam : ℝ) (u : Fin N → ℝ) :
    ntVanAlbadaStepPeriodic f a lam u =
      ntStepPeriodic f lam u (vanAlbadaSlopePeriodic u)
        (fun j ↦ a (u j) * vanAlbadaSlopePeriodic u j) := rfl

@[simp, grind =]
theorem ntVanAlbadaStepPeriodic_apply {N : ℕ} [NeZero N]
    (f a : ℝ → ℝ) (lam : ℝ) (u : Fin N → ℝ) (j : Fin N) :
    ntVanAlbadaStepPeriodic f a lam u j =
      ntStepPeriodic f lam u (vanAlbadaSlopePeriodic u)
        (fun k ↦ a (u k) * vanAlbadaSlopePeriodic u k) j := rfl

private lemma periodicTotalVariation_ntStep_le_of_increment_bound {N : ℕ} [NeZero N]
    {f : ℝ → ℝ} {lam : ℝ} {u u' f' : Fin N → ℝ}
    (hinc : ∀ j : Fin N,
      |lam * (f (ntMidpointPeriodic lam u f' (NumericalAnalysis.periodicNext j)) -
            f (ntMidpointPeriodic lam u f' j)) +
          (1 / 8 : ℝ) * (u' (NumericalAnalysis.periodicNext j) - u' j)| ≤
        (1 / 2 : ℝ) * |u (NumericalAnalysis.periodicNext j) - u j|) :
    NumericalAnalysis.periodicTotalVariation (ntStepPeriodic f lam u u' f') ≤
      NumericalAnalysis.periodicTotalVariation u := by
  classical
  let δ : Fin N → ℝ := fun j ↦
    lam * (f (ntMidpointPeriodic lam u f' (NumericalAnalysis.periodicNext j)) -
          f (ntMidpointPeriodic lam u f' j)) +
      (1 / 8 : ℝ) * (u' (NumericalAnalysis.periodicNext j) - u' j)
  let Δ : Fin N → ℝ := fun j ↦ u (NumericalAnalysis.periodicNext j) - u j
  let C : Fin N → ℝ := fun j ↦ if Δ j = 0 then 0 else 1 / 2 - δ j / Δ j
  have hbound_div : ∀ j : Fin N, Δ j ≠ 0 → |δ j / Δ j| ≤ 1 / 2 := fun j hΔ ↦ by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hΔ)]; exact hinc j
  refine NumericalAnalysis.periodicTotalVariation_le_of_hartenIncremental
    (C := C) (D := fun _ ↦ 0) (fun j ↦ ?_) (fun j ↦ ?_) (fun _ ↦ le_rfl) (fun j ↦ ?_)
  · dsimp only [C]; split_ifs with hΔ
    · have hδ0 : δ j = 0 := abs_nonpos_iff.mp (by
        have h := hinc j; rw [show u (NumericalAnalysis.periodicNext j) - u j = 0 from hΔ] at h
        simpa [δ] using h)
      have hsub : ntStepPeriodic f lam u u' f' j = u j + (1 / 2 : ℝ) * Δ j - δ j := by
        rw [ntStepPeriodic_apply]; simp only [smul_eq_mul]; dsimp only [Δ, δ]; ring
      rw [hsub, hΔ, hδ0]; ring
    · rw [ntStepPeriodic_apply]; simp only [smul_eq_mul, zero_mul, sub_zero]
      have hmul : (1 / 2 - δ j / Δ j) * Δ j = (1 / 2 : ℝ) * Δ j - δ j := by
        rw [sub_mul, div_mul_cancel₀ _ hΔ]
      rw [hmul]; dsimp only [Δ, δ]; ring
  · dsimp only [C]; split_ifs with hΔ
    · exact le_rfl
    · linarith [(abs_le.mp (hbound_div j hΔ)).2]
  · dsimp only [C]; rw [add_zero]; split_ifs with hΔ
    · norm_num
    · linarith [(abs_le.mp (hbound_div j hΔ)).1]

private lemma ntVanAlbadaPeriodic_increment_bound {N : ℕ} [NeZero N]
    {f a : ℝ → ℝ} {lam M : ℝ} (u : Fin N → ℝ)
    (hlam : 0 ≤ lam) (hf : ∀ x, HasDerivAt f (a x) x) (ha : ∀ x, |a x| ≤ M)
    (hcfl : lam * M ≤ ntVanAlbadaCFLBound) (j : Fin N) :
    |lam * (f (ntMidpointPeriodic lam u
            (fun k ↦ a (u k) * vanAlbadaSlopePeriodic u k) (NumericalAnalysis.periodicNext j)) -
          f (ntMidpointPeriodic lam u (fun k ↦ a (u k) * vanAlbadaSlopePeriodic u k) j)) +
        (1 / 8 : ℝ) * (vanAlbadaSlopePeriodic u (NumericalAnalysis.periodicNext j) -
          vanAlbadaSlopePeriodic u j)| ≤
      (1 / 2 : ℝ) * |u (NumericalAnalysis.periodicNext j) - u j| := by
  simpa only [ntMidpointPeriodic_apply, smul_eq_mul] using
    nt_pointwise_increment_bound hlam hf ha hcfl (u j) (u (NumericalAnalysis.periodicNext j))
      (vanAlbadaSlopePeriodic u j) (vanAlbadaSlopePeriodic u (NumericalAnalysis.periodicNext j))
      (by rw [vanAlbadaSlopePeriodic_def]; exact abs_vanAlbada_le_right _ _)
      (by rw [vanAlbadaSlopePeriodic_def, NumericalAnalysis.periodicPrev_periodicNext]
          exact abs_vanAlbada_le_left _ _)
      (abs_vanAlbadaSlopePeriodic_sub_le u j)

/-- Periodic TVD stability of the scalar Nessyahu–Tadmor scheme with the van Albada slope
limiter on `Fin N → ℝ` (`[NeZero N]`): under `0 ≤ lam`, `∀ x, HasDerivAt f (a x) x`,
`∀ x, |a x| ≤ M`, and `lam * M ≤ ntVanAlbadaCFLBound`, one periodic step satisfies
`periodicTotalVariation (ntVanAlbadaStepPeriodic f a lam u) ≤ periodicTotalVariation u`. -/
theorem periodicTotalVariation_ntVanAlbadaStep_le {N : ℕ} [NeZero N]
    {f a : ℝ → ℝ} {lam M : ℝ} {u : Fin N → ℝ}
    (hlam : 0 ≤ lam) (hf : ∀ x, HasDerivAt f (a x) x) (ha : ∀ x, |a x| ≤ M)
    (hcfl : lam * M ≤ ntVanAlbadaCFLBound) :
    NumericalAnalysis.periodicTotalVariation (ntVanAlbadaStepPeriodic f a lam u) ≤
      NumericalAnalysis.periodicTotalVariation u :=
  periodicTotalVariation_ntStep_le_of_increment_bound
    (ntVanAlbadaPeriodic_increment_bound u hlam hf ha hcfl)

end PeriodicNT

/-! ### 6. Concrete Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

private lemma ntPulse_forward_diff_eq_zero {j : ℤ} (hj : j ∉ ({(-1 : ℤ), 0} : Finset ℤ)) :
    |(if j + 1 = 0 then (2 : ℝ) else if 0 < j + 1 then 1 else 0) -
      (if j = 0 then (2 : ℝ) else if 0 < j then 1 else 0)| = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  rcases lt_trichotomy j 0 with hlt | rfl | hgt
  · simp [hj.2, hlt.not_gt, show ¬ (0 < j + 1) by omega, show j + 1 ≠ 0 by omega]
  · exact absurd rfl hj.2
  · simp [hj.2, hgt, show 0 < j + 1 by omega, show j + 1 ≠ 0 by omega]

/-- Bounded discrete total variation on a non-monotone discrete pulse `0, 2, 1`. -/
theorem hasBoundedDiscreteTV_ntPulse :
    HasBoundedDiscreteTV (fun j : ℤ ↦ if j = 0 then (2 : ℝ) else if 0 < j then 1 else 0) :=
  hasBoundedDiscreteTV_iff.mpr
    (summable_of_ne_finset_zero (s := {(-1 : ℤ), 0}) fun _ hj ↦ ntPulse_forward_diff_eq_zero hj)

/-- Exact total variation `3` on the non-monotone discrete pulse `0, 2, 1`. -/
theorem discreteTotalVariation_ntPulse :
    discreteTotalVariation (fun j : ℤ ↦ if j = 0 then (2 : ℝ) else if 0 < j then 1 else 0) =
      3 := by
  rw [discreteTotalVariation_def, tsum_eq_sum (s := {(-1 : ℤ), 0})
    (fun _ hj ↦ ntPulse_forward_diff_eq_zero hj), Finset.sum_pair (by decide : (-1 : ℤ) ≠ 0)]
  norm_num

/-- At the local peak `j = 0` of the non-monotone pulse `0, 2, 1`, `vanAlbadaSlope` takes the
nonzero value `-2 / 5` (unlike `minmod`, which vanishes at extrema). -/
theorem vanAlbadaSlope_ntPulse_zero :
    vanAlbadaSlope (fun j : ℤ ↦ if j = 0 then (2 : ℝ) else if 0 < j then 1 else 0) 0 =
      -(2 / 5) := by
  rw [vanAlbadaSlope_def, vanAlbada_def]; norm_num

/-- Nonlinear flux TVD witness: `ntVanAlbadaStep` with `f = Real.sin`, `a = Real.cos`,
`lam = 1 / 5` on the strictly non-monotone pulse `0, 2, 1` of positive total variation `3`. -/
theorem discreteTotalVariation_ntVanAlbadaStep_sin_pulse :
    0 < discreteTotalVariation
        (fun j : ℤ ↦ if j = 0 then (2 : ℝ) else if 0 < j then 1 else 0) ∧
      discreteTotalVariation
          (ntVanAlbadaStep Real.sin Real.cos (1 / 5)
            (fun j : ℤ ↦ if j = 0 then (2 : ℝ) else if 0 < j then 1 else 0)) ≤
        discreteTotalVariation
          (fun j : ℤ ↦ if j = 0 then (2 : ℝ) else if 0 < j then 1 else 0) :=
  ⟨by rw [discreteTotalVariation_ntPulse]; norm_num,
    discreteTotalVariation_ntVanAlbadaStep_le (M := 1) (by norm_num)
      Real.hasDerivAt_sin Real.abs_cos_le_one
      (lt_trans (by norm_num) ntVanAlbadaCFLBound_gt_and_lt.1).le hasBoundedDiscreteTV_ntPulse⟩

/-- Linear advection TVD witness at the conservative CFL number `lam = 24 / 100` on the discrete
unit step function. -/
theorem discreteTotalVariation_ntVanAlbadaStep_linear_unitStep :
    discreteTotalVariation
        (ntVanAlbadaStep id (fun _ ↦ (1 : ℝ)) (24 / 100)
          (fun j : ℤ ↦ if 0 ≤ j then (1 : ℝ) else 0)) ≤ 1 := by
  simpa [discreteTotalVariation_unitStep] using
    discreteTotalVariation_ntVanAlbadaStep_le (M := 1) (by norm_num)
      hasDerivAt_id (fun _ ↦ by norm_num)
      (by linarith [ntVanAlbadaCFLBound_gt_and_lt.1]) hasBoundedDiscreteTV_unitStep

/-- Periodic nonlinear flux TVD witness on `Fin 4 → ℝ` for `f = Real.sin`, `a = Real.cos`,
`lam = 1 / 5`, and a non-monotone periodic profile of positive total variation `4`. -/
theorem periodicTotalVariation_ntVanAlbadaStep_sin_witness :
    let u : Fin 4 → ℝ := ![0, 2, 1, 0]
    0 < NumericalAnalysis.periodicTotalVariation u ∧
      NumericalAnalysis.periodicTotalVariation
          (ntVanAlbadaStepPeriodic Real.sin Real.cos (1 / 5) u) ≤
        NumericalAnalysis.periodicTotalVariation u := by
  intro u
  refine ⟨?_, periodicTotalVariation_ntVanAlbadaStep_le (M := 1) (by norm_num)
    Real.hasDerivAt_sin Real.abs_cos_le_one
    (lt_trans (by norm_num) ntVanAlbadaCFLBound_gt_and_lt.1).le⟩
  have hnxt : ∀ i : Fin 4, NumericalAnalysis.periodicNext i = ⟨(i.1 + 1) % 4, by omega⟩ :=
    fun i ↦ Fin.ext (NumericalAnalysis.periodicNext_val i)
  rw [NumericalAnalysis.periodicTotalVariation_def, Fin.sum_univ_four]
  simp only [hnxt, u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]
  norm_num

/-- Burgers' flux TVD witness (Section 4.2, $f(u) = u^2 / 2$): instantiating
`discreteTotalVariation_ntVanAlbadaStep_le_of_mem_Icc` on `f := fun u : ℝ ↦ u ^ 2 / 2`,
`a := id`, `lam := 1 / 15`, `lo := 0`, `hi := 2`, `M := 3`, and the non-monotone pulse `0, 2, 1`
gives `TV = 3 > 0` and `TV (ntVanAlbadaStep ...) ≤ 3`. -/
theorem discreteTotalVariation_ntVanAlbadaStep_burgers_pulse :
    discreteTotalVariation
        (fun j : ℤ ↦ if j = 0 then (2 : ℝ) else if 0 < j then 1 else 0) = 3 ∧
      0 < discreteTotalVariation
          (fun j : ℤ ↦ if j = 0 then (2 : ℝ) else if 0 < j then 1 else 0) ∧
        discreteTotalVariation
            (ntVanAlbadaStep (fun u : ℝ ↦ u ^ 2 / 2) id (1 / 15)
              (fun j : ℤ ↦ if j = 0 then (2 : ℝ) else if 0 < j then 1 else 0)) ≤
          3 := by
  have htv :
      discreteTotalVariation (fun j : ℤ ↦ if j = 0 then (2 : ℝ) else if 0 < j then 1 else 0) =
        3 :=
    discreteTotalVariation_ntPulse
  refine ⟨htv, by rw [htv]; norm_num, ?_⟩
  rw [← htv]
  have hsqrt : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  refine discreteTotalVariation_ntVanAlbadaStep_le_of_mem_Icc
    (f := fun u : ℝ ↦ u ^ 2 / 2) (a := id) (lam := 1 / 15) (lo := 0) (hi := 2) (M := 3)
    (by norm_num) (by norm_num)
    (fun k ↦ by split_ifs <;> exact ⟨by norm_num, by norm_num⟩)
    (fun x _ ↦ by simpa using (hasDerivAt_pow 2 x).div_const 2)
    (fun x hx ↦ ?_)
    (by linarith [ntVanAlbadaCFLBound_gt_and_lt.1])
    hasBoundedDiscreteTV_ntPulse
  rcases hx with ⟨hlo, hhi⟩
  simp only [id_eq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Witnesses

end Papers.arxiv_2304_00437
