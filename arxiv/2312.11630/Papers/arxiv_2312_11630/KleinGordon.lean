module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Destounis, Valentin Boyanov,
   Rodrigo Panosso Macedo, "Pseudospectrum of de Sitter black holes", arXiv:2312.11630 (v2),
   https://arxiv.org/abs/2312.11630v2, DOI: https://doi.org/10.1103/PhysRevD.109.044023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Harmonics
public import Papers.arxiv_2312_11630.Spacetime

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Klein-Gordon Separation, Hyperboloidal Wave Transformation, and Horizon Boundary Conditions

Formalizes Sections 2.1–2.4 of Destounis, Boyanov, and Panosso Macedo,
"Pseudospectrum of de Sitter black holes" (`arXiv:2312.11630v2`), under standard Lean axioms.

## Main declarations

- `paramRedshift`, `rn_params_unique_of_roots`, `sds_params_unique_of_roots`: uniqueness of the
  RNdS and SdS parameters `(M, Q², Λ)` determined by positive horizon radii.
- `schwLineElemTR`, `schwLineElemTR_pullback_hyperboloidal`, `conformalRescaling_eq_of_lam_eq_rh`,
  `conformalRescaling_naive_xi_false`: hyperboloidal `(t, r)` pullback and conformal factor.
- `sphereLaplacian`, `sphericalHarmonic_laplacian_eq`, `kleinGordonStaticSpher`,
  `scalarPotential`, `kleinGordon_separation`, `kleinGordon_separation_sphericalHarmonic`,
  `scalarPotential_vanishes_at_horizons`: `S²` Laplacian eigenvalue, radial separation, horizon `V`.
- `hyperboloidalPullback`, `wave_eq_hyperboloidal_transform`, `hyperboloidal_ingoing_bc_identity`,
  `hyperboloidal_outgoing_bc_identity`, `hyperboloidal_ingoing_bc_at_horizon`,
  `hyperboloidal_outgoing_bc_at_horizon`, `metricP_cauchy_horizon`, `metricGamma_cauchy_horizon`,
  `outgoing_bc_cauchy_horizon_ne_zero`, `rndsSample_outgoing_bc_cauchy_horizon_ne_zero`,
  `hyperboloidal_ingoing_bc_tendsto_rh`, `hyperboloidal_outgoing_bc_tendsto_rL`: hyperboloidal
  wave transformation, horizon BCs, and Eq. (202) Cauchy-horizon outgoing BC disproof.

## Source correspondence

Formalizes Sections 2.1–2.4 (`eq:func_MQLambda`, `eq:M`–`eq:Lambda`, `eq:funcs_wave`,
`eq:func_p`, `waveeq`, `Vsc`, `ingoing`, `outgoing`, `eq:Operators_L1_L2`, `eq:hyp_pot`) of
`arXiv:2312.11630v2` (`dS_pseudospectrum.tex`).

## Formalization Notes

- Eq. (156) (`dS_pseudospectrum.tex:156`) writes `Ξ = σ / λ` (`σ = χ`) instead of `Ξ = r_h / χ`
  when `λ = r_h` (`conformalRescaling_naive_xi_false` vs `conformalRescaling_eq_of_lam_eq_rh`).
- Eq. (202) (`dS_pseudospectrum.tex:202`) writes `r = r_c` for the cosmological horizon outgoing
  boundary condition instead of `r = r_Λ` (`hyperboloidal_outgoing_bc_at_horizon`, disproved at
  `r_c` by `outgoing_bc_cauchy_horizon_ne_zero` and
  `rndsSample_outgoing_bc_cauchy_horizon_ne_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_11630

open scoped Real Topology

/-! ## 1. Horizon-Parameter Inverse Uniqueness (Sec. 2.1) -/

/-- Redshift function `f(r) = 1 - 2M/r + Q^2/r^2 - Λ r^2 / 3` in parameters `(M, Q^2, Λ)`. -/
def paramRedshift (M qsq lamC r : ℝ) : ℝ :=
  1 - 2 * M / r + qsq / r ^ 2 - lamC * r ^ 2 / 3

theorem paramRedshift_def (M qsq lamC : ℝ) :
    paramRedshift M qsq lamC = fun r ↦ 1 - 2 * M / r + qsq / r ^ 2 - lamC * r ^ 2 / 3 := by
  rfl

@[simp] theorem paramRedshift_apply (M qsq lamC r : ℝ) :
    paramRedshift M qsq lamC r = 1 - 2 * M / r + qsq / r ^ 2 - lamC * r ^ 2 / 3 := by rfl

private lemma clear_paramRedshift {M qsq lamC r : ℝ} (hr : r ≠ 0)
    (h : paramRedshift M qsq lamC r = 0) :
    (lamC / 3) * r ^ 4 - r ^ 2 + (2 * M) * r - qsq = 0 := by
  rw [paramRedshift_apply] at h
  have hmul : r ^ 2 * (1 - 2 * M / r + qsq / r ^ 2 - lamC * r ^ 2 / 3) = 0 := by rw [h, mul_zero]
  field_simp [hr] at hmul; linarith

/-- Uniqueness of `(M, Q^2, Λ)` determined by three positive horizon roots `0 < rc < rh < rL`. -/
theorem rn_params_unique_of_roots {rc rh rL M qsq lamC : ℝ}
    (hrc : 0 < rc) (hrc_rh : rc < rh) (hrh_rL : rh < rL)
    (h1 : paramRedshift M qsq lamC rc = 0) (h2 : paramRedshift M qsq lamC rh = 0)
    (h3 : paramRedshift M qsq lamC rL = 0) :
    M = horizonMass rc rh rL ∧ qsq = horizonChargeSq rc rh rL ∧
      lamC = horizonCosmConst rc rh rL := by
  have hrh : 0 < rh := lt_trans hrc hrc_rh
  have hd : 0 < horizonDenom rc rh rL := horizonDenom_pos hrc.le hrh (lt_trans hrh hrh_rL).le
  have p1 := clear_paramRedshift hrc.ne' h1
  have p2 := clear_paramRedshift hrh.ne' h2
  have p3 := clear_paramRedshift (lt_trans hrh hrh_rL).ne' h3
  have e12 : (lamC / 3) * (rc ^ 3 + rc ^ 2 * rh + rc * rh ^ 2 + rh ^ 3) -
      (rc + rh) + 2 * M = 0 :=
    (mul_eq_zero.mp (by linear_combination p2 - p1)).resolve_left (sub_pos.mpr hrc_rh).ne'
  have e23 : (lamC / 3) * (rh ^ 3 + rh ^ 2 * rL + rh * rL ^ 2 + rL ^ 3) -
      (rh + rL) + 2 * M = 0 :=
    (mul_eq_zero.mp (by linear_combination p3 - p2)).resolve_left (sub_pos.mpr hrh_rL).ne'
  have hlam : lamC = horizonCosmConst rc rh rL := by
    have heq : (lamC / 3) * horizonDenom rc rh rL - 1 = 0 := by
      rw [horizonDenom_def]
      exact (mul_eq_zero.mp (by linear_combination e23 - e12)).resolve_left
        (sub_pos.mpr (lt_trans hrc_rh hrh_rL)).ne'
    rw [horizonCosmConst_def]; field_simp [hd.ne']; linarith
  have hM : M = horizonMass rc rh rL := by
    rw [hlam, horizonCosmConst_def] at e12; rw [horizonMass_def]
    have hm := congr_arg (· * horizonDenom rc rh rL) e12
    field_simp [hd.ne'] at hm ⊢; rw [horizonDenom_def] at hm ⊢; linarith
  have hq : qsq = horizonChargeSq rc rh rL := by
    rw [hlam, hM, horizonCosmConst_def, horizonMass_def] at p1; rw [horizonChargeSq_def]
    have hq := congr_arg (· * horizonDenom rc rh rL) p1
    field_simp [hd.ne'] at hq ⊢; rw [horizonDenom_def] at hq ⊢; linarith
  exact ⟨hM, hq, hlam⟩

/-- Uniqueness of `(M, Λ)` in Schwarzschild-de Sitter (`Q^2 = 0`) from `0 < rh < rL`. -/
theorem sds_params_unique_of_roots {rh rL M lamC : ℝ} (hrh : 0 < rh) (hrh_rL : rh < rL)
    (h1 : paramRedshift M 0 lamC rh = 0) (h2 : paramRedshift M 0 lamC rL = 0) :
    M = horizonMass 0 rh rL ∧ lamC = horizonCosmConst 0 rh rL := by
  have hrL : 0 < rL := lt_trans hrh hrh_rL
  have hd : 0 < horizonDenom 0 rh rL := horizonDenom_pos le_rfl hrh hrL.le
  have q1 : (lamC / 3) * rh ^ 3 - rh + 2 * M = 0 :=
    (mul_eq_zero.mp (by linear_combination clear_paramRedshift hrh.ne' h1)).resolve_left hrh.ne'
  have q2 : (lamC / 3) * rL ^ 3 - rL + 2 * M = 0 :=
    (mul_eq_zero.mp (by linear_combination clear_paramRedshift hrL.ne' h2)).resolve_left hrL.ne'
  have hlam : lamC = horizonCosmConst 0 rh rL := by
    have heq : (lamC / 3) * horizonDenom 0 rh rL - 1 = 0 := by
      rw [horizonDenom_def]
      exact (mul_eq_zero.mp (by linear_combination q2 - q1)).resolve_left (sub_pos.mpr hrh_rL).ne'
    rw [horizonCosmConst_def]; field_simp [hd.ne']; linarith
  have hM : M = horizonMass 0 rh rL := by
    rw [hlam, horizonCosmConst_def] at q1; rw [horizonMass_def]
    have hm := congr_arg (· * horizonDenom 0 rh rL) q1
    field_simp [hd.ne'] at hm ⊢; rw [horizonDenom_def] at hm ⊢; linarith
  exact ⟨hM, hlam⟩

/-! ## 2. Hyperboloidal Metric Pullback and Conformal Factor (Sec. 2.2) -/

/-- `(t, r)` block `-f(r) dt^2 + f(r)⁻¹ dr^2` of the static spherically symmetric line element. -/
def schwLineElemTR (f : ℝ → ℝ) (r dt dr : ℝ) : ℝ := -f r * dt ^ 2 + (f r)⁻¹ * dr ^ 2

theorem schwLineElemTR_def (f : ℝ → ℝ) :
    schwLineElemTR f = fun r dt dr ↦ -f r * dt ^ 2 + (f r)⁻¹ * dr ^ 2 := by rfl

@[simp] theorem schwLineElemTR_apply (f : ℝ → ℝ) (r dt dr : ℝ) :
    schwLineElemTR f r dt dr = -f r * dt ^ 2 + (f r)⁻¹ * dr ^ 2 := by rfl

/-- Pullback of the Schwarzschild `(t, r)` line element to hyperboloidal minimal-gauge coordinates
`t = λ (τ - H(χ))`, `r = r_h / χ`. -/
theorem schwLineElemTR_pullback_hyperboloidal (p : SubextremalRNdS) {lam χ : ℝ}
    (hlam : 0 < lam) (hχ : χ ∈ Set.Ioo p.chiL 1) (dτ dχ : ℝ) :
    let dt := lam * (dτ - (p.metricGamma χ / p.metricP lam χ) * dχ)
    let dr := -(p.rh / χ ^ 2) * dχ
    schwLineElemTR p.redshift (p.rh / χ) dt dr =
      (lam * p.rh / χ ^ 2) * (-p.metricP lam χ * dτ ^ 2 +
        2 * p.metricGamma χ * dτ * dχ + p.metricW lam χ * dχ ^ 2) := by
  have hχ_pos : 0 < χ := lt_trans p.chiL_pos hχ.1
  have hp_pos : 0 < p.metricP lam χ := p.metricP_pos_on_Ioo hlam hχ
  have hf_eq : p.redshift (p.rh / χ) = (p.rh / (lam * χ ^ 2)) * p.metricP lam χ := by
    rw [p.metricP_eq_redshift lam hχ_pos.ne']; field_simp [hlam.ne', p.rh_ne_zero, hχ_pos.ne']
  dsimp only; rw [schwLineElemTR_apply, hf_eq, p.metricW_eq_div_metricP hlam hχ]
  field_simp [hlam.ne', p.rh_ne_zero, hχ_pos.ne', hp_pos.ne']; ring

/-- When `λ = r_h`, the full 4D RNdS line element pulls back to `(r_h / χ)^2 d\bar{s}^2`. -/
theorem conformalRescaling_eq_of_lam_eq_rh (p : SubextremalRNdS) {χ : ℝ}
    (hχ : χ ∈ Set.Ioo p.chiL 1) (dτ dχ dOmega2 : ℝ) :
    let dt := p.rh * (dτ - (p.metricGamma χ / p.metricP p.rh χ) * dχ)
    let dr := -(p.rh / χ ^ 2) * dχ
    schwLineElemTR p.redshift (p.rh / χ) dt dr + (p.rh / χ) ^ 2 * dOmega2 =
      (p.rh / χ) ^ 2 * (-p.metricP p.rh χ * dτ ^ 2 +
        2 * p.metricGamma χ * dτ * dχ + p.metricW p.rh χ * dχ ^ 2 + dOmega2) := by
  have hpb := schwLineElemTR_pullback_hyperboloidal p p.rh_pos hχ dτ dχ
  dsimp only at hpb ⊢; rw [hpb, show p.rh * p.rh / χ ^ 2 = (p.rh / χ) ^ 2 by ring]; ring

/-- Counterexample demonstrating that Eq. (156)'s conformal factor `Ξ = χ / λ` differs from
`r_h / χ` even when `λ = r_h = 1`. -/
theorem conformalRescaling_naive_xi_false :
    let p := sdsSample; let lam : ℝ := 1; let χ : ℝ := 1 / 2
    (χ / lam) ^ 2 * (p.rh / lam) ^ 2 ≠ (p.rh / χ) ^ 2 := by
  simp only [sdsSample_rh]; norm_num

/-! ## 3. Spherical Harmonics Laplacian and Klein-Gordon Separation (Sec. 2.3) -/

/-- Round-sphere Laplacian `Δ_{S^2} Y(θ, φ)` in colatitude `θ ∈ (0, π)` and azimuth `φ`. -/
def sphereLaplacian (Y : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  ((Real.sin θ)⁻¹ : ℂ) * deriv (fun t ↦ (Real.sin t : ℂ) * deriv (fun s ↦ Y s φ) t) θ +
    ((Real.sin θ ^ 2)⁻¹ : ℂ) * deriv (fun s ↦ deriv (fun u ↦ Y θ u) s) φ

theorem sphereLaplacian_def :
    sphereLaplacian = fun Y θ φ ↦
      ((Real.sin θ)⁻¹ : ℂ) * deriv (fun t ↦ (Real.sin t : ℂ) * deriv (fun s ↦ Y s φ) t) θ +
        ((Real.sin θ ^ 2)⁻¹ : ℂ) * deriv (fun s ↦ deriv (fun u ↦ Y θ u) s) φ := by rfl

@[simp] theorem sphereLaplacian_apply (Y : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    sphereLaplacian Y θ φ =
      ((Real.sin θ)⁻¹ : ℂ) * deriv (fun t ↦ (Real.sin t : ℂ) * deriv (fun s ↦ Y s φ) t) θ +
        ((Real.sin θ ^ 2)⁻¹ : ℂ) * deriv (fun s ↦ deriv (fun u ↦ Y θ u) s) φ := by rfl

private def legendrePolar (ℓ k : ℕ) (t : ℝ) : ℝ :=
  Real.sin t ^ k * ((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).eval (Real.cos t)

private lemma hasDerivAt_legendre_cos (ℓ k : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ ((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).eval (Real.cos s))
      (((Polynomial.derivative^[k + 1]) (Polynomial.legendre ℓ)).eval (Real.cos t) *
        (-Real.sin t)) t := by
  have hp := ((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).hasDerivAt (Real.cos t)
  rw [← Function.iterate_succ_apply' Polynomial.derivative k] at hp
  exact hp.comp t (Real.hasDerivAt_cos t)

private lemma hasDerivAt_sin_pow (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin s ^ k) ((k : ℝ) * Real.sin t ^ (k - 1) * Real.cos t) t := by
  simpa only [Function.comp_def] using
    (hasDerivAt_pow k (Real.sin t)).comp t (Real.hasDerivAt_sin t)

private lemma hasDerivAt_legendrePolar (ℓ k : ℕ) (t : ℝ) :
    HasDerivAt (legendrePolar ℓ k)
      ((k : ℝ) * Real.sin t ^ (k - 1) * Real.cos t *
          ((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).eval (Real.cos t) -
        Real.sin t ^ (k + 1) *
          ((Polynomial.derivative^[k + 1]) (Polynomial.legendre ℓ)).eval (Real.cos t)) t := by
  refine ((hasDerivAt_sin_pow k t).fun_mul (hasDerivAt_legendre_cos ℓ k t)).congr_deriv ?_
  rw [pow_succ' (Real.sin t) k]; ring

private lemma hasDerivAt_sin_mul_deriv_legendrePolar (ℓ k : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin s * deriv (legendrePolar ℓ k) s)
      ((k : ℝ) ^ 2 * Real.sin t ^ (k - 1) * Real.cos t ^ 2 *
          ((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).eval (Real.cos t) -
        (k : ℝ) * Real.sin t ^ (k + 1) *
          ((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).eval (Real.cos t) -
        2 * ((k : ℝ) + 1) * Real.sin t ^ (k + 1) * Real.cos t *
          ((Polynomial.derivative^[k + 1]) (Polynomial.legendre ℓ)).eval (Real.cos t) +
        Real.sin t ^ (k + 3) *
          ((Polynomial.derivative^[k + 2]) (Polynomial.legendre ℓ)).eval (Real.cos t)) t := by
  have hfun : (fun s ↦ Real.sin s * deriv (legendrePolar ℓ k) s) =
      fun s ↦ (k : ℝ) * Real.sin s ^ k * Real.cos s *
          ((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).eval (Real.cos s) -
        Real.sin s ^ (k + 2) *
          ((Polynomial.derivative^[k + 1]) (Polynomial.legendre ℓ)).eval (Real.cos s) := by
    ext s; rw [(hasDerivAt_legendrePolar ℓ k s).deriv]
    cases k with
    | zero => simp [pow_succ']; ring
    | succ j =>
      rw [Nat.succ_sub_one, pow_succ' (Real.sin s) j, pow_succ' (Real.sin s) (j + 1)]; ring
  rw [hfun]
  have d1 : HasDerivAt (fun s ↦ (k : ℝ) * Real.sin s ^ k)
      ((k : ℝ) * ((k : ℝ) * Real.sin t ^ (k - 1) * Real.cos t)) t :=
    (hasDerivAt_sin_pow k t).const_mul (k : ℝ)
  have d2 : HasDerivAt (fun s ↦ Real.sin s ^ (k + 2))
      (((k + 2 : ℕ) : ℝ) * Real.sin t ^ (k + 1) * Real.cos t) t := by
    simpa using hasDerivAt_sin_pow (k + 2) t
  refine ((d1.fun_mul (Real.hasDerivAt_cos t)).fun_mul
    (hasDerivAt_legendre_cos ℓ k t) |>.fun_sub
      (d2.fun_mul (hasDerivAt_legendre_cos ℓ (k + 1) t))).congr_deriv ?_
  have h1 : Real.sin t ^ k * Real.sin t = Real.sin t ^ (k + 1) := pow_succ _ k
  have h2 : Real.sin t ^ (k + 2) * Real.sin t = Real.sin t ^ (k + 3) := pow_succ _ (k + 2)
  push_cast
  linear_combination
    -(k : ℝ) * ((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).eval (Real.cos t) * h1 +
      ((Polynomial.derivative^[k + 2]) (Polynomial.legendre ℓ)).eval (Real.cos t) * h2

private lemma polar_legendre_eigen (ℓ k : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    (Real.sin θ)⁻¹ * deriv (fun s ↦ Real.sin s * deriv (legendrePolar ℓ k) s) θ -
        (k : ℝ) ^ 2 * (Real.sin θ ^ 2)⁻¹ * legendrePolar ℓ k θ =
      -((ℓ * (ℓ + 1) : ℕ) : ℝ) * legendrePolar ℓ k θ := by
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ).ne'
  have hsq : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hcos_sq : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
  have hode := Polynomial.iterate_derivative_legendre_eval_ode ℓ k (Real.cos θ)
  rw [hsq] at hode
  rw [(hasDerivAt_sin_mul_deriv_legendrePolar ℓ k θ).deriv, legendrePolar]
  cases k with
  | zero =>
    simp only [Nat.cast_zero, zero_pow two_ne_zero, zero_mul, pow_zero, one_mul, sub_zero,
      add_zero, zero_add] at hode ⊢
    field_simp [hsin_ne]; push_cast; linear_combination Real.sin θ * hode
  | succ j =>
    have hp2 : Real.sin θ ^ (j + 1 + 1) = Real.sin θ ^ j * Real.sin θ ^ 2 := by ring
    have hp4 : Real.sin θ ^ (j + 1 + 3) = Real.sin θ ^ j * Real.sin θ ^ 4 := by ring
    have hp1 : Real.sin θ ^ (j + 1) = Real.sin θ ^ j * Real.sin θ := pow_succ _ j
    rw [Nat.succ_sub_one, hcos_sq, hp2, hp4, hp1]
    field_simp [hsin_ne]; push_cast at hode ⊢; linear_combination Real.sin θ ^ 2 * hode

/-- Eigenvalue equation `Δ_{S^2} Y_ℓ^m = -ℓ(ℓ + 1) Y_ℓ^m` on `(0, π) × ℝ`. -/
theorem sphericalHarmonic_laplacian_eq (ℓ : ℕ) (m : ℤ) (_hm : |m| ≤ (ℓ : ℤ))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    sphereLaplacian (fun t u ↦ SphericalHarmonic.sphericalHarmonic ℓ m u t) θ φ =
      -((ℓ * (ℓ + 1) : ℕ) : ℂ) * SphericalHarmonic.sphericalHarmonic ℓ m φ θ := by
  let k := m.natAbs
  let c : ℂ := ((SphericalHarmonic.normFactor ℓ m *
      (if 0 ≤ m then (-1 : ℝ) ^ k else ((ℓ - k).factorial : ℝ) / ((ℓ + k).factorial : ℝ)) :
        ℝ) : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))
  have hsh_eq : ∀ t ∈ Set.Ioo 0 π,
      SphericalHarmonic.sphericalHarmonic ℓ m φ t = c * ((legendrePolar ℓ k t : ℝ) : ℂ) := by
    intro t ht
    rw [SphericalHarmonic.sphericalHarmonic_def,
      Real.assocLegendre_cos ℓ m (Set.Ioo_subset_Icc_self ht), legendrePolar]
    simp only [k, c, Complex.ofReal_mul]; ring
  have hderiv_eq : ∀ t ∈ Set.Ioo 0 π,
      deriv (fun s ↦ SphericalHarmonic.sphericalHarmonic ℓ m φ s) t =
        c * ((deriv (legendrePolar ℓ k) t : ℝ) : ℂ) := by
    intro t ht
    have hev : (fun s ↦ SphericalHarmonic.sphericalHarmonic ℓ m φ s) =ᶠ[𝓝 t]
        fun s ↦ c * ((legendrePolar ℓ k s : ℝ) : ℂ) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact hsh_eq s hs
    rw [hev.deriv_eq]
    rw [((hasDerivAt_legendrePolar ℓ k t).ofReal_comp.const_mul c).deriv,
      (hasDerivAt_legendrePolar ℓ k t).deriv]
  have hd2_eq : deriv (fun t ↦ (Real.sin t : ℂ) *
        deriv (fun s ↦ SphericalHarmonic.sphericalHarmonic ℓ m φ s) t) θ =
      c * ((deriv (fun t ↦ Real.sin t * deriv (legendrePolar ℓ k) t) θ : ℝ) : ℂ) := by
    have hev2 : (fun t ↦ (Real.sin t : ℂ) *
          deriv (fun s ↦ SphericalHarmonic.sphericalHarmonic ℓ m φ s) t) =ᶠ[𝓝 θ]
        fun t ↦ c * ((Real.sin t * deriv (legendrePolar ℓ k) t : ℝ) : ℂ) := by
      filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
      rw [hderiv_eq t ht]; simp only [Complex.ofReal_mul]; ring
    rw [hev2.deriv_eq]
    rw [((hasDerivAt_sin_mul_deriv_legendrePolar ℓ k θ).ofReal_comp.const_mul c).deriv,
      (hasDerivAt_sin_mul_deriv_legendrePolar ℓ k θ).deriv]
  have hazim : deriv (fun s ↦ deriv (fun u ↦ SphericalHarmonic.sphericalHarmonic ℓ m u θ) s) φ =
      -((m.natAbs : ℂ) ^ 2) * SphericalHarmonic.sphericalHarmonic ℓ m φ θ := by
    have hfun : (fun s ↦ deriv (fun u ↦ SphericalHarmonic.sphericalHarmonic ℓ m u θ) s) =
        fun s ↦ Complex.I * (m : ℂ) * SphericalHarmonic.sphericalHarmonic ℓ m s θ := by
      ext s; exact SphericalHarmonic.deriv_sphericalHarmonic_theta ℓ m s θ
    rw [hfun, ((SphericalHarmonic.hasDerivAt_sphericalHarmonic_theta ℓ m φ θ).const_mul _).deriv]
    have hm2 : (m : ℂ) ^ 2 = (m.natAbs : ℂ) ^ 2 := by
      rw [← Int.cast_pow, ← Int.natAbs_sq m, Int.cast_pow, Int.cast_natCast]
    linear_combination Complex.I_sq * (m : ℂ) ^ 2 * SphericalHarmonic.sphericalHarmonic ℓ m φ θ +
      (-hm2) * SphericalHarmonic.sphericalHarmonic ℓ m φ θ
  have heig := congr_arg Complex.ofReal (polar_legendre_eigen ℓ k hθ)
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_natCast] at heig
  rw [sphereLaplacian_apply, hd2_eq, hazim, hsh_eq θ hθ]
  linear_combination c * heig

/-! ### Klein-Gordon Separation and Scalar Potential -/

/-- Static spherically symmetric wave operator
`□ Ψ = (r^2 sin θ)^{-1} ∂_μ (r^2 sin θ g^{μν} ∂_ν Ψ)`. -/
def kleinGordonStaticSpher (f : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ → ℝ → ℂ) (t r θ φ : ℝ) : ℂ :=
  ((r ^ 2 * Real.sin θ : ℝ) : ℂ)⁻¹ *
    (deriv (fun s ↦ -(((r ^ 2 * Real.sin θ / f r : ℝ) : ℂ) *
        deriv (fun s' ↦ Ψ s' r θ φ) s)) t +
      deriv (fun x ↦ ((x ^ 2 * Real.sin θ * f x : ℝ) : ℂ) *
        deriv (fun x' ↦ Ψ t x' θ φ) x) r +
      deriv (fun a ↦ (Real.sin a : ℂ) * deriv (fun a' ↦ Ψ t r a' φ) a) θ +
      deriv (fun b ↦ ((Real.sin θ)⁻¹ : ℂ) * deriv (fun b' ↦ Ψ t r θ b') b) φ)

theorem kleinGordonStaticSpher_def :
    kleinGordonStaticSpher = fun f Ψ t r θ φ ↦
      ((r ^ 2 * Real.sin θ : ℝ) : ℂ)⁻¹ *
        (deriv (fun s ↦ -(((r ^ 2 * Real.sin θ / f r : ℝ) : ℂ) *
            deriv (fun s' ↦ Ψ s' r θ φ) s)) t +
          deriv (fun x ↦ ((x ^ 2 * Real.sin θ * f x : ℝ) : ℂ) *
            deriv (fun x' ↦ Ψ t x' θ φ) x) r +
          deriv (fun a ↦ (Real.sin a : ℂ) * deriv (fun a' ↦ Ψ t r a' φ) a) θ +
          deriv (fun b ↦ ((Real.sin θ)⁻¹ : ℂ) * deriv (fun b' ↦ Ψ t r θ b') b) φ) := by rfl

@[simp] theorem kleinGordonStaticSpher_apply (f : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ → ℝ → ℂ)
    (t r θ φ : ℝ) :
    kleinGordonStaticSpher f Ψ t r θ φ =
      ((r ^ 2 * Real.sin θ : ℝ) : ℂ)⁻¹ *
        (deriv (fun s ↦ -(((r ^ 2 * Real.sin θ / f r : ℝ) : ℂ) *
            deriv (fun s' ↦ Ψ s' r θ φ) s)) t +
          deriv (fun x ↦ ((x ^ 2 * Real.sin θ * f x : ℝ) : ℂ) *
            deriv (fun x' ↦ Ψ t x' θ φ) x) r +
          deriv (fun a ↦ (Real.sin a : ℂ) * deriv (fun a' ↦ Ψ t r a' φ) a) θ +
          deriv (fun b ↦ ((Real.sin θ)⁻¹ : ℂ) * deriv (fun b' ↦ Ψ t r θ b') b) φ) := by rfl

/-- Effective scalar perturbation potential `V(r) = f(r) (ℓ(ℓ + 1) / r^2 + f'(r) / r)`. -/
def scalarPotential (f f' : ℝ → ℝ) (ℓ : ℕ) (r : ℝ) : ℝ :=
  f r * ((ℓ * (ℓ + 1) : ℝ) / r ^ 2 + f' r / r)

theorem scalarPotential_def (f f' : ℝ → ℝ) (ℓ : ℕ) :
    scalarPotential f f' ℓ = fun r ↦ f r * ((ℓ * (ℓ + 1) : ℝ) / r ^ 2 + f' r / r) := by rfl

@[simp] theorem scalarPotential_apply (f f' : ℝ → ℝ) (ℓ : ℕ) (r : ℝ) :
    scalarPotential f f' ℓ r = f r * ((ℓ * (ℓ + 1) : ℝ) / r ^ 2 + f' r / r) := by rfl

/-- Separation of variables for the scalar Klein-Gordon equation on a static spherically
symmetric metric. -/
theorem kleinGordon_separation {f f' : ℝ → ℝ} {ψ : ℝ → ℝ → ℂ} {Y : ℝ → ℝ → ℂ}
    {ℓ : ℕ} {t r θ φ : ℝ} (hr : r ≠ 0) (hfr : f r ≠ 0) (hsin : Real.sin θ ≠ 0)
    (hf : HasDerivAt f (f' r) r) (hψr : ContDiffAt ℝ 2 (fun x ↦ ψ t x) r)
    (hLap : sphereLaplacian Y θ φ = -((ℓ * (ℓ + 1) : ℕ) : ℂ) * Y θ φ) :
    kleinGordonStaticSpher f (fun s x a b ↦ (ψ s x / (x : ℂ)) * Y a b) t r θ φ =
      ((r : ℂ) * (f r : ℂ))⁻¹ *
        (-deriv (fun s ↦ deriv (fun s' ↦ ψ s' r) s) t +
          (f r : ℂ) * deriv (fun x ↦ (f x : ℂ) * deriv (fun x' ↦ ψ t x') x) r -
          (scalarPotential f f' ℓ r : ℂ) * ψ t r) * Y θ φ := by
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hfr_c : (f r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfr
  have hsin_c : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have ht_term :
      deriv (fun s ↦ -(((r ^ 2 * Real.sin θ / f r : ℝ) : ℂ) *
          deriv (fun s' ↦ (ψ s' r / (r : ℂ)) * Y θ φ) s)) t =
        -(((r ^ 2 * Real.sin θ / f r : ℝ) : ℂ) * (Y θ φ / (r : ℂ))) *
          deriv (fun s ↦ deriv (fun s' ↦ ψ s' r) s) t := by
    have h1 (s : ℝ) : deriv (fun s' ↦ (ψ s' r / (r : ℂ)) * Y θ φ) s =
        (Y θ φ / (r : ℂ)) * deriv (fun s' ↦ ψ s' r) s := by
      rw [show (fun s' ↦ (ψ s' r / (r : ℂ)) * Y θ φ) = fun s' ↦ (Y θ φ / (r : ℂ)) * ψ s' r by
        ext s'; ring, deriv_const_mul_field]
    simp_rw [h1]
    rw [show (fun s ↦ -(((r ^ 2 * Real.sin θ / f r : ℝ) : ℂ) *
          ((Y θ φ / (r : ℂ)) * deriv (fun s' ↦ ψ s' r) s))) =
        fun s ↦ (-(((r ^ 2 * Real.sin θ / f r : ℝ) : ℂ) * (Y θ φ / (r : ℂ)))) *
          deriv (fun s' ↦ ψ s' r) s by ext s; ring, deriv_const_mul_field]
  have hθ_term :
      deriv (fun a ↦ (Real.sin a : ℂ) * deriv (fun a' ↦ (ψ t r / (r : ℂ)) * Y a' φ) a) θ =
        (ψ t r / (r : ℂ)) * deriv (fun a ↦ (Real.sin a : ℂ) * deriv (fun a' ↦ Y a' φ) a) θ := by
    rw [show (fun a ↦ (Real.sin a : ℂ) * deriv (fun a' ↦ (ψ t r / (r : ℂ)) * Y a' φ) a) =
        fun a ↦ (ψ t r / (r : ℂ)) * ((Real.sin a : ℂ) * deriv (fun a' ↦ Y a' φ) a) by
      ext a; rw [deriv_const_mul_field]; ring, deriv_const_mul_field]
  have hφ_term :
      deriv (fun b ↦ ((Real.sin θ)⁻¹ : ℂ) * deriv (fun b' ↦ (ψ t r / (r : ℂ)) * Y θ b') b) φ =
        (ψ t r / (r : ℂ)) *
          (((Real.sin θ)⁻¹ : ℂ) * deriv (fun b ↦ deriv (fun b' ↦ Y θ b') b) φ) := by
    rw [show (fun b ↦ ((Real.sin θ)⁻¹ : ℂ) * deriv (fun b' ↦ (ψ t r / (r : ℂ)) * Y θ b') b) =
        fun b ↦ (ψ t r / (r : ℂ)) * (((Real.sin θ)⁻¹ : ℂ) * deriv (fun b' ↦ Y θ b') b) by
      ext b; rw [deriv_const_mul_field]; ring, deriv_const_mul_field, deriv_const_mul_field]
  let dψ := fun x ↦ deriv (fun x' ↦ ψ t x') x
  have hr_eq : (fun x ↦ ((x ^ 2 * Real.sin θ * f x : ℝ) : ℂ) *
        deriv (fun x' ↦ (ψ t x' / (x' : ℂ)) * Y θ φ) x) =ᶠ[𝓝 r]
      fun x ↦ (Real.sin θ : ℂ) * Y θ φ * ((f x : ℂ) * ((x : ℂ) * dψ x - ψ t x)) := by
    filter_upwards [eventually_ne_nhds hr, hψr.eventually_differentiableAt one_le_two] with
        x hx0 hdx
    have h1 : deriv (fun x' ↦ (ψ t x' / (x' : ℂ)) * Y θ φ) x =
        Y θ φ * deriv (fun x' ↦ ψ t x' / (x' : ℂ)) x := by
      rw [show (fun x' ↦ (ψ t x' / (x' : ℂ)) * Y θ φ) = fun x' ↦ Y θ φ * (ψ t x' / (x' : ℂ)) by
        ext x'; ring, deriv_const_mul_field]
    have hdiv : HasDerivAt (fun x' ↦ ψ t x' / (x' : ℂ))
        ((dψ x * (x : ℂ) - ψ t x * 1) / (x : ℂ) ^ 2) x :=
      hdx.hasDerivAt.fun_div Complex.ofRealCLM.hasDerivAt (Complex.ofReal_ne_zero.mpr hx0)
    rw [h1, hdiv.deriv]; simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    field_simp [Complex.ofReal_ne_zero.mpr hx0]
  have hf_c : HasDerivAt (fun x ↦ (f x : ℂ)) (f' r : ℂ) r := hf.ofReal_comp
  have hdψ_r : HasDerivAt dψ (deriv dψ r) r := hψr.differentiableAt_deriv_two.hasDerivAt
  have hprod_in : HasDerivAt (fun x ↦ (f x : ℂ) * ((x : ℂ) * dψ x - ψ t x))
      ((f' r : ℂ) * ((r : ℂ) * dψ r - ψ t r) +
        (f r : ℂ) * ((1 * dψ r + (r : ℂ) * deriv dψ r) - dψ r)) r :=
    hf_c.fun_mul (((Complex.ofRealCLM.hasDerivAt).fun_mul hdψ_r).fun_sub
      (hψr.differentiableAt (by norm_num)).hasDerivAt)
  have hr_term : deriv (fun x ↦ ((x ^ 2 * Real.sin θ * f x : ℝ) : ℂ) *
        deriv (fun x' ↦ (ψ t x' / (x' : ℂ)) * Y θ φ) x) r =
      (Real.sin θ : ℂ) * Y θ φ *
        ((r : ℂ) * deriv (fun x ↦ (f x : ℂ) * dψ x) r - (f' r : ℂ) * ψ t r) := by
    rw [hr_eq.deriv_eq, (hprod_in.const_mul ((Real.sin θ : ℂ) * Y θ φ)).deriv,
      (hf_c.fun_mul hdψ_r).deriv]; ring
  have hLap_mul : deriv (fun a ↦ (Real.sin a : ℂ) * deriv (fun a' ↦ Y a' φ) a) θ +
      ((Real.sin θ)⁻¹ : ℂ) * deriv (fun b ↦ deriv (fun b' ↦ Y θ b') b) φ =
      (Real.sin θ : ℂ) * (-((ℓ * (ℓ + 1) : ℕ) : ℂ) * Y θ φ) := by
    calc deriv (fun a ↦ (Real.sin a : ℂ) * deriv (fun a' ↦ Y a' φ) a) θ +
          ((Real.sin θ)⁻¹ : ℂ) * deriv (fun b ↦ deriv (fun b' ↦ Y θ b') b) φ
        = (Real.sin θ : ℂ) * sphereLaplacian Y θ φ := by
          rw [sphereLaplacian_apply]; field_simp [hsin_c]
      _ = _ := by rw [hLap]
  rw [kleinGordonStaticSpher_apply, ht_term, hr_term, hθ_term, hφ_term,
    add_assoc _ ((ψ t r / (r : ℂ)) * _), ← mul_add, hLap_mul, scalarPotential_apply]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add,
    Complex.ofReal_natCast]
  field_simp [hr_c, hfr_c, hsin_c]; dsimp only [dψ]; push_cast; ring

/-- Instantiation of Klein-Gordon separation on `SphericalHarmonic.sphericalHarmonic ℓ m`. -/
theorem kleinGordon_separation_sphericalHarmonic {f f' : ℝ → ℝ} {ψ : ℝ → ℝ → ℂ}
    {ℓ : ℕ} {m : ℤ} (hm : |m| ≤ (ℓ : ℤ)) {t r θ φ : ℝ}
    (hr : r ≠ 0) (hfr : f r ≠ 0) (hθ : θ ∈ Set.Ioo 0 π)
    (hf : HasDerivAt f (f' r) r) (hψr : ContDiffAt ℝ 2 (fun x ↦ ψ t x) r) :
    kleinGordonStaticSpher f
        (fun s x a b ↦ (ψ s x / (x : ℂ)) * SphericalHarmonic.sphericalHarmonic ℓ m b a) t r θ φ =
      ((r : ℂ) * (f r : ℂ))⁻¹ *
        (-deriv (fun s ↦ deriv (fun s' ↦ ψ s' r) s) t +
          (f r : ℂ) * deriv (fun x ↦ (f x : ℂ) * deriv (fun x' ↦ ψ t x') x) r -
          (scalarPotential f f' ℓ r : ℂ) * ψ t r) *
        SphericalHarmonic.sphericalHarmonic ℓ m φ θ :=
  kleinGordon_separation hr hfr (Real.sin_pos_of_mem_Ioo hθ).ne' hf hψr
    (sphericalHarmonic_laplacian_eq ℓ m hm hθ φ)

/-- The scalar effective potential vanishes at all positive horizons `r_h`, `r_Λ`, and `r_c` (for
`r_c ≠ 0`). -/
theorem scalarPotential_vanishes_at_horizons (p : SubextremalRNdS) (ℓ : ℕ) :
    scalarPotential p.redshift p.redshiftDeriv ℓ p.rh = 0 ∧
      scalarPotential p.redshift p.redshiftDeriv ℓ p.rL = 0 ∧
      (p.rc ≠ 0 → scalarPotential p.redshift p.redshiftDeriv ℓ p.rc = 0) :=
  ⟨by simp, by simp, fun hrc ↦ by simp [p.redshift_rc hrc]⟩

/-! ## 4. Hyperboloidal Wave Transformation and Geometric Horizon BCs (Sec. 2.2–2.4) -/

/-- Pullback `ψ(t, r) = u(t / λ + H(r_h / r), r_h / r)` of a hyperboloidal profile `u(τ, χ)`. -/
def hyperboloidalPullback (p : SubextremalRNdS) (lam : ℝ) (u : ℝ → ℝ → ℂ) (t r : ℝ) : ℂ :=
  u (t / lam + p.heightH lam (p.rh / r)) (p.rh / r)

theorem hyperboloidalPullback_def (p : SubextremalRNdS) (lam : ℝ) (u : ℝ → ℝ → ℂ) :
    hyperboloidalPullback p lam u =
      fun t r ↦ u (t / lam + p.heightH lam (p.rh / r)) (p.rh / r) := by rfl

@[simp] theorem hyperboloidalPullback_apply (p : SubextremalRNdS) (lam : ℝ) (u : ℝ → ℝ → ℂ)
    (t r : ℝ) :
    hyperboloidalPullback p lam u t r = u (t / lam + p.heightH lam (p.rh / r)) (p.rh / r) := by rfl

private lemma chi_mem_Ioo_of_r_mem_Ioo (p : SubextremalRNdS) {r : ℝ}
    (hr : r ∈ Set.Ioo p.rh p.rL) : p.rh / r ∈ Set.Ioo p.chiL 1 := by
  have hr_pos : 0 < r := lt_trans p.rh_pos hr.1
  refine ⟨?_, (div_lt_one hr_pos).mpr hr.1⟩
  rw [p.chiL_def]
  exact div_lt_div_of_pos_left p.rh_pos hr_pos hr.2

private lemma redshift_mul_neg_rh_div_sq (p : SubextremalRNdS) {lam r : ℝ}
    (hlam : lam ≠ 0) (hr : r ≠ 0) :
    p.redshift r * (-(p.rh / r ^ 2)) = -(p.metricP lam (p.rh / r) / lam) := by
  rw [p.metricP_eq_redshift lam (div_ne_zero p.rh_ne_zero hr),
    div_div_eq_mul_div, mul_div_cancel_left₀ _ p.rh_ne_zero]
  field_simp [hlam, p.rh_ne_zero, hr]

private lemma hasDerivAt_pullback_t {v : ℝ × ℝ → ℂ} {lam t t₀ c τ : ℝ}
    (hτ : τ = t / lam + t₀) (hv : DifferentiableAt ℝ v (τ, c)) :
    HasDerivAt (fun s ↦ v (s / lam + t₀, c))
      ((1 / (lam : ℂ)) * deriv (fun s ↦ v (s, c)) τ) t := by
  subst hτ
  have hline : HasDerivAt (fun s : ℝ ↦ (s / lam + t₀, c)) (1 / lam, 0) t :=
    HasDerivAt.prodMk (((hasDerivAt_id t).div_const lam).add_const t₀) (hasDerivAt_const t c)
  have hpt : ((1 / lam : ℝ), (0 : ℝ)) = (1 / lam) • ((1 : ℝ), (0 : ℝ)) := by simp
  have hd1 : fderiv ℝ v (t / lam + t₀, c) (1, 0) = deriv (fun s ↦ v (s, c)) (t / lam + t₀) :=
    (TauCeti.hasDerivAt_parameterCurve_uncurry (u := Function.curry v)
      (by simpa using hv)).deriv.symm
  refine (hv.hasFDerivAt.comp_hasDerivAt t hline).congr_deriv ?_
  rw [hpt, map_smul, Complex.real_smul, hd1]; push_cast; ring

private lemma hasDerivAt_pullback_r (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam)
    (t : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo p.rh p.rL) {v : ℝ × ℝ → ℂ}
    (hv : DifferentiableAt ℝ v (t / lam + p.heightH lam (p.rh / r), p.rh / r)) :
    HasDerivAt (fun x ↦ v (t / lam + p.heightH lam (p.rh / x), p.rh / x))
      (((-(p.rh / r ^ 2) * (p.metricGamma (p.rh / r) / p.metricP lam (p.rh / r)) : ℝ) : ℂ) *
          deriv (fun s ↦ v (s, p.rh / r)) (t / lam + p.heightH lam (p.rh / r)) +
        ((-(p.rh / r ^ 2) : ℝ) : ℂ) *
          deriv (fun c ↦ v (t / lam + p.heightH lam (p.rh / r), c)) (p.rh / r)) r := by
  have hr_pos : 0 < r := lt_trans p.rh_pos hr.1
  have hchi_d : HasDerivAt (fun x ↦ p.rh / x) (-(p.rh / r ^ 2)) r := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hr_pos.ne').const_mul p.rh
  have hH_d := ((p.hasDerivAt_heightH hlam (chi_mem_Ioo_of_r_mem_Ioo p hr)).comp r
    hchi_d).const_add (t / lam)
  have hvec : ((p.metricGamma (p.rh / r) / p.metricP lam (p.rh / r) * -(p.rh / r ^ 2),
      -(p.rh / r ^ 2)) : ℝ × ℝ) =
      (-(p.rh / r ^ 2) * (p.metricGamma (p.rh / r) / p.metricP lam (p.rh / r))) • (1, 0) +
        (-(p.rh / r ^ 2)) • (0, 1) := by ext <;> simp; ring
  have hd_t : fderiv ℝ v (t / lam + p.heightH lam (p.rh / r), p.rh / r) (1, 0) =
      deriv (fun s ↦ v (s, p.rh / r)) (t / lam + p.heightH lam (p.rh / r)) :=
    (TauCeti.hasDerivAt_parameterCurve_uncurry (u := Function.curry v)
      (by simpa using hv)).deriv.symm
  have hd_c : fderiv ℝ v (t / lam + p.heightH lam (p.rh / r), p.rh / r) (0, 1) =
      deriv (fun c ↦ v (t / lam + p.heightH lam (p.rh / r), c)) (p.rh / r) :=
    (TauCeti.hasDerivAt_timeSlice_uncurry (u := Function.curry v)
      (by simpa using hv)).deriv.symm
  refine (hv.hasFDerivAt.comp_hasDerivAt r (HasDerivAt.prodMk hH_d hchi_d)).congr_deriv ?_
  rw [hvec, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, hd_t, hd_c]

private lemma redshift_mul_deriv_pullback_r (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam)
    (t : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo p.rh p.rL) {v : ℝ × ℝ → ℂ}
    (hv : DifferentiableAt ℝ v (t / lam + p.heightH lam (p.rh / r), p.rh / r)) :
    (p.redshift r : ℂ) * deriv (fun x ↦ v (t / lam + p.heightH lam (p.rh / x), p.rh / x)) r =
      -(1 / (lam : ℂ)) * ((p.metricGamma (p.rh / r) : ℂ) *
          deriv (fun s ↦ v (s, p.rh / r)) (t / lam + p.heightH lam (p.rh / r)) +
        (p.metricP lam (p.rh / r) : ℂ) *
          deriv (fun c ↦ v (t / lam + p.heightH lam (p.rh / r), c)) (p.rh / r)) := by
  have hr_pos : 0 < r := lt_trans p.rh_pos hr.1
  have hp_ne : p.metricP lam (p.rh / r) ≠ 0 :=
    (p.metricP_pos_on_Ioo hlam (chi_mem_Ioo_of_r_mem_Ioo p hr)).ne'
  rw [(hasDerivAt_pullback_r p hlam t hr hv).deriv]
  have hfac := congr_arg Complex.ofReal (redshift_mul_neg_rh_div_sq p hlam.ne' hr_pos.ne')
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div] at hfac ⊢
  have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hp_c : (p.metricP lam (p.rh / r) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_ne
  let u1 := deriv (fun s ↦ v (s, p.rh / r)) (t / lam + p.heightH lam (p.rh / r))
  let u2 := deriv (fun c ↦ v (t / lam + p.heightH lam (p.rh / r), c)) (p.rh / r)
  let g : ℂ := p.metricGamma (p.rh / r); let pc : ℂ := p.metricP lam (p.rh / r)
  have halg : (g / pc * u1 + u2) * (-(pc / (lam : ℂ))) =
      -(1 / (lam : ℂ)) * (g * u1 + pc * u2) := by
    dsimp only [pc]; field_simp [hlam_c, hp_c]
  linear_combination (g / pc * u1 + u2) * hfac + halg

private lemma diffAt_partial_dir {u : ℝ × ℝ → ℂ} {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hu : ContDiffOn ℝ 2 u S) {z : ℝ × ℝ} (hz : z ∈ S) (v : ℝ × ℝ)
    (g : ℝ × ℝ → ℂ) (hg : ∀ w ∈ S, g w = fderiv ℝ u w v) : DifferentiableAt ℝ g z := by
  have hfd : ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ u w v) z :=
    ((hu.contDiffAt (hS.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const
  exact (hfd.differentiableAt one_ne_zero).congr_of_eventuallyEq
    (by filter_upwards [hS.mem_nhds hz] with w hw; exact hg w hw)

private lemma wave_transform_alg {fr k pp gp g' p' L vv u0 u1 u2 u11 u22 u12 : ℂ}
    (hp : pp ≠ 0) (hL : L ≠ 0) (hfk : fr * k = -(pp / L)) :
    -(1 / L ^ 2 * u11) +
        fr * (-(1 / L) * (g' * k * u1 + gp * (k * (gp / pp) * u11 + k * u12) +
          (p' * k * u2 + pp * (k * (gp / pp) * u12 + k * u22)))) - vv * u0 =
      -(pp / L ^ 2) * (((1 - gp ^ 2) / pp) * u11 - (p' * u2 + pp * u22) +
        (L ^ 2 * vv / pp) * u0 - (2 * gp * u12 + g' * u1)) := by
  calc -(1 / L ^ 2 * u11) +
        fr * (-(1 / L) * (g' * k * u1 + gp * (k * (gp / pp) * u11 + k * u12) +
          (p' * k * u2 + pp * (k * (gp / pp) * u12 + k * u22)))) - vv * u0
      = -(1 / L ^ 2 * u11) + (fr * k) * (-(1 / L) * (g' * u1 + gp * ((gp / pp) * u11 + u12) +
          (p' * u2 + pp * ((gp / pp) * u12 + u22)))) - vv * u0 := by ring
    _ = _ := by rw [hfk]; field_simp [hp, hL]; ring

/-- Exact transformation of the radial wave operator into the hyperboloidal minimal-gauge PDE on
`r ∈ (r_h, r_Λ)`. -/
theorem wave_eq_hyperboloidal_transform (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam)
    (V : ℝ → ℝ) {u : ℝ → ℝ → ℂ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ Set.Ioo p.chiL 1))
    (t : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo p.rh p.rL) :
    let ψ := hyperboloidalPullback p lam u
    let χ := p.rh / r
    let τ := t / lam + p.heightH lam χ
    let q : ℝ → ℝ := fun c ↦ lam ^ 2 * V (p.rh / c) / p.metricP lam c;
    -deriv (fun s ↦ deriv (fun s' ↦ ψ s' r) s) t +
        (p.redshift r : ℂ) * deriv (fun x ↦ (p.redshift x : ℂ) * deriv (fun x' ↦ ψ t x') x) r -
        (V r : ℂ) * ψ t r =
      -((p.metricP lam χ / lam ^ 2 : ℝ) : ℂ) *
        ((p.metricW lam χ : ℂ) * deriv (fun s ↦ deriv (fun s' ↦ u s' χ) s) τ -
          deriv (fun c ↦ (p.metricP lam c : ℂ) * deriv (fun c' ↦ u τ c') c) χ +
          (q χ : ℂ) * u τ χ -
          (2 * (p.metricGamma χ : ℂ) * deriv (fun c ↦ deriv (fun s ↦ u s c) τ) χ +
            ((deriv p.metricGamma χ : ℝ) : ℂ) * deriv (fun s ↦ u s χ) τ)) := by
  intro ψ χ τ q
  have hχ : χ ∈ Set.Ioo p.chiL 1 := chi_mem_Ioo_of_r_mem_Ioo p hr
  have hr_pos : 0 < r := lt_trans p.rh_pos hr.1
  have hU : IsOpen (Set.univ ×ˢ Set.Ioo p.chiL 1 : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hu_at : ∀ {s c : ℝ}, c ∈ Set.Ioo p.chiL 1 →
      ContDiffAt ℝ 2 (Function.uncurry u) (s, c) :=
    fun hc ↦ hu.contDiffAt (hU.mem_nhds ⟨Set.mem_univ _, hc⟩)
  let uτ : ℝ × ℝ → ℂ := fun z ↦ deriv (fun s ↦ u s z.2) z.1
  let uχ : ℝ × ℝ → ℂ := fun z ↦ deriv (fun c ↦ u z.1 c) z.2
  have huτ_at : ∀ {s c : ℝ}, c ∈ Set.Ioo p.chiL 1 → DifferentiableAt ℝ uτ (s, c) := fun hc ↦
    diffAt_partial_dir hU hu ⟨Set.mem_univ _, hc⟩ (1, 0) uτ fun w hw ↦
      (TauCeti.hasDerivAt_parameterCurve_uncurry
        ((hu_at hw.2).differentiableAt (by norm_num))).deriv
  have huχ_at : ∀ {s c : ℝ}, c ∈ Set.Ioo p.chiL 1 → DifferentiableAt ℝ uχ (s, c) := fun hc ↦
    diffAt_partial_dir hU hu ⟨Set.mem_univ _, hc⟩ (0, 1) uχ fun w hw ↦
      (TauCeti.hasDerivAt_timeSlice_uncurry ((hu_at hw.2).differentiableAt (by norm_num))).deriv
  have ht2 : deriv (fun s ↦ deriv (fun s' ↦ ψ s' r) s) t =
      (1 / (lam : ℂ) ^ 2) * deriv (fun s ↦ uτ (s, χ)) τ := by
    have ht_fun : (fun s ↦ deriv (fun s' ↦ ψ s' r) s) =
        fun s ↦ (1 / (lam : ℂ)) * uτ (s / lam + p.heightH lam χ, χ) := by
      ext s; exact (hasDerivAt_pullback_t rfl ((hu_at hχ).differentiableAt (by norm_num))).deriv
    rw [ht_fun, deriv_const_mul_field,
      (hasDerivAt_pullback_t (τ := τ) (t₀ := p.heightH lam χ) (c := χ) rfl
        (huτ_at hχ)).deriv]; ring
  have hr_eq : (fun x ↦ (p.redshift x : ℂ) * deriv (fun x' ↦ ψ t x') x) =ᶠ[𝓝 r]
      fun x ↦ -(1 / (lam : ℂ)) *
        ((p.metricGamma (p.rh / x) : ℂ) * uτ (t / lam + p.heightH lam (p.rh / x), p.rh / x) +
          (p.metricP lam (p.rh / x) : ℂ) * uχ (t / lam + p.heightH lam (p.rh / x), p.rh / x)) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    exact redshift_mul_deriv_pullback_r p hlam t hx
      ((hu_at (chi_mem_Ioo_of_r_mem_Ioo p hx)).differentiableAt (by norm_num))
  have hchi_d : HasDerivAt (fun x ↦ p.rh / x) (-(p.rh / r ^ 2)) r := by
    simpa [div_eq_mul_inv, neg_div] using ((hasDerivAt_inv hr_pos.ne').const_mul p.rh)
  have hγ_d := (((p.contDiff_metricGamma 1).contDiffAt.differentiableAt
    one_ne_zero).hasDerivAt.comp r hchi_d).ofReal_comp
  have hp_d := (((p.contDiff_metricP lam 1).contDiffAt.differentiableAt
    one_ne_zero).hasDerivAt.comp r hchi_d).ofReal_comp
  let K : ℂ := (-(p.rh / r ^ 2) : ℝ)
  have hr2 : deriv (fun x ↦ (p.redshift x : ℂ) * deriv (fun x' ↦ ψ t x') x) r =
      -(1 / (lam : ℂ)) *
        (((deriv p.metricGamma χ : ℝ) : ℂ) * K * uτ (τ, χ) +
          (p.metricGamma χ : ℂ) *
            (K * ((p.metricGamma χ : ℂ) / (p.metricP lam χ : ℂ)) *
                deriv (fun s ↦ uτ (s, χ)) τ +
              K * deriv (fun c ↦ uτ (τ, c)) χ) +
          (((deriv (p.metricP lam) χ : ℝ) : ℂ) * K * uχ (τ, χ) +
            (p.metricP lam χ : ℂ) *
              (K * ((p.metricGamma χ : ℂ) / (p.metricP lam χ : ℂ)) *
                  deriv (fun s ↦ uχ (s, χ)) τ +
                K * deriv (fun c ↦ uχ (τ, c)) χ))) := by
    rw [hr_eq.deriv_eq, deriv_const_mul_field]; congr 1
    have hprod := ((hγ_d.fun_mul (hasDerivAt_pullback_r p hlam t hr (huτ_at hχ))).fun_add
      (hp_d.fun_mul (hasDerivAt_pullback_r p hlam t hr (huχ_at hχ)))).deriv
    simpa only [Function.comp_def, χ, τ, K, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_pow] using hprod
  have hcomm : deriv (fun s ↦ uχ (s, χ)) τ = deriv (fun c ↦ uτ (τ, c)) χ :=
    deriv_deriv_comm (g := Function.uncurry u) (t := τ) (x := χ)
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact hu_at hχ)
  have hu_slice : ContDiffAt ℝ 2 (fun c ↦ u τ c) χ :=
    (hu_at hχ).comp χ (contDiffAt_const.prodMk contDiffAt_id)
  have hp_uχ : deriv (fun c ↦ (p.metricP lam c : ℂ) * deriv (fun c' ↦ u τ c') c) χ =
      ((deriv (p.metricP lam) χ : ℝ) : ℂ) * uχ (τ, χ) +
        (p.metricP lam χ : ℂ) * deriv (fun c ↦ uχ (τ, c)) χ :=
    (((p.contDiff_metricP lam 1).contDiffAt.differentiableAt
      one_ne_zero).hasDerivAt.ofReal_comp.fun_mul
        hu_slice.differentiableAt_deriv_two.hasDerivAt).deriv
  have hq_eq : (q χ : ℂ) = (lam : ℂ) ^ 2 * (V r : ℂ) / (p.metricP lam χ : ℂ) := by
    simp only [q, χ, div_div_eq_mul_div, mul_div_cancel_left₀ _ p.rh_ne_zero]; push_cast; rfl
  have hw_eq :
      (p.metricW lam χ : ℂ) = (1 - (p.metricGamma χ : ℂ) ^ 2) / (p.metricP lam χ : ℂ) := by
    simpa [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow] using
      congr_arg Complex.ofReal (p.metricW_eq_div_metricP hlam hχ)
  have hf_fac : (p.redshift r : ℂ) * K = -((p.metricP lam χ : ℂ) / (lam : ℂ)) := by
    simpa [K, Complex.ofReal_neg, Complex.ofReal_div] using
      congr_arg Complex.ofReal (redshift_mul_neg_rh_div_sq p hlam.ne' hr_pos.ne')
  rw [ht2, hr2, hp_uχ, hq_eq, hw_eq, hcomm]; simp only [Complex.ofReal_div, Complex.ofReal_pow]
  exact wave_transform_alg (Complex.ofReal_ne_zero.mpr (p.metricP_pos_on_Ioo hlam hχ).ne')
    (Complex.ofReal_ne_zero.mpr hlam.ne') hf_fac

/-- Geometric ingoing boundary condition identity on `r ∈ (r_h, r_Λ)`:
`∂_t ψ - f(r) ∂_r ψ = λ⁻¹ ((1 + γ(χ)) ∂_τ u + p(χ) ∂_χ u)`. -/
theorem hyperboloidal_ingoing_bc_identity (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam)
    {u : ℝ → ℝ → ℂ} (t : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo p.rh p.rL)
    (hu : DifferentiableAt ℝ (Function.uncurry u)
      (t / lam + p.heightH lam (p.rh / r), p.rh / r)) :
    let ψ := hyperboloidalPullback p lam u
    let χ := p.rh / r
    let τ := t / lam + p.heightH lam χ
    deriv (fun s ↦ ψ s r) t - (p.redshift r : ℂ) * deriv (fun x ↦ ψ t x) r =
      (1 / (lam : ℂ)) * ((1 + (p.metricGamma χ : ℂ)) * deriv (fun s ↦ u s χ) τ +
        (p.metricP lam χ : ℂ) * deriv (fun c ↦ u τ c) χ) := by
  have ht := (hasDerivAt_pullback_t (v := Function.uncurry u) (lam := lam) (t := t)
    (t₀ := p.heightH lam (p.rh / r)) (c := p.rh / r) rfl hu).deriv
  have hrr := redshift_mul_deriv_pullback_r p hlam t hr hu
  simp only [hyperboloidalPullback_apply, Function.uncurry_apply_pair] at ht hrr ⊢
  rw [ht, hrr]; ring

/-- Geometric outgoing boundary condition identity on `r ∈ (r_h, r_Λ)`:
`∂_t ψ + f(r) ∂_r ψ = λ⁻¹ ((1 - γ(χ)) ∂_τ u - p(χ) ∂_χ u)`. -/
theorem hyperboloidal_outgoing_bc_identity (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam)
    {u : ℝ → ℝ → ℂ} (t : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo p.rh p.rL)
    (hu : DifferentiableAt ℝ (Function.uncurry u)
      (t / lam + p.heightH lam (p.rh / r), p.rh / r)) :
    let ψ := hyperboloidalPullback p lam u
    let χ := p.rh / r
    let τ := t / lam + p.heightH lam χ
    deriv (fun s ↦ ψ s r) t + (p.redshift r : ℂ) * deriv (fun x ↦ ψ t x) r =
      (1 / (lam : ℂ)) * ((1 - (p.metricGamma χ : ℂ)) * deriv (fun s ↦ u s χ) τ -
        (p.metricP lam χ : ℂ) * deriv (fun c ↦ u τ c) χ) := by
  have ht := (hasDerivAt_pullback_t (v := Function.uncurry u) (lam := lam) (t := t)
    (t₀ := p.heightH lam (p.rh / r)) (c := p.rh / r) rfl hu).deriv
  have hrr := redshift_mul_deriv_pullback_r p hlam t hr hu
  simp only [hyperboloidalPullback_apply, Function.uncurry_apply_pair] at ht hrr ⊢
  rw [ht, hrr]; ring

/-- Exact vanishing of the ingoing boundary condition at the event horizon `χ = 1`. -/
theorem hyperboloidal_ingoing_bc_at_horizon (p : SubextremalRNdS) (lam : ℝ) (uτ uχ : ℂ) :
    (1 / (lam : ℂ)) * ((1 + (p.metricGamma 1 : ℂ)) * uτ + (p.metricP lam 1 : ℂ) * uχ) = 0 := by
  simp [p.metricGamma_one, p.metricP_one]

/-- Exact vanishing of the outgoing boundary condition at the cosmological horizon `χ = χ_Λ`. -/
theorem hyperboloidal_outgoing_bc_at_horizon (p : SubextremalRNdS) (lam : ℝ) (uτ uχ : ℂ) :
    (1 / (lam : ℂ)) *
      ((1 - (p.metricGamma p.chiL : ℂ)) * uτ - (p.metricP lam p.chiL : ℂ) * uχ) = 0 := by
  simp [p.metricGamma_chiL, p.metricP_chiL]

/-- Vanishing of the hyperboloidal metric function `p(χ)` at the Cauchy horizon
`χ_c = r_h / r_c` (`r_c ≠ 0`). -/
theorem metricP_cauchy_horizon (p : SubextremalRNdS) (hrc : p.rc ≠ 0) (lam : ℝ) :
    p.metricP lam (p.rh / p.rc) = 0 := by
  rw [p.metricP_apply, p.invChic_def]
  have h1 : 1 - p.rc / p.rh * (p.rh / p.rc) = 0 := by
    field_simp [p.rh_ne_zero, hrc]; ring
  rw [h1, mul_zero, zero_mul, zero_mul]

/-- Value `γ(χ_c) = -1` of the hyperboloidal shift function at the Cauchy horizon
`χ_c = r_h / r_c` (`r_c ≠ 0`), matching the sign of `x_c` in `H = x_h + x_c - x_Λ - x_reg`. -/
theorem metricGamma_cauchy_horizon (p : SubextremalRNdS) (hrc : p.rc ≠ 0) :
    p.metricGamma (p.rh / p.rc) = -1 := by
  have hden := p.metricGammaDenom_pos.ne'
  have hnum : 2 * (p.rL * (p.rh / p.rc) - p.rh) *
      (p.rh + (p.rh + p.rc + p.rL) * (p.rh / p.rc)) * p.metricWFactor₁ (p.rh / p.rc) =
      2 * p.metricGammaDenom := by
    rw [p.metricWFactor₁_def, p.metricGammaDenom_def, p.metricGammaSubDenom_def]
    dsimp only
    field_simp [hrc]; ring
  rw [p.metricGamma_apply, hnum, mul_div_cancel_right₀ _ hden]; norm_num

/-- Concrete disproof of Eq. (202) (`dS_pseudospectrum.tex:202`): at the Cauchy horizon
`χ_c = r_h / r_c` (`r_c ≠ 0`), `p(χ_c) = 0` and `γ(χ_c) = -1`, so the outgoing characteristic
operator evaluates to `(2 / λ) ∂_τ u ≠ 0` whenever `λ ≠ 0` and `∂_τ u ≠ 0`. -/
theorem outgoing_bc_cauchy_horizon_ne_zero (p : SubextremalRNdS) (hrc : p.rc ≠ 0)
    {lam : ℝ} (hlam : lam ≠ 0) {uτ : ℂ} (huτ : uτ ≠ 0) (uχ : ℂ) :
    (1 / (lam : ℂ)) * ((1 - (p.metricGamma (p.rh / p.rc) : ℂ)) * uτ -
        (p.metricP lam (p.rh / p.rc) : ℂ) * uχ) = (2 / (lam : ℂ)) * uτ ∧
      (1 / (lam : ℂ)) * ((1 - (p.metricGamma (p.rh / p.rc) : ℂ)) * uτ -
        (p.metricP lam (p.rh / p.rc) : ℂ) * uχ) ≠ 0 := by
  have heq :
      (1 / (lam : ℂ)) * ((1 - (p.metricGamma (p.rh / p.rc) : ℂ)) * uτ -
        (p.metricP lam (p.rh / p.rc) : ℂ) * uχ) = (2 / (lam : ℂ)) * uτ := by
    rw [metricGamma_cauchy_horizon p hrc, metricP_cauchy_horizon p hrc lam]
    push_cast; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact mul_ne_zero (div_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hlam)) huτ

/-- Explicit nonzero witness on `rndsSample` (`r_c = 1/2`, `r_h = 1`, `r_Λ = 10`) for Eq. (202):
at `λ = 1`, `u_τ = 1`, `u_χ = 0`, the outgoing operator at `r = r_c` equals `2 ≠ 0`. -/
theorem rndsSample_outgoing_bc_cauchy_horizon_ne_zero :
    let p := rndsSample; let lam : ℝ := 1; let uτ : ℂ := 1; let uχ : ℂ := 0
    (1 / (lam : ℂ)) * ((1 - (p.metricGamma (p.rh / p.rc) : ℂ)) * uτ -
        (p.metricP lam (p.rh / p.rc) : ℂ) * uχ) = 2 ∧
      (1 / (lam : ℂ)) * ((1 - (p.metricGamma (p.rh / p.rc) : ℂ)) * uτ -
        (p.metricP lam (p.rh / p.rc) : ℂ) * uχ) ≠ 0 := by
  intro p lam uτ uχ
  have h := outgoing_bc_cauchy_horizon_ne_zero p (by simp [p]) one_ne_zero one_ne_zero uχ
  simpa [lam, uτ] using h

private lemma hyperboloidal_bc_tendsto_horizon (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam)
    (τ₀ χ₀ : ℝ) (hχ₀ : χ₀ ∈ Set.Icc p.chiL 1) {u : ℝ → ℝ → ℂ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Set.univ ×ˢ Set.Icc p.chiL 1))
    {F : Filter ℝ} (hchi : Filter.Tendsto (fun r ↦ p.rh / r) F (𝓝 χ₀))
    (hev : ∀ᶠ r in F, r ∈ Set.Ioo p.rh p.rL) (sgn : ℂ)
    (hγ₀ : (1 : ℂ) + sgn * (p.metricGamma χ₀ : ℂ) = 0) (hp₀ : p.metricP lam χ₀ = 0) :
    let ψ := hyperboloidalPullback p lam u
    let tSlice : ℝ → ℝ := fun r ↦ lam * (τ₀ - p.heightH lam (p.rh / r))
    Filter.Tendsto
      (fun r ↦ deriv (fun s ↦ ψ s r) (tSlice r) -
        sgn * (p.redshift r : ℂ) * deriv (fun x ↦ ψ (tSlice r) x) r)
      F (𝓝 0) := by
  let S := (Set.univ ×ˢ Set.Icc p.chiL 1 : Set (ℝ × ℝ))
  let D := fderivWithin ℝ (Function.uncurry u) S
  have hS_ud : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc p.chiL_lt_one)
  have hlim : Filter.Tendsto (fun r ↦ (τ₀, p.rh / r)) F (𝓝[S] (τ₀, χ₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_const_nhds (x := τ₀)).prodMk_nhds hchi)
      (by filter_upwards [hev] with r hr; exact ⟨Set.mem_univ _,
        Set.Ioo_subset_Icc_self (chi_mem_Ioo_of_r_mem_Ioo p hr)⟩)
  have hD_tend : ∀ v : ℝ × ℝ, Filter.Tendsto (fun r ↦ D (τ₀, p.rh / r) v) F (𝓝 (D (τ₀, χ₀) v)) :=
    fun v ↦ (ContinuousLinearMap.apply ℝ ℂ v).continuous.continuousAt.tendsto.comp
      (((hu.continuousOn_fderivWithin hS_ud le_rfl (τ₀, χ₀)
        ⟨Set.mem_univ _, hχ₀⟩).tendsto).comp hlim)
  have hU_open : IsOpen (Set.univ ×ˢ Set.Ioo p.chiL 1 : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have h_ev : (fun r ↦ deriv (fun s ↦ hyperboloidalPullback p lam u s r)
        (lam * (τ₀ - p.heightH lam (p.rh / r))) -
        sgn * (p.redshift r : ℂ) * deriv (fun x ↦ hyperboloidalPullback p lam u
          (lam * (τ₀ - p.heightH lam (p.rh / r))) x) r) =ᶠ[F]
      fun r ↦ (1 / (lam : ℂ)) *
        ((1 + sgn * (p.metricGamma (p.rh / r) : ℂ)) * D (τ₀, p.rh / r) (1, 0) +
          sgn * (p.metricP lam (p.rh / r) : ℂ) * D (τ₀, p.rh / r) (0, 1)) := by
    filter_upwards [hev] with r hr
    have hχ := chi_mem_Ioo_of_r_mem_Ioo p hr
    let t_r := lam * (τ₀ - p.heightH lam (p.rh / r))
    have ht_eq : t_r / lam + p.heightH lam (p.rh / r) = τ₀ := by
      dsimp only [t_r]; field_simp [hlam.ne']; ring
    have hdiff_pt : DifferentiableAt ℝ (Function.uncurry u) (τ₀, p.rh / r) :=
      ((hu.mono (Set.prod_mono Set.Subset.rfl Set.Ioo_subset_Icc_self)).differentiableOn
        one_ne_zero).differentiableAt (hU_open.mem_nhds ⟨Set.mem_univ _, hχ⟩)
    have hdiff : DifferentiableAt ℝ (Function.uncurry u)
        (t_r / lam + p.heightH lam (p.rh / r), p.rh / r) := by rwa [ht_eq]
    have ht := (hasDerivAt_pullback_t (v := Function.uncurry u) (lam := lam) (t := t_r)
      (t₀ := p.heightH lam (p.rh / r)) (c := p.rh / r) rfl hdiff).deriv
    have hrr := redshift_mul_deriv_pullback_r p hlam t_r hr hdiff
    simp only [hyperboloidalPullback_apply, Function.uncurry_apply_pair] at ht hrr ⊢
    rw [mul_assoc sgn, ht, hrr, ht_eq]
    have hfw := fderivWithin_eq_fderiv (hS_ud _ ⟨Set.mem_univ _, Set.Ioo_subset_Icc_self hχ⟩)
      hdiff_pt
    dsimp only [D]
    rw [(TauCeti.hasDerivAt_parameterCurve_uncurry hdiff_pt).deriv,
      (TauCeti.hasDerivAt_timeSlice_uncurry hdiff_pt).deriv, hfw]; ring
  refine Filter.Tendsto.congr' h_ev.symm ?_
  have hγ_c : Filter.Tendsto (fun r ↦ (p.metricGamma (p.rh / r) : ℂ)) F
      (𝓝 (p.metricGamma χ₀ : ℂ)) :=
    (Complex.continuous_ofReal.comp
      (p.contDiff_metricGamma 0).continuous).continuousAt.tendsto.comp hchi
  have hp_c : Filter.Tendsto (fun r ↦ (p.metricP lam (p.rh / r) : ℂ)) F (𝓝 0) := by
    simpa [Function.comp_def, hp₀] using (Complex.continuous_ofReal.comp
      (p.contDiff_metricP lam 0).continuous).continuousAt.tendsto.comp hchi
  have hγ : Filter.Tendsto (fun r ↦ 1 + sgn * (p.metricGamma (p.rh / r) : ℂ)) F (𝓝 0) := by
    simpa [hγ₀] using (tendsto_const_nhds (x := (1 : ℂ))).add
      ((tendsto_const_nhds (x := sgn)).mul hγ_c)
  simpa using tendsto_const_nhds.mul
    ((hγ.mul (hD_tend (1, 0))).add ((tendsto_const_nhds.mul hp_c).mul (hD_tend (0, 1))))

/-- Along any fixed-`τ₀` slice, `∂_t ψ - f(r) ∂_r ψ → 0` as `r → r_h⁺` for `u` `C^1` on
`ℝ × [χ_Λ, 1]`. -/
theorem hyperboloidal_ingoing_bc_tendsto_rh (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam)
    (τ₀ : ℝ) {u : ℝ → ℝ → ℂ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Set.univ ×ˢ Set.Icc p.chiL 1)) :
    let ψ := hyperboloidalPullback p lam u
    let tSlice : ℝ → ℝ := fun r ↦ lam * (τ₀ - p.heightH lam (p.rh / r))
    Filter.Tendsto
      (fun r ↦ deriv (fun s ↦ ψ s r) (tSlice r) -
        (p.redshift r : ℂ) * deriv (fun x ↦ ψ (tSlice r) x) r)
      (𝓝[>] p.rh) (𝓝 0) := by
  have hchi : Filter.Tendsto (fun r ↦ p.rh / r) (𝓝[>] p.rh) (𝓝 1) :=
    Filter.Tendsto.mono_left (by simpa [Pi.div_def, div_self p.rh_ne_zero] using
      ((continuousAt_const (y := p.rh)).div continuousAt_id p.rh_ne_zero).tendsto)
      nhdsWithin_le_nhds
  simpa using hyperboloidal_bc_tendsto_horizon p hlam τ₀ 1
    (Set.right_mem_Icc.mpr p.chiL_lt_one.le) hu hchi (Ioo_mem_nhdsGT p.rh_lt_rL) 1
    (by simp [p.metricGamma_one]) (p.metricP_one lam)

/-- Along any fixed-`τ₀` slice, `∂_t ψ + f(r) ∂_r ψ → 0` as `r → r_Λ⁻` for `u` `C^1` on
`ℝ × [χ_Λ, 1]`. -/
theorem hyperboloidal_outgoing_bc_tendsto_rL (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam)
    (τ₀ : ℝ) {u : ℝ → ℝ → ℂ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Set.univ ×ˢ Set.Icc p.chiL 1)) :
    let ψ := hyperboloidalPullback p lam u
    let tSlice : ℝ → ℝ := fun r ↦ lam * (τ₀ - p.heightH lam (p.rh / r))
    Filter.Tendsto
      (fun r ↦ deriv (fun s ↦ ψ s r) (tSlice r) +
        (p.redshift r : ℂ) * deriv (fun x ↦ ψ (tSlice r) x) r)
      (𝓝[<] p.rL) (𝓝 0) := by
  have hchi : Filter.Tendsto (fun r ↦ p.rh / r) (𝓝[<] p.rL) (𝓝 p.chiL) :=
    Filter.Tendsto.mono_left (by simpa [Pi.div_def, p.chiL_def] using
      ((continuousAt_const (y := p.rh)).div continuousAt_id p.rL_ne_zero).tendsto)
      nhdsWithin_le_nhds
  simpa [sub_neg_eq_add, neg_mul] using hyperboloidal_bc_tendsto_horizon p hlam τ₀ p.chiL
    (Set.left_mem_Icc.mpr p.chiL_lt_one.le) hu hchi (Ioo_mem_nhdsLT p.rh_lt_rL) (-1)
    (by simp [p.metricGamma_chiL]) (p.metricP_chiL lam)

end Papers.arxiv_2312_11630
