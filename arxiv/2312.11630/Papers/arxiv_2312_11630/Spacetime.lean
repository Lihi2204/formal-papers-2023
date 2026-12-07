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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reissner-Nordström-de Sitter Spacetime and Hyperboloidal Minimal Gauge

This module formalizes the static Schwarzschild parameterization of sub-extremal
Reissner-Nordström-de Sitter (RNdS) spacetimes, extremal horizon factorizations, and the
hyperboloidal minimal-gauge compactification and metric functions `p`, `γ`, and `w`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `horizonMass`, `horizonChargeSq`, `horizonCosmConst`, `horizonRedshift_eq_factorized`,
  `horizonRedshift_extremal_charge`, `horizonRedshift_nariai`: horizon-based RNdS parameters,
  factorized redshift function, and extremal-charge / Nariai limits.
- `SubextremalRNdS`, `sdsSample`, `rndsSample`: sub-extremal RNdS horizon configurations
  `0 ≤ rc < rh < rL` (including SdS at `rc = 0`).
- `SubextremalRNdS.tortoiseX`, `SubextremalRNdS.heightH`, `SubextremalRNdS.metricP`,
  `SubextremalRNdS.metricGamma`, `SubextremalRNdS.metricW`, `hasDerivAt_tortoiseX`,
  `hasDerivAt_tortoiseRStar`, `hasDerivAt_heightH`, `one_sub_metricGamma_sq_eq`: minimal-gauge
  tortoise and height functions and exact derivative identities.
- `metricW_pos_on_Icc`, `abs_metricGamma_le_one_on_Icc`: positivity of `w` and `|γ| ≤ 1` on
  `[χ_Λ, 1]`, confirming that `τ = const` slices remain spacelike up to both horizons.
- `metricP_no_lam_false`: counterexample witnessing the missing `λ / r_h` factor in `eq:func_p`
  when `λ ≠ r_h`.

## Source correspondence

Formalizes Sections 2.1–2.2 (`eq:func_MQLambda`, `eq:M`–`eq:Lambda`, `hypercoords`, `eq:x`,
`eq:funcs_wave`, `eq:func_p`) of `arXiv:2312.11630v2` (`dS_pseudospectrum.tex`).

## Formalization Notes

- `eq:func_p` (`dS_pseudospectrum.tex:168`) writes `r_h^2 Λ / 3` instead of `λ r_h Λ / 3` when
  `λ ≠ r_h` (disproved by `metricP_no_lam_false`; matches `p = -1 / x'` when `λ = r_h`).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_11630

/-! ## Horizon Parameterization and Redshift Function -/

/-- Horizon-parameterized denominator in the RNdS mass, charge squared, and `Λ`. -/
def horizonDenom (rc rh rL : ℝ) : ℝ :=
  rh ^ 2 + rh * rL + rh * rc + rL ^ 2 + rc ^ 2 + rc * rL

theorem horizonDenom_def (rc rh rL : ℝ) :
    horizonDenom rc rh rL = rh ^ 2 + rh * rL + rh * rc + rL ^ 2 + rc ^ 2 + rc * rL := by rfl

/-- Black hole mass `M` expressed in terms of the three horizon radii. -/
def horizonMass (rc rh rL : ℝ) : ℝ :=
  (rh + rL) * (rh + rc) * (rc + rL) / (2 * horizonDenom rc rh rL)

theorem horizonMass_def (rc rh rL : ℝ) :
    horizonMass rc rh rL = (rh + rL) * (rh + rc) * (rc + rL) / (2 * horizonDenom rc rh rL) := by
  rfl

/-- Squared electric charge `Q^2` expressed in terms of the three horizon radii. -/
def horizonChargeSq (rc rh rL : ℝ) : ℝ :=
  rh * rL * rc * (rh + rL + rc) / horizonDenom rc rh rL

theorem horizonChargeSq_def (rc rh rL : ℝ) :
    horizonChargeSq rc rh rL = rh * rL * rc * (rh + rL + rc) / horizonDenom rc rh rL := by rfl

/-- Cosmological constant `Λ` expressed in terms of the three horizon radii. -/
def horizonCosmConst (rc rh rL : ℝ) : ℝ := 3 / horizonDenom rc rh rL

theorem horizonCosmConst_def (rc rh rL : ℝ) :
    horizonCosmConst rc rh rL = 3 / horizonDenom rc rh rL := by rfl

/-- Negative fourth root `r_o = -(r_h + r_c + r_Λ)` of the redshift function. -/
def horizonNegRoot (rc rh rL : ℝ) : ℝ := -(rh + rc + rL)

theorem horizonNegRoot_def (rc rh rL : ℝ) : horizonNegRoot rc rh rL = -(rh + rc + rL) := by rfl

/-- Redshift function `f(r) = 1 - 2M/r + Q^2/r^2 - Λ r^2 / 3` parameterized by horizons. -/
def horizonRedshift (rc rh rL r : ℝ) : ℝ :=
  1 - 2 * horizonMass rc rh rL / r + horizonChargeSq rc rh rL / r ^ 2 -
    horizonCosmConst rc rh rL * r ^ 2 / 3

theorem horizonRedshift_def (rc rh rL : ℝ) :
    horizonRedshift rc rh rL = fun r ↦ 1 - 2 * horizonMass rc rh rL / r +
      horizonChargeSq rc rh rL / r ^ 2 - horizonCosmConst rc rh rL * r ^ 2 / 3 := by rfl

theorem horizonRedshift_apply (rc rh rL r : ℝ) :
    horizonRedshift rc rh rL r = 1 - 2 * horizonMass rc rh rL / r +
      horizonChargeSq rc rh rL / r ^ 2 - horizonCosmConst rc rh rL * r ^ 2 / 3 := by rfl

/-- Positivity of the horizon denominator for non-negative horizon radii with `0 < rh`. -/
theorem horizonDenom_pos {rc rh rL : ℝ} (hrc : 0 ≤ rc) (hrh : 0 < rh) (hrL : 0 ≤ rL) :
    0 < horizonDenom rc rh rL := by
  rw [horizonDenom_def]; positivity

/-- Factorized form of the redshift function for general horizon parameters. -/
theorem horizonRedshift_eq_factorized {rc rh rL r : ℝ}
    (hd : horizonDenom rc rh rL ≠ 0) (hr : r ≠ 0) :
    horizonRedshift rc rh rL r = -r ^ 2 * (horizonCosmConst rc rh rL / 3) *
      (1 - rh / r) * (1 - rc / r) * (1 - rL / r) * (1 - horizonNegRoot rc rh rL / r) := by
  rw [horizonRedshift_apply, horizonMass_def, horizonChargeSq_def, horizonCosmConst_def,
    horizonNegRoot_def]
  field_simp [hd, hr]; rw [horizonDenom_def]; ring

/-- Extremal charge limit (`rc = rh`) produces a double root at the event horizon `rh`. -/
theorem horizonRedshift_extremal_charge {rh rL r : ℝ}
    (hrh : 0 < rh) (hrh_rL : rh ≤ rL) (hr : r ≠ 0) :
    horizonRedshift rh rh rL r = -r ^ 2 * (horizonCosmConst rh rh rL / 3) *
      (1 - rh / r) ^ 2 * (1 - rL / r) * (1 - horizonNegRoot rh rh rL / r) := by
  rw [horizonRedshift_eq_factorized
    (horizonDenom_pos hrh.le hrh (le_trans hrh.le hrh_rL)).ne' hr]; ring

/-- Nariai extremal cosmological limit (`rh = rL`) produces a double root at `rh = rL`. -/
theorem horizonRedshift_nariai {rc rh r : ℝ} (hrc : 0 ≤ rc) (hrh : 0 < rh) (hr : r ≠ 0) :
    horizonRedshift rc rh rh r = -r ^ 2 * (horizonCosmConst rc rh rh / 3) *
      (1 - rh / r) ^ 2 * (1 - rc / r) * (1 - horizonNegRoot rc rh rh / r) := by
  rw [horizonRedshift_eq_factorized (horizonDenom_pos hrc hrh hrh.le).ne' hr]; ring

/-! ## Sub-extremal RNdS Parameters -/

/-- Horizon-radius parameterization `(rc, rh, rL)` of a sub-extremal RNdS black hole,
including the Schwarzschild-de Sitter limit `rc = 0`. -/
@[ext]
structure SubextremalRNdS where
  /-- Cauchy (inner) horizon radius (`0` in the Schwarzschild-de Sitter limit). -/
  rc : ℝ
  /-- Event horizon radius. -/
  rh : ℝ
  /-- Cosmological horizon radius. -/
  rL : ℝ
  rc_nonneg : 0 ≤ rc
  rc_lt_rh : rc < rh
  rh_lt_rL : rh < rL

/-- Sample Schwarzschild-de Sitter parameters (`rc = 0`, `rh = 1`, `rL = 10`). -/
def sdsSample : SubextremalRNdS where
  rc := 0
  rh := 1
  rL := 10
  rc_nonneg := by norm_num
  rc_lt_rh := by norm_num
  rh_lt_rL := by norm_num

@[simp] theorem sdsSample_rc : sdsSample.rc = 0 := by rfl
@[simp] theorem sdsSample_rh : sdsSample.rh = 1 := by rfl
@[simp] theorem sdsSample_rL : sdsSample.rL = 10 := by rfl

/-- Sample Reissner-Nordström-de Sitter parameters (`rc = 1/2`, `rh = 1`, `rL = 10`). -/
def rndsSample : SubextremalRNdS where
  rc := 1 / 2
  rh := 1
  rL := 10
  rc_nonneg := by norm_num
  rc_lt_rh := by norm_num
  rh_lt_rL := by norm_num

@[simp] theorem rndsSample_rc : rndsSample.rc = 1 / 2 := by rfl
@[simp] theorem rndsSample_rh : rndsSample.rh = 1 := by rfl
@[simp] theorem rndsSample_rL : rndsSample.rL = 10 := by rfl

namespace SubextremalRNdS

@[simp] theorem rh_pos (p : SubextremalRNdS) : 0 < p.rh := lt_of_le_of_lt p.rc_nonneg p.rc_lt_rh
@[simp] theorem rL_pos (p : SubextremalRNdS) : 0 < p.rL := lt_trans p.rh_pos p.rh_lt_rL
@[simp] theorem rc_lt_rL (p : SubextremalRNdS) : p.rc < p.rL := lt_trans p.rc_lt_rh p.rh_lt_rL
@[simp] theorem rh_ne_zero (p : SubextremalRNdS) : p.rh ≠ 0 := p.rh_pos.ne'
@[simp] theorem rL_ne_zero (p : SubextremalRNdS) : p.rL ≠ 0 := p.rL_pos.ne'

private theorem rh_sub_rc_ne (p : SubextremalRNdS) : p.rh - p.rc ≠ 0 := (sub_pos.mpr p.rc_lt_rh).ne'
private theorem rL_sub_rh_ne (p : SubextremalRNdS) : p.rL - p.rh ≠ 0 := (sub_pos.mpr p.rh_lt_rL).ne'
private theorem rL_sub_rc_ne (p : SubextremalRNdS) : p.rL - p.rc ≠ 0 := (sub_pos.mpr p.rc_lt_rL).ne'
private theorem sum_radii_pos (p : SubextremalRNdS) : 0 < p.rh + p.rc + p.rL := by
  have := p.rc_nonneg; have := p.rh_pos; have := p.rL_pos; positivity
private theorem two_rh_sum_pos (p : SubextremalRNdS) : 0 < 2 * p.rh + p.rc + p.rL := by
  have := p.rc_nonneg; have := p.rh_pos; have := p.rL_pos; positivity
private theorem two_rc_sum_pos (p : SubextremalRNdS) : 0 < 2 * p.rc + p.rh + p.rL := by
  have := p.rc_nonneg; have := p.rh_pos; have := p.rL_pos; positivity
private theorem two_rL_sum_pos (p : SubextremalRNdS) : 0 < 2 * p.rL + p.rh + p.rc := by
  have := p.rc_nonneg; have := p.rh_pos; have := p.rL_pos; positivity

/-- Common denominator of the physical parameters `M`, `Q^2`, and `Λ`. -/
def denom (p : SubextremalRNdS) : ℝ := horizonDenom p.rc p.rh p.rL

theorem denom_def (p : SubextremalRNdS) :
    p.denom = p.rh ^ 2 + p.rh * p.rL + p.rh * p.rc + p.rL ^ 2 + p.rc ^ 2 + p.rc * p.rL := by rfl

/-- Black hole mass parameter `M`. -/
def mass (p : SubextremalRNdS) : ℝ := horizonMass p.rc p.rh p.rL

theorem mass_def (p : SubextremalRNdS) :
    p.mass = (p.rh + p.rL) * (p.rh + p.rc) * (p.rc + p.rL) / (2 * p.denom) := by rfl

/-- Squared electric charge `Q^2`. -/
def chargeSq (p : SubextremalRNdS) : ℝ := horizonChargeSq p.rc p.rh p.rL

theorem chargeSq_def (p : SubextremalRNdS) :
    p.chargeSq = p.rh * p.rL * p.rc * (p.rh + p.rL + p.rc) / p.denom := by rfl

/-- Cosmological constant `Λ`. -/
def cosmConst (p : SubextremalRNdS) : ℝ := horizonCosmConst p.rc p.rh p.rL

theorem cosmConst_def (p : SubextremalRNdS) : p.cosmConst = 3 / p.denom := by rfl

/-- Negative root `r_o = -(r_h + r_c + r_Λ)` of the redshift function. -/
def negRoot (p : SubextremalRNdS) : ℝ := horizonNegRoot p.rc p.rh p.rL

theorem negRoot_def (p : SubextremalRNdS) : p.negRoot = -(p.rh + p.rc + p.rL) := by rfl

/-- RNdS redshift function `f(r)`. -/
def redshift (p : SubextremalRNdS) (r : ℝ) : ℝ := horizonRedshift p.rc p.rh p.rL r

theorem redshift_def (p : SubextremalRNdS) :
    p.redshift = fun r ↦ 1 - 2 * p.mass / r + p.chargeSq / r ^ 2 - p.cosmConst * r ^ 2 / 3 := by
  rfl

theorem redshift_apply (p : SubextremalRNdS) (r : ℝ) :
    p.redshift r = 1 - 2 * p.mass / r + p.chargeSq / r ^ 2 - p.cosmConst * r ^ 2 / 3 := by rfl

/-- Explicit derivative `f'(r)` of the RNdS redshift function for `r ≠ 0`. -/
def redshiftDeriv (p : SubextremalRNdS) (r : ℝ) : ℝ :=
  2 * p.mass / r ^ 2 - 2 * p.chargeSq / r ^ 3 - 2 * p.cosmConst * r / 3

theorem redshiftDeriv_def (p : SubextremalRNdS) :
    p.redshiftDeriv =
      fun r ↦ 2 * p.mass / r ^ 2 - 2 * p.chargeSq / r ^ 3 - 2 * p.cosmConst * r / 3 := by rfl

theorem redshiftDeriv_apply (p : SubextremalRNdS) (r : ℝ) :
    p.redshiftDeriv r =
      2 * p.mass / r ^ 2 - 2 * p.chargeSq / r ^ 3 - 2 * p.cosmConst * r / 3 := by rfl

@[simp] theorem denom_pos (p : SubextremalRNdS) : 0 < p.denom :=
  horizonDenom_pos p.rc_nonneg p.rh_pos p.rL_pos.le
@[simp] theorem denom_ne_zero (p : SubextremalRNdS) : p.denom ≠ 0 := p.denom_pos.ne'
@[simp] theorem mass_pos (p : SubextremalRNdS) : 0 < p.mass := by
  rw [mass_def]; have := p.rc_nonneg; have := p.rh_pos; have := p.rL_pos; have := p.denom_pos
  positivity
@[simp] theorem chargeSq_nonneg (p : SubextremalRNdS) : 0 ≤ p.chargeSq := by
  rw [chargeSq_def]; have := p.rc_nonneg; have := p.rh_pos; have := p.rL_pos; have := p.denom_pos
  positivity
@[simp] theorem chargeSq_eq_zero_iff (p : SubextremalRNdS) : p.chargeSq = 0 ↔ p.rc = 0 := by
  rw [chargeSq_def, div_eq_zero_iff]
  simp [p.denom_ne_zero, p.rh_ne_zero, p.rL_ne_zero, (by linarith [p.sum_radii_pos] :
    p.rh + p.rL + p.rc ≠ 0)]
@[simp] theorem cosmConst_pos (p : SubextremalRNdS) : 0 < p.cosmConst := by
  rw [cosmConst_def]; exact div_pos (by norm_num) p.denom_pos
@[simp] theorem cosmConst_ne_zero (p : SubextremalRNdS) : p.cosmConst ≠ 0 := p.cosmConst_pos.ne'
@[simp] theorem negRoot_neg (p : SubextremalRNdS) : p.negRoot < 0 := by
  rw [negRoot_def]; linarith [p.sum_radii_pos]
@[simp] theorem negRoot_ne_zero (p : SubextremalRNdS) : p.negRoot ≠ 0 := p.negRoot_neg.ne

theorem redshift_eq_factorized (p : SubextremalRNdS) {r : ℝ} (hr : r ≠ 0) :
    p.redshift r = -r ^ 2 * (p.cosmConst / 3) * (1 - p.rh / r) * (1 - p.rc / r) *
      (1 - p.rL / r) * (1 - p.negRoot / r) := horizonRedshift_eq_factorized p.denom_ne_zero hr

@[simp] theorem redshift_rh (p : SubextremalRNdS) : p.redshift p.rh = 0 := by
  rw [p.redshift_eq_factorized p.rh_ne_zero]; simp
@[simp] theorem redshift_rL (p : SubextremalRNdS) : p.redshift p.rL = 0 := by
  rw [p.redshift_eq_factorized p.rL_ne_zero]; simp
@[simp] theorem redshift_negRoot (p : SubextremalRNdS) : p.redshift p.negRoot = 0 := by
  rw [p.redshift_eq_factorized p.negRoot_ne_zero]; simp
theorem redshift_rc (p : SubextremalRNdS) (hrc : p.rc ≠ 0) : p.redshift p.rc = 0 := by
  rw [p.redshift_eq_factorized hrc]; simp [hrc]

theorem redshift_pos_on_Ioo (p : SubextremalRNdS) {r : ℝ} (hr : r ∈ Set.Ioo p.rh p.rL) :
    0 < p.redshift r := by
  have hr_pos : 0 < r := lt_trans p.rh_pos hr.1
  rw [p.redshift_eq_factorized hr_pos.ne']
  have h1 : 0 < 1 - p.rh / r := sub_pos.mpr ((div_lt_one hr_pos).mpr hr.1)
  have h2 : 0 < 1 - p.rc / r := sub_pos.mpr ((div_lt_one hr_pos).mpr (lt_trans p.rc_lt_rh hr.1))
  have h3 : 0 < p.rL / r - 1 := sub_pos.mpr ((one_lt_div hr_pos).mpr hr.2)
  have h4 : 0 < 1 - p.negRoot / r := by
    have := div_neg_of_neg_of_pos p.negRoot_neg hr_pos; linarith
  have := p.cosmConst_pos
  have hprod : 0 < r ^ 2 * (p.cosmConst / 3) * (1 - p.rh / r) * (1 - p.rc / r) *
      (p.rL / r - 1) * (1 - p.negRoot / r) := by positivity
  linarith

theorem hasDerivAt_redshift (p : SubextremalRNdS) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt p.redshift (p.redshiftDeriv r) r := by
  have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(r ^ 2)⁻¹) r := by simpa using hasDerivAt_inv hr
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * p.mass / x) (2 * p.mass * (-(r ^ 2)⁻¹)) r := by
    simpa [div_eq_mul_inv] using hinv.const_mul (2 * p.mass)
  have h3 : HasDerivAt (fun x : ℝ ↦ p.chargeSq / x ^ 2)
      (p.chargeSq * (-(2 * r) / (r ^ 2) ^ 2)) r := by
    simpa [div_eq_mul_inv] using (hsq.inv (pow_ne_zero 2 hr)).const_mul p.chargeSq
  rw [p.redshift_def, p.redshiftDeriv_apply]
  convert ((((hasDerivAt_const r (1 : ℝ)).fun_sub h2).fun_add h3).fun_sub
    ((hsq.const_mul p.cosmConst).div_const 3)) using 1
  field_simp [hr]; ring

/-! ## Hyperboloidal Minimal-Gauge Coordinates -/

/-- Compactified cosmological horizon coordinate `χ_Λ = r_h / r_Λ`. -/
def chiL (p : SubextremalRNdS) : ℝ := p.rh / p.rL
theorem chiL_def (p : SubextremalRNdS) : p.chiL = p.rh / p.rL := by rfl

/-- Reciprocal compactified Cauchy horizon coordinate `1 / χ_c = r_c / r_h`. -/
def invChic (p : SubextremalRNdS) : ℝ := p.rc / p.rh
theorem invChic_def (p : SubextremalRNdS) : p.invChic = p.rc / p.rh := by rfl

/-- Compactified negative-root coordinate `χ_o = r_h / r_o`. -/
def chio (p : SubextremalRNdS) : ℝ := p.rh / p.negRoot
theorem chio_def (p : SubextremalRNdS) : p.chio = p.rh / p.negRoot := by rfl

@[simp] theorem chiL_pos (p : SubextremalRNdS) : 0 < p.chiL := div_pos p.rh_pos p.rL_pos
@[simp] theorem chiL_lt_one (p : SubextremalRNdS) : p.chiL < 1 :=
  (div_lt_one p.rL_pos).mpr p.rh_lt_rL
@[simp] theorem chiL_ne_zero (p : SubextremalRNdS) : p.chiL ≠ 0 := p.chiL_pos.ne'
@[simp] theorem invChic_nonneg (p : SubextremalRNdS) : 0 ≤ p.invChic :=
  div_nonneg p.rc_nonneg p.rh_pos.le
@[simp] theorem invChic_lt_one (p : SubextremalRNdS) : p.invChic < 1 :=
  (div_lt_one p.rh_pos).mpr p.rc_lt_rh
@[simp] theorem chio_neg (p : SubextremalRNdS) : p.chio < 0 :=
  div_neg_of_pos_of_neg p.rh_pos p.negRoot_neg
@[simp] theorem chio_ne_zero (p : SubextremalRNdS) : p.chio ≠ 0 := p.chio_neg.ne
@[simp] theorem invChic_eq_zero_iff (p : SubextremalRNdS) : p.invChic = 0 ↔ p.rc = 0 := by
  rw [invChic_def, div_eq_zero_iff]; simp [p.rh_ne_zero]

/-! ## Tortoise Coordinate and Minimal-Gauge Height Function -/

/-- Event-horizon singular piece `x_h(χ)` of the dimensionless tortoise coordinate. -/
def tortoiseXh (p : SubextremalRNdS) (lam χ : ℝ) : ℝ :=
  -(3 / (lam * p.rh * p.cosmConst * (1 - p.invChic) * (1 - 1 / p.chiL) * (1 - 1 / p.chio))) *
    Real.log (1 - χ)

theorem tortoiseXh_def (p : SubextremalRNdS) (lam : ℝ) :
    p.tortoiseXh lam = fun χ ↦ -(3 / (lam * p.rh * p.cosmConst * (1 - p.invChic) *
      (1 - 1 / p.chiL) * (1 - 1 / p.chio))) * Real.log (1 - χ) := by rfl

/-- Cauchy-horizon piece `x_c(χ)` in regular `r_c^2` form (vanishing at `r_c = 0`). -/
def tortoiseXc (p : SubextremalRNdS) (lam χ : ℝ) : ℝ :=
  -(3 * p.rc ^ 2 / (lam * p.cosmConst * (p.rh - p.rc) * (p.rL - p.rc) *
    (2 * p.rc + p.rh + p.rL))) * Real.log (1 - p.invChic * χ)

theorem tortoiseXc_def (p : SubextremalRNdS) (lam : ℝ) :
    p.tortoiseXc lam = fun χ ↦ -(3 * p.rc ^ 2 / (lam * p.cosmConst * (p.rh - p.rc) *
      (p.rL - p.rc) * (2 * p.rc + p.rh + p.rL))) * Real.log (1 - p.invChic * χ) := by rfl

@[simp] theorem tortoiseXc_eq_zero_of_rc_eq_zero (p : SubextremalRNdS) (hrc : p.rc = 0)
    (lam χ : ℝ) : p.tortoiseXc lam χ = 0 := by rw [tortoiseXc_def]; simp [hrc]

/-- When `r_c ≠ 0`, the prefactor of `tortoiseXc` matches the paper's `χ_c`-residue formula. -/
theorem tortoiseXc_coeff_eq_paper (p : SubextremalRNdS) (hrc : p.rc ≠ 0) (lam : ℝ) :
    -(3 * p.rc ^ 2 / (lam * p.cosmConst * (p.rh - p.rc) * (p.rL - p.rc) *
      (2 * p.rc + p.rh + p.rL))) = -(3 * p.invChic⁻¹ / (lam * p.rh * p.cosmConst *
      (1 - p.invChic⁻¹) * (1 - p.invChic⁻¹ / p.chiL) * (1 - p.invChic⁻¹ / p.chio))) := by
  have h1 : 1 - p.invChic⁻¹ = -(p.rh - p.rc) / p.rc := by
    rw [invChic_def]; field_simp [hrc, p.rh_ne_zero]; ring
  have h2 : 1 - p.invChic⁻¹ / p.chiL = -(p.rL - p.rc) / p.rc := by
    rw [invChic_def, chiL_def]; field_simp [hrc, p.rh_ne_zero, p.rL_ne_zero]; ring
  have h3 : 1 - p.invChic⁻¹ / p.chio = (2 * p.rc + p.rh + p.rL) / p.rc := by
    rw [invChic_def, chio_def, negRoot_def]
    field_simp [hrc, p.rh_ne_zero, p.sum_radii_pos.ne']; ring
  rw [h1, h2, h3, invChic_def]; field_simp [hrc, p.rh_ne_zero]

/-- Cosmological-horizon singular piece `x_Λ(χ)` of the dimensionless tortoise coordinate. -/
def tortoiseXL (p : SubextremalRNdS) (lam χ : ℝ) : ℝ :=
  -(3 * p.chiL / (lam * p.rh * p.cosmConst * (1 - p.chiL) * (1 - p.chiL * p.invChic) *
    (1 - p.chiL / p.chio))) * Real.log (χ - p.chiL)

theorem tortoiseXL_def (p : SubextremalRNdS) (lam : ℝ) :
    p.tortoiseXL lam = fun χ ↦ -(3 * p.chiL / (lam * p.rh * p.cosmConst * (1 - p.chiL) *
      (1 - p.chiL * p.invChic) * (1 - p.chiL / p.chio))) * Real.log (χ - p.chiL) := by rfl

/-- Regular negative-root piece `x_reg(χ)` of the dimensionless tortoise coordinate. -/
def tortoiseXreg (p : SubextremalRNdS) (lam χ : ℝ) : ℝ :=
  -(3 * p.chio / (lam * p.rh * p.cosmConst * (1 - p.chio) * (1 - p.chio * p.invChic) *
    (1 - p.chio / p.chiL))) * Real.log (χ - p.chio)

theorem tortoiseXreg_def (p : SubextremalRNdS) (lam : ℝ) :
    p.tortoiseXreg lam = fun χ ↦ -(3 * p.chio / (lam * p.rh * p.cosmConst * (1 - p.chio) *
      (1 - p.chio * p.invChic) * (1 - p.chio / p.chiL))) * Real.log (χ - p.chio) := by rfl

/-- Dimensionless tortoise coordinate `x(χ) = x_h(χ) + x_c(χ) + x_Λ(χ) + x_reg(χ)`. -/
def tortoiseX (p : SubextremalRNdS) (lam χ : ℝ) : ℝ :=
  p.tortoiseXh lam χ + p.tortoiseXc lam χ + p.tortoiseXL lam χ + p.tortoiseXreg lam χ

theorem tortoiseX_def (p : SubextremalRNdS) (lam : ℝ) :
    p.tortoiseX lam = fun χ ↦
      p.tortoiseXh lam χ + p.tortoiseXc lam χ + p.tortoiseXL lam χ + p.tortoiseXreg lam χ := by rfl

theorem tortoiseX_apply (p : SubextremalRNdS) (lam χ : ℝ) :
    p.tortoiseX lam χ =
      p.tortoiseXh lam χ + p.tortoiseXc lam χ + p.tortoiseXL lam χ + p.tortoiseXreg lam χ := by rfl

/-- Minimal-gauge hyperboloidal height function `H(χ) = x_h(χ) + x_c(χ) - x_Λ(χ) - x_reg(χ)`. -/
def heightH (p : SubextremalRNdS) (lam χ : ℝ) : ℝ :=
  p.tortoiseXh lam χ + p.tortoiseXc lam χ - p.tortoiseXL lam χ - p.tortoiseXreg lam χ

theorem heightH_def (p : SubextremalRNdS) (lam : ℝ) :
    p.heightH lam = fun χ ↦
      p.tortoiseXh lam χ + p.tortoiseXc lam χ - p.tortoiseXL lam χ - p.tortoiseXreg lam χ := by rfl

theorem heightH_apply (p : SubextremalRNdS) (lam χ : ℝ) :
    p.heightH lam χ =
      p.tortoiseXh lam χ + p.tortoiseXc lam χ - p.tortoiseXL lam χ - p.tortoiseXreg lam χ := by rfl

/-! ## Hyperboloidal Metric Functions `p`, `γ`, and `w` -/

/-- Hyperboloidal metric function `p(χ)`. -/
def metricP (p : SubextremalRNdS) (lam χ : ℝ) : ℝ :=
  (lam * p.rh * p.cosmConst / 3) * (1 - χ) * (1 - p.invChic * χ) *
    (χ / p.chiL - 1) * (1 - χ / p.chio)

theorem metricP_def (p : SubextremalRNdS) (lam : ℝ) :
    p.metricP lam = fun χ ↦ (lam * p.rh * p.cosmConst / 3) * (1 - χ) *
      (1 - p.invChic * χ) * (χ / p.chiL - 1) * (1 - χ / p.chio) := by rfl

theorem metricP_apply (p : SubextremalRNdS) (lam χ : ℝ) :
    p.metricP lam χ = (lam * p.rh * p.cosmConst / 3) * (1 - χ) *
      (1 - p.invChic * χ) * (χ / p.chiL - 1) * (1 - χ / p.chio) := by rfl

/-- Positive quartic sub-factor `(r_Λ - r_h)(r_Λ - r_c)(2 r_h + r_c + r_Λ)(2 r_c + r_h + r_Λ)`. -/
def metricGammaSubDenom (p : SubextremalRNdS) : ℝ :=
  (p.rL - p.rh) * (p.rL - p.rc) * (2 * p.rh + p.rc + p.rL) * (2 * p.rc + p.rh + p.rL)

theorem metricGammaSubDenom_def (p : SubextremalRNdS) :
    p.metricGammaSubDenom = (p.rL - p.rh) * (p.rL - p.rc) *
      (2 * p.rh + p.rc + p.rL) * (2 * p.rc + p.rh + p.rL) := by rfl

@[simp] theorem metricGammaSubDenom_pos (p : SubextremalRNdS) : 0 < p.metricGammaSubDenom := by
  rw [metricGammaSubDenom_def]; have := sub_pos.mpr p.rh_lt_rL; have := sub_pos.mpr p.rc_lt_rL
  have := p.two_rh_sum_pos; have := p.two_rc_sum_pos; positivity

/-- Positive denominator of the hyperboloidal shift function `γ(χ)`. -/
def metricGammaDenom (p : SubextremalRNdS) : ℝ :=
  p.rh ^ 2 * (p.rh - p.rc) * p.metricGammaSubDenom

theorem metricGammaDenom_def (p : SubextremalRNdS) :
    p.metricGammaDenom = p.rh ^ 2 * (p.rh - p.rc) * p.metricGammaSubDenom := by rfl

@[simp] theorem metricGammaDenom_pos (p : SubextremalRNdS) : 0 < p.metricGammaDenom := by
  rw [metricGammaDenom_def]
  have := p.rh_pos; have := sub_pos.mpr p.rc_lt_rh; have := p.metricGammaSubDenom_pos; positivity

/-- First linear factor in `metricW(χ)`, arising from `1 - γ(χ)`. -/
def metricWFactor₁ (p : SubextremalRNdS) (χ : ℝ) : ℝ :=
  p.rh ^ 2 * (p.rL - p.rc) * (2 * p.rc + p.rh + p.rL) * (p.rh - p.rc * χ) -
    p.rc ^ 3 * (p.rL - p.rh) * (2 * p.rh + p.rc + p.rL) * (1 - χ)

theorem metricWFactor₁_def (p : SubextremalRNdS) :
    p.metricWFactor₁ = fun χ ↦
      p.rh ^ 2 * (p.rL - p.rc) * (2 * p.rc + p.rh + p.rL) * (p.rh - p.rc * χ) -
        p.rc ^ 3 * (p.rL - p.rh) * (2 * p.rh + p.rc + p.rL) * (1 - χ) := by rfl

/-- Second linear factor in `metricW(χ)`, arising from `1 + γ(χ)`. -/
def metricWFactor₂ (p : SubextremalRNdS) (χ : ℝ) : ℝ :=
  p.rh * (p.rL ^ 4 + 2 * (p.rh + p.rc) * p.rL ^ 3 - (p.rh + p.rc) ^ 3 * p.rL +
    p.rh * p.rc * (p.rL ^ 2 + p.rL * (p.rh + p.rc) + (p.rh + p.rc) ^ 2)) +
      (p.rh + p.rc + p.rL) * p.rL * (p.rh + p.rc) *
        (p.rL * (p.rh + p.rc + p.rL) - p.rh * p.rc) * χ

theorem metricWFactor₂_def (p : SubextremalRNdS) :
    p.metricWFactor₂ = fun χ ↦
      p.rh * (p.rL ^ 4 + 2 * (p.rh + p.rc) * p.rL ^ 3 - (p.rh + p.rc) ^ 3 * p.rL +
        p.rh * p.rc * (p.rL ^ 2 + p.rL * (p.rh + p.rc) + (p.rh + p.rc) ^ 2)) +
          (p.rh + p.rc + p.rL) * p.rL * (p.rh + p.rc) *
            (p.rL * (p.rh + p.rc + p.rL) - p.rh * p.rc) * χ := by rfl

/-- Positive denominator of the metric weight function `metricW`. -/
def metricWDenom (p : SubextremalRNdS) (lam : ℝ) : ℝ :=
  lam * p.rh ^ 2 * (p.rh - p.rc) * p.metricGammaSubDenom ^ 2

theorem metricWDenom_def (p : SubextremalRNdS) (lam : ℝ) :
    p.metricWDenom lam = lam * p.rh ^ 2 * (p.rh - p.rc) * p.metricGammaSubDenom ^ 2 := by rfl

theorem metricWDenom_pos (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam) :
    0 < p.metricWDenom lam := by
  rw [metricWDenom_def]
  have := p.rh_pos; have := sub_pos.mpr p.rc_lt_rh; have := p.metricGammaSubDenom_pos; positivity

/-- Hyperboloidal shift function `γ(χ) = p(χ) H'(χ)` in the minimal gauge. -/
def metricGamma (p : SubextremalRNdS) (χ : ℝ) : ℝ :=
  1 - 2 * (p.rL * χ - p.rh) * (p.rh + (p.rh + p.rc + p.rL) * χ) * p.metricWFactor₁ χ /
    p.metricGammaDenom

theorem metricGamma_def (p : SubextremalRNdS) :
    p.metricGamma = fun χ ↦ 1 - 2 * (p.rL * χ - p.rh) *
      (p.rh + (p.rh + p.rc + p.rL) * χ) * p.metricWFactor₁ χ / p.metricGammaDenom := by rfl

theorem metricGamma_apply (p : SubextremalRNdS) (χ : ℝ) :
    p.metricGamma χ = 1 - 2 * (p.rL * χ - p.rh) *
      (p.rh + (p.rh + p.rc + p.rL) * χ) * p.metricWFactor₁ χ / p.metricGammaDenom := by rfl

/-- Hyperboloidal radial metric function `w(χ) = (1 - γ(χ)^2) / p(χ)` in factored form. -/
def metricW (p : SubextremalRNdS) (lam χ : ℝ) : ℝ :=
  4 * p.denom * p.metricWFactor₁ χ * p.metricWFactor₂ χ / p.metricWDenom lam

theorem metricW_def (p : SubextremalRNdS) (lam : ℝ) :
    p.metricW lam = fun χ ↦
      4 * p.denom * p.metricWFactor₁ χ * p.metricWFactor₂ χ / p.metricWDenom lam := by rfl

theorem metricW_apply (p : SubextremalRNdS) (lam χ : ℝ) :
    p.metricW lam χ =
      4 * p.denom * p.metricWFactor₁ χ * p.metricWFactor₂ χ / p.metricWDenom lam := by rfl

/-! ## Properties of `metricP`, `tortoiseX`, `heightH`, `metricGamma`, and `metricW` -/

theorem metricP_eq_redshift (p : SubextremalRNdS) (lam : ℝ) {χ : ℝ} (hχ : χ ≠ 0) :
    p.metricP lam χ = lam * χ ^ 2 * p.redshift (p.rh / χ) / p.rh := by
  rw [metricP_apply, p.redshift_eq_factorized (div_ne_zero p.rh_ne_zero hχ), chiL_def,
    invChic_def, chio_def, negRoot_def]
  field_simp [hχ, p.rh_ne_zero, p.rL_ne_zero, p.negRoot_ne_zero]; ring

@[simp] theorem metricP_one (p : SubextremalRNdS) (lam : ℝ) : p.metricP lam 1 = 0 := by
  rw [metricP_apply]; ring

@[simp] theorem metricP_chiL (p : SubextremalRNdS) (lam : ℝ) : p.metricP lam p.chiL = 0 := by
  rw [metricP_apply, div_self p.chiL_ne_zero]; ring

private theorem invChic_mul_lt_one (p : SubextremalRNdS) {χ : ℝ} (hχ : χ ≤ 1) :
    0 < 1 - p.invChic * χ := by
  have := mul_le_mul_of_nonneg_left hχ p.invChic_nonneg; linarith [p.invChic_lt_one]

theorem metricP_pos_on_Ioo (p : SubextremalRNdS) {lam χ : ℝ} (hlam : 0 < lam)
    (hχ : χ ∈ Set.Ioo p.chiL 1) : 0 < p.metricP lam χ := by
  rw [metricP_apply]
  have h1 : 0 < 1 - χ := sub_pos.mpr hχ.2
  have h2 := p.invChic_mul_lt_one hχ.2.le
  have h3 : 0 < χ / p.chiL - 1 := sub_pos.mpr ((one_lt_div p.chiL_pos).mpr hχ.1)
  have h4 : 0 < 1 - χ / p.chio := by
    have := div_neg_of_pos_of_neg (lt_trans p.chiL_pos hχ.1) p.chio_neg; linarith
  have := p.rh_pos; have := p.cosmConst_pos; positivity

theorem metricP_nonneg_on_Icc (p : SubextremalRNdS) {lam χ : ℝ} (hlam : 0 ≤ lam)
    (hχ : χ ∈ Set.Icc p.chiL 1) : 0 ≤ p.metricP lam χ := by
  rw [metricP_apply]
  have h1 : 0 ≤ 1 - χ := sub_nonneg.mpr hχ.2
  have h2 := (p.invChic_mul_lt_one hχ.2).le
  have h3 : 0 ≤ χ / p.chiL - 1 := sub_nonneg.mpr ((one_le_div p.chiL_pos).mpr hχ.1)
  have h4 : 0 ≤ 1 - χ / p.chio := by
    have := div_nonpos_of_nonneg_of_nonpos (le_trans p.chiL_pos.le hχ.1) p.chio_neg.le; linarith
  have := p.rh_pos; have := p.cosmConst_pos; positivity

private theorem one_sub_metricGamma_eq (p : SubextremalRNdS) (χ : ℝ) :
    1 - p.metricGamma χ = 2 * (p.rL * χ - p.rh) *
      (p.rh + (p.rh + p.rc + p.rL) * χ) * p.metricWFactor₁ χ / p.metricGammaDenom := by
  rw [metricGamma_apply]; ring

private theorem one_add_metricGamma_eq (p : SubextremalRNdS) (χ : ℝ) :
    1 + p.metricGamma χ = 2 * (1 - χ) * (p.rh - p.rc * χ) * p.metricWFactor₂ χ /
      (p.rh ^ 2 * p.metricGammaSubDenom) := by
  rw [metricGamma_apply, metricGammaDenom_def, metricGammaSubDenom_def, metricWFactor₁_def,
    metricWFactor₂_def]
  field_simp [p.rh_ne_zero, p.rh_sub_rc_ne, p.rL_sub_rh_ne, p.rL_sub_rc_ne,
    p.two_rh_sum_pos.ne', p.two_rc_sum_pos.ne']
  ring

@[simp] theorem metricGamma_one (p : SubextremalRNdS) : p.metricGamma 1 = -1 := by
  have h := p.one_add_metricGamma_eq 1
  simp only [sub_self, mul_zero, zero_mul, zero_div] at h; linarith

@[simp] theorem metricGamma_chiL (p : SubextremalRNdS) : p.metricGamma p.chiL = 1 := by
  rw [metricGamma_apply, chiL_def]
  have hz : p.rL * (p.rh / p.rL) - p.rh = 0 := by field_simp [p.rL_ne_zero]; ring
  rw [hz]; ring

theorem one_sub_metricGamma_sq_eq (p : SubextremalRNdS) {lam : ℝ} (hlam : lam ≠ 0) (χ : ℝ) :
    1 - (p.metricGamma χ) ^ 2 = p.metricP lam χ * p.metricW lam χ := by
  rw [show 1 - (p.metricGamma χ) ^ 2 = (1 - p.metricGamma χ) * (1 + p.metricGamma χ) by ring,
    p.one_sub_metricGamma_eq χ, p.one_add_metricGamma_eq χ, metricGammaDenom_def, metricP_apply,
    metricW_apply, metricWDenom_def, cosmConst_def, chiL_def, invChic_def, chio_def, negRoot_def]
  field_simp [hlam, p.rh_ne_zero, p.rL_ne_zero, p.denom_ne_zero, p.rh_sub_rc_ne,
    p.metricGammaSubDenom_pos.ne', p.sum_radii_pos.ne']
  ring

private theorem metricP_eq_frac (p : SubextremalRNdS) (lam χ : ℝ) :
    p.metricP lam χ = lam * (1 - χ) * (p.rh - p.rc * χ) * (p.rL * χ - p.rh) *
      (p.rh + (p.rh + p.rc + p.rL) * χ) / (p.denom * p.rh ^ 2) := by
  rw [metricP_apply, cosmConst_def, chiL_def, invChic_def, chio_def, negRoot_def]
  field_simp [p.denom_ne_zero, p.rh_ne_zero, p.rL_ne_zero, p.sum_radii_pos.ne']; ring

private def dxh (p : SubextremalRNdS) (lam χ : ℝ) : ℝ :=
  -(p.rh ^ 2 * p.denom /
    (lam * (p.rh - p.rc) * (p.rL - p.rh) * (2 * p.rh + p.rc + p.rL) * (1 - χ)))

private def dxc (p : SubextremalRNdS) (lam χ : ℝ) : ℝ :=
  p.rc ^ 3 * p.denom /
    (lam * (p.rh - p.rc) * (p.rL - p.rc) * (2 * p.rc + p.rh + p.rL) * (p.rh - p.rc * χ))

private def dxL (p : SubextremalRNdS) (lam χ : ℝ) : ℝ :=
  -(p.rL ^ 3 * p.denom /
    (lam * (p.rL - p.rh) * (p.rL - p.rc) * (2 * p.rL + p.rh + p.rc) * (p.rL * χ - p.rh)))

private def dxo (p : SubextremalRNdS) (lam χ : ℝ) : ℝ :=
  (p.rh + p.rc + p.rL) ^ 3 * p.denom / (lam * (2 * p.rh + p.rc + p.rL) *
    (2 * p.rc + p.rh + p.rL) * (2 * p.rL + p.rh + p.rc) * (p.rh + (p.rh + p.rc + p.rL) * χ))

private theorem rh_sub_rc_mul_pos (p : SubextremalRNdS) {χ : ℝ} (hχ : χ ≤ 1) :
    0 < p.rh - p.rc * χ := by
  have := mul_le_mul_of_nonneg_left hχ p.rc_nonneg; linarith [p.rc_lt_rh]

private theorem rL_mul_sub_rh_pos (p : SubextremalRNdS) {χ : ℝ} (hχ : p.chiL < χ) :
    0 < p.rL * χ - p.rh := by
  rw [chiL_def, div_lt_iff₀ p.rL_pos] at hχ; linarith

private theorem rh_add_sum_mul_pos (p : SubextremalRNdS) {χ : ℝ} (hχ : 0 < χ) :
    0 < p.rh + (p.rh + p.rc + p.rL) * χ := by
  have := p.rh_pos; have := p.sum_radii_pos; positivity

private theorem hasDerivAt_tortoiseXh (p : SubextremalRNdS) {lam χ : ℝ} (hlam : lam ≠ 0)
    (hχ : χ ∈ Set.Ioo p.chiL 1) : HasDerivAt (p.tortoiseXh lam) (p.dxh lam χ) χ := by
  have hc : 1 - p.invChic = (p.rh - p.rc) / p.rh := by rw [invChic_def]; field_simp [p.rh_ne_zero]
  have hL : 1 - 1 / p.chiL = -(p.rL - p.rh) / p.rh := by
    rw [chiL_def]; field_simp [p.rh_ne_zero, p.rL_ne_zero]; ring
  have ho : 1 - 1 / p.chio = (2 * p.rh + p.rc + p.rL) / p.rh := by
    rw [chio_def, negRoot_def]; field_simp [p.rh_ne_zero, p.sum_radii_pos.ne']; ring
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((1 - χ)⁻¹ * (-1)) χ :=
    (Real.hasDerivAt_log (sub_pos.mpr hχ.2).ne').comp χ ((hasDerivAt_id χ).const_sub 1)
  rw [p.tortoiseXh_def lam]; convert hlog.const_mul _ using 1
  rw [dxh, hc, hL, ho, cosmConst_def]
  field_simp [hlam, p.rh_ne_zero, p.denom_ne_zero, p.rh_sub_rc_ne, p.rL_sub_rh_ne,
    p.two_rh_sum_pos.ne', (sub_pos.mpr hχ.2).ne']

private theorem hasDerivAt_tortoiseXc (p : SubextremalRNdS) {lam χ : ℝ} (hlam : lam ≠ 0)
    (hχ : χ ∈ Set.Ioo p.chiL 1) : HasDerivAt (p.tortoiseXc lam) (p.dxc lam χ) χ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - p.invChic * x) (-p.invChic) χ := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id χ).const_mul p.invChic).const_sub 1
  have hlog := hlin.log (p.invChic_mul_lt_one hχ.2.le).ne'
  rw [p.tortoiseXc_def lam]; convert hlog.const_mul _ using 1
  rw [dxc, cosmConst_def, invChic_def]
  field_simp [hlam, p.rh_ne_zero, p.denom_ne_zero, p.rh_sub_rc_ne, p.rL_sub_rc_ne,
    p.two_rc_sum_pos.ne', (p.rh_sub_rc_mul_pos hχ.2.le).ne']

private theorem hasDerivAt_tortoiseXL (p : SubextremalRNdS) {lam χ : ℝ} (hlam : lam ≠ 0)
    (hχ : χ ∈ Set.Ioo p.chiL 1) : HasDerivAt (p.tortoiseXL lam) (p.dxL lam χ) χ := by
  have h1 : 1 - p.chiL = (p.rL - p.rh) / p.rL := by rw [chiL_def]; field_simp [p.rL_ne_zero]
  have h2 : 1 - p.chiL * p.invChic = (p.rL - p.rc) / p.rL := by
    rw [chiL_def, invChic_def]; field_simp [p.rh_ne_zero, p.rL_ne_zero]
  have h3 : 1 - p.chiL / p.chio = (2 * p.rL + p.rh + p.rc) / p.rL := by
    rw [chiL_def, chio_def, negRoot_def]
    field_simp [p.rh_ne_zero, p.rL_ne_zero, p.sum_radii_pos.ne']; ring
  have hχL : χ - p.chiL = (p.rL * χ - p.rh) / p.rL := by
    rw [chiL_def]; field_simp [p.rL_ne_zero]
  have hlin : HasDerivAt (fun x : ℝ ↦ x - p.chiL) 1 χ := by
    simpa only [id_eq] using (hasDerivAt_id χ).sub_const p.chiL
  have hlog := hlin.log (sub_pos.mpr hχ.1).ne'
  rw [p.tortoiseXL_def lam]; convert hlog.const_mul _ using 1
  rw [dxL, h1, h2, h3, hχL, chiL_def, cosmConst_def]
  field_simp [hlam, p.rh_ne_zero, p.rL_ne_zero, p.denom_ne_zero, p.rL_sub_rh_ne,
    p.rL_sub_rc_ne, p.two_rL_sum_pos.ne', (p.rL_mul_sub_rh_pos hχ.1).ne']

private theorem hasDerivAt_tortoiseXreg (p : SubextremalRNdS) {lam χ : ℝ} (hlam : lam ≠ 0)
    (hχ : χ ∈ Set.Ioo p.chiL 1) : HasDerivAt (p.tortoiseXreg lam) (p.dxo lam χ) χ := by
  have h1 : 1 - p.chio = (2 * p.rh + p.rc + p.rL) / (p.rh + p.rc + p.rL) := by
    rw [chio_def, negRoot_def]; field_simp [p.sum_radii_pos.ne']; ring
  have h2 : 1 - p.chio * p.invChic = (2 * p.rc + p.rh + p.rL) / (p.rh + p.rc + p.rL) := by
    rw [chio_def, invChic_def, negRoot_def]; field_simp [p.rh_ne_zero, p.sum_radii_pos.ne']; ring
  have h3 : 1 - p.chio / p.chiL = (2 * p.rL + p.rh + p.rc) / (p.rh + p.rc + p.rL) := by
    rw [chio_def, chiL_def, negRoot_def]
    field_simp [p.rh_ne_zero, p.rL_ne_zero, p.sum_radii_pos.ne']; ring
  have hχo : χ - p.chio = (p.rh + (p.rh + p.rc + p.rL) * χ) / (p.rh + p.rc + p.rL) := by
    rw [chio_def, negRoot_def]; field_simp [p.sum_radii_pos.ne']; ring
  have hlin : HasDerivAt (fun x : ℝ ↦ x - p.chio) 1 χ := by
    simpa only [id_eq] using (hasDerivAt_id χ).sub_const p.chio
  have hlog := hlin.log (by linarith [lt_trans p.chiL_pos hχ.1, p.chio_neg])
  rw [p.tortoiseXreg_def lam]; convert hlog.const_mul _ using 1
  rw [dxo, h1, h2, h3, hχo, chio_def, negRoot_def, cosmConst_def]
  field_simp [hlam, p.rh_ne_zero, p.denom_ne_zero, p.sum_radii_pos.ne', p.two_rh_sum_pos.ne',
    p.two_rc_sum_pos.ne', p.two_rL_sum_pos.ne',
    (p.rh_add_sum_mul_pos (lt_trans p.chiL_pos hχ.1)).ne']

private theorem metricP_mul_dxhc (p : SubextremalRNdS) {lam χ : ℝ} (hlam : 0 < lam)
    (hχ : χ ∈ Set.Ioo p.chiL 1) :
    p.metricP lam χ * (p.dxh lam χ + p.dxc lam χ) = -(1 - p.metricGamma χ) / 2 := by
  have := p.denom_pos; have := p.rh_pos; have := sub_pos.mpr p.rc_lt_rh
  have := sub_pos.mpr p.rh_lt_rL; have := sub_pos.mpr p.rc_lt_rL
  have := p.two_rh_sum_pos; have := p.two_rc_sum_pos
  have := sub_pos.mpr hχ.2; have := p.rh_sub_rc_mul_pos hχ.2.le
  have ht1 : p.metricP lam χ * p.dxh lam χ =
      -(p.rL * χ - p.rh) * (p.rh + (p.rh + p.rc + p.rL) * χ) * (p.rh - p.rc * χ) /
        ((p.rh - p.rc) * (p.rL - p.rh) * (2 * p.rh + p.rc + p.rL)) := by
    rw [p.metricP_eq_frac, dxh, mul_neg, div_mul_div_comm, ← neg_div,
      div_eq_div_iff (by positivity) (by positivity)]; ring
  have ht2 : p.metricP lam χ * p.dxc lam χ =
      (p.rL * χ - p.rh) * (p.rh + (p.rh + p.rc + p.rL) * χ) * p.rc ^ 3 * (1 - χ) /
        (p.rh ^ 2 * (p.rh - p.rc) * (p.rL - p.rc) * (2 * p.rc + p.rh + p.rL)) := by
    rw [p.metricP_eq_frac, dxc, div_mul_div_comm,
      div_eq_div_iff (by positivity) (by positivity)]; ring
  rw [mul_add, ht1, ht2, p.one_sub_metricGamma_eq, metricGammaDenom_def,
    metricGammaSubDenom_def, metricWFactor₁_def]; dsimp only
  rw [← neg_div, div_div, div_add_div _ _ (by positivity) (by positivity),
    div_eq_div_iff (by positivity) (by positivity)]; ring

private theorem metricP_mul_dxLo (p : SubextremalRNdS) {lam χ : ℝ} (hlam : 0 < lam)
    (hχ : χ ∈ Set.Ioo p.chiL 1) :
    p.metricP lam χ * (p.dxL lam χ + p.dxo lam χ) = -(1 + p.metricGamma χ) / 2 := by
  have := p.denom_pos; have := p.rh_pos; have := sub_pos.mpr p.rc_lt_rh
  have := sub_pos.mpr p.rh_lt_rL; have := sub_pos.mpr p.rc_lt_rL
  have := p.two_rh_sum_pos; have := p.two_rc_sum_pos; have := p.two_rL_sum_pos
  have := p.rL_mul_sub_rh_pos hχ.1; have := p.rh_add_sum_mul_pos (lt_trans p.chiL_pos hχ.1)
  have ht1 : p.metricP lam χ * p.dxL lam χ =
      -(1 - χ) * (p.rh - p.rc * χ) * (p.rh + (p.rh + p.rc + p.rL) * χ) * p.rL ^ 3 /
        (p.rh ^ 2 * (p.rL - p.rh) * (p.rL - p.rc) * (2 * p.rL + p.rh + p.rc)) := by
    rw [p.metricP_eq_frac, dxL, mul_neg, div_mul_div_comm, ← neg_div,
      div_eq_div_iff (by positivity) (by positivity)]; ring
  have ht2 : p.metricP lam χ * p.dxo lam χ =
      (1 - χ) * (p.rh - p.rc * χ) * (p.rL * χ - p.rh) * (p.rh + p.rc + p.rL) ^ 3 /
        (p.rh ^ 2 * (2 * p.rh + p.rc + p.rL) * (2 * p.rc + p.rh + p.rL) *
          (2 * p.rL + p.rh + p.rc)) := by
    rw [p.metricP_eq_frac, dxo, div_mul_div_comm,
      div_eq_div_iff (by positivity) (by positivity)]; ring
  rw [mul_add, ht1, ht2, p.one_add_metricGamma_eq, metricGammaSubDenom_def,
    metricWFactor₂_def]; dsimp only
  rw [← neg_div, div_div, div_add_div _ _ (by positivity) (by positivity),
    div_eq_div_iff (by positivity) (by positivity)]; ring

theorem hasDerivAt_tortoiseX (p : SubextremalRNdS) {lam χ : ℝ} (hlam : 0 < lam)
    (hχ : χ ∈ Set.Ioo p.chiL 1) : HasDerivAt (p.tortoiseX lam) (-(p.metricP lam χ)⁻¹) χ := by
  have hsum := (((hasDerivAt_tortoiseXh p hlam.ne' hχ).fun_add
    (hasDerivAt_tortoiseXc p hlam.ne' hχ)).fun_add
    (hasDerivAt_tortoiseXL p hlam.ne' hχ)).fun_add (hasDerivAt_tortoiseXreg p hlam.ne' hχ)
  have hp : p.metricP lam χ ≠ 0 := (p.metricP_pos_on_Ioo hlam hχ).ne'
  rw [p.tortoiseX_def lam]; convert hsum using 1
  apply mul_left_cancel₀ hp; rw [mul_neg, mul_inv_cancel₀ hp]
  have heq : p.metricP lam χ * (p.dxh lam χ + p.dxc lam χ + p.dxL lam χ + p.dxo lam χ) =
      p.metricP lam χ * (p.dxh lam χ + p.dxc lam χ) +
      p.metricP lam χ * (p.dxL lam χ + p.dxo lam χ) := by ring
  linarith [p.metricP_mul_dxhc hlam hχ, p.metricP_mul_dxLo hlam hχ]

theorem hasDerivAt_heightH (p : SubextremalRNdS) {lam χ : ℝ} (hlam : 0 < lam)
    (hχ : χ ∈ Set.Ioo p.chiL 1) :
    HasDerivAt (p.heightH lam) (p.metricGamma χ / p.metricP lam χ) χ := by
  have hdiff := (((hasDerivAt_tortoiseXh p hlam.ne' hχ).fun_add
    (hasDerivAt_tortoiseXc p hlam.ne' hχ)).fun_sub
    (hasDerivAt_tortoiseXL p hlam.ne' hχ)).fun_sub (hasDerivAt_tortoiseXreg p hlam.ne' hχ)
  have hp : p.metricP lam χ ≠ 0 := (p.metricP_pos_on_Ioo hlam hχ).ne'
  rw [p.heightH_def lam]; convert hdiff using 1
  apply mul_left_cancel₀ hp; rw [mul_div_cancel₀ _ hp]
  have heq : p.metricP lam χ * (p.dxh lam χ + p.dxc lam χ - p.dxL lam χ - p.dxo lam χ) =
      p.metricP lam χ * (p.dxh lam χ + p.dxc lam χ) -
      p.metricP lam χ * (p.dxL lam χ + p.dxo lam χ) := by ring
  linarith [p.metricP_mul_dxhc hlam hχ, p.metricP_mul_dxLo hlam hχ]

private theorem metricWFactor₁_pos_at_chiL (p : SubextremalRNdS) : 0 < p.metricWFactor₁ p.chiL := by
  rw [metricWFactor₁_def, chiL_def]; dsimp only
  have hmul : p.rL * (p.rh ^ 2 * (p.rL - p.rc) * (2 * p.rc + p.rh + p.rL) *
      (p.rh - p.rc * (p.rh / p.rL)) - p.rc ^ 3 * (p.rL - p.rh) *
      (2 * p.rh + p.rc + p.rL) * (1 - p.rh / p.rL)) =
      p.rh ^ 3 * (p.rL - p.rc) ^ 2 * (2 * p.rc + p.rh + p.rL) -
      p.rc ^ 3 * (p.rL - p.rh) ^ 2 * (2 * p.rh + p.rc + p.rL) := by field_simp [p.rL_ne_zero]
  have hlin : p.rh * (2 * p.rc + p.rh + p.rL) > p.rc * (2 * p.rh + p.rc + p.rL) := by
    nlinarith [p.rc_nonneg, p.rc_lt_rh, p.rL_pos]
  have ht1 : p.rc ^ 2 ≤ p.rh ^ 2 := by nlinarith [p.rc_nonneg, p.rc_lt_rh]
  have ht2 : (p.rL - p.rh) ^ 2 ≤ (p.rL - p.rc) ^ 2 := by nlinarith [p.rc_lt_rh, p.rh_lt_rL]
  have hprod1 := mul_le_mul ht1 ht2 (sq_nonneg _) (sq_nonneg _)
  have hnonneg_c : 0 ≤ p.rc * (2 * p.rh + p.rc + p.rL) := by
    have := p.rc_nonneg; have := p.two_rh_sum_pos; positivity
  have hpos_m : 0 < p.rh ^ 2 * (p.rL - p.rc) ^ 2 := by
    have := p.rh_pos; have := sub_pos.mpr p.rc_lt_rL; positivity
  exact pos_of_mul_pos_right (by rw [hmul]; nlinarith) p.rL_pos.le

private theorem metricWFactor₁_pos_on_Icc (p : SubextremalRNdS) {χ : ℝ}
    (hχ : χ ∈ Set.Icc p.chiL 1) : 0 < p.metricWFactor₁ χ := by
  have h0 := p.metricWFactor₁_pos_at_chiL
  have h1 : 0 < p.metricWFactor₁ 1 := by
    rw [metricWFactor₁_def]; dsimp only
    have := p.rh_pos; have := sub_pos.mpr p.rc_lt_rL; have := sub_pos.mpr p.rc_lt_rh
    have := p.two_rc_sum_pos
    have heq : p.rh ^ 2 * (p.rL - p.rc) * (2 * p.rc + p.rh + p.rL) * (p.rh - p.rc * 1) -
        p.rc ^ 3 * (p.rL - p.rh) * (2 * p.rh + p.rc + p.rL) * (1 - 1) =
        p.rh ^ 2 * (p.rL - p.rc) * (2 * p.rc + p.rh + p.rL) * (p.rh - p.rc) := by ring
    rw [heq]; positivity
  by_cases hχ1 : χ = 1
  · rwa [hχ1]
  · have hlt : 0 < 1 - χ := sub_pos.mpr (lt_of_le_of_ne hχ.2 hχ1)
    have hle2 : 0 ≤ χ - p.chiL := sub_nonneg.mpr hχ.1
    have haff : (1 - p.chiL) * p.metricWFactor₁ χ =
        (1 - χ) * p.metricWFactor₁ p.chiL + (χ - p.chiL) * p.metricWFactor₁ 1 := by
      rw [metricWFactor₁_def]; dsimp only; ring
    exact pos_of_mul_pos_right (by rw [haff]; nlinarith) (sub_pos.mpr p.chiL_lt_one).le

private theorem metricWFactor₂_pos_on_Icc (p : SubextremalRNdS) {χ : ℝ}
    (hχ : χ ∈ Set.Icc p.chiL 1) : 0 < p.metricWFactor₂ χ := by
  have hatL : 0 < p.metricWFactor₂ p.chiL := by
    rw [metricWFactor₂_def, chiL_def]; dsimp only
    have heq : p.rL * (p.rh * (p.rL ^ 4 + 2 * (p.rh + p.rc) * p.rL ^ 3 -
        (p.rh + p.rc) ^ 3 * p.rL + p.rh * p.rc * (p.rL ^ 2 + p.rL * (p.rh + p.rc) +
        (p.rh + p.rc) ^ 2)) + (p.rh + p.rc + p.rL) * p.rL * (p.rh + p.rc) *
        (p.rL * (p.rh + p.rc + p.rL) - p.rh * p.rc) * (p.rh / p.rL)) =
        p.rL * (p.rh * p.rL ^ 2 * (2 * p.rh + p.rc + p.rL) * (2 * p.rc + p.rh + p.rL)) := by
      field_simp [p.rL_ne_zero]; ring
    have := p.rh_pos; have := p.rL_pos; have := p.two_rh_sum_pos; have := p.two_rc_sum_pos
    exact pos_of_mul_pos_right (by rw [heq]; positivity) p.rL_pos.le
  have h1 : 0 < p.rL * (p.rh + p.rc + p.rL) - p.rh * p.rc := by
    nlinarith [p.rc_nonneg, p.rc_lt_rh, p.rh_lt_rL, p.rL_pos]
  have hslope : 0 ≤ (p.rh + p.rc + p.rL) * p.rL * (p.rh + p.rc) *
      (p.rL * (p.rh + p.rc + p.rL) - p.rh * p.rc) := by
    have := p.rc_nonneg; have := p.rh_pos; have := p.rL_pos; positivity
  have hdiff : p.metricWFactor₂ χ - p.metricWFactor₂ p.chiL = (p.rh + p.rc + p.rL) * p.rL *
      (p.rh + p.rc) * (p.rL * (p.rh + p.rc + p.rL) - p.rh * p.rc) * (χ - p.chiL) := by
    rw [metricWFactor₂_def]; dsimp only; ring
  have hle : 0 ≤ χ - p.chiL := sub_nonneg.mpr hχ.1; nlinarith

theorem metricW_pos_on_Icc (p : SubextremalRNdS) {lam χ : ℝ} (hlam : 0 < lam)
    (hχ : χ ∈ Set.Icc p.chiL 1) : 0 < p.metricW lam χ := by
  rw [metricW_apply]
  have := p.metricWFactor₁_pos_on_Icc hχ; have := p.metricWFactor₂_pos_on_Icc hχ
  have := p.metricWDenom_pos hlam; have := p.denom_pos; positivity

theorem abs_metricGamma_lt_one_on_Ioo (p : SubextremalRNdS) {χ : ℝ} (hχ : χ ∈ Set.Ioo p.chiL 1) :
    |p.metricGamma χ| < 1 := by
  have hp := p.metricP_pos_on_Ioo one_pos hχ
  have hw := p.metricW_pos_on_Icc one_pos ⟨hχ.1.le, hχ.2.le⟩
  exact abs_lt_of_sq_lt_sq (by nlinarith [p.one_sub_metricGamma_sq_eq one_ne_zero χ]) zero_le_one

theorem abs_metricGamma_le_one_on_Icc (p : SubextremalRNdS) {χ : ℝ} (hχ : χ ∈ Set.Icc p.chiL 1) :
    |p.metricGamma χ| ≤ 1 := by
  have hp := p.metricP_nonneg_on_Icc zero_le_one hχ
  have hw := p.metricW_pos_on_Icc one_pos hχ
  exact abs_le_of_sq_le_sq (by nlinarith [p.one_sub_metricGamma_sq_eq one_ne_zero χ]) zero_le_one

theorem hasDerivAt_tortoiseRStar (p : SubextremalRNdS) {lam r : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo p.rh p.rL) :
    HasDerivAt (fun x ↦ lam * p.tortoiseX lam (p.rh / x)) (p.redshift r)⁻¹ r := by
  have hr_pos : 0 < r := lt_trans p.rh_pos hr.1
  have hχ : p.rh / r ∈ Set.Ioo p.chiL 1 := by
    refine ⟨?_, (div_lt_one hr_pos).mpr hr.1⟩
    rw [chiL_def]
    exact div_lt_div_of_pos_left p.rh_pos hr_pos hr.2
  have hdiv : HasDerivAt (fun x : ℝ ↦ p.rh / x) (p.rh * (-(r ^ 2)⁻¹)) r := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hr_pos.ne').const_mul p.rh
  have hx := (p.hasDerivAt_tortoiseX hlam hχ).comp r hdiv
  have hcomp : HasDerivAt (fun x ↦ lam * p.tortoiseX lam (p.rh / x))
      (lam * (-(p.metricP lam (p.rh / r))⁻¹ * (p.rh * -(r ^ 2)⁻¹))) r := by
    simpa only [Function.comp_def] using hx.const_mul lam
  have hp_eq : p.metricP lam (p.rh / r) = lam * (p.rh / r) ^ 2 * p.redshift r / p.rh := by
    rw [p.metricP_eq_redshift lam (div_ne_zero p.rh_ne_zero hr_pos.ne'),
      div_div_eq_mul_div, mul_div_cancel_left₀ _ p.rh_ne_zero]
  have hf_pos : 0 < p.redshift r := p.redshift_pos_on_Ioo hr
  refine hcomp.congr_deriv ?_
  rw [hp_eq]
  field_simp [hlam.ne', p.rh_ne_zero, hr_pos.ne', hf_pos.ne']

theorem metricW_eq_div_metricP (p : SubextremalRNdS) {lam χ : ℝ} (hlam : 0 < lam)
    (hχ : χ ∈ Set.Ioo p.chiL 1) :
    p.metricW lam χ = (1 - (p.metricGamma χ) ^ 2) / p.metricP lam χ := by
  rw [p.one_sub_metricGamma_sq_eq hlam.ne' χ,
    mul_div_cancel_left₀ _ (p.metricP_pos_on_Ioo hlam hχ).ne']

theorem contDiff_metricP (p : SubextremalRNdS) (lam : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (p.metricP lam) := by
  rw [metricP_def]; fun_prop

private lemma contDiff_metricWFactor₁ (p : SubextremalRNdS) (k : WithTop ℕ∞) :
    ContDiff ℝ k p.metricWFactor₁ := by
  rw [metricWFactor₁_def]; fun_prop

private lemma contDiff_metricWFactor₂ (p : SubextremalRNdS) (k : WithTop ℕ∞) :
    ContDiff ℝ k p.metricWFactor₂ := by
  rw [metricWFactor₂_def]; fun_prop

theorem contDiff_metricGamma (p : SubextremalRNdS) (k : WithTop ℕ∞) :
    ContDiff ℝ k p.metricGamma := by
  rw [metricGamma_def]
  have := p.contDiff_metricWFactor₁ k
  fun_prop

theorem contDiff_metricW (p : SubextremalRNdS) (lam : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (p.metricW lam) := by
  rw [metricW_def]
  have := p.contDiff_metricWFactor₁ k
  have := p.contDiff_metricWFactor₂ k
  fun_prop

end SubextremalRNdS

/-! ## Non-`λ` Rescaling Discrepancy Check -/

/-- When `λ ≠ r_h` (here `p = sdsSample` with `r_h = 1`, `λ = 2`, `χ = 1/2`), the formula for
`p(χ)` omitting the `λ / r_h` factor (`r_h^2 Λ / 3 ...`) differs from `-1 / x'(χ)`. -/
theorem metricP_no_lam_false :
    let p := sdsSample
    let pNoLam : ℝ := (p.rh ^ 2 * p.cosmConst / 3) * (1 - (1 / 2 : ℝ)) *
      (1 - p.invChic * (1 / 2)) * ((1 / 2) / p.chiL - 1) * (1 - (1 / 2) / p.chio)
    pNoLam ≠ -(deriv (p.tortoiseX 2) (1 / 2))⁻¹ := by
  intro p pNoLam
  have hχ : (1 / 2 : ℝ) ∈ Set.Ioo p.chiL 1 := by
    rw [SubextremalRNdS.chiL_def]
    simp only [p, sdsSample_rh, sdsSample_rL]
    constructor <;> norm_num
  rw [(p.hasDerivAt_tortoiseX (by norm_num) hχ).deriv, inv_neg, neg_neg, inv_inv]
  have hp2 : p.metricP 2 (1 / 2) = 26 / 111 := by
    rw [SubextremalRNdS.metricP_apply, SubextremalRNdS.cosmConst_def, SubextremalRNdS.denom_def,
      SubextremalRNdS.chiL_def, SubextremalRNdS.invChic_def, SubextremalRNdS.chio_def,
      SubextremalRNdS.negRoot_def]
    simp only [p, sdsSample_rc, sdsSample_rh, sdsSample_rL]; norm_num
  have hno : pNoLam = 13 / 111 := by
    dsimp [pNoLam]
    rw [SubextremalRNdS.cosmConst_def, SubextremalRNdS.denom_def, SubextremalRNdS.chiL_def,
      SubextremalRNdS.invChic_def, SubextremalRNdS.chio_def, SubextremalRNdS.negRoot_def]
    simp only [p, sdsSample_rc, sdsSample_rh, sdsSample_rL]; norm_num
  rw [hp2, hno]; norm_num

end Papers.arxiv_2312_11630
