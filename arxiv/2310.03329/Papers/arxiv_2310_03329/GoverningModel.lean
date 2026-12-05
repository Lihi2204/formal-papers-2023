module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prasanta Chatterjee, Uday Narayan Ghosh,
   Snehalata Nasipuri, M. Ruhul Amin, "Nonextensive Effect on the Lump Soliton Structures in
   Dusty Plasma", arXiv:2310.03329 (v1), https://arxiv.org/abs/2310.03329. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Dusty Plasma Governing Equations, Dimensionless Normalization, and Tsallis Electron Density

This module formalizes Sections 2 and 3 (Eqs. (2.1)–(2.5), Eqs. (3.1)–(3.3)) of
Chatterjee, Ghosh, Nasipuri, and Amin (`arXiv:2310.03329v1`): the dimensional collisionless
magnetized dusty-plasma hydrodynamic equations, the dimensionless rescaling by the ion
gyrofrequency `Ω` and ion-acoustic speed `c_s`, the normalized governing PDE system, and the
cubic Taylor expansion of the Tsallis `q`-nonextensive electron number density around `ϕ = 0`.

## Main declarations

- `Papers.«arxiv-2310.03329».PlasmaConstants`: dimensional plasma constants (`e`, `m_i`, `B_0`, `c`,
  `T_e`, `n_e0`, `n_i0`, `z_d`, `n_d0`) with derived Debye length `λ_e`, ion-acoustic velocity
  `c_s`, ion gyrofrequency `Ω`, ion gyroradius `r_g`, and dimensionless ratios `β`, `δ₁`, `δ₂`.
- `Papers.«arxiv-2310.03329».NormalizedPlasmaParams`: dimensionless parameters `(q, β, δ₁, δ₂)`
  with `q > -1`, `β > 0`, `δ₁ > 0`, `δ₂ ≥ 0`, and equilibrium charge neutrality `1 + δ₂ = δ₁`.
- `Papers.«arxiv-2310.03329».tsallisElectronDensity`, `Papers.«arxiv-2310.03329».tsallisCoeffA1`,
  `Papers.«arxiv-2310.03329».tsallisCoeffB1`, `Papers.«arxiv-2310.03329».tsallisCoeffC1`,
  `Papers.«arxiv-2310.03329».tsallisTaylor3`: Tsallis `q`-nonextensive electron density (Eq. (2.4))
  and its expansion coefficients `a₁, b₁, c₁` (Eq. (2.5)).
- `Papers.«arxiv-2310.03329».tsallisElectronDensity_taylor3`: third-order Taylor remainder estimate
  `n_e(q, ϕ) - (1 + a₁ ϕ + b₁ ϕ² + c₁ ϕ³) = O(ϕ⁴)` as `ϕ → 0` for `q ≠ 1`.
- `Papers.«arxiv-2310.03329».dimensional_to_normalized_system`: exact equivalence between the
  dimensional hydrodynamic equations (Eqs. (2.1)–(2.3)) and the normalized equations
  (Eqs. (3.1)–(3.3)) under `t = Ω T`, `∇ = (c_s / Ω) ∇'`, `v = v_i / c_s`, `n = n_i / n_i0`,
  `ϕ = e ψ / T_e`.

## Source correspondence

- `ruhul-amin-3-10-23.tex`:
  - Eqs. (2.1)–(2.3), lines 84–90: dimensional continuity, momentum, and Poisson
    equations (`dimensionalContinuityResidual`, `dimensionalMomentumResidual`,
    `dimensionalPoissonResidual`).
  - Line 94 & line 105: dimensionless variables and plasma scales (`PlasmaConstants`).
  - Eqs. (2.4)–(2.5), lines 98–104: Tsallis `q`-nonextensive electron density and
    cubic expansion (`tsallisElectronDensity`, `tsallisElectronDensity_taylor3`).
  - Eqs. (3.1)–(3.3), lines 109–117: normalized governing equations and equivalence
    (`normalizedContinuityResidual`, `normalizedMomentumResidual`, `normalizedPoissonResidual`,
    `dimensional_to_normalized_system`).
-/

public section

namespace Papers.arxiv_2310_03329

/-! ### Dimensional Plasma Scales and Dimensionless Parameters -/

/-- Dimensional physical constants for a collisionless magnetized dusty plasma composed of
singly charged ions, negatively charged dust grains, and nonextensive electrons. -/
@[ext]
structure PlasmaConstants where
  /-- Elementary charge `e > 0`. -/
  e : ℝ
  /-- Ion mass `m_i > 0`. -/
  m_i : ℝ
  /-- Ambient magnetic field magnitude `B_0 > 0` along `e_z`. -/
  B_0 : ℝ
  /-- Speed of light `c > 0`. -/
  c : ℝ
  /-- Electron temperature `T_e > 0` (in energy units). -/
  T_e : ℝ
  /-- Unperturbed electron number density `n_e0 > 0`. -/
  n_e0 : ℝ
  /-- Unperturbed ion number density `n_i0 > 0`. -/
  n_i0 : ℝ
  /-- Dust charge number `z_d ≥ 0`. -/
  z_d : ℝ
  /-- Equilibrium dust number density `n_d0 ≥ 0`. -/
  n_d0 : ℝ
  he : 0 < e
  hm_i : 0 < m_i
  hB_0 : 0 < B_0
  hc : 0 < c
  hT_e : 0 < T_e
  hn_e0 : 0 < n_e0
  hn_i0 : 0 < n_i0
  hz_d : 0 ≤ z_d
  hn_d0 : 0 ≤ n_d0
  /-- Equilibrium quasi-neutrality `n_i0 = n_e0 + z_d n_d0`. -/
  quasiNeutral : n_i0 = n_e0 + z_d * n_d0

namespace PlasmaConstants

/-- Electron Debye length `λ_e = (T_e / (4 π n_e0 e²))^(1/2)`. -/
noncomputable def debyeLength (P : PlasmaConstants) : ℝ :=
  Real.sqrt (P.T_e / (4 * Real.pi * P.n_e0 * P.e ^ 2))

/-- Ion-acoustic velocity `c_s = (T_e / m_i)^(1/2)`. -/
noncomputable def ionAcousticSpeed (P : PlasmaConstants) : ℝ :=
  Real.sqrt (P.T_e / P.m_i)

/-- Ion gyrofrequency `Ω = e B_0 / (m_i c)`. -/
noncomputable def ionGyrofreq (P : PlasmaConstants) : ℝ :=
  P.e * P.B_0 / (P.m_i * P.c)

/-- Ion gyroradius `r_g = c_s / Ω`. -/
noncomputable def ionGyroradius (P : PlasmaConstants) : ℝ :=
  P.ionAcousticSpeed / P.ionGyrofreq

/-- Ratio of equilibrium ion density to electron density `δ₁ = n_i0 / n_e0`. -/
noncomputable def delta1 (P : PlasmaConstants) : ℝ := P.n_i0 / P.n_e0

/-- Ratio of equilibrium dust charge density to electron density `δ₂ = z_d n_d0 / n_e0`. -/
noncomputable def delta2 (P : PlasmaConstants) : ℝ := P.z_d * P.n_d0 / P.n_e0

/-- Magnetization-to-Debye coupling parameter `β = (r_g / λ_e)² = 4 π n_e0 e² r_g² / T_e`. -/
noncomputable def beta (P : PlasmaConstants) : ℝ :=
  4 * Real.pi * P.n_e0 * P.e ^ 2 * P.ionGyroradius ^ 2 / P.T_e

theorem ionAcousticSpeed_pos (P : PlasmaConstants) : 0 < P.ionAcousticSpeed :=
  Real.sqrt_pos.mpr (div_pos P.hT_e P.hm_i)

theorem ionGyrofreq_pos (P : PlasmaConstants) : 0 < P.ionGyrofreq :=
  div_pos (mul_pos P.he P.hB_0) (mul_pos P.hm_i P.hc)

theorem ionGyroradius_pos (P : PlasmaConstants) : 0 < P.ionGyroradius :=
  div_pos P.ionAcousticSpeed_pos P.ionGyrofreq_pos

private lemma four_pi_ne0_e_sq_pos (P : PlasmaConstants) :
    0 < 4 * Real.pi * P.n_e0 * P.e ^ 2 :=
  mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) P.hn_e0) (sq_pos_of_pos P.he)

theorem debyeLength_pos (P : PlasmaConstants) : 0 < P.debyeLength :=
  Real.sqrt_pos.mpr (div_pos P.hT_e P.four_pi_ne0_e_sq_pos)

theorem beta_pos (P : PlasmaConstants) : 0 < P.beta :=
  div_pos (mul_pos P.four_pi_ne0_e_sq_pos (sq_pos_of_pos P.ionGyroradius_pos)) P.hT_e

theorem beta_eq_ratio_sq (P : PlasmaConstants) :
    P.beta = (P.ionGyroradius / P.debyeLength) ^ 2 := by
  unfold beta debyeLength
  have hden : 0 < 4 * Real.pi * P.n_e0 * P.e ^ 2 := P.four_pi_ne0_e_sq_pos
  rw [div_pow, Real.sq_sqrt (div_nonneg P.hT_e.le hden.le)]
  field_simp

theorem delta1_pos (P : PlasmaConstants) : 0 < P.delta1 :=
  div_pos P.hn_i0 P.hn_e0

theorem delta2_nonneg (P : PlasmaConstants) : 0 ≤ P.delta2 :=
  div_nonneg (mul_nonneg P.hz_d P.hn_d0) P.hn_e0.le

theorem one_add_delta2_eq_delta1 (P : PlasmaConstants) : 1 + P.delta2 = P.delta1 := by
  unfold delta1 delta2
  have hn : P.n_e0 ≠ 0 := P.hn_e0.ne'
  rw [P.quasiNeutral]
  field_simp

end PlasmaConstants

/-- Dimensionless parameters `(q, β, δ₁, δ₂)` governing the normalized dusty-plasma system
(Eqs. (3.1)–(3.3)). -/
@[ext]
structure NormalizedPlasmaParams where
  /-- Entropic nonextensivity index `q > -1`. -/
  q : ℝ
  /-- Coupling parameter `β > 0`. -/
  β : ℝ
  /-- Equilibrium ion-to-electron density ratio `δ₁ > 0`. -/
  δ₁ : ℝ
  /-- Equilibrium dust-to-electron charge density ratio `δ₂ ≥ 0`. -/
  δ₂ : ℝ
  hq : -1 < q
  hβ : 0 < β
  hδ₁ : 0 < δ₁
  hδ₂ : 0 ≤ δ₂
  /-- Equilibrium charge neutrality `1 + δ₂ = δ₁`. -/
  neutrality : 1 + δ₂ = δ₁

/-- Extract dimensionless parameters from dimensional `PlasmaConstants` and entropic index
`q > -1`. -/
noncomputable def PlasmaConstants.toNormalized (P : PlasmaConstants) (q : ℝ) (hq : -1 < q) :
    NormalizedPlasmaParams where
  q := q
  β := P.beta
  δ₁ := P.delta1
  δ₂ := P.delta2
  hq := hq
  hβ := P.beta_pos
  hδ₁ := P.delta1_pos
  hδ₂ := P.delta2_nonneg
  neutrality := P.one_add_delta2_eq_delta1

/-! ### Tsallis `q`-Nonextensive Electron Density and Cubic Taylor Expansion -/

/-- Normalized Tsallis `q`-nonextensive electron number density
`n_e(q, ϕ) = [1 + (q - 1) ϕ]^((q + 1) / (2 (q - 1)))` (Eq. (2.4)). -/
noncomputable def tsallisElectronDensity (q φ : ℝ) : ℝ :=
  (1 + (q - 1) * φ) ^ ((q + 1) / (2 * (q - 1)))

/-- First expansion coefficient `a₁ = (q + 1) / 2` in Eq. (2.5). -/
noncomputable def tsallisCoeffA1 (q : ℝ) : ℝ := (q + 1) / 2

/-- Second expansion coefficient `b₁ = (q + 1)(3 - q) / 8` in Eq. (2.5). -/
noncomputable def tsallisCoeffB1 (q : ℝ) : ℝ := (q + 1) * (3 - q) / 8

/-- Third expansion coefficient `c₁ = (q + 1)(3 - q)(5 - 3q) / 48` in Eq. (2.5). -/
noncomputable def tsallisCoeffC1 (q : ℝ) : ℝ := (q + 1) * (3 - q) * (5 - 3 * q) / 48

/-- Third-order Maclaurin polynomial `1 + a₁ ϕ + b₁ ϕ² + c₁ ϕ³` (Eq. (2.5)). -/
noncomputable def tsallisTaylor3 (q φ : ℝ) : ℝ :=
  1 + tsallisCoeffA1 q * φ + tsallisCoeffB1 q * φ ^ 2 + tsallisCoeffC1 q * φ ^ 3

theorem tsallisCoeffA1_pos {q : ℝ} (hq : -1 < q) : 0 < tsallisCoeffA1 q := by
  unfold tsallisCoeffA1
  linarith

@[simp] theorem tsallisElectronDensity_zero (q : ℝ) : tsallisElectronDensity q 0 = 1 := by
  simp [tsallisElectronDensity]

/-- First derivative of `tsallisElectronDensity q` at `ϕ = 0` equals `a₁ = (q + 1) / 2` for
`q ≠ 1`. -/
theorem hasDerivAt_tsallisElectronDensity_zero {q : ℝ} (hq : q ≠ 1) :
    HasDerivAt (tsallisElectronDensity q) (tsallisCoeffA1 q) 0 := by
  let p : ℝ := (q + 1) / (2 * (q - 1))
  have hbase : HasDerivAt (fun φ : ℝ ↦ 1 + (q - 1) * φ) (q - 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (q - 1)).const_add 1
  have h0 : 1 + (q - 1) * (0 : ℝ) ≠ 0 := by norm_num
  have hrpow := hbase.rpow_const (p := p) (Or.inl h0)
  have hval : (q - 1) * p * (1 + (q - 1) * 0) ^ (p - 1) = tsallisCoeffA1 q := by
    have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
    simp only [mul_zero, add_zero, Real.one_rpow, mul_one, p, tsallisCoeffA1]
    field_simp
  rwa [hval] at hrpow

private lemma tsallis_deriv_formula {q φ : ℝ} (hq : q ≠ 1) (hpos : 0 < 1 + (q - 1) * φ) :
    HasDerivAt (tsallisElectronDensity q)
      (tsallisCoeffA1 q * (1 + (q - 1) * φ) ^ ((q + 1) / (2 * (q - 1)) - 1)) φ := by
  let p : ℝ := (q + 1) / (2 * (q - 1))
  have hbase : HasDerivAt (fun x : ℝ ↦ 1 + (q - 1) * x) (q - 1) φ := by
    simpa using ((hasDerivAt_id φ).const_mul (q - 1)).const_add 1
  have hrpow := hbase.rpow_const (p := p) (Or.inl hpos.ne')
  have hval : (q - 1) * p * (1 + (q - 1) * φ) ^ (p - 1) =
      tsallisCoeffA1 q * (1 + (q - 1) * φ) ^ (p - 1) := by
    have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
    simp only [p, tsallisCoeffA1]
    field_simp
  rwa [hval] at hrpow

private lemma tsallis_snd_deriv_formula {q φ : ℝ} (hq : q ≠ 1) (hpos : 0 < 1 + (q - 1) * φ) :
    HasDerivAt (fun x ↦ tsallisCoeffA1 q * (1 + (q - 1) * x) ^ ((q + 1) / (2 * (q - 1)) - 1))
      (2 * tsallisCoeffB1 q * (1 + (q - 1) * φ) ^ ((q + 1) / (2 * (q - 1)) - 2)) φ := by
  let p1 : ℝ := (q + 1) / (2 * (q - 1)) - 1
  have hbase : HasDerivAt (fun x : ℝ ↦ 1 + (q - 1) * x) (q - 1) φ := by
    simpa using ((hasDerivAt_id φ).const_mul (q - 1)).const_add 1
  have hrpow := hbase.rpow_const (p := p1) (Or.inl hpos.ne')
  have hd := hrpow.const_mul (tsallisCoeffA1 q)
  have hval : tsallisCoeffA1 q * ((q - 1) * p1 * (1 + (q - 1) * φ) ^ (p1 - 1)) =
      2 * tsallisCoeffB1 q * (1 + (q - 1) * φ) ^ ((q + 1) / (2 * (q - 1)) - 2) := by
    have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
    have hexp : p1 - 1 = (q + 1) / (2 * (q - 1)) - 2 := by
      simp only [p1]
      ring
    rw [hexp]
    simp only [p1, tsallisCoeffA1, tsallisCoeffB1]
    field_simp
    ring
  rwa [hval] at hd

private lemma tsallis_trd_deriv_formula {q φ : ℝ} (hq : q ≠ 1) (hpos : 0 < 1 + (q - 1) * φ) :
    HasDerivAt (fun x ↦ 2 * tsallisCoeffB1 q * (1 + (q - 1) * x) ^ ((q + 1) / (2 * (q - 1)) - 2))
      (6 * tsallisCoeffC1 q * (1 + (q - 1) * φ) ^ ((q + 1) / (2 * (q - 1)) - 3)) φ := by
  let p2 : ℝ := (q + 1) / (2 * (q - 1)) - 2
  have hbase : HasDerivAt (fun x : ℝ ↦ 1 + (q - 1) * x) (q - 1) φ := by
    simpa using ((hasDerivAt_id φ).const_mul (q - 1)).const_add 1
  have hrpow := hbase.rpow_const (p := p2) (Or.inl hpos.ne')
  have hd := hrpow.const_mul (2 * tsallisCoeffB1 q)
  have hval : 2 * tsallisCoeffB1 q * ((q - 1) * p2 * (1 + (q - 1) * φ) ^ (p2 - 1)) =
      6 * tsallisCoeffC1 q * (1 + (q - 1) * φ) ^ ((q + 1) / (2 * (q - 1)) - 3) := by
    have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
    have hexp : p2 - 1 = (q + 1) / (2 * (q - 1)) - 3 := by
      simp only [p2]
      ring
    rw [hexp]
    simp only [p2, tsallisCoeffB1, tsallisCoeffC1]
    field_simp
    ring
  rwa [hval] at hd

/-- Third-order Maclaurin expansion (Eq. (2.5)) of the Tsallis electron density (Eq. (2.4)):
for every `q ≠ 1`, `n_e(q, ϕ) - (1 + a₁ ϕ + b₁ ϕ² + c₁ ϕ³) = O(ϕ⁴)` as `ϕ → 0`. -/
theorem tsallisElectronDensity_taylor3 {q : ℝ} (hq : q ≠ 1) :
    Asymptotics.IsBigO (nhds (0 : ℝ))
      (fun φ ↦ tsallisElectronDensity q φ - tsallisTaylor3 q φ)
      (fun φ ↦ φ ^ 4) := by
  let p : ℝ := (q + 1) / (2 * (q - 1))
  let r : ℝ := 1 / (2 * |q - 1|)
  have hq1_pos : 0 < |q - 1| := abs_pos.mpr (sub_ne_zero.mpr hq)
  have hr_pos : 0 < r := div_pos zero_lt_one (by positivity)
  have hpos_ball : ∀ x ∈ Metric.ball (0 : ℝ) r, 0 < 1 + (q - 1) * x := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    have hmul : |(q - 1) * x| < 1 / 2 := by
      rw [abs_mul]
      calc |q - 1| * |x| < |q - 1| * r := mul_lt_mul_of_pos_left hx hq1_pos
        _ = 1 / 2 := by
            simp only [r]
            field_simp
    linarith [(abs_lt.mp hmul).1]
  have hcd : ContDiffOn ℝ 4 (tsallisElectronDensity q) (Metric.ball (0 : ℝ) r) := by
    intro x hx
    have h1 : ContDiffAt ℝ 4 (fun y : ℝ ↦ y ^ p) (1 + (q - 1) * x) :=
      Real.contDiffAt_rpow_const_of_ne (hpos_ball x hx).ne'
    have h2 : ContDiffAt ℝ 4 (fun z : ℝ ↦ 1 + (q - 1) * z) x :=
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt
    exact (h1.comp x h2).contDiffWithinAt
  have hcd_at : ContDiffAt ℝ 4 (tsallisElectronDensity q) 0 :=
    hcd.contDiffAt (Metric.ball_mem_nhds 0 hr_pos)
  have h0_pos : (0 : ℝ) < 1 + (q - 1) * 0 := by norm_num
  have hderiv1 : deriv (tsallisElectronDensity q) 0 = tsallisCoeffA1 q :=
    (hasDerivAt_tsallisElectronDensity_zero hq).deriv
  have hderiv2 : iteratedDeriv 2 (tsallisElectronDensity q) 0 = 2 * tsallisCoeffB1 q := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hcongr : deriv (tsallisElectronDensity q) =ᶠ[nhds 0]
        fun x ↦ tsallisCoeffA1 q * (1 + (q - 1) * x) ^ ((q + 1) / (2 * (q - 1)) - 1) := by
      filter_upwards [Metric.ball_mem_nhds 0 hr_pos] with x hx
      exact (tsallis_deriv_formula hq (hpos_ball x hx)).deriv
    rw [hcongr.deriv_eq]
    simpa using (tsallis_snd_deriv_formula hq h0_pos).deriv
  have hderiv3 : iteratedDeriv 3 (tsallisElectronDensity q) 0 = 6 * tsallisCoeffC1 q := by
    rw [iteratedDeriv_succ]
    have hcongr2 : iteratedDeriv 2 (tsallisElectronDensity q) =ᶠ[nhds 0]
        fun x ↦ 2 * tsallisCoeffB1 q * (1 + (q - 1) * x) ^ ((q + 1) / (2 * (q - 1)) - 2) := by
      have hcongr1 : deriv (tsallisElectronDensity q) =ᶠ[nhds 0]
          fun x ↦ tsallisCoeffA1 q * (1 + (q - 1) * x) ^ ((q + 1) / (2 * (q - 1)) - 1) := by
        filter_upwards [Metric.ball_mem_nhds 0 hr_pos] with x hx
        exact (tsallis_deriv_formula hq (hpos_ball x hx)).deriv
      filter_upwards [hcongr1.eventuallyEq_nhds, Metric.ball_mem_nhds 0 hr_pos] with x hx1 hx
      rw [iteratedDeriv_succ, iteratedDeriv_one, hx1.deriv_eq]
      exact (tsallis_snd_deriv_formula hq (hpos_ball x hx)).deriv
    rw [hcongr2.deriv_eq]
    simpa using (tsallis_trd_deriv_formula hq h0_pos).deriv
  have hr2_pos : 0 < r / 2 := half_pos hr_pos
  have hsub_pos : Set.Icc (0 : ℝ) (r / 2) ⊆ Metric.ball 0 r := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx.1]
    linarith [hx.2]
  have hud_pos : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) (r / 2)) := uniqueDiffOn_Icc hr2_pos
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (r / 2) := Set.left_mem_Icc.mpr hr2_pos.le
  have htaylor_pos : ∀ φ : ℝ,
      taylorWithinEval (tsallisElectronDensity q) 3 (Set.Icc 0 (r / 2)) 0 φ =
        tsallisTaylor3 q φ := by
    intro φ
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      smul_eq_mul, sub_zero]
    rw [iteratedDerivWithin_zero,
      iteratedDerivWithin_eq_iteratedDeriv hud_pos (hcd_at.of_le (by norm_num)) h0_mem,
      iteratedDerivWithin_eq_iteratedDeriv hud_pos (hcd_at.of_le (by norm_num)) h0_mem,
      iteratedDerivWithin_eq_iteratedDeriv hud_pos (hcd_at.of_le (by norm_num)) h0_mem,
      iteratedDeriv_one, hderiv1, hderiv2, hderiv3, tsallisElectronDensity_zero]
    simp only [Nat.factorial, Nat.cast_one, pow_zero, pow_one, tsallisTaylor3]
    ring
  obtain ⟨C₁, hC₁⟩ :=
    exists_taylor_mean_remainder_bound (n := 3) (hcd.mono hsub_pos)
  have hcd_neg_ball : ContDiffOn ℝ 4 (fun t ↦ tsallisElectronDensity q (-t))
      (Metric.ball (0 : ℝ) r) := by
    refine (hcd.comp (contDiff_neg.contDiffOn) ?_).of_le le_rfl
    intro t ht
    simpa [Metric.mem_ball, dist_zero_right] using ht
  have hcd_neg_at : ContDiffAt ℝ 4 (fun t : ℝ ↦ tsallisElectronDensity q (-t)) 0 :=
    hcd_neg_ball.contDiffAt (Metric.ball_mem_nhds 0 hr_pos)
  have hneg_d0 : tsallisElectronDensity q (-0) = 1 := by simp
  have hneg_deriv_ball : ∀ t ∈ Metric.ball (0 : ℝ) r,
      deriv (fun s ↦ tsallisElectronDensity q (-s)) t =
        -(tsallisCoeffA1 q * (1 + (q - 1) * (-t)) ^ ((q + 1) / (2 * (q - 1)) - 1)) := by
    intro t ht
    have hball : -t ∈ Metric.ball (0 : ℝ) r := by
      simpa [Metric.mem_ball, dist_zero_right] using ht
    have hd : HasDerivAt ((tsallisElectronDensity q) ∘ Neg.neg)
        (tsallisCoeffA1 q * (1 + (q - 1) * (-t)) ^ ((q + 1) / (2 * (q - 1)) - 1) * (-1)) t :=
      (tsallis_deriv_formula hq (hpos_ball (-t) hball)).comp t (hasDerivAt_neg t)
    change deriv ((tsallisElectronDensity q) ∘ Neg.neg) t = _
    rw [hd.deriv]
    ring
  have hneg_d1 : deriv (fun t ↦ tsallisElectronDensity q (-t)) 0 = -tsallisCoeffA1 q := by
    rw [hneg_deriv_ball 0 (Metric.mem_ball_self hr_pos)]
    simp
  have hneg_d2_ball : ∀ t ∈ Metric.ball (0 : ℝ) r,
      iteratedDeriv 2 (fun s ↦ tsallisElectronDensity q (-s)) t =
        2 * tsallisCoeffB1 q * (1 + (q - 1) * (-t)) ^ ((q + 1) / (2 * (q - 1)) - 2) := by
    intro t ht
    have hball : -t ∈ Metric.ball (0 : ℝ) r := by
      simpa [Metric.mem_ball, dist_zero_right] using ht
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hcongr : deriv (fun s ↦ tsallisElectronDensity q (-s)) =ᶠ[nhds t]
        fun s ↦ -(tsallisCoeffA1 q * (1 + (q - 1) * (-s)) ^ ((q + 1) / (2 * (q - 1)) - 1)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
      exact hneg_deriv_ball s hs
    rw [hcongr.deriv_eq]
    have hd : HasDerivAt ((fun u ↦ tsallisCoeffA1 q *
          (1 + (q - 1) * u) ^ ((q + 1) / (2 * (q - 1)) - 1)) ∘ Neg.neg)
        (2 * tsallisCoeffB1 q * (1 + (q - 1) * (-t)) ^ ((q + 1) / (2 * (q - 1)) - 2) * (-1)) t :=
      (tsallis_snd_deriv_formula hq (hpos_ball (-t) hball)).comp t (hasDerivAt_neg t)
    change deriv (-(fun u ↦ tsallisCoeffA1 q *
      (1 + (q - 1) * u) ^ ((q + 1) / (2 * (q - 1)) - 1)) ∘ Neg.neg) t = _
    rw [hd.neg.deriv]
    ring
  have hneg_d2 : iteratedDeriv 2 (fun t ↦ tsallisElectronDensity q (-t)) 0 =
      2 * tsallisCoeffB1 q := by
    rw [hneg_d2_ball 0 (Metric.mem_ball_self hr_pos)]
    simp
  have hneg_d3 : iteratedDeriv 3 (fun t ↦ tsallisElectronDensity q (-t)) 0 =
      -6 * tsallisCoeffC1 q := by
    rw [iteratedDeriv_succ]
    have hcongr : iteratedDeriv 2 (fun s ↦ tsallisElectronDensity q (-s)) =ᶠ[nhds 0]
        fun s ↦ 2 * tsallisCoeffB1 q * (1 + (q - 1) * (-s)) ^ ((q + 1) / (2 * (q - 1)) - 2) := by
      filter_upwards [Metric.ball_mem_nhds 0 hr_pos] with s hs
      exact hneg_d2_ball s hs
    rw [hcongr.deriv_eq]
    have hneg0_pos : (0 : ℝ) < 1 + (q - 1) * (-0) := by norm_num
    have hd : HasDerivAt ((fun u ↦ 2 * tsallisCoeffB1 q *
          (1 + (q - 1) * u) ^ ((q + 1) / (2 * (q - 1)) - 2)) ∘ Neg.neg)
        (6 * tsallisCoeffC1 q * (1 + (q - 1) * (-0)) ^ ((q + 1) / (2 * (q - 1)) - 3) * (-1)) 0 :=
      (tsallis_trd_deriv_formula hq hneg0_pos).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    change deriv ((fun u ↦ 2 * tsallisCoeffB1 q *
      (1 + (q - 1) * u) ^ ((q + 1) / (2 * (q - 1)) - 2)) ∘ Neg.neg) 0 = _
    rw [hd.deriv]
    simp
  have htaylor_neg : ∀ t : ℝ,
      taylorWithinEval (fun s ↦ tsallisElectronDensity q (-s)) 3 (Set.Icc 0 (r / 2)) 0 t =
        tsallisTaylor3 q (-t) := by
    intro t
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      smul_eq_mul, sub_zero]
    rw [iteratedDerivWithin_zero,
      iteratedDerivWithin_eq_iteratedDeriv hud_pos (hcd_neg_at.of_le (by norm_num)) h0_mem,
      iteratedDerivWithin_eq_iteratedDeriv hud_pos (hcd_neg_at.of_le (by norm_num)) h0_mem,
      iteratedDerivWithin_eq_iteratedDeriv hud_pos (hcd_neg_at.of_le (by norm_num)) h0_mem,
      iteratedDeriv_one, hneg_d0, hneg_d1, hneg_d2, hneg_d3]
    simp only [Nat.factorial, Nat.cast_one, pow_zero, pow_one, tsallisTaylor3]
    ring
  obtain ⟨C₂, hC₂⟩ :=
    exists_taylor_mean_remainder_bound (n := 3) (hcd_neg_ball.mono hsub_pos)
  refine Asymptotics.IsBigO.of_bound (max |C₁| |C₂|) ?_
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hr2_pos) hr2_pos] with φ hφ
  rcases le_total 0 φ with hφ_nonneg | hφ_nonpos
  · have h1 := hC₁ φ ⟨hφ_nonneg, hφ.2⟩
    rw [htaylor_pos, sub_zero] at h1
    calc ‖tsallisElectronDensity q φ - tsallisTaylor3 q φ‖
        ≤ C₁ * φ ^ (3 + 1) := h1
      _ ≤ max |C₁| |C₂| * ‖φ ^ 4‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hφ_nonneg 4)]
          exact mul_le_mul_of_nonneg_right ((le_abs_self C₁).trans (le_max_left _ _))
            (pow_nonneg hφ_nonneg 4)
  · have h2 := hC₂ (-φ) ⟨neg_nonneg.mpr hφ_nonpos, neg_le.mp hφ.1⟩
    rw [htaylor_neg, neg_neg, sub_zero] at h2
    have hpow4 : (-φ) ^ (3 + 1) = ‖φ ^ 4‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      ring
    rw [hpow4] at h2
    calc ‖tsallisElectronDensity q φ - tsallisTaylor3 q φ‖
        ≤ C₂ * ‖φ ^ 4‖ := h2
      _ ≤ max |C₁| |C₂| * ‖φ ^ 4‖ :=
          mul_le_mul_of_nonneg_right ((le_abs_self C₂).trans (le_max_right _ _)) (norm_nonneg _)

/-! ### Dimensional and Dimensionless Hydrodynamic Equations (Eqs. (2.1)–(2.3),
Eqs. (3.1)–(3.3)) -/

private noncomputable def dX {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℝ → ℝ → ℝ → ℝ → F) (X Y Z T : ℝ) : F :=
  deriv (fun s ↦ u s Y Z T) X

private noncomputable def dY {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℝ → ℝ → ℝ → ℝ → F) (X Y Z T : ℝ) : F :=
  deriv (fun y ↦ u X y Z T) Y

private noncomputable def dZ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℝ → ℝ → ℝ → ℝ → F) (X Y Z T : ℝ) : F :=
  deriv (fun z ↦ u X Y z T) Z

private noncomputable def dT {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℝ → ℝ → ℝ → ℝ → F) (X Y Z T : ℝ) : F :=
  deriv (fun t ↦ u X Y Z t) T

/-- Dimensional continuity residual (Eq. (2.1)):
`∂ n_i / ∂ T + ∂(n_i v_{i,x})/∂ X + ∂(n_i v_{i,y})/∂ Y + ∂(n_i v_{i,z})/∂ Z`. -/
noncomputable def dimensionalContinuityResidual
    (n_i : ℝ → ℝ → ℝ → ℝ → ℝ) (v_i : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℝ)
    (X Y Z T : ℝ) : ℝ :=
  dT n_i X Y Z T +
    dX (fun a b c d ↦ n_i a b c d * (v_i a b c d).1) X Y Z T +
    dY (fun a b c d ↦ n_i a b c d * (v_i a b c d).2.1) X Y Z T +
    dZ (fun a b c d ↦ n_i a b c d * (v_i a b c d).2.2) X Y Z T

/-- Dimensional ion momentum residual (Eq. (2.2)) in `ℝ³`:
`∂ v_i / ∂ T + (v_i · ∇') v_i + (e / m_i) ∇' ψ - Ω (v_i × e_z)`. -/
noncomputable def dimensionalMomentumResidual (P : PlasmaConstants)
    (v_i : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℝ) (ψ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (X Y Z T : ℝ) : ℝ × ℝ × ℝ :=
  let vx : ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c d ↦ (v_i a b c d).1
  let vy : ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c d ↦ (v_i a b c d).2.1
  let vz : ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c d ↦ (v_i a b c d).2.2
  let adv (w : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ :=
    vx X Y Z T * dX w X Y Z T + vy X Y Z T * dY w X Y Z T + vz X Y Z T * dZ w X Y Z T
  (dT vx X Y Z T + adv vx + (P.e / P.m_i) * dX ψ X Y Z T - P.ionGyrofreq * vy X Y Z T,
   dT vy X Y Z T + adv vy + (P.e / P.m_i) * dY ψ X Y Z T + P.ionGyrofreq * vx X Y Z T,
   dT vz X Y Z T + adv vz + (P.e / P.m_i) * dZ ψ X Y Z T)

/-- Dimensional Poisson residual (Eq. (2.3)):
`(∇')² ψ + 4 π [-e n_e + e n_i - e z_d n_d0]`. -/
noncomputable def dimensionalPoissonResidual (P : PlasmaConstants)
    (n_e n_i : ℝ → ℝ → ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (X Y Z T : ℝ) : ℝ :=
  dX (dX ψ) X Y Z T + dY (dY ψ) X Y Z T + dZ (dZ ψ) X Y Z T +
    4 * Real.pi * (-P.e * n_e X Y Z T + P.e * n_i X Y Z T - P.e * P.z_d * P.n_d0)

/-- Dimensionless continuity residual (Eq. (3.1)):
`∂ n / ∂ t + ∇ · (n v)`. -/
noncomputable def normalizedContinuityResidual
    (n : ℝ → ℝ → ℝ → ℝ → ℝ) (v : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℝ)
    (x y z t : ℝ) : ℝ :=
  dT n x y z t +
    dX (fun a b c d ↦ n a b c d * (v a b c d).1) x y z t +
    dY (fun a b c d ↦ n a b c d * (v a b c d).2.1) x y z t +
    dZ (fun a b c d ↦ n a b c d * (v a b c d).2.2) x y z t

/-- Dimensionless ion momentum residual (Eq. (3.2)):
`∂ v / ∂ t + (v · ∇) v + ∇ ϕ - (v × e_z)`. -/
noncomputable def normalizedMomentumResidual
    (v : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x y z t : ℝ) : ℝ × ℝ × ℝ :=
  let vx : ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c d ↦ (v a b c d).1
  let vy : ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c d ↦ (v a b c d).2.1
  let vz : ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c d ↦ (v a b c d).2.2
  let adv (w : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ :=
    vx x y z t * dX w x y z t + vy x y z t * dY w x y z t + vz x y z t * dZ w x y z t
  (dT vx x y z t + adv vx + dX φ x y z t - vy x y z t,
   dT vy x y z t + adv vy + dY φ x y z t + vx x y z t,
   dT vz x y z t + adv vz + dZ φ x y z t)

/-- Dimensionless Poisson residual (Eq. (3.3)):
`∇² ϕ - β [ñ_e - δ₁ n + δ₂]`. -/
noncomputable def normalizedPoissonResidual (β δ₁ δ₂ : ℝ)
    (n_e_norm n φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x y z t : ℝ) : ℝ :=
  dX (dX φ) x y z t + dY (dY φ) x y z t + dZ (dZ φ) x y z t -
    β * (n_e_norm x y z t - δ₁ * n x y z t + δ₂)

private lemma deriv_comp_scale {f : ℝ → ℝ} {c a : ℝ}
    (hf : DifferentiableAt ℝ f (c * a)) :
    deriv (fun s ↦ f (c * s)) a = c * deriv f (c * a) := by
  have hc : HasDerivAt (fun s : ℝ ↦ c * s) c a := by
    simpa using (hasDerivAt_id a).const_mul c
  have hd : HasDerivAt (f ∘ fun s : ℝ ↦ c * s) (deriv f (c * a) * c) a :=
    hf.hasDerivAt.comp a hc
  change deriv (f ∘ fun s : ℝ ↦ c * s) a = _
  rw [hd.deriv, mul_comm]

private lemma deriv_div_scale {f : ℝ → ℝ} {r a : ℝ}
    (hf : DifferentiableAt ℝ f (a / r)) :
    deriv (fun s ↦ f (s / r)) a = (1 / r) * deriv f (a / r) := by
  have hpt : (1 / r) * a = a / r := by rw [one_div, div_eq_mul_inv, mul_comm]
  have hc : HasDerivAt (fun s : ℝ ↦ s / r) (1 / r) a := by
    simpa [one_div] using (hasDerivAt_id a).div_const r
  have hd : HasDerivAt (f ∘ fun s : ℝ ↦ s / r) (deriv f (a / r) * (1 / r)) a :=
    hf.hasDerivAt.comp a hc
  change deriv (f ∘ fun s : ℝ ↦ s / r) a = _
  rw [hd.deriv, mul_comm]

private lemma diff_comp_div {f : ℝ → ℝ} {r a : ℝ} (hf : DifferentiableAt ℝ f (a / r)) :
    DifferentiableAt ℝ (fun s ↦ f (s / r)) a := by
  have hc : HasDerivAt (fun s : ℝ ↦ s / r) (1 / r) a := by
    simpa [one_div] using (hasDerivAt_id a).div_const r
  exact (hf.hasDerivAt.comp a hc).differentiableAt

private lemma diff_comp_mul {f : ℝ → ℝ} {Ω a : ℝ} (hf : DifferentiableAt ℝ f (Ω * a)) :
    DifferentiableAt ℝ (fun s ↦ f (Ω * s)) a := by
  have hc : HasDerivAt (fun s : ℝ ↦ Ω * s) Ω a := by
    simpa using (hasDerivAt_id a).const_mul Ω
  exact (hf.hasDerivAt.comp a hc).differentiableAt

/-- Exact dimensionless rescaling theorem (Section 2–3, line 94; Eqs. (2.1)–(2.3), (3.1)–(3.3)):
under `t = Ω T`, `x = X / r_g`, `y = Y / r_g`, `z = Z / r_g`, `n_i = n_i0 n`, `n_e = n_e0 ñ_e`,
`v_i = c_s v`, `ψ = (T_e / e) ϕ`, the dimensional residuals scale by exact positive constants
to the normalized residuals (Eqs. (3.1)–(3.3)). -/
theorem dimensional_to_normalized_system (P : PlasmaConstants)
    (n_e_norm n φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (v : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℝ)
    (hdiff : ∀ u ∈ [n_e_norm, n, φ,
        fun a b c d ↦ (v a b c d).1,
        fun a b c d ↦ (v a b c d).2.1,
        fun a b c d ↦ (v a b c d).2.2,
        fun a b c d ↦ n a b c d * (v a b c d).1,
        fun a b c d ↦ n a b c d * (v a b c d).2.1,
        fun a b c d ↦ n a b c d * (v a b c d).2.2,
        fun a b c d ↦ deriv (fun s ↦ φ s b c d) a,
        fun a b c d ↦ deriv (fun s ↦ φ a s c d) b,
        fun a b c d ↦ deriv (fun s ↦ φ a b s d) c],
      ∀ x y z t : ℝ,
        DifferentiableAt ℝ (fun s ↦ u s y z t) x ∧
        DifferentiableAt ℝ (fun s ↦ u x s z t) y ∧
        DifferentiableAt ℝ (fun s ↦ u x y s t) z ∧
        DifferentiableAt ℝ (fun s ↦ u x y z s) t)
    (X Y Z T : ℝ) :
    let rg := P.ionGyroradius
    let Ω := P.ionGyrofreq
    let cs := P.ionAcousticSpeed
    let x := X / rg
    let y := Y / rg
    let z := Z / rg
    let t := Ω * T
    let n_i : ℝ → ℝ → ℝ → ℝ → ℝ :=
      fun a b c d ↦ P.n_i0 * n (a / rg) (b / rg) (c / rg) (Ω * d)
    let n_e : ℝ → ℝ → ℝ → ℝ → ℝ :=
      fun a b c d ↦ P.n_e0 * n_e_norm (a / rg) (b / rg) (c / rg) (Ω * d)
    let v_i : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℝ :=
      fun a b c d ↦
        (cs * (v (a / rg) (b / rg) (c / rg) (Ω * d)).1,
         cs * (v (a / rg) (b / rg) (c / rg) (Ω * d)).2.1,
         cs * (v (a / rg) (b / rg) (c / rg) (Ω * d)).2.2)
    let ψ : ℝ → ℝ → ℝ → ℝ → ℝ :=
      fun a b c d ↦ (P.T_e / P.e) * φ (a / rg) (b / rg) (c / rg) (Ω * d)
    dimensionalContinuityResidual n_i v_i X Y Z T =
      (P.n_i0 * Ω) * normalizedContinuityResidual n v x y z t ∧
    dimensionalMomentumResidual P v_i ψ X Y Z T =
      ((cs * Ω) * (normalizedMomentumResidual v φ x y z t).1,
       (cs * Ω) * (normalizedMomentumResidual v φ x y z t).2.1,
       (cs * Ω) * (normalizedMomentumResidual v φ x y z t).2.2) ∧
    dimensionalPoissonResidual P n_e n_i ψ X Y Z T =
      (P.T_e / (P.e * rg ^ 2)) *
        normalizedPoissonResidual P.beta P.delta1 P.delta2 n_e_norm n φ x y z t := by
  intro rg Ω cs x y z t n_i n_e v_i ψ
  have hrg_ne : rg ≠ 0 := P.ionGyroradius_pos.ne'
  have hΩ : Ω ≠ 0 := P.ionGyrofreq_pos.ne'
  have hcs_eq : cs = rg * Ω := by
    simp only [cs, rg, Ω, PlasmaConstants.ionGyroradius]
    exact (div_mul_cancel₀ _ hΩ).symm
  have hd_n := hdiff n (by simp) x y z t
  have hd_phi := hdiff φ (by simp) x y z t
  have hd_vx := hdiff (fun a b c d ↦ (v a b c d).1) (by simp) x y z t
  have hd_vy := hdiff (fun a b c d ↦ (v a b c d).2.1) (by simp) x y z t
  have hd_vz := hdiff (fun a b c d ↦ (v a b c d).2.2) (by simp) x y z t
  have hd_nvx := hdiff (fun a b c d ↦ n a b c d * (v a b c d).1) (by simp) x y z t
  have hd_nvy := hdiff (fun a b c d ↦ n a b c d * (v a b c d).2.1) (by simp) x y z t
  have hd_nvz := hdiff (fun a b c d ↦ n a b c d * (v a b c d).2.2) (by simp) x y z t
  have hd_dxphi : DifferentiableAt ℝ (fun s ↦ dX φ s y z t) x :=
    (hdiff (fun a b c d ↦ deriv (fun s ↦ φ s b c d) a) (by simp) x y z t).1
  have hd_dyphi : DifferentiableAt ℝ (fun s ↦ dY φ x s z t) y :=
    (hdiff (fun a b c d ↦ deriv (fun s ↦ φ a s c d) b) (by simp) x y z t).2.1
  have hd_dzphi : DifferentiableAt ℝ (fun s ↦ dZ φ x y s t) z :=
    (hdiff (fun a b c d ↦ deriv (fun s ↦ φ a b s d) c) (by simp) x y z t).2.2.1
  have hscaleX : ∀ (u : ℝ → ℝ → ℝ → ℝ → ℝ),
      DifferentiableAt ℝ (fun s ↦ u s y z t) x →
      dX (fun a b c d ↦ u (a / rg) (b / rg) (c / rg) (Ω * d)) X Y Z T =
        (1 / rg) * dX u x y z t := fun u hu ↦ deriv_div_scale hu
  have hscaleY : ∀ (u : ℝ → ℝ → ℝ → ℝ → ℝ),
      DifferentiableAt ℝ (fun s ↦ u x s z t) y →
      dY (fun a b c d ↦ u (a / rg) (b / rg) (c / rg) (Ω * d)) X Y Z T =
        (1 / rg) * dY u x y z t := fun u hu ↦ deriv_div_scale hu
  have hscaleZ : ∀ (u : ℝ → ℝ → ℝ → ℝ → ℝ),
      DifferentiableAt ℝ (fun s ↦ u x y s t) z →
      dZ (fun a b c d ↦ u (a / rg) (b / rg) (c / rg) (Ω * d)) X Y Z T =
        (1 / rg) * dZ u x y z t := fun u hu ↦ deriv_div_scale hu
  have hscaleT : ∀ (u : ℝ → ℝ → ℝ → ℝ → ℝ),
      DifferentiableAt ℝ (fun s ↦ u x y z s) t →
      dT (fun a b c d ↦ u (a / rg) (b / rg) (c / rg) (Ω * d)) X Y Z T =
        Ω * dT u x y z t := fun u hu ↦ deriv_comp_scale hu
  refine ⟨?_, ?_, ?_⟩
  · -- Continuity equation (Eq. (2.1) ↔ Eq. (3.1))
    simp only [dimensionalContinuityResidual, normalizedContinuityResidual, n_i, v_i,
      dT, dX, dY, dZ]
    rw [deriv_const_mul _ (diff_comp_mul hd_n.2.2.2)]
    have h1 : (fun a ↦ (P.n_i0 * n (a / rg) (Y / rg) (Z / rg) (Ω * T)) *
          (cs * (v (a / rg) (Y / rg) (Z / rg) (Ω * T)).1)) =
        fun a ↦ (P.n_i0 * cs) * (n (a / rg) (Y / rg) (Z / rg) (Ω * T) *
          (v (a / rg) (Y / rg) (Z / rg) (Ω * T)).1) := by
      ext a; ring
    have h2 : (fun b ↦ (P.n_i0 * n (X / rg) (b / rg) (Z / rg) (Ω * T)) *
          (cs * (v (X / rg) (b / rg) (Z / rg) (Ω * T)).2.1)) =
        fun b ↦ (P.n_i0 * cs) * (n (X / rg) (b / rg) (Z / rg) (Ω * T) *
          (v (X / rg) (b / rg) (Z / rg) (Ω * T)).2.1) := by
      ext b; ring
    have h3 : (fun c ↦ (P.n_i0 * n (X / rg) (Y / rg) (c / rg) (Ω * T)) *
          (cs * (v (X / rg) (Y / rg) (c / rg) (Ω * T)).2.2)) =
        fun c ↦ (P.n_i0 * cs) * (n (X / rg) (Y / rg) (c / rg) (Ω * T) *
          (v (X / rg) (Y / rg) (c / rg) (Ω * T)).2.2) := by
      ext c; ring
    rw [h1, h2, h3]
    have hnx := hscaleX (fun a b c d ↦ n a b c d * (v a b c d).1) hd_nvx.1
    have hny := hscaleY (fun a b c d ↦ n a b c d * (v a b c d).2.1) hd_nvy.2.1
    have hnz := hscaleZ (fun a b c d ↦ n a b c d * (v a b c d).2.2) hd_nvz.2.2.1
    have hnt := hscaleT n hd_n.2.2.2
    simp only [dX, dY, dZ, dT] at hnx hny hnz hnt
    rw [deriv_const_mul _ (diff_comp_div hd_nvx.1),
      deriv_const_mul _ (diff_comp_div hd_nvy.2.1),
      deriv_const_mul _ (diff_comp_div hd_nvz.2.2.1)]
    rw [hnt, hnx, hny, hnz, hcs_eq]
    field_simp
  · -- Momentum equation (Eq. (2.2) ↔ Eq. (3.2))
    simp only [dimensionalMomentumResidual, normalizedMomentumResidual, v_i, ψ, dT, dX, dY, dZ]
    have hvxT := hscaleT (fun a b c d ↦ (v a b c d).1) hd_vx.2.2.2
    have hvxX := hscaleX (fun a b c d ↦ (v a b c d).1) hd_vx.1
    have hvxY := hscaleY (fun a b c d ↦ (v a b c d).1) hd_vx.2.1
    have hvxZ := hscaleZ (fun a b c d ↦ (v a b c d).1) hd_vx.2.2.1
    have hvyT := hscaleT (fun a b c d ↦ (v a b c d).2.1) hd_vy.2.2.2
    have hvyX := hscaleX (fun a b c d ↦ (v a b c d).2.1) hd_vy.1
    have hvyY := hscaleY (fun a b c d ↦ (v a b c d).2.1) hd_vy.2.1
    have hvyZ := hscaleZ (fun a b c d ↦ (v a b c d).2.1) hd_vy.2.2.1
    have hvzT := hscaleT (fun a b c d ↦ (v a b c d).2.2) hd_vz.2.2.2
    have hvzX := hscaleX (fun a b c d ↦ (v a b c d).2.2) hd_vz.1
    have hvzY := hscaleY (fun a b c d ↦ (v a b c d).2.2) hd_vz.2.1
    have hvzZ := hscaleZ (fun a b c d ↦ (v a b c d).2.2) hd_vz.2.2.1
    have hpX := hscaleX φ hd_phi.1
    have hpY := hscaleY φ hd_phi.2.1
    have hpZ := hscaleZ φ hd_phi.2.2.1
    simp only [dX, dY, dZ, dT] at hvxT hvxX hvxY hvxZ hvyT hvyX hvyY hvyZ hvzT hvzX hvzY hvzZ
    simp only [dX, dY, dZ] at hpX hpY hpZ
    rw [deriv_const_mul cs (diff_comp_mul hd_vx.2.2.2),
      deriv_const_mul cs (diff_comp_div hd_vx.1),
      deriv_const_mul cs (diff_comp_div hd_vx.2.1),
      deriv_const_mul cs (diff_comp_div hd_vx.2.2.1),
      deriv_const_mul (P.T_e / P.e) (diff_comp_div hd_phi.1),
      deriv_const_mul cs (diff_comp_mul hd_vy.2.2.2),
      deriv_const_mul cs (diff_comp_div hd_vy.1),
      deriv_const_mul cs (diff_comp_div hd_vy.2.1),
      deriv_const_mul cs (diff_comp_div hd_vy.2.2.1),
      deriv_const_mul (P.T_e / P.e) (diff_comp_div hd_phi.2.1),
      deriv_const_mul cs (diff_comp_mul hd_vz.2.2.2),
      deriv_const_mul cs (diff_comp_div hd_vz.1),
      deriv_const_mul cs (diff_comp_div hd_vz.2.1),
      deriv_const_mul cs (diff_comp_div hd_vz.2.2.1),
      deriv_const_mul (P.T_e / P.e) (diff_comp_div hd_phi.2.2.1)]
    rw [hvxT, hvxX, hvxY, hvxZ, hvyT, hvyX, hvyY, hvyZ, hvzT, hvzX, hvzY, hvzZ, hpX, hpY, hpZ]
    have hcs_sq : cs ^ 2 = P.T_e / P.m_i := by
      simp only [cs, PlasmaConstants.ionAcousticSpeed]
      exact Real.sq_sqrt (div_nonneg P.hT_e.le P.hm_i.le)
    have he_ne : P.e ≠ 0 := P.he.ne'
    have hm_ne : P.m_i ≠ 0 := P.hm_i.ne'
    have hrg_ne : rg ≠ 0 := P.ionGyroradius_pos.ne'
    have hΩ_def : P.ionGyrofreq = Ω := rfl
    ext <;>
    · dsimp only [x, y, z, t]
      try rw [hΩ_def]
      rw [hcs_eq] at hcs_sq ⊢
      field_simp at hcs_sq ⊢
      rw [← hcs_sq]
      ring
  · -- Poisson equation (Eq. (2.3) ↔ Eq. (3.3))
    simp only [dimensionalPoissonResidual, normalizedPoissonResidual, ψ, n_e, n_i]
    have hdiv : ∀ (g : ℝ → ℝ) (a r : ℝ), DifferentiableAt ℝ g (a / r) →
        deriv (fun s ↦ g (s / r)) a = (1 / r) * deriv g (a / r) := by
      intro g a r hg
      have heq : (fun s ↦ g (s / r)) = (fun s ↦ g ((1 / r) * s)) := by
        ext s; rw [one_div, div_eq_mul_inv, mul_comm]
      have hpt : (1 / r) * a = a / r := by rw [one_div, div_eq_mul_inv, mul_comm]
      rw [heq, deriv_comp_scale (hpt ▸ hg), hpt]
    have hpx : dX ψ = fun a b c d ↦
        ((P.T_e / P.e) * (1 / rg)) * dX φ (a / rg) (b / rg) (c / rg) (Ω * d) := by
      ext a b c d
      simp only [dX, ψ]
      have hd := (hdiff φ (by simp) (a / rg) (b / rg) (c / rg) (Ω * d)).1
      rw [deriv_const_mul _ (diff_comp_div hd), hdiv _ a rg hd]
      ring
    have hpy : dY ψ = fun a b c d ↦
        ((P.T_e / P.e) * (1 / rg)) * dY φ (a / rg) (b / rg) (c / rg) (Ω * d) := by
      ext a b c d
      simp only [dY, ψ]
      have hd := (hdiff φ (by simp) (a / rg) (b / rg) (c / rg) (Ω * d)).2.1
      rw [deriv_const_mul _ (diff_comp_div hd), hdiv _ b rg hd]
      ring
    have hpz : dZ ψ = fun a b c d ↦
        ((P.T_e / P.e) * (1 / rg)) * dZ φ (a / rg) (b / rg) (c / rg) (Ω * d) := by
      ext a b c d
      simp only [dZ, ψ]
      have hd := (hdiff φ (by simp) (a / rg) (b / rg) (c / rg) (Ω * d)).2.2.1
      rw [deriv_const_mul _ (diff_comp_div hd), hdiv _ c rg hd]
      ring
    rw [hpx, hpy, hpz]
    have h2x : dX (fun a b c d ↦ ((P.T_e / P.e) * (1 / rg)) *
          dX φ (a / rg) (b / rg) (c / rg) (Ω * d)) X Y Z T =
        (P.T_e / (P.e * rg ^ 2)) * dX (dX φ) x y z t := by
      have hsc := hscaleX (dX φ) hd_dxphi
      change deriv (fun a ↦ ((P.T_e / P.e) * (1 / rg)) *
        dX φ (a / rg) (Y / rg) (Z / rg) (Ω * T)) X = _
      rw [deriv_const_mul _ (diff_comp_div hd_dxphi)]
      change ((P.T_e / P.e) * (1 / rg)) *
        dX (fun a b c d ↦ dX φ (a / rg) (b / rg) (c / rg) (Ω * d)) X Y Z T = _
      rw [hsc]
      ring
    have h2y : dY (fun a b c d ↦ ((P.T_e / P.e) * (1 / rg)) *
          dY φ (a / rg) (b / rg) (c / rg) (Ω * d)) X Y Z T =
        (P.T_e / (P.e * rg ^ 2)) * dY (dY φ) x y z t := by
      have hsc := hscaleY (dY φ) hd_dyphi
      change deriv (fun b ↦ ((P.T_e / P.e) * (1 / rg)) *
        dY φ (X / rg) (b / rg) (Z / rg) (Ω * T)) Y = _
      rw [deriv_const_mul _ (diff_comp_div hd_dyphi)]
      change ((P.T_e / P.e) * (1 / rg)) *
        dY (fun a b c d ↦ dY φ (a / rg) (b / rg) (c / rg) (Ω * d)) X Y Z T = _
      rw [hsc]
      ring
    have h2z : dZ (fun a b c d ↦ ((P.T_e / P.e) * (1 / rg)) *
          dZ φ (a / rg) (b / rg) (c / rg) (Ω * d)) X Y Z T =
        (P.T_e / (P.e * rg ^ 2)) * dZ (dZ φ) x y z t := by
      have hsc := hscaleZ (dZ φ) hd_dzphi
      change deriv (fun c ↦ ((P.T_e / P.e) * (1 / rg)) *
        dZ φ (X / rg) (Y / rg) (c / rg) (Ω * T)) Z = _
      rw [deriv_const_mul _ (diff_comp_div hd_dzphi)]
      change ((P.T_e / P.e) * (1 / rg)) *
        dZ (fun a b c d ↦ dZ φ (a / rg) (b / rg) (c / rg) (Ω * d)) X Y Z T = _
      rw [hsc]
      ring
    rw [h2x, h2y, h2z]
    simp only [PlasmaConstants.beta, PlasmaConstants.delta1, PlasmaConstants.delta2, x, y, z, t]
    dsimp only [rg]
    have he_ne : P.e ≠ 0 := P.he.ne'
    have hTe_ne : P.T_e ≠ 0 := P.hT_e.ne'
    have hne0_ne : P.n_e0 ≠ 0 := P.hn_e0.ne'
    have hrg_ne : P.ionGyroradius ≠ 0 := P.ionGyroradius_pos.ne'
    field_simp
    ring

end Papers.arxiv_2310_03329
