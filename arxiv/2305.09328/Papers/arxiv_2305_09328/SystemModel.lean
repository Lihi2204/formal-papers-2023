module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tianwei Hou and Anna Li,
"Performance Analysis of NOMA-RIS aided Integrated Navigation and Communication (INAC) Networks",
arXiv:2305.09328 (v1), https://arxiv.org/abs/2305.09328.
Original paper copyright (c) 2023 Tianwei Hou and Anna Li, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# NOMA-RIS Integrated Navigation and Communication System Model

This module formalizes the physical-layer system, geometry, path-loss, Rician fading, and
passive beamforming model for medium-earth-orbit (MEO) non-orthogonal multiple access (NOMA)
reconfigurable intelligent surface (RIS) integrated navigation and communication (INAC) networks:

1. **Superposed NOMA waveform**: power-domain superposition `αM • sM + αU • sU` with normalized
   power budget `αM ^ 2 + αU ^ 2 = 1`, preserving unit norm on orthogonal unit-energy signals.
2. **Earth–satellite slant range**: derivation of
   `d = √(rₑ ^ 2 * sin θ ^ 2 + rₘ ^ 2 + 2 * rₑ * rₘ) - rₑ * sin θ` via the Law of Cosines on
   the Earth-center, ground-user, and satellite triangle in `EuclideanSpace ℝ (Fin 3)`, with
   positivity, zenith/horizon bounds, and strict monotonicity in elevation angle `θ`.
3. **Free-space large-scale fading**: satellite-to-user/RIS path loss
   `l(d) = G_T * (c / (4 * π * f_c)) ^ 2 * d ^ (-α₁)` and RIS-to-user path loss
   `l(d_RU) = (c / (4 * π * f_c)) ^ 2 * d_RU ^ (-α₂)`.
4. **Rician small-scale channels and RIS passive beamforming**: LoS/NLoS Rician decomposition
   preserving unit average channel power, RIS diagonal reflection matrix, triangle-inequality
   upper bound on `‖G_r * Φ * H_r‖`, and co-phased phase-shift design `θ_l = θ_d - arg(g_l h_l)`
   achieving the coherent sum `∑ l, β l * ‖h l‖ * ‖g l‖` (and quadratic `L ^ 2` gain in the
   unit-modulus LoS regime).

## Main declarations

- `Papers.arxiv_2305_09328.nomaSuperposedSignal`,
  `Papers.arxiv_2305_09328.norm_sq_nomaSuperposedSignal`
- `Papers.arxiv_2305_09328.satelliteSlantRange`,
  `Papers.arxiv_2305_09328.slantRange_eq_of_euclidean_triangle`,
  `Papers.arxiv_2305_09328.rm_le_satelliteSlantRange`,
  `Papers.arxiv_2305_09328.satelliteSlantRange_le_horizon`,
  `Papers.arxiv_2305_09328.strictAntiOn_satelliteSlantRange`
- `Papers.arxiv_2305_09328.satLargeScaleFading`,
  `Papers.arxiv_2305_09328.risUserLargeScaleFading`,
  `Papers.arxiv_2305_09328.effectiveCascadedGain`,
  `Papers.arxiv_2305_09328.effectiveCascadedGain_pos`
- `Papers.arxiv_2305_09328.ricianChannel`,
  `Papers.arxiv_2305_09328.integral_norm_sq_ricianChannel`
- `Papers.arxiv_2305_09328.risReflectionDiag`,
  `Papers.arxiv_2305_09328.risEffectiveComplexGain`,
  `Papers.arxiv_2305_09328.inacReceivedSignal`,
  `Papers.arxiv_2305_09328.norm_risEffectiveComplexGain_le`,
  `Papers.arxiv_2305_09328.risCascadedChannelVec`,
  `Papers.arxiv_2305_09328.cophasedPhaseShift`,
  `Papers.arxiv_2305_09328.cophasedPhaseShiftMod2Pi`,
  `Papers.arxiv_2305_09328.norm_risEffectiveComplexGain_cophased`,
  `Papers.arxiv_2305_09328.norm_sq_risEffectiveComplexGain_cophased_unit`
- `Papers.arxiv_2305_09328.sinrCoNav`,
  `Papers.arxiv_2305_09328.sinrCoComm`,
  `Papers.arxiv_2305_09328.sinrNoComm`,
  `Papers.arxiv_2305_09328.sinrNoNav`

## Source correspondence

Formalizes `arXiv:2305.09328v1` (`NOMA_RIS_INAC_Arxiv.tex`):
- Section II-A, Eq. (1) (`NOMA_RIS_INAC_Arxiv.tex:144–147`): superposed NOMA signal.
- Section II-B, Fig. 2 and Eq. (2) (`NOMA_RIS_INAC_Arxiv.tex:154–164`):
  Earth–satellite slant range via Law of Cosines.
- Section II-B, Eqs. (3)–(8), Fig. 1 (`NOMA_RIS_INAC_Arxiv.tex:167–265`): path loss, Rician
  fading, and RIS reflection matrix.
- Section III, Eqs. (9)–(12) (`NOMA_RIS_INAC_Arxiv.tex:300–323`): passive beamforming
  phase-shift design.
- Sections III-B & IV-A, Eqs. (15)–(16) and (38)–(39) (`NOMA_RIS_INAC_Arxiv.tex:354–361, 622–629`):
  CO-INAC and NO-INAC SINRs.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex EuclideanGeometry MeasureTheory Real Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2305_09328

/-! ### Superposed NOMA Signal Model -/

/-- Superposed power-domain NOMA signal `s = αM • sM + αU • sU` combining multi-cast navigation
and uni-cast communication components with power allocation factors `αM, αU`. -/
def nomaSuperposedSignal {E : Type*} [AddCommGroup E] [Module ℝ E]
    (αM αU : ℝ) (sM sU : E) : E :=
  αM • sM + αU • sU

/-- Defining equation for `nomaSuperposedSignal`. -/
theorem nomaSuperposedSignal_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (αM αU : ℝ) (sM sU : E) :
    nomaSuperposedSignal αM αU sM sU = αM • sM + αU • sU :=
  by rfl

/-- Orthogonal unit-norm multi-cast and uni-cast signals superposed under the power budget
`αM ^ 2 + αU ^ 2 = 1` yield a unit-norm composite signal. -/
theorem norm_sq_nomaSuperposedSignal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {αM αU : ℝ} {sM sU : E}
    (hbudget : αM ^ 2 + αU ^ 2 = 1) (hsM : ‖sM‖ = 1) (hsU : ‖sU‖ = 1)
    (horth : inner ℝ sM sU = 0) :
    ‖nomaSuperposedSignal αM αU sM sU‖ ^ 2 = 1 := by
  rw [nomaSuperposedSignal_def, norm_add_sq_real, norm_smul, norm_smul, hsM, hsU,
    real_inner_smul_left, real_inner_smul_right, horth]
  simp only [Real.norm_eq_abs, sq_abs, mul_one, mul_zero, add_zero]
  exact hbudget

/-- Complex Hilbert-space version of `norm_sq_nomaSuperposedSignal`: uncorrelated unit-energy
signals superposed with `αM ^ 2 + αU ^ 2 = 1` have total energy `1`. -/
theorem norm_sq_nomaSuperposedSignal_complex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {αM αU : ℝ} {sM sU : H}
    (hbudget : αM ^ 2 + αU ^ 2 = 1) (hsM : ‖sM‖ = 1) (hsU : ‖sU‖ = 1)
    (horth : inner ℂ sM sU = 0) :
    ‖(αM : ℂ) • sM + (αU : ℂ) • sU‖ ^ 2 = 1 := by
  rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, hsM, hsU,
    inner_smul_left, inner_smul_right, horth]
  simp only [Real.norm_eq_abs, sq_abs, mul_one, mul_zero, RCLike.zero_re, add_zero]
  exact hbudget

/-! ### Earth–Satellite Slant Range Geometry -/

/-- Slant range `d = √(rₑ ^ 2 * sin θ ^ 2 + rₘ ^ 2 + 2 * rₑ * rₘ) - rₑ * sin θ` from a ground
user on a sphere of radius `rₑ` to a satellite at orbital altitude `rₘ` and elevation angle `θ`. -/
def satelliteSlantRange (re rm θ : ℝ) : ℝ :=
  √(re ^ 2 * Real.sin θ ^ 2 + rm ^ 2 + 2 * re * rm) - re * Real.sin θ

/-- Defining formula for `satelliteSlantRange`. -/
theorem satelliteSlantRange_def (re rm θ : ℝ) :
    satelliteSlantRange re rm θ =
      √(re ^ 2 * Real.sin θ ^ 2 + rm ^ 2 + 2 * re * rm) - re * Real.sin θ :=
  by rfl

/-- Geometric derivation of the Earth–satellite slant range via the Euclidean Law of Cosines:
for Earth center `O`, ground user `U` at radius `rₑ > 0`, and satellite `S` at orbital radius
`rₑ + rₘ` with interior angle `∠ O U S = π / 2 + θ` (`0 ≤ θ ≤ π / 2`), the Euclidean
distance `dist S U` equals `satelliteSlantRange rₑ rₘ θ`. -/
theorem slantRange_eq_of_euclidean_triangle {O U S : EuclideanSpace ℝ (Fin 3)}
    {re rm θ : ℝ} (hre : 0 < re) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2)
    (hU : dist U O = re) (hS : dist S O = re + rm)
    (hang : EuclideanGeometry.angle O U S = Real.pi / 2 + θ) :
    dist S U = satelliteSlantRange re rm θ := by
  have hcos := EuclideanGeometry.law_cos O U S
  rw [dist_comm O U, hU, dist_comm O S, hS, hang, Real.cos_add, Real.cos_pi_div_two,
    Real.sin_pi_div_two] at hcos
  have hsq : (dist S U + re * Real.sin θ) ^ 2 =
      re ^ 2 * Real.sin θ ^ 2 + rm ^ 2 + 2 * re * rm := by
    linarith
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hnonneg : 0 ≤ dist S U + re * Real.sin θ := by positivity
  have hsqrt := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq hnonneg] at hsqrt
  rw [satelliteSlantRange_def]
  linarith

/-- Lower bound on the slant range: for `rₑ > 0`, `rₘ ≥ 0`, and `0 ≤ θ ≤ π / 2`, the slant range
is at least the orbital altitude `rₘ`. -/
theorem rm_le_satelliteSlantRange {re rm θ : ℝ} (hre : 0 < re) (hrm : 0 ≤ rm)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) :
    rm ≤ satelliteSlantRange re rm θ := by
  rw [satelliteSlantRange_def, le_sub_iff_add_le]
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hle : (rm + re * Real.sin θ) ^ 2 ≤ re ^ 2 * Real.sin θ ^ 2 + rm ^ 2 + 2 * re * rm := by
    nlinarith [mul_nonneg hre.le (mul_nonneg hrm (sub_nonneg.mpr hsin_le))]
  exact Real.le_sqrt_of_sq_le hle

/-- Strict positivity of the slant range when `rₑ > 0`, `rₘ > 0`, and `0 ≤ θ ≤ π / 2`. -/
theorem satelliteSlantRange_pos {re rm θ : ℝ} (hre : 0 < re) (hrm : 0 < rm)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) :
    0 < satelliteSlantRange re rm θ :=
  lt_of_lt_of_le hrm (rm_le_satelliteSlantRange hre hrm.le hθ0 hθ1)

/-- At zenith (`θ = π / 2`), the slant range equals the orbital altitude `rₘ` when `rₑ + rₘ ≥ 0`. -/
@[simp]
theorem satelliteSlantRange_pi_div_two {re rm : ℝ} (h : 0 ≤ re + rm) :
    satelliteSlantRange re rm (Real.pi / 2) = rm := by
  rw [satelliteSlantRange_def, Real.sin_pi_div_two]
  have hsq : re ^ 2 * 1 ^ 2 + rm ^ 2 + 2 * re * rm = (re + rm) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq h]
  ring

/-- At the horizon (`θ = 0`), the slant range equals `√(rₘ ^ 2 + 2 * rₑ * rₘ)`. -/
@[simp]
theorem satelliteSlantRange_zero (re rm : ℝ) :
    satelliteSlantRange re rm 0 = √(rm ^ 2 + 2 * re * rm) := by
  simp [satelliteSlantRange_def]

/-- Upper bound on the slant range: for `rₑ > 0`, `rₘ ≥ 0`, and `0 ≤ θ ≤ π / 2`, the slant range
never exceeds its horizon value `√(rₘ ^ 2 + 2 * rₑ * rₘ)`. -/
theorem satelliteSlantRange_le_horizon {re rm θ : ℝ} (hre : 0 < re) (hrm : 0 ≤ rm)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) :
    satelliteSlantRange re rm θ ≤ √(rm ^ 2 + 2 * re * rm) := by
  rw [satelliteSlantRange_def, sub_le_iff_le_add]
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hr : 0 ≤ rm ^ 2 + 2 * re * rm := by positivity
  have hsq : √(rm ^ 2 + 2 * re * rm) ^ 2 = rm ^ 2 + 2 * re * rm := Real.sq_sqrt hr
  have hle : re ^ 2 * Real.sin θ ^ 2 + rm ^ 2 + 2 * re * rm ≤
      (√(rm ^ 2 + 2 * re * rm) + re * Real.sin θ) ^ 2 := by
    calc re ^ 2 * Real.sin θ ^ 2 + rm ^ 2 + 2 * re * rm
        = (rm ^ 2 + 2 * re * rm) + re ^ 2 * Real.sin θ ^ 2 := by ring
      _ ≤ √(rm ^ 2 + 2 * re * rm) ^ 2 + re ^ 2 * Real.sin θ ^ 2 +
            2 * re * √(rm ^ 2 + 2 * re * rm) * Real.sin θ := by
          rw [hsq]
          linarith [mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hre.le)
            (Real.sqrt_nonneg (rm ^ 2 + 2 * re * rm))) hsin]
      _ = (√(rm ^ 2 + 2 * re * rm) + re * Real.sin θ) ^ 2 := by ring
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩

/-- For `rₑ > 0` and `rₘ > 0`, the slant range `satelliteSlantRange rₑ rₘ θ` is strictly
decreasing as elevation angle `θ` increases on `[0, π / 2]`. -/
theorem strictAntiOn_satelliteSlantRange {re rm : ℝ} (hre : 0 < re) (hrm : 0 < rm) :
    StrictAntiOn (satelliteSlantRange re rm) (Icc 0 (Real.pi / 2)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have hpi : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hsin_lt : Real.sin θ₁ < Real.sin θ₂ :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos, hθ₁.1], hθ₁.2⟩
      ⟨by linarith [Real.pi_pos, hθ₂.1], hθ₂.2⟩ hlt
  have hs₁ : 0 ≤ Real.sin θ₁ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ₁.1 (hθ₁.2.trans hpi)
  have hs₂ : 0 ≤ Real.sin θ₂ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ₂.1 (hθ₂.2.trans hpi)
  set R₁ := √(re ^ 2 * Real.sin θ₁ ^ 2 + rm ^ 2 + 2 * re * rm)
  set R₂ := √(re ^ 2 * Real.sin θ₂ ^ 2 + rm ^ 2 + 2 * re * rm)
  have hR_lt : R₁ < R₂ := by
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hsq : Real.sin θ₁ ^ 2 < Real.sin θ₂ ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hre]
  have hdiff_sq1 : (R₁ - re * Real.sin θ₁) * (R₁ + re * Real.sin θ₁) = rm ^ 2 + 2 * re * rm := by
    have hsq1 : R₁ ^ 2 = re ^ 2 * Real.sin θ₁ ^ 2 + rm ^ 2 + 2 * re * rm :=
      Real.sq_sqrt (by positivity)
    linarith
  have hdiff_sq2 : (R₂ - re * Real.sin θ₂) * (R₂ + re * Real.sin θ₂) = rm ^ 2 + 2 * re * rm := by
    have hsq2 : R₂ ^ 2 = re ^ 2 * Real.sin θ₂ ^ 2 + rm ^ 2 + 2 * re * rm :=
      Real.sq_sqrt (by positivity)
    linarith
  have hsum_lt : R₁ + re * Real.sin θ₁ < R₂ + re * Real.sin θ₂ := by nlinarith
  have hsum1_pos : 0 < R₁ + re * Real.sin θ₁ := by positivity
  have hprod_pos : 0 < rm ^ 2 + 2 * re * rm := by positivity
  rw [satelliteSlantRange_def, satelliteSlantRange_def]
  have h1 : R₁ - re * Real.sin θ₁ = (rm ^ 2 + 2 * re * rm) / (R₁ + re * Real.sin θ₁) :=
    eq_div_of_mul_eq hsum1_pos.ne' hdiff_sq1
  have h2 : R₂ - re * Real.sin θ₂ = (rm ^ 2 + 2 * re * rm) / (R₂ + re * Real.sin θ₂) :=
    eq_div_of_mul_eq (by positivity) hdiff_sq2
  rw [h1, h2]
  exact div_lt_div_of_pos_left hprod_pos hsum1_pos hsum_lt

/-! ### Free-Space Large-Scale Path Loss -/

/-- Free-space large-scale channel gain `l(dₙ) = G_T * (c / (4 * π * f_c)) ^ 2 * dₙ ^ (-α₁)`
on the satellite-to-user and satellite-to-RIS links. -/
def satLargeScaleFading (GT c fc dn α₁ : ℝ) : ℝ :=
  GT * (c / (4 * Real.pi * fc)) ^ 2 * dn ^ (-α₁)

/-- Defining formula for `satLargeScaleFading`. -/
theorem satLargeScaleFading_def (GT c fc dn α₁ : ℝ) :
    satLargeScaleFading GT c fc dn α₁ =
      GT * (c / (4 * Real.pi * fc)) ^ 2 * dn ^ (-α₁) :=
  by rfl

/-- Free-space large-scale channel gain `l(d_RU) = (c / (4 * π * f_c)) ^ 2 * d_RU ^ (-α₂)`
on the RIS-to-user link. -/
def risUserLargeScaleFading (c fc dRU α₂ : ℝ) : ℝ :=
  (c / (4 * Real.pi * fc)) ^ 2 * dRU ^ (-α₂)

/-- Defining formula for `risUserLargeScaleFading`. -/
theorem risUserLargeScaleFading_def (c fc dRU α₂ : ℝ) :
    risUserLargeScaleFading c fc dRU α₂ =
      (c / (4 * Real.pi * fc)) ^ 2 * dRU ^ (-α₂) :=
  by rfl

/-- Combined cascaded large-scale and spread-spectrum power gain
`γ = l(d) * l(d_RU) * p * g_sp` in the RIS-aided INAC link. -/
def effectiveCascadedGain (ld ldRU p gsp : ℝ) : ℝ :=
  ld * ldRU * p * gsp

/-- Defining formula for `effectiveCascadedGain`. -/
theorem effectiveCascadedGain_def (ld ldRU p gsp : ℝ) :
    effectiveCascadedGain ld ldRU p gsp = ld * ldRU * p * gsp :=
  by rfl

/-- Positivity of the satellite-to-user/RIS large-scale fading gain. -/
theorem satLargeScaleFading_pos {GT c fc dn α₁ : ℝ}
    (hGT : 0 < GT) (hc : 0 < c) (hfc : 0 < fc) (hdn : 0 < dn) :
    0 < satLargeScaleFading GT c fc dn α₁ := by
  rw [satLargeScaleFading_def]
  positivity

/-- Positivity of the RIS-to-user large-scale fading gain. -/
theorem risUserLargeScaleFading_pos {c fc dRU α₂ : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hdRU : 0 < dRU) :
    0 < risUserLargeScaleFading c fc dRU α₂ := by
  rw [risUserLargeScaleFading_def]
  positivity

/-- Positivity of the cascaded large-scale power gain `γ = l(d) * l(d_RU) * p * g_sp`. -/
theorem effectiveCascadedGain_pos {ld ldRU p gsp : ℝ}
    (hld : 0 < ld) (hldRU : 0 < ldRU) (hp : 0 < p) (hgsp : 0 < gsp) :
    0 < effectiveCascadedGain ld ldRU p gsp := by
  rw [effectiveCascadedGain_def]
  positivity

/-! ### Rician Small-Scale Fading Decomposition -/

/-- Rician small-scale fading channel `√(K / (K + 1)) * hLoS + √(1 / (K + 1)) * hNLoS`
with Rician K-factor `K ≥ 0`. -/
def ricianChannel (K : ℝ) (hLoS hNLoS : ℂ) : ℂ :=
  (√(K / (K + 1)) : ℂ) * hLoS + (√(1 / (K + 1)) : ℂ) * hNLoS

/-- Defining formula for `ricianChannel`. -/
theorem ricianChannel_def (K : ℝ) (hLoS hNLoS : ℂ) :
    ricianChannel K hLoS hNLoS =
      (√(K / (K + 1)) : ℂ) * hLoS + (√(1 / (K + 1)) : ℂ) * hNLoS :=
  by rfl

/-- Vector Rician small-scale fading channel across `L` RIS elements. -/
def ricianChannelVec {L : ℕ} (K : ℝ) (hLoS hNLoS : Fin L → ℂ) : Fin L → ℂ :=
  fun l => ricianChannel K (hLoS l) (hNLoS l)

/-- Defining formula for `ricianChannelVec`. -/
theorem ricianChannelVec_def {L : ℕ} (K : ℝ) (hLoS hNLoS : Fin L → ℂ) (l : Fin L) :
    ricianChannelVec K hLoS hNLoS l = ricianChannel K (hLoS l) (hNLoS l) :=
  by rfl

/-- Power normalization of Rician small-scale fading: when `K ≥ 0`, `‖hLoS‖ = 1`, and `hNLoS`
has zero mean and unit second moment on a probability space, the Rician channel has unit average
squared magnitude `∫ ω, ‖ricianChannel K hLoS (hNLoS ω)‖ ^ 2 ∂P = 1`. -/
theorem integral_norm_sq_ricianChannel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℝ} (hK : 0 ≤ K) {hLoS : ℂ} (hhLoS : ‖hLoS‖ = 1)
    {hNLoS : Ω → ℂ} (hint1 : Integrable hNLoS P)
    (hint2 : Integrable (fun ω => ‖hNLoS ω‖ ^ 2) P)
    (hmean : ∫ ω, hNLoS ω ∂P = 0) (hvar : ∫ ω, ‖hNLoS ω‖ ^ 2 ∂P = 1) :
    ∫ ω, ‖ricianChannel K hLoS (hNLoS ω)‖ ^ 2 ∂P = 1 := by
  set a : ℝ := √(K / (K + 1))
  set b : ℝ := √(1 / (K + 1))
  have ha2 : a ^ 2 = K / (K + 1) := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = 1 / (K + 1) := Real.sq_sqrt (by positivity)
  have hexp : ∀ ω, ‖ricianChannel K hLoS (hNLoS ω)‖ ^ 2 =
      a ^ 2 + 2 * a * b * ((starRingEnd ℂ hLoS * hNLoS ω).re) + b ^ 2 * ‖hNLoS ω‖ ^ 2 := by
    intro ω
    have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    have hlo : hLoS * starRingEnd ℂ hLoS = 1 := by
      rw [← Complex.ofReal_one, ← one_pow 2, ← hhLoS, hnorm_sq hLoS]
    have hcross : (hLoS * starRingEnd ℂ (hNLoS ω)).re = (starRingEnd ℂ hLoS * hNLoS ω).re := by
      have hconj : starRingEnd ℂ (hLoS * starRingEnd ℂ (hNLoS ω)) =
          starRingEnd ℂ hLoS * hNLoS ω := by
        simp [mul_comm]
      rw [← hconj, Complex.conj_re]
    rw [ricianChannel_def, ← Complex.ofReal_inj]
    rw [hnorm_sq]
    simp only [map_add, map_mul, Complex.conj_ofReal]
    calc ((a : ℂ) * hLoS + (b : ℂ) * hNLoS ω) *
          ((a : ℂ) * starRingEnd ℂ hLoS + (b : ℂ) * starRingEnd ℂ (hNLoS ω))
        = (a ^ 2 : ℂ) * (hLoS * starRingEnd ℂ hLoS) +
            ((a * b : ℝ) : ℂ) * (hLoS * starRingEnd ℂ (hNLoS ω) +
              starRingEnd ℂ hLoS * hNLoS ω) +
            (b ^ 2 : ℂ) * (hNLoS ω * starRingEnd ℂ (hNLoS ω)) := by
          push_cast
          ring
      _ = ((a ^ 2 + 2 * a * b * (starRingEnd ℂ hLoS * hNLoS ω).re +
              b ^ 2 * ‖hNLoS ω‖ ^ 2 : ℝ) : ℂ) := by
          rw [hlo, ← hnorm_sq (hNLoS ω), ← Complex.ofReal_pow a, ← Complex.ofReal_pow b, mul_one]
          apply Complex.ext
          · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.conj_re, Complex.conj_im, hcross]
            ring
          · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.conj_re, Complex.conj_im]
            ring
  simp_rw [hexp]
  have hint_cross : Integrable (fun ω => (starRingEnd ℂ hLoS * hNLoS ω).re) P :=
    Complex.reCLM.integrable_comp (hint1.const_mul (starRingEnd ℂ hLoS))
  have hint_sum1 : Integrable (fun ω => a ^ 2 + 2 * a * b * (starRingEnd ℂ hLoS * hNLoS ω).re) P :=
    (integrable_const (a ^ 2)).add (hint_cross.const_mul (2 * a * b))
  rw [integral_add hint_sum1 (hint2.const_mul (b ^ 2)),
    integral_add (integrable_const (a ^ 2)) (hint_cross.const_mul (2 * a * b)),
    integral_const, smul_eq_mul, probReal_univ, one_mul,
    integral_const_mul, integral_const_mul, hvar]
  have hcross_zero : ∫ ω, (starRingEnd ℂ hLoS * hNLoS ω).re ∂P = 0 := by
    simp_rw [← RCLike.re_eq_complex_re]
    rw [integral_re (hint1.const_mul (starRingEnd ℂ hLoS)), integral_const_mul, hmean, mul_zero,
      RCLike.zero_re]
  rw [hcross_zero, mul_zero, add_zero, mul_one, ha2, hb2]
  have hK1 : K + 1 ≠ 0 := by linarith
  field_simp

/-! ### Received Signal & Co-Phased RIS Passive Beamforming -/

/-- Diagonal RIS reflection matrix `Φ = diag(β₁ exp(j θ₁), ..., β_L exp(j θ_L))`. -/
def risReflectionDiag {L : ℕ} (β θ : Fin L → ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.diagonal fun l => (β l : ℂ) * Complex.exp (Complex.I * (θ l : ℂ))

/-- Defining formula for `risReflectionDiag`. -/
theorem risReflectionDiag_def {L : ℕ} (β θ : Fin L → ℝ) :
    risReflectionDiag β θ =
      Matrix.diagonal fun l => (β l : ℂ) * Complex.exp (Complex.I * (θ l : ℂ)) :=
  by rfl

/-- Effective cascaded complex small-scale channel `G_r * Φ * H_r` through an `L`-element RIS
with reflection amplitudes `β` and phase shifts `θ`. -/
def risEffectiveComplexGain {L : ℕ} (gr hr : Fin L → ℂ) (β θ : Fin L → ℝ) : ℂ :=
  ∑ l : Fin L, gr l * ((β l : ℂ) * Complex.exp (Complex.I * (θ l : ℂ))) * hr l

/-- Defining formula for `risEffectiveComplexGain`. -/
theorem risEffectiveComplexGain_def {L : ℕ} (gr hr : Fin L → ℂ) (β θ : Fin L → ℝ) :
    risEffectiveComplexGain gr hr β θ =
      ∑ l : Fin L, gr l * ((β l : ℂ) * Complex.exp (Complex.I * (θ l : ℂ))) * hr l :=
  by rfl

/-- Matrix-vector quadratic form identity
`G_r ⬝ᵥ (Φ *ᵥ H_r) = risEffectiveComplexGain gr hr β θ`. -/
theorem dotProduct_risReflectionDiag_mulVec {L : ℕ} (gr hr : Fin L → ℂ) (β θ : Fin L → ℝ) :
    dotProduct gr ((risReflectionDiag β θ).mulVec hr) =
      risEffectiveComplexGain gr hr β θ := by
  rw [risReflectionDiag_def, risEffectiveComplexGain_def]
  simp [dotProduct, Matrix.mulVec_diagonal, mul_assoc]

/-- Received baseband signal at the INAC user:
`y = (G_r Φ H_r) * l(d) * l(d_RU) * p * g_sp * s + N₀`. -/
def inacReceivedSignal {L : ℕ} (gr hr : Fin L → ℂ) (β θ : Fin L → ℝ)
    (ld ldRU p gsp : ℝ) (s N₀ : ℂ) : ℂ :=
  risEffectiveComplexGain gr hr β θ * ((ld * ldRU * p * gsp : ℝ) : ℂ) * s + N₀

/-- Defining formula for `inacReceivedSignal`. -/
theorem inacReceivedSignal_def {L : ℕ} (gr hr : Fin L → ℂ) (β θ : Fin L → ℝ)
    (ld ldRU p gsp : ℝ) (s N₀ : ℂ) :
    inacReceivedSignal gr hr β θ ld ldRU p gsp s N₀ =
      risEffectiveComplexGain gr hr β θ * ((ld * ldRU * p * gsp : ℝ) : ℂ) * s + N₀ :=
  by rfl

/-- Coherent amplitude upper bound: for any nonnegative RIS reflection amplitudes `β l ≥ 0` and
arbitrary phase shifts `θ l ∈ ℝ`, the cascaded RIS channel gain satisfies
`‖G_r Φ H_r‖ ≤ ∑ l, β l * ‖h_{r,l}‖ * ‖g_{r,l}‖`. -/
theorem norm_risEffectiveComplexGain_le {L : ℕ} (gr hr : Fin L → ℂ)
    {β : Fin L → ℝ} (hβ : ∀ l, 0 ≤ β l) (θ : Fin L → ℝ) :
    ‖risEffectiveComplexGain gr hr β θ‖ ≤ ∑ l : Fin L, β l * ‖hr l‖ * ‖gr l‖ := by
  rw [risEffectiveComplexGain_def]
  refine (norm_sum_le _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hβ l),
    mul_comm Complex.I (θ l : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
  ring

/-- Elementwise cascaded complex channel product vector `l ↦ gr l * hr l` across the `L` RIS
elements. -/
def risCascadedChannelVec {L : ℕ} (gr hr : Fin L → ℂ) : Fin L → ℂ :=
  fun l => gr l * hr l

/-- Defining formula for `risCascadedChannelVec`. -/
theorem risCascadedChannelVec_def {L : ℕ} (gr hr : Fin L → ℂ) :
    risCascadedChannelVec gr hr = fun l => gr l * hr l :=
  by rfl

@[simp]
theorem risCascadedChannelVec_apply {L : ℕ} (gr hr : Fin L → ℂ) (l : Fin L) :
    risCascadedChannelVec gr hr l = gr l * hr l :=
  by rfl

/-- Co-phased RIS passive beamforming phase design `θ_l = θ_d - arg(g_{r,l} * h_{r,l})`
aligning all `L` reflected paths to a common objective phase `θ_d`. -/
def cophasedPhaseShift {L : ℕ} (gr hr : Fin L → ℂ) (θd : ℝ) : Fin L → ℝ :=
  fun l => θd - Complex.arg (risCascadedChannelVec gr hr l)

/-- Defining formula for `cophasedPhaseShift`. -/
theorem cophasedPhaseShift_def {L : ℕ} (gr hr : Fin L → ℂ) (θd : ℝ) (l : Fin L) :
    cophasedPhaseShift gr hr θd l = θd - Complex.arg (gr l * hr l) :=
  by rfl

@[simp]
theorem cophasedPhaseShift_apply {L : ℕ} (gr hr : Fin L → ℂ) (θd : ℝ) (l : Fin L) :
    cophasedPhaseShift gr hr θd l = θd - Complex.arg (gr l * hr l) :=
  by rfl

/-- Under co-phased passive beamforming `θ = cophasedPhaseShift gr hr θd`, the effective
complex channel equals `exp(j θ_d) * ∑ l, β l * ‖h_{r,l}‖ * ‖g_{r,l}‖`. -/
theorem risEffectiveComplexGain_cophased {L : ℕ} (gr hr : Fin L → ℂ) (β : Fin L → ℝ) (θd : ℝ) :
    risEffectiveComplexGain gr hr β (cophasedPhaseShift gr hr θd) =
      Complex.exp (Complex.I * (θd : ℂ)) *
        ((∑ l : Fin L, β l * ‖hr l‖ * ‖gr l‖ : ℝ) : ℂ) := by
  rw [risEffectiveComplexGain_def]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [cophasedPhaseShift_def]
  have harg : (gr l * hr l) *
      Complex.exp (Complex.I * ((θd - Complex.arg (gr l * hr l) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θd : ℂ)) * (‖gr l * hr l‖ : ℂ) := by
    have hdecomp : (‖gr l * hr l‖ : ℂ) *
        Complex.exp ((Complex.arg (gr l * hr l) : ℂ) * Complex.I) = gr l * hr l :=
      Complex.norm_mul_exp_arg_mul_I (gr l * hr l)
    calc (gr l * hr l) * Complex.exp (Complex.I * ((θd - Complex.arg (gr l * hr l) : ℝ) : ℂ))
        = (‖gr l * hr l‖ : ℂ) * Complex.exp ((Complex.arg (gr l * hr l) : ℂ) * Complex.I) *
            Complex.exp (Complex.I * ((θd - Complex.arg (gr l * hr l) : ℝ) : ℂ)) := by
          rw [hdecomp]
      _ = (‖gr l * hr l‖ : ℂ) * (Complex.exp ((Complex.arg (gr l * hr l) : ℂ) * Complex.I) *
            Complex.exp (Complex.I * ((θd - Complex.arg (gr l * hr l) : ℝ) : ℂ))) := by
          ring
      _ = (‖gr l * hr l‖ : ℂ) * Complex.exp (Complex.I * (θd : ℂ)) := by
          rw [← Complex.exp_add]
          congr 2
          push_cast
          ring
      _ = Complex.exp (Complex.I * (θd : ℂ)) * (‖gr l * hr l‖ : ℂ) := by
          ring
  calc gr l * ((β l : ℂ) * Complex.exp (Complex.I * ((θd - Complex.arg (gr l * hr l) : ℝ) : ℂ))) *
        hr l
      = (β l : ℂ) * ((gr l * hr l) *
          Complex.exp (Complex.I * ((θd - Complex.arg (gr l * hr l) : ℝ) : ℂ))) := by
        ring
    _ = (β l : ℂ) * (Complex.exp (Complex.I * (θd : ℂ)) * (‖gr l * hr l‖ : ℂ)) := by
        rw [harg]
    _ = Complex.exp (Complex.I * (θd : ℂ)) * ((β l : ℂ) * (‖hr l‖ : ℂ) * (‖gr l‖ : ℂ)) := by
        rw [norm_mul, mul_comm ‖gr l‖ ‖hr l‖]
        push_cast
        ring

/-- Optimality of co-phased passive beamforming: for `β l ≥ 0`, `cophasedPhaseShift gr hr θd`
achieves the triangle-inequality maximum `∑ l, β l * ‖h_{r,l}‖ * ‖g_{r,l}‖`. -/
theorem norm_risEffectiveComplexGain_cophased {L : ℕ} (gr hr : Fin L → ℂ)
    {β : Fin L → ℝ} (hβ : ∀ l, 0 ≤ β l) (θd : ℝ) :
    ‖risEffectiveComplexGain gr hr β (cophasedPhaseShift gr hr θd)‖ =
      ∑ l : Fin L, β l * ‖hr l‖ * ‖gr l‖ := by
  rw [risEffectiveComplexGain_cophased, norm_mul, mul_comm Complex.I (θd : ℂ),
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  exact Real.norm_of_nonneg (Finset.sum_nonneg fun l _ => by positivity [hβ l])

/-- Unit-modulus RIS specialization (`β = fun _ => 1`): co-phased passive beamforming attains
`‖G_r Φ H_r‖ = ∑ l, ‖h_{r,l}‖ * ‖g_{r,l}‖`. -/
theorem norm_risEffectiveComplexGain_cophased_unit {L : ℕ} (gr hr : Fin L → ℂ) (θd : ℝ) :
    ‖risEffectiveComplexGain gr hr (fun _ => 1) (cophasedPhaseShift gr hr θd)‖ =
      ∑ l : Fin L, ‖hr l‖ * ‖gr l‖ := by
  simpa only [one_mul] using
    norm_risEffectiveComplexGain_cophased gr hr (β := fun _ => 1) (fun _ => zero_le_one) θd

/-- Square-law RIS gain in the pure LoS unit-modulus regime (`‖h_{r,l}‖ = ‖g_{r,l}‖ = 1` and
`β_l = 1`): co-phased passive beamforming yields effective power gain `L ^ 2`. -/
theorem norm_sq_risEffectiveComplexGain_cophased_unit {L : ℕ} (gr hr : Fin L → ℂ)
    (hgr : ∀ l, ‖gr l‖ = 1) (hhr : ∀ l, ‖hr l‖ = 1) (θd : ℝ) :
    ‖risEffectiveComplexGain gr hr (fun _ => 1) (cophasedPhaseShift gr hr θd)‖ ^ 2 =
      (L : ℝ) ^ 2 := by
  rw [norm_risEffectiveComplexGain_cophased_unit]
  simp [hgr, hhr]

/-- Principal `[0, 2 * π)`-valued co-phased RIS phase shift
`toIcoMod Real.two_pi_pos 0 (θ_d - arg(g_{r,l} * h_{r,l}))`. -/
def cophasedPhaseShiftMod2Pi {L : ℕ} (gr hr : Fin L → ℂ) (θd : ℝ) : Fin L → ℝ :=
  fun l => toIcoMod Real.two_pi_pos 0 (cophasedPhaseShift gr hr θd l)

/-- Defining formula for `cophasedPhaseShiftMod2Pi`. -/
theorem cophasedPhaseShiftMod2Pi_def {L : ℕ} (gr hr : Fin L → ℂ) (θd : ℝ) (l : Fin L) :
    cophasedPhaseShiftMod2Pi gr hr θd l =
      toIcoMod Real.two_pi_pos 0 (cophasedPhaseShift gr hr θd l) :=
  by rfl

/-- Every normalized RIS phase shift `cophasedPhaseShiftMod2Pi gr hr θd l` lies in `[0, 2 * π)`. -/
theorem cophasedPhaseShiftMod2Pi_mem_Ico {L : ℕ} (gr hr : Fin L → ℂ) (θd : ℝ) (l : Fin L) :
    cophasedPhaseShiftMod2Pi gr hr θd l ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [cophasedPhaseShiftMod2Pi_def]
  simpa only [zero_add] using
    toIcoMod_mem_Ico (a := (0 : ℝ)) Real.two_pi_pos (cophasedPhaseShift gr hr θd l)

/-- Reducing co-phased RIS phase shifts modulo `2 * π` into `[0, 2 * π)` leaves the effective
cascaded complex channel gain unchanged. -/
theorem risEffectiveComplexGain_cophasedMod2Pi {L : ℕ} (gr hr : Fin L → ℂ)
    (β : Fin L → ℝ) (θd : ℝ) :
    risEffectiveComplexGain gr hr β (cophasedPhaseShiftMod2Pi gr hr θd) =
      risEffectiveComplexGain gr hr β (cophasedPhaseShift gr hr θd) := by
  rw [risEffectiveComplexGain_def, risEffectiveComplexGain_def]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [cophasedPhaseShiftMod2Pi_def]
  set x : ℝ := cophasedPhaseShift gr hr θd l
  have hexp : Complex.exp (Complex.I * ((toIcoMod Real.two_pi_pos 0 x : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (x : ℂ)) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-toIcoDiv Real.two_pi_pos 0 x, ?_⟩
    have hadd := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 x
    rw [zsmul_eq_mul] at hadd
    have hsub : toIcoMod Real.two_pi_pos 0 x =
        x - (toIcoDiv Real.two_pi_pos 0 x : ℝ) * (2 * Real.pi) := by linarith
    rw [hsub]
    push_cast
    ring
  rw [hexp]

/-! ### CO-INAC and NO-INAC Signal-to-Interference-Plus-Noise Ratios -/

/-- CO-INAC navigation (multi-cast) SINR `(αM ^ 2 * hSq * γ) / (αU ^ 2 * hSq * γ + ρSq)`
decoded first under successive interference cancellation. -/
def sinrCoNav (αM αU hSq γ ρSq : ℝ) : ℝ :=
  (αM ^ 2 * hSq * γ) / (αU ^ 2 * hSq * γ + ρSq)

/-- Defining formula for `sinrCoNav`. -/
theorem sinrCoNav_def (αM αU hSq γ ρSq : ℝ) :
    sinrCoNav αM αU hSq γ ρSq = (αM ^ 2 * hSq * γ) / (αU ^ 2 * hSq * γ + ρSq) :=
  by rfl

/-- CO-INAC communication (uni-cast) SINR `(αU ^ 2 * hSq * γ) / ρSq` after cancelling the
multi-cast navigation signal. -/
def sinrCoComm (αU hSq γ ρSq : ℝ) : ℝ :=
  (αU ^ 2 * hSq * γ) / ρSq

/-- Defining formula for `sinrCoComm`. -/
theorem sinrCoComm_def (αU hSq γ ρSq : ℝ) :
    sinrCoComm αU hSq γ ρSq = (αU ^ 2 * hSq * γ) / ρSq :=
  by rfl

/-- NO-INAC communication (uni-cast) SINR `(αU ^ 2 * hSq * γ) / (αM ^ 2 * hSq * γ + ρSq)`
decoded first under successive interference cancellation. -/
def sinrNoComm (αM αU hSq γ ρSq : ℝ) : ℝ :=
  (αU ^ 2 * hSq * γ) / (αM ^ 2 * hSq * γ + ρSq)

/-- Defining formula for `sinrNoComm`. -/
theorem sinrNoComm_def (αM αU hSq γ ρSq : ℝ) :
    sinrNoComm αM αU hSq γ ρSq = (αU ^ 2 * hSq * γ) / (αM ^ 2 * hSq * γ + ρSq) :=
  by rfl

/-- NO-INAC navigation (multi-cast) SINR `(αM ^ 2 * hSq * γ) / ρSq` after cancelling the
uni-cast communication signal. -/
def sinrNoNav (αM hSq γ ρSq : ℝ) : ℝ :=
  (αM ^ 2 * hSq * γ) / ρSq

/-- Defining formula for `sinrNoNav`. -/
theorem sinrNoNav_def (αM hSq γ ρSq : ℝ) :
    sinrNoNav αM hSq γ ρSq = (αM ^ 2 * hSq * γ) / ρSq :=
  by rfl

/-- CO/NO duality for the first-stage SIC SINR: swapping `αM` and `αU`. -/
theorem sinrNoComm_eq_sinrCoNav (αM αU hSq γ ρSq : ℝ) :
    sinrNoComm αM αU hSq γ ρSq = sinrCoNav αU αM hSq γ ρSq :=
  by rfl

/-- CO/NO duality for the second-stage post-SIC SINR: replacing `αM` with `αU`. -/
theorem sinrNoNav_eq_sinrCoComm (αM hSq γ ρSq : ℝ) :
    sinrNoNav αM hSq γ ρSq = sinrCoComm αM hSq γ ρSq :=
  by rfl

/-- Nonnegativity of `sinrCoNav` for `0 ≤ hSq`, `0 ≤ γ`, and `0 ≤ ρSq`. -/
theorem sinrCoNav_nonneg (αM αU : ℝ) {hSq γ ρSq : ℝ}
    (hh : 0 ≤ hSq) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρSq) :
    0 ≤ sinrCoNav αM αU hSq γ ρSq := by
  rw [sinrCoNav_def]
  positivity

/-- Nonnegativity of `sinrCoComm` for `0 ≤ hSq`, `0 ≤ γ`, and `0 ≤ ρSq`. -/
theorem sinrCoComm_nonneg (αU : ℝ) {hSq γ ρSq : ℝ}
    (hh : 0 ≤ hSq) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρSq) :
    0 ≤ sinrCoComm αU hSq γ ρSq := by
  rw [sinrCoComm_def]
  positivity

/-- Nonnegativity of `sinrNoComm` for `0 ≤ hSq`, `0 ≤ γ`, and `0 ≤ ρSq`. -/
theorem sinrNoComm_nonneg (αM αU : ℝ) {hSq γ ρSq : ℝ}
    (hh : 0 ≤ hSq) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρSq) :
    0 ≤ sinrNoComm αM αU hSq γ ρSq :=
  sinrCoNav_nonneg αU αM hh hγ hρ

/-- Nonnegativity of `sinrNoNav` for `0 ≤ hSq`, `0 ≤ γ`, and `0 ≤ ρSq`. -/
theorem sinrNoNav_nonneg (αM : ℝ) {hSq γ ρSq : ℝ}
    (hh : 0 ≤ hSq) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρSq) :
    0 ≤ sinrNoNav αM hSq γ ρSq :=
  sinrCoComm_nonneg αM hh hγ hρ

end Papers.arxiv_2305_09328
