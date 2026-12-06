module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Shehab, Abdullateef Almohamad,
   Mohamed Elsayed, Ahmed Badawy, Tamer Khattab, Nizar Zorba, Mazen Hasna, Daniele Trinchero,
   "Terahertz Multiple Access: A Deep Reinforcement Learning Controlled Multihop IRS Topology",
   arXiv:2303.09476 (v1), https://arxiv.org/abs/2303.09476v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.RadioPropagation.SlantPath
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Cascaded IRS Terahertz Multiple Access: System and Channel Definitions

Canonical definitions and basic algebraic API for the dual-hop cascaded intelligent reflecting
surface (IRS) terahertz uplink system model, channel models, antenna and free-space path-loss
expressions, per-unit reflected powers, total received power, signal-to-interference-plus-noise
ratio ($\mathrm{SINR}$), and achievable sum rate.

## Main declarations

* `Papers.arxiv_2303_09476.phaseShiftVec`,
  `Papers.arxiv_2303_09476.phaseShiftMatrix`,
  `Papers.arxiv_2303_09476.IsUnitModulusReflection`:
  IRS element phase-shift vectors $e^{-j\theta_i}$, diagonal reflection matrices
  $\mathbf{\Phi}_M, \mathbf{\Phi}_N$, and constant-modulus constraint $|\phi_i|^2 = 1$.
* `Papers.arxiv_2303_09476.linkPhaseShift`,
  `Papers.arxiv_2303_09476.linkPhaseShift_wavelength`,
  `Papers.arxiv_2303_09476.ricianChannel`,
  `Papers.arxiv_2303_09476.expSpatialCorrMatrix`,
  `Papers.arxiv_2303_09476.expSpatialCorrMatrixComplex`:
  propagation phase shifts (via canonical `RadioPropagation.wavelength`), Rician LOS/NLOS channel
  combinations, and exponential spatial correlation covariance matrices.
* `Papers.arxiv_2303_09476.parabolicAntennaGain`,
  `Papers.arxiv_2303_09476.parabolicAntennaGainSq`,
  `Papers.arxiv_2303_09476.parabolicPeakGain`,
  `Papers.arxiv_2303_09476.ruGain`,
  `Papers.arxiv_2303_09476.fsplUserToIrs2`,
  `Papers.arxiv_2303_09476.fsplIrs1ToRx`,
  `Papers.arxiv_2303_09476.totalFSPL`,
  `Papers.arxiv_2303_09476.totalPathLoss`:
  antenna gains, reflecting-unit radiation patterns, free-space path loss, and total path loss.
* `Papers.arxiv_2303_09476.transmittedSignal`,
  `Papers.arxiv_2303_09476.cascadedChannelScalar`,
  `Papers.arxiv_2303_09476.receivedSignal`,
  `Papers.arxiv_2303_09476.reflectedPowerIRS1`,
  `Papers.arxiv_2303_09476.reflectedPowerIRS2`,
  `Papers.arxiv_2303_09476.capturedPowerRx`,
  `Papers.arxiv_2303_09476.receivedPowerPolarGeneral`,
  `Papers.arxiv_2303_09476.receivedPowerPolar`,
  `Papers.arxiv_2303_09476.receivedPowerMatrix`:
  transmitted/received signals, cascaded channel matrix product, per-RU reflected powers, and
  polar vs. matrix expressions for total received power.
* `Papers.arxiv_2303_09476.userSINR`,
  `Papers.arxiv_2303_09476.userRate`,
  `Papers.arxiv_2303_09476.sumRate`:
  multi-user $\mathrm{SINR}$ and achievable base-2 rates.

## Source correspondence

* `main.tex` (`arXiv:2303.09476v1`):
  Section II (`main.tex:290-435`, eqs. `(1)`–`(14)`), Section III-A (`main.tex:463-520`, rate,
  $\mathrm{SINR}$, per-RU reflected/captured powers, and total received power displays),
  Section III-B (`main.tex:522-530`, desired-user rate maximization), Section IV
  (`main.tex:692-710`, sum rate and sum-rate maximization).

## Formalization Notes

* Equation `(16)` (`main.tex:468`) writes $P^k_{\mathrm{Rx}}$ inside the interference sum
  $\sum_{i \ne k}$ instead of $P^i_{\mathrm{Rx}}$ (already corrected in eq. `(23)`, `main.tex:519`).
* Equation `(7)` (`main.tex:353`) omits the square present in the peak gain `(8)` (`main.tex:362`);
  both `parabolicAntennaGain` (literal off-boresight expression) and `parabolicAntennaGainSq`
  (squared pattern matching peak gain at boresight) are formalized. Equation `(6)` (`main.tex:332`)
  omits $j$ in the complex exponential phase factor; both `expSpatialCorrMatrix` and
  `expSpatialCorrMatrixComplex` are formalized.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_09476

open PaperLib
open scoped Matrix

/-! ### 1. Phase-Shift Vectors, Reflection Matrices, and Constant-Modulus Constraints -/

section ReflectionMatrices

/-- Complex phase-shift vector `fun i ↦ exp (-I * θ i)` corresponding to real phase shifts
`θ : ι → ℝ`. -/
@[nolint defsWithUnderscore]
def phaseShiftVec {ι : Type*} (θ : ι → ℝ) : ι → ℂ :=
  fun i ↦ Complex.exp (-Complex.I * (θ i : ℂ))

/-- Definitional expansion of `phaseShiftVec`. -/
theorem phaseShiftVec_def {ι : Type*} (θ : ι → ℝ) :
    phaseShiftVec θ = fun i ↦ Complex.exp (-Complex.I * (θ i : ℂ)) := by
  rfl

/-- Evaluation of `phaseShiftVec` at an index `i`. -/
theorem phaseShiftVec_apply {ι : Type*} (θ : ι → ℝ) (i : ι) :
    phaseShiftVec θ i = Complex.exp (-Complex.I * (θ i : ℂ)) := by
  rfl

/-- Every entry of `phaseShiftVec θ` has complex norm `1`. -/
@[simp]
theorem norm_phaseShiftVec {ι : Type*} (θ : ι → ℝ) (i : ι) :
    ‖phaseShiftVec θ i‖ = 1 := by
  rw [phaseShiftVec_apply]
  have h : -Complex.I * (θ i : ℂ) = ((-θ i : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Every entry of `phaseShiftVec θ` has squared modulus `1`. -/
theorem norm_sq_phaseShiftVec {ι : Type*} (θ : ι → ℝ) (i : ι) :
    ‖phaseShiftVec θ i‖ ^ 2 = 1 := by
  rw [norm_phaseShiftVec, one_pow]

/-- Constant-modulus constraint $|\phi_i|^2 = 1$ on an IRS phase-shift vector `φ : ι → ℂ`. -/
@[nolint defsWithUnderscore]
def IsUnitModulusReflection {ι : Type*} (φ : ι → ℂ) : Prop :=
  ∀ i : ι, ‖φ i‖ ^ 2 = 1

/-- Definitional expansion of `IsUnitModulusReflection`. -/
theorem isUnitModulusReflection_def {ι : Type*} (φ : ι → ℂ) :
    IsUnitModulusReflection φ ↔ ∀ i : ι, ‖φ i‖ ^ 2 = 1 := by
  rfl

/-- Equivalent norm-1 characterization of `IsUnitModulusReflection`. -/
theorem isUnitModulusReflection_iff_norm_eq_one {ι : Type*} (φ : ι → ℂ) :
    IsUnitModulusReflection φ ↔ ∀ i : ι, ‖φ i‖ = 1 := by
  rw [isUnitModulusReflection_def]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hsq : ‖φ i‖ ^ 2 = 1 ^ 2 := by simpa using h i
    have h1 : (‖φ i‖ - 1) * (‖φ i‖ + 1) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with hsub | hadd
    · linarith
    · linarith [norm_nonneg (φ i)]
  · rw [h i, one_pow]

/-- Every phase vector `phaseShiftVec θ` satisfies the unit-modulus constraint. -/
theorem isUnitModulusReflection_phaseShiftVec {ι : Type*} (θ : ι → ℝ) :
    IsUnitModulusReflection (phaseShiftVec θ) := by
  rw [isUnitModulusReflection_def]
  intro i
  exact norm_sq_phaseShiftVec θ i

/-- Any unit-modulus reflection vector `φ` is realized as `phaseShiftVec θ` for a choice of
real phase shifts `θ : ι → ℝ`. -/
theorem isUnitModulusReflection_iff_exists_phaseShiftVec {ι : Type*} (φ : ι → ℂ) :
    IsUnitModulusReflection φ ↔ ∃ θ : ι → ℝ, φ = phaseShiftVec θ := by
  constructor
  · intro h
    rw [isUnitModulusReflection_iff_norm_eq_one] at h
    refine ⟨fun i ↦ -Complex.arg (φ i), funext fun i ↦ ?_⟩
    rw [phaseShiftVec_apply]
    have hexp : Complex.exp (-Complex.I * ((-Complex.arg (φ i) : ℝ) : ℂ)) =
        Complex.exp ((Complex.arg (φ i) : ℂ) * Complex.I) := by
      congr 1
      push_cast
      ring
    have hpol := Complex.norm_mul_exp_arg_mul_I (φ i)
    rw [h i, Complex.ofReal_one, one_mul] at hpol
    rw [hexp, hpol]
  · rintro ⟨θ, rfl⟩
    exact isUnitModulusReflection_phaseShiftVec θ

/-- Diagonal IRS phase-shift reflection matrix `Matrix.diagonal (phaseShiftVec θ)`. -/
@[nolint defsWithUnderscore]
def phaseShiftMatrix {ι : Type*} [DecidableEq ι] (θ : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal (phaseShiftVec θ)

/-- Definitional expansion of `phaseShiftMatrix`. -/
theorem phaseShiftMatrix_def {ι : Type*} [DecidableEq ι] (θ : ι → ℝ) :
    phaseShiftMatrix θ = Matrix.diagonal (phaseShiftVec θ) := by
  rfl

/-- Diagonal entry of `phaseShiftMatrix`. -/
@[simp]
theorem phaseShiftMatrix_diag {ι : Type*} [DecidableEq ι] (θ : ι → ℝ) (i : ι) :
    phaseShiftMatrix θ i i = Complex.exp (-Complex.I * (θ i : ℂ)) := by
  simp [phaseShiftMatrix_def, phaseShiftVec_apply]

end ReflectionMatrices

/-! ### 2. Propagation Wavelength, Link Phases, Rician Fading, and Spatial Correlation -/

section ChannelModel

/-- Deterministic propagation phase shift $2\pi r / \lambda$ over path distance `r` at
wavelength `lam`. -/
@[nolint defsWithUnderscore]
def linkPhaseShift (r lam : ℝ) : ℝ := 2 * Real.pi * r / lam

/-- Definitional expansion of `linkPhaseShift`. -/
theorem linkPhaseShift_def (r lam : ℝ) : linkPhaseShift r lam = 2 * Real.pi * r / lam := by rfl

/-- Evaluating `linkPhaseShift` at canonical carrier wavelength `RadioPropagation.wavelength c f`
gives $2\pi r f / c$. -/
theorem linkPhaseShift_wavelength (r c f : ℝ) :
    linkPhaseShift r (RadioPropagation.wavelength c f) = 2 * Real.pi * r * f / c := by
  rw [linkPhaseShift_def, RadioPropagation.wavelength_def, div_div_eq_mul_div]

/-- Rician fading channel $\sqrt{K/(K+1)} \bar{\mathbf{h}} + \sqrt{1/(K+1)} \tilde{\mathbf{h}}$
with Rician factor `K`, line-of-sight component `hLos`, and non-line-of-sight component `hNlos`. -/
@[nolint defsWithUnderscore]
def ricianChannel {m n : Type*} (K : ℝ) (hLos hNlos : Matrix m n ℂ) : Matrix m n ℂ :=
  ((Real.sqrt (K / (K + 1)) : ℝ) : ℂ) • hLos +
    ((Real.sqrt (1 / (K + 1)) : ℝ) : ℂ) • hNlos

/-- Definitional expansion of `ricianChannel`. -/
theorem ricianChannel_def {m n : Type*} (K : ℝ) (hLos hNlos : Matrix m n ℂ) :
    ricianChannel K hLos hNlos =
      ((Real.sqrt (K / (K + 1)) : ℝ) : ℂ) • hLos +
        ((Real.sqrt (1 / (K + 1)) : ℝ) : ℂ) • hNlos := by
  rfl

/-- Entrywise evaluation of `ricianChannel`. -/
@[simp]
theorem ricianChannel_apply {m n : Type*} (K : ℝ) (hLos hNlos : Matrix m n ℂ) (i : m) (j : n) :
    ricianChannel K hLos hNlos i j =
      (Real.sqrt (K / (K + 1)) : ℂ) * hLos i j +
        (Real.sqrt (1 / (K + 1)) : ℂ) * hNlos i j := by
  rfl

/-- The squared LOS and NLOS power weights of `ricianChannel` sum to `1` whenever `0 ≤ K`. -/
theorem ricianChannel_weights_sq_sum {K : ℝ} (hK : 0 ≤ K) :
    Real.sqrt (K / (K + 1)) ^ 2 + Real.sqrt (1 / (K + 1)) ^ 2 = 1 := by
  have hden : 0 < K + 1 := by linarith
  rw [Real.sq_sqrt (div_nonneg hK hden.le), Real.sq_sqrt (div_nonneg zero_le_one hden.le)]
  field_simp [hden.ne']

/-- Exponential spatial correlation matrix entry $\rho^{|m - n|} e^{|m - n| \theta_{i,2}}$
as written in the source paper. -/
@[nolint defsWithUnderscore]
def expSpatialCorrMatrix (M : ℕ) (ρ θi2 : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun m n ↦
    ρ ^ Int.natAbs ((m : ℤ) - (n : ℤ)) *
      Real.exp ((Int.natAbs ((m : ℤ) - (n : ℤ)) : ℝ) * θi2)

/-- Entrywise evaluation of `expSpatialCorrMatrix`. -/
@[simp]
theorem expSpatialCorrMatrix_apply (M : ℕ) (ρ θi2 : ℝ) (m n : Fin M) :
    expSpatialCorrMatrix M ρ θi2 m n =
      ρ ^ Int.natAbs ((m : ℤ) - (n : ℤ)) *
        Real.exp ((Int.natAbs ((m : ℤ) - (n : ℤ)) : ℝ) * θi2) := by
  rfl

/-- Complex exponential spatial correlation matrix $\rho^{|m - n|} e^{j |m - n| \theta_{i,2}}$
with imaginary phase factor. -/
@[nolint defsWithUnderscore]
def expSpatialCorrMatrixComplex (M : ℕ) (ρ θi2 : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun m n ↦
    ((ρ ^ Int.natAbs ((m : ℤ) - (n : ℤ)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((Int.natAbs ((m : ℤ) - (n : ℤ)) : ℝ) : ℂ) * (θi2 : ℂ))

/-- Entrywise evaluation of `expSpatialCorrMatrixComplex`. -/
@[simp]
theorem expSpatialCorrMatrixComplex_apply (M : ℕ) (ρ θi2 : ℝ) (m n : Fin M) :
    expSpatialCorrMatrixComplex M ρ θi2 m n =
      ((ρ ^ Int.natAbs ((m : ℤ) - (n : ℤ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Int.natAbs ((m : ℤ) - (n : ℤ)) : ℝ) : ℂ) * (θi2 : ℂ)) := by
  rfl

/-- The diagonal entries of `expSpatialCorrMatrix` equal `1`. -/
theorem expSpatialCorrMatrix_diag (M : ℕ) (ρ θi2 : ℝ) (m : Fin M) :
    expSpatialCorrMatrix M ρ θi2 m m = 1 := by
  simp

/-- `expSpatialCorrMatrix` is symmetric. -/
theorem expSpatialCorrMatrix_isSymm (M : ℕ) (ρ θi2 : ℝ) :
    (expSpatialCorrMatrix M ρ θi2).IsSymm := by
  ext m n
  simp only [Matrix.transpose_apply, expSpatialCorrMatrix_apply]
  rw [← Int.natAbs_neg ((n : ℤ) - (m : ℤ)), neg_sub]

end ChannelModel

/-! ### 3. Antenna Gains, Reflecting-Unit Gains, and Free-Space Path Loss -/

section PathLoss

/-- Piecewise parabolic directional antenna gain assigning the boresight peak gain
`parabolicPeakGain e D lam` (`e * (Real.pi * D / lam) ^ 2`, eq. `(8)` at `main.tex:362`) when
`Real.sin o = 0` and the literal off-boresight expression
`4 * e * (Complex.besselJ 1 (((Real.pi * D * Real.sin o / lam : ℝ) : ℂ))).re / Real.sin o`
from eq. `(7)` (`main.tex:353`) otherwise. -/
@[nolint defsWithUnderscore]
def parabolicAntennaGain (e D lam o : ℝ) : ℝ :=
  if Real.sin o = 0 then e * (Real.pi * D / lam) ^ 2
  else 4 * e * (Complex.besselJ 1 (((Real.pi * D * Real.sin o / lam : ℝ) : ℂ))).re / Real.sin o

/-- Definitional expansion of `parabolicAntennaGain`. -/
theorem parabolicAntennaGain_def (e D lam o : ℝ) :
    parabolicAntennaGain e D lam o =
      if Real.sin o = 0 then e * (Real.pi * D / lam) ^ 2
      else 4 * e * (Complex.besselJ 1 (((Real.pi * D * Real.sin o / lam : ℝ) : ℂ))).re /
        Real.sin o := by
  rfl

/-- Parabolic antenna boresight maximum gain $e_\varkappa (\pi D_\varkappa / \lambda)^2$. -/
@[nolint defsWithUnderscore]
def parabolicPeakGain (e D lam : ℝ) : ℝ :=
  e * (Real.pi * D / lam) ^ 2

/-- Definitional expansion of `parabolicPeakGain`. -/
theorem parabolicPeakGain_def (e D lam : ℝ) :
    parabolicPeakGain e D lam = e * (Real.pi * D / lam) ^ 2 := by
  rfl

/-- Squared parabolic directional antenna gain assigning `parabolicPeakGain e D lam` at
boresight (`Real.sin o = 0`) and
`4 * e * ((Complex.besselJ 1 (((Real.pi * D * Real.sin o / lam : ℝ) : ℂ))).re / Real.sin o) ^ 2`
otherwise, restoring the square omitted in eq. `(7)` (`main.tex:353`) so that the off-boresight
pattern agrees with eq. `(8)` (`main.tex:362`) in the limit `o → 0`. -/
@[nolint defsWithUnderscore]
def parabolicAntennaGainSq (e D lam o : ℝ) : ℝ :=
  if Real.sin o = 0 then e * (Real.pi * D / lam) ^ 2
  else
    4 * e *
      ((Complex.besselJ 1 (((Real.pi * D * Real.sin o / lam : ℝ) : ℂ))).re / Real.sin o) ^ 2

/-- Definitional expansion of `parabolicAntennaGainSq`. -/
theorem parabolicAntennaGainSq_def (e D lam o : ℝ) :
    parabolicAntennaGainSq e D lam o =
      if Real.sin o = 0 then e * (Real.pi * D / lam) ^ 2
      else
        4 * e *
          ((Complex.besselJ 1 (((Real.pi * D * Real.sin o / lam : ℝ) : ℂ))).re /
            Real.sin o) ^ 2 := by
  rfl

/-- Nonnegativity of `parabolicAntennaGainSq` for nonnegative aperture efficiency `0 ≤ e`. -/
theorem parabolicAntennaGainSq_nonneg {e : ℝ} (he : 0 ≤ e) (D lam o : ℝ) :
    0 ≤ parabolicAntennaGainSq e D lam o := by
  rw [parabolicAntennaGainSq_def]
  split_ifs
  · exact mul_nonneg he (sq_nonneg _)
  · exact mul_nonneg (mul_nonneg (by norm_num) he) (sq_nonneg _)

/-- Reflecting-unit radiation gain $4 \cos(\theta)$ for incident or reflected angle $\theta$. -/
@[nolint defsWithUnderscore]
def ruGain (θ : ℝ) : ℝ := 4 * Real.cos θ

/-- Definitional expansion of `ruGain`. -/
theorem ruGain_def (θ : ℝ) : ruGain θ = 4 * Real.cos θ := by rfl

/-- Nonnegativity of `ruGain θ` for $0 \le \theta \le \pi / 2$. -/
theorem ruGain_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) : 0 ≤ ruGain θ := by
  rw [ruGain_def]
  exact mul_nonneg (by norm_num) (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩)

/-- First-hop free-space path loss $L_{\mathrm{FSPL},k}$ for user $k$ reflected by $\mathrm{IRS}_1$
toward $\mathrm{IRS}_2$. -/
@[nolint defsWithUnderscore]
def fsplUserToIrs2 (lam Gt Gθi1 Gθr1 rtk : ℝ) : ℝ :=
  (lam / (4 * Real.pi)) ^ 2 * (Gt * Gθi1 * Gθr1) / rtk ^ 2

/-- Definitional expansion of `fsplUserToIrs2`. -/
theorem fsplUserToIrs2_def (lam Gt Gθi1 Gθr1 rtk : ℝ) :
    fsplUserToIrs2 lam Gt Gθi1 Gθr1 rtk =
      (lam / (4 * Real.pi)) ^ 2 * (Gt * Gθi1 * Gθr1) / rtk ^ 2 := by
  rfl

/-- Compatibility between `fsplUserToIrs2` at `RadioPropagation.wavelength c f` and canonical
linear free-space path loss `RadioPropagation.fsplLinear c rtk f`. -/
theorem fsplUserToIrs2_eq_div_fsplLinear {c f rtk : ℝ} (hc : c ≠ 0) (hf : f ≠ 0)
    (hr : rtk ≠ 0) (Gt Gθi1 Gθr1 : ℝ) :
    fsplUserToIrs2 (RadioPropagation.wavelength c f) Gt Gθi1 Gθr1 rtk =
      (Gt * Gθi1 * Gθr1) / RadioPropagation.fsplLinear c rtk f := by
  rw [fsplUserToIrs2_def, RadioPropagation.wavelength_def, RadioPropagation.fsplLinear_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Second- and third-hop free-space path loss $L_{\mathrm{FSPL},r}$ between $\mathrm{IRS}_1$ and
the receiver $R_x$. -/
@[nolint defsWithUnderscore]
def fsplIrs1ToRx (lam Gθi2 Gθr2 Gr r2 r3 : ℝ) : ℝ :=
  (lam / (4 * Real.pi)) ^ 4 * (Gθi2 * Gθr2 * Gr) / (r2 ^ 2 * r3 ^ 2)

/-- Definitional expansion of `fsplIrs1ToRx`. -/
theorem fsplIrs1ToRx_def (lam Gθi2 Gθr2 Gr r2 r3 : ℝ) :
    fsplIrs1ToRx lam Gθi2 Gθr2 Gr r2 r3 =
      (lam / (4 * Real.pi)) ^ 4 * (Gθi2 * Gθr2 * Gr) / (r2 ^ 2 * r3 ^ 2) := by
  rfl

/-- Total three-hop free-space path loss $L_{\mathrm{FSPL},\tau,k}$. -/
@[nolint defsWithUnderscore]
def totalFSPL (lam Gt Gθi1 Gθr1 Gθi2 Gθr2 Gr rtk r2 r3 : ℝ) : ℝ :=
  (lam / (4 * Real.pi)) ^ 6 * (Gt * Gθi1 * Gθr1 * Gθi2 * Gθr2 * Gr) /
    (rtk ^ 2 * r2 ^ 2 * r3 ^ 2)

/-- Definitional expansion of `totalFSPL`. -/
theorem totalFSPL_def (lam Gt Gθi1 Gθr1 Gθi2 Gθr2 Gr rtk r2 r3 : ℝ) :
    totalFSPL lam Gt Gθi1 Gθr1 Gθi2 Gθr2 Gr rtk r2 r3 =
      (lam / (4 * Real.pi)) ^ 6 * (Gt * Gθi1 * Gθr1 * Gθi2 * Gθr2 * Gr) /
        (rtk ^ 2 * r2 ^ 2 * r3 ^ 2) := by
  rfl

/-- Total end-to-end path loss/gain $L_{\tau,k} = L_{\mathrm{FSPL},\tau,k} L_{\mathrm{abs},\tau,k}$
incorporating molecular absorption losses. -/
@[nolint defsWithUnderscore]
def totalPathLoss (Lfspl Labs : ℝ) : ℝ := Lfspl * Labs

/-- Definitional expansion of `totalPathLoss`. -/
theorem totalPathLoss_def (Lfspl Labs : ℝ) : totalPathLoss Lfspl Labs = Lfspl * Labs := by rfl

end PathLoss

/-! ### 4. Signals, Cascaded Matrix Channel, Per-RU Power, Received Power, SINR, and Sum Rate -/

section SignalsAndRates

/-- Transmitted signal $x_k = \sqrt{P_t} z_k$ for transmit power `Pt` and unit-power symbol `z`. -/
@[nolint defsWithUnderscore]
def transmittedSignal (Pt : ℝ) (z : ℂ) : ℂ :=
  (Real.sqrt Pt : ℂ) * z

/-- Definitional expansion of `transmittedSignal`. -/
theorem transmittedSignal_def (Pt : ℝ) (z : ℂ) :
    transmittedSignal Pt z = (Real.sqrt Pt : ℂ) * z := by
  rfl

/-- Scalar cascaded end-to-end channel coefficient
$(\mathbf{h}_r^H \mathbf{\Phi}_N \mathbf{H}^H \mathbf{\Phi}_M \mathbf{h}_{t,k}^H)_{0,0}$
for IRS reflection vectors `φM : Fin M → ℂ` and `φN : Fin N → ℂ`. -/
@[nolint defsWithUnderscore]
def cascadedChannelScalar {M N : ℕ}
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) (φM : Fin M → ℂ) (φN : Fin N → ℂ) : ℂ :=
  (hrᴴ * Matrix.diagonal φN * Hᴴ * Matrix.diagonal φM * htᴴ) 0 0

/-- Definitional expansion of `cascadedChannelScalar`. -/
theorem cascadedChannelScalar_def {M N : ℕ}
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) (φM : Fin M → ℂ) (φN : Fin N → ℂ) :
    cascadedChannelScalar hr H ht φM φN =
      (hrᴴ * Matrix.diagonal φN * Hᴴ * Matrix.diagonal φM * htᴴ) 0 0 := by
  rfl

/-- Received signal $y_k = \mathbf{h}_r^H \mathbf{\Phi}_N \mathbf{H}^H \mathbf{\Phi}_M
\mathbf{h}_{t,k}^H x_k + n_0$ for a single user's transmitted signal `x` and additive noise `n₀`. -/
@[nolint defsWithUnderscore]
def receivedSignal {M N : ℕ}
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) (φM : Fin M → ℂ) (φN : Fin N → ℂ) (x n₀ : ℂ) : ℂ :=
  cascadedChannelScalar hr H ht φM φN * x + n₀

/-- Definitional expansion of `receivedSignal`. -/
theorem receivedSignal_def {M N : ℕ}
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) (φM : Fin M → ℂ) (φN : Fin N → ℂ) (x n₀ : ℂ) :
    receivedSignal hr H ht φM φN x n₀ = cascadedChannelScalar hr H ht φM φN * x + n₀ := by
  rfl

/-- Power reflected from the $m$-th reflecting unit of $\mathrm{IRS}_1$. -/
@[nolint defsWithUnderscore]
def reflectedPowerIRS1 (lam Gt Gθi1 Gθr1 rtk Pt : ℝ) (htm αm : ℂ) : ℝ :=
  (lam / (4 * Real.pi)) ^ 2 * (Gt * Gθi1 * Gθr1) / rtk ^ 2 *
    (‖htm‖ ^ 2 * ‖αm‖ ^ 2 * Pt)

/-- Definitional expansion of `reflectedPowerIRS1`. -/
theorem reflectedPowerIRS1_def (lam Gt Gθi1 Gθr1 rtk Pt : ℝ) (htm αm : ℂ) :
    reflectedPowerIRS1 lam Gt Gθi1 Gθr1 rtk Pt htm αm =
      (lam / (4 * Real.pi)) ^ 2 * (Gt * Gθi1 * Gθr1) / rtk ^ 2 *
        (‖htm‖ ^ 2 * ‖αm‖ ^ 2 * Pt) := by
  rfl

/-- Power reflected from the $n$-th reflecting unit of $\mathrm{IRS}_2$ illuminated by the
$m$-th reflecting unit of $\mathrm{IRS}_1$. -/
@[nolint defsWithUnderscore]
def reflectedPowerIRS2 (lam Gt Gθi1 Gθr1 Gθi2 Gθr2 rtk r2 Pt : ℝ)
    (htm αm Hmn αn : ℂ) : ℝ :=
  (lam / (4 * Real.pi)) ^ 4 * (Gt * Gθi1 * Gθr1 * Gθi2 * Gθr2) / (rtk ^ 2 * r2 ^ 2) *
    (‖htm‖ ^ 2 * ‖αm‖ ^ 2 * ‖Hmn‖ ^ 2 * ‖αn‖ ^ 2 * Pt)

/-- Definitional expansion of `reflectedPowerIRS2`. -/
theorem reflectedPowerIRS2_def (lam Gt Gθi1 Gθr1 Gθi2 Gθr2 rtk r2 Pt : ℝ)
    (htm αm Hmn αn : ℂ) :
    reflectedPowerIRS2 lam Gt Gθi1 Gθr1 Gθi2 Gθr2 rtk r2 Pt htm αm Hmn αn =
      (lam / (4 * Real.pi)) ^ 4 * (Gt * Gθi1 * Gθr1 * Gθi2 * Gθr2) / (rtk ^ 2 * r2 ^ 2) *
        (‖htm‖ ^ 2 * ‖αm‖ ^ 2 * ‖Hmn‖ ^ 2 * ‖αn‖ ^ 2 * Pt) := by
  rfl

/-- Power captured at the receiver $R_x$ via the $(m,n)$ reflecting-unit pair. -/
@[nolint defsWithUnderscore]
def capturedPowerRx (lam Gt Gθi1 Gθr1 Gθi2 Gθr2 Gr rtk r2 r3 Pt : ℝ)
    (htm αm Hmn αn hrn : ℂ) : ℝ :=
  totalFSPL lam Gt Gθi1 Gθr1 Gθi2 Gθr2 Gr rtk r2 r3 *
    (‖htm‖ ^ 2 * ‖αm‖ ^ 2 * ‖Hmn‖ ^ 2 * ‖αn‖ ^ 2 * ‖hrn‖ ^ 2 * Pt)

/-- Definitional expansion of `capturedPowerRx`. -/
theorem capturedPowerRx_def (lam Gt Gθi1 Gθr1 Gθi2 Gθr2 Gr rtk r2 r3 Pt : ℝ)
    (htm αm Hmn αn hrn : ℂ) :
    capturedPowerRx lam Gt Gθi1 Gθr1 Gθi2 Gθr2 Gr rtk r2 r3 Pt htm αm Hmn αn hrn =
      totalFSPL lam Gt Gθi1 Gθr1 Gθi2 Gθr2 Gr rtk r2 r3 *
        (‖htm‖ ^ 2 * ‖αm‖ ^ 2 * ‖Hmn‖ ^ 2 * ‖αn‖ ^ 2 * ‖hrn‖ ^ 2 * Pt) := by
  rfl

/-- Polar-form double-sum total received power with general IRS reflection amplitudes `αM, αN`,
channel phases `φt, φH, φr`, IRS phase shifts `η, ψ`, and link phase shifts `Ωk, Ω3`. -/
@[nolint defsWithUnderscore]
def receivedPowerPolarGeneral {M N : ℕ} (L Pt Ωk Ω3 : ℝ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) (αM : Fin M → ℂ) (αN : Fin N → ℂ)
    (φt : Fin M → ℝ) (φH : Fin M → Fin N → ℝ) (φr : Fin N → ℝ)
    (η : Fin M → ℝ) (ψ : Fin N → ℝ) : ℝ :=
  ‖(Real.sqrt L : ℂ) *
    ∑ m : Fin M, ∑ n : Fin N,
      ((‖ht 0 m‖ * ‖αM m‖ * ‖H m n‖ * ‖αN n‖ * ‖hr n 0‖ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((φt m + η m + φH m n + ψ n + φr n + Ωk + Ω3 : ℝ) : ℂ))‖ ^ 2 *
    Pt

/-- Definitional expansion of `receivedPowerPolarGeneral`. -/
theorem receivedPowerPolarGeneral_def {M N : ℕ} (L Pt Ωk Ω3 : ℝ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) (αM : Fin M → ℂ) (αN : Fin N → ℂ)
    (φt : Fin M → ℝ) (φH : Fin M → Fin N → ℝ) (φr : Fin N → ℝ)
    (η : Fin M → ℝ) (ψ : Fin N → ℝ) :
    receivedPowerPolarGeneral L Pt Ωk Ω3 ht H hr αM αN φt φH φr η ψ =
      ‖(Real.sqrt L : ℂ) *
        ∑ m : Fin M, ∑ n : Fin N,
          ((‖ht 0 m‖ * ‖αM m‖ * ‖H m n‖ * ‖αN n‖ * ‖hr n 0‖ : ℝ) : ℂ) *
            Complex.exp (-Complex.I *
              ((φt m + η m + φH m n + ψ n + φr n + Ωk + Ω3 : ℝ) : ℂ))‖ ^ 2 * Pt := by
  rfl

/-- Unit-modulus polar-form double-sum total received power ($|\alpha_m| = |\alpha_n| = 1$). -/
@[nolint defsWithUnderscore]
def receivedPowerPolar {M N : ℕ} (L Pt Ωk Ω3 : ℝ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (hr : Matrix (Fin N) (Fin 1) ℂ)
    (φt : Fin M → ℝ) (φH : Fin M → Fin N → ℝ) (φr : Fin N → ℝ)
    (η : Fin M → ℝ) (ψ : Fin N → ℝ) : ℝ :=
  ‖(Real.sqrt L : ℂ) *
    ∑ m : Fin M, ∑ n : Fin N,
      ((‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((φt m + η m + φH m n + ψ n + φr n + Ωk + Ω3 : ℝ) : ℂ))‖ ^ 2 *
    Pt

/-- Definitional expansion of `receivedPowerPolar`. -/
theorem receivedPowerPolar_def {M N : ℕ} (L Pt Ωk Ω3 : ℝ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (hr : Matrix (Fin N) (Fin 1) ℂ)
    (φt : Fin M → ℝ) (φH : Fin M → Fin N → ℝ) (φr : Fin N → ℝ)
    (η : Fin M → ℝ) (ψ : Fin N → ℝ) :
    receivedPowerPolar L Pt Ωk Ω3 ht H hr φt φH φr η ψ =
      ‖(Real.sqrt L : ℂ) *
        ∑ m : Fin M, ∑ n : Fin N,
          ((‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖ : ℝ) : ℂ) *
            Complex.exp (-Complex.I *
              ((φt m + η m + φH m n + ψ n + φr n + Ωk + Ω3 : ℝ) : ℂ))‖ ^ 2 * Pt := by
  rfl

/-- Matrix-product total received power
$|\sqrt{L_{\tau,k}} e^{-j\Omega_3} \mathbf{h}_r^H \mathbf{\Phi}_N \mathbf{H}^H \mathbf{\Phi}_M
\mathbf{h}_{t,k}^H e^{-j\Omega_k}|^2 P_t$. -/
@[nolint defsWithUnderscore]
def receivedPowerMatrix {M N : ℕ} (L Pt Ωk Ω3 : ℝ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) (φM : Fin M → ℂ) (φN : Fin N → ℂ) : ℝ :=
  ‖(Real.sqrt L : ℂ) * Complex.exp (-Complex.I * (Ω3 : ℂ)) *
    cascadedChannelScalar hr H ht φM φN * Complex.exp (-Complex.I * (Ωk : ℂ))‖ ^ 2 * Pt

/-- Definitional expansion of `receivedPowerMatrix`. -/
theorem receivedPowerMatrix_def {M N : ℕ} (L Pt Ωk Ω3 : ℝ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) (φM : Fin M → ℂ) (φN : Fin N → ℂ) :
    receivedPowerMatrix L Pt Ωk Ω3 hr H ht φM φN =
      ‖(Real.sqrt L : ℂ) * Complex.exp (-Complex.I * (Ω3 : ℂ)) *
        cascadedChannelScalar hr H ht φM φN * Complex.exp (-Complex.I * (Ωk : ℂ))‖ ^ 2 * Pt := by
  rfl

/-- Nonnegativity of `receivedPowerMatrix` whenever `0 ≤ Pt`. -/
theorem receivedPowerMatrix_nonneg {M N : ℕ} (L Pt Ωk Ω3 : ℝ)
    (hr : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (ht : Matrix (Fin 1) (Fin M) ℂ) (φM : Fin M → ℂ) (φN : Fin N → ℂ) (hPt : 0 ≤ Pt) :
    0 ≤ receivedPowerMatrix L Pt Ωk Ω3 hr H ht φM φN := by
  rw [receivedPowerMatrix_def]
  exact mul_nonneg (sq_nonneg _) hPt

/-- Signal-to-interference-plus-noise ratio $\gamma_k = P_{\mathrm{Rx}}^k /
(\sum_{i \ne k} P_{\mathrm{Rx}}^i + \sigma^2)$ for user `k : Fin K`. -/
@[nolint defsWithUnderscore]
def userSINR {K : ℕ} (P : Fin K → ℝ) (σsq : ℝ) (k : Fin K) : ℝ :=
  P k / ((∑ i ∈ Finset.univ.erase k, P i) + σsq)

/-- Definitional expansion of `userSINR`. -/
theorem userSINR_def {K : ℕ} (P : Fin K → ℝ) (σsq : ℝ) (k : Fin K) :
    userSINR P σsq k = P k / ((∑ i ∈ Finset.univ.erase k, P i) + σsq) := by
  rfl

/-- Nonnegativity of `userSINR` when powers are nonnegative and noise variance is positive. -/
theorem userSINR_nonneg {K : ℕ} {P : Fin K → ℝ} {σsq : ℝ}
    (hP : ∀ i : Fin K, 0 ≤ P i) (hσ : 0 < σsq) (k : Fin K) :
    0 ≤ userSINR P σsq k := by
  rw [userSINR_def]
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.erase k, P i := Finset.sum_nonneg fun i _ ↦ hP i
  exact div_nonneg (hP k) (by linarith)

/-- Achievable base-2 data rate $R_k = \log_2(1 + \gamma_k)$ from $\mathrm{SINR}$ $\gamma_k$. -/
@[nolint defsWithUnderscore]
def userRate (γ : ℝ) : ℝ := Real.logb 2 (1 + γ)

/-- Definitional expansion of `userRate`. -/
theorem userRate_def (γ : ℝ) : userRate γ = Real.logb 2 (1 + γ) := by rfl

/-- Nonnegativity of `userRate γ` whenever `0 ≤ γ`. -/
theorem userRate_nonneg {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ userRate γ := by
  rw [userRate_def]
  exact Real.logb_nonneg (by norm_num) (by linarith)

/-- Monotonicity of `userRate` on $(-1, \infty)$. -/
theorem userRate_mono {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hle : γ₁ ≤ γ₂) :
    userRate γ₁ ≤ userRate γ₂ := by
  rw [userRate_def, userRate_def]
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

/-- Sum rate $R_{\mathrm{sum}} = \sum_{k=1}^K \log_2(1 + \gamma_k)$ across all `K` users. -/
@[nolint defsWithUnderscore]
def sumRate {K : ℕ} (P : Fin K → ℝ) (σsq : ℝ) : ℝ :=
  ∑ k : Fin K, userRate (userSINR P σsq k)

/-- Definitional expansion of `sumRate`. -/
theorem sumRate_def {K : ℕ} (P : Fin K → ℝ) (σsq : ℝ) :
    sumRate P σsq = ∑ k : Fin K, userRate (userSINR P σsq k) := by
  rfl

/-- Nonnegativity of `sumRate` when received powers are nonnegative and `0 < σsq`. -/
theorem sumRate_nonneg {K : ℕ} {P : Fin K → ℝ} {σsq : ℝ}
    (hP : ∀ i : Fin K, 0 ≤ P i) (hσ : 0 < σsq) :
    0 ≤ sumRate P σsq := by
  rw [sumRate_def]
  exact Finset.sum_nonneg fun k _ ↦ userRate_nonneg (userSINR_nonneg hP hσ k)

end SignalsAndRates

end Papers.arxiv_2303_09476
