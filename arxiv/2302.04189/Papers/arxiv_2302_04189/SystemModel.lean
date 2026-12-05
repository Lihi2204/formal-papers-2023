module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Yuanwei Liu, Zhaolin Wang,
   Xidong Mu, Jian Chen, "Physical Layer Security in Near-Field Communications",
   arXiv:2302.04189 (v1), https://arxiv.org/abs/2302.04189v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDetDivergence.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Analysis.Matrix.CongruenceDiag
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Near-Field Physical Layer Security: System Model, Spherical-Wave Channels, and Problem Formulation

This module formalizes Section II and the Stage-I relaxation bound of Section III-A of
*Physical Layer Security in Near-Field Communications* (`arXiv:2302.04189v1`):

1. **Hybrid MIMO transmission and unit-modulus phase shifters**:
   - The Rayleigh distance boundary `rayleighDistance` separating near-field spherical-wave and
     far-field planar-wave propagation.
   - The unit-modulus analog phase-shift constraint set `unitModulusSet` of complex numbers of the
     form $\exp(\jmath \vartheta)$ with $\vartheta \in (0, 2\pi]$, together with the exact
     characterization `mem_unitModulusSet_iff_norm_eq_one` ($\mathcal{P} = \{z \in \mathbb{C} \mid
     \lVert z \rVert = 1\}$) and the matrix predicate `IsUnitModulusMatrix`.
   - The effective hybrid beamformer $\mathbf{\tilde{W}} = \mathbf{P}\mathbf{W}$, transmitted
     signal $\mathbf{s} = \mathbf{P}\mathbf{W}\mathbf{x}$, and received signals at the legitimate
     user and eavesdropper.
2. **Mutual information and secrecy capacity**:
   - Positive-definiteness of the MIMO covariance matrix
     $\mathbf{I} + \mathbf{A}\mathbf{A}^H$ (`posDef_one_add_mul_conjTranspose_self`) and strict
     positivity (and $\ge 1$ lower bound) of its real determinant.
   - Normalized channel matrices $\mathbf{\tilde{H}} = \sigma^{-1}\mathbf{H}$, channel mutual
     information $C_{\mathrm{U}}, C_{\mathrm{E}}$, unclipped secrecy rate, and secrecy capacity
     $C_{\mathrm{s}} = [C_{\mathrm{U}} - C_{\mathrm{E}}]^+$.
3. **Near-field spherical-wave channel model**:
   - Centered uniform linear array (ULA) index offsets $\tilde{m} = m - \frac{M-1}{2}$ and
     zero-sum array midpoint symmetry.
   - Reference distances $d_{m_{\mathrm{U}}}$, antenna-pair distances $d_{m_{\mathrm{U}}, m}$,
     the exact equivalence between the Cartesian and polar spherical-wave distance expressions
     (`nearFieldPairDist_eq_spherical`), free-space path-loss amplitudes, and the line-of-sight
     near-field channel matrix $\mathbf{H}_{\mathrm{B},\mathrm{U}}(d, \theta)$.
4. **Secrecy capacity maximization problem formulations**:
   - The squared Frobenius norm $\lVert \mathbf{A} \rVert_{\mathrm{F}}^2 =
     \Re\mathrm{Tr}(\mathbf{A}\mathbf{A}^H) = \sum_{i,j} \lVert A_{i,j} \rVert^2$.
   - The hybrid feasible set and the Stage-I fully-digital feasible set, together with the
     relaxation upper-bound theorem (`hybrid_secrecyCapacity_le_sSup_fullyDigital`) establishing
     that the Stage-I fully-digital secrecy capacity upper-bounds the hybrid architecture.

## Main declarations

- **Rayleigh distance & unit-modulus phase shifts**: `rayleighDistance`, `rayleighDistance_def`,
  `rayleighDistance_pos`, `unitModulusSet`, `mem_unitModulusSet_iff`,
  `mem_unitModulusSet_iff_norm_eq_one`, `IsUnitModulusMatrix`, `isUnitModulusMatrix_iff`,
  `isUnitModulusMatrix_iff_norm_eq_one`.
- **Signals, MIMO covariance & secrecy capacity**: `effectiveBeamformer`, `transmittedSignal`,
  `receivedSignal`, `posDef_one_add_mul_conjTranspose_self`,
  `posDef_one_add_conjTranspose_mul_self`, `re_det_one_add_mul_conjTranspose_self_pos`,
  `one_le_re_det_one_add_mul_conjTranspose_self`, `normalizedChannel`, `mutualInformation`,
  `mutualInformation_eq_logb_normalizedChannel`, `mutualInformation_nonneg`, `posPart`,
  `secrecyRate`, `secrecyCapacity`, `secrecyCapacity_nonneg`, `secrecyCapacityHybrid`.
- **Near-field LoS spherical-wave channel**: `ulaCenteredIndex`, `sum_ulaCenteredIndex_eq_zero`,
  `bsAntennaCoord`, `rxAntennaCoord`, `nearFieldRefDist`, `nearFieldPairDistCartesian`,
  `nearFieldPairDistSpherical`, `nearFieldPairDist_eq_spherical`, `freeSpacePathLoss`,
  `nearFieldChannelMatrix`, `norm_nearFieldChannelMatrix_apply`.
- **Frobenius norm & feasible sets**: `frobeniusNormSq`, `frobeniusNormSq_eq_sum_norm_sq`,
  `frobeniusNormSq_eq_re_trace_conjTranspose_mul`, `frobeniusNormSq_nonneg`,
  `frobeniusNormSq_eq_zero_iff`, `HybridFeasibleSet`, `FullyDigitalFeasibleSet`,
  `effectiveBeamformer_mem_fullyDigitalFeasibleSet`,
  `hybrid_secrecyCapacity_le_sSup_fullyDigital`.

## Source correspondence

- `NF_PLS.tex` (`arXiv:2302.04189v1`), :
  - Line 110 (Rayleigh distance $d_{\mathrm{R}} = \frac{2(D_1 + D_2)^2}{\lambda}$):
    `rayleighDistance`, `rayleighDistance_pos`.
  -  (transmitted signal $\mathbf{s} = \mathbf{P}\mathbf{W}\mathbf{x}$):
    `effectiveBeamformer`, `transmittedSignal`, `transmittedSignal_eq_mulVec`.
  -  (phase-shift constraint $p_{i,j} \in \mathcal{P} = \{e^{\jmath\vartheta} \mid
    \vartheta \in (0, 2\pi]\}$): `unitModulusSet`, `mem_unitModulusSet_iff_norm_eq_one`,
    `IsUnitModulusMatrix`, `isUnitModulusMatrix_iff_norm_eq_one`.
  - ,  (received signals $\mathbf{y}_{\mathrm{U}}, \mathbf{y}_{\mathrm{E}}$):
    `receivedSignal`, `receivedSignal_eq`.
  - ,  & line 140 (mutual information $C_{\mathrm{U}}, C_{\mathrm{E}}$ and
    secrecy capacity $C_{\mathrm{s}} = [C_{\mathrm{U}} - C_{\mathrm{E}}]^+$):
    `posDef_one_add_mul_conjTranspose_self`, `normalizedChannel`, `mutualInformation`,
    `mutualInformation_eq_logb_normalizedChannel`, `mutualInformation_nonneg`, `posPart`,
    `secrecyRate`, `secrecyCapacity`, `secrecyCapacityHybrid`.
  -  & lines 144–155 (near-field spherical-wave LoS channel model and distance identity):
    `ulaCenteredIndex`, `sum_ulaCenteredIndex_eq_zero`, `bsAntennaCoord`, `rxAntennaCoord`,
    `nearFieldRefDist`, `nearFieldPairDistCartesian`, `nearFieldPairDistSpherical`,
    `nearFieldPairDist_eq_spherical`, `freeSpacePathLoss`, `nearFieldChannelMatrix`,
    `norm_nearFieldChannelMatrix_apply`.
  - , ,  & ,  (hybrid and Stage-I
    fully-digital secrecy capacity maximization problems and upper-bound relation):
    `frobeniusNormSq`, `frobeniusNormSq_eq_sum_norm_sq`, `HybridFeasibleSet`,
    `FullyDigitalFeasibleSet`, `effectiveBeamformer_mem_fullyDigitalFeasibleSet`,
    `hybrid_secrecyCapacity_le_sSup_fullyDigital`.

## Formalization Notes

None in Section II.
-/

@[expose] public section

namespace Papers.arxiv_2302_04189

open Matrix
open scoped ComplexOrder Matrix

/-! ### 1. Rayleigh Distance and Unit-Modulus Analog Phase Shifters -/

section UnitModulusAndSignals

/-- The **Rayleigh distance** $d_{\mathrm{R}} = \frac{2(D_1 + D_2)^2}{\lambda}$ bounding the
near-field spherical-wave propagation region for transmitter and receiver apertures $D_1, D_2$ and
carrier wavelength $\lambda$. -/
noncomputable def rayleighDistance (D₁ D₂ lam : ℝ) : ℝ :=
  2 * (D₁ + D₂) ^ 2 / lam

theorem rayleighDistance_def (D₁ D₂ lam : ℝ) :
    rayleighDistance D₁ D₂ lam = 2 * (D₁ + D₂) ^ 2 / lam :=
  rfl

/-- For positive total aperture $D_1 + D_2 > 0$ and positive wavelength $\lambda > 0$, the Rayleigh
distance is strictly positive. -/
theorem rayleighDistance_pos {D₁ D₂ lam : ℝ} (hD : 0 < D₁ + D₂) (hlam : 0 < lam) :
    0 < rayleighDistance D₁ D₂ lam := by
  rw [rayleighDistance_def]
  exact div_pos (mul_pos zero_lt_two (sq_pos_of_pos hD)) hlam

/-- The **unit-modulus phase-shift constraint set**
$\mathcal{P} = \{\exp(\jmath \vartheta) \mid \vartheta \in (0, 2\pi]\}$ for analog precoder
entries. -/
def unitModulusSet : Set ℂ :=
  {z : ℂ | ∃ ϑ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), z = Complex.exp (Complex.I * (ϑ : ℂ))}

@[simp, grind =]
theorem mem_unitModulusSet_iff (z : ℂ) :
    z ∈ unitModulusSet ↔
      ∃ ϑ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), z = Complex.exp (Complex.I * (ϑ : ℂ)) :=
  Iff.rfl

/-- A complex number belongs to the phase-shift set
$\mathcal{P} = \{\exp(\jmath \vartheta) \mid \vartheta \in (0, 2\pi]\}$ if and only if it has unit
modulus $\lVert z \rVert = 1$. -/
theorem mem_unitModulusSet_iff_norm_eq_one (z : ℂ) :
    z ∈ unitModulusSet ↔ ‖z‖ = 1 := by
  constructor
  · rintro ⟨ϑ, -, rfl⟩
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  · intro hz
    by_cases hpos : 0 < z.arg
    · refine ⟨z.arg, ⟨hpos, (Complex.arg_le_pi z).trans ?_⟩, ?_⟩
      · linarith [Real.pi_pos]
      · have hexp := Complex.norm_mul_exp_arg_mul_I z
        rw [hz, Complex.ofReal_one, one_mul, mul_comm _ Complex.I] at hexp
        exact hexp.symm
    · push Not at hpos
      refine ⟨z.arg + 2 * Real.pi, ⟨?_, ?_⟩, ?_⟩
      · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
      · linarith
      · have hexp := Complex.norm_mul_exp_arg_mul_I z
        rw [hz, Complex.ofReal_one, one_mul] at hexp
        calc z = Complex.exp ((z.arg : ℂ) * Complex.I) := hexp.symm
          _ = Complex.exp ((z.arg : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I) := by
                rw [← Complex.exp_periodic]
          _ = Complex.exp (Complex.I * ((z.arg + 2 * Real.pi : ℝ) : ℂ)) := by
                push_cast; ring_nf

/-- An analog precoding matrix $\mathbf{P}$ satisfies the unit-modulus phase-shift constraint if
every entry $p_{i,j}$ belongs to $\mathcal{P}$. -/
def IsUnitModulusMatrix {m n : Type*} (P : Matrix m n ℂ) : Prop :=
  ∀ i j, P i j ∈ unitModulusSet

@[simp, grind =]
theorem isUnitModulusMatrix_iff {m n : Type*} (P : Matrix m n ℂ) :
    IsUnitModulusMatrix P ↔ ∀ i j, P i j ∈ unitModulusSet :=
  Iff.rfl

/-- An analog precoding matrix satisfies `IsUnitModulusMatrix` if and only if every entry has unit
modulus $\lVert p_{i,j} \rVert = 1$. -/
theorem isUnitModulusMatrix_iff_norm_eq_one {m n : Type*} (P : Matrix m n ℂ) :
    IsUnitModulusMatrix P ↔ ∀ i j, ‖P i j‖ = 1 := by
  simp only [IsUnitModulusMatrix, mem_unitModulusSet_iff_norm_eq_one]

/-- The **effective hybrid beamforming matrix** $\mathbf{\tilde{W}} = \mathbf{P}\mathbf{W}$ formed
by the cascade of the analog precoder $\mathbf{P}$ and digital baseband beamformer $\mathbf{W}$. -/
def effectiveBeamformer {m mR k : Type*} [Fintype mR]
    (P : Matrix m mR ℂ) (W : Matrix mR k ℂ) : Matrix m k ℂ :=
  P * W

@[simp, grind =]
theorem effectiveBeamformer_def {m mR k : Type*} [Fintype mR]
    (P : Matrix m mR ℂ) (W : Matrix mR k ℂ) :
    effectiveBeamformer P W = P * W :=
  rfl

/-- The **transmitted signal vector** $\mathbf{s} = \mathbf{P}\mathbf{W}\mathbf{x}$ at the base
station for analog precoder $\mathbf{P}$, digital baseband beamformer $\mathbf{W}$, and data symbol
vector $\mathbf{x}$. -/
def transmittedSignal {m mR k : Type*} [Fintype mR] [Fintype k]
    (P : Matrix m mR ℂ) (W : Matrix mR k ℂ) (x : k → ℂ) : m → ℂ :=
  (P * W) *ᵥ x

@[simp, grind =]
theorem transmittedSignal_def {m mR k : Type*} [Fintype mR] [Fintype k]
    (P : Matrix m mR ℂ) (W : Matrix mR k ℂ) (x : k → ℂ) :
    transmittedSignal P W x = (P * W) *ᵥ x :=
  rfl

/-- The transmitted signal factors sequentially through the digital baseband beamformer and the
analog precoder: $(\mathbf{P}\mathbf{W})\mathbf{x} = \mathbf{P}(\mathbf{W}\mathbf{x})$. -/
theorem transmittedSignal_eq_mulVec {m mR k : Type*} [Fintype mR] [Fintype k]
    (P : Matrix m mR ℂ) (W : Matrix mR k ℂ) (x : k → ℂ) :
    transmittedSignal P W x = P *ᵥ (W *ᵥ x) := by
  rw [transmittedSignal_def, mulVec_mulVec]

/-- The **received signal vector** $\mathbf{y} = \mathbf{H}\mathbf{s} + \mathbf{n} =
\mathbf{H}\mathbf{P}\mathbf{W}\mathbf{x} + \mathbf{n}$ at a multi-antenna receiver with channel
matrix $\mathbf{H}$ and additive noise vector $\mathbf{n}$. -/
def receivedSignal {mRx m mR k : Type*} [Fintype m] [Fintype mR] [Fintype k]
    (H : Matrix mRx m ℂ) (P : Matrix m mR ℂ) (W : Matrix mR k ℂ)
    (x : k → ℂ) (n : mRx → ℂ) : mRx → ℂ :=
  H *ᵥ transmittedSignal P W x + n

@[simp, grind =]
theorem receivedSignal_eq {mRx m mR k : Type*} [Fintype m] [Fintype mR] [Fintype k]
    (H : Matrix mRx m ℂ) (P : Matrix m mR ℂ) (W : Matrix mR k ℂ)
    (x : k → ℂ) (n : mRx → ℂ) :
    receivedSignal H P W x n = (H * P * W) *ᵥ x + n := by
  rw [receivedSignal, transmittedSignal_def, Matrix.mul_assoc, mulVec_mulVec]

end UnitModulusAndSignals

/-! ### 2. MIMO Covariance Positive Definiteness, Mutual Information, and Secrecy Capacity -/

section SecrecyCapacity

/-- For any complex matrix $\mathbf{A}$, the matrix $\mathbf{I} + \mathbf{A}\mathbf{A}^H$ is
Hermitian positive definite. -/
theorem posDef_one_add_mul_conjTranspose_self {mRx k : Type*} [Finite mRx] [DecidableEq mRx]
    [Fintype k] (A : Matrix mRx k ℂ) :
    (1 + A * Aᴴ).PosDef :=
  (PosDef.one (n := mRx) (R := ℂ)).add_posSemidef (posSemidef_self_mul_conjTranspose A)

/-- For any complex matrix $\mathbf{A}$, the matrix $\mathbf{I} + \mathbf{A}^H\mathbf{A}$ is
Hermitian positive definite. -/
theorem posDef_one_add_conjTranspose_mul_self {mRx k : Type*} [Fintype mRx] [Finite k]
    [DecidableEq k] (A : Matrix mRx k ℂ) :
    (1 + Aᴴ * A).PosDef :=
  (PosDef.one (n := k) (R := ℂ)).add_posSemidef (posSemidef_conjTranspose_mul_self A)

/-- The real part of $\det(\mathbf{I} + \mathbf{A}\mathbf{A}^H)$ is strictly positive. -/
theorem re_det_one_add_mul_conjTranspose_self_pos {mRx k : Type*} [Fintype mRx] [DecidableEq mRx]
    [Fintype k] (A : Matrix mRx k ℂ) :
    0 < RCLike.re (1 + A * Aᴴ).det :=
  PaperLib.Matrix.PosDef.re_det_pos (posDef_one_add_mul_conjTranspose_self A)

/-- For any complex matrix $\mathbf{A}$, $\Re\det(\mathbf{I} + \mathbf{A}\mathbf{A}^H) \ge 1$. -/
theorem one_le_re_det_one_add_mul_conjTranspose_self {mRx k : Type*}
    [Fintype mRx] [DecidableEq mRx] [Fintype k] (A : Matrix mRx k ℂ) :
    1 ≤ RCLike.re (1 + A * Aᴴ).det := by
  have h1 : (1 : ℂ) ≤ (1 + A * Aᴴ).det :=
    Matrix.PosSemidef.one_le_det_one_add (posSemidef_self_mul_conjTranspose A)
  exact (Complex.le_def.mp h1).1

/-- The **noise-normalized channel matrix** $\mathbf{\tilde{H}} = \sigma^{-1}\mathbf{H}$. -/
noncomputable def normalizedChannel {mRx m : Type*} (σ : ℝ) (H : Matrix mRx m ℂ) :
    Matrix mRx m ℂ :=
  ((σ⁻¹ : ℝ) : ℂ) • H

@[simp, grind =]
theorem normalizedChannel_def {mRx m : Type*} (σ : ℝ) (H : Matrix mRx m ℂ) :
    normalizedChannel σ H = ((σ⁻¹ : ℝ) : ℂ) • H :=
  rfl

/-- The **MIMO Gaussian channel mutual information**
$C = \log_2 \det(\mathbf{I} + \sigma^{-2}\mathbf{H}\mathbf{W}\mathbf{W}^H\mathbf{H}^H)$ (in
bits/s/Hz) for noise standard deviation $\sigma$, channel matrix $\mathbf{H}$, and effective
beamforming matrix $\mathbf{W}$. -/
noncomputable def mutualInformation {mRx m k : Type*} [Fintype mRx] [DecidableEq mRx]
    [Fintype m] [Fintype k]
    (σ : ℝ) (H : Matrix mRx m ℂ) (W : Matrix m k ℂ) : ℝ :=
  Real.logb 2
    (RCLike.re (1 + ((σ⁻¹ : ℝ) : ℂ) ^ 2 • (H * W * Wᴴ * Hᴴ)).det)

theorem mutualInformation_def {mRx m k : Type*} [Fintype mRx] [DecidableEq mRx]
    [Fintype m] [Fintype k]
    (σ : ℝ) (H : Matrix mRx m ℂ) (W : Matrix m k ℂ) :
    mutualInformation σ H W =
      Real.logb 2
        (RCLike.re (1 + ((σ⁻¹ : ℝ) : ℂ) ^ 2 • (H * W * Wᴴ * Hᴴ)).det) :=
  rfl

/-- Expressing the channel mutual information in terms of the noise-normalized channel
$\mathbf{\tilde{H}} = \sigma^{-1}\mathbf{H}$ gives
$C = \log_2 \det(\mathbf{I} + \mathbf{\tilde{H}}\mathbf{W}\mathbf{W}^H\mathbf{\tilde{H}}^H)$. -/
theorem mutualInformation_eq_logb_normalizedChannel {mRx m k : Type*}
    [Fintype mRx] [DecidableEq mRx] [Fintype m] [Fintype k]
    (σ : ℝ) (H : Matrix mRx m ℂ) (W : Matrix m k ℂ) :
    mutualInformation σ H W =
      Real.logb 2
        (RCLike.re
          (1 + normalizedChannel σ H * W * Wᴴ * (normalizedChannel σ H)ᴴ).det) := by
  rw [mutualInformation_def, normalizedChannel_def]
  congr 3
  have hstar : star ((σ⁻¹ : ℝ) : ℂ) = ((σ⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, ← sq]

/-- The channel mutual information is always nonnegative. -/
theorem mutualInformation_nonneg {mRx m k : Type*} [Fintype mRx] [DecidableEq mRx]
    [Fintype m] [Fintype k]
    (σ : ℝ) (H : Matrix mRx m ℂ) (W : Matrix m k ℂ) :
    0 ≤ mutualInformation σ H W := by
  rw [mutualInformation_eq_logb_normalizedChannel]
  have hfac :
      normalizedChannel σ H * W * Wᴴ * (normalizedChannel σ H)ᴴ =
        (normalizedChannel σ H * W) * (normalizedChannel σ H * W)ᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [hfac]
  exact Real.logb_nonneg one_lt_two
    (one_le_re_det_one_add_mul_conjTranspose_self (normalizedChannel σ H * W))

/-- The **positive part** operator $[x]^+ = \max(x, 0)$. -/
def posPart (x : ℝ) : ℝ :=
  max x 0

@[simp, grind =]
theorem posPart_def (x : ℝ) : posPart x = max x 0 :=
  rfl

theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x :=
  le_max_right x 0

/-- The **unclipped secrecy rate** $C_{\mathrm{U}} - C_{\mathrm{E}}$ between the legitimate user
channel $\mathbf{H}_{\mathrm{B},\mathrm{U}}$ and the eavesdropper channel
$\mathbf{H}_{\mathrm{B},\mathrm{E}}$. -/
noncomputable def secrecyRate {mU mE m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype mE] [DecidableEq mE] [Fintype m] [Fintype k]
    (σ : ℝ) (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ) (W : Matrix m k ℂ) : ℝ :=
  mutualInformation σ H_BU W - mutualInformation σ H_BE W

theorem secrecyRate_def {mU mE m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype mE] [DecidableEq mE] [Fintype m] [Fintype k]
    (σ : ℝ) (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ) (W : Matrix m k ℂ) :
    secrecyRate σ H_BU H_BE W =
      mutualInformation σ H_BU W - mutualInformation σ H_BE W :=
  rfl

/-- Expressing the unclipped secrecy rate in terms of the natural logarithm and noise-normalized
channels $\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}},
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}$. -/
theorem secrecyRate_eq_div_log_two {mU mE m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype mE] [DecidableEq mE] [Fintype m] [Fintype k]
    (σ : ℝ) (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ) (W : Matrix m k ℂ) :
    secrecyRate σ H_BU H_BE W =
      (Real.log (RCLike.re (1 + (normalizedChannel σ H_BU * W) *
          (normalizedChannel σ H_BU * W)ᴴ).det) -
       Real.log (RCLike.re (1 + (normalizedChannel σ H_BE * W) *
          (normalizedChannel σ H_BE * W)ᴴ).det)) / Real.log 2 := by
  rw [secrecyRate_def, mutualInformation_eq_logb_normalizedChannel,
    mutualInformation_eq_logb_normalizedChannel]
  simp only [Real.logb, conjTranspose_mul, Matrix.mul_assoc, sub_div]

/-- The **secrecy capacity** $C_{\mathrm{s}} = [C_{\mathrm{U}} - C_{\mathrm{E}}]^+ =
\max(C_{\mathrm{U}} - C_{\mathrm{E}}, 0)$ achieved by an effective beamforming matrix
$\mathbf{W}$. -/
noncomputable def secrecyCapacity {mU mE m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype mE] [DecidableEq mE] [Fintype m] [Fintype k]
    (σ : ℝ) (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ) (W : Matrix m k ℂ) : ℝ :=
  posPart (secrecyRate σ H_BU H_BE W)

@[simp, grind =]
theorem secrecyCapacity_def {mU mE m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype mE] [DecidableEq mE] [Fintype m] [Fintype k]
    (σ : ℝ) (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ) (W : Matrix m k ℂ) :
    secrecyCapacity σ H_BU H_BE W = max (secrecyRate σ H_BU H_BE W) 0 :=
  rfl

/-- The secrecy capacity is always nonnegative. -/
theorem secrecyCapacity_nonneg {mU mE m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype mE] [DecidableEq mE] [Fintype m] [Fintype k]
    (σ : ℝ) (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ) (W : Matrix m k ℂ) :
    0 ≤ secrecyCapacity σ H_BU H_BE W :=
  le_max_right _ 0

/-- The **hybrid-beamforming secrecy capacity** achieved by analog precoder $\mathbf{P}$ and
digital baseband beamformer $\mathbf{W}$. -/
noncomputable def secrecyCapacityHybrid {mU mE m mR k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype mE] [DecidableEq mE] [Fintype m] [Fintype mR] [Fintype k]
    (σ : ℝ) (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (P : Matrix m mR ℂ) (W : Matrix mR k ℂ) : ℝ :=
  secrecyCapacity σ H_BU H_BE (P * W)

@[simp, grind =]
theorem secrecyCapacityHybrid_def {mU mE m mR k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype mE] [DecidableEq mE] [Fintype m] [Fintype mR] [Fintype k]
    (σ : ℝ) (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (P : Matrix m mR ℂ) (W : Matrix mR k ℂ) :
    secrecyCapacityHybrid σ H_BU H_BE P W = secrecyCapacity σ H_BU H_BE (P * W) :=
  rfl

end SecrecyCapacity

/-! ### 3. Near-Field Spherical-Wave Line-of-Sight Channel Model -/

section NearFieldChannelModel

/-- The **centered uniform linear array (ULA) index** $\tilde{m} = m - \frac{M - 1}{2}$ for element
$m \in \{0, \dots, M-1\}$ of an $M$-antenna ULA centered at its midpoint. -/
noncomputable def ulaCenteredIndex (M : ℕ) (m : Fin M) : ℝ :=
  (m : ℝ) - ((M : ℝ) - 1) / 2

theorem ulaCenteredIndex_def (M : ℕ) (m : Fin M) :
    ulaCenteredIndex M m = (m : ℝ) - ((M : ℝ) - 1) / 2 :=
  rfl

/-- Reflections across the array midpoint reverse the sign of the centered ULA index:
$\widetilde{M - 1 - m} = -\tilde{m}$. -/
theorem ulaCenteredIndex_rev {M : ℕ} (m : Fin M) :
    ulaCenteredIndex M m.rev = -ulaCenteredIndex M m := by
  rw [ulaCenteredIndex_def, ulaCenteredIndex_def, Fin.val_rev]
  have hm : (m : ℕ) + 1 ≤ M := m.isLt
  rw [Nat.cast_sub hm, Nat.cast_add, Nat.cast_one]
  ring

/-- The centered ULA indices sum to zero about the array midpoint $(0, 0, 0)$. -/
theorem sum_ulaCenteredIndex_eq_zero (M : ℕ) :
    ∑ m : Fin M, ulaCenteredIndex M m = 0 := by
  have hrev :
      ∑ m : Fin M, ulaCenteredIndex M m.rev = ∑ m : Fin M, ulaCenteredIndex M m :=
    Fintype.sum_equiv Fin.revPerm
      (fun m ↦ ulaCenteredIndex M m.rev)
      (fun m ↦ ulaCenteredIndex M m)
      fun m ↦ by simp
  have hneg : ∑ m : Fin M, ulaCenteredIndex M m.rev = -∑ m : Fin M, ulaCenteredIndex M m := by
    simp only [ulaCenteredIndex_rev, Finset.sum_neg_distrib]
  linarith

/-- Three-dimensional Cartesian coordinate $(0, \tilde{m}d, 0)$ of the $m$-th base-station ULA
antenna with inter-element pitch $d$. -/
noncomputable def bsAntennaCoord (M : ℕ) (d : ℝ) (m : Fin M) : Fin 3 → ℝ :=
  ![0, ulaCenteredIndex M m * d, 0]

/-- Three-dimensional Cartesian coordinate
$(x_{\mathrm{Rx}}, y_{\mathrm{Rx}} + \tilde{m}_{\mathrm{Rx}} d, 0)$ of the $m_{\mathrm{Rx}}$-th
receiver ULA antenna with array center $(x_{\mathrm{Rx}}, y_{\mathrm{Rx}}, 0)$ and pitch $d$. -/
noncomputable def rxAntennaCoord (M_Rx : ℕ) (xRx yRx d : ℝ) (mRx : Fin M_Rx) : Fin 3 → ℝ :=
  ![xRx, yRx + ulaCenteredIndex M_Rx mRx * d, 0]

/-- The **reference distance** $d_{m_{\mathrm{U}}} =
\sqrt{x_{\mathrm{U}}^2 + (y_{\mathrm{U}} + \tilde{m}_{\mathrm{U}} d)^2}$ from the BS midpoint
$(0, 0, 0)$ to the $m_{\mathrm{U}}$-th receiver antenna $(x_{\mathrm{U}}, y_{\mathrm{U}} +
\tilde{m}_{\mathrm{U}} d, 0)$. -/
noncomputable def nearFieldRefDist (M_Rx : ℕ) (xRx yRx d : ℝ) (mRx : Fin M_Rx) : ℝ :=
  Real.sqrt (xRx ^ 2 + (yRx + ulaCenteredIndex M_Rx mRx * d) ^ 2)

/-- The **Cartesian antenna-pair distance**
$d_{m_{\mathrm{U}}, m} = \sqrt{x_{\mathrm{U}}^2 + (\tilde{m}d - (y_{\mathrm{U}} +
\tilde{m}_{\mathrm{U}} d))^2}$ between the $m$-th BS antenna and the $m_{\mathrm{U}}$-th receiver
antenna. -/
noncomputable def nearFieldPairDistCartesian (M M_Rx : ℕ) (xRx yRx d : ℝ)
    (mRx : Fin M_Rx) (m : Fin M) : ℝ :=
  Real.sqrt (xRx ^ 2 + (ulaCenteredIndex M m * d - (yRx + ulaCenteredIndex M_Rx mRx * d)) ^ 2)

/-- The **spherical-wave polar distance formula**
$d_{m_{\mathrm{U}}, m} = \sqrt{d_{m_{\mathrm{U}}}^2 + (\tilde{m}d)^2 -
2\tilde{m}d\, d_{m_{\mathrm{U}}} \sin\theta_{m_{\mathrm{U}}}}$ in terms of the reference distance
$d_{m_{\mathrm{U}}}$ and azimuth angle $\theta_{m_{\mathrm{U}}}$. -/
noncomputable def nearFieldPairDistSpherical (M : ℕ) (d dRef θ : ℝ) (m : Fin M) : ℝ :=
  Real.sqrt (dRef ^ 2 + (ulaCenteredIndex M m * d) ^ 2 -
    2 * (ulaCenteredIndex M m * d) * dRef * Real.sin θ)

/-- **Near-field spherical-wave distance equivalence**: when $\theta_{m_{\mathrm{U}}}$ is the
azimuth angle of the $m_{\mathrm{U}}$-th receiver antenna with respect to $(0, 0, 0)$ so that
$y_{\mathrm{U}} + \tilde{m}_{\mathrm{U}} d = d_{m_{\mathrm{U}}} \sin\theta_{m_{\mathrm{U}}}$, the
Cartesian distance `nearFieldPairDistCartesian` equals the polar law-of-cosines formula
`nearFieldPairDistSpherical`. -/
theorem nearFieldPairDist_eq_spherical (M M_Rx : ℕ) (xRx yRx d θ : ℝ)
    (mRx : Fin M_Rx) (m : Fin M)
    (hθ : yRx + ulaCenteredIndex M_Rx mRx * d =
      nearFieldRefDist M_Rx xRx yRx d mRx * Real.sin θ) :
    nearFieldPairDistCartesian M M_Rx xRx yRx d mRx m =
      nearFieldPairDistSpherical M d (nearFieldRefDist M_Rx xRx yRx d mRx) θ m := by
  rw [nearFieldPairDistCartesian, nearFieldPairDistSpherical]
  congr 1
  have hd_sq :
      nearFieldRefDist M_Rx xRx yRx d mRx ^ 2 =
        xRx ^ 2 + (yRx + ulaCenteredIndex M_Rx mRx * d) ^ 2 := by
    rw [nearFieldRefDist, Real.sq_sqrt (by positivity)]
  calc xRx ^ 2 + (ulaCenteredIndex M m * d - (yRx + ulaCenteredIndex M_Rx mRx * d)) ^ 2
      = (xRx ^ 2 + (yRx + ulaCenteredIndex M_Rx mRx * d) ^ 2) +
          (ulaCenteredIndex M m * d) ^ 2 -
          2 * (ulaCenteredIndex M m * d) * (yRx + ulaCenteredIndex M_Rx mRx * d) := by ring
    _ = nearFieldRefDist M_Rx xRx yRx d mRx ^ 2 + (ulaCenteredIndex M m * d) ^ 2 -
          2 * (ulaCenteredIndex M m * d) *
            nearFieldRefDist M_Rx xRx yRx d mRx * Real.sin θ := by
          rw [hd_sq, hθ]; ring

/-- The **free-space large-scale path-loss amplitude**
$\lvert g_{m_{\mathrm{U}}, m} \rvert = \frac{c}{4\pi f d_{m_{\mathrm{U}}, m}}$ for speed of light
$c$, carrier frequency $f$, and propagation distance $d_{m_{\mathrm{U}}, m}$. -/
noncomputable def freeSpacePathLoss (c f dist : ℝ) : ℝ :=
  c / (4 * Real.pi * f * dist)

/-- The **line-of-sight (LoS) near-field spherical-wave channel matrix**
$\mathbf{H}(d, \theta) \in \mathbb{C}^{M_{\mathrm{Rx}} \times M}$ with $(m_{\mathrm{Rx}}, m)$-th
entry $\frac{1}{\sqrt{M}} g_{m_{\mathrm{Rx}}, m}
\exp\left(-\jmath \frac{2\pi f}{c} (d_{m_{\mathrm{Rx}}, m} - d_{m_{\mathrm{Rx}}})\right)$. -/
noncomputable def nearFieldChannelMatrix (M M_Rx : ℕ) (c f xRx yRx d : ℝ) :
    Matrix (Fin M_Rx) (Fin M) ℂ :=
  Matrix.of fun mRx m ↦
    let dRef := nearFieldRefDist M_Rx xRx yRx d mRx
    let dPair := nearFieldPairDistCartesian M M_Rx xRx yRx d mRx m
    let g := freeSpacePathLoss c f dPair
    (((Real.sqrt M)⁻¹ * g : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((2 * Real.pi * f / c * (dPair - dRef) : ℝ) : ℂ))

/-- The modulus of the $(m_{\mathrm{Rx}}, m)$-th entry of the near-field LoS channel matrix equals
$\frac{1}{\sqrt{M}} \lvert g_{m_{\mathrm{Rx}}, m} \rvert$. -/
theorem norm_nearFieldChannelMatrix_apply {M M_Rx : ℕ}
    {c f xRx yRx d : ℝ} (hc : 0 ≤ c) (hf : 0 ≤ f) (mRx : Fin M_Rx) (m : Fin M)
    (hdist : 0 ≤ nearFieldPairDistCartesian M M_Rx xRx yRx d mRx m) :
    ‖nearFieldChannelMatrix M M_Rx c f xRx yRx d mRx m‖ =
      (Real.sqrt M)⁻¹ *
        freeSpacePathLoss c f (nearFieldPairDistCartesian M M_Rx xRx yRx d mRx m) := by
  dsimp [nearFieldChannelMatrix]
  have hnorm_exp :
      ‖Complex.exp (-Complex.I *
        ((2 * Real.pi * f / c *
          (nearFieldPairDistCartesian M M_Rx xRx yRx d mRx m -
            nearFieldRefDist M_Rx xRx yRx d mRx) : ℝ) : ℂ))‖ = 1 := by
    have harg :
        -Complex.I *
          ((2 * Real.pi * f / c *
            (nearFieldPairDistCartesian M M_Rx xRx yRx d mRx m -
              nearFieldRefDist M_Rx xRx yRx d mRx) : ℝ) : ℂ) =
          ((-(2 * Real.pi * f / c *
            (nearFieldPairDistCartesian M M_Rx xRx yRx d mRx m -
              nearFieldRefDist M_Rx xRx yRx d mRx)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hg_nonneg :
      0 ≤ (Real.sqrt M)⁻¹ *
        freeSpacePathLoss c f (nearFieldPairDistCartesian M M_Rx xRx yRx d mRx m) := by
    unfold freeSpacePathLoss
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    positivity
  rw [norm_mul, hnorm_exp, mul_one, Complex.norm_real, Real.norm_of_nonneg hg_nonneg]

end NearFieldChannelModel

/-! ### 4. Squared Frobenius Norm, Feasible Sets, and Stage-I Relaxation Upper Bound -/

section ProblemFormulation

variable {m n mR k : Type*} [Fintype m] [Fintype n] [Fintype mR] [Fintype k]

/-- The **squared Frobenius norm** $\lVert \mathbf{A} \rVert_{\mathrm{F}}^2 =
\Re\mathrm{Tr}(\mathbf{A}\mathbf{A}^H)$ of a complex matrix $\mathbf{A}$. -/
noncomputable def frobeniusNormSq (A : Matrix m n ℂ) : ℝ :=
  RCLike.re (A * Aᴴ).trace

theorem frobeniusNormSq_def (A : Matrix m n ℂ) :
    frobeniusNormSq A = RCLike.re (A * Aᴴ).trace :=
  rfl

/-- The squared Frobenius norm equals $\Re\mathrm{Tr}(\mathbf{A}^H\mathbf{A})$. -/
theorem frobeniusNormSq_eq_re_trace_conjTranspose_mul (A : Matrix m n ℂ) :
    frobeniusNormSq A = RCLike.re (Aᴴ * A).trace := by
  rw [frobeniusNormSq_def, trace_mul_comm]

/-- The trace $\mathrm{Tr}(\mathbf{A}\mathbf{A}^H)$ of a complex matrix is real and equal to
$\sum_{i,j} \lVert A_{i,j} \rVert^2$. -/
theorem trace_mul_conjTranspose_eq_sum_norm_sq (A : Matrix m n ℂ) :
    (A * Aᴴ).trace = ((∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_apply, RCLike.star_def, RCLike.mul_conj, Complex.ofReal_pow]
  rfl

/-- The squared Frobenius norm equals the sum of squared moduli of all matrix entries:
$\lVert \mathbf{A} \rVert_{\mathrm{F}}^2 = \sum_{i, j} \lVert A_{i,j} \rVert^2$. -/
theorem frobeniusNormSq_eq_sum_norm_sq (A : Matrix m n ℂ) :
    frobeniusNormSq A = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  rw [frobeniusNormSq_def, trace_mul_conjTranspose_eq_sum_norm_sq]
  exact Complex.ofReal_re _

/-- The trace $\mathrm{Tr}(\mathbf{A}\mathbf{A}^H)$ of a complex matrix is real and equal to
`frobeniusNormSq A`. -/
theorem trace_mul_conjTranspose_eq_ofReal_frobeniusNormSq (A : Matrix m n ℂ) :
    (A * Aᴴ).trace = (frobeniusNormSq A : ℂ) := by
  rw [frobeniusNormSq_eq_sum_norm_sq, trace_mul_conjTranspose_eq_sum_norm_sq]

/-- The squared Frobenius norm is always nonnegative. -/
theorem frobeniusNormSq_nonneg (A : Matrix m n ℂ) :
    0 ≤ frobeniusNormSq A := by
  rw [frobeniusNormSq_eq_sum_norm_sq]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- The squared Frobenius norm vanishes if and only if the matrix is zero. -/
@[simp]
theorem frobeniusNormSq_eq_zero_iff (A : Matrix m n ℂ) :
    frobeniusNormSq A = 0 ↔ A = 0 := by
  rw [frobeniusNormSq_eq_sum_norm_sq]
  constructor
  · intro h
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ sq_nonneg (‖A i j‖)).mp h
    ext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (‖A i j‖)).mp
      (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · rintro rfl
    simp

/-- The **hybrid beamforming feasible set** consisting of pairs $(\mathbf{P}, \mathbf{W})$
satisfying the total transmit power budget $\lVert \mathbf{P}\mathbf{W} \rVert_{\mathrm{F}}^2 \le
P_{\max}$ and the unit-modulus analog phase-shift constraint $p_{i,j} \in \mathcal{P}$. -/
def HybridFeasibleSet (P_max : ℝ) : Set (Matrix m mR ℂ × Matrix mR k ℂ) :=
  {PW | frobeniusNormSq (PW.1 * PW.2) ≤ P_max ∧ IsUnitModulusMatrix PW.1}

@[simp, grind =]
theorem mem_hybridFeasibleSet_iff (P_max : ℝ) (P : Matrix m mR ℂ) (W : Matrix mR k ℂ) :
    (P, W) ∈ HybridFeasibleSet (m := m) (mR := mR) (k := k) P_max ↔
      frobeniusNormSq (P * W) ≤ P_max ∧ IsUnitModulusMatrix P :=
  Iff.rfl

/-- The **Stage-I fully-digital beamforming feasible set** consisting of precoding matrices
$\mathbf{W}_{\mathrm{FD}}$ satisfying the transmit power constraint
$\Re\mathrm{Tr}(\mathbf{W}_{\mathrm{FD}}\mathbf{W}_{\mathrm{FD}}^H) \le P_{\max}$. -/
def FullyDigitalFeasibleSet (P_max : ℝ) : Set (Matrix m k ℂ) :=
  {W_FD | frobeniusNormSq W_FD ≤ P_max}

@[simp, grind =]
theorem mem_fullyDigitalFeasibleSet_iff (P_max : ℝ) (W_FD : Matrix m k ℂ) :
    W_FD ∈ FullyDigitalFeasibleSet (m := m) (k := k) P_max ↔
      frobeniusNormSq W_FD ≤ P_max :=
  Iff.rfl

/-- For every feasible hybrid beamformer pair $(\mathbf{P}, \mathbf{W})$, the effective beamformer
$\mathbf{\tilde{W}} = \mathbf{P}\mathbf{W}$ belongs to the Stage-I fully-digital feasible set. -/
theorem effectiveBeamformer_mem_fullyDigitalFeasibleSet {P_max : ℝ}
    {P : Matrix m mR ℂ} {W : Matrix mR k ℂ}
    (hPW : (P, W) ∈ HybridFeasibleSet (m := m) (mR := mR) (k := k) P_max) :
    P * W ∈ FullyDigitalFeasibleSet (m := m) (k := k) P_max :=
  hPW.1

/-- **Stage-I fully-digital relaxation upper bound**: for any feasible hybrid beamformer pair
$(\mathbf{P}, \mathbf{W}) \in \mathrm{HybridFeasibleSet}(P_{\max})$, its secrecy capacity is bounded
above by the supremum of the secrecy capacity over the Stage-I fully-digital feasible set. -/
theorem hybrid_secrecyCapacity_le_sSup_fullyDigital
    {mU mE : Type*} [Fintype mU] [DecidableEq mU] [Fintype mE] [DecidableEq mE]
    (σ P_max : ℝ) (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    {P : Matrix m mR ℂ} {W : Matrix mR k ℂ}
    (hPW : (P, W) ∈ HybridFeasibleSet (m := m) (mR := mR) (k := k) P_max)
    (hbdd : BddAbove (secrecyCapacity σ H_BU H_BE ''
      FullyDigitalFeasibleSet (m := m) (k := k) P_max)) :
    secrecyCapacityHybrid σ H_BU H_BE P W ≤
      sSup (secrecyCapacity σ H_BU H_BE '' FullyDigitalFeasibleSet (m := m) (k := k) P_max) :=
  le_csSup hbdd ⟨P * W, effectiveBeamformer_mem_fullyDigitalFeasibleSet hPW, rfl⟩

end ProblemFormulation

end Papers.arxiv_2302_04189
