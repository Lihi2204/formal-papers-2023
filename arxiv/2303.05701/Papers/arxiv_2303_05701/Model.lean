module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Esmaeilbeig, Arian Eamaz, Kumar Vijay
   Mishra, Mojtaba Soltanalian, "Quantized Phase-Shift Design of Active IRS for Integrated
   Sensing and Communications", arXiv:2303.05701 (v1), https://arxiv.org/abs/2303.05701, DOI:
   https://doi.org/10.1109/ICASSPW59220.2023.10193039. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef

import TauCeti.Analysis.Matrix.Frobenius

/-!
# IRS-Aided ISAC Signal Model, Polyphase Constellations, and Output SNRs

This module formalizes Section 2 ("Signal model") of Esmaeilbeig, Eamaz, Mishra, and Soltanalian,
*Quantized Phase-Shift Design of Active IRS for Integrated Sensing and Communications*
(`arXiv:2303.05701v1`).

## Main declarations

- `steeringAxis`, `steeringVector`: uniform planar array (UPA) IRS steering vectors and
  unit-modulus properties.
- `irsResponseVector`, `irsMatrix`, `IsActiveIrsGain`, `IsPassiveIrsGain`: active/passive IRS
  gain-phase decomposition `v = b ⊙ u` and parameter matrix `Φ = Diag(v)`.
- `quantizedPhaseSet`, `polyphaseSet`, `polyphaseSetLiteral`: `M`-ary quantized phase-shift sets
  and discrete polyphase constellations `Ω_M^L` with root-of-unity characterization.
- `rectPulse`, `dfbsTxSignal`, `dfbsRxEcho`, `txCovariance`: continuous-time DFBS waveform and
  transmit covariance.
- `commChannelMatrix`, `radarTargetMatrix`, `snrComm`, `snrRadar`, `snrTotal`: effective NLoS
  channels and receive signal-to-noise ratios (`SNR_c`, `SNR_r`, `SNR_T`), together with
  nonnegativity and Frobenius-norm identities.

## Source correspondence

- `ICASSP_2023.tex` (`arXiv:2303.05701v1`):
  - Section 2 (`ICASSP_2023.tex:102-174`), Eq. (1) (`ICASSP_2023.tex:110-113`),
    Eqs. (5)–(6) (`ICASSP_2023.tex:164-170`), and weighted sum
    `SNR_T` (`ICASSP_2023.tex:250`).
-/

public section

noncomputable section

open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2303_05701

/-! ### 1. UPA Steering Vectors and IRS Parameter Matrix -/

/-- Along-axis steering vector for an `L`-element uniform linear array at inter-element spacing `d`,
carrier wavelength `lam`, azimuth `θh`, and elevation `θv`. -/
def steeringAxis (L : ℕ) (d lam θh θv : ℝ) : Fin L → ℂ :=
  fun l : Fin L ↦ Complex.exp (Complex.I *
    ((2 * Real.pi * d * (l.1 : ℝ) / lam * Real.cos θh * Real.sin θv : ℝ) : ℂ))

theorem steeringAxis_def (L : ℕ) (d lam θh θv : ℝ) :
    steeringAxis L d lam θh θv = fun l : Fin L ↦ Complex.exp (Complex.I *
      ((2 * Real.pi * d * (l.1 : ℝ) / lam * Real.cos θh * Real.sin θv : ℝ) : ℂ)) := by
  rfl

theorem steeringAxis_apply (L : ℕ) (d lam θh θv : ℝ) (l : Fin L) :
    steeringAxis L d lam θh θv l = Complex.exp (Complex.I *
      ((2 * Real.pi * d * (l.1 : ℝ) / lam * Real.cos θh * Real.sin θv : ℝ) : ℂ)) := by
  rfl

/-- Every entry of the axis steering vector has unit modulus. -/
@[simp]
theorem norm_steeringAxis_apply (L : ℕ) (d lam θh θv : ℝ) (l : Fin L) :
    ‖steeringAxis L d lam θh θv l‖ = 1 := by
  rw [steeringAxis_apply]
  exact Complex.norm_exp_I_mul_ofReal _

/-- Uniform planar array (UPA) steering vector `a(θ_h, θ_v) = a_x ⊗ a_y` indexed by
`Fin Lx × Fin Ly`. -/
def steeringVector (Lx Ly : ℕ) (d lam θh θv : ℝ) : Fin Lx × Fin Ly → ℂ :=
  fun p ↦ steeringAxis Lx d lam θh θv p.1 * steeringAxis Ly d lam θh θv p.2

theorem steeringVector_def (Lx Ly : ℕ) (d lam θh θv : ℝ) :
    steeringVector Lx Ly d lam θh θv =
      fun p ↦ steeringAxis Lx d lam θh θv p.1 * steeringAxis Ly d lam θh θv p.2 := by
  rfl

theorem steeringVector_apply (Lx Ly : ℕ) (d lam θh θv : ℝ) (p : Fin Lx × Fin Ly) :
    steeringVector Lx Ly d lam θh θv p =
      steeringAxis Lx d lam θh θv p.1 * steeringAxis Ly d lam θh θv p.2 := by
  rfl

/-- Every entry of the UPA steering vector has unit modulus. -/
@[simp]
theorem norm_steeringVector_apply (Lx Ly : ℕ) (d lam θh θv : ℝ) (p : Fin Lx × Fin Ly) :
    ‖steeringVector Lx Ly d lam θh θv p‖ = 1 := by
  rw [steeringVector_apply, norm_mul, norm_steeringAxis_apply, norm_steeringAxis_apply, mul_one]

/-- Effective IRS response vector `v = b ⊙ u` combining gain vector `b` and phase-shift vector
`u`. -/
def irsResponseVector {ι : Type*} (b u : ι → ℂ) : ι → ℂ :=
  fun l ↦ b l * u l

theorem irsResponseVector_def {ι : Type*} (b u : ι → ℂ) :
    irsResponseVector b u = fun l ↦ b l * u l := by
  rfl

@[simp]
theorem irsResponseVector_apply {ι : Type*} (b u : ι → ℂ) (l : ι) :
    irsResponseVector b u l = b l * u l := by
  rfl

/-- Diagonal IRS reflection matrix `Φ = Diag(v)`. -/
def irsMatrix {ι : Type*} [DecidableEq ι] (v : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.diagonal v

theorem irsMatrix_def {ι : Type*} [DecidableEq ι] (v : ι → ℂ) :
    irsMatrix v = Matrix.diagonal v := by
  rfl

@[simp]
theorem irsMatrix_apply_eq {ι : Type*} [DecidableEq ι] (v : ι → ℂ) (i : ι) :
    irsMatrix v i i = v i := by
  rw [irsMatrix_def, Matrix.diagonal_apply_eq]

@[simp]
theorem irsMatrix_apply_ne {ι : Type*} [DecidableEq ι] (v : ι → ℂ) {i j : ι} (h : i ≠ j) :
    irsMatrix v i j = 0 := by
  rw [irsMatrix_def, Matrix.diagonal_apply_ne v h]

/-- Active IRS amplitude condition: every element provides strict amplification `1 < ‖b_l‖`. -/
def IsActiveIrsGain {ι : Type*} (b : ι → ℂ) : Prop :=
  ∀ l, 1 < ‖b l‖

@[simp]
theorem isActiveIrsGain_iff {ι : Type*} (b : ι → ℂ) :
    IsActiveIrsGain b ↔ ∀ l, 1 < ‖b l‖ := by
  rfl

/-- Passive IRS amplitude condition: every element has unit modulus `‖b_l‖ = 1`. -/
def IsPassiveIrsGain {ι : Type*} (b : ι → ℂ) : Prop :=
  ∀ l, ‖b l‖ = 1

@[simp]
theorem isPassiveIrsGain_iff {ι : Type*} (b : ι → ℂ) :
    IsPassiveIrsGain b ↔ ∀ l, ‖b l‖ = 1 := by
  rfl

/-! ### 2. Quantized Phase Constellation `Ω_M^L` -/

/-- Uniform `M`-ary quantized phase set `{2π k / M | 0 ≤ k < M}`. -/
def quantizedPhaseSet (M : ℕ) : Set ℝ :=
  { ω | ∃ k : ℕ, k < M ∧ ω = 2 * Real.pi * (k : ℝ) / (M : ℝ) }

@[simp]
theorem mem_quantizedPhaseSet_iff {M : ℕ} {ω : ℝ} :
    ω ∈ quantizedPhaseSet M ↔ ∃ k : ℕ, k < M ∧ ω = 2 * Real.pi * (k : ℝ) / (M : ℝ) := by
  rfl

/-- Zero phase belongs to `quantizedPhaseSet M` whenever `0 < M`. -/
theorem zero_mem_quantizedPhaseSet {M : ℕ} (hM : 0 < M) : (0 : ℝ) ∈ quantizedPhaseSet M :=
  ⟨0, hM, by simp⟩

/-- Set of `M`-ary polyphase IRS vectors `Ω_M^ι` whose entries have phases in
`quantizedPhaseSet M`. -/
def polyphaseSet (ι : Type*) (M : ℕ) : Set (ι → ℂ) :=
  { u | ∀ l, ∃ ω ∈ quantizedPhaseSet M, u l = Complex.exp (Complex.I * (ω : ℂ)) }

@[simp]
theorem mem_polyphaseSet_iff {ι : Type*} {M : ℕ} {u : ι → ℂ} :
    u ∈ polyphaseSet ι M ↔
      ∀ l, ∃ ω ∈ quantizedPhaseSet M, u l = Complex.exp (Complex.I * (ω : ℂ)) := by
  rfl

/-- Literal phase set `{1, 2π/M, ..., 2π(M-1)/M}` printed in `arXiv:2303.05701v1` Eq. (1). -/
def quantizedPhaseSetLiteral (M : ℕ) : Set ℝ :=
  { ω | ω = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧ k < M ∧ ω = 2 * Real.pi * (k : ℝ) / (M : ℝ) }

@[simp]
theorem mem_quantizedPhaseSetLiteral_iff {M : ℕ} {ω : ℝ} :
    ω ∈ quantizedPhaseSetLiteral M ↔
      ω = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧ k < M ∧ ω = 2 * Real.pi * (k : ℝ) / (M : ℝ) := by
  rfl

/-- Literal polyphase set corresponding to `quantizedPhaseSetLiteral`. -/
def polyphaseSetLiteral (ι : Type*) (M : ℕ) : Set (ι → ℂ) :=
  { u | ∀ l, ∃ ω ∈ quantizedPhaseSetLiteral M, u l = Complex.exp (Complex.I * (ω : ℂ)) }

@[simp]
theorem mem_polyphaseSetLiteral_iff {ι : Type*} {M : ℕ} {u : ι → ℂ} :
    u ∈ polyphaseSetLiteral ι M ↔
      ∀ l, ∃ ω ∈ quantizedPhaseSetLiteral M, u l = Complex.exp (Complex.I * (ω : ℂ)) := by
  rfl

/-- Every element of `polyphaseSet ι M` is unimodular (`‖u l‖ = 1`). -/
theorem norm_apply_eq_one_of_mem_polyphaseSet {ι : Type*} {M : ℕ} {u : ι → ℂ}
    (hu : u ∈ polyphaseSet ι M) (l : ι) : ‖u l‖ = 1 := by
  rcases (mem_polyphaseSet_iff.mp hu) l with ⟨ω, _, hω⟩
  rw [hω, Complex.norm_exp_I_mul_ofReal]

/-- For `0 < M`, every entry of `u ∈ polyphaseSet ι M` is an `M`-th root of unity. -/
theorem pow_eq_one_of_mem_polyphaseSet {ι : Type*} {M : ℕ} (hM : 0 < M) {u : ι → ℂ}
    (hu : u ∈ polyphaseSet ι M) (l : ι) : u l ^ M = 1 := by
  rcases (mem_polyphaseSet_iff.mp hu) l with ⟨ω, hωmem, hω⟩
  rcases mem_quantizedPhaseSet_iff.mp hωmem with ⟨k, _, rfl⟩
  rw [hω, ← Complex.exp_nat_mul]
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have harg : (M : ℂ) * (Complex.I * ((2 * Real.pi * (k : ℝ) / (M : ℝ) : ℝ) : ℂ)) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hM0]
  rw [harg, Complex.exp_nat_mul_two_pi_mul_I]

/-- Every `M`-ary polyphase vector satisfies `‖WithLp.toLp 2 u‖ ^ 2 = Fintype.card ι`. -/
theorem euclidNormSq_of_mem_polyphaseSet {ι : Type*} [Fintype ι] {M : ℕ} {u : ι → ℂ}
    (hu : u ∈ polyphaseSet ι M) : ‖WithLp.toLp 2 u‖ ^ 2 = (Fintype.card ι : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ l : ι, ‖(WithLp.toLp 2 u) l‖ ^ 2 = 1 := fun l ↦ by
    change ‖u l‖ ^ 2 = 1
    rw [norm_apply_eq_one_of_mem_polyphaseSet hu l, one_pow]
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Monotonicity under doubling/multiplying the constellation size: `Ω_M^ι ⊆ Ω_{r*M}^ι`. -/
theorem polyphaseSet_subset_mul {ι : Type*} {M r : ℕ} (hr : 0 < r) :
    polyphaseSet ι M ⊆ polyphaseSet ι (r * M) := by
  intro u hu
  rw [mem_polyphaseSet_iff]
  intro l
  rcases (mem_polyphaseSet_iff.mp hu) l with ⟨ω, hωmem, hu_eq⟩
  rcases mem_quantizedPhaseSet_iff.mp hωmem with ⟨k, hkM, hωeq⟩
  refine ⟨ω, mem_quantizedPhaseSet_iff.mpr
    ⟨r * k, Nat.mul_lt_mul_of_pos_left hkM hr, ?_⟩, hu_eq⟩
  rw [hωeq]
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  push_cast
  field_simp [hr0]

/-! ### 3. Continuous-Time Signal Model and Transmit Covariance -/

/-- Rectangular pulse supported on `|t| < 1 / 2`. -/
def rectPulse (t : ℝ) : ℝ :=
  if |t| < 1 / 2 then 1 else 0

theorem rectPulse_def (t : ℝ) : rectPulse t = if |t| < 1 / 2 then 1 else 0 := by
  rfl

@[simp]
theorem rectPulse_apply_lt {t : ℝ} (ht : |t| < 2⁻¹) : rectPulse t = 1 := by
  rw [rectPulse_def, ite_eq_left_iff, one_div]
  exact fun h ↦ absurd ht h

@[simp]
theorem rectPulse_apply_ge {t : ℝ} (ht : 2⁻¹ ≤ |t|) : rectPulse t = 0 := by
  rw [rectPulse_def, ite_eq_right_iff, one_div]
  exact fun h ↦ absurd h (not_lt_of_ge ht)

/-- Continuous-time baseband-modulated RF transmit waveform from the `n_t`-th DFBS antenna. -/
def dfbsTxSignal {ν : Type*} (K : ℕ) (P : Matrix ν (Fin K) ℂ) (s : Fin K → ℂ)
    (Δt fc : ℝ) (n_t : ν) (t : ℝ) : ℂ :=
  ∑ k : Fin K, P n_t k * s k * (rectPulse (t - ((k : ℕ) + 1 : ℝ) * Δt) : ℂ) *
    Complex.exp (Complex.I * ((2 * Real.pi * fc * t : ℝ) : ℂ))

theorem dfbsTxSignal_def {ν : Type*} (K : ℕ) (P : Matrix ν (Fin K) ℂ) (s : Fin K → ℂ)
    (Δt fc : ℝ) (n_t : ν) (t : ℝ) :
    dfbsTxSignal K P s Δt fc n_t t =
      ∑ k : Fin K, P n_t k * s k * (rectPulse (t - ((k : ℕ) + 1 : ℝ) * Δt) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi * fc * t : ℝ) : ℂ)) := by
  rfl

/-- Continuous-time baseband echo at the `n_r`-th DFBS receive antenna due to target matrix `R`
and range delay `τ`. -/
def dfbsRxEcho {ν : Type*} [Fintype ν] (K : ℕ) (R : Matrix ν ν ℂ) (P : Matrix ν (Fin K) ℂ)
    (s : Fin K → ℂ) (Δt fc τ : ℝ) (n_r : ν) (t : ℝ) : ℂ :=
  ∑ n_t : ν, R n_r n_t * dfbsTxSignal K P s Δt fc n_t (t - τ)

theorem dfbsRxEcho_def {ν : Type*} [Fintype ν] (K : ℕ) (R : Matrix ν ν ℂ)
    (P : Matrix ν (Fin K) ℂ) (s : Fin K → ℂ) (Δt fc τ : ℝ) (n_r : ν) (t : ℝ) :
    dfbsRxEcho K R P s Δt fc τ n_r t =
      ∑ n_t : ν, R n_r n_t * dfbsTxSignal K P s Δt fc n_t (t - τ) := by
  rfl

/-- Transmit signal covariance matrix `R_D = P * Pᴴ` under orthogonal symbol covariance
`E[s sᴴ] = I_K`. -/
def txCovariance {ν μ : Type*} [Fintype μ] (P : Matrix ν μ ℂ) : Matrix ν ν ℂ :=
  P * Pᴴ

theorem txCovariance_def {ν μ : Type*} [Fintype μ] (P : Matrix ν μ ℂ) :
    txCovariance P = P * Pᴴ := by
  rfl

/-- `txCovariance P = P * Pᴴ` is positive semidefinite. -/
theorem txCovariance_posSemidef {ν μ : Type*} [Finite ν] [Fintype μ] (P : Matrix ν μ ℂ) :
    (txCovariance P).PosSemidef := by
  rw [txCovariance_def]
  exact Matrix.posSemidef_self_mul_conjTranspose P

/-! ### 4. Effective Channels and Output SNRs -/

/-- Effective communications MIMO channel `C = F + H * Φ * G`. -/
def commChannelMatrix {ι κ ν : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (v : ι → ℂ) : Matrix κ ν ℂ :=
  F + H * irsMatrix v * G

theorem commChannelMatrix_def {ι κ ν : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (v : ι → ℂ) :
    commChannelMatrix F H G v = F + H * irsMatrix v * G := by
  rfl

/-- Effective NLoS radar target response matrix `R = α_T • (Gᵀ * Φ * a * aᵀ * Φ * G)`. -/
def radarTargetMatrix {ι ν : Type*} [Fintype ι]
    (αT : ℂ) (a : ι → ℂ) (G : Matrix ι ν ℂ) (v : ι → ℂ) : Matrix ν ν ℂ :=
  let w : ν → ℂ := Gᵀ *ᵥ (v * a)
  αT • Matrix.vecMulVec w w

theorem radarTargetMatrix_def {ι ν : Type*} [Fintype ι]
    (αT : ℂ) (a : ι → ℂ) (G : Matrix ι ν ℂ) (v : ι → ℂ) :
    radarTargetMatrix αT a G v =
      let w : ν → ℂ := Gᵀ *ᵥ (v * a)
      αT • Matrix.vecMulVec w w := by
  rfl

/-- Entrywise equivalence between `radarTargetMatrix` and the matrix product
`α_T • (Gᵀ * Φ * replicateCol Unit a * replicateRow Unit a * Φ * G)`. -/
theorem radarTargetMatrix_eq_matrixMul {ι ν : Type*} [Fintype ι] [DecidableEq ι]
    (αT : ℂ) (a : ι → ℂ) (G : Matrix ι ν ℂ) (v : ι → ℂ) :
    radarTargetMatrix αT a G v =
      αT • (Gᵀ * irsMatrix v * Matrix.replicateCol Unit a *
        (Matrix.replicateRow Unit a * irsMatrix v * G)) := by
  ext i j
  rw [radarTargetMatrix_def]
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
    irsMatrix_def, Fintype.sum_unique]
  have h1 : (Gᵀ *ᵥ (v * a)) i = ∑ k : ι, (∑ l : ι, Gᵀ i l * Matrix.diagonal v l k) * a k := by
    rw [Matrix.mulVec]
    simp only [dotProduct, Matrix.transpose_apply, Pi.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Matrix.diagonal_apply_ne _ hlk])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    rw [Matrix.diagonal_apply_eq]
    ring
  have h2 : (Gᵀ *ᵥ (v * a)) j = ∑ k : ι, (∑ l : ι, a l * Matrix.diagonal v l k) * G k j := by
    rw [Matrix.mulVec]
    simp only [dotProduct, Matrix.transpose_apply, Pi.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Matrix.diagonal_apply_ne _ hlk])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    rw [Matrix.diagonal_apply_eq]
    ring
  rw [h1, h2]

/-- Communications receiver output SNR `SNR_c = (1 / σ_c^2) * Re(Tr(C P Pᴴ Cᴴ))`. -/
def snrComm {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ]
    (σcSq : ℝ) (C : Matrix κ ν ℂ) (P : Matrix ν μ ℂ) : ℝ :=
  σcSq⁻¹ * ((C * P * Pᴴ * Cᴴ).trace).re

theorem snrComm_def {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ]
    (σcSq : ℝ) (C : Matrix κ ν ℂ) (P : Matrix ν μ ℂ) :
    snrComm σcSq C P = σcSq⁻¹ * ((C * P * Pᴴ * Cᴴ).trace).re := by
  rfl

/-- Radar receiver output SNR `SNR_r = (1 / σ_r^2) * Re(Tr(R P Pᴴ Rᴴ))`. -/
def snrRadar {ν μ : Type*} [Fintype ν] [Fintype μ]
    (σrSq : ℝ) (R : Matrix ν ν ℂ) (P : Matrix ν μ ℂ) : ℝ :=
  σrSq⁻¹ * ((R * P * Pᴴ * Rᴴ).trace).re

theorem snrRadar_def {ν μ : Type*} [Fintype ν] [Fintype μ]
    (σrSq : ℝ) (R : Matrix ν ν ℂ) (P : Matrix ν μ ℂ) :
    snrRadar σrSq R P = σrSq⁻¹ * ((R * P * Pᴴ * Rᴴ).trace).re := by
  rfl

/-- Weighted ISAC SNR objective `SNR_T = β * SNR_r + (1 - β) * SNR_c`. -/
def snrTotal (β snrR snrC : ℝ) : ℝ :=
  β * snrR + (1 - β) * snrC

theorem snrTotal_def (β snrR snrC : ℝ) :
    snrTotal β snrR snrC = β * snrR + (1 - β) * snrC := by
  rfl

section FrobeniusSNR

open scoped Matrix.Norms.Frobenius

/-- `(C * P * Pᴴ * Cᴴ).trace` is real and equals the squared Frobenius norm `‖C * P‖^2`. -/
private lemma trace_mul_conjTranspose_eq_frobenius_norm_sq {κ ν μ : Type*}
    [Fintype κ] [Fintype ν] [Fintype μ] (C : Matrix κ ν ℂ) (P : Matrix ν μ ℂ) :
    (C * P * Pᴴ * Cᴴ).trace = ((‖C * P‖ ^ 2 : ℝ) : ℂ) := by
  have hmat : C * P * Pᴴ * Cᴴ = (C * P) * (C * P)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hmat, Matrix.trace_mul_comm (C * P) (C * P)ᴴ,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    inner_self_eq_norm_sq_to_K]
  simp

/-- `(C * P * Pᴴ * Cᴴ).trace` has vanishing imaginary part. -/
private lemma trace_mul_conjTranspose_im {κ ν μ : Type*}
    [Fintype κ] [Fintype ν] [Fintype μ] (C : Matrix κ ν ℂ) (P : Matrix ν μ ℂ) :
    ((C * P * Pᴴ * Cᴴ).trace).im = 0 := by
  rw [trace_mul_conjTranspose_eq_frobenius_norm_sq C P, Complex.ofReal_im]

/-- `SNR_c = σ_c^{-2} * ‖C * P‖_F^2`. -/
theorem snrComm_eq_frobenius_norm_sq {κ ν μ : Type*}
    [Fintype κ] [Fintype ν] [Fintype μ] (σcSq : ℝ) (C : Matrix κ ν ℂ) (P : Matrix ν μ ℂ) :
    snrComm σcSq C P = σcSq⁻¹ * ‖C * P‖ ^ 2 := by
  rw [snrComm_def, trace_mul_conjTranspose_eq_frobenius_norm_sq C P, Complex.ofReal_re]

/-- `SNR_r = σ_r^{-2} * ‖R * P‖_F^2`. -/
theorem snrRadar_eq_frobenius_norm_sq {ν μ : Type*}
    [Fintype ν] [Fintype μ] (σrSq : ℝ) (R : Matrix ν ν ℂ) (P : Matrix ν μ ℂ) :
    snrRadar σrSq R P = σrSq⁻¹ * ‖R * P‖ ^ 2 := by
  rw [snrRadar_def, trace_mul_conjTranspose_eq_frobenius_norm_sq R P, Complex.ofReal_re]

/-- Nonnegativity of `SNR_c` whenever `0 ≤ σ_c^2`. -/
theorem snrComm_nonneg {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ]
    {σcSq : ℝ} (hσ : 0 ≤ σcSq) (C : Matrix κ ν ℂ) (P : Matrix ν μ ℂ) :
    0 ≤ snrComm σcSq C P := by
  rw [snrComm_eq_frobenius_norm_sq]
  exact mul_nonneg (inv_nonneg.mpr hσ) (sq_nonneg _)

/-- Nonnegativity of `SNR_r` whenever `0 ≤ σ_r^2`. -/
theorem snrRadar_nonneg {ν μ : Type*} [Fintype ν] [Fintype μ]
    {σrSq : ℝ} (hσ : 0 ≤ σrSq) (R : Matrix ν ν ℂ) (P : Matrix ν μ ℂ) :
    0 ≤ snrRadar σrSq R P := by
  rw [snrRadar_eq_frobenius_norm_sq]
  exact mul_nonneg (inv_nonneg.mpr hσ) (sq_nonneg _)

end FrobeniusSNR

/-- Complex coercion of `SNR_c` equals `σ_c^{-2} * Tr(C P Pᴴ Cᴴ)`. -/
theorem ofReal_snrComm {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ]
    (σcSq : ℝ) (C : Matrix κ ν ℂ) (P : Matrix ν μ ℂ) :
    (snrComm σcSq C P : ℂ) = (σcSq : ℂ)⁻¹ * (C * P * Pᴴ * Cᴴ).trace := by
  rw [snrComm_def]
  have him : ((C * P * Pᴴ * Cᴴ).trace).im = 0 := trace_mul_conjTranspose_im C P
  apply Complex.ext
  · simp [Complex.mul_re, him]
  · simp [Complex.mul_im, him]

/-- Complex coercion of `SNR_r` equals `σ_r^{-2} * Tr(R P Pᴴ Rᴴ)`. -/
theorem ofReal_snrRadar {ν μ : Type*} [Fintype ν] [Fintype μ]
    (σrSq : ℝ) (R : Matrix ν ν ℂ) (P : Matrix ν μ ℂ) :
    (snrRadar σrSq R P : ℂ) = (σrSq : ℂ)⁻¹ * (R * P * Pᴴ * Rᴴ).trace := by
  rw [snrRadar_def]
  have him : ((R * P * Pᴴ * Rᴴ).trace).im = 0 := trace_mul_conjTranspose_im R P
  apply Complex.ext
  · simp [Complex.mul_re, him]
  · simp [Complex.mul_im, him]

end Papers.arxiv_2303_05701
