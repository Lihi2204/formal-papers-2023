module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Radbord, Italo Atzeni, Antti Tölli,
   "Enhanced Uplink Data Detection for Massive MIMO with 1-Bit ADCs: Analysis and Joint
   Detection", arXiv:2312.04183 (v3), https://arxiv.org/abs/2312.04183. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Vec
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# System Model for Massive MIMO Uplink with 1-Bit ADCs

This module formalizes the scalar special functions, 1-bit quantization operator, vectorized
multi-UE correlated Rayleigh fading channel model, Bussgang linear minimum mean squared error
(BLMMSE) channel estimation, and correlation parameters from Sections I, II, II-A, and III-A of
Amin Radbord, Italo Atzeni, and Antti Tölli, *"Enhanced Uplink Data Detection for Massive MIMO with
1-Bit ADCs: Analysis and Joint Detection"* (`arXiv:2312.04183v3`).

## Main declarations

* `Papers.«arxiv-2312.04183».phiErf`, `Papers.«arxiv-2312.04183».complexPhiErf`,
  `Papers.«arxiv-2312.04183».omegaArcsin`: Gauss error function $\Phi$, componentwise complex error
  function $\Phi(\Re[z]) + j\,\Phi(\Im[z])$, and normalized arcsine $\Omega(x) = \frac{2}{\pi}
  \arcsin(x)$.
* `Papers.«arxiv-2312.04183».oneBitScale`, `Papers.«arxiv-2312.04183».oneBitQuantizeScalar`,
  `Papers.«arxiv-2312.04183».oneBitQuantizeSet`, `Papers.«arxiv-2312.04183».oneBitQuantizeVec`,
  `Papers.«arxiv-2312.04183».oneBitQuantizeMat`: 1-bit ADC amplitude factor
  $\sqrt{(\rho K + 1)/2}$, complex quantizer $Q(\cdot)$, and quantization alphabet $\mathcal{Q}$.
* `Papers.«arxiv-2312.04183».channelBlockCov`, `Papers.«arxiv-2312.04183».kroneckerPilot`,
  `Papers.«arxiv-2312.04183».kroneckerPilotUE`, `Papers.«arxiv-2312.04183».receivedPilotMat`,
  `Papers.«arxiv-2312.04183».receivedPilotVec`,
  `Papers.«arxiv-2312.04183».vec_receivedPilotMat`: block-diagonal channel covariance
  $\mathbf{C}_{\mathbf{h}}$ (via `Matrix.blockDiagonal`), Kronecker pilot matrices
  $\bar{\mathbf{P}} = \mathbf{P} \otimes \mathbf{I}_M$ and $\bar{\mathbf{P}}_k = \mathbf{p}_k
  \otimes \mathbf{I}_M$, and equivalence with Mathlib's column-major `Matrix.vec`.
* `Papers.«arxiv-2312.04183».pilotSignalCov`, `Papers.«arxiv-2312.04183».alphaParam`,
  `Papers.«arxiv-2312.04183».betaParam`, `Papers.«arxiv-2312.04183».zetaParam`,
  `Papers.«arxiv-2312.04183».etaParam`, `Papers.«arxiv-2312.04183».pilotBussgangGain`,
  `Papers.«arxiv-2312.04183».quantizedPilotCovClosedForm`,
  `Papers.«arxiv-2312.04183».quantizedCrossCovClosedForm`: unquantized pilot covariance
  $\mathbf{C}_{\mathbf{y}_{\mathrm{p}}}$, variance and correlation parameters, Bussgang gain
  matrix $\mathbf{A}_{\mathrm{p}} = \sqrt{\frac{2}{\pi}(\rho K + 1)}\,
  \mathrm{diag}(\mathbf{C}_{\mathbf{y}_{\mathrm{p}}})^{-1/2}$, and closed-form arcsine-law
  covariance matrices $\mathbf{C}_{\mathbf{r}_{\mathrm{p}}}$ and
  $\mathbf{C}_{\mathbf{r}\mathbf{r}_{\mathrm{p}}}$.
* `Papers.«arxiv-2312.04183».blmmseChannelEstVec`, `Papers.«arxiv-2312.04183».blmmseChannelEstUE`,
  `Papers.«arxiv-2312.04183».blmmseChannelEstMat`: BLMMSE channel estimators $\hat{\mathbf{h}}$,
  $\hat{\mathbf{h}}_k$, and $\hat{\mathbf{H}}$.

## Source correspondence

* Section I Notation & Section III-A (`\label{sec:Intro}`, `\label{sec:Ex_A}`):
  `phiErf`, `complexPhiErf`, `omegaArcsin`.
* Section II, Eq. `\eqref{eq:Q}` (`\label{sec:Sys}`):
  `oneBitScale`, `oneBitQuantizeScalar`, `oneBitQuantizeSet`, `oneBitQuantizeVec`,
  `oneBitQuantizeMat`.
* Section II-A, Eqs. `\eqref{eq:Yp}`, `\eqref{rp}`, `\eqref{eq:Ap}`, `\eqref{eq:h_hat_k}`,
  `\eqref{eq:Crp}` (`\label{sec:SM_A}`) and Section III-A, Eqs. `\eqref{eq:zeta}`,
  `\eqref{eq:eta}`, `\eqref{eq:Crrp}` (`\label{sec:Ex_A}`): `channelBlockCov`, `kroneckerPilot`,
  `kroneckerPilotUE`, `receivedPilotMat`, `receivedPilotVec`, `vec_receivedPilotMat`,
  `quantizedPilotVec`, `pilotSignalCov`, `alphaParam`, `betaParam`, `zetaParam`, `etaParam`,
  `pilotBussgangGain`, `quantizedPilotCovClosedForm`, `quantizedCrossCovClosedForm`,
  `blmmseChannelEstVec`, `blmmseChannelEstUE`, `blmmseChannelEstMat`.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_04183

open scoped Matrix ComplexConjugate Real Kronecker ComplexOrder
open Matrix Complex Real

/-! ### Special Functions ($\Phi$ and $\Omega$) -/

/-- Error function $\Phi(x) = \frac{2}{\sqrt{\pi}} \int_0^x e^{-t^2}\,\mathrm{d}t$. -/
def phiErf (x : ℝ) : ℝ := TauCeti.Real.erf x

/-- Unfolding lemma for `phiErf`. -/
theorem phiErf_def (x : ℝ) : phiErf x = TauCeti.Real.erf x := (rfl)

/-- Integral representation $\Phi(x) = \frac{2}{\sqrt{\pi}} \int_0^x e^{-t^2}\,\mathrm{d}t$ of
`phiErf`. -/
theorem phiErf_eq_integral (x : ℝ) :
    phiErf x = 2 / √π * ∫ t in (0 : ℝ)..x, rexp (-t ^ 2) :=
  TauCeti.Real.erf_def x

@[simp]
theorem phiErf_zero : phiErf 0 = 0 := TauCeti.Real.erf_zero

@[simp]
theorem phiErf_neg (x : ℝ) : phiErf (-x) = -phiErf x := TauCeti.Real.erf_neg x

/-- `phiErf` is continuous on $\mathbb{R}$. -/
theorem continuous_phiErf : Continuous phiErf := TauCeti.Real.continuous_erf

/-- `phiErf` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_phiErf : StrictMono phiErf := TauCeti.Real.strictMono_erf

/-- Componentwise complex extension $\Phi(\Re[z]) + j\,\Phi(\Im[z])$ of `phiErf`. -/
def complexPhiErf (z : ℂ) : ℂ := ⟨phiErf z.re, phiErf z.im⟩

/-- Unfolding lemma for `complexPhiErf`. -/
theorem complexPhiErf_def (z : ℂ) : complexPhiErf z = ⟨phiErf z.re, phiErf z.im⟩ := (rfl)

@[simp]
theorem complexPhiErf_re (z : ℂ) : (complexPhiErf z).re = phiErf z.re := (rfl)

@[simp]
theorem complexPhiErf_im (z : ℂ) : (complexPhiErf z).im = phiErf z.im := (rfl)

@[simp]
theorem complexPhiErf_zero : complexPhiErf 0 = 0 := by
  apply Complex.ext <;> simp

/-- Componentwise complex error function commutes with complex conjugation. -/
theorem complexPhiErf_conj (z : ℂ) : complexPhiErf (star z) = star (complexPhiErf z) := by
  apply Complex.ext <;> simp

/-- Normalized arcsine function $\Omega(x) = \frac{2}{\pi} \arcsin(x)$. -/
def omegaArcsin (x : ℝ) : ℝ := 2 / π * Real.arcsin x

/-- Unfolding lemma for `omegaArcsin`. -/
theorem omegaArcsin_def (x : ℝ) : omegaArcsin x = 2 / π * Real.arcsin x := (rfl)

@[simp]
theorem omegaArcsin_zero : omegaArcsin 0 = 0 := by
  simp [omegaArcsin_def]

@[simp]
theorem omegaArcsin_one : omegaArcsin 1 = 1 := by
  rw [omegaArcsin_def, Real.arcsin_one]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Evaluation of `omegaArcsin` at $-1$. -/
theorem omegaArcsin_neg_one : omegaArcsin (-1) = -1 := by
  rw [omegaArcsin_def, Real.arcsin_neg, Real.arcsin_one]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp

@[simp]
theorem omegaArcsin_neg (x : ℝ) : omegaArcsin (-x) = -omegaArcsin x := by
  rw [omegaArcsin_def, omegaArcsin_def, Real.arcsin_neg]
  ring

/-- `omegaArcsin` is continuous on $\mathbb{R}$. -/
theorem continuous_omegaArcsin : Continuous omegaArcsin :=
  continuous_const.mul Real.continuous_arcsin

/-- Exact evaluation $\Omega(1/2) = 1/3$. -/
theorem omegaArcsin_half : omegaArcsin (1 / 2) = 1 / 3 := by
  rw [omegaArcsin_def]
  have harcsin : Real.arcsin (1 / 2) = π / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  rw [harcsin]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- The magnitude of $\Omega(x) = \frac{2}{\pi} \arcsin(x)$ is at most $1$. -/
theorem abs_omegaArcsin_le_one (x : ℝ) : |omegaArcsin x| ≤ 1 := by
  rw [omegaArcsin_def, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / π)]
  have h1 : |Real.arcsin x| ≤ π / 2 :=
    abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin x, Real.arcsin_le_pi_div_two x⟩
  have hpi : 0 < (π : ℝ) := Real.pi_pos
  calc
    2 / π * |Real.arcsin x| ≤ 2 / π * (π / 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 := by field_simp

/-! ### 1-Bit Quantization Function $Q(\cdot)$ -/

/-- The 1-bit ADC amplitude scaling factor $\sqrt{\frac{\rho K + 1}{2}}$. -/
def oneBitScale (ρ : ℝ) (K : ℕ) : ℝ := √((ρ * (K : ℝ) + 1) / 2)

/-- Unfolding lemma for `oneBitScale`. -/
theorem oneBitScale_def (ρ : ℝ) (K : ℕ) : oneBitScale ρ K = √((ρ * (K : ℝ) + 1) / 2) := (rfl)

/-- For $\rho \ge 0$, `oneBitScale ρ K` is strictly positive. -/
theorem oneBitScale_pos {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) : 0 < oneBitScale ρ K := by
  rw [oneBitScale_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- `oneBitScale` is always nonnegative. -/
theorem oneBitScale_nonneg (ρ : ℝ) (K : ℕ) : 0 ≤ oneBitScale ρ K :=
  Real.sqrt_nonneg _

/-- For $\rho \ge 0$, `oneBitScale ρ K ^ 2 = (ρ * K + 1) / 2`. -/
theorem sq_oneBitScale {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) :
    oneBitScale ρ K ^ 2 = (ρ * (K : ℝ) + 1) / 2 := by
  rw [oneBitScale_def]
  exact Real.sq_sqrt (by positivity)

/-- Scalar 1-bit complex quantizer
$Q(z) = \sqrt{\frac{\rho K + 1}{2}} (\mathrm{sgn}(\Re[z]) + j\,\mathrm{sgn}(\Im[z]))$. -/
def oneBitQuantizeScalar (ρ : ℝ) (K : ℕ) (z : ℂ) : ℂ :=
  (oneBitScale ρ K : ℂ) * ⟨Real.sign z.re, Real.sign z.im⟩

/-- Unfolding lemma for `oneBitQuantizeScalar`. -/
theorem oneBitQuantizeScalar_def (ρ : ℝ) (K : ℕ) (z : ℂ) :
    oneBitQuantizeScalar ρ K z = (oneBitScale ρ K : ℂ) * ⟨Real.sign z.re, Real.sign z.im⟩ := (rfl)

@[simp]
theorem oneBitQuantizeScalar_re (ρ : ℝ) (K : ℕ) (z : ℂ) :
    (oneBitQuantizeScalar ρ K z).re = oneBitScale ρ K * Real.sign z.re := by
  simp [oneBitQuantizeScalar_def]

@[simp]
theorem oneBitQuantizeScalar_im (ρ : ℝ) (K : ℕ) (z : ℂ) :
    (oneBitQuantizeScalar ρ K z).im = oneBitScale ρ K * Real.sign z.im := by
  simp [oneBitQuantizeScalar_def]

/-- Scalar 1-bit quantization commutes with complex conjugation. -/
theorem oneBitQuantizeScalar_conj (ρ : ℝ) (K : ℕ) (z : ℂ) :
    oneBitQuantizeScalar ρ K (star z) = star (oneBitQuantizeScalar ρ K z) := by
  apply Complex.ext <;> simp [Real.sign_neg]

private lemma sign_sq_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sign x * Real.sign x = 1 := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt]; ring
  · exact (hx rfl).elim
  · rw [Real.sign_of_pos hgt]; ring

/-- When both real and imaginary parts of $z$ are nonzero and $\rho \ge 0$, $|Q(z)|^2 = \rho K + 1$.
-/
theorem normSq_oneBitQuantizeScalar {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) {z : ℂ}
    (hre : z.re ≠ 0) (him : z.im ≠ 0) :
    Complex.normSq (oneBitQuantizeScalar ρ K z) = ρ * (K : ℝ) + 1 := by
  rw [Complex.normSq_apply, oneBitQuantizeScalar_re, oneBitQuantizeScalar_im]
  have h1 : Real.sign z.re * Real.sign z.re = 1 := sign_sq_of_ne_zero hre
  have h2 : Real.sign z.im * Real.sign z.im = 1 := sign_sq_of_ne_zero him
  have hsq : oneBitScale ρ K ^ 2 = (ρ * (K : ℝ) + 1) / 2 := sq_oneBitScale hρ K
  calc
    oneBitScale ρ K * Real.sign z.re * (oneBitScale ρ K * Real.sign z.re) +
        oneBitScale ρ K * Real.sign z.im * (oneBitScale ρ K * Real.sign z.im)
      = oneBitScale ρ K ^ 2 * (Real.sign z.re * Real.sign z.re +
          Real.sign z.im * Real.sign z.im) := by ring
    _ = (ρ * (K : ℝ) + 1) / 2 * (1 + 1) := by rw [hsq, h1, h2]
    _ = ρ * (K : ℝ) + 1 := by ring

/-- When both real and imaginary parts of $z$ are nonzero and $\rho \ge 0$,
$Q(z) Q(z)^* = \rho K + 1$. -/
theorem mul_star_oneBitQuantizeScalar {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) {z : ℂ}
    (hre : z.re ≠ 0) (him : z.im ≠ 0) :
    oneBitQuantizeScalar ρ K z * star (oneBitQuantizeScalar ρ K z) =
      ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, normSq_oneBitQuantizeScalar hρ K hre him]

/-- The 4-point scalar 1-bit quantization output alphabet
$\mathcal{Q} = \sqrt{\frac{\rho K + 1}{2}} \{\pm 1 \pm j\}$. -/
def oneBitQuantizeSet (ρ : ℝ) (K : ℕ) : Set ℂ :=
  {w | ∃ s₁ ∈ ({-1, 1} : Set ℝ), ∃ s₂ ∈ ({-1, 1} : Set ℝ),
    w = (oneBitScale ρ K : ℂ) * ⟨s₁, s₂⟩}

/-- Unfolding lemma for `oneBitQuantizeSet`. -/
theorem oneBitQuantizeSet_def (ρ : ℝ) (K : ℕ) :
    oneBitQuantizeSet ρ K =
      {w | ∃ s₁ ∈ ({-1, 1} : Set ℝ), ∃ s₂ ∈ ({-1, 1} : Set ℝ),
        w = (oneBitScale ρ K : ℂ) * ⟨s₁, s₂⟩} := (rfl)

private lemma sign_mem_pair_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    Real.sign x ∈ ({-1, 1} : Set ℝ) := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · left; exact Real.sign_of_neg hlt
  · exact (hx rfl).elim
  · right; exact Real.sign_of_pos hgt

/-- For any complex number $z$ with nonzero real and imaginary parts, $Q(z) \in \mathcal{Q}$. -/
theorem oneBitQuantizeScalar_mem_oneBitQuantizeSet (ρ : ℝ) (K : ℕ) {z : ℂ}
    (hre : z.re ≠ 0) (him : z.im ≠ 0) :
    oneBitQuantizeScalar ρ K z ∈ oneBitQuantizeSet ρ K :=
  ⟨Real.sign z.re, sign_mem_pair_of_ne_zero hre,
    Real.sign z.im, sign_mem_pair_of_ne_zero him, rfl⟩

/-- Entrywise 1-bit quantization $Q(\mathbf{y})$ of a complex vector $\mathbf{y}$. -/
def oneBitQuantizeVec (ρ : ℝ) (K : ℕ) {ι : Type*} (y : ι → ℂ) : ι → ℂ :=
  fun i ↦ oneBitQuantizeScalar ρ K (y i)

/-- Unfolding lemma for `oneBitQuantizeVec`. -/
theorem oneBitQuantizeVec_def (ρ : ℝ) (K : ℕ) {ι : Type*} (y : ι → ℂ) :
    oneBitQuantizeVec ρ K y = fun i ↦ oneBitQuantizeScalar ρ K (y i) := (rfl)

@[simp]
theorem oneBitQuantizeVec_apply (ρ : ℝ) (K : ℕ) {ι : Type*} (y : ι → ℂ) (i : ι) :
    oneBitQuantizeVec ρ K y i = oneBitQuantizeScalar ρ K (y i) := (rfl)

/-- Entrywise 1-bit quantization $Q(\mathbf{X})$ of a complex matrix $\mathbf{X}$. -/
def oneBitQuantizeMat (ρ : ℝ) (K : ℕ) {m n : Type*} (X : Matrix m n ℂ) : Matrix m n ℂ :=
  X.map (oneBitQuantizeScalar ρ K)

/-- Unfolding lemma for `oneBitQuantizeMat`. -/
theorem oneBitQuantizeMat_def (ρ : ℝ) (K : ℕ) {m n : Type*} (X : Matrix m n ℂ) :
    oneBitQuantizeMat ρ K X = X.map (oneBitQuantizeScalar ρ K) := (rfl)

@[simp]
theorem oneBitQuantizeMat_apply (ρ : ℝ) (K : ℕ) {m n : Type*} (X : Matrix m n ℂ) (i : m) (j : n) :
    oneBitQuantizeMat ρ K X i j = oneBitQuantizeScalar ρ K (X i j) := (rfl)

/-! ### Channel Model, Kronecker Pilot Structure, and BLMMSE Estimator -/

/-- Inverse of `Matrix.vec`: reconstructs an $M \times K$ channel matrix from a stacked
$K \times M \to \mathbb{C}$ vector. -/
def vecInv {M_idx K_idx : Type*} (h : K_idx × M_idx → ℂ) : Matrix M_idx K_idx ℂ :=
  Matrix.of fun m k ↦ h (k, m)

/-- Unfolding lemma for `vecInv`. -/
theorem vecInv_def {M_idx K_idx : Type*} (h : K_idx × M_idx → ℂ) :
    vecInv h = Matrix.of fun m k ↦ h (k, m) := (rfl)

@[simp]
theorem vecInv_apply {M_idx K_idx : Type*} (h : K_idx × M_idx → ℂ) (m : M_idx) (k : K_idx) :
    vecInv h m k = h (k, m) := (rfl)

@[simp]
theorem vec_vecInv {M_idx K_idx : Type*} (h : K_idx × M_idx → ℂ) :
    Matrix.vec (vecInv h) = h := (rfl)

@[simp]
theorem vecInv_vec {M_idx K_idx : Type*} (H : Matrix M_idx K_idx ℂ) :
    vecInv H.vec = H := (rfl)

/-- Block-diagonal multi-UE channel covariance matrix
$\mathbf{C}_{\mathbf{h}} = \mathrm{blkdiag}(\mathbf{C}_{\mathbf{h}_1}, \ldots,
\mathbf{C}_{\mathbf{h}_K}) \in \mathbb{C}^{MK \times MK}$, constructed from Mathlib's
`Matrix.blockDiagonal` reindexed to match column-major `K_idx × M_idx` indexing. -/
def channelBlockCov {K_idx M_idx : Type*} [DecidableEq K_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) : Matrix (K_idx × M_idx) (K_idx × M_idx) ℂ :=
  (Matrix.blockDiagonal C_h).reindex (Equiv.prodComm M_idx K_idx) (Equiv.prodComm M_idx K_idx)

/-- Unfolding lemma for `channelBlockCov`. -/
theorem channelBlockCov_def {K_idx M_idx : Type*} [DecidableEq K_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) :
    channelBlockCov C_h =
      (Matrix.blockDiagonal C_h).reindex
        (Equiv.prodComm M_idx K_idx) (Equiv.prodComm M_idx K_idx) := (rfl)

@[simp]
theorem channelBlockCov_apply {K_idx M_idx : Type*} [DecidableEq K_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (p q : K_idx × M_idx) :
    channelBlockCov C_h p q = if p.1 = q.1 then C_h p.1 p.2 q.2 else 0 := by
  simp [channelBlockCov_def, Matrix.blockDiagonal_apply]

/-- Diagonal block entry of `channelBlockCov` for UE $k$. -/
theorem channelBlockCov_apply_same {K_idx M_idx : Type*} [DecidableEq K_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (k : K_idx) (m n : M_idx) :
    channelBlockCov C_h (k, m) (k, n) = C_h k m n := by
  simp

/-- Off-diagonal block entry of `channelBlockCov` for distinct UEs $k_1 \neq k_2$. -/
theorem channelBlockCov_apply_ne {K_idx M_idx : Type*} [DecidableEq K_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) {k₁ k₂ : K_idx} (hk : k₁ ≠ k₂) (m n : M_idx) :
    channelBlockCov C_h (k₁, m) (k₂, n) = 0 := by
  simp [hk]

/-- Conjugate transpose commutes with `channelBlockCov`. -/
theorem channelBlockCov_conjTranspose {K_idx M_idx : Type*} [DecidableEq K_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) :
    (channelBlockCov C_h)ᴴ = channelBlockCov (fun k ↦ (C_h k)ᴴ) := by
  ext ⟨k₁, m₁⟩ ⟨k₂, m₂⟩
  by_cases h : k₁ = k₂
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Multiplication distributes across `channelBlockCov`. -/
theorem channelBlockCov_mul {K_idx M_idx : Type*} [Fintype K_idx] [Fintype M_idx]
    [DecidableEq K_idx] (A B : K_idx → Matrix M_idx M_idx ℂ) :
    channelBlockCov A * channelBlockCov B = channelBlockCov (fun k ↦ A k * B k) := by
  ext ⟨k₁, m₁⟩ ⟨k₂, m₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : k₁ = k₂
  · subst h
    rw [Finset.sum_eq_single k₁]
    · simp [Matrix.mul_apply]
    · intro k' _ hk'; refine Finset.sum_eq_zero fun m' _ ↦ ?_; simp [Ne.symm hk']
    · intro hk; exact (hk (Finset.mem_univ k₁)).elim
  · rw [channelBlockCov_apply_ne _ h]
    refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun m' _ ↦ ?_
    by_cases h1 : k₁ = k'
    · subst h1; simp [h]
    · simp [h1]

/-- If each $\mathbf{C}_{\mathbf{h}_k}$ is Hermitian, then $\mathbf{C}_{\mathbf{h}}$ is Hermitian.
-/
theorem isHermitian_channelBlockCov {K_idx M_idx : Type*} [DecidableEq K_idx]
    {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ k, (C_h k).IsHermitian) :
    (channelBlockCov C_h).IsHermitian := by
  rw [IsHermitian, channelBlockCov_conjTranspose]
  exact congrArg channelBlockCov (funext fun k ↦ (hC k).eq)

/-- If each $\mathbf{C}_{\mathbf{h}_k}$ is positive semidefinite, then
$\mathbf{C}_{\mathbf{h}}$ is positive semidefinite. -/
theorem posSemidef_channelBlockCov {K_idx M_idx : Type*} [Finite K_idx] [Finite M_idx]
    [DecidableEq K_idx] {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ k, (C_h k).PosSemidef) :
    (channelBlockCov C_h).PosSemidef := by
  classical
  have := Fintype.ofFinite K_idx
  have := Fintype.ofFinite M_idx
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_channelBlockCov fun k ↦ (hC k).isHermitian, fun x ↦ ?_⟩
  have hsum :
      star x ⬝ᵥ channelBlockCov C_h *ᵥ x =
        ∑ k : K_idx, star (fun m ↦ x (k, m)) ⬝ᵥ C_h k *ᵥ (fun m ↦ x (k, m)) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; refine Finset.sum_eq_zero fun m' _ ↦ ?_; simp [Ne.symm hk']
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  rw [hsum]
  exact Finset.sum_nonneg fun k _ ↦ (hC k).dotProduct_mulVec_nonneg (fun m ↦ x (k, m))

/-- If each $\mathbf{C}_{\mathbf{h}_k}$ is positive definite, then
$\mathbf{C}_{\mathbf{h}}$ is positive definite. -/
theorem posDef_channelBlockCov {K_idx M_idx : Type*} [Finite K_idx] [Finite M_idx]
    [DecidableEq K_idx] {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ k, (C_h k).PosDef) :
    (channelBlockCov C_h).PosDef := by
  classical
  have := Fintype.ofFinite K_idx
  have := Fintype.ofFinite M_idx
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_channelBlockCov fun k ↦ (hC k).isHermitian, fun {x} hx ↦ ?_⟩
  have hsum :
      star x ⬝ᵥ channelBlockCov C_h *ᵥ x =
        ∑ k : K_idx, star (fun m ↦ x (k, m)) ⬝ᵥ C_h k *ᵥ (fun m ↦ x (k, m)) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; refine Finset.sum_eq_zero fun m' _ ↦ ?_; simp [Ne.symm hk']
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  rw [hsum]
  have hne : ∃ k : K_idx, (fun m ↦ x (k, m)) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hx
    ext ⟨k, m⟩
    exact congrFun (hnone k) m
  rcases hne with ⟨k₀, hk₀⟩
  exact Finset.sum_pos' (fun k _ ↦ (hC k).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨k₀, Finset.mem_univ k₀, (hC k₀).dotProduct_mulVec_pos hk₀⟩

/-- Kronecker-expanded pilot matrix $\bar{\mathbf{P}} = \mathbf{P} \otimes \mathbf{I}_M \in
\mathbb{C}^{M\tau \times MK}$. -/
def kroneckerPilot (M_idx : Type*) [DecidableEq M_idx] {τ_idx K_idx : Type*}
    (P : Matrix τ_idx K_idx ℂ) : Matrix (τ_idx × M_idx) (K_idx × M_idx) ℂ :=
  P ⊗ₖ (1 : Matrix M_idx M_idx ℂ)

/-- Unfolding lemma for `kroneckerPilot`. -/
theorem kroneckerPilot_def (M_idx : Type*) [DecidableEq M_idx] {τ_idx K_idx : Type*}
    (P : Matrix τ_idx K_idx ℂ) :
    kroneckerPilot M_idx P = P ⊗ₖ (1 : Matrix M_idx M_idx ℂ) := (rfl)

@[simp]
theorem kroneckerPilot_apply (M_idx : Type*) [DecidableEq M_idx] {τ_idx K_idx : Type*}
    (P : Matrix τ_idx K_idx ℂ) (p : τ_idx × M_idx) (q : K_idx × M_idx) :
    kroneckerPilot M_idx P p q = if p.2 = q.2 then P p.1 q.1 else 0 := by
  rw [kroneckerPilot_def, Matrix.kronecker_apply, Matrix.one_apply]
  split_ifs with h <;> simp

/-- Per-UE Kronecker-expanded pilot matrix $\bar{\mathbf{P}}_k = \mathbf{p}_k \otimes \mathbf{I}_M
\in \mathbb{C}^{M\tau \times M}$. -/
def kroneckerPilotUE (M_idx : Type*) [DecidableEq M_idx] {τ_idx K_idx : Type*}
    (P : Matrix τ_idx K_idx ℂ) (k : K_idx) : Matrix (τ_idx × M_idx) M_idx ℂ :=
  (P ⊗ₖ (1 : Matrix M_idx M_idx ℂ)).submatrix id (Prod.mk k)

/-- Unfolding lemma for `kroneckerPilotUE`. -/
theorem kroneckerPilotUE_def (M_idx : Type*) [DecidableEq M_idx] {τ_idx K_idx : Type*}
    (P : Matrix τ_idx K_idx ℂ) (k : K_idx) :
    kroneckerPilotUE M_idx P k =
      (P ⊗ₖ (1 : Matrix M_idx M_idx ℂ)).submatrix id (Prod.mk k) := (rfl)

@[simp]
theorem kroneckerPilotUE_apply (M_idx : Type*) [DecidableEq M_idx] {τ_idx K_idx : Type*}
    (P : Matrix τ_idx K_idx ℂ) (k : K_idx) (p : τ_idx × M_idx) (m : M_idx) :
    kroneckerPilotUE M_idx P k p m = if p.2 = m then P p.1 k else 0 := by
  rw [kroneckerPilotUE_def, Matrix.submatrix_apply, id_eq, Matrix.kronecker_apply,
    Matrix.one_apply]
  split_ifs with h <;> simp

/-- Unquantized received pilot signal matrix
$\mathbf{Y}_{\mathrm{p}} = \sqrt{\rho}\,\mathbf{H}\mathbf{P}^{\mathrm{H}} + \mathbf{Z}_{\mathrm{p}}
\in \mathbb{C}^{M \times \tau}$. -/
def receivedPilotMat (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx]
    (H : Matrix M_idx K_idx ℂ) (P : Matrix τ_idx K_idx ℂ) (Z_p : Matrix M_idx τ_idx ℂ) :
    Matrix M_idx τ_idx ℂ :=
  (√ρ : ℂ) • (H * Pᴴ) + Z_p

/-- Unfolding lemma for `receivedPilotMat`. -/
theorem receivedPilotMat_def (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx]
    (H : Matrix M_idx K_idx ℂ) (P : Matrix τ_idx K_idx ℂ) (Z_p : Matrix M_idx τ_idx ℂ) :
    receivedPilotMat ρ H P Z_p = (√ρ : ℂ) • (H * Pᴴ) + Z_p := (rfl)

/-- Vectorized unquantized received pilot signal
$\mathbf{y}_{\mathrm{p}} = \sqrt{\rho}\,\bar{\mathbf{P}}^*\mathbf{h} + \mathbf{z}_{\mathrm{p}} \in
\mathbb{C}^{M\tau}$. -/
def receivedPilotVec (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx]
    [DecidableEq M_idx] (P : Matrix τ_idx K_idx ℂ) (h : K_idx × M_idx → ℂ)
    (z_p : τ_idx × M_idx → ℂ) : τ_idx × M_idx → ℂ :=
  (√ρ : ℂ) • ((kroneckerPilot M_idx P).map star *ᵥ h) + z_p

/-- Unfolding lemma for `receivedPilotVec`. -/
theorem receivedPilotVec_def (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx]
    [DecidableEq M_idx] (P : Matrix τ_idx K_idx ℂ) (h : K_idx × M_idx → ℂ)
    (z_p : τ_idx × M_idx → ℂ) :
    receivedPilotVec ρ P h z_p =
      (√ρ : ℂ) • ((kroneckerPilot M_idx P).map star *ᵥ h) + z_p := (rfl)

/-- Vectorization identity `Matrix.vec (Y_p) = y_p` derived via `Matrix.kronecker_mulVec_vec`. -/
theorem vec_receivedPilotMat (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx]
    [DecidableEq M_idx] (H : Matrix M_idx K_idx ℂ) (P : Matrix τ_idx K_idx ℂ)
    (Z_p : Matrix M_idx τ_idx ℂ) :
    Matrix.vec (receivedPilotMat ρ H P Z_p) = receivedPilotVec ρ P H.vec Z_p.vec := by
  have hmap : (kroneckerPilot M_idx P).map star = P.map star ⊗ₖ (1 : Matrix M_idx M_idx ℂ) := by
    ext ⟨u, m⟩ ⟨k, n⟩
    simp only [Matrix.map_apply, kroneckerPilot_apply, Matrix.kronecker_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hkron : (P.map star ⊗ₖ (1 : Matrix M_idx M_idx ℂ)) *ᵥ H.vec = Matrix.vec (H * Pᴴ) := by
    rw [Matrix.kronecker_mulVec_vec (1 : Matrix M_idx M_idx ℂ) H (P.map star), Matrix.one_mul]
    rfl
  rw [receivedPilotMat_def, receivedPilotVec_def, Matrix.vec_add, Matrix.vec_smul, hmap, hkron]

/-- Quantized received pilot vector $\mathbf{r}_{\mathrm{p}} = Q(\mathbf{y}_{\mathrm{p}}) \in
\mathbb{C}^{M\tau}$. -/
def quantizedPilotVec (ρ : ℝ) (K : ℕ) {τ_idx M_idx : Type*}
    (y_p : τ_idx × M_idx → ℂ) : τ_idx × M_idx → ℂ :=
  oneBitQuantizeVec ρ K y_p

/-- Unfolding lemma for `quantizedPilotVec`. -/
theorem quantizedPilotVec_def (ρ : ℝ) (K : ℕ) {τ_idx M_idx : Type*}
    (y_p : τ_idx × M_idx → ℂ) :
    quantizedPilotVec ρ K y_p = oneBitQuantizeVec ρ K y_p := (rfl)

@[simp]
theorem quantizedPilotVec_apply (ρ : ℝ) (K : ℕ) {τ_idx M_idx : Type*}
    (y_p : τ_idx × M_idx → ℂ) (p : τ_idx × M_idx) :
    quantizedPilotVec ρ K y_p p = oneBitQuantizeScalar ρ K (y_p p) := (rfl)

/-- Unquantized received pilot covariance matrix
$\mathbf{C}_{\mathbf{y}_{\mathrm{p}}} = \rho \bar{\mathbf{P}}^* \mathbf{C}_{\mathbf{h}}
\bar{\mathbf{P}}^{\mathrm{T}} + \mathbf{I}_{M\tau} \in \mathbb{C}^{M\tau \times M\tau}$. -/
def pilotSignalCov (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ) :
    Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ :=
  (ρ : ℂ) • ((kroneckerPilot M_idx P).map star * channelBlockCov C_h *
    (kroneckerPilot M_idx P)ᵀ) + 1

/-- Unfolding lemma for `pilotSignalCov`. -/
theorem pilotSignalCov_def (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ) :
    pilotSignalCov ρ C_h P =
      (ρ : ℂ) • ((kroneckerPilot M_idx P).map star * channelBlockCov C_h *
        (kroneckerPilot M_idx P)ᵀ) + 1 := (rfl)

/-- Explicit entry formula for `pilotSignalCov`. -/
theorem pilotSignalCov_apply (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ) (p q : τ_idx × M_idx) :
    pilotSignalCov ρ C_h P p q =
      (ρ : ℂ) * (∑ k : K_idx, star (P p.1 k) * P q.1 k * C_h k p.2 q.2) +
        if p = q then 1 else 0 := by
  rw [pilotSignalCov_def, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply,
    smul_eq_mul]
  simp only [Matrix.mul_apply, map_apply, transpose_apply, kroneckerPilot_apply,
    channelBlockCov_apply, Fintype.sum_prod_type]
  refine congr_arg (· + if p = q then 1 else 0) (congr_arg ((ρ : ℂ) * ·) ?_)
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single q.2]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single p.2]
      · simp [mul_left_comm, mul_comm]
      · intro m' _ hm'; simp [Ne.symm hm']
      · intro hm; exact (hm (Finset.mem_univ p.2)).elim
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun m' _ ↦ ?_
      simp [hk']
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · intro m₂ _ hm₂; simp [Ne.symm hm₂]
  · intro hq; exact (hq (Finset.mem_univ q.2)).elim

private lemma star_ofReal_complex (r : ℝ) : star (r : ℂ) = (r : ℂ) := by simp

/-- If each $\mathbf{C}_{\mathbf{h}_k}$ is Hermitian, then $\mathbf{C}_{\mathbf{y}_{\mathrm{p}}}$
is Hermitian. -/
theorem isHermitian_pilotSignalCov (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx]
    [Fintype M_idx] [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ k, (C_h k).IsHermitian)
    (P : Matrix τ_idx K_idx ℂ) :
    (pilotSignalCov ρ C_h P).IsHermitian := by
  ext p q
  rw [conjTranspose_apply, pilotSignalCov_apply, pilotSignalCov_apply,
    star_add, star_mul, star_ofReal_complex, mul_comm _ (ρ : ℂ), star_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : star (C_h k q.2 p.2) = C_h k p.2 q.2 := congr_fun (congr_fun (hC k) p.2) q.2
    rw [star_mul, star_mul, star_star, hk]
    ring
  · by_cases hpq : p = q
    · subst hpq; simp
    · have hqp : q ≠ p := Ne.symm hpq
      simp [hpq, hqp]

/-- If $\rho \ge 0$ and each $\mathbf{C}_{\mathbf{h}_k}$ is positive semidefinite, then
$\mathbf{C}_{\mathbf{y}_{\mathrm{p}}}$ is positive definite. -/
theorem posDef_pilotSignalCov {ρ : ℝ} (hρ : 0 ≤ ρ) {M_idx K_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Finite τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ k, (C_h k).PosSemidef)
    (P : Matrix τ_idx K_idx ℂ) :
    (pilotSignalCov ρ C_h P).PosDef := by
  have := Fintype.ofFinite τ_idx
  have hT : (kroneckerPilot M_idx P)ᵀ = ((kroneckerPilot M_idx P).map star)ᴴ := by
    ext p q; simp [conjTranspose_apply, transpose_apply]
  have hpsd : (channelBlockCov C_h).PosSemidef := posSemidef_channelBlockCov hC
  have hmul :
      ((kroneckerPilot M_idx P).map star * channelBlockCov C_h *
        (kroneckerPilot M_idx P)ᵀ).PosSemidef := by
    rw [hT]
    exact hpsd.mul_mul_conjTranspose_same _
  rw [pilotSignalCov_def]
  exact PosDef.posSemidef_add (hmul.smul (Complex.nonneg_iff.mpr ⟨hρ, rfl⟩)) PosDef.one

/-- Per-antenna unquantized pilot variance parameter
$\alpha_m = \big[\rho \sum_{k=1}^K \mathbf{C}_{\mathbf{h}_k} + \mathbf{I}_M\big]_{m,m}$. -/
def alphaParam (ρ : ℝ) {M_idx K_idx : Type*} [Fintype K_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (m : M_idx) : ℝ :=
  ρ * (∑ k : K_idx, (C_h k m m).re) + 1

/-- Unfolding lemma for `alphaParam`. -/
theorem alphaParam_def (ρ : ℝ) {M_idx K_idx : Type*} [Fintype K_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (m : M_idx) :
    alphaParam ρ C_h m = ρ * (∑ k : K_idx, (C_h k m m).re) + 1 := (rfl)

/-- When $\rho \ge 0$ and each $(C_{\mathbf{h}_k})_{m,m}$ has nonnegative real part,
$\alpha_m > 0$. -/
theorem alphaParam_pos {ρ : ℝ} (hρ : 0 ≤ ρ) {M_idx K_idx : Type*} [Fintype K_idx]
    {C_h : K_idx → Matrix M_idx M_idx ℂ} {m : M_idx} (hC : ∀ k, 0 ≤ (C_h k m m).re) :
    0 < alphaParam ρ C_h m := by
  rw [alphaParam_def]
  have hsum : 0 ≤ ∑ k : K_idx, (C_h k m m).re := Finset.sum_nonneg fun k _ ↦ hC k
  positivity

/-- Explicit real-part formula for the diagonal entry
$[\mathbf{C}_{\mathbf{y}_{\mathrm{p}}}]_{(u,m),(u,m)}$ for any pilot matrix $\mathbf{P}$. -/
theorem pilotSignalCov_diag_re (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx]
    [Fintype M_idx] [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ) (u : τ_idx) (m : M_idx) :
    (pilotSignalCov ρ C_h P (u, m) (u, m)).re =
      ρ * (∑ k : K_idx, Complex.normSq (P u k) * (C_h k m m).re) + 1 := by
  have hterm : ∀ k : K_idx,
      (star (P u k) * P u k * C_h k m m).re = Complex.normSq (P u k) * (C_h k m m).re := by
    intro k
    have hmul : star (P u k) * P u k = (Complex.normSq (P u k) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hite : (if (u, m) = (u, m) then (1 : ℂ) else 0) = 1 := by simp
  rw [pilotSignalCov_apply, hite, Complex.add_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  congr 2
  exact Finset.sum_congr rfl fun k _ ↦ hterm k

/-- Positivity of the diagonal real part
$\Re([\mathbf{C}_{\mathbf{y}_{\mathrm{p}}}]_{(u,m),(u,m)}) > 0$ whenever $\rho \ge 0$ and each
diagonal channel variance $(C_{\mathbf{h}_k})_{m,m}$ has nonnegative real part. -/
theorem pilotSignalCov_diag_re_pos {ρ : ℝ} (hρ : 0 ≤ ρ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx]
    [Fintype M_idx] [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    {C_h : K_idx → Matrix M_idx M_idx ℂ} (P : Matrix τ_idx K_idx ℂ) (u : τ_idx) {m : M_idx}
    (hC : ∀ k, 0 ≤ (C_h k m m).re) :
    0 < (pilotSignalCov ρ C_h P (u, m) (u, m)).re := by
  rw [pilotSignalCov_diag_re]
  have hsum : 0 ≤ ∑ k : K_idx, Complex.normSq (P u k) * (C_h k m m).re :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Complex.normSq_nonneg _) (hC k)
  positivity

/-- When pilot entries have unit modulus ($|P_{u,k}|^2 = 1$), the diagonal entry
$[\mathbf{C}_{\mathbf{y}_{\mathrm{p}}}]_{(u,m),(u,m)}$ has real part equal to $\alpha_m$. -/
theorem pilotSignalCov_diag_re_eq_alphaParam (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx]
    [Fintype M_idx] [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) {P : Matrix τ_idx K_idx ℂ} (u : τ_idx) (m : M_idx)
    (hP : ∀ k, Complex.normSq (P u k) = 1) :
    (pilotSignalCov ρ C_h P (u, m) (u, m)).re = alphaParam ρ C_h m := by
  rw [pilotSignalCov_diag_re, alphaParam_def]
  simp [hP]

/-- Per-antenna unquantized data signal variance parameter
$\beta_m = \big[\rho \sum_{k=1}^K \mathbf{C}_{\mathbf{h}_k} |x_k|^2 + \mathbf{I}_M\big]_{m,m}$. -/
def betaParam (ρ : ℝ) {M_idx K_idx : Type*} [Fintype K_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (x : K_idx → ℂ) (m : M_idx) : ℝ :=
  ρ * (∑ k : K_idx, (C_h k m m).re * Complex.normSq (x k)) + 1

/-- Unfolding lemma for `betaParam`. -/
theorem betaParam_def (ρ : ℝ) {M_idx K_idx : Type*} [Fintype K_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (x : K_idx → ℂ) (m : M_idx) :
    betaParam ρ C_h x m = ρ * (∑ k : K_idx, (C_h k m m).re * Complex.normSq (x k)) + 1 := (rfl)

/-- When $\rho \ge 0$ and each $(C_{\mathbf{h}_k})_{m,m}$ has nonnegative real part,
$\beta_m > 0$. -/
theorem betaParam_pos {ρ : ℝ} (hρ : 0 ≤ ρ) {M_idx K_idx : Type*} [Fintype K_idx]
    {C_h : K_idx → Matrix M_idx M_idx ℂ} (x : K_idx → ℂ) {m : M_idx}
    (hC : ∀ k, 0 ≤ (C_h k m m).re) :
    0 < betaParam ρ C_h x m := by
  rw [betaParam_def]
  have hsum : 0 ≤ ∑ k : K_idx, (C_h k m m).re * Complex.normSq (x k) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hC k) (Complex.normSq_nonneg (x k))
  positivity

/-- Normalized pilot correlation coefficient
$\zeta_{m,n,u,v} = \frac{\rho}{\sqrt{\alpha_m \alpha_n}} \big[\sum_{k=1}^K
\mathbf{C}_{\mathbf{h}_k}^{\mathrm{T}} P_{u,k} P_{v,k}^*\big]_{m,n}$. -/
def zetaParam (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ)
    (m n : M_idx) (u v : τ_idx) : ℂ :=
  ((ρ / √(alphaParam ρ C_h m * alphaParam ρ C_h n) : ℝ) : ℂ) *
    ∑ k : K_idx, C_h k n m * P u k * star (P v k)

/-- Unfolding lemma for `zetaParam`. -/
theorem zetaParam_def (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ)
    (m n : M_idx) (u v : τ_idx) :
    zetaParam ρ C_h P m n u v =
      ((ρ / √(alphaParam ρ C_h m * alphaParam ρ C_h n) : ℝ) : ℂ) *
        ∑ k : K_idx, C_h k n m * P u k * star (P v k) := (rfl)

/-- Conjugate symmetry $\zeta_{n,m,v,u} = \zeta_{m,n,u,v}^*$ when each channel covariance
matrix $\mathbf{C}_{\mathbf{h}_k}$ is Hermitian. -/
theorem zetaParam_swap (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx]
    {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ k, (C_h k).IsHermitian)
    (P : Matrix τ_idx K_idx ℂ) (m n : M_idx) (u v : τ_idx) :
    zetaParam ρ C_h P n m v u = star (zetaParam ρ C_h P m n u v) := by
  rw [zetaParam_def, zetaParam_def, star_mul, star_ofReal_complex, mul_comm (star _), star_sum]
  congr 1
  · rw [mul_comm (alphaParam ρ C_h n)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : star (C_h k n m) = C_h k m n := congr_fun (congr_fun (hC k) m) n
    rw [star_mul, star_mul, star_star, hk]
    ring

/-- Normalized data-pilot cross-correlation coefficient
$\eta_{m,n,u} = \frac{\rho}{\sqrt{\alpha_n \beta_m}} \big[\sum_{k=1}^K
\mathbf{C}_{\mathbf{h}_k} x_k P_{u,k}\big]_{m,n}$. -/
def etaParam (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ) (x : K_idx → ℂ)
    (m n : M_idx) (u : τ_idx) : ℂ :=
  ((ρ / √(alphaParam ρ C_h n * betaParam ρ C_h x m) : ℝ) : ℂ) *
    ∑ k : K_idx, C_h k m n * x k * P u k

/-- Unfolding lemma for `etaParam`. -/
theorem etaParam_def (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ) (x : K_idx → ℂ)
    (m n : M_idx) (u : τ_idx) :
    etaParam ρ C_h P x m n u =
      ((ρ / √(alphaParam ρ C_h n * betaParam ρ C_h x m) : ℝ) : ℂ) *
        ∑ k : K_idx, C_h k m n * x k * P u k := (rfl)

/-- Pilot Bussgang gain matrix
$\mathbf{A}_{\mathrm{p}} = \sqrt{\frac{2}{\pi}(\rho K + 1)}\,
\mathrm{diag}(\mathbf{C}_{\mathbf{y}_{\mathrm{p}}})^{-1/2} \in \mathbb{C}^{M\tau \times M\tau}$.
-/
def pilotBussgangGain (ρ : ℝ) (K : ℕ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx]
    [Fintype M_idx] [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ) :
    Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ :=
  Matrix.diagonal fun p : τ_idx × M_idx ↦
    ((√(2 / π * (ρ * (K : ℝ) + 1)) / √((pilotSignalCov ρ C_h P p p).re) : ℝ) : ℂ)

/-- Unfolding lemma for `pilotBussgangGain`. -/
theorem pilotBussgangGain_def (ρ : ℝ) (K : ℕ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx]
    [Fintype M_idx] [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ) :
    pilotBussgangGain ρ K C_h P =
      Matrix.diagonal fun p : τ_idx × M_idx ↦
        ((√(2 / π * (ρ * (K : ℝ) + 1)) / √((pilotSignalCov ρ C_h P p p).re) : ℝ) : ℂ) := (rfl)

@[simp]
theorem pilotBussgangGain_apply_same (ρ : ℝ) (K : ℕ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx]
    [Fintype M_idx] [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ) (p : τ_idx × M_idx) :
    pilotBussgangGain ρ K C_h P p p =
      ((√(2 / π * (ρ * (K : ℝ) + 1)) / √((pilotSignalCov ρ C_h P p p).re) : ℝ) : ℂ) := by
  change (Matrix.diagonal fun q : τ_idx × M_idx ↦
    ((√(2 / π * (ρ * (K : ℝ) + 1)) / √((pilotSignalCov ρ C_h P q q).re) : ℝ) : ℂ)) p p = _
  exact diagonal_apply_eq _ p

@[simp]
theorem pilotBussgangGain_apply_ne (ρ : ℝ) (K : ℕ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx]
    [Fintype M_idx] [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ)
    {p q : τ_idx × M_idx} (hpq : p ≠ q) :
    pilotBussgangGain ρ K C_h P p q = 0 := by
  change (Matrix.diagonal fun r : τ_idx × M_idx ↦
    ((√(2 / π * (ρ * (K : ℝ) + 1)) / √((pilotSignalCov ρ C_h P r r).re) : ℝ) : ℂ)) p q = 0
  exact diagonal_apply_ne _ hpq

/-- Under unit-modulus pilot entries $|P_{u,k}|^2 = 1$, the diagonal entry of
`pilotBussgangGain` simplifies to $\sqrt{\frac{2}{\pi}(\rho K + 1)} / \sqrt{\alpha_m}$. -/
theorem pilotBussgangGain_apply_of_normSq_eq_one (ρ : ℝ) (K : ℕ) {M_idx K_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) {P : Matrix τ_idx K_idx ℂ}
    (hP : ∀ u k, Complex.normSq (P u k) = 1) (p : τ_idx × M_idx) :
    pilotBussgangGain ρ K C_h P p p =
      ((√(2 / π * (ρ * (K : ℝ) + 1)) / √(alphaParam ρ C_h p.2) : ℝ) : ℂ) := by
  rw [pilotBussgangGain_apply_same, pilotSignalCov_diag_re_eq_alphaParam ρ C_h p.1 p.2 (hP p.1)]

/-- The pilot Bussgang gain matrix $\mathbf{A}_{\mathrm{p}}$ is Hermitian (real diagonal). -/
theorem isHermitian_pilotBussgangGain (ρ : ℝ) (K : ℕ) {M_idx K_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ) :
    (pilotBussgangGain ρ K C_h P).IsHermitian := by
  ext p q
  rw [conjTranspose_apply]
  by_cases hpq : p = q
  · subst hpq
    rw [pilotBussgangGain_apply_same, star_ofReal_complex]
  · rw [pilotBussgangGain_apply_ne ρ K C_h P hpq,
      pilotBussgangGain_apply_ne ρ K C_h P (Ne.symm hpq), star_zero]

/-- Closed-form quantized pilot covariance matrix $\mathbf{C}_{\mathbf{r}_{\mathrm{p}}} \in
\mathbb{C}^{M\tau \times M\tau}$ obtained via the arcsine law (Eq. (19)). -/
def quantizedPilotCovClosedForm (ρ : ℝ) (K : ℕ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx]
    [DecidableEq M_idx] [DecidableEq τ_idx] (C_h : K_idx → Matrix M_idx M_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ :=
  Matrix.of fun p q ↦
    if p.2 = q.2 ∧ p.1 = q.1 then
      ((ρ * (K : ℝ) + 1 : ℝ) : ℂ)
    else
      ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) *
        ⟨omegaArcsin (zetaParam ρ C_h P p.2 q.2 p.1 q.1).re,
          -omegaArcsin (zetaParam ρ C_h P p.2 q.2 p.1 q.1).im⟩

/-- Unfolding lemma for `quantizedPilotCovClosedForm`. -/
theorem quantizedPilotCovClosedForm_def (ρ : ℝ) (K : ℕ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx]
    [DecidableEq M_idx] [DecidableEq τ_idx] (C_h : K_idx → Matrix M_idx M_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) :
    quantizedPilotCovClosedForm ρ K C_h P =
      Matrix.of fun p q ↦
        if p.2 = q.2 ∧ p.1 = q.1 then
          ((ρ * (K : ℝ) + 1 : ℝ) : ℂ)
        else
          ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) *
            ⟨omegaArcsin (zetaParam ρ C_h P p.2 q.2 p.1 q.1).re,
              -omegaArcsin (zetaParam ρ C_h P p.2 q.2 p.1 q.1).im⟩ := (rfl)

@[simp]
theorem quantizedPilotCovClosedForm_apply_diag (ρ : ℝ) (K : ℕ) {M_idx K_idx τ_idx : Type*}
    [Fintype K_idx] [DecidableEq M_idx] [DecidableEq τ_idx] (C_h : K_idx → Matrix M_idx M_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) (p : τ_idx × M_idx) :
    quantizedPilotCovClosedForm ρ K C_h P p p = ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) := by
  change (if p.2 = p.2 ∧ p.1 = p.1 then ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) else _) = _
  simp

/-- Off-diagonal entry formula for `quantizedPilotCovClosedForm`. -/
theorem quantizedPilotCovClosedForm_apply_offDiag (ρ : ℝ) (K : ℕ) {M_idx K_idx τ_idx : Type*}
    [Fintype K_idx] [DecidableEq M_idx] [DecidableEq τ_idx] (C_h : K_idx → Matrix M_idx M_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) {p q : τ_idx × M_idx} (hpq : ¬(p.2 = q.2 ∧ p.1 = q.1)) :
    quantizedPilotCovClosedForm ρ K C_h P p q =
      ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) *
        ⟨omegaArcsin (zetaParam ρ C_h P p.2 q.2 p.1 q.1).re,
          -omegaArcsin (zetaParam ρ C_h P p.2 q.2 p.1 q.1).im⟩ := by
  change (if p.2 = q.2 ∧ p.1 = q.1 then ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) else _) = _
  simp [hpq]

/-- If each $\mathbf{C}_{\mathbf{h}_k}$ is Hermitian, then `quantizedPilotCovClosedForm` is
Hermitian. -/
theorem isHermitian_quantizedPilotCovClosedForm (ρ : ℝ) (K : ℕ) {M_idx K_idx τ_idx : Type*}
    [Fintype K_idx] [DecidableEq M_idx] [DecidableEq τ_idx] {C_h : K_idx → Matrix M_idx M_idx ℂ}
    (hC : ∀ k, (C_h k).IsHermitian) (P : Matrix τ_idx K_idx ℂ) :
    (quantizedPilotCovClosedForm ρ K C_h P).IsHermitian := by
  ext p q
  rw [conjTranspose_apply]
  change star (if q.2 = p.2 ∧ q.1 = p.1 then ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) else
    ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) *
      ⟨omegaArcsin (zetaParam ρ C_h P q.2 p.2 q.1 p.1).re,
        -omegaArcsin (zetaParam ρ C_h P q.2 p.2 q.1 p.1).im⟩) =
    if p.2 = q.2 ∧ p.1 = q.1 then ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) else
    ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) *
      ⟨omegaArcsin (zetaParam ρ C_h P p.2 q.2 p.1 q.1).re,
        -omegaArcsin (zetaParam ρ C_h P p.2 q.2 p.1 q.1).im⟩
  split_ifs with h1 h2 h2
  · simp
  · exfalso; exact h2 ⟨h1.1.symm, h1.2.symm⟩
  · exfalso; exact h1 ⟨h2.1.symm, h2.2.symm⟩
  · rw [zetaParam_swap ρ hC P p.2 q.2 p.1 q.1]
    apply Complex.ext <;> simp

/-- Closed-form cross-covariance matrix $\mathbf{C}_{\mathbf{r}\mathbf{r}_{\mathrm{p}}} =
\mathbb{E}[\mathbf{r}\mathbf{r}_{\mathrm{p}}^{\mathrm{H}}] \in \mathbb{C}^{M \times M\tau}$
(Eq. (20)). -/
def quantizedCrossCovClosedForm (ρ : ℝ) (K : ℕ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ) (x : K_idx → ℂ) :
    Matrix M_idx (τ_idx × M_idx) ℂ :=
  Matrix.of fun m p ↦
    ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) *
      ⟨omegaArcsin (etaParam ρ C_h P x m p.2 p.1).re,
        omegaArcsin (etaParam ρ C_h P x m p.2 p.1).im⟩

/-- Unfolding lemma for `quantizedCrossCovClosedForm`. -/
theorem quantizedCrossCovClosedForm_def (ρ : ℝ) (K : ℕ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ) (x : K_idx → ℂ) :
    quantizedCrossCovClosedForm ρ K C_h P x =
      Matrix.of fun m p ↦
        ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) *
          ⟨omegaArcsin (etaParam ρ C_h P x m p.2 p.1).re,
            omegaArcsin (etaParam ρ C_h P x m p.2 p.1).im⟩ := (rfl)

@[simp]
theorem quantizedCrossCovClosedForm_apply (ρ : ℝ) (K : ℕ) {M_idx K_idx τ_idx : Type*}
    [Fintype K_idx] (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ)
    (x : K_idx → ℂ) (m : M_idx) (p : τ_idx × M_idx) :
    quantizedCrossCovClosedForm ρ K C_h P x m p =
      ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) *
        ⟨omegaArcsin (etaParam ρ C_h P x m p.2 p.1).re,
          omegaArcsin (etaParam ρ C_h P x m p.2 p.1).im⟩ := (rfl)

/-- Stacked multi-UE BLMMSE channel estimate vector
$\hat{\mathbf{h}} = \sqrt{\rho}\,\mathbf{C}_{\mathbf{h}}\bar{\mathbf{P}}^{\mathrm{T}}
\mathbf{A}_{\mathrm{p}}\mathbf{C}_{\mathbf{r}_{\mathrm{p}}}^{-1}\mathbf{r}_{\mathrm{p}} \in
\mathbb{C}^{MK}$. -/
def blmmseChannelEstVec (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx]
    [Fintype τ_idx] [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ)
    (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ)
    (r_p : τ_idx × M_idx → ℂ) : K_idx × M_idx → ℂ :=
  (√ρ : ℂ) • ((channelBlockCov C_h * (kroneckerPilot M_idx P)ᵀ * A_p * C_rp⁻¹) *ᵥ r_p)

/-- Unfolding lemma for `blmmseChannelEstVec`. -/
theorem blmmseChannelEstVec_def (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx]
    [Fintype τ_idx] [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ)
    (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ)
    (r_p : τ_idx × M_idx → ℂ) :
    blmmseChannelEstVec ρ C_h P A_p C_rp r_p =
      (√ρ : ℂ) • ((channelBlockCov C_h * (kroneckerPilot M_idx P)ᵀ * A_p * C_rp⁻¹) *ᵥ r_p) := (rfl)

/-- Per-UE BLMMSE channel estimate vector
$\hat{\mathbf{h}}_k = \sqrt{\rho}\,\mathbf{C}_{\mathbf{h}_k}\bar{\mathbf{P}}_k^{\mathrm{T}}
\mathbf{A}_{\mathrm{p}}\mathbf{C}_{\mathbf{r}_{\mathrm{p}}}^{-1}\mathbf{r}_{\mathrm{p}} \in
\mathbb{C}^M$. -/
def blmmseChannelEstUE (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq M_idx] [DecidableEq τ_idx] (C_hk : Matrix M_idx M_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) (k : K_idx)
    (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ)
    (r_p : τ_idx × M_idx → ℂ) : M_idx → ℂ :=
  (√ρ : ℂ) • ((C_hk * (kroneckerPilotUE M_idx P k)ᵀ * A_p * C_rp⁻¹) *ᵥ r_p)

/-- Unfolding lemma for `blmmseChannelEstUE`. -/
theorem blmmseChannelEstUE_def (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq M_idx] [DecidableEq τ_idx] (C_hk : Matrix M_idx M_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) (k : K_idx)
    (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ)
    (r_p : τ_idx × M_idx → ℂ) :
    blmmseChannelEstUE ρ C_hk P k A_p C_rp r_p =
      (√ρ : ℂ) • ((C_hk * (kroneckerPilotUE M_idx P k)ᵀ * A_p * C_rp⁻¹) *ᵥ r_p) := (rfl)

/-- Estimated uplink channel matrix
$\hat{\mathbf{H}} = [\hat{\mathbf{h}}_1, \ldots, \hat{\mathbf{h}}_K] \in \mathbb{C}^{M \times K}$.
-/
def blmmseChannelEstMat (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq M_idx] [DecidableEq τ_idx] (C_h : K_idx → Matrix M_idx M_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ)
    (r_p : τ_idx × M_idx → ℂ) : Matrix M_idx K_idx ℂ :=
  Matrix.of fun m k ↦ blmmseChannelEstUE ρ (C_h k) P k A_p C_rp r_p m

/-- Unfolding lemma for `blmmseChannelEstMat`. -/
theorem blmmseChannelEstMat_def (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq M_idx] [DecidableEq τ_idx] (C_h : K_idx → Matrix M_idx M_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ)
    (r_p : τ_idx × M_idx → ℂ) :
    blmmseChannelEstMat ρ C_h P A_p C_rp r_p =
      Matrix.of fun m k ↦ blmmseChannelEstUE ρ (C_h k) P k A_p C_rp r_p m := (rfl)

@[simp]
theorem blmmseChannelEstMat_apply (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype M_idx]
    [Fintype τ_idx] [DecidableEq M_idx] [DecidableEq τ_idx] (C_h : K_idx → Matrix M_idx M_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ)
    (r_p : τ_idx × M_idx → ℂ) (m : M_idx) (k : K_idx) :
    blmmseChannelEstMat ρ C_h P A_p C_rp r_p m k =
      blmmseChannelEstUE ρ (C_h k) P k A_p C_rp r_p m := (rfl)

private lemma channelBlockCov_mul_kroneckerPilot_transpose_apply
    {M_idx K_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx]
    [DecidableEq K_idx] [DecidableEq M_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ)
    (k : K_idx) (m : M_idx) (q : τ_idx × M_idx) :
    (channelBlockCov C_h * (kroneckerPilot M_idx P)ᵀ) (k, m) q =
      (C_h k * (kroneckerPilotUE M_idx P k)ᵀ) m q := by
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [channelBlockCov_apply_same, transpose_apply, transpose_apply,
      kroneckerPilot_apply, kroneckerPilotUE_apply]
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun m' _ ↦ ?_
    rw [channelBlockCov_apply_ne C_h (Ne.symm hk'), zero_mul]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- The $(k, m)$ entry of the stacked BLMMSE estimate $\hat{\mathbf{h}}$ equals the $m$-th entry
of $\hat{\mathbf{h}}_k$. -/
theorem blmmseChannelEstVec_apply (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx]
    [Fintype M_idx] [Fintype τ_idx] [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ)
    (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ)
    (r_p : τ_idx × M_idx → ℂ) (k : K_idx) (m : M_idx) :
    blmmseChannelEstVec ρ C_h P A_p C_rp r_p (k, m) =
      blmmseChannelEstUE ρ (C_h k) P k A_p C_rp r_p m := by
  rw [blmmseChannelEstVec_def, blmmseChannelEstUE_def, Pi.smul_apply, Pi.smul_apply]
  congr 1
  rw [mulVec_apply_eq_sum, mulVec_apply_eq_sum]
  refine Finset.sum_congr rfl fun p _ ↦ congr_arg (· * r_p p) ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun q _ ↦ congr_arg (· * C_rp⁻¹ q p) ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ congr_arg (· * A_p r q) ?_
  exact channelBlockCov_mul_kroneckerPilot_transpose_apply C_h P k m r

end Papers.arxiv_2312_04183
end
