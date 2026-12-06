module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelos Vlachos, Aryan Kaushik, Yonina C.
   Eldar, George C. Alexandropoulos, "Time-Domain Channel Estimation for Extremely Large MIMO
   THz Communication Systems Under Dual-Wideband Fading Conditions", arXiv:2310.14745 (v1),
   https://arxiv.org/abs/2310.14745. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Complex.Basic

/-!
# Wideband XL MIMO Channel Model, Beam-Squint Delay Bounds, and LoS Steering

This module formalizes the system and channel model of Section II and the line-of-sight (LoS)
steering initialization of Section III.E from `arXiv:2310.14745v1`.

## Main declarations

- `channelCoeff`, `channelVector`, `channelMatrix`: multi-path MIMO channel gains and the
  block-diagonal effective channel matrix $\mathbf{H}$.
- `noiselessReceived`, `receivedMatrix`: discrete-time received baseband signals with
  antenna- and path-dependent integer delay shifts and additive noise.
- `apertureDistance`, `apertureDelay`, `apertureDelay_le_upper_bound`: combined transmitter and
  receiver spatial-wideband aperture propagation delay and its upper bound $(M + N - 2)/(2 f_c)$.
- `apertureDelay_lt_samplingPeriod_and_ceil`: beam-squint-free aliasing condition
  $T_s > \tau_{m,n,\ell}$ and antenna-count bound.
- `steeringVector`, `losInitChannel`: normalized uniform linear array steering vectors and
  rank-one LoS initial channel approximation with unit-energy guarantees.

## Source correspondence

- `manuscript.tex` (Section II, `manuscript.tex:94`; Eq. (1), `manuscript.tex:99`;
  Eq. (3), `manuscript.tex:109`; Eq. (4), `manuscript.tex:113`; Eq. (7), `manuscript.tex:156`;
  Eq. (12), `manuscript.tex:189`; Eq. (49), `manuscript.tex:481`).
-/

public section

namespace Papers.arxiv_2310_14745

open Complex Matrix

/-- Channel coefficient $h_{m,n,\ell} = \bar{\alpha}_\ell c_{m,n,\ell}$ for receive antenna $m$,
transmit antenna $n$, and propagation path $\ell$, where $\bar{\alpha}_\ell \in \mathbb{C}$ is
the phase-shifted path gain and $c_{m,n,\ell} = e^{-j 2\pi m \theta_{\mathrm{RX},\ell}}
e^{j 2\pi n \theta_{\mathrm{TX},\ell}}$ captures the array spatial phase response (0-indexed). -/
@[expose] noncomputable def channelCoeff {M N L_p : ℕ} (αBar : Fin L_p → ℂ)
    (θ_RX θ_TX : Fin L_p → ℝ) (m : Fin M) (n : Fin N) (ℓ : Fin L_p) : ℂ :=
  αBar ℓ *
    Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (θ_RX ℓ : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (θ_TX ℓ : ℂ))

@[simp]
theorem channelCoeff_apply {M N L_p : ℕ} (αBar : Fin L_p → ℂ)
    (θ_RX θ_TX : Fin L_p → ℝ) (m : Fin M) (n : Fin N) (ℓ : Fin L_p) :
    channelCoeff αBar θ_RX θ_TX m n ℓ =
      αBar ℓ *
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (θ_RX ℓ : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (θ_TX ℓ : ℂ)) :=
  rfl

/-- Per-receive-antenna stacked channel vector $\mathbf{h}_m \in \mathbb{C}^{N L_p}$ collecting
$h_{m,n,\ell}$ across all transmit antennas $n$ and propagation paths $\ell$. -/
@[expose] def channelVector {M N L_p : ℕ} (h : Fin M → Fin N → Fin L_p → ℂ)
    (m : Fin M) : Fin N × Fin L_p → ℂ :=
  fun ⟨n, ℓ⟩ ↦ h m n ℓ

@[simp]
theorem channelVector_apply {M N L_p : ℕ} (h : Fin M → Fin N → Fin L_p → ℂ)
    (m : Fin M) (n : Fin N) (ℓ : Fin L_p) :
    channelVector h m (n, ℓ) = h m n ℓ :=
  rfl

/-- Effective block-diagonal channel matrix
$\mathbf{H} = \mathrm{blkdiag}(\mathbf{h}_1^{\mathrm{T}}, \ldots, \mathbf{h}_M^{\mathrm{T}}) \in
\mathbb{C}^{M \times M N L_p}$, indexed cleanly on `Fin M × (Fin M × Fin N × Fin L_p)`. -/
@[expose] def channelMatrix {M N L_p : ℕ} (h : Fin M → Fin N → Fin L_p → ℂ) :
    Matrix (Fin M) (Fin M × Fin N × Fin L_p) ℂ :=
  Matrix.of fun m ⟨m', n, ℓ⟩ ↦ if m = m' then h m n ℓ else 0

@[simp]
theorem channelMatrix_apply {M N L_p : ℕ} (h : Fin M → Fin N → Fin L_p → ℂ)
    (m m' : Fin M) (n : Fin N) (ℓ : Fin L_p) :
    channelMatrix h m (m', n, ℓ) = if m = m' then h m n ℓ else 0 :=
  rfl

/-- `channelMatrix h` agrees with `Matrix.blockDiagonal` of the $1 \times N L_p$ row matrices
`Matrix.replicateRow PUnit (channelVector h m)` up to product index reindexing. -/
theorem channelMatrix_eq_reindex_blockDiagonal {M N L_p : ℕ}
    (h : Fin M → Fin N → Fin L_p → ℂ) :
    channelMatrix h =
      Matrix.reindex (Equiv.punitProd (Fin M)) (Equiv.prodComm (Fin N × Fin L_p) (Fin M))
        (Matrix.blockDiagonal fun m : Fin M ↦ Matrix.replicateRow PUnit (channelVector h m)) := by
  ext m ⟨m', n, ℓ⟩
  simp only [channelMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.punitProd_symm_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Matrix.blockDiagonal_apply, Matrix.replicateRow_apply]
  by_cases hm : m = m'
  · simp [hm]
  · simp [hm]

/-- Normalized signal-processing $\mathrm{sinc}$ kernel $\mathrm{sinc}(x) = \sin(\pi x)/(\pi x)$
with $\mathrm{sinc}(0) = 1$, matching discrete-time baseband pulse shaping
(Eq. (1), `manuscript.tex:99`). -/
noncomputable def normalizedSinc (x : ℝ) : ℝ :=
  Real.sinc (Real.pi * x)

theorem normalizedSinc_zero : normalizedSinc 0 = 1 := by
  simp [normalizedSinc]

theorem normalizedSinc_int_ne_zero {k : ℤ} (hk : k ≠ 0) :
    normalizedSinc (k : ℝ) = 0 := by
  unfold normalizedSinc
  rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk)),
    mul_comm, Real.sin_int_mul_pi, zero_div]

/-- Continuous-time discrete-tap baseband channel impulse response $h_{m,n}(t)$ before integer
delay quantization, given by the Saleh-Valenzuela multipath sum with normalized $\mathrm{sinc}$
pulse shaping (Eq. (4), `manuscript.tex:113`). -/
noncomputable def continuousChannelResponse {M N L_p : ℕ} (h : Fin M → Fin N → Fin L_p → ℂ)
    (τ : Fin M → Fin N → Fin L_p → ℝ) (m : Fin M) (n : Fin N) (t : ℝ) : ℂ :=
  ∑ ℓ : Fin L_p, h m n ℓ * (normalizedSinc (t - τ m n ℓ) : ℂ)

/-- At integer-quantized delays $\tau_{m,n,\ell} = \kappa_{m,n,\ell}$, evaluating
`continuousChannelResponse` at integer tap time $t = k$ selects precisely the paths with
$\kappa_{m,n,\ell} = k$. -/
theorem continuousChannelResponse_int_of_intDelay {M N L_p : ℕ}
    (h : Fin M → Fin N → Fin L_p → ℂ) (κ : Fin M → Fin N → Fin L_p → ℤ)
    (m : Fin M) (n : Fin N) (k : ℤ) :
    continuousChannelResponse h (fun m' n' ℓ ↦ (κ m' n' ℓ : ℝ)) m n (k : ℝ) =
      ∑ ℓ : Fin L_p, if κ m n ℓ = k then h m n ℓ else 0 := by
  unfold continuousChannelResponse
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases hκ : κ m n ℓ = k
  · simp [hκ, normalizedSinc_zero]
  · have hsub : k - κ m n ℓ ≠ 0 := sub_ne_zero.mpr (Ne.symm hκ)
    have hcast : (k : ℝ) - (κ m n ℓ : ℝ) = ((k - κ m n ℓ : ℤ) : ℝ) := by
      push_cast
      ring
    rw [hcast, normalizedSinc_int_ne_zero hsub]
    simp [hκ]

/-- Noiseless received baseband signal $\hat{y}_m(t)$ at receive antenna $m$ and training slot $t$
over $L_t$ filter taps and $L_p$ multipath components with quantized integer delay shifts
$\kappa_{m,n,i,\ell} \in \{0, \ldots, K - 1\}$. -/
@[expose] def noiselessReceived {M N L_t L_p K T : ℕ}
    (h : Fin M → Fin N → Fin L_p → ℂ)
    (q : Fin T → Fin L_t → Fin N → Fin K → ℂ)
    (κ : Fin M → Fin N → Fin L_t → Fin L_p → Fin K)
    (m : Fin M) (t : Fin T) : ℂ :=
  ∑ n : Fin N, ∑ i : Fin L_t, ∑ ℓ : Fin L_p, h m n ℓ * q t i n (κ m n i ℓ)

@[simp]
theorem noiselessReceived_apply {M N L_t L_p K T : ℕ}
    (h : Fin M → Fin N → Fin L_p → ℂ)
    (q : Fin T → Fin L_t → Fin N → Fin K → ℂ)
    (κ : Fin M → Fin N → Fin L_t → Fin L_p → Fin K)
    (m : Fin M) (t : Fin T) :
    noiselessReceived h q κ m t =
      ∑ n : Fin N, ∑ i : Fin L_t, ∑ ℓ : Fin L_p, h m n ℓ * q t i n (κ m n i ℓ) :=
  rfl

/-- Received baseband training matrix $\mathbf{Y} \in \mathbb{C}^{M \times T}$ equal to the
noiseless received signal matrix plus additive noise $\mathbf{N} \in \mathbb{C}^{M \times T}$. -/
@[expose] def receivedMatrix {M N L_t L_p K T : ℕ}
    (h : Fin M → Fin N → Fin L_p → ℂ)
    (q : Fin T → Fin L_t → Fin N → Fin K → ℂ)
    (κ : Fin M → Fin N → Fin L_t → Fin L_p → Fin K)
    (NMat : Matrix (Fin M) (Fin T) ℂ) : Matrix (Fin M) (Fin T) ℂ :=
  Matrix.of (noiselessReceived h q κ) + NMat

@[simp]
theorem receivedMatrix_apply {M N L_t L_p K T : ℕ}
    (h : Fin M → Fin N → Fin L_p → ℂ)
    (q : Fin T → Fin L_t → Fin N → Fin K → ℂ)
    (κ : Fin M → Fin N → Fin L_t → Fin L_p → Fin K)
    (NMat : Matrix (Fin M) (Fin T) ℂ) (m : Fin M) (t : Fin T) :
    receivedMatrix h q κ NMat m t = noiselessReceived h q κ m t + NMat m t :=
  rfl

/-- Additional aperture propagation distance $d_{m,n,\ell} = m \Delta_c \cos \vartheta_{\mathrm{RX}}
- n \Delta_c \cos \vartheta_{\mathrm{TX}}$ (0-indexed antenna coordinates $m, n$) across the RX
and TX uniform linear arrays (Eq. (3), `manuscript.tex:109`). -/
noncomputable def apertureDistance (Δ_c ϑ_RX ϑ_TX : ℝ) (m n : ℕ) : ℝ :=
  (m : ℝ) * Δ_c * Real.cos ϑ_RX - (n : ℝ) * Δ_c * Real.cos ϑ_TX

/-- Combined TX-RX spatial-wideband aperture propagation delay
$\tau_{m,n,\ell} = \frac{m}{2 f_c} \cos \vartheta_{\mathrm{RX}} -
\frac{n}{2 f_c} \cos \vartheta_{\mathrm{TX}}$ (0-indexed $m, n$). -/
noncomputable def apertureDelay (f_c ϑ_RX ϑ_TX : ℝ) (m n : ℕ) : ℝ :=
  (m : ℝ) * (1 / (2 * f_c)) * Real.cos ϑ_RX - (n : ℝ) * (1 / (2 * f_c)) * Real.cos ϑ_TX

/-- For half-wavelength spacing $\Delta_c = \lambda_c / 2 = c / (2 f_c)$, dividing the aperture
propagation distance by $c$ yields `apertureDelay`. -/
theorem apertureDelay_eq_apertureDistance_div (c f_c ϑ_RX ϑ_TX : ℝ)
    (hc : c ≠ 0) (m n : ℕ) :
    apertureDelay f_c ϑ_RX ϑ_TX m n =
      apertureDistance (c / (2 * f_c)) ϑ_RX ϑ_TX m n / c := by
  unfold apertureDelay apertureDistance
  field_simp [hc]

/-- Upper bound on the combined TX-RX aperture propagation delay for angles in $[-\pi/2, \pi/2]$:
$\tau_{m,n,\ell} \le \frac{M + N - 2}{2 f_c}$ for $0 \le m < M$ and $1 \le N$. -/
theorem apertureDelay_le_upper_bound {M N : ℕ} (hN : 1 ≤ N)
    {f_c ϑ_RX ϑ_TX : ℝ} (hf : 0 < f_c)
    (hRX : ϑ_RX ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2))
    (hTX : ϑ_TX ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2))
    {m n : ℕ} (hm : m < M) :
    apertureDelay f_c ϑ_RX ϑ_TX m n ≤ ((M : ℝ) + (N : ℝ) - 2) / (2 * f_c) := by
  have hRX' : ϑ_RX ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    convert hRX using 2
    ring
  have hTX' : ϑ_TX ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    convert hTX using 2
    ring
  have hcosRX_nonneg : 0 ≤ Real.cos ϑ_RX := Real.cos_nonneg_of_mem_Icc hRX'
  have hcosTX_nonneg : 0 ≤ Real.cos ϑ_TX := Real.cos_nonneg_of_mem_Icc hTX'
  have hcosRX_le : Real.cos ϑ_RX ≤ 1 := Real.cos_le_one ϑ_RX
  have hm_le : (m : ℝ) ≤ (M : ℝ) - 1 := by
    have : m + 1 ≤ M := hm
    have : (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast this
    linarith
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hinv_pos : 0 < 1 / (2 * f_c) := by positivity
  have h1 : (m : ℝ) * (1 / (2 * f_c)) * Real.cos ϑ_RX ≤ ((M : ℝ) - 1) * (1 / (2 * f_c)) := by
    calc (m : ℝ) * (1 / (2 * f_c)) * Real.cos ϑ_RX
        ≤ (m : ℝ) * (1 / (2 * f_c)) * 1 := by gcongr
      _ = (m : ℝ) * (1 / (2 * f_c)) := mul_one _
      _ ≤ ((M : ℝ) - 1) * (1 / (2 * f_c)) := by gcongr
  have h2 : 0 ≤ (n : ℝ) * (1 / (2 * f_c)) * Real.cos ϑ_TX := by positivity
  have h3 : ((M : ℝ) - 1) * (1 / (2 * f_c)) ≤ ((M : ℝ) + (N : ℝ) - 2) / (2 * f_c) := by
    rw [one_div, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  unfold apertureDelay
  linarith

/-- Symmetric lower bound on the combined TX-RX aperture propagation delay for angles in
$[-\pi/2, \pi/2]$: $-\frac{M + N - 2}{2 f_c} \le \tau_{m,n,\ell}$. -/
theorem apertureDelay_ge_lower_bound {M N : ℕ} (hM : 1 ≤ M)
    {f_c ϑ_RX ϑ_TX : ℝ} (hf : 0 < f_c)
    (hRX : ϑ_RX ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2))
    (hTX : ϑ_TX ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2))
    {m n : ℕ} (hn : n < N) :
    -(((M : ℝ) + (N : ℝ) - 2) / (2 * f_c)) ≤ apertureDelay f_c ϑ_RX ϑ_TX m n := by
  have hneg : apertureDelay f_c ϑ_TX ϑ_RX n m = -apertureDelay f_c ϑ_RX ϑ_TX m n := by
    unfold apertureDelay
    ring
  have hub := apertureDelay_le_upper_bound (n := m) hM hf hTX hRX hn
  have hcomm : ((N : ℝ) + (M : ℝ) - 2) / (2 * f_c) = ((M : ℝ) + (N : ℝ) - 2) / (2 * f_c) := by
    ring
  linarith

/-- Sharp upper bound on the combined TX-RX aperture propagation delay for angles in
$[-\pi/2, \pi/2]$: $\tau_{m,n,\ell} \le \frac{M - 1}{2 f_c}$ for $0 \le m < M$. -/
theorem apertureDelay_le_rx_upper_bound {M : ℕ} {f_c ϑ_RX ϑ_TX : ℝ} (hf : 0 < f_c)
    (hRX : ϑ_RX ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2))
    (hTX : ϑ_TX ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2))
    {m n : ℕ} (hm : m < M) :
    apertureDelay f_c ϑ_RX ϑ_TX m n ≤ ((M : ℝ) - 1) / (2 * f_c) := by
  have hRX' : ϑ_RX ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    convert hRX using 2
    ring
  have hTX' : ϑ_TX ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    convert hTX using 2
    ring
  have hcosRX_nonneg : 0 ≤ Real.cos ϑ_RX := Real.cos_nonneg_of_mem_Icc hRX'
  have hcosTX_nonneg : 0 ≤ Real.cos ϑ_TX := Real.cos_nonneg_of_mem_Icc hTX'
  have hcosRX_le : Real.cos ϑ_RX ≤ 1 := Real.cos_le_one ϑ_RX
  have hm_le : (m : ℝ) ≤ (M : ℝ) - 1 := by
    have : (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hm
    linarith
  have hinv_pos : 0 < 1 / (2 * f_c) := by positivity
  have h1 : (m : ℝ) * (1 / (2 * f_c)) * Real.cos ϑ_RX ≤ ((M : ℝ) - 1) * (1 / (2 * f_c)) := by
    calc (m : ℝ) * (1 / (2 * f_c)) * Real.cos ϑ_RX
        ≤ (m : ℝ) * (1 / (2 * f_c)) * 1 := by gcongr
      _ = (m : ℝ) * (1 / (2 * f_c)) := mul_one _
      _ ≤ ((M : ℝ) - 1) * (1 / (2 * f_c)) := by gcongr
  have h2 : 0 ≤ (n : ℝ) * (1 / (2 * f_c)) * Real.cos ϑ_TX := by positivity
  have h3 : ((M : ℝ) - 1) * (1 / (2 * f_c)) = ((M : ℝ) - 1) / (2 * f_c) := by
    rw [one_div, div_eq_mul_inv]
  unfold apertureDelay
  linarith

/-- Sharp lower bound on the combined TX-RX aperture propagation delay for angles in
$[-\pi/2, \pi/2]$: $-\frac{N - 1}{2 f_c} \le \tau_{m,n,\ell}$ for $0 \le n < N$. -/
theorem apertureDelay_ge_tx_lower_bound {N : ℕ} {f_c ϑ_RX ϑ_TX : ℝ} (hf : 0 < f_c)
    (hRX : ϑ_RX ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2))
    (hTX : ϑ_TX ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2))
    {m n : ℕ} (hn : n < N) :
    -(((N : ℝ) - 1) / (2 * f_c)) ≤ apertureDelay f_c ϑ_RX ϑ_TX m n := by
  have hneg : apertureDelay f_c ϑ_TX ϑ_RX n m = -apertureDelay f_c ϑ_RX ϑ_TX m n := by
    unfold apertureDelay
    ring
  have hub := apertureDelay_le_rx_upper_bound (n := m) hf hTX hRX hn
  linarith

/-- When the sampling period $T_s$ satisfies $T_s > \frac{M + N - 2}{2 f_c}$, every antenna pair's
aperture delay satisfies $\tau_{m,n,\ell} < T_s$ and the total antenna count satisfies
$M + N \le \lceil 2 f_c T_s + 2 \rceil$. -/
theorem apertureDelay_lt_samplingPeriod_and_ceil {M N : ℕ} (hN : 1 ≤ N)
    {f_c T_s : ℝ} (hf : 0 < f_c) (hTs : ((M : ℝ) + (N : ℝ) - 2) / (2 * f_c) < T_s) :
    (∀ ϑ_RX ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2),
      ∀ ϑ_TX ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2),
      ∀ m < M, ∀ n : ℕ, apertureDelay f_c ϑ_RX ϑ_TX m n < T_s) ∧
      M + N ≤ Nat.ceil (2 * f_c * T_s + 2) := by
  refine ⟨fun ϑ_RX hRX ϑ_TX hTX m hm n ↦ ?_, ?_⟩
  · exact lt_of_le_of_lt (apertureDelay_le_upper_bound hN hf hRX hTX hm) hTs
  · have hmul : (M : ℝ) + (N : ℝ) - 2 < 2 * f_c * T_s := by
      have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * f_c)).mp hTs
      linarith
    have hcast : ((M + N : ℕ) : ℝ) ≤ 2 * f_c * T_s + 2 := by
      push_cast
      linarith
    have hceil := Nat.ceil_mono hcast
    rwa [Nat.ceil_natCast] at hceil

/-- Normalized uniform linear array steering vector $\mathbf{a}(\theta) \in \mathbb{C}^K$
with $k$-th entry $\frac{1}{\sqrt{K}} e^{-j 2\pi k \theta}$
(Eqs. (47)–(49), `manuscript.tex:471–483`). -/
@[expose] noncomputable def steeringVector (K : ℕ) (θ : ℝ) : Fin K → ℂ :=
  fun k ↦ ((1 / Real.sqrt (K : ℝ) : ℝ) : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ))

@[simp]
theorem steeringVector_apply (K : ℕ) (θ : ℝ) (k : Fin K) :
    steeringVector K θ k =
      ((1 / Real.sqrt (K : ℝ) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ)) :=
  rfl

/-- Every entry of `steeringVector K θ` has squared norm $1 / K$ for $K > 0$. -/
theorem normSq_steeringVector_apply {K : ℕ} (hK : 0 < K) (θ : ℝ) (k : Fin K) :
    ‖steeringVector K θ k‖ ^ 2 = 1 / (K : ℝ) := by
  rw [steeringVector_apply, norm_mul, mul_pow]
  have hexp_arg :
      -2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ) =
        ((-2 * Real.pi * (k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp_arg, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg K), one_div]

/-- The steering vector `steeringVector K θ` has unit Euclidean norm squared for $K > 0$. -/
theorem sum_normSq_steeringVector {K : ℕ} (hK : 0 < K) (θ : ℝ) :
    ∑ k : Fin K, ‖steeringVector K θ k‖ ^ 2 = 1 := by
  simp only [normSq_steeringVector_apply hK, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  exact mul_one_div_cancel hK'

/-- Rank-one line-of-sight (LoS) initial channel matrix
$\mathbf{H}_{\mathrm{LoS}}^{(0)}(m, n) = [\mathbf{a}_{\mathrm{RX}}(\hat{\theta}_{\mathrm{RX}})]_m
[\mathbf{a}_{\mathrm{TX}}(\hat{\theta}_{\mathrm{TX}})]_n^*$ (Eq. (49), `manuscript.tex:481`). -/
@[expose] noncomputable def losInitChannel (M N : ℕ) (θ_RX θ_TX : ℝ) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦ steeringVector M θ_RX m * star (steeringVector N θ_TX n)

@[simp]
theorem losInitChannel_apply (M N : ℕ) (θ_RX θ_TX : ℝ) (m : Fin M) (n : Fin N) :
    losInitChannel M N θ_RX θ_TX m n =
      steeringVector M θ_RX m * star (steeringVector N θ_TX n) :=
  rfl

/-- The rank-one LoS initial channel matrix `losInitChannel M N θ_RX θ_TX` has unit total
Frobenius energy for $M > 0$ and $N > 0$. -/
theorem sum_normSq_losInitChannel {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (θ_RX θ_TX : ℝ) :
    ∑ m : Fin M, ∑ n : Fin N, ‖losInitChannel M N θ_RX θ_TX m n‖ ^ 2 = 1 := by
  simp only [losInitChannel_apply, norm_mul, norm_star, mul_pow,
    normSq_steeringVector_apply hM, normSq_steeringVector_apply hN,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hM', hN']

end Papers.arxiv_2310_14745
