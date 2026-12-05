module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Hua, Qingqing Wu, Wen Chen, Zesong
   Fei, Hing Cheung So, Chau Yuen, "Intelligent Reflecting Surface Assisted Localization:
   Performance Analysis and Algorithm Design", arXiv:2307.09232 (v1),
   https://arxiv.org/abs/2307.09232. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.ComplexOLS
public import Mathlib.Analysis.Fourier.ZMod
public import Papers.arxiv_2307_09232.ChannelModel

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coherent Combining, DFT Delay Estimation, and 3D Target Coordinate Recovery

This module formalizes Section III.B of Meng Hua et al., *"Intelligent Reflecting Surface Assisted
Localization: Performance Analysis and Algorithm Design"* (`arXiv:2307.09232v1`), proving:
1. Coherent frame summation `y(t)` (`\label{sum_signal_vector}`, Eq. (28)) and sensor summation
   `ȳ(t)` (`\label{sum_signal_scale}`, Eq. (29)).
2. Discrete Fourier transform circular-shift and bandlimited fractional-delay phase-shift models
   via `ZMod.dft` and `sampledDft` (`\label{DFT}`, Eq. (30)), together with alias-free bin band
   characterization.
3. Concentrated maximum likelihood (ML) variable projection via `ProbabilityTheory.ComplexOLS`
   (`\label{ML}`, Eqs. (31)–(33)), sign
   correction from `\arg\min` to `\arg\max` with an explicit counterexample, and noiseless global
   identifiability modulo `2π`.
4. Closed-form 3D-to-2D Euclidean target location recovery (`\label{cal_location}`, Eq. (34)) and
   front half-space soundness and consistency.

## Main declarations

- `Papers.arxiv_2307_09232.frameSummedSignal`,
  `Papers.arxiv_2307_09232.sensorSummedSignal`,
  `Papers.arxiv_2307_09232.effectiveTargetCoeff`,
  `Papers.arxiv_2307_09232.sensorSummedSignal_frameSummedSignal_eq`: coherent frame and sensor
  combining.
- `Papers.arxiv_2307_09232.totalAngularDelay`,
  `Papers.arxiv_2307_09232.zmodDft_circularShift`,
  `Papers.arxiv_2307_09232.sampledDft_shifted_trigPolySignal`,
  `Papers.arxiv_2307_09232.centeredDftBand_alias_free`: DFT delay-modulation theorems.
- `Papers.arxiv_2307_09232.mlDelayAmpObjective`,
  `Papers.arxiv_2307_09232.mlBetaEstimate`,
  `Papers.arxiv_2307_09232.mlConcentratedObjective`,
  `Papers.arxiv_2307_09232.isMinOn_mlDelayAmpObjective_iff_eq_mlBetaEstimate`,
  `Papers.arxiv_2307_09232.isMinOn_mlConcentratedObjective_iff_isMaxOn_normSq_mlCorrelation`,
  `Papers.arxiv_2307_09232.ml_noiseless_uniqueness_mod_two_pi`,
  `Papers.arxiv_2307_09232.ml_argmin_misprint_refutation`: ML variable projection and sign
  correction.
- `Papers.arxiv_2307_09232.estimateTargetLocation`,
  `Papers.arxiv_2307_09232.estimateTargetLocation_exact_recovery`,
  `Papers.arxiv_2307_09232.estimateTargetLocation_consistent`: 3D-to-2D target coordinate
  recovery.

## Source correspondence

- `OneIRSforlocalization.tex` (`arXiv:2307.09232v1`),
  Section III.B (`\label{sum_signal_vector}`–`\label{cal_location}`, lines 322–399).

## Formalization notes

- In Section III.B (`\label{target_dealy}`, Eq. (33), lines 371–377), the concentrated ML
  estimator prints `\arg\min_{w_{\mathrm{tot}}}` for the squared correlation magnitude rather
  than `\arg\max_{w_{\mathrm{tot}}}`. See
  `isMinOn_mlConcentratedObjective_iff_isMaxOn_normSq_mlCorrelation` and
  `ml_argmin_misprint_refutation`, as well as `## Formalization Notes` in
  `Papers/arxiv_2307_09232/README.md`.
- In Section III.B (`\label{DFT}`–`\label{target_dealy}`, lines 337–377), the frequency-bin
  range is printed as `-\hat N_s/2, \ldots, \hat N_s/2 + 1`; theorems for the ML step are
  stated for arbitrary finite sets `K : Finset ℤ` (including `paperFreqWindow` and
  `centeredDftBand`).
-/

@[expose] public section

namespace Papers.arxiv_2307_09232

open scoped Matrix ZMod

private lemma star_mul_self_eq_norm_sq_dft (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma norm_cexp_I_mul_real_int (r : ℝ) (k : ℤ) :
    ‖Complex.exp (Complex.I * (r : ℂ) * (k : ℂ))‖ = 1 := by
  have h : Complex.I * (r : ℂ) * (k : ℂ) = ((r * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma star_cexp_I_mul_ofReal (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]

/-! ### 1. Coherent Combining Across Frames and Sensors -/

/-- Frame-summed received echo vector `y(t) = ∑ n, y(n, t)` across `N_f` frames. -/
def frameSummedSignal {Ns : ℕ} (Nf : ℕ) (y : Fin Nf → Fin Ns → ℂ) : Fin Ns → ℂ :=
  fun i ↦ ∑ n : Fin Nf, y n i

theorem frameSummedSignal_def {Ns : ℕ} (Nf : ℕ) (y : Fin Nf → Fin Ns → ℂ) :
    frameSummedSignal Nf y = fun i ↦ ∑ n : Fin Nf, y n i := rfl

@[simp] theorem frameSummedSignal_apply {Ns : ℕ} (Nf : ℕ) (y : Fin Nf → Fin Ns → ℂ)
    (i : Fin Ns) : frameSummedSignal Nf y i = ∑ n : Fin Nf, y n i := rfl

/-- Sensor-summed scalar echo signal `ȳ(t) = ∑ i, y_i(t)` across `N_s` sensors. -/
def sensorSummedSignal {Ns : ℕ} (y : Fin Ns → ℂ) : ℂ := ∑ i : Fin Ns, y i

theorem sensorSummedSignal_def {Ns : ℕ} (y : Fin Ns → ℂ) :
    sensorSummedSignal y = ∑ i : Fin Ns, y i := rfl

/-- Coherent sensor steering sum `f(μ) = ∑ i, b_s(μ)_i`. -/
noncomputable def sensorSteeringSum (Ns : ℕ) (μ : ℝ) : ℂ := ∑ i : Fin Ns, ulaSteering Ns μ i

theorem sensorSteeringSum_def (Ns : ℕ) (μ : ℝ) :
    sensorSteeringSum Ns μ = ∑ i : Fin Ns, ulaSteering Ns μ i := rfl

theorem sensorSteeringSum_zero (Ns : ℕ) : sensorSteeringSum Ns 0 = (Ns : ℂ) := by
  simp [sensorSteeringSum_def, ulaSteering_apply]

/-- Total cascaded IRS gain `b_r^T(μ_I2U) (∑ n, Θ(n)) b_r(μ_B2I^A)` across `N_f` frames. -/
noncomputable def totalIrsGain (Nr Nf : ℕ) (θ : Fin Nf → Fin Nr → ℂ) (μI2U μB2IA : ℝ) : ℂ :=
  ∑ n : Fin Nf, irsCascadedGain Nr (θ n) μI2U μB2IA

theorem totalIrsGain_def (Nr Nf : ℕ) (θ : Fin Nf → Fin Nr → ℂ) (μI2U μB2IA : ℝ) :
    totalIrsGain Nr Nf θ μI2U μB2IA = ∑ n : Fin Nf, irsCascadedGain Nr (θ n) μI2U μB2IA := rfl

/-- Matrix-sum equivalence for `totalIrsGain`:
`∑ n, b_r^T(μ_I2U) Θ(n) b_r(μ_B2I^A) = b_r^T(μ_I2U) (∑ n, Θ(n)) b_r(μ_B2I^A)`. -/
theorem totalIrsGain_eq_matrix_sum (Nr Nf : ℕ) (θ : Fin Nf → Fin Nr → ℂ) (μI2U μB2IA : ℝ) :
    totalIrsGain Nr Nf θ μI2U μB2IA = ∑ m : Fin Nr, ulaSteering Nr μI2U m *
      ((∑ n : Fin Nf, irsDiagonal Nr (θ n)) *ᵥ ulaSteering Nr μB2IA) m := by
  rw [totalIrsGain_def]
  have hrhs : ∀ m : Fin Nr, ((∑ n : Fin Nf, irsDiagonal Nr (θ n)) *ᵥ ulaSteering Nr μB2IA) m =
      ∑ n : Fin Nf, θ n m * ulaSteering Nr μB2IA m := fun m ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, irsDiagonal_def, Matrix.diagonal_apply,
      Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hrhs, Finset.mul_sum, irsCascadedGain_def]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

/-- Composite scalar amplitude `β̄_target = β_target * f(μ_I2U) * totalIrsGain` (Eq. (30)). -/
noncomputable def effectiveTargetCoeff (Ns Nr Nf : ℕ) (βtarget : ℂ) (θ : Fin Nf → Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) : ℂ :=
  βtarget * sensorSteeringSum Ns μI2U * totalIrsGain Nr Nf θ μI2U μB2IA

theorem effectiveTargetCoeff_def (Ns Nr Nf : ℕ) (βtarget : ℂ) (θ : Fin Nf → Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) : effectiveTargetCoeff Ns Nr Nf βtarget θ μI2U μB2IA =
      βtarget * sensorSteeringSum Ns μI2U * totalIrsGain Nr Nf θ μI2U μB2IA := rfl

/-- Algebraic factorization of the frame-summed echo vector (Eq. (28)):
`∑ n, (ȳ(n, t) + n(n, t)) = (β_target * totalIrsGain * s(t - τ_tot)) • b_s(μ_I2U) + ∑ n, n(n, t)`.
-/
theorem frameSummedSignal_noiseless_add_noise (Ns Nr Nf : ℕ) (βtarget : ℂ)
    (θ : Fin Nf → Fin Nr → ℂ) (μI2U μB2IA : ℝ) (sVal : ℂ) (noise : Fin Nf → Fin Ns → ℂ) :
    frameSummedSignal Nf
        (fun n ↦ noiselessEchoSignal Ns Nr βtarget (θ n) μI2U μB2IA sVal + noise n) =
      (βtarget * totalIrsGain Nr Nf θ μI2U μB2IA * sVal) • ulaSteering Ns μI2U +
        frameSummedSignal Nf noise := by
  ext i; simp only [frameSummedSignal_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    noiselessEchoSignal_apply, Finset.sum_add_distrib, totalIrsGain_def, Finset.mul_sum,
    Finset.sum_mul]

/-- Algebraic factorization of the sensor-summed scalar echo signal (Eq. (29)): `sum(y(t)) =
β̄_target * s(t - τ_tot) + sum(ñ(t))`. -/
theorem sensorSummedSignal_frameSummedSignal_eq (Ns Nr Nf : ℕ) (βtarget : ℂ)
    (θ : Fin Nf → Fin Nr → ℂ) (μI2U μB2IA : ℝ) (sVal : ℂ) (noise : Fin Nf → Fin Ns → ℂ) :
    sensorSummedSignal (frameSummedSignal Nf
        (fun n ↦ noiselessEchoSignal Ns Nr βtarget (θ n) μI2U μB2IA sVal + noise n)) =
      effectiveTargetCoeff Ns Nr Nf βtarget θ μI2U μB2IA * sVal +
        sensorSummedSignal (frameSummedSignal Nf noise) := by
  rw [frameSummedSignal_noiseless_add_noise, sensorSummedSignal_def]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    effectiveTargetCoeff_def, sensorSteeringSum_def, sensorSummedSignal_def]; ring_nf

/-! ### 2. DFT Delay-Modulation Models -/

/-- Normalized delay phase slope `w_tot = -2π τ_tot / (T_s N̂_s)` (Eq. (30)). -/
noncomputable def totalAngularDelay (Ts : ℝ) (NsHat : ℕ) (τtot : ℝ) : ℝ :=
  -2 * Real.pi * τtot / (Ts * (NsHat : ℝ))

theorem totalAngularDelay_def (Ts : ℝ) (NsHat : ℕ) (τtot : ℝ) :
    totalAngularDelay Ts NsHat τtot = -2 * Real.pi * τtot / (Ts * (NsHat : ℝ)) := rfl

/-- Exact circular-shift modulation theorem for `ZMod.dft`:
`𝓕 (fun j ↦ β̄ * s (j - d) + n j) k = β̄ * stdAddChar (-(d * k)) * 𝓕 s k + 𝓕 n k`. -/
theorem zmodDft_circularShift {N : ℕ} [NeZero N] (βbar : ℂ) (s noise : ZMod N → ℂ)
    (d k : ZMod N) :
    ZMod.dft (fun j ↦ βbar * s (j - d) + noise j) k =
      βbar * ZMod.stdAddChar (-(d * k)) * ZMod.dft s k + ZMod.dft noise k := by
  simp only [ZMod.dft_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  refine congrArg (· + ZMod.dft noise k) ?_
  have heq : (∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) * (βbar * s (j - d))) =
      ∑ m : ZMod N, ZMod.stdAddChar (-((m + d) * k)) * (βbar * s m) :=
    Fintype.sum_equiv (Equiv.subRight d) _ _ fun j ↦ by simp [Equiv.subRight_apply]
  rw [heq]
  have hterm : ∀ m : ZMod N, ZMod.stdAddChar (-((m + d) * k)) * (βbar * s m) =
      (βbar * ZMod.stdAddChar (-(d * k))) * (ZMod.stdAddChar (-(m * k)) * s m) := fun m ↦ by
    have hneg : -((m + d) * k) = -(d * k) + -(m * k) := by ring
    rw [hneg, AddChar.map_add_eq_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum]

/-- Correspondence between `ZMod.stdAddChar` at `-d * k` and the exponential delay phase factor
`exp(j * w_tot * k)` when `τ = d * T_s`. -/
theorem stdAddChar_neg_mul_eq_exp {N : ℕ} [NeZero N] {Ts : ℝ} (hTs : Ts ≠ 0) (dInt kInt : ℤ) :
    ZMod.stdAddChar (-((dInt : ZMod N) * (kInt : ZMod N))) =
      Complex.exp
        (Complex.I * (totalAngularDelay Ts N ((dInt : ℝ) * Ts) : ℂ) * (kInt : ℂ)) := by
  have hcast : -((dInt : ZMod N) * (kInt : ZMod N)) = ((-(dInt * kInt) : ℤ) : ZMod N) := by
    push_cast; ring
  rw [hcast, ZMod.stdAddChar_coe, totalAngularDelay_def]
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hTsC : (Ts : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hTs
  congr 1; push_cast; field_simp [hNC, hTsC]

/-- Integer-delay DFT phase-shift identity (Eq. (30)) via `ZMod.dft`:
for `τ = d * T_s`, `𝓕 (fun j ↦ β̄ s(j - d) + n(j)) k = β̄ (𝓕 s k) e^{j w_tot k} + 𝓕 n k`. -/
theorem zmodDft_integerDelay_eq {N : ℕ} [NeZero N] {Ts : ℝ} (hTs : Ts ≠ 0)
    (βbar : ℂ) (s noise : ZMod N → ℂ) (dInt kInt : ℤ) :
    ZMod.dft (fun j ↦ βbar * s (j - (dInt : ZMod N)) + noise j) (kInt : ZMod N) =
      βbar * ZMod.dft s (kInt : ZMod N) *
          Complex.exp
            (Complex.I * (totalAngularDelay Ts N ((dInt : ℝ) * Ts) : ℂ) * (kInt : ℂ)) +
        ZMod.dft noise (kInt : ZMod N) := by
  rw [zmodDft_circularShift, stdAddChar_neg_mul_eq_exp hTs dInt kInt]; ring

/-- Unnormalized `N`-point DFT evaluated at integer frequency index `k : ℤ`. -/
noncomputable def sampledDft (N : ℕ) (x : Fin N → ℂ) (k : ℤ) : ℂ :=
  ∑ l : Fin N, x l * Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (N : ℂ))

theorem sampledDft_def (N : ℕ) (x : Fin N → ℂ) (k : ℤ) : sampledDft N x k =
    ∑ l : Fin N, x l * Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (N : ℂ)) := rfl

private def finZModEquiv (N : ℕ) [NeZero N] : Fin N ≃ ZMod N where
  toFun l := (l : ZMod N)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv l := Fin.ext (ZMod.val_natCast_of_lt l.isLt)
  right_inv z := ZMod.natCast_zmod_val z

/-- `sampledDft` coincides with `ZMod.dft` on `k : ZMod N`. -/
theorem sampledDft_eq_zmodDft {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (k : ℤ) :
    sampledDft N (fun l ↦ x (l : ZMod N)) k = ZMod.dft x (k : ZMod N) := by
  rw [sampledDft_def, ZMod.dft_apply]
  refine Fintype.sum_equiv (finZModEquiv N) _ _ fun l ↦ ?_
  simp only [finZModEquiv, Equiv.coe_fn_mk, smul_eq_mul]
  have hcast : -((l : ZMod N) * (k : ZMod N)) = ((-( (l : ℤ) * k) : ℤ) : ZMod N) := by
    push_cast; ring
  have hchar : ZMod.stdAddChar (-((l : ZMod N) * (k : ZMod N))) =
      Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (N : ℂ)) := by
    rw [hcast, ZMod.stdAddChar_coe]; congr 1; push_cast; ring
  rw [hchar, mul_comm]

/-- Bandlimited continuous-time trigonometric polynomial signal reconstructed from frequency bins
`K : Finset ℤ` with period `T_s * N`. -/
noncomputable def trigPolySignal (K : Finset ℤ) (S₀ : ℤ → ℂ) (Ts : ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ m ∈ K, S₀ m *
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ) / ((Ts : ℂ) * (N : ℂ)))

theorem trigPolySignal_def (K : Finset ℤ) (S₀ : ℤ → ℂ) (Ts : ℝ) (N : ℕ) (t : ℝ) :
    trigPolySignal K S₀ Ts N t = ((N : ℂ)⁻¹) * ∑ m ∈ K, S₀ m *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ) / ((Ts : ℂ) * (N : ℂ))) := rfl

private lemma sum_cexp_roots_unity {N : ℕ} [NeZero N] (d : ℤ) :
    (∑ l : Fin N, Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (l : ℂ) / (N : ℂ))) =
      if (d : ZMod N) = 0 then (N : ℂ) else 0 := by
  have hsum : (∑ l : Fin N, Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (l : ℂ) / (N : ℂ))) =
      ∑ z : ZMod N, ZMod.stdAddChar ((d : ZMod N) * z) := by
    refine Fintype.sum_equiv (finZModEquiv N) _ _ fun l ↦ ?_
    simp only [finZModEquiv, Equiv.coe_fn_mk]
    have hcast : (d : ZMod N) * (l : ZMod N) = ((d * (l : ℤ) : ℤ) : ZMod N) := by push_cast; ring
    rw [hcast, ZMod.stdAddChar_coe]; congr 1; push_cast; ring
  rw [hsum]; split_ifs with hd
  · simp [hd]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hd)

/-- Continuous-time / fractional-delay DFT phase-shift theorem (Eq. (30)):
for any real delay `τ_tot : ℝ` (not necessarily an integer multiple of `T_s`) and any
bandlimited trigonometric polynomial on an alias-free bin set `K`,
`Y(k) = β̄_target S₀(k) e^{j w_tot k} + N(k)` holds identically for every `k ∈ K`. -/
theorem sampledDft_shifted_trigPolySignal {N : ℕ} (hN : 0 < N) {Ts : ℝ} (hTs : Ts ≠ 0)
    {K : Finset ℤ} (halias : ∀ m₁ ∈ K, ∀ m₂ ∈ K, (m₁ : ZMod N) = (m₂ : ZMod N) → m₁ = m₂)
    (S₀ : ℤ → ℂ) (βbar : ℂ) (τtot : ℝ) (nTime : ℝ → ℂ) {k : ℤ} (hk : k ∈ K) :
    sampledDft N (fun l ↦
        βbar * trigPolySignal K S₀ Ts N ((l : ℝ) * Ts - τtot) + nTime ((l : ℝ) * Ts)) k =
      βbar * S₀ k *
          Complex.exp (Complex.I * (totalAngularDelay Ts N τtot : ℂ) * (k : ℂ)) +
        sampledDft N (fun l ↦ nTime ((l : ℝ) * Ts)) k := by
  have hNe : NeZero N := ⟨hN.ne'⟩
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hTsC : (Ts : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hTs
  rw [sampledDft_def]; simp_rw [add_mul, Finset.sum_add_distrib]
  refine congrArg (· + sampledDft N (fun l ↦ nTime ((l : ℝ) * Ts)) k) ?_
  have hterm : ∀ l : Fin N,
      βbar * trigPolySignal K S₀ Ts N ((l : ℝ) * Ts - τtot) *
          Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (N : ℂ)) =
        ∑ m ∈ K, ((N : ℂ)⁻¹ * βbar * S₀ m *
              Complex.exp (Complex.I * (totalAngularDelay Ts N τtot : ℂ) * (m : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * ((m - k : ℤ) : ℂ) * (l : ℂ) / (N : ℂ)) := by
    intro l; rw [trigPolySignal_def, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
          (((l : ℝ) * Ts - τtot : ℝ) : ℂ) / ((Ts : ℂ) * (N : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (N : ℂ)) =
        Complex.exp (Complex.I * (totalAngularDelay Ts N τtot : ℂ) * (m : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((m - k : ℤ) : ℂ) * (l : ℂ) / (N : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; rw [totalAngularDelay_def]; push_cast; field_simp [hNC, hTsC]; ring
    calc βbar * ((N : ℂ)⁻¹ * (S₀ m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
            (((l : ℝ) * Ts - τtot : ℝ) : ℂ) / ((Ts : ℂ) * (N : ℂ))))) *
          Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (N : ℂ))
        = ((N : ℂ)⁻¹ * βbar * S₀ m) * (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
            (((l : ℝ) * Ts - τtot : ℝ) : ℂ) / ((Ts : ℂ) * (N : ℂ))) *
            Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (N : ℂ))) := by ring
      _ = _ := by rw [hexp]; ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  have hinner : ∀ m ∈ K, (∑ l : Fin N, ((N : ℂ)⁻¹ * βbar * S₀ m *
          Complex.exp (Complex.I * (totalAngularDelay Ts N τtot : ℂ) * (m : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((m - k : ℤ) : ℂ) * (l : ℂ) / (N : ℂ))) =
      if m = k then
        βbar * S₀ k * Complex.exp (Complex.I * (totalAngularDelay Ts N τtot : ℂ) * (k : ℂ))
      else 0 := by
    intro m hm; rw [← Finset.mul_sum, sum_cexp_roots_unity]
    have hmk : ((m - k : ℤ) : ZMod N) = 0 ↔ m = k :=
      ⟨fun h ↦ halias m hm k hk (sub_eq_zero.mp (by rwa [Int.cast_sub] at h)), fun h ↦ by simp [h]⟩
    by_cases heq : m = k
    · subst heq; simp only [hmk.mpr rfl, ↓reduceIte]
      calc ((N : ℂ)⁻¹ * βbar * S₀ m *
            Complex.exp (Complex.I * (totalAngularDelay Ts N τtot : ℂ) * (m : ℂ))) * (N : ℂ)
          = ((N : ℂ)⁻¹ * (N : ℂ)) * (βbar * S₀ m *
              Complex.exp (Complex.I * (totalAngularDelay Ts N τtot : ℂ) * (m : ℂ))) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hNC, one_mul]
    · simp only [hmk.not.mpr heq, heq, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']; simp only [hk, ↓reduceIte]

/-- Specialization of `sampledDft_shifted_trigPolySignal` at `τ = 0`: `sampledDft` recovers the
exact spectral coefficient `S₀(k)` on alias-free bandlimited signals. -/
theorem sampledDft_trigPolySignal {N : ℕ} (hN : 0 < N) {Ts : ℝ} (hTs : Ts ≠ 0)
    {K : Finset ℤ} (halias : ∀ m₁ ∈ K, ∀ m₂ ∈ K, (m₁ : ZMod N) = (m₂ : ZMod N) → m₁ = m₂)
    (S₀ : ℤ → ℂ) {k : ℤ} (hk : k ∈ K) :
    sampledDft N (fun l ↦ trigPolySignal K S₀ Ts N ((l : ℝ) * Ts)) k = S₀ k := by
  have h := sampledDft_shifted_trigPolySignal hN hTs halias S₀ 1 0 (fun _ ↦ 0) hk
  simpa [totalAngularDelay_def, sampledDft_def] using h

/-! ### 3. Concentrated ML Estimation via `ComplexOLS` and Global Recovery -/

/-- Centered `N̂_s`-point alias-free DFT frequency band `{-⌊N̂_s/2⌋, …, N̂_s - ⌊N̂_s/2⌋ - 1}`. -/
def centeredDftBand (NsHat : ℕ) : Finset ℤ :=
  Finset.Ico (-((NsHat : ℤ) / 2)) ((NsHat : ℤ) - (NsHat : ℤ) / 2)

/-- Frequency window `[-⌊N̂_s/2⌋, ⌊N̂_s/2⌋ + 1]` printed in Eqs. (30)–(33) of the source paper. -/
def paperFreqWindow (NsHat : ℕ) : Finset ℤ :=
  Finset.Icc (-((NsHat : ℤ) / 2)) ((NsHat : ℤ) / 2 + 1)

/-- The centered DFT band `centeredDftBand N` injects cleanly into `ZMod N`. -/
theorem centeredDftBand_alias_free (N : ℕ) (m₁ : ℤ) (hm₁ : m₁ ∈ centeredDftBand N)
    (m₂ : ℤ) (hm₂ : m₂ ∈ centeredDftBand N) (hmod : (m₁ : ZMod N) = (m₂ : ZMod N)) : m₁ = m₂ := by
  simp only [centeredDftBand, Finset.mem_Ico] at hm₁ hm₂
  have hN : (0 : ℤ) < (N : ℤ) := by omega
  obtain ⟨q, hq⟩ : (N : ℤ) ∣ m₁ - m₂ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; exact hmod
  have hlt : -(N : ℤ) < (N : ℤ) * q ∧ (N : ℤ) * q < (N : ℤ) := by rw [← hq]; omega
  have hq0 : q = 0 := by
    have hq1 : -1 < q := by nlinarith
    have hq2 : q < 1 := by nlinarith
    omega
  rw [hq0, mul_zero, sub_eq_zero] at hq; exact hq

/-- Single-column complex OLS design matrix `A(w) ∈ ℂ^{K × 1}` with entries
`A(w)_{k, 0} = S(k) e^{j w k}` for the ML delay-amplitude subproblem. -/
noncomputable def mlDesignMatrix (K : Finset ℤ) (S : ℤ → ℂ) (w : ℝ) : Matrix K (Fin 1) ℂ :=
  Matrix.of fun k _ ↦ S k.1 * Complex.exp (Complex.I * (w : ℂ) * (k.1 : ℂ))

theorem mlDesignMatrix_def (K : Finset ℤ) (S : ℤ → ℂ) (w : ℝ) : mlDesignMatrix K S w =
    Matrix.of fun k _ ↦ S k.1 * Complex.exp (Complex.I * (w : ℂ) * (k.1 : ℂ)) := rfl

@[simp] theorem mlDesignMatrix_apply (K : Finset ℤ) (S : ℤ → ℂ) (w : ℝ) (k : K) (j : Fin 1) :
    mlDesignMatrix K S w k j = S k.1 * Complex.exp (Complex.I * (w : ℂ) * (k.1 : ℂ)) := rfl

/-- Joint ML squared-error objective
`J_ML(w, β̄) = ∑ k ∈ K, |Y(k) - β̄ S(k) e^{j w k}|^2` (Eq. (31)). -/
noncomputable def mlDelayAmpObjective (K : Finset ℤ) (Y S : ℤ → ℂ) (w : ℝ) (βbar : ℂ) : ℝ :=
  ∑ k ∈ K, ‖Y k - βbar * S k * Complex.exp (Complex.I * (w : ℂ) * (k : ℂ))‖ ^ 2

theorem mlDelayAmpObjective_def (K : Finset ℤ) (Y S : ℤ → ℂ) (w : ℝ) (βbar : ℂ) :
    mlDelayAmpObjective K Y S w βbar =
      ∑ k ∈ K, ‖Y k - βbar * S k * Complex.exp (Complex.I * (w : ℂ) * (k : ℂ))‖ ^ 2 := rfl

/-- Frequency-domain matched-filter correlation `∑ k ∈ K, S^*(k) Y(k) e^{-j w k}`. -/
noncomputable def mlCorrelation (K : Finset ℤ) (Y S : ℤ → ℂ) (w : ℝ) : ℂ :=
  ∑ k ∈ K, star (S k) * Y k * Complex.exp (-Complex.I * (w : ℂ) * (k : ℂ))

theorem mlCorrelation_def (K : Finset ℤ) (Y S : ℤ → ℂ) (w : ℝ) : mlCorrelation K Y S w =
    ∑ k ∈ K, star (S k) * Y k * Complex.exp (-Complex.I * (w : ℂ) * (k : ℂ)) := rfl

/-- Closed-form ML estimator `β̂(w)` (Eq. (32)):
`(∑ k ∈ K, S^*(k) Y(k) e^{-j w k}) / (∑ k ∈ K, |S(k)|^2)`. Totalized to `0` if `S = 0` on `K`. -/
noncomputable def mlBetaEstimate (K : Finset ℤ) (Y S : ℤ → ℂ) (w : ℝ) : ℂ :=
  mlCorrelation K Y S w / ((∑ k ∈ K, ‖S k‖ ^ 2 : ℝ) : ℂ)

theorem mlBetaEstimate_def (K : Finset ℤ) (Y S : ℤ → ℂ) (w : ℝ) :
    mlBetaEstimate K Y S w = mlCorrelation K Y S w / ((∑ k ∈ K, ‖S k‖ ^ 2 : ℝ) : ℂ) := rfl

/-- Concentrated (profile) ML objective `J_ML(w, β̂(w))`. -/
noncomputable def mlConcentratedObjective (K : Finset ℤ) (Y S : ℤ → ℂ) (w : ℝ) : ℝ :=
  mlDelayAmpObjective K Y S w (mlBetaEstimate K Y S w)

theorem mlConcentratedObjective_def (K : Finset ℤ) (Y S : ℤ → ℂ) (w : ℝ) :
    mlConcentratedObjective K Y S w = mlDelayAmpObjective K Y S w (mlBetaEstimate K Y S w) := rfl

/-- Exact equality between `mlDelayAmpObjective` and `ProbabilityTheory.complexOlsObjective`
for the `K × 1` design matrix `mlDesignMatrix K S w`. -/
theorem mlDelayAmpObjective_eq_complexOlsObjective (K : Finset ℤ) (Y S : ℤ → ℂ) (w : ℝ)
    (βbar : ℂ) : mlDelayAmpObjective K Y S w βbar =
      ProbabilityTheory.complexOlsObjective (mlDesignMatrix K S w) (fun k : K ↦ Y k.1)
        (fun _ ↦ βbar) := by
  rw [mlDelayAmpObjective_def, ProbabilityTheory.complexOlsObjective_apply, ← Finset.sum_coe_sort K]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, mlDesignMatrix_apply]; ring_nf

/-- The Hermitian Gram matrix of `mlDesignMatrix K S w` is scalar `(∑ k ∈ K, ‖S k‖^2) • 1`
independent of `w`. -/
theorem complexGramMatrix_mlDesignMatrix (K : Finset ℤ) (S : ℤ → ℂ) (w : ℝ) :
    ProbabilityTheory.complexGramMatrix (mlDesignMatrix K S w) =
      ((∑ k ∈ K, ‖S k‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j; fin_cases i; fin_cases j
  rw [ProbabilityTheory.complexGramMatrix_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, Complex.ofReal_sum, ← Finset.sum_coe_sort K]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mlDesignMatrix_apply, star_mul]
  calc star (Complex.exp (Complex.I * (w : ℂ) * (k.1 : ℂ))) * star (S k.1) *
        (S k.1 * Complex.exp (Complex.I * (w : ℂ) * (k.1 : ℂ)))
      = (star (S k.1) * S k.1) * (star (Complex.exp (Complex.I * (w : ℂ) * (k.1 : ℂ))) *
          Complex.exp (Complex.I * (w : ℂ) * (k.1 : ℂ))) := by ring
    _ = ((‖S k.1‖ ^ 2 : ℝ) : ℂ) := by
          rw [star_mul_self_eq_norm_sq_dft, star_mul_self_eq_norm_sq_dft, norm_cexp_I_mul_real_int,
            one_pow, Complex.ofReal_one, mul_one]

/-- When `0 < ∑ k ∈ K, ‖S k‖^2`, `mlDesignMatrix K S w` has invertible Gram determinant. -/
theorem isUnit_det_complexGramMatrix_mlDesignMatrix {K : Finset ℤ} {S : ℤ → ℂ}
    (hS : 0 < ∑ k ∈ K, ‖S k‖ ^ 2) (w : ℝ) :
    IsUnit (ProbabilityTheory.complexGramMatrix (mlDesignMatrix K S w)).det := by
  rw [complexGramMatrix_mlDesignMatrix, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin, pow_one, isUnit_iff_ne_zero]; exact Complex.ofReal_ne_zero.mpr hS.ne'

private lemma dotProduct_mlDesignMatrix_eq_mlCorrelation (K : Finset ℤ) (Y S : ℤ → ℂ) (w : ℝ) :
    star (fun k : K ↦ mlDesignMatrix K S w k 0) ⬝ᵥ (fun k : K ↦ Y k.1) =
      mlCorrelation K Y S w := by
  rw [dotProduct, mlCorrelation_def, ← Finset.sum_coe_sort K]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Pi.star_apply, mlDesignMatrix_apply, star_mul]
  have harg : Complex.I * (w : ℂ) * (k.1 : ℂ) = Complex.I * ((w * (k.1 : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  have hexp : Complex.exp (-Complex.I * ((w * (k.1 : ℝ) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (w : ℂ) * (k.1 : ℂ)) := by congr 1; push_cast; ring
  rw [harg, star_cexp_I_mul_ofReal, hexp]; ring

/-- `ProbabilityTheory.complexOlsEstimate` on `mlDesignMatrix K S w` coincides identically with
`mlBetaEstimate K Y S w` whenever `0 < ∑ k ∈ K, ‖S k‖^2`. -/
theorem complexOlsEstimate_mlDesignMatrix {K : Finset ℤ} {S : ℤ → ℂ}
    (hS : 0 < ∑ k ∈ K, ‖S k‖ ^ 2) (Y : ℤ → ℂ) (w : ℝ) :
    ProbabilityTheory.complexOlsEstimate (mlDesignMatrix K S w) (fun k : K ↦ Y k.1) 0 =
      mlBetaEstimate K Y S w := by
  rw [ProbabilityTheory.complexOlsEstimate_of_orth_cols hS (complexGramMatrix_mlDesignMatrix K S w),
    dotProduct_mlDesignMatrix_eq_mlCorrelation, mlBetaEstimate_def, div_eq_inv_mul]; push_cast; rfl

/-- Strict global optimality and uniqueness of `β̂(w)` (Eq. (32)): for
fixed `w`, `βhat` minimizes `mlDelayAmpObjective K Y S w` over `ℂ` if and only if
`βhat = mlBetaEstimate K Y S w`. -/
theorem isMinOn_mlDelayAmpObjective_iff_eq_mlBetaEstimate {K : Finset ℤ} {S : ℤ → ℂ}
    (hS : 0 < ∑ k ∈ K, ‖S k‖ ^ 2) (Y : ℤ → ℂ) (w : ℝ) (βhat : ℂ) :
    IsMinOn (mlDelayAmpObjective K Y S w) Set.univ βhat ↔ βhat = mlBetaEstimate K Y S w := by
  have heq : IsMinOn (mlDelayAmpObjective K Y S w) Set.univ βhat ↔
      IsMinOn (ProbabilityTheory.complexOlsObjective (mlDesignMatrix K S w) (fun k : K ↦ Y k.1))
        Set.univ (fun _ : Fin 1 ↦ βhat) := by
    rw [isMinOn_iff, isMinOn_iff]; refine ⟨fun h γ _ ↦ ?_, fun h β _ ↦ ?_⟩
    · rw [show γ = fun _ ↦ γ 0 from funext fun j ↦ by fin_cases j; rfl,
        ← mlDelayAmpObjective_eq_complexOlsObjective, ← mlDelayAmpObjective_eq_complexOlsObjective]
      exact h (γ 0) (Set.mem_univ _)
    · rw [mlDelayAmpObjective_eq_complexOlsObjective, mlDelayAmpObjective_eq_complexOlsObjective]
      exact h (fun _ ↦ β) (Set.mem_univ _)
  rw [heq, ProbabilityTheory.isMinOn_complexOlsObjective_iff_eq_complexOlsEstimate
    (isUnit_det_complexGramMatrix_mlDesignMatrix hS w)]
  refine ⟨fun h ↦ by have h0 := congrFun h 0; rwa [complexOlsEstimate_mlDesignMatrix hS] at h0,
    fun h ↦ by ext j; fin_cases j; exact h.trans (complexOlsEstimate_mlDesignMatrix hS Y w).symm⟩

/-- Closed-form concentrated ML profile identity:
`J_ML(w, β̂(w)) = ∑ k ∈ K, |Y(k)|^2 - |∑ k ∈ K, S^*(k) Y(k) e^{-j w k}|^2 / ∑ k ∈ K, |S(k)|^2`.
-/
theorem mlConcentratedObjective_eq {K : Finset ℤ} {S : ℤ → ℂ} (hS : 0 < ∑ k ∈ K, ‖S k‖ ^ 2)
    (Y : ℤ → ℂ) (w : ℝ) : mlConcentratedObjective K Y S w =
      (∑ k ∈ K, ‖Y k‖ ^ 2) - ‖mlCorrelation K Y S w‖ ^ 2 / ∑ k ∈ K, ‖S k‖ ^ 2 := by
  have hest : (fun _ : Fin 1 ↦ mlBetaEstimate K Y S w) =
      ProbabilityTheory.complexOlsEstimate (mlDesignMatrix K S w) (fun k : K ↦ Y k.1) := by
    ext j; fin_cases j; exact (complexOlsEstimate_mlDesignMatrix hS Y w).symm
  rw [mlConcentratedObjective_def, mlDelayAmpObjective_eq_complexOlsObjective, hest,
    ProbabilityTheory.complexOlsObjective_of_orth_cols hS (complexGramMatrix_mlDesignMatrix K S w),
    Fin.sum_univ_one, dotProduct_mlDesignMatrix_eq_mlCorrelation,
    Finset.sum_coe_sort K (fun k ↦ ‖Y k‖ ^ 2), div_eq_inv_mul, mul_comm]

/-- Sign-correction equivalence theorem for Eq. (33): minimizing the
concentrated ML objective `J_ML(w, β̂(w))` is equivalent to **maximizing**
`|∑ k ∈ K, S^*(k) Y(k) e^{-j w k}|^2` (NOT minimizing it, as printed in source Eq. (33)). -/
theorem isMinOn_mlConcentratedObjective_iff_isMaxOn_normSq_mlCorrelation {K : Finset ℤ}
    {S : ℤ → ℂ} (hS : 0 < ∑ k ∈ K, ‖S k‖ ^ 2) (Y : ℤ → ℂ) (wHat : ℝ) :
    IsMinOn (mlConcentratedObjective K Y S) Set.univ wHat ↔
      IsMaxOn (fun w ↦ ‖mlCorrelation K Y S w‖ ^ 2) Set.univ wHat := by
  rw [isMinOn_iff, isMaxOn_iff]; refine ⟨fun hmin w _ ↦ ?_, fun hmax w _ ↦ ?_⟩
  · have hle := hmin w (Set.mem_univ w)
    rw [mlConcentratedObjective_eq hS, mlConcentratedObjective_eq hS] at hle
    exact (div_le_div_iff_of_pos_right hS).mp (by linarith)
  · rw [mlConcentratedObjective_eq hS, mlConcentratedObjective_eq hS]
    linarith [div_le_div_of_nonneg_right (hmax w (Set.mem_univ w)) hS.le]

/-- Joint `(w, β̄)` global ML optimality equivalence: `(ŵ, β̂)` minimizes `J_ML(w, β̄)` if and
only if `ŵ` maximizes `‖mlCorrelation K Y S w‖^2` and `β̂ = mlBetaEstimate K Y S ŵ`. -/
theorem isMinOn_mlDelayAmpObjective_prod_iff {K : Finset ℤ} {S : ℤ → ℂ}
    (hS : 0 < ∑ k ∈ K, ‖S k‖ ^ 2) (Y : ℤ → ℂ) (wHat : ℝ) (βHat : ℂ) :
    IsMinOn (fun p : ℝ × ℂ ↦ mlDelayAmpObjective K Y S p.1 p.2) Set.univ (wHat, βHat) ↔
      IsMaxOn (fun w ↦ ‖mlCorrelation K Y S w‖ ^ 2) Set.univ wHat ∧
        βHat = mlBetaEstimate K Y S wHat := by
  constructor
  · intro hmin; have hmin' := isMinOn_iff.mp hmin
    have hβeq := (isMinOn_mlDelayAmpObjective_iff_eq_mlBetaEstimate hS Y wHat βHat).mp
      (isMinOn_iff.mpr fun β _ ↦ hmin' (wHat, β) (Set.mem_univ _))
    have hw : IsMinOn (mlConcentratedObjective K Y S) Set.univ wHat :=
      isMinOn_iff.mpr fun w _ ↦ by
        have h := hmin' (w, mlBetaEstimate K Y S w) (Set.mem_univ _)
        rwa [mlConcentratedObjective_def, ← hβeq]
    exact ⟨(isMinOn_mlConcentratedObjective_iff_isMaxOn_normSq_mlCorrelation hS Y wHat).mp hw, hβeq⟩
  · rintro ⟨hw, hβ⟩; refine isMinOn_iff.mpr fun p _ ↦ ?_
    have hwmin := isMinOn_iff.mp
      ((isMinOn_mlConcentratedObjective_iff_isMaxOn_normSq_mlCorrelation hS Y wHat).mpr hw)
    have hβ_min := isMinOn_iff.mp ((isMinOn_mlDelayAmpObjective_iff_eq_mlBetaEstimate hS Y p.1
      (mlBetaEstimate K Y S p.1)).mpr rfl) p.2 (Set.mem_univ _)
    calc mlDelayAmpObjective K Y S wHat βHat
        = mlConcentratedObjective K Y S wHat := by rw [hβ, mlConcentratedObjective_def]
      _ ≤ mlConcentratedObjective K Y S p.1 := hwmin p.1 (Set.mem_univ _)
      _ ≤ mlDelayAmpObjective K Y S p.1 p.2 := hβ_min

private lemma mlCorrelation_noiseless_eq {K : Finset ℤ} {Y S : ℤ → ℂ} {βbar : ℂ} {w₀ : ℝ}
    (hY : ∀ k ∈ K, Y k = βbar * S k * Complex.exp (Complex.I * (w₀ : ℂ) * (k : ℂ)))
    (w : ℝ) : mlCorrelation K Y S w = βbar * ∑ k ∈ K, ((‖S k‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((w₀ - w : ℝ) : ℂ) * (k : ℂ)) := by
  rw [mlCorrelation_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [hY k hk]
  have hexp : Complex.exp (Complex.I * (w₀ : ℂ) * (k : ℂ)) *
      Complex.exp (-Complex.I * (w : ℂ) * (k : ℂ)) =
      Complex.exp (Complex.I * ((w₀ - w : ℝ) : ℂ) * (k : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc star (S k) * (βbar * S k * Complex.exp (Complex.I * (w₀ : ℂ) * (k : ℂ))) *
        Complex.exp (-Complex.I * (w : ℂ) * (k : ℂ))
      = βbar * ((star (S k) * S k) * (Complex.exp (Complex.I * (w₀ : ℂ) * (k : ℂ)) *
          Complex.exp (-Complex.I * (w : ℂ) * (k : ℂ)))) := by ring
    _ = _ := by rw [star_mul_self_eq_norm_sq_dft, hexp]

private lemma mlCorrelation_noiseless_at_true {K : Finset ℤ} {Y S : ℤ → ℂ} {βbar : ℂ} {w₀ : ℝ}
    (hS : 0 ≤ ∑ k ∈ K, ‖S k‖ ^ 2)
    (hY : ∀ k ∈ K, Y k = βbar * S k * Complex.exp (Complex.I * (w₀ : ℂ) * (k : ℂ))) :
    mlCorrelation K Y S w₀ = βbar * ((∑ k ∈ K, ‖S k‖ ^ 2 : ℝ) : ℂ) ∧
      ‖mlCorrelation K Y S w₀‖ ^ 2 = (‖βbar‖ * ∑ k ∈ K, ‖S k‖ ^ 2) ^ 2 := by
  have hcorr : mlCorrelation K Y S w₀ = βbar * ((∑ k ∈ K, ‖S k‖ ^ 2 : ℝ) : ℂ) := by
    rw [mlCorrelation_noiseless_eq hY w₀, sub_self, Complex.ofReal_zero]; simp [Complex.ofReal_sum]
  exact ⟨hcorr, by rw [hcorr, norm_mul, Complex.norm_real, Real.norm_of_nonneg hS]⟩

/-- Noiseless upper bound on the matched-filter correlation magnitude squared:
`‖mlCorrelation K Y S w‖^2 ≤ (‖β̄‖ * ∑ k ∈ K, ‖S k‖^2)^2`. -/
theorem mlCorrelation_noiseless_normSq_le {K : Finset ℤ} {Y S : ℤ → ℂ} {βbar : ℂ} {w₀ : ℝ}
    (hY : ∀ k ∈ K, Y k = βbar * S k * Complex.exp (Complex.I * (w₀ : ℂ) * (k : ℂ)))
    (w : ℝ) : ‖mlCorrelation K Y S w‖ ^ 2 ≤ (‖βbar‖ * ∑ k ∈ K, ‖S k‖ ^ 2) ^ 2 := by
  have hnorm : ‖mlCorrelation K Y S w‖ ≤ ‖βbar‖ * ∑ k ∈ K, ‖S k‖ ^ 2 := by
    rw [mlCorrelation_noiseless_eq hY w, norm_mul]
    refine mul_le_mul_of_nonneg_left
      ((norm_sum_le K _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)) (norm_nonneg _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_cexp_I_mul_real_int,
      mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- Noiseless recovery at the true frequency `w₀`: `β̂(w₀) = β̄`, `J_ML(w₀, β̄) = 0`, and `w₀`
globally maximizes `‖mlCorrelation K Y S ·‖^2`. -/
theorem mlBetaEstimate_noiseless_at_true {K : Finset ℤ} {Y S : ℤ → ℂ}
    (hS : 0 < ∑ k ∈ K, ‖S k‖ ^ 2) {βbar : ℂ} {w₀ : ℝ}
    (hY : ∀ k ∈ K, Y k = βbar * S k * Complex.exp (Complex.I * (w₀ : ℂ) * (k : ℂ))) :
    mlBetaEstimate K Y S w₀ = βbar ∧ mlConcentratedObjective K Y S w₀ = 0 ∧
      IsMaxOn (fun w ↦ ‖mlCorrelation K Y S w‖ ^ 2) Set.univ w₀ := by
  have htrue := mlCorrelation_noiseless_at_true hS.le hY
  have hβ0 : mlBetaEstimate K Y S w₀ = βbar := by
    rw [mlBetaEstimate_def, htrue.1, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hS.ne')]
  have hobj0 : mlConcentratedObjective K Y S w₀ = 0 := by
    rw [mlConcentratedObjective_def, hβ0, mlDelayAmpObjective_def]
    exact Finset.sum_eq_zero fun k hk ↦ by rw [hY k hk, sub_self, norm_zero, sq, zero_mul]
  exact ⟨hβ0, hobj0, isMaxOn_iff.mpr fun w _ ↦ htrue.2 ▸ mlCorrelation_noiseless_normSq_le hY w⟩

/-- Noiseless delay uniqueness modulo `2π`: if `S` is nonzero at two adjacent bins `k, k + 1 ∈ K`
and `β̄ ≠ 0`, then any maximizer `w` of `‖mlCorrelation K Y S ·‖^2` satisfies `w - w₀ ∈ 2πℤ`. -/
theorem ml_noiseless_uniqueness_mod_two_pi {K : Finset ℤ} {Y S : ℤ → ℂ}
    (hS : 0 < ∑ k ∈ K, ‖S k‖ ^ 2) {βbar : ℂ} (hβ : βbar ≠ 0) {w₀ : ℝ}
    (hY : ∀ k ∈ K, Y k = βbar * S k * Complex.exp (Complex.I * (w₀ : ℂ) * (k : ℂ)))
    (hadj : ∃ k : ℤ, k ∈ K ∧ k + 1 ∈ K ∧ S k ≠ 0 ∧ S (k + 1) ≠ 0)
    {w : ℝ} (hw : IsMaxOn (fun x ↦ ‖mlCorrelation K Y S x‖ ^ 2) Set.univ w) :
    ∃ m : ℤ, w - w₀ = 2 * Real.pi * m := by
  have hnorm0 := (mlCorrelation_noiseless_at_true hS.le hY).2
  let u : ℤ → ℂ := fun k ↦ Complex.exp (Complex.I * ((w₀ - w : ℝ) : ℂ) * (k : ℂ))
  let Z : ℂ := ∑ k ∈ K, ((‖S k‖ ^ 2 : ℝ) : ℂ) * u k
  have hZ_norm : ∑ k ∈ K, ‖S k‖ ^ 2 ≤ ‖Z‖ := by
    have hle : (‖βbar‖ * ∑ k ∈ K, ‖S k‖ ^ 2) ^ 2 ≤ ‖mlCorrelation K Y S w‖ ^ 2 :=
      hnorm0 ▸ isMaxOn_iff.mp hw w₀ (Set.mem_univ w₀)
    rw [mlCorrelation_noiseless_eq hY w, norm_mul, mul_pow, mul_pow] at hle
    exact le_of_sq_le_sq (le_of_mul_le_mul_left hle (sq_pos_of_pos (norm_pos_iff.mpr hβ)))
      (norm_nonneg Z)
  have hZ_eq : ‖Z‖ = ∑ k ∈ K, ‖S k‖ ^ 2 := le_antisymm ((norm_sum_le K _).trans_eq
    (Finset.sum_congr rfl fun k _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_cexp_I_mul_real_int,
        mul_one])) hZ_norm
  have hZ_ne : Z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hZ_eq; linarith
  let ζ : ℂ := star (Z / ((‖Z‖ : ℝ) : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [norm_star, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg Z),
      div_self (norm_ne_zero_iff.mpr hZ_ne)]
  have hre_sum : ∑ k ∈ K, ‖S k‖ ^ 2 * (1 - (ζ * u k).re) = 0 := by
    have h1 : (ζ * Z).re = ‖Z‖ := by
      have hmul : ζ * Z = (star Z * Z) / ((‖Z‖ : ℝ) : ℂ) := by
        dsimp [ζ]; rw [map_div₀, Complex.conj_ofReal, ← Complex.star_def, div_mul_eq_mul_div]
      rw [hmul, star_mul_self_eq_norm_sq_dft, div_eq_mul_inv, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, Complex.ofReal_re, sq, mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hZ_ne), mul_one]
    have h2 : (ζ * Z).re = ∑ k ∈ K, ‖S k‖ ^ 2 * (ζ * u k).re := by
      dsimp [Z]; rw [Finset.mul_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← mul_assoc, mul_comm ζ _, mul_assoc, Complex.re_ofReal_mul]
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]; linarith [h1, h2, hZ_eq]
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
    have hu_norm : ‖ζ * u k‖ = 1 := by
      rw [norm_mul, hζ_norm, one_mul]; exact norm_cexp_I_mul_real_int _ _
    exact mul_nonneg (sq_nonneg _)
      (sub_nonneg.mpr ((Complex.re_le_norm (ζ * u k)).trans_eq hu_norm))).mp hre_sum
  have hu_eq : ∀ k ∈ K, S k ≠ 0 → ζ * u k = 1 := fun k hk hSk ↦ by
    have hre1 : (ζ * u k).re = 1 := by
      rcases mul_eq_zero.mp (hterm_zero k hk) with h | h
      · exact absurd h (sq_pos_of_pos (norm_pos_iff.mpr hSk)).ne'
      · linarith
    have hu_norm : ‖ζ * u k‖ = 1 := by
      rw [norm_mul, hζ_norm, one_mul]; exact norm_cexp_I_mul_real_int _ _
    have him0 : (ζ * u k).im = 0 := by
      have hnsq : (ζ * u k).re * (ζ * u k).re + (ζ * u k).im * (ζ * u k).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu_norm, one_pow]
      rw [hre1] at hnsq; nlinarith
    exact Complex.ext hre1 him0
  obtain ⟨k, hk, hk1, hSk, hSk1⟩ := hadj
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by
    have h1 := hu_eq k hk hSk; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hu_same : u (k + 1) = u k :=
    mul_left_cancel₀ hζ_ne ((hu_eq (k + 1) hk1 hSk1).trans (hu_eq k hk hSk).symm)
  have hexp1 : Complex.exp (Complex.I * ((w₀ - w : ℝ) : ℂ)) = 1 := by
    have hsplit : u (k + 1) = u k * Complex.exp (Complex.I * ((w₀ - w : ℝ) : ℂ)) := by
      dsimp [u]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hsplit] at hu_same
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hu_same.trans (mul_one (u k)).symm)
  rw [← Complex.exp_zero, Complex.exp_eq_exp_iff_exists_int] at hexp1; obtain ⟨n, hn⟩ := hexp1
  have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hdiff : ((w - w₀ : ℝ) : ℂ) = ((2 * Real.pi * ((-n : ℤ) : ℝ) : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc ((Real.pi : ℂ) * Complex.I) * ((w - w₀ : ℝ) : ℂ)
        = -(Complex.I * ((w₀ - w : ℝ) : ℂ)) * Real.pi := by push_cast; ring
      _ = -(0 + (n : ℂ) * (2 * Real.pi * Complex.I)) * Real.pi := by rw [hn]
      _ = ((Real.pi : ℂ) * Complex.I) * ((2 * Real.pi * ((-n : ℤ) : ℝ) : ℝ) : ℂ) := by
            push_cast; ring
  exact ⟨-n, Complex.ofReal_inj.mp hdiff⟩

/-- Exact noiseless recovery within a `2π`-wide search interval (`|w - w₀| < 2π`): `w = w₀` and
`β̂(w) = β̄`. -/
theorem ml_noiseless_unique_of_abs_sub_lt {K : Finset ℤ} {Y S : ℤ → ℂ}
    (hS : 0 < ∑ k ∈ K, ‖S k‖ ^ 2) {βbar : ℂ} (hβ : βbar ≠ 0) {w₀ : ℝ}
    (hY : ∀ k ∈ K, Y k = βbar * S k * Complex.exp (Complex.I * (w₀ : ℂ) * (k : ℂ)))
    (hadj : ∃ k : ℤ, k ∈ K ∧ k + 1 ∈ K ∧ S k ≠ 0 ∧ S (k + 1) ≠ 0)
    {w : ℝ} (hw : IsMaxOn (fun x ↦ ‖mlCorrelation K Y S x‖ ^ 2) Set.univ w)
    (hbound : |w - w₀| < 2 * Real.pi) : w = w₀ ∧ mlBetaEstimate K Y S w = βbar := by
  obtain ⟨m, hm⟩ := ml_noiseless_uniqueness_mod_two_pi hS hβ hY hadj hw
  rw [hm, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hbound
  have hm_lt : |(m : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  rcases abs_lt.mp (by exact_mod_cast hm_lt : |m| < 1) with ⟨h1, h2⟩
  have hm0 : m = 0 := by omega
  rw [hm0, Int.cast_zero, mul_zero, sub_eq_zero] at hm; subst hm
  exact ⟨rfl, (mlBetaEstimate_noiseless_at_true hS hY).1⟩

/-- Refutation of the `\arg\min` misprint in Section III.B (`\label{target_dealy}`, Eq. (33)):
on `K = {0, 1}` with `S ≡ 1`, `w₀ = 0`, and `β̄ = 1`, `w = π` minimizes `‖mlCorrelation K Y S ·‖^2`
(`0`), whereas `w₀ = 0` minimizes `mlConcentratedObjective` (`0 < 2`). -/
theorem ml_argmin_misprint_refutation :
    let K : Finset ℤ := {0, 1}
    let S : ℤ → ℂ := fun _ ↦ 1
    let Y : ℤ → ℂ := fun _ ↦ 1
    IsMinOn (fun w ↦ ‖mlCorrelation K Y S w‖ ^ 2) Set.univ Real.pi ∧
      mlConcentratedObjective K Y S 0 = 0 ∧ mlConcentratedObjective K Y S Real.pi = 2 := by
  intro K S Y
  have hS : (0 : ℝ) < ∑ k ∈ K, ‖S k‖ ^ 2 := by norm_num [K, S]
  have hpi : mlCorrelation K Y S Real.pi = 0 := by
    rw [mlCorrelation_def]; simp only [K, S, Y]; rw [Finset.sum_pair (by norm_num)]
    simp [Complex.exp_neg, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
  have h0 : mlCorrelation K Y S 0 = 2 := by
    rw [mlCorrelation_def]; simp only [K, S, Y]; rw [Finset.sum_pair (by norm_num)]; norm_num
  refine ⟨isMinOn_iff.mpr fun w _ ↦ ?_, ?_, ?_⟩
  · rw [hpi, norm_zero, sq, zero_mul]; exact sq_nonneg _
  · rw [mlConcentratedObjective_eq hS, h0]; norm_num [K, S, Y]
  · rw [mlConcentratedObjective_eq hS, hpi]; norm_num [K, S, Y]

/-! ### 4. 3D-to-2D Target Coordinate Recovery -/

/-- Estimated target `y`-coordinate `ŷ_u = y_I - c μ̂_I2U τ̂_I2U`. -/
def estimateTargetY (yI c μHat τHat : ℝ) : ℝ := yI - c * μHat * τHat

theorem estimateTargetY_def (yI c μHat τHat : ℝ) :
    estimateTargetY yI c μHat τHat = yI - c * μHat * τHat := rfl

/-- Estimated target `x`-coordinate
`x̂_u = √(c^2 τ̂_I2U^2 - (y_I - ŷ_u)^2 - z_I^2) + x_I`. -/
noncomputable def estimateTargetX (xI yI zI c μHat τHat : ℝ) : ℝ :=
  Real.sqrt ((c * τHat) ^ 2 - (yI - estimateTargetY yI c μHat τHat) ^ 2 - zI ^ 2) + xI

theorem estimateTargetX_def (xI yI zI c μHat τHat : ℝ) : estimateTargetX xI yI zI c μHat τHat =
    Real.sqrt ((c * τHat) ^ 2 - (yI - estimateTargetY yI c μHat τHat) ^ 2 - zI ^ 2) + xI := rfl

/-- Estimated ground-plane target location `q̂_u = (x̂_u, ŷ_u, 0)` in `EuclideanSpace ℝ (Fin 3)`
(Eq. (34)). -/
noncomputable def estimateTargetLocation (qI : EuclideanSpace ℝ (Fin 3)) (c μHat τHat : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  groundPoint (estimateTargetX (qI 0) (qI 1) (qI 2) c μHat τHat)
    (estimateTargetY (qI 1) c μHat τHat)

theorem estimateTargetLocation_def (qI : EuclideanSpace ℝ (Fin 3)) (c μHat τHat : ℝ) :
    estimateTargetLocation qI c μHat τHat =
      groundPoint (estimateTargetX (qI 0) (qI 1) (qI 2) c μHat τHat)
        (estimateTargetY (qI 1) c μHat τHat) := rfl

@[simp] theorem estimateTargetLocation_apply_zero (qI : EuclideanSpace ℝ (Fin 3))
    (c μHat τHat : ℝ) : estimateTargetLocation qI c μHat τHat 0 =
      estimateTargetX (qI 0) (qI 1) (qI 2) c μHat τHat := rfl

@[simp] theorem estimateTargetLocation_apply_one (qI : EuclideanSpace ℝ (Fin 3))
    (c μHat τHat : ℝ) : estimateTargetLocation qI c μHat τHat 1 =
      estimateTargetY (qI 1) c μHat τHat := rfl

@[simp] theorem estimateTargetLocation_apply_two (qI : EuclideanSpace ℝ (Fin 3))
    (c μHat τHat : ℝ) : estimateTargetLocation qI c μHat τHat 2 = 0 := rfl

/-- Exact forward-inverse soundness of Eq. (34) for any ground-plane target `(x_u, y_u, 0)` in
the IRS front half-space `x_I ≤ x_u` (and `0 < c`). -/
theorem estimateTargetLocation_exact_recovery (qI : EuclideanSpace ℝ (Fin 3)) {c : ℝ} (hc : 0 < c)
    {xu yu : ℝ} (hx : qI 0 ≤ xu) :
    estimateTargetLocation qI c (irsDirection qI (groundPoint xu yu))
        (timeOfArrival c (linkDistance qI (groundPoint xu yu))) = groundPoint xu yu := by
  set d : ℝ := linkDistance qI (groundPoint xu yu)
  have hτ : c * timeOfArrival c d = d := by rw [timeOfArrival_def]; field_simp [hc.ne']
  have hy : estimateTargetY (qI 1) c (irsDirection qI (groundPoint xu yu))
      (timeOfArrival c d) = yu := by
    rw [estimateTargetY_def, irsDirection_def, timeOfArrival_def, groundPoint_apply_one]
    by_cases hd0 : d = 0
    · have hq : groundPoint xu yu = qI :=
        sub_eq_zero.mp (norm_eq_zero.mp (by simpa [d, linkDistance_def] using hd0))
      have hq1 : yu = qI 1 := by simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1) hq
      simp [hd0, hq1]
    · have hcancel : c * ((qI 1 - yu) / d) * (d / c) = qI 1 - yu := by field_simp [hc.ne', hd0]
      linarith [hcancel]
  have hnormSq : d ^ 2 = (xu - qI 0) ^ 2 + (yu - qI 1) ^ 2 + (qI 2) ^ 2 := by
    simpa [d, linkDistance_def] using normSq_sub_groundPoint qI xu yu
  have hx_eq : estimateTargetX (qI 0) (qI 1) (qI 2) c (irsDirection qI (groundPoint xu yu))
      (timeOfArrival c d) = xu := by
    rw [estimateTargetX_def, hy, hτ, hnormSq]
    have hsub : (xu - qI 0) ^ 2 + (yu - qI 1) ^ 2 + qI 2 ^ 2 - (qI 1 - yu) ^ 2 - qI 2 ^ 2 =
        (xu - qI 0) ^ 2 := by ring
    rw [hsub, Real.sqrt_sq (sub_nonneg.mpr hx)]; ring
  rw [estimateTargetLocation_def, hy, hx_eq]

/-- Front half-space uniqueness: any ground-plane target `q_u` satisfying `x_I ≤ x_u` is uniquely
determined by `(μ_I2U, τ_I2U)` via `estimateTargetLocation`. -/
theorem estimateTargetLocation_front_halfspace_unique (qI qu : EuclideanSpace ℝ (Fin 3))
    {c : ℝ} (hc : 0 < c) (hground : qu 2 = 0) (hx : qI 0 ≤ qu 0) :
    qu = estimateTargetLocation qI c (irsDirection qI qu)
      (timeOfArrival c (linkDistance qI qu)) := by
  have hqu : qu = groundPoint (qu 0) (qu 1) := by ext i; fin_cases i <;> simp [hground]
  conv_lhs => rw [hqu]
  conv_rhs => rw [hqu]
  exact (estimateTargetLocation_exact_recovery qI hc hx).symm

/-- Sufficient condition for nonnegative radicand in Eq. (34): `|μ̂| ≤ 1` and
`|q_I(2)| ≤ c τ̂ √(1 - μ̂^2)` (with `0 ≤ c τ̂`). -/
theorem discriminant_nonneg_of_abs_le_one (qI : EuclideanSpace ℝ (Fin 3)) {c μHat τHat : ℝ}
    (hct : 0 ≤ c * τHat) (hμ : |μHat| ≤ 1)
    (hz : |qI 2| ≤ c * τHat * Real.sqrt (1 - μHat ^ 2)) :
    0 ≤ (c * τHat) ^ 2 - (c * μHat * τHat) ^ 2 - (qI 2) ^ 2 := by
  have hμ2 : μHat ^ 2 ≤ (1 : ℝ) ^ 2 := sq_le_sq.mpr (by rwa [abs_one])
  have hsq : (qI 2) ^ 2 ≤ (c * τHat * Real.sqrt (1 - μHat ^ 2)) ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (mul_nonneg hct (Real.sqrt_nonneg _))])
  rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq; linarith

/-- Converse algebraic consistency of Eq. (34): whenever `0 < c`, `0 < τ̂`, and
`(c τ̂)^2 - (c μ̂ τ̂)^2 - z_I^2 ≥ 0`, the reconstructed ground-plane point
`q̂_u = estimateTargetLocation q_I c μ̂ τ̂` lies in `x_I ≤ x̂_u` and achieves exact range
`‖q̂_u - q_I‖ = c τ̂` (`timeOfArrival = τ̂`) and azimuth `irsDirection q_I q̂_u = μ̂`. -/
theorem estimateTargetLocation_consistent (qI : EuclideanSpace ℝ (Fin 3))
    {c μHat τHat : ℝ} (hc : 0 < c) (hτ : 0 < τHat)
    (hdisc : 0 ≤ (c * τHat) ^ 2 - (c * μHat * τHat) ^ 2 - (qI 2) ^ 2) :
    let qHat := estimateTargetLocation qI c μHat τHat
    qI 0 ≤ qHat 0 ∧ qHat 2 = 0 ∧ linkDistance qI qHat = c * τHat ∧
      timeOfArrival c (linkDistance qI qHat) = τHat ∧ irsDirection qI qHat = μHat := by
  intro qHat
  have hsub_y : qI 1 - estimateTargetY (qI 1) c μHat τHat = c * μHat * τHat := by
    rw [estimateTargetY_def]; ring
  have hdisc' : 0 ≤ (c * τHat) ^ 2 - (qI 1 - estimateTargetY (qI 1) c μHat τHat) ^ 2 -
      (qI 2) ^ 2 := by rwa [hsub_y]
  have hx_ge : qI 0 ≤ qHat 0 := by
    rw [estimateTargetLocation_apply_zero, estimateTargetX_def]
    linarith [Real.sqrt_nonneg
      ((c * τHat) ^ 2 - (qI 1 - estimateTargetY (qI 1) c μHat τHat) ^ 2 - (qI 2) ^ 2)]
  have hnormSq : ‖qHat - qI‖ ^ 2 = (c * τHat) ^ 2 := by
    rw [show qHat = groundPoint (qHat 0) (qHat 1) from rfl, normSq_sub_groundPoint,
      estimateTargetLocation_apply_zero, estimateTargetLocation_apply_one, estimateTargetX_def,
      add_sub_cancel_right, Real.sq_sqrt hdisc']; ring
  have hd : linkDistance qI qHat = c * τHat := by
    rw [linkDistance_def]
    have hsq : ‖qHat - qI‖ = Real.sqrt ((c * τHat) ^ 2) := by
      rw [← hnormSq, Real.sqrt_sq (norm_nonneg _)]
    rwa [Real.sqrt_sq (mul_nonneg hc.le hτ.le)] at hsq
  have htoa : timeOfArrival c (linkDistance qI qHat) = τHat := by
    rw [hd, timeOfArrival_def, mul_div_cancel_left₀ _ hc.ne']
  have hdir : irsDirection qI qHat = μHat := by
    rw [irsDirection_def, hd, show qHat 1 = estimateTargetY (qI 1) c μHat τHat from rfl, hsub_y]
    have hcτ : c * τHat ≠ 0 := mul_ne_zero hc.ne' hτ.ne'; field_simp [hcτ]
  exact ⟨hx_ge, rfl, hd, htoa, hdir⟩

end Papers.arxiv_2307_09232
