module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ish Kumar Jain, Rohith Reddy Vennam, Raghav
   Subbaraman, Dinesh Bharadia, "mmFlexible: Flexible Directional Frequency Multiplexing for
   Multi-user mmWave Networks", arXiv:2301.10950 (v1), https://arxiv.org/abs/2301.10950v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# Analog Antenna Array Architectures and Delay-Phased Array Beamforming Gain

This module formalizes the analog mmWave antenna array models from Sections 2, 3.1, and
Appendix A.1 of `arXiv:2301.10950v1`: traditional phased arrays, true-time delay (TTD) arrays,
and delay-phased arrays (DPA).

## Main declarations

* `Papers.arxiv_2301_10950.phasedArrayWeight`: per-antenna complex phase weight
  $w_{\mathrm{phase}}(n) = e^{j\Phi_n}$ of a traditional phased array.
* `Papers.arxiv_2301_10950.ttdDelay`, `Papers.arxiv_2301_10950.ttdDelayRange`: fixed per-antenna
  delay $\tau_n = n / B$ and linear-in-$N$ delay span $(N - 1) / B$ of a TTD array.
* `Papers.arxiv_2301_10950.steeringVector`: half-wavelength uniform linear array steering entry
  $V(n, \theta) = e^{-j n \pi \sin(\theta)}$.
* `Papers.arxiv_2301_10950.dpaLinearPhase`, `Papers.arxiv_2301_10950.dpaFreqWeight`,
  `Papers.arxiv_2301_10950.dpaFourierWeight`: per-antenna linear frequency-phase profile
  $h(n, f) = \Phi_n + 2\pi f \tau_n$ and frequency-domain weights under both additive and
  subtractive Fourier sign conventions.
* `Papers.arxiv_2301_10950.dpaBeamformingGain`, `Papers.arxiv_2301_10950.phaseProfileGain`:
  frequency-direction beamforming response
  $G(f, \theta) = \sum_{n=0}^{N-1} e^{j(\Phi_n + 2\pi f \tau_n)} e^{-j n \pi \sin(\theta)}$
  and general phase-profile array gain sum.
* `Papers.arxiv_2301_10950.dpaBeamformingGain_phasedArray_freq_indep`,
  `Papers.arxiv_2301_10950.dpaBeamformingGain_ttd_coherent_on_rainbow`: specialization of the
  DPA gain to a frequency-flat phased array ($\tau_n = 0$) and a rainbow-prism TTD array
  ($\Phi_n = 0$, $\tau_n = n / B$, $\sin\theta = 2 f / B$).
* `Papers.arxiv_2301_10950.norm_dpaBeamformingGain_le`,
  `Papers.arxiv_2301_10950.dpaBeamformingGain_eq_of_phase_match`: triangle-inequality upper bound
  $\|G(f, \theta)\| \le N$ and exact coherent achievement under phase matching modulo $2\pi$.
* `Papers.arxiv_2301_10950.dpaBeamformingGain_add_const_delay`,
  `Papers.arxiv_2301_10950.norm_dpaBeamformingGain_add_const_delay`: global phase factor and
  gain-magnitude invariance under a uniform causal delay offset across all antennas.

## Source correspondence

* `sec:motivation` (`2_motivation_v4.tex:54-69`): `phasedArrayWeight`, `ttdDelay`, `ttdDelayRange`,
  `ttdDelayRange_eq`, `dpaBeamformingGain_phasedArray_freq_indep`,
  `dpaBeamformingGain_phasedArray_coherent`, `dpaBeamformingGain_ttd_coherent_on_rainbow`.
* `sec:design` (`3_hardware_design.tex:40-63`): `steeringVector`, `dpaFreqWeight`,
  `dpaFourierWeight`, `dpaBeamformingGain`, `dpaFourierPhaseMatch_iff_sin_eq`,
  `dpaLinearPhase_eq_steering_iff`.
* `app:proof`, `eq:constraint` (`9_appendix.tex:84-119`, `360`): `dpaLinearPhase`,
  `phaseProfileGain`, `norm_phaseProfileGain_le`, `norm_dpaBeamformingGain_le`,
  `norm_sq_dpaBeamformingGain_le`, `phaseProfileGain_eq_of_phase_wrap`,
  `dpaBeamformingGain_eq_of_phase_match`, `dpaBeamformingGain_add_const_delay`,
  `norm_dpaBeamformingGain_add_const_delay`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_10950

open scoped BigOperators

/-! ### Phased Array and True-Time Delay Array Primitives -/

/-- Per-antenna complex weight $w_{\mathrm{phase}}(n) = e^{j\Phi_n}$ of a phased array with phase
profile $\Phi : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def phasedArrayWeight (Φ : ℕ → ℝ) (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * (Φ n : ℂ))

theorem phasedArrayWeight_def (Φ : ℕ → ℝ) (n : ℕ) :
    phasedArrayWeight Φ n = Complex.exp (Complex.I * (Φ n : ℂ)) :=
  rfl

@[simp]
theorem norm_phasedArrayWeight (Φ : ℕ → ℝ) (n : ℕ) :
    ‖phasedArrayWeight Φ n‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal (Φ n)

/-- Fixed per-antenna delay $\tau_n = n / B$ of a true-time delay (TTD) array at system
bandwidth $B$. -/
noncomputable def ttdDelay (B : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) / B

theorem ttdDelay_def (B : ℝ) (n : ℕ) :
    ttdDelay B n = (n : ℝ) / B :=
  rfl

@[simp]
theorem ttdDelay_zero (B : ℝ) :
    ttdDelay B 0 = 0 := by
  simp [ttdDelay]

/-- Monotonicity of TTD delays $\tau_n = n / B$ with respect to antenna index $n$ for $B > 0$. -/
theorem ttdDelay_mono {B : ℝ} (hB : 0 < B) {m n : ℕ} (hmn : m ≤ n) :
    ttdDelay B m ≤ ttdDelay B n := by
  unfold ttdDelay
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hmn) hB.le

/-- Total delay range $\tau_{N-1} - \tau_0$ required across an $N$-element TTD array. -/
noncomputable def ttdDelayRange (B : ℝ) (N : ℕ) : ℝ :=
  ttdDelay B (N - 1) - ttdDelay B 0

/-- The delay span of an $N$-element TTD array grows linearly with $N$ as $(N - 1) / B$. -/
@[simp]
theorem ttdDelayRange_eq (B : ℝ) (N : ℕ) :
    ttdDelayRange B N = ((N - 1 : ℕ) : ℝ) / B := by
  simp [ttdDelayRange, ttdDelay]

/-! ### Steering Vector and Delay-Phased Array Weights -/

/-- Standard half-wavelength ($d = \lambda / 2$) uniform linear array steering entry
$V(n, \theta) = e^{-j n \pi \sin(\theta)}$ at antenna index $n$ and angle $\theta$. -/
noncomputable def steeringVector (θ : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (-Complex.I * (((n : ℝ) * Real.pi * Real.sin θ : ℝ) : ℂ))

theorem steeringVector_def (θ : ℝ) (n : ℕ) :
    steeringVector θ n =
      Complex.exp (-Complex.I * (((n : ℝ) * Real.pi * Real.sin θ : ℝ) : ℂ)) :=
  rfl

@[simp]
theorem norm_steeringVector (θ : ℝ) (n : ℕ) :
    ‖steeringVector θ n‖ = 1 := by
  have h : -Complex.I * (((n : ℝ) * Real.pi * Real.sin θ : ℝ) : ℂ) =
      Complex.I * ((-(n * Real.pi * Real.sin θ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [steeringVector, h]
  exact Complex.norm_exp_I_mul_ofReal _

/-- Per-antenna linear frequency-phase profile $h(n, f) = \Phi_n + 2\pi f \tau_n$ of a
delay-phased array (DPA). -/
noncomputable def dpaLinearPhase (Φ τ : ℕ → ℝ) (n : ℕ) (f : ℝ) : ℝ :=
  Φ n + 2 * Real.pi * f * τ n

theorem dpaLinearPhase_def (Φ τ : ℕ → ℝ) (n : ℕ) (f : ℝ) :
    dpaLinearPhase Φ τ n f = Φ n + 2 * Real.pi * f * τ n :=
  rfl

/-- Per-antenna frequency-domain weight $e^{j(\Phi_n + 2\pi f \tau_n)}$
of a delay-phased array (DPA) (`9_appendix.tex:86`, `3_hardware_design.tex:57`). -/
noncomputable def dpaFreqWeight (Φ τ : ℕ → ℝ) (f : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * (dpaLinearPhase Φ τ n f : ℂ))

theorem dpaFreqWeight_def (Φ τ : ℕ → ℝ) (f : ℝ) (n : ℕ) :
    dpaFreqWeight Φ τ f n = Complex.exp (Complex.I * (dpaLinearPhase Φ τ n f : ℂ)) :=
  rfl

/-- Factorization of the DPA frequency-domain weight into its phase-shifter weight $e^{j\Phi_n}$
and delay-induced frequency weight $e^{j 2\pi f \tau_n}$. -/
theorem dpaFreqWeight_eq_phasedArrayWeight_mul (Φ τ : ℕ → ℝ) (f : ℝ) (n : ℕ) :
    dpaFreqWeight Φ τ f n =
      phasedArrayWeight Φ n * Complex.exp (Complex.I * ((2 * Real.pi * f * τ n : ℝ) : ℂ)) := by
  unfold dpaFreqWeight dpaLinearPhase phasedArrayWeight
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp]
theorem norm_dpaFreqWeight (Φ τ : ℕ → ℝ) (f : ℝ) (n : ℕ) :
    ‖dpaFreqWeight Φ τ f n‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal (dpaLinearPhase Φ τ n f)

/-- Per-antenna Fourier-transform weight $\mathcal{F}(w_{\mathrm{dpa}}(t, n))(f) =
e^{j(\Phi_n - 2\pi f \tau_n)}$ in the subtractive Fourier sign convention. -/
noncomputable def dpaFourierWeight (Φ τ : ℕ → ℝ) (f : ℝ) (n : ℕ) : ℂ :=
  dpaFreqWeight Φ (fun m ↦ -τ m) f n

theorem dpaFourierWeight_def (Φ τ : ℕ → ℝ) (f : ℝ) (n : ℕ) :
    dpaFourierWeight Φ τ f n = dpaFreqWeight Φ (fun m ↦ -τ m) f n :=
  rfl

@[simp]
theorem norm_dpaFourierWeight (Φ τ : ℕ → ℝ) (f : ℝ) (n : ℕ) :
    ‖dpaFourierWeight Φ τ f n‖ = 1 :=
  norm_dpaFreqWeight Φ (fun m ↦ -τ m) f n

/-- Equivalence of the linear frequency-space phase-matching locus
$\Phi_n - 2\pi f \tau_n = n \pi \sin(\theta)$ with the affine line equation
$\sin(\theta) = \frac{\Phi_n}{n\pi} - \frac{2\tau_n}{n} f$ in $(f, \sin\theta)$-space for
$n \neq 0$. -/
theorem dpaFourierPhaseMatch_iff_sin_eq (Φ τ : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) (f θ : ℝ) :
    Φ n - 2 * Real.pi * f * τ n = (n : ℝ) * Real.pi * Real.sin θ ↔
      Real.sin θ = Φ n / ((n : ℝ) * Real.pi) - (2 * τ n / (n : ℝ)) * f := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hnpi : (n : ℝ) * Real.pi ≠ 0 := mul_ne_zero hn' hpi
  constructor
  · intro h
    have hdiv : (Φ n - 2 * Real.pi * f * τ n) / ((n : ℝ) * Real.pi) = Real.sin θ := by
      rw [h, mul_div_cancel_left₀ _ hnpi]
    rw [← hdiv, sub_div]
    congr 1
    calc
      2 * Real.pi * f * τ n / ((n : ℝ) * Real.pi) =
          (2 * τ n * f * Real.pi) / ((n : ℝ) * Real.pi) := by ring
      _ = (2 * τ n * f) / (n : ℝ) := mul_div_mul_right (2 * τ n * f) (n : ℝ) hpi
      _ = (2 * τ n / (n : ℝ)) * f := by ring
  · intro h
    rw [h]
    field_simp [hn', hpi]

/-- Equivalence of the additive frequency-space phase-matching locus
$\Phi_n + 2\pi f \tau_n = n \pi \sin(\theta)$ with the affine line equation
$\sin(\theta) = \frac{\Phi_n}{n\pi} + \frac{2\tau_n}{n} f$ in $(f, \sin\theta)$-space for
$n \neq 0$. -/
theorem dpaLinearPhase_eq_steering_iff (Φ τ : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) (f θ : ℝ) :
    dpaLinearPhase Φ τ n f = (n : ℝ) * Real.pi * Real.sin θ ↔
      Real.sin θ = Φ n / ((n : ℝ) * Real.pi) + (2 * τ n / (n : ℝ)) * f := by
  have h := dpaFourierPhaseMatch_iff_sin_eq Φ (fun m ↦ -τ m) hn f θ
  simpa [dpaLinearPhase, sub_neg_eq_add, neg_div] using h

/-! ### Beamforming Gain, Triangle-Inequality Bound & Coherent Achievement -/

/-- DPA frequency-direction beamforming response
$G(f, \theta) = \sum_{n=0}^{N-1} e^{j(\Phi_n + 2\pi f \tau_n)} e^{-j n \pi \sin(\theta)}$
across an $N$-element uniform linear array. -/
noncomputable def dpaBeamformingGain (N : ℕ) (Φ τ : ℕ → ℝ) (f θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, dpaFreqWeight Φ τ f n * steeringVector θ n

theorem dpaBeamformingGain_def (N : ℕ) (Φ τ : ℕ → ℝ) (f θ : ℝ) :
    dpaBeamformingGain N Φ τ f θ =
      ∑ n ∈ Finset.range N, dpaFreqWeight Φ τ f n * steeringVector θ n :=
  rfl

/-- General array gain sum $\sum_{n=0}^{N-1} e^{j h(n, f)} e^{-j \Phi^{\mathrm{ant}}(n, f)}$
comparing a per-antenna phase profile $h(n, f)$ against a target antenna phase profile
$\Phi^{\mathrm{ant}}(n, f)$. -/
noncomputable def phaseProfileGain (N : ℕ) (h Φant : ℕ → ℝ → ℝ) (f : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N,
    Complex.exp (Complex.I * (h n f : ℂ)) * Complex.exp (-Complex.I * (Φant n f : ℂ))

theorem phaseProfileGain_def (N : ℕ) (h Φant : ℕ → ℝ → ℝ) (f : ℝ) :
    phaseProfileGain N h Φant f =
      ∑ n ∈ Finset.range N,
        Complex.exp (Complex.I * (h n f : ℂ)) * Complex.exp (-Complex.I * (Φant n f : ℂ)) :=
  rfl

theorem dpaBeamformingGain_eq_phaseProfileGain (N : ℕ) (Φ τ : ℕ → ℝ) (f θ : ℝ) :
    dpaBeamformingGain N Φ τ f θ =
      phaseProfileGain N (dpaLinearPhase Φ τ)
        (fun n _ ↦ (n : ℝ) * Real.pi * Real.sin θ) f :=
  rfl

/-- Triangle-inequality upper bound on the general phase-profile beamforming gain:
$\left\|\sum_{n=0}^{N-1} e^{j h(n, f)} e^{-j \Phi^{\mathrm{ant}}(n, f)}\right\| \le N$. -/
theorem norm_phaseProfileGain_le (N : ℕ) (h Φant : ℕ → ℝ → ℝ) (f : ℝ) :
    ‖phaseProfileGain N h Φant f‖ ≤ (N : ℝ) := by
  unfold phaseProfileGain
  refine (norm_sum_le (Finset.range N) _).trans ?_
  have hunit : ∀ n ∈ Finset.range N,
      ‖Complex.exp (Complex.I * (h n f : ℂ)) *
        Complex.exp (-Complex.I * (Φant n f : ℂ))‖ = (1 : ℝ) := by
    intro n _
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal]
    have h2 : ‖Complex.exp (-Complex.I * (Φant n f : ℂ))‖ = 1 := by
      have hneg : -Complex.I * (Φant n f : ℂ) = Complex.I * ((-Φant n f : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hneg]
      exact Complex.norm_exp_I_mul_ofReal _
    rw [h2, mul_one]
  rw [Finset.sum_congr rfl hunit, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Triangle-inequality upper bound $\|G(f, \theta)\| \le N$ on the DPA beamforming gain across
$N$ antennas. -/
theorem norm_dpaBeamformingGain_le (N : ℕ) (Φ τ : ℕ → ℝ) (f θ : ℝ) :
    ‖dpaBeamformingGain N Φ τ f θ‖ ≤ (N : ℝ) := by
  rw [dpaBeamformingGain_eq_phaseProfileGain]
  exact norm_phaseProfileGain_le N _ _ f

/-- Squared-gain upper bound $\|G(f, \theta)\|^2 \le N^2$ on the DPA beamforming power. -/
theorem norm_sq_dpaBeamformingGain_le (N : ℕ) (Φ τ : ℕ → ℝ) (f θ : ℝ) :
    ‖dpaBeamformingGain N Φ τ f θ‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
  have hle := norm_dpaBeamformingGain_le N Φ τ f θ
  have hnonneg : 0 ≤ ‖dpaBeamformingGain N Φ τ f θ‖ := norm_nonneg _
  nlinarith

/-- When the linear phase $h(n, f)$ matches the target phase $\Phi^{\mathrm{ant}}(n, f)$ up to an
integer multiple of $2\pi$ at every antenna $n < N$, each antenna contributes unit phasor $1$ and
the array gain achieves its maximum value $N$. -/
theorem phaseProfileGain_eq_of_phase_wrap (N : ℕ) (h Φant : ℕ → ℝ → ℝ) (f : ℝ)
    (k : ℕ → ℤ)
    (hmatch : ∀ n < N, h n f = Φant n f + (k n : ℝ) * (2 * Real.pi)) :
    phaseProfileGain N h Φant f = (N : ℂ) := by
  unfold phaseProfileGain
  have hterm : ∀ n ∈ Finset.range N,
      Complex.exp (Complex.I * (h n f : ℂ)) *
        Complex.exp (-Complex.I * (Φant n f : ℂ)) = (1 : ℂ) := by
    intro n hn
    rw [Finset.mem_range] at hn
    rw [← Complex.exp_add]
    have hexp : Complex.I * (h n f : ℂ) + -Complex.I * (Φant n f : ℂ) =
        (k n : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      have hm := hmatch n hn
      calc
        Complex.I * (h n f : ℂ) + -Complex.I * (Φant n f : ℂ) =
            Complex.I * ((h n f - Φant n f : ℝ) : ℂ) := by
          push_cast
          ring
        _ = Complex.I * (((k n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
          rw [hm, add_sub_cancel_left]
        _ = (k n : ℂ) * (2 * ↑Real.pi * Complex.I) := by
          push_cast
          ring
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Coherent beamforming achievement: when $\Phi_n + 2\pi f \tau_n = n \pi \sin(\theta) + 2\pi k_n$
for all $n < N$, the DPA beamforming gain at $(f, \theta)$ equals $N$. -/
theorem dpaBeamformingGain_eq_of_phase_match (N : ℕ) (Φ τ : ℕ → ℝ) (f θ : ℝ)
    (k : ℕ → ℤ)
    (hmatch : ∀ n < N,
      dpaLinearPhase Φ τ n f = (n : ℝ) * Real.pi * Real.sin θ + (k n : ℝ) * (2 * Real.pi)) :
    dpaBeamformingGain N Φ τ f θ = (N : ℂ) := by
  rw [dpaBeamformingGain_eq_phaseProfileGain]
  exact phaseProfileGain_eq_of_phase_wrap N _ _ f k hmatch

/-! ### Phased Array, TTD Rainbow Array & Uniform Delay-Shift Invariance -/

/-- A traditional phased array ($\tau_n = 0$) produces a strictly frequency-independent beamforming
response: $G(f_1, \theta) = G(f_2, \theta)$ for all frequencies $f_1, f_2$. -/
theorem dpaBeamformingGain_phasedArray_freq_indep (N : ℕ) (Φ : ℕ → ℝ) (f₁ f₂ θ : ℝ) :
    dpaBeamformingGain N Φ (fun _ ↦ 0) f₁ θ = dpaBeamformingGain N Φ (fun _ ↦ 0) f₂ θ := by
  unfold dpaBeamformingGain dpaFreqWeight dpaLinearPhase
  simp

/-- Steering a phased array ($\tau_n = 0$) with $\Phi_n = n \pi \sin(\theta_0)$ achieves full
coherent gain $N$ along direction $\theta_0$ at every frequency $f$. -/
theorem dpaBeamformingGain_phasedArray_coherent (N : ℕ) (θ₀ f : ℝ) :
    dpaBeamformingGain N (fun n ↦ (n : ℝ) * Real.pi * Real.sin θ₀) (fun _ ↦ 0) f θ₀ = (N : ℂ) := by
  refine dpaBeamformingGain_eq_of_phase_match N _ _ f θ₀ (fun _ ↦ 0) ?_
  intro n _
  simp [dpaLinearPhase]

/-- A pure true-time delay (TTD) array ($\Phi_n = 0$, $\tau_n = n / B$) produces a frequency-space
rainbow response, achieving full coherent gain $N$ along the linear locus
$\sin(\theta) = 2 f / B$. -/
theorem dpaBeamformingGain_ttd_coherent_on_rainbow (N : ℕ) {B : ℝ} (hB : B ≠ 0) (f θ : ℝ)
    (hlocus : Real.sin θ = 2 * f / B) :
    dpaBeamformingGain N (fun _ ↦ 0) (ttdDelay B) f θ = (N : ℂ) := by
  refine dpaBeamformingGain_eq_of_phase_match N _ _ f θ (fun _ ↦ 0) ?_
  intro n _
  simp only [dpaLinearPhase, ttdDelay, hlocus, Int.cast_zero, zero_mul, add_zero, zero_add]
  field_simp [hB]

/-- Adding a constant delay offset $\Delta\tau$ to every antenna multiplies the DPA beamforming
response $G(f, \theta)$ by the global unit-modulus factor $e^{j 2\pi f \Delta\tau}$. -/
theorem dpaBeamformingGain_add_const_delay (N : ℕ) (Φ τ : ℕ → ℝ) (Δτ f θ : ℝ) :
    dpaBeamformingGain N Φ (fun n ↦ τ n + Δτ) f θ =
      Complex.exp (Complex.I * ((2 * Real.pi * f * Δτ : ℝ) : ℂ)) *
        dpaBeamformingGain N Φ τ f θ := by
  unfold dpaBeamformingGain
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n _
  unfold dpaFreqWeight dpaLinearPhase
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- A constant causal delay shift $\Delta\tau$ added uniformly to all antennas preserves the
beamforming gain magnitude $\|G(f, \theta)\|$. -/
@[simp]
theorem norm_dpaBeamformingGain_add_const_delay (N : ℕ) (Φ τ : ℕ → ℝ) (Δτ f θ : ℝ) :
    ‖dpaBeamformingGain N Φ (fun n ↦ τ n + Δτ) f θ‖ =
      ‖dpaBeamformingGain N Φ τ f θ‖ := by
  rw [dpaBeamformingGain_add_const_delay, norm_mul,
    Complex.norm_exp_I_mul_ofReal (2 * Real.pi * f * Δτ), one_mul]

end Papers.arxiv_2301_10950
