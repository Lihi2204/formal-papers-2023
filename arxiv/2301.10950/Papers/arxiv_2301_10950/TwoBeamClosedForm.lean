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

public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2301_10950.ArrayModel
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Closed-Form Two-Beam Delay and Phase Synthesis for Delay-Phased Arrays

This module formalizes the symmetric two-beam closed-form delay and phase synthesis, delay-range
analysis, and continuous $L^2([-B/2, B/2])$ line-fitting optimality from Sections 3.2, 4.2, and
Appendix A.1 (`th:2beamcase`) of `arXiv:2301.10950v1`.

## Main declarations

* `Papers.arxiv_2301_10950.twoBeamTargetStepPhase`: phase-wrapped target antenna step phase
  $\Phi^{\mathrm{ant}}(n, f)$ for two equal-bandwidth beams at directions $-\theta_0$ and
  $+\theta_0$.
* `Papers.arxiv_2301_10950.twoBeam_exact_linear_match_iff`,
  `Papers.arxiv_2301_10950.twoBeam_exact_phasor_match_imp`: impossibility of exact zero-error
  linear frequency-phase matching for distinct beams across $[-B/2, B/2]$.
* `Papers.arxiv_2301_10950.twoBeamUnshiftedDelay`, `Papers.arxiv_2301_10950.twoBeamDelay`,
  `Papers.arxiv_2301_10950.twoBeamRawPhase`, `Papers.arxiv_2301_10950.twoBeamPhase`:
  closed-form per-antenna delays and phases stated via Mathlib's canonical `round` and `toIcoMod`.
* `Papers.arxiv_2301_10950.twoBeamDelay_eq_unshifted_add`,
  `Papers.arxiv_2301_10950.twoBeamDelay_mem_Ico`,
  `Papers.arxiv_2301_10950.twoBeamDelay_lt_ttdDelayRange`: equivalence of the causal offset
  $\tau'_n + \frac{3}{4B}$ with the modulo-$\frac{3}{2B}$ closed form, antenna-independent delay
  bound $\tau_n \in [0, \frac{3}{2B})$, and strict improvement over the $N$-dependent TTD range.
* `Papers.arxiv_2301_10950.twoBeamL2Error`, `Papers.arxiv_2301_10950.twoBeamL2Error_eq`,
  `Papers.arxiv_2301_10950.twoBeamL2Error_min`: genuine Lebesgue interval-integral
  $L^2([-B/2, B/2])$ line-fitting objective, exact orthogonal decomposition, and joint global
  optimality over all $(\Phi, \tau') \in \mathbb{R}^2$ and all wrapping integers $k \in \mathbb{Z}$.

## Source correspondence

* `sec:design` (`3_hardware_design.tex:70-75`): `twoBeamDelay_mem_Ico`,
  `twoBeamDelay_lt_ttdDelayRange`, `twoBeamDelay_bound_400MHz_ns`.
* `eq:tau_closed`, `eq:phase_closed` (`4_software_design.tex:38-45`):
  `twoBeamDelay`, `twoBeamPhase`.
* `app:proof`, `th:2beamcase`, `eq:tau_closed_proof`, `eq:phase_closed_proof`, `eq:phase_derive`,
  `eq:tau_derive_noshift`, `eq:tau_derive` (`9_appendix.tex:30-371`):
  `twoBeamTargetStepPhase`, `exp_twoBeamTargetStepPhase_eq`, `twoBeam_exact_linear_match_iff`,
  `twoBeam_exact_phasor_match_imp`, `twoBeamStepSize_mem_Ico_iff`, `twoBeamUnshiftedDelay`,
  `twoBeamDelay`, `twoBeamRawPhase`, `twoBeamPhase`, `twoBeamDelay_eq_unshifted_add`,
  `norm_dpaBeamformingGain_twoBeam_eq_unshifted`, `twoBeamL2Error`, `twoBeamL2Error_eq`,
  `twoBeamL2Error_min`, `twoBeamL2Error_min_unique_of_not_half_int`.

## Formalization Notes

In `arXiv:2301.10950v1` (`9_appendix.tex:350`), the proof of Theorem 1 states that the integer $k$
minimizing the line-fitting error is unique without excluding half-integers
$n\sin(\theta_0) \in \mathbb{Z} + 1/2$. At $n = 1$, $\theta_0 = \pi / 6$, both $k = 0$ and $k = 1$
achieve the identical global minimum continuous $L^2$ error
(`twoBeamL2Error_min_not_unique_at_half_int`); joint uniqueness holds whenever
$n\sin(\theta_0) \notin \mathbb{Z} + 1/2$ (`twoBeamL2Error_min_unique_of_not_half_int`). See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2301_10950

open scoped BigOperators

/-! ### Target Step Phase and Impossibility of Zero-Error Linear Matching -/

/-- Phase-wrapped target antenna step phase $\Phi^{\mathrm{ant}}(n, f)$ for the symmetric two-beam
configuration at directions $-\theta_0$ (for $f \le 0$) and $+\theta_0$ (for $f > 0$), wrapped by
$2\pi k$ on the lower half-band. -/
noncomputable def twoBeamTargetStepPhase (θ₀ : ℝ) (k : ℤ) (n : ℕ) (f : ℝ) : ℝ :=
  if f ≤ 0 then (k : ℝ) * (2 * Real.pi) - (n : ℝ) * Real.pi * Real.sin θ₀
  else (n : ℝ) * Real.pi * Real.sin θ₀

theorem twoBeamTargetStepPhase_def (θ₀ : ℝ) (k : ℤ) (n : ℕ) (f : ℝ) :
    twoBeamTargetStepPhase θ₀ k n f =
      if f ≤ 0 then (k : ℝ) * (2 * Real.pi) - (n : ℝ) * Real.pi * Real.sin θ₀
      else (n : ℝ) * Real.pi * Real.sin θ₀ :=
  rfl

/-- Adding $2\pi k$ to the lower half-band of $\Phi^{\mathrm{ant}}(n, f)$ preserves the complex
steering phasor $e^{j \Phi^{\mathrm{ant}}(n, f)}$. -/
@[simp]
theorem exp_twoBeamTargetStepPhase_eq (θ₀ : ℝ) (k : ℤ) (n : ℕ) (f : ℝ) :
    Complex.exp (Complex.I * (twoBeamTargetStepPhase θ₀ k n f : ℂ)) =
      Complex.exp (Complex.I * (twoBeamTargetStepPhase θ₀ 0 n f : ℂ)) := by
  unfold twoBeamTargetStepPhase
  split_ifs with hf
  · have hsplit :
        Complex.I * (((k : ℝ) * (2 * Real.pi) - (n : ℝ) * Real.pi * Real.sin θ₀ : ℝ) : ℂ) =
          Complex.I * ((((0 : ℤ) : ℝ) * (2 * Real.pi) -
            (n : ℝ) * Real.pi * Real.sin θ₀ : ℝ) : ℂ) +
            (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rfl

/-- Exact linear phase matching $h(n, f) = \Phi^{\mathrm{ant}}_k(n, f)$ across the full band
$f \in [-B/2, B/2]$ ($B > 0$) is possible if and only if the step jump vanishes, i.e.,
$n \sin(\theta_0) = k$. In particular, without phase wrapping ($k = 0$) and for $n \ge 1$, exact
matching requires $\sin(\theta_0) = 0$ (the two beams coincide). -/
theorem twoBeam_exact_linear_match_iff {B : ℝ} (hB : 0 < B) (θ₀ : ℝ) (k : ℤ) (n : ℕ) :
    (∃ Φ τ' : ℝ, ∀ f ∈ Set.Icc (-B / 2) (B / 2),
        Φ + 2 * Real.pi * f * τ' = twoBeamTargetStepPhase θ₀ k n f) ↔
      (n : ℝ) * Real.sin θ₀ = (k : ℝ) := by
  constructor
  · rintro ⟨Φ, τ', hmatch⟩
    have h0 := hmatch 0 ⟨by linarith, by linarith⟩
    have hneg := hmatch (-B / 2) ⟨le_rfl, by linarith⟩
    have hpos := hmatch (B / 2) ⟨by linarith, le_rfl⟩
    have h0' : Φ = (k : ℝ) * (2 * Real.pi) - (n : ℝ) * Real.pi * Real.sin θ₀ := by
      simpa [twoBeamTargetStepPhase] using h0
    have hneg' : Φ + 2 * Real.pi * (-B / 2) * τ' =
        (k : ℝ) * (2 * Real.pi) - (n : ℝ) * Real.pi * Real.sin θ₀ := by
      have hle : -B / 2 ≤ 0 := by linarith
      simpa [twoBeamTargetStepPhase, hle] using hneg
    have hpos' : Φ + 2 * Real.pi * (B / 2) * τ' = (n : ℝ) * Real.pi * Real.sin θ₀ := by
      have hgt : ¬ (B / 2 ≤ 0) := by linarith
      simpa [twoBeamTargetStepPhase, hgt] using hpos
    have hτ : τ' = 0 := by
      have hmul : Real.pi * B * τ' = 0 := by linarith
      have hpiB : Real.pi * B ≠ 0 := mul_ne_zero Real.pi_ne_zero hB.ne'
      exact (mul_eq_zero.mp hmul).resolve_left hpiB
    have hstep : 2 * Real.pi * ((n : ℝ) * Real.sin θ₀ - (k : ℝ)) = 0 := by
      rw [hτ] at hpos'
      linarith
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp hstep).resolve_left h2pi)
  · intro hnk
    refine ⟨(n : ℝ) * Real.pi * Real.sin θ₀, 0, fun f _ ↦ ?_⟩
    unfold twoBeamTargetStepPhase
    split_ifs
    · have hphi : (k : ℝ) * (2 * Real.pi) = 2 * ((n : ℝ) * Real.pi * Real.sin θ₀) := by
        rw [← hnk]
        ring
      linarith
    · ring

/-- Even modulo $2\pi$, exact phasor matching $e^{j(\Phi + 2\pi f \tau')} =
e^{j \Phi^{\mathrm{ant}}(n, f)}$ for all $f \in [-B/2, B/2]$ ($B > 0$) forces
$n \sin(\theta_0) \in \mathbb{Z}$ by continuity at $f = 0$. Consequently, for antenna $n = 1$ and
distinct non-endfire beams ($|\sin\theta_0| < 1$, $\sin\theta_0 \neq 0$), zero-error matching is
impossible. -/
theorem twoBeam_exact_phasor_match_imp {B : ℝ} (hB : 0 < B) (θ₀ : ℝ) (n : ℕ)
    (Φ τ' : ℝ)
    (hmatch : ∀ f ∈ Set.Icc (-B / 2) (B / 2),
      Complex.exp (Complex.I * ((Φ + 2 * Real.pi * f * τ' : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (twoBeamTargetStepPhase θ₀ 0 n f : ℂ))) :
    ∃ k : ℤ, (n : ℝ) * Real.sin θ₀ = (k : ℝ) := by
  let g : ℝ → ℂ := fun f ↦ Complex.exp (Complex.I * ((Φ + 2 * Real.pi * f * τ' : ℝ) : ℂ))
  have hcont : Continuous g := by
    refine Complex.continuous_exp.comp ?_
    refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
    fun_prop
  have hlim_g : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ f in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      g f = Complex.exp (Complex.I * (((n : ℝ) * Real.pi * Real.sin θ₀ : ℝ) : ℂ)) := by
    have hmem : Set.Ioo (0 : ℝ) (B / 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (by linarith)
    filter_upwards [hmem] with f hf
    have hIcc : f ∈ Set.Icc (-B / 2) (B / 2) := ⟨by linarith [hf.1], hf.2.le⟩
    have hgt : ¬ (f ≤ 0) := not_le.mpr hf.1
    simpa [g, twoBeamTargetStepPhase, hgt] using hmatch f hIcc
  have hlim_const :
      Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Complex.exp (Complex.I * (((n : ℝ) * Real.pi * Real.sin θ₀ : ℝ) : ℂ)))) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have heq : g 0 = Complex.exp (Complex.I * (((n : ℝ) * Real.pi * Real.sin θ₀ : ℝ) : ℂ)) :=
    tendsto_nhds_unique hlim_g hlim_const
  have hg0 : g 0 = Complex.exp (Complex.I * (-((n : ℝ) * Real.pi * Real.sin θ₀ : ℝ) : ℂ)) := by
    simpa [g, twoBeamTargetStepPhase] using hmatch 0 ⟨by linarith, by linarith⟩
  have h2eq :
      Complex.exp (Complex.I * (((n : ℝ) * Real.pi * Real.sin θ₀ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (-((n : ℝ) * Real.pi * Real.sin θ₀ : ℝ) : ℂ)) :=
    heq.symm.trans hg0
  have h1 :
      Complex.exp (((n : ℝ) * Real.sin θ₀ : ℂ) * (2 * ↑Real.pi * Complex.I)) = 1 := by
    have harg :
        ((n : ℝ) * Real.sin θ₀ : ℂ) * (2 * ↑Real.pi * Complex.I) =
          Complex.I * (((n : ℝ) * Real.pi * Real.sin θ₀ : ℝ) : ℂ) -
            Complex.I * (-((n : ℝ) * Real.pi * Real.sin θ₀ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.exp_sub, h2eq, div_self (Complex.exp_ne_zero _)]
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hcast : (((n : ℝ) * Real.sin θ₀ : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
    have hk' : (((n : ℝ) * Real.sin θ₀ : ℝ) : ℂ) * (2 * ↑Real.pi * Complex.I) =
        ((k : ℝ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      simpa using hk
    exact mul_right_cancel₀ h2piI hk'
  exact ⟨k, Complex.ofReal_injective hcast⟩

/-- Step jump $\phi - (-\phi + 2\pi k) = 2 n \pi \sin(\theta_0) - 2\pi k$ of the wrapped two-beam
step phase at $f = 0$ lies in $[-\pi, \pi)$ if and only if
$k = \mathrm{round}(n \sin(\theta_0))$. -/
theorem twoBeamStepSize_mem_Ico_iff (θ₀ : ℝ) (n : ℕ) (k : ℤ) :
    (-Real.pi ≤
        (n : ℝ) * Real.pi * Real.sin θ₀ -
          (-((n : ℝ) * Real.pi * Real.sin θ₀) + (k : ℝ) * (2 * Real.pi)) ∧
      (n : ℝ) * Real.pi * Real.sin θ₀ -
          (-((n : ℝ) * Real.pi * Real.sin θ₀) + (k : ℝ) * (2 * Real.pi)) <
        Real.pi) ↔
      k = round ((n : ℝ) * Real.sin θ₀) := by
  rw [eq_comm, round_eq_iff, Set.mem_Ico]
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ((k : ℝ) - 1 / 2) * (2 * Real.pi) ≤ ((n : ℝ) * Real.sin θ₀) * (2 * Real.pi) := by
      linarith
    have h2' : ((n : ℝ) * Real.sin θ₀) * (2 * Real.pi) < ((k : ℝ) + 1 / 2) * (2 * Real.pi) := by
      linarith
    exact ⟨le_of_mul_le_mul_right h1' h2pi, lt_of_mul_lt_mul_right h2' h2pi.le⟩
  · rintro ⟨h1, h2⟩
    have h1' := mul_le_mul_of_nonneg_right h1 h2pi.le
    have h2' := mul_lt_mul_of_pos_right h2 h2pi
    constructor <;> linarith

/-! ### Closed-Form Two-Beam Delays, Phases, and Antenna-Independent Delay Range -/

/-- Unshifted closed-form delay
$\tau'_n = \frac{3}{2B}(n \sin(\theta_0) - \mathrm{round}(n \sin(\theta_0)))$
for the symmetric two-beam case before adding the causal offset $\frac{3}{4B}$. -/
noncomputable def twoBeamUnshiftedDelay (B θ₀ : ℝ) (n : ℕ) : ℝ :=
  (3 / (2 * B)) * ((n : ℝ) * Real.sin θ₀ - (round ((n : ℝ) * Real.sin θ₀) : ℝ))

theorem twoBeamUnshiftedDelay_def (B θ₀ : ℝ) (n : ℕ) :
    twoBeamUnshiftedDelay B θ₀ n =
      (3 / (2 * B)) * ((n : ℝ) * Real.sin θ₀ - (round ((n : ℝ) * Real.sin θ₀) : ℝ)) :=
  rfl

/-- Closed-form causal delay
$\tau_n = \left(\frac{3}{2B}n\sin(\theta_0) + \frac{3}{4B}\right) \bmod \frac{3}{2B}$
for the symmetric two-beam case with bandwidth $B > 0$, defined via Mathlib's canonical
`toIcoMod` modulo reduction into $[0, \frac{3}{2B})$. -/
noncomputable def twoBeamDelay {B : ℝ} (hB : 0 < B) (θ₀ : ℝ) (n : ℕ) : ℝ :=
  toIcoMod (show 0 < 3 / (2 * B) by positivity) 0
    ((3 / (2 * B)) * ((n : ℝ) * Real.sin θ₀) + 3 / (4 * B))

theorem twoBeamDelay_def {B : ℝ} (hB : 0 < B) (θ₀ : ℝ) (n : ℕ) :
    twoBeamDelay hB θ₀ n =
      toIcoMod (show 0 < 3 / (2 * B) by positivity) 0
        ((3 / (2 * B)) * ((n : ℝ) * Real.sin θ₀) + 3 / (4 * B)) :=
  rfl

/-- Unwrapped closed-form phase $\Phi_n = \mathrm{round}(n \sin(\theta_0))\pi$ for the symmetric
two-beam case. -/
noncomputable def twoBeamRawPhase (θ₀ : ℝ) (n : ℕ) : ℝ :=
  (round ((n : ℝ) * Real.sin θ₀) : ℝ) * Real.pi

theorem twoBeamRawPhase_def (θ₀ : ℝ) (n : ℕ) :
    twoBeamRawPhase θ₀ n = (round ((n : ℝ) * Real.sin θ₀) : ℝ) * Real.pi :=
  rfl

/-- Closed-form modulo-$2\pi$ phase $\Phi_n = \mathrm{round}(n \sin(\theta_0))\pi \bmod 2\pi$ in
$[0, 2\pi)$ for the symmetric two-beam case. -/
noncomputable def twoBeamPhase (θ₀ : ℝ) (n : ℕ) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (twoBeamRawPhase θ₀ n)

theorem twoBeamPhase_def (θ₀ : ℝ) (n : ℕ) :
    twoBeamPhase θ₀ n = toIcoMod Real.two_pi_pos 0 (twoBeamRawPhase θ₀ n) :=
  rfl

/-- The unshifted delay $\tau'_n$ lies in the symmetric interval $[-\frac{3}{4B}, \frac{3}{4B})$. -/
theorem twoBeamUnshiftedDelay_mem_Ico {B : ℝ} (hB : 0 < B) (θ₀ : ℝ) (n : ℕ) :
    twoBeamUnshiftedDelay B θ₀ n ∈ Set.Ico (-3 / (4 * B)) (3 / (4 * B)) := by
  have hmem := (round_eq_iff (x := (n : ℝ) * Real.sin θ₀)
    (n := round ((n : ℝ) * Real.sin θ₀))).mp rfl
  have h1 : -(1 / 2 : ℝ) ≤ (n : ℝ) * Real.sin θ₀ - (round ((n : ℝ) * Real.sin θ₀) : ℝ) := by
    linarith [hmem.1]
  have h2 : (n : ℝ) * Real.sin θ₀ - (round ((n : ℝ) * Real.sin θ₀) : ℝ) < 1 / 2 := by
    linarith [hmem.2]
  have hscale : 0 < 3 / (2 * B) := by positivity
  unfold twoBeamUnshiftedDelay
  constructor
  · have hm := mul_le_mul_of_nonneg_left h1 hscale.le
    have heq : (3 / (2 * B)) * (-(1 / 2 : ℝ)) = -3 / (4 * B) := by ring
    linarith
  · have hm := mul_lt_mul_of_pos_left h2 hscale
    have heq : (3 / (2 * B)) * (1 / 2 : ℝ) = 3 / (4 * B) := by ring
    linarith

/-- Exact equivalence between the causally shifted rounding formula
$\tau'_n + \frac{3}{4B} =
\frac{3}{2B}(n\sin\theta_0 - \mathrm{round}(n\sin\theta_0)) + \frac{3}{4B}$
and the closed-form modulo formula
$\tau_n = (\frac{3}{2B}n\sin\theta_0 + \frac{3}{4B}) \bmod \frac{3}{2B}$. -/
theorem twoBeamDelay_eq_unshifted_add {B : ℝ} (hB : 0 < B) (θ₀ : ℝ) (n : ℕ) :
    twoBeamDelay hB θ₀ n = twoBeamUnshiftedDelay B θ₀ n + 3 / (4 * B) := by
  unfold twoBeamDelay
  rw [toIcoMod_eq_iff]
  obtain ⟨hlo, hhi⟩ := twoBeamUnshiftedDelay_mem_Ico hB θ₀ n
  have h0 : -3 / (4 * B) + 3 / (4 * B) = 0 := by ring
  have htop : 3 / (4 * B) + 3 / (4 * B) = 3 / (2 * B) := by ring
  refine ⟨⟨by linarith, by linarith⟩, round ((n : ℝ) * Real.sin θ₀), ?_⟩
  unfold twoBeamUnshiftedDelay
  rw [zsmul_eq_mul]
  ring

/-- Antenna-independent delay range bound: for every antenna index $n \in \mathbb{N}$ and
bandwidth $B > 0$, $\tau_n \in [0, \frac{3}{2B})$. -/
theorem twoBeamDelay_mem_Ico {B : ℝ} (hB : 0 < B) (θ₀ : ℝ) (n : ℕ) :
    twoBeamDelay hB θ₀ n ∈ Set.Ico 0 (3 / (2 * B)) :=
  toIcoMod_mem_Ico' _ _

theorem twoBeamDelay_nonneg {B : ℝ} (hB : 0 < B) (θ₀ : ℝ) (n : ℕ) :
    0 ≤ twoBeamDelay hB θ₀ n :=
  (twoBeamDelay_mem_Ico hB θ₀ n).1

theorem twoBeamDelay_lt {B : ℝ} (hB : 0 < B) (θ₀ : ℝ) (n : ℕ) :
    twoBeamDelay hB θ₀ n < 3 / (2 * B) :=
  (twoBeamDelay_mem_Ico hB θ₀ n).2

/-- For any array with $N \ge 3$ antennas and bandwidth $B > 0$, the DPA two-beam delay
$\tau_n < \frac{3}{2B}$ is strictly smaller than the TTD array delay range
$\tau_{N-1}^{\mathrm{TTD}} - \tau_0^{\mathrm{TTD}} = \frac{N-1}{B}$. -/
theorem twoBeamDelay_lt_ttdDelayRange {B : ℝ} (hB : 0 < B) {N : ℕ} (hN : 3 ≤ N)
    (θ₀ : ℝ) (n : ℕ) :
    twoBeamDelay hB θ₀ n < ttdDelayRange B N := by
  refine (twoBeamDelay_lt hB θ₀ n).trans_le ?_
  rw [ttdDelayRange_eq]
  have hN' : (2 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_sub_one_of_lt hN
  calc
    3 / (2 * B) = (3 / 2 : ℝ) / B := by ring
    _ ≤ (2 : ℝ) / B := div_le_div_of_nonneg_right (by norm_num) hB.le
    _ ≤ ((N - 1 : ℕ) : ℝ) / B := div_le_div_of_nonneg_right hN' hB.le

/-- At bandwidth $B = 0.4\text{ GHz}$ ($400\text{ MHz}$), the maximum two-beam DPA delay bound is
$\frac{3}{2B} = 3.75\text{ ns}$. -/
theorem twoBeamDelay_bound_400MHz_ns (θ₀ : ℝ) (n : ℕ) :
    twoBeamDelay (show (0 : ℝ) < 4 / 10 by norm_num) θ₀ n < 375 / 100 := by
  have hlt := twoBeamDelay_lt (show (0 : ℝ) < 4 / 10 by norm_num) θ₀ n
  norm_num at hlt ⊢
  exact hlt

/-- The modulo-$2\pi$ closed-form phase `twoBeamPhase θ₀ n` lies in $[0, 2\pi)$. -/
theorem twoBeamPhase_mem_Ico (θ₀ : ℝ) (n : ℕ) :
    twoBeamPhase θ₀ n ∈ Set.Ico 0 (2 * Real.pi) :=
  toIcoMod_mem_Ico' Real.two_pi_pos _

/-- Reducing `twoBeamRawPhase θ₀ n` modulo $2\pi$ preserves the complex phase weight
$e^{j\Phi_n}$. -/
@[simp]
theorem exp_twoBeamPhase_eq (θ₀ : ℝ) (n : ℕ) :
    Complex.exp (Complex.I * (twoBeamPhase θ₀ n : ℂ)) =
      Complex.exp (Complex.I * (twoBeamRawPhase θ₀ n : ℂ)) := by
  unfold twoBeamPhase
  set m : ℤ := toIcoDiv Real.two_pi_pos 0 (twoBeamRawPhase θ₀ n)
  have hsub : twoBeamRawPhase θ₀ n - (m : ℝ) * (2 * Real.pi) =
      toIcoMod Real.two_pi_pos 0 (twoBeamRawPhase θ₀ n) := by
    simp [m, ← zsmul_eq_mul, self_sub_toIcoDiv_zsmul]
  rw [← hsub]
  have hsplit :
      Complex.I * ((twoBeamRawPhase θ₀ n - (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
        Complex.I * (twoBeamRawPhase θ₀ n : ℂ) +
          ((-m : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Because adding the constant causal shift $\frac{3}{4B}$ across all antennas and reducing
$\Phi_n$ modulo $2\pi$ preserve the beamforming gain magnitude, the causal closed-form parameters
$(\Phi_n, \tau_n)$ achieve the exact same array gain magnitude $\|G(f, \theta)\|$ as the unshifted
line-fit parameters $(\mathrm{round}(n\sin\theta_0)\pi, \tau'_n)$. -/
theorem norm_dpaBeamformingGain_twoBeam_eq_unshifted {B : ℝ} (hB : 0 < B)
    (N : ℕ) (θ₀ f θ : ℝ) :
    ‖dpaBeamformingGain N (twoBeamPhase θ₀) (twoBeamDelay hB θ₀) f θ‖ =
      ‖dpaBeamformingGain N (twoBeamRawPhase θ₀) (twoBeamUnshiftedDelay B θ₀) f θ‖ := by
  have hdelay : twoBeamDelay hB θ₀ = fun n ↦ twoBeamUnshiftedDelay B θ₀ n + 3 / (4 * B) := by
    ext n
    exact twoBeamDelay_eq_unshifted_add hB θ₀ n
  rw [hdelay, norm_dpaBeamformingGain_add_const_delay]
  congr 1
  rw [dpaBeamformingGain_def, dpaBeamformingGain_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [dpaFreqWeight_eq_phasedArrayWeight_mul, dpaFreqWeight_eq_phasedArrayWeight_mul,
    phasedArrayWeight_def, phasedArrayWeight_def, exp_twoBeamPhase_eq]

/-! ### Continuous $L^2([-B/2, B/2])$ Integral Line-Fitting Optimality -/

/-- Exact $L^2$ error integral of the DPA linear phase $h(n, f) = \Phi_n + 2\pi f \tau_n$ against
a constant target phase $\psi$ over any frequency sub-band $[a, b]$. -/
theorem integral_dpaLinearPhase_sub_const_sq (Φ τ : ℕ → ℝ) (n : ℕ) (ψ a b : ℝ) :
    ∫ f in a..b, (dpaLinearPhase Φ τ n f - ψ) ^ 2 =
      (Φ n - ψ) ^ 2 * (b - a) +
        (Φ n - ψ) * (2 * Real.pi * τ n) * (b ^ 2 - a ^ 2) +
        (2 * Real.pi * τ n) ^ 2 * (b ^ 3 - a ^ 3) / 3 := by
  set c : ℝ := Φ n - ψ
  set s : ℝ := 2 * Real.pi * τ n
  have hexpand : ∀ f : ℝ, (dpaLinearPhase Φ τ n f - ψ) ^ 2 =
      (c ^ 2 + (2 * c * s) * f ^ 1) + s ^ 2 * f ^ 2 := by
    intro f
    simp only [dpaLinearPhase_def, c, s]
    ring
  simp_rw [hexpand]
  have hint0 : IntervalIntegrable (fun _ : ℝ ↦ c ^ 2) MeasureTheory.volume a b :=
    (continuous_const : Continuous fun _ : ℝ ↦ c ^ 2).intervalIntegrable a b
  have hint1 : IntervalIntegrable (fun f : ℝ ↦ (2 * c * s) * f ^ 1) MeasureTheory.volume a b :=
    (continuous_const.mul (continuous_pow 1)).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun f : ℝ ↦ s ^ 2 * f ^ 2) MeasureTheory.volume a b :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable a b
  rw [intervalIntegral.integral_add (hint0.add hint1) hint2,
    intervalIntegral.integral_add hint0 hint1,
    intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  norm_num
  ring

/-- Genuine continuous $L^2([-B/2, B/2])$ line-fitting error
$\int_{-B/2}^{B/2} (\Phi + 2\pi f \tau' - \Phi^{\mathrm{ant}}_k(n, f))^2\,df$
between the DPA linear phase and the wrapped symmetric two-beam step phase. -/
noncomputable def twoBeamL2Error (B θ₀ : ℝ) (k : ℤ) (n : ℕ) (Φ τ' : ℝ) : ℝ :=
  ∫ f in (-B / 2)..(B / 2), (Φ + 2 * Real.pi * f * τ' - twoBeamTargetStepPhase θ₀ k n f) ^ 2

theorem twoBeamL2Error_def (B θ₀ : ℝ) (k : ℤ) (n : ℕ) (Φ τ' : ℝ) :
    twoBeamL2Error B θ₀ k n Φ τ' =
      ∫ f in (-B / 2)..(B / 2),
        (Φ + 2 * Real.pi * f * τ' - twoBeamTargetStepPhase θ₀ k n f) ^ 2 :=
  rfl

/-- Orthogonal sum-of-squares decomposition of the continuous $L^2([-B/2, B/2])$ line-fitting
integral for the wrapped symmetric two-beam step phase: for $B > 0$ and fixed $k \in \mathbb{Z}$,
the unique minimizer is $\Phi = k\pi$ and $\tau' = \frac{3}{2B}(n\sin\theta_0 - k)$, leaving
residual $\frac{B}{4}(n\pi\sin\theta_0 - k\pi)^2$. -/
theorem twoBeamL2Error_eq {B : ℝ} (hB : 0 < B) (θ₀ : ℝ) (k : ℤ) (n : ℕ) (Φ τ' : ℝ) :
    let ϕ := (n : ℝ) * Real.pi * Real.sin θ₀
    twoBeamL2Error B θ₀ k n Φ τ' =
      B * (Φ - (k : ℝ) * Real.pi) ^ 2 +
        (Real.pi ^ 2 * B ^ 3 / 3) *
          (τ' - (3 / (2 * B)) * ((n : ℝ) * Real.sin θ₀ - (k : ℝ))) ^ 2 +
        (B / 4) * (ϕ - (k : ℝ) * Real.pi) ^ 2 := by
  intro ϕ
  unfold twoBeamL2Error
  set g : ℝ → ℝ := fun f ↦ (Φ + 2 * Real.pi * f * τ' - twoBeamTargetStepPhase θ₀ k n f) ^ 2
  set gL : ℝ → ℝ := fun f ↦ (dpaLinearPhase (fun _ ↦ Φ) (fun _ ↦ τ') n f -
    ((k : ℝ) * (2 * Real.pi) - ϕ)) ^ 2
  set gR : ℝ → ℝ := fun f ↦ (dpaLinearPhase (fun _ ↦ Φ) (fun _ ↦ τ') n f - ϕ) ^ 2
  have heqL : ∀ f ∈ Set.uIoc (-B / 2) 0, g f = gL f := by
    intro f hf
    rw [Set.uIoc_of_le (by linarith)] at hf
    simp [g, gL, dpaLinearPhase_def, twoBeamTargetStepPhase, hf.2, ϕ]
  have heqR : ∀ f ∈ Set.uIoc 0 (B / 2), g f = gR f := by
    intro f hf
    rw [Set.uIoc_of_le (by linarith)] at hf
    have hgt : ¬ (f ≤ 0) := not_le.mpr hf.1
    simp [g, gR, dpaLinearPhase_def, twoBeamTargetStepPhase, hgt, ϕ]
  have hcL : Continuous gL := by
    simp only [gL, dpaLinearPhase_def]
    fun_prop
  have hcR : Continuous gR := by
    simp only [gR, dpaLinearPhase_def]
    fun_prop
  have hintL_poly : IntervalIntegrable gL MeasureTheory.volume (-B / 2) 0 :=
    hcL.intervalIntegrable (-B / 2) 0
  have hintR_poly : IntervalIntegrable gR MeasureTheory.volume 0 (B / 2) :=
    hcR.intervalIntegrable 0 (B / 2)
  have hintL : IntervalIntegrable g MeasureTheory.volume (-B / 2) 0 :=
    hintL_poly.congr_ae ((MeasureTheory.ae_restrict_mem measurableSet_uIoc).mono fun f hf ↦
      (heqL f hf).symm)
  have hintR : IntervalIntegrable g MeasureTheory.volume 0 (B / 2) :=
    hintR_poly.congr_ae ((MeasureTheory.ae_restrict_mem measurableSet_uIoc).mono fun f hf ↦
      (heqR f hf).symm)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hintL hintR).symm
  have hL : ∫ f in (-B / 2)..(0 : ℝ), g f = ∫ f in (-B / 2)..(0 : ℝ), gL f :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall heqL)
  have hR : ∫ f in (0 : ℝ)..(B / 2), g f = ∫ f in (0 : ℝ)..(B / 2), gR f :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall heqR)
  change ∫ f in (-B / 2)..(B / 2), g f = _
  rw [hsplit, hL, hR]
  dsimp only [gL, gR]
  rw [integral_dpaLinearPhase_sub_const_sq, integral_dpaLinearPhase_sub_const_sq]
  dsimp only [ϕ]
  have hB' : B ≠ 0 := hB.ne'
  field_simp [hB']
  ring

/-- Joint global optimality of the closed-form phase $\Phi_n = \mathrm{round}(n\sin\theta_0)\pi$,
unshifted delay $\tau'_n = \frac{3}{2B}(n\sin\theta_0 - \mathrm{round}(n\sin\theta_0))$, and
wrapping integer $k = \mathrm{round}(n\sin\theta_0)$ for the continuous $L^2([-B/2, B/2])$
line-fitting integral over all $(\Phi, \tau') \in \mathbb{R}^2$ and all $k \in \mathbb{Z}$. -/
theorem twoBeamL2Error_min {B : ℝ} (hB : 0 < B) (θ₀ : ℝ) (n : ℕ)
    (k : ℤ) (Φ τ' : ℝ) :
    let k_opt := round ((n : ℝ) * Real.sin θ₀)
    twoBeamL2Error B θ₀ k_opt n (twoBeamRawPhase θ₀ n) (twoBeamUnshiftedDelay B θ₀ n) ≤
      twoBeamL2Error B θ₀ k n Φ τ' := by
  intro k_opt
  rw [twoBeamL2Error_eq hB θ₀ k_opt n (twoBeamRawPhase θ₀ n) (twoBeamUnshiftedDelay B θ₀ n),
    twoBeamL2Error_eq hB θ₀ k n Φ τ']
  have hΦ : twoBeamRawPhase θ₀ n - (k_opt : ℝ) * Real.pi = 0 := by
    simp [twoBeamRawPhase, k_opt]
  have hτ : twoBeamUnshiftedDelay B θ₀ n -
      (3 / (2 * B)) * ((n : ℝ) * Real.sin θ₀ - (k_opt : ℝ)) = 0 := by
    simp [twoBeamUnshiftedDelay, k_opt]
  rw [hΦ, hτ]
  have hres :
      ((n : ℝ) * Real.pi * Real.sin θ₀ - (k_opt : ℝ) * Real.pi) ^ 2 ≤
        ((n : ℝ) * Real.pi * Real.sin θ₀ - (k : ℝ) * Real.pi) ^ 2 := by
    have h1 : (n : ℝ) * Real.pi * Real.sin θ₀ - (k_opt : ℝ) * Real.pi =
        Real.pi * ((n : ℝ) * Real.sin θ₀ - (k_opt : ℝ)) := by ring
    have h2 : (n : ℝ) * Real.pi * Real.sin θ₀ - (k : ℝ) * Real.pi =
        Real.pi * ((n : ℝ) * Real.sin θ₀ - (k : ℝ)) := by ring
    rw [h1, h2, mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg Real.pi)
    rw [← sq_abs, ← sq_abs ((n : ℝ) * Real.sin θ₀ - (k : ℝ))]
    have habs : |(n : ℝ) * Real.sin θ₀ - (k_opt : ℝ)| ≤ |(n : ℝ) * Real.sin θ₀ - (k : ℝ)| :=
      round_le ((n : ℝ) * Real.sin θ₀) k
    have hnonneg : 0 ≤ |(n : ℝ) * Real.sin θ₀ - (k_opt : ℝ)| := abs_nonneg _
    nlinarith
  have hnonneg1 : 0 ≤ B * (Φ - (k : ℝ) * Real.pi) ^ 2 :=
    mul_nonneg hB.le (sq_nonneg _)
  have hnonneg2 : 0 ≤ (Real.pi ^ 2 * B ^ 3 / 3) *
      (τ' - (3 / (2 * B)) * ((n : ℝ) * Real.sin θ₀ - (k : ℝ))) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hresB := mul_le_mul_of_nonneg_left hres (show 0 ≤ B / 4 by positivity)
  linarith

/-- Uniqueness of the continuous $L^2([-B/2, B/2])$ line-fitting minimizer for any fixed
wrapping integer $k \in \mathbb{Z}$, and joint uniqueness over $(k, \Phi, \tau')$ whenever
$n\sin(\theta_0)$ is not a half-integer. -/
theorem twoBeamL2Error_min_unique_of_not_half_int {B : ℝ} (hB : 0 < B) (θ₀ : ℝ) (n : ℕ)
    (hnhalf : ∀ m : ℤ, (n : ℝ) * Real.sin θ₀ + 1 / 2 ≠ (m : ℝ))
    (k : ℤ) (Φ τ' : ℝ)
    (heq : twoBeamL2Error B θ₀ k n Φ τ' =
      twoBeamL2Error B θ₀ (round ((n : ℝ) * Real.sin θ₀)) n
        (twoBeamRawPhase θ₀ n) (twoBeamUnshiftedDelay B θ₀ n)) :
    k = round ((n : ℝ) * Real.sin θ₀) ∧
      Φ = twoBeamRawPhase θ₀ n ∧
      τ' = twoBeamUnshiftedDelay B θ₀ n := by
  set k_opt : ℤ := round ((n : ℝ) * Real.sin θ₀)
  rw [twoBeamL2Error_eq hB θ₀ k n Φ τ',
    twoBeamL2Error_eq hB θ₀ k_opt n (twoBeamRawPhase θ₀ n) (twoBeamUnshiftedDelay B θ₀ n)] at heq
  have hΦ0 : twoBeamRawPhase θ₀ n - (k_opt : ℝ) * Real.pi = 0 := by
    simp [twoBeamRawPhase, k_opt]
  have hτ0 : twoBeamUnshiftedDelay B θ₀ n -
      (3 / (2 * B)) * ((n : ℝ) * Real.sin θ₀ - (k_opt : ℝ)) = 0 := by
    simp [twoBeamUnshiftedDelay, k_opt]
  rw [hΦ0, hτ0] at heq
  have h1 : 0 ≤ B * (Φ - (k : ℝ) * Real.pi) ^ 2 := mul_nonneg hB.le (sq_nonneg _)
  have h2 : 0 ≤ (Real.pi ^ 2 * B ^ 3 / 3) *
      (τ' - (3 / (2 * B)) * ((n : ℝ) * Real.sin θ₀ - (k : ℝ))) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have habs_le : |(n : ℝ) * Real.sin θ₀ - (k_opt : ℝ)| ≤ |(n : ℝ) * Real.sin θ₀ - (k : ℝ)| :=
    round_le ((n : ℝ) * Real.sin θ₀) k
  have hres_le :
      ((n : ℝ) * Real.pi * Real.sin θ₀ - (k_opt : ℝ) * Real.pi) ^ 2 ≤
        ((n : ℝ) * Real.pi * Real.sin θ₀ - (k : ℝ) * Real.pi) ^ 2 := by
    have ha : (n : ℝ) * Real.pi * Real.sin θ₀ - (k_opt : ℝ) * Real.pi =
        Real.pi * ((n : ℝ) * Real.sin θ₀ - (k_opt : ℝ)) := by ring
    have hb : (n : ℝ) * Real.pi * Real.sin θ₀ - (k : ℝ) * Real.pi =
        Real.pi * ((n : ℝ) * Real.sin θ₀ - (k : ℝ)) := by ring
    rw [ha, hb, mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg Real.pi)
    rw [← sq_abs, ← sq_abs ((n : ℝ) * Real.sin θ₀ - (k : ℝ))]
    have hnn : 0 ≤ |(n : ℝ) * Real.sin θ₀ - (k_opt : ℝ)| := abs_nonneg _
    nlinarith
  have hB4 : 0 < B / 4 := by positivity
  have hres_eq :
      ((n : ℝ) * Real.pi * Real.sin θ₀ - (k : ℝ) * Real.pi) ^ 2 =
        ((n : ℝ) * Real.pi * Real.sin θ₀ - (k_opt : ℝ) * Real.pi) ^ 2 := by
    nlinarith
  have hk : k = k_opt := by
    by_contra hne
    have hmem := (round_eq_iff (x := (n : ℝ) * Real.sin θ₀) (n := k_opt)).mp rfl
    have hstrict_lo : -(1 / 2 : ℝ) < (n : ℝ) * Real.sin θ₀ - (k_opt : ℝ) := by
      refine lt_of_le_of_ne (by linarith [hmem.1]) ?_
      intro heq_half
      exact hnhalf k_opt (by linarith)
    have hlt_half : |(n : ℝ) * Real.sin θ₀ - (k_opt : ℝ)| < 1 / 2 :=
      abs_lt.mpr ⟨hstrict_lo, by linarith [hmem.2]⟩
    have hdist : (1 : ℝ) ≤ |(k : ℝ) - (k_opt : ℝ)| := by
      have hsub : k - k_opt ≠ 0 := sub_ne_zero.mpr hne
      have habs1 : (1 : ℤ) ≤ |k - k_opt| := Int.one_le_abs hsub
      have hcast : ((1 : ℤ) : ℝ) ≤ ((|k - k_opt| : ℤ) : ℝ) := Int.cast_le.mpr habs1
      simpa [Int.cast_abs, Int.cast_sub] using hcast
    have htri : |(k : ℝ) - (k_opt : ℝ)| ≤
        |(n : ℝ) * Real.sin θ₀ - (k_opt : ℝ)| + |(n : ℝ) * Real.sin θ₀ - (k : ℝ)| := by
      calc
        |(k : ℝ) - (k_opt : ℝ)| =
            |((n : ℝ) * Real.sin θ₀ - (k_opt : ℝ)) - ((n : ℝ) * Real.sin θ₀ - (k : ℝ))| := by
          ring_nf
        _ ≤ _ := abs_sub _ _
    have hstrict_abs : |(n : ℝ) * Real.sin θ₀ - (k_opt : ℝ)| <
        |(n : ℝ) * Real.sin θ₀ - (k : ℝ)| := by linarith
    have hstrict_sq :
        ((n : ℝ) * Real.pi * Real.sin θ₀ - (k_opt : ℝ) * Real.pi) ^ 2 <
          ((n : ℝ) * Real.pi * Real.sin θ₀ - (k : ℝ) * Real.pi) ^ 2 := by
      have ha : (n : ℝ) * Real.pi * Real.sin θ₀ - (k_opt : ℝ) * Real.pi =
          Real.pi * ((n : ℝ) * Real.sin θ₀ - (k_opt : ℝ)) := by ring
      have hb : (n : ℝ) * Real.pi * Real.sin θ₀ - (k : ℝ) * Real.pi =
          Real.pi * ((n : ℝ) * Real.sin θ₀ - (k : ℝ)) := by ring
      rw [ha, hb, mul_pow, mul_pow]
      refine mul_lt_mul_of_pos_left ?_ (sq_pos_of_pos Real.pi_pos)
      rw [← sq_abs, ← sq_abs ((n : ℝ) * Real.sin θ₀ - (k : ℝ))]
      have hnn : 0 ≤ |(n : ℝ) * Real.sin θ₀ - (k_opt : ℝ)| := abs_nonneg _
      nlinarith
    linarith
  subst hk
  have hΦ_sq : (Φ - (k_opt : ℝ) * Real.pi) ^ 2 = 0 := by nlinarith
  have hτ_sq : (τ' - (3 / (2 * B)) * ((n : ℝ) * Real.sin θ₀ - (k_opt : ℝ))) ^ 2 = 0 := by
    have hpos : 0 < Real.pi ^ 2 * B ^ 3 / 3 := by positivity
    nlinarith
  refine ⟨rfl, ?_, ?_⟩
  · have hΦ_eq : Φ = (k_opt : ℝ) * Real.pi := sub_eq_zero.mp (sq_eq_zero_iff.mp hΦ_sq)
    simpa [twoBeamRawPhase, k_opt] using hΦ_eq
  · have hτ_eq : τ' = (3 / (2 * B)) * ((n : ℝ) * Real.sin θ₀ - (k_opt : ℝ)) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hτ_sq)
    simpa [twoBeamUnshiftedDelay, k_opt] using hτ_eq

/-- Concrete counterexample showing sharpness of the non-half-integer hypothesis in
`twoBeamL2Error_min_unique_of_not_half_int` (`arXiv:2301.10950v1`, `9_appendix.tex:350`):
at $n = 1$, $\theta_0 = \pi / 6$ ($n\sin\theta_0 = 1/2$), the two distinct triples
$(k = 0, \Phi = 0, \tau' = \frac{3}{4B})$ and $(k = 1, \Phi = \pi, \tau' = -\frac{3}{4B})$
both achieve the exact same global minimum continuous $L^2([-B/2, B/2])$ error. -/
theorem twoBeamL2Error_min_not_unique_at_half_int {B : ℝ} (hB : 0 < B) :
    twoBeamL2Error B (Real.pi / 6) 0 1 0 (3 / (4 * B)) =
        twoBeamL2Error B (Real.pi / 6) 1 1 Real.pi (-(3 / (4 * B))) ∧
      (∀ (k : ℤ) (Φ τ' : ℝ),
        twoBeamL2Error B (Real.pi / 6) 0 1 0 (3 / (4 * B)) ≤
          twoBeamL2Error B (Real.pi / 6) k 1 Φ τ') := by
  have hsin : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hr : round ((1 : ℝ) * Real.sin (Real.pi / 6)) = 1 := by
    rw [hsin]
    simp [one_div]
  have hraw : twoBeamRawPhase (Real.pi / 6) 1 = Real.pi := by
    rw [twoBeamRawPhase_def, Nat.cast_one, hr]
    norm_num
  have hunsh : twoBeamUnshiftedDelay B (Real.pi / 6) 1 = -(3 / (4 * B)) := by
    rw [twoBeamUnshiftedDelay_def, Nat.cast_one, hr, hsin]
    ring
  have heq :
      twoBeamL2Error B (Real.pi / 6) 0 1 0 (3 / (4 * B)) =
        twoBeamL2Error B (Real.pi / 6) 1 1 Real.pi (-(3 / (4 * B))) := by
    rw [twoBeamL2Error_eq hB (Real.pi / 6) 0 1 0 (3 / (4 * B)),
      twoBeamL2Error_eq hB (Real.pi / 6) 1 1 Real.pi (-(3 / (4 * B))), hsin]
    norm_num
    ring
  refine ⟨heq, fun k Φ τ' ↦ ?_⟩
  have hmin := twoBeamL2Error_min hB (Real.pi / 6) 1 k Φ τ'
  rw [Nat.cast_one, hr, hraw, hunsh] at hmin
  rw [heq]
  exact hmin

end Papers.arxiv_2301_10950
