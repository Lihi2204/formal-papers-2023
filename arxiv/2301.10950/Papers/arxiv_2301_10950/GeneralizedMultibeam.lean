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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2301_10950.ArrayModel
public import Papers.arxiv_2301_10950.TwoBeamClosedForm
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Generalized Multi-Beam Closed-Form Delay and Phase Synthesis

This module formalizes the generalized $D$-beam closed-form phase and delay synthesis
(`th:generalized`), its recursive phase-wrapping bound, its antenna-independent delay-range bound
via summation by parts, and its continuous $L^2([-B/2, B/2])$ line-fitting optimality from
Section 3.2 and Appendix A.2 of `arXiv:2301.10950v1`.

## Main declarations

* `Papers.arxiv_2301_10950.beamWrapInt`, `Papers.arxiv_2301_10950.wrappedBeamPhase`,
  `Papers.arxiv_2301_10950.abs_wrappedBeamPhase_sub_le_pi`: recursive phase-wrapping integers
  $k_d$ via canonical `round`, wrapped per-beam target phases $\tilde{\phi}_d = \phi_d + 2 k_d \pi$,
  and proof that every consecutive inter-beam phase jump is bounded by $\pi$.
* `Papers.arxiv_2301_10950.generalizedPhase`, `Papers.arxiv_2301_10950.generalizedDelay`,
  `Papers.arxiv_2301_10950.cumBandwidth`: generalized $D$-beam closed-form per-antenna phase
  $\Phi_n$ and delay $\tau_n$ for arbitrary beam angles $\theta_d$ and bandwidth fractions
  $\alpha_d$.
* `Papers.arxiv_2301_10950.generalizedDelay_eq_sum_phase_diff`,
  `Papers.arxiv_2301_10950.abs_generalizedDelay_le`,
  `Papers.arxiv_2301_10950.generalizedCausalDelay_mem_Icc`: Abel summation-by-parts identity
  proving the antenna-independent bound $|\tau_n| \le \frac{3(D - 1)}{4B}$ and causal shifted range
  $[0, \frac{3(D - 1)}{2B}]$.
* `Papers.arxiv_2301_10950.generalizedTargetStepPhase`,
  `Papers.arxiv_2301_10950.generalizedL2Error`,
  `Papers.arxiv_2301_10950.generalizedL2Error_eq`,
  `Papers.arxiv_2301_10950.generalizedL2Error_min`,
  `Papers.arxiv_2301_10950.generalizedL2Error_min_unique`: genuine Lebesgue interval-integral
  $L^2([-B/2, B/2])$ line-fitting optimality and uniqueness of $(\Phi_n, \tau_n)$ for arbitrary
  $D$ beams.

## Source correspondence

* `sec:design` (`3_hardware_design.tex:70-75`): `generalizedDelay_eq_sum_phase_diff`,
  `abs_generalizedDelay_le`, `generalizedCausalDelay_mem_Icc`,
  `norm_dpaBeamformingGain_generalizedCausal_eq`.
* `th:generalized`, `eq:phase_gen`, `eq:delay_gen`, `eq:kd_gen` (`9_appendix.tex:383-411`,
  `484-542`, `620-623`): `beamWrapInt`, `wrappedBeamPhase`, `exp_wrappedBeamPhase_eq`,
  `abs_wrappedBeamPhase_sub_le_pi`, `generalizedPhase`, `generalizedDelay`, `cumBandwidth`,
  `cumBandwidthSq_sub_eq`, `generalizedDelay_eq_sum_cumBandwidthSq_sub`,
  `generalizedTargetStepPhase`, `generalizedL2Error`, `generalizedL2Error_eq`,
  `generalizedL2Error_min`, `generalizedL2Error_min_unique`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_10950

open scoped BigOperators Matrix

/-! ### Recursive Phase Wrapping and Generalized $D$-Beam Formulas -/

/-- Recursive phase-wrapping integer $k_d$ for beam $d \in \mathbb{N}$:
$k_0 = 0$ and
$k_{d+1} = k_d + \mathrm{round}\left(\frac{n\sin(\theta_d) - n\sin(\theta_{d+1})}{2}\right)$. -/
noncomputable def beamWrapInt (θ : ℕ → ℝ) (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | d + 1 =>
    beamWrapInt θ n d +
      round (((n : ℝ) * Real.sin (θ d) - (n : ℝ) * Real.sin (θ (d + 1))) / 2)

@[simp]
theorem beamWrapInt_zero (θ : ℕ → ℝ) (n : ℕ) :
    beamWrapInt θ n 0 = 0 :=
  rfl

@[simp]
theorem beamWrapInt_succ (θ : ℕ → ℝ) (n d : ℕ) :
    beamWrapInt θ n (d + 1) =
      beamWrapInt θ n d +
        round (((n : ℝ) * Real.sin (θ d) - (n : ℝ) * Real.sin (θ (d + 1))) / 2) :=
  rfl

/-- Wrapped per-beam target phase $\tilde{\phi}_d = \phi_d + 2 k_d \pi$ where
$\phi_d = n \pi \sin(\theta_d)$. -/
noncomputable def wrappedBeamPhase (θ : ℕ → ℝ) (n d : ℕ) : ℝ :=
  (n : ℝ) * Real.pi * Real.sin (θ d) + 2 * (beamWrapInt θ n d : ℝ) * Real.pi

theorem wrappedBeamPhase_def (θ : ℕ → ℝ) (n d : ℕ) :
    wrappedBeamPhase θ n d =
      (n : ℝ) * Real.pi * Real.sin (θ d) + 2 * (beamWrapInt θ n d : ℝ) * Real.pi :=
  rfl

@[simp]
theorem wrappedBeamPhase_zero (θ : ℕ → ℝ) (n : ℕ) :
    wrappedBeamPhase θ n 0 = (n : ℝ) * Real.pi * Real.sin (θ 0) := by
  simp [wrappedBeamPhase]

/-- Phase-wrapping invariance: adding $2 k_d \pi$ to $\phi_d = n\pi\sin(\theta_d)$ preserves the
complex beam steering phasor $e^{j \phi_d}$. -/
@[simp]
theorem exp_wrappedBeamPhase_eq (θ : ℕ → ℝ) (n d : ℕ) :
    Complex.exp (Complex.I * (wrappedBeamPhase θ n d : ℂ)) =
      Complex.exp (Complex.I * ((n : ℝ) * Real.pi * Real.sin (θ d) : ℂ)) := by
  unfold wrappedBeamPhase
  have hsplit :
      Complex.I * (((n : ℝ) * Real.pi * Real.sin (θ d) +
        2 * (beamWrapInt θ n d : ℝ) * Real.pi : ℝ) : ℂ) =
        Complex.I * ((n : ℝ) * Real.pi * Real.sin (θ d) : ℂ) +
          (beamWrapInt θ n d : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Consecutive inter-beam phase-jump bound: the recursive wrapping integers $k_d$ guarantee that
every consecutive pair of beams satisfies $|\tilde{\phi}_{d+1} - \tilde{\phi}_d| \le \pi$. -/
theorem abs_wrappedBeamPhase_sub_le_pi (θ : ℕ → ℝ) (n d : ℕ) :
    |wrappedBeamPhase θ n (d + 1) - wrappedBeamPhase θ n d| ≤ Real.pi := by
  set x : ℝ := ((n : ℝ) * Real.sin (θ d) - (n : ℝ) * Real.sin (θ (d + 1))) / 2
  have hdiff :
      wrappedBeamPhase θ n (d + 1) - wrappedBeamPhase θ n d =
        -(2 * Real.pi * (x - (round x : ℝ))) := by
    unfold wrappedBeamPhase
    rw [beamWrapInt_succ, Int.cast_add]
    dsimp [x]
    ring
  rw [hdiff, abs_neg, abs_mul, abs_of_pos Real.two_pi_pos]
  have habs : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
  have hmul := mul_le_mul_of_nonneg_left habs Real.two_pi_pos.le
  linarith

/-- Closed-form generalized per-antenna phase
$\Phi_n = \sum_{d=1}^D \alpha_d (\phi_d + 2 k_d \pi)$ for $D$ beams with angles $\theta_d$ and
bandwidth fractions $\alpha_d$. -/
noncomputable def generalizedPhase (D : ℕ) (α θ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.range D, α d * wrappedBeamPhase θ n d

theorem generalizedPhase_def (D : ℕ) (α θ : ℕ → ℝ) (n : ℕ) :
    generalizedPhase D α θ n =
      ∑ d ∈ Finset.range D, α d * wrappedBeamPhase θ n d :=
  rfl

/-- Closed-form generalized per-antenna delay
$\tau_n = \sum_{d=1}^D \frac{3}{\pi B}(\phi_d + 2\pi k_d)\alpha_d
\left(\sum_{\ell=1}^d 2\alpha_\ell - \alpha_d - 1\right)$
for $D$ beams with system bandwidth $B$, angles $\theta_d$, and bandwidth fractions $\alpha_d$. -/
noncomputable def generalizedDelay (D : ℕ) (B : ℝ) (α θ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.range D,
    (3 / (Real.pi * B)) * wrappedBeamPhase θ n d * α d *
      ((∑ ℓ ∈ Finset.range (d + 1), 2 * α ℓ) - α d - 1)

theorem generalizedDelay_def (D : ℕ) (B : ℝ) (α θ : ℕ → ℝ) (n : ℕ) :
    generalizedDelay D B α θ n =
      ∑ d ∈ Finset.range D,
        (3 / (Real.pi * B)) * wrappedBeamPhase θ n d * α d *
          ((∑ ℓ ∈ Finset.range (d + 1), 2 * α ℓ) - α d - 1) :=
  rfl

/-- Cumulative bandwidth fraction $c_d = \sum_{\ell < d} \alpha_\ell$ up to beam $d$. -/
noncomputable def cumBandwidth (α : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.range d, α ℓ

theorem cumBandwidth_def (α : ℕ → ℝ) (d : ℕ) :
    cumBandwidth α d = ∑ ℓ ∈ Finset.range d, α ℓ :=
  rfl

@[simp]
theorem cumBandwidth_zero (α : ℕ → ℝ) :
    cumBandwidth α 0 = 0 := by
  simp [cumBandwidth]

theorem cumBandwidth_succ (α : ℕ → ℝ) (d : ℕ) :
    cumBandwidth α (d + 1) = cumBandwidth α d + α d :=
  Finset.sum_range_succ α d

theorem cumBandwidth_mono {D : ℕ} {α : ℕ → ℝ} (hα : ∀ d < D, 0 ≤ α d)
    {i j : ℕ} (hij : i ≤ j) (hjD : j ≤ D) :
    cumBandwidth α i ≤ cumBandwidth α j := by
  unfold cumBandwidth
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) ?_
  intro k hk _
  exact hα k (lt_of_lt_of_le (Finset.mem_range.mp hk) hjD)

/-- Algebraic identity equating the difference of shifted cumulative-bandwidth squares
$(c_{d+1} - \frac{1}{2})^2 - (c_d - \frac{1}{2})^2$
to both $\alpha_d(\sum_{\ell=0}^d 2\alpha_\ell - \alpha_d - 1)$ and
$\alpha_d(\sum_{\ell=0}^{d-1} 2\alpha_\ell + \alpha_d - 1)$. -/
theorem cumBandwidthSq_sub_eq (α : ℕ → ℝ) (d : ℕ) :
    (cumBandwidth α (d + 1) - 1 / 2) ^ 2 - (cumBandwidth α d - 1 / 2) ^ 2 =
      α d * ((∑ ℓ ∈ Finset.range (d + 1), 2 * α ℓ) - α d - 1) ∧
    α d * ((∑ ℓ ∈ Finset.range (d + 1), 2 * α ℓ) - α d - 1) =
      α d * ((∑ ℓ ∈ Finset.range d, 2 * α ℓ) + α d - 1) := by
  have hsum : (∑ ℓ ∈ Finset.range (d + 1), 2 * α ℓ) = 2 * cumBandwidth α d + 2 * α d := by
    rw [Finset.sum_range_succ, ← Finset.mul_sum]
    rfl
  have hsum_prev : (∑ ℓ ∈ Finset.range d, 2 * α ℓ) = 2 * cumBandwidth α d := by
    rw [← Finset.mul_sum]
    rfl
  rw [cumBandwidth_succ, hsum, hsum_prev]
  constructor <;> ring

/-- Reformulation of `generalizedDelay` in terms of the sub-band boundary squares
$(c_{d+1} - 1/2)^2 - (c_d - 1/2)^2$. -/
theorem generalizedDelay_eq_sum_cumBandwidthSq_sub (D : ℕ) (B : ℝ) (α θ : ℕ → ℝ) (n : ℕ) :
    generalizedDelay D B α θ n =
      (3 / (Real.pi * B)) *
        ∑ d ∈ Finset.range D,
          wrappedBeamPhase θ n d *
            ((cumBandwidth α (d + 1) - 1 / 2) ^ 2 - (cumBandwidth α d - 1 / 2) ^ 2) := by
  unfold generalizedDelay
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [(cumBandwidthSq_sub_eq α d).1]
  ring

/-! ### Summation-by-Parts and Antenna-Independent Delay Range Bound -/

private theorem sum_range_mul_sub_succ (K : ℕ) (f g : ℕ → ℝ) :
    (∑ d ∈ Finset.range (K + 1), f d * (g (d + 1) - g d)) =
      f K * g (K + 1) - f 0 * g 0 -
        ∑ d ∈ Finset.range K, (f (d + 1) - f d) * g (d + 1) := by
  induction K with
  | zero =>
    simp
    ring
  | succ K ih =>
    rw [Finset.sum_range_succ _ (K + 1), ih, Finset.sum_range_succ _ K]
    ring

/-- Abel summation-by-parts representation of the generalized $D$-beam delay in terms of
consecutive wrapped phase jumps $\tilde{\phi}_{d+1} - \tilde{\phi}_d$ and boundary products
$c_{d+1}(1 - c_{d+1})$ whenever $D > 0$ and $\sum_{d=0}^{D-1} \alpha_d = 1$. -/
theorem generalizedDelay_eq_sum_phase_diff {D : ℕ} (hD : 0 < D) (B : ℝ)
    {α : ℕ → ℝ} (hα_sum : cumBandwidth α D = 1) (θ : ℕ → ℝ) (n : ℕ) :
    generalizedDelay D B α θ n =
      (3 / (Real.pi * B)) *
        ∑ d ∈ Finset.range (D - 1),
          (wrappedBeamPhase θ n (d + 1) - wrappedBeamPhase θ n d) *
            (cumBandwidth α (d + 1) * (1 - cumBandwidth α (d + 1))) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
  rw [generalizedDelay_eq_sum_cumBandwidthSq_sub, Nat.succ_sub_one]
  congr 1
  let g : ℕ → ℝ := fun d ↦ (cumBandwidth α d - 1 / 2) ^ 2 - 1 / 4
  have hrew : ∀ d : ℕ,
      (cumBandwidth α (d + 1) - 1 / 2) ^ 2 - (cumBandwidth α d - 1 / 2) ^ 2 =
        g (d + 1) - g d := by
    intro d
    dsimp [g]
    ring
  simp_rw [hrew]
  rw [sum_range_mul_sub_succ]
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [cumBandwidth_zero]
    ring
  have hgK : g (K + 1) = 0 := by
    dsimp [g]
    rw [hα_sum]
    ring
  rw [hg0, hgK, mul_zero, mul_zero, sub_zero, zero_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  dsimp [g]
  ring

/-- Antenna-independent delay magnitude bound for generalized $D$-beam synthesis: for $D > 0$,
$B > 0$, and non-negative bandwidth fractions summing to $1$, every antenna index $n \in \mathbb{N}$
satisfies $|\tau_n| \le \frac{3(D - 1)}{4B}$ independently of the array size $N$. -/
theorem abs_generalizedDelay_le {D : ℕ} (hD : 0 < D) {B : ℝ} (hB : 0 < B)
    {α : ℕ → ℝ} (hα_nonneg : ∀ d < D, 0 ≤ α d) (hα_sum : cumBandwidth α D = 1)
    (θ : ℕ → ℝ) (n : ℕ) :
    |generalizedDelay D B α θ n| ≤ 3 * ((D - 1 : ℕ) : ℝ) / (4 * B) := by
  rw [generalizedDelay_eq_sum_phase_diff hD B hα_sum θ n, abs_mul,
    abs_of_pos (show 0 < 3 / (Real.pi * B) by positivity)]
  have hsum :
      |∑ d ∈ Finset.range (D - 1),
          (wrappedBeamPhase θ n (d + 1) - wrappedBeamPhase θ n d) *
            (cumBandwidth α (d + 1) * (1 - cumBandwidth α (d + 1)))| ≤
        ((D - 1 : ℕ) : ℝ) * (Real.pi / 4) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ d ∈ Finset.range (D - 1),
        |(wrappedBeamPhase θ n (d + 1) - wrappedBeamPhase θ n d) *
            (cumBandwidth α (d + 1) * (1 - cumBandwidth α (d + 1)))| ≤
          Real.pi / 4 := by
      intro d hd
      rw [Finset.mem_range] at hd
      have hd1 : d + 1 ≤ D := by omega
      have hc0 : 0 ≤ cumBandwidth α (d + 1) := by
        simpa [cumBandwidth_zero] using cumBandwidth_mono hα_nonneg (Nat.zero_le _) hd1
      have hc1 : cumBandwidth α (d + 1) ≤ 1 := by
        simpa [hα_sum] using cumBandwidth_mono hα_nonneg hd1 le_rfl
      have hprod_nonneg : 0 ≤ cumBandwidth α (d + 1) * (1 - cumBandwidth α (d + 1)) :=
        mul_nonneg hc0 (sub_nonneg.mpr hc1)
      have hprod_le : cumBandwidth α (d + 1) * (1 - cumBandwidth α (d + 1)) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (cumBandwidth α (d + 1) - 1 / 2)]
      rw [abs_mul, abs_of_nonneg hprod_nonneg]
      have hphi := abs_wrappedBeamPhase_sub_le_pi θ n d
      nlinarith [abs_nonneg (wrappedBeamPhase θ n (d + 1) - wrappedBeamPhase θ n d)]
    calc
      (∑ d ∈ Finset.range (D - 1),
          |(wrappedBeamPhase θ n (d + 1) - wrappedBeamPhase θ n d) *
            (cumBandwidth α (d + 1) * (1 - cumBandwidth α (d + 1)))|) ≤
          ∑ _d ∈ Finset.range (D - 1), (Real.pi / 4) := Finset.sum_le_sum hterm
      _ = ((D - 1 : ℕ) : ℝ) * (Real.pi / 4) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 3 / (Real.pi * B) by positivity)
  have heq : 3 / (Real.pi * B) * (((D - 1 : ℕ) : ℝ) * (Real.pi / 4)) =
      3 * ((D - 1 : ℕ) : ℝ) / (4 * B) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hB' : B ≠ 0 := hB.ne'
    field_simp [hpi, hB']
  linarith

/-- Causally shifted generalized $D$-beam delay
$\tau_n^{\mathrm{causal}} = \tau_n + \frac{3(D - 1)}{4B}$ guaranteeing non-negative delays for all
antennas while preserving the array beamforming gain magnitude. -/
noncomputable def generalizedCausalDelay (D : ℕ) (B : ℝ) (α θ : ℕ → ℝ) (n : ℕ) : ℝ :=
  generalizedDelay D B α θ n + 3 * ((D - 1 : ℕ) : ℝ) / (4 * B)

/-- The causally shifted generalized $D$-beam delay lies in $[0, \frac{3(D - 1)}{2B}]$,
independently of the antenna index $n$ and total array size $N$. -/
theorem generalizedCausalDelay_mem_Icc {D : ℕ} (hD : 0 < D) {B : ℝ} (hB : 0 < B)
    {α : ℕ → ℝ} (hα_nonneg : ∀ d < D, 0 ≤ α d) (hα_sum : cumBandwidth α D = 1)
    (θ : ℕ → ℝ) (n : ℕ) :
    generalizedCausalDelay D B α θ n ∈ Set.Icc 0 (3 * ((D - 1 : ℕ) : ℝ) / (2 * B)) := by
  have habs := abs_le.mp (abs_generalizedDelay_le hD hB hα_nonneg hα_sum θ n)
  unfold generalizedCausalDelay
  have htop : 3 * ((D - 1 : ℕ) : ℝ) / (4 * B) + 3 * ((D - 1 : ℕ) : ℝ) / (4 * B) =
      3 * ((D - 1 : ℕ) : ℝ) / (2 * B) := by ring
  constructor <;> linarith

/-- Adding the uniform causal delay shift $\frac{3(D - 1)}{4B}$ across all antennas preserves the
DPA beamforming gain magnitude $\|G(f, \theta)\|$. -/
theorem norm_dpaBeamformingGain_generalizedCausal_eq (N D : ℕ) (B : ℝ) (α θ : ℕ → ℝ) (f φ : ℝ) :
    ‖dpaBeamformingGain N (generalizedPhase D α θ) (generalizedCausalDelay D B α θ) f φ‖ =
      ‖dpaBeamformingGain N (generalizedPhase D α θ) (generalizedDelay D B α θ) f φ‖ :=
  norm_dpaBeamformingGain_add_const_delay N (generalizedPhase D α θ) (generalizedDelay D B α θ)
    (3 * ((D - 1 : ℕ) : ℝ) / (4 * B)) f φ

/-! ### Continuous $L^2([-B/2, B/2])$ Integral Line-Fitting Optimality for $D$ Beams -/

/-- Frequency sub-band boundary $a_d = (c_d - 1/2) B$ partitioning $[-B/2, B/2]$ into $D$
contiguous bands of widths $\alpha_d B$. -/
noncomputable def beamBandEdge (B : ℝ) (α : ℕ → ℝ) (d : ℕ) : ℝ :=
  (cumBandwidth α d - 1 / 2) * B

theorem beamBandEdge_def (B : ℝ) (α : ℕ → ℝ) (d : ℕ) :
    beamBandEdge B α d = (cumBandwidth α d - 1 / 2) * B :=
  rfl

theorem beamBandEdge_zero (B : ℝ) (α : ℕ → ℝ) :
    beamBandEdge B α 0 = -B / 2 := by
  unfold beamBandEdge
  rw [cumBandwidth_zero]
  ring

theorem beamBandEdge_of_sum_one {D : ℕ} (B : ℝ) {α : ℕ → ℝ} (hα_sum : cumBandwidth α D = 1) :
    beamBandEdge B α D = B / 2 := by
  unfold beamBandEdge
  rw [hα_sum]
  ring

/-- Piecewise-constant wrapped target antenna step phase $\Phi^{\mathrm{ant}}(n, f)$ for $D$
contiguous frequency sub-bands $(a_d, a_{d+1}]$ of widths $\alpha_d B$ covering
$[-B/2, B/2]$. -/
noncomputable def generalizedTargetStepPhase (D : ℕ) (B : ℝ) (α θ : ℕ → ℝ) (n : ℕ) (f : ℝ) : ℝ :=
  ∑ d ∈ Finset.range D,
    Set.indicator (Set.Ioc (beamBandEdge B α d) (beamBandEdge B α (d + 1)))
      (fun _ ↦ wrappedBeamPhase θ n d) f

/-- On sub-band $d$ ($f \in (a_d, a_{d+1}]$), `generalizedTargetStepPhase` evaluates to the wrapped
phase $\tilde{\phi}_d = \phi_d + 2 k_d \pi$ of beam $d$. -/
theorem generalizedTargetStepPhase_eq_of_mem_Ioc {D : ℕ} {B : ℝ} (hB : 0 < B)
    {α : ℕ → ℝ} (hα_nonneg : ∀ d < D, 0 ≤ α d) (θ : ℕ → ℝ) (n : ℕ)
    {d : ℕ} (hd : d < D) {f : ℝ}
    (hf : f ∈ Set.Ioc (beamBandEdge B α d) (beamBandEdge B α (d + 1))) :
    generalizedTargetStepPhase D B α θ n f = wrappedBeamPhase θ n d := by
  unfold generalizedTargetStepPhase
  rw [Finset.sum_eq_single d]
  · exact Set.indicator_of_mem hf _
  · intro d' hd' hne
    rw [Finset.mem_range] at hd'
    refine Set.indicator_of_notMem ?_ _
    intro hf'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : cumBandwidth α (d' + 1) ≤ cumBandwidth α d :=
        cumBandwidth_mono hα_nonneg hlt hd.le
      have hedge : beamBandEdge B α (d' + 1) ≤ beamBandEdge B α d := by
        unfold beamBandEdge
        nlinarith
      linarith [hf.1, hf'.2]
    · have hle : cumBandwidth α (d + 1) ≤ cumBandwidth α d' :=
        cumBandwidth_mono hα_nonneg hgt hd'.le
      have hedge : beamBandEdge B α (d + 1) ≤ beamBandEdge B α d' := by
        unfold beamBandEdge
        nlinarith
      linarith [hf.2, hf'.1]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hd) hnot

/-- Genuine continuous $L^2([-B/2, B/2])$ line-fitting error
$\int_{-B/2}^{B/2} (\Phi + 2\pi f \tau - \Phi^{\mathrm{ant}}(n, f))^2\,df$
for the generalized $D$-beam wrapped step phase. -/
noncomputable def generalizedL2Error (D : ℕ) (B : ℝ) (α θ : ℕ → ℝ) (n : ℕ) (Φ τ : ℝ) : ℝ :=
  ∫ f in (-B / 2)..(B / 2),
    (Φ + 2 * Real.pi * f * τ - generalizedTargetStepPhase D B α θ n f) ^ 2

private theorem sum_range_sub_telescope (D : ℕ) (g : ℕ → ℝ) :
    (∑ d ∈ Finset.range D, (g (d + 1) - g d)) = g D - g 0 := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Exact sub-band expansion of the continuous $L^2([-B/2, B/2])$ error integral for $D$ beams
with non-negative bandwidth fractions summing to $1$. -/
theorem generalizedL2Error_eq_sum_subbands {D : ℕ} {B : ℝ} (hB : 0 < B)
    {α : ℕ → ℝ} (hα_nonneg : ∀ d < D, 0 ≤ α d) (hα_sum : cumBandwidth α D = 1)
    (θ : ℕ → ℝ) (n : ℕ) (Φ τ : ℝ) :
    generalizedL2Error D B α θ n Φ τ =
      ∑ d ∈ Finset.range D,
        ((Φ - wrappedBeamPhase θ n d) ^ 2 *
            (beamBandEdge B α (d + 1) - beamBandEdge B α d) +
          (Φ - wrappedBeamPhase θ n d) * (2 * Real.pi * τ) *
            (beamBandEdge B α (d + 1) ^ 2 - beamBandEdge B α d ^ 2) +
          (2 * Real.pi * τ) ^ 2 *
            (beamBandEdge B α (d + 1) ^ 3 - beamBandEdge B α d ^ 3) / 3) := by
  unfold generalizedL2Error
  set g : ℝ → ℝ :=
    fun f ↦ (Φ + 2 * Real.pi * f * τ - generalizedTargetStepPhase D B α θ n f) ^ 2
  have hsub_le : ∀ d < D, beamBandEdge B α d ≤ beamBandEdge B α (d + 1) := by
    intro d hd
    unfold beamBandEdge
    rw [cumBandwidth_succ]
    nlinarith [hα_nonneg d hd]
  have hsub_int : ∀ d < D,
      IntervalIntegrable g MeasureTheory.volume
        (beamBandEdge B α d) (beamBandEdge B α (d + 1)) := by
    intro d hd
    let gd : ℝ → ℝ :=
      fun f ↦ (dpaLinearPhase (fun _ ↦ Φ) (fun _ ↦ τ) n f - wrappedBeamPhase θ n d) ^ 2
    have hcd : Continuous gd := by
      simp only [gd, dpaLinearPhase_def]
      fun_prop
    have hint_poly : IntervalIntegrable gd MeasureTheory.volume
        (beamBandEdge B α d) (beamBandEdge B α (d + 1)) :=
      hcd.intervalIntegrable _ _
    refine hint_poly.congr_ae
      ((MeasureTheory.ae_restrict_mem measurableSet_uIoc).mono fun f hf ↦ ?_)
    rw [Set.uIoc_of_le (hsub_le d hd)] at hf
    simp only [g, gd, dpaLinearPhase_def]
    rw [generalizedTargetStepPhase_eq_of_mem_Ioc hB hα_nonneg θ n hd hf]
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals hsub_int
  rw [beamBandEdge_zero, beamBandEdge_of_sum_one B hα_sum] at hsplit
  change ∫ f in (-B / 2)..(B / 2), g f = _
  rw [← hsplit]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_range] at hd
  let gd : ℝ → ℝ :=
    fun f ↦ (dpaLinearPhase (fun _ ↦ Φ) (fun _ ↦ τ) n f - wrappedBeamPhase θ n d) ^ 2
  have hcongr :
      ∫ f in (beamBandEdge B α d)..(beamBandEdge B α (d + 1)), g f =
        ∫ f in (beamBandEdge B α d)..(beamBandEdge B α (d + 1)), gd f := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun f hf ↦ ?_)
    rw [Set.uIoc_of_le (hsub_le d hd)] at hf
    simp only [g, gd, dpaLinearPhase_def]
    rw [generalizedTargetStepPhase_eq_of_mem_Ioc hB hα_nonneg θ n hd hf]
  rw [hcongr]
  exact integral_dpaLinearPhase_sub_const_sq (fun _ ↦ Φ) (fun _ ↦ τ) n
    (wrappedBeamPhase θ n d) (beamBandEdge B α d) (beamBandEdge B α (d + 1))

/-- Exact orthogonal sum-of-squares decomposition of the continuous $L^2([-B/2, B/2])$ error
integral for $D$ beams: $(\Phi_n, \tau_n) = (\mathrm{generalizedPhase}, \mathrm{generalizedDelay})$
is the unique global minimizer over all $(\Phi, \tau) \in \mathbb{R}^2$. -/
theorem generalizedL2Error_eq {D : ℕ} {B : ℝ} (hB : 0 < B)
    {α : ℕ → ℝ} (hα_nonneg : ∀ d < D, 0 ≤ α d) (hα_sum : cumBandwidth α D = 1)
    (θ : ℕ → ℝ) (n : ℕ) (Φ τ : ℝ) :
    generalizedL2Error D B α θ n Φ τ =
      generalizedL2Error D B α θ n (generalizedPhase D α θ n) (generalizedDelay D B α θ n) +
        B * (Φ - generalizedPhase D α θ n) ^ 2 +
        (Real.pi ^ 2 * B ^ 3 / 3) * (τ - generalizedDelay D B α θ n) ^ 2 := by
  let Φstar := generalizedPhase D α θ n
  let τstar := generalizedDelay D B α θ n
  have hE : ∀ (p t : ℝ),
      generalizedL2Error D B α θ n p t =
        (∑ d ∈ Finset.range D,
          wrappedBeamPhase θ n d ^ 2 * (beamBandEdge B α (d + 1) - beamBandEdge B α d)) +
        B * p ^ 2 - 2 * B * Φstar * p +
        (Real.pi ^ 2 * B ^ 3 / 3) * t ^ 2 - (2 * Real.pi ^ 2 * B ^ 3 / 3) * τstar * t := by
    intro p t
    rw [generalizedL2Error_eq_sum_subbands hB hα_nonneg hα_sum θ n p t]
    have hsplit_term : ∀ d : ℕ,
        ((p - wrappedBeamPhase θ n d) ^ 2 * (beamBandEdge B α (d + 1) - beamBandEdge B α d) +
          (p - wrappedBeamPhase θ n d) * (2 * Real.pi * t) *
            (beamBandEdge B α (d + 1) ^ 2 - beamBandEdge B α d ^ 2) +
          (2 * Real.pi * t) ^ 2 *
            (beamBandEdge B α (d + 1) ^ 3 - beamBandEdge B α d ^ 3) / 3) =
          wrappedBeamPhase θ n d ^ 2 * (beamBandEdge B α (d + 1) - beamBandEdge B α d) +
            p ^ 2 * (beamBandEdge B α (d + 1) - beamBandEdge B α d) -
            (2 * p) * (wrappedBeamPhase θ n d * (beamBandEdge B α (d + 1) - beamBandEdge B α d)) +
            (2 * Real.pi * p * t) * (beamBandEdge B α (d + 1) ^ 2 - beamBandEdge B α d ^ 2) -
            (2 * Real.pi * t) *
              (wrappedBeamPhase θ n d * (beamBandEdge B α (d + 1) ^ 2 - beamBandEdge B α d ^ 2)) +
            ((2 * Real.pi * t) ^ 2 / 3) *
              (beamBandEdge B α (d + 1) ^ 3 - beamBandEdge B α d ^ 3) := by
      intro d
      ring
    simp_rw [hsplit_term]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have ht1 : (∑ d ∈ Finset.range D, (beamBandEdge B α (d + 1) - beamBandEdge B α d)) = B := by
      rw [sum_range_sub_telescope, beamBandEdge_zero, beamBandEdge_of_sum_one B hα_sum]
      ring
    have ht2 : (∑ d ∈ Finset.range D,
        (beamBandEdge B α (d + 1) ^ 2 - beamBandEdge B α d ^ 2)) = 0 := by
      rw [sum_range_sub_telescope D (fun d ↦ beamBandEdge B α d ^ 2),
        beamBandEdge_zero, beamBandEdge_of_sum_one B hα_sum]
      ring
    have ht3 : (∑ d ∈ Finset.range D,
        (beamBandEdge B α (d + 1) ^ 3 - beamBandEdge B α d ^ 3)) = B ^ 3 / 4 := by
      rw [sum_range_sub_telescope D (fun d ↦ beamBandEdge B α d ^ 3),
        beamBandEdge_zero, beamBandEdge_of_sum_one B hα_sum]
      ring
    have hphi_sum :
        (∑ d ∈ Finset.range D,
          wrappedBeamPhase θ n d * (beamBandEdge B α (d + 1) - beamBandEdge B α d)) =
          B * Φstar := by
      dsimp only [Φstar]
      rw [generalizedPhase_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      unfold beamBandEdge
      rw [cumBandwidth_succ]
      ring
    have htau_sum :
        (∑ d ∈ Finset.range D,
          wrappedBeamPhase θ n d * (beamBandEdge B α (d + 1) ^ 2 - beamBandEdge B α d ^ 2)) =
          (Real.pi * B ^ 3 / 3) * τstar := by
      dsimp only [τstar]
      rw [generalizedDelay_eq_sum_cumBandwidthSq_sub]
      have hBne : B ≠ 0 := hB.ne'
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hfactor :
          (Real.pi * B ^ 3 / 3) * (3 / (Real.pi * B)) = B ^ 2 := by
        field_simp [hBne, hpi]
      rw [← mul_assoc, hfactor, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      unfold beamBandEdge
      ring
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ht1, ht2, ht3, hphi_sum, htau_sum]
    ring
  rw [hE Φ τ, hE Φstar τstar]
  ring

/-- Global $L^2([-B/2, B/2])$ line-fitting optimality of the generalized $D$-beam closed-form
parameters $(\Phi_n, \tau_n)$ over all $(\Phi, \tau) \in \mathbb{R}^2$. -/
theorem generalizedL2Error_min {D : ℕ} {B : ℝ} (hB : 0 < B)
    {α : ℕ → ℝ} (hα_nonneg : ∀ d < D, 0 ≤ α d) (hα_sum : cumBandwidth α D = 1)
    (θ : ℕ → ℝ) (n : ℕ) (Φ τ : ℝ) :
    generalizedL2Error D B α θ n (generalizedPhase D α θ n) (generalizedDelay D B α θ n) ≤
      generalizedL2Error D B α θ n Φ τ := by
  rw [generalizedL2Error_eq hB hα_nonneg hα_sum θ n Φ τ]
  have h1 : 0 ≤ B * (Φ - generalizedPhase D α θ n) ^ 2 := mul_nonneg hB.le (sq_nonneg _)
  have h2 : 0 ≤ (Real.pi ^ 2 * B ^ 3 / 3) * (τ - generalizedDelay D B α θ n) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  linarith

/-- Uniqueness of the continuous $L^2([-B/2, B/2])$ global minimizer for $D$ beams: equality holds
if and only if $\Phi = \mathrm{generalizedPhase}$ and $\tau = \mathrm{generalizedDelay}$. -/
theorem generalizedL2Error_min_unique {D : ℕ} {B : ℝ} (hB : 0 < B)
    {α : ℕ → ℝ} (hα_nonneg : ∀ d < D, 0 ≤ α d) (hα_sum : cumBandwidth α D = 1)
    (θ : ℕ → ℝ) (n : ℕ) (Φ τ : ℝ) :
    generalizedL2Error D B α θ n Φ τ =
        generalizedL2Error D B α θ n (generalizedPhase D α θ n) (generalizedDelay D B α θ n) ↔
      Φ = generalizedPhase D α θ n ∧ τ = generalizedDelay D B α θ n := by
  rw [generalizedL2Error_eq hB hα_nonneg hα_sum θ n Φ τ]
  constructor
  · intro heq
    have h1 : 0 ≤ B * (Φ - generalizedPhase D α θ n) ^ 2 := mul_nonneg hB.le (sq_nonneg _)
    have h2 : 0 ≤ (Real.pi ^ 2 * B ^ 3 / 3) * (τ - generalizedDelay D B α θ n) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hΦ_sq : (Φ - generalizedPhase D α θ n) ^ 2 = 0 := by nlinarith
    have hτ_sq : (τ - generalizedDelay D B α θ n) ^ 2 = 0 := by
      have hpos : 0 < Real.pi ^ 2 * B ^ 3 / 3 := by positivity
      nlinarith
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hΦ_sq), sub_eq_zero.mp (sq_eq_zero_iff.mp hτ_sq)⟩
  · rintro ⟨rfl, rfl⟩
    ring

end Papers.arxiv_2301_10950
