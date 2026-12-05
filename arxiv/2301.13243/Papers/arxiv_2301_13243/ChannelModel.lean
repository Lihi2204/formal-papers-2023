module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Ahmadi Almasi, Hamid Jafarkhani,
   "Reconfigurable Intelligent Surface-Aided NOMA with Limited Feedback", arXiv:2301.13243 (v1),
   https://arxiv.org/abs/2301.13243. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import TauCeti.Probability.Distributions.Gamma.PDF
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Transmit Channel Model and Double-Rayleigh Gain Density Bounds

This module formalizes Section II.A of Almasi and Jafarkhani (`arXiv:2301.13243v1`), covering
the single-antenna direct BS-to-User 1 Rayleigh channel, the BS-to-RIS and RIS-to-User 2 Rayleigh
channels, the RIS phase-shift matrix $\boldsymbol{\Theta} = \mathrm{diag}(\boldsymbol{\theta})$,
the maximum coherent RIS-aided channel gain $H_2 = \left(\sum_{i=1}^N |h_{2,i}| |g_i|\right)^2$,
and the closed-form upper bounds on the probability density functions $f_z(z)$ and $f_{H_2}(H_2)$.

## Main declarations

* `Papers.arxiv_2301_13243.ChannelParams`: path-loss and RIS-size parameters $(N, L_1, L_2, L_g)$.
* `Papers.arxiv_2301_13243.risScaleC2`, `Papers.arxiv_2301_13243.risConstC1`: scale constant
  $C_2 = \sqrt{L_2 L_g}$ and normalization constant $C_1$.
* `Papers.arxiv_2301_13243.risEffectiveChannel`, `Papers.arxiv_2301_13243.risEffectiveGain`,
  `Papers.arxiv_2301_13243.doubleRayleighSum`, `Papers.arxiv_2301_13243.risMaxGain`: effective
  RIS-aided channel $\tilde{h}_2 = \mathbf{g}^T \boldsymbol{\Theta} \mathbf{h}_2$ and optimal gain
  $H_2 = z^2$.
* `Papers.arxiv_2301_13243.risEffectiveGain_le_risMaxGain`,
  `Papers.arxiv_2301_13243.risMaxGain_achieved`: optimality of coherent phase alignment.
* `Papers.arxiv_2301_13243.doubleRayleighPDF`, `Papers.arxiv_2301_13243.doubleRayleighSumPDF`,
  `Papers.arxiv_2301_13243.risMaxGainPDF`: exact probability densities of $|h_{2,i}||g_i|$,
  $z = \sum_{i=1}^N |h_{2,i}||g_i|$, and $H_2 = z^2$.
* `Papers.arxiv_2301_13243.doubleRayleighSumPDF_le_bound`: upper bound on $f_z(z)$.
* `Papers.arxiv_2301_13243.risMaxGainPDF_le_bound`: upper bound on $f_{H_2}(H_2)$.

## Source correspondence

* `main.tex` (Section II.A, lines 132–145):
  - $\tilde{h}_2 = \mathbf{g}^T \boldsymbol{\Theta} \mathbf{h}_2$ and
    $H_2 = (\sum_i |h_{2,i}||g_i|)^2$:
    `risEffectiveChannel`, `risMaxGain`, `risEffectiveGain_le_risMaxGain`, `risMaxGain_achieved`.
  - `\label{eq_PDF_z}` (Eq. 1): `doubleRayleighSumPDF_le_bound`.
  - `\label{eq_PDF_H2}` (Eq. 2): `risMaxGainPDF_le_bound`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_13243

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Real
open scoped ENNReal NNReal Topology Matrix ComplexOrder

/-! ### Channel Parameters and Constants -/

/-- Path-loss and RIS dimension parameters for the two-user RIS-aided NOMA downlink channel. -/
@[ext]
structure ChannelParams where
  /-- Number of RIS reflecting elements ($N \ge 2$, even). -/
  N : ℕ
  /-- Direct BS-to-User 1 path-loss factor $L_1 > 0$. -/
  L1 : ℝ
  /-- BS-to-RIS path-loss factor $L_2 > 0$. -/
  L2 : ℝ
  /-- RIS-to-User 2 path-loss factor $L_g > 0$. -/
  Lg : ℝ
  /-- At least two RIS reflecting elements. -/
  hN : 2 ≤ N
  /-- Even number of RIS elements so half-integer factorials are integer factorials. -/
  hNeven : Even N
  /-- Positivity of direct-link path loss $L_1$. -/
  hL1 : 0 < L1
  /-- Positivity of BS-RIS path loss $L_2$. -/
  hL2 : 0 < L2
  /-- Positivity of RIS-User 2 path loss $L_g$. -/
  hLg : 0 < Lg

/-- Scale constant $C_2 = \sqrt{L_2 L_g}$ of the double-Rayleigh cascade link. -/
def risScaleC2 (L2 Lg : ℝ) : ℝ :=
  Real.sqrt (L2 * Lg)

/-- Unfolding lemma for `risScaleC2`. -/
theorem risScaleC2_def (L2 Lg : ℝ) : risScaleC2 L2 Lg = Real.sqrt (L2 * Lg) := rfl

/-- Positivity of `risScaleC2` when both path-loss factors are positive. -/
theorem risScaleC2_pos {L2 Lg : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) : 0 < risScaleC2 L2 Lg :=
  Real.sqrt_pos.2 (mul_pos hL2 hLg)

/-- Normalization constant $C_1 = \frac{2^N \pi^{N/2} \Gamma^N(3/2)}{\Gamma(3N/2)}$, equal to
$\frac{2^N \pi^{N/2} \Gamma^N(3/2)}{\left(\frac{3N-2}{2}\right)!}$ for even $N \ge 2$. -/
def risConstC1 (N : ℕ) : ℝ :=
  (2 : ℝ) ^ N * Real.pi ^ ((N : ℝ) / 2) * Real.Gamma (3 / 2) ^ N /
    Real.Gamma ((3 * N : ℝ) / 2)

/-- Unfolding lemma for `risConstC1`. -/
theorem risConstC1_def (N : ℕ) :
    risConstC1 N = (2 : ℝ) ^ N * Real.pi ^ ((N : ℝ) / 2) * Real.Gamma (3 / 2) ^ N /
      Real.Gamma ((3 * N : ℝ) / 2) := rfl

private lemma gamma_three_halves : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
  have h1 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
  rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

private lemma three_mul_even_sub_two_div_two {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) :
    ((3 * N - 2) / 2 + 1 : ℕ) = 3 * N / 2 ∧
      (((3 * N - 2) / 2 : ℕ) : ℝ) = ((3 * N : ℝ) - 2) / 2 ∧
      ((3 * N / 2 : ℕ) : ℝ) = (3 * N : ℝ) / 2 := by
  obtain ⟨m, rfl⟩ := hNeven
  have hm : 1 ≤ m := by omega
  have h1 : 3 * (m + m) - 2 = 2 * (3 * m - 1) := by omega
  have h2 : 3 * (m + m) = 2 * (3 * m) := by omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [h1, Nat.mul_div_cancel_left _ (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  · rw [h2, Nat.mul_div_cancel_left _ (by omega)]
    push_cast
    ring

/-- Simplified Gamma identity $C_1 = \pi^N / \Gamma(3N/2)$ for every $N \in \mathbb{N}$. -/
theorem risConstC1_eq_pi_pow_div_gamma (N : ℕ) :
    risConstC1 N = Real.pi ^ N / Real.Gamma ((3 * N : ℝ) / 2) := by
  rw [risConstC1_def, gamma_three_halves]
  congr 1
  have hpi : Real.pi ^ ((N : ℝ) / 2) * (Real.sqrt Real.pi) ^ N = Real.pi ^ N := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le,
      ← Real.rpow_add Real.pi_pos, ← Real.rpow_natCast]
    congr 1
    ring
  calc
    (2 : ℝ) ^ N * Real.pi ^ ((N : ℝ) / 2) * (Real.sqrt Real.pi / 2) ^ N
      = ((2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N) * (Real.pi ^ ((N : ℝ) / 2) * (Real.sqrt Real.pi) ^ N) := by
        rw [div_pow, div_pow, one_pow, div_eq_mul_inv, one_div]
        ring
    _ = Real.pi ^ N := by
        rw [← mul_pow, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul, hpi]

/-- Factorial form of $C_1$ for even $N \ge 2$:
$C_1 = \frac{2^N \pi^{N/2} \Gamma^N(3/2)}{\left(\frac{3N-2}{2}\right)!}$. -/
theorem risConstC1_eq_nat_factorial {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) :
    risConstC1 N = (2 : ℝ) ^ N * Real.pi ^ ((N : ℝ) / 2) * Real.Gamma (3 / 2) ^ N /
      (((3 * N - 2) / 2).factorial : ℝ) := by
  obtain ⟨hsucc, _, hhalf⟩ := three_mul_even_sub_two_div_two hN hNeven
  rw [risConstC1_def]
  congr 1
  rw [← Real.Gamma_nat_eq_factorial, ← Nat.cast_add_one, hsucc, hhalf]

/-- Positivity of `risConstC1` for every `1 ≤ N`. -/
theorem risConstC1_pos {N : ℕ} (hN : 1 ≤ N) : 0 < risConstC1 N := by
  rw [risConstC1_eq_pi_pow_div_gamma]
  have hpos : (0 : ℝ) < (3 * N : ℝ) / 2 := by positivity
  exact div_pos (pow_pos Real.pi_pos N) (Real.Gamma_pos_of_pos hpos)

/-- Scale constant $C_2 = \sqrt{L_2 L_g}$ attached to `ChannelParams`. -/
def ChannelParams.C2 (p : ChannelParams) : ℝ := risScaleC2 p.L2 p.Lg

/-- Unfolding lemma for `ChannelParams.C2`. -/
theorem ChannelParams.C2_def (p : ChannelParams) : p.C2 = risScaleC2 p.L2 p.Lg := rfl

/-- Positivity of `ChannelParams.C2`. -/
theorem ChannelParams.C2_pos (p : ChannelParams) : 0 < p.C2 :=
  risScaleC2_pos p.hL2 p.hLg

/-- Normalization constant $C_1$ attached to `ChannelParams`. -/
def ChannelParams.C1 (p : ChannelParams) : ℝ := risConstC1 p.N

/-- Unfolding lemma for `ChannelParams.C1`. -/
theorem ChannelParams.C1_def (p : ChannelParams) : p.C1 = risConstC1 p.N := rfl

/-- Positivity of `ChannelParams.C1`. -/
theorem ChannelParams.C1_pos (p : ChannelParams) : 0 < p.C1 :=
  risConstC1_pos (by have := p.hN; omega)

/-! ### Effective RIS Channel and Optimal Coherent Gain -/

/-- Effective scalar BS-RIS-User 2 channel
$\tilde{h}_2 = \mathbf{g}^T \mathrm{diag}(\boldsymbol{\theta}) \mathbf{h}_2$. -/
def risEffectiveChannel {N : ℕ} (g h2 θ : Fin N → ℂ) : ℂ :=
  ∑ i : Fin N, g i * θ i * h2 i

/-- Unfolding lemma for `risEffectiveChannel`. -/
theorem risEffectiveChannel_def {N : ℕ} (g h2 θ : Fin N → ℂ) :
    risEffectiveChannel g h2 θ = ∑ i : Fin N, g i * θ i * h2 i := rfl

/-- Effective RIS-aided channel gain
$\tilde{H}_2 = |\mathbf{g}^T \mathrm{diag}(\boldsymbol{\theta}) \mathbf{h}_2|^2$. -/
def risEffectiveGain {N : ℕ} (g h2 θ : Fin N → ℂ) : ℝ :=
  ‖risEffectiveChannel g h2 θ‖ ^ 2

/-- Unfolding lemma for `risEffectiveGain`. -/
theorem risEffectiveGain_def {N : ℕ} (g h2 θ : Fin N → ℂ) :
    risEffectiveGain g h2 θ = ‖risEffectiveChannel g h2 θ‖ ^ 2 := rfl

/-- Nonnegativity of `risEffectiveGain`. -/
theorem risEffectiveGain_nonneg {N : ℕ} (g h2 θ : Fin N → ℂ) :
    0 ≤ risEffectiveGain g h2 θ := sq_nonneg _

/-- Double-Rayleigh amplitude sum $z = \sum_{i=1}^N |h_{2,i}| |g_i|$. -/
def doubleRayleighSum {N : ℕ} (h2 g : Fin N → ℂ) : ℝ :=
  ∑ i : Fin N, ‖h2 i‖ * ‖g i‖

/-- Unfolding lemma for `doubleRayleighSum`. -/
theorem doubleRayleighSum_def {N : ℕ} (h2 g : Fin N → ℂ) :
    doubleRayleighSum h2 g = ∑ i : Fin N, ‖h2 i‖ * ‖g i‖ := rfl

/-- Nonnegativity of `doubleRayleighSum`. -/
theorem doubleRayleighSum_nonneg {N : ℕ} (h2 g : Fin N → ℂ) :
    0 ≤ doubleRayleighSum h2 g :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Optimal RIS-aided channel gain $H_2 = \left(\sum_{i=1}^N |h_{2,i}| |g_i|\right)^2$. -/
def risMaxGain {N : ℕ} (h2 g : Fin N → ℂ) : ℝ :=
  doubleRayleighSum h2 g ^ 2

/-- Unfolding lemma for `risMaxGain`. -/
theorem risMaxGain_def {N : ℕ} (h2 g : Fin N → ℂ) :
    risMaxGain h2 g = doubleRayleighSum h2 g ^ 2 := rfl

/-- Nonnegativity of `risMaxGain`. -/
theorem risMaxGain_nonneg {N : ℕ} (h2 g : Fin N → ℂ) :
    0 ≤ risMaxGain h2 g := sq_nonneg _

/-- Any unit-modulus RIS phase configuration satisfies $\tilde{H}_2 \le H_2$. -/
theorem risEffectiveGain_le_risMaxGain {N : ℕ} (g h2 θ : Fin N → ℂ)
    (hθ : ∀ i : Fin N, ‖θ i‖ = 1) :
    risEffectiveGain g h2 θ ≤ risMaxGain h2 g := by
  rw [risEffectiveGain_def, risMaxGain_def, risEffectiveChannel_def, doubleRayleighSum_def]
  have htri : ‖∑ i : Fin N, g i * θ i * h2 i‖ ≤ ∑ i : Fin N, ‖h2 i‖ * ‖g i‖ := by
    calc
      ‖∑ i : Fin N, g i * θ i * h2 i‖ ≤ ∑ i : Fin N, ‖g i * θ i * h2 i‖ := norm_sum_le _ _
      _ = ∑ i : Fin N, ‖h2 i‖ * ‖g i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, norm_mul, hθ i, mul_one, mul_comm]
  exact pow_le_pow_left₀ (norm_nonneg _) htri 2

/-- Coherent RIS phase vector $\theta_i^* = e^{-j(\angle g_i + \angle h_{2,i})}$ achieves $H_2$. -/
theorem risMaxGain_achieved {N : ℕ} (g h2 : Fin N → ℂ) :
    let θ : Fin N → ℂ := fun i ↦
      Complex.exp (-Complex.I * ↑(Complex.arg (g i) + Complex.arg (h2 i)))
    (∀ i, ‖θ i‖ = 1) ∧ risEffectiveGain g h2 θ = risMaxGain h2 g := by
  intro θ
  have hunit : ∀ i, ‖θ i‖ = 1 := fun i ↦ by
    dsimp [θ]
    have hrew : -Complex.I * ↑(Complex.arg (g i) + Complex.arg (h2 i)) =
        ↑(-(Complex.arg (g i) + Complex.arg (h2 i))) * Complex.I := by
      push_cast
      ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  refine ⟨hunit, ?_⟩
  rw [risEffectiveGain_def, risMaxGain_def, risEffectiveChannel_def, doubleRayleighSum_def]
  have hterm : ∀ i : Fin N, g i * θ i * h2 i = ((‖h2 i‖ * ‖g i‖ : ℝ) : ℂ) := fun i ↦ by
    have hg := (Complex.norm_mul_exp_arg_mul_I (g i)).symm
    have hh := (Complex.norm_mul_exp_arg_mul_I (h2 i)).symm
    conv_lhs => rw [hg, hh]
    dsimp [θ]
    have hexp :
        Complex.exp (↑(Complex.arg (g i)) * Complex.I) *
          (Complex.exp (-Complex.I * ↑(Complex.arg (g i) + Complex.arg (h2 i))) *
            Complex.exp (↑(Complex.arg (h2 i)) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      have hzero :
          ↑(Complex.arg (g i)) * Complex.I +
            (-Complex.I * ↑(Complex.arg (g i) + Complex.arg (h2 i)) +
              ↑(Complex.arg (h2 i)) * Complex.I) = 0 := by
        push_cast
        ring
      rw [hzero, Complex.exp_zero]
    calc
      (↑‖g i‖ * Complex.exp (↑(Complex.arg (g i)) * Complex.I)) *
          Complex.exp (-Complex.I * ↑(Complex.arg (g i) + Complex.arg (h2 i))) *
          (↑‖h2 i‖ * Complex.exp (↑(Complex.arg (h2 i)) * Complex.I))
        = (↑‖h2 i‖ * ↑‖g i‖) *
            (Complex.exp (↑(Complex.arg (g i)) * Complex.I) *
              (Complex.exp (-Complex.I * ↑(Complex.arg (g i) + Complex.arg (h2 i))) *
                Complex.exp (↑(Complex.arg (h2 i)) * Complex.I))) := by ring
      _ = ((‖h2 i‖ * ‖g i‖ : ℝ) : ℂ) := by rw [hexp, mul_one, Complex.ofReal_mul]
  simp_rw [hterm, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]

/-! ### Exact PDFs and Analytical Upper Bounds for $z$ and $H_2$ -/

/-- Exact probability density function of a single double-Rayleigh product $|h_{2,i}| |g_i|$
where $|h_{2,i}|^2 \sim \mathrm{Exp}(1/L_2)$ and $|g_i|^2 \sim \mathrm{Exp}(1/L_g)$ are independent:
$f_X(x) = \int_0^\infty \frac{2x}{L_2 L_g u} e^{-u/L_2 - x^2/(L_g u)}\,du$ for $x > 0$, and $0$ for
$x \le 0$. -/
def doubleRayleighPDF (L2 Lg x : ℝ) : ℝ :=
  if 0 < x then
    ∫ u in Ioi (0 : ℝ), (2 * x / (L2 * Lg * u)) * Real.exp (-(u / L2 + x ^ 2 / (Lg * u)))
  else 0

/-- Unfolding lemma for `doubleRayleighPDF`. -/
theorem doubleRayleighPDF_def (L2 Lg x : ℝ) :
    doubleRayleighPDF L2 Lg x =
      if 0 < x then
        ∫ u in Ioi (0 : ℝ), (2 * x / (L2 * Lg * u)) * Real.exp (-(u / L2 + x ^ 2 / (Lg * u)))
      else 0 := rfl

/-- Evaluation of `doubleRayleighPDF` on `x ≤ 0`. -/
@[simp]
theorem doubleRayleighPDF_of_nonpos (L2 Lg : ℝ) {x : ℝ} (hx : x ≤ 0) :
    doubleRayleighPDF L2 Lg x = 0 := by
  rw [doubleRayleighPDF_def, ite_eq_right (not_lt.2 hx)]

/-- Nonnegativity of `doubleRayleighPDF`. -/
theorem doubleRayleighPDF_nonneg {L2 Lg : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) (x : ℝ) :
    0 ≤ doubleRayleighPDF L2 Lg x := by
  rw [doubleRayleighPDF_def]
  split_ifs with hx
  · exact setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦ by positivity
  · exact le_rfl

/-- Exact probability density function of the $N$-fold double-Rayleigh sum
$z = \sum_{i=1}^N |h_{2,i}| |g_i|$ for $N \ge 1$ (defined by recursive positive convolution of
`doubleRayleighPDF`, and `0` at $N = 0$). -/
def doubleRayleighSumPDF : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 0
  | 1, L2, Lg, x => doubleRayleighPDF L2 Lg x
  | n + 2, L2, Lg, z =>
      if 0 < z then
        ∫ t in (0 : ℝ)..z, doubleRayleighSumPDF (n + 1) L2 Lg t * doubleRayleighPDF L2 Lg (z - t)
      else 0

/-- Evaluation of `doubleRayleighSumPDF` at $N = 1$. -/
@[simp]
theorem doubleRayleighSumPDF_one (L2 Lg x : ℝ) :
    doubleRayleighSumPDF 1 L2 Lg x = doubleRayleighPDF L2 Lg x := rfl

/-- Evaluation of `doubleRayleighSumPDF` at $N + 2$. -/
theorem doubleRayleighSumPDF_succ_succ (n : ℕ) (L2 Lg z : ℝ) :
    doubleRayleighSumPDF (n + 2) L2 Lg z =
      if 0 < z then
        ∫ t in (0 : ℝ)..z, doubleRayleighSumPDF (n + 1) L2 Lg t * doubleRayleighPDF L2 Lg (z - t)
      else 0 := rfl

/-- Evaluation of `doubleRayleighSumPDF` on $z \le 0$. -/
@[simp]
theorem doubleRayleighSumPDF_of_nonpos (N : ℕ) (L2 Lg : ℝ) {z : ℝ} (hz : z ≤ 0) :
    doubleRayleighSumPDF N L2 Lg z = 0 := by
  match N with
  | 0 => rfl
  | 1 => exact doubleRayleighPDF_of_nonpos L2 Lg hz
  | n + 2 => rw [doubleRayleighSumPDF_succ_succ, ite_eq_right (not_lt.2 hz)]

/-- Nonnegativity of `doubleRayleighSumPDF`. -/
theorem doubleRayleighSumPDF_nonneg (N : ℕ) {L2 Lg : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) (z : ℝ) :
    0 ≤ doubleRayleighSumPDF N L2 Lg z := by
  induction N generalizing z with
  | zero => exact le_rfl
  | succ n ih =>
    cases n with
    | zero => exact doubleRayleighPDF_nonneg hL2 hLg z
    | succ m =>
      rw [doubleRayleighSumPDF_succ_succ]
      split_ifs with hz
      · exact intervalIntegral.integral_nonneg hz.le fun t _ ↦
          mul_nonneg (ih t) (doubleRayleighPDF_nonneg hL2 hLg (z - t))
      · exact le_rfl

/-- Exact probability density function of $H_2 = z^2$:
$f_{H_2}(H_2) = \frac{1}{2\sqrt{H_2}} f_z(\sqrt{H_2})$ for $H_2 > 0$, and $0$ for $H_2 \le 0$. -/
def risMaxGainPDF (N : ℕ) (L2 Lg h : ℝ) : ℝ :=
  if 0 < h then doubleRayleighSumPDF N L2 Lg (Real.sqrt h) / (2 * Real.sqrt h) else 0

/-- Unfolding lemma for `risMaxGainPDF`. -/
theorem risMaxGainPDF_def (N : ℕ) (L2 Lg h : ℝ) :
    risMaxGainPDF N L2 Lg h =
      if 0 < h then doubleRayleighSumPDF N L2 Lg (Real.sqrt h) / (2 * Real.sqrt h) else 0 := rfl

/-- Evaluation of `risMaxGainPDF` on $h > 0$. -/
theorem risMaxGainPDF_of_pos (N : ℕ) (L2 Lg : ℝ) {h : ℝ} (hh : 0 < h) :
    risMaxGainPDF N L2 Lg h = doubleRayleighSumPDF N L2 Lg (Real.sqrt h) / (2 * Real.sqrt h) :=
  ite_eq_left hh

/-- Evaluation of `risMaxGainPDF` on $h \le 0$. -/
@[simp]
theorem risMaxGainPDF_of_nonpos (N : ℕ) (L2 Lg : ℝ) {h : ℝ} (hh : h ≤ 0) :
    risMaxGainPDF N L2 Lg h = 0 :=
  ite_eq_right (not_lt.2 hh)

/-- Nonnegativity of `risMaxGainPDF`. -/
theorem risMaxGainPDF_nonneg (N : ℕ) {L2 Lg : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) (h : ℝ) :
    0 ≤ risMaxGainPDF N L2 Lg h := by
  rw [risMaxGainPDF_def]
  split_ifs with hh
  · exact div_nonneg (doubleRayleighSumPDF_nonneg N hL2 hLg _) (by positivity)
  · exact le_rfl

/-! ### Analytical Proof of the Double-Rayleigh Sum PDF Bound (Eq. 1 & Eq. 2) -/

private noncomputable def gammaUpperFactor (N : ℕ) : ℝ :=
  (Real.pi / (2 * Real.sqrt 2)) ^ N

private lemma gammaUpperFactor_pos (N : ℕ) : 0 < gammaUpperFactor N := by
  dsimp [gammaUpperFactor]
  positivity

private lemma gammaUpperFactor_mul_gammaPDFReal {N : ℕ} (hN : 1 ≤ N) {L2 Lg z : ℝ}
    (hL2 : 0 < L2) (hLg : 0 < Lg) (hz : 0 < z) :
    gammaUpperFactor N * gammaPDFReal ((3 * N : ℝ) / 2) (2 / risScaleC2 L2 Lg) z =
      (risConstC1 N / risScaleC2 L2 Lg) *
        (z / risScaleC2 L2 Lg) ^ (((3 * N : ℝ) - 2) / 2) *
        Real.exp (-2 * z / risScaleC2 L2 Lg) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hC2 : 0 < risScaleC2 L2 Lg := risScaleC2_pos hL2 hLg
  have hshape : (0 : ℝ) < (3 * N : ℝ) / 2 := by positivity
  have hGamma : Real.Gamma ((3 * N : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hshape).ne'
  rw [gammaPDFReal, ite_eq_left hz.le, risConstC1_eq_pi_pow_div_gamma]
  have hexp_sub : (3 * N : ℝ) / 2 - 1 = ((3 * N : ℝ) - 2) / 2 := by ring
  have hexp_arg : -(2 / risScaleC2 L2 Lg * z) = -2 * z / risScaleC2 L2 Lg := by ring
  have hpow_rate :
      (2 / risScaleC2 L2 Lg) ^ ((3 * N : ℝ) / 2) * z ^ (((3 * N : ℝ) - 2) / 2) =
        ((2 : ℝ) ^ ((3 * N : ℝ) / 2) / risScaleC2 L2 Lg) *
          (z / risScaleC2 L2 Lg) ^ (((3 * N : ℝ) - 2) / 2) := by
    rw [Real.div_rpow (by positivity) hC2.le, Real.div_rpow hz.le hC2.le]
    have hsplit : risScaleC2 L2 Lg ^ ((3 * N : ℝ) / 2) =
        risScaleC2 L2 Lg * risScaleC2 L2 Lg ^ (((3 * N : ℝ) - 2) / 2) := by
      conv_lhs => rw [show (3 * N : ℝ) / 2 = 1 + ((3 * N : ℝ) - 2) / 2 by ring]
      rw [Real.rpow_add hC2, Real.rpow_one]
    rw [hsplit]
    field_simp [hC2.ne']
  have htwo_pow : (2 : ℝ) ^ ((3 * N : ℝ) / 2) = (2 * Real.sqrt 2) ^ N := by
    have hsqrt : (2 : ℝ) * Real.sqrt 2 = (2 : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      calc
        (2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [Real.rpow_one]
        _ = (2 : ℝ) ^ ((1 : ℝ) + 1 / 2) :=
          (Real.rpow_add (by norm_num : (0 : ℝ) < 2) (1 : ℝ) (1 / 2)).symm
        _ = (2 : ℝ) ^ ((3 : ℝ) / 2) := by norm_num
    rw [hsqrt, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [hexp_sub, hexp_arg]
  dsimp [gammaUpperFactor]
  rw [div_pow, ← htwo_pow]
  calc
    (Real.pi ^ N / (2 : ℝ) ^ ((3 * N : ℝ) / 2)) *
        ((2 / risScaleC2 L2 Lg) ^ ((3 * N : ℝ) / 2) / Real.Gamma ((3 * N : ℝ) / 2) *
          z ^ (((3 * N : ℝ) - 2) / 2) * Real.exp (-2 * z / risScaleC2 L2 Lg))
      = (Real.pi ^ N / (2 : ℝ) ^ ((3 * N : ℝ) / 2)) *
          (((2 / risScaleC2 L2 Lg) ^ ((3 * N : ℝ) / 2) * z ^ (((3 * N : ℝ) - 2) / 2)) /
            Real.Gamma ((3 * N : ℝ) / 2) * Real.exp (-2 * z / risScaleC2 L2 Lg)) := by ring
    _ = (Real.pi ^ N / (2 : ℝ) ^ ((3 * N : ℝ) / 2)) *
          ((((2 : ℝ) ^ ((3 * N : ℝ) / 2) / risScaleC2 L2 Lg) *
            (z / risScaleC2 L2 Lg) ^ (((3 * N : ℝ) - 2) / 2)) /
            Real.Gamma ((3 * N : ℝ) / 2) * Real.exp (-2 * z / risScaleC2 L2 Lg)) := by
          rw [hpow_rate]
    _ = (Real.pi ^ N / Real.Gamma ((3 * N : ℝ) / 2) / risScaleC2 L2 Lg) *
          (z / risScaleC2 L2 Lg) ^ (((3 * N : ℝ) - 2) / 2) *
          Real.exp (-2 * z / risScaleC2 L2 Lg) := by
          have h2ne : (2 : ℝ) ^ ((3 * N : ℝ) / 2) ≠ 0 := by positivity
          field_simp [h2ne, hGamma, hC2.ne']

private lemma integral_Ioi_gaussian_half {α : ℝ} (hα : 0 < α) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-(α * y ^ 2)) = Real.sqrt (Real.pi / α) / 2 := by
  have hint : Integrable (fun y : ℝ ↦ Real.exp (-α * y ^ 2)) volume := integrable_exp_neg_mul_sq hα
  have hfull : ∫ y : ℝ, Real.exp (-(α * y ^ 2)) = Real.sqrt (Real.pi / α) := by
    simpa [neg_mul] using integral_gaussian α
  have hsplit : (∫ y in Iic (0 : ℝ), Real.exp (-(α * y ^ 2))) +
      (∫ y in Ioi (0 : ℝ), Real.exp (-(α * y ^ 2))) = ∫ y : ℝ, Real.exp (-(α * y ^ 2)) := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.integrableOn.congr_fun (fun y _ ↦ by ring_nf) measurableSet_Iic)
      (hint.integrableOn.congr_fun (fun y _ ↦ by ring_nf) measurableSet_Ioi),
      Iic_union_Ioi, setIntegral_univ]
  have hsymm : ∫ y in Iic (0 : ℝ), Real.exp (-(α * y ^ 2)) =
      ∫ y in Ioi (0 : ℝ), Real.exp (-(α * y ^ 2)) := by
    have hpre : (Neg.neg ⁻¹' Ioi (0 : ℝ) : Set ℝ) = Iio 0 := by ext y; simp
    have hmap := MeasureTheory.setIntegral_map (μ := (volume : Measure ℝ)) (g := Neg.neg)
      (f := fun y : ℝ ↦ Real.exp (-(α * y ^ 2))) (s := Ioi 0) measurableSet_Ioi
      (Measurable.aestronglyMeasurable (by fun_prop)) measurable_neg.aemeasurable
    rw [Measure.map_neg_eq_self, hpre] at hmap
    rw [← setIntegral_congr_set Iio_ae_eq_Iic, hmap]
    exact setIntegral_congr_fun measurableSet_Iio fun y _ ↦ by ring_nf
  linarith

private lemma integrableOn_cosh_kernel {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t : ℝ ↦ (1 / t) * Real.exp (-(α * (t + 1 / t)))) (Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ (1 / t) * Real.exp (-(α * (t + 1 / t)))) (Ioc 0 1) := by
    refine (integrableOn_const (C := 1 / α) (hs := measure_Ioc_lt_top.ne)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht0, _⟩
    rw [Real.norm_of_nonneg (by positivity)]
    have hbound : Real.exp (-(α * (t + 1 / t))) ≤ Real.exp (-(α / t)) := by
      apply Real.exp_le_exp.2
      have hpos : 0 < α * t := mul_pos hα ht0
      nlinarith [show α * (t + 1 / t) = α * t + α / t by ring]
    have hexp : 1 + α / t ≤ Real.exp (α / t) := by linarith [Real.add_one_le_exp (α / t)]
    have hle : Real.exp (-(α / t)) ≤ (1 + α / t)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) hexp
    have hprod : (1 / t) * (1 + α / t)⁻¹ ≤ 1 / α := by
      have htne : t ≠ 0 := ht0.ne'
      have h1t : 1 + α / t = (t + α) / t := by field_simp [htne]
      rw [h1t, inv_div, one_div_mul_eq_div, div_div, mul_comm (t + α) t, ← div_div,
        div_self htne]
      exact one_div_le_one_div_of_le hα (le_add_of_nonneg_left ht0.le)
    exact (mul_le_mul_of_nonneg_left (hbound.trans hle) (by positivity)).trans hprod
  have h2 : IntegrableOn (fun t : ℝ ↦ (1 / t) * Real.exp (-(α * (t + 1 / t)))) (Ioi 1) := by
    have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t)) (Ioi 1) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.2 hα) 1
    refine hexp.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : (1 : ℝ) < t)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1t : 1 / t ≤ 1 := div_le_one_of_le₀ ht.le (by positivity)
    have hexp_le : Real.exp (-(α * (t + 1 / t))) ≤ Real.exp (-α * t) := by
      apply Real.exp_le_exp.2
      have hpos : 0 < α * (1 / t) := by positivity
      linarith [show -(α * (t + 1 / t)) = -α * t - α * (1 / t) by ring]
    calc
      (1 / t) * Real.exp (-(α * (t + 1 / t))) ≤ 1 * Real.exp (-α * t) :=
        mul_le_mul h1t hexp_le (Real.exp_nonneg _) zero_le_one
      _ = Real.exp (-α * t) := one_mul _
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h1.union h2

private lemma integral_cosh_kernel_Ioi_zero_eq_two_mul {α : ℝ} (hα : 0 < α) :
    ∫ t in Ioi (0 : ℝ), (1 / t) * Real.exp (-(α * (t + 1 / t))) =
      2 * ∫ t in Ioi (1 : ℝ), (1 / t) * Real.exp (-(α * (t + 1 / t))) := by
  have hint := integrableOn_cosh_kernel hα
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one))]
  have hleft : ∫ t in Ioc (0 : ℝ) 1, (1 / t) * Real.exp (-(α * (t + 1 / t))) =
      ∫ t in Ioi (1 : ℝ), (1 / t) * Real.exp (-(α * (t + 1 / t))) := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have himg : Inv.inv '' Ioi (1 : ℝ) = Ioo (0 : ℝ) 1 := by
      ext y
      simp only [mem_image, mem_Ioi, mem_Ioo]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨inv_pos.2 (zero_lt_one.trans hs), inv_lt_one_of_one_lt₀ hs⟩
      · rintro ⟨hy0, hy1⟩
        exact ⟨y⁻¹, one_lt_inv₀ hy0 |>.2 hy1, inv_inv y⟩
    have hderiv : ∀ s ∈ Ioi (1 : ℝ), HasDerivWithinAt Inv.inv (-(s ^ 2)⁻¹) (Ioi 1) s := fun s hs ↦
      (hasDerivAt_inv (zero_lt_one.trans hs).ne').hasDerivWithinAt
    have hinj : InjOn Inv.inv (Ioi (1 : ℝ)) := inv_injective.injOn
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 1 < s) ↦ ?_
    have hs0 : 0 < s := zero_lt_one.trans hs
    rw [abs_neg, abs_of_pos (inv_pos.2 (sq_pos_of_pos hs0)), smul_eq_mul]
    have harg : α * (s⁻¹ + 1 / s⁻¹) = α * (s + 1 / s) := by
      simp only [one_div, inv_inv, add_comm]
    rw [harg]
    field_simp [hs0.ne']
  linarith

private lemma integral_cosh_kernel_Ioi_one_le {α : ℝ} (hα : 0 < α) :
    ∫ t in Ioi (1 : ℝ), (1 / t) * Real.exp (-(α * (t + 1 / t))) ≤
      Real.exp (-(2 * α)) * (Real.sqrt (Real.pi / α) / 2) := by
  let w : ℝ → ℝ := fun t ↦ Real.sqrt t - 1 / Real.sqrt t
  let w' : ℝ → ℝ := fun t ↦ (t + 1) / (2 * t * Real.sqrt t)
  have hw_deriv : ∀ t ∈ Ioi (1 : ℝ), HasDerivWithinAt w (w' t) (Ioi 1) t := by
    intro t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
    have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht0.ne'
    have hsub := h1.sub (h1.inv hsqrt_pos.ne')
    have heq : Real.sqrt - Real.sqrt⁻¹ = w := by
      ext x; simp [w, one_div]
    rw [heq] at hsub
    refine hsub.hasDerivWithinAt.congr_deriv ?_
    dsimp [w']
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
    rw [hsq]
    field_simp [ht0.ne', hsqrt_pos.ne']
    ring
  have hw'_pos : ∀ t ∈ Ioi (1 : ℝ), 0 < w' t := fun t ht ↦ by
    dsimp [w']
    have ht0 : 0 < t := zero_lt_one.trans ht
    positivity
  have hw_inj : InjOn w (Ioi (1 : ℝ)) := by
    refine (strictMonoOn_of_deriv_pos (convex_Ioi 1) ?_ ?_).injOn
    · intro t ht
      exact (hw_deriv t ht).continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      rw [((hw_deriv t ht).hasDerivAt (Ioi_mem_nhds ht)).deriv]
      exact hw'_pos t ht
  have hw_img : w '' Ioi (1 : ℝ) = Ioi 0 := by
    ext y
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩
      dsimp [w]
      have hsq : 1 < Real.sqrt t := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one ht
      have hinv : 1 / Real.sqrt t < 1 := div_lt_one (zero_lt_one.trans hsq) |>.2 hsq
      linarith
    · intro hy
      let s : ℝ := (y + Real.sqrt (y ^ 2 + 4)) / 2
      have hdisc : y < Real.sqrt (y ^ 2 + 4) := by
        calc
          y = Real.sqrt (y ^ 2) := (Real.sqrt_sq hy.le).symm
          _ < Real.sqrt (y ^ 2 + 4) := Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith)
      have hs1 : 1 < s := by
        dsimp [s]
        have hgt : 2 < y + Real.sqrt (y ^ 2 + 4) := by
          have h2 : 2 < Real.sqrt (y ^ 2 + 4) := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
            exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
          linarith
        linarith
      have hs_prod : s * (Real.sqrt (y ^ 2 + 4) - y) / 2 = 1 := by
        dsimp [s]
        have hsq : Real.sqrt (y ^ 2 + 4) ^ 2 = y ^ 2 + 4 := Real.sq_sqrt (by positivity)
        have hdiff : (y + Real.sqrt (y ^ 2 + 4)) * (Real.sqrt (y ^ 2 + 4) - y) = 4 := by
          nlinarith [hsq]
        linarith
      refine ⟨s ^ 2, by nlinarith, ?_⟩
      dsimp [w]
      have hs0 : 0 < s := zero_lt_one.trans hs1
      rw [Real.sqrt_sq hs0.le]
      have hinv_s : 1 / s = (Real.sqrt (y ^ 2 + 4) - y) / 2 := by
        rw [div_eq_iff hs0.ne']
        linarith [hs_prod]
      rw [hinv_s]
      ring
  have hgauss_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-(2 * α)) * Real.exp (-(α * y ^ 2)))
      (Ioi 0) := by
    exact ((integrable_exp_neg_mul_sq hα).const_mul (Real.exp (-(2 * α)))).integrableOn.congr_fun
      (fun y _ ↦ by ring_nf) measurableSet_Ioi
  have hsubst :
      ∫ t in Ioi (1 : ℝ), w' t * (Real.exp (-(2 * α)) * Real.exp (-(α * w t ^ 2))) =
        ∫ y in Ioi (0 : ℝ), Real.exp (-(2 * α)) * Real.exp (-(α * y ^ 2)) := by
    rw [← hw_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hw_deriv hw_inj]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [abs_of_pos (hw'_pos t ht), smul_eq_mul]
  have hdom : IntegrableOn
      (fun t : ℝ ↦ w' t * (Real.exp (-(2 * α)) * Real.exp (-(α * w t ^ 2)))) (Ioi 1) := by
    have hiff := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hw_deriv
      hw_inj (fun y : ℝ ↦ Real.exp (-(2 * α)) * Real.exp (-(α * y ^ 2)))).1
      (by rwa [hw_img])
    exact hiff.congr_fun
      (fun t ht ↦ by dsimp only; rw [abs_of_pos (hw'_pos t ht), smul_eq_mul]) measurableSet_Ioi
  have hpoint : ∀ t ∈ Ioi (1 : ℝ),
      (1 / t) * Real.exp (-(α * (t + 1 / t))) ≤
        w' t * (Real.exp (-(2 * α)) * Real.exp (-(α * w t ^ 2))) := by
    intro t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
    have harg : α * (t + 1 / t) = 2 * α + α * w t ^ 2 := by
      dsimp [w]
      have hmul : Real.sqrt t * (1 / Real.sqrt t) = 1 := mul_one_div_cancel hsqrt_pos.ne'
      have hinv_sq : (1 / Real.sqrt t) ^ 2 = 1 / t := by
        rw [one_div, inv_pow, hsq, one_div]
      have h1 : (Real.sqrt t - 1 / Real.sqrt t) ^ 2 = t + 1 / t - 2 := by
        calc
          (Real.sqrt t - 1 / Real.sqrt t) ^ 2
            = Real.sqrt t ^ 2 - 2 * (Real.sqrt t * (1 / Real.sqrt t)) + (1 / Real.sqrt t) ^ 2 := by
                ring
          _ = t + 1 / t - 2 := by rw [hsq, hmul, hinv_sq]; ring
      rw [h1]
      ring
    have hexp_eq : Real.exp (-(α * (t + 1 / t))) =
        Real.exp (-(2 * α)) * Real.exp (-(α * w t ^ 2)) := by
      rw [harg, neg_add, Real.exp_add]
    have hamgm : 1 / t ≤ w' t := by
      dsimp [w']
      have h2 : 2 * Real.sqrt t ≤ t + 1 := by
        nlinarith [sq_nonneg (Real.sqrt t - 1), hsq]
      rw [div_le_div_iff₀ ht0 (by positivity)]
      nlinarith [hsq]
    rw [hexp_eq]
    exact mul_le_mul_of_nonneg_right hamgm (by positivity)
  calc
    ∫ t in Ioi (1 : ℝ), (1 / t) * Real.exp (-(α * (t + 1 / t)))
      ≤ ∫ t in Ioi (1 : ℝ), w' t * (Real.exp (-(2 * α)) * Real.exp (-(α * w t ^ 2))) :=
        setIntegral_mono_on ((integrableOn_cosh_kernel hα).mono_set (Ioi_subset_Ioi zero_le_one))
          hdom measurableSet_Ioi hpoint
    _ = ∫ y in Ioi (0 : ℝ), Real.exp (-(2 * α)) * Real.exp (-(α * y ^ 2)) := hsubst
    _ = Real.exp (-(2 * α)) * ∫ y in Ioi (0 : ℝ), Real.exp (-(α * y ^ 2)) :=
        integral_const_mul _ _
    _ = Real.exp (-(2 * α)) * (Real.sqrt (Real.pi / α) / 2) := by
        rw [integral_Ioi_gaussian_half hα]

private lemma doubleRayleighPDF_le_gammaPDF {L2 Lg : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) (x : ℝ) :
    doubleRayleighPDF L2 Lg x ≤
      gammaUpperFactor 1 * gammaPDFReal ((3 * (1 : ℕ) : ℝ) / 2) (2 / risScaleC2 L2 Lg) x := by
  have hC2 : 0 < risScaleC2 L2 Lg := risScaleC2_pos hL2 hLg
  rcases le_or_gt x 0 with hx | hx
  · rw [doubleRayleighPDF_of_nonpos L2 Lg hx]
    exact mul_nonneg (gammaUpperFactor_pos 1).le
      (gammaPDFReal_nonneg (by positivity) (by positivity) x)
  · rw [gammaUpperFactor_mul_gammaPDFReal le_rfl hL2 hLg hx, doubleRayleighPDF_def, ite_eq_left hx]
    let C2 : ℝ := risScaleC2 L2 Lg
    let c : ℝ := x * Real.sqrt (L2 / Lg)
    let α : ℝ := x / C2
    have hc : 0 < c := by positivity
    have hα : 0 < α := by positivity
    have hC2_sq : C2 ^ 2 = L2 * Lg := Real.sq_sqrt (mul_pos hL2 hLg).le
    have hsubst :
        ∫ u in Ioi (0 : ℝ), (2 * x / (L2 * Lg * u)) * Real.exp (-(u / L2 + x ^ 2 / (Lg * u))) =
          (2 * x / C2 ^ 2) * ∫ t in Ioi (0 : ℝ), (1 / t) * Real.exp (-(α * (t + 1 / t))) := by
      have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
        (fun u : ℝ ↦ (2 * x / (L2 * Lg * u)) * Real.exp (-(u / L2 + x ^ 2 / (Lg * u))))
        (0 : ℝ) hc
      rw [mul_zero, smul_eq_mul] at hcomp
      have hcomp' :
          ∫ u in Ioi (0 : ℝ), (2 * x / (L2 * Lg * u)) * Real.exp (-(u / L2 + x ^ 2 / (Lg * u))) =
            c * ∫ t in Ioi (0 : ℝ),
              (2 * x / (L2 * Lg * (c * t))) *
                Real.exp (-((c * t) / L2 + x ^ 2 / (Lg * (c * t)))) := by
        rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
      rw [hcomp', ← integral_const_mul c, ← integral_const_mul (2 * x / C2 ^ 2)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have harg1 : (c * t) / L2 = α * t := by
        dsimp [c, α, C2, risScaleC2]
        rw [Real.sqrt_div hL2.le, Real.sqrt_mul hL2.le]
        have hsqL2 : Real.sqrt L2 ^ 2 = L2 := Real.sq_sqrt hL2.le
        field_simp [hL2.ne', hLg.ne', (Real.sqrt_pos.2 hL2).ne', (Real.sqrt_pos.2 hLg).ne']
        nlinarith [hsqL2]
      have harg2 : x ^ 2 / (Lg * (c * t)) = α * (1 / t) := by
        dsimp [c, α, C2, risScaleC2]
        rw [Real.sqrt_div hL2.le, Real.sqrt_mul hL2.le]
        have hsqLg : Real.sqrt Lg ^ 2 = Lg := Real.sq_sqrt hLg.le
        field_simp [hx.ne', ht.ne', hL2.ne', hLg.ne',
          (Real.sqrt_pos.2 hL2).ne', (Real.sqrt_pos.2 hLg).ne']
        nlinarith [hsqLg]
      have hsum : (c * t) / L2 + x ^ 2 / (Lg * (c * t)) = α * (t + 1 / t) := by
        rw [harg1, harg2]
        ring
      have hpre : c * ((2 * x / (L2 * Lg * (c * t))) *
          Real.exp (-((c * t) / L2 + x ^ 2 / (Lg * (c * t))))) =
          (2 * x / C2 ^ 2) * ((1 / t) * Real.exp (-(α * (t + 1 / t)))) := by
        rw [hsum, hC2_sq]
        field_simp [hc.ne', ht.ne', hL2.ne', hLg.ne']
      exact hpre
    rw [hsubst, integral_cosh_kernel_Ioi_zero_eq_two_mul hα]
    have hbound :
        (2 * x / C2 ^ 2) * (2 * ∫ t in Ioi (1 : ℝ), (1 / t) * Real.exp (-(α * (t + 1 / t)))) ≤
          (2 * x / C2 ^ 2) * (2 * (Real.exp (-(2 * α)) * (Real.sqrt (Real.pi / α) / 2))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (integral_cosh_kernel_Ioi_one_le hα) (by norm_num)) (by positivity)
    refine hbound.trans_eq ?_
    have hC1_1 : risConstC1 1 = 2 * Real.sqrt Real.pi := by
      rw [risConstC1_def]
      simp only [Nat.cast_one, mul_one, pow_one]
      have hG : Real.Gamma (3 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      rw [mul_div_cancel_right₀ _ hG, ← Real.sqrt_eq_rpow]
    rw [hC1_1]
    simp only [Nat.cast_one]
    have hexp_1 : ((3 * (1 : ℝ) - 2) / 2 : ℝ) = 1 / 2 := by norm_num
    rw [hexp_1, ← Real.sqrt_eq_rpow]
    have hsqrt_div : Real.sqrt (Real.pi / α) = Real.sqrt Real.pi / Real.sqrt α :=
      Real.sqrt_div Real.pi_pos.le α
    have hsqrt_α : Real.sqrt α = Real.sqrt (x / C2) := rfl
    have hsqrt_xC2 : Real.sqrt (x / C2) = Real.sqrt x / Real.sqrt C2 := Real.sqrt_div hx.le C2
    have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    have hsqC2 : Real.sqrt C2 ^ 2 = C2 := Real.sq_sqrt hC2.le
    have hexp_arg : -(2 * α) = -2 * x / C2 := by dsimp [α]; ring
    rw [hsqrt_div, hsqrt_α, hsqrt_xC2, hexp_arg]
    dsimp only [C2]
    field_simp [hC2.ne', (Real.sqrt_pos.2 hx).ne', (Real.sqrt_pos.2 hC2).ne']
    nlinarith [hsqx, hsqC2]

private lemma gammaPDFReal_conv_gammaPDFReal {a b r z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hz : 0 < z) :
    ∫ t in (0 : ℝ)..z, gammaPDFReal a r t * gammaPDFReal b r (z - t) =
      gammaPDFReal (a + b) r z := by
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hGab : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  rw [intervalIntegral.integral_of_le hz.le, gammaPDFReal, ite_eq_left hz.le]
  have hcongr : ∫ t in Ioc (0 : ℝ) z, gammaPDFReal a r t * gammaPDFReal b r (z - t) =
      ∫ t in Ioc (0 : ℝ) z,
        (r ^ (a + b) / (Real.Gamma a * Real.Gamma b) * Real.exp (-(r * z))) *
          (t ^ (a - 1) * (z - t) ^ (b - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht.1.le
    have hzt0 : 0 ≤ z - t := sub_nonneg.2 ht.2
    rw [gammaPDFReal, ite_eq_left ht0, gammaPDFReal, ite_eq_left hzt0, Real.rpow_add hr]
    have hexp : Real.exp (-(r * t)) * Real.exp (-(r * (z - t))) = Real.exp (-(r * z)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      (r ^ a / Real.Gamma a * t ^ (a - 1) * Real.exp (-(r * t))) *
          (r ^ b / Real.Gamma b * (z - t) ^ (b - 1) * Real.exp (-(r * (z - t))))
        = (r ^ a * r ^ b / (Real.Gamma a * Real.Gamma b) *
            (Real.exp (-(r * t)) * Real.exp (-(r * (z - t))))) *
            (t ^ (a - 1) * (z - t) ^ (b - 1)) := by ring
      _ = (r ^ a * r ^ b / (Real.Gamma a * Real.Gamma b) * Real.exp (-(r * z))) *
            (t ^ (a - 1) * (z - t) ^ (b - 1)) := by rw [hexp]
  rw [hcongr, integral_const_mul, ← intervalIntegral.integral_of_le hz.le]
  have hbeta := Complex.betaIntegral_scaled (a : ℂ) (b : ℂ) hz
  have hgamma := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (by simpa using ha : 0 < (a : ℂ).re) (by simpa using hb : 0 < (b : ℂ).re)
  have hcast_int :
      ((∫ t in (0 : ℝ)..z, t ^ (a - 1) * (z - t) ^ (b - 1) : ℝ) : ℂ) =
        ∫ t in (0 : ℝ)..z, (t : ℂ) ^ ((a : ℂ) - 1) * ((z : ℂ) - t) ^ ((b : ℂ) - 1) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hz.le] at ht
    have ht0 : 0 ≤ t := ht.1
    have hzt0 : 0 ≤ z - t := sub_nonneg.2 ht.2
    rw [Complex.ofReal_mul, Complex.ofReal_cpow ht0, Complex.ofReal_cpow hzt0]
    push_cast
    rfl
  have hbeta_real : ∫ t in (0 : ℝ)..z, t ^ (a - 1) * (z - t) ^ (b - 1) =
      z ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
    have h1 : ((∫ t in (0 : ℝ)..z, t ^ (a - 1) * (z - t) ^ (b - 1) : ℝ) : ℂ) *
        Complex.Gamma ((a : ℂ) + (b : ℂ)) =
        (z : ℂ) ^ ((a : ℂ) + (b : ℂ) - 1) * (Complex.Gamma a * Complex.Gamma b) := by
      rw [hcast_int, hbeta, mul_assoc, mul_comm (Complex.betaIntegral _ _), hgamma]
    have hre := congrArg Complex.re h1
    have hG_ab : (Complex.Gamma ((a : ℂ) + (b : ℂ))).re = Real.Gamma (a + b) := by
      rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.ofReal_re]
    have hG_a : (Complex.Gamma a).re = Real.Gamma a := by
      rw [Complex.Gamma_ofReal, Complex.ofReal_re]
    have hG_b : (Complex.Gamma b).re = Real.Gamma b := by
      rw [Complex.Gamma_ofReal, Complex.ofReal_re]
    have hGa_im : (Complex.Gamma a).im = 0 := by rw [Complex.Gamma_ofReal, Complex.ofReal_im]
    have hGb_im : (Complex.Gamma b).im = 0 := by rw [Complex.Gamma_ofReal, Complex.ofReal_im]
    have hpow_re : ((z : ℂ) ^ ((a : ℂ) + (b : ℂ) - 1)).re = z ^ (a + b - 1) := by
      have hcast_exp : ((a : ℂ) + (b : ℂ) - 1) = ((a + b - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast_exp, ← Complex.ofReal_cpow hz.le, Complex.ofReal_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, hG_ab, hG_a, hG_b, hGa_im, hGb_im, mul_zero, hpow_re] at hre
    rw [← mul_div_assoc, eq_div_iff hGab]
    linarith
  rw [hbeta_real]
  field_simp [hGa, hGb, hGab]

/-- Measurability of the single-element double-Rayleigh PDF `doubleRayleighPDF L2 Lg`. -/
theorem measurable_doubleRayleighPDF (L2 Lg : ℝ) :
    Measurable (doubleRayleighPDF L2 Lg) := by
  have hint_meas : Measurable (fun x : ℝ ↦
      ∫ u in Ioi (0 : ℝ), (2 * x / (L2 * Lg * u)) * Real.exp (-(u / L2 + x ^ 2 / (Lg * u)))) := by
    have h2 : StronglyMeasurable (fun p : ℝ × ℝ ↦
        (2 * p.1 / (L2 * Lg * p.2)) * Real.exp (-(p.2 / L2 + p.1 ^ 2 / (Lg * p.2)))) :=
      (by fun_prop : Measurable (fun p : ℝ × ℝ ↦
        (2 * p.1 / (L2 * Lg * p.2)) *
          Real.exp (-(p.2 / L2 + p.1 ^ 2 / (Lg * p.2))))).stronglyMeasurable
    exact h2.integral_prod_right'.measurable
  exact Measurable.ite measurableSet_Ioi hint_meas measurable_const

/-- Uniform boundedness of the single-element double-Rayleigh PDF `doubleRayleighPDF L2 Lg`. -/
theorem doubleRayleighPDF_le_const {L2 Lg : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, doubleRayleighPDF L2 Lg x ≤ M := by
  have hC2 : 0 < risScaleC2 L2 Lg := risScaleC2_pos hL2 hLg
  set r : ℝ := 2 / risScaleC2 L2 Lg
  have hr : 0 < r := by positivity
  have hG : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hG1 : 0 < gammaUpperFactor 1 := gammaUpperFactor_pos 1
  refine ⟨gammaUpperFactor 1 * (r ^ ((3 : ℝ) / 2) / Real.Gamma (3 / 2) / Real.sqrt r),
    by positivity, fun x ↦ ?_⟩
  refine (doubleRayleighPDF_le_gammaPDF hL2 hLg x).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (gammaUpperFactor_pos 1).le
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [gammaPDFReal, ite_eq_right (not_le.2 hx)]
    positivity
  · rw [gammaPDFReal, ite_eq_left le_rfl]
    norm_num
    positivity
  · simp only [Nat.cast_one, mul_one]
    rw [gammaPDFReal, ite_eq_left hx.le]
    have hexp_sub : (3 : ℝ) / 2 - 1 = 1 / 2 := by norm_num
    rw [hexp_sub, ← Real.sqrt_eq_rpow]
    have hsqrt_le : Real.sqrt x * Real.exp (-(r * x)) ≤ 1 / Real.sqrt r := by
      have h1 : Real.sqrt (r * x) ≤ Real.exp (r * x) := by
        have hrx : 0 ≤ r * x := by positivity
        have hsq : Real.sqrt (r * x) ≤ 1 + r * x := by
          nlinarith [sq_nonneg (Real.sqrt (r * x) - 1), Real.sq_sqrt hrx]
        linarith [Real.add_one_le_exp (r * x)]
      have h2 : Real.sqrt (r * x) * Real.exp (-(r * x)) ≤ 1 := by
        calc
          Real.sqrt (r * x) * Real.exp (-(r * x)) ≤ Real.exp (r * x) * Real.exp (-(r * x)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [Real.sqrt_mul hr.le] at h2
      rw [le_div_iff₀ (Real.sqrt_pos.2 hr), mul_comm _ (Real.sqrt r), ← mul_assoc]
      exact h2
    calc
      r ^ ((3 : ℝ) / 2) / Real.Gamma (3 / 2) * Real.sqrt x * Real.exp (-(r * x))
        = (r ^ ((3 : ℝ) / 2) / Real.Gamma (3 / 2)) * (Real.sqrt x * Real.exp (-(r * x))) := by
            ring
      _ ≤ (r ^ ((3 : ℝ) / 2) / Real.Gamma (3 / 2)) * (1 / Real.sqrt r) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = r ^ ((3 : ℝ) / 2) / Real.Gamma (3 / 2) / Real.sqrt r := by ring

/-- Integrability of the single-element double-Rayleigh PDF `doubleRayleighPDF L2 Lg`. -/
theorem integrable_doubleRayleighPDF {L2 Lg : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) :
    Integrable (doubleRayleighPDF L2 Lg) := by
  have hC2 : 0 < risScaleC2 L2 Lg := risScaleC2_pos hL2 hLg
  have hint := (integrable_gammaPDFReal (by norm_num : (0 : ℝ) < (3 * (1 : ℕ) : ℝ) / 2)
    (by positivity : 0 < 2 / risScaleC2 L2 Lg)).const_mul (gammaUpperFactor 1)
  refine hint.mono' (measurable_doubleRayleighPDF L2 Lg).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (doubleRayleighPDF_nonneg hL2 hLg x)]
  exact doubleRayleighPDF_le_gammaPDF hL2 hLg x

/-- Measurability of the $N$-fold double-Rayleigh sum PDF `doubleRayleighSumPDF N L2 Lg`. -/
theorem measurable_doubleRayleighSumPDF (N : ℕ) (L2 Lg : ℝ) :
    Measurable (doubleRayleighSumPDF N L2 Lg) := by
  induction N with
  | zero => exact measurable_const
  | succ n ih =>
    cases n with
    | zero => exact measurable_doubleRayleighPDF L2 Lg
    | succ m =>
      have hconv_meas : Measurable (fun z : ℝ ↦
          if 0 < z then
            ∫ t in (0 : ℝ)..z,
              doubleRayleighSumPDF (m + 1) L2 Lg t * doubleRayleighPDF L2 Lg (z - t)
          else 0) := by
        have hker : Measurable (fun p : ℝ × ℝ ↦
            if p.2 ∈ Ioc (0 : ℝ) p.1 then
              doubleRayleighSumPDF (m + 1) L2 Lg p.2 * doubleRayleighPDF L2 Lg (p.1 - p.2)
            else 0) := by
          have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc (0 : ℝ) p.1} := by
            simp only [mem_Ioc]
            exact (measurableSet_lt measurable_const measurable_snd).inter
              (measurableSet_le measurable_snd measurable_fst)
          refine Measurable.ite hset ?_ measurable_const
          exact (ih.comp measurable_snd).mul
            ((measurable_doubleRayleighPDF L2 Lg).comp (measurable_fst.sub measurable_snd))
        have hint_eq : (fun z : ℝ ↦ if 0 < z then ∫ t in (0 : ℝ)..z,
            doubleRayleighSumPDF (m + 1) L2 Lg t * doubleRayleighPDF L2 Lg (z - t) else 0) =
            fun z : ℝ ↦ ∫ t : ℝ, if t ∈ Ioc (0 : ℝ) z then
              doubleRayleighSumPDF (m + 1) L2 Lg t * doubleRayleighPDF L2 Lg (z - t)
            else 0 := by
          funext z
          split_ifs with hz
          · rw [intervalIntegral.integral_of_le hz.le, ← integral_indicator measurableSet_Ioc]
            refine MeasureTheory.integral_congr_ae (ae_of_all _ fun t ↦ ?_)
            by_cases ht : t ∈ Ioc (0 : ℝ) z <;> simp [ht]
          · refine Eq.symm (integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_))
            exact ite_eq_right fun ht ↦ hz (ht.1.trans_le ht.2)
        rw [hint_eq]
        exact hker.stronglyMeasurable.integral_prod_right'.measurable
      exact hconv_meas

/-- Uniform boundedness of the $N$-fold double-Rayleigh sum PDF `doubleRayleighSumPDF N L2 Lg`. -/
theorem doubleRayleighSumPDF_le_const (N : ℕ) {L2 Lg : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ, doubleRayleighSumPDF N L2 Lg z ≤ M := by
  have hC2 : 0 < risScaleC2 L2 Lg := risScaleC2_pos hL2 hLg
  have hrate : 0 < 2 / risScaleC2 L2 Lg := by positivity
  obtain ⟨M1, hM1_nonneg, hM1⟩ := doubleRayleighPDF_le_const hL2 hLg
  induction N with
  | zero => exact ⟨0, le_rfl, fun _ ↦ le_rfl⟩
  | succ n ih =>
    cases n with
    | zero => exact ⟨M1, hM1_nonneg, hM1⟩
    | succ m =>
      obtain ⟨Mm, hMm_nonneg, hMm⟩ := ih
      refine ⟨Mm * gammaUpperFactor 1, mul_nonneg hMm_nonneg (gammaUpperFactor_pos 1).le,
        fun z ↦ ?_⟩
      rcases le_or_gt z 0 with hz | hz
      · rw [doubleRayleighSumPDF_of_nonpos (m + 2) L2 Lg hz]
        exact mul_nonneg hMm_nonneg (gammaUpperFactor_pos 1).le
      · rw [doubleRayleighSumPDF_succ_succ, ite_eq_left hz]
        have hint_rhs : IntervalIntegrable
            (fun t : ℝ ↦ Mm * (gammaUpperFactor 1 *
              gammaPDFReal (3 / 2) (2 / risScaleC2 L2 Lg) (z - t)))
            volume 0 z := by
          have hg := (integrable_gammaPDFReal (by norm_num : (0 : ℝ) < 3 / 2) hrate).comp_sub_left z
          exact ((hg.const_mul (gammaUpperFactor 1)).const_mul Mm).intervalIntegrable
        have hint_lhs : IntervalIntegrable
            (fun t : ℝ ↦ doubleRayleighSumPDF (m + 1) L2 Lg t * doubleRayleighPDF L2 Lg (z - t))
            volume 0 z := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le]
          refine (integrableOn_const (C := Mm * M1) (hs := measure_Ioc_lt_top.ne)).mono'
            ((measurable_doubleRayleighSumPDF (m + 1) L2 Lg).mul
              ((measurable_doubleRayleighPDF L2 Lg).comp
                (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [Real.norm_of_nonneg (mul_nonneg (doubleRayleighSumPDF_nonneg (m + 1) hL2 hLg t)
            (doubleRayleighPDF_nonneg hL2 hLg (z - t)))]
          exact mul_le_mul (hMm t) (hM1 (z - t)) (doubleRayleighPDF_nonneg hL2 hLg (z - t))
            hMm_nonneg
        have hmono : ∫ t in (0 : ℝ)..z,
            doubleRayleighSumPDF (m + 1) L2 Lg t * doubleRayleighPDF L2 Lg (z - t) ≤
            ∫ t in (0 : ℝ)..z,
              Mm * (gammaUpperFactor 1 * gammaPDFReal (3 / 2) (2 / risScaleC2 L2 Lg) (z - t)) := by
          refine intervalIntegral.integral_mono_on hz.le hint_lhs hint_rhs fun t _ ↦ ?_
          refine mul_le_mul (hMm t) ?_ (doubleRayleighPDF_nonneg hL2 hLg (z - t)) hMm_nonneg
          simpa using doubleRayleighPDF_le_gammaPDF hL2 hLg (z - t)
        refine hmono.trans ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← mul_assoc,
          intervalIntegral.integral_of_le hz.le]
        conv_rhs => rw [← mul_one (Mm * gammaUpperFactor 1)]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hMm_nonneg (gammaUpperFactor_pos 1).le)
        have hsub : ∫ t in Ioc (0 : ℝ) z, gammaPDFReal (3 / 2) (2 / risScaleC2 L2 Lg) (z - t) =
            ∫ y in Ico (0 : ℝ) z, gammaPDFReal (3 / 2) (2 / risScaleC2 L2 Lg) y := by
          have himg : (fun t : ℝ ↦ z - t) '' Ioc (0 : ℝ) z = Ico (0 : ℝ) z := by
            ext y
            simp only [mem_image, mem_Ioc, mem_Ico]
            constructor
            · rintro ⟨t, ⟨ht0, htz⟩, rfl⟩
              exact ⟨sub_nonneg.2 htz, sub_lt_self z ht0⟩
            · rintro ⟨hy0, hyz⟩
              exact ⟨z - y, ⟨sub_pos.2 hyz, sub_le_self z hy0⟩, sub_sub_cancel z y⟩
          have hderiv : ∀ t ∈ Ioc (0 : ℝ) z,
              HasDerivWithinAt (fun t : ℝ ↦ z - t) (-1) (Ioc 0 z) t := fun t _ ↦
            ((hasDerivAt_id t).const_sub z).hasDerivWithinAt
          have hinj : InjOn (fun t : ℝ ↦ z - t) (Ioc (0 : ℝ) z) := fun a _ b _ h ↦ by linarith
          rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hderiv hinj]
          refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
          simp
        rw [hsub]
        have hle1 : ∫ y in Ico (0 : ℝ) z, gammaPDFReal (3 / 2) (2 / risScaleC2 L2 Lg) y ≤
            ∫ y : ℝ, gammaPDFReal (3 / 2) (2 / risScaleC2 L2 Lg) y :=
          setIntegral_le_integral (integrable_gammaPDFReal (by norm_num) hrate)
            (ae_of_all _ fun y ↦ gammaPDFReal_nonneg (by norm_num) hrate y)
        have hint1 : ∫ y : ℝ, gammaPDFReal (3 / 2) (2 / risScaleC2 L2 Lg) y = 1 := by
          have hlin : ∫⁻ x : ℝ, ENNReal.ofReal (gammaPDFReal (3 / 2) (2 / risScaleC2 L2 Lg) x) =
              1 := lintegral_gammaPDF_eq_one (by norm_num : (0 : ℝ) < 3 / 2) hrate
          have hnn := ae_of_all volume
            (fun y : ℝ ↦ gammaPDFReal_nonneg (by norm_num : (0 : ℝ) < 3 / 2) hrate y)
          rw [← ofReal_integral_eq_lintegral_ofReal
            (integrable_gammaPDFReal (by norm_num) hrate) hnn] at hlin
          have hpos_int : 0 ≤ ∫ y : ℝ, gammaPDFReal (3 / 2) (2 / risScaleC2 L2 Lg) y :=
            integral_nonneg (gammaPDFReal_nonneg (by norm_num) hrate)
          exact ENNReal.ofReal_eq_one.1 hlin
        linarith

private lemma doubleRayleighSumPDF_le_gammaPDF (N : ℕ) {L2 Lg : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) :
    ∀ z : ℝ, doubleRayleighSumPDF N L2 Lg z ≤
      gammaUpperFactor N * gammaPDFReal ((3 * N : ℝ) / 2) (2 / risScaleC2 L2 Lg) z := by
  have hC2 : 0 < risScaleC2 L2 Lg := risScaleC2_pos hL2 hLg
  have hrate : 0 < 2 / risScaleC2 L2 Lg := by positivity
  obtain ⟨M1, hM1_nonneg, hM1⟩ := doubleRayleighPDF_le_const hL2 hLg
  induction N with
  | zero =>
    intro z
    simp [doubleRayleighSumPDF, gammaPDFReal]
  | succ n ih =>
    cases n with
    | zero => exact doubleRayleighPDF_le_gammaPDF hL2 hLg
    | succ m =>
      intro z
      rcases le_or_gt z 0 with hz | hz
      · rw [doubleRayleighSumPDF_of_nonpos (m + 2) L2 Lg hz]
        exact mul_nonneg (gammaUpperFactor_pos (m + 2)).le
          (gammaPDFReal_nonneg (by positivity) hrate z)
      · rw [doubleRayleighSumPDF_succ_succ, ite_eq_left hz]
        obtain ⟨Mm, hMm_nonneg, hMm⟩ := doubleRayleighSumPDF_le_const (m + 1) hL2 hLg
        have ha : (0 : ℝ) < (3 * ((m + 1 : ℕ) : ℝ)) / 2 := by positivity
        have hb : (0 : ℝ) < (3 * ((1 : ℕ) : ℝ)) / 2 := by positivity
        have hsum_shape : (3 * ((m + 1 : ℕ) : ℝ)) / 2 + (3 * ((1 : ℕ) : ℝ)) / 2 =
            (3 * ((m + 2 : ℕ) : ℝ)) / 2 := by
          push_cast
          ring
        have hfac_mul : gammaUpperFactor (m + 1) * gammaUpperFactor 1 =
            gammaUpperFactor (m + 2) := by
          dsimp [gammaUpperFactor]
          rw [← pow_add]
        have hconv := gammaPDFReal_conv_gammaPDFReal ha hb hrate hz
        have hint_lhs : IntervalIntegrable
            (fun t : ℝ ↦ doubleRayleighSumPDF (m + 1) L2 Lg t * doubleRayleighPDF L2 Lg (z - t))
            volume 0 z := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le]
          refine (integrableOn_const (C := Mm * M1) (hs := measure_Ioc_lt_top.ne)).mono'
            ((measurable_doubleRayleighSumPDF (m + 1) L2 Lg).mul
              ((measurable_doubleRayleighPDF L2 Lg).comp
                (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [Real.norm_of_nonneg (mul_nonneg (doubleRayleighSumPDF_nonneg (m + 1) hL2 hLg t)
            (doubleRayleighPDF_nonneg hL2 hLg (z - t)))]
          exact mul_le_mul (hMm t) (hM1 (z - t)) (doubleRayleighPDF_nonneg hL2 hLg (z - t))
            hMm_nonneg
        have hint_rhs : IntervalIntegrable
            (fun t : ℝ ↦
              (gammaUpperFactor (m + 1) *
                gammaPDFReal ((3 * ((m + 1 : ℕ) : ℝ)) / 2) (2 / risScaleC2 L2 Lg) t) *
              (gammaUpperFactor 1 *
                gammaPDFReal ((3 * ((1 : ℕ) : ℝ)) / 2) (2 / risScaleC2 L2 Lg) (z - t)))
            volume 0 z := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le]
          have ha_sub : (1 : ℝ) / 2 ≤ (3 * ((m + 1 : ℕ) : ℝ)) / 2 - 1 := by
            have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
            linarith
          have hb_sub : (3 * ((1 : ℕ) : ℝ)) / 2 - 1 = 1 / 2 := by norm_num
          set Ca : ℝ := (2 / risScaleC2 L2 Lg) ^ ((3 * ((m + 1 : ℕ) : ℝ)) / 2) /
            Real.Gamma ((3 * ((m + 1 : ℕ) : ℝ)) / 2) * z ^ ((3 * ((m + 1 : ℕ) : ℝ)) / 2 - 1)
          set Cb : ℝ := (2 / risScaleC2 L2 Lg) ^ ((3 * ((1 : ℕ) : ℝ)) / 2) /
            Real.Gamma ((3 * ((1 : ℕ) : ℝ)) / 2) * z ^ ((1 : ℝ) / 2)
          have hCa_nn : 0 ≤ Ca := by
            have := Real.Gamma_pos_of_pos ha
            positivity
          have hCb_nn : 0 ≤ Cb := by
            have := Real.Gamma_pos_of_pos hb
            positivity
          refine (integrableOn_const
            (C := (gammaUpperFactor (m + 1) * Ca) * (gammaUpperFactor 1 * Cb))
            (hs := measure_Ioc_lt_top.ne)).mono'
            (((measurable_gammaPDFReal _ _).const_mul _).mul
              (((measurable_gammaPDFReal _ _).comp (measurable_const.sub measurable_id)).const_mul
                _)).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have ht0 : 0 ≤ t := ht.1.le
          have hzt0 : 0 ≤ z - t := sub_nonneg.2 ht.2
          have hga_nn : 0 ≤ gammaPDFReal _ _ t := gammaPDFReal_nonneg ha hrate t
          have hgb_nn : 0 ≤ gammaPDFReal _ _ (z - t) := gammaPDFReal_nonneg hb hrate (z - t)
          rw [Real.norm_of_nonneg (mul_nonneg
            (mul_nonneg (gammaUpperFactor_pos (m + 1)).le hga_nn)
            (mul_nonneg (gammaUpperFactor_pos 1).le hgb_nn))]
          have hga_le :
              gammaPDFReal ((3 * ((m + 1 : ℕ) : ℝ)) / 2) (2 / risScaleC2 L2 Lg) t ≤ Ca := by
            rw [gammaPDFReal, ite_eq_left ht0]
            have hexp_le : Real.exp (-(2 / risScaleC2 L2 Lg * t)) ≤ 1 :=
              Real.exp_le_one_iff.2 (by linarith [show 0 ≤ 2 / risScaleC2 L2 Lg * t by positivity])
            have hpow_le : t ^ ((3 * ((m + 1 : ℕ) : ℝ)) / 2 - 1) ≤
                z ^ ((3 * ((m + 1 : ℕ) : ℝ)) / 2 - 1) :=
              Real.rpow_le_rpow ht0 ht.2 (by linarith)
            calc
              (2 / risScaleC2 L2 Lg) ^ ((3 * ((m + 1 : ℕ) : ℝ)) / 2) /
                  Real.Gamma ((3 * ((m + 1 : ℕ) : ℝ)) / 2) *
                  t ^ ((3 * ((m + 1 : ℕ) : ℝ)) / 2 - 1) * Real.exp (-(2 / risScaleC2 L2 Lg * t))
                ≤ (2 / risScaleC2 L2 Lg) ^ ((3 * ((m + 1 : ℕ) : ℝ)) / 2) /
                    Real.Gamma ((3 * ((m + 1 : ℕ) : ℝ)) / 2) *
                    z ^ ((3 * ((m + 1 : ℕ) : ℝ)) / 2 - 1) * 1 := by
                  have hGa := Real.Gamma_pos_of_pos ha
                  gcongr
              _ = Ca := mul_one _
          have hgb_le : gammaPDFReal ((3 * ((1 : ℕ) : ℝ)) / 2) (2 / risScaleC2 L2 Lg) (z - t) ≤
              Cb := by
            rw [gammaPDFReal, ite_eq_left hzt0, hb_sub]
            have hexp_le : Real.exp (-(2 / risScaleC2 L2 Lg * (z - t))) ≤ 1 :=
              Real.exp_le_one_iff.2
                (by linarith [show 0 ≤ 2 / risScaleC2 L2 Lg * (z - t) by positivity])
            have hpow_le : (z - t) ^ ((1 : ℝ) / 2) ≤ z ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow hzt0 (sub_le_self z ht0) (by norm_num)
            calc
              (2 / risScaleC2 L2 Lg) ^ ((3 * ((1 : ℕ) : ℝ)) / 2) /
                  Real.Gamma ((3 * ((1 : ℕ) : ℝ)) / 2) *
                  (z - t) ^ ((1 : ℝ) / 2) * Real.exp (-(2 / risScaleC2 L2 Lg * (z - t)))
                ≤ (2 / risScaleC2 L2 Lg) ^ ((3 * ((1 : ℕ) : ℝ)) / 2) /
                    Real.Gamma ((3 * ((1 : ℕ) : ℝ)) / 2) *
                    z ^ ((1 : ℝ) / 2) * 1 := by
                  have hGb := Real.Gamma_pos_of_pos hb
                  gcongr
              _ = Cb := mul_one _
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left hga_le (gammaUpperFactor_pos (m + 1)).le)
            (mul_le_mul_of_nonneg_left hgb_le (gammaUpperFactor_pos 1).le)
            (mul_nonneg (gammaUpperFactor_pos 1).le hgb_nn)
            (mul_nonneg (gammaUpperFactor_pos (m + 1)).le hCa_nn)
        calc
          ∫ t in (0 : ℝ)..z,
              doubleRayleighSumPDF (m + 1) L2 Lg t * doubleRayleighPDF L2 Lg (z - t)
            ≤ ∫ t in (0 : ℝ)..z,
                (gammaUpperFactor (m + 1) *
                  gammaPDFReal ((3 * ((m + 1 : ℕ) : ℝ)) / 2) (2 / risScaleC2 L2 Lg) t) *
                (gammaUpperFactor 1 *
                  gammaPDFReal ((3 * ((1 : ℕ) : ℝ)) / 2) (2 / risScaleC2 L2 Lg) (z - t)) := by
              refine intervalIntegral.integral_mono_on hz.le hint_lhs hint_rhs fun t _ ↦ ?_
              exact mul_le_mul (ih t) (doubleRayleighPDF_le_gammaPDF hL2 hLg (z - t))
                (doubleRayleighPDF_nonneg hL2 hLg (z - t))
                (mul_nonneg (gammaUpperFactor_pos (m + 1)).le
                  (gammaPDFReal_nonneg ha hrate t))
          _ = (gammaUpperFactor (m + 1) * gammaUpperFactor 1) *
                ∫ t in (0 : ℝ)..z,
                  gammaPDFReal ((3 * ((m + 1 : ℕ) : ℝ)) / 2) (2 / risScaleC2 L2 Lg) t *
                  gammaPDFReal ((3 * ((1 : ℕ) : ℝ)) / 2) (2 / risScaleC2 L2 Lg) (z - t) := by
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun t _ ↦ ?_
              ring
          _ = gammaUpperFactor (m + 2) *
                gammaPDFReal ((3 * ((m + 2 : ℕ) : ℝ)) / 2) (2 / risScaleC2 L2 Lg) z := by
              rw [hfac_mul, hconv, hsum_shape]

/-- Integrability of the $N$-fold double-Rayleigh sum PDF `doubleRayleighSumPDF N L2 Lg`. -/
theorem integrable_doubleRayleighSumPDF {N : ℕ} (hN : 1 ≤ N) {L2 Lg : ℝ}
    (hL2 : 0 < L2) (hLg : 0 < Lg) :
    Integrable (doubleRayleighSumPDF N L2 Lg) := by
  have hC2 : 0 < risScaleC2 L2 Lg := risScaleC2_pos hL2 hLg
  have hdom := (integrable_gammaPDFReal
    (by positivity : (0 : ℝ) < (3 * (N : ℝ)) / 2)
    (by positivity : 0 < 2 / risScaleC2 L2 Lg)).const_mul (gammaUpperFactor N)
  refine hdom.mono' (measurable_doubleRayleighSumPDF N L2 Lg).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (doubleRayleighSumPDF_nonneg N hL2 hLg z)]
  exact doubleRayleighSumPDF_le_gammaPDF N hL2 hLg z

/-- Upper bound on the PDF of the $N$-fold double-Rayleigh amplitude sum
$z = \sum_{i=1}^N |h_{2,i}| |g_i|$:
$f_z(z) \le \frac{C_1}{C_2} \left(\frac{z}{C_2}\right)^{\frac{3N-2}{2}} e^{-2z/C_2}$ for $z > 0$
and $N \ge 1$. -/
theorem doubleRayleighSumPDF_le_bound {N : ℕ} (hN : 1 ≤ N) {L2 Lg z : ℝ}
    (hL2 : 0 < L2) (hLg : 0 < Lg) (hz : 0 < z) :
    doubleRayleighSumPDF N L2 Lg z ≤
      (risConstC1 N / risScaleC2 L2 Lg) *
        (z / risScaleC2 L2 Lg) ^ (((3 * N : ℝ) - 2) / 2) *
        Real.exp (-2 * z / risScaleC2 L2 Lg) := by
  refine (doubleRayleighSumPDF_le_gammaPDF N hL2 hLg z).trans_eq ?_
  exact gammaUpperFactor_mul_gammaPDFReal hN hL2 hLg hz

/-- Upper bound on the PDF of the optimal RIS-aided channel gain $H_2 = z^2$:
$f_{H_2}(H_2) \le \frac{C_1}{C_2} \frac{1}{2\sqrt{H_2}}
\left(\frac{\sqrt{H_2}}{C_2}\right)^{\frac{3N-2}{2}} e^{-\frac{2\sqrt{H_2}}{C_2}}$
for $H_2 > 0$ and $N \ge 1$. -/
theorem risMaxGainPDF_le_bound {N : ℕ} (hN : 1 ≤ N) {L2 Lg h : ℝ}
    (hL2 : 0 < L2) (hLg : 0 < Lg) (hh : 0 < h) :
    risMaxGainPDF N L2 Lg h ≤
      (risConstC1 N / risScaleC2 L2 Lg) * (1 / (2 * Real.sqrt h)) *
        (Real.sqrt h / risScaleC2 L2 Lg) ^ (((3 * N : ℝ) - 2) / 2) *
        Real.exp (-2 * Real.sqrt h / risScaleC2 L2 Lg) := by
  rw [risMaxGainPDF_of_pos N L2 Lg hh]
  have hsqrt : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hb := doubleRayleighSumPDF_le_bound hN hL2 hLg hsqrt
  calc
    doubleRayleighSumPDF N L2 Lg (Real.sqrt h) / (2 * Real.sqrt h)
      ≤ ((risConstC1 N / risScaleC2 L2 Lg) *
          (Real.sqrt h / risScaleC2 L2 Lg) ^ (((3 * N : ℝ) - 2) / 2) *
          Real.exp (-2 * Real.sqrt h / risScaleC2 L2 Lg)) / (2 * Real.sqrt h) :=
        div_le_div_of_nonneg_right hb (by positivity)
    _ = (risConstC1 N / risScaleC2 L2 Lg) * (1 / (2 * Real.sqrt h)) *
          (Real.sqrt h / risScaleC2 L2 Lg) ^ (((3 * N : ℝ) - 2) / 2) *
          Real.exp (-2 * Real.sqrt h / risScaleC2 L2 Lg) := by ring

/-- Integrability of the conditioning kernel defining `doubleRayleighPDF L2 Lg x` for $x > 0$. -/
theorem integrableOn_doubleRayleighKernel {L2 Lg x : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hx : 0 < x) :
    IntegrableOn
      (fun u : ℝ ↦ (2 * x / (L2 * Lg * u)) * Real.exp (-(u / L2 + x ^ 2 / (Lg * u)))) (Ioi 0) := by
  have hC2 : 0 < risScaleC2 L2 Lg := risScaleC2_pos hL2 hLg
  set c : ℝ := x * Real.sqrt (L2 / Lg)
  set α : ℝ := x / risScaleC2 L2 Lg
  have hc : 0 < c := by positivity
  have hα : 0 < α := by positivity
  have hC2_sq : risScaleC2 L2 Lg ^ 2 = L2 * Lg := Real.sq_sqrt (mul_pos hL2 hLg).le
  have himg : (fun t : ℝ ↦ c * t) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext u
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩
      positivity
    · intro hu
      exact ⟨u / c, by positivity, mul_div_cancel₀ u hc.ne'⟩
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ c * t) c (Ioi 0) t := fun t _ ↦ by
    simpa using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ c * t) (Ioi 0) := fun a _ b _ h ↦ mul_left_cancel₀ hc.ne' h
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  have hbase : IntegrableOn
      (fun t : ℝ ↦ (2 * x / risScaleC2 L2 Lg ^ 2) * ((1 / t) * Real.exp (-(α * (t + 1 / t)))))
      (Ioi 0) :=
    (integrableOn_cosh_kernel hα).const_mul _
  refine hbase.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  rw [abs_of_pos hc, smul_eq_mul]
  have harg1 : (c * t) / L2 = α * t := by
    dsimp [c, α, risScaleC2]
    rw [Real.sqrt_div hL2.le, Real.sqrt_mul hL2.le]
    have hsqL2 : Real.sqrt L2 ^ 2 = L2 := Real.sq_sqrt hL2.le
    field_simp [hL2.ne', hLg.ne', (Real.sqrt_pos.2 hL2).ne', (Real.sqrt_pos.2 hLg).ne']
    nlinarith [hsqL2]
  have harg2 : x ^ 2 / (Lg * (c * t)) = α * (1 / t) := by
    dsimp [c, α, risScaleC2]
    rw [Real.sqrt_div hL2.le, Real.sqrt_mul hL2.le]
    have hsqLg : Real.sqrt Lg ^ 2 = Lg := Real.sq_sqrt hLg.le
    field_simp [hx.ne', ht.ne', hL2.ne', hLg.ne',
      (Real.sqrt_pos.2 hL2).ne', (Real.sqrt_pos.2 hLg).ne']
    nlinarith [hsqLg]
  have hsum : (c * t) / L2 + x ^ 2 / (Lg * (c * t)) = α * (t + 1 / t) := by
    rw [harg1, harg2]
    ring
  rw [hsum, hC2_sq]
  field_simp [hc.ne', ht.ne', hL2.ne', hLg.ne']

end Papers.arxiv_2301_13243
