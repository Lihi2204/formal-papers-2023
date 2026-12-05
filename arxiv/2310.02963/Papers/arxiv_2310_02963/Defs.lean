module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Xiong, Fan Liu, "SNR-Adaptive
   Ranging Waveform Design Based on Ziv-Zakai Bound Optimization", arXiv:2310.02963 (v1),
   https://arxiv.org/abs/2310.02963v1, DOI: https://doi.org/10.1109/LSP.2023.3320893. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.DCTIV
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral

/-!
# Definitions for SNR-Adaptive Ranging Waveform Design via Ziv–Zakai Bound Optimization

This module formalizes the mathematical system model, performance bounds, continuous variational
formulation, and DCT-IV discretized optimization problem from Yifeng Xiong and Fan Liu,
"SNR-Adaptive Ranging Waveform Design Based on Ziv-Zakai Bound Optimization"
(`arXiv:2310.02963v1`).

## Main declarations

* `Papers.arxiv_2310_02963.autocorr`, `Papers.arxiv_2310_02963.signalSNR`,
  `Papers.arxiv_2310_02963.normalizedAutocorr`: continuous-time waveform autocorrelation,
  signal-to-noise ratio, and normalized distance-rescaled autocorrelation function, together with
  the $L^2$ waveform bridge lemmas `autocorr_zero_eq`, `autocorr_zero_nonneg`,
  `signalSNR_eq_autocorr_zero`, `autocorr_neg_eq`, `autocorr_le_zero`, and
  `normalizedAutocorr_autocorr_le_one`.
* `Papers.arxiv_2310_02963.meanSquareBandwidth`, `Papers.arxiv_2310_02963.rmsBandwidth`,
  `Papers.arxiv_2310_02963.rangingCRB`, `Papers.arxiv_2310_02963.rangingCRB_scale_snr`:
  mean-square bandwidth $\beta^2$, root-mean-square bandwidth $\beta = \sqrt{\beta^2}$, and the
  Cramér–Rao bound for range estimation, exhibiting linear scaling in $\mathrm{SNR}^{-1}$.
* `Papers.arxiv_2310_02963.zzbScalarKernel`, `Papers.arxiv_2310_02963.zzbFunctional`:
  scalar Gaussian $Q$-function integrand kernel and continuous Ziv–Zakai bound (ZZB) functional.
* `Papers.arxiv_2310_02963.continuousFeasibleSet`: feasible set of normalized baseband
  autocorrelation functions with non-negative, bandlimited power spectral density.
* `Papers.arxiv_2310_02963.samplePoint`, `Papers.arxiv_2310_02963.zzbDiscreteObj`,
  `Papers.arxiv_2310_02963.temporalFeasibleSet`,
  `Papers.arxiv_2310_02963.frequencyFeasibleSet`,
  `Papers.arxiv_2310_02963.discreteFeasibleSet`: uniform grid discretization, discrete ZZB
  objective, and DCT-IV temporal/frequency feasible polyhedra.

## Source correspondence

Anchored to `ZZB.tex` (`arXiv:2310.02963v1`):
* Section II (Eqs. (1)–(4)): `autocorr`, `signalSNR`, `normalizedAutocorr`, `autocorr_zero_eq`,
  `autocorr_zero_nonneg`, `signalSNR_eq_autocorr_zero`, `autocorr_neg_eq`, `autocorr_le_zero`,
  `normalizedAutocorr_autocorr_le_one`, `zzbScalarKernel`, `zzbFunctional`.
* Section II, Remark 1 (, Eq. (5)): `meanSquareBandwidth`, `rmsBandwidth`,
  `rangingCRB`, `rangingCRB_scale_snr`.
* Section III (, Eq. (6)): `continuousFeasibleSet`.
* Section III (, Eqs. (7)–(8), (10), (12)): `samplePoint`,
  `zzbDiscreteObj`, `temporalFeasibleSet`, `frequencyFeasibleSet`, `discreteFeasibleSet`.

## Formalization Notes

* Section II, Remark 1 (`ZZB.tex:78`, after Eq. (5)) omits the square root when printing
  $\beta = \int_{-\infty}^{\infty} f^2 |S(f)|^2\,df / \int_{-\infty}^{\infty} |S(f)|^2\,df$
  as the root-mean-square bandwidth, whereas Eq. (5) uses $\beta^2$ in
  $\mathrm{CRB}(d) = c^2 (8\pi^2 \beta^2 \mathrm{SNR})^{-1}$ and Section IV Eq. (15) evaluates
  $\beta^2$ on a uniform spectrum of bandwidth $B$ as $\int_0^B f^2 B^{-1}\,df = B^2/3$. Here
  `meanSquareBandwidth` models the printed ratio $\beta^2$ and `rmsBandwidth` takes its
  square root $\beta = \sqrt{\beta^2}$.
* See `README.md#formalization-notes` for discrepancies in Eq. (15) and Eqs. (17)–(18).
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2310_02963

/-! ### Continuous-Time Signal Model, CRB, and ZZB Functional -/

section ContinuousModel

/-- The autocorrelation function $R(\tau) = \int_{-\infty}^{\infty} s(t - \tau) s(t)\,dt$ of a
real-valued transmitted waveform $s : \mathbb{R} \to \mathbb{R}$ at delay
$\tau \in \mathbb{R}$. -/
noncomputable def autocorr (s : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ t : ℝ, s (t - τ) * s t

/-- Definitional formula for `autocorr`. -/
theorem autocorr_def (s : ℝ → ℝ) (τ : ℝ) :
    autocorr s τ = ∫ t : ℝ, s (t - τ) * s t := by
  rfl

/-- At zero delay $\tau = 0$, the autocorrelation equals the signal energy
$R(0) = \int_{-\infty}^{\infty} s(t)^2\,dt$. -/
theorem autocorr_zero_eq (s : ℝ → ℝ) :
    autocorr s 0 = ∫ t : ℝ, s t ^ 2 := by
  rw [autocorr_def]
  simp_rw [sub_zero, ← sq]

/-- Zero-delay autocorrelation is non-negative for every real waveform. -/
theorem autocorr_zero_nonneg (s : ℝ → ℝ) : 0 ≤ autocorr s 0 := by
  rw [autocorr_zero_eq]
  exact MeasureTheory.integral_nonneg fun t ↦ sq_nonneg (s t)

/-- Evenness of the real waveform autocorrelation: $R(-\tau) = R(\tau)$ for all $\tau \in
\mathbb{R}$. -/
theorem autocorr_neg_eq (s : ℝ → ℝ) (τ : ℝ) :
    autocorr s (-τ) = autocorr s τ := by
  rw [autocorr_def, autocorr_def,
    ← MeasureTheory.integral_sub_right_eq_self (fun t : ℝ ↦ s (t - -τ) * s t) τ]
  congr 1
  ext t
  rw [sub_neg_eq_add, sub_add_cancel, mul_comm]

/-- Cauchy–Schwarz peak bound for finite-energy measurable waveforms: $R(\tau) \le R(0)$ for all
$\tau \in \mathbb{R}$. -/
theorem autocorr_le_zero {s : ℝ → ℝ} (hsm : AEStronglyMeasurable s volume)
    (hs : Integrable (fun t : ℝ ↦ s t ^ 2)) (τ : ℝ) :
    autocorr s τ ≤ autocorr s 0 := by
  have hsm_shift : AEStronglyMeasurable (fun t : ℝ ↦ s (t - τ)) volume :=
    hsm.comp_measurePreserving (MeasureTheory.measurePreserving_sub_right volume τ)
  have hs_shift : Integrable (fun t : ℝ ↦ s (t - τ) ^ 2) := hs.comp_sub_right τ
  have hsq_sum : Integrable (fun t : ℝ ↦ s (t - τ) ^ 2 + s t ^ 2) := hs_shift.add hs
  have hprod : Integrable (fun t : ℝ ↦ s (t - τ) * s t) := by
    refine (hsq_sum.div_const 2).mono' (hsm_shift.mul hsm) ?_
    refine Filter.Eventually.of_forall fun t ↦ ?_
    rw [Real.norm_eq_abs]
    have hsq : 0 ≤ (|s (t - τ)| - |s t|) ^ 2 := sq_nonneg _
    have habs : |s (t - τ) * s t| = |s (t - τ)| * |s t| := abs_mul _ _
    nlinarith [sq_abs (s (t - τ)), sq_abs (s t)]
  have hdiff_nonneg : 0 ≤ ∫ t : ℝ, (s (t - τ) - s t) ^ 2 :=
    MeasureTheory.integral_nonneg fun t ↦ sq_nonneg _
  have hfun : (fun t : ℝ ↦ (s (t - τ) - s t) ^ 2) =
      fun t : ℝ ↦ (s (t - τ) ^ 2 + s t ^ 2) - 2 * (s (t - τ) * s t) := by
    ext t
    ring
  rw [hfun, MeasureTheory.integral_sub hsq_sum (hprod.const_mul 2),
    MeasureTheory.integral_add hs_shift hs, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun t : ℝ ↦ s t ^ 2) τ,
    ← autocorr_zero_eq, ← autocorr_def] at hdiff_nonneg
  linarith

/-- Signal-to-noise ratio $\mathrm{SNR} = \frac{1}{N_0} \int_{-\infty}^{\infty} s(t)^2\,dt$
under white Gaussian noise with one-sided power spectral density $N_0$. -/
noncomputable def signalSNR (s : ℝ → ℝ) (N₀ : ℝ) : ℝ :=
  (1 / N₀) * ∫ t : ℝ, s t ^ 2

/-- Definitional formula for `signalSNR`. -/
theorem signalSNR_def (s : ℝ → ℝ) (N₀ : ℝ) :
    signalSNR s N₀ = (1 / N₀) * ∫ t : ℝ, s t ^ 2 := by
  rfl

/-- Signal-to-noise ratio expressed in terms of the zero-lag autocorrelation $R(0)$:
$\mathrm{SNR} = N_0^{-1} R(0)$. -/
theorem signalSNR_eq_autocorr_zero (s : ℝ → ℝ) (N₀ : ℝ) :
    signalSNR s N₀ = (1 / N₀) * autocorr s 0 := by
  rw [signalSNR_def, autocorr_zero_eq]

/-- Normalized and distance-rescaled autocorrelation function
$\widetilde{R}(x) = R(x / c) / R(0)$ for propagation speed $c$ and range offset $x$. -/
noncomputable def normalizedAutocorr (R : ℝ → ℝ) (c x : ℝ) : ℝ :=
  R (x / c) / R 0

/-- Definitional formula for `normalizedAutocorr`. -/
theorem normalizedAutocorr_def (R : ℝ → ℝ) (c x : ℝ) :
    normalizedAutocorr R c x = R (x / c) / R 0 := by
  rfl

/-- At zero range offset, a normalized autocorrelation with nonzero peak satisfies
$\widetilde{R}(0) = 1$. -/
@[simp, grind =]
theorem normalizedAutocorr_zero {R : ℝ → ℝ} (hR₀ : R 0 ≠ 0) (c : ℝ) :
    normalizedAutocorr R c 0 = 1 := by
  simp [normalizedAutocorr_def, div_self hR₀]

/-- Evenness of `R` transfers to `normalizedAutocorr R c`. -/
theorem normalizedAutocorr_neg_of_even {R : ℝ → ℝ} (hReven : ∀ τ : ℝ, R (-τ) = R τ)
    (c x : ℝ) : normalizedAutocorr R c (-x) = normalizedAutocorr R c x := by
  simp only [normalizedAutocorr_def, neg_div]
  rw [hReven]

/-- When $R(0) > 0$ and $R(\tau) \le R(0)$ everywhere, $\widetilde{R}(x) \le 1$. -/
theorem normalizedAutocorr_le_one {R : ℝ → ℝ} (hR₀ : 0 < R 0)
    (hRle : ∀ τ : ℝ, R τ ≤ R 0) (c x : ℝ) :
    normalizedAutocorr R c x ≤ 1 := by
  rw [normalizedAutocorr_def, div_le_one hR₀]
  exact hRle (x / c)

/-- For any positive-energy finite-$L^2$ measurable waveform $s : \mathbb{R} \to \mathbb{R}$, the
normalized rescaled autocorrelation satisfies $\widetilde{R}(x) \le 1$ everywhere. -/
theorem normalizedAutocorr_autocorr_le_one {s : ℝ → ℝ} (hsm : AEStronglyMeasurable s volume)
    (hs : Integrable (fun t : ℝ ↦ s t ^ 2)) (hpos : 0 < autocorr s 0) (c x : ℝ) :
    normalizedAutocorr (autocorr s) c x ≤ 1 :=
  normalizedAutocorr_le_one hpos (autocorr_le_zero hsm hs) c x

/-- The mean-square bandwidth $\beta^2 =
\int_{-\infty}^{\infty} f^2 |S(f)|^2\,df / \int_{-\infty}^{\infty} |S(f)|^2\,df$ of a
spectrum $S : \mathbb{R} \to \mathbb{C}$. Note that `ZZB.tex:78` prints this ratio without the
square root as $\beta$, while Eq. (5) uses $\beta^2$ as the squared root-mean-square bandwidth. -/
noncomputable def meanSquareBandwidth (S : ℝ → ℂ) : ℝ :=
  (∫ f : ℝ, f ^ 2 * ‖S f‖ ^ 2) / (∫ f : ℝ, ‖S f‖ ^ 2)

/-- Definitional formula for `meanSquareBandwidth`. -/
theorem meanSquareBandwidth_def (S : ℝ → ℂ) :
    meanSquareBandwidth S = (∫ f : ℝ, f ^ 2 * ‖S f‖ ^ 2) / (∫ f : ℝ, ‖S f‖ ^ 2) := by
  rfl

/-- Non-negativity of `meanSquareBandwidth`. -/
theorem meanSquareBandwidth_nonneg (S : ℝ → ℂ) : 0 ≤ meanSquareBandwidth S := by
  rw [meanSquareBandwidth_def]
  refine div_nonneg (MeasureTheory.integral_nonneg fun f ↦ ?_)
    (MeasureTheory.integral_nonneg fun f ↦ ?_)
  · exact mul_nonneg (sq_nonneg f) (sq_nonneg ‖S f‖)
  · exact sq_nonneg ‖S f‖

/-- The root-mean-square (RMS) bandwidth
$\beta = \sqrt{\int_{-\infty}^{\infty} f^2 |S(f)|^2\,df / \int_{-\infty}^{\infty} |S(f)|^2\,df}$
whose square $\beta^2$ appears in the range Cramér–Rao bound Eq. (5) (`ZZB.tex:78` prints the
ratio for $\beta$ without the square root, while Eq. (5) writes $\beta^2$). -/
noncomputable def rmsBandwidth (S : ℝ → ℂ) : ℝ :=
  Real.sqrt (meanSquareBandwidth S)

/-- Definitional formula for `rmsBandwidth`. -/
theorem rmsBandwidth_def (S : ℝ → ℂ) :
    rmsBandwidth S = Real.sqrt (meanSquareBandwidth S) := by
  rfl

/-- Non-negativity of `rmsBandwidth`. -/
theorem rmsBandwidth_nonneg (S : ℝ → ℂ) : 0 ≤ rmsBandwidth S :=
  Real.sqrt_nonneg _

/-- Squaring `rmsBandwidth S` recovers `meanSquareBandwidth S`. -/
theorem rmsBandwidth_sq (S : ℝ → ℂ) : rmsBandwidth S ^ 2 = meanSquareBandwidth S :=
  Real.sq_sqrt (meanSquareBandwidth_nonneg S)

/-- The Cramér–Rao lower bound $\mathrm{CRB}(d) = c^2 (8\pi^2 \beta^2 \mathrm{SNR})^{-1}$
for range estimation with propagation speed $c$, bandwidth parameter $\beta$, and
signal-to-noise ratio $\mathrm{SNR}$. -/
noncomputable def rangingCRB (c β snr : ℝ) : ℝ :=
  c ^ 2 / (8 * Real.pi ^ 2 * β ^ 2 * snr)

/-- Definitional formula for `rangingCRB`. -/
theorem rangingCRB_def (c β snr : ℝ) :
    rangingCRB c β snr = c ^ 2 / (8 * Real.pi ^ 2 * β ^ 2 * snr) := by
  rfl

/-- Positivity of `rangingCRB` for nonzero propagation speed, nonzero bandwidth parameter, and
strictly positive SNR. -/
theorem rangingCRB_pos {c β snr : ℝ} (hc : c ≠ 0) (hβ : β ≠ 0) (hsnr : 0 < snr) :
    0 < rangingCRB c β snr := by
  rw [rangingCRB_def]
  positivity

/-- The Cramér–Rao bound factors linearly in $\mathrm{SNR}^{-1}$, so the CRB-optimal waveform
is independent of the operating SNR. -/
theorem rangingCRB_scale_snr (c β snr : ℝ) :
    rangingCRB c β snr = snr⁻¹ * (c ^ 2 / (8 * Real.pi ^ 2 * β ^ 2)) := by
  rw [rangingCRB_def]
  ring

/-- Scalar Ziv–Zakai integrand kernel
$r \mapsto Q\!\left(\sqrt{\frac{1}{2}\mathrm{SNR}_{\rm D}(1 - r)}\right)$
evaluated via `ProbabilityTheory.gaussianQ`. -/
noncomputable def zzbScalarKernel (snrD r : ℝ) : ℝ :=
  ProbabilityTheory.gaussianQ (Real.sqrt ((1 / 2 : ℝ) * snrD * (1 - r)))

/-- Definitional formula for `zzbScalarKernel`. -/
theorem zzbScalarKernel_def (snrD r : ℝ) :
    zzbScalarKernel snrD r =
      ProbabilityTheory.gaussianQ (Real.sqrt ((1 / 2 : ℝ) * snrD * (1 - r))) := by
  rfl

/-- At $r = 1$ (zero lag), the scalar ZZB kernel evaluates to $Q(0) = 1 / 2$. -/
@[simp, grind =]
theorem zzbScalarKernel_one (snrD : ℝ) : zzbScalarKernel snrD 1 = 1 / 2 := by
  simp [zzbScalarKernel_def, ProbabilityTheory.gaussianQ_zero]

/-- The scalar ZZB kernel is strictly positive everywhere. -/
theorem zzbScalarKernel_pos (snrD r : ℝ) : 0 < zzbScalarKernel snrD r :=
  ProbabilityTheory.gaussianQ_pos _

/-- The scalar ZZB kernel is non-negative everywhere. -/
theorem zzbScalarKernel_nonneg (snrD r : ℝ) : 0 ≤ zzbScalarKernel snrD r :=
  le_of_lt (zzbScalarKernel_pos snrD r)

/-- The scalar ZZB kernel is bounded above by $1 / 2$. -/
theorem zzbScalarKernel_le_half (snrD r : ℝ) :
    zzbScalarKernel snrD r ≤ 1 / 2 := by
  rw [zzbScalarKernel_def, ← ProbabilityTheory.gaussianQ_zero]
  exact ProbabilityTheory.antitone_gaussianQ (Real.sqrt_nonneg _)

/-- The continuous Ziv–Zakai bound functional
$\zeta_{\mathrm{SNR}}[\widetilde{R}] =
\int_0^{\epsilon_{\max}}
x\,Q\!\left(\sqrt{\frac{1}{2}\mathrm{SNR}(1 - \widetilde{R}(x))}\right) dx$. -/
noncomputable def zzbFunctional (snr εMax : ℝ) (Rtilde : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ioc 0 εMax, x * zzbScalarKernel snr (Rtilde x)

/-- Definitional formula for `zzbFunctional`. -/
theorem zzbFunctional_def (snr εMax : ℝ) (Rtilde : ℝ → ℝ) :
    zzbFunctional snr εMax Rtilde =
      ∫ x in Set.Ioc 0 εMax, x * zzbScalarKernel snr (Rtilde x) := by
  rfl

/-- Non-negativity of the continuous ZZB functional on $[0, \epsilon_{\max}]$. -/
theorem zzbFunctional_nonneg (snr εMax : ℝ) (Rtilde : ℝ → ℝ) :
    0 ≤ zzbFunctional snr εMax Rtilde := by
  rw [zzbFunctional_def]
  apply MeasureTheory.setIntegral_nonneg measurableSet_Ioc
  intro x hx
  exact mul_nonneg (le_of_lt hx.1) (zzbScalarKernel_nonneg snr (Rtilde x))

/-- The continuous variational feasible set of normalized baseband autocorrelation functions
$\widetilde{R} : \mathbb{R} \to \mathbb{R}$ with $\widetilde{R}(0) = 1$,
$\widetilde{R}(x) \le 1$ on $[0, \epsilon_{\max}]$, and a real, non-negative,
$B$-bandlimited Fourier spectrum. -/
def continuousFeasibleSet (εMax B : ℝ) : Set (ℝ → ℝ) :=
  {Rtilde | Continuous Rtilde ∧ Rtilde 0 = 1 ∧ (∀ x ∈ Set.Icc 0 εMax, Rtilde x ≤ 1) ∧
    Integrable Rtilde ∧
    (∀ ω : ℝ,
      (∫ x : ℝ, (Rtilde x : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))).im = 0) ∧
    (∀ ω : ℝ,
      0 ≤ (∫ x : ℝ, (Rtilde x : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))).re) ∧
    (∀ ω : ℝ, B < |ω| →
      (∫ x : ℝ, (Rtilde x : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))) = 0)}

/-- Definitional formula for `continuousFeasibleSet`. -/
theorem continuousFeasibleSet_def (εMax B : ℝ) :
    continuousFeasibleSet εMax B =
      {Rtilde : ℝ → ℝ | Continuous Rtilde ∧ Rtilde 0 = 1 ∧
        (∀ x ∈ Set.Icc 0 εMax, Rtilde x ≤ 1) ∧ Integrable Rtilde ∧
        (∀ ω : ℝ,
          (∫ x : ℝ, (Rtilde x : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))).im = 0) ∧
        (∀ ω : ℝ,
          0 ≤ (∫ x : ℝ, (Rtilde x : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))).re) ∧
        (∀ ω : ℝ, B < |ω| →
          (∫ x : ℝ, (Rtilde x : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))) = 0)} := by
  rfl

/-- Membership characterization for `continuousFeasibleSet`. -/
@[simp, grind =]
theorem mem_continuousFeasibleSet_iff {εMax B : ℝ} {Rtilde : ℝ → ℝ} :
    Rtilde ∈ continuousFeasibleSet εMax B ↔
      Continuous Rtilde ∧ Rtilde 0 = 1 ∧ (∀ x ∈ Set.Icc 0 εMax, Rtilde x ≤ 1) ∧
        Integrable Rtilde ∧
        (∀ ω : ℝ,
          (∫ x : ℝ, (Rtilde x : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))).im = 0) ∧
        (∀ ω : ℝ,
          0 ≤ (∫ x : ℝ, (Rtilde x : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))).re) ∧
        (∀ ω : ℝ, B < |ω| →
          (∫ x : ℝ, (Rtilde x : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))) = 0) := by
  rw [continuousFeasibleSet_def]
  rfl

end ContinuousModel

/-! ### Discretized Grid, Objective, and DCT-IV Feasible Polyhedra -/

section DiscretizedModel

/-- The $i$-th uniform range sample point $x_i = i \cdot \epsilon_{\max} / (N - 1)$
for $i \in \{0, \dots, N - 1\}$. -/
noncomputable def samplePoint (εMax : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  (i : ℝ) * εMax / ((N - 1 : ℕ) : ℝ)

/-- Definitional formula for `samplePoint`. -/
theorem samplePoint_def (εMax : ℝ) (N : ℕ) (i : Fin N) :
    samplePoint εMax N i = (i : ℝ) * εMax / ((N - 1 : ℕ) : ℝ) := by
  rfl

/-- At index $0$, the sample point vanishes: $x_0 = 0$. -/
@[simp, grind =]
theorem samplePoint_zero (εMax : ℝ) (N : ℕ) [NeZero N] :
    samplePoint εMax N 0 = 0 := by
  simp [samplePoint_def]

/-- Non-negativity of `samplePoint` whenever $\epsilon_{\max} \ge 0$. -/
theorem samplePoint_nonneg {εMax : ℝ} (hε : 0 ≤ εMax) (N : ℕ) (i : Fin N) :
    0 ≤ samplePoint εMax N i := by
  rw [samplePoint_def]
  positivity

/-- For $N \ge 2$ and $\epsilon_{\max} \ge 0$, every sample point satisfies
$x_i \le \epsilon_{\max}$. -/
theorem samplePoint_le {εMax : ℝ} (hε : 0 ≤ εMax) {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    samplePoint εMax N i ≤ εMax := by
  rw [samplePoint_def]
  have hden_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
    exact Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hden_pos]
  have hi : (i : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
    exact Nat.cast_le.mpr (by omega)
  nlinarith

/-- For $N \ge 2$, $\epsilon_{\max} > 0$, and $i.1 \ne 0$, the sample point $x_i$ is strictly
positive. -/
theorem samplePoint_pos {εMax : ℝ} (hε : 0 < εMax) {N : ℕ} (hN : 2 ≤ N)
    {i : Fin N} (hi : i.1 ≠ 0) :
    0 < samplePoint εMax N i := by
  rw [samplePoint_def]
  have hden_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)
  positivity

/-- The discretized Ziv–Zakai bound objective
$\zeta_{\mathrm{SNR}_{\rm D}}(\mathbf{r}) =
\sum_{i=0}^{N-1} x_i\,Q\!\left(\sqrt{\frac{1}{2}\mathrm{SNR}_{\rm D}(1 - r_i)}\right)$
on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def zzbDiscreteObj (snrD εMax : ℝ) (N : ℕ) (r : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin N, samplePoint εMax N i * zzbScalarKernel snrD (r i)

/-- Definitional formula for `zzbDiscreteObj`. -/
theorem zzbDiscreteObj_def (snrD εMax : ℝ) (N : ℕ) (r : EuclideanSpace ℝ (Fin N)) :
    zzbDiscreteObj snrD εMax N r =
      ∑ i : Fin N, samplePoint εMax N i * zzbScalarKernel snrD (r i) := by
  rfl

/-- Non-negativity of `zzbDiscreteObj` when $\epsilon_{\max} \ge 0$. -/
theorem zzbDiscreteObj_nonneg (snrD : ℝ) {εMax : ℝ} (hε : 0 ≤ εMax) (N : ℕ)
    (r : EuclideanSpace ℝ (Fin N)) :
    0 ≤ zzbDiscreteObj snrD εMax N r := by
  rw [zzbDiscreteObj_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact mul_nonneg (samplePoint_nonneg hε N i) (zzbScalarKernel_nonneg snrD (r i))

/-- The temporal-domain feasible set
$\mathcal{T} = \{\mathbf{r} \in \mathbb{R}^N \mid
r_0 = 1 \text{ and } \forall i,\, r_i \le 1\}$. -/
def temporalFeasibleSet (N : ℕ) [NeZero N] : Set (EuclideanSpace ℝ (Fin N)) :=
  {r | r 0 = 1 ∧ ∀ i : Fin N, r i ≤ 1}

/-- Definitional formula for `temporalFeasibleSet`. -/
theorem temporalFeasibleSet_def (N : ℕ) [NeZero N] :
    temporalFeasibleSet N = {r : EuclideanSpace ℝ (Fin N) | r 0 = 1 ∧ ∀ i : Fin N, r i ≤ 1} := by
  rfl

/-- Membership characterization for `temporalFeasibleSet`. -/
@[simp, grind =]
theorem mem_temporalFeasibleSet_iff {N : ℕ} [NeZero N] {r : EuclideanSpace ℝ (Fin N)} :
    r ∈ temporalFeasibleSet N ↔ r 0 = 1 ∧ ∀ i : Fin N, r i ≤ 1 := by
  rw [temporalFeasibleSet_def]
  rfl

/-- The frequency-domain feasible set
$\mathcal{F} = \{\mathbf{r} \in \mathbb{R}^N \mid
\forall i,\, [\mathbf{C}\mathbf{r}]_i \ge 0 \text{ and }
\forall i \ge B_{\rm dis},\, [\mathbf{C}\mathbf{r}]_i = 0\}$,
where $\mathbf{C}$ is the DCT-IV linear isometry `Matrix.dctIVEquiv N`. -/
noncomputable def frequencyFeasibleSet (N Bdis : ℕ) [NeZero N] :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {r | (∀ i : Fin N, 0 ≤ (Matrix.dctIVEquiv N r) i) ∧
    (∀ i : Fin N, Bdis ≤ i.1 → (Matrix.dctIVEquiv N r) i = 0)}

/-- Definitional formula for `frequencyFeasibleSet`. -/
theorem frequencyFeasibleSet_def (N Bdis : ℕ) [NeZero N] :
    frequencyFeasibleSet N Bdis =
      {r : EuclideanSpace ℝ (Fin N) | (∀ i : Fin N, 0 ≤ (Matrix.dctIVEquiv N r) i) ∧
        (∀ i : Fin N, Bdis ≤ i.1 → (Matrix.dctIVEquiv N r) i = 0)} := by
  rfl

/-- Membership characterization for `frequencyFeasibleSet`. -/
@[simp, grind =]
theorem mem_frequencyFeasibleSet_iff {N Bdis : ℕ} [NeZero N] {r : EuclideanSpace ℝ (Fin N)} :
    r ∈ frequencyFeasibleSet N Bdis ↔
      (∀ i : Fin N, 0 ≤ (Matrix.dctIVEquiv N r) i) ∧
        (∀ i : Fin N, Bdis ≤ i.1 → (Matrix.dctIVEquiv N r) i = 0) := by
  rw [frequencyFeasibleSet_def]
  rfl

/-- The combined discretized feasible set $\mathcal{S} = \mathcal{T} \cap \mathcal{F}$. -/
noncomputable def discreteFeasibleSet (N Bdis : ℕ) [NeZero N] :
    Set (EuclideanSpace ℝ (Fin N)) :=
  temporalFeasibleSet N ∩ frequencyFeasibleSet N Bdis

/-- Definitional formula for `discreteFeasibleSet`. -/
theorem discreteFeasibleSet_def (N Bdis : ℕ) [NeZero N] :
    discreteFeasibleSet N Bdis = temporalFeasibleSet N ∩ frequencyFeasibleSet N Bdis := by
  rfl

/-- Membership characterization for `discreteFeasibleSet`. -/
@[simp, grind =]
theorem mem_discreteFeasibleSet_iff {N Bdis : ℕ} [NeZero N] {r : EuclideanSpace ℝ (Fin N)} :
    r ∈ discreteFeasibleSet N Bdis ↔
      (r 0 = 1 ∧ ∀ i : Fin N, r i ≤ 1) ∧
        (∀ i : Fin N, 0 ≤ (Matrix.dctIVEquiv N r) i) ∧
        (∀ i : Fin N, Bdis ≤ i.1 → (Matrix.dctIVEquiv N r) i = 0) := by
  simp [discreteFeasibleSet_def, mem_temporalFeasibleSet_iff, mem_frequencyFeasibleSet_iff]

end DiscretizedModel

end Papers.arxiv_2310_02963
