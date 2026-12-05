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

public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2310_02963.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Benchmark Waveforms, Feasibility Witness, and SNR Asymptotics

This module formalizes the analytical benchmarks, joint discretized feasibility witness, high-SNR
Cramér–Rao bound ratio, low-SNR Ziv–Zakai bound monotonicity, and SNR-adaptive waveform selection
results from Section II Remark 1 and Section IV of Yifeng Xiong and Fan Liu, "SNR-Adaptive
Ranging Waveform Design Based on Ziv-Zakai Bound Optimization" (`arXiv:2310.02963v1`).

## Main declarations

* `Papers.arxiv_2310_02963.sincPulseCoeff`, `Papers.arxiv_2310_02963.sincPulse`,
  `Papers.arxiv_2310_02963.sincPulseCoeff_pos`,
  `Papers.arxiv_2310_02963.sincPulse_dctIV_of_lt`,
  `Papers.arxiv_2310_02963.sincPulse_dctIV_of_ge`,
  `Papers.arxiv_2310_02963.sincPulse_zero_eq_one`, `Papers.arxiv_2310_02963.sincPulse_le_one`:
  the discretized Sinc benchmark pulse with constant passband DCT-IV amplitude, normalized to unit
  zero-lag peak and bounded above by $1$ everywhere.
* `Papers.arxiv_2310_02963.sincPulse_mem_discreteFeasibleSet`,
  `Papers.arxiv_2310_02963.nonempty_discreteFeasibleSet`,
  `Papers.arxiv_2310_02963.paper_numerical_setup_nonempty`: joint non-emptiness of the temporal
  and frequency feasible polyhedron $\mathcal{S} = \mathcal{T} \cap \mathcal{F}$ for all
  $N, B_{\mathrm{dis}} \ge 1$, including the paper's numerical configuration
  $(N, B_{\mathrm{dis}}) = (1000, 40)$.
* `Papers.arxiv_2310_02963.crbOptimalPulse`,
  `Papers.arxiv_2310_02963.crbOptimalPulse_dctIV_apply`,
  `Papers.arxiv_2310_02963.crbOptimalPulse_norm_sq`,
  `Papers.arxiv_2310_02963.crbOptimalPulse_mem_frequencyFeasibleSet`,
  `Papers.arxiv_2310_02963.not_crbOptimalPulse_mem_temporalFeasibleSet_two`: the CRB-optimal
  single-tone sinusoidal benchmark at band-edge frequency index $B_{\mathrm{dis}}$, its unit
  Euclidean norm, its membership in $\mathcal{F}$, and failure of unit zero-lag normalization in
  $\mathcal{T}$ for $N = B_{\mathrm{dis}} = 2$.
* `Papers.arxiv_2310_02963.uniformPSDSpectrum`,
  `Papers.arxiv_2310_02963.meanSquareBandwidth_uniformPSDSpectrum`,
  `Papers.arxiv_2310_02963.rmsBandwidth_uniformPSDSpectrum`,
  `Papers.arxiv_2310_02963.uniformPSD_secondMoment_eq`,
  `Papers.arxiv_2310_02963.highSNR_crb_ratio_eq_one_third`,
  `Papers.arxiv_2310_02963.rangingCRB_tone_div_uniformPSD_eq_one_third`,
  `Papers.arxiv_2310_02963.rangingCRB_tone_div_uniformPSD_spectrum_eq_one_third`,
  `Papers.arxiv_2310_02963.errata_eq15_printed_factor_ne`,
  `Papers.arxiv_2310_02963.errata_rmsBandwidth_without_sqrt_ne`: the continuous uniform spectrum
  on $[-B, B]$, its mean-square and RMS bandwidths, the high-SNR asymptotic CRB ratio $1 / 3$,
  and counterexamples to the printed Eq. (15) factor ($B = 2$) and the omitted square root in
  `ZZB.tex:78` ($B = 1$).
* `Papers.arxiv_2310_02963.zzbScalarKernel_mono_of_nonneg`,
  `Papers.arxiv_2310_02963.zzbScalarKernel_strictMono_of_pos`,
  `Papers.arxiv_2310_02963.zzbFunctional_mono_acf`,
  `Papers.arxiv_2310_02963.zzbDiscreteObj_mono_acf`: monotonicity of the ZZB kernel, continuous
  functional, and discretized objective with respect to the normalized autocorrelation function,
  quantifying the trade-off between mainlobe resolution and sidelobe detection probability.
* `Papers.arxiv_2310_02963.estimatorMSE`, `Papers.arxiv_2310_02963.estimatorMSE_nonneg`,
  `Papers.arxiv_2310_02963.adaptiveMinMSE`,
  `Papers.arxiv_2310_02963.adaptiveWaveformSelect`,
  `Papers.arxiv_2310_02963.adaptiveWaveformSelect_mem`,
  `Papers.arxiv_2310_02963.adaptiveWaveformSelect_feasible`,
  `Papers.arxiv_2310_02963.estimatorMSE_adaptiveWaveformSelect_le`,
  `Papers.arxiv_2310_02963.zzbDiscreteObj_le_estimatorMSE_adaptiveWaveformSelect`,
  `Papers.arxiv_2310_02963.exists_finiteProb_zzb_optimal_not_mse_optimal`: measure-theoretic
  estimator MSE, feasible SNR-adaptive waveform selection, ZZB admissibility, and a concrete
  finite-probability witness showing a ZZB-optimal feasible waveform need not be MSE-optimal.

## Source correspondence

Anchored to `ZZB.tex` (`arXiv:2310.02963v1`):
* Section II, Remark 1 (line 78) & Section IV, Eq. (15) (lines 226–229): `uniformPSDSpectrum`,
  `meanSquareBandwidth_uniformPSDSpectrum`, `rmsBandwidth_uniformPSDSpectrum`,
  `uniformPSD_secondMoment_eq`, `highSNR_crb_ratio_eq_one_third`,
  `rangingCRB_tone_div_uniformPSD_eq_one_third`,
  `rangingCRB_tone_div_uniformPSD_spectrum_eq_one_third`, `errata_eq15_printed_factor_ne`,
  `errata_rmsBandwidth_without_sqrt_ne`.
* Section IV, Eq. (14) (lines 191–200): `sincPulseCoeff`, `sincPulse`, `sincPulseCoeff_pos`,
  `sincPulse_dctIV_of_lt`, `sincPulse_dctIV_of_ge`, `sincPulse_zero_eq_one`, `sincPulse_le_one`,
  `sincPulse_mem_discreteFeasibleSet`, `nonempty_discreteFeasibleSet`,
  `paper_numerical_setup_nonempty`.
* Section IV, Remark 3 (lines 216–219): `estimatorMSE`, `estimatorMSE_nonneg`, `adaptiveMinMSE`,
  `adaptiveWaveformSelect`, `adaptiveWaveformSelect_mem`, `adaptiveWaveformSelect_feasible`,
  `estimatorMSE_adaptiveWaveformSelect_le`,
  `zzbDiscreteObj_le_estimatorMSE_adaptiveWaveformSelect`,
  `exists_finiteProb_zzb_optimal_not_mse_optimal`.
* Section IV CRB-optimal waveform discussion (line 225): `crbOptimalPulse`,
  `crbOptimalPulse_dctIV_apply`, `crbOptimalPulse_norm_sq`,
  `crbOptimalPulse_mem_frequencyFeasibleSet`, `not_crbOptimalPulse_mem_temporalFeasibleSet_two`.
* Section IV, Remark 4 (lines 255–257): `zzbScalarKernel_mono_of_nonneg`,
  `zzbScalarKernel_strictMono_of_pos`, `zzbFunctional_mono_acf`, `zzbDiscreteObj_mono_acf`.

## Formalization Notes

* In `ZZB.tex` (`arXiv:2310.02963v1`, Section II, Remark 1,
  line 78), $\beta$ is printed without the square root as
  $\int_{-\infty}^{\infty} f^2 |S(f)|^2\,df / \int_{-\infty}^{\infty} |S(f)|^2\,df$, whereas
  Eq. (5) requires $\beta^2$ to be the mean-square bandwidth (verified at $B = 1$ in
  `errata_rmsBandwidth_without_sqrt_ne`).
* In `ZZB.tex` (`arXiv:2310.02963v1`, Section IV, Eq. (15),
  line 227), the ratio of minimum CRB to Sinc CRB is printed as
  $\frac{1}{B}\left(\int_0^B f^2 B^{-1}\,df\right)^{-1} = \frac{1}{3}$. Because
  $\int_0^B f^2 B^{-1}\,df = B^2 / 3$ and $\mathrm{CRB} \propto \beta^{-2}$, the printed
  expression evaluates to $3 / B^3$ (e.g., $3 / 8 \ne 1 / 3$ at $B = 2$, proved in
  `errata_eq15_printed_factor_ne`), whereas $\frac{1}{B^2}\int_0^B f^2 B^{-1}\,df = \frac{1}{3}$
  for all $B > 0$ (`highSNR_crb_ratio_eq_one_third`).
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2310_02963

/-! ### 1. Discretized Sinc Pulse Benchmark and Feasibility Witness -/

section SincBenchmark

/-- Passband DCT-IV amplitude $c_{\mathrm{s}} = \left(\sum_{n < B_{\mathrm{dis}}}
[\mathbf{C}]_{0, n}\right)^{-1}$ normalizing the discretized Sinc pulse to $s_0 = 1$. -/
noncomputable def sincPulseCoeff (N Bdis : ℕ) [NeZero N] : ℝ :=
  (∑ n ∈ Finset.filter (fun n : Fin N ↦ n.1 < Bdis) Finset.univ, Matrix.dctIV N 0 n)⁻¹

/-- Definitional formula for `sincPulseCoeff`. -/
theorem sincPulseCoeff_def (N Bdis : ℕ) [NeZero N] :
    sincPulseCoeff N Bdis =
      (∑ n ∈ Finset.filter (fun n : Fin N ↦ n.1 < Bdis) Finset.univ, Matrix.dctIV N 0 n)⁻¹ := by
  rfl

/-- The discretized Sinc benchmark waveform $\mathbf{s} \in \mathbb{R}^N$ whose DCT-IV spectrum
takes the constant positive value `sincPulseCoeff N Bdis` on indices $n < B_{\mathrm{dis}}$ and
vanishes for $n \ge B_{\mathrm{dis}}$. -/
noncomputable def sincPulse (N Bdis : ℕ) [NeZero N] : EuclideanSpace ℝ (Fin N) :=
  Matrix.dctIVEquiv N
    (WithLp.toLp 2 fun n : Fin N ↦ if n.1 < Bdis then sincPulseCoeff N Bdis else 0)

/-- Definitional formula for `sincPulse`. -/
theorem sincPulse_def (N Bdis : ℕ) [NeZero N] :
    sincPulse N Bdis =
      Matrix.dctIVEquiv N
        (WithLp.toLp 2 fun n : Fin N ↦ if n.1 < Bdis then sincPulseCoeff N Bdis else 0) := by
  rfl

/-- Entrywise expansion of `sincPulse` in the DCT-IV basis. -/
theorem sincPulse_apply (N Bdis : ℕ) [NeZero N] (i : Fin N) :
    sincPulse N Bdis i =
      ∑ n : Fin N, Matrix.dctIV N i n * (if n.1 < Bdis then sincPulseCoeff N Bdis else 0) := by
  rw [sincPulse_def, Matrix.dctIVEquiv_apply]

/-- For $B_{\mathrm{dis}} \ge 1$, the passband normalization coefficient `sincPulseCoeff N Bdis`
is strictly positive. -/
theorem sincPulseCoeff_pos {N Bdis : ℕ} [NeZero N] (hB₁ : 1 ≤ Bdis) :
    0 < sincPulseCoeff N Bdis := by
  rw [sincPulseCoeff_def, inv_pos]
  refine Finset.sum_pos (fun n _ ↦ Matrix.dctIV_zero_pos N n) ?_
  refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ?_⟩⟩
  simp only [Fin.val_zero]
  omega

/-- Inside the discrete passband $i < B_{\mathrm{dis}}$, the DCT-IV transform of `sincPulse`
equals `sincPulseCoeff N Bdis`. -/
theorem sincPulse_dctIV_of_lt {N Bdis : ℕ} [NeZero N] {i : Fin N} (hi : i.1 < Bdis) :
    (Matrix.dctIVEquiv N (sincPulse N Bdis)) i = sincPulseCoeff N Bdis := by
  rw [sincPulse_def, Matrix.dctIVEquiv_dctIVEquiv]
  change (if i.1 < Bdis then sincPulseCoeff N Bdis else 0) = sincPulseCoeff N Bdis
  simp [hi]

/-- Above the discrete passband ($i \ge B_{\mathrm{dis}}$), the DCT-IV transform of `sincPulse`
vanishes. -/
theorem sincPulse_dctIV_of_ge {N Bdis : ℕ} [NeZero N] {i : Fin N} (hi : Bdis ≤ i.1) :
    (Matrix.dctIVEquiv N (sincPulse N Bdis)) i = 0 := by
  rw [sincPulse_def, Matrix.dctIVEquiv_dctIVEquiv]
  change (if i.1 < Bdis then sincPulseCoeff N Bdis else 0) = 0
  simp [Nat.not_lt.mpr hi]

/-- For $B_{\mathrm{dis}} \ge 1$, the zero-lag sample of `sincPulse` is normalized to $1$. -/
theorem sincPulse_zero_eq_one {N Bdis : ℕ} [NeZero N] (hB₁ : 1 ≤ Bdis) :
    sincPulse N Bdis 0 = 1 := by
  have hsum_ne :
      (∑ n ∈ Finset.filter (fun n : Fin N ↦ n.1 < Bdis) Finset.univ, Matrix.dctIV N 0 n) ≠ 0 := by
    have hc := sincPulseCoeff_pos (N := N) hB₁
    rw [sincPulseCoeff_def, inv_pos] at hc; exact hc.ne'
  rw [sincPulse_apply]
  have hterm :
      (∑ n : Fin N, Matrix.dctIV N 0 n * (if n.1 < Bdis then sincPulseCoeff N Bdis else 0)) =
        (∑ n ∈ Finset.filter (fun n : Fin N ↦ n.1 < Bdis) Finset.univ, Matrix.dctIV N 0 n) *
          sincPulseCoeff N Bdis := by
    simp_rw [mul_ite, mul_zero, ← Finset.sum_filter, ← Finset.sum_mul]
  rw [hterm, sincPulseCoeff_def, mul_inv_cancel₀ hsum_ne]

private lemma two_mul_sin_mul_sum_cos_odd (M : ℕ) (θ : ℝ) :
    2 * Real.sin θ * ∑ n ∈ Finset.range M, Real.cos ((2 * (n : ℝ) + 1) * θ) =
      Real.sin (2 * (M : ℝ) * θ) := by
  rw [Finset.mul_sum]
  have hterm (n : ℕ) : 2 * Real.sin θ * Real.cos ((2 * (n : ℝ) + 1) * θ) =
      Real.sin (2 * ((n + 1 : ℕ) : ℝ) * θ) - Real.sin (2 * (n : ℝ) * θ) := by
    rw [Real.sin_sub_sin]; push_cast
    have h1 : (2 * ((n : ℝ) + 1) * θ - 2 * (n : ℝ) * θ) / 2 = θ := by ring
    have h2 : (2 * ((n : ℝ) + 1) * θ + 2 * (n : ℝ) * θ) / 2 = (2 * (n : ℝ) + 1) * θ := by ring
    rw [h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_range_sub (fun n ↦ Real.sin (2 * (n : ℝ) * θ)) M]
  simp

private lemma sin_mul_cos_sub_mul_cos_sin_nonneg {M : ℕ} (hM : 1 ≤ M) {t : ℝ}
    (ht₀ : 0 ≤ t) (htπ : 2 * (M : ℝ) * t ≤ Real.pi) :
    0 ≤ Real.sin (2 * (M : ℝ) * t) * Real.cos t -
      2 * (M : ℝ) * Real.cos (2 * (M : ℝ) * t) * Real.sin t := by
  set ψ : ℝ → ℝ := fun u ↦
    Real.sin (2 * (M : ℝ) * u) * Real.cos u -
      2 * (M : ℝ) * Real.cos (2 * (M : ℝ) * u) * Real.sin u
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hderiv (u : ℝ) : HasDerivAt ψ
      (((2 * (M : ℝ)) ^ 2 - 1) * Real.sin (2 * (M : ℝ) * u) * Real.sin u) u := by
    have hlin : HasDerivAt (fun x ↦ 2 * (M : ℝ) * x) (2 * (M : ℝ)) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * (M : ℝ))
    have h1 := (Real.hasDerivAt_sin (2 * (M : ℝ) * u)).comp u hlin
    have h2 := ((Real.hasDerivAt_cos (2 * (M : ℝ) * u)).comp u hlin).const_mul (2 * (M : ℝ))
    exact ((h1.mul (Real.hasDerivAt_cos u)).sub (h2.mul (Real.hasDerivAt_sin u))).congr_deriv
      (by dsimp; ring)
  have hmono : MonotoneOn ψ (Set.Icc 0 (Real.pi / (2 * (M : ℝ)))) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [interior_Icc, Set.mem_Ioo] at hu; rw [(hderiv u).deriv]
    have hM₁ : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
    have h2Mu : 2 * (M : ℝ) * u ≤ Real.pi := by
      linarith [(lt_div_iff₀ (mul_pos zero_lt_two hM_pos)).mp hu.2]
    exact mul_nonneg (mul_nonneg (by nlinarith) (Real.sin_nonneg_of_nonneg_of_le_pi
      (by nlinarith [hu.1, hM_pos]) h2Mu))
      (Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le (by nlinarith [hu.1, h2Mu, hM₁]))
  simpa [ψ] using hmono ⟨le_rfl, by positivity⟩
    ⟨ht₀, (le_div_iff₀ (mul_pos zero_lt_two hM_pos)).mpr (by linarith)⟩ ht₀

private lemma sin_mul_sin_le_of_le_pi {M : ℕ} (hM : 1 ≤ M) {x₀ x : ℝ}
    (hx₀ : 0 < x₀) (hxx : x₀ ≤ x) (hxπ : 2 * (M : ℝ) * x ≤ Real.pi) :
    Real.sin (2 * (M : ℝ) * x) * Real.sin x₀ ≤ Real.sin (2 * (M : ℝ) * x₀) * Real.sin x := by
  have hM₁ : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hx_lt_pi : x < Real.pi := by nlinarith [Real.pi_pos]
  set f : ℝ → ℝ := fun t ↦ Real.sin (2 * (M : ℝ) * t) / Real.sin t
  have hderiv : ∀ t ∈ Set.Icc x₀ x, HasDerivAt f
      ((2 * (M : ℝ) * Real.cos (2 * (M : ℝ) * t) * Real.sin t -
        Real.sin (2 * (M : ℝ) * t) * Real.cos t) / (Real.sin t) ^ 2) t := by
    intro t ht
    have hne : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi
      (lt_of_lt_of_le hx₀ ht.1) (lt_of_le_of_lt ht.2 hx_lt_pi)).ne'
    have hlin : HasDerivAt (fun u ↦ 2 * (M : ℝ) * u) (2 * (M : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * (M : ℝ))
    exact (((Real.hasDerivAt_sin _).comp t hlin).div (Real.hasDerivAt_sin t) hne).congr_deriv
      (by dsimp; ring)
  have hanti : AntitoneOn f (Set.Icc x₀ x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x₀ x)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have hm := interior_subset ht; rw [(hderiv t hm).deriv]
    have hnum := sin_mul_cos_sub_mul_cos_sin_nonneg hM (lt_of_lt_of_le hx₀ hm.1).le
      (by nlinarith [hm.2, hM₁])
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hle : f x ≤ f x₀ := hanti ⟨le_rfl, hxx⟩ ⟨hxx, le_rfl⟩ hxx
  dsimp [f] at hle
  rwa [div_le_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hx₀ hxx) hx_lt_pi)
    (Real.sin_pos_of_pos_of_lt_pi hx₀ (lt_of_le_of_lt hxx hx_lt_pi))] at hle

private lemma sin_mul_sin_le_of_pi_lt {M : ℕ} (hM : 1 ≤ M) {x₀ x : ℝ}
    (hx₀ : 0 < x₀) (hMx₀ : 2 * (M : ℝ) * x₀ ≤ Real.pi / 2)
    (hx_half : x < Real.pi / 2) (hMx_gt : Real.pi < 2 * (M : ℝ) * x) :
    Real.sin (2 * (M : ℝ) * x) * Real.sin x₀ ≤ Real.sin (2 * (M : ℝ) * x₀) * Real.sin x := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM₁ : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hx_pos : 0 < x := by nlinarith [Real.pi_pos]
  have hx₀_le : x₀ ≤ Real.pi := by nlinarith [Real.pi_pos]
  by_cases hsinx_nonpos : Real.sin (2 * (M : ℝ) * x) ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hsinx_nonpos (Real.sin_nonneg_of_nonneg_of_le_pi hx₀.le
      hx₀_le)).trans (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos])) (Real.sin_nonneg_of_nonneg_of_le_pi hx_pos.le
      (hx_half.le.trans (half_le_self Real.pi_pos.le))))
  · push Not at hsinx_nonpos
    have h2pi_lt : 2 * Real.pi < 2 * (M : ℝ) * x := by
      by_contra hle; push Not at hle
      have hsin_eq : Real.sin (2 * (M : ℝ) * x) = -Real.sin (2 * (M : ℝ) * x - Real.pi) := by
        have := Real.sin_add_pi (2 * (M : ℝ) * x - Real.pi); ring_nf at this ⊢; linarith
      have hnonneg : 0 ≤ Real.sin (2 * (M : ℝ) * x - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      linarith
    have hx_gt : Real.pi / (M : ℝ) < x := (div_lt_iff₀ hM_pos).mpr (by linarith)
    have hsinx_gt : 2 / (M : ℝ) < Real.sin x := by
      have hconc := Real.mul_le_sin hx_pos.le hx_half.le
      have hmul := mul_lt_mul_of_pos_left hx_gt (by positivity : (0 : ℝ) < 2 / Real.pi)
      have hsimp : (2 / Real.pi) * (Real.pi / (M : ℝ)) = 2 / (M : ℝ) := by
        field_simp [Real.pi_ne_zero, hM_pos.ne']
      linarith
    have hsinMx₀_ge : (4 * (M : ℝ) / Real.pi) * x₀ ≤ Real.sin (2 * (M : ℝ) * x₀) := by
      convert Real.mul_le_sin (by positivity) hMx₀ using 1; ring
    have hstep1 : Real.sin (2 * (M : ℝ) * x) * Real.sin x₀ ≤ 1 * x₀ :=
      mul_le_mul (Real.sin_le_one _) (Real.sin_lt hx₀).le
        (Real.sin_nonneg_of_nonneg_of_le_pi hx₀.le hx₀_le) zero_le_one
    have hcoef : 1 ≤ (4 * (M : ℝ) / Real.pi) * (2 / (M : ℝ)) := by
      have heq : (4 * (M : ℝ) / Real.pi) * (2 / (M : ℝ)) = 8 / Real.pi := by
        field_simp [Real.pi_ne_zero, hM_pos.ne']; norm_num
      rw [heq, one_le_div Real.pi_pos]; linarith [Real.pi_le_four]
    have hstep3 : ((4 * (M : ℝ) / Real.pi) * x₀) * (2 / (M : ℝ)) ≤
        Real.sin (2 * (M : ℝ) * x₀) * Real.sin x :=
      mul_le_mul hsinMx₀_ge hsinx_gt.le (div_nonneg zero_le_two hM_pos.le)
        (le_trans (mul_nonneg (by positivity) hx₀.le) hsinMx₀_ge)
    nlinarith

private lemma sum_cos_odd_dctIV_le_zero {N M : ℕ} [NeZero N] (hM₁ : 1 ≤ M) (hMN : M ≤ N)
    (i : Fin N) :
    ∑ n ∈ Finset.range M,
        Real.cos (Real.pi / (4 * (N : ℝ)) * ((2 * (i : ℝ) + 1) * (2 * (n : ℝ) + 1))) ≤
      ∑ n ∈ Finset.range M,
        Real.cos (Real.pi / (4 * (N : ℝ)) *
          ((2 * ((0 : Fin N) : ℝ) + 1) * (2 * (n : ℝ) + 1))) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set θ : Fin N → ℝ := fun j ↦ Real.pi / (4 * (N : ℝ)) * (2 * (j : ℝ) + 1)
  have hθ_pos (j : Fin N) : 0 < θ j := by dsimp [θ]; positivity
  have hθ_lt (j : Fin N) : θ j < Real.pi / 2 := by
    have hj : 2 * (j : ℝ) + 1 < 2 * (N : ℝ) := by exact_mod_cast (by omega : 2 * j.1 + 1 < 2 * N)
    have hlt : θ j < Real.pi / (4 * (N : ℝ)) * (2 * (N : ℝ)) :=
      mul_lt_mul_of_pos_left hj (by positivity)
    have heq : Real.pi / (4 * (N : ℝ)) * (2 * (N : ℝ)) = Real.pi / 2 := by
      field_simp [hN_pos.ne']; ring
    linarith
  have hθ₀_le : θ 0 ≤ θ i := mul_le_mul_of_nonneg_left (by simp) (by positivity)
  have hMθ₀_le : 2 * (M : ℝ) * θ 0 ≤ Real.pi / 2 := by
    have hMN_r : (M : ℝ) ≤ N := Nat.cast_le.mpr hMN
    have hθ0 : θ 0 = Real.pi / (4 * (N : ℝ)) := by simp [θ]
    calc 2 * (M : ℝ) * θ 0 ≤ 2 * (N : ℝ) * (Real.pi / (4 * (N : ℝ))) := by
          rw [hθ0]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = Real.pi / 2 := by field_simp [hN_pos.ne']; ring
  have hsin_prod : Real.sin (2 * (M : ℝ) * θ i) * Real.sin (θ 0) ≤
      Real.sin (2 * (M : ℝ) * θ 0) * Real.sin (θ i) := by
    by_cases hMi_pi : 2 * (M : ℝ) * θ i ≤ Real.pi
    · exact sin_mul_sin_le_of_le_pi hM₁ (hθ_pos 0) hθ₀_le hMi_pi
    · exact sin_mul_sin_le_of_pi_lt hM₁ (hθ_pos 0) hMθ₀_le (hθ_lt i) (lt_of_not_ge hMi_pi)
  have hrew (j : Fin N) :
      (∑ n ∈ Finset.range M,
        Real.cos (Real.pi / (4 * (N : ℝ)) * ((2 * (j : ℝ) + 1) * (2 * (n : ℝ) + 1)))) =
      ∑ n ∈ Finset.range M, Real.cos ((2 * (n : ℝ) + 1) * θ j) :=
    Finset.sum_congr rfl fun n _ ↦ by dsimp [θ]; congr 1; ring
  rw [hrew i, hrew 0]
  have hsin0_pos : 0 < Real.sin (θ 0) :=
    Real.sin_pos_of_pos_of_lt_pi (hθ_pos 0) (by linarith [hθ_lt 0, Real.pi_pos])
  have hsini_pos : 0 < Real.sin (θ i) :=
    Real.sin_pos_of_pos_of_lt_pi (hθ_pos i) (by linarith [hθ_lt i, Real.pi_pos])
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * Real.sin (θ i) * Real.sin (θ 0))
  have hL : (2 * Real.sin (θ i) * Real.sin (θ 0)) *
      (∑ n ∈ Finset.range M, Real.cos ((2 * (n : ℝ) + 1) * θ i)) =
      Real.sin (2 * (M : ℝ) * θ i) * Real.sin (θ 0) := by
    rw [← two_mul_sin_mul_sum_cos_odd]; ring
  have hR : (2 * Real.sin (θ i) * Real.sin (θ 0)) *
      (∑ n ∈ Finset.range M, Real.cos ((2 * (n : ℝ) + 1) * θ 0)) =
      Real.sin (2 * (M : ℝ) * θ 0) * Real.sin (θ i) := by
    rw [← two_mul_sin_mul_sum_cos_odd]; ring
  linarith

/-- For $B_{\mathrm{dis}} \ge 1$, every entry of `sincPulse` is bounded above by $1$. -/
theorem sincPulse_le_one {N Bdis : ℕ} [NeZero N] (hB₁ : 1 ≤ Bdis) (i : Fin N) :
    sincPulse N Bdis i ≤ 1 := by
  rw [← sincPulse_zero_eq_one (N := N) hB₁, sincPulse_apply, sincPulse_apply]
  have hc_nonneg : 0 ≤ sincPulseCoeff N Bdis := (sincPulseCoeff_pos hB₁).le
  set M : ℕ := min Bdis N
  have hM₁ : 1 ≤ M := Nat.le_min.mpr ⟨hB₁, NeZero.pos N⟩
  have hMN : M ≤ N := Nat.min_le_right Bdis N
  have hrow_sum (j : Fin N) :
      (∑ n : Fin N, Matrix.dctIV N j n * (if n.1 < Bdis then sincPulseCoeff N Bdis else 0)) =
        (Real.sqrt (2 / (N : ℝ)) * sincPulseCoeff N Bdis) *
          ∑ n ∈ Finset.range M,
            Real.cos (Real.pi / (4 * (N : ℝ)) * ((2 * (j : ℝ) + 1) * (2 * (n : ℝ) + 1))) := by
    have huniv :
        (∑ n : Fin N, Matrix.dctIV N j n * (if n.1 < Bdis then sincPulseCoeff N Bdis else 0)) =
          ∑ n ∈ Finset.range N, Real.sqrt (2 / (N : ℝ)) *
              Real.cos (Real.pi / (4 * (N : ℝ)) * ((2 * (j : ℝ) + 1) * (2 * (n : ℝ) + 1))) *
              (if n < Bdis then sincPulseCoeff N Bdis else 0) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [Matrix.dctIV_apply]
    rw [huniv, ← Finset.sum_range_add_sum_Ico _ hMN]
    have htail :
        ∑ n ∈ Finset.Ico M N, Real.sqrt (2 / (N : ℝ)) *
            Real.cos (Real.pi / (4 * (N : ℝ)) * ((2 * (j : ℝ) + 1) * (2 * (n : ℝ) + 1))) *
            (if n < Bdis then sincPulseCoeff N Bdis else 0) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        rcases Finset.mem_Ico.mp hn with ⟨hmin, hnN⟩
        simp [Nat.not_lt.mpr (by simp only [M] at hmin; omega : Bdis ≤ n)]
    rw [htail, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_lt : n < Bdis := Nat.lt_of_lt_of_le (Finset.mem_range.mp hn) (Nat.min_le_left _ _)
    simp only [hn_lt, ↓reduceIte]; ring
  rw [hrow_sum i, hrow_sum 0]
  exact mul_le_mul_of_nonneg_left (sum_cos_odd_dctIV_le_zero hM₁ hMN i) (by positivity)

/-- For $B_{\mathrm{dis}} \ge 1$, `sincPulse` belongs to the temporal feasible set
$\mathcal{T}$. -/
theorem sincPulse_mem_temporalFeasibleSet {N Bdis : ℕ} [NeZero N] (hB₁ : 1 ≤ Bdis) :
    sincPulse N Bdis ∈ temporalFeasibleSet N :=
  mem_temporalFeasibleSet_iff.mpr ⟨sincPulse_zero_eq_one hB₁, sincPulse_le_one hB₁⟩

/-- For $B_{\mathrm{dis}} \ge 1$, `sincPulse` belongs to the frequency feasible set
$\mathcal{F}$. -/
theorem sincPulse_mem_frequencyFeasibleSet {N Bdis : ℕ} [NeZero N] (hB₁ : 1 ≤ Bdis) :
    sincPulse N Bdis ∈ frequencyFeasibleSet N Bdis := by
  rw [mem_frequencyFeasibleSet_iff]
  refine ⟨fun i ↦ ?_, fun i hi ↦ sincPulse_dctIV_of_ge hi⟩
  by_cases hi : i.1 < Bdis
  · rw [sincPulse_dctIV_of_lt hi]; exact (sincPulseCoeff_pos hB₁).le
  · rw [sincPulse_dctIV_of_ge (Nat.not_lt.mp hi)]

/-- For $B_{\mathrm{dis}} \ge 1$, `sincPulse` belongs to the joint discretized feasible set
$\mathcal{S} = \mathcal{T} \cap \mathcal{F}$. -/
theorem sincPulse_mem_discreteFeasibleSet {N Bdis : ℕ} [NeZero N] (hB₁ : 1 ≤ Bdis) :
    sincPulse N Bdis ∈ discreteFeasibleSet N Bdis := by
  rw [discreteFeasibleSet_def]
  exact ⟨sincPulse_mem_temporalFeasibleSet hB₁, sincPulse_mem_frequencyFeasibleSet hB₁⟩

/-- Joint non-emptiness of the discretized feasible polyhedron $\mathcal{S}$ for all
$N, B_{\mathrm{dis}} \ge 1$. -/
theorem nonempty_discreteFeasibleSet {N Bdis : ℕ} [NeZero N] (hB₁ : 1 ≤ Bdis) :
    (discreteFeasibleSet N Bdis).Nonempty :=
  ⟨sincPulse N Bdis, sincPulse_mem_discreteFeasibleSet hB₁⟩

/-- Joint non-emptiness of the discretized feasible set under the paper's numerical configuration
$N = 1000$, $B_{\mathrm{dis}} = 40$. -/
theorem paper_numerical_setup_nonempty : (discreteFeasibleSet 1000 40).Nonempty :=
  nonempty_discreteFeasibleSet (by norm_num)

end SincBenchmark

/-! ### 2. CRB-Optimal Sinusoidal Pulse Benchmark -/

section CRBOptimalBenchmark

/-- The CRB-optimal sinusoidal pulse $\mathbf{r}_{\mathrm{CRB}} \in \mathbb{R}^N$, defined as
the inverse DCT-IV of the unit impulse at the band-edge index $i + 1 = B_{\mathrm{dis}}$. -/
noncomputable def crbOptimalPulse (N Bdis : ℕ) [NeZero N] : EuclideanSpace ℝ (Fin N) :=
  Matrix.dctIVEquiv N
    (WithLp.toLp 2 fun i : Fin N ↦ if i.1 + 1 = Bdis then (1 : ℝ) else 0)

/-- Definitional formula for `crbOptimalPulse`. -/
theorem crbOptimalPulse_def (N Bdis : ℕ) [NeZero N] :
    crbOptimalPulse N Bdis =
      Matrix.dctIVEquiv N
        (WithLp.toLp 2 fun i : Fin N ↦ if i.1 + 1 = Bdis then (1 : ℝ) else 0) := by
  rfl

/-- In the DCT-IV domain, `crbOptimalPulse N Bdis` is supported solely at
$i + 1 = B_{\mathrm{dis}}$ with unit amplitude. -/
theorem crbOptimalPulse_dctIV_apply (N Bdis : ℕ) [NeZero N] (i : Fin N) :
    (Matrix.dctIVEquiv N (crbOptimalPulse N Bdis)) i = if i.1 + 1 = Bdis then 1 else 0 := by
  rw [crbOptimalPulse_def, Matrix.dctIVEquiv_dctIVEquiv]

/-- Whenever $1 \le B_{\mathrm{dis}} \le N$, `crbOptimalPulse N Bdis` has unit Euclidean norm
squared. -/
theorem crbOptimalPulse_norm_sq {N Bdis : ℕ} [NeZero N] (hB₁ : 1 ≤ Bdis) (hBN : Bdis ≤ N) :
    ‖crbOptimalPulse N Bdis‖ ^ 2 = 1 := by
  rw [crbOptimalPulse_def, Matrix.norm_dctIVEquiv, EuclideanSpace.real_norm_sq_eq]
  set k : Fin N := ⟨Bdis - 1, by omega⟩
  have hiff (i : Fin N) : i.1 + 1 = Bdis ↔ i = k :=
    ⟨fun h ↦ Fin.ext (by dsimp [k]; omega), fun h ↦ by subst h; dsimp [k]; omega⟩
  have hsum :
      (∑ i : Fin N,
          ((WithLp.toLp 2 fun j : Fin N ↦ if j.1 + 1 = Bdis then (1 : ℝ) else 0) i) ^ 2) =
        ∑ i : Fin N, if i = k then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      change (if i.1 + 1 = Bdis then (1 : ℝ) else 0) ^ 2 = _
      by_cases hik : i = k <;> simp [hiff, hik]
  rw [hsum]
  simp

/-- The CRB-optimal sinusoidal pulse belongs to the frequency feasible set $\mathcal{F}$. -/
theorem crbOptimalPulse_mem_frequencyFeasibleSet (N Bdis : ℕ) [NeZero N] :
    crbOptimalPulse N Bdis ∈ frequencyFeasibleSet N Bdis := by
  rw [mem_frequencyFeasibleSet_iff]
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · rw [crbOptimalPulse_dctIV_apply]; split_ifs <;> norm_num
  · rw [crbOptimalPulse_dctIV_apply]; simp [show i.1 + 1 ≠ Bdis by omega]

/-- Whenever $N \ge 2$ and $1 \le B_{\mathrm{dis}} \le N$, the zero-lag entry of
`crbOptimalPulse N Bdis` satisfies $r_0 < 1$. -/
theorem crbOptimalPulse_zero_lt_one {N Bdis : ℕ} [NeZero N] (hN : 2 ≤ N)
    (hB₁ : 1 ≤ Bdis) (hBN : Bdis ≤ N) :
    crbOptimalPulse N Bdis 0 < 1 := by
  rw [crbOptimalPulse_def, Matrix.dctIVEquiv_apply]
  set k : Fin N := ⟨Bdis - 1, by omega⟩
  have hiff (n : Fin N) : n.1 + 1 = Bdis ↔ n = k :=
    ⟨fun h ↦ Fin.ext (by dsimp [k]; omega), fun h ↦ by subst h; dsimp [k]; omega⟩
  have hsum :
      (∑ n : Fin N, Matrix.dctIV N 0 n * (if n.1 + 1 = Bdis then (1 : ℝ) else 0)) =
        Matrix.dctIV N 0 k := by simp [hiff]
  rw [hsum, Matrix.dctIV_apply]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsqrt_le : Real.sqrt (2 / (N : ℝ)) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one hN_pos).mpr (Nat.cast_le.mpr hN))
  have hsqrt_pos : 0 < Real.sqrt (2 / (N : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  set θ : ℝ := Real.pi / (4 * (N : ℝ)) * (2 * (k : ℝ) + 1)
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hk_lt : 2 * (k : ℝ) + 1 < 2 * (N : ℝ) := by
    exact_mod_cast (show 2 * (k : ℕ) + 1 < 2 * N by dsimp [k]; omega)
  have hθ_le_pi : θ ≤ Real.pi := by
    have hlt : θ < Real.pi / (4 * (N : ℝ)) * (2 * (N : ℝ)) :=
      mul_lt_mul_of_pos_left hk_lt (by positivity)
    have heq : Real.pi / (4 * (N : ℝ)) * (2 * (N : ℝ)) = Real.pi / 2 := by
      field_simp [hN_pos.ne']; ring
    linarith [Real.pi_pos]
  have hcos_lt : Real.cos θ < 1 := by
    simpa [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, hθ_le_pi⟩ hθ_pos
  have harg_eq :
      Real.pi / (4 * (N : ℝ)) * ((2 * ((0 : Fin N) : ℝ) + 1) * (2 * (k : ℝ) + 1)) = θ := by
    dsimp [θ]; simp
  rw [harg_eq]
  exact (mul_lt_mul_of_pos_left hcos_lt hsqrt_pos).trans_le (by simpa using hsqrt_le)

/-- For every $N \ge 2$ and $1 \le B_{\mathrm{dis}} \le N$, the CRB-optimal sinusoidal pulse
violates the temporal unit-peak normalization $r_0 = 1$ and hence lies outside $\mathcal{T}$ and
$\mathcal{S}$. -/
theorem not_crbOptimalPulse_mem_temporalFeasibleSet {N Bdis : ℕ} [NeZero N] (hN : 2 ≤ N)
    (hB₁ : 1 ≤ Bdis) (hBN : Bdis ≤ N) :
    crbOptimalPulse N Bdis ∉ temporalFeasibleSet N := by
  rw [mem_temporalFeasibleSet_iff]
  rintro ⟨h0, -⟩
  linarith [crbOptimalPulse_zero_lt_one hN hB₁ hBN]

/-- Specialization at $N = 2, B_{\mathrm{dis}} = 2$:
`crbOptimalPulse 2 2 ∉ temporalFeasibleSet 2`. -/
theorem not_crbOptimalPulse_mem_temporalFeasibleSet_two :
    crbOptimalPulse 2 2 ∉ temporalFeasibleSet 2 :=
  not_crbOptimalPulse_mem_temporalFeasibleSet le_rfl (by norm_num) le_rfl

end CRBOptimalBenchmark

/-! ### 3. High-SNR Asymptotic CRB Ratio and Eq. (15) Discrepancy -/

section HighSNRAsymptotics

/-- Continuous symmetric uniform baseband power spectral amplitude on $[-B, B]$, taking the
value $(2B)^{-1/2}$ on $|f| \le B$ and $0$ outside $[-B, B]$. -/
noncomputable def uniformPSDSpectrum (B f : ℝ) : ℂ :=
  if |f| ≤ B then ((Real.sqrt (2 * B))⁻¹ : ℂ) else 0

/-- Definitional formula for `uniformPSDSpectrum`. -/
theorem uniformPSDSpectrum_def (B f : ℝ) :
    uniformPSDSpectrum B f = if |f| ≤ B then ((Real.sqrt (2 * B))⁻¹ : ℂ) else 0 := by
  rfl

private lemma uniformPSDSpectrum_norm_sq {B : ℝ} (hB : 0 < B) (f : ℝ) :
    ‖uniformPSDSpectrum B f‖ ^ 2 = if |f| ≤ B then (2 * B)⁻¹ else 0 := by
  rw [uniformPSDSpectrum_def]; split_ifs
  · rw [norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by positivity)]
  · simp

/-- The spectral second moment $\int_0^B f^2 B^{-1}\,df$ of a uniform one-sided power spectral
density on $(0, B]$ equals $B^2 / 3$ for every $B > 0$. -/
theorem uniformPSD_secondMoment_eq {B : ℝ} (hB : 0 < B) :
    (∫ f in Set.Ioc 0 B, f ^ 2 * B⁻¹) = B ^ 2 / 3 := by
  rw [← intervalIntegral.integral_of_le hB.le, intervalIntegral.integral_mul_const, integral_pow]
  norm_num; field_simp [hB.ne']

/-- Mean-square error $\int_{-L}^{L} x^2 (2L)^{-1}\,dx = L^2 / 3$ of a uniformly distributed
range estimate on $[-L, L]$ (modeling unresolvable global ambiguity in Section IV). -/
theorem uniform_symmetric_secondMoment_eq {L : ℝ} (hL : 0 < L) :
    (∫ x in Set.Ioc (-L) L, x ^ 2 * (2 * L)⁻¹) = L ^ 2 / 3 := by
  rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_mul_const,
    integral_pow]
  norm_num; field_simp [hL.ne']; ring

/-- For every $B > 0$, the mean-square bandwidth of `uniformPSDSpectrum B` equals $B^2 / 3$. -/
theorem meanSquareBandwidth_uniformPSDSpectrum {B : ℝ} (hB : 0 < B) :
    meanSquareBandwidth (uniformPSDSpectrum B) = B ^ 2 / 3 := by
  have hnorm : (fun f : ℝ ↦ ‖uniformPSDSpectrum B f‖ ^ 2) =
      Set.indicator (Set.Icc (-B) B) (fun _ ↦ (2 * B)⁻¹) := by
    ext f; simp [uniformPSDSpectrum_norm_sq hB, Set.indicator_apply, abs_le]
  have hmom : (fun f : ℝ ↦ f ^ 2 * ‖uniformPSDSpectrum B f‖ ^ 2) =
      Set.indicator (Set.Icc (-B) B) (fun f ↦ f ^ 2 * (2 * B)⁻¹) := by
    ext f; simp [uniformPSDSpectrum_norm_sq hB, Set.indicator_apply, abs_le]
  have hden : (∫ f : ℝ, ‖uniformPSDSpectrum B f‖ ^ 2) = 1 := by
    rw [hnorm, MeasureTheory.integral_indicator measurableSet_Icc,
      ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const,
      smul_eq_mul]
    field_simp [show 2 * B ≠ 0 by positivity]; ring
  have hnum : (∫ f : ℝ, f ^ 2 * ‖uniformPSDSpectrum B f‖ ^ 2) = B ^ 2 / 3 := by
    rw [hmom, MeasureTheory.integral_indicator measurableSet_Icc,
      ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc]
    exact uniform_symmetric_secondMoment_eq hB
  rw [meanSquareBandwidth_def, hnum, hden, div_one]

/-- For every $B > 0$, the RMS bandwidth of `uniformPSDSpectrum B` equals $B / \sqrt{3}$. -/
theorem rmsBandwidth_uniformPSDSpectrum {B : ℝ} (hB : 0 < B) :
    rmsBandwidth (uniformPSDSpectrum B) = B / Real.sqrt 3 := by
  rw [rmsBandwidth_def, meanSquareBandwidth_uniformPSDSpectrum hB,
    Real.sqrt_div (sq_nonneg B), Real.sqrt_sq hB.le]

/-- In the high-SNR regime, the ratio $\frac{1}{B^2}\int_0^B f^2 B^{-1}\,df$ between the
minimum CRB (band-edge tone at frequency $B$) and the Sinc-pulse CRB (uniform PSD on $[0, B]$)
equals $1 / 3$ for every $B > 0$. -/
theorem highSNR_crb_ratio_eq_one_third {B : ℝ} (hB : 0 < B) :
    (1 / B ^ 2) * (∫ f in Set.Ioc 0 B, f ^ 2 * B⁻¹) = 1 / 3 := by
  rw [uniformPSD_secondMoment_eq hB]; field_simp [hB.ne']

/-- Expressed directly via `rangingCRB`, the ratio of the band-edge tone CRB ($\beta = B$) to the
uniform-PSD Sinc CRB ($\beta^2 = \int_0^B f^2 B^{-1}\,df$) equals $1 / 3$. -/
theorem rangingCRB_tone_div_uniformPSD_eq_one_third {c B snr : ℝ}
    (hc : c ≠ 0) (hB : 0 < B) (hsnr : snr ≠ 0) :
    rangingCRB c B snr /
      rangingCRB c (Real.sqrt (∫ f in Set.Ioc 0 B, f ^ 2 * B⁻¹)) snr = 1 / 3 := by
  rw [uniformPSD_secondMoment_eq hB, rangingCRB_def, rangingCRB_def, Real.sq_sqrt (by positivity)]
  field_simp [hc, hB.ne', hsnr]

/-- Expressed directly via `rmsBandwidth (uniformPSDSpectrum B)`, the ratio of the band-edge
tone CRB ($\beta = B$) to the uniform-PSD Sinc CRB equals $1 / 3$. -/
theorem rangingCRB_tone_div_uniformPSD_spectrum_eq_one_third {c B snr : ℝ}
    (hc : c ≠ 0) (hB : 0 < B) (hsnr : snr ≠ 0) :
    rangingCRB c B snr / rangingCRB c (rmsBandwidth (uniformPSDSpectrum B)) snr = 1 / 3 := by
  rw [rmsBandwidth_uniformPSDSpectrum hB, rangingCRB_def, rangingCRB_def, div_pow,
    Real.sq_sqrt (by norm_num)]
  field_simp [hc, hB.ne', hsnr]

/-- Counterexample at $B = 2$ to the printed Eq. (15) expression: with outer factor $1 / B$ and
exponent $-1$ on the integral, $\frac{1}{2}\left(\int_0^2 f^2 \cdot 2^{-1}\,df\right)^{-1} =
\frac{3}{8} \ne \frac{1}{3}$. -/
theorem errata_eq15_printed_factor_ne :
    (1 / (2 : ℝ)) * (∫ f in Set.Ioc 0 (2 : ℝ), f ^ 2 * (2 : ℝ)⁻¹)⁻¹ ≠ 1 / 3 := by
  rw [uniformPSD_secondMoment_eq (by norm_num : (0 : ℝ) < 2)]; norm_num

/-- Counterexample at $B = 1$ to the omitted square root in `ZZB.tex:78`: using
`meanSquareBandwidth (uniformPSDSpectrum 1)` directly in place of $\beta$ in `rangingCRB` yields
the CRB ratio $1 / 9 \ne 1 / 3$. -/
theorem errata_rmsBandwidth_without_sqrt_ne :
    rangingCRB 1 1 1 /
      rangingCRB 1 (meanSquareBandwidth (uniformPSDSpectrum 1)) 1 ≠ 1 / 3 := by
  have hratio : rangingCRB 1 1 1 /
      rangingCRB 1 (meanSquareBandwidth (uniformPSDSpectrum 1)) 1 = 1 / 9 := by
    rw [meanSquareBandwidth_uniformPSDSpectrum one_pos, rangingCRB_def, rangingCRB_def]
    field_simp [Real.pi_ne_zero]; ring
  rw [hratio]; norm_num

end HighSNRAsymptotics

/-! ### 4. Low-SNR ZZB Monotonicity and ACF-Widening Principle -/

section LowSNRMonotonicity

/-- For $\mathrm{SNR}_{\mathrm{D}} \ge 0$, the scalar ZZB kernel $r \mapsto
Q\!\left(\sqrt{\frac{1}{2}\mathrm{SNR}_{\mathrm{D}}(1 - r)}\right)$ is monotone increasing in $r$:
larger normalized correlation $r$ decreases $1 - r$ and thus increases the pairwise binary
detection error probability $Q(\sqrt{\frac{1}{2}\mathrm{SNR}_{\mathrm{D}}(1 - r)})$. -/
theorem zzbScalarKernel_mono_of_nonneg {snrD r₁ r₂ : ℝ} (hsnr : 0 ≤ snrD) (hr : r₁ ≤ r₂) :
    zzbScalarKernel snrD r₁ ≤ zzbScalarKernel snrD r₂ := by
  rw [zzbScalarKernel_def, zzbScalarKernel_def]
  exact ProbabilityTheory.antitone_gaussianQ
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_sub_left hr 1) (by positivity)))

/-- For $\mathrm{SNR}_{\mathrm{D}} > 0$ and $r_1 < r_2 \le 1$, the scalar ZZB kernel strictly
increases with $r$. -/
theorem zzbScalarKernel_strictMono_of_pos {snrD r₁ r₂ : ℝ}
    (hsnr : 0 < snrD) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ ≤ 1) :
    zzbScalarKernel snrD r₁ < zzbScalarKernel snrD r₂ := by
  rw [zzbScalarKernel_def, zzbScalarKernel_def]
  exact ProbabilityTheory.strictAnti_gaussianQ
    (Real.sqrt_lt_sqrt (by nlinarith) (mul_lt_mul_of_pos_left (sub_lt_sub_left hr₁₂ 1)
      (by positivity)))

/-- Continuous ZZB functional monotonicity with respect to the normalized ACF (Remark 4): for
$\mathrm{SNR} \ge 0$ and continuous normalized ACFs with $\widetilde{R}_1(x) \le
\widetilde{R}_2(x)$ on $(0, \epsilon_{\max}]$,
$\zeta_{\mathrm{SNR}}[\widetilde{R}_1] \le \zeta_{\mathrm{SNR}}[\widetilde{R}_2]$. -/
theorem zzbFunctional_mono_acf {snr εMax : ℝ} (hsnr : 0 ≤ snr)
    {R₁ R₂ : ℝ → ℝ} (hR₁ : Continuous R₁) (hR₂ : Continuous R₂)
    (hR : ∀ x ∈ Set.Ioc 0 εMax, R₁ x ≤ R₂ x) :
    zzbFunctional snr εMax R₁ ≤ zzbFunctional snr εMax R₂ := by
  have hcont {R : ℝ → ℝ} (hRc : Continuous R) :
      Continuous (fun x ↦ x * zzbScalarKernel snr (R x)) := by
    simp_rw [zzbScalarKernel_def]
    exact continuous_id.mul (ProbabilityTheory.continuous_gaussianQ.comp
      (Continuous.sqrt (continuous_const.mul (continuous_const.sub hRc))))
  rw [zzbFunctional_def, zzbFunctional_def]
  exact MeasureTheory.setIntegral_mono_on (hcont hR₁).integrableOn_Ioc
    (hcont hR₂).integrableOn_Ioc measurableSet_Ioc fun x hx ↦
    mul_le_mul_of_nonneg_left (zzbScalarKernel_mono_of_nonneg hsnr (hR x hx)) hx.1.le

/-- Discretized ZZB objective monotonicity with respect to the normalized ACF (Remark 4): for
$\mathrm{SNR}_{\mathrm{D}} \ge 0$, $\epsilon_{\max} \ge 0$, and $\mathbf{r}_1 \le \mathbf{r}_2$
entrywise on $\mathbb{R}^N$,
$\zeta_{\mathrm{SNR}_{\mathrm{D}}}(\mathbf{r}_1) \le
\zeta_{\mathrm{SNR}_{\mathrm{D}}}(\mathbf{r}_2)$. -/
theorem zzbDiscreteObj_mono_acf {snrD εMax : ℝ} (hsnr : 0 ≤ snrD) (hε : 0 ≤ εMax)
    (N : ℕ) {r₁ r₂ : EuclideanSpace ℝ (Fin N)} (hr : ∀ i : Fin N, r₁ i ≤ r₂ i) :
    zzbDiscreteObj snrD εMax N r₁ ≤ zzbDiscreteObj snrD εMax N r₂ := by
  rw [zzbDiscreteObj_def, zzbDiscreteObj_def]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (zzbScalarKernel_mono_of_nonneg hsnr (hr i)) (samplePoint_nonneg hε N i)

end LowSNRMonotonicity

/-! ### 5. SNR-Adaptive Waveform Selection Strategy (Remark 3) -/

section AdaptiveStrategy

/-- Mean-square ranging error $\mathbb{E}_{P}[(d - \hat{d})^2]$ on a measurable probability space
$(\Omega, P)$. -/
noncomputable def estimatorMSE {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (d dhat : Ω → ℝ) : ℝ :=
  ∫ ω : Ω, (d ω - dhat ω) ^ 2 ∂P

/-- Definitional formula for `estimatorMSE`. -/
theorem estimatorMSE_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (d dhat : Ω → ℝ) :
    estimatorMSE P d dhat = ∫ ω : Ω, (d ω - dhat ω) ^ 2 ∂P := by
  rfl

/-- Mean-square ranging error is non-negative for every measure $P$ and estimators
$d, \hat{d}$. -/
theorem estimatorMSE_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (d dhat : Ω → ℝ) :
    0 ≤ estimatorMSE P d dhat := by
  rw [estimatorMSE_def]
  exact MeasureTheory.integral_nonneg fun ω ↦ sq_nonneg (d ω - dhat ω)

/-- Minimum achievable MSE over a nonempty finite dictionary $D$ of candidate ranging waveforms
evaluated at operating signal-to-noise ratio $\mathrm{SNR}$ (Remark 3, lines 216–219). -/
noncomputable def adaptiveMinMSE {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : Finset (EuclideanSpace ℝ (Fin N))) (hD : D.Nonempty)
    (P : ℝ → Measure Ω) (d : ℝ → Ω → ℝ)
    (dhat : EuclideanSpace ℝ (Fin N) → ℝ → Ω → ℝ) (snr : ℝ) : ℝ :=
  D.inf' hD (fun w ↦ estimatorMSE (P snr) (d snr) (dhat w snr))

/-- Definitional formula for `adaptiveMinMSE`. -/
theorem adaptiveMinMSE_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : Finset (EuclideanSpace ℝ (Fin N))) (hD : D.Nonempty)
    (P : ℝ → Measure Ω) (d : ℝ → Ω → ℝ)
    (dhat : EuclideanSpace ℝ (Fin N) → ℝ → Ω → ℝ) (snr : ℝ) :
    adaptiveMinMSE D hD P d dhat snr =
      D.inf' hD (fun w ↦ estimatorMSE (P snr) (d snr) (dhat w snr)) := by
  rfl

/-- An SNR-adaptive waveform selector choosing a waveform in $D$ that achieves
`adaptiveMinMSE` at the operating signal-to-noise ratio `snr` (Remark 3). -/
noncomputable def adaptiveWaveformSelect {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : Finset (EuclideanSpace ℝ (Fin N))) (hD : D.Nonempty)
    (P : ℝ → Measure Ω) (d : ℝ → Ω → ℝ)
    (dhat : EuclideanSpace ℝ (Fin N) → ℝ → Ω → ℝ) (snr : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  (Finset.exists_mem_eq_inf' hD
    (fun w ↦ estimatorMSE (P snr) (d snr) (dhat w snr))).choose

/-- Definitional formula for `adaptiveWaveformSelect`. -/
theorem adaptiveWaveformSelect_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : Finset (EuclideanSpace ℝ (Fin N))) (hD : D.Nonempty)
    (P : ℝ → Measure Ω) (d : ℝ → Ω → ℝ)
    (dhat : EuclideanSpace ℝ (Fin N) → ℝ → Ω → ℝ) (snr : ℝ) :
    adaptiveWaveformSelect D hD P d dhat snr =
      (Finset.exists_mem_eq_inf' hD
        (fun w ↦ estimatorMSE (P snr) (d snr) (dhat w snr))).choose := by
  rfl

/-- The selected adaptive waveform belongs to the candidate dictionary `D`. -/
theorem adaptiveWaveformSelect_mem {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : Finset (EuclideanSpace ℝ (Fin N))) (hD : D.Nonempty)
    (P : ℝ → Measure Ω) (d : ℝ → Ω → ℝ)
    (dhat : EuclideanSpace ℝ (Fin N) → ℝ → Ω → ℝ) (snr : ℝ) :
    adaptiveWaveformSelect D hD P d dhat snr ∈ D :=
  (Finset.exists_mem_eq_inf' hD
    (fun w ↦ estimatorMSE (P snr) (d snr) (dhat w snr))).choose_spec.1

/-- If every waveform in `D` belongs to `discreteFeasibleSet N Bdis`, then the selected
adaptive waveform is also feasible in `discreteFeasibleSet N Bdis`. -/
theorem adaptiveWaveformSelect_feasible {N Bdis : ℕ} [NeZero N] {Ω : Type*}
    [MeasurableSpace Ω]
    (D : Finset (EuclideanSpace ℝ (Fin N))) (hD : D.Nonempty)
    (P : ℝ → Measure Ω) (d : ℝ → Ω → ℝ)
    (dhat : EuclideanSpace ℝ (Fin N) → ℝ → Ω → ℝ) (snr : ℝ)
    (hfeas : ∀ w ∈ D, w ∈ discreteFeasibleSet N Bdis) :
    adaptiveWaveformSelect D hD P d dhat snr ∈ discreteFeasibleSet N Bdis :=
  hfeas _ (adaptiveWaveformSelect_mem D hD P d dhat snr)

/-- The MSE achieved by `adaptiveWaveformSelect` equals `adaptiveMinMSE`. -/
theorem estimatorMSE_adaptiveWaveformSelect_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : Finset (EuclideanSpace ℝ (Fin N))) (hD : D.Nonempty)
    (P : ℝ → Measure Ω) (d : ℝ → Ω → ℝ)
    (dhat : EuclideanSpace ℝ (Fin N) → ℝ → Ω → ℝ) (snr : ℝ) :
    estimatorMSE (P snr) (d snr)
        (dhat (adaptiveWaveformSelect D hD P d dhat snr) snr) =
      adaptiveMinMSE D hD P d dhat snr := by
  have hspec := (Finset.exists_mem_eq_inf' hD
    (fun w ↦ estimatorMSE (P snr) (d snr) (dhat w snr))).choose_spec.2
  rw [adaptiveWaveformSelect_def, adaptiveMinMSE_def]
  exact hspec.symm

/-- The MSE of `adaptiveWaveformSelect` dominates every fixed candidate waveform in `D` at the
operating `snr`. -/
theorem estimatorMSE_adaptiveWaveformSelect_le {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : Finset (EuclideanSpace ℝ (Fin N))) (hD : D.Nonempty)
    (P : ℝ → Measure Ω) (d : ℝ → Ω → ℝ)
    (dhat : EuclideanSpace ℝ (Fin N) → ℝ → Ω → ℝ) (snr : ℝ)
    {w : EuclideanSpace ℝ (Fin N)} (hw : w ∈ D) :
    estimatorMSE (P snr) (d snr)
        (dhat (adaptiveWaveformSelect D hD P d dhat snr) snr) ≤
      estimatorMSE (P snr) (d snr) (dhat w snr) := by
  rw [estimatorMSE_adaptiveWaveformSelect_eq, adaptiveMinMSE_def]
  exact Finset.inf'_le _ hw

/-- Under ZZB admissibility on `D`, the discretized ZZB objective bounds the selected
adaptive waveform's MSE from below. -/
theorem zzbDiscreteObj_le_estimatorMSE_adaptiveWaveformSelect
    {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : Finset (EuclideanSpace ℝ (Fin N))) (hD : D.Nonempty)
    (P : ℝ → Measure Ω) (d : ℝ → Ω → ℝ)
    (dhat : EuclideanSpace ℝ (Fin N) → ℝ → Ω → ℝ)
    (snr εMax : ℝ)
    (hzzb : ∀ w ∈ D,
      zzbDiscreteObj snr εMax N w ≤ estimatorMSE (P snr) (d snr) (dhat w snr)) :
    zzbDiscreteObj snr εMax N (adaptiveWaveformSelect D hD P d dhat snr) ≤
      estimatorMSE (P snr) (d snr)
        (dhat (adaptiveWaveformSelect D hD P d dhat snr) snr) :=
  hzzb _ (adaptiveWaveformSelect_mem D hD P d dhat snr)

/-- Concrete finite-probability-space witness (`Ω = Bool`, fair coin measure) for Remark 3
(`ZZB.tex:216–219`): for every `snr > 0`, there exist distinct feasible waveforms `r₁, r₂` in
`discreteFeasibleSet 2 2` and ZZB-admissible estimators such that `r₁` is strictly ZZB-optimal
over `{r₁, r₂}`, yet `r₂` has strictly smaller MSE and is chosen by `adaptiveWaveformSelect`. -/
theorem exists_finiteProb_zzb_optimal_not_mse_optimal {snr : ℝ} (hsnr : 0 < snr) :
    ∃ (D : Finset (EuclideanSpace ℝ (Fin 2))) (hD : D.Nonempty)
      (P : ℝ → Measure Bool) (d : ℝ → Bool → ℝ)
      (dhat : EuclideanSpace ℝ (Fin 2) → ℝ → Bool → ℝ)
      (r₁ r₂ : EuclideanSpace ℝ (Fin 2)),
      (∀ s, IsProbabilityMeasure (P s)) ∧
      r₁ ∈ D ∧ r₂ ∈ D ∧ r₁ ≠ r₂ ∧
      (∀ w ∈ D, w ∈ discreteFeasibleSet 2 2) ∧
      (∀ w ∈ D, zzbDiscreteObj snr 2 2 w ≤ estimatorMSE (P snr) (d snr) (dhat w snr)) ∧
      (∀ w ∈ D, zzbDiscreteObj snr 2 2 r₁ ≤ zzbDiscreteObj snr 2 2 w) ∧
      zzbDiscreteObj snr 2 2 r₁ < zzbDiscreteObj snr 2 2 r₂ ∧
      estimatorMSE (P snr) (d snr) (dhat r₂ snr) <
        estimatorMSE (P snr) (d snr) (dhat r₁ snr) ∧
      adaptiveWaveformSelect D hD P d dhat snr = r₂ ∧
      adaptiveWaveformSelect D hD P d dhat snr ≠ r₁ := by
  classical
  let r₁ : EuclideanSpace ℝ (Fin 2) := sincPulse 2 2
  let r₂ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
  have hr₁_mem : r₁ ∈ discreteFeasibleSet 2 2 := sincPulse_mem_discreteFeasibleSet (by norm_num)
  have hr₁_one_eq :
      r₁ 1 = (Matrix.dctIV 2 0 1 - Matrix.dctIV 2 0 0) * sincPulseCoeff 2 2 := by
    change sincPulse 2 2 1 = _
    rw [sincPulse_apply, Fin.sum_univ_two]
    simp only [show ((0 : Fin 2) : ℕ) < 2 by decide, show ((1 : Fin 2) : ℕ) < 2 by decide,
      ↓reduceIte, (Matrix.isSymm_dctIV 2).apply 0 1, Matrix.dctIV_two_one_one_eq_neg]
    ring
  have hr₁_one_neg : r₁ 1 < 0 := by
    rw [hr₁_one_eq]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr Matrix.dctIV_two_zero_one_lt_zero_zero)
      (sincPulseCoeff_pos (by norm_num))
  have hr₂_zero : r₂ 0 = 1 := by simp [r₂]
  have hr₂_one : r₂ 1 = 0 := by simp [r₂]
  have hr₂_mem : r₂ ∈ discreteFeasibleSet 2 2 := by
    rw [mem_discreteFeasibleSet_iff]
    refine ⟨⟨hr₂_zero, fun i ↦ by fin_cases i <;> simp [r₂]⟩, fun i ↦ ?_, fun i hi ↦ by omega⟩
    rw [Matrix.dctIVEquiv_apply, Fin.sum_univ_two, hr₂_zero, hr₂_one, mul_one, mul_zero,
      add_zero, (Matrix.isSymm_dctIV 2).apply 0 i]
    exact (Matrix.dctIV_zero_pos 2 i).le
  have hr_ne : r₁ ≠ r₂ := fun h ↦ by
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; linarith
  have hobj_eq (r : EuclideanSpace ℝ (Fin 2)) :
      zzbDiscreteObj snr 2 2 r = 2 * zzbScalarKernel snr (r 1) := by
    rw [zzbDiscreteObj_def, Fin.sum_univ_two, samplePoint_zero, samplePoint_def]
    norm_num
  have hzzb_lt : zzbDiscreteObj snr 2 2 r₁ < zzbDiscreteObj snr 2 2 r₂ := by
    rw [hobj_eq r₁, hobj_eq r₂]
    exact mul_lt_mul_of_pos_left
      (zzbScalarKernel_strictMono_of_pos hsnr (by linarith) (by linarith)) zero_lt_two
  have hzzb_r₂_le : zzbDiscreteObj snr 2 2 r₂ ≤ 1 := by
    rw [hobj_eq r₂]; linarith [zzbScalarKernel_le_half snr (r₂ 1)]
  let D : Finset (EuclideanSpace ℝ (Fin 2)) := {r₁, r₂}
  have hD : D.Nonempty := ⟨r₁, by simp [D]⟩
  let P : ℝ → Measure Bool := fun _ ↦
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hP : ∀ s : ℝ, IsProbabilityMeasure (P s) := fun _ ↦ ⟨by
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1⟩
  let d : ℝ → Bool → ℝ := fun _ _ ↦ 0
  let dhat : EuclideanSpace ℝ (Fin 2) → ℝ → Bool → ℝ :=
    fun w _ b ↦ if w = r₁ then 2 else if b then 1 else 2
  have hint_P (f : Bool → ℝ) :
      ∫ b : Bool, f b ∂(P snr) = (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
    have hf_f : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      (MeasureTheory.integrable_dirac (by simp)).smul_measure (by norm_num)
    have hf_t : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      (MeasureTheory.integrable_dirac (by simp)).smul_measure (by norm_num)
    change ∫ b : Bool, f b ∂((1 / 2 : ℝ≥0∞) • Measure.dirac false +
      (1 / 2 : ℝ≥0∞) • Measure.dirac true) = _
    rw [MeasureTheory.integral_add_measure hf_f hf_t, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
      MeasureTheory.integral_dirac, smul_eq_mul, smul_eq_mul]
    norm_num
  have hmse₁ : estimatorMSE (P snr) (d snr) (dhat r₁ snr) = 4 := by
    rw [estimatorMSE_def, hint_P]; simp only [d, dhat, ↓reduceIte]; norm_num
  have hmse₂ : estimatorMSE (P snr) (d snr) (dhat r₂ snr) = 5 / 2 := by
    rw [estimatorMSE_def, hint_P]; dsimp [d, dhat]; simp [hr_ne.symm]; norm_num
  have hsel_eq : adaptiveWaveformSelect D hD P d dhat snr = r₂ := by
    have hm := adaptiveWaveformSelect_mem D hD P d dhat snr
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2
    · have hle := estimatorMSE_adaptiveWaveformSelect_le D hD P d dhat snr (by simp [D] : r₂ ∈ D)
      rw [h1, hmse₁, hmse₂] at hle; norm_num at hle
    · exact h2
  refine ⟨D, hD, P, d, dhat, r₁, r₂, hP, by simp [D], by simp [D], hr_ne, ?_, ?_, ?_,
    hzzb_lt, by linarith, hsel_eq, by rw [hsel_eq]; exact hr_ne.symm⟩
  · intro w hw; simp only [D, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  · intro w hw; simp only [D, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> linarith
  · intro w hw; simp only [D, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> [exact le_rfl; exact hzzb_lt.le]

end AdaptiveStrategy

end Papers.arxiv_2310_02963
