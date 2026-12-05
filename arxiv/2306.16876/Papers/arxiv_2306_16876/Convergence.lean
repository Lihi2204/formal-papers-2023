module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shivani Aeri, Rakesh Kumar,
Dumitru Baleanu, and Kottakkaran Sooppy Nisar, "Vieta-Lucas Wavelet based schemes
for the numerical solution of the singular models", arXiv:2306.16876 (v1),
https://arxiv.org/abs/2306.16876v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2306_16876.TailEstimates
public import Papers.arxiv_2306_16876.Wavelets

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Probability.Moments.VanishingMoments

/-!
# Hilbert Basis Completeness, Uniform Convergence, and Sharp `L²` Error Bounds

This module formalizes the convergence and truncation-error theory from Section 7 of Shivani Aeri,
Rakesh Kumar, Dumitru Baleanu, and Kottakkaran Sooppy Nisar, *"Vieta-Lucas Wavelet based schemes
for the numerical solution of the singular models"*, `arXiv:2306.16876v1`:

1. **Complete orthonormal `HilbertBasis` and `L²` wavelet expansion**: bundling of each wavelet
   `vietaLucasWavelet k s m` into `Lp ℝ 2 (waveletMeasure k)`, cell-wise polynomial moment
   determinacy proving triviality of the orthogonal complement of the wavelet span for `1 ≤ k`,
   construction of `vietaLucasWaveletHilbertBasis`, unconditional `HasSum` expansions over both
   `Fin (2 ^ (k - 1)) × ℕ` and `ℕ × ℕ`, `L²` convergence of `truncatedWaveletSeriesLp`, and the
   exact Parseval remainder identity `norm_sq_sub_truncatedWaveletSeriesLp`.
2. **Cosine integral representation, coefficient decay, and uniform convergence on `[0, 2)`**:
   reduction of `waveletCoeff k s m Y` to a dyadic cosine integral on `[0, π]`, integration-by-parts
   decay bounds at `m = 1` and `2 ≤ m` (in both `2 ^ k` and `s ^ (5 / 2)` forms), uniform
   convergence of `truncatedWaveletSeries k M Y` to `Y` on `[0, 2)` for `C²` functions on `[0, 2]`,
   and the pointwise double-infinite series expansion `eq_tsum_waveletSeries_on_Ico`.
3. **Intended-domain disproofs of the literal Section 7 error formula and sharp repaired `L²` error
   bound**: smooth benchmark `cubicBenchmark` (`ζ ↦ ζ ^ 3 / 12`), refutation of both the negative
   literal radicand and the sign-corrected doubly-exponential `2 ^ (5 * (2 ^ (k - 1) - 1))`
   denominator at `k = 5, M = 3, H = 1`, together with the sharp repaired strict (`0 < H`) and weak
   (`H : ℝ`) `L²` truncation error bounds `norm_sub_truncatedWaveletSeriesLp_lt` and
   `norm_sub_truncatedWaveletSeriesLp_le` scaling as `(H / 2 ^ (2 * (k - 1))) * √(π * I_M)`.

## Main declarations

* Wavelet `HilbertBasis` and `L²` convergence:
  `vietaLucasWaveletLp`, `vietaLucasWaveletLp_def`, `coeFn_vietaLucasWaveletLp`,
  `waveletCoeff_congr_ae`, `waveletCoeff_toLp`, `orthonormal_vietaLucasWaveletLp`,
  `orthogonal_span_vietaLucasWaveletLp_eq_bot`, `vietaLucasWaveletHilbertBasis`,
  `coe_vietaLucasWaveletHilbertBasis`, `repr_vietaLucasWaveletHilbertBasis`,
  `repr_vietaLucasWaveletHilbertBasis_toLp`, `hasSum_vietaLucasWaveletLp`,
  `hasSum_vietaLucasWaveletLp_nat`, `tsum_sq_waveletCoeff`, `truncatedWaveletSeriesLp`,
  `truncatedWaveletSeriesLp_def`, `coeFn_truncatedWaveletSeriesLp`,
  `tendsto_truncatedWaveletSeriesLp`, `norm_sq_sub_truncatedWaveletSeriesLp`.
* Cosine representation, coefficient decay, and uniform convergence:
  `waveletCoeff_eq_cos_integral`, `waveletCoeff_zero_eq_cos_integral`,
  `abs_waveletCoeff_one_le`, `abs_waveletCoeff_one_le_rpow_s`,
  `abs_waveletCoeff_le_pow`, `abs_waveletCoeff_le_rpow_s`,
  `tendstoUniformlyOn_truncatedWaveletSeries`, `eq_tsum_waveletSeries_on_Ico`.
* Error-bound counterexamples and sharp repaired `L²` error estimate:
  `cubicBenchmark`, `cubicBenchmark_def`, `contDiffOn_cubicBenchmark`,
  `abs_iteratedDerivWithin_two_cubicBenchmark_le`, `paperLiteralErrorRadicand_neg`,
  `not_norm_sq_lt_paperLiteralErrorBound`,
  `not_norm_sq_le_paperLiteralErrorBound_cubicBenchmark`,
  `gt_paperDoublyExpErrorBound_cubicBenchmark`, `norm_sub_truncatedWaveletSeriesLp_lt`,
  `norm_sub_truncatedWaveletSeriesLp_le`.

## Source correspondence

* `arXiv:2306.16876v1` (`main.tex`, Section 7 `\label{sec7}`,
  lines 605–764):
  - First theorem of Section 7 (`L²` wavelet expansion, lines 608–658):
    `vietaLucasWaveletLp`, `orthonormal_vietaLucasWaveletLp`,
    `orthogonal_span_vietaLucasWaveletLp_eq_bot`, `vietaLucasWaveletHilbertBasis`,
    `hasSum_vietaLucasWaveletLp`, `hasSum_vietaLucasWaveletLp_nat`,
    `truncatedWaveletSeriesLp`, `tendsto_truncatedWaveletSeriesLp`,
    `norm_sq_sub_truncatedWaveletSeriesLp`.
  - Second theorem of Section 7 (`\label{8b}` and `\eqref{8c1}`–`\eqref{8c4}`, lines 659–731):
    `waveletCoeff_eq_cos_integral`, `waveletCoeff_zero_eq_cos_integral`,
    `abs_waveletCoeff_one_le`, `abs_waveletCoeff_one_le_rpow_s`,
    `abs_waveletCoeff_le_pow`, `abs_waveletCoeff_le_rpow_s`,
    `tendstoUniformlyOn_truncatedWaveletSeries`, `eq_tsum_waveletSeries_on_Ico`.
  - Third theorem of Section 7 (`L²` truncation error bound, lines 736–764):
    `cubicBenchmark`, `paperLiteralErrorRadicand_neg`,
    `not_norm_sq_lt_paperLiteralErrorBound`,
    `not_norm_sq_le_paperLiteralErrorBound_cubicBenchmark`,
    `gt_paperDoublyExpErrorBound_cubicBenchmark`,
    `norm_sub_truncatedWaveletSeriesLp_lt`, `norm_sub_truncatedWaveletSeriesLp_le`.

## Formalization Notes

* `arXiv:2306.16876v1` (`main.tex` lines 739 and 748–760, Theorem 7.4): two
  statement discrepancies affect the displayed `L²` truncation error bound:
  1. On lines 739 and 759, the closed-form numerator for `\int_{M-1}^{\infty} (z^2 - 1)^{-2}\,dz`
     has reversed sign (`paperLiteralErrorNumerator M < 0` for all `M > 2`), making the radicand on
     line 739 and the squared-error bound on line 759 strictly negative
     (`paperLiteralErrorRadicand_neg`, `not_norm_sq_lt_paperLiteralErrorBound`, and
     `not_norm_sq_le_paperLiteralErrorBound_cubicBenchmark`).
  2. On line 748, the squared `L²` remainder of `\bar{Y}` is written over `s \ge 2^{k-1} + 1`
     (where the wavelets on `[0, 2)` vanish) rather than over the active cells
     `1 \le s \le 2^{k-1}`, and on lines 757–759 the constant factor `2^{-(5k - 5)}` is replaced by
     `2^{-(5\zeta - 5)}` and integrated over `\zeta \in [2^{k-1}, \infty)`, producing a
     doubly-exponential denominator `2^{5(2^{k-1} - 1)} \cdot 5 \ln 2`. Even after correcting the
     numerator sign, the smooth polynomial `cubicBenchmark` (`\zeta^3 / 12`) at `k = 5, M = 3,
     H = 1` strictly exceeds that doubly-exponential bound
     (`gt_paperDoublyExpErrorBound_cubicBenchmark`). Summing the `2^{k-1}` active cell tails yields
     the factor `2^{k-1} \cdot 2^{-(5k - 5)} = 2^{-4(k - 1)}`, giving the repaired bounds
     `norm_sub_truncatedWaveletSeriesLp_lt` and `norm_sub_truncatedWaveletSeriesLp_le`.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2306_16876

section HilbertBasisAndL2Convergence

open MeasureTheory

private lemma image_add_one_range (n : ℕ) :
    (Finset.range n).image (· + 1) = Finset.Icc 1 n := by
  ext x
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
  exact ⟨fun ⟨a, ha, hax⟩ ↦ ⟨by omega, by omega⟩, fun ⟨hx1, hx2⟩ ↦ ⟨x - 1, by omega, by omega⟩⟩

/-- Bundled `L²(waveletMeasure k)` vector representing `vietaLucasWavelet k s m`. -/
noncomputable def vietaLucasWaveletLp (k s m : ℕ) : Lp ℝ 2 (waveletMeasure k) :=
  (memLp_vietaLucasWavelet k s m).toLp (vietaLucasWavelet k s m)

/-- Definitional unfolding of `vietaLucasWaveletLp`. -/
theorem vietaLucasWaveletLp_def (k s m : ℕ) :
    vietaLucasWaveletLp k s m = (memLp_vietaLucasWavelet k s m).toLp (vietaLucasWavelet k s m) :=
  rfl

/-- Almost-everywhere pointwise coercion of `vietaLucasWaveletLp k s m` to
`vietaLucasWavelet k s m` with respect to `waveletMeasure k`. -/
theorem coeFn_vietaLucasWaveletLp (k s m : ℕ) :
    ⇑(vietaLucasWaveletLp k s m) =ᵐ[waveletMeasure k] vietaLucasWavelet k s m :=
  MemLp.coeFn_toLp (memLp_vietaLucasWavelet k s m)

private lemma ae_mem_Ico_waveletMeasure (k : ℕ) :
    ∀ᵐ ζ ∂waveletMeasure k, ζ ∈ Set.Ico (0 : ℝ) 2 := by
  rw [waveletMeasure_def]
  exact ae_restrict_mem measurableSet_Ico

private lemma vietaLucasWaveletLp_eq_zero_of_gt {k s m : ℕ} (hk : 1 ≤ k)
    (hs : 2 ^ (k - 1) < s) : vietaLucasWaveletLp k s m = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [coeFn_vietaLucasWaveletLp k s m, ae_mem_Ico_waveletMeasure k] with ζ hcoe hζ
  rw [hcoe, Pi.zero_apply]
  exact vietaLucasWavelet_eq_zero_on_Ico_of_gt hk hs hζ

/-- Almost-everywhere congruence of `waveletCoeff k s m` under `waveletMeasure k` for `1 ≤ k`. -/
theorem waveletCoeff_congr_ae {k : ℕ} (hk : 1 ≤ k) (s m : ℕ) {Y₁ Y₂ : ℝ → ℝ}
    (h : Y₁ =ᵐ[waveletMeasure k] Y₂) :
    waveletCoeff k s m Y₁ = waveletCoeff k s m Y₂ := by
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [waveletCoeff_eq_zero_zero, waveletCoeff_eq_zero_zero]
  · by_cases hs2 : s ≤ 2 ^ (k - 1)
    · have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
      rw [waveletCoeff_eq_integral_waveletMeasure hk hs1 hs2,
        waveletCoeff_eq_integral_waveletMeasure hk hs1 hs2]
      exact integral_congr_ae (h.mono fun _ hζ ↦ by dsimp only; rw [hζ])
    · have hs_gt : 2 ^ (k - 1) < s := not_le.mp hs2
      rw [waveletCoeff_eq_zero_of_gt hk hs_gt, waveletCoeff_eq_zero_of_gt hk hs_gt]

/-- For `1 ≤ k`, the `(s, m)` wavelet coefficient of `hY.toLp Y` agrees with
`waveletCoeff k s m Y`. -/
theorem waveletCoeff_toLp {k : ℕ} (hk : 1 ≤ k) (s m : ℕ) {Y : ℝ → ℝ}
    (hY : MemLp Y 2 (waveletMeasure k)) :
    waveletCoeff k s m (hY.toLp Y) = waveletCoeff k s m Y :=
  waveletCoeff_congr_ae hk s m (MemLp.coeFn_toLp hY)

private lemma inner_vietaLucasWaveletLp_apply {k s m : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) (f : Lp ℝ 2 (waveletMeasure k)) :
    inner ℝ (vietaLucasWaveletLp k s m) f = waveletCoeff k s m f := by
  rw [L2.inner_def, waveletCoeff_eq_integral_waveletMeasure hk hs1 hs2]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_vietaLucasWaveletLp k s m] with ζ hζ
  rw [hζ, RCLike.inner_apply, conj_trivial]

private lemma inner_vietaLucasWaveletLp_self {k : ℕ} (hk : 1 ≤ k)
    (p q : Fin (2 ^ (k - 1)) × ℕ) :
    inner ℝ (vietaLucasWaveletLp k (p.1.1 + 1) p.2)
        (vietaLucasWaveletLp k (q.1.1 + 1) q.2) =
      if p = q then 1 else 0 := by
  have hp1 : 1 ≤ p.1.1 + 1 := Nat.le_add_left 1 _
  have hq1 : 1 ≤ q.1.1 + 1 := Nat.le_add_left 1 _
  rw [inner_vietaLucasWaveletLp_apply hk hp1 p.1.2,
    waveletCoeff_congr_ae hk _ _ (coeFn_vietaLucasWaveletLp k (q.1.1 + 1) q.2),
    waveletCoeff_eq_integral_waveletMeasure hk hp1 p.1.2,
    integral_congr_ae (ae_of_all _ fun ζ ↦ mul_comm
      (vietaLucasWavelet k (q.1.1 + 1) q.2 ζ) (vietaLucasWavelet k (p.1.1 + 1) p.2 ζ)),
    integral_vietaLucasWavelet_mul_waveletMeasure hk hp1 p.1.2 hq1 q.1.2]
  rcases p with ⟨⟨s₁, hs₁⟩, m₁⟩
  rcases q with ⟨⟨s₂, hs₂⟩, m₂⟩
  simp [Prod.ext_iff, Fin.ext_iff]

/-- For `1 ≤ k`, the indexed family `p ↦ vietaLucasWaveletLp k (p.1.1 + 1) p.2` is orthonormal in
`Lp ℝ 2 (waveletMeasure k)`. -/
theorem orthonormal_vietaLucasWaveletLp {k : ℕ} (hk : 1 ≤ k) :
    Orthonormal ℝ (fun p : Fin (2 ^ (k - 1)) × ℕ ↦ vietaLucasWaveletLp k (p.1.1 + 1) p.2) :=
  orthonormal_iff_ite.mpr (inner_vietaLucasWaveletLp_self hk)

private lemma measurableSet_waveletSupport_local (k s : ℕ) :
    MeasurableSet (waveletSupport k s) := by
  rw [waveletSupport_def]
  exact measurableSet_Ico

private lemma integral_eval_C_cell_eq_zero_of_inner_zero {k s : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) {g : Lp ℝ 2 (waveletMeasure k)}
    (hinner : ∀ m : ℕ, inner ℝ (vietaLucasWaveletLp k s m) g = 0) (m : ℕ) :
    ∫ ζ, (Polynomial.Chebyshev.C ℝ m).eval ((2 : ℝ) ^ k * ζ - hatS s) * g ζ
      ∂((waveletMeasure k).restrict (waveletSupport k s)) = 0 := by
  have hm0 := hinner m
  rw [inner_vietaLucasWaveletLp_apply hk hs1 hs2,
    waveletCoeff_eq_integral_waveletMeasure hk hs1 hs2] at hm0
  have hind : (fun ζ ↦ g ζ * vietaLucasWavelet k s m ζ) =
      Set.indicator (waveletSupport k s)
        (fun ζ ↦ ((2 : ℝ) ^ ((k : ℝ) / 2) * √(1 / (2 * Real.pi * vietaLucasAlpha m))) *
          ((Polynomial.Chebyshev.C ℝ m).eval ((2 : ℝ) ^ k * ζ - hatS s) * g ζ)) := by
    ext ζ
    by_cases hζ : ζ ∈ waveletSupport k s
    · rw [Set.indicator_of_mem hζ, vietaLucasWavelet_of_mem hζ,
        normalizedVietaLucas_eq_div_sqrt_alpha]; ring
    · rw [Set.indicator_of_notMem hζ, vietaLucasWavelet_of_notMem hζ, mul_zero]
  rw [hind, integral_indicator (measurableSet_waveletSupport_local k s),
    integral_const_mul] at hm0
  have ha_pos : 0 < vietaLucasAlpha m := vietaLucasAlpha_pos m
  have hc_pos : 0 < (2 : ℝ) ^ ((k : ℝ) / 2) * √(1 / (2 * Real.pi * vietaLucasAlpha m)) := by
    positivity
  exact (mul_eq_zero.mp hm0).resolve_left hc_pos.ne'

private lemma integrable_poly_mul_cell {k s : ℕ} (P : ℝ[X]) (g : Lp ℝ 2 (waveletMeasure k)) :
    Integrable (fun ζ ↦ P.eval ζ * g ζ)
      ((waveletMeasure k).restrict (waveletSupport k s)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 2) P.continuous.continuousOn
  have hg : Integrable g ((waveletMeasure k).restrict (waveletSupport k s)) :=
    ((Lp.memLp g).integrable (by norm_num : (1 : ENNReal) ≤ 2)).integrableOn
  refine (hg.norm.const_mul C).mono'
    (P.continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_of_ae (ae_mem_Ico_waveletMeasure k)] with ζ hζ
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC ζ (Set.Ico_subset_Icc_self hζ)) (norm_nonneg (g ζ))

private lemma integral_affinePow_mul_cell_eq_zero {k s : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) {g : Lp ℝ 2 (waveletMeasure k)}
    (hinner : ∀ m : ℕ, inner ℝ (vietaLucasWaveletLp k s m) g = 0) (r : ℕ) :
    ∫ ζ, ((2 : ℝ) ^ k * ζ - hatS s) ^ r * g ζ
      ∂((waveletMeasure k).restrict (waveletSupport k s)) = 0 := by
  have hfun : (fun ζ ↦ ((2 : ℝ) ^ k * ζ - hatS s) ^ r * g ζ) =
      fun ζ ↦ ∑ j ∈ Finset.range (r / 2 + 1),
        ((if Even r ∧ j = r / 2 then (1 / 2 : ℝ) else 1) * (r.choose j : ℝ)) *
          ((Polynomial.Chebyshev.C ℝ ((r - 2 * j : ℕ) : ℤ)).eval
            ((2 : ℝ) ^ k * ζ - hatS s) * g ζ) := by
    ext ζ
    rw [pow_eq_sum_eval_C, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hlt := Finset.mem_range.mp hj
    rw [show (r : ℤ) - 2 * (j : ℤ) = ((r - 2 * j : ℕ) : ℤ) by omega]
    ring
  rw [hfun, integral_finsetSum]
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul,
      integral_eval_C_cell_eq_zero_of_inner_zero hk hs1 hs2 hinner (r - 2 * j), mul_zero]
  · intro j _
    refine Integrable.const_mul ?_ _
    let Q : ℝ[X] := (Polynomial.Chebyshev.C ℝ ((r - 2 * j : ℕ) : ℤ)).comp
      (Polynomial.C ((2 : ℝ) ^ k) * Polynomial.X - Polynomial.C (hatS s))
    have hQ : (fun ζ ↦ (Polynomial.Chebyshev.C ℝ ((r - 2 * j : ℕ) : ℤ)).eval
        ((2 : ℝ) ^ k * ζ - hatS s) * g ζ) = fun ζ ↦ Q.eval ζ * g ζ := by ext ζ; simp [Q]
    rw [hQ]
    exact integrable_poly_mul_cell Q g

private lemma integral_monomial_mul_cell_eq_zero {k s : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) {g : Lp ℝ 2 (waveletMeasure k)}
    (hinner : ∀ m : ℕ, inner ℝ (vietaLucasWaveletLp k s m) g = 0) (n : ℕ) :
    ∫ ζ, ζ ^ n * g ζ ∂((waveletMeasure k).restrict (waveletSupport k s)) = 0 := by
  let P : ℝ[X] := (Polynomial.C ((2 : ℝ) ^ k)⁻¹ * (Polynomial.X + Polynomial.C (hatS s))) ^ n
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have heval : ∀ ζ : ℝ, P.eval ((2 : ℝ) ^ k * ζ - hatS s) = ζ ^ n := fun ζ ↦ by
    simp only [P, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_X]
    congr 1; field_simp [h2k]; ring
  have hfun : (fun ζ ↦ ζ ^ n * g ζ) =
      fun ζ ↦ ∑ r ∈ Finset.range (P.natDegree + 1),
        P.coeff r * (((2 : ℝ) ^ k * ζ - hatS s) ^ r * g ζ) := by
    ext ζ
    rw [← heval ζ, Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun, integral_finsetSum]
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [integral_const_mul, integral_affinePow_mul_cell_eq_zero hk hs1 hs2 hinner r, mul_zero]
  · intro r _
    refine Integrable.const_mul ?_ _
    let Q : ℝ[X] := (Polynomial.C ((2 : ℝ) ^ k) * Polynomial.X - Polynomial.C (hatS s)) ^ r
    have hQ : (fun ζ ↦ ((2 : ℝ) ^ k * ζ - hatS s) ^ r * g ζ) = fun ζ ↦ Q.eval ζ * g ζ := by
      ext ζ; simp [Q]
    rw [hQ]
    exact integrable_poly_mul_cell Q g

/-- Completeness of the Vieta-Lucas wavelet family for `1 ≤ k`: the orthogonal complement of the
linear span of `{vietaLucasWaveletLp k (s + 1) m}` in `Lp ℝ 2 (waveletMeasure k)` is `⊥`. -/
theorem orthogonal_span_vietaLucasWaveletLp_eq_bot {k : ℕ} (hk : 1 ≤ k) :
    (Submodule.span ℝ
      (Set.range (fun p : Fin (2 ^ (k - 1)) × ℕ ↦
        vietaLucasWaveletLp k (p.1.1 + 1) p.2)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  have hcell : ∀ s ∈ Finset.Icc 1 (2 ^ (k - 1)),
      g =ᵐ[(waveletMeasure k).restrict (waveletSupport k s)] 0 := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    let idx : Fin (2 ^ (k - 1)) := ⟨s - 1, by omega⟩
    have hidx : idx.1 + 1 = s := by dsimp [idx]; omega
    have hinner : ∀ m : ℕ, inner ℝ (vietaLucasWaveletLp k s m) g = 0 := fun m ↦ by
      rw [← hidx]
      exact (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.subset_span ⟨(idx, m), rfl⟩)
    set μs := (waveletMeasure k).restrict (waveletSupport k s)
    have hexp : Integrable (fun x : ℝ ↦ Real.exp (1 * |x|)) μs := by
      refine Integrable.of_bound
        (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
        (Real.exp 2) ?_
      filter_upwards [ae_restrict_of_ae (ae_mem_Ico_waveletMeasure k)] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
      exact Real.exp_le_exp.mpr (abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩)
    exact TauCeti.ae_eq_zero_of_forall_moment_eq_zero_of_exists_integrable_exp (𝕜 := ℝ) (ν := μs)
      ⟨1, one_pos, hexp⟩ ((Lp.memLp g).restrict _)
      (fun n ↦ by simpa using integral_monomial_mul_cell_eq_zero hk hs.1 hs.2 hinner n)
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have hunion : ∀ᵐ ζ ∂(waveletMeasure k).restrict
      (⋃ s ∈ Finset.Icc 1 (2 ^ (k - 1)), waveletSupport k s), g ζ = 0 := by
    rw [ae_iff, Measure.restrict_apply'
      (Finset.measurableSet_biUnion _ fun s _ ↦ measurableSet_waveletSupport_local k s),
      Set.inter_iUnion₂]
    refine nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_eq_zero fun s hs ↦ ?_).le
    have hs_ae := hcell s hs
    rwa [Filter.EventuallyEq, ae_iff,
      Measure.restrict_apply' (measurableSet_waveletSupport_local k s)] at hs_ae
  rw [biUnion_waveletSupport hk] at hunion
  have hrest : (waveletMeasure k).restrict (Set.Ico (0 : ℝ) 2) = waveletMeasure k := by
    rw [waveletMeasure_def, Measure.restrict_restrict measurableSet_Ico, Set.inter_self]
  rwa [hrest] at hunion

/-- Complete orthonormal `HilbertBasis` of `Lp ℝ 2 (waveletMeasure k)` formed by the Vieta-Lucas
wavelets `vietaLucasWaveletLp k (p.1.1 + 1) p.2` for `1 ≤ k`. -/
noncomputable def vietaLucasWaveletHilbertBasis {k : ℕ} (hk : 1 ≤ k) :
    HilbertBasis (Fin (2 ^ (k - 1)) × ℕ) ℝ (Lp ℝ 2 (waveletMeasure k)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_vietaLucasWaveletLp hk)
    (orthogonal_span_vietaLucasWaveletLp_eq_bot hk)

/-- Coercion of `vietaLucasWaveletHilbertBasis hk` to its indexed wavelet basis vectors. -/
@[simp]
theorem coe_vietaLucasWaveletHilbertBasis {k : ℕ} (hk : 1 ≤ k) :
    ⇑(vietaLucasWaveletHilbertBasis hk) =
      fun p : Fin (2 ^ (k - 1)) × ℕ ↦ vietaLucasWaveletLp k (p.1.1 + 1) p.2 :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Coordinates in `vietaLucasWaveletHilbertBasis hk` match `waveletCoeff k (p.1.1 + 1) p.2 f` for
every `f : Lp ℝ 2 (waveletMeasure k)`. -/
@[simp]
theorem repr_vietaLucasWaveletHilbertBasis {k : ℕ} (hk : 1 ≤ k)
    (f : Lp ℝ 2 (waveletMeasure k)) (p : Fin (2 ^ (k - 1)) × ℕ) :
    (vietaLucasWaveletHilbertBasis hk).repr f p = waveletCoeff k (p.1.1 + 1) p.2 f := by
  rw [(vietaLucasWaveletHilbertBasis hk).repr_apply_apply, coe_vietaLucasWaveletHilbertBasis]
  exact inner_vietaLucasWaveletLp_apply hk (Nat.le_add_left 1 _) p.1.2 f

/-- Coordinates of `(hY : MemLp Y 2 (waveletMeasure k)).toLp Y` in
`vietaLucasWaveletHilbertBasis hk` equal `waveletCoeff k (p.1.1 + 1) p.2 Y`. -/
theorem repr_vietaLucasWaveletHilbertBasis_toLp {k : ℕ} (hk : 1 ≤ k) {Y : ℝ → ℝ}
    (hY : MemLp Y 2 (waveletMeasure k)) (p : Fin (2 ^ (k - 1)) × ℕ) :
    (vietaLucasWaveletHilbertBasis hk).repr (hY.toLp Y) p =
      waveletCoeff k (p.1.1 + 1) p.2 Y := by
  rw [repr_vietaLucasWaveletHilbertBasis, waveletCoeff_toLp hk]

/-- Unconditional `L²(waveletMeasure k)` Vieta-Lucas wavelet series expansion over
`Fin (2 ^ (k - 1)) × ℕ` for `1 ≤ k`. -/
theorem hasSum_vietaLucasWaveletLp {k : ℕ} (hk : 1 ≤ k)
    (f : Lp ℝ 2 (waveletMeasure k)) :
    HasSum
      (fun p : Fin (2 ^ (k - 1)) × ℕ ↦
        waveletCoeff k (p.1.1 + 1) p.2 f • vietaLucasWaveletLp k (p.1.1 + 1) p.2) f := by
  simpa only [repr_vietaLucasWaveletHilbertBasis, coe_vietaLucasWaveletHilbertBasis] using
    (vietaLucasWaveletHilbertBasis hk).hasSum_repr f

/-- Unconditional `L²(waveletMeasure k)` Vieta-Lucas wavelet series expansion over `ℕ × ℕ`
(`s ↦ s + 1`, `m ↦ m`) for `1 ≤ k`, since out-of-range cells `s + 1 > 2 ^ (k - 1)` vanish. -/
theorem hasSum_vietaLucasWaveletLp_nat {k : ℕ} (hk : 1 ≤ k)
    (f : Lp ℝ 2 (waveletMeasure k)) :
    HasSum
      (fun p : ℕ × ℕ ↦
        waveletCoeff k (p.1 + 1) p.2 f • vietaLucasWaveletLp k (p.1 + 1) p.2) f := by
  let e : Fin (2 ^ (k - 1)) × ℕ → ℕ × ℕ := fun p ↦ (p.1.1, p.2)
  have he : Function.Injective e := fun p q hpq ↦ by
    rcases p with ⟨⟨s₁, hs₁⟩, m₁⟩; rcases q with ⟨⟨s₂, hs₂⟩, m₂⟩
    simp only [e, Prod.mk.injEq] at hpq
    ext <;> [exact hpq.1; exact hpq.2]
  refine (he.hasSum_iff ?_).mp (hasSum_vietaLucasWaveletLp hk f)
  intro x hx
  have hgt : 2 ^ (k - 1) < x.1 + 1 := by
    by_contra hle; exact hx ⟨(⟨x.1, by omega⟩, x.2), rfl⟩
  rw [vietaLucasWaveletLp_eq_zero_of_gt hk hgt, smul_zero]

/-- Parseval identity for Vieta-Lucas wavelets: for `1 ≤ k`, `‖f‖ ^ 2` equals the sum of squared
wavelet coefficients over `1 ≤ s ≤ 2 ^ (k - 1)` and `m : ℕ`. -/
theorem tsum_sq_waveletCoeff {k : ℕ} (hk : 1 ≤ k) (f : Lp ℝ 2 (waveletMeasure k)) :
    (∑ s ∈ Finset.Icc 1 (2 ^ (k - 1)), ∑' m : ℕ, (waveletCoeff k s m f) ^ 2) = ‖f‖ ^ 2 := by
  have hp := (vietaLucasWaveletHilbertBasis hk).tsum_norm_sq_inner f
  have hsum := (vietaLucasWaveletHilbertBasis hk).summable_norm_sq_inner f
  have hcongr : (fun p : Fin (2 ^ (k - 1)) × ℕ ↦
        ‖inner ℝ (vietaLucasWaveletHilbertBasis hk p) f‖ ^ 2) =
      fun p : Fin (2 ^ (k - 1)) × ℕ ↦ (waveletCoeff k (p.1.1 + 1) p.2 f) ^ 2 := by
    ext p
    rw [← HilbertBasis.repr_apply_apply, repr_vietaLucasWaveletHilbertBasis, Real.norm_eq_abs,
      sq_abs]
  rw [hcongr] at hp hsum
  rw [← hp, hsum.tsum_prod, tsum_fintype,
    Fin.sum_univ_eq_sum_range (fun s ↦ ∑' b : ℕ, (waveletCoeff k (s + 1) b f) ^ 2),
    ← image_add_one_range, Finset.sum_image (fun a _ b _ h ↦ by omega)]

private lemma summable_sq_waveletCoeff_shift {k s : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) (M : ℕ) (f : Lp ℝ 2 (waveletMeasure k)) :
    Summable (fun j : ℕ ↦ (waveletCoeff k s (M + j) f) ^ 2) := by
  have hsum_all := (vietaLucasWaveletHilbertBasis hk).summable_norm_sq_inner f
  let idx : Fin (2 ^ (k - 1)) := ⟨s - 1, by omega⟩
  have hidx : idx.1 + 1 = s := by dsimp [idx]; omega
  have hfactor := hsum_all.prod_factor idx
  have hcongr : (fun m : ℕ ↦ ‖inner ℝ (vietaLucasWaveletHilbertBasis hk (idx, m)) f‖ ^ 2) =
      fun m : ℕ ↦ (waveletCoeff k s m f) ^ 2 := by
    ext m
    rw [← HilbertBasis.repr_apply_apply, repr_vietaLucasWaveletHilbertBasis, hidx,
      Real.norm_eq_abs, sq_abs]
  rw [hcongr] at hfactor
  exact ((summable_nat_add_iff M).mpr hfactor).congr fun j ↦ by rw [add_comm]

/-- Truncated Vieta-Lucas wavelet series of order `(k, M)` bundled in
`Lp ℝ 2 (waveletMeasure k)`. -/
noncomputable def truncatedWaveletSeriesLp (k M : ℕ) (Y : ℝ → ℝ) : Lp ℝ 2 (waveletMeasure k) :=
  ∑ s ∈ Finset.Icc 1 (2 ^ (k - 1)),
    ∑ m ∈ Finset.range M, waveletCoeff k s m Y • vietaLucasWaveletLp k s m

/-- Definitional unfolding of `truncatedWaveletSeriesLp`. -/
theorem truncatedWaveletSeriesLp_def (k M : ℕ) (Y : ℝ → ℝ) :
    truncatedWaveletSeriesLp k M Y =
      ∑ s ∈ Finset.Icc 1 (2 ^ (k - 1)),
        ∑ m ∈ Finset.range M, waveletCoeff k s m Y • vietaLucasWaveletLp k s m :=
  rfl

private lemma coeFn_sum_ae {ι : Type*} (k : ℕ) (s : Finset ι)
    (F : ι → Lp ℝ 2 (waveletMeasure k)) (G : ι → ℝ → ℝ)
    (hFG : ∀ i ∈ s, ⇑(F i) =ᵐ[waveletMeasure k] G i) :
    ⇑(∑ i ∈ s, F i) =ᵐ[waveletMeasure k] fun ζ ↦ ∑ i ∈ s, G i ζ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 (waveletMeasure k)] with ζ hζ
    simpa using hζ
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s', F i), hFG a (Finset.mem_insert_self a s'),
      ih (fun i hi ↦ hFG i (Finset.mem_insert_of_mem hi))] with ζ hadd ha_eq hs_eq
    rw [hadd, Pi.add_apply, ha_eq, hs_eq, Finset.sum_insert ha]

/-- Almost-everywhere coercion of `truncatedWaveletSeriesLp k M Y` to
`truncatedWaveletSeries k M Y` under `waveletMeasure k`. -/
theorem coeFn_truncatedWaveletSeriesLp (k M : ℕ) (Y : ℝ → ℝ) :
    ⇑(truncatedWaveletSeriesLp k M Y) =ᵐ[waveletMeasure k] truncatedWaveletSeries k M Y := by
  rw [truncatedWaveletSeriesLp_def]
  refine (coeFn_sum_ae k _ _
    (fun s ζ ↦ ∑ m ∈ Finset.range M, waveletCoeff k s m Y * vietaLucasWavelet k s m ζ) ?_).trans
    (ae_of_all _ fun ζ ↦ (truncatedWaveletSeries_def k M Y ζ).symm)
  intro s _
  refine coeFn_sum_ae k _ _ _ fun m _ ↦ ?_
  filter_upwards [Lp.coeFn_smul (waveletCoeff k s m Y) (vietaLucasWaveletLp k s m),
    coeFn_vietaLucasWaveletLp k s m] with ζ hsmul hcoe
  rw [hsmul, Pi.smul_apply, hcoe, smul_eq_mul]

private lemma truncatedWaveletSeriesLp_toLp {k : ℕ} (hk : 1 ≤ k) (M : ℕ) {Y : ℝ → ℝ}
    (hY : MemLp Y 2 (waveletMeasure k)) :
    truncatedWaveletSeriesLp k M (hY.toLp Y) = truncatedWaveletSeriesLp k M Y := by
  rw [truncatedWaveletSeriesLp_def, truncatedWaveletSeriesLp_def]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [waveletCoeff_toLp hk]

private lemma truncatedWaveletSeriesLp_eq_sum_prod (k M : ℕ) (Y : ℝ → ℝ) :
    truncatedWaveletSeriesLp k M Y =
      ∑ p ∈ (Finset.univ : Finset (Fin (2 ^ (k - 1)))) ×ˢ Finset.range M,
        waveletCoeff k (p.1.1 + 1) p.2 Y • vietaLucasWaveletLp k (p.1.1 + 1) p.2 := by
  rw [Finset.sum_product,
    Fin.sum_univ_eq_sum_range (fun s ↦ ∑ m ∈ Finset.range M,
      waveletCoeff k (s + 1) m Y • vietaLucasWaveletLp k (s + 1) m),
    truncatedWaveletSeriesLp_def, ← image_add_one_range,
    Finset.sum_image (fun a _ b _ h ↦ by omega)]

/-- For `1 ≤ k`, the truncated series `truncatedWaveletSeriesLp k M f` converges in
`Lp ℝ 2 (waveletMeasure k)` to `f` as `M → ∞`. -/
theorem tendsto_truncatedWaveletSeriesLp {k : ℕ} (hk : 1 ≤ k)
    (f : Lp ℝ 2 (waveletMeasure k)) :
    Filter.Tendsto (fun M ↦ truncatedWaveletSeriesLp k M f) Filter.atTop (nhds f) := by
  have hcofinal : Filter.Tendsto
      (fun M : ℕ ↦ (Finset.univ : Finset (Fin (2 ^ (k - 1)))) ×ˢ Finset.range M)
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    refine fun A ↦ ⟨A.sup Prod.snd + 1, fun M hM p hp ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := Prod.snd) hp) (by omega))⟩⟩
  exact ((hasSum_vietaLucasWaveletLp hk f).comp hcofinal).congr
    fun M ↦ (truncatedWaveletSeriesLp_eq_sum_prod k M f).symm

/-- Exact Parseval `L²` remainder identity for `1 ≤ k`:
`‖f - truncatedWaveletSeriesLp k M f‖ ^ 2` equals the sum of squared tail wavelet coefficients
`∑_{s=1}^{2^(k-1)} ∑'_{j=0}^∞ (waveletCoeff k s (M + j) f) ^ 2`. -/
theorem norm_sq_sub_truncatedWaveletSeriesLp {k : ℕ} (hk : 1 ≤ k) (M : ℕ)
    (f : Lp ℝ 2 (waveletMeasure k)) :
    ‖f - truncatedWaveletSeriesLp k M f‖ ^ 2 =
      ∑ s ∈ Finset.Icc 1 (2 ^ (k - 1)), ∑' j : ℕ, (waveletCoeff k s (M + j) f) ^ 2 := by
  set b := vietaLucasWaveletHilbertBasis hk
  set g := f - truncatedWaveletSeriesLp k M f
  set S : Finset (Fin (2 ^ (k - 1)) × ℕ) := Finset.univ ×ˢ Finset.range M
  have hinner_g : ∀ p : Fin (2 ^ (k - 1)) × ℕ,
      inner ℝ (b p) g = if p.2 < M then 0 else waveletCoeff k (p.1.1 + 1) p.2 f := by
    intro p
    have hg_def : g = f - ∑ q ∈ S, waveletCoeff k (q.1.1 + 1) q.2 f • b q := by
      simp only [g, S, b, coe_vietaLucasWaveletHilbertBasis, truncatedWaveletSeriesLp_eq_sum_prod]
    rw [hg_def, inner_sub_right, inner_sum]
    have hterm : ∀ q ∈ S, inner ℝ (b p) (waveletCoeff k (q.1.1 + 1) q.2 f • b q) =
        if q = p then waveletCoeff k (q.1.1 + 1) q.2 f else 0 := fun q _ ↦ by
      rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal p q]
      by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp, Ne.symm hqp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      ← HilbertBasis.repr_apply_apply, repr_vietaLucasWaveletHilbertBasis]
    have hmem : p ∈ S ↔ p.2 < M := by simp [S]
    simp only [hmem]; split_ifs <;> ring
  have hp := b.tsum_norm_sq_inner g
  have hsum := b.summable_norm_sq_inner g
  have hcongr : (fun p : Fin (2 ^ (k - 1)) × ℕ ↦ ‖inner ℝ (b p) g‖ ^ 2) =
      fun p : Fin (2 ^ (k - 1)) × ℕ ↦
        if p.2 < M then 0 else (waveletCoeff k (p.1.1 + 1) p.2 f) ^ 2 := by
    ext p; rw [hinner_g p, Real.norm_eq_abs, sq_abs]; split_ifs <;> simp
  rw [hcongr] at hp hsum
  rw [← hp, hsum.tsum_prod, tsum_fintype]
  have htail : ∀ s : Fin (2 ^ (k - 1)),
      (∑' m : ℕ, if m < M then (0 : ℝ) else (waveletCoeff k (s.1 + 1) m f) ^ 2) =
        ∑' j : ℕ, (waveletCoeff k (s.1 + 1) (M + j) f) ^ 2 := fun s ↦ by
    rw [← (hsum.prod_factor s).sum_add_tsum_nat_add M,
      Finset.sum_eq_zero fun i hi ↦ ite_eq_left (Finset.mem_range.mp hi), zero_add]
    exact tsum_congr fun j ↦ by rw [ite_eq_right (by omega), add_comm j M]
  simp_rw [htail]
  rw [Fin.sum_univ_eq_sum_range (fun s ↦ ∑' j : ℕ, (waveletCoeff k (s + 1) (M + j) f) ^ 2),
    ← image_add_one_range, Finset.sum_image (fun a _ b _ h ↦ by omega)]

end HilbertBasisAndL2Convergence

section DecayAndUniformConvergence

open MeasureTheory

private lemma sqrt_one_div_pi_mul_pi : √(1 / Real.pi) * Real.pi = √Real.pi := by
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  field_simp [hpi]
  exact (Real.sq_sqrt Real.pi_pos.le).symm

private lemma waveletCoeff_eq_integral_cos_normalized {k s m : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) (Y : ℝ → ℝ) :
    waveletCoeff k s m Y =
      (2 : ℝ) ^ (-(k : ℝ) / 2) *
        ∫ δ in (0 : ℝ)..Real.pi,
          Y (dyadicCosPoint k s δ) * normalizedVietaLucas m (2 * Real.cos δ) := by
  have hsub : waveletSupport k s ⊆ Set.Ico (0 : ℝ) 2 := waveletSupport_subset_Ico hk hs1 hs2
  have hzero : ∀ ζ, ζ ∉ waveletSupport k s →
      Y ζ * vietaLucasWavelet k s m ζ * waveletCellWeight k s ζ = 0 :=
    fun ζ hζ ↦ by rw [vietaLucasWavelet_of_notMem hζ, mul_zero, zero_mul]
  have hrest : waveletCoeff k s m Y =
      ∫ ζ in (waveletLeft k s)..(waveletRight k s),
        Y ζ * vietaLucasWavelet k s m ζ * waveletCellWeight k s ζ := by
    rw [waveletCoeff_def, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      ← integral_Ico_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun ζ hζ ↦ hzero ζ fun hm ↦ hζ (hsub hm)),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      waveletSupport_def, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (waveletLeft_lt_waveletRight k s).le]
  have hlt := (waveletLeft_lt_waveletRight k s).le
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have hcongr : ∫ ζ in (waveletLeft k s)..(waveletRight k s),
        Y ζ * vietaLucasWavelet k s m ζ * waveletCellWeight k s ζ =
      ∫ ζ in (waveletLeft k s)..(waveletRight k s),
        (2 : ℝ) ^ ((k : ℝ) / 2) *
          (Y ((((2 : ℝ) ^ k * ζ - hatS s) + hatS s) / (2 : ℝ) ^ k) *
            normalizedVietaLucas m ((2 : ℝ) ^ k * ζ - hatS s) *
            vietaLucasWeight ((2 : ℝ) ^ k * ζ - hatS s)) := by
    rw [intervalIntegral.integral_of_le hlt, intervalIntegral.integral_of_le hlt,
      ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ico fun ζ hζ ↦ ?_
    have hmem : ζ ∈ waveletSupport k s := by rwa [waveletSupport_def]
    rw [vietaLucasWavelet_of_mem hmem, waveletCellWeight_def,
      show (((2 : ℝ) ^ k * ζ - hatS s) + hatS s) / (2 : ℝ) ^ k = ζ by field_simp [h2k]; ring]
    ring
  have hleft : (2 : ℝ) ^ k * waveletLeft k s - hatS s = -2 := by
    rw [waveletLeft_def]; field_simp [h2k]; ring
  have hright : (2 : ℝ) ^ k * waveletRight k s - hatS s = 2 := by
    rw [waveletRight_def]; field_simp [h2k]; ring
  rw [hrest, hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_sub
      (fun u ↦ Y ((u + hatS s) / (2 : ℝ) ^ k) * normalizedVietaLucas m u *
        vietaLucasWeight u) h2k (hatS s),
    hleft, hright, smul_eq_mul, ← mul_assoc]
  have hpref : (2 : ℝ) ^ ((k : ℝ) / 2) * ((2 : ℝ) ^ k)⁻¹ = (2 : ℝ) ^ (-(k : ℝ) / 2) := by
    rw [← Real.rpow_natCast 2 k, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring_nf
  rw [hpref]
  congr 1
  have hscale :
      (fun u ↦ Y ((u + hatS s) / (2 : ℝ) ^ k) * normalizedVietaLucas m u *
          vietaLucasWeight u) =
        fun u ↦ (1 / 2 : ℝ) *
          ((fun x ↦ Y ((2 * x + hatS s) / (2 : ℝ) ^ k) * normalizedVietaLucas m (2 * x) *
              √(1 - x ^ 2)⁻¹) ((1 / 2 : ℝ) * u)) := by
    ext u; dsimp only
    rw [vietaLucasWeight_def,
      show 4 - u ^ 2 = (4 : ℝ) * (1 - ((1 / 2 : ℝ) * u) ^ 2) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      one_div, mul_inv, Real.sqrt_inv, show 2 * ((1 / 2 : ℝ) * u) = u by ring]
    ring
  rw [hscale, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left
      (fun x ↦ Y ((2 * x + hatS s) / (2 : ℝ) ^ k) * normalizedVietaLucas m (2 * x) *
        √(1 - x ^ 2)⁻¹) (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  simp only [show (1 / 2 : ℝ) * (-2) = -1 by norm_num, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    smul_eq_mul, ← mul_assoc, show (1 / 2 : ℝ) * ((1 / 2 : ℝ)⁻¹) = 1 by norm_num, one_mul,
    ← Polynomial.Chebyshev.integral_measureT,
    Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
  exact intervalIntegral.integral_congr fun δ _ ↦ by rw [dyadicCosPoint_def, hatS_def]

/-- Cosine integral representation of `waveletCoeff k s m Y` for `1 ≤ k`, `1 ≤ s ≤ 2 ^ (k - 1)`,
and `1 ≤ m`. -/
theorem waveletCoeff_eq_cos_integral {k s m : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) (hm : 1 ≤ m) (Y : ℝ → ℝ) :
    waveletCoeff k s m Y =
      (2 : ℝ) ^ ((-(k : ℝ) + 1) / 2) * √(1 / Real.pi) *
        ∫ δ in (0 : ℝ)..Real.pi, Y (dyadicCosPoint k s δ) * Real.cos ((m : ℝ) * δ) := by
  rw [waveletCoeff_eq_integral_cos_normalized hk hs1 hs2 Y]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨n, rfl⟩
  have hcos :
      (fun δ ↦ Y (dyadicCosPoint k s δ) * normalizedVietaLucas (n + 1) (2 * Real.cos δ)) =
        fun δ ↦ (2 / √(2 * Real.pi)) *
          (Y (dyadicCosPoint k s δ) * Real.cos (((n + 1 : ℕ) : ℝ) * δ)) := by
    ext δ; rw [normalizedVietaLucas_succ]
    have hC := Polynomial.Chebyshev.C_two_mul_real_cos (θ := δ) (n := (n + 1 : ℕ))
    push_cast at hC ⊢; rw [hC]; ring
  rw [hcos, intervalIntegral.integral_const_mul, ← mul_assoc]
  congr 1
  have hsqrt : 2 / √(2 * Real.pi) = (2 : ℝ) ^ (1 / 2 : ℝ) * √(1 / Real.pi) := by
    have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),
      Real.sqrt_one, ← Real.sqrt_eq_rpow]
    field_simp [hpi, h2]; rw [Real.sq_sqrt (by norm_num)]
  rw [hsqrt, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring_nf

/-- Degree-zero cosine integral representation of `waveletCoeff k s 0 Y` for `1 ≤ k` and
`1 ≤ s ≤ 2 ^ (k - 1)`. -/
theorem waveletCoeff_zero_eq_cos_integral {k s : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) (Y : ℝ → ℝ) :
    waveletCoeff k s 0 Y =
      (2 : ℝ) ^ (-(k : ℝ) / 2) * √(1 / Real.pi) *
        ∫ δ in (0 : ℝ)..Real.pi, Y (dyadicCosPoint k s δ) := by
  rw [waveletCoeff_eq_integral_cos_normalized hk hs1 hs2 Y]
  have h0 : (fun δ ↦ Y (dyadicCosPoint k s δ) * normalizedVietaLucas 0 (2 * Real.cos δ)) =
      fun δ ↦ √(1 / Real.pi) * Y (dyadicCosPoint k s δ) := by
    ext δ; rw [normalizedVietaLucas_zero, Real.sqrt_div (by norm_num), Real.sqrt_one, mul_comm]
  rw [h0, intervalIntegral.integral_const_mul, ← mul_assoc]

private lemma s_rpow_le_two_rpow {k s : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) {α : ℝ} (hα : 0 ≤ α) :
    (s : ℝ) ^ α ≤ (2 : ℝ) ^ (α * ((k : ℝ) - 1)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hs_le : (s : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) - 1) := by
    have hcast : (s : ℝ) ≤ ((2 ^ (k - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hs2
    rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_sub hk, Nat.cast_one] at hcast
  calc
    (s : ℝ) ^ α ≤ ((2 : ℝ) ^ ((k : ℝ) - 1)) ^ α := Real.rpow_le_rpow hs_pos.le hs_le hα
    _ = (2 : ℝ) ^ (α * ((k : ℝ) - 1)) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]

/-- First-derivative decay bound for `waveletCoeff k s 1 Y` in terms of `2 ^ ((-3k + 3) / 2)` when
`Y` is `C²` on `[0, 2]` with `|derivWithin Y (Set.Icc 0 2) ζ| ≤ M₁`. -/
theorem abs_waveletCoeff_one_le {k s : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) {Y : ℝ → ℝ} {M₁ : ℝ}
    (hY : ContDiffOn ℝ 2 Y (Set.Icc 0 2))
    (hM₁ : ∀ ζ ∈ Set.Icc 0 2, |derivWithin Y (Set.Icc 0 2) ζ| ≤ M₁) :
    |waveletCoeff k s 1 Y| ≤ M₁ * √Real.pi * (2 : ℝ) ^ ((-(3 * (k : ℝ)) + 3) / 2) := by
  rw [waveletCoeff_eq_cos_integral hk hs1 hs2 (le_refl 1) Y, Nat.cast_one]
  simp only [one_mul]
  have hpref_pos : 0 < (2 : ℝ) ^ ((-(k : ℝ) + 1) / 2) * √(1 / Real.pi) := by positivity
  rw [abs_mul, abs_of_pos hpref_pos]
  refine (mul_le_mul_of_nonneg_left
    (abs_integral_dyadicCosPoint_mul_cos_one_le hk hs1 hs2 hY hM₁) hpref_pos.le).trans_eq ?_
  have hpow : (2 : ℝ) ^ ((-(k : ℝ) + 1) / 2) * 2 / (2 : ℝ) ^ k =
      (2 : ℝ) ^ ((-(3 * (k : ℝ)) + 3) / 2) := by
    rw [← Real.rpow_natCast 2 k,
      show (2 : ℝ) ^ ((-(k : ℝ) + 1) / 2) * 2 / (2 : ℝ) ^ (k : ℝ) =
        (2 : ℝ) ^ ((-(k : ℝ) + 1) / 2) * (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) by
        rw [Real.rpow_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv],
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  calc
    (2 : ℝ) ^ ((-(k : ℝ) + 1) / 2) * √(1 / Real.pi) * (2 * M₁ * Real.pi / (2 : ℝ) ^ k)
      = M₁ * (√(1 / Real.pi) * Real.pi) *
          ((2 : ℝ) ^ ((-(k : ℝ) + 1) / 2) * 2 / (2 : ℝ) ^ k) := by ring
    _ = M₁ * √Real.pi * (2 : ℝ) ^ ((-(3 * (k : ℝ)) + 3) / 2) := by
          rw [sqrt_one_div_pi_mul_pi, hpow]

/-- Translation-index form of the `m = 1` wavelet coefficient bound:
`|waveletCoeff k s 1 Y| ≤ M₁ * √π / s ^ (3 / 2)` for `1 ≤ k` and `1 ≤ s ≤ 2 ^ (k - 1)`. -/
theorem abs_waveletCoeff_one_le_rpow_s {k s : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) {Y : ℝ → ℝ} {M₁ : ℝ}
    (hY : ContDiffOn ℝ 2 Y (Set.Icc 0 2))
    (hM₁ : ∀ ζ ∈ Set.Icc 0 2, |derivWithin Y (Set.Icc 0 2) ζ| ≤ M₁) :
    |waveletCoeff k s 1 Y| ≤ M₁ * √Real.pi / (s : ℝ) ^ (3 / 2 : ℝ) := by
  refine (abs_waveletCoeff_one_le hk hs1 hs2 hY hM₁).trans ?_
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0 ⟨le_rfl, by norm_num⟩)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hrpow := s_rpow_le_two_rpow hk hs1 hs2 (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [show (-(3 * (k : ℝ)) + 3) / 2 = -((3 / 2 : ℝ) * ((k : ℝ) - 1)) by ring,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hrpow

/-- Second-derivative decay bound for `waveletCoeff k s m Y` (`2 ≤ m`) in terms of
`2 ^ ((-5k + 5) / 2) / (m ^ 2 - 1)` when `Y` is `C²` on `[0, 2]` with bounded second derivative. -/
theorem abs_waveletCoeff_le_pow {k s m : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) (hm : 2 ≤ m) {Y : ℝ → ℝ} {H : ℝ}
    (hY : ContDiffOn ℝ 2 Y (Set.Icc 0 2))
    (hH : ∀ ζ ∈ Set.Icc 0 2, |iteratedDerivWithin 2 Y (Set.Icc 0 2) ζ| ≤ H) :
    |waveletCoeff k s m Y| ≤
      H * √Real.pi * (2 : ℝ) ^ ((-(5 * (k : ℝ)) + 5) / 2) / ((m : ℝ) ^ 2 - 1) := by
  rw [waveletCoeff_eq_cos_integral hk hs1 hs2 (by omega : 1 ≤ m) Y]
  have hpref_pos : 0 < (2 : ℝ) ^ ((-(k : ℝ) + 1) / 2) * √(1 / Real.pi) := by positivity
  rw [abs_mul, abs_of_pos hpref_pos]
  refine (mul_le_mul_of_nonneg_left
    (abs_integral_dyadicCosPoint_mul_cos_le hk hs1 hs2 hm hY hH) hpref_pos.le).trans_eq ?_
  have hpow : (2 : ℝ) ^ ((-(k : ℝ) + 1) / 2) * 4 / (2 : ℝ) ^ (2 * k) =
      (2 : ℝ) ^ ((-(5 * (k : ℝ)) + 5) / 2) := by
    rw [← Real.rpow_natCast 2 (2 * k), Nat.cast_mul, Nat.cast_ofNat,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  calc
    (2 : ℝ) ^ ((-(k : ℝ) + 1) / 2) * √(1 / Real.pi) *
        (4 * H * Real.pi / ((2 : ℝ) ^ (2 * k) * ((m : ℝ) ^ 2 - 1)))
      = (H * (√(1 / Real.pi) * Real.pi) *
          ((2 : ℝ) ^ ((-(k : ℝ) + 1) / 2) * 4 / (2 : ℝ) ^ (2 * k))) / ((m : ℝ) ^ 2 - 1) := by
        rw [div_mul_eq_div_div]; ring
    _ = H * √Real.pi * (2 : ℝ) ^ ((-(5 * (k : ℝ)) + 5) / 2) / ((m : ℝ) ^ 2 - 1) := by
        rw [sqrt_one_div_pi_mul_pi, hpow]

/-- Translation-index form of the `2 ≤ m` wavelet coefficient decay bound:
`|waveletCoeff k s m Y| ≤ H * √π / (s ^ (5 / 2) * (m ^ 2 - 1))`. -/
theorem abs_waveletCoeff_le_rpow_s {k s m : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) (hm : 2 ≤ m) {Y : ℝ → ℝ} {H : ℝ}
    (hY : ContDiffOn ℝ 2 Y (Set.Icc 0 2))
    (hH : ∀ ζ ∈ Set.Icc 0 2, |iteratedDerivWithin 2 Y (Set.Icc 0 2) ζ| ≤ H) :
    |waveletCoeff k s m Y| ≤
      H * √Real.pi / ((s : ℝ) ^ (5 / 2 : ℝ) * ((m : ℝ) ^ 2 - 1)) := by
  refine (abs_waveletCoeff_le_pow hk hs1 hs2 hm hY hH).trans ?_
  have hH_nn : 0 ≤ H := (abs_nonneg _).trans (hH 0 ⟨le_rfl, by norm_num⟩)
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : 0 < (m : ℝ) ^ 2 - 1 := by nlinarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hrpow := s_rpow_le_two_rpow hk hs1 hs2 (by norm_num : (0 : ℝ) ≤ 5 / 2)
  rw [show (-(5 * (k : ℝ)) + 5) / 2 = -((5 / 2 : ℝ) * ((k : ℝ) - 1)) by ring,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv (H * √Real.pi), div_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right hrpow hm_pos.le)

private lemma summable_abs_waveletCoeff {k s : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) {Y : ℝ → ℝ} {H : ℝ}
    (hY : ContDiffOn ℝ 2 Y (Set.Icc 0 2))
    (hH : ∀ ζ ∈ Set.Icc 0 2, |iteratedDerivWithin 2 Y (Set.Icc 0 2) ζ| ≤ H) :
    Summable (fun m : ℕ ↦ |waveletCoeff k s m Y|) := by
  rw [← summable_nat_add_iff 2]
  have hH_nn : 0 ≤ H := (abs_nonneg _).trans (hH 0 ⟨le_rfl, by norm_num⟩)
  set C := H * √Real.pi * (2 : ℝ) ^ ((-(5 * (k : ℝ)) + 5) / 2)
  have hp : Summable (fun j : ℕ ↦ C * (1 / ((j + 1 : ℕ) : ℝ) ^ 2)) := by
    have h2 := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))
    exact (((summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).mpr h2).congr
      fun j ↦ by simp).mul_left C
  refine hp.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun j ↦ ?_
  refine (abs_waveletCoeff_le_pow hk hs1 hs2 (by omega : 2 ≤ j + 2) hY hH).trans ?_
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
  have hden : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ ((j + 2 : ℕ) : ℝ) ^ 2 - 1 := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (pow_pos hj1_pos 2) hden)
    (by positivity)

private noncomputable def cellWaveletTerm (k s m : ℕ) (Y : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  waveletCoeff k s m Y *
    ((2 : ℝ) ^ ((k : ℝ) / 2) * normalizedVietaLucas m ((2 : ℝ) ^ k * ζ - hatS s))

private noncomputable def cellWaveletLimit (k s : ℕ) (Y : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  ∑' m : ℕ, cellWaveletTerm k s m Y ζ

private noncomputable def globalWaveletLimit (k : ℕ) (Y : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 (2 ^ (k - 1)),
    Set.indicator (waveletSupport k s) (cellWaveletLimit k s Y) ζ

private lemma continuous_cellWaveletTerm (k s m : ℕ) (Y : ℝ → ℝ) :
    Continuous (cellWaveletTerm k s m Y) := by
  unfold cellWaveletTerm
  refine continuous_const.mul (continuous_const.mul ?_)
  cases m with
  | zero => simp only [normalizedVietaLucas_zero]; exact continuous_const
  | succ n =>
    simp only [normalizedVietaLucas_succ]
    exact continuous_const.mul ((Polynomial.Chebyshev.C ℝ (n + 1)).continuous.comp
      ((continuous_const.mul continuous_id).sub continuous_const))

private lemma continuous_sum_cellWaveletTerm (k s M : ℕ) (Y : ℝ → ℝ) :
    Continuous (fun ζ ↦ ∑ m ∈ Finset.range M, cellWaveletTerm k s m Y ζ) := by
  induction M with
  | zero => simpa using continuous_const
  | succ n ih => simp_rw [Finset.sum_range_succ]; exact ih.add (continuous_cellWaveletTerm k s n Y)

private lemma tendstoUniformlyOn_cellWaveletTerm {k s : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) {Y : ℝ → ℝ} {H : ℝ}
    (hY : ContDiffOn ℝ 2 Y (Set.Icc 0 2))
    (hH : ∀ ζ ∈ Set.Icc 0 2, |iteratedDerivWithin 2 Y (Set.Icc 0 2) ζ| ≤ H) :
    TendstoUniformlyOn
      (fun M ζ ↦ ∑ m ∈ Finset.range M, cellWaveletTerm k s m Y ζ)
      (cellWaveletLimit k s Y) Filter.atTop
      (Set.Icc (waveletLeft k s) (waveletRight k s)) := by
  set B := (2 : ℝ) ^ (((k : ℝ) + 1) / 2) / √Real.pi
  refine tendstoUniformlyOn_tsum_nat
    ((summable_abs_waveletCoeff hk hs1 hs2 hY hH).mul_right B) fun m ζ hζ ↦ ?_
  rw [Set.mem_Icc, waveletLeft_def, waveletRight_def] at hζ
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hu : (2 : ℝ) ^ k * ζ - hatS s ∈ Set.Icc (-2 : ℝ) 2 :=
    ⟨by linarith [(div_le_iff₀' h2k_pos).mp hζ.1], by linarith [(le_div_iff₀' h2k_pos).mp hζ.2]⟩
  have h2k_half_pos : (0 : ℝ) < (2 : ℝ) ^ ((k : ℝ) / 2) := by positivity
  rw [Real.norm_eq_abs, cellWaveletTerm, abs_mul, abs_mul, abs_of_pos h2k_half_pos]
  have hB : (2 : ℝ) ^ ((k : ℝ) / 2) * √(2 / Real.pi) = B := by
    dsimp [B]
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow (2 : ℝ),
      ← mul_div_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring_nf
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (abs_normalizedVietaLucas_le m hu) h2k_half_pos.le)
    (abs_nonneg _)).trans_eq (by rw [hB])

private lemma continuousOn_cellWaveletLimit {k s : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) {Y : ℝ → ℝ} {H : ℝ}
    (hY : ContDiffOn ℝ 2 Y (Set.Icc 0 2))
    (hH : ∀ ζ ∈ Set.Icc 0 2, |iteratedDerivWithin 2 Y (Set.Icc 0 2) ζ| ≤ H) :
    ContinuousOn (cellWaveletLimit k s Y) (Set.Icc (waveletLeft k s) (waveletRight k s)) :=
  (tendstoUniformlyOn_cellWaveletTerm hk hs1 hs2 hY hH).continuousOn
    (Filter.Eventually.of_forall fun M ↦
      (continuous_sum_cellWaveletTerm k s M Y).continuousOn).frequently

private lemma truncatedWaveletSeries_eq_cell_on_support {k s M : ℕ} (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) (Y : ℝ → ℝ) {ζ : ℝ} (hζ : ζ ∈ waveletSupport k s) :
    truncatedWaveletSeries k M Y ζ = ∑ m ∈ Finset.range M, cellWaveletTerm k s m Y ζ := by
  rw [truncatedWaveletSeries_def, Finset.sum_eq_single s]
  · exact Finset.sum_congr rfl fun m _ ↦ by rw [vietaLucasWavelet_of_mem hζ, cellWaveletTerm]
  · intro s' _ hs'
    exact Finset.sum_eq_zero fun m _ ↦ by
      rw [vietaLucasWavelet_of_notMem ((disjoint_waveletSupport hs'.symm).notMem_of_mem_left hζ),
        mul_zero]
  · exact fun hs_not ↦ absurd (Finset.mem_Icc.mpr ⟨hs1, hs2⟩) hs_not

private lemma globalWaveletLimit_eq_cell_on_support {k s : ℕ} (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) (Y : ℝ → ℝ) {ζ : ℝ} (hζ : ζ ∈ waveletSupport k s) :
    globalWaveletLimit k Y ζ = cellWaveletLimit k s Y ζ := by
  rw [globalWaveletLimit, Finset.sum_eq_single s]
  · exact Set.indicator_of_mem hζ _
  · exact fun s' _ hs' ↦
      Set.indicator_of_notMem ((disjoint_waveletSupport hs'.symm).notMem_of_mem_left hζ) _
  · exact fun hs_not ↦ absurd (Finset.mem_Icc.mpr ⟨hs1, hs2⟩) hs_not

private lemma tendstoUniformlyOn_globalWaveletLimit {k : ℕ} (hk : 1 ≤ k) {Y : ℝ → ℝ} {H : ℝ}
    (hY : ContDiffOn ℝ 2 Y (Set.Icc 0 2))
    (hH : ∀ ζ ∈ Set.Icc 0 2, |iteratedDerivWithin 2 Y (Set.Icc 0 2) ζ| ≤ H) :
    TendstoUniformlyOn (fun M ↦ truncatedWaveletSeries k M Y) (globalWaveletLimit k Y)
      Filter.atTop (Set.Ico (0 : ℝ) 2) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hcells : ∀ s ∈ Finset.Icc 1 (2 ^ (k - 1)),
      ∀ᶠ M in Filter.atTop, ∀ ζ ∈ waveletSupport k s,
        dist (cellWaveletLimit k s Y ζ)
          (∑ m ∈ Finset.range M, cellWaveletTerm k s m Y ζ) < ε := fun s hs ↦ by
    have hs' := Finset.mem_Icc.mp hs
    have hsub : waveletSupport k s ⊆ Set.Icc (waveletLeft k s) (waveletRight k s) := by
      rw [waveletSupport_def]; exact Set.Ico_subset_Icc_self
    exact Metric.tendstoUniformlyOn_iff.mp
      ((tendstoUniformlyOn_cellWaveletTerm hk hs'.1 hs'.2 hY hH).mono hsub) ε hε
  rw [← Filter.eventually_all_finset] at hcells
  filter_upwards [hcells] with M hM ζ hζ
  rw [← biUnion_waveletSupport hk, Set.mem_iUnion₂] at hζ
  rcases hζ with ⟨s, hs, hζs⟩
  have hs' := Finset.mem_Icc.mp hs
  rw [truncatedWaveletSeries_eq_cell_on_support hs'.1 hs'.2 Y hζs,
    globalWaveletLimit_eq_cell_on_support hs'.1 hs'.2 Y hζs]
  exact hM s hs ζ hζs

private lemma memLp_globalWaveletLimit {k : ℕ} (hk : 1 ≤ k) {Y : ℝ → ℝ} {H : ℝ}
    (hY : ContDiffOn ℝ 2 Y (Set.Icc 0 2))
    (hH : ∀ ζ ∈ Set.Icc 0 2, |iteratedDerivWithin 2 Y (Set.Icc 0 2) ζ| ≤ H) :
    MemLp (globalWaveletLimit k Y) 2 (waveletMeasure k) := by
  have hunif := tendstoUniformlyOn_globalWaveletLimit hk hY hH
  have hae_meas : AEStronglyMeasurable (globalWaveletLimit k Y) (waveletMeasure k) :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun M ↦ (Lp.aestronglyMeasurable _).congr (coeFn_truncatedWaveletSeriesLp k M Y))
      ((ae_mem_Ico_waveletMeasure k).mono fun _ hζ ↦ hunif.tendsto_at hζ)
  obtain ⟨M₀, hM₀⟩ := Filter.Eventually.exists (Metric.tendstoUniformlyOn_iff.mp hunif 1 one_pos)
  set B := (2 : ℝ) ^ (((k : ℝ) + 1) / 2) / √Real.pi
  set C₀ := ∑ s ∈ Finset.Icc 1 (2 ^ (k - 1)),
    ∑ m ∈ Finset.range M₀, |waveletCoeff k s m Y| * B
  refine MemLp.of_bound hae_meas (C₀ + 1) ?_
  filter_upwards [ae_mem_Ico_waveletMeasure k] with ζ hζ
  have hd : |globalWaveletLimit k Y ζ - truncatedWaveletSeries k M₀ Y ζ| < 1 := by
    simpa [Real.dist_eq] using hM₀ ζ hζ
  have htr_le : |truncatedWaveletSeries k M₀ Y ζ| ≤ C₀ := by
    rw [truncatedWaveletSeries_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_vietaLucasWavelet_le k s m ζ) (abs_nonneg _)
  rw [Real.norm_eq_abs]
  have htri := abs_add_le (truncatedWaveletSeries k M₀ Y ζ)
    (globalWaveletLimit k Y ζ - truncatedWaveletSeries k M₀ Y ζ)
  rw [add_sub_cancel] at htri
  linarith

private lemma waveletMeasure_Ioo_pos_of_sub_support {k s : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) {c d : ℝ} (hcd : c < d)
    (hsub : Set.Ioo c d ⊆ waveletSupport k s) :
    0 < waveletMeasure k (Set.Ioo c d) := by
  have hIco := hsub.trans (waveletSupport_subset_Ico hk hs1 hs2)
  rw [waveletMeasure_def, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.mpr hIco, withDensity_apply _ measurableSet_Ioo]
  have hge : ∫⁻ ζ in Set.Ioo c d, ENNReal.ofReal (1 / 2 : ℝ) ∂volume ≤
      ∫⁻ ζ in Set.Ioo c d, ENNReal.ofReal (waveletWeight k ζ) ∂volume := by
    refine setLIntegral_mono' measurableSet_Ioo fun ζ hζ ↦ ENNReal.ofReal_le_ofReal ?_
    have hmem : ζ ∈ waveletSupport k s := hsub hζ
    rw [waveletWeight_eq_cellWeight hs1 hs2 hmem, waveletCellWeight_def,
      vietaLucasWeight_def]
    have hmid_mem : (c + ζ) / 2 ∈ waveletSupport k s :=
      hsub ⟨by linarith [hζ.1], by linarith [hζ.1, hζ.2]⟩
    rw [waveletSupport_def, Set.mem_Ico] at hmem hmid_mem
    have ha_lt : waveletLeft k s < ζ := hmid_mem.1.trans_lt (by linarith [hζ.1])
    have hb_gt : ζ < waveletRight k s := hmem.2
    rw [waveletLeft_def, div_lt_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)] at ha_lt
    rw [waveletRight_def, lt_div_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)] at hb_gt
    set u := (2 : ℝ) ^ k * ζ - hatS s
    have hu1 : -2 < u := by dsimp [u]; linarith
    have hu2 : u < 2 := by dsimp [u]; linarith
    have h4u_pos : 0 < 4 - u ^ 2 := by nlinarith
    have hsqrt_le : √(4 - u ^ 2) ≤ 2 := by
      rw [← show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr h4u_pos) hsqrt_le
  refine lt_of_lt_of_le ?_ hge
  rw [setLIntegral_const, Real.volume_Ioo]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)).ne'

private lemma globalWaveletLimit_ae_eq {k : ℕ} (hk : 1 ≤ k) {Y : ℝ → ℝ} {H : ℝ}
    (hY : ContDiffOn ℝ 2 Y (Set.Icc 0 2))
    (hH : ∀ ζ ∈ Set.Icc 0 2, |iteratedDerivWithin 2 Y (Set.Icc 0 2) ζ| ≤ H) :
    globalWaveletLimit k Y =ᵐ[waveletMeasure k] Y := by
  have hS := memLp_globalWaveletLimit hk hY hH
  have hY_lp := memLp_of_continuousOn (k := k) hY.continuousOn
  have hunif := tendstoUniformlyOn_globalWaveletLimit hk hY hH
  have htend_S : Filter.Tendsto (fun M ↦ truncatedWaveletSeriesLp k M Y) Filter.atTop
      (nhds (hS.toLp (globalWaveletLimit k Y))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set W := (waveletMeasure k Set.univ).toReal ^ (2 : ℝ)⁻¹ + 1
    have hW_pos : 0 < W := by dsimp [W]; positivity
    have hδ_pos : 0 < ε / W := div_pos hε hW_pos
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ε / W) hδ_pos] with M hM
    rw [dist_eq_norm, Lp.norm_def]
    have hae_bound : ∀ᵐ ζ ∂waveletMeasure k,
        ‖(truncatedWaveletSeriesLp k M Y - hS.toLp (globalWaveletLimit k Y)) ζ‖ ≤ ε / W := by
      filter_upwards [Lp.coeFn_sub (truncatedWaveletSeriesLp k M Y)
          (hS.toLp (globalWaveletLimit k Y)),
        coeFn_truncatedWaveletSeriesLp k M Y, MemLp.coeFn_toLp hS,
        ae_mem_Ico_waveletMeasure k] with ζ hsub htr hlim hζ
      rw [hsub, Pi.sub_apply, htr, hlim, ← dist_eq_norm, dist_comm]
      exact (hM ζ hζ).le
    have heLp := eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable _) hae_bound
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
      ENNReal.ofReal_ne_top) heLp
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal hδ_pos.le] at htoReal
    exact (htoReal.trans_lt (mul_lt_mul_of_pos_right (by dsimp [W]; linarith) hδ_pos)).trans_eq
      (mul_div_cancel₀ ε hW_pos.ne')
  have htend_Y : Filter.Tendsto (fun M ↦ truncatedWaveletSeriesLp k M Y) Filter.atTop
      (nhds (hY_lp.toLp Y)) :=
    (tendsto_truncatedWaveletSeriesLp hk (hY_lp.toLp Y)).congr
      fun M ↦ truncatedWaveletSeriesLp_toLp hk M hY_lp
  have heq_lp := tendsto_nhds_unique htend_S htend_Y
  exact (MemLp.coeFn_toLp hS).symm.trans (heq_lp ▸ MemLp.coeFn_toLp hY_lp)

private lemma globalWaveletLimit_eq_on_Ico {k : ℕ} (hk : 1 ≤ k) {Y : ℝ → ℝ} {H : ℝ}
    (hY : ContDiffOn ℝ 2 Y (Set.Icc 0 2))
    (hH : ∀ ζ ∈ Set.Icc 0 2, |iteratedDerivWithin 2 Y (Set.Icc 0 2) ζ| ≤ H)
    {ζ₀ : ℝ} (hζ₀ : ζ₀ ∈ Set.Ico (0 : ℝ) 2) :
    globalWaveletLimit k Y ζ₀ = Y ζ₀ := by
  by_contra hne
  have hae := globalWaveletLimit_ae_eq hk hY hH
  rw [Filter.EventuallyEq, ae_iff] at hae
  have hmem_u := hζ₀
  rw [← biUnion_waveletSupport hk, Set.mem_iUnion₂] at hmem_u
  rcases hmem_u with ⟨s, hs, hζ₀_s⟩
  have hs' := Finset.mem_Icc.mp hs
  set a := waveletLeft k s
  set b := waveletRight k s
  have hIcc_sub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 2 := by
    have ha0 : 0 ≤ a := by
      dsimp only [a]
      rw [← waveletLeft_one k, waveletLeft_def, waveletLeft_def, hatS_def, hatS_def, Nat.cast_one]
      exact div_le_div_of_nonneg_right (by linarith [show (1 : ℝ) ≤ s by exact_mod_cast hs'.1])
        (by positivity)
    have hb2 : b ≤ 2 := by
      dsimp only [b]
      rw [← waveletRight_two_pow hk, waveletRight_def, waveletRight_def, hatS_def, hatS_def]
      exact div_le_div_of_nonneg_right
        (by linarith [show (s : ℝ) ≤ (2 ^ (k - 1) : ℕ) by exact_mod_cast hs'.2]) (by positivity)
    exact fun x hx ↦ ⟨ha0.trans hx.1, hx.2.trans hb2⟩
  set D : ℝ → ℝ := fun x ↦ cellWaveletLimit k s Y x - Y x
  have hD_cont : ContinuousOn D (Set.Icc a b) :=
    (continuousOn_cellWaveletLimit hk hs'.1 hs'.2 hY hH).sub (hY.continuousOn.mono hIcc_sub)
  have hζ₀_Ico : ζ₀ ∈ Set.Ico a b := by rwa [← waveletSupport_def]
  have hD0_ne : D ζ₀ ≠ 0 := by
    dsimp [D]; rw [← globalWaveletLimit_eq_cell_on_support hs'.1 hs'.2 Y hζ₀_s]
    exact sub_ne_zero.mpr hne
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousWithinAt_iff.mp
    (hD_cont ζ₀ (Set.Ico_subset_Icc_self hζ₀_Ico)) (|D ζ₀| / 2) (half_pos (abs_pos.mpr hD0_ne))
  set d := min ((ζ₀ + b) / 2) (ζ₀ + r / 2)
  have hcd : ζ₀ < d := lt_min (by linarith [hζ₀_Ico.2]) (by linarith)
  have hdb : d < b := (min_le_left _ _).trans_lt (by linarith [hζ₀_Ico.2])
  have hsub_supp : Set.Ioo ζ₀ d ⊆ waveletSupport k s := fun x hx ↦ by
    rw [waveletSupport_def, Set.mem_Ico]; exact ⟨hζ₀_Ico.1.trans hx.1.le, hx.2.trans hdb⟩
  have hsub_ne : Set.Ioo ζ₀ d ⊆ {x | ¬globalWaveletLimit k Y x = Y x} := fun x hx heq ↦ by
    have hclose := hr ⟨hζ₀_Ico.1.trans hx.1.le, (hx.2.trans hdb).le⟩ <| by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
      linarith [hx.2, min_le_right ((ζ₀ + b) / 2) (ζ₀ + r / 2)]
    rw [Real.dist_eq] at hclose
    have hDx0 : D x = 0 := by
      dsimp [D]
      rw [← globalWaveletLimit_eq_cell_on_support hs'.1 hs'.2 Y (hsub_supp hx), heq, sub_self]
    rw [hDx0, zero_sub, abs_neg] at hclose
    linarith [abs_pos.mpr hD0_ne]
  exact absurd (nonpos_iff_eq_zero.mp ((measure_mono hsub_ne).trans hae.le))
    (waveletMeasure_Ioo_pos_of_sub_support hk hs'.1 hs'.2 hcd hsub_supp).ne'

/-- Uniform convergence on `[0, 2)` of the truncated Vieta-Lucas wavelet series
`truncatedWaveletSeries k M Y` to `Y` as `M → ∞`, for any `1 ≤ k` and `Y` of class `C²` on `[0, 2]`
with bounded second derivative. -/
theorem tendstoUniformlyOn_truncatedWaveletSeries {k : ℕ} (hk : 1 ≤ k) {Y : ℝ → ℝ} {H : ℝ}
    (hY : ContDiffOn ℝ 2 Y (Set.Icc 0 2))
    (hH : ∀ ζ ∈ Set.Icc 0 2, |iteratedDerivWithin 2 Y (Set.Icc 0 2) ζ| ≤ H) :
    TendstoUniformlyOn (fun M ↦ truncatedWaveletSeries k M Y) Y Filter.atTop
      (Set.Ico (0 : ℝ) 2) :=
  (tendstoUniformlyOn_globalWaveletLimit hk hY hH).congr_right
    fun _ hζ ↦ globalWaveletLimit_eq_on_Ico hk hY hH hζ

/-- Pointwise double-infinite Vieta-Lucas wavelet expansion on `[0, 2)` for `1 ≤ k` and any `C²`
function `Y` on `[0, 2]` with bounded second derivative. -/
theorem eq_tsum_waveletSeries_on_Ico {k : ℕ} (hk : 1 ≤ k) {Y : ℝ → ℝ} {H : ℝ}
    (hY : ContDiffOn ℝ 2 Y (Set.Icc 0 2))
    (hH : ∀ ζ ∈ Set.Icc 0 2, |iteratedDerivWithin 2 Y (Set.Icc 0 2) ζ| ≤ H)
    {ζ : ℝ} (hζ : ζ ∈ Set.Ico (0 : ℝ) 2) :
    Y ζ = ∑' s : ℕ, ∑' m : ℕ, waveletCoeff k (s + 1) m Y * vietaLucasWavelet k (s + 1) m ζ := by
  have hmem := hζ
  rw [← biUnion_waveletSupport hk, Set.mem_iUnion₂] at hmem
  rcases hmem with ⟨s₀, hs₀, hζ_s₀⟩
  have hs₀' := Finset.mem_Icc.mp hs₀
  set B := (2 : ℝ) ^ (((k : ℝ) + 1) / 2) / √Real.pi
  have hcell_sum : Summable (fun m : ℕ ↦ waveletCoeff k s₀ m Y * vietaLucasWavelet k s₀ m ζ) :=
    Summable.of_norm_bounded
      ((summable_abs_waveletCoeff hk hs₀'.1 hs₀'.2 hY hH).mul_right B) fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_vietaLucasWavelet_le k s₀ m ζ) (abs_nonneg _)
  have htend_tsum : Filter.Tendsto (fun M ↦ truncatedWaveletSeries k M Y ζ) Filter.atTop
      (nhds (∑' m : ℕ, waveletCoeff k s₀ m Y * vietaLucasWavelet k s₀ m ζ)) :=
    hcell_sum.hasSum.tendsto_sum_nat.congr fun M ↦ by
      rw [truncatedWaveletSeries_eq_cell_on_support hs₀'.1 hs₀'.2 Y hζ_s₀]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [cellWaveletTerm, vietaLucasWavelet_of_mem hζ_s₀]
  rw [tendsto_nhds_unique ((tendstoUniformlyOn_truncatedWaveletSeries hk hY hH).tendsto_at hζ)
    htend_tsum]
  symm
  rw [tsum_eq_single (s₀ - 1)]
  · rw [show s₀ - 1 + 1 = s₀ by omega]
  · intro s hs_ne
    have hnot : ζ ∉ waveletSupport k (s + 1) :=
      (disjoint_waveletSupport (show s₀ ≠ s + 1 by omega)).notMem_of_mem_left hζ_s₀
    simp [vietaLucasWavelet_of_notMem hnot]

end DecayAndUniformConvergence

section ErrorBoundAndCounterexamples

open MeasureTheory

/-- Smooth cubic benchmark polynomial `cubicBenchmark ζ = ζ ^ 3 / 12` on `[0, 2]`, satisfying
`|Y''(ζ)| = |ζ / 2| ≤ 1` for all `ζ ∈ [0, 2]`. -/
noncomputable def cubicBenchmark (ζ : ℝ) : ℝ := ζ ^ 3 / 12

/-- Definitional unfolding of `cubicBenchmark`. -/
theorem cubicBenchmark_def (ζ : ℝ) : cubicBenchmark ζ = ζ ^ 3 / 12 := rfl

/-- `cubicBenchmark` is `C²` on `[0, 2]`. -/
theorem contDiffOn_cubicBenchmark : ContDiffOn ℝ 2 cubicBenchmark (Set.Icc 0 2) := by
  rw [funext cubicBenchmark_def]
  exact ((contDiff_id.pow 3).div_const 12).contDiffOn

/-- On `[0, 2]`, `|iteratedDerivWithin 2 cubicBenchmark (Set.Icc 0 2) ζ| ≤ 1`. -/
theorem abs_iteratedDerivWithin_two_cubicBenchmark_le :
    ∀ ζ ∈ Set.Icc (0 : ℝ) 2,
      |iteratedDerivWithin 2 cubicBenchmark (Set.Icc 0 2) ζ| ≤ 1 := by
  have hd1 : deriv cubicBenchmark = fun x : ℝ ↦ x ^ 2 / 4 := by
    ext x
    have h : HasDerivAt cubicBenchmark (3 * x ^ (3 - 1) / 12) x := by
      rw [funext cubicBenchmark_def]; simpa using (hasDerivAt_pow 3 x).div_const (12 : ℝ)
    rw [h.deriv]; ring
  have hd2 : ∀ x : ℝ, iteratedDeriv 2 cubicBenchmark x = x / 2 := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have h : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) (2 * x ^ (2 - 1) / 4) x := by
      simpa using (hasDerivAt_pow 2 x).div_const (4 : ℝ)
    rw [h.deriv]; ring
  have hcont : ContDiff ℝ 2 cubicBenchmark := by
    rw [funext cubicBenchmark_def]; exact (contDiff_id.pow 3).div_const 12
  intro ζ hζ
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
    (hcont.contDiffAt (x := ζ)) hζ, hd2 ζ, abs_of_nonneg (by linarith [hζ.1])]
  linarith [hζ.2]

private lemma integral_cos_cube_mul_cos_three :
    ∫ δ in (0 : ℝ)..Real.pi, (2 * Real.cos δ + 2) ^ 3 * Real.cos (3 * δ) = Real.pi := by
  let F : ℝ → ℝ := fun δ ↦
    δ + 6 * Real.sin δ + (15 / 2 : ℝ) * Real.sin (2 * δ) +
      (20 / 3 : ℝ) * Real.sin (3 * δ) + (15 / 4 : ℝ) * Real.sin (4 * δ) +
      (6 / 5 : ℝ) * Real.sin (5 * δ) + (1 / 6 : ℝ) * Real.sin (6 * δ)
  have hmul_sin : ∀ c δ : ℝ,
      HasDerivAt (fun t ↦ Real.sin (c * t)) (c * Real.cos (c * δ)) δ := fun c δ ↦ by
    simpa [mul_comm] using ((hasDerivAt_id δ).const_mul c).sin
  have hderiv : ∀ δ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F ((2 * Real.cos δ + 2) ^ 3 * Real.cos (3 * δ)) δ := fun δ _ ↦ by
    refine (((((((hasDerivAt_id δ).add ((Real.hasDerivAt_sin δ).const_mul 6)).add
      ((hmul_sin 2 δ).const_mul (15 / 2 : ℝ))).add
      ((hmul_sin 3 δ).const_mul (20 / 3 : ℝ))).add
      ((hmul_sin 4 δ).const_mul (15 / 4 : ℝ))).add
      ((hmul_sin 5 δ).const_mul (6 / 5 : ℝ))).add
      ((hmul_sin 6 δ).const_mul (1 / 6 : ℝ))).congr_deriv ?_
    have hcos5 : Real.cos (5 * δ) = 2 * Real.cos (4 * δ) * Real.cos δ - Real.cos (3 * δ) := by
      have hadd := Real.cos_add (4 * δ) δ
      have hsub := Real.cos_sub (4 * δ) δ
      rw [show 4 * δ + δ = 5 * δ by ring] at hadd
      rw [show 4 * δ - δ = 3 * δ by ring] at hsub
      linarith
    rw [show (6 : ℝ) * δ = 2 * (3 * δ) by ring, Real.cos_two_mul (3 * δ), hcos5,
      show (4 : ℝ) * δ = 2 * (2 * δ) by ring, Real.cos_two_mul (2 * δ),
      Real.cos_three_mul, Real.cos_two_mul δ]
    ring
  have hint : IntervalIntegrable (fun δ ↦ (2 * Real.cos δ + 2) ^ 3 * Real.cos (3 * δ))
      volume 0 Real.pi :=
    ((((Real.continuous_cos.const_mul 2).add continuous_const).pow 3).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hs : ∀ n : ℕ, Real.sin ((n : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi
  have h2 : Real.sin (2 * Real.pi) = 0 := by exact_mod_cast hs 2
  have h3 : Real.sin (3 * Real.pi) = 0 := by exact_mod_cast hs 3
  have h4 : Real.sin (4 * Real.pi) = 0 := by exact_mod_cast hs 4
  have h5 : Real.sin (5 * Real.pi) = 0 := by exact_mod_cast hs 5
  have h6 : Real.sin (6 * Real.pi) = 0 := by exact_mod_cast hs 6
  dsimp [F]
  rw [Real.sin_pi, h2, h3, h4, h5, h6]
  simp

private lemma waveletCoeff_one_three_cubicBenchmark {k : ℕ} (hk : 1 ≤ k) :
    waveletCoeff k 1 3 cubicBenchmark =
      (2 : ℝ) ^ ((-(k : ℝ) + 1) / 2) * √Real.pi / (12 * (2 : ℝ) ^ (3 * k)) := by
  rw [waveletCoeff_eq_cos_integral hk (le_refl 1) (Nat.one_le_pow _ _ (by norm_num))
    (by norm_num : 1 ≤ 3) cubicBenchmark]
  have hfun : (fun δ ↦ cubicBenchmark (dyadicCosPoint k 1 δ) * Real.cos (((3 : ℕ) : ℝ) * δ)) =
      fun δ ↦ (1 / (12 * (2 : ℝ) ^ (3 * k))) *
        ((2 * Real.cos δ + 2) ^ 3 * Real.cos (3 * δ)) := by
    ext δ
    rw [cubicBenchmark_def, dyadicCosPoint_def, Nat.cast_one, Nat.cast_ofNat, div_pow,
      show ((2 : ℝ) ^ k) ^ 3 = (2 : ℝ) ^ (3 * k) by rw [← pow_mul, mul_comm]]
    have h2k3_ne : (2 : ℝ) ^ (3 * k) ≠ 0 := pow_ne_zero (3 * k) two_ne_zero
    field_simp [h2k3_ne]; ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_cos_cube_mul_cos_three]
  calc
    (2 : ℝ) ^ ((-(k : ℝ) + 1) / 2) * √(1 / Real.pi) *
        (1 / (12 * (2 : ℝ) ^ (3 * k)) * Real.pi)
      = (2 : ℝ) ^ ((-(k : ℝ) + 1) / 2) * (√(1 / Real.pi) * Real.pi) /
          (12 * (2 : ℝ) ^ (3 * k)) := by ring
    _ = (2 : ℝ) ^ ((-(k : ℝ) + 1) / 2) * √Real.pi / (12 * (2 : ℝ) ^ (3 * k)) := by
          rw [sqrt_one_div_pi_mul_pi]

/-- For every `k : ℕ` and `M > 2`, the literal radicand built from `paperLiteralErrorNumerator M`
is strictly negative. -/
theorem paperLiteralErrorRadicand_neg {M : ℝ} (k : ℕ) (hM : 2 < M) :
    Real.pi *
      (paperLiteralErrorNumerator M /
        (((2 : ℝ) ^ (5 * (2 ^ (k - 1) - 1)) * 5 * Real.log 2) * (4 * M * (M - 2)))) < 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM_pos : 0 < M := by linarith
  have hM2_pos : 0 < M - 2 := by linarith
  exact mul_neg_of_pos_of_neg Real.pi_pos
    (div_neg_of_neg_of_pos (paperLiteralErrorNumerator_neg hM) (by positivity))

/-- For every `k : ℕ`, `M > 2`, `H : ℝ`, and continuous function `Y` on `[0, 2]`, the strict `<`
squared-norm inequality against the literal right-hand side fails because `H ^ 2 ≥ 0` and the
factor multiplying `H ^ 2` is strictly negative. -/
theorem not_norm_sq_lt_paperLiteralErrorBound {k M : ℕ} (hM : 2 < M) {Y : ℝ → ℝ} (H : ℝ)
    (hY : ContinuousOn Y (Set.Icc 0 2)) :
    ¬(‖(memLp_of_continuousOn hY).toLp Y - truncatedWaveletSeriesLp k M Y‖ ^ 2 <
      H ^ 2 * (Real.pi *
        (paperLiteralErrorNumerator (M : ℝ) /
          (((2 : ℝ) ^ (5 * (2 ^ (k - 1) - 1)) * 5 * Real.log 2) *
            (4 * (M : ℝ) * ((M : ℝ) - 2)))))) := by
  have hrad := paperLiteralErrorRadicand_neg (M := (M : ℝ)) k (by exact_mod_cast hM)
  have hrhs : H ^ 2 * (Real.pi *
      (paperLiteralErrorNumerator (M : ℝ) /
        (((2 : ℝ) ^ (5 * (2 ^ (k - 1) - 1)) * 5 * Real.log 2) *
          (4 * (M : ℝ) * ((M : ℝ) - 2))))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg H) hrad.le
  exact not_lt.mpr (hrhs.trans (sq_nonneg _))

/-- On `cubicBenchmark` at `k = 1, M = 3, H = 1`, even the weak squared-norm inequality `≤`
against the literal right-hand side is false because the squared `L²` truncation remainder is
strictly positive while the literal right-hand side is strictly negative. -/
theorem not_norm_sq_le_paperLiteralErrorBound_cubicBenchmark :
    ¬(‖(memLp_of_continuousOn contDiffOn_cubicBenchmark.continuousOn).toLp cubicBenchmark -
        truncatedWaveletSeriesLp 1 3 cubicBenchmark‖ ^ 2 ≤
      (1 : ℝ) ^ 2 * (Real.pi *
        (paperLiteralErrorNumerator (3 : ℝ) /
          (((2 : ℝ) ^ (5 * (2 ^ (1 - 1) - 1)) * 5 * Real.log 2) *
            (4 * (3 : ℝ) * ((3 : ℝ) - 2)))))) := by
  rw [one_pow, one_mul, not_le]
  exact (paperLiteralErrorRadicand_neg 1 (by norm_num)).trans_le (sq_nonneg _)

/-- Disproof of the sign-corrected doubly-exponential error denominator on the smooth benchmark
`cubicBenchmark` at `k = 5, M = 3, H = 1`: even with the positive integral `errorTailIntegralVal 3`
in place of the negative literal numerator, the true `L²` truncation error strictly exceeds the
formula with `2 ^ (5 * (2 ^ (k - 1) - 1)) * 5 * log 2` in the denominator. -/
theorem gt_paperDoublyExpErrorBound_cubicBenchmark :
    (1 : ℝ) * √(Real.pi * errorTailIntegralVal 3 /
        ((2 : ℝ) ^ (5 * (2 ^ (5 - 1) - 1)) * 5 * Real.log 2)) <
      ‖(memLp_of_continuousOn contDiffOn_cubicBenchmark.continuousOn).toLp cubicBenchmark -
        truncatedWaveletSeriesLp 5 3 cubicBenchmark‖ := by
  have hk : 1 ≤ 5 := by norm_num
  set f := (memLp_of_continuousOn (k := 5) contDiffOn_cubicBenchmark.continuousOn).toLp
    cubicBenchmark
  have htr := (truncatedWaveletSeriesLp_toLp hk 3
    (memLp_of_continuousOn contDiffOn_cubicBenchmark.continuousOn)).symm
  have hsq := norm_sq_sub_truncatedWaveletSeriesLp hk 3 f
  rw [← htr] at hsq
  have hsum_j := summable_sq_waveletCoeff_shift hk (le_refl 1) (by norm_num) 3 f
  have hcell1_le : (waveletCoeff 5 1 3 cubicBenchmark) ^ 2 ≤
      ‖f - truncatedWaveletSeriesLp 5 3 cubicBenchmark‖ ^ 2 := by
    have h0 : (waveletCoeff 5 1 3 f) ^ 2 ≤ ∑' j : ℕ, (waveletCoeff 5 1 (3 + j) f) ^ 2 := by
      simpa using hsum_j.sum_le_tsum ({0} : Finset ℕ) fun _ _ ↦ sq_nonneg _
    have hs1_le : (∑' j : ℕ, (waveletCoeff 5 1 (3 + j) f) ^ 2) ≤
        ∑ s ∈ Finset.Icc 1 (2 ^ (5 - 1)), ∑' j : ℕ, (waveletCoeff 5 s (3 + j) f) ^ 2 :=
      Finset.single_le_sum (f := fun s ↦ ∑' j : ℕ, (waveletCoeff 5 s (3 + j) f) ^ 2)
        (fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
        (Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
    rw [waveletCoeff_toLp hk] at h0
    exact (h0.trans hs1_le).trans_eq hsq.symm
  have hc3_sq : (waveletCoeff 5 1 3 cubicBenchmark) ^ 2 = Real.pi / (9 * (2 : ℝ) ^ 38) := by
    rw [waveletCoeff_one_three_cubicBenchmark hk, Nat.cast_ofNat,
      show (2 : ℝ) ^ ((-(5 : ℝ) + 1) / 2) = 1 / 4 by norm_num]
    calc
      (1 / 4 * √Real.pi / (12 * (2 : ℝ) ^ (3 * 5))) ^ 2
        = (√Real.pi) ^ 2 / (16 * 144 * (2 : ℝ) ^ 30) := by ring
      _ = Real.pi / (9 * (2 : ℝ) ^ 38) := by rw [Real.sq_sqrt Real.pi_pos.le]; norm_num
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htail3_lt : errorTailIntegralVal 3 < 1 / 3 := by
    rw [errorTailIntegralVal_def]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3 / (3 - 2))]
  have htail3_pos : 0 < errorTailIntegralVal 3 := errorTailIntegralVal_pos (by norm_num)
  have hrad_lt :
      Real.pi * errorTailIntegralVal 3 /
        ((2 : ℝ) ^ (5 * (2 ^ (5 - 1) - 1)) * 5 * Real.log 2) <
      Real.pi / (9 * (2 : ℝ) ^ 38) := by
    have hden_ge : (5 / 2 : ℝ) * (2 : ℝ) ^ 75 ≤
        (2 : ℝ) ^ (5 * (2 ^ (5 - 1) - 1)) * 5 * Real.log 2 := by
      rw [show 5 * (2 ^ (5 - 1) - 1) = 75 by norm_num]; linarith
    have hdiv1 := div_le_div_of_nonneg_left
      (by positivity : 0 ≤ Real.pi * errorTailIntegralVal 3) (by positivity) hden_ge
    have hdiv2 : Real.pi * errorTailIntegralVal 3 / ((5 / 2 : ℝ) * (2 : ℝ) ^ 75) <
        Real.pi * (1 / 3 : ℝ) / ((5 / 2 : ℝ) * (2 : ℝ) ^ 75) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left htail3_lt Real.pi_pos) (by positivity)
    have hdiv3 : Real.pi * (1 / 3 : ℝ) / ((5 / 2 : ℝ) * (2 : ℝ) ^ 75) <
        Real.pi / (9 * (2 : ℝ) ^ 38) := by
      have hnum_cmp : (1 / 3 : ℝ) / ((5 / 2 : ℝ) * (2 : ℝ) ^ 75) < 1 / (9 * (2 : ℝ) ^ 38) := by
        norm_num
      calc
        Real.pi * (1 / 3 : ℝ) / ((5 / 2 : ℝ) * (2 : ℝ) ^ 75)
          = Real.pi * ((1 / 3 : ℝ) / ((5 / 2 : ℝ) * (2 : ℝ) ^ 75)) := by ring
        _ < Real.pi * (1 / (9 * (2 : ℝ) ^ 38)) := mul_lt_mul_of_pos_left hnum_cmp Real.pi_pos
        _ = Real.pi / (9 * (2 : ℝ) ^ 38) := by ring
    exact (hdiv1.trans_lt hdiv2).trans hdiv3
  have hsq_lt := (hrad_lt.trans_eq hc3_sq.symm).trans_le hcell1_le
  rw [one_mul]
  exact (Real.sqrt_lt_sqrt (by positivity) hsq_lt).trans_eq (Real.sqrt_sq (norm_nonneg _))

private lemma norm_sq_sub_truncatedWaveletSeriesLp_le_sum_tail {k M : ℕ} (hk : 1 ≤ k)
    (hM : 2 ≤ M) {Y : ℝ → ℝ} {H : ℝ} (hY : ContDiffOn ℝ 2 Y (Set.Icc 0 2))
    (hH : ∀ ζ ∈ Set.Icc 0 2, |iteratedDerivWithin 2 Y (Set.Icc 0 2) ζ| ≤ H) :
    ‖(memLp_of_continuousOn hY.continuousOn).toLp Y - truncatedWaveletSeriesLp k M Y‖ ^ 2 ≤
      (H / (2 : ℝ) ^ (2 * (k - 1))) ^ 2 *
        (Real.pi * ∑' j : ℕ, 1 / (((M + j : ℕ) : ℝ) ^ 2 - 1) ^ 2) := by
  have hH_nn : 0 ≤ H := (abs_nonneg _).trans (hH 0 ⟨le_rfl, by norm_num⟩)
  set f := (memLp_of_continuousOn (k := k) hY.continuousOn).toLp Y
  rw [(truncatedWaveletSeriesLp_toLp hk M (memLp_of_continuousOn hY.continuousOn)).symm,
    norm_sq_sub_truncatedWaveletSeriesLp hk M f]
  have hsum_inv := summable_inv_sq_sub_one_sq hM
  set C := H * √Real.pi * (2 : ℝ) ^ ((-(5 * (k : ℝ)) + 5) / 2)
  have hcell : ∀ s ∈ Finset.Icc 1 (2 ^ (k - 1)),
      (∑' j : ℕ, (waveletCoeff k s (M + j) f) ^ 2) ≤
        C ^ 2 * ∑' j : ℕ, 1 / (((M + j : ℕ) : ℝ) ^ 2 - 1) ^ 2 := fun s hs ↦ by
    have hs' := Finset.mem_Icc.mp hs
    rw [← tsum_mul_left]
    refine (summable_sq_waveletCoeff_shift hk hs'.1 hs'.2 M f).tsum_le_tsum (fun j ↦ ?_)
      (hsum_inv.mul_left (C ^ 2))
    rw [waveletCoeff_toLp hk]
    have hsq_le := pow_le_pow_left₀ (abs_nonneg _)
      (abs_waveletCoeff_le_pow hk hs'.1 hs'.2 (by omega : 2 ≤ M + j) hY hH) 2
    rw [sq_abs] at hsq_le
    exact hsq_le.trans_eq (by rw [div_pow, div_eq_mul_one_div])
  refine (Finset.sum_le_sum hcell).trans_eq ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hC_sq : ((2 ^ (k - 1) : ℕ) : ℝ) * C ^ 2 =
      (H / (2 : ℝ) ^ (2 * (k - 1))) ^ 2 * Real.pi := by
    dsimp [C]
    have hrpow_sq : ((2 : ℝ) ^ ((-(5 * (k : ℝ)) + 5) / 2)) ^ 2 =
        (2 : ℝ) ^ (-(5 * (k : ℝ)) + 5) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
    have hpow_comb : ((2 ^ (k - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-(5 * (k : ℝ)) + 5) =
        1 / ((2 : ℝ) ^ (2 * (k - 1))) ^ 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 (k - 1),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← pow_mul,
        ← Real.rpow_natCast 2 (2 * (k - 1) * 2), one_div,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk]; push_cast; ring
    calc
      ((2 ^ (k - 1) : ℕ) : ℝ) * (H * √Real.pi * (2 : ℝ) ^ ((-(5 * (k : ℝ)) + 5) / 2)) ^ 2
        = H ^ 2 * (√Real.pi) ^ 2 *
            (((2 ^ (k - 1) : ℕ) : ℝ) * ((2 : ℝ) ^ ((-(5 * (k : ℝ)) + 5) / 2)) ^ 2) := by ring
      _ = H ^ 2 * Real.pi * (1 / ((2 : ℝ) ^ (2 * (k - 1))) ^ 2) := by
            rw [Real.sq_sqrt Real.pi_pos.le, hrpow_sq, hpow_comb]
      _ = (H / (2 : ℝ) ^ (2 * (k - 1))) ^ 2 * Real.pi := by ring
  rw [← mul_assoc, hC_sq, mul_assoc]

/-- Sharp strict `L²(waveletMeasure k)` truncation error bound for `1 ≤ k`, `2 < M`, and `0 < H`
when `Y` is `C²` on `[0, 2]` with `|iteratedDerivWithin 2 Y (Set.Icc 0 2) ζ| ≤ H`. -/
theorem norm_sub_truncatedWaveletSeriesLp_lt {k M : ℕ} (hk : 1 ≤ k) (hM : 2 < M)
    {Y : ℝ → ℝ} {H : ℝ} (hH_pos : 0 < H) (hY : ContDiffOn ℝ 2 Y (Set.Icc 0 2))
    (hH : ∀ ζ ∈ Set.Icc 0 2, |iteratedDerivWithin 2 Y (Set.Icc 0 2) ζ| ≤ H) :
    ‖(memLp_of_continuousOn hY.continuousOn).toLp Y - truncatedWaveletSeriesLp k M Y‖ <
      (H / (2 : ℝ) ^ (2 * (k - 1))) *
        √(Real.pi *
          ((2 * ((M : ℝ) - 1) -
              (M : ℝ) * ((M : ℝ) - 2) * Real.log ((M : ℝ) / ((M : ℝ) - 2))) /
            (4 * (M : ℝ) * ((M : ℝ) - 2)))) := by
  have hle := norm_sq_sub_truncatedWaveletSeriesLp_le_sum_tail hk hM.le hY hH
  have hfac_pos : 0 < (H / (2 : ℝ) ^ (2 * (k - 1))) := by positivity
  have hlt_sq := hle.trans_lt (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left (tsum_inv_sq_sub_one_sq_lt hM) Real.pi_pos) (pow_pos hfac_pos 2))
  have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hfac_pos.le,
    errorTailIntegralVal_def] at hsqrt

/-- Weak `L²(waveletMeasure k)` truncation error bound for `1 ≤ k`, `2 < M`, and arbitrary `H : ℝ`
(including `H = 0`), when `Y` is `C²` on `[0, 2]` with
`|iteratedDerivWithin 2 Y (Set.Icc 0 2) ζ| ≤ H`. -/
theorem norm_sub_truncatedWaveletSeriesLp_le {k M : ℕ} (hk : 1 ≤ k) (hM : 2 < M)
    {Y : ℝ → ℝ} {H : ℝ} (hY : ContDiffOn ℝ 2 Y (Set.Icc 0 2))
    (hH : ∀ ζ ∈ Set.Icc 0 2, |iteratedDerivWithin 2 Y (Set.Icc 0 2) ζ| ≤ H) :
    ‖(memLp_of_continuousOn hY.continuousOn).toLp Y - truncatedWaveletSeriesLp k M Y‖ ≤
      (H / (2 : ℝ) ^ (2 * (k - 1))) *
        √(Real.pi *
          ((2 * ((M : ℝ) - 1) -
              (M : ℝ) * ((M : ℝ) - 2) * Real.log ((M : ℝ) / ((M : ℝ) - 2))) /
            (4 * (M : ℝ) * ((M : ℝ) - 2)))) := by
  have hH_nn : 0 ≤ H := (abs_nonneg _).trans (hH 0 ⟨le_rfl, by norm_num⟩)
  rcases eq_or_lt_of_le hH_nn with rfl | hH_pos
  · have hle := norm_sq_sub_truncatedWaveletSeriesLp_le_sum_tail hk hM.le hY hH
    simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hle ⊢
    nlinarith [norm_nonneg
      ((memLp_of_continuousOn hY.continuousOn).toLp Y - truncatedWaveletSeriesLp k M Y)]
  · exact (norm_sub_truncatedWaveletSeriesLp_lt hk hM hH_pos hY hH).le

end ErrorBoundAndCounterexamples

end Papers.arxiv_2306_16876
