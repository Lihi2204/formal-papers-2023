module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Selimis, Kostas P. Peppas, George
   C. Alexandropoulos, Fotis I. Lazarakis, "On the Performance Analysis of RIS-Empowered
   Communications Over Nakagami-m Fading", arXiv:2309.11893 (v1),
   https://arxiv.org/abs/2309.11893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.NoncentralChiSquared.CharFun
import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments

/-!
# Large-$N$ OPS Noncentral Chi-Squared Approximation

This module formalizes the large-$N$ Optimal Phase Shifting (OPS) central-limit-theorem and
noncentral chi-squared approximation in Section III (`RISCOMMLsubmitted.tex:178-190`,
Eqs. (11)–(12)) of Selimis, Peppas, Alexandropoulos, and Lazarakis, *On the Performance
Analysis of RIS-Empowered Communications Over Nakagami-$m$ Fading* (`arXiv:2309.11893v1`),
using `ProbabilityTheory.gaussianQ` from `PaperLib.Probability.GaussianTail.MillsRatio`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `opsLargeNNoncentrality`, `opsLargeNScaleInv`: Large-$N$ noncentrality parameter
  $\xi = N\mathbb{E}\langle\tilde{Z}\rangle^2 / \mathrm{var}\{\tilde{Z}\}$ and inverse scale
  $s = (\rho N \mathrm{var}\{\tilde{Z}\})^{-1}$.
- `opsLargeNPDF`, `opsLargeNPDF_eq_noncentralChiSquaredPDFReal`: Closed-form hyperbolic-cosine
  density (Eq. (11)) and exact equivalence with the scaled degree-$1$ noncentral chi-squared
  density.
- `opsLargeNPDF_erratum_counterexample`: Counterexample refuting the printed `-0.5 * (ξ - s * x)`
  exponential sign in `RISCOMMLsubmitted.tex:181` Eq. (11).
- `opsLargeNCDF`, `opsLargeNCharFun`, `opsLargeN_gaussian_sq_law`: Closed-form large-$N$ CDF
  (Eq. (12)), characteristic function, and quadratic $O(N^2)$ mean for $Z = \rho\tilde{Z}^2$.
- `opsLargeN_mean_sq_ne_mean`: Counterexample refuting the `"mean of Z^2"` prose misattribution
  in `RISCOMMLsubmitted.tex:190`.

## Source correspondence

- Section III (`RISCOMMLsubmitted.tex:178-190`), Eqs. (11)–(12): `opsLargeNNoncentrality`,
  `opsLargeNScaleInv`, `opsLargeNPDF`, `opsLargeNCDF`, `opsLargeNCharFun`,
  `opsLargeNPDF_eq_noncentralChiSquaredPDFReal`, `opsLargeN_gaussian_sq_law`.

## Formalization Notes

- `RISCOMMLsubmitted.tex:181` (Eq. (11)): the paper writes
  $f_Z(x) = s\exp[-0.5(\xi - s x)]\cosh(\sqrt{\lambda s x})/\sqrt{2\pi s x}$, which has `-s x`
  instead of `+s x` in the exponential (causing $f_Z(x) \to \infty$ as $x \to \infty$) and
  writes $\lambda$ in place of $\xi$; see `opsLargeNPDF_erratum_counterexample`.
- `RISCOMMLsubmitted.tex:190`: the prose writes `"mean of Z^2"` when stating the mean of $Z$,
  $N\rho(\mathbb{E}^2\langle\tilde{Z}\rangle N + \mathrm{var}\{\tilde{Z}\})$; see
  `opsLargeN_mean_sq_ne_mean`.
-/

namespace Papers.arxiv_2309_11893

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

public section

/-! ### Large-$N$ OPS Noncentral Chi-Squared Distribution (Section III, Eqs. (11)–(12)) -/

/-- Large-$N$ noncentrality parameter $\xi = N \mathbb{E}\langle\tilde{Z}\rangle^2 /
\mathrm{var}\{\tilde{Z}\}$ of $Z = \rho\tilde{Z}^2$ (Section III). -/
@[nolint defsWithUnderscore]
noncomputable def opsLargeNNoncentrality (N : ℕ) (meanX varX : ℝ) : ℝ :=
  (N : ℝ) * meanX ^ 2 / varX

/-- Unfolding lemma for `opsLargeNNoncentrality`. -/
theorem opsLargeNNoncentrality_def (N : ℕ) (meanX varX : ℝ) :
    opsLargeNNoncentrality N meanX varX = (N : ℝ) * meanX ^ 2 / varX := by
  rfl

/-- Large-$N$ inverse scale parameter $s = (\rho N \mathrm{var}\{\tilde{Z}\})^{-1}$ of
$Z = \rho\tilde{Z}^2$ (Section III). -/
@[nolint defsWithUnderscore]
noncomputable def opsLargeNScaleInv (N : ℕ) (ρ varX : ℝ) : ℝ :=
  1 / (ρ * (N : ℝ) * varX)

/-- Unfolding lemma for `opsLargeNScaleInv`. -/
theorem opsLargeNScaleInv_def (N : ℕ) (ρ varX : ℝ) :
    opsLargeNScaleInv N ρ varX = 1 / (ρ * (N : ℝ) * varX) := by
  rfl

/-- Closed-form large-$N$ OPS PDF
$f_Z(x) = \frac{s\exp(-0.5(\xi + s x))\cosh(\sqrt{\xi s x})}{\sqrt{2\pi s x}}$ for $x > 0$
(Section III, Eq. (11), with the exponential sign `-0.5(\xi + s x)` and argument `\xi s x`
repaired). -/
@[nolint defsWithUnderscore]
noncomputable def opsLargeNPDF (ξ s x : ℝ) : ℝ :=
  s * Real.exp (-0.5 * (ξ + s * x)) * Real.cosh (Real.sqrt (ξ * s * x)) /
    Real.sqrt (2 * Real.pi * s * x)

/-- Unfolding lemma for `opsLargeNPDF`. -/
theorem opsLargeNPDF_def (ξ s x : ℝ) :
    opsLargeNPDF ξ s x =
      s * Real.exp (-0.5 * (ξ + s * x)) * Real.cosh (Real.sqrt (ξ * s * x)) /
        Real.sqrt (2 * Real.pi * s * x) := by
  rfl

/-- Closed-form large-$N$ OPS CDF
$F_Z(x) = Q(\sqrt{\xi} - \sqrt{x s}) - Q(\sqrt{\xi} + \sqrt{x s})$ (Section III, Eq. (12)). -/
@[nolint defsWithUnderscore]
noncomputable def opsLargeNCDF (ξ s x : ℝ) : ℝ :=
  gaussianQ (Real.sqrt ξ - Real.sqrt (x * s)) - gaussianQ (Real.sqrt ξ + Real.sqrt (x * s))

/-- Unfolding lemma for `opsLargeNCDF`. -/
theorem opsLargeNCDF_def (ξ s x : ℝ) :
    opsLargeNCDF ξ s x =
      gaussianQ (Real.sqrt ξ - Real.sqrt (x * s)) -
        gaussianQ (Real.sqrt ξ + Real.sqrt (x * s)) := by
  rfl

/-- Closed-form large-$N$ OPS characteristic function
$\Psi_Z(t) = \exp\!\left(-\frac{\xi t}{\jmath s + 2t}\right)
\left(1 - \frac{2\jmath t}{s}\right)^{-1/2}$ (Section III). -/
@[nolint defsWithUnderscore]
noncomputable def opsLargeNCharFun (ξ s t : ℝ) : ℂ :=
  Complex.exp (-((ξ : ℂ) * (t : ℂ) / (Complex.I * (s : ℂ) + 2 * (t : ℂ)))) *
    (1 - 2 * Complex.I * (t : ℂ) / (s : ℂ)) ^ (-(1 / 2 : ℂ))

/-- Unfolding lemma for `opsLargeNCharFun`. -/
theorem opsLargeNCharFun_def (ξ s t : ℝ) :
    opsLargeNCharFun ξ s t =
      Complex.exp (-((ξ : ℂ) * (t : ℂ) / (Complex.I * (s : ℂ) + 2 * (t : ℂ)))) *
        (1 - 2 * Complex.I * (t : ℂ) / (s : ℂ)) ^ (-(1 / 2 : ℂ)) := by
  rfl

private lemma factorial_mul_gamma_add_half (j : ℕ) :
    (j.factorial : ℝ) * Real.Gamma ((j : ℝ) + 1 / 2) =
      ((2 * j).factorial : ℝ) * Real.sqrt Real.pi / (4 : ℝ) ^ j := by
  induction j with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, zero_add,
      Real.Gamma_one_half_eq, mul_zero, pow_zero, div_one]
  | succ k ih =>
    have hfac : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have hg : ((k + 1 : ℕ) : ℝ) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 := by push_cast; ring
    have hpos : 0 < (k : ℝ) + 1 / 2 := by positivity
    rw [Nat.factorial_succ, hg, Real.Gamma_add_one hpos.ne', hfac, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast
    calc
      ((k + 1 : ℝ) * (k.factorial : ℝ)) * (((k : ℝ) + 1 / 2) * Real.Gamma ((k : ℝ) + 1 / 2))
        = (k + 1 : ℝ) * ((k : ℝ) + 1 / 2) *
            ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + 1 / 2)) := by ring
      _ = (k + 1 : ℝ) * ((k : ℝ) + 1 / 2) *
            (((2 * k).factorial : ℝ) * Real.sqrt Real.pi / (4 : ℝ) ^ k) := by rw [ih]
      _ = (2 * (k : ℝ) + 1 + 1) * ((2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ)) *
            Real.sqrt Real.pi / ((4 : ℝ) ^ k * 4) := by ring
      _ = (2 * (k : ℝ) + 1 + 1) * ((2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ)) *
            Real.sqrt Real.pi / (4 : ℝ) ^ (k + 1) := by rw [pow_succ]

private lemma besselI_neg_one_half {z : ℝ} (hz : 0 < z) :
    Real.besselI (-(1 / 2 : ℝ)) z = Real.sqrt (2 / (Real.pi * z)) * Real.cosh z := by
  have hsum := Real.hasSum_besselI (-(1 / 2 : ℝ)) z
  have hcosh := Real.hasSum_cosh z
  have hscale := hcosh.mul_left (Real.sqrt (2 / (Real.pi * z)))
  refine hsum.unique (hscale.congr_fun fun j ↦ ?_)
  have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hfac2 : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * j).factorial_ne_zero
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hz_ne : Real.sqrt z ≠ 0 := Real.sqrt_ne_zero'.mpr hz
  have h2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hadd : (j : ℝ) + -(1 / 2 : ℝ) + 1 = (j : ℝ) + 1 / 2 := by ring
  have hpow : (z / 2) ^ (2 * (j : ℝ) + -(1 / 2 : ℝ)) =
      z ^ (2 * j) * (Real.sqrt 2 / Real.sqrt z) / (4 : ℝ) ^ j := by
    have he : 2 * (j : ℝ) + -(1 / 2 : ℝ) = ((2 * j : ℕ) : ℝ) - 1 / 2 := by push_cast; ring
    rw [he, rpow_sub (by positivity), rpow_natCast, div_pow, ← Real.sqrt_eq_rpow,
      Real.sqrt_div hz.le, div_div_eq_mul_div]
    have h4 : (2 : ℝ) ^ (2 * j) = (4 : ℝ) ^ j := by rw [pow_mul]; norm_num
    rw [h4]; ring
  rw [hadd, hpow]
  have hfg := factorial_mul_gamma_add_half j
  have hsqrt_div : Real.sqrt (2 / (Real.pi * z)) =
      Real.sqrt 2 / (Real.sqrt Real.pi * Real.sqrt z) := by
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul Real.pi_pos.le]
  rw [hsqrt_div]
  have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
  calc
    (z ^ (2 * j) * (Real.sqrt 2 / Real.sqrt z) / (4 : ℝ) ^ j) /
        ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + 1 / 2))
      = (z ^ (2 * j) * (Real.sqrt 2 / Real.sqrt z) / (4 : ℝ) ^ j) /
          (((2 * j).factorial : ℝ) * Real.sqrt Real.pi / (4 : ℝ) ^ j) := by rw [hfg]
    _ = Real.sqrt 2 / (Real.sqrt Real.pi * Real.sqrt z) *
          (z ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
        field_simp [hpi, hz_ne, h2_ne, h4, hfac2]

/-- Exact equivalence between the scaled noncentral chi-squared PDF of degree $1$ and the
closed-form hyperbolic-cosine density `opsLargeNPDF ξ s x` (Section III, Eq. (11)). -/
theorem opsLargeNPDF_eq_noncentralChiSquaredPDFReal {ξ s x : ℝ}
    (hξ : 0 < ξ) (hs : 0 < s) (hx : 0 < x) :
    s * TauCeti.Probability.noncentralChiSquaredPDFReal 1 ⟨ξ, hξ.le⟩ (s * x) =
      opsLargeNPDF ξ s x := by
  let lξ : ℝ≥0 := ⟨ξ, hξ.le⟩
  have hl : (0 : ℝ≥0) < lξ := hξ
  change s * TauCeti.Probability.noncentralChiSquaredPDFReal 1 lξ (s * x) = opsLargeNPDF ξ s x
  rw [TauCeti.Probability.noncentralChiSquaredPDFReal_eq_besselI zero_le_one hl (by positivity)]
  have hord : (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) := by norm_num
  have hexp_pow : (1 : ℝ) / 4 - 1 / 2 = -(1 / 4 : ℝ) := by norm_num
  have hlξ : (lξ : ℝ) = ξ := rfl
  rw [hord, hexp_pow, hlξ, besselI_neg_one_half (Real.sqrt_pos.mpr (mul_pos hξ (mul_pos hs hx)))]
  have h_coeff :
      s * ((1 / 2 : ℝ) * Real.exp (-(s * x + ξ) / 2) * (s * x / ξ) ^ (-(1 / 4 : ℝ)) *
        Real.sqrt (2 / (Real.pi * Real.sqrt (ξ * (s * x))))) =
      s * Real.exp (-0.5 * (ξ + s * x)) / Real.sqrt (2 * Real.pi * s * x) := by
    have h_exp : Real.exp (-(s * x + ξ) / 2) = Real.exp (-0.5 * (ξ + s * x)) := by
      congr 1; ring
    have h_rpow : (s * x / ξ) ^ (-(1 / 4 : ℝ)) =
        Real.sqrt (Real.sqrt ξ) / Real.sqrt (Real.sqrt (s * x)) := by
      have hneg4 : -(1 / 4 : ℝ) = -((1 : ℝ) / 4) := by norm_num
      rw [hneg4, rpow_neg (by positivity), div_rpow (by positivity) hξ.le, inv_div]
      have h4 : ∀ u : ℝ, 0 ≤ u → u ^ ((1 : ℝ) / 4) = Real.sqrt (Real.sqrt u) := by
        intro u hu
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← rpow_mul hu]
        norm_num
      rw [h4 (s * x) (by positivity), h4 ξ hξ.le]
    have h_sq2 : Real.sqrt (2 / (Real.pi * Real.sqrt (ξ * (s * x)))) =
        Real.sqrt 2 / (Real.sqrt Real.pi * (Real.sqrt (Real.sqrt ξ) *
          Real.sqrt (Real.sqrt (s * x)))) := by
      rw [Real.sqrt_div zero_le_two, Real.sqrt_mul Real.pi_pos.le,
        Real.sqrt_mul hξ.le, Real.sqrt_mul (Real.sqrt_nonneg ξ)]
    have h_den : Real.sqrt (2 * Real.pi * s * x) =
        Real.sqrt 2 * Real.sqrt Real.pi *
          (Real.sqrt (Real.sqrt (s * x)) * Real.sqrt (Real.sqrt (s * x))) := by
      have h2x : 2 * Real.pi * s * x = 2 * Real.pi * (s * x) := by ring
      rw [h2x, Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two,
        Real.mul_self_sqrt (Real.sqrt_nonneg (s * x))]
    rw [h_exp, h_rpow, h_sq2, h_den]
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
    have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hξ4 : Real.sqrt (Real.sqrt ξ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Real.sqrt_pos.mpr hξ)
    have hsx4 : Real.sqrt (Real.sqrt (s * x)) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Real.sqrt_pos.mpr (by positivity))
    have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    calc
      s * ((1 / 2 : ℝ) * Real.exp (-0.5 * (ξ + s * x)) *
          (Real.sqrt (Real.sqrt ξ) / Real.sqrt (Real.sqrt (s * x))) *
          (Real.sqrt 2 / (Real.sqrt Real.pi *
            (Real.sqrt (Real.sqrt ξ) * Real.sqrt (Real.sqrt (s * x))))))
        = s * Real.exp (-0.5 * (ξ + s * x)) * (Real.sqrt 2 * Real.sqrt 2) /
            (2 * (Real.sqrt 2 * Real.sqrt Real.pi *
              (Real.sqrt (Real.sqrt (s * x)) * Real.sqrt (Real.sqrt (s * x))))) := by
          field_simp [h2, hpi, hξ4, hsx4]
      _ = s * Real.exp (-0.5 * (ξ + s * x)) /
            (Real.sqrt 2 * Real.sqrt Real.pi *
              (Real.sqrt (Real.sqrt (s * x)) * Real.sqrt (Real.sqrt (s * x)))) := by
          rw [h2sq]
          field_simp [h2, hpi, hsx4]
  have h_cosh : Real.sqrt (ξ * (s * x)) = Real.sqrt (ξ * s * x) := by congr 1; ring
  change s * (1 / 2 * Real.exp (-(s * x + ξ) / 2) * (s * x / ξ) ^ (-(1 / 4 : ℝ)) *
      (Real.sqrt (2 / (Real.pi * Real.sqrt (ξ * (s * x)))) *
        Real.cosh (Real.sqrt (ξ * (s * x))))) =
    opsLargeNPDF ξ s x
  rw [opsLargeNPDF_def]
  calc
    s * (1 / 2 * Real.exp (-(s * x + ξ) / 2) * (s * x / ξ) ^ (-(1 / 4 : ℝ)) *
        (Real.sqrt (2 / (Real.pi * Real.sqrt (ξ * (s * x)))) *
          Real.cosh (Real.sqrt (ξ * (s * x)))))
      = (s * ((1 / 2 : ℝ) * Real.exp (-(s * x + ξ) / 2) * (s * x / ξ) ^ (-(1 / 4 : ℝ)) *
          Real.sqrt (2 / (Real.pi * Real.sqrt (ξ * (s * x)))))) *
          Real.cosh (Real.sqrt (ξ * s * x)) := by rw [h_cosh]; ring
    _ = (s * Real.exp (-0.5 * (ξ + s * x)) / Real.sqrt (2 * Real.pi * s * x)) *
          Real.cosh (Real.sqrt (ξ * s * x)) := by rw [h_coeff]
    _ = s * Real.exp (-0.5 * (ξ + s * x)) * Real.cosh (Real.sqrt (ξ * s * x)) /
          Real.sqrt (2 * Real.pi * s * x) := by ring

/-- Counterexample refuting the `-0.5 * (ξ - s * x)` sign in `RISCOMMLsubmitted.tex:181` Eq. (11):
at $\xi = 1, s = 1, x = 2$ (satisfying $\xi > 0, s > 0, x > 0$), the paper's formula evaluates to
$\exp(0.5)\cosh(\sqrt{2})/\sqrt{4\pi}$, whereas the true scaled noncentral chi-squared density
`opsLargeNPDF 1 1 2` equals $\exp(-1.5)\cosh(\sqrt{2})/\sqrt{4\pi}$. -/
theorem opsLargeNPDF_erratum_counterexample :
    1 * Real.exp (-0.5 * (1 - 1 * 2)) * Real.cosh (Real.sqrt (1 * 1 * 2)) /
        Real.sqrt (2 * Real.pi * 1 * 2) =
      Real.exp 0.5 * Real.cosh (Real.sqrt 2) / Real.sqrt (4 * Real.pi) ∧
    1 * TauCeti.Probability.noncentralChiSquaredPDFReal 1 ⟨1, zero_le_one⟩ (1 * 2) =
      opsLargeNPDF 1 1 2 ∧
    opsLargeNPDF 1 1 2 =
      Real.exp (-1.5) * Real.cosh (Real.sqrt 2) / Real.sqrt (4 * Real.pi) ∧
    1 * Real.exp (-0.5 * (1 - 1 * 2)) * Real.cosh (Real.sqrt (1 * 1 * 2)) /
        Real.sqrt (2 * Real.pi * 1 * 2) ≠
      opsLargeNPDF 1 1 2 := by
  have hden_eq : Real.sqrt (2 * Real.pi * 1 * 2) = Real.sqrt (4 * Real.pi) := by
    congr 1; ring
  have h1 : 1 * Real.exp (-0.5 * (1 - 1 * 2)) * Real.cosh (Real.sqrt (1 * 1 * 2)) /
      Real.sqrt (2 * Real.pi * 1 * 2) =
      Real.exp 0.5 * Real.cosh (Real.sqrt 2) / Real.sqrt (4 * Real.pi) := by
    rw [hden_eq]
    norm_num
  have h_nc : 1 * TauCeti.Probability.noncentralChiSquaredPDFReal 1 ⟨1, zero_le_one⟩ (1 * 2) =
      opsLargeNPDF 1 1 2 :=
    opsLargeNPDF_eq_noncentralChiSquaredPDFReal zero_lt_one zero_lt_one zero_lt_two
  have h2 : opsLargeNPDF 1 1 2 =
      Real.exp (-1.5) * Real.cosh (Real.sqrt 2) / Real.sqrt (4 * Real.pi) := by
    rw [opsLargeNPDF_def, hden_eq]
    norm_num
  refine ⟨h1, h_nc, h2, ?_⟩
  rw [h1, h2]
  have hden : Real.sqrt (4 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hcosh : Real.cosh (Real.sqrt 2) ≠ 0 := (Real.cosh_pos _).ne'
  intro heq
  have hnum := (div_left_inj₀ hden).mp heq
  have hexp := (mul_left_inj' hcosh).mp hnum
  exact (Real.exp_lt_exp.mpr (by norm_num : (-1.5 : ℝ) < 0.5)).ne hexp.symm

/-- In the large-$N$ CLT regime where $\tilde{Z} \sim \mathcal{N}(N\mu_X, N\sigma_X^2)$ with
$\mu_X \ge 0$, $\sigma_X^2 > 0$, $\rho > 0$, and $N \ge 1$, the OPS end-to-end SNR
$Z = \rho \tilde{Z}^2$ follows a scaled noncentral chi-squared distribution with noncentrality
$\xi = N\mu_X^2 / \sigma_X^2$ and scale $s^{-1} = \rho N \sigma_X^2$, having CDF
`opsLargeNCDF ξ s x` (Eq. (12)), characteristic function `opsLargeNCharFun ξ s t`, and mean
$N\rho(N\mu_X^2 + \sigma_X^2)$ (Section III). -/
theorem opsLargeN_gaussian_sq_law {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {Ztilde : Ω₀ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    {ρ meanX varX : ℝ} (hρ : 0 < ρ) (hmean : 0 ≤ meanX) (hvar : 0 < varX)
    (hZ : HasLaw Ztilde
      (gaussianReal ((N : ℝ) * meanX) ⟨(N : ℝ) * varX, by positivity⟩) P) :
    let ξ := opsLargeNNoncentrality N meanX varX
    let s := opsLargeNScaleInv N ρ varX
    (∀ x ≥ 0, cdf (P.map (fun ω ↦ ρ * Ztilde ω ^ 2)) x = opsLargeNCDF ξ s x) ∧
      (∀ t : ℝ, charFun (P.map (fun ω ↦ ρ * Ztilde ω ^ 2)) t = opsLargeNCharFun ξ s t) ∧
      (∫ ω, ρ * Ztilde ω ^ 2 ∂P = (N : ℝ) * ρ * ((N : ℝ) * meanX ^ 2 + varX)) := by
  intro ξ s
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hξ_nonneg : 0 ≤ ξ := by dsimp only [ξ]; rw [opsLargeNNoncentrality_def]; positivity
  have hs_pos : 0 < s := by dsimp only [s]; rw [opsLargeNScaleInv_def]; positivity
  let lξ : ℝ≥0 := ⟨ξ, hξ_nonneg⟩
  let vN : ℝ≥0 := ⟨(N : ℝ) * varX, by positivity⟩
  have hv_ne : vN ≠ 0 := by
    intro h0
    have hv0 : (vN : ℝ) = 0 := congrArg NNReal.toReal h0
    change (N : ℝ) * varX = 0 at hv0
    linarith [mul_pos hN_pos hvar]
  have hm_sq : Measurable (fun z : ℝ ↦ ρ * z ^ 2) :=
    measurable_const.mul (measurable_id.pow_const 2)
  have h_law_Z : P.map (fun ω ↦ ρ * Ztilde ω ^ 2) =
      (gaussianReal ((N : ℝ) * meanX) vN).map (fun z : ℝ ↦ ρ * z ^ 2) := by
    change Measure.map ((fun z : ℝ ↦ ρ * z ^ 2) ∘ Ztilde) P = _
    rw [← AEMeasurable.map_map_of_aemeasurable hm_sq.aemeasurable hZ.aemeasurable, hZ.map_eq]
  have h_cdf : ∀ x ≥ 0, cdf (P.map (fun ω ↦ ρ * Ztilde ω ^ 2)) x = opsLargeNCDF ξ s x := by
    intro x hx
    rw [h_law_Z, cdf_eq_real, measureReal_def, Measure.map_apply hm_sq measurableSet_Iic]
    let r := Real.sqrt (x / ρ)
    have hpre : (fun z : ℝ ↦ ρ * z ^ 2) ⁻¹' Iic x = Icc (-r) r := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Icc]
      constructor
      · intro hz
        have hz2 : z ^ 2 ≤ x / ρ := (le_div_iff₀' hρ).mpr hz
        exact abs_le.mp (Real.abs_le_sqrt hz2)
      · intro hz
        have habs : |z| ≤ r := abs_le.mpr hz
        have h1 : |z| ≤ Real.sqrt (x / ρ) := habs
        have hsq : z ^ 2 ≤ x / ρ := by
          calc z ^ 2 = |z| ^ 2 := (sq_abs z).symm
            _ ≤ r ^ 2 :=
              sq_le_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_abs]; exact h1)
            _ = x / ρ := Real.sq_sqrt (by positivity)
        exact (le_div_iff₀' hρ).mp hsq
    rw [hpre, ← measureReal_def,
      TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one ((N : ℝ) * meanX) hv_ne
        (by linarith [Real.sqrt_nonneg (x / ρ)]) Set.Ioo_subset_Icc_self Set.Subset.rfl]
    rw [opsLargeNCDF_def, gaussianQ_eq_one_sub_cdf, gaussianQ_eq_one_sub_cdf]
    have hvN_coe : (vN : ℝ) = (N : ℝ) * varX := rfl
    rw [hvN_coe]
    have h_upper : (r - (N : ℝ) * meanX) / Real.sqrt ((N : ℝ) * varX) =
        -(Real.sqrt ξ - Real.sqrt (x * s)) := by
      have hξ_sq : Real.sqrt ξ = (N : ℝ) * meanX / Real.sqrt ((N : ℝ) * varX) := by
        dsimp only [ξ]
        rw [opsLargeNNoncentrality_def]
        have hnum : (N : ℝ) * meanX ^ 2 / varX =
            ((N : ℝ) * meanX) ^ 2 / ((N : ℝ) * varX) := by
          field_simp [hN_pos.ne', hvar.ne']
        rw [hnum, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hxs_sq : Real.sqrt (x * s) = r / Real.sqrt ((N : ℝ) * varX) := by
        dsimp only [s, r]
        rw [opsLargeNScaleInv_def]
        have hnum : x * (1 / (ρ * (N : ℝ) * varX)) = (x / ρ) / ((N : ℝ) * varX) := by ring
        rw [hnum, Real.sqrt_div (by positivity)]
      rw [hξ_sq, hxs_sq]
      ring
    have h_lower : (-r - (N : ℝ) * meanX) / Real.sqrt ((N : ℝ) * varX) =
        -(Real.sqrt ξ + Real.sqrt (x * s)) := by
      have hξ_sq : Real.sqrt ξ = (N : ℝ) * meanX / Real.sqrt ((N : ℝ) * varX) := by
        dsimp only [ξ]
        rw [opsLargeNNoncentrality_def]
        have hnum : (N : ℝ) * meanX ^ 2 / varX =
            ((N : ℝ) * meanX) ^ 2 / ((N : ℝ) * varX) := by
          field_simp [hN_pos.ne', hvar.ne']
        rw [hnum, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hxs_sq : Real.sqrt (x * s) = r / Real.sqrt ((N : ℝ) * varX) := by
        dsimp only [s, r]
        rw [opsLargeNScaleInv_def]
        have hnum : x * (1 / (ρ * (N : ℝ) * varX)) = (x / ρ) / ((N : ℝ) * varX) := by ring
        rw [hnum, Real.sqrt_div (by positivity)]
      rw [hξ_sq, hxs_sq]
      ring
    rw [h_upper, h_lower, TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  have hlξ_coe : (lξ : ℝ) = ξ := rfl
  have h_nc : P.map (fun ω ↦ ρ * Ztilde ω ^ 2) =
      (TauCeti.Probability.noncentralChiSquaredMeasure 1 lξ).map
        (fun u : ℝ ↦ s⁻¹ * u) := by
    let sqFn : ℝ → ℝ := fun w ↦ w ^ 2
    have hsq_meas : Measurable sqFn := measurable_id.pow_const 2
    let μW2 : Measure ℝ := (gaussianReal (Real.sqrt ξ) 1).map sqFn
    let _ := TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_one lξ
    have h_std_nc : μW2 = TauCeti.Probability.noncentralChiSquaredMeasure 1 lξ := by
      apply Measure.ext_of_charFun
      ext t
      let g : ℂ → ℂ := fun z ↦
        (1 - 2 * z) ^ (-(1 : ℂ) / 2) * Complex.exp ((ξ : ℂ) * z / (1 - 2 * z))
      have hg_ana : AnalyticOnNhd ℂ g {z : ℂ | z.re ∈ Set.Iio (1 / 2)} := by
        apply DifferentiableOn.analyticOnNhd _ (isOpen_Iio.preimage Complex.continuous_re)
        intro z hz
        have hz' : z.re < 1 / 2 := hz
        have hre : 0 < (1 - 2 * z).re := by
          simp only [Complex.sub_re, Complex.one_re, Complex.mul_re]
          norm_num
          linarith
        have hslit : 1 - 2 * z ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl hre)
        have hne : 1 - 2 * z ≠ 0 := Complex.ne_zero_of_re_pos hre
        exact (((by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - 2 * z) z).cpow_const hslit).mul
          (Complex.differentiableAt_exp.comp z
            ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ (ξ : ℂ) * z) z).div
              (by fun_prop) hne))).differentiableWithinAt
      have hsub : Set.Iio (1 / 2) ⊆ integrableExpSet id μW2 := by
        intro u hu
        have hu' : u < 2⁻¹ := by simpa only [Set.mem_Iio, one_div] using hu
        change Integrable (fun x : ℝ ↦ Real.exp (u * x))
          ((gaussianReal (Real.sqrt ξ) 1).map sqFn)
        rw [integrable_map_measure
          (by fun_prop : Measurable (fun x : ℝ ↦ Real.exp (u * x))).aestronglyMeasurable
          hsq_meas.aemeasurable]
        have h_shift : gaussianReal (Real.sqrt ξ) 1 =
            (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt ξ + x) := by
          rw [gaussianReal_map_const_add, zero_add]
        rw [h_shift, integrable_map_measure
          (by fun_prop : Measurable ((fun x : ℝ ↦ Real.exp (u * x)) ∘ sqFn)).aestronglyMeasurable
          (measurable_const_add _).aemeasurable]
        change Integrable (fun x : ℝ ↦ Real.exp (u * (Real.sqrt ξ + x) ^ 2)) (gaussianReal 0 1)
        by_cases hu0 : u ≤ 0
        · refine Integrable.mono' (integrable_const (1 : ℝ))
            (by fun_prop : Measurable
              (fun x : ℝ ↦ Real.exp (u * (Real.sqrt ξ + x) ^ 2))).aestronglyMeasurable
            (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hu0 (sq_nonneg _))
        · push Not at hu0
          let c : ℝ := (u + 2⁻¹) / 2
          have hc_lt : c < 2⁻¹ := by dsimp only [c]; linarith
          have hcu : 0 < c - u := by dsimp only [c]; linarith
          have hint_c : Integrable (fun x : ℝ ↦ Real.exp (c * x ^ 2)) (gaussianReal 0 1) := by
            have h := (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff
              (w := 1) (t := c)).mpr (by linarith)
            simpa only [integrableExpSet, Set.mem_ofPred_eq, one_mul] using h
          let K : ℝ := Real.exp (u * c * (Real.sqrt ξ) ^ 2 / (c - u))
          refine Integrable.mono' (hint_c.const_mul K)
            (by fun_prop : Measurable
              (fun x : ℝ ↦ Real.exp (u * (Real.sqrt ξ + x) ^ 2))).aestronglyMeasurable
            (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          dsimp only [K]
          rw [← Real.exp_add, Real.exp_le_exp]
          have hsq : 0 ≤ ((c - u) * x - u * Real.sqrt ξ) ^ 2 := sq_nonneg _
          have h_alg : (c - u) * (u * (Real.sqrt ξ + x) ^ 2) ≤
              (c - u) * (u * c * (Real.sqrt ξ) ^ 2 / (c - u) + c * x ^ 2) := by
            have hdiv : (c - u) * (u * c * (Real.sqrt ξ) ^ 2 / (c - u)) =
                u * c * (Real.sqrt ξ) ^ 2 := mul_div_cancel₀ _ hcu.ne'
            linarith
          exact le_of_mul_le_mul_left h_alg hcu
      have hEq := TauCeti.eqOn_complexMGF_of_eqOn_mgf isOpen_Iio (convex_Iio (1 / 2)) hsub hg_ana
        (fun u hu ↦ by
          have hu' : u < 2⁻¹ := by simpa only [Set.mem_Iio, one_div] using hu
          change g u = mgf id ((gaussianReal (Real.sqrt ξ) 1).map sqFn) u
          rw [mgf_map hsq_meas.aemeasurable
            (by fun_prop : Measurable (fun ω : ℝ ↦ Real.exp (u * id ω))).aestronglyMeasurable]
          have h_id_sq : (id ∘ sqFn) = fun w : ℝ ↦ w ^ 2 := rfl
          rw [h_id_sq, TauCeti.Probability.mgf_sq_gaussianReal_one (Real.sqrt ξ) hu',
            Real.sq_sqrt hξ_nonneg]
          have hb : 0 ≤ 1 - 2 * u := by linarith
          dsimp only [g]
          rw [Complex.ofReal_mul, Complex.ofReal_cpow hb]
          push_cast
          simp only [neg_div])
      have hit : (t : ℂ) * Complex.I ∈ {z : ℂ | z.re ∈ Set.Iio (1 / 2)} := by simp
      have h := hEq hit
      rw [complexMGF_id_mul_I] at h
      rw [h, TauCeti.Probability.charFun_noncentralChiSquaredMeasure zero_le_one lξ t, hlξ_coe]
      dsimp only [g]
      push_cast
      ring_nf
    rw [h_law_Z, ← h_std_nc]
    have hZ_scale : gaussianReal ((N : ℝ) * meanX) vN =
        (gaussianReal (Real.sqrt ξ) 1).map (fun w : ℝ ↦ Real.sqrt ((N : ℝ) * varX) * w) := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · dsimp only [ξ]
        rw [opsLargeNNoncentrality_def]
        have hnum : (N : ℝ) * meanX ^ 2 / varX =
            ((N : ℝ) * meanX) ^ 2 / ((N : ℝ) * varX) := by
          field_simp [hN_pos.ne', hvar.ne']
        rw [hnum, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
        have hsq_ne : Real.sqrt ((N : ℝ) * varX) ≠ 0 :=
          Real.sqrt_ne_zero'.mpr (mul_pos hN_pos hvar)
        field_simp [hsq_ne]
      · rw [mul_one]
        exact Subtype.ext (Real.sq_sqrt (by positivity)).symm
    change Measure.map (fun z : ℝ ↦ ρ * z ^ 2) (gaussianReal ((N : ℝ) * meanX) vN) =
      Measure.map (fun u : ℝ ↦ s⁻¹ * u)
        ((gaussianReal (Real.sqrt ξ) 1).map sqFn)
    rw [hZ_scale, Measure.map_map hm_sq (measurable_const_mul _)]
    symm
    rw [Measure.map_map (measurable_const_mul s⁻¹) hsq_meas]
    congr 1
    ext w
    dsimp only [Function.comp_apply, sqFn, s]
    rw [opsLargeNScaleInv_def, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨h_cdf, ?_, ?_⟩
  · intro t
    rw [h_nc, charFun_apply_real,
      integral_map (measurable_const_mul s⁻¹).aemeasurable (by fun_prop)]
    have h_cf_arg :
        ∫ x, Complex.exp ((t : ℂ) * ((s⁻¹ * x : ℝ) : ℂ) * Complex.I)
          ∂TauCeti.Probability.noncentralChiSquaredMeasure 1 lξ =
        charFun (TauCeti.Probability.noncentralChiSquaredMeasure 1 lξ) (s⁻¹ * t) := by
      rw [charFun_apply_real]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      push_cast
      ring_nf
    rw [h_cf_arg,
      TauCeti.Probability.charFun_noncentralChiSquaredMeasure zero_le_one lξ (s⁻¹ * t),
      hlξ_coe, opsLargeNCharFun_def]
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hbase : 1 - 2 * Complex.I * ((s⁻¹ * t : ℝ) : ℂ) =
        1 - 2 * Complex.I * (t : ℂ) / (s : ℂ) := by
      push_cast
      field_simp [hsC]
    have hexp : ((ξ : ℂ) * Complex.I * ((s⁻¹ * t : ℝ) : ℂ) /
          (1 - 2 * Complex.I * ((s⁻¹ * t : ℝ) : ℂ))) =
        -((ξ : ℂ) * (t : ℂ) / (Complex.I * (s : ℂ) + 2 * (t : ℂ))) := by
      have hden1 : 1 - 2 * Complex.I * ((s⁻¹ * t : ℝ) : ℂ) =
          (s - 2 * Complex.I * t) / (s : ℂ) := by
        push_cast; field_simp [hsC]
      have hden2 : Complex.I * (s : ℂ) + 2 * (t : ℂ) =
          Complex.I * ((s : ℂ) - 2 * Complex.I * (t : ℂ)) := by
        calc
          Complex.I * (s : ℂ) + 2 * (t : ℂ)
            = Complex.I * (s : ℂ) - 2 * (Complex.I * Complex.I) * (t : ℂ) := by
              rw [Complex.I_mul_I]; ring
          _ = Complex.I * ((s : ℂ) - 2 * Complex.I * (t : ℂ)) := by ring
      by_cases hst : (s : ℂ) - 2 * Complex.I * (t : ℂ) = 0
      · have him := congrArg Complex.im hst
        simp at him
        simp [him]
      · rw [hden1, hden2]
        have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
        push_cast
        field_simp [hsC, hst, hI]
        rw [Complex.I_sq]
        ring
    rw [hexp, hbase, mul_comm]
    congr 1
    norm_num
  · have h_int_map : ∫ ω, ρ * Ztilde ω ^ 2 ∂P = ∫ x, x ∂(P.map (fun ω ↦ ρ * Ztilde ω ^ 2)) := by
      symm
      exact integral_map (hm_sq.comp_aemeasurable hZ.aemeasurable) aestronglyMeasurable_id
    rw [h_int_map, h_nc]
    change ∫ x, id x ∂((TauCeti.Probability.noncentralChiSquaredMeasure 1 lξ).map
      (fun u : ℝ ↦ s⁻¹ * u)) = _
    rw [integral_map (measurable_const_mul s⁻¹).aemeasurable aestronglyMeasurable_id]
    dsimp only [id_eq]
    rw [integral_const_mul,
      TauCeti.Probability.integral_id_noncentralChiSquaredMeasure zero_le_one lξ, hlξ_coe]
    dsimp only [s, ξ]
    rw [opsLargeNScaleInv_def, opsLargeNNoncentrality_def]
    have h1 : (1 / (ρ * (N : ℝ) * varX))⁻¹ = ρ * (N : ℝ) * varX := by field_simp
    rw [h1]
    field_simp [hvar.ne']
    ring

/-- Erratum counterexample (`RISCOMMLsubmitted.tex:190`): the prose describes
$N\rho(\mathbb{E}^2\langle\tilde{Z}\rangle N + \mathrm{var}\{\tilde{Z}\})$ as the `"mean of Z^2"`
rather than the mean of $Z = \rho\tilde{Z}^2$. For $N = 1$, $\rho = 1$, $\mu = 1$, $\sigma^2 = 1$,
and $\tilde{Z} \sim \mathcal{N}(1, 1)$, we have $\mathbb{E}[Z] = 2$ whereas
$\mathbb{E}[Z^2] = 10 \ne 2$. -/
theorem opsLargeN_mean_sq_ne_mean :
    (∫ z : ℝ, (1 * z ^ 2) ∂gaussianReal 1 1 =
        ((1 : ℕ) : ℝ) * 1 * (((1 : ℕ) : ℝ) * (1 : ℝ) ^ 2 + 1)) ∧
      (∫ z : ℝ, (1 * z ^ 2) ^ 2 ∂gaussianReal 1 1 = 10) ∧
      (∫ z : ℝ, (1 * z ^ 2) ^ 2 ∂gaussianReal 1 1 ≠
        ((1 : ℕ) : ℝ) * 1 * (((1 : ℕ) : ℝ) * (1 : ℝ) ^ 2 + 1)) := by
  have heq : gaussianReal ((1 : ℕ) * (1 : ℝ)) ⟨(1 : ℕ) * 1, by positivity⟩ =
      gaussianReal 1 1 := by
    congr 1
    · norm_num
    · apply NNReal.eq
      change (((1 : ℕ) : ℝ) * 1) = 1
      norm_num
  have hlaw : HasLaw (fun z : ℝ ↦ z)
      (gaussianReal ((1 : ℕ) * (1 : ℝ)) ⟨(1 : ℕ) * 1, by positivity⟩) (gaussianReal 1 1) := by
    rw [heq]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have hmean : ∫ z : ℝ, (1 * z ^ 2) ∂gaussianReal 1 1 =
      ((1 : ℕ) : ℝ) * 1 * (((1 : ℕ) : ℝ) * (1 : ℝ) ^ 2 + 1) :=
    (opsLargeN_gaussian_sq_law (N := 1) le_rfl
      zero_lt_one zero_le_one zero_lt_one hlaw).2.2
  have hmap_shift : gaussianReal (1 : ℝ) 1 = (gaussianReal 0 1).map (fun x : ℝ ↦ x + 1) := by
    rw [gaussianReal_map_add_const 1, zero_add]
  have hodd : ∀ k : ℕ, ∫ x : ℝ, x ^ (2 * k + 1) ∂gaussianReal 0 1 = 0 := by
    intro k
    have hneg : (gaussianReal (0 : ℝ) 1).map Neg.neg = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg, neg_zero]
    have hm_map := integral_map (f := fun x : ℝ ↦ x ^ (2 * k + 1))
      measurable_neg.aemeasurable
      (measurable_id.pow_const (2 * k + 1)).aestronglyMeasurable (μ := gaussianReal 0 1)
    have h_int : ∫ x : ℝ, x ^ (2 * k + 1) ∂gaussianReal 0 1 =
        ∫ x : ℝ, (-x) ^ (2 * k + 1) ∂gaussianReal 0 1 := by
      conv_lhs => rw [← hneg]
      exact hm_map
    have h_neg_fun : (fun x : ℝ ↦ (-x) ^ (2 * k + 1)) = fun x : ℝ ↦ -(x ^ (2 * k + 1)) := by
      ext x
      rw [Odd.neg_pow ⟨k, rfl⟩]
    rw [h_neg_fun, integral_neg] at h_int
    linarith
  have h_sq_mean : ∫ z : ℝ, (1 * z ^ 2) ^ 2 ∂gaussianReal 1 1 = 10 := by
    have hm_shift := integral_map (f := fun z : ℝ ↦ (1 * z ^ 2) ^ 2)
      (measurable_add_const 1).aemeasurable
      (by fun_prop : Measurable fun z : ℝ ↦ (1 * z ^ 2) ^ 2).aestronglyMeasurable
      (μ := gaussianReal 0 1)
    rw [hmap_shift, hm_shift]
    have hexpand : (fun x : ℝ ↦ (1 * (x + 1) ^ 2) ^ 2) =
        fun x : ℝ ↦ x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 4 * x + 1 := by
      ext x; ring
    rw [hexpand]
    have hi0 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gaussianReal 0 1) := integrable_const 1
    have hi1 : Integrable (fun x : ℝ ↦ 4 * x) (gaussianReal 0 1) :=
      (TauCeti.integrable_pow_gaussianReal 0 1 1).congr (ae_of_all _ fun x ↦ by simp)
        |>.const_mul 4
    have hi2 : Integrable (fun x : ℝ ↦ 6 * x ^ 2) (gaussianReal 0 1) :=
      (TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul 6
    have hi3 : Integrable (fun x : ℝ ↦ 4 * x ^ 3) (gaussianReal 0 1) :=
      (TauCeti.integrable_pow_gaussianReal 0 1 3).const_mul 4
    have hi4 : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) :=
      TauCeti.integrable_pow_gaussianReal 0 1 4
    rw [integral_add (f := fun x ↦ x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 + 4 * x) (g := fun _ ↦ 1)
        (((hi4.add hi3).add hi2).add hi1) hi0,
      integral_add (f := fun x ↦ x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2) (g := fun x ↦ 4 * x)
        ((hi4.add hi3).add hi2) hi1,
      integral_add (f := fun x ↦ x ^ 4 + 4 * x ^ 3) (g := fun x ↦ 6 * x ^ 2)
        (hi4.add hi3) hi2,
      integral_add hi4 hi3,
      integral_const_mul, integral_const_mul, integral_const_mul]
    have hm4 : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
      simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
    have hm2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
      simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 1
    have hm3 : ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1 = 0 := hodd 1
    have hm1' : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := by simp
    have hm0 : ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 = 1 := by simp
    rw [hm4, hm3, hm2, hm1', hm0]
    norm_num
  refine ⟨hmean, h_sq_mean, ?_⟩
  rw [h_sq_mean]
  norm_num

end

end Papers.arxiv_2309_11893
