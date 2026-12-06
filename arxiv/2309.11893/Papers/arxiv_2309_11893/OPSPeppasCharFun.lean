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

public import Papers.arxiv_2309_11893.OPSSNRStatistics
public import Papers.arxiv_2309_11893.RPSSNRStatistics
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PfaffExtension
import Mathlib.Algebra.Polynomial.Smeval
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Peppas's Hypergeometric Double Nakagami-$m$ Characteristic Function

This module formalizes Peppas's Gauss hypergeometric ${}_2F_1$ representation for the double
Nakagami-$m$ characteristic function $\Psi_{X_n}(t)$ of Section III
(`RISCOMMLsubmitted.tex:159-170`, unnumbered display after Eq. (9)) of Selimis, Peppas,
Alexandropoulos, and Lazarakis, *On the Performance Analysis of RIS-Empowered Communications Over
Nakagami-$m$ Fading* (`arXiv:2309.11893v1`), proved under standard Lean axioms via
polar-coordinate Laplace transforms, Pfaff analytic continuation, and Abel regularization.

## Main declarations

- `peppasDoubleNakagamiCharFun`, `peppasDoubleNakagamiCharFun_def`: Peppas's unnumbered ${}_2F_1$
  expression for $\Psi_{X_n}(t)$ (after Eq. (9)).
- `summable_peppasDoubleNakagamiCharFun_series`: Absolute summability of the ${}_2F_1$ series on
  the unit-circle locus $\|Z(t)\| = 1$ whenever $0 < m_{h_n} < m_{g_n}$.
- `tendsto_peppasDoubleNakagamiCharFun_abel`: Abel regularization ($\varepsilon - \jmath t$ as
  $\varepsilon \to 0^+$) converging to `doubleNakagamiCharFun` for all $m_{h_n}, m_{g_n} > 0$.
- `peppasDoubleNakagamiCharFun_eq_doubleNakagamiCharFun`: Exact agreement of
  `peppasDoubleNakagamiCharFun` with `doubleNakagamiCharFun` for all $0 < m_{h_n} < m_{g_n}$.

## Source correspondence

- Section III (`RISCOMMLsubmitted.tex:159-170`), unnumbered display after Eq. (9):
  `peppasDoubleNakagamiCharFun`, `summable_peppasDoubleNakagamiCharFun_series`,
  `tendsto_peppasDoubleNakagamiCharFun_abel`,
  `peppasDoubleNakagamiCharFun_eq_doubleNakagamiCharFun`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_11893

open MeasureTheory ProbabilityTheory Set Real Finset Filter
open scoped NNReal Nat Topology

public section

/-! ### Peppas's Hypergeometric Formula and Abel Regularization -/

/-- Peppas's ${}_2F_1$ formula (Section III, unnumbered display after Eq. (9)) for the double
Nakagami-$m$ characteristic function:
$\frac{(16/\Lambda_n)^{m_{h_n}} \Gamma(m_{h_n}+0.5)\Gamma(m_{g_n}+0.5)}
{\sqrt{\pi}(-\jmath t + 2/\sqrt{\Lambda_n})^{2m_{h_n}}\Gamma(m_{h_n}+m_{g_n}+0.5)}
{}_2F_1\!\left(2m_{h_n}, m_{h_n}-m_{g_n}+0.5; m_{h_n}+m_{g_n}+0.5;
\frac{-\jmath t - 2/\sqrt{\Lambda_n}}{-\jmath t + 2/\sqrt{\Lambda_n}}\right)$.
Note that on the real frequency axis $\|Z(t)\| = 1$: when $m_{h_n} < m_{g_n}$ the series
converges absolutely to `doubleNakagamiCharFun`, whereas when $m_{h_n} \ge m_{g_n}$ it lies
outside the absolute-convergence locus of Mathlib's `ordinaryHypergeometric` `tsum` (which
evaluates to `0`), so Abel regularization ($\varepsilon - \jmath t$ as $\varepsilon \to 0^+$) or
`doubleNakagamiCharFun` is required. -/
@[expose, nolint defsWithUnderscore]
noncomputable def peppasDoubleNakagamiCharFun (mH mG ΩH ΩG t : ℝ) : ℂ :=
  let Λ := doubleNakagamiScale mH mG ΩH ΩG
  let invSqrtΛ : ℂ := ((2 / Real.sqrt Λ : ℝ) : ℂ)
  let denom : ℂ := -(Complex.I * (t : ℂ)) + invSqrtΛ
  let zArg : ℂ := (-(Complex.I * (t : ℂ)) - invSqrtΛ) / denom
  let prefactor : ℂ :=
    (((16 / Λ) ^ mH * Real.Gamma (mH + 0.5) * Real.Gamma (mG + 0.5) /
      (Real.sqrt Real.pi * Real.Gamma (mH + mG + 0.5)) : ℝ) : ℂ) /
      (denom ^ ((2 * mH : ℝ) : ℂ))
  prefactor *
    ordinaryHypergeometric ((2 * mH : ℝ) : ℂ) ((mH - mG + 0.5 : ℝ) : ℂ)
      ((mH + mG + 0.5 : ℝ) : ℂ) zArg

/-- Unfolding lemma for `peppasDoubleNakagamiCharFun`. -/
theorem peppasDoubleNakagamiCharFun_def (mH mG ΩH ΩG t : ℝ) :
    peppasDoubleNakagamiCharFun mH mG ΩH ΩG t =
      let Λ := doubleNakagamiScale mH mG ΩH ΩG
      let invSqrtΛ : ℂ := ((2 / Real.sqrt Λ : ℝ) : ℂ)
      let denom : ℂ := -(Complex.I * (t : ℂ)) + invSqrtΛ
      let zArg : ℂ := (-(Complex.I * (t : ℂ)) - invSqrtΛ) / denom
      let prefactor : ℂ :=
        (((16 / Λ) ^ mH * Real.Gamma (mH + 0.5) * Real.Gamma (mG + 0.5) /
          (Real.sqrt Real.pi * Real.Gamma (mH + mG + 0.5)) : ℝ) : ℂ) /
          (denom ^ ((2 * mH : ℝ) : ℂ))
      prefactor *
        ordinaryHypergeometric ((2 * mH : ℝ) : ℂ) ((mH - mG + 0.5 : ℝ) : ℂ)
          ((mH + mG + 0.5 : ℝ) : ℂ) zArg :=
  rfl

/-- Absolute summability of the Gauss hypergeometric series in `peppasDoubleNakagamiCharFun` on
the unit-circle locus `‖zArg‖ = 1` whenever `0 < mH` and `mH < mG`. -/
theorem summable_peppasDoubleNakagamiCharFun_series {mH mG ΩH ΩG : ℝ}
    (hmH : 0 < mH) (hmg : mH < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG) (t : ℝ) :
    let Λ := doubleNakagamiScale mH mG ΩH ΩG
    let invSqrtΛ : ℂ := ((2 / Real.sqrt Λ : ℝ) : ℂ)
    let denom : ℂ := -(Complex.I * (t : ℂ)) + invSqrtΛ
    let zArg : ℂ := (-(Complex.I * (t : ℂ)) - invSqrtΛ) / denom
    Summable (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient ((2 * mH : ℝ) : ℂ) ((mH - mG + 0.5 : ℝ) : ℂ)
        ((mH + mG + 0.5 : ℝ) : ℂ) n * zArg ^ n) := by
  intro Λ invSqrtΛ denom zArg
  have hΛ : 0 < Λ := doubleNakagamiScale_pos hmH (hmH.trans hmg) hΩH hΩG
  have ha : (0 : ℝ) < 2 / Real.sqrt Λ := by positivity
  have hdenom_ne : denom ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [denom, invSqrtΛ, Complex.add_re, Complex.neg_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      Complex.zero_re] at hre
    linarith
  have hz_norm : ‖zArg‖ = 1 := by
    dsimp [zArg, denom, invSqrtΛ]
    rw [norm_div, show -(Complex.I * (t : ℂ)) - ((2 / Real.sqrt Λ : ℝ) : ℂ) =
      -starRingEnd ℂ (-(Complex.I * (t : ℂ)) + ((2 / Real.sqrt Λ : ℝ) : ℂ)) by
        apply Complex.ext <;> simp, norm_neg, Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr hdenom_ne)]
  have hc : ∀ n : ℕ, ((mH + mG + 0.5 : ℝ) : ℂ) + n ≠ 0 := fun n h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcab : 0 < (((mH + mG + 0.5 : ℝ) : ℂ) - ((2 * mH : ℝ) : ℂ) -
      ((mH - mG + 0.5 : ℝ) : ℂ)).re := by simp only [Complex.sub_re, Complex.ofReal_re]; linarith
  refine Summable.of_norm ?_
  simpa only [norm_mul, norm_pow, hz_norm, one_pow, mul_one] using
    Complex.summable_norm_ordinaryHypergeometricCoefficient hc hcab

private lemma gamma_add_nat_eq_pochhammer_mul_peppas {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.Gamma (x + (k : ℝ)) = (ascPochhammer ℝ k).eval x * Real.Gamma x := by
  induction k with
  | zero => simp
  | succ j ih =>
    have hpos : 0 < x + (j : ℝ) := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hpos.ne', ih, ascPochhammer_succ_eval]
    ring

private lemma integral_nakagamiMeasure_eq_peppas {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m Ω : ℝ} (f : ℝ → E) :
    ∫ x : ℝ, f x ∂(TauCeti.Probability.nakagamiMeasure m Ω) =
      ∫ x : ℝ, TauCeti.Probability.nakagamiPDFReal m Ω x • f x := by
  rw [TauCeti.Probability.nakagamiMeasure_eq_withDensity m Ω,
    integral_withDensity_eq_integral_toReal_smul (TauCeti.Probability.measurable_nakagamiPDF m Ω)
      (ae_of_all _ fun x ↦ by simp [TauCeti.Probability.nakagamiPDF_eq_ofReal])]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [TauCeti.Probability.toReal_nakagamiPDF])

private lemma smeval_descPochhammer_neg (a : ℝ) (n : ℕ) :
    (descPochhammer ℤ n).smeval (-a) = (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, ascPochhammer_succ_eval, ih]; ring

private lemma ring_choose_add_sub_one_eq (a : ℝ) (n : ℕ) :
    Ring.choose (a + (n : ℝ) - 1) n = (ascPochhammer ℝ n).eval a / (n.factorial : ℝ) := by
  have h := Ring.choose_neg a n
  rw [Ring.choose_eq_smul, smeval_descPochhammer_neg, smul_eq_mul, Units.smul_def, zsmul_eq_mul,
    Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  have h1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hmul := congrArg ((-1 : ℝ) ^ n * ·) h
  rw [show (-1 : ℝ) ^ n * ((n.factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval a)) =
      ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((ascPochhammer ℝ n).eval a / (n.factorial : ℝ)) by ring,
    h1, one_mul, ← mul_assoc, h1, one_mul] at hmul
  exact hmul.symm

private lemma pochhammer_two_mul_eval (s : ℝ) (k : ℕ) :
    (ascPochhammer ℝ (2 * k)).eval (2 * s) =
      (4 : ℝ) ^ k * (ascPochhammer ℝ k).eval s * (ascPochhammer ℝ k).eval (s + 1 / 2) := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast; ring

private lemma gamma_ratio_duplication {mH mG : ℝ} (hmH : 0 < mH) (hmG : 0 < mG) :
    (2 * Real.Gamma (mH + mG) / (Real.Gamma mH * Real.Gamma mG)) *
        ProbabilityTheory.beta (2 * mG) (2 * mH) =
      Real.Gamma (mH + 1 / 2) * Real.Gamma (mG + 1 / 2) /
        (Real.sqrt Real.pi * Real.Gamma (mH + mG + 1 / 2)) := by
  rw [ProbabilityTheory.beta, show 2 * mG + 2 * mH = 2 * (mH + mG) by ring,
    Real.Gamma_two_mul_eq mH, Real.Gamma_two_mul_eq mG, Real.Gamma_two_mul_eq (mH + mG),
    Real.Gamma_one_half_eq]
  have hpow : (2 : ℝ) ^ (2 * mG - 1) * (2 : ℝ) ^ (2 * mH - 1) =
      2⁻¹ * (2 : ℝ) ^ (2 * (mH + mG) - 1) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_neg_one, ← Real.rpow_add two_pos]; congr 1; ring
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hGH : Real.Gamma mH ≠ 0 := (Real.Gamma_pos_of_pos hmH).ne'
  have hGG : Real.Gamma mG ≠ 0 := (Real.Gamma_pos_of_pos hmG).ne'
  have hGHG : Real.Gamma (mH + mG) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGHGs : Real.Gamma (mH + mG + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h2p : (2 : ℝ) ^ (2 * (mH + mG) - 1) ≠ 0 := by positivity
  field_simp [hpi, hGH, hGG, hGHG, hGHGs, h2p]
  rw [mul_assoc, hpow]; ring

private lemma scale_nakagamiPDFReal {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) (x : ℝ) :
    let s := Real.sqrt (Ω / m)
    s * TauCeti.Probability.nakagamiPDFReal m Ω (s * x) =
      if 0 < x then (2 / Real.Gamma m) * x ^ (2 * m - 1) * Real.exp (-x ^ 2) else 0 := by
  intro s
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  split_ifs with hx
  · rw [TauCeti.Probability.nakagamiPDFReal_of_pos hm hΩ (mul_pos hs hx),
      Real.mul_rpow hs.le hx.le]
    have hsq : (m / Ω) * (s * x) ^ 2 = x ^ 2 := by
      dsimp only [s]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hm.ne', hΩ.ne']
    have hpow : (m / Ω) ^ m * s ^ (2 * m - 1) * s = 1 := by
      rw [mul_assoc, ← rpow_add_one hs.ne', show 2 * m - 1 + 1 = 2 * m by ring,
        show s ^ (2 * m) = (s ^ (2 : ℝ)) ^ m by rw [← rpow_mul hs.le], rpow_two,
        show s ^ 2 = Ω / m by dsimp only [s]; exact Real.sq_sqrt (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity),
        show (m / Ω) * (Ω / m) = 1 by field_simp [hm.ne', hΩ.ne'], Real.one_rpow]
    rw [hsq]
    linear_combination (2 / Real.Gamma m * x ^ (2 * m - 1) * Real.exp (-x ^ 2)) * hpow
  · rw [TauCeti.Probability.nakagamiPDFReal_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hs.le (not_lt.mp hx)), mul_zero]

private lemma integral_nakagamiPDFReal_rescaled {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω)
    (g : ℝ → ℝ) :
    ∫ x : ℝ, TauCeti.Probability.nakagamiPDFReal m Ω x * g x =
      ∫ X : ℝ,
        (if 0 < X then (2 / Real.Gamma m) * X ^ (2 * m - 1) * Real.exp (-X ^ 2) else 0) *
          g (Real.sqrt (Ω / m) * X) := by
  set s := Real.sqrt (Ω / m); have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsc := Measure.integral_comp_mul_left
    (fun x ↦ TauCeti.Probability.nakagamiPDFReal m Ω x * g x) s
  rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hs)] at hsc
  have h1 : ∫ x : ℝ, TauCeti.Probability.nakagamiPDFReal m Ω x * g x =
      ∫ X : ℝ, s * TauCeti.Probability.nakagamiPDFReal m Ω (s * X) * g (s * X) := by
    rw [← mul_inv_cancel_left₀ hs.ne' (∫ x, _), ← hsc, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun X ↦ by ring)
  rw [h1]
  refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
  dsimp only [s]
  rw [scale_nakagamiPDFReal hm hΩ X]

private lemma nakagami_laplace_polar {mH mG ΩH ΩG u : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG) (hu : 0 < u) :
    let a := 2 / Real.sqrt (doubleNakagamiScale mH mG ΩH ΩG)
    ∫ p : ℝ × ℝ, Real.exp (-u * (p.1 * p.2))
      ∂((TauCeti.Probability.nakagamiMeasure mH ΩH).prod
        (TauCeti.Probability.nakagamiMeasure mG ΩG)) =
      (2 * Real.Gamma (mH + mG) / (Real.Gamma mH * Real.Gamma mG)) *
        ∫ r in Ioi (0 : ℝ),
          r ^ (2 * mG - 1) * (1 + 2 * (u / a) * r + r ^ 2) ^ (-(mH + mG)) := by
  intro a
  have hΛ : 0 < doubleNakagamiScale mH mG ΩH ΩG := doubleNakagamiScale_pos hmH hmG hΩH hΩG
  have ha : 0 < a := by positivity
  let μH := TauCeti.Probability.nakagamiMeasure mH ΩH
  let μG := TauCeti.Probability.nakagamiMeasure mG ΩG
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hmH hΩH
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hmG hΩG
  let Q : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  let Fraw : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ (2 * mH - 1) * p.2 ^ (2 * mG - 1) *
    Real.exp (-(p.1 ^ 2 + p.2 ^ 2 + (2 * u / a) * p.1 * p.2))
  let F₀ : ℝ × ℝ → ℝ := Q.indicator Fraw
  have hF₀_nn : ∀ p : ℝ × ℝ, 0 ≤ F₀ p := fun p ↦ Set.indicator_apply_nonneg fun hp ↦
    mul_nonneg (mul_nonneg (rpow_nonneg hp.1.le _) (rpow_nonneg hp.2.le _)) (Real.exp_pos _).le
  have hF₀_meas : Measurable F₀ := (((measurable_fst.pow_const _).mul
    (measurable_snd.pow_const _)).mul (by fun_prop)).indicator
    (measurableSet_Ioi.prod measurableSet_Ioi)
  have hF₀_int : Integrable F₀ volume := by
    have hg : ∀ m : ℝ, 0 < m →
        Integrable ((Ioi (0 : ℝ)).indicator (fun x ↦ x ^ (2 * m - 1) * Real.exp (-x ^ 2)))
          volume := fun m hm ↦ (integrable_indicator_iff measurableSet_Ioi).mpr (by
      simpa using integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) one_pos (by linarith))
    refine ((hg mH hmH).mul_prod (hg mG hmG)).mono' hF₀_meas.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (hF₀_nn p)]; dsimp only [F₀]
    by_cases hp : p ∈ Q
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp.1, Set.indicator_of_mem hp.2]
      have hexp : Real.exp (-(p.1 ^ 2 + p.2 ^ 2 + (2 * u / a) * p.1 * p.2)) ≤
          Real.exp (-p.1 ^ 2) * Real.exp (-p.2 ^ 2) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith [mul_nonneg (mul_nonneg (div_pos (mul_pos two_pos hu) ha).le hp.1.le) hp.2.le]
      exact (mul_le_mul_of_nonneg_left hexp
        (mul_nonneg (rpow_nonneg hp.1.le _) (rpow_nonneg hp.2.le _))).trans_eq (by ring)
    · rw [Set.indicator_of_notMem hp]; simp only [Set.indicator_apply, Set.mem_Ioi]
      split_ifs <;> positivity
  have hintP : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-u * (p.1 * p.2))) (μH.prod μG) := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (TauCeti.Probability.ae_pos_nakagamiMeasure mH ΩH), Measure.quasiMeasurePreserving_snd.ae
      (TauCeti.Probability.ae_pos_nakagamiMeasure mG ΩG)] with p hp1 hp2
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; nlinarith [mul_pos hp1 hp2]
  have hP_eq_F₀ : ∫ p : ℝ × ℝ, Real.exp (-u * (p.1 * p.2)) ∂(μH.prod μG) =
      (4 / (Real.Gamma mH * Real.Gamma mG)) * ∫ p : ℝ × ℝ, F₀ p := by
    let sH := Real.sqrt (ΩH / mH); let sG := Real.sqrt (ΩG / mG)
    have hsHG : sH * sG = 2 / a := by
      dsimp only [a, sH, sG]; rw [doubleNakagamiScale_def, ← Real.sqrt_mul (by positivity),
        show (ΩH / mH) * (ΩG / mG) = (ΩH * ΩG) / (mH * mG) by ring, div_div_cancel₀]; positivity
    rw [integral_prod _ hintP]; dsimp only [μH, μG]
    simp_rw [integral_nakagamiMeasure_eq_peppas, smul_eq_mul,
      integral_nakagamiPDFReal_rescaled hmG hΩG]
    rw [integral_nakagamiPDFReal_rescaled hmH hΩH]
    conv_rhs => rw [Measure.volume_eq_prod ℝ ℝ, integral_prod _ hF₀_int]
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
    simp_rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun Y ↦ ?_)
    by_cases h : 0 < X ∧ 0 < Y
    · have hexp : Real.exp (-X ^ 2) * (Real.exp (-Y ^ 2) *
          Real.exp (-u * ((sH * X) * (sG * Y)))) =
          Real.exp (-(X ^ 2 + Y ^ 2 + (2 * u / a) * X * Y)) := by
        rw [← Real.exp_add, ← Real.exp_add,
          show -u * ((sH * X) * (sG * Y)) = -u * (sH * sG) * X * Y by ring, hsHG]; congr 1; ring
      simp only [h.1, h.2, ↓reduceIte]; dsimp only [F₀]
      rw [Set.indicator_of_mem (Set.mk_mem_prod h.1 h.2)]; dsimp only [Fraw]
      linear_combination (4 / (Real.Gamma mH * Real.Gamma mG) *
        (X ^ (2 * mH - 1) * Y ^ (2 * mG - 1))) * hexp
    · rcases not_and_or.mp h with hX | hY <;>
        simp [F₀, Q, show (X, Y) ∉ Q from fun hm ↦ h ⟨hm.1, hm.2⟩, *]
  have h_polar : ∫ p : ℝ × ℝ, F₀ p =
      (1 / 2 * Real.Gamma (mH + mG)) * ∫ r in Ioi (0 : ℝ),
        r ^ (2 * mG - 1) * (1 + 2 * (u / a) * r + r ^ 2) ^ (-(mH + mG)) := by
    let P₀ : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ (2 * (mH + mG) - 1) * (Real.cos p.2) ^ (2 * mH - 1) *
      (Real.sin p.2) ^ (2 * mG - 1) *
      Real.exp (-p.1 ^ 2 * (1 + (2 * u / a) * Real.sin p.2 * Real.cos p.2))
    let S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2)
    have hsub : S ⊆ polarCoord.target := fun p hp ↦ ⟨hp.1,
      lt_trans (neg_lt_zero.mpr Real.pi_pos) hp.2.1, hp.2.2.trans (by linarith [Real.pi_pos])⟩
    have h_polar_eq : (polarCoord.target).indicator (fun p ↦ p.1 • F₀ (polarCoord.symm p)) =
        S.indicator P₀ := by
      ext ⟨R, θ⟩; by_cases h1 : (R, θ) ∈ S
      · have hcos : 0 < Real.cos θ :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [h1.2.1, Real.pi_pos], h1.2.2⟩
        have hsin : 0 < Real.sin θ :=
          Real.sin_pos_of_pos_of_lt_pi h1.2.1 (h1.2.2.trans (by linarith [Real.pi_pos]))
        rw [Set.indicator_of_mem (hsub h1), Set.indicator_of_mem h1]; dsimp only [F₀, Fraw, P₀]
        rw [Set.indicator_of_mem (Set.mk_mem_prod (mul_pos h1.1 hcos) (mul_pos h1.1 hsin)),
          smul_eq_mul, polarCoord_symm_apply, Real.mul_rpow h1.1.le hcos.le,
          Real.mul_rpow h1.1.le hsin.le, show (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2 = R ^ 2
            by linear_combination R ^ 2 * Real.cos_sq_add_sin_sq θ,
          show -(R ^ 2 + (2 * u / a) * (R * Real.cos θ) * (R * Real.sin θ)) =
            -R ^ 2 * (1 + (2 * u / a) * Real.sin θ * Real.cos θ) by ring]
        have hR1 : R * (R ^ (2 * mH - 1) * R ^ (2 * mG - 1)) = R ^ (2 * (mH + mG) - 1) := by
          rw [← Real.rpow_add h1.1, mul_comm R, ← Real.rpow_add_one h1.1.ne']; congr 1; ring
        linear_combination (Real.cos θ ^ (2 * mH - 1) * Real.sin θ ^ (2 * mG - 1) *
          Real.exp (-R ^ 2 * (1 + (2 * u / a) * Real.sin θ * Real.cos θ))) * hR1
      · conv_rhs => rw [Set.indicator_of_notMem h1]
        by_cases hpt : (R, θ) ∈ polarCoord.target
        · rw [Set.indicator_of_mem hpt]
          have hnot : polarCoord.symm (R, θ) ∉ Q := fun ⟨hx, hy⟩ ↦ by
            rw [polarCoord_symm_apply] at hx hy; refine h1 ⟨hpt.1, ?_, ?_⟩
            · by_contra hle; exact (not_le_of_gt ((mul_pos_iff_of_pos_left hpt.1).mp hy))
                (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hle) hpt.2.1.le)
            · by_contra hle; exact (not_le_of_gt ((mul_pos_iff_of_pos_left hpt.1).mp hx))
                (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hle)
                  (hpt.2.2.le.trans (by linarith [Real.pi_pos])))
          dsimp only [F₀]; rw [Set.indicator_of_notMem hnot, smul_zero]
        · rw [Set.indicator_of_notMem hpt]
    have h_int_polar : IntegrableOn (fun p ↦ p.1 • F₀ (polarCoord.symm p)) polarCoord.target := by
      have hlin := (hasFiniteIntegral_iff_ofReal (ae_of_all _ hF₀_nn)).mp hF₀_int.2
      rw [← lintegral_comp_polarCoord_symm] at hlin
      refine (lintegral_ofReal_ne_top_iff_integrable (continuous_fst.aestronglyMeasurable.smul
        (hF₀_meas.comp continuous_polarCoord_symm.measurable).aestronglyMeasurable)
        (by filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
            exact mul_nonneg hp.1.le (hF₀_nn _))).mp (ne_of_lt (lt_of_le_of_lt
        (le_of_eq (setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ by
          change ENNReal.ofReal (p.1 * F₀ (polarCoord.symm p)) = _
          rw [ENNReal.ofReal_mul hp.1.le]; rfl)) hlin))
    have h_int_Q : IntegrableOn P₀ S := by
      rw [← integrable_indicator_iff (measurableSet_Ioi.prod measurableSet_Ioo)]
      have heq : S.indicator P₀ = S.indicator (fun p ↦ p.1 • F₀ (polarCoord.symm p)) := by
        ext p; by_cases hp : p ∈ S
        · have h := congrFun h_polar_eq p
          rw [Set.indicator_of_mem (hsub hp), Set.indicator_of_mem hp] at h
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, h]
        · simp [Set.indicator_of_notMem hp]
      rw [heq, integrable_indicator_iff (measurableSet_Ioi.prod measurableSet_Ioo)]
      exact h_int_polar.mono_set hsub
    have hswap := setIntegral_prod_swap (Ioo (0 : ℝ) (Real.pi / 2)) (Ioi (0 : ℝ))
      (fun q : ℝ × ℝ ↦ P₀ q.swap) (μ := volume) (ν := volume)
    simp only [Prod.swap_swap] at hswap
    rw [← integral_comp_polarCoord_symm F₀,
      ← integral_indicator polarCoord.open_target.measurableSet, h_polar_eq,
      integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo), Measure.volume_eq_prod ℝ ℝ,
      hswap]
    change (∫ z in Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Ioi (0 : ℝ),
      (P₀ ∘ Prod.swap) z ∂(volume.prod volume)) = _
    rw [setIntegral_prod _ h_int_Q.swap]
    change (∫ θ in Ioo (0 : ℝ) (Real.pi / 2), ∫ R in Ioi (0 : ℝ), P₀ (R, θ)) = _
    have h_inner_R : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
        (∫ R in Ioi (0 : ℝ), P₀ (R, θ)) = (1 / 2 * Real.Gamma (mH + mG)) *
          ((Real.cos θ) ^ (2 * mH - 1) * (Real.sin θ) ^ (2 * mG - 1) *
            (1 + (2 * u / a) * Real.sin θ * Real.cos θ) ^ (-(mH + mG))) := fun θ hθ ↦ by
      have hcos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hsin : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
      let b : ℝ := 1 + (2 * u / a) * Real.sin θ * Real.cos θ
      rw [show (fun R : ℝ ↦ P₀ (R, θ)) = fun R ↦
          ((Real.cos θ) ^ (2 * mH - 1) * (Real.sin θ) ^ (2 * mG - 1)) *
            (R ^ (2 * (mH + mG) - 1) * Real.exp (-b * R ^ (2 : ℝ))) by
            ext R; dsimp only [P₀, b]; rw [Real.rpow_two,
              show -R ^ 2 * (1 + 2 * u / a * Real.sin θ * Real.cos θ) =
                -(1 + 2 * u / a * Real.sin θ * Real.cos θ) * R ^ 2 by ring]; ring,
        integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow two_pos
          (by linarith : -1 < 2 * (mH + mG) - 1) (by positivity),
        show -((2 * (mH + mG) - 1) + 1) / 2 = -(mH + mG) by ring,
        show ((2 * (mH + mG) - 1) + 1) / 2 = mH + mG by ring]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo h_inner_R, integral_const_mul]; congr 1
    have himg : Real.arctan '' Ioi (0 : ℝ) = Ioo (0 : ℝ) (Real.pi / 2) := by
      ext θ; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
      exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ ⟨by simpa [Real.arctan_zero] using
          Real.arctan_lt_arctan_iff.mpr hr, Real.arctan_lt_pi_div_two r⟩,
        fun hθ ↦ ⟨Real.tan θ, Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2,
          Real.arctan_tan (by linarith [hθ.1, Real.pi_pos]) hθ.2⟩⟩
    rw [← himg, integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
      (fun r _ ↦ (Real.hasDerivAt_arctan r).hasDerivWithinAt) (Real.arctan_mono.monotoneOn _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hr2 : 0 < 1 + r ^ 2 := by positivity
    have hcos_eq : Real.cos (Real.arctan r) = (1 + r ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.cos_arctan, one_div, Real.sqrt_eq_rpow, Real.rpow_neg hr2.le]
    have hsin_eq : Real.sin (Real.arctan r) = r * (1 + r ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sin_arctan, div_eq_mul_inv, Real.sqrt_eq_rpow, Real.rpow_neg hr2.le]
    have hsin_cos : Real.sin (Real.arctan r) * Real.cos (Real.arctan r) = r / (1 + r ^ 2) := by
      rw [Real.sin_arctan, Real.cos_arctan, div_mul_div_comm, mul_one, Real.mul_self_sqrt hr2.le]
    have h1_arg : 1 + (2 * u / a) * Real.sin (Real.arctan r) * Real.cos (Real.arctan r) =
        (1 + 2 * (u / a) * r + r ^ 2) / (1 + r ^ 2) := by
      rw [mul_assoc, hsin_cos]; field_simp [hr2.ne']; ring
    rw [smul_eq_mul, h1_arg, hcos_eq, ← Real.rpow_mul hr2.le,
      show -(1 / 2 : ℝ) * (2 * mH - 1) = -(mH - 1 / 2) by ring, hsin_eq,
      Real.mul_rpow hr.le (Real.rpow_nonneg hr2.le _), ← Real.rpow_mul hr2.le,
      show -(1 / 2 : ℝ) * (2 * mG - 1) = -(mG - 1 / 2) by ring,
      Real.div_rpow (by positivity) hr2.le,
      div_eq_mul_inv ((1 + 2 * (u / a) * r + r ^ 2) ^ (-(mH + mG))),
      ← Real.rpow_neg hr2.le, neg_neg]
    have h1r_eq : (1 + r ^ 2)⁻¹ * ((1 + r ^ 2) ^ (-(mH - 1 / 2)) *
        (1 + r ^ 2) ^ (-(mG - 1 / 2)) * (1 + r ^ 2) ^ (mH + mG)) = 1 := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr2, ← Real.rpow_add hr2, ← Real.rpow_add hr2,
        show (-1 : ℝ) + (-(mH - 1 / 2) + -(mG - 1 / 2) + (mH + mG)) = 0 by ring, Real.rpow_zero]
    linear_combination r ^ (2 * mG - 1) * (1 + 2 * (u / a) * r + r ^ 2) ^ (-(mH + mG)) * h1r_eq
  rw [hP_eq_F₀, h_polar]
  field_simp [(Real.Gamma_pos_of_pos hmH).ne', (Real.Gamma_pos_of_pos hmG).ne']; ring

private lemma beta_hg_term_eval {mH mG : ℝ} (hmH : 0 < mH) (hmG : 0 < mG) (x : ℝ) (k : ℕ) :
    ((ascPochhammer ℝ k).eval (mH + mG) / (k.factorial : ℝ)) * (4 * x) ^ k *
      ∫ r in Ioi (0 : ℝ),
        r ^ (2 * mG + (k : ℝ) - 1) * (1 + r) ^ (-(2 * (mH + mG) + 2 * (k : ℝ))) =
      ProbabilityTheory.beta (2 * mG) (2 * mH) *
        (ordinaryHypergeometricCoefficient (2 * mH) (2 * mG) (mH + mG + 1 / 2) k * x ^ k) := by
  rw [show (fun r : ℝ ↦ r ^ (2 * mG + (k : ℝ) - 1) * (1 + r) ^ (-(2 * (mH + mG) + 2 * (k : ℝ)))) =
      fun r ↦ r ^ ((2 * mG + (k : ℝ)) - 1) *
        (1 + r) ^ (-((2 * mG + (k : ℝ)) + (2 * mH + (k : ℝ)))) by ext r; congr 2; ring,
    TauCeti.integral_rpow_mul_one_add_rpow (by positivity) (by positivity),
    ProbabilityTheory.beta, ProbabilityTheory.beta,
    show (2 * mG + (k : ℝ)) + (2 * mH + (k : ℝ)) = 2 * (mH + mG) + ((2 * k : ℕ) : ℝ) by
      push_cast; ring,
    show 2 * mG + 2 * mH = 2 * (mH + mG) by ring,
    gamma_add_nat_eq_pochhammer_mul_peppas (by positivity : 0 < 2 * mG) k,
    gamma_add_nat_eq_pochhammer_mul_peppas (by positivity : 0 < 2 * mH) k,
    gamma_add_nat_eq_pochhammer_mul_peppas (by positivity : 0 < 2 * (mH + mG)) (2 * k),
    pochhammer_two_mul_eval (mH + mG) k]
  simp only [ordinaryHypergeometricCoefficient]; rw [mul_pow]
  field_simp [(ascPochhammer_pos k (mH + mG) (by positivity)).ne',
    (ascPochhammer_pos k (mH + mG + 1 / 2) (by positivity)).ne',
    Nat.cast_ne_zero.mpr k.factorial_ne_zero, (by positivity : (4 : ℝ) ^ k ≠ 0),
    (Real.Gamma_pos_of_pos (by positivity : 0 < 2 * (mH + mG))).ne']

private lemma nakagami_laplace_eq_hg_real {mH mG ΩH ΩG u : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG)
    (hu1 : 2 / Real.sqrt (doubleNakagamiScale mH mG ΩH ΩG) / 2 < u)
    (hu2 : u < 3 * (2 / Real.sqrt (doubleNakagamiScale mH mG ΩH ΩG)) / 2) :
    let a := 2 / Real.sqrt (doubleNakagamiScale mH mG ΩH ΩG)
    ∫ p : ℝ × ℝ, Real.exp (-u * (p.1 * p.2))
      ∂((TauCeti.Probability.nakagamiMeasure mH ΩH).prod
        (TauCeti.Probability.nakagamiMeasure mG ΩG)) =
      (Real.Gamma (mH + 1 / 2) * Real.Gamma (mG + 1 / 2) /
        (Real.sqrt Real.pi * Real.Gamma (mH + mG + 1 / 2))) *
        ordinaryHypergeometric (2 * mH) (2 * mG) (mH + mG + 1 / 2) ((a - u) / (2 * a)) := by
  intro a
  have hΛ : 0 < doubleNakagamiScale mH mG ΩH ΩG := doubleNakagamiScale_pos hmH hmG hΩH hΩG
  have ha : 0 < a := by positivity
  rw [nakagami_laplace_polar hmH hmG hΩH hΩG (lt_trans (by positivity) hu1)]
  let ξ : ℝ := (a - u) / (2 * a)
  have hξ_abs : |ξ| < 1 / 4 := abs_lt.mpr
    ⟨by rw [lt_div_iff₀ (by positivity)]; linarith [hu2],
      by rw [div_lt_iff₀ (by positivity)]; linarith [hu1]⟩
  let w : ℝ → ℝ := fun r ↦ 4 * ξ * r / (1 + r) ^ 2
  have hw_bound : ∀ r : ℝ, 0 < r → |w r| ≤ |ξ| := fun r hr ↦ by
    dsimp [w]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4), abs_of_pos hr,
      abs_of_pos (by positivity : (0 : ℝ) < (1 + r) ^ 2), div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1 - r), abs_nonneg ξ]
  let T : ℕ → ℝ → ℝ := fun k r ↦
    ((ascPochhammer ℝ k).eval (mH + mG) / (k.factorial : ℝ)) * (4 * ξ) ^ k *
      (r ^ (2 * mG + (k : ℝ) - 1) * (1 + r) ^ (-(2 * (mH + mG) + 2 * (k : ℝ))))
  have h_sum_pt : ∀ r ∈ Ioi (0 : ℝ),
      r ^ (2 * mG - 1) * (1 + 2 * (u / a) * r + r ^ 2) ^ (-(mH + mG)) = ∑' k : ℕ, T k r := by
    intro r (hr : 0 < r); have h1r : 0 < 1 + r := by linarith
    have hw_lt : |w r| < 1 := (hw_bound r hr).trans_lt (hξ_abs.trans (by norm_num))
    have h1w : 0 < 1 - w r := by linarith [(abs_lt.mp hw_lt).2]
    have h_pow_ser := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (mH + mG)).hasSum_sub
      (y := w r) (by simpa [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
        using hw_lt)
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, sub_zero] at h_pow_ser
    have h_ser_eq : (1 - w r) ^ (-(mH + mG)) = ∑' k : ℕ,
        ((ascPochhammer ℝ k).eval (mH + mG) / (k.factorial : ℝ)) * (w r) ^ k := by
      rw [Real.rpow_neg h1w.le, ← one_div]
      exact (h_pow_ser.congr_fun fun k ↦ by rw [ring_choose_add_sub_one_eq]).tsum_eq.symm
    rw [show 1 + 2 * (u / a) * r + r ^ 2 = (1 + r) ^ 2 * (1 - w r) by
        dsimp [w, ξ]; field_simp [ha.ne', h1r.ne']; ring,
      Real.mul_rpow (by positivity) h1w.le,
      show ((1 + r) ^ 2) ^ (-(mH + mG)) = (1 + r) ^ (-(2 * (mH + mG))) by
        rw [← Real.rpow_natCast (1 + r) 2, ← Real.rpow_mul h1r.le]; congr 1; ring,
      h_ser_eq, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_; dsimp [T, w]
    rw [div_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast r k, ← Real.rpow_natCast (1 + r) (2 * k)]
    rw [show r ^ (2 * mG - 1) * ((1 + r) ^ (-(2 * (mH + mG))) *
          (((ascPochhammer ℝ k).eval (mH + mG) / (k.factorial : ℝ)) *
            ((4 * ξ) ^ k * r ^ (k : ℝ) / (1 + r) ^ ((2 * k : ℕ) : ℝ)))) =
        ((ascPochhammer ℝ k).eval (mH + mG) / (k.factorial : ℝ)) * (4 * ξ) ^ k *
          ((r ^ (2 * mG - 1) * r ^ (k : ℝ)) *
            ((1 + r) ^ (-(2 * (mH + mG))) * ((1 + r) ^ ((2 * k : ℕ) : ℝ))⁻¹)) by ring,
      show r ^ (2 * mG - 1) * r ^ (k : ℝ) = r ^ (2 * mG + (k : ℝ) - 1) by
        rw [← Real.rpow_add hr]; congr 1; ring,
      show (1 + r) ^ (-(2 * (mH + mG))) * ((1 + r) ^ ((2 * k : ℕ) : ℝ))⁻¹ =
        (1 + r) ^ (-(2 * (mH + mG) + 2 * (k : ℝ))) by
        rw [← Real.rpow_neg h1r.le, ← Real.rpow_add h1r]; push_cast; congr 1; ring]
  have hT_int : ∀ k : ℕ, Integrable (T k) (volume.restrict (Ioi 0)) := fun k ↦
    IntegrableOn.congr_fun ((TauCeti.integrableOn_rpow_mul_one_add_rpow (a := 2 * mG + (k : ℝ))
      (b := 2 * mH + (k : ℝ)) (by positivity) (by positivity)).const_mul _) (fun r _ ↦ by
      dsimp [T]; congr 3; ring) measurableSet_Ioi
  have hT_norm : ∀ k : ℕ, (∫ r in Ioi (0 : ℝ), ‖T k r‖) =
      ProbabilityTheory.beta (2 * mG) (2 * mH) *
        (ordinaryHypergeometricCoefficient (2 * mH) (2 * mG) (mH + mG + 1 / 2) k * |ξ| ^ k) := by
    intro k
    have hnorm_eq : (fun r : ℝ ↦ ‖T k r‖) =ᵐ[volume.restrict (Ioi 0)] fun r ↦
        ((ascPochhammer ℝ k).eval (mH + mG) / (k.factorial : ℝ)) * (4 * |ξ|) ^ k *
          (r ^ (2 * mG + (k : ℝ) - 1) * (1 + r) ^ (-(2 * (mH + mG) + 2 * (k : ℝ)))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r); dsimp only [T]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 4),
        abs_of_nonneg (div_nonneg (ascPochhammer_pos k (mH + mG) (by positivity)).le
          (Nat.cast_nonneg _)),
        abs_of_nonneg (mul_nonneg (rpow_nonneg hr.le _) (rpow_nonneg (by positivity) _))]
    rw [integral_congr_ae hnorm_eq, integral_const_mul, beta_hg_term_eval hmH hmG |ξ| k]
  have htot := hasSum_integral_of_summable_integral_norm hT_int (by
    simp_rw [hT_norm]
    exact ((hasSum_ordinaryHypergeometric (2 * mH) (2 * mG) (mH + mG + 1 / 2) (by
      simpa [Real.norm_eq_abs, abs_abs] using hξ_abs.trans (by norm_num))).summable).mul_left _)
  simp_rw [fun k ↦ show (∫ r in Ioi (0 : ℝ), T k r) = ProbabilityTheory.beta (2 * mG) (2 * mH) *
      (ordinaryHypergeometricCoefficient (2 * mH) (2 * mG) (mH + mG + 1 / 2) k * ξ ^ k) from by
    dsimp only [T]; rw [integral_const_mul, beta_hg_term_eval hmH hmG ξ k]] at htot
  rw [setIntegral_congr_fun measurableSet_Ioi h_sum_pt,
    htot.unique (((hasSum_ordinaryHypergeometric (2 * mH) (2 * mG) (mH + mG + 1 / 2)
      (by simpa [Real.norm_eq_abs] using hξ_abs.trans (by norm_num))).mul_left
      (ProbabilityTheory.beta (2 * mG) (2 * mH))).congr_fun fun k ↦ by
        dsimp only [ordinaryHypergeometricCoefficient]),
    ← mul_assoc, gamma_ratio_duplication hmH hmG]

private lemma complex_nakagami_laplace_eq_pfaff {mH mG ΩH ΩG : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG) {z : ℂ} (hz : 0 < z.re) :
    let a := 2 / Real.sqrt (doubleNakagamiScale mH mG ΩH ΩG)
    ∫ p : ℝ × ℝ, Complex.exp (-z * ((p.1 * p.2 : ℝ) : ℂ))
      ∂((TauCeti.Probability.nakagamiMeasure mH ΩH).prod
        (TauCeti.Probability.nakagamiMeasure mG ΩG)) =
      ((Real.Gamma (mH + 1 / 2) * Real.Gamma (mG + 1 / 2) /
        (Real.sqrt Real.pi * Real.Gamma (mH + mG + 1 / 2)) : ℝ) : ℂ) *
        Complex.ordinaryHypergeometricPfaff ((2 * mH : ℝ) : ℂ) ((2 * mG : ℝ) : ℂ)
          ((mH + mG + 1 / 2 : ℝ) : ℂ) (((a : ℂ) - z) / (2 * (a : ℂ))) := by
  intro a
  have hΛ : 0 < doubleNakagamiScale mH mG ΩH ΩG := doubleNakagamiScale_pos hmH hmG hΩH hΩG
  have ha : 0 < a := by positivity
  let μH := TauCeti.Probability.nakagamiMeasure mH ΩH
  let μG := TauCeti.Probability.nakagamiMeasure mG ΩG
  let P : Measure (ℝ × ℝ) := μH.prod μG
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hmH hΩH
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hmG hΩG
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let Cpref : ℂ := ((Real.Gamma (mH + 1 / 2) * Real.Gamma (mG + 1 / 2) /
    (Real.sqrt Real.pi * Real.Gamma (mH + mG + 1 / 2)) : ℝ) : ℂ)
  let g₁ : ℂ → ℂ := fun w ↦ ∫ p : ℝ × ℝ, Complex.exp (-w * ((p.1 * p.2 : ℝ) : ℂ)) ∂P
  let g₂ : ℂ → ℂ := fun w ↦ Cpref * Complex.ordinaryHypergeometricPfaff ((2 * mH : ℝ) : ℂ)
    ((2 * mG : ℝ) : ℂ) ((mH + mG + 1 / 2 : ℝ) : ℂ) (((a : ℂ) - w) / (2 * (a : ℂ)))
  have hU_pre : IsPreconnected U := Convex.isPreconnected fun x hx y hy c d hc hd hcd ↦ by
    simp only [U, Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · rw [zero_add] at hcd; subst hcd; simpa using hy
    · nlinarith
  have haeP : ∀ᵐ p ∂P, 0 < p.1 * p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (TauCeti.Probability.ae_pos_nakagamiMeasure mH ΩH), Measure.quasiMeasurePreserving_snd.ae
      (TauCeti.Probability.ae_pos_nakagamiMeasure mG ΩG)] with p h1 h2 using mul_pos h1 h2
  have hg₁_ana : AnalyticOnNhd ℂ g₁ U := by
    refine DifferentiableOn.analyticOnNhd (fun w₀ hw₀ ↦ ?_)
      (isOpen_lt continuous_const Complex.continuous_re)
    let δ : ℝ := w₀.re / 2
    have hδ : 0 < δ := by positivity [show 0 < w₀.re from hw₀]
    have hF_int : Integrable (fun p : ℝ × ℝ ↦ Complex.exp (-w₀ * ((p.1 * p.2 : ℝ) : ℂ))) P :=
      Integrable.of_bound (by fun_prop) 1 (by
        filter_upwards [haeP] with p hp
        rw [Complex.norm_exp, show (-w₀ * ((p.1 * p.2 : ℝ) : ℂ)).re = -w₀.re * (p.1 * p.2) by
          simp, Real.exp_le_one_iff]
        nlinarith [show 0 < w₀.re from hw₀])
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (w : ℂ) (p : ℝ × ℝ) ↦ Complex.exp (-w * ((p.1 * p.2 : ℝ) : ℂ)))
      (F' := fun (w : ℂ) (p : ℝ × ℝ) ↦
        -((p.1 * p.2 : ℝ) : ℂ) * Complex.exp (-w * ((p.1 * p.2 : ℝ) : ℂ)))
      (bound := fun _ ↦ δ⁻¹) (Metric.ball_mem_nhds w₀ hδ)
      (Eventually.of_forall fun w ↦ (by fun_prop : Continuous _).aestronglyMeasurable) hF_int
      (by fun_prop : Continuous _).aestronglyMeasurable
      (by filter_upwards [haeP] with p hp w hw
          have h1 : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
            simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - w₀)
          have hw' : ‖w - w₀‖ < δ := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hw
          have hw_re : δ < w.re := by
            linarith [(abs_lt.mp (h1.trans_lt hw')).1, show w₀.re = 2 * δ by dsimp [δ]; ring]
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hp.le, Complex.norm_exp,
            show (-w * ((p.1 * p.2 : ℝ) : ℂ)).re = -w.re * (p.1 * p.2) by simp]
          calc p.1 * p.2 * Real.exp (-w.re * (p.1 * p.2))
              ≤ p.1 * p.2 * Real.exp (-(δ * (p.1 * p.2))) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hp.le
            _ = δ⁻¹ * ((δ * (p.1 * p.2)) * (Real.exp (δ * (p.1 * p.2)))⁻¹) := by
                rw [Real.exp_neg]; field_simp [hδ.ne']
            _ ≤ δ⁻¹ * 1 := by
                gcongr; exact ((div_le_one (Real.exp_pos _)).mpr (by
                  linarith [Real.add_one_le_exp (δ * (p.1 * p.2))])).trans_eq'
                  (div_eq_mul_inv _ _)
            _ = δ⁻¹ := mul_one _)
      (integrable_const _) (ae_of_all _ fun p w _ ↦
        (((hasDerivAt_id w).neg.mul_const ((p.1 * p.2 : ℝ) : ℂ)).cexp).congr_deriv (by
          simp only [id_eq, Pi.neg_apply, neg_mul, one_mul]; ring))).2.differentiableAt
      |>.differentiableWithinAt
  have hg₂_ana : AnalyticOnNhd ℂ g₂ U := fun w hw ↦ by
    have hwre : (((a : ℂ) - w) / (2 * (a : ℂ))).re < 1 / 2 := by
      rw [show ((a : ℂ) - w) / (2 * (a : ℂ)) =
        (((a : ℂ) - w) * ((2 * a)⁻¹ : ℝ) : ℂ) by push_cast; ring]
      simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      calc (a - w.re) * (2 * a)⁻¹ = 1 / 2 - w.re / (2 * a) := by field_simp [ha.ne']
        _ < 1 / 2 := by linarith [div_pos (show 0 < w.re from hw) (by positivity : 0 < 2 * a)]
    have haff : AnalyticAt ℂ (fun x : ℂ ↦ ((a : ℂ) - x) / (2 * (a : ℂ))) w :=
      (analyticAt_const.sub analyticAt_id).div analyticAt_const
        (by exact_mod_cast (by positivity : (0 : ℝ) < 2 * a).ne')
    have hpf : AnalyticAt ℂ (Complex.ordinaryHypergeometricPfaff ((2 * mH : ℝ) : ℂ)
        ((2 * mG : ℝ) : ℂ) ((mH + mG + 1 / 2 : ℝ) : ℂ)) (((a : ℂ) - w) / (2 * (a : ℂ))) :=
      Complex.analyticOnNhd_ordinaryHypergeometricPfaff _ _ _ _ hwre
    exact analyticAt_const.mul
      (hpf.comp (f := fun x : ℂ ↦ ((a : ℂ) - x) / (2 * (a : ℂ))) haff)
  have hfreq : ∃ᶠ w in 𝓝[≠] (a : ℂ), g₁ w = g₂ w := by
    rw [(Metric.nhdsWithin_basis_ball).frequently_iff]; intro r hr
    let u : ℝ := a + min (r / 2) (a / 4)
    have hu_gt : a < u := lt_add_of_pos_right a (lt_min (by positivity) (by positivity))
    refine ⟨(u : ℂ), ⟨?_, Complex.ofReal_inj.ne.mpr hu_gt.ne'⟩, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hu_gt),
        show u - a = min (r / 2) (a / 4) by dsimp [u]; ring]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    · have hreal := nakagami_laplace_eq_hg_real hmH hmG hΩH hΩG
        (by linarith : a / 2 < u) (by linarith [min_le_right (r / 2) (a / 4)] : u < 3 * a / 2)
      have h_ofR : ∫ p : ℝ × ℝ, ((Real.exp (-u * (p.1 * p.2)) : ℝ) : ℂ) ∂P =
          ((∫ p : ℝ × ℝ, Real.exp (-u * (p.1 * p.2)) ∂P : ℝ) : ℂ) := integral_ofReal
      have h_int_ofReal : g₁ (u : ℂ) =
          ((∫ p : ℝ × ℝ, Real.exp (-u * (p.1 * p.2)) ∂P : ℝ) : ℂ) := by
        dsimp only [g₁]; rw [← h_ofR]
        exact integral_congr_ae (ae_of_all _ fun p ↦ by
          dsimp only; rw [Complex.ofReal_exp]; congr 1; push_cast; ring)
      have hξ1 : -1 < (a - u) / (2 * a) := by
        rw [lt_div_iff₀ (by positivity)]; linarith [min_le_right (r / 2) (a / 4)]
      have hξ2 : (a - u) / (2 * a) < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
      have hpf := Real.ordinaryHypergeometricPfaff_ofReal (2 * mH) (2 * mG) (mH + mG + 1 / 2) hξ2
      rw [Real.ordinaryHypergeometricPfaff_eq_of_Ioo _ _ (fun n ↦ by positivity) hξ1 hξ2] at hpf
      dsimp only [g₂, Cpref]; rw [h_int_ofReal, hreal, Complex.ofReal_mul,
        show (((a : ℂ) - (u : ℂ)) / (2 * (a : ℂ))) = (((a - u) / (2 * a) : ℝ) : ℂ) by
          push_cast; ring, hpf]
  exact hg₁_ana.eqOn_of_preconnected_of_frequently_eq hg₂_ana hU_pre (by simpa [U] using ha)
    hfreq hz

private lemma pfaff_eq_peppas_reg {mH mG ΩH ΩG ε t : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG) (hε : 0 < ε) :
    let Λ := doubleNakagamiScale mH mG ΩH ΩG; let invSqrtΛ : ℂ := ((2 / Real.sqrt Λ : ℝ) : ℂ)
    let denomε : ℂ := (ε : ℂ) - Complex.I * (t : ℂ) + invSqrtΛ
    let zArgε : ℂ := ((ε : ℂ) - Complex.I * (t : ℂ) - invSqrtΛ) / denomε
    let prefactorε : ℂ := (((16 / Λ) ^ mH * Real.Gamma (mH + 0.5) * Real.Gamma (mG + 0.5) /
      (Real.sqrt Real.pi * Real.Gamma (mH + mG + 0.5)) : ℝ) : ℂ) / (denomε ^ ((2 * mH : ℝ) : ℂ))
    ((Real.Gamma (mH + 1 / 2) * Real.Gamma (mG + 1 / 2) /
      (Real.sqrt Real.pi * Real.Gamma (mH + mG + 1 / 2)) : ℝ) : ℂ) *
      Complex.ordinaryHypergeometricPfaff ((2 * mH : ℝ) : ℂ) ((2 * mG : ℝ) : ℂ)
        ((mH + mG + 1 / 2 : ℝ) : ℂ)
        ((invSqrtΛ - ((ε : ℂ) - Complex.I * (t : ℂ))) / (2 * invSqrtΛ)) =
      prefactorε * ordinaryHypergeometric ((2 * mH : ℝ) : ℂ) ((mH - mG + 0.5 : ℝ) : ℂ)
        ((mH + mG + 0.5 : ℝ) : ℂ) zArgε := by
  intro Λ invSqrtΛ denomε zArgε prefactorε
  have hΛ : 0 < Λ := doubleNakagamiScale_pos hmH hmG hΩH hΩG
  let a : ℝ := 2 / Real.sqrt Λ; have ha : 0 < a := by positivity
  have h_inv : invSqrtΛ = (a : ℂ) := rfl
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  let w : ℂ := (invSqrtΛ - ((ε : ℂ) - Complex.I * (t : ℂ))) / (2 * invSqrtΛ)
  have hdenom_ne : denomε ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [denomε, invSqrtΛ, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul,
      Complex.zero_re] at hre; linarith
  have h1w : 1 - w = (((2 * a)⁻¹ : ℝ) : ℂ) * denomε := by
    dsimp only [w, denomε]; rw [h_inv, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [haC]; ring
  have hw_div : w / (w - 1) = zArgε := by
    have hs : w - 1 = -denomε / (2 * (a : ℂ)) := by
      dsimp only [w, denomε]; rw [h_inv]; field_simp [haC]; ring
    rw [hs]; dsimp only [w, zArgε]; rw [h_inv]; field_simp [haC, hdenom_ne]; ring
  have hcpow : (1 - w) ^ (-((2 * mH : ℝ) : ℂ)) =
      (((16 / Λ) ^ mH : ℝ) : ℂ) / (denomε ^ ((2 * mH : ℝ) : ℂ)) := by
    rw [h1w, TauCeti.ofReal_mul_cpow (by positivity : (0 : ℝ) ≤ (2 * a)⁻¹), Complex.cpow_neg,
      Complex.cpow_neg, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ (2 * a)⁻¹),
      Real.inv_rpow (by positivity), Complex.ofReal_inv, inv_inv, ← div_eq_mul_inv,
      show (2 * a) ^ (2 * mH) = (16 / Λ) ^ mH by
        dsimp only [a]; rw [show 2 * (2 / Real.sqrt Λ) = 4 / Real.sqrt Λ by ring,
          show (4 / Real.sqrt Λ) ^ (2 * mH) = ((4 / Real.sqrt Λ) ^ (2 : ℝ)) ^ mH by
            rw [← Real.rpow_mul (by positivity)], Real.rpow_two, div_pow, Real.sq_sqrt hΛ.le]
        norm_num]
  rw [Complex.ordinaryHypergeometricPfaff_def, hcpow, hw_div]
  have h12 : (1 / 2 : ℝ) = (0.5 : ℝ) := by norm_num
  have hpar1 :
      ((mH + mG + 1 / 2 : ℝ) : ℂ) - ((2 * mG : ℝ) : ℂ) = ((mH - mG + 0.5 : ℝ) : ℂ) := by
    push_cast; ring
  dsimp only [prefactorε]; rw [hpar1, h12]; push_cast; ring

/-- **Abel-regularized Peppas hypergeometric formula** (Section III, unnumbered display after
Eq. (9)) valid for ALL $m_h, m_g, \Omega_h, \Omega_g > 0$ and $t \in \mathbb{R}$: shifting
$-\jmath t \mapsto \varepsilon - \jmath t$ moves the ${}_2F_1$ argument inside the open unit disk
($\|Z_\varepsilon(t)\| < 1$ for $\varepsilon > 0$) and converges to
`doubleNakagamiCharFun mH mG ΩH ΩG t` as $\varepsilon \to 0^+$. -/
theorem tendsto_peppasDoubleNakagamiCharFun_abel {mH mG ΩH ΩG : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG) (t : ℝ) :
    let Λ := doubleNakagamiScale mH mG ΩH ΩG
    let invSqrtΛ : ℂ := ((2 / Real.sqrt Λ : ℝ) : ℂ)
    Tendsto (fun ε : ℝ ↦
      let denomε : ℂ := (ε : ℂ) - Complex.I * (t : ℂ) + invSqrtΛ
      let zArgε : ℂ := ((ε : ℂ) - Complex.I * (t : ℂ) - invSqrtΛ) / denomε
      let prefactorε : ℂ :=
        (((16 / Λ) ^ mH * Real.Gamma (mH + 0.5) * Real.Gamma (mG + 0.5) /
          (Real.sqrt Real.pi * Real.Gamma (mH + mG + 0.5)) : ℝ) : ℂ) /
          (denomε ^ ((2 * mH : ℝ) : ℂ))
      prefactorε *
        ordinaryHypergeometric ((2 * mH : ℝ) : ℂ) ((mH - mG + 0.5 : ℝ) : ℂ)
          ((mH + mG + 0.5 : ℝ) : ℂ) zArgε)
      (𝓝[>] (0 : ℝ)) (𝓝 (doubleNakagamiCharFun mH mG ΩH ΩG t)) := by
  intro Λ invSqrtΛ
  let μH := TauCeti.Probability.nakagamiMeasure mH ΩH
  let μG := TauCeti.Probability.nakagamiMeasure mG ΩG
  let P : Measure (ℝ × ℝ) := μH.prod μG
  let hH_prob := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hmH hΩH
  let hG_prob := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hmG hΩG
  have h_eq : (fun ε : ℝ ↦
      ((((16 / Λ) ^ mH * Real.Gamma (mH + 0.5) * Real.Gamma (mG + 0.5) /
          (Real.sqrt Real.pi * Real.Gamma (mH + mG + 0.5)) : ℝ) : ℂ) /
        (((ε : ℂ) - Complex.I * (t : ℂ) + invSqrtΛ) ^ ((2 * mH : ℝ) : ℂ))) *
      ordinaryHypergeometric ((2 * mH : ℝ) : ℂ) ((mH - mG + 0.5 : ℝ) : ℂ)
        ((mH + mG + 0.5 : ℝ) : ℂ) (((ε : ℂ) - Complex.I * (t : ℂ) - invSqrtΛ) /
          ((ε : ℂ) - Complex.I * (t : ℂ) + invSqrtΛ))) =ᶠ[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦
      ∫ p : ℝ × ℝ, Complex.exp (-((ε : ℂ) - Complex.I * (t : ℂ)) * ((p.1 * p.2 : ℝ) : ℂ))
        ∂P := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (pfaff_eq_peppas_reg hmH hmG hΩH hΩG hε).symm.trans
      (complex_nakagami_laplace_eq_pfaff hmH hmG hΩH hΩG (by simp [hε])).symm
  rw [tendsto_congr' h_eq]
  have haeP : ∀ᵐ p ∂P, 0 < p.1 * p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (TauCeti.Probability.ae_pos_nakagamiMeasure mH ΩH), Measure.quasiMeasurePreserving_snd.ae
      (TauCeti.Probability.ae_pos_nakagamiMeasure mG ΩG)] with p h1 h2 using mul_pos h1 h2
  have h_lim : Tendsto (fun ε : ℝ ↦ ∫ p : ℝ × ℝ,
      Complex.exp (-((ε : ℂ) - Complex.I * (t : ℂ)) * ((p.1 * p.2 : ℝ) : ℂ)) ∂P) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, Complex.exp ((t : ℂ) * ((p.1 * p.2 : ℝ) : ℂ) * Complex.I) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun ε ↦ (by fun_prop : Continuous _).aestronglyMeasurable) ?_
      (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [haeP] with p hp
      rw [Complex.norm_exp, show (-((ε : ℂ) - Complex.I * (t : ℂ)) * ((p.1 * p.2 : ℝ) : ℂ)).re =
          -ε * (p.1 * p.2) by simp, Real.exp_le_one_iff]; nlinarith
    · filter_upwards with p
      have hc : Continuous fun ε : ℝ ↦
          Complex.exp (-((ε : ℂ) - Complex.I * (t : ℂ)) * ((p.1 * p.2 : ℝ) : ℂ)) := by fun_prop
      have h0 : Complex.exp (-(((0 : ℝ) : ℂ) - Complex.I * (t : ℂ)) * ((p.1 * p.2 : ℝ) : ℂ)) =
          Complex.exp ((t : ℂ) * ((p.1 * p.2 : ℝ) : ℂ) * Complex.I) := by congr 1; simp; ring
      simpa only [h0] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hcf := charFun_map_mul_eq_doubleNakagamiCharFun hmH hmG hΩH hΩG
    ⟨measurable_fst.aemeasurable,
      Measure.map_fst_prod.trans (by rw [hG_prob.measure_univ, one_smul])⟩
    ⟨measurable_snd.aemeasurable,
      Measure.map_snd_prod.trans (by rw [hH_prob.measure_univ, one_smul])⟩
    (ProbabilityTheory.indepFun_prod measurable_id measurable_id) t
  rw [charFun_apply_real, integral_map
    (by fun_prop : AEMeasurable (fun p : ℝ × ℝ ↦ p.1 * p.2) P) (by fun_prop)] at hcf
  rw [← hcf]; exact h_lim

/-- Exact agreement of Peppas's hypergeometric formula `peppasDoubleNakagamiCharFun` (Section III,
unnumbered display after Eq. (9)) with `doubleNakagamiCharFun` across all $0 < m_h < m_g$,
$\Omega_h, \Omega_g > 0$, and $t \in \mathbb{R}$. -/
theorem peppasDoubleNakagamiCharFun_eq_doubleNakagamiCharFun {mH mG ΩH ΩG : ℝ}
    (hmH : 0 < mH) (hmg : mH < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG) (t : ℝ) :
    peppasDoubleNakagamiCharFun mH mG ΩH ΩG t = doubleNakagamiCharFun mH mG ΩH ΩG t := by
  have hmG : 0 < mG := hmH.trans hmg
  have hΛ : 0 < doubleNakagamiScale mH mG ΩH ΩG := doubleNakagamiScale_pos hmH hmG hΩH hΩG
  let Λ := doubleNakagamiScale mH mG ΩH ΩG
  let invSqrtΛ : ℂ := ((2 / Real.sqrt Λ : ℝ) : ℂ)
  let denom0 : ℂ := -(Complex.I * (t : ℂ)) + invSqrtΛ
  have ha : 0 < 2 / Real.sqrt Λ := by positivity
  have hdenom0_re : 0 < denom0.re := by simp [denom0, invSqrtΛ, ha]
  have hdenom0_ne : denom0 ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hdenom0_re; exact lt_irrefl _ hdenom0_re
  have h_denom_lim : Tendsto (fun ε : ℝ ↦ (ε : ℂ) - Complex.I * (t : ℂ) + invSqrtΛ)
      (𝓝[>] (0 : ℝ)) (𝓝 denom0) := by
    simpa [denom0] using ((by fun_prop : Continuous fun ε : ℝ ↦
      (ε : ℂ) - Complex.I * (t : ℂ) + invSqrtΛ).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have h_pref_lim : Tendsto (fun ε : ℝ ↦
      (((16 / Λ) ^ mH * Real.Gamma (mH + 0.5) * Real.Gamma (mG + 0.5) /
        (Real.sqrt Real.pi * Real.Gamma (mH + mG + 0.5)) : ℝ) : ℂ) /
        (((ε : ℂ) - Complex.I * (t : ℂ) + invSqrtΛ) ^ ((2 * mH : ℝ) : ℂ))) (𝓝[>] (0 : ℝ))
      (𝓝 ((((16 / Λ) ^ mH * Real.Gamma (mH + 0.5) * Real.Gamma (mG + 0.5) /
        (Real.sqrt Real.pi * Real.Gamma (mH + mG + 0.5)) : ℝ) : ℂ) /
        (denom0 ^ ((2 * mH : ℝ) : ℂ)))) :=
    tendsto_const_nhds.div ((continuousAt_cpow_const (Or.inl hdenom0_re)).tendsto.comp h_denom_lim)
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hdenom0_ne))
  have h_num_lim : Tendsto (fun ε : ℝ ↦ (ε : ℂ) - Complex.I * (t : ℂ) - invSqrtΛ)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(Complex.I * (t : ℂ)) - invSqrtΛ)) := by
    simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
      (ε : ℂ) - Complex.I * (t : ℂ) - invSqrtΛ).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have h_z_lim := h_num_lim.div h_denom_lim hdenom0_ne
  have hc : ∀ n : ℕ, ((mH + mG + 0.5 : ℝ) : ℂ) + n ≠ 0 := fun n h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [show 0 < mH + mG + 0.5 + (n : ℝ) by positivity]
  have hcab : 0 < (((mH + mG + 0.5 : ℝ) : ℂ) - ((2 * mH : ℝ) : ℂ) -
      ((mH - mG + 0.5 : ℝ) : ℂ)).re := by simp only [Complex.sub_re, Complex.ofReal_re]; linarith
  have h_hg_lim : Tendsto (fun ε : ℝ ↦
      ordinaryHypergeometric ((2 * mH : ℝ) : ℂ) ((mH - mG + 0.5 : ℝ) : ℂ)
        ((mH + mG + 0.5 : ℝ) : ℂ) (((ε : ℂ) - Complex.I * (t : ℂ) - invSqrtΛ) /
          ((ε : ℂ) - Complex.I * (t : ℂ) + invSqrtΛ))) (𝓝[>] (0 : ℝ))
      (𝓝 (ordinaryHypergeometric ((2 * mH : ℝ) : ℂ) ((mH - mG + 0.5 : ℝ) : ℂ)
        ((mH + mG + 0.5 : ℝ) : ℂ) ((-(Complex.I * (t : ℂ)) - invSqrtΛ) / denom0))) := by
    simp_rw [ordinaryHypergeometric_eq_tsum, smul_eq_mul]
    refine tendsto_tsum_of_dominated_convergence
      (Complex.summable_norm_ordinaryHypergeometricCoefficient hc hcab)
      (fun n ↦ tendsto_const_nhds.mul (h_z_lim.pow n)) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) n
    have hz_le : ‖((ε : ℂ) - Complex.I * (t : ℂ) - invSqrtΛ) /
        ((ε : ℂ) - Complex.I * (t : ℂ) + invSqrtΛ)‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.mpr fun h0 ↦ by
        have hre := congrArg Complex.re h0
        simp only [invSqrtΛ, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, Complex.zero_re] at hre
        linarith), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      simp only [invSqrtΛ, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im]
      nlinarith [mul_pos hε ha]
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz_le)
  have h_peppas_lim := h_pref_lim.mul h_hg_lim
  rw [← peppasDoubleNakagamiCharFun_def] at h_peppas_lim
  exact tendsto_nhds_unique h_peppas_lim
    (tendsto_peppasDoubleNakagamiCharFun_abel hmH hmG hΩH hΩG t)

end

end Papers.arxiv_2309_11893
