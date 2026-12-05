module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Michelen, Xuan-Truong Vu, "Almost
   sure behavior of the zeros of iterated derivatives of random polynomials", arXiv:2307.06788,
   https://arxiv.org/abs/2307.06788v1, DOI: https://doi.org/10.1214/24-ecp596. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06788.Defs
public import PaperLib.Analysis.Complex.MobiusPotential
public import Mathlib.Probability.StrongLaw

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Potential Estimates, Jensen Bound, Apollonius Circles, and SLLN

This module formalizes the single-circle and single-transformation analytic and probabilistic
estimates of Section 3 of Michelen and Vu (`arXiv:2307.06788`):

- `jensen_mobius_ratDerivRatio_le` (`Fact 3.1`, `\label{fact:Jensen}`): rational Jensen formula
  applied to $S_n = P_n^{(k)} / (k! P_n)$ composed with a Möbius transformation.
- `apolloniusCenter`, `apolloniusRadius`, `apolloniusRadius_pos`,
  `dist_apolloniusCenter_eq_of_unit_circle`: exact Apollonius circle parametrization of Möbius
  preimages of the unit circle.
- `ae_circle_ratDerivRatio_poly_bound_fixed_center` (`Lemma 3.2`,
  `\label{lem:upper-bound-potential}`, fixed center): almost-sure $O(\log n)$ bound on
  $\max_{z \in C(a, r)} \log_+ |S_n(z)|$.
- `lln_application` (`Fact 3.4`, `\label{fact:LLN-application}`): strong law of large numbers
  for $\int_{\mathbb{C}} \log_- |\psi(z)|\,d\mu_n(z)$ for every Möbius tuple $(a, b, c, d)$.
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2307_06788

/-! ### 1. Fact 3.1: Jensen's Formula for $S_n = P_n^{(k)} / (k! P_n)$ -/

/-- **Fact 3.1** (`\label{fact:Jensen}`): Rational Jensen inequality applied to
$S_n = P_n^{(k)} / (k! P_n)$ and a Möbius transformation $\psi(z) = (az + b)/(cz + d)$. -/
theorem jensen_mobius_ratDerivRatio_le {Ω : Type*} (Z : ℕ → Ω → ℂ) {k n : ℕ} (hk : k ≤ n)
    (ω : Ω) {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) (ha0 : a ≠ 0) (hac : ‖a‖ ≠ ‖c‖)
    (hPa : ∀ j ∈ Finset.range n, -b / a ≠ Z j ω)
    (hQa : (iteratedDerivPoly Z k n ω).eval (-b / a) ≠ 0)
    (hroots_circle : ∀ z : ℂ, z ∈ (randPoly Z n ω).roots ∨
      z ∈ (iteratedDerivPoly Z k n ω).roots →
      Complex.mobiusModulus a b c d (z : OnePoint ℂ) ≠ 1)
    {M : ℝ} (hM : 0 < M)
    (hbound : ∀ w ∈ sphere (0 : ℂ) 1, a - c * w ≠ 0 →
      (∀ j ∈ Finset.range n, (d * w - b) / (a - c * w) ≠ Z j ω) ∧
        ‖ratDerivRatio Z k n ω ((d * w - b) / (a - c * w))‖ ≤ M) :
    ((iteratedDerivPoly Z k n ω).roots.map fun ρ : ℂ ↦
        (ENNReal.logMinus (Complex.mobiusModulus a b c d (ρ : OnePoint ℂ))).toReal).sum -
      ∑ j ∈ Finset.range n,
        (ENNReal.logMinus (Complex.mobiusModulus a b c d (Z j ω : OnePoint ℂ))).toReal ≤
      Real.log M - Real.log ‖ratDerivRatio Z k n ω (-b / a)‖ := by
  have hP0 : randPoly Z n ω ≠ 0 := randPoly_ne_zero Z n ω
  have hQ0 : iteratedDerivPoly Z k n ω ≠ 0 := iteratedDerivPoly_ne_zero Z hk ω
  have hdeg : (iteratedDerivPoly Z k n ω).natDegree ≤ (randPoly Z n ω).natDegree := by
    rw [natDegree_iteratedDerivPoly Z hk ω, natDegree_randPoly]
    omega
  have hP_eval_ne : ∀ z : ℂ, (∀ j ∈ Finset.range n, z ≠ Z j ω) →
      (randPoly Z n ω).eval z ≠ 0 := by
    intro z hz
    rw [eval_randPoly]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (hz j hj)
  have hPa_poly : (randPoly Z n ω).eval (-b / a) ≠ 0 := hP_eval_ne _ hPa
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hfact_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hM' : 0 < (k.factorial : ℝ) * M := mul_pos hfact_pos hM
  have hbound' : ∀ w ∈ sphere (0 : ℂ) 1, a - c * w ≠ 0 →
      ‖(iteratedDerivPoly Z k n ω).eval ((d * w - b) / (a - c * w)) /
        (randPoly Z n ω).eval ((d * w - b) / (a - c * w))‖ ≤ (k.factorial : ℝ) * M := by
    intro w hw hden
    obtain ⟨hz_ne, hS_le⟩ := hbound w hw hden
    have hP_ne := hP_eval_ne _ hz_ne
    have hrat_eq : (iteratedDerivPoly Z k n ω).eval ((d * w - b) / (a - c * w)) /
        (randPoly Z n ω).eval ((d * w - b) / (a - c * w)) =
        (k.factorial : ℂ) * ratDerivRatio Z k n ω ((d * w - b) / (a - c * w)) := by
      rw [ratDerivRatio_def]
      field_simp [hfact_ne, hP_ne]
    rw [hrat_eq, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hS_le hfact_pos.le
  have hj := Complex.circle_max_log_ratPoly_le hP0 hQ0 hdeg hdet ha0 hac
    hPa_poly hQa hroots_circle hM' hbound'
  have hsum_P : ((randPoly Z n ω).roots.map fun ζ : ℂ ↦
      (ENNReal.logMinus (Complex.mobiusModulus a b c d (ζ : OnePoint ℂ))).toReal).sum =
      ∑ j ∈ Finset.range n,
        (ENNReal.logMinus (Complex.mobiusModulus a b c d (Z j ω : OnePoint ℂ))).toReal := by
    rw [roots_randPoly, Multiset.map_map]
    rfl
  rw [hsum_P] at hj
  have hrat_a : (iteratedDerivPoly Z k n ω).eval (-b / a) / (randPoly Z n ω).eval (-b / a) =
      (k.factorial : ℂ) * ratDerivRatio Z k n ω (-b / a) := by
    rw [ratDerivRatio_def]
    field_simp [hfact_ne, hPa_poly]
  have hS_a_ne : ratDerivRatio Z k n ω (-b / a) ≠ 0 := by
    rw [ratDerivRatio_def]
    exact div_ne_zero hQa (mul_ne_zero hfact_ne hPa_poly)
  have hlog_rhs :
      Real.log ((k.factorial : ℝ) * M) -
        Real.log ‖(iteratedDerivPoly Z k n ω).eval (-b / a) /
          (randPoly Z n ω).eval (-b / a)‖ =
      Real.log M - Real.log ‖ratDerivRatio Z k n ω (-b / a)‖ := by
    rw [hrat_a, norm_mul, Complex.norm_natCast, Real.log_mul hfact_pos.ne' hM.ne',
      Real.log_mul hfact_pos.ne' (norm_ne_zero_iff.mpr hS_a_ne)]
    ring
  linarith

/-! ### 2. Apollonius Circle Characterization of Möbius Unit Circle Preimages -/

/-- Center $z_0 = (\overline{c} d - \overline{a} b) / (\|a\|^2 - \|c\|^2)$ of the Apollonius
circle $\{z : \|az + b\| = \|cz + d\|\}$. -/
@[expose] noncomputable def apolloniusCenter (a b c d : ℂ) : ℂ :=
  (starRingEnd ℂ c * d - starRingEnd ℂ a * b) / ((‖a‖ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ)

/-- Unfolding equation for `apolloniusCenter`. -/
theorem apolloniusCenter_def (a b c d : ℂ) :
    apolloniusCenter a b c d =
      (starRingEnd ℂ c * d - starRingEnd ℂ a * b) / ((‖a‖ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ) :=
  rfl

/-- Radius $r_0 = \|ad - bc\| / |\|a\|^2 - \|c\|^2|$ of the Apollonius circle
$\{z : \|az + b\| = \|cz + d\|\}$. -/
@[expose] noncomputable def apolloniusRadius (a b c d : ℂ) : ℝ :=
  ‖a * d - b * c‖ / |‖a‖ ^ 2 - ‖c‖ ^ 2|

/-- Unfolding equation for `apolloniusRadius`. -/
theorem apolloniusRadius_def (a b c d : ℂ) :
    apolloniusRadius a b c d = ‖a * d - b * c‖ / |‖a‖ ^ 2 - ‖c‖ ^ 2| :=
  rfl

/-- When $ad - bc \ne 0$ and $\|a\| \ne \|c\|$, $r_0 > 0$. -/
theorem apolloniusRadius_pos {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) (hac : ‖a‖ ≠ ‖c‖) :
    0 < apolloniusRadius a b c d := by
  unfold apolloniusRadius
  have hden : ‖a‖ ^ 2 - ‖c‖ ^ 2 ≠ 0 := by
    intro h0
    have hsq : ‖a‖ ^ 2 = ‖c‖ ^ 2 := sub_eq_zero.mp h0
    have heq : ‖a‖ = ‖c‖ := by nlinarith [norm_nonneg a, norm_nonneg c]
    exact hac heq
  exact div_pos (norm_pos_iff.mpr hdet) (abs_pos.mpr hden)

private lemma apollonius_algebraic_id (a a' b b' c c' d d' z z' : ℂ) :
    ((a * a' - c * c') * z - (c' * d - a' * b)) *
      ((a * a' - c * c') * z' - (c * d' - a * b')) -
      (a * d - b * c) * (a' * d' - b' * c') =
    (a * a' - c * c') * ((a * z + b) * (a' * z' + b') - (c * z + d) * (c' * z' + d')) := by
  ring

private lemma complex_normSq_sub_eq_apollonius {a b c d z : ℂ} (hac : ‖a‖ ≠ ‖c‖) :
    ‖a * z + b‖ ^ 2 - ‖c * z + d‖ ^ 2 =
      (‖a‖ ^ 2 - ‖c‖ ^ 2) * (‖z - apolloniusCenter a b c d‖ ^ 2 -
        apolloniusRadius a b c d ^ 2) := by
  have hD_ne : ‖a‖ ^ 2 - ‖c‖ ^ 2 ≠ 0 := by
    intro h0
    have hsq : ‖a‖ ^ 2 = ‖c‖ ^ 2 := sub_eq_zero.mp h0
    exact hac (by nlinarith [norm_nonneg a, norm_nonneg c])
  let D : ℝ := ‖a‖ ^ 2 - ‖c‖ ^ 2
  let Dc : ℂ := (D : ℂ)
  have hDc_ne : Dc ≠ 0 := Complex.ofReal_ne_zero.mpr hD_ne
  have hnorm_c : ∀ w : ℂ, (‖w‖ : ℂ) ^ 2 = w * starRingEnd ℂ w := fun w ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hDc_def : Dc = a * starRingEnd ℂ a - c * starRingEnd ℂ c := by
    dsimp only [Dc, D]
    push_cast
    rw [hnorm_c a, hnorm_c c]
  have hden_sq : ((|D| : ℝ) : ℂ) ^ 2 = Dc * Dc := by
    rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow, sq]
  have hrad_c : ((apolloniusRadius a b c d : ℝ) : ℂ) ^ 2 =
      ((a * d - b * c) * starRingEnd ℂ (a * d - b * c)) / (Dc * Dc) := by
    rw [apolloniusRadius, Complex.ofReal_div, div_pow, hnorm_c (a * d - b * c), hden_sq]
  have hDc_eq : ((‖a‖ : ℂ) ^ 2 - (‖c‖ : ℂ) ^ 2) =
      a * starRingEnd ℂ a - c * starRingEnd ℂ c := by
    rw [hnorm_c a, hnorm_c c]
  apply Complex.ofReal_injective
  push_cast
  rw [hnorm_c (a * z + b), hnorm_c (c * z + d), hnorm_c (z - apolloniusCenter a b c d),
    hrad_c, apolloniusCenter]
  simp only [map_sub, map_add, map_mul, map_div₀, Complex.conj_ofReal, starRingEnd_self_apply]
  have hzc : (z - (starRingEnd ℂ c * d - starRingEnd ℂ a * b) / Dc) *
      (starRingEnd ℂ z - (c * starRingEnd ℂ d - a * starRingEnd ℂ b) / Dc) =
      ((Dc * z - (starRingEnd ℂ c * d - starRingEnd ℂ a * b)) *
        (Dc * starRingEnd ℂ z - (c * starRingEnd ℂ d - a * starRingEnd ℂ b))) / (Dc * Dc) := by
    field_simp [hDc_ne]
  rw [hzc]
  field_simp [hDc_ne]
  rw [hDc_def, hDc_eq]
  linear_combination (a * starRingEnd ℂ a - c * starRingEnd ℂ c) *
    (apollonius_algebraic_id a (starRingEnd ℂ a) b (starRingEnd ℂ b)
      c (starRingEnd ℂ c) d (starRingEnd ℂ d) z (starRingEnd ℂ z)).symm

/-- For $ad - bc \ne 0$ and $\|a\| \ne \|c\|$, every point $z = (dw - b)/(a - cw)$ with $\|w\| = 1$
and $a - cw \ne 0$ lies on the Apollonius circle $\|z - z_0\| = r_0$. -/
theorem dist_apolloniusCenter_eq_of_unit_circle {a b c d w : ℂ} (hdet : a * d - b * c ≠ 0)
    (hac : ‖a‖ ≠ ‖c‖) (hw : ‖w‖ = 1) (hden : a - c * w ≠ 0) :
    ‖(d * w - b) / (a - c * w) - apolloniusCenter a b c d‖ = apolloniusRadius a b c d := by
  set z : ℂ := (d * w - b) / (a - c * w)
  have hnum : a * z + b = (a * d - b * c) * w / (a - c * w) := by
    dsimp only [z]
    rw [eq_div_iff hden]
    calc
      (a * ((d * w - b) / (a - c * w)) + b) * (a - c * w) =
          a * (((d * w - b) / (a - c * w)) * (a - c * w)) + b * (a - c * w) := by ring
      _ = a * (d * w - b) + b * (a - c * w) := by rw [div_mul_cancel₀ _ hden]
      _ = (a * d - b * c) * w := by ring
  have hden_mob : c * z + d = (a * d - b * c) / (a - c * w) := by
    dsimp only [z]
    rw [eq_div_iff hden]
    calc
      (c * ((d * w - b) / (a - c * w)) + d) * (a - c * w) =
          c * (((d * w - b) / (a - c * w)) * (a - c * w)) + d * (a - c * w) := by ring
      _ = c * (d * w - b) + d * (a - c * w) := by rw [div_mul_cancel₀ _ hden]
      _ = a * d - b * c := by ring
  have hnorm_eq : ‖a * z + b‖ = ‖c * z + d‖ := by
    rw [hnum, hden_mob, norm_div, norm_div, norm_mul, hw, mul_one]
  have hdiff0 : ‖a * z + b‖ ^ 2 - ‖c * z + d‖ ^ 2 = 0 := by rw [hnorm_eq, sub_self]
  rw [complex_normSq_sub_eq_apollonius hac] at hdiff0
  have hD_ne : ‖a‖ ^ 2 - ‖c‖ ^ 2 ≠ 0 := by
    intro h0
    have hsq : ‖a‖ ^ 2 = ‖c‖ ^ 2 := sub_eq_zero.mp h0
    exact hac (by nlinarith [norm_nonneg a, norm_nonneg c])
  have hsq_eq : ‖z - apolloniusCenter a b c d‖ ^ 2 = apolloniusRadius a b c d ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_left hD_ne)
  have hr_pos := apolloniusRadius_pos hdet hac
  nlinarith [norm_nonneg (z - apolloniusCenter a b c d)]

/-! ### 3. Lemma 3.2 (Fixed Center): Almost-Sure $O(\log n)$ Circle Maximum Bound -/

private lemma integral_rpow_neg_half_Icc_le :
    ∀ x : ℝ, (∫ r in Set.Icc (x - 1) (x + 1), |r - x| ^ (-(1 : ℝ) / 2)) ≤ 4 := by
  intro x
  have hshift : (∫ r in Set.Icc (x - 1) (x + 1), |r - x| ^ (-(1 : ℝ) / 2)) =
      ∫ u in Set.Icc (-1 : ℝ) 1, |u| ^ (-(1 : ℝ) / 2) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc,
      ← MeasureTheory.integral_indicator measurableSet_Icc]
    have h1 := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun u : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator (fun t : ℝ ↦ |t| ^ (-(1 : ℝ) / 2)) u) x
    convert h1 using 2
    ext r
    simp only [Set.indicator_apply, Set.mem_Icc]
    split_ifs with h1 h2 h3
    · rfl
    · exfalso; apply h2; constructor <;> linarith
    · exfalso; apply h1; constructor <;> linarith
    · rfl
  rw [hshift, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hint_pos : IntervalIntegrable (fun u : ℝ ↦ |u| ^ (-(1 : ℝ) / 2)) volume 0 1 := by
    have hcongr : Set.EqOn (fun u : ℝ ↦ |u| ^ (-(1 : ℝ) / 2))
        (fun u : ℝ ↦ u ^ (-(1 : ℝ) / 2)) (Set.uIoc 0 1) := by
      intro u hu
      dsimp only
      rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
      rw [abs_of_pos hu.1]
    exact (intervalIntegral.intervalIntegrable_rpow' (r := -(1 : ℝ) / 2) (by norm_num)).congr
      hcongr.symm
  have hint_neg : IntervalIntegrable (fun u : ℝ ↦ |u| ^ (-(1 : ℝ) / 2)) volume (-1) 0 := by
    have hcongr : Set.EqOn (fun u : ℝ ↦ |u| ^ (-(1 : ℝ) / 2))
        (fun u : ℝ ↦ (-u) ^ (-(1 : ℝ) / 2)) (Set.uIoc (-1) 0) := by
      intro u hu
      dsimp only
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hu
      rw [abs_of_nonpos hu.2]
    have h1 : IntervalIntegrable (fun u : ℝ ↦ (0 - u) ^ (-(1 : ℝ) / 2)) volume (-1) 0 := by
      simpa using
        ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 : ℝ) / 2)
          (by norm_num)).comp_sub_left 0).symm
    exact h1.congr (by intro u hu; dsimp only; rw [zero_sub]; exact (hcongr hu).symm)
  have hsplit : (∫ u in (-1 : ℝ)..1, |u| ^ (-(1 : ℝ) / 2)) =
      (∫ u in (-1 : ℝ)..0, |u| ^ (-(1 : ℝ) / 2)) + (∫ u in (0 : ℝ)..1, |u| ^ (-(1 : ℝ) / 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos).symm
  have hpos : (∫ u in (0 : ℝ)..1, |u| ^ (-(1 : ℝ) / 2)) = 2 := by
    have hcongr : Set.EqOn (fun u : ℝ ↦ |u| ^ (-(1 : ℝ) / 2))
        (fun u : ℝ ↦ u ^ (-(1 : ℝ) / 2)) (Set.uIcc 0 1) := by
      intro u hu
      dsimp only
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
      rw [abs_of_nonneg hu.1]
    rw [intervalIntegral.integral_congr hcongr, integral_rpow (Or.inl (by norm_num))]
    norm_num
  have hneg : (∫ u in (-1 : ℝ)..0, |u| ^ (-(1 : ℝ) / 2)) = 2 := by
    have h1 := intervalIntegral.integral_comp_neg (f := fun u : ℝ ↦ |u| ^ (-(1 : ℝ) / 2))
      (a := -1) (b := 0)
    simp only [abs_neg, neg_zero, neg_neg] at h1
    rw [h1, hpos]
  rw [hsplit, hneg, hpos]
  norm_num

/-- **Lemma 3.2** (`\label{lem:upper-bound-potential}`, fixed center $a \in \mathbb{C}$):
for every $a \in \mathbb{C}$, for $\lambda_{\mathbb{R}}$-almost every $r > 0$ and
$\mathbb{P}$-almost every $\omega \in \Omega$, for every $k \in \mathbb{N}$ there is $C > 0$ such
that for all $n \ge \max(k, 2)$ and all $z \in \mathbb{C}$ with $\|z - a\| = r$, $z$ is not a root
of $P_n$ and $\|S_n(z)\| \le n^C$. -/
theorem ae_circle_ratDerivRatio_poly_bound_fixed_center
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℂ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ j, IdentDistrib (Z j) (Z 0) P P) (a : ℂ) :
    ∀ᵐ r : ℝ ∂volume, 0 < r → ∀ᵐ ω ∂P, ∀ k : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, max k 2 ≤ n → ∀ z : ℂ, ‖z - a‖ = r →
        (∀ j ∈ Finset.range n, z ≠ Z j ω) ∧ ‖ratDerivRatio Z k n ω z‖ ≤ (n : ℝ) ^ C := by
  let μa : Measure ℂ := P.map (fun ω ↦ Z 0 ω - a)
  have hZa_meas : Measurable (fun ω ↦ Z 0 ω - a) := (hZ_meas 0).sub measurable_const
  let g : ℂ → ℝ → ℝ≥0∞ := fun w r ↦
    if |r - ‖w‖| ≤ 1 then ENNReal.ofReal (|r - ‖w‖| ^ (-(1 : ℝ) / 2)) else 0
  have hg_meas : Measurable (Function.uncurry g) := by
    have hmeas1 : Measurable (fun q : ℂ × ℝ ↦ |q.2 - ‖q.1‖|) := by fun_prop
    refine Measurable.ite (measurableSet_le hmeas1 measurable_const) ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp (hmeas1.pow_const _)
  have htonelli : (∫⁻ r : ℝ, ∫⁻ w : ℂ, g w r ∂μa) < ⊤ := by
    rw [lintegral_lintegral_swap (f := fun r w ↦ g w r) (hg_meas.comp measurable_swap).aemeasurable]
    have hinner : ∀ w : ℂ, (∫⁻ r : ℝ, g w r) ≤ ENNReal.ofReal 4 := by
      intro w
      have hsupp : (fun r : ℝ ↦ g w r) =
          (Set.Icc (‖w‖ - 1) (‖w‖ + 1)).indicator
            (fun r ↦ ENNReal.ofReal (|r - ‖w‖| ^ (-(1 : ℝ) / 2))) := by
        ext r
        simp only [g, Set.indicator_apply, Set.mem_Icc, abs_sub_le_iff]
        split_ifs with h1 h2 h3
        · rfl
        · exfalso; apply h2; constructor <;> linarith
        · exfalso; apply h1; constructor <;> linarith
        · rfl
      rw [hsupp, lintegral_indicator measurableSet_Icc]
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · exact ENNReal.ofReal_le_ofReal (integral_rpow_neg_half_Icc_le ‖w‖)
      · have hint1 : IntegrableOn (fun r : ℝ ↦ |r - ‖w‖| ^ (-(1 : ℝ) / 2))
            (Set.Icc (‖w‖ - 1) (‖w‖ + 1)) := by
          rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
          have hleft : IntervalIntegrable (fun r : ℝ ↦ |r - ‖w‖| ^ (-(1 : ℝ) / 2)) volume
              (‖w‖ - 1) ‖w‖ := by
            have hneg_eq : Set.EqOn (fun r : ℝ ↦ |r - ‖w‖| ^ (-(1 : ℝ) / 2))
                (fun r : ℝ ↦ (‖w‖ - r) ^ (-(1 : ℝ) / 2)) (Set.uIoc (‖w‖ - 1) ‖w‖) := by
              intro r hr
              dsimp only
              rw [Set.uIoc_of_le (by linarith : ‖w‖ - 1 ≤ ‖w‖)] at hr
              rw [abs_of_nonpos (sub_nonpos.mpr hr.2), neg_sub]
            have h1 : IntervalIntegrable (fun r : ℝ ↦ (‖w‖ - r) ^ (-(1 : ℝ) / 2)) volume
                (‖w‖ - 1) ‖w‖ := by
              simpa using
                ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 : ℝ) / 2)
                  (by norm_num)).comp_sub_left ‖w‖).symm
            exact h1.congr hneg_eq.symm
          have hright : IntervalIntegrable (fun r : ℝ ↦ |r - ‖w‖| ^ (-(1 : ℝ) / 2)) volume
              ‖w‖ (‖w‖ + 1) := by
            have hpos_eq : Set.EqOn (fun r : ℝ ↦ |r - ‖w‖| ^ (-(1 : ℝ) / 2))
                (fun r : ℝ ↦ (r - ‖w‖) ^ (-(1 : ℝ) / 2)) (Set.uIoc ‖w‖ (‖w‖ + 1)) := by
              intro r hr
              dsimp only
              rw [Set.uIoc_of_le (by linarith : ‖w‖ ≤ ‖w‖ + 1)] at hr
              rw [abs_of_nonneg (sub_nonneg.mpr hr.1.le)]
            have h1 : IntervalIntegrable (fun r : ℝ ↦ (r - ‖w‖) ^ (-(1 : ℝ) / 2)) volume
                ‖w‖ (‖w‖ + 1) := by
              simpa [add_comm] using
                (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 : ℝ) / 2)
                  (by norm_num)).comp_sub_right ‖w‖
            exact h1.congr hpos_eq.symm
          simpa [sub_sub_cancel, add_sub_cancel_left] using hleft.trans hright
        exact hint1
      · exact Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    calc
      (∫⁻ w : ℂ, (∫⁻ r : ℝ, g w r) ∂μa) ≤ ∫⁻ _w : ℂ, ENNReal.ofReal 4 ∂μa :=
        lintegral_mono hinner
      _ = ENNReal.ofReal 4 * μa Set.univ := lintegral_const _
      _ < ⊤ := by rw [measure_univ, mul_one]; exact ENNReal.ofReal_lt_top
  have hae_r : ∀ᵐ r : ℝ ∂volume, (∫⁻ w : ℂ, g w r ∂μa) < ⊤ :=
    ae_lt_top (hg_meas.comp measurable_swap).lintegral_prod_right' htonelli.ne
  have hatoms : ∀ᵐ r : ℝ ∂volume, P {ω | ‖Z 0 ω - a‖ = r} = 0 := by
    let S_eq : Set (Ω × ℝ) := {q : Ω × ℝ | ‖Z 0 q.1 - a‖ = q.2}
    have hS_meas : MeasurableSet S_eq :=
      (isClosed_eq (continuous_norm.comp (continuous_fst.sub continuous_const))
        continuous_snd).measurableSet.preimage
        (((hZ_meas 0).comp measurable_fst).prodMk measurable_snd)
    have hnull_ωr : (P.prod volume) S_eq = 0 := by
      rw [Measure.measure_prod_null hS_meas]
      refine Filter.Eventually.of_forall fun ω : Ω ↦ ?_
      have hfib : Prod.mk ω ⁻¹' S_eq = ({‖Z 0 ω - a‖} : Set ℝ) := by
        ext r; simp [S_eq]
      dsimp only
      simp [hfib]
    have hnull_rω : (volume.prod P) (Prod.swap ⁻¹' S_eq) = 0 := by
      rw [← Measure.map_apply measurable_swap hS_meas, Measure.prod_swap, hnull_ωr]
    have hae := (Measure.measure_prod_null (measurable_swap hS_meas)).mp hnull_rω
    filter_upwards [hae] with r hr
    simpa [Pi.zero_apply, S_eq] using hr
  filter_upwards [hae_r, hatoms] with r hr_fin hr_atom hr_pos
  let φ : ℂ → ℝ := fun w ↦ |r - ‖w‖| ^ (-(1 : ℝ) / 2)
  have hφ_meas : Measurable φ := by fun_prop
  have hφ_int : Integrable (fun ω ↦ φ (Z 0 ω - a)) P := by
    change Integrable (φ ∘ fun ω ↦ Z 0 ω - a) P
    rw [← integrable_map_measure (f := fun ω ↦ Z 0 ω - a) (g := φ)
      hφ_meas.aestronglyMeasurable hZa_meas.aemeasurable]
    refine ⟨hφ_meas.aestronglyMeasurable, ?_⟩
    have hle : ∀ w : ℂ, (‖φ w‖ₑ : ℝ≥0∞) ≤ 1 + g w r := by
      intro w
      dsimp only [φ, g]
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _)]
      split_ifs with h1
      · exact le_add_of_nonneg_left zero_le_one
      · push Not at h1
        have hpow_le : |r - ‖w‖| ^ (-(1 : ℝ) / 2) ≤ 1 := by
          rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg (abs_nonneg _),
            inv_le_one₀ (Real.rpow_pos_of_pos (by linarith) _)]
          exact Real.one_le_rpow h1.le (by norm_num)
        exact le_add_of_le_of_nonneg (ENNReal.ofReal_le_one.mpr hpow_le) zero_le
    calc
      (∫⁻ w : ℂ, ‖φ w‖ₑ ∂μa) ≤ ∫⁻ w : ℂ, (1 + g w r) ∂μa := lintegral_mono hle
      _ = (∫⁻ _w : ℂ, 1 ∂μa) + (∫⁻ w : ℂ, g w r ∂μa) :=
        lintegral_add_left measurable_const _
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨by simp, hr_fin⟩
  have hZa_indep : Pairwise ((· ⟂ᵢ[P] ·) on fun j ω ↦ φ (Z j ω - a)) := by
    intro i j hij
    exact (hZ_indep.indepFun hij).comp (hφ_meas.comp (measurable_id.sub measurable_const))
      (hφ_meas.comp (measurable_id.sub measurable_const))
  have hZa_ident : ∀ j, IdentDistrib (fun ω ↦ φ (Z j ω - a)) (fun ω ↦ φ (Z 0 ω - a)) P P :=
    fun j ↦ (hZ_ident j).comp (hφ_meas.comp (measurable_id.sub measurable_const))
  have hslln := ProbabilityTheory.strong_law_ae
    (fun j ω ↦ φ (Z j ω - a)) hφ_int hZa_indep hZa_ident
  have h_ne_r : ∀ᵐ ω ∂P, ∀ j : ℕ, ‖Z j ω - a‖ ≠ r := by
    rw [ae_all_iff]
    intro j
    have h0 : P {ω | ‖Z j ω - a‖ = r} = 0 := by
      have hid := (hZ_ident j).measure_mem_eq (s := {w : ℂ | ‖w - a‖ = r})
        (isClosed_eq (continuous_norm.comp (continuous_id.sub continuous_const))
          continuous_const).measurableSet
      change P (Z j ⁻¹' {w | ‖w - a‖ = r}) = 0
      rw [hid]
      exact hr_atom
    exact ae_iff.mpr (by simpa using h0)
  filter_upwards [hslln, h_ne_r] with ω hlim hne_all k
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let N₁ : ℕ := max N₀ 1
  let M₀ : ℝ := |∫ ω', φ (Z 0 ω' - a) ∂P| + 1
  have hM₀_pos : 0 < M₀ := by positivity
  let Bmax : ℝ := ∑ j ∈ Finset.range N₁, φ (Z j ω - a)
  let K₁ : ℝ := M₀ + Bmax + 1
  have hK₁_pos : 1 ≤ K₁ := by
    have : 0 ≤ Bmax := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    linarith
  have hsum_bound : ∀ n : ℕ, ∑ j ∈ Finset.range n, φ (Z j ω - a) ≤ K₁ * (n : ℝ) := by
    intro n
    by_cases hn_lt : n < N₁
    · have hle_B : ∑ j ∈ Finset.range n, φ (Z j ω - a) ≤ Bmax :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn_lt.le)
          (fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
        nlinarith
    · push Not at hn_lt
      have hn1_nat : 1 ≤ n := le_trans (le_max_right N₀ 1) hn_lt
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdist := hN₀ n (le_trans (le_max_left N₀ 1) hn_lt)
      rw [Real.dist_eq, abs_lt, smul_eq_mul, inv_mul_eq_div] at hdist
      have hdiv : (∑ j ∈ Finset.range n, φ (Z j ω - a)) / (n : ℝ) ≤ M₀ := by
        linarith [le_abs_self (∫ ω', φ (Z 0 ω' - a) ∂P)]
      rw [div_le_iff₀ hn_pos] at hdiv
      have : 0 ≤ Bmax := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      nlinarith
  let C : ℝ := 2 * (k : ℝ) * (K₁ + 2) + 1
  refine ⟨C, by positivity, fun n hn z hz ↦ ?_⟩
  have hz_ne : ∀ j ∈ Finset.range n, z ≠ Z j ω := by
    intro j _ hzj
    apply hne_all j
    rw [← hzj, hz]
  refine ⟨hz_ne, ?_⟩
  rw [ratDerivRatio_eq_sum_powersetCard Z k n ω hz_ne]
  have hinv_le : ∀ j ∈ Finset.range n, ‖(z - Z j ω)⁻¹‖ ≤ φ (Z j ω - a) ^ 2 := by
    intro j _
    have htri : |r - ‖Z j ω - a‖| ≤ ‖z - Z j ω‖ := by
      rw [← hz]
      have h1 : ‖z - a‖ - ‖Z j ω - a‖ ≤ ‖(z - a) - (Z j ω - a)‖ := norm_sub_norm_le _ _
      have h2 : ‖Z j ω - a‖ - ‖z - a‖ ≤ ‖(Z j ω - a) - (z - a)‖ := norm_sub_norm_le _ _
      rw [sub_sub_sub_cancel_right] at h1
      rw [sub_sub_sub_cancel_right, norm_sub_rev (Z j ω) z] at h2
      exact abs_sub_le_iff.mpr ⟨h1, h2⟩
    have hphi_sq : φ (Z j ω - a) ^ 2 = |r - ‖Z j ω - a‖|⁻¹ := by
      dsimp only [φ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      norm_num [Real.rpow_neg_one]
    rw [norm_inv, hphi_sq]
    exact inv_anti₀ (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm (hne_all j)))) htri
  have hsum_sq_le : ∑ j ∈ Finset.range n, ‖(z - Z j ω)⁻¹‖ ≤
      (∑ j ∈ Finset.range n, φ (Z j ω - a)) ^ 2 := by
    calc
      ∑ j ∈ Finset.range n, ‖(z - Z j ω)⁻¹‖ ≤
          ∑ j ∈ Finset.range n, φ (Z j ω - a) ^ 2 := Finset.sum_le_sum hinv_le
      _ ≤ (∑ j ∈ Finset.range n, φ (Z j ω - a)) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hprod_bound : ∀ t ∈ (Finset.range n).powersetCard k,
      ‖∏ j ∈ t, (z - Z j ω)⁻¹‖ ≤ (K₁ * (n : ℝ)) ^ (2 * k) := by
    intro t ht
    rw [Finset.mem_powersetCard] at ht
    rw [norm_prod]
    have h1 : ∏ j ∈ t, ‖(z - Z j ω)⁻¹‖ ≤
        ∏ _j ∈ t, ((K₁ * (n : ℝ)) ^ 2) := by
      have hsub : t ⊆ Finset.range n := ht.1
      have h_el : ∀ j ∈ t, ‖(z - Z j ω)⁻¹‖ ≤ (K₁ * (n : ℝ)) ^ 2 := by
        intro j hj
        calc
          ‖(z - Z j ω)⁻¹‖ ≤ ∑ m ∈ Finset.range n, ‖(z - Z m ω)⁻¹‖ :=
            Finset.single_le_sum (f := fun m ↦ ‖(z - Z m ω)⁻¹‖)
              (fun _ _ ↦ norm_nonneg _) (hsub hj)
          _ ≤ (∑ m ∈ Finset.range n, φ (Z m ω - a)) ^ 2 := hsum_sq_le
          _ ≤ (K₁ * (n : ℝ)) ^ 2 := by
            gcongr
            exact hsum_bound n
      clear ht
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (h_el a (Finset.mem_insert_self a s))
          (ih (Finset.Subset.trans (Finset.subset_insert a s) hsub)
            fun x hx ↦ h_el x (Finset.mem_insert_of_mem hx))
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    rw [Finset.prod_const, ht.2, ← pow_mul] at h1
    exact h1
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
    have : 2 ≤ n := le_trans (le_max_right k 2) hn
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hcard_le : ((Finset.range n).powersetCard k).card ≤ n ^ k := by
    rw [Finset.card_powersetCard, Finset.card_range]
    exact Nat.choose_le_pow n k
  calc
    ‖∑ t ∈ (Finset.range n).powersetCard k, ∏ j ∈ t, (z - Z j ω)⁻¹‖ ≤
        ∑ t ∈ (Finset.range n).powersetCard k, ‖∏ j ∈ t, (z - Z j ω)⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ _t ∈ (Finset.range n).powersetCard k, (K₁ * (n : ℝ)) ^ (2 * k) :=
        Finset.sum_le_sum hprod_bound
    _ = (((Finset.range n).powersetCard k).card : ℝ) * (K₁ * (n : ℝ)) ^ (2 * k) := by
        simp [nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ k * (K₁ * (n : ℝ)) ^ (2 * k) := by
        gcongr
        exact_mod_cast hcard_le
    _ = K₁ ^ (2 * k) * (n : ℝ) ^ (3 * k) := by
        rw [mul_pow, ← mul_assoc, mul_comm ((n : ℝ) ^ k), mul_assoc, ← pow_add]
        ring
    _ ≤ (n : ℝ) ^ C := by
        have hK_pow : K₁ ^ (2 * k) ≤ (n : ℝ) ^ (2 * (k : ℝ) * K₁) := by
          have hK_le_exp : K₁ ≤ (n : ℝ) ^ K₁ := by
            calc
              K₁ ≤ (2 : ℝ) ^ K₁ := by
                let m : ℕ := ⌈K₁⌉₊
                have hm_ge1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr
                  (Nat.ceil_pos.mpr (by linarith)).ne'
                have hm_sub : ((m - 1 : ℕ) : ℝ) ≤ K₁ := by
                  have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ K₁)
                  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
                    simpa using Nat.cast_sub hm_ge1
                  linarith
                have hnat : ∀ q : ℕ, 1 ≤ q → q ≤ 2 ^ (q - 1) := by
                  intro q hq
                  induction q with
                  | zero => omega
                  | succ r ih =>
                    rcases eq_or_ne r 0 with rfl | hr0
                    · simp
                    · rcases eq_or_ne r 1 with rfl | hr1
                      · norm_num
                      · have hih := ih (by omega)
                        have h2le : 2 ≤ 2 ^ (r - 1) := le_trans (by omega) hih
                        have hsub_s : r + 1 - 1 = (r - 1) + 1 := by omega
                        rw [hsub_s, pow_succ]
                        omega
                have h2pow : (m : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by exact_mod_cast hnat m hm_ge1
                calc
                  K₁ ≤ (m : ℝ) := Nat.le_ceil K₁
                  _ ≤ (2 : ℝ) ^ (m - 1) := h2pow
                  _ = (2 : ℝ) ^ (((m - 1 : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
                  _ ≤ (2 : ℝ) ^ K₁ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_sub
              _ ≤ (n : ℝ) ^ K₁ := Real.rpow_le_rpow (by norm_num) hn2 (by linarith)
          calc
            K₁ ^ (2 * k) = K₁ ^ ((2 * k : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
            _ ≤ ((n : ℝ) ^ K₁) ^ ((2 * k : ℕ) : ℝ) :=
              Real.rpow_le_rpow (by linarith) hK_le_exp (Nat.cast_nonneg _)
            _ = (n : ℝ) ^ (2 * (k : ℝ) * K₁) := by
              rw [← Real.rpow_mul hn_pos.le]
              push_cast
              ring
        calc
          K₁ ^ (2 * k) * (n : ℝ) ^ (3 * k) ≤
              (n : ℝ) ^ (2 * (k : ℝ) * K₁) * (n : ℝ) ^ ((3 * k : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]
            exact mul_le_mul_of_nonneg_right hK_pow (pow_nonneg hn_pos.le _)
          _ = (n : ℝ) ^ (2 * (k : ℝ) * K₁ + 3 * (k : ℝ)) := by
            rw [← Real.rpow_add hn_pos]
            push_cast
            ring
          _ ≤ (n : ℝ) ^ C := by
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            dsimp only [C]
            linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]

/-! ### 4. Fact 3.4: Strong Law of Large Numbers for Möbius Potentials -/

private lemma measurable_mobiusModulus_coe (a b c d : ℂ) :
    Measurable (fun z : ℂ ↦ Complex.mobiusModulus a b c d (z : OnePoint ℂ)) := by
  have heq : (fun z : ℂ ↦ Complex.mobiusModulus a b c d (z : OnePoint ℂ)) =
      fun z : ℂ ↦ ENNReal.ofReal ‖a * z + b‖ / ENNReal.ofReal ‖c * z + d‖ := by
    ext z
    exact Complex.mobiusModulus_apply a b c d z
  rw [heq]
  exact (ENNReal.measurable_ofReal.comp (by fun_prop)).div
    (ENNReal.measurable_ofReal.comp (by fun_prop))

/-- **Fact 3.4** (`\label{fact:LLN-application}`): for every Möbius tuple $(a, b, c, d) \in
\mathbb{C}^4$, for $\mathbb{P}$-almost every $\omega \in \Omega$,
$\int_{\mathbb{C}} \log_- |\psi(z)|\,d\mu_n(z) \to \int_{\mathbb{C}} \log_- |\psi(z)|\,d\mu(z)$
as $n \to \infty$. -/
theorem lln_application
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℂ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ j, IdentDistrib (Z j) (Z 0) P P)
    (a b c d : ℂ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ ∫⁻ z : ℂ, ENNReal.logMinus (Complex.mobiusModulus a b c d (z : OnePoint ℂ))
        ∂(rootEmpiricalMeasure Z n ω : Measure ℂ))
      atTop
      (nhds (∫⁻ z : ℂ, ENNReal.logMinus (Complex.mobiusModulus a b c d (z : OnePoint ℂ))
        ∂(P.map (Z 0)))) := by
  let g : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.logMinus (Complex.mobiusModulus a b c d (z : OnePoint ℂ))
  have hg_meas : Measurable g :=
    ENNReal.continuous_logMinus.measurable.comp (measurable_mobiusModulus_coe a b c d)
  have htrunc : ∀ M : ℕ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, (min (g (Z j ω)) (M : ℝ≥0∞)).toReal) / (n : ℝ))
        atTop (nhds (∫ ω', (min (g (Z 0 ω')) (M : ℝ≥0∞)).toReal ∂P)) := by
    intro M
    let fM : ℂ → ℝ := fun z ↦ (min (g z) (M : ℝ≥0∞)).toReal
    have hfM_meas : Measurable fM :=
      (hg_meas.min measurable_const).ennreal_toReal
    have hfM_int : Integrable (fun ω ↦ fM (Z 0 ω)) P := by
      refine Integrable.of_bound (hfM_meas.comp (hZ_meas 0)).aestronglyMeasurable (M : ℝ) ?_
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      have hle : min (g (Z 0 ω)) (M : ℝ≥0∞) ≤ (M : ℝ≥0∞) := min_le_right _ _
      exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) hle)
        (ENNReal.natCast_ne_top M)).mpr hle |>.trans (by simp)
    have h_indep : Pairwise fun i j ↦ (fun ω ↦ fM (Z i ω)) ⟂ᵢ[P] (fun ω ↦ fM (Z j ω)) :=
      fun i j hij ↦ (hZ_indep.indepFun hij).comp hfM_meas hfM_meas
    have h_ident : ∀ j, IdentDistrib (fun ω ↦ fM (Z j ω)) (fun ω ↦ fM (Z 0 ω)) P P :=
      fun j ↦ (hZ_ident j).comp hfM_meas
    have hs := ProbabilityTheory.strong_law_ae (fun j ω ↦ fM (Z j ω)) hfM_int h_indep h_ident
    filter_upwards [hs] with ω hω
    simpa [smul_eq_mul, inv_mul_eq_div, fM] using hω
  have hall_M : ∀ᵐ ω ∂P, ∀ M : ℕ,
      Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, (min (g (Z j ω)) (M : ℝ≥0∞)).toReal) / (n : ℝ))
        atTop (nhds (∫ ω', (min (g (Z 0 ω')) (M : ℝ≥0∞)).toReal ∂P)) :=
    ae_all_iff.mpr htrunc
  by_cases hfin : (∫⁻ z : ℂ, g z ∂(P.map (Z 0))) < ⊤
  · have h_ae_lt : ∀ᵐ ω ∂P, g (Z 0 ω) < ⊤ := by
      rw [lintegral_map hg_meas (hZ_meas 0)] at hfin
      exact ae_lt_top (hg_meas.comp (hZ_meas 0)) hfin.ne
    have h_all_lt : ∀ᵐ ω ∂P, ∀ j : ℕ, g (Z j ω) < ⊤ := by
      rw [ae_all_iff]
      intro j
      have heq0 : P {ω | g (Z j ω) = ⊤} = P {ω | g (Z 0 ω) = ⊤} :=
        (hZ_ident j).measure_mem_eq ((measurableSet_singleton (⊤ : ℝ≥0∞)).preimage hg_meas)
      have h0 : P {ω | g (Z 0 ω) = ⊤} = 0 := by
        simpa [ae_iff] using h_ae_lt
      exact ae_iff.mpr (by simpa [heq0] using h0)
    have hf_int : Integrable (fun ω ↦ (g (Z 0 ω)).toReal) P := by
      refine ⟨(hg_meas.comp (hZ_meas 0)).ennreal_toReal.aestronglyMeasurable, ?_⟩
      rw [lintegral_map hg_meas (hZ_meas 0)] at hfin
      calc
        (∫⁻ ω, ‖(g (Z 0 ω)).toReal‖ₑ ∂P) = ∫⁻ ω, ENNReal.ofReal (g (Z 0 ω)).toReal ∂P := by
          refine lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal ENNReal.toReal_nonneg
        _ ≤ ∫⁻ ω, g (Z 0 ω) ∂P := lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le
        _ < ⊤ := hfin
    have h_indep : Pairwise fun i j ↦
        (fun ω ↦ (g (Z i ω)).toReal) ⟂ᵢ[P] (fun ω ↦ (g (Z j ω)).toReal) :=
      fun i j hij ↦ (hZ_indep.indepFun hij).comp hg_meas.ennreal_toReal hg_meas.ennreal_toReal
    have h_ident : ∀ j,
        IdentDistrib (fun ω ↦ (g (Z j ω)).toReal) (fun ω ↦ (g (Z 0 ω)).toReal) P P :=
      fun j ↦ (hZ_ident j).comp hg_meas.ennreal_toReal
    have hslln := ProbabilityTheory.strong_law_ae
      (fun j ω ↦ (g (Z j ω)).toReal) hf_int h_indep h_ident
    filter_upwards [hslln, h_all_lt] with ω hlim hlt_all
    have hmean_eq : ENNReal.ofReal (∫ ω', (g (Z 0 ω')).toReal ∂P) =
        ∫⁻ z : ℂ, g z ∂(P.map (Z 0)) := by
      rw [lintegral_map hg_meas (hZ_meas 0),
        ofReal_integral_eq_lintegral_ofReal hf_int
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
      refine lintegral_congr_ae ?_
      filter_upwards [h_ae_lt] with ω' hω'
      exact ENNReal.ofReal_toReal hω'.ne
    rw [← hmean_eq]
    have h_evt_eq : (fun n : ℕ ↦ ∫⁻ z : ℂ, g z ∂(rootEmpiricalMeasure Z n ω : Measure ℂ)) =ᶠ[atTop]
        fun n : ℕ ↦ ENNReal.ofReal ((∑ j ∈ Finset.range n, (g (Z j ω)).toReal) / (n : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [lintegral_rootEmpiricalMeasure Z hn ω hg_meas]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le),
        ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
      congr 2
      ext j
      exact (ENNReal.ofReal_toReal (hlt_all j).ne).symm
    have hlim' : Tendsto
        (fun n : ℕ ↦ (∑ j ∈ Finset.range n, (g (Z j ω)).toReal) / (n : ℝ))
        atTop (nhds (∫ ω', (g (Z 0 ω')).toReal ∂P)) := by
      simpa [smul_eq_mul, inv_mul_eq_div] using hlim
    rw [Filter.tendsto_congr' h_evt_eq]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim'
  · push Not at hfin
    have htop : (∫⁻ z : ℂ, g z ∂(P.map (Z 0))) = ⊤ := top_le_iff.mp hfin
    rw [htop]
    filter_upwards [hall_M] with ω hM_all
    rw [ENNReal.tendsto_nhds_top_iff_nnreal]
    intro B
    have hsup : (⨆ M : ℕ, ∫⁻ z : ℂ, min (g z) (M : ℝ≥0∞) ∂(P.map (Z 0))) = ⊤ := by
      rw [← lintegral_iSup (fun M ↦ hg_meas.min measurable_const)
        (fun _ _ hle z ↦ min_le_min_left _ (Nat.cast_le.mpr hle))]
      have hpt : ∀ z : ℂ, (⨆ M : ℕ, min (g z) (M : ℝ≥0∞)) = g z := by
        intro z
        by_cases hgz : g z = ⊤
        · simp only [hgz, min_top_left, ENNReal.iSup_natCast]
        · obtain ⟨M, hM⟩ := exists_nat_gt (g z).toReal
          refine le_antisymm (iSup_le fun _ ↦ min_le_left _ _) ?_
          refine le_trans ?_ (le_iSup (fun M : ℕ ↦ min (g z) (M : ℝ≥0∞)) M)
          have hle_M : g z ≤ (M : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_toReal hgz, ← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal hM.le
          exact le_of_eq (min_eq_left hle_M).symm
      simp_rw [hpt]
      exact htop
    have hB_lt : (B : ℝ≥0∞) + 1 < ⨆ M : ℕ, ∫⁻ z : ℂ, min (g z) (M : ℝ≥0∞) ∂(P.map (Z 0)) := by
      rw [hsup]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, ENNReal.one_lt_top⟩
    obtain ⟨M, hM_gt⟩ := lt_iSup_iff.mp hB_lt
    have hmean_M : ENNReal.ofReal (∫ ω', (min (g (Z 0 ω')) (M : ℝ≥0∞)).toReal ∂P) =
        ∫⁻ z : ℂ, min (g z) (M : ℝ≥0∞) ∂(P.map (Z 0)) := by
      have hfM_meas : Measurable (fun z : ℂ ↦ (min (g z) (M : ℝ≥0∞)).toReal) :=
        (hg_meas.min measurable_const).ennreal_toReal
      have hfM_int : Integrable (fun ω' ↦ (min (g (Z 0 ω')) (M : ℝ≥0∞)).toReal) P := by
        refine Integrable.of_bound (hfM_meas.comp (hZ_meas 0)).aestronglyMeasurable (M : ℝ) ?_
        refine Filter.Eventually.of_forall fun ω' ↦ ?_
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        have hle : min (g (Z 0 ω')) (M : ℝ≥0∞) ≤ (M : ℝ≥0∞) := min_le_right _ _
        exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) hle)
          (ENNReal.natCast_ne_top M)).mpr hle |>.trans (by simp)
      rw [lintegral_map (hg_meas.min measurable_const) (hZ_meas 0),
        ofReal_integral_eq_lintegral_ofReal hfM_int
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
      refine lintegral_congr fun ω' ↦ ?_
      have hne_top : min (g (Z 0 ω')) (M : ℝ≥0∞) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_right _ _)
      exact ENNReal.ofReal_toReal hne_top
    have hlim_M : Tendsto
        (fun n : ℕ ↦ ENNReal.ofReal
          ((∑ j ∈ Finset.range n, (min (g (Z j ω)) (M : ℝ≥0∞)).toReal) / (n : ℝ)))
        atTop (nhds (∫⁻ z : ℂ, min (g z) (M : ℝ≥0∞) ∂(P.map (Z 0)))) := by
      rw [← hmean_M]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hM_all M)
    have h_evt_gt : ∀ᶠ n : ℕ in atTop,
        (B : ℝ≥0∞) < ENNReal.ofReal
          ((∑ j ∈ Finset.range n, (min (g (Z j ω)) (M : ℝ≥0∞)).toReal) / (n : ℝ)) :=
      hlim_M.eventually (Ioi_mem_nhds
        (lt_trans (ENNReal.lt_add_right ENNReal.coe_ne_top one_ne_zero) hM_gt))
    filter_upwards [Filter.eventually_ge_atTop 1, h_evt_gt] with n hn hgt
    refine lt_of_lt_of_le hgt ?_
    rw [lintegral_rootEmpiricalMeasure Z hn ω hg_meas]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le),
      ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
    have hne_top : min (g (Z j ω)) (M : ℝ≥0∞) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_right _ _)
    rw [ENNReal.ofReal_toReal hne_top]
    exact min_le_left _ _

end Papers.arxiv_2307_06788
