module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Qi Chen, Zhao-Feng Ge, "A Regularized
   $(XP)^2$ Model", arXiv:2308.11648 (v2), https://arxiv.org/abs/2308.11648, DOI:
   https://doi.org/10.1088/1402-4896/ad25d4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.StirlingRightHalf
public import Mathlib.NumberTheory.LSeries.HardyZ
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2308_11648.RiemannSiegelAFE

/-!
# Riemann–Siegel Phase, Hardy $Z$-Function, and Truncated-Sum Approximation

Formalizes the Riemann–Siegel phase $\theta(E)$, Hardy's $Z$-function factorization
$Z(E) = e^{i\theta(E)}\zeta(\frac{1}{2} + iE)$, the Stirling asymptotic for $\theta(E)$, and the
unsmoothed Hardy–Littlewood / Riemann–Siegel truncated-sum approximation
$Z(E) = 2\sum_{n=1}^{\lfloor\sqrt{E/(2\pi)}\rfloor} n^{-1/2}\cos(\theta(E) - E\ln n) +
O(E^{-1/4})$ for the Riemann–Siegel comparison in Section 3 (`article2-v5.tex:299-345`) of
Yu-Qi Chen and Zhao-Feng Ge, *A Regularized $(XP)^2$ Model* (`arXiv:2308.11648v2`), using
standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_11648

open Complex Filter Real
open scoped ComplexConjugate Topology

/-! ### Riemann–Siegel $\theta$-Function and Hardy $Z$-Function -/

/-- Riemann–Siegel $\theta$-function, reusing `Nat.ExplicitPrimeAbundancy.riemannSiegelTheta`:
$\theta(E) = \mathrm{Im}\,\ln\Gamma\!\bigl(\frac{1}{4} + \frac{i E}{2}\bigr) -
\frac{E}{2}\ln\pi$. -/
abbrev riemannSiegelTheta : ℝ → ℝ :=
  Nat.ExplicitPrimeAbundancy.riemannSiegelTheta

/-- Definitional expansion of `riemannSiegelTheta`. -/
theorem riemannSiegelTheta_def :
    riemannSiegelTheta = fun E : ℝ ↦
      (TauCeti.logGamma (1 / 4 + (E / 2 : ℝ) * Complex.I)).im - (E / 2) * Real.log Real.pi :=
  rfl

/-- Pointwise evaluation of `riemannSiegelTheta`. -/
theorem riemannSiegelTheta_apply (E : ℝ) :
    riemannSiegelTheta E =
      (TauCeti.logGamma (1 / 4 + (E / 2 : ℝ) * Complex.I)).im - (E / 2) * Real.log Real.pi :=
  rfl

/-- Value of `riemannSiegelTheta` at $E = 0$: $\theta(0) = 0$. -/
@[simp] theorem riemannSiegelTheta_zero : riemannSiegelTheta 0 = 0 := by
  rw [riemannSiegelTheta_apply]
  have h14 : (1 / 4 : ℂ) + ((0 / 2 : ℝ) : ℂ) * Complex.I = ((1 / 4 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h14, TauCeti.logGamma_ofReal (by norm_num)]
  simp

/-- Exact phase factorization of Hardy's $Z$-function:
$Z(E) = \exp(i\theta(E))\,\zeta(\frac{1}{2} + iE)$ for every $E \in \mathbb{R}$. -/
theorem hardyZ_eq_exp_I_theta_mul_riemannZeta (E : ℝ) :
    (_root_.hardyZ E : ℂ) =
      Complex.exp (Complex.I * (riemannSiegelTheta E : ℂ)) *
        riemannZeta (1 / 2 + (E : ℂ) * Complex.I) := by
  set s : ℂ := 1 / 2 + (E : ℂ) * Complex.I
  have hs_re : 0 < s.re := by simp [s]
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs_re
  have hGammaℝ0 : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs_re
  have hphase : Complex.Gammaℝ s / (‖Complex.Gammaℝ s‖ : ℂ) =
      Complex.exp (Complex.I * (riemannSiegelTheta E : ℂ)) := by
    rw [mul_comm Complex.I]
    exact (Nat.ExplicitPrimeAbundancy.exp_riemannSiegelTheta_mul_I E).symm
  rw [ofReal_hardyZ, riemannZeta_def_of_ne_zero hs0, ← hphase, mul_comm (Complex.Gammaℝ s / _),
    div_mul_div_cancel₀ hGammaℝ0]

/-- High-energy Stirling asymptotic of `riemannSiegelTheta`:
$\theta(E) - \bigl(\frac{E}{2}\ln\frac{E}{2\pi e} - \frac{\pi}{8}\bigr) \to 0$ as
$E \to \infty$. -/
theorem tendsto_riemannSiegelTheta_sub_asymp_atTop :
    Tendsto (fun E ↦ riemannSiegelTheta E -
        ((E / 2) * Real.log (E / (2 * Real.pi * Real.exp 1)) - Real.pi / 8))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound_lim : Tendsto (fun E : ℝ ↦ 1 / (5 * E ^ 2) + 1 / (48 * E)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun E : ℝ ↦ (1 : ℝ) / (5 * E ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num))
    have h2 : Tendsto (fun E : ℝ ↦ (1 : ℝ) / (48 * E)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
    simpa only [add_zero] using h1.add h2
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_lim
  filter_upwards [eventually_ge_atTop (10 : ℝ)] with E hE
  have hst := Nat.ExplicitPrimeAbundancy.abs_riemannSiegelTheta_sub_asymp_le hE
  rw [Real.norm_eq_abs,
    show riemannSiegelTheta E - ((E / 2) * Real.log (E / (2 * Real.pi * Real.exp 1)) -
        Real.pi / 8) =
      (riemannSiegelTheta E - ((E / 2) * Real.log (E / (2 * Real.pi * Real.exp 1)) -
        Real.pi / 8 + 1 / (48 * E))) + 1 / (48 * E) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (48 * E))]
  linarith

/-- The $n$-th summand in the Riemann–Siegel main sum:
$\mathrm{Re}\exp\bigl[i(\theta(E) - E\ln n) - \frac{1}{2}\ln n\bigr]$. -/
def riemannSiegelSummand (E : ℝ) (n : ℕ) : ℝ :=
  (Complex.exp (Complex.I * ((riemannSiegelTheta E - E * Real.log n : ℝ) : ℂ) -
    (1 / 2 : ℂ) * (Real.log n : ℂ))).re

/-- Definitional expansion of `riemannSiegelSummand`. -/
theorem riemannSiegelSummand_def (E : ℝ) :
    riemannSiegelSummand E = fun n : ℕ ↦
      (Complex.exp (Complex.I * ((riemannSiegelTheta E - E * Real.log n : ℝ) : ℂ) -
        (1 / 2 : ℂ) * (Real.log n : ℂ))).re := by
  rfl

/-- Pointwise evaluation of `riemannSiegelSummand`. -/
@[simp] theorem riemannSiegelSummand_apply (E : ℝ) (n : ℕ) :
    riemannSiegelSummand E n =
      (Complex.exp (Complex.I * ((riemannSiegelTheta E - E * Real.log n : ℝ) : ℂ) -
        (1 / 2 : ℂ) * (Real.log n : ℂ))).re := by
  rfl

/-- Closed cosine form of `riemannSiegelSummand` for $1 \le n$:
$n^{-1/2}\cos(\theta(E) - E\ln n)$. -/
theorem riemannSiegelSummand_eq (E : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    riemannSiegelSummand E n =
      (n : ℝ) ^ (-1 / 2 : ℝ) * Real.cos (riemannSiegelTheta E - E * Real.log n) := by
  set φ : ℝ := riemannSiegelTheta E - E * Real.log n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [riemannSiegelSummand_apply,
    show Complex.I * (φ : ℂ) - (1 / 2 : ℂ) * (Real.log n : ℂ) =
      ((-(1 / 2 : ℝ) * Real.log n : ℝ) : ℂ) + (φ : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, mul_one, zero_mul, add_zero]
  rw [Real.rpow_def_of_pos hn0]; ring_nf

/-! ### Riemann–Siegel Truncated-Sum Approximation for Hardy's $Z$-Function -/

private lemma rsChi_half_add_mul_I (t : ℝ) :
    rsChi (1 / 2 + (t : ℂ) * Complex.I) =
      Complex.exp (-2 * Complex.I * (riemannSiegelTheta t : ℂ)) := by
  let s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hs1 : s.re < 1 := by simp [s]; norm_num
  have h1s : 1 - s = conj s := by apply Complex.ext <;> simp [s]; norm_num
  have hGR0 : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s])
  have hnorm_ne : (‖Complex.Gammaℝ s‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hGR0)
  have hpos : Complex.Gammaℝ s / (‖Complex.Gammaℝ s‖ : ℝ) =
      Complex.exp (Complex.I * (riemannSiegelTheta t : ℂ)) := by
    rw [mul_comm Complex.I]
    exact (Nat.ExplicitPrimeAbundancy.exp_riemannSiegelTheta_mul_I t).symm
  have hconj : conj (Complex.Gammaℝ s) / (‖Complex.Gammaℝ s‖ : ℝ) =
      Complex.exp (-Complex.I * (riemannSiegelTheta t : ℂ)) := by
    have hc := congrArg conj hpos
    rw [map_div₀, Complex.conj_ofReal, ← Complex.exp_conj] at hc
    simpa using hc
  rw [rsChi_eq_Gammaℝ_div hs1, h1s, Complex.Gammaℝ_conj]
  calc conj (Complex.Gammaℝ s) / Complex.Gammaℝ s
      = (conj (Complex.Gammaℝ s) / (‖Complex.Gammaℝ s‖ : ℝ)) /
          (Complex.Gammaℝ s / (‖Complex.Gammaℝ s‖ : ℝ)) := by field_simp
    _ = Complex.exp (-Complex.I * (riemannSiegelTheta t : ℂ)) /
          Complex.exp (Complex.I * (riemannSiegelTheta t : ℂ)) := by rw [hconj, hpos]
    _ = Complex.exp (-2 * Complex.I * (riemannSiegelTheta t : ℂ)) := by
          rw [← Complex.exp_sub]; congr 1; ring

private lemma exp_I_theta_mul_cpow_add_conj (E : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    let s : ℂ := 1 / 2 + (E : ℂ) * Complex.I
    Complex.exp (Complex.I * (riemannSiegelTheta E : ℂ)) * (n : ℂ) ^ (-s) +
      Complex.exp (Complex.I * (riemannSiegelTheta E : ℂ)) *
        (rsChi s * (n : ℂ) ^ (-(1 - s))) =
      2 * (riemannSiegelSummand E n : ℂ) := by
  intro s
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set w : ℂ := Complex.I * ((riemannSiegelTheta E - E * Real.log n : ℝ) : ℂ) -
    (1 / 2 : ℂ) * (Real.log n : ℂ)
  have hlog : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
    rw [← Complex.ofReal_natCast n, Complex.ofReal_log hn_pos.le]
  have h1 : Complex.exp (Complex.I * (riemannSiegelTheta E : ℂ)) * (n : ℂ) ^ (-s) =
      Complex.exp w := by
    rw [Complex.cpow_def_of_ne_zero hn_ne, hlog, ← Complex.exp_add]
    congr 1; dsimp [w, s]; push_cast; ring
  have h2 : Complex.exp (Complex.I * (riemannSiegelTheta E : ℂ)) *
      (rsChi s * (n : ℂ) ^ (-(1 - s))) = Complex.exp (conj w) := by
    rw [rsChi_half_add_mul_I E, ← mul_assoc, ← Complex.exp_add,
      Complex.cpow_def_of_ne_zero hn_ne, hlog, ← Complex.exp_add]
    congr 1
    dsimp [w, s]
    simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
    push_cast; ring
  rw [h1, h2, Complex.exp_conj, Complex.add_conj, riemannSiegelSummand_apply]
  dsimp [w]; push_cast; ring

/-- **Riemann–Siegel truncated-sum approximation for Hardy's $Z$-function**: there exist absolute
constants $C > 0$ and $E_0 \ge 64$ such that for every $E \ge E_0$,
$\bigl|Z(E) - 2\sum_{n=1}^{\lfloor\sqrt{E/(2\pi)}\rfloor}
\mathrm{Re}\exp(i(\theta(E) - E\ln n) - \frac{1}{2}\ln n)\bigr| \le C\,E^{-1/4}$. -/
theorem exists_hardyZ_sub_two_mul_sum_riemannSiegelSummand_le :
    ∃ C > 0, ∃ E₀ ≥ (64 : ℝ), ∀ E : ℝ, E₀ ≤ E →
      |(_root_.hardyZ E : ℝ) -
        2 * ∑ n ∈ Finset.Icc 1 ⌊√(E / (2 * Real.pi))⌋₊, riemannSiegelSummand E n| ≤
      C * E ^ (-1 / 4 : ℝ) := by
  obtain ⟨C, hC_pos, T₀, hT₀, hafe⟩ := exists_norm_rsApproxFuncEqRem_le
  refine ⟨C, hC_pos, T₀, hT₀, fun E hE ↦ ?_⟩
  set s : ℂ := 1 / 2 + (E : ℂ) * Complex.I
  set N : ℕ := ⌊√(E / (2 * Real.pi))⌋₊
  have hs_re : s.re = 1 / 2 := by simp [s]
  have hs_im : s.im = E := by simp [s]
  have hN_bd : |(N : ℝ) - √(s.im / (2 * Real.pi))| ≤ 2 := by
    rw [hs_im]
    have hlo : (N : ℝ) ≤ √(E / (2 * Real.pi)) := Nat.floor_le (Real.sqrt_nonneg _)
    have hhi : √(E / (2 * Real.pi)) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hrem := hafe s N (by rw [hs_re]; norm_num) (by rw [hs_re]; norm_num)
    (by rw [hs_im]; exact hE) hN_bd
  have hmul_eq : Complex.exp (Complex.I * (riemannSiegelTheta E : ℂ)) * rsApproxFuncEqRem N s =
      ((_root_.hardyZ E -
        2 * ∑ n ∈ Finset.Icc 1 N, riemannSiegelSummand E n : ℝ) : ℂ) := by
    rw [rsApproxFuncEqRem_def, mul_sub, mul_sub, ← hardyZ_eq_exp_I_theta_mul_riemannZeta E,
      Finset.mul_sum, ← mul_assoc, mul_assoc (Complex.exp _) (rsChi s), Finset.mul_sum,
      Finset.mul_sum, sub_sub, ← Finset.sum_add_distrib]
    have hsum : ∑ n ∈ Finset.Icc 1 N,
        (Complex.exp (Complex.I * (riemannSiegelTheta E : ℂ)) * (n : ℂ) ^ (-s) +
          Complex.exp (Complex.I * (riemannSiegelTheta E : ℂ)) *
            (rsChi s * (n : ℂ) ^ (-(1 - s)))) =
        2 * ∑ n ∈ Finset.Icc 1 N, (riemannSiegelSummand E n : ℂ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n hn ↦
        exp_I_theta_mul_cpow_add_conj E (Finset.mem_Icc.mp hn).1
    rw [hsum]
    push_cast; rfl
  have hnorm_eq : ‖rsApproxFuncEqRem N s‖ =
      |_root_.hardyZ E - 2 * ∑ n ∈ Finset.Icc 1 N, riemannSiegelSummand E n| := by
    have h1 := congrArg norm hmul_eq
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1
  rw [hnorm_eq, hs_re, hs_im] at hrem
  simpa only [show -(1 / 2 : ℝ) / 2 = -1 / 4 by norm_num] using hrem

/-- The Riemann–Siegel truncated-sum error vanishes as $E \to \infty$:
$Z(E) - 2\sum_{n=1}^{\lfloor\sqrt{E/(2\pi)}\rfloor}
\mathrm{Re}\exp(i(\theta(E) - E\ln n) - \frac{1}{2}\ln n) \to 0$. -/
theorem tendsto_hardyZ_sub_two_mul_sum_riemannSiegelSummand :
    Tendsto (fun E : ℝ ↦ _root_.hardyZ E -
        2 * ∑ n ∈ Finset.Icc 1 ⌊√(E / (2 * Real.pi))⌋₊, riemannSiegelSummand E n)
      atTop (𝓝 0) := by
  obtain ⟨C, hC_pos, E₀, _, hbd⟩ := exists_hardyZ_sub_two_mul_sum_riemannSiegelSummand_le
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hrpow : Tendsto (fun E : ℝ ↦ C * E ^ (-1 / 4 : ℝ)) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C
    simpa only [mul_zero, show -(1 / 4 : ℝ) = -1 / 4 by norm_num] using h0
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrpow
  filter_upwards [eventually_ge_atTop E₀] with E hE
  rw [Real.norm_eq_abs]
  exact hbd E hE

/-- Exact discrepancy of the unfactorized single-sum expression printed in `article2-v5.tex:318`:
$Z(E) - \sum_{n=1}^{\lfloor\sqrt{E/(2\pi)}\rfloor} n^{-1/2}\cos(\theta(E) - E\ln n) =
\frac{1}{2} Z(E) + O(E^{-1/4})$. -/
theorem exists_hardyZ_sub_sum_riemannSiegelSummand_sub_half_le :
    ∃ C > 0, ∃ E₀ ≥ (64 : ℝ), ∀ E : ℝ, E₀ ≤ E →
      |(_root_.hardyZ E -
          ∑ n ∈ Finset.Icc 1 ⌊√(E / (2 * Real.pi))⌋₊, riemannSiegelSummand E n) -
        (1 / 2 : ℝ) * _root_.hardyZ E| ≤ C * E ^ (-1 / 4 : ℝ) := by
  obtain ⟨C, hC_pos, E₀, hE₀, hbd⟩ := exists_hardyZ_sub_two_mul_sum_riemannSiegelSummand_le
  refine ⟨C / 2, by positivity, E₀, hE₀, fun E hE ↦ ?_⟩
  have hrew : (_root_.hardyZ E -
      ∑ n ∈ Finset.Icc 1 ⌊√(E / (2 * Real.pi))⌋₊, riemannSiegelSummand E n) -
      (1 / 2 : ℝ) * _root_.hardyZ E =
      (1 / 2 : ℝ) * (_root_.hardyZ E -
        2 * ∑ n ∈ Finset.Icc 1 ⌊√(E / (2 * Real.pi))⌋₊, riemannSiegelSummand E n) := by ring
  rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [hbd E hE]

end Papers.arxiv_2308_11648
