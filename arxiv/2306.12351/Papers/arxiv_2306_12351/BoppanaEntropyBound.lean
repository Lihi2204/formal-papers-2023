module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Progress on the union-closed
   conjecture and offsprings in winter 2022-2023", arXiv:2306.12351v1,
   https://arxiv.org/abs/2306.12351. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Threshold $\psi$ and Boppana's Binary Entropy Inequality

This module formalizes the threshold $\psi = \frac{3 - \sqrt{5}}{2}$, Gilmer's observation,
and Boppana's binary entropy inequality (Lemma 5, `NAW.tex:180-200`) from Section 3 of Stijn
Cambie's paper *Progress on the union-closed conjecture and offsprings in winter 2022-2023*
(`arXiv:2306.12351v1`).

## Main definitions

* `gilmerThreshold`: the union-closed abundance threshold
  $\psi = \frac{3 - \sqrt{5}}{2} = 1 - \phi^{-1} = \phi^{-2}$.

## Main results

* `nine_nine_mul_goldenRatio_gt`: numerical comparison $1.26 < 0.99 \phi$.
* `binEntropy_le_binEntropy_two_mul_sub_sq`: Gilmer's observation
  $\mathrm{binEntropy}(p) \le \mathrm{binEntropy}(2p - p^2)$ whenever $0 \le p \le \psi$.
* `binEntropy_sq_ge_goldenRatio_mul`: Boppana's inequality
  $\mathrm{binEntropy}(x^2) \ge \phi x \, \mathrm{binEntropy}(x)$ for $0 \le x \le 1$.

## References

* Stijn Cambie, *Progress on the union-closed conjecture and offsprings in winter 2022-2023*,
  `arXiv:2306.12351v1` (`NAW.tex`).
-/

public section

open scoped Topology
open Set Filter

namespace Papers.arxiv_2306_12351

/-! ### 1. Threshold $\psi$ and Gilmer's Observation on `Real.goldenRatio` & `binEntropyBase2` -/

/-- The union-closed abundance threshold $\psi = \frac{3 - \sqrt{5}}{2}$ (`NAW.tex:182`). -/
noncomputable def gilmerThreshold : ℝ := (3 - Real.sqrt 5) / 2

lemma gilmerThreshold_def : gilmerThreshold = (3 - Real.sqrt 5) / 2 := by rfl

private lemma sq_sqrt_five : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

private lemma two_lt_sqrt_five : (2 : ℝ) < Real.sqrt 5 := by
  have h0 : (0 : ℝ) < 2 + Real.sqrt 5 := by positivity
  nlinarith [sq_sqrt_five]

private lemma sqrt_five_lt_three : Real.sqrt 5 < 3 := by
  have h0 : (0 : ℝ) < 3 + Real.sqrt 5 := by positivity
  nlinarith [sq_sqrt_five]

private lemma inv_goldenRatio_eq : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
  rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
  ring

lemma one_sub_gilmerThreshold : 1 - gilmerThreshold = Real.goldenRatio⁻¹ := by
  rw [inv_goldenRatio_eq, gilmerThreshold_def]
  change 1 - (3 - Real.sqrt 5) / 2 = (1 + Real.sqrt 5) / 2 - 1
  ring

lemma gilmerThreshold_eq_one_sub_inv_goldenRatio :
    gilmerThreshold = 1 - Real.goldenRatio⁻¹ := by
  linarith [one_sub_gilmerThreshold]

lemma gilmerThreshold_eq_inv_goldenRatio_sq :
    gilmerThreshold = (Real.goldenRatio⁻¹) ^ 2 := by
  rw [inv_goldenRatio_eq, gilmerThreshold_def]
  change (3 - Real.sqrt 5) / 2 = ((1 + Real.sqrt 5) / 2 - 1) ^ 2
  nlinarith [sq_sqrt_five]

lemma one_sub_gilmerThreshold_sq : (1 - gilmerThreshold) ^ 2 = gilmerThreshold := by
  rw [one_sub_gilmerThreshold, ← gilmerThreshold_eq_inv_goldenRatio_sq]

lemma gilmerThreshold_pos : 0 < gilmerThreshold := by
  rw [gilmerThreshold_def]; linarith [sqrt_five_lt_three]

lemma gilmerThreshold_lt_half : gilmerThreshold < 1 / 2 := by
  rw [gilmerThreshold_def]; linarith [two_lt_sqrt_five]

lemma gilmerThreshold_lt_inv_goldenRatio : gilmerThreshold < Real.goldenRatio⁻¹ := by
  rw [inv_goldenRatio_eq, gilmerThreshold_def]
  change (3 - Real.sqrt 5) / 2 < (1 + Real.sqrt 5) / 2 - 1
  linarith [two_lt_sqrt_five]

lemma gilmerThreshold_le_one : gilmerThreshold ≤ 1 := by
  linarith [gilmerThreshold_lt_half]

/-- Numerical comparison $1.26 < 0.99 \phi$ used to deduce Theorem 2 from
the sharp entropy factor $\phi / (1 + p)$ at $p \le 0.01$. -/
lemma nine_nine_mul_goldenRatio_gt : (126 : ℝ) / 100 < (99 / 100) * Real.goldenRatio := by
  change (126 : ℝ) / 100 < (99 / 100) * ((1 + Real.sqrt 5) / 2)
  have hpos : (0 : ℝ) < 17 + 11 * Real.sqrt 5 := by positivity
  have h17 : (17 : ℝ) < 11 * Real.sqrt 5 := by nlinarith [sq_sqrt_five]
  linarith

/-- Gilmer's observation (`NAW.tex:180-182`): $h(p) \le h(2p - p^2)$ whenever $0 \le p \le \psi$. -/
theorem binEntropy_le_binEntropy_two_mul_sub_sq {p : ℝ} (hp0 : 0 ≤ p)
    (hpψ : p ≤ gilmerThreshold) :
    Real.binEntropy p ≤ Real.binEntropy (2 * p - p ^ 2) := by
  have hψhalf : gilmerThreshold < 2⁻¹ := by simpa [one_div] using gilmerThreshold_lt_half
  have hp_half : p ≤ 2⁻¹ := hpψ.trans hψhalf.le
  have hp_le_quad : p ≤ 2 * p - p ^ 2 := by
    have : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
    linarith [show 2 * p - p ^ 2 - p = p * (1 - p) by ring]
  by_cases hquad : 2 * p - p ^ 2 ≤ 2⁻¹
  · exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hp_half⟩ ⟨by linarith, hquad⟩ hp_le_quad
  · push Not at hquad
    have hsym : Real.binEntropy (2 * p - p ^ 2) = Real.binEntropy ((1 - p) ^ 2) := by
      rw [← Real.binEntropy_one_sub (2 * p - p ^ 2)]; congr 1; ring
    rw [hsym]
    have h1p_sq_lt : (1 - p) ^ 2 ≤ 2⁻¹ := by
      linarith [show (1 - p) ^ 2 = 1 - (2 * p - p ^ 2) by ring]
    have hψ_le_sq : gilmerThreshold ≤ (1 - p) ^ 2 := by
      rw [← one_sub_gilmerThreshold_sq]
      have h1 : 0 ≤ 1 - gilmerThreshold := by linarith [gilmerThreshold_le_one]
      have h2 : 1 - gilmerThreshold ≤ 1 - p := by linarith
      nlinarith
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hp_half⟩
      ⟨by positivity, h1p_sq_lt⟩ (hpψ.trans hψ_le_sq)

/-! ### 3. Lemma 5: Boppana's Proof of $h(x^2) \ge \phi x h(x)$ -/

/-- Boppana's function $f(x) = \mathrm{binEntropy}(x^2) - \phi x \, \mathrm{binEntropy}(x)$
(`NAW.tex:200`). -/
private noncomputable def boppanaF (x : ℝ) : ℝ :=
  Real.binEntropy (x ^ 2) - Real.goldenRatio * x * Real.binEntropy x

/-- First derivative $f'(x)$ of Boppana's function on $(0, 1)$, extended continuously to $[0, 1)$
via `Real.negMulLog x = -x * Real.log x`. -/
private noncomputable def boppanaF1 (x : ℝ) : ℝ :=
  2 * x * Real.log (1 - x ^ 2) - (2 * Real.goldenRatio - 4) * Real.negMulLog x +
    Real.goldenRatio * (1 - 2 * x) * Real.log (1 - x)

/-- Second derivative $f''(x)$ of Boppana's function on $(0, 1)$. -/
private noncomputable def boppanaF2 (x : ℝ) : ℝ :=
  2 * Real.log (1 - x ^ 2) + (2 * Real.goldenRatio - 4) * Real.log x -
    2 * Real.goldenRatio * Real.log (1 - x) - 4 / (1 - x ^ 2) + Real.goldenRatio / (1 - x)

/-- Numerator cubic polynomial $P(x) = -\phi x^3 - 4 x^2 + 3\phi x + (2\phi - 4)$ of $f'''(x)$. -/
private noncomputable def boppanaCubic (x : ℝ) : ℝ :=
  -Real.goldenRatio * x ^ 3 - 4 * x ^ 2 + 3 * Real.goldenRatio * x + (2 * Real.goldenRatio - 4)

/-- Third derivative $f'''(x) = \frac{P(x)}{x (1 - x)^2 (1 + x)^2}$ of Boppana's function
on $(0, 1)$. -/
private noncomputable def boppanaF3 (x : ℝ) : ℝ :=
  boppanaCubic x / (x * (1 - x) ^ 2 * (1 + x) ^ 2)

private lemma exists_hasDerivAt_eq_zero_aux {g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hgc : ContinuousOn g (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hga : g a = 0) (hgb : g b = 0) :
    ∃ c ∈ Ioo a b, g' c = 0 := by
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_zero hab hgc (hga.trans hgb.symm)
  exact ⟨c, hc, (hd c hc).deriv ▸ hderiv⟩

private lemma boppanaF_zero : boppanaF 0 = 0 := by simp [boppanaF]

private lemma boppanaF_one : boppanaF 1 = 0 := by simp [boppanaF]

private lemma boppanaF_inv_goldenRatio : boppanaF Real.goldenRatio⁻¹ = 0 := by
  rw [boppanaF, ← gilmerThreshold_eq_inv_goldenRatio_sq,
    gilmerThreshold_eq_one_sub_inv_goldenRatio, Real.binEntropy_one_sub,
    mul_inv_cancel₀ Real.goldenRatio_pos.ne', one_mul, sub_self]

private lemma boppanaF1_zero : boppanaF1 0 = 0 := by simp [boppanaF1]

private lemma boppanaF1_inv_goldenRatio : boppanaF1 Real.goldenRatio⁻¹ = 0 := by
  have h1sub_sq : 1 - (Real.goldenRatio⁻¹) ^ 2 = Real.goldenRatio⁻¹ := by
    rw [← gilmerThreshold_eq_inv_goldenRatio_sq, one_sub_gilmerThreshold]
  have h1sub : 1 - Real.goldenRatio⁻¹ = (Real.goldenRatio⁻¹) ^ 2 := by
    rw [← gilmerThreshold_eq_one_sub_inv_goldenRatio, gilmerThreshold_eq_inv_goldenRatio_sq]
  have hlog_sq : Real.log ((Real.goldenRatio⁻¹) ^ 2) = 2 * Real.log Real.goldenRatio⁻¹ := by
    rw [Real.log_pow, Nat.cast_ofNat]
  rw [boppanaF1, h1sub_sq, h1sub, hlog_sq, Real.negMulLog]
  have hcoef : 2 * Real.goldenRatio⁻¹ - (2 * Real.goldenRatio - 4) * (-Real.goldenRatio⁻¹) +
      Real.goldenRatio * (1 - 2 * Real.goldenRatio⁻¹) * 2 = 0 := by
    rw [inv_goldenRatio_eq]
    nlinarith [Real.goldenRatio_sq]
  linear_combination Real.log Real.goldenRatio⁻¹ * hcoef

private lemma continuous_boppanaF : Continuous boppanaF := by
  unfold boppanaF; fun_prop

private lemma continuousOn_boppanaF1 : ContinuousOn boppanaF1 (Ico 0 1) := by
  unfold boppanaF1
  intro x hx
  have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
  have hx2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  fun_prop (disch := assumption)

private lemma continuousOn_boppanaF2 : ContinuousOn boppanaF2 (Ioo 0 1) := by
  unfold boppanaF2
  intro x hx
  have hx0 : x ≠ 0 := by linarith [hx.1]
  have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
  have hx2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  fun_prop (disch := assumption)

private lemma hasDerivAt_one_sub_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x := by
  refine ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).congr_deriv ?_
  ring

private lemma hasDerivAt_one_sub (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
  refine ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv ?_
  ring

private lemma hasDerivAt_boppanaF {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt boppanaF (boppanaF1 x) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : x ≠ 1 := hx.2.ne
  have hsq0 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  have hsq1 : x ^ 2 ≠ 1 := by nlinarith [hx.1, hx.2]
  have hd_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
    (hasDerivAt_pow 2 x).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.binEntropy (t ^ 2))
      ((Real.log (1 - x ^ 2) - Real.log (x ^ 2)) * (2 * x)) x :=
    HasDerivAt.comp (h₂ := Real.binEntropy) (h := fun t : ℝ ↦ t ^ 2) x
      (Real.hasDerivAt_binEntropy hsq0 hsq1) hd_sq
  have hd_lin : HasDerivAt (fun t : ℝ ↦ Real.goldenRatio * t) Real.goldenRatio x :=
    ((hasDerivAt_id x).const_mul Real.goldenRatio).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.goldenRatio * t * Real.binEntropy t)
      (Real.goldenRatio * Real.binEntropy x +
        Real.goldenRatio * x * (Real.log (1 - x) - Real.log x)) x :=
    hd_lin.mul (Real.hasDerivAt_binEntropy hx0 hx1)
  refine (hd1.sub hd2).congr_deriv ?_
  have hlog_sq : Real.log (x ^ 2) = 2 * Real.log x := by
    rw [Real.log_pow, Nat.cast_ofNat]
  rw [boppanaF1, hlog_sq, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
    Real.negMulLog]
  ring

private lemma hasDerivAt_boppanaF1 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt boppanaF1 (boppanaF2 x) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have h1x : 1 - x ≠ 0 := by linarith [hx.2]
  have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  have hd_2x : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x :=
    ((hasDerivAt_id x).const_mul 2).congr_deriv (by ring)
  have hd_1sub_sq := hasDerivAt_one_sub_sq x
  have hd_log_sq : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t ^ 2)) (-(2 * x) / (1 - x ^ 2)) x :=
    hd_1sub_sq.log h1x2
  have hd_term1 : HasDerivAt (fun t : ℝ ↦ 2 * t * Real.log (1 - t ^ 2))
      (2 * Real.log (1 - x ^ 2) + 2 * x * (-(2 * x) / (1 - x ^ 2))) x :=
    hd_2x.mul hd_log_sq
  have hd_term2 : HasDerivAt (fun t : ℝ ↦ (2 * Real.goldenRatio - 4) * Real.negMulLog t)
      ((2 * Real.goldenRatio - 4) * (-Real.log x - 1)) x :=
    (Real.hasDerivAt_negMulLog hx0).const_mul (2 * Real.goldenRatio - 4)
  have hd_lin : HasDerivAt (fun t : ℝ ↦ Real.goldenRatio * (1 - 2 * t))
      (-2 * Real.goldenRatio) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)
    exact (h1.const_mul Real.goldenRatio).congr_deriv (by ring)
  have hd_log1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - x)) x :=
    (hasDerivAt_one_sub x).log h1x
  have hd_term3 : HasDerivAt (fun t : ℝ ↦ Real.goldenRatio * (1 - 2 * t) * Real.log (1 - t))
      (-2 * Real.goldenRatio * Real.log (1 - x) +
        Real.goldenRatio * (1 - 2 * x) * (-1 / (1 - x))) x :=
    hd_lin.mul hd_log1
  refine ((hd_term1.sub hd_term2).add hd_term3).congr_deriv ?_
  rw [boppanaF2]
  field_simp [h1x, h1x2]
  ring

private lemma hasDerivAt_boppanaF2 {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt boppanaF2 (boppanaF3 x) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have h1x : 1 - x ≠ 0 := by linarith [hx.2]
  have h1px : 1 + x ≠ 0 := by linarith [hx.1]
  have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  have hd_1sub_sq := hasDerivAt_one_sub_sq x
  have hd_1sub := hasDerivAt_one_sub x
  have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.log (1 - t ^ 2))
      (2 * (-(2 * x) / (1 - x ^ 2))) x :=
    (hd_1sub_sq.log h1x2).const_mul 2
  have hd2 : HasDerivAt (fun t : ℝ ↦ (2 * Real.goldenRatio - 4) * Real.log t)
      ((2 * Real.goldenRatio - 4) * x⁻¹) x :=
    (Real.hasDerivAt_log hx0).const_mul (2 * Real.goldenRatio - 4)
  have hd3 : HasDerivAt (fun t : ℝ ↦ 2 * Real.goldenRatio * Real.log (1 - t))
      (2 * Real.goldenRatio * (-1 / (1 - x))) x :=
    (hd_1sub.log h1x).const_mul (2 * Real.goldenRatio)
  have hd4 : HasDerivAt (fun t : ℝ ↦ 4 / (1 - t ^ 2))
      ((0 * (1 - x ^ 2) - 4 * -(2 * x)) / (1 - x ^ 2) ^ 2) x :=
    (hasDerivAt_const x (4 : ℝ)).div hd_1sub_sq h1x2
  have hd5 : HasDerivAt (fun t : ℝ ↦ Real.goldenRatio / (1 - t))
      ((0 * (1 - x) - Real.goldenRatio * -1) / (1 - x) ^ 2) x :=
    (hasDerivAt_const x Real.goldenRatio).div hd_1sub h1x
  refine ((((hd1.add hd2).sub hd3).sub hd4).add hd5).congr_deriv ?_
  rw [boppanaF3, boppanaCubic]
  have hfac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  rw [hfac]
  field_simp [hx0, h1x, h1px]
  ring

private lemma boppanaCubic_not_three_roots {e₁ e₂ e₃ : ℝ}
    (he₁ : 0 < e₁) (he₁₂ : e₁ < e₂) (he₂₃ : e₂ < e₃)
    (h1 : boppanaCubic e₁ = 0) (h2 : boppanaCubic e₂ = 0) (h3 : boppanaCubic e₃ = 0) :
    False := by
  let P1 : ℝ → ℝ := fun x ↦ -3 * Real.goldenRatio * x ^ 2 - 8 * x + 3 * Real.goldenRatio
  let P2 : ℝ → ℝ := fun x ↦ -6 * Real.goldenRatio * x - 8
  have hdP : ∀ x : ℝ, HasDerivAt boppanaCubic (P1 x) x := by
    intro x
    unfold boppanaCubic P1
    have h3x : HasDerivAt (fun t : ℝ ↦ -Real.goldenRatio * t ^ 3)
        (-Real.goldenRatio * (3 * x ^ 2)) x :=
      ((hasDerivAt_pow 3 x).const_mul (-Real.goldenRatio)).congr_deriv (by ring)
    have h2x : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2) (4 * (2 * x)) x :=
      ((hasDerivAt_pow 2 x).const_mul 4).congr_deriv (by ring)
    have h1x : HasDerivAt (fun t : ℝ ↦ 3 * Real.goldenRatio * t) (3 * Real.goldenRatio) x :=
      ((hasDerivAt_id x).const_mul (3 * Real.goldenRatio)).congr_deriv (by ring)
    have h0x : HasDerivAt (fun _ : ℝ ↦ 2 * Real.goldenRatio - 4) 0 x :=
      hasDerivAt_const x (2 * Real.goldenRatio - 4)
    exact (((h3x.sub h2x).add h1x).add h0x).congr_deriv (by ring)
  have hdP1 : ∀ x : ℝ, HasDerivAt P1 (P2 x) x := by
    intro x
    unfold P1 P2
    have h2x : HasDerivAt (fun t : ℝ ↦ -3 * Real.goldenRatio * t ^ 2)
        (-3 * Real.goldenRatio * (2 * x)) x :=
      ((hasDerivAt_pow 2 x).const_mul (-3 * Real.goldenRatio)).congr_deriv (by ring)
    have h1x : HasDerivAt (fun t : ℝ ↦ 8 * t) 8 x :=
      ((hasDerivAt_id x).const_mul 8).congr_deriv (by ring)
    have h0x : HasDerivAt (fun _ : ℝ ↦ 3 * Real.goldenRatio) 0 x :=
      hasDerivAt_const x (3 * Real.goldenRatio)
    exact ((h2x.sub h1x).add h0x).congr_deriv (by ring)
  have hcontP : Continuous boppanaCubic := by unfold boppanaCubic; fun_prop
  have hcontP1 : Continuous P1 := by unfold P1; fun_prop
  obtain ⟨u₁, hu₁, hP1u₁⟩ :=
    exists_hasDerivAt_eq_zero_aux he₁₂ hcontP.continuousOn (fun x _ ↦ hdP x) h1 h2
  obtain ⟨u₂, hu₂, hP1u₂⟩ :=
    exists_hasDerivAt_eq_zero_aux he₂₃ hcontP.continuousOn (fun x _ ↦ hdP x) h2 h3
  have hu₁₂ : u₁ < u₂ := hu₁.2.trans hu₂.1
  obtain ⟨w, hw, hP2w⟩ :=
    exists_hasDerivAt_eq_zero_aux hu₁₂ hcontP1.continuousOn (fun x _ ↦ hdP1 x) hP1u₁ hP1u₂
  have hw_pos : 0 < w := he₁.trans (hu₁.1.trans hw.1)
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  dsimp [P2] at hP2w
  nlinarith

private lemma boppanaF1_not_five_roots {c₀ c₁ c₂ c₃ c₄ : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₀₁ : c₀ < c₁) (hc₁₂ : c₁ < c₂) (hc₂₃ : c₂ < c₃)
    (hc₃₄ : c₃ < c₄) (hc₄ : c₄ < 1)
    (h0 : boppanaF1 c₀ = 0) (h1 : boppanaF1 c₁ = 0) (h2 : boppanaF1 c₂ = 0)
    (h3 : boppanaF1 c₃ = 0) (h4 : boppanaF1 c₄ = 0) :
    False := by
  have hsub1 : ∀ {a b : ℝ}, 0 ≤ a → b < 1 → Icc a b ⊆ Ico 0 1 :=
    fun ha hb _ hx ↦ ⟨ha.trans hx.1, hx.2.trans_lt hb⟩
  have hsub2 : ∀ {a b : ℝ}, 0 < a → b < 1 → Icc a b ⊆ Ioo 0 1 :=
    fun ha hb _ hx ↦ ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  obtain ⟨d₁, hd₁, hfd₁⟩ := exists_hasDerivAt_eq_zero_aux hc₀₁
    (continuousOn_boppanaF1.mono (hsub1 hc₀ (hc₁₂.trans (hc₂₃.trans (hc₃₄.trans hc₄)))))
    (fun x hx ↦ hasDerivAt_boppanaF1
      ⟨hc₀.trans_lt hx.1, hx.2.trans (hc₁₂.trans (hc₂₃.trans (hc₃₄.trans hc₄)))⟩) h0 h1
  obtain ⟨d₂, hd₂, hfd₂⟩ := exists_hasDerivAt_eq_zero_aux hc₁₂
    (continuousOn_boppanaF1.mono
      (hsub1 (hc₀.trans hc₀₁.le) (hc₂₃.trans (hc₃₄.trans hc₄))))
    (fun x hx ↦ hasDerivAt_boppanaF1
      ⟨(hc₀.trans_lt hc₀₁).trans hx.1, hx.2.trans (hc₂₃.trans (hc₃₄.trans hc₄))⟩) h1 h2
  obtain ⟨d₃, hd₃, hfd₃⟩ := exists_hasDerivAt_eq_zero_aux hc₂₃
    (continuousOn_boppanaF1.mono
      (hsub1 (hc₀.trans (hc₀₁.trans hc₁₂).le) (hc₃₄.trans hc₄)))
    (fun x hx ↦ hasDerivAt_boppanaF1
      ⟨(hc₀.trans_lt (hc₀₁.trans hc₁₂)).trans hx.1, hx.2.trans (hc₃₄.trans hc₄)⟩) h2 h3
  obtain ⟨d₄, hd₄, hfd₄⟩ := exists_hasDerivAt_eq_zero_aux hc₃₄
    (continuousOn_boppanaF1.mono
      (hsub1 (hc₀.trans (hc₀₁.trans (hc₁₂.trans hc₂₃)).le) hc₄))
    (fun x hx ↦ hasDerivAt_boppanaF1
      ⟨(hc₀.trans_lt (hc₀₁.trans (hc₁₂.trans hc₂₃))).trans hx.1, hx.2.trans hc₄⟩) h3 h4
  have hd₁₀ : 0 < d₁ := hc₀.trans_lt hd₁.1
  have hd₁₂ : d₁ < d₂ := hd₁.2.trans hd₂.1
  have hd₂₃ : d₂ < d₃ := hd₂.2.trans hd₃.1
  have hd₃₄ : d₃ < d₄ := hd₃.2.trans hd₄.1
  have hd₄₁ : d₄ < 1 := hd₄.2.trans hc₄
  obtain ⟨e₁, he₁, hfe₁⟩ := exists_hasDerivAt_eq_zero_aux hd₁₂
    (continuousOn_boppanaF2.mono (hsub2 hd₁₀ (hd₂₃.trans (hd₃₄.trans hd₄₁))))
    (fun x hx ↦ hasDerivAt_boppanaF2
      ⟨hd₁₀.trans hx.1, hx.2.trans (hd₂₃.trans (hd₃₄.trans hd₄₁))⟩) hfd₁ hfd₂
  obtain ⟨e₂, he₂, hfe₂⟩ := exists_hasDerivAt_eq_zero_aux hd₂₃
    (continuousOn_boppanaF2.mono (hsub2 (hd₁₀.trans hd₁₂) (hd₃₄.trans hd₄₁)))
    (fun x hx ↦ hasDerivAt_boppanaF2
      ⟨(hd₁₀.trans hd₁₂).trans hx.1, hx.2.trans (hd₃₄.trans hd₄₁)⟩) hfd₂ hfd₃
  obtain ⟨e₃, he₃, hfe₃⟩ := exists_hasDerivAt_eq_zero_aux hd₃₄
    (continuousOn_boppanaF2.mono (hsub2 (hd₁₀.trans (hd₁₂.trans hd₂₃)) hd₄₁))
    (fun x hx ↦ hasDerivAt_boppanaF2
      ⟨(hd₁₀.trans (hd₁₂.trans hd₂₃)).trans hx.1, hx.2.trans hd₄₁⟩) hfd₃ hfd₄
  have he₁₀ : 0 < e₁ := hd₁₀.trans he₁.1
  have he₁₂ : e₁ < e₂ := he₁.2.trans he₂.1
  have he₂₃ : e₂ < e₃ := he₂.2.trans he₃.1
  have he₃₁ : e₃ < 1 := he₃.2.trans hd₄₁
  have hcubic : ∀ {e : ℝ}, 0 < e → e < 1 → boppanaF3 e = 0 → boppanaCubic e = 0 := by
    intro e he0 he1 hfe
    rw [boppanaF3, div_eq_zero_iff] at hfe
    rcases hfe with h | h
    · exact h
    · exfalso
      have : 0 < e * (1 - e) ^ 2 * (1 + e) ^ 2 := by
        have : 0 < 1 - e := by linarith
        have : 0 < 1 + e := by linarith
        positivity
      linarith
  exact boppanaCubic_not_three_roots he₁₀ he₁₂ he₂₃
    (hcubic he₁₀ (he₁₂.trans (he₂₃.trans he₃₁)) hfe₁)
    (hcubic (he₁₀.trans he₁₂) (he₂₃.trans he₃₁) hfe₂)
    (hcubic (he₁₀.trans (he₁₂.trans he₂₃)) he₃₁ hfe₃)

private lemma three_div_seven_lt_log_goldenRatio : (3 : ℝ) / 7 < Real.log Real.goldenRatio := by
  have hexp1 : Real.exp 1 < 3 := by
    have hb := Real.exp_bound' (x := (1 : ℝ)) zero_le_one le_rfl (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    linarith
  have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp3 : Real.exp 3 < 27 := by
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by simp [← Real.exp_nat_mul]
    rw [h3]
    nlinarith [sq_nonneg (Real.exp 1)]
  have hφ7_eq : Real.goldenRatio ^ 7 = 13 * Real.goldenRatio + 8 := by
    have h2 := Real.goldenRatio_sq
    calc Real.goldenRatio ^ 7
      _ = (Real.goldenRatio ^ 2) ^ 3 * Real.goldenRatio := by ring
      _ = (Real.goldenRatio + 1) ^ 3 * Real.goldenRatio := by rw [h2]
      _ = (Real.goldenRatio ^ 2 + 2 * Real.goldenRatio + 1) *
          (Real.goldenRatio ^ 2 + Real.goldenRatio) := by ring
      _ = (3 * Real.goldenRatio + 2) * (2 * Real.goldenRatio + 1) := by rw [h2]; ring
      _ = 6 * Real.goldenRatio ^ 2 + 7 * Real.goldenRatio + 2 := by ring
      _ = 13 * Real.goldenRatio + 8 := by rw [h2]; ring
  have h27_lt_φ7 : (27 : ℝ) < Real.goldenRatio ^ 7 := by
    rw [hφ7_eq]
    change (27 : ℝ) < 13 * ((1 + Real.sqrt 5) / 2) + 8
    linarith [two_lt_sqrt_five]
  have hlog : Real.log (Real.exp 3) < Real.log (Real.goldenRatio ^ 7) :=
    Real.log_lt_log (Real.exp_pos 3) (lt_trans hexp3 h27_lt_φ7)
  rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

private lemma boppanaF2_inv_goldenRatio_pos : 0 < boppanaF2 Real.goldenRatio⁻¹ := by
  have h1sub_sq : 1 - (Real.goldenRatio⁻¹) ^ 2 = Real.goldenRatio⁻¹ := by
    rw [← gilmerThreshold_eq_inv_goldenRatio_sq, one_sub_gilmerThreshold]
  have h1sub : 1 - Real.goldenRatio⁻¹ = (Real.goldenRatio⁻¹) ^ 2 := by
    rw [← gilmerThreshold_eq_one_sub_inv_goldenRatio, gilmerThreshold_eq_inv_goldenRatio_sq]
  have hlog_sq : Real.log ((Real.goldenRatio⁻¹) ^ 2) = 2 * Real.log Real.goldenRatio⁻¹ := by
    rw [Real.log_pow, Nat.cast_ofNat]
  have hEq : boppanaF2 Real.goldenRatio⁻¹ =
      2 * Real.goldenRatio ^ 2 * Real.log Real.goldenRatio - Real.sqrt 5 := by
    rw [boppanaF2, h1sub_sq, h1sub, hlog_sq, Real.log_inv, div_inv_eq_mul, inv_pow,
      div_inv_eq_mul, Real.goldenRatio_sq]
    change 2 * -Real.log Real.goldenRatio +
        (2 * ((1 + Real.sqrt 5) / 2) - 4) * -Real.log Real.goldenRatio -
        2 * ((1 + Real.sqrt 5) / 2) * (2 * -Real.log Real.goldenRatio) -
        4 * ((1 + Real.sqrt 5) / 2) +
        ((1 + Real.sqrt 5) / 2) * (((1 + Real.sqrt 5) / 2) + 1) =
      2 * (((1 + Real.sqrt 5) / 2) + 1) * Real.log Real.goldenRatio - Real.sqrt 5
    linear_combination (1 / 4 : ℝ) * sq_sqrt_five
  rw [hEq]
  have hlog := three_div_seven_lt_log_goldenRatio
  have hφ2_pos : 0 < 2 * Real.goldenRatio ^ 2 := by positivity [Real.goldenRatio_pos]
  have hstep1 : 2 * Real.goldenRatio ^ 2 * (3 / 7) <
      2 * Real.goldenRatio ^ 2 * Real.log Real.goldenRatio :=
    mul_lt_mul_of_pos_left hlog hφ2_pos
  have hstep2 : Real.sqrt 5 < 2 * Real.goldenRatio ^ 2 * (3 / 7) := by
    rw [Real.goldenRatio_sq]
    change Real.sqrt 5 < 2 * (((1 + Real.sqrt 5) / 2) + 1) * (3 / 7)
    have hpos : (0 : ℝ) < 9 + 4 * Real.sqrt 5 := by positivity
    nlinarith [sq_sqrt_five]
  linarith

private lemma exists_lt_and_gt_of_hasDerivAt_pos {g : ℝ → ℝ} {a g' : ℝ}
    (hd : HasDerivAt g g' a) (hga : g a = 0) (hg' : 0 < g') :
    (∀ l < a, ∃ x ∈ Ioo l a, g x < 0) ∧ (∀ r > a, ∃ x ∈ Ioo a r, 0 < g x) := by
  have hlim : Tendsto (slope g a) (𝓝[≠] a) (𝓝 g') := hasDerivAt_iff_tendsto_slope.mp hd
  have hev : ∀ᶠ x in 𝓝[≠] a, 0 < slope g a x := hlim.eventually (Ioi_mem_nhds hg')
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hslope⟩ := hev
  constructor
  · intro l hl
    let x := max ((l + a) / 2) (a - ε / 2)
    have hxa : x < a := max_lt (by linarith) (by linarith)
    have hlx : l < x := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hdist : dist x a < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxa)]
      linarith [le_max_right ((l + a) / 2) (a - ε / 2)]
    have hpos : 0 < slope g a x := hslope hdist (Set.mem_compl_singleton_iff.mpr hxa.ne)
    rw [slope_def_field, hga, sub_zero, div_eq_mul_inv] at hpos
    have hinv_neg : (x - a)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hxa)
    have hgx : g x < 0 := by
      by_contra hge
      push Not at hge
      linarith [mul_nonpos_of_nonneg_of_nonpos hge hinv_neg.le]
    exact ⟨x, ⟨hlx, hxa⟩, hgx⟩
  · intro r hr
    let x := min ((a + r) / 2) (a + ε / 2)
    have hax : a < x := lt_min (by linarith) (by linarith)
    have hxr : x < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hdist : dist x a < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hax)]
      linarith [min_le_right ((a + r) / 2) (a + ε / 2)]
    have hpos : 0 < slope g a x := hslope hdist (Set.mem_compl_singleton_iff.mpr hax.ne')
    rw [slope_def_field, hga, sub_zero, div_eq_mul_inv] at hpos
    have hinv_pos : 0 < (x - a)⁻¹ := inv_pos.mpr (sub_pos.mpr hax)
    have hgx : 0 < g x := by
      by_contra hle
      push Not at hle
      linarith [mul_nonpos_of_nonpos_of_nonneg hle hinv_pos.le]
    exact ⟨x, ⟨hax, hxr⟩, hgx⟩

private lemma exists_root_Ioo_of_neg_pos {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hgc : ContinuousOn g (Icc a b)) (hga : g a < 0) (hgb : 0 < g b) :
    ∃ c ∈ Ioo a b, g c = 0 := by
  obtain ⟨c, hc, hgc0⟩ := intermediate_value_Icc hab.le hgc ⟨hga.le, hgb.le⟩
  exact ⟨c, ⟨lt_of_le_of_ne hc.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hc.2 (by rintro rfl; linarith)⟩, hgc0⟩

private lemma exists_root_Ioo_of_pos_neg {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hgc : ContinuousOn g (Icc a b)) (hga : 0 < g a) (hgb : g b < 0) :
    ∃ c ∈ Ioo a b, g c = 0 := by
  obtain ⟨c, hc, hgc0⟩ := intermediate_value_Icc' hab.le hgc ⟨hgb.le, hga.le⟩
  exact ⟨c, ⟨lt_of_le_of_ne hc.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hc.2 (by rintro rfl; linarith)⟩, hgc0⟩

private lemma boppanaF_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ boppanaF x := by
  by_contra hlt
  push Not at hlt
  have hx_ne0 : x ≠ 0 := by rintro rfl; linarith [boppanaF_zero]
  have hx_ne1 : x ≠ 1 := by rintro rfl; linarith [boppanaF_one]
  have hx_neφ : x ≠ Real.goldenRatio⁻¹ := by rintro rfl; linarith [boppanaF_inv_goldenRatio]
  have hx_pos : 0 < x := lt_of_le_of_ne hx0 hx_ne0.symm
  have hx_lt1 : x < 1 := lt_of_le_of_ne hx1 hx_ne1
  have hφ_pos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr Real.goldenRatio_pos
  have hφ_lt1 : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hd_φ : HasDerivAt boppanaF1 (boppanaF2 Real.goldenRatio⁻¹) Real.goldenRatio⁻¹ :=
    hasDerivAt_boppanaF1 ⟨hφ_pos, hφ_lt1⟩
  obtain ⟨hleft_neg, hright_pos⟩ := exists_lt_and_gt_of_hasDerivAt_pos
    hd_φ boppanaF1_inv_goldenRatio boppanaF2_inv_goldenRatio_pos
  rcases lt_or_gt_of_ne hx_neφ with hx_lt | hx_gt
  · obtain ⟨u₁, hu₁, hfu₁⟩ := exists_hasDerivAt_eq_slope boppanaF boppanaF1 hx_pos
      continuous_boppanaF.continuousOn (fun t ht ↦ hasDerivAt_boppanaF ⟨ht.1, ht.2.trans hx_lt1⟩)
    have hu₁_neg : boppanaF1 u₁ < 0 := by
      rw [hfu₁, boppanaF_zero, sub_zero, sub_zero]
      exact div_neg_of_neg_of_pos hlt hx_pos
    obtain ⟨u₂, hu₂, hfu₂⟩ := exists_hasDerivAt_eq_slope boppanaF boppanaF1 hx_lt
      continuous_boppanaF.continuousOn
      (fun t ht ↦ hasDerivAt_boppanaF ⟨hx_pos.trans ht.1, ht.2.trans hφ_lt1⟩)
    have hu₂_pos : 0 < boppanaF1 u₂ := by
      rw [hfu₂, boppanaF_inv_goldenRatio, zero_sub]
      exact div_pos (neg_pos.mpr hlt) (sub_pos.mpr hx_lt)
    obtain ⟨u₃, hu₃, hu₃_neg⟩ := hleft_neg u₂ hu₂.2
    have hu₁₂ : u₁ < u₂ := hu₁.2.trans hu₂.1
    have hu₂₃ : u₂ < u₃ := hu₃.1
    have hcont12 : ContinuousOn boppanaF1 (Icc u₁ u₂) :=
      continuousOn_boppanaF1.mono fun t ht ↦
        ⟨(hu₁.1.trans_le ht.1).le, ht.2.trans_lt (hu₂.2.trans hφ_lt1)⟩
    have hcont23 : ContinuousOn boppanaF1 (Icc u₂ u₃) :=
      continuousOn_boppanaF1.mono fun t ht ↦
        ⟨((hx_pos.trans hu₂.1).trans_le ht.1).le, ht.2.trans_lt (hu₃.2.trans hφ_lt1)⟩
    obtain ⟨c₁, hc₁, hfc₁⟩ := exists_root_Ioo_of_neg_pos hu₁₂ hcont12 hu₁_neg hu₂_pos
    obtain ⟨c₂, hc₂, hfc₂⟩ := exists_root_Ioo_of_pos_neg hu₂₃ hcont23 hu₂_pos hu₃_neg
    obtain ⟨c₃, hc₃, hfc₃⟩ := exists_hasDerivAt_eq_zero_aux hφ_lt1
      continuous_boppanaF.continuousOn
      (fun t ht ↦ hasDerivAt_boppanaF ⟨hφ_pos.trans ht.1, ht.2⟩)
      boppanaF_inv_goldenRatio boppanaF_one
    exact boppanaF1_not_five_roots (le_refl 0) (hu₁.1.trans hc₁.1) (hc₁.2.trans hc₂.1)
      (hc₂.2.trans hu₃.2) hc₃.1 hc₃.2 boppanaF1_zero hfc₁ hfc₂ boppanaF1_inv_goldenRatio hfc₃
  · obtain ⟨c₁, hc₁, hfc₁⟩ := exists_hasDerivAt_eq_zero_aux hφ_pos
      continuous_boppanaF.continuousOn
      (fun t ht ↦ hasDerivAt_boppanaF ⟨ht.1, ht.2.trans hφ_lt1⟩)
      boppanaF_zero boppanaF_inv_goldenRatio
    obtain ⟨u₂, hu₂, hfu₂⟩ := exists_hasDerivAt_eq_slope boppanaF boppanaF1 hx_gt
      continuous_boppanaF.continuousOn
      (fun t ht ↦ hasDerivAt_boppanaF ⟨hφ_pos.trans ht.1, ht.2.trans hx_lt1⟩)
    have hu₂_neg : boppanaF1 u₂ < 0 := by
      rw [hfu₂, boppanaF_inv_goldenRatio, sub_zero]
      exact div_neg_of_neg_of_pos hlt (sub_pos.mpr hx_gt)
    obtain ⟨u₃, hu₃, hfu₃⟩ := exists_hasDerivAt_eq_slope boppanaF boppanaF1 hx_lt1
      continuous_boppanaF.continuousOn
      (fun t ht ↦ hasDerivAt_boppanaF ⟨hx_pos.trans ht.1, ht.2⟩)
    have hu₃_pos : 0 < boppanaF1 u₃ := by
      rw [hfu₃, boppanaF_one, zero_sub]
      exact div_pos (neg_pos.mpr hlt) (sub_pos.mpr hx_lt1)
    obtain ⟨u₁, hu₁, hu₁_pos⟩ := hright_pos u₂ hu₂.1
    have hu₁₂ : u₁ < u₂ := hu₁.2
    have hu₂₃ : u₂ < u₃ := hu₂.2.trans hu₃.1
    have hcont12 : ContinuousOn boppanaF1 (Icc u₁ u₂) :=
      continuousOn_boppanaF1.mono fun t ht ↦
        ⟨((hφ_pos.trans hu₁.1).trans_le ht.1).le, ht.2.trans_lt (hu₂.2.trans hx_lt1)⟩
    have hcont23 : ContinuousOn boppanaF1 (Icc u₂ u₃) :=
      continuousOn_boppanaF1.mono fun t ht ↦
        ⟨((hφ_pos.trans hu₂.1).trans_le ht.1).le, ht.2.trans_lt hu₃.2⟩
    obtain ⟨c₂, hc₂, hfc₂⟩ := exists_root_Ioo_of_pos_neg hu₁₂ hcont12 hu₁_pos hu₂_neg
    obtain ⟨c₃, hc₃, hfc₃⟩ := exists_root_Ioo_of_neg_pos hu₂₃ hcont23 hu₂_neg hu₃_pos
    exact boppanaF1_not_five_roots (le_refl 0) hc₁.1 hc₁.2 (hu₁.1.trans hc₂.1)
      (hc₂.2.trans hc₃.1) (hc₃.2.trans hu₃.2)
      boppanaF1_zero hfc₁ boppanaF1_inv_goldenRatio hfc₂ hfc₃

/-- **Lemma 5 (`\label{lem:keylemma_boundpsi}`, `NAW.tex:185-187`)**:
For $\phi = \frac{\sqrt{5} + 1}{2}$ and $0 \le x \le 1$,
$\mathrm{binEntropy}(x^2) \ge \phi x \, \mathrm{binEntropy}(x)$. -/
theorem binEntropy_sq_ge_goldenRatio_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.goldenRatio * x * Real.binEntropy x ≤ Real.binEntropy (x ^ 2) :=
  sub_nonneg.mp (boppanaF_nonneg hx0 hx1)

end Papers.arxiv_2306_12351
