module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miklos Bona, Ovidiu Costin, Boris Pittel,
   "The likely maximum size of twin subtrees in a large random tree", arXiv:2312.01190,
   https://arxiv.org/abs/2312.01190. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SectorAsymptotics
public import Papers.arxiv_2312_01190.GenFun
public import Papers.arxiv_2312_01190.BesselBound
public import Papers.arxiv_2312_01190.LowerBoundOuter

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Integrals.SqrtQuadratic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Part (b) Inner-Disk Laplace Product Ratio and Asymptotic Lower Bound

This module develops the real baseline Laplace product, uniform complex-to-real product ratio
estimate on the inner disk, repaired asymptotic lower bound for the baseline product, and
packaged inner-disk integrand representation for Part (b) of Theorem `\ref{thmStar}` in
Bóna–Costin–Pittel (`arXiv:2312.01190`, Section 2.2) under standard Lean axioms.

## Main declarations

* `innerRealProd`, `innerRealProd_def`, `innerRealProd_pos`:
  real baseline Laplace product $\prod_{j < d(k)} \pi^{-1} \mathrm{Re}\, G(\sqrt{X_j(k)})$.
* `GLaplace_ofReal_eq`, `GLaplace_ofReal_pos`, `GLaplace_ofReal_ge_pi_exp_neg_two_mul`,
  `GLaplace_ofReal_ge_pi_exp_neg_four`: reality, positivity, and Jensen lower bounds.
* `norm_exp_sub_exp_le_of_re_nonpos`, `norm_GLaplace_ZTerm_sub_ofReal_le`,
  `norm_prod_sub_one_le_exp_sum_sub_one`, `inner_glaplace_prod_ratio_tendsto_zero`:
  uniform convergence $\prod_{j < d(k)} G(Z_j) / \prod_{j < d(k)} G(\sqrt{X_j}) \to 1$ on
  $\|\boldsymbol{\xi}\| \le k^{-1/2 + \varepsilon}$ for $\varepsilon \in (0, 1/6)$.
* `innerRealProd_ge_of_eventually`: repaired lower bound `\eqref{3.09}`–`\eqref{3.11}` on
  `innerRealProd k`.
* `innerErr`, `innerErr_continuous`, `inner_integrand_eq_main_mul_one_add_err`:
  inner-disk integrand factorization `\eqref{3.12}` with uniformly vanishing error.

## Source correspondence & errata

* `arXiv:2312.01190`, `main.tex`, Section 2.2:
  * `\eqref{3.08}` and product ratio: `innerRealProd`, `inner_glaplace_prod_ratio_tendsto_zero`.
  * `\eqref{3.09}`–`\eqref{3.11}`: `GLaplace_ofReal_ge_pi_exp_neg_two_mul`,
    `innerRealProd_ge_of_eventually`. In `main.tex` lines 534–602, splitting at
    $j(k) = \lfloor \log k / \log\log k \rfloor$ asserts
    $\exp(-2\sum_{j \ge j(k)} X_j) = \exp(O(k / j(k)!)) = k^{O(\log\log\log k / \log\log k)}$,
    which is invalid because $k / j(k)! \to \infty$ super-logarithmically. Here the split is
    repaired at $M(k) = \#\{j < d(k) : \sqrt{X_j(k)} \ge 1\}$.
  * `\eqref{3.12}`: `inner_integrand_eq_main_mul_one_add_err`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Nat

namespace Papers.arxiv_2312_01190

/-! ### 1. Real baseline Laplace product `innerRealProd` -/

/-- Real baseline Laplace product $\prod_{j < d(k)} \pi^{-1} \mathrm{Re}\, G(\sqrt{X_j(k)})$. -/
noncomputable def innerRealProd (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (dCutB k), ((Real.pi : ℝ)⁻¹ * (GLaplace (XSqrt k j : ℂ)).re)

/-- Definitional expansion of `innerRealProd`. -/
theorem innerRealProd_def (k : ℕ) :
    innerRealProd k =
      ∏ j ∈ Finset.range (dCutB k), ((Real.pi : ℝ)⁻¹ * (GLaplace (XSqrt k j : ℂ)).re) := by
  rfl

/-- Evaluation of `innerRealProd` at `k = 0`. -/
@[simp]
theorem innerRealProd_zero : innerRealProd 0 = 1 := by simp [innerRealProd_def]

/-- Evaluation of `innerRealProd` at `k = 1`. -/
@[simp]
theorem innerRealProd_one : innerRealProd 1 = 1 := by simp [innerRealProd_def]

private lemma GLaplace_ofReal_re (r : ℝ) :
    (GLaplace (r : ℂ)).re =
      ∫ y in (0 : ℝ)..4, Real.exp (-r * y) / Real.sqrt (y * (4 - y)) := by
  rw [GLaplace_def, show (∫ y in (0 : ℝ)..4, Complex.exp (-(r : ℂ) * (y : ℂ)) /
      ((Real.sqrt (y * (4 - y)) : ℝ) : ℂ)) =
      ((∫ y in (0 : ℝ)..4, Real.exp (-r * y) / Real.sqrt (y * (4 - y)) : ℝ) : ℂ) from by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun y _ ↦ by push_cast; rfl, Complex.ofReal_re]

/-- Reality of `GLaplace` on real arguments. -/
theorem GLaplace_ofReal_eq (r : ℝ) : GLaplace (r : ℂ) = ((GLaplace (r : ℂ)).re : ℂ) := by
  have hconj := GLaplace_conj (r : ℂ)
  rw [Complex.conj_ofReal] at hconj
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hconj.symm)

private lemma intervalIntegrable_real_laplace (r : ℝ) :
    IntervalIntegrable (fun y : ℝ ↦ Real.exp (-r * y) / Real.sqrt (y * (4 - y))) volume 0 4 := by
  have hw : IntervalIntegrable (fun y : ℝ ↦ 1 / Real.sqrt (y * (4 - y))) volume 0 4 := by
    simpa only [sub_zero] using
      TauCeti.intervalIntegrable_one_div_sqrt_mul_sub_mul_sub (a := (0 : ℝ)) (b := 4)
  have hmul := hw.continuousOn_mul
    (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-r * y)).continuousOn
  rwa [show (fun y : ℝ ↦ Real.exp (-r * y) * (1 / Real.sqrt (y * (4 - y)))) =
      fun y : ℝ ↦ Real.exp (-r * y) / Real.sqrt (y * (4 - y)) from funext fun y ↦ by ring] at hmul

/-- Jensen-type exponential lower bound on `GLaplace` for real arguments. -/
theorem GLaplace_ofReal_ge_pi_exp_neg_two_mul (r : ℝ) :
    Real.pi * Real.exp (-2 * r) ≤ (GLaplace (r : ℂ)).re := by
  rw [GLaplace_ofReal_re]
  let w₁ : ℝ → ℝ := fun y ↦ 1 / Real.sqrt (y * (4 - y))
  let w₂ : ℝ → ℝ := fun y ↦ y / Real.sqrt (y * (4 - y))
  have hw₁_int : IntervalIntegrable w₁ volume 0 4 := by
    simpa only [w₁, sub_zero] using
      TauCeti.intervalIntegrable_one_div_sqrt_mul_sub_mul_sub (a := (0 : ℝ)) (b := 4)
  have hw₂_int : IntervalIntegrable w₂ volume 0 4 := by
    simpa only [w₂, sub_zero] using
      TauCeti.intervalIntegrable_div_sqrt_mul_sub_mul_sub (a := (0 : ℝ)) (b := 4)
  have hw₁_val : ∫ y in (0 : ℝ)..4, w₁ y = Real.pi := by
    simpa only [w₁, sub_zero] using
      TauCeti.integral_one_div_sqrt_mul_sub_mul_sub (a := (0 : ℝ)) (b := 4) (by norm_num)
  have hw₂_val : ∫ y in (0 : ℝ)..4, w₂ y = 2 * Real.pi := by
    simpa only [w₂, sub_zero] using
      (TauCeti.integral_div_sqrt_mul_sub_mul_sub (a := (0 : ℝ)) (b := 4) (by norm_num)).trans
        (by ring)
  let g : ℝ → ℝ := fun y ↦ Real.exp (-2 * r) * ((1 + 2 * r) * w₁ y - r * w₂ y)
  have hg_val : ∫ y in (0 : ℝ)..4, g y = Real.pi * Real.exp (-2 * r) := by
    dsimp only [g]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hw₁_int.const_mul _) (hw₂_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hw₁_val, hw₂_val]
    ring
  have hpt : ∀ y ∈ Set.Icc (0 : ℝ) 4, g y ≤ Real.exp (-r * y) / Real.sqrt (y * (4 - y)) := by
    intro y hy
    rcases hy.1.eq_or_lt with rfl | hy0; · simp [g, w₁, w₂]
    rcases hy.2.eq_or_lt with rfl | hy4; · simp [g, w₁, w₂]
    have hs_pos : 0 < Real.sqrt (y * (4 - y)) :=
      Real.sqrt_pos.mpr (mul_pos hy0 (sub_pos.mpr hy4))
    have hnum : Real.exp (-2 * r) * (1 - r * (y - 2)) ≤ Real.exp (-r * y) := by
      have h1 := mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (-r * (y - 2))] :
          1 - r * (y - 2) ≤ Real.exp (-r * (y - 2))) (Real.exp_pos (-2 * r)).le
      rwa [← Real.exp_add, show -2 * r + -r * (y - 2) = -r * y by ring] at h1
    rw [show g y = Real.exp (-2 * r) * (1 - r * (y - 2)) / Real.sqrt (y * (4 - y)) by
      dsimp only [g, w₁, w₂]; ring]
    exact div_le_div_of_nonneg_right hnum hs_pos.le
  exact hg_val.symm.trans_le (intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 4)
    (((hw₁_int.const_mul (1 + 2 * r)).sub (hw₂_int.const_mul r)).const_mul (Real.exp (-2 * r)))
    (intervalIntegrable_real_laplace r) hpt)

/-- Positivity of `GLaplace` on real arguments. -/
theorem GLaplace_ofReal_pos (r : ℝ) : 0 < (GLaplace (r : ℂ)).re :=
  lt_of_lt_of_le (by positivity) (GLaplace_ofReal_ge_pi_exp_neg_two_mul r)

/-- Uniform positive lower bound on `GLaplace` for real arguments `r ≤ 1`. -/
theorem GLaplace_ofReal_ge_pi_exp_neg_four {r : ℝ} (hr : r ≤ 1) :
    Real.pi * Real.exp (-4) ≤ (GLaplace (r : ℂ)).re :=
  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) Real.pi_pos.le).trans
    (GLaplace_ofReal_ge_pi_exp_neg_two_mul r)

/-- Strict positivity of the real baseline product `innerRealProd k`. -/
theorem innerRealProd_pos (k : ℕ) : 0 < innerRealProd k := by
  rw [innerRealProd_def]
  exact Finset.prod_pos fun j _ ↦
    mul_pos (inv_pos.mpr Real.pi_pos) (GLaplace_ofReal_pos (XSqrt k j))

/-! ### 2. Uniform complex-to-real product ratio on the inner disk -/

/-- Fundamental Theorem of Calculus Lipschitz bound for `Complex.exp` on `{z : z.re ≤ 0}`. -/
theorem norm_exp_sub_exp_le_of_re_nonpos {a b : ℂ} (ha : a.re ≤ 0) (hb : b.re ≤ 0) :
    ‖Complex.exp a - Complex.exp b‖ ≤ ‖a - b‖ := by
  let γ : ℝ → ℂ := fun t ↦ Complex.exp (b + (t : ℂ) * (a - b))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt γ ((a - b) * γ t) t := fun t _ ↦ by
    simpa [γ, mul_comm] using
      ((((hasDerivAt_id t).ofReal_comp).mul_const (a - b)).const_add b).cexp
  have hint : IntervalIntegrable (fun t : ℝ ↦ (a - b) * γ t) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ (a - b) * γ t).intervalIntegrable 0 1
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖(a - b) * γ t‖ ≤ ‖a - b‖ := fun t ht ↦ by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hre : (b + (t : ℂ) * (a - b)).re ≤ 0 := by
      have : (b + (t : ℂ) * (a - b)).re = (1 - t) * b.re + t * a.re := by
        simp [Complex.add_re, Complex.mul_re]; ring
      rw [this]; nlinarith [ht.1, ht.2]
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (by simpa [γ, Complex.norm_exp] using Real.exp_le_one_iff.mpr hre)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    show γ 1 - γ 0 = Complex.exp a - Complex.exp b by simp [γ]] at hnorm
  simpa using hnorm

/-- Nonnegativity of `(ZTerm k ξ₁ ξ₂ j).re` when `|ξ₁ + j * ξ₂| < π / 4`. -/
theorem ZTerm_re_nonneg (k j : ℕ) {ξ₁ ξ₂ : ℝ} (hθ : |ξ₁ + (j : ℝ) * ξ₂| < Real.pi / 4) :
    0 ≤ (ZTerm k ξ₁ ξ₂ j).re := by
  rw [ZTerm_re]
  have h := abs_lt.mp hθ
  exact mul_nonneg (XSqrt_nonneg k j) (Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)

private lemma half_norm_ZTerm_le_re (k j : ℕ) {ξ₁ ξ₂ : ℝ}
    (hθ : |ξ₁ + (j : ℝ) * ξ₂| < Real.pi / 4) :
    (1 / 2 : ℝ) * ‖ZTerm k ξ₁ ξ₂ j‖ ≤ (ZTerm k ξ₁ ξ₂ j).re := by
  rw [norm_ZTerm, ZTerm_re, mul_comm (1 / 2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (XSqrt_nonneg k j)
  let ang : ℝ := (ξ₁ + (j : ℝ) * ξ₂) / 2
  have hle : |ang| ≤ Real.pi / 3 := by
    have hlt := abs_lt.mp hθ; dsimp [ang]; rw [abs_le]; constructor <;> linarith [Real.pi_pos]
  rw [← Real.cos_pi_div_three, ← Real.cos_abs ang]
  exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg ang, hle.trans (by linarith [Real.pi_pos])⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hle

/-- Pointwise complex-to-real difference bound for `GLaplace (ZTerm k ξ₁ ξ₂ j)`. -/
theorem norm_GLaplace_ZTerm_sub_ofReal_le (k j : ℕ) {ξ₁ ξ₂ : ℝ}
    (hθ : |ξ₁ + (j : ℝ) * ξ₂| < Real.pi / 4) :
    ‖GLaplace (ZTerm k ξ₁ ξ₂ j) - GLaplace (XSqrt k j : ℂ)‖ ≤
      2 * Real.pi * XSqrt k j * |ξ₁ + (j : ℝ) * ξ₂| := by
  let Z : ℂ := ZTerm k ξ₁ ξ₂ j; let X : ℝ := XSqrt k j; let θ : ℝ := ξ₁ + (j : ℝ) * ξ₂
  have hZ_re : 0 ≤ Z.re := ZTerm_re_nonneg k j hθ
  have hX_nn : 0 ≤ X := XSqrt_nonneg k j
  have hZX : ‖Z - (X : ℂ)‖ ≤ X * (|θ| / 2) := by
    have hexp_bd : ‖Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) - Complex.exp 0‖ ≤ |θ| / 2 :=
      (norm_exp_sub_exp_le_of_re_nonpos (by simp) (by simp)).trans_eq (by simp)
    rw [show Z - (X : ℂ) = (X : ℂ) * (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
      Complex.exp 0) by dsimp only [Z, X, θ]; rw [Complex.exp_zero, ZTerm_def]; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hX_nn]
    exact mul_le_mul_of_nonneg_left hexp_bd hX_nn
  let F : ℝ → ℂ := fun y ↦
    (Complex.exp (-Z * (y : ℂ)) - Complex.exp (-(X : ℂ) * (y : ℂ))) /
      ((Real.sqrt (y * (4 - y)) : ℝ) : ℂ)
  let w : ℝ → ℝ := fun y ↦ 1 / Real.sqrt (y * (4 - y))
  have hsub : GLaplace Z - GLaplace (X : ℂ) = ∫ y in (0 : ℝ)..4, F y := by
    rw [GLaplace_def, GLaplace_def,
      ← intervalIntegral.integral_sub (Complex.intervalIntegrable_laplaceBesselI0 Z)
        (Complex.intervalIntegrable_laplaceBesselI0 (X : ℂ))]
    exact intervalIntegral.integral_congr fun y _ ↦ by dsimp only [F]; ring
  have hF_int : IntervalIntegrable F volume 0 4 :=
    ((Complex.intervalIntegrable_laplaceBesselI0 Z).sub
      (Complex.intervalIntegrable_laplaceBesselI0 (X : ℂ))).congr fun y _ ↦ by
        dsimp only [F]; ring
  have hw_int : IntervalIntegrable w volume 0 4 := by
    simpa only [w, sub_zero] using
      TauCeti.intervalIntegrable_one_div_sqrt_mul_sub_mul_sub (a := (0 : ℝ)) (b := 4)
  have hw_val : ∫ y in (0 : ℝ)..4, w y = Real.pi := by
    simpa only [w, sub_zero] using
      TauCeti.integral_one_div_sqrt_mul_sub_mul_sub (a := (0 : ℝ)) (b := 4) (by norm_num)
  have hpt : ∀ y ∈ Set.Icc (0 : ℝ) 4, ‖F y‖ ≤ (2 * X * |θ|) * w y := fun y hy ↦ by
    dsimp only [F, w]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv,
      one_div]
    have hre1 : (-Z * (y : ℂ)).re ≤ 0 := by
      simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hZ_re) hy.1
    have hre2 : (-(X : ℂ) * (y : ℂ)).re ≤ 0 := by
      simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hX_nn) hy.1
    have hnorm_arg : ‖-Z * (y : ℂ) - -(X : ℂ) * (y : ℂ)‖ ≤ 2 * X * |θ| := by
      rw [show -Z * (y : ℂ) - -(X : ℂ) * (y : ℂ) = -((Z - (X : ℂ)) * (y : ℂ)) by ring,
        norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.1]
      exact (mul_le_mul hZX hy.2 hy.1 (by positivity)).trans_eq (by ring)
    exact mul_le_mul_of_nonneg_right
      ((norm_exp_sub_exp_le_of_re_nonpos hre1 hre2).trans hnorm_arg)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hnorm_int := (intervalIntegral.norm_integral_le_integral_norm
    (by norm_num : (0 : ℝ) ≤ 4) (f := F)).trans
      (intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 4) hF_int.norm
        (hw_int.const_mul _) hpt)
  rw [intervalIntegral.integral_const_mul, hw_val] at hnorm_int
  change ‖GLaplace Z - GLaplace (X : ℂ)‖ ≤ _
  rw [hsub]
  exact hnorm_int.trans_eq (by ring)

/-- Finite-product perturbation bound `‖∏ w - 1‖ ≤ exp (∑ ‖w - 1‖) - 1`. -/
theorem norm_prod_sub_one_le_exp_sum_sub_one {ι : Type*} (s : Finset ι) (w : ι → ℂ) :
    ‖∏ j ∈ s, w j - 1‖ ≤ Real.exp (∑ j ∈ s, ‖w j - 1‖) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    let P : ℂ := ∏ j ∈ s, w j; let S : ℝ := ∑ j ∈ s, ‖w j - 1‖
    have hP_bd : ‖P‖ ≤ Real.exp S := by
      have htri : ‖P‖ ≤ ‖P - 1‖ + 1 := by simpa using norm_add_le (P - 1) 1
      linarith
    have htri : ‖w a * P - 1‖ ≤ ‖w a - 1‖ * ‖P‖ + ‖P - 1‖ := by
      rw [show w a * P - 1 = (w a - 1) * P + (P - 1) by ring, ← norm_mul]
      exact norm_add_le _ _
    have hexp_1 : 1 + ‖w a - 1‖ ≤ Real.exp ‖w a - 1‖ := by
      simpa [add_comm] using Real.add_one_le_exp ‖w a - 1‖
    calc ‖w a * P - 1‖ ≤ ‖w a - 1‖ * ‖P‖ + ‖P - 1‖ := htri
      _ ≤ ‖w a - 1‖ * Real.exp S + (Real.exp S - 1) := by gcongr
      _ = (1 + ‖w a - 1‖) * Real.exp S - 1 := by ring
      _ ≤ Real.exp ‖w a - 1‖ * Real.exp S - 1 := by gcongr
      _ = Real.exp (‖w a - 1‖ + S) - 1 := by rw [← Real.exp_add]

private lemma tendsto_log_nat : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_ll_nat : Tendsto (fun k : ℕ ↦ Real.log (Real.log (k : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat

private lemma tendsto_lll_nat :
    Tendsto (fun k : ℕ ↦ Real.log (Real.log (Real.log (k : ℝ)))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_ll_nat

private noncomputable def laplaceConst : ℝ :=
  (1 / 2 : ℝ) * ∫ η in (0 : ℝ)..4, η ^ (-(1 / 2 : ℝ)) * Real.exp (-η)

private lemma tendsto_log_pow_mul_rpow_neg_zero {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k : ℕ ↦ (Real.log (k : ℝ)) ^ n * (k : ℝ) ^ (-η)) atTop (nhds 0) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (η / (n : ℝ))) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (div_pos hη (Nat.cast_pos.mpr hn))).tendsto_div_nhds_zero
  have hpow : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (η / (n : ℝ))) ^ n) atTop (nhds 0) := by
    simpa only [zero_pow (by omega : n ≠ 0)] using hlog.pow n
  refine (hpow.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hden : ((k : ℝ) ^ (η / (n : ℝ))) ^ n = (k : ℝ) ^ η := by
    rw [← Real.rpow_natCast ((k : ℝ) ^ (η / (n : ℝ))) n, ← Real.rpow_mul hk_pos.le,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  dsimp only [Function.comp_def]
  rw [div_pow, hden, Real.rpow_neg hk_pos.le, div_eq_mul_inv]

private lemma laplaceConst_pos : 0 < laplaceConst := by
  rw [laplaceConst]
  have h_oo := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 4)).mp
    ((intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : -(1 : ℝ) < -(1 / 2))).mul_continuousOn
      (by fun_prop : Continuous fun η : ℝ ↦ Real.exp (-η)).continuousOn)
  have hc_oo := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 4)).mp
    (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := 4)
      (c := (1 / 2 : ℝ) * Real.exp (-4)))
  have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq zero_le_two]; norm_num
  have hmono := setIntegral_mono_on hc_oo h_oo measurableSet_Ioo fun η hη ↦ by
    have hrpow : (1 / 2 : ℝ) ≤ η ^ (-(1 / 2 : ℝ)) := by
      nth_rw 1 [← h4]
      exact Real.rpow_le_rpow_of_nonpos hη.1 hη.2.le (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    exact mul_le_mul hrpow (Real.exp_le_exp.mpr (by linarith [hη.2])) (Real.exp_pos _).le
      (by positivity)
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith [Real.exp_pos (-4)]

private lemma glaplace_ZTerm_ratio_sub_one_le {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hsec : ∀ z : ℂ, (1 / 2 : ℝ) * ‖z‖ ≤ z.re → 1 ≤ ‖z‖ →
      ‖GLaplace z - (Real.sqrt Real.pi : ℂ) / (2 * z ^ ((1 / 2 : ℝ) : ℂ))‖ ≤
        C₀ * ‖z‖ ^ (-(3 / 2 : ℝ)))
    {k : ℕ} (hk_log : 1 ≤ Real.log (k : ℝ)) {ξ₁ ξ₂ : ℝ} (j : ℕ)
    (hθ : |ξ₁ + (j : ℝ) * ξ₂| < Real.pi / 4) :
    let A₁ : ℝ := max (Real.sqrt Real.pi / (8 * laplaceConst))
      (max (2 * Real.pi / laplaceConst) (2 * Real.exp 4))
    let A₂ : ℝ := 2 * C₀ / laplaceConst
    ‖GLaplace (ZTerm k ξ₁ ξ₂ j) / GLaplace (XSqrt k j : ℂ) - 1‖ ≤
      A₁ * (Real.log (k : ℝ)) ^ 6 * |ξ₁ + (j : ℝ) * ξ₂| + A₂ / (Real.log (k : ℝ)) ^ 4 := by
  intro A₁ A₂
  have hc₀_pos := laplaceConst_pos
  let Z : ℂ := ZTerm k ξ₁ ξ₂ j; let X : ℝ := XSqrt k j; let θ : ℝ := ξ₁ + (j : ℝ) * ξ₂
  have hX_nn : 0 ≤ X := XSqrt_nonneg k j
  have hGX_ne : GLaplace (X : ℂ) ≠ 0 := fun h0 ↦
    (GLaplace_ofReal_pos X).ne' (by simpa using congrArg Complex.re h0)
  rw [div_sub_one hGX_ne, norm_div]
  have hlog6 : 1 ≤ (Real.log (k : ℝ)) ^ 6 := one_le_pow₀ hk_log
  have hlog4_pos : 0 < (Real.log (k : ℝ)) ^ 4 := by positivity
  have hA₂_nn : 0 ≤ A₂ := by dsimp only [A₂]; positivity
  by_cases hlarge : (Real.log (k : ℝ)) ^ 4 ≤ X
  · have hX_ge1 : 1 ≤ X := (one_le_pow₀ hk_log).trans hlarge
    have hGX_ge : laplaceConst * X ^ (-(1 / 2 : ℝ)) ≤ ‖GLaplace (X : ℂ)‖ := by
      simpa [laplaceConst] using (GLaplace_ofReal_ge hX_ge1).trans (Complex.re_le_norm _)
    have hX_norm : ‖(X : ℂ)‖ = X := by rw [Complex.norm_real, Real.norm_of_nonneg hX_nn]
    have hsec_Z := hsec Z (half_norm_ZTerm_le_re k j hθ) (by rwa [norm_ZTerm])
    have hsec_X := hsec (X : ℂ) (by rw [hX_norm, Complex.ofReal_re]; linarith) (by rwa [hX_norm])
    rw [norm_ZTerm] at hsec_Z; rw [hX_norm] at hsec_X
    have hX_cpow : (X : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = (Real.sqrt X : ℂ) := by
      rw [← Complex.ofReal_cpow hX_nn (1 / 2), ← Real.sqrt_eq_rpow]
    have hZ_cpow : Z ^ ((1 / 2 : ℝ) : ℂ) =
        (Real.sqrt X : ℂ) * Complex.exp (Complex.I * ((θ / 4 : ℝ) : ℂ)) := by
      dsimp only [Z, X, θ]; rw [ZTerm_def, TauCeti.ofReal_mul_cpow hX_nn, hX_cpow]; congr 1
      have hlt := abs_lt.mp hθ
      rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
        Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])]
      congr 1; push_cast; ring
    let L_X : ℂ := (Real.sqrt Real.pi : ℂ) / (2 * (Real.sqrt X : ℂ))
    let L_Z : ℂ := (Real.sqrt Real.pi : ℂ) / (2 * Z ^ ((1 / 2 : ℝ) : ℂ))
    have hLZ_eq : L_Z = L_X * Complex.exp (-Complex.I * ((θ / 4 : ℝ) : ℂ)) := by
      dsimp only [L_Z, L_X]
      rw [hZ_cpow, div_eq_mul_inv, mul_inv, mul_inv, ← Complex.exp_neg, neg_mul]; ring
    have hexp_diff : ‖Complex.exp (-Complex.I * ((θ / 4 : ℝ) : ℂ)) - 1‖ ≤ |θ| / 4 := by
      rw [← Complex.exp_zero]
      exact (norm_exp_sub_exp_le_of_re_nonpos (by simp) (by simp)).trans_eq (by simp)
    have hLX_norm : ‖L_X‖ = (Real.sqrt Real.pi / 2) * X ^ (-(1 / 2 : ℝ)) := by
      dsimp only [L_X]
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
        div_eq_mul_inv, mul_inv, Real.sqrt_eq_rpow X, ← Real.rpow_neg hX_nn]; ring
    have hL_diff : ‖L_Z - L_X‖ ≤ (Real.sqrt Real.pi / 8) * X ^ (-(1 / 2 : ℝ)) * |θ| := by
      rw [hLZ_eq, show L_X * Complex.exp (-Complex.I * ((θ / 4 : ℝ) : ℂ)) - L_X =
        L_X * (Complex.exp (-Complex.I * ((θ / 4 : ℝ) : ℂ)) - 1) by ring, norm_mul, hLX_norm]
      exact (mul_le_mul_of_nonneg_left hexp_diff (by positivity)).trans_eq (by ring)
    have hnum_bd : ‖GLaplace Z - GLaplace (X : ℂ)‖ ≤
        2 * C₀ * X ^ (-(3 / 2 : ℝ)) + (Real.sqrt Real.pi / 8) * X ^ (-(1 / 2 : ℝ)) * |θ| := by
      rw [show GLaplace Z - GLaplace (X : ℂ) =
        (GLaplace Z - L_Z) + (L_Z - L_X) + (L_X - GLaplace (X : ℂ)) by ring]
      have h1 := norm_add_le ((GLaplace Z - L_Z) + (L_Z - L_X)) (L_X - GLaplace (X : ℂ))
      have h2 := norm_add_le (GLaplace Z - L_Z) (L_Z - L_X)
      have h3 : ‖L_X - GLaplace (X : ℂ)‖ ≤ C₀ * X ^ (-(3 / 2 : ℝ)) := by
        rw [norm_sub_rev]; simpa only [L_X, hX_cpow] using hsec_X
      linarith
    have hX_pos : 0 < X := lt_of_lt_of_le one_pos hX_ge1
    have hrpow_pos : 0 < X ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hX_pos _
    have hX_split : X ^ (-(3 / 2 : ℝ)) = X⁻¹ * X ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hX_pos]; congr 1; norm_num
    have hA₁' : Real.sqrt Real.pi / (8 * laplaceConst) ≤ A₁ * (Real.log (k : ℝ)) ^ 6 :=
      (le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) hlog6)
    calc ‖GLaplace Z - GLaplace (X : ℂ)‖ / ‖GLaplace (X : ℂ)‖
        ≤ (2 * C₀ * X ^ (-(3 / 2 : ℝ)) +
            (Real.sqrt Real.pi / 8) * X ^ (-(1 / 2 : ℝ)) * |θ|) /
              (laplaceConst * X ^ (-(1 / 2 : ℝ))) :=
          div_le_div₀ ((norm_nonneg _).trans hnum_bd) hnum_bd (mul_pos hc₀_pos hrpow_pos) hGX_ge
      _ = A₂ * X⁻¹ + (Real.sqrt Real.pi / (8 * laplaceConst)) * |θ| := by
          dsimp only [A₂]; rw [hX_split]; field_simp [hc₀_pos.ne', hrpow_pos.ne']
      _ ≤ A₁ * (Real.log (k : ℝ)) ^ 6 * |θ| + A₂ / (Real.log (k : ℝ)) ^ 4 := by
          have h1 : A₂ * X⁻¹ ≤ A₂ / (Real.log (k : ℝ)) ^ 4 := by
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left (inv_anti₀ hlog4_pos hlarge) hA₂_nn
          linarith [mul_le_mul_of_nonneg_right hA₁' (abs_nonneg θ)]
  · have hlt : X < (Real.log (k : ℝ)) ^ 4 := lt_of_not_ge hlarge
    have hnum_bd := norm_GLaplace_ZTerm_sub_ofReal_le k j hθ
    by_cases h1 : 1 ≤ X
    · have hGX_ge : laplaceConst * X ^ (-(1 / 2 : ℝ)) ≤ ‖GLaplace (X : ℂ)‖ := by
        simpa [laplaceConst] using (GLaplace_ofReal_ge h1).trans (Complex.re_le_norm _)
      have hrpow_ge : ((Real.log (k : ℝ)) ^ 2)⁻¹ ≤ X ^ (-(1 / 2 : ℝ)) := by
        have heq : ((Real.log (k : ℝ)) ^ 2)⁻¹ = ((Real.log (k : ℝ)) ^ 4) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast (Real.log (k : ℝ)) 4, ← Real.rpow_mul (by linarith),
            show ((4 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -2 by norm_num, Real.rpow_neg (by linarith),
            show (Real.log (k : ℝ)) ^ (2 : ℝ) = (Real.log (k : ℝ)) ^ (2 : ℕ) by norm_cast]
        rw [heq]; exact Real.rpow_le_rpow_of_nonpos (by linarith) hlt.le (by norm_num)
      have hden_ge : laplaceConst / (Real.log (k : ℝ)) ^ 2 ≤ ‖GLaplace (X : ℂ)‖ := by
        rw [div_eq_mul_inv]; exact (mul_le_mul_of_nonneg_left hrpow_ge hc₀_pos.le).trans hGX_ge
      have hA₁ : 2 * Real.pi / laplaceConst ≤ A₁ := le_trans (le_max_left _ _) (le_max_right _ _)
      calc ‖GLaplace Z - GLaplace (X : ℂ)‖ / ‖GLaplace (X : ℂ)‖
          ≤ (2 * Real.pi * (Real.log (k : ℝ)) ^ 4 * |θ|) /
              (laplaceConst / (Real.log (k : ℝ)) ^ 2) :=
            div_le_div₀ (by positivity) (hnum_bd.trans (by gcongr)) (by positivity) hden_ge
        _ = (2 * Real.pi / laplaceConst) * (Real.log (k : ℝ)) ^ 6 * |θ| := by
            field_simp [hc₀_pos.ne', (by linarith : Real.log (k : ℝ) ≠ 0)]
        _ ≤ A₁ * (Real.log (k : ℝ)) ^ 6 * |θ| + A₂ / (Real.log (k : ℝ)) ^ 4 := by
            have hle : (2 * Real.pi / laplaceConst) * (Real.log (k : ℝ)) ^ 6 * |θ| ≤
                A₁ * (Real.log (k : ℝ)) ^ 6 * |θ| := by gcongr
            linarith [show 0 ≤ A₂ / (Real.log (k : ℝ)) ^ 4 by positivity]
    · have hGX_ge : Real.pi * Real.exp (-4) ≤ ‖GLaplace (X : ℂ)‖ :=
        (GLaplace_ofReal_ge_pi_exp_neg_four (lt_of_not_ge h1).le).trans (Complex.re_le_norm _)
      have hA₁' : 2 * Real.exp 4 ≤ A₁ * (Real.log (k : ℝ)) ^ 6 :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans
          (le_mul_of_one_le_right (by positivity) hlog6)
      have hnum_le : 2 * Real.pi * X * |θ| ≤ 2 * Real.pi * |θ| := by
        calc 2 * Real.pi * X * |θ| ≤ 2 * Real.pi * 1 * |θ| := by
              gcongr; exact (lt_of_not_ge h1).le
          _ = 2 * Real.pi * |θ| := by ring
      calc ‖GLaplace Z - GLaplace (X : ℂ)‖ / ‖GLaplace (X : ℂ)‖
          ≤ (2 * Real.pi * |θ|) / (Real.pi * Real.exp (-4)) :=
            div_le_div₀ (by positivity) (hnum_bd.trans hnum_le) (by positivity) hGX_ge
        _ = (2 * Real.exp 4) * |θ| := by rw [Real.exp_neg]; field_simp [Real.pi_ne_zero]
        _ ≤ A₁ * (Real.log (k : ℝ)) ^ 6 * |θ| + A₂ / (Real.log (k : ℝ)) ^ 4 := by
            linarith [mul_le_mul_of_nonneg_right hA₁' (abs_nonneg θ),
              show 0 ≤ A₂ / (Real.log (k : ℝ)) ^ 4 by positivity]

/-- Uniform vanishing of the complex-to-real `GLaplace` product ratio minus `1` on the inner
disk `ξ₁ ^ 2 + ξ₂ ^ 2 ≤ rCut k ε ^ 2` for `ε ∈ (0, 1 / 6)`. -/
theorem inner_glaplace_prod_ratio_tendsto_zero {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 6)) :
    ∃ E₂ : ℕ → ℝ, Tendsto E₂ atTop (nhds 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ ξ₁ ξ₂ : ℝ, ξ₁ ^ 2 + ξ₂ ^ 2 ≤ (rCut k ε) ^ 2 →
        ‖(∏ j ∈ Finset.range (dCutB k), GLaplace (ZTerm k ξ₁ ξ₂ j)) /
            (∏ j ∈ Finset.range (dCutB k), GLaplace (XSqrt k j : ℂ)) - 1‖ ≤ E₂ k := by
  obtain ⟨C₀, hC₀, hsec⟩ :=
    Complex.exists_norm_integral_laplaceBesselI0_sub_le_sector (c := 1 / 2) (by norm_num)
  have hsec' : ∀ z : ℂ, (1 / 2 : ℝ) * ‖z‖ ≤ z.re → 1 ≤ ‖z‖ →
      ‖GLaplace z - (Real.sqrt Real.pi : ℂ) / (2 * z ^ ((1 / 2 : ℝ) : ℂ))‖ ≤
        C₀ * ‖z‖ ^ (-(3 / 2 : ℝ)) := by simpa only [GLaplace_def] using hsec
  have hc₀_pos := laplaceConst_pos
  let A₁ : ℝ := max (Real.sqrt Real.pi / (8 * laplaceConst))
    (max (2 * Real.pi / laplaceConst) (2 * Real.exp 4))
  let A₂ : ℝ := 2 * C₀ / laplaceConst
  let S : ℕ → ℝ := fun k ↦
    (dCutB k : ℝ) * (A₁ * (Real.log (k : ℝ)) ^ 6 * ((dCutB k : ℝ) + 1) * rCut k ε +
      A₂ / (Real.log (k : ℝ)) ^ 4)
  let E₂ : ℕ → ℝ := fun k ↦ Real.exp (S k) - 1
  have hS_lim : Tendsto S atTop (nhds 0) := by
    let δ : ℝ := 1 / 2 - ε
    have hδ : 0 < δ := by dsimp [δ]; linarith [hε.2]
    have hdom1 :
        Tendsto (fun k : ℕ ↦ 6 * A₁ * ((Real.log (k : ℝ)) ^ 8 * (k : ℝ) ^ (-δ))) atTop (nhds 0) :=
      by simpa only [mul_zero] using
        (tendsto_log_pow_mul_rpow_neg_zero (n := 8) (by decide) hδ).const_mul (6 * A₁)
    have hdom2 : Tendsto (fun k : ℕ ↦ 2 * A₂ * (Real.log (k : ℝ)) ^ (-3 : ℤ)) atTop (nhds 0) := by
      have h := (tendsto_zpow_atTop_zero (by norm_num : (-3 : ℤ) < 0)).comp tendsto_log_nat
      simpa only [Function.comp_def, mul_zero] using h.const_mul (2 * A₂)
    refine squeeze_zero' ?_ ?_ (by simpa only [add_zero] using hdom1.add hdom2)
    · filter_upwards [eventually_ge_atTop 3, tendsto_log_nat.eventually_ge_atTop 1]
        with k _ hk_log
      have hr_nn := rCut_nonneg k ε; dsimp only [S]; positivity
    · filter_upwards [eventually_ge_atTop 3, tendsto_log_nat.eventually_ge_atTop 1,
        tendsto_ll_nat.eventually_ge_atTop 1] with k hk3 hk_log hk_ll
      have hd_le : (dCutB k : ℝ) ≤ 2 * Real.log (k : ℝ) :=
        (dCutB_le_of_three_le hk3).trans (div_le_self (by positivity) hk_ll)
      have hd1_le : (dCutB k : ℝ) + 1 ≤ 3 * Real.log (k : ℝ) := by linarith
      have hr_eq : rCut k ε = (k : ℝ) ^ (-δ) := by rw [rCut_def]; congr 1; dsimp [δ]; ring
      have hr_nn := rCut_nonneg k ε
      have ht1 : (dCutB k : ℝ) * (A₁ * (Real.log (k : ℝ)) ^ 6 * ((dCutB k : ℝ) + 1) * rCut k ε) ≤
          6 * A₁ * ((Real.log (k : ℝ)) ^ 8 * (k : ℝ) ^ (-δ)) := by
        rw [← hr_eq]
        exact (by gcongr : (dCutB k : ℝ) * (A₁ * (Real.log (k : ℝ)) ^ 6 * ((dCutB k : ℝ) + 1) *
          rCut k ε) ≤ (2 * Real.log (k : ℝ)) *
            (A₁ * (Real.log (k : ℝ)) ^ 6 * (3 * Real.log (k : ℝ)) * rCut k ε)).trans_eq (by ring)
      have ht2 : (dCutB k : ℝ) * (A₂ / (Real.log (k : ℝ)) ^ 4) ≤
          2 * A₂ * (Real.log (k : ℝ)) ^ (-3 : ℤ) := by
        rw [zpow_neg, show (Real.log (k : ℝ)) ^ (3 : ℤ) = (Real.log (k : ℝ)) ^ (3 : ℕ) by rfl]
        exact (mul_le_mul_of_nonneg_right hd_le (by positivity)).trans_eq
          (by field_simp [(by linarith : Real.log (k : ℝ) ≠ 0)])
      dsimp only [S]; rw [mul_add]; linarith
  have hE₂_lim : Tendsto E₂ atTop (nhds 0) := by
    simpa only [E₂, Real.exp_zero, sub_self, Function.comp_def] using
      ((Real.continuous_exp.tendsto 0).sub_const 1).comp hS_lim
  refine ⟨E₂, hE₂_lim, ?_⟩
  filter_upwards [tendsto_log_nat.eventually_ge_atTop 1, inner_angle_small hε]
    with k hk_log hang ξ₁ ξ₂ hξ
  rw [(Finset.prod_div_distrib _ _).symm]
  refine (norm_prod_sub_one_le_exp_sum_sub_one _ _).trans ?_
  dsimp only [E₂]; gcongr
  obtain ⟨hξ₁, hξ₂⟩ := inner_coords_abs_le_rCut hξ
  have hsum_le :
      ∑ j ∈ Finset.range (dCutB k),
          ‖GLaplace (ZTerm k ξ₁ ξ₂ j) / GLaplace (XSqrt k j : ℂ) - 1‖ ≤
        ∑ _j ∈ Finset.range (dCutB k),
          (A₁ * (Real.log (k : ℝ)) ^ 6 * ((dCutB k : ℝ) + 1) * rCut k ε +
            A₂ / (Real.log (k : ℝ)) ^ 4) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_lt := Finset.mem_range.mp hj
    have hθ_bd : |ξ₁ + (j : ℝ) * ξ₂| ≤ ((dCutB k : ℝ) + 1) * rCut k ε := by
      have hj_le : (j : ℝ) ≤ dCutB k := by exact_mod_cast hj_lt.le
      calc |ξ₁ + (j : ℝ) * ξ₂| ≤ |ξ₁| + (j : ℝ) * |ξ₂| := by
            simpa [abs_mul, Nat.abs_cast] using abs_add_le ξ₁ ((j : ℝ) * ξ₂)
        _ ≤ rCut k ε + (dCutB k : ℝ) * rCut k ε := by gcongr
        _ = ((dCutB k : ℝ) + 1) * rCut k ε := by ring
    calc ‖GLaplace (ZTerm k ξ₁ ξ₂ j) / GLaplace (XSqrt k j : ℂ) - 1‖
        ≤ A₁ * (Real.log (k : ℝ)) ^ 6 * |ξ₁ + (j : ℝ) * ξ₂| + A₂ / (Real.log (k : ℝ)) ^ 4 :=
          glaplace_ZTerm_ratio_sub_one_le hC₀.le hsec' hk_log j (hang ξ₁ ξ₂ hξ j hj_lt)
      _ ≤ A₁ * (Real.log (k : ℝ)) ^ 6 * ((dCutB k : ℝ) + 1) * rCut k ε +
            A₂ / (Real.log (k : ℝ)) ^ 4 := by
          nlinarith [show 0 ≤ A₁ * (Real.log (k : ℝ)) ^ 6 by positivity]
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, S] using hsum_le

/-! ### 3. Repaired asymptotic lower bound for `innerRealProd` and inner integrand -/

private noncomputable def jZero (k : ℕ) : ℕ :=
  ⌊Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))⌋₊

private noncomputable def mThresh (k : ℕ) : ℕ :=
  ((Finset.range (dCutB k)).filter (fun j ↦ 1 ≤ XSqrt k j)).card

private noncomputable def stirlingLogTerm (i : ℕ) : ℝ :=
  if i = 0 then 0 else (i : ℝ) * (Real.log (i : ℝ) - 1)

private lemma stirlingLogTerm_zero : stirlingLogTerm 0 = 0 := by simp [stirlingLogTerm]

private lemma stirlingLogTerm_of_ne_zero {i : ℕ} (hi : i ≠ 0) :
    stirlingLogTerm i = (i : ℝ) * (Real.log (i : ℝ) - 1) :=
  ite_eq_right_iff.mpr fun h ↦ (hi h).elim

private lemma filter_antitone_eq_range (n : ℕ) {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ {i j : ℕ}, i ≤ j → P j → P i) :
    ∀ j : ℕ, j < ((Finset.range n).filter P).card ↔ j < n ∧ P j := by
  by_cases hall : ∀ j < n, P j
  · rw [Finset.filter_true_of_mem fun j hj ↦ hall j (Finset.mem_range.mp hj), Finset.card_range]
    exact fun j ↦ ⟨fun hj ↦ ⟨hj, hall j hj⟩, fun h ↦ h.1⟩
  · push Not at hall
    let m : ℕ := Nat.find hall
    have hm_spec : m < n ∧ ¬ P m := Nat.find_spec hall
    have hm_min : ∀ i < m, P i := fun i hi ↦ by
      by_contra hnot; exact Nat.find_min hall hi ⟨hi.trans hm_spec.1, hnot⟩
    have hfilt : (Finset.range n).filter P = Finset.range m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨_, hiP⟩ ↦ by by_contra hge; exact hm_spec.2 (hP (Nat.le_of_not_lt hge) hiP),
        fun hi ↦ ⟨hi.trans hm_spec.1, hm_min i hi⟩⟩
    rw [hfilt, Finset.card_range]
    exact fun j ↦ ⟨fun hj ↦ ⟨hj.trans hm_spec.1, hm_min j hj⟩,
      fun ⟨_, hjP⟩ ↦ by by_contra hge; exact hm_spec.2 (hP (Nat.le_of_not_lt hge) hjP)⟩

private lemma lt_mThresh_iff {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    j < mThresh k ↔ j < dCutB k ∧ 1 ≤ XSqrt k j := by
  classical
  exact filter_antitone_eq_range (dCutB k) (fun hij hj ↦ hj.trans (XSqrt_antitone hk hij)) j

private lemma mThresh_le_dCutB {k : ℕ} (hk : 2 ≤ k) : mThresh k ≤ dCutB k := by
  rcases Nat.eq_zero_or_pos (mThresh k) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · have h := ((lt_mThresh_iff hk (mThresh k - 1)).mp (Nat.sub_lt hpos one_pos)).1; omega

private lemma factorial_le_pow_self (j : ℕ) : j ! ≤ j ^ j := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (n + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ n) n))

private lemma t_mul_log_inv_le_exp_neg_one {t : ℝ} (ht : 0 < t) :
    t * Real.log (1 / t) ≤ Real.exp (-1) := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity : 0 < Real.exp 1 * t))
  rw [Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' ht.ne', Real.log_exp, mul_inv] at h
  have h1 : Real.log (1 / t) ≤ Real.exp (-1) / t := by
    rw [Real.log_div one_ne_zero ht.ne', Real.log_one, zero_sub, Real.exp_neg, div_eq_mul_inv]
    linarith
  simpa [mul_div_cancel₀ _ ht.ne'] using mul_le_mul_of_nonneg_left h1 ht.le

private lemma sum_range_natCast (J : ℕ) :
    ∑ j ∈ Finset.range J, (j : ℝ) = (J : ℝ) * ((J : ℝ) - 1) / 2 := by
  induction J with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

private lemma XSqrt_decay_step (k : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    XSqrt k (j + 1) ≤ (1 / 2 : ℝ) * XSqrt k j := by
  have hdiv : Real.sqrt (x2Opt k) / ((j + 1 : ℕ) : ℝ) ≤ 1 / 2 :=
    div_le_div₀ zero_le_one (Real.sqrt_le_one.mpr (x2Opt_le_one k)) zero_lt_two
      (by exact_mod_cast (by omega : 2 ≤ j + 1))
  rw [show XSqrt k (j + 1) = XSqrt k j * (Real.sqrt (x2Opt k) / ((j + 1 : ℕ) : ℝ)) by
    rw [XSqrt_eq_mul_pow, XSqrt_eq_mul_pow, pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring,
    mul_comm (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hdiv (XSqrt_nonneg k j)

private lemma XSqrt_decay_iter (k : ℕ) {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    XSqrt k (m + i) ≤ (1 / 2 : ℝ) ^ i * XSqrt k m := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← add_assoc, pow_succ']
    exact (XSqrt_decay_step k (by omega)).trans
      ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring))

private lemma tail_prod_ge_exp_neg_four {k : ℕ} (hk : 2 ≤ k) (hm1 : 1 ≤ mThresh k) :
    Real.exp (-4) ≤
      ∏ j ∈ Finset.Ico (mThresh k) (dCutB k),
        ((Real.pi : ℝ)⁻¹ * (GLaplace (XSqrt k j : ℂ)).re) := by
  have hsum_le : ∑ j ∈ Finset.Ico (mThresh k) (dCutB k), XSqrt k j ≤ 2 := by
    rcases eq_or_lt_of_le (mThresh_le_dCutB hk) with heq | hlt
    · simp [heq]
    · have hm_lt1 : XSqrt k (mThresh k) < 1 := by
        by_contra hge
        exact Nat.lt_irrefl (mThresh k) ((lt_mThresh_iff hk (mThresh k)).mpr ⟨hlt, not_lt.mp hge⟩)
      rw [Finset.sum_Ico_eq_sum_range]
      calc ∑ i ∈ Finset.range (dCutB k - mThresh k), XSqrt k (mThresh k + i)
          ≤ ∑ i ∈ Finset.range (dCutB k - mThresh k), (1 / 2 : ℝ) ^ i := by
            refine Finset.sum_le_sum fun i _ ↦ (XSqrt_decay_iter k hm1 i).trans ?_
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) i]
        _ = 2 * (1 - (1 / 2 : ℝ) ^ (dCutB k - mThresh k)) := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]; ring
        _ ≤ 2 := by
            linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (dCutB k - mThresh k) by positivity]
  have hprod_ge :
      ∏ j ∈ Finset.Ico (mThresh k) (dCutB k), Real.exp (-2 * XSqrt k j) ≤
        ∏ j ∈ Finset.Ico (mThresh k) (dCutB k),
          ((Real.pi : ℝ)⁻¹ * (GLaplace (XSqrt k j : ℂ)).re) :=
    Finset.prod_le_prod₀ (fun j _ ↦ (Real.exp_pos _).le) fun j _ ↦ by
      have h := mul_le_mul_of_nonneg_left (GLaplace_ofReal_ge_pi_exp_neg_two_mul (XSqrt k j))
        (inv_nonneg.mpr Real.pi_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul] at h
  have h1 : Real.exp (-4) ≤
      Real.exp (-2 * ∑ j ∈ Finset.Ico (mThresh k) (dCutB k), XSqrt k j) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Finset.mul_sum, Real.exp_sum] at h1; exact h1.trans hprod_ge

private lemma head_term_ge_exp {k : ℕ} (hk : 2 ≤ k) {j : ℕ} (hj : j < mThresh k) :
    Real.exp (Real.log (laplaceConst / Real.pi) +
        (1 / 2 : ℝ) * (stirlingLogTerm j - Real.log (k : ℝ))) ≤
      (Real.pi : ℝ)⁻¹ * (GLaplace (XSqrt k j : ℂ)).re := by
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk
  have hc₀_pos := laplaceConst_pos
  have hjX : 1 ≤ XSqrt k j := ((lt_mThresh_iff hk j).mp hj).2
  have hGX : laplaceConst * (XSqrt k j) ^ (-(1 / 2 : ℝ)) ≤ (GLaplace (XSqrt k j : ℂ)).re := by
    simpa [laplaceConst] using GLaplace_ofReal_ge hjX
  have hrpow_ge : ((k : ℝ) / (j ! : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ (XSqrt k j) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le one_pos hjX) (XSqrt_le_div_factorial hk1 j)
      (by norm_num)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hfac_ge : Real.exp (stirlingLogTerm j) ≤ (j ! : ℝ) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · simp [stirlingLogTerm_zero]
    · have hsq_ge1 : 1 ≤ Real.sqrt (2 * Real.pi * j) := by
        rw [Real.one_le_sqrt]
        nlinarith [Real.two_le_pi, (by exact_mod_cast hj_pos : (1 : ℝ) ≤ j)]
      have hexp_a : Real.exp (stirlingLogTerm j) = ((j : ℝ) / Real.exp 1) ^ j := by
        rw [stirlingLogTerm_of_ne_zero hj_pos.ne',
          show (j : ℝ) * (Real.log (j : ℝ) - 1) = (j : ℝ) * Real.log ((j : ℝ) / Real.exp 1) by
            rw [Real.log_div (Nat.cast_ne_zero.mpr hj_pos.ne') (Real.exp_pos 1).ne',
              Real.log_exp],
          Real.exp_nat_mul, Real.exp_log (div_pos (Nat.cast_pos.mpr hj_pos) (Real.exp_pos 1))]
      rw [hexp_a]
      exact (le_mul_of_one_le_left (by positivity) hsq_ge1).trans (stirling_factorial_lower j)
  have hdiv_ge : Real.exp ((1 / 2 : ℝ) * (stirlingLogTerm j - Real.log (k : ℝ))) ≤
      ((k : ℝ) / (j ! : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    have hle : Real.exp (stirlingLogTerm j - Real.log (k : ℝ)) ≤ (j ! : ℝ) / (k : ℝ) := by
      rw [Real.exp_sub, Real.exp_log hk_pos]; exact div_le_div_of_nonneg_right hfac_ge hk_pos.le
    have hpow := Real.rpow_le_rpow (Real.exp_pos _).le hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.exp_mul, mul_comm _ (1 / 2 : ℝ)] at hpow
    rwa [← inv_div (k : ℝ) (j ! : ℝ), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity)] at hpow
  rw [Real.exp_add, Real.exp_log (div_pos hc₀_pos Real.pi_pos)]
  have h1 := mul_le_mul_of_nonneg_left (hdiv_ge.trans hrpow_ge) (div_pos hc₀_pos Real.pi_pos).le
  have h2 := mul_le_mul_of_nonneg_left hGX (inv_nonneg.mpr Real.pi_pos.le)
  linarith [show (laplaceConst / Real.pi) * (XSqrt k j) ^ (-(1 / 2 : ℝ)) =
    (Real.pi : ℝ)⁻¹ * (laplaceConst * (XSqrt k j) ^ (-(1 / 2 : ℝ))) by ring]

private lemma tendsto_jZero_atTop : Tendsto jZero atTop atTop := by
  have hratio : Tendsto (fun k : ℕ ↦ Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ))
      atTop (nhds 0) := tendsto_log_div_self_atTop.comp tendsto_log_nat
  have hdiv : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))
      atTop atTop := by
    refine tendsto_atTop.mpr fun M ↦ ?_
    let δ : ℝ := (max M 1)⁻¹
    filter_upwards [tendsto_log_nat.eventually_gt_atTop 1, tendsto_ll_nat.eventually_gt_atTop 0,
      (tendsto_order.mp hratio).2 δ (by positivity)] with k hk_log hk_ll hk_lt
    have hinv := inv_strictAnti₀ (div_pos hk_ll (by linarith)) hk_lt
    rw [inv_div] at hinv
    exact (le_trans (le_max_left M 1) (by dsimp [δ]; rw [inv_inv])).trans hinv.le
  exact tendsto_nat_floor_atTop.comp hdiv

private lemma jZero_lt_mThresh_eventually :
    ∀ᶠ k : ℕ in atTop, 3 ≤ jZero k ∧ jZero k < mThresh k := by
  have h_log_div_k : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ)) atTop (nhds 0) :=
    tendsto_log_div_self_atTop.comp tendsto_natCast_atTop_atTop
  have h_exp_prod :
      Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) * Real.log (Real.log (Real.log (k : ℝ))) /
        Real.log (Real.log (k : ℝ))) atTop atTop := by
    have hL_LL : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))
        atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.comp tendsto_jZero_atTop)
      filter_upwards [tendsto_log_nat.eventually_gt_atTop 1, tendsto_ll_nat.eventually_gt_atTop 1]
        with k h1 h2
      exact Nat.floor_le (div_nonneg (by linarith) (by linarith))
    simpa only [mul_div_right_comm] using hL_LL.atTop_mul_atTop₀ tendsto_lll_nat
  filter_upwards [eventually_ge_atTop 3, tendsto_jZero_atTop.eventually_ge_atTop 3,
    tendsto_log_nat.eventually_gt_atTop 1, tendsto_ll_nat.eventually_gt_atTop 1,
    tendsto_lll_nat.eventually_ge_atTop 0,
    (tendsto_order.mp h_log_div_k).2 (1 / 2 : ℝ) (by norm_num),
    h_exp_prod.eventually_ge_atTop 3]
    with k hk3 hj3 hlog_gt1 hll_gt1 hlll_nn hL_div_k hprod_ge3
  refine ⟨hj3, (lt_mThresh_iff (by omega) (jZero k)).mpr ⟨?_, ?_⟩⟩
  · have hfl_d : 2 * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) - 1 < (dCutB k : ℝ) := by
      rw [dCutB_def]; exact Nat.sub_one_lt_floor _
    have hj_le : (jZero k : ℝ) ≤ Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) :=
      Nat.floor_le (div_nonneg (by linarith) (by linarith))
    have hge3 : (3 : ℝ) ≤ Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) :=
      le_trans (by exact_mod_cast hj3) hj_le
    exact_mod_cast (by linarith [show 2 * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) =
      2 * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) by ring] :
        (jZero k : ℝ) < (dCutB k : ℝ))
  · let L := Real.log (k : ℝ); let LL := Real.log L; let LLL := Real.log LL; let j := jZero k
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hj_le : (j : ℝ) ≤ L / LL := Nat.floor_le (div_nonneg (by linarith) (by linarith))
    have hj_ge1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    have hj_pos : (0 : ℝ) < j := by linarith
    have hj_le_half_k : (j : ℝ) ≤ (k : ℝ) / 2 := by
      have hL_le : L ≤ (k : ℝ) / 2 := by nlinarith [((div_lt_iff₀ hk_pos).mp hL_div_k).le]
      exact hj_le.trans ((div_le_self (by linarith) hll_gt1.le).trans hL_le)
    have hx1_ge : (k : ℝ) * Real.exp (-1) ≤ Real.sqrt (x1Opt k) := by
      rw [sqrt_x1Opt hk1]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        rw [neg_div]; linarith [(div_le_one hk_pos).mpr (by linarith : (k : ℝ) - 1 ≤ k)]))
        hk_pos.le
    have hx2_ge : (1 / 2 : ℝ) ≤ Real.sqrt (x2Opt k) ^ j := by
      rw [sqrt_x2Opt hk1]
      have hq_eq : ((k : ℝ) - 1) / k = 1 + (-(k : ℝ)⁻¹) := by field_simp [hk_pos.ne']; ring
      have hbern := one_add_mul_le_pow
        (by linarith [inv_anti₀ one_pos (by exact_mod_cast hk1 : (1 : ℝ) ≤ k)] :
          (-2 : ℝ) ≤ -(k : ℝ)⁻¹) j
      rw [← hq_eq] at hbern
      have hdiv : (j : ℝ) / (k : ℝ) ≤ 1 / 2 := (div_le_iff₀ hk_pos).mpr (by linarith)
      linarith [show (j : ℝ) * (-(k : ℝ)⁻¹) = -((j : ℝ) / (k : ℝ)) by ring]
    have hfac_le : (j ! : ℝ) ≤ (k : ℝ) * Real.exp (-(L * LLL / LL)) := by
      have h1 : (j ! : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast factorial_le_pow_self j
      have hpow_eq : (j : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log (j : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log hj_pos]
      have hlog_j_le : Real.log (j : ℝ) ≤ LL - LLL := by
        have hle := Real.log_le_log hj_pos hj_le
        rwa [Real.log_div (by linarith : L ≠ 0) (by linarith : LL ≠ 0)] at hle
      have hmul_le : (j : ℝ) * Real.log (j : ℝ) ≤ (L / LL) * (LL - LLL) :=
        mul_le_mul hj_le hlog_j_le (Real.log_nonneg hj_ge1)
          (div_nonneg (by linarith) (by linarith))
      have hexp_eq : Real.exp ((L / LL) * (LL - LLL)) = (k : ℝ) * Real.exp (-(L * LLL / LL)) := by
        rw [show (L / LL) * (LL - LLL) = L + -(L * LLL / LL) by
          field_simp [(by linarith : LL ≠ 0)]; ring, Real.exp_add, Real.exp_log hk_pos]
      exact h1.trans (hpow_eq.symm ▸ hexp_eq ▸ Real.exp_le_exp.mpr hmul_le)
    have hdiv_ge : ((k : ℝ) * Real.exp (-1) * (1 / 2)) / ((k : ℝ) * Real.exp (-(L * LLL / LL))) ≤
        XSqrt k j := by
      rw [XSqrt_eq_mul_pow]
      exact div_le_div₀ (by positivity)
        (mul_le_mul hx1_ge hx2_ge (by norm_num) (Real.sqrt_nonneg _)) (by positivity) hfac_le
    have hsimp : ((k : ℝ) * Real.exp (-1) * (1 / 2)) / ((k : ℝ) * Real.exp (-(L * LLL / LL))) =
        Real.exp (L * LLL / LL - 1) / 2 := by
      rw [Real.exp_neg, Real.exp_sub, Real.exp_neg]; field_simp [hk_pos.ne']
    have hexp_ge2 : (2 : ℝ) ≤ Real.exp (L * LLL / LL - 1) :=
      (by linarith : (2 : ℝ) ≤ L * LLL / LL - 1 + 1).trans (Real.add_one_le_exp _)
    linarith [hsimp ▸ hdiv_ge]

private lemma mThresh_upper_eventually :
    ∀ᶠ k : ℕ in atTop,
      (mThresh k : ℝ) ≤
        Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) +
          3 * Real.log (k : ℝ) * Real.log (Real.log (Real.log (k : ℝ))) /
            (Real.log (Real.log (k : ℝ))) ^ 2 + 2 := by
  have h_lll_ll : Tendsto (fun k : ℕ ↦ Real.log (Real.log (Real.log (k : ℝ))) /
      Real.log (Real.log (k : ℝ))) atTop (nhds 0) :=
    tendsto_log_div_self_atTop.comp tendsto_ll_nat
  filter_upwards [eventually_ge_atTop 3, jZero_lt_mThresh_eventually,
    tendsto_log_nat.eventually_ge_atTop 10, tendsto_ll_nat.eventually_ge_atTop 12,
    tendsto_lll_nat.eventually_ge_atTop 2,
    (tendsto_order.mp h_lll_ll).2 (1 / 4 : ℝ) (by norm_num)]
    with k hk3 ⟨hj3, hjm⟩ hL10 hLL12 hLLL2 hu_lt
  have hk2 : 2 ≤ k := by omega
  let m : ℕ := mThresh k - 1
  have hm1 : 1 ≤ m := by omega
  have hm_eq : (mThresh k : ℝ) = (m : ℝ) + 1 := by
    exact_mod_cast (by omega : mThresh k = m + 1)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hfac_le_k : (m ! : ℝ) ≤ (k : ℝ) :=
    (one_le_div (by positivity)).mp
      ((((lt_mThresh_iff hk2 m).mp (by omega)).2).trans (XSqrt_le_div_factorial (by omega) m))
  have hst_ge : ((m : ℝ) / Real.exp 1) ^ m ≤ (m ! : ℝ) := by
    have hsq1 : 1 ≤ Real.sqrt (2 * Real.pi * m) := by
      rw [Real.one_le_sqrt]; nlinarith [Real.two_le_pi, (by exact_mod_cast hm1 : (1 : ℝ) ≤ m)]
    exact (le_mul_of_one_le_left (by positivity) hsq1).trans (stirling_factorial_lower m)
  have hm_log_le : (m : ℝ) * (Real.log (m : ℝ) - 1) ≤ Real.log (k : ℝ) := by
    have hlog := Real.log_le_log (pow_pos (div_pos hm_pos (Real.exp_pos 1)) m)
      (hst_ge.trans hfac_le_k)
    rwa [Real.log_pow, Real.log_div hm_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
  let L := Real.log (k : ℝ); let LL := Real.log L; let LLL := Real.log LL
  let x₀ : ℝ := L / LL + 3 * L * LLL / LL ^ 2
  have hx₀_ge : L / LL ≤ x₀ := le_add_of_nonneg_right (by positivity)
  have hlog_x₀ : LL - LLL ≤ Real.log x₀ := by
    have h := Real.log_le_log (div_pos (by linarith) (by linarith)) hx₀_ge
    rwa [Real.log_div (by linarith : L ≠ 0) (by linarith : LL ≠ 0)] at h
  have hLLL_le : LLL ≤ (1 / 4 : ℝ) * LL := ((div_lt_iff₀ (by linarith)).mp hu_lt).le
  have hx₀_gt_L : L < x₀ * (Real.log x₀ - 1) := by
    let u : ℝ := LLL / LL
    have hx₀_eq : x₀ = (L / LL) * (1 + 3 * u) := by
      dsimp only [x₀, u]; field_simp [(by linarith : LL ≠ 0)]
    have hdiff_ge : LL * (1 - u - 1 / LL) ≤ Real.log x₀ - 1 := by
      rw [show LL * (1 - u - 1 / LL) = LL - LLL - 1 by
        dsimp only [u]; field_simp [(by linarith : LL ≠ 0)]]
      linarith
    have hmul_eq : (L / LL) * (1 + 3 * u) * (LL * (1 - u - 1 / LL)) =
        L * (1 + (2 * u - 3 * u ^ 2 - 1 / LL - 3 * u / LL)) := by
      field_simp [(by linarith : LL ≠ 0)]; ring
    have hpos_err : 0 < 2 * u - 3 * u ^ 2 - 1 / LL - 3 * u / LL := by
      have hu_pos : 0 < u := div_pos (by linarith) (by linarith)
      have h1 : 3 * u ^ 2 ≤ (3 / 4 : ℝ) * u := by nlinarith [hu_lt.le]
      have h2 : 1 / LL ≤ (1 / 2 : ℝ) * u := by
        rw [show (1 / 2 : ℝ) * u = (LLL / 2) / LL by dsimp only [u]; ring]
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      have h3 : 3 * u / LL ≤ (1 / 4 : ℝ) * u := by
        have hdiv : 3 / LL ≤ 1 / 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
        nlinarith [show 3 * u / LL = (3 / LL) * u by ring]
      linarith
    calc L < L * (1 + (2 * u - 3 * u ^ 2 - 1 / LL - 3 * u / LL)) := by nlinarith
      _ = (L / LL) * (1 + 3 * u) * (LL * (1 - u - 1 / LL)) := hmul_eq.symm
      _ ≤ (L / LL) * (1 + 3 * u) * (Real.log x₀ - 1) :=
          mul_le_mul_of_nonneg_left hdiff_ge (by positivity)
      _ = x₀ * (Real.log x₀ - 1) := by rw [hx₀_eq]
  have hm_lt_x₀ : (m : ℝ) < x₀ := by
    by_contra! hle
    have hx₀_pos : 0 < x₀ := lt_of_lt_of_le (div_pos (by linarith) (by linarith)) hx₀_ge
    have hlog_mono : Real.log x₀ - 1 ≤ Real.log (m : ℝ) - 1 := by
      linarith [Real.log_le_log hx₀_pos hle]
    nlinarith [mul_le_mul hle hlog_mono (by linarith) hm_pos.le]
  linarith

private lemma sum_stirlingLogTerm_ico_nonneg (J M : ℕ) (hJ : 3 ≤ J) :
    0 ≤ ∑ j ∈ Finset.Ico J M, stirlingLogTerm j := by
  refine Finset.sum_nonneg fun j hj ↦ ?_
  have hj3 : 3 ≤ j := le_trans hJ (Finset.mem_Ico.mp hj).1
  have hlog1 : 1 ≤ Real.log (j : ℝ) := by
    simpa [Real.log_exp] using (Real.log_lt_log (Real.exp_pos 1)
      (lt_of_lt_of_le Real.exp_one_lt_three (by exact_mod_cast hj3 : (3 : ℝ) ≤ j))).le
  rw [stirlingLogTerm_of_ne_zero (by omega)]
  exact mul_nonneg (Nat.cast_nonneg j) (by linarith)

private lemma sum_stirlingLogTerm_range_eq {J : ℕ} (hJ : 1 ≤ J) :
    ∑ j ∈ Finset.range J, stirlingLogTerm j =
      ((J : ℝ) * ((J : ℝ) - 1) / 2) * Real.log (J : ℝ) -
        ∑ j ∈ Finset.Ico 1 J, (j : ℝ) * Real.log ((J : ℝ) / (j : ℝ)) -
        ∑ j ∈ Finset.range J, (j : ℝ) := by
  have hJ_ne : (J : ℝ) ≠ 0 := by exact_mod_cast (by omega : J ≠ 0)
  have hr1 : ∑ j ∈ Finset.range J, stirlingLogTerm j =
      ∑ j ∈ Finset.Ico 1 J, stirlingLogTerm j := by
    rw [← Finset.sum_range_add_sum_Ico stirlingLogTerm hJ, Finset.sum_range_one,
      stirlingLogTerm_zero, zero_add]
  have hr2 : ∑ j ∈ Finset.range J, (j : ℝ) = ∑ j ∈ Finset.Ico 1 J, (j : ℝ) := by
    rw [← Finset.sum_range_add_sum_Ico (fun j : ℕ ↦ (j : ℝ)) hJ, Finset.sum_range_one]; simp
  have hcongr : ∑ j ∈ Finset.Ico 1 J, stirlingLogTerm j =
      ∑ j ∈ Finset.Ico 1 J,
        ((j : ℝ) * Real.log (J : ℝ) - (j : ℝ) * Real.log ((J : ℝ) / (j : ℝ)) - (j : ℝ)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      rw [stirlingLogTerm_of_ne_zero (by omega),
        Real.log_div hJ_ne (by exact_mod_cast (by omega : j ≠ 0))]; ring
  rw [hr1, hcongr, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hr2,
    sum_range_natCast]

private lemma sum_Ico_mul_log_div_le_sq {J : ℕ} (hJ : 1 ≤ J) :
    ∑ j ∈ Finset.Ico 1 J, (j : ℝ) * Real.log ((J : ℝ) / (j : ℝ)) ≤ (J : ℝ) ^ 2 := by
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hterm : ∀ j ∈ Finset.Ico 1 J, (j : ℝ) * Real.log ((J : ℝ) / (j : ℝ)) ≤ (J : ℝ) := by
    intro j hj
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Ico.mp hj).1
    have ht := (t_mul_log_inv_le_exp_neg_one (div_pos hj_pos hJ_pos)).trans
      (Real.exp_le_one_iff.mpr (by norm_num))
    rw [show (j : ℝ) * Real.log ((J : ℝ) / (j : ℝ)) =
        (J : ℝ) * (((j : ℝ) / (J : ℝ)) * Real.log (1 / ((j : ℝ) / (J : ℝ)))) by
      rw [one_div_div]; field_simp [hJ_pos.ne']]
    exact (mul_le_mul_of_nonneg_left ht hJ_pos.le).trans_eq (mul_one _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  nlinarith [hJ_pos, (by exact_mod_cast Nat.sub_le J 1 : ((J - 1 : ℕ) : ℝ) ≤ (J : ℝ))]

private lemma main_log_term_lower {L LL LLL : ℝ} {J : ℕ} (hL : 0 < L) (hLL : 0 < LL)
    (hLLL_log2 : Real.log 2 ≤ LLL) (h_lll_le : LLL ≤ (1 / 4 : ℝ) * LL)
    (hL_le_W : L ≤ L ^ 2 * LLL / LL ^ 2) (hJ_ge4 : 4 ≤ (J : ℝ))
    (hJ_gt : L / LL - 1 < (J : ℝ)) (hJ_le : (J : ℝ) ≤ L / LL)
    (hLL_eq : LL = Real.log L) (hLLL_eq : LLL = Real.log LL) :
    (1 / 4 : ℝ) * (L ^ 2 / LL) - (5 / 4 : ℝ) * (L ^ 2 * LLL / LL ^ 2) ≤
      (1 / 2 : ℝ) * (((J : ℝ) * ((J : ℝ) - 1) / 2) * Real.log (J : ℝ)) := by
  let W : ℝ := L ^ 2 * LLL / LL ^ 2
  have hL_LL_ge4 : 4 ≤ L / LL := hJ_ge4.trans hJ_le
  have hlog_J_ge : LL - 2 * LLL ≤ Real.log (J : ℝ) := by
    have h := Real.log_le_log (by positivity : 0 < (1 / 2 : ℝ) * (L / LL))
      (by linarith : (1 / 2 : ℝ) * (L / LL) ≤ (J : ℝ))
    rw [Real.log_mul (by norm_num) (div_pos hL hLL).ne', Real.log_div hL.ne' hLL.ne',
      show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv],
      ← hLL_eq, ← hLLL_eq] at h
    linarith
  have hJJ_ge : (L / LL) ^ 2 - 3 * (L / LL) ≤ (J : ℝ) * ((J : ℝ) - 1) := by
    nlinarith [mul_le_mul hJ_gt.le (by linarith : L / LL - 2 ≤ (J : ℝ) - 1)
      (by linarith : 0 ≤ L / LL - 2) (by linarith)]
  have hmul := mul_le_mul hJJ_ge hlog_J_ge (by linarith : 0 ≤ LL - 2 * LLL) (by nlinarith)
  have hrem_nn : 0 ≤ 6 * (L * LLL / LL) := by
    have hLLL_nn : 0 ≤ LLL := le_trans (Real.log_nonneg (by norm_num)) hLLL_log2; positivity
  have hid : ((L / LL) ^ 2 - 3 * (L / LL)) * (LL - 2 * LLL) =
      L ^ 2 / LL - 2 * W - 3 * L + 6 * (L * LLL / LL) := by
    dsimp only [W]; field_simp [hLL.ne']; ring
  dsimp only [W] at *
  linarith [show (1 / 2 : ℝ) * (((J : ℝ) * ((J : ℝ) - 1) / 2) * Real.log (J : ℝ)) =
    (1 / 4 : ℝ) * ((J : ℝ) * ((J : ℝ) - 1) * Real.log (J : ℝ)) by ring]

private lemma innerRealProd_ge_head_tail {k : ℕ} (hk : 2 ≤ k) (hm1 : 1 ≤ mThresh k) :
    Real.exp ((mThresh k : ℝ) * Real.log (laplaceConst / Real.pi) -
        (mThresh k : ℝ) * Real.log (k : ℝ) / 2 +
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range (mThresh k), stirlingLogTerm j - 4) ≤
      innerRealProd k := by
  have hhead_prod :
      Real.exp ((mThresh k : ℝ) * Real.log (laplaceConst / Real.pi) -
          (mThresh k : ℝ) * Real.log (k : ℝ) / 2 +
          (1 / 2 : ℝ) * ∑ j ∈ Finset.range (mThresh k), stirlingLogTerm j) ≤
        ∏ j ∈ Finset.range (mThresh k), ((Real.pi : ℝ)⁻¹ * (GLaplace (XSqrt k j : ℂ)).re) := by
    have hsum_eq :
        ∑ j ∈ Finset.range (mThresh k),
            (Real.log (laplaceConst / Real.pi) +
              (1 / 2 : ℝ) * (stirlingLogTerm j - Real.log (k : ℝ))) =
          (mThresh k : ℝ) * Real.log (laplaceConst / Real.pi) -
            (mThresh k : ℝ) * Real.log (k : ℝ) / 2 +
            (1 / 2 : ℝ) * ∑ j ∈ Finset.range (mThresh k), stirlingLogTerm j := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      ring
    rw [← hsum_eq, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun j _ ↦ (Real.exp_pos _).le) fun j hj ↦
      head_term_ge_exp hk (Finset.mem_range.mp hj)
  have hsplit_inner : innerRealProd k =
      (∏ j ∈ Finset.range (mThresh k), ((Real.pi : ℝ)⁻¹ * (GLaplace (XSqrt k j : ℂ)).re)) *
        ∏ j ∈ Finset.Ico (mThresh k) (dCutB k),
          ((Real.pi : ℝ)⁻¹ * (GLaplace (XSqrt k j : ℂ)).re) := by
    rw [innerRealProd_def, ← Finset.prod_range_mul_prod_Ico _ (mThresh_le_dCutB hk)]
  have hprod_nn1 : 0 ≤ ∏ j ∈ Finset.range (mThresh k),
      ((Real.pi : ℝ)⁻¹ * (GLaplace (XSqrt k j : ℂ)).re) :=
    Finset.prod_nonneg fun j _ ↦
      mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (GLaplace_ofReal_pos (XSqrt k j)).le
  rw [hsplit_inner, sub_eq_add_neg, Real.exp_add]
  exact mul_le_mul hhead_prod (tail_prod_ge_exp_neg_four hk hm1) (Real.exp_pos _).le hprod_nn1

/-- Repaired asymptotic lower bound on `innerRealProd k`. -/
theorem innerRealProd_ge_of_eventually :
    ∃ C > 0, ∀ᶠ k : ℕ in atTop,
      Real.exp (-(Real.log (k : ℝ)) ^ 2 / (4 * Real.log (Real.log (k : ℝ))) -
          C * (Real.log (k : ℝ)) ^ 2 * Real.log (Real.log (Real.log (k : ℝ))) /
            (Real.log (Real.log (k : ℝ))) ^ 2) ≤
        innerRealProd k := by
  let B_log : ℝ := |Real.log (laplaceConst / Real.pi)|
  let C : ℝ := 9 + 6 * B_log
  refine ⟨C, by positivity, ?_⟩
  have h_ll2_div_L :
      Tendsto (fun k : ℕ ↦ (Real.log (Real.log (k : ℝ))) ^ 2 / Real.log (k : ℝ))
        atTop (nhds 0) := by
    have hsq : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (1 / 2 : ℝ)) ^ 2) atTop (nhds 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0)] using
        ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).pow 2
    refine (hsq.comp tendsto_log_nat).congr' ?_
    filter_upwards [tendsto_log_nat.eventually_gt_atTop 0] with k hk
    dsimp only [Function.comp_def]
    rw [div_pow, ← Real.rpow_natCast (Real.log (k : ℝ) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul hk.le, show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have h_lll_ll : Tendsto (fun k : ℕ ↦ Real.log (Real.log (Real.log (k : ℝ))) /
      Real.log (Real.log (k : ℝ))) atTop (nhds 0) :=
    tendsto_log_div_self_atTop.comp tendsto_ll_nat
  filter_upwards [eventually_ge_atTop 3, tendsto_jZero_atTop.eventually_ge_atTop 4,
    jZero_lt_mThresh_eventually, mThresh_upper_eventually,
    tendsto_log_nat.eventually_ge_atTop 10, tendsto_ll_nat.eventually_ge_atTop 12,
    tendsto_lll_nat.eventually_ge_atTop 2, tendsto_lll_nat.eventually_ge_atTop (Real.log 2),
    (tendsto_order.mp h_ll2_div_L).2 1 one_pos,
    (tendsto_order.mp h_lll_ll).2 (1 / 4 : ℝ) (by norm_num)]
    with k hk3 hj4 ⟨hj3, hjm⟩ hm_up hL10 hLL12 hLLL2 hLLL_log2 hll2_L hu_lt
  have hk2 : 2 ≤ k := by omega
  let L := Real.log (k : ℝ); let LL := Real.log L; let LLL := Real.log LL
  let J := jZero k; let M := mThresh k; let W := L ^ 2 * LLL / LL ^ 2
  have ⟨hL_pos, hLL_pos, hLLL_pos⟩ : 0 < L ∧ 0 < LL ∧ 0 < LLL :=
    ⟨by linarith, by linarith, by linarith⟩
  have hcomb := innerRealProd_ge_head_tail hk2 (by omega : 1 ≤ M)
  have ha_split : ∑ j ∈ Finset.range J, stirlingLogTerm j ≤
      ∑ j ∈ Finset.range M, stirlingLogTerm j := by
    rw [← Finset.sum_range_add_sum_Ico stirlingLogTerm hjm.le]
    exact le_add_of_nonneg_right (sum_stirlingLogTerm_ico_nonneg J M hj3)
  have hJ_le_L_LL : (J : ℝ) ≤ L / LL := Nat.floor_le (div_nonneg hL_pos.le hLL_pos.le)
  have hL_LL_sq_le_W : (L / LL) ^ 2 ≤ W := by
    rw [div_pow]; dsimp only [W]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg L) (by linarith))
      (sq_nonneg LL)
  have hL_le_W : L ≤ W := by
    have hL2 : L ≤ L ^ 2 / LL ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hLL_pos)]
      nlinarith [mul_le_mul_of_nonneg_left ((div_le_one hL_pos).mp hll2_L.le) hL_pos.le]
    exact hL2.trans ((div_pow L LL 2).symm ▸ hL_LL_sq_le_W)
  have h1_le_W : 1 ≤ W := by linarith
  have hJ_sq_le_W : (J : ℝ) ^ 2 ≤ W :=
    (pow_le_pow_left₀ (Nat.cast_nonneg J) hJ_le_L_LL 2).trans hL_LL_sq_le_W
  have hJ_sum_le : ∑ j ∈ Finset.range J, (j : ℝ) ≤ W := by
    rw [sum_range_natCast]; nlinarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  have hJ_log_div_le : ∑ j ∈ Finset.Ico 1 J, (j : ℝ) * Real.log ((J : ℝ) / (j : ℝ)) ≤ W :=
    (sum_Ico_mul_log_div_le_sq (by omega : 1 ≤ J)).trans hJ_sq_le_W
  have hmain_term_ge :
      (1 / 4 : ℝ) * (L ^ 2 / LL) - (5 / 4 : ℝ) * W ≤
        (1 / 2 : ℝ) * (((J : ℝ) * ((J : ℝ) - 1) / 2) * Real.log (J : ℝ)) :=
    main_log_term_lower hL_pos hLL_pos hLLL_log2 ((div_lt_iff₀ hLL_pos).mp hu_lt).le
      hL_le_W (by exact_mod_cast hj4) (Nat.sub_one_lt_floor _) hJ_le_L_LL rfl rfl
  have hhalf_a : (1 / 4 : ℝ) * (L ^ 2 / LL) - (9 / 4 : ℝ) * W ≤
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range M, stirlingLogTerm j := by
    have ha_range := sum_stirlingLogTerm_range_eq (by omega : 1 ≤ J)
    have hJ_half : (1 / 4 : ℝ) * (L ^ 2 / LL) - (9 / 4 : ℝ) * W ≤
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range J, stirlingLogTerm j := by rw [ha_range]; linarith
    exact hJ_half.trans (by gcongr)
  have hM_le_6W : (M : ℝ) ≤ 6 * W := by
    have h1 : L / LL ≤ W := (div_le_self hL_pos.le (by linarith)).trans hL_le_W
    have h2 : L * LLL / LL ^ 2 ≤ W := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by nlinarith) hLLL_pos.le) (sq_nonneg LL)
    linarith [hm_up, show 3 * L * LLL / LL ^ 2 = 3 * (L * LLL / LL ^ 2) by ring]
  have hML_ge : -(1 / 2 : ℝ) * (L ^ 2 / LL) - (5 / 2 : ℝ) * W ≤ -(M : ℝ) * L / 2 := by
    have hM_mul : (M : ℝ) * L / 2 ≤ (1 / 2 : ℝ) * (L ^ 2 / LL) + (3 / 2 : ℝ) * W + L := by
      calc (M : ℝ) * L / 2 ≤ (L / LL + 3 * L * LLL / LL ^ 2 + 2) * L / 2 := by gcongr
        _ = (1 / 2 : ℝ) * (L ^ 2 / LL) + (3 / 2 : ℝ) * W + L := by dsimp only [W]; ring
    linarith [show -(M : ℝ) * L / 2 = -((M : ℝ) * L / 2) by ring]
  have hlogc_ge : -(6 * B_log) * W ≤ (M : ℝ) * Real.log (laplaceConst / Real.pi) :=
    (by nlinarith [abs_nonneg (Real.log (laplaceConst / Real.pi))] :
      -(6 * B_log) * W ≤ (M : ℝ) * (-B_log)).trans
        (mul_le_mul_of_nonneg_left (neg_abs_le _) (Nat.cast_nonneg M))
  refine (Real.exp_le_exp.mpr ?_).trans hcomb
  rw [show -(Real.log (k : ℝ)) ^ 2 / (4 * Real.log (Real.log (k : ℝ))) -
      C * (Real.log (k : ℝ)) ^ 2 * Real.log (Real.log (Real.log (k : ℝ))) /
        (Real.log (Real.log (k : ℝ))) ^ 2 = -(1 / 4 : ℝ) * (L ^ 2 / LL) - C * W by
    dsimp only [W, L, LL, LLL]; ring]
  dsimp only [C]; linarith

/-- Combined inner-disk integrand multiplicative error `innerErr k ξ₁ ξ₂`. -/
noncomputable def innerErr (k : ℕ) (ξ₁ ξ₂ : ℝ) : ℂ :=
  Complex.exp (prefactorErr k ξ₁ ξ₂) *
      ((∏ j ∈ Finset.range (dCutB k), GLaplace (ZTerm k ξ₁ ξ₂ j)) /
        (∏ j ∈ Finset.range (dCutB k), GLaplace (XSqrt k j : ℂ))) - 1

/-- Definitional formula for `innerErr`. -/
theorem innerErr_def (k : ℕ) (ξ₁ ξ₂ : ℝ) :
    innerErr k ξ₁ ξ₂ =
      Complex.exp (prefactorErr k ξ₁ ξ₂) *
          ((∏ j ∈ Finset.range (dCutB k), GLaplace (ZTerm k ξ₁ ξ₂ j)) /
            (∏ j ∈ Finset.range (dCutB k), GLaplace (XSqrt k j : ℂ))) - 1 := by
  rfl

/-- Evaluation of `innerErr` at `k = 0`. -/
@[simp]
theorem innerErr_zero (ξ₁ ξ₂ : ℝ) : innerErr 0 ξ₁ ξ₂ = 0 := by
  simp [innerErr_def, prefactorErr_def, quadFormB_def]

private lemma GLaplace_eq_pi_exp_mul_H (z : ℂ) :
    GLaplace z = (Real.pi : ℂ) * Complex.exp (-2 * z) * H (z ^ 2) := by
  have h := besselI_zero_two_mul_eq_div_pi_mul_GLaplace z
  rw [← H_sq_eq_besselI_zero] at h
  rw [h, show (Real.pi : ℂ) * Complex.exp (-2 * z) *
      ((Real.pi : ℂ)⁻¹ * Complex.exp (2 * z) * GLaplace z) =
      ((Real.pi : ℂ) * (Real.pi : ℂ)⁻¹) * Complex.exp (-2 * z + 2 * z) * GLaplace z by
    rw [Complex.exp_add]; ring,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
    show (-2 * z + 2 * z : ℂ) = 0 by ring, Complex.exp_zero, one_mul, one_mul]

private lemma continuous_GLaplace : Continuous GLaplace := by
  rw [show GLaplace = fun z : ℂ ↦ (Real.pi : ℂ) * Complex.exp (-2 * z) * H (z ^ 2) from
    funext GLaplace_eq_pi_exp_mul_H]
  have hH := continuous_H; fun_prop

private lemma continuous_ZTerm (k j : ℕ) : Continuous (fun p : ℝ × ℝ ↦ ZTerm k p.1 p.2 j) := by
  simp_rw [ZTerm_def]; fun_prop

/-- Continuity of `(ξ₁, ξ₂) ↦ innerErr k ξ₁ ξ₂` on `ℝ × ℝ`. -/
theorem innerErr_continuous (k : ℕ) : Continuous (fun p : ℝ × ℝ ↦ innerErr k p.1 p.2) := by
  simp_rw [innerErr_def, prefactorErr_def, quadFormB_def]
  have hZ := continuous_ZTerm k; have hG := continuous_GLaplace; fun_prop

/-- Exact inner-disk integrand identity whenever `|ξ₁ + j * ξ₂| < π` for all `j < dCutB k`. -/
theorem inner_integrand_eq {k : ℕ} (hk : 2 ≤ k) {ξ₁ ξ₂ : ℝ}
    (hθ : ∀ j < dCutB k, |ξ₁ + (j : ℝ) * ξ₂| < Real.pi) :
    ((z1Ang k ξ₁ ^ k)⁻¹ * (z2Ang k ξ₂ ^ (k - 1))⁻¹ *
        ∏ j ∈ Finset.range (dCutB k), H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2))) =
      ((Real.exp (2 * (k : ℝ)) / (x1Opt k ^ k * x2Opt k ^ (k - 1)) *
          Real.exp (-(k : ℝ) / 4 * quadFormB k ξ₁ ξ₂) * innerRealProd k : ℝ) : ℂ) *
        (1 + innerErr k ξ₁ ξ₂) := by
  have hprod_H :
      ∏ j ∈ Finset.range (dCutB k), H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2)) =
        (∏ j ∈ Finset.range (dCutB k), Complex.exp (2 * ZTerm k ξ₁ ξ₂ j)) *
          ∏ j ∈ Finset.range (dCutB k), ((Real.pi : ℂ)⁻¹ * GLaplace (ZTerm k ξ₁ ξ₂ j)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [H_z1Ang_mul_z2Ang_pow_eq_GLaplace k (hθ j (Finset.mem_range.mp hj))]; ring
  have hreal_prod : (innerRealProd k : ℂ) =
      (Real.pi : ℂ)⁻¹ ^ (dCutB k) * ∏ j ∈ Finset.range (dCutB k), GLaplace (XSqrt k j : ℂ) := by
    rw [innerRealProd_def, Complex.ofReal_prod]
    simp_rw [Complex.ofReal_mul, Complex.ofReal_inv, ← GLaplace_ofReal_eq,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hden_ne : ∏ j ∈ Finset.range (dCutB k), GLaplace (XSqrt k j : ℂ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦
      (GLaplace_ofReal_pos (XSqrt k j)).ne' (by simpa using congrArg Complex.re h0)
  have hglap_prod :
      ∏ j ∈ Finset.range (dCutB k), ((Real.pi : ℂ)⁻¹ * GLaplace (ZTerm k ξ₁ ξ₂ j)) =
        (innerRealProd k : ℂ) *
          ((∏ j ∈ Finset.range (dCutB k), GLaplace (ZTerm k ξ₁ ξ₂ j)) /
            (∏ j ∈ Finset.range (dCutB k), GLaplace (XSqrt k j : ℂ))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hreal_prod]
    field_simp [hden_ne]
  rw [hprod_H, ← mul_assoc, prefactor_eq_exp_quadFormB_mul hk ξ₁ ξ₂, hglap_prod,
    show 1 + innerErr k ξ₁ ξ₂ = Complex.exp (prefactorErr k ξ₁ ξ₂) *
      ((∏ j ∈ Finset.range (dCutB k), GLaplace (ZTerm k ξ₁ ξ₂ j)) /
        (∏ j ∈ Finset.range (dCutB k), GLaplace (XSqrt k j : ℂ))) by rw [innerErr_def]; ring]
  push_cast; ring

/-- Combined inner-disk integrand identity with uniformly vanishing error `innerErr`. -/
theorem inner_integrand_eq_main_mul_one_add_err {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 6)) :
    ∃ E_tot : ℕ → ℝ, Tendsto E_tot atTop (nhds 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ ξ₁ ξ₂ : ℝ, ξ₁ ^ 2 + ξ₂ ^ 2 ≤ (rCut k ε) ^ 2 →
        ((z1Ang k ξ₁ ^ k)⁻¹ * (z2Ang k ξ₂ ^ (k - 1))⁻¹ *
            ∏ j ∈ Finset.range (dCutB k),
              H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2))) =
          ((Real.exp (2 * (k : ℝ)) / (x1Opt k ^ k * x2Opt k ^ (k - 1)) *
              Real.exp (-(k : ℝ) / 4 * quadFormB k ξ₁ ξ₂) * innerRealProd k : ℝ) : ℂ) *
            (1 + innerErr k ξ₁ ξ₂) ∧
          ‖innerErr k ξ₁ ξ₂‖ ≤ E_tot k := by
  obtain ⟨E₁, hE₁_lim, hE₁_bd⟩ := prefactorErr_tendsto_zero hε
  obtain ⟨E₂, hE₂_lim, hE₂_bd⟩ := inner_glaplace_prod_ratio_tendsto_zero hε
  let E_tot : ℕ → ℝ := fun k ↦ 2 * E₁ k + E₂ k + (2 * E₁ k) * E₂ k
  refine ⟨E_tot, by simpa only [E_tot, mul_zero, add_zero] using
    ((hE₁_lim.const_mul 2).add hE₂_lim).add ((hE₁_lim.const_mul 2).mul hE₂_lim), ?_⟩
  filter_upwards [eventually_ge_atTop 2, inner_angle_small hε, hE₁_bd, hE₂_bd,
    (tendsto_order.mp hE₁_lim).2 1 one_pos]
    with k hk2 hang h1 h2 hE₁_lt1 ξ₁ ξ₂ hξ
  refine ⟨inner_integrand_eq hk2 fun j hj ↦
      (hang ξ₁ ξ₂ hξ j hj).trans (by linarith [Real.pi_pos]), ?_⟩
  let u₁ := Complex.exp (prefactorErr k ξ₁ ξ₂) - 1
  let u₂ := (∏ j ∈ Finset.range (dCutB k), GLaplace (ZTerm k ξ₁ ξ₂ j)) /
    (∏ j ∈ Finset.range (dCutB k), GLaplace (XSqrt k j : ℂ)) - 1
  have hu₁ : ‖u₁‖ ≤ 2 * E₁ k :=
    (Complex.norm_exp_sub_one_le ((h1 ξ₁ ξ₂ hξ).trans hE₁_lt1.le)).trans
      (mul_le_mul_of_nonneg_left (h1 ξ₁ ξ₂ hξ) zero_le_two)
  have hu₂ : ‖u₂‖ ≤ E₂ k := h2 ξ₁ ξ₂ hξ
  rw [show innerErr k ξ₁ ξ₂ = u₁ + u₂ + u₁ * u₂ by rw [innerErr_def]; dsimp only [u₁, u₂]; ring]
  have hm := mul_le_mul hu₁ hu₂ (norm_nonneg _) (le_trans (norm_nonneg u₁) hu₁)
  have htri : ‖u₁ + u₂ + u₁ * u₂‖ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₁‖ * ‖u₂‖ :=
    (norm_add_le _ _).trans (by rw [norm_mul]; linarith [norm_add_le u₁ u₂])
  dsimp only [E_tot]; linarith

end Papers.arxiv_2312_01190
