module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos Djinja, Sergei Silvestrov, Alex
   Behakanira Tumwesigye, "Differential and linear integral operators representing polynomial
   covariance commutation relations in $C^\infty$", arXiv:2307.08028,
   https://arxiv.org/abs/2307.08028. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2307_08028.DiffIntOperator
public import Papers.arxiv_2307_08028.IntDiffOperator
public import Papers.arxiv_2307_08028.SmoothIcc

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2307_08028.Preliminaries

/-!
# Explicit Examples and Parameter Remarks for Commutation Relations

This module formalizes concrete examples and parametric remarks illustrating the integral and
differential operator commutation relations on smooth function spaces $C^\infty[\alpha, \beta]$
and $C^\infty[0, 1]$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_08028.ex_const_coeffs`: constant-coefficient integral-differential
  example satisfying $ABx = BA^n x$ on $D_{[\alpha, \beta]}$.
* `Papers.arxiv_2307_08028.ex_zero_inner_disjoint_supp`: vanishing inner-product and
  disjoint-support example satisfying $ABx = B F(A) x$ on $D_{[\alpha, \beta]}$ when $F'(0) = 0$.
* `Papers.arxiv_2307_08028.remark_power_logDeriv_integrand`,
  `Papers.arxiv_2307_08028.remark_power_exp_integral`,
  `Papers.arxiv_2307_08028.remark_power_integral_ne`, and
  `Papers.arxiv_2307_08028.remark_power_integral_one`: compatibility integrand and integral
  identities for power coefficients $a(t) = \nu_0 t^m$ on positive intervals.
* `Papers.arxiv_2307_08028.remark_affine_logDeriv_integrand`,
  `Papers.arxiv_2307_08028.remark_affine_exp_integral`,
  `Papers.arxiv_2307_08028.remark_affine_integral_ne`, and
  `Papers.arxiv_2307_08028.remark_affine_integral_one`: compatibility integrand and integral
  identities for affine coefficients $a(t) = \nu_0 + \nu_1 t$ on positivity domains.
* `Papers.arxiv_2307_08028.ex_log2_ab_eq_ban`: logarithmic example on $[0, 1]$ satisfying
  $A^n = A$ and $ABx = (-\ln 2) Ax = BA^n x$ on $D_{[0, 1]}$.
* `Papers.arxiv_2307_08028.ex_affine_abba2`,
  `Papers.arxiv_2307_08028.remark_affine_defect`,
  `Papers.arxiv_2307_08028.remark_affine_defect_of_op_ne_zero`, and
  `Papers.arxiv_2307_08028.ex_affine_abba2_sq_denom_counterexample`: parametric affine example on
  $[0, 1]$, its difference formula for $ABx - \delta B A^m x$, and counterexample to the squared
  denominator typo.
* `Papers.arxiv_2307_08028.ex_diff_int_abba2_pde`,
  `Papers.arxiv_2307_08028.ex_diff_int_abba2_riccati_ode`,
  `Papers.arxiv_2307_08028.ex_diff_int_abba2_riccati_solution`,
  `Papers.arxiv_2307_08028.ex_diff_int_abba2_exp_solutions`, and
  `Papers.arxiv_2307_08028.ex_diff_int_abba2_neg_base_no_real_sqrt`: differential-integral
  $AB = BA^2$ PDE expansion, separation-of-variables Riccati ODE, explicit solution on $(0, 1)$,
  exponential recovery of $b$ and $c$, and refutation of the negative fractional-power base on
  $(0, 1)$.

## Source correspondence

Formalizes the examples and compatibility building blocks from
`main.tex` (`arXiv:2307.08028v1`):
* `ex_const_coeffs`: Example at `main.tex` lines 448--460.
* `ex_zero_inner_disjoint_supp`: Example at `main.tex` lines 462--474 (repeated at lines 637--649).
* `remark_power_*` and `remark_affine_*`: building blocks for the compatibility remarks at
  `main.tex` lines 476--529 and 651--829.
* `ex_log2_ab_eq_ban`: Example at `main.tex` lines 844--878.
* `ex_affine_abba2` and `remark_affine_defect`: `\label{ExampleABBA2IntDiffOpABNotCommute}`
  (`main.tex` lines 880--906) and Remark at `main.tex` lines 908--932.
* `ex_diff_int_abba2_*`: Example at `main.tex` lines 1086--1121.

## Formalization Notes

* In `\label{ExampleABBA2IntDiffOpABNotCommute}` (`main.tex` line 889 of `arXiv:2307.08028v1`),
  $c(t)$ is written with denominator $(t + 2\gamma_0)^2$, whereas line 894 and the subsequent
  remark (`main.tex` line 911) use $(s + 2\gamma_0)^3$. With exponent $2$, neither $Q_{[0,1]} = 2$
  nor $ABx = BA^2 x$ holds at $\gamma_0 = 1/2, \xi_0 = 1, \lambda = 1$
  (`ex_affine_abba2_sq_denom_counterexample`).
* In the differential-integral Riccati example (`main.tex` line 1117 of `arXiv:2307.08028v1`), the
  denominator contains $(s(s-1))^{3/2}$ for $0 < s < 1$, where $s(s-1) < 0$ admits no real square
  root of $(s(s-1))^3$ (`ex_diff_int_abba2_neg_base_no_real_sqrt`); replacing $s(s-1)$ by
  $s(1-s) > 0$ yields the real solution `riccatiE` (`ex_diff_int_abba2_riccati_solution`).
-/

public section

open MeasureTheory
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2307_08028

/-! ### Private separable-kernel and calculus helpers -/

private theorem hasDerivAt_affine (c₀ c₁ t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c₀ + c₁ * x) c₁ t := by
  have h : HasDerivAt (fun x : ℝ ↦ c₀ + c₁ * x) (0 + c₁ * 1) t :=
    (hasDerivAt_const t c₀).add ((hasDerivAt_id t).const_mul c₁)
  rwa [zero_add, mul_one] at h

private theorem hasDerivAt_add_const_real (c t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x + c) 1 t := by
  have h : HasDerivAt (fun x : ℝ ↦ x + c) (1 + 0) t :=
    (hasDerivAt_id t).add (hasDerivAt_const t c)
  rwa [add_zero] at h

private theorem deriv_ofContDiff_extend {α β : ℝ} (hab : α < β) {f f' : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf' : ∀ t ∈ Set.Icc α β, HasDerivAt f (f' t) t)
    {t : ℝ} (ht : t ∈ Set.Icc α β) :
    ((SmoothIcc.ofContDiff (α := α) (β := β) hf).deriv hab).extend t = f' t := by
  have hd : HasDerivWithinAt (SmoothIcc.ofContDiff (α := α) (β := β) hf).extend (f' t)
      (Set.Icc α β) t :=
    (hf' t ht).hasDerivWithinAt.congr
      (fun u hu ↦ SmoothIcc.ofContDiff_extend_of_mem α β hf hu)
      (SmoothIcc.ofContDiff_extend_of_mem α β hf ht)
  rw [SmoothIcc.deriv_extend_eq hab _ ht, hd.derivWithin (uniqueDiffOn_Icc hab t ht)]

private theorem deriv_extend_of_eqOn {α β : ℝ} (hab : α < β) (g : SmoothIcc α β) {f f' : ℝ → ℝ}
    (heq : ∀ t ∈ Set.Icc α β, g.extend t = f t)
    (hf' : ∀ t ∈ Set.Icc α β, HasDerivAt f (f' t) t) {t : ℝ} (ht : t ∈ Set.Icc α β) :
    (g.deriv hab).extend t = f' t := by
  have hd : HasDerivWithinAt g.extend (f' t) (Set.Icc α β) t :=
    (hf' t ht).hasDerivWithinAt.congr (fun u hu ↦ heq u hu) (heq t ht)
  rw [SmoothIcc.deriv_extend_eq hab _ ht, hd.derivWithin (uniqueDiffOn_Icc hab t ht)]

private theorem integralKernelOp_separable_extend {α β : ℝ} (hab : α < β)
    (a c x : SmoothIcc α β) (t : ℝ) :
    (integralKernelOp hab (SmoothIccSq.separable a c) x).extend t =
      a.extend t * ∫ s in α..β, c.extend s * x.extend s := by
  rw [integralKernelOp_apply_extend]
  simp only [SmoothIccSq.separable_extend, mul_assoc]
  exact intervalIntegral.integral_const_mul (a.extend t) _

private theorem sq_integralKernelOp_separable {α β : ℝ} (hab : α < β) (a c : SmoothIcc α β) :
    integralKernelOp hab (SmoothIccSq.separable a c) ^ 2 =
      (∫ s in α..β, a.extend s * c.extend s) •
        integralKernelOp hab (SmoothIccSq.separable a c) := by
  refine LinearMap.ext fun x ↦ SmoothIcc.ext_extend fun t _ ↦ ?_
  have hpow : (integralKernelOp hab (SmoothIccSq.separable a c) ^ 2) x =
      integralKernelOp hab (SmoothIccSq.separable a c)
        (integralKernelOp hab (SmoothIccSq.separable a c) x) := by
    rw [pow_two]; rfl
  rw [LinearMap.smul_apply, SmoothIcc.extend_smul, Pi.smul_apply, smul_eq_mul, hpow,
    integralKernelOp_separable_extend]
  have hcongr :
      ∫ s in α..β,
          c.extend s * (integralKernelOp hab (SmoothIccSq.separable a c) x).extend s =
        ∫ s in α..β, (a.extend s * c.extend s) * ∫ τ in α..β, c.extend τ * x.extend τ := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [integralKernelOp_separable_extend]
    ring
  rw [hcongr, intervalIntegral.integral_mul_const, integralKernelOp_separable_extend]
  ring

private theorem pow_integralKernelOp_separable {α β : ℝ} (hab : α < β) (a c : SmoothIcc α β)
    (m : ℕ) :
    integralKernelOp hab (SmoothIccSq.separable a c) ^ (m + 1) =
      (∫ s in α..β, a.extend s * c.extend s) ^ m •
        integralKernelOp hab (SmoothIccSq.separable a c) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, smul_mul_assoc, ← pow_two, sq_integralKernelOp_separable, smul_smul,
      mul_comm ((∫ s in α..β, a.extend s * c.extend s) ^ m), ← pow_succ']

/-! ### Constant-coefficient and disjoint-support examples -/

/-- Constant-coefficient integral and differential operators `A` and `B` satisfy
`A (B x) = B (A ^ n x)` for every `1 ≤ n` and every `x ∈ zeroBoundarySubmodule α β`. -/
theorem ex_const_coeffs {α β : ℝ} (hab : α < β) (a₀ b₀ c₀ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) {x : SmoothIcc α β} (hx : x ∈ zeroBoundarySubmodule α β) :
    let a := SmoothIcc.const α β a₀
    let b := SmoothIcc.const α β b₀
    let c := SmoothIcc.const α β c₀
    let k := SmoothIccSq.separable a c
    (integralKernelOp hab k ∘ₗ mulDiffOp hab b) x =
      (mulDiffOp hab b ∘ₗ integralKernelOp hab k ^ n) x := by
  intro a b c k
  have hx0 := mem_zeroBoundarySubmodule_iff.mp hx
  have hbc : b * c = SmoothIcc.const α β (b₀ * c₀) :=
    SmoothIcc.ext_extend fun s hs ↦ by simp [b, c, SmoothIcc.const_extend_of_mem _ hs]
  have hL : (integralKernelOp hab k ∘ₗ mulDiffOp hab b) x = 0 := by
    refine SmoothIcc.ext_extend fun t _ ↦ ?_
    rw [integralKernelOp_mulDiffOp_extend_kernel, hx0.1, hx0.2, mulRightKernel_separable, hbc,
      SmoothIccSq.partialDerivSnd_separable, SmoothIcc.deriv_const]
    simp
  have hR : (mulDiffOp hab b ∘ₗ integralKernelOp hab k ^ n) x = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hpow : (integralKernelOp hab k ^ (m + 1)) x =
        integralKernelOp hab k ((integralKernelOp hab k ^ m) x) := by
      rw [pow_succ']; rfl
    refine SmoothIcc.ext_extend fun t _ ↦ ?_
    rw [LinearMap.comp_apply, hpow, mulDiffOp_integralKernelOp_extend,
      SmoothIccSq.partialDerivFst_separable]
    simp [a]
  rw [hL, hR]

/-- If the inner product `∫ s in α..β, a(s) * c(s) ds = 0`, `b` and `c` have disjoint supports,
and the polynomial `F` has `F.coeff 0 = 0` and `F.coeff 1 = 0`, then `A (B x) = B (F(A) x)` holds
for every `x ∈ zeroBoundarySubmodule α β`. -/
theorem ex_zero_inner_disjoint_supp {α β : ℝ} (hab : α < β) (a b c : SmoothIcc α β)
    (hQ : ∫ s in α..β, a.extend s * c.extend s = 0)
    (hsupp : Function.support b.extend ∩ Function.support c.extend = ∅)
    (F : Polynomial ℝ) (hF₀ : F.coeff 0 = 0) (hF₁ : F.coeff 1 = 0)
    {x : SmoothIcc α β} (hx : x ∈ zeroBoundarySubmodule α β) :
    let k := SmoothIccSq.separable a c
    (integralKernelOp hab k ∘ₗ mulDiffOp hab b) x =
      (mulDiffOp hab b ∘ₗ Polynomial.aeval (integralKernelOp hab k) F) x := by
  intro k
  have hx0 := mem_zeroBoundarySubmodule_iff.mp hx
  have hbc : b * c = 0 := by
    refine SmoothIcc.ext_extend fun s _ ↦ ?_
    rw [SmoothIcc.extend_mul, Pi.mul_apply, SmoothIcc.extend_zero, Pi.zero_apply]
    by_contra hmul
    rcases mul_ne_zero_iff.mp hmul with ⟨hb, hc⟩
    have hmem : s ∈ Function.support b.extend ∩ Function.support c.extend := ⟨hb, hc⟩
    rw [hsupp] at hmem
    exact hmem
  have hL : (integralKernelOp hab k ∘ₗ mulDiffOp hab b) x = 0 := by
    refine SmoothIcc.ext_extend fun t _ ↦ ?_
    rw [integralKernelOp_mulDiffOp_extend_kernel, hx0.1, hx0.2, mulRightKernel_separable, hbc]
    simp
  have hF : Polynomial.aeval (integralKernelOp hab k) F = 0 := by
    rw [Polynomial.aeval_eq_sum_range]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases i with _ | _ | m
    · simp [hF₀]
    · simp [hF₁]
    · rw [pow_integralKernelOp_separable hab a c (m + 1), hQ, zero_pow (Nat.succ_ne_zero m),
        zero_smul, smul_zero]
  rw [hL, LinearMap.comp_apply, hF, LinearMap.zero_apply, map_zero]

/-! ### Compatibility integrand and integral formulas from remarks -/

/-- Algebraic reduction of the logarithmic-derivative integrand in the compatibility equation for
`a(t) = ν₀ * t ^ m` (`0 < α < β`, `ν₀ ≠ 0`, `2 ≤ m`). -/
theorem remark_power_logDeriv_integrand {α β ν₀ k₁ τ : ℝ} (hab : α < β) (hα : 0 < α)
    (hν : ν₀ ≠ 0) {m : ℕ} (hm : 2 ≤ m) (hτ : τ ∈ Set.Icc α β) :
    let a := SmoothIcc.ofContDiff (α := α) (β := β) (f := fun t ↦ ν₀ * t ^ m)
      (contDiff_const.mul (contDiff_id.pow m))
    (-k₁ * ((a.deriv hab).extend τ) ^ 2 +
        a.extend τ * ((a.deriv hab).deriv hab).extend τ - ((a.deriv hab).extend τ) ^ 2) /
      (a.extend τ * (a.deriv hab).extend τ) = -(1 + k₁ * m) / τ := by
  intro a
  have hτne : τ ≠ 0 := (lt_of_lt_of_le hα hτ.1).ne'
  have ha_ext : a.extend τ = ν₀ * τ ^ m := SmoothIcc.ofContDiff_extend_of_mem α β _ hτ
  have ha' : ∀ t ∈ Set.Icc α β, (a.deriv hab).extend t = (m : ℝ) * ν₀ * t ^ (m - 1) := by
    intro t ht
    dsimp only [a]
    refine deriv_ofContDiff_extend hab _ (f' := fun u ↦ (m : ℝ) * ν₀ * u ^ (m - 1))
      (fun u _ ↦ ?_) ht
    convert (hasDerivAt_pow m u).const_mul ν₀ using 1; ring
  have ha'' : ((a.deriv hab).deriv hab).extend τ =
      (m : ℝ) * ((m : ℝ) - 1) * ν₀ * τ ^ (m - 2) := by
    refine deriv_extend_of_eqOn hab (a.deriv hab) ha'
      (f' := fun u ↦ (m : ℝ) * ((m : ℝ) - 1) * ν₀ * u ^ (m - 2)) (fun u _ ↦ ?_) hτ
    have hm1 : 1 ≤ m := by omega
    have hm2' : m - 1 - 1 = m - 2 := by omega
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simp [hm1]
    convert (hasDerivAt_pow (m - 1) u).const_mul ((m : ℝ) * ν₀) using 1
    rw [hcast, hm2']; ring
  have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow2 : τ ^ m * τ ^ (m - 2) = τ ^ (m - 1) * τ ^ (m - 1) := by
    rw [← pow_add, ← pow_add, show m + (m - 2) = (m - 1) + (m - 1) by omega]
  have hpow1 : τ ^ m * τ ^ (m - 1) = τ * (τ ^ (m - 1) * τ ^ (m - 1)) := by
    rw [← pow_add, show m + (m - 1) = 1 + ((m - 1) + (m - 1)) by omega,
      pow_add, pow_one, pow_add]
  have hpne : τ ^ (m - 1) ≠ 0 := pow_ne_zero _ hτne
  have hnum :
      -k₁ * ((m : ℝ) * ν₀ * τ ^ (m - 1)) ^ 2 +
          ν₀ * τ ^ m * ((m : ℝ) * ((m : ℝ) - 1) * ν₀ * τ ^ (m - 2)) -
          ((m : ℝ) * ν₀ * τ ^ (m - 1)) ^ 2 =
        -(1 + k₁ * (m : ℝ)) * ((m : ℝ) * ν₀ ^ 2 * (τ ^ (m - 1) * τ ^ (m - 1))) := by
    calc
      _ = ν₀ ^ 2 * ((m : ℝ) * ((m : ℝ) - 1) * (τ ^ m * τ ^ (m - 2)) -
            (k₁ + 1) * (m : ℝ) ^ 2 * (τ ^ (m - 1) * τ ^ (m - 1))) := by ring
      _ = _ := by rw [hpow2]; ring
  have hden :
      (ν₀ * τ ^ m) * ((m : ℝ) * ν₀ * τ ^ (m - 1)) =
        τ * ((m : ℝ) * ν₀ ^ 2 * (τ ^ (m - 1) * τ ^ (m - 1))) := by
    calc
      _ = (m : ℝ) * ν₀ ^ 2 * (τ ^ m * τ ^ (m - 1)) := by ring
      _ = _ := by rw [hpow1]; ring
  rw [ha_ext, ha' τ hτ, ha'', hnum, hden]
  have hfac : (m : ℝ) * ν₀ ^ 2 * (τ ^ (m - 1) * τ ^ (m - 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hmne (pow_ne_zero 2 hν)) (mul_ne_zero hpne hpne)
  field_simp

/-- Exponential evaluation for the power-function compatibility kernel on `0 < α < β`. -/
theorem remark_power_exp_integral {α β k₁ ξ₀ s : ℝ} (hα : 0 < α)
    (hξ : ξ₀ ∈ Set.Icc α β) (hs : s ∈ Set.Icc α β) (m : ℕ) :
    Real.exp (∫ τ in ξ₀..s, -(1 + k₁ * m) / τ) = (ξ₀ / s) ^ (1 + k₁ * m) := by
  have hξpos : 0 < ξ₀ := lt_of_lt_of_le hα hξ.1
  have hspos : 0 < s := lt_of_lt_of_le hα hs.1
  have hint :
      (∫ τ in ξ₀..s, -(1 + k₁ * m) / τ) = -(1 + k₁ * m) * ∫ τ in ξ₀..s, τ⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ ↦ by ring
  rw [hint, _root_.integral_inv_of_pos hξpos hspos, neg_mul, ← mul_neg, ← Real.log_inv, inv_div,
    Real.rpow_def_of_pos (div_pos hξpos hspos), mul_comm]

/-- Integral evaluation of the power-function compatibility relation when `k₁ ≠ 1`. -/
theorem remark_power_integral_ne {α β ν₀ k₁ ξ₀ : ℝ} (hab : α < β) (hα : 0 < α)
    (hξ : ξ₀ ∈ Set.Icc α β) {m : ℕ} (hm : 2 ≤ m) (hk₁ : k₁ ≠ 1) :
    ∫ s in α..β, (ν₀ * s ^ m) * (ξ₀ / s) ^ (1 + k₁ * m) =
      ν₀ * ξ₀ ^ (1 + k₁ * m) *
        ((β ^ ((m : ℝ) * (1 - k₁)) - α ^ ((m : ℝ) * (1 - k₁))) / ((m : ℝ) * (1 - k₁))) := by
  have hξpos : 0 < ξ₀ := lt_of_lt_of_le hα hξ.1
  have hcongr :
      ∫ s in α..β, (ν₀ * s ^ m) * (ξ₀ / s) ^ (1 + k₁ * m) =
        (ν₀ * ξ₀ ^ (1 + k₁ * m)) * ∫ s in α..β, s ^ ((m : ℝ) - 1 - k₁ * m) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hs
    have hspos : 0 < s := lt_of_lt_of_le hα hs.1
    rw [Real.div_rpow hξpos.le hspos.le, div_eq_mul_inv, ← Real.rpow_neg hspos.le,
      ← Real.rpow_natCast s m]
    calc
      ν₀ * s ^ (m : ℝ) * (ξ₀ ^ (1 + k₁ * m) * s ^ (-(1 + k₁ * m)))
        = ν₀ * ξ₀ ^ (1 + k₁ * m) * (s ^ (m : ℝ) * s ^ (-(1 + k₁ * m))) := by ring
      _ = ν₀ * ξ₀ ^ (1 + k₁ * m) * s ^ ((m : ℝ) - 1 - k₁ * m) := by
          rw [← Real.rpow_add hspos, show (m : ℝ) + -(1 + k₁ * m) = (m : ℝ) - 1 - k₁ * m by ring]
  have hne_neg1 : (m : ℝ) - 1 - k₁ * m ≠ -1 := by
    intro heq
    rcases mul_eq_zero.mp (by linarith : (m : ℝ) * (1 - k₁) = 0) with hmz | hk
    · exact absurd hmz (Nat.cast_ne_zero.mpr (by omega))
    · exact hk₁ (sub_eq_zero.mp hk).symm
  have hnot0 : (0 : ℝ) ∉ [[α, β]] := by
    rw [Set.uIcc_of_le hab.le]; exact fun h ↦ by linarith [h.1]
  rw [hcongr, integral_rpow (Or.inr ⟨hne_neg1, hnot0⟩),
    show (m : ℝ) - 1 - k₁ * m + 1 = (m : ℝ) * (1 - k₁) by ring]

/-- Integral evaluation of the power-function compatibility relation when `k₁ = 1`. -/
theorem remark_power_integral_one {α β ν₀ ξ₀ : ℝ} (hab : α < β) (hα : 0 < α)
    (hξ : ξ₀ ∈ Set.Icc α β) (m : ℕ) :
    ∫ s in α..β, (ν₀ * s ^ m) * (ξ₀ / s) ^ (1 + (m : ℝ)) =
      ν₀ * ξ₀ ^ (1 + (m : ℝ)) * Real.log (β / α) := by
  have hξpos : 0 < ξ₀ := lt_of_lt_of_le hα hξ.1
  have hcongr :
      ∫ s in α..β, (ν₀ * s ^ m) * (ξ₀ / s) ^ (1 + (m : ℝ)) =
        (ν₀ * ξ₀ ^ (1 + (m : ℝ))) * ∫ s in α..β, s⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hs
    have hspos : 0 < s := lt_of_lt_of_le hα hs.1
    rw [Real.div_rpow hξpos.le hspos.le, Real.rpow_add hspos, Real.rpow_one, Real.rpow_natCast]
    field_simp
  rw [hcongr, _root_.integral_inv_of_pos hα (lt_trans hα hab)]

/-- Algebraic reduction of the logarithmic-derivative integrand in the compatibility equation for
`a(t) = ν₀ + ν₁ * t` on a positivity interval `[α, β]`. -/
theorem remark_affine_logDeriv_integrand {α β ν₀ ν₁ k₁ τ : ℝ} (hab : α < β) (hν₁ : ν₁ ≠ 0)
    (hpos : ∀ t ∈ Set.Icc α β, 0 < ν₀ + ν₁ * t) (hτ : τ ∈ Set.Icc α β) :
    let a := SmoothIcc.ofContDiff (α := α) (β := β) (f := fun t ↦ ν₀ + ν₁ * t)
      (contDiff_const.add (contDiff_const.mul contDiff_id))
    (-k₁ * ((a.deriv hab).extend τ) ^ 2 +
        a.extend τ * ((a.deriv hab).deriv hab).extend τ - ((a.deriv hab).extend τ) ^ 2) /
      (a.extend τ * (a.deriv hab).extend τ) = -(1 + k₁) * ν₁ / (ν₀ + ν₁ * τ) := by
  intro a
  have ha_ext : a.extend τ = ν₀ + ν₁ * τ := SmoothIcc.ofContDiff_extend_of_mem α β _ hτ
  have ha' : ∀ t ∈ Set.Icc α β, (a.deriv hab).extend t = ν₁ := fun t ht ↦ by
    dsimp only [a]
    exact deriv_ofContDiff_extend hab _ (f' := fun _ ↦ ν₁) (fun u _ ↦ hasDerivAt_affine ν₀ ν₁ u) ht
  have ha'' : ((a.deriv hab).deriv hab).extend τ = 0 :=
    deriv_extend_of_eqOn hab (a.deriv hab) ha' (f' := fun _ ↦ 0)
      (fun u _ ↦ hasDerivAt_const u ν₁) hτ
  have hne : ν₀ + ν₁ * τ ≠ 0 := (hpos τ hτ).ne'
  rw [ha_ext, ha' τ hτ, ha'']
  field_simp; ring

/-- Exponential evaluation for the affine compatibility kernel on `[α, β]`. -/
theorem remark_affine_exp_integral {α β ν₀ ν₁ k₁ ξ₀ s : ℝ} (_hab : α < β)
    (hpos : ∀ t ∈ Set.Icc α β, 0 < ν₀ + ν₁ * t)
    (hξ : ξ₀ ∈ Set.Icc α β) (hs : s ∈ Set.Icc α β) :
    Real.exp (∫ τ in ξ₀..s, -(1 + k₁) * ν₁ / (ν₀ + ν₁ * τ)) =
      ((ν₀ + ν₁ * ξ₀) / (ν₀ + ν₁ * s)) ^ (1 + k₁) := by
  have hsub : Set.uIcc ξ₀ s ⊆ Set.Icc α β := Set.uIcc_subset_Icc hξ hs
  have hderiv : ∀ τ ∈ Set.uIcc ξ₀ s,
      HasDerivAt (fun t ↦ -(1 + k₁) * Real.log (ν₀ + ν₁ * t))
        (-(1 + k₁) * ν₁ / (ν₀ + ν₁ * τ)) τ := fun τ hτ ↦ by
    have hlog := (hasDerivAt_affine ν₀ ν₁ τ).log (hpos τ (hsub hτ)).ne'
    convert hlog.const_mul (-(1 + k₁)) using 1; ring
  have hcont : ContinuousOn (fun τ ↦ -(1 + k₁) * ν₁ / (ν₀ + ν₁ * τ)) (Set.uIcc ξ₀ s) :=
    continuousOn_const.div (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun τ hτ ↦ (hpos τ (hsub hτ)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hξpos : 0 < ν₀ + ν₁ * ξ₀ := hpos ξ₀ hξ
  have hspos : 0 < ν₀ + ν₁ * s := hpos s hs
  have hlog :
      -(1 + k₁) * Real.log (ν₀ + ν₁ * s) - -(1 + k₁) * Real.log (ν₀ + ν₁ * ξ₀) =
        Real.log ((ν₀ + ν₁ * ξ₀) / (ν₀ + ν₁ * s)) * (1 + k₁) := by
    rw [Real.log_div hξpos.ne' hspos.ne']; ring
  rw [hlog, Real.rpow_def_of_pos (div_pos hξpos hspos)]

/-- Integral evaluation of the affine compatibility relation when `k₁ ≠ 1`. -/
theorem remark_affine_integral_ne {α β ν₀ ν₁ k₁ ξ₀ : ℝ} (hab : α < β) (hν₁ : ν₁ ≠ 0)
    (hpos : ∀ t ∈ Set.Icc α β, 0 < ν₀ + ν₁ * t) (hξ : ξ₀ ∈ Set.Icc α β) (hk₁ : k₁ ≠ 1) :
    ∫ s in α..β, (ν₀ + ν₁ * s) * ((ν₀ + ν₁ * ξ₀) / (ν₀ + ν₁ * s)) ^ (1 + k₁) =
      (ν₀ + ν₁ * ξ₀) ^ (1 + k₁) *
        (((ν₀ + ν₁ * β) ^ (1 - k₁) - (ν₀ + ν₁ * α) ^ (1 - k₁)) / (ν₁ * (1 - k₁))) := by
  have hξpos : 0 < ν₀ + ν₁ * ξ₀ := hpos ξ₀ hξ
  have hcongr :
      ∫ s in α..β, (ν₀ + ν₁ * s) * ((ν₀ + ν₁ * ξ₀) / (ν₀ + ν₁ * s)) ^ (1 + k₁) =
        (ν₀ + ν₁ * ξ₀) ^ (1 + k₁) * ∫ s in α..β, (ν₀ + ν₁ * s) ^ (-k₁) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hs
    have hspos : 0 < ν₀ + ν₁ * s := hpos s hs
    rw [Real.div_rpow hξpos.le hspos.le, div_eq_mul_inv, ← Real.rpow_neg hspos.le]
    have hpow : (ν₀ + ν₁ * s) * (ν₀ + ν₁ * s) ^ (-(1 + k₁)) = (ν₀ + ν₁ * s) ^ (-k₁) := by
      conv_lhs => lhs; rw [← Real.rpow_one (ν₀ + ν₁ * s)]
      rw [← Real.rpow_add hspos]; ring_nf
    calc
      (ν₀ + ν₁ * s) * ((ν₀ + ν₁ * ξ₀) ^ (1 + k₁) * (ν₀ + ν₁ * s) ^ (-(1 + k₁)))
        = (ν₀ + ν₁ * ξ₀) ^ (1 + k₁) *
            ((ν₀ + ν₁ * s) * (ν₀ + ν₁ * s) ^ (-(1 + k₁))) := by ring
      _ = _ := by rw [hpow]
  have h1k : 1 - k₁ ≠ 0 := sub_ne_zero.mpr hk₁.symm
  have hderiv : ∀ s ∈ [[α, β]],
      HasDerivAt (fun t ↦ (ν₀ + ν₁ * t) ^ (1 - k₁) / (ν₁ * (1 - k₁)))
        ((ν₀ + ν₁ * s) ^ (-k₁)) s := fun s hs ↦ by
    rw [Set.uIcc_of_le hab.le] at hs
    have hspos : 0 < ν₀ + ν₁ * s := hpos s hs
    have hrpow : HasDerivAt (fun t ↦ (ν₀ + ν₁ * t) ^ (1 - k₁))
        ((1 - k₁) * (ν₀ + ν₁ * s) ^ (1 - k₁ - 1) * ν₁) s := by
      have hc := (Real.hasDerivAt_rpow_const (x := ν₀ + ν₁ * s) (p := 1 - k₁)
        (Or.inl hspos.ne')).comp s (hasDerivAt_affine ν₀ ν₁ s)
      dsimp only [Function.comp_def] at hc
      exact hc
    convert hrpow.div_const (ν₁ * (1 - k₁)) using 1
    rw [show 1 - k₁ - 1 = -k₁ by ring]; field_simp
  have hcont : ContinuousOn (fun s ↦ (ν₀ + ν₁ * s) ^ (-k₁)) [[α, β]] := by
    rw [Set.uIcc_of_le hab.le]
    exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.rpow_const
      fun s hs ↦ Or.inl (hpos s hs).ne'
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring_nf

/-- Integral evaluation of the affine compatibility relation when `k₁ = 1`. -/
theorem remark_affine_integral_one {α β ν₀ ν₁ ξ₀ : ℝ} (hab : α < β) (hν₁ : ν₁ ≠ 0)
    (hpos : ∀ t ∈ Set.Icc α β, 0 < ν₀ + ν₁ * t) :
    ∫ s in α..β, (ν₀ + ν₁ * s) * ((ν₀ + ν₁ * ξ₀) / (ν₀ + ν₁ * s)) ^ (1 + (1 : ℝ)) =
      (ν₀ + ν₁ * ξ₀) ^ 2 * Real.log ((ν₀ + ν₁ * β) / (ν₀ + ν₁ * α)) / ν₁ := by
  have hαpos : 0 < ν₀ + ν₁ * α := hpos α (Set.left_mem_Icc.mpr hab.le)
  have hβpos : 0 < ν₀ + ν₁ * β := hpos β (Set.right_mem_Icc.mpr hab.le)
  have hcongr :
      ∫ s in α..β, (ν₀ + ν₁ * s) * ((ν₀ + ν₁ * ξ₀) / (ν₀ + ν₁ * s)) ^ (1 + (1 : ℝ)) =
        (ν₀ + ν₁ * ξ₀) ^ 2 * ∫ s in α..β, (ν₀ + ν₁ * s)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hs
    have hspos : 0 < ν₀ + ν₁ * s := hpos s hs
    rw [show (1 + (1 : ℝ)) = (2 : ℕ) by norm_num, Real.rpow_natCast, div_pow]
    field_simp
  have hderiv : ∀ s ∈ [[α, β]],
      HasDerivAt (fun t ↦ Real.log (ν₀ + ν₁ * t) / ν₁) ((ν₀ + ν₁ * s)⁻¹) s := fun s hs ↦ by
    rw [Set.uIcc_of_le hab.le] at hs
    convert ((hasDerivAt_affine ν₀ ν₁ s).log (hpos s hs).ne').div_const ν₁ using 1
    field_simp
  have hcont : ContinuousOn (fun s ↦ (ν₀ + ν₁ * s)⁻¹) [[α, β]] := by
    rw [Set.uIcc_of_le hab.le]
    exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.inv₀
      fun s hs ↦ (hpos s hs).ne'
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    ← sub_div, ← Real.log_div hβpos.ne' hαpos.ne']
  ring

/-! ### Logarithmic example on `[0, 1]` -/

/-- Smooth function `a(t) = (t + 1) * log 2` on `[0, 1]`. -/
@[expose] noncomputable def log2A : SmoothIcc 0 1 :=
  SmoothIcc.ofContDiff (f := fun t : ℝ ↦ (t + 1) * Real.log 2)
    ((contDiff_id.add contDiff_const).mul contDiff_const)

theorem log2A_def :
    ⇑log2A = fun t : Set.Icc (0 : ℝ) 1 ↦ ((t : ℝ) + 1) * Real.log 2 := rfl

@[simp]
theorem log2A_apply (t : Set.Icc (0 : ℝ) 1) : log2A t = ((t : ℝ) + 1) * Real.log 2 := rfl

theorem log2A_extend_of_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    log2A.extend t = (t + 1) * Real.log 2 :=
  SmoothIcc.ofContDiff_extend_of_mem 0 1 _ ht

/-- Smooth function `b = -log2A` on `[0, 1]`. -/
@[expose] noncomputable def log2B : SmoothIcc 0 1 := -log2A

theorem log2B_def : log2B = -log2A := rfl

@[simp]
theorem log2B_apply (t : Set.Icc (0 : ℝ) 1) : log2B t = -(((t : ℝ) + 1) * Real.log 2) := rfl

theorem log2B_extend_of_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    log2B.extend t = -((t + 1) * Real.log 2) := by
  rw [log2B_def, SmoothIcc.extend_neg, Pi.neg_apply, log2A_extend_of_mem ht]

private theorem separable_AB_of_deriv_mul_eq_smul (a b c : SmoothIcc 0 1) {μ : ℝ}
    (hbc : (b * c).deriv zero_lt_one = (-μ) • c) {x : SmoothIcc 0 1}
    (hx : x ∈ zeroBoundarySubmodule 0 1) :
    (integralKernelOp zero_lt_one (SmoothIccSq.separable a c) ∘ₗ mulDiffOp zero_lt_one b) x =
      μ • integralKernelOp zero_lt_one (SmoothIccSq.separable a c) x := by
  have hx0 := mem_zeroBoundarySubmodule_iff.mp hx
  refine SmoothIcc.ext_extend fun t _ ↦ ?_
  rw [integralKernelOp_mulDiffOp_extend_kernel, hx0.1, hx0.2, mulRightKernel_separable,
    SmoothIccSq.partialDerivSnd_separable, hbc]
  simp only [mul_zero, sub_zero, zero_sub, SmoothIcc.extend_smul, Pi.smul_apply, smul_eq_mul,
    SmoothIccSq.separable_extend]
  have hcongr :
      ∫ s in (0 : ℝ)..1, (a.extend t * (-μ * c.extend s)) * x.extend s =
        ∫ s in (0 : ℝ)..1, (-μ * a.extend t) * (c.extend s * x.extend s) :=
    intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hcongr, intervalIntegral.integral_const_mul, integralKernelOp_separable_extend]
  ring

private theorem separable_BA_of_deriv_eq_const (a b c : SmoothIcc 0 1) {r κ : ℝ}
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, b.extend t = r * a.extend t)
    (ha' : a.deriv zero_lt_one = SmoothIcc.const 0 1 κ) (x : SmoothIcc 0 1) :
    (mulDiffOp zero_lt_one b ∘ₗ integralKernelOp zero_lt_one (SmoothIccSq.separable a c)) x =
      (r * κ) • integralKernelOp zero_lt_one (SmoothIccSq.separable a c) x := by
  refine SmoothIcc.ext_extend fun t ht ↦ ?_
  rw [LinearMap.comp_apply, mulDiffOp_integralKernelOp_extend,
    SmoothIccSq.partialDerivFst_separable, ha']
  simp only [SmoothIccSq.separable_extend, SmoothIcc.const_extend_of_mem _ ht, mul_assoc,
    intervalIntegral.integral_const_mul, SmoothIcc.extend_smul, Pi.smul_apply, smul_eq_mul]
  rw [integralKernelOp_separable_extend, hb t ht]
  ring

/-- Smooth function `c(s) = 1 / ((log 2)^2 * (s + 1)^2)` on `[0, 1]`. -/
@[expose] noncomputable def log2C : SmoothIcc 0 1 :=
  SmoothIcc.ofContDiffOn
    (f := fun s : ℝ ↦ 1 / ((Real.log 2) ^ 2 * (s + 1) ^ 2))
    (by
      refine contDiffOn_const.div
        (contDiff_const.mul ((contDiff_id.add contDiff_const).pow 2)).contDiffOn fun s hs ↦ ?_
      exact mul_ne_zero (pow_ne_zero 2 (Real.log_pos one_lt_two).ne')
        (pow_ne_zero 2 (by linarith [hs.1])))

theorem log2C_def :
    ⇑log2C = fun s : Set.Icc (0 : ℝ) 1 ↦ 1 / ((Real.log 2) ^ 2 * ((s : ℝ) + 1) ^ 2) := rfl

@[simp]
theorem log2C_apply (s : Set.Icc (0 : ℝ) 1) :
    log2C s = 1 / ((Real.log 2) ^ 2 * ((s : ℝ) + 1) ^ 2) := rfl

theorem log2C_extend_of_mem {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    log2C.extend s = 1 / ((Real.log 2) ^ 2 * (s + 1) ^ 2) :=
  SmoothIcc.ofContDiffOn_extend_of_mem _ hs

/-- Logarithmic example on `[0, 1]`: `a`, `b`, `c` are nonzero, `∫ a c = 1`, `A ^ n = A`,
`A (B x) = (-log 2) • A x = B (A ^ n x)` for all `1 ≤ n` and `x ∈ zeroBoundarySubmodule 0 1`. -/
theorem ex_log2_ab_eq_ban :
    let k := SmoothIccSq.separable log2A log2C
    let A := integralKernelOp zero_lt_one k
    let B := mulDiffOp zero_lt_one log2B
    (log2A ≠ 0 ∧ log2B ≠ 0 ∧ log2C ≠ 0) ∧
      (∫ s in (0 : ℝ)..1, log2A.extend s * log2C.extend s = 1) ∧
      (∀ {n : ℕ}, 1 ≤ n → A ^ n = A) ∧
      (∀ x ∈ zeroBoundarySubmodule 0 1, (A ∘ₗ B) x = (-Real.log 2) • A x) ∧
      (∀ x : SmoothIcc 0 1, (B ∘ₗ A) x = (-Real.log 2) • A x) ∧
      (∀ {n : ℕ}, 1 ≤ n → ∀ x ∈ zeroBoundarySubmodule 0 1, (A ∘ₗ B) x = (B ∘ₗ A ^ n) x) := by
  intro k A B
  have hlog_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ha_ne : log2A ≠ 0 := fun h ↦ by
    have hv : log2A.extend 0 = 0 := by rw [h, SmoothIcc.extend_zero, Pi.zero_apply]
    rw [log2A_extend_of_mem h0, zero_add, one_mul] at hv
    exact hlog_ne hv
  have hb_ne : log2B ≠ 0 := fun h ↦ ha_ne (by simpa [log2B_def] using h)
  have hc_ne : log2C ≠ 0 := fun h ↦ by
    have hv : log2C.extend 0 = 0 := by rw [h, SmoothIcc.extend_zero, Pi.zero_apply]
    rw [log2C_extend_of_mem h0, zero_add, one_pow, mul_one, one_div, inv_eq_zero,
      sq_eq_zero_iff] at hv
    exact hlog_ne hv
  have hQ : ∫ s in (0 : ℝ)..1, log2A.extend s * log2C.extend s = 1 := by
    have hcongr :
        ∫ s in (0 : ℝ)..1, log2A.extend s * log2C.extend s =
          ∫ s in (0 : ℝ)..1, (Real.log 2)⁻¹ * (s + 1)⁻¹ := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hs1 : s + 1 ≠ 0 := by linarith [hs.1]
      rw [log2A_extend_of_mem hs, log2C_extend_of_mem hs]
      field_simp
    have hderiv : ∀ s ∈ [[(0 : ℝ), 1]],
        HasDerivAt (fun u ↦ (Real.log 2)⁻¹ * Real.log (u + 1))
          ((Real.log 2)⁻¹ * (s + 1)⁻¹) s := fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      simpa using ((hasDerivAt_add_const_real 1 s).log (by linarith [hs.1])).const_mul
        (Real.log 2)⁻¹
    have hcont : ContinuousOn (fun s : ℝ ↦ (Real.log 2)⁻¹ * (s + 1)⁻¹) [[(0 : ℝ), 1]] := by
      rw [Set.uIcc_of_le zero_le_one]
      exact continuousOn_const.mul ((continuous_id.add continuous_const).continuousOn.inv₀
        fun s hs ↦ by simp only [Pi.add_apply, id_eq]; linarith [hs.1])
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    norm_num [Real.log_one]
  have hpow : ∀ {n : ℕ}, 1 ≤ n → A ^ n = A := fun {n} hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_integralKernelOp_separable zero_lt_one log2A log2C m, hQ, one_pow, one_smul]
  have hbc_deriv : (log2B * log2C).deriv zero_lt_one = (- -Real.log 2) • log2C := by
    rw [neg_neg]
    refine SmoothIcc.ext_extend fun s hs ↦ ?_
    have heq : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        (log2B * log2C).extend u = -(Real.log 2)⁻¹ * (u + 1)⁻¹ := fun u hu ↦ by
      have hu1 : u + 1 ≠ 0 := by linarith [hu.1]
      rw [SmoothIcc.extend_mul, Pi.mul_apply, log2B_extend_of_mem hu, log2C_extend_of_mem hu]
      field_simp
    have hds : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ -(Real.log 2)⁻¹ * (t + 1)⁻¹)
          (Real.log 2 * log2C.extend u) u := fun u hu ↦ by
      have hu1 : u + 1 ≠ 0 := by linarith [hu.1]
      have hinv := ((hasDerivAt_add_const_real 1 u).inv hu1).const_mul (-(Real.log 2)⁻¹)
      rw [log2C_extend_of_mem hu]
      convert hinv using 1; field_simp
    rw [deriv_extend_of_eqOn zero_lt_one (log2B * log2C) heq hds hs,
      SmoothIcc.extend_smul, Pi.smul_apply, smul_eq_mul]
  have hAB : ∀ x ∈ zeroBoundarySubmodule 0 1, (A ∘ₗ B) x = (-Real.log 2) • A x := fun x hx ↦
    separable_AB_of_deriv_mul_eq_smul log2A log2B log2C hbc_deriv hx
  have ha_deriv : log2A.deriv zero_lt_one = SmoothIcc.const 0 1 (Real.log 2) := by
    refine SmoothIcc.ext_extend fun t ht ↦ ?_
    have hds : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun v ↦ (v + 1) * Real.log 2) (Real.log 2) u := fun u _ ↦ by
      simpa using (hasDerivAt_add_const_real 1 u).mul_const (Real.log 2)
    rw [deriv_extend_of_eqOn zero_lt_one log2A (fun u hu ↦ log2A_extend_of_mem hu) hds ht,
      SmoothIcc.const_extend_of_mem _ ht]
  have hBA : ∀ x : SmoothIcc 0 1, (B ∘ₗ A) x = (-Real.log 2) • A x := fun x ↦ by
    rw [show (-Real.log 2) = (-1 : ℝ) * Real.log 2 by ring]
    exact separable_BA_of_deriv_eq_const log2A log2B log2C
      (fun t ht ↦ by rw [log2B_extend_of_mem ht, log2A_extend_of_mem ht]; ring) ha_deriv x
  refine ⟨⟨ha_ne, hb_ne, hc_ne⟩, hQ, hpow, hAB, hBA, fun {n} hn x hx ↦ ?_⟩
  rw [LinearMap.comp_apply, hpow hn, ← LinearMap.comp_apply]
  exact (hAB x hx).trans (hBA x).symm

/-! ### Parametric affine example and defect remark on `[0, 1]` -/

/-- Affine coefficient `a(t) = t / 2 + γ₀` on `[0, 1]`. -/
@[expose] noncomputable def affineParamA (γ₀ : ℝ) : SmoothIcc 0 1 :=
  SmoothIcc.ofContDiff (f := fun t : ℝ ↦ t / 2 + γ₀)
    ((contDiff_id.div_const 2).add contDiff_const)

theorem affineParamA_def (γ₀ : ℝ) :
    ⇑(affineParamA γ₀) = fun t : Set.Icc (0 : ℝ) 1 ↦ (t : ℝ) / 2 + γ₀ := rfl

@[simp]
theorem affineParamA_apply (γ₀ : ℝ) (t : Set.Icc (0 : ℝ) 1) :
    affineParamA γ₀ t = (t : ℝ) / 2 + γ₀ := rfl

theorem affineParamA_extend_of_mem (γ₀ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (affineParamA γ₀).extend t = t / 2 + γ₀ :=
  SmoothIcc.ofContDiff_extend_of_mem 0 1 _ ht

/-- Scaled affine coefficient `b = lam • a` on `[0, 1]`. -/
@[expose] noncomputable def affineParamB (γ₀ lam : ℝ) : SmoothIcc 0 1 :=
  lam • affineParamA γ₀

theorem affineParamB_def (γ₀ lam : ℝ) :
    affineParamB γ₀ lam = lam • affineParamA γ₀ := rfl

@[simp]
theorem affineParamB_apply (γ₀ lam : ℝ) (t : Set.Icc (0 : ℝ) 1) :
    affineParamB γ₀ lam t = lam * ((t : ℝ) / 2 + γ₀) := rfl

theorem affineParamB_extend_of_mem (γ₀ lam : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (affineParamB γ₀ lam).extend t = lam * (t / 2 + γ₀) := by
  rw [affineParamB_def, SmoothIcc.extend_smul, Pi.smul_apply, smul_eq_mul,
    affineParamA_extend_of_mem γ₀ ht]

private theorem add_two_mul_ne_zero_of_Icc {γ₀ s : ℝ} (hγ : 0 < γ₀ ∨ γ₀ < -1 / 2)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : s + 2 * γ₀ ≠ 0 := by
  rcases hγ with hpos | hneg <;> linarith [hs.1, hs.2]

/-- Rational kernel factor `c(s) = (ξ₀ + 2 * γ₀) ^ 3 / (s + 2 * γ₀) ^ 3` on `[0, 1]`. -/
@[expose] noncomputable def affineParamC {γ₀ : ℝ} (hγ : 0 < γ₀ ∨ γ₀ < -1 / 2) (ξ₀ : ℝ) :
    SmoothIcc 0 1 :=
  SmoothIcc.ofContDiffOn
    (f := fun s : ℝ ↦ (ξ₀ + 2 * γ₀) ^ 3 / (s + 2 * γ₀) ^ 3)
    (contDiffOn_const.div ((contDiff_id.add contDiff_const).pow 3).contDiffOn
      fun s hs ↦ pow_ne_zero 3 (by rcases hγ with hpos | hneg <;> linarith [hs.1, hs.2]))

theorem affineParamC_def {γ₀ : ℝ} (hγ : 0 < γ₀ ∨ γ₀ < -1 / 2) (ξ₀ : ℝ) :
    ⇑(affineParamC hγ ξ₀) =
      fun s : Set.Icc (0 : ℝ) 1 ↦ (ξ₀ + 2 * γ₀) ^ 3 / ((s : ℝ) + 2 * γ₀) ^ 3 := rfl

@[simp]
theorem affineParamC_apply {γ₀ : ℝ} (hγ : 0 < γ₀ ∨ γ₀ < -1 / 2) (ξ₀ : ℝ)
    (s : Set.Icc (0 : ℝ) 1) :
    affineParamC hγ ξ₀ s = (ξ₀ + 2 * γ₀) ^ 3 / ((s : ℝ) + 2 * γ₀) ^ 3 := rfl

theorem affineParamC_extend_of_mem {γ₀ : ℝ} (hγ : 0 < γ₀ ∨ γ₀ < -1 / 2) (ξ₀ : ℝ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (affineParamC hγ ξ₀).extend s = (ξ₀ + 2 * γ₀) ^ 3 / (s + 2 * γ₀) ^ 3 :=
  SmoothIcc.ofContDiffOn_extend_of_mem _ hs

/-- Inner product scalar `φ(γ₀, ξ₀) = (ξ₀ + 2 * γ₀) ^ 3 / (4 * γ₀ * (2 * γ₀ + 1))`. -/
@[expose] noncomputable def affineParamPhi (γ₀ ξ₀ : ℝ) : ℝ :=
  (ξ₀ + 2 * γ₀) ^ 3 / (4 * γ₀ * (2 * γ₀ + 1))

theorem affineParamPhi_def :
    affineParamPhi = fun γ₀ ξ₀ : ℝ ↦ (ξ₀ + 2 * γ₀) ^ 3 / (4 * γ₀ * (2 * γ₀ + 1)) := rfl

@[simp]
theorem affineParamPhi_apply (γ₀ ξ₀ : ℝ) :
    affineParamPhi γ₀ ξ₀ = (ξ₀ + 2 * γ₀) ^ 3 / (4 * γ₀ * (2 * γ₀ + 1)) := rfl

private theorem affineParam_inner {γ₀ : ℝ} (hγ : 0 < γ₀ ∨ γ₀ < -1 / 2) (ξ₀ : ℝ) :
    ∫ s in (0 : ℝ)..1, (affineParamA γ₀).extend s * (affineParamC hγ ξ₀).extend s =
      affineParamPhi γ₀ ξ₀ := by
  have hγ₀ : γ₀ ≠ 0 := by rcases hγ with h | h <;> linarith
  have h2γ : 2 * γ₀ + 1 ≠ 0 := by rcases hγ with h | h <;> linarith
  have hcongr :
      ∫ s in (0 : ℝ)..1, (affineParamA γ₀).extend s * (affineParamC hγ ξ₀).extend s =
        ∫ s in (0 : ℝ)..1, ((ξ₀ + 2 * γ₀) ^ 3 / 2) * ((s + 2 * γ₀) ^ 2)⁻¹ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hne := add_two_mul_ne_zero_of_Icc hγ hs
    rw [affineParamA_extend_of_mem γ₀ hs, affineParamC_extend_of_mem hγ ξ₀ hs]
    field_simp
  have hderiv : ∀ s ∈ [[(0 : ℝ), 1]],
      HasDerivAt (fun u ↦ -((ξ₀ + 2 * γ₀) ^ 3 / 2) * (u + 2 * γ₀)⁻¹)
        (((ξ₀ + 2 * γ₀) ^ 3 / 2) * ((s + 2 * γ₀) ^ 2)⁻¹) s := fun s hs ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hinv := ((hasDerivAt_add_const_real (2 * γ₀) s).inv
      (add_two_mul_ne_zero_of_Icc hγ hs)).const_mul (-((ξ₀ + 2 * γ₀) ^ 3 / 2))
    convert hinv using 1; ring
  have hcont :
      ContinuousOn (fun s : ℝ ↦ ((ξ₀ + 2 * γ₀) ^ 3 / 2) * ((s + 2 * γ₀) ^ 2)⁻¹)
        [[(0 : ℝ), 1]] := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (((continuous_id.add continuous_const).pow 2).continuousOn.inv₀
      fun s hs ↦ pow_ne_zero 2 (add_two_mul_ne_zero_of_Icc hγ hs))
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    affineParamPhi_apply]
  have h1 : (1 + 2 * γ₀ : ℝ) ≠ 0 := by intro h; apply h2γ; linarith
  field_simp; ring

private theorem affineParam_AB {γ₀ : ℝ} (hγ : 0 < γ₀ ∨ γ₀ < -1 / 2) (lam ξ₀ : ℝ) :
    ∀ x ∈ zeroBoundarySubmodule 0 1,
      (integralKernelOp zero_lt_one (SmoothIccSq.separable (affineParamA γ₀) (affineParamC hγ ξ₀))
        ∘ₗ mulDiffOp zero_lt_one (affineParamB γ₀ lam)) x =
        lam • integralKernelOp zero_lt_one
          (SmoothIccSq.separable (affineParamA γ₀) (affineParamC hγ ξ₀)) x := by
  intro x hx
  have hbc_deriv :
      (affineParamB γ₀ lam * affineParamC hγ ξ₀).deriv zero_lt_one =
        (-lam) • affineParamC hγ ξ₀ := by
    refine SmoothIcc.ext_extend fun s hs ↦ ?_
    have heq : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        (affineParamB γ₀ lam * affineParamC hγ ξ₀).extend u =
          (lam * (ξ₀ + 2 * γ₀) ^ 3 / 2) * ((u + 2 * γ₀) ^ 2)⁻¹ := fun u hu ↦ by
      have hne := add_two_mul_ne_zero_of_Icc hγ hu
      rw [SmoothIcc.extend_mul, Pi.mul_apply, affineParamB_extend_of_mem γ₀ lam hu,
        affineParamC_extend_of_mem hγ ξ₀ hu]
      field_simp
    have hds : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ (lam * (ξ₀ + 2 * γ₀) ^ 3 / 2) * ((t + 2 * γ₀) ^ 2)⁻¹)
          (-lam * (affineParamC hγ ξ₀).extend u) u := fun u hu ↦ by
      have hne := add_two_mul_ne_zero_of_Icc hγ hu
      have hinner : HasDerivAt (fun t : ℝ ↦ (t + 2 * γ₀) ^ 2) (2 * (u + 2 * γ₀)) u := by
        convert (hasDerivAt_add_const_real (2 * γ₀) u).pow 2 using 1; ring
      have hinv := (hinner.inv (pow_ne_zero 2 hne)).const_mul (lam * (ξ₀ + 2 * γ₀) ^ 3 / 2)
      rw [affineParamC_extend_of_mem hγ ξ₀ hu]
      convert hinv using 1; field_simp
    rw [deriv_extend_of_eqOn zero_lt_one _ heq hds hs, SmoothIcc.extend_smul, Pi.smul_apply,
      smul_eq_mul]
  exact separable_AB_of_deriv_mul_eq_smul (affineParamA γ₀) (affineParamB γ₀ lam)
    (affineParamC hγ ξ₀) hbc_deriv hx

private theorem affineParamA_deriv (γ₀ : ℝ) :
    (affineParamA γ₀).deriv zero_lt_one = SmoothIcc.const 0 1 (1 / 2) := by
  refine SmoothIcc.ext_extend fun t ht ↦ ?_
  have hds : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun v ↦ v / 2 + γ₀) (1 / 2) u := fun u _ ↦ by
    have h : HasDerivAt (fun v : ℝ ↦ v / 2 + γ₀) (1 / 2 + 0) u :=
      ((hasDerivAt_id u).div_const 2).add (hasDerivAt_const u γ₀)
    rwa [add_zero] at h
  rw [deriv_extend_of_eqOn zero_lt_one _ (fun u hu ↦ affineParamA_extend_of_mem γ₀ hu) hds ht,
    SmoothIcc.const_extend_of_mem _ ht]

private theorem affineParam_BA {γ₀ : ℝ} (hγ : 0 < γ₀ ∨ γ₀ < -1 / 2) (lam ξ₀ : ℝ) :
    ∀ x : SmoothIcc 0 1,
      (mulDiffOp zero_lt_one (affineParamB γ₀ lam) ∘ₗ
        integralKernelOp zero_lt_one
          (SmoothIccSq.separable (affineParamA γ₀) (affineParamC hγ ξ₀))) x =
        (lam / 2) • integralKernelOp zero_lt_one
          (SmoothIccSq.separable (affineParamA γ₀) (affineParamC hγ ξ₀)) x := fun x ↦ by
  rw [show lam / 2 = lam * (1 / 2) by ring]
  exact separable_BA_of_deriv_eq_const (affineParamA γ₀) (affineParamB γ₀ lam)
    (affineParamC hγ ξ₀)
    (fun t ht ↦ by rw [affineParamB_extend_of_mem γ₀ lam ht, affineParamA_extend_of_mem γ₀ ht])
    (affineParamA_deriv γ₀) x

/-- Parametric affine example on `[0, 1]`: evaluation of the inner product, `ABx = λ • Ax`,
`BAx = (λ / 2) • Ax`, `A ^ m = φ ^ (m - 1) • A`, difference formula for `ABx - B(A^2 x)`, and
sufficient condition for `ABx = B(A^2 x)` on `zeroBoundarySubmodule 0 1`. -/
theorem ex_affine_abba2 {γ₀ : ℝ} (hγ : 0 < γ₀ ∨ γ₀ < -1 / 2) (lam ξ₀ : ℝ) :
    let a := affineParamA γ₀
    let b := affineParamB γ₀ lam
    let c := affineParamC hγ ξ₀
    let k := SmoothIccSq.separable a c
    let A := integralKernelOp zero_lt_one k
    let B := mulDiffOp zero_lt_one b
    let φ := affineParamPhi γ₀ ξ₀
    (∫ s in (0 : ℝ)..1, a.extend s * c.extend s = φ) ∧
      (∀ x ∈ zeroBoundarySubmodule 0 1, (A ∘ₗ B) x = lam • A x) ∧
      (∀ x : SmoothIcc 0 1, (B ∘ₗ A) x = (lam / 2) • A x) ∧
      (∀ {m : ℕ}, 1 ≤ m → A ^ m = φ ^ (m - 1) • A) ∧
      (∀ x ∈ zeroBoundarySubmodule 0 1, (A ∘ₗ B) x - (B ∘ₗ A ^ 2) x = (lam / 2 * (2 - φ)) • A x) ∧
      ((2 * γ₀ + ξ₀) ^ 3 = 8 * γ₀ * (1 + 2 * γ₀) →
        ∀ x ∈ zeroBoundarySubmodule 0 1, (A ∘ₗ B) x = (B ∘ₗ A ^ 2) x) := by
  intro a b c k A B φ
  have hQ := affineParam_inner hγ ξ₀
  have hAB := affineParam_AB hγ lam ξ₀
  have hBA := affineParam_BA hγ lam ξ₀
  have hpow : ∀ {m : ℕ}, 1 ≤ m → A ^ m = φ ^ (m - 1) • A := fun {m} hm ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [pow_integralKernelOp_separable zero_lt_one a c j, hQ, Nat.add_sub_cancel]
  have hdiff : ∀ x ∈ zeroBoundarySubmodule 0 1,
      (A ∘ₗ B) x - (B ∘ₗ A ^ 2) x = (lam / 2 * (2 - φ)) • A x := fun x hx ↦ by
    have hA2 : A ^ 2 = φ • A := by simpa using hpow (by decide : 1 ≤ 2)
    rw [hAB x hx, LinearMap.comp_apply, hA2, LinearMap.smul_apply, map_smul, ← LinearMap.comp_apply,
      hBA x, smul_smul, ← sub_smul]
    congr 1; ring
  refine ⟨hQ, hAB, hBA, hpow, hdiff, fun heq x hx ↦ ?_⟩
  have hγ₀ : γ₀ ≠ 0 := by rcases hγ with h | h <;> linarith
  have h2γ : 2 * γ₀ + 1 ≠ 0 := by rcases hγ with h | h <;> linarith
  have hφ2 : φ = 2 := by
    dsimp only [φ, affineParamPhi]
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) hγ₀) h2γ)]
    linear_combination heq
  have hd := hdiff x hx
  rw [hφ2, sub_self, mul_zero, zero_smul] at hd
  exact sub_eq_zero.mp hd

/-- Defect identity and `iff` characterization for the parametric affine operators on `[0, 1]`. -/
theorem remark_affine_defect {γ₀ : ℝ} (hγ : 0 < γ₀ ∨ γ₀ < -1 / 2) (lam ξ₀ : ℝ) :
    let a := affineParamA γ₀
    let b := affineParamB γ₀ lam
    let c := affineParamC hγ ξ₀
    let k := SmoothIccSq.separable a c
    let A := integralKernelOp zero_lt_one k
    let B := mulDiffOp zero_lt_one b
    let φ := affineParamPhi γ₀ ξ₀
    (∀ (δ : ℝ) {m : ℕ}, 1 ≤ m → ∀ x ∈ zeroBoundarySubmodule 0 1,
      (A ∘ₗ B) x - δ • (B ∘ₗ A ^ m) x = ((1 - φ ^ (m - 1) / 2 * δ) * lam) • A x) ∧
      (lam ≠ 0 → ξ₀ + 2 * γ₀ ≠ 0 →
        ((∀ x ∈ zeroBoundarySubmodule 0 1, (A ∘ₗ B) x = (B ∘ₗ A ^ 2) x) ↔
          (2 * γ₀ + ξ₀) ^ 3 = 8 * γ₀ * (1 + 2 * γ₀))) := by
  intro a b c k A B φ
  obtain ⟨_, hAB, hBA, hpow, hdiff, hsuff⟩ := ex_affine_abba2 hγ lam ξ₀
  constructor
  · intro δ m hm x hx
    rw [hAB x hx, LinearMap.comp_apply, hpow hm, LinearMap.smul_apply, map_smul,
      ← LinearMap.comp_apply, hBA x, smul_smul, smul_smul, ← sub_smul]
    congr 1; ring
  · intro hlam hξ
    refine ⟨fun hcomm ↦ ?_, hsuff⟩
    let x₀ : SmoothIcc 0 1 := SmoothIcc.ofContDiff (f := fun s : ℝ ↦ s * (1 - s))
      (contDiff_id.mul (contDiff_const.sub contDiff_id))
    have hx₀ : x₀ ∈ zeroBoundarySubmodule 0 1 := by
      rw [mem_zeroBoundarySubmodule_iff]; simp [x₀]
    have hAx₀ : A x₀ ≠ 0 := by
      have ha0 : a.extend 0 ≠ 0 := by
        rw [affineParamA_extend_of_mem γ₀ ⟨le_rfl, zero_le_one⟩]
        rcases hγ with h | h <;> linarith
      have hint_base_ne : ∫ s in (0 : ℝ)..1, ((s + 2 * γ₀) ^ 3)⁻¹ * x₀.extend s ≠ 0 := by
        rcases hγ with hpos | hneg
        · have hcont : ContinuousOn (fun s : ℝ ↦ ((s + 2 * γ₀) ^ 3)⁻¹ * x₀.extend s)
              (Set.Icc 0 1) :=
            (((continuous_id.add continuous_const).pow 3).continuousOn.inv₀ fun s hs ↦
              pow_ne_zero 3 (by simp only [Pi.add_apply, id_eq]; linarith [hs.1])).mul
              x₀.continuousOn_extend
          have hnonneg : ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ ((s + 2 * γ₀) ^ 3)⁻¹ * x₀.extend s := by
            intro s hs
            rw [SmoothIcc.ofContDiff_extend_of_mem 0 1 _ (Set.Ioc_subset_Icc_self hs)]
            exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (by linarith [hs.1]) 3))
              (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2))
          have hmid : (0 : ℝ) < (((1 / 2 : ℝ) + 2 * γ₀) ^ 3)⁻¹ * x₀.extend (1 / 2) := by
            rw [SmoothIcc.ofContDiff_extend_of_mem 0 1 _ ⟨by norm_num, by norm_num⟩]
            exact mul_pos (inv_pos.mpr (pow_pos (by linarith) 3)) (by norm_num)
          exact (intervalIntegral.integral_pos zero_lt_one hcont hnonneg
            ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hmid⟩).ne'
        · have hcont : ContinuousOn (fun s : ℝ ↦ -(((s + 2 * γ₀) ^ 3)⁻¹ * x₀.extend s))
              (Set.Icc 0 1) :=
            ((((continuous_id.add continuous_const).pow 3).continuousOn.inv₀ fun s hs ↦
              pow_ne_zero 3 (by simp only [Pi.add_apply, id_eq]; linarith [hs.2])).mul
              x₀.continuousOn_extend).neg
          have hnonneg : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
              0 ≤ -(((s + 2 * γ₀) ^ 3)⁻¹ * x₀.extend s) := by
            intro s hs
            rw [SmoothIcc.ofContDiff_extend_of_mem 0 1 _ (Set.Ioc_subset_Icc_self hs)]
            have hcube_neg : (s + 2 * γ₀) ^ 3 < 0 := Odd.pow_neg (by decide) (by linarith [hs.2])
            have hx_nn : 0 ≤ s * (1 - s) := mul_nonneg hs.1.le (sub_nonneg.mpr hs.2)
            exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
              (inv_nonpos.mpr hcube_neg.le) hx_nn)
          have hmid : (0 : ℝ) < -((((1 / 2 : ℝ) + 2 * γ₀) ^ 3)⁻¹ * x₀.extend (1 / 2)) := by
            rw [SmoothIcc.ofContDiff_extend_of_mem 0 1 _ ⟨by norm_num, by norm_num⟩]
            have hcube_neg : ((1 / 2 : ℝ) + 2 * γ₀) ^ 3 < 0 :=
              Odd.pow_neg (by decide) (by linarith)
            exact neg_pos.mpr (mul_neg_of_neg_of_pos (inv_lt_zero.mpr hcube_neg) (by norm_num))
          have hpos_neg : 0 < ∫ s in (0 : ℝ)..1, -(((s + 2 * γ₀) ^ 3)⁻¹ * x₀.extend s) :=
            intervalIntegral.integral_pos zero_lt_one hcont hnonneg
              ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hmid⟩
          rw [intervalIntegral.integral_neg] at hpos_neg
          linarith
      have hint_eq : ∫ s in (0 : ℝ)..1, c.extend s * x₀.extend s =
          (ξ₀ + 2 * γ₀) ^ 3 * ∫ s in (0 : ℝ)..1, ((s + 2 * γ₀) ^ 3)⁻¹ * x₀.extend s := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hs
        rw [affineParamC_extend_of_mem hγ ξ₀ hs]
        ring
      have hint_ne : ∫ s in (0 : ℝ)..1, c.extend s * x₀.extend s ≠ 0 := by
        rw [hint_eq]
        exact mul_ne_zero (pow_ne_zero 3 hξ) hint_base_ne
      intro hA0
      have hv : (A x₀).extend 0 = 0 := by rw [hA0, SmoothIcc.extend_zero, Pi.zero_apply]
      rw [integralKernelOp_separable_extend] at hv
      exact (mul_ne_zero ha0 hint_ne) hv
    have hd := hdiff x₀ hx₀
    rw [hcomm x₀ hx₀, sub_self] at hd
    have hcoeff : lam / 2 * (2 - φ) = 0 := (smul_eq_zero.mp hd.symm).resolve_right hAx₀
    have hφ2 : φ = 2 := by
      have h2φ : 2 - φ = 0 := (mul_eq_zero.mp hcoeff).resolve_left (div_ne_zero hlam (by norm_num))
      linarith
    have hγ₀ : γ₀ ≠ 0 := by rcases hγ with h | h <;> linarith
    have h2γ : 2 * γ₀ + 1 ≠ 0 := by rcases hγ with h | h <;> linarith
    dsimp only [φ, affineParamPhi] at hφ2
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) hγ₀) h2γ)] at hφ2
    linear_combination hφ2

/-- Operator-nonvanishing form of the parametric affine `ABx = BA^2 x` characterization: when
`lam ≠ 0` and `A ≠ 0`, `ABx = BA^2 x` holds for all `x ∈ zeroBoundarySubmodule 0 1` if and only if
`(2 * γ₀ + ξ₀) ^ 3 = 8 * γ₀ * (1 + 2 * γ₀)`. -/
theorem remark_affine_defect_of_op_ne_zero {γ₀ : ℝ} (hγ : 0 < γ₀ ∨ γ₀ < -1 / 2)
    {lam : ℝ} (hlam : lam ≠ 0) (ξ₀ : ℝ) :
    let A := integralKernelOp zero_lt_one
      (SmoothIccSq.separable (affineParamA γ₀) (affineParamC hγ ξ₀))
    let B := mulDiffOp zero_lt_one (affineParamB γ₀ lam)
    A ≠ 0 →
      ((∀ x ∈ zeroBoundarySubmodule 0 1, (A ∘ₗ B) x = (B ∘ₗ A ^ 2) x) ↔
        (2 * γ₀ + ξ₀) ^ 3 = 8 * γ₀ * (1 + 2 * γ₀)) := by
  intro A B hA
  have hξ : ξ₀ + 2 * γ₀ ≠ 0 := by
    intro h0
    have hc0 : affineParamC hγ ξ₀ = 0 := SmoothIcc.ext_extend fun s hs ↦ by
      rw [affineParamC_extend_of_mem hγ ξ₀ hs, h0, zero_pow (by norm_num), zero_div,
        SmoothIcc.extend_zero, Pi.zero_apply]
    have hk0 : SmoothIccSq.separable (affineParamA γ₀) (affineParamC hγ ξ₀) = 0 :=
      SmoothIccSq.ext_extend fun _ _ _ _ ↦ by simp [hc0]
    exact hA (by simp [A, hk0])
  exact (remark_affine_defect hγ lam ξ₀).2 hlam hξ

private theorem exp_one_lt_four : Real.exp 1 < 4 := by
  have h1 : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  have h2 : (1 / 4 : ℝ) < Real.exp (-1) := by
    calc
      (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ < Real.exp (-1 / 2) * Real.exp (-1 / 2) :=
        mul_lt_mul'' h1 h1 (by norm_num) (by norm_num)
      _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  have h3 := mul_lt_mul_of_pos_right h2 (Real.exp_pos 1)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
  linarith

/-- Counterexample refuting the squared-denominator typo `c(s) = (ξ₀ + 2 * γ₀)^3 / (s + 2 * γ₀)^2`
(`main.tex` line 889 vs exponent `3` on line 894): at `γ₀ = 1 / 2`, `ξ₀ = 1`, `lam = 1`, the
compatibility relation `(2 * γ₀ + ξ₀)^3 = 8 * γ₀ * (1 + 2 * γ₀)` holds, yet `∫_0^1 a * c_sq ≠ 2`
and `A_sq (B x₀) ≠ B (A_sq ^ 2 x₀)` for `x₀(s) = s * (1 - s) ∈ zeroBoundarySubmodule 0 1`. -/
theorem ex_affine_abba2_sq_denom_counterexample :
    let γ₀ : ℝ := 1 / 2
    let ξ₀ : ℝ := 1
    let a := affineParamA γ₀
    let b := affineParamB γ₀ 1
    let c_sq : SmoothIcc 0 1 := SmoothIcc.ofContDiffOn
      (f := fun s : ℝ ↦ (ξ₀ + 2 * γ₀) ^ 3 / (s + 2 * γ₀) ^ 2)
      (by
        refine contDiffOn_const.div ((contDiff_id.add contDiff_const).pow 2).contDiffOn
          fun s hs ↦ ?_
        exact pow_ne_zero 2 (by dsimp only [γ₀]; linarith [hs.1]))
    let A_sq := integralKernelOp zero_lt_one (SmoothIccSq.separable a c_sq)
    let B := mulDiffOp zero_lt_one b
    let x₀ : SmoothIcc 0 1 := SmoothIcc.ofContDiff (f := fun s : ℝ ↦ s * (1 - s))
      (contDiff_id.mul (contDiff_const.sub contDiff_id))
    (2 * γ₀ + ξ₀) ^ 3 = 8 * γ₀ * (1 + 2 * γ₀) ∧
      x₀ ∈ zeroBoundarySubmodule 0 1 ∧
      ∫ s in (0 : ℝ)..1, a.extend s * c_sq.extend s ≠ 2 ∧
      (A_sq ∘ₗ B) x₀ ≠ (B ∘ₗ A_sq ^ 2) x₀ := by
  dsimp only
  set γ₀ : ℝ := 1 / 2
  set ξ₀ : ℝ := 1
  set a := affineParamA γ₀
  set b := affineParamB γ₀ 1
  set c_sq : SmoothIcc 0 1 := SmoothIcc.ofContDiffOn
    (f := fun s : ℝ ↦ (ξ₀ + 2 * γ₀) ^ 3 / (s + 2 * γ₀) ^ 2)
    (by
      refine contDiffOn_const.div ((contDiff_id.add contDiff_const).pow 2).contDiffOn
        fun s hs ↦ ?_
      exact pow_ne_zero 2 (by dsimp only [γ₀]; linarith [hs.1]))
  set A_sq := integralKernelOp zero_lt_one (SmoothIccSq.separable a c_sq)
  set B := mulDiffOp zero_lt_one b
  set x₀ : SmoothIcc 0 1 := SmoothIcc.ofContDiff (f := fun s : ℝ ↦ s * (1 - s))
    (contDiff_id.mul (contDiff_const.sub contDiff_id))
  have hc_ext : ∀ s ∈ Set.Icc (0 : ℝ) 1, c_sq.extend s = 8 / (s + 1) ^ 2 := fun s hs ↦ by
    rw [SmoothIcc.ofContDiffOn_extend_of_mem _ hs]
    norm_num [γ₀, ξ₀]
  have ha_ext : ∀ s ∈ Set.Icc (0 : ℝ) 1, a.extend s = (s + 1) / 2 := fun s hs ↦ by
    rw [affineParamA_extend_of_mem γ₀ hs]
    norm_num [γ₀]; ring
  have hb_ext : ∀ s ∈ Set.Icc (0 : ℝ) 1, b.extend s = (s + 1) / 2 := fun s hs ↦ by
    rw [affineParamB_extend_of_mem γ₀ 1 hs]
    norm_num [γ₀]; ring
  have hQ : ∫ s in (0 : ℝ)..1, a.extend s * c_sq.extend s = 4 * Real.log 2 := by
    have hcongr :
        ∫ s in (0 : ℝ)..1, a.extend s * c_sq.extend s = ∫ s in (0 : ℝ)..1, 4 * (s + 1)⁻¹ := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hs1 : s + 1 ≠ 0 := by linarith [hs.1]
      rw [ha_ext s hs, hc_ext s hs]
      field_simp
      ring
    have hd : ∀ s ∈ [[(0 : ℝ), 1]],
        HasDerivAt (fun u ↦ 4 * Real.log (u + 1)) (4 * (s + 1)⁻¹) s := fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      simpa using ((hasDerivAt_add_const_real 1 s).log (by linarith [hs.1])).const_mul 4
    have hcont : ContinuousOn (fun s : ℝ ↦ 4 * (s + 1)⁻¹) [[(0 : ℝ), 1]] := by
      rw [Set.uIcc_of_le zero_le_one]
      exact continuousOn_const.mul ((continuous_id.add continuous_const).continuousOn.inv₀
        fun s hs ↦ by simp only [Pi.add_apply, id_eq]; linarith [hs.1])
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    norm_num [Real.log_one]
  have hx₀ : x₀ ∈ zeroBoundarySubmodule 0 1 := by
    rw [mem_zeroBoundarySubmodule_iff]; simp [x₀]
  refine ⟨by norm_num [γ₀, ξ₀], hx₀, ?_, ?_⟩
  · rw [hQ]
    intro heq
    have hlog : (2 : ℕ) * Real.log 2 = 1 := by push_cast; linarith
    have hexp : Real.exp ((2 : ℕ) * Real.log 2) = Real.exp 1 := congrArg Real.exp hlog
    rw [Real.exp_nat_mul, Real.exp_log two_pos] at hexp
    linarith [exp_one_lt_four, hexp]
  · intro hcomm
    have hbc_deriv : (b * c_sq).deriv zero_lt_one = (-(1 / 2 : ℝ)) • c_sq := by
      refine SmoothIcc.ext_extend fun s hs ↦ ?_
      have heq : ∀ u ∈ Set.Icc (0 : ℝ) 1, (b * c_sq).extend u = 4 * (u + 1)⁻¹ := fun u hu ↦ by
        have hu1 : u + 1 ≠ 0 := by linarith [hu.1]
        rw [SmoothIcc.extend_mul, Pi.mul_apply, hb_ext u hu, hc_ext u hu]
        field_simp
        ring
      have hds : ∀ u ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun t ↦ 4 * (t + 1)⁻¹) (-(1 / 2 : ℝ) * c_sq.extend u) u := fun u hu ↦ by
        have hu1 : u + 1 ≠ 0 := by linarith [hu.1]
        have hinv := ((hasDerivAt_add_const_real 1 u).inv hu1).const_mul 4
        rw [hc_ext u hu]
        convert hinv using 1; field_simp; ring
      rw [deriv_extend_of_eqOn zero_lt_one (b * c_sq) heq hds hs, SmoothIcc.extend_smul,
        Pi.smul_apply, smul_eq_mul]
    have hAB : (A_sq ∘ₗ B) x₀ = (1 / 2 : ℝ) • A_sq x₀ :=
      separable_AB_of_deriv_mul_eq_smul a b c_sq hbc_deriv hx₀
    have hBA : ∀ y : SmoothIcc 0 1, (B ∘ₗ A_sq) y = (1 / 2 : ℝ) • A_sq y := fun y ↦ by
      rw [show (1 / 2 : ℝ) = 1 * (1 / 2) by ring]
      exact separable_BA_of_deriv_eq_const a b c_sq
        (fun t ht ↦ by rw [hb_ext t ht, ha_ext t ht, one_mul]) (affineParamA_deriv γ₀) y
    have hA2 : A_sq ^ 2 = (4 * Real.log 2) • A_sq := by
      simpa [hQ] using pow_integralKernelOp_separable zero_lt_one a c_sq 1
    have hBA2 : (B ∘ₗ A_sq ^ 2) x₀ = (2 * Real.log 2) • A_sq x₀ := by
      rw [LinearMap.comp_apply, hA2, LinearMap.smul_apply, map_smul, ← LinearMap.comp_apply,
        hBA x₀, smul_smul]
      congr 1; ring
    have hAx₀_ne : A_sq x₀ ≠ 0 := by
      have hint_pos : 0 < ∫ s in (0 : ℝ)..1, c_sq.extend s * x₀.extend s := by
        have hcont : ContinuousOn (fun s : ℝ ↦ c_sq.extend s * x₀.extend s) (Set.Icc 0 1) :=
          c_sq.continuousOn_extend.mul x₀.continuousOn_extend
        have hnn : ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ c_sq.extend s * x₀.extend s := fun s hs ↦ by
          have hsI := Set.Ioc_subset_Icc_self hs
          rw [hc_ext s hsI, SmoothIcc.ofContDiff_extend_of_mem 0 1 _ hsI]
          exact mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _))
            (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2))
        have hmid : 0 < c_sq.extend (1 / 2) * x₀.extend (1 / 2) := by
          have hm : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
          rw [hc_ext (1 / 2) hm, SmoothIcc.ofContDiff_extend_of_mem 0 1 _ hm]
          norm_num
        exact intervalIntegral.integral_pos zero_lt_one hcont hnn
          ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hmid⟩
      intro h0
      have hv : (A_sq x₀).extend 0 = 0 := by rw [h0, SmoothIcc.extend_zero, Pi.zero_apply]
      rw [integralKernelOp_separable_extend, ha_ext 0 ⟨le_rfl, zero_le_one⟩] at hv
      linarith [hint_pos, hv]
    rw [hAB, hBA2] at hcomm
    have hsub : ((1 / 2 - 2 * Real.log 2) : ℝ) • A_sq x₀ = 0 := by
      rw [sub_smul, sub_eq_zero]; exact hcomm
    have hsc : (1 / 2 : ℝ) - 2 * Real.log 2 = 0 := (smul_eq_zero.mp hsub).resolve_right hAx₀_ne
    have hlog4 : (4 : ℕ) * Real.log 2 = 1 := by push_cast; linarith
    have hexp : Real.exp ((4 : ℕ) * Real.log 2) = Real.exp 1 := congrArg Real.exp hlog4
    rw [Real.exp_nat_mul, Real.exp_log two_pos] at hexp
    linarith [exp_one_lt_four, hexp]

/-! ### Differential-integral `AB = BA^2` example and Riccati ODE -/

private theorem diffIteratedKernel_separable_two_extend {α β : ℝ} (hab : α < β)
    (a b c : SmoothIcc α β) (t s : ℝ) :
    (diffIteratedKernel hab a (SmoothIccSq.separable b c) 2).extend t s =
      b.extend t * (3 * a.extend s * (a.deriv hab).extend s * (c.deriv hab).extend s +
        ((a.deriv hab).extend s) ^ 2 * c.extend s +
        ((a.deriv hab).deriv hab).extend s * a.extend s * c.extend s +
        (a.extend s) ^ 2 * ((c.deriv hab).deriv hab).extend s) := by
  rw [diffIteratedKernel_separable_iter, Function.iterate_succ_apply', Function.iterate_one,
    SmoothIccSq.separable_extend]
  simp only [SmoothIcc.deriv_mul, SmoothIcc.deriv_add, SmoothIcc.extend_add, SmoothIcc.extend_mul,
    Pi.add_apply, Pi.mul_apply]
  ring

/-- Differential-integral `AB = BA^2` PDE equivalence on `[0, 1]` for a separable kernel
`k(t, s) = b(t) * c(s)` when `a(0) = a(1) = 0`. -/
theorem ex_diff_int_abba2_pde (a b c : SmoothIcc 0 1)
    (ha₀ : a.extend 0 = 0) (ha₁ : a.extend 1 = 0) :
    mulDiffOp zero_lt_one a ∘ₗ integralKernelOp zero_lt_one (SmoothIccSq.separable b c) =
        integralKernelOp zero_lt_one (SmoothIccSq.separable b c) ∘ₗ
          mulDiffOp zero_lt_one a ^ 2 ↔
      (a.extend 0 = 0 ∧ a.extend 1 = 0) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          a.extend t * (b.deriv zero_lt_one).extend t * c.extend s =
            b.extend t * (3 * a.extend s * (a.deriv zero_lt_one).extend s *
                (c.deriv zero_lt_one).extend s +
              ((a.deriv zero_lt_one).extend s) ^ 2 * c.extend s +
              ((a.deriv zero_lt_one).deriv zero_lt_one).extend s * a.extend s * c.extend s +
              (a.extend s) ^ 2 * ((c.deriv zero_lt_one).deriv zero_lt_one).extend s) := by
  rw [thm_rep_diff_int_op_monomial zero_lt_one (SmoothIccSq.separable b c) a ha₀ ha₁
    (by decide : 1 ≤ 2)]
  constructor
  · intro h
    refine ⟨⟨ha₀, ha₁⟩, fun t ht s hs ↦ ?_⟩
    have hpt := h t ht s hs
    rw [SmoothIccSq.partialDerivFst_separable, SmoothIccSq.separable_extend,
      diffIteratedKernel_separable_two_extend zero_lt_one a b c t s] at hpt
    norm_num at hpt; linarith
  · rintro ⟨_, h⟩ t ht s hs
    rw [SmoothIccSq.partialDerivFst_separable, SmoothIccSq.separable_extend,
      diffIteratedKernel_separable_two_extend zero_lt_one a b c t s]
    norm_num; linarith [h t ht s hs]

/-- Separation of variables and reduction to the Riccati ODE for `e(s) = c'(s) / c(s)` on
`(0, 1)`. -/
theorem ex_diff_int_abba2_riccati_ode (a b c : SmoothIcc 0 1)
    (hpde : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      a.extend t * (b.deriv zero_lt_one).extend t * c.extend s =
        b.extend t * (3 * a.extend s * (a.deriv zero_lt_one).extend s *
            (c.deriv zero_lt_one).extend s +
          ((a.deriv zero_lt_one).extend s) ^ 2 * c.extend s +
          ((a.deriv zero_lt_one).deriv zero_lt_one).extend s * a.extend s * c.extend s +
          (a.extend s) ^ 2 * ((c.deriv zero_lt_one).deriv zero_lt_one).extend s))
    (hnz : ∀ t ∈ Set.Ioo (0 : ℝ) 1, a.extend t ≠ 0 ∧ b.extend t ≠ 0 ∧ c.extend t ≠ 0) :
    ∃ lam : ℝ,
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, (b.deriv zero_lt_one).extend t / b.extend t = lam / a.extend t) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1,
        (3 * a.extend s * (a.deriv zero_lt_one).extend s * (c.deriv zero_lt_one).extend s +
          ((a.deriv zero_lt_one).extend s) ^ 2 * c.extend s +
          ((a.deriv zero_lt_one).deriv zero_lt_one).extend s * a.extend s * c.extend s +
          (a.extend s) ^ 2 * ((c.deriv zero_lt_one).deriv zero_lt_one).extend s) / c.extend s =
          lam) ∧
      let e : ℝ → ℝ := fun s ↦ (c.deriv zero_lt_one).extend s / c.extend s
      ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        (a.extend s) ^ 2 * deriv e s + 3 * a.extend s * (a.deriv zero_lt_one).extend s * e s +
          (a.extend s) ^ 2 * (e s) ^ 2 + ((a.deriv zero_lt_one).extend s) ^ 2 +
          ((a.deriv zero_lt_one).deriv zero_lt_one).extend s * a.extend s - lam = 0 := by
  have hmid : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmid_icc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hmid
  let lam : ℝ := a.extend (1 / 2) * (b.deriv zero_lt_one).extend (1 / 2) / b.extend (1 / 2)
  have hS : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      (3 * a.extend s * (a.deriv zero_lt_one).extend s * (c.deriv zero_lt_one).extend s +
        ((a.deriv zero_lt_one).extend s) ^ 2 * c.extend s +
        ((a.deriv zero_lt_one).deriv zero_lt_one).extend s * a.extend s * c.extend s +
        (a.extend s) ^ 2 * ((c.deriv zero_lt_one).deriv zero_lt_one).extend s) / c.extend s =
        lam := fun s hs ↦ by
    have h1 := hpde (1 / 2) hmid_icc s (Set.Ioo_subset_Icc_self hs)
    have hbm := (hnz (1 / 2) hmid).2.1
    have hcs := (hnz s hs).2.2
    dsimp only [lam]
    rw [div_eq_div_iff hcs hbm]
    linear_combination h1.symm
  have hB : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (b.deriv zero_lt_one).extend t / b.extend t = lam / a.extend t := fun t ht ↦ by
    have h1 := hpde t (Set.Ioo_subset_Icc_self ht) (1 / 2) hmid_icc
    have hSm := hS (1 / 2) hmid
    have hat := (hnz t ht).1
    have hbt := (hnz t ht).2.1
    have hcm := (hnz (1 / 2) hmid).2.2
    rw [div_eq_iff hcm] at hSm
    rw [hSm] at h1
    have h1' : a.extend t * (b.deriv zero_lt_one).extend t = b.extend t * lam :=
      mul_right_cancel₀ hcm (by linear_combination h1)
    rw [div_eq_div_iff hbt hat]
    linear_combination h1'
  refine ⟨lam, hB, hS, fun s hs ↦ ?_⟩
  have hcs : c.extend s ≠ 0 := (hnz s hs).2.2
  have hnhds : Set.Icc (0 : ℝ) 1 ∈ nhds s := Icc_mem_nhds hs.1 hs.2
  have hdc : HasDerivAt c.extend ((c.deriv zero_lt_one).extend s) s :=
    (c.hasDerivWithinAt_extend zero_lt_one (Set.Ioo_subset_Icc_self hs)).hasDerivAt hnhds
  have hdc' : HasDerivAt (c.deriv zero_lt_one).extend
      (((c.deriv zero_lt_one).deriv zero_lt_one).extend s) s :=
    ((c.deriv zero_lt_one).hasDerivWithinAt_extend zero_lt_one
      (Set.Ioo_subset_Icc_self hs)).hasDerivAt hnhds
  have hde : HasDerivAt (fun u ↦ (c.deriv zero_lt_one).extend u / c.extend u)
      ((((c.deriv zero_lt_one).deriv zero_lt_one).extend s * c.extend s -
        (c.deriv zero_lt_one).extend s * (c.deriv zero_lt_one).extend s) / (c.extend s) ^ 2) s :=
    hdc'.div hdc hcs
  have hSs := hS s hs
  rw [div_eq_iff hcs] at hSs
  rw [hde.deriv]
  have hzero :
      (a.extend s) ^ 2 *
          ((((c.deriv zero_lt_one).deriv zero_lt_one).extend s * c.extend s -
            (c.deriv zero_lt_one).extend s * (c.deriv zero_lt_one).extend s) / (c.extend s) ^ 2) +
          3 * a.extend s * (a.deriv zero_lt_one).extend s *
            ((c.deriv zero_lt_one).extend s / c.extend s) +
          (a.extend s) ^ 2 * ((c.deriv zero_lt_one).extend s / c.extend s) ^ 2 +
          ((a.deriv zero_lt_one).extend s) ^ 2 +
          ((a.deriv zero_lt_one).deriv zero_lt_one).extend s * a.extend s - lam =
        (c.extend s * (3 * a.extend s * (a.deriv zero_lt_one).extend s *
            (c.deriv zero_lt_one).extend s +
          ((a.deriv zero_lt_one).extend s) ^ 2 * c.extend s +
          ((a.deriv zero_lt_one).deriv zero_lt_one).extend s * a.extend s * c.extend s +
          (a.extend s) ^ 2 * ((c.deriv zero_lt_one).deriv zero_lt_one).extend s -
          lam * c.extend s)) / (c.extend s) ^ 2 := by
    field_simp; ring
  rw [hzero, hSs, sub_self, mul_zero, zero_div]

/-- Explicit coefficient function `a(t) = √(λ * t * (t - 1))`. -/
@[expose] noncomputable def riccatiA (lam t : ℝ) : ℝ :=
  Real.sqrt (lam * t * (t - 1))

theorem riccatiA_def : riccatiA = fun lam t : ℝ ↦ Real.sqrt (lam * t * (t - 1)) := rfl

@[simp]
theorem riccatiA_apply (lam t : ℝ) : riccatiA lam t = Real.sqrt (lam * t * (t - 1)) := rfl

/-- Explicit Riccati solution
`e(s) = 1 / (λ₂ * (s * (1 - s)) ^ (3 / 2) - 4 * s ^ 3 + 6 * s ^ 2 - 2 * s)`. -/
@[expose] noncomputable def riccatiE (lam₂ s : ℝ) : ℝ :=
  1 / (lam₂ * (s * (1 - s)) ^ (3 / 2 : ℝ) - 4 * s ^ 3 + 6 * s ^ 2 - 2 * s)

theorem riccatiE_def :
    riccatiE = fun lam₂ s : ℝ ↦
      1 / (lam₂ * (s * (1 - s)) ^ (3 / 2 : ℝ) - 4 * s ^ 3 + 6 * s ^ 2 - 2 * s) := rfl

@[simp]
theorem riccatiE_apply (lam₂ s : ℝ) :
    riccatiE lam₂ s = 1 / (lam₂ * (s * (1 - s)) ^ (3 / 2 : ℝ) - 4 * s ^ 3 + 6 * s ^ 2 - 2 * s) :=
  rfl

/-- Pointwise verification on `(0, 1)` that `riccatiE λ₂` solves the separation-of-variables
Riccati ODE for `riccatiA λ` (`λ < 0`) wherever the denominator is nonzero. -/
theorem ex_diff_int_abba2_riccati_solution {lam : ℝ} (hlam : lam < 0) (lam₂ : ℝ)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hden : lam₂ * (s * (1 - s)) ^ (3 / 2 : ℝ) - 4 * s ^ 3 + 6 * s ^ 2 - 2 * s ≠ 0) :
    riccatiA lam s ^ 2 * deriv (riccatiE lam₂) s +
        3 * riccatiA lam s * deriv (riccatiA lam) s * riccatiE lam₂ s +
        riccatiA lam s ^ 2 * riccatiE lam₂ s ^ 2 +
        (deriv (riccatiA lam) s) ^ 2 +
        deriv (deriv (riccatiA lam)) s * riccatiA lam s - lam = 0 := by
  have ha_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < lam * t * (t - 1) := fun t ht ↦
    mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hlam ht.1) (sub_neg.mpr ht.2)
  have ha_deriv_all : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (riccatiA lam) (lam * (2 * t - 1) / (2 * riccatiA lam t)) t := fun t ht ↦ by
    have hinner : HasDerivAt (fun u : ℝ ↦ lam * u * (u - 1)) (lam * (2 * t - 1)) t := by
      have h1 := ((hasDerivAt_id t).const_mul lam).mul ((hasDerivAt_id t).sub_const 1)
      convert h1 using 1
      · ext u; simp
      · simp; ring
    exact hinner.sqrt (ha_pos t ht).ne'
  have ha_sq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, riccatiA lam t ^ 2 = lam * t * (t - 1) := fun t ht ↦
    Real.sq_sqrt (ha_pos t ht).le
  have ha_prod_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      riccatiA lam t * deriv (riccatiA lam) t = lam * (t - 1 / 2) := fun t ht ↦ by
    have hne : riccatiA lam t ≠ 0 := (Real.sqrt_pos.mpr (ha_pos t ht)).ne'
    rw [(ha_deriv_all t ht).deriv]
    field_simp
  have hnhds : Set.Ioo (0 : ℝ) 1 ∈ nhds s := Ioo_mem_nhds hs.1 hs.2
  have ha_diff2 : DifferentiableAt ℝ (deriv (riccatiA lam)) s := by
    have hne : riccatiA lam s ≠ 0 := (Real.sqrt_pos.mpr (ha_pos s hs)).ne'
    have hnum : HasDerivAt (fun t : ℝ ↦ lam * (2 * t - 1)) (2 * lam) s := by
      have h1 := (((hasDerivAt_id s).const_mul 2).sub_const 1).const_mul lam
      convert h1 using 1
      · ext t; simp
      · ring
    have hdenA : HasDerivAt (fun t ↦ 2 * riccatiA lam t)
        (2 * (lam * (2 * s - 1) / (2 * riccatiA lam s))) s := (ha_deriv_all s hs).const_mul 2
    exact (hnum.div hdenA (mul_ne_zero (by norm_num) hne)).differentiableAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hnhds fun t ht ↦ (ha_deriv_all t ht).deriv)
  have hprod_deriv :
      HasDerivAt (fun t ↦ riccatiA lam t * deriv (riccatiA lam) t)
        (deriv (riccatiA lam) s * deriv (riccatiA lam) s +
          riccatiA lam s * deriv (deriv (riccatiA lam)) s) s := by
    simpa [mul_comm] using (ha_deriv_all s hs).deriv.symm ▸
      ((ha_deriv_all s hs).mul ha_diff2.hasDerivAt)
  have hlin_deriv : HasDerivAt (fun t ↦ lam * (t - 1 / 2)) lam s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 s := (hasDerivAt_id s).sub_const (1 / 2)
    simpa using h1.const_mul lam
  have h2nd :
      (deriv (riccatiA lam) s) ^ 2 +
        deriv (deriv (riccatiA lam)) s * riccatiA lam s - lam = 0 := by
    have huniq := (hprod_deriv.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hnhds fun t ht ↦ (ha_prod_eq t ht).symm)).unique hlin_deriv
    linarith
  let u : ℝ → ℝ := fun t ↦ t * (1 - t)
  have hu_pos : 0 < u s := mul_pos hs.1 (sub_pos.mpr hs.2)
  have hu_deriv : HasDerivAt u (1 - 2 * s) s := by
    convert (hasDerivAt_id s).mul ((hasDerivAt_const s 1).sub (hasDerivAt_id s)) using 1
    · ext t; simp [u]
    · simp; ring
  have hrpow_deriv : HasDerivAt (fun t ↦ u t ^ (3 / 2 : ℝ))
      ((3 / 2 : ℝ) * u s ^ (1 / 2 : ℝ) * (1 - 2 * s)) s := by
    have hr := (Real.hasDerivAt_rpow_const (x := u s) (p := (3 / 2 : ℝ))
      (Or.inl hu_pos.ne')).comp s hu_deriv
    dsimp only [Function.comp_def] at hr
    simpa [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] using hr
  let denom : ℝ → ℝ := fun t ↦ lam₂ * u t ^ (3 / 2 : ℝ) - 4 * t ^ 3 + 6 * t ^ 2 - 2 * t
  let denom' : ℝ :=
    lam₂ * ((3 / 2 : ℝ) * u s ^ (1 / 2 : ℝ) * (1 - 2 * s)) - 12 * s ^ 2 + 12 * s - 2
  have hdenom_deriv : HasDerivAt denom denom' s := by
    have hp3 : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 3) (12 * s ^ 2) s := by
      convert (hasDerivAt_pow 3 s).const_mul 4 using 1; ring
    have hp2 : HasDerivAt (fun t : ℝ ↦ 6 * t ^ 2) (12 * s) s := by
      convert (hasDerivAt_pow 2 s).const_mul 6 using 1; ring
    have hp1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by
      have h := (hasDerivAt_id s).const_mul 2; rwa [mul_one] at h
    exact (((hrpow_deriv.const_mul lam₂).sub hp3).add hp2).sub hp1
  have he_deriv : HasDerivAt (riccatiE lam₂) (-denom' / denom s ^ 2) s := by
    convert hdenom_deriv.inv hden using 1
    ext t; simp [riccatiE, denom, u]
  have hpow32 : u s ^ (3 / 2 : ℝ) = u s * u s ^ (1 / 2 : ℝ) := by
    conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hu_pos,
      Real.rpow_one]
  have hsum_eq :
      lam * s * (s - 1) * (-denom' / denom s ^ 2) +
        3 * (lam * (s - 1 / 2)) * (1 / denom s) +
        lam * s * (s - 1) * (1 / denom s) ^ 2 = 0 := by
    have hden' : denom s ≠ 0 := hden
    field_simp
    dsimp only [denom, denom']
    rw [hpow32]
    dsimp only [u]
    ring
  rw [he_deriv.deriv, ha_sq s hs,
    show 3 * riccatiA lam s * deriv (riccatiA lam) s =
      3 * (riccatiA lam s * deriv (riccatiA lam) s) by ring,
    ha_prod_eq s hs, riccatiE_apply]
  dsimp only [denom, u] at hsum_eq
  linarith [hsum_eq, h2nd]

private theorem exp_solution_on_subinterval {u v : ℝ} (huv : u < v)
    (hsub : Set.Icc u v ⊆ Set.Icc (0 : ℝ) 1) (g : SmoothIcc 0 1) {r : ℝ → ℝ}
    (hr : ContinuousOn r (Set.Icc u v))
    (hode : ∀ x ∈ Set.Icc u v, (g.deriv zero_lt_one).extend x = r x * g.extend x)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ Set.Icc u v) (hx : x ∈ Set.Icc u v) :
    g.extend x = g.extend x₀ * Real.exp (∫ τ in x₀..x, r τ) := by
  let Φ : ℝ → ℝ := fun w ↦ g.extend w * Real.exp (-∫ τ in x₀..w, r τ)
  have hΦ : ∀ w ∈ Set.Icc u v, HasDerivWithinAt Φ 0 (Set.Icc u v) w := fun w hw ↦ by
    have : Fact (w ∈ Set.Icc u v) := ⟨hw⟩
    have hr_int : IntervalIntegrable r volume x₀ w :=
      (hr.mono (Set.uIcc_subset_Icc hx₀ hw)).intervalIntegrable
    have hr_meas : StronglyMeasurableAtFilter r (𝓝[Set.Icc u v] w) volume :=
      hr.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc w
    have hI : HasDerivWithinAt (fun z ↦ ∫ τ in x₀..z, r τ) (r w) (Set.Icc u v) w :=
      intervalIntegral.integral_hasDerivWithinAt_right hr_int hr_meas (hr w hw)
    have hExp : HasDerivWithinAt (fun z ↦ Real.exp (-∫ τ in x₀..z, r τ))
        (Real.exp (-∫ τ in x₀..w, r τ) * (-r w)) (Set.Icc u v) w := hI.neg.exp
    have hg_d : HasDerivWithinAt g.extend (r w * g.extend w) (Set.Icc u v) w := by
      have hd := (g.hasDerivWithinAt_extend zero_lt_one (hsub hw)).mono hsub
      rwa [hode w hw] at hd
    have hmul := hg_d.mul hExp
    have hz : r w * g.extend w * Real.exp (-∫ τ in x₀..w, r τ) +
        g.extend w * (Real.exp (-∫ τ in x₀..w, r τ) * (-r w)) = 0 := by ring
    rwa [hz] at hmul
  have hconst : Φ x = Φ x₀ := by
    refine (convex_Icc u v).is_const_of_fderivWithin_eq_zero
      (fun z hz ↦ (hΦ z hz).differentiableWithinAt) (fun z hz ↦ ?_) hx hx₀
    rw [(hΦ z hz).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc huv z hz)]
    ext; simp
  dsimp only [Φ] at hconst
  rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at hconst
  calc
    g.extend x = (g.extend x * Real.exp (-∫ τ in x₀..x, r τ)) * Real.exp (∫ τ in x₀..x, r τ) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = g.extend x₀ * Real.exp (∫ τ in x₀..x, r τ) := by rw [hconst]

/-- Exponential recovery of `b(t) = b(t₀) * exp(∫_{t₀}^t (λ / a(τ)) dτ)` and
`c(s) = c(s₀) * exp(∫_{s₀}^s e(τ) dτ)` from the separated ODEs `b' = (λ / a) * b` and
`c' = e * c` on any closed subinterval `[u, v] ⊆ [0, 1]` (`main.tex` lines 1113 and 1119). -/
theorem ex_diff_int_abba2_exp_solutions {u v : ℝ} (huv : u < v)
    (hsub : Set.Icc u v ⊆ Set.Icc (0 : ℝ) 1) (a b c : SmoothIcc 0 1) (lam : ℝ) (e : ℝ → ℝ)
    (ha_nz : ∀ t ∈ Set.Icc u v, a.extend t ≠ 0)
    (hb_ode : ∀ t ∈ Set.Icc u v, (b.deriv zero_lt_one).extend t = (lam / a.extend t) * b.extend t)
    (he_cont : ContinuousOn e (Set.Icc u v))
    (hc_ode : ∀ s ∈ Set.Icc u v, (c.deriv zero_lt_one).extend s = e s * c.extend s) :
    (∀ t₀ ∈ Set.Icc u v, ∀ t ∈ Set.Icc u v,
      b.extend t = b.extend t₀ * Real.exp (∫ τ in t₀..t, lam / a.extend τ)) ∧
      (∀ s₀ ∈ Set.Icc u v, ∀ s ∈ Set.Icc u v,
        c.extend s = c.extend s₀ * Real.exp (∫ τ in s₀..s, e τ)) := by
  refine ⟨fun t₀ ht₀ t ht ↦ ?_, fun s₀ hs₀ s hs ↦
    exp_solution_on_subinterval huv hsub c he_cont hc_ode hs₀ hs⟩
  have hr_cont : ContinuousOn (fun τ ↦ lam / a.extend τ) (Set.Icc u v) :=
    continuousOn_const.div (a.continuousOn_extend.mono hsub) ha_nz
  exact exp_solution_on_subinterval huv hsub b hr_cont hb_ode ht₀ ht

/-- Refutation of the negative base `s * (s - 1)` under the real exponent `3 / 2` on `(0, 1)`
(`main.tex` line 1117): for every `s ∈ (0, 1)`, `s * (s - 1) < 0` and `(s * (s - 1)) ^ 3 < 0`, so
no real number `y` satisfies `y ^ 2 = (s * (s - 1)) ^ 3`. -/
theorem ex_diff_int_abba2_neg_base_no_real_sqrt {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    s * (s - 1) < 0 ∧ ¬ ∃ y : ℝ, y ^ 2 = (s * (s - 1)) ^ 3 := by
  have hneg : s * (s - 1) < 0 := mul_neg_of_pos_of_neg hs.1 (sub_neg.mpr hs.2)
  refine ⟨hneg, ?_⟩
  rintro ⟨y, hy⟩
  have hcube : (s * (s - 1)) ^ 3 < 0 := Odd.pow_neg (by decide) hneg
  linarith [sq_nonneg y, hy, hcube]

end Papers.arxiv_2307_08028
