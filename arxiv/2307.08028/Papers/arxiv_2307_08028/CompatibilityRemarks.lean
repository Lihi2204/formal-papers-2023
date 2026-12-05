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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2307_08028.Examples
public import Papers.arxiv_2307_08028.SeparableKernel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2307_08028.Preliminaries

/-!
# Parameter Compatibility Remarks and Root Analysis for Separable Kernels

This module formalizes the parameter compatibility equations, inverse coefficient reconstruction,
and root-existence case analyses in the remarks accompanying the separable-kernel polynomial and
monomial characterizations on $C^\infty[\alpha, \beta]$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_08028.remark_poly_compat_general`,
  `Papers.arxiv_2307_08028.remark_poly_compat_power_integral`,
  `Papers.arxiv_2307_08028.remark_poly_compat_power_ne_one`,
  `Papers.arxiv_2307_08028.remark_poly_compat_power_eq_one`,
  `Papers.arxiv_2307_08028.remark_poly_compat_affine_integral`,
  `Papers.arxiv_2307_08028.remark_poly_compat_affine_ne_one`, and
  `Papers.arxiv_2307_08028.remark_poly_compat_affine_eq_one`: polynomial compatibility equations
  for general, power, and affine coefficients $a(t)$.
* `Papers.arxiv_2307_08028.remark_reconstruct_a_from_b`: reconstruction of $a(t)$ from a known
  nonvanishing differential-operator coefficient $b(t)$.
* `Papers.arxiv_2307_08028.remark_monomial_compat_general`,
  `Papers.arxiv_2307_08028.remark_monomial_power_integral`,
  `Papers.arxiv_2307_08028.remark_monomial_power_not_log`,
  `Papers.arxiv_2307_08028.remark_monomial_power_pos_root_iff`,
  `Papers.arxiv_2307_08028.remark_monomial_power_zero_exp`,
  `Papers.arxiv_2307_08028.remark_monomial_power_xi_zero_no_sol`,
  `Papers.arxiv_2307_08028.remark_monomial_neg_base_rat_roots`, and
  `Papers.arxiv_2307_08028.remark_monomial_power_log_roots`: monomial compatibility equations and
  complete $\xi_0$ root analysis for $a(t) = \nu_0 t^m$.
* `Papers.arxiv_2307_08028.remark_monomial_affine_integral`,
  `Papers.arxiv_2307_08028.remark_monomial_affine_not_log`,
  `Papers.arxiv_2307_08028.remark_monomial_affine_pos_root_iff`,
  `Papers.arxiv_2307_08028.remark_monomial_affine_zero_exp`,
  `Papers.arxiv_2307_08028.remark_monomial_affine_zero_base_no_sol`,
  `Papers.arxiv_2307_08028.remark_monomial_affine_neg_base_rat_roots`, and
  `Papers.arxiv_2307_08028.remark_monomial_affine_log_roots`: monomial compatibility equations and
  complete $\xi_0$ root analysis for $a(t) = \nu_0 + \nu_1 t$.
* `Papers.arxiv_2307_08028.remark_monomial_power_pos_root_orig_counterexample` and
  `Papers.arxiv_2307_08028.remark_monomial_affine_not_log_orig_counterexample`: counterexamples
  to algebraic typos in the monomial compatibility remark.

## Source correspondence

Formalizes the three compatibility remarks in `main.tex`
(`arXiv:2307.08028v1`):
* Polynomial compatibility remark (`\label{EqConditioningCsi0K1AlphaBeta}`, `main.tex` lines
  476--529).
* Inverse coefficient reconstruction remark (`main.tex` lines 531--534).
* Monomial compatibility remark (`\label{DefofMiuRemCorThmIntDiffOpMonomial}`, `main.tex` lines
  651--829).

## Formalization Notes

* In `main.tex` lines 684 and 696 of `arXiv:2307.08028v1`, the positivity test expression has an
  extra factor of $Q_{[\alpha,\beta]}(a, c)$ in the numerator; when $Q < 0$, line 696 falsely
  reports no real solution $\xi_0 > 0$ even when a valid solution exists in $[\alpha, \beta]$
  (`remark_monomial_power_pos_root_orig_counterexample`).
* In `\label{EqRemarkXiZeroAffineFunctionIntegralNotLog}` (`main.tex` line 760 of
  `arXiv:2307.08028v1`, propagated to lines 767, 773, 778, and 791), $\frac{1}{\nu_1}$ is written
  in place of $\nu_1$; in line 786, the factor $\frac{1}{\nu_1}$ is omitted from
  $Q = \frac{(\nu_0 + \nu_1 \beta)^2 - (\nu_0 + \nu_1 \alpha)^2}{2 \nu_1}$; and in lines 798 and
  805, $\frac{1}{\nu_0}$ is written in place of $\nu_1$
  (`remark_monomial_affine_not_log_orig_counterexample`).
-/

public section

open MeasureTheory
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2307_08028

/-! ### Polynomial coefficient splitting and general compatibility (`main.tex` lines 476--529) -/

private theorem polyCoeffSum_eq_coeff_one_add (F : Polynomial ℝ) (q : ℝ) :
    polyCoeffSum F q =
      F.coeff 1 + ∑ k ∈ Finset.Icc 2 F.natDegree, F.coeff k * q ^ (k - 1) := by
  rw [polyCoeffSum_def]
  by_cases hd : 1 ≤ F.natDegree
  · have hIcc : Finset.Icc 1 F.natDegree = insert 1 (Finset.Icc 2 F.natDegree) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 F.natDegree := by simp
    rw [hIcc, Finset.sum_insert hnot, Nat.sub_self, pow_zero, mul_one]
  · have hd0 : F.natDegree = 0 := by omega
    have hc1 : F.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hd0, hc1]
    simp

/-- General polynomial compatibility equation (`\label{EqConditioningCsi0K1AlphaBeta}`,
`main.tex` lines 484--485): when `c(s) = exp(∫_{ξ₀}^s separableLogIntegrand hab a k₁ τ dτ)` on
`[α, β]`, the scalar relation `k₁ = polyCoeffSum F (innerProdIcc α β a c)` reduces to a fixed-point
equation in `(k₁, ξ₀)`. -/
theorem remark_poly_compat_general {α β : ℝ} (hab : α < β) (a c : SmoothIcc α β)
    (F : Polynomial ℝ) (k₁ ξ₀ : ℝ)
    (hc : ∀ s ∈ Set.Icc α β,
      c.extend s = Real.exp (∫ τ in ξ₀..s, separableLogIntegrand hab a k₁ τ)) :
    (k₁ = polyCoeffSum F (innerProdIcc α β a c)) ↔
      k₁ = polyCoeffSum F
        (∫ s in α..β, a.extend s * Real.exp (∫ τ in ξ₀..s, separableLogIntegrand hab a k₁ τ)) := by
  have hcongr :
      innerProdIcc α β a c =
        ∫ s in α..β, a.extend s * Real.exp (∫ τ in ξ₀..s, separableLogIntegrand hab a k₁ τ) := by
    rw [innerProdIcc_def]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hs
    rw [hc s hs]
  rw [hcongr]

private theorem power_c_extend_eq {α β ν₀ k₁ ξ₀ : ℝ} (hab : α < β) (hα : 0 < α) (hν₀ : ν₀ ≠ 0)
    (hξ : ξ₀ ∈ Set.Icc α β) {m : ℕ} (hm : 2 ≤ m) {c : SmoothIcc α β}
    (hc : ∀ s ∈ Set.Icc α β,
      c.extend s = Real.exp (∫ τ in ξ₀..s,
        separableLogIntegrand hab
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ * t ^ m)
            (contDiff_const.mul (contDiff_id.pow m))) k₁ τ))
    {s : ℝ} (hs : s ∈ Set.Icc α β) :
    c.extend s = (ξ₀ / s) ^ (1 + k₁ * m) := by
  rw [hc s hs]
  have hsub : Set.uIcc ξ₀ s ⊆ Set.Icc α β := Set.uIcc_subset_Icc hξ hs
  have hint :
      (∫ τ in ξ₀..s,
        separableLogIntegrand hab
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ * t ^ m)
            (contDiff_const.mul (contDiff_id.pow m))) k₁ τ) =
        ∫ τ in ξ₀..s, -(1 + k₁ * m) / τ := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτI := hsub hτ
    rw [separableLogIntegrand_def]
    exact remark_power_logDeriv_integrand hab hα hν₀ hm hτI
  rw [hint, remark_power_exp_integral hα hξ hs m]

private theorem power_innerProd_integral {α β ν₀ k₁ ξ₀ : ℝ} (hab : α < β) (hα : 0 < α)
    (hν₀ : ν₀ ≠ 0) (hξ : ξ₀ ∈ Set.Icc α β) {m : ℕ} (hm : 2 ≤ m) {c : SmoothIcc α β}
    (hc : ∀ s ∈ Set.Icc α β,
      c.extend s = Real.exp (∫ τ in ξ₀..s,
        separableLogIntegrand hab
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ * t ^ m)
            (contDiff_const.mul (contDiff_id.pow m))) k₁ τ)) :
    innerProdIcc α β
        (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ * t ^ m)
          (contDiff_const.mul (contDiff_id.pow m))) c =
      ν₀ * ξ₀ ^ (1 + k₁ * m) * ∫ s in α..β, s ^ ((m : ℝ) - 1 - k₁ * m) := by
  have hξpos : 0 < ξ₀ := lt_of_lt_of_le hα hξ.1
  rw [innerProdIcc_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hab.le] at hs
  have hspos : 0 < s := lt_of_lt_of_le hα hs.1
  rw [SmoothIcc.ofContDiff_extend_of_mem α β _ hs, power_c_extend_eq hab hα hν₀ hξ hm hc hs,
    Real.div_rpow hξpos.le hspos.le, div_eq_mul_inv, ← Real.rpow_neg hspos.le,
    ← Real.rpow_natCast s m]
  calc
    ν₀ * s ^ (m : ℝ) * (ξ₀ ^ (1 + k₁ * m) * s ^ (-(1 + k₁ * m)))
      = ν₀ * ξ₀ ^ (1 + k₁ * m) * (s ^ (m : ℝ) * s ^ (-(1 + k₁ * m))) := by ring
    _ = ν₀ * ξ₀ ^ (1 + k₁ * m) * s ^ ((m : ℝ) - 1 - k₁ * m) := by
        rw [← Real.rpow_add hspos, show (m : ℝ) + -(1 + k₁ * m) = (m : ℝ) - 1 - k₁ * m by ring]

/-- Power-coefficient polynomial compatibility integral equation
(`\label{EqSubCalculationCsi0GivenK1}`, `main.tex` lines 489--493) for `a(t) = ν₀ * t ^ m`
(`ν₀ ≠ 0`, `2 ≤ m`, `0 < α < β`, `ξ₀ ∈ [α, β]`). -/
theorem remark_poly_compat_power_integral {α β ν₀ k₁ ξ₀ : ℝ} (hab : α < β) (hα : 0 < α)
    (hν₀ : ν₀ ≠ 0) (hξ : ξ₀ ∈ Set.Icc α β) {m : ℕ} (hm : 2 ≤ m) (F : Polynomial ℝ)
    {c : SmoothIcc α β}
    (hc : ∀ s ∈ Set.Icc α β,
      c.extend s = Real.exp (∫ τ in ξ₀..s,
        separableLogIntegrand hab
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ * t ^ m)
            (contDiff_const.mul (contDiff_id.pow m))) k₁ τ)) :
    let a := SmoothIcc.ofContDiff (α := α) (β := β) (f := fun t : ℝ ↦ ν₀ * t ^ m)
      (contDiff_const.mul (contDiff_id.pow m))
    (k₁ = polyCoeffSum F (innerProdIcc α β a c)) ↔
      k₁ = F.coeff 1 +
        ∑ k ∈ Finset.Icc 2 F.natDegree,
          F.coeff k * ν₀ ^ (k - 1) * ξ₀ ^ ((1 + k₁ * m) * ((k - 1 : ℕ) : ℝ)) *
            (∫ s in α..β, s ^ ((m : ℝ) - 1 - k₁ * m)) ^ (k - 1) := by
  dsimp only
  have hξpos : 0 < ξ₀ := lt_of_lt_of_le hα hξ.1
  rw [power_innerProd_integral hab hα hν₀ hξ hm hc, polyCoeffSum_eq_coeff_one_add]
  have hsum :
      (∑ k ∈ Finset.Icc 2 F.natDegree,
        F.coeff k * (ν₀ * ξ₀ ^ (1 + k₁ * m) * ∫ s in α..β, s ^ ((m : ℝ) - 1 - k₁ * m)) ^ (k - 1)) =
      ∑ k ∈ Finset.Icc 2 F.natDegree,
        F.coeff k * ν₀ ^ (k - 1) * ξ₀ ^ ((1 + k₁ * m) * ((k - 1 : ℕ) : ℝ)) *
          (∫ s in α..β, s ^ ((m : ℝ) - 1 - k₁ * m)) ^ (k - 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (ξ₀ ^ (1 + k₁ * m)) (k - 1),
      ← Real.rpow_mul hξpos.le]
    ring
  rw [hsum]

/-- Power-coefficient polynomial compatibility equation when `k₁ ≠ 1` (`main.tex` lines
496--500). -/
theorem remark_poly_compat_power_ne_one {α β ν₀ k₁ ξ₀ : ℝ} (hab : α < β) (hα : 0 < α)
    (hν₀ : ν₀ ≠ 0) (hξ : ξ₀ ∈ Set.Icc α β) {m : ℕ} (hm : 2 ≤ m) (hk₁ : k₁ ≠ 1)
    (F : Polynomial ℝ) {c : SmoothIcc α β}
    (hc : ∀ s ∈ Set.Icc α β,
      c.extend s = Real.exp (∫ τ in ξ₀..s,
        separableLogIntegrand hab
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ * t ^ m)
            (contDiff_const.mul (contDiff_id.pow m))) k₁ τ)) :
    let a := SmoothIcc.ofContDiff (α := α) (β := β) (f := fun t : ℝ ↦ ν₀ * t ^ m)
      (contDiff_const.mul (contDiff_id.pow m))
    (k₁ = polyCoeffSum F (innerProdIcc α β a c)) ↔
      k₁ = F.coeff 1 +
        ∑ k ∈ Finset.Icc 2 F.natDegree,
          F.coeff k * ν₀ ^ (k - 1) * ξ₀ ^ ((1 + k₁ * m) * ((k - 1 : ℕ) : ℝ)) *
            ((β ^ ((m : ℝ) * (1 - k₁)) - α ^ ((m : ℝ) * (1 - k₁))) /
              ((m : ℝ) * (1 - k₁))) ^ (k - 1) := by
  dsimp only
  have hQ :
      innerProdIcc α β
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ * t ^ m)
            (contDiff_const.mul (contDiff_id.pow m))) c =
        ν₀ * ξ₀ ^ (1 + k₁ * m) *
          ((β ^ ((m : ℝ) * (1 - k₁)) - α ^ ((m : ℝ) * (1 - k₁))) / ((m : ℝ) * (1 - k₁))) := by
    rw [innerProdIcc_def]
    have hcgr :
        (∫ s in α..β,
          (SmoothIcc.ofContDiff (α := α) (β := β) (f := fun t : ℝ ↦ ν₀ * t ^ m)
            (contDiff_const.mul (contDiff_id.pow m))).extend s * c.extend s) =
          ∫ s in α..β, (ν₀ * s ^ m) * (ξ₀ / s) ^ (1 + k₁ * m) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hab.le] at hs
      rw [SmoothIcc.ofContDiff_extend_of_mem α β _ hs, power_c_extend_eq hab hα hν₀ hξ hm hc hs]
    rw [hcgr, remark_power_integral_ne hab hα hξ hm hk₁]
  have hξpos : 0 < ξ₀ := lt_of_lt_of_le hα hξ.1
  rw [hQ, polyCoeffSum_eq_coeff_one_add]
  have hsum :
      (∑ k ∈ Finset.Icc 2 F.natDegree,
        F.coeff k *
          (ν₀ * ξ₀ ^ (1 + k₁ * m) *
            ((β ^ ((m : ℝ) * (1 - k₁)) - α ^ ((m : ℝ) * (1 - k₁))) /
              ((m : ℝ) * (1 - k₁)))) ^ (k - 1)) =
      ∑ k ∈ Finset.Icc 2 F.natDegree,
        F.coeff k * ν₀ ^ (k - 1) * ξ₀ ^ ((1 + k₁ * m) * ((k - 1 : ℕ) : ℝ)) *
          ((β ^ ((m : ℝ) * (1 - k₁)) - α ^ ((m : ℝ) * (1 - k₁))) /
            ((m : ℝ) * (1 - k₁))) ^ (k - 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (ξ₀ ^ (1 + k₁ * m)) (k - 1),
      ← Real.rpow_mul hξpos.le]
    ring
  rw [hsum]

private theorem integral_inv_of_notMem_Icc {α β x y : ℝ}
    (h0 : (0 : ℝ) ∉ Set.Icc α β) (hx : x ∈ Set.Icc α β) (hy : y ∈ Set.Icc α β) :
    ∫ τ in x..y, τ⁻¹ = Real.log |y / x| := by
  have hsign : 0 < α ∨ β < 0 := by
    by_contra h
    push Not at h
    exact h0 ⟨h.1, h.2⟩
  rcases hsign with hα | hβ
  · have hxpos : 0 < x := lt_of_lt_of_le hα hx.1
    have hypos : 0 < y := lt_of_lt_of_le hα hy.1
    rw [_root_.integral_inv_of_pos hxpos hypos, abs_of_pos (div_pos hypos hxpos)]
  · have hxneg : x < 0 := lt_of_le_of_lt hx.2 hβ
    have hyneg : y < 0 := lt_of_le_of_lt hy.2 hβ
    rw [_root_.integral_inv_of_neg hxneg hyneg, abs_of_pos (div_pos_of_neg_of_neg hyneg hxneg)]

private theorem power_logDeriv_integrand_ne_zero {α β ν₀ k₁ τ : ℝ} (hab : α < β) (hν₀ : ν₀ ≠ 0)
    (hτne : τ ≠ 0) {m : ℕ} (hm : 2 ≤ m) (hτ : τ ∈ Set.Icc α β) :
    separableLogIntegrand hab
        (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ * t ^ m)
          (contDiff_const.mul (contDiff_id.pow m))) k₁ τ =
      -(1 + k₁ * m) / τ := by
  let a := SmoothIcc.ofContDiff (α := α) (β := β) (f := fun t : ℝ ↦ ν₀ * t ^ m)
    (contDiff_const.mul (contDiff_id.pow m))
  have ha' : ∀ t ∈ Set.Icc α β, (a.deriv hab).extend t = (m : ℝ) * ν₀ * t ^ (m - 1) := by
    intro t ht
    have hd : HasDerivWithinAt a.extend ((m : ℝ) * ν₀ * t ^ (m - 1)) (Set.Icc α β) t := by
      have hp : HasDerivAt (fun u : ℝ ↦ ν₀ * u ^ m) ((m : ℝ) * ν₀ * t ^ (m - 1)) t := by
        convert (hasDerivAt_pow m t).const_mul ν₀ using 1; ring
      exact hp.hasDerivWithinAt.congr
        (fun u hu ↦ SmoothIcc.ofContDiff_extend_of_mem α β _ hu)
        (SmoothIcc.ofContDiff_extend_of_mem α β _ ht)
    rw [SmoothIcc.deriv_extend_eq hab a ht, hd.derivWithin (uniqueDiffOn_Icc hab t ht)]
  have ha'' : ((a.deriv hab).deriv hab).extend τ =
      (m : ℝ) * ((m : ℝ) - 1) * ν₀ * τ ^ (m - 2) := by
    have hd : HasDerivWithinAt (a.deriv hab).extend
        ((m : ℝ) * ((m : ℝ) - 1) * ν₀ * τ ^ (m - 2)) (Set.Icc α β) τ := by
      have hm1 : 1 ≤ m := by omega
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simp [hm1]
      have hp : HasDerivAt (fun u : ℝ ↦ (m : ℝ) * ν₀ * u ^ (m - 1))
          ((m : ℝ) * ((m : ℝ) - 1) * ν₀ * τ ^ (m - 2)) τ := by
        convert (hasDerivAt_pow (m - 1) τ).const_mul ((m : ℝ) * ν₀) using 1
        rw [hcast, show m - 1 - 1 = m - 2 by omega]; ring
      exact hp.hasDerivWithinAt.congr (fun u hu ↦ ha' u hu) (ha' τ hτ)
    rw [SmoothIcc.deriv_extend_eq hab (a.deriv hab) hτ, hd.derivWithin (uniqueDiffOn_Icc hab τ hτ)]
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
  rw [separableLogIntegrand_def, SmoothIcc.ofContDiff_extend_of_mem α β _ hτ, ha' τ hτ, ha'',
    hnum, hden]
  have hfac : (m : ℝ) * ν₀ ^ 2 * (τ ^ (m - 1) * τ ^ (m - 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hmne (pow_ne_zero 2 hν₀)) (mul_ne_zero hpne hpne)
  field_simp

private theorem power_innerProd_eq_one_all {α β ν₀ ξ₀ : ℝ} (hab : α < β)
    (h0 : (0 : ℝ) ∉ Set.Icc α β) (hν₀ : ν₀ ≠ 0) (hξ : ξ₀ ∈ Set.Icc α β) {m : ℕ} (hm : 2 ≤ m)
    {c : SmoothIcc α β}
    (hc : ∀ s ∈ Set.Icc α β,
      c.extend s = Real.exp (∫ τ in ξ₀..s,
        separableLogIntegrand hab
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ * t ^ m)
            (contDiff_const.mul (contDiff_id.pow m))) 1 τ)) :
    innerProdIcc α β
        (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ * t ^ m)
          (contDiff_const.mul (contDiff_id.pow m))) c =
      ν₀ * ξ₀ ^ (1 + m) * Real.log |β / α| := by
  have hsign : 0 < α ∨ β < 0 := by
    by_contra h; push Not at h; exact h0 ⟨h.1, h.2⟩
  have hne : ∀ u ∈ Set.Icc α β, u ≠ 0 := fun u hu h ↦ h0 (h ▸ hu)
  have hc_val : ∀ s ∈ Set.Icc α β, c.extend s = (ξ₀ / s) ^ (1 + m) := fun s hs ↦ by
    rw [hc s hs]
    have hsub : Set.uIcc ξ₀ s ⊆ Set.Icc α β := Set.uIcc_subset_Icc hξ hs
    have hint :
        (∫ τ in ξ₀..s,
          separableLogIntegrand hab
            (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ * t ^ m)
              (contDiff_const.mul (contDiff_id.pow m))) 1 τ) =
          -((1 + (m : ℝ))) * ∫ τ in ξ₀..s, τ⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      have hτI := hsub hτ
      rw [power_logDeriv_integrand_ne_zero hab hν₀ (hne τ hτI) hm hτI]
      ring
    have hdiv_pos : 0 < s / ξ₀ := by
      rcases hsign with hα | hβ
      · exact div_pos (lt_of_lt_of_le hα hs.1) (lt_of_lt_of_le hα hξ.1)
      · exact div_pos_of_neg_of_neg (lt_of_le_of_lt hs.2 hβ) (lt_of_le_of_lt hξ.2 hβ)
    have hdiv_pos' : 0 < ξ₀ / s := by
      have hi := inv_pos.mpr hdiv_pos
      rwa [inv_div] at hi
    rw [hint, integral_inv_of_notMem_Icc h0 hξ hs, abs_of_pos hdiv_pos, neg_mul, ← mul_neg,
      ← Real.log_inv, inv_div, mul_comm, ← Real.rpow_def_of_pos hdiv_pos',
      show (1 + (m : ℝ)) = ((1 + m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [innerProdIcc_def]
  have hcongr :
      (∫ s in α..β,
        (SmoothIcc.ofContDiff (α := α) (β := β) (f := fun t : ℝ ↦ ν₀ * t ^ m)
          (contDiff_const.mul (contDiff_id.pow m))).extend s * c.extend s) =
        (ν₀ * ξ₀ ^ (1 + m)) * ∫ s in α..β, s⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hs
    have hs_ne : s ≠ 0 := hne s hs
    rw [SmoothIcc.ofContDiff_extend_of_mem α β _ hs, hc_val s hs, div_pow, pow_add, pow_one,
      pow_add, pow_one]
    field_simp
  rw [hcongr,
    integral_inv_of_notMem_Icc h0 (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)]

/-- Power-coefficient polynomial compatibility equation when `k₁ = 1` on any interval `[α, β]`
not containing `0` (`main.tex` lines 502--505). -/
theorem remark_poly_compat_power_eq_one {α β ν₀ ξ₀ : ℝ} (hab : α < β)
    (h0 : (0 : ℝ) ∉ Set.Icc α β) (hν₀ : ν₀ ≠ 0) (hξ : ξ₀ ∈ Set.Icc α β) {m : ℕ} (hm : 2 ≤ m)
    (F : Polynomial ℝ) {c : SmoothIcc α β}
    (hc : ∀ s ∈ Set.Icc α β,
      c.extend s = Real.exp (∫ τ in ξ₀..s,
        separableLogIntegrand hab
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ * t ^ m)
            (contDiff_const.mul (contDiff_id.pow m))) 1 τ)) :
    let a := SmoothIcc.ofContDiff (α := α) (β := β) (f := fun t : ℝ ↦ ν₀ * t ^ m)
      (contDiff_const.mul (contDiff_id.pow m))
    (1 = polyCoeffSum F (innerProdIcc α β a c)) ↔
      1 - F.coeff 1 =
        ∑ k ∈ Finset.Icc 2 F.natDegree,
          F.coeff k * ν₀ ^ (k - 1) * ξ₀ ^ ((1 + m) * (k - 1)) *
            (Real.log |β / α|) ^ (k - 1) := by
  dsimp only
  rw [power_innerProd_eq_one_all hab h0 hν₀ hξ hm hc, polyCoeffSum_eq_coeff_one_add]
  have hsum :
      (∑ k ∈ Finset.Icc 2 F.natDegree,
        F.coeff k * (ν₀ * ξ₀ ^ (1 + m) * Real.log |β / α|) ^ (k - 1)) =
      ∑ k ∈ Finset.Icc 2 F.natDegree,
        F.coeff k * ν₀ ^ (k - 1) * ξ₀ ^ ((1 + m) * (k - 1)) * (Real.log |β / α|) ^ (k - 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, mul_pow, ← pow_mul]
    ring
  rw [hsum]
  constructor <;> intro h <;> linarith

private theorem affine_c_extend_eq {α β ν₀ ν₁ k₁ ξ₀ : ℝ} (hab : α < β) (hν₁ : ν₁ ≠ 0)
    (hpos : ∀ t ∈ Set.Icc α β, 0 < ν₀ + ν₁ * t) (hξ : ξ₀ ∈ Set.Icc α β) {c : SmoothIcc α β}
    (hc : ∀ s ∈ Set.Icc α β,
      c.extend s = Real.exp (∫ τ in ξ₀..s,
        separableLogIntegrand hab
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
            (contDiff_const.add (contDiff_const.mul contDiff_id))) k₁ τ))
    {s : ℝ} (hs : s ∈ Set.Icc α β) :
    c.extend s = ((ν₀ + ν₁ * ξ₀) / (ν₀ + ν₁ * s)) ^ (1 + k₁) := by
  rw [hc s hs]
  have hsub : Set.uIcc ξ₀ s ⊆ Set.Icc α β := Set.uIcc_subset_Icc hξ hs
  have hint :
      (∫ τ in ξ₀..s,
        separableLogIntegrand hab
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
            (contDiff_const.add (contDiff_const.mul contDiff_id))) k₁ τ) =
        ∫ τ in ξ₀..s, -(1 + k₁) * ν₁ / (ν₀ + ν₁ * τ) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [separableLogIntegrand_def]
    exact remark_affine_logDeriv_integrand hab hν₁ hpos (hsub hτ)
  rw [hint, remark_affine_exp_integral hab hpos hξ hs]

private theorem affine_innerProd_integral {α β ν₀ ν₁ k₁ ξ₀ : ℝ} (hab : α < β) (hν₁ : ν₁ ≠ 0)
    (hpos : ∀ t ∈ Set.Icc α β, 0 < ν₀ + ν₁ * t) (hξ : ξ₀ ∈ Set.Icc α β) {c : SmoothIcc α β}
    (hc : ∀ s ∈ Set.Icc α β,
      c.extend s = Real.exp (∫ τ in ξ₀..s,
        separableLogIntegrand hab
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
            (contDiff_const.add (contDiff_const.mul contDiff_id))) k₁ τ)) :
    innerProdIcc α β
        (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
          (contDiff_const.add (contDiff_const.mul contDiff_id))) c =
      (ν₀ + ν₁ * ξ₀) ^ (1 + k₁) * ∫ s in α..β, (ν₀ + ν₁ * s) ^ (-k₁) := by
  have hξpos : 0 < ν₀ + ν₁ * ξ₀ := hpos ξ₀ hξ
  rw [innerProdIcc_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hab.le] at hs
  have hspos : 0 < ν₀ + ν₁ * s := hpos s hs
  rw [SmoothIcc.ofContDiff_extend_of_mem α β _ hs, affine_c_extend_eq hab hν₁ hpos hξ hc hs,
    Real.div_rpow hξpos.le hspos.le, div_eq_mul_inv, ← Real.rpow_neg hspos.le]
  have hpow : (ν₀ + ν₁ * s) * (ν₀ + ν₁ * s) ^ (-(1 + k₁)) = (ν₀ + ν₁ * s) ^ (-k₁) := by
    conv_lhs => lhs; rw [← Real.rpow_one (ν₀ + ν₁ * s)]
    rw [← Real.rpow_add hspos]
    ring_nf
  calc
    (ν₀ + ν₁ * s) * ((ν₀ + ν₁ * ξ₀) ^ (1 + k₁) * (ν₀ + ν₁ * s) ^ (-(1 + k₁)))
      = (ν₀ + ν₁ * ξ₀) ^ (1 + k₁) * ((ν₀ + ν₁ * s) * (ν₀ + ν₁ * s) ^ (-(1 + k₁))) := by ring
    _ = (ν₀ + ν₁ * ξ₀) ^ (1 + k₁) * (ν₀ + ν₁ * s) ^ (-k₁) := by rw [hpow]

/-- Affine-coefficient polynomial compatibility integral equation (`main.tex` lines 508--512) for
`a(t) = ν₀ + ν₁ * t` on a positivity interval `[α, β]`. -/
theorem remark_poly_compat_affine_integral {α β ν₀ ν₁ k₁ ξ₀ : ℝ} (hab : α < β) (hν₁ : ν₁ ≠ 0)
    (hpos : ∀ t ∈ Set.Icc α β, 0 < ν₀ + ν₁ * t) (hξ : ξ₀ ∈ Set.Icc α β) (F : Polynomial ℝ)
    {c : SmoothIcc α β}
    (hc : ∀ s ∈ Set.Icc α β,
      c.extend s = Real.exp (∫ τ in ξ₀..s,
        separableLogIntegrand hab
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
            (contDiff_const.add (contDiff_const.mul contDiff_id))) k₁ τ)) :
    let a := SmoothIcc.ofContDiff (α := α) (β := β) (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
      (contDiff_const.add (contDiff_const.mul contDiff_id))
    (k₁ = polyCoeffSum F (innerProdIcc α β a c)) ↔
      k₁ = F.coeff 1 +
        ∑ k ∈ Finset.Icc 2 F.natDegree,
          F.coeff k * (ν₀ + ν₁ * ξ₀) ^ ((1 + k₁) * ((k - 1 : ℕ) : ℝ)) *
            (∫ s in α..β, (ν₀ + ν₁ * s) ^ (-k₁)) ^ (k - 1) := by
  dsimp only
  have hξpos : 0 < ν₀ + ν₁ * ξ₀ := hpos ξ₀ hξ
  rw [affine_innerProd_integral hab hν₁ hpos hξ hc, polyCoeffSum_eq_coeff_one_add]
  have hsum :
      (∑ k ∈ Finset.Icc 2 F.natDegree,
        F.coeff k * ((ν₀ + ν₁ * ξ₀) ^ (1 + k₁) * ∫ s in α..β, (ν₀ + ν₁ * s) ^ (-k₁)) ^ (k - 1)) =
      ∑ k ∈ Finset.Icc 2 F.natDegree,
        F.coeff k * (ν₀ + ν₁ * ξ₀) ^ ((1 + k₁) * ((k - 1 : ℕ) : ℝ)) *
          (∫ s in α..β, (ν₀ + ν₁ * s) ^ (-k₁)) ^ (k - 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← Real.rpow_natCast ((ν₀ + ν₁ * ξ₀) ^ (1 + k₁)) (k - 1),
      ← Real.rpow_mul hξpos.le]
    ring
  rw [hsum]

/-- Affine-coefficient polynomial compatibility equation when `k₁ ≠ 1` (`main.tex` lines
515--520). -/
theorem remark_poly_compat_affine_ne_one {α β ν₀ ν₁ k₁ ξ₀ : ℝ} (hab : α < β) (hν₁ : ν₁ ≠ 0)
    (hpos : ∀ t ∈ Set.Icc α β, 0 < ν₀ + ν₁ * t) (hξ : ξ₀ ∈ Set.Icc α β) (hk₁ : k₁ ≠ 1)
    (F : Polynomial ℝ) {c : SmoothIcc α β}
    (hc : ∀ s ∈ Set.Icc α β,
      c.extend s = Real.exp (∫ τ in ξ₀..s,
        separableLogIntegrand hab
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
            (contDiff_const.add (contDiff_const.mul contDiff_id))) k₁ τ)) :
    let a := SmoothIcc.ofContDiff (α := α) (β := β) (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
      (contDiff_const.add (contDiff_const.mul contDiff_id))
    (k₁ = polyCoeffSum F (innerProdIcc α β a c)) ↔
      ∑ k ∈ Finset.Icc 2 F.natDegree,
        (F.coeff k * (ν₀ + ν₁ * ξ₀) ^ ((1 + k₁) * ((k - 1 : ℕ) : ℝ)) /
          (ν₁ * (1 - k₁)) ^ (k - 1)) *
          ((ν₀ + ν₁ * β) ^ (1 - k₁) - (ν₀ + ν₁ * α) ^ (1 - k₁)) ^ (k - 1) =
        k₁ - F.coeff 1 := by
  dsimp only
  have hQ :
      innerProdIcc α β
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
            (contDiff_const.add (contDiff_const.mul contDiff_id))) c =
        (ν₀ + ν₁ * ξ₀) ^ (1 + k₁) *
          (((ν₀ + ν₁ * β) ^ (1 - k₁) - (ν₀ + ν₁ * α) ^ (1 - k₁)) / (ν₁ * (1 - k₁))) := by
    rw [innerProdIcc_def]
    have hcgr :
        (∫ s in α..β,
          (SmoothIcc.ofContDiff (α := α) (β := β) (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
            (contDiff_const.add (contDiff_const.mul contDiff_id))).extend s * c.extend s) =
          ∫ s in α..β, (ν₀ + ν₁ * s) * ((ν₀ + ν₁ * ξ₀) / (ν₀ + ν₁ * s)) ^ (1 + k₁) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hab.le] at hs
      rw [SmoothIcc.ofContDiff_extend_of_mem α β _ hs, affine_c_extend_eq hab hν₁ hpos hξ hc hs]
    rw [hcgr, remark_affine_integral_ne hab hν₁ hpos hξ hk₁]
  have hξpos : 0 < ν₀ + ν₁ * ξ₀ := hpos ξ₀ hξ
  rw [hQ, polyCoeffSum_eq_coeff_one_add]
  have hsum :
      (∑ k ∈ Finset.Icc 2 F.natDegree,
        F.coeff k *
          ((ν₀ + ν₁ * ξ₀) ^ (1 + k₁) *
            (((ν₀ + ν₁ * β) ^ (1 - k₁) - (ν₀ + ν₁ * α) ^ (1 - k₁)) /
              (ν₁ * (1 - k₁)))) ^ (k - 1)) =
      ∑ k ∈ Finset.Icc 2 F.natDegree,
        (F.coeff k * (ν₀ + ν₁ * ξ₀) ^ ((1 + k₁) * ((k - 1 : ℕ) : ℝ)) /
          (ν₁ * (1 - k₁)) ^ (k - 1)) *
          ((ν₀ + ν₁ * β) ^ (1 - k₁) - (ν₀ + ν₁ * α) ^ (1 - k₁)) ^ (k - 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, div_pow, ← Real.rpow_natCast ((ν₀ + ν₁ * ξ₀) ^ (1 + k₁)) (k - 1),
      ← Real.rpow_mul hξpos.le]
    ring
  rw [hsum]
  constructor <;> intro h <;> linarith

private theorem affine_same_sign_of_ne_zero {α β ν₀ ν₁ : ℝ} (hab : α < β)
    (hne : ∀ t ∈ Set.Icc α β, ν₀ + ν₁ * t ≠ 0) :
    (∀ t ∈ Set.Icc α β, 0 < ν₀ + ν₁ * t) ∨ (∀ t ∈ Set.Icc α β, ν₀ + ν₁ * t < 0) := by
  have hα := hne α (Set.left_mem_Icc.mpr hab.le)
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · right
    intro t ht
    rcases lt_or_gt_of_ne (hne t ht) with ht_neg | ht_pos
    · exact ht_neg
    · exfalso
      have hcont : ContinuousOn (fun u : ℝ ↦ ν₀ + ν₁ * u) (Set.Icc α t) :=
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      have hmem : (0 : ℝ) ∈ Set.Icc (ν₀ + ν₁ * α) (ν₀ + ν₁ * t) := ⟨hneg.le, ht_pos.le⟩
      rcases intermediate_value_Icc ht.1 hcont hmem with ⟨z, hz, hz0⟩
      exact hne z ⟨hz.1, hz.2.trans ht.2⟩ hz0
  · left
    intro t ht
    rcases lt_or_gt_of_ne (hne t ht) with ht_neg | ht_pos
    · exfalso
      have hcont : ContinuousOn (fun u : ℝ ↦ ν₀ + ν₁ * u) (Set.Icc α t) :=
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      have hmem : (0 : ℝ) ∈ Set.Icc (ν₀ + ν₁ * t) (ν₀ + ν₁ * α) := ⟨ht_neg.le, hpos.le⟩
      rcases intermediate_value_Icc' ht.1 hcont hmem with ⟨z, hz, hz0⟩
      exact hne z ⟨hz.1, hz.2.trans ht.2⟩ hz0
    · exact ht_pos

private theorem affine_innerProd_eq_one_all {α β ν₀ ν₁ ξ₀ : ℝ} (hab : α < β) (hν₁ : ν₁ ≠ 0)
    (hne : ∀ t ∈ Set.Icc α β, ν₀ + ν₁ * t ≠ 0) (hξ : ξ₀ ∈ Set.Icc α β) {c : SmoothIcc α β}
    (hc : ∀ s ∈ Set.Icc α β,
      c.extend s = Real.exp (∫ τ in ξ₀..s,
        separableLogIntegrand hab
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
            (contDiff_const.add (contDiff_const.mul contDiff_id))) 1 τ)) :
    innerProdIcc α β
        (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
          (contDiff_const.add (contDiff_const.mul contDiff_id))) c =
      (ν₀ + ν₁ * ξ₀) ^ 2 * Real.log |(ν₀ + ν₁ * β) / (ν₀ + ν₁ * α)| / ν₁ := by
  let a := SmoothIcc.ofContDiff (α := α) (β := β) (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
    (contDiff_const.add (contDiff_const.mul contDiff_id))
  have ha' : ∀ t ∈ Set.Icc α β, (a.deriv hab).extend t = ν₁ := fun t ht ↦ by
    have hd : HasDerivWithinAt a.extend ν₁ (Set.Icc α β) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ ν₀ + ν₁ * u) (0 + ν₁ * 1) t :=
        (hasDerivAt_const t ν₀).add ((hasDerivAt_id t).const_mul ν₁)
      rw [zero_add, mul_one] at h1
      exact h1.hasDerivWithinAt.congr
        (fun u hu ↦ SmoothIcc.ofContDiff_extend_of_mem α β _ hu)
        (SmoothIcc.ofContDiff_extend_of_mem α β _ ht)
    rw [SmoothIcc.deriv_extend_eq hab a ht, hd.derivWithin (uniqueDiffOn_Icc hab t ht)]
  have ha'' : ∀ t ∈ Set.Icc α β, ((a.deriv hab).deriv hab).extend t = 0 := fun t ht ↦ by
    have hd : HasDerivWithinAt (a.deriv hab).extend 0 (Set.Icc α β) t :=
      (hasDerivAt_const t ν₁).hasDerivWithinAt.congr (fun u hu ↦ ha' u hu) (ha' t ht)
    rw [SmoothIcc.deriv_extend_eq hab (a.deriv hab) ht, hd.derivWithin (uniqueDiffOn_Icc hab t ht)]
  have hlog_int : ∀ x ∈ Set.Icc α β, ∀ y ∈ Set.Icc α β,
      ∫ τ in x..y, (ν₀ + ν₁ * τ)⁻¹ = Real.log |(ν₀ + ν₁ * y) / (ν₀ + ν₁ * x)| / ν₁ := by
    intro x hx y hy
    have hsub : Set.uIcc x y ⊆ Set.Icc α β := Set.uIcc_subset_Icc hx hy
    have hcont : ContinuousOn (fun τ : ℝ ↦ (ν₀ + ν₁ * τ)⁻¹) (Set.uIcc x y) :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.inv₀
        fun τ hτ ↦ hne τ (hsub hτ)
    rcases affine_same_sign_of_ne_zero hab hne with hpos | hneg
    · have hd : ∀ τ ∈ Set.uIcc x y,
          HasDerivAt (fun u ↦ Real.log (ν₀ + ν₁ * u) / ν₁) ((ν₀ + ν₁ * τ)⁻¹) τ := fun τ hτ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ ν₀ + ν₁ * u) (0 + ν₁ * 1) τ :=
          (hasDerivAt_const τ ν₀).add ((hasDerivAt_id τ).const_mul ν₁)
        rw [zero_add, mul_one] at h1
        convert (h1.log (hpos τ (hsub hτ)).ne').div_const ν₁ using 1
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable, ← sub_div,
        ← Real.log_div (hpos y hy).ne' (hpos x hx).ne',
        abs_of_pos (div_pos (hpos y hy) (hpos x hx))]
    · have hd : ∀ τ ∈ Set.uIcc x y,
          HasDerivAt (fun u ↦ Real.log (-(ν₀ + ν₁ * u)) / ν₁) ((ν₀ + ν₁ * τ)⁻¹) τ := fun τ hτ ↦ by
        have hp : HasDerivAt (fun u : ℝ ↦ ν₀ + ν₁ * u) (0 + ν₁ * 1) τ :=
          (hasDerivAt_const τ ν₀).add ((hasDerivAt_id τ).const_mul ν₁)
        rw [zero_add, mul_one] at hp
        have h1 : HasDerivAt (fun u : ℝ ↦ -(ν₀ + ν₁ * u)) (-ν₁) τ := hp.neg
        convert (h1.log (neg_pos.mpr (hneg τ (hsub hτ))).ne').div_const ν₁ using 1
        have hnz : ν₀ + ν₁ * τ ≠ 0 := (hneg τ (hsub hτ)).ne
        field_simp
      have hy_pos : 0 < -(ν₀ + ν₁ * y) := neg_pos.mpr (hneg y hy)
      have hx_pos : 0 < -(ν₀ + ν₁ * x) := neg_pos.mpr (hneg x hx)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable, ← sub_div,
        ← Real.log_div hy_pos.ne' hx_pos.ne', neg_div_neg_eq,
        abs_of_pos (div_pos_of_neg_of_neg (hneg y hy) (hneg x hx))]
  have hc_val : ∀ s ∈ Set.Icc α β,
      c.extend s = ((ν₀ + ν₁ * ξ₀) / (ν₀ + ν₁ * s)) ^ 2 := fun s hs ↦ by
    rw [hc s hs]
    have hsub : Set.uIcc ξ₀ s ⊆ Set.Icc α β := Set.uIcc_subset_Icc hξ hs
    have hint :
        (∫ τ in ξ₀..s, separableLogIntegrand hab a 1 τ) =
          (-2 * ν₁) * ∫ τ in ξ₀..s, (ν₀ + ν₁ * τ)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      have hτI := hsub hτ
      have hnz := hne τ hτI
      rw [separableLogIntegrand_def, SmoothIcc.ofContDiff_extend_of_mem α β _ hτI, ha' τ hτI,
        ha'' τ hτI]
      field_simp
      ring
    have hquot_pos : 0 < (ν₀ + ν₁ * s) / (ν₀ + ν₁ * ξ₀) := by
      rcases affine_same_sign_of_ne_zero hab hne with hpos | hneg
      · exact div_pos (hpos s hs) (hpos ξ₀ hξ)
      · exact div_pos_of_neg_of_neg (hneg s hs) (hneg ξ₀ hξ)
    have hquot_pos' : 0 < (ν₀ + ν₁ * ξ₀) / (ν₀ + ν₁ * s) := by
      have hi := inv_pos.mpr hquot_pos
      rwa [inv_div] at hi
    rw [hint, hlog_int ξ₀ hξ s hs, abs_of_pos hquot_pos]
    have hexp_eq :
        (-2 * ν₁) * (Real.log ((ν₀ + ν₁ * s) / (ν₀ + ν₁ * ξ₀)) / ν₁) =
          Real.log ((ν₀ + ν₁ * ξ₀) / (ν₀ + ν₁ * s)) * (2 : ℕ) := by
      rw [← inv_div (ν₀ + ν₁ * ξ₀) (ν₀ + ν₁ * s), Real.log_inv]
      field_simp
      ring
    rw [hexp_eq, ← Real.rpow_def_of_pos hquot_pos', Real.rpow_natCast]
  rw [innerProdIcc_def]
  have hcongr :
      (∫ s in α..β, a.extend s * c.extend s) =
        (ν₀ + ν₁ * ξ₀) ^ 2 * ∫ s in α..β, (ν₀ + ν₁ * s)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hs
    have hnz := hne s hs
    rw [SmoothIcc.ofContDiff_extend_of_mem α β _ hs, hc_val s hs, div_pow]
    field_simp
  rw [hcongr,
    hlog_int α (Set.left_mem_Icc.mpr hab.le) β (Set.right_mem_Icc.mpr hab.le), mul_div_assoc]

/-- Affine-coefficient polynomial compatibility equation when `k₁ = 1` on any interval `[α, β]`
where `ν₀ + ν₁ * t ≠ 0` (`main.tex` lines 522--526). -/
theorem remark_poly_compat_affine_eq_one {α β ν₀ ν₁ ξ₀ : ℝ} (hab : α < β) (hν₁ : ν₁ ≠ 0)
    (hne : ∀ t ∈ Set.Icc α β, ν₀ + ν₁ * t ≠ 0) (hξ : ξ₀ ∈ Set.Icc α β) (F : Polynomial ℝ)
    {c : SmoothIcc α β}
    (hc : ∀ s ∈ Set.Icc α β,
      c.extend s = Real.exp (∫ τ in ξ₀..s,
        separableLogIntegrand hab
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
            (contDiff_const.add (contDiff_const.mul contDiff_id))) 1 τ)) :
    let a := SmoothIcc.ofContDiff (α := α) (β := β) (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
      (contDiff_const.add (contDiff_const.mul contDiff_id))
    (1 = polyCoeffSum F (innerProdIcc α β a c)) ↔
      1 = F.coeff 1 +
        ∑ k ∈ Finset.Icc 2 F.natDegree,
          (F.coeff k / ν₁ ^ (k - 1)) * (ν₀ + ν₁ * ξ₀) ^ (2 * (k - 1)) *
            (Real.log |(ν₀ + ν₁ * β) / (ν₀ + ν₁ * α)|) ^ (k - 1) := by
  dsimp only
  rw [affine_innerProd_eq_one_all hab hν₁ hne hξ hc, polyCoeffSum_eq_coeff_one_add]
  have hsum :
      (∑ k ∈ Finset.Icc 2 F.natDegree,
        F.coeff k *
          ((ν₀ + ν₁ * ξ₀) ^ 2 * Real.log |(ν₀ + ν₁ * β) / (ν₀ + ν₁ * α)| / ν₁) ^ (k - 1)) =
      ∑ k ∈ Finset.Icc 2 F.natDegree,
        (F.coeff k / ν₁ ^ (k - 1)) * (ν₀ + ν₁ * ξ₀) ^ (2 * (k - 1)) *
          (Real.log |(ν₀ + ν₁ * β) / (ν₀ + ν₁ * α)|) ^ (k - 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_pow, mul_pow, ← pow_mul]
    ring
  rw [hsum]

/-! ### Reconstructing `a` from `b` (`main.tex` lines 531--534) -/

/-- Inverse reconstruction of `a(t)` from a given nonvanishing differential-operator coefficient
`b(t)` (`main.tex` lines 531--534): if `a(t) = a₀ * exp(∫_{ξ₀}^t λ / (k₁ * b(τ)) dτ)` with
`a₀ ≠ 0`, `k₁ ≠ 0`, `λ ≠ 0`, then `omegaA hab a = [α, β]` and
`b(t) = a(t) * λ / (k₁ * a'(t))` on `[α, β]`. -/
theorem remark_reconstruct_a_from_b {α β k₁ lam a₀ ξ₀ : ℝ} (hab : α < β) (hk₁ : k₁ ≠ 0)
    (hlam : lam ≠ 0) (ha₀ : a₀ ≠ 0) (hξ : ξ₀ ∈ Set.Icc α β) (a b : SmoothIcc α β)
    (hb_nz : ∀ t ∈ Set.Icc α β, b.extend t ≠ 0)
    (ha_rep : ∀ t ∈ Set.Icc α β,
      a.extend t = a₀ * Real.exp (∫ τ in ξ₀..t, lam / (k₁ * b.extend τ))) :
    omegaA hab a = Set.Icc α β ∧
      ∀ t ∈ Set.Icc α β, b.extend t = a.extend t * lam / (k₁ * (a.deriv hab).extend t) := by
  let r : ℝ → ℝ := fun τ ↦ lam / (k₁ * b.extend τ)
  have hr_cont : ContinuousOn r (Set.Icc α β) :=
    continuousOn_const.div (continuousOn_const.mul b.continuousOn_extend)
      fun τ hτ ↦ mul_ne_zero hk₁ (hb_nz τ hτ)
  have ha_deriv : ∀ t ∈ Set.Icc α β, (a.deriv hab).extend t = a.extend t * r t := by
    intro t ht
    have : Fact (t ∈ Set.Icc α β) := ⟨ht⟩
    have hr_int : IntervalIntegrable r volume ξ₀ t :=
      (hr_cont.mono (Set.uIcc_subset_Icc hξ ht)).intervalIntegrable
    have hr_meas : StronglyMeasurableAtFilter r (𝓝[Set.Icc α β] t) volume :=
      hr_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    have hI : HasDerivWithinAt (fun w ↦ ∫ τ in ξ₀..w, r τ) (r t) (Set.Icc α β) t :=
      intervalIntegral.integral_hasDerivWithinAt_right hr_int hr_meas (hr_cont t ht)
    have hExp : HasDerivWithinAt (fun w ↦ a₀ * Real.exp (∫ τ in ξ₀..w, r τ))
        (a₀ * (Real.exp (∫ τ in ξ₀..t, r τ) * r t)) (Set.Icc α β) t :=
      hI.exp.const_mul a₀
    have hd : HasDerivWithinAt a.extend (a.extend t * r t) (Set.Icc α β) t := by
      have heq : a₀ * (Real.exp (∫ τ in ξ₀..t, r τ) * r t) = a.extend t * r t := by
        rw [ha_rep t ht, mul_assoc]
      rw [← heq]
      exact hExp.congr (fun u hu ↦ ha_rep u hu) (ha_rep t ht)
    rw [SmoothIcc.deriv_extend_eq hab a ht, hd.derivWithin (uniqueDiffOn_Icc hab t ht)]
  have ha_nz : ∀ t ∈ Set.Icc α β, a.extend t ≠ 0 := fun t ht ↦ by
    rw [ha_rep t ht]
    exact mul_ne_zero ha₀ (Real.exp_pos _).ne'
  have hr_nz : ∀ t ∈ Set.Icc α β, r t ≠ 0 := fun t ht ↦
    div_ne_zero hlam (mul_ne_zero hk₁ (hb_nz t ht))
  refine ⟨?_, fun t ht ↦ ?_⟩
  · ext t
    simp only [mem_omegaA_iff, and_iff_left_iff_imp]
    intro ht
    exact ⟨ha_nz t ht, by rw [ha_deriv t ht]; exact mul_ne_zero (ha_nz t ht) (hr_nz t ht)⟩
  · rw [ha_deriv t ht]
    dsimp only [r]
    have h1 := ha_nz t ht
    have h2 := hb_nz t ht
    field_simp

/-! ### Monomial compatibility and root analysis (`main.tex` lines 651--829) -/

/-- General monomial compatibility equation (`\label{EqConditioningCsi0AlphaBetaMuMonomial}`,
`main.tex` lines 661--663). -/
theorem remark_monomial_compat_general {α β δ Q ξ₀ : ℝ} (hab : α < β) (a c : SmoothIcc α β)
    (n : ℕ)
    (hc : ∀ s ∈ Set.Icc α β,
      c.extend s =
        Real.exp (∫ τ in ξ₀..s, separableLogIntegrand hab a (δ * Q ^ (n - 1)) τ)) :
    (Q = innerProdIcc α β a c) ↔
      Q = ∫ s in α..β,
        a.extend s * Real.exp (∫ τ in ξ₀..s, separableLogIntegrand hab a (δ * Q ^ (n - 1)) τ) := by
  rw [innerProdIcc_def]
  have hcongr :
      (∫ s in α..β, a.extend s * c.extend s) =
        ∫ s in α..β, a.extend s *
          Real.exp (∫ τ in ξ₀..s, separableLogIntegrand hab a (δ * Q ^ (n - 1)) τ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hs
    rw [hc s hs]
  rw [hcongr]

/-- Monomial power-coefficient integral compatibility equation
(`\label{EqSubCalculationCsi0GivenMiu}`, `main.tex` lines 668--670). -/
theorem remark_monomial_power_integral {α β ν₀ δ Q ξ₀ : ℝ} (hab : α < β) (hα : 0 < α)
    (hν₀ : ν₀ ≠ 0) (hξ : ξ₀ ∈ Set.Icc α β) {m : ℕ} (hm : 2 ≤ m) (n : ℕ) {c : SmoothIcc α β}
    (hc : ∀ s ∈ Set.Icc α β,
      c.extend s = Real.exp (∫ τ in ξ₀..s,
        separableLogIntegrand hab
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ * t ^ m)
            (contDiff_const.mul (contDiff_id.pow m))) (δ * Q ^ (n - 1)) τ)) :
    let a := SmoothIcc.ofContDiff (α := α) (β := β) (f := fun t : ℝ ↦ ν₀ * t ^ m)
      (contDiff_const.mul (contDiff_id.pow m))
    (Q = innerProdIcc α β a c) ↔
      Q = ν₀ * ξ₀ ^ (1 + δ * Q ^ (n - 1) * m) *
        ∫ s in α..β, s ^ ((m : ℝ) - 1 - δ * Q ^ (n - 1) * m) := by
  dsimp only
  rw [power_innerProd_integral hab hα hν₀ hξ hm hc]

/-- Monomial power-coefficient non-logarithmic compatibility equation
(`\label{EqSubCalculationCsi0GivenMiuIntegralNotLog}`, `main.tex` lines 673--679) when
`δ * Q ^ (n - 1) ≠ 1`. -/
theorem remark_monomial_power_not_log {α β ν₀ δ Q ξ₀ : ℝ} (hab : α < β) (hα : 0 < α)
    (hν₀ : ν₀ ≠ 0) (hξ : ξ₀ ∈ Set.Icc α β) {m : ℕ} (hm : 2 ≤ m) (n : ℕ)
    (hk₁ : δ * Q ^ (n - 1) ≠ 1) {c : SmoothIcc α β}
    (hc : ∀ s ∈ Set.Icc α β,
      c.extend s = Real.exp (∫ τ in ξ₀..s,
        separableLogIntegrand hab
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ * t ^ m)
            (contDiff_const.mul (contDiff_id.pow m))) (δ * Q ^ (n - 1)) τ)) :
    let a := SmoothIcc.ofContDiff (α := α) (β := β) (f := fun t : ℝ ↦ ν₀ * t ^ m)
      (contDiff_const.mul (contDiff_id.pow m))
    (Q = innerProdIcc α β a c) ↔
      Q * (m : ℝ) * (1 - δ * Q ^ (n - 1)) =
        ν₀ * ξ₀ ^ (1 + δ * Q ^ (n - 1) * m) *
          (β ^ ((m : ℝ) * (1 - δ * Q ^ (n - 1))) - α ^ ((m : ℝ) * (1 - δ * Q ^ (n - 1)))) := by
  dsimp only
  have hQ :
      innerProdIcc α β
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ * t ^ m)
            (contDiff_const.mul (contDiff_id.pow m))) c =
        ν₀ * ξ₀ ^ (1 + δ * Q ^ (n - 1) * m) *
          ((β ^ ((m : ℝ) * (1 - δ * Q ^ (n - 1))) - α ^ ((m : ℝ) * (1 - δ * Q ^ (n - 1)))) /
            ((m : ℝ) * (1 - δ * Q ^ (n - 1)))) := by
    rw [innerProdIcc_def]
    have hcgr :
        (∫ s in α..β,
          (SmoothIcc.ofContDiff (α := α) (β := β) (f := fun t : ℝ ↦ ν₀ * t ^ m)
            (contDiff_const.mul (contDiff_id.pow m))).extend s * c.extend s) =
          ∫ s in α..β, (ν₀ * s ^ m) * (ξ₀ / s) ^ (1 + δ * Q ^ (n - 1) * m) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hab.le] at hs
      rw [SmoothIcc.ofContDiff_extend_of_mem α β _ hs, power_c_extend_eq hab hα hν₀ hξ hm hc hs]
    rw [hcgr, remark_power_integral_ne hab hα hξ hm hk₁]
  have hden : (m : ℝ) * (1 - δ * Q ^ (n - 1)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (sub_ne_zero.mpr hk₁.symm)
  rw [hQ]
  constructor <;> intro h
  · calc
      Q * (m : ℝ) * (1 - δ * Q ^ (n - 1))
        = (ν₀ * ξ₀ ^ (1 + δ * Q ^ (n - 1) * m) *
            ((β ^ ((m : ℝ) * (1 - δ * Q ^ (n - 1))) - α ^ ((m : ℝ) * (1 - δ * Q ^ (n - 1)))) /
              ((m : ℝ) * (1 - δ * Q ^ (n - 1))))) * ((m : ℝ) * (1 - δ * Q ^ (n - 1))) := by
          rw [← h]; ring
      _ = _ := by field_simp
  · field_simp
    linarith

/-- Repaired positive-root characterization for the monomial power equation (`main.tex` lines
682--700): for `ξ₀ > 0` and `1 + δ * m * Q ^ (n - 1) ≠ 0`, a solution `ξ₀ > 0` exists if and only
if `R = (Q / ν₀) * (m * (1 - δ * Q ^ (n - 1)) / Δ) > 0` (without the extra `Q` factor of lines
684/696), in which case `ξ₀ = exp(log R / (1 + δ * m * Q ^ (n - 1)))`. -/
theorem remark_monomial_power_pos_root_iff {α β ν₀ δ Q ξ₀ : ℝ} (hν₀ : ν₀ ≠ 0) (hQ : Q ≠ 0)
    {m : ℕ} (hm : 2 ≤ m) (n : ℕ) (hk₁ : δ * Q ^ (n - 1) ≠ 1)
    (hp : 1 + δ * (m : ℝ) * Q ^ (n - 1) ≠ 0)
    (hΔ : β ^ ((m : ℝ) * (1 - δ * Q ^ (n - 1))) - α ^ ((m : ℝ) * (1 - δ * Q ^ (n - 1))) ≠ 0)
    (hξ : 0 < ξ₀) :
    let k₁ := δ * Q ^ (n - 1)
    let Δ := β ^ ((m : ℝ) * (1 - k₁)) - α ^ ((m : ℝ) * (1 - k₁))
    let R := (Q / ν₀) * ((m : ℝ) * (1 - k₁) / Δ)
    (Q * (m : ℝ) * (1 - k₁) = ν₀ * ξ₀ ^ (1 + k₁ * m) * Δ) ↔
      0 < R ∧ ξ₀ = Real.exp ((1 / (1 + δ * (m : ℝ) * Q ^ (n - 1))) * Real.log R) := by
  dsimp only
  set k₁ := δ * Q ^ (n - 1)
  set Δ := β ^ ((m : ℝ) * (1 - k₁)) - α ^ ((m : ℝ) * (1 - k₁))
  set R := (Q / ν₀) * ((m : ℝ) * (1 - k₁) / Δ)
  have hp' : 1 + k₁ * (m : ℝ) = 1 + δ * (m : ℝ) * Q ^ (n - 1) := by dsimp [k₁]; ring
  have hR_ne : R ≠ 0 := mul_ne_zero (div_ne_zero hQ hν₀)
    (div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (sub_ne_zero.mpr hk₁.symm)) hΔ)
  have heq_iff :
      (Q * (m : ℝ) * (1 - k₁) = ν₀ * ξ₀ ^ (1 + k₁ * m) * Δ) ↔ ξ₀ ^ (1 + k₁ * m) = R := by
    dsimp only [R]
    constructor <;> intro h
    · field_simp
      linarith
    · have h1 : ξ₀ ^ (1 + k₁ * m) * (ν₀ * Δ) = Q * (m : ℝ) * (1 - k₁) := by
        rw [h]; field_simp
      linarith
  rw [heq_iff, hp']
  constructor
  · intro hrpow
    have hRpos : 0 < R := hrpow ▸ Real.rpow_pos_of_pos hξ _
    refine ⟨hRpos, ?_⟩
    rw [← hrpow, Real.rpow_def_of_pos hξ]
    have hlog :
        1 / (1 + δ * (m : ℝ) * Q ^ (n - 1)) *
            Real.log (Real.exp (Real.log ξ₀ * (1 + δ * (m : ℝ) * Q ^ (n - 1)))) =
          Real.log ξ₀ := by
      rw [Real.log_exp]
      field_simp
    rw [hlog, Real.exp_log hξ]
  · rintro ⟨hRpos, hξ_eq⟩
    rw [hξ_eq, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    have hmul :
        1 / (1 + δ * (m : ℝ) * Q ^ (n - 1)) * Real.log R * (1 + δ * (m : ℝ) * Q ^ (n - 1)) =
          Real.log R := by
      field_simp
    rw [hmul, Real.exp_log hRpos]

/-- Counterexample refuting `main.tex` line 696: on `[1, 2]` with `m = 2`, `n = 2`, `δ = 1`,
`Q = -1`, `ν₀ = -2 / 5`, and `ξ₀ = 3 / 2 ∈ [1, 2]`, the sign test of line 696 with the extra
factor of `Q` is strictly negative (`-2 / 3 < 0`, where line 696 claims no real solution exists),
yet `ξ₀ = 3 / 2 > 0` satisfies both `\eqref{EqSubCalculationCsi0GivenMiuIntegralNotLog}` and
`Q = innerProdIcc 1 2 a c`. -/
theorem remark_monomial_power_pos_root_orig_counterexample :
    let α : ℝ := 1
    let β : ℝ := 2
    let m : ℕ := 2
    let n : ℕ := 2
    let δ : ℝ := 1
    let Q : ℝ := -1
    let ν₀ : ℝ := -2 / 5
    let ξ₀ : ℝ := 3 / 2
    let k₁ := δ * Q ^ (n - 1)
    let Δ := β ^ ((m : ℝ) * (1 - k₁)) - α ^ ((m : ℝ) * (1 - k₁))
    1 + δ * (m : ℝ) * Q ^ (n - 1) ≠ 0 ∧
      0 < ξ₀ ∧ ξ₀ ∈ Set.Icc α β ∧
      (Q / ν₀) * (Q * (m : ℝ) * (1 - k₁) / Δ) < 0 ∧
      Q * (m : ℝ) * (1 - k₁) = ν₀ * ξ₀ ^ (1 + k₁ * m) * Δ := by
  dsimp only
  simp only [Nat.reduceSub, Nat.cast_ofNat]
  have hΔ : (2 : ℝ) ^ ((2 : ℝ) * (1 - 1 * (-1 : ℝ) ^ 1)) -
      (1 : ℝ) ^ ((2 : ℝ) * (1 - 1 * (-1 : ℝ) ^ 1)) = 15 := by
    rw [show (2 : ℝ) * (1 - 1 * (-1 : ℝ) ^ 1) = (4 : ℕ) by norm_num, Real.rpow_natCast,
      Real.rpow_natCast]
    norm_num
  have hξpow : (3 / 2 : ℝ) ^ (1 + 1 * (-1 : ℝ) ^ 1 * (2 : ℝ)) = 2 / 3 := by
    rw [show (1 + 1 * (-1 : ℝ) ^ 1 * (2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [hΔ]; norm_num
  · rw [hΔ, hξpow]; norm_num

/-- Zero-exponent subcase `1 + δ * m * Q ^ (n - 1) = 0` (`main.tex` lines 702--705): the power
compatibility equation holds if and only if `Q = ν₀ * (β ^ (m + 1) - α ^ (m + 1)) / (m + 1)`. -/
theorem remark_monomial_power_zero_exp {α β ν₀ δ Q ξ₀ : ℝ} {m : ℕ} (hm : 2 ≤ m) (n : ℕ)
    (hp0 : 1 + δ * (m : ℝ) * Q ^ (n - 1) = 0) :
    (Q * (m : ℝ) * (1 - δ * Q ^ (n - 1)) =
      ν₀ * ξ₀ ^ (1 + δ * Q ^ (n - 1) * m) *
        (β ^ ((m : ℝ) * (1 - δ * Q ^ (n - 1))) - α ^ ((m : ℝ) * (1 - δ * Q ^ (n - 1))))) ↔
      Q = ν₀ * ((β ^ (m + 1) - α ^ (m + 1)) / ((m : ℝ) + 1)) := by
  have hp' : 1 + δ * Q ^ (n - 1) * (m : ℝ) = 0 := by linarith
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hexp : (m : ℝ) * (1 - δ * Q ^ (n - 1)) = ((m + 1 : ℕ) : ℝ) := by
    push_cast; linarith
  rw [hp', Real.rpow_zero, mul_one, hexp, Real.rpow_natCast, Real.rpow_natCast]
  have hlhs : Q * (m : ℝ) * (1 - δ * Q ^ (n - 1)) = Q * ((m : ℝ) + 1) := by
    calc
      Q * (m : ℝ) * (1 - δ * Q ^ (n - 1)) = Q * ((m : ℝ) * (1 - δ * Q ^ (n - 1))) := by ring
      _ = Q * ((m : ℝ) + 1) := by rw [hexp]; push_cast; rfl
  rw [hlhs]
  constructor <;> intro h
  · field_simp
    linarith
  · rw [h]
    field_simp

/-- Boundary `ξ₀ = 0` subcase when `1 + δ * m * Q ^ (n - 1) > 0` (`main.tex` lines 707--708):
since `0 ^ p = 0` for `p > 0`, no nonzero `Q` satisfies the compatibility equation at `ξ₀ = 0`. -/
theorem remark_monomial_power_xi_zero_no_sol {α β ν₀ δ Q : ℝ} (hQ : Q ≠ 0) {m : ℕ} (hm : 2 ≤ m)
    (n : ℕ) (hk₁ : δ * Q ^ (n - 1) ≠ 1) (hp : 0 < 1 + δ * (m : ℝ) * Q ^ (n - 1)) :
    Q * (m : ℝ) * (1 - δ * Q ^ (n - 1)) ≠
      ν₀ * (0 : ℝ) ^ (1 + δ * Q ^ (n - 1) * m) *
        (β ^ ((m : ℝ) * (1 - δ * Q ^ (n - 1))) - α ^ ((m : ℝ) * (1 - δ * Q ^ (n - 1)))) := by
  have hp' : 0 < 1 + δ * Q ^ (n - 1) * (m : ℝ) := by linarith
  rw [Real.zero_rpow hp'.ne', mul_zero, zero_mul]
  exact mul_ne_zero (mul_ne_zero hQ (Nat.cast_ne_zero.mpr (by omega))) (sub_ne_zero.mpr hk₁.symm)

private theorem neg_zpow_two_mul (x : ℝ) (k : ℤ) : (-x) ^ (2 * k) = x ^ (2 * k) := by
  rw [zpow_mul, zpow_two, neg_mul_neg, ← zpow_two, ← zpow_mul]

/-- Real `l₂`-th root parity characterization for negative bases `w < 0` and irreducible rational
exponents `l₁ / l₂` (`main.tex` lines 710--727 and 796--808), formulated via a genuine real
`l₂`-th root `u` (`u ^ l₂ = w` and `u ^ l₁ = R`) without totalized negative-base real powers:
* if `Even l₂`, no real `u` satisfies `u ^ l₂ = w`;
* if `R < 0` and `Even l₁`, no real `u` satisfies `u ^ l₂ = w ∧ u ^ l₁ = R`;
* if `R < 0`, `Odd l₁`, and `Odd l₂` (`l₁ ≠ 0`), then `u = -((-R) ^ (1 / (l₁ : ℝ)))` gives the
  unique negative solution `w = -(((-R) ^ (l₂ : ℝ)) ^ (1 / (l₁ : ℝ)))`;
* if `R > 0`, `Odd l₁`, and `Odd l₂`, no real `u` satisfies `u ^ l₂ = w < 0 ∧ u ^ l₁ = R`;
* if `R > 0`, `Even l₁`, and `Odd l₂` (`l₁ ≠ 0`), then `u = -(R ^ (1 / (l₁ : ℝ)))` gives a
  negative solution `w = -((R ^ (l₂ : ℝ)) ^ (1 / (l₁ : ℝ)))`. -/
theorem remark_monomial_neg_base_rat_roots (l₁ : ℤ) {l₂ : ℕ} (hl₂ : 0 < l₂) (R : ℝ) :
    (Even l₂ → ∀ w < (0 : ℝ), ¬ ∃ u : ℝ, u ^ l₂ = w ∧ u ^ l₁ = R) ∧
      (R < 0 → Even l₁ → ∀ w < (0 : ℝ), ¬ ∃ u : ℝ, u ^ l₂ = w ∧ u ^ l₁ = R) ∧
      (R < 0 → Odd l₁ → Odd l₂ →
        ∃ w < (0 : ℝ), (∃ u : ℝ, u ^ l₂ = w ∧ u ^ l₁ = R) ∧
          w = -(((-R) ^ (l₂ : ℝ)) ^ (1 / (l₁ : ℝ)))) ∧
      (0 < R → Odd l₁ → Odd l₂ → ∀ w < (0 : ℝ), ¬ ∃ u : ℝ, u ^ l₂ = w ∧ u ^ l₁ = R) ∧
      (0 < R → Even l₁ → Odd l₂ → l₁ ≠ 0 →
        ∃ w < (0 : ℝ), (∃ u : ℝ, u ^ l₂ = w ∧ u ^ l₁ = R) ∧
          w = -((R ^ (l₂ : ℝ)) ^ (1 / (l₁ : ℝ)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨k, rfl⟩ w hw ⟨u, rfl, _⟩
    have hnn : 0 ≤ u ^ (k + k) := by rw [pow_add, ← sq]; exact sq_nonneg (u ^ k)
    linarith
  · intro hR hl₁ w _ ⟨u, _, huR⟩
    have hnn : 0 ≤ u ^ l₁ := by
      rcases hl₁ with ⟨k, rfl⟩
      rw [show k + k = 2 * k by ring, zpow_mul]
      exact zpow_nonneg (sq_nonneg u) k
    linarith
  · intro hR hl₁ hl₂_odd
    have hl₁_ne : (l₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; simp at hl₁)
    have hnegR : 0 < -R := neg_pos.mpr hR
    let v : ℝ := (-R) ^ (1 / (l₁ : ℝ))
    have hv_pos : 0 < v := Real.rpow_pos_of_pos hnegR _
    let u : ℝ := -v
    have hu_neg : u < 0 := neg_lt_zero.mpr hv_pos
    have hv_zpow : v ^ l₁ = -R := by
      rw [← Real.rpow_intCast v l₁, ← Real.rpow_mul hnegR.le, div_mul_cancel₀ 1 hl₁_ne,
        Real.rpow_one]
    have hu_l₁ : u ^ l₁ = R := by
      rcases hl₁ with ⟨k, rfl⟩
      have hodd_neg : (-v) ^ (2 * k + 1) = -(v ^ (2 * k + 1)) := by
        rw [zpow_add₀ (neg_ne_zero.mpr hv_pos.ne'), zpow_one, neg_zpow_two_mul,
          zpow_add₀ hv_pos.ne', zpow_one]
        ring
      dsimp only [u]
      rw [hodd_neg, hv_zpow, neg_neg]
    have hu_l₂ : u ^ l₂ = -(((-R) ^ (l₂ : ℝ)) ^ (1 / (l₁ : ℝ))) := by
      dsimp only [u, v]
      rw [Odd.neg_pow hl₂_odd, ← Real.rpow_natCast, ← Real.rpow_mul hnegR.le,
        ← Real.rpow_mul hnegR.le, mul_comm (1 / (l₁ : ℝ)) (l₂ : ℝ)]
    exact ⟨u ^ l₂, Odd.pow_neg hl₂_odd hu_neg, ⟨u, rfl, hu_l₁⟩, hu_l₂⟩
  · intro hR hl₁ hl₂_odd w hw ⟨u, huw, huR⟩
    have hu_neg : u < 0 := by
      by_contra hnn
      push Not at hnn
      linarith [pow_nonneg hnn l₂, huw]
    rcases hl₁ with ⟨k, rfl⟩
    have hu_zneg : u ^ (2 * k + 1) < 0 := by
      have hv : 0 < (-u) ^ (2 * k + 1) := zpow_pos (neg_pos.mpr hu_neg) _
      have heq : u ^ (2 * k + 1) = -((-u) ^ (2 * k + 1)) := by
        have hnz : u ≠ 0 := hu_neg.ne
        rw [zpow_add₀ (neg_ne_zero.mpr hnz), zpow_one, neg_zpow_two_mul, zpow_add₀ hnz, zpow_one]
        ring
      linarith
    linarith
  · intro hR hl₁ hl₂_odd hl₁_nz
    have hl₁_ne : (l₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hl₁_nz
    let v : ℝ := R ^ (1 / (l₁ : ℝ))
    have hv_pos : 0 < v := Real.rpow_pos_of_pos hR _
    let u : ℝ := -v
    have hu_neg : u < 0 := neg_lt_zero.mpr hv_pos
    have hv_zpow : v ^ l₁ = R := by
      rw [← Real.rpow_intCast v l₁, ← Real.rpow_mul hR.le, div_mul_cancel₀ 1 hl₁_ne,
        Real.rpow_one]
    have hu_l₁ : u ^ l₁ = R := by
      rcases hl₁ with ⟨k, rfl⟩
      dsimp only [u]
      rw [show k + k = 2 * k by ring, neg_zpow_two_mul, ← show k + k = 2 * k by ring, hv_zpow]
    have hu_l₂ : u ^ l₂ = -((R ^ (l₂ : ℝ)) ^ (1 / (l₁ : ℝ))) := by
      dsimp only [u, v]
      rw [Odd.neg_pow hl₂_odd, ← Real.rpow_natCast, ← Real.rpow_mul hR.le,
        ← Real.rpow_mul hR.le, mul_comm (1 / (l₁ : ℝ)) (l₂ : ℝ)]
    exact ⟨u ^ l₂, Odd.pow_neg hl₂_odd hu_neg, ⟨u, rfl, hu_l₁⟩, hu_l₂⟩

/-- Irrational-exponent remark (`main.tex` lines 729 and 810): an irrational exponent `p` admits
no rational representation `l₁ / l₂` (`l₂ ≠ 0`). -/
theorem remark_irrational_exp_no_rational_rep {p : ℝ} (hp : Irrational p) :
    ¬ ∃ (l₁ : ℤ) (l₂ : ℕ), l₂ ≠ 0 ∧ p = (l₁ : ℝ) / (l₂ : ℝ) := by
  rintro ⟨l₁, l₂, _, rfl⟩
  exact hp ⟨(l₁ : ℚ) / (l₂ : ℚ), by push_cast; rfl⟩

/-- Monomial power-coefficient logarithmic compatibility equation and root cases
(`\label{EqSubCalculationCsi0GivenMiuIntegralLog}`, `main.tex` lines 731--748) when
`δ * Q ^ (n - 1) = 1` on any interval `[α, β]` with `0 ∉ [α, β]`. -/
theorem remark_monomial_power_log_roots {α β ν₀ Q ξ₀ : ℝ} (hab : α < β)
    (h0 : (0 : ℝ) ∉ Set.Icc α β) (hν₀ : ν₀ ≠ 0) (hQ : Q ≠ 0)
    (hlog : Real.log |β / α| ≠ 0) (hξ : ξ₀ ∈ Set.Icc α β) {m : ℕ} (hm : 2 ≤ m)
    {c : SmoothIcc α β}
    (hc : ∀ s ∈ Set.Icc α β,
      c.extend s = Real.exp (∫ τ in ξ₀..s,
        separableLogIntegrand hab
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ * t ^ m)
            (contDiff_const.mul (contDiff_id.pow m))) 1 τ)) :
    let a := SmoothIcc.ofContDiff (α := α) (β := β) (f := fun t : ℝ ↦ ν₀ * t ^ m)
      (contDiff_const.mul (contDiff_id.pow m))
    let S := Q / (ν₀ * Real.log |β / α|)
    ((Q = innerProdIcc α β a c) ↔ Q = ν₀ * ξ₀ ^ (1 + m) * Real.log |β / α|) ∧
      (Even m → ∃ z : ℝ, Q = ν₀ * z ^ (1 + m) * Real.log |β / α|) ∧
      (Odd m →
        ((∃ z : ℝ, Q = ν₀ * z ^ (1 + m) * Real.log |β / α|) ↔ 0 < S) ∧
        (0 < S → ∀ z : ℝ,
          Q = ν₀ * z ^ (1 + m) * Real.log |β / α| ↔
            z = S ^ (1 / (1 + (m : ℝ))) ∨ z = -(S ^ (1 / (1 + (m : ℝ)))))) := by
  dsimp only
  set S := Q / (ν₀ * Real.log |β / α|)
  have hS_ne : S ≠ 0 := div_ne_zero hQ (mul_ne_zero hν₀ hlog)
  have h1m_pos : (0 : ℝ) < 1 + (m : ℝ) := by positivity
  have h1m_cast : ((1 + m : ℕ) : ℝ) = 1 + (m : ℝ) := by push_cast; ring
  have heq_z : ∀ z : ℝ, Q = ν₀ * z ^ (1 + m) * Real.log |β / α| ↔ z ^ (1 + m) = S := by
    intro z
    dsimp only [S]
    constructor <;> intro h
    · field_simp
      linarith
    · have h1 : z ^ (1 + m) * (ν₀ * Real.log |β / α|) = Q := by rw [h]; field_simp
      linarith
  refine ⟨by rw [power_innerProd_eq_one_all hab h0 hν₀ hξ hm hc], ?_, ?_⟩
  · intro hm_even
    have hodd : Odd (1 + m) := by
      rcases hm_even with ⟨k, rfl⟩
      exact ⟨k, by ring⟩
    by_cases hS : 0 ≤ S
    · refine ⟨S ^ (1 / (1 + (m : ℝ))), (heq_z _).mpr ?_⟩
      rw [← Real.rpow_natCast, h1m_cast, ← Real.rpow_mul hS,
        div_mul_cancel₀ 1 h1m_pos.ne', Real.rpow_one]
    · push Not at hS
      refine ⟨-((-S) ^ (1 / (1 + (m : ℝ)))), (heq_z _).mpr ?_⟩
      rw [Odd.neg_pow hodd, ← Real.rpow_natCast, h1m_cast, ← Real.rpow_mul (neg_pos.mpr hS).le,
        div_mul_cancel₀ 1 h1m_pos.ne', Real.rpow_one, neg_neg]
  · intro hm_odd
    rcases hm_odd with ⟨k, rfl⟩
    have heven : 1 + (2 * k + 1) = 2 * (k + 1) := by ring
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨z, hz⟩
      have hzp := (heq_z z).mp hz
      rw [heven, pow_mul] at hzp
      have hnn : 0 ≤ S := hzp ▸ pow_nonneg (sq_nonneg z) (k + 1)
      exact lt_of_le_of_ne hnn hS_ne.symm
    · intro hSpos
      refine ⟨S ^ (1 / (1 + ((2 * k + 1 : ℕ) : ℝ))), (heq_z _).mpr ?_⟩
      rw [← Real.rpow_natCast, h1m_cast, ← Real.rpow_mul hSpos.le,
        div_mul_cancel₀ 1 h1m_pos.ne', Real.rpow_one]
    · intro hSpos z
      rw [heq_z z]
      let r := S ^ (1 / (1 + ((2 * k + 1 : ℕ) : ℝ)))
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hSpos _
      have hr_pow : r ^ (1 + (2 * k + 1)) = S := by
        dsimp only [r]
        rw [← Real.rpow_natCast, h1m_cast, ← Real.rpow_mul hSpos.le,
          div_mul_cancel₀ 1 h1m_pos.ne', Real.rpow_one]
      constructor
      · intro hz
        rw [← hr_pow] at hz
        have habs : |z| ^ (1 + (2 * k + 1)) = |r| ^ (1 + (2 * k + 1)) := by
          rw [heven, pow_mul, pow_mul, sq_abs, sq_abs, ← pow_mul, ← pow_mul, ← heven, hz]
        have heq_abs : |z| = |r| := by
          calc
            |z| = (|z| ^ (1 + (2 * k + 1))) ^ (1 / ((1 + (2 * k + 1) : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg z),
                mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
            _ = (|r| ^ (1 + (2 * k + 1))) ^ (1 / ((1 + (2 * k + 1) : ℕ) : ℝ)) := by rw [habs]
            _ = |r| := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg r),
                mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
        rw [abs_of_pos hr_pos] at heq_abs
        exact eq_or_eq_neg_of_abs_eq heq_abs
      · rintro (rfl | rfl)
        · exact hr_pow
        · rw [heven, pow_mul, neg_sq, ← pow_mul, ← heven, hr_pow]

/-- Monomial affine-coefficient integral compatibility equation (`main.tex` lines 750--754). -/
theorem remark_monomial_affine_integral {α β ν₀ ν₁ δ Q ξ₀ : ℝ} (hab : α < β) (hν₁ : ν₁ ≠ 0)
    (hpos : ∀ t ∈ Set.Icc α β, 0 < ν₀ + ν₁ * t) (hξ : ξ₀ ∈ Set.Icc α β) (n : ℕ)
    {c : SmoothIcc α β}
    (hc : ∀ s ∈ Set.Icc α β,
      c.extend s = Real.exp (∫ τ in ξ₀..s,
        separableLogIntegrand hab
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
            (contDiff_const.add (contDiff_const.mul contDiff_id))) (δ * Q ^ (n - 1)) τ)) :
    let a := SmoothIcc.ofContDiff (α := α) (β := β) (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
      (contDiff_const.add (contDiff_const.mul contDiff_id))
    (Q = innerProdIcc α β a c) ↔
      Q = (ν₀ + ν₁ * ξ₀) ^ (1 + δ * Q ^ (n - 1)) *
        ∫ s in α..β, (ν₀ + ν₁ * s) ^ (-(δ * Q ^ (n - 1))) := by
  dsimp only
  rw [affine_innerProd_integral hab hν₁ hpos hξ hc]

/-- Repaired monomial affine-coefficient non-logarithmic compatibility equation
(`\label{EqRemarkXiZeroAffineFunctionIntegralNotLog}`, `main.tex` lines 757--761, with `ν₁` in
the numerator correcting `1 / ν₁`). -/
theorem remark_monomial_affine_not_log {α β ν₀ ν₁ δ Q ξ₀ : ℝ} (hab : α < β) (hν₁ : ν₁ ≠ 0)
    (hpos : ∀ t ∈ Set.Icc α β, 0 < ν₀ + ν₁ * t) (hξ : ξ₀ ∈ Set.Icc α β) (n : ℕ)
    (hk₁ : δ * Q ^ (n - 1) ≠ 1)
    (hΔ : (ν₀ + ν₁ * β) ^ (1 - δ * Q ^ (n - 1)) - (ν₀ + ν₁ * α) ^ (1 - δ * Q ^ (n - 1)) ≠ 0)
    {c : SmoothIcc α β}
    (hc : ∀ s ∈ Set.Icc α β,
      c.extend s = Real.exp (∫ τ in ξ₀..s,
        separableLogIntegrand hab
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
            (contDiff_const.add (contDiff_const.mul contDiff_id))) (δ * Q ^ (n - 1)) τ)) :
    let a := SmoothIcc.ofContDiff (α := α) (β := β) (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
      (contDiff_const.add (contDiff_const.mul contDiff_id))
    let k₁ := δ * Q ^ (n - 1)
    (Q = innerProdIcc α β a c) ↔
      (ν₀ + ν₁ * ξ₀) ^ (1 + k₁) =
        ν₁ * Q * (1 - k₁) /
          ((ν₀ + ν₁ * β) ^ (1 - k₁) - (ν₀ + ν₁ * α) ^ (1 - k₁)) := by
  dsimp only
  set k₁ := δ * Q ^ (n - 1)
  have hQ :
      innerProdIcc α β
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
            (contDiff_const.add (contDiff_const.mul contDiff_id))) c =
        (ν₀ + ν₁ * ξ₀) ^ (1 + k₁) *
          (((ν₀ + ν₁ * β) ^ (1 - k₁) - (ν₀ + ν₁ * α) ^ (1 - k₁)) / (ν₁ * (1 - k₁))) := by
    rw [innerProdIcc_def]
    have hcgr :
        (∫ s in α..β,
          (SmoothIcc.ofContDiff (α := α) (β := β) (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
            (contDiff_const.add (contDiff_const.mul contDiff_id))).extend s * c.extend s) =
          ∫ s in α..β, (ν₀ + ν₁ * s) * ((ν₀ + ν₁ * ξ₀) / (ν₀ + ν₁ * s)) ^ (1 + k₁) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hab.le] at hs
      rw [SmoothIcc.ofContDiff_extend_of_mem α β _ hs, affine_c_extend_eq hab hν₁ hpos hξ hc hs]
    rw [hcgr, remark_affine_integral_ne hab hν₁ hpos hξ hk₁]
  have h1k : 1 - k₁ ≠ 0 := sub_ne_zero.mpr hk₁.symm
  rw [hQ]
  constructor <;> intro h
  · rw [h]
    field_simp
  · rw [h]
    field_simp

/-- Counterexample refuting the misplaced `1 / ν₁`, missing `/ ν₁`, and `1 / ν₀` typos in
`main.tex` lines 760, 786, and 798: on `[1, 2]` with `ν₀ = 0`, `ν₁ = 2`, `ξ₀ = 1`,
`a(t) = 2 * t`:
1. For `n = 1, δ = 2` (`k₁ = 2 ≠ 1`), `c(s) = 1 / s^3` gives `Q = 1`, so
   `(ν₀ + ν₁ * ξ₀) ^ (1 + k₁) = 8`, whereas line 760's right-hand side with `1 / ν₁` evaluates to
   `2 ≠ 8` (and line 798's `Q / ν₀` divides by `ν₀ = 0` even though `a(t) = 2t` is nonvanishing).
2. For `n = 1, δ = -1` (`1 + k₁ = 0`), `c(s) = 1` gives `Q = 3`, whereas line 786's formula
   `((ν₀ + ν₁ * β)^2 - (ν₀ + ν₁ * α)^2) / 2` evaluates to `6 ≠ 3`. -/
theorem remark_monomial_affine_not_log_orig_counterexample :
    let α : ℝ := 1
    let β : ℝ := 2
    let ν₀ : ℝ := 0
    let ν₁ : ℝ := 2
    let ξ₀ : ℝ := 1
    let a := SmoothIcc.ofContDiff (α := α) (β := β) (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
      (contDiff_const.add (contDiff_const.mul contDiff_id))
    let c₁ : SmoothIcc α β := SmoothIcc.ofContDiffOn (f := fun s : ℝ ↦ ((ν₀ + ν₁ * ξ₀) /
        (ν₀ + ν₁ * s)) ^ 3)
      ((contDiffOn_const.div (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
        fun s hs ↦ by dsimp only [ν₀, ν₁, α]; linarith [hs.1]).pow 3)
    (ν₁ ≠ 0 ∧ ν₀ = 0 ∧ ∀ t ∈ Set.Icc α β, 0 < ν₀ + ν₁ * t) ∧
      innerProdIcc α β a c₁ = 1 ∧
      (ν₀ + ν₁ * ξ₀) ^ (1 + (2 : ℝ)) ≠
        (1 / ν₁) * (1 * (1 - (2 : ℝ)) /
          ((ν₀ + ν₁ * β) ^ (1 - (2 : ℝ)) - (ν₀ + ν₁ * α) ^ (1 - (2 : ℝ)))) ∧
      innerProdIcc α β a 1 = 3 ∧
      innerProdIcc α β a 1 ≠ ((ν₀ + ν₁ * β) ^ 2 - (ν₀ + ν₁ * α) ^ 2) / 2 := by
  dsimp only
  have hab : (1 : ℝ) < 2 := by norm_num
  have hpos : ∀ t ∈ Set.Icc (1 : ℝ) 2, 0 < (0 : ℝ) + 2 * t := fun t ht ↦ by linarith [ht.1]
  have hξ : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  set a := SmoothIcc.ofContDiff (α := (1 : ℝ)) (β := 2) (f := fun t : ℝ ↦ (0 : ℝ) + 2 * t)
    (contDiff_const.add (contDiff_const.mul contDiff_id))
  set c₁ : SmoothIcc 1 2 := SmoothIcc.ofContDiffOn
    (f := fun s : ℝ ↦ (((0 : ℝ) + 2 * 1) / ((0 : ℝ) + 2 * s)) ^ 3)
    ((contDiffOn_const.div (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
      fun s hs ↦ by linarith [hs.1]).pow 3)
  have hQ₁ : innerProdIcc 1 2 a c₁ = 1 := by
    rw [innerProdIcc_def]
    have hcgr :
        (∫ s in (1 : ℝ)..2, a.extend s * c₁.extend s) =
          ∫ s in (1 : ℝ)..2, ((0 : ℝ) + 2 * s) *
            (((0 : ℝ) + 2 * 1) / ((0 : ℝ) + 2 * s)) ^ (1 + (2 : ℝ)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hab.le] at hs
      rw [SmoothIcc.ofContDiff_extend_of_mem 1 2 _ hs,
        SmoothIcc.ofContDiffOn_extend_of_mem _ hs,
        show (1 + (2 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hcgr, remark_affine_integral_ne hab (by norm_num) hpos hξ (by norm_num)]
    rw [show (1 + (2 : ℝ)) = (3 : ℕ) by norm_num, Real.rpow_natCast,
      show (1 - (2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
    norm_num
  have hQ₂ : innerProdIcc 1 2 a 1 = 3 := by
    rw [innerProdIcc_def]
    have hcgr : (∫ s in (1 : ℝ)..2, a.extend s * (1 : SmoothIcc 1 2).extend s) =
        ∫ s in (1 : ℝ)..2, 2 * s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hab.le] at hs
      rw [SmoothIcc.ofContDiff_extend_of_mem 1 2 _ hs, SmoothIcc.extend_one_of_mem hs]
      ring
    rw [hcgr, intervalIntegral.integral_const_mul, integral_id]
    norm_num
  refine ⟨⟨by norm_num, rfl, hpos⟩, hQ₁, ?_, hQ₂, ?_⟩
  · rw [show (1 + (2 : ℝ)) = (3 : ℕ) by norm_num, Real.rpow_natCast,
      show (1 - (2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
    norm_num
  · rw [hQ₂]; norm_num

/-- Repaired positive-base root characterization for the affine monomial compatibility equation
(`main.tex` lines 765--781): when `ν₀ + ν₁ * ξ₀ > 0`, `ν₁ ≠ 0`, and `1 + k₁ ≠ 0`,
`(ν₀ + ν₁ * ξ₀) ^ (1 + k₁) = R_aff` holds if and only if `0 < R_aff` and
`ξ₀ = -ν₀ / ν₁ + (1 / ν₁) * exp((1 / (1 + k₁)) * log R_aff)`. -/
theorem remark_monomial_affine_pos_root_iff {ν₀ ν₁ k₁ ξ₀ R_aff : ℝ} (hν₁ : ν₁ ≠ 0)
    (hp : 1 + k₁ ≠ 0) (hpos : 0 < ν₀ + ν₁ * ξ₀) :
    ((ν₀ + ν₁ * ξ₀) ^ (1 + k₁) = R_aff) ↔
      0 < R_aff ∧ ξ₀ = -ν₀ / ν₁ + (1 / ν₁) * Real.exp ((1 / (1 + k₁)) * Real.log R_aff) := by
  constructor
  · intro hrpow
    have hR : 0 < R_aff := hrpow ▸ Real.rpow_pos_of_pos hpos _
    refine ⟨hR, ?_⟩
    rw [← hrpow, Real.rpow_def_of_pos hpos, Real.log_exp]
    have hmul : 1 / (1 + k₁) * (Real.log (ν₀ + ν₁ * ξ₀) * (1 + k₁)) = Real.log (ν₀ + ν₁ * ξ₀) := by
      field_simp
    rw [hmul, Real.exp_log hpos]
    field_simp
    ring
  · rintro ⟨hR, hξ⟩
    have hlin : ν₀ + ν₁ * ξ₀ = Real.exp ((1 / (1 + k₁)) * Real.log R_aff) := by
      rw [hξ]; field_simp; ring
    rw [hlin, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    have hmul : 1 / (1 + k₁) * Real.log R_aff * (1 + k₁) = Real.log R_aff := by field_simp
    rw [hmul, Real.exp_log hR]

/-- Repaired zero-exponent subcase `1 + δ * Q ^ (n - 1) = 0` for the affine monomial compatibility
equation (`main.tex` lines 783--787): `(ν₀ + ν₁ * ξ₀) ^ 0 = 1`, so the repaired compatibility
equation holds if and only if `Q = ((ν₀ + ν₁ * β) ^ 2 - (ν₀ + ν₁ * α) ^ 2) / (2 * ν₁)`. -/
theorem remark_monomial_affine_zero_exp {α β ν₀ ν₁ δ Q ξ₀ : ℝ} (hν₁ : ν₁ ≠ 0) (n : ℕ)
    (hp0 : 1 + δ * Q ^ (n - 1) = 0)
    (hΔ : (ν₀ + ν₁ * β) ^ (1 - δ * Q ^ (n - 1)) - (ν₀ + ν₁ * α) ^ (1 - δ * Q ^ (n - 1)) ≠ 0) :
    ((ν₀ + ν₁ * ξ₀) ^ (1 + δ * Q ^ (n - 1)) =
      ν₁ * Q * (1 - δ * Q ^ (n - 1)) /
        ((ν₀ + ν₁ * β) ^ (1 - δ * Q ^ (n - 1)) - (ν₀ + ν₁ * α) ^ (1 - δ * Q ^ (n - 1)))) ↔
      Q = ((ν₀ + ν₁ * β) ^ 2 - (ν₀ + ν₁ * α) ^ 2) / (2 * ν₁) := by
  have hexp : 1 - δ * Q ^ (n - 1) = ((2 : ℕ) : ℝ) := by push_cast; linarith
  have hΔ2 : (ν₀ + ν₁ * β) ^ 2 - (ν₀ + ν₁ * α) ^ 2 ≠ 0 := by
    rwa [hexp, Real.rpow_natCast, Real.rpow_natCast] at hΔ
  rw [hp0, Real.rpow_zero, hexp, Real.rpow_natCast, Real.rpow_natCast]
  constructor <;> intro h
  · field_simp at h ⊢
    push_cast at h
    linarith
  · rw [h]
    field_simp
    ring

/-- Boundary `ν₀ + ν₁ * ξ₀ = 0` subcase when `1 + δ * Q ^ (n - 1) > 0` (`main.tex` lines
789--794): `(ν₀ + ν₁ * ξ₀) ^ (1 + k₁) = 0`, contradicting `R_aff > 0`. -/
theorem remark_monomial_affine_zero_base_no_sol {ν₀ ν₁ k₁ ξ₀ R_aff : ℝ}
    (hz : ν₀ + ν₁ * ξ₀ = 0) (hp : 0 < 1 + k₁) (hR : 0 < R_aff) :
    (ν₀ + ν₁ * ξ₀) ^ (1 + k₁) ≠ R_aff := by
  rw [hz, Real.zero_rpow hp.ne']
  exact hR.ne

/-- Repaired negative-base rational-exponent root cases for `a(t) = ν₀ + ν₁ * t` when
`ν₀ + ν₁ * ξ₀ < 0` and `R_aff > 0` (`main.tex` lines 796--808, with `ν₁` replacing `1 / ν₀`):
* if `Odd l₁ ∧ Odd l₂` or `Even l₂`, no real `u` satisfies `u ^ l₂ = ν₀ + ν₁ * ξ₀ ∧ u ^ l₁ = R_aff`;
* if `Even l₁`, `Odd l₂`, and `l₁ ≠ 0`, then
  `ξ₀ = -ν₀ / ν₁ - (1 / ν₁) * ((R_aff ^ (l₂ : ℝ)) ^ (1 / (l₁ : ℝ)))` satisfies
  `ν₀ + ν₁ * ξ₀ < 0` and admits a real `l₂`-th root `u` with `u ^ l₂ = ν₀ + ν₁ * ξ₀` and
  `u ^ l₁ = R_aff`. -/
theorem remark_monomial_affine_neg_base_rat_roots {ν₀ ν₁ R_aff : ℝ} (hν₁ : ν₁ ≠ 0)
    (hR : 0 < R_aff) (l₁ : ℤ) {l₂ : ℕ} (hl₂ : 0 < l₂) :
    (((Odd l₁ ∧ Odd l₂) ∨ Even l₂) →
      ∀ ξ₀ : ℝ, ν₀ + ν₁ * ξ₀ < 0 → ¬ ∃ u : ℝ, u ^ l₂ = ν₀ + ν₁ * ξ₀ ∧ u ^ l₁ = R_aff) ∧
      (Even l₁ → Odd l₂ → l₁ ≠ 0 →
        let ξ₀ := -ν₀ / ν₁ - (1 / ν₁) * ((R_aff ^ (l₂ : ℝ)) ^ (1 / (l₁ : ℝ)))
        ν₀ + ν₁ * ξ₀ < 0 ∧ ∃ u : ℝ, u ^ l₂ = ν₀ + ν₁ * ξ₀ ∧ u ^ l₁ = R_aff) := by
  obtain ⟨heven₂, _, _, hodd₁₂, heven₁_odd₂⟩ := remark_monomial_neg_base_rat_roots l₁ hl₂ R_aff
  refine ⟨?_, ?_⟩
  · rintro (⟨hl₁, hl₂_odd⟩ | hl₂_even) ξ₀ hneg
    · exact hodd₁₂ hR hl₁ hl₂_odd (ν₀ + ν₁ * ξ₀) hneg
    · exact heven₂ hl₂_even (ν₀ + ν₁ * ξ₀) hneg
  · intro hl₁ hl₂_odd hl₁_nz
    dsimp only
    rcases heven₁_odd₂ hR hl₁ hl₂_odd hl₁_nz with ⟨w, hw_neg, hw_root, hw_eq⟩
    have hlin :
        ν₀ + ν₁ * (-ν₀ / ν₁ - 1 / ν₁ * (R_aff ^ (l₂ : ℝ)) ^ (1 / (l₁ : ℝ))) = w := by
      rw [hw_eq]
      field_simp
      ring
    rw [hlin]
    exact ⟨hw_neg, hw_root⟩

/-- Monomial affine-coefficient logarithmic compatibility equation and quadratic root cases
(`\label{EqRemarkXiZeroCondAffineFunctionIntegralLog}`, `main.tex` lines 812--826) when
`δ * Q ^ (n - 1) = 1` on any interval `[α, β]` where `ν₀ + ν₁ * t ≠ 0` and
`log |(ν₀ + ν₁ * β) / (ν₀ + ν₁ * α)| ≠ 0`. -/
theorem remark_monomial_affine_log_roots {α β ν₀ ν₁ Q ξ₀ : ℝ} (hab : α < β) (hν₁ : ν₁ ≠ 0)
    (hne : ∀ t ∈ Set.Icc α β, ν₀ + ν₁ * t ≠ 0)
    (hlog : Real.log |(ν₀ + ν₁ * β) / (ν₀ + ν₁ * α)| ≠ 0) (hξ : ξ₀ ∈ Set.Icc α β)
    {c : SmoothIcc α β}
    (hc : ∀ s ∈ Set.Icc α β,
      c.extend s = Real.exp (∫ τ in ξ₀..s,
        separableLogIntegrand hab
          (SmoothIcc.ofContDiff (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
            (contDiff_const.add (contDiff_const.mul contDiff_id))) 1 τ)) :
    let a := SmoothIcc.ofContDiff (α := α) (β := β) (f := fun t : ℝ ↦ ν₀ + ν₁ * t)
      (contDiff_const.add (contDiff_const.mul contDiff_id))
    let S := Q * ν₁ / Real.log |(ν₀ + ν₁ * β) / (ν₀ + ν₁ * α)|
    ((Q = innerProdIcc α β a c) ↔ (ν₀ + ν₁ * ξ₀) ^ 2 = S) ∧
      (0 ≤ S → ∀ z : ℝ, (ν₀ + ν₁ * z) ^ 2 = S ↔
        z = -ν₀ / ν₁ + (1 / ν₁) * Real.sqrt S ∨ z = -ν₀ / ν₁ - (1 / ν₁) * Real.sqrt S) ∧
      (S < 0 → ¬ ∃ z : ℝ, (ν₀ + ν₁ * z) ^ 2 = S) := by
  dsimp only
  set S := Q * ν₁ / Real.log |(ν₀ + ν₁ * β) / (ν₀ + ν₁ * α)|
  refine ⟨?_, ?_, ?_⟩
  · rw [affine_innerProd_eq_one_all hab hν₁ hne hξ hc]
    dsimp only [S]
    constructor <;> intro h
    · rw [h]; field_simp
    · have h1 : (ν₀ + ν₁ * ξ₀) ^ 2 * Real.log |(ν₀ + ν₁ * β) / (ν₀ + ν₁ * α)| = Q * ν₁ := by
        rw [h]; field_simp
      field_simp
      linarith
  · intro hS z
    conv_lhs => rw [← Real.sq_sqrt hS, sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (h | h)
      · left; field_simp; linarith
      · right; field_simp; linarith
    · rintro (rfl | rfl)
      · left; field_simp; ring
      · right; field_simp; ring
  · rintro hS ⟨z, hz⟩
    linarith [sq_nonneg (ν₀ + ν₁ * z), hz, hS]

end Papers.arxiv_2307_08028
