module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gung-Min Gie, Youngjoon Hong, Chang-Yeol
   Jung, Dongseok Lee, "Singular Layer Physics-Informed Neural Network Method for
   Convection-Dominated Boundary Layer Problems in Two Dimensions", arXiv:2312.03295,
   https://arxiv.org/abs/2312.03295. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2312_03295.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Compatibility Conditions, Boundary Trace Vanishing, and Corrector Coefficient Bounds

Formalizes the 1D Taylor vanishing bounds, partial derivative and weighted curve derivative
vanishing lemmas, the compatibility lemma at characteristic points `(±A, 0)`, the smooth
`(cos τ, sin τ)` extension of the lower boundary trace `v⁰` and its vanishing properties, and
uniform boundedness of the generic corrector coefficients `a_{0,q}(τ)` on `(π, 2π)`.

## Main declarations

* `abs_le_const_mul_abs_sub_pow_of_iteratedDeriv_eq_zero`: Taylor vanishing estimate on a compact
  interval.
* `abs_div_sin_pow_le_of_iteratedDeriv_eq_zero_Ioo_zero_pi` and
  `abs_div_sin_pow_le_of_iteratedDeriv_eq_zero_Ioo_pi_two_pi`: division by `(sin τ)^m` bounds.
* `contDiff_iteratedPartialXY`, `partialX_iteratedPartialXY`, `partialY_iteratedPartialXY`:
  regularity and step identities for mixed Cartesian partial derivatives.
* `iteratedDeriv_curve_eq_zero_of_compat`: vanishing of `k`-th derivatives of
  `τ ↦ f (A cos τ, B u sin τ)` at `sin τ₀ = 0` under compatibility conditions.
* `compatibility_lemma`: boundedness of `f(x, C_u(x)) / C_u(x)^γ` on `(-A, A)`.
* `boundaryTraceCS`, `boundaryTrace_eq_boundaryTraceCS`, `boundaryTraceCS_eq_scaled_integral`,
  `contDiff_boundaryTraceCS`, `contDiff_boundaryTrace_ext`,
  `iteratedDeriv_boundaryTrace_eq_zero_of_compat`, `boundaryTraceCS_vanish_order2`: smooth
  extension of `v⁰` and vanishing of its derivatives at the characteristic points.
* `isCorrectorCoeff_bddOn_Ioo`, `isCorrectorCoeff_bddOn_Ioo_of_compat_three`: boundedness of
  generic corrector coefficients `a_{0,q}(τ)` on `(π, 2π)`.
* `isCorrectorCoeff_unbounded_of_order_two_compat`: counterexample showing that order-`2`
  compatibility alone does not imply boundedness of `a_{0,q}(τ)` for `q = 6` (`n = 1`).

## Source correspondence

Corresponds to Lemma `\ref{compatibility_lemma}` (`Appendix.tex:102-112`) and the corrector
coefficient boundedness lemma (`Elliptical_Domain.tex:99-101`, `Appendix.tex:172-252`) of
`arXiv:2312.03295`.

## Formalization notes

In `Elliptical_Domain.tex:99-101` and `Appendix.tex:177-179`, the `a_{0,q}` boundedness lemma
cites `\eqref{e:append_comp_cond}` (`Appendix.tex:117`, fixed order `2`) while quantifying over
`2 + 3n ≥ q - 2 ≥ 0`. As proved in `isCorrectorCoeff_unbounded_of_order_two_compat`, fixed
order-`2` compatibility is insufficient when `q - 2 > 2` (for instance `f(x, y) = y⁴` at `q = 6`,
`n = 1`). The formalizations `isCorrectorCoeff_bddOn_Ioo` and
`isCorrectorCoeff_bddOn_Ioo_of_compat_three` assume compatibility up to order `M ≥ q - 2`
(specifically `2 + 3n`), matching the order actually used in `Appendix.tex:220, 228`. See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2312_03295

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology Interval

/-! ### 1D Taylor Vanishing Bounds -/

/-- If `g : ℝ → ℝ` is `C^m` and its first `m` derivatives vanish at `t₀ ∈ [a, b]`, then
`|g t| ≤ C * |t - t₀| ^ m` uniformly on `[a, b]`. -/
lemma abs_le_const_mul_abs_sub_pow_of_iteratedDeriv_eq_zero {m : ℕ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) {g : ℝ → ℝ} (hg : ContDiff ℝ (m : ℕ) g)
    (hzero : ∀ k < m, iteratedDeriv k g t₀ = 0) :
    ∃ C ≥ 0, ∀ t ∈ Icc a b, |g t| ≤ C * |t - t₀| ^ m := by
  induction m generalizing g with
  | zero =>
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuous.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun t ht ↦ ?_⟩
    simpa [Real.norm_eq_abs] using (hC t ht).trans (le_max_left C 0)
  | succ m ih =>
    have hg1 : ContDiff ℝ ((m : WithTop ℕ∞) + 1) g := by
      simpa [Nat.cast_add, Nat.cast_one] using hg
    have hdg : ContDiff ℝ (m : ℕ) (deriv g) := (contDiff_succ_iff_deriv.mp hg1).2.2
    have hdiff : Differentiable ℝ g := (contDiff_succ_iff_deriv.mp hg1).1
    have hzero' : ∀ k < m, iteratedDeriv k (deriv g) t₀ = 0 := fun k hk ↦ by
      rw [← iteratedDeriv_succ']
      exact hzero (k + 1) (Nat.succ_lt_succ hk)
    have hgt₀ : g t₀ = 0 := by
      simpa using hzero 0 (Nat.zero_lt_succ m)
    obtain ⟨C, hC0, hC⟩ := ih hdg hzero'
    refine ⟨C, hC0, fun t ht ↦ ?_⟩
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · have hcont : ContinuousOn g (Icc t t₀) := hg.continuous.continuousOn
      have hd : ∀ x ∈ Ioo t t₀, HasDerivAt g (deriv g x) x := fun x _ ↦
        (hdiff x).hasDerivAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt hcont hd
      have hc_mem : c ∈ Icc a b := ⟨ht.1.trans hc.1.le, hc.2.le.trans ht₀.2⟩
      have hgt_eq : |g t| = |deriv g c| * |t - t₀| := by
        have hsub : t₀ - t ≠ 0 := sub_ne_zero.mpr hlt.ne'
        have heq : g t = -(deriv g c * (t₀ - t)) := by
          rw [hslope, hgt₀, zero_sub, div_mul_cancel₀ _ hsub, neg_neg]
        rw [heq, abs_neg, abs_mul, abs_sub_comm]
      have hcle : |c - t₀| ≤ |t - t₀| := by
        rw [abs_of_neg (sub_neg.mpr hc.2), abs_of_neg (sub_neg.mpr hlt)]
        linarith [hc.1]
      calc
        |g t| = |deriv g c| * |t - t₀| := hgt_eq
        _ ≤ C * |c - t₀| ^ m * |t - t₀| :=
          mul_le_mul_of_nonneg_right (hC c hc_mem) (abs_nonneg _)
        _ ≤ C * |t - t₀| ^ m * |t - t₀| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hcle m) hC0)
            (abs_nonneg _)
        _ = C * |t - t₀| ^ (m + 1) := by rw [pow_succ]; ring
    · simp [hgt₀]
    · have hcont : ContinuousOn g (Icc t₀ t) := hg.continuous.continuousOn
      have hd : ∀ x ∈ Ioo t₀ t, HasDerivAt g (deriv g x) x := fun x _ ↦
        (hdiff x).hasDerivAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hgt hcont hd
      have hc_mem : c ∈ Icc a b := ⟨ht₀.1.trans hc.1.le, hc.2.le.trans ht.2⟩
      have hgt_eq : |g t| = |deriv g c| * |t - t₀| := by
        have hsub : t - t₀ ≠ 0 := sub_ne_zero.mpr hgt.ne'
        have heq : g t = deriv g c * (t - t₀) := by
          rw [hslope, hgt₀, sub_zero, div_mul_cancel₀ _ hsub]
        rw [heq, abs_mul]
      have hcle : |c - t₀| ≤ |t - t₀| := by
        rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_pos (sub_pos.mpr hgt)]
        linarith [hc.2]
      calc
        |g t| = |deriv g c| * |t - t₀| := hgt_eq
        _ ≤ C * |c - t₀| ^ m * |t - t₀| :=
          mul_le_mul_of_nonneg_right (hC c hc_mem) (abs_nonneg _)
        _ ≤ C * |t - t₀| ^ m * |t - t₀| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hcle m) hC0)
            (abs_nonneg _)
        _ = C * |t - t₀| ^ (m + 1) := by rw [pow_succ]; ring

/-- If `g : ℝ → ℝ` is `C^m` and its derivatives of order `< m` vanish at `0` and `π`, then
`g τ / (sin τ)^m` is uniformly bounded on `(0, π)`. -/
lemma abs_div_sin_pow_le_of_iteratedDeriv_eq_zero_Ioo_zero_pi {m : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ (m : ℕ) g)
    (h0 : ∀ k < m, iteratedDeriv k g 0 = 0)
    (hpi : ∀ k < m, iteratedDeriv k g Real.pi = 0) :
    ∃ C ≥ 0, ∀ τ ∈ Ioo 0 Real.pi, |g τ / (Real.sin τ) ^ m| ≤ C := by
  have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
  obtain ⟨C₁, hC₁0, hC₁⟩ := abs_le_const_mul_abs_sub_pow_of_iteratedDeriv_eq_zero
    (a := 0) (b := Real.pi) ⟨le_rfl, hpi0⟩ hg h0
  obtain ⟨C₂, hC₂0, hC₂⟩ := abs_le_const_mul_abs_sub_pow_of_iteratedDeriv_eq_zero
    (a := 0) (b := Real.pi) ⟨hpi0, le_rfl⟩ hg hpi
  refine ⟨max C₁ C₂ * (Real.pi / 2) ^ m,
    mul_nonneg (le_max_of_le_left hC₁0) (pow_nonneg (by positivity) m), fun τ hτ ↦ ?_⟩
  have hsin_pos : 0 < Real.sin τ := Real.sin_pos_of_pos_of_lt_pi hτ.1 hτ.2
  have hpow_pos : 0 < (Real.sin τ) ^ m := pow_pos hsin_pos m
  rw [abs_div, abs_of_pos hpow_pos, div_le_iff₀ hpow_pos]
  by_cases hhalf : τ ≤ Real.pi / 2
  · have hbound := Real.mul_le_sin hτ.1.le hhalf
    have hτle : |τ - 0| ≤ (Real.pi / 2) * Real.sin τ := by
      rw [sub_zero, abs_of_pos hτ.1]
      calc
        τ = (Real.pi / 2) * (2 / Real.pi * τ) := by field_simp [Real.pi_ne_zero]
        _ ≤ (Real.pi / 2) * Real.sin τ := mul_le_mul_of_nonneg_left hbound (by positivity)
    calc
      |g τ| ≤ C₁ * |τ - 0| ^ m := hC₁ τ ⟨hτ.1.le, hτ.2.le⟩
      _ ≤ max C₁ C₂ * ((Real.pi / 2) * Real.sin τ) ^ m := by
        gcongr
        exact le_max_left C₁ C₂
      _ = max C₁ C₂ * (Real.pi / 2) ^ m * (Real.sin τ) ^ m := by rw [mul_pow]; ring
  · push Not at hhalf
    have hu0 : 0 ≤ Real.pi - τ := by linarith [hτ.2]
    have hu1 : Real.pi - τ ≤ Real.pi / 2 := by linarith
    have hbound := Real.mul_le_sin hu0 hu1
    rw [Real.sin_pi_sub] at hbound
    have hτle : |τ - Real.pi| ≤ (Real.pi / 2) * Real.sin τ := by
      rw [abs_of_neg (sub_neg.mpr hτ.2)]
      calc
        -(τ - Real.pi) = (Real.pi / 2) * (2 / Real.pi * (Real.pi - τ)) := by
          field_simp [Real.pi_ne_zero]; ring
        _ ≤ (Real.pi / 2) * Real.sin τ := mul_le_mul_of_nonneg_left hbound (by positivity)
    calc
      |g τ| ≤ C₂ * |τ - Real.pi| ^ m := hC₂ τ ⟨hτ.1.le, hτ.2.le⟩
      _ ≤ max C₁ C₂ * ((Real.pi / 2) * Real.sin τ) ^ m := by
        gcongr
        exact le_max_right C₁ C₂
      _ = max C₁ C₂ * (Real.pi / 2) ^ m * (Real.sin τ) ^ m := by rw [mul_pow]; ring

/-- If `g : ℝ → ℝ` is `C^m` and its derivatives of order `< m` vanish at `π` and `2π`, then
`g τ / (sin τ)^m` is uniformly bounded on `(π, 2π)`. -/
lemma abs_div_sin_pow_le_of_iteratedDeriv_eq_zero_Ioo_pi_two_pi {m : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ (m : ℕ) g)
    (hpi : ∀ k < m, iteratedDeriv k g Real.pi = 0)
    (h2pi : ∀ k < m, iteratedDeriv k g (2 * Real.pi) = 0) :
    ∃ C ≥ 0, ∀ τ ∈ Ioo Real.pi (2 * Real.pi), |g τ / (Real.sin τ) ^ m| ≤ C := by
  let h : ℝ → ℝ := fun t ↦ g (t + Real.pi)
  have hh : ContDiff ℝ (m : ℕ) h := hg.comp (contDiff_id.add contDiff_const)
  have h0 : ∀ k < m, iteratedDeriv k h 0 = 0 := fun k hk ↦ by
    simpa [h, iteratedDeriv_comp_add_const] using hpi k hk
  have h1 : ∀ k < m, iteratedDeriv k h Real.pi = 0 := fun k hk ↦ by
    have heq : Real.pi + Real.pi = 2 * Real.pi := by ring
    simpa [h, iteratedDeriv_comp_add_const, heq] using h2pi k hk
  obtain ⟨C, hC0, hC⟩ := abs_div_sin_pow_le_of_iteratedDeriv_eq_zero_Ioo_zero_pi hh h0 h1
  refine ⟨C, hC0, fun τ hτ ↦ ?_⟩
  have ht : τ - Real.pi ∈ Ioo 0 Real.pi := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hsin : |Real.sin τ| = |Real.sin (τ - Real.pi)| := by
    rw [Real.sin_sub_pi, abs_neg]
  have hval : h (τ - Real.pi) = g τ := by simp [h]
  calc
    |g τ / (Real.sin τ) ^ m| = |h (τ - Real.pi)| / |Real.sin (τ - Real.pi)| ^ m := by
      rw [abs_div, abs_pow, hsin, hval]
    _ = |h (τ - Real.pi) / (Real.sin (τ - Real.pi)) ^ m| := by rw [abs_div, abs_pow]
    _ ≤ C := hC (τ - Real.pi) ht

/-! ### Partial Derivatives & Weighted Curve Vanishing Lemma -/

/-- Derivative of the horizontal line `t ↦ mkE2 t y`. -/
lemma hasDerivAt_mkE2_left (x y : ℝ) :
    HasDerivAt (fun t ↦ mkE2 t y) (mkE2 1 0) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
  have hcomp := prodToE2CLE.hasFDerivAt.comp_hasDerivAt x hd
  simpa [Function.comp_def, prodToE2CLE_apply] using hcomp

/-- Derivative of the vertical line `t ↦ mkE2 x t`. -/
lemma hasDerivAt_mkE2_right (x y : ℝ) :
    HasDerivAt (fun t ↦ mkE2 x t) (mkE2 0 1) y := by
  have hd : HasDerivAt (fun t : ℝ ↦ (x, t)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  have hcomp := prodToE2CLE.hasFDerivAt.comp_hasDerivAt y hd
  simpa [Function.comp_def, prodToE2CLE_apply] using hcomp

/-- `partialX` agrees with the directional Fréchet derivative along `mkE2 1 0`. -/
lemma partialX_eq_fderiv {f : E2 → ℝ} {p : E2} (hf : DifferentiableAt ℝ f p) :
    partialX f p = fderiv ℝ f p (mkE2 1 0) := by
  rw [partialX_apply]
  have hf' : HasFDerivAt f (fderiv ℝ f p) (mkE2 (p 0) (p 1)) := by
    rw [mkE2_eta]; exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (p 0) (hasDerivAt_mkE2_left (p 0) (p 1))).deriv

/-- `partialY` agrees with the directional Fréchet derivative along `mkE2 0 1`. -/
lemma partialY_eq_fderiv {f : E2 → ℝ} {p : E2} (hf : DifferentiableAt ℝ f p) :
    partialY f p = fderiv ℝ f p (mkE2 0 1) := by
  rw [partialY_apply]
  have hf' : HasFDerivAt f (fderiv ℝ f p) (mkE2 (p 0) (p 1)) := by
    rw [mkE2_eta]; exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (p 1) (hasDerivAt_mkE2_right (p 0) (p 1))).deriv

/-- Chain rule for `t ↦ g (mkE2 (x t) (y t))`. -/
lemma hasDerivAt_comp_mkE2 {g : E2 → ℝ} {x y : ℝ → ℝ} {τ x' y' : ℝ}
    (hg : DifferentiableAt ℝ g (mkE2 (x τ) (y τ)))
    (hx : HasDerivAt x x' τ) (hy : HasDerivAt y y' τ) :
    HasDerivAt (fun t ↦ g (mkE2 (x t) (y t)))
      (partialX g (mkE2 (x τ) (y τ)) * x' + partialY g (mkE2 (x τ) (y τ)) * y') τ := by
  have hγ : HasDerivAt (fun t ↦ mkE2 (x t) (y t)) (mkE2 x' y') τ := by
    have hcomp := prodToE2CLE.hasFDerivAt.comp_hasDerivAt τ (hx.prodMk hy)
    simpa [Function.comp_def, prodToE2CLE_apply] using hcomp
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt τ hγ
  have hdecomp : mkE2 x' y' = x' • mkE2 1 0 + y' • mkE2 0 1 := by
    ext i; fin_cases i <;> simp [mkE2_apply_zero, mkE2_apply_one]
  rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← partialX_eq_fderiv hg, ← partialY_eq_fderiv hg, mul_comm x', mul_comm y'] at hcomp
  exact hcomp

private lemma iteratedDeriv_mkE2_right_eq_iteratedFDeriv {N β : ℕ} (hβ : β ≤ N)
    {f : E2 → ℝ} (hf : ContDiff ℝ (N : ℕ) f) (p : E2) :
    iteratedDeriv β (fun y ↦ f (mkE2 (p 0) y)) (p 1) =
      iteratedFDeriv ℝ β f p (fun _ ↦ mkE2 0 1) := by
  induction β generalizing p with
  | zero => simp [mkE2_eta]
  | succ β ih =>
    have hβ' : β ≤ N := Nat.le_of_succ_le hβ
    have hfun : iteratedDeriv β (fun y ↦ f (mkE2 (p 0) y)) =
        fun y ↦ iteratedFDeriv ℝ β f (mkE2 (p 0) y) (fun _ ↦ mkE2 0 1) := by
      ext y
      simpa [mkE2_apply_zero, mkE2_apply_one] using ih hβ' (mkE2 (p 0) y)
    rw [iteratedDeriv_succ, hfun]
    have hlt : (β : WithTop ℕ∞) < (N : ℕ) := by
      exact_mod_cast Nat.lt_of_succ_le hβ
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ β f) p :=
      (hf.differentiable_iteratedFDeriv (m := β) hlt) p
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin β ↦ E2) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin β ↦ E2) ℝ (fun _ ↦ mkE2 0 1)
    have hdiff' : HasFDerivAt (iteratedFDeriv ℝ β f)
        (fderiv ℝ (iteratedFDeriv ℝ β f) p) (mkE2 (p 0) (p 1)) := by
      rw [mkE2_eta]; exact hdiff.hasFDerivAt
    have hd1 := hdiff'.comp_hasDerivAt (p 1) (hasDerivAt_mkE2_right (p 0) (p 1))
    have hd2 := ev.hasFDerivAt.comp_hasDerivAt (p 1) hd1
    have hres : deriv (fun y ↦ iteratedFDeriv ℝ β f (mkE2 (p 0) y) (fun _ ↦ mkE2 0 1)) (p 1) =
        fderiv ℝ (iteratedFDeriv ℝ β f) p (mkE2 0 1) (fun _ ↦ mkE2 0 1) := hd2.deriv
    rw [hres, iteratedFDeriv_succ_apply_left]
    rfl

private lemma iteratedDeriv_mkE2_left_eq_iteratedFDeriv {N α : ℕ} (hα : α ≤ N)
    {g : E2 → ℝ} (hg : ContDiff ℝ (N : ℕ) g) (p : E2) :
    iteratedDeriv α (fun x ↦ g (mkE2 x (p 1))) (p 0) =
      iteratedFDeriv ℝ α g p (fun _ ↦ mkE2 1 0) := by
  induction α generalizing p with
  | zero => simp [mkE2_eta]
  | succ α ih =>
    have hα' : α ≤ N := Nat.le_of_succ_le hα
    have hfun : iteratedDeriv α (fun x ↦ g (mkE2 x (p 1))) =
        fun x ↦ iteratedFDeriv ℝ α g (mkE2 x (p 1)) (fun _ ↦ mkE2 1 0) := by
      ext x
      simpa [mkE2_apply_zero, mkE2_apply_one] using ih hα' (mkE2 x (p 1))
    rw [iteratedDeriv_succ, hfun]
    have hlt : (α : WithTop ℕ∞) < (N : ℕ) := by
      exact_mod_cast Nat.lt_of_succ_le hα
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ α g) p :=
      (hg.differentiable_iteratedFDeriv (m := α) hlt) p
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin α ↦ E2) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin α ↦ E2) ℝ (fun _ ↦ mkE2 1 0)
    have hdiff' : HasFDerivAt (iteratedFDeriv ℝ α g)
        (fderiv ℝ (iteratedFDeriv ℝ α g) p) (mkE2 (p 0) (p 1)) := by
      rw [mkE2_eta]; exact hdiff.hasFDerivAt
    have hd1 := hdiff'.comp_hasDerivAt (p 0) (hasDerivAt_mkE2_left (p 0) (p 1))
    have hd2 := ev.hasFDerivAt.comp_hasDerivAt (p 0) hd1
    have hres : deriv (fun x ↦ iteratedFDeriv ℝ α g (mkE2 x (p 1)) (fun _ ↦ mkE2 1 0)) (p 0) =
        fderiv ℝ (iteratedFDeriv ℝ α g) p (mkE2 1 0) (fun _ ↦ mkE2 1 0) := hd2.deriv
    rw [hres, iteratedFDeriv_succ_apply_left]
    rfl

/-- Regularity of mixed Cartesian partial derivatives: if `f` is `C^N`, then
`iteratedPartialXY f α β` is `C^(N - (α + β))`. -/
lemma contDiff_iteratedPartialXY {N α β : ℕ} (h : α + β ≤ N)
    {f : E2 → ℝ} (hf : ContDiff ℝ (N : ℕ) f) :
    ContDiff ℝ ((N - (α + β) : ℕ) : ℕ) (iteratedPartialXY f α β) := by
  have hβ : β ≤ N := le_trans (Nat.le_add_left β α) h
  let g : E2 → ℝ := fun p ↦ iteratedFDeriv ℝ β f p (fun _ ↦ mkE2 0 1)
  have hg : ContDiff ℝ ((N - β : ℕ) : ℕ) g := by
    have h1 : ContDiff ℝ ((N - β : ℕ) : ℕ) (iteratedFDeriv ℝ β f) := by
      refine hf.iteratedFDeriv_right ?_
      have heq : (N - β : ℕ) + β = N := Nat.sub_add_cancel hβ
      exact_mod_cast heq.le
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin β ↦ E2) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin β ↦ E2) ℝ (fun _ ↦ mkE2 0 1)
    exact ev.contDiff.comp h1
  have hα : α ≤ N - β := Nat.le_sub_of_add_le h
  have heq : iteratedPartialXY f α β = fun p ↦ iteratedFDeriv ℝ α g p (fun _ ↦ mkE2 1 0) := by
    ext p
    rw [iteratedPartialXY_apply]
    have hinner : (fun x ↦ iteratedDeriv β (fun y ↦ f (mkE2 x y)) (p 1)) =
        fun x ↦ g (mkE2 x (p 1)) := by
      ext x
      simpa [g, mkE2_apply_zero, mkE2_apply_one] using
        iteratedDeriv_mkE2_right_eq_iteratedFDeriv hβ hf (mkE2 x (p 1))
    rw [hinner]
    exact iteratedDeriv_mkE2_left_eq_iteratedFDeriv hα hg p
  rw [heq]
  have h2 : ContDiff ℝ ((N - (α + β) : ℕ) : ℕ) (iteratedFDeriv ℝ α g) := by
    refine hg.iteratedFDeriv_right ?_
    have hsub : (N - (α + β) : ℕ) + α = N - β := by omega
    exact_mod_cast hsub.le
  let ev0 : ContinuousMultilinearMap ℝ (fun _ : Fin α ↦ E2) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin α ↦ E2) ℝ (fun _ ↦ mkE2 1 0)
  exact ev0.contDiff.comp h2

/-- Applying `partialX` increments the `x`-order of `iteratedPartialXY`. -/
lemma partialX_iteratedPartialXY (f : E2 → ℝ) (α β : ℕ) (p : E2) :
    partialX (iteratedPartialXY f α β) p = iteratedPartialXY f (α + 1) β p := by
  rw [partialX_apply, iteratedPartialXY_apply, iteratedDeriv_succ]
  rfl

private lemma partialY_partialX_eq_partialX_partialY {g : E2 → ℝ} (hg : ContDiff ℝ 2 g) (p : E2) :
    partialY (partialX g) p = partialX (partialY g) p := by
  have hg1 : Differentiable ℝ g := hg.differentiable (by simp)
  have hdf : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have hpx : partialX g = fun q ↦ fderiv ℝ g q (mkE2 1 0) :=
    funext fun q ↦ partialX_eq_fderiv (hg1 q)
  have hpy : partialY g = fun q ↦ fderiv ℝ g q (mkE2 0 1) :=
    funext fun q ↦ partialY_eq_fderiv (hg1 q)
  let ev0 : (E2 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (mkE2 1 0)
  let ev1 : (E2 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (mkE2 0 1)
  have hdf' : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) p) (mkE2 (p 0) (p 1)) := by
    simpa [mkE2_eta] using (hdf p).hasFDerivAt
  have h1 : partialY (partialX g) p = fderiv ℝ (fderiv ℝ g) p (mkE2 0 1) (mkE2 1 0) := by
    rw [hpx, partialY_apply]
    have hd1 := hdf'.comp_hasDerivAt (p 1) (hasDerivAt_mkE2_right (p 0) (p 1))
    exact (ev0.hasFDerivAt.comp_hasDerivAt (p 1) hd1).deriv
  have h2 : partialX (partialY g) p = fderiv ℝ (fderiv ℝ g) p (mkE2 1 0) (mkE2 0 1) := by
    rw [hpy, partialX_apply]
    have hd1 := hdf'.comp_hasDerivAt (p 0) (hasDerivAt_mkE2_left (p 0) (p 1))
    exact (ev1.hasFDerivAt.comp_hasDerivAt (p 0) hd1).deriv
  rw [h1, h2]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq (mkE2 0 1) (mkE2 1 0)

/-- Applying `partialY` increments the `y`-order of `iteratedPartialXY` on `C^N` functions. -/
lemma partialY_iteratedPartialXY {N α β : ℕ} (h : α + β + 1 ≤ N)
    {f : E2 → ℝ} (hf : ContDiff ℝ (N : ℕ) f) (p : E2) :
    partialY (iteratedPartialXY f α β) p = iteratedPartialXY f α (β + 1) p := by
  induction α generalizing p with
  | zero =>
    rw [partialY_apply, iteratedPartialXY_apply, iteratedDeriv_zero, iteratedDeriv_succ]
    rfl
  | succ α ih =>
    have hfun : iteratedPartialXY f (α + 1) β = partialX (iteratedPartialXY f α β) := by
      ext q; exact (partialX_iteratedPartialXY f α β q).symm
    have h2 : ContDiff ℝ 2 (iteratedPartialXY f α β) := by
      have hc := contDiff_iteratedPartialXY (N := N) (α := α) (β := β) (by omega) hf
      refine hc.of_le ?_
      have : (2 : ℕ) ≤ N - (α + β) := by omega
      exact_mod_cast this
    rw [hfun, partialY_partialX_eq_partialX_partialY h2 p]
    have hpy : partialY (iteratedPartialXY f α β) = iteratedPartialXY f α (β + 1) := by
      ext q; exact ih (by omega) q
    rw [hpy, partialX_iteratedPartialXY]

private inductive IsWeightedCurveDeriv (f : E2 → ℝ) (A B u : ℝ) : ℕ → (ℝ → ℝ) → Prop
  | zero (k : ℕ) : IsWeightedCurveDeriv f A B u k 0
  | term {k : ℕ} {c : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) c) (α β d : ℕ)
      (hwt : 2 * α + β ≤ k + d) (hord : α + β ≤ k) :
      IsWeightedCurveDeriv f A B u k
        (fun τ ↦ c τ * (Real.sin τ) ^ d *
          iteratedPartialXY f α β (mkE2 (A * Real.cos τ) (B * u * Real.sin τ)))
  | add {k : ℕ} {g₁ g₂ : ℝ → ℝ}
      (h₁ : IsWeightedCurveDeriv f A B u k g₁) (h₂ : IsWeightedCurveDeriv f A B u k g₂) :
      IsWeightedCurveDeriv f A B u k (fun τ ↦ g₁ τ + g₂ τ)

private lemma IsWeightedCurveDeriv.differentiable {f : E2 → ℝ} {A B u : ℝ} {N k : ℕ}
    (hf : ContDiff ℝ (N : ℕ) f) (hk : k < N) {g : ℝ → ℝ}
    (hg : IsWeightedCurveDeriv f A B u k g) : Differentiable ℝ g := by
  induction hg with
  | zero => exact differentiable_const 0
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | @term c hc α β d _ hord =>
    have hcd : ContDiff ℝ 1 (iteratedPartialXY f α β) := by
      have h1 := contDiff_iteratedPartialXY (N := N) (α := α) (β := β) (by omega) hf
      refine h1.of_le ?_
      have : (1 : ℕ) ≤ N - (α + β) := by omega
      exact_mod_cast this
    have hγ : Differentiable ℝ (fun τ ↦ mkE2 (A * Real.cos τ) (B * u * Real.sin τ)) := by
      have h1 : Differentiable ℝ (fun τ : ℝ ↦ (A * Real.cos τ, B * u * Real.sin τ)) :=
        (Real.differentiable_cos.const_mul A).prodMk (Real.differentiable_sin.const_mul (B * u))
      have h2 := prodToE2CLE.differentiable.comp h1
      simpa [Function.comp_def, prodToE2CLE_apply] using h2
    exact ((hc.differentiable (by simp)).mul (Real.differentiable_sin.pow d)).mul
      ((hcd.differentiable (by simp)).comp hγ)

private lemma IsWeightedCurveDeriv.deriv_mem {f : E2 → ℝ} {A B u : ℝ} {N k : ℕ}
    (hf : ContDiff ℝ (N : ℕ) f) (hk : k < N) {g : ℝ → ℝ}
    (hg : IsWeightedCurveDeriv f A B u k g) :
    IsWeightedCurveDeriv f A B u (k + 1) (deriv g) := by
  induction hg with
  | zero =>
    simpa [deriv_const] using IsWeightedCurveDeriv.zero (f := f) (A := A) (B := B) (u := u) (k + 1)
  | add h₁ h₂ ih₁ ih₂ =>
    rename_i g₁ g₂
    have h1 := h₁.differentiable hf hk
    have h2 := h₂.differentiable hf hk
    have hdeq : deriv (fun τ ↦ g₁ τ + g₂ τ) = fun τ ↦ deriv g₁ τ + deriv g₂ τ := by
      ext τ; exact deriv_add (h1 τ) (h2 τ)
    rw [hdeq]
    exact .add ih₁ ih₂
  | @term c hc α β d hwt hord =>
    have hcd : ContDiff ℝ 1 (iteratedPartialXY f α β) := by
      have h1 := contDiff_iteratedPartialXY (N := N) (α := α) (β := β) (by omega) hf
      refine h1.of_le ?_
      have : (1 : ℕ) ≤ N - (α + β) := by omega
      exact_mod_cast this
    have hpx : partialX (iteratedPartialXY f α β) = iteratedPartialXY f (α + 1) β := by
      ext p; exact partialX_iteratedPartialXY f α β p
    have hpy : partialY (iteratedPartialXY f α β) = iteratedPartialXY f α (β + 1) := by
      ext p; exact partialY_iteratedPartialXY (N := N) (by omega) hf p
    have hdeq : deriv (fun τ ↦ c τ * (Real.sin τ) ^ d *
          iteratedPartialXY f α β (mkE2 (A * Real.cos τ) (B * u * Real.sin τ))) =
        fun τ ↦
          ((deriv c τ * (Real.sin τ) ^ d *
              iteratedPartialXY f α β (mkE2 (A * Real.cos τ) (B * u * Real.sin τ)) +
            (if d = 0 then (0 : ℝ) else
              (c τ * ((d : ℝ) * Real.cos τ)) * (Real.sin τ) ^ (d - 1) *
                iteratedPartialXY f α β (mkE2 (A * Real.cos τ) (B * u * Real.sin τ)))) +
          ((c τ * (-A)) * (Real.sin τ) ^ (d + 1) *
              iteratedPartialXY f (α + 1) β (mkE2 (A * Real.cos τ) (B * u * Real.sin τ)) +
            (c τ * (B * u * Real.cos τ)) * (Real.sin τ) ^ d *
              iteratedPartialXY f α (β + 1) (mkE2 (A * Real.cos τ) (B * u * Real.sin τ)))) := by
      ext τ
      have hdc : HasDerivAt c (deriv c τ) τ := (hc.differentiable (by simp) τ).hasDerivAt
      have hdsin : HasDerivAt (fun t ↦ (Real.sin t) ^ d)
          ((d : ℝ) * (Real.sin τ) ^ (d - 1) * Real.cos τ) τ :=
        (Real.hasDerivAt_sin τ).pow d
      have hdx : HasDerivAt (fun t ↦ A * Real.cos t) (A * (-Real.sin τ)) τ :=
        (Real.hasDerivAt_cos τ).const_mul A
      have hdy : HasDerivAt (fun t ↦ B * u * Real.sin t) (B * u * Real.cos τ) τ :=
        (Real.hasDerivAt_sin τ).const_mul (B * u)
      have hdh : HasDerivAt
          (fun t ↦ iteratedPartialXY f α β (mkE2 (A * Real.cos t) (B * u * Real.sin t)))
          (iteratedPartialXY f (α + 1) β (mkE2 (A * Real.cos τ) (B * u * Real.sin τ)) *
              (A * (-Real.sin τ)) +
            iteratedPartialXY f α (β + 1) (mkE2 (A * Real.cos τ) (B * u * Real.sin τ)) *
              (B * u * Real.cos τ)) τ := by
        simpa [hpx, hpy] using hasDerivAt_comp_mkE2
          ((hcd.differentiable (by simp)) _) hdx hdy
      have hprod := (hdc.mul hdsin).mul hdh
      change deriv ((c * fun t ↦ (Real.sin t) ^ d) *
          fun t ↦ iteratedPartialXY f α β (mkE2 (A * Real.cos t) (B * u * Real.sin t))) τ = _
      rw [hprod.deriv]
      simp only [Pi.mul_apply]
      cases d with
      | zero => simp [pow_succ]; ring
      | succ d => simp [pow_succ]; ring
    rw [hdeq]
    have ht1 : IsWeightedCurveDeriv f A B u (k + 1)
        (fun τ ↦ deriv c τ * (Real.sin τ) ^ d *
          iteratedPartialXY f α β (mkE2 (A * Real.cos τ) (B * u * Real.sin τ))) :=
      .term (contDiff_infty_iff_deriv.mp hc).2 α β d (by omega) (by omega)
    have ht2 : IsWeightedCurveDeriv f A B u (k + 1)
        (fun τ ↦ if d = 0 then (0 : ℝ) else
          (c τ * ((d : ℝ) * Real.cos τ)) * (Real.sin τ) ^ (d - 1) *
            iteratedPartialXY f α β (mkE2 (A * Real.cos τ) (B * u * Real.sin τ))) := by
      cases d with
      | zero =>
        change IsWeightedCurveDeriv f A B u (k + 1) 0
        exact .zero (k + 1)
      | succ d =>
        simpa using IsWeightedCurveDeriv.term (f := f) (A := A) (B := B) (u := u)
          (hc.mul (contDiff_const.mul Real.contDiff_cos)) α β d (by omega) (by omega)
    have ht3 : IsWeightedCurveDeriv f A B u (k + 1)
        (fun τ ↦ (c τ * (-A)) * (Real.sin τ) ^ (d + 1) *
          iteratedPartialXY f (α + 1) β (mkE2 (A * Real.cos τ) (B * u * Real.sin τ))) :=
      .term (hc.mul contDiff_const) (α + 1) β (d + 1) (by omega) (by omega)
    have ht4 : IsWeightedCurveDeriv f A B u (k + 1)
        (fun τ ↦ (c τ * (B * u * Real.cos τ)) * (Real.sin τ) ^ d *
          iteratedPartialXY f α (β + 1) (mkE2 (A * Real.cos τ) (B * u * Real.sin τ))) :=
      .term (hc.mul (contDiff_const.mul Real.contDiff_cos)) α (β + 1) d (by omega) (by omega)
    exact .add (.add ht1 ht2) (.add ht3 ht4)

private lemma IsWeightedCurveDeriv.eval_eq_zero {f : E2 → ℝ} {A B u : ℝ} {M k : ℕ}
    (hcomp : SatisfiesCompatibility A M f) (hk : k ≤ M) {g : ℝ → ℝ}
    (hg : IsWeightedCurveDeriv f A B u k g) {τ₀ : ℝ} (hsin : Real.sin τ₀ = 0) :
    g τ₀ = 0 := by
  have hcos : Real.cos τ₀ = 1 ∨ Real.cos τ₀ = -1 := by
    have hsq : (Real.cos τ₀) ^ 2 = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq τ₀, hsin]
    exact sq_eq_one_iff.mp hsq
  induction hg with
  | zero => rfl
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | @term c _ α β d hwt _ =>
    cases d with
    | zero =>
      have hle : 2 * α + β ≤ M := by omega
      have hval := (satisfiesCompatibility_iff A M f).mp hcomp α β hle
      rcases hcos with hc1 | hc2
      · simp [hsin, hc1, hval.1]
      · simp [hsin, hc2, hval.2]
    | succ d =>
      simp [hsin]

/-- Under `SatisfiesCompatibility A M f`, all derivatives up to order `min M N` of the elliptic
curve restriction `τ ↦ f (mkE2 (A * cos τ) (B * u * sin τ))` vanish whenever `sin τ₀ = 0`. -/
theorem iteratedDeriv_curve_eq_zero_of_compat {A B u : ℝ} {N M k : ℕ} {f : E2 → ℝ}
    (hf : ContDiff ℝ (N : ℕ) f) (hcomp : SatisfiesCompatibility A M f)
    (hkM : k ≤ M) (hkN : k ≤ N) {τ₀ : ℝ} (hsin : Real.sin τ₀ = 0) :
    iteratedDeriv k (fun τ ↦ f (mkE2 (A * Real.cos τ) (B * u * Real.sin τ))) τ₀ = 0 := by
  have hw : ∀ j ≤ N, IsWeightedCurveDeriv f A B u j
      (iteratedDeriv j (fun τ ↦ f (mkE2 (A * Real.cos τ) (B * u * Real.sin τ)))) := by
    intro j hj
    induction j with
    | zero =>
      have h0 : iteratedDeriv 0 (fun τ ↦ f (mkE2 (A * Real.cos τ) (B * u * Real.sin τ))) =
          fun τ ↦ (1 : ℝ) * (Real.sin τ) ^ 0 *
            iteratedPartialXY f 0 0 (mkE2 (A * Real.cos τ) (B * u * Real.sin τ)) := by
        ext τ; simp [iteratedPartialXY_zero_zero]
      rw [h0]
      exact .term contDiff_const 0 0 0 (by omega) (by omega)
    | succ j ih =>
      rw [iteratedDeriv_succ]
      exact (ih (by omega)).deriv_mem hf (by omega)
  exact (hw k hkN).eval_eq_zero hcomp hkM hsin

/-! ### Compatibility Lemma (`Appendix.tex:102-112`) -/

/-- Compatibility lemma: if `f ∈ C^γ` satisfies the compatibility condition of order `γ - 1` at
`(±A, 0)` with `γ ≥ 1`, then `f(x, C_u(x)) / C_u(x)^γ` is uniformly bounded on `(-A, A)`. -/
theorem compatibility_lemma {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {γ : ℕ} (hγ : 1 ≤ γ)
    {f : E2 → ℝ} (hf : ContDiff ℝ (γ : ℕ) f) (hcomp : SatisfiesCompatibility A (γ - 1) f) :
    ∃ C ≥ 0, ∀ x ∈ Ioo (-A) A,
      |f (mkE2 x (upperBoundary A B x)) / (upperBoundary A B x) ^ γ| ≤ C := by
  let g : ℝ → ℝ := fun τ ↦ f (mkE2 (A * Real.cos τ) (B * Real.sin τ))
  have hg : ContDiff ℝ (γ : ℕ) g := by
    have hγc : ContDiff ℝ (γ : ℕ) (fun τ : ℝ ↦ mkE2 (A * Real.cos τ) (B * Real.sin τ)) := by
      have h1 : ContDiff ℝ (γ : ℕ) (fun τ : ℝ ↦ (A * Real.cos τ, B * Real.sin τ)) :=
        (contDiff_const.mul Real.contDiff_cos).prodMk (contDiff_const.mul Real.contDiff_sin)
      simpa [Function.comp_def, prodToE2CLE_apply] using prodToE2CLE.contDiff.comp h1
    exact hf.comp hγc
  have hvan : ∀ τ₀, Real.sin τ₀ = 0 → ∀ k < γ, iteratedDeriv k g τ₀ = 0 := fun τ₀ hsin k hk ↦ by
    have h1 : g = fun τ ↦ f (mkE2 (A * Real.cos τ) (B * 1 * Real.sin τ)) := by
      ext τ; simp [g]
    rw [h1]
    exact iteratedDeriv_curve_eq_zero_of_compat (u := 1) hf hcomp (by omega) (by omega) hsin
  obtain ⟨C₀, hC₀0, hC₀⟩ := abs_div_sin_pow_le_of_iteratedDeriv_eq_zero_Ioo_zero_pi hg
    (hvan 0 Real.sin_zero) (hvan Real.pi Real.sin_pi)
  refine ⟨C₀ / B ^ γ, div_nonneg hC₀0 (pow_nonneg hB.le γ), fun x hx ↦ ?_⟩
  let τ := Real.arccos (x / A)
  have hx1 : -1 < x / A := by rw [lt_div_iff₀ hA]; linarith [hx.1]
  have hx2 : x / A < 1 := by rw [div_lt_iff₀ hA]; linarith [hx.2]
  have hτ : τ ∈ Ioo 0 Real.pi := ⟨Real.arccos_pos.mpr hx2, Real.arccos_lt_pi.mpr hx1⟩
  have hAx : A * Real.cos τ = x := by
    rw [Real.cos_arccos hx1.le hx2.le]
    exact mul_div_cancel₀ x hA.ne'
  have hCu : upperBoundary A B x = B * Real.sin τ := by
    rw [upperBoundary_apply, Real.sin_arccos, div_pow]
  rw [hCu, mul_pow, mul_comm (B ^ γ), ← div_div, abs_div, abs_of_pos (pow_pos hB γ)]
  have hgx : f (mkE2 x (B * Real.sin τ)) = g τ := by simp [g, hAx]
  rw [hgx]
  exact div_le_div_of_nonneg_right (hC₀ τ hτ) (pow_nonneg hB.le γ)

/-! ### Smooth Boundary Trace Extension & Corrector Coefficient Boundedness -/

/-- Smooth `(c, s)`-extension of the lower-boundary trace `v⁰`:
`boundaryTraceCS A B f c s = ∫ t in (-B * s)..(B * s), f (mkE2 (A * c) t)`. -/
noncomputable def boundaryTraceCS (A B : ℝ) (f : E2 → ℝ) (c s : ℝ) : ℝ :=
  ∫ t in (-B * s)..(B * s), f (mkE2 (A * c) t)

lemma boundaryTraceCS_apply (A B : ℝ) (f : E2 → ℝ) (c s : ℝ) :
    boundaryTraceCS A B f c s = ∫ t in (-B * s)..(B * s), f (mkE2 (A * c) t) := rfl

/-- On `[π, 2π]`, `boundaryTrace` agrees with `boundaryTraceCS` evaluated at `(cos τ, sin τ)`. -/
lemma boundaryTrace_eq_boundaryTraceCS {A B : ℝ} (hA : 0 < A) (f : E2 → ℝ) {τ : ℝ}
    (hτ : τ ∈ Icc Real.pi (2 * Real.pi)) :
    boundaryTrace A B f τ = boundaryTraceCS A B f (Real.cos τ) (Real.sin τ) := by
  rw [boundaryTraceCS_apply]
  exact boundaryTrace_eq_integral hA f hτ

/-- Rescaled integral representation of `boundaryTraceCS` over the fixed interval `[-1, 1]`. -/
lemma boundaryTraceCS_eq_scaled_integral (A B : ℝ) (f : E2 → ℝ) (c s : ℝ) :
    boundaryTraceCS A B f c s =
      B * s * ∫ u in (-1 : ℝ)..1, f (mkE2 (A * c) (B * u * s)) := by
  rw [boundaryTraceCS_apply]
  have hre : (fun u : ℝ ↦ f (mkE2 (A * c) (B * u * s))) =
      fun u : ℝ ↦ f (mkE2 (A * c) ((B * s) * u)) := by
    ext u; ring_nf
  rw [hre]
  simpa [smul_eq_mul, mul_neg, mul_one, neg_mul] using
    (intervalIntegral.smul_integral_comp_mul_left (fun t ↦ f (mkE2 (A * c) t)) (B * s)
      (a := -1) (b := 1)).symm

/-- Regularity of `boundaryTraceCS`: if `f ∈ C^N`, then `(c, s) ↦ boundaryTraceCS A B f c s`
is `C^N` on `ℝ × ℝ`. -/
lemma contDiff_boundaryTraceCS {A B : ℝ} {N : ℕ∞} {f : E2 → ℝ} (hf : ContDiff ℝ N f) :
    ContDiff ℝ N (fun p : ℝ × ℝ ↦ boundaryTraceCS A B f p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ boundaryTraceCS A B f p.1 p.2) =
      fun p : ℝ × ℝ ↦ B * p.2 * ∫ u in (-1 : ℝ)..1, f (mkE2 (A * p.1) (B * u * p.2)) := by
    ext p; exact boundaryTraceCS_eq_scaled_integral A B f p.1 p.2
  rw [heq]
  have hinner : ContDiff ℝ N
      (fun q : (ℝ × ℝ) × ℝ ↦ f (mkE2 (A * q.1.1) (B * q.2 * q.1.2))) := by
    have hmap : ContDiff ℝ N
        (fun q : (ℝ × ℝ) × ℝ ↦ (A * q.1.1, B * q.2 * q.1.2)) :=
      (contDiff_const.mul (contDiff_fst.comp contDiff_fst)).prodMk
        ((contDiff_const.mul contDiff_snd).mul (contDiff_snd.comp contDiff_fst))
    exact hf.comp (prodToE2CLE.contDiff.comp hmap)
  exact (contDiff_const.mul contDiff_snd).mul hinner.parametric_intervalIntegral

/-- Regularity of the periodic extension `τ ↦ boundaryTraceCS A B f (cos τ) (sin τ)`. -/
lemma contDiff_boundaryTrace_ext {A B : ℝ} {N : ℕ∞} {f : E2 → ℝ} (hf : ContDiff ℝ N f) :
    ContDiff ℝ N (fun τ : ℝ ↦ boundaryTraceCS A B f (Real.cos τ) (Real.sin τ)) :=
  (contDiff_boundaryTraceCS hf).comp (Real.contDiff_cos.prodMk Real.contDiff_sin)

/-- Differentiation under the interval integral sign for a `C¹` integrand `F : ℝ × ℝ → ℝ`. -/
lemma deriv_intervalIntegral_of_contDiff {a b : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (t₀ : ℝ) :
    deriv (fun t ↦ ∫ u in a..b, F (t, u)) t₀ = ∫ u in a..b, deriv (fun t ↦ F (t, u)) t₀ := by
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun t u ↦ F (t, u)) (x₀ := t₀) (u := univ) (a := a) (b := b) univ_mem hF.contDiffOn
  have hd : HasDerivAt (fun t ↦ ∫ u in a..b, F (t, u))
      ((∫ u in a..b, fderiv ℝ (fun t ↦ F (t, u)) t₀) 1) t₀ := hfd.hasDerivAt
  rw [hd.deriv]
  let ev1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  have hint : IntervalIntegrable (fun u ↦ fderiv ℝ (fun t ↦ F (t, u)) t₀) volume a b := by
    have hcont : Continuous (fun u ↦ fderiv ℝ (fun t ↦ F (t, u)) t₀) := by
      have h1 : Continuous (fun u ↦ fderiv ℝ F (t₀, u)) :=
        (hF.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)
      have h2 : Continuous (fun u ↦ (fderiv ℝ F (t₀, u)).comp
          (ContinuousLinearMap.inl ℝ ℝ ℝ)) :=
        (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ ℝ ℝ)
          |>.continuous.comp h1
      refine h2.congr fun u ↦ ?_
      have hcomp := (hF.differentiable (by simp) (t₀, u)).hasFDerivAt.comp t₀
        ((hasFDerivAt_id (𝕜 := ℝ) t₀).prodMk (hasFDerivAt_const u t₀))
      simpa [ContinuousLinearMap.inl, Function.comp_def] using hcomp.fderiv.symm
    exact hcont.intervalIntegrable a b
  have hcomm := ev1.intervalIntegral_comp_comm hint
  simpa [ev1, fderiv_apply_one_eq_deriv] using hcomm.symm

private lemma iteratedDeriv_intervalIntegral_of_contDiff {a b : ℝ} {k : ℕ} {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ (k : ℕ) F) (t₀ : ℝ) :
    iteratedDeriv k (fun t ↦ ∫ u in a..b, F (t, u)) t₀ =
      ∫ u in a..b, iteratedDeriv k (fun t ↦ F (t, u)) t₀ := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast Nat.succ_pos k)
    let G : ℝ × ℝ → ℝ := fun q ↦ deriv (fun t ↦ F (t, q.2)) q.1
    have hG_eq : G = fun q ↦ fderiv ℝ F q (1, 0) := by
      ext ⟨t, u⟩
      have hd := (hF1.differentiable (by simp) (t, u)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t u))
      exact hd.deriv
    have hG : ContDiff ℝ (k : ℕ) G := by
      rw [hG_eq]
      let ev : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
      have hfd : ContDiff ℝ (k : ℕ) (fderiv ℝ F) := by
        refine hF.fderiv_right ?_
        have heq : (k : ℕ) + 1 = k + 1 := rfl
        exact_mod_cast heq.le
      exact ev.contDiff.comp hfd
    have hderiv_eq : deriv (fun t ↦ ∫ u in a..b, F (t, u)) = fun t ↦ ∫ u in a..b, G (t, u) := by
      ext t; exact deriv_intervalIntegral_of_contDiff hF1 t
    rw [iteratedDeriv_succ', hderiv_eq, ih hG]
    congr 1
    ext u
    exact congrFun (iteratedDeriv_succ' (f := fun t ↦ F (t, u)) (n := k)).symm t₀

/-- Under `SatisfiesCompatibility A M f`, all derivatives up to order `min (M + 1) N` of the
smooth boundary trace `τ ↦ boundaryTraceCS A B f (cos τ) (sin τ)` vanish whenever `sin τ₀ = 0`. -/
theorem iteratedDeriv_boundaryTrace_eq_zero_of_compat {A B : ℝ} {N M k : ℕ} {f : E2 → ℝ}
    (hf : ContDiff ℝ (N : ℕ) f) (hcomp : SatisfiesCompatibility A M f)
    (hkM : k ≤ M + 1) (hkN : k ≤ N) {τ₀ : ℝ} (hsin : Real.sin τ₀ = 0) :
    iteratedDeriv k (fun τ ↦ boundaryTraceCS A B f (Real.cos τ) (Real.sin τ)) τ₀ = 0 := by
  let I : ℝ → ℝ := fun τ ↦ ∫ u in (-1 : ℝ)..1, f (mkE2 (A * Real.cos τ) (B * u * Real.sin τ))
  have heq : (fun τ ↦ boundaryTraceCS A B f (Real.cos τ) (Real.sin τ)) =
      fun τ ↦ (B * Real.sin τ) * I τ := by
    ext τ; exact boundaryTraceCS_eq_scaled_integral A B f (Real.cos τ) (Real.sin τ)
  rw [heq]
  have hF : ContDiff ℝ (N : ℕ)
      (fun q : ℝ × ℝ ↦ f (mkE2 (A * Real.cos q.1) (B * q.2 * Real.sin q.1))) := by
    have hmap : ContDiff ℝ (N : ℕ)
        (fun q : ℝ × ℝ ↦ (A * Real.cos q.1, B * q.2 * Real.sin q.1)) :=
      (contDiff_const.mul (Real.contDiff_cos.comp contDiff_fst)).prodMk
        ((contDiff_const.mul contDiff_snd).mul (Real.contDiff_sin.comp contDiff_fst))
    exact hf.comp (prodToE2CLE.contDiff.comp hmap)
  have hI : ContDiff ℝ (N : ℕ) I := hF.parametric_intervalIntegral
  have h1 : ContDiffAt ℝ (k : ℕ) (fun τ ↦ B * Real.sin τ) τ₀ :=
    (contDiff_const.mul Real.contDiff_sin).contDiffAt.of_le le_top
  have h2 : ContDiffAt ℝ (k : ℕ) I τ₀ :=
    hI.contDiffAt.of_le (by exact_mod_cast hkN)
  change iteratedDeriv k ((fun τ ↦ B * Real.sin τ) * I) τ₀ = 0
  rw [iteratedDeriv_mul h1 h2]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  cases i with
  | zero => simp [hsin]
  | succ i =>
    have hki : k - (i + 1) ≤ N := by omega
    have hFk : ContDiff ℝ ((k - (i + 1) : ℕ) : ℕ)
        (fun q : ℝ × ℝ ↦ f (mkE2 (A * Real.cos q.1) (B * q.2 * Real.sin q.1))) :=
      hF.of_le (by exact_mod_cast hki)
    have hId : iteratedDeriv (k - (i + 1)) I τ₀ = 0 := by
      rw [iteratedDeriv_intervalIntegral_of_contDiff hFk τ₀]
      have hzero : ∀ u : ℝ, iteratedDeriv (k - (i + 1))
          (fun τ ↦ f (mkE2 (A * Real.cos τ) (B * u * Real.sin τ))) τ₀ = 0 := fun u ↦
        iteratedDeriv_curve_eq_zero_of_compat hf hcomp (by omega) hki hsin
      simp [hzero]
    simp [hId]

/-- Under `ContDiff ℝ 3 f` and `SatisfiesCompatibility A 2 f`, the smooth extension
`boundaryTraceCS A B f` and its first and second Fréchet derivatives vanish at `(±1, 0)`. -/
theorem boundaryTraceCS_vanish_order2 {A B : ℝ} {f : E2 → ℝ}
    (hf : ContDiff ℝ 3 f) (hcomp : SatisfiesCompatibility A 2 f) {c₀ : ℝ}
    (hc₀ : c₀ = 1 ∨ c₀ = -1) :
    boundaryTraceCS A B f c₀ 0 = 0 ∧
      fderiv ℝ (fun p : ℝ × ℝ ↦ boundaryTraceCS A B f p.1 p.2) (c₀, 0) = 0 ∧
      iteratedFDeriv ℝ 2 (fun p : ℝ × ℝ ↦ boundaryTraceCS A B f p.1 p.2) (c₀, 0) = 0 := by
  let G : ℝ × ℝ → ℝ := fun p ↦ boundaryTraceCS A B f p.1 p.2
  have hG : ContDiff ℝ 3 G := contDiff_boundaryTraceCS hf
  have hG2 : ContDiff ℝ 2 G := hG.of_le (by norm_num)
  have hG1 : Differentiable ℝ G := hG.differentiable (by simp)
  have hG0 : ∀ c : ℝ, G (c, 0) = 0 := fun c ↦ by
    simp [G, boundaryTraceCS_eq_scaled_integral]
  have hGod : ∀ c s : ℝ, G (c, -s) = -G (c, s) := fun c s ↦ by
    simp only [G, boundaryTraceCS_apply, mul_neg]
    rw [intervalIntegral.integral_symm]
    ring_nf
  have hDc0 : ∀ c : ℝ, fderiv ℝ G (c, 0) (1, 0) = 0 := fun c ↦ by
    have hd := (hG1 (c, 0)).hasFDerivAt.comp_hasDerivAt c
      ((hasDerivAt_id' c).prodMk (hasDerivAt_const c (0 : ℝ)))
    have hconst : (fun x ↦ G (x, 0)) = fun _ ↦ 0 := funext hG0
    simpa [Function.comp_def, hconst, deriv_const] using hd.deriv.symm
  have hDs0 : ∀ c : ℝ, fderiv ℝ G (c, 0) (0, 1) = 2 * B * f (mkE2 (A * c) 0) := fun c ↦ by
    have hd := (hG1 (c, 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) c).prodMk (hasDerivAt_id' (0 : ℝ)))
    have hval : (fun s ↦ G (c, s)) = fun s ↦
        (B * s) * ∫ u in (-1 : ℝ)..1, f (mkE2 (A * c) (B * u * s)) :=
      funext fun s ↦ boundaryTraceCS_eq_scaled_integral A B f c s
    have hI : ContDiff ℝ 1 (fun s ↦ ∫ u in (-1 : ℝ)..1, f (mkE2 (A * c) (B * u * s))) := by
      have hmap : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ f (mkE2 (A * c) (B * q.2 * q.1))) :=
        (hf.of_le (by norm_num)).comp (prodToE2CLE.contDiff.comp
          (contDiff_const.prodMk ((contDiff_const.mul contDiff_snd).mul contDiff_fst)))
      exact hmap.parametric_intervalIntegral
    have hmul := ((hasDerivAt_id' (0 : ℝ)).const_mul B).mul
      ((hI.differentiable (by simp) 0).hasDerivAt)
    have h0 : deriv (fun s ↦ G (c, s)) 0 = 2 * B * f (mkE2 (A * c) 0) := by
      rw [hval]
      change deriv ((fun y ↦ B * y) * fun s ↦
        ∫ u in (-1 : ℝ)..1, f (mkE2 (A * c) (B * u * s))) 0 = _
      rw [hmul.deriv]
      simp only [mul_zero, zero_mul, add_zero, mul_one, intervalIntegral.integral_const,
        smul_eq_mul]
      ring
    have hd' : deriv (fun s ↦ G (c, s)) 0 = fderiv ℝ G (c, 0) (0, 1) := hd.deriv
    rw [← hd', h0]
  have hf0 : f (mkE2 (A * c₀) 0) = 0 := by
    have hv := (satisfiesCompatibility_iff A 2 f).mp hcomp 0 0 (by omega)
    rcases hc₀ with rfl | rfl
    · simpa [iteratedPartialXY_zero_zero] using hv.1
    · simpa [iteratedPartialXY_zero_zero] using hv.2
  have hfx0 : partialX f (mkE2 (A * c₀) 0) = 0 := by
    have hv := (satisfiesCompatibility_iff A 2 f).mp hcomp 1 0 (by omega)
    rcases hc₀ with rfl | rfl
    · simpa [iteratedPartialXY_one_zero] using hv.1
    · simpa [iteratedPartialXY_one_zero] using hv.2
  have hfd0 : fderiv ℝ G (c₀, 0) = 0 := by
    apply ContinuousLinearMap.ext
    rintro ⟨v₁, v₂⟩
    have hdec : (v₁, v₂) = v₁ • ((1 : ℝ), (0 : ℝ)) + v₂ • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hdec, map_add, map_smul, map_smul, hDc0 c₀, hDs0 c₀, hf0]
    simp
  have hGfd_diff : Differentiable ℝ (fderiv ℝ G) :=
    (hG2.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have h2_10_10 : fderiv ℝ (fderiv ℝ G) (c₀, 0) (1, 0) (1, 0) = 0 := by
    let ev : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
    have hd := (ev.hasFDerivAt.comp (c₀, 0) (hGfd_diff (c₀, 0)).hasFDerivAt).comp_hasDerivAt c₀
      ((hasDerivAt_id' c₀).prodMk (hasDerivAt_const c₀ (0 : ℝ)))
    have hzero : (fun c ↦ fderiv ℝ G (c, 0) (1, 0)) = fun _ ↦ 0 := funext hDc0
    simpa [ev, Function.comp_def, hzero, deriv_const] using hd.deriv.symm
  have h2_10_01 : fderiv ℝ (fderiv ℝ G) (c₀, 0) (1, 0) (0, 1) = 0 := by
    let ev : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
    have hd := (ev.hasFDerivAt.comp (c₀, 0) (hGfd_diff (c₀, 0)).hasFDerivAt).comp_hasDerivAt c₀
      ((hasDerivAt_id' c₀).prodMk (hasDerivAt_const c₀ (0 : ℝ)))
    have hfn : (fun c ↦ fderiv ℝ G (c, 0) (0, 1)) = fun c ↦ 2 * B * f (mkE2 (A * c) 0) :=
      funext hDs0
    have hcompd : HasDerivAt (fun c ↦ 2 * B * f (mkE2 (A * c) 0))
        (2 * B * (partialX f (mkE2 (A * c₀) 0) * A + partialY f (mkE2 (A * c₀) 0) * 0)) c₀ :=
      (hasDerivAt_comp_mkE2 (hf.differentiable (by simp) _)
        (by simpa using (hasDerivAt_id' c₀).const_mul A)
        (hasDerivAt_const c₀ 0)).const_mul (2 * B)
    have hres : deriv (fun c ↦ fderiv ℝ G (c, 0) (0, 1)) c₀ = 0 := by
      rw [hfn, hcompd.deriv, hfx0]; ring
    simpa [ev, Function.comp_def] using hd.deriv.symm.trans hres
  have h2_01_10 : fderiv ℝ (fderiv ℝ G) (c₀, 0) (0, 1) (1, 0) = 0 := by
    rw [(hG2.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)]
    exact h2_10_01
  have h2_01_01 : fderiv ℝ (fderiv ℝ G) (c₀, 0) (0, 1) (0, 1) = 0 := by
    let ev : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
    have hd := (ev.hasFDerivAt.comp (c₀, 0) (hGfd_diff (c₀, 0)).hasFDerivAt).comp_hasDerivAt
      (0 : ℝ) ((hasDerivAt_const (0 : ℝ) c₀).prodMk (hasDerivAt_id' (0 : ℝ)))
    have hfn : (fun s ↦ fderiv ℝ G (c₀, s) (0, 1)) = deriv (fun s ↦ G (c₀, s)) := by
      ext s
      exact ((hG1 (c₀, s)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s c₀).prodMk (hasDerivAt_id' s))).deriv.symm
    have hodd_d1 : ∀ s, deriv (fun t ↦ G (c₀, t)) (-s) = deriv (fun t ↦ G (c₀, t)) s := fun s ↦ by
      have h1 : (fun t ↦ G (c₀, -t)) = fun t ↦ -G (c₀, t) := funext (hGod c₀)
      have hdiff_s : Differentiable ℝ (fun t ↦ G (c₀, t)) :=
        hG1.comp (differentiable_const c₀ |>.prodMk differentiable_id)
      have hl : HasDerivAt (fun t ↦ G (c₀, -t)) (-(deriv (fun t ↦ G (c₀, t)) (-s))) s := by
        simpa [Function.comp_def] using (hdiff_s (-s)).hasDerivAt.comp s (hasDerivAt_neg s)
      have hr : HasDerivAt (fun t ↦ -G (c₀, t)) (-(deriv (fun t ↦ G (c₀, t)) s)) s :=
        (hdiff_s s).hasDerivAt.neg
      rw [h1] at hl
      linarith [hl.unique hr]
    have hdiff_d1 : Differentiable ℝ (deriv (fun t ↦ G (c₀, t))) := by
      rw [← hfn]
      exact (ev.differentiable.comp hGfd_diff).comp
        (differentiable_const c₀ |>.prodMk differentiable_id)
    have hl2 : HasDerivAt (fun s ↦ deriv (fun t ↦ G (c₀, t)) (-s))
        (-(deriv (deriv (fun t ↦ G (c₀, t))) 0)) (0 : ℝ) := by
      simpa [Function.comp_def] using
        (hdiff_d1 (-(0 : ℝ))).hasDerivAt.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have hr2 : HasDerivAt (fun s ↦ deriv (fun t ↦ G (c₀, t)) s)
        (deriv (deriv (fun t ↦ G (c₀, t))) 0) (0 : ℝ) := (hdiff_d1 0).hasDerivAt
    have heq_fn : (fun s ↦ deriv (fun t ↦ G (c₀, t)) (-s)) = deriv (fun t ↦ G (c₀, t)) :=
      funext hodd_d1
    rw [heq_fn] at hl2
    have hdd0 : deriv (deriv (fun t ↦ G (c₀, t))) 0 = 0 := by linarith [hl2.unique hr2]
    have hd' : deriv (fun s ↦ fderiv ℝ G (c₀, s) (0, 1)) 0 =
        fderiv ℝ (fderiv ℝ G) (c₀, 0) (0, 1) (0, 1) := hd.deriv
    rw [← hd', hfn, hdd0]
  refine ⟨hG0 c₀, hfd0, ?_⟩
  ext m
  have hm0 : m 0 = (m 0).1 • ((1 : ℝ), (0 : ℝ)) + (m 0).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hm1 : m 1 = (m 1).1 • ((1 : ℝ), (0 : ℝ)) + (m 1).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hm_eq : m = ![m 0, m 1] := by funext i; fin_cases i <;> rfl
  change iteratedFDeriv ℝ 2 G (c₀, 0) m = 0
  rw [hm_eq, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hm0, hm1]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    h2_10_10, h2_10_01, h2_01_10, h2_01_01]
  ring

/-- Boundedness of every generic corrector coefficient `a_{0,q}(τ)` on `(π, 2π)` when either
`q ≤ 1` or `f` satisfies the compatibility condition of order `M ≥ q - 2 ≥ 0`. -/
theorem isCorrectorCoeff_bddOn_Ioo {A B : ℝ} (hA : 0 < A) {q : ℤ} {M : ℕ}
    {f : E2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hq : q ≤ 1 ∨ (2 ≤ q ∧ q - 2 ≤ (M : ℤ) ∧ SatisfiesCompatibility A M f))
    {a : ℝ → ℝ} (ha : IsCorrectorCoeff (boundaryTrace A B f) q a) :
    ∃ C ≥ 0, ∀ τ ∈ Ioo Real.pi (2 * Real.pi), |a τ| ≤ C := by
  let v0_ext : ℝ → ℝ := fun τ ↦ boundaryTraceCS A B f (Real.cos τ) (Real.sin τ)
  have hv0_smooth : ContDiff ℝ (⊤ : ℕ∞) v0_ext := contDiff_boundaryTrace_ext hf
  have hv0_cd : ∀ r : ℕ, ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv r v0_ext) := fun r ↦ by
    induction r with
    | zero => simpa using hv0_smooth
    | succ r ih =>
      rw [iteratedDeriv_succ]
      exact (contDiff_infty_iff_deriv.mp ih).2
  have hv0_eq : EqOn (boundaryTrace A B f) v0_ext (Ioo Real.pi (2 * Real.pi)) := fun τ hτ ↦
    boundaryTrace_eq_boundaryTraceCS hA f ⟨hτ.1.le, hτ.2.le⟩
  have hderiv_eq : ∀ r : ℕ, ∀ τ ∈ Ioo Real.pi (2 * Real.pi),
      iteratedDeriv r (boundaryTrace A B f) τ = iteratedDeriv r v0_ext τ := fun r τ hτ ↦
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hτ) hv0_eq).iteratedDeriv_eq r
  induction ha with
  | zero => exact ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨C₁, hC₁0, hC₁⟩ := ih₁
    obtain ⟨C₂, hC₂0, hC₂⟩ := ih₂
    refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun τ hτ ↦ ?_⟩
    exact (abs_add_le _ _).trans (add_le_add (hC₁ τ hτ) (hC₂ τ hτ))
  | @term c hc j r hjr =>
    obtain ⟨Cc, hCc⟩ := (isCompact_Icc (a := Real.pi)
      (b := 2 * Real.pi)).exists_bound_of_continuousOn hc.continuous.continuousOn
    have hCc' : ∀ τ ∈ Ioo Real.pi (2 * Real.pi), |c τ| ≤ max Cc 0 := fun τ hτ ↦ by
      simpa [Real.norm_eq_abs] using (hCc τ ⟨hτ.1.le, hτ.2.le⟩).trans (le_max_left Cc 0)
    by_cases hj : j ≤ 0
    · let m : ℕ := (-j).toNat
      have hm : (m : ℤ) = -j := Int.toNat_of_nonneg (by omega)
      have hcont : Continuous (fun τ ↦ (Real.sin τ) ^ m * iteratedDeriv r v0_ext τ) :=
        (Real.continuous_sin.pow m).mul (hv0_cd r).continuous
      obtain ⟨Cv, hCv⟩ := (isCompact_Icc (a := Real.pi)
        (b := 2 * Real.pi)).exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max Cc 0 * max Cv 0, mul_nonneg (le_max_right _ _) (le_max_right _ _),
        fun τ hτ ↦ ?_⟩
      dsimp only
      rw [hderiv_eq r τ hτ, ← hm, zpow_natCast, mul_assoc, abs_mul]
      have hvb : |(Real.sin τ) ^ m * iteratedDeriv r v0_ext τ| ≤ max Cv 0 := by
        simpa [Real.norm_eq_abs] using (hCv τ ⟨hτ.1.le, hτ.2.le⟩).trans (le_max_left Cv 0)
      exact mul_le_mul (hCc' τ hτ) hvb (abs_nonneg _) (le_max_right _ _)
    · push Not at hj
      let m : ℕ := j.toNat
      have hm : (m : ℤ) = j := Int.toNat_of_nonneg hj.le
      have hm_pos : 1 ≤ m := by omega
      let g : ℝ → ℝ := iteratedDeriv r v0_ext
      have hg : ContDiff ℝ (m : ℕ) g := (hv0_cd r).of_le (by simp)
      have hvan : ∀ τ₀, Real.sin τ₀ = 0 → ∀ k < m, iteratedDeriv k g τ₀ = 0 := by
        intro τ₀ hsin k hk
        have hcomp_it : iteratedDeriv k g τ₀ = iteratedDeriv (k + r) v0_ext τ₀ := by
          dsimp only [g]
          rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
            ← Function.iterate_add_apply]
        rw [hcomp_it]
        rcases hq with hq1 | ⟨_, hqM, hcomp⟩
        · have hkr0 : k + r = 0 := by omega
          rw [hkr0, iteratedDeriv_zero]
          simp [v0_ext, boundaryTraceCS_eq_scaled_integral, hsin]
        · have hkrM : k + r ≤ M + 1 := by omega
          exact iteratedDeriv_boundaryTrace_eq_zero_of_compat (N := k + r)
            (hf.of_le (by simp)) hcomp hkrM le_rfl hsin
      obtain ⟨Cg, hCg0, hCg⟩ := abs_div_sin_pow_le_of_iteratedDeriv_eq_zero_Ioo_pi_two_pi hg
        (hvan Real.pi Real.sin_pi) (hvan (2 * Real.pi) Real.sin_two_pi)
      refine ⟨max Cc 0 * Cg, mul_nonneg (le_max_right _ _) hCg0, fun τ hτ ↦ ?_⟩
      dsimp only
      rw [hderiv_eq r τ hτ, ← hm, zpow_neg, zpow_natCast, mul_assoc, abs_mul,
        inv_mul_eq_div]
      exact mul_le_mul (hCc' τ hτ) (hCg τ hτ) (abs_nonneg _) (le_max_right _ _)

/-- Corollary matching the paper's compatibility order `M = 2 + 3 * n` (`2 + 3n ≥ q - 2 ≥ 0`). -/
theorem isCorrectorCoeff_bddOn_Ioo_of_compat_three {A B : ℝ} (hA : 0 < A) {q : ℤ} {n : ℕ}
    {f : E2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hq : q ≤ 1 ∨ (0 ≤ q - 2 ∧ q - 2 ≤ (2 + 3 * n : ℕ) ∧
      SatisfiesCompatibility A (2 + 3 * n) f))
    {a : ℝ → ℝ} (ha : IsCorrectorCoeff (boundaryTrace A B f) q a) :
    ∃ C ≥ 0, ∀ τ ∈ Ioo Real.pi (2 * Real.pi), |a τ| ≤ C := by
  refine isCorrectorCoeff_bddOn_Ioo (M := 2 + 3 * n) hA hf ?_ ha
  rcases hq with h1 | ⟨h2, h3, h4⟩
  · exact Or.inl h1
  · exact Or.inr ⟨by omega, h3, h4⟩

/-- Counterexample to a literal reading of the `a_{0,q}` boundedness lemma
(`Elliptical_Domain.tex:99-101`, `Appendix.tex:177-179`) when `\eqref{e:append_comp_cond}` is
interpreted strictly at fixed order `2` rather than order `2 + 3n`: for any ellipse semi-axes
`A, B > 0`, the smooth forcing `f(x, y) = y⁴` satisfies `SatisfiesCompatibility A 2 f`, yet at
`q = 6` (where `n = 1` satisfies `2 + 3n = 5 ≥ q - 2 = 4 ≥ 0`), the coefficient
`a(τ) = (sin τ)⁻⁶ v⁰(τ) = (2 / 5) B⁵ / sin τ` belongs to `IsCorrectorCoeff (boundaryTrace A B f) 6`
and is unbounded on `(π, 2π)`. -/
theorem isCorrectorCoeff_unbounded_of_order_two_compat {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ (f : E2 → ℝ) (a : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      SatisfiesCompatibility A 2 f ∧
      IsCorrectorCoeff (boundaryTrace A B f) 6 a ∧
      ¬ ∃ C ≥ 0, ∀ τ ∈ Ioo Real.pi (2 * Real.pi), |a τ| ≤ C := by
  let f : E2 → ℝ := fun p ↦ (p 1) ^ 4
  let a : ℝ → ℝ := fun τ ↦
    (1 : ℝ) * (Real.sin τ) ^ (-(6 : ℤ)) * iteratedDeriv 0 (boundaryTrace A B f) τ
  refine ⟨f, a, ?_, ?_, ?_, ?_⟩
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).pow 4
  · intro α β hαβ
    have hinner : ∀ x : ℝ, iteratedDeriv β (fun y : ℝ ↦ f (mkE2 x y)) 0 = 0 := by
      intro x
      have hfun : (fun y : ℝ ↦ f (mkE2 x y)) = fun y : ℝ ↦ y ^ 4 := by
        ext y; simp [f]
      rw [hfun]
      have hβ : β = 0 ∨ β = 1 ∨ β = 2 := by omega
      rcases hβ with rfl | rfl | rfl
      · simp
      · rw [iteratedDeriv_one]
        exact (hasDerivAt_pow 4 (0 : ℝ)).deriv.trans (by norm_num)
      · rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hderiv1 : deriv (fun y : ℝ ↦ y ^ 4) = fun y : ℝ ↦ 4 * y ^ 3 := by
          ext y
          simp
        rw [hderiv1]
        have hd2 : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 3) (4 * (3 * (0 : ℝ) ^ 2)) 0 :=
          (hasDerivAt_pow 3 (0 : ℝ)).const_mul 4
        exact hd2.deriv.trans (by norm_num)
    have hzero_at : ∀ x₀ : ℝ, iteratedPartialXY f α β (mkE2 x₀ 0) = 0 := by
      intro x₀
      rw [iteratedPartialXY_apply, mkE2_apply_zero, mkE2_apply_one]
      have hfun0 : (fun x ↦ iteratedDeriv β (fun y ↦ f (mkE2 x y)) 0) = fun _ ↦ (0 : ℝ) := by
        ext x; exact hinner x
      rw [hfun0]
      cases α with
      | zero => simp
      | succ k =>
        rw [iteratedDeriv_succ']
        simp [deriv_const']
    exact ⟨hzero_at A, hzero_at (-A)⟩
  · exact IsCorrectorCoeff.term contDiff_const 6 0 (by omega)
  · rintro ⟨C, hC0, hC⟩
    have hB5 : 0 < B ^ 5 := pow_pos hB 5
    let t : ℝ := min (Real.pi / 2) (B ^ 5 / (5 * (C + 1)))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have ht_le_pi2 : t ≤ Real.pi / 2 := min_le_left _ _
    have ht_le_bound : t ≤ B ^ 5 / (5 * (C + 1)) := min_le_right _ _
    let τ : ℝ := Real.pi + t
    have hτ_mem : τ ∈ Ioo Real.pi (2 * Real.pi) :=
      ⟨by linarith, by linarith [Real.pi_pos]⟩
    have hsin_eq : Real.sin τ = -Real.sin t := by
      dsimp only [τ]
      rw [add_comm, Real.sin_add_pi]
    have hsin_t_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_pos])
    have hsin_t_le : Real.sin t ≤ t := Real.sin_le ht_pos.le
    have hsin_ne : Real.sin τ ≠ 0 := by linarith
    have hv0_eq : boundaryTrace A B f τ = (2 / 5 : ℝ) * B ^ 5 * (Real.sin τ) ^ 5 := by
      rw [boundaryTrace_eq_integral hA f ⟨hτ_mem.1.le, hτ_mem.2.le⟩]
      have hfun : (fun s : ℝ ↦ f (mkE2 (A * Real.cos τ) s)) = fun s : ℝ ↦ s ^ 4 := by
        ext s; simp [f]
      rw [hfun]
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ s ^ 5 / 5) (f' := fun s : ℝ ↦ s ^ 4)
        (a := -B * Real.sin τ) (b := B * Real.sin τ)
        (fun s _ ↦ by
          have hd := (hasDerivAt_pow 5 s).div_const 5
          convert hd using 1
          ring)
        ((continuous_pow 4).intervalIntegrable _ _)
      rw [hint]
      ring
    have ha_eq : a τ = (2 / 5 : ℝ) * B ^ 5 / Real.sin τ := by
      simp only [a, one_mul, iteratedDeriv_zero, hv0_eq, zpow_neg]
      field_simp [hsin_ne]
    have ha_abs : |a τ| = (2 / 5 : ℝ) * B ^ 5 / Real.sin t := by
      rw [ha_eq, hsin_eq, abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos hsin_t_pos]
    have hle : (2 / 5 : ℝ) * B ^ 5 / Real.sin t ≤ C := by
      rw [← ha_abs]
      exact hC τ hτ_mem
    have hC1 : 0 < C + 1 := by linarith
    have hmul : (2 / 5 : ℝ) * B ^ 5 ≤ C * Real.sin t :=
      (div_le_iff₀ hsin_t_pos).mp hle
    have hmul2 : C * Real.sin t ≤ C * (B ^ 5 / (5 * (C + 1))) :=
      mul_le_mul_of_nonneg_left (hsin_t_le.trans ht_le_bound) hC0
    have hstrict : C * (B ^ 5 / (5 * (C + 1))) < (2 / 5 : ℝ) * B ^ 5 := by
      have h1 : C / (C + 1) < 1 := (div_lt_one hC1).mpr (by linarith)
      have h2 : C * (B ^ 5 / (5 * (C + 1))) = (C / (C + 1)) * (B ^ 5 / 5) := by
        field_simp [hC1.ne']
      rw [h2]
      nlinarith
    linarith

end Papers.arxiv_2312_03295
