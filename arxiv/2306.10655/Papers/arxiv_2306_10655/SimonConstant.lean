module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
N. S. Witte, "An Infinite Product of the Incomplete Beta Function-type Hypergeometric Function and
its Probabilistic Origins", arXiv:2306.10655v2, https://arxiv.org/abs/2306.10655. Original
paper copyright (c) 2023 N. S. Witte, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2306_10655.InterpolatingProduct

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary Behavior of Simon's Constant as `α → 1⁻` (`arXiv:2306.10655v2`)

Formalization of the boundary divergence of Simon's constant $c(\alpha, \gamma)$ as
$\alpha \to 1^-$ for all $\gamma > 0$ from N. S. Witte, *An Infinite Product of the Incomplete
Beta Function-type Hypergeometric Function and its Probabilistic Origins*
(`2f1_products_v-4.tex`, `arXiv:2306.10655v2`, lines 216--227 and
1580--1587, Fig. 5): $c(\alpha, \gamma) \to 0$ when $0 < \gamma < 1$, and
$c(\alpha, \gamma) \to +\infty$ when $\gamma \ge 1$.

All results are proved under standard Lean axioms without external axiomatizations.

## Main declarations

- `one_sub_rpow_mul_hypergeomFactor_eq_integral`: Beta-integral formula for $u_k$.
- `one_sub_rpow_mul_hypergeomFactor_ge_rpow`, `exp_neg_div_le_one_sub_rpow_mul_hypergeomFactor`:
  convexity tangent-line lower bounds on $u_k$.
- `one_sub_rpow_mul_hypergeomFactor_le_quadratic`: quadratic Beta-moment upper bound on $u_k$.
- `log_simonConstant_eq`: logarithmic series formula for $\log c(\alpha, \gamma)$.
- `tendsto_simonConstant_of_lt_one`, `tendsto_simonConstant_of_one_lt`,
  `tendsto_simonConstant_one`, `tendsto_simonConstant_of_one_le`: limits as $\alpha \to 1^-$.

## Source correspondence

Source file: `2f1_products_v-4.tex` (`arXiv:2306.10655v2`),
`\label{constant}` (lines 222--226) and closing discussion of Fig. 5 (lines 1585--1587).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_10655

open Real Filter Set Topology MeasureTheory
open scoped Nat Interval

/-! ### 1. Beta-Integral Representation and Moment Bounds for `u_k` -/

section BetaIntegralAndBounds

/-- Beta-integral representation of `(1 - α) ^ γ * hypergeomFactor α γ k` in terms of
`p = α / (1 - α)` for `0 ≤ α < 1`, `0 < γ`, and `1 ≤ k`. -/
theorem one_sub_rpow_mul_hypergeomFactor_eq_integral {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ : 0 < γ) {k : ℕ} (hk : 1 ≤ k) :
    (1 - α) ^ γ * hypergeomFactor α γ k =
      (k : ℝ) * γ *
        ∫ z in (0 : ℝ)..1, (1 - z) ^ ((k : ℝ) * γ - 1) * (1 + (α / (1 - α)) * z) ^ (-γ) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsf := sFactor_eq_integral (α := α) (γ := γ) (s := 1 - ((k : ℝ) - 1) * γ)
    (abs_lt.mpr ⟨by linarith, hα1⟩) (by nlinarith)
  rw [sFactor_one_sub_nat_sub_one_mul] at hsf
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun t : ℝ ↦ t ^ (γ - (1 - ((k : ℝ) - 1) * γ)) * (1 - α * t) ^ (-γ)) 1
  rw [sub_self, sub_zero] at hsub
  rw [hsf, ← hsub, show 1 + γ - (1 - ((k : ℝ) - 1) * γ) = (k : ℝ) * γ by ring,
    ← mul_assoc, mul_comm ((1 - α) ^ γ), mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1; refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hz
  have harg : 1 - α * (1 - z) = (1 - α) * (1 + (α / (1 - α)) * z) := by
    field_simp [h1α.ne']; ring
  have hpos2 : 0 ≤ 1 + (α / (1 - α)) * z := by linarith [mul_nonneg (div_nonneg hα0 h1α.le) hz.1]
  have hcancel : (1 - α) ^ γ * (1 - α) ^ (-γ) = 1 := by
    rw [← Real.rpow_add h1α, add_neg_cancel, Real.rpow_zero]
  rw [show γ - (1 - ((k : ℝ) - 1) * γ) = (k : ℝ) * γ - 1 by ring, harg,
    Real.mul_rpow h1α.le hpos2]
  linear_combination ((1 - z) ^ ((k : ℝ) * γ - 1) * (1 + α / (1 - α) * z) ^ (-γ)) * hcancel

private lemma intervalIntegrable_one_sub_rpow_mul_cont {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) :
    IntervalIntegrable (fun z : ℝ ↦ (1 - z) ^ (a - 1) * g z) volume 0 1 := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
    (r := a - 1) (by linarith)).comp_sub_left 1
  rw [sub_zero, sub_self] at h
  exact h.symm.mul_continuousOn (by rwa [Set.uIcc_of_le zero_le_one])

private lemma integral_one_sub_rpow_mul_pow (m : ℕ) :
    ∀ {a : ℝ}, 0 < a →
      a * ∫ z in (0 : ℝ)..1, (1 - z) ^ (a - 1) * z ^ m =
        (m.factorial : ℝ) / ∏ j ∈ Finset.range m, (a + ((j : ℝ) + 1)) := by
  induction m with
  | zero =>
    intro a ha
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, Finset.range_zero,
      Finset.prod_empty, div_one]
    have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
      (fun t : ℝ ↦ t ^ (a - 1)) 1
    rw [sub_self, sub_zero] at hsub
    rw [hsub, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < a - 1)), sub_add_cancel,
      Real.one_rpow, Real.zero_rpow ha.ne', sub_zero]
    field_simp [ha.ne']
  | succ m ih =>
    intro a ha
    let F : ℝ → ℝ := fun z ↦ -(1 - z) ^ a * z ^ (m + 1)
    let f₁ : ℝ → ℝ := fun z ↦ a * ((1 - z) ^ (a - 1) * z ^ (m + 1))
    let f₂ : ℝ → ℝ := fun z ↦ -((m + 1 : ℕ) : ℝ) * ((1 - z) ^ a * z ^ m)
    have hcontF : ContinuousOn F (Set.Icc 0 1) :=
      ((Real.continuous_rpow_const ha.le).comp_continuousOn (by fun_prop)).neg.mul
        (continuous_pow (m + 1)).continuousOn
    have hderivF : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivWithinAt F (f₁ z + f₂ z) (Set.Ioi z) z := fun z hz ↦ by
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) z := by
        simpa using (hasDerivAt_id' z).const_sub (1 : ℝ)
      have hd1 : HasDerivAt (fun x : ℝ ↦ -(1 - x) ^ a) (a * (1 - z) ^ (a - 1)) z := by
        have hr := ((Real.hasDerivAt_rpow_const (x := 1 - z) (p := a)
          (Or.inl (sub_pos.mpr hz.2).ne')).comp z hsub).const_mul (-1)
        simpa [neg_one_mul] using hr.congr_deriv (by ring)
      have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * z ^ m) z := by
        simpa using hasDerivAt_pow (m + 1) z
      exact (hd1.mul hd2).hasDerivWithinAt.congr_deriv (by dsimp only [f₁, f₂]; ring)
    have hint1 : IntervalIntegrable f₁ volume 0 1 :=
      (intervalIntegrable_one_sub_rpow_mul_cont ha
        (continuous_pow (m + 1)).continuousOn).const_mul a
    have hint2 : IntervalIntegrable f₂ volume 0 1 := ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le zero_le_one]
      exact continuousOn_const.mul
        (((Real.continuous_rpow_const ha.le).comp_continuousOn (by fun_prop)).mul
          (continuous_pow m).continuousOn))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
      hcontF hderivF (hint1.add hint2)
    rw [show F 1 = 0 by simp [F, Real.zero_rpow ha.ne'], show F 0 = 0 by simp [F], sub_self,
      intervalIntegral.integral_add hint1 hint2] at hftc
    have h1 : ∫ z in (0 : ℝ)..1, f₁ z = a * ∫ z in (0 : ℝ)..1, (1 - z) ^ (a - 1) * z ^ (m + 1) := by
      simp [f₁, intervalIntegral.integral_const_mul]
    have h2 : ∫ z in (0 : ℝ)..1, f₂ z =
        -((m + 1 : ℕ) : ℝ) * ∫ z in (0 : ℝ)..1, (1 - z) ^ ((a + 1) - 1) * z ^ m := by
      simp [f₂, intervalIntegral.integral_const_mul]
    have ha1 : 0 < a + 1 := by linarith
    have hrec : a * ∫ z in (0 : ℝ)..1, (1 - z) ^ (a - 1) * z ^ (m + 1) =
        ((m + 1 : ℕ) : ℝ) / (a + 1) *
          ((a + 1) * ∫ z in (0 : ℝ)..1, (1 - z) ^ ((a + 1) - 1) * z ^ m) := by
      rw [show a * ∫ z in (0 : ℝ)..1, (1 - z) ^ (a - 1) * z ^ (m + 1) =
          ((m + 1 : ℕ) : ℝ) * ∫ z in (0 : ℝ)..1, (1 - z) ^ ((a + 1) - 1) * z ^ m by linarith]
      field_simp [ha1.ne']
    have hprod : ∏ j ∈ Finset.range (m + 1), (a + ((j : ℝ) + 1)) =
        (a + 1) * ∏ j ∈ Finset.range m, (a + 1 + ((j : ℝ) + 1)) := by
      rw [Finset.prod_range_succ']; simp only [Nat.cast_zero, zero_add, mul_comm (a + 1)]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
    rw [hrec, ih ha1, hprod, Nat.factorial_succ, Nat.cast_mul, div_mul_div_comm]

private lemma integral_one_sub_rpow_poly {a : ℝ} (ha : 0 < a) (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    a * ∫ z in (0 : ℝ)..1, (1 - z) ^ (a - 1) *
        (c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3 + c₄ * z ^ 4) =
      c₀ + c₁ / (a + 1) + 2 * c₂ / ((a + 1) * (a + 2)) +
        6 * c₃ / ((a + 1) * (a + 2) * (a + 3)) +
        24 * c₄ / ((a + 1) * (a + 2) * (a + 3) * (a + 4)) := by
  have hI : ∀ m d, IntervalIntegrable (fun z : ℝ ↦ (1 - z) ^ (a - 1) * (d * z ^ m)) volume 0 1 :=
    fun m d ↦ intervalIntegrable_one_sub_rpow_mul_cont ha (by fun_prop)
  have hpull : ∀ m d, ∫ z in (0 : ℝ)..1, (1 - z) ^ (a - 1) * (d * z ^ m) =
      d * ∫ z in (0 : ℝ)..1, (1 - z) ^ (a - 1) * z ^ m := fun m d ↦ by
    rw [show (fun z : ℝ ↦ (1 - z) ^ (a - 1) * (d * z ^ m)) =
        fun z ↦ d * ((1 - z) ^ (a - 1) * z ^ m) by funext z; ring,
      intervalIntegral.integral_const_mul]
  rw [show (fun z : ℝ ↦ (1 - z) ^ (a - 1) *
        (c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3 + c₄ * z ^ 4)) =
      fun z ↦ ((((1 - z) ^ (a - 1) * (c₀ * z ^ 0) + (1 - z) ^ (a - 1) * (c₁ * z ^ 1)) +
        (1 - z) ^ (a - 1) * (c₂ * z ^ 2)) + (1 - z) ^ (a - 1) * (c₃ * z ^ 3)) +
        (1 - z) ^ (a - 1) * (c₄ * z ^ 4) by funext z; ring,
    intervalIntegral.integral_add ((((hI 0 c₀).add (hI 1 c₁)).add (hI 2 c₂)).add (hI 3 c₃))
      (hI 4 c₄),
    intervalIntegral.integral_add (((hI 0 c₀).add (hI 1 c₁)).add (hI 2 c₂)) (hI 3 c₃),
    intervalIntegral.integral_add ((hI 0 c₀).add (hI 1 c₁)) (hI 2 c₂),
    intervalIntegral.integral_add (hI 0 c₀) (hI 1 c₁)]
  simp_rw [hpull]
  have h0 := integral_one_sub_rpow_mul_pow 0 ha; have h1 := integral_one_sub_rpow_mul_pow 1 ha
  have h2 := integral_one_sub_rpow_mul_pow 2 ha; have h3 := integral_one_sub_rpow_mul_pow 3 ha
  have h4 := integral_one_sub_rpow_mul_pow 4 ha
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, zero_add, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, show Nat.factorial 3 = 6 by rfl, show Nat.factorial 4 = 24 by rfl,
    div_one] at h0 h1 h2 h3 h4
  norm_num only at h2 h3 h4
  linear_combination c₀ * h0 + c₁ * h1 + c₂ * h2 + c₃ * h3 + c₄ * h4

private lemma one_add_rpow_neg_ge_tangent {γ t t₀ : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) (ht₀ : 0 ≤ t₀) :
    (1 + t₀) ^ (-γ) - γ * (1 + t₀) ^ (-γ - 1) * (t - t₀) ≤ (1 + t) ^ (-γ) := by
  let g : ℝ → ℝ := fun x ↦
    (1 + x) ^ (-γ) - ((1 + t₀) ^ (-γ) - γ * (1 + t₀) ^ (-γ - 1) * (x - t₀))
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (γ * ((1 + t₀) ^ (-γ - 1) - (1 + x) ^ (-γ - 1))) x := fun x hx ↦ by
    have h1x : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
    have hd1 : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ (-γ)) (-γ * (1 + x) ^ (-γ - 1)) x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (x := 1 + x) (p := -γ) (Or.inl h1x.ne')).comp x
          ((hasDerivAt_id' x).const_add 1)
    have hd2 : HasDerivAt (fun y : ℝ ↦ (1 + t₀) ^ (-γ) - γ * (1 + t₀) ^ (-γ - 1) * (y - t₀))
        (-(γ * (1 + t₀) ^ (-γ - 1))) x := by
      simpa using (((hasDerivAt_id' x).sub_const t₀).const_mul (γ * (1 + t₀) ^ (-γ - 1))).const_sub
        ((1 + t₀) ^ (-γ))
    exact (hd1.sub hd2).congr_deriv (by ring)
  have hr : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → (1 + v) ^ (-γ - 1) ≤ (1 + u) ^ (-γ - 1) :=
    fun hu huv ↦ by
      rw [show -γ - 1 = -(γ + 1) by ring, Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
  have hgt₀ : g t₀ = 0 := by simp [g]
  suffices h0 : 0 ≤ g t by dsimp only [g] at h0; linarith
  rcases le_total t₀ t with hle | hle
  · have hmono : MonotoneOn g (Set.Ici t₀) := monotoneOn_of_deriv_nonneg (convex_Ici t₀)
      (fun x hx ↦ (hderiv x (ht₀.trans hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦
        (hderiv x (ht₀.trans (interior_subset hx))).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hderiv x (ht₀.trans (interior_subset hx))).deriv]
        exact mul_nonneg hγ.le (sub_nonneg.mpr (hr ht₀ (interior_subset hx))))
    rw [← hgt₀]; exact hmono (show t₀ ∈ Set.Ici t₀ from le_rfl) hle hle
  · have hanti : AntitoneOn g (Set.Icc 0 t₀) := antitoneOn_of_deriv_nonpos (convex_Icc 0 t₀)
      (fun x hx ↦ (hderiv x hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        have hxI : x ∈ Set.Icc (0 : ℝ) t₀ := interior_subset hx
        rw [(hderiv x hxI.1).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos hγ.le (sub_nonpos.mpr (hr hxI.1 hxI.2)))
    rw [← hgt₀]; exact hanti ⟨ht, hle⟩ ⟨ht₀, le_rfl⟩ hle

/-- Convexity tangent-line lower bound on `(1 - α) ^ γ * hypergeomFactor α γ k`:
`(1 + (α / (1 - α)) / (k * γ + 1)) ^ (-γ) ≤ (1 - α) ^ γ * hypergeomFactor α γ k`. -/
theorem one_sub_rpow_mul_hypergeomFactor_ge_rpow {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ : 0 < γ) {k : ℕ} (hk : 1 ≤ k) :
    (1 + (α / (1 - α)) / ((k : ℝ) * γ + 1)) ^ (-γ) ≤
      (1 - α) ^ γ * hypergeomFactor α γ k := by
  let p : ℝ := α / (1 - α); let a : ℝ := (k : ℝ) * γ; let z₀ : ℝ := (a + 1)⁻¹
  have hp : 0 ≤ p := div_nonneg hα0 (sub_pos.mpr hα1).le
  have ha : 0 < a := mul_pos (Nat.cast_pos.mpr hk) hγ
  rw [one_sub_rpow_mul_hypergeomFactor_eq_integral hα0 hα1 hγ hk]
  let c₀ : ℝ := (1 + p * z₀) ^ (-γ); let c₁ : ℝ := γ * p * (1 + p * z₀) ^ (-γ - 1)
  have hcont_rhs : ContinuousOn (fun z : ℝ ↦ (1 + p * z) ^ (-γ)) (Set.Icc 0 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun z hz ↦ Or.inl (by linarith [mul_nonneg hp hz.1])
  have hmono : ∫ z in (0 : ℝ)..1, (1 - z) ^ (a - 1) *
        ((c₀ + c₁ * z₀) + (-c₁) * z + 0 * z ^ 2 + 0 * z ^ 3 + 0 * z ^ 4) ≤
      ∫ z in (0 : ℝ)..1, (1 - z) ^ (a - 1) * (1 + p * z) ^ (-γ) :=
    intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_one_sub_rpow_mul_cont ha (by fun_prop))
      (intervalIntegrable_one_sub_rpow_mul_cont ha hcont_rhs) fun z hz ↦
      mul_le_mul_of_nonneg_left (by
        have htan := one_add_rpow_neg_ge_tangent (t := p * z) (t₀ := p * z₀) hγ
          (mul_nonneg hp hz.1) (mul_nonneg hp (by positivity))
        dsimp only [c₀, c₁]; linarith) (Real.rpow_nonneg (sub_nonneg.mpr hz.2) _)
  have heval := integral_one_sub_rpow_poly ha (c₀ + c₁ * z₀) (-c₁) 0 0 0
  calc (1 + p / (a + 1)) ^ (-γ) = c₀ := by dsimp only [c₀, z₀]; rw [div_eq_mul_inv]
    _ = a * ∫ z in (0 : ℝ)..1, (1 - z) ^ (a - 1) *
          ((c₀ + c₁ * z₀) + -c₁ * z + 0 * z ^ 2 + 0 * z ^ 3 + 0 * z ^ 4) := by
        rw [heval]; dsimp only [z₀]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono ha.le

/-- Exponential lower bound `exp (-p / k) ≤ (1 - α) ^ γ * hypergeomFactor α γ k` for
`0 ≤ α < 1`, `0 < γ`, and `1 ≤ k`. -/
theorem exp_neg_div_le_one_sub_rpow_mul_hypergeomFactor {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ : 0 < γ) {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-(α / (1 - α)) / (k : ℝ)) ≤ (1 - α) ^ γ * hypergeomFactor α γ k := by
  let p : ℝ := α / (1 - α)
  have hp : 0 ≤ p := div_nonneg hα0 (sub_pos.mpr hα1).le
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkg : 0 < (k : ℝ) * γ + 1 := by positivity
  have hpos : 0 < 1 + p / ((k : ℝ) * γ + 1) := by positivity
  have hstep1 : Real.exp (-(p / (k : ℝ))) ≤ Real.exp (-(γ * (p / ((k : ℝ) * γ + 1)))) :=
    Real.exp_le_exp.mpr (neg_le_neg (by rw [← mul_div_assoc, div_le_div_iff₀ hkg hkpos]; nlinarith))
  have hstep2 : Real.exp (-(γ * (p / ((k : ℝ) * γ + 1)))) ≤
      (1 + p / ((k : ℝ) * γ + 1)) ^ (-γ) := by
    rw [Real.rpow_neg hpos.le, Real.exp_neg]
    refine inv_anti₀ (Real.rpow_pos_of_pos hpos γ) ?_
    calc (1 + p / ((k : ℝ) * γ + 1)) ^ γ
        ≤ (Real.exp (p / ((k : ℝ) * γ + 1))) ^ γ := Real.rpow_le_rpow hpos.le
          (by linarith [Real.add_one_le_exp (p / ((k : ℝ) * γ + 1))]) hγ.le
      _ = Real.exp (γ * (p / ((k : ℝ) * γ + 1))) := by rw [← Real.exp_mul]; ring_nf
  calc Real.exp (-p / (k : ℝ)) = Real.exp (-(p / (k : ℝ))) := by ring_nf
    _ ≤ (1 + p / ((k : ℝ) * γ + 1)) ^ (-γ) := hstep1.trans hstep2
    _ ≤ _ := one_sub_rpow_mul_hypergeomFactor_ge_rpow hα0 hα1 hγ hk

private lemma one_add_rpow_neg_le_quadratic {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) :
    (1 + t) ^ (-γ) ≤ 1 - γ * t + γ * (γ + 1) / 2 * t ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ 1 - γ * x + γ * (γ + 1) / 2 * x ^ 2 - (1 + x) ^ (-γ)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (γ * ((1 + x) ^ (-(γ + 1)) - (1 - (γ + 1) * x))) x := fun x hx ↦ by
    have h1x : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
    have ha : HasDerivAt (fun y : ℝ ↦ 1 - γ * y) (-γ) x := by
      simpa using ((hasDerivAt_id' x).const_mul γ).const_sub (1 : ℝ)
    have hb : HasDerivAt (fun y : ℝ ↦ γ * (γ + 1) / 2 * y ^ 2) (γ * (γ + 1) * x) x :=
      ((hasDerivAt_pow 2 x).const_mul (γ * (γ + 1) / 2)).congr_deriv (by simp; ring)
    have hd2 : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ (-γ)) (-γ * (1 + x) ^ (-γ - 1)) x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (x := 1 + x) (p := -γ) (Or.inl h1x.ne')).comp x
          ((hasDerivAt_id' x).const_add 1)
    refine ((ha.add hb).sub hd2).congr_deriv ?_; rw [show -γ - 1 = -(γ + 1) by ring]; ring
  have hmono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hderiv x (interior_subset hx)).deriv]
      have htan := one_add_rpow_neg_ge_tangent (γ := γ + 1) (t := x) (t₀ := 0) (by linarith)
        (interior_subset hx) le_rfl
      simp only [add_zero, Real.one_rpow, mul_one, sub_zero] at htan
      exact mul_nonneg hγ.le (sub_nonneg.mpr htan))
  have h0 : g 0 ≤ g t := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  simp only [g, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, Real.one_rpow, sub_self] at h0; linarith

/-- Quadratic upper bound on `(1 - α) ^ γ * hypergeomFactor α γ k` for all `0 ≤ α < 1`, `0 < γ`,
and `1 ≤ k`. -/
theorem one_sub_rpow_mul_hypergeomFactor_le_quadratic {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ : 0 < γ) {k : ℕ} (hk : 1 ≤ k) :
    (1 - α) ^ γ * hypergeomFactor α γ k ≤
      1 - γ * (α / (1 - α)) / ((k : ℝ) * γ + 1) +
        γ * (γ + 1) * (α / (1 - α)) ^ 2 / (((k : ℝ) * γ + 1) * ((k : ℝ) * γ + 2)) := by
  let p : ℝ := α / (1 - α); let a : ℝ := (k : ℝ) * γ
  have hp : 0 ≤ p := div_nonneg hα0 (sub_pos.mpr hα1).le
  have ha : 0 < a := mul_pos (Nat.cast_pos.mpr hk) hγ
  rw [one_sub_rpow_mul_hypergeomFactor_eq_integral hα0 hα1 hγ hk]
  have hcont_lhs : ContinuousOn (fun z : ℝ ↦ (1 + p * z) ^ (-γ)) (Set.Icc 0 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun z hz ↦ Or.inl (by linarith [mul_nonneg hp hz.1])
  have hmono : ∫ z in (0 : ℝ)..1, (1 - z) ^ (a - 1) * (1 + p * z) ^ (-γ) ≤
      ∫ z in (0 : ℝ)..1, (1 - z) ^ (a - 1) *
        (1 + (-γ * p) * z + (γ * (γ + 1) / 2 * p ^ 2) * z ^ 2 + 0 * z ^ 3 + 0 * z ^ 4) :=
    intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_one_sub_rpow_mul_cont ha hcont_lhs)
      (intervalIntegrable_one_sub_rpow_mul_cont ha (by fun_prop)) fun z hz ↦
      mul_le_mul_of_nonneg_left (by
        have hq := one_add_rpow_neg_le_quadratic hγ (mul_nonneg hp hz.1)
        linarith [show γ * (γ + 1) / 2 * (p * z) ^ 2 = γ * (γ + 1) / 2 * p ^ 2 * z ^ 2 by ring])
        (Real.rpow_nonneg (sub_nonneg.mpr hz.2) _)
  exact (mul_le_mul_of_nonneg_left hmono ha.le).trans_eq (by
    rw [integral_one_sub_rpow_poly ha 1 (-γ * p) (γ * (γ + 1) / 2 * p ^ 2) 0 0]; ring)

private lemma one_sub_rpow_mul_hypergeomFactor_le_one {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ : 0 < γ) (k : ℕ) : (1 - α) ^ γ * hypergeomFactor α γ k ≤ 1 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  exact (mul_le_mul_of_nonneg_left (hypergeomFactor_le_one_sub_rpow_neg hα0 hα1 hγ k)
    (Real.rpow_nonneg h1α.le γ)).trans_eq (by rw [← Real.rpow_add h1α, add_neg_cancel, rpow_zero])

private lemma log_u_add_p_div_nonneg {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ) (k : ℕ) :
    0 ≤ Real.log ((1 - α) ^ γ * hypergeomFactor α γ (k + 1)) + (α / (1 - α)) / ((k : ℝ) + 1) := by
  have hlog : -(α / (1 - α)) / ((k + 1 : ℕ) : ℝ) ≤
      Real.log ((1 - α) ^ γ * hypergeomFactor α γ (k + 1)) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
      (exp_neg_div_le_one_sub_rpow_mul_hypergeomFactor hα0 hα1 hγ (Nat.succ_le_succ k.zero_le)))
  push_cast at hlog; rw [neg_div] at hlog; linarith

end BetaIntegralAndBounds

/-! ### 2. Logarithmic Formula for Simon's Constant -/

section LogFormula

/-- Logarithmic series formula for Simon's constant in terms of `p = α / (1 - α)`:
`log (simonConstant α γ) = log γ + γ * (p + 1) * log (1 + p) + p * γ_EM -`
`∑' k, (log ((1 - α) ^ γ * hypergeomFactor α γ (k + 1)) + p / (k + 1))`. -/
theorem log_simonConstant_eq {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ) :
    Real.log (simonConstant α γ) =
      Real.log γ + γ * (α / (1 - α) + 1) * Real.log (1 + α / (1 - α)) +
        (α / (1 - α)) * Real.eulerMascheroniConstant -
        ∑' k : ℕ, (Real.log ((1 - α) ^ γ * hypergeomFactor α γ (k + 1)) +
          (α / (1 - α)) / ((k : ℝ) + 1)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hrpos : 0 < (1 - α) ^ (-γ / (1 - α)) := Real.rpow_pos_of_pos h1α _
  have hlog1α : Real.log (1 - α) = -Real.log (1 + α / (1 - α)) := by
    rw [← show (1 - α)⁻¹ = 1 + α / (1 - α) by field_simp [h1α.ne']; ring, Real.log_inv, neg_neg]
  rw [simonConstant_eq_div_asympProductConst hα0 hα1 hγ,
    Real.log_div (mul_pos hγ hrpos).ne' (asympProductConst_pos α γ).ne',
    Real.log_mul hγ.ne' hrpos.ne', Real.log_rpow h1α, asympProductConst_def, Real.log_exp, hlog1α]
  have h1 : (1 : ℝ) / (1 - α) = α / (1 - α) + 1 := by field_simp [h1α.ne']; ring
  linear_combination γ * Real.log (1 + α / (1 - α)) * h1

private lemma tendsto_div_one_sub_atTop : Tendsto (fun α : ℝ ↦ α / (1 - α)) (𝓝[<] 1) atTop := by
  have hsub : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using ((by fun_prop : Continuous fun α : ℝ ↦ 1 - α).tendsto 1).mono_left
        nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with α hα; exact sub_pos.mpr hα⟩
  simpa [div_eq_mul_inv] using Tendsto.pos_mul_atTop zero_lt_one
    (tendsto_id.mono_left nhdsWithin_le_nhds) (tendsto_inv_nhdsGT_zero.comp hsub)

private lemma eventually_Ioo_and_p_ge (M : ℝ) :
    ∀ᶠ α in 𝓝[<] (1 : ℝ), 0 ≤ α ∧ α < 1 ∧ M ≤ α / (1 - α) := by
  filter_upwards [(eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin, tendsto_div_one_sub_atTop.eventually (eventually_ge_atTop M)]
    with α hα0 hα1 hαp
  exact ⟨hα0.le, hα1, hαp⟩

private lemma harmonic_eq_sum_range (K : ℕ) :
    (harmonic K : ℝ) = ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [harmonic_succ, Rat.cast_add, ih, Finset.sum_range_succ]; push_cast; rw [one_div]

private lemma harmonic_sub_log_add_one_nonneg (K : ℕ) :
    0 ≤ (harmonic K : ℝ) - Real.log ((K : ℝ) + 1) := by
  simpa [Real.eulerMascheroniSeq] using Real.strictMono_eulerMascheroniSeq.monotone (Nat.zero_le K)

private lemma harmonic_sub_log_add_one_le_eulerMascheroni (K : ℕ) :
    (harmonic K : ℝ) - Real.log ((K : ℝ) + 1) ≤ Real.eulerMascheroniConstant := by
  simpa [Real.eulerMascheroniSeq] using (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant K).le

private lemma sum_head_split {α γ : ℝ} (K : ℕ) :
    ∑ k ∈ Finset.range K,
        (Real.log ((1 - α) ^ γ * hypergeomFactor α γ (k + 1)) + (α / (1 - α)) / ((k : ℝ) + 1)) =
      (α / (1 - α)) * (harmonic K : ℝ) -
        ∑ k ∈ Finset.range K, (-Real.log ((1 - α) ^ γ * hypergeomFactor α γ (k + 1))) := by
  rw [Finset.sum_add_distrib, harmonic_eq_sum_range, Finset.mul_sum, Finset.sum_neg_distrib]
  simp_rw [mul_one_div]; ring

end LogFormula

/-! ### 3. Subcritical Case `0 < γ < 1` (`c(α, γ) → 0`) -/

section Subcritical

private lemma sum_log_range_ge (K : ℕ) (hK : 1 ≤ K) :
    (K : ℝ) * Real.log (K : ℝ) - (K : ℝ) ≤ ∑ k ∈ Finset.range K, Real.log ((k : ℝ) + 1) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hfac_pos : (0 : ℝ) < (K.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
  have hexp : (K : ℝ) ^ K / (K.factorial : ℝ) ≤ Real.exp (K : ℝ) :=
    (Finset.single_le_sum (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self K))).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg K) (K + 1))
  have hlog_fac : Real.log (K.factorial : ℝ) = ∑ k ∈ Finset.range K, Real.log ((k : ℝ) + 1) := by
    clear * -
    induction K with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
        (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne', Finset.sum_range_succ, ih]; push_cast; ring
  have hlog : Real.log ((K : ℝ) ^ K / (K.factorial : ℝ)) ≤ (K : ℝ) :=
    (Real.log_le_log (div_pos (pow_pos hKpos K) hfac_pos) hexp).trans_eq (Real.log_exp _)
  rw [Real.log_div (pow_pos hKpos K).ne' hfac_pos.ne', Real.log_pow, hlog_fac] at hlog; linarith

private lemma log_simonConstant_le_of_lt_one {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hp2 : 2 ≤ α / (1 - α)) :
    Real.log (simonConstant α γ) ≤
      (γ - 1) * (α / (1 - α)) * Real.log (α / (1 - α)) +
        (Real.eulerMascheroniConstant + γ * (Real.log ((γ + 1) / γ) + 1)) * (α / (1 - α)) +
        γ * Real.log (α / (1 - α)) + (Real.log γ + 3 * γ) := by
  let p : ℝ := α / (1 - α); have hp_pos : 0 < p := by dsimp [p]; linarith
  let K : ℕ := ⌊p⌋₊
  have hK_le : (K : ℝ) ≤ p := Nat.floor_le hp_pos.le
  have hp_lt_K1 : p < (K : ℝ) + 1 := Nat.lt_floor_add_one p
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have : (K : ℝ) = 0 := by simp [h0]
    dsimp [p] at hp_lt_K1; linarith
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have htsum_ge : ∑ k ∈ Finset.range K,
        (Real.log ((1 - α) ^ γ * hypergeomFactor α γ (k + 1)) + p / ((k : ℝ) + 1)) ≤
      ∑' k : ℕ, (Real.log ((1 - α) ^ γ * hypergeomFactor α γ (k + 1)) + p / ((k : ℝ) + 1)) :=
    (summable_log_one_sub_rpow_mul_hypergeomFactor_add_div hα0 hα1 hγ0).sum_le_tsum
      (Finset.range K) fun k _ ↦ log_u_add_p_div_nonneg hα0 hα1 hγ0 k
  have hneg_log_le : ∑ k ∈ Finset.range K,
        (-Real.log ((1 - α) ^ γ * hypergeomFactor α γ (k + 1))) ≤
      γ * (K : ℝ) * Real.log ((γ + 1) / γ) + γ * (K : ℝ) * Real.log p -
        γ * ∑ k ∈ Finset.range K, Real.log ((k : ℝ) + 1) := by
    have hsum_eq : ∑ k ∈ Finset.range K,
          (γ * Real.log ((γ + 1) / γ) + γ * Real.log p - γ * Real.log ((k : ℝ) + 1)) =
        γ * (K : ℝ) * Real.log ((γ + 1) / γ) + γ * (K : ℝ) * Real.log p -
          γ * ∑ k ∈ Finset.range K, Real.log ((k : ℝ) + 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]; ring
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans_eq hsum_eq
    have hk_le_K : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1_pos : 0 < 1 + p / (((k + 1 : ℕ) : ℝ) * γ + 1) := by positivity
    have hlog_ge : -γ * Real.log (1 + p / (((k + 1 : ℕ) : ℝ) * γ + 1)) ≤
        Real.log ((1 - α) ^ γ * hypergeomFactor α γ (k + 1)) := by
      rw [← Real.log_rpow h1_pos]
      exact Real.log_le_log (Real.rpow_pos_of_pos h1_pos _)
        (one_sub_rpow_mul_hypergeomFactor_ge_rpow hα0 hα1 hγ0 (Nat.succ_le_succ k.zero_le))
    have harg_le : 1 + p / (((k + 1 : ℕ) : ℝ) * γ + 1) ≤ ((γ + 1) / γ) * p / ((k : ℝ) + 1) := by
      have hs1 : 1 + p / (((k + 1 : ℕ) : ℝ) * γ + 1) ≤ 1 + p / (((k : ℝ) + 1) * γ) := by
        push_cast; gcongr; linarith
      have hs2 : 1 + p / (((k : ℝ) + 1) * γ) = (((k : ℝ) + 1) * γ + p) / (((k : ℝ) + 1) * γ) := by
        field_simp [(mul_pos hk1_pos hγ0).ne']
      refine hs1.trans (hs2.le.trans ?_)
      rw [div_le_div_iff₀ (mul_pos hk1_pos hγ0) hk1_pos,
        show (((γ + 1) / γ) * p) * (((k : ℝ) + 1) * γ) = (γ + 1) * p * ((k : ℝ) + 1) by
          field_simp [hγ0.ne'] ]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hk1_pos.le
    have hlog_arg : Real.log (1 + p / (((k + 1 : ℕ) : ℝ) * γ + 1)) ≤
        Real.log ((γ + 1) / γ) + Real.log p - Real.log ((k : ℝ) + 1) :=
      (Real.log_le_log h1_pos harg_le).trans_eq (by
        rw [Real.log_div (by positivity) hk1_pos.ne', Real.log_mul (by positivity) hp_pos.ne'])
    linarith [mul_le_mul_of_nonneg_left hlog_arg hγ0.le]
  have hfac := sum_log_range_ge K hK1
  have hKlog_diff : (K : ℝ) * Real.log p - (K : ℝ) * Real.log (K : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hp_pos hK_pos)
    rw [Real.log_div hp_pos.ne' hK_pos.ne'] at h
    have hmul := mul_le_mul_of_nonneg_left h hK_pos.le
    rw [show (K : ℝ) * (p / (K : ℝ) - 1) = p - (K : ℝ) by field_simp [hK_pos.ne'] ] at hmul
    linarith
  have hlog_ge_0 : 0 ≤ Real.log ((γ + 1) / γ) :=
    Real.log_nonneg ((one_le_div hγ0).mpr (by linarith))
  have hhead_neg : ∑ k ∈ Finset.range K, (-Real.log ((1 - α) ^ γ * hypergeomFactor α γ (k + 1))) ≤
      γ * (Real.log ((γ + 1) / γ) + 1) * p + γ := by
    have : 0 ≤ γ * (Real.log ((γ + 1) / γ) + 1) := by positivity
    nlinarith
  have hharm_ge : Real.log p ≤ (harmonic K : ℝ) := by
    linarith [harmonic_sub_log_add_one_nonneg K, Real.log_le_log hp_pos hp_lt_K1.le]
  have hlog1p : Real.log (1 + p) ≤ Real.log p + 1 / p := by
    rw [show 1 + p = p * (1 + 1 / p) by field_simp [hp_pos.ne']; ring,
      Real.log_mul hp_pos.ne' (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / p by positivity)]
  have hmain_p : γ * (p + 1) * Real.log (1 + p) ≤
      γ * p * Real.log p + γ * Real.log p + 2 * γ := by
    have hinv_le : (p + 1) * (1 / p) ≤ 2 := by
      rw [show (p + 1) * (1 / p) = 1 + 1 / p by field_simp [hp_pos.ne'] ]
      linarith [(div_le_one hp_pos).mpr (by dsimp [p]; linarith : 1 ≤ p)]
    nlinarith [mul_le_mul_of_nonneg_left hlog1p (show 0 ≤ γ * (p + 1) by positivity)]
  have hlog_eq := log_simonConstant_eq hα0 hα1 hγ0
  have hhead_split := sum_head_split (α := α) (γ := γ) K
  dsimp only [p] at htsum_ge hhead_neg hharm_ge hmain_p ⊢; nlinarith

/-- For `0 < γ < 1`, Simon's constant `simonConstant α γ` tends to `0` as `α → 1⁻`. -/
theorem tendsto_simonConstant_of_lt_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (fun α : ℝ ↦ simonConstant α γ) (𝓝[<] 1) (𝓝 0) := by
  have hlog_atBot : Tendsto (fun α : ℝ ↦ Real.log (simonConstant α γ)) (𝓝[<] 1) atBot := by
    let C₁ : ℝ := Real.eulerMascheroniConstant + γ * (Real.log ((γ + 1) / γ) + 1)
    let C₂ : ℝ := Real.log γ + 3 * γ
    let f : ℝ → ℝ := fun p ↦ (γ - 1) * p * Real.log p + C₁ * p + γ * Real.log p + C₂
    have hf_atBot : Tendsto f atTop atBot := by
      have hpos : Tendsto (fun p : ℝ ↦ (1 - γ) * Real.log p - (C₁ + γ)) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-(C₁ + γ))
          (Tendsto.const_mul_atTop (by linarith) Real.tendsto_log_atTop)
      have hprod : Tendsto (fun p : ℝ ↦ p * ((1 - γ) * Real.log p - (C₁ + γ)) - C₂) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-C₂) (Tendsto.atTop_mul_atTop₀ tendsto_id hpos)
      refine tendsto_atBot_mono' atTop ?_ (tendsto_neg_atTop_atBot.comp hprod)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
      have hlogp : Real.log p ≤ p := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < p)]
      dsimp only [f, Function.comp_def]; nlinarith
    refine tendsto_atBot_mono' (𝓝[<] 1) ?_ (hf_atBot.comp tendsto_div_one_sub_atTop)
    filter_upwards [eventually_Ioo_and_p_ge 2] with α ⟨hα0, hα1, hp2⟩
    exact log_simonConstant_le_of_lt_one hα0 hα1 hγ0 hp2
  refine (Real.tendsto_exp_atBot.comp hlog_atBot).congr' ?_
  filter_upwards [eventually_Ioo_and_p_ge 0] with α ⟨hα0, hα1, _⟩
  exact Real.exp_log (simonConstant_pos hα0 hα1 hγ0)

end Subcritical

/-! ### 4. Supercritical Case `1 < γ` (`c(α, γ) → +∞`) -/

section Supercritical

private lemma hasSum_of_telescope {f g : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j)
    (hdiff : ∀ j, f j = g j - g (j + 1)) (hlim : Tendsto g atTop (𝓝 0)) : HasSum f (g 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg hf]
  have hsum : ∀ n : ℕ, ∑ j ∈ Finset.range n, f j = g 0 - g n := fun n ↦ by
    simp_rw [hdiff]; exact Finset.sum_range_sub' g n
  simp_rw [hsum]; simpa using tendsto_const_nhds.sub hlim

private lemma tendsto_add_nat_atTop (c : ℝ) : Tendsto (fun n : ℕ ↦ c + (n : ℝ)) atTop atTop :=
  tendsto_atTop_add_const_left atTop c tendsto_natCast_atTop_atTop

private lemma hasSum_inv_mul_succ (M : ℝ) (hM : 0 < M) :
    HasSum (fun j : ℕ ↦ (1 : ℝ) / ((M + j) * (M + j + 1))) (1 / M) := by
  simpa using hasSum_of_telescope (g := fun j : ℕ ↦ (1 : ℝ) / (M + j)) (fun j ↦ by positivity)
    (fun j ↦ by
      push_cast; field_simp [(show (0 : ℝ) < M + j by positivity).ne',
        (show (0 : ℝ) < M + j + 1 by positivity).ne']; ring)
    (tendsto_const_nhds.div_atTop (tendsto_add_nat_atTop M))

private lemma log_simonConstant_ge_of_one_lt {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ : 1 < γ) (hp1 : 1 ≤ α / (1 - α)) :
    (γ - 1) * (α / (1 - α)) * Real.log (1 + α / (1 - α)) -
        (Real.log 2 + 2) * (α / (1 - α)) + (Real.log γ - 1) ≤
      Real.log (simonConstant α γ) := by
  let p : ℝ := α / (1 - α); have hγ0 : 0 < γ := by linarith
  have hp_pos : 0 < p := by dsimp [p]; linarith
  let K : ℕ := ⌈p⌉₊
  have hp_le_K : p ≤ (K : ℝ) := Nat.le_ceil p
  have hK_lt : (K : ℝ) < p + 1 := Nat.ceil_lt_add_one hp_pos.le
  have hK_pos : (0 : ℝ) < K := by linarith
  let a : ℕ → ℝ := fun k ↦
    Real.log ((1 - α) ^ γ * hypergeomFactor α γ (k + 1)) + p / ((k : ℝ) + 1)
  have ha_sum : Summable a := summable_log_one_sub_rpow_mul_hypergeomFactor_add_div hα0 hα1 hγ0
  have hsplit : ∑' k : ℕ, a k = (∑ k ∈ Finset.range K, a k) + ∑' j : ℕ, a (j + K) :=
    (ha_sum.sum_add_tsum_nat_add K).symm
  have hhead : ∑ k ∈ Finset.range K, a k ≤ p * (harmonic K : ℝ) := by
    rw [harmonic_eq_sum_range, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hlog_le : Real.log ((1 - α) ^ γ * hypergeomFactor α γ (k + 1)) ≤ 0 :=
      Real.log_nonpos (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hα1) γ)
        (hypergeomFactor_pos hα0 hα1 hγ0 (k + 1))).le
        (one_sub_rpow_mul_hypergeomFactor_le_one hα0 hα1 hγ0 (k + 1))
    dsimp only [a]; rw [mul_one_div]; linarith
  have htail_pt : ∀ j : ℕ, a (j + K) ≤
      (p + 2 * p ^ 2) * ((1 : ℝ) / (((K : ℝ) + j) * ((K : ℝ) + j + 1))) := by
    intro j; let n : ℕ := j + K + 1; have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_u := Real.log_le_sub_one_of_pos (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hα1) γ)
      (hypergeomFactor_pos hα0 hα1 hγ0 n))
    have hquad := one_sub_rpow_mul_hypergeomFactor_le_quadratic hα0 hα1 hγ0
      (k := n) (show 1 ≤ n by omega)
    have h1 : p / (n : ℝ) - γ * p / ((n : ℝ) * γ + 1) ≤ p / ((n : ℝ) * (n : ℝ)) := by
      rw [show p / (n : ℝ) - γ * p / ((n : ℝ) * γ + 1) = p / ((n : ℝ) * ((n : ℝ) * γ + 1)) by
        field_simp [hn_pos.ne', (show (n : ℝ) * γ + 1 ≠ 0 by positivity)]; ring]
      exact div_le_div_of_nonneg_left hp_pos.le (by positivity) (by nlinarith)
    have h2 : γ * (γ + 1) * p ^ 2 / (((n : ℝ) * γ + 1) * ((n : ℝ) * γ + 2)) ≤
        2 * p ^ 2 / ((n : ℝ) * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hA : γ * (γ + 1) ≤ 2 * γ ^ 2 := by nlinarith
      have hB : γ ^ 2 * ((n : ℝ) * (n : ℝ)) ≤ ((n : ℝ) * γ + 1) * ((n : ℝ) * γ + 2) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hA (show 0 ≤ p ^ 2 * ((n : ℝ) * (n : ℝ)) by positivity),
        mul_le_mul_of_nonneg_left hB (show 0 ≤ 2 * p ^ 2 by positivity)]
    have h3 : (1 : ℝ) / ((n : ℝ) * (n : ℝ)) ≤ 1 / (((K : ℝ) + j) * ((K : ℝ) + j + 1)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [show (n : ℝ) = (K : ℝ) + j + 1 by simp only [n]; push_cast; ring]; nlinarith
    have ha_eq : a (j + K) = Real.log ((1 - α) ^ γ * hypergeomFactor α γ n) + p / (n : ℝ) := by
      simp only [a, n]; push_cast; ring_nf
    rw [ha_eq]
    have hlin : Real.log ((1 - α) ^ γ * hypergeomFactor α γ n) + p / (n : ℝ) ≤
        (p + 2 * p ^ 2) * (1 / ((n : ℝ) * (n : ℝ))) := by
      dsimp only [p] at h1 h2 ⊢; linarith [show p / ((n : ℝ) * (n : ℝ)) +
        2 * p ^ 2 / ((n : ℝ) * (n : ℝ)) = (p + 2 * p ^ 2) * (1 / ((n : ℝ) * (n : ℝ))) by ring]
    exact hlin.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have htail_sum : ∑' j : ℕ, a (j + K) ≤ 1 + 2 * p := by
    have hdom := (hasSum_inv_mul_succ (K : ℝ) hK_pos).mul_left (p + 2 * p ^ 2)
    have hle := Summable.tsum_le_tsum htail_pt (ha_sum.comp_injective (add_left_injective K))
      hdom.summable
    rw [hdom.tsum_eq] at hle
    exact hle.trans (by rw [mul_one_div, div_le_iff₀ hK_pos]; nlinarith)
  have hharm := harmonic_sub_log_add_one_le_eulerMascheroni K
  have hlogK1 : Real.log ((K : ℝ) + 1) ≤ Real.log 2 + Real.log (1 + p) := by
    rw [← Real.log_mul two_ne_zero (by positivity)]
    exact Real.log_le_log (by positivity) (by dsimp [p] at hp1 ⊢; linarith)
  have hlog_eq := log_simonConstant_eq hα0 hα1 hγ0
  have hlog1p_nn : 0 ≤ Real.log (1 + p) := Real.log_nonneg (by linarith)
  dsimp only [a, p] at hsplit hhead htail_sum ⊢; nlinarith

/-- For `1 < γ`, Simon's constant `simonConstant α γ` diverges to `+∞` as `α → 1⁻`. -/
theorem tendsto_simonConstant_of_one_lt {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun α : ℝ ↦ simonConstant α γ) (𝓝[<] 1) atTop := by
  have hlog_atTop : Tendsto (fun α : ℝ ↦ Real.log (simonConstant α γ)) (𝓝[<] 1) atTop := by
    let f : ℝ → ℝ := fun p ↦
      (γ - 1) * p * Real.log (1 + p) - (Real.log 2 + 2) * p + (Real.log γ - 1)
    have hf_atTop : Tendsto f atTop atTop := by
      have hlog1p : Tendsto (fun p : ℝ ↦ Real.log (1 + p)) atTop atTop :=
        Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
      have h1 : Tendsto (fun p : ℝ ↦ (γ - 1) * Real.log (1 + p) - (Real.log 2 + 2)) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-(Real.log 2 + 2))
          (Tendsto.const_mul_atTop (by linarith) hlog1p)
      have h2 : Tendsto (fun p : ℝ ↦ p * ((γ - 1) * Real.log (1 + p) - (Real.log 2 + 2)) +
          (Real.log γ - 1)) atTop atTop :=
        tendsto_atTop_add_const_right atTop (Real.log γ - 1)
          (Tendsto.atTop_mul_atTop₀ tendsto_id h1)
      exact h2.congr fun p ↦ by dsimp only [f]; ring
    refine tendsto_atTop_mono' (𝓝[<] 1) ?_ (hf_atTop.comp tendsto_div_one_sub_atTop)
    filter_upwards [eventually_Ioo_and_p_ge 1] with α ⟨hα0, hα1, hp1⟩
    exact log_simonConstant_ge_of_one_lt hα0 hα1 hγ hp1
  refine (Real.tendsto_exp_atTop.comp hlog_atTop).congr' ?_
  filter_upwards [eventually_Ioo_and_p_ge 0] with α ⟨hα0, hα1, _⟩
  exact Real.exp_log (simonConstant_pos hα0 hα1 (by linarith))

end Supercritical

/-! ### 5. Critical Case `γ = 1` (`c(α, 1) → +∞`) and Combined `1 ≤ γ` -/

section CriticalCase

private lemma log_le_sub_one_sub_half_sq {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    Real.log u ≤ (u - 1) - (1 - u) ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ (x - 1) - (1 - x) ^ 2 / 2 - Real.log x
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (-(1 - x) ^ 2 / x) x := fun x hx ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id' x).sub_const 1
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
    have hd2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 2 / 2) (-(1 - x)) x :=
      (((hasDerivAt_pow 2 (1 - x)).comp x hsub).div_const 2).congr_deriv (by simp; ring)
    exact ((hd1.sub hd2).sub (Real.hasDerivAt_log hx.1.ne')).congr_deriv
      (by field_simp [hx.1.ne']; ring)
  have hanti : AntitoneOn g (Set.Ioc 0 1) := antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
    (ContinuousOn.sub (by fun_prop) (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt hx.1))
    (fun x hx ↦ (hderiv x (by rwa [interior_Ioc] at hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [interior_Ioc] at hx; rw [(hderiv x hx).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hx.1.le)
  have h0 : g 1 ≤ g u := hanti ⟨hu0, hu1⟩ ⟨zero_lt_one, le_rfl⟩ hu1
  simp only [g, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.log_one] at h0; linarith

private lemma hasSum_inv_prod_three (M : ℝ) (hM : 0 < M) :
    HasSum (fun j : ℕ ↦ (1 : ℝ) / ((M + j) * (M + j + 1) * (M + j + 2)))
      (1 / (2 * M * (M + 1))) := by
  simpa using hasSum_of_telescope (g := fun j : ℕ ↦ (1 : ℝ) / (2 * (M + j) * (M + j + 1)))
    (fun j ↦ by positivity)
    (fun j ↦ by
      push_cast; field_simp [(show (0 : ℝ) < M + j by positivity).ne',
        (show (0 : ℝ) < M + j + 1 by positivity).ne',
        (show (0 : ℝ) < M + j + 2 by positivity).ne']; ring)
    (tendsto_const_nhds.div_atTop (Tendsto.atTop_mul_atTop₀
      (Tendsto.const_mul_atTop two_pos (tendsto_add_nat_atTop M))
      (tendsto_atTop_add_const_right atTop 1 (tendsto_add_nat_atTop M))))

private lemma hasSum_inv_prod_four (M : ℝ) (hM : 0 < M) :
    HasSum (fun j : ℕ ↦ (1 : ℝ) / ((M + j) * (M + j + 1) * (M + j + 2) * (M + j + 3)))
      (1 / (3 * M * (M + 1) * (M + 2))) := by
  simpa using hasSum_of_telescope
    (g := fun j : ℕ ↦ (1 : ℝ) / (3 * (M + j) * (M + j + 1) * (M + j + 2))) (fun j ↦ by positivity)
    (fun j ↦ by
      push_cast; field_simp [(show (0 : ℝ) < M + j by positivity).ne',
        (show (0 : ℝ) < M + j + 1 by positivity).ne',
        (show (0 : ℝ) < M + j + 2 by positivity).ne',
        (show (0 : ℝ) < M + j + 3 by positivity).ne']; ring)
    (tendsto_const_nhds.div_atTop (Tendsto.atTop_mul_atTop₀ (Tendsto.atTop_mul_atTop₀
      (Tendsto.const_mul_atTop three_pos (tendsto_add_nat_atTop M))
      (tendsto_atTop_add_const_right atTop 1 (tendsto_add_nat_atTop M)))
      (tendsto_atTop_add_const_right atTop 2 (tendsto_add_nat_atTop M))))

private lemma u_one_le_deg4 {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    (1 - α) ^ (1 : ℝ) * hypergeomFactor α 1 n ≤
      1 - (α / (1 - α)) / ((n : ℝ) + 1) +
        2 * (α / (1 - α)) ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) -
        6 * (α / (1 - α)) ^ 3 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) +
        24 * (α / (1 - α)) ^ 4 /
          (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4)) := by
  let p : ℝ := α / (1 - α); have hp : 0 ≤ p := div_nonneg hα0 (sub_pos.mpr hα1).le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [one_sub_rpow_mul_hypergeomFactor_eq_integral hα0 hα1 zero_lt_one hn]; simp only [mul_one]
  have hcont_lhs : ContinuousOn (fun z : ℝ ↦ (1 + p * z) ^ (-(1 : ℝ))) (Set.Icc 0 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun z hz ↦ Or.inl (by linarith [mul_nonneg hp hz.1])
  have hmono : ∫ z in (0 : ℝ)..1, (1 - z) ^ ((n : ℝ) - 1) * (1 + p * z) ^ (-(1 : ℝ)) ≤
      ∫ z in (0 : ℝ)..1, (1 - z) ^ ((n : ℝ) - 1) *
        (1 + (-p) * z + p ^ 2 * z ^ 2 + (-p ^ 3) * z ^ 3 + p ^ 4 * z ^ 4) :=
    intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_one_sub_rpow_mul_cont hn_pos hcont_lhs)
      (intervalIntegrable_one_sub_rpow_mul_cont hn_pos (by fun_prop)) fun z hz ↦
      mul_le_mul_of_nonneg_left (by
        have ht : 0 ≤ p * z := mul_nonneg hp hz.1
        rw [Real.rpow_neg_one, inv_le_iff_one_le_mul₀' (by linarith),
          show (1 + p * z) * (1 + (-p) * z + p ^ 2 * z ^ 2 + (-p ^ 3) * z ^ 3 + p ^ 4 * z ^ 4) =
            1 + (p * z) ^ 5 by ring]
        linarith [pow_nonneg ht 5]) (Real.rpow_nonneg (sub_nonneg.mpr hz.2) _)
  exact (mul_le_mul_of_nonneg_left hmono hn_pos.le).trans_eq (by
    rw [integral_one_sub_rpow_poly hn_pos 1 (-p) (p ^ 2) (-p ^ 3) (p ^ 4)]; ring)

private lemma tail_term_bound {p n m u : ℝ} (hp : 0 < p) (hn : 0 < n) (hnm : n + 1 = m)
    (hm : 6 * p < m) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (h2 : u ≤ 1 - p / m + 2 * p ^ 2 / (m * (m + 1)))
    (h4 : u ≤ 1 - p / m + 2 * p ^ 2 / (m * (m + 1)) -
        6 * p ^ 3 / (m * (m + 1) * (m + 2)) +
        24 * p ^ 4 / (m * (m + 1) * (m + 2) * (m + 3))) :
    Real.log u + p / n ≤
      p * (1 / (n * (n + 1))) + (3 / 2 * p ^ 2) * (1 / (m * (m + 1))) +
        ((-4 + 2 / (3 * p)) * p ^ 3) * (1 / (m * (m + 1) * (m + 2))) +
        (24 * p ^ 4) * (1 / (m * (m + 1) * (m + 2) * (m + 3))) := by
  have hm_pos : 0 < m := by linarith
  have hlog := log_le_sub_one_sub_half_sq hu0 hu1
  have hv_pos : 0 ≤ p / m - 2 * p ^ 2 / (m * (m + 1)) := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) hm_pos]
    nlinarith [mul_le_mul_of_nonneg_left (show 2 * p ≤ m + 1 by linarith) (mul_pos hp hm_pos).le]
  have hv_sq : (p / m) ^ 2 - 4 * p ^ 3 / (m ^ 2 * (m + 1)) ≤ (1 - u) ^ 2 := by
    have hsq := pow_le_pow_left₀ hv_pos (by linarith : p / m - 2 * p ^ 2 / (m * (m + 1)) ≤ 1 - u) 2
    have hexp : (p / m - 2 * p ^ 2 / (m * (m + 1))) ^ 2 =
        (p / m) ^ 2 - 4 * p ^ 3 / (m ^ 2 * (m + 1)) + (2 * p ^ 2 / (m * (m + 1))) ^ 2 := by
      field_simp [hm_pos.ne', (show m + 1 ≠ 0 by positivity)]; ring
    linarith [sq_nonneg (2 * p ^ 2 / (m * (m + 1)))]
  have hterm1 : p / n - p / m = p * (1 / (n * (n + 1))) := by
    rw [← hnm]; field_simp [hn.ne', (show n + 1 ≠ 0 by positivity)]; ring
  have hterm2 : 2 * p ^ 2 / (m * (m + 1)) - (p / m) ^ 2 / 2 ≤
      (3 / 2 * p ^ 2) * (1 / (m * (m + 1))) := by
    have h1 : 1 / (m * (m + 1)) ≤ 1 / m ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    rw [show 2 * p ^ 2 / (m * (m + 1)) - (p / m) ^ 2 / 2 =
        2 * p ^ 2 * (1 / (m * (m + 1))) - p ^ 2 / 2 * (1 / m ^ 2) by
      field_simp [hm_pos.ne', (show m + 1 ≠ 0 by positivity)] ]
    nlinarith [sq_nonneg p]
  have hterm3 : -(6 * p ^ 3 / (m * (m + 1) * (m + 2))) + 2 * p ^ 3 / (m ^ 2 * (m + 1)) ≤
      ((-4 + 2 / (3 * p)) * p ^ 3) * (1 / (m * (m + 1) * (m + 2))) := by
    rw [show -(6 * p ^ 3 / (m * (m + 1) * (m + 2))) + 2 * p ^ 3 / (m ^ 2 * (m + 1)) =
        ((-4 + 4 / m) * p ^ 3) * (1 / (m * (m + 1) * (m + 2))) by
      field_simp [hm_pos.ne', (show m + 1 ≠ 0 by positivity), (show m + 2 ≠ 0 by positivity)]; ring]
    have h4m : 4 / m ≤ 2 / (3 * p) := by rw [div_le_div_iff₀ hm_pos (by positivity)]; linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hp.le 3)) (by positivity)
  have hhalf : (p / m) ^ 2 / 2 - 2 * p ^ 3 / (m ^ 2 * (m + 1)) ≤ (1 - u) ^ 2 / 2 := by
    linarith [show ((p / m) ^ 2 - 4 * p ^ 3 / (m ^ 2 * (m + 1))) / 2 =
      (p / m) ^ 2 / 2 - 2 * p ^ 3 / (m ^ 2 * (m + 1)) by ring]
  have hdiv4 : 24 * p ^ 4 / (m * (m + 1) * (m + 2) * (m + 3)) =
      24 * p ^ 4 * (1 / (m * (m + 1) * (m + 2) * (m + 3))) := by ring
  linarith

private lemma tail_bound_gamma_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hp32 : 32 ≤ α / (1 - α)) :
    ∑' j : ℕ, (Real.log ((1 - α) ^ (1 : ℝ) *
          hypergeomFactor α 1 (j + (⌊6 * (α / (1 - α))⌋₊ - 1) + 1)) +
        (α / (1 - α)) / (((j + (⌊6 * (α / (1 - α))⌋₊ - 1) : ℕ) : ℝ) + 1)) ≤
      (50 / 216 : ℝ) * (α / (1 - α)) + 3 := by
  let p : ℝ := α / (1 - α); have hp : 32 ≤ p := hp32; have hp_pos : 0 < p := by linarith
  let K : ℕ := ⌊6 * p⌋₊ - 1; let M : ℝ := (K : ℝ) + 2
  have hK1_eq : K + 1 = ⌊6 * p⌋₊ := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have := Nat.lt_floor_add_one (6 * p); rw [h0] at this; simp at this; linarith)
  have hK1_le : (K : ℝ) + 1 ≤ 6 * p := by
    have := Nat.floor_le (show 0 ≤ 6 * p by linarith); rw [← hK1_eq] at this; exact_mod_cast this
  have hM_gt : 6 * p < M := by
    have := Nat.lt_floor_add_one (6 * p); rw [← hK1_eq] at this; push_cast at this; dsimp [M]
    linarith
  have hM_le : M ≤ 6 * p + 1 := by dsimp [M]; linarith
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hM_pos : 0 < M := by linarith
  let a : ℕ → ℝ := fun j ↦
    Real.log ((1 - α) ^ (1 : ℝ) * hypergeomFactor α 1 (j + K + 1)) + p / (((j + K : ℕ) : ℝ) + 1)
  have ha_sum : Summable a :=
    (summable_log_one_sub_rpow_mul_hypergeomFactor_add_div hα0 hα1 zero_lt_one).comp_injective
      (add_left_injective K)
  let b : ℕ → ℝ := fun j ↦
    p * (1 / (((K : ℝ) + 1 + j) * ((K : ℝ) + 1 + j + 1))) +
    (3 / 2 * p ^ 2) * (1 / ((M + j) * (M + j + 1))) +
    ((-4 + 2 / (3 * p)) * p ^ 3) * (1 / ((M + j) * (M + j + 1) * (M + j + 2))) +
    (24 * p ^ 4) * (1 / ((M + j) * (M + j + 1) * (M + j + 2) * (M + j + 3)))
  have hb_hasSum : HasSum b
      (p * (1 / ((K : ℝ) + 1)) + (3 / 2 * p ^ 2) * (1 / M) +
        ((-4 + 2 / (3 * p)) * p ^ 3) * (1 / (2 * M * (M + 1))) +
        (24 * p ^ 4) * (1 / (3 * M * (M + 1) * (M + 2)))) :=
    ((((hasSum_inv_mul_succ ((K : ℝ) + 1) hK1_pos).mul_left p).add
      ((hasSum_inv_mul_succ M hM_pos).mul_left (3 / 2 * p ^ 2))).add
      ((hasSum_inv_prod_three M hM_pos).mul_left ((-4 + 2 / (3 * p)) * p ^ 3))).add
      ((hasSum_inv_prod_four M hM_pos).mul_left (24 * p ^ 4))
  have hpt : ∀ j : ℕ, a j ≤ b j := fun j ↦ by
    let n : ℕ := j + K + 1; let m : ℝ := M + j
    have hn_eq : (n : ℝ) = (K : ℝ) + 1 + j := by simp only [n]; push_cast; ring
    have hn1_eq : (n : ℝ) + 1 = m := by simp only [m, M, hn_eq]; ring
    have hdeg2 := one_sub_rpow_mul_hypergeomFactor_le_quadratic hα0 hα1 zero_lt_one
      (k := n) (show 1 ≤ n by omega)
    simp only [mul_one, one_mul, show (1 : ℝ) + 1 = 2 by norm_num] at hdeg2
    have hdeg4 := u_one_le_deg4 hα0 hα1 (n := n) (show 1 ≤ n by omega)
    have hbd := tail_term_bound hp_pos (by positivity : (0 : ℝ) < n) hn1_eq
      (by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) j])
      (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hα1) 1)
        (hypergeomFactor_pos hα0 hα1 zero_lt_one n))
      (one_sub_rpow_mul_hypergeomFactor_le_one hα0 hα1 zero_lt_one n)
      (by rwa [show (n : ℝ) + 1 = m from hn1_eq, show (n : ℝ) + 2 = m + 1 by linarith] at hdeg2)
      (by rwa [show (n : ℝ) + 1 = m from hn1_eq, show (n : ℝ) + 2 = m + 1 by linarith,
          show (n : ℝ) + 3 = m + 2 by linarith, show (n : ℝ) + 4 = m + 3 by linarith] at hdeg4)
    have ha_eq : a j = Real.log ((1 - α) ^ (1 : ℝ) * hypergeomFactor α 1 n) + p / (n : ℝ) := by
      simp only [a, n]; push_cast; ring_nf
    rw [ha_eq]; dsimp only [b]; rwa [← hn_eq]
  have htsum_le := Summable.tsum_le_tsum hpt ha_sum hb_hasSum.summable
  rw [hb_hasSum.tsum_eq] at htsum_le
  have hT0 : p * (1 / ((K : ℝ) + 1)) ≤ 1 := by rw [mul_one_div, div_le_one hK1_pos]; linarith
  have hT1 : (3 / 2 * p ^ 2) * (1 / M) ≤ (54 / 216 : ℝ) * p := by
    rw [mul_one_div, div_le_iff₀ hM_pos]; nlinarith
  have hT2a : (-4 * p ^ 3) * (1 / (2 * M * (M + 1))) ≤ -(12 / 216 : ℝ) * p + 1 := by
    have h1 : (12 / 216 : ℝ) * p - 1 ≤ 2 * p ^ 3 / (M * (M + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left (show M * (M + 1) ≤ (6 * p + 1) * (6 * p + 2) by nlinarith)
        (by linarith)).trans (by nlinarith)
    have hrew : (-4 * p ^ 3) * (1 / (2 * M * (M + 1))) = -(2 * p ^ 3 / (M * (M + 1))) := by
      field_simp [hM_pos.ne', (show M + 1 ≠ 0 by positivity)]; ring
    linarith
  have hT2b : (2 / (3 * p) * p ^ 3) * (1 / (2 * M * (M + 1))) ≤ 1 := by
    rw [show (2 / (3 * p) * p ^ 3) * (1 / (2 * M * (M + 1))) = p ^ 2 / (3 * M * (M + 1)) by
      field_simp [hp_pos.ne', hM_pos.ne', (show M + 1 ≠ 0 by positivity)],
      div_le_one (by positivity)]; nlinarith
  have hT3 : (24 * p ^ 4) * (1 / (3 * M * (M + 1) * (M + 2))) ≤ (8 / 216 : ℝ) * p := by
    rw [show (24 * p ^ 4) * (1 / (3 * M * (M + 1) * (M + 2))) =
        8 * p ^ 4 / (M * (M + 1) * (M + 2)) by
      field_simp [hM_pos.ne', (show M + 1 ≠ 0 by positivity), (show M + 2 ≠ 0 by positivity)]; ring,
      div_le_iff₀ (by positivity)]
    have hM3 : (6 * p) ^ 3 ≤ M * (M + 1) * (M + 2) :=
      (pow_le_pow_left₀ (by positivity) hM_gt.le 3).trans (by nlinarith)
    linarith [mul_le_mul_of_nonneg_left hM3 (show 0 ≤ (8 / 216 : ℝ) * p by positivity),
      show (8 / 216 : ℝ) * p * (6 * p) ^ 3 = 8 * p ^ 4 by ring]
  have hT2 : ((-4 + 2 / (3 * p)) * p ^ 3) * (1 / (2 * M * (M + 1))) ≤ -(12 / 216 : ℝ) * p + 2 := by
    linarith [show ((-4 + 2 / (3 * p)) * p ^ 3) * (1 / (2 * M * (M + 1))) =
      (-4 * p ^ 3) * (1 / (2 * M * (M + 1))) +
        (2 / (3 * p) * p ^ 3) * (1 / (2 * M * (M + 1))) by ring]
  exact htsum_le.trans (by linarith)

/-- Kernel-reducible positive-denominator rational arithmetic for verified finite bin bounds. -/
private structure RatP where
  num : ℤ
  den : ℕ
  den_pos : 0 < den

private noncomputable def RatP.toReal (r : RatP) : ℝ := (r.num : ℝ) / (r.den : ℝ)

private def RatP.mkNorm (n : ℤ) (d : ℕ) (hd : 0 < d) : RatP :=
  let g := Nat.gcd n.natAbs d
  ⟨n / (g : ℤ), d / g, Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_right _ hd)⟩

private lemma RatP.toReal_mkNorm (n : ℤ) (d : ℕ) (hd : 0 < d) :
    (RatP.mkNorm n d hd).toReal = (n : ℝ) / (d : ℝ) := by
  dsimp only [RatP.mkNorm, RatP.toReal]; let g := Nat.gcd n.natAbs d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hd_eq : (d : ℝ) = ((d / g : ℕ) : ℝ) * (g : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
  have hn_eq : (n : ℝ) = ((n / (g : ℤ) : ℤ) : ℝ) * (g : ℝ) := by
    exact_mod_cast (Int.ediv_mul_cancel (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))).symm
  rw [hn_eq, hd_eq, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hg_pos.ne')]

private def RatP.ofNat (n : ℕ) : RatP := ⟨n, 1, Nat.one_pos⟩
private def RatP.add (a b : RatP) : RatP :=
  RatP.mkNorm (a.num * b.den + b.num * a.den) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)
private def RatP.sub (a b : RatP) : RatP :=
  RatP.mkNorm (a.num * b.den - b.num * a.den) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)
private def RatP.mul (a b : RatP) : RatP :=
  RatP.mkNorm (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)
private def RatP.divNat (a : RatP) (n : ℕ) (hn : 0 < n) : RatP :=
  RatP.mkNorm a.num (a.den * n) (Nat.mul_pos a.den_pos hn)
private def RatP.invPos (a : RatP) : RatP :=
  if h : 0 < a.num then ⟨a.den, a.num.toNat, Int.lt_toNat.mpr h⟩ else ⟨0, 1, Nat.one_pos⟩
private def RatP.leBool (a b : RatP) : Bool := decide (a.num * b.den ≤ b.num * a.den)
private def RatP.pow (a : RatP) : ℕ → RatP
  | 0 => RatP.ofNat 1
  | n + 1 => (a.pow n).mul a

private lemma RatP.toReal_ofNat (n : ℕ) : (RatP.ofNat n).toReal = (n : ℝ) := by
  simp [RatP.ofNat, RatP.toReal]
private lemma RatP.toReal_add (a b : RatP) : (a.add b).toReal = a.toReal + b.toReal := by
  rw [RatP.add, RatP.toReal_mkNorm]; dsimp [RatP.toReal]; push_cast
  field_simp [Nat.cast_ne_zero.mpr a.den_pos.ne', Nat.cast_ne_zero.mpr b.den_pos.ne']
private lemma RatP.toReal_sub (a b : RatP) : (a.sub b).toReal = a.toReal - b.toReal := by
  rw [RatP.sub, RatP.toReal_mkNorm]; dsimp [RatP.toReal]; push_cast
  field_simp [Nat.cast_ne_zero.mpr a.den_pos.ne', Nat.cast_ne_zero.mpr b.den_pos.ne']
private lemma RatP.toReal_mul (a b : RatP) : (a.mul b).toReal = a.toReal * b.toReal := by
  rw [RatP.mul, RatP.toReal_mkNorm]; dsimp [RatP.toReal]; push_cast; ring
private lemma RatP.toReal_divNat (a : RatP) (n : ℕ) (hn : 0 < n) :
    (a.divNat n hn).toReal = a.toReal / (n : ℝ) := by
  rw [RatP.divNat, RatP.toReal_mkNorm]; dsimp [RatP.toReal]; push_cast; ring
private lemma RatP.toReal_invPos {a : RatP} (ha : 0 < a.toReal) : a.invPos.toReal = a.toReal⁻¹ := by
  have hnum : 0 < a.num := by
    exact_mod_cast (div_pos_iff_of_pos_right (Nat.cast_pos.mpr a.den_pos)).mp ha
  rw [RatP.invPos, dite_eq_left_of_eq_true (eq_true hnum)]
  dsimp only [RatP.toReal]; rw [inv_div]; congr 1; exact_mod_cast Int.toNat_of_nonneg hnum.le
private lemma RatP.toReal_pow (a : RatP) (n : ℕ) : (a.pow n).toReal = a.toReal ^ n := by
  induction n with
  | zero => simp [RatP.pow, RatP.toReal_ofNat]
  | succ n ih => rw [RatP.pow, RatP.toReal_mul, ih, pow_succ]
private lemma RatP.toReal_le_of_leBool {a b : RatP} (h : a.leBool b = true) :
    a.toReal ≤ b.toReal := by
  simp only [RatP.leBool, decide_eq_true_eq] at h; dsimp only [RatP.toReal]
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr a.den_pos) (Nat.cast_pos.mpr b.den_pos)]; exact_mod_cast h

private def hingeKnots : List (RatP × RatP) :=
  [(⟨1, 10, by decide⟩, ⟨2, 11, by decide⟩), (⟨1, 4, by decide⟩, ⟨32, 165, by decide⟩),
   (⟨1, 2, by decide⟩, ⟨1, 5, by decide⟩), (⟨1, 1, by decide⟩, ⟨1, 6, by decide⟩),
   (⟨2, 1, by decide⟩, ⟨1, 10, by decide⟩), (⟨4, 1, by decide⟩, ⟨2, 45, by decide⟩),
   (⟨8, 1, by decide⟩, ⟨4, 255, by decide⟩), (⟨16, 1, by decide⟩, ⟨8, 1683, by decide⟩),
   (⟨32, 1, by decide⟩, ⟨1, 561, by decide⟩)]

private lemma hingeKnots_props :
    ∀ aw ∈ hingeKnots, 0 < aw.1.toReal ∧ aw.1.toReal ≤ 32 ∧ 0 ≤ aw.2.toReal := by
  intro aw haw; simp only [hingeKnots, List.mem_cons, List.not_mem_nil, or_false] at haw
  rcases haw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by dsimp [RatP.toReal]; norm_num, by dsimp [RatP.toReal]; norm_num,
      by dsimp [RatP.toReal]; norm_num⟩

private lemma inv_one_add_le_hinge {t : ℝ} (ht : 0 ≤ t) :
    (1 + t)⁻¹ ≤ (1 / 33 : ℝ) +
      (hingeKnots.map fun aw ↦ aw.2.toReal * max 0 (aw.1.toReal - t)).sum := by
  rw [inv_le_iff_one_le_mul₀' (by linarith)]
  simp only [hingeKnots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    RatP.toReal]
  norm_num only
  by_cases h1 : t ≤ 1 / 10; · (repeat rw [max_eq_right (by linarith)]); nlinarith
  by_cases h2 : t ≤ 1 / 4
  · (repeat first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]); nlinarith
  by_cases h3 : t ≤ 1 / 2
  · (repeat first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]); nlinarith
  by_cases h4 : t ≤ 1
  · (repeat first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]); nlinarith
  by_cases h5 : t ≤ 2
  · (repeat first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]); nlinarith
  by_cases h6 : t ≤ 4
  · (repeat first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]); nlinarith
  by_cases h7 : t ≤ 8
  · (repeat first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]); nlinarith
  by_cases h8 : t ≤ 16
  · (repeat first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]); nlinarith
  by_cases h9 : t ≤ 32
  · (repeat first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]); nlinarith
  · (repeat rw [max_eq_left (by linarith)]); nlinarith

private lemma integral_hinge_le {a p : ℝ} (ha : 0 < a) (hap : a ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * ∫ z in (0 : ℝ)..1, (1 - z) ^ ((n : ℝ) - 1) * max 0 (a - p * z) ≤
      a - (1 - Real.exp (-a * (((n : ℝ) + 1) / p))) / (((n : ℝ) + 1) / p) := by
  have hp : 0 < p := lt_of_lt_of_le ha hap; let r : ℝ := a / p
  have hr0 : 0 ≤ r := div_nonneg ha.le hp.le; have hr1 : r ≤ 1 := (div_le_one hp).mpr hap
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  simp_rw [show ∀ z : ℝ, (1 - z) ^ (((m + 1 : ℕ) : ℝ) - 1) = (1 - z) ^ m from fun z ↦ by
    push_cast; rw [add_sub_cancel_right, Real.rpow_natCast] ]
  have hcont : Continuous (fun z : ℝ ↦ (1 - z) ^ m * max 0 (a - p * z)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 r) (hcont.intervalIntegrable r 1)]
  have hzero : ∫ z in r..1, (1 - z) ^ m * max 0 (a - p * z) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun z hz ↦ by
      rw [Set.uIcc_of_le hr1] at hz
      simp [max_eq_left (by linarith [(div_le_iff₀ hp).mp hz.1] : a - p * z ≤ 0)] ]
    simp
  have hleft : ∫ z in (0 : ℝ)..r, (1 - z) ^ m * max 0 (a - p * z) =
      ∫ z in (0 : ℝ)..r, (1 - z) ^ m * (a - p * z) :=
    intervalIntegral.integral_congr fun z hz ↦ by
      rw [Set.uIcc_of_le hr0] at hz
      rw [max_eq_right (by linarith [(le_div_iff₀ hp).mp hz.2] : 0 ≤ a - p * z)]
  rw [hzero, add_zero, hleft]
  let F : ℝ → ℝ := fun z ↦
    -(1 - z) ^ (m + 1) * (a - p * z) + (p / ((m : ℝ) + 2)) * (1 - z) ^ (m + 2)
  have hderivF : ∀ z ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt F (((m + 1 : ℕ) : ℝ) * ((1 - z) ^ m * (a - p * z))) z := fun z _ ↦ by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub (1 : ℝ)
    have hd1 : HasDerivAt (fun x : ℝ ↦ -(1 - x) ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * (1 - z) ^ m) z := by
      simpa [neg_one_mul] using (((hasDerivAt_pow (m + 1) (1 - z)).comp z hsub).const_mul
        (-1)).congr_deriv (by simp only [Nat.add_sub_cancel]; push_cast; ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ a - p * x) (-p) z := by
      simpa using ((hasDerivAt_id' z).const_mul p).const_sub a
    have hd3 : HasDerivAt (fun x : ℝ ↦ (p / ((m : ℝ) + 2)) * (1 - x) ^ (m + 2))
        (-p * (1 - z) ^ (m + 1)) z :=
      (((hasDerivAt_pow (m + 2) (1 - z)).comp z hsub).const_mul (p / ((m : ℝ) + 2))).congr_deriv
        (by push_cast; field_simp [(show (m : ℝ) + 2 ≠ 0 by positivity)])
    exact ((hd1.mul hd2).add hd3).congr_deriv (by ring)
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hderivF
    ((by fun_prop : Continuous _).intervalIntegrable 0 r)]
  have har : a - p * r = 0 := by dsimp [r]; field_simp [hp.ne']; ring
  rw [show F r - F 0 = a - (p / ((m : ℝ) + 2)) * (1 - (1 - r) ^ (m + 2)) by
    dsimp only [F]; rw [har]; ring]
  have hexp_pow : (1 - r) ^ (m + 2) ≤ Real.exp (-a * ((((m + 1 : ℕ) : ℝ) + 1) / p)) := by
    calc (1 - r) ^ (m + 2) ≤ (Real.exp (-r)) ^ (m + 2) :=
          pow_le_pow_left₀ (sub_nonneg.mpr hr1) (by linarith [Real.add_one_le_exp (-r)]) (m + 2)
      _ = Real.exp (((m + 2 : ℕ) : ℝ) * (-r)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-a * ((((m + 1 : ℕ) : ℝ) + 1) / p)) := by congr 1; dsimp [r]; push_cast; ring
  rw [show p / ((m : ℝ) + 2) = ((((m + 1 : ℕ) : ℝ) + 1) / p)⁻¹ by
      push_cast; field_simp [hp.ne', (show (m : ℝ) + 2 ≠ 0 by positivity)]; ring,
    ← one_div, one_div_mul_eq_div]; gcongr

private noncomputable def hingeB (x : ℝ) : ℝ :=
  (1 / 33 : ℝ) + (hingeKnots.map fun aw ↦
    aw.2.toReal * (aw.1.toReal - (1 - Real.exp (-aw.1.toReal * x)) / x)).sum

private lemma u_one_le_hingeB {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hp32 : 32 ≤ α / (1 - α)) {n : ℕ} (hn : 1 ≤ n) :
    (1 - α) ^ (1 : ℝ) * hypergeomFactor α 1 n ≤ hingeB (((n : ℝ) + 1) / (α / (1 - α))) := by
  let p : ℝ := α / (1 - α); have hp : 32 ≤ p := hp32
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [one_sub_rpow_mul_hypergeomFactor_eq_integral hα0 hα1 zero_lt_one hn]; simp only [mul_one]
  let g : ℝ → ℝ := fun z ↦
    (1 / 33 : ℝ) + (hingeKnots.map fun aw ↦ aw.2.toReal * max 0 (aw.1.toReal - p * z)).sum
  have hcont_lhs : ContinuousOn (fun z : ℝ ↦ (1 + p * z) ^ (-(1 : ℝ))) (Set.Icc 0 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun z hz ↦
      Or.inl (by linarith [mul_nonneg (by linarith : 0 ≤ p) hz.1])
  have hcont_list : ∀ L : List (RatP × RatP), ContinuousOn (fun z : ℝ ↦
      (L.map fun aw ↦ aw.2.toReal * max 0 (aw.1.toReal - p * z)).sum) (Set.Icc 0 1) := fun L ↦ by
    induction L with
    | nil => simp only [List.map_nil, List.sum_nil]; exact continuousOn_const
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]; exact ContinuousOn.add (by fun_prop) ih
  have hmono : ∫ z in (0 : ℝ)..1, (1 - z) ^ ((n : ℝ) - 1) * (1 + p * z) ^ (-(1 : ℝ)) ≤
      ∫ z in (0 : ℝ)..1, (1 - z) ^ ((n : ℝ) - 1) * g z :=
    intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_one_sub_rpow_mul_cont hn_pos hcont_lhs)
      (intervalIntegrable_one_sub_rpow_mul_cont hn_pos (continuousOn_const.add (hcont_list _)))
      fun z hz ↦ mul_le_mul_of_nonneg_left (by
        rw [Real.rpow_neg_one]; exact inv_one_add_le_hinge (mul_nonneg (by linarith) hz.1))
        (Real.rpow_nonneg (sub_nonneg.mpr hz.2) _)
  have hlist_int : ∀ L : List (RatP × RatP),
      (∀ aw ∈ L, 0 < aw.1.toReal ∧ aw.1.toReal ≤ p ∧ 0 ≤ aw.2.toReal) →
      (n : ℝ) * ∫ z in (0 : ℝ)..1, (1 - z) ^ ((n : ℝ) - 1) *
          (L.map fun aw ↦ aw.2.toReal * max 0 (aw.1.toReal - p * z)).sum ≤
        (L.map fun aw ↦ aw.2.toReal * (aw.1.toReal -
          (1 - Real.exp (-aw.1.toReal * (((n : ℝ) + 1) / p))) / (((n : ℝ) + 1) / p))).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons aw tl ih =>
      obtain ⟨ha0, hap, hw0⟩ := hL aw List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [intervalIntegral.integral_add
        (intervalIntegrable_one_sub_rpow_mul_cont hn_pos (by fun_prop))
        (intervalIntegrable_one_sub_rpow_mul_cont hn_pos (hcont_list tl)), mul_add]
      refine add_le_add ?_ (ih fun x hx ↦ hL x (List.mem_cons_of_mem aw hx))
      rw [show (fun z : ℝ ↦ (1 - z) ^ ((n : ℝ) - 1) * (aw.2.toReal * max 0 (aw.1.toReal - p * z))) =
          fun z ↦ aw.2.toReal * ((1 - z) ^ ((n : ℝ) - 1) * max 0 (aw.1.toReal - p * z)) by
          funext z; ring,
        intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (n : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (integral_hinge_le ha0 hap hn) hw0
  have h0 : (n : ℝ) * ∫ z in (0 : ℝ)..1, (1 - z) ^ ((n : ℝ) - 1) = 1 := by
    simpa using integral_one_sub_rpow_mul_pow 0 hn_pos
  have hconst_int : (n : ℝ) * ∫ z in (0 : ℝ)..1, (1 - z) ^ ((n : ℝ) - 1) * (1 / 33 : ℝ) =
      (1 / 33 : ℝ) := by
    rw [show (fun z : ℝ ↦ (1 - z) ^ ((n : ℝ) - 1) * (1 / 33 : ℝ)) =
        fun z ↦ (1 / 33 : ℝ) * (1 - z) ^ ((n : ℝ) - 1) by funext z; ring,
      intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (n : ℝ), mul_assoc, h0, mul_one]
  calc (n : ℝ) * ∫ z in (0 : ℝ)..1, (1 - z) ^ ((n : ℝ) - 1) * (1 + p * z) ^ (-(1 : ℝ))
      ≤ (n : ℝ) * ∫ z in (0 : ℝ)..1, (1 - z) ^ ((n : ℝ) - 1) * g z :=
        mul_le_mul_of_nonneg_left hmono hn_pos.le
    _ = (1 / 33 : ℝ) + (n : ℝ) * ∫ z in (0 : ℝ)..1, (1 - z) ^ ((n : ℝ) - 1) *
          (hingeKnots.map fun aw ↦ aw.2.toReal * max 0 (aw.1.toReal - p * z)).sum := by
        rw [show (fun z : ℝ ↦ (1 - z) ^ ((n : ℝ) - 1) * g z) = fun z ↦
            (1 - z) ^ ((n : ℝ) - 1) * (1 / 33 : ℝ) + (1 - z) ^ ((n : ℝ) - 1) *
              (hingeKnots.map fun aw ↦ aw.2.toReal * max 0 (aw.1.toReal - p * z)).sum by
            funext z; dsimp only [g]; ring,
          intervalIntegral.integral_add
            (intervalIntegrable_one_sub_rpow_mul_cont hn_pos continuousOn_const)
            (intervalIntegrable_one_sub_rpow_mul_cont hn_pos (hcont_list _)), mul_add, hconst_int]
    _ ≤ hingeB (((n : ℝ) + 1) / p) := add_le_add_right
        (hlist_int hingeKnots fun aw h ↦ let ⟨h1, h2, h3⟩ := hingeKnots_props aw h
          ⟨h1, h2.trans hp, h3⟩) _

private lemma monotoneOn_hinge_term (a : ℝ) :
    MonotoneOn (fun x : ℝ ↦ a - (1 - Real.exp (-a * x)) / x) (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun x ↦ a - (1 - Real.exp (-a * x)) / x
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt f ((1 - (a * x + 1) * Real.exp (-a * x)) / x ^ 2) x := fun x hx ↦ by
    have hxpos : 0 < x := hx
    have hm : HasDerivAt (fun y : ℝ ↦ -a * y) (-a) x := by
      simpa using (hasDerivAt_id' x).const_mul (-a)
    have hnum : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-a * y)) (a * Real.exp (-a * x)) x :=
      ((Real.hasDerivAt_exp (-a * x)).comp x hm |>.const_sub 1).congr_deriv (by ring)
    exact ((hnum.div (hasDerivAt_id' x) hxpos.ne').const_sub a).congr_deriv
      (by field_simp [hxpos.ne']; ring)
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hderiv x (interior_subset hx)).deriv]; refine div_nonneg ?_ (sq_nonneg x)
      have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a * x))
        (Real.exp_pos (-a * x)).le
      rw [← Real.exp_add, show a * x + -a * x = 0 by ring, Real.exp_zero] at hmul; linarith)

private lemma monotoneOn_hingeB : MonotoneOn hingeB (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only [hingeB]; refine add_le_add_right ?_ (1 / 33 : ℝ)
  have hstep : ∀ L : List (RatP × RatP), (∀ aw ∈ L, 0 ≤ aw.2.toReal) →
      (L.map fun aw ↦ aw.2.toReal * (aw.1.toReal - (1 - Real.exp (-aw.1.toReal * x)) / x)).sum ≤
      (L.map fun aw ↦ aw.2.toReal * (aw.1.toReal - (1 - Real.exp (-aw.1.toReal * y)) / y)).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons aw tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (mul_le_mul_of_nonneg_left (monotoneOn_hinge_term aw.1.toReal hx hy hxy)
        (hL aw List.mem_cons_self)) (ih fun z hz ↦ hL z (List.mem_cons_of_mem aw hz))
  exact hstep hingeKnots fun aw haw ↦ (hingeKnots_props aw haw).2.2

private noncomputable def altExpSum : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, y => altExpSum k y + (-1 : ℝ) ^ (k + 1) * y ^ (k + 1) / ((k + 1).factorial : ℝ)

private lemma hasDerivAt_altExpSum (k : ℕ) (y : ℝ) :
    HasDerivAt (altExpSum (k + 1)) (-altExpSum k y) y := by
  induction k with
  | zero =>
    simpa [altExpSum] using (((hasDerivAt_id' y).const_mul (-1 : ℝ)).div_const 1).const_add 1
  | succ k ih =>
    have ht : HasDerivAt (fun x : ℝ ↦ (-1 : ℝ) ^ (k + 2) * x ^ (k + 2) / ((k + 2).factorial : ℝ))
        (-((-1 : ℝ) ^ (k + 1) * y ^ (k + 1) / ((k + 1).factorial : ℝ))) y := by
      refine (((hasDerivAt_pow (k + 2) y).const_mul ((-1 : ℝ) ^ (k + 2))).div_const
        ((k + 2).factorial : ℝ)).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hfac : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast; field_simp [hfac, (show ((k : ℝ) + 2) ≠ 0 by positivity)]; ring
    exact (ih.add ht).congr_deriv (by simp [altExpSum]; ring)

private lemma altExpSum_bound (k : ℕ) :
    ∀ {y : ℝ}, 0 ≤ y → 0 ≤ (-1 : ℝ) ^ k * (altExpSum k y - Real.exp (-y)) := by
  induction k with
  | zero =>
    intro y hy; simp only [pow_zero, one_mul, altExpSum, sub_nonneg]
    exact Real.exp_le_one_iff.mpr (by linarith)
  | succ k ih =>
    intro y hy
    let f : ℝ → ℝ := fun x ↦ (-1 : ℝ) ^ (k + 1) * (altExpSum (k + 1) x - Real.exp (-x))
    have hd : ∀ x : ℝ, HasDerivAt f ((-1 : ℝ) ^ k * (altExpSum k x - Real.exp (-x))) x := fun x ↦ by
      have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      refine (((hasDerivAt_altExpSum k x).sub he).const_mul ((-1 : ℝ) ^ (k + 1))).congr_deriv ?_
      rw [pow_succ]; ring
    have hmono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [(hd x).deriv]; exact ih (interior_subset hx))
    have hf0 : f 0 = 0 := by
      have h0 : ∀ m : ℕ, altExpSum m 0 = 1 := fun m ↦ by
        induction m with | zero => rfl | succ m ihm => simp [altExpSum, ihm]
      simp [f, h0]
    rw [← hf0]; exact hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hy hy

private lemma expNegLb5_le_exp_neg {y : ℝ} (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 ≤ Real.exp (-y) := by
  have h := altExpSum_bound 5 hy; simp only [altExpSum, Nat.factorial] at h; norm_num at h; linarith

private def taylorExp8P (u : RatP) : RatP :=
  (((((((RatP.ofNat 1).add u).add ((u.pow 2).divNat 2 (by decide))).add
    ((u.pow 3).divNat 6 (by decide))).add ((u.pow 4).divNat 24 (by decide))).add
    ((u.pow 5).divNat 120 (by decide))).add ((u.pow 6).divNat 720 (by decide))).add
    (((u.pow 7).divNat 5040 (by decide)).add ((u.pow 8).divNat 40320 (by decide)))

private lemma taylorExp8P_toReal (u : RatP) :
    (taylorExp8P u).toReal =
      1 + u.toReal + u.toReal ^ 2 / 2 + u.toReal ^ 3 / 6 + u.toReal ^ 4 / 24 +
        u.toReal ^ 5 / 120 + u.toReal ^ 6 / 720 + u.toReal ^ 7 / 5040 + u.toReal ^ 8 / 40320 := by
  simp only [taylorExp8P, RatP.toReal_add, RatP.toReal_divNat, RatP.toReal_pow, RatP.toReal_ofNat,
    Nat.cast_one, Nat.cast_ofNat]; ring

private lemma taylorExp8P_le_exp {u : RatP} (hu : 0 ≤ u.toReal) :
    (taylorExp8P u).toReal ≤ Real.exp u.toReal := by
  have hsum := Real.sum_le_exp_of_nonneg hu 9
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
  rw [taylorExp8P_toReal]; norm_num [Nat.factorial] at hsum; linarith

private def expNegLb5P (y : RatP) : RatP :=
  (((((RatP.ofNat 1).sub y).add ((y.pow 2).divNat 2 (by decide))).sub
    ((y.pow 3).divNat 6 (by decide))).add ((y.pow 4).divNat 24 (by decide))).sub
    ((y.pow 5).divNat 120 (by decide))

private lemma expNegLb5P_toReal (y : RatP) :
    (expNegLb5P y).toReal =
      1 - y.toReal + y.toReal ^ 2 / 2 - y.toReal ^ 3 / 6 +
        y.toReal ^ 4 / 24 - y.toReal ^ 5 / 120 := by
  simp only [expNegLb5P, RatP.toReal_add, RatP.toReal_sub, RatP.toReal_divNat, RatP.toReal_pow,
    RatP.toReal_ofNat, Nat.cast_one, Nat.cast_ofNat]

private def hingeStepP (x : RatP) (aw : RatP × RatP) : RatP :=
  aw.2.mul (aw.1.sub (((RatP.ofNat 1).sub (taylorExp8P (aw.1.mul x)).invPos).mul x.invPos))

private def hingeBP (x : RatP) : RatP :=
  hingeKnots.foldl (fun acc aw ↦ acc.add (hingeStepP x aw)) ⟨1, 33, by decide⟩

private lemma hingeB_le_hingeBP {x : RatP} (hx : 0 < x.toReal) :
    hingeB x.toReal ≤ (hingeBP x).toReal := by
  have hfold : ∀ (L : List (RatP × RatP)) (acc : RatP),
      (∀ aw ∈ L, 0 ≤ aw.1.toReal ∧ 0 ≤ aw.2.toReal) →
      acc.toReal + (L.map fun aw ↦
        aw.2.toReal * (aw.1.toReal - (1 - Real.exp (-aw.1.toReal * x.toReal)) / x.toReal)).sum ≤
      (L.foldl (fun a aw ↦ a.add (hingeStepP x aw)) acc).toReal := by
    intro L
    induction L with
    | nil => intro acc _; simp
    | cons aw tl ih =>
      intro acc hL; obtain ⟨ha, hw⟩ := hL aw List.mem_cons_self
      have hstep : aw.2.toReal *
            (aw.1.toReal - (1 - Real.exp (-aw.1.toReal * x.toReal)) / x.toReal) ≤
          (hingeStepP x aw).toReal := by
        have hu : 0 ≤ (aw.1.mul x).toReal := by rw [RatP.toReal_mul]; exact mul_nonneg ha hx.le
        have htpos : 0 < (taylorExp8P (aw.1.mul x)).toReal := by rw [taylorExp8P_toReal]; positivity
        dsimp only [hingeStepP]
        rw [RatP.toReal_mul, RatP.toReal_sub, RatP.toReal_mul, RatP.toReal_sub,
          RatP.toReal_invPos htpos, RatP.toReal_invPos hx, RatP.toReal_ofNat, Nat.cast_one,
          ← div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ hw
        have hexp : Real.exp (-aw.1.toReal * x.toReal) ≤ (taylorExp8P (aw.1.mul x)).toReal⁻¹ := by
          rw [show -aw.1.toReal * x.toReal = -(aw.1.mul x).toReal by rw [RatP.toReal_mul]; ring,
            Real.exp_neg]
          exact inv_anti₀ htpos (taylorExp8P_le_exp hu)
        gcongr
      have htl := ih (acc.add (hingeStepP x aw)) fun z hz ↦ hL z (List.mem_cons_of_mem aw hz)
      rw [RatP.toReal_add] at htl; simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      linarith
  have h := hfold hingeKnots ⟨1, 33, by decide⟩ fun aw haw ↦
    let ⟨h1, _, h3⟩ := hingeKnots_props aw haw; ⟨h1.le, h3⟩
  dsimp only [hingeB, hingeBP]
  rwa [show (1 / 33 : ℝ) = (⟨1, 33, by decide⟩ : RatP).toReal by dsimp [RatP.toReal]; norm_num]

private def binQ : List ℕ :=
  [841, 733, 627, 538, 467, 410, 364, 327, 295, 268, 244, 224,
   206, 191, 177, 164, 153, 143, 134, 126, 118, 111, 105, 99,
   93, 89, 84, 80, 76, 72, 69, 65, 62, 60, 57, 55,
   52, 50, 48, 46, 44, 43, 41, 39, 38, 37, 35, 34]

private def binXP (i : ℕ) : RatP := ⟨((i ^ 2 : ℕ) : ℤ), 384, by decide⟩
private def binQValP (i : ℕ) : RatP := ⟨(binQ.getD i 0 : ℤ), 1024, by decide⟩

private lemma binQ_check :
    (List.range 48).all (fun i ↦
      (RatP.ofNat 0).leBool (expNegLb5P (binQValP i)) &&
      (hingeBP (binXP (i + 1))).leBool ((expNegLb5P (binQValP i)).pow 4)) = true := by decide

private lemma binQ_sum_check :
    200686 ≤ ((List.range 48).map fun i ↦ binQ.getD i 0 * (2 * i + 1)).sum := by decide

private lemma hingeB_bin_le_exp_neg (i : ℕ) (hi : i < 48) :
    hingeB (((((i + 1) ^ 2 : ℕ) : ℝ)) / 384) ≤ Real.exp (-((binQ.getD i 0 : ℝ) / 256)) := by
  have hall := List.all_eq_true.mp binQ_check i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at hall
  have hnn : (0 : ℝ) ≤ (expNegLb5P (binQValP i)).toReal := by
    simpa [RatP.toReal_ofNat] using RatP.toReal_le_of_leBool hall.1
  have hle : (hingeBP (binXP (i + 1))).toReal ≤ ((expNegLb5P (binQValP i)).toReal) ^ 4 := by
    simpa [RatP.toReal_pow] using RatP.toReal_le_of_leBool hall.2
  have hB := hingeB_le_hingeBP (show 0 < (binXP (i + 1)).toReal by
    dsimp [binXP, RatP.toReal]; positivity)
  have hexp1 : (expNegLb5P (binQValP i)).toReal ≤ Real.exp (-(binQValP i).toReal) := by
    rw [expNegLb5P_toReal]
    exact expNegLb5_le_exp_neg (by dsimp [binQValP, RatP.toReal]; positivity)
  have hexp4 : ((expNegLb5P (binQValP i)).toReal) ^ 4 ≤
      Real.exp (-((binQ.getD i 0 : ℝ) / 256)) := by
    calc ((expNegLb5P (binQValP i)).toReal) ^ 4
        ≤ (Real.exp (-(binQValP i).toReal)) ^ 4 := pow_le_pow_left₀ hnn hexp1 4
      _ = Real.exp ((4 : ℕ) * (-(binQValP i).toReal)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-((binQ.getD i 0 : ℝ) / 256)) := by
          congr 1; dsimp [binQValP, RatP.toReal]; push_cast; ring
  rw [← show (binXP (i + 1)).toReal = ((((i + 1) ^ 2 : ℕ) : ℝ)) / 384 by
    simp [binXP, RatP.toReal] ]
  exact hB.trans (hle.trans hexp4)

private lemma sum_range_eq_sum_Ico {c : ℕ → ℕ} (hc0 : c 0 = 0) (hmono : Monotone c)
    (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (c N), f k =
      ∑ i ∈ Finset.range N, ∑ k ∈ Finset.Ico (c i) (c (i + 1)), f k := by
  induction N with
  | zero => simp [hc0]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, show Finset.range (c N) = Finset.Ico 0 (c N) by ext k; simp,
      show Finset.range (c (N + 1)) = Finset.Ico 0 (c (N + 1)) by ext k; simp,
      Finset.sum_Ico_consecutive f (Nat.zero_le (c N)) (hmono (Nat.le_succ N))]

private lemma list_range_map_sum_eq_finset_sum (N : ℕ) (f : ℕ → ℕ) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private lemma head_bound_gamma_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hp32 : 32 ≤ α / (1 - α)) :
    ((1097 : ℝ) / 540 + 1 / 100) * (α / (1 - α)) -
        2 * (∑ i ∈ Finset.range 48, (binQ.getD i 0 : ℝ) / 256) ≤
      ∑ k ∈ Finset.range (⌊6 * (α / (1 - α))⌋₊ - 1),
        (-Real.log ((1 - α) ^ (1 : ℝ) * hypergeomFactor α 1 (k + 1))) := by
  let p : ℝ := α / (1 - α); have hp_pos : 0 < p := by dsimp [p]; linarith
  let xR : ℕ → ℝ := fun i ↦ ((i ^ 2 : ℕ) : ℝ) / 384
  let qR : ℕ → ℝ := fun i ↦ (binQ.getD i 0 : ℝ) / 256
  let c : ℕ → ℕ := fun i ↦ ⌊xR i * p⌋₊ - 1
  have hc0 : c 0 = 0 := by simp [c, xR]
  have hc48 : c 48 = ⌊6 * p⌋₊ - 1 := by simp [c, show xR 48 = 6 by dsimp [xR]; norm_num]
  have hc_mono : Monotone c := fun i j hij ↦
    Nat.sub_le_sub_right (Nat.floor_mono (mul_le_mul_of_nonneg_right
      (by dsimp [xR]; gcongr) hp_pos.le)) 1
  rw [← hc48, sum_range_eq_sum_Ico hc0 hc_mono]
  have hbin : ∀ i ∈ Finset.range 48, qR i * ((xR (i + 1) - xR i) * p - 2) ≤
        ∑ k ∈ Finset.Ico (c i) (c (i + 1)),
          (-Real.log ((1 - α) ^ (1 : ℝ) * hypergeomFactor α 1 (k + 1))) := by
    intro i hi; have hi48 : i < 48 := Finset.mem_range.mp hi
    have hq_nn : 0 ≤ qR i := by dsimp [qR]; positivity
    have hterm : ∀ k ∈ Finset.Ico (c i) (c (i + 1)),
        qR i ≤ -Real.log ((1 - α) ^ (1 : ℝ) * hypergeomFactor α 1 (k + 1)) := by
      intro k hk; have hk_lt : k < c (i + 1) := (Finset.mem_Ico.mp hk).2
      have hk2_le : k + 2 ≤ ⌊xR (i + 1) * p⌋₊ := by dsimp only [c] at hk_lt; omega
      have hx_le : (((k + 1 : ℕ) : ℝ) + 1) / p ≤ xR (i + 1) := by
        rw [div_le_iff₀ hp_pos]
        have h1 : ((k + 2 : ℕ) : ℝ) ≤ (⌊xR (i + 1) * p⌋₊ : ℝ) := by exact_mod_cast hk2_le
        have h2 := Nat.floor_le (show 0 ≤ xR (i + 1) * p by dsimp [xR]; positivity)
        push_cast at h1 ⊢; linarith
      have hu_pos : 0 < (1 - α) ^ (1 : ℝ) * hypergeomFactor α 1 (k + 1) :=
        mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hα1) 1)
          (hypergeomFactor_pos hα0 hα1 zero_lt_one (k + 1))
      have hu_le : (1 - α) ^ (1 : ℝ) * hypergeomFactor α 1 (k + 1) ≤ Real.exp (-(qR i)) :=
        (u_one_le_hingeB hα0 hα1 hp32 (Nat.succ_le_succ k.zero_le)).trans
          ((monotoneOn_hingeB (show 0 < (((k + 1 : ℕ) : ℝ) + 1) / p by positivity)
            (show 0 < xR (i + 1) by dsimp [xR]; positivity) hx_le).trans
            (hingeB_bin_le_exp_neg i hi48))
      have hlog := Real.log_le_log hu_pos hu_le; rw [Real.log_exp] at hlog; linarith
    have hsum_ge : ((c (i + 1) - c i : ℕ) : ℝ) * qR i ≤
        ∑ k ∈ Finset.Ico (c i) (c (i + 1)),
          (-Real.log ((1 - α) ^ (1 : ℝ) * hypergeomFactor α 1 (k + 1))) := by
      have := Finset.sum_le_sum hterm; rwa [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at this
    have hcard : (xR (i + 1) - xR i) * p - 2 ≤ ((c (i + 1) - c i : ℕ) : ℝ) := by
      rw [Nat.cast_sub (hc_mono (Nat.le_succ i))]
      have hci_le : (c i : ℝ) ≤ xR i * p :=
        (Nat.cast_le.mpr (Nat.sub_le _ 1)).trans (Nat.floor_le (by dsimp [xR]; positivity))
      have hfl := Nat.lt_floor_add_one (xR (i + 1) * p)
      have hsub : (⌊xR (i + 1) * p⌋₊ : ℝ) - 1 ≤ (c (i + 1) : ℝ) := by
        dsimp only [c]; by_cases hz : ⌊xR (i + 1) * p⌋₊ = 0
        · simp [hz]
        · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hz)]; simp
      linarith
    exact (mul_le_mul_of_nonneg_left hcard hq_nn).trans (by linarith)
  have hsum_all := Finset.sum_le_sum hbin
  have hlhs_eq : ∑ i ∈ Finset.range 48, qR i * ((xR (i + 1) - xR i) * p - 2) =
      (((∑ i ∈ Finset.range 48, binQ.getD i 0 * (2 * i + 1) : ℕ) : ℝ) / 98304) * p -
        2 * ∑ i ∈ Finset.range 48, qR i := by
    rw [Nat.cast_sum, Finset.sum_div, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [qR, xR]; push_cast; ring
  have hcoeff_nat : (200686 : ℝ) ≤
      ((∑ i ∈ Finset.range 48, binQ.getD i 0 * (2 * i + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by rw [← list_range_map_sum_eq_finset_sum]; exact binQ_sum_check)
  have hcoeff : ((1097 : ℝ) / 540 + 1 / 100) ≤
      ((∑ i ∈ Finset.range 48, binQ.getD i 0 * (2 * i + 1) : ℕ) : ℝ) / 98304 := by linarith
  rw [hlhs_eq] at hsum_all; nlinarith

private lemma log_six_le_nine_fifths : Real.log 6 ≤ 9 / 5 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := taylorExp8P_le_exp (u := ⟨9, 5, by decide⟩) (by dsimp [RatP.toReal]; norm_num)
  rw [taylorExp8P_toReal] at h; dsimp [RatP.toReal] at h; norm_num at h ⊢; linarith

/-- At the critical exponent `γ = 1`, Simon's constant `simonConstant α 1` diverges to `+∞`
as `α → 1⁻`. -/
theorem tendsto_simonConstant_one :
    Tendsto (fun α : ℝ ↦ simonConstant α 1) (𝓝[<] 1) atTop := by
  let C : ℝ := 2 * (∑ i ∈ Finset.range 48, (binQ.getD i 0 : ℝ) / 256) + 3
  have hlog_atTop : Tendsto (fun α : ℝ ↦ Real.log (simonConstant α 1)) (𝓝[<] 1) atTop := by
    have hlin : Tendsto (fun p : ℝ ↦ (1 / 100 : ℝ) * p - C) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-C) (Tendsto.const_mul_atTop (by norm_num) tendsto_id)
    refine tendsto_atTop_mono' (𝓝[<] 1) ?_ (hlin.comp tendsto_div_one_sub_atTop)
    filter_upwards [eventually_Ioo_and_p_ge 32] with α ⟨hα0, hα1, hp32⟩
    let p : ℝ := α / (1 - α); let K : ℕ := ⌊6 * p⌋₊ - 1
    have hp_pos : 0 < p := by dsimp [p]; linarith
    have hK1_eq : K + 1 = ⌊6 * p⌋₊ := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have := Nat.lt_floor_add_one (6 * p); rw [h0] at this; simp at this; linarith)
    have hK1_le : (K : ℝ) + 1 ≤ 6 * (1 + p) := by
      have h := Nat.floor_le (show 0 ≤ 6 * p by linarith)
      rw [← hK1_eq] at h; push_cast at h; linarith
    let a : ℕ → ℝ := fun k ↦
      Real.log ((1 - α) ^ (1 : ℝ) * hypergeomFactor α 1 (k + 1)) + p / ((k : ℝ) + 1)
    have hsplit : ∑' k : ℕ, a k = (∑ k ∈ Finset.range K, a k) + ∑' j : ℕ, a (j + K) :=
      ((summable_log_one_sub_rpow_mul_hypergeomFactor_add_div hα0 hα1
        zero_lt_one).sum_add_tsum_nat_add K).symm
    have hhead_split := sum_head_split (α := α) (γ := 1) K
    have hharm := harmonic_sub_log_add_one_le_eulerMascheroni K
    have hlogK : Real.log ((K : ℝ) + 1) ≤ 9 / 5 + Real.log (1 + p) := by
      have h1 := Real.log_le_log (show (0 : ℝ) < (K : ℝ) + 1 by positivity) hK1_le
      rw [Real.log_mul (by norm_num) (by positivity)] at h1; linarith [log_six_le_nine_fifths]
    have hhead := head_bound_gamma_one hα0 hα1 hp32
    have htail := tail_bound_gamma_one hα0 hα1 hp32
    have hlog_eq := log_simonConstant_eq hα0 hα1 zero_lt_one
    have hlog1p_nn : 0 ≤ Real.log (1 + p) := Real.log_nonneg (by linarith)
    simp only [Real.log_one, zero_add, one_mul] at hlog_eq
    change (1 / 100 : ℝ) * p - C ≤ Real.log (simonConstant α 1)
    dsimp only [p, K, a, C] at hsplit hharm hlogK hhead htail hlog_eq hlog1p_nn ⊢
    nlinarith [show (9 / 5 : ℝ) + 50 / 216 = 1097 / 540 by norm_num]
  refine (Real.tendsto_exp_atTop.comp hlog_atTop).congr' ?_
  filter_upwards [eventually_Ioo_and_p_ge 0] with α ⟨hα0, hα1, _⟩
  exact Real.exp_log (simonConstant_pos hα0 hα1 zero_lt_one)

/-- For all `1 ≤ γ`, Simon's constant `simonConstant α γ` diverges to `+∞` as `α → 1⁻`. -/
theorem tendsto_simonConstant_of_one_le {γ : ℝ} (hγ : 1 ≤ γ) :
    Tendsto (fun α : ℝ ↦ simonConstant α γ) (𝓝[<] 1) atTop :=
  hγ.eq_or_lt.elim (fun h ↦ h ▸ tendsto_simonConstant_one) tendsto_simonConstant_of_one_lt

end CriticalCase

end Papers.arxiv_2306_10655
