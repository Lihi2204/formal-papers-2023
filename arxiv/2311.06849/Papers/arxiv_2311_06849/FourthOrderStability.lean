module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Constantinou, C. Xenophontos, "Analytic
   regularity for a singularly perturbed fourth order reaction-diffusion boundary value
   problem", arXiv:2311.06849, https://arxiv.org/abs/2311.06849. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06849.Defs

import Papers.arxiv_2311_06849.Preliminaries
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fourth-Order Singularly Perturbed BVP Stability Estimate

This module establishes the triangle inequality and scaling bound for the $L^2(I)$ norm, proves
the uniform fourth-order stability estimate for $L_\varepsilon u = \varepsilon^2 u^{(4)} -
(\alpha u')' + \beta u$ on $I = (0, 1)$, and constructs an explicit non-vacuity witness for
constant coefficients $\alpha \equiv 1$, $\beta \equiv 0$, $f \equiv 1$.

## Main declarations

- `l2NormI_add_le`: $L^2(I)$ triangle inequality
  $\|u + v\|_{0, I} \le \|u\|_{0, I} + \|v\|_{0, I}$.
- `l2NormI_smul_le`: $L^2(I)$ scaling bound $\|c u\|_{0, I} \le |c| \|u\|_{0, I}$.
- `fourthOrder_stability`: uniform $L^2(I)$ and energy stability estimate for $C^4(\overline{I})$
  functions.
- `modelBVP_nonvacuous`: standing-hypothesis and non-zero classical solution witness for all
  $\varepsilon > 0$.

## Source correspondence

- `fourthOrder_stability`: Section 3.3 (`\label{thm:main}`), stability step bounding the
  remainder via integration by parts and Poincaré's inequality.
-/

namespace Papers.arxiv_2311_06849

open scoped BigOperators ContDiff Interval NNReal Topology
open Filter MeasureTheory Set

public section

/-! ### L2(I) Norm Inequalities -/

private lemma abs_l2InnerI_le {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Icc (0 : ℝ) 1)) (hv : ContinuousOn v (Icc (0 : ℝ) 1)) :
    |l2InnerI u v| ≤ l2NormI u * l2NormI v := by
  set a : ℝ := ∫ x in (0 : ℝ)..1, (u x) ^ 2
  set b : ℝ := l2InnerI u v
  set c : ℝ := ∫ x in (0 : ℝ)..1, (v x) ^ 2
  have hua : IntervalIntegrable (fun x ↦ (u x) ^ 2) volume 0 1 :=
    (hu.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have huv : IntervalIntegrable (fun x ↦ u x * v x) volume 0 1 :=
    (hu.mul hv).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hvc : IntervalIntegrable (fun x ↦ (v x) ^ 2) volume 0 1 :=
    (hv.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * b + c := fun t ↦ by
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (t * u x + v x) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hcongr : ∫ x in (0 : ℝ)..1, (t * u x + v x) ^ 2 =
        ∫ x in (0 : ℝ)..1, (t ^ 2 * (u x) ^ 2 + (2 * t * (u x * v x) + (v x) ^ 2)) :=
      intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_add (hua.const_mul (t ^ 2))
      ((huv.const_mul (2 * t)).add hvc),
      intervalIntegral.integral_add (huv.const_mul (2 * t)) hvc,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    have hb_eq : b = ∫ x in (0 : ℝ)..1, u x * v x := l2InnerI_def u v
    rw [← hb_eq] at hnn; linarith
  have ha_nn : 0 ≤ a := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hdisc : b ^ 2 ≤ a * c := by
    rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
    · by_contra! hlt
      have hb_ne : b ≠ 0 := fun hb0 ↦ by rw [← ha0, hb0] at hlt; linarith
      have hbad := hquad (-(c + 1) / (2 * b)); rw [← ha0] at hbad
      have hval : (-(c + 1) / (2 * b)) ^ 2 * 0 + 2 * (-(c + 1) / (2 * b)) * b + c = -1 := by
        field_simp [hb_ne]; ring
      linarith
    · have hmul := mul_nonneg ha_pos.le (hquad (-b / a))
      have hval : a * ((-b / a) ^ 2 * a + 2 * (-b / a) * b + c) = a * c - b ^ 2 := by
        field_simp [ha_pos.ne']; ring
      linarith
  rw [← Real.sqrt_sq_eq_abs, l2NormI_def, l2NormI_def, ← Real.sqrt_mul ha_nn]
  exact Real.sqrt_le_sqrt hdisc

/-- Triangle inequality for the $L^2(I)$ norm on continuous functions. -/
theorem l2NormI_add_le {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Icc (0 : ℝ) 1)) (hv : ContinuousOn v (Icc (0 : ℝ) 1)) :
    l2NormI (u + v) ≤ l2NormI u + l2NormI v := by
  have hua : IntervalIntegrable (fun x ↦ (u x) ^ 2) volume 0 1 :=
    (hu.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have huv : IntervalIntegrable (fun x ↦ u x * v x) volume 0 1 :=
    (hu.mul hv).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hvc : IntervalIntegrable (fun x ↦ (v x) ^ 2) volume 0 1 :=
    (hv.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hsq : (l2NormI (u + v)) ^ 2 ≤ (l2NormI u + l2NormI v) ^ 2 := by
    have hident : (l2NormI (u + v)) ^ 2 =
        (l2NormI u) ^ 2 + 2 * l2InnerI u v + (l2NormI v) ^ 2 := by
      rw [l2NormI_sq (hu.add hv), l2NormI_sq hu, l2NormI_sq hv, l2InnerI_def]
      have hcongr : ∫ x in (0 : ℝ)..1, ((u + v) x) ^ 2 =
          ∫ x in (0 : ℝ)..1, ((u x) ^ 2 + (2 * (u x * v x) + (v x) ^ 2)) :=
        intervalIntegral.integral_congr fun x _ ↦ by simp [Pi.add_apply]; ring
      rw [hcongr, intervalIntegral.integral_add hua ((huv.const_mul 2).add hvc),
        intervalIntegral.integral_add (huv.const_mul 2) hvc,
        intervalIntegral.integral_const_mul]
      ring
    have hcs := le_trans (le_abs_self (l2InnerI u v)) (abs_l2InnerI_le hu hv)
    nlinarith
  rw [← Real.sqrt_sq (l2NormI_nonneg (u + v)),
    ← Real.sqrt_sq (add_nonneg (l2NormI_nonneg u) (l2NormI_nonneg v))]
  exact Real.sqrt_le_sqrt hsq

/-- Scaling bound for the $L^2(I)$ norm on continuous functions. -/
theorem l2NormI_smul_le (c : ℝ) {u : ℝ → ℝ} (_hu : ContinuousOn u (Icc (0 : ℝ) 1)) :
    l2NormI (fun x ↦ c * u x) ≤ |c| * l2NormI u := by
  have h : ∫ x in (0 : ℝ)..1, (c * u x) ^ 2 = c ^ 2 * ∫ x in (0 : ℝ)..1, (u x) ^ 2 := by
    simp_rw [mul_pow]; exact intervalIntegral.integral_const_mul (c ^ 2) (fun x ↦ (u x) ^ 2)
  rw [l2NormI_def, l2NormI_def, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-! ### Uniform Fourth-Order Stability Estimate -/

private lemma l2NormI_eq_of_eqOn {f g : ℝ → ℝ} (h : EqOn f g (Icc (0 : ℝ) 1)) :
    l2NormI f = l2NormI g := by
  rw [l2NormI_def, l2NormI_def]
  congr 1; refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le zero_le_one] at hx; rw [h hx]

private lemma iteratedDeriv_eqOn_Ioo (r : ℝ → ℝ) (k : ℕ) :
    EqOn (iteratedDeriv k r) (iteratedDerivWithin k r (Icc (0 : ℝ) 1)) (Ioo (0 : ℝ) 1) := by
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ, iteratedDerivWithin_succ,
      Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) ih),
      derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]

private def hermiteLift (a₀ a₁ b₀ b₁ x : ℝ) : ℝ :=
  a₀ * (1 - 3 * x ^ 2 + 2 * x ^ 3) + a₁ * (x - 2 * x ^ 2 + x ^ 3) +
    b₀ * (3 * x ^ 2 - 2 * x ^ 3) + b₁ * (-x ^ 2 + x ^ 3)

private lemma hermiteLift_def (a₀ a₁ b₀ b₁ : ℝ) : hermiteLift a₀ a₁ b₀ b₁ = fun x ↦
    a₀ * (1 - 3 * x ^ 2 + 2 * x ^ 3) + a₁ * (x - 2 * x ^ 2 + x ^ 3) +
      b₀ * (3 * x ^ 2 - 2 * x ^ 3) + b₁ * (-x ^ 2 + x ^ 3) := rfl

private lemma hermiteLift_contDiff (a₀ a₁ b₀ b₁ : ℝ) :
    ContDiff ℝ ⊤ (hermiteLift a₀ a₁ b₀ b₁) := by
  rw [hermiteLift_def]; fun_prop

private lemma hermiteLift_zero (a₀ a₁ b₀ b₁ : ℝ) : hermiteLift a₀ a₁ b₀ b₁ 0 = a₀ := by
  rw [hermiteLift_def]; ring

private lemma hermiteLift_one (a₀ a₁ b₀ b₁ : ℝ) : hermiteLift a₀ a₁ b₀ b₁ 1 = b₀ := by
  rw [hermiteLift_def]; ring

private lemma hasDerivAt_of_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hg : HasDerivAt g g' x) (hf : ∀ t : ℝ, f t = g t) (hf' : f' = g') : HasDerivAt f f' x := by
  rw [show f = g from funext hf, hf']; exact hg

private lemma hermiteLift_hasDerivAt (a₀ a₁ b₀ b₁ x : ℝ) :
    HasDerivAt (hermiteLift a₀ a₁ b₀ b₁)
      (a₀ * (-6 * x + 6 * x ^ 2) + a₁ * (1 - 4 * x + 3 * x ^ 2) +
        b₀ * (6 * x - 6 * x ^ 2) + b₁ * (-2 * x + 3 * x ^ 2)) x := by
  have h1 := hasDerivAt_id' x
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
    hasDerivAt_of_eq (h1.fun_mul h1) (fun t ↦ by ring) (by ring)
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x :=
    hasDerivAt_of_eq (h2.fun_mul h1) (fun t ↦ by ring) (by ring)
  have d1 := ((hasDerivAt_const x (1 : ℝ)).fun_sub (h2.const_mul 3)).fun_add (h3.const_mul 2)
  have hd := (((d1.const_mul a₀).fun_add
    (((h1.fun_sub (h2.const_mul 2)).fun_add h3).const_mul a₁)).fun_add
    (((h2.const_mul 3).fun_sub (h3.const_mul 2)).const_mul b₀)).fun_add
    ((h3.fun_sub h2).const_mul b₁)
  exact hasDerivAt_of_eq hd (fun t ↦ by rw [hermiteLift_def]; ring) (by ring)

private lemma hermiteLift_derivWithin_zero (a₀ a₁ b₀ b₁ : ℝ) :
    derivWithin (hermiteLift a₀ a₁ b₀ b₁) (Icc (0 : ℝ) 1) 0 = a₁ := by
  simpa using (hermiteLift_hasDerivAt a₀ a₁ b₀ b₁ 0).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one))

private lemma hermiteLift_derivWithin_one (a₀ a₁ b₀ b₁ : ℝ) :
    derivWithin (hermiteLift a₀ a₁ b₀ b₁) (Icc (0 : ℝ) 1) 1 = b₁ := by
  rw [(hermiteLift_hasDerivAt a₀ a₁ b₀ b₁ 1).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one))]; ring

private lemma hermiteLift_hasDerivAt_deriv (a₀ a₁ b₀ b₁ x : ℝ) :
    HasDerivAt (deriv (hermiteLift a₀ a₁ b₀ b₁))
      (a₀ * (-6 + 12 * x) + a₁ * (-4 + 6 * x) + b₀ * (6 - 12 * x) + b₁ * (-2 + 6 * x)) x := by
  have hfn : deriv (hermiteLift a₀ a₁ b₀ b₁) = fun t : ℝ ↦
      a₀ * (-6 * t + 6 * t ^ 2) + a₁ * (1 - 4 * t + 3 * t ^ 2) +
        b₀ * (6 * t - 6 * t ^ 2) + b₁ * (-2 * t + 3 * t ^ 2) :=
    funext fun t ↦ (hermiteLift_hasDerivAt a₀ a₁ b₀ b₁ t).deriv
  have h1 := hasDerivAt_id' x
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
    hasDerivAt_of_eq (h1.fun_mul h1) (fun t ↦ by ring) (by ring)
  have d2 := ((hasDerivAt_const x (1 : ℝ)).fun_sub (h1.const_mul 4)).fun_add (h2.const_mul 3)
  have hd := (((((h1.const_mul (-6)).fun_add (h2.const_mul 6)).const_mul a₀).fun_add
    (d2.const_mul a₁)).fun_add (((h1.const_mul 6).fun_sub (h2.const_mul 6)).const_mul b₀)).fun_add
    (((h1.const_mul (-2)).fun_add (h2.const_mul 3)).const_mul b₁)
  exact hasDerivAt_of_eq hd (fun t ↦ by rw [hfn]) (by ring)

private lemma hermiteLift_iteratedDeriv4 (a₀ a₁ b₀ b₁ x : ℝ) :
    iteratedDeriv 4 (hermiteLift a₀ a₁ b₀ b₁) x = 0 := by
  have h2 : iteratedDeriv 2 (hermiteLift a₀ a₁ b₀ b₁) = fun t : ℝ ↦
      a₀ * (-6 + 12 * t) + a₁ * (-4 + 6 * t) + b₀ * (6 - 12 * t) + b₁ * (-2 + 6 * t) :=
    funext fun t ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hermiteLift_hasDerivAt_deriv a₀ a₁ b₀ b₁ t).deriv
  have h3 : iteratedDeriv 3 (hermiteLift a₀ a₁ b₀ b₁) =
      fun _ : ℝ ↦ 12 * a₀ + 6 * a₁ - 12 * b₀ + 6 * b₁ := funext fun t ↦ by
    rw [iteratedDeriv_succ, h2]
    have h1 := hasDerivAt_id' t
    have d1 := ((hasDerivAt_const t (-6 : ℝ)).fun_add (h1.const_mul 12)).const_mul a₀
    have d2 := ((hasDerivAt_const t (-4 : ℝ)).fun_add (h1.const_mul 6)).const_mul a₁
    have d3 := ((hasDerivAt_const t (6 : ℝ)).fun_sub (h1.const_mul 12)).const_mul b₀
    have d4 := ((hasDerivAt_const t (-2 : ℝ)).fun_add (h1.const_mul 6)).const_mul b₁
    exact (hasDerivAt_of_eq (((d1.fun_add d2).fun_add d3).fun_add d4)
      (fun _ ↦ rfl) (by ring)).deriv
  rw [iteratedDeriv_succ, h3, deriv_const]

private lemma abs_lincomb4_le {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ B₀ B₁ C₀ C₁ : ℝ}
    (ha₀ : |a₀| ≤ B₀) (hb₀ : |b₀| ≤ B₀) (ha₁ : |a₁| ≤ B₁) (hb₁ : |b₁| ≤ B₁)
    (hc₀ : |c₀| ≤ C₀) (hc₁ : |c₁| ≤ C₁) (hd₀ : |d₀| ≤ C₀) (hd₁ : |d₁| ≤ C₁) :
    |a₀ * c₀ + a₁ * c₁ + b₀ * d₀ + b₁ * d₁| ≤ 2 * C₀ * B₀ + 2 * C₁ * B₁ := by
  have hB0 : 0 ≤ B₀ := (abs_nonneg a₀).trans ha₀
  have hB1 : 0 ≤ B₁ := (abs_nonneg a₁).trans ha₁
  have h1 : |a₀ * c₀| ≤ B₀ * C₀ := (abs_mul _ _).trans_le (mul_le_mul ha₀ hc₀ (abs_nonneg _) hB0)
  have h2 : |a₁ * c₁| ≤ B₁ * C₁ := (abs_mul _ _).trans_le (mul_le_mul ha₁ hc₁ (abs_nonneg _) hB1)
  have h3 : |b₀ * d₀| ≤ B₀ * C₀ := (abs_mul _ _).trans_le (mul_le_mul hb₀ hd₀ (abs_nonneg _) hB0)
  have h4 : |b₁ * d₁| ≤ B₁ * C₁ := (abs_mul _ _).trans_le (mul_le_mul hb₁ hd₁ (abs_nonneg _) hB1)
  linarith [abs_add_le (a₀ * c₀ + a₁ * c₁ + b₀ * d₀) (b₁ * d₁),
    abs_add_le (a₀ * c₀ + a₁ * c₁) (b₀ * d₀), abs_add_le (a₀ * c₀) (a₁ * c₁)]

private lemma hermiteLift_bounds {a₀ a₁ b₀ b₁ B₀ B₁ η_b x : ℝ}
    (ha₀ : |a₀| ≤ B₀) (hb₀ : |b₀| ≤ B₀) (ha₁ : |a₁| ≤ B₁) (hb₁ : |b₁| ≤ B₁)
    (hB : B₀ + B₁ ≤ η_b) (hx : x ∈ Icc (0 : ℝ) 1) :
    |hermiteLift a₀ a₁ b₀ b₁ x| ≤ 2 * η_b ∧
      |deriv (hermiteLift a₀ a₁ b₀ b₁) x| ≤ 4 * η_b ∧
      |iteratedDeriv 2 (hermiteLift a₀ a₁ b₀ b₁) x| ≤ 12 * η_b := by
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hB1 : 0 ≤ B₁ := (abs_nonneg a₁).trans ha₁
  have hp0 : |1 - 3 * x ^ 2 + 2 * x ^ 3| ≤ 1 := abs_le.mpr
    ⟨by nlinarith [mul_nonneg (sq_nonneg (1 - x)) (show 0 ≤ 1 + 2 * x by linarith)],
     by nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 3 - 2 * x by linarith)]⟩
  have hp1 : |x - 2 * x ^ 2 + x ^ 3| ≤ 1 := abs_le.mpr
    ⟨by nlinarith [mul_nonneg hx0 (sq_nonneg (1 - x))],
     by nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 2 - x by linarith)]⟩
  have hq0 : |3 * x ^ 2 - 2 * x ^ 3| ≤ 1 := abs_le.mpr
    ⟨by nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 3 - 2 * x by linarith)],
     by nlinarith [mul_nonneg (sq_nonneg (1 - x)) (show 0 ≤ 1 + 2 * x by linarith)]⟩
  have hq1 : |-x ^ 2 + x ^ 3| ≤ 1 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg x],
     by nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - x by linarith)]⟩
  have hd0 : |-6 * x + 6 * x ^ 2| ≤ 2 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (1 - 2 * x)],
     by nlinarith [mul_nonneg hx0 (show 0 ≤ 1 - x by linarith)]⟩
  have hd1 : |1 - 4 * x + 3 * x ^ 2| ≤ 1 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (3 * x - 2)],
     by nlinarith [mul_nonneg hx0 (show 0 ≤ 4 - 3 * x by linarith)]⟩
  have hd2 : |6 * x - 6 * x ^ 2| ≤ 2 := abs_le.mpr
    ⟨by nlinarith [mul_nonneg hx0 (show 0 ≤ 1 - x by linarith)],
     by nlinarith [sq_nonneg (1 - 2 * x)]⟩
  have hd3 : |-2 * x + 3 * x ^ 2| ≤ 1 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (3 * x - 1)],
     by nlinarith [mul_nonneg (show 0 ≤ 1 - x by linarith) (show 0 ≤ 1 + 3 * x by linarith)]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hermiteLift_def]
    exact (abs_lincomb4_le ha₀ hb₀ ha₁ hb₁ hp0 hp1 hq0 hq1).trans (by linarith)
  · rw [(hermiteLift_hasDerivAt a₀ a₁ b₀ b₁ x).deriv]
    exact (abs_lincomb4_le ha₀ hb₀ ha₁ hb₁ hd0 hd1 hd2 hd3).trans (by linarith)
  · rw [iteratedDeriv_succ, iteratedDeriv_one, (hermiteLift_hasDerivAt_deriv a₀ a₁ b₀ b₁ x).deriv]
    exact (abs_lincomb4_le (C₀ := 6) (C₁ := 4) ha₀ hb₀ ha₁ hb₁
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)).trans
      (by linarith)

private lemma hasDerivAt_iteratedDerivWithin_Ioo {w : ℝ → ℝ} {k : ℕ}
    (hw : ContDiffOn ℝ 4 w (Icc (0 : ℝ) 1)) (hk : (k : ℕ∞ω) < 4)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (iteratedDerivWithin k w (Icc (0 : ℝ) 1))
      (iteratedDerivWithin (k + 1) w (Icc (0 : ℝ) 1) x) x := by
  have hd := (hw.differentiableOn_iteratedDerivWithin hk (uniqueDiffOn_Icc zero_lt_one)
    x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
  rw [← iteratedDerivWithin_succ] at hd
  exact hd.hasDerivAt (Icc_mem_nhds hx.1 hx.2)

private lemma fourthOrder_homogeneous_bound {α β w : ℝ → ℝ} {αmin ε M : ℝ}
    (hα : ContDiffOn ℝ ⊤ α (Icc (0 : ℝ) 1)) (hβ : ContDiffOn ℝ ⊤ β (Icc (0 : ℝ) 1))
    (hαmin : 0 < αmin) (hα_lb : ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x)
    (hβ_lb : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ β x) (hM : 0 ≤ M)
    (hw : ContDiffOn ℝ 4 w (Icc (0 : ℝ) 1))
    (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (hw'0 : derivWithin w (Icc (0 : ℝ) 1) 0 = 0)
    (hw'1 : derivWithin w (Icc (0 : ℝ) 1) 1 = 0)
    (hLw : ∀ x ∈ Ioo (0 : ℝ) 1, |FourthOrderOp ε α β w x| ≤ M) :
    l2NormI w ≤ M / αmin ∧ l2NormI (derivWithin w (Icc (0 : ℝ) 1)) ≤ M / αmin := by
  let s : Set ℝ := Icc (0 : ℝ) 1
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  let w₁ : ℝ → ℝ := derivWithin w s
  let w₂ : ℝ → ℝ := iteratedDerivWithin 2 w s
  let w₃ : ℝ → ℝ := iteratedDerivWithin 3 w s
  let w₄ : ℝ → ℝ := iteratedDerivWithin 4 w s
  have hw_cont : ContinuousOn w s := hw.continuousOn
  have hw₁_cont : ContinuousOn w₁ s := by
    simpa [w₁, iteratedDerivWithin_one] using
      hw.continuousOn_iteratedDerivWithin (by norm_num : (1 : ℕ∞ω) ≤ 4) hs
  have hw₂_cont : ContinuousOn w₂ s := hw.continuousOn_iteratedDerivWithin (by norm_num) hs
  have hw₃_cont : ContinuousOn w₃ s := hw.continuousOn_iteratedDerivWithin (by norm_num) hs
  have hw₄_cont : ContinuousOn w₄ s := hw.continuousOn_iteratedDerivWithin (by norm_num) hs
  have hα'_cont : ContinuousOn (derivWithin α s) s := hα.continuousOn_derivWithin hs (by simp)
  have hw_diff : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt w (w₁ x) x := fun x hx ↦
    ((hw.differentiableOn (by norm_num) x
      (Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hw₁_diff : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt w₁ (w₂ x) x := fun x hx ↦ by
    simpa [w₁, iteratedDerivWithin_one] using
      hasDerivAt_iteratedDerivWithin_Ioo hw (by norm_num : (1 : ℕ∞ω) < 4) hx
  have hw₂_diff : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt w₂ (w₃ x) x := fun x hx ↦
    hasDerivAt_iteratedDerivWithin_Ioo hw (by norm_num : (2 : ℕ∞ω) < 4) hx
  have hw₃_diff : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt w₃ (w₄ x) x := fun x hx ↦
    hasDerivAt_iteratedDerivWithin_Ioo hw (by norm_num : (3 : ℕ∞ω) < 4) hx
  have hα_diff : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt α (derivWithin α s x) x := fun x hx ↦
    ((hα.differentiableOn (by simp) x
      (Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  let LwIcc : ℝ → ℝ := fun x ↦
    ε ^ 2 * w₄ x - (derivWithin α s x * w₁ x + α x * w₂ x) + β x * w x
  have hLwIcc_cont : ContinuousOn LwIcc s :=
    ((continuousOn_const.mul hw₄_cont).sub
      ((hα'_cont.mul hw₁_cont).add (hα.continuousOn.mul hw₂_cont))).add
      (hβ.continuousOn.mul hw_cont)
  have hLwIcc_eq : EqOn LwIcc (FourthOrderOp ε α β w) (Ioo (0 : ℝ) 1) := by
    intro x hx; rw [fourthOrderOp_def]
    have h4 : iteratedDeriv 4 w x = w₄ x := iteratedDeriv_eqOn_Ioo w 4 hx
    have heq_fn : (fun t ↦ α t * deriv w t) =ᶠ[𝓝 x] (fun t ↦ α t * w₁ t) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦ by
        rw [← iteratedDeriv_one, iteratedDeriv_eqOn_Ioo w 1 ht, iteratedDerivWithin_one]
    rw [h4, heq_fn.deriv_eq, ((hα_diff x hx).fun_mul (hw₁_diff x hx)).deriv]
  have hLwIcc_bound : ∀ x ∈ s, |LwIcc x| ≤ M := fun x hx ↦ abs_le.mpr
    ⟨by linarith [show -LwIcc x ≤ M from le_of_Ioo_of_continuousOn hLwIcc_cont.neg (fun y hy ↦ by
        rw [Pi.neg_apply, hLwIcc_eq hy]; exact (neg_le_abs _).trans (hLw y hy)) x hx],
     le_of_Ioo_of_continuousOn hLwIcc_cont
       (fun y hy ↦ by rw [hLwIcc_eq hy]; exact (le_abs_self _).trans (hLw y hy)) x hx⟩
  let F : ℝ → ℝ := fun x ↦ (ε ^ 2 * w₃ x - α x * w₁ x) * w x - ε ^ 2 * w₂ x * w₁ x
  have hF_cont : ContinuousOn F s :=
    (((continuousOn_const.mul hw₃_cont).sub (hα.continuousOn.mul hw₁_cont)).mul hw_cont).sub
      ((continuousOn_const.mul hw₂_cont).mul hw₁_cont)
  let G : ℝ → ℝ := fun x ↦
    LwIcc x * w x - β x * (w x) ^ 2 - α x * (w₁ x) ^ 2 - ε ^ 2 * (w₂ x) ^ 2
  have hG_cont : ContinuousOn G s :=
    (((hLwIcc_cont.mul hw_cont).sub (hβ.continuousOn.mul (hw_cont.pow 2))).sub
      (hα.continuousOn.mul (hw₁_cont.pow 2))).sub (continuousOn_const.mul (hw₂_cont.pow 2))
  have hF_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (G x) x := fun x hx ↦ by
    have hq := ((hw₃_diff x hx).const_mul (ε ^ 2)).sub ((hα_diff x hx).mul (hw₁_diff x hx))
    convert (hq.mul (hw_diff x hx)).sub (((hw₂_diff x hx).const_mul (ε ^ 2)).mul
      (hw₁_diff x hx)) using 1
    dsimp [G, LwIcc]; ring
  have h_ftc : ∫ x in (0 : ℝ)..1, G x = 0 := by
    have hF0 : F 0 = 0 := by simp [F, w₁, s, hw0, hw'0]
    have hF1 : F 1 = 0 := by simp [F, w₁, s, hw1, hw'1]
    simpa [hF0, hF1] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      hF_cont hF_deriv (hG_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
  have henergy_eq :
      ∫ x in (0 : ℝ)..1, (ε ^ 2 * (w₂ x) ^ 2 + α x * (w₁ x) ^ 2 + β x * (w x) ^ 2) =
        ∫ x in (0 : ℝ)..1, LwIcc x * w x := by
    have hi_lhs : IntervalIntegrable
        (fun x ↦ ε ^ 2 * (w₂ x) ^ 2 + α x * (w₁ x) ^ 2 + β x * (w x) ^ 2) volume 0 1 :=
      (((continuousOn_const.mul (hw₂_cont.pow 2)).add
        (hα.continuousOn.mul (hw₁_cont.pow 2))).add
        (hβ.continuousOn.mul (hw_cont.pow 2))).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hi_rhs : IntervalIntegrable (fun x ↦ LwIcc x * w x) volume 0 1 :=
      (hLwIcc_cont.mul hw_cont).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hsub : ∫ x in (0 : ℝ)..1,
        (LwIcc x * w x - (ε ^ 2 * (w₂ x) ^ 2 + α x * (w₁ x) ^ 2 + β x * (w x) ^ 2)) = 0 := by
      rw [intervalIntegral.integral_congr fun x _ ↦ show LwIcc x * w x -
        (ε ^ 2 * (w₂ x) ^ 2 + α x * (w₁ x) ^ 2 + β x * (w x) ^ 2) = G x by dsimp [G]; ring, h_ftc]
    linarith [intervalIntegral.integral_sub hi_rhs hi_lhs]
  set I₁ : ℝ := ∫ t in (0 : ℝ)..1, |w₁ t|
  set I₂ : ℝ := ∫ t in (0 : ℝ)..1, (w₁ t) ^ 2
  have hI₁_nn : 0 ≤ I₁ := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  have hw_pt : ∀ x ∈ s, |w x| ≤ I₁ := fun x hx ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hw_cont.mono (Icc_subset_Icc_right hx.2))
      (fun t ht ↦ hw_diff t ⟨ht.1, lt_of_lt_of_le ht.2 hx.2⟩)
      ((hw₁_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc (μ := volume) hx.1)
    rw [hw0, sub_zero] at hftc
    have hle := (intervalIntegral.abs_integral_le_integral_abs hx.1).trans
      (intervalIntegral.integral_mono_interval (le_refl 0) hx.1 hx.2
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (hw₁_cont.abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one))
    rwa [hftc] at hle
  have hI₁_sq : I₁ ^ 2 ≤ I₂ := by
    have hcs := abs_l2InnerI_le (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) s)
      hw₁_cont.abs
    have h1_norm : l2NormI (fun _ : ℝ ↦ (1 : ℝ)) = 1 := by simp [l2NormI_def]
    have habs_norm : l2NormI (fun t ↦ |w₁ t|) = l2NormI w₁ := by simp [l2NormI_def, sq_abs]
    have hinner : l2InnerI (fun _ ↦ 1) (fun t ↦ |w₁ t|) = I₁ := by simp [l2InnerI_def, I₁]
    rw [hinner, h1_norm, habs_norm, one_mul, abs_of_nonneg hI₁_nn] at hcs
    dsimp [I₂]; rw [← l2NormI_sq hw₁_cont]; exact pow_le_pow_left₀ hI₁_nn hcs 2
  have h_energy_ineq : αmin * I₂ ≤ M * I₁ := by
    have h_lb : αmin * I₂ ≤
        ∫ x in (0 : ℝ)..1, (ε ^ 2 * (w₂ x) ^ 2 + α x * (w₁ x) ^ 2 + β x * (w x) ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((continuousOn_const.mul (hw₁_cont.pow 2)).intervalIntegrable_of_Icc
          (μ := volume) zero_le_one)
        ((((continuousOn_const.mul (hw₂_cont.pow 2)).add
          (hα.continuousOn.mul (hw₁_cont.pow 2))).add
          (hβ.continuousOn.mul (hw_cont.pow 2))).intervalIntegrable_of_Icc
          (μ := volume) zero_le_one) fun x hx ↦ ?_
      linarith [mul_le_mul_of_nonneg_right (hα_lb x hx) (sq_nonneg (w₁ x)),
        mul_nonneg (hβ_lb x hx) (sq_nonneg (w x)), mul_nonneg (sq_nonneg ε) (sq_nonneg (w₂ x))]
    have h_ub : ∫ x in (0 : ℝ)..1, LwIcc x * w x ≤ M * I₁ := by
      rw [← show ∫ _ in (0 : ℝ)..1, (M * I₁) = M * I₁ by simp]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((hLwIcc_cont.mul hw_cont).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        intervalIntegrable_const fun x hx ↦
          ((le_abs_self _).trans_eq (abs_mul _ _)).trans
            (mul_le_mul (hLwIcc_bound x hx) (hw_pt x hx) (abs_nonneg _) hM)
    linarith [henergy_eq]
  have hI₁_bound : I₁ ≤ M / αmin := by
    rcases eq_or_lt_of_le hI₁_nn with h0 | hpos
    · rw [← h0]; positivity
    · exact (le_div_iff₀' hαmin).mpr
        (by nlinarith [mul_le_mul_of_nonneg_left hI₁_sq hαmin.le])
  have hw₁_l2 : l2NormI w₁ ≤ M / αmin := by
    have hI₂_bound : I₂ ≤ (M / αmin) ^ 2 :=
      ((le_div_iff₀' hαmin).mpr
        (h_energy_ineq.trans (mul_le_mul_of_nonneg_left hI₁_bound hM))).trans
        (by rw [show M * (M / αmin) / αmin = (M / αmin) ^ 2 by ring])
    rw [l2NormI_def]
    exact (Real.sqrt_le_sqrt hI₂_bound).trans_eq (Real.sqrt_sq (by positivity))
  exact ⟨(l2NormI_le_supNormI hw_cont).trans
    (supNormI_le (by positivity) fun x hx ↦ (hw_pt x hx).trans hI₁_bound), hw₁_l2⟩

/-- Uniform $L^2(I)$ and energy stability estimate for the fourth-order operator
$L_\varepsilon$ on $C^4(\overline{I})$ functions. -/
theorem fourthOrder_stability {α β : ℝ → ℝ} {Cα γα Cβ γβ αmin : ℝ}
    (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (_hγβ : 0 < γβ)
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ)
    (hαmin : 0 < αmin) (hα_lb : ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x)
    (hβ_lb : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ β x) :
    ∃ C_stab : ℝ, 0 < C_stab ∧
      ∀ (ε : ℝ) (r : ℝ → ℝ) (η_b η_g : ℝ),
        0 < ε → ε ≤ 1 →
        0 ≤ η_b → 0 ≤ η_g →
        ContDiffOn ℝ 4 r (Icc (0 : ℝ) 1) →
        boundarySupNorm r + boundarySupNorm (derivWithin r (Icc (0 : ℝ) 1)) ≤ η_b →
        (∀ x ∈ Ioo (0 : ℝ) 1, |FourthOrderOp ε α β r x| ≤ η_g) →
        l2NormI r + ε * l2NormI (derivWithin r (Icc (0 : ℝ) 1)) ≤ C_stab * (η_b + η_g) := by
  let C_h : ℝ := 4 * Cα * γα + 12 * Cα + 2 * Cβ
  let C_stab : ℝ := 2 * C_h / αmin + 6 + 2 / αmin
  refine ⟨C_stab, by dsimp [C_stab]; positivity, ?_⟩
  intro ε r η_b η_g hε hε1 hηb hηg hr hbdry hinterior
  let s : Set ℝ := Icc (0 : ℝ) 1
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  let r' : ℝ → ℝ := derivWithin r s
  let h : ℝ → ℝ := hermiteLift (r 0) (r' 0) (r 1) (r' 1)
  let w : ℝ → ℝ := r - h
  have hh_cd : ContDiff ℝ ⊤ h := hermiteLift_contDiff _ _ _ _
  have hw_cd : ContDiffOn ℝ 4 w s := hr.sub (hh_cd.contDiffOn.of_le (by simp))
  have hr_diff : DifferentiableOn ℝ r s := hr.differentiableOn (by norm_num)
  have hh_diff : Differentiable ℝ h := hh_cd.differentiable (by simp)
  have hw_0 : w 0 = 0 := by simp [w, h, hermiteLift_zero]
  have hw_1 : w 1 = 0 := by simp [w, h, hermiteLift_one]
  have hw_derivWithin : ∀ x ∈ s, derivWithin w s x = r' x - derivWithin h s x := fun x hx ↦
    derivWithin_sub (hr_diff x hx) (hh_diff x).differentiableWithinAt
  have hw'_0 : derivWithin w s 0 = 0 := by
    rw [hw_derivWithin 0 (left_mem_Icc.mpr zero_le_one)]
    dsimp [h, r']; rw [hermiteLift_derivWithin_zero, sub_self]
  have hw'_1 : derivWithin w s 1 = 0 := by
    rw [hw_derivWithin 1 (right_mem_Icc.mpr zero_le_one)]
    dsimp [h, r']; rw [hermiteLift_derivWithin_one, sub_self]
  have hh_bounds : ∀ x ∈ s, |h x| ≤ 2 * η_b ∧ |deriv h x| ≤ 4 * η_b ∧
      |iteratedDeriv 2 h x| ≤ 12 * η_b := fun x hx ↦
    hermiteLift_bounds (by rw [boundarySupNorm_def]; exact le_max_left _ _)
      (by rw [boundarySupNorm_def]; exact le_max_right _ _)
      (by rw [boundarySupNorm_def]; exact le_max_left _ _)
      (by rw [boundarySupNorm_def]; exact le_max_right _ _) hbdry hx
  have hα_ub : ∀ x ∈ s, |α x| ≤ Cα := fun x hx ↦
    (abs_le_supNormI hα.contDiffOn.continuousOn hx).trans (by simpa using hα.bound 0)
  have hα'_ub : ∀ x ∈ s, |derivWithin α s x| ≤ Cα * γα := fun x hx ↦ by
    have h1 := abs_le_supNormI (hα.contDiffOn.continuousOn_derivWithin hs (by simp)) hx
    simpa [iteratedDerivWithin_one] using h1.trans (by simpa using hα.bound 1)
  have hβ_ub : ∀ x ∈ s, |β x| ≤ Cβ := fun x hx ↦
    (abs_le_supNormI hβ.contDiffOn.continuousOn hx).trans (by simpa using hβ.bound 0)
  have hh_op_bound : ∀ x ∈ Ioo (0 : ℝ) 1, |FourthOrderOp ε α β h x| ≤ C_h * η_b := by
    intro x hx; have hxs : x ∈ s := Ioo_subset_Icc_self hx
    rw [fourthOrderOp_def, hermiteLift_iteratedDeriv4, mul_zero, zero_sub]
    have hα_at : HasDerivAt α (derivWithin α s x) x :=
      ((hα.contDiffOn.differentiableOn (by simp) x hxs).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)
    have hd_at : HasDerivAt (deriv h) (iteratedDeriv 2 h x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hermiteLift_hasDerivAt_deriv _ _ _ _ x).differentiableAt.hasDerivAt
    rw [(hα_at.fun_mul hd_at).deriv]
    rcases hh_bounds x hxs with ⟨hb0, hb1, hb2⟩
    have h123 := abs_add_le (-(derivWithin α s x * deriv h x + α x * iteratedDeriv 2 h x))
      (β x * h x)
    rw [abs_neg] at h123
    linarith [abs_add_le (derivWithin α s x * deriv h x) (α x * iteratedDeriv 2 h x),
      (abs_mul _ _).trans_le (mul_le_mul (hα'_ub x hxs) hb1 (abs_nonneg _) (by positivity)),
      (abs_mul _ _).trans_le (mul_le_mul (hα_ub x hxs) hb2 (abs_nonneg _) hCα.le),
      (abs_mul _ _).trans_le (mul_le_mul (hβ_ub x hxs) hb0 (abs_nonneg _) hCβ.le),
      show (Cα * γα) * (4 * η_b) + Cα * (12 * η_b) + Cβ * (2 * η_b) = C_h * η_b by
        dsimp [C_h]; ring]
  have hw_op_bound : ∀ x ∈ Ioo (0 : ℝ) 1, |FourthOrderOp ε α β w x| ≤ η_g + C_h * η_b := by
    intro x hx
    have hlin : FourthOrderOp ε α β w x = FourthOrderOp ε α β r x - FourthOrderOp ε α β h x := by
      rw [fourthOrderOp_def, fourthOrderOp_def, fourthOrderOp_def]
      have h4_eq := iteratedDeriv_sub (hr.contDiffAt (Icc_mem_nhds hx.1 hx.2))
        ((hh_cd.of_le (by simp)).contDiffAt)
      have hderiv_nhds : EqOn (fun t ↦ α t * deriv (r - h) t)
          (fun t ↦ α t * deriv r t - α t * deriv h t) (Ioo (0 : ℝ) 1) := fun t ht ↦ by
        have hrt := (hr_diff t (Ioo_subset_Icc_self ht)).differentiableAt
          (Icc_mem_nhds ht.1 ht.2)
        have hsub : deriv (r - h) t = deriv r t - deriv h t := deriv_sub hrt (hh_diff t)
        dsimp only; rw [hsub]; ring
      have hr'_at : DifferentiableAt ℝ (deriv r) x :=
        ((hr.differentiableOn_iteratedDerivWithin (by norm_num : (1 : ℕ∞ω) < 4) hs x
          (Ioo_subset_Icc_self hx)).differentiableAt
          (Icc_mem_nhds hx.1 hx.2)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦ by
            rw [← iteratedDeriv_one]; exact iteratedDeriv_eqOn_Ioo r 1 ht)
      have hα_at : DifferentiableAt ℝ α x :=
        (hα.contDiffOn.differentiableOn (by simp) x
          (Ioo_subset_Icc_self hx)).differentiableAt (Icc_mem_nhds hx.1 hx.2)
      have hd_eq : deriv (fun t ↦ α t * deriv (r - h) t) x =
          deriv (fun t ↦ α t * deriv r t) x - deriv (fun t ↦ α t * deriv h t) x := by
        rw [(Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) hderiv_nhds).deriv_eq]
        exact deriv_sub (hα_at.mul hr'_at)
          (hα_at.mul (hermiteLift_hasDerivAt_deriv _ _ _ _ x).differentiableAt)
      dsimp [w]; rw [h4_eq, hd_eq]; ring
    rw [hlin]
    exact (abs_sub _ _).trans (add_le_add (hinterior x hx) (hh_op_bound x hx))
  have hM_nn : 0 ≤ η_g + C_h * η_b := add_nonneg hηg (mul_nonneg (by dsimp [C_h]; positivity) hηb)
  obtain ⟨hw_l2, hw₁_l2⟩ := fourthOrder_homogeneous_bound hα.contDiffOn hβ.contDiffOn
    hαmin hα_lb hβ_lb hM_nn hw_cd hw_0 hw_1 hw'_0 hw'_1 hw_op_bound
  have hh_l2 : l2NormI h ≤ 2 * η_b :=
    (l2NormI_le_supNormI hh_cd.continuous.continuousOn).trans
      (supNormI_le (by positivity) fun x hx ↦ (hh_bounds x hx).1)
  have heq_h' : EqOn (derivWithin h s) (deriv h) s := fun x hx ↦ by
    have hd := hermiteLift_hasDerivAt (r 0) (r' 0) (r 1) (r' 1) x
    rw [hd.hasDerivWithinAt.derivWithin (hs x hx), hd.deriv]
  have hh'_cont_all : Continuous (deriv h) := continuous_iff_continuousAt.mpr fun x ↦
    (hermiteLift_hasDerivAt_deriv (r 0) (r' 0) (r 1) (r' 1) x).continuousAt
  have hh'_l2 : l2NormI (derivWithin h s) ≤ 4 * η_b := by
    rw [l2NormI_eq_of_eqOn heq_h']
    exact (l2NormI_le_supNormI hh'_cont_all.continuousOn).trans
      (supNormI_le (by positivity) fun x hx ↦ (hh_bounds x hx).2.1)
  have hr_l2 : l2NormI r ≤ (η_g + C_h * η_b) / αmin + 2 * η_b := by
    rw [show r = w + h from by ext x; dsimp [w]; ring]
    exact (l2NormI_add_le hw_cd.continuousOn hh_cd.continuous.continuousOn).trans
      (add_le_add hw_l2 hh_l2)
  have hr'_l2 : l2NormI r' ≤ (η_g + C_h * η_b) / αmin + 4 * η_b := by
    rw [l2NormI_eq_of_eqOn (g := derivWithin w s + derivWithin h s)
      fun x hx ↦ by rw [Pi.add_apply, hw_derivWithin x hx]; ring]
    have hw₁_cont : ContinuousOn (derivWithin w s) s := by
      simpa [iteratedDerivWithin_one] using
        hw_cd.continuousOn_iteratedDerivWithin (by norm_num : (1 : ℕ∞ω) ≤ 4) hs
    exact (l2NormI_add_le hw₁_cont (hh'_cont_all.continuousOn.congr heq_h')).trans
      (add_le_add hw₁_l2 hh'_l2)
  have hε_prod : ε * l2NormI r' ≤ 1 * ((η_g + C_h * η_b) / αmin + 4 * η_b) :=
    mul_le_mul hε1 hr'_l2 (l2NormI_nonneg r') zero_le_one
  have h_alg : 2 * ((η_g + C_h * η_b) / αmin) + 6 * η_b =
      (2 * C_h / αmin + 6) * η_b + (2 / αmin) * η_g := by ring
  calc l2NormI r + ε * l2NormI r'
      ≤ (2 * C_h / αmin + 6) * η_b + (2 / αmin) * η_g := by linarith
    _ ≤ C_stab * (η_b + η_g) := by
        nlinarith [show 2 * C_h / αmin + 6 ≤ C_stab from le_add_of_nonneg_right (by positivity),
          show 2 / αmin ≤ C_stab from le_add_of_nonneg_left (by positivity)]

/-! ### Non-Vacuity Witness -/

private lemma isAnalyticBoundOnI_const {c C : ℝ} (hc : |c| ≤ C) :
    IsAnalyticBoundOnI (fun _ ↦ c) C 1 := by
  let s : Set ℝ := Icc (0 : ℝ) 1
  have hC : 0 ≤ C := (abs_nonneg c).trans hc
  rw [isAnalyticBoundOnI_def]
  refine ⟨contDiffOn_const, fun n ↦ ?_⟩
  rcases n with _ | n
  · simpa using supNormI_le hC fun _ _ ↦ hc
  · have hzero : ∀ k : ℕ, EqOn (iteratedDerivWithin (k + 1) (fun _ : ℝ ↦ c) s) 0 s := by
      intro k; induction k with
      | zero => intro x _; simp [iteratedDerivWithin_one]
      | succ k ih => intro x hx; rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih hx)]; simp
    exact (supNormI_le le_rfl fun x hx ↦ by rw [hzero n hx, Pi.zero_apply, abs_zero]).trans
      (by positivity)

private lemma sinh_lt_mul_cosh {t : ℝ} (ht : 0 < t) : Real.sinh t < t * Real.cosh t := by
  let g : ℝ → ℝ := fun x ↦ x * Real.cosh x - Real.sinh x
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (x * Real.sinh x) x := fun x ↦
    hasDerivAt_of_eq (((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_cosh x)).fun_sub
      (Real.hasDerivAt_sinh x)) (fun _ ↦ rfl) (by ring)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ x * Real.sinh x) ht
    (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt) (fun x _ ↦ hg_deriv x)
  have hpos : 0 < c * Real.sinh c := mul_pos hc.1 (Real.sinh_pos_iff.mpr hc.1)
  have hg0 : g 0 = 0 := by simp [g]
  simp only [hg0, sub_zero] at hslope
  rw [eq_comm, div_eq_iff ht.ne'] at hslope
  have hgt : 0 < g t := hslope ▸ mul_pos hpos ht
  dsimp [g] at hgt; linarith

/-- Non-vacuity of the fourth-order BVP model: constant data $\alpha \equiv 1$, $\beta \equiv 0$,
$f \equiv 1$ satisfies `IsModelBVPData`, and for every $\varepsilon > 0$ there is an explicit
classical solution $u$ with $u(1/2) > 0$. -/
theorem modelBVP_nonvacuous :
    IsModelBVPData (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) 1 1 1 1 1 1 ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ u : ℝ → ℝ, IsModelBVPSolution ε (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) u ∧
          0 < u (1 / 2) := by
  refine ⟨?_, ?_⟩
  · rw [isModelBVPData_iff]
    refine ⟨one_pos, one_pos, one_pos, one_pos, one_pos, one_pos,
      isAnalyticBoundOnI_const (by norm_num), isAnalyticBoundOnI_const (by norm_num),
      isAnalyticBoundOnI_const (by norm_num), ⟨1, one_pos, fun _ _ ↦ le_rfl⟩, fun _ _ ↦ le_rfl⟩
  · intro ε hε
    let y : ℝ := 1 / (2 * ε)
    have hsinh_pos : 0 < Real.sinh y := Real.sinh_pos_iff.mpr (by positivity)
    let A : ℝ := 1 / (2 * (1 / ε) * Real.sinh y)
    let u : ℝ → ℝ := fun x ↦
      A * (Real.cosh ((x - 1 / 2) / ε) - Real.cosh y) + x * (1 - x) / 2
    let u₁ : ℝ → ℝ := fun x ↦ A * (1 / ε) * Real.sinh ((x - 1 / 2) / ε) + (1 / 2 - x)
    let u₂ : ℝ → ℝ := fun x ↦ A * (1 / ε) ^ 2 * Real.cosh ((x - 1 / 2) / ε) - 1
    let u₃ : ℝ → ℝ := fun x ↦ A * (1 / ε) ^ 3 * Real.sinh ((x - 1 / 2) / ε)
    let u₄ : ℝ → ℝ := fun x ↦ A * (1 / ε) ^ 4 * Real.cosh ((x - 1 / 2) / ε)
    have harg_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) / ε) (1 / ε) x := fun x ↦
      hasDerivAt_of_eq (((hasDerivAt_id' x).sub_const (1 / 2 : ℝ)).div_const ε)
        (fun _ ↦ rfl) (by simp)
    have hu_deriv : ∀ x : ℝ, HasDerivAt u (u₁ x) x := fun x ↦ by
      have hc := (Real.hasDerivAt_cosh ((x - 1 / 2) / ε)).comp x (harg_deriv x)
      have hp := ((hasDerivAt_id' x).fun_mul
        ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x))).div_const 2
      exact hasDerivAt_of_eq (((hc.sub_const (Real.cosh y)).const_mul A).fun_add hp)
        (fun _ ↦ rfl) (by dsimp [u₁]; ring)
    have hu₁_deriv : ∀ x : ℝ, HasDerivAt u₁ (u₂ x) x := fun x ↦ by
      have hs := (Real.hasDerivAt_sinh ((x - 1 / 2) / ε)).comp x (harg_deriv x)
      have hp := (hasDerivAt_const x (1 / 2 : ℝ)).fun_sub (hasDerivAt_id' x)
      exact hasDerivAt_of_eq ((hs.const_mul (A * (1 / ε))).fun_add hp)
        (fun _ ↦ rfl) (by dsimp [u₂]; ring)
    have hu₂_deriv : ∀ x : ℝ, HasDerivAt u₂ (u₃ x) x := fun x ↦
      hasDerivAt_of_eq (((Real.hasDerivAt_cosh ((x - 1 / 2) / ε)).comp x
        (harg_deriv x)).const_mul (A * (1 / ε) ^ 2) |>.sub_const 1)
        (fun _ ↦ rfl) (by dsimp [u₃]; ring)
    have hu₃_deriv : ∀ x : ℝ, HasDerivAt u₃ (u₄ x) x := fun x ↦
      hasDerivAt_of_eq (((Real.hasDerivAt_sinh ((x - 1 / 2) / ε)).comp x
        (harg_deriv x)).const_mul (A * (1 / ε) ^ 3)) (fun _ ↦ rfl) (by dsimp [u₄]; ring)
    have hu_cd : ContDiff ℝ ⊤ u := by
      have := Real.contDiff_cosh.comp (by fun_prop : ContDiff ℝ ⊤ fun x : ℝ ↦ (x - 1 / 2) / ε)
      dsimp [u]; fun_prop
    refine ⟨u, ?_, ?_⟩
    · rw [isModelBVPSolution_iff]
      have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
      have h_eq1 : deriv u = u₁ := funext fun x ↦ (hu_deriv x).deriv
      have h4_eq : ∀ x : ℝ, iteratedDeriv 4 u x = u₄ x := fun x ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
          h_eq1, funext fun t ↦ (hu₁_deriv t).deriv, funext fun t ↦ (hu₂_deriv t).deriv,
          (hu₃_deriv x).deriv]
      refine ⟨hu_cd.contDiffOn.of_le (by simp), fun x _ ↦ ?_, ?_, ?_, ?_, ?_⟩
      · rw [fourthOrderOp_def, h4_eq x,
          show (fun t : ℝ ↦ (1 : ℝ) * deriv u t) = u₁ by ext t; simp [h_eq1],
          (hu₁_deriv x).deriv]
        dsimp [u₂, u₄]; field_simp [hε.ne']; ring
      · dsimp [u]; rw [show ((0 : ℝ) - 1 / 2) / ε = -y by dsimp [y]; ring, Real.cosh_neg]; ring
      · rw [(hu_deriv 0).hasDerivWithinAt.derivWithin (hs 0 (left_mem_Icc.mpr zero_le_one))]
        dsimp [u₁, A]; rw [show ((0 : ℝ) - 1 / 2) / ε = -y by dsimp [y]; ring, Real.sinh_neg]
        field_simp [hε.ne', hsinh_pos.ne']; ring
      · dsimp [u]; rw [show ((1 : ℝ) - 1 / 2) / ε = y by dsimp [y]; ring]; ring
      · rw [(hu_deriv 1).hasDerivWithinAt.derivWithin (hs 1 (right_mem_Icc.mpr zero_le_one))]
        dsimp [u₁, A]; rw [show ((1 : ℝ) - 1 / 2) / ε = y by dsimp [y]; ring]
        field_simp [hε.ne', hsinh_pos.ne']; ring
    · let t : ℝ := y / 2
      have ht : 0 < t := by positivity
      have hcosh_2t : 1 - Real.cosh (2 * t) = -(2 * (Real.sinh t) ^ 2) := by
        rw [Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq t]
      have hu_mid : u (1 / 2) = (t * Real.cosh t - Real.sinh t) / (8 * t * Real.cosh t) := by
        dsimp [u, A]
        rw [show ((1 / 2 : ℝ) - 1 / 2) / ε = 0 by ring, Real.cosh_zero,
          show y = 2 * t by dsimp [t]; ring, Real.sinh_two_mul, hcosh_2t,
          show 1 / ε = 4 * t by dsimp [t, y]; field_simp [hε.ne']; ring]
        field_simp [ht.ne', (Real.sinh_pos_iff.mpr ht).ne', (Real.cosh_pos t).ne']; ring
      rw [hu_mid]; exact div_pos (by linarith [sinh_lt_mul_cosh ht]) (by positivity)

end

end Papers.arxiv_2311_06849
