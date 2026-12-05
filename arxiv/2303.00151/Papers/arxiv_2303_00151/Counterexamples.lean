module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaofan Pan, Manuel Pinto, Yonghui Xia,
   "Exponential trichotomy and global linearization of non-autonomous differential equations",
   arXiv:2303.00151 (v1), https://arxiv.org/abs/2303.00151. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00151.IntegrableLinearization
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Explicit Counterexamples to Printed Theorems 3.3 and 3.5

This module constructs explicit, standing-assumption-compliant counterexamples on `ℝ` and
`EuclideanSpace ℝ (Fin 2)` showing that the printed statements of Theorem 3.3
and Theorem 3.5 in `arXiv:2303.00151v1` fail as written because the growth
kernels `Δ₁(t, s)` and `Δ₂(t, s)` appear with swapped arguments `(t, s)` instead of `(s, t)` in
their integral hypotheses.

## Main declarations

* Scalar Theorem 3.3 counterexample: `Papers.arxiv_2303_00151.ce1Gen`,
  `Papers.arxiv_2303_00151.ce1Fund`, `Papers.arxiv_2303_00151.ce1Pert`,
  `Papers.arxiv_2303_00151.ce1Delta1`, `Papers.arxiv_2303_00151.ce1Delta2`,
  `Papers.arxiv_2303_00151.ce1_printed_integral1_le`,
  `Papers.arxiv_2303_00151.ce1_printed_integral2_le`,
  `Papers.arxiv_2303_00151.trichotomyConjL_ce1_zero_eq`,
  `Papers.arxiv_2303_00151.not_holder_printed_thm33_scalar`.
* Scalar Theorem 3.5 counterexample: `Papers.arxiv_2303_00151.ce2Gen`,
  `Papers.arxiv_2303_00151.ce2Fund`, `Papers.arxiv_2303_00151.ce2Bump`,
  `Papers.arxiv_2303_00151.ce2Pert`, `Papers.arxiv_2303_00151.ce2Delta1`,
  `Papers.arxiv_2303_00151.ce2Delta2`, `Papers.arxiv_2303_00151.ce2_printed_integral1_le`,
  `Papers.arxiv_2303_00151.ce2_printed_integral2_le`,
  `Papers.arxiv_2303_00151.decompConjL_ce2_eq`,
  `Papers.arxiv_2303_00151.not_holder_printed_thm35_scalar`.
* Two-dimensional lifts on `EuclideanSpace ℝ (Fin 2)`: `Papers.arxiv_2303_00151.embedFirst2`,
  `Papers.arxiv_2303_00151.not_holder_printed_thm33_euclidean2`,
  `Papers.arxiv_2303_00151.not_holder_printed_thm35_euclidean2`.

## Source correspondence

Corresponds to Chaofan Pan, Manuel Pinto, and Yonghui Xia, *Exponential trichotomy and global
linearization of non-autonomous differential equations*, `arXiv:2303.00151v1`:
* Theorem 3.3: `ce1Gen`, `ce1Fund`, `ce1Pert`, `ce1Delta1`, `ce1Delta2`,
  `not_holder_printed_thm33_scalar`, `not_holder_printed_thm33_euclidean2`.
* Theorem 3.5: `ce2Gen`, `ce2Fund`, `ce2Bump`, `ce2Pert`, `ce2Delta1`,
  `ce2Delta2`, `not_holder_printed_thm35_scalar`, `not_holder_printed_thm35_euclidean2`.

## Formalization Notes

In `arXiv:2303.00151v1`, Theorem 3.3 and Theorem 3.5 state
their integral hypotheses with `Δ₁(t, s)` and `Δ₂(t, s)` instead of `Δ₁(s, t)` and `Δ₂(s, t)`.
Both printed statements are false under all standing hypotheses; `not_holder_printed_thm33_scalar`,
`not_holder_printed_thm35_scalar`, `not_holder_printed_thm33_euclidean2`, and
`not_holder_printed_thm35_euclidean2` formalize the exact counterexamples.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2303_00151

/-! ### 1. Shared Analytic Helpers -/

section Helpers

private lemma abs_clampUnit_le_one (x : ℝ) : |max (-1 : ℝ) (min x 1)| ≤ 1 := by
  rw [abs_le]; exact ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_right x 1)⟩

private lemma abs_clampUnit_sub_le (x₁ x₂ : ℝ) :
    |max (-1 : ℝ) (min x₁ 1) - max (-1 : ℝ) (min x₂ 1)| ≤ |x₁ - x₂| := by
  have hmin : ∀ a b : ℝ, |min a 1 - min b 1| ≤ |a - b| := fun a b ↦ by
    rw [abs_le]; rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb <;>
      simp [ha, hb] <;> constructor <;>
      linarith [le_abs_self (a - b), le_abs_self (b - a), abs_sub_comm a b]
  have hmax : ∀ a b : ℝ, |max (-1) a - max (-1) b| ≤ |a - b| := fun a b ↦ by
    rw [abs_le]; rcases le_total (-1) a with ha | ha <;> rcases le_total (-1) b with hb | hb <;>
      simp [ha, hb] <;> constructor <;>
      linarith [le_abs_self (a - b), le_abs_self (b - a), abs_sub_comm a b]
  exact (hmax _ _).trans (hmin x₁ x₂)

private lemma clampUnit_eq_self {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 1) :
    max (-1 : ℝ) (min x 1) = x := by
  rw [min_eq_left hx1, max_eq_right hx0]

private lemma clampUnit_eq_one {x : ℝ} (hx1 : 1 ≤ x) :
    max (-1 : ℝ) (min x 1) = 1 := by
  rw [min_eq_right hx1, max_eq_right (by norm_num)]

private lemma ae_ite_le_exp_mul_eq_indicator {c : ℝ} (t : ℝ) :
    (fun s : ℝ ↦ if s ≤ t then Real.exp (c * (s - t)) else 0) =ᶠ[ae volume]
      fun s : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun u ↦ Real.exp (-c * u)) (t - s) := by
  have hae : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
    simp only [ae_iff, ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
  filter_upwards [hae] with s hne
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h,
      mem_Ioi.mpr (sub_pos.mpr hlt), indicator_of_mem]; congr 1; ring
  · exact absurd rfl hne
  · simp [not_le.mpr hgt, notMem_Ioi.mpr (sub_neg.mpr hgt).le]

private lemma integrable_ite_le_exp_mul {c : ℝ} (hc : 0 < c) (t : ℝ) :
    Integrable (fun s : ℝ ↦ if s ≤ t then Real.exp (c * (s - t)) else 0) volume := by
  have hg : Integrable ((Ioi (0 : ℝ)).indicator (fun u ↦ Real.exp (-c * u))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_mul_Ioi (by linarith) 0)
  exact ((Measure.measurePreserving_sub_left volume t).integrable_comp_of_integrable hg).congr
    (ae_ite_le_exp_mul_eq_indicator t).symm

private lemma integral_ite_le_exp_mul {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (∫ s : ℝ, if s ≤ t then Real.exp (c * (s - t)) else 0) = c⁻¹ := by
  rw [integral_congr_ae (ae_ite_le_exp_mul_eq_indicator t),
    integral_sub_left_eq_self (fun u : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun r ↦ Real.exp (-c * r)) u)
      volume t,
    integral_indicator measurableSet_Ioi]
  simpa using integral_exp_mul_Ioi (by linarith : -c < 0) 0

private lemma abs_le_exp_mul_of_deriv_sq_le {d d' : ℝ → ℝ} (hd : ∀ τ : ℝ, HasDerivAt d (d' τ) τ)
    {k : ℝ} (hk : ∀ τ : ℝ, 2 * d τ * d' τ ≤ 2 * k * (d τ) ^ 2) {t s : ℝ} (hts : t ≤ s) :
    |d s| ≤ Real.exp (k * (s - t)) * |d t| := by
  let g : ℝ → ℝ := fun τ ↦ Real.exp (-2 * k * (τ - t)) * (d τ) ^ 2
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g
      (Real.exp (-2 * k * (τ - t)) * (-2 * k * (d τ) ^ 2 + 2 * d τ * d' τ)) τ := fun τ ↦ by
    have he := (((hasDerivAt_id' τ).sub_const t).const_mul (-2 * k)).exp
    have hsq : HasDerivAt (fun r ↦ d r * d r) (2 * d τ * d' τ) τ :=
      ((hd τ).mul (hd τ)).congr_deriv (by ring)
    exact (he.mul (hsq.congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ sq (d r)))).congr_deriv (by ring)
  have hgs : g s ≤ g t := antitone_of_deriv_nonpos
    (fun τ ↦ (hg_deriv τ).differentiableAt) (fun τ ↦ by
      rw [(hg_deriv τ).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith [hk τ])) hts
  dsimp only [g] at hgs
  rw [sub_self, mul_zero, Real.exp_zero, one_mul] at hgs
  have hsq_le : (d s) ^ 2 ≤ (Real.exp (k * (s - t)) * |d t|) ^ 2 :=
    calc (d s) ^ 2 = Real.exp (2 * k * (s - t)) * (Real.exp (-2 * k * (s - t)) * (d s) ^ 2) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ ≤ Real.exp (2 * k * (s - t)) * (d t) ^ 2 :=
          mul_le_mul_of_nonneg_left hgs (Real.exp_nonneg _)
      _ = (Real.exp (k * (s - t)) * |d t|) ^ 2 := by
          rw [mul_pow, sq_abs, sq (Real.exp _), ← Real.exp_add]; ring_nf
  have hrhs_nn : 0 ≤ Real.exp (k * (s - t)) * |d t| := mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)
  nlinarith [abs_nonneg (d s), sq_abs (d s)]

private lemma abs_le_exp_mul_of_deriv_sq_ge {d d' : ℝ → ℝ} (hd : ∀ τ : ℝ, HasDerivAt d (d' τ) τ)
    {k : ℝ} (hk : ∀ τ : ℝ, -2 * k * (d τ) ^ 2 ≤ 2 * d τ * d' τ) {t s : ℝ} (hst : s ≤ t) :
    |d s| ≤ Real.exp (k * (t - s)) * |d t| := by
  have hb := abs_le_exp_mul_of_deriv_sq_le (d := fun τ ↦ d (-τ)) (d' := fun τ ↦ -d' (-τ))
    (fun τ ↦ ((hd (-τ)).scomp τ (hasDerivAt_neg τ)).congr_deriv (by ring)) (k := k)
    (fun τ ↦ by linarith [hk (-τ)]) (neg_le_neg hst)
  rw [neg_neg, neg_neg, show -s - -t = t - s by ring] at hb
  exact hb

private lemma nonlinearFlow_zero_eq_zero {A : ℝ → ℝ →L[ℝ] ℝ} {f : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hA : Continuous A) (hf : Continuous (Function.uncurry f))
    (hφ_loc : LocallyIntegrable φ volume) (hφ_nn : ∀ t, 0 ≤ φ t)
    (hlip : ∀ t x₁ x₂, ‖f t x₁ - f t x₂‖ ≤ φ t * ‖x₁ - x₂‖)
    (hf0 : ∀ t, f t 0 = 0) (s t : ℝ) :
    nonlinearFlow A f s t 0 = 0 :=
  (eq_nonlinearFlow_of_isNonlinearSol (x := fun _ : ℝ ↦ (0 : ℝ)) hA hf hφ_loc hφ_nn hlip
    (fun τ ↦ by simpa [hf0 τ] using hasDerivAt_const τ (0 : ℝ)) s t).symm

end Helpers

/-! ### 2. Counterexample 1: Printed Theorem 3.3 on `ℝ` -/

section Counterexample1Scalar

/-- Linear generator `A(t) = -id` on `ℝ` for Counterexample 1 (`y' = -y`). -/
@[expose] def ce1Gen (_ : ℝ) : ℝ →L[ℝ] ℝ :=
  -ContinuousLinearMap.id ℝ ℝ

@[simp]
lemma ce1Gen_apply (t x : ℝ) : ce1Gen t x = -x := rfl

/-- Fundamental operator `U(t) x = e^{-t} x` on `ℝ` for `y' = -y`. -/
@[expose] noncomputable def ce1Fund (t : ℝ) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    (Real.exp (-t) • ContinuousLinearMap.id ℝ ℝ)
    (Real.exp t • ContinuousLinearMap.id ℝ ℝ)
    (fun x ↦ by simp [← mul_assoc, ← Real.exp_add])
    (fun x ↦ by simp [← mul_assoc, ← Real.exp_add])

@[simp]
lemma ce1Fund_apply (t x : ℝ) : ce1Fund t x = Real.exp (-t) * x := rfl

@[simp]
lemma ce1Fund_symm_apply (t x : ℝ) : (ce1Fund t).symm x = Real.exp t * x := rfl

/-- Continuity of `ce1Gen`. -/
theorem continuous_ce1Gen : Continuous ce1Gen := continuous_const

/-- `ce1Fund` is a fundamental operator for `ce1Gen`. -/
theorem isFundamentalOperator_ce1Fund : IsFundamentalOperator ce1Gen ce1Fund := fun t ↦ by
  have he : HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t :=
    ((hasDerivAt_neg t).exp).congr_deriv (by ring)
  refine (he.smul_const (ContinuousLinearMap.id ℝ ℝ)).congr_deriv ?_
  ext; simp [ce1Gen_apply]

/-- `y' = -y` admits an exponential trichotomy (`P = 1`, `Q = 0`, `β = 1`, `α = 1`). -/
theorem isExpTrichotomyWith_ce1 : IsExpTrichotomyWith ce1Gen ce1Fund 1 0 1 1 := by
  have hprop : ∀ s t : ℝ,
      ‖(ce1Fund t : ℝ →L[ℝ] ℝ) * 1 * ((ce1Fund s).symm : ℝ →L[ℝ] ℝ)‖ = Real.exp (s - t) := by
    intro s t
    have hop : (ce1Fund t : ℝ →L[ℝ] ℝ) * 1 * ((ce1Fund s).symm : ℝ →L[ℝ] ℝ) =
        Real.exp (s - t) • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [ContinuousLinearMap.mul_def, ← Real.exp_add, sub_eq_add_neg, add_comm]
    rw [hop, norm_smul, ContinuousLinearMap.norm_id, mul_one,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine ⟨isFundamentalOperator_ce1Fund, IsIdempotentElem.one, IsIdempotentElem.zero,
    le_rfl, zero_lt_one, by simp, by simp, ?_, ?_, ?_, ?_⟩
  · intro s t _ hst; rw [hprop, one_mul]; exact Real.exp_le_exp.mpr (by linarith)
  · intro s t _ _; simp only [sub_self, mul_zero, zero_mul, norm_zero]; positivity
  · intro s t _ _; simp only [mul_zero, zero_mul, norm_zero]; positivity
  · intro s t hst _; rw [sub_zero, hprop, one_mul]; exact Real.exp_le_exp.mpr (by linarith)

/-- Exact formula for `trichotomyGreen ce1Fund 1 0 t s`. -/
theorem trichotomyGreen_ce1 (t s : ℝ) :
    trichotomyGreen ce1Fund 1 0 t s =
      if s ≤ t then Real.exp (s - t) • ContinuousLinearMap.id ℝ ℝ else 0 := by
  rw [trichotomyGreen_def]
  split_ifs <;> try simp only [sub_zero, sub_self, mul_zero, zero_mul, neg_zero]
  all_goals (ext; simp [ContinuousLinearMap.mul_def, ← Real.exp_add, sub_eq_add_neg, add_comm])

/-- Exact operator norm of `trichotomyGreen ce1Fund 1 0 t s`. -/
theorem norm_trichotomyGreen_ce1 (t s : ℝ) :
    ‖trichotomyGreen ce1Fund 1 0 t s‖ = if s ≤ t then Real.exp (s - t) else 0 := by
  rw [trichotomyGreen_ce1]
  split_ifs
  · rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg (Real.exp_nonneg _)]
  · exact norm_zero

/-- Saturated scalar nonlinearity `f(t, x) = (1 / 4) max(-1, min(x, 1))` for Counterexample 1. -/
@[expose] noncomputable def ce1Pert (_ x : ℝ) : ℝ :=
  (1 / 4 : ℝ) * max (-1 : ℝ) (min x 1)

@[simp]
lemma ce1Pert_apply (t x : ℝ) : ce1Pert t x = (1 / 4 : ℝ) * max (-1 : ℝ) (min x 1) := rfl

/-- Joint continuity of `ce1Pert`. -/
theorem continuous_ce1Pert : Continuous (Function.uncurry ce1Pert) :=
  continuous_const.mul (continuous_const.max (continuous_snd.min continuous_const))

/-- Uniform bound `‖ce1Pert t x‖ ≤ 1 / 4`. -/
theorem norm_ce1Pert_le (t x : ℝ) : ‖ce1Pert t x‖ ≤ 1 / 4 := by
  rw [ce1Pert_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  linarith [abs_clampUnit_le_one x]

/-- Global Lipschitz bound `‖ce1Pert t x₁ - ce1Pert t x₂‖ ≤ (1 / 4) * ‖x₁ - x₂‖`. -/
theorem norm_ce1Pert_sub_le (t x₁ x₂ : ℝ) :
    ‖ce1Pert t x₁ - ce1Pert t x₂‖ ≤ (1 / 4 : ℝ) * ‖x₁ - x₂‖ := by
  rw [ce1Pert_apply, ce1Pert_apply, ← mul_sub, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_clampUnit_sub_le x₁ x₂) (by norm_num)

/-- Linear growth kernel `Δ₁(t, s) = e^{s - t}` for Counterexample 1. -/
@[expose] noncomputable def ce1Delta1 (t s : ℝ) : ℝ :=
  Real.exp (s - t)

@[simp]
lemma ce1Delta1_apply (t s : ℝ) : ce1Delta1 t s = Real.exp (s - t) := rfl

/-- Positivity of `ce1Delta1`. -/
theorem ce1Delta1_pos (t s : ℝ) : 0 < ce1Delta1 t s := Real.exp_pos _

/-- Joint continuity of `ce1Delta1`. -/
theorem continuous_ce1Delta1 : Continuous (Function.uncurry ce1Delta1) :=
  Real.continuous_exp.comp (continuous_snd.sub continuous_fst)

/-- Linear flow Lipschitz bound `‖y(s, t, y₁) - y(s, t, y₂)‖ ≤ Δ₁(s, t) ‖y₁ - y₂‖`. -/
theorem norm_linearFlow_ce1_sub_le (t s y₁ y₂ : ℝ) :
    ‖linearFlow ce1Gen s t y₁ - linearFlow ce1Gen s t y₂‖ ≤ ce1Delta1 s t * ‖y₁ - y₂‖ := by
  have hflow : ∀ y : ℝ, linearFlow ce1Gen s t y = Real.exp (t - s) * y := fun y ↦ by
    rw [linearFlow_eq_fundamental continuous_ce1Gen isFundamentalOperator_ce1Fund s t y,
      ce1Fund_apply, ce1Fund_symm_apply, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hflow y₁, hflow y₂, ← mul_sub, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _), Real.norm_eq_abs, ce1Delta1_apply]

/-- Nonlinear growth kernel `Δ₂(t, s)` for Counterexample 1. -/
@[expose] noncomputable def ce1Delta2 (t s : ℝ) : ℝ :=
  if s ≤ t then Real.exp ((3 / 4 : ℝ) * (s - t)) else Real.exp ((5 / 4 : ℝ) * (s - t))

lemma ce1Delta2_def (t s : ℝ) :
    ce1Delta2 t s =
      if s ≤ t then Real.exp ((3 / 4 : ℝ) * (s - t)) else Real.exp ((5 / 4 : ℝ) * (s - t)) := rfl

/-- Positivity of `ce1Delta2`. -/
theorem ce1Delta2_pos (t s : ℝ) : 0 < ce1Delta2 t s := by
  rw [ce1Delta2_def]; split_ifs <;> exact Real.exp_pos _

/-- Joint continuity of `ce1Delta2`. -/
theorem continuous_ce1Delta2 : Continuous (Function.uncurry ce1Delta2) := by
  have heq : Function.uncurry ce1Delta2 = fun p : ℝ × ℝ ↦
      if p.2 ≤ p.1 then Real.exp ((3 / 4 : ℝ) * (p.2 - p.1))
      else Real.exp ((5 / 4 : ℝ) * (p.2 - p.1)) := rfl
  rw [heq]
  exact Continuous.if (fun p hp ↦ by
    have hpt : p.2 = p.1 := le_antisymm (frontier_le_subset_eq continuous_snd continuous_fst hp).le
      (frontier_le_subset_eq continuous_snd continuous_fst hp).ge
    simp [hpt])
    (Real.continuous_exp.comp (continuous_const.mul (continuous_snd.sub continuous_fst)))
    (Real.continuous_exp.comp (continuous_const.mul (continuous_snd.sub continuous_fst)))

/-- Nonlinear flow Lipschitz bound `‖x(s, t, x₁) - x(s, t, x₂)‖ ≤ Δ₂(s, t) ‖x₁ - x₂‖`. -/
theorem norm_nonlinearFlow_ce1_sub_le (t s x₁ x₂ : ℝ) :
    ‖nonlinearFlow ce1Gen ce1Pert s t x₁ - nonlinearFlow ce1Gen ce1Pert s t x₂‖ ≤
      ce1Delta2 s t * ‖x₁ - x₂‖ := by
  let u₁ : ℝ → ℝ := fun τ ↦ nonlinearFlow ce1Gen ce1Pert τ t x₁
  let u₂ : ℝ → ℝ := fun τ ↦ nonlinearFlow ce1Gen ce1Pert τ t x₂
  let d : ℝ → ℝ := fun τ ↦ u₁ τ - u₂ τ
  let d' : ℝ → ℝ := fun τ ↦ -d τ + (ce1Pert τ (u₁ τ) - ce1Pert τ (u₂ τ))
  have hd : ∀ τ : ℝ, HasDerivAt d (d' τ) τ := fun τ ↦ by
    have h1 := hasDerivAt_nonlinearFlow continuous_ce1Gen continuous_ce1Pert
      (locallyIntegrable_const _) (fun _ ↦ by norm_num) norm_ce1Pert_sub_le τ t x₁
    have h2 := hasDerivAt_nonlinearFlow continuous_ce1Gen continuous_ce1Pert
      (locallyIntegrable_const _) (fun _ ↦ by norm_num) norm_ce1Pert_sub_le τ t x₂
    exact (h1.sub h2).congr_deriv (by dsimp [d, d', ce1Gen_apply]; ring)
  have hprod_abs : ∀ τ : ℝ,
      |d τ * (ce1Pert τ (u₁ τ) - ce1Pert τ (u₂ τ))| ≤ (1 / 4 : ℝ) * (d τ) ^ 2 := fun τ ↦ by
      have hlip : |ce1Pert τ (u₁ τ) - ce1Pert τ (u₂ τ)| ≤ (1 / 4 : ℝ) * |d τ| := by
        simpa [Real.norm_eq_abs, d] using norm_ce1Pert_sub_le τ (u₁ τ) (u₂ τ)
      calc |d τ * (ce1Pert τ (u₁ τ) - ce1Pert τ (u₂ τ))|
        _ = |d τ| * |ce1Pert τ (u₁ τ) - ce1Pert τ (u₂ τ)| := abs_mul _ _
        _ ≤ |d τ| * ((1 / 4 : ℝ) * |d τ|) := mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
        _ = (1 / 4 : ℝ) * (d τ) ^ 2 := by ring_nf; rw [sq_abs]
  have hdt : |d t| = ‖x₁ - x₂‖ := by simp [d, u₁, u₂, nonlinearFlow_self, Real.norm_eq_abs]
  rw [ce1Delta2_def, Real.norm_eq_abs]; change |d s| ≤ _
  rcases le_total t s with hts | hst
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hts h, ← hdt]
    have hb := abs_le_exp_mul_of_deriv_sq_le hd (k := -(3 / 4 : ℝ)) (fun τ ↦ by
      have h := (abs_le.mp (hprod_abs τ)).2; dsimp only [d, d'] at h ⊢; linarith) hts
    rwa [show -(3 / 4 : ℝ) * (s - t) = (3 / 4 : ℝ) * (t - s) by ring] at hb
  · rcases eq_or_lt_of_le hst with rfl | hlt
    · simp [hdt]
    · rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hlt), ← hdt]
      exact abs_le_exp_mul_of_deriv_sq_ge hd (k := (5 / 4 : ℝ)) (fun τ ↦ by
        have h := (abs_le.mp (hprod_abs τ)).1; dsimp only [d, d'] at h ⊢; linarith) hst

/-- First unswapped integral hypothesis of printed Theorem 3.3 holds for Counterexample 1. -/
theorem ce1_printed_integral1_le (t : ℝ) :
    (1 / 2 : ℝ) * ∫ s : ℝ, ‖trichotomyGreen ce1Fund 1 0 t s‖ * (ce1Delta1 t s) ^ (7 / 8 : ℝ) ≤
      (1 : ℝ) / (1 + 1) := by
  have heq : (fun s : ℝ ↦ ‖trichotomyGreen ce1Fund 1 0 t s‖ * (ce1Delta1 t s) ^ (7 / 8 : ℝ)) =
      fun s : ℝ ↦ if s ≤ t then Real.exp ((15 / 8 : ℝ) * (s - t)) else 0 := by
    funext s; rw [norm_trichotomyGreen_ce1, ce1Delta1_apply]
    split_ifs
    · rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
    · exact zero_mul _
  rw [heq, integral_ite_le_exp_mul (by norm_num : (0 : ℝ) < 15 / 8) t]; norm_num

/-- Second unswapped integral hypothesis of printed Theorem 3.3 holds for Counterexample 1. -/
theorem ce1_printed_integral2_le (t : ℝ) :
    (1 / 2 : ℝ) * ∫ s : ℝ, ‖trichotomyGreen ce1Fund 1 0 t s‖ * (ce1Delta2 t s) ^ (7 / 8 : ℝ) ≤
      (1 : ℝ) / (1 + 1) := by
  have heq : (fun s : ℝ ↦ ‖trichotomyGreen ce1Fund 1 0 t s‖ * (ce1Delta2 t s) ^ (7 / 8 : ℝ)) =
      fun s : ℝ ↦ if s ≤ t then Real.exp ((53 / 32 : ℝ) * (s - t)) else 0 := by
    funext s; rw [norm_trichotomyGreen_ce1, ce1Delta2_def]
    split_ifs with hst
    · rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
    · exact zero_mul _
  rw [heq, integral_ite_le_exp_mul (by norm_num : (0 : ℝ) < 53 / 32) t]; norm_num

private noncomputable def ce1SwitchTime (x : ℝ) : ℝ :=
  (4 / 3 : ℝ) * Real.log x

private noncomputable def ce1ExplicitSol (x s : ℝ) : ℝ :=
  if ce1SwitchTime x ≤ s then x * Real.exp (-(3 / 4 : ℝ) * s)
  else 1 / 4 + (3 / 4 : ℝ) * Real.exp (ce1SwitchTime x - s)

private lemma ce1SwitchTime_neg {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : ce1SwitchTime x < 0 := by
  have hlog := Real.log_neg hx0 hx1; dsimp only [ce1SwitchTime]; linarith

private lemma ce1ExplicitSol_at_switch {x : ℝ} (hx0 : 0 < x) :
    x * Real.exp (-(3 / 4 : ℝ) * ce1SwitchTime x) = 1 := by
  have hexp : Real.exp (-(3 / 4 : ℝ) * ce1SwitchTime x) = Real.exp (-Real.log x) := by
    dsimp only [ce1SwitchTime]; congr 1; ring
  rw [hexp, Real.exp_neg, Real.exp_log hx0, mul_inv_cancel₀ hx0.ne']

private lemma isNonlinearSol_ce1ExplicitSol {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    IsNonlinearSol ce1Gen ce1Pert (ce1ExplicitSol x) := by
  set T₀ := ce1SwitchTime x
  have hT₀_val : x * Real.exp (-(3 / 4 : ℝ) * T₀) = 1 := ce1ExplicitSol_at_switch hx0
  have hR : ∀ s : ℝ, HasDerivAt (fun τ ↦ x * Real.exp (-(3 / 4 : ℝ) * τ))
      (-(3 / 4 : ℝ) * (x * Real.exp (-(3 / 4 : ℝ) * s))) s := fun s ↦
    ((((hasDerivAt_id' s).const_mul (-(3 / 4 : ℝ))).exp).const_mul x).congr_deriv (by ring)
  have hL : ∀ s : ℝ, HasDerivAt (fun τ ↦ 1 / 4 + (3 / 4 : ℝ) * Real.exp (T₀ - τ))
      (-(3 / 4 : ℝ) * Real.exp (T₀ - s)) s := fun s ↦
    (((((hasDerivAt_id' s).const_sub T₀).exp).const_mul (3 / 4 : ℝ)).const_add
      (1 / 4 : ℝ)).congr_deriv (by ring)
  intro s
  rcases lt_trichotomy s T₀ with hlt | rfl | hgt
  · have hge1 : 1 ≤ 1 / 4 + (3 / 4 : ℝ) * Real.exp (T₀ - s) := by
      linarith [Real.one_le_exp (by linarith : 0 ≤ T₀ - s)]
    refine ((hL s).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hlt] with τ hτ; simp [ce1ExplicitSol, T₀, not_le.mpr hτ])
      ).congr_deriv ?_
    have hval : ce1ExplicitSol x s = 1 / 4 + (3 / 4 : ℝ) * Real.exp (T₀ - s) := by
      simp [ce1ExplicitSol, T₀, not_le.mpr hlt]
    rw [ce1Gen_apply, ce1Pert_apply, hval, clampUnit_eq_one hge1]; ring
  · have hval_T₀ : ce1ExplicitSol x T₀ = 1 := by
      dsimp only [ce1ExplicitSol]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; exact hT₀_val
    have hd_within_R : HasDerivWithinAt (ce1ExplicitSol x) (-(3 / 4 : ℝ)) (Ici T₀) T₀ := by
      have hw := (hR T₀).hasDerivWithinAt (s := Ici T₀); rw [hT₀_val, mul_one] at hw
      exact hw.congr (fun τ hτ ↦ by
        dsimp only [ce1ExplicitSol]; exact ite_eq_left_iff.mpr fun h ↦ absurd hτ h)
        (by dsimp only [ce1ExplicitSol]; exact ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h)
    have hd_within_L : HasDerivWithinAt (ce1ExplicitSol x) (-(3 / 4 : ℝ)) (Iic T₀) T₀ := by
      have hw := (hL T₀).hasDerivWithinAt (s := Iic T₀); rw [sub_self, Real.exp_zero, mul_one] at hw
      refine hw.congr (fun τ hτ ↦ ?_) (by rw [hval_T₀, sub_self, Real.exp_zero]; norm_num)
      rcases eq_or_lt_of_le hτ with rfl | hlt
      · rw [hval_T₀, sub_self, Real.exp_zero]; norm_num
      · dsimp only [ce1ExplicitSol]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)
    have hd_univ := hd_within_L.union hd_within_R
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hd_univ
    refine hd_univ.congr_deriv ?_
    rw [ce1Gen_apply, ce1Pert_apply, hval_T₀, clampUnit_eq_one le_rfl]; norm_num
  · have hpos : 0 < x * Real.exp (-(3 / 4 : ℝ) * s) := mul_pos hx0 (Real.exp_pos _)
    have hle1 : x * Real.exp (-(3 / 4 : ℝ) * s) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx0.le).trans_eq hT₀_val
    refine ((hR s).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hgt] with τ hτ; simp [ce1ExplicitSol, T₀, hτ.le])).congr_deriv ?_
    have hval : ce1ExplicitSol x s = x * Real.exp (-(3 / 4 : ℝ) * s) := by
      simp [ce1ExplicitSol, T₀, hgt.le]
    rw [ce1Gen_apply, ce1Pert_apply, hval, clampUnit_eq_self (by linarith) hle1]; ring

/-- Exact closed-form evaluation `ℒ(0, x) = (3 / 4) x^{4 / 3}` for `0 < x < 1` in
Counterexample 1. -/
theorem trichotomyConjL_ce1_zero_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    trichotomyConjL ce1Fund 1 0 ce1Gen ce1Pert 0 x = (3 / 4 : ℝ) * x ^ (4 / 3 : ℝ) := by
  set T₀ := ce1SwitchTime x
  have hT₀_neg : T₀ < 0 := ce1SwitchTime_neg hx0 hx1
  have hT₀_val : x * Real.exp (-(3 / 4 : ℝ) * T₀) = 1 := ce1ExplicitSol_at_switch hx0
  have hsol_init : ce1ExplicitSol x 0 = x := by simp [ce1ExplicitSol, T₀, hT₀_neg.le]
  have hflow_eq : ∀ s : ℝ, nonlinearFlow ce1Gen ce1Pert s 0 x = ce1ExplicitSol x s := fun s ↦ by
    have h := (eq_nonlinearFlow_of_isNonlinearSol continuous_ce1Gen continuous_ce1Pert
      (locallyIntegrable_const _) (fun _ ↦ by norm_num) norm_ce1Pert_sub_le
      (isNonlinearSol_ce1ExplicitSol hx0 hx1) s 0).symm
    rwa [hsol_init] at h
  let g₁ : ℝ → ℝ := fun s ↦ if s < T₀ then (1 / 4 : ℝ) * Real.exp s else 0
  let g₂ : ℝ → ℝ := fun s ↦
    if T₀ ≤ s ∧ s ≤ 0 then (1 / 4 : ℝ) * x * Real.exp ((1 / 4 : ℝ) * s) else 0
  have hae_ne : ∀ᵐ s : ℝ ∂volume, s ≠ T₀ := by
    simp only [ae_iff, ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
  have haeg₁ : g₁ =ᶠ[ae volume] fun s : ℝ ↦
      ((1 / 4 : ℝ) * Real.exp T₀) * (if s ≤ T₀ then Real.exp (1 * (s - T₀)) else 0) := by
    filter_upwards [hae_ne] with s hne
    rcases lt_trichotomy s T₀ with hlt | rfl | hgt
    · simp only [g₁, ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
      rw [show Real.exp s = Real.exp T₀ * Real.exp (1 * (s - T₀)) by
        rw [← Real.exp_add]; congr 1; ring]; ring
    · exact absurd rfl hne
    · simp [g₁, not_lt.mpr hgt.le, not_le.mpr hgt]
  have hg₁_int : Integrable g₁ volume :=
    ((integrable_ite_le_exp_mul zero_lt_one T₀).const_mul ((1 / 4 : ℝ) * Real.exp T₀)).congr
      haeg₁.symm
  have hg₂_int : Integrable g₂ volume := by
    have heq : g₂ = (Icc T₀ 0).indicator
        (fun s : ℝ ↦ (1 / 4 : ℝ) * x * Real.exp ((1 / 4 : ℝ) * s)) := by
      funext s; simp [g₂, Set.indicator_apply]
    rw [heq]; exact (integrable_indicator_iff measurableSet_Icc).mpr
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn.integrableOn_Icc)
  have hsum_eq : (fun s : ℝ ↦ trichotomyGreen ce1Fund 1 0 0 s
      (ce1Pert s (nonlinearFlow ce1Gen ce1Pert s 0 x))) = fun s : ℝ ↦ g₁ s + g₂ s := by
    funext s; rw [trichotomyGreen_ce1, hflow_eq s]
    by_cases hst : s ≤ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hst h]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, sub_zero]
      by_cases hsT : s < T₀
      · have hge1 : 1 ≤ ce1ExplicitSol x s := by
          dsimp only [ce1ExplicitSol]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hsT)]
          linarith [Real.one_le_exp (by linarith : 0 ≤ T₀ - s)]
        simp only [g₁, g₂, ite_eq_left_iff.mpr fun h ↦ absurd hsT h,
          ite_eq_right_iff.mpr fun h : T₀ ≤ s ∧ s ≤ 0 ↦ absurd h.1 (not_le.mpr hsT),
          add_zero, ce1Pert_apply, clampUnit_eq_one hge1]; ring
      · push Not at hsT
        have hsol_s : ce1ExplicitSol x s = x * Real.exp (-(3 / 4 : ℝ) * s) :=
          ite_eq_left_iff.mpr fun h ↦ absurd hsT h
        have hpos : 0 < ce1ExplicitSol x s := hsol_s ▸ mul_pos hx0 (Real.exp_pos _)
        have hle1 : ce1ExplicitSol x s ≤ 1 := by
          rw [hsol_s]; exact (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith)) hx0.le).trans_eq hT₀_val
        rw [show g₁ s = 0 from ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hsT),
          show g₂ s = (1 / 4 : ℝ) * x * Real.exp ((1 / 4 : ℝ) * s) from
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hsT, hst⟩ h,
          zero_add, ce1Pert_apply, clampUnit_eq_self (by linarith) hle1, hsol_s]
        have hexp : Real.exp s * Real.exp (-(3 / 4 : ℝ) * s) = Real.exp ((1 / 4 : ℝ) * s) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith [show Real.exp s * ((1 / 4 : ℝ) * (x * Real.exp (-(3 / 4 : ℝ) * s))) =
          (1 / 4 : ℝ) * x * (Real.exp s * Real.exp (-(3 / 4 : ℝ) * s)) by ring,
          congrArg ((1 / 4 : ℝ) * x * ·) hexp]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hst, zero_apply]; push Not at hst
      simp [g₁, g₂, not_lt.mpr (hT₀_neg.trans hst).le, not_le.mpr hst]
  have hint1 : ∫ s : ℝ, g₁ s = (1 / 4 : ℝ) * x ^ (4 / 3 : ℝ) := by
    rw [integral_congr_ae haeg₁, integral_const_mul,
      integral_ite_le_exp_mul zero_lt_one T₀, inv_one, mul_one, Real.rpow_def_of_pos hx0]
    dsimp only [T₀, ce1SwitchTime]; congr 2; ring
  have hint2 : ∫ s : ℝ, g₂ s = x - x ^ (4 / 3 : ℝ) := by
    have hae : g₂ =ᶠ[ae volume]
        (Ioc T₀ 0).indicator (fun s : ℝ ↦ (1 / 4 : ℝ) * x * Real.exp ((1 / 4 : ℝ) * s)) := by
      filter_upwards [hae_ne] with s hne
      by_cases hle0 : s ≤ 0
      · rcases lt_trichotomy s T₀ with hlt | rfl | hgt
        · simp [g₂, not_le.mpr hlt, not_lt.mpr hlt.le]
        · exact absurd rfl hne
        · simp [g₂, hgt.le, hle0, hgt]
      · push Not at hle0; simp [g₂, not_le.mpr hle0]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hT₀_neg.le]
    have hd : ∀ s ∈ uIcc T₀ 0, HasDerivAt (fun τ ↦ x * Real.exp ((1 / 4 : ℝ) * τ))
        ((1 / 4 : ℝ) * x * Real.exp ((1 / 4 : ℝ) * s)) s := fun s _ ↦
      ((((hasDerivAt_id' s).const_mul (1 / 4 : ℝ)).exp).const_mul x).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable (μ := volume) T₀ 0)]
    simp only [mul_zero, Real.exp_zero, mul_one]
    have hpow : x * Real.exp ((1 / 4 : ℝ) * T₀) = x ^ (4 / 3 : ℝ) := by
      rw [Real.rpow_def_of_pos hx0]
      conv_lhs => rw [← Real.exp_log hx0, ← Real.exp_add]
      dsimp only [T₀, ce1SwitchTime]; congr 1; ring
    rw [hpow]
  rw [trichotomyConjL_apply, hsum_eq, integral_add hg₁_int hg₂_int, hint1, hint2]; ring

/-- Counterexample 1: Printed Theorem 3.3 fails on `ℝ` when its integral
hypotheses use unswapped `Δ₁(t, s)` and `Δ₂(t, s)`. -/
theorem not_holder_printed_thm33_scalar :
    ∃ y₁ y₂ : ℝ, ‖y₁ - y₂‖ < 1 ∧
      ¬ (‖trichotomyConjH continuous_ce1Gen isExpTrichotomyWith_ce1 continuous_ce1Pert
            norm_ce1Pert_le norm_ce1Pert_sub_le (by norm_num) 0 y₁ -
          trichotomyConjH continuous_ce1Gen isExpTrichotomyWith_ce1 continuous_ce1Pert
            norm_ce1Pert_le norm_ce1Pert_sub_le (by norm_num) 0 y₂‖ ≤
        (1 + 1) * ‖y₁ - y₂‖ ^ (7 / 8 : ℝ)) := by
  let x₀ : ℝ := (2 : ℝ) ^ (-12 : ℝ)
  have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos zero_lt_two _
  have hx₀_lt1 : x₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  let L := trichotomyConjL ce1Fund 1 0 ce1Gen ce1Pert
  let H := trichotomyConjH continuous_ce1Gen isExpTrichotomyWith_ce1 continuous_ce1Pert
    norm_ce1Pert_le norm_ce1Pert_sub_le (by norm_num)
  have heqPair : IsEquivalentFunctionPair ce1Gen ce1Pert L H :=
    isEquivalentFunctionPair_trichotomyConj continuous_ce1Gen isExpTrichotomyWith_ce1
      continuous_ce1Pert norm_ce1Pert_le norm_ce1Pert_sub_le (by norm_num)
  have hL0 : L 0 0 = 0 := by
    simp [L, trichotomyConjL_apply, nonlinearFlow_zero_eq_zero continuous_ce1Gen
      continuous_ce1Pert (locallyIntegrable_const _) (fun _ ↦ by norm_num) norm_ce1Pert_sub_le
      (fun _ ↦ by simp [ce1Pert_apply]), ce1Pert_apply]
  have hLx₀ : L 0 x₀ = (3 / 4 : ℝ) * (2 : ℝ) ^ (-16 : ℝ) := by
    dsimp only [L]; rw [trichotomyConjL_ce1_zero_eq hx₀_pos hx₀_lt1]; dsimp only [x₀]
    rw [← Real.rpow_mul zero_le_two]; norm_num
  refine ⟨L 0 x₀, 0, ?_, ?_⟩
  · rw [sub_zero, hLx₀, Real.norm_eq_abs,
      abs_of_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos zero_lt_two _))]
    linarith [Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num : (-16 : ℝ) < 0)]
  · have hH_y : H 0 (L 0 x₀) = x₀ := (heqPair.1 0).2.2.1 x₀
    have hH_0 : H 0 0 = 0 := by have h1 : H 0 (L 0 0) = 0 := (heqPair.1 0).2.2.1 0; rwa [hL0] at h1
    change ¬ (‖H 0 (L 0 x₀) - H 0 0‖ ≤ (1 + 1) * ‖L 0 x₀ - 0‖ ^ (7 / 8 : ℝ))
    rw [hH_y, hH_0, sub_zero, sub_zero, hLx₀, Real.norm_eq_abs, abs_of_pos hx₀_pos,
      Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos zero_lt_two _))]
    have hy_le : (3 / 4 : ℝ) * (2 : ℝ) ^ (-16 : ℝ) ≤ (2 : ℝ) ^ (-16 : ℝ) := by
      linarith [Real.rpow_pos_of_pos zero_lt_two (-16 : ℝ)]
    have hrpow_le : ((3 / 4 : ℝ) * (2 : ℝ) ^ (-16 : ℝ)) ^ (7 / 8 : ℝ) ≤ (2 : ℝ) ^ (-14 : ℝ) :=
      (Real.rpow_le_rpow (by positivity) hy_le (by norm_num)).trans_eq
        (by rw [← Real.rpow_mul zero_le_two]; norm_num)
    have h2_mul : (1 + 1 : ℝ) * (2 : ℝ) ^ (-14 : ℝ) = (2 : ℝ) ^ (-13 : ℝ) := by
      rw [show (1 + 1 : ℝ) = (2 : ℝ) ^ (1 : ℝ) by norm_num, ← Real.rpow_add zero_lt_two]; norm_num
    have hstrict : (2 : ℝ) ^ (-13 : ℝ) < (2 : ℝ) ^ (-12 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
    intro hle
    linarith [(hle.trans (mul_le_mul_of_nonneg_left hrpow_le (by norm_num))).trans_eq h2_mul]

end Counterexample1Scalar

/-! ### 3. Counterexample 2: Printed Theorem 3.5 on `ℝ` -/

section Counterexample2Scalar

/-- Scaling constant `K = 1000` for Counterexample 2. -/
@[expose] def ce2K : ℝ := 1000

/-- Linear generator `A(t) = (-K tanh(K t)) • id` on `ℝ` for Counterexample 2. -/
@[expose] noncomputable def ce2Gen (t : ℝ) : ℝ →L[ℝ] ℝ :=
  (-ce2K * Real.tanh (ce2K * t)) • ContinuousLinearMap.id ℝ ℝ

@[simp]
lemma ce2Gen_apply (t x : ℝ) : ce2Gen t x = (-ce2K * Real.tanh (ce2K * t)) * x := rfl

/-- Fundamental operator `U(t) = (cosh(K t))⁻¹ • id` on `ℝ` for Counterexample 2. -/
@[expose] noncomputable def ce2Fund (t : ℝ) : ℝ ≃L[ℝ] ℝ := negTanhFund (ce2K * t)

lemma ce2Fund_def (t : ℝ) : ce2Fund t = negTanhFund (ce2K * t) := rfl

@[simp]
lemma ce2Fund_apply (t x : ℝ) : ce2Fund t x = (Real.cosh (ce2K * t))⁻¹ * x := rfl

@[simp]
lemma ce2Fund_symm_apply (t x : ℝ) : (ce2Fund t).symm x = Real.cosh (ce2K * t) * x := rfl

/-- Continuity of `ce2Gen`. -/
theorem continuous_ce2Gen : Continuous ce2Gen :=
  (continuous_const.mul (Real.continuous_tanh.comp
    (continuous_const.mul continuous_id))).smul continuous_const

/-- `ce2Fund` is a fundamental operator for `ce2Gen`. -/
theorem isFundamentalOperator_ce2Fund : IsFundamentalOperator ce2Gen ce2Fund := fun t ↦ by
  have h2 := (TauCeti.hasDerivAt_inv_cosh_smul (ContinuousLinearMap.id ℝ ℝ) (ce2K * t)).scomp t
    ((hasDerivAt_id' t).const_mul ce2K)
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  ext; simp [ce2Fund_def, ce2Gen_apply]; ring

/-- `y' = -K tanh(K t) y` admits an exponential trichotomy (`P = 1`, `Q = 1`, `β = 2`, `α = K`). -/
theorem isExpTrichotomyWith_ce2 : IsExpTrichotomyWith ce2Gen ce2Fund 1 1 2 ce2K := by
  have hT := isExpTrichotomyWith_negTanh
  have hK : 0 < ce2K := by norm_num [ce2K]
  refine ⟨isFundamentalOperator_ce2Fund, IsIdempotentElem.one, IsIdempotentElem.one,
    by norm_num, hK, rfl, by simp,
    fun s t hs hst ↦ (hT.2.2.2.2.2.2.2.1 (ce2K * s) (ce2K * t)
      (mul_nonneg hK.le hs) (mul_le_mul_of_nonneg_left hst hK.le)).trans_eq (by ring),
    fun s t _ _ ↦ by simp only [sub_self, mul_zero, zero_mul, norm_zero]; positivity,
    fun s t hts hs ↦ (hT.2.2.2.2.2.2.2.2.2.1 (ce2K * s) (ce2K * t)
      (mul_le_mul_of_nonneg_left hts hK.le) (mul_nonpos_of_nonneg_of_nonpos hK.le hs)).trans_eq
        (by ring),
    fun s t _ _ ↦ by simp only [sub_self, mul_zero, zero_mul, norm_zero]; positivity⟩

/-- Exact formula for `decompGreen ce2Fund 0 1 0 t s`. -/
theorem decompGreen_ce2 (t s : ℝ) :
    decompGreen ce2Fund 0 1 0 t s =
      if 0 ≤ s ∧ s ≤ t then
        (Real.cosh (ce2K * s) / Real.cosh (ce2K * t)) • ContinuousLinearMap.id ℝ ℝ
      else if t ≤ s ∧ s < 0 then
        -(Real.cosh (ce2K * s) / Real.cosh (ce2K * t)) • ContinuousLinearMap.id ℝ ℝ
      else 0 := by
  rw [decompGreen_def]
  have hz : (if s ≤ t then (ce2Fund t : ℝ →L[ℝ] ℝ) * 0 * ((ce2Fund s).symm : ℝ →L[ℝ] ℝ)
      else -((ce2Fund t : ℝ →L[ℝ] ℝ) * 0 * ((ce2Fund s).symm : ℝ →L[ℝ] ℝ))) = 0 := by
    split_ifs <;> simp
  have hop : (ce2Fund t : ℝ →L[ℝ] ℝ) * 1 * ((ce2Fund s).symm : ℝ →L[ℝ] ℝ) =
      (Real.cosh (ce2K * s) / Real.cosh (ce2K * t)) • ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [ContinuousLinearMap.mul_def, div_eq_inv_mul]
  rw [hz, zero_add, hop, neg_smul]

/-- Operator norm bound on `decompGreen ce2Fund 0 1 0 t s`. -/
theorem norm_decompGreen_ce2_le (t s : ℝ) :
    ‖decompGreen ce2Fund 0 1 0 t s‖ ≤
      if (0 ≤ s ∧ s ≤ t) ∨ (t ≤ s ∧ s < 0) then
        Real.cosh (ce2K * s) / Real.cosh (ce2K * t)
      else 0 := by
  have hpos : 0 ≤ Real.cosh (ce2K * s) / Real.cosh (ce2K * t) :=
    div_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le
  rw [decompGreen_ce2]
  by_cases h1 : 0 ≤ s ∧ s ≤ t
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl h1) h,
      norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg hpos]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    by_cases h2 : t ≤ s ∧ s < 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr h2) h,
        norm_smul, ContinuousLinearMap.norm_id, mul_one, norm_neg, Real.norm_of_nonneg hpos]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨h1, h2⟩), norm_zero]

/-- Continuous trapezoidal bump `ψ(t)` supported on `[0, 46 / 1000]` for Counterexample 2. -/
@[expose] noncomputable def ce2Bump (t : ℝ) : ℝ :=
  max 0 (min 10 (min (10000 * t) (10000 * (46 / 1000 - t))))

lemma ce2Bump_def (t : ℝ) :
    ce2Bump t = max 0 (min 10 (min (10000 * t) (10000 * (46 / 1000 - t)))) := rfl

/-- Continuity of `ce2Bump`. -/
theorem continuous_ce2Bump : Continuous ce2Bump :=
  continuous_const.max (continuous_const.min
    ((continuous_const.mul continuous_id).min
      (continuous_const.mul (continuous_const.sub continuous_id))))

/-- Nonnegativity `0 ≤ ce2Bump t`. -/
theorem ce2Bump_nonneg (t : ℝ) : 0 ≤ ce2Bump t := le_max_left 0 _

/-- Upper bound `ce2Bump t ≤ 10`. -/
theorem ce2Bump_le_ten (t : ℝ) : ce2Bump t ≤ 10 :=
  max_le (by norm_num) (min_le_left 10 _)

/-- `ce2Bump` vanishes on `(-∞, 0]`. -/
theorem ce2Bump_eq_zero_of_le_zero {t : ℝ} (ht : t ≤ 0) : ce2Bump t = 0 := by
  rw [ce2Bump_def]
  exact max_eq_left ((min_le_right 10 _).trans ((min_le_left _ _).trans (by linarith)))

/-- `ce2Bump` vanishes on `[46 / 1000, ∞)`. -/
theorem ce2Bump_eq_zero_of_ge {t : ℝ} (ht : 46 / 1000 ≤ t) : ce2Bump t = 0 := by
  rw [ce2Bump_def]
  exact max_eq_left ((min_le_right 10 _).trans ((min_le_right _ _).trans (by linarith)))

/-- Integrability of `ce2Bump` on `ℝ`. -/
theorem integrable_ce2Bump : Integrable ce2Bump volume := by
  have heq : ce2Bump = (Icc (0 : ℝ) (46 / 1000)).indicator ce2Bump := by
    funext t
    by_cases ht : t ∈ Icc (0 : ℝ) (46 / 1000)
    · simp [ht]
    · rw [indicator_of_notMem ht]
      rcases lt_or_ge t 0 with hlt | hge
      · exact ce2Bump_eq_zero_of_le_zero hlt.le
      · exact ce2Bump_eq_zero_of_ge (lt_of_not_ge fun hle ↦ ht ⟨hge, hle⟩).le
  rw [heq]
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    continuous_ce2Bump.continuousOn.integrableOn_Icc

private lemma hasDerivAt_sq_lin (a b t : ℝ) :
    HasDerivAt (fun τ ↦ (a + b * τ) ^ 2) (2 * b * (a + b * t)) t := by
  have hu : HasDerivAt (fun τ ↦ a + b * τ) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have hsq : HasDerivAt (fun τ ↦ (a + b * τ) * (a + b * τ)) (2 * b * (a + b * t)) t :=
    (hu.mul hu).congr_deriv (by ring)
  exact hsq.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ sq _)

private lemma integral_ce2Bump_0_1 : ∫ t in (0 : ℝ)..(1 / 1000), ce2Bump t = 1 / 200 := by
  have hcongr : EqOn ce2Bump (fun t ↦ 10000 * t) (uIcc 0 (1 / 1000)) := fun t ht ↦ by
    rw [uIcc_of_le (by norm_num)] at ht; rcases ht with ⟨ht1, ht2⟩
    rw [ce2Bump_def, min_eq_right ((min_le_left _ _).trans (by linarith)),
      min_eq_left (by linarith), max_eq_right (by linarith)]
  rw [intervalIntegral.integral_congr hcongr]
  have hd : ∀ t ∈ uIcc (0 : ℝ) (1 / 1000),
      HasDerivAt (fun τ ↦ 5000 * (0 + 1 * τ) ^ 2) (10000 * t) t := fun t _ ↦
    ((hasDerivAt_sq_lin 0 1 t).const_mul 5000).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul continuous_id).intervalIntegrable (μ := volume) _ _)]; norm_num

private lemma integral_ce2Bump_1_45 : ∫ t in (1 / 1000 : ℝ)..(45 / 1000), ce2Bump t = 44 / 100 := by
  have hcongr : EqOn ce2Bump (fun _ ↦ (10 : ℝ)) (uIcc (1 / 1000) (45 / 1000)) := fun t ht ↦ by
    rw [uIcc_of_le (by norm_num)] at ht; rcases ht with ⟨ht1, ht2⟩
    rw [ce2Bump_def, min_eq_left (le_min (by linarith) (by linarith)), max_eq_right (by norm_num)]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]; norm_num

/-- Exact whole-line integral `∫ t, ce2Bump t = 45 / 100 < 46 / 100`. -/
theorem integral_ce2Bump_lt : ∫ t : ℝ, ce2Bump t < 46 / 100 := by
  have hae : ce2Bump =ᶠ[ae volume] (Ioc (0 : ℝ) (46 / 1000)).indicator ce2Bump := by
    filter_upwards with t; by_cases ht : t ∈ Ioc (0 : ℝ) (46 / 1000)
    · simp [ht]
    · rw [indicator_of_notMem ht]; rcases le_or_gt t 0 with hle | hgt
      · exact ce2Bump_eq_zero_of_le_zero hle
      · exact ce2Bump_eq_zero_of_ge (le_of_not_gt fun hlt ↦ ht ⟨hgt, hlt.le⟩)
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 46 / 1000),
    ← intervalIntegral.integral_add_adjacent_intervals
      (continuous_ce2Bump.intervalIntegrable (μ := volume) 0 (1 / 1000))
      (continuous_ce2Bump.intervalIntegrable (μ := volume) (1 / 1000) (46 / 1000)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (continuous_ce2Bump.intervalIntegrable (μ := volume) (1 / 1000) (45 / 1000))
      (continuous_ce2Bump.intervalIntegrable (μ := volume) (45 / 1000) (46 / 1000)),
    integral_ce2Bump_0_1, integral_ce2Bump_1_45]
  have hi3 : ∫ t in (45 / 1000 : ℝ)..(46 / 1000), ce2Bump t = 1 / 200 := by
    have hcongr : EqOn ce2Bump (fun t ↦ 10000 * (46 / 1000 - t))
        (uIcc (45 / 1000) (46 / 1000)) := fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht; rcases ht with ⟨ht1, ht2⟩
      rw [ce2Bump_def, min_eq_right ((min_le_right _ _).trans (by linarith)),
        min_eq_right (by linarith), max_eq_right (by linarith)]
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ t ∈ uIcc (45 / 1000 : ℝ) (46 / 1000),
        HasDerivAt (fun τ ↦ -5000 * (46 / 1000 + (-1) * τ) ^ 2)
          (10000 * (46 / 1000 - t)) t := fun t _ ↦
      ((hasDerivAt_sq_lin (46 / 1000) (-1) t).const_mul (-5000)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)]
    norm_num
  rw [hi3]; norm_num

/-- Exact interval integral `∫ s in 0..(45 / 1000), ce2Bump s = 89 / 200`. -/
theorem intervalIntegral_ce2Bump_45 :
    ∫ s in (0 : ℝ)..(45 / 1000), ce2Bump s = 89 / 200 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (continuous_ce2Bump.intervalIntegrable (μ := volume) 0 (1 / 1000))
      (continuous_ce2Bump.intervalIntegrable (μ := volume) (1 / 1000) (45 / 1000)),
    integral_ce2Bump_0_1, integral_ce2Bump_1_45]; norm_num

/-- Integrable saturated nonlinearity `f(t, x) = ce2Bump(t) max(-1, min(x, 1))` for
Counterexample 2. -/
@[expose] noncomputable def ce2Pert (t x : ℝ) : ℝ :=
  ce2Bump t * max (-1 : ℝ) (min x 1)

@[simp]
lemma ce2Pert_apply (t x : ℝ) : ce2Pert t x = ce2Bump t * max (-1 : ℝ) (min x 1) := rfl

/-- Joint continuity of `ce2Pert`. -/
theorem continuous_ce2Pert : Continuous (Function.uncurry ce2Pert) :=
  (continuous_ce2Bump.comp continuous_fst).mul
    (continuous_const.max (continuous_snd.min continuous_const))

/-- Integrable growth bound `‖ce2Pert t x‖ ≤ ce2Bump t`. -/
theorem norm_ce2Pert_le (t x : ℝ) : ‖ce2Pert t x‖ ≤ ce2Bump t := by
  rw [ce2Pert_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (ce2Bump_nonneg t)]
  exact (mul_le_mul_of_nonneg_left (abs_clampUnit_le_one x) (ce2Bump_nonneg t)).trans_eq (mul_one _)

/-- Integrable Lipschitz bound `‖ce2Pert t x₁ - ce2Pert t x₂‖ ≤ ce2Bump t * ‖x₁ - x₂‖`. -/
theorem norm_ce2Pert_sub_le (t x₁ x₂ : ℝ) :
    ‖ce2Pert t x₁ - ce2Pert t x₂‖ ≤ ce2Bump t * ‖x₁ - x₂‖ := by
  rw [ce2Pert_apply, ce2Pert_apply, ← mul_sub, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (ce2Bump_nonneg t), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_clampUnit_sub_le x₁ x₂) (ce2Bump_nonneg t)

/-- Linear growth kernel `Δ₁(t, s) = cosh(K s) / cosh(K t)` for Counterexample 2. -/
@[expose] noncomputable def ce2Delta1 (t s : ℝ) : ℝ :=
  Real.cosh (ce2K * s) / Real.cosh (ce2K * t)

@[simp]
lemma ce2Delta1_apply (t s : ℝ) :
    ce2Delta1 t s = Real.cosh (ce2K * s) / Real.cosh (ce2K * t) := rfl

/-- Positivity of `ce2Delta1`. -/
theorem ce2Delta1_pos (t s : ℝ) : 0 < ce2Delta1 t s :=
  div_pos (Real.cosh_pos _) (Real.cosh_pos _)

/-- Joint continuity of `ce2Delta1`. -/
theorem continuous_ce2Delta1 : Continuous (Function.uncurry ce2Delta1) :=
  (Real.continuous_cosh.comp (continuous_const.mul continuous_snd)).div
    (Real.continuous_cosh.comp (continuous_const.mul continuous_fst))
    fun p ↦ (Real.cosh_pos (ce2K * p.1)).ne'

/-- Linear flow Lipschitz bound `‖y(s, t, y₁) - y(s, t, y₂)‖ ≤ Δ₁(s, t) ‖y₁ - y₂‖`. -/
theorem norm_linearFlow_ce2_sub_le (t s y₁ y₂ : ℝ) :
    ‖linearFlow ce2Gen s t y₁ - linearFlow ce2Gen s t y₂‖ ≤ ce2Delta1 s t * ‖y₁ - y₂‖ := by
  have hflow : ∀ y : ℝ, linearFlow ce2Gen s t y = ce2Delta1 s t * y := fun y ↦ by
    rw [linearFlow_eq_fundamental continuous_ce2Gen isFundamentalOperator_ce2Fund s t y,
      ce2Fund_apply, ce2Fund_symm_apply, ce2Delta1_apply, div_eq_inv_mul, mul_assoc]
  rw [hflow y₁, hflow y₂, ← mul_sub, Real.norm_eq_abs, abs_mul,
    abs_of_pos (ce2Delta1_pos s t), Real.norm_eq_abs]

/-- Nonlinear growth kernel `Δ₂(t, s) = Δ₁(t, s) e^{10 |t - s|}` for Counterexample 2. -/
@[expose] noncomputable def ce2Delta2 (t s : ℝ) : ℝ :=
  ce2Delta1 t s * Real.exp (10 * |t - s|)

@[simp]
lemma ce2Delta2_apply (t s : ℝ) : ce2Delta2 t s = ce2Delta1 t s * Real.exp (10 * |t - s|) := rfl

/-- Positivity of `ce2Delta2`. -/
theorem ce2Delta2_pos (t s : ℝ) : 0 < ce2Delta2 t s :=
  mul_pos (ce2Delta1_pos t s) (Real.exp_pos _)

/-- Joint continuity of `ce2Delta2`. -/
theorem continuous_ce2Delta2 : Continuous (Function.uncurry ce2Delta2) :=
  continuous_ce2Delta1.mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_snd).abs))

/-- Nonlinear flow Lipschitz bound `‖x(s, t, x₁) - x(s, t, x₂)‖ ≤ Δ₂(s, t) ‖x₁ - x₂‖`. -/
theorem norm_nonlinearFlow_ce2_sub_le (t s x₁ x₂ : ℝ) :
    ‖nonlinearFlow ce2Gen ce2Pert s t x₁ - nonlinearFlow ce2Gen ce2Pert s t x₂‖ ≤
      ce2Delta2 s t * ‖x₁ - x₂‖ := by
  have hψ_loc : LocallyIntegrable ce2Bump volume := integrable_ce2Bump.locallyIntegrable
  let u₁ : ℝ → ℝ := fun τ ↦ nonlinearFlow ce2Gen ce2Pert τ t x₁
  let u₂ : ℝ → ℝ := fun τ ↦ nonlinearFlow ce2Gen ce2Pert τ t x₂
  let d : ℝ → ℝ := fun τ ↦ Real.cosh (ce2K * τ) * (u₁ τ - u₂ τ)
  let d' : ℝ → ℝ := fun τ ↦ Real.cosh (ce2K * τ) * (ce2Pert τ (u₁ τ) - ce2Pert τ (u₂ τ))
  have hd : ∀ τ : ℝ, HasDerivAt d (d' τ) τ := fun τ ↦ by
    have hc : HasDerivAt (fun r ↦ Real.cosh (ce2K * r)) (ce2K * Real.sinh (ce2K * τ)) τ := by
      have h1 := (Real.hasDerivAt_cosh (ce2K * τ)).scomp τ ((hasDerivAt_id' τ).const_mul ce2K)
      exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by simp [smul_eq_mul, mul_comm])
    have hu1 := hasDerivAt_nonlinearFlow continuous_ce2Gen continuous_ce2Pert
      hψ_loc ce2Bump_nonneg norm_ce2Pert_sub_le τ t x₁
    have hu2 := hasDerivAt_nonlinearFlow continuous_ce2Gen continuous_ce2Pert
      hψ_loc ce2Bump_nonneg norm_ce2Pert_sub_le τ t x₂
    refine (hc.mul (hu1.sub hu2)).congr_deriv ?_
    dsimp only [d', u₁, u₂, ce2Gen_apply, Pi.sub_apply]; rw [Real.tanh_eq_sinh_div_cosh]
    have hcosh_ne : Real.cosh (ce2K * τ) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp [hcosh_ne]; ring
  have hprod_abs : ∀ τ : ℝ, |d τ * d' τ| ≤ 10 * (d τ) ^ 2 := fun τ ↦ by
    have hlip : |ce2Pert τ (u₁ τ) - ce2Pert τ (u₂ τ)| ≤ 10 * |u₁ τ - u₂ τ| :=
      (by simpa [Real.norm_eq_abs] using norm_ce2Pert_sub_le τ (u₁ τ) (u₂ τ) :
        _ ≤ ce2Bump τ * _).trans (mul_le_mul_of_nonneg_right (ce2Bump_le_ten τ) (abs_nonneg _))
    have hΔd : |d' τ| ≤ 10 * |d τ| := by
      dsimp only [d, d']; rw [abs_mul, abs_mul, abs_of_pos (Real.cosh_pos _)]
      nlinarith [(Real.cosh_pos (ce2K * τ)).le]
    calc |d τ * d' τ| = |d τ| * |d' τ| := abs_mul _ _
      _ ≤ |d τ| * (10 * |d τ|) := mul_le_mul_of_nonneg_left hΔd (abs_nonneg _)
      _ = 10 * (d τ) ^ 2 := by ring_nf; rw [sq_abs]
  have hds_bound : |d s| ≤ Real.exp (10 * |s - t|) * |d t| := by
    rcases le_total t s with hts | hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
      exact abs_le_exp_mul_of_deriv_sq_le hd (fun τ ↦ by linarith [(abs_le.mp (hprod_abs τ)).2]) hts
    · rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
      exact abs_le_exp_mul_of_deriv_sq_ge hd (fun τ ↦ by linarith [(abs_le.mp (hprod_abs τ)).1]) hst
  have hc_pos : 0 < Real.cosh (ce2K * s) := Real.cosh_pos _
  have hdt_eq : |d t| = Real.cosh (ce2K * t) * ‖x₁ - x₂‖ := by
    dsimp only [d, u₁, u₂]; rw [nonlinearFlow_self, nonlinearFlow_self, abs_mul,
      abs_of_pos (Real.cosh_pos _), Real.norm_eq_abs]
  have hds_eq : |d s| = Real.cosh (ce2K * s) * ‖u₁ s - u₂ s‖ := by
    dsimp only [d]; rw [abs_mul, abs_of_pos hc_pos, Real.norm_eq_abs]
  rw [hds_eq, hdt_eq] at hds_bound
  refine ((le_div_iff₀' hc_pos).mpr hds_bound).trans_eq ?_
  rw [ce2Delta2_apply, ce2Delta1_apply]; ring

private lemma ce2_cosh_ratio_le (t s : ℝ)
    (h : (0 ≤ s ∧ s ≤ t) ∨ (t ≤ s ∧ s < 0)) :
    Real.cosh (ce2K * s) / Real.cosh (ce2K * t) ≤ 2 * Real.exp (-ce2K * |t - s|) := by
  have hK : 0 < ce2K := by norm_num [ce2K]
  rcases h with ⟨hs, hst⟩ | ⟨hts, hs⟩
  · have hks : 0 ≤ ce2K * s := mul_nonneg hK.le hs
    have hnum : Real.cosh (ce2K * s) ≤ Real.exp (ce2K * s) := by
      rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -(ce2K * s) ≤ ce2K * s)]
    have hden : Real.exp (ce2K * t) / 2 ≤ Real.cosh (ce2K * t) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(ce2K * t))]
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    refine (div_le_div₀ (Real.exp_nonneg _) hnum (by positivity) hden).trans_eq ?_
    rw [div_div_eq_mul_div, mul_comm _ (2 : ℝ), mul_div_assoc, ← Real.exp_sub]; congr 2; ring
  · have hks : ce2K * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK.le hs.le
    have hnum : Real.cosh (ce2K * s) ≤ Real.exp (-(ce2K * s)) := by
      rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : ce2K * s ≤ -(ce2K * s))]
    have hden : Real.exp (-(ce2K * t)) / 2 ≤ Real.cosh (ce2K * t) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (ce2K * t)]
    rw [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
    refine (div_le_div₀ (Real.exp_nonneg _) hnum (by positivity) hden).trans_eq ?_
    rw [div_div_eq_mul_div, mul_comm _ (2 : ℝ), mul_div_assoc, ← Real.exp_sub]; congr 2; ring

private lemma ce2_printed_integral_le {c : ℝ} (hc10 : c ≤ 10) (t : ℝ) :
    (20 : ℝ) * ∫ s : ℝ,
      ‖decompGreen ce2Fund 0 1 0 t s‖ *
        (ce2Delta1 t s * Real.exp (c * |t - s|)) ^ (999 / 1000 : ℝ) ≤
      (1 / 10 : ℝ) / (1 + 1 / 10) := by
  let q : ℝ := 999 / 1000
  let α : ℝ := ce2K * (1 + q) - c * q
  have hα : 1989 ≤ α := by norm_num [α, ce2K, q]; linarith
  have hα_pos : 0 < α := by linarith
  have hpt : ∀ s : ℝ, ‖decompGreen ce2Fund 0 1 0 t s‖ *
      (ce2Delta1 t s * Real.exp (c * |t - s|)) ^ q ≤
      (2 : ℝ) ^ (1 + q) * Real.exp (-α * |t - s|) := fun s ↦ by
    rw [Real.mul_rpow (ce2Delta1_pos t s).le (Real.exp_nonneg _), ← mul_assoc]
    by_cases hcond : (0 ≤ s ∧ s ≤ t) ∨ (t ≤ s ∧ s < 0)
    · have hG := (norm_decompGreen_ce2_le t s).trans_eq (ite_eq_left_iff.mpr fun h ↦ absurd hcond h)
      have hrat := ce2_cosh_ratio_le t s hcond
      have h1 := Real.rpow_le_rpow
        (x := Real.cosh (ce2K * s) / Real.cosh (ce2K * t))
        (y := 2 * Real.exp (-ce2K * |t - s|)) (z := 1 + q)
        (div_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le) hrat (by norm_num [q])
      rw [Real.mul_rpow zero_le_two (Real.exp_nonneg _), ← Real.exp_mul,
        show -ce2K * |t - s| * (1 + q) = -(ce2K * (1 + q)) * |t - s| by ring] at h1
      calc (‖decompGreen ce2Fund 0 1 0 t s‖ * (ce2Delta1 t s) ^ q) * (Real.exp (c * |t - s|)) ^ q
        _ ≤ ((ce2Delta1 t s) ^ (1 + q)) * Real.exp ((c * q) * |t - s|) := by
            rw [Real.rpow_add (ce2Delta1_pos t s), Real.rpow_one, ← Real.exp_mul,
              show c * |t - s| * q = (c * q) * |t - s| by ring, ce2Delta1_apply]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG
              (Real.rpow_nonneg (div_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le) q))
              (Real.exp_nonneg _)
        _ ≤ ((2 : ℝ) ^ (1 + q) * Real.exp (-(ce2K * (1 + q)) * |t - s|)) *
              Real.exp ((c * q) * |t - s|) := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = (2 : ℝ) ^ (1 + q) * Real.exp (-α * |t - s|) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [α]; ring
    · have hG : ‖decompGreen ce2Fund 0 1 0 t s‖ = 0 :=
        le_antisymm ((norm_decompGreen_ce2_le t s).trans_eq
          (ite_eq_right_iff.mpr fun h ↦ absurd h hcond)) (norm_nonneg _)
      rw [hG, zero_mul, zero_mul]; positivity
  have hmeas_G : AEStronglyMeasurable (fun s : ℝ ↦ ‖decompGreen ce2Fund 0 1 0 t s‖) volume := by
    have hcont : Continuous (fun s : ℝ ↦ Real.cosh (ce2K * s) / Real.cosh (ce2K * t)) :=
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).div_const _
    have hnorm_eq : (fun s : ℝ ↦ ‖decompGreen ce2Fund 0 1 0 t s‖) = fun s ↦
        (Icc 0 t).indicator (fun r ↦ Real.cosh (ce2K * r) / Real.cosh (ce2K * t)) s +
        (Ico t 0).indicator (fun r ↦ Real.cosh (ce2K * r) / Real.cosh (ce2K * t)) s := by
      funext s; have hpos : 0 ≤ Real.cosh (ce2K * s) / Real.cosh (ce2K * t) :=
        div_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le
      rw [decompGreen_ce2]
      by_cases h1 : 0 ≤ s ∧ s ≤ t
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, indicator_of_mem (Set.mem_Icc.mpr h1),
          indicator_of_notMem (fun h2 : s ∈ Ico t 0 ↦ by linarith [h1.1, h2.2]), add_zero,
          norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg hpos]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, indicator_of_notMem h1, zero_add]
        by_cases h2 : t ≤ s ∧ s < 0
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, indicator_of_mem (Set.mem_Ico.mpr h2),
            norm_smul, norm_neg, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg hpos]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, indicator_of_notMem h2, norm_zero]
    rw [hnorm_eq]; exact (hcont.aestronglyMeasurable.indicator measurableSet_Icc).add
      (hcont.aestronglyMeasurable.indicator measurableSet_Ico)
  have hmeas_D : Continuous (fun s : ℝ ↦ (ce2Delta1 t s * Real.exp (c * |t - s|)) ^ q) :=
    ((continuous_ce2Delta1.comp (continuous_const.prodMk continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id).abs))).rpow_const fun s ↦
      Or.inl (mul_pos (ce2Delta1_pos t s) (Real.exp_pos _)).ne'
  have hmaj : Integrable (fun s : ℝ ↦ (2 : ℝ) ^ (1 + q) * Real.exp (-α * |t - s|)) volume :=
    (integrable_exp_neg_mul_abs hα_pos t).const_mul _
  have hint : Integrable (fun s : ℝ ↦ ‖decompGreen ce2Fund 0 1 0 t s‖ *
      (ce2Delta1 t s * Real.exp (c * |t - s|)) ^ q) volume :=
    hmaj.mono' (hmeas_G.mul hmeas_D.aestronglyMeasurable) (Eventually.of_forall fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (mul_nonneg (ce2Delta1_pos t s).le (Real.exp_nonneg _)) q))]
      exact hpt s)
  have h2pow : (2 : ℝ) ^ (1 + q) ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by norm_num [q] : 1 + q ≤ 2)).trans_eq (by norm_num)
  have hinv : α⁻¹ ≤ (1989 : ℝ)⁻¹ := (inv_le_inv₀ hα_pos (by norm_num)).mpr hα
  calc (20 : ℝ) * ∫ s : ℝ, ‖decompGreen ce2Fund 0 1 0 t s‖ *
        (ce2Delta1 t s * Real.exp (c * |t - s|)) ^ q
    _ ≤ 20 * (2 * (2 : ℝ) ^ (1 + q) * α⁻¹) := mul_le_mul_of_nonneg_left
        ((integral_mono hint hmaj hpt).trans_eq (integral_exp_neg_mul_abs hα_pos _ t)) (by norm_num)
    _ ≤ 20 * (2 * 4 * (1989 : ℝ)⁻¹) := by gcongr
    _ ≤ (1 / 10 : ℝ) / (1 + 1 / 10) := by norm_num

/-- First unswapped integral hypothesis of printed Theorem 3.5 holds for Counterexample 2
(`m = 20`, `p = 1 / 10`, `q = 999 / 1000`). -/
theorem ce2_printed_integral1_le (t : ℝ) :
    (20 : ℝ) * ∫ s : ℝ, ‖decompGreen ce2Fund 0 1 0 t s‖ * (ce2Delta1 t s) ^ (999 / 1000 : ℝ) ≤
      (1 / 10 : ℝ) / (1 + 1 / 10) := by
  simpa using ce2_printed_integral_le (c := 0) (by norm_num) t

/-- Second unswapped integral hypothesis of printed Theorem 3.5 holds for Counterexample 2
(`m = 20`, `p = 1 / 10`, `q = 999 / 1000`). -/
theorem ce2_printed_integral2_le (t : ℝ) :
    (20 : ℝ) * ∫ s : ℝ, ‖decompGreen ce2Fund 0 1 0 t s‖ * (ce2Delta2 t s) ^ (999 / 1000 : ℝ) ≤
      (1 / 10 : ℝ) / (1 + 1 / 10) :=
  ce2_printed_integral_le le_rfl t

private noncomputable def ce2ExplicitSol (s : ℝ) : ℝ :=
  Real.exp (-47) * (Real.cosh (ce2K * (45 / 1000)) / Real.cosh (ce2K * s)) *
    Real.exp (-∫ τ in s..(45 / 1000), ce2Bump τ)

private lemma ce2ExplicitSol_le_one {s : ℝ} (hs : s ≤ 46 / 1000) :
    0 < ce2ExplicitSol s ∧ ce2ExplicitSol s ≤ 1 := by
  refine ⟨mul_pos (mul_pos (Real.exp_pos _) (div_pos (Real.cosh_pos _) (Real.cosh_pos _)))
    (Real.exp_pos _), ?_⟩
  have hexp_int : Real.exp (-∫ τ in s..(45 / 1000), ce2Bump τ) ≤ Real.exp 1 := by
    rcases le_total s (45 / 1000) with hle | hge
    · have hnn : 0 ≤ ∫ τ in s..(45 / 1000), ce2Bump τ :=
        intervalIntegral.integral_nonneg hle fun τ _ ↦ ce2Bump_nonneg τ
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [intervalIntegral.integral_symm, neg_neg]
      have hle1 : ∫ τ in (45 / 1000 : ℝ)..s, ce2Bump τ ≤ 1 :=
        (intervalIntegral.integral_mono_on hge
          (continuous_ce2Bump.intervalIntegrable (μ := volume) _ _)
          intervalIntegrable_const fun τ _ ↦ ce2Bump_le_ten τ).trans (by simp; linarith)
      exact Real.exp_le_exp.mpr hle1
  have hcosh_num : Real.cosh (ce2K * (45 / 1000)) ≤ Real.exp 45 := by
    rw [show ce2K * (45 / 1000 : ℝ) = 45 by norm_num [ce2K], Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (by norm_num : (-45 : ℝ) ≤ 45)]
  have hratio : Real.cosh (ce2K * (45 / 1000)) / Real.cosh (ce2K * s) ≤ Real.exp 45 :=
    (div_le_self (Real.cosh_pos _).le (Real.one_le_cosh (ce2K * s))).trans hcosh_num
  dsimp only [ce2ExplicitSol]
  calc Real.exp (-47) * (Real.cosh (ce2K * (45 / 1000)) / Real.cosh (ce2K * s)) *
          Real.exp (-∫ τ in s..(45 / 1000), ce2Bump τ)
    _ ≤ Real.exp (-47) * Real.exp 45 * Real.exp 1 := by gcongr
    _ = Real.exp (-1) := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)

private lemma hasDerivAt_neg_intervalIntegral_ce2Bump (t₀ s : ℝ) :
    HasDerivAt (fun r ↦ -∫ τ in r..t₀, ce2Bump τ) (ce2Bump s) s := by
  have hprim := intervalIntegral.integral_hasDerivAt_right
    (continuous_ce2Bump.intervalIntegrable (μ := volume) (0 : ℝ) s)
    (continuous_ce2Bump.stronglyMeasurableAtFilter volume (𝓝 s)) continuous_ce2Bump.continuousAt
  have hrew : (fun r ↦ -∫ τ in r..t₀, ce2Bump τ) =
      fun r ↦ (∫ τ in (0 : ℝ)..r, ce2Bump τ) - ∫ τ in (0 : ℝ)..t₀, ce2Bump τ := by
    funext r; linarith [intervalIntegral.integral_add_adjacent_intervals
      (continuous_ce2Bump.intervalIntegrable (μ := volume) (0 : ℝ) r)
      (continuous_ce2Bump.intervalIntegrable (μ := volume) r t₀)]
  rw [hrew]; exact hprim.sub_const _

private lemma isNonlinearSol_ce2ExplicitSol :
    IsNonlinearSol ce2Gen ce2Pert ce2ExplicitSol := by
  set t₀ : ℝ := 45 / 1000
  intro s
  have hinv_cosh : HasDerivAt (fun r ↦ (Real.cosh (ce2K * r))⁻¹)
      ((-ce2K * Real.tanh (ce2K * s)) * (Real.cosh (ce2K * s))⁻¹) s := by
    have h2 := (TauCeti.hasDerivAt_inv_cosh_smul (1 : ℝ) (ce2K * s)).scomp s
      ((hasDerivAt_id' s).const_mul ce2K)
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by simp)).congr_deriv ?_
    simp only [smul_eq_mul, mul_one]; ring
  have hfac : ce2ExplicitSol = fun r ↦ (Real.exp (-47) * Real.cosh (ce2K * t₀)) *
      ((Real.cosh (ce2K * r))⁻¹ * Real.exp (-∫ τ in r..t₀, ce2Bump τ)) := by
    funext r; dsimp only [ce2ExplicitSol, t₀]; ring
  have hsol_deriv : HasDerivAt ce2ExplicitSol
      ((-ce2K * Real.tanh (ce2K * s)) * ce2ExplicitSol s + ce2Bump s * ce2ExplicitSol s) s := by
    rw [hfac]; refine ((hinv_cosh.mul (hasDerivAt_neg_intervalIntegral_ce2Bump t₀ s).exp).const_mul
      (Real.exp (-47) * Real.cosh (ce2K * t₀))).congr_deriv ?_
    dsimp only [ce2ExplicitSol, t₀]; ring
  refine hsol_deriv.congr_deriv ?_
  rw [ce2Gen_apply, ce2Pert_apply]; congr 1
  by_cases hs0 : s ≤ 0
  · rw [ce2Bump_eq_zero_of_le_zero hs0, zero_mul, zero_mul]
  · by_cases hs46 : 46 / 1000 ≤ s
    · rw [ce2Bump_eq_zero_of_ge hs46, zero_mul, zero_mul]
    · have hb := ce2ExplicitSol_le_one (not_le.mp hs46).le
      rw [clampUnit_eq_self (by linarith [hb.1]) hb.2]

/-- Exact closed-form evaluation `ℒ₃(45 / 1000, e^{-47}) = e^{-47 - 89 / 200}` in
Counterexample 2. -/
theorem decompConjL_ce2_eq :
    decompConjL ce2Fund 0 1 0 ce2Gen ce2Pert (45 / 1000) (Real.exp (-47)) =
      Real.exp (-47 - 89 / 200) := by
  set t₀ : ℝ := 45 / 1000
  have ht₀_pos : 0 < t₀ := by norm_num [t₀]
  have hsol_t₀ : ce2ExplicitSol t₀ = Real.exp (-47) := by
    simp [ce2ExplicitSol, t₀, div_self (Real.cosh_pos _).ne']
  have hflow_eq : ∀ s : ℝ,
      nonlinearFlow ce2Gen ce2Pert s t₀ (Real.exp (-47)) = ce2ExplicitSol s := fun s ↦ by
    have h := (eq_nonlinearFlow_of_isNonlinearSol continuous_ce2Gen continuous_ce2Pert
      integrable_ce2Bump.locallyIntegrable ce2Bump_nonneg norm_ce2Pert_sub_le
      isNonlinearSol_ce2ExplicitSol s t₀).symm
    rwa [hsol_t₀] at h
  have hae : (fun s : ℝ ↦ decompGreen ce2Fund 0 1 0 t₀ s
        (ce2Pert s (nonlinearFlow ce2Gen ce2Pert s t₀ (Real.exp (-47))))) =ᶠ[ae volume]
      (Ioc 0 t₀).indicator (fun s : ℝ ↦
        Real.exp (-47) * (ce2Bump s * Real.exp (-∫ τ in s..t₀, ce2Bump τ))) := by
    have hae0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
      simp only [ae_iff, ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
    filter_upwards [hae0] with s hs0
    rw [decompGreen_ce2, hflow_eq s]
    by_cases hmem : s ∈ Ioc 0 t₀
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hmem.1.le, hmem.2⟩ h, indicator_of_mem hmem]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, ce2Pert_apply]
      have hb := ce2ExplicitSol_le_one (hmem.2.trans (by norm_num [t₀]))
      rw [clampUnit_eq_self (by linarith [hb.1]) hb.2]
      dsimp only [ce2ExplicitSol, t₀]
      have hc1 : Real.cosh (ce2K * s) ≠ 0 := (Real.cosh_pos _).ne'
      have hc2 : Real.cosh (ce2K * (45 / 1000)) ≠ 0 := (Real.cosh_pos _).ne'
      field_simp [hc1, hc2]
    · rw [indicator_of_notMem hmem]
      by_cases hcond : 0 ≤ s ∧ s ≤ t₀
      · exfalso; exact hmem ⟨lt_of_le_of_ne hcond.1 (Ne.symm hs0), hcond.2⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond,
          ite_eq_right_iff.mpr fun h : t₀ ≤ s ∧ s < 0 ↦ by linarith [ht₀_pos, h.1, h.2],
          zero_apply]
  rw [decompConjL_apply, integral_congr_ae hae, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le ht₀_pos.le]
  have hd : ∀ s ∈ uIcc 0 t₀,
      HasDerivAt (fun r ↦ Real.exp (-47) * Real.exp (-∫ τ in r..t₀, ce2Bump τ))
        (Real.exp (-47) * (ce2Bump s * Real.exp (-∫ τ in s..t₀, ce2Bump τ))) s := fun s _ ↦
    ((hasDerivAt_neg_intervalIntegral_ce2Bump t₀ s).exp.const_mul (Real.exp (-47))).congr_deriv
      (by ring)
  have hint_cont : Continuous (fun s : ℝ ↦
      Real.exp (-47) * (ce2Bump s * Real.exp (-∫ τ in s..t₀, ce2Bump τ))) :=
    continuous_const.mul (continuous_ce2Bump.mul (Real.continuous_exp.comp
      (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_neg_intervalIntegral_ce2Bump t₀ s).continuousAt)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint_cont.intervalIntegrable 0 t₀)]
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one,
    t₀, intervalIntegral_ce2Bump_45, ← Real.exp_add]
  rw [show (-47 : ℝ) + -(89 / 200) = -47 - 89 / 200 by ring]; ring

/-- Counterexample 2: Printed Theorem 3.5 fails on `ℝ` when its integral
hypotheses use unswapped `Δ₁(t, s)` and `Δ₂(t, s)`. -/
theorem not_holder_printed_thm35_scalar :
    ∃ y₁ y₂ : ℝ, ‖y₁ - y₂‖ < 1 ∧
      ¬ (‖decompConjH continuous_ce2Gen isExpTrichotomyWith_ce2 (zero_add 1) (add_zero 1)
            (by simp) le_rfl le_rfl (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) continuous_ce2Pert
            integrable_ce2Bump integrable_ce2Bump norm_ce2Pert_le norm_ce2Pert_sub_le
            integral_ce2Bump_lt integral_ce2Bump_lt (by norm_num) (by norm_num)
            (45 / 1000) y₁ -
          decompConjH continuous_ce2Gen isExpTrichotomyWith_ce2 (zero_add 1) (add_zero 1)
            (by simp) le_rfl le_rfl (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) continuous_ce2Pert
            integrable_ce2Bump integrable_ce2Bump norm_ce2Pert_le norm_ce2Pert_sub_le
            integral_ce2Bump_lt integral_ce2Bump_lt (by norm_num) (by norm_num)
            (45 / 1000) y₂‖ ≤
        (1 + 1 / 10) * ‖y₁ - y₂‖ ^ (999 / 1000 : ℝ)) := by
  set t₀ : ℝ := 45 / 1000
  let x₀ : ℝ := Real.exp (-47)
  let L := decompConjL ce2Fund 0 1 0 ce2Gen ce2Pert
  let H := decompConjH continuous_ce2Gen isExpTrichotomyWith_ce2 (zero_add 1) (add_zero 1)
    (by simp) le_rfl le_rfl (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) continuous_ce2Pert
    integrable_ce2Bump integrable_ce2Bump norm_ce2Pert_le norm_ce2Pert_sub_le
    integral_ce2Bump_lt integral_ce2Bump_lt (by norm_num) (by norm_num)
  have heqPair : IsEquivalentFunctionPair ce2Gen ce2Pert L H :=
    isEquivalentFunctionPair_decompConj continuous_ce2Gen isExpTrichotomyWith_ce2
      (zero_add 1) (add_zero 1) (by simp) le_rfl le_rfl (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      continuous_ce2Pert integrable_ce2Bump integrable_ce2Bump norm_ce2Pert_le norm_ce2Pert_sub_le
      integral_ce2Bump_lt integral_ce2Bump_lt (by norm_num) (by norm_num) (by norm_num)
  have hL0 : L t₀ 0 = 0 := by
    simp [L, decompConjL_apply, nonlinearFlow_zero_eq_zero continuous_ce2Gen continuous_ce2Pert
      integrable_ce2Bump.locallyIntegrable ce2Bump_nonneg norm_ce2Pert_sub_le
      (fun _ ↦ by simp [ce2Pert_apply]), ce2Pert_apply]
  have hLx₀ : L t₀ x₀ = Real.exp (-47 - 89 / 200) := decompConjL_ce2_eq
  refine ⟨L t₀ x₀, 0, ?_, ?_⟩
  · rw [sub_zero, hLx₀, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  · have hH_y : H t₀ (L t₀ x₀) = x₀ := (heqPair.1 t₀).2.2.1 x₀
    have hH_0 : H t₀ 0 = 0 := by
      have h1 : H t₀ (L t₀ 0) = 0 := (heqPair.1 t₀).2.2.1 0
      rwa [hL0] at h1
    change ¬ (‖H t₀ (L t₀ x₀) - H t₀ 0‖ ≤ (1 + 1 / 10) * ‖L t₀ x₀ - 0‖ ^ (999 / 1000 : ℝ))
    rw [hH_y, hH_0, sub_zero, sub_zero, hLx₀, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
    have h11 : (1 + 1 / 10 : ℝ) ≤ Real.exp (1 / 10) := by
      linarith [Real.add_one_le_exp (1 / 10 : ℝ)]
    intro hle
    have hbound : Real.exp (-47) ≤ Real.exp (1 / 10 + (-47 - 89 / 200) * (999 / 1000)) :=
      (hle.trans (mul_le_mul_of_nonneg_right h11 (Real.exp_nonneg _))).trans_eq
        (Real.exp_add _ _).symm
    have hexp_le := Real.exp_le_exp.mp hbound
    norm_num at hexp_le

end Counterexample2Scalar

/-! ### 4. Two-Dimensional Lifts on `EuclideanSpace ℝ (Fin 2)` -/

section Euclidean2Lifts

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- First-coordinate embedding `x ↦ (x, 0)` into `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def embedFirst2 (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then x else 0

@[simp]
lemma embedFirst2_ofLp (x : ℝ) (i : Fin 2) :
    (embedFirst2 x).ofLp i = if i = 0 then x else 0 := rfl

private lemma norm_embedFirst2 (x : ℝ) : ‖embedFirst2 x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma embedFirst2_sub (x y : ℝ) : embedFirst2 x - embedFirst2 y = embedFirst2 (x - y) := by
  ext i; fin_cases i <;> simp

private lemma continuous_embedFirst2 : Continuous embedFirst2 := by
  have h1 : embedFirst2 = fun x : ℝ ↦ x • embedFirst2 1 := by funext x; ext i; fin_cases i <;> simp
  rw [h1]; exact continuous_id.smul continuous_const

private noncomputable def embedFirst2CLM : ℝ →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := embedFirst2
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }

@[simp]
private lemma embedFirst2CLM_apply (x : ℝ) : embedFirst2CLM x = embedFirst2 x := rfl

private lemma continuous_liftPert2 {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry fun t (v : E2) ↦ embedFirst2 (f t (v.ofLp 0))) :=
  continuous_embedFirst2.comp (hf.comp (continuous_fst.prodMk
    (((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).comp continuous_snd)))

private lemma norm_liftPert2_sub_le {f : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ t, 0 ≤ φ t) (hlip : ∀ t x₁ x₂, ‖f t x₁ - f t x₂‖ ≤ φ t * ‖x₁ - x₂‖)
    (t : ℝ) (v₁ v₂ : E2) :
    ‖embedFirst2 (f t (v₁.ofLp 0)) - embedFirst2 (f t (v₂.ofLp 0))‖ ≤ φ t * ‖v₁ - v₂‖ := by
  rw [embedFirst2_sub, norm_embedFirst2]
  exact (hlip t _ _).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (v₁ - v₂) 0) (hφ t))

private lemma nonlinearFlow_lift_embedFirst2
    {A₁ : ℝ → ℝ →L[ℝ] ℝ} {f₁ : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {A₂ : ℝ → E2 →L[ℝ] E2} {f₂ : ℝ → E2 → E2}
    (hA₁ : Continuous A₁) (hf₁ : Continuous (Function.uncurry f₁))
    (hA₂ : Continuous A₂) (hf₂ : Continuous (Function.uncurry f₂))
    (hφ_loc : LocallyIntegrable φ volume) (hφ_nn : ∀ t, 0 ≤ φ t)
    (hlip₁ : ∀ t x₁ x₂, ‖f₁ t x₁ - f₁ t x₂‖ ≤ φ t * ‖x₁ - x₂‖)
    (hlip₂ : ∀ t v₁ v₂, ‖f₂ t v₁ - f₂ t v₂‖ ≤ φ t * ‖v₁ - v₂‖)
    (hA_lift : ∀ t x, A₂ t (embedFirst2 x) = embedFirst2 (A₁ t x))
    (hf_lift : ∀ t x, f₂ t (embedFirst2 x) = embedFirst2 (f₁ t x)) (s t x : ℝ) :
    nonlinearFlow A₂ f₂ s t (embedFirst2 x) = embedFirst2 (nonlinearFlow A₁ f₁ s t x) := by
  let u : ℝ → ℝ := fun τ ↦ nonlinearFlow A₁ f₁ τ t x
  have hu : IsNonlinearSol A₁ f₁ u := isNonlinearSol_nonlinearFlow hA₁ hf₁ hφ_loc hφ_nn hlip₁ t x
  have hsol : IsNonlinearSol A₂ f₂ (fun τ ↦ embedFirst2 (u τ)) := fun τ ↦ by
    have h1 : (fun r ↦ embedFirst2 (u r)) = fun r ↦ u r • embedFirst2 1 := by
      funext r; ext i; fin_cases i <;> simp
    rw [h1]; refine ((hu τ).smul_const (embedFirst2 1)).congr_deriv ?_
    have hu1 : u τ • embedFirst2 1 = embedFirst2 (u τ) := by ext i; fin_cases i <;> simp
    dsimp only; rw [hu1, hA_lift, hf_lift]; ext i; fin_cases i <;> simp [smul_eq_mul, mul_comm]
  have heq := eq_nonlinearFlow_of_isNonlinearSol hA₂ hf₂ hφ_loc hφ_nn hlip₂ hsol s t
  have hinit : embedFirst2 (u t) = embedFirst2 x := by simp [u]
  rw [hinit] at heq; exact heq.symm

private lemma not_holder_lift_embedFirst2
    {A₁ : ℝ → ℝ →L[ℝ] ℝ} {f₁ : ℝ → ℝ → ℝ} {L₁ H₁ : ℝ → ℝ → ℝ}
    {A₂ : ℝ → E2 →L[ℝ] E2} {f₂ : ℝ → E2 → E2} {L₂ H₂ : ℝ → E2 → E2}
    (heq₁ : IsEquivalentFunctionPair A₁ f₁ L₁ H₁) (heq₂ : IsEquivalentFunctionPair A₂ f₂ L₂ H₂)
    (hL_lift : ∀ t x : ℝ, L₂ t (embedFirst2 x) = embedFirst2 (L₁ t x)) {t C q y₁ y₂ : ℝ}
    (hnot : ¬ (‖H₁ t y₁ - H₁ t y₂‖ ≤ C * ‖y₁ - y₂‖ ^ q)) :
    ¬ (‖H₂ t (embedFirst2 y₁) - H₂ t (embedFirst2 y₂)‖ ≤
      C * ‖embedFirst2 y₁ - embedFirst2 y₂‖ ^ q) := by
  have hH₂ : ∀ y : ℝ, H₂ t (embedFirst2 y) = embedFirst2 (H₁ t y) := fun y ↦ by
    have hy : L₁ t (H₁ t y) = y := (heq₁.1 t).2.2.2 y
    calc H₂ t (embedFirst2 y) = H₂ t (embedFirst2 (L₁ t (H₁ t y))) := by rw [hy]
      _ = H₂ t (L₂ t (embedFirst2 (H₁ t y))) := by rw [← hL_lift]
      _ = embedFirst2 (H₁ t y) := (heq₂.1 t).2.2.1 _
  rw [hH₂ y₁, hH₂ y₂, embedFirst2_sub, embedFirst2_sub, norm_embedFirst2, norm_embedFirst2]
  exact hnot

/-- Two-dimensional generator `y' = -y` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def ce1Gen2 (_ : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  -ContinuousLinearMap.id ℝ _

/-- Two-dimensional fundamental operator `U(t) v = e^{-t} v` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def ce1Fund2 (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearEquiv.equivOfInverse
    (Real.exp (-t) • ContinuousLinearMap.id ℝ _) (Real.exp t • ContinuousLinearMap.id ℝ _)
    (fun v ↦ by simp [smul_smul, ← Real.exp_add]) (fun v ↦ by simp [smul_smul, ← Real.exp_add])

/-- Two-dimensional perturbation `(x₀, x₁) ↦ (ce1Pert t x₀, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def ce1Pert2 (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := embedFirst2 (ce1Pert t (v.ofLp 0))

lemma ce1Pert2_def (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ce1Pert2 t v = embedFirst2 (ce1Pert t (v.ofLp 0)) := rfl

private theorem isExpTrichotomyWith_ce1_2d : IsExpTrichotomyWith ce1Gen2 ce1Fund2 1 0 1 1 := by
  have hU : IsFundamentalOperator ce1Gen2 ce1Fund2 := fun t ↦ by
    have he : HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t :=
      ((hasDerivAt_neg t).exp).congr_deriv (by ring)
    refine (he.smul_const (ContinuousLinearMap.id ℝ E2)).congr_deriv ?_
    ext v; simp [ce1Gen2, ce1Fund2]
  have hprop : ∀ s t : ℝ,
      ‖(ce1Fund2 t : E2 →L[ℝ] E2) * 1 * ((ce1Fund2 s).symm : E2 →L[ℝ] E2)‖ =
        Real.exp (s - t) := fun s t ↦ by
    have hop : (ce1Fund2 t : E2 →L[ℝ] E2) * 1 * ((ce1Fund2 s).symm : E2 →L[ℝ] E2) =
        Real.exp (s - t) • ContinuousLinearMap.id ℝ E2 := by
      ext v
      simp [ce1Fund2, ContinuousLinearMap.mul_def, ← mul_assoc, ← Real.exp_add, sub_eq_add_neg]
    rw [hop, norm_smul, ContinuousLinearMap.norm_id, mul_one,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine ⟨hU, IsIdempotentElem.one, IsIdempotentElem.zero, le_rfl, zero_lt_one, by simp, by simp,
    fun s t _ hst ↦ by rw [hprop, one_mul]; exact Real.exp_le_exp.mpr (by linarith),
    fun s t _ _ ↦ by simp only [sub_self, mul_zero, zero_mul, norm_zero]; positivity,
    fun s t _ _ ↦ by simp only [mul_zero, zero_mul, norm_zero]; positivity,
    fun s t hst _ ↦ by rw [sub_zero, hprop, one_mul]; exact Real.exp_le_exp.mpr (by linarith)⟩

private lemma continuous_pert_nonlinearFlow
    {A : ℝ → ℝ →L[ℝ] ℝ} {f : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hA : Continuous A) (hf : Continuous (Function.uncurry f))
    (hφ_loc : LocallyIntegrable φ volume) (hφ_nn : ∀ t, 0 ≤ φ t)
    (hlip : ∀ t x₁ x₂, ‖f t x₁ - f t x₂‖ ≤ φ t * ‖x₁ - x₂‖) (t x : ℝ) :
    Continuous (fun s : ℝ ↦ f s (nonlinearFlow A f s t x)) :=
  hf.comp (continuous_id.prodMk ((continuous_nonlinearFlow hA hf hφ_loc hφ_nn hlip).comp
    (continuous_id.prodMk (continuous_const.prodMk continuous_const))))

/-- Two-dimensional lift of Counterexample 1 on `EuclideanSpace ℝ (Fin 2)`: all printed
hypotheses of Theorem 3.3 hold with `p = 1`, `q = 7 / 8`, `m = 1 / 2`, while
the Hölder bound fails at `t = 0`. -/
theorem not_holder_printed_thm33_euclidean2 :
    ∃ (hA₂ : Continuous ce1Gen2) (hT₂ : IsExpTrichotomyWith ce1Gen2 ce1Fund2 1 0 1 1)
      (hf₂ : Continuous (Function.uncurry ce1Pert2))
      (hbdd : ∀ t v, ‖ce1Pert2 t v‖ ≤ 1 / 4)
      (hlip : ∀ t v₁ v₂, ‖ce1Pert2 t v₁ - ce1Pert2 t v₂‖ ≤ (1 / 4 : ℝ) * ‖v₁ - v₂‖)
      (hsmall : 3 * (1 : ℝ) * (1 / 4) * (1 : ℝ)⁻¹ < 1),
    ∃ y₁ y₂ : EuclideanSpace ℝ (Fin 2), ‖y₁ - y₂‖ < 1 ∧
      ¬ (‖trichotomyConjH hA₂ hT₂ hf₂ hbdd hlip hsmall 0 y₁ -
          trichotomyConjH hA₂ hT₂ hf₂ hbdd hlip hsmall 0 y₂‖ ≤
        (1 + 1) * ‖y₁ - y₂‖ ^ (7 / 8 : ℝ)) := by
  have hA₂ : Continuous ce1Gen2 := continuous_const
  have hf₂ : Continuous (Function.uncurry ce1Pert2) := continuous_liftPert2 continuous_ce1Pert
  have hbdd : ∀ t v, ‖ce1Pert2 t v‖ ≤ 1 / 4 := fun t v ↦ by
    rw [ce1Pert2_def, norm_embedFirst2]; exact norm_ce1Pert_le t _
  have hlip : ∀ t v₁ v₂, ‖ce1Pert2 t v₁ - ce1Pert2 t v₂‖ ≤ (1 / 4 : ℝ) * ‖v₁ - v₂‖ :=
    norm_liftPert2_sub_le (fun _ ↦ by norm_num) norm_ce1Pert_sub_le
  have hflow_lift := nonlinearFlow_lift_embedFirst2 continuous_ce1Gen continuous_ce1Pert hA₂ hf₂
    (locallyIntegrable_const _) (fun _ ↦ by norm_num) norm_ce1Pert_sub_le hlip
    (fun _ x ↦ by ext i; fin_cases i <;> simp [ce1Gen2]) (fun t x ↦ by simp [ce1Pert2_def])
  have hG_lift : ∀ t s w : ℝ,
      trichotomyGreen ce1Fund2 1 0 t s (embedFirst2 w) =
        embedFirst2 (trichotomyGreen ce1Fund 1 0 t s w) := fun t s w ↦ by
    rw [trichotomyGreen_def, trichotomyGreen_def]
    split_ifs <;> ext i <;> fin_cases i <;> simp [ce1Fund2, ContinuousLinearMap.mul_def]
    all_goals ring
  have hL_lift : ∀ t x : ℝ,
      trichotomyConjL ce1Fund2 1 0 ce1Gen2 ce1Pert2 t (embedFirst2 x) =
        embedFirst2 (trichotomyConjL ce1Fund 1 0 ce1Gen ce1Pert t x) := fun t x ↦ by
    rw [trichotomyConjL_apply, trichotomyConjL_apply]
    have hrew : (fun s : ℝ ↦ trichotomyGreen ce1Fund2 1 0 t s
          (ce1Pert2 s (nonlinearFlow ce1Gen2 ce1Pert2 s t (embedFirst2 x)))) =
        fun s : ℝ ↦ embedFirst2CLM (trichotomyGreen ce1Fund 1 0 t s
          (ce1Pert s (nonlinearFlow ce1Gen ce1Pert s t x))) := by
      funext s; rw [hflow_lift s t x]; exact hG_lift t s _
    have hg_cont := continuous_pert_nonlinearFlow continuous_ce1Gen continuous_ce1Pert
      (locallyIntegrable_const _) (fun _ ↦ by norm_num) norm_ce1Pert_sub_le t x
    rw [hrew, embedFirst2CLM.integral_comp_comm
      (integrable_trichotomyGreen_apply_of_bounded continuous_ce1Gen
        isExpTrichotomyWith_ce1 hg_cont ⟨1 / 4, fun s ↦ norm_ce1Pert_le s _⟩ t)]
    ext i; fin_cases i <;> simp
  rcases not_holder_printed_thm33_scalar with ⟨y₁, y₂, hlt1, hnot⟩
  refine ⟨hA₂, isExpTrichotomyWith_ce1_2d, hf₂, hbdd, hlip, by norm_num,
    embedFirst2 y₁, embedFirst2 y₂, by rwa [embedFirst2_sub, norm_embedFirst2],
    not_holder_lift_embedFirst2
      (isEquivalentFunctionPair_trichotomyConj continuous_ce1Gen isExpTrichotomyWith_ce1
        continuous_ce1Pert norm_ce1Pert_le norm_ce1Pert_sub_le (by norm_num))
      (isEquivalentFunctionPair_trichotomyConj hA₂ isExpTrichotomyWith_ce1_2d hf₂ hbdd hlip
        (by norm_num))
      hL_lift hnot⟩

/-- Two-dimensional generator `y' = (-K tanh(K t)) y` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def ce2Gen2 (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (-ce2K * Real.tanh (ce2K * t)) • ContinuousLinearMap.id ℝ _

/-- Two-dimensional fundamental operator `U(t) v = (cosh(K t))⁻¹ v` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def ce2Fund2 (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearEquiv.equivOfInverse
    ((Real.cosh (ce2K * t))⁻¹ • ContinuousLinearMap.id ℝ _)
    (Real.cosh (ce2K * t) • ContinuousLinearMap.id ℝ _)
    (fun v ↦ by simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul,
      mul_inv_cancel₀ (Real.cosh_pos _).ne', one_smul])
    (fun v ↦ by simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul,
      inv_mul_cancel₀ (Real.cosh_pos _).ne', one_smul])

/-- Two-dimensional perturbation `(x₀, x₁) ↦ (ce2Pert t x₀, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def ce2Pert2 (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := embedFirst2 (ce2Pert t (v.ofLp 0))

lemma ce2Pert2_def (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ce2Pert2 t v = embedFirst2 (ce2Pert t (v.ofLp 0)) := rfl

private theorem isExpTrichotomyWith_ce2_2d : IsExpTrichotomyWith ce2Gen2 ce2Fund2 1 1 2 ce2K := by
  have hK : 0 < ce2K := by norm_num [ce2K]
  have hU : IsFundamentalOperator ce2Gen2 ce2Fund2 := fun t ↦ by
    have h2 := (TauCeti.hasDerivAt_inv_cosh_smul (ContinuousLinearMap.id ℝ E2) (ce2K * t)).scomp t
      ((hasDerivAt_id' t).const_mul ce2K)
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [ce2Fund2])).congr_deriv
      ?_
    ext v; simp [ce2Gen2, ce2Fund2]; ring
  have hnorm : ∀ s t : ℝ,
      ‖(ce2Fund2 t : E2 →L[ℝ] E2) * 1 * ((ce2Fund2 s).symm : E2 →L[ℝ] E2)‖ =
        ‖(ce2Fund t : ℝ →L[ℝ] ℝ) * 1 * ((ce2Fund s).symm : ℝ →L[ℝ] ℝ)‖ := fun s t ↦ by
    have hop2 : (ce2Fund2 t : E2 →L[ℝ] E2) * 1 * ((ce2Fund2 s).symm : E2 →L[ℝ] E2) =
        ((Real.cosh (ce2K * t))⁻¹ * Real.cosh (ce2K * s)) • ContinuousLinearMap.id ℝ E2 := by
      ext v; simp [ce2Fund2, ContinuousLinearMap.mul_def]; ring
    have hop1 : (ce2Fund t : ℝ →L[ℝ] ℝ) * 1 * ((ce2Fund s).symm : ℝ →L[ℝ] ℝ) =
        ((Real.cosh (ce2K * t))⁻¹ * Real.cosh (ce2K * s)) • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [ContinuousLinearMap.mul_def]
    rw [hop2, hop1, norm_smul, norm_smul, ContinuousLinearMap.norm_id, ContinuousLinearMap.norm_id]
  have hT1 := isExpTrichotomyWith_ce2
  refine ⟨hU, IsIdempotentElem.one, IsIdempotentElem.one, by norm_num, hK, rfl, by simp,
    fun s t hs hst ↦ (hnorm s t).trans_le (hT1.2.2.2.2.2.2.2.1 s t hs hst),
    fun s t _ _ ↦ by simp only [sub_self, mul_zero, zero_mul, norm_zero]; positivity,
    fun s t hts hs ↦ (hnorm s t).trans_le (hT1.2.2.2.2.2.2.2.2.2.1 s t hts hs),
    fun s t _ _ ↦ by simp only [sub_self, mul_zero, zero_mul, norm_zero]; positivity⟩

/-- Two-dimensional lift of Counterexample 2 on `EuclideanSpace ℝ (Fin 2)`: all printed
hypotheses of Theorem 3.5 hold with `p = 1 / 10`, `q = 999 / 1000`, `m = 20`,
while the Hölder bound fails at `t = 45 / 1000`. -/
theorem not_holder_printed_thm35_euclidean2 :
    ∃ (hA₂ : Continuous ce2Gen2) (hT₂ : IsExpTrichotomyWith ce2Gen2 ce2Fund2 1 1 2 ce2K)
      (hf₂ : Continuous (Function.uncurry ce2Pert2))
      (hbdd : ∀ t v, ‖ce2Pert2 t v‖ ≤ ce2Bump t)
      (hlip : ∀ t v₁ v₂, ‖ce2Pert2 t v₁ - ce2Pert2 t v₂‖ ≤ ce2Bump t * ‖v₁ - v₂‖),
    ∃ y₁ y₂ : EuclideanSpace ℝ (Fin 2), ‖y₁ - y₂‖ < 1 ∧
      ¬ (‖decompConjH hA₂ hT₂ (zero_add 1) (add_zero 1) (by simp) le_rfl le_rfl
            (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) hf₂ integrable_ce2Bump integrable_ce2Bump
            hbdd hlip integral_ce2Bump_lt integral_ce2Bump_lt (by norm_num) (by norm_num)
            (45 / 1000) y₁ -
          decompConjH hA₂ hT₂ (zero_add 1) (add_zero 1) (by simp) le_rfl le_rfl
            (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) hf₂ integrable_ce2Bump integrable_ce2Bump
            hbdd hlip integral_ce2Bump_lt integral_ce2Bump_lt (by norm_num) (by norm_num)
            (45 / 1000) y₂‖ ≤
        (1 + 1 / 10) * ‖y₁ - y₂‖ ^ (999 / 1000 : ℝ)) := by
  have hA₂ : Continuous ce2Gen2 :=
    (continuous_const.mul (Real.continuous_tanh.comp
      (continuous_const.mul continuous_id))).smul continuous_const
  have hf₂ : Continuous (Function.uncurry ce2Pert2) := continuous_liftPert2 continuous_ce2Pert
  have hbdd : ∀ t v, ‖ce2Pert2 t v‖ ≤ ce2Bump t := fun t v ↦ by
    rw [ce2Pert2_def, norm_embedFirst2]; exact norm_ce2Pert_le t _
  have hlip : ∀ t v₁ v₂, ‖ce2Pert2 t v₁ - ce2Pert2 t v₂‖ ≤ ce2Bump t * ‖v₁ - v₂‖ :=
    norm_liftPert2_sub_le ce2Bump_nonneg norm_ce2Pert_sub_le
  have hflow_lift := nonlinearFlow_lift_embedFirst2 continuous_ce2Gen continuous_ce2Pert hA₂ hf₂
    integrable_ce2Bump.locallyIntegrable ce2Bump_nonneg norm_ce2Pert_sub_le hlip
    (fun t x ↦ by ext i; fin_cases i <;> simp [ce2Gen2]) (fun t x ↦ by simp [ce2Pert2_def])
  have hG_lift : ∀ t s w : ℝ,
      decompGreen ce2Fund2 0 1 0 t s (embedFirst2 w) =
        embedFirst2 (decompGreen ce2Fund 0 1 0 t s w) := fun t s w ↦ by
    rw [decompGreen_def, decompGreen_def]
    split_ifs <;> ext i <;> fin_cases i <;> simp [ce2Fund2, ContinuousLinearMap.mul_def]
    all_goals ring
  have hL_lift : ∀ t x : ℝ,
      decompConjL ce2Fund2 0 1 0 ce2Gen2 ce2Pert2 t (embedFirst2 x) =
        embedFirst2 (decompConjL ce2Fund 0 1 0 ce2Gen ce2Pert t x) := fun t x ↦ by
    rw [decompConjL_apply, decompConjL_apply]
    have hrew : (fun s : ℝ ↦ decompGreen ce2Fund2 0 1 0 t s
          (ce2Pert2 s (nonlinearFlow ce2Gen2 ce2Pert2 s t (embedFirst2 x)))) =
        fun s : ℝ ↦ embedFirst2CLM (decompGreen ce2Fund 0 1 0 t s
          (ce2Pert s (nonlinearFlow ce2Gen ce2Pert s t x))) := by
      funext s; rw [hflow_lift s t x]; exact hG_lift t s _
    have hg_cont := continuous_pert_nonlinearFlow continuous_ce2Gen continuous_ce2Pert
      integrable_ce2Bump.locallyIntegrable ce2Bump_nonneg norm_ce2Pert_sub_le t x
    have hae : (fun s : ℝ ↦ decompGreen ce2Fund 0 1 0 t s
          (ce2Pert s (nonlinearFlow ce2Gen ce2Pert s t x))) =ᶠ[ae volume]
        fun s : ℝ ↦ trichotomyGreen ce2Fund 1 1 t s
          (ce2Pert s (nonlinearFlow ce2Gen ce2Pert s t x)) := by
      have h1 := decompGreen_ae_eq_trichotomyGreen ce2Fund
        (by simp : (1 : ℝ →L[ℝ] ℝ) + 1 - 1 * 1 = 1) t
      rw [sub_self, mul_one] at h1; filter_upwards [h1] with s hs
      exact congrArg (fun g ↦ g (ce2Pert s (nonlinearFlow ce2Gen ce2Pert s t x))) hs
    rw [hrew, embedFirst2CLM.integral_comp_comm
      ((integrable_trichotomyGreen_apply_of_integrable_bound continuous_ce2Gen
        isExpTrichotomyWith_ce2 hg_cont
        ⟨ce2Bump, integrable_ce2Bump, fun s ↦ norm_ce2Pert_le s _⟩ t).congr hae.symm)]
    ext i; fin_cases i <;> simp
  rcases not_holder_printed_thm35_scalar with ⟨y₁, y₂, hlt1, hnot⟩
  refine ⟨hA₂, isExpTrichotomyWith_ce2_2d, hf₂, hbdd, hlip,
    embedFirst2 y₁, embedFirst2 y₂, by rwa [embedFirst2_sub, norm_embedFirst2],
    not_holder_lift_embedFirst2
      (isEquivalentFunctionPair_decompConj continuous_ce2Gen isExpTrichotomyWith_ce2
        (zero_add 1) (add_zero 1) (by simp) le_rfl le_rfl (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
        continuous_ce2Pert integrable_ce2Bump integrable_ce2Bump norm_ce2Pert_le norm_ce2Pert_sub_le
        integral_ce2Bump_lt integral_ce2Bump_lt (by norm_num) (by norm_num) (by norm_num))
      (isEquivalentFunctionPair_decompConj hA₂ isExpTrichotomyWith_ce2_2d
        (zero_add 1) (add_zero 1) (by simp) le_rfl le_rfl (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
        hf₂ integrable_ce2Bump integrable_ce2Bump hbdd hlip integral_ce2Bump_lt integral_ce2Bump_lt
        (by norm_num) (by norm_num) (by norm_num)) hL_lift hnot⟩

end Euclidean2Lifts

end Papers.arxiv_2303_00151

