module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeniya Burtseva, Lech Maligranda, "A new
   result on boundedness of the Riesz potential in central Morrey-Orlicz spaces",
   arXiv:2302.09538, https://arxiv.org/abs/2302.09538. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09538.InverseOrlicz
public import Papers.arxiv_2302_09538.PowerCase

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Piecewise Logarithmic-Power Morrey–Orlicz Profiles (Example 3)

This module formalizes the two-branch logarithmic-power inverse Orlicz profiles of Example 3 in
Burtseva and Maligranda's paper (`arXiv:2302.09538v1`), proves that they satisfy the integral
conditions `(1)` and `(2')` while violating the stronger condition `(2)`, and deduces strong and
weak boundedness of the Riesz potential between the corresponding central Morrey–Orlicz spaces
under standard Lean axioms.

## Main declarations

* **Inverse profiles**: `example3PhiInv`, `example3PhiInv_le_rpow_p₂`, and `example3PsiInv`.
* **Sharpness of concavity and printed-bound disproofs**: `example3_not_youngFunction_of_sqrt_lt`,
  `example3_errata_counterexample`, and `not_example3_orliczFun_of_printed_bounds`.
* **Bundled Orlicz functions and complementary `Δ₂`**: `example3PhiOrliczFun`,
  `example3PsiOrliczFun`, and `satisfiesPaperDelta2_youngComplement_example3PhiOrliczFun`.
* **Integral conditions and Riesz potential boundedness**: `example3_condPhi14`,
  `example3_condOrlicz15_2`, `example3_not_condOrlicz15`, `example3_bounded`,
  `example3_weak_bounded`, and `example3_nonvacuity_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.09538v1`), Section 2,
Example 3 (`\label{ex3}`, lines 569–591).

## Formalization notes

In `main.tex:588` (`arXiv:2302.09538v1`), Example 3 states the
upper-branch logarithmic exponent condition as `0 < b ≤ 1 / p₂`. However, for `Φ⁻¹` to be the
inverse of a convex Young or Orlicz function, `u ↦ u ^ (1 / p₂) * (1 + log u) ^ (-b)` must be
concave on `[1, ∞)`, which holds if and only if `0 < b ≤ √(1 - 1 / p₂) - (1 - 1 / p₂)` (matching
the condition stated in Example 1 at `main.tex:536`). Whenever
`√(1 - 1 / p₂) - (1 - 1 / p₂) < b ≤ 1 / p₂`, no `IsYoungFunction` or
`MusielakOrliczSeq.OrliczFun` has inverse `example3PhiInv p₁ p₂ a b` on `(0, ∞)`, as established
in general by `example3_not_youngFunction_of_sqrt_lt` and
`not_example3_orliczFun_of_printed_bounds`, and at an explicit parameter tuple satisfying all
printed Example 3 assumptions by `example3_errata_counterexample`. Under the sharp concavity bound
`0 < b ≤ √(1 - 1 / p₂) - (1 - 1 / p₂)`, all conclusions of Example 3 hold
(`example3_bounded` and `example3_weak_bounded`).
-/

public noncomputable section

namespace Papers.arxiv_2302_09538

open Filter MeasureTheory Metric PaperLib Set Topology
open scoped ENNReal NNReal

section Profiles

/-- Source inverse profile `Φ⁻¹` with lower branch `u ^ (1 / p₁) * (1 - log u) ^ a` on `(0, 1]`,
upper branch `u ^ (1 / p₂) * (1 + log u) ^ (-b)` on `[1, ∞)`, and `0` on `(-∞, 0]`. -/
def example3PhiInv (p₁ p₂ a b u : ℝ) : ℝ := piecewiseLogPowerInv (1 / p₁) 1 a (1 / p₂) b u

/-- Function-level definitional formula for `example3PhiInv`. -/
theorem example3PhiInv_def (p₁ p₂ a b : ℝ) :
    example3PhiInv p₁ p₂ a b = piecewiseLogPowerInv (1 / p₁) 1 a (1 / p₂) b := by rfl

/-- Pointwise definitional formula for `example3PhiInv`. -/
@[simp, grind =] theorem example3PhiInv_apply (p₁ p₂ a b u : ℝ) :
    example3PhiInv p₁ p₂ a b u = piecewiseLogPowerInv (1 / p₁) 1 a (1 / p₂) b u := by rfl

/-- On `(-∞, 0]`, `example3PhiInv` vanishes. -/
theorem example3PhiInv_of_nonpos (p₁ p₂ a b : ℝ) {u : ℝ} (hu : u ≤ 0) :
    example3PhiInv p₁ p₂ a b u = 0 := piecewiseLogPowerInv_of_nonpos _ _ _ _ _ hu

/-- At `0`, `example3PhiInv` evaluates to `0`. -/
theorem example3PhiInv_zero (p₁ p₂ a b : ℝ) :
    example3PhiInv p₁ p₂ a b 0 = 0 := piecewiseLogPowerInv_zero _ _ _ _ _

/-- On `(0, 1]`, `example3PhiInv` equals `u ^ (1 / p₁) * (1 - log u) ^ a`. -/
theorem example3PhiInv_of_Ioc (p₁ p₂ a b : ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    example3PhiInv p₁ p₂ a b u = u ^ (1 / p₁) * (1 - Real.log u) ^ a := by
  rw [example3PhiInv_apply, piecewiseLogPowerInv_of_Ioc _ _ _ _ _ hu0 hu1, one_mul]

/-- On `[1, ∞)`, `example3PhiInv` equals `u ^ (1 / p₂) * (1 + log u) ^ (-b)`. -/
theorem example3PhiInv_of_ge_one (p₁ p₂ a b : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    example3PhiInv p₁ p₂ a b u = u ^ (1 / p₂) * (1 + Real.log u) ^ (-b) :=
  piecewiseLogPowerInv_of_ge_one _ _ _ _ _ hu

/-- Global power majorant `example3PhiInv p₁ p₂ a b y ≤ y ^ (1 / p₂)` on `[0, ∞)` whenever
`1 < p₁ < p₂`, `0 < a ≤ 1 / p₁ - 1 / p₂`, and `0 ≤ b`. -/
theorem example3PhiInv_le_rpow_p₂ {p₁ p₂ a b y : ℝ} (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂)
    (ha0 : 0 < a) (ha : a ≤ 1 / p₁ - 1 / p₂) (hb0 : 0 ≤ b) (hy : 0 ≤ y) :
    example3PhiInv p₁ p₂ a b y ≤ y ^ (1 / p₂) := by
  have hp₂0 : 0 < p₂ := (zero_lt_one.trans hp₁).trans hp₁₂
  rcases eq_or_lt_of_le hy with rfl | hy0
  · rw [example3PhiInv_zero, Real.zero_rpow (one_div_pos.2 hp₂0).ne']
  · rcases le_or_gt y 1 with hy1 | hy1
    · rw [example3PhiInv_of_Ioc p₁ p₂ a b hy0 hy1]
      have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.2 hy0)
      rw [Real.log_inv] at hlog_inv
      have hpow_a : (1 - Real.log y) ^ a ≤ y ^ (-a) :=
        (Real.rpow_le_rpow (by linarith [Real.log_nonpos hy0.le hy1]) (by linarith)
          ha0.le).trans_eq (by rw [Real.inv_rpow hy0.le, Real.rpow_neg hy0.le])
      exact ((mul_le_mul_of_nonneg_left hpow_a (Real.rpow_nonneg hy0.le _)).trans_eq
        (Real.rpow_add hy0 (1 / p₁) (-a)).symm).trans
        (Real.rpow_le_rpow_of_exponent_ge hy0 hy1 (by linarith))
    · rw [example3PhiInv_of_ge_one p₁ p₂ a b hy1.le]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hy0.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.log_nonneg hy1.le])
          (neg_nonpos.2 hb0))

/-- Target inverse profile `Ψ⁻¹` with lower branch
`u ^ (1 / q₁) * (1 - ((1 - λ) / (1 - μ)) * log u) ^ a` on `(0, 1]`, upper branch `u ^ (1 / q₂)`
on `[1, ∞)`, and `0` on `(-∞, 0]`. -/
def example3PsiInv (lam mu q₁ q₂ a u : ℝ) : ℝ :=
  piecewiseLogPowerInv (1 / q₁) ((1 - lam) / (1 - mu)) a (1 / q₂) 0 u

/-- Function-level definitional formula for `example3PsiInv`. -/
theorem example3PsiInv_def (lam mu q₁ q₂ a : ℝ) :
    example3PsiInv lam mu q₁ q₂ a =
      piecewiseLogPowerInv (1 / q₁) ((1 - lam) / (1 - mu)) a (1 / q₂) 0 := by rfl

/-- Pointwise definitional formula for `example3PsiInv`. -/
@[simp, grind =] theorem example3PsiInv_apply (lam mu q₁ q₂ a u : ℝ) :
    example3PsiInv lam mu q₁ q₂ a u =
      piecewiseLogPowerInv (1 / q₁) ((1 - lam) / (1 - mu)) a (1 / q₂) 0 u := by rfl

/-- On `(-∞, 0]`, `example3PsiInv` vanishes. -/
theorem example3PsiInv_of_nonpos (lam mu q₁ q₂ a : ℝ) {u : ℝ} (hu : u ≤ 0) :
    example3PsiInv lam mu q₁ q₂ a u = 0 := piecewiseLogPowerInv_of_nonpos _ _ _ _ _ hu

/-- At `0`, `example3PsiInv` evaluates to `0`. -/
theorem example3PsiInv_zero (lam mu q₁ q₂ a : ℝ) :
    example3PsiInv lam mu q₁ q₂ a 0 = 0 := piecewiseLogPowerInv_zero _ _ _ _ _

/-- On `(0, 1]`, `example3PsiInv` equals
`u ^ (1 / q₁) * (1 - ((1 - λ) / (1 - μ)) * log u) ^ a`. -/
theorem example3PsiInv_of_Ioc (lam mu q₁ q₂ a : ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    example3PsiInv lam mu q₁ q₂ a u =
      u ^ (1 / q₁) * (1 - (1 - lam) / (1 - mu) * Real.log u) ^ a :=
  piecewiseLogPowerInv_of_Ioc _ _ _ _ _ hu0 hu1

/-- On `[1, ∞)`, `example3PsiInv` equals `u ^ (1 / q₂)`. -/
theorem example3PsiInv_of_ge_one (lam mu q₁ q₂ a : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    example3PsiInv lam mu q₁ q₂ a u = u ^ (1 / q₂) := by
  rw [example3PsiInv_apply, piecewiseLogPowerInv_of_ge_one _ _ _ _ _ hu, neg_zero, Real.rpow_zero,
    mul_one]

end Profiles

section DisproofAndCounterexample

/-- Whenever `1 < p₂` and `√(1 - 1 / p₂) - (1 - 1 / p₂) < b`, `example3PhiInv p₁ p₂ a b` fails to
be concave on `(0, ∞)`, so neither a Young function `Φ₀` nor a finite-valued Orlicz function `Φ`
can have inverse `example3PhiInv p₁ p₂ a b` on `(0, ∞)`. -/
theorem example3_not_youngFunction_of_sqrt_lt {p₂ b : ℝ} (hp₂ : 1 < p₂)
    (hb : Real.sqrt (1 - 1 / p₂) - (1 - 1 / p₂) < b) (p₁ a : ℝ) :
    (¬ ∃ Φ₀ : ℝ≥0 → ℝ≥0∞, IsYoungFunction Φ₀ ∧
        ∀ u : ℝ, 0 < u → youngInv Φ₀ (ENNReal.ofReal u) =
          ENNReal.ofReal (example3PhiInv p₁ p₂ a b u)) ∧
      (¬ ∃ Φ : MusielakOrliczSeq.OrliczFun,
        ∀ u : ℝ, 0 < u → Φ.inv u = example3PhiInv p₁ p₂ a b u) := by
  have hnot_conc : ¬ ConcaveOn ℝ (Set.Ioi 0) (example3PhiInv p₁ p₂ a b) :=
    not_concaveOn_Ioi_zero_of_eqOn_Ici_one_rpow_log_neg ((div_lt_one (zero_lt_one.trans hp₂)).2 hp₂)
      hb (fun u hu ↦ example3PhiInv_of_ge_one p₁ p₂ a b hu)
  refine ⟨fun ⟨Φ₀, hΦ₀, hinv⟩ ↦ hnot_conc (concaveOn_Ioi_of_youngInv_eq hΦ₀ hinv),
    fun ⟨Φ, hinv⟩ ↦ hnot_conc ⟨convex_Ioi 0, fun x hx y hy c d hc hd hcd ↦ ?_⟩⟩
  have hz : 0 < c * x + d * y := by
    simpa only [Set.mem_Ioi, smul_eq_mul] using (convex_Ioi (0 : ℝ)) hx hy hc hd hcd
  simpa only [smul_eq_mul, hinv x hx, hinv y hy, hinv (c * x + d * y) hz] using
    ((concaveOn_inv_orliczFun Φ).subset Ioi_subset_Ici_self (convex_Ioi 0)).2 hx hy hc hd hcd

/-- Explicit counterexample at `n = 4`, `α = 1`, `λ = 1 / 3`, `μ = 1 / 2`, `p₁ = 6 / 5`,
`p₂ = 4 / 3`, `q₁ = 12 / 7`, `q₂ = 2`, `a = 1 / 36`, and `b = 1 / 2`: all printed assumptions hold
simultaneously (including `0 < b ≤ 1 / p₂`), yet `√(1 - 1 / p₂) - (1 - 1 / p₂) = 1 / 4 < b` and no
`IsYoungFunction` or `MusielakOrliczSeq.OrliczFun` has inverse
`example3PhiInv (6 / 5) (4 / 3) (1 / 36) (1 / 2)` on `(0, ∞)`. -/
theorem example3_errata_counterexample :
    ((0 : ℝ) < 1 ∧ (1 : ℝ) < (4 : ℕ)) ∧
      ((0 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1) ∧
      ((1 : ℝ) < 6 / 5 ∧ (6 / 5 : ℝ) < 4 / 3) ∧ ((1 : ℝ) < 12 / 7 ∧ (12 / 7 : ℝ) < 2) ∧
      ((1 : ℝ) / (6 / 5) - 1 / (4 : ℕ) = 1 / (12 / 7) ∧
        (1 : ℝ) / (4 / 3) - 1 / (4 : ℕ) = 1 / 2) ∧
      ((1 / 3 : ℝ) / (4 / 3) = (1 / 2) / 2 ∧ (1 / 3 : ℝ) / (6 / 5) < (1 / 2) / (12 / 7)) ∧
      ((0 : ℝ) < 1 / 36 ∧
        (1 / 36 : ℝ) ≤ (1 - 1 / 2) / (1 - 1 / 3) * (1 / (12 / 7) - 1 / 2)) ∧
      ((0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / (4 / 3)) ∧
      Real.sqrt (1 - 1 / (4 / 3)) - (1 - 1 / (4 / 3)) < 1 / 2 ∧
      (¬ ∃ Φ₀ : ℝ≥0 → ℝ≥0∞, IsYoungFunction Φ₀ ∧
        ∀ u : ℝ, 0 < u → youngInv Φ₀ (ENNReal.ofReal u) =
          ENNReal.ofReal (example3PhiInv (6 / 5) (4 / 3) (1 / 36) (1 / 2) u)) ∧
      (¬ ∃ Φ : MusielakOrliczSeq.OrliczFun,
        ∀ u : ℝ, 0 < u → Φ.inv u = example3PhiInv (6 / 5) (4 / 3) (1 / 36) (1 / 2) u) := by
  have hsqrt : Real.sqrt (1 - 1 / (4 / 3 : ℝ)) - (1 - 1 / (4 / 3 : ℝ)) < 1 / 2 := by
    rw [show (1 : ℝ) - 1 / (4 / 3) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hno := example3_not_youngFunction_of_sqrt_lt (p₂ := 4 / 3) (b := 1 / 2)
    (by norm_num) hsqrt (6 / 5) (1 / 36)
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    hsqrt, hno.1, hno.2⟩

/-- Universal refutation of the printed Example 3 hypothesis `0 < b ≤ 1 / p₂` under all standing
and local hypotheses of Example 3 (`main.tex:569–591`): there exist parameters satisfying every
printed hypothesis for which neither an `IsYoungFunction` nor a `MusielakOrliczSeq.OrliczFun`
realizes `example3PhiInv p₁ p₂ a b` on `(0, ∞)`. -/
theorem not_example3_orliczFun_of_printed_bounds :
    ¬ ∀ (n : ℕ) (α lam mu p₁ p₂ q₁ q₂ a b : ℝ),
      0 < α → α < (n : ℝ) → 0 < lam → lam < 1 → 0 < mu → mu < 1 →
      1 < p₁ → p₁ < p₂ → 1 < q₁ → q₁ < q₂ →
      1 / p₁ - α / n = 1 / q₁ → 1 / p₂ - α / n = 1 / q₂ →
      lam / p₂ = mu / q₂ → lam / p₁ < mu / q₁ →
      0 < a → a ≤ (1 - mu) / (1 - lam) * (1 / q₁ - 1 / q₂) →
      0 < b → b ≤ 1 / p₂ →
      (∃ Φ₀ : ℝ≥0 → ℝ≥0∞, IsYoungFunction Φ₀ ∧
          ∀ u : ℝ, 0 < u → youngInv Φ₀ (ENNReal.ofReal u) =
            ENNReal.ofReal (example3PhiInv p₁ p₂ a b u)) ∧
        (∃ Φ : MusielakOrliczSeq.OrliczFun,
          ∀ u : ℝ, 0 < u → Φ.inv u = example3PhiInv p₁ p₂ a b u) := by
  intro hall
  obtain ⟨hα, hlam, hp, hq, hpq, hrel, ha, hb, _, hno0, _⟩ := example3_errata_counterexample
  obtain ⟨hΦ₀, _⟩ := hall 4 1 (1 / 3) (1 / 2) (6 / 5) (4 / 3) (12 / 7) 2 (1 / 36) (1 / 2)
    hα.1 hα.2 hlam.1 hlam.2.1 hlam.2.2.1 hlam.2.2.2 hp.1 hp.2 hq.1 hq.2
    hpq.1 hpq.2 hrel.1 hrel.2 ha.1 ha.2 hb.1 hb.2
  exact hno0 hΦ₀

end DisproofAndCounterexample

section RepairedExample3

/-- From `0 < α < n`, `0 < λ`, `1 < p₁ < p₂`, `1 < q₁ < q₂`, `1 / p₂ - α / n = 1 / q₂`, and
`λ / p₂ = μ / q₂`, one necessarily has `λ < μ`. -/
theorem example3_lam_lt_mu {n : ℕ} {α lam mu p₁ p₂ q₁ q₂ : ℝ} (hα : 0 < α) (hαn : α < (n : ℝ))
    (hlam0 : 0 < lam) (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hq₁ : 1 < q₁) (hq₁₂ : q₁ < q₂)
    (hpq₂ : 1 / p₂ - α / n = 1 / q₂) (hrel₂ : lam / p₂ = mu / q₂) : lam < mu := by
  have hp₂0 : 0 < p₂ := (zero_lt_one.trans hp₁).trans hp₁₂
  have hq₂0 : 0 < q₂ := (zero_lt_one.trans hq₁).trans hq₁₂
  have hp₂_lt_q₂ : p₂ < q₂ :=
    (one_div_lt_one_div hq₂0 hp₂0).1 (by linarith [div_pos hα (hα.trans hαn)])
  rw [(div_eq_iff hq₂0.ne').1 hrel₂.symm, div_mul_eq_mul_div, mul_div_assoc]
  exact lt_mul_of_one_lt_right hlam0 ((one_lt_div hp₂0).2 hp₂_lt_q₂)

/-- Upper-branch critical threshold `p₂ < n * (1 - λ) / α` deduced from `0 < α < n`, `μ < 1`,
`1 < p₁ < p₂`, `1 < q₁ < q₂`, `1 / p₂ - α / n = 1 / q₂`, and `λ / p₂ = μ / q₂`. -/
theorem example3_p₂_lt_top {n : ℕ} {α lam mu p₁ p₂ q₁ q₂ : ℝ} (hα : 0 < α) (hαn : α < (n : ℝ))
    (hmu1 : mu < 1) (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hq₁ : 1 < q₁) (hq₁₂ : q₁ < q₂)
    (hpq₂ : 1 / p₂ - α / n = 1 / q₂) (hrel₂ : lam / p₂ = mu / q₂) :
    p₂ < (n : ℝ) * (1 - lam) / α := by
  have hn0 : (0 : ℝ) < n := hα.trans hαn
  have hp₂0 : 0 < p₂ := (zero_lt_one.trans hp₁).trans hp₁₂
  have hq₂0 : 0 < q₂ := (zero_lt_one.trans hq₁).trans hq₁₂
  have hid : (1 - lam) / p₂ - α / n = (1 - mu) / q₂ := by rw [sub_div, sub_div]; linarith
  have hlt : α / n < (1 - lam) / p₂ := by linarith [div_pos (sub_pos.2 hmu1) hq₂0]
  rw [div_lt_div_iff₀ hn0 hp₂0] at hlt; exact (lt_div_iff₀ hα).2 (by linarith)

/-- From the parameter relations and `a ≤ ((1 - μ) / (1 - λ)) * (1 / q₁ - 1 / q₂)`, one has
`a ≤ 1 / p₁ - 1 / p₂`. -/
theorem example3_a_le_inv_sub {n : ℕ} {α lam mu p₁ p₂ q₁ q₂ a : ℝ} (hα : 0 < α)
    (hαn : α < (n : ℝ)) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hq₁ : 1 < q₁) (hq₁₂ : q₁ < q₂)
    (hpq₁ : 1 / p₁ - α / n = 1 / q₁) (hpq₂ : 1 / p₂ - α / n = 1 / q₂)
    (hrel₂ : lam / p₂ = mu / q₂) (ha : a ≤ (1 - mu) / (1 - lam) * (1 / q₁ - 1 / q₂)) :
    a ≤ 1 / p₁ - 1 / p₂ := by
  have hlam_lt_mu := example3_lam_lt_mu hα hαn hlam0 hp₁ hp₁₂ hq₁ hq₁₂ hpq₂ hrel₂
  have hratio_le : (1 - mu) / (1 - lam) ≤ 1 := (div_le_one (sub_pos.2 hlam1)).2 (by linarith)
  have hp_diff_pos : 0 < 1 / p₁ - 1 / p₂ := sub_pos.2
    ((one_div_lt_one_div ((zero_lt_one.trans hp₁).trans hp₁₂) (zero_lt_one.trans hp₁)).2 hp₁₂)
  rw [show 1 / q₁ - 1 / q₂ = 1 / p₁ - 1 / p₂ by linarith] at ha
  exact ha.trans ((mul_le_mul_of_nonneg_right hratio_le hp_diff_pos.le).trans_eq (one_mul _))

/-- Bundled finite-valued Orlicz function `Φ` whose monotone inverse is `example3PhiInv p₁ p₂ a b`,
constructed under `1 < p₁ < p₂`, `0 ≤ a ≤ 1 / p₁ - 1 / p₂`, and
`0 ≤ b ≤ √(1 - 1 / p₂) - (1 - 1 / p₂)`. -/
def example3PhiOrliczFun {p₁ p₂ a b : ℝ} (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (ha0 : 0 ≤ a)
    (ha : a ≤ 1 / p₁ - 1 / p₂) (hb0 : 0 ≤ b) (hb : b ≤ Real.sqrt (1 - 1 / p₂) - (1 - 1 / p₂)) :
    MusielakOrliczSeq.OrliczFun :=
  have hp₁0 : 0 < p₁ := zero_lt_one.trans hp₁
  have hp₂ : 1 < p₂ := hp₁.trans hp₁₂
  have hp₂0 : 0 < p₂ := zero_lt_one.trans hp₂
  piecewiseLogPowerOrliczFun
    (one_div_pos.2 hp₁0) ((div_lt_one hp₁0).2 hp₁) le_rfl ha0 (by linarith [one_div_pos.2 hp₂0])
    (one_div_pos.2 hp₂0) ((div_lt_one hp₂0).2 hp₂) hb0 hb (by linarith)

/-- The monotone inverse of `example3PhiOrliczFun` is `example3PhiInv p₁ p₂ a b`. -/
@[simp, grind =] theorem inv_example3PhiOrliczFun {p₁ p₂ a b : ℝ} (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂)
    (ha0 : 0 ≤ a) (ha : a ≤ 1 / p₁ - 1 / p₂) (hb0 : 0 ≤ b)
    (hb : b ≤ Real.sqrt (1 - 1 / p₂) - (1 - 1 / p₂)) (y : ℝ) :
    (example3PhiOrliczFun hp₁ hp₁₂ ha0 ha hb0 hb).inv y = example3PhiInv p₁ p₂ a b y := by
  dsimp [example3PhiOrliczFun, example3PhiInv]
  exact inv_piecewiseLogPowerOrliczFun _ _ _ _ _ _ _ _ _ _ y

/-- The Young complement `Φ*` of `example3PhiOrliczFun` satisfies `SatisfiesPaperDelta2`. -/
theorem satisfiesPaperDelta2_youngComplement_example3PhiOrliczFun {p₁ p₂ a b : ℝ} (hp₁ : 1 < p₁)
    (hp₁₂ : p₁ < p₂) (ha0 : 0 ≤ a) (ha : a ≤ 1 / p₁ - 1 / p₂) (hb0 : 0 ≤ b)
    (hb : b ≤ Real.sqrt (1 - 1 / p₂) - (1 - 1 / p₂)) :
    SatisfiesPaperDelta2
      (youngComplement (ofRealYoung (example3PhiOrliczFun hp₁ hp₁₂ ha0 ha hb0 hb))) := by
  dsimp [example3PhiOrliczFun]
  exact satisfiesPaperDelta2_youngComplement_piecewiseLogPowerOrliczFun _ _ _ _ _ _ _ _ _ _
    ((one_div_le_one_div ((zero_lt_one.trans hp₁).trans hp₁₂) (zero_lt_one.trans hp₁)).2 hp₁₂.le)

/-- Bundled finite-valued Orlicz function `Ψ` whose monotone inverse is
`example3PsiInv lam mu q₁ q₂ a`, constructed under `λ ≤ μ < 1`, `1 < q₁ < q₂`, and
`0 ≤ a ≤ ((1 - μ) / (1 - λ)) * (1 / q₁ - 1 / q₂)`. -/
def example3PsiOrliczFun {lam mu q₁ q₂ a : ℝ} (hlam_mu : lam ≤ mu) (hmu1 : mu < 1)
    (hq₁ : 1 < q₁) (hq₁₂ : q₁ < q₂) (ha0 : 0 ≤ a)
    (ha : a ≤ (1 - mu) / (1 - lam) * (1 / q₁ - 1 / q₂)) : MusielakOrliczSeq.OrliczFun :=
  have hq₁0 : 0 < q₁ := zero_lt_one.trans hq₁
  have hq₂ : 1 < q₂ := hq₁.trans hq₁₂
  have hq₂0 : 0 < q₂ := zero_lt_one.trans hq₂
  have h1mu : 0 < 1 - mu := sub_pos.2 hmu1
  have h1lam : 0 < 1 - lam := by linarith
  have hca_diff : (1 - lam) / (1 - mu) * a ≤ 1 / q₁ - 1 / q₂ := by
    have hmul := mul_le_mul_of_nonneg_left ha (div_nonneg h1lam.le h1mu.le)
    rwa [← mul_assoc, div_mul_div_cancel₀ h1mu.ne', div_self h1lam.ne', one_mul] at hmul
  have hsqrt_nn : 0 ≤ Real.sqrt (1 - 1 / q₂) - (1 - 1 / q₂) := by
    have hle_sqrt : 1 - 1 / q₂ ≤ Real.sqrt (1 - 1 / q₂) :=
      Real.le_sqrt_of_sq_le (by nlinarith [(div_lt_one hq₂0).2 hq₂, one_div_pos.2 hq₂0])
    linarith
  have hc : 1 ≤ (1 - lam) / (1 - mu) := (one_le_div h1mu).2 (by linarith)
  piecewiseLogPowerOrliczFun
    (one_div_pos.2 hq₁0) ((div_lt_one hq₁0).2 hq₁) hc ha0
    (by linarith [one_div_pos.2 hq₂0]) (one_div_pos.2 hq₂0) ((div_lt_one hq₂0).2 hq₂)
    le_rfl hsqrt_nn (by linarith)

/-- The monotone inverse of `example3PsiOrliczFun` is `example3PsiInv lam mu q₁ q₂ a`. -/
@[simp, grind =] theorem inv_example3PsiOrliczFun {lam mu q₁ q₂ a : ℝ} (hlam_mu : lam ≤ mu)
    (hmu1 : mu < 1) (hq₁ : 1 < q₁) (hq₁₂ : q₁ < q₂) (ha0 : 0 ≤ a)
    (ha : a ≤ (1 - mu) / (1 - lam) * (1 / q₁ - 1 / q₂)) (y : ℝ) :
    (example3PsiOrliczFun hlam_mu hmu1 hq₁ hq₁₂ ha0 ha).inv y =
      example3PsiInv lam mu q₁ q₂ a y := by
  dsimp [example3PsiOrliczFun, example3PsiInv]
  exact inv_piecewiseLogPowerOrliczFun _ _ _ _ _ _ _ _ _ _ y

private lemma one_add_log_rpow_le {a σ x : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hx : 1 ≤ x) :
    (1 + Real.log x) ^ a ≤ (min 1 (σ / a))⁻¹ ^ a * x ^ σ := by
  set η : ℝ := min 1 (σ / a)
  have hη0 : 0 < η := lt_min zero_lt_one (div_pos hσ ha)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηa : η * a ≤ σ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le).trans_eq (div_mul_cancel₀ σ ha.ne')
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h1 : 1 + Real.log x ≤ η⁻¹ * x ^ η := (le_inv_mul_iff₀ hη0).2
    ((by nlinarith [Real.log_nonneg hx] : η * (1 + Real.log x) ≤ Real.log x * η + 1).trans
      (Real.rpow_def_of_pos hx0 η ▸ Real.add_one_le_exp (Real.log x * η)))
  calc (1 + Real.log x) ^ a
      ≤ (η⁻¹ * x ^ η) ^ a := Real.rpow_le_rpow (by linarith [Real.log_nonneg hx]) h1 ha.le
    _ = η⁻¹ ^ a * x ^ (η * a) := by
        rw [Real.mul_rpow (inv_nonneg.2 hη0.le) (Real.rpow_nonneg hx0.le η), ← Real.rpow_mul hx0.le]
    _ ≤ η⁻¹ ^ a * x ^ σ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hηa)
        (Real.rpow_nonneg (inv_nonneg.2 hη0.le) a)

private lemma rpow_div_rpow_one_div {r y c p : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y) :
    (r ^ c / y) ^ (1 / p) = r ^ (c / p) * y ^ (-(1 / p)) := by
  rw [Real.div_rpow (Real.rpow_nonneg hr c) hy, ← Real.rpow_mul hr, mul_one_div,
    div_eq_mul_inv (r ^ (c / p)), ← Real.rpow_neg hy]

private lemma lintegral_Ioi_rpow_neg_eq {u s : ℝ} (hs : s < 0) (hu : 0 < u) :
    ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (s - 1)) = ENNReal.ofReal (u ^ s / (-s)) := by
  rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hu,
    show s - 1 + 1 = s by ring, neg_div, div_neg]

/-- Verification of the tail integral condition `CondPhi14` for `example3PhiOrliczFun` and
`example3PsiOrliczFun`. -/
theorem example3_condPhi14 {n : ℕ} {α lam mu p₁ p₂ q₁ q₂ a b : ℝ} (hα : 0 < α)
    (hαn : α < (n : ℝ)) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hmu1 : mu < 1)
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hq₁ : 1 < q₁) (hq₁₂ : q₁ < q₂)
    (hpq₁ : 1 / p₁ - α / n = 1 / q₁) (hpq₂ : 1 / p₂ - α / n = 1 / q₂)
    (hrel₂ : lam / p₂ = mu / q₂) (hrel₁ : lam / p₁ < mu / q₁)
    (ha0 : 0 < a) (ha : a ≤ (1 - mu) / (1 - lam) * (1 / q₁ - 1 / q₂))
    (hb0 : 0 < b) (hb : b ≤ Real.sqrt (1 - 1 / p₂) - (1 - 1 / p₂)) :
    ∃ C₁ : ℝ, CondPhi14 n α lam mu C₁
      (example3PhiOrliczFun hp₁ hp₁₂ ha0.le
        (example3_a_le_inv_sub hα hαn hlam0 hlam1 hp₁ hp₁₂ hq₁ hq₁₂ hpq₁ hpq₂ hrel₂ ha) hb0.le hb)
      (example3PsiOrliczFun (example3_lam_lt_mu hα hαn hlam0 hp₁ hp₁₂ hq₁ hq₁₂ hpq₂ hrel₂).le
        hmu1 hq₁ hq₁₂ ha0.le ha) := by
  set ha_sub := example3_a_le_inv_sub hα hαn hlam0 hlam1 hp₁ hp₁₂ hq₁ hq₁₂ hpq₁ hpq₂ hrel₂ ha
  set Φ := example3PhiOrliczFun hp₁ hp₁₂ ha0.le ha_sub hb0.le hb
  set Ψ := example3PsiOrliczFun (example3_lam_lt_mu hα hαn hlam0 hp₁ hp₁₂ hq₁ hq₁₂ hpq₂ hrel₂).le
    hmu1 hq₁ hq₁₂ ha0.le ha
  have hq₁0 : 0 < q₁ := zero_lt_one.trans hq₁; have hq₂0 : 0 < q₂ := hq₁0.trans hq₁₂
  have h1mu : 0 < 1 - mu := sub_pos.2 hmu1
  set δ : ℝ := mu / q₁ - lam / p₁; have hδ : 0 < δ := sub_pos.2 hrel₁
  set M : ℝ := (min 1 (δ / a))⁻¹ ^ a
  have hM0 : 0 < M := Real.rpow_pos_of_pos (inv_pos.2 (lt_min zero_lt_one (div_pos hδ ha0))) a
  set C₁ : ℝ := max 1 (max (M * (q₁ / (1 - mu))) (q₂ / (1 - mu)))
  refine ⟨C₁, (condPhi14_iff _ _ _ _ _ _ _).2 ⟨le_max_left 1 _, fun u hu0 ↦ ?_⟩⟩
  rcases le_or_gt 1 u with hu1 | hu1
  · set s₁ : ℝ := (mu - 1) / q₁
    have hs₁_neg : s₁ < 0 := div_neg_of_neg_of_pos (sub_neg.2 hmu1) hq₁0
    have hint_le : ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (t ^ (lam - 1))) ≤
        ENNReal.ofReal M * ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (s₁ - 1)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
      have ht1 : 1 < t := hu1.trans_lt ht; have ht0 : 0 < t := zero_lt_one.trans ht1
      rw [← ENNReal.ofReal_mul hM0.le]; refine ENNReal.ofReal_le_ofReal ?_
      rw [show Φ.inv (t ^ (lam - 1)) = example3PhiInv p₁ p₂ a b (t ^ (lam - 1)) from
          inv_example3PhiOrliczFun _ _ _ _ _ _ _,
        example3PhiInv_of_Ioc p₁ p₂ a b (Real.rpow_pos_of_pos ht0 _)
          (Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith)),
        ← Real.rpow_mul ht0.le, mul_one_div, Real.log_rpow ht0,
        show 1 - (lam - 1) * Real.log t = 1 + (1 - lam) * Real.log t by ring]
      have hlog_t : 0 ≤ Real.log t := Real.log_nonneg ht1.le
      have hlog_pow : (1 + (1 - lam) * Real.log t) ^ a ≤ M * t ^ δ :=
        (Real.rpow_le_rpow (by nlinarith) (by nlinarith : 1 + (1 - lam) * Real.log t ≤
          1 + Real.log t) ha0.le).trans (one_add_log_rpow_le ha0 hδ ht1.le)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_pow
        (Real.rpow_nonneg ht0.le _)) (Real.rpow_nonneg ht0.le _)).trans_eq ?_
      rw [show t ^ (α / n - 1) * (t ^ ((lam - 1) / p₁) * (M * t ^ δ)) =
        M * (t ^ (α / n - 1) * t ^ ((lam - 1) / p₁) * t ^ δ) by ring,
        ← Real.rpow_add ht0, ← Real.rpow_add ht0]
      congr 2; dsimp [s₁, δ]; rw [sub_div, sub_div]; linarith
    rw [lintegral_Ioi_rpow_neg_eq hs₁_neg hu0, ← ENNReal.ofReal_mul hM0.le] at hint_le
    refine hint_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have hval : M * (u ^ s₁ / (-s₁)) = M * (q₁ / (1 - mu)) * u ^ ((mu - 1) / q₁) := by
      dsimp [s₁]; rw [show -((mu - 1) / q₁) = (1 - mu) / q₁ by ring]
      field_simp [h1mu.ne', hq₁0.ne']
    have hψ_ge : u ^ ((mu - 1) / q₁) ≤ Ψ.inv (u ^ (mu - 1)) := by
      rw [show Ψ.inv (u ^ (mu - 1)) = example3PsiInv lam mu q₁ q₂ a (u ^ (mu - 1)) from
          inv_example3PsiOrliczFun _ _ _ _ _ _ _,
        example3PsiInv_of_Ioc lam mu q₁ q₂ a (Real.rpow_pos_of_pos hu0 _)
          (Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)),
        ← Real.rpow_mul hu0.le, mul_one_div, Real.log_rpow hu0]
      have h1_ge : 1 ≤ 1 - (1 - lam) / (1 - mu) * ((mu - 1) * Real.log u) := by
        rw [show (1 - lam) / (1 - mu) * ((mu - 1) * Real.log u) = -((1 - lam) * Real.log u) by
          field_simp [h1mu.ne']; ring, sub_neg_eq_add]
        nlinarith [Real.log_nonneg hu1]
      exact le_mul_of_one_le_right (Real.rpow_nonneg hu0.le _) (Real.one_le_rpow h1_ge ha0.le)
    rw [hval]; exact mul_le_mul ((le_max_left _ _).trans (le_max_right 1 _)) hψ_ge
      (Real.rpow_nonneg hu0.le _) (zero_le_one.trans (le_max_left 1 _))
  · set s₂ : ℝ := (mu - 1) / q₂
    have hs₂_neg : s₂ < 0 := div_neg_of_neg_of_pos (sub_neg.2 hmu1) hq₂0
    have hint_le : ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (t ^ (lam - 1))) ≤
        ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (s₂ - 1)) := by
      refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
      have ht0 : 0 < t := hu0.trans ht
      have hphi_le : Φ.inv (t ^ (lam - 1)) ≤ (t ^ (lam - 1)) ^ (1 / p₂) := by
        rw [show Φ.inv (t ^ (lam - 1)) = example3PhiInv p₁ p₂ a b (t ^ (lam - 1)) from
          inv_example3PhiOrliczFun _ _ _ _ _ _ _]
        exact example3PhiInv_le_rpow_p₂ hp₁ hp₁₂ ha0 ha_sub hb0.le (Real.rpow_nonneg ht0.le _)
      refine (mul_le_mul_of_nonneg_left hphi_le (Real.rpow_nonneg ht0.le _)).trans_eq ?_
      rw [← Real.rpow_mul ht0.le, mul_one_div, ← Real.rpow_add ht0]
      congr 1; dsimp [s₂]; rw [sub_div, sub_div]; linarith
    rw [lintegral_Ioi_rpow_neg_eq hs₂_neg hu0] at hint_le
    refine hint_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have hval : u ^ s₂ / (-s₂) = (q₂ / (1 - mu)) * u ^ ((mu - 1) / q₂) := by
      dsimp [s₂]; rw [show -((mu - 1) / q₂) = (1 - mu) / q₂ by ring]
      field_simp [h1mu.ne', hq₂0.ne']
    have hψ_eq : Ψ.inv (u ^ (mu - 1)) = u ^ ((mu - 1) / q₂) := by
      rw [show Ψ.inv (u ^ (mu - 1)) = example3PsiInv lam mu q₁ q₂ a (u ^ (mu - 1)) from
          inv_example3PsiOrliczFun _ _ _ _ _ _ _,
        example3PsiInv_of_ge_one lam mu q₁ q₂ a
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 hu1.le (by linarith)),
        ← Real.rpow_mul hu0.le, mul_one_div]
    rw [hval, ← hψ_eq]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right 1 _)) (Ψ.inv_nonneg _)

/-- Verification of the truncated integral condition `CondOrlicz15_2` for `example3PhiOrliczFun`
and `example3PsiOrliczFun`. -/
theorem example3_condOrlicz15_2 {n : ℕ} {α lam mu p₁ p₂ q₁ q₂ a b : ℝ} (hα : 0 < α)
    (hαn : α < (n : ℝ)) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hmu1 : mu < 1)
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hq₁ : 1 < q₁) (hq₁₂ : q₁ < q₂)
    (hpq₁ : 1 / p₁ - α / n = 1 / q₁) (hpq₂ : 1 / p₂ - α / n = 1 / q₂)
    (hrel₂ : lam / p₂ = mu / q₂) (hrel₁ : lam / p₁ < mu / q₁)
    (ha0 : 0 < a) (ha : a ≤ (1 - mu) / (1 - lam) * (1 / q₁ - 1 / q₂))
    (hb0 : 0 < b) (hb : b ≤ Real.sqrt (1 - 1 / p₂) - (1 - 1 / p₂)) :
    ∃ C₂ : ℝ, CondOrlicz15_2 n α lam mu C₂
      (example3PhiOrliczFun hp₁ hp₁₂ ha0.le
        (example3_a_le_inv_sub hα hαn hlam0 hlam1 hp₁ hp₁₂ hq₁ hq₁₂ hpq₁ hpq₂ hrel₂ ha) hb0.le hb)
      (example3PsiOrliczFun (example3_lam_lt_mu hα hαn hlam0 hp₁ hp₁₂ hq₁ hq₁₂ hpq₂ hrel₂).le
        hmu1 hq₁ hq₁₂ ha0.le ha) := by
  set ha_sub := example3_a_le_inv_sub hα hαn hlam0 hlam1 hp₁ hp₁₂ hq₁ hq₁₂ hpq₁ hpq₂ hrel₂ ha
  set hlam_lt_mu := example3_lam_lt_mu hα hαn hlam0 hp₁ hp₁₂ hq₁ hq₁₂ hpq₂ hrel₂
  set Φ := example3PhiOrliczFun hp₁ hp₁₂ ha0.le ha_sub hb0.le hb
  set Ψ := example3PsiOrliczFun hlam_lt_mu.le hmu1 hq₁ hq₁₂ ha0.le ha
  have hn : 0 < n := Nat.cast_pos.1 (hα.trans hαn)
  have hp₂ : 1 < p₂ := hp₁.trans hp₁₂; have hq₂ : 1 < q₂ := hq₁.trans hq₁₂
  have hq₁0 : 0 < q₁ := zero_lt_one.trans hq₁
  obtain ⟨C₂_pow, hC₂_pow⟩ := (condOrlicz15_2_power_iff hn hα hlam0.le hmu1 hp₂ hq₂).2
    ⟨example3_p₂_lt_top hα hαn hmu1 hp₁ hp₁₂ hq₁ hq₁₂ hpq₂ hrel₂,
      by rw [sub_div, sub_div]; linarith, hpq₂.le⟩
  obtain ⟨hC₂_pow_ge1, hC₂_pow_bd⟩ := (condOrlicz15_2_iff _ _ _ _ _ _ _).1 hC₂_pow
  set δ : ℝ := mu / q₁ - lam / p₁; have hδ : 0 < δ := sub_pos.2 hrel₁
  set M : ℝ := (min 1 (δ / a))⁻¹ ^ a
  have hM0 : 0 < M := Real.rpow_pos_of_pos (inv_pos.2 (lt_min zero_lt_one (div_pos hδ ha0))) a
  set C₂ : ℝ := max C₂_pow ((1 + q₁) * M)
  have hC₂_ge1 : 1 ≤ C₂ := hC₂_pow_ge1.trans (le_max_left _ _)
  refine ⟨C₂, (condOrlicz15_2_iff _ _ _ _ _ _ _).2 ⟨hC₂_ge1, fun u r hu0 hur ↦ ?_⟩⟩
  have hr0 : 0 < r := hu0.trans hur
  rcases le_or_gt 1 (r ^ mu / u) with hquot | hquot
  · have hpt_le : ∀ y : ℝ, 0 ≤ y → Φ.inv y ≤ (MusielakOrliczSeq.OrliczFun.power p₂ hp₂.le).inv y :=
      fun y hy ↦ by
        rw [show Φ.inv y = example3PhiInv p₁ p₂ a b y from inv_example3PhiOrliczFun _ _ _ _ _ _ _,
          MusielakOrliczSeq.OrliczFun.inv_power p₂ hp₂.le hy]
        exact example3PhiInv_le_rpow_p₂ hp₁ hp₁₂ ha0 ha_sub hb0.le hy
    have hbd1 : ENNReal.ofReal (u ^ (α / n) * Φ.inv (r ^ lam / u)) ≤ ENNReal.ofReal
        (u ^ (α / n) * (MusielakOrliczSeq.OrliczFun.power p₂ hp₂.le).inv (r ^ lam / u)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (hpt_le _ (div_nonneg (Real.rpow_nonneg hr0.le _) hu0.le)) (Real.rpow_nonneg hu0.le _))
    have hbd2 : ∫⁻ t in Set.Ioc u r, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (r ^ lam / t)) ≤
        ∫⁻ t in Set.Ioc u r, ENNReal.ofReal (t ^ (α / n - 1) *
          (MusielakOrliczSeq.OrliczFun.power p₂ hp₂.le).inv (r ^ lam / t)) :=
      setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left
          (hpt_le _ (div_nonneg (Real.rpow_nonneg hr0.le _) (hu0.trans ht.1).le))
          (Real.rpow_nonneg (hu0.trans ht.1).le _))
    refine (add_le_add hbd1 hbd2).trans
      ((hC₂_pow_bd u r hu0 hur).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [MusielakOrliczSeq.OrliczFun.inv_power q₂ hq₂.le (zero_le_one.trans hquot),
      ← example3PsiInv_of_ge_one lam mu q₁ q₂ a hquot,
      ← inv_example3PsiOrliczFun hlam_lt_mu.le hmu1 hq₁ hq₁₂ ha0.le ha (r ^ mu / u)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Ψ.inv_nonneg _)
  · have hrmu_lt_u : r ^ mu < u := (div_lt_one hu0).1 hquot
    have hr1 : 1 < r := by
      by_contra! hr_le1
      linarith [show r ≤ r ^ mu by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr0 hr_le1 hmu1.le]
    have hrlam_lt_rmu : r ^ lam < r ^ mu := Real.rpow_lt_rpow_of_exponent_lt hr1 hlam_lt_mu
    have hphi_Icc : ∀ t : ℝ, u ≤ t → t ≤ r →
        Φ.inv (r ^ lam / t) ≤ M * r ^ (mu / q₁) * t ^ (-(1 / p₁)) := fun t htu htr ↦ by
      have ht0 : 0 < t := hu0.trans_le htu
      have hqt_pos : 0 < r ^ lam / t := div_pos (Real.rpow_pos_of_pos hr0 _) ht0
      have hqt_le1 : r ^ lam / t ≤ 1 :=
        (div_le_one ht0).2 ((hrlam_lt_rmu.trans hrmu_lt_u).le.trans htu)
      have hqt_ge : r ^ (lam - 1) ≤ r ^ lam / t := by
        rw [Real.rpow_sub_one hr0.ne']
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hr0.le _) ht0 htr
      have hlog_ge : (lam - 1) * Real.log r ≤ Real.log (r ^ lam / t) :=
        Real.log_rpow hr0 (lam - 1) ▸ Real.log_le_log (Real.rpow_pos_of_pos hr0 _) hqt_ge
      have hpow_log : (1 - Real.log (r ^ lam / t)) ^ a ≤ M * r ^ δ :=
        (Real.rpow_le_rpow (by linarith [Real.log_nonpos hqt_pos.le hqt_le1])
          (by nlinarith [Real.log_pos hr1] : 1 - Real.log (r ^ lam / t) ≤ 1 + Real.log r)
          ha0.le).trans (one_add_log_rpow_le ha0 hδ hr1.le)
      rw [show Φ.inv (r ^ lam / t) = example3PhiInv p₁ p₂ a b (r ^ lam / t) from
          inv_example3PhiOrliczFun _ _ _ _ _ _ _,
        example3PhiInv_of_Ioc p₁ p₂ a b hqt_pos hqt_le1, rpow_div_rpow_one_div hr0.le ht0.le]
      refine (mul_le_mul_of_nonneg_left hpow_log
        (mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg ht0.le _))).trans_eq ?_
      rw [show r ^ (lam / p₁) * t ^ (-(1 / p₁)) * (M * r ^ δ) =
        M * (r ^ (lam / p₁) * r ^ δ) * t ^ (-(1 / p₁)) by ring, ← Real.rpow_add hr0]
      congr 2; congr 1; dsimp [δ]; ring
    have hbd1 : ENNReal.ofReal (u ^ (α / n) * Φ.inv (r ^ lam / u)) ≤
        ENNReal.ofReal (M * r ^ (mu / q₁) * u ^ (-(1 / q₁))) := ENNReal.ofReal_le_ofReal <| by
      refine (mul_le_mul_of_nonneg_left (hphi_Icc u le_rfl hur.le)
        (Real.rpow_nonneg hu0.le _)).trans_eq ?_
      rw [show u ^ (α / n) * (M * r ^ (mu / q₁) * u ^ (-(1 / p₁))) =
        M * r ^ (mu / q₁) * (u ^ (α / n) * u ^ (-(1 / p₁))) by ring, ← Real.rpow_add hu0]
      congr 2; linarith
    have hbd2 : ∫⁻ t in Set.Ioc u r, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (r ^ lam / t)) ≤
        ENNReal.ofReal (q₁ * M * r ^ (mu / q₁) * u ^ (-(1 / q₁))) := by
      have hstep : ∫⁻ t in Set.Ioc u r, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (r ^ lam / t)) ≤
          ENNReal.ofReal (M * r ^ (mu / q₁)) *
            ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ (-(1 / q₁) - 1)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_).trans
          (lintegral_mono_set Set.Ioc_subset_Ioi_self)
        have ht0 : 0 < t := hu0.trans ht.1
        rw [← ENNReal.ofReal_mul (mul_nonneg hM0.le (Real.rpow_nonneg hr0.le _))]
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hphi_Icc t ht.1.le ht.2)
          (Real.rpow_nonneg ht0.le _)).trans_eq ?_)
        rw [show t ^ (α / n - 1) * (M * r ^ (mu / q₁) * t ^ (-(1 / p₁))) =
          M * r ^ (mu / q₁) * (t ^ (α / n - 1) * t ^ (-(1 / p₁))) by ring, ← Real.rpow_add ht0]
        congr 2; linarith
      rw [lintegral_Ioi_rpow_neg_eq (neg_neg_of_pos (one_div_pos.2 hq₁0)) hu0,
        ← ENNReal.ofReal_mul (mul_nonneg hM0.le (Real.rpow_nonneg hr0.le _))] at hstep
      refine hstep.trans_eq (congrArg ENNReal.ofReal ?_)
      rw [neg_neg]; field_simp [hq₁0.ne']
    have hψ_ge : r ^ (mu / q₁) * u ^ (-(1 / q₁)) ≤ Ψ.inv (r ^ mu / u) := by
      have hqu_pos : 0 < r ^ mu / u := div_pos (Real.rpow_pos_of_pos hr0 _) hu0
      rw [show Ψ.inv (r ^ mu / u) = example3PsiInv lam mu q₁ q₂ a (r ^ mu / u) from
          inv_example3PsiOrliczFun _ _ _ _ _ _ _,
        example3PsiInv_of_Ioc lam mu q₁ q₂ a hqu_pos hquot.le, rpow_div_rpow_one_div hr0.le hu0.le]
      have h1_le : 1 ≤ 1 - (1 - lam) / (1 - mu) * Real.log (r ^ mu / u) := by
        linarith [mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg (sub_pos.2 hlam1).le (sub_pos.2 hmu1).le)
          (Real.log_nonpos hqu_pos.le hquot.le)]
      exact le_mul_of_one_le_right
        (mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg hu0.le _))
        (Real.one_le_rpow h1_le ha0.le)
    refine (add_le_add hbd1 hbd2).trans ?_
    rw [← ENNReal.ofReal_add
      (mul_nonneg (mul_nonneg hM0.le (Real.rpow_nonneg hr0.le _)) (Real.rpow_nonneg hu0.le _))
      (mul_nonneg (mul_nonneg (mul_nonneg hq₁0.le hM0.le) (Real.rpow_nonneg hr0.le _))
        (Real.rpow_nonneg hu0.le _))]
    exact ENNReal.ofReal_le_ofReal (by
      rw [show M * r ^ (mu / q₁) * u ^ (-(1 / q₁)) + q₁ * M * r ^ (mu / q₁) * u ^ (-(1 / q₁)) =
        (1 + q₁) * M * (r ^ (mu / q₁) * u ^ (-(1 / q₁))) by ring]
      exact mul_le_mul (le_max_right _ _) hψ_ge
        (mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg hu0.le _))
        (zero_le_one.trans hC₂_ge1))

/-- Failure of the stronger full-ray condition `CondOrlicz15` for every constant `C₄` on the
profiles `example3PhiOrliczFun` and `example3PsiOrliczFun`. -/
theorem example3_not_condOrlicz15 {n : ℕ} {α lam mu p₁ p₂ q₁ q₂ a b : ℝ} (hα : 0 < α)
    (hαn : α < (n : ℝ)) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hmu0 : 0 < mu) (hmu1 : mu < 1)
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hq₁ : 1 < q₁) (hq₁₂ : q₁ < q₂)
    (hpq₁ : 1 / p₁ - α / n = 1 / q₁) (hpq₂ : 1 / p₂ - α / n = 1 / q₂)
    (hrel₂ : lam / p₂ = mu / q₂) (hrel₁ : lam / p₁ < mu / q₁)
    (ha0 : 0 < a) (ha : a ≤ (1 - mu) / (1 - lam) * (1 / q₁ - 1 / q₂))
    (hb0 : 0 < b) (hb : b ≤ Real.sqrt (1 - 1 / p₂) - (1 - 1 / p₂)) :
    ∀ C₄ : ℝ, ¬ CondOrlicz15 n α lam mu C₄
      (example3PhiOrliczFun hp₁ hp₁₂ ha0.le
        (example3_a_le_inv_sub hα hαn hlam0 hlam1 hp₁ hp₁₂ hq₁ hq₁₂ hpq₁ hpq₂ hrel₂ ha) hb0.le hb)
      (example3PsiOrliczFun (example3_lam_lt_mu hα hαn hlam0 hp₁ hp₁₂ hq₁ hq₁₂ hpq₂ hrel₂).le
        hmu1 hq₁ hq₁₂ ha0.le ha) := by
  set Φ := example3PhiOrliczFun hp₁ hp₁₂ ha0.le
    (example3_a_le_inv_sub hα hαn hlam0 hlam1 hp₁ hp₁₂ hq₁ hq₁₂ hpq₁ hpq₂ hrel₂ ha) hb0.le hb
  set Ψ := example3PsiOrliczFun (example3_lam_lt_mu hα hαn hlam0 hp₁ hp₁₂ hq₁ hq₁₂ hpq₂ hrel₂).le
    hmu1 hq₁ hq₁₂ ha0.le ha
  intro C₄ hC₄
  have hC₄0 : 0 < C₄ := hC₄.pos
  rw [condOrlicz15_iff] at hC₄
  set δ : ℝ := mu / q₁ - lam / p₁; have hδ2 : 0 < δ / 2 := half_pos (sub_pos.2 hrel₁)
  set M : ℝ := (min 1 ((δ / 2) / a))⁻¹ ^ a
  have hM0 : 0 < M := Real.rpow_pos_of_pos (inv_pos.2 (lt_min zero_lt_one (div_pos hδ2 ha0))) a
  set c₀ : ℝ := (1 - lam) / (1 - mu) * mu
  set K : ℝ := max 1 c₀; have hK_pos : 0 < K := zero_lt_one.trans_le (le_max_left 1 c₀)
  set cL : ℝ := Real.log 2 * 2 ^ (-(1 / p₁))
  have hcL_pos : 0 < cL :=
    mul_pos (Real.log_pos one_lt_two) (Real.rpow_pos_of_pos zero_lt_two _)
  set cR : ℝ := C₄ * K ^ a * M
  have hcR_pos : 0 < cR := mul_pos (mul_pos hC₄0 (Real.rpow_pos_of_pos hK_pos a)) hM0
  have hs_bound : ∀ s : ℝ, 1 ≤ s → s ^ (δ / 2) ≤ cR / cL := fun s hs ↦ by
    have hs0 : 0 < s := zero_lt_one.trans_le hs; have hr0 : 0 < s⁻¹ := inv_pos.2 hs0
    have hlow_int := lower_Ioc_rpow_mul_le (n := n) (a₁ := 1) (a₂ := 2) zero_lt_one one_le_two
      hα.le (Φ.inv_nonneg ((s⁻¹) ^ lam / 2)) fun t ht ↦
      orliczFun_inv_mono Φ (div_le_div_of_nonneg_left
        (Real.rpow_nonneg hr0.le _) (zero_lt_one.trans ht.1) ht.2)
    have h1 := (hlow_int.trans (lintegral_mono_set Set.Ioc_subset_Ioi_self)).trans
      (hC₄ 1 s⁻¹ zero_lt_one hr0)
    rw [Real.one_rpow, one_mul, div_one, div_one,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₄0.le (Ψ.inv_nonneg _))] at h1
    have harg_phi_pos : 0 < (s⁻¹) ^ lam / 2 := div_pos (Real.rpow_pos_of_pos hr0 _) zero_lt_two
    have harg_phi_le1 : (s⁻¹) ^ lam / 2 ≤ 1 := by
      linarith [Real.rpow_le_one (inv_nonneg.2 hs0.le) (inv_le_one_of_one_le₀ hs) hlam0.le]
    have hphi_ge : cL * s ^ (-(lam / p₁)) ≤ Real.log 2 * Φ.inv ((s⁻¹) ^ lam / 2) := by
      rw [show Φ.inv ((s⁻¹) ^ lam / 2) = example3PhiInv p₁ p₂ a b ((s⁻¹) ^ lam / 2) from
          inv_example3PhiOrliczFun _ _ _ _ _ _ _,
        example3PhiInv_of_Ioc p₁ p₂ a b harg_phi_pos harg_phi_le1]
      have h1_le : 1 ≤ (1 - Real.log ((s⁻¹) ^ lam / 2)) ^ a :=
        Real.one_le_rpow (by linarith [Real.log_nonpos harg_phi_pos.le harg_phi_le1]) ha0.le
      have hpow_eq : ((s⁻¹) ^ lam / 2) ^ (1 / p₁) = 2 ^ (-(1 / p₁)) * s ^ (-(lam / p₁)) := by
        rw [Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le, rpow_div_rpow_one_div hs0.le zero_le_two,
          neg_div, mul_comm]
      refine (le_of_eq (by rw [hpow_eq, mul_one]; dsimp [cL]; ring :
        cL * s ^ (-(lam / p₁)) = Real.log 2 * (((s⁻¹) ^ lam / 2) ^ (1 / p₁) * 1))).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1_le
          (Real.rpow_nonneg harg_phi_pos.le _)) (Real.log_pos one_lt_two).le)
    have harg_psi_pos : 0 < (s⁻¹) ^ mu := Real.rpow_pos_of_pos hr0 _
    have harg_psi_le1 : (s⁻¹) ^ mu ≤ 1 :=
      Real.rpow_le_one (inv_nonneg.2 hs0.le) (inv_le_one_of_one_le₀ hs) hmu0.le
    have hpsi_le : C₄ * Ψ.inv ((s⁻¹) ^ mu) ≤ cR * s ^ (-(mu / q₁) + δ / 2) := by
      rw [show Ψ.inv ((s⁻¹) ^ mu) = example3PsiInv lam mu q₁ q₂ a ((s⁻¹) ^ mu) from
          inv_example3PsiOrliczFun _ _ _ _ _ _ _,
        example3PsiInv_of_Ioc lam mu q₁ q₂ a harg_psi_pos harg_psi_le1]
      have hpow_s : ((s⁻¹) ^ mu) ^ (1 / q₁) = s ^ (-(mu / q₁)) := by
        rw [Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le, ← Real.rpow_mul hs0.le]; congr 1; ring
      have hlog_eq : 1 - (1 - lam) / (1 - mu) * Real.log ((s⁻¹) ^ mu) = 1 + c₀ * Real.log s := by
        rw [Real.log_rpow hr0, Real.log_inv]; dsimp [c₀]; ring
      have hlog_le : 1 + c₀ * Real.log s ≤ K * (1 + Real.log s) := by
        nlinarith [le_max_left 1 c₀, le_max_right 1 c₀, Real.log_nonneg hs]
      have hc₀_pos : 0 < c₀ := mul_pos (div_pos (sub_pos.2 hlam1) (sub_pos.2 hmu1)) hmu0
      have hpow_log : (1 + c₀ * Real.log s) ^ a ≤ K ^ a * (M * s ^ (δ / 2)) :=
        ((Real.rpow_le_rpow (by nlinarith [Real.log_nonneg hs]) hlog_le ha0.le).trans_eq
          (Real.mul_rpow hK_pos.le (by linarith [Real.log_nonneg hs]))).trans
          (mul_le_mul_of_nonneg_left (one_add_log_rpow_le ha0 hδ2 hs)
            (Real.rpow_nonneg hK_pos.le a))
      rw [hpow_s, hlog_eq]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_log
        (Real.rpow_nonneg hs0.le _)) hC₄0.le).trans_eq ?_
      rw [show C₄ * (s ^ (-(mu / q₁)) * (K ^ a * (M * s ^ (δ / 2)))) =
        cR * (s ^ (-(mu / q₁)) * s ^ (δ / 2)) by dsimp [cR]; ring, ← Real.rpow_add hs0]
    have hmul := mul_le_mul_of_nonneg_right ((hphi_ge.trans h1).trans hpsi_le)
      (Real.rpow_nonneg hs0.le (mu / q₁ - δ / 2))
    rw [show cL * s ^ (-(lam / p₁)) * s ^ (mu / q₁ - δ / 2) = cL * s ^ (δ / 2) by
        rw [mul_assoc, ← Real.rpow_add hs0]; congr 2; dsimp [δ]; ring,
      show cR * s ^ (-(mu / q₁) + δ / 2) * s ^ (mu / q₁ - δ / 2) = cR by
        rw [mul_assoc, ← Real.rpow_add hs0, show -(mu / q₁) + δ / 2 + (mu / q₁ - δ / 2) = 0 by ring,
          Real.rpow_zero, mul_one]] at hmul
    exact (le_div_iff₀' hcL_pos).2 hmul
  set s₀ : ℝ := max 1 ((cR / cL + 1) ^ (1 / (δ / 2)))
  have hs₀_le := hs_bound s₀ (le_max_left 1 _)
  have hpow_ge : cR / cL + 1 ≤ s₀ ^ (δ / 2) :=
    (show cR / cL + 1 = ((cR / cL + 1) ^ (1 / (δ / 2))) ^ (δ / 2) by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ2.ne', Real.rpow_one]).trans_le
      (Real.rpow_le_rpow (by positivity) (le_max_right 1 _) hδ2.le)
  linarith

/-- Repaired strong-type boundedness of `rieszPotentialReal α` from `M^{Φ, λ}(0)` to `M^{Ψ, μ}(0)`
for the piecewise logarithmic-power profiles under the sharp concavity threshold
`0 < b ≤ √(1 - 1 / p₂) - (1 - 1 / p₂)`. -/
theorem example3_bounded {n : ℕ} {α lam mu p₁ p₂ q₁ q₂ a b : ℝ} (hα : 0 < α)
    (hαn : α < (n : ℝ)) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hmu0 : 0 < mu) (hmu1 : mu < 1)
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hq₁ : 1 < q₁) (hq₁₂ : q₁ < q₂)
    (hpq₁ : 1 / p₁ - α / n = 1 / q₁) (hpq₂ : 1 / p₂ - α / n = 1 / q₂)
    (hrel₂ : lam / p₂ = mu / q₂) (hrel₁ : lam / p₁ < mu / q₁)
    (ha0 : 0 < a) (ha : a ≤ (1 - mu) / (1 - lam) * (1 / q₁ - 1 / q₂))
    (hb0 : 0 < b) (hb : b ≤ Real.sqrt (1 - 1 / p₂) - (1 - 1 / p₂)) :
    let Φ := example3PhiOrliczFun hp₁ hp₁₂ ha0.le
      (example3_a_le_inv_sub hα hαn hlam0 hlam1 hp₁ hp₁₂ hq₁ hq₁₂ hpq₁ hpq₂ hrel₂ ha) hb0.le hb
    let Ψ := example3PsiOrliczFun
      (example3_lam_lt_mu hα hαn hlam0 hp₁ hp₁₂ hq₁ hq₁₂ hpq₂ hrel₂).le hmu1 hq₁ hq₁₂ ha0.le ha
    ∃ C₃ : ℝ≥0, 1 ≤ C₃ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (ofRealYoung Φ) lam f →
        MemCentralMorreyOrlicz (ofRealYoung Ψ) mu (rieszPotentialReal α f) ∧
          centralMorreyOrliczENorm (ofRealYoung Ψ) mu (rieszPotentialReal α f) ≤
            (C₃ : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Φ) lam f := by
  dsimp only
  have hparam : Theorem1ParamHyp lam mu := Or.inl
    ⟨hlam0, hlam1, hmu0, hmu1, (example3_lam_lt_mu hα hαn hlam0 hp₁ hp₁₂ hq₁ hq₁₂ hpq₂ hrel₂).ne⟩
  obtain ⟨C₁, hC₁⟩ := example3_condPhi14 hα hαn hlam0 hlam1 hmu1 hp₁ hp₁₂ hq₁ hq₁₂
    hpq₁ hpq₂ hrel₂ hrel₁ ha0 ha hb0 hb
  obtain ⟨C₂, hC₂⟩ := example3_condOrlicz15_2 hα hαn hlam0 hlam1 hmu1 hp₁ hp₁₂ hq₁ hq₁₂
    hpq₁ hpq₂ hrel₂ hrel₁ ha0 ha hb0 hb
  exact theorem1_i hα hαn hparam hC₁ hC₂ (satisfiesPaperDelta2_youngComplement_example3PhiOrliczFun
    hp₁ hp₁₂ ha0.le (example3_a_le_inv_sub hα hαn hlam0 hlam1 hp₁ hp₁₂ hq₁ hq₁₂ hpq₁ hpq₂ hrel₂ ha)
    hb0.le hb)

/-- Weak-type boundedness of `rieszPotentialReal α` from `M^{Φ, λ}(0)` to `WM^{Ψ, μ}(0)` for the
piecewise logarithmic-power profiles under `0 < b ≤ √(1 - 1 / p₂) - (1 - 1 / p₂)`. -/
theorem example3_weak_bounded {n : ℕ} {α lam mu p₁ p₂ q₁ q₂ a b : ℝ} (hα : 0 < α)
    (hαn : α < (n : ℝ)) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hmu0 : 0 < mu) (hmu1 : mu < 1)
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ < p₂) (hq₁ : 1 < q₁) (hq₁₂ : q₁ < q₂)
    (hpq₁ : 1 / p₁ - α / n = 1 / q₁) (hpq₂ : 1 / p₂ - α / n = 1 / q₂)
    (hrel₂ : lam / p₂ = mu / q₂) (hrel₁ : lam / p₁ < mu / q₁)
    (ha0 : 0 < a) (ha : a ≤ (1 - mu) / (1 - lam) * (1 / q₁ - 1 / q₂))
    (hb0 : 0 < b) (hb : b ≤ Real.sqrt (1 - 1 / p₂) - (1 - 1 / p₂)) :
    let Φ := example3PhiOrliczFun hp₁ hp₁₂ ha0.le
      (example3_a_le_inv_sub hα hαn hlam0 hlam1 hp₁ hp₁₂ hq₁ hq₁₂ hpq₁ hpq₂ hrel₂ ha) hb0.le hb
    let Ψ := example3PsiOrliczFun
      (example3_lam_lt_mu hα hαn hlam0 hp₁ hp₁₂ hq₁ hq₁₂ hpq₂ hrel₂).le hmu1 hq₁ hq₁₂ ha0.le ha
    ∃ c₃ : ℝ≥0, 1 ≤ c₃ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (ofRealYoung Φ) lam f →
        MemWeakCentralMorreyOrlicz (ofRealYoung Ψ) mu (rieszPotentialReal α f) ∧
          weakCentralMorreyOrliczENorm (ofRealYoung Ψ) mu (rieszPotentialReal α f) ≤
            (c₃ : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Φ) lam f := by
  dsimp only
  have hparam : Theorem1ParamHyp lam mu := Or.inl
    ⟨hlam0, hlam1, hmu0, hmu1, (example3_lam_lt_mu hα hαn hlam0 hp₁ hp₁₂ hq₁ hq₁₂ hpq₂ hrel₂).ne⟩
  obtain ⟨C₁, hC₁⟩ := example3_condPhi14 hα hαn hlam0 hlam1 hmu1 hp₁ hp₁₂ hq₁ hq₁₂
    hpq₁ hpq₂ hrel₂ hrel₁ ha0 ha hb0 hb
  obtain ⟨C₂, hC₂⟩ := example3_condOrlicz15_2 hα hαn hlam0 hlam1 hmu1 hp₁ hp₁₂ hq₁ hq₁₂
    hpq₁ hpq₂ hrel₂ hrel₁ ha0 ha hb0 hb
  exact theorem1_ii hα hαn hparam hC₁ hC₂

/-- Concrete non-vacuity witness at `n = 4`, `α = 1`, `λ = 1 / 3`, `μ = 1 / 2`, `p₁ = 6 / 5`,
`p₂ = 4 / 3`, `q₁ = 12 / 7`, `q₂ = 2`, `a = 1 / 36`, and `b = 1 / 8`: all repaired hypotheses hold
simultaneously, `CondPhi14` and `CondOrlicz15_2` hold while `CondOrlicz15` fails for every `C₄`,
and `rieszPotentialReal 1` is strongly bounded between the corresponding central Morrey–Orlicz
spaces. -/
theorem example3_nonvacuity_witness :
    have hsqrt : (1 / 8 : ℝ) ≤ Real.sqrt (1 - 1 / (4 / 3)) - (1 - 1 / (4 / 3)) := by
      rw [show (1 : ℝ) - 1 / (4 / 3) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    let Φ := example3PhiOrliczFun (p₁ := 6 / 5) (p₂ := 4 / 3) (a := 1 / 36) (b := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsqrt
    let Ψ := example3PsiOrliczFun (lam := 1 / 3) (mu := 1 / 2) (q₁ := 12 / 7) (q₂ := 2)
      (a := 1 / 36) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    ((0 : ℝ) < 1 ∧ (1 : ℝ) < (4 : ℕ)) ∧
      ((0 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1) ∧
      ((1 : ℝ) < 6 / 5 ∧ (6 / 5 : ℝ) < 4 / 3) ∧ ((1 : ℝ) < 12 / 7 ∧ (12 / 7 : ℝ) < 2) ∧
      ((1 : ℝ) / (6 / 5) - 1 / (4 : ℕ) = 1 / (12 / 7) ∧
        (1 : ℝ) / (4 / 3) - 1 / (4 : ℕ) = 1 / 2) ∧
      ((1 / 3 : ℝ) / (4 / 3) = (1 / 2) / 2 ∧ (1 / 3 : ℝ) / (6 / 5) < (1 / 2) / (12 / 7)) ∧
      ((0 : ℝ) < 1 / 36 ∧
        (1 / 36 : ℝ) ≤ (1 - 1 / 2) / (1 - 1 / 3) * (1 / (12 / 7) - 1 / 2)) ∧
      ((0 : ℝ) < 1 / 8 ∧ (1 / 8 : ℝ) ≤ Real.sqrt (1 - 1 / (4 / 3)) - (1 - 1 / (4 / 3))) ∧
      (∃ C₁ : ℝ, CondPhi14 4 1 (1 / 3) (1 / 2) C₁ Φ Ψ) ∧
      (∃ C₂ : ℝ, CondOrlicz15_2 4 1 (1 / 3) (1 / 2) C₂ Φ Ψ) ∧
      (∀ C₄ : ℝ, ¬ CondOrlicz15 4 1 (1 / 3) (1 / 2) C₄ Φ Ψ) ∧
      (∃ C₃ : ℝ≥0, 1 ≤ C₃ ∧ ∀ f : EuclideanSpace ℝ (Fin 4) → ℝ,
        MemCentralMorreyOrlicz (ofRealYoung Φ) (1 / 3) f →
          MemCentralMorreyOrlicz (ofRealYoung Ψ) (1 / 2) (rieszPotentialReal 1 f) ∧
            centralMorreyOrliczENorm (ofRealYoung Ψ) (1 / 2) (rieszPotentialReal 1 f) ≤
              (C₃ : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Φ) (1 / 3) f) := by
  have hsqrt : (1 / 8 : ℝ) ≤ Real.sqrt (1 - 1 / (4 / 3)) - (1 - 1 / (4 / 3)) := by
    rw [show (1 : ℝ) - 1 / (4 / 3) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  dsimp only
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, hsqrt⟩, ?_, ?_, ?_, ?_⟩
  · exact example3_condPhi14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsqrt
  · exact example3_condOrlicz15_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsqrt
  · exact example3_not_condOrlicz15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hsqrt
  · exact example3_bounded (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsqrt

end RepairedExample3

end Papers.arxiv_2302_09538
