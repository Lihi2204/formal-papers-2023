module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shital Saha and Suchandan Kayal,
"Copula-based extropy measures, properties and dependence in bivariate distributions",
arXiv:2311.08061 (v1), https://arxiv.org/abs/2311.08061.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2311.08061/README.md.
-/

public import Papers.arxiv_2311_08061.ExtropyDefs
public import Papers.arxiv_2311_08061.SingularFamilies

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Survival Copula Extropy: Integral Bridges and Closed-Form Table 6 Evaluations

This module formalizes Part I of Section 4 of Saha and Kayal (`arXiv:2311.08061v1`) (with
transformations, radial symmetry, co-copula extropy, and concordance properties formalized in
[SurvCopulaProperties.lean](SurvCopulaProperties.lean)), covering:

* the reflection integral representation of survival copula extropy (`SCEx`), equality with
  cumulative copula extropy (`CCEx`) under radial symmetry, and exact closed-form evaluations for
  the independence, Farlie--Gumbel--Morgenstern (`FGM`), Marshall--Olkin, Fréchet upper/lower,
  Cuadras--Augé, linear Spearman, and Shih--Louis copula families;
* explicit refutations of the erroneous Table 6 entries for the independence, Marshall--Olkin, and
  Shih--Louis copulas.

## Main declarations

* `Papers.«arxiv-2311.08061».Copula.survExtropy_eq_integral_shift`,
  `Papers.«arxiv-2311.08061».Copula.survExtropy_indep`,
  `Papers.«arxiv-2311.08061».Copula.survExtropy_fgm`,
  `Papers.«arxiv-2311.08061».Copula.survExtropy_marshallOlkin`,
  `Papers.«arxiv-2311.08061».Copula.survExtropy_frechetUpper`,
  `Papers.«arxiv-2311.08061».Copula.survExtropy_frechetLower`,
  `Papers.«arxiv-2311.08061».Copula.survExtropy_linearSpearman`,
  `Papers.«arxiv-2311.08061».Copula.survExtropy_shihLouis_of_nonneg`,
  `Papers.«arxiv-2311.08061».Copula.survExtropy_shihLouis_of_nonpos`: reflection integral bridge
  and Table 6 closed-form evaluations.

## Source correspondence

* `\label{de4.1}`, `\label{eq4.1}`, and Table 6 in
  `paper-ss-modified.tex`: `Copula.survExtropy_eq_integral_shift`,
  `Copula.survExtropy_indep`, `Copula.survExtropy_fgm`, `Copula.survExtropy_marshallOlkin`,
  `Copula.survExtropy_shihLouis_of_nonneg`, `Copula.survExtropy_shihLouis_of_nonpos`.

## Formalization notes

* **Product copula entry in Table 6**: prints $1 / 16$ instead of $1 / 36$
  (`Copula.survExtropy_indep_ne_one_sixteenth`, `survCopulaExtropy_measure_indep_ne_one_sixteenth`).
* **Marshall--Olkin and Shih--Louis entries in Table 6**: prints uncombined piecewise expressions
  (and the wrong sign on the $\rho \le 0$ Shih--Louis copula definition) rather than definite
  double-integral values; exact rational closed forms are proved in
  `Copula.survExtropy_marshallOlkin`, `Copula.survExtropy_shihLouis_of_nonneg`, and
  `Copula.survExtropy_shihLouis_of_nonpos`, with explicit counterexamples to all printed formulas
  (`Copula.survExtropy_marshallOlkin_ne_printed`, `Copula.survExtropy_shihLouis_ne_printed`,
  `Copula.survExtropy_shihLouis_neg_third_ne_printed`,
  `Copula.survExtropy_shihLouis_pos_ne_printed`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_08061

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open ProbabilityTheory.Copula
open scoped ENNReal MeasureTheory ProbabilityTheory

/-! ### Private Integration Utilities -/

private lemma integrable_of_continuous_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {f : α → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_unitInterval_eq_setIntegral (f : ℝ → ℝ) :
    (∫ u : unitInterval, f u) = ∫ x in Set.Icc (0 : ℝ) 1, f x := by
  rw [← unitInterval.measurePreserving_coe.map_eq,
    unitInterval.measurableEmbedding_coe.integral_map]

private lemma integral_unitInterval_eq_intervalIntegral (f : ℝ → ℝ) :
    (∫ u : unitInterval, f u) = ∫ x in (0 : ℝ)..1, f x := by
  rw [integral_unitInterval_eq_setIntegral, MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

private lemma integral_prod_unitInterval_eq_iterated {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    (∫ p : unitInterval × unitInterval, F (p.1, p.2)) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F (x, y) := by
  have hint : Integrable (fun p : unitInterval × unitInterval ↦ F (p.1, p.2)) volume :=
    integrable_of_continuous_compact
      (hF.comp (continuous_subtype_val.prodMap continuous_subtype_val))
  rw [Measure.volume_eq_prod unitInterval unitInterval] at hint ⊢
  rw [integral_prod _ hint]
  have h1 (x : unitInterval) :
      (∫ y : unitInterval, F (x, y)) = ∫ y in (0 : ℝ)..1, F (x, y) :=
    integral_unitInterval_eq_intervalIntegral (fun y ↦ F (x, y))
  simp_rw [h1]
  exact integral_unitInterval_eq_intervalIntegral (fun x ↦ ∫ y in (0 : ℝ)..1, F (x, y))

private lemma integral_prod_unitInterval_eq_iterated₂ {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    (∫ p : unitInterval × unitInterval, f p.1 p.2) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f x y :=
  integral_prod_unitInterval_eq_iterated hf

private lemma integral_prod_unitInterval_symm (F : unitInterval × unitInterval → ℝ) :
    (∫ p : unitInterval × unitInterval, F (unitInterval.symm p.1, unitInterval.symm p.2)) =
      ∫ p : unitInterval × unitInterval, F p := by
  have hmp : MeasurePreserving
      (Prod.map unitInterval.symmMeasurableEquiv unitInterval.symmMeasurableEquiv)
      volume volume := by
    rw [Measure.volume_eq_prod unitInterval unitInterval]
    exact unitInterval.measurePreserving_symm.prod unitInterval.measurePreserving_symm
  have hme := unitInterval.symmMeasurableEquiv.measurableEmbedding.prodMap
    unitInterval.symmMeasurableEquiv.measurableEmbedding
  exact (hme.integral_map (μ := volume) F).symm.trans (by rw [hmp.map_eq])

private lemma integral_poly6_zero_one (c₀ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    (∫ t in (0 : ℝ)..1,
        (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 + c₆ * t ^ 6)) =
      c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 + c₄ / 5 + c₅ / 6 + c₆ / 7 := by
  have h₀ : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume 0 1 := intervalIntegrable_const
  have h₁ : IntervalIntegrable (fun t : ℝ ↦ c₁ * t) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₁ * t).intervalIntegrable 0 1
  have h₂ : IntervalIntegrable (fun t : ℝ ↦ c₂ * t ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₂ * t ^ 2).intervalIntegrable 0 1
  have h₃ : IntervalIntegrable (fun t : ℝ ↦ c₃ * t ^ 3) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₃ * t ^ 3).intervalIntegrable 0 1
  have h₄ : IntervalIntegrable (fun t : ℝ ↦ c₄ * t ^ 4) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₄ * t ^ 4).intervalIntegrable 0 1
  have h₅ : IntervalIntegrable (fun t : ℝ ↦ c₅ * t ^ 5) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₅ * t ^ 5).intervalIntegrable 0 1
  have h₆ : IntervalIntegrable (fun t : ℝ ↦ c₆ * t ^ 6) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₆ * t ^ 6).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (((((h₀.add h₁).add h₂).add h₃).add h₄).add h₅) h₆,
    intervalIntegral.integral_add ((((h₀.add h₁).add h₂).add h₃).add h₄) h₅,
    intervalIntegral.integral_add (((h₀.add h₁).add h₂).add h₃) h₄,
    intervalIntegral.integral_add ((h₀.add h₁).add h₂) h₃,
    intervalIntegral.integral_add (h₀.add h₁) h₂, intervalIntegral.integral_add h₀ h₁,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow,
    integral_pow, integral_pow, integral_pow]
  simp only [smul_eq_mul]; ring

private lemma integral_poly3_ab (c₀ c₁ c₂ c₃ a b : ℝ) :
    (∫ t in a..b, (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3)) =
      c₀ * (b - a) + c₁ / 2 * (b ^ 2 - a ^ 2) + c₂ / 3 * (b ^ 3 - a ^ 3) +
        c₃ / 4 * (b ^ 4 - a ^ 4) := by
  have h₀ : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume a b := intervalIntegrable_const
  have h₁ : IntervalIntegrable (fun t : ℝ ↦ c₁ * t) volume a b :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₁ * t).intervalIntegrable a b
  have h₂ : IntervalIntegrable (fun t : ℝ ↦ c₂ * t ^ 2) volume a b :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₂ * t ^ 2).intervalIntegrable a b
  have h₃ : IntervalIntegrable (fun t : ℝ ↦ c₃ * t ^ 3) volume a b :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₃ * t ^ 3).intervalIntegrable a b
  rw [intervalIntegral.integral_add ((h₀.add h₁).add h₂) h₃,
    intervalIntegral.integral_add (h₀.add h₁) h₂, intervalIntegral.integral_add h₀ h₁,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow, integral_pow]
  simp only [smul_eq_mul]; ring

/-! ### 1. Reflection Integral Bridge and Table 6 Closed Forms -/

namespace Copula

/-- **Reflection integral bridge for survival copula extropy**:
`J_{C̄}(C) = (1 / 4) ∫_{[0, 1]^2} (1 - u - v + C(u, v))^2 du dv`. -/
theorem survExtropy_eq_integral_shift (C : Copula) :
    survExtropy C =
      (1 / 4 : ℝ) *
        ∫ p : unitInterval × unitInterval, (1 - (p.1 : ℝ) - p.2 + C p.1 p.2) ^ 2 := by
  rw [survExtropy_eq_integral]
  congr 1
  rw [← integral_prod_unitInterval_symm (fun p : unitInterval × unitInterval ↦
    (C.survival p.1 p.2) ^ 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [survival_apply, unitInterval.symm_symm, unitInterval.coe_symm_eq]
  ring_nf

/-- When a copula is radially symmetric (`C.survival = C`), its survival and cumulative copula
extropies coincide. -/
theorem survExtropy_eq_cumExtropy_of_survival_eq {C : Copula} (h : C.survival = C) :
    survExtropy C = cumExtropy C := by
  rw [survExtropy_def, h]

/-- **Product copula `SCEx`** (Table 6): `J_{C̄}(Π) = 1 / 36`. -/
@[simp] theorem survExtropy_indep : survExtropy ProbabilityTheory.Copula.indep = 1 / 36 := by
  rw [survExtropy_eq_integral_shift]
  simp only [indep_apply]
  rw [integral_prod_unitInterval_eq_iterated₂ (f := fun x y : ℝ ↦
    (1 - x - y + x * y) ^ 2) (by fun_prop)]
  have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, (1 - x - y + x * y) ^ 2) =
      (1 - x) ^ 2 + (-2 * (1 - x) ^ 2) / 2 + (1 - x) ^ 2 / 3 + 0 / 4 + 0 / 5 + 0 / 6 + 0 / 7 :=
    fun x ↦ by
      have hfun : (fun y : ℝ ↦ (1 - x - y + x * y) ^ 2) = fun y ↦
          (1 - x) ^ 2 + (-2 * (1 - x) ^ 2) * y + (1 - x) ^ 2 * y ^ 2 +
            0 * y ^ 3 + 0 * y ^ 4 + 0 * y ^ 5 + 0 * y ^ 6 := by ext y; ring
      rw [hfun, integral_poly6_zero_one]
  have houter : (fun x : ℝ ↦ ∫ y in (0 : ℝ)..1, (1 - x - y + x * y) ^ 2) = fun x ↦
      (1 / 3 : ℝ) + (-2 / 3 : ℝ) * x + (1 / 3 : ℝ) * x ^ 2 +
        0 * x ^ 3 + 0 * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6 := by
    ext x; rw [hinner x]; ring
  rw [houter, integral_poly6_zero_one]
  norm_num

/-- Refutation of Table 6's printed product-copula entry `1 / 16` (`1 / 36 ≠ 1 / 16`). -/
theorem survExtropy_indep_ne_one_sixteenth :
    survExtropy ProbabilityTheory.Copula.indep ≠ 1 / 16 := by
  rw [survExtropy_indep]; norm_num

end Copula

/-- Measure-level refutation of Table 6's printed product-copula entry `1 / 16` on
`Copula.indep.measure`. -/
theorem survCopulaExtropy_measure_indep_ne_one_sixteenth :
    survCopulaExtropy ProbabilityTheory.Copula.indep.measure = 1 / 36 ∧
      survCopulaExtropy ProbabilityTheory.Copula.indep.measure ≠ 1 / 16 := by
  rw [survCopulaExtropy_def, ProbabilityTheory.Copula.indep.sklarCopula_measure,
    Copula.survExtropy_indep]
  norm_num

namespace Copula

/-- **Farlie--Gumbel--Morgenstern `SCEx`** (Table 6):
`J_{C̄}(C_θ) = (1 / 4) * (1 / 9 + θ / 72 + θ^2 / 900)` for `θ ∈ [-1, 1]`. -/
theorem survExtropy_fgm (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    survExtropy (ProbabilityTheory.Copula.fgm θ hθ) =
      (1 / 4 : ℝ) * (1 / 9 + θ / 72 + θ ^ 2 / 900) := by
  rw [survExtropy_eq_cumExtropy_of_survival_eq (survival_fgm θ hθ), cumExtropy_def]
  simp only [fgm_apply]
  rw [integral_prod_unitInterval_eq_iterated₂ (f := fun x y : ℝ ↦
    (x * y + θ * x * y * (1 - x) * (1 - y)) ^ 2) (by fun_prop)]
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1, (x * y + θ * x * y * (1 - x) * (1 - y)) ^ 2) =
        (1 / 3 : ℝ) * x ^ 2 + (θ / 6 : ℝ) * x ^ 2 * (1 - x) +
          (θ ^ 2 / 30 : ℝ) * x ^ 2 * (1 - x) ^ 2 := fun x ↦ by
    let a : ℝ := θ * x * (1 - x)
    have hfun : (fun y : ℝ ↦ (x * y + θ * x * y * (1 - x) * (1 - y)) ^ 2) = fun y ↦
        0 + 0 * y + (x + a) ^ 2 * y ^ 2 + (-2 * a * (x + a)) * y ^ 3 +
          a ^ 2 * y ^ 4 + 0 * y ^ 5 + 0 * y ^ 6 := by
      ext y; dsimp only [a]; ring
    rw [hfun, integral_poly6_zero_one]; dsimp only [a]; ring
  have houter : (fun x : ℝ ↦
      ∫ y in (0 : ℝ)..1, (x * y + θ * x * y * (1 - x) * (1 - y)) ^ 2) = fun x ↦
        0 + 0 * x + (1 / 3 + θ / 6 + θ ^ 2 / 30) * x ^ 2 +
          (-θ / 6 - θ ^ 2 / 15) * x ^ 3 + (θ ^ 2 / 30) * x ^ 4 +
          0 * x ^ 5 + 0 * x ^ 6 := by
    ext x; rw [hinner x]; ring
  rw [houter, integral_poly6_zero_one]; ring

/-! #### Marshall--Olkin, Cuadras--Augé, and Shih--Louis Closed Forms -/

private lemma mo_min_eq_left {α β x y : ℝ} (hβ_pos : 0 < β)
    (hx0 : 0 < x) (hy0 : 0 ≤ y) (hy_le : y ≤ x ^ (α / β)) :
    min (x ^ (1 - α) * y) (x * y ^ (1 - β)) = x ^ (1 - α) * y := by
  refine min_eq_left ?_
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · simp [mul_nonneg hx0.le (Real.rpow_nonneg le_rfl _)]
  · have hyβ : y ^ β ≤ x ^ α := by
      calc y ^ β ≤ (x ^ (α / β)) ^ β := Real.rpow_le_rpow hy_pos.le hy_le hβ_pos.le
        _ = x ^ (α / β * β) := (Real.rpow_mul hx0.le _ _).symm
        _ = x ^ α := by rw [div_mul_cancel₀ _ (ne_of_gt hβ_pos)]
    calc x ^ (1 - α) * y = x ^ (1 - α) * (y ^ (1 - β) * y ^ β) := by
          rw [← Real.rpow_add' hy_pos.le (by norm_num : (1 - β) + β ≠ 0),
            sub_add_cancel, Real.rpow_one]
      _ ≤ x ^ (1 - α) * (y ^ (1 - β) * x ^ α) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hyβ (Real.rpow_nonneg hy_pos.le _))
            (Real.rpow_nonneg hx0.le _)
      _ = x * y ^ (1 - β) := by
          rw [show x ^ (1 - α) * (y ^ (1 - β) * x ^ α) =
            (x ^ (1 - α) * x ^ α) * y ^ (1 - β) by ring,
            ← Real.rpow_add' hx0.le (by norm_num : (1 - α) + α ≠ 0),
            sub_add_cancel, Real.rpow_one]

private lemma mo_min_eq_right {α β x y : ℝ} (hβ_pos : 0 < β)
    (hx0 : 0 < x) (hy_ge : x ^ (α / β) ≤ y) :
    min (x ^ (1 - α) * y) (x * y ^ (1 - β)) = x * y ^ (1 - β) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hy_ge
  refine min_eq_right ?_
  have hxα : x ^ α ≤ y ^ β := by
    calc x ^ α = x ^ (α / β * β) := by rw [div_mul_cancel₀ _ (ne_of_gt hβ_pos)]
      _ = (x ^ (α / β)) ^ β := Real.rpow_mul hx0.le _ _
      _ ≤ y ^ β := Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) hy_ge hβ_pos.le
  calc x * y ^ (1 - β) = (x ^ (1 - α) * x ^ α) * y ^ (1 - β) := by
        rw [← Real.rpow_add' hx0.le (by norm_num : (1 - α) + α ≠ 0),
          sub_add_cancel, Real.rpow_one]
    _ ≤ (x ^ (1 - α) * y ^ β) * y ^ (1 - β) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hxα (Real.rpow_nonneg hx0.le _))
          (Real.rpow_nonneg hy_pos.le _)
    _ = x ^ (1 - α) * y := by
        rw [show (x ^ (1 - α) * y ^ β) * y ^ (1 - β) =
          x ^ (1 - α) * (y ^ (1 - β) * y ^ β) by ring,
          ← Real.rpow_add' hy_pos.le (by norm_num : (1 - β) + β ≠ 0),
          sub_add_cancel, Real.rpow_one]

private lemma mo_inner_integral_pos {α β x : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hα_pos : 0 < α) (hβ_pos : 0 < β)
    (hx0 : 0 < x) (hx1 : x < 1) :
    (∫ y in (0 : ℝ)..1, min (x ^ (1 - α) * y) (x * y ^ (1 - β))) =
      x ^ (1 - α + 2 * (α / β)) / 2 + (x - x ^ (1 + (2 - β) * (α / β))) / (2 - β) := by
  let γ : ℝ := α / β
  let s : ℝ := x ^ γ
  have hs0 : 0 ≤ s := Real.rpow_nonneg hx0.le γ
  have hs1 : s ≤ 1 := Real.rpow_le_one hx0.le hx1.le (div_pos hα_pos hβ_pos).le
  have hcont : Continuous (fun y : ℝ ↦ min (x ^ (1 - α) * y) (x * y ^ (1 - β))) :=
    (continuous_const.mul continuous_id).min
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hβ.2)))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 s) (hcont.intervalIntegrable s 1)]
  have hle_left : ∀ y ∈ Set.uIcc (0 : ℝ) s,
      min (x ^ (1 - α) * y) (x * y ^ (1 - β)) = x ^ (1 - α) * y := fun y hy ↦ by
    rw [Set.uIcc_of_le hs0] at hy; exact mo_min_eq_left hβ_pos hx0 hy.1 hy.2
  have hle_right : ∀ y ∈ Set.uIcc s 1,
      min (x ^ (1 - α) * y) (x * y ^ (1 - β)) = x * y ^ (1 - β) := fun y hy ↦ by
    rw [Set.uIcc_of_le hs1] at hy; exact mo_min_eq_right hβ_pos hx0 hy.1
  rw [intervalIntegral.integral_congr hle_left, intervalIntegral.integral_congr hle_right,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_rpow (Or.inl (by linarith [hβ.2] : (-1 : ℝ) < 1 - β))]
  have h1β : (1 - β) + 1 = 2 - β := by ring
  have hs_sq : (s ^ 2 - (0 : ℝ) ^ 2) / 2 = x ^ (2 * γ) / 2 := by
    have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h0, sub_zero]
    dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Nat.cast_ofNat]; ring_nf
  have hs_pow : s ^ (2 - β) = x ^ ((2 - β) * γ) := by
    dsimp only [s]; rw [← Real.rpow_mul hx0.le]; ring_nf
  rw [Real.one_rpow, h1β, hs_sq, hs_pow,
    show x ^ (1 - α) * (x ^ (2 * γ) / 2) = (x ^ (1 - α) * x ^ (2 * γ)) / 2 by ring,
    ← Real.rpow_add hx0,
    show x * ((1 - x ^ ((2 - β) * γ)) / (2 - β)) =
      (x - x ^ (1 : ℝ) * x ^ ((2 - β) * γ)) / (2 - β) by rw [Real.rpow_one]; ring,
    ← Real.rpow_add hx0]

private lemma mo_inner_sq_integral_pos {α β x : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hα_pos : 0 < α) (hβ_pos : 0 < β)
    (hx0 : 0 < x) (hx1 : x < 1) :
    (∫ y in (0 : ℝ)..1, (min (x ^ (1 - α) * y) (x * y ^ (1 - β))) ^ 2) =
      x ^ (2 - 2 * α + 3 * (α / β)) / 3 +
        (x ^ 2 - x ^ (2 + (3 - 2 * β) * (α / β))) / (3 - 2 * β) := by
  let γ : ℝ := α / β
  let s : ℝ := x ^ γ
  have hs0 : 0 ≤ s := Real.rpow_nonneg hx0.le γ
  have hs1 : s ≤ 1 := Real.rpow_le_one hx0.le hx1.le (div_pos hα_pos hβ_pos).le
  have hcont : Continuous (fun y : ℝ ↦ (min (x ^ (1 - α) * y) (x * y ^ (1 - β))) ^ 2) :=
    ((continuous_const.mul continuous_id).min
      (continuous_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hβ.2)))).pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 s) (hcont.intervalIntegrable s 1)]
  have hle_left : ∀ y ∈ Set.uIcc (0 : ℝ) s,
      (min (x ^ (1 - α) * y) (x * y ^ (1 - β))) ^ 2 = (x ^ (1 - α)) ^ 2 * y ^ 2 := fun y hy ↦ by
    rw [Set.uIcc_of_le hs0] at hy; rw [mo_min_eq_left hβ_pos hx0 hy.1 hy.2]; ring
  have hle_right : ∀ y ∈ Set.uIcc s 1,
      (min (x ^ (1 - α) * y) (x * y ^ (1 - β))) ^ 2 = x ^ 2 * y ^ (2 - 2 * β) := fun y hy ↦ by
    rw [Set.uIcc_of_le hs1] at hy
    have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 γ) hy.1
    rw [mo_min_eq_right hβ_pos hx0 hy.1, mul_pow, ← Real.rpow_natCast (y ^ (1 - β)) 2,
      ← Real.rpow_mul hy_pos.le, Nat.cast_ofNat]
    ring_nf
  rw [intervalIntegral.integral_congr hle_left, intervalIntegral.integral_congr hle_right,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_rpow (Or.inl (by linarith [hβ.2] : (-1 : ℝ) < 2 - 2 * β))]
  have h2β : (2 - 2 * β) + 1 = 3 - 2 * β := by ring
  have hs_cube : (s ^ (2 + 1) - (0 : ℝ) ^ (2 + 1)) / ((2 : ℕ) + 1 : ℝ) = x ^ (3 * γ) / 3 := by
    have h0 : (0 : ℝ) ^ (2 + 1) = 0 := by norm_num
    rw [h0, sub_zero]
    dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; push_cast; ring_nf
  have hs_pow : s ^ (3 - 2 * β) = x ^ ((3 - 2 * β) * γ) := by
    dsimp only [s]; rw [← Real.rpow_mul hx0.le]; ring_nf
  have hx1α : (x ^ (1 - α)) ^ 2 = x ^ (2 - 2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Nat.cast_ofNat]; ring_nf
  rw [Real.one_rpow, h2β, hs_cube, hs_pow, hx1α,
    show x ^ (2 - 2 * α) * (x ^ (3 * γ) / 3) = (x ^ (2 - 2 * α) * x ^ (3 * γ)) / 3 by ring,
    ← Real.rpow_add hx0,
    show x ^ 2 * ((1 - x ^ ((3 - 2 * β) * γ)) / (3 - 2 * β)) =
      (x ^ 2 - x ^ (2 : ℝ) * x ^ ((3 - 2 * β) * γ)) / (3 - 2 * β) by
      rw [← Real.rpow_natCast x 2, Nat.cast_ofNat]; ring,
    ← Real.rpow_add hx0]

private lemma mo_eq_indep_of_zero_left {β : ℝ} (h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    marshallOlkin 0 β h0 hβ = ProbabilityTheory.Copula.indep := by
  ext u v
  rw [marshallOlkin_apply, indep_apply, sub_zero, Real.rpow_zero, Real.rpow_one, min_eq_right
    (Real.rpow_le_one (unitInterval.nonneg v) (unitInterval.le_one v) hβ.1),
    mul_assoc, ← Real.rpow_add' (unitInterval.nonneg v) (by norm_num : (1 - β) + β ≠ 0),
    sub_add_cancel, Real.rpow_one]

private lemma mo_eq_indep_of_zero_right {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    marshallOlkin α 0 hα h0 = ProbabilityTheory.Copula.indep := by
  rw [← swap_swap (marshallOlkin α 0 hα h0), swap_marshallOlkin,
    mo_eq_indep_of_zero_left h0 hα, swap_indep]

private lemma integral_indep_val :
    (∫ p : unitInterval × unitInterval, ProbabilityTheory.Copula.indep p.1 p.2) = 1 / 4 := by
  simp only [indep_apply]
  rw [integral_prod_unitInterval_eq_iterated₂ (f := fun x y : ℝ ↦ x * y) (by fun_prop)]
  have h1 : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, x * y) = x / 2 := fun x ↦ by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  simp_rw [h1, intervalIntegral.integral_div, integral_id]; norm_num

private lemma integral_fst_mul_indep_val :
    (∫ p : unitInterval × unitInterval, (p.1 : ℝ) * ProbabilityTheory.Copula.indep p.1 p.2) =
      1 / 6 := by
  simp only [indep_apply]
  rw [integral_prod_unitInterval_eq_iterated₂ (f := fun x y : ℝ ↦ x * (x * y)) (by fun_prop)]
  have h1 : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, x * (x * y)) = x ^ 2 / 2 := fun x ↦ by
    have hfun : (fun y : ℝ ↦ x * (x * y)) = fun y ↦ x ^ 2 * y := by ext y; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_id]; ring
  simp_rw [h1, intervalIntegral.integral_div, integral_pow]; norm_num

private lemma integral_sq_indep_val :
    (∫ p : unitInterval × unitInterval, (ProbabilityTheory.Copula.indep p.1 p.2) ^ 2) = 1 / 9 := by
  simp only [indep_apply]
  rw [integral_prod_unitInterval_eq_iterated₂ (f := fun x y : ℝ ↦ (x * y) ^ 2) (by fun_prop)]
  have h1 : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, (x * y) ^ 2) = x ^ 2 / 3 := fun x ↦ by
    have hfun : (fun y : ℝ ↦ (x * y) ^ 2) = fun y ↦ x ^ 2 * y ^ 2 := by ext y; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_pow]; ring
  simp_rw [h1, intervalIntegral.integral_div, integral_pow]; norm_num

/-- First moment `∫_{[0, 1]^2} C_{α, β}(u, v) du dv` of the Marshall--Olkin copula for
`(α, β) ∈ [0, 1]^2 \ {(0, 0)}`. -/
theorem integral_marshallOlkin {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hne : (α, β) ≠ (0, 0)) :
    (∫ p : unitInterval × unitInterval, marshallOlkin α β hα hβ p.1 p.2) =
      (α + β) / (2 * (2 * α + 2 * β - α * β)) := by
  have hden_ne : 2 * (2 * α + 2 * β - α * β) ≠ 0 := by
    have : 0 < α * (2 - β) + 2 * β := by
      rcases eq_or_lt_of_le hα.1 with rfl | hαp
      · have hβp : 0 < β := lt_of_le_of_ne hβ.1 fun h ↦ hne (Prod.ext rfl h.symm)
        linarith
      · nlinarith [hβ.1, hβ.2]
    linarith
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · have hβ_ne : β ≠ 0 := fun h ↦ hne (Prod.ext rfl h)
    rw [mo_eq_indep_of_zero_left hα hβ, integral_indep_val]
    field_simp [hden_ne, hβ_ne]; ring
  · rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
    · rw [mo_eq_indep_of_zero_right hα hβ, integral_indep_val]
      field_simp [hden_ne]; ring
    · have hcont : Continuous (fun z : ℝ × ℝ ↦ min (z.1 ^ (1 - α) * z.2) (z.1 * z.2 ^ (1 - β))) :=
        ((continuous_fst.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hα.2)).mul continuous_snd).min
          (continuous_fst.mul
            (continuous_snd.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hβ.2)))
      have heq_f : (fun p : unitInterval × unitInterval ↦ marshallOlkin α β hα hβ p.1 p.2) =
          fun p ↦ min ((p.1 : ℝ) ^ (1 - α) * p.2) ((p.1 : ℝ) * (p.2 : ℝ) ^ (1 - β)) := by
        ext p; exact marshallOlkin_eq_min α β hα hβ p.1 p.2
      rw [heq_f, integral_prod_unitInterval_eq_iterated hcont]
      let p₁ : ℝ := 1 - α + 2 * (α / β)
      have hp₁_eq : 1 + (2 - β) * (α / β) = p₁ := by
        dsimp only [p₁]; field_simp [ne_of_gt hβ_pos]; ring
      have hp₁_pos : 0 < p₁ := by
        dsimp only [p₁]; have := div_pos hα_pos hβ_pos; linarith [hα.2]
      have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 →
          (∫ y in (0 : ℝ)..1, min (x ^ (1 - α) * y) (x * y ^ (1 - β))) =
            (1 / 2 - 1 / (2 - β)) * x ^ p₁ + (1 / (2 - β)) * x := by
        have hne1 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := ae_iff.mpr (by simp)
        refine hne1.mono fun x hxne hx ↦ ?_
        rw [Set.uIoc_of_le zero_le_one] at hx
        rw [mo_inner_integral_pos hβ hα_pos hβ_pos hx.1 (lt_of_le_of_ne hx.2 hxne), hp₁_eq]
        ring
      rw [intervalIntegral.integral_congr_ae hae]
      have h1_int : IntervalIntegrable (fun x : ℝ ↦ (1 / 2 - 1 / (2 - β)) * x ^ p₁) volume 0 1 :=
        (continuous_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr hp₁_pos.le)).intervalIntegrable 0 1
      have h2_int : IntervalIntegrable (fun x : ℝ ↦ (1 / (2 - β)) * x) volume 0 1 :=
        (by fun_prop : Continuous fun x : ℝ ↦ (1 / (2 - β)) * x).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add h1_int h2_int, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), integral_id]
      simp only [Real.one_rpow, Real.zero_rpow (by linarith : p₁ + 1 ≠ 0), sub_zero]
      have hp₁_add : p₁ + 1 = (2 * α + 2 * β - α * β) / β := by
        dsimp only [p₁]; field_simp [ne_of_gt hβ_pos]; ring
      have h2β_ne : (2 : ℝ) - β ≠ 0 := by linarith [hβ.2]
      have hp₁_add_ne : p₁ + 1 ≠ 0 := by linarith
      have hden1 : β * 2 - β * α + α * 2 ≠ 0 := by intro h; apply hden_ne; linarith
      have hinv1 : (β * 2 - β * α + α * 2) * (β * 2 - β * α + α * 2)⁻¹ = 1 :=
        mul_inv_cancel₀ hden1
      rw [hp₁_add]; field_simp [ne_of_gt hβ_pos, h2β_ne]
      linear_combination -hinv1

private lemma integral_fst_mul_marshallOlkin {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hne : (α, β) ≠ (0, 0)) :
    (∫ p : unitInterval × unitInterval, (p.1 : ℝ) * marshallOlkin α β hα hβ p.1 p.2) =
      (2 * α + 3 * β) / (6 * (2 * α + 3 * β - α * β)) := by
  have hden_ne : 6 * (2 * α + 3 * β - α * β) ≠ 0 := by
    have : 0 < α * (2 - β) + 3 * β := by
      rcases eq_or_lt_of_le hα.1 with rfl | hαp
      · have hβp : 0 < β := lt_of_le_of_ne hβ.1 fun h ↦ hne (Prod.ext rfl h.symm)
        linarith
      · nlinarith [hβ.1, hβ.2]
    linarith
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · have hβ_ne : β ≠ 0 := fun h ↦ hne (Prod.ext rfl h)
    rw [mo_eq_indep_of_zero_left hα hβ, integral_fst_mul_indep_val]
    field_simp [hden_ne, hβ_ne]; ring
  · rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
    · rw [mo_eq_indep_of_zero_right hα hβ, integral_fst_mul_indep_val]
      field_simp [hden_ne]; ring
    · have hcont : Continuous
          (fun z : ℝ × ℝ ↦ z.1 * min (z.1 ^ (1 - α) * z.2) (z.1 * z.2 ^ (1 - β))) :=
        continuous_fst.mul
          (((continuous_fst.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hα.2)).mul continuous_snd).min
            (continuous_fst.mul
              (continuous_snd.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hβ.2))))
      have heq_f : (fun p : unitInterval × unitInterval ↦
          (p.1 : ℝ) * marshallOlkin α β hα hβ p.1 p.2) =
          fun p ↦ (p.1 : ℝ) *
            min ((p.1 : ℝ) ^ (1 - α) * p.2) ((p.1 : ℝ) * (p.2 : ℝ) ^ (1 - β)) := by
        ext p; rw [marshallOlkin_eq_min]
      rw [heq_f, integral_prod_unitInterval_eq_iterated hcont]
      let p₁ : ℝ := 1 - α + 2 * (α / β)
      have hp₁_eq : 1 + (2 - β) * (α / β) = p₁ := by
        dsimp only [p₁]; field_simp [ne_of_gt hβ_pos]; ring
      have hp₁_pos : 0 < p₁ := by
        dsimp only [p₁]; have := div_pos hα_pos hβ_pos; linarith [hα.2]
      have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 →
          (∫ y in (0 : ℝ)..1, x * min (x ^ (1 - α) * y) (x * y ^ (1 - β))) =
            (1 / 2 - 1 / (2 - β)) * x ^ (p₁ + 1) + (1 / (2 - β)) * x ^ 2 := by
        have hne1 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := ae_iff.mpr (by simp)
        refine hne1.mono fun x hxne hx ↦ ?_
        rw [Set.uIoc_of_le zero_le_one] at hx
        rw [intervalIntegral.integral_const_mul,
          mo_inner_integral_pos hβ hα_pos hβ_pos hx.1 (lt_of_le_of_ne hx.2 hxne), hp₁_eq,
          Real.rpow_add hx.1 p₁ 1, Real.rpow_one]
        dsimp only [p₁]; ring
      rw [intervalIntegral.integral_congr_ae hae]
      have h1_int : IntervalIntegrable
          (fun x : ℝ ↦ (1 / 2 - 1 / (2 - β)) * x ^ (p₁ + 1)) volume 0 1 :=
        (continuous_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))).intervalIntegrable 0 1
      have h2_int : IntervalIntegrable (fun x : ℝ ↦ (1 / (2 - β)) * x ^ 2) volume 0 1 :=
        (by fun_prop : Continuous fun x : ℝ ↦ (1 / (2 - β)) * x ^ 2).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add h1_int h2_int, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), integral_pow]
      simp only [Real.one_rpow, Real.zero_rpow (by linarith : (p₁ + 1) + 1 ≠ 0), sub_zero]
      have hp₁_add2 : (p₁ + 1) + 1 = (2 * α + 3 * β - α * β) / β := by
        dsimp only [p₁]; field_simp [ne_of_gt hβ_pos]; ring
      have h2β_ne : (2 : ℝ) - β ≠ 0 := by linarith [hβ.2]
      have hp₁_add2_ne : (p₁ + 1) + 1 ≠ 0 := by linarith
      have hden2 : β * 3 - β * α + α * 2 ≠ 0 := by intro h; apply hden_ne; linarith
      have hinv2 : (β * 3 - β * α + α * 2) * (β * 3 - β * α + α * 2)⁻¹ = 1 :=
        mul_inv_cancel₀ hden2
      rw [hp₁_add2]; field_simp [ne_of_gt hβ_pos, h2β_ne]
      linear_combination -12 * hinv2

private lemma integral_snd_mul_marshallOlkin {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hne : (α, β) ≠ (0, 0)) :
    (∫ p : unitInterval × unitInterval, (p.2 : ℝ) * marshallOlkin α β hα hβ p.1 p.2) =
      (2 * β + 3 * α) / (6 * (2 * β + 3 * α - α * β)) := by
  have hmp : MeasurePreserving (Prod.swap : unitInterval × unitInterval → _) volume volume := by
    rw [Measure.volume_eq_prod unitInterval unitInterval]; exact Measure.measurePreserving_swap
  have hme : MeasurableEmbedding (Prod.swap : unitInterval × unitInterval → _) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  have hswap : (∫ p : unitInterval × unitInterval,
      (p.2 : ℝ) * marshallOlkin α β hα hβ p.1 p.2) =
      ∫ p : unitInterval × unitInterval, (p.1 : ℝ) * marshallOlkin β α hβ hα p.1 p.2 := by
    have h2 := (hme.integral_map (μ := volume)
      (fun p : unitInterval × unitInterval ↦
        (p.1 : ℝ) * marshallOlkin β α hβ hα p.1 p.2)).symm.trans
      (by rw [hmp.map_eq])
    rw [← h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Prod.fst_swap, Prod.snd_swap]
    rw [← swap_apply, swap_marshallOlkin]
  rw [hswap, integral_fst_mul_marshallOlkin hβ hα (fun h ↦ hne (Prod.ext (congrArg Prod.snd h)
    (congrArg Prod.fst h)))]
  ring

private theorem linearMomentR_marshallOlkin {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hne : (α, β) ≠ (0, 0)) :
    linearMomentR (marshallOlkin α β hα hβ) =
      (2 * α + 3 * β) / (6 * (2 * α + 3 * β - α * β)) +
        (2 * β + 3 * α) / (6 * (2 * β + 3 * α - α * β)) := by
  rw [linearMomentR_def]
  have h1 : Integrable (fun p : unitInterval × unitInterval ↦
      (p.1 : ℝ) * marshallOlkin α β hα hβ p.1 p.2) volume :=
    integrable_of_continuous_compact
      ((continuous_subtype_val.comp continuous_fst).mul
        (marshallOlkin α β hα hβ).continuous_uncurry)
  have h2 : Integrable (fun p : unitInterval × unitInterval ↦
      (p.2 : ℝ) * marshallOlkin α β hα hβ p.1 p.2) volume :=
    integrable_of_continuous_compact
      ((continuous_subtype_val.comp continuous_snd).mul
        (marshallOlkin α β hα hβ).continuous_uncurry)
  have heq : (fun p : unitInterval × unitInterval ↦
      ((p.1 : ℝ) + p.2) * marshallOlkin α β hα hβ p.1 p.2) =
      fun p ↦ (p.1 : ℝ) * marshallOlkin α β hα hβ p.1 p.2 +
        (p.2 : ℝ) * marshallOlkin α β hα hβ p.1 p.2 := by ext p; ring
  rw [heq, integral_add h1 h2, integral_fst_mul_marshallOlkin hα hβ hne,
    integral_snd_mul_marshallOlkin hα hβ hne]

/-- Second moment `∫_{[0, 1]^2} C_{α, β}(u, v)^2 du dv` of the Marshall--Olkin copula for
`(α, β) ∈ [0, 1]^2 \ {(0, 0)}`. -/
theorem integral_sq_marshallOlkin {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hne : (α, β) ≠ (0, 0)) :
    (∫ p : unitInterval × unitInterval, (marshallOlkin α β hα hβ p.1 p.2) ^ 2) =
      (α + β) / (3 * (3 * α + 3 * β - 2 * α * β)) := by
  have hden_ne : 3 * (3 * α + 3 * β - 2 * α * β) ≠ 0 := by
    have : 0 < α * (3 - 2 * β) + 3 * β := by
      rcases eq_or_lt_of_le hα.1 with rfl | hαp
      · have hβp : 0 < β := lt_of_le_of_ne hβ.1 fun h ↦ hne (Prod.ext rfl h.symm)
        linarith
      · nlinarith [hβ.1, hβ.2]
    linarith
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · have hβ_ne : β ≠ 0 := fun h ↦ hne (Prod.ext rfl h)
    rw [mo_eq_indep_of_zero_left hα hβ, integral_sq_indep_val]
    field_simp [hden_ne, hβ_ne]; ring
  · rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
    · rw [mo_eq_indep_of_zero_right hα hβ, integral_sq_indep_val]
      field_simp [hden_ne]; ring
    · have hcont : Continuous
          (fun z : ℝ × ℝ ↦ (min (z.1 ^ (1 - α) * z.2) (z.1 * z.2 ^ (1 - β))) ^ 2) :=
        (((continuous_fst.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hα.2)).mul continuous_snd).min
          (continuous_fst.mul
            (continuous_snd.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hβ.2)))).pow 2
      have heq_f : (fun p : unitInterval × unitInterval ↦
          (marshallOlkin α β hα hβ p.1 p.2) ^ 2) =
          fun p ↦ (min ((p.1 : ℝ) ^ (1 - α) * p.2) ((p.1 : ℝ) * (p.2 : ℝ) ^ (1 - β))) ^ 2 := by
        ext p; rw [marshallOlkin_eq_min]
      rw [heq_f, integral_prod_unitInterval_eq_iterated hcont]
      let p₂ : ℝ := 2 - 2 * α + 3 * (α / β)
      have hp₂_eq : 2 + (3 - 2 * β) * (α / β) = p₂ := by
        dsimp only [p₂]; field_simp [ne_of_gt hβ_pos]; ring
      have hp₂_pos : 0 < p₂ := by
        dsimp only [p₂]; have := div_pos hα_pos hβ_pos; linarith [hα.2]
      have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 →
          (∫ y in (0 : ℝ)..1, (min (x ^ (1 - α) * y) (x * y ^ (1 - β))) ^ 2) =
            (1 / 3 - 1 / (3 - 2 * β)) * x ^ p₂ + (1 / (3 - 2 * β)) * x ^ 2 := by
        have hne1 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := ae_iff.mpr (by simp)
        refine hne1.mono fun x hxne hx ↦ ?_
        rw [Set.uIoc_of_le zero_le_one] at hx
        rw [mo_inner_sq_integral_pos hβ hα_pos hβ_pos hx.1 (lt_of_le_of_ne hx.2 hxne), hp₂_eq]
        ring
      rw [intervalIntegral.integral_congr_ae hae]
      have h1_int : IntervalIntegrable
          (fun x : ℝ ↦ (1 / 3 - 1 / (3 - 2 * β)) * x ^ p₂) volume 0 1 :=
        (continuous_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr hp₂_pos.le)).intervalIntegrable 0 1
      have h2_int : IntervalIntegrable (fun x : ℝ ↦ (1 / (3 - 2 * β)) * x ^ 2) volume 0 1 :=
        (by fun_prop : Continuous fun x : ℝ ↦ (1 / (3 - 2 * β)) * x ^ 2).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add h1_int h2_int, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), integral_pow]
      simp only [Real.one_rpow, Real.zero_rpow (by linarith : p₂ + 1 ≠ 0), sub_zero]
      have hp₂_add : p₂ + 1 = (3 * α + 3 * β - 2 * α * β) / β := by
        dsimp only [p₂]; field_simp [ne_of_gt hβ_pos]; ring
      have h3β_ne : (3 : ℝ) - 2 * β ≠ 0 := by linarith [hβ.2]
      have hp₂_add_ne : p₂ + 1 ≠ 0 := by linarith
      have hden3 : β * 3 - β * α * 2 + α * 3 ≠ 0 := by intro h; apply hden_ne; linarith
      have hinv3 : (β * 3 - β * α * 2 + α * 3) * (β * 3 - β * α * 2 + α * 3)⁻¹ = 1 :=
        mul_inv_cancel₀ hden3
      rw [hp₂_add]; field_simp [ne_of_gt hβ_pos, h3β_ne]
      linear_combination -3 * hinv3

private lemma survExtropy_eq_moments (C : Copula) :
    survExtropy C =
      (1 / 4 : ℝ) *
        (1 / 6 + 2 * (∫ p : unitInterval × unitInterval, C p.1 p.2) -
          2 * linearMomentR C + ∫ p : unitInterval × unitInterval, (C p.1 p.2) ^ 2) := by
  rw [survExtropy_eq_integral_shift, linearMomentR_def]
  have h2 : Integrable (fun p : unitInterval × unitInterval ↦
      (1 - (p.1 : ℝ) - p.2) ^ 2) volume :=
    integrable_of_continuous_compact
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).sub
        (continuous_subtype_val.comp continuous_snd)).pow 2)
  have h3 : Integrable (fun p : unitInterval × unitInterval ↦ 2 * C p.1 p.2) volume :=
    (integrable_of_continuous_compact C.continuous_uncurry).const_mul 2
  have h4 : Integrable (fun p : unitInterval × unitInterval ↦
      2 * (((p.1 : ℝ) + p.2) * C p.1 p.2)) volume :=
    (integrable_of_continuous_compact
      (((continuous_subtype_val.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd)).mul C.continuous_uncurry)).const_mul 2
  have h5 : Integrable (fun p : unitInterval × unitInterval ↦ (C p.1 p.2) ^ 2) volume :=
    integrable_of_continuous_compact (C.continuous_uncurry.pow 2)
  have hexp : (fun p : unitInterval × unitInterval ↦
      (1 - (p.1 : ℝ) - p.2 + C p.1 p.2) ^ 2) =
      fun p ↦ ((1 - (p.1 : ℝ) - p.2) ^ 2 + 2 * C p.1 p.2 -
        2 * (((p.1 : ℝ) + p.2) * C p.1 p.2)) + (C p.1 p.2) ^ 2 := by ext p; ring
  have hshift_int : (∫ p : unitInterval × unitInterval, (1 - (p.1 : ℝ) - p.2) ^ 2) = 1 / 6 := by
    have h4eq : (1 / 4 : ℝ) * (∫ p : unitInterval × unitInterval, (1 - (p.1 : ℝ) - p.2) ^ 2) =
        1 / 24 := by
      have h0 := survExtropy_eq_integral_shift ProbabilityTheory.Copula.indep
      rw [survExtropy_indep] at h0
      rw [integral_prod_unitInterval_eq_iterated (F := fun z : ℝ × ℝ ↦
        (1 - z.1 - z.2) ^ 2) (by fun_prop)]
      have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, (1 - x - y) ^ 2) =
          (1 - x) ^ 2 + (-2 * (1 - x)) / 2 + 1 / 3 + 0 / 4 + 0 / 5 + 0 / 6 + 0 / 7 := fun x ↦ by
        have hfun : (fun y : ℝ ↦ (1 - x - y) ^ 2) = fun y ↦
            (1 - x) ^ 2 + (-2 * (1 - x)) * y + 1 * y ^ 2 +
              0 * y ^ 3 + 0 * y ^ 4 + 0 * y ^ 5 + 0 * y ^ 6 := by ext y; ring
        rw [hfun, integral_poly6_zero_one]
      have houter : (fun x : ℝ ↦ ∫ y in (0 : ℝ)..1, (1 - x - y) ^ 2) = fun x ↦
          (1 / 3 : ℝ) + (-1 : ℝ) * x + 1 * x ^ 2 +
            0 * x ^ 3 + 0 * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6 := by
        ext x; rw [hinner x]; ring
      rw [houter, integral_poly6_zero_one]; norm_num
    linarith
  rw [hexp,
    integral_add (f := fun p : unitInterval × unitInterval ↦
        (1 - (p.1 : ℝ) - p.2) ^ 2 + 2 * C p.1 p.2 - 2 * (((p.1 : ℝ) + p.2) * C p.1 p.2))
      (g := fun p : unitInterval × unitInterval ↦ (C p.1 p.2) ^ 2) ((h2.add h3).sub h4) h5,
    integral_sub (f := fun p : unitInterval × unitInterval ↦
        (1 - (p.1 : ℝ) - p.2) ^ 2 + 2 * C p.1 p.2)
      (g := fun p : unitInterval × unitInterval ↦
        2 * (((p.1 : ℝ) + p.2) * C p.1 p.2)) (h2.add h3) h4,
    integral_add (f := fun p : unitInterval × unitInterval ↦ (1 - (p.1 : ℝ) - p.2) ^ 2)
      (g := fun p : unitInterval × unitInterval ↦ 2 * C p.1 p.2) h2 h3,
    integral_const_mul, integral_const_mul, hshift_int]

/-- **Marshall--Olkin `SCEx`** (Table 6): exact rational closed form for
`(α, β) ∈ [0, 1]^2 \ {(0, 0)}` (at `(0, 0)`, `marshallOlkin 0 0 = indep` has `SCEx = 1 / 36`). -/
theorem survExtropy_marshallOlkin {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hne : (α, β) ≠ (0, 0)) :
    survExtropy (marshallOlkin α β hα hβ) =
      (1 / 4 : ℝ) *
        (1 / 6 + (α + β) / (2 * α + 2 * β - α * β) -
          (2 * α + 3 * β) / (3 * (2 * α + 3 * β - α * β)) -
          (2 * β + 3 * α) / (3 * (2 * β + 3 * α - α * β)) +
          (α + β) / (3 * (3 * α + 3 * β - 2 * α * β))) := by
  have hd1 : 2 * α + 2 * β - α * β ≠ 0 := by
    have : 0 < α * (2 - β) + 2 * β := by
      rcases eq_or_lt_of_le hα.1 with rfl | hαp
      · have hβp : 0 < β := lt_of_le_of_ne hβ.1 fun h ↦ hne (Prod.ext rfl h.symm)
        linarith
      · nlinarith [hβ.1, hβ.2]
    linarith
  have hd2 : 2 * α + 3 * β - α * β ≠ 0 := by
    have : 0 < α * (2 - β) + 3 * β := by
      rcases eq_or_lt_of_le hα.1 with rfl | hαp
      · have hβp : 0 < β := lt_of_le_of_ne hβ.1 fun h ↦ hne (Prod.ext rfl h.symm)
        linarith
      · nlinarith [hβ.1, hβ.2]
    linarith
  have hd3 : 2 * β + 3 * α - α * β ≠ 0 := by
    have : 0 < β * (2 - α) + 3 * α := by
      rcases eq_or_lt_of_le hβ.1 with rfl | hβp
      · have hαp : 0 < α := lt_of_le_of_ne hα.1 fun h ↦ hne (Prod.ext h.symm rfl)
        linarith
      · nlinarith [hα.1, hα.2]
    linarith
  have hd4 : 3 * α + 3 * β - 2 * α * β ≠ 0 := by
    have : 0 < α * (3 - 2 * β) + 3 * β := by
      rcases eq_or_lt_of_le hα.1 with rfl | hαp
      · have hβp : 0 < β := lt_of_le_of_ne hβ.1 fun h ↦ hne (Prod.ext rfl h.symm)
        linarith
      · nlinarith [hβ.1, hβ.2]
    linarith
  rw [survExtropy_eq_moments, integral_marshallOlkin hα hβ hne,
    linearMomentR_marshallOlkin hα hβ hne, integral_sq_marshallOlkin hα hβ hne]
  field_simp [hd1, hd2, hd3, hd4]; ring

/-- Refutation of Table 6's printed Marshall--Olkin expression at `α = β = 1 / 2`. -/
theorem survExtropy_marshallOlkin_ne_printed :
    let hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    survExtropy (marshallOlkin (1 / 2) (1 / 2) hhalf hhalf) ≠
      (1 / 12 : ℝ) *
        (1 / 2 + (2 * (1 / 2 : ℝ) - 3) / ((2 - 1 / 2) * (3 - 1 / 2)) + 1 / (3 - 2 * (1 / 2))) := by
  dsimp only
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [survExtropy_marshallOlkin hhalf hhalf (by norm_num)]
  norm_num

private theorem survExtropy_cuadrasAuge (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    survExtropy (cuadrasAuge α hα) =
      (1 / 12 : ℝ) * (1 / 2 + 6 / (4 - α) - 10 / (5 - α) + 1 / (3 - α)) := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · rw [cuadrasAuge_zero, survExtropy_indep]; norm_num
  · rw [cuadrasAuge_def, survExtropy_marshallOlkin hα hα
      (fun h ↦ ne_of_gt hα_pos (congrArg Prod.fst h))]
    have h4 : (4 : ℝ) - α ≠ 0 := by linarith [hα.2]
    have h5 : (5 : ℝ) - α ≠ 0 := by linarith [hα.2]
    have h3 : (3 : ℝ) - α ≠ 0 := by linarith [hα.2]
    have hα_ne : α ≠ 0 := ne_of_gt hα_pos
    have hd1 : 2 * α + 2 * α - α * α = α * (4 - α) := by ring
    have hd2 : 3 * (2 * α + 3 * α - α * α) = 3 * α * (5 - α) := by ring
    have hd3 : 3 * (3 * α + 3 * α - 2 * α * α) = 6 * α * (3 - α) := by ring
    rw [hd1, hd2, hd3]
    field_simp [hα_ne, h4, h5, h3]; ring

/-- Evaluation of `Copula.survExtropy Copula.frechetUpper` (`= 1 / 24`). -/
@[simp] theorem survExtropy_frechetUpper :
    survExtropy ProbabilityTheory.Copula.frechetUpper = 1 / 24 := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  rw [← cuadrasAuge_one h1, survExtropy_cuadrasAuge 1 h1]; norm_num

private lemma integral_Icc_poly4_zero_one (f : ℝ → ℝ) (c₀ c₁ c₂ c₃ c₄ : ℝ)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4) :
    (∫ x in (0 : ℝ)..1, f x) = c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 + c₄ / 5 := by
  have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 →
      f x = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6 := by
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    rw [hf x ⟨hx.1.le, hx.2⟩]; ring
  rw [intervalIntegral.integral_congr_ae hae, integral_poly6_zero_one]; ring

private lemma integral_indep_mul_frechetUpper :
    (∫ p : unitInterval × unitInterval,
      (p.1 : ℝ) * p.2 * ProbabilityTheory.Copula.frechetUpper p.1 p.2) = 2 / 15 := by
  have hcont : Continuous (Function.uncurry fun x y : ℝ ↦ x * y * min x y) :=
    (continuous_fst.mul continuous_snd).mul (continuous_fst.min continuous_snd)
  have heq : (fun p : unitInterval × unitInterval ↦
      (p.1 : ℝ) * p.2 * ProbabilityTheory.Copula.frechetUpper p.1 p.2) =
      fun p ↦ (p.1 : ℝ) * p.2 * min (p.1 : ℝ) p.2 := by ext p; simp [frechetUpper_apply]
  rw [heq, integral_prod_unitInterval_eq_iterated₂ hcont]
  rw [integral_Icc_poly4_zero_one _ 0 0 (1 / 2) 0 (-1 / 6)]
  · norm_num
  · intro x hx
    have hcx : Continuous (fun y : ℝ ↦ x * y * min x y) :=
      (continuous_const.mul continuous_id).mul (continuous_const.min continuous_id)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcx.intervalIntegrable 0 x) (hcx.intervalIntegrable x 1)]
    have hl : ∀ y ∈ Set.uIcc (0 : ℝ) x, x * y * min x y = 0 + 0 * y + x * y ^ 2 + 0 * y ^ 3 := by
      intro y hy; rw [Set.uIcc_of_le hx.1] at hy; rw [min_eq_right hy.2]; ring
    have hr : ∀ y ∈ Set.uIcc x 1, x * y * min x y = 0 + x ^ 2 * y + 0 * y ^ 2 + 0 * y ^ 3 := by
      intro y hy; rw [Set.uIcc_of_le hx.2] at hy; rw [min_eq_left hy.1]; ring
    rw [intervalIntegral.integral_congr hl, intervalIntegral.integral_congr hr,
      integral_poly3_ab, integral_poly3_ab]
    ring

private lemma integral_sq_frechetUpper :
    (∫ p : unitInterval × unitInterval,
      (ProbabilityTheory.Copula.frechetUpper p.1 p.2) ^ 2) = 1 / 6 := by
  have h0 := survExtropy_frechetUpper
  rw [survExtropy_eq_cumExtropy_of_survival_eq survival_frechetUpper, cumExtropy_def] at h0
  linarith

private lemma integral_indep_mul_frechetLower :
    (∫ p : unitInterval × unitInterval,
      (p.1 : ℝ) * p.2 * ProbabilityTheory.Copula.frechetLower p.1 p.2) = 11 / 120 := by
  have hcont : Continuous (Function.uncurry fun x y : ℝ ↦ x * y * max (x + y - 1) 0) :=
    (continuous_fst.mul continuous_snd).mul
      ((continuous_fst.add continuous_snd |>.sub continuous_const).max continuous_const)
  have heq : (fun p : unitInterval × unitInterval ↦
      (p.1 : ℝ) * p.2 * ProbabilityTheory.Copula.frechetLower p.1 p.2) =
      fun p ↦ (p.1 : ℝ) * p.2 * max ((p.1 : ℝ) + p.2 - 1) 0 := by ext p; simp [frechetLower_apply]
  rw [heq, integral_prod_unitInterval_eq_iterated₂ hcont]
  rw [integral_Icc_poly4_zero_one _ 0 0 0 (1 / 2) (-1 / 6)]
  · norm_num
  · intro x hx
    have hcx : Continuous (fun y : ℝ ↦ x * y * max (x + y - 1) 0) :=
      (continuous_const.mul continuous_id).mul
        ((continuous_const.add continuous_id |>.sub continuous_const).max continuous_const)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcx.intervalIntegrable 0 (1 - x)) (hcx.intervalIntegrable (1 - x) 1)]
    have hl : ∀ y ∈ Set.uIcc (0 : ℝ) (1 - x),
        x * y * max (x + y - 1) 0 = 0 + 0 * y + 0 * y ^ 2 + 0 * y ^ 3 := by
      intro y hy; rw [Set.uIcc_of_le (by linarith [hx.2])] at hy
      rw [max_eq_right (by linarith [hy.2])]; ring
    have hr : ∀ y ∈ Set.uIcc (1 - x) 1,
        x * y * max (x + y - 1) 0 = 0 + (x ^ 2 - x) * y + x * y ^ 2 + 0 * y ^ 3 := by
      intro y hy; rw [Set.uIcc_of_le (by linarith [hx.1])] at hy
      rw [max_eq_left (by linarith [hy.1])]; ring
    rw [intervalIntegral.integral_congr hl, intervalIntegral.integral_congr hr,
      integral_poly3_ab, integral_poly3_ab]
    ring

private lemma integral_sq_frechetLower :
    (∫ p : unitInterval × unitInterval,
      (ProbabilityTheory.Copula.frechetLower p.1 p.2) ^ 2) = 1 / 12 := by
  have hcont : Continuous (Function.uncurry fun x y : ℝ ↦ (max (x + y - 1) 0) ^ 2) :=
    ((continuous_fst.add continuous_snd |>.sub continuous_const).max continuous_const).pow 2
  have heq : (fun p : unitInterval × unitInterval ↦
      (ProbabilityTheory.Copula.frechetLower p.1 p.2) ^ 2) =
      fun p ↦ (max ((p.1 : ℝ) + p.2 - 1) 0) ^ 2 := by ext p; simp [frechetLower_apply]
  rw [heq, integral_prod_unitInterval_eq_iterated₂ hcont]
  rw [integral_Icc_poly4_zero_one _ 0 0 0 (1 / 3) 0]
  · norm_num
  · intro x hx
    have hcx : Continuous (fun y : ℝ ↦ (max (x + y - 1) 0) ^ 2) :=
      ((continuous_const.add continuous_id |>.sub continuous_const).max continuous_const).pow 2
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcx.intervalIntegrable 0 (1 - x)) (hcx.intervalIntegrable (1 - x) 1)]
    have hl : ∀ y ∈ Set.uIcc (0 : ℝ) (1 - x),
        (max (x + y - 1) 0) ^ 2 = 0 + 0 * y + 0 * y ^ 2 + 0 * y ^ 3 := by
      intro y hy; rw [Set.uIcc_of_le (by linarith [hx.2])] at hy
      rw [max_eq_right (by linarith [hy.2])]; ring
    have hr : ∀ y ∈ Set.uIcc (1 - x) 1,
        (max (x + y - 1) 0) ^ 2 = (x - 1) ^ 2 + 2 * (x - 1) * y + 1 * y ^ 2 + 0 * y ^ 3 := by
      intro y hy; rw [Set.uIcc_of_le (by linarith [hx.1])] at hy
      rw [max_eq_left (by linarith [hy.1])]; ring
    rw [intervalIntegral.integral_congr hl, intervalIntegral.integral_congr hr,
      integral_poly3_ab, integral_poly3_ab]
    ring

/-- Evaluation of `Copula.survExtropy Copula.frechetLower` (`= 1 / 48`). -/
@[simp] theorem survExtropy_frechetLower :
    survExtropy ProbabilityTheory.Copula.frechetLower = 1 / 48 := by
  rw [survExtropy_eq_cumExtropy_of_survival_eq survival_frechetLower, cumExtropy_def,
    integral_sq_frechetLower]
  norm_num

/-- **Linear Spearman `SCEx`** (`\label{eq4.8}`):
`J_{C̄}(C_α) = (α^2 + 4 α + 10) / 360` for `α ∈ [0, 1]`. -/
theorem survExtropy_linearSpearman (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    survExtropy (linearSpearman α hα) = (α ^ 2 + 4 * α + 10) / 360 := by
  rw [survExtropy_eq_cumExtropy_of_survival_eq (survival_linearSpearman α hα), cumExtropy_def]
  have h1 : Integrable (fun p : unitInterval × unitInterval ↦
      (1 - α) ^ 2 * ((p.1 : ℝ) * p.2) ^ 2) volume :=
    (integrable_of_continuous_compact
      (((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)).pow 2)).const_mul _
  have h2 : Integrable (fun p : unitInterval × unitInterval ↦
      2 * α * (1 - α) * ((p.1 : ℝ) * p.2 * ProbabilityTheory.Copula.frechetUpper p.1 p.2)) volume :=
    (integrable_of_continuous_compact
      (((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)).mul
        ProbabilityTheory.Copula.frechetUpper.continuous_uncurry)).const_mul _
  have h3 : Integrable (fun p : unitInterval × unitInterval ↦
      α ^ 2 * (ProbabilityTheory.Copula.frechetUpper p.1 p.2) ^ 2) volume :=
    (integrable_of_continuous_compact
      (ProbabilityTheory.Copula.frechetUpper.continuous_uncurry.pow 2)).const_mul _
  have hexp : (fun p : unitInterval × unitInterval ↦ (linearSpearman α hα p.1 p.2) ^ 2) =
      fun p ↦ ((1 - α) ^ 2 * ((p.1 : ℝ) * p.2) ^ 2 +
        2 * α * (1 - α) * ((p.1 : ℝ) * p.2 * ProbabilityTheory.Copula.frechetUpper p.1 p.2)) +
        α ^ 2 * (ProbabilityTheory.Copula.frechetUpper p.1 p.2) ^ 2 := by
    ext p; simp only [linearSpearman_apply, frechetUpper_apply]; ring
  have hsq : (∫ p : unitInterval × unitInterval, ((p.1 : ℝ) * p.2) ^ 2) = 1 / 9 := by
    simpa only [indep_apply] using integral_sq_indep_val
  rw [hexp,
    integral_add (f := fun p : unitInterval × unitInterval ↦
        (1 - α) ^ 2 * ((p.1 : ℝ) * p.2) ^ 2 +
          2 * α * (1 - α) * ((p.1 : ℝ) * p.2 * ProbabilityTheory.Copula.frechetUpper p.1 p.2))
      (g := fun p : unitInterval × unitInterval ↦
        α ^ 2 * (ProbabilityTheory.Copula.frechetUpper p.1 p.2) ^ 2) (h1.add h2) h3,
    integral_add (f := fun p : unitInterval × unitInterval ↦ (1 - α) ^ 2 * ((p.1 : ℝ) * p.2) ^ 2)
      (g := fun p : unitInterval × unitInterval ↦
        2 * α * (1 - α) * ((p.1 : ℝ) * p.2 * ProbabilityTheory.Copula.frechetUpper p.1 p.2)) h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul, hsq,
    integral_indep_mul_frechetUpper, integral_sq_frechetUpper]
  ring

/-- **Shih--Louis `SCEx` for `0 ≤ ρ`** (Table 6):
`J_{C̄}(C_ρ) = (ρ^2 + 4 ρ + 10) / 360`. -/
theorem survExtropy_shihLouis_of_nonneg {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (h0 : 0 ≤ ρ) :
    survExtropy (shihLouis ρ hρ) = (ρ ^ 2 + 4 * ρ + 10) / 360 := by
  rw [shihLouis_of_nonneg hρ h0, survExtropy_linearSpearman]

/-- **Shih--Louis `SCEx` for `ρ ≤ 0`** (Table 6):
`J_{C̄}(C_ρ) = (2 ρ^2 + 7 ρ + 20) / 720`. -/
theorem survExtropy_shihLouis_of_nonpos {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (h0 : ρ ≤ 0) :
    survExtropy (shihLouis ρ hρ) = (2 * ρ ^ 2 + 7 * ρ + 20) / 720 := by
  rw [survExtropy_eq_cumExtropy_of_survival_eq (survival_shihLouis ρ hρ), cumExtropy_def]
  have h1 : Integrable (fun p : unitInterval × unitInterval ↦
      (1 + ρ) ^ 2 * ((p.1 : ℝ) * p.2) ^ 2) volume :=
    (integrable_of_continuous_compact
      (((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)).pow 2)).const_mul _
  have h2 : Integrable (fun p : unitInterval × unitInterval ↦
      -2 * ρ * (1 + ρ) *
        ((p.1 : ℝ) * p.2 * ProbabilityTheory.Copula.frechetLower p.1 p.2)) volume :=
    (integrable_of_continuous_compact
      (((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)).mul
        ProbabilityTheory.Copula.frechetLower.continuous_uncurry)).const_mul _
  have h3 : Integrable (fun p : unitInterval × unitInterval ↦
      ρ ^ 2 * (ProbabilityTheory.Copula.frechetLower p.1 p.2) ^ 2) volume :=
    (integrable_of_continuous_compact
      (ProbabilityTheory.Copula.frechetLower.continuous_uncurry.pow 2)).const_mul _
  have hexp : (fun p : unitInterval × unitInterval ↦ (shihLouis ρ hρ p.1 p.2) ^ 2) =
      fun p ↦ ((1 + ρ) ^ 2 * ((p.1 : ℝ) * p.2) ^ 2 +
        -2 * ρ * (1 + ρ) * ((p.1 : ℝ) * p.2 * ProbabilityTheory.Copula.frechetLower p.1 p.2)) +
        ρ ^ 2 * (ProbabilityTheory.Copula.frechetLower p.1 p.2) ^ 2 := by
    ext p; rw [shihLouis_apply_of_nonpos hρ h0, frechetLower_apply]; ring
  have hsq : (∫ p : unitInterval × unitInterval, ((p.1 : ℝ) * p.2) ^ 2) = 1 / 9 := by
    simpa only [indep_apply] using integral_sq_indep_val
  rw [hexp,
    integral_add (f := fun p : unitInterval × unitInterval ↦
        (1 + ρ) ^ 2 * ((p.1 : ℝ) * p.2) ^ 2 +
          -2 * ρ * (1 + ρ) * ((p.1 : ℝ) * p.2 * ProbabilityTheory.Copula.frechetLower p.1 p.2))
      (g := fun p : unitInterval × unitInterval ↦
        ρ ^ 2 * (ProbabilityTheory.Copula.frechetLower p.1 p.2) ^ 2) (h1.add h2) h3,
    integral_add (f := fun p : unitInterval × unitInterval ↦ (1 + ρ) ^ 2 * ((p.1 : ℝ) * p.2) ^ 2)
      (g := fun p : unitInterval × unitInterval ↦
        -2 * ρ * (1 + ρ) * ((p.1 : ℝ) * p.2 * ProbabilityTheory.Copula.frechetLower p.1 p.2)) h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul, hsq,
    integral_indep_mul_frechetLower, integral_sq_frechetLower]
  ring

/-- Refutation of Table 6's printed Shih--Louis formulas `(1 / 36) * (2 + 5 * ρ - 4 * ρ ^ 2)` and
`(1 / 72) * (2 + 7 * ρ + 2 * ρ ^ 2)` at `ρ = -1 / 2`. -/
theorem survExtropy_shihLouis_ne_printed :
    let hhalf : (-1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    survExtropy (shihLouis (-1 / 2) hhalf) ≠
        (1 / 36 : ℝ) * (2 + 5 * (-1 / 2 : ℝ) - 4 * (-1 / 2 : ℝ) ^ 2) ∧
      survExtropy (shihLouis (-1 / 2) hhalf) ≠
        (1 / 72 : ℝ) * (2 + 7 * (-1 / 2 : ℝ) + 2 * (-1 / 2 : ℝ) ^ 2) := by
  dsimp only
  have hhalf : (-1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [survExtropy_shihLouis_of_nonpos hhalf (by norm_num)]
  constructor <;> norm_num

/-- Refutation of Table 6's third printed Shih--Louis expression
`(1 / 72) * (4 - 22 * ρ - 5 * ρ ^ 2)` at `ρ = -1 / 2`. -/
theorem survExtropy_shihLouis_neg_third_ne_printed :
    let hhalf : (-1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    survExtropy (shihLouis (-1 / 2) hhalf) ≠
      (1 / 72 : ℝ) * (4 - 22 * (-1 / 2 : ℝ) - 5 * (-1 / 2 : ℝ) ^ 2) := by
  dsimp only
  have hhalf : (-1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [survExtropy_shihLouis_of_nonpos hhalf (by norm_num)]
  norm_num

/-- Refutation of Table 6's positive-branch Shih--Louis expression
`(1 / 36) * (2 + 5 * ρ - 4 * ρ ^ 2)` at `ρ = 1 / 2`. -/
theorem survExtropy_shihLouis_pos_ne_printed :
    let hhalf : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    survExtropy (shihLouis (1 / 2) hhalf) ≠
      (1 / 36 : ℝ) * (2 + 5 * (1 / 2 : ℝ) - 4 * (1 / 2 : ℝ) ^ 2) := by
  dsimp only
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [survExtropy_shihLouis_of_nonneg hhalf (by norm_num)]
  norm_num

end Copula


end Papers.arxiv_2311_08061

end

end
