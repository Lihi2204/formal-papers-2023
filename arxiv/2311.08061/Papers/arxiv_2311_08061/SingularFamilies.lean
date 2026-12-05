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

public import Papers.arxiv_2311_08061.Families

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Singular Copula Families, Fréchet Mixtures, and Symmetry Counterexamples

This module constructs the piecewise/singular parametric copula families and symmetry
counterexample copulas studied in Saha and Kayal (`arXiv:2311.08061v1`), including the
Marshall–Olkin, Cuadras–Augé, linear Spearman, and Shih–Louis families together with smooth
non-exchangeable and radially symmetric counterexample copulas.

## Main declarations

* `Papers.«arxiv-2311.08061».Copula.marshallOlkin`,
  `Papers.«arxiv-2311.08061».Copula.cuadrasAuge`: Marshall–Olkin and Cuadras–Augé singular
  copulas, `min` representations, `PQD`, and concordance ordering.
* `Papers.«arxiv-2311.08061».Copula.linearSpearman`,
  `Papers.«arxiv-2311.08061».Copula.shihLouis`,
  `Papers.«arxiv-2311.08061».not_isCopula_add_mul_frechetLower_neg_one`: linear Spearman and
  Shih–Louis Fréchet-mixture copulas, survival self-duality, `PQD`/`NQD`, and Table 6 sign
  refutation.
* `Papers.«arxiv-2311.08061».Copula.asymPolyCopula`,
  `Papers.«arxiv-2311.08061».Copula.radSymNonExchCopula`: smooth copulas with densities `≥ 1 / 2`
  witnessing `C.swap ≠ C` with and without `C.survival = C`.

## Source correspondence

* Table 2, Table 4, Table 6, and Table 7 in
  `paper-ss-modified.tex`: `Copula.marshallOlkin`.
* Table 3, Examples 3.1–3.2, and `\label{ex5.2}`: `Copula.cuadrasAuge`,
  `Copula.cuadrasAuge_mono`, `Copula.survival_cuadrasAuge_mono`.
* Sections 3–4 remarks (radial symmetry vs. exchangeability): `Copula.asymPolyCopula`,
  `Copula.radSymNonExchCopula`.
* Table 6, Examples 4.2–4.3, and Section 5 (`\label{eq5.1}`): `Copula.linearSpearman`,
  `Copula.shihLouis`.

## Formalization notes

* **Shih–Louis `ρ ≤ 0` branch** (Table 6): `(1 + ρ) u v + ρ max(u + v - 1, 0)` fails `IsCopula` at
  `ρ = -1` (`not_isCopula_add_mul_frechetLower_neg_one`); `Copula.shihLouis` uses
  `(1 + ρ) u v - ρ max(u + v - 1, 0)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_08061

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open ProbabilityTheory.Copula

/-! ### 1. Marshall–Olkin and Cuadras–Augé Copulas -/

private lemma rpow_one_sub_mul_rpow {x α : ℝ} (hx : 0 ≤ x) : x ^ (1 - α) * x ^ α = x := by
  rw [← Real.rpow_add' hx (by norm_num : (1 - α) + α ≠ 0), sub_add_cancel, Real.rpow_one]

private lemma marshallOlkin_min_formula {x y α β : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (1 - α) * y ^ (1 - β) * min (x ^ α) (y ^ β) =
      min (x ^ (1 - α) * y) (x * y ^ (1 - β)) := by
  rw [mul_min_of_nonneg _ _ (mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _)),
    show x ^ (1 - α) * y ^ (1 - β) * x ^ α = (x ^ (1 - α) * x ^ α) * y ^ (1 - β) by ring,
    show x ^ (1 - α) * y ^ (1 - β) * y ^ β = x ^ (1 - α) * (y ^ (1 - β) * y ^ β) by ring,
    rpow_one_sub_mul_rpow hx, rpow_one_sub_mul_rpow hy, min_comm]

private lemma mo_rect_half {A₁ A₂ B₁ B₂ s₁ s₂ t₁ t₂ : ℝ}
    (hA0 : 0 ≤ A₁) (hA : A₁ ≤ A₂) (hB0 : 0 ≤ B₁) (hB : B₁ ≤ B₂)
    (hs0 : 0 ≤ s₁) (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) (hst : s₁ ≤ t₁) :
    0 ≤ A₂ * B₂ * min s₂ t₂ - A₂ * B₁ * min s₂ t₁ - A₁ * B₂ * min s₁ t₂ +
      A₁ * B₁ * min s₁ t₁ := by
  have hA2 : 0 ≤ A₂ := hA0.trans hA
  have hB2 : 0 ≤ B₂ := hB0.trans hB
  have hAt : 0 ≤ A₂ * t₁ - A₁ * s₁ := sub_nonneg.mpr (mul_le_mul hA hst hs0 hA2)
  rw [min_eq_left hst, min_eq_left (hst.trans ht)]
  rcases le_total s₂ t₁ with hs₂t₁ | ht₁s₂
  · rw [min_eq_left hs₂t₁, min_eq_left (hs₂t₁.trans ht),
      show A₂ * B₂ * s₂ - A₂ * B₁ * s₂ - A₁ * B₂ * s₁ + A₁ * B₁ * s₁ =
        (B₂ - B₁) * (A₂ * s₂ - A₁ * s₁) by ring]
    exact mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr (mul_le_mul hA hs hs0 hA2))
  · rw [min_eq_right ht₁s₂]
    rcases le_total s₂ t₂ with hs₂t₂ | ht₂s₂
    · rw [min_eq_left hs₂t₂,
        show A₂ * B₂ * s₂ - A₂ * B₁ * t₁ - A₁ * B₂ * s₁ + A₁ * B₁ * s₁ =
          A₂ * B₂ * (s₂ - t₁) + (B₂ - B₁) * (A₂ * t₁ - A₁ * s₁) by ring]
      exact add_nonneg (mul_nonneg (mul_nonneg hA2 hB2) (sub_nonneg.mpr ht₁s₂))
        (mul_nonneg (sub_nonneg.mpr hB) hAt)
    · rw [min_eq_right ht₂s₂,
        show A₂ * B₂ * t₂ - A₂ * B₁ * t₁ - A₁ * B₂ * s₁ + A₁ * B₁ * s₁ =
          A₂ * B₂ * (t₂ - t₁) + (B₂ - B₁) * (A₂ * t₁ - A₁ * s₁) by ring]
      exact add_nonneg (mul_nonneg (mul_nonneg hA2 hB2) (sub_nonneg.mpr ht))
        (mul_nonneg (sub_nonneg.mpr hB) hAt)

private lemma marshallOlkin_rect_nonneg {A₁ A₂ B₁ B₂ s₁ s₂ t₁ t₂ : ℝ}
    (hA0 : 0 ≤ A₁) (hA : A₁ ≤ A₂) (hB0 : 0 ≤ B₁) (hB : B₁ ≤ B₂)
    (hs0 : 0 ≤ s₁) (hs : s₁ ≤ s₂) (ht0 : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    0 ≤ A₂ * B₂ * min s₂ t₂ - A₂ * B₁ * min s₂ t₁ - A₁ * B₂ * min s₁ t₂ +
      A₁ * B₁ * min s₁ t₁ := by
  rcases le_total s₁ t₁ with hst | hts
  · exact mo_rect_half hA0 hA hB0 hB hs0 hs ht hst
  · have hsym := mo_rect_half hB0 hB hA0 hA ht0 ht hs hts
    have heq : B₂ * A₂ * min t₂ s₂ - B₂ * A₁ * min t₂ s₁ - B₁ * A₂ * min t₁ s₂ +
        B₁ * A₁ * min t₁ s₁ =
        A₂ * B₂ * min s₂ t₂ - A₂ * B₁ * min s₂ t₁ - A₁ * B₂ * min s₁ t₂ +
          A₁ * B₁ * min s₁ t₁ := by
      simp only [min_comm t₂ s₂, min_comm t₂ s₁, min_comm t₁ s₂, min_comm t₁ s₁]; ring
    linarith

namespace Copula

/-- The **Marshall–Olkin bivariate copula**
`C_{α, β}(u, v) = u^{1 - α} v^{1 - β} min(u^α, v^β) = min(u^{1 - α} v, u v^{1 - β})`
for shock parameters `α, β ∈ [0, 1]`. -/
def marshallOlkin (α β : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) : Copula where
  toFun u v := (u : ℝ) ^ (1 - α) * (v : ℝ) ^ (1 - β) * min ((u : ℝ) ^ α) ((v : ℝ) ^ β)
  zero_right' u := by
    rw [marshallOlkin_min_formula (unitInterval.nonneg u) (unitInterval.nonneg 0),
      Icc.coe_zero, mul_zero]
    exact min_eq_left (mul_nonneg (unitInterval.nonneg u) (Real.rpow_nonneg le_rfl _))
  zero_left' v := by
    rw [marshallOlkin_min_formula (unitInterval.nonneg 0) (unitInterval.nonneg v),
      Icc.coe_zero, zero_mul]
    exact min_eq_right (mul_nonneg (Real.rpow_nonneg le_rfl _) (unitInterval.nonneg v))
  one_right' u := by
    rw [marshallOlkin_min_formula (unitInterval.nonneg u) (unitInterval.nonneg 1),
      Icc.coe_one, mul_one, Real.one_rpow, mul_one]
    refine min_eq_right ?_
    calc (u : ℝ) = (u : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (u : ℝ) ^ (1 - α) := Real.rpow_le_rpow_of_exponent_ge' (unitInterval.nonneg u)
          (unitInterval.le_one u) (sub_nonneg.mpr hα.2) (sub_le_self 1 hα.1)
  one_left' v := by
    rw [marshallOlkin_min_formula (unitInterval.nonneg 1) (unitInterval.nonneg v),
      Icc.coe_one, one_mul, Real.one_rpow, one_mul]
    refine min_eq_left ?_
    calc (v : ℝ) = (v : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (v : ℝ) ^ (1 - β) := Real.rpow_le_rpow_of_exponent_ge' (unitInterval.nonneg v)
          (unitInterval.le_one v) (sub_nonneg.mpr hβ.2) (sub_le_self 1 hβ.1)
  rectVol_nonneg' u₁ u₂ v₁ v₂ hu hv :=
    marshallOlkin_rect_nonneg
      (Real.rpow_nonneg (unitInterval.nonneg u₁) _)
      (Real.rpow_le_rpow (unitInterval.nonneg u₁) hu (sub_nonneg.mpr hα.2))
      (Real.rpow_nonneg (unitInterval.nonneg v₁) _)
      (Real.rpow_le_rpow (unitInterval.nonneg v₁) hv (sub_nonneg.mpr hβ.2))
      (Real.rpow_nonneg (unitInterval.nonneg u₁) _)
      (Real.rpow_le_rpow (unitInterval.nonneg u₁) hu hα.1)
      (Real.rpow_nonneg (unitInterval.nonneg v₁) _)
      (Real.rpow_le_rpow (unitInterval.nonneg v₁) hv hβ.1)

@[simp, grind =] theorem marshallOlkin_apply (α β : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (u v : unitInterval) :
    marshallOlkin α β hα hβ u v =
      (u : ℝ) ^ (1 - α) * (v : ℝ) ^ (1 - β) * min ((u : ℝ) ^ α) ((v : ℝ) ^ β) := by
  rw [← Copula.toFun_eq_coe]; rfl

/-- Piecewise-minimum representation `min(u^{1 - α} v, u v^{1 - β})` of `Copula.marshallOlkin`. -/
theorem marshallOlkin_eq_min (α β : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (u v : unitInterval) :
    marshallOlkin α β hα hβ u v = min ((u : ℝ) ^ (1 - α) * v) ((u : ℝ) * (v : ℝ) ^ (1 - β)) := by
  rw [marshallOlkin_apply]; exact marshallOlkin_min_formula (unitInterval.nonneg u)
    (unitInterval.nonneg v)

@[simp] theorem swap_marshallOlkin (α β : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (marshallOlkin α β hα hβ).swap = marshallOlkin β α hβ hα := by
  ext u v; rw [swap_apply, marshallOlkin_eq_min, marshallOlkin_eq_min, min_comm]; ring_nf

@[simp] theorem marshallOlkin_zero_zero (hα : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (hβ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    marshallOlkin 0 0 hα hβ = ProbabilityTheory.Copula.indep := by ext u v; simp

@[simp] theorem marshallOlkin_one_one (hα : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (hβ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    marshallOlkin 1 1 hα hβ = ProbabilityTheory.Copula.frechetUpper := by
  ext u v; simp

/-- Positive concordance ordering of `Copula.marshallOlkin` in `(α, β)`. -/
theorem marshallOlkin_mono {α₁ α₂ β₁ β₂ : ℝ} {hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1}
    {hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1} {hβ₁ : β₁ ∈ Set.Icc (0 : ℝ) 1} {hβ₂ : β₂ ∈ Set.Icc (0 : ℝ) 1}
    (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) :
    marshallOlkin α₁ β₁ hα₁ hβ₁ ≤ marshallOlkin α₂ β₂ hα₂ hβ₂ := fun u v ↦ by
  rw [marshallOlkin_eq_min, marshallOlkin_eq_min]
  have hu : (u : ℝ) ^ (1 - α₁) ≤ (u : ℝ) ^ (1 - α₂) :=
    Real.rpow_le_rpow_of_exponent_ge' (unitInterval.nonneg u) (unitInterval.le_one u)
      (sub_nonneg.mpr hα₂.2) (sub_le_sub_left hα 1)
  have hv : (v : ℝ) ^ (1 - β₁) ≤ (v : ℝ) ^ (1 - β₂) :=
    Real.rpow_le_rpow_of_exponent_ge' (unitInterval.nonneg v) (unitInterval.le_one v)
      (sub_nonneg.mpr hβ₂.2) (sub_le_sub_left hβ 1)
  exact min_le_min (mul_le_mul_of_nonneg_right hu (unitInterval.nonneg v))
    (mul_le_mul_of_nonneg_left hv (unitInterval.nonneg u))

/-- Every Marshall–Olkin copula dominates `indep` (`PQD`). -/
theorem indep_le_marshallOlkin (α β : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.Copula.indep ≤ marshallOlkin α β hα hβ := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  rw [← marshallOlkin_zero_zero h0_mem h0_mem]; exact marshallOlkin_mono hα.1 hβ.1

/-- The **Cuadras–Augé copula** `C_α(u, v) = (min u v)^α (u v)^{1 - α}` for `α ∈ [0, 1]`,
defined as `Copula.marshallOlkin α α hα hα`. -/
def cuadrasAuge (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) : Copula := marshallOlkin α α hα hα

theorem cuadrasAuge_def (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    cuadrasAuge α hα = marshallOlkin α α hα hα := (rfl)

@[simp, grind =] theorem cuadrasAuge_apply (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (u v : unitInterval) :
    cuadrasAuge α hα u v =
      (u : ℝ) ^ (1 - α) * (v : ℝ) ^ (1 - α) * min ((u : ℝ) ^ α) ((v : ℝ) ^ α) := by
  rw [cuadrasAuge_def, marshallOlkin_apply]

/-- Piecewise-minimum representation `min(u^{1 - α} v, u v^{1 - α})` of `Copula.cuadrasAuge`. -/
theorem cuadrasAuge_eq_min (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (u v : unitInterval) :
    cuadrasAuge α hα u v = min ((u : ℝ) ^ (1 - α) * v) ((u : ℝ) * (v : ℝ) ^ (1 - α)) := by
  rw [cuadrasAuge_def]; exact marshallOlkin_eq_min α α hα hα u v

/-- Geometric-mean representation `(min u v)^α (u v)^{1 - α}` of `Copula.cuadrasAuge`. -/
theorem cuadrasAuge_eq_min_rpow (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (u v : unitInterval) :
    cuadrasAuge α hα u v = min (u : ℝ) v ^ α * ((u : ℝ) * v) ^ (1 - α) := by
  rw [cuadrasAuge_apply, Real.mul_rpow (unitInterval.nonneg u) (unitInterval.nonneg v), mul_comm]
  congr 1
  rcases le_total (u : ℝ) v with huv | hvu
  · rw [min_eq_left huv, min_eq_left (Real.rpow_le_rpow (unitInterval.nonneg u) huv hα.1)]
  · rw [min_eq_right hvu, min_eq_right (Real.rpow_le_rpow (unitInterval.nonneg v) hvu hα.1)]

/-- Evaluation of `Copula.cuadrasAuge` on the upper triangle `u ≤ v`: `u v^{1 - α}`. -/
theorem cuadrasAuge_of_le (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) {u v : unitInterval}
    (huv : u ≤ v) : cuadrasAuge α hα u v = (u : ℝ) * (v : ℝ) ^ (1 - α) := by
  rw [cuadrasAuge_apply, min_eq_left (Real.rpow_le_rpow (unitInterval.nonneg u) huv hα.1),
    show (u : ℝ) ^ (1 - α) * (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α =
      ((u : ℝ) ^ (1 - α) * (u : ℝ) ^ α) * (v : ℝ) ^ (1 - α) by ring,
    rpow_one_sub_mul_rpow (unitInterval.nonneg u)]

/-- Evaluation of `Copula.cuadrasAuge` on the lower triangle `v ≤ u`: `u^{1 - α} v`. -/
theorem cuadrasAuge_of_ge (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) {u v : unitInterval}
    (hvu : v ≤ u) : cuadrasAuge α hα u v = (u : ℝ) ^ (1 - α) * v := by
  rw [cuadrasAuge_apply, min_eq_right (Real.rpow_le_rpow (unitInterval.nonneg v) hvu hα.1),
    show (u : ℝ) ^ (1 - α) * (v : ℝ) ^ (1 - α) * (v : ℝ) ^ α =
      (u : ℝ) ^ (1 - α) * ((v : ℝ) ^ (1 - α) * (v : ℝ) ^ α) by ring,
    rpow_one_sub_mul_rpow (unitInterval.nonneg v)]

@[simp] theorem swap_cuadrasAuge (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (cuadrasAuge α hα).swap = cuadrasAuge α hα := swap_marshallOlkin α α hα hα

@[simp] theorem cuadrasAuge_zero (h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    cuadrasAuge 0 h0 = ProbabilityTheory.Copula.indep := marshallOlkin_zero_zero h0 h0

@[simp] theorem cuadrasAuge_one (h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    cuadrasAuge 1 h1 = ProbabilityTheory.Copula.frechetUpper := marshallOlkin_one_one h1 h1

/-- Every Cuadras–Augé copula dominates `indep` (`PQD`). -/
theorem indep_le_cuadrasAuge (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.Copula.indep ≤ cuadrasAuge α hα :=
  indep_le_marshallOlkin α α hα hα

/-- Positive concordance ordering of `Copula.cuadrasAuge` in `α ∈ [0, 1]`. -/
theorem cuadrasAuge_mono {α₁ α₂ : ℝ} {h₁ : α₁ ∈ Set.Icc (0 : ℝ) 1}
    {h₂ : α₂ ∈ Set.Icc (0 : ℝ) 1} (h12 : α₁ ≤ α₂) :
    cuadrasAuge α₁ h₁ ≤ cuadrasAuge α₂ h₂ := marshallOlkin_mono h12 h12

/-- Positive concordance ordering of the Cuadras–Augé survival copula family (`\label{ex5.2}`). -/
theorem survival_cuadrasAuge_mono {α₁ α₂ : ℝ} {h₁ : α₁ ∈ Set.Icc (0 : ℝ) 1}
    {h₂ : α₂ ∈ Set.Icc (0 : ℝ) 1} (h12 : α₁ ≤ α₂) :
    (cuadrasAuge α₁ h₁).survival ≤ (cuadrasAuge α₂ h₂).survival := by
  simpa only [survivalOrderIso_apply] using
    survivalOrderIso.monotone (cuadrasAuge_mono (h₁ := h₁) (h₂ := h₂) h12)

end Copula

/-! ### 2. Linear Spearman and Shih–Louis Copulas -/

namespace Copula

/-- The **linear Spearman copula** `C_α(u, v) = (1 - α) u v + α min(u, v)` for `α ∈ [0, 1]`,
constructed as `mix ⟨α, hα⟩ indep frechetUpper`. -/
def linearSpearman (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) : Copula :=
  ProbabilityTheory.Copula.mix ⟨α, hα⟩ ProbabilityTheory.Copula.indep
    ProbabilityTheory.Copula.frechetUpper

theorem linearSpearman_def (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    linearSpearman α hα =
      ProbabilityTheory.Copula.mix ⟨α, hα⟩ ProbabilityTheory.Copula.indep
        ProbabilityTheory.Copula.frechetUpper := (rfl)

@[simp, grind =] theorem linearSpearman_apply (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (u v : unitInterval) :
    linearSpearman α hα u v = (1 - α) * ((u : ℝ) * v) + α * min (u : ℝ) v := by
  rw [linearSpearman_def, mix_apply, indep_apply, frechetUpper_apply]

@[simp] theorem swap_linearSpearman (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (linearSpearman α hα).swap = linearSpearman α hα := by
  rw [linearSpearman_def, swap_mix, swap_indep, swap_frechetUpper]

/-- Radial symmetry (`survival = self`) of `Copula.linearSpearman`. -/
@[simp] theorem survival_linearSpearman (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (linearSpearman α hα).survival = linearSpearman α hα := by
  rw [linearSpearman_def, survival_mix, survival_indep, survival_frechetUpper]

@[simp] theorem linearSpearman_zero (h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    linearSpearman 0 h0 = ProbabilityTheory.Copula.indep := by ext u v; simp

@[simp] theorem linearSpearman_one (h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    linearSpearman 1 h1 = ProbabilityTheory.Copula.frechetUpper := by ext u v; simp

/-- Positive concordance ordering of `Copula.linearSpearman` in `α ∈ [0, 1]`. -/
theorem linearSpearman_mono {α₁ α₂ : ℝ} {h₁ : α₁ ∈ Set.Icc (0 : ℝ) 1}
    {h₂ : α₂ ∈ Set.Icc (0 : ℝ) 1} (h12 : α₁ ≤ α₂) :
    linearSpearman α₁ h₁ ≤ linearSpearman α₂ h₂ := fun u v ↦ by
  have hle : (u : ℝ) * v ≤ min (u : ℝ) v := by
    simpa only [indep_apply] using ProbabilityTheory.Copula.indep.le_frechetUpper u v
  have hdiff : linearSpearman α₂ h₂ u v - linearSpearman α₁ h₁ u v =
      (α₂ - α₁) * (min (u : ℝ) v - (u : ℝ) * v) := by simp only [linearSpearman_apply]; ring
  linarith [mul_nonneg (sub_nonneg.mpr h12) (sub_nonneg.mpr hle)]

/-- Every linear Spearman copula dominates `indep` (`PQD`). -/
theorem indep_le_linearSpearman (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.Copula.indep ≤ linearSpearman α hα := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  rw [← linearSpearman_zero h0_mem]; exact linearSpearman_mono hα.1

/-- **Shih–Louis two-branch Fréchet mixture copula** for `ρ ∈ [-1, 1]`:
`(1 - ρ) u v + ρ min(u, v)` for `0 ≤ ρ` and `(1 + ρ) u v - ρ max(u + v - 1, 0)` for `ρ ≤ 0`. -/
def shihLouis (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) : Copula :=
  if h : 0 ≤ ρ then
    ProbabilityTheory.Copula.mix ⟨ρ, h, hρ.2⟩ ProbabilityTheory.Copula.indep
      ProbabilityTheory.Copula.frechetUpper
  else
    ProbabilityTheory.Copula.mix ⟨-ρ, by linarith, by linarith [hρ.1]⟩
      ProbabilityTheory.Copula.indep ProbabilityTheory.Copula.frechetLower

theorem shihLouis_def (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    shihLouis ρ hρ =
      if h : 0 ≤ ρ then
        ProbabilityTheory.Copula.mix ⟨ρ, h, hρ.2⟩ ProbabilityTheory.Copula.indep
          ProbabilityTheory.Copula.frechetUpper
      else
        ProbabilityTheory.Copula.mix ⟨-ρ, by linarith, by linarith [hρ.1]⟩
          ProbabilityTheory.Copula.indep ProbabilityTheory.Copula.frechetLower := (rfl)

/-- For `0 ≤ ρ`, `Copula.shihLouis` coincides with `Copula.linearSpearman`. -/
theorem shihLouis_of_nonneg {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (h0 : 0 ≤ ρ) :
    shihLouis ρ hρ = linearSpearman ρ (Set.mem_Icc.mpr ⟨h0, (Set.mem_Icc.mp hρ).2⟩) := by
  simp only [shihLouis_def, h0, ↓reduceDIte, linearSpearman_def]

/-- Pointwise evaluation of `Copula.shihLouis` for `0 ≤ ρ`. -/
theorem shihLouis_apply_of_nonneg {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (h0 : 0 ≤ ρ)
    (u v : unitInterval) :
    shihLouis ρ hρ u v = (1 - ρ) * ((u : ℝ) * v) + ρ * min (u : ℝ) v := by
  rw [shihLouis_of_nonneg hρ h0, linearSpearman_apply]

/-- Pointwise evaluation of `Copula.shihLouis` for `ρ ≤ 0`:
`(1 + ρ) u v - ρ max(u + v - 1, 0)`. -/
theorem shihLouis_apply_of_nonpos {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (h0 : ρ ≤ 0)
    (u v : unitInterval) :
    shihLouis ρ hρ u v = (1 + ρ) * ((u : ℝ) * v) - ρ * max ((u : ℝ) + v - 1) 0 := by
  rcases eq_or_lt_of_le h0 with rfl | hneg
  · simp [shihLouis_def]
  · simp only [shihLouis_def, not_le.mpr hneg, ↓reduceDIte, mix_apply, indep_apply,
      frechetLower_apply]; ring

@[simp] theorem swap_shihLouis (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (shihLouis ρ hρ).swap = shihLouis ρ hρ := by
  rw [shihLouis_def]; split_ifs <;> simp [swap_mix]

/-- Radial symmetry (`survival = self`) of `Copula.shihLouis` across all `ρ ∈ [-1, 1]`. -/
@[simp] theorem survival_shihLouis (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (shihLouis ρ hρ).survival = shihLouis ρ hρ := by
  rw [shihLouis_def]; split_ifs <;> simp [survival_mix]

@[simp] theorem shihLouis_zero (h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) :
    shihLouis 0 h0 = ProbabilityTheory.Copula.indep := by
  ext u v; simp [shihLouis_def]

@[simp] theorem shihLouis_one (h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) :
    shihLouis 1 h1 = ProbabilityTheory.Copula.frechetUpper := by ext u v; simp [shihLouis_def]

@[simp] theorem shihLouis_neg_one (hm1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) :
    shihLouis (-1) hm1 = ProbabilityTheory.Copula.frechetLower := by
  ext u v; rw [shihLouis_apply_of_nonpos hm1 (by norm_num), frechetLower_apply]; ring_nf

/-- Positive concordance ordering of `Copula.shihLouis` across the full interval `[-1, 1]`. -/
theorem shihLouis_mono {ρ₁ ρ₂ : ℝ} {h₁ : ρ₁ ∈ Set.Icc (-1 : ℝ) 1}
    {h₂ : ρ₂ ∈ Set.Icc (-1 : ℝ) 1} (h12 : ρ₁ ≤ ρ₂) :
    shihLouis ρ₁ h₁ ≤ shihLouis ρ₂ h₂ := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hmono_neg : ∀ {a b : ℝ} {ha : a ∈ Set.Icc (-1 : ℝ) 1} {hb : b ∈ Set.Icc (-1 : ℝ) 1},
      a ≤ b → b ≤ 0 → shihLouis a ha ≤ shihLouis b hb := fun {a b ha hb} hab hb0 u v ↦ by
    rw [shihLouis_apply_of_nonpos ha (hab.trans hb0), shihLouis_apply_of_nonpos hb hb0]
    have hfl : max ((u : ℝ) + v - 1) 0 ≤ (u : ℝ) * v := by
      simpa only [indep_apply] using ProbabilityTheory.Copula.indep.frechetLower_le u v
    nlinarith
  rcases le_total 0 ρ₁ with hρ₁ | hρ₁
  · rw [shihLouis_of_nonneg h₁ hρ₁, shihLouis_of_nonneg h₂ (hρ₁.trans h12)]
    exact linearSpearman_mono h12
  · rcases le_total ρ₂ 0 with hρ₂ | hρ₂
    · exact hmono_neg h12 hρ₂
    · exact (hmono_neg (hb := h0_mem) hρ₁ le_rfl).trans
        (by rw [shihLouis_zero h0_mem, shihLouis_of_nonneg h₂ hρ₂]
            exact indep_le_linearSpearman ρ₂ _)

/-- For `0 ≤ ρ`, `Copula.shihLouis ρ hρ` dominates `indep` (`PQD`). -/
theorem indep_le_shihLouis {ρ : ℝ} {hρ : ρ ∈ Set.Icc (-1 : ℝ) 1} (h0 : 0 ≤ ρ) :
    ProbabilityTheory.Copula.indep ≤ shihLouis ρ hρ := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  rw [← shihLouis_zero h0_mem]; exact shihLouis_mono h0

/-- For `ρ ≤ 0`, `Copula.shihLouis ρ hρ` is dominated by `indep` (`NQD`). -/
theorem shihLouis_le_indep {ρ : ℝ} {hρ : ρ ∈ Set.Icc (-1 : ℝ) 1} (h0 : ρ ≤ 0) :
    shihLouis ρ hρ ≤ ProbabilityTheory.Copula.indep := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  rw [← shihLouis_zero h0_mem]; exact shihLouis_mono h0

end Copula

/-- Disproof of `IsCopula` for the Table 6 expression `(1 + ρ) u v + ρ max(u + v - 1, 0)` at
`ρ = -1`: at `(1, 1)` it evaluates to `-1` rather than `1`. -/
theorem not_isCopula_add_mul_frechetLower_neg_one :
    ¬ IsCopula (fun u v : unitInterval ↦
      (1 + (-1 : ℝ)) * ((u : ℝ) * v) + (-1 : ℝ) * max ((u : ℝ) + v - 1) 0) := by
  intro hC
  have h1 := (isCopula_iff.mp hC).2.2.1 1
  simp only [Icc.coe_one] at h1; norm_num at h1

/-! ### 3. Smooth Non-Exchangeable and Radially Symmetric Counterexample Copulas -/

/-- Underlying polynomial function of `Copula.asymPolyCopula`:
`u v (1 + (1 / 2) (1 - u)² (1 - v))`. -/
def asymPolyFun (u v : unitInterval) : ℝ :=
  (u : ℝ) * v * (1 + (1 / 2) * (1 - (u : ℝ)) ^ 2 * (1 - v))

theorem asymPolyFun_def :
    asymPolyFun = fun u v : unitInterval ↦
      (u : ℝ) * v * (1 + (1 / 2) * (1 - (u : ℝ)) ^ 2 * (1 - v)) := (rfl)

@[simp, grind =] theorem asymPolyFun_apply (u v : unitInterval) :
    asymPolyFun u v = (u : ℝ) * v * (1 + (1 / 2) * (1 - (u : ℝ)) ^ 2 * (1 - v)) := (rfl)

/-- Continuous strictly positive planar density of `asymPolyFun`:
`c(x, y) = 1 + (1 / 2) (1 - x)(1 - 3x)(1 - 2y)`. -/
def asymPolyDensity (z : ℝ × ℝ) : ℝ :=
  1 + (1 / 2) * ((1 - z.1) * (1 - 3 * z.1)) * (1 - 2 * z.2)

theorem asymPolyDensity_def :
    asymPolyDensity = fun z : ℝ × ℝ ↦
      1 + (1 / 2) * ((1 - z.1) * (1 - 3 * z.1)) * (1 - 2 * z.2) := (rfl)

@[simp, grind =] theorem asymPolyDensity_apply (z : ℝ × ℝ) :
    asymPolyDensity z = 1 + (1 / 2) * ((1 - z.1) * (1 - 3 * z.1)) * (1 - 2 * z.2) := (rfl)

/-- Continuity of `asymPolyDensity` on `ℝ × ℝ`. -/
@[fun_prop] theorem continuous_asymPolyDensity : Continuous asymPolyDensity := by
  rw [asymPolyDensity_def]; fun_prop

/-- Uniform positive lower bound `1 / 2 ≤ asymPolyDensity z` on `[0, 1] × [0, 1]`. -/
theorem half_le_asymPolyDensity {z : ℝ × ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    1 / 2 ≤ asymPolyDensity z := by
  have habs_q : |(1 - z.1) * (1 - 3 * z.1)| ≤ 1 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (z.1 - 2 / 3)], by nlinarith [hz.1.1, hz.1.2]⟩
  have habs_y : |1 - 2 * z.2| ≤ 1 := abs_le.mpr ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩
  have habs_prod : |((1 - z.1) * (1 - 3 * z.1)) * (1 - 2 * z.2)| ≤ 1 := by
    rw [abs_mul]; simpa only [one_mul] using mul_le_mul habs_q habs_y (abs_nonneg _) zero_le_one
  rw [asymPolyDensity_apply]; linarith [(abs_le.mp habs_prod).1]

private lemma integral_cubic (c₀ c₁ c₂ c₃ b : ℝ) :
    (∫ t in (0 : ℝ)..b, (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3)) =
      c₀ * b + c₁ / 2 * b ^ 2 + c₂ / 3 * b ^ 3 + c₃ / 4 * b ^ 4 := by
  have h₀ : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume 0 b := intervalIntegrable_const
  have hid : IntervalIntegrable (fun t : ℝ ↦ c₁ * t) volume 0 b :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₁ * t).intervalIntegrable 0 b
  have h₁ : IntervalIntegrable (fun t : ℝ ↦ c₀ + c₁ * t) volume 0 b := h₀.add hid
  have h₂ : IntervalIntegrable (fun t : ℝ ↦ c₂ * t ^ 2) volume 0 b :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₂ * t ^ 2).intervalIntegrable 0 b
  have h₃ : IntervalIntegrable (fun t : ℝ ↦ c₃ * t ^ 3) volume 0 b :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₃ * t ^ 3).intervalIntegrable 0 b
  rw [intervalIntegral.integral_add (h₁.add h₂) h₃, intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_add h₀ hid, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow]
  simp only [smul_eq_mul]; ring

/-- Double-integral representation of `asymPolyFun` via `asymPolyDensity`. -/
theorem asymPolyFun_eq_integral_density (u v : unitInterval) :
    asymPolyFun u v = ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, asymPolyDensity (x, y) := by
  let a₁ : ℝ := (v : ℝ) - (v : ℝ) ^ 2
  have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..v, asymPolyDensity (x, y)) =
      ((v : ℝ) + (1 / 2) * a₁) + (-2 * a₁) * x + ((3 / 2) * a₁) * x ^ 2 + 0 * x ^ 3 := fun x ↦ by
    have hfun : (fun y : ℝ ↦ asymPolyDensity (x, y)) = fun y ↦
        (1 + (1 / 2) * ((1 - x) * (1 - 3 * x))) +
          (-((1 - x) * (1 - 3 * x))) * y + 0 * y ^ 2 + 0 * y ^ 3 := by
      ext y; simp only [asymPolyDensity_apply]; ring
    rw [hfun, integral_cubic]; dsimp only [a₁]; ring
  simp_rw [hinner, integral_cubic, a₁, asymPolyFun_apply]; ring

/-- `asymPolyFun` satisfies `IsCopula`. -/
theorem isCopula_asymPolyFun : IsCopula asymPolyFun :=
  isCopula_of_hasDensity (fun _ ↦ by simp) (fun _ ↦ by simp) continuous_asymPolyDensity
    (fun _ hz ↦ by linarith [half_le_asymPolyDensity hz]) asymPolyFun_eq_integral_density

/-- Underlying polynomial function of `Copula.radSymNonExchCopula`:
`u v + u (1 - u) v (1 - v) (v (1 - v) - u (1 - u))`. -/
def radSymNonExchFun (u v : unitInterval) : ℝ :=
  (u : ℝ) * v + (u : ℝ) * (1 - u) * v * (1 - v) * ((v : ℝ) * (1 - v) - (u : ℝ) * (1 - u))

theorem radSymNonExchFun_def :
    radSymNonExchFun = fun u v : unitInterval ↦
      (u : ℝ) * v +
        (u : ℝ) * (1 - u) * v * (1 - v) * ((v : ℝ) * (1 - v) - (u : ℝ) * (1 - u)) := (rfl)

@[simp, grind =] theorem radSymNonExchFun_apply (u v : unitInterval) :
    radSymNonExchFun u v =
      (u : ℝ) * v +
        (u : ℝ) * (1 - u) * v * (1 - v) * ((v : ℝ) * (1 - v) - (u : ℝ) * (1 - u)) := (rfl)

/-- Continuous strictly positive planar density of `radSymNonExchFun`:
`c(x, y) = 1 + 2 (1 - 2x)(1 - 2y)(y(1 - y) - x(1 - x))`. -/
def radSymNonExchDensity (z : ℝ × ℝ) : ℝ :=
  1 + 2 * (1 - 2 * z.1) * (1 - 2 * z.2) * (z.2 * (1 - z.2) - z.1 * (1 - z.1))

theorem radSymNonExchDensity_def :
    radSymNonExchDensity = fun z : ℝ × ℝ ↦
      1 + 2 * (1 - 2 * z.1) * (1 - 2 * z.2) * (z.2 * (1 - z.2) - z.1 * (1 - z.1)) := (rfl)

@[simp, grind =] theorem radSymNonExchDensity_apply (z : ℝ × ℝ) :
    radSymNonExchDensity z =
      1 + 2 * (1 - 2 * z.1) * (1 - 2 * z.2) * (z.2 * (1 - z.2) - z.1 * (1 - z.1)) := (rfl)

/-- Continuity of `radSymNonExchDensity` on `ℝ × ℝ`. -/
@[fun_prop] theorem continuous_radSymNonExchDensity : Continuous radSymNonExchDensity := by
  rw [radSymNonExchDensity_def]; fun_prop

/-- Uniform positive lower bound `1 / 2 ≤ radSymNonExchDensity z` on `[0, 1] × [0, 1]`. -/
theorem half_le_radSymNonExchDensity {z : ℝ × ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    1 / 2 ≤ radSymNonExchDensity z := by
  let X : ℝ := 1 - 2 * z.1
  let Y : ℝ := 1 - 2 * z.2
  have hX_abs : |X| ≤ 1 :=
    abs_le.mpr ⟨by dsimp [X]; linarith [hz.1.2], by dsimp [X]; linarith [hz.1.1]⟩
  have hY_abs : |Y| ≤ 1 :=
    abs_le.mpr ⟨by dsimp [Y]; linarith [hz.2.2], by dsimp [Y]; linarith [hz.2.1]⟩
  have hX2 : X ^ 2 ≤ 1 := by dsimp [X]; nlinarith [hz.1.1, hz.1.2]
  have hY2 : Y ^ 2 ≤ 1 := by dsimp [Y]; nlinarith [hz.2.1, hz.2.2]
  have hdiff_abs : |X ^ 2 - Y ^ 2| ≤ 1 :=
    abs_le.mpr ⟨by linarith [sq_nonneg X, hY2], by linarith [sq_nonneg Y, hX2]⟩
  have hprod_abs : |X * Y * (X ^ 2 - Y ^ 2)| ≤ 1 := by
    rw [abs_mul, abs_mul]
    have hXY : |X| * |Y| ≤ 1 := by
      simpa only [one_mul] using mul_le_mul hX_abs hY_abs (abs_nonneg _) zero_le_one
    simpa only [one_mul] using mul_le_mul hXY hdiff_abs (abs_nonneg _) zero_le_one
  have hid : radSymNonExchDensity z = 1 + (1 / 2) * (X * Y * (X ^ 2 - Y ^ 2)) := by
    simp only [radSymNonExchDensity_apply, X, Y]; ring
  rw [hid]; linarith [(abs_le.mp hprod_abs).1]

/-- Double-integral representation of `radSymNonExchFun` via `radSymNonExchDensity`. -/
theorem radSymNonExchFun_eq_integral_density (u v : unitInterval) :
    radSymNonExchFun u v =
      ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, radSymNonExchDensity (x, y) := by
  let b₁ : ℝ := (v : ℝ) * (1 - (v : ℝ))
  let b₂ : ℝ := (v : ℝ) ^ 2 * (1 - (v : ℝ)) ^ 2
  have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..v, radSymNonExchDensity (x, y)) =
      ((v : ℝ) + b₂) + (-2 * b₂ - 2 * b₁) * x + (6 * b₁) * x ^ 2 + (-4 * b₁) * x ^ 3 := fun x ↦ by
    have hfun : (fun y : ℝ ↦ radSymNonExchDensity (x, y)) = fun y ↦
        (1 - 2 * (1 - 2 * x) * x * (1 - x)) +
          (2 * (1 - 2 * x) + 4 * (1 - 2 * x) * x * (1 - x)) * y +
          (-6 * (1 - 2 * x)) * y ^ 2 + (4 * (1 - 2 * x)) * y ^ 3 := by
      ext y; simp only [radSymNonExchDensity_apply]; ring
    rw [hfun, integral_cubic]; dsimp only [b₁, b₂]; ring
  simp_rw [hinner, integral_cubic, b₁, b₂, radSymNonExchFun_apply]; ring

/-- `radSymNonExchFun` satisfies `IsCopula`. -/
theorem isCopula_radSymNonExchFun : IsCopula radSymNonExchFun :=
  isCopula_of_hasDensity (fun _ ↦ by simp) (fun _ ↦ by simp) continuous_radSymNonExchDensity
    (fun _ hz ↦ by linarith [half_le_radSymNonExchDensity hz]) radSymNonExchFun_eq_integral_density

namespace Copula

/-- Smooth non-exchangeable polynomial copula
`C(u, v) = u v (1 + (1 / 2)(1 - u)² (1 - v))` with continuous density bounded below by `1 / 2`. -/
def asymPolyCopula : Copula := ofIsCopula asymPolyFun isCopula_asymPolyFun

theorem asymPolyCopula_def : asymPolyCopula = ofIsCopula asymPolyFun isCopula_asymPolyFun := (rfl)

@[simp, grind =] theorem asymPolyCopula_apply (u v : unitInterval) :
    asymPolyCopula u v = (u : ℝ) * v * (1 + (1 / 2) * (1 - (u : ℝ)) ^ 2 * (1 - v)) := by
  rw [asymPolyCopula_def, ofIsCopula_apply, asymPolyFun_apply]

/-- Double-integral density representation of `Copula.asymPolyCopula`. -/
theorem asymPolyCopula_eq_integral_density (u v : unitInterval) :
    asymPolyCopula u v = ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, asymPolyDensity (x, y) := by
  rw [asymPolyCopula_def, ofIsCopula_apply]; exact asymPolyFun_eq_integral_density u v

/-- `Copula.asymPolyCopula` is not exchangeable (`asymPolyCopula.swap ≠ asymPolyCopula`). -/
theorem swap_asymPolyCopula_ne_self : asymPolyCopula.swap ≠ asymPolyCopula := by
  intro h
  let u : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let v : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hval := congrArg (fun C : Copula ↦ C u v) h
  simp only [swap_apply, asymPolyCopula_apply, u, v] at hval; norm_num at hval

/-- `Copula.asymPolyCopula` is not radially symmetric
(`asymPolyCopula.survival ≠ asymPolyCopula`). -/
theorem survival_asymPolyCopula_ne_self : asymPolyCopula.survival ≠ asymPolyCopula := by
  intro h
  let u : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let v : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hval := congrArg (fun C : Copula ↦ C u v) h
  simp only [survival_apply, asymPolyCopula_apply, unitInterval.coe_symm_eq, u, v] at hval
  norm_num at hval

/-- Smooth radially symmetric yet non-exchangeable polynomial copula
`C(u, v) = u v + u (1 - u) v (1 - v) (v (1 - v) - u (1 - u))` with continuous density `≥ 1 / 2`.
-/
def radSymNonExchCopula : Copula := ofIsCopula radSymNonExchFun isCopula_radSymNonExchFun

theorem radSymNonExchCopula_def :
    radSymNonExchCopula = ofIsCopula radSymNonExchFun isCopula_radSymNonExchFun := (rfl)

@[simp, grind =] theorem radSymNonExchCopula_apply (u v : unitInterval) :
    radSymNonExchCopula u v =
      (u : ℝ) * v +
        (u : ℝ) * (1 - u) * v * (1 - v) * ((v : ℝ) * (1 - v) - (u : ℝ) * (1 - u)) := by
  rw [radSymNonExchCopula_def, ofIsCopula_apply, radSymNonExchFun_apply]

/-- Double-integral density representation of `Copula.radSymNonExchCopula`. -/
theorem radSymNonExchCopula_eq_integral_density (u v : unitInterval) :
    radSymNonExchCopula u v =
      ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, radSymNonExchDensity (x, y) := by
  rw [radSymNonExchCopula_def, ofIsCopula_apply]; exact radSymNonExchFun_eq_integral_density u v

/-- `Copula.radSymNonExchCopula` is radially symmetric
(`radSymNonExchCopula.survival = radSymNonExchCopula`). -/
@[simp] theorem survival_radSymNonExchCopula :
    radSymNonExchCopula.survival = radSymNonExchCopula := by
  ext u v; simp only [survival_apply, radSymNonExchCopula_apply, unitInterval.coe_symm_eq]; ring

/-- `Copula.radSymNonExchCopula` is not exchangeable
(`radSymNonExchCopula.swap ≠ radSymNonExchCopula`). -/
theorem swap_radSymNonExchCopula_ne_self : radSymNonExchCopula.swap ≠ radSymNonExchCopula := by
  intro h
  let u : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let v : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hval := congrArg (fun C : Copula ↦ C u v) h
  simp only [swap_apply, radSymNonExchCopula_apply, u, v] at hval; norm_num at hval

end Copula

end Papers.arxiv_2311_08061

end

end
