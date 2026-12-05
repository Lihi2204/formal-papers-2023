module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Magueresse and Santiago Badia, "Adaptive quadratures for nonlinear approximation of
low-dimensional PDEs using smooth neural networks", arXiv:2303.11617,
https://arxiv.org/abs/2303.11617. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2303_11617.Regularisation
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Asymptotic Activation Function Classes and Slant-Asymptote Integrability

Formalization of Section 4.1 (`\mathcal{A}^\alpha`, `\mathcal{A}`, Lemma 1
`\label{lem:integrability}`), Section 4.4 membership proofs (`reluSmoothSqrt` in `\mathcal{A}^1`,
`Real.tanh` in `\mathcal{A}^\alpha`), and Definition 1 counterexamples from Alexandre Magueresse
and Santiago Badia, *Adaptive quadratures for nonlinear approximation of low-dimensional PDEs using
smooth neural networks* (`arXiv:2303.11617`).

## Main declarations

- Spaces: `InAsymptoticClass`, `inAsymptoticClass_def`, `InAsymptoticUnion`,
  `inAsymptoticUnion_iff`, `InAsymptoticClass.mono`, `InAsymptoticClass.comp_neg`,
  `measurable_secondDeriv`, `intervalIntegrable_secondDeriv`, `integrableOn_Ioi_secondDeriv`,
  `integrableOn_Iic_secondDeriv`, `integrable_secondDeriv`.
- Lemma 1: `slantSlopePos`, `slantSlopeNeg`, `slantInterceptPos`,
  `slantInterceptNeg`, `slantAsymptotePos`, `slantAsymptoteNeg`, `slantAsymptotePos_unique`,
  `slantAsymptoteNeg_unique`, `tendsto_deriv_sub_slantSlopePos`, `tendsto_deriv_sub_slantSlopeNeg`,
  `exists_deriv_sub_slantSlopePos_bound`, `exists_deriv_sub_slantSlopeNeg_bound`,
  `tendsto_sub_slantAsymptotePos`, `tendsto_sub_slantAsymptoteNeg`,
  `exists_sub_slantAsymptotePos_bound`, `exists_sub_slantAsymptoteNeg_bound`,
  `memLp_sub_slantAsymptotePos`, `memLp_sub_slantAsymptoteNeg`, `memLp_deriv_sub_slantSlopePos`,
  `memLp_deriv_sub_slantSlopeNeg`, `memLp_secondDeriv`, `memLp_secondDeriv_top`.
- Examples & counterexamples: `secondDeriv_reluSmoothSqrt`, `inAsymptoticClass_reluSmoothSqrt`,
  `slantAsymptotePos_reluSmoothSqrt`, `slantAsymptoteNeg_reluSmoothSqrt`, `secondDeriv_tanh`,
  `inAsymptoticClass_tanh`, `slantAsymptotePos_tanh`, `slantAsymptoteNeg_tanh`, `oscillatingExpSin`,
  `inAsymptoticClass_oscillatingExpSin`, `infinite_frontier_secondDeriv_zeros_oscillatingExpSin`,
  `inAsymptoticClass_zero`, `frontier_secondDeriv_zeros_zero`.

## Source correspondence

- `src/4.cpwlisation.tex`: lines 5–27,
  Definition 1 (lines 34–36), and Section 4.4 (lines 95–99).
- `src/9.proofs.tex`: lines 1–13.

## Formalization Notes

- **Definition 1 (`4.cpwlisation.tex`, lines 34–36)**: (1) analyticity only near zeros of `ρ''`
  allows `oscillatingExpSin ∈ \mathcal{A}^\alpha` for all `α > 0` while
  `frontier {x : ℝ | ρ'' x = 0}` is infinite; (2) constant activations such as `fun _ ↦ 0` lie in
  `\mathcal{A}^\alpha` with `ρ'' = 0` everywhere, giving `κ = 0` rather than `1 ≤ κ(ρ)`.
-/

@[expose] public section

namespace Papers.arxiv_2303_11617

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Section 4.1: Functional Spaces `\mathcal{A}^\alpha` and `\mathcal{A}` -/

section FunctionalSpaces

/-- The functional space `\mathcal{A}^\alpha` of twice-differentiable activation functions
`ρ : ℝ → ℝ` whose second derivative `ρ''` and weighted second derivative
`x ↦ |x|^(2+α) * |ρ''(x)|` are globally bounded on `ℝ`, and which are real-analytic at every
zero of `ρ''`. -/
structure InAsymptoticClass (α : ℝ) (ρ : ℝ → ℝ) : Prop where
  /-- `ρ` is differentiable everywhere on `ℝ`. -/
  diff_one : Differentiable ℝ ρ
  /-- `deriv ρ` is differentiable everywhere on `ℝ`. -/
  diff_two : Differentiable ℝ (deriv ρ)
  /-- `deriv (deriv ρ)` is globally bounded on `ℝ`. -/
  bdd_secondDeriv : BddAbove (Set.range fun x ↦ |deriv (deriv ρ) x|)
  /-- `x ↦ |x| ^ (2 + α) * |deriv (deriv ρ) x|` is globally bounded on `ℝ`. -/
  bdd_weighted_secondDeriv : BddAbove (Set.range fun x ↦ |x| ^ (2 + α) * |deriv (deriv ρ) x|)
  /-- `ρ` is real-analytic in a neighbourhood of every zero of `deriv (deriv ρ)`. -/
  analytic_at_zeros : ∀ x : ℝ, deriv (deriv ρ) x = 0 → AnalyticAt ℝ ρ x

theorem inAsymptoticClass_def {α : ℝ} {ρ : ℝ → ℝ} :
    InAsymptoticClass α ρ ↔ Differentiable ℝ ρ ∧ Differentiable ℝ (deriv ρ) ∧
      BddAbove (Set.range fun x ↦ |deriv (deriv ρ) x|) ∧
      BddAbove (Set.range fun x ↦ |x| ^ (2 + α) * |deriv (deriv ρ) x|) ∧
      ∀ x : ℝ, deriv (deriv ρ) x = 0 → AnalyticAt ℝ ρ x :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- The union space `\mathcal{A} = \bigcup_{\alpha > 0} \mathcal{A}^\alpha`. -/
def InAsymptoticUnion (ρ : ℝ → ℝ) : Prop := ∃ α : ℝ, 0 < α ∧ InAsymptoticClass α ρ
theorem inAsymptoticUnion_def (ρ : ℝ → ℝ) :
    InAsymptoticUnion ρ ↔ ∃ α : ℝ, 0 < α ∧ InAsymptoticClass α ρ := Iff.rfl
@[simp, grind =] theorem inAsymptoticUnion_iff (ρ : ℝ → ℝ) :
    InAsymptoticUnion ρ ↔ ∃ α : ℝ, 0 < α ∧ InAsymptoticClass α ρ := Iff.rfl

/-- Inclusion of `\mathcal{A}^\alpha` into `\mathcal{A}` for `0 < α`. -/
theorem InAsymptoticClass.inAsymptoticUnion {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) : InAsymptoticUnion ρ := ⟨α, hα, hρ⟩

/-- Continuity of `ρ` for `ρ ∈ \mathcal{A}^\alpha`. -/
theorem InAsymptoticClass.continuous {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ) :
    Continuous ρ := hρ.diff_one.continuous

/-- Continuity of `deriv ρ` for `ρ ∈ \mathcal{A}^\alpha`. -/
theorem InAsymptoticClass.continuous_deriv {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ) :
    Continuous (deriv ρ) := hρ.diff_two.continuous

/-- Uniform bound on `|deriv (deriv ρ) x|` for `ρ ∈ \mathcal{A}^\alpha`. -/
theorem InAsymptoticClass.exists_bound_secondDeriv {α : ℝ} {ρ : ℝ → ℝ}
    (hρ : InAsymptoticClass α ρ) : ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |deriv (deriv ρ) x| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := hρ.bdd_secondDeriv
  exact ⟨max M₀ 1, by positivity, fun x ↦ (hM₀ ⟨x, rfl⟩).trans (le_max_left M₀ 1)⟩

/-- Uniform bound on `|x| ^ (2 + α) * |deriv (deriv ρ) x|` for `ρ ∈ \mathcal{A}^\alpha`. -/
theorem InAsymptoticClass.exists_bound_weighted_secondDeriv {α : ℝ} {ρ : ℝ → ℝ}
    (hρ : InAsymptoticClass α ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |x| ^ (2 + α) * |deriv (deriv ρ) x| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := hρ.bdd_weighted_secondDeriv
  exact ⟨max C₀ 1, by positivity, fun x ↦ (hC₀ ⟨x, rfl⟩).trans (le_max_left C₀ 1)⟩

/-- Monotonicity of `\mathcal{A}^\alpha`: if `-2 ≤ α ≤ β`, then `\mathcal{A}^\beta` embeds
into `\mathcal{A}^\alpha`. -/
theorem InAsymptoticClass.mono {α β : ℝ} {ρ : ℝ → ℝ} (hα : -2 ≤ α) (hαβ : α ≤ β)
    (hρ : InAsymptoticClass β ρ) : InAsymptoticClass α ρ := by
  obtain ⟨M₀, _, hM₀⟩ := hρ.exists_bound_secondDeriv
  obtain ⟨Mβ, _, hMβ⟩ := hρ.exists_bound_weighted_secondDeriv
  refine ⟨hρ.diff_one, hρ.diff_two, hρ.bdd_secondDeriv, ⟨max M₀ Mβ, fun _ ⟨x, hx⟩ ↦ hx ▸ ?_⟩,
    hρ.analytic_at_zeros⟩
  rcases le_or_gt |x| 1 with h | h
  · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_one (abs_nonneg x) h (by linarith))
      (abs_nonneg _)).trans ((one_mul _).le.trans ((hM₀ x).trans (le_max_left _ _)))
  · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h.le (by linarith))
      (abs_nonneg _)).trans ((hMβ x).trans (le_max_right _ _))

private lemma deriv_comp_neg_eq {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    deriv (fun t ↦ f (-t)) x = -deriv f (-x) := by
  simpa [Function.comp_def] using ((hf (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).deriv

private lemma secondDeriv_comp_neg_eq {ρ : ℝ → ℝ}
    (h₁ : Differentiable ℝ ρ) (h₂ : Differentiable ℝ (deriv ρ)) (x : ℝ) :
    deriv (deriv (fun t ↦ ρ (-t))) x = deriv (deriv ρ) (-x) := by
  rw [show deriv (fun t ↦ ρ (-t)) = fun t ↦ -deriv ρ (-t) from funext (deriv_comp_neg_eq h₁)]
  simpa [Function.comp_def] using ((h₂ (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).neg.deriv

/-- Reflection `x ↦ ρ (-x)` preserves membership in `\mathcal{A}^\alpha`. -/
theorem InAsymptoticClass.comp_neg {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ) :
    InAsymptoticClass α (fun x ↦ ρ (-x)) where
  diff_one := hρ.diff_one.comp differentiable_neg
  diff_two := by
    rw [show deriv (fun t ↦ ρ (-t)) = fun t ↦ -deriv ρ (-t) from
      funext (deriv_comp_neg_eq hρ.diff_one)]
    exact (hρ.diff_two.comp differentiable_neg).neg
  bdd_secondDeriv := by
    obtain ⟨M, _, hM⟩ := hρ.exists_bound_secondDeriv; refine ⟨M, ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only
    rw [secondDeriv_comp_neg_eq hρ.diff_one hρ.diff_two x]; exact hM (-x)
  bdd_weighted_secondDeriv := by
    obtain ⟨C, _, hC⟩ := hρ.exists_bound_weighted_secondDeriv; refine ⟨C, ?_⟩; rintro _ ⟨x, rfl⟩
    dsimp only; rw [secondDeriv_comp_neg_eq hρ.diff_one hρ.diff_two x, ← abs_neg x]; exact hC (-x)
  analytic_at_zeros x hx := by
    rw [secondDeriv_comp_neg_eq hρ.diff_one hρ.diff_two x] at hx
    exact (hρ.analytic_at_zeros (-x) hx).comp analyticAt_id.neg

/-- Borel measurability of `deriv (deriv ρ)` for `ρ ∈ \mathcal{A}^\alpha` as a pointwise limit
of continuous difference quotients. -/
theorem measurable_secondDeriv {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ) :
    Measurable (deriv (deriv ρ)) := by
  let d : ℕ → ℝ → ℝ := fun n x ↦ ((n : ℝ) + 1) * (deriv ρ (x + ((n : ℝ) + 1)⁻¹) - deriv ρ x)
  have hd_meas : ∀ n : ℕ, Measurable (d n) := fun n ↦ (continuous_const.mul
    ((hρ.continuous_deriv.comp (continuous_id.add continuous_const)).sub
      hρ.continuous_deriv)).measurable
  refine measurable_of_tendsto_metrizable hd_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
      tendsto_const_nhds)).mono_right (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht)
  simpa [d, Function.comp_def, smul_eq_mul, inv_inv] using
    (hasDerivAt_iff_tendsto_slope_zero.mp (hρ.diff_two x).hasDerivAt).comp hinv

/-- Local interval integrability of `deriv (deriv ρ)` on every `[a, b]`. -/
theorem intervalIntegrable_secondDeriv {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ)
    (a b : ℝ) : IntervalIntegrable (deriv (deriv ρ)) volume a b := by
  obtain ⟨M, _, hM⟩ := hρ.exists_bound_secondDeriv
  exact IntegrableOn.intervalIntegrable ((integrableOn_const (C := M)
    (hs := measure_Icc_lt_top.ne)).mono' (measurable_secondDeriv hρ).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simpa using hM x))

end FunctionalSpaces

/-! ### Lemma 1: Slant Asymptotes, Decay Bounds, and `L^p` Integrability -/

section LemmaOne

/-- Slant slope of `ρ` at `+∞`: `ρ'(0) + ∫ t in (0, ∞), ρ''(t) dt`. -/
noncomputable def slantSlopePos (ρ : ℝ → ℝ) : ℝ :=
  deriv ρ 0 + ∫ t in Set.Ioi (0 : ℝ), deriv (deriv ρ) t
theorem slantSlopePos_def (ρ : ℝ → ℝ) :
    slantSlopePos ρ = deriv ρ 0 + ∫ t in Set.Ioi (0 : ℝ), deriv (deriv ρ) t := rfl

/-- Slant slope of `ρ` at `-∞`: `ρ'(0) - ∫ t in (-∞, 0], ρ''(t) dt`. -/
noncomputable def slantSlopeNeg (ρ : ℝ → ℝ) : ℝ :=
  deriv ρ 0 - ∫ t in Set.Iic (0 : ℝ), deriv (deriv ρ) t
theorem slantSlopeNeg_def (ρ : ℝ → ℝ) :
    slantSlopeNeg ρ = deriv ρ 0 - ∫ t in Set.Iic (0 : ℝ), deriv (deriv ρ) t := rfl

/-- Slant intercept of `ρ` at `+∞`: `ρ(0) + ∫ t in (0, ∞), (ρ'(t) - slantSlopePos ρ) dt`. -/
noncomputable def slantInterceptPos (ρ : ℝ → ℝ) : ℝ :=
  ρ 0 + ∫ t in Set.Ioi (0 : ℝ), (deriv ρ t - slantSlopePos ρ)
theorem slantInterceptPos_def (ρ : ℝ → ℝ) :
    slantInterceptPos ρ = ρ 0 + ∫ t in Set.Ioi (0 : ℝ), (deriv ρ t - slantSlopePos ρ) := rfl

/-- Slant intercept of `ρ` at `-∞`: `ρ(0) - ∫ t in (-∞, 0], (ρ'(t) - slantSlopeNeg ρ) dt`. -/
noncomputable def slantInterceptNeg (ρ : ℝ → ℝ) : ℝ :=
  ρ 0 - ∫ t in Set.Iic (0 : ℝ), (deriv ρ t - slantSlopeNeg ρ)
theorem slantInterceptNeg_def (ρ : ℝ → ℝ) :
    slantInterceptNeg ρ = ρ 0 - ∫ t in Set.Iic (0 : ℝ), (deriv ρ t - slantSlopeNeg ρ) := rfl

/-- Slant asymptote `ρ_{+∞}(x) = slantSlopePos ρ * x + slantInterceptPos ρ` at `+∞`. -/
noncomputable def slantAsymptotePos (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  slantSlopePos ρ * x + slantInterceptPos ρ
theorem slantAsymptotePos_def (ρ : ℝ → ℝ) :
    slantAsymptotePos ρ = fun x ↦ slantSlopePos ρ * x + slantInterceptPos ρ := rfl
@[simp, grind =] theorem slantAsymptotePos_apply (ρ : ℝ → ℝ) (x : ℝ) :
    slantAsymptotePos ρ x = slantSlopePos ρ * x + slantInterceptPos ρ := rfl

/-- Slant asymptote `ρ_{-∞}(x) = slantSlopeNeg ρ * x + slantInterceptNeg ρ` at `-∞`. -/
noncomputable def slantAsymptoteNeg (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  slantSlopeNeg ρ * x + slantInterceptNeg ρ
theorem slantAsymptoteNeg_def (ρ : ℝ → ℝ) :
    slantAsymptoteNeg ρ = fun x ↦ slantSlopeNeg ρ * x + slantInterceptNeg ρ := rfl
@[simp, grind =] theorem slantAsymptoteNeg_apply (ρ : ℝ → ℝ) (x : ℝ) :
    slantAsymptoteNeg ρ x = slantSlopeNeg ρ * x + slantInterceptNeg ρ := rfl

/-- Derivative witness for `slantAsymptotePos ρ`. -/
theorem hasDerivAt_slantAsymptotePos (ρ : ℝ → ℝ) (x : ℝ) :
    HasDerivAt (slantAsymptotePos ρ) (slantSlopePos ρ) x := by
  rw [slantAsymptotePos_def]; convert ((hasDerivAt_id' x).const_mul _).add_const _ using 1; ring
@[simp, grind =] theorem deriv_slantAsymptotePos (ρ : ℝ → ℝ) (x : ℝ) :
    deriv (slantAsymptotePos ρ) x = slantSlopePos ρ := (hasDerivAt_slantAsymptotePos ρ x).deriv

/-- Derivative witness for `slantAsymptoteNeg ρ`. -/
theorem hasDerivAt_slantAsymptoteNeg (ρ : ℝ → ℝ) (x : ℝ) :
    HasDerivAt (slantAsymptoteNeg ρ) (slantSlopeNeg ρ) x := by
  rw [slantAsymptoteNeg_def]; convert ((hasDerivAt_id' x).const_mul _).add_const _ using 1; ring
@[simp, grind =] theorem deriv_slantAsymptoteNeg (ρ : ℝ → ℝ) (x : ℝ) :
    deriv (slantAsymptoteNeg ρ) x = slantSlopeNeg ρ := (hasDerivAt_slantAsymptoteNeg ρ x).deriv

/-- Reflection formula for `slantSlopePos`. -/
lemma slantSlopePos_comp_neg {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ) :
    slantSlopePos (fun x ↦ ρ (-x)) = -slantSlopeNeg ρ := by
  rw [slantSlopePos_def, slantSlopeNeg_def, deriv_comp_neg_eq hρ.diff_one 0, neg_zero,
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
      secondDeriv_comp_neg_eq hρ.diff_one hρ.diff_two t,
    integral_comp_neg_Ioi (0 : ℝ) (deriv (deriv ρ)), neg_zero]; ring

/-- Reflection formula for `slantInterceptPos`. -/
lemma slantInterceptPos_comp_neg {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ) :
    slantInterceptPos (fun x ↦ ρ (-x)) = slantInterceptNeg ρ := by
  rw [slantInterceptPos_def, slantInterceptNeg_def, slantSlopePos_comp_neg hρ]
  have hcongr : EqOn (fun t ↦ deriv (fun x ↦ ρ (-x)) t - -slantSlopeNeg ρ)
      (fun t ↦ -(deriv ρ (-t) - slantSlopeNeg ρ)) (Set.Ioi 0) := fun t _ ↦ by
    dsimp only; rw [deriv_comp_neg_eq hρ.diff_one t]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_neg,
    integral_comp_neg_Ioi (0 : ℝ) (fun t ↦ deriv ρ t - slantSlopeNeg ρ), neg_zero, sub_eq_add_neg]

/-- Reflection formula for `slantAsymptotePos`. -/
lemma slantAsymptotePos_comp_neg {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ) (x : ℝ) :
    slantAsymptotePos (fun t ↦ ρ (-t)) x = slantAsymptoteNeg ρ (-x) := by
  simp only [slantAsymptotePos_apply, slantAsymptoteNeg_apply,
    slantSlopePos_comp_neg hρ, slantInterceptPos_comp_neg hρ]; ring

private lemma measurePreserving_neg_Iic_Ici :
    MeasurePreserving (fun x : ℝ ↦ -x)
      (volume.restrict (Set.Iic 0)) (volume.restrict (Set.Ici 0)) := by
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic 0 := by ext x; simp
  simpa [hpre] using (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (Set.Ici 0)

private lemma memLp_Ici_of_rpow_bound {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {β s M C : ℝ} (hβ : 0 < β) (hs : 1 / β < s) (hC : 0 ≤ C)
    (hfM : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ M) (hfC : ∀ x ∈ Set.Ioi (1 : ℝ), |f x| ≤ C * x ^ (-β)) :
    MemLp f (ENNReal.ofReal s) (volume.restrict (Set.Ici 0)) := by
  have hs_pos : 0 < s := lt_trans (one_div_pos.mpr hβ) hs
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.mpr hs_pos).ne' ENNReal.ofReal_ne_top hf.restrict,
    ENNReal.toReal_ofReal hs_pos.le]
  have hIcc : ∫⁻ x in Set.Icc (0 : ℝ) 1, ‖f x‖ₑ ^ s ∂volume < ∞ := by
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Icc (g := fun _ ↦ ENNReal.ofReal M ^ s)
      fun x hx ↦ ENNReal.rpow_le_rpow
        (by rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hfM x hx)) hs_pos.le) ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hs_pos.le ENNReal.ofReal_ne_top)
      measure_Icc_lt_top
  have hIoi : ∫⁻ x in Set.Ioi (1 : ℝ), ‖f x‖ₑ ^ s ∂volume < ∞ := by
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi (g := fun x ↦
      ‖C ^ s * x ^ (-(β * s))‖ₑ) fun x hx ↦ ?_) ((integrableOn_Ioi_rpow_of_lt
        (by linarith [(div_lt_iff₀ hβ).mp hs] : -(β * s) < -1) zero_lt_one).const_mul
        (C ^ s)).hasFiniteIntegral
    have hx0 : 0 ≤ x := zero_le_one.trans (le_of_lt hx)
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs_pos.le,
      Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg hC s) (Real.rpow_nonneg hx0 _))]
    refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (abs_nonneg _) (hfC x hx)
      hs_pos.le).trans_eq ?_)
    rw [Real.mul_rpow hC (Real.rpow_nonneg hx0 _), ← Real.rpow_mul hx0, neg_mul]
  exact lt_of_le_of_lt ((lintegral_mono' ((Measure.restrict_mono (s' := Set.Icc 0 1 ∪ Set.Ioi 1)
    (fun x hx ↦ (le_or_gt x 1).elim (fun h ↦ Or.inl ⟨hx, h⟩) Or.inr) le_rfl).trans
    (Measure.restrict_union_le _ _)) le_rfl).trans (by rw [lintegral_add_measure]))
    (ENNReal.add_lt_top.mpr ⟨hIcc, hIoi⟩)

private lemma memLp_Ici_of_continuous_decay {g : ℝ → ℝ} (hg : Continuous g)
    {β C p : ℝ} (hβ : 0 < β) (hp : 1 / β < p) (hC : 0 ≤ C)
    (hgC : ∀ x : ℝ, 0 < x → |g x| ≤ C / x ^ β) :
    MemLp g (ENNReal.ofReal p) (volume.restrict (Set.Ici 0)) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hg.continuousOn.abs
  refine memLp_Ici_of_rpow_bound hg.aestronglyMeasurable hβ hp hC (fun x hx ↦ hM₀ ⟨x, hx, rfl⟩)
    fun x hx ↦ ?_
  rw [Real.rpow_neg (zero_le_one.trans hx.le), ← div_eq_mul_inv]; exact hgC x (zero_lt_one.trans hx)

private lemma memLp_Ici_secondDeriv {α : ℝ} {σ : ℝ → ℝ} (hα : 0 < α)
    (hσ : InAsymptoticClass α σ) {r : ℝ} (hr : 1 / (2 + α) < r) :
    MemLp (deriv (deriv σ)) (ENNReal.ofReal r) (volume.restrict (Set.Ici 0)) := by
  obtain ⟨M, _, hM⟩ := hσ.exists_bound_secondDeriv
  obtain ⟨C, hCpos, hC⟩ := hσ.exists_bound_weighted_secondDeriv
  refine memLp_Ici_of_rpow_bound (measurable_secondDeriv hσ).aestronglyMeasurable
    (by linarith) hr hCpos.le (fun x _ ↦ hM x) fun x hx ↦ ?_
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hpow : 0 < x ^ (2 + α) := Real.rpow_pos_of_pos hx0 _
  rw [Real.rpow_neg hx0.le]
  calc |deriv (deriv σ) x| = (|x| ^ (2 + α) * |deriv (deriv σ) x|) * (x ^ (2 + α))⁻¹ := by
        rw [abs_of_pos hx0]; field_simp [hpow.ne']
    _ ≤ C * (x ^ (2 + α))⁻¹ := mul_le_mul_of_nonneg_right (hC x) (inv_nonneg.mpr hpow.le)

private lemma integrableOn_Ioi_of_memLp_one {f : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal 1) (volume.restrict (Set.Ici 0))) :
    IntegrableOn f (Set.Ioi (0 : ℝ)) := by
  rw [ENNReal.ofReal_one, ← MeasureTheory.restrict_Ioi_eq_restrict_Ici] at hf
  exact memLp_one_iff_integrable.mp hf

private lemma tendsto_of_hasDerivAt_integrableOn_Ioi {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hint : IntegrableOn f' (Set.Ioi (0 : ℝ))) :
    Tendsto f atTop (𝓝 (f 0 + ∫ t in Set.Ioi (0 : ℝ), f' t)) := by
  have ht := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (fun x _ ↦ hf x) hint
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hf x) hint ht
  rwa [show limUnder atTop f = f 0 + ∫ t in Set.Ioi (0 : ℝ), f' t by linarith] at ht

private lemma abs_sub_tendsto_of_hasDerivAt_Ioi {f f' : ℝ → ℝ} {L C γ x : ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t) (hint : IntegrableOn f' (Set.Ioi (0 : ℝ)))
    (hlim : Tendsto f atTop (𝓝 L)) (hγ : 0 < γ) (hx : 0 < x)
    (hf' : ∀ t : ℝ, 0 < t → |f' t| ≤ C * t ^ (-(1 + γ))) : |f x - L| ≤ (C / γ) / x ^ γ := by
  have hintx : IntegrableOn f' (Set.Ioi x) := hint.mono_set (Set.Ioi_subset_Ioi hx.le)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hf t) hintx hlim
  rw [show f x - L = -∫ t in Set.Ioi x, f' t by linarith, abs_neg]
  calc |∫ t in Set.Ioi x, f' t|
      ≤ ∫ t in Set.Ioi x, |f' t| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f'
    _ ≤ ∫ t in Set.Ioi x, C * t ^ (-(1 + γ)) := setIntegral_mono_on hintx.norm
        ((integrableOn_Ioi_rpow_of_lt (by linarith) hx).const_mul C)
        measurableSet_Ioi fun t ht ↦ hf' t (hx.trans ht)
    _ = (C / γ) / x ^ γ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hx,
          show (-(1 + γ) + 1 : ℝ) = -γ by ring, Real.rpow_neg hx.le]; field_simp [hγ.ne']

/-- Integrability of `ρ''` on `(0, ∞)` for `ρ ∈ \mathcal{A}^\alpha` (`α > 0`). -/
theorem integrableOn_Ioi_secondDeriv {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) : IntegrableOn (deriv (deriv ρ)) (Set.Ioi (0 : ℝ)) :=
  integrableOn_Ioi_of_memLp_one <|
    memLp_Ici_secondDeriv hα hρ (by rw [one_div]; exact inv_lt_one_of_one_lt₀ (by linarith))

/-- Integrability of `ρ''` on `(-∞, 0]` for `ρ ∈ \mathcal{A}^\alpha` (`α > 0`). -/
theorem integrableOn_Iic_secondDeriv {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) : IntegrableOn (deriv (deriv ρ)) (Set.Iic (0 : ℝ)) := by
  have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici 0 := by ext x; simp
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding, IntegrableOn, hpre,
    ← MeasureTheory.restrict_Ioi_eq_restrict_Ici]
  exact (integrableOn_Ioi_secondDeriv hα hρ.comp_neg).congr_fun
    (fun t _ ↦ secondDeriv_comp_neg_eq hρ.diff_one hρ.diff_two t) measurableSet_Ioi

/-- Global integrability of `ρ''` on `ℝ` for `ρ ∈ \mathcal{A}^\alpha` (`α > 0`). -/
theorem integrable_secondDeriv {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) : Integrable (deriv (deriv ρ)) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact (integrableOn_Iic_secondDeriv hα hρ).union (integrableOn_Ioi_secondDeriv hα hρ)

/-- `ρ'(x) → slantSlopePos ρ` as `x → +∞`. -/
theorem tendsto_deriv_atTop_slantSlopePos {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) : Tendsto (deriv ρ) atTop (𝓝 (slantSlopePos ρ)) := by
  simpa [slantSlopePos_def] using tendsto_of_hasDerivAt_integrableOn_Ioi
    (fun x ↦ (hρ.diff_two x).hasDerivAt) (integrableOn_Ioi_secondDeriv hα hρ)

/-- `ρ'(x) - slantSlopePos ρ → 0` as `x → +∞`. -/
theorem tendsto_deriv_sub_slantSlopePos {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) : Tendsto (fun x ↦ deriv ρ x - slantSlopePos ρ) atTop (𝓝 0) := by
  simpa using (tendsto_deriv_atTop_slantSlopePos hα hρ).sub_const (slantSlopePos ρ)

/-- Quantitative tail bound `|ρ'(x) - slantSlopePos ρ| ≤ (C / (1 + α)) / x ^ (1 + α)` for
`x > 0` from a global bound `C` on `|t| ^ (2 + α) * |ρ''(t)|`. -/
theorem abs_deriv_sub_slantSlopePos_le_of_bound {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {C : ℝ}
    (hC : ∀ t : ℝ, |t| ^ (2 + α) * |deriv (deriv ρ) t| ≤ C) {x : ℝ} (hx : 0 < x) :
    |deriv ρ x - slantSlopePos ρ| ≤ (C / (1 + α)) / x ^ (1 + α) := by
  refine abs_sub_tendsto_of_hasDerivAt_Ioi (fun t ↦ (hρ.diff_two t).hasDerivAt)
    (integrableOn_Ioi_secondDeriv hα hρ) (tendsto_deriv_atTop_slantSlopePos hα hρ)
    (by linarith) hx fun t ht ↦ ?_
  have hpow : 0 < t ^ (2 + α) := Real.rpow_pos_of_pos ht _
  rw [show -(1 + (1 + α)) = -(2 + α) by ring, Real.rpow_neg ht.le]
  calc |deriv (deriv ρ) t| = (|t| ^ (2 + α) * |deriv (deriv ρ) t|) * (t ^ (2 + α))⁻¹ := by
        rw [abs_of_pos ht]; field_simp [hpow.ne']
    _ ≤ C * (t ^ (2 + α))⁻¹ := mul_le_mul_of_nonneg_right (hC t) (inv_nonneg.mpr hpow.le)

/-- Quantitative decay `|ρ'(x) - slantSlopePos ρ| ≤ C / x ^ (1 + α)` for all `x > 0`. -/
theorem exists_deriv_sub_slantSlopePos_bound {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → |deriv ρ x - slantSlopePos ρ| ≤ C / x ^ (1 + α) := by
  obtain ⟨C₀, _, hC₀⟩ := hρ.exists_bound_weighted_secondDeriv
  exact ⟨C₀ / (1 + α), by positivity, fun x ↦ abs_deriv_sub_slantSlopePos_le_of_bound hα hρ hC₀⟩

/-- `ρ'(x) → slantSlopeNeg ρ` as `x → -∞`. -/
theorem tendsto_deriv_atBot_slantSlopeNeg {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) : Tendsto (deriv ρ) atBot (𝓝 (slantSlopeNeg ρ)) := by
  rw [← show (fun x ↦ -deriv (fun t ↦ ρ (-t)) (-x)) = deriv ρ from funext fun x ↦ by
        rw [deriv_comp_neg_eq hρ.diff_one (-x), neg_neg, neg_neg],
    ← show -slantSlopePos (fun t ↦ ρ (-t)) = slantSlopeNeg ρ by
      rw [slantSlopePos_comp_neg hρ, neg_neg]]
  exact ((tendsto_deriv_atTop_slantSlopePos hα hρ.comp_neg).comp tendsto_neg_atBot_atTop).neg

/-- `ρ'(x) - slantSlopeNeg ρ → 0` as `x → -∞`. -/
theorem tendsto_deriv_sub_slantSlopeNeg {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) : Tendsto (fun x ↦ deriv ρ x - slantSlopeNeg ρ) atBot (𝓝 0) := by
  simpa using (tendsto_deriv_atBot_slantSlopeNeg hα hρ).sub_const (slantSlopeNeg ρ)

/-- Quantitative decay `|ρ'(x) - slantSlopeNeg ρ| ≤ C / |x| ^ (1 + α)` for all `x < 0`. -/
theorem exists_deriv_sub_slantSlopeNeg_bound {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, x < 0 → |deriv ρ x - slantSlopeNeg ρ| ≤ C / |x| ^ (1 + α) := by
  obtain ⟨C, hCpos, hC⟩ := exists_deriv_sub_slantSlopePos_bound hα hρ.comp_neg
  refine ⟨C, hCpos, fun x hx ↦ ?_⟩
  have h1 := hC (-x) (neg_pos.mpr hx)
  rw [deriv_comp_neg_eq hρ.diff_one (-x), neg_neg, slantSlopePos_comp_neg hρ,
    show -deriv ρ x - -slantSlopeNeg ρ = -(deriv ρ x - slantSlopeNeg ρ) by ring, abs_neg] at h1
  rwa [abs_of_neg hx]

/-- `ρ' - slantSlopePos ρ ∈ L^q(ℝ_+)` for all `q > 1 / (1 + α)`. -/
theorem memLp_deriv_sub_slantSlopePos {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {q : ℝ} (hq : 1 / (1 + α) < q) :
    MemLp (fun x ↦ deriv ρ x - slantSlopePos ρ) (ENNReal.ofReal q)
      (volume.restrict (Set.Ici 0)) := by
  obtain ⟨C, hCpos, hC⟩ := exists_deriv_sub_slantSlopePos_bound hα hρ
  exact memLp_Ici_of_continuous_decay (hρ.continuous_deriv.sub continuous_const) (by linarith) hq
    hCpos.le hC

/-- `ρ' - slantSlopeNeg ρ ∈ L^q(ℝ_-)` for all `q > 1 / (1 + α)`. -/
theorem memLp_deriv_sub_slantSlopeNeg {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {q : ℝ} (hq : 1 / (1 + α) < q) :
    MemLp (fun x ↦ deriv ρ x - slantSlopeNeg ρ) (ENNReal.ofReal q)
      (volume.restrict (Set.Iic 0)) := by
  convert ((memLp_deriv_sub_slantSlopePos hα hρ.comp_neg hq).comp_measurePreserving
    measurePreserving_neg_Iic_Ici).neg using 1
  ext x; simp only [Pi.neg_apply, Function.comp_apply]
  rw [deriv_comp_neg_eq hρ.diff_one (-x), neg_neg, slantSlopePos_comp_neg hρ]; ring

private lemma integrableOn_Ioi_deriv_sub_slantSlopePos {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) :
    IntegrableOn (fun t ↦ deriv ρ t - slantSlopePos ρ) (Set.Ioi (0 : ℝ)) :=
  integrableOn_Ioi_of_memLp_one <|
    memLp_deriv_sub_slantSlopePos hα hρ (by rw [one_div]; exact inv_lt_one_of_one_lt₀ (by linarith))

/-- `ρ(x) - slantAsymptotePos ρ x → 0` as `x → +∞`. -/
theorem tendsto_sub_slantAsymptotePos {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) : Tendsto (fun x ↦ ρ x - slantAsymptotePos ρ x) atTop (𝓝 0) := by
  have ht := tendsto_of_hasDerivAt_integrableOn_Ioi
    (fun x ↦ (hρ.diff_one x).hasDerivAt.fun_sub (by simpa using (hasDerivAt_id' x).const_mul _))
    (integrableOn_Ioi_deriv_sub_slantSlopePos hα hρ)
  simpa [slantInterceptPos_def, slantAsymptotePos_apply, sub_sub] using
    ht.sub_const (slantInterceptPos ρ)

/-- Quantitative tail bound `|ρ(x) - slantAsymptotePos ρ x| ≤ C / x ^ α` for all `x > 0`. -/
theorem exists_sub_slantAsymptotePos_bound {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → |ρ x - slantAsymptotePos ρ x| ≤ C / x ^ α := by
  obtain ⟨C₁, _, hC₁⟩ := exists_deriv_sub_slantSlopePos_bound hα hρ
  refine ⟨C₁ / α, by positivity, fun x hx ↦ ?_⟩
  simpa only [sub_zero] using abs_sub_tendsto_of_hasDerivAt_Ioi
    (f := fun s ↦ ρ s - slantAsymptotePos ρ s)
    (fun t ↦ (hρ.diff_one t).hasDerivAt.fun_sub (hasDerivAt_slantAsymptotePos ρ t))
    (integrableOn_Ioi_deriv_sub_slantSlopePos hα hρ) (tendsto_sub_slantAsymptotePos hα hρ)
    hα hx fun t ht ↦ by rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]; exact hC₁ t ht

/-- `ρ(x) - slantAsymptoteNeg ρ x → 0` as `x → -∞`. -/
theorem tendsto_sub_slantAsymptoteNeg {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) : Tendsto (fun x ↦ ρ x - slantAsymptoteNeg ρ x) atBot (𝓝 0) := by
  refine ((tendsto_sub_slantAsymptotePos hα hρ.comp_neg).comp
    tendsto_neg_atBot_atTop).congr fun x ↦ ?_
  simp only [Function.comp_apply]; rw [slantAsymptotePos_comp_neg hρ, neg_neg]

/-- Quantitative tail bound `|ρ(x) - slantAsymptoteNeg ρ x| ≤ C / |x| ^ α` for all `x < 0`. -/
theorem exists_sub_slantAsymptoteNeg_bound {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, x < 0 → |ρ x - slantAsymptoteNeg ρ x| ≤ C / |x| ^ α := by
  obtain ⟨C, hCpos, hC⟩ := exists_sub_slantAsymptotePos_bound hα hρ.comp_neg
  exact ⟨C, hCpos, fun x hx ↦ by
    have h1 := hC (-x) (neg_pos.mpr hx)
    rw [slantAsymptotePos_comp_neg hρ, neg_neg] at h1; rwa [abs_of_neg hx]⟩

/-- Uniqueness of the slant asymptote of `ρ` at `+∞`. -/
theorem slantAsymptotePos_unique {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {a b : ℝ}
    (hlim : Tendsto (fun x ↦ ρ x - (a * x + b)) atTop (𝓝 0)) :
    a = slantSlopePos ρ ∧ b = slantInterceptPos ρ := by
  have h0 : Tendsto (fun x ↦ (ρ x - (a * x + b)) - (ρ x - slantAsymptotePos ρ x)) atTop (𝓝 0) := by
    simpa using hlim.sub (tendsto_sub_slantAsymptotePos hα hρ)
  have hdiff : Tendsto (fun x ↦ (slantSlopePos ρ - a) * x + (slantInterceptPos ρ - b))
      atTop (𝓝 0) := h0.congr fun x ↦ by simp only [slantAsymptotePos_apply]; ring
  have hlim2 : Tendsto (fun x ↦ (slantSlopePos ρ - a) + (slantInterceptPos ρ - b) * x⁻¹)
      atTop (𝓝 (slantSlopePos ρ - a)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := slantInterceptPos ρ - b)).mul tendsto_inv_atTop_zero)
  have heq : ∀ᶠ x in atTop, ((slantSlopePos ρ - a) * x + (slantInterceptPos ρ - b)) * x⁻¹ =
      (slantSlopePos ρ - a) + (slantInterceptPos ρ - b) * x⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne']
  have ha : a = slantSlopePos ρ := by
    linarith [tendsto_nhds_unique hlim2
      (by simpa using (hdiff.mul tendsto_inv_atTop_zero).congr' heq)]
  subst ha
  exact ⟨rfl, by
    linarith [tendsto_nhds_unique tendsto_const_nhds (by simpa using hdiff :
      Tendsto (fun _ : ℝ ↦ slantInterceptPos ρ - b) atTop (𝓝 0))]⟩

/-- Uniqueness of the slant asymptote of `ρ` at `-∞`. -/
theorem slantAsymptoteNeg_unique {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {a b : ℝ}
    (hlim : Tendsto (fun x ↦ ρ x - (a * x + b)) atBot (𝓝 0)) :
    a = slantSlopeNeg ρ ∧ b = slantInterceptNeg ρ := by
  have hlim' : Tendsto (fun x ↦ ρ (-x) - (-a * x + b)) atTop (𝓝 0) :=
    (hlim.comp tendsto_neg_atTop_atBot).congr fun x ↦ by simp only [Function.comp_apply]; ring
  obtain ⟨ha, hb⟩ := slantAsymptotePos_unique hα hρ.comp_neg hlim'
  rw [slantSlopePos_comp_neg hρ] at ha; rw [slantInterceptPos_comp_neg hρ] at hb
  exact ⟨by linarith, hb⟩

/-- `ρ - slantAsymptotePos ρ ∈ L^p(ℝ_+)` for all `p > 1 / α`. -/
theorem memLp_sub_slantAsymptotePos {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {p : ℝ} (hp : 1 / α < p) :
    MemLp (fun x ↦ ρ x - slantAsymptotePos ρ x) (ENNReal.ofReal p)
      (volume.restrict (Set.Ici 0)) := by
  obtain ⟨C, hCpos, hC⟩ := exists_sub_slantAsymptotePos_bound hα hρ
  exact memLp_Ici_of_continuous_decay
    (hρ.continuous.sub ((continuous_const.mul continuous_id).add continuous_const))
    hα hp hCpos.le hC

/-- `ρ - slantAsymptoteNeg ρ ∈ L^p(ℝ_-)` for all `p > 1 / α`. -/
theorem memLp_sub_slantAsymptoteNeg {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {p : ℝ} (hp : 1 / α < p) :
    MemLp (fun x ↦ ρ x - slantAsymptoteNeg ρ x) (ENNReal.ofReal p)
      (volume.restrict (Set.Iic 0)) := by
  convert (memLp_sub_slantAsymptotePos hα hρ.comp_neg hp).comp_measurePreserving
    measurePreserving_neg_Iic_Ici using 1
  ext x; simp only [Function.comp_apply]; rw [slantAsymptotePos_comp_neg hρ, neg_neg]

/-- `ρ'' ∈ L^r(ℝ)` for all `r > 1 / (2 + α)`. -/
theorem memLp_secondDeriv {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {r : ℝ} (hr : 1 / (2 + α) < r) :
    MemLp (deriv (deriv ρ)) (ENNReal.ofReal r) volume := by
  have hneg : MemLp (deriv (deriv ρ)) (ENNReal.ofReal r) (volume.restrict (Set.Iic 0)) := by
    convert (memLp_Ici_secondDeriv hα hρ.comp_neg hr).comp_measurePreserving
      measurePreserving_neg_Iic_Ici using 1
    ext x; simp only [Function.comp_apply]
    rw [secondDeriv_comp_neg_eq hρ.diff_one hρ.diff_two (-x), neg_neg]
  refine (hneg.add_measure (memLp_Ici_secondDeriv hα hρ hr)).mono_measure ?_
  simpa [Set.Iic_union_Ici] using
    (Measure.restrict_union_le (μ := (volume : Measure ℝ)) (Set.Iic 0) (Set.Ici 0))

/-- `ρ'' ∈ L^∞(ℝ)` for `ρ ∈ \mathcal{A}^\alpha`. -/
theorem memLp_secondDeriv_top {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ) :
    MemLp (deriv (deriv ρ)) ⊤ volume := by
  obtain ⟨M, _, hM⟩ := hρ.exists_bound_secondDeriv
  exact memLp_top_of_bound (measurable_secondDeriv hρ).aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)

end LemmaOne

/-! ### Section 4.4: Concrete Examples in `\mathcal{A}^\alpha` -/

section Examples

private lemma rpow_mul_exp_neg_mul_bdd {p b : ℝ} (hp : 0 ≤ p) (hb : 0 < b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, 0 ≤ y → y ^ p * Real.exp (-b * y) ≤ K := by
  let n : ℕ := Nat.ceil p
  refine ⟨max 1 ((Nat.factorial n : ℝ) / b ^ n), by positivity, fun y hy ↦ ?_⟩
  rcases le_or_gt y 1 with hy1 | hy1
  · exact (mul_le_mul (Real.rpow_le_one hy hy1 hp) (Real.exp_le_one_iff.mpr (by nlinarith))
      (Real.exp_pos _).le zero_le_one).trans ((one_mul 1).le.trans (le_max_left _ _))
  · have h1 : y ^ p ≤ y ^ n :=
      (Real.rpow_natCast y n).symm ▸ Real.rpow_le_rpow_of_exponent_le hy1.le (Nat.le_ceil p)
    have h3 : y ^ n * Real.exp (-b * y) ≤ (Nat.factorial n : ℝ) / b ^ n := by
      rw [neg_mul, Real.exp_neg, mul_comm b y, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
        div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb n), ← mul_pow, ← div_le_iff₀' (by positivity)]
      exact Real.pow_div_factorial_le_exp (x := y * b) (mul_nonneg hy hb.le) n
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (h3.trans (le_max_right _ _))

/-- First derivative of `reluSmoothSqrt ε` when `0 < ε`. -/
theorem deriv_reluSmoothSqrt {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    deriv (reluSmoothSqrt ε) x = (1 + x / √(x ^ 2 + 4 * ε ^ 2)) / 2 :=
  (hasDerivAt_reluSmoothSqrt hε x).deriv

private lemma hasDerivAt_deriv_reluSmoothSqrt_rpow {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (deriv (reluSmoothSqrt ε))
      (2 * ε ^ 2 * (x ^ 2 + 4 * ε ^ 2) ^ (-(3 / 2 : ℝ))) x := by
  rw [show deriv (reluSmoothSqrt ε) = fun t ↦ (1 + t / √(t ^ 2 + 4 * ε ^ 2)) / 2 from
    funext (deriv_reluSmoothSqrt hε)]
  have hpos : 0 < x ^ 2 + 4 * ε ^ 2 := by positivity
  have hspos : 0 < √(x ^ 2 + 4 * ε ^ 2) := Real.sqrt_pos.mpr hpos
  have hpow : (x ^ 2 + 4 * ε ^ 2) * √(x ^ 2 + 4 * ε ^ 2) = (x ^ 2 + 4 * ε ^ 2) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => arg 1; rw [← Real.rpow_one (x ^ 2 + 4 * ε ^ 2)]
    rw [← Real.rpow_add hpos]; norm_num
  convert hasDerivAt_deriv_reluSmoothSqrt hε x using 1
  rw [Real.rpow_neg hpos.le, ← hpow]; ring

/-- Second derivative of `reluSmoothSqrt ε`: `2 * ε ^ 2 * (x ^ 2 + 4 * ε ^ 2) ^ (-3 / 2)`. -/
theorem secondDeriv_reluSmoothSqrt {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    deriv (deriv (reluSmoothSqrt ε)) x = 2 * ε ^ 2 * (x ^ 2 + 4 * ε ^ 2) ^ (-(3 / 2 : ℝ)) :=
  (hasDerivAt_deriv_reluSmoothSqrt_rpow hε x).deriv

/-- Strict positivity of the second derivative of `reluSmoothSqrt ε` when `0 < ε`. -/
theorem secondDeriv_reluSmoothSqrt_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 < deriv (deriv (reluSmoothSqrt ε)) x := by
  rw [secondDeriv_reluSmoothSqrt hε x]
  exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)

/-- `reluSmoothSqrt ε ∈ \mathcal{A}^1` for every `0 < ε`. -/
theorem inAsymptoticClass_reluSmoothSqrt {ε : ℝ} (hε : 0 < ε) :
    InAsymptoticClass 1 (reluSmoothSqrt ε) where
  diff_one x := (hasDerivAt_reluSmoothSqrt hε x).differentiableAt
  diff_two x := (hasDerivAt_deriv_reluSmoothSqrt_rpow hε x).differentiableAt
  bdd_secondDeriv := by
    refine ⟨1 / (4 * ε), ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only
    rw [abs_of_pos (secondDeriv_reluSmoothSqrt_pos hε x), secondDeriv_reluSmoothSqrt hε x]
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 4 * ε ^ 2)
      (by linarith [sq_nonneg x] : 4 * ε ^ 2 ≤ x ^ 2 + 4 * ε ^ 2) (by norm_num : -(3 / 2 : ℝ) ≤ 0)
    refine (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq ?_
    rw [show 4 * ε ^ 2 = (2 * ε) ^ 2 by ring, ← Real.rpow_natCast (2 * ε) 2,
      ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -3 by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_ofNat]
    field_simp [hε.ne']; ring
  bdd_weighted_secondDeriv := by
    refine ⟨2 * ε ^ 2, ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only
    rw [abs_of_pos (secondDeriv_reluSmoothSqrt_pos hε x), secondDeriv_reluSmoothSqrt hε x]
    by_cases hx0 : x = 0
    · subst hx0; norm_num; positivity
    · have hxpos : 0 < |x| := abs_pos.mpr hx0
      have hpow := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hxpos)
        (by rw [sq_abs]; linarith [sq_nonneg ε] : |x| ^ 2 ≤ x ^ 2 + 4 * ε ^ 2)
        (by norm_num : -(3 / 2 : ℝ) ≤ 0)
      have hinv : |x| ^ (2 + (1 : ℝ)) * (|x| ^ 2) ^ (-(3 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_natCast |x| 2, ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]; norm_num
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity))
        (by positivity)).trans_eq (by rw [hinv, mul_one])
  analytic_at_zeros x hx := False.elim ((secondDeriv_reluSmoothSqrt_pos hε x).ne' hx)

private lemma tendsto_reluSmoothSqrt_sub_id {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t ↦ reluSmoothSqrt ε t - t) atTop (𝓝 0) := by
  have hzero : Tendsto (fun t : ℝ ↦ (2 * ε ^ 2) * t⁻¹) atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x := 2 * ε ^ 2)).mul tendsto_inv_atTop_zero; ring
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hdenom : 0 < √(t ^ 2 + 4 * ε ^ 2) + t := by positivity
  have hconj : reluSmoothSqrt ε t - t = (2 * ε ^ 2) / (√(t ^ 2 + 4 * ε ^ 2) + t) := by
    rw [reluSmoothSqrt_eq_of_pos hε t]
    have := Real.sq_sqrt (show 0 ≤ t ^ 2 + 4 * ε ^ 2 by positivity)
    field_simp [hdenom.ne']; nlinarith
  rw [Real.norm_eq_abs, hconj, abs_of_nonneg (by positivity), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ hdenom ht).mpr
    (by linarith [Real.sqrt_nonneg (t ^ 2 + 4 * ε ^ 2)])) (by positivity)

/-- At `+∞`, `reluSmoothSqrt ε` has slant asymptote `id` (`x ↦ x`). -/
theorem slantAsymptotePos_reluSmoothSqrt {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    slantAsymptotePos (reluSmoothSqrt ε) x = x := by
  obtain ⟨ha, hb⟩ := slantAsymptotePos_unique zero_lt_one (inAsymptoticClass_reluSmoothSqrt hε)
    (a := 1) (b := 0) (by simpa using tendsto_reluSmoothSqrt_sub_id hε)
  simp [slantAsymptotePos_apply, ← ha, ← hb]

/-- At `-∞`, `reluSmoothSqrt ε` has slant asymptote `0`. -/
theorem slantAsymptoteNeg_reluSmoothSqrt {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    slantAsymptoteNeg (reluSmoothSqrt ε) x = 0 := by
  have hpos : Tendsto (fun u ↦ reluSmoothSqrt ε (-u)) atTop (𝓝 0) :=
    (tendsto_reluSmoothSqrt_sub_id hε).congr fun u ↦ by linarith [reluSmoothSqrt_sub_neg ε u]
  obtain ⟨ha, hb⟩ := slantAsymptoteNeg_unique zero_lt_one (inAsymptoticClass_reluSmoothSqrt hε)
    (a := 0) (b := 0) (by simpa using (hpos.comp tendsto_neg_atBot_atTop).congr fun t ↦ by simp)
  simp [slantAsymptoteNeg_apply, ← ha, ← hb]

/-- `Real.tanh` is differentiable with derivative `1 - Real.tanh x ^ 2`. -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  rw [show Real.tanh = fun t ↦ Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
  convert (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne' using 1
  have := Real.cosh_sq_sub_sinh_sq x; field_simp [(Real.cosh_pos x).ne']

/-- First derivative of `Real.tanh`. -/
theorem deriv_tanh (x : ℝ) : deriv Real.tanh x = 1 - Real.tanh x ^ 2 := (hasDerivAt_tanh x).deriv

/-- Second-derivative witness for `Real.tanh`. -/
theorem hasDerivAt_deriv_tanh (x : ℝ) :
    HasDerivAt (deriv Real.tanh) (-2 * Real.tanh x * (1 - Real.tanh x ^ 2)) x := by
  rw [show deriv Real.tanh = fun t ↦ 1 - Real.tanh t ^ 2 from funext deriv_tanh]
  convert ((hasDerivAt_tanh x).fun_pow 2).const_sub 1 using 1; ring

/-- Second derivative of `Real.tanh`: `-2 * Real.tanh x * (1 - Real.tanh x ^ 2)`. -/
theorem secondDeriv_tanh (x : ℝ) :
    deriv (deriv Real.tanh) x = -2 * Real.tanh x * (1 - Real.tanh x ^ 2) :=
  (hasDerivAt_deriv_tanh x).deriv

/-- Exponential decay bound `|deriv (deriv Real.tanh) x| ≤ 8 * Real.exp (-2 * |x|)`. -/
theorem abs_secondDeriv_tanh_le (x : ℝ) :
    |deriv (deriv Real.tanh) x| ≤ 8 * Real.exp (-2 * |x|) := by
  have ht2 : 0 ≤ 1 - Real.tanh x ^ 2 := sub_nonneg.mpr (Real.tanh_sq_lt_one x).le
  rw [secondDeriv_tanh x, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg ht2]
  have h1m : 1 - Real.tanh x ^ 2 = 1 / Real.cosh x ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]; have := Real.cosh_sq_sub_sinh_sq x
    field_simp [(Real.cosh_pos x).ne']; linarith
  have hcosh_sq : Real.exp (2 * |x|) / 4 ≤ Real.cosh x ^ 2 := by
    have hc : Real.exp |x| / 2 ≤ Real.cosh x := by
      rw [Real.cosh_eq]; rcases abs_choice x with h | h <;> rw [h] <;>
        linarith [Real.exp_pos x, Real.exp_pos (-x)]
    have := pow_le_pow_left₀ (by positivity) hc 2
    rw [div_pow, sq, ← Real.exp_add, ← two_mul] at this; linarith
  calc 2 * |Real.tanh x| * (1 - Real.tanh x ^ 2)
      ≤ 2 * 1 * (1 - Real.tanh x ^ 2) := by gcongr; exact (Real.abs_tanh_lt_one x).le
    _ = 2 / Real.cosh x ^ 2 := by rw [h1m]; ring
    _ ≤ 2 / (Real.exp (2 * |x|) / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hcosh_sq
    _ = 8 * Real.exp (-2 * |x|) := by rw [neg_mul, Real.exp_neg]; ring

/-- The unique zero of `deriv (deriv Real.tanh)` on `ℝ` is `x = 0`. -/
theorem secondDeriv_tanh_eq_zero_iff (x : ℝ) : deriv (deriv Real.tanh) x = 0 ↔ x = 0 := by
  rw [secondDeriv_tanh x]
  have hpos : 1 - Real.tanh x ^ 2 ≠ 0 := (sub_pos.mpr (Real.tanh_sq_lt_one x)).ne'
  refine ⟨fun h ↦ (mul_eq_zero.mp h).elim (fun h1 ↦ ?_) (fun h2 ↦ absurd h2 hpos),
    by rintro rfl; simp⟩
  have ht0 : Real.tanh x = 0 := by linarith
  rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at ht0
  exact ht0.elim Real.sinh_eq_zero.mp fun hc ↦ absurd hc (Real.cosh_pos x).ne'

/-- `Real.tanh` is real-analytic everywhere on `ℝ`. -/
theorem analyticAt_tanh (x : ℝ) : AnalyticAt ℝ Real.tanh x := by
  rw [show Real.tanh = fun t ↦ Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.analyticAt_sinh.div Real.analyticAt_cosh (Real.cosh_pos x).ne'

/-- `Real.tanh ∈ \mathcal{A}^\alpha` for every `0 < α`. -/
theorem inAsymptoticClass_tanh {α : ℝ} (hα : 0 < α) : InAsymptoticClass α Real.tanh where
  diff_one x := (hasDerivAt_tanh x).differentiableAt
  diff_two x := (hasDerivAt_deriv_tanh x).differentiableAt
  bdd_secondDeriv := by
    refine ⟨8, ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only
    have := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x] : -2 * |x| ≤ 0)
    linarith [abs_secondDeriv_tanh_le x]
  bdd_weighted_secondDeriv := by
    obtain ⟨K, _, hK⟩ := rpow_mul_exp_neg_mul_bdd (p := 2 + α) (b := 2) (by linarith) (by norm_num)
    refine ⟨8 * K, ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only
    have h := mul_le_mul_of_nonneg_left (abs_secondDeriv_tanh_le x)
      (Real.rpow_nonneg (abs_nonneg x) (2 + α))
    linarith [hK |x| (abs_nonneg x)]
  analytic_at_zeros x _ := analyticAt_tanh x

/-- At `+∞`, `Real.tanh` has constant slant asymptote `1`. -/
theorem slantAsymptotePos_tanh (x : ℝ) : slantAsymptotePos Real.tanh x = 1 := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).congr fun t ↦ by simp [neg_mul]
  have hquot : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-2 * t)) / (1 + Real.exp (-2 * t)))
      atTop (𝓝 ((1 - 0) / (1 + 0))) :=
    (tendsto_const_nhds.sub hexp).div (tendsto_const_nhds.add hexp) (by norm_num)
  have ht : Tendsto Real.tanh atTop (𝓝 1) := by
    simpa using hquot.congr fun t ↦ by
      rw [Real.tanh_eq, show Real.exp t - Real.exp (-t) = Real.exp t * (1 - Real.exp (-2 * t)) by
          rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf,
        show Real.exp t + Real.exp (-t) = Real.exp t * (1 + Real.exp (-2 * t)) by
          rw [mul_add, mul_one, ← Real.exp_add]; ring_nf,
        mul_div_mul_left _ _ (Real.exp_pos t).ne']
  obtain ⟨ha, hb⟩ := slantAsymptotePos_unique zero_lt_one (inAsymptoticClass_tanh zero_lt_one)
    (a := 0) (b := 1) (by simpa using ht.sub_const 1)
  simp [slantAsymptotePos_apply, ← ha, ← hb]

/-- At `-∞`, `Real.tanh` has constant slant asymptote `-1`. -/
theorem slantAsymptoteNeg_tanh (x : ℝ) : slantAsymptoteNeg Real.tanh x = -1 := by
  have ht : Tendsto (fun u ↦ -(Real.tanh u - 1)) atTop (𝓝 0) := by
    simpa only [neg_zero] using ((tendsto_sub_slantAsymptotePos zero_lt_one
      (inAsymptoticClass_tanh zero_lt_one)).congr fun u ↦ by rw [slantAsymptotePos_tanh]).neg
  obtain ⟨ha, hb⟩ := slantAsymptoteNeg_unique zero_lt_one (inAsymptoticClass_tanh zero_lt_one)
    (a := 0) (b := -1) ((ht.comp tendsto_neg_atBot_atTop).congr fun t ↦ by
      simp only [Function.comp_apply, Real.tanh_neg]; ring)
  simp [slantAsymptoteNeg_apply, ← ha, ← hb]

end Examples

/-! ### Definition 1 Counterexamples (Infinite Zero Frontier and `κ = 0`) -/

section Counterexamples

/-- Entire real-analytic activation function `x ↦ exp (-x ^ 2) * sin x`, belonging to
`\mathcal{A}^\alpha` for every `α > 0` while having infinitely many isolated zeros of `ρ''`. -/
noncomputable def oscillatingExpSin (x : ℝ) : ℝ := Real.exp (-x ^ 2) * Real.sin x
lemma oscillatingExpSin_def : oscillatingExpSin = fun x ↦ Real.exp (-x ^ 2) * Real.sin x := rfl
@[simp, grind =] lemma oscillatingExpSin_apply (x : ℝ) :
    oscillatingExpSin x = Real.exp (-x ^ 2) * Real.sin x := rfl

/-- `oscillatingExpSin` is real-analytic everywhere on `ℝ`. -/
theorem analyticAt_oscillatingExpSin (x : ℝ) : AnalyticAt ℝ oscillatingExpSin x :=
  (AnalyticAt.rexp' (analyticAt_id.pow 2).neg).mul Real.analyticAt_sin

private lemma hasDerivAt_exp_neg_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Real.exp (-x ^ 2) * (-2 * x)) x := by
  convert (hasDerivAt_pow 2 x).fun_neg.exp using 1; ring

/-- Derivative witness for `oscillatingExpSin`. -/
theorem hasDerivAt_oscillatingExpSin (x : ℝ) :
    HasDerivAt oscillatingExpSin (Real.exp (-x ^ 2) * (Real.cos x - 2 * x * Real.sin x)) x := by
  rw [oscillatingExpSin_def]
  convert (hasDerivAt_exp_neg_sq x).fun_mul (Real.hasDerivAt_sin x) using 1; ring

/-- First derivative of `oscillatingExpSin`. -/
theorem deriv_oscillatingExpSin (x : ℝ) :
    deriv oscillatingExpSin x = Real.exp (-x ^ 2) * (Real.cos x - 2 * x * Real.sin x) :=
  (hasDerivAt_oscillatingExpSin x).deriv

/-- Second-derivative witness for `oscillatingExpSin`. -/
theorem hasDerivAt_deriv_oscillatingExpSin (x : ℝ) :
    HasDerivAt (deriv oscillatingExpSin)
      (Real.exp (-x ^ 2) * ((4 * x ^ 2 - 3) * Real.sin x - 4 * x * Real.cos x)) x := by
  rw [show deriv oscillatingExpSin = fun t ↦ Real.exp (-t ^ 2) * (Real.cos t - 2 * t * Real.sin t)
    from funext deriv_oscillatingExpSin]
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t * Real.sin t)
      (2 * Real.sin x + 2 * x * Real.cos x) x := by
    convert ((hasDerivAt_id' x).const_mul 2).fun_mul (Real.hasDerivAt_sin x) using 1; ring
  convert (hasDerivAt_exp_neg_sq x).fun_mul ((Real.hasDerivAt_cos x).fun_sub h2) using 1; ring

/-- Second derivative of `oscillatingExpSin`. -/
theorem secondDeriv_oscillatingExpSin (x : ℝ) :
    deriv (deriv oscillatingExpSin) x =
      Real.exp (-x ^ 2) * ((4 * x ^ 2 - 3) * Real.sin x - 4 * x * Real.cos x) :=
  (hasDerivAt_deriv_oscillatingExpSin x).deriv

private lemma abs_secondDeriv_oscillatingExpSin_le (x : ℝ) :
    |deriv (deriv oscillatingExpSin) x| ≤ Real.exp (-x ^ 2) * (4 * |x| ^ 2 + 4 * |x| + 3) := by
  rw [secondDeriv_oscillatingExpSin x, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h1 : |(4 * x ^ 2 - 3) * Real.sin x| ≤ 4 * |x| ^ 2 + 3 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one x) (abs_nonneg _)).trans ?_
    rw [mul_one]
    exact (abs_sub _ _).trans_eq (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow,
        abs_of_pos (by norm_num : (0 : ℝ) < 3)])
  have h2 : |4 * x * Real.cos x| ≤ 4 * |x| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (by positivity)
  linarith [abs_sub ((4 * x ^ 2 - 3) * Real.sin x) (4 * x * Real.cos x)]

private lemma rpow_weighted_secondDeriv_oscillatingExpSin_bdd {p : ℝ} (hp : 0 ≤ p) :
    BddAbove (Set.range fun x : ℝ ↦ |x| ^ p * |deriv (deriv oscillatingExpSin) x|) := by
  obtain ⟨K, _, hK⟩ := rpow_mul_exp_neg_mul_bdd (p := p + 2) (b := 1) (by linarith) zero_lt_one
  refine ⟨max 11 (11 * K), ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only
  refine (mul_le_mul_of_nonneg_left (abs_secondDeriv_oscillatingExpSin_le x)
    (Real.rpow_nonneg (abs_nonneg x) p)).trans ?_
  rcases le_or_gt |x| 1 with hx1 | hx1
  · exact (mul_le_mul (Real.rpow_le_one (abs_nonneg x) hx1 hp)
      (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
        (by nlinarith [abs_nonneg x, sq_nonneg |x|] : 4 * |x| ^ 2 + 4 * |x| + 3 ≤ 11)
        (by positivity) zero_le_one)
      (by positivity) zero_le_one).trans (by linarith [le_max_left 11 (11 * K)])
  · have hexp : Real.exp (-x ^ 2) ≤ Real.exp (-|x|) :=
      Real.exp_le_exp.mpr (by rw [← sq_abs x]; nlinarith)
    have hpow2 : |x| ^ p * |x| ^ 2 = |x| ^ (p + 2) := by
      rw [← Real.rpow_natCast |x| 2, ← Real.rpow_add (zero_lt_one.trans hx1)]; norm_cast
    calc |x| ^ p * (Real.exp (-x ^ 2) * (4 * |x| ^ 2 + 4 * |x| + 3))
        ≤ |x| ^ p * (Real.exp (-|x|) * (11 * |x| ^ 2)) := by gcongr; nlinarith [abs_nonneg x]
      _ = 11 * (|x| ^ (p + 2) * Real.exp (-1 * |x|)) := by rw [neg_one_mul, ← hpow2]; ring
      _ ≤ max 11 (11 * K) := (mul_le_mul_of_nonneg_left (hK |x| (abs_nonneg x))
          (by norm_num)).trans (le_max_right _ _)

/-- `oscillatingExpSin ∈ \mathcal{A}^\alpha` for every `0 < α`. -/
theorem inAsymptoticClass_oscillatingExpSin {α : ℝ} (hα : 0 < α) :
    InAsymptoticClass α oscillatingExpSin where
  diff_one x := (hasDerivAt_oscillatingExpSin x).differentiableAt
  diff_two x := (hasDerivAt_deriv_oscillatingExpSin x).differentiableAt
  bdd_secondDeriv := by simpa using rpow_weighted_secondDeriv_oscillatingExpSin_bdd (p := 0) le_rfl
  bdd_weighted_secondDeriv :=
    rpow_weighted_secondDeriv_oscillatingExpSin_bdd (p := 2 + α) (by linarith)
  analytic_at_zeros x _ := analyticAt_oscillatingExpSin x

/-- The zero frontier `frontier {x : ℝ | deriv (deriv oscillatingExpSin) x = 0}` is infinite. -/
theorem infinite_frontier_secondDeriv_zeros_oscillatingExpSin :
    (frontier {x : ℝ | deriv (deriv oscillatingExpSin) x = 0}).Infinite := by
  let g : ℝ → ℝ := deriv (deriv oscillatingExpSin)
  let S : Set ℝ := {x : ℝ | g x = 0}
  have hg_cont : Continuous g := by
    rw [show g = fun x ↦ Real.exp (-x ^ 2) * ((4 * x ^ 2 - 3) * Real.sin x - 4 * x * Real.cos x)
      from funext secondDeriv_oscillatingExpSin]; fun_prop
  let a : ℕ → ℝ := fun k ↦ Real.pi / 2 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)
  have ha_ge : ∀ k : ℕ, 1 < a k := fun k ↦ by
    dsimp [a]; nlinarith [Real.pi_gt_three, show (1 : ℝ) ≤ (k + 1 : ℕ) by exact_mod_cast k.succ_pos]
  have hsin : ∀ k : ℕ, Real.sin (a k) = 1 := fun k ↦ by
    simpa [a] using Real.sin_add_nat_mul_two_pi (Real.pi / 2) (k + 1)
  have hcos : ∀ k : ℕ, Real.cos (a k) = 0 := fun k ↦ by
    simpa [a] using Real.cos_add_nat_mul_two_pi (Real.pi / 2) (k + 1)
  have hga : ∀ k : ℕ, 0 < g (a k) := fun k ↦ by
    have hsq : 0 < 4 * (a k) ^ 2 - 3 := by nlinarith [ha_ge k]
    dsimp [g]; rw [secondDeriv_oscillatingExpSin, hsin k, hcos k]
    nlinarith [Real.exp_pos (-(a k) ^ 2)]
  have hgb : ∀ k : ℕ, g (a k + Real.pi) < 0 := fun k ↦ by
    have hsq : 0 < 4 * (a k + Real.pi) ^ 2 - 3 := by nlinarith [ha_ge k, Real.pi_pos]
    dsimp [g]; rw [secondDeriv_oscillatingExpSin, Real.sin_add_pi, Real.cos_add_pi, hsin k, hcos k]
    nlinarith [Real.exp_pos (-(a k + Real.pi) ^ 2)]
  let z : ℕ → ℝ := fun k ↦ sSup (S ∩ Set.Icc (a k) (a k + Real.pi))
  have hz_mem : ∀ k : ℕ, z k ∈ S ∩ Set.Icc (a k) (a k + Real.pi) := fun k ↦ by
    obtain ⟨w, hw, hgw⟩ := intermediate_value_Icc' (lt_add_of_pos_right (a k) Real.pi_pos).le
      hg_cont.continuousOn ⟨(hgb k).le, (hga k).le⟩
    exact ((isClosed_singleton.preimage hg_cont).inter isClosed_Icc).csSup_mem
      ⟨w, hgw, hw⟩ ⟨a k + Real.pi, fun _ hx ↦ hx.2.2⟩
  have hz_lt : ∀ k : ℕ, z k < a k + Real.pi := fun k ↦
    lt_of_le_of_ne (hz_mem k).2.2 fun heq ↦ (hgb k).ne (heq ▸ (hz_mem k).1)
  have hz_frontier : ∀ k : ℕ, z k ∈ frontier S := fun k ↦ by
    refine ⟨subset_closure (hz_mem k).1, fun hint ↦ ?_⟩
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (z k) hint
    let t : ℝ := min ((z k + (a k + Real.pi)) / 2) (z k + δ / 2)
    have hzt : z k < t := lt_min (by linarith [hz_lt k]) (by linarith)
    exact absurd hzt (not_lt_of_ge (le_csSup ⟨a k + Real.pi, fun _ hx ↦ hx.2.2⟩
      ⟨interior_subset (hball (Metric.mem_ball.mpr (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hzt)]
          linarith [min_le_right ((z k + (a k + Real.pi)) / 2) (z k + δ / 2)]))),
        (hz_mem k).2.1.trans hzt.le,
        (lt_of_le_of_lt (min_le_left _ _) (by linarith [hz_lt k])).le⟩))
  have hz_mono : StrictMono z := fun j k hjk ↦ by
    have ha_mono : a (j + 1) ≤ a k := by
      dsimp [a]; nlinarith [Real.pi_pos,
        show ((j + 1 + 1 : ℕ) : ℝ) ≤ (k + 1 : ℕ) by exact_mod_cast Nat.succ_le_succ hjk]
    exact lt_of_lt_of_le ((hz_lt j).trans (by dsimp [a]; push_cast; linarith [Real.pi_pos]))
      (ha_mono.trans (hz_mem k).2.1)
  exact Set.infinite_of_injective_forall_mem hz_mono.injective hz_frontier

/-- The identically zero activation lies in `\mathcal{A}^1`, realizing an empty zero frontier. -/
theorem inAsymptoticClass_zero : InAsymptoticClass 1 (fun _ : ℝ ↦ (0 : ℝ)) where
  diff_one := differentiable_const 0
  diff_two := (show deriv (fun _ : ℝ ↦ (0 : ℝ)) = 0 by ext; simp) ▸ differentiable_const 0
  bdd_secondDeriv := ⟨0, by rintro _ ⟨x, rfl⟩; simp⟩
  bdd_weighted_secondDeriv := ⟨0, by rintro _ ⟨x, rfl⟩; simp⟩
  analytic_at_zeros x _ := analyticAt_const

/-- The zero frontier of `deriv (deriv (fun _ ↦ 0))` is empty (`κ = 0`). -/
theorem frontier_secondDeriv_zeros_zero :
    frontier {x : ℝ | deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) x = 0} = ∅ := by
  rw [show {x : ℝ | deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) x = 0} = Set.univ by ext x; simp,
    frontier_univ]

end Counterexamples

end Papers.arxiv_2303_11617
