module

/- Source paper attribution (adapted work):
Title: A sequential quadratic programming method for nonsmooth stochastic optimization with
upper-C^2 objective
Authors: Jingyi Wang, Ignacio Aravena, Cosmin G. Petra
Source: arXiv:2304.04380 (v1), https://arxiv.org/abs/2304.04380
Copyright: Copyright (c) 2023 Jingyi Wang, Ignacio Aravena, Cosmin G. Petra
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2304_04380.Foundations
public import Papers.arxiv_2304_04380.ProbabilityTools

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Line Search, Multiplier Boundedness, and Step-Size Stabilization (`arXiv:2304.04380v1`)

Formalization of Lemmas 4.1–4.7 in Section 4 (`Sections_journal/Algorithm_linesearch.tex`) of
Jingyi Wang, Ignacio Aravena, and Cosmin G. Petra, *"A sequential quadratic programming method for
nonsmooth stochastic optimization with upper-$\mathcal{C}^2$ objective"* (`arXiv:2304.04380v1`):

1. **Step-size threshold properties**: positivity, upper ratio bound, monotonicity, and Borel
   measurability of `Papers.«arxiv-2304.04380».piThreshold` (`piThreshold_pos_and_le_one`,
   `piThreshold_le_ratio`, `piThreshold_mono`, `measurable_piThreshold`,
   `stronglyMeasurable_piThreshold_comp`).
2. **Objective decrease and backtracking line search** (Lemmas 4.1 and 4.2,
   `lem:sto-eqcons-f-decrease`, `lem:sto-eqcons-line-search`):
   `eqcons_obj_decrease_ge_model_drop`, `lineSearchCond_of_le_threshold`,
   `eqcons_line_search_well_defined`, and `lineSearchCond_of_mul_piThreshold`.
3. **Multiplier boundedness, direction perturbation, and penalty stabilization** (Lemmas 4.3–4.6,
   `lem:bounded-lp`, `lem:sto-eqcons-gk-norm`, `lem:sto-eqcons-dk-diff`, `lem:sto-lambda-bounded`):
   `eqcons_true_multipliers_bounded`, `eqcons_condExp_norm_subgrad_le`, `eqcons_norm_sub_dir_le`,
   `eqcons_condExp_dir_diff_le`, `eqcons_sto_multipliers_bounded_ae`,
   `eqcons_sto_multipliers_uniformly_bounded`, and
   `exists_stabilization_of_increment_penalty_update`.
4. **Step-size bounds and conditional expectations** (Lemma 4.7, `lem:sto-eqcons-beta-bounded`):
   `eqcons_step_size_bounds` and `eqcons_step_size_condExp_bounds`.
-/

public section

namespace Papers.arxiv_2304_04380

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology Gradient

/-! ### 1. Step-Size Thresholds, Objective Decrease, and Line Search (Lemmas 4.1 and 4.2) -/

section LineSearchBounds

/-- Positivity of `Papers.«arxiv-2304.04380».piThreshold`: for any parameters,
`0 < piThreshold ηβ α H θ m ≤ 1`. -/
theorem piThreshold_pos_and_le_one (ηβ α H θ : ℝ) (m : ℕ) :
    0 < piThreshold ηβ α H θ m ∧ piThreshold ηβ α H θ m ≤ 1 := by
  rw [piThreshold_def]
  split_ifs with hden
  · exact ⟨zero_lt_one, le_rfl⟩
  · have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (⌈Real.logb (1 / 2) (ηβ * α / (H * θ * (m : ℝ)))⌉) :=
      zpow_pos (by norm_num) _
    exact ⟨lt_min zero_lt_one hpow_pos, min_le_left _ _⟩

/-- Upper bound `piThreshold ηβ α H θ m ≤ ηβ * α / (H * θ * m)` whenever `H > 0, θ > 0, m > 0`. -/
theorem piThreshold_le_ratio {ηβ α H θ : ℝ} {m : ℕ}
    (hηβ : 0 < ηβ) (hα : 0 < α) (hH : 0 < H) (hθ : 0 < θ) (hm : 0 < m) :
    piThreshold ηβ α H θ m ≤ ηβ * α / (H * θ * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden_pos : 0 < H * θ * (m : ℝ) := by positivity
  have hrat_pos : 0 < ηβ * α / (H * θ * (m : ℝ)) := div_pos (mul_pos hηβ hα) hden_pos
  rw [piThreshold_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hden_pos)]
  refine (min_le_right _ _).trans ?_
  set t : ℝ := ηβ * α / (H * θ * (m : ℝ))
  set k : ℤ := ⌈Real.logb (1 / 2) t⌉
  have hle_k : Real.logb (1 / 2) t ≤ (k : ℝ) := Int.le_ceil _
  have hrpow : (1 / 2 : ℝ) ^ (k : ℝ) ≤ (1 / 2 : ℝ) ^ (Real.logb (1 / 2) t) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hle_k
  rw [Real.rpow_intCast] at hrpow
  have hlog : (1 / 2 : ℝ) ^ (Real.logb (1 / 2) t) = t :=
    Real.rpow_logb (by norm_num) (by norm_num) hrat_pos
  rwa [hlog] at hrpow

/-- Monotonicity of `Papers.«arxiv-2304.04380».piThreshold` in `α` (increasing) and `θ`
(decreasing). -/
theorem piThreshold_mono {ηβ α₁ α₂ H θ₁ θ₂ : ℝ} {m : ℕ}
    (hηβ : 0 < ηβ) (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) (hH : 0 ≤ H) (hθ₁ : 0 < θ₁) (hθ : θ₁ ≤ θ₂) :
    piThreshold ηβ α₁ H θ₂ m ≤ piThreshold ηβ α₂ H θ₁ m := by
  have hα₂ : 0 < α₂ := lt_of_lt_of_le hα₁ hα
  have hθ₂ : 0 < θ₂ := lt_of_lt_of_le hθ₁ hθ
  rw [piThreshold_def, piThreshold_def]
  rcases eq_or_lt_of_le hH with rfl | hH_pos
  · simp
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hd1 : 0 < H * θ₁ * (m : ℝ) := by positivity
  have hd2 : 0 < H * θ₂ * (m : ℝ) := by positivity
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hd2),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hd1)]
  refine min_le_min_left 1 ?_
  have hrat_le : ηβ * α₁ / (H * θ₂ * (m : ℝ)) ≤ ηβ * α₂ / (H * θ₁ * (m : ℝ)) := by
    have hnum : ηβ * α₁ ≤ ηβ * α₂ := mul_le_mul_of_nonneg_left hα hηβ.le
    have hden : H * θ₁ * (m : ℝ) ≤ H * θ₂ * (m : ℝ) := by nlinarith
    exact div_le_div₀ (by positivity) hnum hd1 hden
  have hlog_ge : Real.logb (1 / 2) (ηβ * α₂ / (H * θ₁ * (m : ℝ))) ≤
      Real.logb (1 / 2) (ηβ * α₁ / (H * θ₂ * (m : ℝ))) :=
    (Real.logb_le_logb_of_base_lt_one (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (div_pos (mul_pos hηβ hα₂) hd1) (div_pos (mul_pos hηβ hα₁) hd2)).mpr hrat_le
  have hceil_ge : ⌈Real.logb (1 / 2) (ηβ * α₂ / (H * θ₁ * (m : ℝ)))⌉ ≤
      ⌈Real.logb (1 / 2) (ηβ * α₁ / (H * θ₂ * (m : ℝ)))⌉ :=
    Int.ceil_mono hlog_ge
  have hrpow := Real.rpow_le_rpow_of_exponent_ge (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (Int.cast_le.mpr hceil_ge)
  simpa only [Real.rpow_intCast] using hrpow

/-- Borel measurability of `θ ↦ Papers.«arxiv-2304.04380».piThreshold ηβ α H θ m`. -/
theorem measurable_piThreshold (ηβ α H : ℝ) (m : ℕ) :
    Measurable (fun θ : ℝ ↦ piThreshold ηβ α H θ m) := by
  have hpi : (fun θ : ℝ ↦ piThreshold ηβ α H θ m) = fun θ : ℝ ↦
      if H * θ * (m : ℝ) ≤ 0 then 1
      else min 1 ((1 / 2 : ℝ) ^ (⌈Real.logb (1 / 2) (ηβ * α / (H * θ * (m : ℝ)))⌉)) :=
    funext fun θ ↦ piThreshold_def ηβ α H θ m
  rw [hpi]
  have hden : Measurable (fun θ : ℝ ↦ H * θ * (m : ℝ)) :=
    (measurable_const.mul measurable_id).mul measurable_const
  have hlog : Measurable (fun θ : ℝ ↦ Real.logb (1 / 2) (ηβ * α / (H * θ * (m : ℝ)))) := by
    simp only [Real.logb]
    exact (Real.measurable_log.comp (measurable_const.div hden)).div measurable_const
  have hceil : Measurable (fun θ : ℝ ↦ ⌈Real.logb (1 / 2) (ηβ * α / (H * θ * (m : ℝ)))⌉) :=
    Int.ceil_mono.measurable.comp hlog
  have hpow : Measurable (fun θ : ℝ ↦
      (1 / 2 : ℝ) ^ (⌈Real.logb (1 / 2) (ηβ * α / (H * θ * (m : ℝ)))⌉)) :=
    (measurable_of_countable fun z : ℤ ↦ (1 / 2 : ℝ) ^ z).comp hceil
  exact Measurable.ite (measurableSet_le hden measurable_const) measurable_const
    (measurable_const.min hpow)

/-- Composition of `Papers.«arxiv-2304.04380».piThreshold` with an `m₀`-strongly measurable
real-valued random variable `θBar` is `m₀`-strongly measurable. -/
theorem stronglyMeasurable_piThreshold_comp {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {ηβ α H : ℝ} {m : ℕ} {θBar : Ω → ℝ} (hθ : StronglyMeasurable[m₀] θBar) :
    StronglyMeasurable[m₀] (fun ω ↦ piThreshold ηβ α H (θBar ω) m) :=
  (Measurable.comp (measurable_piThreshold ηβ α H m) hθ.measurable).stronglyMeasurable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 4.1 (`lem:sto-eqcons-f-decrease`)**: if `r` is continuous and `ρ`-weakly concave
(upper-$C^2$), `g ∈ ∂_C r(x)`, and `ρ ≤ α`, then for any step size `β` and direction `dBar`,
`r x - r (x + β • dBar) ≥ quadModel (r x) g α 0 - quadModel (r x) g α (β • dBar)`. -/
theorem eqcons_obj_decrease_ge_model_drop [CompleteSpace E] {ρ α β : ℝ} {r : E → ℝ}
    (hr : NonsmoothOptimization.IsWeaklyConcave ρ r) (hcont : Continuous r)
    (hρα : ρ ≤ α) {x g : E} (hg : g ∈ VariationalAnalysis.clarkeGradSubdiff r x) (dBar : E) :
    quadModel (r x) g α 0 - quadModel (r x) g α (β • dBar) ≤ r x - r (x + β • dBar) := by
  have hup := upperC2_ineq hr hcont hg (x + β • dBar)
  rw [add_sub_cancel_left] at hup
  rw [quadModel_zero_sub, predDecrease_def]
  have hsq : 0 ≤ ‖β • dBar‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Sufficient step-size condition for `Papers.«arxiv-2304.04380».LineSearchCond`
(eq. 4.14 in `lem:sto-eqcons-line-search`): if `c` has `H`-Lipschitz gradients on convex `C`,
`x, x + dBar ∈ C`, `c(x) + ∇ c(x)^T dBar = 0`, `θ ≥ ‖lam‖ + γ` with `γ ≥ 0`, `ζ ∈ [0, 1]`, and
`H * θ * m * ζ ≤ ηβ * α`, then `LineSearchCond c x dBar lam θ α ηβ ζ` holds. -/
theorem lineSearchCond_of_le_threshold [CompleteSpace E] {m : ℕ} {C : Set E} {c : E → Fin m → ℝ}
    {H θ α ηβ γ ζ : ℝ} {x dBar : E} {lam : Fin m → ℝ}
    (hC : Convex ℝ C) (hc : HasLipschitzGradOn H C c)
    (hx : x ∈ C) (hxd : x + dBar ∈ C)
    (hlin : ∀ j : Fin m, c x j + ⟪∇ (fun y ↦ c y j) x, dBar⟫_ℝ = 0)
    (hθ : ‖lam‖ + γ ≤ θ) (hγ : 0 ≤ γ) (hθ_nn : 0 ≤ θ)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hstep : H * θ * (m : ℝ) * ζ ≤ ηβ * α) :
    LineSearchCond c x dBar lam θ α ηβ ζ := by
  rw [lineSearchCond_iff]
  have hxζ : x + ζ • dBar ∈ C := by
    have hmem : (1 - ζ) • x + ζ • (x + dBar) ∈ C :=
      hC hx hxd (sub_nonneg.mpr hζ1) hζ0 (sub_add_cancel _ _)
    have heq : (1 - ζ) • x + ζ • (x + dBar) = x + ζ • dBar := by module
    rwa [heq] at hmem
  have hcoord : ∀ j : Fin m,
      |c (x + ζ • dBar) j| ≤ (1 - ζ) * |c x j| + (1 / 2) * ζ ^ 2 * H * ‖dBar‖ ^ 2 := fun j ↦ by
    have hrem := abs_constraint_sub_linear_le hC hc hx hxζ j
    rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hζ0,
      mul_pow] at hrem
    have hlin_j : c x j + ζ * ⟪∇ (fun y ↦ c y j) x, dBar⟫_ℝ = (1 - ζ) * c x j := by
      have hj := hlin j
      have hgrad_eq : ⟪∇ (fun y ↦ c y j) x, dBar⟫_ℝ = -c x j := by linarith
      rw [hgrad_eq]
      ring
    have htri : |c (x + ζ • dBar) j| ≤
        |c (x + ζ • dBar) j - c x j - ζ * ⟪∇ (fun y ↦ c y j) x, dBar⟫_ℝ| +
        |c x j + ζ * ⟪∇ (fun y ↦ c y j) x, dBar⟫_ℝ| := by
      have hsum : c (x + ζ • dBar) j =
          (c (x + ζ • dBar) j - c x j - ζ * ⟪∇ (fun y ↦ c y j) x, dBar⟫_ℝ) +
          (c x j + ζ * ⟪∇ (fun y ↦ c y j) x, dBar⟫_ℝ) := by ring
      conv_lhs => rw [hsum]
      exact abs_add_le _ _
    rw [hlin_j, abs_mul, abs_of_nonneg (sub_nonneg.mpr hζ1)] at htri
    linarith
  have hl1 : l1Norm (c (x + ζ • dBar)) ≤
      (1 - ζ) * l1Norm (c x) + (1 / 2) * (m : ℝ) * ζ ^ 2 * H * ‖dBar‖ ^ 2 := by
    rw [l1Norm_def, l1Norm_def]
    calc ∑ j : Fin m, |c (x + ζ • dBar) j|
        ≤ ∑ j : Fin m, ((1 - ζ) * |c x j| + (1 / 2) * ζ ^ 2 * H * ‖dBar‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = (∑ j : Fin m, (1 - ζ) * |c x j|) +
            ∑ _j : Fin m, ((1 / 2) * ζ ^ 2 * H * ‖dBar‖ ^ 2) := Finset.sum_add_distrib
      _ = (1 - ζ) * (∑ j : Fin m, |c x j|) + (m : ℝ) * ((1 / 2) * ζ ^ 2 * H * ‖dBar‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (1 - ζ) * (∑ j : Fin m, |c x j|) + (1 / 2) * (m : ℝ) * ζ ^ 2 * H * ‖dBar‖ ^ 2 := by ring
  have hholder : ζ * |∑ j : Fin m, lam j * c x j| ≤ ζ * ‖lam‖ * l1Norm (c x) := by
    have h1 := mul_le_mul_of_nonneg_left (abs_sum_mul_le_norm_mul_l1Norm lam (c x)) hζ0
    linarith
  have hdiff : θ * l1Norm (c x) - ζ * |∑ j : Fin m, lam j * c x j| -
      θ * l1Norm (c (x + ζ • dBar)) ≥
      ζ * γ * l1Norm (c x) - (1 / 2) * θ * (m : ℝ) * ζ ^ 2 * H * ‖dBar‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hl1 hθ_nn
    have h2 : ζ * γ * l1Norm (c x) ≤ ζ * (θ - ‖lam‖) * l1Norm (c x) := by
      have hl1_nn := l1Norm_nonneg (c x)
      have hγ_le : γ ≤ θ - ‖lam‖ := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_le hζ0) hl1_nn
    linarith
  have hquad : (1 / 2) * θ * (m : ℝ) * ζ ^ 2 * H * ‖dBar‖ ^ 2 ≤
      (1 / 2) * ηβ * α * ζ * ‖dBar‖ ^ 2 := by
    have hnn : 0 ≤ (1 / 2) * ζ * ‖dBar‖ ^ 2 := by positivity
    have hprod : (1 / 2) * ζ * ‖dBar‖ ^ 2 * (H * θ * (m : ℝ) * ζ) ≤
        (1 / 2) * ζ * ‖dBar‖ ^ 2 * (ηβ * α) :=
      mul_le_mul_of_nonneg_left hstep hnn
    linarith
  have hgamma_nn : 0 ≤ ζ * γ * l1Norm (c x) := mul_nonneg (mul_nonneg hζ0 hγ) (l1Norm_nonneg _)
  linarith

/-- **Lemma 4.2 (`lem:sto-eqcons-line-search`)**: finite termination of halving backtracking line
search (`ζ = 2⁻ʲ`), lower bound `piThreshold ≤ ζ` on the first accepted halving step, and
preservation of `Papers.«arxiv-2304.04380».LineSearchCond` for any damped step `β ∈ [0, 1]`
satisfying `H * θ * m * β ≤ ηβ * α`. -/
theorem eqcons_line_search_well_defined [CompleteSpace E] {m : ℕ} {C : Set E} {c : E → Fin m → ℝ}
    {H θ α ηβ γ : ℝ} {x dBar : E} {lam : Fin m → ℝ}
    (hC : Convex ℝ C) (hc : HasLipschitzGradOn H C c)
    (hx : x ∈ C) (hxd : x + dBar ∈ C)
    (hlin : ∀ j : Fin m, c x j + ⟪∇ (fun y ↦ c y j) x, dBar⟫_ℝ = 0)
    (hθ : ‖lam‖ + γ ≤ θ) (hγ : 0 < γ) (hα : 0 < α) (hηβ : 0 < ηβ) :
    (∃ j : ℕ, LineSearchCond c x dBar lam θ α ηβ ((1 / 2 : ℝ) ^ j)) ∧
    LineSearchCond c x dBar lam θ α ηβ (piThreshold ηβ α H θ m) ∧
    (∀ j : ℕ, LineSearchCond c x dBar lam θ α ηβ ((1 / 2 : ℝ) ^ j) →
      (∀ i < j, ¬ LineSearchCond c x dBar lam θ α ηβ ((1 / 2 : ℝ) ^ i)) →
      piThreshold ηβ α H θ m ≤ (1 / 2 : ℝ) ^ j) ∧
    (∀ β : ℝ, 0 ≤ β → β ≤ 1 → H * θ * (m : ℝ) * β ≤ ηβ * α →
      LineSearchCond c x dBar lam θ α ηβ β) := by
  have hH : 0 ≤ H := (hasLipschitzGradOn_iff.mp hc).1
  have hθ_pos : 0 < θ := by linarith [norm_nonneg lam]
  have hpi_bounds := piThreshold_pos_and_le_one ηβ α H θ m
  have hpi_step : H * θ * (m : ℝ) * piThreshold ηβ α H θ m ≤ ηβ * α := by
    rcases eq_or_lt_of_le hH with rfl | hH_pos
    · simp only [zero_mul]; positivity
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [CharP.cast_eq_zero, mul_zero, zero_mul]; positivity
    have hden_pos : 0 < H * θ * (m : ℝ) := by positivity
    have hle := piThreshold_le_ratio hηβ hα hH_pos hθ_pos hm_pos
    have hmul := mul_le_mul_of_nonneg_left hle hden_pos.le
    rwa [mul_div_cancel₀ _ hden_pos.ne'] at hmul
  have hpi_cond : LineSearchCond c x dBar lam θ α ηβ (piThreshold ηβ α H θ m) :=
    lineSearchCond_of_le_threshold hC hc hx hxd hlin hθ hγ.le hθ_pos.le hpi_bounds.1.le
      hpi_bounds.2 hpi_step
  have hex_j : ∃ j : ℕ, LineSearchCond c x dBar lam θ α ηβ ((1 / 2 : ℝ) ^ j) := by
    have htend : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨j, hj⟩ := (htend.eventually (gt_mem_nhds hpi_bounds.1)).exists
    refine ⟨j, lineSearchCond_of_le_threshold hC hc hx hxd hlin hθ hγ.le hθ_pos.le
      (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) ?_⟩
    have hden_nn : 0 ≤ H * θ * (m : ℝ) :=
      mul_nonneg (mul_nonneg hH hθ_pos.le) (Nat.cast_nonneg m)
    exact (mul_le_mul_of_nonneg_left hj.le hden_nn).trans hpi_step
  have hmin_ge : ∀ j : ℕ, LineSearchCond c x dBar lam θ α ηβ ((1 / 2 : ℝ) ^ j) →
      (∀ i < j, ¬ LineSearchCond c x dBar lam θ α ηβ ((1 / 2 : ℝ) ^ i)) →
      piThreshold ηβ α H θ m ≤ (1 / 2 : ℝ) ^ j := by
    intro j _ hfirst
    rcases eq_or_lt_of_le hH with rfl | hH_pos
    · have h0 : LineSearchCond c x dBar lam θ α ηβ ((1 / 2 : ℝ) ^ 0) := by
        simpa [piThreshold_def] using hpi_cond
      cases j with
      | zero => simp [piThreshold_def]
      | succ k => exact absurd h0 (hfirst 0 (Nat.zero_lt_succ k))
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have h0 : LineSearchCond c x dBar lam θ α ηβ ((1 / 2 : ℝ) ^ 0) := by
        simpa [piThreshold_def] using hpi_cond
      cases j with
      | zero => simp [piThreshold_def]
      | succ k => exact absurd h0 (hfirst 0 (Nat.zero_lt_succ k))
    by_contra hlt
    push Not at hlt
    have hden_pos : 0 < H * θ * (m : ℝ) := by positivity
    have hpi_pow : ∃ k : ℕ, piThreshold ηβ α H θ m = (1 / 2 : ℝ) ^ k := by
      rw [piThreshold_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hden_pos)]
      set z : ℤ := ⌈Real.logb (1 / 2) (ηβ * α / (H * θ * (m : ℝ)))⌉
      by_cases hz : z ≤ 0
      · refine ⟨0, ?_⟩
        have hge1 : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ z := by
          have := Real.rpow_le_rpow_of_exponent_ge (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
            (show (z : ℝ) ≤ (0 : ℝ) by exact_mod_cast hz)
          simpa [Real.rpow_intCast] using this
        rw [min_eq_left hge1, pow_zero]
      · push Not at hz
        refine ⟨z.toNat, ?_⟩
        have hz_eq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz.le
        have hle1 : (1 / 2 : ℝ) ^ z ≤ 1 := by
          have := Real.rpow_le_rpow_of_exponent_ge (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
            (show (0 : ℝ) ≤ (z : ℝ) by exact_mod_cast hz.le)
          simpa [Real.rpow_intCast] using this
        rw [min_eq_right hle1]
        conv_lhs => rw [← hz_eq]
        exact zpow_natCast _ _
    obtain ⟨k, hk_eq⟩ := hpi_pow
    rw [hk_eq] at hlt hpi_cond
    have hk_lt_j : k < j := by
      by_contra hge
      push Not at hge
      have hpow_le : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ j :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
      linarith
    exact hfirst k hk_lt_j hpi_cond
  refine ⟨hex_j, hpi_cond, hmin_ge, fun β hβ0 hβ1 hβstep ↦
    lineSearchCond_of_le_threshold hC hc hx hxd hlin hθ hγ.le hθ_pos.le hβ0 hβ1 hβstep⟩

/-- For any `ν ∈ [0, 1]`, the damped step `ν * piThreshold ηβ α H θ m` satisfies
`Papers.«arxiv-2304.04380».LineSearchCond` under the assumptions of Lemma 4.2
(`lem:sto-eqcons-line-search`). -/
theorem lineSearchCond_of_mul_piThreshold [CompleteSpace E] {m : ℕ} {C : Set E}
    {c : E → Fin m → ℝ} {H θ α ηβ γ ν : ℝ} {x dBar : E} {lam : Fin m → ℝ}
    (hC : Convex ℝ C) (hc : HasLipschitzGradOn H C c)
    (hx : x ∈ C) (hxd : x + dBar ∈ C)
    (hlin : ∀ j : Fin m, c x j + ⟪∇ (fun y ↦ c y j) x, dBar⟫_ℝ = 0)
    (hθ : ‖lam‖ + γ ≤ θ) (hγ : 0 < γ) (hα : 0 < α) (hηβ : 0 < ηβ)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    LineSearchCond c x dBar lam θ α ηβ (ν * piThreshold ηβ α H θ m) := by
  have hH : 0 ≤ H := (hasLipschitzGradOn_iff.mp hc).1
  have hθ_pos : 0 < θ := by linarith [norm_nonneg lam]
  have hpi := piThreshold_pos_and_le_one ηβ α H θ m
  have hstep : H * θ * (m : ℝ) * (ν * piThreshold ηβ α H θ m) ≤ ηβ * α := by
    have hle1 : H * θ * (m : ℝ) * (ν * piThreshold ηβ α H θ m) ≤
        H * θ * (m : ℝ) * piThreshold ηβ α H θ m := by
      have hnn : 0 ≤ H * θ * (m : ℝ) :=
        mul_nonneg (mul_nonneg hH hθ_pos.le) (Nat.cast_nonneg m)
      have hνpi : ν * piThreshold ηβ α H θ m ≤ piThreshold ηβ α H θ m :=
        mul_le_of_le_one_left hpi.1.le hν1
      exact mul_le_mul_of_nonneg_left hνpi hnn
    refine hle1.trans ?_
    rcases eq_or_lt_of_le hH with rfl | hH_pos
    · simp only [zero_mul]; positivity
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [CharP.cast_eq_zero, mul_zero, zero_mul]; positivity
    have hden_pos : 0 < H * θ * (m : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left (piThreshold_le_ratio hηβ hα hH_pos hθ_pos hm_pos)
      hden_pos.le
    rwa [mul_div_cancel₀ _ hden_pos.ne'] at hmul
  have hprod_le1 : ν * piThreshold ηβ α H θ m ≤ 1 :=
    (mul_le_of_le_one_left hpi.1.le hν1).trans hpi.2
  exact (eqcons_line_search_well_defined hC hc hx hxd hlin hθ hγ hα hηβ).2.2.2
    (ν * piThreshold ηβ α H θ m) (mul_nonneg hν0 hpi.1.le) hprod_le1 hstep

end LineSearchBounds

/-! ### 2. Multiplier Boundedness, Direction Perturbation, and Stabilization (Lemmas 4.3–4.6) -/

section MultipliersAndPerturbation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 4.3 (`lem:bounded-lp`)**: along a sequence of iterates `{x_k}` in compact `C` with
Lipschitz objective `r`, `H`-Lipschitz smooth constraints `c`, bounded `α_k`, and true subproblem
solutions `(d_k, λ^{k+1}, v_k)` satisfying `Papers.«arxiv-2304.04380».IsEqConsSubproblemKKT`, if
subproblem LICQ (`Papers.«arxiv-2304.04380».HasSubproblemLICQ`) holds at every cluster point
`(x̄, ȳ)` of `(x_k, x_k + d_k)`, then `{λ^{k+1}}` and the monotonically updated penalty sequence
`θ_k = max(θ_{k-1}, ‖λ^{k+1}‖ + γ)` are uniformly bounded. -/
theorem eqcons_true_multipliers_bounded [FiniteDimensional ℝ E] {m : ℕ}
    {C : Set E} {r : E → ℝ} {c : E → Fin m → ℝ} {L : ℝ≥0} {H ρ ηα γ : ℝ}
    (hC : IsCompact C) (hlip : LipschitzWith L r) (hc : HasLipschitzGradOn H C c)
    {α θ : ℕ → ℝ} (hα0 : ∀ k, 0 ≤ α k) (hα_upper : ∀ k, α k ≤ ηα * ρ)
    {x g d v : ℕ → E} {lam : ℕ → Fin m → ℝ}
    (hθ_rec : ∀ k, θ (k + 1) = max (θ k) (‖lam (k + 1)‖ + γ))
    (hg_mem : ∀ k, g k ∈ VariationalAnalysis.clarkeGradSubdiff r (x k))
    (htrue : ∀ k, IsEqConsSubproblemKKT c C (x k) (g k) (α k) (d k) (lam (k + 1)) (v k))
    (hlicq : ∀ xbar ybar, MapClusterPt (xbar, ybar) atTop (fun k ↦ (x k, x k + d k)) →
      HasSubproblemLICQ c C xbar ybar) :
    (∃ lamU ≥ (0 : ℝ), ∀ k, ‖lam (k + 1)‖ ≤ lamU) ∧
    (∃ θU : ℝ, 0 < θU ∧ ∀ k, θ k ≤ θU) := by
  have htrue' : ∀ k, x k ∈ C ∧ x k + d k ∈ C ∧
      (∀ j : Fin m, c (x k) j + ⟪∇ (fun y ↦ c y j) (x k), d k⟫_ℝ = 0) ∧
      v k ∈ VariationalAnalysis.convexNormalCone C (x k + d k) ∧
      g k + α k • d k + (∑ j : Fin m, lam (k + 1) j • ∇ (fun y ↦ c y j) (x k)) + v k = 0 :=
    fun k ↦ isEqConsSubproblemKKT_iff.mp (htrue k)
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : E)
  have hR_nn : 0 ≤ R := by
    by_cases hne : C.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have hle : ‖x0‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx0
      exact (norm_nonneg x0).trans hle
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exfalso
      have := (htrue' 0).1
      rw [hne] at this
      exact this
  have hh_bdd : ∃ B : ℝ, ∀ k, ‖g k + α k • d k‖ ≤ B := by
    refine ⟨(L : ℝ) + max (ηα * ρ) 0 * (2 * R), fun k ↦ ?_⟩
    have hg_le : ‖g k‖ ≤ (L : ℝ) :=
      norm_le_of_mem_clarkeGradSubdiff_of_lipschitzWith hlip (hg_mem k)
    have hx_le : ‖x k‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (htrue' k).1
    have hxd_le : ‖x k + d k‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (htrue' k).2.1
    have hd_le : ‖d k‖ ≤ 2 * R := by
      have hsub : d k = (x k + d k) - x k := by abel
      rw [hsub]
      exact (norm_sub_le _ _).trans (by linarith)
    calc ‖g k + α k • d k‖ ≤ ‖g k‖ + ‖α k • d k‖ := norm_add_le _ _
      _ = ‖g k‖ + α k * ‖d k‖ := by rw [norm_smul, Real.norm_of_nonneg (hα0 k)]
      _ ≤ (L : ℝ) + max (ηα * ρ) 0 * (2 * R) := by
          have h1 : α k * ‖d k‖ ≤ max (ηα * ρ) 0 * (2 * R) :=
            mul_le_mul ((hα_upper k).trans (le_max_left _ _)) hd_le (norm_nonneg _)
              (le_max_right _ _)
          linarith
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_multipliers_of_subproblemLICQ hC hc.continuousOn_gradient
    (x := x) (y := fun k ↦ x k + d k) (h := fun k ↦ g k + α k • d k) (v := v)
    (lam := fun k ↦ lam (k + 1)) (fun k ↦ (htrue' k).1) (fun k ↦ (htrue' k).2.1) hh_bdd
    (fun k ↦ (htrue' k).2.2.2.1) (fun k ↦ (htrue' k).2.2.2.2) hlicq
  refine ⟨⟨M, hM_nn, fun k ↦ (hM k).1⟩, ?_⟩
  let θU : ℝ := max 1 (max (θ 0) (M + γ))
  refine ⟨θU, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun k ↦ ?_⟩
  induction k with
  | zero => exact (le_max_left _ _).trans (le_max_right _ _)
  | succ k ih =>
    rw [hθ_rec k]
    refine max_le ih ?_
    have hlam_le : ‖lam (k + 1)‖ + γ ≤ M + γ := by linarith [(hM k).1]
    exact hlam_le.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Pointwise direction perturbation bound for equality-constrained subproblems
(eqs. 4.18–4.24 in `lem:sto-eqcons-dk-diff`): if `(dBar, lamBar, vBar)` and `(d, lam, v)` satisfy
`Papers.«arxiv-2304.04380».IsEqConsSubproblemKKT` at `(x, α)` with `0 < α`, then
`‖dBar - d‖ ≤ α⁻¹ * ‖gBar - g‖` and `⟪gBar - g, dBar - d⟫_ℝ ≤ 0`. -/
theorem eqcons_norm_sub_dir_le [CompleteSpace E] {m : ℕ} {c : E → Fin m → ℝ} {C : Set E}
    {x g gBar d dBar v vBar : E} {lam lamBar : Fin m → ℝ} {α : ℝ} (hα : 0 < α)
    (hsto : IsEqConsSubproblemKKT c C x gBar α dBar lamBar vBar)
    (htrue : IsEqConsSubproblemKKT c C x g α d lam v) :
    ‖dBar - d‖ ≤ α⁻¹ * ‖gBar - g‖ ∧ ⟪gBar - g, dBar - d⟫_ℝ ≤ 0 := by
  rw [isEqConsSubproblemKKT_iff] at hsto htrue
  have hsub : (gBar - g) + α • (dBar - d) +
      (∑ j : Fin m, (lamBar j - lam j) • ∇ (fun y ↦ c y j) x) + (vBar - v) = 0 := by
    have h1 := hsto.2.2.2.2
    have h2 := htrue.2.2.2.2
    have hsum_sub : (∑ j : Fin m, lamBar j • ∇ (fun y ↦ c y j) x) -
        (∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x) =
        ∑ j : Fin m, (lamBar j - lam j) • ∇ (fun y ↦ c y j) x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_smul]
    calc (gBar - g) + α • (dBar - d) +
            (∑ j : Fin m, (lamBar j - lam j) • ∇ (fun y ↦ c y j) x) + (vBar - v)
        = (gBar + α • dBar + (∑ j : Fin m, lamBar j • ∇ (fun y ↦ c y j) x) + vBar) -
          (g + α • d + (∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x) + v) := by
            rw [← hsum_sub]; module
      _ = 0 - 0 := by rw [h1, h2]
      _ = 0 := sub_self 0
  have hlin_orth : ⟪∑ j : Fin m, (lamBar j - lam j) • ∇ (fun y ↦ c y j) x, dBar - d⟫_ℝ = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [real_inner_smul_left, inner_sub_right]
    have h1 := hsto.2.2.1 j
    have h2 := htrue.2.2.1 j
    have heq : ⟪∇ (fun y ↦ c y j) x, dBar⟫_ℝ - ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ = 0 := by linarith
    rw [heq, mul_zero]
  have hdot : ⟪gBar - g, dBar - d⟫_ℝ + α * ‖dBar - d‖ ^ 2 + ⟪vBar - v, dBar - d⟫_ℝ = 0 := by
    have h0 := congrArg (fun z ↦ ⟪z, dBar - d⟫_ℝ) hsub
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      inner_zero_left, hlin_orth, add_zero] at h0
    exact h0
  have hmono : 0 ≤ ⟪vBar - v, dBar - d⟫_ℝ := by
    have hm := inner_sub_nonneg_of_mem_convexNormalCone hsto.2.2.2.1 htrue.2.2.2.1
    have hdiff : (x + dBar) - (x + d) = dBar - d := by abel
    rwa [hdiff] at hm
  have hineq : α * ‖dBar - d‖ ^ 2 ≤ -⟪gBar - g, dBar - d⟫_ℝ := by linarith
  have hcs : -⟪gBar - g, dBar - d⟫_ℝ ≤ ‖gBar - g‖ * ‖dBar - d‖ := by
    have h1 := abs_real_inner_le_norm (gBar - g) (dBar - d)
    linarith [neg_le_abs ⟪gBar - g, dBar - d⟫_ℝ]
  have hnonpos : ⟪gBar - g, dBar - d⟫_ℝ ≤ 0 := by nlinarith [sq_nonneg ‖dBar - d‖]
  refine ⟨?_, hnonpos⟩
  by_cases h0 : ‖dBar - d‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖dBar - d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hmul : α * ‖dBar - d‖ ≤ ‖gBar - g‖ := by
      have hle : α * ‖dBar - d‖ ^ 2 ≤ ‖gBar - g‖ * ‖dBar - d‖ := hineq.trans hcs
      nlinarith
    rw [inv_mul_eq_div, le_div_iff₀' hα]
    exact hmul

omit [InnerProductSpace ℝ E] in
/-- **Lemma 4.4 (`lem:sto-eqcons-gk-norm`)**: conditional `L¹` subgradient bound
`μ[‖gBar - g‖ | m₀] ≤ᵐ[μ] √M` for Algorithm 2. -/
theorem eqcons_condExp_norm_subgrad_le {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (hm : m₀ ≤ mΩ) [IsFiniteMeasure μ]
    {gBar g : Ω → E} {M : Ω → ℝ}
    (hint1 : Integrable (fun ω ↦ ‖gBar ω - g ω‖) μ)
    (hint2 : Integrable (fun ω ↦ ‖gBar ω - g ω‖ ^ 2) μ)
    (hvar : μ[fun ω ↦ ‖gBar ω - g ω‖ ^ 2 | m₀] ≤ᵐ[μ] M) :
    μ[fun ω ↦ ‖gBar ω - g ω‖ | m₀] ≤ᵐ[μ] fun ω ↦ Real.sqrt (M ω) :=
  ae_condExp_norm_le_sqrt hm hint1 hint2 hvar

/-- **Lemma 4.5 (`lem:sto-eqcons-dk-diff`)**: conditional `L¹` and `L²` direction variance bounds
for Algorithm 2 (for an arbitrary `m₀`-measurable variance bound `M : Ω → ℝ`, supporting both
Section 4 deterministic `M_k` and Section 5 adaptive `η α_k ‖d_k‖^2`). -/
theorem eqcons_condExp_dir_diff_le [CompleteSpace E] {m : ℕ}
    {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (hm : m₀ ≤ mΩ) [IsFiniteMeasure μ]
    {c : E → Fin m → ℝ} {C : Set E} {α : ℝ} (hα : 0 < α) {M : Ω → ℝ}
    {x g gBar d dBar v vBar : Ω → E} {lam lamBar : Ω → Fin m → ℝ}
    (hsto : ∀ᵐ ω ∂μ, IsEqConsSubproblemKKT c C (x ω) (gBar ω) α (dBar ω) (lamBar ω) (vBar ω))
    (htrue : ∀ᵐ ω ∂μ, IsEqConsSubproblemKKT c C (x ω) (g ω) α (d ω) (lam ω) (v ω))
    (hg1 : Integrable (fun ω ↦ ‖gBar ω - g ω‖) μ)
    (hg2 : Integrable (fun ω ↦ ‖gBar ω - g ω‖ ^ 2) μ)
    (hd1 : Integrable (fun ω ↦ ‖dBar ω - d ω‖) μ)
    (hd2 : Integrable (fun ω ↦ ‖dBar ω - d ω‖ ^ 2) μ)
    (hvar : μ[fun ω ↦ ‖gBar ω - g ω‖ ^ 2 | m₀] ≤ᵐ[μ] M) :
    (μ[fun ω ↦ ‖dBar ω - d ω‖ | m₀] ≤ᵐ[μ] fun ω ↦ α⁻¹ * Real.sqrt (M ω)) ∧
    (μ[fun ω ↦ ‖dBar ω - d ω‖ ^ 2 | m₀] ≤ᵐ[μ] fun ω ↦ (α ^ 2)⁻¹ * M ω) := by
  have hpt1 : (fun ω ↦ ‖dBar ω - d ω‖) ≤ᵐ[μ] fun ω ↦ α⁻¹ * ‖gBar ω - g ω‖ := by
    filter_upwards [hsto, htrue] with ω hs ht
    exact (eqcons_norm_sub_dir_le hα hs ht).1
  have hpt2 : (fun ω ↦ ‖dBar ω - d ω‖ ^ 2) ≤ᵐ[μ] fun ω ↦ (α ^ 2)⁻¹ * ‖gBar ω - g ω‖ ^ 2 := by
    filter_upwards [hpt1] with ω hle
    have hsq : ‖dBar ω - d ω‖ ^ 2 ≤ (α⁻¹ * ‖gBar ω - g ω‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    simpa [mul_pow, inv_pow] using hsq
  have hmono1 : μ[fun ω ↦ ‖dBar ω - d ω‖ | m₀] ≤ᵐ[μ] μ[fun ω ↦ α⁻¹ * ‖gBar ω - g ω‖ | m₀] :=
    condExp_mono hd1 (hg1.const_mul α⁻¹) hpt1
  have hsmul1 : μ[fun ω ↦ α⁻¹ * ‖gBar ω - g ω‖ | m₀] =ᵐ[μ]
      α⁻¹ • μ[fun ω ↦ ‖gBar ω - g ω‖ | m₀] :=
    condExp_smul α⁻¹ (fun ω ↦ ‖gBar ω - g ω‖) m₀
  have hnorm_g := eqcons_condExp_norm_subgrad_le hm hg1 hg2 hvar
  have h1 : μ[fun ω ↦ ‖dBar ω - d ω‖ | m₀] ≤ᵐ[μ] fun ω ↦ α⁻¹ * Real.sqrt (M ω) := by
    filter_upwards [hmono1, hsmul1, hnorm_g] with ω hm1 hs1 hng
    simp only [Pi.smul_apply, smul_eq_mul] at hs1
    exact hm1.trans (hs1.le.trans (mul_le_mul_of_nonneg_left hng (inv_nonneg.mpr hα.le)))
  have hmono2 : μ[fun ω ↦ ‖dBar ω - d ω‖ ^ 2 | m₀] ≤ᵐ[μ]
      μ[fun ω ↦ (α ^ 2)⁻¹ * ‖gBar ω - g ω‖ ^ 2 | m₀] :=
    condExp_mono hd2 (hg2.const_mul (α ^ 2)⁻¹) hpt2
  have hsmul2 : μ[fun ω ↦ (α ^ 2)⁻¹ * ‖gBar ω - g ω‖ ^ 2 | m₀] =ᵐ[μ]
      (α ^ 2)⁻¹ • μ[fun ω ↦ ‖gBar ω - g ω‖ ^ 2 | m₀] :=
    condExp_smul (α ^ 2)⁻¹ (fun ω ↦ ‖gBar ω - g ω‖ ^ 2) m₀
  have h2 : μ[fun ω ↦ ‖dBar ω - d ω‖ ^ 2 | m₀] ≤ᵐ[μ] fun ω ↦ (α ^ 2)⁻¹ * M ω := by
    filter_upwards [hmono2, hsmul2, hvar] with ω hm2 hs2 hv
    simp only [Pi.smul_apply, smul_eq_mul] at hs2
    exact hm2.trans (hs2.le.trans (mul_le_mul_of_nonneg_left hv (by positivity)))
  exact ⟨h1, h2⟩

/-- **Lemma 4.6 (`lem:sto-lambda-bounded`)** (sample-path cluster-point version): under almost-sure
pathwise boundedness of `gBar_k` and almost-sure subproblem LICQ at cluster points of
`(x_k, x_k + dBar_k)`, with probability 1 the stochastic Lagrange multipliers `{lamBar^{k+1}}` and
penalty parameters `{θBar_k}` are bounded. -/
theorem eqcons_sto_multipliers_bounded_ae [FiniteDimensional ℝ E] {m : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {C : Set E} {c : E → Fin m → ℝ} {H ρ ηα γ : ℝ}
    (hC : IsCompact C) (hc : HasLipschitzGradOn H C c)
    {α : ℕ → ℝ} (hα0 : ∀ k, 0 ≤ α k) (hα_upper : ∀ k, α k ≤ ηα * ρ)
    {x gBar dBar vBar : ℕ → Ω → E} {lamBar : ℕ → Ω → Fin m → ℝ} {θBar : ℕ → Ω → ℝ}
    (hθ_rec : ∀ k, ∀ᵐ ω ∂μ, θBar (k + 1) ω = max (θBar k ω) (‖lamBar (k + 1) ω‖ + γ))
    (hgBar_bdd : ∀ᵐ ω ∂μ, ∃ Mg : ℝ, ∀ k, ‖gBar k ω‖ ≤ Mg)
    (hsto : ∀ k, ∀ᵐ ω ∂μ,
      IsEqConsSubproblemKKT c C (x k ω) (gBar k ω) (α k) (dBar k ω) (lamBar (k + 1) ω) (vBar k ω))
    (hlicq : ∀ᵐ ω ∂μ, ∀ xbar ybar,
      MapClusterPt (xbar, ybar) atTop (fun k ↦ (x k ω, x k ω + dBar k ω)) →
      HasSubproblemLICQ c C xbar ybar) :
    ∀ᵐ ω ∂μ, (∃ lamU ≥ (0 : ℝ), ∀ k, ‖lamBar (k + 1) ω‖ ≤ lamU) ∧
      (∃ θU > (0 : ℝ), ∀ k, θBar k ω ≤ θU) := by
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : E)
  filter_upwards [hgBar_bdd, ae_all_iff.mpr hsto, ae_all_iff.mpr hθ_rec, hlicq] with
    ω ⟨Mg, hMg⟩ hsto_ω hθ_ω hlicq_ω
  have hsto_ω' : ∀ k, x k ω ∈ C ∧ x k ω + dBar k ω ∈ C ∧
      (∀ j : Fin m, c (x k ω) j + ⟪∇ (fun y ↦ c y j) (x k ω), dBar k ω⟫_ℝ = 0) ∧
      vBar k ω ∈ VariationalAnalysis.convexNormalCone C (x k ω + dBar k ω) ∧
      gBar k ω + α k • dBar k ω +
        (∑ j : Fin m, lamBar (k + 1) ω j • ∇ (fun y ↦ c y j) (x k ω)) + vBar k ω = 0 :=
    fun k ↦ isEqConsSubproblemKKT_iff.mp (hsto_ω k)
  have hR_nn : 0 ≤ R := by
    have hle : ‖x 0 ω‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (hsto_ω' 0).1
    exact (norm_nonneg _).trans hle
  have hh_bdd : ∃ B : ℝ, ∀ k, ‖gBar k ω + α k • dBar k ω‖ ≤ B := by
    refine ⟨Mg + max (ηα * ρ) 0 * (2 * R), fun k ↦ ?_⟩
    have hx_le : ‖x k ω‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (hsto_ω' k).1
    have hxd_le : ‖x k ω + dBar k ω‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (hsto_ω' k).2.1
    have hd_le : ‖dBar k ω‖ ≤ 2 * R := by
      have hsub : dBar k ω = (x k ω + dBar k ω) - x k ω := by abel
      rw [hsub]
      exact (norm_sub_le _ _).trans (by linarith)
    calc ‖gBar k ω + α k • dBar k ω‖ ≤ ‖gBar k ω‖ + ‖α k • dBar k ω‖ := norm_add_le _ _
      _ = ‖gBar k ω‖ + α k * ‖dBar k ω‖ := by rw [norm_smul, Real.norm_of_nonneg (hα0 k)]
      _ ≤ Mg + max (ηα * ρ) 0 * (2 * R) := by
          have h1 : α k * ‖dBar k ω‖ ≤ max (ηα * ρ) 0 * (2 * R) :=
            mul_le_mul ((hα_upper k).trans (le_max_left _ _)) hd_le (norm_nonneg _)
              (le_max_right _ _)
          linarith [hMg k]
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_multipliers_of_subproblemLICQ hC hc.continuousOn_gradient
    (x := fun k ↦ x k ω) (y := fun k ↦ x k ω + dBar k ω)
    (h := fun k ↦ gBar k ω + α k • dBar k ω) (v := fun k ↦ vBar k ω)
    (lam := fun k ↦ lamBar (k + 1) ω)
    (fun k ↦ (hsto_ω' k).1) (fun k ↦ (hsto_ω' k).2.1) hh_bdd
    (fun k ↦ (hsto_ω' k).2.2.2.1) (fun k ↦ (hsto_ω' k).2.2.2.2) hlicq_ω
  refine ⟨⟨M, hM_nn, fun k ↦ (hM k).1⟩, ?_⟩
  let θU : ℝ := max 1 (max (θBar 0 ω) (M + γ))
  refine ⟨θU, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun k ↦ ?_⟩
  induction k with
  | zero => exact (le_max_left _ _).trans (le_max_right _ _)
  | succ k ih =>
    rw [hθ_ω k]
    refine max_le ih ?_
    have hlam_le : ‖lamBar (k + 1) ω‖ + γ ≤ M + γ := by linarith [(hM k).1]
    exact hlam_le.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- **Lemma 4.6 (`lem:sto-lambda-bounded`)** (deterministic uniform bound across iterations and
almost-sure outcomes): under uniform essential boundedness `‖gBar_k‖ ≤ Mg` a.e., bounded initial
penalty `θBar_0 ≤ θ₀Max` a.e., and subproblem LICQ (`Papers.«arxiv-2304.04380».HasSubproblemLICQ`)
on linearized-feasible pairs in `C × C`, there exist deterministic constants `lamU ≥ 0` and
`θU ≥ θ₀ > 0` such that `‖lamBar_{k+1}‖ ≤ lamU` and `θBar_k ≤ θU` a.e. for every `k`. -/
theorem eqcons_sto_multipliers_uniformly_bounded [FiniteDimensional ℝ E] {m : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {C : Set E} {c : E → Fin m → ℝ} {H ρ ηα γ θ₀ θ₀Max Mg : ℝ}
    (hC : IsCompact C) (hc : HasLipschitzGradOn H C c) (hθ₀ : 0 < θ₀)
    {α : ℕ → ℝ} (hα0 : ∀ k, 0 ≤ α k) (hα_upper : ∀ k, α k ≤ ηα * ρ)
    {x gBar dBar vBar : ℕ → Ω → E} {lamBar : ℕ → Ω → Fin m → ℝ} {θBar : ℕ → Ω → ℝ}
    (hθ0_hi : ∀ᵐ ω ∂μ, θBar 0 ω ≤ θ₀Max)
    (hθ_rec : ∀ k, ∀ᵐ ω ∂μ, θBar (k + 1) ω = max (θBar k ω) (‖lamBar (k + 1) ω‖ + γ))
    (hgBar_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖gBar k ω‖ ≤ Mg)
    (hsto : ∀ k, ∀ᵐ ω ∂μ,
      IsEqConsSubproblemKKT c C (x k ω) (gBar k ω) (α k) (dBar k ω) (lamBar (k + 1) ω)
        (vBar k ω))
    (hlicq : ∀ x ∈ C, ∀ y ∈ C,
      (∀ j : Fin m, c x j + ⟪∇ (fun z ↦ c z j) x, y - x⟫_ℝ = 0) →
      HasSubproblemLICQ c C x y) :
    (∃ lamU ≥ (0 : ℝ), ∀ k, ∀ᵐ ω ∂μ, ‖lamBar (k + 1) ω‖ ≤ lamU) ∧
    (∃ θU : ℝ, θ₀ ≤ θU ∧ 0 < θU ∧ ∀ k, ∀ᵐ ω ∂μ, θBar k ω ≤ θU) := by
  by_cases hne : C.Nonempty
  · obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : E)
    have hR_nn : 0 ≤ R := by
      obtain ⟨x0, hx0⟩ := hne
      have hle : ‖x0‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx0
      exact (norm_nonneg x0).trans hle
    let B : ℝ := max Mg 0 + max (ηα * ρ) 0 * (2 * R)
    obtain ⟨M, hM_nn, hM⟩ := exists_uniform_bound_multipliers_of_subproblemLICQ_on_feasible
      hC hc (B := B) hlicq
    have hlam_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖lamBar (k + 1) ω‖ ≤ M := by
      intro k
      filter_upwards [hgBar_bdd k, hsto k] with ω hMg_k hkkt
      rw [isEqConsSubproblemKKT_iff] at hkkt
      have hx_le : ‖x k ω‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hkkt.1
      have hxd_le : ‖x k ω + dBar k ω‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hkkt.2.1
      have hd_le : ‖dBar k ω‖ ≤ 2 * R := by
        have hsub : dBar k ω = (x k ω + dBar k ω) - x k ω := by abel
        rw [hsub]
        exact (norm_sub_le _ _).trans (by linarith)
      have hh_le : ‖gBar k ω + α k • dBar k ω‖ ≤ B := by
        calc ‖gBar k ω + α k • dBar k ω‖
            ≤ ‖gBar k ω‖ + ‖α k • dBar k ω‖ := norm_add_le _ _
          _ = ‖gBar k ω‖ + α k * ‖dBar k ω‖ := by rw [norm_smul, Real.norm_of_nonneg (hα0 k)]
          _ ≤ B := by
              have h1 : α k * ‖dBar k ω‖ ≤ max (ηα * ρ) 0 * (2 * R) :=
                mul_le_mul ((hα_upper k).trans (le_max_left _ _)) hd_le (norm_nonneg _)
                  (le_max_right _ _)
              have h2 : ‖gBar k ω‖ ≤ max Mg 0 := hMg_k.trans (le_max_left _ _)
              dsimp only [B]
              linarith
      have hlin : ∀ j : Fin m, c (x k ω) j +
          ⟪∇ (fun z ↦ c z j) (x k ω), (x k ω + dBar k ω) - x k ω⟫_ℝ = 0 := by
        intro j
        simpa [add_sub_cancel_left] using hkkt.2.2.1 j
      have hstat : (gBar k ω + α k • dBar k ω) +
          (∑ j : Fin m, lamBar (k + 1) ω j • ∇ (fun z ↦ c z j) (x k ω)) + vBar k ω = 0 := by
        simpa [add_assoc] using hkkt.2.2.2.2
      exact (hM (x k ω) hkkt.1 (x k ω + dBar k ω) hkkt.2.1 hlin
        (gBar k ω + α k • dBar k ω) (vBar k ω) (lamBar (k + 1) ω) hh_le
        hkkt.2.2.2.1 hstat).1
    refine ⟨⟨M, hM_nn, hlam_bdd⟩, ?_⟩
    let θU : ℝ := max θ₀ (max θ₀Max (M + γ))
    refine ⟨θU, le_max_left _ _, lt_of_lt_of_le hθ₀ (le_max_left _ _), fun k ↦ ?_⟩
    induction k with
    | zero =>
      filter_upwards [hθ0_hi] with ω h0
      exact h0.trans ((le_max_left _ _).trans (le_max_right _ _))
    | succ k ih =>
      filter_upwards [ih, hθ_rec k, hlam_bdd k] with ω hθk hrec hlam
      rw [hrec]
      refine max_le hθk ?_
      have hlam_le : ‖lamBar (k + 1) ω‖ + γ ≤ M + γ := by linarith
      exact hlam_le.trans ((le_max_right _ _).trans (le_max_right _ _))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hempty : ∀ᵐ ω ∂μ, False := by
      filter_upwards [hsto 0] with ω h0
      rw [isEqConsSubproblemKKT_iff] at h0
      have hx0 := h0.1
      rw [hne] at hx0
      exact hx0
    let θU : ℝ := max θ₀ 1
    refine ⟨⟨0, le_rfl, fun k ↦ ?_⟩,
      ⟨θU, le_max_left _ _, lt_of_lt_of_le hθ₀ (le_max_left _ _), fun k ↦ ?_⟩⟩
    · filter_upwards [hempty] with ω hfalse
      exact hfalse.elim
    · filter_upwards [hempty] with ω hfalse
      exact hfalse.elim

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- **Finite stabilization of the increment-guarded penalty update** (Section 4, eq. 4.3):
if `θ_{k+1} = θ_k` whenever `‖λ_{k+1}‖ + γ ≤ θ_k` and `θ_{k+1} = max(θ_k + δ, ‖λ_{k+1}‖ + γ)`
otherwise with `δ > 0`, and `θ_k ≤ θU` for all `k`, then `θ_k` eventually stabilizes. -/
theorem exists_stabilization_of_increment_penalty_update {m : ℕ}
    {θ : ℕ → ℝ} {lam : ℕ → Fin m → ℝ} {γ δ θU : ℝ}
    (hδ : 0 < δ) (hθ_upper : ∀ k, θ k ≤ θU)
    (hθ_rec : ∀ k, θ (k + 1) =
      if ‖lam (k + 1)‖ + γ ≤ θ k then θ k else max (θ k + δ) (‖lam (k + 1)‖ + γ)) :
    ∃ N : ℕ, ∀ k ≥ N, θ k = θ N := by
  have hstep_le : ∀ k, θ k ≤ θ (k + 1) := by
    intro k
    rw [hθ_rec k]
    split_ifs with hcond
    · exact le_rfl
    · exact le_trans (by linarith) (le_max_left _ _)
  have hmono : Monotone θ := monotone_nat_of_le_succ hstep_le
  by_contra hnot
  push Not at hnot
  have hjump : ∀ n : ℕ, ∃ k : ℕ, θ 0 + (n : ℝ) * δ ≤ θ k := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨k₀, hk₀⟩ := ih
      obtain ⟨k₁, hk₁_ge, hk₁_ne⟩ := hnot k₀
      have hex_step : ∃ j : ℕ, k₀ ≤ j ∧ ¬ (‖lam (j + 1)‖ + γ ≤ θ j) := by
        by_contra hall
        push Not at hall
        have hconst : ∀ d : ℕ, θ (k₀ + d) = θ k₀ := by
          intro d
          induction d with
          | zero => simp
          | succ d ihd =>
            rw [← Nat.add_assoc, hθ_rec (k₀ + d),
              ite_eq_left_iff.mpr fun hnot_cond ↦
                absurd (hall (k₀ + d) (Nat.le_add_right k₀ d)) hnot_cond, ihd]
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk₁_ge
        exact hk₁_ne (hconst d)
      obtain ⟨j, hk₀_le_j, hnot_cond⟩ := hex_step
      refine ⟨j + 1, ?_⟩
      have hinc : θ j + δ ≤ θ (j + 1) := by
        rw [hθ_rec j, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_cond]
        exact le_max_left _ _
      have hθ_le : θ k₀ ≤ θ j := hmono hk₀_le_j
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((θU - θ 0) / δ)
  obtain ⟨k, hk⟩ := hjump n
  have hmul : θU - θ 0 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
  linarith [hθ_upper k]

end MultipliersAndPerturbation

/-! ### 3. Step-Size Bounds and Conditional Expectations (Lemma 4.7) -/

section StepSizeBounds

variable {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Lemma 4.7 (`lem:sto-eqcons-beta-bounded`)** (Parts 1 and 2): if `ζBar_k ≥ piThreshold_k` and
`βBar_k = min (ν_k * ζBar_k) (ν_k * (piThreshold_k + μ_k))` with `ν_k > 0`, `μ_k ≥ 0`,
`α_0 ≤ α_k ≤ ηα ρ`, and `0 < θ₀ ≤ θBar_k ≤ θU`, then:
1. `ν_k * piThreshold_k ≤ βBar_k ≤ ν_k * (piThreshold_k + μ_k)`,
2. `0 < π_l ≤ piThreshold_k ≤ π_u ≤ 1` with `π_l = piThreshold ηβ (α 0) H θU m` and
   `π_u = piThreshold ηβ (ηα * ρ) H θ₀ m`. -/
theorem eqcons_step_size_bounds {m : ℕ} {ηβ H ρ ηα θ₀ θU : ℝ}
    (hηβ : 0 < ηβ) (hH : 0 ≤ H) (hθ₀ : 0 < θ₀) (hθU : θ₀ ≤ θU)
    {α ν mu : ℕ → ℝ} (hα0 : 0 < α 0) (hα_mono : Monotone α) (hα_upper : ∀ k, α k ≤ ηα * ρ)
    (hν_pos : ∀ k, 0 < ν k) (hmu_nn : ∀ k, 0 ≤ mu k)
    {θBar ζBar βBar : ℕ → Ω → ℝ}
    (hθ_lo : ∀ k, ∀ᵐ ω ∂μ, θ₀ ≤ θBar k ω)
    (hθ_hi : ∀ k, ∀ᵐ ω ∂μ, θBar k ω ≤ θU)
    (hζ_ge : ∀ k, ∀ᵐ ω ∂μ, piThreshold ηβ (α k) H (θBar k ω) m ≤ ζBar k ω)
    (hβ_def : ∀ k ω, βBar k ω =
      min (ν k * ζBar k ω) (ν k * (piThreshold ηβ (α k) H (θBar k ω) m + mu k))) :
    let πl : ℝ := piThreshold ηβ (α 0) H θU m
    let πu : ℝ := piThreshold ηβ (ηα * ρ) H θ₀ m
    (0 < πl ∧ πl ≤ πu ∧ πu ≤ 1) ∧
    (∀ k, ∀ᵐ ω ∂μ,
      ν k * piThreshold ηβ (α k) H (θBar k ω) m ≤ βBar k ω ∧
      βBar k ω ≤ ν k * (piThreshold ηβ (α k) H (θBar k ω) m + mu k) ∧
      πl ≤ piThreshold ηβ (α k) H (θBar k ω) m ∧
      piThreshold ηβ (α k) H (θBar k ω) m ≤ πu) := by
  have hα_upper0 : α 0 ≤ ηα * ρ := hα_upper 0
  have hπl_pos := (piThreshold_pos_and_le_one ηβ (α 0) H θU m).1
  have hπu_le1 := (piThreshold_pos_and_le_one ηβ (ηα * ρ) H θ₀ m).2
  have hπl_le_πu : piThreshold ηβ (α 0) H θU m ≤ piThreshold ηβ (ηα * ρ) H θ₀ m :=
    piThreshold_mono hηβ hα0 hα_upper0 hH hθ₀ hθU
  refine ⟨⟨hπl_pos, hπl_le_πu, hπu_le1⟩, fun k ↦ ?_⟩
  filter_upwards [hθ_lo k, hθ_hi k, hζ_ge k] with ω hlo hhi hζ
  have hθk_pos : 0 < θBar k ω := lt_of_lt_of_le hθ₀ hlo
  have hαk_pos : 0 < α k := lt_of_lt_of_le hα0 (hα_mono (Nat.zero_le k))
  have hpi_lo : piThreshold ηβ (α 0) H θU m ≤ piThreshold ηβ (α k) H (θBar k ω) m :=
    piThreshold_mono hηβ hα0 (hα_mono (Nat.zero_le k)) hH hθk_pos hhi
  have hpi_hi : piThreshold ηβ (α k) H (θBar k ω) m ≤ piThreshold ηβ (ηα * ρ) H θ₀ m :=
    piThreshold_mono hηβ hαk_pos (hα_upper k) hH hθ₀ hlo
  rw [hβ_def k ω]
  refine ⟨le_min (mul_le_mul_of_nonneg_left hζ (hν_pos k).le)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hmu_nn k)) (hν_pos k).le),
    min_le_right _ _, hpi_lo, hpi_hi⟩

/-- **Lemma 4.7 (`lem:sto-eqcons-beta-bounded`)** (Part 3): whenever `θBar` is `m₀`-strongly
measurable (for example, once the penalty parameter stabilizes for `k > N`),
`πBar ω = piThreshold ηβ α H (θBar ω) m` is `m₀`-strongly measurable with `μ[πBar | m₀] = πBar`,
and `ν * πBar ≤ᵐ[μ] μ[βBar | m₀] ≤ᵐ[μ] ν * (πBar + mu)`. -/
theorem eqcons_step_size_condExp_bounds {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m₀ ≤ mΩ) [IsFiniteMeasure μ]
    {m : ℕ} {ηβ α H ν mu : ℝ} (hν : 0 < ν) (hmu : 0 ≤ mu)
    {θBar βBar : Ω → ℝ}
    (hθ_meas : StronglyMeasurable[m₀] θBar)
    (hβ_int : Integrable βBar μ)
    (hβ_lo : (fun ω ↦ ν * piThreshold ηβ α H (θBar ω) m) ≤ᵐ[μ] βBar)
    (hβ_hi : βBar ≤ᵐ[μ] fun ω ↦ ν * (piThreshold ηβ α H (θBar ω) m + mu)) :
    let πBar : Ω → ℝ := fun ω ↦ piThreshold ηβ α H (θBar ω) m
    StronglyMeasurable[m₀] πBar ∧
    μ[πBar | m₀] = πBar ∧
    (fun ω ↦ ν * πBar ω) ≤ᵐ[μ] μ[βBar | m₀] ∧
    μ[βBar | m₀] ≤ᵐ[μ] fun ω ↦ ν * (πBar ω + mu) := by
  let πBar : Ω → ℝ := fun ω ↦ piThreshold ηβ α H (θBar ω) m
  have hπ_meas : StronglyMeasurable[m₀] πBar :=
    stronglyMeasurable_piThreshold_comp hθ_meas
  have hπ_int : Integrable πBar μ := by
    refine (integrable_const (1 : ℝ)).mono' (hπ_meas.mono hm).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    have hpi := piThreshold_pos_and_le_one ηβ α H (θBar ω) m
    rw [Real.norm_of_nonneg hpi.1.le]
    exact hpi.2
  have hπ_ce : μ[πBar | m₀] = πBar :=
    condExp_of_stronglyMeasurable hm hπ_meas hπ_int
  have hlo_int : Integrable (fun ω ↦ ν * πBar ω) μ := hπ_int.const_mul ν
  have hhi_meas : StronglyMeasurable[m₀] (fun ω ↦ ν * (πBar ω + mu)) :=
    stronglyMeasurable_const.mul (hπ_meas.add stronglyMeasurable_const)
  have hhi_int : Integrable (fun ω ↦ ν * (πBar ω + mu)) μ := by
    refine (integrable_const (ν * (1 + mu))).mono' (hhi_meas.mono hm).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    have hpi := piThreshold_pos_and_le_one ηβ α H (θBar ω) m
    have hnn : 0 ≤ ν * (πBar ω + mu) := mul_nonneg hν.le (add_nonneg hpi.1.le hmu)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (by linarith [hpi.2]) hν.le
  have hhi_ce : μ[fun ω ↦ ν * (πBar ω + mu) | m₀] = fun ω ↦ ν * (πBar ω + mu) :=
    condExp_of_stronglyMeasurable hm hhi_meas hhi_int
  have hmono_lo : μ[fun ω ↦ ν * πBar ω | m₀] ≤ᵐ[μ] μ[βBar | m₀] :=
    condExp_mono hlo_int hβ_int hβ_lo
  have hsmul_lo : μ[fun ω ↦ ν * πBar ω | m₀] =ᵐ[μ] ν • μ[πBar | m₀] :=
    condExp_smul ν πBar m₀
  have hlower : (fun ω ↦ ν * πBar ω) ≤ᵐ[μ] μ[βBar | m₀] := by
    filter_upwards [hmono_lo, hsmul_lo] with ω hml hsl
    simp only [Pi.smul_apply, smul_eq_mul, hπ_ce] at hsl
    exact hsl.symm.le.trans hml
  have hmono_hi : μ[βBar | m₀] ≤ᵐ[μ] μ[fun ω ↦ ν * (πBar ω + mu) | m₀] :=
    condExp_mono hβ_int hhi_int hβ_hi
  have hupper : μ[βBar | m₀] ≤ᵐ[μ] fun ω ↦ ν * (πBar ω + mu) := by
    filter_upwards [hmono_hi] with ω hmh
    rwa [hhi_ce] at hmh
  exact ⟨hπ_meas, hπ_ce, hlower, hupper⟩

end StepSizeBounds

end Papers.arxiv_2304_04380
