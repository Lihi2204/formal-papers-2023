module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Z. Kiss, Iacopo Iacopini, Péter L.
   Simon, Nicos Georgiou, "Insights from exact social contagion dynamics on networks with
   higher-order structures", arXiv:2309.12752 (v1), https://arxiv.org/abs/2309.12752v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12752.Model

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Bifurcation and Stability Analysis for Complete Simplicial 2-Complexes

This module formalizes the steady-state classification, parameter-plane bifurcation diagram,
linear and nonlinear stability, critical triadic threshold, pairwise limit, and small-`μ`
perturbation expansion for the mean-field SIS dynamics on a complete simplicial `2`-complex.

## Main declarations

- `quadraticDiscriminant`, `quadraticRootLower`, `quadraticRootUpper`, `quadraticVertex`:
  discriminant, roots, and vertex of `c + b x - a x^2 = 0` (`a > 0`).
- `twoSimplexDiscriminant`, `twoSimplexSteadyStateLower`, `twoSimplexSteadyStateUpper`:
  explicit nonzero steady states of `twoSimplexMeanFieldRhs`.
- `isTwoSimplexRegionA`, `isTwoSimplexRegionB`, `isTwoSimplexRegionC`, `isTwoSimplexRegionD`:
  the four open regions of the `(λ, μ)` bifurcation diagram.
- `regionA_steadyStates`, `regionB_steadyStates`, `regionC_steadyStates`, `regionD_steadyStates`:
  exact root counts, signs, bounds in `(0, 1)`, and magnitude comparison across regions.
- `twoSimplexMeanFieldDeriv`, `hasDerivAt_twoSimplexMeanFieldRhs`, and `region*_linearStability`:
  derivative of the mean-field drift and linear stability signs at all equilibria.
- `regionA_tendsto_zero`, `regionB_tendsto_upper`, `regionC_tendsto_zero`, `regionC_tendsto_upper`,
  `regionD_tendsto_zero`: nonlinear convergence of ODE trajectories to stable equilibria within
  their respective basins of attraction.
- `exists_regionC_iff_two_mul_lt`: critical triadic threshold `μ_c = 2γ` for bistability.
- `twoSimplexMeanFieldRhs_mu_zero_roots`, `twoSimplexAsymptotic`, `twoSimplexUpper_asymptotic`:
  pairwise limit `μ = 0` and first-order perturbation expansion for small `μ > 0`.

## Source correspondence

- `arXiv:2309.12752v1`, Section 3.1, Figure 3, and Equations `(22)`–`(29)`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2309_12752

/-! ### Quadratic Steady-State Classification -/

/-- Discriminant `D = b^2 + 4ac` of the quadratic equation `c + b x - a x^2 = 0`. -/
def quadraticDiscriminant (a b c : ℝ) : ℝ :=
  b ^ 2 + 4 * a * c

/-- Lower root `(b - √D) / (2a)` of `c + b x - a x^2 = 0`. -/
noncomputable def quadraticRootLower (a b c : ℝ) : ℝ :=
  (b - Real.sqrt (quadraticDiscriminant a b c)) / (2 * a)

/-- Upper root `(b + √D) / (2a)` of `c + b x - a x^2 = 0`. -/
noncomputable def quadraticRootUpper (a b c : ℝ) : ℝ :=
  (b + Real.sqrt (quadraticDiscriminant a b c)) / (2 * a)

/-- Vertex `m = b / (2a)` where `c + b x - a x^2` attains its maximum (`a > 0`). -/
noncomputable def quadraticVertex (a b : ℝ) : ℝ :=
  b / (2 * a)

/-- When `a > 0` and `D < 0`, the quadratic `c + b x - a x^2` is strictly negative for all `x`. -/
theorem quadratic_neg_of_discriminant_neg {a b c : ℝ} (ha : 0 < a)
    (hD : quadraticDiscriminant a b c < 0) (x : ℝ) :
    c + b * x - a * x ^ 2 < 0 := by
  have h_id : c + b * x - a * x ^ 2 =
      (quadraticDiscriminant a b c - (2 * a * x - b) ^ 2) / (4 * a) := by
    simp only [quadraticDiscriminant]
    field_simp [ha.ne']
    ring
  rw [h_id]
  have hsq : 0 ≤ (2 * a * x - b) ^ 2 := sq_nonneg _
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- When `a > 0` and `D < 0`, `c + b x - a x^2 = 0` has no real solution. -/
theorem quadratic_ne_zero_of_discriminant_neg {a b c : ℝ} (ha : 0 < a)
    (hD : quadraticDiscriminant a b c < 0) (x : ℝ) :
    c + b * x - a * x ^ 2 ≠ 0 :=
  (quadratic_neg_of_discriminant_neg ha hD x).ne

/-- Factorization of `c + b x - a x^2` over its two roots when `a ≠ 0` and `D ≥ 0`. -/
theorem quadratic_eq_neg_mul_roots {a b c : ℝ} (ha : a ≠ 0)
    (hD : 0 ≤ quadraticDiscriminant a b c) (x : ℝ) :
    c + b * x - a * x ^ 2 =
      -(a * (x - quadraticRootLower a b c) * (x - quadraticRootUpper a b c)) := by
  have hsq : Real.sqrt (quadraticDiscriminant a b c) ^ 2 = quadraticDiscriminant a b c :=
    Real.sq_sqrt hD
  simp only [quadraticRootLower, quadraticRootUpper]
  field_simp [ha]
  have hdisc : quadraticDiscriminant a b c = b ^ 2 + 4 * a * c := rfl
  linear_combination -hsq - hdisc

/-- Root characterization of `c + b x - a x^2 = 0` for `a ≠ 0` and `D ≥ 0`. -/
theorem quadratic_eq_zero_iff {a b c : ℝ} (ha : a ≠ 0)
    (hD : 0 ≤ quadraticDiscriminant a b c) (x : ℝ) :
    c + b * x - a * x ^ 2 = 0 ↔
      x = quadraticRootLower a b c ∨ x = quadraticRootUpper a b c := by
  rw [quadratic_eq_neg_mul_roots ha hD x, neg_eq_zero, mul_eq_zero, mul_eq_zero]
  simp [ha, sub_eq_zero]

/-- If `a > 0`, `D > 0`, and `c > 0`, then `c + b x - a x^2 = 0` has one negative root and one
positive root. -/
theorem quadratic_roots_opp_sign {a b c : ℝ} (ha : 0 < a)
    (hD : 0 < quadraticDiscriminant a b c) (hc : 0 < c) :
    quadraticRootLower a b c < 0 ∧ 0 < quadraticRootUpper a b c := by
  have _ := hD
  have hb_lt : b ^ 2 < quadraticDiscriminant a b c := by
    simp only [quadraticDiscriminant]
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) ha) hc]
  have habs_lt : |b| < Real.sqrt (quadraticDiscriminant a b c) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg b) hb_lt
  have h1 : b < Real.sqrt (quadraticDiscriminant a b c) := lt_of_le_of_lt (le_abs_self b) habs_lt
  have h2 : -b < Real.sqrt (quadraticDiscriminant a b c) := lt_of_le_of_lt (neg_le_abs b) habs_lt
  simp only [quadraticRootLower, quadraticRootUpper]
  exact ⟨div_neg_of_neg_of_pos (by linarith) (by positivity),
    div_pos (by linarith) (by positivity)⟩

/-- If `a > 0`, `D > 0`, `c < 0`, and `m = b / (2a) > 0`, then `c + b x - a x^2 = 0` has two
distinct positive roots. -/
theorem quadratic_roots_pos {a b c : ℝ} (ha : 0 < a)
    (hD : 0 < quadraticDiscriminant a b c) (hc : c < 0) (hm : 0 < quadraticVertex a b) :
    0 < quadraticRootLower a b c ∧ quadraticRootLower a b c < quadraticRootUpper a b c := by
  have hb : 0 < b := by
    simp only [quadraticVertex] at hm
    exact (div_pos_iff_of_pos_right (by positivity)).mp hm
  have hD_lt : quadraticDiscriminant a b c < b ^ 2 := by
    simp only [quadraticDiscriminant]
    linarith [mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0 : ℝ) < 4) ha) hc]
  have hsqrt_pos : 0 < Real.sqrt (quadraticDiscriminant a b c) := Real.sqrt_pos.mpr hD
  have hsqrt_lt : Real.sqrt (quadraticDiscriminant a b c) < b := by
    rw [Real.sqrt_lt' hb]
    exact hD_lt
  simp only [quadraticRootLower, quadraticRootUpper]
  exact ⟨div_pos (by linarith) (by positivity),
    div_lt_div_of_pos_right (by linarith) (by positivity)⟩

/-- If `a > 0`, `D > 0`, `c < 0`, and `m = b / (2a) < 0`, then `c + b x - a x^2 = 0` has two
distinct negative roots. -/
theorem quadratic_roots_neg {a b c : ℝ} (ha : 0 < a)
    (hD : 0 < quadraticDiscriminant a b c) (hc : c < 0) (hm : quadraticVertex a b < 0) :
    quadraticRootLower a b c < quadraticRootUpper a b c ∧ quadraticRootUpper a b c < 0 := by
  have hb : b < 0 := by
    simp only [quadraticVertex] at hm
    rcases div_neg_iff.mp hm with ⟨_, hneg⟩ | ⟨hb_neg, _⟩
    · linarith
    · exact hb_neg
  have hD_lt : quadraticDiscriminant a b c < (-b) ^ 2 := by
    simp only [quadraticDiscriminant]
    have : 4 * a * c < 0 := mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0 : ℝ) < 4) ha) hc
    linarith [show (-b) ^ 2 = b ^ 2 by ring]
  have hsqrt_pos : 0 < Real.sqrt (quadraticDiscriminant a b c) := Real.sqrt_pos.mpr hD
  have hsqrt_lt : Real.sqrt (quadraticDiscriminant a b c) < -b := by
    rw [Real.sqrt_lt' (by linarith)]
    exact hD_lt
  simp only [quadraticRootLower, quadraticRootUpper]
  exact ⟨div_lt_div_of_pos_right (by linarith) (by positivity),
    div_neg_of_neg_of_pos (by linarith) (by positivity)⟩

/-! ### Nonzero Steady States and Bifurcation Regions for Simplicial 2-Complexes -/

/-- Discriminant `(μ / 2 - λ)^2 + 2μ(λ - γ)` of the quadratic factor of `twoSimplexMeanFieldRhs`. -/
noncomputable def twoSimplexDiscriminant (γ lam μ : ℝ) : ℝ :=
  (μ / 2 - lam) ^ 2 + 2 * μ * (lam - γ)

/-- Lower nonzero steady state `((μ / 2 - λ) - √D) / μ` of the complete simplicial `2`-complex. -/
noncomputable def twoSimplexSteadyStateLower (γ lam μ : ℝ) : ℝ :=
  (μ / 2 - lam - Real.sqrt (twoSimplexDiscriminant γ lam μ)) / μ

/-- Upper nonzero steady state `((μ / 2 - λ) + √D) / μ` of the complete simplicial `2`-complex. -/
noncomputable def twoSimplexSteadyStateUpper (γ lam μ : ℝ) : ℝ :=
  (μ / 2 - lam + Real.sqrt (twoSimplexDiscriminant γ lam μ)) / μ

/-- Parameter-plane region `D`: `λ < -μ / 2 + √(2μγ)` (only the disease-free steady state `0`). -/
def isTwoSimplexRegionD (γ lam μ : ℝ) : Prop :=
  lam < -μ / 2 + Real.sqrt (2 * μ * γ)

/-- Parameter-plane region `B`: `-μ / 2 + √(2μγ) < λ` and `γ < λ` (one positive and one negative
nonzero steady state alongside `0`). -/
def isTwoSimplexRegionB (γ lam μ : ℝ) : Prop :=
  -μ / 2 + Real.sqrt (2 * μ * γ) < lam ∧ γ < lam

/-- Parameter-plane region `C`: `-μ / 2 + √(2μγ) < λ`, `λ < γ`, and `2λ < μ` (bistable regime with
two positive steady states alongside `0`). -/
def isTwoSimplexRegionC (γ lam μ : ℝ) : Prop :=
  -μ / 2 + Real.sqrt (2 * μ * γ) < lam ∧ lam < γ ∧ 2 * lam < μ

/-- Parameter-plane region `A`: `-μ / 2 + √(2μγ) < λ`, `λ < γ`, and `μ < 2λ` (two negative
steady states alongside `0`). -/
def isTwoSimplexRegionA (γ lam μ : ℝ) : Prop :=
  -μ / 2 + Real.sqrt (2 * μ * γ) < lam ∧ lam < γ ∧ μ < 2 * lam

lemma twoSimplexDiscriminant_eq_quadraticDiscriminant (γ lam μ : ℝ) :
    twoSimplexDiscriminant γ lam μ = quadraticDiscriminant (μ / 2) (μ / 2 - lam) (lam - γ) := by
  simp only [twoSimplexDiscriminant, quadraticDiscriminant]
  ring

lemma twoSimplexSteadyStateLower_eq_quadraticRootLower (γ lam μ : ℝ) :
    twoSimplexSteadyStateLower γ lam μ = quadraticRootLower (μ / 2) (μ / 2 - lam) (lam - γ) := by
  simp only [twoSimplexSteadyStateLower, quadraticRootLower,
    twoSimplexDiscriminant_eq_quadraticDiscriminant]
  ring

lemma twoSimplexSteadyStateUpper_eq_quadraticRootUpper (γ lam μ : ℝ) :
    twoSimplexSteadyStateUpper γ lam μ = quadraticRootUpper (μ / 2) (μ / 2 - lam) (lam - γ) := by
  simp only [twoSimplexSteadyStateUpper, quadraticRootUpper,
    twoSimplexDiscriminant_eq_quadraticDiscriminant]
  ring

/-- Completed-square form `D = (λ + μ / 2)^2 - 2μγ` of the `2`-simplex discriminant. -/
theorem twoSimplexDiscriminant_eq_sq_sub (γ lam μ : ℝ) :
    twoSimplexDiscriminant γ lam μ = (lam + μ / 2) ^ 2 - 2 * μ * γ := by
  simp only [twoSimplexDiscriminant]
  ring

/-- Characterization of all steady states of `twoSimplexMeanFieldRhs` when `μ ≠ 0`. -/
theorem twoSimplexMeanFieldRhs_eq_zero_iff {γ lam μ : ℝ} (hμ : μ ≠ 0) (x : ℝ) :
    twoSimplexMeanFieldRhs γ lam μ x = 0 ↔
      x = 0 ∨ (0 ≤ twoSimplexDiscriminant γ lam μ ∧
        (x = twoSimplexSteadyStateLower γ lam μ ∨ x = twoSimplexSteadyStateUpper γ lam μ)) := by
  rw [twoSimplexMeanFieldRhs_eq_mul, mul_eq_zero]
  have ha : μ / 2 ≠ 0 := by positivity
  by_cases hD : 0 ≤ twoSimplexDiscriminant γ lam μ
  · have hDq : 0 ≤ quadraticDiscriminant (μ / 2) (μ / 2 - lam) (lam - γ) := by
      rwa [← twoSimplexDiscriminant_eq_quadraticDiscriminant]
    rw [quadratic_eq_zero_iff ha hDq x, ← twoSimplexSteadyStateLower_eq_quadraticRootLower,
      ← twoSimplexSteadyStateUpper_eq_quadraticRootUpper]
    simp [hD]
  · push Not at hD
    have hDq : quadraticDiscriminant (μ / 2) (μ / 2 - lam) (lam - γ) < 0 := by
      rwa [← twoSimplexDiscriminant_eq_quadraticDiscriminant]
    have hq_ne : (lam - γ) + (μ / 2 - lam) * x - (μ / 2) * x ^ 2 ≠ 0 := by
      have h_id : (lam - γ) + (μ / 2 - lam) * x - (μ / 2) * x ^ 2 =
          (quadraticDiscriminant (μ / 2) (μ / 2 - lam) (lam - γ) -
            (2 * (μ / 2) * x - (μ / 2 - lam)) ^ 2) / (4 * (μ / 2)) := by
        simp only [quadraticDiscriminant]
        field_simp [ha]
        ring
      rw [h_id]
      intro hdiv
      have hnum : quadraticDiscriminant (μ / 2) (μ / 2 - lam) (lam - γ) -
          (2 * (μ / 2) * x - (μ / 2 - lam)) ^ 2 = 0 := (div_eq_zero_iff.mp hdiv).resolve_right
        (by positivity)
      linarith [sq_nonneg (2 * (μ / 2) * x - (μ / 2 - lam))]
    simp [hq_ne, not_le.mpr hD]

/-- Factored cubic representation of `twoSimplexMeanFieldRhs` when `μ ≠ 0` and `D ≥ 0`. -/
theorem twoSimplexMeanFieldRhs_factored {γ lam μ : ℝ} (hμ : μ ≠ 0)
    (hD : 0 ≤ twoSimplexDiscriminant γ lam μ) (x : ℝ) :
    twoSimplexMeanFieldRhs γ lam μ x =
      -(μ / 2) * x * (x - twoSimplexSteadyStateLower γ lam μ) *
        (x - twoSimplexSteadyStateUpper γ lam μ) := by
  have ha : μ / 2 ≠ 0 := by positivity
  have hDq : 0 ≤ quadraticDiscriminant (μ / 2) (μ / 2 - lam) (lam - γ) := by
    rwa [← twoSimplexDiscriminant_eq_quadraticDiscriminant]
  rw [twoSimplexMeanFieldRhs_eq_mul, quadratic_eq_neg_mul_roots ha hDq x,
    ← twoSimplexSteadyStateLower_eq_quadraticRootLower,
    ← twoSimplexSteadyStateUpper_eq_quadraticRootUpper]
  ring

private lemma twoSimplexDiscriminant_neg_of_regionD {γ lam μ : ℝ} (hγ : 0 < γ)
    (hlam : 0 < lam) (hμ : 0 < μ) (hD_reg : isTwoSimplexRegionD γ lam μ) :
    twoSimplexDiscriminant γ lam μ < 0 := by
  have _ := hγ
  have _ := hlam
  have _ := hμ
  rw [twoSimplexDiscriminant_eq_sq_sub]
  have hD_reg' : lam < -μ / 2 + Real.sqrt (2 * μ * γ) := hD_reg
  have h1 : lam + μ / 2 < Real.sqrt (2 * μ * γ) := by linarith
  have h2 : (lam + μ / 2) ^ 2 < 2 * μ * γ := by
    rw [← Real.lt_sqrt (by positivity)]
    exact h1
  linarith

private lemma twoSimplexDiscriminant_pos_of_gt_curve {γ lam μ : ℝ} (hγ : 0 < γ)
    (hlam : 0 < lam) (hμ : 0 < μ) (hcurve : -μ / 2 + Real.sqrt (2 * μ * γ) < lam) :
    0 < twoSimplexDiscriminant γ lam μ := by
  have _ := hγ
  have _ := hlam
  have _ := hμ
  rw [twoSimplexDiscriminant_eq_sq_sub]
  have h1 : Real.sqrt (2 * μ * γ) < lam + μ / 2 := by linarith
  have h2 : 2 * μ * γ < (lam + μ / 2) ^ 2 := by
    rw [← Real.sqrt_lt' (by positivity)]
    exact h1
  linarith

private lemma twoSimplexSteadyStateUpper_lt_one {γ lam μ : ℝ} (hγ : 0 < γ)
    (hlam : 0 < lam) (hμ : 0 < μ) (hD : 0 ≤ twoSimplexDiscriminant γ lam μ) :
    twoSimplexSteadyStateUpper γ lam μ < 1 := by
  have _ := hD
  have hD_lt : twoSimplexDiscriminant γ lam μ < (lam + μ / 2) ^ 2 := by
    rw [twoSimplexDiscriminant_eq_sq_sub]
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hμ) hγ]
  have hsqrt_lt : Real.sqrt (twoSimplexDiscriminant γ lam μ) < lam + μ / 2 := by
    rw [Real.sqrt_lt' (by positivity)]
    exact hD_lt
  simp only [twoSimplexSteadyStateUpper]
  rw [div_lt_one hμ]
  linarith

/-- Steady-state configuration in Region `D`: `D < 0` and `x = 0` is the unique real equilibrium. -/
theorem regionD_steadyStates {γ lam μ : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ)
    (hreg : isTwoSimplexRegionD γ lam μ) :
    twoSimplexDiscriminant γ lam μ < 0 ∧
      ∀ x : ℝ, twoSimplexMeanFieldRhs γ lam μ x = 0 ↔ x = 0 := by
  have hD := twoSimplexDiscriminant_neg_of_regionD hγ hlam hμ hreg
  refine ⟨hD, fun x => ?_⟩
  rw [twoSimplexMeanFieldRhs_eq_zero_iff hμ.ne' x]
  simp [not_le.mpr hD]

/-- Steady-state configuration in Region `B`: `D > 0`, one negative and one positive steady state
in `(0, 1)`, and magnitude comparison `|x_+| > |x_-|` iff `2λ < μ` (`|x_+| < |x_-|` iff
`μ < 2λ`). -/
theorem regionB_steadyStates {γ lam μ : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ)
    (hreg : isTwoSimplexRegionB γ lam μ) :
    0 < twoSimplexDiscriminant γ lam μ ∧
      twoSimplexSteadyStateLower γ lam μ < 0 ∧
      0 < twoSimplexSteadyStateUpper γ lam μ ∧
      twoSimplexSteadyStateUpper γ lam μ < 1 ∧
      (|twoSimplexSteadyStateLower γ lam μ| < |twoSimplexSteadyStateUpper γ lam μ| ↔ 2 * lam < μ) ∧
      (|twoSimplexSteadyStateUpper γ lam μ| < |twoSimplexSteadyStateLower γ lam μ| ↔
        μ < 2 * lam) := by
  have hD := twoSimplexDiscriminant_pos_of_gt_curve hγ hlam hμ hreg.1
  have hDq : 0 < quadraticDiscriminant (μ / 2) (μ / 2 - lam) (lam - γ) := by
    rwa [← twoSimplexDiscriminant_eq_quadraticDiscriminant]
  have hopp := quadratic_roots_opp_sign (half_pos hμ) hDq (sub_pos.mpr hreg.2)
  rw [← twoSimplexSteadyStateLower_eq_quadraticRootLower,
    ← twoSimplexSteadyStateUpper_eq_quadraticRootUpper] at hopp
  have hlt1 := twoSimplexSteadyStateUpper_lt_one hγ hlam hμ hD.le
  have habs_low : |twoSimplexSteadyStateLower γ lam μ| = -twoSimplexSteadyStateLower γ lam μ :=
    abs_of_neg hopp.1
  have habs_up : |twoSimplexSteadyStateUpper γ lam μ| = twoSimplexSteadyStateUpper γ lam μ :=
    abs_of_pos hopp.2
  have hdiff : |twoSimplexSteadyStateUpper γ lam μ| - |twoSimplexSteadyStateLower γ lam μ| =
      (μ - 2 * lam) / μ := by
    rw [habs_up, habs_low]
    simp only [twoSimplexSteadyStateUpper, twoSimplexSteadyStateLower]
    field_simp [hμ.ne']
    ring
  refine ⟨hD, hopp.1, hopp.2, hlt1, ?_, ?_⟩
  · constructor
    · intro h
      have hpos : 0 < (μ - 2 * lam) / μ := by linarith
      linarith [(div_pos_iff_of_pos_right hμ).mp hpos]
    · intro h
      have hpos : 0 < (μ - 2 * lam) / μ := div_pos (by linarith) hμ
      linarith
  · constructor
    · intro h
      have hneg : (μ - 2 * lam) / μ < 0 := by linarith
      rcases div_neg_iff.mp hneg with ⟨_, hmu_neg⟩ | ⟨hnum_neg, _⟩
      · linarith
      · linarith
    · intro h
      have hneg : (μ - 2 * lam) / μ < 0 := div_neg_of_neg_of_pos (by linarith) hμ
      linarith

/-- Steady-state configuration in Region `C` (bistable regime): `D > 0` and two distinct positive
steady states `0 < x_- < x_+ < 1` alongside `0`. -/
theorem regionC_steadyStates {γ lam μ : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ)
    (hreg : isTwoSimplexRegionC γ lam μ) :
    0 < twoSimplexDiscriminant γ lam μ ∧
      0 < twoSimplexSteadyStateLower γ lam μ ∧
      twoSimplexSteadyStateLower γ lam μ < twoSimplexSteadyStateUpper γ lam μ ∧
      twoSimplexSteadyStateUpper γ lam μ < 1 := by
  have hD := twoSimplexDiscriminant_pos_of_gt_curve hγ hlam hμ hreg.1
  have hDq : 0 < quadraticDiscriminant (μ / 2) (μ / 2 - lam) (lam - γ) := by
    rwa [← twoSimplexDiscriminant_eq_quadraticDiscriminant]
  have hm : 0 < quadraticVertex (μ / 2) (μ / 2 - lam) := by
    simp only [quadraticVertex]
    exact div_pos (by linarith [hreg.2.2]) (by linarith)
  have hpos := quadratic_roots_pos (half_pos hμ) hDq (sub_neg.mpr hreg.2.1) hm
  rw [← twoSimplexSteadyStateLower_eq_quadraticRootLower,
    ← twoSimplexSteadyStateUpper_eq_quadraticRootUpper] at hpos
  exact ⟨hD, hpos.1, hpos.2, twoSimplexSteadyStateUpper_lt_one hγ hlam hμ hD.le⟩

/-- Steady-state configuration in Region `A`: `D > 0` and two distinct negative steady states
`x_- < x_+ < 0` alongside `0`. -/
theorem regionA_steadyStates {γ lam μ : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ)
    (hreg : isTwoSimplexRegionA γ lam μ) :
    0 < twoSimplexDiscriminant γ lam μ ∧
      twoSimplexSteadyStateLower γ lam μ < twoSimplexSteadyStateUpper γ lam μ ∧
      twoSimplexSteadyStateUpper γ lam μ < 0 := by
  have hD := twoSimplexDiscriminant_pos_of_gt_curve hγ hlam hμ hreg.1
  have hDq : 0 < quadraticDiscriminant (μ / 2) (μ / 2 - lam) (lam - γ) := by
    rwa [← twoSimplexDiscriminant_eq_quadraticDiscriminant]
  have hm : quadraticVertex (μ / 2) (μ / 2 - lam) < 0 := by
    simp only [quadraticVertex]
    exact div_neg_of_neg_of_pos (by linarith [hreg.2.2]) (by linarith)
  have hneg := quadratic_roots_neg (half_pos hμ) hDq (sub_neg.mpr hreg.2.1) hm
  rw [← twoSimplexSteadyStateLower_eq_quadraticRootLower,
    ← twoSimplexSteadyStateUpper_eq_quadraticRootUpper] at hneg
  exact ⟨hD, hneg.1, hneg.2⟩

/-! ### Linear Stability of Steady States -/

/-- Derivative `F'_{γ,λ,μ}(x) = (λ - γ) + 2(μ/2 - λ)x - 3(μ/2)x^2` of the mean-field drift. -/
noncomputable def twoSimplexMeanFieldDeriv (γ lam μ x : ℝ) : ℝ :=
  (lam - γ) + 2 * (μ / 2 - lam) * x - 3 * (μ / 2) * x ^ 2

/-- `twoSimplexMeanFieldRhs` is differentiable everywhere with derivative
`twoSimplexMeanFieldDeriv`. -/
theorem hasDerivAt_twoSimplexMeanFieldRhs (γ lam μ x : ℝ) :
    HasDerivAt (twoSimplexMeanFieldRhs γ lam μ) (twoSimplexMeanFieldDeriv γ lam μ x) x := by
  have h1 : HasDerivAt (fun y : ℝ => (lam - γ) * y) (lam - γ) x := by
    simpa using (hasDerivAt_id x).const_mul (lam - γ)
  have h2 : HasDerivAt (fun y : ℝ => (μ / 2 - lam) * y ^ 2) ((μ / 2 - lam) * (2 * x)) x := by
    have hp : HasDerivAt (fun y : ℝ => y ^ 2) (((2 : ℕ) : ℝ) * x ^ (2 - 1)) x :=
      hasDerivAt_pow 2 x
    simpa using hp.const_mul (μ / 2 - lam)
  have h3 : HasDerivAt (fun y : ℝ => (μ / 2) * y ^ 3) ((μ / 2) * (3 * x ^ 2)) x := by
    have hp : HasDerivAt (fun y : ℝ => y ^ 3) (((3 : ℕ) : ℝ) * x ^ (3 - 1)) x :=
      hasDerivAt_pow 3 x
    simpa using hp.const_mul (μ / 2)
  convert (h1.add h2).sub h3 using 1
  · ext y
    simp only [twoSimplexMeanFieldRhs_apply, Pi.add_apply, Pi.sub_apply]
  · simp only [twoSimplexMeanFieldDeriv]
    ring

@[simp]
theorem twoSimplexMeanFieldDeriv_zero (γ lam μ : ℝ) :
    twoSimplexMeanFieldDeriv γ lam μ 0 = lam - γ := by
  simp [twoSimplexMeanFieldDeriv]

/-- Derivative of `twoSimplexMeanFieldRhs` at the lower nonzero steady state `x_-`. -/
theorem twoSimplexMeanFieldDeriv_lower {γ lam μ : ℝ} (hμ : μ ≠ 0)
    (hD : 0 ≤ twoSimplexDiscriminant γ lam μ) :
    twoSimplexMeanFieldDeriv γ lam μ (twoSimplexSteadyStateLower γ lam μ) =
      twoSimplexSteadyStateLower γ lam μ * Real.sqrt (twoSimplexDiscriminant γ lam μ) := by
  simp only [twoSimplexMeanFieldDeriv, twoSimplexSteadyStateLower]
  set s := Real.sqrt (twoSimplexDiscriminant γ lam μ)
  have hs2 : s ^ 2 = (μ / 2 - lam) ^ 2 + 2 * μ * (lam - γ) := Real.sq_sqrt hD
  apply mul_left_cancel₀ hμ
  calc
    μ * ((lam - γ) + 2 * (μ / 2 - lam) * ((μ / 2 - lam - s) / μ) -
        3 * (μ / 2) * ((μ / 2 - lam - s) / μ) ^ 2)
      = (lam - γ) * μ + 2 * (μ / 2 - lam) * (μ / 2 - lam - s) -
          (3 / 2) * (μ / 2 - lam - s) ^ 2 := by field_simp [hμ]
    _ = (1 / 2) * ((μ / 2 - lam) ^ 2 + 2 * μ * (lam - γ)) +
          (μ / 2 - lam) * s - (3 / 2) * s ^ 2 := by ring
    _ = (1 / 2) * s ^ 2 + (μ / 2 - lam) * s - (3 / 2) * s ^ 2 := by rw [hs2]
    _ = μ * (((μ / 2 - lam - s) / μ) * s) := by field_simp [hμ]; ring

/-- Derivative of `twoSimplexMeanFieldRhs` at the upper nonzero steady state `x_+`. -/
theorem twoSimplexMeanFieldDeriv_upper {γ lam μ : ℝ} (hμ : μ ≠ 0)
    (hD : 0 ≤ twoSimplexDiscriminant γ lam μ) :
    twoSimplexMeanFieldDeriv γ lam μ (twoSimplexSteadyStateUpper γ lam μ) =
      -(twoSimplexSteadyStateUpper γ lam μ * Real.sqrt (twoSimplexDiscriminant γ lam μ)) := by
  simp only [twoSimplexMeanFieldDeriv, twoSimplexSteadyStateUpper]
  set s := Real.sqrt (twoSimplexDiscriminant γ lam μ)
  have hs2 : s ^ 2 = (μ / 2 - lam) ^ 2 + 2 * μ * (lam - γ) := Real.sq_sqrt hD
  apply mul_left_cancel₀ hμ
  calc
    μ * ((lam - γ) + 2 * (μ / 2 - lam) * ((μ / 2 - lam + s) / μ) -
        3 * (μ / 2) * ((μ / 2 - lam + s) / μ) ^ 2)
      = (lam - γ) * μ + 2 * (μ / 2 - lam) * (μ / 2 - lam + s) -
          (3 / 2) * (μ / 2 - lam + s) ^ 2 := by field_simp [hμ]
    _ = (1 / 2) * ((μ / 2 - lam) ^ 2 + 2 * μ * (lam - γ)) -
          (μ / 2 - lam) * s - (3 / 2) * s ^ 2 := by ring
    _ = (1 / 2) * s ^ 2 - (μ / 2 - lam) * s - (3 / 2) * s ^ 2 := by rw [hs2]
    _ = μ * (-(((μ / 2 - lam + s) / μ) * s)) := by field_simp [hμ]; ring

/-- Linear stability in Region `D`: `F'(0) < 0`. -/
theorem regionD_linearStability {γ lam μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    (hreg : isTwoSimplexRegionD γ lam μ) :
    twoSimplexMeanFieldDeriv γ lam μ 0 < 0 := by
  rw [twoSimplexMeanFieldDeriv_zero]
  have ham : 2 * μ * γ ≤ (μ / 2 + γ) ^ 2 := by nlinarith [sq_nonneg (μ / 2 - γ)]
  have hsqrt : Real.sqrt (2 * μ * γ) ≤ μ / 2 + γ :=
    Real.sqrt_le_iff.mpr ⟨by positivity, ham⟩
  have hlam : lam < -μ / 2 + Real.sqrt (2 * μ * γ) := hreg
  linarith

/-- Linear stability in Region `A`: `F'(0) < 0`. -/
theorem regionA_linearStability {γ lam μ : ℝ} (hreg : isTwoSimplexRegionA γ lam μ) :
    twoSimplexMeanFieldDeriv γ lam μ 0 < 0 := by
  rw [twoSimplexMeanFieldDeriv_zero]
  linarith [hreg.2.1]

/-- Linear stability in Region `B`: `0` is unstable (`F'(0) > 0`) and `x_+` is linearly stable
(`F'(x_+) < 0`). -/
theorem regionB_linearStability {γ lam μ : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ)
    (hreg : isTwoSimplexRegionB γ lam μ) :
    0 < twoSimplexMeanFieldDeriv γ lam μ 0 ∧
      twoSimplexMeanFieldDeriv γ lam μ (twoSimplexSteadyStateUpper γ lam μ) < 0 := by
  obtain ⟨hD, _, hx_up, _, _, _⟩ := regionB_steadyStates hγ hlam hμ hreg
  rw [twoSimplexMeanFieldDeriv_zero, twoSimplexMeanFieldDeriv_upper hμ.ne' hD.le]
  exact ⟨sub_pos.mpr hreg.2, neg_lt_zero.mpr (mul_pos hx_up (Real.sqrt_pos.mpr hD))⟩

/-- Linear stability in Region `C`: `0` is linearly stable (`F'(0) < 0`), `x_-` is unstable
(`F'(x_-) > 0`), and `x_+` is linearly stable (`F'(x_+) < 0`). -/
theorem regionC_linearStability {γ lam μ : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ)
    (hreg : isTwoSimplexRegionC γ lam μ) :
    twoSimplexMeanFieldDeriv γ lam μ 0 < 0 ∧
      0 < twoSimplexMeanFieldDeriv γ lam μ (twoSimplexSteadyStateLower γ lam μ) ∧
      twoSimplexMeanFieldDeriv γ lam μ (twoSimplexSteadyStateUpper γ lam μ) < 0 := by
  obtain ⟨hD, hx_low, hx_lt, _⟩ := regionC_steadyStates hγ hlam hμ hreg
  have hx_up : 0 < twoSimplexSteadyStateUpper γ lam μ := hx_low.trans hx_lt
  rw [twoSimplexMeanFieldDeriv_zero, twoSimplexMeanFieldDeriv_lower hμ.ne' hD.le,
    twoSimplexMeanFieldDeriv_upper hμ.ne' hD.le]
  exact ⟨sub_neg.mpr hreg.2.1, mul_pos hx_low (Real.sqrt_pos.mpr hD),
    neg_lt_zero.mpr (mul_pos hx_up (Real.sqrt_pos.mpr hD))⟩

/-! ### 1D Autonomous ODE Monotone Convergence and Basins of Attraction -/

private lemma ode_le_of_le_of_neg {f u : ℝ → ℝ} {xStar b : ℝ}
    (hxb : xStar < b)
    (hneg : ∀ x ∈ Set.Ioo xStar b, f x < 0)
    (hu : ∀ t ≥ 0, HasDerivAt u (f (u t)) t)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hu_le : u t₀ ≤ xStar) :
    ∀ t ≥ t₀, u t ≤ xStar := by
  intro t₁ ht₁
  by_contra hgt
  push Not at hgt
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₁ (by rintro rfl; linarith)
  have hu_cont : ContinuousOn u (Set.Icc t₀ t₁) := fun t ht =>
    (hu t (ht₀.trans ht.1)).continuousAt.continuousWithinAt
  let S : Set ℝ := Set.Icc t₀ t₁ ∩ u ⁻¹' Set.Iic xStar
  have hS_closed : IsClosed S :=
    hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ hx => hx.1)
  have hS_ne : S.Nonempty := ⟨t₀, ⟨le_rfl, ht₁⟩, hu_le⟩
  let s : ℝ := sSup S
  have hs_mem : s ∈ S := hS_comp.sSup_mem hS_ne
  have hs_ne_t₁ : s ≠ t₁ := fun h => by
    have : u t₁ ≤ xStar := h ▸ hs_mem.2
    linarith
  have hs_lt_t₁ : s < t₁ := lt_of_le_of_ne hs_mem.1.2 hs_ne_t₁
  have h_nhds : ∀ᶠ τ in nhds s, u τ < b :=
    (hu s (ht₀.trans hs_mem.1.1)).continuousAt.eventually
      (gt_mem_nhds (lt_of_le_of_lt hs_mem.2 hxb))
  rw [Metric.eventually_nhds_iff] at h_nhds
  obtain ⟨δ, hδ_pos, hδ⟩ := h_nhds
  let t₂ : ℝ := min t₁ (s + δ / 2)
  have hs_lt_t₂ : s < t₂ := lt_min hs_lt_t₁ (by linarith)
  have ht₂_le_t₁ : t₂ ≤ t₁ := min_le_left _ _
  have ht₂_not_mem : t₂ ∉ S := fun h => not_lt_of_ge (le_csSup hS_comp.bddAbove h) hs_lt_t₂
  have hxStar_lt_ut₂ : xStar < u t₂ := by
    by_contra hle
    exact ht₂_not_mem ⟨⟨hs_mem.1.1.trans hs_lt_t₂.le, ht₂_le_t₁⟩, not_lt.mp hle⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u (fun τ => f (u τ)) hs_lt_t₂
    (hu_cont.mono (Set.Icc_subset_Icc hs_mem.1.1 ht₂_le_t₁))
    (fun τ hτ => hu τ (ht₀.trans (hs_mem.1.1.trans hτ.1.le)))
  have hc_not_mem : c ∉ S := fun h => not_lt_of_ge (le_csSup hS_comp.bddAbove h) hc.1
  have hxStar_lt_uc : xStar < u c := by
    by_contra hle
    exact hc_not_mem ⟨⟨hs_mem.1.1.trans hc.1.le, hc.2.le.trans ht₂_le_t₁⟩, not_lt.mp hle⟩
  have huc_lt_b : u c < b := by
    apply hδ
    rw [Real.dist_eq, abs_lt]
    have : c < s + δ / 2 := lt_of_lt_of_le hc.2 (min_le_right _ _)
    constructor <;> linarith [hc.1]
  have hf_neg : f (u c) < 0 := hneg (u c) ⟨hxStar_lt_uc, huc_lt_b⟩
  have hus : u s ≤ xStar := hs_mem.2
  have hslope_pos : 0 < (u t₂ - u s) / (t₂ - s) :=
    div_pos (by linarith) (by linarith)
  linarith

private lemma ode_ge_of_ge_of_pos {f u : ℝ → ℝ} {a xStar : ℝ}
    (hax : a < xStar)
    (hpos : ∀ x ∈ Set.Ioo a xStar, 0 < f x)
    (hu : ∀ t ≥ 0, HasDerivAt u (f (u t)) t)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hu_ge : xStar ≤ u t₀) :
    ∀ t ≥ t₀, xStar ≤ u t := by
  intro t₁ ht₁
  by_contra hlt
  push Not at hlt
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₁ (by rintro rfl; linarith)
  have hu_cont : ContinuousOn u (Set.Icc t₀ t₁) := fun t ht =>
    (hu t (ht₀.trans ht.1)).continuousAt.continuousWithinAt
  let S : Set ℝ := Set.Icc t₀ t₁ ∩ u ⁻¹' Set.Ici xStar
  have hS_closed : IsClosed S :=
    hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ hx => hx.1)
  have hS_ne : S.Nonempty := ⟨t₀, ⟨le_rfl, ht₁⟩, hu_ge⟩
  let s : ℝ := sSup S
  have hs_mem : s ∈ S := hS_comp.sSup_mem hS_ne
  have hs_ne_t₁ : s ≠ t₁ := fun h => by
    have : xStar ≤ u t₁ := h ▸ hs_mem.2
    linarith
  have hs_lt_t₁ : s < t₁ := lt_of_le_of_ne hs_mem.1.2 hs_ne_t₁
  have h_nhds : ∀ᶠ τ in nhds s, a < u τ :=
    (hu s (ht₀.trans hs_mem.1.1)).continuousAt.eventually
      (lt_mem_nhds (lt_of_lt_of_le hax hs_mem.2))
  rw [Metric.eventually_nhds_iff] at h_nhds
  obtain ⟨δ, hδ_pos, hδ⟩ := h_nhds
  let t₂ : ℝ := min t₁ (s + δ / 2)
  have hs_lt_t₂ : s < t₂ := lt_min hs_lt_t₁ (by linarith)
  have ht₂_le_t₁ : t₂ ≤ t₁ := min_le_left _ _
  have ht₂_not_mem : t₂ ∉ S := fun h => not_lt_of_ge (le_csSup hS_comp.bddAbove h) hs_lt_t₂
  have hut₂_lt_xStar : u t₂ < xStar := by
    by_contra hge
    exact ht₂_not_mem ⟨⟨hs_mem.1.1.trans hs_lt_t₂.le, ht₂_le_t₁⟩, not_lt.mp hge⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u (fun τ => f (u τ)) hs_lt_t₂
    (hu_cont.mono (Set.Icc_subset_Icc hs_mem.1.1 ht₂_le_t₁))
    (fun τ hτ => hu τ (ht₀.trans (hs_mem.1.1.trans hτ.1.le)))
  have hc_not_mem : c ∉ S := fun h => not_lt_of_ge (le_csSup hS_comp.bddAbove h) hc.1
  have huc_lt_xStar : u c < xStar := by
    by_contra hge
    exact hc_not_mem ⟨⟨hs_mem.1.1.trans hc.1.le, hc.2.le.trans ht₂_le_t₁⟩, not_lt.mp hge⟩
  have ha_lt_uc : a < u c := by
    apply hδ
    rw [Real.dist_eq, abs_lt]
    have : c < s + δ / 2 := lt_of_lt_of_le hc.2 (min_le_right _ _)
    constructor <;> linarith [hc.1]
  have hf_pos : 0 < f (u c) := hpos (u c) ⟨ha_lt_uc, huc_lt_xStar⟩
  have hus : xStar ≤ u s := hs_mem.2
  have hslope_neg : (u t₂ - u s) / (t₂ - s) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  linarith

private lemma tendsto_of_hasDerivAt_eq_of_Ico {f u : ℝ → ℝ} {a xStar b : ℝ}
    (hf : Continuous f) (hax : a < xStar)
    (hpos : ∀ x ∈ Set.Ioo a xStar, 0 < f x)
    (hneg : ∀ x ∈ Set.Ioo xStar b, f x < 0)
    (hu : ∀ t ≥ 0, HasDerivAt u (f (u t)) t)
    (hu0 : u 0 ∈ Set.Ico xStar b) :
    Filter.Tendsto u Filter.atTop (nhds xStar) := by
  have h_ge_xStar : ∀ t ≥ 0, xStar ≤ u t :=
    ode_ge_of_ge_of_pos hax hpos hu le_rfl hu0.1
  have h_le_u0 : ∀ t ≥ 0, u t ≤ u 0 := by
    rcases eq_or_lt_of_le hu0.1 with h0 | h0
    · intro t ht
      rw [← h0]
      exact ode_le_of_le_of_neg (h0 ▸ hu0.2) hneg hu le_rfl h0.symm.le t ht
    · exact ode_le_of_le_of_neg hu0.2
        (fun x hx => hneg x ⟨h0.trans hx.1, hx.2⟩) hu le_rfl le_rfl
  have h_anti : AntitoneOn u (Set.Ici 0) := by
    intro t₀ ht₀ t₁ ht₁ ht₀₁
    have h0' : u t₀ ∈ Set.Ico xStar b :=
      ⟨h_ge_xStar t₀ ht₀, lt_of_le_of_lt (h_le_u0 t₀ ht₀) hu0.2⟩
    rcases eq_or_lt_of_le h0'.1 with h0 | h0
    · rw [← h0]
      exact ode_le_of_le_of_neg (h0 ▸ h0'.2) hneg hu ht₀ h0.symm.le t₁ ht₀₁
    · exact ode_le_of_le_of_neg h0'.2
        (fun x hx => hneg x ⟨h0.trans hx.1, hx.2⟩) hu ht₀ le_rfl t₁ ht₀₁
  have h_anti_nat : Antitone (fun n : ℕ => u n) := fun m n hmn =>
    h_anti (Nat.cast_nonneg m) (Nat.cast_nonneg n) (Nat.cast_le.mpr hmn)
  have h_bdd_nat : BddBelow (Set.range (fun n : ℕ => u n)) :=
    ⟨xStar, by rintro _ ⟨n, rfl⟩; exact h_ge_xStar n (Nat.cast_nonneg n)⟩
  let L : ℝ := ⨅ n : ℕ, u n
  have h_tendsto_nat : Filter.Tendsto (fun n : ℕ => u n) Filter.atTop (nhds L) :=
    tendsto_atTop_ciInf h_anti_nat h_bdd_nat
  have h_tendsto : Filter.Tendsto u Filter.atTop (nhds L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (h_tendsto_nat.comp (tendsto_nat_ceil_atTop))
      (h_tendsto_nat.comp (tendsto_nat_floor_atTop)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      exact h_anti ht (Nat.cast_nonneg _) (Nat.le_ceil t)
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      exact h_anti (Nat.cast_nonneg _) ht (Nat.floor_le ht)
  have hL_ge : xStar ≤ L := le_ciInf fun n => h_ge_xStar n (Nat.cast_nonneg n)
  have hL_le : L ≤ u 0 := by simpa using ciInf_le h_bdd_nat (0 : ℕ)
  have hfL : f L = 0 := by
    have h_diff : Filter.Tendsto (fun n : ℕ => u (n + 1 : ℕ) - u n) Filter.atTop (nhds 0) := by
      simpa using (h_tendsto_nat.comp (Filter.tendsto_add_atTop_nat 1)).sub h_tendsto_nat
    have h_mvt : ∀ n : ℕ, ∃ c ∈ Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ),
        f (u c) = u (n + 1 : ℕ) - u n := by
      intro n
      have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u (fun τ => f (u τ)) hlt
        (fun τ hτ => (hu τ ((Nat.cast_nonneg n).trans hτ.1)).continuousAt.continuousWithinAt)
        (fun τ hτ => hu τ ((Nat.cast_nonneg n).trans hτ.1.le))
      have hsub : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [hsub, div_one] at hslope
      exact ⟨c, hc, hslope⟩
    choose c hc_mem hc_eq using h_mvt
    have hc_tendsto : Filter.Tendsto c Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun n => (hc_mem n).1.le) tendsto_natCast_atTop_atTop
    have hfc_tendsto : Filter.Tendsto (fun n : ℕ => f (u (c n))) Filter.atTop (nhds (f L)) :=
      (hf.continuousAt.tendsto.comp h_tendsto).comp hc_tendsto
    have hfc_tendsto0 : Filter.Tendsto (fun n : ℕ => f (u (c n))) Filter.atTop (nhds 0) := by
      simpa [hc_eq] using h_diff
    exact tendsto_nhds_unique hfc_tendsto hfc_tendsto0
  have hL_eq : L = xStar := by
    rcases eq_or_lt_of_le hL_ge with h | h
    · exact h.symm
    · exfalso
      exact (hneg L ⟨h, lt_of_le_of_lt hL_le hu0.2⟩).ne hfL
  rwa [hL_eq] at h_tendsto

private lemma tendsto_of_hasDerivAt_eq_of_Ioc {f u : ℝ → ℝ} {a xStar b : ℝ}
    (hf : Continuous f) (hxb : xStar < b)
    (hpos : ∀ x ∈ Set.Ioo a xStar, 0 < f x)
    (hneg : ∀ x ∈ Set.Ioo xStar b, f x < 0)
    (hu : ∀ t ≥ 0, HasDerivAt u (f (u t)) t)
    (hu0 : u 0 ∈ Set.Ioc a xStar) :
    Filter.Tendsto u Filter.atTop (nhds xStar) := by
  have h_le_xStar : ∀ t ≥ 0, u t ≤ xStar :=
    ode_le_of_le_of_neg hxb hneg hu le_rfl hu0.2
  have h_ge_u0 : ∀ t ≥ 0, u 0 ≤ u t := by
    rcases eq_or_lt_of_le hu0.2 with h0 | h0
    · intro t ht
      rw [h0]
      exact ode_ge_of_ge_of_pos (h0 ▸ hu0.1) hpos hu le_rfl h0.symm.le t ht
    · exact ode_ge_of_ge_of_pos hu0.1
        (fun x hx => hpos x ⟨hx.1, hx.2.trans h0⟩) hu le_rfl le_rfl
  have h_mono : MonotoneOn u (Set.Ici 0) := by
    intro t₀ ht₀ t₁ ht₁ ht₀₁
    have h0' : u t₀ ∈ Set.Ioc a xStar :=
      ⟨lt_of_lt_of_le hu0.1 (h_ge_u0 t₀ ht₀), h_le_xStar t₀ ht₀⟩
    rcases eq_or_lt_of_le h0'.2 with h0 | h0
    · rw [h0]
      exact ode_ge_of_ge_of_pos (h0 ▸ h0'.1) hpos hu ht₀ h0.symm.le t₁ ht₀₁
    · exact ode_ge_of_ge_of_pos h0'.1
        (fun x hx => hpos x ⟨hx.1, hx.2.trans h0⟩) hu ht₀ le_rfl t₁ ht₀₁
  have h_mono_nat : Monotone (fun n : ℕ => u n) := fun m n hmn =>
    h_mono (Nat.cast_nonneg m) (Nat.cast_nonneg n) (Nat.cast_le.mpr hmn)
  have h_bdd_nat : BddAbove (Set.range (fun n : ℕ => u n)) :=
    ⟨xStar, by rintro _ ⟨n, rfl⟩; exact h_le_xStar n (Nat.cast_nonneg n)⟩
  let L : ℝ := ⨆ n : ℕ, u n
  have h_tendsto_nat : Filter.Tendsto (fun n : ℕ => u n) Filter.atTop (nhds L) :=
    tendsto_atTop_ciSup h_mono_nat h_bdd_nat
  have h_tendsto : Filter.Tendsto u Filter.atTop (nhds L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (h_tendsto_nat.comp (tendsto_nat_floor_atTop))
      (h_tendsto_nat.comp (tendsto_nat_ceil_atTop)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      exact h_mono (Nat.cast_nonneg _) ht (Nat.floor_le ht)
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      exact h_mono ht (Nat.cast_nonneg _) (Nat.le_ceil t)
  have hL_le : L ≤ xStar := ciSup_le fun n => h_le_xStar n (Nat.cast_nonneg n)
  have hL_ge : u 0 ≤ L := by simpa using le_ciSup h_bdd_nat (0 : ℕ)
  have hfL : f L = 0 := by
    have h_diff : Filter.Tendsto (fun n : ℕ => u (n + 1 : ℕ) - u n) Filter.atTop (nhds 0) := by
      simpa using (h_tendsto_nat.comp (Filter.tendsto_add_atTop_nat 1)).sub h_tendsto_nat
    have h_mvt : ∀ n : ℕ, ∃ c ∈ Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ),
        f (u c) = u (n + 1 : ℕ) - u n := by
      intro n
      have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u (fun τ => f (u τ)) hlt
        (fun τ hτ => (hu τ ((Nat.cast_nonneg n).trans hτ.1)).continuousAt.continuousWithinAt)
        (fun τ hτ => hu τ ((Nat.cast_nonneg n).trans hτ.1.le))
      have hsub : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [hsub, div_one] at hslope
      exact ⟨c, hc, hslope⟩
    choose c hc_mem hc_eq using h_mvt
    have hc_tendsto : Filter.Tendsto c Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun n => (hc_mem n).1.le) tendsto_natCast_atTop_atTop
    have hfc_tendsto : Filter.Tendsto (fun n : ℕ => f (u (c n))) Filter.atTop (nhds (f L)) :=
      (hf.continuousAt.tendsto.comp h_tendsto).comp hc_tendsto
    have hfc_tendsto0 : Filter.Tendsto (fun n : ℕ => f (u (c n))) Filter.atTop (nhds 0) := by
      simpa [hc_eq] using h_diff
    exact tendsto_nhds_unique hfc_tendsto hfc_tendsto0
  have hL_eq : L = xStar := by
    rcases eq_or_lt_of_le hL_le with h | h
    · exact h
    · exfalso
      exact (hpos L ⟨lt_of_lt_of_le hu0.1 hL_ge, h⟩).ne.symm hfL
  rwa [hL_eq] at h_tendsto

private lemma tendsto_of_hasDerivAt_eq_of_Ioo {f u : ℝ → ℝ} {a xStar b : ℝ}
    (hf : Continuous f) (hax : a < xStar) (hxb : xStar < b)
    (hpos : ∀ x ∈ Set.Ioo a xStar, 0 < f x)
    (hneg : ∀ x ∈ Set.Ioo xStar b, f x < 0)
    (hu : ∀ t ≥ 0, HasDerivAt u (f (u t)) t)
    (hu0 : u 0 ∈ Set.Ioo a b) :
    Filter.Tendsto u Filter.atTop (nhds xStar) := by
  rcases le_or_gt (u 0) xStar with hle | hgt
  · exact tendsto_of_hasDerivAt_eq_of_Ioc hf hxb hpos hneg hu ⟨hu0.1, hle⟩
  · exact tendsto_of_hasDerivAt_eq_of_Ico hf hax hpos hneg hu ⟨hgt.le, hu0.2⟩

private lemma continuous_twoSimplexMeanFieldRhs (γ lam μ : ℝ) :
    Continuous (twoSimplexMeanFieldRhs γ lam μ) :=
  continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_twoSimplexMeanFieldRhs γ lam μ x).continuousAt

/-- Nonlinear asymptotic stability in Region `D`: every mean-field trajectory starting at
`m_I 0 ≥ 0` converges to the disease-free equilibrium `0`. -/
theorem regionD_tendsto_zero {γ lam μ : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ)
    (hreg : isTwoSimplexRegionD γ lam μ) {m_I : ℝ → ℝ}
    (hm : ∀ t ≥ 0, HasDerivAt m_I (twoSimplexMeanFieldRhs γ lam μ (m_I t)) t)
    (hm0 : 0 ≤ m_I 0) :
    Filter.Tendsto m_I Filter.atTop (nhds 0) := by
  have hD := twoSimplexDiscriminant_neg_of_regionD hγ hlam hμ hreg
  have hDq : quadraticDiscriminant (μ / 2) (μ / 2 - lam) (lam - γ) < 0 := by
    rwa [← twoSimplexDiscriminant_eq_quadraticDiscriminant]
  have hq_neg : ∀ x : ℝ, (lam - γ) + (μ / 2 - lam) * x - (μ / 2) * x ^ 2 < 0 :=
    quadratic_neg_of_discriminant_neg (half_pos hμ) hDq
  refine tendsto_of_hasDerivAt_eq_of_Ico (b := m_I 0 + 1)
    (continuous_twoSimplexMeanFieldRhs γ lam μ)
    (by norm_num : (-1 : ℝ) < 0) ?_ ?_ hm ⟨hm0, by linarith⟩
  · intro x hx
    rw [twoSimplexMeanFieldRhs_eq_mul]
    exact mul_pos_of_neg_of_neg hx.2 (hq_neg x)
  · intro x hx
    rw [twoSimplexMeanFieldRhs_eq_mul]
    exact mul_neg_of_pos_of_neg hx.1 (hq_neg x)

/-- Nonlinear asymptotic stability in Region `A`: every mean-field trajectory starting at
`m_I 0 ≥ 0` converges to the disease-free equilibrium `0`. -/
theorem regionA_tendsto_zero {γ lam μ : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ)
    (hreg : isTwoSimplexRegionA γ lam μ) {m_I : ℝ → ℝ}
    (hm : ∀ t ≥ 0, HasDerivAt m_I (twoSimplexMeanFieldRhs γ lam μ (m_I t)) t)
    (hm0 : 0 ≤ m_I 0) :
    Filter.Tendsto m_I Filter.atTop (nhds 0) := by
  obtain ⟨hD, hx_lt, hx_up_neg⟩ := regionA_steadyStates hγ hlam hμ hreg
  refine tendsto_of_hasDerivAt_eq_of_Ico (b := m_I 0 + 1)
    (continuous_twoSimplexMeanFieldRhs γ lam μ)
    hx_up_neg ?_ ?_ hm ⟨hm0, by linarith⟩
  · intro x hx
    rw [twoSimplexMeanFieldRhs_factored hμ.ne' hD.le x]
    have h1 : 0 < x - twoSimplexSteadyStateLower γ lam μ := by linarith [hx.1]
    have h2 : 0 < x - twoSimplexSteadyStateUpper γ lam μ := by linarith [hx.1]
    have hneg : -(μ / 2) * x > 0 := mul_pos_of_neg_of_neg (by linarith) hx.2
    exact mul_pos (mul_pos hneg h1) h2
  · intro x hx
    rw [twoSimplexMeanFieldRhs_factored hμ.ne' hD.le x]
    have h1 : 0 < x - twoSimplexSteadyStateLower γ lam μ := by linarith [hx.1]
    have h2 : 0 < x - twoSimplexSteadyStateUpper γ lam μ := by linarith [hx.1]
    have hneg : -(μ / 2) * x < 0 := mul_neg_of_neg_of_pos (by linarith) hx.1
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg h1) h2

/-- Nonlinear global endemic stability in Region `B`: every mean-field trajectory starting at
`m_I 0 > 0` converges to the unique positive steady state `twoSimplexSteadyStateUpper`. -/
theorem regionB_tendsto_upper {γ lam μ : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ)
    (hreg : isTwoSimplexRegionB γ lam μ) {m_I : ℝ → ℝ}
    (hm : ∀ t ≥ 0, HasDerivAt m_I (twoSimplexMeanFieldRhs γ lam μ (m_I t)) t)
    (hm0 : 0 < m_I 0) :
    Filter.Tendsto m_I Filter.atTop (nhds (twoSimplexSteadyStateUpper γ lam μ)) := by
  obtain ⟨hD, hx_low_neg, hx_up_pos, _, _, _⟩ := regionB_steadyStates hγ hlam hμ hreg
  let b : ℝ := max (twoSimplexSteadyStateUpper γ lam μ + 1) (m_I 0 + 1)
  have hxb : twoSimplexSteadyStateUpper γ lam μ < b :=
    lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hm0_lt_b : m_I 0 < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine tendsto_of_hasDerivAt_eq_of_Ioo (continuous_twoSimplexMeanFieldRhs γ lam μ)
    hx_up_pos hxb ?_ ?_ hm ⟨hm0, hm0_lt_b⟩
  · intro x hx
    rw [twoSimplexMeanFieldRhs_factored hμ.ne' hD.le x]
    have h1 : 0 < x - twoSimplexSteadyStateLower γ lam μ := by linarith [hx.1]
    have h2 : x - twoSimplexSteadyStateUpper γ lam μ < 0 := by linarith [hx.2]
    have hneg : -(μ / 2) * x < 0 := mul_neg_of_neg_of_pos (by linarith) hx.1
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hneg h1) h2
  · intro x hx
    rw [twoSimplexMeanFieldRhs_factored hμ.ne' hD.le x]
    have hx_pos : 0 < x := hx_up_pos.trans hx.1
    have h1 : 0 < x - twoSimplexSteadyStateLower γ lam μ := by linarith [hx.1]
    have h2 : 0 < x - twoSimplexSteadyStateUpper γ lam μ := by linarith [hx.1]
    have hneg : -(μ / 2) * x < 0 := mul_neg_of_neg_of_pos (by linarith) hx_pos
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg h1) h2

/-- Nonlinear basin of attraction of `0` in Region `C`: any mean-field trajectory starting in
`[0, x_-)` converges to the disease-free equilibrium `0`. -/
theorem regionC_tendsto_zero {γ lam μ : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ)
    (hreg : isTwoSimplexRegionC γ lam μ) {m_I : ℝ → ℝ}
    (hm : ∀ t ≥ 0, HasDerivAt m_I (twoSimplexMeanFieldRhs γ lam μ (m_I t)) t)
    (hm0_ge : 0 ≤ m_I 0) (hm0_lt : m_I 0 < twoSimplexSteadyStateLower γ lam μ) :
    Filter.Tendsto m_I Filter.atTop (nhds 0) := by
  obtain ⟨hD, hx_low_pos, hx_lt, _⟩ := regionC_steadyStates hγ hlam hμ hreg
  refine tendsto_of_hasDerivAt_eq_of_Ico (continuous_twoSimplexMeanFieldRhs γ lam μ)
    (by norm_num : (-1 : ℝ) < 0) ?_ ?_ hm ⟨hm0_ge, hm0_lt⟩
  · intro x hx
    rw [twoSimplexMeanFieldRhs_factored hμ.ne' hD.le x]
    have h1 : x - twoSimplexSteadyStateLower γ lam μ < 0 := by linarith [hx.2]
    have h2 : x - twoSimplexSteadyStateUpper γ lam μ < 0 := by linarith [hx.2]
    have hpos : 0 < -(μ / 2) * x := mul_pos_of_neg_of_neg (by linarith) hx.2
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hpos h1) h2
  · intro x hx
    rw [twoSimplexMeanFieldRhs_factored hμ.ne' hD.le x]
    have h1 : x - twoSimplexSteadyStateLower γ lam μ < 0 := by linarith [hx.2]
    have h2 : x - twoSimplexSteadyStateUpper γ lam μ < 0 := by linarith [hx.2]
    have hneg : -(μ / 2) * x < 0 := mul_neg_of_neg_of_pos (by linarith) hx.1
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hneg h1) h2

/-- Nonlinear basin of attraction of `x_+` in Region `C`: any mean-field trajectory starting above
the tipping threshold `x_-` converges to the endemic steady state `x_+`. -/
theorem regionC_tendsto_upper {γ lam μ : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ)
    (hreg : isTwoSimplexRegionC γ lam μ) {m_I : ℝ → ℝ}
    (hm : ∀ t ≥ 0, HasDerivAt m_I (twoSimplexMeanFieldRhs γ lam μ (m_I t)) t)
    (hm0_gt : twoSimplexSteadyStateLower γ lam μ < m_I 0) :
    Filter.Tendsto m_I Filter.atTop (nhds (twoSimplexSteadyStateUpper γ lam μ)) := by
  obtain ⟨hD, hx_low_pos, hx_lt, _⟩ := regionC_steadyStates hγ hlam hμ hreg
  let b : ℝ := max (twoSimplexSteadyStateUpper γ lam μ + 1) (m_I 0 + 1)
  have hxb : twoSimplexSteadyStateUpper γ lam μ < b :=
    lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hm0_lt_b : m_I 0 < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine tendsto_of_hasDerivAt_eq_of_Ioo (continuous_twoSimplexMeanFieldRhs γ lam μ)
    hx_lt hxb ?_ ?_ hm ⟨hm0_gt, hm0_lt_b⟩
  · intro x hx
    rw [twoSimplexMeanFieldRhs_factored hμ.ne' hD.le x]
    have hx_pos : 0 < x := hx_low_pos.trans hx.1
    have h1 : 0 < x - twoSimplexSteadyStateLower γ lam μ := sub_pos.mpr hx.1
    have h2 : x - twoSimplexSteadyStateUpper γ lam μ < 0 := sub_neg.mpr hx.2
    have hneg : -(μ / 2) * x < 0 := mul_neg_of_neg_of_pos (by linarith) hx_pos
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hneg h1) h2
  · intro x hx
    rw [twoSimplexMeanFieldRhs_factored hμ.ne' hD.le x]
    have hx_pos : 0 < x := hx_low_pos.trans (hx_lt.trans hx.1)
    have h1 : 0 < x - twoSimplexSteadyStateLower γ lam μ := sub_pos.mpr (hx_lt.trans hx.1)
    have h2 : 0 < x - twoSimplexSteadyStateUpper γ lam μ := sub_pos.mpr hx.1
    have hneg : -(μ / 2) * x < 0 := mul_neg_of_neg_of_pos (by linarith) hx_pos
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg h1) h2

/-! ### Critical Threshold `μ_c = 2γ`, Pairwise Limit, and Small-`μ` Asymptotics -/

/-- Critical triadic infection threshold `μ_c = 2γ`: for `γ > 0` and `μ > 0`, there exists
`λ > 0` lying in the bistable Region `C` if and only if `2γ < μ`. -/
theorem exists_regionC_iff_two_mul_lt {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) :
    (∃ lam > 0, isTwoSimplexRegionC γ lam μ) ↔ 2 * γ < μ := by
  constructor
  · rintro ⟨lam, _, hcurve, _, h2lam⟩
    by_contra hle
    push Not at hle
    have hsq : μ ^ 2 ≤ 2 * μ * γ := by nlinarith
    have hmu_le : μ ≤ Real.sqrt (2 * μ * γ) :=
      Real.le_sqrt_of_sq_le hsq
    linarith
  · intro h2γ
    let lam₀ : ℝ := -μ / 2 + Real.sqrt (2 * μ * γ)
    have hlt_sq : 2 * μ * γ < (μ / 2 + γ) ^ 2 := by nlinarith [sq_pos_of_pos (sub_pos.mpr h2γ)]
    have hsqrt_lt : Real.sqrt (2 * μ * γ) < μ / 2 + γ := by
      rw [Real.sqrt_lt' (by positivity)]
      exact hlt_sq
    have hlam₀_lt : lam₀ < γ := by
      simp only [lam₀]
      linarith
    have hmax_lt : max 0 lam₀ < γ := max_lt hγ hlam₀_lt
    have h0_le : 0 ≤ max 0 lam₀ := le_max_left 0 lam₀
    have hlam₀_le : lam₀ ≤ max 0 lam₀ := le_max_right 0 lam₀
    refine ⟨(max 0 lam₀ + γ) / 2, ?_, ?_, ?_, ?_⟩
    · linarith
    · dsimp [lam₀] at hlam₀_le
      linarith
    · linarith
    · linarith

/-- Specialization of `twoSimplexMeanFieldRhs` to the pairwise limit `μ = 0`. -/
theorem twoSimplexMeanFieldRhs_mu_zero (γ lam x : ℝ) :
    twoSimplexMeanFieldRhs γ lam 0 x = (lam - γ) * x - lam * x ^ 2 := by
  rw [twoSimplexMeanFieldRhs_apply]
  ring

/-- Steady states in the pairwise limit `μ = 0` (`λ ≠ 0`): `x = 0` and `x = 1 - γ / λ`. -/
theorem twoSimplexMeanFieldRhs_mu_zero_roots {γ lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) :
    twoSimplexMeanFieldRhs γ lam 0 x = 0 ↔ x = 0 ∨ x = 1 - γ / lam := by
  rw [twoSimplexMeanFieldRhs_mu_zero]
  have h_id : (lam - γ) * x - lam * x ^ 2 = -lam * x * (x - (1 - γ / lam)) := by
    field_simp [hlam]
    ring
  rw [h_id, mul_eq_zero, mul_eq_zero]
  simp [hlam, sub_eq_zero]

/-- First-order small-`μ` asymptotic approximation `1 - γ / λ + (γ(λ - γ) / (2λ^3)) μ` of the
endemic steady state for `λ > γ`. -/
noncomputable def twoSimplexAsymptotic (γ lam μ : ℝ) : ℝ :=
  1 - γ / lam + γ * (lam - γ) / (2 * lam ^ 3) * μ

/-- Adding any positive `2`-simplex infection rate `μ > 0` strictly increases the endemic steady
state above the pairwise value `1 - γ / λ` whenever `0 < γ < λ`. -/
theorem one_sub_div_lt_twoSimplexSteadyStateUpper {γ lam μ : ℝ} (hγ : 0 < γ) (hlam : γ < lam)
    (hμ : 0 < μ) :
    1 - γ / lam < twoSimplexSteadyStateUpper γ lam μ := by
  have hlam_pos : 0 < lam := hγ.trans hlam
  have hD : 0 < twoSimplexDiscriminant γ lam μ := by
    simp only [twoSimplexDiscriminant]
    positivity
  have hsqrt_pos : 0 < Real.sqrt (twoSimplexDiscriminant γ lam μ) := Real.sqrt_pos.mpr hD
  let L₀ : ℝ := lam - μ / 2 + μ * (1 - γ / lam)
  have hdiff_eq : twoSimplexSteadyStateUpper γ lam μ - (1 - γ / lam) =
      (Real.sqrt (twoSimplexDiscriminant γ lam μ) - L₀) / μ := by
    simp only [twoSimplexSteadyStateUpper, L₀]
    field_simp [hμ.ne']
    ring
  rw [← sub_pos, hdiff_eq]
  refine div_pos ?_ hμ
  by_cases hL₀ : L₀ ≤ 0
  · linarith
  · push Not at hL₀
    have hL₀_sq_lt : L₀ ^ 2 < twoSimplexDiscriminant γ lam μ := by
      have h_id : twoSimplexDiscriminant γ lam μ - L₀ ^ 2 =
          μ ^ 2 * γ * (lam - γ) / lam ^ 2 := by
        simp only [twoSimplexDiscriminant, L₀]
        field_simp [hlam_pos.ne']
        ring
      have hpos : 0 < μ ^ 2 * γ * (lam - γ) / lam ^ 2 := by positivity
      linarith
    have hL₀_lt_sqrt : L₀ < Real.sqrt (twoSimplexDiscriminant γ lam μ) := by
      rw [Real.lt_sqrt (by positivity)]
      exact hL₀_sq_lt
    linarith

private lemma twoSimplexUpper_sub_asymptotic_eq {γ lam μ : ℝ} (hγ : 0 < γ) (hlam : γ < lam)
    (hμ : 0 < μ) (hμ_le : μ ≤ lam) :
    twoSimplexSteadyStateUpper γ lam μ - twoSimplexAsymptotic γ lam μ =
      μ ^ 2 *
        (-γ * (lam - γ) * (lam - 2 * γ) / (2 * lam ^ 4) -
          (γ * (lam - γ) / (2 * lam ^ 3)) ^ 2 * μ) /
        (Real.sqrt (twoSimplexDiscriminant γ lam μ) +
          (lam - μ / 2 + μ * twoSimplexAsymptotic γ lam μ)) := by
  have _ := hμ_le
  have hlam_pos : 0 < lam := hγ.trans hlam
  have hD : 0 ≤ twoSimplexDiscriminant γ lam μ := by
    simp only [twoSimplexDiscriminant]
    positivity
  let L : ℝ := lam - μ / 2 + μ * twoSimplexAsymptotic γ lam μ
  have hL_pos : 0 < L := by
    have h1 : 0 < 1 - γ / lam := sub_pos.mpr ((div_lt_one hlam_pos).mpr hlam)
    have h2 : 0 ≤ γ * (lam - γ) / (2 * lam ^ 3) * μ := by positivity
    have hasymp_pos : 0 < twoSimplexAsymptotic γ lam μ := by
      simp only [twoSimplexAsymptotic]
      linarith
    simp only [L]
    nlinarith
  have hdenom_ne : Real.sqrt (twoSimplexDiscriminant γ lam μ) + L ≠ 0 := by
    linarith [Real.sqrt_nonneg (twoSimplexDiscriminant γ lam μ)]
  have hsq : Real.sqrt (twoSimplexDiscriminant γ lam μ) ^ 2 = twoSimplexDiscriminant γ lam μ :=
    Real.sq_sqrt hD
  have hnum_id : twoSimplexDiscriminant γ lam μ - L ^ 2 =
      μ ^ 3 * (-γ * (lam - γ) * (lam - 2 * γ) / (2 * lam ^ 4) -
        (γ * (lam - γ) / (2 * lam ^ 3)) ^ 2 * μ) := by
    simp only [twoSimplexDiscriminant, L, twoSimplexAsymptotic]
    field_simp [hlam_pos.ne']
    ring
  calc
    twoSimplexSteadyStateUpper γ lam μ - twoSimplexAsymptotic γ lam μ
        = (Real.sqrt (twoSimplexDiscriminant γ lam μ) - L) / μ := by
          simp only [twoSimplexSteadyStateUpper, L]
          field_simp [hμ.ne']
          ring
    _ = (Real.sqrt (twoSimplexDiscriminant γ lam μ) ^ 2 - L ^ 2) /
          (μ * (Real.sqrt (twoSimplexDiscriminant γ lam μ) + L)) := by
          have : Real.sqrt (twoSimplexDiscriminant γ lam μ) ^ 2 - L ^ 2 =
              (Real.sqrt (twoSimplexDiscriminant γ lam μ) - L) *
                (Real.sqrt (twoSimplexDiscriminant γ lam μ) + L) := by ring
          rw [this]
          field_simp [hμ.ne', hdenom_ne]
    _ = μ ^ 2 *
          (-γ * (lam - γ) * (lam - 2 * γ) / (2 * lam ^ 4) -
            (γ * (lam - γ) / (2 * lam ^ 3)) ^ 2 * μ) /
          (Real.sqrt (twoSimplexDiscriminant γ lam μ) + L) := by
          rw [hsq, hnum_id]
          field_simp [hμ.ne', hdenom_ne]

/-- Non-asymptotic quadratic remainder bound `|x_+(μ) - x_asymp(μ)| ≤ C μ^2` for `0 < μ ≤ λ`
when `0 < γ < λ`. -/
theorem twoSimplexUpper_asymptotic_bound {γ lam : ℝ} (hγ : 0 < γ) (hlam : γ < lam) :
    ∃ C > 0, ∀ μ ∈ Set.Ioc 0 lam,
      |twoSimplexSteadyStateUpper γ lam μ - twoSimplexAsymptotic γ lam μ| ≤ C * μ ^ 2 := by
  have hlam_pos : 0 < lam := hγ.trans hlam
  let A : ℝ := |-γ * (lam - γ) * (lam - 2 * γ) / (2 * lam ^ 4)| +
    (γ * (lam - γ) / (2 * lam ^ 3)) ^ 2 * lam + 1
  refine ⟨A / (lam / 2), by positivity, fun μ hμ => ?_⟩
  rw [twoSimplexUpper_sub_asymptotic_eq hγ hlam hμ.1 hμ.2]
  have hD : 0 ≤ twoSimplexDiscriminant γ lam μ := by
    simp only [twoSimplexDiscriminant]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hμ.1.le) (by linarith))
  let L : ℝ := lam - μ / 2 + μ * twoSimplexAsymptotic γ lam μ
  have hL_ge : lam / 2 ≤ L := by
    have h1 : 0 < 1 - γ / lam := sub_pos.mpr ((div_lt_one hlam_pos).mpr hlam)
    have h2 : 0 ≤ γ * (lam - γ) / (2 * lam ^ 3) * μ :=
      mul_nonneg (div_nonneg (mul_nonneg hγ.le (by linarith)) (by positivity)) hμ.1.le
    have hasymp_pos : 0 < twoSimplexAsymptotic γ lam μ := by
      simp only [twoSimplexAsymptotic]
      linarith
    simp only [L]
    nlinarith [hμ.1, hμ.2]
  have hdenom_ge : lam / 2 ≤ Real.sqrt (twoSimplexDiscriminant γ lam μ) + L := by
    linarith [Real.sqrt_nonneg (twoSimplexDiscriminant γ lam μ)]
  have hnum_le : |-γ * (lam - γ) * (lam - 2 * γ) / (2 * lam ^ 4) -
      (γ * (lam - γ) / (2 * lam ^ 3)) ^ 2 * μ| ≤ A := by
    have hnonneg_term : 0 ≤ (γ * (lam - γ) / (2 * lam ^ 3)) ^ 2 * μ :=
      mul_nonneg (sq_nonneg _) hμ.1.le
    calc
      |-γ * (lam - γ) * (lam - 2 * γ) / (2 * lam ^ 4) -
          (γ * (lam - γ) / (2 * lam ^ 3)) ^ 2 * μ|
          ≤ |-γ * (lam - γ) * (lam - 2 * γ) / (2 * lam ^ 4)| +
              |(γ * (lam - γ) / (2 * lam ^ 3)) ^ 2 * μ| := abs_sub _ _
      _ = |-γ * (lam - γ) * (lam - 2 * γ) / (2 * lam ^ 4)| +
            (γ * (lam - γ) / (2 * lam ^ 3)) ^ 2 * μ := by
          rw [abs_of_nonneg hnonneg_term]
      _ ≤ A := by
          simp only [A]
          nlinarith [sq_nonneg (γ * (lam - γ) / (2 * lam ^ 3)), hμ.2]
  rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg μ),
    abs_of_pos (lt_of_lt_of_le (half_pos hlam_pos) hdenom_ge)]
  calc
    μ ^ 2 * |-γ * (lam - γ) * (lam - 2 * γ) / (2 * lam ^ 4) -
        (γ * (lam - γ) / (2 * lam ^ 3)) ^ 2 * μ| /
        (Real.sqrt (twoSimplexDiscriminant γ lam μ) + L)
        ≤ (μ ^ 2 * A) / (lam / 2) := by
          refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_le (sq_nonneg μ))
            (half_pos hlam_pos) hdenom_ge
    _ = A / (lam / 2) * μ ^ 2 := by ring

/-- Exact second-order asymptotic expansion of `twoSimplexSteadyStateUpper` as `μ → 0^+` for
`0 < γ < λ`. -/
theorem twoSimplexUpper_asymptotic {γ lam : ℝ} (hγ : 0 < γ) (hlam : γ < lam) :
    Filter.Tendsto
      (fun μ => (twoSimplexSteadyStateUpper γ lam μ - twoSimplexAsymptotic γ lam μ) / μ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-γ * (lam - γ) * (lam - 2 * γ) / (4 * lam ^ 5))) := by
  have hlam_pos : 0 < lam := hγ.trans hlam
  let g : ℝ → ℝ := fun μ =>
    (-γ * (lam - γ) * (lam - 2 * γ) / (2 * lam ^ 4) -
      (γ * (lam - γ) / (2 * lam ^ 3)) ^ 2 * μ) /
    (Real.sqrt (twoSimplexDiscriminant γ lam μ) +
      (lam - μ / 2 + μ * twoSimplexAsymptotic γ lam μ))
  have hg_cont : ContinuousAt g 0 := by
    have hD_cont : Continuous (fun μ => twoSimplexDiscriminant γ lam μ) := by
      simp only [twoSimplexDiscriminant]
      fun_prop
    have hasymp_cont : Continuous (fun μ => twoSimplexAsymptotic γ lam μ) := by
      simp only [twoSimplexAsymptotic]
      fun_prop
    have hdenom_ne : Real.sqrt (twoSimplexDiscriminant γ lam 0) +
        (lam - 0 / 2 + 0 * twoSimplexAsymptotic γ lam 0) ≠ 0 := by
      have : twoSimplexDiscriminant γ lam 0 = lam ^ 2 := by
        simp [twoSimplexDiscriminant]
      rw [this, Real.sqrt_sq hlam_pos.le]
      linarith
    refine ContinuousAt.div ?_ ?_ hdenom_ne
    · fun_prop
    · exact (Real.continuous_sqrt.continuousAt.comp hD_cont.continuousAt).add (by fun_prop)
  have hg0 : g 0 = -γ * (lam - γ) * (lam - 2 * γ) / (4 * lam ^ 5) := by
    have hD0 : twoSimplexDiscriminant γ lam 0 = lam ^ 2 := by
      simp [twoSimplexDiscriminant]
    simp only [g, hD0, Real.sqrt_sq hlam_pos.le]
    field_simp [hlam_pos.ne']
    ring
  rw [← hg0]
  refine ((hg_cont.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards
    [Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : (0 : ℝ) < lam)))]
    with μ hμ
  rw [twoSimplexUpper_sub_asymptotic_eq hγ hlam hμ.1 hμ.2.le]
  simp only [g]
  field_simp [hμ.1.ne']

/-- Decay of the first-order simplicial perturbation coefficient `γ(λ - γ) / (2λ^3) = O(1 / λ^2)`
as `λ → ∞`. -/
theorem twoSimplexAsymptotic_firstOrderCoeff_isBigO (γ : ℝ) :
    (fun lam : ℝ => γ * (lam - γ) / (2 * lam ^ 3)) =O[Filter.atTop]
      (fun lam : ℝ => 1 / lam ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|γ|, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max 1 |γ|)] with lam hlam
  have hlam1 : 1 ≤ lam := (le_max_left 1 |γ|).trans hlam
  have hlam_abs : |γ| ≤ lam := (le_max_right 1 |γ|).trans hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hsub : |lam - γ| ≤ 2 * lam := by
    calc
      |lam - γ| ≤ |lam| + |γ| := abs_sub lam γ
      _ = lam + |γ| := by rw [abs_of_pos hlam_pos]
      _ ≤ 2 * lam := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * lam ^ 3),
    abs_div, abs_one, abs_of_pos (sq_pos_of_pos hlam_pos)]
  calc
    |γ| * |lam - γ| / (2 * lam ^ 3)
        ≤ |γ| * (2 * lam) / (2 * lam ^ 3) := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsub (abs_nonneg γ)) (by positivity)
    _ = |γ| * (1 / lam ^ 2) := by
          field_simp [hlam_pos.ne']

end Papers.arxiv_2309_12752
