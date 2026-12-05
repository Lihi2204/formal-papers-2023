module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago M. P. de Abreu, Ricardo Miranda
   Martins, "Sharp estimates for the number of limit cycles in discontinuous generalized
   Li\'enard equations", arXiv:2307.09599, https://arxiv.org/abs/2307.09599. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.FixedPoints.RealDegree
public import Papers.arxiv_2307_09599.Defs

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Polar Coordinates, Filippov Crossing Annulus, and Non-Vanishing Brouwer Degree

This module formalizes the geometric and topological reduction of Section 3 (`main.tex:188-302`) of
Abreu and Martins (`arXiv:2307.09599`), proving all results under standard Lean axioms:

1. **Polar coordinates and $\theta$-reparametrization (`main.tex:190-217`)**:
   algebraic polar-to-Cartesian Jacobian identities `polar_cart_jacobian_fst` and
   `polar_cart_jacobian_snd`, second-order Taylor decomposition
   `thetaReparamRHS_eq_firstOrder_add_remainder` of $dr/d\theta = \dot{r}/\dot{\theta}$, uniform
   strict negativity of $\dot{\theta} \le -1/2$ and non-vanishing of the reparametrization
   denominator on compact annuli (`exists_angular_strictly_neg_and_den_ne_zero`), and the two-zone
   splitting `averagedFunc_eq_two_zone_of_pos` of the averaged function $F_0(r)$ for $r > 0$.
2. **Filippov crossing annulus (`\label{proph1}`, `main.tex:262-278`)**:
   explicit Lie derivatives `lieDeriv_switching_upper`, `lieDeriv_switching_lower`, and
   `lieDeriv_switching_prod` along $\{y = 0\}$, and `prop_h1_crossing_annulus` showing every
   trajectory in a compact annulus reaches $\{y = 0\}$ inside the crossing locus $\Sigma^c$ with
   $\dot{\theta} < 0$.
3. **Non-vanishing Brouwer degree (`\label{proph3}`, `main.tex:279-302`)**:
   `prop_h3_brouwer_degree_ne_zero` establishing that every simple positive zero $a > 0$ of $F_0$
   is isolated with nonzero one-dimensional Brouwer degree `Dynamics.brouwerDegree1D`.

## Main declarations

* `Papers.«arxiv-2307.09599».polar_cart_jacobian_fst`,
  `Papers.«arxiv-2307.09599».polar_cart_jacobian_snd`,
  `Papers.«arxiv-2307.09599».thetaReparamRHS_eq_firstOrder_add_remainder`,
  `Papers.«arxiv-2307.09599».exists_angular_strictly_neg_and_den_ne_zero`,
  `Papers.«arxiv-2307.09599».polarPerturbation_eq_upper_of_pos`,
  `Papers.«arxiv-2307.09599».polarPerturbation_eq_lower_of_pos`,
  `Papers.«arxiv-2307.09599».averagedFunc_eq_two_zone_of_pos`.
* `Papers.«arxiv-2307.09599».lieDeriv_switching_upper`,
  `Papers.«arxiv-2307.09599».lieDeriv_switching_lower`,
  `Papers.«arxiv-2307.09599».lieDeriv_switching_prod`,
  `Papers.«arxiv-2307.09599».erratum_lieDeriv_labels_counterexample`,
  `Papers.«arxiv-2307.09599».prop_h1_crossing_annulus`.
* `Papers.«arxiv-2307.09599».prop_h3_brouwer_degree_ne_zero`.

## Source correspondence

* `main.tex`:
  - Section 3 (`main.tex:190-234`): polar coordinate transformation, $\theta$-reparametrization,
    `thetaReparamRHS_eq_firstOrder_add_remainder`, `exists_angular_strictly_neg_and_den_ne_zero`,
    `averagedFunc_eq_two_zone_of_pos`.
  - Proposition 1 (`\label{proph1}`, `main.tex:262-278`): `lieDeriv_switching_upper`,
    `lieDeriv_switching_lower`, `lieDeriv_switching_prod`,
    `erratum_lieDeriv_labels_counterexample`, `prop_h1_crossing_annulus`.
  - Proposition 2 (`\label{proph3}`, `main.tex:279-302`): `prop_h3_brouwer_degree_ne_zero`.

## Formalization notes

* In `main.tex:274-275`, the labels $Xh(p)$ and $Yh(p)$ are swapped in the displayed formulas
  (`-x + \varepsilon g(x)` vs `-x - \varepsilon g(x)`), while their product
  $x^2 - \varepsilon^2 g(x)^2$ is unaffected (`erratum_lieDeriv_labels_counterexample`).
  Here `lieDeriv_switching_upper` and `lieDeriv_switching_lower` record the exact Lie derivatives
  of $X_\varepsilon$ and $Y_\varepsilon$. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Polynomial Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2307_09599

/-! ### 1. Polar Coordinate Identities and $\theta$-Reparametrization -/

/-- First polar-to-Cartesian velocity identity:
$\dot{r} \cos\theta - r \sin\theta \cdot \dot{\theta} = r \sin\theta$. -/
theorem polar_cart_jacobian_fst (f g : ℝ[X]) {ε r θ : ℝ} (hr : r ≠ 0) :
    polarRadialRHS f g ε r θ * Real.cos θ -
      r * Real.sin θ * polarAngularRHS f g ε r θ = r * Real.sin θ := by
  simp only [polarRadialRHS_apply, polarAngularRHS_apply]
  field_simp [hr]
  ring

/-- Second polar-to-Cartesian velocity identity:
$\dot{r} \sin\theta + r \cos\theta \cdot \dot{\theta} = -r \cos\theta - \varepsilon A(r, \theta)$.
-/
theorem polar_cart_jacobian_snd (f g : ℝ[X]) {ε r θ : ℝ} (hr : r ≠ 0) :
    polarRadialRHS f g ε r θ * Real.sin θ +
      r * Real.cos θ * polarAngularRHS f g ε r θ =
      -r * Real.cos θ - ε * polarPerturbation f g r θ := by
  simp only [polarRadialRHS_apply, polarAngularRHS_apply]
  have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  field_simp [hr]
  rw [hsc]
  ring

/-- Second-order Taylor decomposition of the $\theta$-reparametrized radial vector field:
$$\frac{dr}{d\theta} = \varepsilon F(r, \theta) + \varepsilon^2 R(r, \theta, \varepsilon)$$
whenever $r \neq 0$ and $r + \varepsilon \cos\theta \cdot A(r, \theta) \neq 0$. -/
theorem thetaReparamRHS_eq_firstOrder_add_remainder {f g : ℝ[X]} {ε r θ : ℝ}
    (hr : r ≠ 0) (hden : r + ε * Real.cos θ * polarPerturbation f g r θ ≠ 0) :
    thetaReparamRHS f g ε r θ =
      ε * firstOrderAvgIntegrand f g r θ + ε ^ 2 * firstOrderRemainder f g ε r θ := by
  have hang : -1 - ε / r * Real.cos θ * polarPerturbation f g r θ ≠ 0 := by
    intro hzero
    apply hden
    have hmul := congrArg (fun x : ℝ ↦ -r * x) hzero
    simp only [mul_zero] at hmul
    have hid : -r * (-1 - ε / r * Real.cos θ * polarPerturbation f g r θ) =
        r + ε * Real.cos θ * polarPerturbation f g r θ := by
      field_simp [hr]
      ring
    linarith
  have hden3 : -r - ε * polarPerturbation f g r θ * Real.cos θ ≠ 0 := by
    intro h0; apply hden; linarith
  have hden4 : r + ε * polarPerturbation f g r θ * Real.cos θ ≠ 0 := by
    intro h0; apply hden; linarith
  simp only [thetaReparamRHS_apply, polarRadialRHS_apply, polarAngularRHS_apply,
    firstOrderAvgIntegrand_apply, firstOrderRemainder_apply]
  field_simp [hr, hden, hang, hden3, hden4]
  ring

private lemma abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [Real.sign_of_neg hx]
  · simp
  · simp [Real.sign_of_pos hx]

private lemma exists_poly_bound_on_Icc (p : ℝ[X]) (R : ℝ) :
    ∃ M ≥ 0, ∀ x : ℝ, |x| ≤ R → |p.eval x| ≤ M := by
  have hcomp : IsCompact (Set.Icc (-R) R) := isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn p.continuous.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have hxmem : x ∈ Set.Icc (-R) R := abs_le.mp hx
  have hle : ‖p.eval x‖ ≤ M₀ := hM₀ x hxmem
  rw [Real.norm_eq_abs] at hle
  exact hle.trans (le_max_left M₀ 0)

private lemma exists_polarPerturbation_bound (f g : ℝ[X]) {rmax : ℝ} (hrmax : 0 < rmax) :
    ∃ M ≥ 0, ∀ r θ : ℝ, r ∈ Set.Icc 0 rmax → |polarPerturbation f g r θ| ≤ M := by
  obtain ⟨Mf, hMf, hf_bd⟩ := exists_poly_bound_on_Icc f rmax
  obtain ⟨Mg, hMg, hg_bd⟩ := exists_poly_bound_on_Icc g rmax
  refine ⟨Mf * rmax + Mg, by positivity, fun r θ hr ↦ ?_⟩
  have hrcos : |r * Real.cos θ| ≤ rmax := by
    rw [abs_mul, abs_of_nonneg hr.1]
    calc
      r * |Real.cos θ| ≤ rmax * 1 :=
        mul_le_mul hr.2 (Real.abs_cos_le_one θ) (abs_nonneg _) hrmax.le
      _ = rmax := mul_one rmax
  have hrsin : |r * Real.sin θ| ≤ rmax := by
    rw [abs_mul, abs_of_nonneg hr.1]
    calc
      r * |Real.sin θ| ≤ rmax * 1 :=
        mul_le_mul hr.2 (Real.abs_sin_le_one θ) (abs_nonneg _) hrmax.le
      _ = rmax := mul_one rmax
  rw [polarPerturbation_apply]
  calc
    |f.eval (r * Real.cos θ) * (r * Real.sin θ) +
        Real.sign (r * Real.sin θ) * g.eval (r * Real.cos θ)|
      ≤ |f.eval (r * Real.cos θ) * (r * Real.sin θ)| +
          |Real.sign (r * Real.sin θ) * g.eval (r * Real.cos θ)| := abs_add_le _ _
    _ = |f.eval (r * Real.cos θ)| * |r * Real.sin θ| +
          |Real.sign (r * Real.sin θ)| * |g.eval (r * Real.cos θ)| := by
          rw [abs_mul (f.eval (r * Real.cos θ)), abs_mul (Real.sign (r * Real.sin θ))]
    _ ≤ Mf * rmax + 1 * Mg := by
          gcongr
          · exact hf_bd _ hrcos
          · exact abs_sign_le_one _
          · exact hg_bd _ hrcos
    _ = Mf * rmax + Mg := by ring

/-- Uniform angular monotonicity $\dot{\theta} \le -1/2$ and non-vanishing of the
$\theta$-reparametrization denominator on any compact annulus $[r_{\min}, r_{\max}] \subset
(0, \infty)$ for sufficiently small $|\varepsilon|$. -/
theorem exists_angular_strictly_neg_and_den_ne_zero (f g : ℝ[X]) {rmin rmax : ℝ}
    (hrmin : 0 < rmin) (hrmax : rmin < rmax) :
    ∃ ε₀ > 0, ∀ ε r θ : ℝ, |ε| < ε₀ → r ∈ Set.Icc rmin rmax →
      polarAngularRHS f g ε r θ ≤ -1 / 2 ∧
        r + ε * Real.cos θ * polarPerturbation f g r θ ≠ 0 := by
  obtain ⟨MA, hMA, hA_bd⟩ := exists_polarPerturbation_bound f g (hrmin.trans hrmax)
  refine ⟨rmin / (2 * (MA + 1)), by positivity, fun ε r θ hε hr ↦ ?_⟩
  have hr_pos : 0 < r := hrmin.trans_le hr.1
  have hr_mem0 : r ∈ Set.Icc 0 rmax := ⟨hr_pos.le, hr.2⟩
  have hprod : |ε * Real.cos θ * polarPerturbation f g r θ| ≤ r / 2 := by
    rw [abs_mul, abs_mul]
    have h1 : |ε| * |Real.cos θ| * |polarPerturbation f g r θ| ≤ |ε| * 1 * MA := by
      have h12 : |ε| * |Real.cos θ| ≤ |ε| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg ε)
      exact mul_le_mul h12 (hA_bd r θ hr_mem0) (abs_nonneg _) (by positivity)
    have h2 : |ε| * (MA + 1) ≤ rmin / 2 := by
      have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (MA + 1))).mp hε
      linarith
    have h3 : |ε| * 1 * MA ≤ |ε| * (MA + 1) := by nlinarith [abs_nonneg ε]
    linarith [hr.1]
  have hlow : -(r / 2) ≤ ε * Real.cos θ * polarPerturbation f g r θ := (abs_le.mp hprod).1
  refine ⟨?_, ?_⟩
  · rw [polarAngularRHS_apply]
    have hdiv : -(1 / 2 : ℝ) ≤ (ε / r) * Real.cos θ * polarPerturbation f g r θ := by
      have hrew : (ε / r) * Real.cos θ * polarPerturbation f g r θ =
          (ε * Real.cos θ * polarPerturbation f g r θ) / r := by ring
      rw [hrew, le_div_iff₀ hr_pos]
      linarith
    linarith
  · linarith

/-- On the upper half-angle $\theta \in (0, \pi)$ with $r > 0$, `polarPerturbation` evaluates with
$\mathrm{sgn}(r \sin\theta) = +1$. -/
theorem polarPerturbation_eq_upper_of_pos {f g : ℝ[X]} {r θ : ℝ}
    (hr : 0 < r) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    polarPerturbation f g r θ =
      f.eval (r * Real.cos θ) * (r * Real.sin θ) + g.eval (r * Real.cos θ) := by
  have hpos : 0 < r * Real.sin θ := mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  simp [polarPerturbation_apply, Real.sign_of_pos hpos]

/-- On the lower half-angle $\theta \in (\pi, 2\pi)$ with $r > 0$, `polarPerturbation` evaluates
with $\mathrm{sgn}(r \sin\theta) = -1$. -/
theorem polarPerturbation_eq_lower_of_pos {f g : ℝ[X]} {r θ : ℝ}
    (hr : 0 < r) (hθ : θ ∈ Set.Ioo Real.pi (2 * Real.pi)) :
    polarPerturbation f g r θ =
      f.eval (r * Real.cos θ) * (r * Real.sin θ) - g.eval (r * Real.cos θ) := by
  have hsin_neg : Real.sin θ < 0 := by
    have hpos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hθ.1) (by linarith [hθ.2])
    rw [Real.sin_sub_pi] at hpos
    linarith
  have hneg : r * Real.sin θ < 0 := mul_neg_of_pos_of_neg hr hsin_neg
  simp [polarPerturbation_apply, Real.sign_of_neg hneg, sub_eq_add_neg]

private lemma evenPolarIntegral_eq_pi_to_two_pi (g : ℝ[X]) (r : ℝ) :
    (∫ θ in Real.pi..(2 * Real.pi), Real.sin θ * g.eval (r * Real.cos θ)) =
      -evenPolarIntegral g r := by
  rw [evenPolarIntegral_def]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun θ ↦ Real.sin θ * g.eval (r * Real.cos θ)) (2 * Real.pi)
    (a := 0) (b := Real.pi)
  have h1 : 2 * Real.pi - Real.pi = Real.pi := by ring
  have h2 : 2 * Real.pi - 0 = 2 * Real.pi := by ring
  rw [h1, h2] at hcomp
  rw [← hcomp, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [Real.sin_two_pi_sub, Real.cos_two_pi_sub]
  ring

/-- Two-zone decomposition of the first-order averaged function for $r > 0$:
$$F_0(r) = \frac{1}{2\pi} \bigl(I(f, r) + 2 J(g, r)\bigr).$$ -/
theorem averagedFunc_eq_two_zone_of_pos (f g : ℝ[X]) {r : ℝ} (hr : 0 < r) :
    averagedFunc f g r =
      (1 / (2 * Real.pi)) * (oddPolarIntegral f r + 2 * evenPolarIntegral g r) := by
  rw [averagedFunc_def]
  congr 1
  have hcont1_fn : Continuous (fun θ ↦ f.eval (r * Real.cos θ) * r * (Real.sin θ) ^ 2) :=
    ((f.continuous.comp (continuous_const.mul Real.continuous_cos)).mul continuous_const).mul
      (Real.continuous_sin.pow 2)
  have hcont2_fn : Continuous (fun θ ↦ Real.sin θ * g.eval (r * Real.cos θ)) :=
    Real.continuous_sin.mul (g.continuous.comp (continuous_const.mul Real.continuous_cos))
  have h1 : (∫ θ in (0 : ℝ)..Real.pi, firstOrderAvgIntegrand f g r θ) =
      (∫ θ in (0 : ℝ)..Real.pi, f.eval (r * Real.cos θ) * r * (Real.sin θ) ^ 2) +
        evenPolarIntegral g r := by
    rw [evenPolarIntegral_def, ← intervalIntegral.integral_add
      (hcont1_fn.intervalIntegrable 0 Real.pi) (hcont2_fn.intervalIntegrable 0 Real.pi)]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ ↦ ?_)
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
    by_cases hθpi : θ = Real.pi
    · subst hθpi; simp [firstOrderAvgIntegrand_apply]
    · have hmem : θ ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθpi⟩
      rw [firstOrderAvgIntegrand_apply, polarPerturbation_eq_upper_of_pos hr hmem]
      ring
  have h2 : (∫ θ in Real.pi..(2 * Real.pi), firstOrderAvgIntegrand f g r θ) =
      (∫ θ in Real.pi..(2 * Real.pi), f.eval (r * Real.cos θ) * r * (Real.sin θ) ^ 2) +
        evenPolarIntegral g r := by
    have hsub : (∫ θ in Real.pi..(2 * Real.pi), firstOrderAvgIntegrand f g r θ) =
        (∫ θ in Real.pi..(2 * Real.pi), f.eval (r * Real.cos θ) * r * (Real.sin θ) ^ 2) -
          (∫ θ in Real.pi..(2 * Real.pi), Real.sin θ * g.eval (r * Real.cos θ)) := by
      rw [← intervalIntegral.integral_sub
        (hcont1_fn.intervalIntegrable Real.pi (2 * Real.pi))
        (hcont2_fn.intervalIntegrable Real.pi (2 * Real.pi))]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ ↦ ?_)
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
      by_cases hθ2pi : θ = 2 * Real.pi
      · subst hθ2pi; simp [firstOrderAvgIntegrand_apply]
      · have hmem : θ ∈ Set.Ioo Real.pi (2 * Real.pi) := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθ2pi⟩
        rw [firstOrderAvgIntegrand_apply, polarPerturbation_eq_lower_of_pos hr hmem]
        ring
    rw [hsub, evenPolarIntegral_eq_pi_to_two_pi]
    ring
  have hint1 : IntervalIntegrable (firstOrderAvgIntegrand f g r) volume 0 Real.pi := by
    refine ((hcont1_fn.add hcont2_fn).intervalIntegrable 0 Real.pi).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
    by_cases hθpi : θ = Real.pi
    · subst hθpi; simp [firstOrderAvgIntegrand_apply]
    · have hmem : θ ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθpi⟩
      dsimp only [Pi.add_apply]
      rw [firstOrderAvgIntegrand_apply, polarPerturbation_eq_upper_of_pos hr hmem]
      ring
  have hint2 : IntervalIntegrable (firstOrderAvgIntegrand f g r) volume Real.pi (2 * Real.pi) := by
    refine ((hcont1_fn.sub hcont2_fn).intervalIntegrable Real.pi (2 * Real.pi)).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
    by_cases hθ2pi : θ = 2 * Real.pi
    · subst hθ2pi; simp [firstOrderAvgIntegrand_apply]
    · have hmem : θ ∈ Set.Ioo Real.pi (2 * Real.pi) := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθ2pi⟩
      dsimp only [Pi.sub_apply]
      rw [firstOrderAvgIntegrand_apply, polarPerturbation_eq_lower_of_pos hr hmem]
      ring
  have hsplit : (∫ θ in (0 : ℝ)..(2 * Real.pi), firstOrderAvgIntegrand f g r θ) =
      (∫ θ in (0 : ℝ)..Real.pi, firstOrderAvgIntegrand f g r θ) +
        (∫ θ in Real.pi..(2 * Real.pi), firstOrderAvgIntegrand f g r θ) :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hodd : oddPolarIntegral f r =
      (∫ θ in (0 : ℝ)..Real.pi, f.eval (r * Real.cos θ) * r * (Real.sin θ) ^ 2) +
        (∫ θ in Real.pi..(2 * Real.pi), f.eval (r * Real.cos θ) * r * (Real.sin θ) ^ 2) := by
    rw [oddPolarIntegral_def]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont1_fn.intervalIntegrable 0 Real.pi)
      (hcont1_fn.intervalIntegrable Real.pi (2 * Real.pi))).symm
  linarith

/-! ### 2. Proposition 1 (`\label{proph1}`): Filippov Crossing Annulus -/

/-- Lie derivative $(X_\varepsilon h)(x, 0) = -x - \varepsilon g(x)$ of $h(x, y) = y$ along the
upper-half-plane vector field $X_\varepsilon$. -/
theorem lieDeriv_switching_upper (f g : ℝ[X]) (ε x : ℝ) :
    lienardSwitchingForm (lienardUpperField f g ε (x, 0)) = -x - ε * g.eval x := by
  simp [lienardSwitchingForm_apply, lienardUpperField_apply]

/-- Lie derivative $(Y_\varepsilon h)(x, 0) = -x + \varepsilon g(x)$ of $h(x, y) = y$ along the
lower-half-plane vector field $Y_\varepsilon$. -/
theorem lieDeriv_switching_lower (f g : ℝ[X]) (ε x : ℝ) :
    lienardSwitchingForm (lienardLowerField f g ε (x, 0)) = -x + ε * g.eval x := by
  simp [lienardSwitchingForm_apply, lienardLowerField_apply, sub_eq_add_neg]

/-- Product of Lie derivatives along the switching line $\{y = 0\}$:
$(X_\varepsilon h)(x, 0) \cdot (Y_\varepsilon h)(x, 0) = x^2 - \varepsilon^2 g(x)^2$. -/
theorem lieDeriv_switching_prod (f g : ℝ[X]) (ε x : ℝ) :
    lienardSwitchingForm (lienardUpperField f g ε (x, 0)) *
        lienardSwitchingForm (lienardLowerField f g ε (x, 0)) =
      x ^ 2 - ε ^ 2 * (g.eval x) ^ 2 := by
  rw [lieDeriv_switching_upper, lieDeriv_switching_lower]
  ring

/-- Counterexample showing that `Xh(p)` and `Yh(p)` in `main.tex:274-275` have swapped signs:
for $g(x) = 1$, $\varepsilon = 1$, and $p = (0, 0)$, $(X_\varepsilon h)(0, 0) = -1 \neq +1$ and
$(Y_\varepsilon h)(0, 0) = +1 \neq -1$. -/
theorem erratum_lieDeriv_labels_counterexample (f : ℝ[X]) :
    lienardSwitchingForm (lienardUpperField f (1 : ℝ[X]) 1 (0, 0)) = -1 ∧
      lienardSwitchingForm (lienardUpperField f (1 : ℝ[X]) 1 (0, 0)) ≠
        -0 + 1 * (1 : ℝ[X]).eval 0 ∧
      lienardSwitchingForm (lienardLowerField f (1 : ℝ[X]) 1 (0, 0)) = 1 ∧
      lienardSwitchingForm (lienardLowerField f (1 : ℝ[X]) 1 (0, 0)) ≠
        -0 - 1 * (1 : ℝ[X]).eval 0 := by
  rw [lieDeriv_switching_upper, lieDeriv_switching_lower]
  norm_num

/-- **Proposition 1 (`\label{proph1}`, `main.tex:262-278`)**: For any compact annulus
$r_{\min} \le r \le r_{\max}$ with $0 < r_{\min} < r_{\max}$ and all sufficiently small
$|\varepsilon| \neq 0$, every point $(x, 0)$ with $|x| \in [r_{\min}, r_{\max}]$ lies in the
Filippov crossing locus $\Sigma^c$, and the angular velocity $\dot{\theta}(r, \theta)$ is strictly
negative throughout the annulus. -/
theorem prop_h1_crossing_annulus (f g : ℝ[X]) {rmin rmax : ℝ}
    (hrmin : 0 < rmin) (hrmax : rmin < rmax) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
      (∀ x : ℝ, |x| ∈ Set.Icc rmin rmax → IsLienardCrossingPoint f g ε x) ∧
        (∀ r ∈ Set.Icc rmin rmax, ∀ θ : ℝ, polarAngularRHS f g ε r θ < 0) := by
  obtain ⟨Mg, hMg, hg_bd⟩ := exists_poly_bound_on_Icc g rmax
  obtain ⟨ε₁, hε₁, hang⟩ := exists_angular_strictly_neg_and_den_ne_zero f g hrmin hrmax
  refine ⟨min (rmin / (Mg + 1)) ε₁, lt_min (by positivity) hε₁, fun ε _ hε ↦ ?_⟩
  have hε_mg : |ε| < rmin / (Mg + 1) := lt_of_lt_of_le hε (min_le_left _ _)
  have hε_ang : |ε| < ε₁ := lt_of_lt_of_le hε (min_le_right _ _)
  refine ⟨fun x hx ↦ ?_, fun r hr θ ↦ by linarith [(hang ε r θ hε_ang hr).1]⟩
  rw [isLienardCrossingPoint_iff]
  have hprod_eq : (-x - ε * g.eval x) * (-x + ε * g.eval x) = x ^ 2 - ε ^ 2 * (g.eval x) ^ 2 := by
    ring
  rw [hprod_eq]
  have hgx : |g.eval x| ≤ Mg := hg_bd x hx.2
  have habs_lt : |ε * g.eval x| < |x| := by
    rw [abs_mul]
    have h1 : |ε| * |g.eval x| ≤ |ε| * Mg := mul_le_mul_of_nonneg_left hgx (abs_nonneg ε)
    have h2 : |ε| * (Mg + 1) < rmin := (lt_div_iff₀ (by positivity : (0 : ℝ) < Mg + 1)).mp hε_mg
    have h3 : |ε| * Mg ≤ |ε| * (Mg + 1) := by nlinarith [abs_nonneg ε]
    linarith [hx.1]
  have hsq_lt : (ε * g.eval x) ^ 2 < x ^ 2 := sq_lt_sq.mpr habs_lt
  linarith [show (ε * g.eval x) ^ 2 = ε ^ 2 * (g.eval x) ^ 2 by ring]

/-! ### 3. Proposition 2 (`\label{proph3}`): Non-Vanishing Brouwer Degree at Simple Roots -/

private lemma continuousOn_averagedFunc_Ioi (f g : ℝ[X]) :
    ContinuousOn (averagedFunc f g) (Set.Ioi 0) := by
  have hcont_global : Continuous
      (fun r ↦ (1 / (2 * Real.pi)) * (oddPolarIntegral f r + 2 * evenPolarIntegral g r)) := by
    refine continuous_const.mul (Continuous.add ?_ (continuous_const.mul ?_))
    · rw [funext (oddPolarIntegral_def f)]
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 _
      exact ((f.continuous.comp (continuous_fst.mul (Real.continuous_cos.comp continuous_snd))).mul
        continuous_fst).mul ((Real.continuous_sin.comp continuous_snd).pow 2)
    · rw [funext (evenPolarIntegral_def g)]
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 _
      exact (Real.continuous_sin.comp continuous_snd).mul
        (g.continuous.comp (continuous_fst.mul (Real.continuous_cos.comp continuous_snd)))
  exact hcont_global.continuousOn.congr fun r (hr : 0 < r) ↦ averagedFunc_eq_two_zone_of_pos f g hr

/-- **Proposition 2 (`\label{proph3}`, `main.tex:279-302`)**: At every simple positive zero
$a > 0$ of the averaged function $F_0$ (`averagedFunc f g a = 0` with `F_0'(a) = f' ≠ 0`),
there exists an isolating interval $(u, v) \subset (0, \infty)$ around $a$ on which $a$ is the
unique zero of $F_0$ in $[u, v]$ and the one-dimensional Brouwer degree
$\mathrm{deg}_B(F_0, (u, v), 0)$ is nonzero. -/
theorem prop_h3_brouwer_degree_ne_zero {f g : ℝ[X]} {a f' : ℝ}
    (ha_pos : 0 < a) (hfa : averagedFunc f g a = 0)
    (hd : HasDerivAt (averagedFunc f g) f' a) (hf' : f' ≠ 0) :
    ∃ u v : ℝ, 0 < u ∧ a ∈ Set.Ioo u v ∧
      (∀ z ∈ Set.Icc u v \ {a}, averagedFunc f g z ≠ 0) ∧
      Dynamics.brouwerDegree1D (averagedFunc f g) (Set.Ioo u v) 0 ≠ 0 := by
  obtain ⟨r, hr_pos, hcl_sub, ha_mem, huniq, hdeg⟩ :=
    Dynamics.exists_Ioo_subset_and_brouwerDegree_ne_zero_of_hasDerivAt
      (Ioi_mem_nhds ha_pos) (continuousOn_averagedFunc_Ioi f g) hfa hd hf'
  have hcl : closure (Set.Ioo (a - r) (a + r)) = Set.Icc (a - r) (a + r) :=
    closure_Ioo (by linarith)
  rw [hcl] at hcl_sub huniq
  have hu_pos : 0 < a - r := hcl_sub ⟨le_rfl, by linarith⟩
  exact ⟨a - r, a + r, hu_pos, ha_mem, huniq, hdeg⟩

end Papers.arxiv_2307_09599
