module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Eterović, Adele Padgett, "Some
   equations involving the gamma function", arXiv:2310.01658, https://arxiv.org/abs/2310.01658,
   DOI: https://doi.org/10.1090/tran/9361. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_2310_01658.OneVarPuiseux

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Contour.Argument.Rectangle.Basic
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Exponential Plane-Curve Analogue via Rouché Rectangles

Formalization of Proposition 3.11 (`\label{prop:ecexp}`, lines 890–930), including both the
`p(X, Y) = Y` counterexample to the unguarded statement and the sharp Rouché proof for irreducible
`p ∉ ℂ · Y`, of Sebastian Eterović and Adele Padgett, *Some equations involving the gamma function*,
`arXiv:2310.01658` (`transAMS.tex`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.01658».exp_prop_counterexample_Y`: counterexample `p(X, Y) = Y` showing the
  printed statement of Proposition 3.11 requires `p ∉ ℂ · Y`.
- `Papers.«arxiv-2310.01658».infinite_zeros_exp_of_irreducible`: repaired Proposition 3.11 proving
  `{z : ℂ | p(z, exp z) = 0}` is infinite via Rouché's theorem on logarithmic rectangles `R(β)`.

## Source correspondence

- Proposition 3.11 (`\label{prop:ecexp}`, lines 890–930): `exp_prop_counterexample_Y`,
  `infinite_zeros_exp_of_irreducible`.

## Formalization notes

- Proposition 3.11 omits the hypothesis `p ∉ ℂ · Y` (`exp_prop_counterexample_Y`); see
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2310_01658

open Complex Filter Metric Polynomial Set Topology
open scoped Real Interval

/-! ### Part 3: Exponential Analogue (Proposition 3.11, `\label{prop:ecexp}`) -/

section ExponentialAnalogue

/-- Counterexample showing that $p \notin \mathbb{C} \cdot Y$ cannot be omitted for $p(z, \exp z)$:
$p(X, Y) = Y$ is irreducible in $\mathbb{C}[X, Y]$ and depends on $Y$, yet
$\{z \in \mathbb{C} \mid p(z, \exp z) = 0\} = \emptyset$ is finite. -/
theorem exp_prop_counterexample_Y :
    Irreducible (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) ∧
    (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ).degreeOf 1 ≠ 0 ∧
    {z : ℂ | MvPolynomial.eval ![z, Complex.exp z] (MvPolynomial.X (1 : Fin 2)) = 0} = ∅ := by
  refine ⟨?_, by rw [MvPolynomial.degreeOf_X]; simp, by ext z; simp [Complex.exp_ne_zero]⟩
  rw [← MulEquiv.irreducible_iff toPolyInY.toMulEquiv]
  change Irreducible (toPolyInY (MvPolynomial.X 1))
  have hX : toPolyInY (MvPolynomial.X 1) = Polynomial.X := by
    simp [toPolyInY_def, MvPolynomial.finSuccEquiv_X_zero]
  rw [hX]; exact Polynomial.prime_X.irreducible

private lemma mem_slitPlane_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inr hz.ne')

private lemma abs_arg_sub_lt_pi_of_im_pos {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    |z.arg - w.arg| < π := by
  have hz_nn : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hz.le
  have hz_pos : 0 < z.arg := hz_nn.lt_of_ne' fun h0 ↦ by
    have := (Complex.arg_eq_zero_iff.mp h0).2; linarith
  have hz_lt : z.arg < π := (Complex.arg_le_pi z).lt_of_ne fun hpi ↦ by
    have := (Complex.arg_eq_pi_iff.mp hpi).2; linarith
  have hw_nn : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr hw.le
  have hw_pos : 0 < w.arg := hw_nn.lt_of_ne' fun h0 ↦ by
    have := (Complex.arg_eq_zero_iff.mp h0).2; linarith
  have hw_lt : w.arg < π := (Complex.arg_le_pi w).lt_of_ne fun hpi ↦ by
    have := (Complex.arg_eq_pi_iff.mp hpi).2; linarith
  rw [abs_lt]; constructor <;> linarith

/-- Given an algebraic branch $A$ on $\{z \in \text{slitPlane} \mid \|z\| > R_0\}$ with asymptotic
$A(z) / \exp(q \log z) \to c \neq 0$, for every large horizontal line $y_1 > R_1$ there exists
$x_1 \in \mathbb{R}$ such that $\exp(x_1) = \|A(x_1 + i y_1)\| / 4$. -/
private lemma exists_horizontal_level_eq_quarter_norm
    {R₀ R₁ y₁ : ℝ} {A : ℂ → ℂ} {q : ℚ} {c : ℂ}
    (hc_ne : c ≠ 0) (hR₀_pos : 0 < R₀) (hR₁_ge : R₀ ≤ R₁) (hy₁_gt : R₁ + 1 < y₁)
    (hA_an : AnalyticOnNhd ℂ A {z : ℂ | z ∈ Complex.slitPlane ∧ R₀ < ‖z‖})
    (hR₁ : ∀ z : ℂ, z ∈ Complex.slitPlane → R₁ < ‖z‖ →
      ‖A z / Complex.exp ((q : ℂ) * Complex.log z) - c‖ < ‖c‖ / 2) :
    ∃ x₁ : ℝ, Real.exp x₁ = ‖A ((x₁ : ℂ) + (y₁ : ℂ) * I)‖ / 4 := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  have hy₁_pos : 0 < y₁ := by linarith
  have hnorm_ge_y₁ : ∀ x : ℝ, y₁ ≤ ‖(x : ℂ) + (y₁ : ℂ) * I‖ := fun x ↦ by
    have h1 := Complex.abs_im_le_norm ((x : ℂ) + (y₁ : ℂ) * I)
    simpa [abs_of_pos hy₁_pos] using h1
  have hA_bounds : ∀ x : ℝ,
      (‖c‖ / 2) * ‖(x : ℂ) + (y₁ : ℂ) * I‖ ^ (q : ℝ) ≤ ‖A ((x : ℂ) + (y₁ : ℂ) * I)‖ ∧
      ‖A ((x : ℂ) + (y₁ : ℂ) * I)‖ ≤
        (3 * ‖c‖ / 2) * ‖(x : ℂ) + (y₁ : ℂ) * I‖ ^ (q : ℝ) := fun x ↦ by
    set z : ℂ := (x : ℂ) + (y₁ : ℂ) * I
    have hz_pos : 0 < ‖z‖ := by linarith [hnorm_ge_y₁ x]
    have hE_norm : ‖Complex.exp ((q : ℂ) * Complex.log z)‖ = ‖z‖ ^ (q : ℝ) := by
      rw [Complex.norm_exp, show ((q : ℂ) * Complex.log z).re = (q : ℝ) * Real.log ‖z‖ by
        simp [Complex.mul_re, Complex.log_re], Real.rpow_def_of_pos hz_pos, mul_comm]
    have hasym :=
      hR₁ z (mem_slitPlane_of_im_pos (by simp [z, hy₁_pos])) (by linarith [hnorm_ge_y₁ x])
    have hrev1 := norm_sub_norm_le c (c - A z / Complex.exp ((q : ℂ) * Complex.log z))
    rw [sub_sub_cancel, norm_sub_rev, norm_div, hE_norm] at hrev1
    have hrev2 := norm_add_le (A z / Complex.exp ((q : ℂ) * Complex.log z) - c) c
    rw [sub_add_cancel, norm_div, hE_norm] at hrev2
    have hrpow_pos : 0 < ‖z‖ ^ (q : ℝ) := Real.rpow_pos_of_pos hz_pos _
    exact ⟨(le_div_iff₀ hrpow_pos).mp (by linarith), (div_le_iff₀ hrpow_pos).mp (by linarith)⟩
  let φ : ℝ → ℝ := fun x ↦ Real.exp x - ‖A ((x : ℂ) + (y₁ : ℂ) * I)‖ / 4
  have hφ_cont : Continuous φ := by
    refine Real.continuous_exp.sub ((continuous_norm.comp ?_).div_const 4)
    rw [continuous_iff_continuousAt]; intro x
    exact (hA_an _ ⟨mem_slitPlane_of_im_pos (by simp [hy₁_pos]),
      by linarith [hnorm_ge_y₁ x]⟩).continuousAt.comp
      (Complex.continuous_ofReal.add continuous_const).continuousAt
  let k : ℕ := ⌈|(q : ℝ)|⌉₊ + 1
  have hlim_aux : Tendsto (fun t : ℝ ↦ (t + y₁) ^ k * Real.exp (-t)) atTop (𝓝 0) := by
    have h2 :
        Tendsto (fun t : ℝ ↦ Real.exp y₁ * ((t + y₁) ^ k * Real.exp (-(t + y₁))))
          atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := Real.exp y₁)).mul
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
          (tendsto_id.atTop_add tendsto_const_nhds))
    refine h2.congr fun t ↦ ?_
    have hmul_exp : Real.exp y₁ * Real.exp (-(t + y₁)) = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp y₁ * ((t + y₁) ^ k * Real.exp (-(t + y₁)))
      _ = (t + y₁) ^ k * (Real.exp y₁ * Real.exp (-(t + y₁))) := by ring
      _ = (t + y₁) ^ k * Real.exp (-t) := by rw [hmul_exp]
  have hpos_val : ∃ xR : ℝ, 0 < φ xR := by
    have hcoeff_pos : 0 < 3 * ‖c‖ / 8 := by positivity
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim_aux) (1 / (3 * ‖c‖ / 8)) (by positivity)
    let xR : ℝ := max M 1
    have hxR_1 : 1 ≤ xR := le_max_right _ _
    have hdist := hM xR (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), Real.exp_neg,
      ← div_eq_mul_inv] at hdist
    have h2 : (3 * ‖c‖ / 8) * (xR + y₁) ^ k < Real.exp xR := by
      have := mul_lt_mul_of_pos_left ((div_lt_iff₀ (Real.exp_pos xR)).mp hdist) hcoeff_pos
      rwa [← mul_assoc, mul_one_div_cancel hcoeff_pos.ne', one_mul] at this
    have hnorm_le : ‖(xR : ℂ) + (y₁ : ℂ) * I‖ ≤ xR + y₁ := by
      calc ‖(xR : ℂ) + (y₁ : ℂ) * I‖ ≤ ‖(xR : ℂ)‖ + ‖(y₁ : ℂ) * I‖ := norm_add_le _ _
        _ = xR + y₁ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I,
            mul_one, Complex.norm_real, Real.norm_of_nonneg hy₁_pos.le]
    have hqk : (q : ℝ) ≤ (k : ℝ) := by
      have := le_abs_self (q : ℝ); have := Nat.le_ceil |(q : ℝ)|
      dsimp only [k]; push_cast; linarith
    have hrpow_le : ‖(xR : ℂ) + (y₁ : ℂ) * I‖ ^ (q : ℝ) ≤ (xR + y₁) ^ k :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [hnorm_ge_y₁ xR]) hqk).trans
        ((Real.rpow_natCast _ k).le.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_le k))
    have hAb := (hA_bounds xR).2
    have h5 := mul_le_mul_of_nonneg_left hrpow_le hcoeff_pos.le
    exact ⟨xR, by dsimp only [φ]; linarith⟩
  have hneg_val : ∃ xL : ℝ, φ xL < 0 := by
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim_aux) (‖c‖ / 8) (by positivity)
    let t : ℝ := max M 1
    have ht1 : 1 ≤ t := le_max_right _ _
    have hdist := hM t (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have hnorm_le : ‖((-t : ℝ) : ℂ) + (y₁ : ℂ) * I‖ ≤ t + y₁ := by
      calc ‖((-t : ℝ) : ℂ) + (y₁ : ℂ) * I‖ ≤ ‖((-t : ℝ) : ℂ)‖ + ‖(y₁ : ℂ) * I‖ := norm_add_le _ _
        _ = t + y₁ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith),
            norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hy₁_pos.le]
    have hkq : -(k : ℝ) ≤ (q : ℝ) := by
      have := neg_abs_le (q : ℝ); have := Nat.le_ceil |(q : ℝ)|
      dsimp only [k]; push_cast; linarith
    have hrpow_ge : (t + y₁) ^ (-(k : ℝ)) ≤ ‖((-t : ℝ) : ℂ) + (y₁ : ℂ) * I‖ ^ (q : ℝ) := by
      calc (t + y₁) ^ (-(k : ℝ))
        _ = ((t + y₁) ^ (k : ℝ))⁻¹ := Real.rpow_neg (by linarith) _
        _ ≤ (‖((-t : ℝ) : ℂ) + (y₁ : ℂ) * I‖ ^ (k : ℝ))⁻¹ := by
          rw [Real.rpow_natCast, Real.rpow_natCast]
          have hnorm_pos : 0 < ‖((-t : ℝ) : ℂ) + (y₁ : ℂ) * I‖ := by
            linarith [hnorm_ge_y₁ (-t)]
          exact inv_anti₀ (pow_pos hnorm_pos k) (pow_le_pow_left₀ (norm_nonneg _) hnorm_le k)
        _ = ‖((-t : ℝ) : ℂ) + (y₁ : ℂ) * I‖ ^ (-(k : ℝ)) := (Real.rpow_neg (norm_nonneg _) _).symm
        _ ≤ ‖((-t : ℝ) : ℂ) + (y₁ : ℂ) * I‖ ^ (q : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [hnorm_ge_y₁ (-t)]) hkq
    have htk_pos : 0 < (t + y₁) ^ k := by positivity
    have hexp_lt : Real.exp (-t) < (‖c‖ / 8) * (t + y₁) ^ (-(k : ℝ)) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
      have h2 := mul_lt_mul_of_pos_right (by linarith : Real.exp (-t) * (t + y₁) ^ k < ‖c‖ / 8)
        (inv_pos.mpr htk_pos)
      rwa [mul_assoc, mul_inv_cancel₀ htk_pos.ne', mul_one] at h2
    have hAb := (hA_bounds (-t)).1
    have h4 := mul_le_mul_of_nonneg_left hrpow_ge (by positivity : 0 ≤ ‖c‖ / 8)
    exact ⟨-t, by dsimp only [φ]; linarith⟩
  obtain ⟨xL, hxL⟩ := hneg_val
  obtain ⟨xR, hxR⟩ := hpos_val
  have hzero : ∃ x₁ : ℝ, φ x₁ = 0 := by
    by_cases hle : xL ≤ xR
    · obtain ⟨x₁, _, hx₁⟩ := intermediate_value_Icc hle hφ_cont.continuousOn ⟨hxL.le, hxR.le⟩
      exact ⟨x₁, hx₁⟩
    · obtain ⟨x₁, _, hx₁⟩ := intermediate_value_Icc' (le_of_not_ge hle) hφ_cont.continuousOn
        ⟨hxL.le, hxR.le⟩
      exact ⟨x₁, hx₁⟩
  obtain ⟨x₁, hx₁⟩ := hzero
  exact ⟨x₁, sub_eq_zero.mp hx₁⟩

private lemma exp_sub_bdry_lower_bound {w : ℂ} {x₁ y₂ : ℝ} (hw : w ≠ 0)
    (hexp_x₁ : Real.exp x₁ = ‖w‖ / 4)
    (hexp_y₂ : Complex.exp ((y₂ : ℂ) * I) = (-w) / (‖w‖ : ℂ)) :
    ∀ z ∈ frontier (Rectangle ((x₁ : ℂ) + (y₂ : ℂ) * I)
        (((x₁ + 2 : ℝ) : ℂ) + ((y₂ + 2 * π : ℝ) : ℂ) * I)),
      ‖w‖ / 4 < ‖Complex.exp z - w‖ := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let β : ℂ := (x₁ : ℂ) + (y₂ : ℂ) * I
  let wTop : ℂ := ((x₁ + 2 : ℝ) : ℂ) + ((y₂ + 2 * π : ℝ) : ℂ) * I
  intro z hz
  change z ∈ frontier (Rectangle β wTop) at hz
  rw [Complex.frontier_rectangle, Set.mem_union] at hz
  rcases hz with hhoriz | hvert
  · rw [mem_reProdIm] at hhoriz
    have him_eq : z.im = y₂ ∨ z.im = y₂ + 2 * π := by simpa [β, wTop] using hhoriz.2
    have hexp_dir : Complex.exp ((z.im : ℂ) * I) = (-w) / (‖w‖ : ℂ) := by
      rcases him_eq with h1 | h1
      · rw [h1, hexp_y₂]
      · rw [h1, show ((y₂ + 2 * π : ℝ) : ℂ) * I = (y₂ : ℂ) * I + 2 * π * I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hexp_y₂]
    have hexp_eq : Complex.exp z = -((Real.exp z.re / ‖w‖ : ℝ) : ℂ) * w := by
      conv_lhs => rw [← Complex.re_add_im z]
      rw [Complex.exp_add, ← Complex.ofReal_exp, hexp_dir]; push_cast; ring
    have hdiff : Complex.exp z - w = -(((Real.exp z.re / ‖w‖ + 1 : ℝ) : ℂ)) * w := by
      rw [hexp_eq]; push_cast; ring
    rw [hdiff, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : 0 < Real.exp z.re / ‖w‖ := by positivity
    nlinarith
  · rw [mem_reProdIm] at hvert
    rcases (by simpa [β, wTop] using hvert.1 : z.re = x₁ ∨ z.re = x₁ + 2) with hL | hR
    · have hrev := norm_sub_norm_le w (Complex.exp z)
      rw [norm_sub_rev, Complex.norm_exp, hL, hexp_x₁] at hrev; linarith
    · have hrev := norm_sub_norm_le (Complex.exp z) w
      rw [Complex.norm_exp, hR, Real.exp_add, hexp_x₁] at hrev
      have he2 : (7 : ℝ) < Real.exp 2 := by
        have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]; nlinarith
      nlinarith

private lemma exists_zero_exp_sub_in_rectangle {A : ℂ → ℂ} {w : ℂ} {x₁ y₂ R₀ : ℝ}
    (hw : w ≠ 0) (hR₀ : 0 < R₀) (hy₂_gt : R₀ + 1 < y₂)
    (hA_an : AnalyticOnNhd ℂ A {z : ℂ | z ∈ Complex.slitPlane ∧ R₀ < ‖z‖})
    (hexp_x₁ : Real.exp x₁ = ‖w‖ / 4)
    (hexp_y₂ : Complex.exp ((y₂ : ℂ) * I) = (-w) / (‖w‖ : ℂ))
    (hA_close : ∀ z ∈ Rectangle ((x₁ : ℂ) + (y₂ : ℂ) * I)
        (((x₁ + 2 : ℝ) : ℂ) + ((y₂ + 2 * π : ℝ) : ℂ) * I), ‖A z - w‖ < ‖w‖ / 4) :
    ∃ z ∈ Rectangle ((x₁ : ℂ) + (y₂ : ℂ) * I)
        (((x₁ + 2 : ℝ) : ℂ) + ((y₂ + 2 * π : ℝ) : ℂ) * I),
      Complex.exp z = A z := by
  classical
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let β : ℂ := (x₁ : ℂ) + (y₂ : ℂ) * I
  let wTop : ℂ := ((x₁ + 2 : ℝ) : ℂ) + ((y₂ + 2 * π : ℝ) : ℂ) * I
  have hre_le : β.re ≤ wTop.re := by simp [β, wTop]
  have him_le : β.im ≤ wTop.im := by simp [β, wTop]; linarith [Real.pi_pos]
  have hbdry : ∀ z ∈ frontier (Rectangle β wTop), ‖w‖ / 4 < ‖Complex.exp z - w‖ :=
    exp_sub_bdry_lower_bound hw hexp_x₁ hexp_y₂
  let U : Set ℂ := {z : ℂ | 0 < z.im ∧ R₀ < ‖z‖}
  let β' : ℂ := ((x₁ - 1 / 2 : ℝ) : ℂ) + ((y₂ - 1 / 2 : ℝ) : ℂ) * I
  let wTop' : ℂ := ((x₁ + 5 / 2 : ℝ) : ℂ) + ((y₂ + 2 * π + 1 / 2 : ℝ) : ℂ) * I
  let U' : Set ℂ := Ioo β'.re wTop'.re ×ℂ Ioo β'.im wTop'.im
  have hR_sub_U' : Rectangle β wTop ⊆ U' := fun z hz ↦ by
    rw [Rectangle, mem_reProdIm, uIcc_of_le hre_le, uIcc_of_le him_le] at hz
    simp only [β, wTop, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add, mem_Icc] at hz
    rw [mem_reProdIm]
    simp only [β', wTop', add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add, mem_Ioo]
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨by linarith [hz.2.1],
      by linarith [hz.2.2]⟩⟩
  have hU'_sub_K : U' ⊆ Rectangle β' wTop' := fun z hz ↦ by
    rw [mem_reProdIm] at hz
    rw [Rectangle, mem_reProdIm, uIcc_of_le (by simp [β', wTop']; linarith),
      uIcc_of_le (by simp [β', wTop']; linarith [Real.pi_pos])]
    exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have hK_sub_U : Rectangle β' wTop' ⊆ U := fun z hz ↦ by
    rw [Rectangle, mem_reProdIm, uIcc_of_le (by simp [β', wTop']; linarith),
      uIcc_of_le (by simp [β', wTop']; linarith [Real.pi_pos])] at hz
    simp only [β', wTop', add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add, mem_Icc] at hz
    have him_pos : 0 < z.im := by linarith [hz.2.1]
    have him := Complex.abs_im_le_norm z; rw [abs_of_pos him_pos] at him
    exact ⟨him_pos, by linarith [hz.2.1]⟩
  have hRU : Rectangle β wTop ⊆ U := hR_sub_U'.trans (hU'_sub_K.trans hK_sub_U)
  let f : ℂ → ℂ := fun z ↦ Complex.exp z - w
  let g : ℂ → ℂ := fun z ↦ Complex.exp z - A z
  have hf_an : AnalyticOnNhd ℂ f U := (analyticOnNhd_id.cexp).sub analyticOnNhd_const
  have hg_an : AnalyticOnNhd ℂ g U :=
    (analyticOnNhd_id.cexp).sub (hA_an.mono fun z hz ↦ ⟨mem_slitPlane_of_im_pos hz.1, hz.2⟩)
  let z₀ : ℂ := ((Real.log ‖w‖ : ℝ) : ℂ) + ((y₂ + π : ℝ) : ℂ) * I
  have hz₀_mem_int : z₀ ∈ Ioo β.re wTop.re ×ℂ Ioo β.im wTop.im := by
    have he2 : (4 : ℝ) < Real.exp 2 := by
      have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]; nlinarith
    have hre1 : x₁ < Real.log ‖w‖ := (Real.lt_log_iff_exp_lt hw_pos).mpr (by linarith)
    have hre2 : Real.log ‖w‖ < x₁ + 2 :=
      (Real.log_lt_iff_lt_exp hw_pos).mpr (by rw [Real.exp_add, hexp_x₁]; nlinarith)
    rw [mem_reProdIm]
    exact ⟨⟨by simpa [β, wTop, z₀] using hre1, by simpa [β, wTop, z₀] using hre2⟩,
      ⟨by simp [β, z₀, Real.pi_pos], by simp [wTop, z₀]; linarith [Real.pi_pos]⟩⟩
  have hf_z₀ : f z₀ = 0 := by
    dsimp only [f, z₀]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hw_pos,
      show ((y₂ + π : ℝ) : ℂ) * I = (y₂ : ℂ) * I + (π : ℂ) * I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, hexp_y₂]
    have hnorm_ne : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hw_pos.ne'
    field_simp [hnorm_ne]; ring
  have hβ_fr : β ∈ frontier (Rectangle β wTop) := by
    simpa using Complex.rectBoundary_mem_frontier (z := β) (w := wTop) 0
  have hf_β_ne : f β ≠ 0 := norm_pos_iff.mp (by linarith [hbdry β hβ_fr])
  have hg_β_ne : g β ≠ 0 := by
    have hrev := norm_sub_norm_le (f β) (A β - w)
    rw [show f β - (A β - w) = g β by dsimp only [f, g]; ring] at hrev
    exact norm_pos_iff.mp (by
      linarith [hbdry β hβ_fr,
        hA_close β ((Complex.isClosed_rectangle β wTop).frontier_subset hβ_fr)])
  have hβ_mem_K : β ∈ Rectangle β' wTop' :=
    hU'_sub_K (hR_sub_U' ((Complex.isClosed_rectangle β wTop).frontier_subset hβ_fr))
  have hf_fin : {z ∈ Rectangle β' wTop' | f z = 0}.Finite :=
    (hf_an.mono hK_sub_U).finite_setOf_mem_and_eq_zero_of_isCompact
      (Complex.convex_rectangle β' wTop').isPreconnected hβ_mem_K hf_β_ne
      (isCompact_uIcc.reProdIm isCompact_uIcc) Subset.rfl
  have hg_fin : {z ∈ Rectangle β' wTop' | g z = 0}.Finite :=
    (hg_an.mono hK_sub_U).finite_setOf_mem_and_eq_zero_of_isCompact
      (Complex.convex_rectangle β' wTop').isPreconnected hβ_mem_K hg_β_ne
      (isCompact_uIcc.reProdIm isCompact_uIcc) Subset.rfl
  let S : Finset ℂ := hf_fin.toFinset ∪ hg_fin.toFinset
  have hrouche := TauCeti.rouche_nullHomologous
    (f := f) (g := g) (U := U') (S := S) (γ := Complex.rectBoundary β wTop) (a := 0) (b := 4)
    (isOpen_Ioo.reProdIm isOpen_Ioo) (hf_an.mono (hU'_sub_K.trans hK_sub_U))
    (hg_an.mono (hU'_sub_K.trans hK_sub_U))
    (fun z hz hfz ↦ Finset.mem_union_left _ (hf_fin.mem_toFinset.mpr ⟨hU'_sub_K hz, hfz⟩))
    (fun z hz hgz ↦ Finset.mem_union_right _ (hg_fin.mem_toFinset.mpr ⟨hU'_sub_K hz, hgz⟩))
    (Complex.isPiecewiseC1On_rectBoundary β wTop)
    (fun t _ ↦ hR_sub_U' (Complex.rectBoundary_mem_rectangle t)) (by simp)
    (TauCeti.Contour.isNullHomologous_rectBoundary hR_sub_U')
    (fun t _ ↦ by
      have hfr := Complex.rectBoundary_mem_frontier (z := β) (w := wTop) t
      rw [show f (Complex.rectBoundary β wTop t) - g (Complex.rectBoundary β wTop t) =
        A (Complex.rectBoundary β wTop t) - w by dsimp only [f, g]; ring]
      exact (hA_close _ ((Complex.isClosed_rectangle β wTop).frontier_subset hfr)).trans
        (hbdry _ hfr))
  have hz₀_mem_rect : z₀ ∈ Rectangle β wTop := by
    rw [Rectangle, mem_reProdIm, uIcc_of_le hre_le, uIcc_of_le him_le]
    exact ⟨⟨hz₀_mem_int.1.1.le, hz₀_mem_int.1.2.le⟩, ⟨hz₀_mem_int.2.1.le, hz₀_mem_int.2.2.le⟩⟩
  have hord_z₀ : analyticOrderNatAt f z₀ = 1 := by
    have hd : deriv f z₀ = Complex.exp z₀ := ((Complex.hasDerivAt_exp z₀).sub_const w).deriv
    rw [analyticOrderNatAt,
      (hf_an z₀ (hRU hz₀_mem_rect)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
        hf_z₀ (by rw [hd]; exact Complex.exp_ne_zero z₀)]
    rfl
  have hlhs_pos : 0 < (∑ z ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary β wTop) 0 4 z *
      (analyticOrderNatAt f z : ℂ)).re := by
    rw [Complex.re_sum]
    have hnn : ∀ z ∈ S, 0 ≤ (TauCeti.Contour.windingNumber (Complex.rectBoundary β wTop) 0 4 z *
        (analyticOrderNatAt f z : ℂ)).re := fun z _ ↦ by
      by_cases hfr : z ∈ frontier (Rectangle β wTop)
      · have hne : f z ≠ 0 := norm_pos_iff.mp (by linarith [hbdry z hfr])
        have h0 : analyticOrderNatAt f z = 0 := by
          have hzU : z ∈ U := hRU ((Complex.isClosed_rectangle β wTop).frontier_subset hfr)
          rw [analyticOrderNatAt, (hf_an z hzU).analyticOrderAt_eq_zero.mpr hne]
          rfl
        simp [h0]
      · by_cases hmem : z ∈ Rectangle β wTop
        · rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one
            (Complex.mem_Ioo_reProdIm_of_mem_rectangle hre_le him_le hmem hfr)]; simp
        · rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hmem]; simp
    have hz₀_S : z₀ ∈ S :=
      Finset.mem_union_left _ (hf_fin.mem_toFinset.mpr ⟨hU'_sub_K (hR_sub_U' hz₀_mem_rect), hf_z₀⟩)
    have hle := Finset.single_le_sum
      (f := fun z ↦ (TauCeti.Contour.windingNumber (Complex.rectBoundary β wTop) 0 4 z *
        (analyticOrderNatAt f z : ℂ)).re) hnn hz₀_S
    rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one hz₀_mem_int, hord_z₀] at hle
    simp only [one_mul, Nat.cast_one, one_re] at hle; linarith
  rw [hrouche] at hlhs_pos
  have hex_g : ∃ z ∈ S,
      TauCeti.Contour.windingNumber (Complex.rectBoundary β wTop) 0 4 z *
        (analyticOrderNatAt g z : ℂ) ≠ 0 := by
    by_contra hall; push Not at hall
    rw [Finset.sum_eq_zero hall, Complex.zero_re] at hlhs_pos; exact lt_irrefl 0 hlhs_pos
  obtain ⟨z, _, hzg_ne⟩ := hex_g
  have hz_rect : z ∈ Rectangle β wTop := by
    by_contra hnot
    exact left_ne_zero_of_mul hzg_ne (TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnot)
  have hgz : g z = 0 := by
    by_contra hne
    have h0 : analyticOrderNatAt g z = 0 := by
      rw [analyticOrderNatAt, (hg_an z (hRU hz_rect)).analyticOrderAt_eq_zero.mpr hne]; rfl
    exact right_ne_zero_of_mul hzg_ne (by simp [h0])
  exact ⟨z, hz_rect, sub_eq_zero.mp hgz⟩

/-- For every irreducible bivariate polynomial $p \in \mathbb{C}[X, Y]$ depending on $Y$ and not a
scalar multiple of $Y$, the set $\{z \in \mathbb{C} \mid p(z, \exp z) = 0\}$ is infinite.

Proved via a Rouch\'e argument on rectangles $[x_1, x_1 + 2] \times [y_2, y_2 + 2\pi]$ in the upper
half-plane using `exists_algBranch_at_infinity` and `TauCeti.rouche_nullHomologous`. -/
theorem infinite_zeros_exp_of_irreducible {p : MvPolynomial (Fin 2) ℂ}
    (hp : Irreducible p) (hY : p.degreeOf 1 ≠ 0)
    (hnotY : ¬ ∃ c : ℂ, p = MvPolynomial.C c * MvPolynomial.X 1) :
    {z : ℂ | MvPolynomial.eval ![z, Complex.exp z] p = 0}.Infinite := by
  classical
  obtain ⟨R₀, hR₀_pos, A, q, c, hc_ne, hA_an, hA_root, hA_asymp, hA_rel⟩ :=
    exists_algBranch_at_infinity hp hY hnotY
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  obtain ⟨R₁, hR₁_ge, hR₁⟩ := hA_asymp (‖c‖ / 2) (by positivity)
  obtain ⟨N, hN_ge, hN⟩ := hA_rel (1 / 4) 13 (by norm_num) (by norm_num)
  suffices hbig : ∀ Y₀ : ℝ, ∃ z : ℂ, Y₀ < z.im ∧ MvPolynomial.eval ![z, Complex.exp z] p = 0 by
    intro hfin
    let S : Finset ℂ := hfin.toFinset
    let Y₀ : ℝ := (S.image Complex.im).sup' (by
      by_cases hne : S.Nonempty
      · exact hne.image _
      · exfalso; obtain ⟨z, _, hz⟩ := hbig 0; exact hne ⟨z, hfin.mem_toFinset.mpr hz⟩) id
    obtain ⟨z, hz_im, hz_zero⟩ := hbig Y₀
    have hle : z.im ≤ Y₀ :=
      Finset.le_sup' id (Finset.mem_image_of_mem Complex.im (hfin.mem_toFinset.mpr hz_zero))
    linarith
  intro Y₀
  let y₁ : ℝ := max Y₀ (max N (max R₁ R₀)) + 15
  have hy₁_gt_R₁ : R₁ + 14 < y₁ := by
    have : R₁ ≤ max Y₀ (max N (max R₁ R₀)) :=
      (le_max_left R₁ R₀).trans ((le_max_right N _).trans (le_max_right Y₀ _))
    linarith
  have hy₁_gt_N : N + 14 < y₁ := by
    have : N ≤ max Y₀ (max N (max R₁ R₀)) := (le_max_left N _).trans (le_max_right Y₀ _)
    linarith
  have hy₁_gt_Y₀ : Y₀ + 14 < y₁ := by linarith [le_max_left Y₀ (max N (max R₁ R₀))]
  have hy₁_pos : 0 < y₁ := by linarith
  obtain ⟨x₁, hexp_x₁⟩ := exists_horizontal_level_eq_quarter_norm (y₁ := y₁) hc_ne hR₀_pos hR₁_ge
    (by linarith) hA_an hR₁
  let ξ : ℂ := (x₁ : ℂ) + (y₁ : ℂ) * I
  have hξ_norm : y₁ ≤ ‖ξ‖ := by
    have h1 := Complex.abs_im_le_norm ξ; simpa [ξ, abs_of_pos hy₁_pos] using h1
  have hξ_slit : ξ ∈ Complex.slitPlane := mem_slitPlane_of_im_pos (by simp [ξ, hy₁_pos])
  have hAξ_ne : A ξ ≠ 0 := (hA_root ξ hξ_slit (by linarith)).2
  have hAξ_pos : 0 < ‖A ξ‖ := norm_pos_iff.mpr hAξ_ne
  let θ : ℝ := (-A ξ).arg
  let kint : ℤ := ⌈(y₁ - θ) / (2 * π)⌉
  let y₂ : ℝ := θ + (kint : ℝ) * (2 * π)
  have h2pi_pos : 0 < 2 * π := by positivity
  have hy₂_ge : y₁ ≤ y₂ := by
    have h2 := (div_le_iff₀ h2pi_pos).mp (Int.le_ceil ((y₁ - θ) / (2 * π)))
    dsimp only [y₂]; linarith
  have hy₂_lt : y₂ < y₁ + 2 * π := by
    have h2 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((y₁ - θ) / (2 * π))) h2pi_pos
    have h3 : ((y₁ - θ) / (2 * π) + 1) * (2 * π) = (y₁ - θ) + 2 * π := by field_simp
    dsimp only [y₂]; linarith
  let β : ℂ := (x₁ : ℂ) + (y₂ : ℂ) * I
  let wTop : ℂ := ((x₁ + 2 : ℝ) : ℂ) + ((y₂ + 2 * π : ℝ) : ℂ) * I
  have hre_le : β.re ≤ wTop.re := by simp [β, wTop]
  have him_le : β.im ≤ wTop.im := by simp [β, wTop]; linarith [Real.pi_pos]
  have hRect_dist : ∀ z ∈ Rectangle β wTop, ‖z - ξ‖ ≤ 13 := fun z hz ↦ by
    rw [Rectangle, mem_reProdIm, uIcc_of_le hre_le, uIcc_of_le him_le] at hz
    simp only [β, wTop, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add, mem_Icc] at hz
    have hdx : |z.re - x₁| ≤ 2 := abs_le.mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    have hdy : |z.im - y₁| ≤ 4 * π :=
      abs_le.mpr ⟨by linarith [hz.2.1, Real.pi_pos], by linarith [hz.2.2, Real.pi_pos]⟩
    have hsq : ‖z - ξ‖ ^ 2 ≤ 13 ^ 2 := by
      have hre_sub : (z - ξ).re = z.re - x₁ := by simp [ξ]
      have him_sub : (z - ξ).im = z.im - y₁ := by simp [ξ]
      rw [Complex.sq_norm, Complex.normSq_apply, hre_sub, him_sub]
      have h1 : (z.re - x₁) * (z.re - x₁) ≤ 2 ^ 2 := by
        rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdx 2
      have h2 : (z.im - y₁) * (z.im - y₁) ≤ (4 * π) ^ 2 := by
        rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdy 2
      have hpi_lt : π < 3.15 := Real.pi_lt_d2
      nlinarith [Real.pi_pos]
    nlinarith [norm_nonneg (z - ξ)]
  have hRect_im : ∀ z ∈ Rectangle β wTop, 0 < z.im := fun z hz ↦ by
    rw [Rectangle, mem_reProdIm, uIcc_of_le him_le] at hz
    simp only [β, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add, mem_Icc] at hz
    linarith [hz.2.1]
  have hRect_norm : ∀ z ∈ Rectangle β wTop, R₀ < ‖z‖ := fun z hz ↦ by
    have him := Complex.abs_im_le_norm z; rw [abs_of_pos (hRect_im z hz)] at him
    rw [Rectangle, mem_reProdIm, uIcc_of_le him_le] at hz
    simp only [β, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add, mem_Icc] at hz
    linarith [hz.2.1]
  have hA_close : ∀ z ∈ Rectangle β wTop, ‖A z - A ξ‖ < ‖A ξ‖ / 4 := fun z hz ↦ by
    have hzw : ξ + (z - ξ) = z := add_sub_cancel ξ z
    have h := hN ξ (z - ξ) hξ_slit (by rw [hzw]; exact mem_slitPlane_of_im_pos (hRect_im z hz))
      (by rw [hzw]; exact abs_arg_sub_lt_pi_of_im_pos (hRect_im z hz) (by simp [ξ, hy₁_pos]))
      (by linarith) (hRect_dist z hz)
    rw [hzw] at h; linarith
  have hexp_y₂ : Complex.exp ((y₂ : ℂ) * I) = (-A ξ) / (‖A ξ‖ : ℂ) := by
    have hsub : ((y₂ : ℂ) * I) = ((θ : ℂ) * I) + (kint : ℂ) * (2 * π * I) := by
      dsimp only [y₂]; push_cast; ring
    rw [Complex.exp_eq_exp_iff_exists_int.mpr ⟨kint, hsub⟩]
    have hpolar := Complex.norm_mul_exp_arg_mul_I (-A ξ); rw [norm_neg] at hpolar
    rw [eq_div_iff (by exact_mod_cast hAξ_pos.ne'), mul_comm]; exact hpolar
  obtain ⟨z, hz_rect, hgz⟩ := exists_zero_exp_sub_in_rectangle hAξ_ne hR₀_pos (by linarith) hA_an
    hexp_x₁ hexp_y₂ hA_close
  refine ⟨z, ?_, ?_⟩
  · rw [Rectangle, mem_reProdIm, uIcc_of_le him_le] at hz_rect
    simp only [β, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add, mem_Icc] at hz_rect
    linarith [hz_rect.2.1]
  · rw [hgz]
    exact (hA_root z (mem_slitPlane_of_im_pos (hRect_im z hz_rect)) (hRect_norm z hz_rect)).1

end ExponentialAnalogue

end Papers.arxiv_2310_01658
