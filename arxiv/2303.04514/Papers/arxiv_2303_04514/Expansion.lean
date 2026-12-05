module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michel Waldschmidt, "Lidstone interpolation I. One variable", arXiv:2303.04514v1,
https://arxiv.org/abs/2303.04514v1. Original paper copyright (c) 2023 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2303_04514/README.md. -/

public import PaperLib.Analysis.Complex.ExponentialType.OrderType
public import Papers.arxiv_2303_04514.GeneratingSeries

import PaperLib.Analysis.Complex.ExponentialType.BorelTransform
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Poritsky--Whittaker Lidstone Expansion of Entire Functions

This module formalizes the Poritsky--Whittaker Lidstone expansion theorem for entire functions of
exponential type strictly less than $\pi$ via the Borel--Laplace transform and Cauchy--Borel
inversion, together with its direct corollaries from Section 6 of Michel Waldschmidt's
*"Lidstone interpolation I. One variable"* (`arXiv:2303.04514v1`): polynomiality from eventually
vanishing even-order derivatives at $0$ and $1$, the derivation of the generating series formulas
$M_1(\zeta, z) = \sinh(\zeta z) / \sinh(\zeta)$ and
$M_0(\zeta, z) = \cosh(\zeta z) - \sinh(\zeta z)\coth(\zeta)$ from the expansion of
$z \mapsto e^{\zeta z}$ and $z \mapsto e^{-\zeta z}$, the repaired exponential generating
function for Bernoulli polynomials together with counterexamples to the printed
$t(e^{tz} - 1)/(e^t - 1)$ variant, and a concrete specialization to $f = \exp$.

## Main declarations

- `Lidstone.summable_norm_lidstone_zero_term`, `Lidstone.summable_norm_lidstone_one_term`:
  absolute convergence of the two Lidstone series
  $\sum_{k \ge 0} f^{(2k)}(0)\,\Lambda_{2k, 0}(z)$ and
  $\sum_{k \ge 0} f^{(2k)}(1)\,\Lambda_{2k, 1}(z)$ for any entire function $f$ of exponential
  type $< \pi$ and every $z \in \mathbb{C}$.
- `Lidstone.lidstone_expansion_entire`, `Lidstone.lidstone_expansion_entire_eq`: the
  Poritsky--Whittaker expansion theorem establishing both absolute convergence and the identity
  $f(z) = \sum_{k \ge 0} f^{(2k)}(0)\,\Lambda_{2k, 0}(z)
  + \sum_{k \ge 0} f^{(2k)}(1)\,\Lambda_{2k, 1}(z)$.
- `Lidstone.exists_polynomial_of_lidstone_expansion_entire`: deduction of Poritsky--Whittaker
  polynomiality from the Lidstone expansion theorem.
- `Lidstone.lidstoneGenSeriesOne_eq_sinh_div_of_expansion`,
  `Lidstone.lidstoneGenSeriesZero_eq_cosh_sub_sinh_mul_coth_of_expansion`: deduction of the
  generating series formulas for $M_1(\zeta, z)$ and $M_0(\zeta, z)$ ($0 < |\zeta| < \pi$) from
  the Lidstone expansion applied to $z \mapsto e^{\zeta z}$ and $z \mapsto e^{-\zeta z}$.
- `Lidstone.hasSum_bernoulli_generating_function`,
  `Lidstone.bernoulli_printed_genSeries_discrepancy_at_zero`,
  `Lidstone.bernoulli_subtracted_lidstone_discrepancy`: repaired exponential generating function
  $t e^{tz} / (e^t - 1) = \sum_{n=0}^{\infty} B_n(z) t^n / n!$ ($0 < |t| < 2\pi$) and
  counterexample witnesses for the printed $t(e^{tz} - 1)/(e^t - 1)$ formula.
- `Lidstone.lidstone_expansion_cexp`: explicit specialization of the Lidstone expansion to
  $f(z) = e^z$.

## Source correspondence

Corresponds to Section 6 (, lines 516–716) of Michel Waldschmidt,
*"Lidstone interpolation I. One variable"*, `arXiv:2303.04514v1`:
- `Theorem:Poritsky` (lines 520–530 and 691–715): `summable_norm_lidstone_zero_term`,
  `summable_norm_lidstone_one_term`, `lidstone_expansion_entire`, `lidstone_expansion_entire_eq`.
- Deduction of `TheoremPoristkyUnicite-n=1` from `Theorem:Poritsky` (line 532):
  `exists_polynomial_of_lidstone_expansion_entire`.
- Deduction of `Equation:SerieGeneratriceUneVariableM1` and
  `Equation:SerieGeneratriceUneVariableM0` (`Corollary:generatingseries`) via
  `Equation:ExpansionExpzetaz` from `Theorem:Poritsky` (lines 541–589):
  `lidstoneGenSeriesOne_eq_sinh_div_of_expansion`,
  `lidstoneGenSeriesZero_eq_cosh_sub_sinh_mul_coth_of_expansion`.
- Bernoulli generating series remark (lines 595–599):
  `hasSum_bernoulli_generating_function`, `bernoulli_printed_genSeries_discrepancy_at_zero`,
  `bernoulli_subtracted_lidstone_discrepancy`.

## Formalization notes

In Section 6 (`main.tex`, lines 595–599, `arXiv:2303.04514v1`), the
exponential generating function for Bernoulli polynomials is printed as
$t(e^{t z} - 1)/(e^t - 1) = \sum_{n=1}^{\infty} B_n(z) t^n / n!$ instead of
$t e^{t z} / (e^t - 1) = \sum_{n=0}^{\infty} B_n(z) t^n / n!$; see
`Papers/arxiv_2303_04514/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2303_04514.Lidstone

open Filter Metric PaperLib Set Topology
open scoped ENNReal Polynomial

/-! ### Auxiliary radius choice and Borel--Laplace derivative bounds -/

private lemma exists_radius_and_borel_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (htype : Complex.exponentialType f < ENNReal.ofReal Real.pi) :
    ∃ (r M : ℝ), 0 < r ∧ r < Real.pi ∧ Complex.exponentialType f < ENNReal.ofReal r ∧
      ∀ ζ ∈ Metric.sphere (0 : ℂ) r, ‖Complex.borelTransform f ζ‖ ≤ M := by
  have hne : Complex.exponentialType f ≠ ⊤ := (htype.trans ENNReal.ofReal_lt_top).ne
  let τ : ℝ := (Complex.exponentialType f).toReal
  have hτ_nn : 0 ≤ τ := ENNReal.toReal_nonneg
  have hτ_eq : ENNReal.ofReal τ = Complex.exponentialType f := ENNReal.ofReal_toReal hne
  have hτ_lt : τ < Real.pi :=
    (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).mp (hτ_eq.symm ▸ htype)
  let r : ℝ := (τ + Real.pi) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [Real.pi_pos]
  have hr_lt : r < Real.pi := by dsimp [r]; linarith
  have htype_r : Complex.exponentialType f < ENNReal.ofReal r := by
    rw [← hτ_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by dsimp [r]; linarith)
  have hcont : ContinuousOn (Complex.borelTransform f) (Metric.sphere (0 : ℂ) r) :=
    Complex.continuousOn_borelTransform_sphere hf hr_pos htype_r
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) r).bddAbove_image hcont.norm
  exact ⟨r, M, hr_pos, hr_lt, htype_r, fun ζ hζ ↦ hM ⟨ζ, hζ, rfl⟩⟩

private lemma norm_iteratedDeriv_even_le_of_borel_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r M : ℝ} (hr_pos : 0 < r) (htype_r : Complex.exponentialType f < ENNReal.ofReal r)
    (hM_bd : ∀ ζ ∈ Metric.sphere (0 : ℂ) r, ‖Complex.borelTransform f ζ‖ ≤ M)
    (k : ℕ) (w : ℂ) :
    ‖iteratedDeriv (2 * k) f w‖ ≤ (M * Real.exp (r * ‖w‖) * r) * r ^ (2 * k) := by
  have hinv := Complex.borelTransform_inversion_iteratedDeriv hf hr_pos htype_r (2 * k) w
  rw [hinv, ← smul_eq_mul]
  have hbd : ∀ ζ ∈ Metric.sphere (0 : ℂ) r,
      ‖ζ ^ (2 * k) * Complex.exp (ζ * w) * Complex.borelTransform f ζ‖ ≤
        r ^ (2 * k) * Real.exp (r * ‖w‖) * M := by
    intro ζ hζ
    have hnormζ : ‖ζ‖ = r := mem_sphere_zero_iff_norm.mp hζ
    have hexp_le : ‖Complex.exp (ζ * w)‖ ≤ Real.exp (r * ‖w‖) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      exact (Complex.re_le_norm (ζ * w)).trans (by rw [norm_mul, hnormζ])
    rw [norm_mul, norm_mul, norm_pow, hnormζ]
    have h1 : r ^ (2 * k) * ‖Complex.exp (ζ * w)‖ ≤ r ^ (2 * k) * Real.exp (r * ‖w‖) :=
      mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hr_pos.le _)
    exact mul_le_mul h1 (hM_bd ζ hζ) (norm_nonneg _)
      (mul_nonneg (pow_nonneg hr_pos.le _) (Real.exp_pos _).le)
  have hci := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr_pos.le hbd
  calc ‖(2 * Real.pi * Complex.I)⁻¹ •
          ∮ ζ in C(0, r), ζ ^ (2 * k) * Complex.exp (ζ * w) * Complex.borelTransform f ζ‖
      ≤ r * (r ^ (2 * k) * Real.exp (r * ‖w‖) * M) := hci
    _ = (M * Real.exp (r * ‖w‖) * r) * r ^ (2 * k) := by ring

/-! ### Poritsky--Whittaker expansion theorem (`Theorem:Poritsky`) -/

/-- Absolute convergence of the $0$-endpoint Lidstone series
$\sum_{k \ge 0} f^{(2k)}(0)\,\Lambda_{2k, 0}(z)$ for any entire function $f$ of exponential
type strictly less than $\pi$ and every $z \in \mathbb{C}$. -/
theorem summable_norm_lidstone_zero_term {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (htype : Complex.exponentialType f < ENNReal.ofReal Real.pi) (z : ℂ) :
    Summable (fun k : ℕ ↦ ‖iteratedDeriv (2 * k) f 0 * (lidstonePolyZero k).eval z‖) := by
  obtain ⟨r, M, hr_pos, hr_lt, htype_r, hM_bd⟩ := exists_radius_and_borel_bound hf htype
  have hnorm_r : ‖(r : ℂ)‖ < Real.pi := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact hr_lt
  have hdom : Summable
      (fun k : ℕ ↦ (M * r) * ‖(lidstonePolyZero k).eval z * (r : ℂ) ^ (2 * k)‖) :=
    (summable_norm_lidstoneGenSeriesZero hnorm_r z).mul_left (M * r)
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hderiv := norm_iteratedDeriv_even_le_of_borel_bound hf hr_pos htype_r hM_bd k 0
  simp only [norm_zero, mul_zero, Real.exp_zero, mul_one] at hderiv
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  calc ‖iteratedDeriv (2 * k) f 0‖ * ‖(lidstonePolyZero k).eval z‖
      ≤ (M * r * r ^ (2 * k)) * ‖(lidstonePolyZero k).eval z‖ :=
        mul_le_mul_of_nonneg_right hderiv (norm_nonneg _)
    _ = (M * r) * (‖(lidstonePolyZero k).eval z‖ * r ^ (2 * k)) := by ring

/-- Absolute convergence of the $1$-endpoint Lidstone series
$\sum_{k \ge 0} f^{(2k)}(1)\,\Lambda_{2k, 1}(z)$ for any entire function $f$ of exponential
type strictly less than $\pi$ and every $z \in \mathbb{C}$. -/
theorem summable_norm_lidstone_one_term {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (htype : Complex.exponentialType f < ENNReal.ofReal Real.pi) (z : ℂ) :
    Summable (fun k : ℕ ↦ ‖iteratedDeriv (2 * k) f 1 * (lidstonePolyOne k).eval z‖) := by
  obtain ⟨r, M, hr_pos, hr_lt, htype_r, hM_bd⟩ := exists_radius_and_borel_bound hf htype
  have hnorm_r : ‖(r : ℂ)‖ < Real.pi := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact hr_lt
  have hdom : Summable
      (fun k : ℕ ↦ (M * Real.exp r * r) * ‖(lidstonePolyOne k).eval z * (r : ℂ) ^ (2 * k)‖) :=
    (summable_norm_lidstoneGenSeriesOne hnorm_r z).mul_left (M * Real.exp r * r)
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hderiv := norm_iteratedDeriv_even_le_of_borel_bound hf hr_pos htype_r hM_bd k 1
  simp only [norm_one, mul_one] at hderiv
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  calc ‖iteratedDeriv (2 * k) f 1‖ * ‖(lidstonePolyOne k).eval z‖
      ≤ (M * Real.exp r * r * r ^ (2 * k)) * ‖(lidstonePolyOne k).eval z‖ :=
        mul_le_mul_of_nonneg_right hderiv (norm_nonneg _)
    _ = (M * Real.exp r * r) * (‖(lidstonePolyOne k).eval z‖ * r ^ (2 * k)) := by ring

/-- **Poritsky--Whittaker Lidstone expansion identity**: for any entire function $f$ of exponential
type strictly less than $\pi$ and every $z \in \mathbb{C}$,
$f(z) = \sum_{k = 0}^{\infty} f^{(2k)}(0)\,\Lambda_{2k, 0}(z)
+ \sum_{k = 0}^{\infty} f^{(2k)}(1)\,\Lambda_{2k, 1}(z)$. -/
theorem lidstone_expansion_entire_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (htype : Complex.exponentialType f < ENNReal.ofReal Real.pi) (z : ℂ) :
    f z = (∑' k : ℕ, iteratedDeriv (2 * k) f 0 * (lidstonePolyZero k).eval z) +
          (∑' k : ℕ, iteratedDeriv (2 * k) f 1 * (lidstonePolyOne k).eval z) := by
  obtain ⟨r, M, hr_pos, hr_lt, htype_r, hM_bd⟩ := exists_radius_and_borel_bound hf htype
  have hF_cont : ContinuousOn (Complex.borelTransform f) (Metric.sphere (0 : ℂ) r) :=
    Complex.continuousOn_borelTransform_sphere hf hr_pos htype_r
  have hnorm_r : ‖(r : ℂ)‖ < Real.pi := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact hr_lt
  let g₀ : ℕ → ℂ → ℂ := fun k ζ ↦
    ((lidstonePolyZero k).eval z * ζ ^ (2 * k)) * Complex.borelTransform f ζ
  let g₁ : ℕ → ℂ → ℂ := fun k ζ ↦
    ((lidstonePolyOne k).eval z * ζ ^ (2 * k)) * (Complex.exp ζ * Complex.borelTransform f ζ)
  let g : ℕ → ℂ → ℂ := fun k ζ ↦ g₀ k ζ + g₁ k ζ
  let u₀ : ℕ → ℝ := fun k ↦ ‖(lidstonePolyZero k).eval z * (r : ℂ) ^ (2 * k)‖ * M
  let u₁ : ℕ → ℝ := fun k ↦ ‖(lidstonePolyOne k).eval z * (r : ℂ) ^ (2 * k)‖ * (Real.exp r * M)
  have hu₀ : Summable u₀ := (summable_norm_lidstoneGenSeriesZero hnorm_r z).mul_right M
  have hu₁ : Summable u₁ :=
    (summable_norm_lidstoneGenSeriesOne hnorm_r z).mul_right (Real.exp r * M)
  have hg₀_cont : ∀ k : ℕ, ContinuousOn (g₀ k) (Metric.sphere (0 : ℂ) r) := fun k ↦
    (continuousOn_const.mul (continuousOn_id.pow (2 * k))).mul hF_cont
  have hg₁_cont : ∀ k : ℕ, ContinuousOn (g₁ k) (Metric.sphere (0 : ℂ) r) := fun k ↦
    (continuousOn_const.mul (continuousOn_id.pow (2 * k))).mul
      (Complex.continuous_exp.continuousOn.mul hF_cont)
  have hg_cont : ∀ k : ℕ, ContinuousOn (g k) (Metric.sphere (0 : ℂ) r) := fun k ↦
    (hg₀_cont k).add (hg₁_cont k)
  have hg₀_le : ∀ k : ℕ, ∀ ζ ∈ Metric.sphere (0 : ℂ) r, ‖g₀ k ζ‖ ≤ u₀ k := by
    intro k ζ hζ
    have hnormζ : ‖ζ‖ = r := mem_sphere_zero_iff_norm.mp hζ
    dsimp [g₀, u₀]
    rw [norm_mul, norm_mul, norm_pow, hnormζ, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le]
    exact mul_le_mul_of_nonneg_left (hM_bd ζ hζ)
      (mul_nonneg (norm_nonneg _) (pow_nonneg hr_pos.le _))
  have hg₁_le : ∀ k : ℕ, ∀ ζ ∈ Metric.sphere (0 : ℂ) r, ‖g₁ k ζ‖ ≤ u₁ k := by
    intro k ζ hζ
    have hnormζ : ‖ζ‖ = r := mem_sphere_zero_iff_norm.mp hζ
    have hexp_le : ‖Complex.exp ζ‖ ≤ Real.exp r := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm ζ).trans hnormζ.le)
    dsimp [g₁, u₁]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, hnormζ, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hexp_le (hM_bd ζ hζ) (norm_nonneg _) (Real.exp_pos r).le)
      (mul_nonneg (norm_nonneg _) (pow_nonneg hr_pos.le _))
  have hg_le : ∀ k : ℕ, ∀ ζ ∈ Metric.sphere (0 : ℂ) r, ‖g k ζ‖ ≤ u₀ k + u₁ k :=
    fun k ζ hζ ↦ (norm_add_le _ _).trans (add_le_add (hg₀_le k ζ hζ) (hg₁_le k ζ hζ))
  have hcongr : (∮ ζ in C(0, r), Complex.exp (ζ * z) * Complex.borelTransform f ζ) =
      ∮ ζ in C(0, r), ∑' k : ℕ, g k ζ := by
    refine circleIntegral.integral_congr hr_pos.le fun ζ hζ ↦ ?_
    have hnormζ : ‖ζ‖ < Real.pi := by rw [mem_sphere_zero_iff_norm.mp hζ]; exact hr_lt
    have hs₀ : Summable (fun k : ℕ ↦ g₀ k ζ) :=
      (hu₀.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hg₀_le k ζ hζ)).of_norm
    have hs₁ : Summable (fun k : ℕ ↦ g₁ k ζ) :=
      (hu₁.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hg₁_le k ζ hζ)).of_norm
    calc Complex.exp (ζ * z) * Complex.borelTransform f ζ
        = lidstoneGenSeriesZero ζ z * Complex.borelTransform f ζ +
            lidstoneGenSeriesOne ζ z * (Complex.exp ζ * Complex.borelTransform f ζ) := by
          rw [cexp_mul_eq_lidstoneGenSeries hnormζ z]
          ring
      _ = (∑' k : ℕ, g₀ k ζ) + (∑' k : ℕ, g₁ k ζ) := by
          rw [lidstoneGenSeriesZero_def, lidstoneGenSeriesOne_def, ← tsum_mul_right,
            ← tsum_mul_right]
      _ = ∑' k : ℕ, g k ζ := (hs₀.tsum_add hs₁).symm
  have hterm : ∀ k : ℕ,
      (2 * Real.pi * Complex.I)⁻¹ * (∮ ζ in C(0, r), g k ζ) =
        iteratedDeriv (2 * k) f 0 * (lidstonePolyZero k).eval z +
          iteratedDeriv (2 * k) f 1 * (lidstonePolyOne k).eval z := by
    intro k
    have hsplit : (∮ ζ in C(0, r), g k ζ) =
        (∮ ζ in C(0, r), g₀ k ζ) + (∮ ζ in C(0, r), g₁ k ζ) :=
      circleIntegral.integral_add ((hg₀_cont k).circleIntegrable hr_pos.le)
        ((hg₁_cont k).circleIntegrable hr_pos.le)
    have hpull₀ : (∮ ζ in C(0, r), g₀ k ζ) =
        (lidstonePolyZero k).eval z *
          (∮ ζ in C(0, r), ζ ^ (2 * k) * Complex.exp (ζ * 0) * Complex.borelTransform f ζ) := by
      have hrew : (∮ ζ in C(0, r), g₀ k ζ) =
          ∮ ζ in C(0, r),
            (lidstonePolyZero k).eval z •
              (ζ ^ (2 * k) * Complex.exp (ζ * 0) * Complex.borelTransform f ζ) := by
        refine circleIntegral.integral_congr hr_pos.le fun ζ _ ↦ ?_
        dsimp [g₀]
        simp only [mul_zero, Complex.exp_zero, mul_one]
        ring
      rw [hrew, circleIntegral.integral_smul, smul_eq_mul]
    have hpull₁ : (∮ ζ in C(0, r), g₁ k ζ) =
        (lidstonePolyOne k).eval z *
          (∮ ζ in C(0, r), ζ ^ (2 * k) * Complex.exp (ζ * 1) * Complex.borelTransform f ζ) := by
      have hrew : (∮ ζ in C(0, r), g₁ k ζ) =
          ∮ ζ in C(0, r),
            (lidstonePolyOne k).eval z •
              (ζ ^ (2 * k) * Complex.exp (ζ * 1) * Complex.borelTransform f ζ) := by
        refine circleIntegral.integral_congr hr_pos.le fun ζ _ ↦ ?_
        dsimp [g₁]
        simp only [mul_one]
        ring
      rw [hrew, circleIntegral.integral_smul, smul_eq_mul]
    rw [hsplit, mul_add, hpull₀, hpull₁,
      Complex.borelTransform_inversion_iteratedDeriv hf hr_pos htype_r (2 * k) 0,
      Complex.borelTransform_inversion_iteratedDeriv hf hr_pos htype_r (2 * k) 1]
    ring
  rw [Complex.borelTransform_inversion hf hr_pos htype_r z, hcongr,
    Complex.circleIntegral_tsum_of_norm_bounded hr_pos.le (hu₀.add hu₁) hg_cont hg_le,
    ← tsum_mul_left]
  simp_rw [hterm]
  exact (summable_norm_lidstone_zero_term hf htype z).of_norm.tsum_add
    (summable_norm_lidstone_one_term hf htype z).of_norm

/-- **Poritsky--Whittaker Lidstone expansion theorem**: for any entire function $f$ of exponential
type strictly less than $\pi$ and every $z \in \mathbb{C}$, both Lidstone series
$\sum_{k = 0}^{\infty} f^{(2k)}(0)\,\Lambda_{2k, 0}(z)$ and
$\sum_{k = 0}^{\infty} f^{(2k)}(1)\,\Lambda_{2k, 1}(z)$ converge absolutely and their sum equals
$f(z)$. -/
theorem lidstone_expansion_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (htype : Complex.exponentialType f < ENNReal.ofReal Real.pi) (z : ℂ) :
    Summable (fun k : ℕ ↦ ‖iteratedDeriv (2 * k) f 0 * (lidstonePolyZero k).eval z‖) ∧
    Summable (fun k : ℕ ↦ ‖iteratedDeriv (2 * k) f 1 * (lidstonePolyOne k).eval z‖) ∧
    f z = (∑' k : ℕ, iteratedDeriv (2 * k) f 0 * (lidstonePolyZero k).eval z) +
          (∑' k : ℕ, iteratedDeriv (2 * k) f 1 * (lidstonePolyOne k).eval z) :=
  ⟨summable_norm_lidstone_zero_term hf htype z, summable_norm_lidstone_one_term hf htype z,
    lidstone_expansion_entire_eq hf htype z⟩

/-! ### Corollaries of the Poritsky--Whittaker expansion theorem -/

/-- **Polynomiality from the Lidstone expansion**: if $f : \mathbb{C} \to \mathbb{C}$ is entire of
exponential type strictly less than $\pi$ and satisfies $f^{(2k)}(0) = f^{(2k)}(1) = 0$ for all
sufficiently large $k \in \mathbb{N}$, then $f$ is a polynomial evaluation map. -/
theorem exists_polynomial_of_lidstone_expansion_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (htype : Complex.exponentialType f < ENNReal.ofReal Real.pi)
    (hev : ∃ N : ℕ, ∀ k ≥ N,
      iteratedDeriv (2 * k) f 0 = 0 ∧ iteratedDeriv (2 * k) f 1 = 0) :
    ∃ P : ℂ[X], f = P.eval := by
  obtain ⟨N, hN⟩ := hev
  let P : ℂ[X] :=
    (∑ k ∈ Finset.range N, Polynomial.C (iteratedDeriv (2 * k) f 0) * lidstonePolyZero k) +
    (∑ k ∈ Finset.range N, Polynomial.C (iteratedDeriv (2 * k) f 1) * lidstonePolyOne k)
  refine ⟨P, funext fun z ↦ ?_⟩
  rw [lidstone_expansion_entire_eq hf htype z]
  have hsum₀ : (∑' k : ℕ, iteratedDeriv (2 * k) f 0 * (lidstonePolyZero k).eval z) =
      ∑ k ∈ Finset.range N, iteratedDeriv (2 * k) f 0 * (lidstonePolyZero k).eval z := by
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [(hN k hk).1, zero_mul]
  have hsum₁ : (∑' k : ℕ, iteratedDeriv (2 * k) f 1 * (lidstonePolyOne k).eval z) =
      ∑ k ∈ Finset.range N, iteratedDeriv (2 * k) f 1 * (lidstonePolyOne k).eval z := by
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [(hN k hk).2, zero_mul]
  rw [hsum₀, hsum₁]
  simp only [P, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C]

private lemma iteratedDeriv_cexp_const_mul (n : ℕ) (ζ w : ℂ) :
    iteratedDeriv n (fun z : ℂ ↦ Complex.exp (ζ * z)) w = ζ ^ n * Complex.exp (ζ * w) := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    have hfun : iteratedDeriv n (fun z : ℂ ↦ Complex.exp (ζ * z)) =
        fun u ↦ ζ ^ n * Complex.exp (ζ * u) := funext ih
    rw [iteratedDeriv_succ, hfun]
    have hderiv : HasDerivAt (fun u : ℂ ↦ ζ ^ n * Complex.exp (ζ * u))
        (ζ ^ n * (Complex.exp (ζ * w) * (ζ * 1))) w :=
      ((hasDerivAt_id w).const_mul ζ).cexp.const_mul (ζ ^ n)
    rw [hderiv.deriv]
    ring

private lemma cexp_mul_eq_lidstoneGenSeries_from_expansion {ζ : ℂ} (hζ : ‖ζ‖ < Real.pi) (z : ℂ) :
    Complex.exp (ζ * z) =
      lidstoneGenSeriesZero ζ z + Complex.exp ζ * lidstoneGenSeriesOne ζ z := by
  have hdiff : Differentiable ℂ (fun w : ℂ ↦ Complex.exp (ζ * w)) :=
    Complex.differentiable_exp.comp (differentiable_id.const_mul ζ)
  have htype : Complex.exponentialType (fun w : ℂ ↦ Complex.exp (ζ * w)) <
      ENNReal.ofReal Real.pi := by
    rw [Complex.exponentialType_cexp_mul]
    exact (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).mpr hζ
  have hexp := lidstone_expansion_entire_eq hdiff htype z
  have h0 : ∀ k : ℕ, iteratedDeriv (2 * k) (fun w : ℂ ↦ Complex.exp (ζ * w)) 0 = ζ ^ (2 * k) :=
    fun k ↦ by rw [iteratedDeriv_cexp_const_mul, mul_zero, Complex.exp_zero, mul_one]
  have h1 : ∀ k : ℕ,
      iteratedDeriv (2 * k) (fun w : ℂ ↦ Complex.exp (ζ * w)) 1 =
        Complex.exp ζ * ζ ^ (2 * k) := fun k ↦ by
    rw [iteratedDeriv_cexp_const_mul, mul_one, mul_comm]
  rw [hexp, lidstoneGenSeriesZero_def, lidstoneGenSeriesOne_def, ← tsum_mul_left]
  congr 1
  · refine tsum_congr fun k ↦ ?_
    rw [h0 k, mul_comm]
  · refine tsum_congr fun k ↦ ?_
    rw [h1 k]
    ring

/-- **Generating series formula deduced from the Lidstone expansion**: for $0 < |\zeta| < \pi$ and
$z \in \mathbb{C}$, applying the Poritsky--Whittaker expansion to $w \mapsto e^{\zeta w}$ and
$w \mapsto e^{-\zeta w}$ yields $M_1(\zeta, z) = \sinh(\zeta z) / \sinh(\zeta)$. -/
theorem lidstoneGenSeriesOne_eq_sinh_div_of_expansion {ζ : ℂ} (h0 : ζ ≠ 0) (hζ : ‖ζ‖ < Real.pi)
    (z : ℂ) :
    lidstoneGenSeriesOne ζ z = Complex.sinh (ζ * z) / Complex.sinh ζ := by
  have hpos := cexp_mul_eq_lidstoneGenSeries_from_expansion hζ z
  have hneg := cexp_mul_eq_lidstoneGenSeries_from_expansion (ζ := -ζ) (by rwa [norm_neg]) z
  have heven : ∀ k : ℕ, (-ζ) ^ (2 * k) = ζ ^ (2 * k) := fun k ↦ by
    rw [pow_mul, neg_sq, ← pow_mul]
  have hM0_neg : lidstoneGenSeriesZero (-ζ) z = lidstoneGenSeriesZero ζ z := by
    rw [lidstoneGenSeriesZero_def, lidstoneGenSeriesZero_def]
    exact tsum_congr fun k ↦ by rw [heven k]
  have hM1_neg : lidstoneGenSeriesOne (-ζ) z = lidstoneGenSeriesOne ζ z := by
    rw [lidstoneGenSeriesOne_def, lidstoneGenSeriesOne_def]
    exact tsum_congr fun k ↦ by rw [heven k]
  rw [neg_mul, hM0_neg, hM1_neg] at hneg
  have hsub : Complex.exp (ζ * z) - Complex.exp (-(ζ * z)) =
      (Complex.exp ζ - Complex.exp (-ζ)) * lidstoneGenSeriesOne ζ z := by
    linear_combination hpos - hneg
  have hsinh_eq : Complex.sinh (ζ * z) = Complex.sinh ζ * lidstoneGenSeriesOne ζ z := by
    have hdef : ∀ w : ℂ, Complex.sinh w = (Complex.exp w - Complex.exp (-w)) / 2 := fun _ ↦ rfl
    rw [hdef (ζ * z), hdef ζ, hsub, mul_div_right_comm]
  exact eq_div_of_mul_eq (sinh_ne_zero_of_norm_lt_pi h0 hζ) (by rw [mul_comm, ← hsinh_eq])

/-- **Complementary generating series formula deduced from the Lidstone expansion**: for
$0 < |\zeta| < \pi$ and $z \in \mathbb{C}$,
$M_0(\zeta, z) = \cosh(\zeta z) - \sinh(\zeta z)\,(\cosh(\zeta)/\sinh(\zeta))$. -/
theorem lidstoneGenSeriesZero_eq_cosh_sub_sinh_mul_coth_of_expansion {ζ : ℂ} (h0 : ζ ≠ 0)
    (hζ : ‖ζ‖ < Real.pi) (z : ℂ) :
    lidstoneGenSeriesZero ζ z =
      Complex.cosh (ζ * z) - Complex.sinh (ζ * z) * (Complex.cosh ζ / Complex.sinh ζ) := by
  rw [lidstoneGenSeriesZero_eq_one_sub,
    lidstoneGenSeriesOne_eq_sinh_div_of_expansion h0 hζ (1 - z),
    sinh_mul_one_sub_div_sinh_eq (sinh_ne_zero_of_norm_lt_pi h0 hζ)]

private noncomputable def bernoulliGenKernel (z t : ℂ) : ℂ :=
  (dslope (fun w : ℂ ↦ Complex.exp w - 1) 0 t)⁻¹ * Complex.exp (t * z)

private lemma dslope_exp_sub_one_ne_zero {t : ℂ} (ht : ‖t‖ < 2 * Real.pi) :
    dslope (fun w : ℂ ↦ Complex.exp w - 1) 0 t ≠ 0 := by
  by_cases h0 : t = 0
  · subst h0
    have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp w - 1) 1 0 := by
      simpa using (Complex.hasDerivAt_exp 0).sub_const 1
    rw [dslope_same, hd.deriv]
    exact one_ne_zero
  · rw [dslope_of_ne _ h0, slope_def_field, sub_zero, Complex.exp_zero, sub_self, sub_zero]
    refine div_ne_zero (sub_ne_zero.mpr ?_) h0
    intro hexp
    rcases Complex.exp_eq_one_iff.mp hexp with ⟨k, rfl⟩
    have hk0 : k ≠ 0 := by
      intro hk
      apply h0
      simp [hk]
    have hge1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have hnorm : ‖(k : ℂ) * (2 * Real.pi * Complex.I)‖ = |(k : ℝ)| * (2 * Real.pi) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    rw [hnorm] at ht
    nlinarith [Real.pi_pos]

private lemma differentiableOn_bernoulliGenKernel (z : ℂ) :
    DifferentiableOn ℂ (bernoulliGenKernel z) (Metric.ball 0 (2 * Real.pi)) := by
  have hd_dslope : Differentiable ℂ (dslope (fun w : ℂ ↦ Complex.exp w - 1) 0) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
      (Complex.differentiable_exp.sub_const 1).differentiableOn
  refine DifferentiableOn.mul ?_
    (Complex.differentiable_exp.comp (differentiable_id.mul_const z)).differentiableOn
  refine DifferentiableOn.inv hd_dslope.differentiableOn fun t ht ↦ ?_
  exact dslope_exp_sub_one_ne_zero (by simpa [Metric.mem_ball, dist_zero_right] using ht)

private lemma exp_sub_one_mul_bernoulliGenKernel {z t : ℂ} (ht : ‖t‖ < 2 * Real.pi) :
    (Complex.exp t - 1) * bernoulliGenKernel z t = t * Complex.exp (t * z) := by
  by_cases h0 : t = 0
  · subst h0
    simp [bernoulliGenKernel]
  · have hd : dslope (fun w : ℂ ↦ Complex.exp w - 1) 0 t = (Complex.exp t - 1) / t := by
      rw [dslope_of_ne _ h0, slope_def_field, sub_zero, Complex.exp_zero, sub_self, sub_zero]
    have hne : Complex.exp t - 1 ≠ 0 := by
      have hds := dslope_exp_sub_one_ne_zero ht
      rw [hd] at hds
      exact left_ne_zero_of_mul (div_eq_mul_inv (Complex.exp t - 1) t ▸ hds)
    rw [bernoulliGenKernel, hd]
    field_simp [hne, h0]

private lemma iteratedDeriv_exp_sub_one_zero_succ (k : ℕ) :
    iteratedDeriv (k + 1) (fun w : ℂ ↦ Complex.exp w - 1) 0 = 1 := by
  rw [iteratedDeriv_succ']
  have hderiv : deriv (fun w : ℂ ↦ Complex.exp w - 1) = Complex.exp := by
    ext w
    simp
  rw [hderiv]
  have hfn : Complex.exp = fun u : ℂ ↦ Complex.exp (1 * u) := funext fun u ↦ by rw [one_mul]
  rw [hfn, iteratedDeriv_cexp_const_mul]
  simp

private lemma iteratedDeriv_id_mul_cexp_zero (z : ℂ) (n : ℕ) :
    iteratedDeriv (n + 1) (fun t : ℂ ↦ t * Complex.exp (t * z)) 0 = (n + 1 : ℂ) * z ^ n := by
  have hfn : (fun t : ℂ ↦ t * Complex.exp (t * z)) =
      (id : ℂ → ℂ) * (fun t : ℂ ↦ Complex.exp (z * t)) := by
    ext t
    rw [Pi.mul_apply, id_eq, mul_comm t z]
  have hmul := iteratedDeriv_mul (n := n + 1) (x := (0 : ℂ))
    (f := (id : ℂ → ℂ)) (g := fun t : ℂ ↦ Complex.exp (z * t))
    ((differentiable_id.contDiff (n := (n + 1 : ℕ))).contDiffAt)
    (((Complex.differentiable_exp.comp
      ((differentiable_const z).mul differentiable_id)).contDiff (n := (n + 1 : ℕ))).contDiffAt)
  rw [hfn, hmul]
  rw [Finset.sum_eq_single 1]
  · simp [iteratedDeriv_cexp_const_mul]
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rcases Nat.lt_trichotomy i 1 with hi0 | rfl | hi2
    · have hi0' : i = 0 := by omega
      subst hi0'
      simp
    · exact absurd rfl hne
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ i)
      have hid2 : iteratedDeriv (k + 2) (id : ℂ → ℂ) 0 = 0 := by
        rw [iteratedDeriv_succ', show deriv (id : ℂ → ℂ) = fun _ ↦ 1 from deriv_id'',
          iteratedDeriv_succ', deriv_const', iteratedDeriv_fun_const_zero]
      rw [hid2, mul_zero, zero_mul]
  · intro h1
    exact absurd (Finset.mem_range.mpr (by omega)) h1

private lemma iteratedDeriv_bernoulliGenKernel_zero (z : ℂ) (n : ℕ) :
    iteratedDeriv n (bernoulliGenKernel z) 0 =
      ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval z := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hball : Metric.ball (0 : ℂ) (2 * Real.pi) ∈ nhds (0 : ℂ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity))
    have hg_an : AnalyticAt ℂ (bernoulliGenKernel z) 0 :=
      (differentiableOn_bernoulliGenKernel z).analyticAt hball
    have hev : (fun t : ℂ ↦ Complex.exp t - 1) * bernoulliGenKernel z =ᶠ[nhds (0 : ℂ)]
        fun t : ℂ ↦ t * Complex.exp (t * z) := by
      filter_upwards [hball] with t ht
      exact exp_sub_one_mul_bernoulliGenKernel
        (by simpa [Metric.mem_ball, dist_zero_right] using ht)
    have hd_lhs :
        iteratedDeriv (n + 1) ((fun t : ℂ ↦ Complex.exp t - 1) * bernoulliGenKernel z) 0 =
          (n + 1 : ℂ) * z ^ n := by
      rw [hev.iteratedDeriv_eq (n + 1), iteratedDeriv_id_mul_cexp_zero]
    rw [iteratedDeriv_mul (Complex.differentiable_exp.sub_const 1).contDiff.contDiffAt
      hg_an.contDiffAt] at hd_lhs
    have hsum_lhs :
        ∑ i ∈ Finset.range (n + 2), ((n + 1).choose i : ℂ) *
          iteratedDeriv i (fun w : ℂ ↦ Complex.exp w - 1) 0 *
          iteratedDeriv (n + 1 - i) (bernoulliGenKernel z) 0 =
        ∑ m ∈ Finset.range (n + 1), ((n + 1).choose m : ℂ) *
          iteratedDeriv m (bernoulliGenKernel z) 0 := by
      rw [Finset.sum_range_succ']
      have h0 : ((n + 1).choose 0 : ℂ) * iteratedDeriv 0 (fun w : ℂ ↦ Complex.exp w - 1) 0 *
          iteratedDeriv (n + 1 - 0) (bernoulliGenKernel z) 0 = 0 := by
        simp
      rw [h0, add_zero, ← Finset.sum_range_reflect
        (fun m ↦ ((n + 1).choose m : ℂ) * iteratedDeriv m (bernoulliGenKernel z) 0) (n + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [iteratedDeriv_exp_sub_one_zero_succ j, mul_one,
        show n + 1 - 1 - j = n - j by omega,
        show n + 1 - (j + 1) = n - j by omega,
        ← Nat.choose_symm (by omega : n - j ≤ n + 1),
        show n + 1 - (n - j) = j + 1 by omega]
    rw [hsum_lhs] at hd_lhs
    have hbern_sum :
        ∑ m ∈ Finset.range (n + 1), ((n + 1).choose m : ℂ) *
          ((Polynomial.bernoulli m).map (algebraMap ℚ ℂ)).eval z = (n + 1 : ℂ) * z ^ n := by
      have hs := Polynomial.sum_bernoulli n
      rw [Finset.sum_congr rfl fun k _ ↦ Polynomial.smul_eq_C_mul _] at hs
      have hmap := congrArg (fun p : ℚ[X] ↦ (p.map (algebraMap ℚ ℂ)).eval z) hs
      rw [Polynomial.map_sum, Polynomial.map_monomial, Polynomial.eval_finsetSum,
        Polynomial.eval_monomial] at hmap
      simpa only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
        eq_ratCast, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using
        hmap.trans (by push_cast; ring)
    have heq_sums :
        ∑ m ∈ Finset.range (n + 1), ((n + 1).choose m : ℂ) *
          iteratedDeriv m (bernoulliGenKernel z) 0 =
        ∑ m ∈ Finset.range (n + 1), ((n + 1).choose m : ℂ) *
          ((Polynomial.bernoulli m).map (algebraMap ℚ ℂ)).eval z :=
      hd_lhs.trans hbern_sum.symm
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at heq_sums
    have hrest :
        ∑ m ∈ Finset.range n, ((n + 1).choose m : ℂ) *
          iteratedDeriv m (bernoulliGenKernel z) 0 =
        ∑ m ∈ Finset.range n, ((n + 1).choose m : ℂ) *
          ((Polynomial.bernoulli m).map (algebraMap ℚ ℂ)).eval z := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [ih m (Finset.mem_range.mp hm)]
    rw [hrest] at heq_sums
    have hdiag := add_left_cancel heq_sums
    rw [Nat.choose_succ_self_right] at hdiag
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    exact mul_left_cancel₀ hne hdiag

/-- **Repaired exponential generating function for the Bernoulli polynomials**: for every
$z \in \mathbb{C}$ and $t \in \mathbb{C}$ with $0 < |t| < 2\pi$,
$\frac{t\,\mathrm{e}^{t z}}{\mathrm{e}^t - 1} = \sum_{n = 0}^{\infty} B_n(z)\,\frac{t^n}{n!}$. -/
theorem hasSum_bernoulli_generating_function (z : ℂ) {t : ℂ} (ht0 : t ≠ 0)
    (ht : ‖t‖ < 2 * Real.pi) :
    HasSum
      (fun n : ℕ ↦ ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval z *
        t ^ n / (n.factorial : ℂ))
      (t * Complex.exp (t * z) / (Complex.exp t - 1)) := by
  have htaylor := Complex.hasSum_taylorSeries_on_ball (differentiableOn_bernoulliGenKernel z)
    (by simpa [Metric.mem_ball, dist_zero_right] using ht)
  have hval : bernoulliGenKernel z t = t * Complex.exp (t * z) / (Complex.exp t - 1) := by
    have hd : dslope (fun w : ℂ ↦ Complex.exp w - 1) 0 t = (Complex.exp t - 1) / t := by
      rw [dslope_of_ne _ ht0, slope_def_field, sub_zero, Complex.exp_zero, sub_self, sub_zero]
    have hne : Complex.exp t - 1 ≠ 0 := by
      have hds := dslope_exp_sub_one_ne_zero ht
      rw [hd] at hds
      exact left_ne_zero_of_mul (div_eq_mul_inv (Complex.exp t - 1) t ▸ hds)
    rw [bernoulliGenKernel, hd]
    field_simp [ht0, hne]
  rw [hval] at htaylor
  refine htaylor.congr_fun fun n ↦ ?_
  rw [sub_zero, smul_eq_mul, smul_eq_mul, iteratedDeriv_bernoulliGenKernel_zero]
  ring

/-- Counterexample witnessing that the generating series printed in Section 6 (lines 595–599),
$t(\mathrm{e}^{tz}-1)/(\mathrm{e}^t-1) = \sum_{n=1}^\infty B_n(z) t^n/n!$, fails at $z = 0$ for the
canonical Bernoulli polynomials $B_n = \mathrm{Polynomial.bernoulli}\ n$: the left-hand side
vanishes identically at $z = 0$, whereas $B_1(0) = -\frac{1}{2} \ne 0$ and the right-hand side is
nonzero at $t = 1$. -/
theorem bernoulli_printed_genSeries_discrepancy_at_zero :
    (∀ t : ℂ, t * (Complex.exp (t * 0) - 1) / (Complex.exp t - 1) = 0) ∧
    ((Polynomial.bernoulli 1).map (algebraMap ℚ ℂ)).eval 0 = -(1 / 2 : ℂ) ∧
    (∑' n : ℕ, ((Polynomial.bernoulli (n + 1)).map (algebraMap ℚ ℂ)).eval 0 *
      (1 : ℂ) ^ (n + 1) / (((n + 1).factorial : ℕ) : ℂ)) ≠ 0 := by
  refine ⟨fun t ↦ by simp, ?_, ?_⟩
  · simp [Polynomial.bernoulli_one]
  · have hsum := hasSum_bernoulli_generating_function 0 one_ne_zero (by
      rw [norm_one]
      linarith [Real.two_le_pi])
    have heq := hsum.tsum_eq
    rw [hsum.summable.tsum_eq_zero_add] at heq
    have h0 : ((Polynomial.bernoulli 0).map (algebraMap ℚ ℂ)).eval 0 *
        (1 : ℂ) ^ 0 / (((0).factorial : ℕ) : ℂ) = 1 := by
      simp [Polynomial.bernoulli_zero]
    rw [h0, mul_zero, Complex.exp_zero, mul_one] at heq
    intro hzero
    rw [hzero, add_zero] at heq
    have hexp : Complex.exp (1 : ℂ) = 2 := by
      have hne : Complex.exp (1 : ℂ) - 1 ≠ 0 := by
        intro h0'
        rw [h0', div_zero] at heq
        exact zero_ne_one heq.symm
      have h1 : (1 : ℂ) = Complex.exp (1 : ℂ) - 1 := (div_eq_one_iff_eq hne).mp heq.symm
      linear_combination -h1
    have hre := congrArg Complex.re hexp
    rw [← Complex.ofReal_one, Complex.exp_ofReal_re] at hre
    have hgt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    simp only [Complex.re_ofNat] at hre
    linarith

/-- Counterexample showing that if one defines $\tilde{B}_n(z) := B_n(z) - B_n(0)$ so that
$t(\mathrm{e}^{t z} - 1)/(\mathrm{e}^t - 1) = \sum_{n=1}^\infty \tilde{B}_n(z) t^n / n!$
holds on $0 < |t| < 2\pi$, then the Lidstone--Bernoulli relation of line 593 fails at $t = 0$. -/
theorem bernoulli_subtracted_lidstone_discrepancy :
    let Btilde : ℕ → ℂ → ℂ := fun n z ↦
      ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval z -
      ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval 0
    (∀ (z : ℂ) {t : ℂ}, t ≠ 0 → ‖t‖ < 2 * Real.pi →
      HasSum (fun n : ℕ ↦ Btilde (n + 1) z * t ^ (n + 1) / (((n + 1).factorial : ℕ) : ℂ))
        (t * (Complex.exp (t * z) - 1) / (Complex.exp t - 1))) ∧
    ((2 : ℂ) ^ (2 * 0 + 1) / (((2 * 0 + 1).factorial : ℕ) : ℂ)) *
        Btilde (2 * 0 + 1) ((1 + 0) / 2) ≠
      (lidstonePolyOne 0).eval 0 := by
  intro Btilde
  refine ⟨fun z t ht0 ht ↦ ?_, ?_⟩
  · have hdiff := (hasSum_bernoulli_generating_function z ht0 ht).sub
      (hasSum_bernoulli_generating_function 0 ht0 ht)
    have hrhs : t * Complex.exp (t * z) / (Complex.exp t - 1) -
        t * Complex.exp (t * 0) / (Complex.exp t - 1) =
        t * (Complex.exp (t * z) - 1) / (Complex.exp t - 1) := by
      rw [mul_zero, Complex.exp_zero, mul_one]
      ring
    rw [hrhs] at hdiff
    have hlhs : (fun n : ℕ ↦
        ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval z * t ^ n / (n.factorial : ℂ) -
        ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval 0 * t ^ n / (n.factorial : ℂ)) =
        fun n ↦ Btilde n z * t ^ n / (n.factorial : ℂ) := by
      ext n
      dsimp [Btilde]
      ring
    rw [hlhs] at hdiff
    simpa [Btilde, Nat.add_comm 1] using ((hasSum_nat_add_iff' 1).mpr hdiff)
  · simp [Btilde, Polynomial.bernoulli_one]

/-- Explicit specialization of the Poritsky--Whittaker Lidstone expansion to $f(z) = e^z$
(exponential type $1 < \pi$): both $\sum_{k \ge 0} \Lambda_{2k, 0}(z)$ and
$\sum_{k \ge 0} \Lambda_{2k, 1}(z)$ converge absolutely for every $z \in \mathbb{C}$, and
$e^z = \sum_{k = 0}^{\infty} \Lambda_{2k, 0}(z) + e \sum_{k = 0}^{\infty} \Lambda_{2k, 1}(z)$. -/
theorem lidstone_expansion_cexp (z : ℂ) :
    Summable (fun k : ℕ ↦ ‖(lidstonePolyZero k).eval z‖) ∧
    Summable (fun k : ℕ ↦ ‖(lidstonePolyOne k).eval z‖) ∧
    Complex.exp z =
      (∑' k : ℕ, (lidstonePolyZero k).eval z) +
      Complex.exp 1 * (∑' k : ℕ, (lidstonePolyOne k).eval z) := by
  have htype : Complex.exponentialType Complex.exp < ENNReal.ofReal Real.pi := by
    rw [Complex.exponentialType_congr (fun w : ℂ ↦ congrArg Complex.exp (one_mul w).symm),
      Complex.exponentialType_cexp_mul, norm_one]
    exact (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).mpr (by linarith [Real.two_le_pi])
  obtain ⟨h0, h1, heq⟩ := lidstone_expansion_entire Complex.differentiable_exp htype z
  have hderiv : ∀ k : ℕ, ∀ w : ℂ, iteratedDeriv (2 * k) Complex.exp w = Complex.exp w := by
    intro k w
    have hfn : Complex.exp = fun u : ℂ ↦ Complex.exp (1 * u) := funext fun u ↦ by rw [one_mul]
    calc iteratedDeriv (2 * k) Complex.exp w
        = iteratedDeriv (2 * k) (fun u : ℂ ↦ Complex.exp (1 * u)) w :=
          congrArg (fun g ↦ iteratedDeriv (2 * k) g w) hfn
      _ = (1 : ℂ) ^ (2 * k) * Complex.exp (1 * w) := iteratedDeriv_cexp_const_mul (2 * k) 1 w
      _ = Complex.exp w := by rw [one_pow, one_mul, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hderiv, Complex.exp_zero, one_mul] using h0
  · have h1' : Summable (fun k : ℕ ↦ ‖Complex.exp 1‖ * ‖(lidstonePolyOne k).eval z‖) := by
      simpa only [hderiv, norm_mul] using h1
    have hexp_ne : ‖Complex.exp (1 : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (Complex.exp_ne_zero 1)
    simpa only [inv_mul_cancel_left₀ hexp_ne] using h1'.mul_left ‖Complex.exp (1 : ℂ)‖⁻¹
  · simpa only [hderiv, Complex.exp_zero, one_mul, tsum_mul_left] using heq

end Papers.arxiv_2303_04514.Lidstone
