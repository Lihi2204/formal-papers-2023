module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomi Tanabe, Nawapan Wattanawanichkul, "An
   Alternative Approach to Computing $\beta(2k+1)$", arXiv:2309.13134,
   https://arxiv.org/abs/2309.13134. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Smooth Boundary Quotients and Oscillatory Integrals on $[0, 1/2]$

This module develops the calculus and trigonometric identities used in Sections 3 and 4 of Tanabe
and Wattanawanichkul (`arXiv:2309.13134v1`) to justify telescoping series and Riemann–Lebesgue
integration-by-parts limits on $[0, 1/2]$:
* finite alternating trigonometric telescoping sums for
  $\sum_{m=0}^N (-1)^m \sin((2m+1)\pi t)$ and $\sum_{m=0}^N (-1)^m \cos((2m+1)\pi t)$ on
  $[0, 1/2)$;
* smooth removable-singularity quotients $Q_F(t)$ extending $\frac{F(t)}{2\cos(\pi t)}$
  smoothly across $t = 1/2$ whenever $F$ is $C^2$ on $\mathbb{R}$ and $F(1/2) = 0$, constructed
  explicitly via Fundamental Theorem of Calculus integral representations;
* Riemann–Lebesgue-by-integration-by-parts vanishing of
  $(-1)^N \int_0^{1/2} g(t) \sin((2N+2)\pi t)\,\mathrm{d}t$ and
  $(-1)^N \int_0^{1/2} h(t) \cos((2N+2)\pi t)\,\mathrm{d}t$ as $N \to \infty$ for $C^1$ functions
  on $[0, 1/2]$.

## Main declarations

- `two_mul_cos_mul_sum_neg_one_pow_sin`, `sum_neg_one_pow_sin_two_mul_add_one`: finite
  alternating sine telescoping identities on $[0, 1/2)$
- `two_mul_cos_mul_sum_neg_one_pow_cos`, `sum_neg_one_pow_cos_two_mul_add_one`: finite
  alternating cosine telescoping identities on $[0, 1/2)$
- `smoothHalfQuot`, `smoothHalfQuot_def`, `smoothHalfQuot_eq_div`, `smoothHalfQuot_half`,
  `hasDerivAt_smoothHalfQuot`: smooth quotient extending $\frac{F(t)}{2\cos(\pi t)}$ across
  $t = 1/2$
- `tendsto_neg_one_pow_integral_mul_sin`, `tendsto_neg_one_pow_integral_mul_cos`: vanishing of
  oscillatory integrals on $[0, 1/2]$ via integration by parts

## Source correspondence

- `main.tex`, Section 3, Eq., Eq., and Step 3 integration by parts:
  `sum_neg_one_pow_sin_two_mul_add_one`, `smoothHalfQuot`, `tendsto_neg_one_pow_integral_mul_sin`
- `main.tex`, Section 4, Eq., Eq., and Eq.:
  `sum_neg_one_pow_cos_two_mul_add_one`, `smoothHalfQuot`, `tendsto_neg_one_pow_integral_mul_cos`

## Formalization Notes

In Section 3, the paper writes $(-1)^{N-1}$ in front of the residual
integral, whereas at $N = 0$ the single term is $+E^*_{2k}(t)\sin(\pi t) =
+\frac{E^*_{2k}(t)}{2\cos(\pi t)}\sin(2\pi t)$; `sum_neg_one_pow_sin_two_mul_add_one` records the
exact sign $(-1)^N$ (both signs yield the same limit $0$ as $N \to \infty$).
-/

@[expose] public section

namespace Papers.arxiv_2309_13134

open Filter Finset MeasureTheory Set Topology
open scoped Interval Real

/-- Alternating sum of odd-multiple sines: for all $t \in \mathbb{R}$ and $N \in \mathbb{N}$,
$2\cos(\pi t) \sum_{m=0}^N (-1)^m \sin((2m+1)\pi t) = (-1)^N \sin((2N+2)\pi t)$. -/
theorem two_mul_cos_mul_sum_neg_one_pow_sin (t : ℝ) (N : ℕ) :
    2 * Real.cos (Real.pi * t) *
        (∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * Real.sin ((2 * m + 1) * Real.pi * t)) =
      (-1 : ℝ) ^ N * Real.sin ((2 * N + 2) * Real.pi * t) := by
  rw [Finset.mul_sum]
  have hstep : ∀ m : ℕ,
      2 * Real.cos (Real.pi * t) * ((-1 : ℝ) ^ m * Real.sin ((2 * m + 1) * Real.pi * t)) =
        (-1 : ℝ) ^ m * Real.sin ((2 * m + 2) * Real.pi * t) +
          (-1 : ℝ) ^ m * Real.sin ((2 * m) * Real.pi * t) := by
    intro m
    have htrig : 2 * Real.cos (Real.pi * t) * Real.sin ((2 * m + 1) * Real.pi * t) =
        Real.sin ((2 * m + 2) * Real.pi * t) + Real.sin ((2 * m) * Real.pi * t) := by
      have hs1 := Real.sin_add ((2 * m + 1) * Real.pi * t) (Real.pi * t)
      have hs2 := Real.sin_sub ((2 * m + 1) * Real.pi * t) (Real.pi * t)
      have ha1 : (2 * (m : ℝ) + 1) * Real.pi * t + Real.pi * t =
          (2 * (m : ℝ) + 2) * Real.pi * t := by ring
      have ha2 : (2 * (m : ℝ) + 1) * Real.pi * t - Real.pi * t =
          (2 * (m : ℝ)) * Real.pi * t := by ring
      rw [ha1] at hs1
      rw [ha2] at hs2
      linarith
    linear_combination (-1 : ℝ) ^ m * htrig
  induction N with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero,
      mul_zero, one_mul]
    have hsin : Real.sin (2 * (Real.pi * t)) =
        2 * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) := Real.sin_two_mul (Real.pi * t)
    rw [show (2 : ℝ) * Real.pi * t = 2 * (Real.pi * t) by ring, hsin]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hterm := hstep (N + 1)
    have hp : (-1 : ℝ) ^ (N + 1) = -((-1 : ℝ) ^ N) := by rw [pow_succ']; ring
    have ha : (2 * ((N + 1 : ℕ) : ℝ)) * Real.pi * t = (2 * (N : ℝ) + 2) * Real.pi * t := by
      push_cast; ring
    rw [hp, ha] at hterm
    push_cast at hterm ⊢
    linear_combination hterm

/-- Alternating sum of odd-multiple sines in quotient form for $t \in [0, 1/2)$:
$\sum_{m=0}^N (-1)^m \sin((2m+1)\pi t) = (-1)^N \frac{\sin((2N+2)\pi t)}{2\cos(\pi t)}$. -/
theorem sum_neg_one_pow_sin_two_mul_add_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) (N : ℕ) :
    (∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * Real.sin ((2 * m + 1) * Real.pi * t)) =
      (-1 : ℝ) ^ N * Real.sin ((2 * N + 2) * Real.pi * t) / (2 * Real.cos (Real.pi * t)) := by
  have hcos : 0 < Real.cos (Real.pi * t) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  rw [eq_div_iff (mul_ne_zero two_ne_zero hcos.ne'), mul_comm]
  exact two_mul_cos_mul_sum_neg_one_pow_sin t N

/-- Alternating sum of odd-multiple cosines: for all $t \in \mathbb{R}$ and $N \in \mathbb{N}$,
$2\cos(\pi t) \sum_{m=0}^N (-1)^m \cos((2m+1)\pi t) = 1 + (-1)^N \cos((2N+2)\pi t)$. -/
theorem two_mul_cos_mul_sum_neg_one_pow_cos (t : ℝ) (N : ℕ) :
    2 * Real.cos (Real.pi * t) *
        (∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * Real.cos ((2 * m + 1) * Real.pi * t)) =
      1 + (-1 : ℝ) ^ N * Real.cos ((2 * N + 2) * Real.pi * t) := by
  rw [Finset.mul_sum]
  have hstep : ∀ m : ℕ,
      2 * Real.cos (Real.pi * t) * ((-1 : ℝ) ^ m * Real.cos ((2 * m + 1) * Real.pi * t)) =
        (-1 : ℝ) ^ m * Real.cos ((2 * m + 2) * Real.pi * t) +
          (-1 : ℝ) ^ m * Real.cos ((2 * m) * Real.pi * t) := by
    intro m
    have htrig : 2 * Real.cos (Real.pi * t) * Real.cos ((2 * m + 1) * Real.pi * t) =
        Real.cos ((2 * m + 2) * Real.pi * t) + Real.cos ((2 * m) * Real.pi * t) := by
      have hc1 := Real.cos_add ((2 * m + 1) * Real.pi * t) (Real.pi * t)
      have hc2 := Real.cos_sub ((2 * m + 1) * Real.pi * t) (Real.pi * t)
      have ha1 : (2 * (m : ℝ) + 1) * Real.pi * t + Real.pi * t =
          (2 * (m : ℝ) + 2) * Real.pi * t := by ring
      have ha2 : (2 * (m : ℝ) + 1) * Real.pi * t - Real.pi * t =
          (2 * (m : ℝ)) * Real.pi * t := by ring
      rw [ha1] at hc1
      rw [ha2] at hc2
      linarith
    linear_combination (-1 : ℝ) ^ m * htrig
  induction N with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero,
      mul_zero, one_mul]
    have hcos : Real.cos (2 * (Real.pi * t)) = 2 * Real.cos (Real.pi * t) ^ 2 - 1 :=
      Real.cos_two_mul (Real.pi * t)
    rw [show (2 : ℝ) * Real.pi * t = 2 * (Real.pi * t) by ring, hcos]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hterm := hstep (N + 1)
    have hp : (-1 : ℝ) ^ (N + 1) = -((-1 : ℝ) ^ N) := by rw [pow_succ']; ring
    have ha : (2 * ((N + 1 : ℕ) : ℝ)) * Real.pi * t = (2 * (N : ℝ) + 2) * Real.pi * t := by
      push_cast; ring
    rw [hp, ha] at hterm
    push_cast at hterm ⊢
    linear_combination hterm

/-- Alternating sum of odd-multiple cosines in quotient form for $t \in [0, 1/2)$:
$\sum_{m=0}^N (-1)^m \cos((2m+1)\pi t) = \frac{1 + (-1)^N \cos((2N+2)\pi t)}{2\cos(\pi t)}$. -/
theorem sum_neg_one_pow_cos_two_mul_add_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) (N : ℕ) :
    (∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * Real.cos ((2 * m + 1) * Real.pi * t)) =
      (1 + (-1 : ℝ) ^ N * Real.cos ((2 * N + 2) * Real.pi * t)) / (2 * Real.cos (Real.pi * t)) := by
  have hcos : 0 < Real.cos (Real.pi * t) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  rw [eq_div_iff (mul_ne_zero two_ne_zero hcos.ne'), mul_comm]
  exact two_mul_cos_mul_sum_neg_one_pow_cos t N

private noncomputable def halfCosDenom (t : ℝ) : ℝ :=
  2 * Real.pi * ∫ θ in (0 : ℝ)..1, Real.cos (Real.pi * θ * (t - 1 / 2))

private lemma halfCosDenom_eq (t : ℝ) :
    -(t - 1 / 2) * halfCosDenom t = 2 * Real.cos (Real.pi * t) := by
  rcases eq_or_ne t (1 / 2) with rfl | ht
  · rw [sub_self, neg_zero, zero_mul, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
      Real.cos_pi_div_two, mul_zero]
  · have hsub : t - 1 / 2 ≠ 0 := sub_ne_zero.mpr ht
    have h2t : t * 2 - 1 ≠ 0 := by intro h; exact ht (by linarith)
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun θ : ℝ ↦ Real.sin (Real.pi * θ * (t - 1 / 2)) / (Real.pi * (t - 1 / 2)))
          (Real.cos (Real.pi * θ * (t - 1 / 2))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun θ : ℝ ↦ Real.pi * θ * (t - 1 / 2))
          (Real.pi * 1 * (t - 1 / 2)) θ :=
        ((hasDerivAt_id θ).const_mul Real.pi).mul_const (t - 1 / 2)
      refine h1.sin.div_const (Real.pi * (t - 1 / 2)) |>.congr_deriv ?_
      field_simp [Real.pi_ne_zero, hsub, h2t]
    have hcont : Continuous (fun θ : ℝ ↦ Real.cos (Real.pi * θ * (t - 1 / 2))) := by fun_prop
    have hint :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
    rw [halfCosDenom, hint]
    simp only [mul_zero, zero_mul, Real.sin_zero, zero_div, sub_zero, mul_one]
    have hsin : Real.sin (Real.pi * (t - 1 / 2)) = -Real.cos (Real.pi * t) := by
      rw [show Real.pi * (t - 1 / 2) = Real.pi * t - Real.pi / 2 by ring, Real.sin_sub_pi_div_two]
    rw [hsin]
    field_simp [Real.pi_ne_zero, hsub, h2t]

private lemma halfCosDenom_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    0 < halfCosDenom t := by
  rw [halfCosDenom]
  have hcont : Continuous (fun θ : ℝ ↦ Real.cos (Real.pi * θ * (t - 1 / 2))) := by fun_prop
  refine mul_pos (by positivity)
    (intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable 0 1) ?_ zero_lt_one)
  intro θ hθ
  rcases hθ with ⟨hθ0, hθ1⟩
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · have h1 : -(1 / 2 : ℝ) ≤ t - 1 / 2 := by linarith
    have h2 : θ * (t - 1 / 2) > -(1 / 2 : ℝ) := by nlinarith
    nlinarith [Real.pi_pos]
  · have h1 : t - 1 / 2 ≤ 0 := by linarith
    have h2 : θ * (t - 1 / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ0.le h1
    nlinarith [Real.pi_pos]

private lemma hasDerivAt_halfCosDenom (t : ℝ) :
    HasDerivAt halfCosDenom
      (-2 * Real.pi ^ 2 * ∫ θ in (0 : ℝ)..1, θ * Real.sin (Real.pi * θ * (t - 1 / 2))) t := by
  let F : ℝ → ℝ → ℝ := fun x θ ↦ Real.cos (Real.pi * θ * (x - 1 / 2))
  let F' : ℝ → ℝ → ℝ := fun x θ ↦ -Real.pi * θ * Real.sin (Real.pi * θ * (x - 1 / 2))
  have hF_meas : ∀ᶠ x in 𝓝 t, AEStronglyMeasurable (F x) (volume.restrict (Ι 0 1)) :=
    Filter.Eventually.of_forall fun x ↦ (by fun_prop : Continuous (F x)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F t) volume 0 1 :=
    (by fun_prop : Continuous (F t)).intervalIntegrable 0 1
  have hF'_meas : AEStronglyMeasurable (F' t) (volume.restrict (Ι 0 1)) :=
    (by fun_prop : Continuous (F' t)).aestronglyMeasurable
  have h_bound : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) 1 → ∀ x ∈ Set.univ, ‖F' x θ‖ ≤ Real.pi := by
    filter_upwards with θ hθ x _
    rw [uIoc_of_le zero_le_one] at hθ
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
      abs_of_nonneg hθ.1.le]
    calc Real.pi * θ * |Real.sin (Real.pi * θ * (x - 1 / 2))|
        ≤ Real.pi * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hθ.2 Real.pi_pos.le)
          (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = Real.pi := by ring
  have h_diff : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) 1 → ∀ x ∈ Set.univ,
      HasDerivAt (fun x ↦ F x θ) (F' x θ) x := by
    filter_upwards with θ _ x _
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.pi * θ * (x - 1 / 2)) (Real.pi * θ * 1) x :=
      ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul (Real.pi * θ)
    refine h1.cos.congr_deriv ?_
    dsimp only [F']
    ring
  have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    Filter.univ_mem hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  have hd2 := hd.const_mul (2 * Real.pi)
  have hfun : (fun x ↦ 2 * Real.pi * ∫ θ in (0 : ℝ)..1, F x θ) = halfCosDenom :=
    funext fun x ↦ rfl
  rw [hfun] at hd2
  refine hd2.congr_deriv ?_
  calc 2 * Real.pi * ∫ θ in (0 : ℝ)..1, F' t θ
      = ∫ θ in (0 : ℝ)..1, 2 * Real.pi * F' t θ :=
        (intervalIntegral.integral_const_mul _ _).symm
    _ = -2 * Real.pi ^ 2 * ∫ θ in (0 : ℝ)..1, θ * Real.sin (Real.pi * θ * (t - 1 / 2)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        dsimp only [F']
        ring

private lemma continuous_deriv_halfCosDenom :
    Continuous (fun t : ℝ ↦
      -2 * Real.pi ^ 2 * ∫ θ in (0 : ℝ)..1, θ * Real.sin (Real.pi * θ * (t - 1 / 2))) := by
  refine continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t θ : ℝ ↦ θ * Real.sin (Real.pi * θ * (t - 1 / 2))) (by fun_prop) 0 1)

/-- Smooth quotient extending $\frac{F(t)}{2\cos(\pi t)}$ across $t = 1/2$ for any $C^2$ function
$F : \mathbb{R} \to \mathbb{R}$ vanishing at $t = 1/2$:
$Q_F(t) = -\frac{\int_0^1 F'(1/2 + \theta(t - 1/2))\,\mathrm{d}\theta}
{2\pi \int_0^1 \cos(\pi\theta(t - 1/2))\,\mathrm{d}\theta}$. -/
noncomputable def smoothHalfQuot (F' : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(∫ θ in (0 : ℝ)..1, F' (1 / 2 + θ * (t - 1 / 2))) /
    (2 * Real.pi * ∫ θ in (0 : ℝ)..1, Real.cos (Real.pi * θ * (t - 1 / 2)))

/-- Definitional formula for `smoothHalfQuot`. -/
theorem smoothHalfQuot_def (F' : ℝ → ℝ) (t : ℝ) :
    smoothHalfQuot F' t =
      -(∫ θ in (0 : ℝ)..1, F' (1 / 2 + θ * (t - 1 / 2))) /
        (2 * Real.pi * ∫ θ in (0 : ℝ)..1, Real.cos (Real.pi * θ * (t - 1 / 2))) := rfl

private lemma smoothHalfQuot_eq_div_halfCosDenom (F' : ℝ → ℝ) (t : ℝ) :
    smoothHalfQuot F' t = -(∫ θ in (0 : ℝ)..1, F' (1 / 2 + θ * (t - 1 / 2))) / halfCosDenom t :=
  rfl

/-- Evaluation of `smoothHalfQuot` at $t = 1/2$:
$Q_F(1/2) = -\frac{F'(1/2)}{2\pi}$. -/
theorem smoothHalfQuot_half (F' : ℝ → ℝ) :
    smoothHalfQuot F' (1 / 2) = -F' (1 / 2) / (2 * Real.pi) := by
  simp [smoothHalfQuot_def]

/-- On $[0, 1/2)$, `smoothHalfQuot` coincides with $\frac{F(t)}{2\cos(\pi t)}$ whenever $F$ has
continuous derivative $F'$ and $F(1/2) = 0$. -/
theorem smoothHalfQuot_eq_div {F F' : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (F' x) x)
    (hF' : Continuous F') (hF_half : F (1 / 2) = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    smoothHalfQuot F' t = F t / (2 * Real.cos (Real.pi * t)) := by
  have hden_pos := halfCosDenom_pos ht0 ht1.le
  have hsub : t - 1 / 2 ≠ 0 := sub_ne_zero.mpr ht1.ne
  have h2t : 2 * t - 1 ≠ 0 := by linarith
  have hcos : 0 < Real.cos (Real.pi * t) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun θ : ℝ ↦ F (1 / 2 + θ * (t - 1 / 2)) / (t - 1 / 2))
        (F' (1 / 2 + θ * (t - 1 / 2))) θ := by
    intro θ _
    have h1 : HasDerivAt (fun θ : ℝ ↦ 1 / 2 + θ * (t - 1 / 2)) (1 * (t - 1 / 2)) θ :=
      ((hasDerivAt_id θ).mul_const (t - 1 / 2)).const_add (1 / 2 : ℝ)
    refine ((hF (1 / 2 + θ * (t - 1 / 2))).comp θ h1).div_const (t - 1 / 2) |>.congr_deriv ?_
    field_simp [hsub, h2t]
  have hint : IntervalIntegrable (fun θ : ℝ ↦ F' (1 / 2 + θ * (t - 1 / 2))) volume 0 1 :=
    (by fun_prop : Continuous fun θ : ℝ ↦ F' (1 / 2 + θ * (t - 1 / 2))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [zero_mul, add_zero, hF_half, zero_div, sub_zero, one_mul,
    show (1 / 2 : ℝ) + (t - 1 / 2) = t by ring] at hftc
  rw [smoothHalfQuot_eq_div_halfCosDenom, hftc, ← halfCosDenom_eq t]
  field_simp [hden_pos.ne', hsub, h2t, hcos.ne']

/-- Differentiability and continuity of the derivative of `smoothHalfQuot` on $[0, 1/2]$ when
$F'$ has a continuous derivative $F''$. -/
theorem hasDerivAt_smoothHalfQuot {F' F'' : ℝ → ℝ} (hF' : ∀ x, HasDerivAt F' (F'' x) x)
    (hF'' : Continuous F'') :
    ∃ Q' : ℝ → ℝ, ContinuousOn Q' (Icc 0 (1 / 2)) ∧
      ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt (smoothHalfQuot F') (Q' t) t := by
  have hF'cont : Continuous F' := continuous_iff_continuousAt.mpr fun x ↦ (hF' x).continuousAt
  let N : ℝ → ℝ := fun t ↦ ∫ θ in (0 : ℝ)..1, F' (1 / 2 + θ * (t - 1 / 2))
  let N' : ℝ → ℝ := fun t ↦ ∫ θ in (0 : ℝ)..1, θ * F'' (1 / 2 + θ * (t - 1 / 2))
  have hN_deriv : ∀ t : ℝ, HasDerivAt N (N' t) t := by
    intro t
    let G : ℝ → ℝ → ℝ := fun x θ ↦ F' (1 / 2 + θ * (x - 1 / 2))
    let G' : ℝ → ℝ → ℝ := fun x θ ↦ θ * F'' (1 / 2 + θ * (x - 1 / 2))
    have hG_meas : ∀ᶠ x in 𝓝 t, AEStronglyMeasurable (G x) (volume.restrict (Ι 0 1)) :=
      Filter.Eventually.of_forall fun x ↦ (by fun_prop : Continuous (G x)).aestronglyMeasurable
    have hG_int : IntervalIntegrable (G t) volume 0 1 :=
      (by fun_prop : Continuous (G t)).intervalIntegrable 0 1
    have hG'_meas : AEStronglyMeasurable (G' t) (volume.restrict (Ι 0 1)) :=
      (by fun_prop : Continuous (G' t)).aestronglyMeasurable
    let K : Set ℝ := Icc (1 / 2 - (|t| + 2)) (1 / 2 + (|t| + 2))
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hF''.norm.continuousOn
    have h_bound : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) 1 →
        ∀ x ∈ Ioo (t - 1) (t + 1), ‖G' x θ‖ ≤ max M 0 := by
      filter_upwards with θ hθ x hx
      rw [uIoc_of_le zero_le_one] at hθ
      have hx_abs : |x - 1 / 2| ≤ |t| + 2 := by
        have h1 : |x - t| < 1 := abs_sub_lt_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
        have h2 : |t - 1 / 2| ≤ |t| + 1 := by
          calc |t - 1 / 2| ≤ |t| + |-(1 / 2 : ℝ)| := abs_add_le t (-(1 / 2 : ℝ))
            _ ≤ |t| + 1 := by norm_num
        calc |x - 1 / 2| = |(x - t) + (t - 1 / 2)| := by ring_nf
          _ ≤ |x - t| + |t - 1 / 2| := abs_add_le _ _
          _ ≤ 1 + (|t| + 1) := add_le_add h1.le h2
          _ = |t| + 2 := by ring
      have harg_mem : 1 / 2 + θ * (x - 1 / 2) ∈ K := by
        have hprod : |θ * (x - 1 / 2)| ≤ |t| + 2 := by
          rw [abs_mul, abs_of_nonneg hθ.1.le]
          calc θ * |x - 1 / 2| ≤ 1 * (|t| + 2) :=
              mul_le_mul hθ.2 hx_abs (abs_nonneg _) zero_le_one
            _ = |t| + 2 := one_mul _
        exact ⟨by linarith [(abs_le.mp hprod).1], by linarith [(abs_le.mp hprod).2]⟩
      have hnormF : ‖F'' (1 / 2 + θ * (x - 1 / 2))‖ ≤ max M 0 :=
        (hM ⟨_, harg_mem, rfl⟩).trans (le_max_left M 0)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hθ.1.le]
      calc θ * |F'' (1 / 2 + θ * (x - 1 / 2))|
          ≤ 1 * max M 0 := mul_le_mul hθ.2 hnormF (abs_nonneg _) zero_le_one
        _ = max M 0 := one_mul _
    have h_diff : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) 1 →
        ∀ x ∈ Ioo (t - 1) (t + 1), HasDerivAt (fun x ↦ G x θ) (G' x θ) x := by
      filter_upwards with θ _ x _
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 / 2 + θ * (x - 1 / 2)) (θ * 1) x :=
        (((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul θ).const_add (1 / 2 : ℝ)
      refine ((hF' (1 / 2 + θ * (x - 1 / 2))).comp x h1).congr_deriv ?_
      dsimp only [G']
      ring
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Ioo_mem_nhds (by linarith) (by linarith))
      hG_meas hG_int hG'_meas h_bound intervalIntegrable_const h_diff).2
  let D' : ℝ → ℝ := fun t ↦
    -2 * Real.pi ^ 2 * ∫ θ in (0 : ℝ)..1, θ * Real.sin (Real.pi * θ * (t - 1 / 2))
  let Q' : ℝ → ℝ := fun t ↦ (-N' t * halfCosDenom t - (-N t) * D' t) / halfCosDenom t ^ 2
  have hN_cont : Continuous N := continuous_iff_continuousAt.mpr fun x ↦ (hN_deriv x).continuousAt
  have hN'_cont : Continuous N' :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t θ : ℝ ↦ θ * F'' (1 / 2 + θ * (t - 1 / 2))) (by fun_prop) 0 1
  have hD_cont : Continuous halfCosDenom :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_halfCosDenom x).continuousAt
  have hD'_cont : Continuous D' := continuous_deriv_halfCosDenom
  refine ⟨Q', ?_, ?_⟩
  · refine ContinuousOn.div ?_ (hD_cont.pow 2).continuousOn fun t ht ↦
      pow_ne_zero 2 (halfCosDenom_pos ht.1 ht.2).ne'
    exact ((hN'_cont.neg.mul hD_cont).sub (hN_cont.neg.mul hD'_cont)).continuousOn
  · intro t ht
    have hDpos := halfCosDenom_pos ht.1 ht.2
    have hnum : HasDerivAt (fun x ↦ -N x) (-N' t) t := (hN_deriv t).neg
    have hden : HasDerivAt halfCosDenom (D' t) t := hasDerivAt_halfCosDenom t
    exact hnum.div hden hDpos.ne'

/-- Riemann–Lebesgue-by-integration-by-parts for sine on $[0, 1/2]$: if $g$ has continuous
derivative $g'$ on $[0, 1/2]$, then
$\lim_{N \to \infty} (-1)^N \int_0^{1/2} g(t) \sin((2N+2)\pi t)\,\mathrm{d}t = 0$. -/
theorem tendsto_neg_one_pow_integral_mul_sin {g g' : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc 0 (1 / 2))) :
    Tendsto (fun N : ℕ ↦
        (-1 : ℝ) ^ N * ∫ t in (0 : ℝ)..(1 / 2), g t * Real.sin ((2 * N + 2) * Real.pi * t))
      atTop (𝓝 0) := by
  have hg'_int : IntervalIntegrable g' volume 0 (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hg'.integrableOn_Icc
  obtain ⟨M', hM'⟩ := isCompact_Icc.bddAbove_image hg'.norm
  have hIBP : ∀ N : ℕ,
      (∫ t in (0 : ℝ)..(1 / 2), g t * Real.sin ((2 * N + 2) * Real.pi * t)) =
        (g 0 - g (1 / 2) * (-1 : ℝ) ^ (N + 1) +
          ∫ t in (0 : ℝ)..(1 / 2), g' t * Real.cos ((2 * N + 2) * Real.pi * t)) /
          ((2 * N + 2) * Real.pi) := by
    intro N
    set R : ℝ := (2 * N + 2) * Real.pi
    have hR : R ≠ 0 := by positivity
    have hv : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun t : ℝ ↦ -Real.cos (R * t) / R) (Real.sin (R * t)) t := by
      intro t _
      have h1 := ((hasDerivAt_id t).const_mul R).cos.neg.div_const R
      refine h1.congr_deriv ?_
      simp only [id_eq]
      field_simp [hR]
    have hv' : IntervalIntegrable (fun t : ℝ ↦ Real.sin (R * t)) volume 0 (1 / 2) :=
      (by fun_prop : Continuous fun t : ℝ ↦ Real.sin (R * t)).intervalIntegrable 0 (1 / 2)
    have hu : ∀ t ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt g (g' t) t := by
      intro t ht
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      exact hg t ht
    have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hg'_int hv'
    have hcos_half : Real.cos (R * (1 / 2)) = (-1 : ℝ) ^ (N + 1) := by
      have harg : R * (1 / 2) = ((N + 1 : ℕ) : ℝ) * Real.pi := by
        dsimp [R]; push_cast; ring
      rw [harg, Real.cos_nat_mul_pi]
    have hcos_zero : Real.cos (R * 0) = 1 := by simp
    rw [hcos_half, hcos_zero] at parts
    have hint_neg : (∫ t in (0 : ℝ)..(1 / 2), g' t * (-Real.cos (R * t) / R)) =
        -(∫ t in (0 : ℝ)..(1 / 2), g' t * Real.cos (R * t)) / R := by
      rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    rw [parts, hint_neg]
    field_simp [hR]
    ring
  have hbound : ∀ N : ℕ,
      ‖(-1 : ℝ) ^ N * ∫ t in (0 : ℝ)..(1 / 2), g t * Real.sin ((2 * N + 2) * Real.pi * t)‖ ≤
        (|g 0| + |g (1 / 2)| + max M' 0 * (1 / 2)) / ((2 * N + 2) * Real.pi) := by
    intro N
    rw [hIBP N, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_div, abs_of_pos (by positivity : 0 < (2 * (N : ℝ) + 2) * Real.pi)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hint_le : |∫ t in (0 : ℝ)..(1 / 2), g' t * Real.cos ((2 * N + 2) * Real.pi * t)| ≤
        max M' 0 * (1 / 2) := by
      rw [← Real.norm_eq_abs]
      calc ‖∫ t in (0 : ℝ)..(1 / 2), g' t * Real.cos ((2 * N + 2) * Real.pi * t)‖
          ≤ max M' 0 * |(1 / 2 : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
              rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
              have htIcc : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨ht.1.le, ht.2⟩
              rw [norm_mul]
              calc ‖g' t‖ * ‖Real.cos ((2 * N + 2) * Real.pi * t)‖
                  ≤ max M' 0 * 1 := mul_le_mul (le_trans (hM' ⟨t, htIcc, rfl⟩) (le_max_left M' 0))
                      (Real.abs_cos_le_one _) (norm_nonneg _) (le_max_right M' 0)
                _ = max M' 0 := mul_one _
        _ = max M' 0 * (1 / 2) := by norm_num
    calc |g 0 - g (1 / 2) * (-1 : ℝ) ^ (N + 1) +
            ∫ t in (0 : ℝ)..(1 / 2), g' t * Real.cos ((2 * N + 2) * Real.pi * t)|
        ≤ |g 0 - g (1 / 2) * (-1 : ℝ) ^ (N + 1)| +
            |∫ t in (0 : ℝ)..(1 / 2), g' t * Real.cos ((2 * N + 2) * Real.pi * t)| :=
          abs_add_le _ _
      _ ≤ (|g 0| + |g (1 / 2) * (-1 : ℝ) ^ (N + 1)|) + max M' 0 * (1 / 2) :=
          add_le_add (abs_sub _ _) hint_le
      _ = |g 0| + |g (1 / 2)| + max M' 0 * (1 / 2) := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_)
  have hden_lim : Tendsto (fun N : ℕ ↦ ((2 * (N : ℝ) + 2) * Real.pi)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
        tendsto_const_nhds).atTop_mul_const Real.pi_pos)
  simpa [div_eq_mul_inv] using hden_lim.const_mul (|g 0| + |g (1 / 2)| + max M' 0 * (1 / 2))

/-- Riemann–Lebesgue-by-integration-by-parts for cosine on $[0, 1/2]$: if $h$ has continuous
derivative $h'$ on $[0, 1/2]$, then
$\lim_{N \to \infty} (-1)^N \int_0^{1/2} h(t) \cos((2N+2)\pi t)\,\mathrm{d}t = 0$. -/
theorem tendsto_neg_one_pow_integral_mul_cos {h h' : ℝ → ℝ}
    (hh : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt h (h' t) t)
    (hh' : ContinuousOn h' (Icc 0 (1 / 2))) :
    Tendsto (fun N : ℕ ↦
        (-1 : ℝ) ^ N * ∫ t in (0 : ℝ)..(1 / 2), h t * Real.cos ((2 * N + 2) * Real.pi * t))
      atTop (𝓝 0) := by
  have hh'_int : IntervalIntegrable h' volume 0 (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hh'.integrableOn_Icc
  obtain ⟨M', hM'⟩ := isCompact_Icc.bddAbove_image hh'.norm
  have hIBP : ∀ N : ℕ,
      (∫ t in (0 : ℝ)..(1 / 2), h t * Real.cos ((2 * N + 2) * Real.pi * t)) =
        -(∫ t in (0 : ℝ)..(1 / 2), h' t * Real.sin ((2 * N + 2) * Real.pi * t)) /
          ((2 * N + 2) * Real.pi) := by
    intro N
    set R : ℝ := (2 * N + 2) * Real.pi
    have hR : R ≠ 0 := by positivity
    have hv : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun t : ℝ ↦ Real.sin (R * t) / R) (Real.cos (R * t)) t := by
      intro t _
      have h1 := ((hasDerivAt_id t).const_mul R).sin.div_const R
      refine h1.congr_deriv ?_
      simp only [id_eq]
      field_simp [hR]
    have hv' : IntervalIntegrable (fun t : ℝ ↦ Real.cos (R * t)) volume 0 (1 / 2) :=
      (by fun_prop : Continuous fun t : ℝ ↦ Real.cos (R * t)).intervalIntegrable 0 (1 / 2)
    have hu : ∀ t ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt h (h' t) t := by
      intro t ht
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      exact hh t ht
    have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hh'_int hv'
    have hsin_half : Real.sin (R * (1 / 2)) = 0 := by
      have harg : R * (1 / 2) = ((N + 1 : ℕ) : ℝ) * Real.pi := by
        dsimp [R]; push_cast; ring
      rw [harg, Real.sin_nat_mul_pi]
    have hsin_zero : Real.sin (R * 0) = 0 := by simp
    rw [hsin_half, hsin_zero] at parts
    have hint_div : (∫ t in (0 : ℝ)..(1 / 2), h' t * (Real.sin (R * t) / R)) =
        (∫ t in (0 : ℝ)..(1 / 2), h' t * Real.sin (R * t)) / R := by
      rw [← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    rw [parts, hint_div]
    ring
  have hbound : ∀ N : ℕ,
      ‖(-1 : ℝ) ^ N * ∫ t in (0 : ℝ)..(1 / 2), h t * Real.cos ((2 * N + 2) * Real.pi * t)‖ ≤
        (max M' 0 * (1 / 2)) / ((2 * N + 2) * Real.pi) := by
    intro N
    rw [hIBP N, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_div, abs_neg, abs_of_pos (by positivity : 0 < (2 * (N : ℝ) + 2) * Real.pi)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← Real.norm_eq_abs]
    calc ‖∫ t in (0 : ℝ)..(1 / 2), h' t * Real.sin ((2 * N + 2) * Real.pi * t)‖
        ≤ max M' 0 * |(1 / 2 : ℝ) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
            rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
            have htIcc : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨ht.1.le, ht.2⟩
            rw [norm_mul]
            calc ‖h' t‖ * ‖Real.sin ((2 * N + 2) * Real.pi * t)‖
                ≤ max M' 0 * 1 := mul_le_mul (le_trans (hM' ⟨t, htIcc, rfl⟩) (le_max_left M' 0))
                    (Real.abs_sin_le_one _) (norm_nonneg _) (le_max_right M' 0)
              _ = max M' 0 := mul_one _
      _ = max M' 0 * (1 / 2) := by norm_num
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_)
  have hden_lim : Tendsto (fun N : ℕ ↦ ((2 * (N : ℝ) + 2) * Real.pi)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
        tendsto_const_nhds).atTop_mul_const Real.pi_pos)
  simpa [div_eq_mul_inv] using hden_lim.const_mul (max M' 0 * (1 / 2))

end Papers.arxiv_2309_13134
