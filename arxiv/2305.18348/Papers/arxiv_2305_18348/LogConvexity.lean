module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Marwaha, "A useful inequality of
   inverse hyperbolic tangent", arXiv:2305.18348 (v1), https://arxiv.org/abs/2305.18348v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Artanh

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Logarithmic Representations and Convex-Combination Ratio Inequality

This module introduces the trivariate inverse hyperbolic tangent combinations $f$, $g$,
$F_\lambda$, and $G_\lambda$, establishes their logarithmic representations via elementary
symmetric polynomial identities, and proves the core two-variable logarithmic ratio inequality
used in the proof of the main inequality.

## Main declarations

- `Papers.arxiv_2305_18348.artanhSum`: sum $\mathrm{artanh}(t_1) + \mathrm{artanh}(t_2) +
  \mathrm{artanh}(t_3)$.
- `Papers.arxiv_2305_18348.weightedArtanhSum`: weighted combination
  $(t_1 + t_2 + t_3 + t_1 t_2 t_3)\, f(t_1, t_2, t_3)$.
- `Papers.arxiv_2305_18348.mobiusArtanh`: $\lambda$-damped Möbius inverse hyperbolic tangent
  $F_\lambda(t_1, t_2, t_3)$.
- `Papers.arxiv_2305_18348.weightedMobiusArtanh`: weighted combination
  $(t_1 + t_2 + t_3 + t_1 t_2 t_3)\, F_\lambda(t_1, t_2, t_3)$.
- `Papers.arxiv_2305_18348.artanh_div_eq_half_log`: logarithmic form of $\mathrm{artanh}(a / b)$.
- `Papers.arxiv_2305_18348.prod_one_add_add_prod_one_sub` and
  `Papers.arxiv_2305_18348.prod_one_add_sub_prod_one_sub`: three-variable product identities.
- `Papers.arxiv_2305_18348.artanhSum_eq_half_log`,
  `Papers.arxiv_2305_18348.mobiusArtanh_eq_artanh_prod`, and
  `Papers.arxiv_2305_18348.mobiusArtanh_eq_half_log`: logarithmic expressions for $f$ and
  $F_\lambda$.
- `Papers.arxiv_2305_18348.log_convex_comb_ratio_le`: for $c, d > 0$ with
  $0 < c - d < \ln(c / d)$ and $\lambda \in [0, 1]$,
  $\ln(((1 - \lambda) + \lambda c) / ((1 - \lambda) + \lambda d)) \le \lambda \ln(c / d)$.
- `Papers.arxiv_2305_18348.mobiusArtanh_le_mul_artanhSum`: conditional inequality
  $F_\lambda(t_1, t_2, t_3) \le \lambda f(t_1, t_2, t_3)$ when
  $0 < t_1 + t_2 + t_3 + t_1 t_2 t_3 < f(t_1, t_2, t_3)$.

## Source correspondence

Formalizes Section 1 (Facts 4–6, Corollaries 7 and 9, and Lemma 8)
and the function definitions $f, g, F_\lambda, G_\lambda$ of Kunal Marwaha, *A useful inequality
of inverse hyperbolic tangent*, `arXiv:2305.18348v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_18348

open Set

/-! ### Core trivariate combinations -/

/-- The trivariate sum $f(t_1, t_2, t_3) = \mathrm{artanh}(t_1) + \mathrm{artanh}(t_2) +
\mathrm{artanh}(t_3)$. -/
@[expose, nolint defsWithUnderscore] noncomputable def artanhSum (t₁ t₂ t₃ : ℝ) : ℝ :=
  Real.artanh t₁ + Real.artanh t₂ + Real.artanh t₃

/-- Definitional formula for `artanhSum`. -/
theorem artanhSum_def :
    artanhSum = fun t₁ t₂ t₃ ↦ Real.artanh t₁ + Real.artanh t₂ + Real.artanh t₃ := rfl

/-- Evaluation of `artanhSum`. -/
@[simp, grind =]
lemma artanhSum_apply (t₁ t₂ t₃ : ℝ) :
    artanhSum t₁ t₂ t₃ = Real.artanh t₁ + Real.artanh t₂ + Real.artanh t₃ := rfl

/-- The weighted combination $g(t_1, t_2, t_3) = (t_1 + t_2 + t_3 + t_1 t_2 t_3)\,
f(t_1, t_2, t_3)$. -/
@[expose, nolint defsWithUnderscore] noncomputable def weightedArtanhSum (t₁ t₂ t₃ : ℝ) : ℝ :=
  (t₁ + t₂ + t₃ + t₁ * t₂ * t₃) * artanhSum t₁ t₂ t₃

/-- Definitional formula for `weightedArtanhSum`. -/
theorem weightedArtanhSum_def :
    weightedArtanhSum =
      fun t₁ t₂ t₃ ↦ (t₁ + t₂ + t₃ + t₁ * t₂ * t₃) * artanhSum t₁ t₂ t₃ := rfl

/-- Evaluation of `weightedArtanhSum`. -/
@[simp, grind =]
lemma weightedArtanhSum_apply (t₁ t₂ t₃ : ℝ) :
    weightedArtanhSum t₁ t₂ t₃ = (t₁ + t₂ + t₃ + t₁ * t₂ * t₃) * artanhSum t₁ t₂ t₃ := rfl

/-- The $\lambda$-damped Möbius inverse hyperbolic tangent
$F_\lambda(t_1, t_2, t_3) = \mathrm{artanh}\!\left(\frac{\lambda(t_1 + t_2 + t_3 + t_1 t_2 t_3)}
{1 + \lambda(t_1 t_2 + t_2 t_3 + t_3 t_1)}\right)$. -/
@[expose, nolint defsWithUnderscore] noncomputable def mobiusArtanh (lam t₁ t₂ t₃ : ℝ) : ℝ :=
  Real.artanh (lam * (t₁ + t₂ + t₃ + t₁ * t₂ * t₃) /
    (1 + lam * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁)))

/-- Definitional formula for `mobiusArtanh`. -/
theorem mobiusArtanh_def :
    mobiusArtanh = fun lam t₁ t₂ t₃ ↦
      Real.artanh (lam * (t₁ + t₂ + t₃ + t₁ * t₂ * t₃) /
        (1 + lam * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁))) := rfl

/-- Evaluation of `mobiusArtanh`. -/
@[simp, grind =]
lemma mobiusArtanh_apply (lam t₁ t₂ t₃ : ℝ) :
    mobiusArtanh lam t₁ t₂ t₃ =
      Real.artanh (lam * (t₁ + t₂ + t₃ + t₁ * t₂ * t₃) /
        (1 + lam * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁))) := rfl

/-- The weighted combination $G_\lambda(t_1, t_2, t_3) = (t_1 + t_2 + t_3 + t_1 t_2 t_3)\,
F_\lambda(t_1, t_2, t_3)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def weightedMobiusArtanh (lam t₁ t₂ t₃ : ℝ) : ℝ :=
  (t₁ + t₂ + t₃ + t₁ * t₂ * t₃) * mobiusArtanh lam t₁ t₂ t₃

/-- Definitional formula for `weightedMobiusArtanh`. -/
theorem weightedMobiusArtanh_def :
    weightedMobiusArtanh =
      fun lam t₁ t₂ t₃ ↦ (t₁ + t₂ + t₃ + t₁ * t₂ * t₃) * mobiusArtanh lam t₁ t₂ t₃ := rfl

/-- Evaluation of `weightedMobiusArtanh`. -/
@[simp, grind =]
lemma weightedMobiusArtanh_apply (lam t₁ t₂ t₃ : ℝ) :
    weightedMobiusArtanh lam t₁ t₂ t₃ =
      (t₁ + t₂ + t₃ + t₁ * t₂ * t₃) * mobiusArtanh lam t₁ t₂ t₃ := rfl

/-! ### Algebraic and logarithmic identities -/

/-- Logarithmic expression for $\mathrm{artanh}(a / b)$ when $b + a > 0$ and $b - a > 0$. -/
theorem artanh_div_eq_half_log {a b : ℝ} (hadd : 0 < b + a) (hsub : 0 < b - a) :
    Real.artanh (a / b) = 1 / 2 * Real.log ((b + a) / (b - a)) := by
  have hb : 0 < b := by linarith
  have hmem : a / b ∈ Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff₀ hb).mpr (by linarith), (div_le_iff₀ hb).mpr (by linarith)⟩
  rw [Real.artanh_eq_half_log hmem]
  congr 1
  field_simp [hb.ne']

/-- Three-variable product sum identity:
$(1 + \theta_1)(1 + \theta_2)(1 + \theta_3) + (1 - \theta_1)(1 - \theta_2)(1 - \theta_3) =
2(1 + \theta_1 \theta_2 + \theta_2 \theta_3 + \theta_3 \theta_1)$. -/
theorem prod_one_add_add_prod_one_sub (θ₁ θ₂ θ₃ : ℝ) :
    (1 + θ₁) * (1 + θ₂) * (1 + θ₃) + (1 - θ₁) * (1 - θ₂) * (1 - θ₃) =
      2 * (1 + θ₁ * θ₂ + θ₂ * θ₃ + θ₃ * θ₁) := by
  ring

/-- Three-variable product difference identity:
$(1 + \theta_1)(1 + \theta_2)(1 + \theta_3) - (1 - \theta_1)(1 - \theta_2)(1 - \theta_3) =
2(\theta_1 + \theta_2 + \theta_3 + \theta_1 \theta_2 \theta_3)$. -/
theorem prod_one_add_sub_prod_one_sub (θ₁ θ₂ θ₃ : ℝ) :
    (1 + θ₁) * (1 + θ₂) * (1 + θ₃) - (1 - θ₁) * (1 - θ₂) * (1 - θ₃) =
      2 * (θ₁ + θ₂ + θ₃ + θ₁ * θ₂ * θ₃) := by
  ring

/-- Logarithmic formula for `artanhSum` on $(-1, 1)^3$:
$f(t_1, t_2, t_3) = \frac{1}{2} \ln \frac{\prod_{i=1}^3 (1 + t_i)}{\prod_{i=1}^3 (1 - t_i)}$. -/
theorem artanhSum_eq_half_log {t₁ t₂ t₃ : ℝ}
    (ht₁ : t₁ ∈ Ioo (-1 : ℝ) 1) (ht₂ : t₂ ∈ Ioo (-1 : ℝ) 1) (ht₃ : t₃ ∈ Ioo (-1 : ℝ) 1) :
    artanhSum t₁ t₂ t₃ =
      1 / 2 * Real.log (((1 + t₁) * (1 + t₂) * (1 + t₃)) /
        ((1 - t₁) * (1 - t₂) * (1 - t₃))) := by
  have hp₁ : 0 < 1 + t₁ := by linarith [ht₁.1]
  have hp₂ : 0 < 1 + t₂ := by linarith [ht₂.1]
  have hp₃ : 0 < 1 + t₃ := by linarith [ht₃.1]
  have hm₁ : 0 < 1 - t₁ := by linarith [ht₁.2]
  have hm₂ : 0 < 1 - t₂ := by linarith [ht₂.2]
  have hm₃ : 0 < 1 - t₃ := by linarith [ht₃.2]
  rw [artanhSum_apply,
    Real.artanh_eq_half_log (Ioo_subset_Icc_self ht₁),
    Real.artanh_eq_half_log (Ioo_subset_Icc_self ht₂),
    Real.artanh_eq_half_log (Ioo_subset_Icc_self ht₃)]
  have hlog₁ : Real.log ((1 + t₁) / (1 - t₁)) = Real.log (1 + t₁) - Real.log (1 - t₁) :=
    Real.log_div hp₁.ne' hm₁.ne'
  have hlog₂ : Real.log ((1 + t₂) / (1 - t₂)) = Real.log (1 + t₂) - Real.log (1 - t₂) :=
    Real.log_div hp₂.ne' hm₂.ne'
  have hlog₃ : Real.log ((1 + t₃) / (1 - t₃)) = Real.log (1 + t₃) - Real.log (1 - t₃) :=
    Real.log_div hp₃.ne' hm₃.ne'
  have hnum : 0 < (1 + t₁) * (1 + t₂) * (1 + t₃) := by positivity
  have hden : 0 < (1 - t₁) * (1 - t₂) * (1 - t₃) := by positivity
  rw [Real.log_div hnum.ne' hden.ne',
    Real.log_mul (mul_pos hp₁ hp₂).ne' hp₃.ne', Real.log_mul hp₁.ne' hp₂.ne',
    Real.log_mul (mul_pos hm₁ hm₂).ne' hm₃.ne', Real.log_mul hm₁.ne' hm₂.ne',
    hlog₁, hlog₂, hlog₃]
  ring

/-- Product form of `mobiusArtanh`:
$F_\lambda(t_1, t_2, t_3) = \mathrm{artanh}\!\left(
\frac{\frac{\lambda}{2}(\prod (1 + t_i) - \prod (1 - t_i))}
{(1 - \lambda) + \frac{\lambda}{2}(\prod (1 + t_i) + \prod (1 - t_i))}\right)$. -/
theorem mobiusArtanh_eq_artanh_prod (lam t₁ t₂ t₃ : ℝ) :
    mobiusArtanh lam t₁ t₂ t₃ =
      Real.artanh ((lam / 2 * ((1 + t₁) * (1 + t₂) * (1 + t₃) -
          (1 - t₁) * (1 - t₂) * (1 - t₃))) /
        ((1 - lam) + lam / 2 * ((1 + t₁) * (1 + t₂) * (1 + t₃) +
          (1 - t₁) * (1 - t₂) * (1 - t₃)))) := by
  rw [mobiusArtanh_apply, prod_one_add_sub_prod_one_sub, prod_one_add_add_prod_one_sub]
  congr 1
  have hnum : lam / 2 * (2 * (t₁ + t₂ + t₃ + t₁ * t₂ * t₃)) =
      lam * (t₁ + t₂ + t₃ + t₁ * t₂ * t₃) := by ring
  have hden : (1 - lam) + lam / 2 * (2 * (1 + t₁ * t₂ + t₂ * t₃ + t₃ * t₁)) =
      1 + lam * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) := by ring
  rw [hnum, hden]

/-- Logarithmic formula for `mobiusArtanh` on $(-1, 1)^3$ and $\lambda \in [0, 1]$:
$F_\lambda(t_1, t_2, t_3) = \frac{1}{2} \ln \frac{(1 - \lambda) + \lambda \prod_{i=1}^3 (1 + t_i)}
{(1 - \lambda) + \lambda \prod_{i=1}^3 (1 - t_i)}$. -/
theorem mobiusArtanh_eq_half_log {lam t₁ t₂ t₃ : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1)
    (ht₁ : t₁ ∈ Ioo (-1 : ℝ) 1) (ht₂ : t₂ ∈ Ioo (-1 : ℝ) 1) (ht₃ : t₃ ∈ Ioo (-1 : ℝ) 1) :
    mobiusArtanh lam t₁ t₂ t₃ =
      1 / 2 * Real.log (((1 - lam) + lam * ((1 + t₁) * (1 + t₂) * (1 + t₃))) /
        ((1 - lam) + lam * ((1 - t₁) * (1 - t₂) * (1 - t₃)))) := by
  set c : ℝ := (1 + t₁) * (1 + t₂) * (1 + t₃)
  set d : ℝ := (1 - t₁) * (1 - t₂) * (1 - t₃)
  have hc : 0 < c := by
    have : 0 < 1 + t₁ := by linarith [ht₁.1]
    have : 0 < 1 + t₂ := by linarith [ht₂.1]
    have : 0 < 1 + t₃ := by linarith [ht₃.1]
    positivity
  have hd : 0 < d := by
    have : 0 < 1 - t₁ := by linarith [ht₁.2]
    have : 0 < 1 - t₂ := by linarith [ht₂.2]
    have : 0 < 1 - t₃ := by linarith [ht₃.2]
    positivity
  have hadd : 0 < ((1 - lam) + lam / 2 * (c + d)) + (lam / 2 * (c - d)) := by
    have heq : ((1 - lam) + lam / 2 * (c + d)) + (lam / 2 * (c - d)) = (1 - lam) + lam * c := by
      ring
    rw [heq]
    rcases eq_or_lt_of_le hlam.1 with rfl | hpos
    · norm_num
    · have : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
      nlinarith
  have hsub : 0 < ((1 - lam) + lam / 2 * (c + d)) - (lam / 2 * (c - d)) := by
    have heq : ((1 - lam) + lam / 2 * (c + d)) - (lam / 2 * (c - d)) = (1 - lam) + lam * d := by
      ring
    rw [heq]
    rcases eq_or_lt_of_le hlam.1 with rfl | hpos
    · norm_num
    · have : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
      nlinarith
  rw [mobiusArtanh_eq_artanh_prod, artanh_div_eq_half_log hadd hsub]
  congr 2
  ring

/-! ### Core logarithmic convex-combination ratio inequality -/

private noncomputable def hAux (x t : ℝ) : ℝ :=
  Real.log (1 + t * (x - 1)) - t * Real.log x

private lemma one_add_mul_sub_one_pos {x t : ℝ} (hx : 0 < x) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 + t * (x - 1) := by
  have heq : 1 + t * (x - 1) = (1 - t) + t * x := by ring
  rw [heq]
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · norm_num
  · have : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    nlinarith

private lemma hAux_zero (x : ℝ) : hAux x 0 = 0 := by
  simp [hAux]

private lemma hAux_one (x : ℝ) : hAux x 1 = 0 := by
  simp [hAux]

private lemma hasDerivAt_hAux {x t : ℝ} (hx : 0 < x) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (hAux x) ((x - 1) / (1 + t * (x - 1)) - Real.log x) t := by
  have hpos : 0 < 1 + t * (x - 1) := one_add_mul_sub_one_pos hx ht
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s * (x - 1)) (x - 1) t := by
    simpa using ((hasDerivAt_id t).mul_const (x - 1)).const_add 1
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s * (x - 1)))
      ((x - 1) / (1 + t * (x - 1))) t :=
    hlin.log hpos.ne'
  have hmul : HasDerivAt (fun s : ℝ ↦ s * Real.log x) (Real.log x) t := by
    simpa using (hasDerivAt_id t).mul_const (Real.log x)
  exact hlog.sub hmul

private lemma hasDerivAt_hAux_deriv {x t : ℝ} (hx : 0 < x) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ (x - 1) / (1 + s * (x - 1)) - Real.log x)
      (-((x - 1) ^ 2 / (1 + t * (x - 1)) ^ 2)) t := by
  have hpos : 0 < 1 + t * (x - 1) := one_add_mul_sub_one_pos hx ht
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s * (x - 1)) (x - 1) t := by
    simpa using ((hasDerivAt_id t).mul_const (x - 1)).const_add 1
  have hdiv : HasDerivAt (fun s : ℝ ↦ (x - 1) / (1 + s * (x - 1)))
      ((0 * (1 + t * (x - 1)) - (x - 1) * (x - 1)) / (1 + t * (x - 1)) ^ 2) t :=
    (hasDerivAt_const t (x - 1)).div hlin hpos.ne'
  convert hdiv.sub_const (Real.log x) using 1
  ring

private lemma hAux_nonneg {x t : ℝ} (hx : 0 < x) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ hAux x t := by
  let g' : ℝ → ℝ := fun s ↦ (x - 1) / (1 + s * (x - 1)) - Real.log x
  have hg'_anti : AntitoneOn g' (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s hs ↦ (hasDerivAt_hAux_deriv hx hs).continuousAt.continuousWithinAt)
      (fun s hs ↦
        (hasDerivAt_hAux_deriv hx (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs' : s ∈ Icc (0 : ℝ) 1 := interior_subset hs
    rw [(hasDerivAt_hAux_deriv hx hs').deriv]
    have hsq : 0 ≤ (x - 1) ^ 2 / (1 + s * (x - 1)) ^ 2 := by positivity
    linarith
  have hg_cont : ContinuousOn (hAux x) (Icc 0 1) :=
    fun s hs ↦ (hasDerivAt_hAux hx hs).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ (hAux x) (interior (Icc 0 1)) :=
    fun s hs ↦ (hasDerivAt_hAux hx (interior_subset hs)).differentiableAt.differentiableWithinAt
  by_cases h0 : g' 0 ≤ 0
  · have hanti : AntitoneOn (hAux x) (Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hg_cont hg_diff fun s hs ↦ ?_
      have hs' : s ∈ Icc (0 : ℝ) 1 := interior_subset hs
      rw [(hasDerivAt_hAux hx hs').deriv]
      exact (hg'_anti ⟨le_rfl, zero_le_one⟩ hs' hs'.1).trans h0
    rw [← hAux_one x]
    exact hanti ht ⟨zero_le_one, le_rfl⟩ ht.2
  · push Not at h0
    by_cases h1 : 0 ≤ g' 1
    · have hmono : MonotoneOn (hAux x) (Icc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hg_cont hg_diff fun s hs ↦ ?_
        have hs' : s ∈ Icc (0 : ℝ) 1 := interior_subset hs
        rw [(hasDerivAt_hAux hx hs').deriv]
        exact h1.trans (hg'_anti hs' ⟨zero_le_one, le_rfl⟩ hs'.2)
      rw [← hAux_zero x]
      exact hmono ⟨le_rfl, zero_le_one⟩ ht ht.1
    · push Not at h1
      have hg'_cont : ContinuousOn g' (Icc 0 1) :=
        fun s hs ↦ (hasDerivAt_hAux_deriv hx hs).continuousAt.continuousWithinAt
      obtain ⟨t₀, ht₀, hroot⟩ := intermediate_value_Icc' zero_le_one hg'_cont ⟨h1.le, h0.le⟩
      rcases le_total t t₀ with hle | hge
      · have hmono : MonotoneOn (hAux x) (Icc 0 t₀) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀)
            (hg_cont.mono (Icc_subset_Icc_right ht₀.2))
            (hg_diff.mono (interior_mono (Icc_subset_Icc_right ht₀.2))) fun s hs ↦ ?_
          have hs0 : s ∈ Icc (0 : ℝ) t₀ := interior_subset hs
          have hs1 : s ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht₀.2 hs0
          rw [(hasDerivAt_hAux hx hs1).deriv, ← hroot]
          exact hg'_anti hs1 ht₀ hs0.2
        rw [← hAux_zero x]
        exact hmono ⟨le_rfl, ht₀.1⟩ ⟨ht.1, hle⟩ ht.1
      · have hanti : AntitoneOn (hAux x) (Icc t₀ 1) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ 1)
            (hg_cont.mono (Icc_subset_Icc_left ht₀.1))
            (hg_diff.mono (interior_mono (Icc_subset_Icc_left ht₀.1))) fun s hs ↦ ?_
          have hs0 : s ∈ Icc t₀ 1 := interior_subset hs
          have hs1 : s ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc_left ht₀.1 hs0
          rw [(hasDerivAt_hAux hx hs1).deriv, ← hroot]
          exact hg'_anti ht₀ hs1 hs0.1
        rw [← hAux_one x]
        exact hanti ⟨hge, ht.2⟩ ⟨ht₀.2, le_rfl⟩ hlam_le
          where hlam_le : t ≤ 1 := ht.2

private lemma nonpos_of_anti_mono_endpoints (φ : ℝ → ℝ) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (h0 : φ 0 = 0) (h1 : φ 1 = 0)
    (hanti : AntitoneOn φ (Icc 0 t₀)) (hmono : MonotoneOn φ (Icc t₀ 1))
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    φ lam ≤ 0 := by
  rcases le_total lam t₀ with hle | hge
  · rw [← h0]
    exact hanti ⟨le_rfl, ht₀.1⟩ ⟨hlam.1, hle⟩ hlam.1
  · rw [← h1]
    exact hmono ⟨hge, hlam.2⟩ ⟨ht₀.2, le_rfl⟩ hlam.2

private lemma false_of_quad_neg_on_Ico {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hQ_neg : ∀ s ∈ Ico (0 : ℝ) 1,
      (c - d) - Real.log (c / d) * ((1 + s * (c - 1)) * (1 + s * (d - 1))) < 0) :
    False := by
  let φ : ℝ → ℝ := fun t ↦ hAux c t - hAux d t
  let D : ℝ → ℝ := fun t ↦ (1 + t * (c - 1)) * (1 + t * (d - 1))
  let Q : ℝ → ℝ := fun t ↦ (c - d) - Real.log (c / d) * D t
  have hD_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < D s := fun s hs ↦
    mul_pos (one_add_mul_sub_one_pos hc hs) (one_add_mul_sub_one_pos hd hs)
  have hφ_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (Q s / D s) s := by
    intro s hs
    have h1 := (hasDerivAt_hAux hc hs).sub (hasDerivAt_hAux hd hs)
    convert h1 using 1
    have h1c : (1 + s * (c - 1)) ≠ 0 := (one_add_mul_sub_one_pos hc hs).ne'
    have h1d : (1 + s * (d - 1)) ≠ 0 := (one_add_mul_sub_one_pos hd hs).ne'
    have hlog : Real.log (c / d) = Real.log c - Real.log d := Real.log_div hc.ne' hd.ne'
    dsimp only [Q, D]
    rw [hlog]
    field_simp [h1c, h1d]
    ring
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt
  have hφ_diff : DifferentiableOn ℝ φ (interior (Icc 0 1)) :=
    fun s hs ↦ (hφ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn φ (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hφ_cont hφ_diff fun s hs ↦ ?_
    have hs1 : s ∈ Icc (0 : ℝ) 1 := interior_subset hs
    have hs0 : s ∈ Ico (0 : ℝ) 1 := by
      rw [interior_Icc] at hs
      exact Ioo_subset_Ico_self hs
    rw [(hφ_deriv s hs1).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (hQ_neg s hs0).le (hD_pos s hs1).le
  have hlt : φ (1 / 2) < φ 0 := by
    have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 2)) (hφ_cont.mono hsub)
      (fun s hs ↦ ?_) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    have hs0 : s ∈ Icc (0 : ℝ) (1 / 2) := interior_subset hs
    have hs1 : s ∈ Icc (0 : ℝ) 1 := hsub hs0
    rw [(hφ_deriv s hs1).deriv]
    exact div_neg_of_neg_of_pos (hQ_neg s ⟨hs0.1, by linarith [hs0.2]⟩) (hD_pos s hs1)
  have hle : φ 1 ≤ φ (1 / 2) := hanti ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩ (by norm_num)
  have hφ0 : φ 0 = 0 := by simp [φ, hAux_zero]
  have hφ1 : φ 1 = 0 := by simp [φ, hAux_one]
  linarith

private lemma nonpos_of_quad_sign_change {c d lam : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hQ : ∀ Q : ℝ → ℝ,
      (∀ t : ℝ, Q t = (c - d) - Real.log (c / d) * ((1 + t * (c - 1)) * (1 + t * (d - 1)))) →
      ∃ t₀ ∈ Icc (0 : ℝ) 1,
        (∀ t ∈ Icc (0 : ℝ) t₀, Q t ≤ 0) ∧ (∀ t ∈ Icc t₀ 1, 0 ≤ Q t)) :
    hAux c lam - hAux d lam ≤ 0 := by
  let φ : ℝ → ℝ := fun t ↦ hAux c t - hAux d t
  let D : ℝ → ℝ := fun t ↦ (1 + t * (c - 1)) * (1 + t * (d - 1))
  let Q : ℝ → ℝ := fun t ↦ (c - d) - Real.log (c / d) * D t
  have hD_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < D t := fun t ht ↦
    mul_pos (one_add_mul_sub_one_pos hc ht) (one_add_mul_sub_one_pos hd ht)
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (Q t / D t) t := by
    intro t ht
    have h1 := (hasDerivAt_hAux hc ht).sub (hasDerivAt_hAux hd ht)
    convert h1 using 1
    have h1c : (1 + t * (c - 1)) ≠ 0 := (one_add_mul_sub_one_pos hc ht).ne'
    have h1d : (1 + t * (d - 1)) ≠ 0 := (one_add_mul_sub_one_pos hd ht).ne'
    have hlog : Real.log (c / d) = Real.log c - Real.log d := Real.log_div hc.ne' hd.ne'
    dsimp only [Q, D]
    rw [hlog]
    field_simp [h1c, h1d]
    ring
  obtain ⟨t₀, ht₀, hQ_neg, hQ_pos⟩ := hQ Q (fun _ ↦ rfl)
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt
  have hφ_diff : DifferentiableOn ℝ φ (interior (Icc 0 1)) :=
    fun t ht ↦ (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hφ0 : φ 0 = 0 := by simp [φ, hAux_zero]
  have hφ1 : φ 1 = 0 := by simp [φ, hAux_one]
  refine nonpos_of_anti_mono_endpoints φ ht₀ hφ0 hφ1 ?_ ?_ hlam
  · refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t₀)
      (hφ_cont.mono (Icc_subset_Icc_right ht₀.2))
      (hφ_diff.mono (interior_mono (Icc_subset_Icc_right ht₀.2))) fun t ht ↦ ?_
    have ht' : t ∈ Icc (0 : ℝ) t₀ := interior_subset ht
    have ht1 : t ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht₀.2 ht'
    rw [(hφ_deriv t ht1).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (hQ_neg t ht') (hD_pos t ht1).le
  · refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ 1)
      (hφ_cont.mono (Icc_subset_Icc_left ht₀.1))
      (hφ_diff.mono (interior_mono (Icc_subset_Icc_left ht₀.1))) fun t ht ↦ ?_
    have ht' : t ∈ Icc t₀ 1 := interior_subset ht
    have ht1 : t ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc_left ht₀.1 ht'
    rw [(hφ_deriv t ht1).deriv]
    exact div_nonneg (hQ_pos t ht') (hD_pos t ht1).le

/-- **Core logarithmic ratio lemma**:
Let $c, d \in \mathbb{R}_{>0}$ satisfy $0 < c - d < \ln(c / d)$. Then for every
$\lambda \in [0, 1]$,
$$\ln \frac{(1 - \lambda) + \lambda c}{(1 - \lambda) + \lambda d} \le \lambda \ln \frac{c}{d}.$$ -/
theorem log_convex_comb_ratio_le {c d lam : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hcd_pos : 0 < c - d) (hcd_lt : c - d < Real.log (c / d))
    (hlam : lam ∈ Icc (0 : ℝ) 1) :
    Real.log (((1 - lam) + lam * c) / ((1 - lam) + lam * d)) ≤ lam * Real.log (c / d) := by
  have hnum_pos : 0 < (1 - lam) + lam * c := by
    have : (1 - lam) + lam * c = 1 + lam * (c - 1) := by ring
    rw [this]; exact one_add_mul_sub_one_pos hc hlam
  have hden_pos : 0 < (1 - lam) + lam * d := by
    have : (1 - lam) + lam * d = 1 + lam * (d - 1) := by ring
    rw [this]; exact one_add_mul_sub_one_pos hd hlam
  rw [Real.log_div hnum_pos.ne' hden_pos.ne', Real.log_div hc.ne' hd.ne',
    show (1 - lam) + lam * c = 1 + lam * (c - 1) by ring,
    show (1 - lam) + lam * d = 1 + lam * (d - 1) by ring,
    ← sub_nonpos]
  have hrewrite : Real.log (1 + lam * (c - 1)) - Real.log (1 + lam * (d - 1)) -
      lam * (Real.log c - Real.log d) = hAux c lam - hAux d lam := by
    dsimp only [hAux]; ring
  rw [hrewrite]
  by_cases hc1 : c = 1
  · subst hc1
    have h0 : hAux 1 lam = 0 := by simp [hAux]
    rw [h0, zero_sub, neg_nonpos]
    exact hAux_nonneg hd hlam
  by_cases hd1 : d = 1
  · subst hd1
    rw [div_one] at hcd_lt
    linarith [Real.log_le_sub_one_of_pos hc]
  have hlog_pos : 0 < Real.log (c / d) := lt_trans hcd_pos hcd_lt
  rcases lt_or_gt_of_ne hd1 with hd_lt | hd_gt
  · rcases lt_or_gt_of_ne hc1 with hc_lt | hc_gt
    · -- Case `c < 1` and `d < 1`: `Q` is strictly monotone on `[0, 1]`.
      refine nonpos_of_quad_sign_change hc hd hlam fun Q hQ_def ↦ ?_
      have hQ0 : Q 0 < 0 := by rw [hQ_def]; simp; linarith
      have hQ_smono : StrictMonoOn Q (Icc 0 1) := by
        intro s hs t ht hst
        rw [hQ_def, hQ_def]
        have hD_lt : (1 + t * (c - 1)) * (1 + t * (d - 1)) <
            (1 + s * (c - 1)) * (1 + s * (d - 1)) := by
          have hdiff : (1 + s * (c - 1)) * (1 + s * (d - 1)) -
              (1 + t * (c - 1)) * (1 + t * (d - 1)) =
              (t - s) * ((1 - c) * (1 - t * (1 - d)) + (1 - d) * (1 - s * (1 - c))) := by
            ring
          have h1c : 0 < 1 - c := by linarith
          have h1d : 0 < 1 - d := by linarith
          have ht1 : 0 < 1 - t * (1 - d) := by nlinarith [ht.1, ht.2]
          have hs1 : 0 < 1 - s * (1 - c) := by nlinarith [hs.1, hs.2]
          have hpos_diff : 0 <
              (t - s) * ((1 - c) * (1 - t * (1 - d)) + (1 - d) * (1 - s * (1 - c))) :=
            mul_pos (sub_pos.mpr hst) (by positivity)
          linarith
        nlinarith
      by_cases hQ1 : Q 1 ≤ 0
      · exfalso
        refine false_of_quad_neg_on_Ico hc hd fun s hs ↦ ?_
        rw [← hQ_def]
        exact lt_of_lt_of_le (hQ_smono (Ico_subset_Icc_self hs) ⟨zero_le_one, le_rfl⟩ hs.2) hQ1
      · push Not at hQ1
        have hQ_cont : ContinuousOn Q (Icc 0 1) := by
          have hQ_eq :
              Q = fun t ↦ (c - d) - Real.log (c / d) * ((1 + t * (c - 1)) * (1 + t * (d - 1))) :=
            funext hQ_def
          rw [hQ_eq]; fun_prop
        obtain ⟨t₀, ht₀, hroot⟩ := intermediate_value_Icc zero_le_one hQ_cont ⟨hQ0.le, hQ1.le⟩
        exact ⟨t₀, ht₀,
          fun t ht ↦ hroot ▸ hQ_smono.monotoneOn (Icc_subset_Icc_right ht₀.2 ht) ht₀ ht.2,
          fun t ht ↦ hroot ▸ hQ_smono.monotoneOn ht₀ (Icc_subset_Icc_left ht₀.1 ht) ht.1⟩
    · -- Case `c > 1` and `d < 1`: `Q` is convex on `[0, 1]`.
      refine nonpos_of_quad_sign_change hc hd hlam fun Q hQ_def ↦ ?_
      have hQ0 : Q 0 < 0 := by rw [hQ_def]; simp; linarith
      have hQ_conv : ∀ {a b s t : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
          Q (a * s + b * t) ≤ a * Q s + b * Q t := by
        intro a b s t ha hb hab
        rw [hQ_def, hQ_def, hQ_def]
        have hdiff : ((c - d) - Real.log (c / d) *
              ((1 + (a * s + b * t) * (c - 1)) * (1 + (a * s + b * t) * (d - 1)))) -
            (a * ((c - d) - Real.log (c / d) * ((1 + s * (c - 1)) * (1 + s * (d - 1)))) +
              b * ((c - d) - Real.log (c / d) * ((1 + t * (c - 1)) * (1 + t * (d - 1))))) =
            -(a * b * Real.log (c / d) * (1 - d) * (c - 1) * (s - t) ^ 2) := by
          have ha_eq : a = 1 - b := by linarith
          subst ha_eq
          ring
        have hsq : 0 ≤ a * b * Real.log (c / d) * (1 - d) * (c - 1) * (s - t) ^ 2 := by
          have : 0 < 1 - d := by linarith
          have : 0 < c - 1 := by linarith
          positivity
        linarith
      by_cases hQ1 : Q 1 ≤ 0
      · exfalso
        refine false_of_quad_neg_on_Ico hc hd fun s hs ↦ ?_
        rw [← hQ_def]
        have hs_eq : s = (1 - s) * 0 + s * 1 := by ring
        have h1s : 0 < 1 - s := sub_pos.mpr hs.2
        have hconv_s := hQ_conv (s := 0) (t := 1) h1s.le hs.1 (by ring : (1 - s) + s = 1)
        rw [← hs_eq] at hconv_s
        have hterm1 : (1 - s) * Q 0 < 0 := mul_neg_of_pos_of_neg h1s hQ0
        have hterm2 : s * Q 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.1 hQ1
        linarith
      · push Not at hQ1
        have hQ_cont : ContinuousOn Q (Icc 0 1) := by
          have hQ_eq :
              Q = fun t ↦ (c - d) - Real.log (c / d) * ((1 + t * (c - 1)) * (1 + t * (d - 1))) :=
            funext hQ_def
          rw [hQ_eq]; fun_prop
        obtain ⟨t₀, ht₀, hroot⟩ := intermediate_value_Icc zero_le_one hQ_cont ⟨hQ0.le, hQ1.le⟩
        have ht₀_pos : 0 < t₀ := by
          rcases eq_or_lt_of_le ht₀.1 with rfl | hpos
          · linarith
          · exact hpos
        refine ⟨t₀, ht₀, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · have ht_eq : t = (1 - t / t₀) * 0 + (t / t₀) * t₀ := by
            field_simp [ht₀_pos.ne']; ring
          have ha : 0 ≤ 1 - t / t₀ := sub_nonneg.mpr ((div_le_one ht₀_pos).mpr ht.2)
          have hb : 0 ≤ t / t₀ := div_nonneg ht.1 ht₀_pos.le
          have hconv_t := hQ_conv (s := 0) (t := t₀) ha hb (by ring : (1 - t / t₀) + t / t₀ = 1)
          rw [← ht_eq, hroot] at hconv_t
          nlinarith
        · rcases eq_or_lt_of_le ht.1 with rfl | hlt
          · exact hroot.ge
          · have ht_pos : 0 < t := lt_trans ht₀_pos hlt
            have ht₀_eq : t₀ = ((t - t₀) / t) * 0 + (t₀ / t) * t := by
              field_simp [ht_pos.ne']; ring
            have ha : 0 ≤ (t - t₀) / t := div_nonneg (sub_nonneg.mpr hlt.le) ht_pos.le
            have hb : 0 < t₀ / t := div_pos ht₀_pos ht_pos
            have hconv_t := hQ_conv (s := 0) (t := t) ha hb.le (by field_simp [ht_pos.ne']; ring)
            rw [← ht₀_eq, hroot] at hconv_t
            have ha_pos : 0 < (t - t₀) / t := div_pos (sub_pos.mpr hlt) ht_pos
            have hmul_pos : 0 < (t₀ / t) * Q t := by nlinarith
            exact ((mul_pos_iff_of_pos_left hb).mp hmul_pos).le
  · -- Case `c > 1` and `d > 1`: `Q` is strictly negative on `[0, 1)`, impossible.
    exfalso
    refine false_of_quad_neg_on_Ico hc hd fun s hs ↦ ?_
    have hD_ge : 1 ≤ (1 + s * (c - 1)) * (1 + s * (d - 1)) := by
      have : 0 ≤ s * (c - 1) := by nlinarith [hs.1]
      have : 0 ≤ s * (d - 1) := by nlinarith [hs.1]
      nlinarith
    nlinarith

/-- **Conditional trivariate comparison**:
If $\lambda \in [0, 1]$ and $t_1, t_2, t_3 \in (-1, 1)$ satisfy
$0 < t_1 + t_2 + t_3 + t_1 t_2 t_3 < f(t_1, t_2, t_3)$, then
$F_\lambda(t_1, t_2, t_3) \le \lambda f(t_1, t_2, t_3)$. -/
theorem mobiusArtanh_le_mul_artanhSum {lam t₁ t₂ t₃ : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1)
    (ht₁ : t₁ ∈ Ioo (-1 : ℝ) 1) (ht₂ : t₂ ∈ Ioo (-1 : ℝ) 1) (ht₃ : t₃ ∈ Ioo (-1 : ℝ) 1)
    (hpos : 0 < t₁ + t₂ + t₃ + t₁ * t₂ * t₃)
    (hlt : t₁ + t₂ + t₃ + t₁ * t₂ * t₃ < artanhSum t₁ t₂ t₃) :
    mobiusArtanh lam t₁ t₂ t₃ ≤ lam * artanhSum t₁ t₂ t₃ := by
  set c : ℝ := (1 + t₁) * (1 + t₂) * (1 + t₃)
  set d : ℝ := (1 - t₁) * (1 - t₂) * (1 - t₃)
  have hc : 0 < c := by
    have : 0 < 1 + t₁ := by linarith [ht₁.1]
    have : 0 < 1 + t₂ := by linarith [ht₂.1]
    have : 0 < 1 + t₃ := by linarith [ht₃.1]
    positivity
  have hd : 0 < d := by
    have : 0 < 1 - t₁ := by linarith [ht₁.2]
    have : 0 < 1 - t₂ := by linarith [ht₂.2]
    have : 0 < 1 - t₃ := by linarith [ht₃.2]
    positivity
  have hcd_eq : c - d = 2 * (t₁ + t₂ + t₃ + t₁ * t₂ * t₃) :=
    prod_one_add_sub_prod_one_sub t₁ t₂ t₃
  have hlog_eq : Real.log (c / d) = 2 * artanhSum t₁ t₂ t₃ := by
    rw [artanhSum_eq_half_log ht₁ ht₂ ht₃]
    ring
  have hcd_pos : 0 < c - d := by linarith
  have hcd_lt : c - d < Real.log (c / d) := by linarith
  rw [mobiusArtanh_eq_half_log hlam ht₁ ht₂ ht₃, artanhSum_eq_half_log ht₁ ht₂ ht₃]
  have hmain := log_convex_comb_ratio_le hc hd hcd_pos hcd_lt hlam
  linarith

end Papers.arxiv_2305_18348
