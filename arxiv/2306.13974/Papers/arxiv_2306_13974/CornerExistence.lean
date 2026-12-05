module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, T. Raja Sekhar, "On a
   degenerate boundary value problem to relativistic magnetohydrodynamics with a general
   pressure law", arXiv:2306.13974, https://arxiv.org/abs/2306.13974. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2306_13974.CornerCompatibility
public import Papers.arxiv_2306_13974.HodographRegularity
public import Papers.arxiv_2306_13974.HodographSolution
public import Papers.arxiv_2306_13974.PicardIteration

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.Compact

/-!
# Taylor Bootstrap and Classical `C¹` Existence Under Corner Compatibility

Builds on `Papers/arxiv_2306_13974/CornerCompatibility.lean` to prove the two-pass `O(s⁵)`
singular ODE Taylor bootstrap for `solV ker frc (s, 0)`, the `O(s⁴)` vanishing of the
characteristic boundary residual `integrandU - b₁'`, and classical `C¹` existence and
unconditional uniqueness for the RMHD-form homogenized singular hyperbolic system (equation (4.20)
of Barthwal and Raja Sekhar, `arXiv:2306.13974v1`) under fourth-order corner compatibility.

## Main declarations

- `solV_zero_snd_taylor`: two-pass singular ODE Taylor bootstrap for `solV ker frc (s, 0)` up to
  `O(s⁵)`.
- `integrandU_sub_b'_O_s4`: fourth-order vanishing of the characteristic boundary residual
  `integrandU ker frc (solU ker frc) (solV ker frc) s 0 - b₁' s = O(s⁴)`.
- `exists_unique_homogenizedC1Sol_of_cornerCompat`: classical `C¹` existence, unconditional
  uniqueness, and quadratic vanishing of `(U, V)` and `(U_χ, V_χ)` on `[0, δ] × [0, δ]`.

## Source correspondence

Formalizes the sufficiency half of the corner compatibility analysis in Section 4.3 of Barthwal
and Raja Sekhar (`arXiv:2306.13974v1`, `main.tex`, equations
`eq: 4.19`, `eq: 4.20`, and Theorem `t: 4.1`).

## Formalization Notes

Together with the necessary second- and third-order corner compatibility equations from
`Papers/arxiv_2306_13974/CornerCompatibility.lean`, the fourth-order compatibility expansion of
`b₁'` at `s = 0` ensures quadratic vanishing of the differentiated boundary trace
`bχ(s) = (integrandU(s, 0) - b₁'(s)) / λ(s)` and yields a unique classical `C¹` solution.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_13974

open Filter MeasureTheory Set Topology

/-! ### 1. Algebraic Residual Identities and Remainder Bounds -/

private lemma abs_sum5_pmmmp {x₁ x₂ x₃ x₄ x₅ b₁ b₂ b₃ b₄ b₅ : ℝ}
    (h₁ : |x₁| ≤ b₁) (h₂ : |x₂| ≤ b₂) (h₃ : |x₃| ≤ b₃) (h₄ : |x₄| ≤ b₄) (h₅ : |x₅| ≤ b₅) :
    |x₁ + x₂ - x₃ - x₄ + x₅| ≤ b₁ + b₂ + b₃ + b₄ + b₅ := by
  linarith [abs_add_le (x₁ + x₂ - x₃ - x₄) x₅, abs_sub (x₁ + x₂ - x₃) x₄,
    abs_sub (x₁ + x₂) x₃, abs_add_le x₁ x₂]

private lemma abs_sum6_pmmmmp {x₁ x₂ x₃ x₄ x₅ x₆ b₁ b₂ b₃ b₄ b₅ b₆ : ℝ}
    (h₁ : |x₁| ≤ b₁) (h₂ : |x₂| ≤ b₂) (h₃ : |x₃| ≤ b₃)
    (h₄ : |x₄| ≤ b₄) (h₅ : |x₅| ≤ b₅) (h₆ : |x₆| ≤ b₆) :
    |x₁ + x₂ - x₃ - x₄ - x₅ + x₆| ≤ b₁ + b₂ + b₃ + b₄ + b₅ + b₆ := by
  linarith [abs_add_le (x₁ + x₂ - x₃ - x₄ - x₅) x₆, abs_sub (x₁ + x₂ - x₃ - x₄) x₅,
    abs_sub (x₁ + x₂ - x₃) x₄, abs_sub (x₁ + x₂) x₃, abs_add_le x₁ x₂]

private lemma abs_sum9_pmmmmpmmm {x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ : ℝ}
    (h₁ : |x₁| ≤ b₁) (h₂ : |x₂| ≤ b₂) (h₃ : |x₃| ≤ b₃) (h₄ : |x₄| ≤ b₄) (h₅ : |x₅| ≤ b₅)
    (h₆ : |x₆| ≤ b₆) (h₇ : |x₇| ≤ b₇) (h₈ : |x₈| ≤ b₈) (h₉ : |x₉| ≤ b₉) :
    |x₁ + x₂ - x₃ - x₄ - x₅ - x₆ + x₇ - x₈ - x₉| ≤
      b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ + b₈ + b₉ := by
  linarith [abs_sub (x₁ + x₂ - x₃ - x₄ - x₅ - x₆ + x₇ - x₈) x₉,
    abs_sub (x₁ + x₂ - x₃ - x₄ - x₅ - x₆ + x₇) x₈,
    abs_add_le (x₁ + x₂ - x₃ - x₄ - x₅ - x₆) x₇,
    abs_sub (x₁ + x₂ - x₃ - x₄ - x₅) x₆, abs_sub (x₁ + x₂ - x₃ - x₄) x₅,
    abs_sub (x₁ + x₂ - x₃) x₄, abs_sub (x₁ + x₂) x₃, abs_add_le x₁ x₂]

private lemma abs_sub_c₂_quad_of_quartic {s δ c₂s c₂₀ c₂''₀ Cc₂ : ℝ}
    (hs0 : 0 ≤ s) (hsδ : s ≤ δ) (hCc₂ : 0 ≤ Cc₂)
    (hbd : |c₂s - (c₂₀ + (c₂''₀ / 2) * s ^ 2)| ≤ Cc₂ * s ^ 4) :
    |c₂s - c₂₀| ≤ (|c₂''₀| / 2 + Cc₂ * δ ^ 2) * s ^ 2 := by
  have ha := abs_add_le (c₂s - (c₂₀ + (c₂''₀ / 2) * s ^ 2)) ((c₂''₀ / 2) * s ^ 2)
  rw [show c₂s - (c₂₀ + (c₂''₀ / 2) * s ^ 2) + (c₂''₀ / 2) * s ^ 2 = c₂s - c₂₀ by ring,
    abs_mul, abs_div, abs_two, abs_of_nonneg (sq_nonneg s)] at ha
  have hsq : s ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith) hsδ
  have h4 : s ^ 4 ≤ δ ^ 2 * s ^ 2 := by nlinarith [sq_nonneg s]
  have hCc4 : Cc₂ * s ^ 4 ≤ Cc₂ * δ ^ 2 * s ^ 2 :=
    (mul_le_mul_of_nonneg_left h4 hCc₂).trans_eq (by ring)
  linarith

private lemma abs_sub_cubic_of_quintic {s δ x c₂ c₃ c₄ Cr : ℝ}
    (hs0 : 0 ≤ s) (hsδ : s ≤ δ) (hCr : 0 ≤ Cr)
    (hx : |x - (c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4)| ≤ Cr * s ^ 5) :
    |x - (c₂ * s ^ 2 + c₃ * s ^ 3)| ≤ (|c₄| + Cr * δ) * s ^ 4 := by
  have ha := abs_add_le (x - (c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4)) (c₄ * s ^ 4)
  rw [show x - (c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4) + c₄ * s ^ 4 =
    x - (c₂ * s ^ 2 + c₃ * s ^ 3) by ring, abs_mul, abs_pow, abs_of_nonneg hs0] at ha
  have h5 : s ^ 5 ≤ δ * s ^ 4 := by nlinarith [pow_nonneg hs0 4, hsδ]
  have hCr5 : Cr * s ^ 5 ≤ Cr * δ * s ^ 4 :=
    (mul_le_mul_of_nonneg_left h5 hCr).trans_eq (by ring)
  linarith

private lemma abs_sub_quad_of_quintic {s δ x c₂ c₃ c₄ Cr : ℝ}
    (hs0 : 0 ≤ s) (hsδ : s ≤ δ) (hCr : 0 ≤ Cr)
    (hx : |x - (c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4)| ≤ Cr * s ^ 5) :
    |x - c₂ * s ^ 2| ≤ (|c₃| + |c₄| * δ + Cr * δ ^ 2) * s ^ 3 := by
  have ha1 := abs_add_le (x - (c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4)) (c₃ * s ^ 3 + c₄ * s ^ 4)
  have ha2 := abs_add_le (c₃ * s ^ 3) (c₄ * s ^ 4)
  rw [show x - (c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4) + (c₃ * s ^ 3 + c₄ * s ^ 4) =
    x - c₂ * s ^ 2 by ring] at ha1
  rw [abs_mul, abs_pow, abs_mul, abs_pow, abs_of_nonneg hs0] at ha2
  have hsq : s ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith) hsδ
  have h4 : |c₄| * s ^ 4 ≤ |c₄| * δ * s ^ 3 := by
    have : s ^ 4 ≤ δ * s ^ 3 := by nlinarith [pow_nonneg hs0 3, hsδ]
    exact (mul_le_mul_of_nonneg_left this (abs_nonneg c₄)).trans_eq (by ring)
  have h5 : Cr * s ^ 5 ≤ Cr * δ ^ 2 * s ^ 3 := by
    have : s ^ 5 ≤ δ ^ 2 * s ^ 3 := by nlinarith [pow_nonneg hs0 3, hsq]
    exact (mul_le_mul_of_nonneg_left this hCr).trans_eq (by ring)
  linarith

private lemma ode_resid_pass1_id {s : ℝ} (hs : s ≠ 0)
    (V b c₁ c₂ c₂₀ a₀₀ a₁₀ Fs β₂ β₃ v₂ v₃ : ℝ)
    (hv2 : 2 * v₂ = (v₂ - β₂) / 2 - c₂₀ * a₀₀)
    (hv3 : 3 * v₃ = (v₃ - β₃) / 2) :
    (((V - b) / (2 * s) + c₁ * (V - b) * s - c₂ * V * s +
      (-c₂ * a₀₀ + a₁₀ * s ^ 3 / Fs) * s) - (2 * v₂ * s + 3 * v₃ * s ^ 2)) -
      (V - (v₂ * s ^ 2 + v₃ * s ^ 3)) / (2 * s) =
    -(b - (β₂ * s ^ 2 + β₃ * s ^ 3)) / (2 * s) + c₁ * (V - b) * s -
      c₂ * V * s - (c₂ - c₂₀) * a₀₀ * s + a₁₀ * s ^ 4 / Fs := by
  field_simp [hs]
  linear_combination -2 * s ^ 2 * hv2 - 2 * s ^ 3 * hv3

private lemma ode_resid_pass2_id {s : ℝ} (hs : s ≠ 0)
    (V b c₁ c₂ c₂₀ c₂''₀ a₀₀ a₁₀ Fs β₂ β₃ β₄ v₂ v₃ v₄ : ℝ)
    (hv2 : 2 * v₂ = (v₂ - β₂) / 2 - c₂₀ * a₀₀)
    (hv3 : 3 * v₃ = (v₃ - β₃) / 2)
    (hv4 : 4 * v₄ = (v₄ - β₄) / 2 - c₂₀ * v₂ - (c₂''₀ / 2) * a₀₀) :
    (((V - b) / (2 * s) + c₁ * (V - b) * s - c₂ * V * s +
      (-c₂ * a₀₀ + a₁₀ * s ^ 3 / Fs) * s) - (2 * v₂ * s + 3 * v₃ * s ^ 2 + 4 * v₄ * s ^ 3)) -
      (V - (v₂ * s ^ 2 + v₃ * s ^ 3 + v₄ * s ^ 4)) / (2 * s) =
    -(b - (β₂ * s ^ 2 + β₃ * s ^ 3 + β₄ * s ^ 4)) / (2 * s) +
      c₁ * (V - b) * s - c₂ * (V - v₂ * s ^ 2) * s -
      (c₂ - c₂₀) * v₂ * s ^ 3 - (c₂ - (c₂₀ + (c₂''₀ / 2) * s ^ 2)) * a₀₀ * s +
      a₁₀ * s ^ 4 / Fs := by
  field_simp [hs]
  linear_combination -2 * s ^ 2 * hv2 - 2 * s ^ 3 * hv3 - 2 * s ^ 4 * hv4

private lemma integrandU_resid_id {s F₀ : ℝ} (hs : s ≠ 0) (hF₀ : F₀ ≠ 0)
    (V b b' c₁ c₂ c₂₀ c₂''₀ a₀₀ a₀'₀ a₁₀ a₁'₀ q Fs β₂ β₃ β₄ v₂ v₃ v₄ : ℝ)
    (hb2 : 2 * β₂ = (β₂ - v₂) / 2 - c₂₀ * a₀₀)
    (hb3 : 3 * β₃ = (β₃ - v₃) / 2 - 2 * a₀'₀ / F₀)
    (hb4 : 4 * β₄ = (β₄ - v₄) / 2 - c₂₀ * β₂ - (c₂''₀ / 2) * a₀₀ + 2 * a₁'₀ / F₀) :
    ((b - V) / (2 * s) + c₁ * (b - V) * s - c₂ * b * s +
      (-c₂ * a₀₀ - (2 * s * q / Fs) * (a₀'₀ - a₁'₀ * s) - a₁₀ * s ^ 3 / Fs) * s) - b' =
    ((b - (β₂ * s ^ 2 + β₃ * s ^ 3 + β₄ * s ^ 4)) -
      (V - (v₂ * s ^ 2 + v₃ * s ^ 3 + v₄ * s ^ 4))) / (2 * s) +
    c₁ * (b - V) * s - c₂ * (b - β₂ * s ^ 2) * s - (c₂ - c₂₀) * β₂ * s ^ 3 -
    (c₂ - (c₂₀ + (c₂''₀ / 2) * s ^ 2)) * a₀₀ * s -
    2 * (q / Fs - 1 / F₀) * a₀'₀ * s ^ 2 + 2 * (q / Fs - 1 / F₀) * a₁'₀ * s ^ 3 -
    a₁₀ * s ^ 4 / Fs - (b' - (2 * β₂ * s + 3 * β₃ * s ^ 2 + 4 * β₄ * s ^ 3)) := by
  have h3 : F₀ * (3 * β₃) = F₀ * ((β₃ - v₃) / 2) - 2 * a₀'₀ := by
    field_simp [hF₀] at hb3; linarith
  have h4 : F₀ * (4 * β₄) =
      F₀ * ((β₄ - v₄) / 2 - c₂₀ * β₂ - (c₂''₀ / 2) * a₀₀) + 2 * a₁'₀ := by
    field_simp [hF₀] at hb4; linarith
  field_simp [hs, hF₀]
  linear_combination -2 * s ^ 2 * F₀ * hb2 - 2 * s ^ 3 * h3 - 2 * s ^ 4 * h4

/-! ### 2. Two-Pass Singular ODE Taylor Bootstrap and Residual Estimate -/

private lemma solV_zero_snd_slice_props (ker : SingularHyperbolicKernel)
    (frc : SingularIntegralForcing ker) :
    ContinuousOn (fun s ↦ solV ker frc (s, 0)) (Icc 0 ker.δ) ∧
    ContinuousOn (fun s ↦ integrandV ker frc (solU ker frc) (solV ker frc) s 0) (Icc 0 ker.δ) ∧
    (∀ s ∈ Icc 0 ker.δ, |solV ker frc (s, 0)| ≤ 3 * frc.M * s ^ 2) := by
  have h0 : (0 : ℝ) ∈ Icc 0 ker.δ := ⟨le_rfl, ker.hδ_pos.le⟩
  refine ⟨(continuousOn_solV ker frc).comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hs ↦ ⟨hs, h0⟩,
    ((continuousOn_integrandV_sol ker frc).comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hs ↦ ⟨hs, h0⟩).congr fun _ _ ↦ rfl,
    fun s hs ↦ (sol_bound ker frc (p := (s, 0)) ⟨hs, h0⟩).2.1⟩

private lemma solV_pass1_taylor_core {ker : SingularHyperbolicKernel}
    {frc : SingularIntegralForcing ker} {F a₀ a₁ : ℝ → ℝ}
    {c₂_d2 Fmin Cc₂ Cb β₂ β₃ β₄ v₂ v₃ : ℝ}
    (hv2 : 2 * v₂ = (v₂ - β₂) / 2 - ker.c₂ 0 * a₀ 0) (hv3 : 3 * v₃ = (v₃ - β₃) / 2)
    (hFmin_pos : 0 < Fmin) (hF_pos : ∀ s ∈ Icc 0 ker.δ, 0 < F s)
    (hFmin_le : ∀ s ∈ Icc 0 ker.δ, Fmin ≤ F s)
    (hE₂ : ∀ s ∈ Icc 0 ker.δ, frc.E₂ (s, 0) = homE₂ F ker.c₂ a₀ a₁ (s, 0))
    (hCc₂ : 0 ≤ Cc₂)
    (hc₂_bd : ∀ s ∈ Icc 0 ker.δ, |ker.c₂ s - (ker.c₂ 0 + (c₂_d2 / 2) * s ^ 2)| ≤ Cc₂ * s ^ 4)
    (hCb : 0 ≤ Cb)
    (hb_bd : ∀ s ∈ Icc 0 ker.δ,
      |frc.b s - (β₂ * s ^ 2 + β₃ * s ^ 3 + β₄ * s ^ 4)| ≤ Cb * s ^ 5) :
    ∃ C1 ≥ 0, ∀ s ∈ Icc 0 ker.δ,
      |solV ker frc (s, 0) - (v₂ * s ^ 2 + v₃ * s ^ 3)| ≤ C1 * s ^ 4 := by
  have h0 : (0 : ℝ) ∈ Icc 0 ker.δ := ⟨le_rfl, ker.hδ_pos.le⟩
  obtain ⟨hV_c, hVt_c, hV_bd⟩ := solV_zero_snd_slice_props ker frc
  set K₂ : ℝ := |c₂_d2| / 2 + Cc₂ * ker.δ ^ 2
  set C3 : ℝ := (|β₄| + Cb * ker.δ) / 2 + (ker.K / 2) * (3 * frc.M + frc.M / 2) +
    ker.K * (3 * frc.M) + K₂ * |a₀ 0| + |a₁ 0| / Fmin * ker.δ
  have hC3 : 0 ≤ C3 := by positivity [ker.hK_pos, frc.hM_pos, ker.hδ_pos]
  let R1 : ℝ → ℝ := fun s ↦ solV ker frc (s, 0) - (v₂ * s ^ 2 + v₃ * s ^ 3)
  let R1' : ℝ → ℝ := fun s ↦
    integrandV ker frc (solU ker frc) (solV ker frc) s 0 - (2 * v₂ * s + 3 * v₃ * s ^ 2)
  have hR1_c : ContinuousOn R1 (Icc 0 ker.δ) :=
    hV_c.fun_sub (((continuousOn_const (c := v₂)).fun_mul (continuous_pow 2).continuousOn).fun_add
      ((continuousOn_const (c := v₃)).fun_mul (continuous_pow 3).continuousOn))
  have hR1'_c : ContinuousOn R1' (Icc 0 ker.δ) :=
    hVt_c.fun_sub (((continuousOn_const (c := 2 * v₂)).fun_mul continuousOn_id).fun_add
      ((continuousOn_const (c := 3 * v₃)).fun_mul (continuous_pow 2).continuousOn))
  have hA1 : 0 ≤ 3 * frc.M * ker.δ + |v₂| * ker.δ + |v₃| * ker.δ ^ 2 := by
    positivity [frc.hM_pos, ker.hδ_pos]
  have hR1_d : ∀ s ∈ Icc 0 ker.δ, HasDerivWithinAt R1 (R1' s) (Icc 0 ker.δ) s := fun s hs ↦ by
    have hp : HasDerivWithinAt (fun u ↦ v₂ * u ^ 2 + v₃ * u ^ 3)
        (2 * v₂ * s + 3 * v₃ * s ^ 2) (Icc 0 ker.δ) s :=
      ((((hasDerivAt_pow 2 s).const_mul v₂).fun_add
        ((hasDerivAt_pow 3 s).const_mul v₃)).hasDerivWithinAt (s := Icc 0 ker.δ)).congr_deriv
        (by ring)
    exact (hasDerivWithinAt_solV_fst ker frc (p := (s, 0)) ⟨hs, h0⟩).fun_sub hp
  have hR1_lin : ∀ s ∈ Icc 0 ker.δ, |R1 s| ≤
      (3 * frc.M * ker.δ + |v₂| * ker.δ + |v₃| * ker.δ ^ 2) * s := fun s hs ↦ by
      have hs2 : s ^ 2 ≤ ker.δ * s := by nlinarith [hs.1, hs.2]
      have hs3 : s ^ 3 ≤ ker.δ ^ 2 * s := by
        nlinarith [sq_le_sq' (by linarith [hs.1, ker.hδ_pos]) hs.2, hs.1]
      have h1 : |solV ker frc (s, 0)| ≤ (3 * frc.M * ker.δ) * s :=
        (hV_bd s hs).trans ((mul_le_mul_of_nonneg_left hs2 (by linarith [frc.hM_pos])).trans_eq
          (by ring))
      have h2 : |v₂ * s ^ 2 + v₃ * s ^ 3| ≤ (|v₂| * ker.δ + |v₃| * ker.δ ^ 2) * s := by
        have ha := abs_add_le (v₂ * s ^ 2) (v₃ * s ^ 3)
        rw [abs_mul, abs_pow, abs_mul, abs_pow, abs_of_nonneg hs.1] at ha
        have hm2 := mul_le_mul_of_nonneg_left hs2 (abs_nonneg v₂)
        have hm3 := mul_le_mul_of_nonneg_left hs3 (abs_nonneg v₃)
        linarith
      dsimp only [R1]; linarith [abs_sub (solV ker frc (s, 0)) (v₂ * s ^ 2 + v₃ * s ^ 3)]
  have hR1_ode : ∀ s ∈ Ioc 0 ker.δ, |R1' s - R1 s / (2 * s)| ≤ C3 * s ^ (2 + 1) := fun s hs ↦ by
      have hspos : 0 < s := hs.1
      have hsI := Ioc_subset_Icc_self hs
      have hinv := one_div_le_one_div_of_le hFmin_pos (hFmin_le s hsI)
      have hid : R1' s - R1 s / (2 * s) =
          -(frc.b s - (β₂ * s ^ 2 + β₃ * s ^ 3)) / (2 * s) +
            ker.c₁ s * (solV ker frc (s, 0) - frc.b s) * s -
            ker.c₂ s * solV ker frc (s, 0) * s -
            (ker.c₂ s - ker.c₂ 0) * a₀ 0 * s + a₁ 0 * s ^ 4 / F s := by
        dsimp only [R1, R1']
        rw [integrandV_def, solU_zero_snd ker frc hsI, hE₂ s hsI, homE₂_def]
        exact ode_resid_pass1_id hspos.ne' _ _ _ _ _ _ _ _ _ _ _ _ hv2 hv3
      rw [hid]
      have hb3 := abs_sub_cubic_of_quintic hsI.1 hsI.2 hCb (hb_bd s hsI)
      have hc₂_q := abs_sub_c₂_quad_of_quartic hsI.1 hsI.2 hCc₂ (hc₂_bd s hsI)
      have t1 : |-(frc.b s - (β₂ * s ^ 2 + β₃ * s ^ 3)) / (2 * s)| ≤
          ((|β₄| + Cb * ker.δ) / 2) * s ^ 3 := by
        rw [neg_div, abs_neg, abs_div, abs_of_pos (mul_pos two_pos hspos)]
        exact (div_le_div_of_nonneg_right hb3 (by positivity)).trans_eq (by field_simp [hspos.ne'])
      have t2 : |ker.c₁ s * (solV ker frc (s, 0) - frc.b s) * s| ≤
          (ker.K / 2) * (3 * frc.M + frc.M / 2) * s ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_pos hspos]
        have hd : |solV ker frc (s, 0) - frc.b s| ≤ (3 * frc.M + frc.M / 2) * s ^ 2 := by
          linarith [abs_sub (solV ker frc (s, 0)) (frc.b s), hV_bd s hsI, frc.b_bound s hsI]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul (ker.c₁_bound s hsI) hd (abs_nonneg _) (by linarith [ker.hK_pos]))
          hspos.le).trans_eq (by ring)
      have t3 : |ker.c₂ s * solV ker frc (s, 0) * s| ≤ ker.K * (3 * frc.M) * s ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_pos hspos]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul (ker.c₂_bound s hsI) (hV_bd s hsI) (abs_nonneg _) ker.hK_pos.le)
          hspos.le).trans_eq (by ring)
      have t4 : |(ker.c₂ s - ker.c₂ 0) * a₀ 0 * s| ≤ K₂ * |a₀ 0| * s ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_pos hspos]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc₂_q (abs_nonneg (a₀ 0))) hspos.le).trans_eq (by ring)
      have t5 : |a₁ 0 * s ^ 4 / F s| ≤ |a₁ 0| / Fmin * ker.δ * s ^ 3 := by
        rw [abs_div, abs_mul, abs_pow, abs_of_pos hspos, abs_of_pos (hF_pos s hsI)]
        calc |a₁ 0| * s ^ 4 / F s = |a₁ 0| * s ^ 4 * (1 / F s) := by ring
          _ ≤ |a₁ 0| * (ker.δ * s ^ 3) * (1 / Fmin) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith [pow_nonneg hspos.le 3, hs.2])
                (abs_nonneg _)) hinv (div_nonneg zero_le_one (hF_pos s hsI).le)
                (by positivity [ker.hδ_pos])
          _ = |a₁ 0| / Fmin * ker.δ * s ^ 3 := by ring
      exact (abs_sum5_pmmmp t1 t2 t3 t4 t5).trans_eq (by dsimp only [C3]; ring)
  have h := singular_ode_bound (n := 2) (A := 3 * frc.M * ker.δ + |v₂| * ker.δ + |v₃| * ker.δ ^ 2)
    ker.hδ_pos hC3 hA1 hR1_c hR1'_c hR1_d hR1_lin hR1_ode
  refine ⟨2 * C3 / 7, by positivity, fun s hs ↦ ?_⟩
  have h7 : (2 * (2 : ℝ) + 3 : ℝ) = 7 := by norm_num
  simpa [R1, h7] using h s hs

private lemma solV_pass2_taylor_core {ker : SingularHyperbolicKernel}
    {frc : SingularIntegralForcing ker} {F a₀ a₁ : ℝ → ℝ}
    {c₂_d2 Fmin Cc₂ Cb β₂ β₃ β₄ v₂ v₃ v₄ C1 : ℝ}
    (hv2b : v₂ = β₂) (hv2 : 2 * v₂ = (v₂ - β₂) / 2 - ker.c₂ 0 * a₀ 0)
    (hv3 : 3 * v₃ = (v₃ - β₃) / 2)
    (hv4 : 4 * v₄ = (v₄ - β₄) / 2 - ker.c₂ 0 * v₂ - (c₂_d2 / 2) * a₀ 0)
    (hFmin_pos : 0 < Fmin) (hF_pos : ∀ s ∈ Icc 0 ker.δ, 0 < F s)
    (hFmin_le : ∀ s ∈ Icc 0 ker.δ, Fmin ≤ F s)
    (hE₂ : ∀ s ∈ Icc 0 ker.δ, frc.E₂ (s, 0) = homE₂ F ker.c₂ a₀ a₁ (s, 0))
    (hCc₂ : 0 ≤ Cc₂)
    (hc₂_bd : ∀ s ∈ Icc 0 ker.δ, |ker.c₂ s - (ker.c₂ 0 + (c₂_d2 / 2) * s ^ 2)| ≤ Cc₂ * s ^ 4)
    (hCb : 0 ≤ Cb)
    (hb_bd : ∀ s ∈ Icc 0 ker.δ,
      |frc.b s - (β₂ * s ^ 2 + β₃ * s ^ 3 + β₄ * s ^ 4)| ≤ Cb * s ^ 5)
    (hC1 : 0 ≤ C1)
    (hPass1 : ∀ s ∈ Icc 0 ker.δ, |solV ker frc (s, 0) - (v₂ * s ^ 2 + v₃ * s ^ 3)| ≤ C1 * s ^ 4) :
    ∃ C_V ≥ 0, ∀ s ∈ Icc 0 ker.δ,
      |solV ker frc (s, 0) - (v₂ * s ^ 2 + v₃ * s ^ 3 + v₄ * s ^ 4)| ≤ C_V * s ^ 5 := by
  have h0 : (0 : ℝ) ∈ Icc 0 ker.δ := ⟨le_rfl, ker.hδ_pos.le⟩
  obtain ⟨hV_c, hVt_c, hV_bd⟩ := solV_zero_snd_slice_props ker frc
  set A_V2 : ℝ := |v₃| + C1 * ker.δ
  have hV2 : ∀ s ∈ Icc 0 ker.δ, |solV ker frc (s, 0) - v₂ * s ^ 2| ≤ A_V2 * s ^ 3 := fun s hs ↦ by
    have ha := abs_add_le (solV ker frc (s, 0) - (v₂ * s ^ 2 + v₃ * s ^ 3)) (v₃ * s ^ 3)
    rw [show solV ker frc (s, 0) - (v₂ * s ^ 2 + v₃ * s ^ 3) + v₃ * s ^ 3 =
      solV ker frc (s, 0) - v₂ * s ^ 2 by ring, abs_mul, abs_pow, abs_of_nonneg hs.1] at ha
    have hs4 : s ^ 4 ≤ ker.δ * s ^ 3 := by nlinarith [pow_nonneg hs.1 3, hs.2]
    have hC1s : C1 * s ^ 4 ≤ C1 * ker.δ * s ^ 3 :=
      (mul_le_mul_of_nonneg_left hs4 hC1).trans_eq (by ring)
    have hp := hPass1 s hs
    dsimp only [A_V2]; linarith
  set K₂ : ℝ := |c₂_d2| / 2 + Cc₂ * ker.δ ^ 2
  set A_b2 : ℝ := |β₃| + |β₄| * ker.δ + Cb * ker.δ ^ 2
  set C4 : ℝ := Cb / 2 + (ker.K / 2) * (A_V2 + A_b2) + ker.K * A_V2 +
    K₂ * |v₂| * ker.δ + Cc₂ * |a₀ 0| * ker.δ + |a₁ 0| / Fmin
  have hC4 : 0 ≤ C4 := by positivity [ker.hK_pos, ker.hδ_pos]
  let R2 : ℝ → ℝ := fun s ↦ solV ker frc (s, 0) - (v₂ * s ^ 2 + v₃ * s ^ 3 + v₄ * s ^ 4)
  let R2' : ℝ → ℝ := fun s ↦
    integrandV ker frc (solU ker frc) (solV ker frc) s 0 -
      (2 * v₂ * s + 3 * v₃ * s ^ 2 + 4 * v₄ * s ^ 3)
  have hR2_c : ContinuousOn R2 (Icc 0 ker.δ) :=
    hV_c.fun_sub ((((continuousOn_const (c := v₂)).fun_mul (continuous_pow 2).continuousOn).fun_add
      ((continuousOn_const (c := v₃)).fun_mul (continuous_pow 3).continuousOn)).fun_add
      ((continuousOn_const (c := v₄)).fun_mul (continuous_pow 4).continuousOn))
  have hR2'_c : ContinuousOn R2' (Icc 0 ker.δ) :=
    hVt_c.fun_sub ((((continuousOn_const (c := 2 * v₂)).fun_mul continuousOn_id).fun_add
      ((continuousOn_const (c := 3 * v₃)).fun_mul (continuous_pow 2).continuousOn)).fun_add
      ((continuousOn_const (c := 4 * v₄)).fun_mul (continuous_pow 3).continuousOn))
  have hA2 : 0 ≤ 3 * frc.M * ker.δ + |v₂| * ker.δ + |v₃| * ker.δ ^ 2 + |v₄| * ker.δ ^ 3 := by
    positivity [frc.hM_pos, ker.hδ_pos]
  have hR2_d : ∀ s ∈ Icc 0 ker.δ, HasDerivWithinAt R2 (R2' s) (Icc 0 ker.δ) s := fun s hs ↦ by
    have hp : HasDerivWithinAt (fun u ↦ v₂ * u ^ 2 + v₃ * u ^ 3 + v₄ * u ^ 4)
        (2 * v₂ * s + 3 * v₃ * s ^ 2 + 4 * v₄ * s ^ 3) (Icc 0 ker.δ) s :=
      (((((hasDerivAt_pow 2 s).const_mul v₂).fun_add
        ((hasDerivAt_pow 3 s).const_mul v₃)).fun_add
        ((hasDerivAt_pow 4 s).const_mul v₄)).hasDerivWithinAt (s := Icc 0 ker.δ)).congr_deriv
        (by ring)
    exact (hasDerivWithinAt_solV_fst ker frc (p := (s, 0)) ⟨hs, h0⟩).fun_sub hp
  have hPass2 := singular_ode_bound (n := 3)
    (A := 3 * frc.M * ker.δ + |v₂| * ker.δ + |v₃| * ker.δ ^ 2 + |v₄| * ker.δ ^ 3)
    ker.hδ_pos hC4 hA2 hR2_c hR2'_c hR2_d
    (fun s hs ↦ by
      have hs2 : s ^ 2 ≤ ker.δ * s := by nlinarith [hs.1, hs.2]
      have hsq : s ^ 2 ≤ ker.δ ^ 2 := sq_le_sq' (by linarith [hs.1, ker.hδ_pos]) hs.2
      have hs3 : s ^ 3 ≤ ker.δ ^ 2 * s := by nlinarith [hs.1]
      have hs4 : s ^ 4 ≤ ker.δ ^ 3 * s := by
        have hcb : s ^ 3 ≤ ker.δ ^ 3 := by nlinarith [hs.1, hs.2]
        nlinarith [hs.1]
      have h1 : |solV ker frc (s, 0)| ≤ (3 * frc.M * ker.δ) * s :=
        (hV_bd s hs).trans ((mul_le_mul_of_nonneg_left hs2 (by linarith [frc.hM_pos])).trans_eq
          (by ring))
      have h2 : |v₂ * s ^ 2 + v₃ * s ^ 3 + v₄ * s ^ 4| ≤
          (|v₂| * ker.δ + |v₃| * ker.δ ^ 2 + |v₄| * ker.δ ^ 3) * s := by
        have ha1 := abs_add_le (v₂ * s ^ 2 + v₃ * s ^ 3) (v₄ * s ^ 4)
        have ha2 := abs_add_le (v₂ * s ^ 2) (v₃ * s ^ 3)
        simp only [abs_mul, abs_pow, abs_of_nonneg hs.1] at ha1 ha2
        have hm2 := mul_le_mul_of_nonneg_left hs2 (abs_nonneg v₂)
        have hm3 := mul_le_mul_of_nonneg_left hs3 (abs_nonneg v₃)
        have hm4 := mul_le_mul_of_nonneg_left hs4 (abs_nonneg v₄)
        linarith
      dsimp only [R2]
      linarith [abs_sub (solV ker frc (s, 0)) (v₂ * s ^ 2 + v₃ * s ^ 3 + v₄ * s ^ 4)])
    (fun s hs ↦ by
      have hspos : 0 < s := hs.1
      have hsI := Ioc_subset_Icc_self hs
      have hinv := one_div_le_one_div_of_le hFmin_pos (hFmin_le s hsI)
      have hid : R2' s - R2 s / (2 * s) =
          -(frc.b s - (β₂ * s ^ 2 + β₃ * s ^ 3 + β₄ * s ^ 4)) / (2 * s) +
            ker.c₁ s * (solV ker frc (s, 0) - frc.b s) * s -
            ker.c₂ s * (solV ker frc (s, 0) - v₂ * s ^ 2) * s -
            (ker.c₂ s - ker.c₂ 0) * v₂ * s ^ 3 -
            (ker.c₂ s - (ker.c₂ 0 + (c₂_d2 / 2) * s ^ 2)) * a₀ 0 * s +
            a₁ 0 * s ^ 4 / F s := by
        dsimp only [R2, R2']
        rw [integrandV_def, solU_zero_snd ker frc hsI, hE₂ s hsI, homE₂_def]
        exact ode_resid_pass2_id hspos.ne' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv2 hv3 hv4
      rw [hid]
      have hb2_q := abs_sub_quad_of_quintic hsI.1 hsI.2 hCb (hb_bd s hsI)
      have hc₂_q := abs_sub_c₂_quad_of_quartic hsI.1 hsI.2 hCc₂ (hc₂_bd s hsI)
      have t1 : |-(frc.b s - (β₂ * s ^ 2 + β₃ * s ^ 3 + β₄ * s ^ 4)) / (2 * s)| ≤
          (Cb / 2) * s ^ 4 := by
        rw [neg_div, abs_neg, abs_div, abs_of_pos (mul_pos two_pos hspos)]
        exact (div_le_div_of_nonneg_right (hb_bd s hsI) (by positivity)).trans_eq
          (by field_simp [hspos.ne'])
      have hdiff3 : |solV ker frc (s, 0) - frc.b s| ≤ (A_V2 + A_b2) * s ^ 3 := by
        rw [show solV ker frc (s, 0) - frc.b s =
          (solV ker frc (s, 0) - v₂ * s ^ 2) - (frc.b s - β₂ * s ^ 2) by rw [hv2b]; ring]
        have hV2s := hV2 s hsI
        dsimp only [A_b2]
        linarith [abs_sub (solV ker frc (s, 0) - v₂ * s ^ 2) (frc.b s - β₂ * s ^ 2)]
      have t2 : |ker.c₁ s * (solV ker frc (s, 0) - frc.b s) * s| ≤
          (ker.K / 2) * (A_V2 + A_b2) * s ^ 4 := by
        rw [abs_mul, abs_mul, abs_of_pos hspos]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul (ker.c₁_bound s hsI) hdiff3 (abs_nonneg _) (by linarith [ker.hK_pos]))
          hspos.le).trans_eq (by ring)
      have t3 : |ker.c₂ s * (solV ker frc (s, 0) - v₂ * s ^ 2) * s| ≤ ker.K * A_V2 * s ^ 4 := by
        rw [abs_mul, abs_mul, abs_of_pos hspos]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul (ker.c₂_bound s hsI) (hV2 s hsI) (abs_nonneg _) ker.hK_pos.le)
          hspos.le).trans_eq (by ring)
      have hs5 : s ^ 5 ≤ ker.δ * s ^ 4 :=
        calc s ^ 5 = s * s ^ 4 := by ring
          _ ≤ ker.δ * s ^ 4 := mul_le_mul_of_nonneg_right hs.2 (pow_nonneg hspos.le 4)
      have t4 : |(ker.c₂ s - ker.c₂ 0) * v₂ * s ^ 3| ≤ K₂ * |v₂| * ker.δ * s ^ 4 := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_pos hspos]
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc₂_q (abs_nonneg v₂)) (pow_nonneg hspos.le 3)
        have hnn : 0 ≤ K₂ * |v₂| := by positivity [ker.hδ_pos]
        calc |ker.c₂ s - ker.c₂ 0| * |v₂| * s ^ 3 ≤ K₂ * s ^ 2 * |v₂| * s ^ 3 := hm
          _ = K₂ * |v₂| * s ^ 5 := by ring
          _ ≤ K₂ * |v₂| * (ker.δ * s ^ 4) := mul_le_mul_of_nonneg_left hs5 hnn
          _ = K₂ * |v₂| * ker.δ * s ^ 4 := by ring
      have t5 : |(ker.c₂ s - (ker.c₂ 0 + (c₂_d2 / 2) * s ^ 2)) * a₀ 0 * s| ≤
          Cc₂ * |a₀ 0| * ker.δ * s ^ 4 := by
        rw [abs_mul, abs_mul, abs_of_pos hspos]
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hc₂_bd s hsI) (abs_nonneg (a₀ 0))) hspos.le
        have hnn : 0 ≤ Cc₂ * |a₀ 0| := by positivity
        calc |ker.c₂ s - (ker.c₂ 0 + c₂_d2 / 2 * s ^ 2)| * |a₀ 0| * s
            ≤ Cc₂ * s ^ 4 * |a₀ 0| * s := hm
          _ = Cc₂ * |a₀ 0| * s ^ 5 := by ring
          _ ≤ Cc₂ * |a₀ 0| * (ker.δ * s ^ 4) := mul_le_mul_of_nonneg_left hs5 hnn
          _ = Cc₂ * |a₀ 0| * ker.δ * s ^ 4 := by ring
      have t6 : |a₁ 0 * s ^ 4 / F s| ≤ |a₁ 0| / Fmin * s ^ 4 := by
        rw [abs_div, abs_mul, abs_pow, abs_of_pos hspos, abs_of_pos (hF_pos s hsI)]
        calc |a₁ 0| * s ^ 4 / F s = |a₁ 0| * s ^ 4 * (1 / F s) := by ring
          _ ≤ |a₁ 0| * s ^ 4 * (1 / Fmin) := mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = |a₁ 0| / Fmin * s ^ 4 := by ring
      exact (abs_sum6_pmmmmp t1 t2 t3 t4 t5 t6).trans_eq (by dsimp only [C4]; ring))
  refine ⟨2 * C4 / 9, by positivity, fun s hs ↦ ?_⟩
  have h9 : (2 * (3 : ℝ) + 3 : ℝ) = 9 := by norm_num
  simpa [R2, h9] using hPass2 s hs

/-- Two-pass singular ODE Taylor bootstrap for `solV ker frc (s, 0)` up to `O(s⁵)` under the
fourth-order corner compatibility expansion of `b₁`. -/
theorem solV_zero_snd_taylor {ker : SingularHyperbolicKernel} {frc : SingularIntegralForcing ker}
    {F a₀ a₁ : ℝ → ℝ} {c₂_d2 : ℝ}
    (hF_cont : ContinuousOn F (Icc 0 ker.δ)) (hF_pos : ∀ s ∈ Icc 0 ker.δ, 0 < F s)
    (hE₂ : ∀ s ∈ Icc 0 ker.δ, frc.E₂ (s, 0) = homE₂ F ker.c₂ a₀ a₁ (s, 0))
    (hc₂ : ∃ C ≥ 0, ∀ s ∈ Icc 0 ker.δ,
      |ker.c₂ s - (ker.c₂ 0 + (c₂_d2 / 2) * s ^ 2)| ≤ C * s ^ 4)
    (hb : ∃ C ≥ 0, ∀ s ∈ Icc 0 ker.δ,
      |frc.b s - (cornerBeta2 (ker.c₂ 0) (a₀ 0) * s ^ 2 +
        cornerBeta3 (F 0) (deriv a₀ 0) * s ^ 3 +
        cornerBeta4 (F 0) (ker.c₂ 0) c₂_d2 (a₀ 0) (deriv a₁ 0) * s ^ 4)| ≤ C * s ^ 5) :
    ∃ C_V ≥ 0, ∀ s ∈ Icc 0 ker.δ,
      |solV ker frc (s, 0) - (cornerV2 (ker.c₂ 0) (a₀ 0) * s ^ 2 +
        cornerV3 (F 0) (deriv a₀ 0) * s ^ 3 +
        cornerV4 (F 0) (ker.c₂ 0) c₂_d2 (a₀ 0) (deriv a₁ 0) * s ^ 4)| ≤ C_V * s ^ 5 := by
  obtain ⟨Cb, hCb, hb_bd⟩ := hb; obtain ⟨Cc₂, hCc₂, hc₂_bd⟩ := hc₂
  have h0 : (0 : ℝ) ∈ Icc 0 ker.δ := ⟨le_rfl, ker.hδ_pos.le⟩
  obtain ⟨tmin, htmin, hFmin_le⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0⟩ hF_cont
  have hFmin_pos : 0 < F tmin := hF_pos tmin htmin
  obtain ⟨C1, hC1, hPass1⟩ := solV_pass1_taylor_core (corner_alg_v2 _ _) (corner_alg_v3 _ _)
    hFmin_pos hF_pos (fun s hs ↦ hFmin_le hs) hE₂ hCc₂ hc₂_bd hCb hb_bd
  exact solV_pass2_taylor_core (cornerV2_def _ _) (corner_alg_v2 _ _) (corner_alg_v3 _ _)
    (corner_alg_v4 _ _ _ _ _) hFmin_pos hF_pos (fun s hs ↦ hFmin_le hs) hE₂ hCc₂ hc₂_bd hCb hb_bd
    hC1 hPass1

/-- Fourth-order vanishing of the characteristic boundary residual
`integrandU ker frc (solU ker frc) (solV ker frc) s 0 - b₁' s = O(s⁴)`. -/
theorem integrandU_sub_b'_O_s4 {ker : SingularHyperbolicKernel} {frc : SingularIntegralForcing ker}
    {F a₀ a₁ b₁' : ℝ → ℝ} {c₂_d2 : ℝ} (hδ_half : ker.δ ≤ 1 / 2)
    (hF_cont : ContinuousOn F (Icc 0 ker.δ)) (hF_pos : ∀ s ∈ Icc 0 ker.δ, 0 < F s)
    (hinvF : ∃ C ≥ 0, ∀ s ∈ Icc 0 ker.δ, |1 / F s - 1 / F 0| ≤ C * s ^ 2)
    (hE₁ : ∀ s ∈ Icc 0 ker.δ, frc.E₁ (s, 0) = homE₁ F ker.c₂ a₀ a₁ (s, 0))
    (hE₂ : ∀ s ∈ Icc 0 ker.δ, frc.E₂ (s, 0) = homE₂ F ker.c₂ a₀ a₁ (s, 0))
    (hc₂ : ∃ C ≥ 0, ∀ s ∈ Icc 0 ker.δ,
      |ker.c₂ s - (ker.c₂ 0 + (c₂_d2 / 2) * s ^ 2)| ≤ C * s ^ 4)
    (hb : ∃ C ≥ 0, ∀ s ∈ Icc 0 ker.δ,
      |frc.b s - (cornerBeta2 (ker.c₂ 0) (a₀ 0) * s ^ 2 +
        cornerBeta3 (F 0) (deriv a₀ 0) * s ^ 3 +
        cornerBeta4 (F 0) (ker.c₂ 0) c₂_d2 (a₀ 0) (deriv a₁ 0) * s ^ 4)| ≤ C * s ^ 5)
    (hb' : ∃ C ≥ 0, ∀ s ∈ Icc 0 ker.δ,
      |b₁' s - (2 * cornerBeta2 (ker.c₂ 0) (a₀ 0) * s +
        3 * cornerBeta3 (F 0) (deriv a₀ 0) * s ^ 2 +
        4 * cornerBeta4 (F 0) (ker.c₂ 0) c₂_d2 (a₀ 0) (deriv a₁ 0) * s ^ 3)| ≤ C * s ^ 4) :
    ∃ C_res ≥ 0, ∀ s ∈ Icc 0 ker.δ,
      |integrandU ker frc (solU ker frc) (solV ker frc) s 0 - b₁' s| ≤ C_res * s ^ 4 := by
  obtain ⟨CF, hCF, hinvF_bd⟩ := hinvF; obtain ⟨Cc₂, hCc₂, hc₂_bd⟩ := hc₂
  obtain ⟨Cb, hCb, hb_bd⟩ := hb; obtain ⟨Cb', hCb', hb'_bd⟩ := hb'
  obtain ⟨CV, hCV, hV_bd⟩ := solV_zero_snd_taylor hF_cont hF_pos hE₂ ⟨Cc₂, hCc₂, hc₂_bd⟩
    ⟨Cb, hCb, hb_bd⟩
  have h0 : (0 : ℝ) ∈ Icc 0 ker.δ := ⟨le_rfl, ker.hδ_pos.le⟩
  obtain ⟨tmin, htmin, hFmin_le⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0⟩ hF_cont
  have hFmin_pos : 0 < F tmin := hF_pos tmin htmin
  let β₂ := cornerBeta2 (ker.c₂ 0) (a₀ 0)
  let β₃ := cornerBeta3 (F 0) (deriv a₀ 0)
  let β₄ := cornerBeta4 (F 0) (ker.c₂ 0) c₂_d2 (a₀ 0) (deriv a₁ 0)
  let v₂ := cornerV2 (ker.c₂ 0) (a₀ 0)
  let v₃ := cornerV3 (F 0) (deriv a₀ 0)
  let v₄ := cornerV4 (F 0) (ker.c₂ 0) c₂_d2 (a₀ 0) (deriv a₁ 0)
  let K₂ : ℝ := |c₂_d2| / 2 + Cc₂ * ker.δ ^ 2
  let KqF : ℝ := 1 / F tmin + CF
  let Ab2 : ℝ := |β₃| + |β₄| * ker.δ + Cb * ker.δ ^ 2
  let AV2 : ℝ := |v₃| + |v₄| * ker.δ + CV * ker.δ ^ 2
  let Cres : ℝ := (Cb + CV) / 2 + (ker.K / 2) * (Ab2 + AV2) + ker.K * Ab2 +
    K₂ * |β₂| * ker.δ + Cc₂ * |a₀ 0| * ker.δ + 2 * KqF * |deriv a₀ 0| +
    2 * KqF * |deriv a₁ 0| * ker.δ + |a₁ 0| / F tmin + Cb'
  refine ⟨Cres, by positivity [ker.hK_pos, ker.hδ_pos], fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.1 with rfl | hspos
  · have hb'0 := hb'_bd 0 h0
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      zero_pow (by norm_num : 4 ≠ 0), add_zero, sub_zero, abs_nonpos_iff] at hb'0
    rw [integrandU_def]; simp [hb'0]
  · have hinv := one_div_le_one_div_of_le hFmin_pos (hFmin_le hs)
    have hqF : |Real.sqrt (1 - s ^ 2) / F s - 1 / F 0| ≤ KqF * s ^ 2 := by
      have h1mt : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2, hδ_half]
      have hsq_le : Real.sqrt (1 - s ^ 2) ≤ 1 :=
        (Real.sqrt_le_sqrt (by nlinarith : 1 - s ^ 2 ≤ 1)).trans_eq Real.sqrt_one
      have hsq_ge : 1 - s ^ 2 ≤ Real.sqrt (1 - s ^ 2) :=
        calc 1 - s ^ 2 = Real.sqrt ((1 - s ^ 2) ^ 2) := (Real.sqrt_sq h1mt).symm
          _ ≤ Real.sqrt (1 - s ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      have ht1 : |(Real.sqrt (1 - s ^ 2) - 1) / F s| ≤ (1 / F tmin) * s ^ 2 := by
        rw [abs_div, abs_of_pos (hF_pos s hs), abs_of_nonpos (by linarith)]
        calc -(Real.sqrt (1 - s ^ 2) - 1) / F s = (1 - Real.sqrt (1 - s ^ 2)) * (1 / F s) := by ring
          _ ≤ s ^ 2 * (1 / F tmin) :=
              mul_le_mul (by linarith) hinv (div_nonneg zero_le_one (hF_pos s hs).le) (sq_nonneg s)
          _ = (1 / F tmin) * s ^ 2 := by ring
      have ha := abs_add_le ((Real.sqrt (1 - s ^ 2) - 1) / F s) (1 / F s - 1 / F 0)
      rw [show (Real.sqrt (1 - s ^ 2) - 1) / F s + (1 / F s - 1 / F 0) =
        Real.sqrt (1 - s ^ 2) / F s - 1 / F 0 by ring] at ha
      dsimp only [KqF]; linarith [hinvF_bd s hs]
    have hc₂_q : |ker.c₂ s - ker.c₂ 0| ≤ K₂ * s ^ 2 :=
      abs_sub_c₂_quad_of_quartic hs.1 hs.2 hCc₂ (hc₂_bd s hs)
    have hb_q : |frc.b s - β₂ * s ^ 2| ≤ Ab2 * s ^ 3 :=
      abs_sub_quad_of_quintic hs.1 hs.2 hCb (hb_bd s hs)
    have hV_q : |solV ker frc (s, 0) - v₂ * s ^ 2| ≤ AV2 * s ^ 3 :=
      abs_sub_quad_of_quintic hs.1 hs.2 hCV (hV_bd s hs)
    have hid : integrandU ker frc (solU ker frc) (solV ker frc) s 0 - b₁' s =
        ((frc.b s - (β₂ * s ^ 2 + β₃ * s ^ 3 + β₄ * s ^ 4)) -
          (solV ker frc (s, 0) - (v₂ * s ^ 2 + v₃ * s ^ 3 + v₄ * s ^ 4))) / (2 * s) +
        ker.c₁ s * (frc.b s - solV ker frc (s, 0)) * s -
        ker.c₂ s * (frc.b s - β₂ * s ^ 2) * s -
        (ker.c₂ s - ker.c₂ 0) * β₂ * s ^ 3 -
        (ker.c₂ s - (ker.c₂ 0 + (c₂_d2 / 2) * s ^ 2)) * a₀ 0 * s -
        2 * (Real.sqrt (1 - s ^ 2) / F s - 1 / F 0) * deriv a₀ 0 * s ^ 2 +
        2 * (Real.sqrt (1 - s ^ 2) / F s - 1 / F 0) * deriv a₁ 0 * s ^ 3 -
        a₁ 0 * s ^ 4 / F s -
        (b₁' s - (2 * β₂ * s + 3 * β₃ * s ^ 2 + 4 * β₄ * s ^ 3)) := by
      rw [integrandU_def, solU_zero_snd ker frc hs, hE₁ s hs, homE₁_def]
      have hF0 := (hF_pos 0 h0).ne'
      exact integrandU_resid_id hspos.ne' hF0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (corner_alg_b2 _ _) (corner_alg_b3 hF0 _) (corner_alg_b4 hF0 _ _ _ _)
    rw [hid]
    have hs5 : s ^ 5 ≤ ker.δ * s ^ 4 := by nlinarith [pow_nonneg hs.1 4, hs.2]
    have t1 : |((frc.b s - (β₂ * s ^ 2 + β₃ * s ^ 3 + β₄ * s ^ 4)) -
        (solV ker frc (s, 0) - (v₂ * s ^ 2 + v₃ * s ^ 3 + v₄ * s ^ 4))) / (2 * s)| ≤
        ((Cb + CV) / 2) * s ^ 4 := by
      rw [abs_div, abs_of_pos (mul_pos two_pos hspos)]
      exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hb_bd s hs)
        (hV_bd s hs))) (by positivity)).trans_eq (by field_simp [hspos.ne'])
    have t2 : |ker.c₁ s * (frc.b s - solV ker frc (s, 0)) * s| ≤
        (ker.K / 2) * (Ab2 + AV2) * s ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_pos hspos]
      have hd : |frc.b s - solV ker frc (s, 0)| ≤ (Ab2 + AV2) * s ^ 3 := by
        have hv2b : v₂ = β₂ := cornerV2_def (ker.c₂ 0) (a₀ 0)
        rw [show frc.b s - solV ker frc (s, 0) =
          (frc.b s - β₂ * s ^ 2) - (solV ker frc (s, 0) - v₂ * s ^ 2) by rw [hv2b]; ring]
        linarith [abs_sub (frc.b s - β₂ * s ^ 2) (solV ker frc (s, 0) - v₂ * s ^ 2)]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul (ker.c₁_bound s hs) hd (abs_nonneg _) (by linarith [ker.hK_pos])) hs.1).trans_eq
        (by ring)
    have t3 : |ker.c₂ s * (frc.b s - β₂ * s ^ 2) * s| ≤ ker.K * Ab2 * s ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_pos hspos]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul (ker.c₂_bound s hs) hb_q (abs_nonneg _) ker.hK_pos.le) hs.1).trans_eq (by ring)
    have t4 : |(ker.c₂ s - ker.c₂ 0) * β₂ * s ^ 3| ≤ K₂ * |β₂| * ker.δ * s ^ 4 := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos hspos]
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc₂_q (abs_nonneg β₂)) (pow_nonneg hs.1 3)
      have hnn : 0 ≤ K₂ * |β₂| := by positivity [ker.hδ_pos]
      calc |ker.c₂ s - ker.c₂ 0| * |β₂| * s ^ 3 ≤ K₂ * s ^ 2 * |β₂| * s ^ 3 := hm
        _ = K₂ * |β₂| * s ^ 5 := by ring
        _ ≤ K₂ * |β₂| * (ker.δ * s ^ 4) := mul_le_mul_of_nonneg_left hs5 hnn
        _ = K₂ * |β₂| * ker.δ * s ^ 4 := by ring
    have t5 : |(ker.c₂ s - (ker.c₂ 0 + (c₂_d2 / 2) * s ^ 2)) * a₀ 0 * s| ≤
        Cc₂ * |a₀ 0| * ker.δ * s ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_pos hspos]
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hc₂_bd s hs) (abs_nonneg (a₀ 0))) hs.1
      have hnn : 0 ≤ Cc₂ * |a₀ 0| := by positivity
      calc |ker.c₂ s - (ker.c₂ 0 + c₂_d2 / 2 * s ^ 2)| * |a₀ 0| * s
          ≤ Cc₂ * s ^ 4 * |a₀ 0| * s := hm
        _ = Cc₂ * |a₀ 0| * s ^ 5 := by ring
        _ ≤ Cc₂ * |a₀ 0| * (ker.δ * s ^ 4) := mul_le_mul_of_nonneg_left hs5 hnn
        _ = Cc₂ * |a₀ 0| * ker.δ * s ^ 4 := by ring
    have t6 : |2 * (Real.sqrt (1 - s ^ 2) / F s - 1 / F 0) * deriv a₀ 0 * s ^ 2| ≤
        2 * KqF * |deriv a₀ 0| * s ^ 4 := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg s)]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqF two_pos.le)
          (abs_nonneg (deriv a₀ 0))) (sq_nonneg s)).trans_eq (by ring)
    have t7 : |2 * (Real.sqrt (1 - s ^ 2) / F s - 1 / F 0) * deriv a₁ 0 * s ^ 3| ≤
        2 * KqF * |deriv a₁ 0| * ker.δ * s ^ 4 := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_pow, abs_of_pos hspos]
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqF two_pos.le)
          (abs_nonneg (deriv a₁ 0))) (pow_nonneg hs.1 3)
      have hnn : 0 ≤ 2 * KqF * |deriv a₁ 0| := by positivity
      calc 2 * |Real.sqrt (1 - s ^ 2) / F s - 1 / F 0| * |deriv a₁ 0| * s ^ 3
          ≤ 2 * (KqF * s ^ 2) * |deriv a₁ 0| * s ^ 3 := hm
        _ = 2 * KqF * |deriv a₁ 0| * s ^ 5 := by ring
        _ ≤ 2 * KqF * |deriv a₁ 0| * (ker.δ * s ^ 4) := mul_le_mul_of_nonneg_left hs5 hnn
        _ = 2 * KqF * |deriv a₁ 0| * ker.δ * s ^ 4 := by ring
    have t8 : |a₁ 0 * s ^ 4 / F s| ≤ |a₁ 0| / F tmin * s ^ 4 := by
      rw [abs_div, abs_mul, abs_pow, abs_of_pos hspos, abs_of_pos (hF_pos s hs)]
      calc |a₁ 0| * s ^ 4 / F s = |a₁ 0| * s ^ 4 * (1 / F s) := by ring
        _ ≤ |a₁ 0| * s ^ 4 * (1 / F tmin) := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = |a₁ 0| / F tmin * s ^ 4 := by ring
    have t9 := hb'_bd s hs
    exact (abs_sum9_pmmmmpmmm t1 t2 t3 t4 t5 t6 t7 t8 t9).trans_eq (by dsimp only [Cres]; ring)

/-! ### 3. Forcing Bounds and Classical `C¹` Existence Under Corner Compatibility -/

private lemma homE_bounds_of_contDiffOn_one (d : HomogenizedCornerBVP) {K : ℝ}
    (hK : 1 ≤ K) (hinvF : ∀ s ∈ Icc 0 d.δ₀, 1 / d.F s ≤ K)
    (hc₂ : ∀ s ∈ Icc 0 d.δ₀, |d.c₂ s| ≤ K) {u₀ u₁ : ℝ → ℝ}
    (hu₀ : ContDiffOn ℝ 1 u₀ d.Uχ) (hu₁ : ContDiffOn ℝ 1 u₁ d.Uχ) :
    ContinuousOn (homE₁ d.F d.c₂ u₀ u₁) (Icc 0 d.δ₀ ×ˢ Icc 0 d.δ₀) ∧
    ContinuousOn (homE₂ d.F d.c₂ u₀ u₁) (Icc 0 d.δ₀ ×ˢ Icc 0 d.δ₀) ∧
    ∃ (ME Cdiff : ℝ), 1 ≤ ME ∧ 0 ≤ Cdiff ∧
      (∀ p ∈ Icc 0 d.δ₀ ×ˢ Icc 0 d.δ₀,
        |homE₁ d.F d.c₂ u₀ u₁ p| ≤ ME ∧ |homE₂ d.F d.c₂ u₀ u₁ p| ≤ ME) ∧
      ∀ (ker : SingularHyperbolicKernel), ker.δ ≤ d.δ₀ → ker.K = K →
        ∀ τ ∈ Icc 0 ker.δ, ∀ ζ ∈ Icc 0 ker.δ, ∀ s ∈ Icc (ker.tauOne τ ζ) τ,
          |homE₁ d.F d.c₂ u₀ u₁ (s, ker.charPlus s τ ζ) - homE₂ d.F d.c₂ u₀ u₁ (s, ζ)| ≤
            Cdiff * τ := by
  have hu₀_c : ContinuousOn u₀ (Icc 0 d.δ₀) := hu₀.continuousOn.mono d.hUχ_sub
  have hu₁_c : ContinuousOn u₁ (Icc 0 d.δ₀) := hu₁.continuousOn.mono d.hUχ_sub
  have hu₀'_c : ContinuousOn (deriv u₀) (Icc 0 d.δ₀) :=
    (hu₀.deriv_of_isOpen d.hUχ_open (m := 0) (by norm_num)).continuousOn.mono d.hUχ_sub
  have hu₁'_c : ContinuousOn (deriv u₁) (Icc 0 d.δ₀) :=
    (hu₁.deriv_of_isOpen d.hUχ_open (m := 0) (by norm_num)).continuousOn.mono d.hUχ_sub
  set S := Icc 0 d.δ₀ ×ˢ Icc 0 d.δ₀
  have hF_S : ContinuousOn (fun p : ℝ × ℝ ↦ d.F p.1) S :=
    d.F_cont.comp continuous_fst.continuousOn fun _ (hp : _ ∈ S) ↦ hp.1
  have hc₂_S : ContinuousOn (fun p : ℝ × ℝ ↦ d.c₂ p.1) S :=
    d.c₂_cont.comp continuous_fst.continuousOn fun _ (hp : _ ∈ S) ↦ hp.1
  have hu₀_S : ContinuousOn (fun p : ℝ × ℝ ↦ u₀ p.2) S :=
    hu₀_c.comp continuous_snd.continuousOn fun _ (hp : _ ∈ S) ↦ hp.2
  have hu₁_S : ContinuousOn (fun p : ℝ × ℝ ↦ u₁ p.2) S :=
    hu₁_c.comp continuous_snd.continuousOn fun _ (hp : _ ∈ S) ↦ hp.2
  have hu₀'_S : ContinuousOn (fun p : ℝ × ℝ ↦ deriv u₀ p.2) S :=
    hu₀'_c.comp continuous_snd.continuousOn fun _ (hp : _ ∈ S) ↦ hp.2
  have hu₁'_S : ContinuousOn (fun p : ℝ × ℝ ↦ deriv u₁ p.2) S :=
    hu₁'_c.comp continuous_snd.continuousOn fun _ (hp : _ ∈ S) ↦ hp.2
  have hterm3 : ContinuousOn (fun p : ℝ × ℝ ↦ u₁ p.2 * p.1 ^ 3 / d.F p.1) S :=
    (hu₁_S.mul (continuous_fst.pow 3).continuousOn).div hF_S fun p hp ↦ (d.F_pos p.1 hp.1).ne'
  have hE₁_c : ContinuousOn (homE₁ d.F d.c₂ u₀ u₁) S := by
    have hsqrt : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt (1 - p.1 ^ 2)) S :=
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).continuousOn
    have hcoef : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * p.1 * Real.sqrt (1 - p.1 ^ 2) / d.F p.1) S :=
      ((continuousOn_const.mul continuous_fst.continuousOn).mul hsqrt).div hF_S
        fun p hp ↦ (d.F_pos p.1 hp.1).ne'
    exact (((hc₂_S.neg.mul hu₀_S).sub
      (hcoef.mul (hu₀'_S.sub (hu₁'_S.mul continuous_fst.continuousOn)))).sub hterm3).congr
      fun p _ ↦ homE₁_def d.F d.c₂ u₀ u₁ p
  have hE₂_c : ContinuousOn (homE₂ d.F d.c₂ u₀ u₁) S :=
    ((hc₂_S.neg.mul hu₀_S).add hterm3).congr fun p _ ↦ homE₂_def d.F d.c₂ u₀ u₁ p
  obtain ⟨b₀, hb₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu₀_c
  obtain ⟨b₀', hb₀'⟩ := isCompact_Icc.exists_bound_of_continuousOn hu₀'_c
  obtain ⟨b₁, hb₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hu₁_c
  obtain ⟨b₁', hb₁'⟩ := isCompact_Icc.exists_bound_of_continuousOn hu₁'_c
  set B₀ := max b₀ 0; set B₀' := max b₀' 0; set B₁ := max b₁ 0; set B₁' := max b₁' 0
  have hB₀ : ∀ χ ∈ Icc 0 d.δ₀, |u₀ χ| ≤ B₀ := fun χ hχ ↦ (hb₀ χ hχ).trans (le_max_left _ _)
  have hB₀' : ∀ χ ∈ Icc 0 d.δ₀, |deriv u₀ χ| ≤ B₀' := fun χ hχ ↦ (hb₀' χ hχ).trans (le_max_left _ _)
  have hB₁ : ∀ χ ∈ Icc 0 d.δ₀, |u₁ χ| ≤ B₁ := fun χ hχ ↦ (hb₁ χ hχ).trans (le_max_left _ _)
  have hB₁' : ∀ χ ∈ Icc 0 d.δ₀, |deriv u₁ χ| ≤ B₁' := fun χ hχ ↦ (hb₁' χ hχ).trans (le_max_left _ _)
  have hlip : ∀ x ∈ Icc 0 d.δ₀, ∀ y ∈ Icc 0 d.δ₀, |u₀ x - u₀ y| ≤ B₀' * |x - y| :=
    fun x hx y hy ↦ by
      have hm := (convex_Icc 0 d.δ₀).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := u₀) (f' := deriv u₀) (C := B₀')
        (fun z hz ↦ (((hu₀.contDiffAt (d.hUχ_open.mem_nhds (d.hUχ_sub hz))).differentiableAt
          (by norm_num)).hasDerivAt).hasDerivWithinAt)
        (fun z hz ↦ by simpa [Real.norm_eq_abs] using hB₀' z hz) hy hx
      simpa [Real.norm_eq_abs] using hm
  set ME := max 1 (K * B₀ + 2 * K * (B₀' + B₁') + K * B₁)
  set Cdiff := K ^ 2 * B₀' + 2 * K * (B₀' + B₁') + 2 * K * B₁
  refine ⟨hE₁_c, hE₂_c, ME, Cdiff, le_max_left _ _,
    by positivity [le_max_right b₀' 0, le_max_right b₁' 0, le_max_right b₁ 0], ?_, ?_⟩
  · rintro ⟨s, χ⟩ ⟨hs, hχ⟩
    have hs1 : s ≤ 1 := hs.2.trans (d.hδ₀_half.trans (by norm_num))
    have hsq : Real.sqrt (1 - s ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt (by nlinarith : 1 - s ^ 2 ≤ 1)).trans_eq Real.sqrt_one
    have ht1 : |-d.c₂ s * u₀ χ| ≤ K * B₀ := by
      rw [abs_mul, abs_neg]; exact mul_le_mul (hc₂ s hs) (hB₀ χ hχ) (abs_nonneg _) (by linarith)
    have ht2 : |(2 * s * Real.sqrt (1 - s ^ 2) / d.F s) * (deriv u₀ χ - deriv u₁ χ * s)| ≤
        2 * K * (B₀' + B₁') := by
      rw [abs_mul, abs_div, abs_mul, abs_mul, abs_two, abs_of_nonneg hs.1,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (d.F_pos s hs)]
      have hfac : 2 * s * Real.sqrt (1 - s ^ 2) / d.F s ≤ 2 * K := by
        calc 2 * s * Real.sqrt (1 - s ^ 2) / d.F s
            = (2 * s * Real.sqrt (1 - s ^ 2)) * (1 / d.F s) := by ring
          _ ≤ 2 * K := mul_le_mul (by nlinarith [hs.1, Real.sqrt_nonneg (1 - s ^ 2)])
              (hinvF s hs) (by positivity [d.F_pos s hs]) (by norm_num)
      have hsub : |deriv u₀ χ - deriv u₁ χ * s| ≤ B₀' + B₁' := by
        have h := abs_sub (deriv u₀ χ) (deriv u₁ χ * s); rw [abs_mul, abs_of_nonneg hs.1] at h
        have h1 := hB₀' χ hχ; have h2 := hB₁' χ hχ
        have h3 : |deriv u₁ χ| * s ≤ B₁' := by nlinarith [le_max_right b₁' 0, hs.1]
        linarith
      exact mul_le_mul hfac hsub (abs_nonneg _) (by linarith)
    have ht3 : |u₁ χ * s ^ 3 / d.F s| ≤ K * B₁ := by
      rw [abs_div, abs_mul, abs_pow, abs_of_nonneg hs.1, abs_of_pos (d.F_pos s hs)]
      have hs3 : s ^ 3 ≤ 1 := by nlinarith [hs.1, sq_nonneg s]
      calc |u₁ χ| * s ^ 3 / d.F s = |u₁ χ| * s ^ 3 * (1 / d.F s) := by ring
        _ ≤ B₁ * 1 * K := mul_le_mul (mul_le_mul (hB₁ χ hχ) hs3 (pow_nonneg hs.1 3)
            (le_max_right _ _)) (hinvF s hs) (by positivity [d.F_pos s hs])
            (by positivity [le_max_right b₁ 0])
        _ = K * B₁ := by ring
    refine ⟨?_, ?_⟩
    · rw [homE₁_def]
      have a1 := abs_sub (-d.c₂ s * u₀ χ - (2 * s * Real.sqrt (1 - s ^ 2) / d.F s) *
        (deriv u₀ χ - deriv u₁ χ * s)) (u₁ χ * s ^ 3 / d.F s)
      have a2 := abs_sub (-d.c₂ s * u₀ χ) ((2 * s * Real.sqrt (1 - s ^ 2) / d.F s) *
        (deriv u₀ χ - deriv u₁ χ * s))
      have hle : |-d.c₂ s * u₀ χ - (2 * s * Real.sqrt (1 - s ^ 2) / d.F s) *
          (deriv u₀ χ - deriv u₁ χ * s) - u₁ χ * s ^ 3 / d.F s| ≤
          K * B₀ + 2 * K * (B₀' + B₁') + K * B₁ := by linarith
      exact hle.trans (le_max_right _ _)
    · rw [homE₂_def]
      have a1 := abs_add_le (-d.c₂ s * u₀ χ) (u₁ χ * s ^ 3 / d.F s)
      have hnn : 0 ≤ 2 * K * (B₀' + B₁') := by positivity [le_max_right b₀' 0, le_max_right b₁' 0]
      exact (by linarith : |-d.c₂ s * u₀ χ + u₁ χ * s ^ 3 / d.F s| ≤
        K * B₀ + 2 * K * (B₀' + B₁') + K * B₁).trans (le_max_right _ _)
  · intro ker hδle hKeq τ hτ ζ hζ s hs
    have hτI := Icc_subset_Icc_right hδle hτ; have hζI := Icc_subset_Icc_right hδle hζ
    have hsI : s ∈ Icc 0 d.δ₀ := ⟨(ker.tauOne_nonneg hτ hζ).trans hs.1, hs.2.trans hτI.2⟩
    have hchI := Icc_subset_Icc_right hδle (ker.charPlus_mem_Icc hτ hζ hs)
    have hτ1 : τ ≤ 1 := hτI.2.trans (d.hδ₀_half.trans (by norm_num))
    have hs1 : s ≤ 1 := hs.2.trans hτ1
    have hsq : Real.sqrt (1 - s ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt (by nlinarith : 1 - s ^ 2 ≤ 1)).trans_eq Real.sqrt_one
    have hdiff : homE₁ d.F d.c₂ u₀ u₁ (s, ker.charPlus s τ ζ) - homE₂ d.F d.c₂ u₀ u₁ (s, ζ) =
        -d.c₂ s * (u₀ (ker.charPlus s τ ζ) - u₀ ζ) -
          (2 * s * Real.sqrt (1 - s ^ 2) / d.F s) *
            (deriv u₀ (ker.charPlus s τ ζ) - deriv u₁ (ker.charPlus s τ ζ) * s) -
          (u₁ (ker.charPlus s τ ζ) + u₁ ζ) * s ^ 3 / d.F s := by rw [homE₁_def, homE₂_def]; ring
    rw [hdiff]
    have ht1 : |-d.c₂ s * (u₀ (ker.charPlus s τ ζ) - u₀ ζ)| ≤ K ^ 2 * B₀' * τ := by
      rw [abs_mul, abs_neg]
      have hch := ker.abs_charPlus_sub_le hτ hζ hs; rw [hKeq] at hch
      have hτ3 : τ ^ 3 ≤ τ := by nlinarith [hτ.1, sq_nonneg τ]
      have h3 : 2 * K * τ ^ 3 / 3 ≤ K * τ := by nlinarith [hK, hτ.1]
      have hlip' := (hlip _ hchI _ hζI).trans (mul_le_mul_of_nonneg_left (hch.trans h3)
        (le_max_right _ _))
      exact (mul_le_mul (hc₂ s hsI) hlip' (abs_nonneg _) (by linarith)).trans_eq (by ring)
    have ht2 : |(2 * s * Real.sqrt (1 - s ^ 2) / d.F s) *
        (deriv u₀ (ker.charPlus s τ ζ) - deriv u₁ (ker.charPlus s τ ζ) * s)| ≤
        2 * K * (B₀' + B₁') * τ := by
      rw [abs_mul, abs_div, abs_mul, abs_mul, abs_two, abs_of_nonneg hsI.1,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (d.F_pos s hsI)]
      have hfac : 2 * s * Real.sqrt (1 - s ^ 2) / d.F s ≤ 2 * K * τ := by
        calc 2 * s * Real.sqrt (1 - s ^ 2) / d.F s
            = (2 * s * Real.sqrt (1 - s ^ 2)) * (1 / d.F s) := by ring
          _ ≤ (2 * τ) * K := mul_le_mul
              (by nlinarith [hsI.1, hs.2, Real.sqrt_nonneg (1 - s ^ 2)])
              (hinvF s hsI) (by positivity [d.F_pos s hsI]) (by linarith [hτ.1])
          _ = 2 * K * τ := by ring
      have hsub : |deriv u₀ (ker.charPlus s τ ζ) - deriv u₁ (ker.charPlus s τ ζ) * s| ≤
          B₀' + B₁' := by
        have h := abs_sub (deriv u₀ (ker.charPlus s τ ζ)) (deriv u₁ (ker.charPlus s τ ζ) * s)
        rw [abs_mul, abs_of_nonneg hsI.1] at h
        have h1 := hB₀' _ hchI; have h2 := hB₁' _ hchI
        have h3 : |deriv u₁ (ker.charPlus s τ ζ)| * s ≤ B₁' := by
          nlinarith [le_max_right b₁' 0, hsI.1]
        linarith
      exact (mul_le_mul hfac hsub (abs_nonneg _) (by positivity [hτ.1])).trans_eq (by ring)
    have ht3 : |(u₁ (ker.charPlus s τ ζ) + u₁ ζ) * s ^ 3 / d.F s| ≤ 2 * K * B₁ * τ := by
      rw [abs_div, abs_mul, abs_pow, abs_of_nonneg hsI.1, abs_of_pos (d.F_pos s hsI)]
      have hsum : |u₁ (ker.charPlus s τ ζ) + u₁ ζ| ≤ 2 * B₁ :=
        (abs_add_le _ _).trans (by linarith [hB₁ _ hchI, hB₁ _ hζI])
      have hs3 : s ^ 3 ≤ τ := by nlinarith [hsI.1, hs.2, sq_nonneg s]
      calc |u₁ (ker.charPlus s τ ζ) + u₁ ζ| * s ^ 3 / d.F s
          = |u₁ (ker.charPlus s τ ζ) + u₁ ζ| * s ^ 3 * (1 / d.F s) := by ring
        _ ≤ (2 * B₁) * τ * K := mul_le_mul (mul_le_mul hsum hs3 (pow_nonneg hsI.1 3)
            (by positivity [le_max_right b₁ 0])) (hinvF s hsI) (by positivity [d.F_pos s hsI])
            (by positivity [le_max_right b₁ 0, hτ.1])
        _ = 2 * K * B₁ * τ := by ring
    have a1 := abs_sub (-d.c₂ s * (u₀ (ker.charPlus s τ ζ) - u₀ ζ) -
      (2 * s * Real.sqrt (1 - s ^ 2) / d.F s) *
        (deriv u₀ (ker.charPlus s τ ζ) - deriv u₁ (ker.charPlus s τ ζ) * s))
      ((u₁ (ker.charPlus s τ ζ) + u₁ ζ) * s ^ 3 / d.F s)
    have a2 := abs_sub (-d.c₂ s * (u₀ (ker.charPlus s τ ζ) - u₀ ζ))
      ((2 * s * Real.sqrt (1 - s ^ 2) / d.F s) *
        (deriv u₀ (ker.charPlus s τ ζ) - deriv u₁ (ker.charPlus s τ ζ) * s))
    dsimp only [Cdiff]; linarith

/-- Classical `C¹` existence and unconditional uniqueness for the RMHD-form homogenized singular
hyperbolic system eq. (4.20) under the fourth-order corner compatibility conditions at `(0, 0)`. -/
theorem exists_unique_homogenizedC1Sol_of_cornerCompat (d : HomogenizedCornerBVP)
    (hcompat : ∃ C ≥ 0, ∀ s ∈ Icc 0 d.δ₀,
      |d.b₁' s - (2 * cornerBeta2 (d.c₂ 0) (d.a₀ 0) * s +
        3 * cornerBeta3 (d.F 0) (deriv d.a₀ 0) * s ^ 2 +
        4 * cornerBeta4 (d.F 0) (d.c₂ 0) d.c₂_d2 (d.a₀ 0) (deriv d.a₁ 0) * s ^ 3)| ≤ C * s ^ 4) :
    ∃ δ ∈ Ioc 0 d.δ₀, ∃ (ker : SingularHyperbolicKernel) (frc : SingularIntegralForcing ker),
      ker.δ = δ ∧ ker.c₁ = d.c₁ ∧ ker.c₂ = d.c₂ ∧ ker.lam = homLam d.F ∧
      frc.b = d.b₁ ∧ frc.E₁ = homE₁ d.F d.c₂ d.a₀ d.a₁ ∧ frc.E₂ = homE₂ d.F d.c₂ d.a₀ d.a₁ ∧
      IsHomogenizedC1Sol ker frc (solU ker frc) (solV ker frc) ∧
      (∀ U' V' : ℝ × ℝ → ℝ, IsHomogenizedC1Sol ker frc U' V' →
        ∀ p ∈ ker.omegaSq, U' p = solU ker frc p ∧ V' p = solV ker frc p) ∧
      (∀ p ∈ ker.omegaSq,
        |solU ker frc p| ≤ 3 * frc.M * p.1 ^ 2 ∧
        |solV ker frc p| ≤ 3 * frc.M * p.1 ^ 2 ∧
        |solU ker frc p - solV ker frc p| ≤ 3 * frc.M * p.1 ^ 2) ∧
      ∃ (Uχ Vχ : ℝ × ℝ → ℝ) (Cχ : ℝ), 0 ≤ Cχ ∧
        ContinuousOn Uχ ker.omegaSq ∧ ContinuousOn Vχ ker.omegaSq ∧
        ∀ p ∈ ker.omegaSq,
          HasDerivWithinAt (fun χ ↦ solU ker frc (p.1, χ)) (Uχ p) (Icc 0 ker.δ) p.2 ∧
          HasDerivWithinAt (fun χ ↦ solV ker frc (p.1, χ)) (Vχ p) (Icc 0 ker.δ) p.2 ∧
          |Uχ p| ≤ Cχ * p.1 ^ 2 ∧ |Vχ p| ≤ Cχ * p.1 ^ 2 := by
  obtain ⟨Cb', hCb', hb'_bd⟩ := hcompat
  have h0₀ : (0 : ℝ) ∈ Icc 0 d.δ₀ := ⟨le_rfl, d.hδ₀_pos.le⟩
  let β₂ := cornerBeta2 (d.c₂ 0) (d.a₀ 0)
  let β₃ := cornerBeta3 (d.F 0) (deriv d.a₀ 0)
  let β₄ := cornerBeta4 (d.F 0) (d.c₂ 0) d.c₂_d2 (d.a₀ 0) (deriv d.a₁ 0)
  have hb_taylor : ∀ s ∈ Icc 0 d.δ₀,
      |d.b₁ s - (β₂ * s ^ 2 + β₃ * s ^ 3 + β₄ * s ^ 4)| ≤ (Cb' / 5) * s ^ 5 := fun s hs ↦ by
    have hsub : Icc 0 s ⊆ Icc 0 d.δ₀ := Icc_subset_Icc_right hs.2
    have hb₁_c : ContinuousOn d.b₁ (Icc 0 s) := fun u hu ↦
      (d.b₁_deriv u (hsub hu)).continuousWithinAt.mono hsub
    let G : ℝ → ℝ := fun u ↦ d.b₁ u - (β₂ * u ^ 2 + β₃ * u ^ 3 + β₄ * u ^ 4)
    let G' : ℝ → ℝ := fun u ↦ d.b₁' u - (2 * β₂ * u + 3 * β₃ * u ^ 2 + 4 * β₄ * u ^ 3)
    have hG_c : ContinuousOn G (Icc 0 s) :=
      hb₁_c.sub (((continuousOn_const.mul (continuous_pow 2).continuousOn).add
        (continuousOn_const.mul (continuous_pow 3).continuousOn)).add
        (continuousOn_const.mul (continuous_pow 4).continuousOn))
    have hG'_c : ContinuousOn G' (Icc 0 s) :=
      (d.b₁'_cont.mono hsub).sub (((continuousOn_const.mul continuousOn_id).add
        (continuousOn_const.mul (continuous_pow 2).continuousOn)).add
        (continuousOn_const.mul (continuous_pow 3).continuousOn))
    have hftc : G s = ∫ u in (0 : ℝ)..s, G' u := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hG_c
        (fun u hu ↦ ((d.b₁_deriv u (hsub (Ioo_subset_Icc_self hu))).hasDerivAt
          (Icc_mem_nhds hu.1 (lt_of_lt_of_le hu.2 hs.2))).fun_sub
          (((((hasDerivAt_pow 2 u).const_mul β₂).fun_add
            ((hasDerivAt_pow 3 u).const_mul β₃)).fun_add
            ((hasDerivAt_pow 4 u).const_mul β₄)).congr_deriv (by ring)))
        (hG'_c.intervalIntegrable_of_Icc hs.1)
      simpa [G, d.b₁_zero] using h.symm
    change |G s| ≤ (Cb' / 5) * s ^ 5
    rw [hftc]
    have hint5 : ∫ u in (0 : ℝ)..s, Cb' * u ^ 4 = (Cb' / 5) * s ^ 5 := by
      rw [intervalIntegral.integral_const_mul, integral_pow]; ring
    rw [← hint5]
    exact (intervalIntegral.abs_integral_le_integral_abs hs.1).trans
      (intervalIntegral.integral_mono_on hs.1 (hG'_c.intervalIntegrable_of_Icc hs.1).abs
        ((continuous_const.mul (continuous_pow 4)).intervalIntegrable 0 s) fun u hu ↦
          hb'_bd u (hsub hu))
  obtain ⟨tmin, htmin, hFmin_le⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0₀⟩ d.F_cont
  obtain ⟨BF, hBF⟩ := isCompact_Icc.exists_bound_of_continuousOn d.F_cont
  obtain ⟨Bc₁, hBc₁⟩ := isCompact_Icc.exists_bound_of_continuousOn d.c₁_cont
  obtain ⟨Bc₂, hBc₂⟩ := isCompact_Icc.exists_bound_of_continuousOn d.c₂_cont
  set Fmin := d.F tmin; have hFmin_pos : 0 < Fmin := d.F_pos tmin htmin
  set Fmax := max BF (d.F 0)
  have hFmax_pos : 0 < Fmax := lt_of_lt_of_le (d.F_pos 0 h0₀) (le_max_right _ _)
  have hF_le : ∀ s ∈ Icc 0 d.δ₀, d.F s ≤ Fmax := fun s hs ↦
    ((by simpa [Real.norm_eq_abs, abs_of_pos (d.F_pos s hs)] using hBF s hs) : d.F s ≤ BF).trans
      (le_max_left _ _)
  set K := max (max (1 / Fmin) (2 * max Bc₁ 0)) (max (max Bc₂ 0) 1)
  have hK1 : 1 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hinvF_K : ∀ s ∈ Icc 0 d.δ₀, 1 / d.F s ≤ K := fun s hs ↦
    (one_div_le_one_div_of_le hFmin_pos (hFmin_le hs)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hc₁_K : ∀ s ∈ Icc 0 d.δ₀, |d.c₁ s| ≤ K / 2 := fun s hs ↦ by
    have h1 : |d.c₁ s| ≤ max Bc₁ 0 := (hBc₁ s hs).trans (le_max_left _ _)
    have h2 : 2 * max Bc₁ 0 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hc₂_K : ∀ s ∈ Icc 0 d.δ₀, |d.c₂ s| ≤ K := fun s hs ↦
    ((hBc₂ s hs).trans (le_max_left _ _)).trans ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨hE₁_c, hE₂_c, ME0, Cdiff0, hME0, hCdiff0, hE0_bd, hE0_diff⟩ :=
    homE_bounds_of_contDiffOn_one d hK1 hinvF_K hc₂_K
      (d.a₀_smooth.of_le (by norm_num)) (d.a₁_smooth.of_le (by norm_num))
  obtain ⟨hE₁χ_c, hE₂χ_c, ME1, Cdiff1, hME1, hCdiff1, hE1_bd, hE1_diff⟩ :=
    homE_bounds_of_contDiffOn_one d hK1 hinvF_K hc₂_K
      (d.a₀_smooth.deriv_of_isOpen d.hUχ_open (m := 1) (by norm_num))
      (d.a₁_smooth.deriv_of_isOpen d.hUχ_open (m := 1) (by norm_num))
  set Cmax := max Cdiff0 Cdiff1
  set δ := min d.δ₀ (min (1 / (12 * K + 1)) (1 / (6 * Cmax + 1)))
  have hCmax_nn : 0 ≤ Cmax := hCdiff0.trans (le_max_left _ _)
  have hδ_pos : 0 < δ := lt_min d.hδ₀_pos (lt_min (by positivity) (by positivity))
  have hδ_le : δ ≤ d.δ₀ := min_le_left _ _
  have hδ_small : 12 * K * δ ^ 2 ≤ 1 := by
    have h1 : δ ≤ 1 / (12 * K + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ ≤ 1 := h1.trans (div_le_one_of_le₀ (by linarith) (by positivity))
    have hδsq : δ ^ 2 ≤ 1 / (12 * K + 1) := by nlinarith [hδ_pos, h1, h2]
    calc 12 * K * δ ^ 2 ≤ 12 * K * (1 / (12 * K + 1)) :=
          mul_le_mul_of_nonneg_left hδsq (by linarith)
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hCdiff_small : ∀ C, 0 ≤ C → C ≤ Cmax → C * δ ≤ 1 / 6 := fun C _ hCle ↦ by
    have h1 : δ ≤ 1 / (6 * Cmax + 1) := (min_le_right _ _).trans (min_le_right _ _)
    calc C * δ ≤ Cmax * (1 / (6 * Cmax + 1)) := mul_le_mul hCle h1 hδ_pos.le hCmax_nn
      _ ≤ 1 / 6 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsubδ : Icc 0 δ ⊆ Icc 0 d.δ₀ := Icc_subset_Icc_right hδ_le
  have hsubSq : Icc 0 δ ×ˢ Icc 0 δ ⊆ Icc 0 d.δ₀ ×ˢ Icc 0 d.δ₀ := Set.prod_mono hsubδ hsubδ
  let ker : SingularHyperbolicKernel :=
    { δ := δ, hδ_pos := hδ_pos, K := K, hK_pos := by linarith, c₁ := d.c₁, c₂ := d.c₂,
      lam := homLam d.F, c₁_cont := d.c₁_cont.mono hsubδ, c₂_cont := d.c₂_cont.mono hsubδ,
      lam_cont := (((continuousOn_const.mul (continuous_pow 2).continuousOn).mul
          (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn).div
          (d.F_cont.mono hsubδ) fun s hs ↦ (d.F_pos s (hsubδ hs)).ne').congr
        fun s _ ↦ homLam_def d.F s,
      lam_pos := fun s hs ↦ by
        rw [homLam_def]; have hsI := hsubδ (Ioc_subset_Icc_self hs)
        exact div_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos hs.1))
          (Real.sqrt_pos.mpr (by nlinarith [hs.1, hsI.2, d.hδ₀_half]))) (d.F_pos s hsI),
      lam_zero := by simp [homLam_def],
      lam_le := fun s hs ↦ by
        rw [homLam_def]
        have hsq : Real.sqrt (1 - s ^ 2) ≤ 1 :=
          (Real.sqrt_le_sqrt (by nlinarith : 1 - s ^ 2 ≤ 1)).trans_eq Real.sqrt_one
        calc 2 * s ^ 2 * Real.sqrt (1 - s ^ 2) / d.F s
            = (2 * s ^ 2 * Real.sqrt (1 - s ^ 2)) * (1 / d.F s) := by ring
          _ ≤ (2 * s ^ 2 * 1) * K := mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity))
              (hinvF_K s (hsubδ hs)) (by positivity [d.F_pos s (hsubδ hs)]) (by positivity)
          _ = 2 * K * s ^ 2 := by ring,
      c₁_bound := fun s hs ↦ hc₁_K s (hsubδ hs), c₂_bound := fun s hs ↦ hc₂_K s (hsubδ hs),
      hδ_small := hδ_small }
  set M0 := max ME0 (2 * (|β₂| + |β₃| + |β₄| + Cb' / 5))
  have hM0_ge : ME0 ≤ M0 := le_max_left _ _
  let frc : SingularIntegralForcing ker :=
    { b := d.b₁, E₁ := homE₁ d.F d.c₂ d.a₀ d.a₁, E₂ := homE₂ d.F d.c₂ d.a₀ d.a₁, M := M0,
      hM_pos := by linarith, Cdiff := Cdiff0, hCdiff_nonneg := hCdiff0,
      hCdiff_small := hCdiff_small Cdiff0 hCdiff0 (le_max_left _ _),
      b_cont := fun s hs ↦ (d.b₁_deriv s (hsubδ hs)).continuousWithinAt.mono hsubδ,
      b_zero := d.b₁_zero,
      b_bound := fun s hs ↦ by
        have hsI := hsubδ hs; have hs1 : s ≤ 1 := hsI.2.trans (d.hδ₀_half.trans (by norm_num))
        have hrem := hb_taylor s hsI
        have ha1 := abs_add_le (d.b₁ s - (β₂ * s ^ 2 + β₃ * s ^ 3 + β₄ * s ^ 4))
          (β₂ * s ^ 2 + β₃ * s ^ 3 + β₄ * s ^ 4)
        have ha2 := abs_add_le (β₂ * s ^ 2 + β₃ * s ^ 3) (β₄ * s ^ 4)
        have ha3 := abs_add_le (β₂ * s ^ 2) (β₃ * s ^ 3)
        rw [show d.b₁ s - (β₂ * s ^ 2 + β₃ * s ^ 3 + β₄ * s ^ 4) +
          (β₂ * s ^ 2 + β₃ * s ^ 3 + β₄ * s ^ 4) = d.b₁ s by ring] at ha1
        rw [abs_mul, abs_pow, abs_of_nonneg hs.1] at ha2
        rw [abs_mul, abs_pow, abs_mul, abs_pow, abs_of_nonneg hs.1] at ha3
        have hp3 : s ^ 3 ≤ s ^ 2 := by nlinarith [hs.1, sq_nonneg s]
        have hp4 : s ^ 4 ≤ s ^ 2 := by nlinarith [hs.1, sq_nonneg s]
        have hp5 : s ^ 5 ≤ s ^ 2 := by nlinarith [hs.1, sq_nonneg s]
        have hle : |d.b₁ s| ≤ (|β₂| + |β₃| + |β₄| + Cb' / 5) * s ^ 2 := by
          nlinarith [abs_nonneg β₂, abs_nonneg β₃, abs_nonneg β₄]
        have hM2 : 2 * (|β₂| + |β₃| + |β₄| + Cb' / 5) ≤ M0 := le_max_right _ _
        nlinarith [sq_nonneg s],
      E₁_cont := hE₁_c.mono hsubSq, E₂_cont := hE₂_c.mono hsubSq,
      E₁_bound := fun p hp ↦ (hE0_bd p (hsubSq hp)).1.trans hM0_ge,
      E₂_bound := fun p hp ↦ (hE0_bd p (hsubSq hp)).2.trans hM0_ge,
      E_diff_bound := fun τ hτ ζ hζ s hs ↦
        (hE0_diff ker hδ_le rfl τ hτ ζ hζ s hs).trans (by
          have h1 : 1 ≤ M0 := hME0.trans hM0_ge
          have h2 : 0 ≤ Cdiff0 * τ := mul_nonneg hCdiff0 hτ.1
          nlinarith) }
  obtain ⟨Cres, hCres, hres_bd⟩ := integrandU_sub_b'_O_s4 (ker := ker) (frc := frc)
    (hδ_le.trans d.hδ₀_half) (d.F_cont.mono hsubδ) (fun s hs ↦ d.F_pos s (hsubδ hs))
    (by obtain ⟨CF, hCF, h⟩ := d.invF_taylor; exact ⟨CF, hCF, fun s hs ↦ h s (hsubδ hs)⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (by obtain ⟨Cc₂, hCc₂, h⟩ := d.c₂_taylor; exact ⟨Cc₂, hCc₂, fun s hs ↦ h s (hsubδ hs)⟩)
    ⟨Cb' / 5, by positivity, fun s hs ↦ hb_taylor s (hsubδ hs)⟩
    ⟨Cb', hCb', fun s hs ↦ hb'_bd s (hsubδ hs)⟩
  let bχ : ℝ → ℝ := fun s ↦
    if s = 0 then 0 else (integrandU ker frc (solU ker frc) (solV ker frc) s 0 - d.b₁' s) /
      ker.lam s
  have hbχ_bd : ∀ s ∈ Icc 0 δ, |bχ s| ≤ (Cres * Fmax) * s ^ 2 := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hspos
    · simp [bχ]
    · simp only [bχ, hspos.ne', ↓reduceIte]; have hsI := hsubδ hs
      have hlam_ge : s ^ 2 / Fmax ≤ ker.lam s := by
        change s ^ 2 / Fmax ≤ homLam d.F s; rw [homLam_def]
        have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (1 - s ^ 2) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact Real.sqrt_le_sqrt (by nlinarith [hsI.1, hsI.2, d.hδ₀_half])
        have hF_inv := one_div_le_one_div_of_le (d.F_pos s hsI) (hF_le s hsI)
        calc s ^ 2 / Fmax = s ^ 2 * (1 / Fmax) := by ring
          _ ≤ (2 * s ^ 2 * Real.sqrt (1 - s ^ 2)) * (1 / d.F s) :=
              mul_le_mul (by nlinarith [sq_nonneg s]) hF_inv (by positivity) (by positivity)
          _ = 2 * s ^ 2 * Real.sqrt (1 - s ^ 2) / d.F s := by ring
      rw [abs_div, abs_of_pos (ker.lam_pos s ⟨hspos, hs.2⟩)]
      calc |integrandU ker frc (solU ker frc) (solV ker frc) s 0 - d.b₁' s| / ker.lam s
          ≤ (Cres * s ^ 4) / (s ^ 2 / Fmax) :=
            div_le_div₀ (by positivity) (hres_bd s hs) (by positivity) hlam_ge
        _ = (Cres * Fmax) * s ^ 2 := by field_simp [hspos.ne', hFmax_pos.ne']
  have hbχ_cont : ContinuousOn bχ (Icc 0 δ) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hspos
    · rw [Metric.continuousWithinAt_iff]; intro ε hε
      set A := Cres * Fmax + 1
      refine ⟨min 1 (ε / A), lt_min one_pos (by positivity), fun t ht hdist ↦ ?_⟩
      rw [Real.dist_eq, show bχ 0 = 0 by simp [bχ], sub_zero]
      have ht_lt : t < min 1 (ε / A) := by rwa [Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at hdist
      have ht1 : t ≤ 1 := (ht_lt.trans_le (min_le_left _ _)).le
      have ht2 : t < ε / A := ht_lt.trans_le (min_le_right _ _)
      calc |bχ t| ≤ (Cres * Fmax) * t ^ 2 := hbχ_bd t ht
        _ ≤ A * t := by
            have ht21 : t ^ 2 ≤ t := by nlinarith [ht.1]
            have hcf : 0 ≤ Cres * Fmax := by positivity
            nlinarith [ht.1]
        _ < A * (ε / A) := mul_lt_mul_of_pos_left ht2 (by positivity)
        _ = ε := by field_simp [show A ≠ 0 by positivity]
    · have hnum_c : ContinuousOn
          (fun t ↦ integrandU ker frc (solU ker frc) (solV ker frc) t 0 - d.b₁' t) (Icc 0 δ) :=
        ((continuousOn_integrandU_sol ker frc).comp
          (continuous_id.prodMk continuous_const).continuousOn
          fun _ ht ↦ ⟨ht, ⟨le_rfl, hδ_pos.le⟩⟩).sub (d.b₁'_cont.mono hsubδ)
      exact ((hnum_c s hs).div (ker.lam_cont s hs)
        (ker.lam_pos s ⟨hspos, hs.2⟩).ne').congr_of_eventuallyEq
        (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hspos)] with t ht; simp [bχ, ht.ne'])
        (by simp [bχ, hspos.ne'])
  set Mχ := max ME1 (2 * (Cres * Fmax)); have hMχ_ge : ME1 ≤ Mχ := le_max_left _ _
  let frcχ : SingularIntegralForcing ker :=
    { b := bχ, E₁ := homE₁ d.F d.c₂ (deriv d.a₀) (deriv d.a₁),
      E₂ := homE₂ d.F d.c₂ (deriv d.a₀) (deriv d.a₁), M := Mχ, hM_pos := by linarith,
      Cdiff := Cdiff1, hCdiff_nonneg := hCdiff1,
      hCdiff_small := hCdiff_small Cdiff1 hCdiff1 (le_max_right _ _),
      b_cont := hbχ_cont, b_zero := by simp [bχ],
      b_bound := fun s hs ↦ (hbχ_bd s hs).trans (by
        have h : 2 * (Cres * Fmax) ≤ Mχ := le_max_right _ _; nlinarith [sq_nonneg s]),
      E₁_cont := hE₁χ_c.mono hsubSq, E₂_cont := hE₂χ_c.mono hsubSq,
      E₁_bound := fun p hp ↦ (hE1_bd p (hsubSq hp)).1.trans hMχ_ge,
      E₂_bound := fun p hp ↦ (hE1_bd p (hsubSq hp)).2.trans hMχ_ge,
      E_diff_bound := fun τ hτ ζ hζ s hs ↦
        (hE1_diff ker hδ_le rfl τ hτ ζ hζ s hs).trans (by
          have h1 : 1 ≤ Mχ := hME1.trans hMχ_ge
          have h2 : 0 ≤ Cdiff1 * τ := mul_nonneg hCdiff1 hτ.1
          nlinarith) }
  have hE₁_d : ∀ s ∈ Icc 0 ker.δ, ∀ χ ∈ Icc 0 ker.δ,
      HasDerivWithinAt (fun η ↦ frc.E₁ (s, η)) (frcχ.E₁ (s, χ)) (Icc 0 ker.δ) χ := fun s _ χ hχ ↦ by
    have hχU := d.hUχ_sub (hsubδ hχ)
    have ha₀ := ((d.a₀_smooth.contDiffAt (d.hUχ_open.mem_nhds hχU)).differentiableAt
      (by norm_num)).hasDerivAt
    have ha₁ := ((d.a₁_smooth.contDiffAt (d.hUχ_open.mem_nhds hχU)).differentiableAt
      (by norm_num)).hasDerivAt
    have ha₀' := (((d.a₀_smooth.deriv_of_isOpen d.hUχ_open (m := 1) (by norm_num)).contDiffAt
      (d.hUχ_open.mem_nhds hχU)).differentiableAt (by norm_num)).hasDerivAt
    have ha₁' := (((d.a₁_smooth.deriv_of_isOpen d.hUχ_open (m := 1) (by norm_num)).contDiffAt
      (d.hUχ_open.mem_nhds hχU)).differentiableAt (by norm_num)).hasDerivAt
    change HasDerivWithinAt (fun η ↦ homE₁ d.F d.c₂ d.a₀ d.a₁ (s, η))
      (homE₁ d.F d.c₂ (deriv d.a₀) (deriv d.a₁) (s, χ)) (Icc 0 ker.δ) χ
    simp_rw [homE₁_def]
    exact (((ha₀.const_mul (-d.c₂ s)).fun_sub
      ((ha₀'.fun_sub (ha₁'.mul_const s)).const_mul (2 * s * Real.sqrt (1 - s ^ 2) / d.F s))).fun_sub
      ((ha₁.mul_const (s ^ 3)).div_const (d.F s))).hasDerivWithinAt
  have hE₂_d : ∀ s ∈ Icc 0 ker.δ, ∀ χ ∈ Icc 0 ker.δ,
      HasDerivWithinAt (fun η ↦ frc.E₂ (s, η)) (frcχ.E₂ (s, χ)) (Icc 0 ker.δ) χ := fun s _ χ hχ ↦ by
    have hχU := d.hUχ_sub (hsubδ hχ)
    have ha₀ := ((d.a₀_smooth.contDiffAt (d.hUχ_open.mem_nhds hχU)).differentiableAt
      (by norm_num)).hasDerivAt
    have ha₁ := ((d.a₁_smooth.contDiffAt (d.hUχ_open.mem_nhds hχU)).differentiableAt
      (by norm_num)).hasDerivAt
    change HasDerivWithinAt (fun η ↦ homE₂ d.F d.c₂ d.a₀ d.a₁ (s, η))
      (homE₂ d.F d.c₂ (deriv d.a₀) (deriv d.a₁) (s, χ)) (Icc 0 ker.δ) χ
    simp_rw [homE₂_def]
    exact ((ha₀.const_mul (-d.c₂ s)).fun_add
      ((ha₁.mul_const (s ^ 3)).div_const (d.F s))).hasDerivWithinAt
  have hb_compat : ∃ b' : ℝ → ℝ, ContinuousOn b' (Icc 0 ker.δ) ∧
      (∀ s ∈ Icc 0 ker.δ, HasDerivWithinAt frc.b (b' s) (Icc 0 ker.δ) s) ∧
      (∀ s ∈ Icc 0 ker.δ, frcχ.b s * ker.lam s =
        integrandU ker frc (solU ker frc) (solV ker frc) s 0 - b' s) := by
    refine ⟨d.b₁', d.b₁'_cont.mono hsubδ, fun s hs ↦ (d.b₁_deriv s (hsubδ hs)).mono hsubδ,
      fun s hs ↦ ?_⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hspos
    · change bχ 0 * ker.lam 0 = _; rw [integrandU_def]; simp [bχ, ker.lam_zero, d.b₁'_zero]
    · change bχ s * ker.lam s = _; simp only [bχ, hspos.ne', ↓reduceIte]
      exact div_mul_cancel₀ _ (ker.lam_pos s ⟨hspos, hs.2⟩).ne'
  obtain ⟨hc1, huniq, hsp⟩ := exists_unique_homogenizedC1Sol ker frc frcχ hE₁_d hE₂_d hb_compat
  exact ⟨δ, ⟨hδ_pos, hδ_le⟩, ker, frc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc1, huniq,
    fun _ hp ↦ sol_bound ker frc hp, solU ker frcχ, solV ker frcχ, 3 * frcχ.M, by positivity,
    continuousOn_solU ker frcχ, continuousOn_solV ker frcχ, fun p hp ↦ hsp p hp⟩

end Papers.arxiv_2306_13974
