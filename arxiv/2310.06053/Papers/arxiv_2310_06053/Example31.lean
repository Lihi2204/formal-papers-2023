module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nagesh Kale, "New Retarded Nonlinear
   Integral Inequalities of the Gronwall-Bellman-Pachpatte Type and Their Applications",
   arXiv:2310.06053 (v1), https://arxiv.org/abs/2310.06053. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06053.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Application Example 3.1 (`arxiv-2310.06053` Section 3)

Formalizes Example 3.1 (`\label{a1e1}`–`\label{a1e3}`), including:
- Exact closed-form evaluation of the explicit upper-bound integral in `\label{a1e3}`.
- Verification that on `[0, 1)`, the delay function `f(δ) = √δ` and coefficient `a(δ) = δ`
  violate the standing hypotheses `f(δ) ≤ δ` and `1 ≤ a(δ)` of Theorem 2.5, while `√δ ≤ δ`
  holds for all `δ ≥ 1`.
- Unconditional global non-blow-up bound on `[0, ∞)` for any continuous nonnegative solution of
  `\label{a1e1}`.

## Main declarations
- `Papers.«arxiv-2310.06053».example31RHS`, `Papers.«arxiv-2310.06053».example31Bound`
- `Papers.«arxiv-2310.06053».example_3_1_bound_integral_eval`
- `Papers.«arxiv-2310.06053».example_3_1_hypothesis_violations`
- `Papers.«arxiv-2310.06053».example_3_1_global_bound`

## Source correspondence
- `Retarded_Integral_Inequalities_NRK.tex`, `arXiv:2310.06053v1`,
  Section 3, Example 3.1 (`\label{a1e1}`–`\label{a1e3}`).
-/

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2310_06053

public section

/-! ### Example 3.1 (`\label{a1e1}`–`\label{a1e3}`) -/

section Example31

/-- Right-hand side of the nonlinear retarded integral inequality `\label{a1e1}` in Example 3.1. -/
@[expose] noncomputable def example31RHS (u : ℝ → ℝ) (δ : ℝ) : ℝ :=
  (δ + (∫ θ in (0 : ℝ)..Real.sqrt δ, 2 * u θ) +
    ∫ θ in (0 : ℝ)..Real.sqrt δ,
      3 * (u θ ^ (4 : ℝ) + ∫ ξ in (0 : ℝ)..θ, ξ * u ξ ^ (3 : ℝ)) ^ (1 / 4 : ℝ)) ^ (3 : ℝ)

/-- Closed-form upper-bound function in `\label{a1e3}` of Example 3.1. -/
@[expose] noncomputable def example31Bound (δ : ℝ) : ℝ :=
  (2 / 5 : ℝ) * Real.exp (18 * Real.sqrt δ / 5) +
    5 * (-18 * Real.sqrt δ + 5 * Real.exp (18 * Real.sqrt δ / 5) - 5) / 1296

theorem example31RHS_def (u : ℝ → ℝ) (δ : ℝ) :
    example31RHS u δ =
      (δ + (∫ θ in (0 : ℝ)..Real.sqrt δ, 2 * u θ) +
        ∫ θ in (0 : ℝ)..Real.sqrt δ,
          3 * (u θ ^ (4 : ℝ) + ∫ ξ in (0 : ℝ)..θ, ξ * u ξ ^ (3 : ℝ)) ^ (1 / 4 : ℝ)) ^ (3 : ℝ) :=
  rfl

theorem example31Bound_def (δ : ℝ) :
    example31Bound δ =
      (2 / 5 : ℝ) * Real.exp (18 * Real.sqrt δ / 5) +
        5 * (-18 * Real.sqrt δ + 5 * Real.exp (18 * Real.sqrt δ / 5) - 5) / 1296 :=
  rfl

/-- Closed-form integral evaluation in `\label{a1e3}`:
`(2 / 5) * exp (18 * √δ / 5) + ∫ ξ in 0..√δ, (ξ / 4) * exp (18 * (√δ - ξ) / 5) =
  example31Bound δ`. -/
theorem example_3_1_bound_integral_eval {δ : ℝ} (_hδ : 0 ≤ δ) :
    (2 / 5 : ℝ) * Real.exp (18 * Real.sqrt δ / 5) +
      (∫ ξ in (0 : ℝ)..Real.sqrt δ, (ξ / 4) * Real.exp (18 * (Real.sqrt δ - ξ) / 5)) =
      example31Bound δ := by
  let r : ℝ := Real.sqrt δ
  let F : ℝ → ℝ := fun ξ ↦ -((5 * ξ / 72 + 25 / 1296) * Real.exp (18 * (r - ξ) / 5))
  have hF : ∀ ξ ∈ uIcc (0 : ℝ) r,
      HasDerivAt F ((ξ / 4) * Real.exp (18 * (r - ξ) / 5)) ξ := fun ξ _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 5 * x / 72 + 25 / 1296) (5 / 72) ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul (5 : ℝ) |>.div_const (72 : ℝ)).add_const (25 / 1296)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (18 * (r - x) / 5))
        (Real.exp (18 * (r - ξ) / 5) * (-18 / 5)) ξ := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 18 * (r - x) / 5) (-18 / 5) ξ := by
        simpa using (((hasDerivAt_const ξ r).sub (hasDerivAt_id ξ)).const_mul (18 : ℝ)).div_const 5
      exact hlin.exp
    exact ((h1.mul h2).neg).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun ξ ↦ (ξ / 4) * Real.exp (18 * (r - ξ) / 5)) volume 0 r :=
    Continuous.intervalIntegrable (by fun_prop) 0 r
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  rw [example31Bound_def, show Real.sqrt δ = r from rfl, hftc]
  simp only [F, sub_self, mul_zero, zero_div, Real.exp_zero, mul_one, zero_add]
  ring

/-- In Example 3.1, `a(δ) = δ` violates `1 ≤ a(δ)` at `δ = 0` and `f(δ) = √δ` violates `f(δ) ≤ δ`
at `δ = 1 / 4`, whereas `√δ ≤ δ` for all `δ ≥ 1`. -/
theorem example_3_1_hypothesis_violations :
    (0 : ℝ) < 1 ∧ (1 / 4 : ℝ) < Real.sqrt (1 / 4) ∧ ∀ δ : ℝ, 1 ≤ δ → Real.sqrt δ ≤ δ := by
  refine ⟨by norm_num, ?_, fun δ hδ ↦ ?_⟩
  · have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  · calc
      Real.sqrt δ ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = δ := Real.sqrt_sq (zero_le_one.trans hδ)

private lemma continuousOn_primitive_Ici {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    ContinuousOn (fun t ↦ ∫ ξ in (0 : ℝ)..t, g ξ) (Ici 0) := fun _ hx ↦
  (hasDerivWithinAt_integral_comp_Ici hg contDiffOn_id (fun _ hy ↦ hy) hx).continuousWithinAt

private lemma integral_le_integral_of_le {f : ℝ → ℝ} {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc 0 b)) (hf_nn : ∀ x ∈ Icc 0 b, 0 ≤ f x) :
    ∫ x in (0 : ℝ)..a, f x ≤ ∫ x in (0 : ℝ)..b, f x := by
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((hf.mono (Icc_subset_Icc_right hab)).intervalIntegrable_of_Icc (μ := volume) ha0)
    ((hf.mono (Icc_subset_Icc_left ha0)).intervalIntegrable_of_Icc (μ := volume) hab)
  have htail : 0 ≤ ∫ x in a..b, f x :=
    intervalIntegral.integral_nonneg hab fun x hx ↦ hf_nn x ⟨ha0.trans hx.1, hx.2⟩
  linarith

private lemma continuousOn_tail_exp_kernel {b g : ℝ → ℝ} {t S : ℝ}
    (hb : Continuous b) (hg : Continuous g) :
    ContinuousOn (fun s ↦ g s * Real.exp (∫ τ in s..t, b τ)) (Icc 0 S) := by
  have hprim : ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, b τ) (Ici 0) :=
    continuousOn_primitive_Ici hb.continuousOn
  have heq : EqOn (fun s ↦ Real.exp (∫ τ in s..t, b τ))
      (fun s ↦ Real.exp ((∫ τ in (0 : ℝ)..t, b τ) - ∫ τ in (0 : ℝ)..s, b τ)) (Icc 0 S) :=
    fun s _ ↦ by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hb.intervalIntegrable (μ := volume) 0 s) (hb.intervalIntegrable (μ := volume) s t)
      exact congrArg Real.exp (eq_sub_of_add_eq' hadj)
  have hker : ContinuousOn (fun s ↦ Real.exp (∫ τ in s..t, b τ)) (Icc 0 S) :=
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.sub (hprim.mono Icc_subset_Ici_self))).congr heq
  exact hg.continuousOn.mul hker

private lemma exp_tail_integral_bound {b g : ℝ → ℝ} {δ S : ℝ}
    (hb : Continuous b) (hg : Continuous g) (hb_nn : ∀ s ∈ Icc (0 : ℝ) S, 0 ≤ b s)
    (hg_nn : ∀ s ∈ Icc (0 : ℝ) S, 0 ≤ g s) (hδ0 : 0 ≤ δ) (hδS : δ ≤ S) :
    ∫ s in (0 : ℝ)..δ, g s * Real.exp (∫ τ in s..δ, b τ) ≤
      ∫ s in (0 : ℝ)..S, g s * Real.exp (∫ τ in s..S, b τ) := by
  have hker_δ : ContinuousOn (fun s ↦ g s * Real.exp (∫ τ in s..δ, b τ)) (Icc 0 S) :=
    continuousOn_tail_exp_kernel hb hg
  have hker_S : ContinuousOn (fun s ↦ g s * Real.exp (∫ τ in s..S, b τ)) (Icc 0 S) :=
    continuousOn_tail_exp_kernel hb hg
  have hpt : ∀ s ∈ Icc (0 : ℝ) δ,
      g s * Real.exp (∫ τ in s..δ, b τ) ≤ g s * Real.exp (∫ τ in s..S, b τ) := fun s hs ↦ by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (hg_nn s ⟨hs.1, hs.2.trans hδS⟩)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hb.intervalIntegrable (μ := volume) s δ) (hb.intervalIntegrable (μ := volume) δ S)
    have htail : 0 ≤ ∫ τ in δ..S, b τ :=
      intervalIntegral.integral_nonneg hδS fun τ hτ ↦ hb_nn τ ⟨hδ0.trans hτ.1, hτ.2⟩
    linarith
  have h1 := intervalIntegral.integral_mono_on hδ0
    ((hker_δ.mono (Icc_subset_Icc_right hδS)).intervalIntegrable_of_Icc (μ := volume) hδ0)
    ((hker_S.mono (Icc_subset_Icc_right hδS)).intervalIntegrable_of_Icc (μ := volume) hδ0) hpt
  have h2 := integral_le_integral_of_le hδ0 hδS hker_S
    (fun s hs ↦ mul_nonneg (hg_nn s hs) (Real.exp_pos _).le)
  exact h1.trans h2

private lemma rpow_three_eq_npow (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) := by
  have h : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [h, Real.rpow_natCast]

private lemma rpow_four_eq_npow (x : ℝ) : x ^ (4 : ℝ) = x ^ (4 : ℕ) := by
  have h : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  rw [h, Real.rpow_natCast]

private lemma rpow_five_eq_npow (x : ℝ) : x ^ (5 : ℝ) = x ^ (5 : ℕ) := by
  have h : (5 : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
  rw [h, Real.rpow_natCast]

private lemma example_3_1_bound_on_unit_interval {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ)
    (hle : ∀ δ ∈ Ici (0 : ℝ), u δ ^ (5 : ℝ) ≤ example31RHS u δ) :
    ∀ δ ∈ Icc (0 : ℝ) 1, u δ ≤ 15 := by
  rcases isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (hu_cont.mono Icc_subset_Ici_self) with ⟨δ₀, hδ₀, hmax⟩
  let M : ℝ := u δ₀
  have hM0 : 0 ≤ M := hu_nonneg δ₀ (Icc_subset_Ici_self hδ₀)
  suffices hM15 : M ≤ 15 from fun δ hδ ↦ (hmax hδ).trans hM15
  by_contra hlt
  push Not at hlt
  have hr_le : Real.sqrt δ₀ ≤ 1 := by
    calc
      Real.sqrt δ₀ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hδ₀.2
      _ = 1 := Real.sqrt_one
  have hI1 : (∫ θ in (0 : ℝ)..Real.sqrt δ₀, 2 * u θ) ≤ 2 * M := by
    have h1 : (∫ θ in (0 : ℝ)..Real.sqrt δ₀, 2 * u θ) ≤
        ∫ _ in (0 : ℝ)..Real.sqrt δ₀, 2 * M := by
      refine intervalIntegral.integral_mono_on (Real.sqrt_nonneg δ₀)
        ((continuousOn_const.mul hu_cont).mono
          Icc_subset_Ici_self |>.intervalIntegrable_of_Icc (Real.sqrt_nonneg δ₀))
        (continuousOn_const.intervalIntegrable_of_Icc (Real.sqrt_nonneg δ₀)) fun θ hθ ↦ ?_
      have huθ : u θ ≤ M := hmax ⟨hθ.1, hθ.2.trans hr_le⟩
      nlinarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    nlinarith [Real.sqrt_nonneg δ₀]
  have hcont_inner : ContinuousOn (fun ξ ↦ ξ * u ξ ^ (3 : ℝ)) (Ici 0) :=
    continuous_id.continuousOn.mul (hu_cont.rpow_const fun _ _ ↦ Or.inr (by norm_num))
  have hI2 : (∫ θ in (0 : ℝ)..Real.sqrt δ₀,
      3 * (u θ ^ (4 : ℝ) + ∫ ξ in (0 : ℝ)..θ, ξ * u ξ ^ (3 : ℝ)) ^ (1 / 4 : ℝ)) ≤
      3 * (M + 1) := by
    have hpt : ∀ θ ∈ Icc (0 : ℝ) (Real.sqrt δ₀),
        3 * (u θ ^ (4 : ℝ) + ∫ ξ in (0 : ℝ)..θ, ξ * u ξ ^ (3 : ℝ)) ^ (1 / 4 : ℝ) ≤
          3 * (M + 1) := fun θ hθ ↦ by
      have hθ1 : θ ≤ 1 := hθ.2.trans hr_le
      have hinner : (∫ ξ in (0 : ℝ)..θ, ξ * u ξ ^ (3 : ℝ)) ≤ M ^ (3 : ℕ) := by
        have h1 : (∫ ξ in (0 : ℝ)..θ, ξ * u ξ ^ (3 : ℝ)) ≤
            ∫ _ in (0 : ℝ)..θ, M ^ (3 : ℕ) := by
          refine intervalIntegral.integral_mono_on hθ.1
            ((hcont_inner.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hθ.1)
            (continuousOn_const.intervalIntegrable_of_Icc hθ.1) fun ξ hξ ↦ ?_
          have huξ0 := hu_nonneg ξ (mem_Ici.mpr hξ.1)
          have huξM : u ξ ≤ M := hmax ⟨hξ.1, hξ.2.trans hθ1⟩
          have hp3 : u ξ ^ (3 : ℝ) ≤ M ^ (3 : ℕ) := by
            rw [← rpow_three_eq_npow]
            exact Real.rpow_le_rpow huξ0 huξM (by norm_num)
          nlinarith [hξ.1, hξ.2.trans hθ1, Real.rpow_nonneg huξ0 (3 : ℝ)]
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        nlinarith [hθ.1, pow_nonneg hM0 3]
      have huθ0 := hu_nonneg θ (mem_Ici.mpr hθ.1)
      have huθM : u θ ≤ M := hmax ⟨hθ.1, hθ1⟩
      have huθ4 : u θ ^ (4 : ℝ) ≤ M ^ (4 : ℕ) := by
        rw [← rpow_four_eq_npow]
        exact Real.rpow_le_rpow huθ0 huθM (by norm_num)
      have hsum : u θ ^ (4 : ℝ) + ∫ ξ in (0 : ℝ)..θ, ξ * u ξ ^ (3 : ℝ) ≤
          (M + 1) ^ (4 : ℝ) := by
        rw [rpow_four_eq_npow (M + 1)]
        have hp4 : (M + 1) ^ (4 : ℕ) =
            M ^ (4 : ℕ) + 4 * M ^ (3 : ℕ) + 6 * M ^ (2 : ℕ) + 4 * M + 1 := by ring
        have hM3_ge1 : (1 : ℝ) ≤ M ^ (3 : ℕ) := by nlinarith
        linarith [show (0 : ℝ) ≤ M ^ (2 : ℕ) by positivity]
      have hnn : 0 ≤ u θ ^ (4 : ℝ) + ∫ ξ in (0 : ℝ)..θ, ξ * u ξ ^ (3 : ℝ) :=
        add_nonneg (Real.rpow_nonneg huθ0 _)
          (intervalIntegral.integral_nonneg hθ.1 fun ξ hξ ↦
            mul_nonneg hξ.1 (Real.rpow_nonneg (hu_nonneg ξ (mem_Ici.mpr hξ.1)) _))
      have hrpow_le : (u θ ^ (4 : ℝ) + ∫ ξ in (0 : ℝ)..θ, ξ * u ξ ^ (3 : ℝ)) ^ (1 / 4 : ℝ) ≤
          M + 1 := by
        calc
          (u θ ^ (4 : ℝ) + ∫ ξ in (0 : ℝ)..θ, ξ * u ξ ^ (3 : ℝ)) ^ (1 / 4 : ℝ) ≤
              ((M + 1) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hnn hsum (by norm_num)
          _ = M + 1 := by rw [← Real.rpow_mul (by linarith)]; norm_num
      linarith
    have hcont_g2 : ContinuousOn
        (fun θ ↦ 3 * (u θ ^ (4 : ℝ) + ∫ ξ in (0 : ℝ)..θ, ξ * u ξ ^ (3 : ℝ)) ^ (1 / 4 : ℝ))
        (Ici 0) :=
      continuousOn_const.mul
        (((hu_cont.rpow_const fun _ _ ↦ Or.inr (by norm_num)).add
          (continuousOn_primitive_Ici hcont_inner)).rpow_const fun _ _ ↦ Or.inr (by norm_num))
    have h1 := intervalIntegral.integral_mono_on (Real.sqrt_nonneg δ₀)
      ((hcont_g2.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (Real.sqrt_nonneg δ₀))
      (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) (Real.sqrt_nonneg δ₀)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    nlinarith [Real.sqrt_nonneg δ₀]
  have hmain := hle δ₀ (Icc_subset_Ici_self hδ₀)
  rw [example31RHS_def] at hmain
  have hbase_nn : 0 ≤ δ₀ + (∫ θ in (0 : ℝ)..Real.sqrt δ₀, 2 * u θ) +
      ∫ θ in (0 : ℝ)..Real.sqrt δ₀,
        3 * (u θ ^ (4 : ℝ) + ∫ ξ in (0 : ℝ)..θ, ξ * u ξ ^ (3 : ℝ)) ^ (1 / 4 : ℝ) := by
    refine add_nonneg (add_nonneg hδ₀.1 ?_) ?_
    · exact intervalIntegral.integral_nonneg (Real.sqrt_nonneg δ₀) fun θ hθ ↦
        mul_nonneg (by norm_num) (hu_nonneg θ (mem_Ici.mpr hθ.1))
    · refine intervalIntegral.integral_nonneg (Real.sqrt_nonneg δ₀) fun θ hθ ↦
        mul_nonneg (by norm_num) (Real.rpow_nonneg (add_nonneg
          (Real.rpow_nonneg (hu_nonneg θ (mem_Ici.mpr hθ.1)) _)
          (intervalIntegral.integral_nonneg hθ.1 fun ξ hξ ↦
            mul_nonneg hξ.1 (Real.rpow_nonneg (hu_nonneg ξ (mem_Ici.mpr hξ.1)) _))) _)
  have hM5 : M ^ (5 : ℕ) ≤ (5 * M + 4) ^ (3 : ℕ) := by
    rw [← rpow_five_eq_npow, ← rpow_three_eq_npow]
    exact hmain.trans (Real.rpow_le_rpow hbase_nn (by linarith [hδ₀.2]) (by norm_num))
  have hM2 : 15 ^ 2 ≤ M ^ 2 := by nlinarith
  have hM3 : 15 ^ 3 ≤ M ^ 3 := by nlinarith
  have hM4 : 15 * M ^ 3 ≤ M ^ 4 := by nlinarith
  have hM5_gt : 15 * M ^ 4 ≤ M ^ 5 := by nlinarith
  nlinarith

private lemma example_3_1_w_bound {u v : ℝ → ℝ} {S : ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ)
    (hv_ge1 : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ v δ) (hu_le_v : ∀ δ ∈ Ici (0 : ℝ), u δ ≤ v δ)
    (hv_deriv : ∀ δ ∈ Ici (0 : ℝ),
      HasDerivWithinAt v
        (1 + 2 * u δ +
          3 * (u δ ^ (4 : ℝ) + ∫ ξ in (0 : ℝ)..δ, ξ * u ξ ^ (3 : ℝ)) ^ (1 / 4 : ℝ))
        (Ici 0) δ) :
    ∀ δ ∈ Icc (0 : ℝ) S,
      (v δ) ^ (4 : ℝ) + (∫ ξ in (0 : ℝ)..δ, ξ * (v ξ) ^ (3 : ℝ)) ≤
        (v 0) ^ (4 : ℝ) * Real.exp (∫ s in (0 : ℝ)..δ, (24 + s)) +
          ∫ s in (0 : ℝ)..δ, (4 : ℝ) * Real.exp (∫ τ in s..δ, (24 + τ)) := by
  let g1 : ℝ → ℝ := fun θ ↦ 2 * u θ
  let g2 : ℝ → ℝ := fun θ ↦
    3 * (u θ ^ (4 : ℝ) + ∫ ξ in (0 : ℝ)..θ, ξ * u ξ ^ (3 : ℝ)) ^ (1 / 4 : ℝ)
  let w : ℝ → ℝ := fun δ ↦ (v δ) ^ (4 : ℝ) + ∫ ξ in (0 : ℝ)..δ, ξ * (v ξ) ^ (3 : ℝ)
  have hv_cont : ContinuousOn v (Ici 0) := fun x hx ↦ (hv_deriv x hx).continuousWithinAt
  have hcont_inner : ContinuousOn (fun ξ ↦ ξ * u ξ ^ (3 : ℝ)) (Ici 0) :=
    continuous_id.continuousOn.mul (hu_cont.rpow_const fun _ _ ↦ Or.inr (by norm_num))
  have hg2_cont : ContinuousOn g2 (Ici 0) :=
    continuousOn_const.mul
      (((hu_cont.rpow_const fun _ _ ↦ Or.inr (by norm_num)).add
        (continuousOn_primitive_Ici hcont_inner)).rpow_const fun _ _ ↦ Or.inr (by norm_num))
  have hw_deriv : ∀ δ ∈ Ici (0 : ℝ),
      HasDerivWithinAt w
        (4 * (v δ) ^ (3 : ℝ) * (1 + g1 δ + g2 δ) + δ * (v δ) ^ (3 : ℝ)) (Ici 0) δ :=
    fun δ hδ ↦ by
      have hv4 := hasDerivWithinAt_rpow_Ici (p := 4)
        ((hv_deriv δ hδ).congr_deriv (by dsimp [g1, g2]))
        (zero_lt_one.trans_le (hv_ge1 δ hδ))
      have hint_c : ContinuousOn (fun ξ ↦ ξ * (v ξ) ^ (3 : ℝ)) (Ici 0) :=
        continuous_id.continuousOn.mul (hv_cont.rpow_const fun _ _ ↦ Or.inr (by norm_num))
      have hi := hasDerivWithinAt_integral_comp_Ici hint_c contDiffOn_id (fun _ hx ↦ hx) hδ
      have hd_id : derivWithin id (Ici 0) δ = 1 :=
        (hasDerivWithinAt_id δ (Ici 0)).derivWithin (uniqueDiffOn_Ici 0 δ hδ)
      rw [hd_id, mul_one] at hi
      exact (hv4.add hi).congr_deriv (by dsimp [g1, g2]; norm_num)
  have hw_le_deriv : ∀ δ ∈ Icc (0 : ℝ) S,
      4 * (v δ) ^ (3 : ℝ) * (1 + g1 δ + g2 δ) + δ * (v δ) ^ (3 : ℝ) ≤ (24 + δ) * w δ + 4 :=
    fun δ hδ ↦ by
      have hδ0 : δ ∈ Ici (0 : ℝ) := mem_Ici.mpr hδ.1
      have hv1 := hv_ge1 δ hδ0
      have hv0 : 0 ≤ v δ := zero_le_one.trans hv1
      have hint_nn : 0 ≤ ∫ ξ in (0 : ℝ)..δ, ξ * (v ξ) ^ (3 : ℝ) :=
        intervalIntegral.integral_nonneg hδ.1 fun ξ hξ ↦
          mul_nonneg hξ.1 (Real.rpow_nonneg (zero_le_one.trans (hv_ge1 ξ (mem_Ici.mpr hξ.1))) _)
      have hv4_le_w : (v δ) ^ (4 : ℝ) ≤ w δ := by dsimp [w]; linarith
      have hv3_le_w : (v δ) ^ (3 : ℝ) ≤ w δ :=
        (Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)).trans hv4_le_w
      have hw1 : 1 ≤ w δ := (Real.one_le_rpow hv1 (by norm_num : (0 : ℝ) ≤ 4)).trans hv4_le_w
      have hg2_nn : 0 ≤ g2 δ :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (add_nonneg
          (Real.rpow_nonneg (hu_nonneg δ hδ0) _)
          (intervalIntegral.integral_nonneg hδ.1 fun ξ hξ ↦
            mul_nonneg hξ.1 (Real.rpow_nonneg (hu_nonneg ξ (mem_Ici.mpr hξ.1)) _))) _)
      have hg2_le : g2 δ ≤ 3 * (w δ) ^ (1 / 4 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ (by norm_num)) (by norm_num)
        · exact add_nonneg (Real.rpow_nonneg (hu_nonneg δ hδ0) _)
            (intervalIntegral.integral_nonneg hδ.1 fun ξ hξ ↦
              mul_nonneg hξ.1 (Real.rpow_nonneg (hu_nonneg ξ (mem_Ici.mpr hξ.1)) _))
        · have hu4 : u δ ^ (4 : ℝ) ≤ (v δ) ^ (4 : ℝ) :=
            Real.rpow_le_rpow (hu_nonneg δ hδ0) (hu_le_v δ hδ0) (by norm_num)
          have hint_le : (∫ ξ in (0 : ℝ)..δ, ξ * u ξ ^ (3 : ℝ)) ≤
              ∫ ξ in (0 : ℝ)..δ, ξ * (v ξ) ^ (3 : ℝ) := by
            refine intervalIntegral.integral_mono_on hδ.1
              ((hcont_inner.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hδ.1)
              (((continuous_id.continuousOn.mul
                (hv_cont.rpow_const fun _ _ ↦ Or.inr (by norm_num))).mono
                Icc_subset_Ici_self).intervalIntegrable_of_Icc hδ.1)
              fun ξ hξ ↦ mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (hu_nonneg ξ (mem_Ici.mpr hξ.1))
                  (hu_le_v ξ (mem_Ici.mpr hξ.1)) (by norm_num)) hξ.1
          dsimp [w]; linarith
      have hv3_g2 : (v δ) ^ (3 : ℝ) * g2 δ ≤ 3 * w δ := by
        calc
          (v δ) ^ (3 : ℝ) * g2 δ ≤ (w δ) ^ (3 / 4 : ℝ) * (3 * (w δ) ^ (1 / 4 : ℝ)) := by
            refine mul_le_mul ?_ hg2_le hg2_nn (Real.rpow_nonneg (zero_le_one.trans hw1) _)
            calc
              (v δ) ^ (3 : ℝ) = ((v δ) ^ (4 : ℝ)) ^ (3 / 4 : ℝ) := by
                rw [← Real.rpow_mul hv0]; norm_num
              _ ≤ (w δ) ^ (3 / 4 : ℝ) :=
                Real.rpow_le_rpow (Real.rpow_nonneg hv0 _) hv4_le_w (by norm_num)
          _ = 3 * ((w δ) ^ (3 / 4 : ℝ) * (w δ) ^ (1 / 4 : ℝ)) := by ring
          _ = 3 * (w δ) ^ ((3 / 4 : ℝ) + (1 / 4 : ℝ)) := by
            rw [← Real.rpow_add (zero_lt_one.trans_le hw1)]
          _ = 3 * w δ := by norm_num
      have hv3_g1 : (v δ) ^ (3 : ℝ) * g1 δ ≤ 2 * w δ := by
        have h31 : (3 : ℝ) + 1 = (4 : ℝ) := by norm_num
        calc
          (v δ) ^ (3 : ℝ) * g1 δ ≤ (v δ) ^ (3 : ℝ) * (2 * v δ) :=
            mul_le_mul_of_nonneg_left (by dsimp [g1]; linarith [hu_le_v δ hδ0])
              (Real.rpow_nonneg hv0 _)
          _ = 2 * ((v δ) ^ (3 : ℝ) * (v δ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = 2 * (v δ) ^ ((3 : ℝ) + 1) := by rw [← Real.rpow_add (zero_lt_one.trans_le hv1)]
          _ = 2 * (v δ) ^ (4 : ℝ) := by rw [h31]
          _ ≤ 2 * w δ := by linarith [hv4_le_w]
      have hδw : δ * (v δ) ^ (3 : ℝ) ≤ δ * w δ :=
        mul_le_mul_of_nonneg_left hv3_le_w hδ.1
      linarith
  have hw0 : w 0 = (v 0) ^ (4 : ℝ) := by simp [w]
  simpa only [hw0] using le_mul_exp_add_integral_of_hasDerivAt_le
    (fun x hx ↦ (hw_deriv x (Icc_subset_Ici_self hx)).continuousWithinAt.mono Icc_subset_Ici_self)
    (by
      have hv_c : ContinuousOn v (Icc 0 S) := hv_cont.mono Icc_subset_Ici_self
      have hg1_c : ContinuousOn g1 (Icc 0 S) :=
        (continuousOn_const.mul hu_cont).mono Icc_subset_Ici_self
      have hg2_c : ContinuousOn g2 (Icc 0 S) := hg2_cont.mono Icc_subset_Ici_self
      exact ((continuousOn_const.mul (hv_c.rpow_const fun _ _ ↦ Or.inr (by norm_num))).mul
        ((continuousOn_const.add hg1_c).add hg2_c)).add
        (continuous_id.continuousOn.mul (hv_c.rpow_const fun _ _ ↦ Or.inr (by norm_num))))
    (by fun_prop) (by fun_prop)
    (fun x hx ↦ by linarith [hx.1])
    (fun s hs ↦ (hw_deriv s (Ici_subset_Ici.mpr le_rfl hs.1.le)).hasDerivAt (Ici_mem_nhds hs.1))
    hw_le_deriv

/-- **Global non-blow-up for Example 3.1 (`\label{a1e1}`)**: any continuous nonnegative function
`u` on `[0, ∞)` satisfying `\label{a1e1}` is uniformly bounded on every compact interval
`[0, T]` (`0 ≤ T`), so no finite-time blow-up can occur. -/
theorem example_3_1_global_bound {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ)
    (hle : ∀ δ ∈ Ici (0 : ℝ), u δ ^ (5 : ℝ) ≤ example31RHS u δ)
    {T : ℝ} (_hT : 0 ≤ T) :
    ∃ B : ℝ, ∀ δ ∈ Icc (0 : ℝ) T, u δ ≤ B := by
  let S : ℝ := max T 1
  have hunit := example_3_1_bound_on_unit_interval hu_cont hu_nonneg hle
  let g1 : ℝ → ℝ := fun θ ↦ 2 * u θ
  let g2 : ℝ → ℝ := fun θ ↦
    3 * (u θ ^ (4 : ℝ) + ∫ ξ in (0 : ℝ)..θ, ξ * u ξ ^ (3 : ℝ)) ^ (1 / 4 : ℝ)
  have hcont_inner : ContinuousOn (fun ξ ↦ ξ * u ξ ^ (3 : ℝ)) (Ici 0) :=
    continuous_id.continuousOn.mul (hu_cont.rpow_const fun _ _ ↦ Or.inr (by norm_num))
  have hg1_cont : ContinuousOn g1 (Ici 0) := continuousOn_const.mul hu_cont
  have hg2_cont : ContinuousOn g2 (Ici 0) :=
    continuousOn_const.mul
      (((hu_cont.rpow_const fun _ _ ↦ Or.inr (by norm_num)).add
        (continuousOn_primitive_Ici hcont_inner)).rpow_const fun _ _ ↦ Or.inr (by norm_num))
  have hg1_nn : ∀ θ ∈ Ici (0 : ℝ), 0 ≤ g1 θ := fun θ hθ ↦
    mul_nonneg (by norm_num) (hu_nonneg θ hθ)
  have hg2_nn : ∀ θ ∈ Ici (0 : ℝ), 0 ≤ g2 θ := fun θ hθ ↦
    mul_nonneg (by norm_num) (Real.rpow_nonneg (add_nonneg
      (Real.rpow_nonneg (hu_nonneg θ hθ) _)
      (intervalIntegral.integral_nonneg hθ fun ξ hξ ↦
        mul_nonneg hξ.1 (Real.rpow_nonneg (hu_nonneg ξ (mem_Ici.mpr hξ.1)) _))) _)
  let C0 : ℝ := 15 + (∫ θ in (0 : ℝ)..1, g1 θ) + ∫ θ in (0 : ℝ)..1, g2 θ
  let v : ℝ → ℝ := fun δ ↦ C0 + δ + (∫ θ in (0 : ℝ)..δ, g1 θ) + ∫ θ in (0 : ℝ)..δ, g2 θ
  have hv_ge15 : ∀ δ ∈ Ici (0 : ℝ), 15 ≤ v δ := fun δ hδ ↦ by
    have h1 : 0 ≤ ∫ θ in (0 : ℝ)..1, g1 θ :=
      intervalIntegral.integral_nonneg zero_le_one fun θ hθ ↦ hg1_nn θ (mem_Ici.mpr hθ.1)
    have h2 : 0 ≤ ∫ θ in (0 : ℝ)..1, g2 θ :=
      intervalIntegral.integral_nonneg zero_le_one fun θ hθ ↦ hg2_nn θ (mem_Ici.mpr hθ.1)
    have h3 : 0 ≤ ∫ θ in (0 : ℝ)..δ, g1 θ :=
      intervalIntegral.integral_nonneg hδ fun θ hθ ↦ hg1_nn θ (mem_Ici.mpr hθ.1)
    have h4 : 0 ≤ ∫ θ in (0 : ℝ)..δ, g2 θ :=
      intervalIntegral.integral_nonneg hδ fun θ hθ ↦ hg2_nn θ (mem_Ici.mpr hθ.1)
    have hδ0 : (0 : ℝ) ≤ δ := hδ
    dsimp only [v, C0]; linarith [hδ0, h1, h2, h3, h4]
  have hv_ge1 : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ v δ :=
    fun δ hδ ↦ (by norm_num : (1 : ℝ) ≤ 15).trans (hv_ge15 δ hδ)
  have hu_le_v : ∀ δ ∈ Ici (0 : ℝ), u δ ≤ v δ := fun δ hδ ↦ by
    by_cases hδ1 : δ ≤ 1
    · exact (hunit δ ⟨hδ, hδ1⟩).trans (hv_ge15 δ hδ)
    · push Not at hδ1
      have hsqrt := example_3_1_hypothesis_violations.2.2 δ hδ1.le
      have hi1 := integral_le_integral_of_le (Real.sqrt_nonneg δ) hsqrt
        (hg1_cont.mono Icc_subset_Ici_self) (fun θ hθ ↦ hg1_nn θ (mem_Ici.mpr hθ.1))
      have hi2 := integral_le_integral_of_le (Real.sqrt_nonneg δ) hsqrt
        (hg2_cont.mono Icc_subset_Ici_self) (fun θ hθ ↦ hg2_nn θ (mem_Ici.mpr hθ.1))
      have hbase_nn : 0 ≤ δ + (∫ θ in (0 : ℝ)..Real.sqrt δ, g1 θ) +
          ∫ θ in (0 : ℝ)..Real.sqrt δ, g2 θ :=
        add_nonneg (add_nonneg hδ
          (intervalIntegral.integral_nonneg (Real.sqrt_nonneg δ) fun θ hθ ↦
            hg1_nn θ (mem_Ici.mpr hθ.1)))
          (intervalIntegral.integral_nonneg (Real.sqrt_nonneg δ) fun θ hθ ↦
            hg2_nn θ (mem_Ici.mpr hθ.1))
      have hbase_le_v : δ + (∫ θ in (0 : ℝ)..Real.sqrt δ, g1 θ) +
          (∫ θ in (0 : ℝ)..Real.sqrt δ, g2 θ) ≤ v δ := by
        have h1 : 0 ≤ ∫ θ in (0 : ℝ)..1, g1 θ :=
          intervalIntegral.integral_nonneg zero_le_one fun θ hθ ↦ hg1_nn θ (mem_Ici.mpr hθ.1)
        have h2 : 0 ≤ ∫ θ in (0 : ℝ)..1, g2 θ :=
          intervalIntegral.integral_nonneg zero_le_one fun θ hθ ↦ hg2_nn θ (mem_Ici.mpr hθ.1)
        dsimp only [v, C0]; linarith [hi1, hi2, h1, h2]
      have hu5 := hle δ hδ
      rw [example31RHS_def] at hu5
      have hu_rpow : u δ ≤ (v δ) ^ (3 / 5 : ℝ) := by
        calc
          u δ = (u δ ^ (5 : ℝ)) ^ (1 / 5 : ℝ) := by
            rw [← Real.rpow_mul (hu_nonneg δ hδ)]; norm_num
          _ ≤ ((v δ) ^ (3 : ℝ)) ^ (1 / 5 : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (hu_nonneg δ hδ) _)
              (hu5.trans (Real.rpow_le_rpow hbase_nn hbase_le_v (by norm_num))) (by norm_num)
          _ = (v δ) ^ (3 / 5 : ℝ) := by
            rw [← Real.rpow_mul (zero_le_one.trans (hv_ge1 δ hδ))]; norm_num
      exact hu_rpow.trans (Real.rpow_le_self_of_one_le (hv_ge1 δ hδ) (by norm_num))
  have hv_deriv : ∀ δ ∈ Ici (0 : ℝ), HasDerivWithinAt v (1 + g1 δ + g2 δ) (Ici 0) δ :=
    fun δ hδ ↦ by
      have h1 := hasDerivWithinAt_integral_comp_Ici hg1_cont contDiffOn_id (fun _ hx ↦ hx) hδ
      have h2 := hasDerivWithinAt_integral_comp_Ici hg2_cont contDiffOn_id (fun _ hx ↦ hx) hδ
      have hd_id : derivWithin id (Ici 0) δ = 1 :=
        (hasDerivWithinAt_id δ (Ici 0)).derivWithin (uniqueDiffOn_Ici 0 δ hδ)
      rw [hd_id, mul_one] at h1 h2
      have hres := (((hasDerivWithinAt_const δ (Ici 0) C0).add
        (hasDerivWithinAt_id δ (Ici 0))).add h1).add h2
      exact hres.congr_deriv (by dsimp [id]; ring)
  have hw := example_3_1_w_bound (S := S) hu_cont hu_nonneg hv_ge1 hu_le_v hv_deriv
  refine ⟨(v 0) ^ (4 : ℝ) * Real.exp (∫ s in (0 : ℝ)..S, (24 + s)) +
      ∫ s in (0 : ℝ)..S, (4 : ℝ) * Real.exp (∫ τ in s..S, (24 + τ)), fun δ hδ ↦ ?_⟩
  have hδS : δ ∈ Icc (0 : ℝ) S := ⟨hδ.1, hδ.2.trans (le_max_left T 1)⟩
  have hu_w : u δ ≤ (v δ) ^ (4 : ℝ) + ∫ ξ in (0 : ℝ)..δ, ξ * (v ξ) ^ (3 : ℝ) := by
    have hv1 := hv_ge1 δ (mem_Ici.mpr hδ.1)
    have hv4 : v δ ≤ (v δ) ^ (4 : ℝ) := by
      calc
        v δ = (v δ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (v δ) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
    have hint : 0 ≤ ∫ ξ in (0 : ℝ)..δ, ξ * (v ξ) ^ (3 : ℝ) :=
      intervalIntegral.integral_nonneg hδ.1 fun ξ hξ ↦
        mul_nonneg hξ.1 (Real.rpow_nonneg (zero_le_one.trans (hv_ge1 ξ (mem_Ici.mpr hξ.1))) _)
    exact (hu_le_v δ (mem_Ici.mpr hδ.1)).trans (by linarith)
  have h_exp1 : Real.exp (∫ s in (0 : ℝ)..δ, (24 + s)) ≤
      Real.exp (∫ s in (0 : ℝ)..S, (24 + s)) :=
    Real.exp_le_exp.mpr (integral_le_integral_of_le hδ.1 hδS.2
      (Continuous.continuousOn (by fun_prop)) (fun s hs ↦ by linarith [hs.1]))
  have hv0_nn : 0 ≤ (v 0) ^ (4 : ℝ) :=
    Real.rpow_nonneg (zero_le_one.trans (hv_ge1 0 self_mem_Ici)) _
  have h_tail := exp_tail_integral_bound (b := fun s ↦ 24 + s) (g := fun _ ↦ (4 : ℝ))
    (by fun_prop) (by fun_prop) (fun s hs ↦ by linarith [hs.1]) (fun _ _ ↦ by norm_num)
    hδ.1 hδS.2
  calc
    u δ ≤ (v δ) ^ (4 : ℝ) + ∫ ξ in (0 : ℝ)..δ, ξ * (v ξ) ^ (3 : ℝ) := hu_w
    _ ≤ (v 0) ^ (4 : ℝ) * Real.exp (∫ s in (0 : ℝ)..δ, (24 + s)) +
          ∫ s in (0 : ℝ)..δ, (4 : ℝ) * Real.exp (∫ τ in s..δ, (24 + τ)) := hw δ hδS
    _ ≤ (v 0) ^ (4 : ℝ) * Real.exp (∫ s in (0 : ℝ)..S, (24 + s)) +
          ∫ s in (0 : ℝ)..S, (4 : ℝ) * Real.exp (∫ τ in s..S, (24 + τ)) := by
      nlinarith

end Example31

end

end Papers.arxiv_2310_06053
