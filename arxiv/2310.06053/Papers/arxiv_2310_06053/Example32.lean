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
# Application Example 3.2 (`arxiv-2310.06053` Section 3)

Formalizes Example 3.2 (`\label{a2e1}`–`\label{a2e3}`), including:
- Exact closed-form evaluation of the explicit upper-bound integral in `\label{a2e3}`.
- Verification that on `[0, 1)`, the delay function `f(δ) = δ^{1/3}` violates the standing
  hypothesis `f(δ) ≤ δ` of Theorem 2.6, while `δ^{1/3} ≤ δ` holds for all `δ ≥ 1`.
- Unconditional global non-blow-up bound on `[0, ∞)` for any continuous nonnegative solution of
  `\label{a2e1}` (cf. Figure `im2.jpg`).

## Main declarations
- `Papers.«arxiv-2310.06053».example32RHS`, `Papers.«arxiv-2310.06053».example32Bound`
- `Papers.«arxiv-2310.06053».example_3_2_bound_integral_eval`
- `Papers.«arxiv-2310.06053».example_3_2_hypothesis_violation`
- `Papers.«arxiv-2310.06053».example_3_2_global_bound`

## Source correspondence
- `Retarded_Integral_Inequalities_NRK.tex`, `arXiv:2310.06053v1`,
  Section 3, Example 3.2 (`\label{a2e1}`–`\label{a2e3}` and Figure `im2.jpg`).
-/

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2310_06053

public section

/-! ### Example 3.2 (`\label{a2e1}`–`\label{a2e3}`) -/

section Example32

/-- Right-hand side of the nonlinear retarded integral inequality `\label{a2e1}` in Example 3.2. -/
@[expose] noncomputable def example32RHS (u : ℝ → ℝ) (δ : ℝ) : ℝ :=
  1 + 2 * δ + (∫ θ in (0 : ℝ)..δ ^ (1 / 3 : ℝ), (2 * u θ + θ)) +
    ∫ θ in (0 : ℝ)..δ ^ (1 / 3 : ℝ),
      (5 * (u θ ^ (3 : ℝ) + ∫ ξ in (0 : ℝ)..θ, (7 * u ξ ^ (2 : ℝ) + ξ)) ^ (1 / 3 : ℝ) + θ)

/-- Closed-form upper-bound function in `\label{a2e3}` of Example 3.2. -/
@[expose] noncomputable def example32Bound (δ : ℝ) : ℝ :=
  (Real.exp (7 * δ ^ (1 / 3 : ℝ)) +
    3 * (-7 * δ ^ (1 / 3 : ℝ) + 22 * Real.exp (7 * δ ^ (1 / 3 : ℝ)) - 22) / 49) ^ (1 / 3 : ℝ)

theorem example32RHS_def (u : ℝ → ℝ) (δ : ℝ) :
    example32RHS u δ =
      1 + 2 * δ + (∫ θ in (0 : ℝ)..δ ^ (1 / 3 : ℝ), (2 * u θ + θ)) +
        ∫ θ in (0 : ℝ)..δ ^ (1 / 3 : ℝ),
          (5 * (u θ ^ (3 : ℝ) + ∫ ξ in (0 : ℝ)..θ, (7 * u ξ ^ (2 : ℝ) + ξ)) ^ (1 / 3 : ℝ) + θ) :=
  rfl

theorem example32Bound_def (δ : ℝ) :
    example32Bound δ =
      (Real.exp (7 * δ ^ (1 / 3 : ℝ)) +
        3 * (-7 * δ ^ (1 / 3 : ℝ) + 22 * Real.exp (7 * δ ^ (1 / 3 : ℝ)) - 22) / 49) ^ (1 / 3 : ℝ) :=
  rfl

/-- Closed-form integral evaluation in `\label{a2e3}`:
`(exp (7 * δ^{1/3}) + ∫ ξ in 0..δ^{1/3}, (9 + 3 * ξ) * exp (7 * (δ^{1/3} - ξ))) ^ (1 / 3) =
  example32Bound δ`. -/
theorem example_3_2_bound_integral_eval {δ : ℝ} (_hδ : 0 ≤ δ) :
    (Real.exp (7 * δ ^ (1 / 3 : ℝ)) +
      ∫ ξ in (0 : ℝ)..δ ^ (1 / 3 : ℝ), (9 + 3 * ξ) * Real.exp (7 * (δ ^ (1 / 3 : ℝ) - ξ))) ^
      (1 / 3 : ℝ) = example32Bound δ := by
  let r : ℝ := δ ^ (1 / 3 : ℝ)
  let G : ℝ → ℝ := fun ξ ↦ -((3 * ξ / 7 + 66 / 49) * Real.exp (7 * (r - ξ)))
  have hG : ∀ ξ ∈ uIcc (0 : ℝ) r,
      HasDerivAt G ((9 + 3 * ξ) * Real.exp (7 * (r - ξ))) ξ := fun ξ _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 3 * x / 7 + 66 / 49) (3 / 7) ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul (3 : ℝ) |>.div_const (7 : ℝ)).add_const (66 / 49)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (7 * (r - x)))
        (Real.exp (7 * (r - ξ)) * (-7)) ξ := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 7 * (r - x)) (-7) ξ := by
        simpa using ((hasDerivAt_const ξ r).sub (hasDerivAt_id ξ)).const_mul (7 : ℝ)
      exact hlin.exp
    exact ((h1.mul h2).neg).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun ξ ↦ (9 + 3 * ξ) * Real.exp (7 * (r - ξ))) volume 0 r :=
    Continuous.intervalIntegrable (by fun_prop) 0 r
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
  rw [example32Bound_def, show δ ^ (1 / 3 : ℝ) = r from rfl, hftc]
  congr 1
  simp only [G, sub_self, mul_zero, zero_div, Real.exp_zero, mul_one, zero_add]
  ring

/-- In Example 3.2, `f(δ) = δ^{1/3}` violates `f(δ) ≤ δ` at `δ = 1 / 8`, whereas `δ^{1/3} ≤ δ`
for all `δ ≥ 1`. -/
theorem example_3_2_hypothesis_violation :
    (1 / 8 : ℝ) < (1 / 8 : ℝ) ^ (1 / 3 : ℝ) ∧ ∀ δ : ℝ, 1 ≤ δ → δ ^ (1 / 3 : ℝ) ≤ δ := by
  refine ⟨?_, fun δ hδ ↦ Real.rpow_le_self_of_one_le hδ (by norm_num)⟩
  have hcube : (1 / 8 : ℝ) ^ (1 / 3 : ℝ) = 1 / 2 := by
    rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  linarith

private lemma continuousOn_primitive_Ici' {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    ContinuousOn (fun t ↦ ∫ ξ in (0 : ℝ)..t, g ξ) (Ici 0) := fun _ hx ↦
  (hasDerivWithinAt_integral_comp_Ici hg contDiffOn_id (fun _ hy ↦ hy) hx).continuousWithinAt

private lemma integral_le_integral_of_le' {f : ℝ → ℝ} {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc 0 b)) (hf_nn : ∀ x ∈ Icc 0 b, 0 ≤ f x) :
    ∫ x in (0 : ℝ)..a, f x ≤ ∫ x in (0 : ℝ)..b, f x := by
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((hf.mono (Icc_subset_Icc_right hab)).intervalIntegrable_of_Icc (μ := volume) ha0)
    ((hf.mono (Icc_subset_Icc_left ha0)).intervalIntegrable_of_Icc (μ := volume) hab)
  have htail : 0 ≤ ∫ x in a..b, f x :=
    intervalIntegral.integral_nonneg hab fun x hx ↦ hf_nn x ⟨ha0.trans hx.1, hx.2⟩
  linarith

private lemma continuousOn_tail_exp_kernel' {b g : ℝ → ℝ} {t S : ℝ}
    (hb : Continuous b) (hg : Continuous g) :
    ContinuousOn (fun s ↦ g s * Real.exp (∫ τ in s..t, b τ)) (Icc 0 S) := by
  have hprim : ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, b τ) (Ici 0) :=
    continuousOn_primitive_Ici' hb.continuousOn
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

private lemma exp_tail_integral_bound' {b g : ℝ → ℝ} {δ S : ℝ}
    (hb : Continuous b) (hg : Continuous g) (hb_nn : ∀ s ∈ Icc (0 : ℝ) S, 0 ≤ b s)
    (hg_nn : ∀ s ∈ Icc (0 : ℝ) S, 0 ≤ g s) (hδ0 : 0 ≤ δ) (hδS : δ ≤ S) :
    ∫ s in (0 : ℝ)..δ, g s * Real.exp (∫ τ in s..δ, b τ) ≤
      ∫ s in (0 : ℝ)..S, g s * Real.exp (∫ τ in s..S, b τ) := by
  have hker_δ : ContinuousOn (fun s ↦ g s * Real.exp (∫ τ in s..δ, b τ)) (Icc 0 S) :=
    continuousOn_tail_exp_kernel' hb hg
  have hker_S : ContinuousOn (fun s ↦ g s * Real.exp (∫ τ in s..S, b τ)) (Icc 0 S) :=
    continuousOn_tail_exp_kernel' hb hg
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
  have h2 := integral_le_integral_of_le' hδ0 hδS hker_S
    (fun s hs ↦ mul_nonneg (hg_nn s hs) (Real.exp_pos _).le)
  exact h1.trans h2

private lemma rpow_two_eq_npow (x : ℝ) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by
  have h : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h, Real.rpow_natCast]

private lemma rpow_three_eq_npow' (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) := by
  have h : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [h, Real.rpow_natCast]

private lemma example_3_2_bound_on_unit_interval {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ)
    (hle : ∀ δ ∈ Ici (0 : ℝ), u δ ^ (3 : ℝ) ≤ example32RHS u δ) :
    ∀ δ ∈ Icc (0 : ℝ) 1, u δ ≤ 15 := by
  rcases isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (hu_cont.mono Icc_subset_Ici_self) with ⟨δ₀, hδ₀, hmax⟩
  let M : ℝ := u δ₀
  have hM0 : 0 ≤ M := hu_nonneg δ₀ (Icc_subset_Ici_self hδ₀)
  suffices hM15 : M ≤ 15 from fun δ hδ ↦ (hmax hδ).trans hM15
  by_contra hlt
  push Not at hlt
  have hr0 : 0 ≤ δ₀ ^ (1 / 3 : ℝ) := Real.rpow_nonneg hδ₀.1 _
  have hr1 : δ₀ ^ (1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hδ₀.1 hδ₀.2 (by norm_num)
  have hcont_inner : ContinuousOn (fun ξ ↦ 7 * u ξ ^ (2 : ℝ) + ξ) (Ici 0) :=
    (continuousOn_const.mul (hu_cont.rpow_const fun _ _ ↦ Or.inr (by norm_num))).add
      continuous_id.continuousOn
  have hI1 : (∫ θ in (0 : ℝ)..δ₀ ^ (1 / 3 : ℝ), (2 * u θ + θ)) ≤ 2 * M + 1 := by
    have h1 : (∫ θ in (0 : ℝ)..δ₀ ^ (1 / 3 : ℝ), (2 * u θ + θ)) ≤
        ∫ _ in (0 : ℝ)..δ₀ ^ (1 / 3 : ℝ), (2 * M + 1) := by
      refine intervalIntegral.integral_mono_on hr0
        (((continuousOn_const.mul hu_cont).add continuous_id.continuousOn).mono
          Icc_subset_Ici_self |>.intervalIntegrable_of_Icc hr0)
        (continuousOn_const.intervalIntegrable_of_Icc hr0) fun θ hθ ↦ ?_
      have huθ : u θ ≤ M := hmax ⟨hθ.1, hθ.2.trans hr1⟩
      have hθle : θ ≤ 1 := hθ.2.trans hr1
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    nlinarith
  have hI2 : (∫ θ in (0 : ℝ)..δ₀ ^ (1 / 3 : ℝ),
      (5 * (u θ ^ (3 : ℝ) + ∫ ξ in (0 : ℝ)..θ, (7 * u ξ ^ (2 : ℝ) + ξ)) ^ (1 / 3 : ℝ) + θ)) ≤
      5 * (2 * M + 2) + 1 := by
    have hpt : ∀ θ ∈ Icc (0 : ℝ) (δ₀ ^ (1 / 3 : ℝ)),
        5 * (u θ ^ (3 : ℝ) + ∫ ξ in (0 : ℝ)..θ, (7 * u ξ ^ (2 : ℝ) + ξ)) ^ (1 / 3 : ℝ) + θ ≤
          5 * (2 * M + 2) + 1 := fun θ hθ ↦ by
      have hθ1 : θ ≤ 1 := hθ.2.trans hr1
      have hinner : (∫ ξ in (0 : ℝ)..θ, (7 * u ξ ^ (2 : ℝ) + ξ)) ≤ 7 * M ^ (2 : ℕ) + 1 := by
        have h1 : (∫ ξ in (0 : ℝ)..θ, (7 * u ξ ^ (2 : ℝ) + ξ)) ≤
            ∫ _ in (0 : ℝ)..θ, (7 * M ^ (2 : ℕ) + 1) := by
          refine intervalIntegral.integral_mono_on hθ.1
            ((hcont_inner.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hθ.1)
            (continuousOn_const.intervalIntegrable_of_Icc hθ.1) fun ξ hξ ↦ ?_
          have huξ0 := hu_nonneg ξ (mem_Ici.mpr hξ.1)
          have huξM : u ξ ≤ M := hmax ⟨hξ.1, hξ.2.trans hθ1⟩
          have hp2 : u ξ ^ (2 : ℝ) ≤ M ^ (2 : ℕ) := by
            rw [← rpow_two_eq_npow]
            exact Real.rpow_le_rpow huξ0 huξM (by norm_num)
          linarith [hξ.2.trans hθ1]
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        nlinarith [hθ.1, pow_nonneg hM0 2]
      have huθ0 := hu_nonneg θ (mem_Ici.mpr hθ.1)
      have huθM : u θ ≤ M := hmax ⟨hθ.1, hθ1⟩
      have huθ3 : u θ ^ (3 : ℝ) ≤ M ^ (3 : ℕ) := by
        rw [← rpow_three_eq_npow']
        exact Real.rpow_le_rpow huθ0 huθM (by norm_num)
      have hsum : u θ ^ (3 : ℝ) + ∫ ξ in (0 : ℝ)..θ, (7 * u ξ ^ (2 : ℝ) + ξ) ≤
          (2 * M + 2) ^ (3 : ℝ) := by
        rw [rpow_three_eq_npow' (2 * M + 2)]
        have hp3 : (2 * M + 2) ^ (3 : ℕ) =
            8 * M ^ (3 : ℕ) + 24 * M ^ (2 : ℕ) + 24 * M + 8 := by ring
        have hM3_ge1 : (1 : ℝ) ≤ M ^ (3 : ℕ) := by nlinarith
        linarith [show (0 : ℝ) ≤ M ^ (2 : ℕ) by positivity]
      have hnn : 0 ≤ u θ ^ (3 : ℝ) + ∫ ξ in (0 : ℝ)..θ, (7 * u ξ ^ (2 : ℝ) + ξ) :=
        add_nonneg (Real.rpow_nonneg huθ0 _)
          (intervalIntegral.integral_nonneg hθ.1 fun ξ hξ ↦
            add_nonneg (mul_nonneg (by norm_num)
              (Real.rpow_nonneg (hu_nonneg ξ (mem_Ici.mpr hξ.1)) _)) hξ.1)
      have hrpow_le : (u θ ^ (3 : ℝ) + ∫ ξ in (0 : ℝ)..θ, (7 * u ξ ^ (2 : ℝ) + ξ)) ^ (1 / 3 : ℝ) ≤
          2 * M + 2 := by
        calc
          (u θ ^ (3 : ℝ) + ∫ ξ in (0 : ℝ)..θ, (7 * u ξ ^ (2 : ℝ) + ξ)) ^ (1 / 3 : ℝ) ≤
              ((2 * M + 2) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow hnn hsum (by norm_num)
          _ = 2 * M + 2 := by rw [← Real.rpow_mul (by linarith)]; norm_num
      linarith
    have hcont_g2 : ContinuousOn
        (fun θ ↦ 5 * (u θ ^ (3 : ℝ) + ∫ ξ in (0 : ℝ)..θ, (7 * u ξ ^ (2 : ℝ) + ξ)) ^ (1 / 3 : ℝ) +
          θ) (Ici 0) :=
      (continuousOn_const.mul
        (((hu_cont.rpow_const fun _ _ ↦ Or.inr (by norm_num)).add
          (continuousOn_primitive_Ici' hcont_inner)).rpow_const
          fun _ _ ↦ Or.inr (by norm_num))).add continuous_id.continuousOn
    have h1 := intervalIntegral.integral_mono_on hr0
      ((hcont_g2.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr0)
      (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hr0) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    nlinarith
  have hmain := hle δ₀ (Icc_subset_Ici_self hδ₀)
  rw [example32RHS_def] at hmain
  have hM3 : M ^ (3 : ℕ) ≤ 12 * M + 15 := by
    rw [← rpow_three_eq_npow']
    exact hmain.trans (by linarith [hδ₀.2])
  have hM2 : 15 ^ 2 ≤ M ^ 2 := by nlinarith
  have hM3_gt : 15 * M ^ 2 ≤ M ^ 3 := by nlinarith
  nlinarith

private lemma example_3_2_w_bound {u v : ℝ → ℝ} {S : ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ)
    (hv_ge1 : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ v δ) (hu3_le_v : ∀ δ ∈ Ici (0 : ℝ), u δ ^ (3 : ℝ) ≤ v δ)
    (hv_deriv : ∀ δ ∈ Ici (0 : ℝ),
      HasDerivWithinAt v
        (2 + (2 * u δ + δ) +
          (5 * (u δ ^ (3 : ℝ) + ∫ ξ in (0 : ℝ)..δ, (7 * u ξ ^ (2 : ℝ) + ξ)) ^ (1 / 3 : ℝ) + δ))
        (Ici 0) δ) :
    ∀ δ ∈ Icc (0 : ℝ) S,
      v δ + (∫ ξ in (0 : ℝ)..δ, (7 * (v ξ) ^ (2 / 3 : ℝ) + ξ)) ≤
        v 0 * Real.exp (∫ _ in (0 : ℝ)..δ, (7 : ℝ)) +
          ∫ s in (0 : ℝ)..δ, (9 + 3 * s) * Real.exp (∫ _ in s..δ, (7 : ℝ)) := by
  let g1 : ℝ → ℝ := fun θ ↦ 2 * u θ + θ
  let g2 : ℝ → ℝ := fun θ ↦
    5 * (u θ ^ (3 : ℝ) + ∫ ξ in (0 : ℝ)..θ, (7 * u ξ ^ (2 : ℝ) + ξ)) ^ (1 / 3 : ℝ) + θ
  let w : ℝ → ℝ := fun δ ↦ v δ + ∫ ξ in (0 : ℝ)..δ, (7 * (v ξ) ^ (2 / 3 : ℝ) + ξ)
  have hv_cont : ContinuousOn v (Ici 0) := fun x hx ↦ (hv_deriv x hx).continuousWithinAt
  have hcont_inner : ContinuousOn (fun ξ ↦ 7 * u ξ ^ (2 : ℝ) + ξ) (Ici 0) :=
    (continuousOn_const.mul (hu_cont.rpow_const fun _ _ ↦ Or.inr (by norm_num))).add
      continuous_id.continuousOn
  have hg2_cont : ContinuousOn g2 (Ici 0) :=
    (continuousOn_const.mul
      (((hu_cont.rpow_const fun _ _ ↦ Or.inr (by norm_num)).add
        (continuousOn_primitive_Ici' hcont_inner)).rpow_const
        fun _ _ ↦ Or.inr (by norm_num))).add continuous_id.continuousOn
  have hw_deriv : ∀ δ ∈ Ici (0 : ℝ),
      HasDerivWithinAt w (2 + g1 δ + g2 δ + (7 * (v δ) ^ (2 / 3 : ℝ) + δ)) (Ici 0) δ :=
    fun δ hδ ↦ by
      have hint_c : ContinuousOn (fun ξ ↦ 7 * (v ξ) ^ (2 / 3 : ℝ) + ξ) (Ici 0) :=
        (continuousOn_const.mul (hv_cont.rpow_const fun _ _ ↦ Or.inr (by norm_num))).add
          continuous_id.continuousOn
      have hi := hasDerivWithinAt_integral_comp_Ici hint_c contDiffOn_id (fun _ hx ↦ hx) hδ
      have hd_id : derivWithin id (Ici 0) δ = 1 :=
        (hasDerivWithinAt_id δ (Ici 0)).derivWithin (uniqueDiffOn_Ici 0 δ hδ)
      rw [hd_id, mul_one] at hi
      exact ((hv_deriv δ hδ).congr_deriv (by dsimp [g1, g2])).add hi
  have hw_le_deriv : ∀ δ ∈ Icc (0 : ℝ) S,
      2 + g1 δ + g2 δ + (7 * (v δ) ^ (2 / 3 : ℝ) + δ) ≤ 7 * w δ + (9 + 3 * δ) :=
    fun δ hδ ↦ by
      have hδ0 : δ ∈ Ici (0 : ℝ) := mem_Ici.mpr hδ.1
      have hv0 : 0 ≤ v δ := zero_le_one.trans (hv_ge1 δ hδ0)
      have hint_nn : 0 ≤ ∫ ξ in (0 : ℝ)..δ, (7 * (v ξ) ^ (2 / 3 : ℝ) + ξ) :=
        intervalIntegral.integral_nonneg hδ.1 fun ξ hξ ↦
          add_nonneg (mul_nonneg (by norm_num)
            (Real.rpow_nonneg (zero_le_one.trans (hv_ge1 ξ (mem_Ici.mpr hξ.1))) _)) hξ.1
      have hv_le_w : v δ ≤ w δ := by dsimp [w]; linarith
      have hw0 : 0 ≤ w δ := hv0.trans hv_le_w
      have hu_le_v13 : u δ ≤ (v δ) ^ (1 / 3 : ℝ) := by
        calc
          u δ = (u δ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_mul (hu_nonneg δ hδ0)]; norm_num
          _ ≤ (v δ) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (hu_nonneg δ hδ0) _) (hu3_le_v δ hδ0) (by norm_num)
      have hv13_le : (v δ) ^ (1 / 3 : ℝ) ≤ (1 / 3 : ℝ) * v δ + 2 / 3 := by
        have h := rpow_inv_le_zeta1_zeta2 hv0 (by norm_num : (1 : ℝ) ≤ 3) zero_lt_one
        rw [zeta1_one, zeta2_one] at h; linarith
      have hv23_le : (v δ) ^ (2 / 3 : ℝ) ≤ (2 / 3 : ℝ) * v δ + 1 / 3 := by
        have h := rpow_div_le_zeta3_zeta4 hv0 (by norm_num : (0 : ℝ) ≤ 2)
          (by norm_num : (2 : ℝ) ≤ 3) (by norm_num) zero_lt_one
        rw [zeta3_one, zeta4_one] at h; linarith
      have hw13_le : (w δ) ^ (1 / 3 : ℝ) ≤ (1 / 3 : ℝ) * w δ + 2 / 3 := by
        have h := rpow_inv_le_zeta1_zeta2 hw0 (by norm_num : (1 : ℝ) ≤ 3) zero_lt_one
        rw [zeta1_one, zeta2_one] at h; linarith
      have hg2_le : g2 δ ≤ (5 / 3 : ℝ) * w δ + 10 / 3 + δ := by
        have hbase_le_w : u δ ^ (3 : ℝ) + ∫ ξ in (0 : ℝ)..δ, (7 * u ξ ^ (2 : ℝ) + ξ) ≤ w δ := by
          have hint_le : (∫ ξ in (0 : ℝ)..δ, (7 * u ξ ^ (2 : ℝ) + ξ)) ≤
              ∫ ξ in (0 : ℝ)..δ, (7 * (v ξ) ^ (2 / 3 : ℝ) + ξ) := by
            refine intervalIntegral.integral_mono_on hδ.1
              ((hcont_inner.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hδ.1)
              ((((continuousOn_const.mul (hv_cont.rpow_const fun _ _ ↦ Or.inr (by norm_num))).add
                continuous_id.continuousOn).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
                hδ.1) fun ξ hξ ↦ ?_
            have huξ2 : u ξ ^ (2 : ℝ) ≤ (v ξ) ^ (2 / 3 : ℝ) := by
              calc
                u ξ ^ (2 : ℝ) = (u ξ ^ (3 : ℝ)) ^ (2 / 3 : ℝ) := by
                  rw [← Real.rpow_mul (hu_nonneg ξ (mem_Ici.mpr hξ.1))]; norm_num
                _ ≤ (v ξ) ^ (2 / 3 : ℝ) :=
                  Real.rpow_le_rpow (Real.rpow_nonneg (hu_nonneg ξ (mem_Ici.mpr hξ.1)) _)
                    (hu3_le_v ξ (mem_Ici.mpr hξ.1)) (by norm_num)
            linarith
          dsimp [w]; linarith [hu3_le_v δ hδ0]
        have hbase_nn : 0 ≤ u δ ^ (3 : ℝ) + ∫ ξ in (0 : ℝ)..δ, (7 * u ξ ^ (2 : ℝ) + ξ) :=
          add_nonneg (Real.rpow_nonneg (hu_nonneg δ hδ0) _)
            (intervalIntegral.integral_nonneg hδ.1 fun ξ hξ ↦
              add_nonneg (mul_nonneg (by norm_num)
                (Real.rpow_nonneg (hu_nonneg ξ (mem_Ici.mpr hξ.1)) _)) hξ.1)
        have hrpow_w :
            (u δ ^ (3 : ℝ) + ∫ ξ in (0 : ℝ)..δ, (7 * u ξ ^ (2 : ℝ) + ξ)) ^ (1 / 3 : ℝ) ≤
              (w δ) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hbase_nn hbase_le_w (by norm_num)
        dsimp [g2]; linarith
      dsimp [g1]; linarith
  have hw0_eq : w 0 = v 0 := by simp [w]
  simpa only [hw0_eq] using le_mul_exp_add_integral_of_hasDerivAt_le
    (fun x hx ↦ (hw_deriv x (Icc_subset_Ici_self hx)).continuousWithinAt.mono Icc_subset_Ici_self)
    (by
      have hg1_c : ContinuousOn g1 (Icc 0 S) :=
        ((continuousOn_const.mul hu_cont).add continuous_id.continuousOn).mono Icc_subset_Ici_self
      have hg2_c : ContinuousOn g2 (Icc 0 S) := hg2_cont.mono Icc_subset_Ici_self
      have hv_c : ContinuousOn v (Icc 0 S) := hv_cont.mono Icc_subset_Ici_self
      exact (((continuousOn_const.add hg1_c).add hg2_c).add
        ((continuousOn_const.mul (hv_c.rpow_const fun _ _ ↦ Or.inr (by norm_num))).add
          continuous_id.continuousOn)))
    (by fun_prop) (by fun_prop)
    (fun _ _ ↦ by norm_num)
    (fun s hs ↦ (hw_deriv s (Ici_subset_Ici.mpr le_rfl hs.1.le)).hasDerivAt (Ici_mem_nhds hs.1))
    hw_le_deriv

/-- **Global non-blow-up for Example 3.2 (`\label{a2e1}`)**: any continuous nonnegative function
`u` on `[0, ∞)` satisfying `\label{a2e1}` is uniformly bounded on every compact interval
`[0, T]` (`0 ≤ T`), so no finite-time blow-up can occur (cf. Figure `im2.jpg`). -/
theorem example_3_2_global_bound {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ)
    (hle : ∀ δ ∈ Ici (0 : ℝ), u δ ^ (3 : ℝ) ≤ example32RHS u δ)
    {T : ℝ} (_hT : 0 ≤ T) :
    ∃ B : ℝ, ∀ δ ∈ Icc (0 : ℝ) T, u δ ≤ B := by
  let S : ℝ := max T 1
  have hunit := example_3_2_bound_on_unit_interval hu_cont hu_nonneg hle
  let g1 : ℝ → ℝ := fun θ ↦ 2 * u θ + θ
  let g2 : ℝ → ℝ := fun θ ↦
    5 * (u θ ^ (3 : ℝ) + ∫ ξ in (0 : ℝ)..θ, (7 * u ξ ^ (2 : ℝ) + ξ)) ^ (1 / 3 : ℝ) + θ
  have hcont_inner : ContinuousOn (fun ξ ↦ 7 * u ξ ^ (2 : ℝ) + ξ) (Ici 0) :=
    (continuousOn_const.mul (hu_cont.rpow_const fun _ _ ↦ Or.inr (by norm_num))).add
      continuous_id.continuousOn
  have hg1_cont : ContinuousOn g1 (Ici 0) :=
    (continuousOn_const.mul hu_cont).add continuous_id.continuousOn
  have hg2_cont : ContinuousOn g2 (Ici 0) :=
    (continuousOn_const.mul
      (((hu_cont.rpow_const fun _ _ ↦ Or.inr (by norm_num)).add
        (continuousOn_primitive_Ici' hcont_inner)).rpow_const
        fun _ _ ↦ Or.inr (by norm_num))).add continuous_id.continuousOn
  have hg1_nn : ∀ θ ∈ Ici (0 : ℝ), 0 ≤ g1 θ := fun θ hθ ↦
    add_nonneg (mul_nonneg (by norm_num) (hu_nonneg θ hθ)) hθ
  have hg2_nn : ∀ θ ∈ Ici (0 : ℝ), 0 ≤ g2 θ := fun θ hθ ↦
    add_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (add_nonneg
      (Real.rpow_nonneg (hu_nonneg θ hθ) _)
      (intervalIntegral.integral_nonneg hθ fun ξ hξ ↦
        add_nonneg (mul_nonneg (by norm_num)
          (Real.rpow_nonneg (hu_nonneg ξ (mem_Ici.mpr hξ.1)) _)) hξ.1)) _)) hθ
  let C0 : ℝ := 15 ^ 3 + (∫ θ in (0 : ℝ)..1, g1 θ) + ∫ θ in (0 : ℝ)..1, g2 θ
  let v : ℝ → ℝ := fun δ ↦ C0 + 2 * δ + (∫ θ in (0 : ℝ)..δ, g1 θ) + ∫ θ in (0 : ℝ)..δ, g2 θ
  have hv_ge3375 : ∀ δ ∈ Ici (0 : ℝ), 15 ^ (3 : ℕ) ≤ v δ := fun δ hδ ↦ by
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
    fun δ hδ ↦ (by norm_num : (1 : ℝ) ≤ 15 ^ (3 : ℕ)).trans (hv_ge3375 δ hδ)
  have hu3_le_v : ∀ δ ∈ Ici (0 : ℝ), u δ ^ (3 : ℝ) ≤ v δ := fun δ hδ ↦ by
    by_cases hδ1 : δ ≤ 1
    · have hu3 : u δ ^ (3 : ℝ) ≤ 15 ^ (3 : ℕ) := by
        rw [← rpow_three_eq_npow']
        exact Real.rpow_le_rpow (hu_nonneg δ hδ) (hunit δ ⟨hδ, hδ1⟩) (by norm_num)
      exact hu3.trans (hv_ge3375 δ hδ)
    · push Not at hδ1
      have hr_le := example_3_2_hypothesis_violation.2 δ hδ1.le
      have hr0 : 0 ≤ δ ^ (1 / 3 : ℝ) := Real.rpow_nonneg hδ _
      have hi1 := integral_le_integral_of_le' hr0 hr_le
        (hg1_cont.mono Icc_subset_Ici_self) (fun θ hθ ↦ hg1_nn θ (mem_Ici.mpr hθ.1))
      have hi2 := integral_le_integral_of_le' hr0 hr_le
        (hg2_cont.mono Icc_subset_Ici_self) (fun θ hθ ↦ hg2_nn θ (mem_Ici.mpr hθ.1))
      have h1 : 0 ≤ ∫ θ in (0 : ℝ)..1, g1 θ :=
        intervalIntegral.integral_nonneg zero_le_one fun θ hθ ↦ hg1_nn θ (mem_Ici.mpr hθ.1)
      have h2 : 0 ≤ ∫ θ in (0 : ℝ)..1, g2 θ :=
        intervalIntegral.integral_nonneg zero_le_one fun θ hθ ↦ hg2_nn θ (mem_Ici.mpr hθ.1)
      refine (hle δ hδ).trans ?_
      rw [example32RHS_def]
      dsimp only [v, C0]; linarith [hi1, hi2, h1, h2]
  have hv_deriv : ∀ δ ∈ Ici (0 : ℝ), HasDerivWithinAt v (2 + g1 δ + g2 δ) (Ici 0) δ :=
    fun δ hδ ↦ by
      have h1 := hasDerivWithinAt_integral_comp_Ici hg1_cont contDiffOn_id (fun _ hx ↦ hx) hδ
      have h2 := hasDerivWithinAt_integral_comp_Ici hg2_cont contDiffOn_id (fun _ hx ↦ hx) hδ
      have hd_id : derivWithin id (Ici 0) δ = 1 :=
        (hasDerivWithinAt_id δ (Ici 0)).derivWithin (uniqueDiffOn_Ici 0 δ hδ)
      rw [hd_id, mul_one] at h1 h2
      have hlin : HasDerivWithinAt (fun x : ℝ ↦ C0 + 2 * x) 2 (Ici 0) δ :=
        ((hasDerivWithinAt_const δ (Ici 0) C0).add
          ((hasDerivWithinAt_id δ (Ici 0)).const_mul (2 : ℝ))).congr_deriv (by ring)
      exact ((hlin.add h1).add h2).congr_deriv (by dsimp [id])
  have hw := example_3_2_w_bound (S := S) hu_cont hu_nonneg hv_ge1 hu3_le_v hv_deriv
  refine ⟨v 0 * Real.exp (∫ _ in (0 : ℝ)..S, (7 : ℝ)) +
      ∫ s in (0 : ℝ)..S, (9 + 3 * s) * Real.exp (∫ _ in s..S, (7 : ℝ)), fun δ hδ ↦ ?_⟩
  have hδS : δ ∈ Icc (0 : ℝ) S := ⟨hδ.1, hδ.2.trans (le_max_left T 1)⟩
  have hu_w : u δ ≤ v δ + ∫ ξ in (0 : ℝ)..δ, (7 * (v ξ) ^ (2 / 3 : ℝ) + ξ) := by
    have hint : 0 ≤ ∫ ξ in (0 : ℝ)..δ, (7 * (v ξ) ^ (2 / 3 : ℝ) + ξ) :=
      intervalIntegral.integral_nonneg hδ.1 fun ξ hξ ↦
        add_nonneg (mul_nonneg (by norm_num)
          (Real.rpow_nonneg (zero_le_one.trans (hv_ge1 ξ (mem_Ici.mpr hξ.1))) _)) hξ.1
    by_cases hu1 : 1 ≤ u δ
    · have hu3 : u δ ≤ u δ ^ (3 : ℝ) := by
        calc
          u δ = (u δ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ u δ ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
      exact hu3.trans ((hu3_le_v δ (mem_Ici.mpr hδ.1)).trans (by linarith))
    · push Not at hu1
      exact hu1.le.trans (by linarith [hv_ge1 δ (mem_Ici.mpr hδ.1)])
  have h_exp1 : Real.exp (∫ _ in (0 : ℝ)..δ, (7 : ℝ)) ≤
      Real.exp (∫ _ in (0 : ℝ)..S, (7 : ℝ)) :=
    Real.exp_le_exp.mpr (integral_le_integral_of_le' hδ.1 hδS.2
      continuousOn_const (fun _ _ ↦ by norm_num))
  have hv0_nn : 0 ≤ v 0 := zero_le_one.trans (hv_ge1 0 self_mem_Ici)
  have h_tail := exp_tail_integral_bound' (b := fun _ ↦ (7 : ℝ)) (g := fun s ↦ 9 + 3 * s)
    (by fun_prop) (by fun_prop) (fun _ _ ↦ by norm_num) (fun s hs ↦ by linarith [hs.1])
    hδ.1 hδS.2
  calc
    u δ ≤ v δ + ∫ ξ in (0 : ℝ)..δ, (7 * (v ξ) ^ (2 / 3 : ℝ) + ξ) := hu_w
    _ ≤ v 0 * Real.exp (∫ _ in (0 : ℝ)..δ, (7 : ℝ)) +
          ∫ s in (0 : ℝ)..δ, (9 + 3 * s) * Real.exp (∫ _ in s..δ, (7 : ℝ)) := hw δ hδS
    _ ≤ v 0 * Real.exp (∫ _ in (0 : ℝ)..S, (7 : ℝ)) +
          ∫ s in (0 : ℝ)..S, (9 + 3 * s) * Real.exp (∫ _ in s..S, (7 : ℝ)) := by
      nlinarith

end Example32

end

end Papers.arxiv_2310_06053
