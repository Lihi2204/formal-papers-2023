/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Favorov, "Generalized Fourier
   quasicrystals and almost periodic sets", arXiv:2308.07585v1,
   https://arxiv.org/abs/2308.07585. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Papers.arxiv_2308_07585.Defs

import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue

/-!
# Complex Strip Almost Periodicity and Bohr's Exponential Representation

Complex-analytic almost periodicity results on horizontal strips used in Section 3 of
S. Yu. Favorov, *"Generalized Fourier quasicrystals and almost periodic sets"*
(`arXiv:2308.07585v1`):

1. **Strip Phragmén–Lindelöf bound (`bounded_on_strip_of_exp_growth`)**:
   a function holomorphic on an open horizontal strip `{z : ℂ | a < z.im ∧ z.im < b}`, continuous
   on its closure, bounded by `M ≥ 0` on both boundary lines `z.im = a` and `z.im = b`, and
   satisfying an exponential growth bound `‖g z‖ ≤ C₁ * Real.exp (C₂ * |z.re|)` on the closed
   strip is uniformly bounded by `M` throughout the closed strip.
2. **Hadamard three-lines & line-to-strip almost periodicity
   (`isStripAlmostPeriodic_of_bounded_and_line`)**:
   a holomorphic function on `openStrip a b` that is uniformly bounded on every closed substrip
   `[α, β] ⊂ (a, b)` and Bohr almost periodic on a single horizontal line `y = y₀ ∈ (a, b)` is
   almost periodic on the entire strip `openStrip a b` (Levitan, *Almost Periodic Functions*,
   Theorem 1.2.3).
3. **Algebraic and exponential closure of entire almost periodic functions**:
   `IsEntireAlmostPeriodic.add`, `IsEntireAlmostPeriodic.mul`,
   `IsEntireAlmostPeriodic.const_smul`, and `IsEntireAlmostPeriodic.cexp`.
4. **Bohr's exponential representation (`bohr_exp_representation`)**:
   every Bohr almost periodic function `u : ℝ → ℂ` uniformly bounded away from zero admits a
   representation `u x = Complex.exp (h x + Complex.I * ω * x)` with `ω : ℝ` and `h : ℝ → ℂ`
   Bohr almost periodic (Levitan, *Almost Periodic Functions*, Theorem 2.7.1).

## Main declarations

* `Papers.arxiv_2308_07585.bounded_on_strip_of_exp_growth`.
* `Papers.arxiv_2308_07585.isStripAlmostPeriodic_of_bounded_and_line`.
* `Papers.arxiv_2308_07585.IsEntireAlmostPeriodic.add`,
  `Papers.arxiv_2308_07585.IsEntireAlmostPeriodic.mul`,
  `Papers.arxiv_2308_07585.IsEntireAlmostPeriodic.const_smul`,
  `Papers.arxiv_2308_07585.IsEntireAlmostPeriodic.cexp`.
* `Papers.arxiv_2308_07585.bohr_exp_representation`.

## Source correspondence

* `main.tex` (`arXiv:2308.07585v1`, `main.tex:519-522,547-550`): strip Phragmén–Lindelöf
  boundedness, Hadamard three-lines line-to-strip almost periodicity (Levitan 1953, Theorem 1.2.3),
  and Bohr's exponential representation (Levitan 1953, Theorem 2.7.1).

## Formalization Notes

None.
-/

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2308_07585

private lemma closure_preimage_im_Ioo {a b : ℝ} (hab : a < b) :
    closure (Complex.im ⁻¹' Ioo a b) = Complex.im ⁻¹' Icc a b := by
  have hopen : IsOpenMap Complex.im := by
    convert Complex.imCLM.isOpenMap fun y : ℝ ↦ ⟨(y : ℂ) * Complex.I, by simp⟩
    ext z
    simp
  rw [← hopen.preimage_closure_eq_closure_preimage Complex.continuous_im, closure_Ioo hab.ne]

private lemma diffContOnCl_strip_of_differentiableOn {a b : ℝ} (hab : a < b) {g : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ g (Complex.im ⁻¹' Ioo a b))
    (hcont : ContinuousOn g (Complex.im ⁻¹' Icc a b)) :
    DiffContOnCl ℂ g (Complex.im ⁻¹' Ioo a b) :=
  ⟨hdiff, by rwa [closure_preimage_im_Ioo hab]⟩

public section

/-! ### Section 1: Strip Phragmén–Lindelöf Principle -/

/-- **Strip Phragmén–Lindelöf principle**: if `a < b` and `g : ℂ → ℂ` is holomorphic on the open
strip `{z : ℂ | a < z.im ∧ z.im < b}`, continuous on its closure (`DiffContOnCl`), satisfies
`‖g z‖ ≤ C₁ * Real.exp (C₂ * |z.re|)` on `{z : ℂ | a ≤ z.im ∧ z.im ≤ b}` for some `C₁, C₂ ≥ 0`,
and satisfies `‖g (x + a * I)‖ ≤ M` and `‖g (x + b * I)‖ ≤ M` for all `x : ℝ` with `0 ≤ M`, then
`‖g z‖ ≤ M` on the entire closed strip `{z : ℂ | a ≤ z.im ∧ z.im ≤ b}`. -/
theorem bounded_on_strip_of_exp_growth {a b M : ℝ} (hab : a < b) {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (Complex.im ⁻¹' Ioo a b))
    (hgrowth : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ z : ℂ, a ≤ z.im → z.im ≤ b → ‖g z‖ ≤ C₁ * Real.exp (C₂ * |z.re|))
    (hbd : (∀ x : ℝ, ‖g ((x : ℂ) + (a : ℂ) * Complex.I)‖ ≤ M) ∧
      (∀ x : ℝ, ‖g ((x : ℂ) + (b : ℂ) * Complex.I)‖ ≤ M))
    (hM : 0 ≤ M) :
    ∀ z : ℂ, a ≤ z.im → z.im ≤ b → ‖g z‖ ≤ M := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hle⟩ := hgrowth
  have hπ : 0 < Real.pi / (b - a) := div_pos Real.pi_pos (sub_pos.2 hab)
  let c : ℝ := Real.pi / (b - a) / 2
  have hc0 : 0 < c := half_pos hπ
  have hc_lt : c < Real.pi / (b - a) := half_lt_self hπ
  let B : ℝ := C₂ / c
  have hB0 : 0 ≤ B := div_nonneg hC₂ hc0.le
  have hO : g =O[comap (_root_.abs ∘ Complex.re) atTop ⊓ 𝓟 (Complex.im ⁻¹' Ioo a b)]
      fun z ↦ Real.exp (B * Real.exp (c * |z.re|)) := by
    refine (Asymptotics.IsBigOWith.of_bound (c := C₁) ?_).isBigO
    refine eventually_inf_principal.2 (Eventually.of_forall fun z hz ↦ ?_)
    have h1 : ‖g z‖ ≤ C₁ * Real.exp (C₂ * |z.re|) := hle z hz.1.le hz.2.le
    have h2 : c * |z.re| ≤ Real.exp (c * |z.re|) := by
      linarith [Real.add_one_le_exp (c * |z.re|)]
    have h3 : C₂ * |z.re| ≤ B * Real.exp (c * |z.re|) := by
      calc C₂ * |z.re|
          = B * (c * |z.re|) := by dsimp [B]; field_simp [hc0.ne']
        _ ≤ B * Real.exp (c * |z.re|) := mul_le_mul_of_nonneg_left h2 hB0
    have hexp : Real.exp (C₂ * |z.re|) ≤ Real.exp (B * Real.exp (c * |z.re|)) :=
      Real.exp_le_exp.2 h3
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact h1.trans (mul_le_mul_of_nonneg_left hexp hC₁)
  intro z hza hzb
  have hpl : ‖g z‖ ≤ max M 0 := by
    refine PhragmenLindelof.horizontal_strip hg ⟨c, hc_lt, B, hO⟩ ?_ ?_ hza hzb
    · intro w hw
      have hweq : w = (w.re : ℂ) + (a : ℂ) * Complex.I := by
        rw [← hw, Complex.re_add_im w]
      rw [hweq]
      exact (hbd.1 w.re).trans (le_max_left M 0)
    · intro w hw
      have hweq : w = (w.re : ℂ) + (b : ℂ) * Complex.I := by
        rw [← hw, Complex.re_add_im w]
      rw [hweq]
      exact (hbd.2 w.re).trans (le_max_left M 0)
  rwa [max_eq_left hM] at hpl

end

/-! ### Section 2: Hadamard Three-Lines and Line-to-Strip Almost Periodicity -/

private lemma hadamard_three_lines_horizontal {u v M₀ M₁ B : ℝ} (huv : u < v)
    (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hB : 0 ≤ B) {G : ℂ → ℂ}
    (hG : DiffContOnCl ℂ G (Complex.im ⁻¹' Ioo u v))
    (hG_strip : ∀ z : ℂ, u ≤ z.im → z.im ≤ v → ‖G z‖ ≤ B)
    (hG_u : ∀ x : ℝ, ‖G ((x : ℂ) + (u : ℂ) * Complex.I)‖ ≤ M₀)
    (hG_v : ∀ x : ℝ, ‖G ((x : ℂ) + (v : ℂ) * Complex.I)‖ ≤ M₁) :
    ∀ x : ℝ, ∀ y ∈ Icc u v,
      ‖G ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        M₀ ^ ((v - y) / (v - u)) * M₁ ^ ((y - u) / (v - u)) := by
  have huv_pos : 0 < v - u := sub_pos.2 huv
  let μ : ℝ := Real.log (M₁ / M₀) / (v - u)
  let mult : ℂ → ℂ := fun w ↦
    Complex.exp ((Complex.I * (μ : ℂ)) * (w - (u : ℂ) * Complex.I))
  let Φ : ℂ → ℂ := fun w ↦ mult w * G w
  have hΦ_norm : ∀ w : ℂ, ‖Φ w‖ = Real.exp (-μ * (w.im - u)) * ‖G w‖ := by
    intro w
    have hre : ((Complex.I * (μ : ℂ)) * (w - (u : ℂ) * Complex.I)).re = -μ * (w.im - u) := by
      simp [Complex.mul_re]
    rw [norm_mul, Complex.norm_exp, hre]
  have hΦ_diff : DiffContOnCl ℂ Φ (Complex.im ⁻¹' Ioo u v) := by
    have hmult_diff : Differentiable ℂ mult := by
      dsimp [mult]
      fun_prop
    have hG_cont : ContinuousOn G (Complex.im ⁻¹' Icc u v) := by
      have hc := hG.2
      rwa [closure_preimage_im_Ioo huv] at hc
    exact diffContOnCl_strip_of_differentiableOn huv
      (hmult_diff.differentiableOn.mul hG.1) (hmult_diff.continuous.continuousOn.mul hG_cont)
  have hΦ_growth : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ w : ℂ, u ≤ w.im → w.im ≤ v → ‖Φ w‖ ≤ C₁ * Real.exp (C₂ * |w.re|) := by
    refine ⟨Real.exp (|μ| * (v - u)) * B, 0, by positivity, le_rfl, fun w hwu hwv ↦ ?_⟩
    rw [hΦ_norm, zero_mul, Real.exp_zero, mul_one]
    have hlin : -μ * (w.im - u) ≤ |μ| * (v - u) := by
      calc -μ * (w.im - u)
          ≤ |-μ * (w.im - u)| := le_abs_self _
        _ = |μ| * |w.im - u| := by rw [abs_mul, abs_neg]
        _ = |μ| * (w.im - u) := by rw [abs_of_nonneg (sub_nonneg.2 hwu)]
        _ ≤ |μ| * (v - u) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    exact mul_le_mul (Real.exp_le_exp.2 hlin) (hG_strip w hwu hwv) (norm_nonneg _)
      (Real.exp_pos _).le
  have hΦ_u : ∀ x : ℝ, ‖Φ ((x : ℂ) + (u : ℂ) * Complex.I)‖ ≤ M₀ := by
    intro x
    rw [hΦ_norm]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add,
      sub_self, mul_zero, Real.exp_zero, one_mul]
    exact hG_u x
  have hΦ_v : ∀ x : ℝ, ‖Φ ((x : ℂ) + (v : ℂ) * Complex.I)‖ ≤ M₀ := by
    intro x
    rw [hΦ_norm]
    have him : ((x : ℂ) + (v : ℂ) * Complex.I).im = v := by simp
    have hexp_eq : -μ * (v - u) = Real.log (M₀ / M₁) := by
      have h1 : -μ * (v - u) = -Real.log (M₁ / M₀) := by
        dsimp [μ]
        field_simp [huv_pos.ne']
      rw [h1, ← Real.log_inv, inv_div]
    rw [him, hexp_eq, Real.exp_log (div_pos hM₀ hM₁)]
    calc (M₀ / M₁) * ‖G ((x : ℂ) + (v : ℂ) * Complex.I)‖
        ≤ (M₀ / M₁) * M₁ := mul_le_mul_of_nonneg_left (hG_v x) (div_pos hM₀ hM₁).le
      _ = M₀ := by field_simp [hM₁.ne']
  intro x y hy
  let w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hwim : w.im = y := by simp [w]
  have hpl : ‖Φ w‖ ≤ M₀ :=
    bounded_on_strip_of_exp_growth huv hΦ_diff hΦ_growth ⟨hΦ_u, hΦ_v⟩ hM₀.le w
      (hwim ▸ hy.1) (hwim ▸ hy.2)
  rw [hΦ_norm, hwim] at hpl
  have hmul : ‖G w‖ ≤ M₀ * Real.exp (μ * (y - u)) := by
    have h1 := mul_le_mul_of_nonneg_left hpl (Real.exp_pos (μ * (y - u))).le
    rw [← mul_assoc, ← Real.exp_add] at h1
    have hzero : μ * (y - u) + -μ * (y - u) = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul, mul_comm] at h1
    exact h1
  have hrpow : M₀ * Real.exp (μ * (y - u)) =
      M₀ ^ ((v - y) / (v - u)) * M₁ ^ ((y - u) / (v - u)) := by
    rw [Real.rpow_def_of_pos hM₀, Real.rpow_def_of_pos hM₁, ← Real.exp_add]
    have hlog_eq : Real.log M₀ + μ * (y - u) =
        Real.log M₀ * ((v - y) / (v - u)) + Real.log M₁ * ((y - u) / (v - u)) := by
      dsimp [μ]
      rw [Real.log_div hM₁.ne' hM₀.ne']
      field_simp [huv_pos.ne']
      ring
    calc M₀ * Real.exp (μ * (y - u))
        = Real.exp (Real.log M₀) * Real.exp (μ * (y - u)) := by rw [Real.exp_log hM₀]
      _ = Real.exp (Real.log M₀ + μ * (y - u)) := (Real.exp_add _ _).symm
      _ = Real.exp (Real.log M₀ * ((v - y) / (v - u)) +
            Real.log M₁ * ((y - u) / (v - u))) := by rw [hlog_eq]
  exact hmul.trans_eq hrpow

private lemma exists_substrip_margins {a b : EReal} {α β y₀ : ℝ}
    (haα : a < (α : EReal)) (hβb : (β : EReal) < b)
    (hy₀a : a < (y₀ : EReal)) (hy₀b : (y₀ : EReal) < b) :
    ∃ y₁ y₂ : ℝ, a < (y₁ : EReal) ∧ y₁ < min α y₀ ∧
      max β y₀ < y₂ ∧ (y₂ : EReal) < b := by
  have hy₁ : ∃ y₁ : ℝ, a < (y₁ : EReal) ∧ y₁ < min α y₀ := by
    cases a using EReal.rec with
    | bot => exact ⟨min α y₀ - 1, EReal.bot_lt_coe _, by linarith⟩
    | coe a' =>
      have ha' : a' < min α y₀ := lt_min (EReal.coe_lt_coe_iff.1 haα) (EReal.coe_lt_coe_iff.1 hy₀a)
      exact ⟨(a' + min α y₀) / 2, EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
    | top => exact absurd hy₀a (not_lt_of_ge le_top)
  have hy₂ : ∃ y₂ : ℝ, max β y₀ < y₂ ∧ (y₂ : EReal) < b := by
    cases b using EReal.rec with
    | bot => exact absurd hy₀b (not_lt_of_ge bot_le)
    | coe b' =>
      have hb' : max β y₀ < b' := max_lt (EReal.coe_lt_coe_iff.1 hβb) (EReal.coe_lt_coe_iff.1 hy₀b)
      exact ⟨(max β y₀ + b') / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    | top => exact ⟨max β y₀ + 1, by linarith, EReal.coe_lt_top _⟩
  obtain ⟨y₁, h1a, h1b⟩ := hy₁
  obtain ⟨y₂, h2a, h2b⟩ := hy₂
  exact ⟨y₁, y₂, h1a, h1b, h2a, h2b⟩

private lemma rpow_interp_mono {δ M θ₀ θ : ℝ} (hδ₀ : 0 < δ) (hδM : δ ≤ M)
    (hθ : θ₀ ≤ θ) :
    δ ^ θ * M ^ (1 - θ) ≤ δ ^ θ₀ * M ^ (1 - θ₀) := by
  have hM₀ : 0 < M := lt_of_lt_of_le hδ₀ hδM
  have hratio_pos : 0 < δ / M := div_pos hδ₀ hM₀
  have hratio_le : δ / M ≤ 1 := (div_le_one hM₀).2 hδM
  have hrew : ∀ t : ℝ, δ ^ t * M ^ (1 - t) = (δ / M) ^ t * M := fun t ↦ by
    rw [Real.rpow_def_of_pos hδ₀, Real.rpow_def_of_pos hM₀, Real.rpow_def_of_pos hratio_pos,
      ← Real.exp_add]
    have hlog_eq : Real.log δ * t + Real.log M * (1 - t) = Real.log (δ / M) * t + Real.log M := by
      rw [Real.log_div hδ₀.ne' hM₀.ne']
      ring
    calc Real.exp (Real.log δ * t + Real.log M * (1 - t))
        = Real.exp (Real.log (δ / M) * t + Real.log M) := by rw [hlog_eq]
      _ = Real.exp (Real.log (δ / M) * t) * Real.exp (Real.log M) := Real.exp_add _ _
      _ = Real.exp (Real.log (δ / M) * t) * M := by rw [Real.exp_log hM₀]
  rw [hrew θ, hrew θ₀]
  refine mul_le_mul_of_nonneg_right ?_ hM₀.le
  exact Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le hθ

public section

/-- **Hadamard three-lines line-to-strip almost periodicity** (Levitan, *Almost Periodic
Functions*, Theorem 1.2.3): if `F : ℂ → ℂ` is holomorphic on `openStrip a b`, uniformly bounded on
every closed horizontal substrip `[α, β] ⊂ (a, b)`, and Bohr almost periodic along a single
horizontal line `y = y₀ ∈ (a, b)`, then `F` is almost periodic on the entire strip `openStrip a b`.
-/
theorem isStripAlmostPeriodic_of_bounded_and_line {a b : EReal} {F : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F (openStrip a b))
    (hbdd : ∀ α β : ℝ, a < (α : EReal) → (β : EReal) < b → α ≤ β →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ∀ y ∈ Icc α β, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M)
    {y₀ : ℝ} (hy₀a : a < (y₀ : EReal)) (hy₀b : (y₀ : EReal) < b)
    (hap₀ : IsAlmostPeriodic (fun x : ℝ ↦ F ((x : ℂ) + (y₀ : ℂ) * Complex.I))) :
    IsStripAlmostPeriodic a b F := by
  refine ⟨hdiff.continuousOn, fun α β haα hβb hαβ ε hε ↦ ?_⟩
  obtain ⟨y₁, y₂, hay₁, hy₁_lt, hy₂_gt, hy₂b⟩ := exists_substrip_margins haα hβb hy₀a hy₀b
  have hy₁_lt_α : y₁ < α := hy₁_lt.trans_le (min_le_left α y₀)
  have hy₁_lt_y₀ : y₁ < y₀ := hy₁_lt.trans_le (min_le_right α y₀)
  have hβ_lt_y₂ : β < y₂ := (le_max_left β y₀).trans_lt hy₂_gt
  have hy₀_lt_y₂ : y₀ < y₂ := (le_max_right β y₀).trans_lt hy₂_gt
  obtain ⟨M₀, _, hM₀⟩ := hbdd y₁ y₂ hay₁ hy₂b (hy₁_lt_y₀.trans hy₀_lt_y₂).le
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have h2M_pos : 0 < 2 * M := by linarith
  have hF_bd : ∀ z : ℂ, y₁ ≤ z.im → z.im ≤ y₂ → ‖F z‖ ≤ M := by
    intro z hzy₁ hzy₂
    have hzeq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    rw [hzeq]
    exact (hM₀ z.re (y := z.im) ⟨hzy₁, hzy₂⟩).trans (le_max_left M₀ 1)
  let θ₀ : ℝ := min ((α - y₁) / (y₀ - y₁)) ((y₂ - β) / (y₂ - y₀))
  have hθ₀_pos : 0 < θ₀ :=
    lt_min (div_pos (sub_pos.2 hy₁_lt_α) (sub_pos.2 hy₁_lt_y₀))
      (div_pos (sub_pos.2 hβ_lt_y₂) (sub_pos.2 hy₀_lt_y₂))
  let ε₀ : ℝ := min (2 * M) (((ε / 2) / (2 * M) ^ (1 - θ₀)) ^ (1 / θ₀))
  have hε₀_pos : 0 < ε₀ :=
    lt_min h2M_pos (Real.rpow_pos_of_pos
      (div_pos (half_pos hε) (Real.rpow_pos_of_pos h2M_pos (1 - θ₀))) (1 / θ₀))
  have hε₀_le_2M : ε₀ ≤ 2 * M := min_le_left _ _
  have hε₀_bound : ε₀ ^ θ₀ * (2 * M) ^ (1 - θ₀) ≤ ε / 2 := by
    have hrpow : ε₀ ^ θ₀ ≤ (ε / 2) / (2 * M) ^ (1 - θ₀) := by
      calc ε₀ ^ θ₀
          ≤ (((ε / 2) / (2 * M) ^ (1 - θ₀)) ^ (1 / θ₀)) ^ θ₀ :=
            Real.rpow_le_rpow hε₀_pos.le (min_le_right _ _) hθ₀_pos.le
        _ = (ε / 2) / (2 * M) ^ (1 - θ₀) := by
            rw [← Real.rpow_mul (div_pos (half_pos hε)
              (Real.rpow_pos_of_pos h2M_pos (1 - θ₀))).le, one_div_mul_cancel hθ₀_pos.ne',
              Real.rpow_one]
    calc ε₀ ^ θ₀ * (2 * M) ^ (1 - θ₀)
        ≤ ((ε / 2) / (2 * M) ^ (1 - θ₀)) * (2 * M) ^ (1 - θ₀) :=
          mul_le_mul_of_nonneg_right hrpow (Real.rpow_pos_of_pos h2M_pos (1 - θ₀)).le
      _ = ε / 2 := div_mul_cancel₀ _ (Real.rpow_pos_of_pos h2M_pos (1 - θ₀)).ne'
  refine (hap₀.2 ε₀ hε₀_pos).mono fun τ hτ ↦ ?_
  let G : ℂ → ℂ := fun w ↦ F (w + (τ : ℂ)) - F w
  have hG_strip_sub : ∀ {u v : ℝ}, y₁ ≤ u → v ≤ y₂ → u < v →
      DiffContOnCl ℂ G (Complex.im ⁻¹' Ioo u v) := by
    intro u v hu hv huv
    have hsub : Complex.im ⁻¹' Icc u v ⊆ openStrip a b := by
      intro w hw
      rw [mem_openStrip_iff]
      have h1 : (y₁ : EReal) ≤ (w.im : EReal) := EReal.coe_le_coe_iff.2 (hu.trans hw.1)
      have h2 : (w.im : EReal) ≤ (y₂ : EReal) := EReal.coe_le_coe_iff.2 (hw.2.trans hv)
      exact ⟨hay₁.trans_le h1, h2.trans_lt hy₂b⟩
    have hshift : MapsTo (fun w : ℂ ↦ w + (τ : ℂ)) (Complex.im ⁻¹' Icc u v) (openStrip a b) := by
      intro w hw
      have hw' : w + (τ : ℂ) ∈ Complex.im ⁻¹' Icc u v := by simpa using hw
      exact hsub hw'
    have hcont : ContinuousOn G (Complex.im ⁻¹' Icc u v) :=
      (hdiff.continuousOn.comp (continuous_id.add continuous_const).continuousOn hshift).sub
        (hdiff.continuousOn.mono hsub)
    have hdiff_uv : DifferentiableOn ℂ G (Complex.im ⁻¹' Ioo u v) :=
      (hdiff.comp (differentiable_id.add_const (τ : ℂ)).differentiableOn
        (hshift.mono_left (preimage_mono Ioo_subset_Icc_self))).sub
        (hdiff.mono ((preimage_mono Ioo_subset_Icc_self).trans hsub))
    exact diffContOnCl_strip_of_differentiableOn huv hdiff_uv hcont
  have hG_bd : ∀ {u v : ℝ}, y₁ ≤ u → v ≤ y₂ → ∀ w : ℂ, u ≤ w.im → w.im ≤ v → ‖G w‖ ≤ 2 * M := by
    intro u v hu hv w hwu hwv
    calc ‖F (w + (τ : ℂ)) - F w‖
        ≤ ‖F (w + (τ : ℂ))‖ + ‖F w‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add
          (hF_bd (w + (τ : ℂ)) (by simpa using hu.trans hwu) (by simpa using hwv.trans hv))
          (hF_bd w (hu.trans hwu) (hwv.trans hv))
      _ = 2 * M := by ring
  have hG_y₀ : ∀ x : ℝ, ‖G ((x : ℂ) + (y₀ : ℂ) * Complex.I)‖ ≤ ε₀ := by
    intro x
    have hshift : ((x : ℂ) + (y₀ : ℂ) * Complex.I) + (τ : ℂ) =
        ((x + τ : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I := by
      push_cast
      ring
    dsimp [G]
    rw [hshift, ← dist_eq_norm]
    exact hτ x
  refine ⟨ε / 2, half_lt_self hε, fun x y hy ↦ ?_⟩
  have hshift : ((x + τ : ℝ) : ℂ) + (y : ℂ) * Complex.I =
      ((x : ℂ) + (y : ℂ) * Complex.I) + (τ : ℂ) := by
    push_cast
    ring
  rw [hshift]
  change ‖G ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ε / 2
  rcases le_total y₀ y with hy₀y | hyy₀
  · have hy_mem : y ∈ Icc y₀ y₂ := ⟨hy₀y, hy.2.trans hβ_lt_y₂.le⟩
    have h3l := hadamard_three_lines_horizontal hy₀_lt_y₂ hε₀_pos h2M_pos h2M_pos.le
      (hG_strip_sub hy₁_lt_y₀.le le_rfl hy₀_lt_y₂) (hG_bd hy₁_lt_y₀.le le_rfl) hG_y₀
      (fun s ↦ hG_bd hy₁_lt_y₀.le le_rfl _ (by simp [hy₀_lt_y₂.le]) (by simp)) x y hy_mem
    let θ : ℝ := (y₂ - y) / (y₂ - y₀)
    have hθ_ge : θ₀ ≤ θ := (min_le_right _ _).trans
      (div_le_div_of_nonneg_right (by linarith [hy.2]) (sub_pos.2 hy₀_lt_y₂).le)
    have h1mθ : 1 - θ = (y - y₀) / (y₂ - y₀) := by
      dsimp [θ]
      field_simp [(sub_pos.2 hy₀_lt_y₂).ne']
      ring
    rw [← h1mθ] at h3l
    calc ‖G ((x : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ ε₀ ^ θ * (2 * M) ^ (1 - θ) := h3l
      _ ≤ ε₀ ^ θ₀ * (2 * M) ^ (1 - θ₀) := rpow_interp_mono hε₀_pos hε₀_le_2M hθ_ge
      _ ≤ ε / 2 := hε₀_bound
  · have hy_mem : y ∈ Icc y₁ y₀ := ⟨hy₁_lt_α.le.trans hy.1, hyy₀⟩
    have h3l := hadamard_three_lines_horizontal hy₁_lt_y₀ h2M_pos hε₀_pos h2M_pos.le
      (hG_strip_sub le_rfl hy₀_lt_y₂.le hy₁_lt_y₀) (hG_bd le_rfl hy₀_lt_y₂.le)
      (fun s ↦ hG_bd le_rfl hy₀_lt_y₂.le _ (by simp) (by simp [hy₁_lt_y₀.le])) hG_y₀ x y hy_mem
    let θ : ℝ := (y - y₁) / (y₀ - y₁)
    have hθ_ge : θ₀ ≤ θ := (min_le_left _ _).trans
      (div_le_div_of_nonneg_right (by linarith [hy.1]) (sub_pos.2 hy₁_lt_y₀).le)
    have h1mθ : 1 - θ = (y₀ - y) / (y₀ - y₁) := by
      dsimp [θ]
      field_simp [(sub_pos.2 hy₁_lt_y₀).ne']
      ring
    rw [← h1mθ, mul_comm ((2 * M) ^ (1 - θ))] at h3l
    calc ‖G ((x : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ ε₀ ^ θ * (2 * M) ^ (1 - θ) := h3l
      _ ≤ ε₀ ^ θ₀ * (2 * M) ^ (1 - θ₀) := rpow_interp_mono hε₀_pos hε₀_le_2M hθ_ge
      _ ≤ ε / 2 := hε₀_bound

end

/-! ### Section 3: Algebraic and Exponential Closure of Entire Almost Periodic Functions -/

private lemma IsEntireAlmostPeriodic.exists_substrip_bound {g : ℂ → ℂ}
    (hg : IsEntireAlmostPeriodic g) {α β : ℝ} (hαβ : α ≤ β) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ∀ y ∈ Icc α β, ‖g ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M := by
  obtain ⟨L, _, hrel⟩ := isRelativelyDense_real_iff_Ioo.1
    (hg.2.2 α β (EReal.bot_lt_coe α) (EReal.coe_lt_top β) hαβ 1 zero_lt_one)
  let φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hcomp : IsCompact ((g ∘ φ) '' (Icc (0 : ℝ) L ×ˢ Icc α β)) :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := L)).prod (isCompact_Icc (a := α) (b := β))).image
      (hg.1.continuous.comp (by fun_prop))
  obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall (0 : ℂ)
  refine ⟨max M 0 + 1, by linarith [le_max_right M 0], fun x y hy ↦ ?_⟩
  obtain ⟨τ, hτ, δ, hδ, hle⟩ := hrel (-x)
  have hmem : (g ∘ φ) (x + τ, y) ∈ (g ∘ φ) '' (Icc (0 : ℝ) L ×ˢ Icc α β) :=
    ⟨(x + τ, y), ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hy⟩, rfl⟩
  have hbd1 : ‖g (((x + τ : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M := by
    simpa [φ, mem_closedBall, dist_zero_right] using hM hmem
  calc ‖g ((x : ℂ) + (y : ℂ) * Complex.I)‖
      = ‖g (((x + τ : ℝ) : ℂ) + (y : ℂ) * Complex.I) -
          (g (((x + τ : ℝ) : ℂ) + (y : ℂ) * Complex.I) -
            g ((x : ℂ) + (y : ℂ) * Complex.I))‖ := by ring_nf
    _ ≤ ‖g (((x + τ : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ +
          ‖g (((x + τ : ℝ) : ℂ) + (y : ℂ) * Complex.I) -
            g ((x : ℂ) + (y : ℂ) * Complex.I)‖ := norm_sub_le _ _
    _ ≤ max M 0 + 1 := add_le_add (hbd1.trans (le_max_left M 0)) ((hle x y hy).trans hδ.le)

public section

/-- Pointwise sum of two entire almost periodic functions is entire almost periodic. -/
theorem IsEntireAlmostPeriodic.add {f g : ℂ → ℂ} (hf : IsEntireAlmostPeriodic f)
    (hg : IsEntireAlmostPeriodic g) : IsEntireAlmostPeriodic (f + g) := by
  refine ⟨hf.1.add hg.1, isStripAlmostPeriodic_of_bounded_and_line
    (hf.1.add hg.1).differentiableOn (fun α β _ _ hαβ ↦ ?_)
    (EReal.bot_lt_coe 0) (EReal.coe_lt_top 0)
    (isAlmostPeriodic_add (hf.isBohrAlmostPeriodic_horizontal 0)
      (hg.isBohrAlmostPeriodic_horizontal 0))⟩
  obtain ⟨M₁, hM₁, hbd₁⟩ := hf.exists_substrip_bound hαβ
  obtain ⟨M₂, hM₂, hbd₂⟩ := hg.exists_substrip_bound hαβ
  refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, fun x y hy ↦ ?_⟩
  exact (norm_add_le _ _).trans (add_le_add (hbd₁ x y hy) (hbd₂ x y hy))

/-- Pointwise product of two entire almost periodic functions is entire almost periodic. -/
theorem IsEntireAlmostPeriodic.mul {f g : ℂ → ℂ} (hf : IsEntireAlmostPeriodic f)
    (hg : IsEntireAlmostPeriodic g) : IsEntireAlmostPeriodic (f * g) := by
  refine ⟨hf.1.mul hg.1, isStripAlmostPeriodic_of_bounded_and_line
    (hf.1.mul hg.1).differentiableOn (fun α β _ _ hαβ ↦ ?_)
    (EReal.bot_lt_coe 0) (EReal.coe_lt_top 0)
    (isAlmostPeriodic_mul (hf.isBohrAlmostPeriodic_horizontal 0)
      (hg.isBohrAlmostPeriodic_horizontal 0))⟩
  obtain ⟨M₁, hM₁, hbd₁⟩ := hf.exists_substrip_bound hαβ
  obtain ⟨M₂, hM₂, hbd₂⟩ := hg.exists_substrip_bound hαβ
  refine ⟨M₁ * M₂, mul_nonneg hM₁ hM₂, fun x y hy ↦ ?_⟩
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hbd₁ x y hy) (hbd₂ x y hy) (norm_nonneg _) hM₁

/-- Constant scalar multiplication preserves entire almost periodicity. -/
theorem IsEntireAlmostPeriodic.const_smul (c : ℂ) {f : ℂ → ℂ} (hf : IsEntireAlmostPeriodic f) :
    IsEntireAlmostPeriodic (c • f) := by
  refine ⟨hf.1.const_smul c, isStripAlmostPeriodic_of_bounded_and_line
    (hf.1.const_smul c).differentiableOn (fun α β _ _ hαβ ↦ ?_)
    (EReal.bot_lt_coe 0) (EReal.coe_lt_top 0)
    (isAlmostPeriodic_smul (hf.isBohrAlmostPeriodic_horizontal 0) c)⟩
  obtain ⟨M, hM, hbd⟩ := hf.exists_substrip_bound hαβ
  refine ⟨‖c‖ * M, mul_nonneg (norm_nonneg c) hM, fun x y hy ↦ ?_⟩
  rw [Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (hbd x y hy) (norm_nonneg c)

/-- Complex exponential `z ↦ Complex.exp (h z)` of an entire almost periodic function `h` is
entire almost periodic. -/
theorem IsEntireAlmostPeriodic.cexp {h : ℂ → ℂ} (hh : IsEntireAlmostPeriodic h) :
    IsEntireAlmostPeriodic (fun z ↦ Complex.exp (h z)) := by
  refine ⟨hh.1.cexp, isStripAlmostPeriodic_of_bounded_and_line
    hh.1.cexp.differentiableOn (fun α β _ _ hαβ ↦ ?_)
    (EReal.bot_lt_coe 0) (EReal.coe_lt_top 0)
    (isBohrAlmostPeriodic_cexp (hh.isBohrAlmostPeriodic_horizontal 0))⟩
  obtain ⟨M, _, hbd⟩ := hh.exists_substrip_bound hαβ
  refine ⟨Real.exp M, (Real.exp_pos M).le, fun x y hy ↦ ?_⟩
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (hbd x y hy))

end

/-! ### Section 4: Bohr's Exponential Representation for Nowhere-Vanishing AP Functions -/

private lemma half_le_cos_of_norm_cexp_I_mul_sub_one_le_one {θ : ℝ}
    (h : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ 1) : 1 / 2 ≤ Real.cos θ := by
  have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (Complex.exp (Complex.I * (θ : ℂ)) - 1)]
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      (Real.cos θ - 1 : ℝ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    push_cast
    ring
  rw [hexp, Complex.sq_norm, Complex.normSq_apply] at hsq
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, Complex.add_im, Complex.mul_im] at hsq
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  nlinarith

private lemma abs_le_pi_div_two_mul_norm_cexp_I_mul_sub_one {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    |θ| ≤ (Real.pi / 2) * ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ := by
  have hid : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        (2 * (Real.sin (θ / 2) : ℂ) * Complex.I) := by
    have h1 : Complex.exp (Complex.I * (θ : ℂ)) =
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h2 : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have hz : Complex.I * ((θ / 2 : ℝ) : ℂ) + -Complex.I * ((θ / 2 : ℝ) : ℂ) = 0 := by ring
      rw [hz, Complex.exp_zero]
    have h3 : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) =
        2 * (Real.sin (θ / 2) : ℂ) * Complex.I := by
      rw [mul_comm Complex.I, show -Complex.I * ((θ / 2 : ℝ) : ℂ) =
        ((- (θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    calc Complex.exp (Complex.I * (θ : ℂ)) - 1
        = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) := by rw [h1, h2]
      _ = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
              Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) := by ring
      _ = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
            (2 * (Real.sin (θ / 2) : ℂ) * Complex.I) := by rw [h3]
  have hnorm : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
    rw [hid, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
      norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs]
  rw [hnorm]
  have hhalf : |θ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith
  have hbound : (2 / Real.pi) * |θ / 2| ≤ |Real.sin (θ / 2)| := by
    rcases le_total 0 (θ / 2) with h | h
    · rw [abs_of_nonneg h]
      exact (Real.mul_le_sin h (by rwa [abs_of_nonneg h] at hhalf)).trans (le_abs_self _)
    · have hneg : 0 ≤ -(θ / 2) := neg_nonneg.2 h
      rw [abs_of_nonpos h]
      calc (2 / Real.pi) * -(θ / 2)
          ≤ Real.sin (-(θ / 2)) :=
            Real.mul_le_sin hneg (by rwa [abs_of_nonpos h] at hhalf)
        _ = -Real.sin (θ / 2) := Real.sin_neg _
        _ ≤ |Real.sin (θ / 2)| := neg_le_abs _
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 2 * |θ / 2| ≤ Real.pi * |Real.sin (θ / 2)| := by
    have := mul_le_mul_of_nonneg_left hbound hpi.le
    have hcancel : Real.pi * (2 / Real.pi * |θ / 2|) = 2 * |θ / 2| := by field_simp [hpi.ne']
    linarith
  have habs_half : 2 * |θ / 2| = |θ| := by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    ring
  linarith

private lemma exists_unique_int_phase_shift {φ : ℝ → ℝ} (hφ : Continuous φ)
    {τ δ : ℝ} (hδ1 : δ ≤ 1)
    (hbd : ∀ x : ℝ, ‖Complex.exp (Complex.I * (φ (x + τ) : ℂ)) -
      Complex.exp (Complex.I * (φ x : ℂ))‖ ≤ δ) :
    ∃! k : ℤ, ∀ x : ℝ, |φ (x + τ) - φ x - 2 * Real.pi * (k : ℝ)| ≤ (Real.pi / 2) * δ := by
  let d : ℝ → ℝ := fun x ↦ φ (x + τ) - φ x
  have hd_cont : Continuous d := (hφ.comp (continuous_id.add continuous_const)).sub hφ
  have hcos : ∀ x : ℝ, 1 / 2 ≤ Real.cos (d x) := by
    intro x
    refine half_le_cos_of_norm_cexp_I_mul_sub_one_le_one ?_
    have heq : Complex.exp (Complex.I * (φ (x + τ) : ℂ)) - Complex.exp (Complex.I * (φ x : ℂ)) =
        Complex.exp (Complex.I * (φ x : ℂ)) *
          (Complex.exp (Complex.I * (d x : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      dsimp [d]
      push_cast
      ring
    have h1 := hbd x
    rw [heq, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul] at h1
    exact h1.trans hδ1
  have hne_odd_pi : ∀ (x : ℝ) (m : ℤ), d x ≠ (2 * (m : ℝ) + 1) * Real.pi := by
    intro x m hEq
    have hc := hcos x
    rw [hEq, show (2 * (m : ℝ) + 1) * Real.pi = Real.pi + (m : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_pi] at hc
    linarith
  let k₀ : ℤ := ⌊(d 0 + Real.pi) / (2 * Real.pi)⌋
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hk₀_le : (2 * (k₀ : ℝ) - 1) * Real.pi ≤ d 0 := by
    have h1 : (k₀ : ℝ) * (2 * Real.pi) ≤ d 0 + Real.pi :=
      (le_div_iff₀ h2pi).1 (Int.floor_le _)
    linarith
  have hk₀_lt : d 0 < (2 * (k₀ : ℝ) + 1) * Real.pi := by
    have h1 : d 0 + Real.pi < ((k₀ : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ h2pi).1 (Int.lt_floor_add_one _)
    linarith
  have hk₀_gt : (2 * (k₀ : ℝ) - 1) * Real.pi < d 0 := by
    refine lt_of_le_of_ne hk₀_le (Ne.symm ?_)
    have h := hne_odd_pi 0 (k₀ - 1)
    push_cast at h
    intro heq
    exact h (by linarith)
  have hd_mem : ∀ x : ℝ,
      d x ∈ Ioo ((2 * (k₀ : ℝ) - 1) * Real.pi) ((2 * (k₀ : ℝ) + 1) * Real.pi) := by
    intro x
    refine ⟨?_, ?_⟩
    · by_contra hnot
      push Not at hnot
      have hmem : (2 * (k₀ : ℝ) - 1) * Real.pi ∈ Icc (d x) (d 0) := ⟨hnot, hk₀_gt.le⟩
      rcases le_total x 0 with hx0 | h0x
      · obtain ⟨y, _, hy⟩ := intermediate_value_Icc hx0 hd_cont.continuousOn hmem
        exact hne_odd_pi y (k₀ - 1) (by push_cast; linarith)
      · obtain ⟨y, _, hy⟩ := intermediate_value_Icc' h0x hd_cont.continuousOn hmem
        exact hne_odd_pi y (k₀ - 1) (by push_cast; linarith)
    · by_contra hnot
      push Not at hnot
      have hmem : (2 * (k₀ : ℝ) + 1) * Real.pi ∈ Icc (d 0) (d x) := ⟨hk₀_lt.le, hnot⟩
      rcases le_total 0 x with h0x | hx0
      · obtain ⟨y, _, hy⟩ := intermediate_value_Icc h0x hd_cont.continuousOn hmem
        exact hne_odd_pi y k₀ hy
      · obtain ⟨y, _, hy⟩ := intermediate_value_Icc' hx0 hd_cont.continuousOn hmem
        exact hne_odd_pi y k₀ hy
  have hper_int : ∀ (θ : ℝ) (k : ℤ),
      Complex.exp (Complex.I * ((θ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) := by
    intro θ k
    have harg : Complex.I * ((θ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) =
        Complex.I * (θ : ℂ) + (k : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  have hbound_k₀ : ∀ x : ℝ, |d x - 2 * Real.pi * (k₀ : ℝ)| ≤ (Real.pi / 2) * δ := by
    intro x
    let θ : ℝ := d x - 2 * Real.pi * (k₀ : ℝ)
    have hθ_abs : |θ| ≤ Real.pi := by
      rw [abs_le]
      have hx := hd_mem x
      constructor <;> dsimp [θ] <;> linarith [hx.1, hx.2]
    have hexp_per : Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp (Complex.I * (d x : ℂ)) := by
      have hd_eq : d x = θ + 2 * Real.pi * (k₀ : ℝ) := by dsimp [θ]; ring
      rw [hd_eq, hper_int]
    have hnorm_θ : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ δ := by
      rw [hexp_per]
      have heq : Complex.exp (Complex.I * (φ (x + τ) : ℂ)) - Complex.exp (Complex.I * (φ x : ℂ)) =
          Complex.exp (Complex.I * (φ x : ℂ)) *
            (Complex.exp (Complex.I * (d x : ℂ)) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2
        dsimp [d]
        push_cast
        ring
      have h1 := hbd x
      rw [heq, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul] at h1
      exact h1
    exact (abs_le_pi_div_two_mul_norm_cexp_I_mul_sub_one hθ_abs).trans
      (mul_le_mul_of_nonneg_left hnorm_θ (by positivity))
  refine ⟨k₀, hbound_k₀, fun k' hk' ↦ ?_⟩
  have h1 := hk' 0
  have h2 := hbound_k₀ 0
  have hdiff_k : 2 * Real.pi * |(k' : ℝ) - (k₀ : ℝ)| ≤ Real.pi := by
    have habs : 2 * Real.pi * |(k' : ℝ) - (k₀ : ℝ)| =
        |(d 0 - 2 * Real.pi * (k₀ : ℝ)) - (d 0 - 2 * Real.pi * (k' : ℝ))| := by
      rw [show (d 0 - 2 * Real.pi * (k₀ : ℝ)) - (d 0 - 2 * Real.pi * (k' : ℝ)) =
        (2 * Real.pi) * ((k' : ℝ) - (k₀ : ℝ)) by ring, abs_mul, abs_of_pos h2pi]
    rw [habs]
    calc |(d 0 - 2 * Real.pi * (k₀ : ℝ)) - (d 0 - 2 * Real.pi * (k' : ℝ))|
        ≤ |d 0 - 2 * Real.pi * (k₀ : ℝ)| + |d 0 - 2 * Real.pi * (k' : ℝ)| := abs_sub _ _
      _ ≤ (Real.pi / 2) * δ + (Real.pi / 2) * δ := add_le_add h2 h1
      _ = Real.pi * δ := by ring
      _ ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left hδ1 Real.pi_pos.le
      _ = Real.pi := mul_one _
  have habs_lt : |(k' : ℝ) - (k₀ : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  rw [abs_lt] at habs_lt
  have hlt1 : -1 < k' - k₀ := by exact_mod_cast habs_lt.1
  have hlt2 : k' - k₀ < 1 := by exact_mod_cast habs_lt.2
  omega

private noncomputable def phaseStep (φ : ℝ → ℝ) (τ : ℝ) : ℤ := by
  classical
  exact if h : ∃ k : ℤ, ∀ x : ℝ, |φ (x + τ) - φ x - 2 * Real.pi * (k : ℝ)| ≤ Real.pi / 2
    then h.choose else 0

private lemma phaseStep_spec {φ : ℝ → ℝ} (hφ : Continuous φ)
    {τ ε : ℝ} (hε1 : ε ≤ 1)
    (hτ : ∀ x : ℝ, ‖Complex.exp (Complex.I * (φ (x + τ) : ℂ)) -
      Complex.exp (Complex.I * (φ x : ℂ))‖ ≤ ε) :
    ∀ x : ℝ, |φ (x + τ) - φ x - 2 * Real.pi * (phaseStep φ τ : ℝ)| ≤ (Real.pi / 2) * ε := by
  classical
  obtain ⟨k, hk, _⟩ := exists_unique_int_phase_shift hφ hε1 hτ
  have hex : ∃ m : ℤ, ∀ x : ℝ, |φ (x + τ) - φ x - 2 * Real.pi * (m : ℝ)| ≤ Real.pi / 2 :=
    ⟨k, fun x ↦ (hk x).trans (by nlinarith [Real.pi_pos])⟩
  have hchoose : phaseStep φ τ = k := by
    have hspec := hex.choose_spec 0
    have hk0 : |φ (0 + τ) - φ 0 - 2 * Real.pi * (k : ℝ)| ≤ Real.pi / 2 :=
      (hk 0).trans (by nlinarith [Real.pi_pos])
    have heq : phaseStep φ τ = hex.choose := by simp [phaseStep, dite_eq_left hex]
    rw [heq]
    have hdiff_k : 2 * Real.pi * |(hex.choose : ℝ) - (k : ℝ)| ≤ Real.pi := by
      have habs : 2 * Real.pi * |(hex.choose : ℝ) - (k : ℝ)| =
          |(φ (0 + τ) - φ 0 - 2 * Real.pi * (k : ℝ)) -
            (φ (0 + τ) - φ 0 - 2 * Real.pi * (hex.choose : ℝ))| := by
        rw [show (φ (0 + τ) - φ 0 - 2 * Real.pi * (k : ℝ)) -
          (φ (0 + τ) - φ 0 - 2 * Real.pi * (hex.choose : ℝ)) =
          (2 * Real.pi) * ((hex.choose : ℝ) - (k : ℝ)) by ring, abs_mul,
          abs_of_pos Real.two_pi_pos]
      rw [habs]
      calc _ ≤ |φ (0 + τ) - φ 0 - 2 * Real.pi * (k : ℝ)| +
              |φ (0 + τ) - φ 0 - 2 * Real.pi * (hex.choose : ℝ)| := abs_sub _ _
        _ ≤ Real.pi / 2 + Real.pi / 2 := add_le_add hk0 hspec
        _ = Real.pi := add_halves _
    have habs_lt : |(hex.choose : ℝ) - (k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    rw [abs_lt] at habs_lt
    have hlt1 : -1 < hex.choose - k := by exact_mod_cast habs_lt.1
    have hlt2 : hex.choose - k < 1 := by exact_mod_cast habs_lt.2
    omega
  rw [hchoose]
  exact hk

private lemma phaseStep_add {φ : ℝ → ℝ} (hφ : Continuous φ) {τ₁ τ₂ : ℝ}
    (h₁ : ∀ x : ℝ, ‖Complex.exp (Complex.I * (φ (x + τ₁) : ℂ)) -
      Complex.exp (Complex.I * (φ x : ℂ))‖ ≤ 1 / 4)
    (h₂ : ∀ x : ℝ, ‖Complex.exp (Complex.I * (φ (x + τ₂) : ℂ)) -
      Complex.exp (Complex.I * (φ x : ℂ))‖ ≤ 1 / 4) :
    phaseStep φ (τ₁ + τ₂) = phaseStep φ τ₁ + phaseStep φ τ₂ := by
  have h12 : ∀ x : ℝ, ‖Complex.exp (Complex.I * (φ (x + (τ₁ + τ₂)) : ℂ)) -
      Complex.exp (Complex.I * (φ x : ℂ))‖ ≤ 1 / 2 := fun x ↦ by
    have hsplit : Complex.exp (Complex.I * (φ (x + (τ₁ + τ₂)) : ℂ)) -
        Complex.exp (Complex.I * (φ x : ℂ)) =
        (Complex.exp (Complex.I * (φ (x + τ₁) : ℂ)) - Complex.exp (Complex.I * (φ x : ℂ))) +
        (Complex.exp (Complex.I * (φ ((x + τ₁) + τ₂) : ℂ)) -
          Complex.exp (Complex.I * (φ (x + τ₁) : ℂ))) := by
      rw [add_assoc]; ring
    rw [hsplit]
    calc _ ≤ ‖Complex.exp (Complex.I * (φ (x + τ₁) : ℂ)) -
              Complex.exp (Complex.I * (φ x : ℂ))‖ +
            ‖Complex.exp (Complex.I * (φ ((x + τ₁) + τ₂) : ℂ)) -
              Complex.exp (Complex.I * (φ (x + τ₁) : ℂ))‖ := norm_add_le _ _
      _ ≤ 1 / 4 + 1 / 4 := add_le_add (h₁ x) (h₂ (x + τ₁))
      _ = 1 / 2 := by norm_num
  have hs1 := phaseStep_spec hφ (by norm_num) h₁ 0
  have hs2 := phaseStep_spec hφ (by norm_num) h₂ τ₁
  have hs12 := phaseStep_spec hφ (by norm_num) h12 0
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have habs : 2 * Real.pi *
      |(phaseStep φ (τ₁ + τ₂) : ℝ) - ((phaseStep φ τ₁ + phaseStep φ τ₂ : ℤ) : ℝ)| ≤ Real.pi := by
    have heq : (2 * Real.pi) *
        ((phaseStep φ (τ₁ + τ₂) : ℝ) - ((phaseStep φ τ₁ + phaseStep φ τ₂ : ℤ) : ℝ)) =
        ((φ (0 + τ₁) - φ 0 - 2 * Real.pi * (phaseStep φ τ₁ : ℝ)) +
          (φ (τ₁ + τ₂) - φ τ₁ - 2 * Real.pi * (phaseStep φ τ₂ : ℝ))) -
        (φ (0 + (τ₁ + τ₂)) - φ 0 - 2 * Real.pi * (phaseStep φ (τ₁ + τ₂) : ℝ)) := by
      push_cast
      ring_nf
    rw [← abs_of_pos h2pi, ← abs_mul, heq]
    calc _ ≤ |(φ (0 + τ₁) - φ 0 - 2 * Real.pi * (phaseStep φ τ₁ : ℝ)) +
              (φ (τ₁ + τ₂) - φ τ₁ - 2 * Real.pi * (phaseStep φ τ₂ : ℝ))| +
            |φ (0 + (τ₁ + τ₂)) - φ 0 - 2 * Real.pi * (phaseStep φ (τ₁ + τ₂) : ℝ)| := abs_sub _ _
      _ ≤ (|φ (0 + τ₁) - φ 0 - 2 * Real.pi * (phaseStep φ τ₁ : ℝ)| +
            |φ (τ₁ + τ₂) - φ τ₁ - 2 * Real.pi * (phaseStep φ τ₂ : ℝ)|) +
            |φ (0 + (τ₁ + τ₂)) - φ 0 - 2 * Real.pi * (phaseStep φ (τ₁ + τ₂) : ℝ)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ((Real.pi / 2) * (1 / 4) + (Real.pi / 2) * (1 / 4)) + (Real.pi / 2) * (1 / 2) :=
          add_le_add (add_le_add hs1 hs2) hs12
      _ = Real.pi / 2 := by ring
      _ ≤ Real.pi := by linarith [Real.pi_pos]
  have habs_lt :
      |(phaseStep φ (τ₁ + τ₂) : ℝ) - ((phaseStep φ τ₁ + phaseStep φ τ₂ : ℤ) : ℝ)| < 1 := by
    nlinarith [Real.pi_pos]
  rw [abs_lt] at habs_lt
  have hlt1 : -1 < phaseStep φ (τ₁ + τ₂) - (phaseStep φ τ₁ + phaseStep φ τ₂) := by
    exact_mod_cast habs_lt.1
  have hlt2 : phaseStep φ (τ₁ + τ₂) - (phaseStep φ τ₁ + phaseStep φ τ₂) < 1 := by
    exact_mod_cast habs_lt.2
  omega

private lemma quasimorphism_of_almostPeriodic_phase {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hv : IsAlmostPeriodic (fun x ↦ Complex.exp (Complex.I * (φ x : ℂ)))) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x z : ℝ,
      |(φ (x + z) - φ 0) - (φ x - φ 0) - (φ z - φ 0)| ≤ C₁ := by
  let v : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (φ x : ℂ))
  let ψ₀ : ℝ → ℝ := fun x ↦ φ x - φ 0
  obtain ⟨L, _, hrel⟩ :=
    isRelativelyDense_real_iff_Ioo.1 ((isAlmostPeriodic_normed_iff.1 hv).2 (1 / 4) (by norm_num))
  have hstep : ∀ s : ℝ, (∀ x : ℝ, ‖v (x + s) - v x‖ < 1 / 4) → ∀ x : ℝ,
      |ψ₀ (x + s) - ψ₀ x - ψ₀ s| ≤ Real.pi / 4 := by
    intro s hs x
    have h1 := phaseStep_spec hφ (by norm_num) (fun y ↦ (hs y).le) x
    have h2 := phaseStep_spec hφ (by norm_num) (fun y ↦ (hs y).le) 0
    have heq : ψ₀ (x + s) - ψ₀ x - ψ₀ s =
        (φ (x + s) - φ x - 2 * Real.pi * (phaseStep φ s : ℝ)) -
        (φ (0 + s) - φ 0 - 2 * Real.pi * (phaseStep φ s : ℝ)) := by
      dsimp [ψ₀]
      ring_nf
    rw [heq]
    calc _ ≤ |φ (x + s) - φ x - 2 * Real.pi * (phaseStep φ s : ℝ)| +
            |φ (0 + s) - φ 0 - 2 * Real.pi * (phaseStep φ s : ℝ)| := abs_sub _ _
      _ ≤ (Real.pi / 2) * (1 / 4) + (Real.pi / 2) * (1 / 4) := add_le_add h1 h2
      _ = Real.pi / 4 := by ring
  have hcomp : IsCompact (ψ₀ '' Icc (0 : ℝ) (2 * L)) :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * L)).image (hφ.sub continuous_const)
  obtain ⟨B₀, hB₀⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
  let B : ℝ := max B₀ 0
  have hB : ∀ y ∈ Icc (0 : ℝ) (2 * L), |ψ₀ y| ≤ B := fun y hy ↦ by
    have hm : ψ₀ y ∈ ψ₀ '' Icc (0 : ℝ) (2 * L) := ⟨y, hy, rfl⟩
    have hb : |ψ₀ y| ≤ B₀ := by simpa [mem_closedBall, Real.dist_eq] using hB₀ hm
    exact hb.trans (le_max_left B₀ 0)
  let K : ℝ := 2 * B + Real.pi / 2
  have hK_nonneg : 0 ≤ K := by
    have hB_nonneg : 0 ≤ B := le_max_right B₀ 0
    dsimp [K]
    linarith [Real.pi_pos]
  have hK : ∀ t : ℝ, ∀ u ∈ Icc (0 : ℝ) L, |ψ₀ (t + u) - ψ₀ t| ≤ K := by
    intro t u hu
    obtain ⟨s, hsI, hsP⟩ := hrel (-t)
    have hts : t + s ∈ Icc (0 : ℝ) (2 * L) := ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
    have htus : (t + u) + s ∈ Icc (0 : ℝ) (2 * L) :=
      ⟨by linarith [hsI.1, hu.1], by linarith [hsI.2, hu.2]⟩
    have heq : ψ₀ (t + u) - ψ₀ t =
        (ψ₀ (t + s) - ψ₀ t - ψ₀ s) + ψ₀ ((t + u) + s) - ψ₀ (t + s) -
          (ψ₀ ((t + u) + s) - ψ₀ (t + u) - ψ₀ s) := by ring
    rw [heq]
    calc _ ≤ |(ψ₀ (t + s) - ψ₀ t - ψ₀ s) + ψ₀ ((t + u) + s) - ψ₀ (t + s)| +
            |ψ₀ ((t + u) + s) - ψ₀ (t + u) - ψ₀ s| := abs_sub _ _
      _ ≤ (|(ψ₀ (t + s) - ψ₀ t - ψ₀ s) + ψ₀ ((t + u) + s)| + |ψ₀ (t + s)|) +
            |ψ₀ ((t + u) + s) - ψ₀ (t + u) - ψ₀ s| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ ((|ψ₀ (t + s) - ψ₀ t - ψ₀ s| + |ψ₀ ((t + u) + s)|) + |ψ₀ (t + s)|) +
            |ψ₀ ((t + u) + s) - ψ₀ (t + u) - ψ₀ s| :=
          add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ ((Real.pi / 4 + B) + B) + Real.pi / 4 :=
          add_le_add (add_le_add (add_le_add (hstep s hsP t) (hB _ htus)) (hB _ hts))
            (hstep s hsP (t + u))
      _ = K := by dsimp [K]; ring
  refine ⟨2 * K + Real.pi / 4, by linarith [Real.pi_pos], fun x z ↦ ?_⟩
  obtain ⟨s, hsI, hsP⟩ := hrel (z - L)
  have hu : z - s ∈ Icc (0 : ℝ) L := ⟨by linarith [hsI.2], by linarith [hsI.1]⟩
  have heq : ψ₀ (x + z) - ψ₀ x - ψ₀ z =
      (ψ₀ ((x + s) + (z - s)) - ψ₀ (x + s)) +
      (ψ₀ (x + s) - ψ₀ x - ψ₀ s) - (ψ₀ (s + (z - s)) - ψ₀ s) := by
    have h1 : (x + s) + (z - s) = x + z := by ring
    have h2 : s + (z - s) = z := by ring
    rw [h1, h2]
    ring
  rw [heq]
  calc _ ≤ |(ψ₀ ((x + s) + (z - s)) - ψ₀ (x + s)) + (ψ₀ (x + s) - ψ₀ x - ψ₀ s)| +
          |ψ₀ (s + (z - s)) - ψ₀ s| := abs_sub _ _
    _ ≤ (|ψ₀ ((x + s) + (z - s)) - ψ₀ (x + s)| + |ψ₀ (x + s) - ψ₀ x - ψ₀ s|) +
          |ψ₀ (s + (z - s)) - ψ₀ s| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (K + Real.pi / 4) + K :=
        add_le_add (add_le_add (hK (x + s) (z - s) hu) (hstep s hsP x)) (hK s (z - s) hu)
    _ = 2 * K + Real.pi / 4 := by ring

private lemma phaseStep_slope_bound {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hv : IsAlmostPeriodic (fun x ↦ Complex.exp (Complex.I * (φ x : ℂ))))
    {ε₁ ε₂ : ℝ} (hε₁1 : ε₁ ≤ 1 / 4) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1 / 4)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hP₁ : ∀ x : ℝ, ‖Complex.exp (Complex.I * (φ (x + s₁) : ℂ)) -
      Complex.exp (Complex.I * (φ x : ℂ))‖ ≤ ε₁)
    (hP₂ : ∀ x : ℝ, ‖Complex.exp (Complex.I * (φ (x + s₂) : ℂ)) -
      Complex.exp (Complex.I * (φ x : ℂ))‖ ≤ ε₂) :
    |(2 * Real.pi * (phaseStep φ s₁ : ℝ)) / s₁ - (2 * Real.pi * (phaseStep φ s₂ : ℝ)) / s₂| ≤
      ((Real.pi / 2) * ε₁) / s₁ + ((Real.pi / 2) * ε₂) / s₂ := by
  obtain ⟨C₁, _, hqm⟩ := quasimorphism_of_almostPeriodic_phase hφ hv
  let ψ₀ : ℝ → ℝ := fun x ↦ φ x - φ 0
  let E₁ : ℝ := (Real.pi / 2) * ε₁
  let E₂ : ℝ := (Real.pi / 2) * ε₂
  have hE₂ : 0 ≤ E₂ := mul_nonneg (by positivity) hε₂0
  have hiter : ∀ (ε : ℝ) (hε1 : ε ≤ 1 / 4) (n : ℕ) (s : ℝ),
      (∀ x : ℝ, ‖Complex.exp (Complex.I * (φ (x + s) : ℂ)) -
        Complex.exp (Complex.I * (φ x : ℂ))‖ ≤ ε) →
      |ψ₀ ((n : ℝ) * s) - (n : ℝ) * (2 * Real.pi * (phaseStep φ s : ℝ))| ≤
        (n : ℝ) * ((Real.pi / 2) * ε) := by
    intro ε hε1 n s hs
    induction n with
    | zero => simp [ψ₀]
    | succ k ih =>
      have hstep := phaseStep_spec hφ (hε1.trans (by norm_num)) hs ((k : ℝ) * s)
      have heq1 : (k : ℝ) * s + s = ((k + 1 : ℕ) : ℝ) * s := by push_cast; ring
      have heq2 : ψ₀ (((k + 1 : ℕ) : ℝ) * s) -
          ((k + 1 : ℕ) : ℝ) * (2 * Real.pi * (phaseStep φ s : ℝ)) =
          (φ ((k : ℝ) * s + s) - φ ((k : ℝ) * s) - 2 * Real.pi * (phaseStep φ s : ℝ)) +
          (ψ₀ ((k : ℝ) * s) - (k : ℝ) * (2 * Real.pi * (phaseStep φ s : ℝ))) := by
        rw [heq1]
        dsimp [ψ₀]
        push_cast
        ring
      rw [heq2]
      calc _ ≤ |φ ((k : ℝ) * s + s) - φ ((k : ℝ) * s) - 2 * Real.pi * (phaseStep φ s : ℝ)| +
              |ψ₀ ((k : ℝ) * s) - (k : ℝ) * (2 * Real.pi * (phaseStep φ s : ℝ))| := abs_add_le _ _
        _ ≤ (Real.pi / 2) * ε + (k : ℝ) * ((Real.pi / 2) * ε) := add_le_add hstep ih
        _ = ((k + 1 : ℕ) : ℝ) * ((Real.pi / 2) * ε) := by push_cast; ring
  have hcomp : IsCompact (ψ₀ '' Icc (0 : ℝ) s₂) :=
    (isCompact_Icc (a := (0 : ℝ)) (b := s₂)).image (hφ.sub continuous_const)
  obtain ⟨B₀, hB₀⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
  let B : ℝ := max B₀ 0
  have hB : ∀ y ∈ Icc (0 : ℝ) s₂, |ψ₀ y| ≤ B := fun y hy ↦ by
    have hm : ψ₀ y ∈ ψ₀ '' Icc (0 : ℝ) s₂ := ⟨y, hy, rfl⟩
    have hb : |ψ₀ y| ≤ B₀ := by simpa [mem_closedBall, Real.dist_eq] using hB₀ hm
    exact hb.trans (le_max_left B₀ 0)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let r₁ : ℝ := (2 * Real.pi * (phaseStep φ s₁ : ℝ)) / s₁
  let r₂ : ℝ := (2 * Real.pi * (phaseStep φ s₂ : ℝ)) / s₂
  let K₀ : ℝ := B + C₁ + s₂ * |r₂|
  obtain ⟨p, hp⟩ := exists_nat_gt (max 1 (K₀ / (η * s₁)))
  have hp1 : 1 ≤ p := by
    have h1 : (1 : ℝ) < p := lt_of_le_of_lt (le_max_left _ _) hp
    exact Nat.le_of_lt (by exact_mod_cast h1)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  let q : ℕ := ⌊(p : ℝ) * s₁ / s₂⌋₊
  have hq_le : (q : ℝ) * s₂ ≤ (p : ℝ) * s₁ :=
    (le_div_iff₀ hs₂).1 (Nat.floor_le (div_nonneg (mul_nonneg hp_pos.le hs₁.le) hs₂.le))
  have hq_gt : (p : ℝ) * s₁ - s₂ < (q : ℝ) * s₂ := by
    have hlt := (div_lt_iff₀ hs₂).1 (Nat.lt_floor_add_one ((p : ℝ) * s₁ / s₂))
    linarith
  have hrem_mem : (p : ℝ) * s₁ - (q : ℝ) * s₂ ∈ Icc (0 : ℝ) s₂ := ⟨by linarith, by linarith⟩
  have hdiff_ψ : |ψ₀ ((p : ℝ) * s₁) - ψ₀ ((q : ℝ) * s₂)| ≤ B + C₁ := by
    have hqm' := hqm ((q : ℝ) * s₂) ((p : ℝ) * s₁ - (q : ℝ) * s₂)
    have hsum : (q : ℝ) * s₂ + ((p : ℝ) * s₁ - (q : ℝ) * s₂) = (p : ℝ) * s₁ := by ring
    rw [hsum] at hqm'
    calc |ψ₀ ((p : ℝ) * s₁) - ψ₀ ((q : ℝ) * s₂)|
        = |(ψ₀ ((p : ℝ) * s₁) - ψ₀ ((q : ℝ) * s₂) - ψ₀ ((p : ℝ) * s₁ - (q : ℝ) * s₂)) +
            ψ₀ ((p : ℝ) * s₁ - (q : ℝ) * s₂)| := by ring_nf
      _ ≤ |ψ₀ ((p : ℝ) * s₁) - ψ₀ ((q : ℝ) * s₂) - ψ₀ ((p : ℝ) * s₁ - (q : ℝ) * s₂)| +
            |ψ₀ ((p : ℝ) * s₁ - (q : ℝ) * s₂)| := abs_add_le _ _
      _ ≤ C₁ + B := add_le_add hqm' (hB _ hrem_mem)
      _ = B + C₁ := add_comm _ _
  have hmain : |(p : ℝ) * (2 * Real.pi * (phaseStep φ s₁ : ℝ)) -
      (q : ℝ) * (2 * Real.pi * (phaseStep φ s₂ : ℝ))| ≤
      (p : ℝ) * E₁ + (q : ℝ) * E₂ + (B + C₁) := by
    have hid : (p : ℝ) * (2 * Real.pi * (phaseStep φ s₁ : ℝ)) -
        (q : ℝ) * (2 * Real.pi * (phaseStep φ s₂ : ℝ)) =
        (ψ₀ ((p : ℝ) * s₁) - ψ₀ ((q : ℝ) * s₂)) -
        (ψ₀ ((p : ℝ) * s₁) - (p : ℝ) * (2 * Real.pi * (phaseStep φ s₁ : ℝ))) +
        (ψ₀ ((q : ℝ) * s₂) - (q : ℝ) * (2 * Real.pi * (phaseStep φ s₂ : ℝ))) := by ring
    rw [hid]
    calc _ ≤ |(ψ₀ ((p : ℝ) * s₁) - ψ₀ ((q : ℝ) * s₂)) -
              (ψ₀ ((p : ℝ) * s₁) - (p : ℝ) * (2 * Real.pi * (phaseStep φ s₁ : ℝ)))| +
            |ψ₀ ((q : ℝ) * s₂) - (q : ℝ) * (2 * Real.pi * (phaseStep φ s₂ : ℝ))| :=
          abs_add_le _ _
      _ ≤ (|ψ₀ ((p : ℝ) * s₁) - ψ₀ ((q : ℝ) * s₂)| +
            |ψ₀ ((p : ℝ) * s₁) - (p : ℝ) * (2 * Real.pi * (phaseStep φ s₁ : ℝ))|) +
            |ψ₀ ((q : ℝ) * s₂) - (q : ℝ) * (2 * Real.pi * (phaseStep φ s₂ : ℝ))| :=
          add_le_add (abs_sub _ _) le_rfl
      _ ≤ ((B + C₁) + (p : ℝ) * E₁) + (q : ℝ) * E₂ :=
          add_le_add (add_le_add hdiff_ψ (hiter ε₁ hε₁1 p s₁ hP₁)) (hiter ε₂ hε₂1 q s₂ hP₂)
      _ = (p : ℝ) * E₁ + (q : ℝ) * E₂ + (B + C₁) := by ring
  have hps₁ : 0 < (p : ℝ) * s₁ := mul_pos hp_pos hs₁
  have hq_s₂_le : (q : ℝ) ≤ (p : ℝ) * s₁ / s₂ := (le_div_iff₀ hs₂).2 hq_le
  have habs2 : (p : ℝ) * s₁ * |r₁ - r₂| ≤ (p : ℝ) * s₁ * (E₁ / s₁ + E₂ / s₂) + K₀ := by
    have hid2 : (p : ℝ) * s₁ * (r₁ - r₂) =
        ((p : ℝ) * (2 * Real.pi * (phaseStep φ s₁ : ℝ)) -
          (q : ℝ) * (2 * Real.pi * (phaseStep φ s₂ : ℝ))) -
        ((p : ℝ) * s₁ - (q : ℝ) * s₂) * r₂ := by
      dsimp [r₁, r₂]
      field_simp [hs₁.ne', hs₂.ne']
      ring
    rw [← abs_of_pos hps₁, ← abs_mul, hid2]
    calc _ ≤ |(p : ℝ) * (2 * Real.pi * (phaseStep φ s₁ : ℝ)) -
              (q : ℝ) * (2 * Real.pi * (phaseStep φ s₂ : ℝ))| +
            |((p : ℝ) * s₁ - (q : ℝ) * s₂) * r₂| := abs_sub _ _
      _ ≤ ((p : ℝ) * E₁ + (q : ℝ) * E₂ + (B + C₁)) + s₂ * |r₂| := by
          rw [abs_mul, abs_of_nonneg hrem_mem.1]
          exact add_le_add hmain (mul_le_mul_of_nonneg_right hrem_mem.2 (abs_nonneg _))
      _ ≤ (p : ℝ) * E₁ + ((p : ℝ) * s₁ / s₂) * E₂ + K₀ := by
          have hqE : (q : ℝ) * E₂ ≤ ((p : ℝ) * s₁ / s₂) * E₂ :=
            mul_le_mul_of_nonneg_right hq_s₂_le hE₂
          dsimp [K₀]
          linarith
      _ = |((p : ℝ) * s₁)| * (E₁ / s₁ + E₂ / s₂) + K₀ := by
          rw [abs_of_pos hps₁]
          field_simp [hs₁.ne', hs₂.ne']
  have hK₀_lt : K₀ / ((p : ℝ) * s₁) < η := by
    rw [div_lt_iff₀ hps₁]
    have hp_gt : K₀ / (η * s₁) < p := lt_of_le_of_lt (le_max_right _ _) hp
    have h1 := (div_lt_iff₀ (mul_pos hη hs₁)).1 hp_gt
    linarith [show (p : ℝ) * (η * s₁) = η * ((p : ℝ) * s₁) by ring]
  have hmul_le : |r₁ - r₂| * ((p : ℝ) * s₁) ≤
      (E₁ / s₁ + E₂ / s₂ + K₀ / ((p : ℝ) * s₁)) * ((p : ℝ) * s₁) := by
    calc |r₁ - r₂| * ((p : ℝ) * s₁)
        = (p : ℝ) * s₁ * |r₁ - r₂| := mul_comm _ _
      _ ≤ (p : ℝ) * s₁ * (E₁ / s₁ + E₂ / s₂) + K₀ := habs2
      _ = (E₁ / s₁ + E₂ / s₂ + K₀ / ((p : ℝ) * s₁)) * ((p : ℝ) * s₁) := by
          field_simp [hps₁.ne']
  have hdiv : |r₁ - r₂| ≤ E₁ / s₁ + E₂ / s₂ + K₀ / ((p : ℝ) * s₁) := by
    have h := (le_div_iff₀ hps₁).2 hmul_le
    rwa [mul_div_cancel_right₀ _ hps₁.ne'] at h
  linarith

private lemma exists_mean_motion_of_almostPeriodic_phase {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hv : IsAlmostPeriodic (fun x ↦ Complex.exp (Complex.I * (φ x : ℂ)))) :
    ∃ ω : ℝ, IsAlmostPeriodic (fun x : ℝ ↦ φ x - ω * x) := by
  let v : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (φ x : ℂ))
  have hrel4 : IsRelativelyDense {τ : ℝ | ∀ x : ℝ, ‖v (x + τ) - v x‖ < 1 / 4} :=
    (isAlmostPeriodic_normed_iff.1 hv).2 (1 / 4) (by norm_num)
  let r : ℕ → ℝ := fun n ↦ (isRelativelyDense_exists_gt hrel4 ((n : ℝ) + 1)).choose
  have hr_mem : ∀ n : ℕ, ∀ x : ℝ, ‖v (x + r n) - v x‖ < 1 / 4 :=
    fun n ↦ (isRelativelyDense_exists_gt hrel4 ((n : ℝ) + 1)).choose_spec.1
  have hr_gt : ∀ n : ℕ, (n : ℝ) + 1 < r n :=
    fun n ↦ (isRelativelyDense_exists_gt hrel4 ((n : ℝ) + 1)).choose_spec.2
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n, hr_gt n]
  let seq : ℕ → ℝ := fun n ↦ (2 * Real.pi * (phaseStep φ (r n) : ℝ)) / r n
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.pi / (4 * ε))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hslope := phaseStep_slope_bound hφ hv le_rfl (by norm_num) le_rfl
      (hr_pos m) (hr_pos n) (fun x ↦ (hr_mem m x).le) (fun x ↦ (hr_mem n x).le)
    have hrm : (N : ℝ) + 1 < r m := by
      have hm' : (N : ℝ) ≤ m := Nat.cast_le.2 hm
      linarith [hr_gt m]
    have hrn : (N : ℝ) + 1 < r n := by
      have hn' : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      linarith [hr_gt n]
    have hN_bound : Real.pi / (8 * ((N : ℝ) + 1)) < ε / 2 := by
      have hpos1 : 0 < 8 * ((N : ℝ) + 1) := by positivity
      rw [div_lt_iff₀ hpos1]
      have h1 := (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hε)).1 hN
      linarith
    have hb1 : ((Real.pi / 2) * (1 / 4)) / r m < ε / 2 := by
      have h1 : ((Real.pi / 2) * (1 / 4)) / r m < Real.pi / (8 * ((N : ℝ) + 1)) := by
        rw [show (Real.pi / 2) * (1 / 4) = Real.pi / 8 by ring, div_div]
        exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
      exact h1.trans hN_bound
    have hb2 : ((Real.pi / 2) * (1 / 4)) / r n < ε / 2 := by
      have h1 : ((Real.pi / 2) * (1 / 4)) / r n < Real.pi / (8 * ((N : ℝ) + 1)) := by
        rw [show (Real.pi / 2) * (1 / 4) = Real.pi / 8 by ring, div_div]
        exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
      exact h1.trans hN_bound
    linarith
  obtain ⟨ω, hω⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hpos_step_bound : ∀ {ε' s : ℝ}, 0 < ε' → ε' ≤ 1 / 4 → 0 < s →
      (∀ x : ℝ, ‖v (x + s) - v x‖ ≤ ε') →
      |2 * Real.pi * (phaseStep φ s : ℝ) - ω * s| ≤ (Real.pi / 2) * ε' := by
    intro ε' s hε'0 hε'1 hs hsP
    have hlim_diff : Tendsto (fun n : ℕ ↦
        |(2 * Real.pi * (phaseStep φ s : ℝ)) / s - seq n|) atTop
        (𝓝 |(2 * Real.pi * (phaseStep φ s : ℝ)) / s - ω|) :=
      (tendsto_const_nhds.sub hω).abs
    have hlim_rhs : Tendsto (fun n : ℕ ↦
        ((Real.pi / 2) * ε') / s + ((Real.pi / 2) * (1 / 4)) / r n) atTop
        (𝓝 (((Real.pi / 2) * ε') / s + 0)) := by
      refine tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_)
      exact tendsto_atTop_mono (fun n ↦ (hr_gt n).le)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hle_n : ∀ n : ℕ, |(2 * Real.pi * (phaseStep φ s : ℝ)) / s - seq n| ≤
        ((Real.pi / 2) * ε') / s + ((Real.pi / 2) * (1 / 4)) / r n := fun n ↦
      phaseStep_slope_bound hφ hv hε'1 (by norm_num) le_rfl hs (hr_pos n) hsP
        (fun x ↦ (hr_mem n x).le)
    have hlim_le := le_of_tendsto_of_tendsto hlim_diff hlim_rhs (Eventually.of_forall hle_n)
    have hsub : (2 * Real.pi * (phaseStep φ s : ℝ) - ω * s) / s =
        (2 * Real.pi * (phaseStep φ s : ℝ)) / s - ω := by
      rw [sub_div, mul_div_cancel_right₀ _ hs.ne']
    rw [add_zero, ← hsub, abs_div, abs_of_pos hs, div_le_div_iff_of_pos_right hs] at hlim_le
    exact hlim_le
  refine ⟨ω, isAlmostPeriodic_normed_iff.2
    ⟨hφ.sub (continuous_const.mul continuous_id), fun ε hε ↦ ?_⟩⟩
  let ε' : ℝ := min (1 / 8) (ε / (4 * Real.pi))
  have hε'0 : 0 < ε' := lt_min (by norm_num) (div_pos hε (by positivity))
  have hε'1 : ε' ≤ 1 / 8 := min_le_left _ _
  have hε'2 : ε' ≤ ε / (4 * Real.pi) := min_le_right _ _
  have hrel_half := (isAlmostPeriodic_normed_iff.1 hv).2 (ε' / 2) (half_pos hε'0)
  refine hrel_half.mono fun s hs ↦ ?_
  obtain ⟨s₀, hs₀P, hs₀_gt⟩ := isRelativelyDense_exists_gt hrel_half (max 0 (-s))
  have hs₀_pos : 0 < s₀ := lt_of_le_of_lt (le_max_left _ _) hs₀_gt
  have hs₀s_pos : 0 < s₀ + s := by linarith [le_max_right (0 : ℝ) (-s), hs₀_gt]
  have hs_eps' : ∀ x : ℝ, ‖v (x + s) - v x‖ ≤ ε' :=
    fun x ↦ (hs x).le.trans (half_le_self hε'0.le)
  have hs₀_eps' : ∀ x : ℝ, ‖v (x + s₀) - v x‖ ≤ ε' :=
    fun x ↦ (hs₀P x).le.trans (half_le_self hε'0.le)
  have hs₀s_eps' : ∀ x : ℝ, ‖v (x + (s₀ + s)) - v x‖ ≤ ε' := fun x ↦ by
    have h := add_mem_almostPeriods (f := v) (fun y ↦ hs₀P y) (fun y ↦ hs y) x
    rw [add_halves] at h
    exact h.le
  have hadd_k : phaseStep φ (s₀ + s) = phaseStep φ s₀ + phaseStep φ s :=
    phaseStep_add hφ (fun x ↦ (hs₀_eps' x).trans (hε'1.trans (by norm_num)))
      (fun x ↦ (hs_eps' x).trans (hε'1.trans (by norm_num)))
  have hb_s₀ := hpos_step_bound hε'0 (hε'1.trans (by norm_num)) hs₀_pos hs₀_eps'
  have hb_s₀s := hpos_step_bound hε'0 (hε'1.trans (by norm_num)) hs₀s_pos hs₀s_eps'
  have hb_s : |2 * Real.pi * (phaseStep φ s : ℝ) - ω * s| ≤ Real.pi * ε' := by
    have hid : 2 * Real.pi * (phaseStep φ s : ℝ) - ω * s =
        (2 * Real.pi * (phaseStep φ (s₀ + s) : ℝ) - ω * (s₀ + s)) -
        (2 * Real.pi * (phaseStep φ s₀ : ℝ) - ω * s₀) := by
      rw [hadd_k]
      push_cast
      ring
    rw [hid]
    calc _ ≤ |2 * Real.pi * (phaseStep φ (s₀ + s) : ℝ) - ω * (s₀ + s)| +
            |2 * Real.pi * (phaseStep φ s₀ : ℝ) - ω * s₀| := abs_sub _ _
      _ ≤ (Real.pi / 2) * ε' + (Real.pi / 2) * ε' := add_le_add hb_s₀s hb_s₀
      _ = Real.pi * ε' := by ring
  intro x
  have hstep_s := phaseStep_spec hφ ((half_le_self hε'0.le).trans (hε'1.trans (by norm_num)))
    (fun y ↦ (hs y).le) x
  have hid : (φ (x + s) - ω * (x + s)) - (φ x - ω * x) =
      (φ (x + s) - φ x - 2 * Real.pi * (phaseStep φ s : ℝ)) +
      (2 * Real.pi * (phaseStep φ s : ℝ) - ω * s) := by ring
  rw [Real.norm_eq_abs, hid]
  calc _ ≤ |φ (x + s) - φ x - 2 * Real.pi * (phaseStep φ s : ℝ)| +
          |2 * Real.pi * (phaseStep φ s : ℝ) - ω * s| := abs_add_le _ _
    _ ≤ (Real.pi / 2) * (ε' / 2) + Real.pi * ε' := add_le_add hstep_s hb_s
    _ ≤ 2 * Real.pi * ε' := by nlinarith [Real.pi_pos]
    _ ≤ ε / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hε'2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        have h2 : 2 * Real.pi * (ε / (4 * Real.pi)) = ε / 2 := by
          field_simp [Real.pi_pos.ne']
          norm_num
        linarith
    _ < ε := half_lt_self hε

public section

/-- **Bohr's exponential representation theorem** (Levitan, *Almost Periodic Functions*,
Theorem 2.7.1): if `u : ℝ → ℂ` is Bohr almost periodic and uniformly bounded away from zero
(`∃ c > 0, ∀ x : ℝ, c ≤ ‖u x‖`), then there exist `ω : ℝ` and a Bohr almost periodic function
`h : ℝ → ℂ` such that `u x = Complex.exp (h x + Complex.I * ω * x)` for all `x : ℝ`. -/
theorem bohr_exp_representation {u : ℝ → ℂ} (hu : IsAlmostPeriodic u)
    (hbd : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, c ≤ ‖u x‖) :
    ∃ (ω : ℝ) (h : ℝ → ℂ), IsAlmostPeriodic h ∧
      ∀ x : ℝ, u x = Complex.exp (h x + Complex.I * (ω : ℂ) * (x : ℂ)) := by
  obtain ⟨c, hc, hbd⟩ := hbd
  have hu_ne : ∀ x : ℝ, u x ≠ 0 := fun x ↦ norm_pos_iff.1 (hc.trans_le (hbd x))
  let f : C(ℝ, {z : ℂ // z ≠ 0}) := ⟨fun x ↦ ⟨u x, hu_ne x⟩, hu.1.subtype_mk hu_ne⟩
  have hz₀ : (⟨_, (Complex.log (u 0)).exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) = f 0 :=
    Subtype.ext (Complex.exp_log (hu_ne 0))
  obtain ⟨ψ, ⟨_, hψ_lift⟩, _⟩ :=
    IsCoveringMap.existsUnique_continuousMap_lifts Complex.isCoveringMap_exp f 0
      (Complex.log (u 0)) hz₀
  have hexp_ψ : ∀ x : ℝ, Complex.exp (ψ x) = u x := fun x ↦
    congrArg Subtype.val (congrFun hψ_lift x)
  have hre_eq : ∀ x : ℝ, (ψ x).re = Real.log ‖u x‖ := by
    intro x
    have hnorm : Real.exp (ψ x).re = ‖u x‖ := by
      rw [← Complex.norm_exp, hexp_ψ x]
    rw [← hnorm, Real.log_exp]
  have hre_ap : IsAlmostPeriodic (fun x : ℝ ↦ (ψ x).re) := by
    have hcont_log : Continuous (fun y : ℝ ↦ Real.log (max y c)) := by
      refine Real.continuousOn_log.comp_continuous (continuous_id.max continuous_const) fun y ↦ ?_
      exact (lt_of_lt_of_le hc (le_max_right y c)).ne'
    refine isAlmostPeriodic_congr
      (isAlmostPeriodic_comp_continuous (isAlmostPeriodic_norm hu) hcont_log) fun x ↦ ?_
    rw [max_eq_left (hbd x), hre_eq x]
  let φ : ℝ → ℝ := fun x ↦ (ψ x).im
  have hφ_cont : Continuous φ := Complex.continuous_im.comp ψ.continuous
  let v : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (φ x : ℂ))
  have hv_eq : ∀ x : ℝ, v x = u x / ((‖u x‖ : ℝ) : ℂ) := by
    intro x
    have hmul : ((‖u x‖ : ℝ) : ℂ) * v x = u x := by
      have hlog : ((‖u x‖ : ℝ) : ℂ) = Complex.exp ((ψ x).re : ℂ) := by
        rw [hre_eq x, ← Complex.ofReal_exp, Real.exp_log (hc.trans_le (hbd x))]
      rw [hlog, ← Complex.exp_add]
      have hreim : ((ψ x).re : ℂ) + Complex.I * (φ x : ℂ) = ψ x := by
        dsimp [φ]
        rw [mul_comm Complex.I, Complex.re_add_im]
      rw [hreim, hexp_ψ x]
    have hne : ((‖u x‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc.trans_le (hbd x)).ne'
    exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact hmul)
  have hv_ap : IsAlmostPeriodic v := by
    have hdenom : ∀ x : ℝ, c ≤ ‖((‖u x‖ : ℝ) : ℂ)‖ := fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hbd x
    exact isAlmostPeriodic_congr
      (isBohrAlmostPeriodic_div hu (isBohrAlmostPeriodic_ofReal (isAlmostPeriodic_norm hu))
        hc hdenom) fun x ↦ (hv_eq x).symm
  obtain ⟨ω, hη⟩ := exists_mean_motion_of_almostPeriodic_phase hφ_cont hv_ap
  let η : ℝ → ℝ := fun x ↦ φ x - ω * x
  let h : ℝ → ℂ := fun x ↦ ((ψ x).re : ℂ) + Complex.I * (η x : ℂ)
  refine ⟨ω, h, isAlmostPeriodic_add (isBohrAlmostPeriodic_ofReal hre_ap)
    (isAlmostPeriodic_smul (isBohrAlmostPeriodic_ofReal hη) Complex.I), fun x ↦ ?_⟩
  have harg : h x + Complex.I * (ω : ℂ) * (x : ℂ) = ψ x := by
    dsimp [h, η, φ]
    push_cast
    calc ((ψ x).re : ℂ) + Complex.I * (((ψ x).im : ℂ) - (ω : ℂ) * (x : ℂ)) +
          Complex.I * (ω : ℂ) * (x : ℂ)
        = ((ψ x).re : ℂ) + ((ψ x).im : ℂ) * Complex.I := by ring
      _ = ψ x := Complex.re_add_im (ψ x)
  rw [harg, hexp_ψ x]

end

end Papers.arxiv_2308_07585
