module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Budd, Rachel Kuske, "Dynamic tipping
   and cyclic folds, in a one-dimensional non-smooth dynamical system linked to climate models",
   arXiv:2305.09902, https://arxiv.org/abs/2305.09902v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09902.PhaseSensitivity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import PaperLib.Analysis.ODE.NonlinearComparison

/-!
# Tipping-Parameter Envelope Bounds and Branch Spacing

Disproof of the reversed literal inequality `(4.12)`, unconditional strict
ODE comparison upper bound `μ_TP < A + μ_ε`, consecutive `sin < 0` root-branch spacing, root
existence in `[A + μ_ε - 2π ε / ω, A + μ_ε]`, and strict negativity `μ_ε < 0` of the unforced
slow-drift tipping parameter from Section 4.4 of Budd and Kuske (`arXiv:2305.09902v1`).

## Main declarations

* `Papers.arxiv_2305_09902.muTPbound_literal_disproof`: universal disproof of the reversed
  inequality `A + μ_ε < μ < A + μ_ε - 2π ε / ω` for `ε, ω > 0`.
* `Papers.arxiv_2305_09902.nonSmoothSol_lt_zero_freq`,
  `Papers.arxiv_2305_09902.nonSmoothTippingTime_zero_freq_lt`,
  `Papers.arxiv_2305_09902.nonSmoothTippingMu_lt_zero_freq`: strict ODE comparison against
  `ω = 0` yielding the repaired strict upper bound `μ_TP < A + μ_ε`.
* `Papers.arxiv_2305_09902.muTPbound_fig5b_disproof_and_upper`: Figure 5(b) specialization
  (`A = 1, ε = 0.02, ω = 0.5`).
* `Papers.arxiv_2305_09902.consecutive_sin_neg_branch_spacing`,
  `Papers.arxiv_2305_09902.exists_root_gNS_in_reversed_envelope`: `O(2π ε / ω)` branch spacing
  and root existence in the repaired envelope `[A + μ_ε - 2π ε / ω, A + μ_ε]`.
* `Papers.arxiv_2305_09902.nonSmoothTippingMu_unforced_neg`: strict negativity `μ_ε < 0` of the
  unforced slow-drift tipping parameter for `0 < μ₀, 0 < ε, x₀ ≤ 0, 0 < K`.

## Source correspondence

* `forcing+phase.tex`, Section 4.4 (lines 119–139), equation `\label{muTPbound}` and Figure 5(b).

## Formalization notes

* `forcing+phase.tex`, equation `\label{muTPbound}` (line 121): inequalities are reversed as
  `A + μ_ε < μ_TP < A + μ_ε - 2π ε / ω`, which is unsatisfiable for `ε, ω > 0`
  (`muTPbound_literal_disproof`, `muTPbound_fig5b_disproof_and_upper`,
  `nonSmoothTippingMu_lt_zero_freq`).
-/

public section

namespace Papers.arxiv_2305_09902

open Filter Function Set Topology

/-! ### 1. Equation `(4.12)` Disproof, Strict Upper Bound, and Spacing -/

/-- Universal disproof of the literal inequality `(4.12)`
(`forcing+phase.tex`): for any `ε > 0` and `ω > 0`,
`A + μ_ε - 2π ε / ω < A + μ_ε`, so no real number `μ` can satisfy
`A + μ_ε < μ < A + μ_ε - 2π ε / ω`. -/
theorem muTPbound_literal_disproof (A μ_ε ε ω μ : ℝ) (hε : 0 < ε) (hω : 0 < ω) :
    ¬ (A + μ_ε < μ ∧ μ < A + μ_ε - 2 * Real.pi * ε / ω) := by
  rintro ⟨h1, h2⟩
  have hpos : 0 < 2 * Real.pi * ε / ω := div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hε) hω
  linarith

/-- Strict ODE comparison against the zero-frequency (`ω = 0`) trajectory: for `0 < A`, `ω ≠ 0`,
and every `t > 0`, `nonSmoothSol μ₀ ε A ω x₀ t < nonSmoothSol μ₀ ε A 0 x₀ t`. -/
theorem nonSmoothSol_lt_zero_freq {μ₀ ε A ω x₀ t : ℝ}
    (hA : 0 < A) (hω : ω ≠ 0) (ht : 0 < t) :
    nonSmoothSol μ₀ ε A ω x₀ t < nonSmoothSol μ₀ ε A 0 x₀ t := by
  let u := nonSmoothSol μ₀ ε A ω x₀
  let v := nonSmoothSol μ₀ ε A 0 x₀
  -- Step 1: weak comparison `u s ≤ v s` for all `s ≥ 0`.
  have hle : ∀ s ≥ 0, u s ≤ v s := by
    intro s hs
    have hcomp := ODE.ode_comparison_le_of_le (a := 0) (b := s) (K := 2)
      (F := nonSmoothVF (driftParam μ₀ ε) (oscForcing A 0)) (by norm_num)
      (continuous_nonSmoothSol μ₀ ε A ω x₀).continuousOn
      (continuous_nonSmoothSol μ₀ ε A 0 x₀).continuousOn
      (fun r _ ↦ hasDerivAt_nonSmoothSol μ₀ ε A ω x₀ r)
      (fun r _ ↦ hasDerivAt_nonSmoothSol μ₀ ε A 0 x₀ r)
      (fun r _ y₁ y₂ hy ↦ by
        have h := norm_nonSmoothVF_sub_le (driftParam μ₀ ε) (oscForcing A 0) r y₁ y₂
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy)] at h
        exact (le_abs_self _).trans h)
      (fun r _ ↦ by
        simp only [nonSmoothVF_apply, oscForcing_apply, zero_mul, Real.cos_zero, mul_one]
        nlinarith [Real.cos_le_one (ω * r)])
      (fun _ _ ↦ le_rfl)
      (by simp)
    exact hcomp s ⟨hs, le_rfl⟩
  -- Step 2: `h(s) = exp(2 s) * (v s - u s)` has `h'(s) ≥ exp(2 s) A (1 - cos(ω s))`.
  let h : ℝ → ℝ := fun s ↦ Real.exp (2 * s) * (v s - u s)
  have hh_deriv : ∀ s : ℝ, HasDerivAt h
      (Real.exp (2 * s) * (2 * (v s - u s) + 2 * (|v s| - |u s|) + A * (1 - Real.cos (ω * s))))
      s := by
    intro s
    have hexp : HasDerivAt (fun r ↦ Real.exp (2 * r)) (2 * Real.exp (2 * s)) s := by
      have hd := (Real.hasDerivAt_exp (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)
      refine hd.congr_deriv ?_
      simp
      ring
    have hdiff : HasDerivAt (fun r ↦ v r - u r)
        (2 * (|v s| - |u s|) + A * (1 - Real.cos (ω * s))) s := by
      have hd := (hasDerivAt_nonSmoothSol μ₀ ε A 0 x₀ s).sub
        (hasDerivAt_nonSmoothSol μ₀ ε A ω x₀ s)
      refine hd.congr_deriv ?_
      simp only [nonSmoothVF_apply, driftParam_apply, oscForcing_apply, zero_mul, Real.cos_zero,
        mul_one]
      ring
    refine (hexp.mul hdiff).congr_deriv ?_
    ring
  have hh_deriv_ge : ∀ s ≥ 0,
      Real.exp (2 * s) * (A * (1 - Real.cos (ω * s))) ≤ deriv h s := by
    intro s hs
    rw [(hh_deriv s).deriv]
    have htri : 0 ≤ (v s - u s) + (|v s| - |u s|) := by
      have h1 : |u s| - |v s| ≤ |u s - v s| := abs_sub_abs_le_abs_sub (u s) (v s)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hle s hs))] at h1
      linarith
    have hexp_nn : 0 ≤ Real.exp (2 * s) := (Real.exp_pos _).le
    nlinarith
  have hh_mono : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hh_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hh_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    have hs0 : 0 ≤ s := (interior_subset hs : 0 ≤ s)
    have hcos : 0 ≤ 1 - Real.cos (ω * s) := sub_nonneg.mpr (Real.cos_le_one _)
    exact (mul_nonneg (Real.exp_pos _).le (mul_nonneg hA.le hcos)).trans (hh_deriv_ge s hs0)
  -- Step 3: strict positivity on `(0, t₁]` where `t₁ = min t (π / |ω|)`.
  let t₁ : ℝ := min t (Real.pi / |ω|)
  have ht₁_pos : 0 < t₁ := lt_min ht (div_pos Real.pi_pos (abs_pos.mpr hω))
  obtain ⟨c, hc, hmvc⟩ := exists_deriv_eq_slope h ht₁_pos
    (fun s _ ↦ (hh_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hh_deriv s).differentiableAt.differentiableWithinAt)
  have hcos_lt : Real.cos (ω * c) < 1 := by
    have habs_pos : 0 < |ω| * c := mul_pos (abs_pos.mpr hω) hc.1
    have habs_lt : |ω| * c < Real.pi := by
      have hc_lt : c < Real.pi / |ω| := hc.2.trans_le (min_le_right _ _)
      have h := (lt_div_iff₀ (abs_pos.mpr hω)).mp hc_lt
      linarith
    have hcos_eq : Real.cos (ω * c) = Real.cos (|ω| * c) := by
      rcases le_or_gt 0 ω with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, neg_mul, Real.cos_neg]
    rw [hcos_eq]
    have hstrict := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
      ⟨habs_pos.le, habs_lt.le⟩ habs_pos
    simpa [Real.cos_zero] using hstrict
  have hdc_pos : 0 < deriv h c :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (mul_pos hA (sub_pos.mpr hcos_lt)))
      (hh_deriv_ge c hc.1.le)
  have hh0 : h 0 = 0 := by simp [h, u, v]
  have hht₁_pos : 0 < h t₁ := by
    rw [hmvc, hh0, sub_zero, sub_zero] at hdc_pos
    exact (div_pos_iff_of_pos_right ht₁_pos).mp hdc_pos
  have hht_pos : 0 < h t := hht₁_pos.trans_le (hh_mono ht₁_pos.le ht.le (min_le_left _ _))
  dsimp only [h] at hht_pos
  have hsub_pos : 0 < v t - u t := (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hht_pos
  linarith

/-- Strict tipping-time delay under nonzero oscillatory forcing (`0 < A`, `ω ≠ 0`, `0 < ε`,
`x₀ < K`): `nonSmoothTippingTime μ₀ ε A 0 x₀ K < nonSmoothTippingTime μ₀ ε A ω x₀ K`. -/
theorem nonSmoothTippingTime_zero_freq_lt {μ₀ ε A ω x₀ K : ℝ}
    (hA : 0 < A) (hω : ω ≠ 0) (hε : 0 < ε) (hx₀ : x₀ < K) :
    nonSmoothTippingTime μ₀ ε A 0 x₀ K < nonSmoothTippingTime μ₀ ε A ω x₀ K := by
  rw [nonSmoothTippingTime_def, nonSmoothTippingTime_def]
  set t₀ := tippingTime 0 μ₀ ε A 0 x₀ K
  have ht₀_pos : 0 < t₀ := tippingTime_pos le_rfl hε hx₀
  refine lt_tippingTime_of_forall_lt le_rfl hε ht₀_pos.le fun s hs ↦ ?_
  rw [smoothedSol_zero_alpha]
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [nonSmoothSol_zero_time]; exact hx₀
  · have hlt := nonSmoothSol_lt_zero_freq (μ₀ := μ₀) (ε := ε) (x₀ := x₀) hA hω hs_pos
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · have hhit : nonSmoothSol μ₀ ε A 0 x₀ t₀ = K := by
        rw [← smoothedSol_zero_alpha]
        exact smoothedSol_tippingTime le_rfl hε hx₀.le
      linarith
    · have hv_lt : nonSmoothSol μ₀ ε A 0 x₀ s < K := by
        rw [← smoothedSol_zero_alpha]
        exact smoothedSol_lt_of_lt_tippingTime hs_pos.le hs_lt
      exact hlt.trans hv_lt

/-- **Sharp repaired upper bound for `\label{muTPbound}`**: unconditionally for all `0 < A`,
`ω ≠ 0`, `0 < ε`, `x₀ < K`, and `μ₀`,
`nonSmoothTippingMu μ₀ ε A ω x₀ K < A + nonSmoothTippingMu (μ₀ - A) ε 0 0 x₀ K`. -/
theorem nonSmoothTippingMu_lt_zero_freq {μ₀ ε A ω x₀ K : ℝ}
    (hA : 0 < A) (hω : ω ≠ 0) (hε : 0 < ε) (hx₀ : x₀ < K) :
    nonSmoothTippingMu μ₀ ε A ω x₀ K < A + nonSmoothTippingMu (μ₀ - A) ε 0 0 x₀ K := by
  rw [← nonSmoothTippingMu_zero_freq, nonSmoothTippingMu_def, nonSmoothTippingMu_def]
  have hlt := nonSmoothTippingTime_zero_freq_lt (μ₀ := μ₀) (x₀ := x₀) (K := K) hA hω hε hx₀
  nlinarith

/-- Concrete Figure 5(b) instance (`A = 1, ε = 0.02, ω = 0.5, μ₀ = 2 * grazingMu 1 0.5,
x₀ = -μ₀ / 2, K = 10`): disproves the literal `\label{muTPbound}` double inequality and verifies
the sharp repaired strict upper bound `μ_TP < A + μ_ε`. -/
theorem muTPbound_fig5b_disproof_and_upper :
    let A : ℝ := 1
    let ε : ℝ := 1 / 50
    let ω : ℝ := 1 / 2
    let μ₀ : ℝ := 2 * grazingMu A ω
    let x₀ : ℝ := -μ₀ / 2
    let K : ℝ := 10
    let μ_ε : ℝ := nonSmoothTippingMu (μ₀ - A) ε 0 0 x₀ K
    let μ_TP : ℝ := nonSmoothTippingMu μ₀ ε A ω x₀ K
    ¬ (A + μ_ε < μ_TP ∧ μ_TP < A + μ_ε - 2 * Real.pi * ε / ω) ∧
      μ_TP < A + μ_ε := by
  intro A ε ω μ₀ x₀ K μ_ε μ_TP
  have hμ₀_pos : 0 < μ₀ := mul_pos two_pos (grazingMu_pos one_pos ω)
  have hx₀_lt : x₀ < K := by dsimp only [x₀, K]; linarith
  exact ⟨muTPbound_literal_disproof A μ_ε ε ω μ_TP (by norm_num) (by norm_num),
    nonSmoothTippingMu_lt_zero_freq one_pos (by norm_num) (by norm_num) hx₀_lt⟩

/-- Exact branch spacing of consecutive `sin < 0` crossing branches of `cos(Ω (μ₀ - μ)) = μ / A`
with `Ω = ω / ε`: if `μ₁` and `μ₂` lie on branches `n` and `n + 1`, then
`π ε / ω ≤ μ₁ - μ₂ < 2π ε / ω`, justifying the `O(2π ε / ω)` width of the reversed envelope
`(A + μ_ε - 2π ε / ω, A + μ_ε)` in Figure 5(b). -/
theorem consecutive_sin_neg_branch_spacing {μ₀ A ε ω μ₁ μ₂ : ℝ} {n : ℕ}
    (hA : 0 < A) (hε : 0 < ε) (hω : 0 < ω)
    (hμ₁ : μ₁ / A ∈ Icc (-1 : ℝ) 1) (hμ₂ : μ₂ / A ∈ Icc (-1 : ℝ) 1)
    (hb₁ : (ω / ε) * (μ₀ - μ₁) = 2 * (n : ℝ) * Real.pi - Real.arccos (μ₁ / A))
    (hb₂ : (ω / ε) * (μ₀ - μ₂) = 2 * ((n + 1 : ℕ) : ℝ) * Real.pi - Real.arccos (μ₂ / A)) :
    Real.pi * ε / ω ≤ μ₁ - μ₂ ∧ μ₁ - μ₂ < 2 * Real.pi * ε / ω := by
  set Ω : ℝ := ω / ε
  have hΩ_pos : 0 < Ω := div_pos hω hε
  have hdiff : Ω * (μ₁ - μ₂) = 2 * Real.pi - (Real.arccos (μ₂ / A) - Real.arccos (μ₁ / A)) := by
    push_cast at hb₂
    linarith
  have hμ₂_lt : μ₂ < μ₁ := by
    by_contra! hle
    have hdiv_le : μ₁ / A ≤ μ₂ / A := div_le_div_of_nonneg_right hle hA.le
    have harc_le : Real.arccos (μ₂ / A) ≤ Real.arccos (μ₁ / A) := Real.arccos_le_arccos hdiv_le
    have hlhs : Ω * (μ₁ - μ₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hΩ_pos.le (by linarith)
    linarith [Real.pi_pos]
  have hdiv_lt : μ₂ / A < μ₁ / A := div_lt_div_of_pos_right hμ₂_lt hA
  have harc_pos : 0 < Real.arccos (μ₂ / A) - Real.arccos (μ₁ / A) :=
    sub_pos.mpr (Real.arccos_lt_arccos hμ₂.1 hdiv_lt hμ₁.2)
  have harc_le_pi : Real.arccos (μ₂ / A) - Real.arccos (μ₁ / A) ≤ Real.pi := by
    linarith [Real.arccos_nonneg (μ₁ / A), Real.arccos_le_pi (μ₂ / A)]
  have hlo : Real.pi ≤ Ω * (μ₁ - μ₂) := by linarith
  have hhi : Ω * (μ₁ - μ₂) < 2 * Real.pi := by linarith
  constructor
  · rw [div_le_iff₀ hω]
    have h1 : Real.pi * ε ≤ ω * (μ₁ - μ₂) := by
      have := mul_le_mul_of_nonneg_right hlo hε.le
      have hcancel : Ω * (μ₁ - μ₂) * ε = ω * (μ₁ - μ₂) := by
        dsimp only [Ω]; field_simp [hε.ne']
      linarith
    linarith
  · rw [lt_div_iff₀ hω]
    have h1 : ω * (μ₁ - μ₂) < 2 * Real.pi * ε := by
      have := mul_lt_mul_of_pos_right hhi hε
      have hcancel : Ω * (μ₁ - μ₂) * ε = ω * (μ₁ - μ₂) := by
        dsimp only [Ω]; field_simp [hε.ne']
      linarith
    linarith

/-- Root existence in the repaired reversed envelope `[A + μ_ε - 2π ε / ω, A + μ_ε]`: whenever
`0 < ε`, `0 < ω`, `μ_ε ≤ 0`, and `-A ≤ A + μ_ε - 2π ε / ω`, `gNS μ₀ A (ω / ε)` has a root `μ_r`
in `[A + μ_ε - 2π ε / ω, A + μ_ε]`. -/
theorem exists_root_gNS_in_reversed_envelope {μ₀ A ε ω μ_ε : ℝ}
    (hε : 0 < ε) (hω : 0 < ω)
    (hμ_ε : μ_ε ≤ 0) (henv : -A ≤ A + μ_ε - 2 * Real.pi * ε / ω) :
    ∃ μ_r ∈ Icc (A + μ_ε - 2 * Real.pi * ε / ω) (A + μ_ε),
      gNS μ₀ A (ω / ε) μ_r = 0 := by
  set Ω : ℝ := ω / ε
  have hΩ_pos : 0 < Ω := div_pos hω hε
  set b : ℝ := A + μ_ε
  set a : ℝ := b - 2 * Real.pi * ε / ω
  have hlen : b - a = 2 * Real.pi / Ω := by
    dsimp only [a, b, Ω]
    field_simp [hε.ne', hω.ne']; ring
  have hab : a ≤ b := by
    have : 0 < 2 * Real.pi / Ω := div_pos (mul_pos two_pos Real.pi_pos) hΩ_pos
    linarith
  -- Find `k : ℤ` so that `2 k π ∈ [Ω (μ₀ - b), Ω (μ₀ - a)]`.
  set φ₀ : ℝ := Ω * (μ₀ - b)
  set k : ℤ := ⌈φ₀ / (2 * Real.pi)⌉
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hk_lo : φ₀ ≤ 2 * (k : ℝ) * Real.pi := by
    have h := (Int.le_ceil (φ₀ / (2 * Real.pi)))
    have hmul := (div_le_iff₀ h2pi_pos).mp h
    linarith
  have hk_hi : 2 * (k : ℝ) * Real.pi < φ₀ + 2 * Real.pi := by
    have h := Int.ceil_lt_add_one (φ₀ / (2 * Real.pi))
    have hmul := mul_lt_mul_of_pos_right h h2pi_pos
    rw [add_mul, div_mul_cancel₀ _ h2pi_pos.ne'] at hmul
    linarith
  let μ_max : ℝ := μ₀ - (2 * (k : ℝ) * Real.pi) / Ω
  have hμ_max_mem : μ_max ∈ Icc a b := by
    constructor
    · have : Ω * (μ₀ - μ_max) ≤ Ω * (μ₀ - a) := by
        have h1 : Ω * (μ₀ - μ_max) = 2 * (k : ℝ) * Real.pi := by
          dsimp only [μ_max]; field_simp [hΩ_pos.ne']; ring
        have h2 : Ω * (μ₀ - a) = φ₀ + 2 * Real.pi := by
          dsimp only [φ₀]
          have : μ₀ - a = (μ₀ - b) + (b - a) := by ring
          rw [this, mul_add, hlen, mul_div_cancel₀ _ hΩ_pos.ne']
        linarith
      nlinarith
    · have : Ω * (μ₀ - b) ≤ Ω * (μ₀ - μ_max) := by
        have h1 : Ω * (μ₀ - μ_max) = 2 * (k : ℝ) * Real.pi := by
          dsimp only [μ_max]; field_simp [hΩ_pos.ne']; ring
        linarith
      nlinarith
  have hg_max : 0 ≤ gNS μ₀ A Ω μ_max := by
    rw [gNS_apply]
    have harg : Ω * (μ₀ - μ_max) = (k : ℝ) * (2 * Real.pi) := by
      dsimp only [μ_max]; field_simp [hΩ_pos.ne']; ring
    rw [harg, Real.cos_int_mul_two_pi, mul_one]
    linarith [hμ_max_mem.2]
  -- Find `μ_min ∈ [a, b]` where `Ω (μ₀ - μ_min) = (2 m + 1) π` so `cos = -1`.
  set m : ℤ := ⌈(φ₀ - Real.pi) / (2 * Real.pi)⌉
  have hm_lo : φ₀ ≤ (2 * (m : ℝ) + 1) * Real.pi := by
    have h := Int.le_ceil ((φ₀ - Real.pi) / (2 * Real.pi))
    have hmul := (div_le_iff₀ h2pi_pos).mp h
    linarith
  have hm_hi : (2 * (m : ℝ) + 1) * Real.pi < φ₀ + 2 * Real.pi := by
    have h := Int.ceil_lt_add_one ((φ₀ - Real.pi) / (2 * Real.pi))
    have hmul := mul_lt_mul_of_pos_right h h2pi_pos
    rw [add_mul, div_mul_cancel₀ _ h2pi_pos.ne'] at hmul
    linarith
  let μ_min : ℝ := μ₀ - ((2 * (m : ℝ) + 1) * Real.pi) / Ω
  have hμ_min_mem : μ_min ∈ Icc a b := by
    constructor
    · have : Ω * (μ₀ - μ_min) ≤ Ω * (μ₀ - a) := by
        have h1 : Ω * (μ₀ - μ_min) = (2 * (m : ℝ) + 1) * Real.pi := by
          dsimp only [μ_min]; field_simp [hΩ_pos.ne']; ring
        have h2 : Ω * (μ₀ - a) = φ₀ + 2 * Real.pi := by
          dsimp only [φ₀]
          have : μ₀ - a = (μ₀ - b) + (b - a) := by ring
          rw [this, mul_add, hlen, mul_div_cancel₀ _ hΩ_pos.ne']
        linarith
      nlinarith
    · have : Ω * (μ₀ - b) ≤ Ω * (μ₀ - μ_min) := by
        have h1 : Ω * (μ₀ - μ_min) = (2 * (m : ℝ) + 1) * Real.pi := by
          dsimp only [μ_min]; field_simp [hΩ_pos.ne']; ring
        linarith
      nlinarith
  have hg_min : gNS μ₀ A Ω μ_min ≤ 0 := by
    rw [gNS_apply]
    have harg : Ω * (μ₀ - μ_min) = Real.pi + (m : ℝ) * (2 * Real.pi) := by
      dsimp only [μ_min]; field_simp [hΩ_pos.ne']; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_pi]
    linarith [hμ_min_mem.1]
  rcases le_total μ_min μ_max with hord | hord
  · obtain ⟨μ_r, hμ_r, hzero⟩ := intermediate_value_Icc hord (continuous_gNS μ₀ A Ω).continuousOn
      ⟨hg_min, hg_max⟩
    exact ⟨μ_r, ⟨hμ_min_mem.1.trans hμ_r.1, hμ_r.2.trans hμ_max_mem.2⟩, hzero⟩
  · obtain ⟨μ_r, hμ_r, hzero⟩ := intermediate_value_Icc' hord (continuous_gNS μ₀ A Ω).continuousOn
      ⟨hg_min, hg_max⟩
    exact ⟨μ_r, ⟨hμ_max_mem.1.trans hμ_r.1, hμ_r.2.trans hμ_min_mem.2⟩, hzero⟩

/-- Strict negativity of the unforced slow-drift tipping parameter `μ_ε < 0` for all
`0 < μ₀`, `0 < ε`, `x₀ ≤ 0`, and `0 < K`. -/
theorem nonSmoothTippingMu_unforced_neg {μ₀ ε x₀ K : ℝ}
    (hμ₀ : 0 < μ₀) (hε : 0 < ε) (hx₀ : x₀ ≤ 0) (hK : 0 < K) :
    nonSmoothTippingMu μ₀ ε 0 0 x₀ K < 0 := by
  set t_c := slowDriftCrossTime μ₀ ε x₀
  have htc_gt : μ₀ / ε < t_c := div_lt_slowDriftCrossTime hμ₀ hε hx₀
  have hspec := nonSmoothSol_slowDriftCrossTime_spec (ω := 0) hμ₀ hε hx₀
  have hlt_K : ∀ t ∈ Icc 0 t_c, smoothedSol 0 μ₀ ε 0 0 x₀ t < K := by
    intro t ht
    rw [smoothedSol_zero_alpha]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [nonSmoothSol_zero_time]; linarith
    · rcases eq_or_lt_of_le ht.2 with rfl | htc
      · rw [hspec.2.1]; exact hK
      · exact (hspec.2.2.1 t ⟨ht0, htc⟩).trans hK
  have ht_lt : t_c < nonSmoothTippingTime μ₀ ε 0 0 x₀ K := by
    rw [nonSmoothTippingTime_def]
    exact lt_tippingTime_of_forall_lt le_rfl hε (slowDriftCrossTime_pos hμ₀ hε hx₀).le hlt_K
  have hdiv_lt : μ₀ / ε < nonSmoothTippingTime μ₀ ε 0 0 x₀ K := htc_gt.trans ht_lt
  have hmul : μ₀ < ε * nonSmoothTippingTime μ₀ ε 0 0 x₀ K := by
    linarith [(div_lt_iff₀ hε).mp hdiv_lt]
  rw [nonSmoothTippingMu_def]
  linarith

end Papers.arxiv_2305_09902
