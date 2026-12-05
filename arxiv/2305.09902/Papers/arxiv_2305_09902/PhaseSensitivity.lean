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

public import Papers.arxiv_2305_09902.SlowDrift

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Phase Sensitivity, Root Branches, and Implicit Derivative Sign Analysis

Analysis of the `μ`-parameterized non-autonomous forcing `g_NS(μ) = -μ + A cos(Ω (μ₀ - μ))`,
root characterizations, and implicit root branches `μ_r(Ω)` from Section 4.4 of Budd and Kuske
(`arXiv:2305.09902v1`). Downstream tipping-envelope bounds and branch-counting / `f_SNB` results
live in `PhaseEnvelope.lean` and `PhaseBranchCounting.lean`.

## Main declarations

* `Papers.arxiv_2305_09902.gNS`, `Papers.arxiv_2305_09902.hasDerivAt_nonSmoothSol_mu`,
  `Papers.arxiv_2305_09902.neg_mul_deriv_nonSmoothSol_mu`: forcing `g_NS` and the
  `μ`-parameterized non-smooth ODE (`forcing+phase.tex`).
* `Papers.arxiv_2305_09902.gNS_eq_zero_iff`, `Papers.arxiv_2305_09902.gNS_eq_zero_div_iff`,
  `Papers.arxiv_2305_09902.deriv_gNS_lt_zero_iff`: root characterizations and negative-slope
  locus `g_NS'(μ_r) < 0`.
* `Papers.arxiv_2305_09902.mul_deriv_root_gNS_eq`,
  `Papers.arxiv_2305_09902.deriv_root_gNS_eq`,
  `Papers.arxiv_2305_09902.exists_local_C1_root_branch_gNS`,
  `Papers.arxiv_2305_09902.deriv_root_gNS_pos_iff`,
  `Papers.arxiv_2305_09902.deriv_root_gNS_sign_counterexample`: exact implicit derivative
  `\label{sgndmurdc}`, local `C¹` root branch existence, exact sign characterization
  `∂μ_r/∂Ω > 0 ↔ sin(Ω(μ₀ - μ_r)) < 0`, and concrete counterexample showing `g_NS'(μ_r) < 0`
  alone does not force `∂μ_r/∂Ω > 0`.

## Source correspondence

* `forcing+phase.tex`, Section 4.4 (lines 39–118), equations `\label{gns_def}`, and
  `\label{sgndmurdc}`. Downstream equations `\label{muTPbound}`, and `\label{fsnb_def}` are
  formalized in
  `PhaseEnvelope.lean` and `PhaseBranchCounting.lean`.

## Formalization notes

* `forcing+phase.tex`, line 110: stray symbol `c` in
  `sin(c(μ₀ - μ_r))` in place of `Ω`; line 115 claims `∂μ_r/∂Ω > 0` without stating the branch
  phase condition `sin(Ω(μ₀ - μ_r)) < 0` (`deriv_root_gNS_sign_counterexample`, whereas
  `exists_rising_root_branch_gNS` exhibits the rising branch where `sin < 0`).
-/

public section

namespace Papers.arxiv_2305_09902

open Filter Function Set Topology

/-! ### 1. Non-Autonomous Forcing `gNS` and `μ`-Parameterized Non-Smooth ODE -/

/-- Non-autonomous forcing expressed as a function of the slowly drifting parameter `μ`:
`g_NS(μ) = -μ + A * cos(Ω * (μ₀ - μ))` (`forcing+phase.tex`). -/
noncomputable def gNS (μ₀ A Ω μ : ℝ) : ℝ :=
  -μ + A * Real.cos (Ω * (μ₀ - μ))

theorem gNS_def (μ₀ A Ω : ℝ) : gNS μ₀ A Ω = fun μ ↦ -μ + A * Real.cos (Ω * (μ₀ - μ)) := by rfl

@[simp, grind =]
theorem gNS_apply (μ₀ A Ω μ : ℝ) : gNS μ₀ A Ω μ = -μ + A * Real.cos (Ω * (μ₀ - μ)) := by rfl

/-- Continuity of `gNS μ₀ A Ω`. -/
theorem continuous_gNS (μ₀ A Ω : ℝ) : Continuous (gNS μ₀ A Ω) := by
  rw [gNS_def]
  fun_prop

/-- Exact derivative `g_NS'(μ) = -1 + Ω * A * sin(Ω * (μ₀ - μ))`. -/
theorem hasDerivAt_gNS (μ₀ A Ω μ : ℝ) :
    HasDerivAt (gNS μ₀ A Ω) (-1 + Ω * A * Real.sin (Ω * (μ₀ - μ))) μ := by
  have harg : HasDerivAt (fun r : ℝ ↦ Ω * (μ₀ - r)) (-Ω) μ := by
    have h := ((hasDerivAt_id μ).const_sub μ₀).const_mul Ω
    refine h.congr_deriv ?_
    ring
  have hcos : HasDerivAt (fun r : ℝ ↦ A * Real.cos (Ω * (μ₀ - r)))
      (Ω * A * Real.sin (Ω * (μ₀ - μ))) μ := by
    have h := ((Real.hasDerivAt_cos (Ω * (μ₀ - μ))).comp μ harg).const_mul A
    refine h.congr_deriv ?_
    ring
  have hcomb := (hasDerivAt_neg μ).add hcos
  have hfn : ((fun r : ℝ ↦ -r) + fun r : ℝ ↦ A * Real.cos (Ω * (μ₀ - r))) = gNS μ₀ A Ω := by
    ext r
    simp [gNS_apply]
  rw [hfn] at hcomb
  exact hcomb

/-- Pointwise `deriv` formula for `gNS`. -/
theorem deriv_gNS (μ₀ A Ω μ : ℝ) :
    deriv (gNS μ₀ A Ω) μ = -1 + Ω * A * Real.sin (Ω * (μ₀ - μ)) :=
  (hasDerivAt_gNS μ₀ A Ω μ).deriv

/-- Exact correspondence between `gNS` at `Ω = ω / ε` and the time-domain forcing
`-μ(t) + f(t)` along `μ(t) = driftParam μ₀ ε t` for `ε ≠ 0`. -/
theorem gNS_driftParam_eq {ε : ℝ} (hε : ε ≠ 0) (μ₀ A ω t : ℝ) :
    gNS μ₀ A (ω / ε) (driftParam μ₀ ε t) = -(driftParam μ₀ ε t) + oscForcing A ω t := by
  rw [gNS_apply, driftParam_apply, oscForcing_apply]
  have harg : ω / ε * (μ₀ - (μ₀ - ε * t)) = ω * t := by
    field_simp [hε]
    ring
  rw [harg]

/-- `μ`-parameterized non-smooth ODE (`forcing+phase.tex`): for `ε ≠ 0`,
`y(μ) = x((μ₀ - μ) / ε)` satisfies `y'(μ) = -(g_NS(μ) + 2 |y(μ)|) / ε`. -/
theorem hasDerivAt_nonSmoothSol_mu {ε : ℝ} (hε : ε ≠ 0) (μ₀ A ω x₀ μ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ nonSmoothSol μ₀ ε A ω x₀ ((μ₀ - r) / ε))
      (-(gNS μ₀ A (ω / ε) μ + 2 * |nonSmoothSol μ₀ ε A ω x₀ ((μ₀ - μ) / ε)|) / ε) μ := by
  let tμ : ℝ := (μ₀ - μ) / ε
  have ht : HasDerivAt (fun r : ℝ ↦ (μ₀ - r) / ε) (-1 / ε) μ := by
    have h := ((hasDerivAt_id μ).const_sub μ₀).div_const ε
    exact h
  have hcomp := (hasDerivAt_nonSmoothSol μ₀ ε A ω x₀ tμ).comp μ ht
  refine hcomp.congr_deriv ?_
  rw [nonSmoothVF_apply, driftParam_apply, oscForcing_apply, gNS_apply]
  have h1 : μ₀ - ε * tμ = μ := by
    dsimp only [tμ]
    field_simp [hε]
    ring
  have h2 : ω * tμ = ω / ε * (μ₀ - μ) := by
    dsimp only [tμ]
    ring
  rw [h1, h2]
  ring

/-- Rearranged `μ`-parameterized non-smooth ODE `-ε * y'(μ) = g_NS(μ) + 2 |y(μ)|` (`ε ≠ 0`). -/
theorem neg_mul_deriv_nonSmoothSol_mu {ε : ℝ} (hε : ε ≠ 0) (μ₀ A ω x₀ μ : ℝ) :
    -ε * deriv (fun r : ℝ ↦ nonSmoothSol μ₀ ε A ω x₀ ((μ₀ - r) / ε)) μ =
      gNS μ₀ A (ω / ε) μ + 2 * |nonSmoothSol μ₀ ε A ω x₀ ((μ₀ - μ) / ε)| := by
  rw [(hasDerivAt_nonSmoothSol_mu hε μ₀ A ω x₀ μ).deriv]
  field_simp [hε]

/-- Root characterization `g_NS(μ_r) = 0 ↔ μ_r = A * cos(Ω * (μ₀ - μ_r))`. -/
theorem gNS_eq_zero_iff (μ₀ A Ω μ_r : ℝ) :
    gNS μ₀ A Ω μ_r = 0 ↔ μ_r = A * Real.cos (Ω * (μ₀ - μ_r)) := by
  rw [gNS_apply]
  constructor <;> intro h <;> linarith

/-- Divided root characterization `g_NS(μ_r) = 0 ↔ μ_r / A = cos(Ω * (μ₀ - μ_r))` for `A ≠ 0`. -/
theorem gNS_eq_zero_div_iff {A : ℝ} (hA : A ≠ 0) (μ₀ Ω μ_r : ℝ) :
    gNS μ₀ A Ω μ_r = 0 ↔ μ_r / A = Real.cos (Ω * (μ₀ - μ_r)) := by
  rw [gNS_eq_zero_iff, div_eq_iff hA, mul_comm]

/-- Every root `μ_r` of `gNS μ₀ A Ω` satisfies `|μ_r| ≤ |A|`. -/
theorem abs_le_abs_of_gNS_eq_zero {μ₀ A Ω μ_r : ℝ} (h : gNS μ₀ A Ω μ_r = 0) :
    |μ_r| ≤ |A| := by
  rw [(gNS_eq_zero_iff μ₀ A Ω μ_r).mp h, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg A) (Real.abs_cos_le_one _)

/-- For `0 ≤ A`, every root `μ_r` of `gNS μ₀ A Ω` satisfies `-A ≤ μ_r ∧ μ_r ≤ A`. -/
theorem mem_Icc_of_gNS_eq_zero {μ₀ A Ω μ_r : ℝ} (hA : 0 ≤ A) (h : gNS μ₀ A Ω μ_r = 0) :
    -A ≤ μ_r ∧ μ_r ≤ A := by
  have habs := abs_le_abs_of_gNS_eq_zero h
  rw [abs_of_nonneg hA] at habs
  exact abs_le.mp habs

/-- For `0 < A`, every root `μ_r` of `gNS μ₀ A Ω` satisfies `μ_r / A ≤ 1`. -/
theorem div_le_one_of_gNS_eq_zero {μ₀ A Ω μ_r : ℝ} (hA : 0 < A) (h : gNS μ₀ A Ω μ_r = 0) :
    μ_r / A ≤ 1 := by
  rw [div_le_one hA]
  exact (mem_Icc_of_gNS_eq_zero hA.le h).2

/-- Negative-slope root characterization `g_NS'(μ_r) < 0 ↔ Ω * A * sin(Ω * (μ₀ - μ_r)) < 1`. -/
theorem deriv_gNS_lt_zero_iff (μ₀ A Ω μ_r : ℝ) :
    deriv (gNS μ₀ A Ω) μ_r < 0 ↔ Ω * A * Real.sin (Ω * (μ₀ - μ_r)) < 1 := by
  rw [deriv_gNS]
  constructor <;> intro h <;> linarith

/-! ### 2. Implicit Derivative `(4.10)`, Local `C¹` Root Branch, and Sign Condition -/

/-- Implicit differentiation identity (`forcing+phase.tex`, first line,
with the source typo `c` corrected to `Ω`): if `μ_r` is differentiable at `Ω` and satisfies
`gNS μ₀ A Ω' (μ_r Ω') = 0` near `Ω`, then
`μ_r' * (1 - Ω * A * sin(Ω(μ₀ - μ_r Ω))) = -(μ₀ - μ_r Ω) * A * sin(Ω(μ₀ - μ_r Ω))`. -/
theorem mul_deriv_root_gNS_eq {μ₀ A Ω μ_r' : ℝ} {μ_r : ℝ → ℝ}
    (hderiv : HasDerivAt μ_r μ_r' Ω)
    (hroot : ∀ᶠ Ω' in 𝓝 Ω, gNS μ₀ A Ω' (μ_r Ω') = 0) :
    μ_r' * (1 - Ω * A * Real.sin (Ω * (μ₀ - μ_r Ω))) =
      -((μ₀ - μ_r Ω) * A * Real.sin (Ω * (μ₀ - μ_r Ω))) := by
  have h0 : HasDerivAt (fun Ω' ↦ gNS μ₀ A Ω' (μ_r Ω')) 0 Ω :=
    (hasDerivAt_const Ω (0 : ℝ)).congr_of_eventuallyEq hroot
  have harg : HasDerivAt (fun Ω' ↦ Ω' * (μ₀ - μ_r Ω'))
      ((μ₀ - μ_r Ω) - Ω * μ_r') Ω := by
    have hsub : HasDerivAt (fun Ω' ↦ μ₀ - μ_r Ω') (-μ_r') Ω := hderiv.const_sub μ₀
    have hmul := (hasDerivAt_id Ω).mul hsub
    refine hmul.congr_deriv ?_
    simp
    ring
  have hcos : HasDerivAt (fun Ω' ↦ A * Real.cos (Ω' * (μ₀ - μ_r Ω')))
      (-A * Real.sin (Ω * (μ₀ - μ_r Ω)) * ((μ₀ - μ_r Ω) - Ω * μ_r')) Ω := by
    have hc := ((Real.hasDerivAt_cos (Ω * (μ₀ - μ_r Ω))).comp Ω harg).const_mul A
    refine hc.congr_deriv ?_
    ring
  have htot : HasDerivAt (fun Ω' ↦ gNS μ₀ A Ω' (μ_r Ω'))
      (-μ_r' - A * Real.sin (Ω * (μ₀ - μ_r Ω)) * ((μ₀ - μ_r Ω) - Ω * μ_r')) Ω :=
    ((hderiv.neg.add hcos).congr_of_eventuallyEq
      (Eventually.of_forall fun Ω' ↦ by simp [Pi.add_apply, gNS_apply])).congr_deriv (by ring)
  have heq := htot.unique h0
  linarith

/-- Explicit implicit derivative formula (`forcing+phase.tex`):
`μ_r' = -((μ₀ - μ_r Ω) * A * sin(Ω(μ₀ - μ_r Ω))) / (1 - Ω * A * sin(Ω(μ₀ - μ_r Ω)))`
whenever `1 - Ω * A * sin(Ω(μ₀ - μ_r Ω)) ≠ 0`. -/
theorem deriv_root_gNS_eq {μ₀ A Ω μ_r' : ℝ} {μ_r : ℝ → ℝ}
    (hderiv : HasDerivAt μ_r μ_r' Ω)
    (hroot : ∀ᶠ Ω' in 𝓝 Ω, gNS μ₀ A Ω' (μ_r Ω') = 0)
    (hden : 1 - Ω * A * Real.sin (Ω * (μ₀ - μ_r Ω)) ≠ 0) :
    μ_r' = -((μ₀ - μ_r Ω) * A * Real.sin (Ω * (μ₀ - μ_r Ω))) /
      (1 - Ω * A * Real.sin (Ω * (μ₀ - μ_r Ω))) := by
  exact eq_div_of_mul_eq hden (mul_deriv_root_gNS_eq hderiv hroot)

private lemma hasDerivAt_gNS_param (μ₀ A Ω r : ℝ) :
    HasDerivAt (fun Ω' : ℝ ↦ gNS μ₀ A Ω' r)
      (-((μ₀ - r) * A * Real.sin (Ω * (μ₀ - r)))) Ω := by
  have harg : HasDerivAt (fun Ω' : ℝ ↦ Ω' * (μ₀ - r)) (μ₀ - r) Ω := by
    simpa using (hasDerivAt_id Ω).mul_const (μ₀ - r)
  have hcos : HasDerivAt (fun Ω' : ℝ ↦ A * Real.cos (Ω' * (μ₀ - r)))
      (-((μ₀ - r) * A * Real.sin (Ω * (μ₀ - r)))) Ω := by
    have h := ((Real.hasDerivAt_cos (Ω * (μ₀ - r))).comp Ω harg).const_mul A
    refine h.congr_deriv ?_
    ring
  have hcomb := hcos.const_add (-r)
  have hfn : (fun Ω' : ℝ ↦ -r + A * Real.cos (Ω' * (μ₀ - r))) =
      fun Ω' ↦ gNS μ₀ A Ω' r := by
    ext Ω'
    rw [gNS_apply]
  rwa [hfn] at hcomb

private lemma exists_local_C1_root_branch_gNS_aux {μ₀ A Ω₀ r₀ : ℝ}
    (hsign : ∀ s : ℝ, s = 1 ∨ s = -1 →
      0 < s * (-1 + Ω₀ * A * Real.sin (Ω₀ * (μ₀ - r₀))) →
      ∃ δ > 0, ∃ μ_r : ℝ → ℝ,
        μ_r Ω₀ = r₀ ∧
        (∀ Ω ∈ Ioo (Ω₀ - δ) (Ω₀ + δ), gNS μ₀ A Ω (μ_r Ω) = 0) ∧
        (∀ Ω ∈ Ioo (Ω₀ - δ) (Ω₀ + δ),
          HasDerivAt μ_r
            (-((μ₀ - μ_r Ω) * A * Real.sin (Ω * (μ₀ - μ_r Ω))) /
              (1 - Ω * A * Real.sin (Ω * (μ₀ - μ_r Ω)))) Ω) ∧
        ContinuousOn (deriv μ_r) (Ioo (Ω₀ - δ) (Ω₀ + δ)))
    (hden : 1 - Ω₀ * A * Real.sin (Ω₀ * (μ₀ - r₀)) ≠ 0) :
    ∃ δ > 0, ∃ μ_r : ℝ → ℝ,
      μ_r Ω₀ = r₀ ∧
      (∀ Ω ∈ Ioo (Ω₀ - δ) (Ω₀ + δ), gNS μ₀ A Ω (μ_r Ω) = 0) ∧
      (∀ Ω ∈ Ioo (Ω₀ - δ) (Ω₀ + δ),
        HasDerivAt μ_r
          (-((μ₀ - μ_r Ω) * A * Real.sin (Ω * (μ₀ - μ_r Ω))) /
            (1 - Ω * A * Real.sin (Ω * (μ₀ - μ_r Ω)))) Ω) ∧
      ContinuousOn (deriv μ_r) (Ioo (Ω₀ - δ) (Ω₀ + δ)) := by
  rcases lt_or_gt_of_ne hden with hlt | hgt
  · exact hsign 1 (Or.inl rfl) (by linarith)
  · exact hsign (-1) (Or.inr rfl) (by linarith)

/-- Local `C¹` implicit root branch existence for `gNS μ₀ A Ω r = 0` near any non-degenerate root
`(Ω₀, r₀)` with `1 - Ω₀ * A * sin(Ω₀ * (μ₀ - r₀)) ≠ 0` (`forcing+phase.tex`).
-/
theorem exists_local_C1_root_branch_gNS {μ₀ A Ω₀ r₀ : ℝ}
    (hroot : gNS μ₀ A Ω₀ r₀ = 0)
    (hden : 1 - Ω₀ * A * Real.sin (Ω₀ * (μ₀ - r₀)) ≠ 0) :
    ∃ δ > 0, ∃ μ_r : ℝ → ℝ,
      μ_r Ω₀ = r₀ ∧
      (∀ Ω ∈ Ioo (Ω₀ - δ) (Ω₀ + δ), gNS μ₀ A Ω (μ_r Ω) = 0) ∧
      (∀ Ω ∈ Ioo (Ω₀ - δ) (Ω₀ + δ),
        HasDerivAt μ_r
          (-((μ₀ - μ_r Ω) * A * Real.sin (Ω * (μ₀ - μ_r Ω))) /
            (1 - Ω * A * Real.sin (Ω * (μ₀ - μ_r Ω)))) Ω) ∧
      ContinuousOn (deriv μ_r) (Ioo (Ω₀ - δ) (Ω₀ + δ)) := by
  refine exists_local_C1_root_branch_gNS_aux ?_ hden
  intro s hs hs_pos
  let F : ℝ → ℝ → ℝ := fun Ω r ↦ s * gNS μ₀ A Ω r
  let Fr : ℝ → ℝ → ℝ := fun Ω r ↦ s * (-1 + Ω * A * Real.sin (Ω * (μ₀ - r)))
  let FΩ : ℝ → ℝ → ℝ := fun Ω r ↦ s * (-((μ₀ - r) * A * Real.sin (Ω * (μ₀ - r))))
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hFr_cont : Continuous (fun p : ℝ × ℝ ↦ Fr p.1 p.2) := by
    dsimp only [Fr]; fun_prop
  have hFΩ_cont : Continuous (fun p : ℝ × ℝ ↦ FΩ p.1 p.2) := by
    dsimp only [FΩ]; fun_prop
  set c : ℝ := Fr Ω₀ r₀ / 2
  have hc_pos : 0 < c := half_pos hs_pos
  have hnhds : ∀ᶠ p : ℝ × ℝ in 𝓝 (Ω₀, r₀), c < Fr p.1 p.2 :=
    (hFr_cont.continuousAt (x := (Ω₀, r₀))).eventually
      (lt_mem_nhds (by dsimp only [c]; linarith))
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
  set η : ℝ := ρ / 2
  have hη_pos : 0 < η := half_pos hρ_pos
  have hFr_box : ∀ Ω ∈ Icc (Ω₀ - η) (Ω₀ + η), ∀ r ∈ Icc (r₀ - η) (r₀ + η), c < Fr Ω r := by
    intro Ω hΩ r hr
    refine hball (y := (Ω, r)) ?_
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    have hη : η = ρ / 2 := rfl
    constructor <;> rw [abs_lt] <;> constructor <;> linarith [hΩ.1, hΩ.2, hr.1, hr.2, hη]
  have hF_deriv_r : ∀ Ω r, HasDerivAt (F Ω) (Fr Ω r) r := fun Ω r ↦
    (hasDerivAt_gNS μ₀ A Ω r).const_mul s
  have hF_deriv_Ω : ∀ Ω r, HasDerivAt (fun Ω' ↦ F Ω' r) (FΩ Ω r) Ω := fun Ω r ↦
    (hasDerivAt_gNS_param μ₀ A Ω r).const_mul s
  have hF_mono : ∀ Ω ∈ Icc (Ω₀ - η) (Ω₀ + η), StrictMonoOn (F Ω) (Icc (r₀ - η) (r₀ + η)) := by
    intro Ω hΩ
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((continuous_gNS μ₀ A Ω).const_mul s).continuousOn fun r hr ↦ ?_
    rw [(hF_deriv_r Ω r).deriv]
    exact hc_pos.trans (hFr_box Ω hΩ r (interior_subset hr))
  have hF_lo0 : F Ω₀ (r₀ - η) < 0 := by
    have h0 : F Ω₀ r₀ = 0 := by dsimp only [F]; rw [hroot, mul_zero]
    rw [← h0]
    exact hF_mono Ω₀ ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
  have hF_hi0 : 0 < F Ω₀ (r₀ + η) := by
    have h0 : F Ω₀ r₀ = 0 := by dsimp only [F]; rw [hroot, mul_zero]
    rw [← h0]
    exact hF_mono Ω₀ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, le_rfl⟩ (by linarith)
  have hcont_lo : Continuous (fun Ω ↦ F Ω (r₀ - η)) := by
    simp only [F, gNS_apply]; fun_prop
  have hcont_hi : Continuous (fun Ω ↦ F Ω (r₀ + η)) := by
    simp only [F, gNS_apply]; fun_prop
  have hlo_ev := hcont_lo.continuousAt.eventually (gt_mem_nhds hF_lo0)
  have hhi_ev := hcont_hi.continuousAt.eventually (lt_mem_nhds hF_hi0)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp (hlo_ev.and hhi_ev)
  set δ : ℝ := min η (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min hη_pos (half_pos hδ₁_pos)
  have hδ_le_η : δ ≤ η := min_le_left _ _
  have hsigns : ∀ Ω ∈ Icc (Ω₀ - δ) (Ω₀ + δ), F Ω (r₀ - η) < 0 ∧ 0 < F Ω (r₀ + η) := by
    intro Ω hΩ
    refine hδ₁ ?_
    rw [Real.dist_eq, abs_lt]
    have hδ_lt : δ < δ₁ := (min_le_right _ _).trans_lt (by linarith)
    exact ⟨by linarith [hΩ.1], by linarith [hΩ.2]⟩
  have hex : ∀ Ω ∈ Icc (Ω₀ - δ) (Ω₀ + δ),
      ∃ r ∈ Icc (r₀ - η) (r₀ + η), F Ω r = 0 := by
    intro Ω hΩ
    have hsgn := hsigns Ω hΩ
    have h0mem : (0 : ℝ) ∈ Icc (F Ω (r₀ - η)) (F Ω (r₀ + η)) := ⟨hsgn.1.le, hsgn.2.le⟩
    exact intermediate_value_Icc (by linarith)
      ((continuous_gNS μ₀ A Ω).const_mul s).continuousOn h0mem
  classical
  let μ_r : ℝ → ℝ := fun Ω ↦
    if h : Ω ∈ Icc (Ω₀ - δ) (Ω₀ + δ) then (hex Ω h).choose else r₀
  have hμ_mem : ∀ Ω ∈ Icc (Ω₀ - δ) (Ω₀ + δ), μ_r Ω ∈ Icc (r₀ - η) (r₀ + η) := by
    intro Ω hΩ
    dsimp only [μ_r]
    split_ifs
    exact (hex Ω hΩ).choose_spec.1
  have hμ_F : ∀ Ω ∈ Icc (Ω₀ - δ) (Ω₀ + δ), F Ω (μ_r Ω) = 0 := by
    intro Ω hΩ
    dsimp only [μ_r]
    split_ifs
    exact (hex Ω hΩ).choose_spec.2
  have hμ_gNS : ∀ Ω ∈ Icc (Ω₀ - δ) (Ω₀ + δ), gNS μ₀ A Ω (μ_r Ω) = 0 := by
    intro Ω hΩ
    have h := hμ_F Ω hΩ
    dsimp only [F] at h
    exact (mul_eq_zero.mp h).resolve_left hs_ne
  have hμ_Ω₀ : μ_r Ω₀ = r₀ := by
    have hΩ₀ : Ω₀ ∈ Icc (Ω₀ - δ) (Ω₀ + δ) := ⟨by linarith, by linarith⟩
    have hmono := hF_mono Ω₀ ⟨by linarith, by linarith⟩
    have h1 := hμ_F Ω₀ hΩ₀
    have h2 : F Ω₀ r₀ = 0 := by dsimp only [F]; rw [hroot, mul_zero]
    exact hmono.injOn (hμ_mem Ω₀ hΩ₀) ⟨by linarith, by linarith⟩ (h1.trans h2.symm)
  -- Mean value relation between any two points in `Icc (Ω₀ - δ) (Ω₀ + δ)`
  have hmvt : ∀ Ω₁ ∈ Icc (Ω₀ - δ) (Ω₀ + δ), ∀ Ω₂ ∈ Icc (Ω₀ - δ) (Ω₀ + δ),
      ∃ ξ ∈ Icc (min (μ_r Ω₁) (μ_r Ω₂)) (max (μ_r Ω₁) (μ_r Ω₂)),
      ∃ ζ ∈ Icc (min Ω₁ Ω₂) (max Ω₁ Ω₂),
        Fr Ω₁ ξ * (μ_r Ω₁ - μ_r Ω₂) = -FΩ ζ (μ_r Ω₂) * (Ω₁ - Ω₂) := by
    intro Ω₁ hΩ₁ Ω₂ hΩ₂
    have hr_mvt : ∃ ξ ∈ Icc (min (μ_r Ω₁) (μ_r Ω₂)) (max (μ_r Ω₁) (μ_r Ω₂)),
        F Ω₁ (μ_r Ω₁) - F Ω₁ (μ_r Ω₂) = Fr Ω₁ ξ * (μ_r Ω₁ - μ_r Ω₂) := by
      rcases lt_trichotomy (μ_r Ω₁) (μ_r Ω₂) with hlt | heq | hgt
      · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (F Ω₁) hlt
          ((continuous_gNS μ₀ A Ω₁).const_mul s).continuousOn
          (fun r _ ↦ (hF_deriv_r Ω₁ r).differentiableAt.differentiableWithinAt)
        rw [(hF_deriv_r Ω₁ ξ).deriv] at hslope
        refine ⟨ξ, ⟨by rw [min_eq_left hlt.le]; exact hξ.1.le,
          by rw [max_eq_right hlt.le]; exact hξ.2.le⟩, ?_⟩
        have hmul := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope
        linarith
      · refine ⟨μ_r Ω₁, by simp [heq], by simp [heq]⟩
      · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (F Ω₁) hgt
          ((continuous_gNS μ₀ A Ω₁).const_mul s).continuousOn
          (fun r _ ↦ (hF_deriv_r Ω₁ r).differentiableAt.differentiableWithinAt)
        rw [(hF_deriv_r Ω₁ ξ).deriv] at hslope
        refine ⟨ξ, ⟨by rw [min_eq_right hgt.le]; exact hξ.1.le,
          by rw [max_eq_left hgt.le]; exact hξ.2.le⟩, ?_⟩
        have hmul := (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hslope
        linarith
    have hΩ_mvt : ∃ ζ ∈ Icc (min Ω₁ Ω₂) (max Ω₁ Ω₂),
        F Ω₁ (μ_r Ω₂) - F Ω₂ (μ_r Ω₂) = FΩ ζ (μ_r Ω₂) * (Ω₁ - Ω₂) := by
      have hcontΩ : Continuous (fun Ω' ↦ F Ω' (μ_r Ω₂)) := by
        simp only [F, gNS_apply]; fun_prop
      rcases lt_trichotomy Ω₁ Ω₂ with hlt | heq | hgt
      · obtain ⟨ζ, hζ, hslope⟩ := exists_deriv_eq_slope (fun Ω' ↦ F Ω' (μ_r Ω₂)) hlt
          hcontΩ.continuousOn
          (fun Ω' _ ↦ (hF_deriv_Ω Ω' (μ_r Ω₂)).differentiableAt.differentiableWithinAt)
        rw [(hF_deriv_Ω ζ (μ_r Ω₂)).deriv] at hslope
        refine ⟨ζ, ⟨by rw [min_eq_left hlt.le]; exact hζ.1.le,
          by rw [max_eq_right hlt.le]; exact hζ.2.le⟩, ?_⟩
        have hmul := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope
        linarith
      · refine ⟨Ω₁, by simp [heq], by simp [heq]⟩
      · obtain ⟨ζ, hζ, hslope⟩ := exists_deriv_eq_slope (fun Ω' ↦ F Ω' (μ_r Ω₂)) hgt
          hcontΩ.continuousOn
          (fun Ω' _ ↦ (hF_deriv_Ω Ω' (μ_r Ω₂)).differentiableAt.differentiableWithinAt)
        rw [(hF_deriv_Ω ζ (μ_r Ω₂)).deriv] at hslope
        refine ⟨ζ, ⟨by rw [min_eq_right hgt.le]; exact hζ.1.le,
          by rw [max_eq_left hgt.le]; exact hζ.2.le⟩, ?_⟩
        have hmul := (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hslope
        linarith
    obtain ⟨ξ, hξ, hEqr⟩ := hr_mvt
    obtain ⟨ζ, hζ, hEqΩ⟩ := hΩ_mvt
    have h01 := hμ_F Ω₁ hΩ₁
    have h02 := hμ_F Ω₂ hΩ₂
    exact ⟨ξ, hξ, ζ, hζ, by linarith⟩
  -- Lipschitz continuity on `Icc (Ω₀ - δ) (Ω₀ + δ)`
  set M : ℝ := (|μ₀ - r₀| + η) * |A|
  have hFΩ_bound : ∀ Ω r, r ∈ Icc (r₀ - η) (r₀ + η) → |FΩ Ω r| ≤ M := by
    intro Ω r hr
    have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hdiff : |μ₀ - r| ≤ |μ₀ - r₀| + η := by
      have h1 : |r₀ - r| ≤ η := abs_le.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
      calc |μ₀ - r| = |(μ₀ - r₀) + (r₀ - r)| := by ring_nf
        _ ≤ |μ₀ - r₀| + |r₀ - r| := abs_add_le _ _
        _ ≤ |μ₀ - r₀| + η := by linarith
    dsimp only [FΩ]
    rw [abs_mul, hs1, one_mul, abs_neg, abs_mul, abs_mul]
    calc |μ₀ - r| * |A| * |Real.sin (Ω * (μ₀ - r))|
      _ ≤ |μ₀ - r| * |A| * 1 := by gcongr; exact Real.abs_sin_le_one _
      _ = |μ₀ - r| * |A| := mul_one _
      _ ≤ (|μ₀ - r₀| + η) * |A| := mul_le_mul_of_nonneg_right hdiff (abs_nonneg A)
  have hlip : ∀ Ω₁ ∈ Icc (Ω₀ - δ) (Ω₀ + δ), ∀ Ω₂ ∈ Icc (Ω₀ - δ) (Ω₀ + δ),
      |μ_r Ω₁ - μ_r Ω₂| ≤ (M / c) * |Ω₁ - Ω₂| := by
    intro Ω₁ hΩ₁ Ω₂ hΩ₂
    obtain ⟨ξ, hξ, ζ, _, hEq⟩ := hmvt Ω₁ hΩ₁ Ω₂ hΩ₂
    have hξ_box : ξ ∈ Icc (r₀ - η) (r₀ + η) := by
      have h1 := hμ_mem Ω₁ hΩ₁
      have h2 := hμ_mem Ω₂ hΩ₂
      exact ⟨(le_min h1.1 h2.1).trans hξ.1, hξ.2.trans (max_le h1.2 h2.2)⟩
    have hFr_gt : c < Fr Ω₁ ξ :=
      hFr_box Ω₁ ⟨by linarith [hΩ₁.1], by linarith [hΩ₁.2]⟩ ξ hξ_box
    have hEq_abs : |Fr Ω₁ ξ| * |μ_r Ω₁ - μ_r Ω₂| = |FΩ ζ (μ_r Ω₂)| * |Ω₁ - Ω₂| := by
      have h := congrArg abs hEq
      simpa only [abs_mul, abs_neg] using h
    have hFr_abs : c ≤ |Fr Ω₁ ξ| := by rw [abs_of_pos (hc_pos.trans hFr_gt)]; exact hFr_gt.le
    have hM : |FΩ ζ (μ_r Ω₂)| ≤ M := hFΩ_bound ζ (μ_r Ω₂) (hμ_mem Ω₂ hΩ₂)
    have hmul : c * |μ_r Ω₁ - μ_r Ω₂| ≤ M * |Ω₁ - Ω₂| := by
      calc c * |μ_r Ω₁ - μ_r Ω₂|
        _ ≤ |Fr Ω₁ ξ| * |μ_r Ω₁ - μ_r Ω₂| := mul_le_mul_of_nonneg_right hFr_abs (abs_nonneg _)
        _ = |FΩ ζ (μ_r Ω₂)| * |Ω₁ - Ω₂| := hEq_abs
        _ ≤ M * |Ω₁ - Ω₂| := mul_le_mul_of_nonneg_right hM (abs_nonneg _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
    linarith
  have hμ_cont : ContinuousOn μ_r (Ioo (Ω₀ - δ) (Ω₀ + δ)) := by
    intro Ω hΩ
    refine ContinuousAt.continuousWithinAt ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    let L : ℝ := max (M / c) 1
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let d : ℝ := min (min (Ω - (Ω₀ - δ)) ((Ω₀ + δ) - Ω)) (ε / L)
    have hd_pos : 0 < d :=
      lt_min (lt_min (sub_pos.mpr hΩ.1) (sub_pos.mpr hΩ.2)) (div_pos hε hL_pos)
    refine ⟨d, hd_pos, fun Ω' hΩ' ↦ ?_⟩
    rw [Real.dist_eq] at hΩ' ⊢
    have hΩ'_mem : Ω' ∈ Icc (Ω₀ - δ) (Ω₀ + δ) := by
      have h1 : d ≤ Ω - (Ω₀ - δ) := (min_le_left _ _).trans (min_le_left _ _)
      have h2 : d ≤ (Ω₀ + δ) - Ω := (min_le_left _ _).trans (min_le_right _ _)
      exact ⟨by linarith [(abs_lt.mp hΩ').1], by linarith [(abs_lt.mp hΩ').2]⟩
    have hbd := hlip Ω' hΩ'_mem Ω (Ioo_subset_Icc_self hΩ)
    have hleL : M / c ≤ L := le_max_left _ _
    have hlt_ε : |Ω' - Ω| < ε / L := hΩ'.trans_le (min_le_right _ _)
    calc |μ_r Ω' - μ_r Ω| ≤ (M / c) * |Ω' - Ω| := hbd
      _ ≤ L * |Ω' - Ω| := mul_le_mul_of_nonneg_right hleL (abs_nonneg _)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hlt_ε hL_pos
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'
  -- Differentiability on `Ioo (Ω₀ - δ) (Ω₀ + δ)` via MVT squeeze
  have hμ_deriv : ∀ Ω ∈ Ioo (Ω₀ - δ) (Ω₀ + δ),
      HasDerivAt μ_r (-FΩ Ω (μ_r Ω) / Fr Ω (μ_r Ω)) Ω := by
    intro Ω hΩ
    rw [hasDerivAt_iff_tendsto_slope]
    have hmem_nhds : Ioo (Ω₀ - δ) (Ω₀ + δ) ∈ 𝓝 Ω := Ioo_mem_nhds hΩ.1 hΩ.2
    have hFr_pos : 0 < Fr Ω (μ_r Ω) := hc_pos.trans
      (hFr_box Ω ⟨by linarith [hΩ.1], by linarith [hΩ.2]⟩ (μ_r Ω)
        (hμ_mem Ω (Ioo_subset_Icc_self hΩ)))
    -- Quotient map `(p, q) ↦ -FΩ p.1 p.2 / Fr q.1 q.2`, continuous at `((Ω, μ_r Ω), (Ω, μ_r Ω))`
    let Q : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z ↦ -FΩ z.1.1 z.1.2 / Fr z.2.1 z.2.2
    have hQ_cont : ContinuousAt Q ((Ω, μ_r Ω), (Ω, μ_r Ω)) :=
      ((hFΩ_cont.comp continuous_fst).neg.continuousAt).div
        ((hFr_cont.comp continuous_snd).continuousAt) hFr_pos.ne'
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨γ, hγ_pos, hγ⟩ := Metric.continuousAt_iff.mp hQ_cont ε hε
    have hμ_at : ContinuousAt μ_r Ω :=
      hμ_cont.continuousAt hmem_nhds
    obtain ⟨γ₁, hγ₁_pos, hγ₁⟩ := Metric.continuousAt_iff.mp hμ_at γ hγ_pos
    let r_nbhd : ℝ := min (min (Ω - (Ω₀ - δ)) ((Ω₀ + δ) - Ω)) (min γ γ₁)
    have hr_pos : 0 < r_nbhd :=
      lt_min (lt_min (sub_pos.mpr hΩ.1) (sub_pos.mpr hΩ.2)) (lt_min hγ_pos hγ₁_pos)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds Ω hr_pos),
      self_mem_nhdsWithin] with Ω' hΩ'_ball hΩ'_ne
    have hΩ'_dist : |Ω' - Ω| < r_nbhd := by simpa [Metric.mem_ball, Real.dist_eq] using hΩ'_ball
    have hΩ'_Icc : Ω' ∈ Icc (Ω₀ - δ) (Ω₀ + δ) := by
      have h1 : r_nbhd ≤ Ω - (Ω₀ - δ) := (min_le_left _ _).trans (min_le_left _ _)
      have h2 : r_nbhd ≤ (Ω₀ + δ) - Ω := (min_le_left _ _).trans (min_le_right _ _)
      exact ⟨by linarith [(abs_lt.mp hΩ'_dist).1], by linarith [(abs_lt.mp hΩ'_dist).2]⟩
    obtain ⟨ξ, hξ, ζ, hζ, hEq⟩ := hmvt Ω' hΩ'_Icc Ω (Ioo_subset_Icc_self hΩ)
    have hξ_box : ξ ∈ Icc (r₀ - η) (r₀ + η) := by
      have h1 := hμ_mem Ω' hΩ'_Icc
      have h2 := hμ_mem Ω (Ioo_subset_Icc_self hΩ)
      exact ⟨(le_min h1.1 h2.1).trans hξ.1, hξ.2.trans (max_le h1.2 h2.2)⟩
    have hFr_ne : Fr Ω' ξ ≠ 0 :=
      (hc_pos.trans (hFr_box Ω' ⟨by linarith [hΩ'_Icc.1], by linarith [hΩ'_Icc.2]⟩ ξ hξ_box)).ne'
    have hsub_ne : Ω' - Ω ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hΩ'_ne)
    have hslope_eq : slope μ_r Ω Ω' = Q ((ζ, μ_r Ω), (Ω', ξ)) := by
      rw [slope_def_field]
      dsimp only [Q]
      rw [div_eq_div_iff hsub_ne hFr_ne]
      linarith
    rw [hslope_eq]
    refine hγ ?_
    rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    have hΩ'_lt_γ : |Ω' - Ω| < γ := hΩ'_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hΩ'_lt_γ₁ : |Ω' - Ω| < γ₁ :=
      hΩ'_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hμ'_lt_γ : |μ_r Ω' - μ_r Ω| < γ := by
      have h := hγ₁ (by simpa [Real.dist_eq] using hΩ'_lt_γ₁)
      simpa [Real.dist_eq] using h
    have hζ_lt : dist ζ Ω < γ := by
      have hΩ'_lo : Ω - γ < Ω' := by linarith [(abs_lt.mp hΩ'_lt_γ).1]
      have hΩ'_hi : Ω' < Ω + γ := by linarith [(abs_lt.mp hΩ'_lt_γ).2]
      rw [Real.dist_eq, abs_lt]
      constructor
      · have h1 := (lt_min hΩ'_lo (by linarith : Ω - γ < Ω)).trans_le hζ.1
        linarith
      · have h2 := hζ.2.trans_lt (max_lt hΩ'_hi (by linarith : Ω < Ω + γ))
        linarith
    have hξ_lt : dist ξ (μ_r Ω) < γ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · have hlo : μ_r Ω - γ < min (μ_r Ω') (μ_r Ω) :=
          lt_min (by linarith [(abs_lt.mp hμ'_lt_γ).1]) (by linarith)
        linarith [hξ.1]
      · have hhi : max (μ_r Ω') (μ_r Ω) < μ_r Ω + γ :=
          max_lt (by linarith [(abs_lt.mp hμ'_lt_γ).2]) (by linarith)
        linarith [hξ.2]
    refine ⟨⟨hζ_lt, by simp [hγ_pos]⟩, ⟨by simpa [Real.dist_eq] using hΩ'_lt_γ, hξ_lt⟩⟩
  have hquot_eq : ∀ Ω ∈ Ioo (Ω₀ - δ) (Ω₀ + δ),
      -FΩ Ω (μ_r Ω) / Fr Ω (μ_r Ω) =
        -((μ₀ - μ_r Ω) * A * Real.sin (Ω * (μ₀ - μ_r Ω))) /
          (1 - Ω * A * Real.sin (Ω * (μ₀ - μ_r Ω))) := by
    intro Ω hΩ
    have hFr_ne : Fr Ω (μ_r Ω) ≠ 0 :=
      (hc_pos.trans (hFr_box Ω ⟨by linarith [hΩ.1], by linarith [hΩ.2]⟩ (μ_r Ω)
        (hμ_mem Ω (Ioo_subset_Icc_self hΩ)))).ne'
    have hden_ne : 1 - Ω * A * Real.sin (Ω * (μ₀ - μ_r Ω)) ≠ 0 := by
      intro h0
      apply hFr_ne
      dsimp only [Fr]
      have : -1 + Ω * A * Real.sin (Ω * (μ₀ - μ_r Ω)) = 0 := by linarith
      rw [this, mul_zero]
    dsimp only [FΩ, Fr]
    rw [div_eq_div_iff hFr_ne hden_ne]
    ring
  refine ⟨δ, hδ_pos, μ_r, hμ_Ω₀, fun Ω hΩ ↦ hμ_gNS Ω (Ioo_subset_Icc_self hΩ),
    fun Ω hΩ ↦ (hμ_deriv Ω hΩ).congr_deriv (hquot_eq Ω hΩ), ?_⟩
  have hderiv_eqOn : EqOn (deriv μ_r) (fun Ω ↦ -FΩ Ω (μ_r Ω) / Fr Ω (μ_r Ω))
      (Ioo (Ω₀ - δ) (Ω₀ + δ)) := fun Ω hΩ ↦ (hμ_deriv Ω hΩ).deriv
  refine ContinuousOn.congr ?_ hderiv_eqOn
  have hpair : ContinuousOn (fun Ω ↦ (Ω, μ_r Ω)) (Ioo (Ω₀ - δ) (Ω₀ + δ)) :=
    continuousOn_id.prodMk hμ_cont
  refine (hFΩ_cont.comp_continuousOn hpair).neg.div (hFr_cont.comp_continuousOn hpair)
    fun Ω hΩ ↦ ?_
  exact (hc_pos.trans (hFr_box Ω ⟨by linarith [hΩ.1], by linarith [hΩ.2]⟩ (μ_r Ω)
    (hμ_mem Ω (Ioo_subset_Icc_self hΩ)))).ne'

/-- Exact branch-sign equivalence (`forcing+phase.tex`, lines 111–115): on a root with
`g_NS'(μ_r) < 0` (i.e. `1 - Ω A sin(Ω(μ₀ - μ_r)) > 0`), `μ_r < μ₀`, and `A > 0`, the implicit
derivative `∂μ_r/∂Ω` is strictly positive if and only if `sin(Ω(μ₀ - μ_r)) < 0`. -/
theorem deriv_root_gNS_pos_iff {μ₀ A Ω μ_r : ℝ}
    (hden : 0 < 1 - Ω * A * Real.sin (Ω * (μ₀ - μ_r)))
    (hμ : μ_r < μ₀) (hA : 0 < A) :
    0 < -((μ₀ - μ_r) * A * Real.sin (Ω * (μ₀ - μ_r))) /
      (1 - Ω * A * Real.sin (Ω * (μ₀ - μ_r))) ↔
      Real.sin (Ω * (μ₀ - μ_r)) < 0 := by
  rw [div_pos_iff_of_pos_right hden, neg_pos]
  have hpos : 0 < (μ₀ - μ_r) * A := mul_pos (sub_pos.mpr hμ) hA
  constructor
  · intro h
    by_contra! hge
    linarith [mul_nonneg hpos.le hge]
  · intro h
    exact mul_neg_of_pos_of_neg hpos h

/-- Discrepancy counterexample for `forcing+phase.tex`, line 115: at `μ₀ = 2, A = 1, Ω = 1 / 2`,
there exist a root `μ_r ∈ (0, 1)` of `g_NS` and a local `C¹` root branch `r` through
`(1 / 2, μ_r)` satisfying `g_NS'(μ_r) < 0` (`1 - Ω A sin(...) > 0`), `μ_r < μ₀`, `0 < A`,
`0 < Ω`, YET `sin(Ω(μ₀ - μ_r)) > 0` and `deriv r (1 / 2) < 0`. Thus the phase condition
`sin(Ω(μ₀ - μ_r)) < 0` is genuinely required for `∂μ_r/∂Ω > 0`. -/
theorem deriv_root_gNS_sign_counterexample :
    ∃ μ_r ∈ Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ r : ℝ → ℝ,
      r (1 / 2) = μ_r ∧
      gNS 2 1 (1 / 2) μ_r = 0 ∧
      deriv (gNS 2 1 (1 / 2)) μ_r < 0 ∧
      0 < Real.sin ((1 / 2) * (2 - μ_r)) ∧
      (∀ Ω ∈ Ioo (1 / 2 - δ) (1 / 2 + δ), gNS 2 1 Ω (r Ω) = 0) ∧
      deriv r (1 / 2) < 0 := by
  have hpi_gt : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have h0 : 0 < gNS 2 1 (1 / 2) 0 := by
    rw [gNS_apply]
    have hcos : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    norm_num
    exact hcos
  have h1 : gNS 2 1 (1 / 2) 1 < 0 := by
    rw [gNS_apply]
    have hcos : Real.cos (1 / 2) < 1 := by
      have h := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
        ⟨by norm_num, by linarith⟩ (by norm_num : (0 : ℝ) < 1 / 2)
      simpa [Real.cos_zero] using h
    norm_num
    linarith
  obtain ⟨μ_r, hμ_mem, hroot⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    (continuous_gNS 2 1 (1 / 2)).continuousOn ⟨h1.le, h0.le⟩
  have hμ_Ioo : μ_r ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hμ_mem.1 fun heq ↦ h0.ne' (heq.symm ▸ hroot),
      lt_of_le_of_ne hμ_mem.2 fun heq ↦ h1.ne (heq ▸ hroot)⟩
  have hsin_pos : 0 < Real.sin ((1 / 2) * (2 - μ_r)) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hμ_Ioo.2]) (by linarith [hμ_Ioo.1])
  have hden_pos : 0 < 1 - (1 / 2 : ℝ) * 1 * Real.sin ((1 / 2) * (2 - μ_r)) := by
    have hle : Real.sin ((1 / 2) * (2 - μ_r)) ≤ 1 := Real.sin_le_one _
    linarith
  have hd_neg : deriv (gNS 2 1 (1 / 2)) μ_r < 0 := by
    rw [deriv_gNS_lt_zero_iff]
    linarith
  obtain ⟨δ, hδ, r, hr0, hr_root, hr_deriv, _⟩ :=
    exists_local_C1_root_branch_gNS hroot hden_pos.ne'
  have hr'_neg : deriv r (1 / 2) < 0 := by
    have hmem : (1 / 2 : ℝ) ∈ Ioo (1 / 2 - δ) (1 / 2 + δ) := ⟨by linarith, by linarith⟩
    rw [(hr_deriv (1 / 2) hmem).deriv, hr0]
    exact div_neg_of_neg_of_pos
      (neg_neg_of_pos (mul_pos (mul_pos (by linarith [hμ_Ioo.2]) one_pos) hsin_pos)) hden_pos
  exact ⟨μ_r, hμ_Ioo, δ, hδ, r, hr0, hroot, hd_neg, hsin_pos, hr_root, hr'_neg⟩

/-- Positive non-vacuity witness for the rising branch (`forcing+phase.tex:111-115`):
at `μ₀ = 5, A = 1, Ω = 1`, there exist a root `μ_r ∈ (0, 1)` of `g_NS` and a local `C¹` root
branch `r` through `(1, μ_r)` with `g_NS'(μ_r) < 0`, `sin(Ω (μ₀ - μ_r)) < 0`, and
`0 < ∂μ_r/∂Ω`. -/
theorem exists_rising_root_branch_gNS :
    ∃ μ_r ∈ Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ r : ℝ → ℝ,
      r 1 = μ_r ∧
      gNS 5 1 1 μ_r = 0 ∧
      deriv (gNS 5 1 1) μ_r < 0 ∧
      Real.sin (1 * (5 - μ_r)) < 0 ∧
      (∀ Ω ∈ Ioo (1 - δ) (1 + δ), gNS 5 1 Ω (r Ω) = 0) ∧
      0 < deriv r 1 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have h0 : 0 < gNS 5 1 1 0 := by
    rw [gNS_apply]
    have hcos : 0 < Real.cos (2 * Real.pi - 5) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [show 1 * (5 - (0 : ℝ)) = 5 by ring, ← Real.cos_two_pi_sub 5]
    linarith
  have h1 : gNS 5 1 1 1 < 0 := by
    rw [gNS_apply]
    have hcos : 0 < Real.cos (4 - Real.pi) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hneg : Real.cos 4 < 0 := by
      have h : Real.cos 4 = -Real.cos (4 - Real.pi) := by
        have h' := Real.cos_add_pi (4 - Real.pi)
        rwa [sub_add_cancel] at h'
      linarith
    norm_num at hneg ⊢
    linarith
  obtain ⟨μ_r, hμ_mem, hroot⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    (continuous_gNS 5 1 1).continuousOn ⟨h1.le, h0.le⟩
  have hμ_Ioo : μ_r ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hμ_mem.1 fun heq ↦ h0.ne' (heq.symm ▸ hroot),
     lt_of_le_of_ne hμ_mem.2 fun heq ↦ h1.ne (heq ▸ hroot)⟩
  have hsin_neg : Real.sin (1 * (5 - μ_r)) < 0 := by
    have harg : 2 * Real.pi - 1 * (5 - μ_r) ∈ Ioo 0 Real.pi := by
      constructor <;> linarith [hμ_Ioo.1, hμ_Ioo.2]
    have hpos : 0 < Real.sin (2 * Real.pi - 1 * (5 - μ_r)) :=
      Real.sin_pos_of_pos_of_lt_pi harg.1 harg.2
    rw [Real.sin_two_pi_sub] at hpos
    linarith
  have hden_pos : 0 < 1 - 1 * 1 * Real.sin (1 * (5 - μ_r)) := by linarith
  have hd_neg : deriv (gNS 5 1 1) μ_r < 0 := by
    rw [deriv_gNS_lt_zero_iff]
    linarith
  obtain ⟨δ, hδ, r, hr0, hr_root, hr_deriv, _⟩ :=
    exists_local_C1_root_branch_gNS hroot hden_pos.ne'
  have hr'_pos : 0 < deriv r 1 := by
    have hmem : (1 : ℝ) ∈ Ioo (1 - δ) (1 + δ) := ⟨by linarith, by linarith⟩
    rw [(hr_deriv 1 hmem).deriv, hr0]
    exact (deriv_root_gNS_pos_iff hden_pos (by linarith [hμ_Ioo.2]) one_pos).mpr hsin_neg
  exact ⟨μ_r, hμ_Ioo, δ, hδ, r, hr0, hroot, hd_neg, hsin_neg, hr_root, hr'_pos⟩

end Papers.arxiv_2305_09902
