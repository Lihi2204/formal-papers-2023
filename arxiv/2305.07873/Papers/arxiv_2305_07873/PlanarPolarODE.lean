module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yagub N. Aliyev, "Geometric Properties of
   Planar and Spherical Interception Curves", arXiv:2305.07873 (v1),
   https://arxiv.org/abs/2305.07873, DOI: https://doi.org/10.3390/axioms12070704. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Planar Interception Curve: Polar ODE and Series Expansion

Formalization of the polar arc-length equation `(1)`, polar differential equation `(2)`,
Maclaurin series expansion `r_1(θ) = θ + θ^3 / 6 + 7 θ^5 / 40 + 43 θ^7 / 720 + O(θ^9)`,
and non-intersection remark from Section 2 of Yagub N. Aliyev,
*Geometric Properties of Planar and Spherical Interception Curves* (`arXiv:2305.07873v1`).

## Main definitions

* `Papers.«arxiv-2305.07873».SatisfiesPolarArcLength` — polar arc-length integral `(1)`.
* `Papers.«arxiv-2305.07873».SatisfiesPolarInterceptionODE` — polar differential equation `(2)`.
* `Papers.«arxiv-2305.07873».planarPolarSeries` — four-term Maclaurin polynomial
  `θ + θ^3 / 6 + 7 θ^5 / 40 + 43 θ^7 / 720`.

## Main results

* `Papers.«arxiv-2305.07873».polar_arcLength_imp_ODE` — differentiating `(1)` yields `(2)`.
* `Papers.«arxiv-2305.07873».polar_arcLength_nonintersect` — no `C^1` solution of `(1)` meets
  `x = 1` on `(0, π/2)`.
* `Papers.«arxiv-2305.07873».polar_ode_initial_derivatives` — any `C^4` solution to `(2)` with
  `r(0) = 0` satisfies `r'(0) = ±1`, `r''(0) = 0`, and `r'''(0) = r'(0)`.
* `Papers.«arxiv-2305.07873».planarPolarSeries_residual_isBigO` — `planarPolarSeries` solves `(2)`
  around `0` up to `O(θ^8)`.
* `Papers.«arxiv-2305.07873».polar_ode_taylor_expansion` — any `C^8` solution to `(2)` with
  `r(0) = 0` satisfies `r^{(4)}(0) = 0`, `r^{(5)}(0) = 21 r'(0)`, `r^{(6)}(0) = 0`,
  `r^{(7)}(0) = 301 r'(0)`, `r^{(8)}(0) = 0`, and `r(θ) - r'(0) planarPolarSeries θ = O(θ^9)`.

## Source correspondence

* Section 2 (`\label{sec2}`): Equations `(1)`–`(2)`, series expansion, and non-intersection remark.
-/

open scoped Asymptotics Real
open Asymptotics Filter MeasureTheory Set

public section

namespace Papers.arxiv_2305_07873

/-! ### Polar ODE `(2)` and Series Expansion -/

/-- Polar arc-length integral identity `(1)`:
`∫_0^θ √(r(t)^2 + (r'(t))^2) dt = tan θ`. -/
def SatisfiesPolarArcLength (r : ℝ → ℝ) (θ : ℝ) : Prop :=
  ∫ t in (0 : ℝ)..θ, Real.sqrt (r t ^ 2 + deriv r t ^ 2) = Real.tan θ

lemma SatisfiesPolarArcLength_def (r : ℝ → ℝ) (θ : ℝ) :
    SatisfiesPolarArcLength r θ ↔
      ∫ t in (0 : ℝ)..θ, Real.sqrt (r t ^ 2 + deriv r t ^ 2) = Real.tan θ :=
  Iff.rfl

/-- Polar differential equation `(2)` for the planar interception curve:
`r(θ)^2 + (r'(θ))^2 = 1 / cos^4 θ` on `(0, π/2)` with `r(0) = 0`. -/
def SatisfiesPolarInterceptionODE (r : ℝ → ℝ) : Prop :=
  r 0 = 0 ∧ ∀ θ ∈ Ioo (0 : ℝ) (π / 2),
    DifferentiableAt ℝ r θ ∧ r θ ^ 2 + deriv r θ ^ 2 = 1 / Real.cos θ ^ 4

lemma SatisfiesPolarInterceptionODE_def (r : ℝ → ℝ) :
    SatisfiesPolarInterceptionODE r ↔
      r 0 = 0 ∧ ∀ θ ∈ Ioo (0 : ℝ) (π / 2),
        DifferentiableAt ℝ r θ ∧ r θ ^ 2 + deriv r θ ^ 2 = 1 / Real.cos θ ^ 4 :=
  Iff.rfl

/-- Differentiating the polar arc-length equation `(1)` yields the polar ODE `(2)` on `(0, π/2)`. -/
theorem polar_arcLength_imp_ODE {r : ℝ → ℝ} (hr0 : r 0 = 0)
    (hr : ContDiffOn ℝ 1 r (Ico 0 (Real.pi / 2)))
    (harc : ∀ θ ∈ Ico (0 : ℝ) (Real.pi / 2), SatisfiesPolarArcLength r θ) :
    SatisfiesPolarInterceptionODE r := by
  have huniq : UniqueDiffOn ℝ (Ico (0 : ℝ) (Real.pi / 2)) := uniqueDiffOn_Ico 0 (Real.pi / 2)
  have hr_at : ∀ t ∈ Ioo (0 : ℝ) (Real.pi / 2), ContDiffAt ℝ 1 r t := fun t ht ↦
    hr.contDiffAt (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ico_self)
  have hr_diff : ∀ t ∈ Ioo (0 : ℝ) (Real.pi / 2), DifferentiableAt ℝ r t := fun t ht ↦
    (hr_at t ht).differentiableAt one_ne_zero
  let g : ℝ → ℝ := derivWithin r (Ico 0 (Real.pi / 2))
  have hg_cont : ContinuousOn g (Ico 0 (Real.pi / 2)) :=
    hr.continuousOn_derivWithin huniq le_rfl
  have hg_eq : ∀ t ∈ Ioo (0 : ℝ) (Real.pi / 2), g t = deriv r t := fun t ht ↦
    (hr_diff t ht).derivWithin (huniq t (Ioo_subset_Ico_self ht))
  let f₀ : ℝ → ℝ := fun t ↦ Real.sqrt (r t ^ 2 + g t ^ 2)
  have hf₀_cont : ContinuousOn f₀ (Ico 0 (Real.pi / 2)) :=
    ((hr.continuousOn.pow 2).add (hg_cont.pow 2)).sqrt
  have harc₀ : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / 2), ∫ t in (0 : ℝ)..s, f₀ t = Real.tan s := by
    intro s hs
    have hcongr : (Ioo (0 : ℝ) s).EqOn f₀ (fun t ↦ Real.sqrt (r t ^ 2 + deriv r t ^ 2)) := by
      intro t ht
      simp only [f₀, hg_eq t ⟨ht.1, ht.2.trans hs.2⟩]
    rw [intervalIntegral.integral_congr_Ioo_of_le hs.1.le hcongr]
    exact harc s ⟨hs.1.le, hs.2⟩
  refine ⟨hr0, fun θ hθ ↦ ⟨hr_diff θ hθ, ?_⟩⟩
  have hnhds : Ico (0 : ℝ) (Real.pi / 2) ∈ nhds θ :=
    mem_of_superset (isOpen_Ioo.mem_nhds hθ) Ioo_subset_Ico_self
  have hint_deriv : HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, f₀ t) (f₀ θ) θ :=
    intervalIntegral.integral_hasDerivAt_right
      ((hf₀_cont.mono (Icc_subset_Ico_right hθ.2)).intervalIntegrable_of_Icc hθ.1.le)
      ((hf₀_cont.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo θ hθ)
      (hf₀_cont.continuousAt hnhds)
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have htan_deriv : HasDerivAt Real.tan (1 / Real.cos θ ^ 2) θ := by
    have hd := (Real.hasDerivAt_sin θ).div (Real.hasDerivAt_cos θ) hcos_pos.ne'
    have htan_fn : (Real.sin / Real.cos : ℝ → ℝ) = Real.tan :=
      (funext Real.tan_eq_sin_div_cos).symm
    rw [htan_fn] at hd
    convert hd using 1
    have htrig := Real.sin_sq_add_cos_sq θ
    field_simp [hcos_pos.ne']
    linarith
  have hev : (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, f₀ t) =ᶠ[nhds θ] Real.tan := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with s hs
    exact harc₀ s hs
  have hfeq : f₀ θ = 1 / Real.cos θ ^ 2 := by
    rw [← hint_deriv.deriv, (htan_deriv.congr_of_eventuallyEq hev).deriv]
  have hsq : f₀ θ ^ 2 = (1 / Real.cos θ ^ 2) ^ 2 := congrArg (· ^ 2) hfeq
  dsimp [f₀] at hsq
  rw [hg_eq θ hθ, Real.sq_sqrt (by positivity)] at hsq
  rw [hsq]
  ring

/-- Non-intersection remark from Section 2: any `C^1` solution on `[0, θ]` to the polar
arc-length equation `(1)` with `r(0) = 0` satisfies `|r(θ)| * cos θ < 1` on `(0, π/2)`, so it
cannot meet `x = 1`. -/
theorem polar_arcLength_nonintersect {r : ℝ → ℝ} (hr0 : r 0 = 0)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) (hr : ContDiffOn ℝ 1 r (Icc 0 θ))
    (harc : SatisfiesPolarArcLength r θ) :
    |r θ| * Real.cos θ < 1 := by
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) θ) := uniqueDiffOn_Icc hθ.1
  let g : ℝ → ℝ := derivWithin r (Icc 0 θ)
  have hg_cont : ContinuousOn g (Icc 0 θ) :=
    hr.continuousOn_derivWithin huniq le_rfl
  have hg_eq : ∀ t ∈ Ioo (0 : ℝ) θ, g t = deriv r t := by
    intro t ht
    have hnhds : Icc (0 : ℝ) θ ∈ nhds t :=
      mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
    have hdiff : DifferentiableAt ℝ r t := (hr.contDiffAt hnhds).differentiableAt one_ne_zero
    exact hdiff.derivWithin (huniq t (Ioo_subset_Icc_self ht))
  have hFTC : ∫ t in (0 : ℝ)..θ, g t = r θ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1.le hr.continuousOn
      (fun t ht ↦ by
        have hnhds : Icc (0 : ℝ) θ ∈ nhds t :=
          mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
        have hdiff : DifferentiableAt ℝ r t := (hr.contDiffAt hnhds).differentiableAt one_ne_zero
        simpa only [hg_eq t ht] using hdiff.hasDerivAt)
      (hg_cont.intervalIntegrable_of_Icc hθ.1.le)
    linarith [hr0]
  have habs_le : |r θ| ≤ ∫ t in (0 : ℝ)..θ, Real.sqrt (r t ^ 2 + g t ^ 2) := by
    rw [← hFTC]
    calc |∫ t in (0 : ℝ)..θ, g t|
        ≤ ∫ t in (0 : ℝ)..θ, |g t| :=
          intervalIntegral.abs_integral_le_integral_abs hθ.1.le
      _ ≤ ∫ t in (0 : ℝ)..θ, Real.sqrt (r t ^ 2 + g t ^ 2) := by
          refine intervalIntegral.integral_mono_on hθ.1.le
            (hg_cont.abs.intervalIntegrable_of_Icc hθ.1.le)
            (((hr.continuousOn.pow 2).add (hg_cont.pow 2)).sqrt.intervalIntegrable_of_Icc
              hθ.1.le)
            fun t _ ↦ ?_
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (r t)])
  have harc' : ∫ t in (0 : ℝ)..θ, Real.sqrt (r t ^ 2 + g t ^ 2) = Real.tan θ := by
    have hcongr : (Ioo (0 : ℝ) θ).EqOn (fun t ↦ Real.sqrt (r t ^ 2 + g t ^ 2))
        (fun t ↦ Real.sqrt (r t ^ 2 + deriv r t ^ 2)) := by
      intro t ht
      simp only [hg_eq t ht]
    rw [intervalIntegral.integral_congr_Ioo_of_le hθ.1.le hcongr]
    exact harc
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hsin_lt : Real.sin θ < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hθ.1, Real.pi_pos]) le_rfl hθ.2
  calc |r θ| * Real.cos θ
      ≤ Real.tan θ * Real.cos θ := by nlinarith [habs_le, harc']
    _ = Real.sin θ := by rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_pos.ne']
    _ < 1 := hsin_lt

/-- Four-term Maclaurin polynomial `θ + θ^3 / 6 + 7 θ^5 / 40 + 43 θ^7 / 720` from Section 2. -/
@[expose] noncomputable def planarPolarSeries (θ : ℝ) : ℝ :=
  θ + θ ^ 3 / 6 + 7 * θ ^ 5 / 40 + 43 * θ ^ 7 / 720

lemma planarPolarSeries_def :
    planarPolarSeries = fun θ : ℝ ↦
      θ + θ ^ 3 / 6 + 7 * θ ^ 5 / 40 + 43 * θ ^ 7 / 720 :=
  rfl

@[simp]
lemma planarPolarSeries_apply (θ : ℝ) :
    planarPolarSeries θ = θ + θ ^ 3 / 6 + 7 * θ ^ 5 / 40 + 43 * θ ^ 7 / 720 :=
  rfl

/-- Derivative of `planarPolarSeries`. -/
lemma hasDerivAt_planarPolarSeries (θ : ℝ) :
    HasDerivAt planarPolarSeries
      (1 + θ ^ 2 / 2 + 7 * θ ^ 4 / 8 + 301 * θ ^ 6 / 720) θ := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ t) 1 θ := hasDerivAt_id θ
  have hd3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6) (3 * θ ^ 2 / 6) θ := by
    simpa using (hasDerivAt_pow 3 θ).div_const 6
  have hd5 : HasDerivAt (fun t : ℝ ↦ 7 * t ^ 5 / 40) (7 * (5 * θ ^ 4) / 40) θ := by
    simpa using ((hasDerivAt_pow 5 θ).const_mul 7).div_const 40
  have hd7 : HasDerivAt (fun t : ℝ ↦ 43 * t ^ 7 / 720) (43 * (7 * θ ^ 6) / 720) θ := by
    simpa using ((hasDerivAt_pow 7 θ).const_mul 43).div_const 720
  have hsum : HasDerivAt
      (fun t : ℝ ↦ t + t ^ 3 / 6 + 7 * t ^ 5 / 40 + 43 * t ^ 7 / 720)
      (1 + 3 * θ ^ 2 / 6 + 7 * (5 * θ ^ 4) / 40 + 43 * (7 * θ ^ 6) / 720) θ :=
    ((hd1.add hd3).add hd5).add hd7
  have hfn : (fun t : ℝ ↦ t + t ^ 3 / 6 + 7 * t ^ 5 / 40 + 43 * t ^ 7 / 720) =
      planarPolarSeries := by
    ext t
    simp [planarPolarSeries]
  rw [hfn] at hsum
  convert hsum using 1
  ring

/-- Algebraic verification of the Taylor jet coefficients `(1, 1/6, 7/40, 43/720)`:
`r_1(θ)^2 + r_1'(θ)^2` matches `sec^4 θ = 1 + 2 θ^2 + 7/3 θ^4 + 94/45 θ^6 + O(θ^8)`. -/
lemma planarPolarSeries_residual_identity (θ : ℝ) :
    planarPolarSeries θ ^ 2 +
        (1 + θ ^ 2 / 2 + 7 * θ ^ 4 / 8 + 301 * θ ^ 6 / 720) ^ 2 =
      1 + 2 * θ ^ 2 + 7 * θ ^ 4 / 3 + 94 * θ ^ 6 / 45 +
        θ ^ 8 * (1307 / 960 + 8447 * θ ^ 2 / 10800 +
          101437 * θ ^ 4 / 518400 + 1849 * θ ^ 6 / 518400) := by
  unfold planarPolarSeries
  ring

/-- Any `C^4` solution to `r(θ)^2 + (r'(θ))^2 = 1 / cos^4 θ` around `0` with `r(0) = 0` satisfies
`r'(0) = ±1`, `r''(0) = 0`, and `r'''(0) = r'(0)` (yielding `r'''(0) = ±1`). -/
theorem polar_ode_initial_derivatives {r : ℝ → ℝ} (hr0 : r 0 = 0)
    (hsmooth : ContDiff ℝ 4 r)
    (hode : ∀ᶠ θ in nhds (0 : ℝ), r θ ^ 2 + deriv r θ ^ 2 = 1 / Real.cos θ ^ 4) :
    (deriv r 0 = 1 ∨ deriv r 0 = -1) ∧
      deriv (deriv r) 0 = 0 ∧
      deriv (deriv (deriv r)) 0 = deriv r 0 := by
  have hsq1 : deriv r 0 = 1 ∨ deriv r 0 = -1 := by
    have h0 := hode.self_of_nhds
    rw [hr0, Real.cos_zero] at h0
    norm_num at h0
    exact h0
  have h1 : deriv r 0 ^ 2 = 1 := sq_eq_one_iff.mpr hsq1
  have hne0 : deriv r 0 ≠ 0 := by rcases hsq1 with h | h <;> simp [h]
  set r₁ : ℝ → ℝ := deriv r
  set r₂ : ℝ → ℝ := deriv r₁
  set r₃ : ℝ → ℝ := deriv r₂
  have hr_diff : ∀ θ, DifferentiableAt ℝ r θ := fun θ ↦
    (hsmooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 4)).differentiable one_ne_zero θ
  have hr₁_cd : ContDiff ℝ 3 r₁ :=
    (hsmooth.contDiff_fderiv_apply (by decide : (3 : WithTop ℕ∞) + 1 ≤ 4)).comp
      (contDiff_id.prodMk contDiff_const)
  have hr₁_diff : ∀ θ, DifferentiableAt ℝ r₁ θ := fun θ ↦
    (hr₁_cd.of_le (by decide : (1 : WithTop ℕ∞) ≤ 3)).differentiable one_ne_zero θ
  have hr₂_cd : ContDiff ℝ 2 r₂ :=
    (hr₁_cd.contDiff_fderiv_apply (by decide : (2 : WithTop ℕ∞) + 1 ≤ 3)).comp
      (contDiff_id.prodMk contDiff_const)
  have hr₂_diff : ∀ θ, DifferentiableAt ℝ r₂ θ := fun θ ↦
    (hr₂_cd.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero θ
  have hfirst_deriv : ∀ θ,
      HasDerivAt (fun t ↦ r t ^ 2 + r₁ t ^ 2)
        (2 * r₁ θ * (r θ + r₂ θ)) θ := by
    intro θ
    convert ((hr_diff θ).hasDerivAt.pow 2).add ((hr₁_diff θ).hasDerivAt.pow 2) using 1
    ring
  have hg_first : ∀ᶠ θ in nhds (0 : ℝ),
      HasDerivAt (fun t ↦ 1 / Real.cos t ^ 4)
        (4 * Real.sin θ / Real.cos θ ^ 5) θ := by
    filter_upwards [Real.continuous_cos.continuousAt.eventually_ne (by norm_num : Real.cos 0 ≠ 0)]
      with θ hcos
    have hc4 : Real.cos θ ^ 4 ≠ 0 := pow_ne_zero 4 hcos
    have hd : HasDerivAt (fun t ↦ (Real.cos t ^ 4)⁻¹)
        (-(4 * Real.cos θ ^ 3 * (-Real.sin θ)) / (Real.cos θ ^ 4) ^ 2) θ :=
      ((Real.hasDerivAt_cos θ).pow 4).inv hc4
    simpa only [one_div] using by
      convert hd using 1
      field_simp [hcos]
  have heq1 : ∀ᶠ θ in nhds (0 : ℝ),
      2 * r₁ θ * (r θ + r₂ θ) = 4 * Real.sin θ / Real.cos θ ^ 5 := by
    filter_upwards [Filter.EventuallyEq.deriv hode, hg_first] with θ hL hR
    rw [← (hfirst_deriv θ).deriv, ← hR.deriv, hL]
  have hr2_0 : r₂ 0 = 0 := by
    have h0 := heq1.self_of_nhds
    rw [hr0, Real.sin_zero, Real.cos_zero] at h0
    norm_num at h0
    exact h0.resolve_left hne0
  have hsecond_deriv : HasDerivAt (fun t ↦ 2 * r₁ t * (r t + r₂ t))
      (2 * r₂ 0 * (r 0 + r₂ 0) + 2 * r₁ 0 * (r₁ 0 + r₃ 0)) 0 := by
    have hd1 : HasDerivAt (fun t ↦ 2 * r₁ t) (2 * r₂ 0) 0 :=
      (hr₁_diff 0).hasDerivAt.const_mul 2
    have hd2 : HasDerivAt (fun t ↦ r t + r₂ t) (r₁ 0 + r₃ 0) 0 :=
      (hr_diff 0).hasDerivAt.add (hr₂_diff 0).hasDerivAt
    exact hd1.mul hd2
  have hg_second : HasDerivAt (fun t ↦ 4 * Real.sin t / Real.cos t ^ 5) 4 0 := by
    have hc : Real.cos (0 : ℝ) ^ 5 ≠ 0 := by norm_num
    have hd1 : HasDerivAt (fun t ↦ 4 * Real.sin t) (4 * Real.cos 0) 0 :=
      (Real.hasDerivAt_sin 0).const_mul 4
    have hd2 : HasDerivAt (fun t ↦ Real.cos t ^ 5) (5 * Real.cos 0 ^ 4 * (-Real.sin 0)) 0 :=
      (Real.hasDerivAt_cos 0).pow 5
    convert hd1.div hd2 hc using 1
    norm_num
  have heq2 : 2 * r₂ 0 * (r 0 + r₂ 0) + 2 * r₁ 0 * (r₁ 0 + r₃ 0) = 4 :=
    hsecond_deriv.unique (hg_second.congr_of_eventuallyEq heq1)
  have hr3_0 : r₃ 0 = r₁ 0 := by
    rw [hr0, hr2_0] at heq2
    have hfac : r₁ 0 * (r₃ 0 - r₁ 0) = 0 := by
      ring_nf at heq2 h1 ⊢
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne0)
  exact ⟨hsq1, hr2_0, hr3_0⟩

/-! ### Asymptotic Residual and Taylor Jet Completeness -/

private lemma continuousAt_isBigO_one {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    f =O[nhds 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (|f 0| + 1) ?_
  filter_upwards [Metric.tendsto_nhds.mp hf.tendsto 1 zero_lt_one] with θ hθ
  have h1 : |f θ| ≤ |f 0| + 1 := by
    calc |f θ| = |f 0 + (f θ - f 0)| := by ring_nf
      _ ≤ |f 0| + |f θ - f 0| := abs_add_le _ _
      _ ≤ |f 0| + 1 := by
        gcongr
        simpa [Real.dist_eq] using hθ.le
  simpa [Real.norm_eq_abs] using h1

private lemma pow_isBigO_pow_of_le {m n : ℕ} (hmn : m ≤ n) :
    (fun θ : ℝ ↦ θ ^ n) =O[nhds 0] (fun θ : ℝ ↦ θ ^ m) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with θ hθ
  have h1 : |θ| ≤ 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hθ
    exact hθ.le
  simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_of_le_one (abs_nonneg θ) h1 hmn

private lemma pow_isLittleO_pow_of_lt {m n : ℕ} (hmn : m < n) :
    (fun θ : ℝ ↦ θ ^ n) =o[nhds 0] (fun θ ↦ θ ^ m) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hc)] with θ hθ
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hθ
  have hlt1 : |θ| < 1 := lt_of_lt_of_le hθ (min_le_left _ _)
  have hltc : |θ| < c := lt_of_lt_of_le hθ (min_le_right _ _)
  have hm1 : m + 1 ≤ n := hmn
  calc ‖θ ^ n‖ = |θ| ^ n := by simp [Real.norm_eq_abs]
    _ ≤ |θ| ^ (m + 1) := pow_le_pow_of_le_one (abs_nonneg θ) hlt1.le hm1
    _ = |θ| * |θ| ^ m := by rw [pow_succ']
    _ ≤ c * ‖θ ^ m‖ := by
      rw [Real.norm_eq_abs, abs_pow]
      exact mul_le_mul_of_nonneg_right hltc.le (pow_nonneg (abs_nonneg θ) m)

private lemma iteratedDeriv_cos_at_zero :
    iteratedDeriv 0 Real.cos 0 = 1 ∧
      iteratedDeriv 1 Real.cos 0 = 0 ∧
      iteratedDeriv 2 Real.cos 0 = -1 ∧
      iteratedDeriv 3 Real.cos 0 = 0 ∧
      iteratedDeriv 4 Real.cos 0 = 1 ∧
      iteratedDeriv 5 Real.cos 0 = 0 ∧
      iteratedDeriv 6 Real.cos 0 = -1 ∧
      iteratedDeriv 7 Real.cos 0 = 0 := by
  have h1 : iteratedDeriv 1 Real.cos = -Real.sin := by
    ext x
    rw [iteratedDeriv_one, Real.deriv_cos]
    rfl
  have h2 : iteratedDeriv 2 Real.cos = -Real.cos := by
    ext x
    rw [iteratedDeriv_succ, h1]
    simp [Real.deriv_sin]
  have h3 : iteratedDeriv 3 Real.cos = Real.sin := by
    ext x
    rw [iteratedDeriv_succ, h2]
    simp [Real.deriv_cos]
  have h4 : iteratedDeriv 4 Real.cos = Real.cos := by
    ext x
    rw [iteratedDeriv_succ, h3, Real.deriv_sin]
  have h5 : iteratedDeriv 5 Real.cos = -Real.sin := by
    ext x
    rw [iteratedDeriv_succ, h4, Real.deriv_cos]
    rfl
  have h6 : iteratedDeriv 6 Real.cos = -Real.cos := by
    ext x
    rw [iteratedDeriv_succ, h5]
    simp [Real.deriv_sin]
  have h7 : iteratedDeriv 7 Real.cos = Real.sin := by
    ext x
    rw [iteratedDeriv_succ, h6]
    simp [Real.deriv_cos]
  simp [iteratedDeriv_zero, h1, h2, h3, h4, h5, h6, h7]

private lemma taylorWithinEval_cos_seven (θ : ℝ) :
    taylorWithinEval Real.cos 7 univ 0 θ =
      1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720 := by
  rw [taylor_within_apply]
  have hc := iteratedDeriv_cos_at_zero
  simp only [iteratedDerivWithin_univ, sub_zero, smul_eq_mul]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2]
  norm_num [Nat.factorial]
  ring

private lemma cos_sub_taylor_isBigO :
    (fun θ : ℝ ↦ Real.cos θ - (1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720)) =O[nhds 0]
      (fun θ : ℝ ↦ θ ^ 8) := by
  refine Asymptotics.IsBigO.of_bound ((40320 : ℝ)⁻¹) ?_
  filter_upwards with θ
  have hle := TauCeti.abs_sub_taylorWithinEval_le (f := Real.cos) (n := 7) (M := 1)
    (x₀ := 0) (x := θ) (fun t _ ↦ Real.contDiff_cos.contDiffAt)
    (fun t _ ↦ Real.abs_iteratedDeriv_cos_le_one 8 t)
  rw [taylorWithinEval_cos_seven] at hle
  simp only [sub_zero, one_mul] at hle
  have hfac : ((7 + 1 : ℕ).factorial : ℝ) = 40320 := by norm_num [Nat.factorial]
  rw [hfac] at hle
  simpa [Real.norm_eq_abs, abs_pow, div_eq_inv_mul] using hle

/-- The four-term series `planarPolarSeries` solves the polar interception ODE `(2)` near `0`
up to order `O(θ^8)`: `r_1(θ)^2 + (r_1'(θ))^2 - 1 / cos^4 θ = O(θ^8)`. -/
theorem planarPolarSeries_residual_isBigO :
    (fun θ : ℝ ↦
      planarPolarSeries θ ^ 2 + deriv planarPolarSeries θ ^ 2 - 1 / Real.cos θ ^ 4)
      =O[nhds 0] (fun θ : ℝ ↦ θ ^ 8) := by
  let c : ℝ → ℝ := fun θ ↦ 1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720
  let P : ℝ → ℝ := fun θ ↦ 1 + 2 * θ ^ 2 + 7 * θ ^ 4 / 3 + 94 * θ ^ 6 / 45
  have hc_cont : Continuous c :=
    (((continuous_const.sub ((continuous_pow 2).div_const 2)).add
      ((continuous_pow 4).div_const 24)).sub ((continuous_pow 6).div_const 720))
  have hP_cont : Continuous P :=
    (((continuous_const.add (continuous_const.mul (continuous_pow 2))).add
      ((continuous_const.mul (continuous_pow 4)).div_const 3)).add
      ((continuous_const.mul (continuous_pow 6)).div_const 45))
  have hcos_sub : (fun θ : ℝ ↦ Real.cos θ - c θ) =O[nhds 0] (fun θ ↦ θ ^ 8) :=
    cos_sub_taylor_isBigO
  have hfac_O1 : (fun θ : ℝ ↦
      Real.cos θ ^ 3 + Real.cos θ ^ 2 * c θ + Real.cos θ * c θ ^ 2 + c θ ^ 3)
      =O[nhds 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine continuousAt_isBigO_one ?_
    exact ((((Real.continuous_cos.pow 3).add ((Real.continuous_cos.pow 2).mul hc_cont)).add
      (Real.continuous_cos.mul (hc_cont.pow 2))).add (hc_cont.pow 3)).continuousAt
  have hcos4_sub : (fun θ : ℝ ↦ Real.cos θ ^ 4 - c θ ^ 4) =O[nhds 0] (fun θ ↦ θ ^ 8) := by
    have hmul := hcos_sub.mul hfac_O1
    simpa [mul_one, show ∀ a b : ℝ, a ^ 4 - b ^ 4 =
      (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3)
      from fun a b ↦ by ring] using hmul
  have hc4P : (fun θ : ℝ ↦ 1 - c θ ^ 4 * P θ) =O[nhds 0] (fun θ ↦ θ ^ 8) := by
    let Q : ℝ → ℝ := fun θ ↦
      51 / 32 - 905 * θ ^ 2 / 432 + 60391 * θ ^ 4 / 51840 -
        6131 * θ ^ 6 / 17280 + 109667 * θ ^ 8 / 1658880 -
        152551 * θ ^ 10 / 18662400 + 34909 * θ ^ 12 / 49766400 -
        2117 * θ ^ 14 / 49766400 + 32441 * θ ^ 16 / 17915904000 -
        467 * θ ^ 18 / 8957952000 +
        149 * θ ^ 20 / 161243136000 - 47 * θ ^ 22 / 6046617600000
    have hpoly : ∀ θ : ℝ, 1 - c θ ^ 4 * P θ = θ ^ 8 * Q θ := by
      intro θ
      dsimp [c, P, Q]
      ring
    simp_rw [hpoly]
    have hQ_cont : Continuous Q := by
      dsimp [Q]
      exact (((((((((((continuous_const.sub
        ((continuous_const.mul (continuous_id.pow 2)).div_const 432)).add
        ((continuous_const.mul (continuous_id.pow 4)).div_const 51840)).sub
        ((continuous_const.mul (continuous_id.pow 6)).div_const 17280)).add
        ((continuous_const.mul (continuous_id.pow 8)).div_const 1658880)).sub
        ((continuous_const.mul (continuous_id.pow 10)).div_const 18662400)).add
        ((continuous_const.mul (continuous_id.pow 12)).div_const 49766400)).sub
        ((continuous_const.mul (continuous_id.pow 14)).div_const 49766400)).add
        ((continuous_const.mul (continuous_id.pow 16)).div_const 17915904000)).sub
        ((continuous_const.mul (continuous_id.pow 18)).div_const 8957952000)).add
        ((continuous_const.mul (continuous_id.pow 20)).div_const 161243136000)).sub
        ((continuous_const.mul (continuous_id.pow 22)).div_const 6046617600000))
    have hQ : Q =O[nhds 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      continuousAt_isBigO_one hQ_cont.continuousAt
    simpa [mul_one] using (Asymptotics.isBigO_refl (fun θ : ℝ ↦ θ ^ 8) (nhds 0)).mul hQ
  have hcos4P : (fun θ : ℝ ↦ 1 - Real.cos θ ^ 4 * P θ) =O[nhds 0] (fun θ ↦ θ ^ 8) := by
    have hP_O1 : P =O[nhds 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      continuousAt_isBigO_one hP_cont.continuousAt
    have h2 : (fun θ : ℝ ↦ (Real.cos θ ^ 4 - c θ ^ 4) * P θ) =O[nhds 0] (fun θ ↦ θ ^ 8) := by
      simpa [mul_one] using hcos4_sub.mul hP_O1
    have hsub := hc4P.sub h2
    convert hsub using 2 with θ
    ring
  have hinv_O1 : (fun θ : ℝ ↦ (Real.cos θ ^ 4)⁻¹) =O[nhds 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine continuousAt_isBigO_one ?_
    exact (Real.continuous_cos.pow 4).continuousAt.inv₀ (by norm_num)
  have hsec4_sub : (fun θ : ℝ ↦ P θ - 1 / Real.cos θ ^ 4) =O[nhds 0] (fun θ ↦ θ ^ 8) := by
    have hmul : (fun θ : ℝ ↦ -((Real.cos θ ^ 4)⁻¹ * (1 - Real.cos θ ^ 4 * P θ)))
        =O[nhds 0] (fun θ ↦ θ ^ 8) := by
      simpa [one_mul] using (hinv_O1.mul hcos4P).neg_left
    refine hmul.congr' ?_ EventuallyEq.rfl
    filter_upwards [Real.continuous_cos.continuousAt.eventually_ne (by norm_num : Real.cos 0 ≠ 0)]
      with θ hcos
    have hc4 : Real.cos θ ^ 4 ≠ 0 := pow_ne_zero 4 hcos
    field_simp [hc4]
    ring
  have hres_P : (fun θ : ℝ ↦
      planarPolarSeries θ ^ 2 + deriv planarPolarSeries θ ^ 2 - P θ)
      =O[nhds 0] (fun θ ↦ θ ^ 8) := by
    have hderiv : ∀ θ : ℝ,
        deriv planarPolarSeries θ = 1 + θ ^ 2 / 2 + 7 * θ ^ 4 / 8 + 301 * θ ^ 6 / 720 :=
      fun θ ↦ (hasDerivAt_planarPolarSeries θ).deriv
    let R : ℝ → ℝ := fun θ ↦
      1307 / 960 + 8447 * θ ^ 2 / 10800 +
        101437 * θ ^ 4 / 518400 + 1849 * θ ^ 6 / 518400
    have hid : ∀ θ : ℝ,
        planarPolarSeries θ ^ 2 + deriv planarPolarSeries θ ^ 2 - P θ = θ ^ 8 * R θ := by
      intro θ
      rw [hderiv θ, planarPolarSeries_residual_identity]
      dsimp [P, R]
      ring
    simp_rw [hid]
    have hR_cont : Continuous R := by
      dsimp [R]
      exact (((continuous_const.add
        ((continuous_const.mul (continuous_id.pow 2)).div_const 10800)).add
        ((continuous_const.mul (continuous_id.pow 4)).div_const 518400)).add
        ((continuous_const.mul (continuous_id.pow 6)).div_const 518400))
    have hR : R =O[nhds 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      continuousAt_isBigO_one hR_cont.continuousAt
    simpa [mul_one] using (Asymptotics.isBigO_refl (fun θ : ℝ ↦ θ ^ 8) (nhds 0)).mul hR
  have hsum := hres_P.add hsec4_sub
  convert hsum using 2 with θ
  ring

private lemma contDiff_planarPolarSeries : ContDiff ℝ ⊤ planarPolarSeries := by
  rw [planarPolarSeries_def]
  exact (((contDiff_id.add ((contDiff_id.pow 3).div_const 6)).add
    ((contDiff_const.mul (contDiff_id.pow 5)).div_const 40)).add
    ((contDiff_const.mul (contDiff_id.pow 7)).div_const 720))

private lemma iteratedDeriv_planarPolarSeries_at_zero :
    iteratedDeriv 0 planarPolarSeries 0 = 0 ∧
      iteratedDeriv 1 planarPolarSeries 0 = 1 ∧
      iteratedDeriv 2 planarPolarSeries 0 = 0 ∧
      iteratedDeriv 3 planarPolarSeries 0 = 1 ∧
      iteratedDeriv 4 planarPolarSeries 0 = 0 ∧
      iteratedDeriv 5 planarPolarSeries 0 = 21 ∧
      iteratedDeriv 6 planarPolarSeries 0 = 0 ∧
      iteratedDeriv 7 planarPolarSeries 0 = 301 ∧
      iteratedDeriv 8 planarPolarSeries 0 = 0 := by
  have h1 : iteratedDeriv 1 planarPolarSeries =
      fun θ : ℝ ↦ 1 + θ ^ 2 / 2 + 7 * θ ^ 4 / 8 + 301 * θ ^ 6 / 720 := by
    ext θ
    rw [iteratedDeriv_one, (hasDerivAt_planarPolarSeries θ).deriv]
  have h2 : iteratedDeriv 2 planarPolarSeries =
      fun θ : ℝ ↦ θ + 7 * θ ^ 3 / 2 + 301 * θ ^ 5 / 120 := by
    ext θ
    rw [iteratedDeriv_succ, h1]
    have hd : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 / 2 + 7 * t ^ 4 / 8 + 301 * t ^ 6 / 720)
        (0 + 2 * θ / 2 + 7 * (4 * θ ^ 3) / 8 + 301 * (6 * θ ^ 5) / 720) θ := by
      have ha := (hasDerivAt_const θ (1 : ℝ)).fun_add ((hasDerivAt_pow 2 θ).div_const 2)
      have hb := ha.fun_add (((hasDerivAt_pow 4 θ).const_mul 7).div_const 8)
      convert hb.fun_add (((hasDerivAt_pow 6 θ).const_mul 301).div_const 720) using 1
      norm_num
    rw [hd.deriv]
    ring
  have h3 : iteratedDeriv 3 planarPolarSeries =
      fun θ : ℝ ↦ 1 + 21 * θ ^ 2 / 2 + 301 * θ ^ 4 / 24 := by
    ext θ
    rw [iteratedDeriv_succ, h2]
    have hd : HasDerivAt (fun t : ℝ ↦ t + 7 * t ^ 3 / 2 + 301 * t ^ 5 / 120)
        (1 + 7 * (3 * θ ^ 2) / 2 + 301 * (5 * θ ^ 4) / 120) θ := by
      have ha := (hasDerivAt_id θ).fun_add (((hasDerivAt_pow 3 θ).const_mul 7).div_const 2)
      convert ha.fun_add (((hasDerivAt_pow 5 θ).const_mul 301).div_const 120) using 1
      norm_num
    rw [hd.deriv]
    ring
  have h4 : iteratedDeriv 4 planarPolarSeries =
      fun θ : ℝ ↦ 21 * θ + 301 * θ ^ 3 / 6 := by
    ext θ
    rw [iteratedDeriv_succ, h3]
    have hd : HasDerivAt (fun t : ℝ ↦ 1 + 21 * t ^ 2 / 2 + 301 * t ^ 4 / 24)
        (0 + 21 * (2 * θ) / 2 + 301 * (4 * θ ^ 3) / 24) θ := by
      have ha := (hasDerivAt_const θ (1 : ℝ)).fun_add
        (((hasDerivAt_pow 2 θ).const_mul 21).div_const 2)
      convert ha.fun_add (((hasDerivAt_pow 4 θ).const_mul 301).div_const 24) using 1
      norm_num
    rw [hd.deriv]
    ring
  have h5 : iteratedDeriv 5 planarPolarSeries =
      fun θ : ℝ ↦ 21 + 301 * θ ^ 2 / 2 := by
    ext θ
    rw [iteratedDeriv_succ, h4]
    have hd : HasDerivAt (fun t : ℝ ↦ 21 * t + 301 * t ^ 3 / 6)
        (21 * 1 + 301 * (3 * θ ^ 2) / 6) θ := by
      convert ((hasDerivAt_id θ).const_mul 21).fun_add
        (((hasDerivAt_pow 3 θ).const_mul 301).div_const 6) using 1
      norm_num
    rw [hd.deriv]
    ring
  have h6 : iteratedDeriv 6 planarPolarSeries = fun θ : ℝ ↦ 301 * θ := by
    ext θ
    rw [iteratedDeriv_succ, h5]
    have hd : HasDerivAt (fun t : ℝ ↦ 21 + 301 * t ^ 2 / 2)
        (0 + 301 * (2 * θ) / 2) θ := by
      convert (hasDerivAt_const θ (21 : ℝ)).fun_add
        (((hasDerivAt_pow 2 θ).const_mul 301).div_const 2) using 1
      norm_num
    rw [hd.deriv]
    ring
  have h7 : iteratedDeriv 7 planarPolarSeries = fun _ : ℝ ↦ 301 := by
    ext θ
    rw [iteratedDeriv_succ, h6]
    have hd : HasDerivAt (fun t : ℝ ↦ 301 * t) (301 * 1) θ := by
      simpa using (hasDerivAt_id θ).const_mul 301
    rw [hd.deriv]
    ring
  have h8 : iteratedDeriv 8 planarPolarSeries = fun _ : ℝ ↦ 0 := by
    ext θ
    rw [iteratedDeriv_succ, h7]
    exact (hasDerivAt_const θ (301 : ℝ)).deriv
  simp [iteratedDeriv_zero, h1, h2, h3, h4, h5, h6, h7, h8]

private lemma isBigO_pow_of_iteratedDeriv_eq_zero {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ n f) (hzero : ∀ k < n, iteratedDeriv k f 0 = 0) :
    f =O[nhds 0] (fun θ : ℝ ↦ θ ^ n) := by
  cases n with
  | zero =>
    simpa using continuousAt_isBigO_one hf.continuous.continuousAt
  | succ m =>
    have hcont : Continuous (iteratedDeriv (m + 1) f) :=
      hf.continuous_iteratedDeriv (m + 1) le_rfl
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-1 : ℝ) 1) hcont.continuousOn
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by norm_num))
    refine Asymptotics.IsBigO.of_bound (M / ((m + 1).factorial : ℝ)) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with θ hθ
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hθ
    have ⟨hθ1, hθ2⟩ := abs_lt.mp hθ
    have htay0 : taylorWithinEval f m univ 0 θ = 0 := by
      rw [taylor_within_apply]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [iteratedDerivWithin_univ, hzero k hk, smul_zero]
    have hsub : uIcc (0 : ℝ) θ ⊆ Icc (-1 : ℝ) 1 := by
      intro t ht
      rw [mem_uIcc] at ht
      rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩ <;> constructor <;> linarith
    have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := f) (n := m) (M := M) (x₀ := 0) (x := θ)
      (fun t _ ↦ hf.contDiffAt)
      (fun t ht ↦ by
        have ht' : t ∈ Icc (-1 : ℝ) 1 := hsub (Ioo_subset_Icc_self ht)
        simpa [Real.norm_eq_abs] using hM t ht')
    rw [htay0, sub_zero, sub_zero] at hrem
    simpa [Real.norm_eq_abs, abs_pow, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      using hrem

private lemma isBigO_pow_succ_of_deriv {f : ℝ → ℝ} {k : ℕ}
    (hf0 : f 0 = 0) (hf : Differentiable ℝ f)
    (hderiv : deriv f =O[nhds 0] (fun θ : ℝ ↦ θ ^ k)) :
    f =O[nhds 0] (fun θ : ℝ ↦ θ ^ (k + 1)) := by
  obtain ⟨C, hC⟩ := hderiv.bound
  let C' : ℝ := max C 0
  have hC'0 : 0 ≤ C' := le_max_right C 0
  rw [Metric.eventually_nhds_iff] at hC
  obtain ⟨ε, hε, hball⟩ := hC
  refine Asymptotics.IsBigO.of_bound C' ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with θ hθ
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hθ
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := Icc (-|θ|) |θ|)
    (x := 0) (y := θ) (C := C' * |θ| ^ k)
    (fun t _ ↦ hf t)
    (fun t ht ↦ by
      have htε : dist t 0 < ε := by
        rw [dist_zero_right, Real.norm_eq_abs]
        exact lt_of_le_of_lt (abs_le.mpr ht) hθ
      have hbd := hball htε
      have hpow : |t| ^ k ≤ |θ| ^ k :=
        pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) k
      calc ‖deriv f t‖ ≤ C * ‖t ^ k‖ := hbd
        _ ≤ C' * ‖t ^ k‖ :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)
        _ = C' * |t| ^ k := by simp [Real.norm_eq_abs]
        _ ≤ C' * |θ| ^ k := mul_le_mul_of_nonneg_left hpow hC'0)
    (convex_Icc (-|θ|) |θ|)
    ⟨neg_nonpos.mpr (abs_nonneg θ), abs_nonneg θ⟩
    ⟨neg_abs_le θ, le_abs_self θ⟩
  rw [hf0, sub_zero, sub_zero] at hmvt
  simpa [Real.norm_eq_abs, abs_pow, pow_succ, mul_assoc] using hmvt

private lemma taylorWithinEval_eq_zero_of_isLittleO_zero {f : ℝ → ℝ} {n : ℕ}
    (ho : (fun θ : ℝ ↦ taylorWithinEval f n univ 0 θ) =o[nhds 0] (fun θ : ℝ ↦ θ ^ n)) :
    ∀ k ≤ n, iteratedDeriv k f 0 = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have ho_k : (fun θ : ℝ ↦ taylorWithinEval f n univ 0 θ) =o[nhds 0] (fun θ : ℝ ↦ θ ^ k) :=
      ho.trans_isBigO (pow_isBigO_pow_of_le hk)
    have hsplit : ∀ θ : ℝ, taylorWithinEval f n univ 0 θ =
        ((k.factorial : ℝ)⁻¹ * iteratedDeriv k f 0) * θ ^ k +
          ∑ j ∈ Finset.range (n + 1),
            if k < j then ((j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0) * θ ^ j else 0 := by
      intro θ
      rw [taylor_within_apply]
      simp only [iteratedDerivWithin_univ, sub_zero, smul_eq_mul]
      have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      rw [← Finset.add_sum_erase (Finset.range (n + 1)) _ hmem]
      have hrest : ∑ j ∈ (Finset.range (n + 1)).erase k,
            ((j.factorial : ℝ)⁻¹ * θ ^ j) * iteratedDeriv j f 0 =
          ∑ j ∈ Finset.range (n + 1),
            if k < j then ((j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0) * θ ^ j else 0 := by
        symm
        rw [← Finset.add_sum_erase (Finset.range (n + 1)) _ hmem]
        simp only [lt_irrefl, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_erase] at hj
        rcases lt_trichotomy k j with hlt | heq | hgt
        · simp [hlt, mul_comm, mul_assoc]
        · exact False.elim (hj.1 heq.symm)
        · simp [not_lt.mpr hgt.le, ih j hgt (hgt.le.trans hk)]
      rw [hrest]
      ring
    have htail : (fun θ : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
        if k < j then ((j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0) * θ ^ j else 0)
        =o[nhds 0] (fun θ : ℝ ↦ θ ^ k) := by
      have hsum : (∑ j ∈ Finset.range (n + 1), fun θ : ℝ ↦
          if k < j then ((j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0) * θ ^ j else 0)
          =o[nhds 0] (fun θ : ℝ ↦ θ ^ k) := by
        refine Asymptotics.IsLittleO.sum fun j _ ↦ ?_
        by_cases hkj : k < j
        · simp only [hkj, ↓reduceIte]
          have hpow := pow_isLittleO_pow_of_lt hkj
          simpa using hpow.const_mul_left ((j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0)
        · simp [hkj]
      convert hsum using 2 with θ
      simp [Finset.sum_apply]
    have hterm : (fun θ : ℝ ↦ ((k.factorial : ℝ)⁻¹ * iteratedDeriv k f 0) * θ ^ k)
        =o[nhds 0] (fun θ : ℝ ↦ θ ^ k) := by
      have hsub := ho_k.sub htail
      convert hsub using 2 with θ
      rw [hsplit θ]
      ring
    by_contra hne
    have hcne : (k.factorial : ℝ)⁻¹ * iteratedDeriv k f 0 ≠ 0 :=
      mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))) hne
    have hid : (fun θ : ℝ ↦ θ ^ k) =o[nhds 0] (fun θ : ℝ ↦ θ ^ k) := by
      have hmul := hterm.const_mul_left ((k.factorial : ℝ)⁻¹ * iteratedDeriv k f 0)⁻¹
      convert hmul using 2 with θ
      field_simp [hcne]
    rw [Asymptotics.isLittleO_iff] at hid
    have hev := hid (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    have hmem : dist (ε / 2) 0 < ε := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith
    have hle := hball hmem
    have hpos : 0 < ‖(ε / 2) ^ k‖ := by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_pos (abs_pos.mpr (half_pos hε).ne') k
    linarith

private lemma polar_ode_bootstrap_step {s : ℝ} (hs : s ≠ 0)
    {δ : ℝ → ℝ} (hδ0 : δ 0 = 0) (hδ_diff : Differentiable ℝ δ)
    (hquad : (fun θ : ℝ ↦
        2 * s * (planarPolarSeries θ * δ θ +
          deriv planarPolarSeries θ * deriv δ θ) + δ θ ^ 2 + deriv δ θ ^ 2)
        =O[nhds 0] (fun θ : ℝ ↦ θ ^ 8))
    {k j m : ℕ} (hm8 : m ≤ 8) (hkm : m ≤ k + 1) (hk2m : m ≤ 2 * k) (hj2m : m ≤ 2 * j)
    (hδ : δ =O[nhds 0] (fun θ : ℝ ↦ θ ^ k))
    (hδ' : deriv δ =O[nhds 0] (fun θ : ℝ ↦ θ ^ j)) :
    deriv δ =O[nhds 0] (fun θ : ℝ ↦ θ ^ m) ∧
      δ =O[nhds 0] (fun θ : ℝ ↦ θ ^ (m + 1)) := by
  have hP_id : planarPolarSeries =O[nhds 0] (fun θ : ℝ ↦ θ) := by
    have h0 : planarPolarSeries 0 = 0 := by simp
    have hd := (hasDerivAt_planarPolarSeries 0).isBigO_sub
    simpa only [h0, sub_zero] using hd
  have hPδ : (fun θ : ℝ ↦ planarPolarSeries θ * δ θ) =O[nhds 0] (fun θ : ℝ ↦ θ ^ m) := by
    have h1 : (fun θ : ℝ ↦ planarPolarSeries θ * δ θ) =O[nhds 0] (fun θ : ℝ ↦ θ * θ ^ k) :=
      hP_id.mul hδ
    have h2 : (fun θ : ℝ ↦ θ * θ ^ k) = (fun θ : ℝ ↦ θ ^ (k + 1)) := by
      ext θ
      rw [pow_succ']
    rw [h2] at h1
    exact h1.trans (pow_isBigO_pow_of_le hkm)
  have hδ2 : (fun θ : ℝ ↦ δ θ ^ 2) =O[nhds 0] (fun θ : ℝ ↦ θ ^ m) := by
    have h1 : (fun θ : ℝ ↦ δ θ * δ θ) =O[nhds 0] (fun θ : ℝ ↦ θ ^ k * θ ^ k) := hδ.mul hδ
    have h2 : (fun θ : ℝ ↦ δ θ ^ 2) =O[nhds 0] (fun θ : ℝ ↦ θ ^ (2 * k)) := by
      convert h1 using 2 <;> ring
    exact h2.trans (pow_isBigO_pow_of_le hk2m)
  have hδ'2 : (fun θ : ℝ ↦ deriv δ θ ^ 2) =O[nhds 0] (fun θ : ℝ ↦ θ ^ m) := by
    have h1 : (fun θ : ℝ ↦ deriv δ θ * deriv δ θ) =O[nhds 0] (fun θ : ℝ ↦ θ ^ j * θ ^ j) :=
      hδ'.mul hδ'
    have h2 : (fun θ : ℝ ↦ deriv δ θ ^ 2) =O[nhds 0] (fun θ : ℝ ↦ θ ^ (2 * j)) := by
      convert h1 using 2 <;> ring
    exact h2.trans (pow_isBigO_pow_of_le hj2m)
  have hquad_m := hquad.trans (pow_isBigO_pow_of_le hm8)
  have hmain : (fun θ : ℝ ↦ 2 * s * deriv planarPolarSeries θ * deriv δ θ)
      =O[nhds 0] (fun θ : ℝ ↦ θ ^ m) := by
    have hcomb := ((hquad_m.sub (hPδ.const_mul_left (2 * s))).sub hδ2).sub hδ'2
    convert hcomb using 2 with θ
    ring
  have hP'_cont : Continuous (deriv planarPolarSeries) := by
    have heq : deriv planarPolarSeries =
        fun θ : ℝ ↦ 1 + θ ^ 2 / 2 + 7 * θ ^ 4 / 8 + 301 * θ ^ 6 / 720 := by
      ext θ
      exact (hasDerivAt_planarPolarSeries θ).deriv
    rw [heq]
    exact (((continuous_const.add ((continuous_id.pow 2).div_const 2)).add
      ((continuous_const.mul (continuous_id.pow 4)).div_const 8)).add
      ((continuous_const.mul (continuous_id.pow 6)).div_const 720))
  have hP'0 : deriv planarPolarSeries 0 = 1 :=
    by simpa using (hasDerivAt_planarPolarSeries 0).deriv
  have hinv_O1 : (fun θ : ℝ ↦ (2 * s * deriv planarPolarSeries θ)⁻¹)
      =O[nhds 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine continuousAt_isBigO_one ?_
    refine (hP'_cont.continuousAt.const_mul (2 * s)).inv₀ ?_
    rw [hP'0, mul_one]
    exact mul_ne_zero two_ne_zero hs
  have hδ'_new : deriv δ =O[nhds 0] (fun θ : ℝ ↦ θ ^ m) := by
    have hmul : (fun θ : ℝ ↦
        (2 * s * deriv planarPolarSeries θ)⁻¹ *
          (2 * s * deriv planarPolarSeries θ * deriv δ θ))
        =O[nhds 0] (fun θ : ℝ ↦ 1 * θ ^ m) := hinv_O1.mul hmain
    refine hmul.congr' ?_ (EventuallyEq.of_eq (by ext θ; ring))
    have hne : 2 * s * deriv planarPolarSeries 0 ≠ 0 := by
      rw [hP'0, mul_one]
      exact mul_ne_zero two_ne_zero hs
    filter_upwards [(hP'_cont.continuousAt.const_mul (2 * s)).eventually_ne hne]
      with θ hθ
    have hPθ : deriv planarPolarSeries θ ≠ 0 := fun h ↦ hθ (by simp [h])
    field_simp [hs, hPθ]
  exact ⟨hδ'_new, isBigO_pow_succ_of_deriv hδ0 hδ_diff hδ'_new⟩

/-- Completeness of the Section 2 Maclaurin series expansion: any `C^8` solution to
`r(θ)^2 + (r'(θ))^2 = 1 / cos^4 θ` around `0` with `r(0) = 0` has Taylor coefficients
matching `r'(0) * (θ + θ^3/6 + 7 θ^5/40 + 43 θ^7/720) + O(θ^9)`. -/
theorem polar_ode_taylor_expansion {r : ℝ → ℝ} (hr0 : r 0 = 0)
    (hsmooth : ContDiff ℝ 8 r)
    (hode : ∀ᶠ θ in nhds (0 : ℝ), r θ ^ 2 + deriv r θ ^ 2 = 1 / Real.cos θ ^ 4) :
    iteratedDeriv 4 r 0 = 0 ∧
      iteratedDeriv 5 r 0 = 21 * deriv r 0 ∧
      iteratedDeriv 6 r 0 = 0 ∧
      iteratedDeriv 7 r 0 = 301 * deriv r 0 ∧
      iteratedDeriv 8 r 0 = 0 ∧
      (fun θ : ℝ ↦ r θ - deriv r 0 * planarPolarSeries θ) =O[nhds 0] (fun θ ↦ θ ^ 9) := by
  have hinit := polar_ode_initial_derivatives hr0
    (hsmooth.of_le (by decide : (4 : WithTop ℕ∞) ≤ 8)) hode
  set s : ℝ := deriv r 0
  have hs_sq : s ^ 2 = 1 := sq_eq_one_iff.mpr hinit.1
  have hs_ne0 : s ≠ 0 := by rcases hinit.1 with h | h <;> simp [h]
  let δ : ℝ → ℝ := fun θ ↦ r θ - s * planarPolarSeries θ
  have hr_diff : Differentiable ℝ r :=
    (hsmooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 8)).differentiable one_ne_zero
  have hP_diff : Differentiable ℝ planarPolarSeries :=
    fun θ ↦ (hasDerivAt_planarPolarSeries θ).differentiableAt
  have hδ_cd : ContDiff ℝ 8 δ :=
    hsmooth.sub (contDiff_const.mul (contDiff_planarPolarSeries.of_le le_top))
  have hδ_diff : Differentiable ℝ δ :=
    (hδ_cd.of_le (by decide : (1 : WithTop ℕ∞) ≤ 8)).differentiable one_ne_zero
  have hδ'_cd : ContDiff ℝ 3 (deriv δ) := by
    have h1 : ContDiff ℝ 7 (fun t : ℝ ↦ fderiv ℝ δ t 1) :=
      (hδ_cd.contDiff_fderiv_apply (by decide : (7 : WithTop ℕ∞) + 1 ≤ 8)).comp
        (contDiff_id.prodMk contDiff_const)
    have h2 : (fun t : ℝ ↦ fderiv ℝ δ t 1) = deriv δ := by
      ext t
      simp [fderiv_eq_smul_deriv]
    rw [h2] at h1
    exact h1.of_le (by decide : (3 : WithTop ℕ∞) ≤ 7)
  have hP_cd : ContDiff ℝ 8 planarPolarSeries := contDiff_planarPolarSeries.of_le le_top
  have hδ_iter : ∀ k ≤ 8, iteratedDeriv k δ 0 =
      iteratedDeriv k r 0 - s * iteratedDeriv k planarPolarSeries 0 := by
    intro k hk
    have hsub : δ = r - (fun θ ↦ s * planarPolarSeries θ) := rfl
    rw [hsub, iteratedDeriv_sub (hsmooth.of_le (by norm_cast)).contDiffAt
      ((contDiff_const.mul (hP_cd.of_le (by norm_cast))).contDiffAt)]
    rw [iteratedDeriv_const_mul s (hP_cd.of_le (by norm_cast)).contDiffAt]
  have hP0 := iteratedDeriv_planarPolarSeries_at_zero
  have hδ0 : δ 0 = 0 := by simp [δ, hr0]
  have hδ_zero4 : ∀ k < 4, iteratedDeriv k δ 0 = 0 := by
    intro k hk
    rw [hδ_iter k (by omega)]
    interval_cases k
    · simp [iteratedDeriv_zero, hr0, hP0.1]
    · simp [iteratedDeriv_one, hP0.2.1, s]
    · rw [iteratedDeriv_succ, iteratedDeriv_one, hinit.2.1, hP0.2.2.1]
      ring
    · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hinit.2.2, hP0.2.2.2.1]
      ring
  have hδ_O4 : δ =O[nhds 0] (fun θ : ℝ ↦ θ ^ 4) :=
    isBigO_pow_of_iteratedDeriv_eq_zero
      (hδ_cd.of_le (by decide : (4 : WithTop ℕ∞) ≤ 8)) hδ_zero4
  have hδ'_zero3 : ∀ k < 3, iteratedDeriv k (deriv δ) 0 = 0 := by
    intro k hk
    rw [← iteratedDeriv_succ']
    exact hδ_zero4 (k + 1) (by omega)
  have hδ'_O3 : deriv δ =O[nhds 0] (fun θ : ℝ ↦ θ ^ 3) :=
    isBigO_pow_of_iteratedDeriv_eq_zero hδ'_cd hδ'_zero3
  have hδ'_eq : ∀ θ : ℝ, deriv δ θ = deriv r θ - s * deriv planarPolarSeries θ := by
    intro θ
    have hd : HasDerivAt δ (deriv r θ - s * deriv planarPolarSeries θ) θ :=
      (hr_diff θ).hasDerivAt.sub ((hP_diff θ).hasDerivAt.const_mul s)
    exact hd.deriv
  have hquad : (fun θ : ℝ ↦
      2 * s * (planarPolarSeries θ * δ θ +
        deriv planarPolarSeries θ * deriv δ θ) + δ θ ^ 2 + deriv δ θ ^ 2)
      =O[nhds 0] (fun θ : ℝ ↦ θ ^ 8) := by
    have hdiff : (fun θ : ℝ ↦
        (r θ ^ 2 + deriv r θ ^ 2 - 1 / Real.cos θ ^ 4) -
          (planarPolarSeries θ ^ 2 + deriv planarPolarSeries θ ^ 2 - 1 / Real.cos θ ^ 4))
        =O[nhds 0] (fun θ : ℝ ↦ θ ^ 8) := by
      have h0 : (fun θ : ℝ ↦ r θ ^ 2 + deriv r θ ^ 2 - 1 / Real.cos θ ^ 4)
          =O[nhds 0] (fun θ : ℝ ↦ θ ^ 8) := by
        refine (Asymptotics.isBigO_zero (fun θ : ℝ ↦ θ ^ 8) (nhds 0)).congr' ?_ EventuallyEq.rfl
        filter_upwards [hode] with θ hθ
        simp [hθ]
      exact h0.sub planarPolarSeries_residual_isBigO
    refine hdiff.congr' ?_ EventuallyEq.rfl
    filter_upwards with θ
    have hr_eq : r θ = s * planarPolarSeries θ + δ θ := by
      dsimp [δ]
      ring
    have hr'_eq : deriv r θ = s * deriv planarPolarSeries θ + deriv δ θ := by
      rw [hδ'_eq θ]
      ring
    rw [hr_eq, hr'_eq]
    linear_combination (planarPolarSeries θ ^ 2 + deriv planarPolarSeries θ ^ 2) * hs_sq
  have hstep1 := polar_ode_bootstrap_step hs_ne0 hδ0 hδ_diff hquad
    (k := 4) (j := 3) (m := 5) (by decide) (by decide) (by decide) (by decide) hδ_O4 hδ'_O3
  have hstep2 := polar_ode_bootstrap_step hs_ne0 hδ0 hδ_diff hquad
    (k := 6) (j := 5) (m := 7) (by decide) (by decide) (by decide) (by decide) hstep1.2 hstep1.1
  have hstep3 := polar_ode_bootstrap_step hs_ne0 hδ0 hδ_diff hquad
    (k := 8) (j := 7) (m := 8) (by decide) (by decide) (by decide) (by decide) hstep2.2 hstep2.1
  have hδ_O9 : δ =O[nhds 0] (fun θ : ℝ ↦ θ ^ 9) := hstep3.2
  have hδ_o8 : δ =o[nhds 0] (fun θ : ℝ ↦ θ ^ 8) :=
    hδ_O9.trans_isLittleO (pow_isLittleO_pow_of_lt (by decide : 8 < 9))
  have htay_o8 : (fun θ : ℝ ↦ δ θ - taylorWithinEval δ 8 univ 0 θ)
      =o[nhds 0] (fun θ : ℝ ↦ θ ^ 8) := by
    simpa [sub_zero] using taylor_isLittleO_univ (x₀ := 0) (n := 8) hδ_cd
  have hpoly_o8 : (fun θ : ℝ ↦ taylorWithinEval δ 8 univ 0 θ)
      =o[nhds 0] (fun θ : ℝ ↦ θ ^ 8) := by
    have hsub := hδ_o8.sub htay_o8
    convert hsub using 2 with θ
    ring
  have hδ_zero8 := taylorWithinEval_eq_zero_of_isLittleO_zero hpoly_o8
  have hr4 : iteratedDeriv 4 r 0 = 0 := by
    have h := hδ_zero8 4 (by decide)
    rw [hδ_iter 4 (by decide), hP0.2.2.2.2.1] at h
    linarith
  have hr5 : iteratedDeriv 5 r 0 = 21 * s := by
    have h := hδ_zero8 5 (by decide)
    rw [hδ_iter 5 (by decide), hP0.2.2.2.2.2.1] at h
    linarith
  have hr6 : iteratedDeriv 6 r 0 = 0 := by
    have h := hδ_zero8 6 (by decide)
    rw [hδ_iter 6 (by decide), hP0.2.2.2.2.2.2.1] at h
    linarith
  have hr7 : iteratedDeriv 7 r 0 = 301 * s := by
    have h := hδ_zero8 7 (by decide)
    rw [hδ_iter 7 (by decide), hP0.2.2.2.2.2.2.2.1] at h
    linarith
  have hr8 : iteratedDeriv 8 r 0 = 0 := by
    have h := hδ_zero8 8 (by decide)
    rw [hδ_iter 8 (by decide), hP0.2.2.2.2.2.2.2.2] at h
    linarith
  exact ⟨hr4, hr5, hr6, hr7, hr8, hδ_O9⟩

end Papers.arxiv_2305_07873
