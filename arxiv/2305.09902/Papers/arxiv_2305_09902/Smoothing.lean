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


public import Papers.arxiv_2305_09902.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Smoothing Stability, Variational ODE, and Global Monotonicity in `α`

Formalization of Section 5.1, Lemma 6, and Section 5.3 (`μ_CF(α)`) of Budd and
Kuske (`arXiv:2305.09902v1`), establishing uniform Grönwall stability in the smoothing parameter
`α ≥ 0`, quadratic upper comparisons, the variational ODE for `∂x/∂α`, and strict monotonicity of
trajectories, tipping times, tipping parameters, and smoothed cyclic folds in `α`.

## Main declarations

* `Papers.arxiv_2305_09902.smoothedNonlin_sub_le`,
  `Papers.arxiv_2305_09902.abs_smoothedNonlin_sub_alpha_le`,
  `Papers.arxiv_2305_09902.dist_smoothedSol_alpha_le`,
  `Papers.arxiv_2305_09902.dist_smoothedSol_nonSmoothSol_le`: global `2`-Lipschitz stability of
  `smoothedNonlin` and Grönwall bounds for `smoothedSol` with respect to `α ≥ 0`.
* `Papers.arxiv_2305_09902.smoothedNonlin_lt_sq_div`,
  `Papers.arxiv_2305_09902.smoothedNonlin_le_sq_div`,
  `Papers.arxiv_2305_09902.tendsto_mul_smoothedNonlin_atTop`: quadratic upper comparison
  `smoothedNonlin α x < x² / α` and asymptotic limit `α * smoothedNonlin α x → x²` as `α → ∞`.
* `Papers.arxiv_2305_09902.smoothedSol_le_of_le`,
  `Papers.arxiv_2305_09902.smoothedSol_lt_of_lt`,
  `Papers.arxiv_2305_09902.smoothedSolAlphaDeriv`,
  `Papers.arxiv_2305_09902.hasDerivAt_smoothedSol_alpha`,
  `Papers.arxiv_2305_09902.smoothedSolAlphaDeriv_neg`,
  `Papers.arxiv_2305_09902.lemma6_variational_ode_counterexample`,
  `Papers.arxiv_2305_09902.tippingTime_lt_of_lt`,
  `Papers.arxiv_2305_09902.tippingMu_lt_of_lt`,
  `Papers.arxiv_2305_09902.hasDerivAt_tippingTime_alpha`,
  `Papers.arxiv_2305_09902.smoothedCyclicFoldMu_anti`: Lemma 6 global strict
  monotonicity of trajectories, tipping times, tipping parameters, and smoothed cyclic folds in
  `α`, together with the variational ODE for `∂x/∂α`.

## Source correspondence

* `final1D.tex`, Section 5.1, Lemma 6, and Section 5.3 (`μ_CF(α)`).

## Formalization notes

* `final1D.tex`, Lemma 6 proof (variational ODE): differentiating `2√(x² + α²) - 2α` with respect
  to `α` gives `2 x x_α / √(x² + α²) + 2 α / √(x² + α²) - 2`; the source omits the middle term
  `+ 2 α / √(x² + α²)`, so the stated `x_α'(0) = -2` fails (e.g. `x₀ = 0` gives `x_α'(0) = 0`,
  `lemma6_variational_ode_counterexample`). The global monotonicity conclusion remains true.
-/

public section

namespace Papers.arxiv_2305_09902

open Filter Function Set Topology

/-! ### 1. Uniform Stability, Quadratic Comparison, and Shared Analytic Helpers -/

private lemma continuous_driftParam' (μ₀ ε : ℝ) : Continuous (driftParam μ₀ ε) := by
  rw [driftParam_def]; fun_prop

private lemma continuous_oscForcing' (A ω : ℝ) : Continuous (oscForcing A ω) := by
  rw [oscForcing_def]; fun_prop

private lemma hasDerivAt_oscForcing (A ω t : ℝ) :
    HasDerivAt (oscForcing A ω) (-A * ω * Real.sin (ω * t)) t := by
  rw [oscForcing_def]
  have hlin : HasDerivAt (fun r ↦ ω * r) ω t :=
    ((hasDerivAt_id t).const_mul ω).congr_deriv (by ring)
  exact (((Real.hasDerivAt_cos (ω * t)).comp t hlin).const_mul A).congr_deriv (by ring)

private lemma hasDerivAt_exp_shift (c x₀ s : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (c * (r - x₀))) (c * Real.exp (c * (s - x₀))) s := by
  have hlin : HasDerivAt (fun r ↦ c * (r - x₀)) c s :=
    (((hasDerivAt_id s).sub_const x₀).const_mul c).congr_deriv (by ring)
  exact hlin.exp.congr_deriv (by ring)

private lemma hasDerivAt_exp_mul (c s : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (c * r)) (c * Real.exp (c * s)) s := by
  simpa using hasDerivAt_exp_shift c 0 s

private lemma deriv_eq_zero_of_eq_on_Ioo {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s) (hz : ∀ s ∈ Ioo a b, f s = 0) :
    ∀ s ∈ Ioo a b, f' s = 0 := fun s hs ↦ by
  have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 s] f := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr; exact (hz r hr).symm
  exact ((hd s hs).congr_of_eventuallyEq hev).unique (hasDerivAt_const s (0 : ℝ))

private lemma exists_deriv_between {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ u ∈ Icc (min a b) (max a b), HasDerivAt f (f' u) u) :
    ∃ ξ ∈ Icc (min a b) (max a b), f b - f a = f' ξ * (b - a) := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hsub : Icc a b ⊆ Icc (min a b) (max a b) := by
      rw [min_eq_left hlt.le, max_eq_right hlt.le]
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun u hu ↦ (hd u (hsub hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ hd u (hsub (Ioo_subset_Icc_self hu)))
    exact ⟨ξ, hsub (Ioo_subset_Icc_self hξ), (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hslope.symm⟩
  · exact ⟨a, by simp, by ring⟩
  · have hsub : Icc b a ⊆ Icc (min a b) (max a b) := by
      rw [min_eq_right hgt.le, max_eq_left hgt.le]
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt
      (fun u hu ↦ (hd u (hsub hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ hd u (hsub (Ioo_subset_Icc_self hu)))
    have hmul := (div_eq_iff (sub_ne_zero.mpr hgt.ne')).mp hslope.symm
    exact ⟨ξ, hsub (Ioo_subset_Icc_self hξ), by linarith⟩

private lemma abs_smoothedVF_sub_le (α : ℝ) (μ f : ℝ → ℝ) (t x y : ℝ) :
    |smoothedVF α μ f t x - smoothedVF α μ f t y| ≤ 2 * |x - y| := by
  simpa only [Real.norm_eq_abs] using norm_smoothedVF_sub_le α μ f t x y

private lemma smoothedVF_sub_le_of_le (α : ℝ) (μ f : ℝ → ℝ) (t y₁ y₂ : ℝ) (hy : y₂ ≤ y₁) :
    smoothedVF α μ f t y₁ - smoothedVF α μ f t y₂ ≤ 2 * (y₁ - y₂) := by
  have h := abs_smoothedVF_sub_le α μ f t y₁ y₂
  rw [abs_of_nonneg (sub_nonneg.mpr hy)] at h
  exact (le_abs_self _).trans h

private lemma eq_zero_of_sub_hasDerivAt_ge {t : ℝ} (ht : 0 ≤ t) {φ₁ φ₂ φ₁' φ₂' : ℝ → ℝ}
    (hφ₁ : ContinuousOn φ₁ (Icc 0 t)) (hφ₂ : ContinuousOn φ₂ (Icc 0 t))
    (hφ₁' : ∀ s ∈ Ioo 0 t, HasDerivAt φ₁ (φ₁' s) s)
    (hφ₂' : ∀ s ∈ Ioo 0 t, HasDerivAt φ₂ (φ₂' s) s)
    (hle : ∀ s ∈ Icc 0 t, φ₁ s ≤ φ₂ s)
    (hdiff : ∀ s ∈ Ioo 0 t, -2 * (φ₂ s - φ₁ s) ≤ φ₂' s - φ₁' s)
    (ht_eq : φ₁ t = φ₂ t) :
    ∀ s ∈ Ioo 0 t, φ₁ s = φ₂ s ∧ φ₂' s - φ₁' s = 0 := by
  let g : ℝ → ℝ := fun s ↦ φ₂ s - φ₁ s
  let h : ℝ → ℝ := fun s ↦ Real.exp (2 * s) * g s
  have hh_cont : ContinuousOn h (Icc 0 t) :=
    (Continuous.continuousOn (by fun_prop)).mul (hφ₂.sub hφ₁)
  have hh_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt h
      (Real.exp (2 * s) * (2 * g s + (φ₂' s - φ₁' s))) s := fun s hs ↦ by
    have hg := (hφ₂' s hs).sub (hφ₁' s hs)
    exact ((hasDerivAt_exp_mul 2 s).mul hg).congr_deriv (by simp only [g, Pi.sub_apply]; ring)
  have hh_mono : MonotoneOn h (Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hh_cont
      (fun s hs ↦ (hh_deriv s (by simpa [interior_Icc] using hs)).differentiableAt
        |>.differentiableWithinAt)
      (fun s hs ↦ by
        have hs' : s ∈ Ioo 0 t := by simpa [interior_Icc] using hs
        rw [(hh_deriv s hs').deriv]
        exact mul_nonneg (Real.exp_pos _).le (by linarith [hdiff s hs']))
  have hg_zero : ∀ s ∈ Ioo 0 t, g s = 0 := fun s hs ↦ by
    have hle_t : h s ≤ h t := hh_mono (Ioo_subset_Icc_self hs) ⟨ht, le_rfl⟩ hs.2.le
    have hht : h t = 0 := by simp [h, g, ht_eq]
    have hnn : 0 ≤ h s :=
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hle s (Ioo_subset_Icc_self hs)))
    have hhs : h s = 0 := le_antisymm (hht ▸ hle_t) hnn
    exact (mul_eq_zero.mp hhs).resolve_left (Real.exp_ne_zero _)
  intro s hs
  refine ⟨(sub_eq_zero.mp (hg_zero s hs)).symm, ?_⟩
  exact deriv_eq_zero_of_eq_on_Ioo (fun r hr ↦ (hφ₂' r hr).sub (hφ₁' r hr)) hg_zero s hs

/-- Parameter increment bound for `smoothedNonlin`: for `0 ≤ α₁ ≤ α₂`,
`-2 * (α₂ - α₁) ≤ smoothedNonlin α₂ x - smoothedNonlin α₁ x ≤ 0`. -/
theorem smoothedNonlin_sub_le {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) (x : ℝ) :
    -2 * (α₂ - α₁) ≤ smoothedNonlin α₂ x - smoothedNonlin α₁ x ∧
      smoothedNonlin α₂ x - smoothedNonlin α₁ x ≤ 0 := by
  have hr_ge : Real.sqrt (α₁ ^ 2 + x ^ 2) ≤ Real.sqrt (α₂ ^ 2 + x ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hr_le : Real.sqrt (α₂ ^ 2 + x ^ 2) ≤ Real.sqrt (α₁ ^ 2 + x ^ 2) + (α₂ - α₁) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (α₁ ^ 2 + x ^ 2) + (α₂ - α₁))]
    refine Real.sqrt_le_sqrt ?_
    have hα₁_le : α₁ ≤ Real.sqrt (α₁ ^ 2 + x ^ 2) := by
      calc α₁ = Real.sqrt (α₁ ^ 2) := (Real.sqrt_sq hα₁).symm
        _ ≤ Real.sqrt (α₁ ^ 2 + x ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ α₁ ^ 2 + x ^ 2), sub_nonneg.mpr hα]
  rw [smoothedNonlin_apply α₂ x, smoothedNonlin_apply α₁ x]
  exact ⟨by linarith, by linarith⟩

/-- Uniform global `2`-Lipschitz property of `α ↦ smoothedNonlin α x` on `[0, ∞)`. -/
theorem abs_smoothedNonlin_sub_alpha_le {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (x : ℝ) :
    |smoothedNonlin α₁ x - smoothedNonlin α₂ x| ≤ 2 * |α₁ - α₂| := by
  rcases le_total α₁ α₂ with h | h
  · obtain ⟨_, _⟩ := smoothedNonlin_sub_le hα₁ h x
    rw [abs_sub_comm α₁ α₂, abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨_, _⟩ := smoothedNonlin_sub_le hα₂ h x
    rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Grönwall stability of `smoothedSol` with respect to `α ≥ 0` on `ℝ`:
`|smoothedSol α₁ ... t - smoothedSol α₂ ... t| ≤ |α₁ - α₂| * (exp (2 * |t|) - 1)`. -/
theorem dist_smoothedSol_alpha_le {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (μ₀ ε A ω x₀ t : ℝ) :
    |smoothedSol α₁ μ₀ ε A ω x₀ t - smoothedSol α₂ μ₀ ε A ω x₀ t| ≤
      |α₁ - α₂| * (Real.exp (2 * |t|) - 1) := by
  let s₁ := smoothedSol α₁ μ₀ ε A ω x₀
  let s₂ := smoothedSol α₂ μ₀ ε A ω x₀
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := fun s ↦ s₁ s - s₂ s)
    (f' := fun s ↦ smoothedVF α₁ (driftParam μ₀ ε) (oscForcing A ω) s (s₁ s) -
      smoothedVF α₂ (driftParam μ₀ ε) (oscForcing A ω) s (s₂ s))
    (a := min 0 t) (b := max 0 t) (t₀ := 0) (δ := 0) (K := 2) (ε := 2 * |α₁ - α₂|)
    ⟨min_le_left _ _, le_max_left _ _⟩
    ((continuous_smoothedSol α₁ μ₀ ε A ω x₀).sub
      (continuous_smoothedSol α₂ μ₀ ε A ω x₀)).continuousOn
    (fun s _ ↦ (hasDerivAt_smoothedSol α₁ μ₀ ε A ω x₀ s).sub
      (hasDerivAt_smoothedSol α₂ μ₀ ε A ω x₀ s))
    (by simp [s₁, s₂])
    (fun s _ ↦ by
      have hvf : smoothedVF α₁ (driftParam μ₀ ε) (oscForcing A ω) s (s₁ s) -
          smoothedVF α₂ (driftParam μ₀ ε) (oscForcing A ω) s (s₂ s) =
          (smoothedNonlin α₁ (s₁ s) - smoothedNonlin α₁ (s₂ s)) +
            (smoothedNonlin α₁ (s₂ s) - smoothedNonlin α₂ (s₂ s)) := by
        simp only [smoothedVF_apply]; ring
      rw [Real.norm_eq_abs, hvf]
      exact (abs_add_le _ _).trans (add_le_add (abs_smoothedNonlin_sub_le α₁ (s₁ s) (s₂ s))
        (abs_smoothedNonlin_sub_alpha_le hα₁ hα₂ (s₂ s))))
    t ⟨min_le_right _ _, le_max_right _ _⟩
  rw [Real.norm_eq_abs, gronwallBound_of_K_ne_0 (by norm_num : (2 : ℝ) ≠ 0), sub_zero] at hgr
  simpa only [zero_mul, zero_add, show 2 * |α₁ - α₂| / 2 = |α₁ - α₂| by ring] using hgr

/-- Uniform Grönwall bound between `smoothedSol` and `nonSmoothSol` for `α ≥ 0` and `t ≥ 0`. -/
theorem dist_smoothedSol_nonSmoothSol_le {α : ℝ} (hα : 0 ≤ α) (μ₀ ε A ω x₀ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    |smoothedSol α μ₀ ε A ω x₀ t - nonSmoothSol μ₀ ε A ω x₀ t| ≤
      α * (Real.exp (2 * t) - 1) := by
  simpa only [smoothedSol_zero_alpha, sub_zero, abs_of_nonneg hα, abs_of_nonneg ht] using
    dist_smoothedSol_alpha_le hα le_rfl μ₀ ε A ω x₀ t

/-- Strict quadratic upper bound `smoothedNonlin α x < x² / α` for `α > 0, x ≠ 0`
(`final1D.tex:1048`). -/
theorem smoothedNonlin_lt_sq_div {α x : ℝ} (hα : 0 < α) (hx : x ≠ 0) :
    smoothedNonlin α x < x ^ 2 / α := by
  rw [smoothedNonlin_eq_div hα.le (Or.inl hα.ne')]
  have hrt : α < Real.sqrt (α ^ 2 + x ^ 2) := by
    calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα.le).symm
      _ < Real.sqrt (α ^ 2 + x ^ 2) :=
          Real.sqrt_lt_sqrt (sq_nonneg α) (by nlinarith [sq_pos_iff.mpr hx])
  exact (div_lt_div_of_pos_left (by positivity) (by positivity)
    (by linarith : 2 * α < Real.sqrt (α ^ 2 + x ^ 2) + α)).trans_eq
    (by field_simp [hα.ne'])

/-- Nonstrict quadratic upper bound `smoothedNonlin α x ≤ x² / α` for `α > 0`. -/
theorem smoothedNonlin_le_sq_div {α : ℝ} (hα : 0 < α) (x : ℝ) :
    smoothedNonlin α x ≤ x ^ 2 / α := by
  by_cases hx : x = 0
  · rw [hx, smoothedNonlin_zero_right hα.le]; simp
  · exact (smoothedNonlin_lt_sq_div hα hx).le

/-- Asymptotic quadratic limit `α * smoothedNonlin α x → x²` as `α → ∞` (`final1D.tex:1048`). -/
theorem tendsto_mul_smoothedNonlin_atTop (x : ℝ) :
    Tendsto (fun α ↦ α * smoothedNonlin α x) atTop (𝓝 (x ^ 2)) := by
  have hev : (fun α ↦ α * smoothedNonlin α x) =ᶠ[atTop]
      fun α ↦ 2 * x ^ 2 / (Real.sqrt (1 + (x / α) ^ 2) + 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    rw [smoothedNonlin_eq_div hα.le (Or.inl hα.ne')]
    have hrt : Real.sqrt (α ^ 2 + x ^ 2) = α * Real.sqrt (1 + (x / α) ^ 2) := by
      rw [show α ^ 2 + x ^ 2 = α ^ 2 * (1 + (x / α) ^ 2) by field_simp [hα.ne'],
        Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
    rw [hrt]
    have hden : Real.sqrt (1 + (x / α) ^ 2) + 1 ≠ 0 := by positivity
    field_simp [hα.ne', hden]
  refine (tendsto_congr' hev).mpr ?_
  have hdiv : Tendsto (fun α : ℝ ↦ 1 + (x / α) ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (((tendsto_const_nhds (x := x)).div_atTop (tendsto_id (α := ℝ))).pow 2)
  have hlim : Tendsto (fun α : ℝ ↦ 2 * x ^ 2 / (Real.sqrt (1 + (x / α) ^ 2) + 1)) atTop
      (𝓝 (2 * x ^ 2 / (Real.sqrt 1 + 1))) :=
    tendsto_const_nhds.div ((Real.continuous_sqrt.continuousAt.tendsto.comp hdiv).add
      tendsto_const_nhds) (by positivity)
  rw [Real.sqrt_one, show (2 * x ^ 2 / (1 + 1) : ℝ) = x ^ 2 by ring] at hlim
  exact hlim

/-! ### 2. Lemma 6: Global Strict Monotonicity in Smoothing `α` -/

private lemma not_forall_Ioo_driftParam_eq_oscForcing {μ₀ ε A ω t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    ¬ ∀ s ∈ Ioo 0 t, driftParam μ₀ ε s = oscForcing A ω s := by
  intro h
  have h1 : ∀ s ∈ Ioo 0 t, -ε = -A * ω * Real.sin (ω * s) := fun s hs ↦ by
    have h0 := deriv_eq_zero_of_eq_on_Ioo
      (fun r _ ↦ (hasDerivAt_driftParam μ₀ ε r).sub (hasDerivAt_oscForcing A ω r))
      (fun r hr ↦ sub_eq_zero.mpr (h r hr)) s hs
    linarith
  obtain ⟨s, hs⟩ := nonempty_Ioo.mpr ht
  by_cases hω : ω = 0
  · have hs1 := h1 s hs; simp [hω] at hs1; linarith
  · have h2 : ∀ r ∈ Ioo 0 t, A * Real.cos (ω * r) = 0 := fun r hr ↦ by
      have h0 := deriv_eq_zero_of_eq_on_Ioo (f := fun u ↦ -ε - (-A * ω * Real.sin (ω * u)))
        (f' := fun u ↦ A * ω ^ 2 * Real.cos (ω * u))
        (fun u _ ↦ by
          have hlin : HasDerivAt (fun v ↦ ω * v) ω u := by simpa using (hasDerivAt_id u).const_mul ω
          have hsin := ((Real.hasDerivAt_sin (ω * u)).comp u hlin).const_mul (-A * ω)
          exact ((hasDerivAt_const u (-ε)).sub hsin).congr_deriv (by ring))
        (fun u hu ↦ sub_eq_zero.mpr (h1 u hu)) r hr
      rw [show A * ω ^ 2 * Real.cos (ω * r) = ω ^ 2 * (A * Real.cos (ω * r)) by ring,
        mul_eq_zero] at h0
      exact h0.resolve_left (pow_ne_zero 2 hω)
    have h0 := deriv_eq_zero_of_eq_on_Ioo (fun r _ ↦ hasDerivAt_driftParam μ₀ ε r)
      (fun r hr ↦ by rw [h r hr, oscForcing_apply, h2 r hr]) s hs
    linarith

/-- Nonstrict trajectory monotonicity (`final1D.tex`, Lemma 6): for `0 ≤ α₁ ≤ α₂` and `t ≥ 0`,
`smoothedSol α₂ ... t ≤ smoothedSol α₁ ... t`. -/
theorem smoothedSol_le_of_le {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂)
    (μ₀ ε A ω x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    smoothedSol α₂ μ₀ ε A ω x₀ t ≤ smoothedSol α₁ μ₀ ε A ω x₀ t :=
  ODE.ode_comparison_le_of_le (a := 0) (b := t) (K := 2)
    (F := smoothedVF α₁ (driftParam μ₀ ε) (oscForcing A ω)) (by norm_num)
    (continuous_smoothedSol α₂ μ₀ ε A ω x₀).continuousOn
    (continuous_smoothedSol α₁ μ₀ ε A ω x₀).continuousOn
    (fun s _ ↦ hasDerivAt_smoothedSol α₂ μ₀ ε A ω x₀ s)
    (fun s _ ↦ hasDerivAt_smoothedSol α₁ μ₀ ε A ω x₀ s)
    (fun _ _ y₁ y₂ hy ↦ by
      have h := abs_smoothedNonlin_sub_le α₁ y₁ y₂
      rw [abs_of_nonneg (sub_nonneg.mpr hy)] at h
      simp only [smoothedVF_apply]
      linarith [(le_abs_self _).trans h])
    (fun s _ ↦ by
      simp only [smoothedVF_apply]
      linarith [smoothedNonlin_le_of_le hα₁ hα (smoothedSol α₂ μ₀ ε A ω x₀ s)])
    (fun _ _ ↦ le_rfl) (by simp) t ⟨ht, le_rfl⟩

/-- Strict trajectory comparison whenever the less-smoothed solution is not identically zero on
`[0, t]`. -/
theorem smoothedSol_lt_of_lt_of_exists_ne_zero {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ < α₂)
    {μ₀ ε A ω x₀ t : ℝ} (ht : 0 < t)
    (hne : ∃ s ∈ Icc 0 t, smoothedSol α₁ μ₀ ε A ω x₀ s ≠ 0) :
    smoothedSol α₂ μ₀ ε A ω x₀ t < smoothedSol α₁ μ₀ ε A ω x₀ t := by
  have hle : ∀ s ≥ 0, smoothedSol α₂ μ₀ ε A ω x₀ s ≤ smoothedSol α₁ μ₀ ε A ω x₀ s :=
    fun s hs ↦ smoothedSol_le_of_le hα₁ hα.le μ₀ ε A ω x₀ hs
  refine lt_of_le_of_ne (hle t ht.le) fun heq ↦ ?_
  have heq_Ioo := eq_zero_of_sub_hasDerivAt_ge ht.le
    (continuous_smoothedSol α₂ μ₀ ε A ω x₀).continuousOn
    (continuous_smoothedSol α₁ μ₀ ε A ω x₀).continuousOn
    (fun s _ ↦ hasDerivAt_smoothedSol α₂ μ₀ ε A ω x₀ s)
    (fun s _ ↦ hasDerivAt_smoothedSol α₁ μ₀ ε A ω x₀ s)
    (fun s hs ↦ hle s hs.1)
    (fun s hs ↦ by
      have h := abs_smoothedNonlin_sub_le α₁ (smoothedSol α₂ μ₀ ε A ω x₀ s)
        (smoothedSol α₁ μ₀ ε A ω x₀ s)
      rw [abs_sub_comm (smoothedSol α₂ μ₀ ε A ω x₀ s),
        abs_of_nonneg (sub_nonneg.mpr (hle s hs.1.le))] at h
      simp only [smoothedVF_apply]
      linarith [(le_abs_self _).trans h,
        smoothedNonlin_le_of_le hα₁ hα.le (smoothedSol α₂ μ₀ ε A ω x₀ s)])
    heq
  have hs_zero : EqOn (smoothedSol α₁ μ₀ ε A ω x₀) (fun _ ↦ 0) (Ioo 0 t) := fun s hs ↦ by
    obtain ⟨hxy, hd⟩ := heq_Ioo s hs
    simp only [smoothedVF_apply, hxy] at hd
    by_contra hnz
    exact (smoothedNonlin_lt_of_lt hα₁ hα hnz).ne (by linarith)
  have hIcc_zero := hs_zero.of_subset_closure (continuous_smoothedSol α₁ μ₀ ε A ω x₀).continuousOn
    continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo ht.ne])
  obtain ⟨r, hr, hrne⟩ := hne
  exact hrne (hIcc_zero hr)

/-- **Lemma 6 (`\label{dec2}`, trajectory comparison)**: for any `0 ≤ α₁ < α₂`, `ε > 0`, and
`t > 0`, `smoothedSol α₂ μ₀ ε A ω x₀ t < smoothedSol α₁ μ₀ ε A ω x₀ t`. -/
theorem smoothedSol_lt_of_lt {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ < α₂)
    (μ₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (A ω x₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    smoothedSol α₂ μ₀ ε A ω x₀ t < smoothedSol α₁ μ₀ ε A ω x₀ t := by
  refine smoothedSol_lt_of_lt_of_exists_ne_zero hα₁ hα ht ?_
  by_contra! hzero
  apply not_forall_Ioo_driftParam_eq_oscForcing (μ₀ := μ₀) (A := A) (ω := ω) hε ht
  intro s hs
  have hd := deriv_eq_zero_of_eq_on_Ioo (fun r _ ↦ hasDerivAt_smoothedSol α₁ μ₀ ε A ω x₀ r)
    (fun r hr ↦ hzero r (Ioo_subset_Icc_self hr)) s hs
  rw [smoothedVF_apply, hzero s (Ioo_subset_Icc_self hs), smoothedNonlin_zero_right hα₁,
    zero_sub] at hd
  linarith

/-- Canonical global solution `v(t) = ∂x/∂α(t, α)` of the linear variational ODE
`dv/dt = (2 x(t) / √(α² + x(t)²)) v + (2 α / √(α² + x(t)²) - 2)`, `v(0) = 0`. -/
noncomputable def smoothedSolAlphaDeriv (α μ₀ ε A ω x₀ : ℝ) : ℝ → ℝ :=
  ODE.nonautFlowGlobal
    (fun s v ↦
      (2 * smoothedSol α μ₀ ε A ω x₀ s /
          Real.sqrt (α ^ 2 + (smoothedSol α μ₀ ε A ω x₀ s) ^ 2)) * v +
        (2 * α / Real.sqrt (α ^ 2 + (smoothedSol α μ₀ ε A ω x₀ s) ^ 2) - 2))
    0 0

theorem smoothedSolAlphaDeriv_def (α μ₀ ε A ω x₀ : ℝ) :
    smoothedSolAlphaDeriv α μ₀ ε A ω x₀ =
      ODE.nonautFlowGlobal
        (fun s v ↦
          (2 * smoothedSol α μ₀ ε A ω x₀ s /
              Real.sqrt (α ^ 2 + (smoothedSol α μ₀ ε A ω x₀ s) ^ 2)) * v +
            (2 * α / Real.sqrt (α ^ 2 + (smoothedSol α μ₀ ε A ω x₀ s) ^ 2) - 2))
        0 0 := by rfl

@[simp, grind =]
theorem smoothedSolAlphaDeriv_zero_time (α μ₀ ε A ω x₀ : ℝ) :
    smoothedSolAlphaDeriv α μ₀ ε A ω x₀ 0 = 0 := by
  rw [smoothedSolAlphaDeriv_def]
  exact ODE.nonautFlowGlobal_init _ 0 0

private lemma continuous_varVF {α : ℝ} (hα : 0 < α) (μ₀ ε A ω x₀ : ℝ) :
    Continuous (uncurry fun s v ↦
      (2 * smoothedSol α μ₀ ε A ω x₀ s /
          Real.sqrt (α ^ 2 + (smoothedSol α μ₀ ε A ω x₀ s) ^ 2)) * v +
        (2 * α / Real.sqrt (α ^ 2 + (smoothedSol α μ₀ ε A ω x₀ s) ^ 2) - 2)) := by
  have hcont_s : Continuous (smoothedSol α μ₀ ε A ω x₀) := continuous_smoothedSol α μ₀ ε A ω x₀
  have hne : ∀ s : ℝ, Real.sqrt (α ^ 2 + (smoothedSol α μ₀ ε A ω x₀ s) ^ 2) ≠ 0 := fun s ↦
    Real.sqrt_ne_zero'.mpr (by positivity)
  have hsq : Continuous (fun s ↦ Real.sqrt (α ^ 2 + (smoothedSol α μ₀ ε A ω x₀ s) ^ 2)) := by
    fun_prop
  have hp : Continuous (fun p : ℝ × ℝ ↦
      2 * smoothedSol α μ₀ ε A ω x₀ p.1 /
        Real.sqrt (α ^ 2 + (smoothedSol α μ₀ ε A ω x₀ p.1) ^ 2)) :=
    (continuous_const.mul (hcont_s.comp continuous_fst)).div (hsq.comp continuous_fst)
      fun p ↦ hne p.1
  have hq : Continuous (fun p : ℝ × ℝ ↦
      2 * α / Real.sqrt (α ^ 2 + (smoothedSol α μ₀ ε A ω x₀ p.1) ^ 2) - 2) :=
    (continuous_const.div (hsq.comp continuous_fst) fun p ↦ hne p.1).sub continuous_const
  exact (hp.mul continuous_snd).add hq

private lemma lip_varVF (α μ₀ ε A ω x₀ s v₁ v₂ : ℝ) :
    ‖((2 * smoothedSol α μ₀ ε A ω x₀ s /
          Real.sqrt (α ^ 2 + (smoothedSol α μ₀ ε A ω x₀ s) ^ 2)) * v₁ +
        (2 * α / Real.sqrt (α ^ 2 + (smoothedSol α μ₀ ε A ω x₀ s) ^ 2) - 2)) -
      ((2 * smoothedSol α μ₀ ε A ω x₀ s /
          Real.sqrt (α ^ 2 + (smoothedSol α μ₀ ε A ω x₀ s) ^ 2)) * v₂ +
        (2 * α / Real.sqrt (α ^ 2 + (smoothedSol α μ₀ ε A ω x₀ s) ^ 2) - 2))‖ ≤
      2 * ‖v₁ - v₂‖ := by
  set x := smoothedSol α μ₀ ε A ω x₀ s
  have hsub : ((2 * x / Real.sqrt (α ^ 2 + x ^ 2)) * v₁ +
        (2 * α / Real.sqrt (α ^ 2 + x ^ 2) - 2)) -
      ((2 * x / Real.sqrt (α ^ 2 + x ^ 2)) * v₂ +
        (2 * α / Real.sqrt (α ^ 2 + x ^ 2) - 2)) =
      (2 * x / Real.sqrt (α ^ 2 + x ^ 2)) * (v₁ - v₂) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hsub, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  by_cases hrt : Real.sqrt (α ^ 2 + x ^ 2) = 0
  · simp [hrt]
  · have hpos : 0 < Real.sqrt (α ^ 2 + x ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hrt)
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hpos,
      div_le_iff₀ hpos]
    have hle : |x| ≤ Real.sqrt (α ^ 2 + x ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs x]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg α])
    linarith

/-- `smoothedSolAlphaDeriv` solves the true variational ODE everywhere on `ℝ` for `α > 0`. -/
theorem hasDerivAt_smoothedSolAlphaDeriv {α : ℝ} (hα : 0 < α) (μ₀ ε A ω x₀ t : ℝ) :
    HasDerivAt (smoothedSolAlphaDeriv α μ₀ ε A ω x₀)
      ((2 * smoothedSol α μ₀ ε A ω x₀ t /
          Real.sqrt (α ^ 2 + (smoothedSol α μ₀ ε A ω x₀ t) ^ 2)) *
        smoothedSolAlphaDeriv α μ₀ ε A ω x₀ t +
        (2 * α / Real.sqrt (α ^ 2 + (smoothedSol α μ₀ ε A ω x₀ t) ^ 2) - 2)) t := by
  rw [smoothedSolAlphaDeriv_def]
  exact ODE.hasDerivAt_nonautFlowGlobal (continuous_varVF hα μ₀ ε A ω x₀)
    (lip_varVF α μ₀ ε A ω x₀) 0 0 t

private lemma continuous_smoothedSolAlphaDeriv {α : ℝ} (hα : 0 < α) (μ₀ ε A ω x₀ : ℝ) :
    Continuous (smoothedSolAlphaDeriv α μ₀ ε A ω x₀) :=
  continuous_iff_continuousAt.mpr fun r ↦
    (hasDerivAt_smoothedSolAlphaDeriv hα μ₀ ε A ω x₀ r).continuousAt

private lemma abs_sub_left_le_of_mem_Icc {a b ξ : ℝ} (h : ξ ∈ Icc (min a b) (max a b)) :
    |ξ - a| ≤ |b - a| := by
  rcases le_total a b with h1 | h1
  · rw [min_eq_left h1, max_eq_right h1] at h
    rw [abs_of_nonneg (sub_nonneg.mpr h.1), abs_of_nonneg (sub_nonneg.mpr h1)]; linarith [h.2]
  · rw [min_eq_right h1, max_eq_left h1] at h
    rw [abs_of_nonpos (sub_nonpos.mpr h.2), abs_of_nonpos (sub_nonpos.mpr h1)]; linarith [h.1]

private lemma abs_partial_smooth_sub_le {α a₁ a₂ : ℝ} (hα : 0 < α) (ha₁ : α / 2 ≤ a₁)
    (ha₂ : α / 2 ≤ a₂) (y₁ y₂ : ℝ) :
    |2 * y₁ / Real.sqrt (a₁ ^ 2 + y₁ ^ 2) - 2 * y₂ / Real.sqrt (a₂ ^ 2 + y₂ ^ 2)| ≤
      (8 / α) * (|a₁ - a₂| + |y₁ - y₂|) ∧
    |2 * a₁ / Real.sqrt (a₁ ^ 2 + y₁ ^ 2) - 2 * a₂ / Real.sqrt (a₂ ^ 2 + y₂ ^ 2)| ≤
      (8 / α) * (|a₁ - a₂| + |y₁ - y₂|) := by
  set r₁ := Real.sqrt (a₁ ^ 2 + y₁ ^ 2); set r₂ := Real.sqrt (a₂ ^ 2 + y₂ ^ 2)
  have ha₁_nn : 0 ≤ a₁ := by linarith
  have ha₂_nn : 0 ≤ a₂ := by linarith
  have hr₁ : α / 2 ≤ r₁ := ha₁.trans (by
    rw [← Real.sqrt_sq ha₁_nn]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y₁]))
  have hr₂ : α / 2 ≤ r₂ := ha₂.trans (by
    rw [← Real.sqrt_sq ha₂_nn]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y₂]))
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₂_pos : 0 < r₂ := by linarith
  have hy₁ : |y₁| ≤ r₁ := by
    rw [← Real.sqrt_sq_eq_abs y₁]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg a₁])
  have hy₂ : |y₂| ≤ r₂ := by
    rw [← Real.sqrt_sq_eq_abs y₂]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg a₂])
  have ha₁_r : |a₁| ≤ r₁ := by
    rw [abs_of_nonneg ha₁_nn, ← Real.sqrt_sq ha₁_nn]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y₁])
  have ha₂_r : |a₂| ≤ r₂ := by
    rw [abs_of_nonneg ha₂_nn, ← Real.sqrt_sq ha₂_nn]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y₂])
  have hr_diff : |r₁ - r₂| ≤ |a₁ - a₂| + |y₁ - y₂| := by
    have hsq : (r₁ - r₂) * (r₁ + r₂) = (a₁ - a₂) * (a₁ + a₂) + (y₁ - y₂) * (y₁ + y₂) := by
      have h1 : r₁ ^ 2 = a₁ ^ 2 + y₁ ^ 2 := Real.sq_sqrt (by positivity)
      have h2 : r₂ ^ 2 = a₂ ^ 2 + y₂ ^ 2 := Real.sq_sqrt (by positivity)
      linarith [show (r₁ - r₂) * (r₁ + r₂) = r₁ ^ 2 - r₂ ^ 2 by ring,
        show (a₁ - a₂) * (a₁ + a₂) = a₁ ^ 2 - a₂ ^ 2 by ring,
        show (y₁ - y₂) * (y₁ + y₂) = y₁ ^ 2 - y₂ ^ 2 by ring]
    have hsum : 0 < r₁ + r₂ := by linarith
    have hbound : |(r₁ - r₂) * (r₁ + r₂)| ≤ (|a₁ - a₂| + |y₁ - y₂|) * (r₁ + r₂) := by
      rw [hsq]
      calc |(a₁ - a₂) * (a₁ + a₂) + (y₁ - y₂) * (y₁ + y₂)|
        _ ≤ |a₁ - a₂| * |a₁ + a₂| + |y₁ - y₂| * |y₁ + y₂| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ |a₁ - a₂| * (r₁ + r₂) + |y₁ - y₂| * (r₁ + r₂) :=
            add_le_add (mul_le_mul_of_nonneg_left
              ((abs_add_le _ _).trans (add_le_add ha₁_r ha₂_r)) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left
                ((abs_add_le _ _).trans (add_le_add hy₁ hy₂)) (abs_nonneg _))
        _ = (|a₁ - a₂| + |y₁ - y₂|) * (r₁ + r₂) := by ring
    rw [abs_mul, abs_of_pos hsum] at hbound
    exact le_of_mul_le_mul_right hbound hsum
  have inv_r₁ : r₁⁻¹ ≤ 2 / α := by
    rw [inv_le_iff_one_le_mul₀ hr₁_pos]
    calc (1 : ℝ) = (2 / α) * (α / 2) := by field_simp [hα.ne']
      _ ≤ (2 / α) * r₁ := mul_le_mul_of_nonneg_left hr₁ (by positivity)
  have step (u₁ u₂ : ℝ) (hu₂ : |u₂| ≤ r₂) (hdu : |u₁ - u₂| ≤ |a₁ - a₂| + |y₁ - y₂|) :
      |2 * u₁ / r₁ - 2 * u₂ / r₂| ≤ (8 / α) * (|a₁ - a₂| + |y₁ - y₂|) := by
    have hid : 2 * u₁ / r₁ - 2 * u₂ / r₂ =
        2 * ((u₁ - u₂) * r₁⁻¹ + (u₂ / r₂) * (r₂ - r₁) * r₁⁻¹) := by
      field_simp [hr₁_pos.ne', hr₂_pos.ne']; ring
    rw [hid, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have htri : |(u₁ - u₂) * r₁⁻¹ + (u₂ / r₂) * (r₂ - r₁) * r₁⁻¹| ≤
        |u₁ - u₂| * r₁⁻¹ + |r₂ - r₁| * r₁⁻¹ := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (inv_pos.mpr hr₁_pos)]
      · rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hr₁_pos)]
        refine mul_le_mul_of_nonneg_right ?_ (inv_pos.mpr hr₁_pos).le
        have hq : |u₂ / r₂| ≤ 1 := by
          rw [abs_div, abs_of_pos hr₂_pos, div_le_one hr₂_pos]; exact hu₂
        exact (mul_le_mul_of_nonneg_right hq (abs_nonneg _)).trans_eq (one_mul _)
    have hr_diff' : |r₂ - r₁| ≤ |a₁ - a₂| + |y₁ - y₂| := by rw [abs_sub_comm]; exact hr_diff
    calc 2 * |(u₁ - u₂) * r₁⁻¹ + (u₂ / r₂) * (r₂ - r₁) * r₁⁻¹|
      _ ≤ 2 * (|u₁ - u₂| * r₁⁻¹ + |r₂ - r₁| * r₁⁻¹) := by gcongr
      _ ≤ 2 * ((|a₁ - a₂| + |y₁ - y₂|) * (2 / α) + (|a₁ - a₂| + |y₁ - y₂|) * (2 / α)) := by gcongr
      _ = (8 / α) * (|a₁ - a₂| + |y₁ - y₂|) := by ring
  exact ⟨step y₁ y₂ hy₂ (by linarith [abs_nonneg (a₁ - a₂)]),
    step a₁ a₂ ha₂_r (by linarith [abs_nonneg (y₁ - y₂)])⟩

private lemma exists_smoothedSol_sub_linear_le {α : ℝ} (hα : 0 < α) (μ₀ ε A ω x₀ : ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ 0, ∀ h : ℝ, |h| ≤ α / 2 → ∀ s ∈ Icc (-T) T,
      |smoothedSol (α + h) μ₀ ε A ω x₀ s - smoothedSol α μ₀ ε A ω x₀ s -
          h * smoothedSolAlphaDeriv α μ₀ ε A ω x₀ s| ≤
        C * h ^ 2 := by
  let x := smoothedSol α μ₀ ε A ω x₀; let v := smoothedSolAlphaDeriv α μ₀ ε A ω x₀
  set E_T := Real.exp (2 * T) - 1
  have hE_nn : 0 ≤ E_T := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  set C₀ : ℝ := (8 / α) * (1 + E_T) * E_T + (8 / α)
  refine ⟨C₀ * E_T / 2, by positivity, fun h hh s hs ↦ ?_⟩
  have hαh : α / 2 ≤ α + h := by linarith [(abs_le.mp hh).1]
  have hα_pos : 0 < α + h := by linarith
  let xh := smoothedSol (α + h) μ₀ ε A ω x₀
  let w : ℝ → ℝ := fun r ↦ xh r - x r - h * v r
  have hw_deriv : ∀ r ∈ Ioo (-T) T,
      HasDerivAt w
        ((smoothedNonlin (α + h) (xh r) - smoothedNonlin (α + h) (x r) -
            (2 * x r / Real.sqrt (α ^ 2 + (x r) ^ 2)) * (xh r - x r)) +
          (smoothedNonlin (α + h) (x r) - smoothedNonlin α (x r) -
            h * (2 * α / Real.sqrt (α ^ 2 + (x r) ^ 2) - 2)) +
          (2 * x r / Real.sqrt (α ^ 2 + (x r) ^ 2)) * w r) r := fun r _ ↦ by
    refine (((hasDerivAt_smoothedSol (α + h) μ₀ ε A ω x₀ r).sub
      (hasDerivAt_smoothedSol α μ₀ ε A ω x₀ r)).sub
      ((hasDerivAt_smoothedSolAlphaDeriv hα μ₀ ε A ω x₀ r).const_mul h)).congr_deriv ?_
    simp only [smoothedVF_apply, w]; ring
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := w)
    (a := -T) (b := T) (t₀ := 0) (δ := 0) (K := 2) (ε := C₀ * h ^ 2)
    ⟨by linarith, hT⟩
    (((continuous_smoothedSol (α + h) μ₀ ε A ω x₀).sub
      (continuous_smoothedSol α μ₀ ε A ω x₀)).sub
      ((continuous_smoothedSolAlphaDeriv hα μ₀ ε A ω x₀).const_mul h)).continuousOn
    hw_deriv (by simp [w, xh, x, v]) (fun r hr ↦ ?_) s hs
  · rw [Real.norm_eq_abs, gronwallBound_of_K_ne_0 (by norm_num : (2 : ℝ) ≠ 0), sub_zero] at hgr
    dsimp only at hgr
    have hexp : Real.exp (2 * |s|) - 1 ≤ E_T := by
      have habs : |s| ≤ T := abs_le.mpr hs
      linarith [Real.exp_le_exp.mpr (by linarith : 2 * |s| ≤ 2 * T)]
    calc |w s| ≤ 0 * Real.exp (2 * |s|) + C₀ * h ^ 2 / 2 * (Real.exp (2 * |s|) - 1) := hgr
      _ = C₀ * (Real.exp (2 * |s|) - 1) / 2 * h ^ 2 := by ring
      _ ≤ C₀ * E_T / 2 * h ^ 2 := by gcongr
  · have hxr : |xh r - x r| ≤ |h| * E_T := by
      have hd := dist_smoothedSol_alpha_le hα_pos.le hα.le μ₀ ε A ω x₀ r
      rw [add_sub_cancel_left] at hd
      have habs_r : |r| ≤ T := abs_le.mpr (Ioo_subset_Icc_self hr)
      have hexp : Real.exp (2 * |r|) - 1 ≤ E_T := by
        linarith [Real.exp_le_exp.mpr (by linarith : 2 * |r| ≤ 2 * T)]
      exact hd.trans (mul_le_mul_of_nonneg_left hexp (abs_nonneg h))
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_between (f := smoothedNonlin (α + h)) (a := x r)
      (b := xh r) fun u _ ↦ hasDerivAt_smoothedNonlin_right hα_pos.ne' u
    have ht1 : |smoothedNonlin (α + h) (xh r) - smoothedNonlin (α + h) (x r) -
        (2 * x r / Real.sqrt (α ^ 2 + (x r) ^ 2)) * (xh r - x r)| ≤
        (8 / α) * (1 + E_T) * E_T * h ^ 2 := by
      rw [hξ_eq, ← sub_mul, abs_mul]
      have hξ_d : |ξ - x r| ≤ |h| * E_T := (abs_sub_left_le_of_mem_Icc hξ).trans hxr
      have hlip := (abs_partial_smooth_sub_le hα hαh (by linarith : α / 2 ≤ α) ξ (x r)).1
      rw [add_sub_cancel_left] at hlip
      calc _ ≤ ((8 / α) * (|h| + |ξ - x r|)) * (|h| * E_T) := by gcongr
        _ ≤ ((8 / α) * (|h| + |h| * E_T)) * (|h| * E_T) := by gcongr
        _ = (8 / α) * (1 + E_T) * E_T * h ^ 2 := by rw [← sq_abs h]; ring
    obtain ⟨η, hη, hη_eq⟩ := exists_deriv_between (f := fun a ↦ smoothedNonlin a (x r)) (a := α)
      (b := α + h) fun a ha ↦ hasDerivAt_smoothedNonlin_left
        (by linarith [ha.1, le_min (by linarith : α / 2 ≤ α) hαh]) (x r)
    have ht2 : |smoothedNonlin (α + h) (x r) - smoothedNonlin α (x r) -
        h * (2 * α / Real.sqrt (α ^ 2 + (x r) ^ 2) - 2)| ≤ (8 / α) * h ^ 2 := by
      have hsub : smoothedNonlin (α + h) (x r) - smoothedNonlin α (x r) -
          h * (2 * α / Real.sqrt (α ^ 2 + (x r) ^ 2) - 2) =
          (2 * η / Real.sqrt (η ^ 2 + (x r) ^ 2) -
            2 * α / Real.sqrt (α ^ 2 + (x r) ^ 2)) * h := by
        rw [hη_eq]; ring
      rw [hsub, abs_mul]
      have hη_lo : α / 2 ≤ η := (le_min (by linarith : α / 2 ≤ α) hαh).trans hη.1
      have hη_d : |η - α| ≤ |h| := by simpa using abs_sub_left_le_of_mem_Icc hη
      have hlip := (abs_partial_smooth_sub_le hα hη_lo (by linarith : α / 2 ≤ α) (x r) (x r)).2
      rw [sub_self, abs_zero, add_zero] at hlip
      calc _ ≤ ((8 / α) * |η - α|) * |h| := by gcongr
        _ ≤ ((8 / α) * |h|) * |h| := by gcongr
        _ = (8 / α) * h ^ 2 := by rw [← sq_abs h]; ring
    have ht3 : |(2 * x r / Real.sqrt (α ^ 2 + (x r) ^ 2)) * w r| ≤ 2 * |w r| := by
      have h := lip_varVF α μ₀ ε A ω x₀ r (w r) 0
      simpa only [mul_zero, zero_add, sub_zero, add_sub_cancel_right, Real.norm_eq_abs] using h
    rw [Real.norm_eq_abs]
    calc _ ≤ |smoothedNonlin (α + h) (xh r) - smoothedNonlin (α + h) (x r) -
              (2 * x r / Real.sqrt (α ^ 2 + x r ^ 2)) * (xh r - x r)| +
            |smoothedNonlin (α + h) (x r) - smoothedNonlin α (x r) -
              h * (2 * α / Real.sqrt (α ^ 2 + x r ^ 2) - 2)| +
            |(2 * x r / Real.sqrt (α ^ 2 + x r ^ 2)) * w r| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (8 / α) * (1 + E_T) * E_T * h ^ 2 + (8 / α) * h ^ 2 + 2 * |w r| :=
          add_le_add (add_le_add ht1 ht2) ht3
      _ = 2 * |w r| + C₀ * h ^ 2 := by simp only [C₀]; ring

/-- Differentiability of `α ↦ smoothedSol α μ₀ ε A ω x₀ t` at `α > 0` with derivative given by
the canonical variational solution `smoothedSolAlphaDeriv α μ₀ ε A ω x₀ t`. -/
theorem hasDerivAt_smoothedSol_alpha {α : ℝ} (hα : 0 < α) (μ₀ ε A ω x₀ t : ℝ) :
    HasDerivAt (fun a ↦ smoothedSol a μ₀ ε A ω x₀ t)
      (smoothedSolAlphaDeriv α μ₀ ε A ω x₀ t) α := by
  obtain ⟨C, _, hC⟩ := exists_smoothedSol_sub_linear_le hα μ₀ ε A ω x₀ (abs_nonneg t)
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
    (lt_min (half_pos hα) (div_pos hc (by positivity : 0 < C + 1)))] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hbound := hC h (hh.trans_le (min_le_left _ _)).le t ⟨neg_abs_le t, le_abs_self t⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  calc _ ≤ C * h ^ 2 := hbound
    _ = (C * |h|) * |h| := by rw [← sq_abs h]; ring
    _ ≤ c * |h| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg h)
        have hh2 : |h| ≤ c / (C + 1) := (hh.trans_le (min_le_right _ _)).le
        calc C * |h| ≤ (C + 1) * |h| := by nlinarith [abs_nonneg h]
          _ ≤ (C + 1) * (c / (C + 1)) := by gcongr
          _ = c := by field_simp [(by positivity : C + 1 ≠ 0)]

/-- **Lemma 6 (`\label{dec2}`, variational sign)**: for `α > 0`, `ε > 0`, and `t > 0`, the
variational derivative satisfies `∂x/∂α = smoothedSolAlphaDeriv α μ₀ ε A ω x₀ t < 0`. -/
theorem smoothedSolAlphaDeriv_neg {α : ℝ} (hα : 0 < α) (μ₀ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (A ω x₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    smoothedSolAlphaDeriv α μ₀ ε A ω x₀ t < 0 := by
  have hv_le : ∀ s ≥ 0, smoothedSolAlphaDeriv α μ₀ ε A ω x₀ s ≤ 0 := fun s hs ↦ by
    have hd := hasDerivAt_smoothedSol_alpha hα μ₀ ε A ω x₀ s
    by_contra! hpos
    have hpos' : 0 < smoothedSolAlphaDeriv α μ₀ ε A ω x₀ s := hpos
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono (s := Ioi α) α fun _ hz ↦ (Set.mem_Ioi.mp hz).ne')
    obtain ⟨a, ha_slope, ha_gt⟩ :=
      ((hslope.eventually (lt_mem_nhds hpos')).and self_mem_nhdsWithin).frequently.exists
    rw [slope_def_field] at ha_slope
    have hnum : smoothedSol a μ₀ ε A ω x₀ s - smoothedSol α μ₀ ε A ω x₀ s ≤ 0 :=
      sub_nonpos.mpr (smoothedSol_le_of_le hα.le (Set.mem_Ioi.mp ha_gt).le μ₀ ε A ω x₀ hs)
    linarith [div_nonpos_of_nonpos_of_nonneg hnum (sub_pos.mpr ha_gt).le]
  refine lt_of_le_of_ne (hv_le t ht.le) fun heq ↦ ?_
  have heq_Ioo := eq_zero_of_sub_hasDerivAt_ge ht.le
    (continuous_smoothedSolAlphaDeriv hα μ₀ ε A ω x₀).continuousOn continuousOn_const
    (fun s _ ↦ hasDerivAt_smoothedSolAlphaDeriv hα μ₀ ε A ω x₀ s)
    (fun s _ ↦ hasDerivAt_const s (0 : ℝ)) (fun s hs ↦ hv_le s hs.1)
    (fun s hs ↦ by
      set xs := smoothedSol α μ₀ ε A ω x₀ s
      have hrt : α ≤ Real.sqrt (α ^ 2 + xs ^ 2) := by
        calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα.le).symm
          _ ≤ Real.sqrt (α ^ 2 + xs ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg xs])
      have hp : 0 ≤ 2 * xs / Real.sqrt (α ^ 2 + xs ^ 2) + 2 := by
        have h1 := lip_varVF α μ₀ ε A ω x₀ s 1 0
        simp only [mul_one, mul_zero, sub_zero, Real.norm_eq_abs] at h1
        linarith [(abs_le.mp h1).1]
      have hq : 2 * α / Real.sqrt (α ^ 2 + xs ^ 2) - 2 ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ (by linarith)]; linarith
      have hv := hv_le s hs.1.le
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hp hv])
    heq
  have hx_zero : ∀ s ∈ Ioo 0 t, smoothedSol α μ₀ ε A ω x₀ s = 0 := fun s hs ↦ by
    obtain ⟨hv0, hd⟩ := heq_Ioo s hs
    rw [hv0, mul_zero, zero_add, zero_sub, neg_eq_zero, sub_eq_zero] at hd
    have hrt_pos : 0 < Real.sqrt (α ^ 2 + (smoothedSol α μ₀ ε A ω x₀ s) ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have hrt_eq : Real.sqrt (α ^ 2 + (smoothedSol α μ₀ ε A ω x₀ s) ^ 2) = α := by
      rw [div_eq_iff hrt_pos.ne'] at hd; linarith
    have hsq : α ^ 2 + (smoothedSol α μ₀ ε A ω x₀ s) ^ 2 = α ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ α ^ 2 + (smoothedSol α μ₀ ε A ω x₀ s) ^ 2), hrt_eq]
    exact sq_eq_zero_iff.mp (by linarith)
  apply not_forall_Ioo_driftParam_eq_oscForcing (μ₀ := μ₀) (A := A) (ω := ω) hε ht
  intro s hs
  have hd := deriv_eq_zero_of_eq_on_Ioo (fun r _ ↦ hasDerivAt_smoothedSol α μ₀ ε A ω x₀ r)
    hx_zero s hs
  rw [smoothedVF_apply, hx_zero s hs, smoothedNonlin_zero_right hα.le, zero_sub] at hd
  linarith

/-- Discrepancy counterexample for the proof of Lemma 6 (`final1D.tex:957`): omitting
`+ 2 α / √(α² + x²)` turns the variational equation at `x₀ = 0` into `w' = -2`, whereas the
true `∂x/∂α` satisfies `(∂x/∂α)'(0) = 0` (and vanishes identically when
`μ₀ = ε = A = x₀ = 0`). -/
theorem lemma6_variational_ode_counterexample :
    (∀ a ≥ (0 : ℝ), ∀ t : ℝ, smoothedSol a 0 0 0 0 0 t = 0) ∧
    (∀ t : ℝ, smoothedSolAlphaDeriv 1 0 0 0 0 0 t = 0) ∧
    deriv (smoothedSolAlphaDeriv 1 0 1 0 0 0) 0 = 0 ∧
    (∀ w : ℝ → ℝ, w 0 = 0 →
      (∀ t : ℝ, HasDerivAt w
        ((2 * smoothedSol 1 0 1 0 0 0 t /
            Real.sqrt (1 ^ 2 + (smoothedSol 1 0 1 0 0 0 t) ^ 2)) * w t - 2) t) →
      deriv w 0 = -2) := by
  refine ⟨fun a ha t ↦ ?_, fun t ↦ ?_, ?_, fun w hw0 hwd ↦ ?_⟩
  · exact (eq_smoothedSol_of_hasDerivAt (γ := fun _ ↦ 0) rfl (fun s ↦ by
      rw [smoothedVF_apply, smoothedNonlin_zero_right ha, driftParam_apply, oscForcing_apply]
      simpa using hasDerivAt_const s (0 : ℝ)) t).symm
  · rw [smoothedSolAlphaDeriv_def]
    exact (ODE.eq_nonautFlowGlobal_of_hasDerivAt (γ := fun _ ↦ 0)
      (continuous_varVF (by norm_num) 0 0 0 0 0) (lip_varVF 1 0 0 0 0 0) rfl (fun s ↦ by
        have hsol0 : smoothedSol 1 0 0 0 0 0 s = 0 :=
          (eq_smoothedSol_of_hasDerivAt (γ := fun _ ↦ 0) rfl (fun r ↦ by
            rw [smoothedVF_apply, smoothedNonlin_zero_right (by norm_num : (0 : ℝ) ≤ 1),
              driftParam_apply, oscForcing_apply]
            simpa using hasDerivAt_const r (0 : ℝ)) s).symm
        simpa [hsol0] using hasDerivAt_const s (0 : ℝ)) t).symm
  · have h := hasDerivAt_smoothedSolAlphaDeriv (by norm_num : (0 : ℝ) < 1) 0 1 0 0 0 0
    simp only [smoothedSol_zero_time, smoothedSolAlphaDeriv_zero_time] at h
    simpa using h.deriv
  · simpa [smoothedSol_zero_time, hw0] using (hwd 0).deriv

/-- Nonstrict monotonicity of `tippingTime` in `α ≥ 0` (`final1D.tex`, Lemma 6). -/
theorem tippingTime_le_of_le {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) (μ₀ : ℝ)
    {ε : ℝ} (hε : 0 < ε) (A ω x₀ K : ℝ) :
    tippingTime α₁ μ₀ ε A ω x₀ K ≤ tippingTime α₂ μ₀ ε A ω x₀ K := by
  set t₂ := tippingTime α₂ μ₀ ε A ω x₀ K
  have ht₂_nn : 0 ≤ t₂ := tippingTime_nonneg (hα₁.trans hα) hε K
  rcases le_or_gt x₀ K with hx₀ | hx₀
  · exact tippingTime_le_of_ge ht₂_nn ((smoothedSol_tippingTime (hα₁.trans hα) hε hx₀).symm.trans_le
      (smoothedSol_le_of_le hα₁ hα μ₀ ε A ω x₀ ht₂_nn))
  · exact (le_antisymm (tippingTime_le_of_ge le_rfl (by simpa using hx₀.le))
      (tippingTime_nonneg hα₁ hε K)).trans_le ht₂_nn

/-- Nonstrict decrease of `tippingMu` in `α ≥ 0`. -/
theorem tippingMu_le_of_le {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) (μ₀ : ℝ)
    {ε : ℝ} (hε : 0 < ε) (A ω x₀ K : ℝ) :
    tippingMu α₂ μ₀ ε A ω x₀ K ≤ tippingMu α₁ μ₀ ε A ω x₀ K := by
  rw [tippingMu_def, tippingMu_def]
  have h := tippingTime_le_of_le hα₁ hα μ₀ hε A ω x₀ K
  nlinarith

/-- **Lemma 6 (`\label{dec2}`, tipping-time strict increase)**: for `0 ≤ α₁ < α₂`, `ε > 0`, and
`x₀ < K`, `tippingTime α₁ μ₀ ε A ω x₀ K < tippingTime α₂ μ₀ ε A ω x₀ K`. -/
theorem tippingTime_lt_of_lt {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ < α₂) (μ₀ : ℝ)
    {ε : ℝ} (hε : 0 < ε) (A ω x₀ K : ℝ) (hx₀ : x₀ < K) :
    tippingTime α₁ μ₀ ε A ω x₀ K < tippingTime α₂ μ₀ ε A ω x₀ K := by
  set t₁ := tippingTime α₁ μ₀ ε A ω x₀ K
  refine lt_tippingTime_of_forall_lt (hα₁.trans hα.le) hε (tippingTime_pos hα₁ hε hx₀).le
    fun s hs ↦ ?_
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · simpa using hx₀
  · have hlt := smoothedSol_lt_of_lt hα₁ hα μ₀ hε A ω x₀ hs0
    rcases eq_or_lt_of_le hs.2 with rfl | hst₁
    · rwa [smoothedSol_tippingTime hα₁ hε hx₀.le] at hlt
    · exact hlt.trans (smoothedSol_lt_of_lt_tippingTime hs.1 hst₁)

/-- **Lemma 6 (`\label{dec2}`, tipping-parameter strict decrease)**: for `0 ≤ α₁ < α₂`, `ε > 0`,
and `x₀ < K`, `tippingMu α₂ μ₀ ε A ω x₀ K < tippingMu α₁ μ₀ ε A ω x₀ K`. -/
theorem tippingMu_lt_of_lt {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ < α₂) (μ₀ : ℝ)
    {ε : ℝ} (hε : 0 < ε) (A ω x₀ K : ℝ) (hx₀ : x₀ < K) :
    tippingMu α₂ μ₀ ε A ω x₀ K < tippingMu α₁ μ₀ ε A ω x₀ K := by
  rw [tippingMu_def, tippingMu_def]
  have h := tippingTime_lt_of_lt hα₁ hα μ₀ hε A ω x₀ K hx₀
  nlinarith

/-- Continuity of `tippingTime` in `α ∈ [0, ∞)` whenever `x₀ < K` and `IsTippingAt` holds at
`α₀`. -/
theorem tendsto_tippingTime_nhdsWithin {α₀ : ℝ} (hα₀ : 0 ≤ α₀) {μ₀ ε A ω x₀ K : ℝ}
    (hε : 0 < ε) (hx₀ : x₀ < K)
    (htip : IsTippingAt K (smoothedSol α₀ μ₀ ε A ω x₀) (tippingTime α₀ μ₀ ε A ω x₀ K)) :
    Tendsto (fun α ↦ tippingTime α μ₀ ε A ω x₀ K) (𝓝[Ici 0] α₀)
      (𝓝 (tippingTime α₀ μ₀ ε A ω x₀ K)) := by
  set t₀ := tippingTime α₀ μ₀ ε A ω x₀ K
  have ht₀_pos : 0 < t₀ := tippingTime_pos hα₀ hε hx₀
  rcases isTippingAt_iff.mp htip with ⟨_, _, hd_pos⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  let r := min (t₀ / 2) (η / 2)
  have hr : 0 < r := lt_min (half_pos ht₀_pos) (half_pos hη)
  have hsol_t₀ : smoothedSol α₀ μ₀ ε A ω x₀ t₀ = K := smoothedSol_tippingTime hα₀ hε hx₀.le
  have hder : HasDerivAt (smoothedSol α₀ μ₀ ε A ω x₀)
      (deriv (smoothedSol α₀ μ₀ ε A ω x₀) t₀) t₀ := by
    rw [deriv_smoothedSol]; exact hasDerivAt_smoothedSol α₀ μ₀ ε A ω x₀ t₀
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hder).mono_left
    (nhdsWithin_mono (s := Ioi t₀) t₀ fun _ hs ↦ (Set.mem_Ioi.mp hs).ne')
  obtain ⟨s_hi, hs_slope, hs_gt⟩ := ((hslope.eventually (lt_mem_nhds hd_pos)).and
    (Ioo_mem_nhdsGT (lt_add_of_pos_right t₀ hr))).frequently.exists
  have hs_hi_gtK : K < smoothedSol α₀ μ₀ ε A ω x₀ s_hi := by
    rw [slope_def_field, hsol_t₀, lt_div_iff₀ (sub_pos.mpr hs_gt.1)] at hs_slope
    nlinarith [hs_gt.1]
  let s_lo := t₀ - r
  have hs_lo_nn : 0 ≤ s_lo := by linarith [min_le_left (t₀ / 2) (η / 2)]
  obtain ⟨s_max, hs_max_mem, hs_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hs_lo_nn⟩
    (continuous_smoothedSol α₀ μ₀ ε A ω x₀).continuousOn
  have hm_ltK : smoothedSol α₀ μ₀ ε A ω x₀ s_max < K :=
    smoothedSol_lt_of_lt_tippingTime hs_max_mem.1 (by linarith [hs_max_mem.2])
  let gap := min (K - smoothedSol α₀ μ₀ ε A ω x₀ s_max) (smoothedSol α₀ μ₀ ε A ω x₀ s_hi - K)
  have hgap : 0 < gap := lt_min (sub_pos.mpr hm_ltK) (sub_pos.mpr hs_hi_gtK)
  have hE_pos : 0 < Real.exp (2 * s_hi) := Real.exp_pos _
  refine ⟨gap / Real.exp (2 * s_hi), div_pos hgap hE_pos, fun {α} hα_mem hdist ↦ ?_⟩
  have herr : ∀ s ∈ Icc 0 s_hi,
      |smoothedSol α μ₀ ε A ω x₀ s - smoothedSol α₀ μ₀ ε A ω x₀ s| < gap := fun s hs ↦ by
    have hgr := dist_smoothedSol_alpha_le hα_mem hα₀ μ₀ ε A ω x₀ s
    rw [abs_of_nonneg hs.1] at hgr
    have hexp : Real.exp (2 * s) - 1 < Real.exp (2 * s_hi) := by
      linarith [Real.exp_le_exp.mpr (by linarith [hs.2] : 2 * s ≤ 2 * s_hi)]
    rw [Real.dist_eq] at hdist
    calc _ ≤ |α - α₀| * (Real.exp (2 * s) - 1) := hgr
      _ ≤ |α - α₀| * Real.exp (2 * s_hi) := mul_le_mul_of_nonneg_left hexp.le (abs_nonneg _)
      _ < (gap / Real.exp (2 * s_hi)) * Real.exp (2 * s_hi) := mul_lt_mul_of_pos_right hdist hE_pos
      _ = gap := by field_simp [hE_pos.ne']
  have hlo : s_lo < tippingTime α μ₀ ε A ω x₀ K :=
    lt_tippingTime_of_forall_lt hα_mem hε hs_lo_nn fun s hs ↦ by
      have h1 := (abs_lt.mp (herr s ⟨hs.1, hs.2.trans (by linarith [hs_gt.1])⟩)).2
      have h2 : smoothedSol α₀ μ₀ ε A ω x₀ s ≤ smoothedSol α₀ μ₀ ε A ω x₀ s_max := hs_max hs
      linarith [min_le_left (K - smoothedSol α₀ μ₀ ε A ω x₀ s_max)
        (smoothedSol α₀ μ₀ ε A ω x₀ s_hi - K)]
  have hhi : tippingTime α μ₀ ε A ω x₀ K ≤ s_hi := tippingTime_le_of_ge (by linarith [hs_gt.1]) (by
    have h1 := (abs_lt.mp (herr s_hi ⟨by linarith [hs_gt.1], le_rfl⟩)).1
    linarith [min_le_right (K - smoothedSol α₀ μ₀ ε A ω x₀ s_max)
      (smoothedSol α₀ μ₀ ε A ω x₀ s_hi - K)])
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [min_le_right (t₀ / 2) (η / 2)],
    by linarith [hs_gt.2, min_le_right (t₀ / 2) (η / 2)]⟩

/-- **Lemma 6 (`\label{dec2}`, implicit differentiation)**: for `α > 0`, `ε > 0`, `x₀ < K`, and
`IsTippingAt K (smoothedSol α ...) t₁` at `t₁ = tippingTime α ...`, `tippingTime` is
differentiable at `α` with positive derivative `-x_α(t₁) / x'(t₁) > 0`. -/
theorem hasDerivAt_tippingTime_alpha {α : ℝ} (hα : 0 < α) {μ₀ ε A ω x₀ K : ℝ}
    (hε : 0 < ε) (hx₀ : x₀ < K)
    (htip : IsTippingAt K (smoothedSol α μ₀ ε A ω x₀) (tippingTime α μ₀ ε A ω x₀ K)) :
    HasDerivAt (fun a ↦ tippingTime a μ₀ ε A ω x₀ K)
      (-smoothedSolAlphaDeriv α μ₀ ε A ω x₀ (tippingTime α μ₀ ε A ω x₀ K) /
        deriv (smoothedSol α μ₀ ε A ω x₀) (tippingTime α μ₀ ε A ω x₀ K)) α ∧
    0 < -smoothedSolAlphaDeriv α μ₀ ε A ω x₀ (tippingTime α μ₀ ε A ω x₀ K) /
        deriv (smoothedSol α μ₀ ε A ω x₀) (tippingTime α μ₀ ε A ω x₀ K) := by
  set t₁ := tippingTime α μ₀ ε A ω x₀ K
  set v₁ := smoothedSolAlphaDeriv α μ₀ ε A ω x₀ t₁
  set d₁ := deriv (smoothedSol α μ₀ ε A ω x₀) t₁
  have ht₁_pos : 0 < t₁ := tippingTime_pos hα.le hε hx₀
  have hd₁_pos : 0 < d₁ := (isTippingAt_iff.mp htip).2.2
  refine ⟨?_, div_pos (neg_pos.mpr (smoothedSolAlphaDeriv_neg hα μ₀ hε A ω x₀ ht₁_pos)) hd₁_pos⟩
  obtain ⟨C, hC_nn, hC⟩ :=
    exists_smoothedSol_sub_linear_le hα μ₀ ε A ω x₀ (by positivity : 0 ≤ t₁ + 1)
  have ht_shift : Tendsto (fun h ↦ tippingTime (α + h) μ₀ ε A ω x₀ K - t₁) (𝓝 0) (𝓝 0) := by
    have ht_lim := tendsto_tippingTime_nhdsWithin hα.le hε hx₀ htip
    rw [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds hα)] at ht_lim
    have hadd : Tendsto (fun h : ℝ ↦ α + h) (𝓝 0) (𝓝 α) := by
      simpa using ((continuous_const_add α).continuousAt (x := (0 : ℝ))).tendsto
    simpa [t₁] using (ht_lim.comp hadd).sub (tendsto_const_nhds (x := t₁))
  have hx_deriv : HasDerivAt (smoothedSol α μ₀ ε A ω x₀) d₁ t₁ := by
    rw [show d₁ = deriv (smoothedSol α μ₀ ε A ω x₀) t₁ from rfl, deriv_smoothedSol]
    exact hasDerivAt_smoothedSol α μ₀ ε A ω x₀ t₁
  have hv_cont : ContinuousAt (smoothedSolAlphaDeriv α μ₀ ε A ω x₀) t₁ :=
    (hasDerivAt_smoothedSolAlphaDeriv hα μ₀ ε A ω x₀ t₁).continuousAt
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set E_T := Real.exp (2 * (t₁ + 1)) - 1
  have hE_T : 0 ≤ E_T := sub_nonneg.mpr (Real.one_lt_exp_iff.mpr (by positivity)).le
  set K₀ := 2 * E_T / d₁
  have hK₀ : 0 ≤ K₀ := div_nonneg (mul_nonneg two_pos.le hE_T) hd₁_pos.le
  set ε_x := min (d₁ / 2) (c * d₁ / (4 * (K₀ + 1)))
  have hε_x : 0 < ε_x := lt_min (half_pos hd₁_pos)
    (div_pos (mul_pos hc hd₁_pos) (mul_pos (by norm_num) (by linarith)))
  obtain ⟨η₁, hη₁, hη₁_b⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp hx_deriv)) hε_x)
  obtain ⟨η₂, hη₂, hη₂_b⟩ := Metric.continuousAt_iff.mp hv_cont (c * d₁ / 4) (by positivity)
  obtain ⟨η₀, hη₀, hη₀_b⟩ := Metric.eventually_nhds_iff.mp
    (ht_shift.eventually
      (Metric.ball_mem_nhds 0 (lt_min (lt_min hη₁ hη₂) (lt_min ht₁_pos one_pos))))
  set η := min η₀ (min (α / 2) (c * d₁ / (4 * (C + 1))))
  have hη : 0 < η := lt_min hη₀ (lt_min (half_pos hα)
    (div_pos (mul_pos hc hd₁_pos) (mul_pos (by norm_num) (by linarith))))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hh_half : |h| ≤ α / 2 := (hh.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hδ_lt : |tippingTime (α + h) μ₀ ε A ω x₀ K - t₁| < min (min η₁ η₂) (min t₁ 1) := by
    have h1 := hη₀_b (by simpa [Real.dist_eq] using hh.trans_le (min_le_left _ _))
    simpa [Metric.mem_ball, Real.dist_eq] using h1
  set t_h := tippingTime (α + h) μ₀ ε A ω x₀ K
  have hαh : 0 < α + h := by linarith [(abs_le.mp hh_half).1]
  have ht_h_mem : t_h ∈ Icc (-(t₁ + 1)) (t₁ + 1) := by
    have hb := abs_lt.mp (hδ_lt.trans_le (min_le_right _ _))
    exact ⟨by linarith [min_le_left t₁ 1], by linarith [min_le_right t₁ 1]⟩
  have hsol_th : smoothedSol (α + h) μ₀ ε A ω x₀ t_h = K :=
    smoothedSol_tippingTime hαh.le hε hx₀.le
  have hsol_t₁ : smoothedSol α μ₀ ε A ω x₀ t₁ = K := smoothedSol_tippingTime hα.le hε hx₀.le
  have hlin_h := hC h hh_half t_h ht_h_mem
  have hx_diff : |smoothedSol α μ₀ ε A ω x₀ t_h - K - (t_h - t₁) * d₁| ≤ ε_x * |t_h - t₁| := by
    have hb := hη₁_b (by
      simpa [Real.dist_eq] using hδ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    simpa [hsol_t₁, smul_eq_mul, Real.norm_eq_abs] using hb
  have hv_diff : |smoothedSolAlphaDeriv α μ₀ ε A ω x₀ t_h - v₁| ≤ c * d₁ / 4 := by
    have hb := hη₂_b (by
      simpa [Real.dist_eq] using hδ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    rw [Real.dist_eq] at hb
    exact hb.le
  have hgr_th : |smoothedSol α μ₀ ε A ω x₀ t_h - K| ≤ |h| * E_T := by
    have hgr := dist_smoothedSol_alpha_le hα.le hαh.le μ₀ ε A ω x₀ t_h
    rw [hsol_th, sub_add_cancel_left, abs_neg] at hgr
    have hexp : Real.exp (2 * |t_h|) - 1 ≤ E_T := by
      have hle : |t_h| ≤ t₁ + 1 := abs_le.mpr ht_h_mem
      linarith [Real.exp_le_exp.mpr (by linarith : 2 * |t_h| ≤ 2 * (t₁ + 1))]
    exact hgr.trans (mul_le_mul_of_nonneg_left hexp (abs_nonneg _))
  have hδ_bound : |t_h - t₁| ≤ K₀ * |h| := by
    have h1 : d₁ * |t_h - t₁| ≤ |smoothedSol α μ₀ ε A ω x₀ t_h - K| + ε_x * |t_h - t₁| := by
      have hsub : d₁ * (t_h - t₁) = (smoothedSol α μ₀ ε A ω x₀ t_h - K) -
          (smoothedSol α μ₀ ε A ω x₀ t_h - K - (t_h - t₁) * d₁) := by ring
      have h2 : |d₁ * (t_h - t₁)| ≤ |smoothedSol α μ₀ ε A ω x₀ t_h - K| +
          |smoothedSol α μ₀ ε A ω x₀ t_h - K - (t_h - t₁) * d₁| := hsub ▸ abs_sub _ _
      rw [abs_mul, abs_of_pos hd₁_pos] at h2; linarith
    have hhalf : (d₁ / 2) * |t_h - t₁| ≤ |h| * E_T := by
      have hex : ε_x ≤ d₁ / 2 := min_le_left _ _
      nlinarith [abs_nonneg (t_h - t₁)]
    calc |t_h - t₁| = (d₁ / 2 * |t_h - t₁|) * (2 / d₁) := by field_simp [hd₁_pos.ne']
      _ ≤ (|h| * E_T) * (2 / d₁) := mul_le_mul_of_nonneg_right hhalf (by positivity)
      _ = K₀ * |h| := by simp only [K₀]; ring
  have hC_bound : C * h ^ 2 ≤ (c * d₁ / 4) * |h| := by
    have hh_c : |h| ≤ c * d₁ / (4 * (C + 1)) :=
      (hh.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    calc C * h ^ 2 = (C * |h|) * |h| := by rw [← sq_abs h]; ring
      _ ≤ ((C + 1) * (c * d₁ / (4 * (C + 1)))) * |h| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith) hh_c (abs_nonneg _) (by positivity)) (abs_nonneg _)
      _ = (c * d₁ / 4) * |h| := by field_simp [(by positivity : C + 1 ≠ 0)]
  have hx_bound : |smoothedSol α μ₀ ε A ω x₀ t_h - K - (t_h - t₁) * d₁| ≤ (c * d₁ / 4) * |h| := by
    have hk : K₀ / (K₀ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc _ ≤ ε_x * |t_h - t₁| := hx_diff
      _ ≤ (c * d₁ / (4 * (K₀ + 1))) * (K₀ * |h|) :=
          mul_le_mul (min_le_right _ _) hδ_bound (abs_nonneg _) (by positivity)
      _ = (c * d₁ / 4) * (K₀ / (K₀ + 1)) * |h| := by
          field_simp [(by positivity : K₀ + 1 ≠ 0)]
      _ ≤ (c * d₁ / 4) * 1 * |h| := by gcongr
      _ = (c * d₁ / 4) * |h| := by ring
  have hv_bound : |h * (smoothedSolAlphaDeriv α μ₀ ε A ω x₀ t_h - v₁)| ≤ (c * d₁ / 4) * |h| := by
    rw [abs_mul, mul_comm |h|]; exact mul_le_mul_of_nonneg_right hv_diff (abs_nonneg _)
  have hid : (t_h - t₁) * d₁ + h * v₁ =
      -((smoothedSol (α + h) μ₀ ε A ω x₀ t_h - smoothedSol α μ₀ ε A ω x₀ t_h -
          h * smoothedSolAlphaDeriv α μ₀ ε A ω x₀ t_h) +
        (smoothedSol α μ₀ ε A ω x₀ t_h - K - (t_h - t₁) * d₁) +
        h * (smoothedSolAlphaDeriv α μ₀ ε A ω x₀ t_h - v₁)) := by
    rw [hsol_th]; ring
  have hsum : |(t_h - t₁) * d₁ + h * v₁| ≤ (3 * c * d₁ / 4) * |h| := by
    rw [hid, abs_neg]
    calc _ ≤ |smoothedSol (α + h) μ₀ ε A ω x₀ t_h - smoothedSol α μ₀ ε A ω x₀ t_h -
              h * smoothedSolAlphaDeriv α μ₀ ε A ω x₀ t_h| +
            |smoothedSol α μ₀ ε A ω x₀ t_h - K - (t_h - t₁) * d₁| +
            |h * (smoothedSolAlphaDeriv α μ₀ ε A ω x₀ t_h - v₁)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (c * d₁ / 4) * |h| + (c * d₁ / 4) * |h| + (c * d₁ / 4) * |h| :=
          add_le_add (add_le_add (hlin_h.trans hC_bound) hx_bound) hv_bound
      _ = (3 * c * d₁ / 4) * |h| := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  have hquot : (t_h - t₁) - h * (-v₁ / d₁) = ((t_h - t₁) * d₁ + h * v₁) / d₁ := by
    field_simp [hd₁_pos.ne']; ring
  rw [hquot, abs_div, abs_of_pos hd₁_pos, div_le_iff₀ hd₁_pos]
  calc |(t_h - t₁) * d₁ + h * v₁| ≤ (3 * c * d₁ / 4) * |h| := hsum
    _ ≤ (c * d₁) * |h| :=
        mul_le_mul_of_nonneg_right (by nlinarith [hc, hd₁_pos]) (abs_nonneg h)
    _ = c * |h| * d₁ := by ring

/-- **Lemma 6 (`\label{dec2}`, implicit derivative of `tippingMu`)**. -/
theorem hasDerivAt_tippingMu_alpha {α : ℝ} (hα : 0 < α) {μ₀ ε A ω x₀ K : ℝ}
    (hε : 0 < ε) (hx₀ : x₀ < K)
    (htip : IsTippingAt K (smoothedSol α μ₀ ε A ω x₀) (tippingTime α μ₀ ε A ω x₀ K)) :
    HasDerivAt (fun a ↦ tippingMu a μ₀ ε A ω x₀ K)
      (ε * smoothedSolAlphaDeriv α μ₀ ε A ω x₀ (tippingTime α μ₀ ε A ω x₀ K) /
        deriv (smoothedSol α μ₀ ε A ω x₀) (tippingTime α μ₀ ε A ω x₀ K)) α ∧
    ε * smoothedSolAlphaDeriv α μ₀ ε A ω x₀ (tippingTime α μ₀ ε A ω x₀ K) /
        deriv (smoothedSol α μ₀ ε A ω x₀) (tippingTime α μ₀ ε A ω x₀ K) < 0 := by
  obtain ⟨hd, hpos⟩ := hasDerivAt_tippingTime_alpha hα hε hx₀ htip
  have hfn : (fun a ↦ tippingMu a μ₀ ε A ω x₀ K) =
      fun a ↦ μ₀ - ε * tippingTime a μ₀ ε A ω x₀ K := by ext a; rw [tippingMu_def]
  rw [hfn]
  refine ⟨((hd.const_mul ε).const_sub μ₀).congr_deriv (by ring), ?_⟩
  rw [show ε * smoothedSolAlphaDeriv α μ₀ ε A ω x₀ (tippingTime α μ₀ ε A ω x₀ K) /
      deriv (smoothedSol α μ₀ ε A ω x₀) (tippingTime α μ₀ ε A ω x₀ K) =
    -ε * (-smoothedSolAlphaDeriv α μ₀ ε A ω x₀ (tippingTime α μ₀ ε A ω x₀ K) /
      deriv (smoothedSol α μ₀ ε A ω x₀) (tippingTime α μ₀ ε A ω x₀ K)) by ring]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hε) hpos

/-- Unconditional non-degenerate witness showing the hypotheses of `hasDerivAt_tippingTime_alpha`
and `hasDerivAt_tippingMu_alpha` (`IsTippingAt`) hold at `α = 1, μ₀ = 1, ε = 1 / 10, A = 0,
ω = 0, x₀ = 0, K = 10`. -/
theorem lemma6_tipping_alpha_nonvacuous :
    let α : ℝ := 1
    let μ₀ : ℝ := 1
    let ε : ℝ := 1 / 10
    let K : ℝ := 10
    let t₁ := tippingTime α μ₀ ε 0 0 0 K
    IsTippingAt K (smoothedSol α μ₀ ε 0 0 0) t₁ ∧
      HasDerivAt (fun a ↦ tippingTime a μ₀ ε 0 0 0 K)
        (-smoothedSolAlphaDeriv α μ₀ ε 0 0 0 t₁ /
          deriv (smoothedSol α μ₀ ε 0 0 0) t₁) α ∧
      HasDerivAt (fun a ↦ tippingMu a μ₀ ε 0 0 0 K)
        (ε * smoothedSolAlphaDeriv α μ₀ ε 0 0 0 t₁ /
          deriv (smoothedSol α μ₀ ε 0 0 0) t₁) α ∧
      ε * smoothedSolAlphaDeriv α μ₀ ε 0 0 0 t₁ /
          deriv (smoothedSol α μ₀ ε 0 0 0) t₁ < 0 := by
  intro α μ₀ ε K t₁
  have htip : IsTippingAt K (smoothedSol α μ₀ ε 0 0 0) t₁ :=
    (isTippingAt_tippingTime_unforced (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have ht := hasDerivAt_tippingTime_alpha (by norm_num) (by norm_num) (by norm_num) htip
  have hm := hasDerivAt_tippingMu_alpha (by norm_num) (by norm_num) (by norm_num) htip
  exact ⟨htip, ht.1, hm.1, hm.2⟩

/-- **Smoothed cyclic fold monotonicity (`final1D.tex:1087`)**: for `0 ≤ α₁ ≤ α₂`, `A > 0`, and
`ω ≠ 0`, `smoothedCyclicFoldMu α₂ A ω ≤ smoothedCyclicFoldMu α₁ A ω`. -/
theorem smoothedCyclicFoldMu_anti {α₁ α₂ A ω : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂)
    (hA : 0 < A) (hω : ω ≠ 0) :
    smoothedCyclicFoldMu α₂ A ω ≤ smoothedCyclicFoldMu α₁ A ω := by
  have hα₂ : 0 ≤ α₂ := hα₁.trans hα
  let S : ℝ → Set ℝ := fun α ↦ {μ : ℝ | ∃ x : ℝ → ℝ,
    ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
      (smoothedVF α (fun _ ↦ μ) (oscForcing A ω)) x}
  rw [smoothedCyclicFoldMu_def, smoothedCyclicFoldMu_def]
  change sInf (S α₂) ≤ sInf (S α₁)
  set T₀ : ℝ := 2 * Real.pi / |ω|
  have hT₀ : 0 < T₀ := div_pos (by positivity) (abs_pos.mpr hω)
  have hper_equiv : ∀ (x : ℝ → ℝ),
      Function.Periodic x (2 * Real.pi / ω) ↔ Function.Periodic x T₀ := fun x ↦ by
    rcases lt_or_gt_of_ne hω with hω_neg | hω_pos
    · rw [show T₀ = -(2 * Real.pi / ω) by simp only [T₀, abs_of_neg hω_neg, div_neg]]
      exact ⟨fun h t ↦ by
          rw [← sub_eq_add_neg]
          simpa [sub_add_cancel] using (h (t - 2 * Real.pi / ω)).symm,
        fun h t ↦ by simpa [add_sub_cancel_right] using (h (t + 2 * Real.pi / ω)).symm⟩
    · simp only [T₀, abs_of_pos hω_pos]
  have hvf_per : ∀ (α μ t y : ℝ),
      smoothedVF α (fun _ ↦ μ) (oscForcing A ω) (t + T₀) y =
        smoothedVF α (fun _ ↦ μ) (oscForcing A ω) t y := fun α μ t y ↦ by
    have hp := (hper_equiv (oscForcing A ω)).mp (periodic_oscForcing A hω) t
    simp only [smoothedVF_apply, hp]
  have hcont_vf : ∀ (α μ : ℝ),
      Continuous (uncurry (smoothedVF α (fun _ ↦ μ) (oscForcing A ω))) := fun α μ ↦
    continuous_uncurry_smoothedVF α continuous_const (continuous_oscForcing' A ω)
  have hlip_vf : ∀ (α μ t x y : ℝ),
      ‖smoothedVF α (fun _ ↦ μ) (oscForcing A ω) t x -
          smoothedVF α (fun _ ↦ μ) (oscForcing A ω) t y‖ ≤
        2 * ‖x - y‖ := fun α μ t x y ↦ norm_smoothedVF_sub_le α _ _ t x y
  have hexists_per : ∀ (α : ℝ), 0 ≤ α → ∀ (μ : ℝ) (x_hi x_hi' : ℝ → ℝ),
      Continuous x_hi → Function.Periodic x_hi T₀ →
      (∀ t : ℝ, HasDerivAt x_hi (x_hi' t) t) →
      (∀ t : ℝ, smoothedVF α (fun _ ↦ μ) (oscForcing A ω) t (x_hi t) ≤ x_hi' t) →
      μ ∈ S α := by
    intro α _ μ x_hi x_hi' hcont_hi hper_hi hderiv_hi hsup
    let F := smoothedVF α (fun _ ↦ μ) (oscForcing A ω)
    let M : ℝ := min (x_hi 0 - 1) (-(|μ| + A + 2 * α + 1) / 2)
    have hM_le0 : M ≤ 0 := (min_le_right _ _).trans (by linarith [abs_nonneg μ])
    have hM_hi : M ≤ x_hi 0 := (min_le_left _ _).trans (by linarith)
    have hsub : ∀ t : ℝ, 0 ≤ F t M := fun t ↦ by
      have hrt : -M ≤ Real.sqrt (α ^ 2 + M ^ 2) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ -M)]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg α])
      have hM_bound : 2 * M ≤ -(|μ| + A + 2 * α + 1) := by
        linarith [min_le_right (x_hi 0 - 1) (-(|μ| + A + 2 * α + 1) / 2)]
      have hcos : -A ≤ oscForcing A ω t := by
        have := abs_oscForcing_le A ω t; rw [abs_of_pos hA] at this; linarith [(abs_le.mp this).1]
      simp only [F, smoothedVF_apply, smoothedNonlin_apply]
      linarith [le_abs_self μ]
    let φ : ℝ → ℝ → ℝ := fun x₀ t ↦ ODE.nonautFlowGlobal F 0 x₀ t
    have hbox : ∀ x₀ ∈ Icc M (x_hi 0), φ x₀ T₀ ∈ Icc M (x_hi 0) := fun x₀ hx₀ ↦ by
      have hφ_c : ContinuousOn (φ x₀) (Icc 0 T₀) :=
        (continuous_iff_continuousAt.mpr fun t ↦
          (ODE.hasDerivAt_nonautFlowGlobal (hcont_vf α μ)
            (hlip_vf α μ) 0 x₀ t).continuousAt).continuousOn
      have hφ_d : ∀ t ∈ Ioo 0 T₀, HasDerivAt (φ x₀) (F t (φ x₀ t)) t := fun t _ ↦
        ODE.hasDerivAt_nonautFlowGlobal (hcont_vf α μ) (hlip_vf α μ) 0 x₀ t
      have hF_lip : ∀ t ∈ Ioo 0 T₀, ∀ y₁ y₂, y₂ ≤ y₁ → F t y₁ - F t y₂ ≤ 2 * (y₁ - y₂) :=
        fun t _ y₁ y₂ hy ↦ by
          have h := abs_smoothedNonlin_sub_le α y₁ y₂
          rw [abs_of_nonneg (sub_nonneg.mpr hy)] at h
          simp only [F, smoothedVF_apply]; linarith [(le_abs_self _).trans h]
      have hlo := ODE.ode_comparison_le_of_le (a := 0) (b := T₀) (K := 2) (F := F) (by norm_num)
        continuousOn_const hφ_c (fun t _ ↦ hasDerivAt_const t M) hφ_d hF_lip
        (fun t _ ↦ hsub t) (fun _ _ ↦ le_rfl) (by simpa [φ] using hx₀.1) T₀ ⟨hT₀.le, le_rfl⟩
      have hhi := ODE.ode_comparison_le_of_le (a := 0) (b := T₀) (K := 2) (F := F) (by norm_num)
        hφ_c hcont_hi.continuousOn hφ_d (fun t _ ↦ hderiv_hi t) hF_lip
        (fun _ _ ↦ le_rfl) (fun t _ ↦ hsup t) (by simpa [φ] using hx₀.2) T₀ ⟨hT₀.le, le_rfl⟩
      rw [hper_hi.eq] at hhi
      exact ⟨hlo, hhi⟩
    have hcont_ret : ContinuousOn (fun x₀ ↦ φ x₀ T₀ - x₀) (Icc M (x_hi 0)) := by
      refine Continuous.continuousOn ?_
      have hlip_ret : LipschitzWith (Real.exp (2 * T₀)).toNNReal (fun x₀ ↦ φ x₀ T₀) := by
        refine LipschitzWith.of_dist_le_mul fun x₀ y₀ ↦ ?_
        have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := fun s ↦ φ x₀ s - φ y₀ s)
          (f' := fun s ↦ F s (φ x₀ s) - F s (φ y₀ s)) (a := 0) (b := T₀) (t₀ := 0)
          (δ := dist x₀ y₀) (K := 2) (ε := 0) ⟨le_rfl, hT₀.le⟩
          ((continuous_iff_continuousAt.mpr fun t ↦
            (ODE.hasDerivAt_nonautFlowGlobal (hcont_vf α μ) (hlip_vf α μ) 0 x₀ t).continuousAt).sub
            (continuous_iff_continuousAt.mpr fun t ↦
              (ODE.hasDerivAt_nonautFlowGlobal (hcont_vf α μ)
                (hlip_vf α μ) 0 y₀ t).continuousAt)).continuousOn
          (fun s _ ↦ (ODE.hasDerivAt_nonautFlowGlobal (hcont_vf α μ) (hlip_vf α μ) 0 x₀ s).sub
            (ODE.hasDerivAt_nonautFlowGlobal (hcont_vf α μ) (hlip_vf α μ) 0 y₀ s))
          (by simp [φ, Real.dist_eq])
          (fun s _ ↦ by
            dsimp only [F]; simpa [Real.norm_eq_abs] using hlip_vf α μ s (φ x₀ s) (φ y₀ s))
          T₀ ⟨hT₀.le, le_rfl⟩
        rw [gronwallBound_ε0, sub_zero, Real.norm_eq_abs, ← Real.dist_eq, abs_of_pos hT₀,
          mul_comm] at hgr
        rwa [Real.coe_toNNReal _ (Real.exp_pos _).le]
      exact hlip_ret.continuous.sub continuous_id
    have hM_val : 0 ≤ φ M T₀ - M := by linarith [(hbox M ⟨le_rfl, hM_hi⟩).1]
    have hhi_val : φ (x_hi 0) T₀ - x_hi 0 ≤ 0 := by linarith [(hbox (x_hi 0) ⟨hM_hi, le_rfl⟩).2]
    obtain ⟨x₀, _, hx₀_fix⟩ := intermediate_value_Icc' hM_hi hcont_ret ⟨hhi_val, hM_val⟩
    obtain ⟨y, hy_per, hy_sol⟩ := ODE.exists_isNonautPeriodicODESol_of_eq_endpoint (K := Set.univ)
      hT₀ (fun t _ ↦ hvf_per α μ t _) (fun _ _ ↦ Set.mem_univ _)
      (fun t _ ↦
        (ODE.hasDerivAt_nonautFlowGlobal (hcont_vf α μ) (hlip_vf α μ) 0 x₀ t).hasDerivWithinAt)
      (by rw [zero_add, ODE.nonautFlowGlobal_init]; exact sub_eq_zero.mp hx₀_fix)
    refine ⟨y, ?_⟩
    rw [ODE.isNonautPeriodicODESol_iff] at hy_per ⊢
    exact ⟨(hper_equiv y).mpr hy_per.1, hy_per.2⟩
  have hSub : S α₁ ⊆ S α₂ := by
    intro μ ⟨x₁, hx₁⟩
    rw [ODE.isNonautPeriodicODESol_iff] at hx₁
    exact hexists_per α₂ hα₂ μ x₁ (fun t ↦ smoothedVF α₁ (fun _ ↦ μ) (oscForcing A ω) t (x₁ t))
      (continuous_iff_continuousAt.mpr fun t ↦ (hx₁.2 t).continuousAt)
      ((hper_equiv x₁).mp hx₁.1) hx₁.2 fun t ↦ by
        simp only [smoothedVF_apply]; linarith [smoothedNonlin_le_of_le hα₁ hα (x₁ t)]
  have hNe : (S α₁).Nonempty := ⟨A + 1, hexists_per α₁ hα₁ (A + 1) (fun _ ↦ 0) (fun _ ↦ 0)
    continuous_const (fun _ ↦ rfl) (fun t ↦ hasDerivAt_const t (0 : ℝ)) fun t ↦ by
      simp only [smoothedVF_apply, smoothedNonlin_zero_right hα₁]
      have hcos := abs_oscForcing_le A ω t; rw [abs_of_pos hA] at hcos
      linarith [(abs_le.mp hcos).2]⟩
  have hBdd : BddBelow (S α₂) := ⟨-A, fun μ ⟨y, hy⟩ ↦ by
    rw [ODE.isNonautPeriodicODESol_iff] at hy
    have hper := (hper_equiv y).mp hy.1
    obtain ⟨t_min, _, ht_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hT₀.le⟩
      (continuous_iff_continuousAt.mpr fun t ↦ (hy.2 t).continuousAt).continuousOn
    have hmin_univ : IsLocalMin y t_min := Filter.Eventually.of_forall fun t ↦ by
      obtain ⟨k, hk⟩ : ∃ k : ℤ, t - k • T₀ ∈ Icc 0 T₀ := by
        have hfl := Int.floor_le (t / T₀); have hlt := Int.lt_floor_add_one (t / T₀)
        rw [le_div_iff₀ hT₀] at hfl; rw [div_lt_iff₀ hT₀] at hlt
        refine ⟨⌊t / T₀⌋, ?_⟩; simp only [zsmul_eq_mul]; exact ⟨by linarith, by linarith⟩
      have hy_per_k : y (t - k • T₀) = y t := by
        simpa [sub_eq_add_neg] using hper.zsmul (-k) t
      rw [← hy_per_k]
      exact ht_min hk
    have hd0 := hmin_univ.deriv_eq_zero
    rw [(hy.2 t_min).deriv, smoothedVF_apply] at hd0
    have hcos := abs_oscForcing_le A ω t_min; rw [abs_of_pos hA] at hcos
    linarith [smoothedNonlin_nonneg hα₂ (y t_min), (abs_le.mp hcos).1]⟩
  exact csInf_le_csInf hBdd hNe hSub


end Papers.arxiv_2305_09902
