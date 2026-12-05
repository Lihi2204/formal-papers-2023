module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodoros Katsaounis, Ioanna Mousikou,
   Athanasios E. Tzavaras, "Self-similar axisymmetric flows with swirl", arXiv:2301.11090,
   https://arxiv.org/abs/2301.11090. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11090.WeakEulerJump

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# ODE Uniqueness for Self-Similar Euler Flows and $W^{1,1}_{\mathrm{loc}}$ Non-Vacuity

Derives the explicit self-similar Euler profiles `\eqref{sol-eul}`, `\eqref{sol-con}`,
`\eqref{disc-sol}`, and `\eqref{th-con}` directly from the inviscid ODE system
`\eqref{theta-eq}`–`\eqref{p-eq}` via integrating factors, and proves that the continuous
self-similar Euler solution family genuinely inhabits `IsWeakSelfSimilarEulerOn` (while failing
global $L^1$ integrability on $(\xi_0, \infty)$).

## Main declarations

* `tendsto_eulerPhi_atTop`, `tendsto_deriv_eulerPhi_atTop`: asymptotic limits
  $\phi(\xi) \to \frac{1}{2}$ and $\phi'(\xi) \to 0$ as $\xi \to \infty$.
* `selfSimilarEulerODE_general_form`: general solution on any nonempty open convex interval $I$
  where $\theta \neq 0$, yielding constant swirl $V \equiv V_c$ and
  $\frac{\theta(\xi)^2}{2} = \alpha + \delta \xi^2 + \gamma \phi(\xi)$.
* `selfSimilarEulerODE_Ioi_of_bc`, `selfSimilarEulerODE_Ioo_of_bc`: boundary-value uniqueness on
  half-lines $(a, \infty)$ (with $\theta(a+) = 0, \theta'(\infty) = 0$) and bounded intervals
  $(a, b)$ (with $\theta(a+) = \theta(b-) = 0$).
* `isWeakSelfSimilarEulerOn_eulerPhi_shift`, `tendsto_deriv_sqrt_eulerPhi_shift_atTop`,
  `not_integrableOn_sqrt_eulerPhi_shift`: $W^{1,1}_{\mathrm{loc}}((\xi_0, \infty))$ weak-solution
  membership, asymptotic derivative decay, and failure of global $L^1$ integrability for the
  shifted profile $\theta(\xi) = \sqrt{2 k_0 (\phi(\xi) - \phi(\xi_0))}$.

## Source correspondence

* `KMT-HYP2022.tex` (`arXiv:2301.11090v1`), Section 3.1
  (`\eqref{sol-eul}`), Section 3.2.2 (`\eqref{disc-sol}`), Section 4.1 (`\eqref{sol-con}`), and
  Section 4.2 (`\eqref{th-con}`).

## Formalization Notes

See `README.md#formalization-notes` regarding $W^{1,1}_{\mathrm{loc}}((\xi_0, \infty))$ vs
global $W^{1,1}((\xi_0, \infty))$ integrability of continuous self-similar Euler solutions.
-/

public section
noncomputable section
namespace Papers.arxiv_2301_11090

open MeasureTheory Set Filter Topology TauCeti.PDE

/-! ### 1. Asymptotic limits of $\phi(\xi)$ and $\phi'(\xi)$ as $\xi \to \infty$ -/

/-- As $\xi \to \infty$, $\phi(\xi) = \xi \sqrt{1+\xi^2} - \xi^2 \to \frac{1}{2}$. -/
theorem tendsto_eulerPhi_atTop : Tendsto eulerPhi atTop (𝓝 (1 / 2)) := by
  have hinv_sq : Tendsto (fun ξ : ℝ ↦ ξ⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have hden : Tendsto (fun ξ : ℝ ↦ Real.sqrt (ξ⁻¹ ^ 2 + 1) + 1) atTop (𝓝 2) := by
    have h1 : Tendsto (fun ξ : ℝ ↦ Real.sqrt (ξ⁻¹ ^ 2 + 1)) atTop (𝓝 1) := by
      simpa using (hinv_sq.add_const (1 : ℝ)).sqrt
    simpa [one_add_one_eq_two] using h1.add_const (1 : ℝ)
  have hlim : Tendsto (fun ξ : ℝ ↦ (1 : ℝ) / (Real.sqrt (ξ⁻¹ ^ 2 + 1) + 1)) atTop (𝓝 (1 / 2)) :=
    tendsto_const_nhds.div hden (by norm_num)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
  rw [eulerPhi_eq_div]
  have hsqrt : Real.sqrt (1 + ξ ^ 2) = ξ * Real.sqrt (ξ⁻¹ ^ 2 + 1) := by
    have h1 : 1 + ξ ^ 2 = ξ ^ 2 * (ξ⁻¹ ^ 2 + 1) := by field_simp [hξ.ne']
    rw [h1, Real.sqrt_mul (sq_nonneg ξ), Real.sqrt_sq hξ.le]
  rw [hsqrt]
  have hpos : Real.sqrt (ξ⁻¹ ^ 2 + 1) + 1 ≠ 0 := by positivity
  have hfac : ξ * Real.sqrt (ξ⁻¹ ^ 2 + 1) + ξ = ξ * (Real.sqrt (ξ⁻¹ ^ 2 + 1) + 1) := by ring
  rw [hfac, div_eq_div_iff hpos (mul_ne_zero hξ.ne' hpos)]
  ring

/-- As $\xi \to \infty$, $\phi'(\xi) \to 0$. -/
theorem tendsto_deriv_eulerPhi_atTop : Tendsto (deriv eulerPhi) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero (𝕜 := ℝ))
  · exact Eventually.of_forall fun ξ ↦ (deriv_eulerPhi_pos ξ).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
    rw [deriv_eulerPhi_eq_sq_div, ← one_sub_two_mul_eulerPhi]
    have hnum_le : 1 - 2 * eulerPhi ξ ≤ 1 := by linarith [eulerPhi_pos hξ]
    have hden_ge : ξ ≤ Real.sqrt (1 + ξ ^ 2) := by
      have h := (abs_lt.1 (abs_lt_sqrt_one_add_sq ξ)).2
      linarith
    calc (1 - 2 * eulerPhi ξ) / Real.sqrt (1 + ξ ^ 2)
        ≤ 1 / Real.sqrt (1 + ξ ^ 2) :=
          div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg _)
      _ ≤ 1 / ξ := one_div_le_one_div_of_le hξ hden_ge
      _ = ξ⁻¹ := one_div ξ

/-! ### 2. Integrating-factor ODE uniqueness on open convex intervals -/

/-- **General solution of the self-similar Euler ODE system `\eqref{theta-eq}`–`\eqref{p-eq}`**:
On any nonempty open convex set $I \subseteq \mathbb{R}$ where $\theta$ does not vanish, every
differentiable solution $(\theta, V, P)$ with differentiable momentum flux has constant swirl
$V \equiv V_c$ and stream profile
$$\frac{\theta(\xi)^2}{2} = \alpha + \delta \xi^2 + \gamma \phi(\xi).$$ -/
theorem selfSimilarEulerODE_general_form {I : Set ℝ} {θ V P : ℝ → ℝ}
    (hIopen : IsOpen I) (hIconv : Convex ℝ I) (hIne : I.Nonempty)
    (hθ : DifferentiableOn ℝ θ I) (hV : DifferentiableOn ℝ V I)
    (hP : DifferentiableOn ℝ P I)
    (hM : DifferentiableOn ℝ (selfSimilarMomentumFlux θ P) I)
    (hθ_ne : ∀ ξ ∈ I, θ ξ ≠ 0)
    (hode : ∀ ξ ∈ I, IsSelfSimilarEulerODEAt θ V P ξ) :
    ∃ Vc α δ γ : ℝ,
      (∀ ξ ∈ I, V ξ = Vc) ∧
      (∀ ξ ∈ I, (θ ξ) ^ 2 / 2 = α + δ * ξ ^ 2 + γ * eulerPhi ξ) := by
  obtain ⟨ξ₀, hξ₀⟩ := hIne
  -- Step 1: `V` is constant on `I`
  have hV_const : ∀ ξ ∈ I, V ξ = V ξ₀ := fun ξ hξ ↦
    hIopen.is_const_of_deriv_eq_zero hIconv.isPreconnected hV
      (fun s hs ↦ deriv_swirl_eq_zero_of_stream_ne_zero (hode s hs) (hθ_ne s hs)) hξ hξ₀
  let Vc := V ξ₀
  -- Step 2: `selfSimilarMomentumFlux θ P` is constant on `I`
  have hM_const : ∀ ξ ∈ I, selfSimilarMomentumFlux θ P ξ = selfSimilarMomentumFlux θ P ξ₀ :=
    fun ξ hξ ↦ hIopen.is_const_of_deriv_eq_zero hIconv.isPreconnected hM
      (fun s hs ↦ ((isSelfSimilarEulerODEAt_iff θ V P s).1 (hode s hs)).2.2) hξ hξ₀
  let C₁ := selfSimilarMomentumFlux θ P ξ₀
  -- Step 3: `selfSimilarEnergyBracket θ P ξ + Vc^2/2 * ξ^2` is constant on `I`
  have hE_diff : DifferentiableOn ℝ (selfSimilarEnergyBracket θ P) I := by
    have heq : selfSimilarEnergyBracket θ P = fun s ↦ (θ s) ^ 2 / 2 + (1 + s ^ 2) * P s := by
      ext s; exact selfSimilarEnergyBracket_apply θ P s
    rw [heq]
    exact ((hθ.pow 2).div_const 2).add
      (((differentiableOn_const 1).add (differentiableOn_id.pow 2)).mul hP)
  have hE2_diff : DifferentiableOn ℝ
      (fun s ↦ selfSimilarEnergyBracket θ P s + Vc ^ 2 / 2 * s ^ 2) I :=
    hE_diff.add ((differentiableOn_id.pow 2).const_mul (Vc ^ 2 / 2))
  have hE2_deriv : ∀ s ∈ I,
      deriv (fun r ↦ selfSimilarEnergyBracket θ P r + Vc ^ 2 / 2 * r ^ 2) s = 0 := by
    intro s hs
    have h1 : HasDerivAt (selfSimilarEnergyBracket θ P) (-s * (V s) ^ 2) s := by
      have hd := (hE_diff.differentiableAt (hIopen.mem_nhds hs)).hasDerivAt
      rwa [((isSelfSimilarEulerODEAt_iff θ V P s).1 (hode s hs)).1] at hd
    have h2 : HasDerivAt (fun r : ℝ ↦ Vc ^ 2 / 2 * r ^ 2) (Vc ^ 2 / 2 * (2 * s ^ (2 - 1) * 1)) s :=
      ((hasDerivAt_id s).pow 2).const_mul (Vc ^ 2 / 2)
    rw [(h1.fun_add h2).deriv, hV_const s hs]
    ring
  have hE2_const : ∀ ξ ∈ I,
      selfSimilarEnergyBracket θ P ξ + Vc ^ 2 / 2 * ξ ^ 2 =
        selfSimilarEnergyBracket θ P ξ₀ + Vc ^ 2 / 2 * ξ₀ ^ 2 :=
    fun ξ hξ ↦ hIopen.is_const_of_deriv_eq_zero hIconv.isPreconnected hE2_diff hE2_deriv hξ hξ₀
  let C₂ := selfSimilarEnergyBracket θ P ξ₀ + Vc ^ 2 / 2 * ξ₀ ^ 2
  -- Step 4 & 5: Linear ODE for `y = θ^2 / 2` and homogeneous reduction `w`
  let y : ℝ → ℝ := fun s ↦ (θ s) ^ 2 / 2
  let A : ℝ := C₂ - C₁
  let B : ℝ := C₁ + Vc ^ 2 / 2
  let w : ℝ → ℝ := fun s ↦ y s + A + (2 * A + B) * s ^ 2
  have hy_diff : DifferentiableOn ℝ y I := (hθ.pow 2).div_const 2
  have hw_diff : DifferentiableOn ℝ w I :=
    (hy_diff.add (differentiableOn_const A)).add ((differentiableOn_id.pow 2).const_mul (2 * A + B))
  have hw_ode : ∀ s ∈ I, s * (1 + s ^ 2) * deriv w s - (1 + 2 * s ^ 2) * w s = 0 := by
    intro s hs
    have hM_s : 2 * y s - s * deriv y s + P s = C₁ := by
      have h := hM_const s hs
      rw [selfSimilarMomentumFlux_apply] at h
      dsimp [y, C₁]
      linarith
    have hE_s : y s + (1 + s ^ 2) * P s + Vc ^ 2 / 2 * s ^ 2 = C₂ := by
      have h := hE2_const s hs
      rw [selfSimilarEnergyBracket_apply] at h
      exact h
    have hP_s : P s = C₁ - 2 * y s + s * deriv y s := by linarith
    have hy_ode : s * (1 + s ^ 2) * deriv y s - (1 + 2 * s ^ 2) * y s = A - B * s ^ 2 := by
      rw [hP_s] at hE_s
      dsimp [A, B]
      linarith
    have hw_d : deriv w s = deriv y s + 2 * (2 * A + B) * s := by
      have h1 : HasDerivAt (fun r ↦ y r + A) (deriv y s) s := by
        simpa using (hy_diff.differentiableAt (hIopen.mem_nhds hs)).hasDerivAt.add_const A
      have h2 : HasDerivAt (fun r : ℝ ↦ (2 * A + B) * r ^ 2)
          ((2 * A + B) * (2 * s ^ (2 - 1) * 1)) s :=
        ((hasDerivAt_id s).pow 2).const_mul (2 * A + B)
      have hw_hd : HasDerivAt w (deriv y s + 2 * (2 * A + B) * s) s :=
        (h1.fun_add h2).congr_deriv (by ring)
      exact hw_hd.deriv
    rw [hw_d]
    dsimp [w]
    linear_combination hy_ode
  -- Step 6: Integrating factor `g s = s * √(1 + s^2)` on `I ∩ Ioi 0` and `I ∩ Iio 0`
  let g : ℝ → ℝ := fun s ↦ s * Real.sqrt (1 + s ^ 2)
  have hg_hasDeriv : ∀ s : ℝ,
      HasDerivAt g ((1 + 2 * s ^ 2) / Real.sqrt (1 + s ^ 2)) s := by
    intro s
    have hpos : (0 : ℝ) < 1 + s ^ 2 := by positivity
    have hsqrt : Real.sqrt (1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    refine ((hasDerivAt_id s).mul (hasDerivAt_sqrt_one_add_sq s)).congr_deriv ?_
    have hsq : (Real.sqrt (1 + s ^ 2)) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt hpos.le
    calc 1 * Real.sqrt (1 + s ^ 2) + s * (s / Real.sqrt (1 + s ^ 2))
        = ((Real.sqrt (1 + s ^ 2)) ^ 2 + s ^ 2) / Real.sqrt (1 + s ^ 2) := by field_simp [hsqrt]
      _ = (1 + 2 * s ^ 2) / Real.sqrt (1 + s ^ 2) := by rw [hsq]; ring
  have hquot_deriv : ∀ s ∈ I, s ≠ 0 → deriv (fun r ↦ w r / g r) s = 0 := by
    intro s hs hs0
    have hpos : (0 : ℝ) < 1 + s ^ 2 := by positivity
    have hsqrt : Real.sqrt (1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hg0 : g s ≠ 0 := mul_ne_zero hs0 hsqrt
    have hdw := (hw_diff.differentiableAt (hIopen.mem_nhds hs)).hasDerivAt
    rw [(hdw.fun_div (hg_hasDeriv s) hg0).deriv]
    have hnum : deriv w s * g s - w s * ((1 + 2 * s ^ 2) / Real.sqrt (1 + s ^ 2)) = 0 := by
      have hode_s := hw_ode s hs
      have hsq : (Real.sqrt (1 + s ^ 2)) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt hpos.le
      dsimp [g]
      have h1 : deriv w s * (s * Real.sqrt (1 + s ^ 2)) -
          w s * ((1 + 2 * s ^ 2) / Real.sqrt (1 + s ^ 2)) =
          (s * (Real.sqrt (1 + s ^ 2)) ^ 2 * deriv w s - (1 + 2 * s ^ 2) * w s) /
            Real.sqrt (1 + s ^ 2) := by
        field_simp [hsqrt]
      rw [h1, hsq, hode_s, zero_div]
    rw [hnum, zero_div]
  have hquot_const_on : ∀ (J : Set ℝ), IsOpen J → Convex ℝ J → J ⊆ I → (∀ s ∈ J, s ≠ 0) →
      ∀ x₁ ∈ J, ∀ x₂ ∈ J, w x₁ / g x₁ = w x₂ / g x₂ := by
    intro J hJopen hJconv hJI hJ0 x₁ hx₁ x₂ hx₂
    have hJdiff : DifferentiableOn ℝ (fun r ↦ w r / g r) J := fun s hs ↦
      ((hw_diff.differentiableAt (hIopen.mem_nhds (hJI hs))).div
        (hg_hasDeriv s).differentiableAt
        (mul_ne_zero (hJ0 s hs) (Real.sqrt_pos.2 (by positivity)).ne')).differentiableWithinAt
    exact hJopen.is_const_of_deriv_eq_zero hJconv.isPreconnected hJdiff
      (fun s hs ↦ hquot_deriv s (hJI hs) (hJ0 s hs)) hx₁ hx₂
  -- Step 7: Obtain a single constant `γ` across all of `I`
  have hex_gamma : ∃ γ : ℝ, ∀ s ∈ I, w s = γ * g s := by
    by_cases h0 : (0 : ℝ) ∈ I
    · have h0_nhds : I ∈ 𝓝 (0 : ℝ) := hIopen.mem_nhds h0
      have hw0 : w 0 = 0 := by linarith [hw_ode 0 h0]
      obtain ⟨xp, hxp⟩ := Filter.nonempty_of_mem
        (inter_mem (nhdsWithin_le_nhds h0_nhds) (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))
      obtain ⟨xn, hxn⟩ := Filter.nonempty_of_mem
        (inter_mem (nhdsWithin_le_nhds h0_nhds) (self_mem_nhdsWithin (s := Iio (0 : ℝ))))
      let γp := w xp / g xp
      let γn := w xn / g xn
      have hpos_eq : ∀ s ∈ I ∩ Ioi (0 : ℝ), w s = γp * g s := fun s hs ↦ by
        have hq := hquot_const_on (I ∩ Ioi (0 : ℝ)) (hIopen.inter isOpen_Ioi)
          (hIconv.inter (convex_Ioi (0 : ℝ))) inter_subset_left (fun r hr ↦ hr.2.ne') s hs xp hxp
        have hg0 : g s ≠ 0 := mul_ne_zero hs.2.ne' (Real.sqrt_pos.2 (by positivity)).ne'
        exact (div_eq_iff hg0).1 hq
      have hneg_eq : ∀ s ∈ I ∩ Iio (0 : ℝ), w s = γn * g s := fun s hs ↦ by
        have hq := hquot_const_on (I ∩ Iio (0 : ℝ)) (hIopen.inter isOpen_Iio)
          (hIconv.inter (convex_Iio (0 : ℝ))) inter_subset_left (fun r hr ↦ hr.2.ne) s hs xn hxn
        have hg0 : g s ≠ 0 := mul_ne_zero hs.2.ne (Real.sqrt_pos.2 (by positivity)).ne'
        exact (div_eq_iff hg0).1 hq
      have hslope : Tendsto (fun s : ℝ ↦ w s / s) (𝓝[≠] 0) (𝓝 (deriv w 0)) := by
        refine (hw_diff.differentiableAt h0_nhds).hasDerivAt.tendsto_slope.congr fun s ↦ ?_
        simp [slope_def_field, hw0]
      have hγ_of_eq : ∀ (γ₀ : ℝ) (S : Set ℝ) [NeBot (𝓝[S] (0 : ℝ))],
          (∀ s ∈ S, s ≠ 0) → (∀ s ∈ I ∩ S, w s = γ₀ * g s) → γ₀ = deriv w 0 := by
        intro γ₀ S _ hS0 hEq
        have h1 : Tendsto (fun s : ℝ ↦ w s / s) (𝓝[S] 0) (𝓝 (deriv w 0)) :=
          hslope.mono_left (nhdsWithin_mono 0 hS0)
        have h2 : Tendsto (fun s : ℝ ↦ γ₀ * Real.sqrt (1 + s ^ 2)) (𝓝[S] 0) (𝓝 γ₀) := by
          have hc : Continuous (fun s : ℝ ↦ γ₀ * Real.sqrt (1 + s ^ 2)) :=
            continuous_const.mul (continuous_const.add (continuous_pow 2)).sqrt
          have hlim : Tendsto (fun s : ℝ ↦ γ₀ * Real.sqrt (1 + s ^ 2)) (𝓝 0) (𝓝 γ₀) := by
            simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
          exact hlim.mono_left nhdsWithin_le_nhds
        have hev : (fun s : ℝ ↦ w s / s) =ᶠ[𝓝[S] 0] (fun s ↦ γ₀ * Real.sqrt (1 + s ^ 2)) := by
          rw [EventuallyEq, eventually_nhdsWithin_iff]
          filter_upwards [h0_nhds] with s hsI hsS
          rw [hEq s ⟨hsI, hsS⟩]; dsimp [g]; field_simp [hS0 s hsS]
        exact tendsto_nhds_unique (h2.congr' hev.symm) h1
      have hγp_eq : γp = deriv w 0 :=
        hγ_of_eq γp (Ioi 0) (fun _ h ↦ ne_of_gt h) hpos_eq
      have hγn_eq : γn = deriv w 0 :=
        hγ_of_eq γn (Iio 0) (fun _ h ↦ ne_of_lt h) hneg_eq
      refine ⟨deriv w 0, fun s hs ↦ ?_⟩
      rcases lt_trichotomy s 0 with hlt | rfl | hgt
      · rw [← hγn_eq]; exact hneg_eq s ⟨hs, hlt⟩
      · simp [hw0, g]
      · rw [← hγp_eq]; exact hpos_eq s ⟨hs, hgt⟩
    · refine ⟨w ξ₀ / g ξ₀, fun s hs ↦ ?_⟩
      have hI0 : ∀ r ∈ I, r ≠ 0 := fun r hr h ↦ h0 (h ▸ hr)
      have hq := hquot_const_on I hIopen hIconv Subset.rfl hI0 s hs ξ₀ hξ₀
      have hg0 : g s ≠ 0 := mul_ne_zero (hI0 s hs) (Real.sqrt_pos.2 (by positivity)).ne'
      exact (div_eq_iff hg0).1 hq
  -- Step 8: Rewrite `w s = γ * (eulerPhi s + s^2)` in terms of `y s = (θ s)^2 / 2`
  rcases hex_gamma with ⟨γ, hγ⟩
  refine ⟨Vc, -A, γ - (2 * A + B), γ, hV_const, fun s hs ↦ ?_⟩
  have hw_s := hγ s hs
  have hg_phi : g s = eulerPhi s + s ^ 2 := by
    dsimp [g]; rw [eulerPhi_apply]; ring
  rw [hg_phi] at hw_s
  dsimp [w, y] at hw_s
  linarith

/-- **Half-line boundary-value uniqueness (`\eqref{sol-eul}`, `\eqref{sol-con}`, right branch of
`\eqref{disc-sol}` and `\eqref{th-con}`)**:
On $(a, \infty)$, if $\theta \neq 0$, the Euler ODE system `\eqref{theta-eq}`–`\eqref{p-eq}` holds,
$\theta(a+) = 0$, and $\theta'(\xi) \to 0$ as $\xi \to \infty$, then $V \equiv V_c$ and
$\frac{\theta(\xi)^2}{2} = k (\phi(\xi) - \phi(a))$ for some $k > 0$. -/
theorem selfSimilarEulerODE_Ioi_of_bc {a : ℝ} {θ V P : ℝ → ℝ}
    (hθ : DifferentiableOn ℝ θ (Ioi a)) (hV : DifferentiableOn ℝ V (Ioi a))
    (hP : DifferentiableOn ℝ P (Ioi a))
    (hM : DifferentiableOn ℝ (selfSimilarMomentumFlux θ P) (Ioi a))
    (hθ_ne : ∀ ξ ∈ Ioi a, θ ξ ≠ 0)
    (hode : ∀ ξ ∈ Ioi a, IsSelfSimilarEulerODEAt θ V P ξ)
    (hθa : Tendsto θ (𝓝[>] a) (𝓝 0))
    (hθinf : Tendsto (deriv θ) atTop (𝓝 0)) :
    ∃ Vc k : ℝ, 0 < k ∧ (∀ ξ ∈ Ioi a, V ξ = Vc) ∧
      (∀ ξ ∈ Ioi a, (θ ξ) ^ 2 / 2 = k * (eulerPhi ξ - eulerPhi a)) := by
  obtain ⟨Vc, α, δ, γ, hVc, hform⟩ := selfSimilarEulerODE_general_form isOpen_Ioi
    (convex_Ioi a) ⟨a + 1, by simp⟩ hθ hV hP hM hθ_ne hode
  have hinv_sq : Tendsto (fun ξ : ℝ ↦ ξ ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hratio_lim : Tendsto (fun ξ : ℝ ↦ (α + δ * ξ ^ 2 + γ * eulerPhi ξ) / ξ ^ 2)
      atTop (𝓝 δ) := by
    have h1 : Tendsto (fun ξ : ℝ ↦ α / ξ ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hinv_sq
    have h2 : Tendsto (fun ξ : ℝ ↦ γ * eulerPhi ξ / ξ ^ 2) atTop (𝓝 0) :=
      (tendsto_eulerPhi_atTop.const_mul γ).div_atTop hinv_sq
    have hsum : Tendsto (fun ξ : ℝ ↦ α / ξ ^ 2 + δ + γ * eulerPhi ξ / ξ ^ 2) atTop (𝓝 δ) := by
      simpa using (h1.add_const δ).add h2
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
    have hξ2 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ.ne'
    field_simp [hξ2]
  have hδ_nonneg : 0 ≤ δ := by
    refine ge_of_tendsto hratio_lim ?_
    filter_upwards [eventually_gt_atTop (max a 0)] with ξ hξ
    have hξa : a < ξ := (le_max_left a 0).trans_lt hξ
    rw [← hform ξ hξa]
    positivity
  have hδ_zero : δ = 0 := by
    by_contra hδ_ne
    have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nonneg (Ne.symm hδ_ne)
    have hderiv_eq : ∀ ξ ∈ Ioi a, θ ξ * deriv θ ξ = 2 * δ * ξ + γ * deriv eulerPhi ξ := by
      intro ξ hξ
      have hloc : (fun s ↦ (θ s) ^ 2 / 2) =ᶠ[𝓝 ξ] (fun s ↦ α + δ * s ^ 2 + γ * eulerPhi s) :=
        Eventually.mono (isOpen_Ioi.mem_nhds hξ) hform
      rw [← deriv_half_sq (hθ.differentiableAt (isOpen_Ioi.mem_nhds hξ)), hloc.deriv_eq]
      have h1 : HasDerivAt (fun s : ℝ ↦ α + δ * s ^ 2) (δ * (2 * ξ ^ (2 - 1) * 1)) ξ :=
        (((hasDerivAt_id ξ).pow 2).const_mul δ).const_add α
      have h2 : HasDerivAt (fun s : ℝ ↦ γ * eulerPhi s) (γ * deriv eulerPhi ξ) ξ :=
        (differentiable_eulerPhi ξ).hasDerivAt.const_mul γ
      rw [(h1.fun_add h2).deriv]
      ring
    have hsq_lim : Tendsto (fun ξ : ℝ ↦ (θ ξ / ξ) ^ 2) atTop (𝓝 (2 * δ)) := by
      refine (hratio_lim.const_mul (2 : ℝ)).congr' ?_
      filter_upwards [eventually_gt_atTop (max a 0)] with ξ hξ
      have hξa : a < ξ := (le_max_left a 0).trans_lt hξ
      have hξ0 : 0 < ξ := (le_max_right a 0).trans_lt hξ
      rw [← hform ξ hξa]
      field_simp [hξ0.ne']
    have habs_theta : Tendsto (fun ξ : ℝ ↦ |θ ξ / ξ|) atTop (𝓝 (Real.sqrt (2 * δ))) :=
      hsq_lim.sqrt.congr fun ξ ↦ Real.sqrt_sq_eq_abs _
    have hLHS : Tendsto (fun ξ : ℝ ↦ |(θ ξ / ξ) * deriv θ ξ|) atTop (𝓝 0) := by
      have h := habs_theta.mul hθinf.abs
      simp only [abs_zero, mul_zero] at h
      exact h.congr fun ξ ↦ (abs_mul _ _).symm
    have hRHS : Tendsto (fun ξ : ℝ ↦ |2 * δ + γ * (deriv eulerPhi ξ / ξ)|) atTop (𝓝 (2 * δ)) := by
      have hdiv : Tendsto (fun ξ : ℝ ↦ deriv eulerPhi ξ / ξ) atTop (𝓝 0) :=
        tendsto_deriv_eulerPhi_atTop.div_atTop tendsto_id
      have h := ((hdiv.const_mul γ).const_add (2 * δ)).abs
      simpa [abs_of_pos (mul_pos zero_lt_two hδ_pos)] using h
    have hev : (fun ξ : ℝ ↦ |(θ ξ / ξ) * deriv θ ξ|) =ᶠ[atTop]
        (fun ξ : ℝ ↦ |2 * δ + γ * (deriv eulerPhi ξ / ξ)|) := by
      filter_upwards [eventually_gt_atTop (max a 0)] with ξ hξ
      have hξa : a < ξ := (le_max_left a 0).trans_lt hξ
      have hξ0 : 0 < ξ := (le_max_right a 0).trans_lt hξ
      congr 1
      have hd := hderiv_eq ξ hξa
      calc (θ ξ / ξ) * deriv θ ξ = (θ ξ * deriv θ ξ) / ξ := by ring
        _ = (2 * δ * ξ + γ * deriv eulerPhi ξ) / ξ := by rw [hd]
        _ = 2 * δ + γ * (deriv eulerPhi ξ / ξ) := by field_simp [hξ0.ne']
    have h0eq : (0 : ℝ) = 2 * δ := tendsto_nhds_unique hLHS (hRHS.congr' hev.symm)
    linarith
  have hα : α = -γ * eulerPhi a := by
    have h1 : Tendsto (fun ξ : ℝ ↦ (θ ξ) ^ 2 / 2) (𝓝[>] a) (𝓝 0) := by
      simpa using (hθa.pow 2).div_const (2 : ℝ)
    have hc : Continuous (fun ξ : ℝ ↦ α + γ * eulerPhi ξ) :=
      continuous_const.add (continuous_const.mul differentiable_eulerPhi.continuous)
    have h2 : Tendsto (fun ξ : ℝ ↦ α + γ * eulerPhi ξ) (𝓝[>] a) (𝓝 (α + γ * eulerPhi a)) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : (fun ξ : ℝ ↦ (θ ξ) ^ 2 / 2) =ᶠ[𝓝[>] a] (fun ξ ↦ α + γ * eulerPhi ξ) := by
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      exact Eventually.of_forall fun ξ hξ ↦ by rw [hform ξ hξ, hδ_zero]; ring
    have heq : α + γ * eulerPhi a = 0 := tendsto_nhds_unique (h2.congr' hev.symm) h1
    linarith
  have hfinal : ∀ ξ ∈ Ioi a, (θ ξ) ^ 2 / 2 = γ * (eulerPhi ξ - eulerPhi a) := by
    intro ξ hξ
    rw [hform ξ hξ, hδ_zero, hα]
    ring
  have hγ_pos : 0 < γ := by
    have hmem : a + 1 ∈ Ioi a := by simp
    have hsq : 0 < (θ (a + 1)) ^ 2 / 2 :=
      div_pos (sq_pos_of_ne_zero (hθ_ne (a + 1) hmem)) zero_lt_two
    rw [hfinal (a + 1) hmem] at hsq
    exact pos_of_mul_pos_left hsq (sub_pos.2 (strictMono_eulerPhi (by linarith))).le
  exact ⟨Vc, γ, hγ_pos, hVc, hfinal⟩

/-- **Bounded-interval boundary-value uniqueness (left branch of `\eqref{disc-sol}` and
`\eqref{th-con}`)**:
On $(a, b)$ with $a < b$ and $a^2 \neq b^2$, if $\theta \neq 0$, the Euler ODE system
`\eqref{theta-eq}`–`\eqref{p-eq}` holds, $\theta(a+) = 0$, and $\theta(b-) = 0$, then
$V \equiv V_c$ and
$$\frac{\theta(\xi)^2}{2} = k \left((\phi(\xi) - \phi(b)) -
  \frac{\phi(a) - \phi(b)}{a^2 - b^2}(\xi^2 - b^2)\right).$$ -/
theorem selfSimilarEulerODE_Ioo_of_bc {a b : ℝ} {θ V P : ℝ → ℝ}
    (hab : a < b) (hsq : a ^ 2 - b ^ 2 ≠ 0)
    (hθ : DifferentiableOn ℝ θ (Ioo a b)) (hV : DifferentiableOn ℝ V (Ioo a b))
    (hP : DifferentiableOn ℝ P (Ioo a b))
    (hM : DifferentiableOn ℝ (selfSimilarMomentumFlux θ P) (Ioo a b))
    (hθ_ne : ∀ ξ ∈ Ioo a b, θ ξ ≠ 0)
    (hode : ∀ ξ ∈ Ioo a b, IsSelfSimilarEulerODEAt θ V P ξ)
    (hθa : Tendsto θ (𝓝[>] a) (𝓝 0))
    (hθb : Tendsto θ (𝓝[<] b) (𝓝 0)) :
    ∃ Vc k : ℝ, (∀ ξ ∈ Ioo a b, V ξ = Vc) ∧
      (∀ ξ ∈ Ioo a b, (θ ξ) ^ 2 / 2 =
        k * ((eulerPhi ξ - eulerPhi b) -
          ((eulerPhi a - eulerPhi b) / (a ^ 2 - b ^ 2)) * (ξ ^ 2 - b ^ 2))) := by
  obtain ⟨Vc, α, δ, γ, hVc, hform⟩ := selfSimilarEulerODE_general_form isOpen_Ioo
    (convex_Ioo a b) ⟨(a + b) / 2, by linarith, by linarith⟩ hθ hV hP hM hθ_ne hode
  have hcont : Continuous (fun ξ : ℝ ↦ α + δ * ξ ^ 2 + γ * eulerPhi ξ) :=
    (continuous_const.add (continuous_const.mul (continuous_pow 2))).add
      (continuous_const.mul differentiable_eulerPhi.continuous)
  have hbc : ∀ {x : ℝ} {S : Set ℝ} [NeBot (𝓝[S] x)],
      Tendsto θ (𝓝[S] x) (𝓝 0) → (Ioo a b ∈ 𝓝[S] x) → α + δ * x ^ 2 + γ * eulerPhi x = 0 := by
    intro x S _ hθx hmem
    have h1 : Tendsto (fun ξ : ℝ ↦ (θ ξ) ^ 2 / 2) (𝓝[S] x) (𝓝 0) := by
      simpa using (hθx.pow 2).div_const (2 : ℝ)
    have h2 : Tendsto (fun ξ : ℝ ↦ α + δ * ξ ^ 2 + γ * eulerPhi ξ) (𝓝[S] x)
        (𝓝 (α + δ * x ^ 2 + γ * eulerPhi x)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : (fun ξ : ℝ ↦ (θ ξ) ^ 2 / 2) =ᶠ[𝓝[S] x]
        (fun ξ ↦ α + δ * ξ ^ 2 + γ * eulerPhi ξ) := Eventually.mono hmem hform
    exact tendsto_nhds_unique (h2.congr' hev.symm) h1
  have hbc_a : α + δ * a ^ 2 + γ * eulerPhi a = 0 := hbc hθa (Ioo_mem_nhdsGT hab)
  have hbc_b : α + δ * b ^ 2 + γ * eulerPhi b = 0 := hbc hθb (Ioo_mem_nhdsLT hab)
  have hδ : δ = -γ * ((eulerPhi a - eulerPhi b) / (a ^ 2 - b ^ 2)) := by
    have hsub : δ * (a ^ 2 - b ^ 2) = -γ * (eulerPhi a - eulerPhi b) := by linarith
    calc δ = δ * (a ^ 2 - b ^ 2) / (a ^ 2 - b ^ 2) := (mul_div_cancel_right₀ δ hsq).symm
      _ = -γ * (eulerPhi a - eulerPhi b) / (a ^ 2 - b ^ 2) := by rw [hsub]
      _ = -γ * ((eulerPhi a - eulerPhi b) / (a ^ 2 - b ^ 2)) := by ring
  have hα : α = -δ * b ^ 2 - γ * eulerPhi b := by linarith
  refine ⟨Vc, γ, hVc, fun ξ hξ ↦ ?_⟩
  rw [hform ξ hξ, hα, hδ]
  ring

/-! ### 3. $W^{1,1}_{\mathrm{loc}}$ weak-solution membership and non-$L^1$ proof -/

/-- The shifted continuous self-similar Euler profile
$\theta(\xi) = \sqrt{2 k_0 (\phi(\xi) - \phi(\xi_0))}$, $V(\xi) = V_0$,
$P(\xi) = E_0 - 2 k_0 (\phi(\xi) - \phi(\xi_0)) + \xi k_0 \phi'(\xi)$, $U = -\theta'$
genuinely inhabits `IsWeakSelfSimilarEulerOn ξ₀` whenever $k_0 > 0$ and
$k_0 (1 - 2\phi(\xi_0)) = \frac{V_0^2}{2} + E_0$. -/
theorem isWeakSelfSimilarEulerOn_eulerPhi_shift (ξ₀ E₀ V₀ k₀ : ℝ)
    (hk₀ : 0 < k₀) (hk_rel : k₀ * (1 - 2 * eulerPhi ξ₀) = V₀ ^ 2 / 2 + E₀) :
    IsWeakSelfSimilarEulerOn ξ₀
      (fun ξ ↦ Real.sqrt (2 * k₀ * (eulerPhi ξ - eulerPhi ξ₀)))
      (fun _ ↦ V₀)
      (fun ξ ↦ E₀ - 2 * k₀ * (eulerPhi ξ - eulerPhi ξ₀) + ξ * k₀ * deriv eulerPhi ξ)
      (radialProfileOfStream (fun ξ ↦ Real.sqrt (2 * k₀ * (eulerPhi ξ - eulerPhi ξ₀)))) := by
  let θ : ℝ → ℝ := fun ξ ↦ Real.sqrt (2 * k₀ * (eulerPhi ξ - eulerPhi ξ₀))
  let P : ℝ → ℝ := fun ξ ↦ E₀ - 2 * k₀ * (eulerPhi ξ - eulerPhi ξ₀) + ξ * k₀ * deriv eulerPhi ξ
  let U : ℝ → ℝ := radialProfileOfStream θ
  have hθ_cont : Continuous θ :=
    (continuous_const.mul (differentiable_eulerPhi.continuous.sub continuous_const)).sqrt
  have hθ_pos : ∀ ξ ∈ Ioi ξ₀, 0 < θ ξ := fun ξ hξ ↦
    Real.sqrt_pos.2 (mul_pos (mul_pos zero_lt_two hk₀) (sub_pos.2 (strictMono_eulerPhi hξ)))
  have hθ_sq : ∀ ξ ∈ Ioi ξ₀, (θ ξ) ^ 2 / 2 = k₀ * (eulerPhi ξ - eulerPhi ξ₀) := by
    intro ξ hξ
    dsimp [θ]
    rw [Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two hk₀.le)
      (sub_nonneg.2 (strictMono_eulerPhi.monotone hξ.le)))]
    ring
  have hθ_hasDeriv : ∀ ξ ∈ Ioi ξ₀, HasDerivAt θ (k₀ * deriv eulerPhi ξ / θ ξ) ξ := by
    intro ξ hξ
    have hinner : HasDerivAt (fun s ↦ 2 * k₀ * (eulerPhi s - eulerPhi ξ₀))
        (2 * k₀ * deriv eulerPhi ξ) ξ := by
      simpa using ((differentiable_eulerPhi ξ).hasDerivAt.sub_const (eulerPhi ξ₀)).const_mul
        (2 * k₀)
    have hpos : 2 * k₀ * (eulerPhi ξ - eulerPhi ξ₀) ≠ 0 :=
      (mul_pos (mul_pos zero_lt_two hk₀) (sub_pos.2 (strictMono_eulerPhi hξ))).ne'
    refine (hinner.sqrt hpos).congr_deriv ?_
    dsimp [θ]
    field_simp [(hθ_pos ξ hξ).ne']
  have hU_contOn : ContinuousOn U (Ioi ξ₀) := by
    have hcongr : EqOn U (fun ξ ↦ -(k₀ * deriv eulerPhi ξ / θ ξ)) (Ioi ξ₀) := fun ξ hξ ↦ by
      dsimp [U]; rw [radialProfileOfStream_apply, (hθ_hasDeriv ξ hξ).deriv]
    exact (((continuous_const.mul differentiable_deriv_eulerPhi.continuous).continuousOn.div
      hθ_cont.continuousOn (fun ξ hξ ↦ (hθ_pos ξ hξ).ne')).neg).congr hcongr
  have hnegU_loc : LocallyIntegrableOn (-U) (Ioi ξ₀) volume :=
    hU_contOn.neg.locallyIntegrableOn isOpen_Ioi.measurableSet
  -- Pressure regularity: `P ∈ BV(Ioi ξ₀) ∩ L^∞(Ioi ξ₀)`
  have hP_hasDeriv : ∀ ξ : ℝ,
      HasDerivAt P (k₀ * (-deriv eulerPhi ξ + ξ * deriv (deriv eulerPhi) ξ)) ξ := by
    intro ξ
    have h1 : HasDerivAt (fun s ↦ E₀ - 2 * k₀ * (eulerPhi s - eulerPhi ξ₀))
        (0 - 2 * k₀ * deriv eulerPhi ξ) ξ :=
      (hasDerivAt_const ξ E₀).fun_sub
        (((differentiable_eulerPhi ξ).hasDerivAt.sub_const (eulerPhi ξ₀)).const_mul (2 * k₀))
    have h2 : HasDerivAt (fun s ↦ s * k₀ * deriv eulerPhi s)
        (k₀ * deriv eulerPhi ξ + ξ * k₀ * deriv (deriv eulerPhi) ξ) ξ := by
      have ha : HasDerivAt (fun s : ℝ ↦ s * k₀) k₀ ξ := by
        simpa using (hasDerivAt_id ξ).mul_const k₀
      exact ha.mul (differentiable_deriv_eulerPhi ξ).hasDerivAt
    refine (h1.fun_add h2).congr_deriv ?_
    ring
  have hP_cont : Continuous P :=
    (continuous_const.sub (continuous_const.mul
      (differentiable_eulerPhi.continuous.sub continuous_const))).add
      ((continuous_id.mul continuous_const).mul differentiable_deriv_eulerPhi.continuous)
  let m := max ξ₀ 0
  have hξm : ξ₀ ≤ m := le_max_left ξ₀ 0
  have h0m : 0 ≤ m := le_max_right ξ₀ 0
  have hP_anti : AntitoneOn P (Ici m) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici m) hP_cont.continuousOn
      (fun ξ _ ↦ (hP_hasDeriv ξ).differentiableAt.differentiableWithinAt) fun ξ hξ ↦ ?_
    have hξ0 : 0 ≤ ξ := h0m.trans (interior_subset hξ)
    rw [(hP_hasDeriv ξ).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos hk₀.le (by
      have h2 := mul_nonpos_of_nonneg_of_nonpos hξ0 (deriv2_eulerPhi_neg ξ).le
      linarith [deriv_eulerPhi_pos ξ])
  let L_low : ℝ := E₀ - 2 * k₀ * (1 / 2 - eulerPhi ξ₀)
  let C_hi : ℝ := max |P m| |L_low|
  have hP_bound_hi : ∀ ξ ∈ Ici m, |P ξ| ≤ C_hi := fun ξ hξ ↦ by
    have hupper : P ξ ≤ P m := hP_anti self_mem_Ici hξ hξ
    have hlower : L_low ≤ P ξ := by
      have hterm := mul_nonneg (mul_nonneg (h0m.trans hξ) hk₀.le) (deriv_eulerPhi_pos ξ).le
      dsimp [P, L_low]; nlinarith [eulerPhi_lt_half ξ]
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le L_low, le_max_right |P m| |L_low|],
      by linarith [le_abs_self (P m), le_max_left |P m| |L_low|]⟩
  have hP_bv_hi : BoundedVariationOn P (Ici m) := by
    have hmono : MonotoneOn (-P) (Ici m) := fun x hx y hy hxy ↦ neg_le_neg (hP_anti hx hy hxy)
    have hbv_neg : BoundedVariationOn (-P) (Ici m) :=
      hmono.boundedVariationOn (C := C_hi) fun ξ hξ ↦ by
        simp only [Pi.neg_apply, abs_neg]; exact hP_bound_hi ξ hξ
    simpa [Function.comp_def] using (isometry_neg.lipschitzWith.lipschitzOnWith
      (s := univ)).comp_boundedVariationOn (mapsTo_univ _ _) hbv_neg
  have hP_bv_lo : BoundedVariationOn P (Icc ξ₀ m) := by
    have hd2_cont : Continuous (deriv (deriv eulerPhi)) := by
      rw [show deriv (deriv eulerPhi) =
          fun s ↦ (3 * s + 2 * s ^ 3) / (Real.sqrt (1 + s ^ 2)) ^ 3 - 2 from
        funext deriv2_eulerPhi]
      exact (((continuous_const.mul continuous_id).add
        (continuous_const.mul (continuous_pow 3))).div
        (((continuous_const.add (continuous_pow 2)).sqrt).pow 3)
        (fun s ↦ (pow_pos (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + s ^ 2)) 3).ne')).sub
        continuous_const
    have hd_cont : Continuous (fun ξ ↦ k₀ * (-deriv eulerPhi ξ + ξ * deriv (deriv eulerPhi) ξ)) :=
      continuous_const.mul (differentiable_deriv_eulerPhi.continuous.neg.add
        (continuous_id.mul hd2_cont))
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hd_cont.continuousOn (s := Icc ξ₀ m))
    have hLip : LipschitzOnWith ⟨max K 0, le_max_right K 0⟩ P (Icc ξ₀ m) :=
      (convex_Icc ξ₀ m).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun ξ _ ↦ (hP_hasDeriv ξ).hasDerivWithinAt) fun ξ hξ ↦
          (hK ξ hξ).trans (le_max_left K 0)
    simpa using hLip.comp_boundedVariationOn (mapsTo_id _) (BoundedVariationOn.id_Icc ξ₀ m)
  have hP_bv : BoundedVariationOn P (Ioi ξ₀) := by
    have hunion : BoundedVariationOn P (Icc ξ₀ m ∪ Ici m) := by
      rw [BoundedVariationOn, eVariationOn.union P (isGreatest_Icc hξm) isLeast_Ici]
      exact (ENNReal.add_lt_top.2 ⟨hP_bv_lo.lt_top, hP_bv_hi.lt_top⟩).ne
    refine hunion.mono fun ξ hξ ↦ ?_
    rcases le_or_gt ξ m with hle | hgt
    · exact Or.inl ⟨hξ.le, hle⟩
    · exact Or.inr hgt.le
  have hP_memLp : MemLp P ⊤ (volume.restrict (Ioi ξ₀)) := by
    obtain ⟨C_lo, hC_lo⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hP_cont.continuousOn (s := Icc ξ₀ m))
    refine memLp_top_of_bound hP_cont.aestronglyMeasurable (max C_lo C_hi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    rcases le_or_gt ξ m with hle | hgt
    · exact (hC_lo ξ ⟨hξ.le, hle⟩).trans (le_max_left C_lo C_hi)
    · simpa [Real.norm_eq_abs] using (hP_bound_hi ξ hgt.le).trans (le_max_right C_lo C_hi)
  have hE_eq : ∀ ξ ∈ Ioi ξ₀,
      selfSimilarEnergyBracket θ P ξ = (E₀ + k₀ * eulerPhi ξ₀) - V₀ ^ 2 / 2 * ξ ^ 2 := fun ξ hξ ↦ by
    rw [selfSimilarEnergyBracket_apply, hθ_sq ξ hξ]
    dsimp [P]; linear_combination k₀ * eulerPhi_ode_identity ξ - ξ ^ 2 * hk_rel
  have hM_eq : ∀ ξ ∈ Ioi ξ₀, selfSimilarMomentumFlux θ P ξ = E₀ := fun ξ hξ ↦ by
    have hloc : (fun s ↦ (θ s) ^ 2 / 2) =ᶠ[𝓝 ξ] (fun s ↦ k₀ * (eulerPhi s - eulerPhi ξ₀)) :=
      Eventually.mono (isOpen_Ioi.mem_nhds hξ) hθ_sq
    have hd : deriv (fun s ↦ (θ s) ^ 2 / 2) ξ = k₀ * deriv eulerPhi ξ := by
      rw [hloc.deriv_eq]
      exact (((differentiable_eulerPhi ξ).hasDerivAt.sub_const (eulerPhi ξ₀)).const_mul k₀).deriv
    have hsq2 : (θ ξ) ^ 2 = 2 * k₀ * (eulerPhi ξ - eulerPhi ξ₀) := by linarith [hθ_sq ξ hξ]
    rw [selfSimilarMomentumFlux_apply, hsq2, hd]; dsimp [P]; ring
  refine
    { continuousOn_theta := hθ_cont.continuousOn
      locallyIntegrableOn_theta := hθ_cont.locallyIntegrable.locallyIntegrableOn _
      locallyIntegrableOn_u := hU_contOn.locallyIntegrableOn isOpen_Ioi.measurableSet
      weakDeriv_theta := hasWeakLineDerivOn_openHalfLine_of_hasDerivAt
        (hθ_cont.locallyIntegrable.locallyIntegrableOn _) hnegU_loc fun ξ hξ ↦ by
          have hd := hθ_hasDeriv ξ hξ
          rwa [show (-U) ξ = k₀ * deriv eulerPhi ξ / θ ξ by
            simp [U, radialProfileOfStream_apply, hd.deriv]]
      bv_swirl := monotoneOn_const.boundedVariationOn (C := |V₀|) fun _ _ ↦ le_rfl
      memLp_top_swirl := memLp_top_const V₀
      bv_pressure := hP_bv
      memLp_top_pressure := hP_memLp
      weakDeriv_energy := by
        have hc : Continuous (fun s : ℝ ↦ (E₀ + k₀ * eulerPhi ξ₀) - V₀ ^ 2 / 2 * s ^ 2) :=
          continuous_const.sub (continuous_const.mul (continuous_pow 2))
        have hg : Continuous (fun ζ : ℝ ↦ -ζ * V₀ ^ 2) := continuous_id.neg.mul continuous_const
        refine hasWeakLineDerivOn_openHalfLine_of_hasDerivAt
          ((hc.continuousOn.congr hE_eq).locallyIntegrableOn isOpen_Ioi.measurableSet)
          (hg.locallyIntegrable.locallyIntegrableOn _) fun ξ hξ ↦ ?_
        have h1 := ((hasDerivAt_id ξ).pow 2).const_mul (V₀ ^ 2 / 2)
        have hd : HasDerivAt (fun s : ℝ ↦ (E₀ + k₀ * eulerPhi ξ₀) - V₀ ^ 2 / 2 * s ^ 2)
            (-ξ * V₀ ^ 2) ξ := ((hasDerivAt_const ξ _).fun_sub h1).congr_deriv (by dsimp; ring)
        exact hd.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioi.mem_nhds hξ) hE_eq)
      weakDeriv_swirl := by
        have hf_cont : Continuous (fun ξ ↦ θ ξ * V₀) := hθ_cont.mul continuous_const
        have hg_loc : LocallyIntegrableOn (fun ξ ↦ -U ξ * V₀) (Ioi ξ₀) volume :=
          (hU_contOn.neg.mul continuousOn_const).locallyIntegrableOn isOpen_Ioi.measurableSet
        refine hasWeakLineDerivOn_openHalfLine_of_hasDerivAt
          (hf_cont.locallyIntegrable.locallyIntegrableOn _) hg_loc fun ξ hξ ↦ ?_
        have hd := (hθ_hasDeriv ξ hξ).mul_const V₀
        rwa [show -U ξ * V₀ = k₀ * deriv eulerPhi ξ / θ ξ * V₀ by
          simp [U, radialProfileOfStream_apply, (hθ_hasDeriv ξ hξ).deriv]]
      weakDeriv_momentum := by
        have hconst : TauCeti.HasWeakLineDerivOn volume (openHalfLine ξ₀)
            (fun _ : ℝ ↦ E₀) (0 : ℝ → ℝ) 1 := TauCeti.hasWeakLineDerivOn_const E₀
        refine hconst.congr_ae ?_
        rw [coe_openHalfLine]
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
        exact (hM_eq ξ hξ).symm
      exists_limits_half_sq_deriv := fun x hx ↦ by
        have hloc : deriv (fun s ↦ (θ s) ^ 2 / 2) =ᶠ[𝓝 x] (fun s ↦ k₀ * deriv eulerPhi s) := by
          filter_upwards [isOpen_Ioi.mem_nhds hx] with s hs
          have hloc' : (fun r ↦ (θ r) ^ 2 / 2) =ᶠ[𝓝 s] (fun r ↦ k₀ * (eulerPhi r - eulerPhi ξ₀)) :=
            Eventually.mono (isOpen_Ioi.mem_nhds hs) hθ_sq
          rw [hloc'.deriv_eq]
          exact (((differentiable_eulerPhi s).hasDerivAt.sub_const
            (eulerPhi ξ₀)).const_mul k₀).deriv
        have hc : Continuous (fun s ↦ k₀ * deriv eulerPhi s) :=
          continuous_const.mul differentiable_deriv_eulerPhi.continuous
        have hlim : Tendsto (deriv (fun s ↦ (θ s) ^ 2 / 2)) (𝓝 x) (𝓝 (k₀ * deriv eulerPhi x)) :=
          hc.continuousAt.tendsto.congr' hloc.symm
        exact ⟨⟨_, hlim.mono_left nhdsWithin_le_nhds⟩, ⟨_, hlim.mono_left nhdsWithin_le_nhds⟩⟩ }

/-- The derivative of $\theta(\xi) = \sqrt{2 k_0 (\phi(\xi) - \phi(\xi_0))}$ vanishes as
$\xi \to \infty$ whenever $k_0 > 0$. -/
theorem tendsto_deriv_sqrt_eulerPhi_shift_atTop (ξ₀ k₀ : ℝ) (hk₀ : 0 < k₀) :
    Tendsto (deriv (fun ξ ↦ Real.sqrt (2 * k₀ * (eulerPhi ξ - eulerPhi ξ₀)))) atTop (𝓝 0) := by
  let θ : ℝ → ℝ := fun ξ ↦ Real.sqrt (2 * k₀ * (eulerPhi ξ - eulerPhi ξ₀))
  have hθ_lim : Tendsto θ atTop (𝓝 (Real.sqrt (2 * k₀ * (1 / 2 - eulerPhi ξ₀)))) :=
    ((tendsto_eulerPhi_atTop.sub_const (eulerPhi ξ₀)).const_mul (2 * k₀)).sqrt
  have hlim_pos : 0 < Real.sqrt (2 * k₀ * (1 / 2 - eulerPhi ξ₀)) :=
    Real.sqrt_pos.2 (mul_pos (mul_pos zero_lt_two hk₀) (sub_pos.2 (eulerPhi_lt_half ξ₀)))
  have hquot : Tendsto (fun ξ ↦ k₀ * deriv eulerPhi ξ / θ ξ) atTop (𝓝 0) := by
    have h := (tendsto_deriv_eulerPhi_atTop.const_mul k₀).div hθ_lim hlim_pos.ne'
    simp only [mul_zero, zero_div] at h
    exact h
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop ξ₀] with ξ hξ
  have hinner : HasDerivAt (fun s ↦ 2 * k₀ * (eulerPhi s - eulerPhi ξ₀))
      (2 * k₀ * deriv eulerPhi ξ) ξ := by
    simpa using ((differentiable_eulerPhi ξ).hasDerivAt.sub_const (eulerPhi ξ₀)).const_mul (2 * k₀)
  have hpos : 2 * k₀ * (eulerPhi ξ - eulerPhi ξ₀) ≠ 0 :=
    (mul_pos (mul_pos zero_lt_two hk₀) (sub_pos.2 (strictMono_eulerPhi hξ))).ne'
  rw [(hinner.sqrt hpos).deriv]
  have hθpos : 0 < θ ξ := Real.sqrt_pos.2
    (mul_pos (mul_pos zero_lt_two hk₀) (sub_pos.2 (strictMono_eulerPhi hξ)))
  dsimp [θ]
  field_simp [hθpos.ne']

/-- Nontrivial continuous self-similar Euler stream profiles
$\theta(\xi) = \sqrt{2 k_0 (\phi(\xi) - \phi(\xi_0))}$ ($k_0 > 0$) are NOT globally $L^1$
integrable on $(\xi_0, \infty)$, because $\theta(\xi)$ is bounded away from zero on
$(\xi_0 + 1, \infty)$. -/
theorem not_integrableOn_sqrt_eulerPhi_shift (ξ₀ k₀ : ℝ) (hk₀ : 0 < k₀) :
    ¬ IntegrableOn (fun ξ ↦ Real.sqrt (2 * k₀ * (eulerPhi ξ - eulerPhi ξ₀))) (Ioi ξ₀) volume := by
  intro hint
  let c : ℝ := Real.sqrt (2 * k₀ * (eulerPhi (ξ₀ + 1) - eulerPhi ξ₀))
  have hc_pos : 0 < c := Real.sqrt_pos.2
    (mul_pos (mul_pos zero_lt_two hk₀) (sub_pos.2 (strictMono_eulerPhi (by linarith))))
  have hint_sub : IntegrableOn (fun ξ ↦ Real.sqrt (2 * k₀ * (eulerPhi ξ - eulerPhi ξ₀)))
      (Ioi (ξ₀ + 1)) volume :=
    hint.mono_set (Ioi_subset_Ioi (by linarith))
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ c) (Ioi (ξ₀ + 1)) volume := by
    refine hint_sub.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    rw [Real.norm_eq_abs, abs_of_pos hc_pos]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (strictMono_eulerPhi.monotone hξ.le) _) (by positivity))
  rcases (integrableOn_const_iff (by simp)).1 hconst_int with h0 | hfin
  · exact hc_pos.ne' (by simpa using h0)
  · rw [Real.volume_Ioi] at hfin
    exact lt_irrefl ⊤ hfin

end Papers.arxiv_2301_11090
end
