module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Li, "On coupled envelope evolution
   equations in the Hamiltonian theory of nonlinear surface gravity waves", arXiv:2303.09276
   (v1), https://arxiv.org/abs/2303.09276v1, DOI: https://doi.org/10.1017/jfm.2023.205. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09276.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Papers.arxiv_2303_09276.EnvelopeCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Broadband Li & Li (2021) Comparisons and HOS Complexity

Formalization of Sections 6.1.2 and 6.2 of Yan Li's *On coupled envelope evolution equations in
the Hamiltonian theory of nonlinear surface gravity waves* (`arXiv:2303.09276v1`), under standard
Lean axioms.

## Main declarations
- Subharmonic envelope operator properties (`[·]_+^{[0]}` = `envTransform k₀ ω₀ 1 1 0`):
  - `envTransform_zero_add`, `envTransform_zero_sub`, `envTransform_zero_const_mul`,
    `hasDerivAt_envTransform_zero`: linearity and time-derivative commutation of the nonlocal
    positive-half-plane Fourier projection `[·]_+^{[0]}`.
- Section 6.1.2 (`sub:ceees_li21`, L1984–2121):
  - `erratum_li21_missing_dz_L2027_L2096`: confirmed source discrepancy on a genuine Gaussian
    wave field with `envTransform k₀ ω₀ 1 1 0`.
  - `ceee_superharmonic_iff_li21`, `ceee_subharmonic_iff_li21`, `li21_reconstruct_bc_sf_prime`:
    equivalence between the 2nd-order broadband CEEEs (`eq:AB_22`, `eq:AB_20`) and the Li & Li
    (2021) envelope equations (`eq:ABp_22`, `eq:ABp_20`) and reconstruction of the repaired
    2nd-order still-water BCs (`eq:bc_sf_prime`).
- Section 6.2 (`sub:hoscomp`, L2129–2306):
  - `jonswapPhase`, `jonswapEnvPhase`, `jonswapEnvPhase_L2184_literal`,
    `jonswap_zeta_psi_consistent`, `erratum_jonswap_Ec_phase_L2184_false`.
  - `epsT`, `epsF`, `epsK`, `epsF_eq_one_sub`, `epsK_eq_one_sub`, `ks_eq_div_one_sub_epsK`,
    `epsF_mem_Icc`, `epsK_mem_Icc`, `complexity_regimes_iff`,
    `complexity_timestep_and_domain_scaling`.

## Formalization Notes
- `production.tex` L2027, L2029, L2096 (`eqs:li21`c): missing `∂_z` on `B_{s,11}` / `B'_{11}`.
- `production.tex` L2184 (`eq:ABs_jons`): `E_c` has `(k - k_p)(x - x_f)` against unshifted
  carrier `exp(i(k_p x - ω_p t))`, leaving an uncancelled `exp(i k_p x_f)` whenever `k_p x_f ∉ 2πℤ`.
-/

namespace Papers.arxiv_2303_09276

open MeasureTheory
open scoped InnerProductSpace

public section

/-! ### Linearity and Time-Derivative Commutation of `[·]_+^{[0]}` -/

private lemma measurable_heaviside_inner_zero (k₀ : Vec2) :
    Measurable fun k : Vec2 ↦ heaviside ⟪k, k₀⟫_ℝ := by
  have hfn : (fun k : Vec2 ↦ heaviside ⟪k, k₀⟫_ℝ) =
      fun k ↦ if 0 < ⟪k, k₀⟫_ℝ then (1 : ℝ) else 0 := by
    ext k; rw [heaviside_def]
  rw [hfn]
  have hm : Measurable fun k : Vec2 ↦ ⟪k, k₀⟫_ℝ :=
    (continuous_inner.comp (.prodMk_left _)).measurable
  exact Measurable.ite (measurableSet_lt measurable_const hm) measurable_const measurable_const

private lemma abs_heaviside_le_one_loc (r : ℝ) : |heaviside r| ≤ 1 := by
  rw [heaviside_def]
  dsimp only
  split_ifs <;> norm_num

private lemma integrable_exp_neg_I_mul {f : Vec2 → ℂ} (hf : Integrable f) (k : Vec2) :
    Integrable (fun y : Vec2 ↦ Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * f y) := by
  refine Integrable.mono' hf.norm ?_ ?_
  · have hc : AEStronglyMeasurable (fun y : Vec2 ↦ Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    exact hc.mul hf.1
  · filter_upwards with y
    have h1 : ‖Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))‖ = 1 := by
      rw [show -Complex.I * (⟪k, y⟫_ℝ : ℂ) = ((-⟪k, y⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, h1, one_mul]

private lemma integrable_envZero_integrand {k₀ : Vec2} {g : Vec2 → ℂ} (hg : Integrable g)
    (x : Vec2) :
    Integrable (fun k : Vec2 ↦ Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
      ((2 * heaviside ⟪k, k₀⟫_ℝ : ℂ) * g k)) := by
  refine Integrable.mono' (hg.norm.const_mul 2) ?_ ?_
  · have hc1 : AEStronglyMeasurable (fun k : Vec2 ↦ Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    have hc2 : AEStronglyMeasurable (fun k : Vec2 ↦ (2 * heaviside ⟪k, k₀⟫_ℝ : ℂ)) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (measurable_heaviside_inner_zero k₀).aestronglyMeasurable).const_mul 2
    exact hc1.mul (hc2.mul hg.1)
  · filter_upwards with k
    have hhex : ‖Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hhv : ‖(2 * heaviside ⟪k, k₀⟫_ℝ : ℂ)‖ ≤ 2 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos two_pos]
      simpa using mul_le_mul_of_nonneg_left (abs_heaviside_le_one_loc ⟪k, k₀⟫_ℝ) two_pos.le
    calc ‖Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * ((2 * heaviside ⟪k, k₀⟫_ℝ : ℂ) * g k)‖
        = ‖Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))‖ *
            ‖(2 * heaviside ⟪k, k₀⟫_ℝ : ℂ)‖ * ‖g k‖ := by simp only [norm_mul, mul_assoc]
      _ ≤ 1 * 2 * ‖g k‖ := by gcongr; exact hhex.le
      _ = 2 * ‖g k‖ := by ring

private lemma physFourier_add {f g : Vec2 → ℂ} (hf : Integrable f) (hg : Integrable g)
    (k : Vec2) :
    physFourier (fun y ↦ f y + g y) k = physFourier f k + physFourier g k := by
  rw [physFourier_apply, physFourier_apply, physFourier_apply]
  have hfun : (fun y : Vec2 ↦ Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (f y + g y)) =
      fun y ↦ Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * f y +
        Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * g y := by
    ext y; ring
  rw [hfun, integral_add (integrable_exp_neg_I_mul hf k) (integrable_exp_neg_I_mul hg k), mul_add]

private lemma physFourier_const_mul (c : ℂ) (f : Vec2 → ℂ) (k : Vec2) :
    physFourier (fun y ↦ c * f y) k = c * physFourier f k := by
  rw [physFourier_apply, physFourier_apply]
  have hfun : (fun y : Vec2 ↦ Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (c * f y)) =
      fun y ↦ c * (Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * f y) := by
    ext y; ring
  rw [hfun, integral_const_mul]; ring

private lemma physFourier_sub {f g : Vec2 → ℂ} (hf : Integrable f) (hg : Integrable g)
    (k : Vec2) :
    physFourier (fun y ↦ f y - g y) k = physFourier f k - physFourier g k := by
  have hfun : (fun y : Vec2 ↦ f y - g y) = fun y ↦ f y + (-1 : ℂ) * g y := by ext y; ring
  rw [hfun, physFourier_add hf (hg.const_mul (-1 : ℂ)), physFourier_const_mul]; ring

/-- Additivity of the subharmonic envelope transform `[·]_+^{[0]}` (`envTransform k₀ ω₀ α β 0`). -/
theorem envTransform_zero_add (k₀ : Vec2) (ω₀ α β : ℝ) {f g : Vec2 → ℂ}
    (hf : Integrable f) (hg : Integrable g)
    (hfF : Integrable (physFourier f)) (hgF : Integrable (physFourier g))
    (t : ℝ) (x : Vec2) :
    envTransform k₀ ω₀ α β 0 (fun y ↦ f y + g y) t x =
      envTransform k₀ ω₀ α β 0 f t x + envTransform k₀ ω₀ α β 0 g t x := by
  rw [envTransform_j_zero, envTransform_j_zero, envTransform_j_zero,
    physFourierInv_apply, physFourierInv_apply, physFourierInv_apply]
  have hfun : (fun k : Vec2 ↦ Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
        ((2 * heaviside ⟪k, k₀⟫_ℝ : ℂ) * physFourier (fun y ↦ f y + g y) k)) =
      fun k ↦ Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
          ((2 * heaviside ⟪k, k₀⟫_ℝ : ℂ) * physFourier f k) +
        Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
          ((2 * heaviside ⟪k, k₀⟫_ℝ : ℂ) * physFourier g k) := by
    ext k; rw [physFourier_add hf hg]; ring
  rw [hfun, integral_add (integrable_envZero_integrand hfF x) (integrable_envZero_integrand hgF x)]

/-- Complex scalar homogeneity of `[·]_+^{[0]}` (`envTransform k₀ ω₀ α β 0`). -/
theorem envTransform_zero_const_mul (k₀ : Vec2) (ω₀ α β : ℝ) (c : ℂ) (f : Vec2 → ℂ)
    (t : ℝ) (x : Vec2) :
    envTransform k₀ ω₀ α β 0 (fun y ↦ c * f y) t x =
      c * envTransform k₀ ω₀ α β 0 f t x := by
  rw [envTransform_j_zero, envTransform_j_zero, physFourierInv_apply, physFourierInv_apply]
  have hfun : (fun k : Vec2 ↦ Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
        ((2 * heaviside ⟪k, k₀⟫_ℝ : ℂ) * physFourier (fun y ↦ c * f y) k)) =
      fun k ↦ c * (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
        ((2 * heaviside ⟪k, k₀⟫_ℝ : ℂ) * physFourier f k)) := by
    ext k; rw [physFourier_const_mul]; ring
  rw [hfun, integral_const_mul]

/-- Subtractivity of the subharmonic envelope transform `[·]_+^{[0]}`
(`envTransform k₀ ω₀ α β 0`). -/
theorem envTransform_zero_sub (k₀ : Vec2) (ω₀ α β : ℝ) {f g : Vec2 → ℂ}
    (hf : Integrable f) (hg : Integrable g)
    (hfF : Integrable (physFourier f)) (hgF : Integrable (physFourier g))
    (t : ℝ) (x : Vec2) :
    envTransform k₀ ω₀ α β 0 (fun y ↦ f y - g y) t x =
      envTransform k₀ ω₀ α β 0 f t x - envTransform k₀ ω₀ α β 0 g t x := by
  have hfun : (fun y : Vec2 ↦ f y - g y) = fun y ↦ f y + (-1 : ℂ) * g y := by ext y; ring
  have hgF' : Integrable (physFourier (fun y ↦ (-1 : ℂ) * g y)) := by
    have heq : physFourier (fun y ↦ (-1 : ℂ) * g y) = fun k ↦ (-1 : ℂ) * physFourier g k :=
      funext (physFourier_const_mul (-1 : ℂ) g)
    rw [heq]; exact hgF.const_mul (-1 : ℂ)
  rw [hfun, envTransform_zero_add k₀ ω₀ α β hf (hg.const_mul (-1 : ℂ)) hfF hgF',
    envTransform_zero_const_mul]
  ring

/-- Time-derivative commutation with the nonlocal subharmonic projection `[·]_+^{[0]}`:
`∂_t ([χ(·, t)]_+^{[0]})(x) = [∂_t χ(·, t)]_+^{[0]}(x)` under standard dominated-convergence
bounds in physical and Fourier space. -/
theorem hasDerivAt_envTransform_zero (k₀ : Vec2) (ω₀ α β : ℝ)
    {χ dχ : ℝ → Vec2 → ℂ} {t δ : ℝ} (hδ : 0 < δ)
    {boundX boundK : Vec2 → ℝ} (hbX : Integrable boundX) (hbK : Integrable boundK)
    (hχ_meas : ∀ s ∈ Metric.ball t δ, AEStronglyMeasurable (χ s))
    (hχ_int : Integrable (χ t))
    (hX_bound : ∀ᵐ y : Vec2, ∀ s ∈ Metric.ball t δ, ‖dχ s y‖ ≤ boundX y)
    (hX_diff : ∀ᵐ y : Vec2, ∀ s ∈ Metric.ball t δ, HasDerivAt (fun r ↦ χ r y) (dχ s y) s)
    (hF_meas : ∀ s ∈ Metric.ball t δ, AEStronglyMeasurable (physFourier (χ s)))
    (hF_int : Integrable (physFourier (χ t)))
    (hdF_meas : AEStronglyMeasurable (physFourier (dχ t)))
    (hK_bound : ∀ᵐ k : Vec2, ∀ s ∈ Metric.ball t δ, ‖physFourier (dχ s) k‖ ≤ boundK k)
    (x : Vec2) :
    HasDerivAt (fun s : ℝ ↦ envTransform k₀ ω₀ α β 0 (χ s) s x)
      (envTransform k₀ ω₀ α β 0 (dχ t) t x) t := by
  have hfour_diff : ∀ k : Vec2, ∀ s ∈ Metric.ball t δ,
      HasDerivAt (fun r : ℝ ↦ physFourier (χ r) k) (physFourier (dχ s) k) s := by
    intro k s hs
    have hball_nhds : Metric.ball t δ ∈ nhds s := Metric.isOpen_ball.mem_nhds hs
    have hχ_int_s : Integrable (χ s) := by
      have hsub : Integrable (fun y : Vec2 ↦ χ s y - χ t y) := by
        refine Integrable.mono' (hbX.const_mul δ) ((hχ_meas s hs).sub hχ_int.1) ?_
        filter_upwards [hX_bound, hX_diff] with y hyb hyd
        have hconv : Convex ℝ (Metric.ball t δ) := convex_ball t δ
        have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun r hr ↦ (hyd r hr).hasDerivWithinAt) (fun r hr ↦ hyb r hr) hconv
          (Metric.mem_ball_self hδ) hs
        calc ‖χ s y - χ t y‖ ≤ boundX y * ‖s - t‖ := hnorm
          _ ≤ boundX y * δ := by
              gcongr
              · exact (norm_nonneg (dχ t y)).trans (hyb t (Metric.mem_ball_self hδ))
              · exact (Metric.mem_ball.mp hs).le
          _ = δ * boundX y := mul_comm _ _
      exact (hsub.add hχ_int).congr (Filter.Eventually.of_forall fun y ↦ by
        dsimp only [Pi.add_apply]; ring)
    have hdχ_meas_s : AEStronglyMeasurable (dχ s) := by
      have hseq : ∀ᵐ y : Vec2,
          Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) • (χ (s + ((n : ℝ) + 1)⁻¹) y - χ s y))
            Filter.atTop (nhds (dχ s y)) := by
        filter_upwards [hX_diff] with y hyd
        have h1 := (hyd s hs).tendsto_slope_zero_right
        have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) +
          1)⁻¹) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨tendsto_inv_atTop_zero.comp
              (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop),
            Filter.Eventually.of_forall fun n ↦ inv_pos.mpr (by positivity)⟩
        simpa [Function.comp_def, slope_def_field, Complex.real_smul, Complex.ofReal_inv,
          inv_inv] using h1.comp hinv
      have hsm_ev : ∀ᶠ n : ℕ in Filter.atTop,
          AEStronglyMeasurable (fun y : Vec2 ↦ ((n : ℝ) + 1) • (χ (s + ((n : ℝ) +
            1)⁻¹) y - χ s y)) := by
        have hε : 0 < δ - dist s t := sub_pos.mpr (Metric.mem_ball.mp hs)
        have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp
            (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        filter_upwards [hinv.eventually (gt_mem_nhds hε)] with n hn
        have hmem : s + ((n : ℝ) + 1)⁻¹ ∈ Metric.ball t δ := by
          rw [Metric.mem_ball]
          have hdist_sa : dist (s + ((n : ℝ) + 1)⁻¹) s = ((n : ℝ) + 1)⁻¹ := by
            rw [dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr (by positivity))]
          linarith [dist_triangle (s + ((n : ℝ) + 1)⁻¹) s t]
        exact ((hχ_meas _ hmem).sub (hχ_meas s hs)).const_smul ((n : ℝ) + 1)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsm_ev
      exact aestronglyMeasurable_of_tendsto_ae Filter.atTop
        (fun n ↦ hN (n + N) (Nat.le_add_left N n))
        (by filter_upwards [hseq] with y hy; exact hy.comp (Filter.tendsto_add_atTop_nat N))
    have hF_dom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball t δ)
      (F := fun r y ↦ Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * χ r y)
      (F' := fun r y ↦ Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * dχ r y)
      (bound := boundX) (x₀ := s) hball_nhds
      (Filter.eventually_of_mem hball_nhds fun r hr ↦
        (Continuous.aestronglyMeasurable (by fun_prop)).mul (hχ_meas r hr))
      (integrable_exp_neg_I_mul hχ_int_s k)
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hdχ_meas_s)
      (by
        filter_upwards [hX_bound] with y hy r hr
        have h1 : ‖Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))‖ = 1 := by
          rw [show -Complex.I * (⟪k, y⟫_ℝ : ℂ) = ((-⟪k, y⟫_ℝ : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, h1, one_mul]
        exact hy r hr)
      hbX
      (by
        filter_upwards [hX_diff] with y hy r hr
        exact (hy r hr).const_mul (Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))))).2
    have hmul := hF_dom.const_mul (((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ))
    simpa only [physFourier_apply] using hmul
  have hfun_eq : (fun s : ℝ ↦ envTransform k₀ ω₀ α β 0 (χ s) s x) =
      fun s ↦ ∫ k : Vec2, Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
        ((2 * heaviside ⟪k, k₀⟫_ℝ : ℂ) * physFourier (χ s) k) := by
    ext s; rw [envTransform_j_zero, physFourierInv_apply]
  rw [hfun_eq, envTransform_j_zero, physFourierInv_apply]
  have hmeas_c : ∀ {g : Vec2 → ℂ}, AEStronglyMeasurable g →
      AEStronglyMeasurable (fun k : Vec2 ↦ Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
        ((2 * heaviside ⟪k, k₀⟫_ℝ : ℂ) * g k)) := fun hg ↦
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (((Complex.continuous_ofReal.comp_aestronglyMeasurable
        (measurable_heaviside_inner_zero k₀).aestronglyMeasurable).const_mul 2).mul hg)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball t δ)
    (F := fun s k ↦ Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
      ((2 * heaviside ⟪k, k₀⟫_ℝ : ℂ) * physFourier (χ s) k))
    (F' := fun s k ↦ Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
      ((2 * heaviside ⟪k, k₀⟫_ℝ : ℂ) * physFourier (dχ s) k))
    (bound := fun k ↦ 2 * boundK k) (x₀ := t) (Metric.ball_mem_nhds t hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds t hδ) fun s hs ↦ hmeas_c (hF_meas s hs))
    (integrable_envZero_integrand hF_int x)
    (hmeas_c hdF_meas)
    (by
      filter_upwards [hK_bound] with k hk s hs
      have hhex : ‖Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have hhv : ‖(2 * heaviside ⟪k, k₀⟫_ℝ : ℂ)‖ ≤ 2 := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_pos two_pos]
        simpa using mul_le_mul_of_nonneg_left (abs_heaviside_le_one_loc ⟪k, k₀⟫_ℝ) two_pos.le
      calc ‖Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
              ((2 * heaviside ⟪k, k₀⟫_ℝ : ℂ) * physFourier (dχ s) k)‖
          = ‖Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))‖ *
              ‖(2 * heaviside ⟪k, k₀⟫_ℝ : ℂ)‖ * ‖physFourier (dχ s) k‖ := by
            simp only [norm_mul, mul_assoc]
        _ ≤ 1 * 2 * boundK k := by
          gcongr
          · exact hhex.le
          · exact hk s hs
        _ = 2 * boundK k := by ring)
    (hbK.const_mul 2)
    (Filter.Eventually.of_forall fun k s hs ↦
      ((hfour_diff k s hs).const_mul (2 * heaviside ⟪k, k₀⟫_ℝ : ℂ)).const_mul
        (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))))).2

/-! ### Section 6.1.2: Directionally-Spread Broadband Waves (`sub:ceees_li21`) -/

private lemma tanh_pos_of_pos_loc {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma tanh_lt_one_loc (x : ℝ) : Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos x), Real.sinh_eq, Real.cosh_eq]
  linarith [Real.exp_pos (-x)]

/-- **Erratum L2027, L2029, L2096 (`eqs:li21`c) disproof**: on a genuine Gaussian-modulated
broadband gravity wave field (`g = 1, h = 1, k₀ = e0`, `ω₀ = dispersionOmega 1 1 k₀`) satisfying
the linear kinematic relation `(∂_t - i ω₀) A_{11} = ∂_z B_{11}` and carrier vertical profile
`∂_z B_{11} = ‖k₀‖ tanh(‖k₀‖ h) B_{11}`, the literal expressions for `B_0^{(20)}`, `B_0^{(22)}`,
and `B'_{20}(x, 0, t)` (which omit `∂_z` on `B_{s,11}` / `B'_{11}`) disagree with the repaired
shifts, including under the genuine nonlocal operator `envTransform k₀ ω₀ 1 1 0` (`[·]_+^{[0]}`). -/
theorem erratum_li21_missing_dz_L2027_L2096 :
    let g : ℝ := 1
    let h : ℝ := 1
    let k₀ : Vec2 := EuclideanSpace.single 0 (1 : ℝ)
    let ω₀ : ℝ := dispersionOmega g h k₀
    let envAmp : Vec2 → ℝ := fun y ↦ Real.exp (-(‖y‖ ^ 2 / 2))
    let A11 : Vec2 → ℂ := fun y ↦ (envAmp y : ℂ)
    let dtA11 : Vec2 → ℂ := fun y ↦ (envAmp y : ℂ)
    let dzB11 : Vec2 → ℂ := fun y ↦ (1 - Complex.I * (ω₀ : ℂ)) * A11 y
    let B11 : Vec2 → ℂ := fun y ↦ (((Real.tanh 1)⁻¹ : ℝ) : ℂ) * dzB11 y
    let shift22_repaired : ℂ := -(1 / 2 : ℂ) * A11 0 * dzB11 0
    let shift22_L2029 : ℂ := -(1 / 2 : ℂ) * A11 0 * B11 0
    let shift20_repaired : ℂ := envTransform k₀ ω₀ 1 1 0 (fun y ↦
      (((-(1 / 2 : ℂ) * star (A11 y) * dzB11 y).re : ℝ) : ℂ)) 0 0
    let shift20_L2096 : ℂ := envTransform k₀ ω₀ 1 1 0 (fun y ↦
      (((-(1 / 2 : ℂ) * star (A11 y) * B11 y).re : ℝ) : ℂ)) 0 0
    0 < g ∧ 0 < h ∧ k₀ ≠ 0 ∧ 0 < ω₀ ∧
      ω₀ ^ 2 = g * ‖k₀‖ * Real.tanh (‖k₀‖ * h) ∧
      (∀ y : Vec2, dtA11 y - Complex.I * (ω₀ : ℂ) * A11 y = dzB11 y) ∧
      (∀ y : Vec2, dzB11 y = ((‖k₀‖ * Real.tanh (‖k₀‖ * h) : ℝ) : ℂ) * B11 y) ∧
      shift22_repaired ≠ shift22_L2029 ∧ shift20_repaired ≠ shift20_L2096 := by
  intro g h k₀ ω₀ envAmp A11 dtA11 dzB11 B11 shift22_repaired shift22_L2029
    shift20_repaired shift20_L2096
  have hk₀_ne : k₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : Vec2 ↦ v 0) h0; simp [k₀] at h1
  have hk₀_norm : ‖k₀‖ = 1 := by
    have hsq : ‖k₀‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; simp [k₀]
    nlinarith [norm_nonneg k₀]
  have hT_pos : 0 < Real.tanh 1 := tanh_pos_of_pos_loc zero_lt_one
  have hT_lt1 : Real.tanh 1 < 1 := tanh_lt_one_loc 1
  have hω₀_pos : 0 < ω₀ := by
    dsimp only [ω₀]; rw [dispersionOmega_apply, hk₀_norm]
    simpa [g, h] using Real.sqrt_pos.mpr hT_pos
  have hdisp : ω₀ ^ 2 = g * ‖k₀‖ * Real.tanh (‖k₀‖ * h) := by
    dsimp only [ω₀]; rw [dispersionOmega_apply, hk₀_norm]
    simpa [g, h] using Real.sq_sqrt hT_pos.le
  have hlin : ∀ y : Vec2, dtA11 y - Complex.I * (ω₀ : ℂ) * A11 y = dzB11 y := fun y ↦ by
    dsimp only [dtA11, A11, dzB11]; ring
  have hvprof : ∀ y : Vec2, dzB11 y = ((‖k₀‖ * Real.tanh (‖k₀‖ * h) : ℝ) : ℂ) * B11 y := fun y ↦ by
    dsimp only [B11]; rw [hk₀_norm]
    simp only [one_mul, h, mul_one, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hT_pos.ne',
      Complex.ofReal_one]
  have hinv_ne1 : (Real.tanh 1)⁻¹ ≠ 1 := fun h1 ↦ by
    have hEq : Real.tanh 1 = 1 := by
      have := mul_inv_cancel₀ hT_pos.ne'; rw [h1, mul_one] at this; exact this
    linarith
  have h22_ne : shift22_repaired ≠ shift22_L2029 := by
    intro heq
    have hre := congrArg Complex.re heq
    dsimp only [shift22_repaired, shift22_L2029, B11, dzB11, A11, envAmp] at hre
    simp only [norm_zero, zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero,
      Complex.ofReal_one, mul_one] at hre
    have hlhs : (-(1 / 2 : ℂ) * (1 - Complex.I * (ω₀ : ℂ))).re = -(1 / 2 : ℝ) := by
      simp [Complex.mul_re]
    have hrhs : (-(1 / 2 : ℂ) * (((Real.tanh 1)⁻¹ : ℝ) : ℂ) * (1 - Complex.I * (ω₀ : ℂ))).re =
        -(1 / 2 : ℝ) * (Real.tanh 1)⁻¹ := by
      rw [show -(1 / 2 : ℂ) * (((Real.tanh 1)⁻¹ : ℝ) : ℂ) * (1 - Complex.I * (ω₀ : ℂ)) =
          (((-(1 / 2 : ℝ) * (Real.tanh 1)⁻¹ : ℝ) : ℂ) * (1 - Complex.I * (ω₀ : ℂ))) by
        push_cast; ring, Complex.re_ofReal_mul]
      simp
    rw [← mul_assoc] at hre
    rw [hlhs, hrhs] at hre
    exact hinv_ne1 (by linarith)
  have h20_ne : shift20_repaired ≠ shift20_L2096 := by
    have hgauss := erratum_envSpectrum_L402_false
    have hχ_cont : Continuous (fun y : Vec2 ↦ Real.exp (-‖y‖ ^ 2)) := hgauss.1
    have hχ_int : Integrable (fun y : Vec2 ↦ Real.exp (-‖y‖ ^ 2)) := hgauss.2.1
    have hχ_F : Integrable (physFourier (fun y : Vec2 ↦ (Real.exp (-‖y‖ ^ 2) : ℂ))) := hgauss.2.2.1
    have hsq_exp : ∀ y : Vec2, envAmp y * envAmp y = Real.exp (-‖y‖ ^ 2) := fun y ↦ by
      dsimp only [envAmp]; rw [← Real.exp_add]; congr 1; ring
    have hf1_eq : (fun y : Vec2 ↦ (-(1 / 2 : ℂ) * star (A11 y) * dzB11 y).re) =
        fun y ↦ -(1 / 2 : ℝ) * Real.exp (-‖y‖ ^ 2) := by
      ext y
      dsimp only [A11, dzB11]
      rw [Complex.star_def, Complex.conj_ofReal]
      have hmul : -(1 / 2 : ℂ) * (envAmp y : ℂ) * ((1 - Complex.I * (ω₀ : ℂ)) * (envAmp y : ℂ)) =
          ((-(1 / 2 : ℝ) * (envAmp y * envAmp y) : ℝ) : ℂ) * (1 - Complex.I * (ω₀ : ℂ)) := by
        push_cast; ring
      rw [hmul, hsq_exp y, Complex.re_ofReal_mul]
      simp [Complex.mul_re]
    have hf2_eq : (fun y : Vec2 ↦ (-(1 / 2 : ℂ) * star (A11 y) * B11 y).re) =
        fun y ↦ (-(1 / 2 : ℝ) * (Real.tanh 1)⁻¹) * Real.exp (-‖y‖ ^ 2) := by
      ext y
      dsimp only [A11, B11, dzB11]
      rw [Complex.star_def, Complex.conj_ofReal]
      have hmul : -(1 / 2 : ℂ) * (envAmp y : ℂ) *
            ((((Real.tanh 1)⁻¹ : ℝ) : ℂ) * ((1 - Complex.I * (ω₀ : ℂ)) * (envAmp y : ℂ))) =
          (((-(1 / 2 : ℝ) * (Real.tanh 1)⁻¹) * (envAmp y * envAmp y) : ℝ) : ℂ) *
            (1 - Complex.I * (ω₀ : ℂ)) := by
        push_cast; ring
      rw [hmul, hsq_exp y, Complex.re_ofReal_mul]
      simp [Complex.mul_re]
    have hf1_c :
        (fun y : Vec2 ↦ (((-(1 / 2 : ℂ) * star (A11 y) * dzB11 y).re : ℝ) : ℂ)) =
          fun y ↦ (((-(1 / 2 : ℝ) * Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ)) :=
      funext fun y ↦ congrArg Complex.ofReal (congrFun hf1_eq y)
    have hf2_c :
        (fun y : Vec2 ↦ (((-(1 / 2 : ℂ) * star (A11 y) * B11 y).re : ℝ) : ℂ)) =
          fun y ↦ ((((-(1 / 2 : ℝ) * (Real.tanh 1)⁻¹) * Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ)) :=
      funext fun y ↦ congrArg Complex.ofReal (congrFun hf2_eq y)
    have hrec_scale : ∀ c : ℝ,
        (envTransform k₀ ω₀ 1 1 0 (fun y ↦ ((c * Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ)) 0 0).re = c := by
      intro c
      have hc_cont : Continuous (fun y : Vec2 ↦ c * Real.exp (-‖y‖ ^ 2)) :=
        continuous_const.mul hχ_cont
      have hc_int : Integrable (fun y : Vec2 ↦ c * Real.exp (-‖y‖ ^ 2)) := hχ_int.const_mul c
      have hc_F : Integrable (physFourier (fun y : Vec2 ↦ ((c * Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ)))
        := by
        have hfn : physFourier (fun y : Vec2 ↦ ((c * Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ)) =
            fun k ↦ (c : ℂ) * physFourier (fun y : Vec2 ↦ (Real.exp (-‖y‖ ^ 2) : ℂ)) k := by
          ext k; simp_rw [Complex.ofReal_mul]; exact physFourier_const_mul (c : ℂ) _ k
        rw [hfn]; exact hχ_F.const_mul (c : ℂ)
      have hrec := envTransform_reconstruct_re hk₀_ne ω₀ 1 1 0 hc_cont hc_int hc_F 0 0
      simpa using hrec
    intro heq
    have hre := congrArg Complex.re heq
    dsimp only [shift20_repaired, shift20_L2096] at hre
    rw [hf1_c, hf2_c] at hre
    rw [hrec_scale (-(1 / 2 : ℝ)), hrec_scale (-(1 / 2 : ℝ) * (Real.tanh 1)⁻¹)] at hre
    exact hinv_ne1 (by linarith)
  exact ⟨zero_lt_one, zero_lt_one, hk₀_ne, hω₀_pos, hdisp, hlin, hvprof, h22_ne, h20_ne⟩

/-- **Broadband 2nd-order superharmonic equivalence (`eq:AB_22` ↔ repaired `eq:ABp_22`)**
(`sub:ceees_li21`, L2067–2105). -/
theorem ceee_superharmonic_iff_li21 (ω₀ g : ℝ)
    (A11 dtA11 dzB11 dtzB11 dzzB11 : ℂ)
    (A22 dtA22 Bp22 dtBp22 dzBp22 dzB22_0 : ℂ)
    (gAp11 gBp11 : Fin 2 → ℂ)
    (hlin : dtA11 - Complex.I * (ω₀ : ℂ) * A11 = dzB11) :
    let Bs22 := Bp22 + (1 / 2 : ℂ) * A11 * dzB11
    let dtBs22 := dtBp22 + (1 / 2 : ℂ) * (dtA11 * dzB11 + A11 * dtzB11)
    let W22 := dzBp22 - dzB22_0
    let NA22 := dzB22_0 + (1 / 2 : ℂ) * A11 * dzzB11 - (1 / 2 : ℂ) * cdot2 gAp11 gBp11
    let NB22 := -(1 / 4 : ℂ) * cdot2 gBp11 gBp11 + (1 / 4 : ℂ) * dzB11 ^ 2
    ((dtA22 - 2 * Complex.I * (ω₀ : ℂ) * A22) - W22 = NA22 ∧
      (dtBs22 - 2 * Complex.I * (ω₀ : ℂ) * Bs22) + (g : ℂ) * A22 = NB22) ↔
    ((dtA22 - 2 * Complex.I * (ω₀ : ℂ) * A22) - dzBp22 =
        (1 / 2 : ℂ) * A11 * dzzB11 - (1 / 2 : ℂ) * cdot2 gAp11 gBp11 ∧
      (dtBp22 - 2 * Complex.I * (ω₀ : ℂ) * Bp22) + (g : ℂ) * A22 =
        -(1 / 2 : ℂ) * A11 * (dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11) -
          (1 / 4 : ℂ) * (cdot2 gBp11 gBp11 + dzB11 ^ 2)) := by
  intro Bs22 dtBs22 W22 NA22 NB22
  have hkin : ((dtA22 - 2 * Complex.I * (ω₀ : ℂ) * A22) - W22 = NA22) ↔
      ((dtA22 - 2 * Complex.I * (ω₀ : ℂ) * A22) - dzBp22 =
        (1 / 2 : ℂ) * A11 * dzzB11 - (1 / 2 : ℂ) * cdot2 gAp11 gBp11) := by
    dsimp only [W22, NA22]; constructor <;> intro h <;> linear_combination h
  have hdyn_eq :
      ((dtBs22 - 2 * Complex.I * (ω₀ : ℂ) * Bs22) + (g : ℂ) * A22) - NB22 =
      ((dtBp22 - 2 * Complex.I * (ω₀ : ℂ) * Bp22) + (g : ℂ) * A22) -
        (-(1 / 2 : ℂ) * A11 * (dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11) -
          (1 / 4 : ℂ) * (cdot2 gBp11 gBp11 + dzB11 ^ 2)) := by
    dsimp only [Bs22, dtBs22, NB22]
    calc ((dtBp22 + (1 / 2 : ℂ) * (dtA11 * dzB11 + A11 * dtzB11) -
            2 * Complex.I * (ω₀ : ℂ) * (Bp22 + (1 / 2 : ℂ) * A11 * dzB11)) + (g : ℂ) * A22) -
          (-(1 / 4 : ℂ) * cdot2 gBp11 gBp11 + (1 / 4 : ℂ) * dzB11 ^ 2)
        = (dtBp22 - 2 * Complex.I * (ω₀ : ℂ) * Bp22) + (g : ℂ) * A22 +
            (1 / 2 : ℂ) * (dtA11 - Complex.I * (ω₀ : ℂ) * A11) * dzB11 +
            (1 / 2 : ℂ) * A11 * (dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11) +
            (1 / 4 : ℂ) * cdot2 gBp11 gBp11 - (1 / 4 : ℂ) * dzB11 ^ 2 := by ring
      _ = (dtBp22 - 2 * Complex.I * (ω₀ : ℂ) * Bp22) + (g : ℂ) * A22 +
            (1 / 2 : ℂ) * dzB11 * dzB11 +
            (1 / 2 : ℂ) * A11 * (dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11) +
            (1 / 4 : ℂ) * cdot2 gBp11 gBp11 - (1 / 4 : ℂ) * dzB11 ^ 2 := by rw [hlin]
      _ = ((dtBp22 - 2 * Complex.I * (ω₀ : ℂ) * Bp22) + (g : ℂ) * A22) -
            (-(1 / 2 : ℂ) * A11 * (dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11) -
              (1 / 4 : ℂ) * (cdot2 gBp11 gBp11 + dzB11 ^ 2)) := by ring
  have hdyn : ((dtBs22 - 2 * Complex.I * (ω₀ : ℂ) * Bs22) + (g : ℂ) * A22 = NB22) ↔
      ((dtBp22 - 2 * Complex.I * (ω₀ : ℂ) * Bp22) + (g : ℂ) * A22 =
        -(1 / 2 : ℂ) * A11 * (dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11) -
          (1 / 4 : ℂ) * (cdot2 gBp11 gBp11 + dzB11 ^ 2)) := by
    rw [← sub_eq_zero, hdyn_eq, sub_eq_zero]
  exact and_congr hkin hdyn

private lemma subharmonic_dyn_pointwise (ω₀ : ℝ) (A11 dtA11 dzB11 dtzB11 : ℂ)
    (gBp11 : Fin 2 → ℂ) (hlin : dtA11 - Complex.I * (ω₀ : ℂ) * A11 = dzB11) :
    (-(1 / 4 : ℝ) * cnormSq2 gBp11 + (1 / 4 : ℝ) * Complex.normSq dzB11) -
        ((1 / 2 : ℂ) * (star dtA11 * dzB11 + star A11 * dtzB11)).re =
      (-(1 / 2 : ℂ) * star A11 * (dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11) -
        (1 / 4 : ℂ) * ((cnormSq2 gBp11 : ℂ) + (Complex.normSq dzB11 : ℂ))).re := by
  have hdtA_star : star dtA11 = -Complex.I * (ω₀ : ℂ) * star A11 + star dzB11 := by
    have hdt : dtA11 = Complex.I * (ω₀ : ℂ) * A11 + dzB11 := by linear_combination hlin
    rw [hdt]; simp only [map_add, map_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  have hre_shift :
      ((1 / 2 : ℂ) * (star dtA11 * dzB11 + star A11 * dtzB11)).re =
        (1 / 2 : ℝ) * Complex.normSq dzB11 +
          ((1 / 2 : ℂ) * star A11 * (dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11)).re := by
    have hnsq : (Complex.normSq dzB11 : ℂ) = star dzB11 * dzB11 := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj]
    have heq : (1 / 2 : ℂ) * (star dtA11 * dzB11 + star A11 * dtzB11) =
        (((1 / 2 : ℝ) * Complex.normSq dzB11 : ℝ) : ℂ) +
          (1 / 2 : ℂ) * star A11 * (dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11) := by
      rw [hdtA_star]; push_cast; rw [hnsq]; ring
    rw [heq, Complex.add_re, Complex.ofReal_re]
  have hrhs :
      (-(1 / 2 : ℂ) * star A11 * (dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11) -
        (1 / 4 : ℂ) * ((cnormSq2 gBp11 : ℂ) + (Complex.normSq dzB11 : ℂ))).re =
      -((1 / 2 : ℂ) * star A11 * (dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11)).re -
        (1 / 4 : ℝ) * (cnormSq2 gBp11 + Complex.normSq dzB11) := by
    have heq : -(1 / 2 : ℂ) * star A11 * (dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11) -
          (1 / 4 : ℂ) * ((cnormSq2 gBp11 : ℂ) + (Complex.normSq dzB11 : ℂ)) =
        -((1 / 2 : ℂ) * star A11 * (dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11)) -
          (((1 / 4 : ℝ) * (cnormSq2 gBp11 + Complex.normSq dzB11) : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
  rw [hre_shift, hrhs]; ring

/-- **Broadband 2nd-order subharmonic equivalence (`eq:AB_20` ↔ repaired `eq:ABp_20`)**
(`sub:ceees_li21`, L2079–2105): using the genuine nonlocal subharmonic projection
`envTransform k₀ ω₀ 1 1 0` (`[·]_+^{[0]}`) for the CEEE forcing (`N_A^{(20)}`, `N_B^{(20)}`),
the time-differentiated shift `∂_t (B_{s,20} - B'_{20}) = [Re((1/2)(∂_t A_{11}^* ∂_z B_{11} +
A_{11}^* ∂_{tz} B_{11}))]_+^{[0]}` (justified by `hasDerivAt_envTransform_zero`), and the Li & Li
(2021) subharmonic RHSs. -/
theorem ceee_subharmonic_iff_li21 (k₀ : Vec2) (ω₀ g : ℝ) (x : Vec2) (t : ℝ)
    (A11 dtA11 dzB11 dtzB11 dzzB11 : Vec2 → ℂ)
    (A20 dtA20 dtBp20 dzBp20 dzB20_0 : Vec2 → ℂ)
    (gAp11 gBp11 : Vec2 → Fin 2 → ℂ)
    (hlin : ∀ y : Vec2, dtA11 y - Complex.I * (ω₀ : ℂ) * A11 y = dzB11 y)
    (hshift_int : Integrable (fun y : Vec2 ↦
      ((1 / 2 : ℂ) * (star (dtA11 y) * dzB11 y + star (A11 y) * dtzB11 y)).re))
    (hshift_F : Integrable (physFourier (fun y : Vec2 ↦
      (((1 / 2 : ℂ) * (star (dtA11 y) * dzB11 y + star (A11 y) * dtzB11 y)).re : ℂ))))
    (hNB_int : Integrable (fun y : Vec2 ↦
      -(1 / 4 : ℝ) * cnormSq2 (gBp11 y) + (1 / 4 : ℝ) * Complex.normSq (dzB11 y)))
    (hNB_F : Integrable (physFourier (fun y : Vec2 ↦
      ((-(1 / 4 : ℝ) * cnormSq2 (gBp11 y) +
        (1 / 4 : ℝ) * Complex.normSq (dzB11 y) : ℝ) : ℂ)))) :
    let dtBs20 := dtBp20 x + envTransform k₀ ω₀ 1 1 0 (fun y ↦
      (((1 / 2 : ℂ) * (star (dtA11 y) * dzB11 y + star (A11 y) * dtzB11 y)).re : ℂ)) t x
    let W20 := dzBp20 x - dzB20_0 x
    let NA20 := dzB20_0 x + envTransform k₀ ω₀ 1 1 0 (fun y ↦
      (((1 / 2 : ℂ) * star (A11 y) * dzzB11 y -
        (1 / 2 : ℂ) * cdot2 (fun l ↦ star (gAp11 y l)) (gBp11 y)).re : ℂ)) t x
    let NB20 := envTransform k₀ ω₀ 1 1 0 (fun y ↦
      ((-(1 / 4 : ℝ) * cnormSq2 (gBp11 y) +
        (1 / 4 : ℝ) * Complex.normSq (dzB11 y) : ℝ) : ℂ)) t x
    (dtA20 x - W20 = NA20 ∧ dtBs20 + (g : ℂ) * A20 x = NB20) ↔
    (dtA20 x - dzBp20 x = envTransform k₀ ω₀ 1 1 0 (fun y ↦
        (((1 / 2 : ℂ) * star (A11 y) * dzzB11 y -
          (1 / 2 : ℂ) * cdot2 (fun l ↦ star (gAp11 y l)) (gBp11 y)).re : ℂ)) t x ∧
      dtBp20 x + (g : ℂ) * A20 x = envTransform k₀ ω₀ 1 1 0 (fun y ↦
        ((-(1 / 2 : ℂ) * star (A11 y) * (dtzB11 y - Complex.I * (ω₀ : ℂ) * dzB11 y) -
          (1 / 4 : ℂ) * ((cnormSq2 (gBp11 y) : ℂ) +
            (Complex.normSq (dzB11 y) : ℂ))).re : ℂ)) t x) := by
  intro dtBs20 W20 NA20 NB20
  have hkin : (dtA20 x - W20 = NA20) ↔
      (dtA20 x - dzBp20 x = envTransform k₀ ω₀ 1 1 0 (fun y ↦
        (((1 / 2 : ℂ) * star (A11 y) * dzzB11 y -
          (1 / 2 : ℂ) * cdot2 (fun l ↦ star (gAp11 y l)) (gBp11 y)).re : ℂ)) t x) := by
    dsimp only [W20, NA20]; constructor <;> intro h <;> linear_combination h
  have hsub_fn :
      (fun y : Vec2 ↦
        ((-(1 / 2 : ℂ) * star (A11 y) * (dtzB11 y - Complex.I * (ω₀ : ℂ) * dzB11 y) -
          (1 / 4 : ℂ) * ((cnormSq2 (gBp11 y) : ℂ) +
            (Complex.normSq (dzB11 y) : ℂ))).re : ℂ)) =
      fun y ↦
        ((-(1 / 4 : ℝ) * cnormSq2 (gBp11 y) +
          (1 / 4 : ℝ) * Complex.normSq (dzB11 y) : ℝ) : ℂ) -
        (((1 / 2 : ℂ) * (star (dtA11 y) * dzB11 y + star (A11 y) * dtzB11 y)).re : ℂ) := by
    ext y
    rw [← Complex.ofReal_sub,
      subharmonic_dyn_pointwise ω₀ (A11 y) (dtA11 y) (dzB11 y) (dtzB11 y) (gBp11 y) (hlin y)]
  have hlin_env :
      envTransform k₀ ω₀ 1 1 0 (fun y ↦
        ((-(1 / 2 : ℂ) * star (A11 y) * (dtzB11 y - Complex.I * (ω₀ : ℂ) * dzB11 y) -
          (1 / 4 : ℂ) * ((cnormSq2 (gBp11 y) : ℂ) +
            (Complex.normSq (dzB11 y) : ℂ))).re : ℂ)) t x =
      NB20 - envTransform k₀ ω₀ 1 1 0 (fun y ↦
        (((1 / 2 : ℂ) * (star (dtA11 y) * dzB11 y + star (A11 y) * dtzB11 y)).re : ℂ)) t x := by
    rw [hsub_fn]
    exact envTransform_zero_sub k₀ ω₀ 1 1 hNB_int.ofReal hshift_int.ofReal hNB_F hshift_F t x
  have hdyn : (dtBs20 + (g : ℂ) * A20 x = NB20) ↔
      (dtBp20 x + (g : ℂ) * A20 x = envTransform k₀ ω₀ 1 1 0 (fun y ↦
        ((-(1 / 2 : ℂ) * star (A11 y) * (dtzB11 y - Complex.I * (ω₀ : ℂ) * dzB11 y) -
          (1 / 4 : ℂ) * ((cnormSq2 (gBp11 y) : ℂ) +
            (Complex.normSq (dzB11 y) : ℂ))).re : ℂ)) t x) := by
    rw [hlin_env]; dsimp only [dtBs20]
    constructor <;> intro h <;> linear_combination h
  exact and_congr hkin hdyn

private lemma re_mul_eq_half_sum_bb (u v : ℂ) :
    u.re * v.re = ((1 / 2 : ℂ) * u * v + (1 / 2 : ℂ) * star u * v).re := by
  rw [Complex.add_re]
  simp only [Complex.mul_re, Complex.mul_im, RCLike.star_def, Complex.conj_re, Complex.conj_im]
  norm_num; ring

private lemma re_sq_eq_half_sum_bb (u : ℂ) :
    u.re ^ 2 = ((1 / 2 : ℂ) * u ^ 2 + (1 / 2 : ℂ) * star u * u).re := by
  rw [sq, re_mul_eq_half_sum_bb u u]; congr 1; ring

/-- **End-to-end reconstruction of 2nd-order still-water BCs from the 2nd-order CEEEs**
(`sub:ceees_li21`, L2107–2119): from the superharmonic (`eq:AB_22`) and nonlocal subharmonic
(`eq:AB_20`, using `envTransform k₀ ω₀ 1 1 0`) broadband CEEEs, recovers the repaired real-space
2nd-order still-water boundary conditions (`eq:bc_sf_prime`a,b) via `ceee_superharmonic_iff_li21`,
`ceee_subharmonic_iff_li21`, and `envTransform_reconstruct_re`. -/
theorem li21_reconstruct_bc_sf_prime
    {k₀ : Vec2} (hk₀ : k₀ ≠ 0) (ω₀ g : ℝ) (x : Vec2) (t : ℝ)
    (A11 dtA11 dzB11 dtzB11 dzzB11 : Vec2 → ℂ)
    (A22 dtA22 Bp22 dtBp22 dzBp22 dzB22_0 : Vec2 → ℂ)
    (A20 dtA20 dtBp20 dzBp20 dzB20_0 : Vec2 → ℂ)
    (gAp11 gBp11 : Vec2 → Fin 2 → ℂ)
    (hlin : ∀ y : Vec2, dtA11 y - Complex.I * (ω₀ : ℂ) * A11 y = dzB11 y)
    (hNA20_cont : Continuous (fun y : Vec2 ↦
      ((1 / 2 : ℂ) * star (A11 y) * dzzB11 y -
        (1 / 2 : ℂ) * cdot2 (fun l ↦ star (gAp11 y l)) (gBp11 y)).re))
    (hNA20_int : Integrable (fun y : Vec2 ↦
      ((1 / 2 : ℂ) * star (A11 y) * dzzB11 y -
        (1 / 2 : ℂ) * cdot2 (fun l ↦ star (gAp11 y l)) (gBp11 y)).re))
    (hNA20_F : Integrable (physFourier (fun y : Vec2 ↦
      (((1 / 2 : ℂ) * star (A11 y) * dzzB11 y -
        (1 / 2 : ℂ) * cdot2 (fun l ↦ star (gAp11 y l)) (gBp11 y)).re : ℂ))))
    (hshift_cont : Continuous (fun y : Vec2 ↦
      ((1 / 2 : ℂ) * (star (dtA11 y) * dzB11 y + star (A11 y) * dtzB11 y)).re))
    (hshift_int : Integrable (fun y : Vec2 ↦
      ((1 / 2 : ℂ) * (star (dtA11 y) * dzB11 y + star (A11 y) * dtzB11 y)).re))
    (hshift_F : Integrable (physFourier (fun y : Vec2 ↦
      (((1 / 2 : ℂ) * (star (dtA11 y) * dzB11 y + star (A11 y) * dtzB11 y)).re : ℂ))))
    (hNB_cont : Continuous (fun y : Vec2 ↦
      -(1 / 4 : ℝ) * cnormSq2 (gBp11 y) + (1 / 4 : ℝ) * Complex.normSq (dzB11 y)))
    (hNB_int : Integrable (fun y : Vec2 ↦
      -(1 / 4 : ℝ) * cnormSq2 (gBp11 y) + (1 / 4 : ℝ) * Complex.normSq (dzB11 y)))
    (hNB_F : Integrable (physFourier (fun y : Vec2 ↦
      ((-(1 / 4 : ℝ) * cnormSq2 (gBp11 y) +
        (1 / 4 : ℝ) * Complex.normSq (dzB11 y) : ℝ) : ℂ))))
    (h22_kin : (dtA22 x - 2 * Complex.I * (ω₀ : ℂ) * A22 x) - (dzBp22 x - dzB22_0 x) =
      dzB22_0 x + (1 / 2 : ℂ) * A11 x * dzzB11 x - (1 / 2 : ℂ) * cdot2 (gAp11 x) (gBp11 x))
    (h22_dyn : (dtBp22 x + (1 / 2 : ℂ) * (dtA11 x * dzB11 x + A11 x * dtzB11 x) -
        2 * Complex.I * (ω₀ : ℂ) * (Bp22 x + (1 / 2 : ℂ) * A11 x * dzB11 x)) +
        (g : ℂ) * A22 x =
      -(1 / 4 : ℂ) * cdot2 (gBp11 x) (gBp11 x) + (1 / 4 : ℂ) * dzB11 x ^ 2)
    (h20_kin : dtA20 x - (dzBp20 x - dzB20_0 x) =
      dzB20_0 x + envTransform k₀ ω₀ 1 1 0 (fun y ↦
        (((1 / 2 : ℂ) * star (A11 y) * dzzB11 y -
          (1 / 2 : ℂ) * cdot2 (fun l ↦ star (gAp11 y l)) (gBp11 y)).re : ℂ)) t x)
    (h20_dyn : dtBp20 x + envTransform k₀ ω₀ 1 1 0 (fun y ↦
          (((1 / 2 : ℂ) * (star (dtA11 y) * dzB11 y + star (A11 y) * dtzB11 y)).re : ℂ)) t x +
        (g : ℂ) * A20 x =
      envTransform k₀ ω₀ 1 1 0 (fun y ↦
        ((-(1 / 4 : ℝ) * cnormSq2 (gBp11 y) +
          (1 / 4 : ℝ) * Complex.normSq (dzB11 y) : ℝ) : ℂ)) t x) :
    let Ξ := carrierPhase k₀ ω₀ 1 1 x t
    let dtζ2 := (dtA22 x * Ξ ^ 2 - 2 * Complex.I * (ω₀ : ℂ) * A22 x * Ξ ^ 2 + dtA20 x).re
    let dzΦ2 := (dzBp22 x * Ξ ^ 2 + dzBp20 x).re
    let dtΦ2 := (dtBp22 x * Ξ ^ 2 - 2 * Complex.I * (ω₀ : ℂ) * Bp22 x * Ξ ^ 2 + dtBp20 x).re
    let ζ2 := (A22 x * Ξ ^ 2 + A20 x).re
    let ζ1 := (A11 x * Ξ).re
    let dzzΦ1 := (dzzB11 x * Ξ).re
    let dtzΦ1 := ((dtzB11 x - Complex.I * (ω₀ : ℂ) * dzB11 x) * Ξ).re
    let gradζ1 : Fin 2 → ℝ := fun l ↦ (gAp11 x l * Ξ).re
    let gradΦ1 : Fin 2 → ℝ := fun l ↦ (gBp11 x l * Ξ).re
    let dzΦ1 := (dzB11 x * Ξ).re
    dtζ2 - dzΦ2 = ζ1 * dzzΦ1 - (gradζ1 0 * gradΦ1 0 + gradζ1 1 * gradΦ1 1) ∧
    dtΦ2 + g * ζ2 = -ζ1 * dtzΦ1 - (1 / 2 : ℝ) * (gradΦ1 0 ^ 2 + gradΦ1 1 ^ 2 + dzΦ1 ^ 2) := by
  intro Ξ dtζ2 dzΦ2 dtΦ2 ζ2 ζ1 dzzΦ1 dtzΦ1 gradζ1 gradΦ1 dzΦ1
  have h22 := (ceee_superharmonic_iff_li21 ω₀ g (A11 x) (dtA11 x) (dzB11 x) (dtzB11 x) (dzzB11 x)
    (A22 x) (dtA22 x) (Bp22 x) (dtBp22 x) (dzBp22 x) (dzB22_0 x) (gAp11 x) (gBp11 x)
    (hlin x)).mp ⟨h22_kin, h22_dyn⟩
  have h20 := (ceee_subharmonic_iff_li21 k₀ ω₀ g x t A11 dtA11 dzB11 dtzB11 dzzB11
    A20 dtA20 dtBp20 dzBp20 dzB20_0 gAp11 gBp11 hlin hshift_int hshift_F hNB_int hNB_F).mp
    ⟨h20_kin, h20_dyn⟩
  have hΞ : Ξ * star Ξ = 1 := carrierPhase_mul_star k₀ ω₀ 1 1 x t
  have h20_kin_re : (dtA20 x - dzBp20 x).re =
      ((1 / 2 : ℂ) * star (A11 x) * dzzB11 x -
        (1 / 2 : ℂ) * cdot2 (fun l ↦ star (gAp11 x l)) (gBp11 x)).re := by
    have hrec := envTransform_reconstruct_re hk₀ ω₀ 1 1 0 hNA20_cont hNA20_int hNA20_F t x
    rw [pow_zero, mul_one] at hrec
    rw [h20.1, hrec]
  have hNB_li21_eq :
      (fun y : Vec2 ↦
        (-(1 / 2 : ℂ) * star (A11 y) * (dtzB11 y - Complex.I * (ω₀ : ℂ) * dzB11 y) -
          (1 / 4 : ℂ) * ((cnormSq2 (gBp11 y) : ℂ) + (Complex.normSq (dzB11 y) : ℂ))).re) =
      fun y ↦
        (-(1 / 4 : ℝ) * cnormSq2 (gBp11 y) + (1 / 4 : ℝ) * Complex.normSq (dzB11 y)) -
          ((1 / 2 : ℂ) * (star (dtA11 y) * dzB11 y + star (A11 y) * dtzB11 y)).re := by
    ext y
    exact (subharmonic_dyn_pointwise ω₀ (A11 y) (dtA11 y) (dzB11 y) (dtzB11 y)
      (gBp11 y) (hlin y)).symm
  have hNB_li21_cont : Continuous (fun y : Vec2 ↦
      (-(1 / 2 : ℂ) * star (A11 y) * (dtzB11 y - Complex.I * (ω₀ : ℂ) * dzB11 y) -
        (1 / 4 : ℂ) * ((cnormSq2 (gBp11 y) : ℂ) + (Complex.normSq (dzB11 y) : ℂ))).re) := by
    rw [hNB_li21_eq]; exact hNB_cont.sub hshift_cont
  have hNB_li21_int : Integrable (fun y : Vec2 ↦
      (-(1 / 2 : ℂ) * star (A11 y) * (dtzB11 y - Complex.I * (ω₀ : ℂ) * dzB11 y) -
        (1 / 4 : ℂ) * ((cnormSq2 (gBp11 y) : ℂ) + (Complex.normSq (dzB11 y) : ℂ))).re) := by
    rw [hNB_li21_eq]; exact hNB_int.sub hshift_int
  have hNB_li21_F : Integrable (physFourier (fun y : Vec2 ↦
      ((-(1 / 2 : ℂ) * star (A11 y) * (dtzB11 y - Complex.I * (ω₀ : ℂ) * dzB11 y) -
        (1 / 4 : ℂ) * ((cnormSq2 (gBp11 y) : ℂ) + (Complex.normSq (dzB11 y) : ℂ))).re : ℂ))) := by
    have hfun : physFourier (fun y : Vec2 ↦
        ((-(1 / 2 : ℂ) * star (A11 y) * (dtzB11 y - Complex.I * (ω₀ : ℂ) * dzB11 y) -
          (1 / 4 : ℂ) * ((cnormSq2 (gBp11 y) : ℂ) + (Complex.normSq (dzB11 y) : ℂ))).re : ℂ)) =
        fun k ↦ physFourier (fun y : Vec2 ↦
            ((-(1 / 4 : ℝ) * cnormSq2 (gBp11 y) +
              (1 / 4 : ℝ) * Complex.normSq (dzB11 y) : ℝ) : ℂ)) k -
          physFourier (fun y : Vec2 ↦
            (((1 / 2 : ℂ) * (star (dtA11 y) * dzB11 y + star (A11 y) * dtzB11 y)).re : ℂ)) k := by
      ext k
      have hcast : (fun y : Vec2 ↦
          ((-(1 / 2 : ℂ) * star (A11 y) * (dtzB11 y - Complex.I * (ω₀ : ℂ) * dzB11 y) -
            (1 / 4 : ℂ) * ((cnormSq2 (gBp11 y) : ℂ) + (Complex.normSq (dzB11 y) : ℂ))).re : ℂ)) =
          fun y ↦
            ((-(1 / 4 : ℝ) * cnormSq2 (gBp11 y) +
              (1 / 4 : ℝ) * Complex.normSq (dzB11 y) : ℝ) : ℂ) -
            (((1 / 2 : ℂ) * (star (dtA11 y) * dzB11 y + star (A11 y) * dtzB11 y)).re : ℂ) := by
        ext y
        rw [← Complex.ofReal_sub,
          subharmonic_dyn_pointwise ω₀ (A11 y) (dtA11 y) (dzB11 y) (dtzB11 y) (gBp11 y) (hlin y)]
      rw [hcast]
      exact physFourier_sub hNB_int.ofReal hshift_int.ofReal k
    rw [hfun]; exact hNB_F.sub hshift_F
  have h20_dyn_re : (dtBp20 x + (g : ℂ) * A20 x).re =
      (-(1 / 2 : ℂ) * star (A11 x) * (dtzB11 x - Complex.I * (ω₀ : ℂ) * dzB11 x) -
        (1 / 4 : ℂ) * ((cnormSq2 (gBp11 x) : ℂ) + (Complex.normSq (dzB11 x) : ℂ))).re := by
    have hrec := envTransform_reconstruct_re hk₀ ω₀ 1 1 0 hNB_li21_cont hNB_li21_int hNB_li21_F t x
    rw [pow_zero, mul_one] at hrec
    rw [h20.2, hrec]
  constructor
  · have h22k : ((dtA22 x * Ξ ^ 2 - 2 * Complex.I * (ω₀ : ℂ) * A22 x * Ξ ^ 2) -
        dzBp22 x * Ξ ^ 2).re =
        ((1 / 2 : ℂ) * (A11 x * Ξ) * (dzzB11 x * Ξ) -
          (1 / 2 : ℂ) * ((gAp11 x 0 * Ξ) * (gBp11 x 0 * Ξ) +
            (gAp11 x 1 * Ξ) * (gBp11 x 1 * Ξ))).re := by
      have heq : (dtA22 x * Ξ ^ 2 - 2 * Complex.I * (ω₀ : ℂ) * A22 x * Ξ ^ 2) -
          dzBp22 x * Ξ ^ 2 =
          ((dtA22 x - 2 * Complex.I * (ω₀ : ℂ) * A22 x) - dzBp22 x) * Ξ ^ 2 := by ring
      rw [heq, h22.1, cdot2_apply]; congr 1; ring
    have h20k : (dtA20 x - dzBp20 x).re =
        ((1 / 2 : ℂ) * star (A11 x * Ξ) * (dzzB11 x * Ξ) -
          (1 / 2 : ℂ) * (star (gAp11 x 0 * Ξ) * (gBp11 x 0 * Ξ) +
            star (gAp11 x 1 * Ξ) * (gBp11 x 1 * Ξ))).re := by
      rw [h20_kin_re, cdot2_apply]; congr 1; simp only [star_mul']
      calc (1 / 2 : ℂ) * star (A11 x) * dzzB11 x -
            (1 / 2 : ℂ) * (star (gAp11 x 0) * gBp11 x 0 + star (gAp11 x 1) * gBp11 x 1)
          = ((1 / 2 : ℂ) * star (A11 x) * dzzB11 x -
              (1 / 2 : ℂ) * (star (gAp11 x 0) * gBp11 x 0 + star (gAp11 x 1) * gBp11 x 1)) *
              (Ξ * star Ξ) := by rw [hΞ, mul_one]
        _ = (1 / 2 : ℂ) * (star (A11 x) * star Ξ) * (dzzB11 x * Ξ) -
              (1 / 2 : ℂ) * ((star (gAp11 x 0) * star Ξ) * (gBp11 x 0 * Ξ) +
                (star (gAp11 x 1) * star Ξ) * (gBp11 x 1 * Ξ)) := by ring
    dsimp only [dtζ2, dzΦ2, ζ1, dzzΦ1, gradζ1, gradΦ1]
    have hsub : (dtA22 x * Ξ ^ 2 - 2 * Complex.I * (ω₀ : ℂ) * A22 x * Ξ ^ 2 + dtA20 x).re -
        (dzBp22 x * Ξ ^ 2 + dzBp20 x).re =
        ((dtA22 x * Ξ ^ 2 - 2 * Complex.I * (ω₀ : ℂ) * A22 x * Ξ ^ 2) - dzBp22 x * Ξ ^ 2).re +
          (dtA20 x - dzBp20 x).re := by simp only [Complex.add_re, Complex.sub_re]; ring
    rw [hsub, h22k, h20k, re_mul_eq_half_sum_bb (A11 x * Ξ) (dzzB11 x * Ξ),
      re_mul_eq_half_sum_bb (gAp11 x 0 * Ξ) (gBp11 x 0 * Ξ),
      re_mul_eq_half_sum_bb (gAp11 x 1 * Ξ) (gBp11 x 1 * Ξ)]
    repeat rw [← Complex.add_re]
    repeat rw [← Complex.sub_re]
    congr 1; ring
  · have h22d : ((dtBp22 x * Ξ ^ 2 - 2 * Complex.I * (ω₀ : ℂ) * Bp22 x * Ξ ^ 2) +
        (g : ℂ) * (A22 x * Ξ ^ 2)).re =
        (-(1 / 2 : ℂ) * (A11 x * Ξ) * ((dtzB11 x - Complex.I * (ω₀ : ℂ) * dzB11 x) * Ξ) -
          (1 / 4 : ℂ) * ((gBp11 x 0 * Ξ) ^ 2 + (gBp11 x 1 * Ξ) ^ 2 + (dzB11 x * Ξ) ^ 2)).re := by
      have heq : (dtBp22 x * Ξ ^ 2 - 2 * Complex.I * (ω₀ : ℂ) * Bp22 x * Ξ ^ 2) +
          (g : ℂ) * (A22 x * Ξ ^ 2) =
          ((dtBp22 x - 2 * Complex.I * (ω₀ : ℂ) * Bp22 x) + (g : ℂ) * A22 x) * Ξ ^ 2 := by ring
      rw [heq, h22.2, cdot2_apply]; congr 1; ring
    have h20d : (dtBp20 x + (g : ℂ) * A20 x).re =
        (-(1 / 2 : ℂ) * star (A11 x * Ξ) * ((dtzB11 x - Complex.I * (ω₀ : ℂ) * dzB11 x) * Ξ) -
          (1 / 4 : ℂ) * (star (gBp11 x 0 * Ξ) * (gBp11 x 0 * Ξ) +
            star (gBp11 x 1 * Ξ) * (gBp11 x 1 * Ξ) +
            star (dzB11 x * Ξ) * (dzB11 x * Ξ))).re := by
      rw [h20_dyn_re, cnormSq2_apply]; congr 1
      have hnsq : ∀ w : ℂ, (Complex.normSq w : ℂ) = star w * w := fun w ↦ by
        rw [mul_comm, RCLike.star_def, Complex.mul_conj]
      rw [Complex.ofReal_add, hnsq (gBp11 x 0), hnsq (gBp11 x 1), hnsq (dzB11 x)]
      simp only [star_mul']
      calc -(1 / 2 : ℂ) * star (A11 x) * (dtzB11 x - Complex.I * (ω₀ : ℂ) * dzB11 x) -
            (1 / 4 : ℂ) * (star (gBp11 x 0) * gBp11 x 0 + star (gBp11 x 1) * gBp11 x 1 +
              star (dzB11 x) * dzB11 x)
          = (-(1 / 2 : ℂ) * star (A11 x) * (dtzB11 x - Complex.I * (ω₀ : ℂ) * dzB11 x) -
              (1 / 4 : ℂ) * (star (gBp11 x 0) * gBp11 x 0 + star (gBp11 x 1) * gBp11 x 1 +
                star (dzB11 x) * dzB11 x)) * (Ξ * star Ξ) := by rw [hΞ, mul_one]
        _ = -(1 / 2 : ℂ) * (star (A11 x) * star Ξ) *
              ((dtzB11 x - Complex.I * (ω₀ : ℂ) * dzB11 x) * Ξ) -
              (1 / 4 : ℂ) * ((star (gBp11 x 0) * star Ξ) * (gBp11 x 0 * Ξ) +
                (star (gBp11 x 1) * star Ξ) * (gBp11 x 1 * Ξ) +
                (star (dzB11 x) * star Ξ) * (dzB11 x * Ξ)) := by ring
    dsimp only [dtΦ2, ζ2, ζ1, dtzΦ1, gradΦ1, dzΦ1]
    have hlhs : (dtBp22 x * Ξ ^ 2 - 2 * Complex.I * (ω₀ : ℂ) * Bp22 x * Ξ ^ 2 + dtBp20 x).re +
        g * (A22 x * Ξ ^ 2 + A20 x).re =
        ((dtBp22 x * Ξ ^ 2 - 2 * Complex.I * (ω₀ : ℂ) * Bp22 x * Ξ ^ 2) +
          (g : ℂ) * (A22 x * Ξ ^ 2)).re + (dtBp20 x + (g : ℂ) * A20 x).re := by
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]; ring
    rw [hlhs, h22d, h20d, neg_mul (A11 x * Ξ).re,
      re_mul_eq_half_sum_bb (A11 x * Ξ) ((dtzB11 x - Complex.I * (ω₀ : ℂ) * dzB11 x) * Ξ),
      re_sq_eq_half_sum_bb (gBp11 x 0 * Ξ), re_sq_eq_half_sum_bb (gBp11 x 1 * Ξ),
      re_sq_eq_half_sum_bb (dzB11 x * Ξ)]
    have hhalf : ∀ w : ℂ, (1 / 2 : ℝ) * w.re = ((1 / 2 : ℂ) * w).re := fun w ↦ by
      simp [Complex.mul_re]
    repeat rw [← Complex.add_re]
    rw [hhalf, ← Complex.neg_re, ← Complex.sub_re]
    congr 1; ring

/-! ### Section 6.2: HOS Method Comparison & Computational Complexity (`sub:hoscomp`) -/

/-- Focused wave-group carrier-free phase factor `E(x, t) = exp(i(k(x - x_f) - ω_g(t - t_f) + θ_f))`
(`eq:zetapsi_jons`, L2169–2170). -/
noncomputable def jonswapPhase (k x xf ωg t tf θf : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((k * (x - xf) - ωg * (t - tf) + θf : ℝ) : ℂ))

theorem jonswapPhase_eq (k x xf ωg t tf θf : ℝ) :
    jonswapPhase k x xf ωg t tf θf =
      Complex.exp (Complex.I * ((k * (x - xf) - ωg * (t - tf) + θf : ℝ) : ℂ)) := by rfl

/-- Repaired focused wave-group envelope phase factor `E_c(x, t) = exp(i((k - k_p) x - k x_f
- ω_g(t - t_f) + ω_p t + θ_f))` (`eq:ABs_jons` repaired, L2184). -/
noncomputable def jonswapEnvPhase (k kp x xf ωg ωp t tf θf : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((k - kp) * x - k * xf - ωg * (t - tf) + ωp * t + θf : ℝ) : ℂ))

theorem jonswapEnvPhase_eq (k kp x xf ωg ωp t tf θf : ℝ) :
    jonswapEnvPhase k kp x xf ωg ωp t tf θf =
      Complex.exp (Complex.I *
        (((k - kp) * x - k * xf - ωg * (t - tf) + ωp * t + θf : ℝ) : ℂ)) := by rfl

/-- Literal L2184 `E_c(x, t) = exp(i((k - k_p)(x - x_f) - ω_g(t - t_f) + ω_p t + θ_f))`, which
retains an uncancelled phase offset `exp(i k_p x_f)` against `exp(i(k_p x - ω_p t))`. -/
noncomputable def jonswapEnvPhase_L2184_literal (k kp x xf ωg ωp t tf θf : ℝ) : ℂ :=
  Complex.exp (Complex.I *
    (((k - kp) * (x - xf) - ωg * (t - tf) + ωp * t + θf : ℝ) : ℂ))

theorem jonswapEnvPhase_L2184_literal_eq (k kp x xf ωg ωp t tf θf : ℝ) :
    jonswapEnvPhase_L2184_literal k kp x xf ωg ωp t tf θf =
      Complex.exp (Complex.I *
        (((k - kp) * (x - xf) - ωg * (t - tf) + ωp * t + θf : ℝ) : ℂ)) := by rfl

/-- **Consistency of JONSWAP HOS initial data (`eq:zetapsi_jons`) and CEEE envelopes
(`eq:ABs_jons` repaired)** (`sub:num_nonlinear`, L2160–2187). -/
theorem jonswap_zeta_psi_consistent (amp k : ℝ → ℝ) (Ap g kp ωp x xf t tf θf : ℝ) :
    let e0 : Vec2 := EuclideanSpace.single 0 (1 : ℝ)
    let Ξ : ℂ := carrierPhase (kp • e0) ωp 1 1 (x • e0) t
    let ζ : ℝ := ((Ap : ℂ) * ∫ ωg : ℝ, (amp ωg : ℂ) * jonswapPhase (k ωg) x xf ωg t tf θf).re
    let ψ : ℝ := ((Ap : ℂ) * ∫ ωg : ℝ,
      (-Complex.I * (g : ℂ) / (ωg : ℂ)) * (amp ωg : ℂ) *
        jonswapPhase (k ωg) x xf ωg t tf θf).re
    let A : ℂ := (Ap : ℂ) * ∫ ωg : ℝ,
      (amp ωg : ℂ) * jonswapEnvPhase (k ωg) kp x xf ωg ωp t tf θf
    let Bs : ℂ := (Ap : ℂ) * ∫ ωg : ℝ,
      (-Complex.I * (g : ℂ) / (ωg : ℂ)) * (amp ωg : ℂ) *
        jonswapEnvPhase (k ωg) kp x xf ωg ωp t tf θf
    ζ = (A * Ξ).re ∧ ψ = (Bs * Ξ).re := by
  intro e0 Ξ ζ ψ A Bs
  have he0_norm : ⟪kp • e0, x • e0⟫_ℝ = kp * x := by
    rw [inner_smul_left, inner_smul_right]; simp [e0]
  have hphase : ∀ ωg : ℝ,
      jonswapEnvPhase (k ωg) kp x xf ωg ωp t tf θf * Ξ =
        jonswapPhase (k ωg) x xf ωg t tf θf := fun ωg ↦ by
    dsimp only [Ξ]
    rw [jonswapEnvPhase_eq, carrierPhase_apply, jonswapPhase_eq, ← Complex.exp_add]
    congr 1; rw [he0_norm]; push_cast; ring
  constructor
  · dsimp only [ζ, A]
    have hAΞ : ((Ap : ℂ) * ∫ ωg : ℝ,
        (amp ωg : ℂ) * jonswapEnvPhase (k ωg) kp x xf ωg ωp t tf θf) * Ξ =
        (Ap : ℂ) * ∫ ωg : ℝ, (amp ωg : ℂ) * jonswapPhase (k ωg) x xf ωg t tf θf := by
      rw [mul_assoc, ← integral_mul_const]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun ωg ↦ ?_)
      dsimp only; rw [mul_assoc, hphase ωg]
    rw [hAΞ]
  · dsimp only [ψ, Bs]
    have hBsΞ : ((Ap : ℂ) * ∫ ωg : ℝ,
        (-Complex.I * (g : ℂ) / (ωg : ℂ)) * (amp ωg : ℂ) *
          jonswapEnvPhase (k ωg) kp x xf ωg ωp t tf θf) * Ξ =
        (Ap : ℂ) * ∫ ωg : ℝ,
          (-Complex.I * (g : ℂ) / (ωg : ℂ)) * (amp ωg : ℂ) *
            jonswapPhase (k ωg) x xf ωg t tf θf := by
      rw [mul_assoc, ← integral_mul_const]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun ωg ↦ ?_)
      dsimp only; rw [mul_assoc, hphase ωg]
    rw [hBsΞ]

/-- **Erratum L2184 (`eq:ABs_jons`) disproof**: the literal `E_c` phase in L2184 retains an
uncancelled phase offset `exp(i k_p x_f)` relative to `exp(i(k_p x - ω_p t))`. -/
theorem erratum_jonswap_Ec_phase_L2184_false :
    let k : ℝ := 1
    let kp : ℝ := 1
    let x : ℝ := 0
    let xf : ℝ := Real.pi
    let ωg : ℝ := 1
    let ωp : ℝ := 1
    let t : ℝ := 0
    let tf : ℝ := 0
    let θf : ℝ := 0
    let e0 : Vec2 := EuclideanSpace.single 0 (1 : ℝ)
    let Ξ : ℂ := carrierPhase (kp • e0) ωp 1 1 (x • e0) t
    (jonswapEnvPhase_L2184_literal k kp x xf ωg ωp t tf θf * Ξ).re ≠
      (jonswapPhase k x xf ωg t tf θf).re := by
  intro k kp x xf ωg ωp t tf θf e0 Ξ
  have he0 : ⟪kp • e0, x • e0⟫_ℝ = 0 := by simp [e0, x]
  have hlhs : (jonswapEnvPhase_L2184_literal k kp x xf ωg ωp t tf θf * Ξ).re = 1 := by
    dsimp only [Ξ]
    rw [jonswapEnvPhase_L2184_literal_eq, carrierPhase_apply, ← Complex.exp_add, he0]
    simp [k, kp, x, xf, ωg, ωp, t, tf, θf]
  have hrhs : (jonswapPhase k x xf ωg t tf θf).re = -1 := by
    rw [jonswapPhase_eq]
    have harg : Complex.I * ((k * (x - xf) - ωg * (t - tf) + θf : ℝ) : ℂ) =
        -(Real.pi * Complex.I) := by
      simp only [k, x, xf, ωg, t, tf, θf]; push_cast; ring
    rw [harg, Complex.exp_neg_pi_mul_I]; simp
  rw [hlhs, hrhs]; norm_num

/-- Dimensionless time interval `ε_t = f_s Δt_n` (`sub:comp`, L2224). -/
noncomputable def epsT (fs dtn : ℝ) : ℝ := fs * dtn

/-- Dimensionless frequency bandwidth `ε_f = (f_s - β M f₀) / f_s` (`sub:comp`, L2225). -/
noncomputable def epsF (fs β M f0 : ℝ) : ℝ := (fs - β * (M : ℝ) * f0) / fs

theorem epsF_eq (fs β M f0 : ℝ) : epsF fs β M f0 = (fs - β * (M : ℝ) * f0) / fs := by rfl

/-- Dimensionless wavenumber bandwidth `ε_k = (k_s - α M k₀) / k_s` (`sub:comp`, L2227). -/
noncomputable def epsK (ks α M k0 : ℝ) : ℝ := (ks - α * (M : ℝ) * k0) / ks

theorem epsK_eq (ks α M k0 : ℝ) : epsK ks α M k0 = (ks - α * (M : ℝ) * k0) / ks := by rfl

/-- `ε_f = 1 - β M f₀ / f_s` for `f_s ≠ 0` (`sub:comp`, L2225). -/
theorem epsF_eq_one_sub {fs : ℝ} (hfs : fs ≠ 0) (β : ℝ) (M : ℕ) (f0 : ℝ) :
    epsF fs β M f0 = 1 - β * (M : ℝ) * f0 / fs := by
  rw [epsF_eq]; field_simp [hfs]

/-- `ε_k = 1 - α M k₀ / k_s` for `k_s ≠ 0` (`sub:comp`, L2227). -/
theorem epsK_eq_one_sub {ks : ℝ} (hks : ks ≠ 0) (α : ℝ) (M : ℕ) (k0 : ℝ) :
    epsK ks α M k0 = 1 - α * (M : ℝ) * k0 / ks := by
  rw [epsK_eq]; field_simp [hks]

/-- Resolution wavenumber `k_s = M α k₀ / (1 - ε_k)` (`tab:comp` caption, L2239). -/
theorem ks_eq_div_one_sub_epsK {ks α k0 : ℝ} (hks : ks ≠ 0) (M : ℕ)
    (heps : epsK ks α M k0 ≠ 1) :
    ks = (M : ℝ) * α * k0 / (1 - epsK ks α M k0) := by
  rw [epsK_eq_one_sub hks] at heps ⊢
  have h1 : α * (M : ℝ) * k0 / ks ≠ 0 := fun h0 ↦ heps (by rw [h0, sub_zero])
  have hM0 : (M : ℝ) ≠ 0 := fun h ↦ h1 (by simp [h])
  have hα0 : α ≠ 0 := fun h ↦ h1 (by simp [h])
  have hk00 : k0 ≠ 0 := fun h ↦ h1 (by simp [h])
  field_simp [hks, hM0, hα0, hk00]; ring

/-- Unit-interval bound `ε_f ∈ [0, 1]` when `0 < f_s` and `0 ≤ β M f₀ ≤ f_s` (`sub:comp`,
L2231). -/
theorem epsF_mem_Icc {fs β f0 : ℝ} (hfs : 0 < fs) (hβ : 0 ≤ β) (hf0 : 0 ≤ f0) (M : ℕ)
    (hle : β * (M : ℝ) * f0 ≤ fs) :
    epsF fs β M f0 ∈ Set.Icc 0 1 := by
  rw [epsF_eq, Set.mem_Icc]
  refine ⟨div_nonneg (sub_nonneg.mpr hle) hfs.le, (div_le_one hfs).mpr ?_⟩
  have hnn : 0 ≤ β * (M : ℝ) * f0 := by positivity
  linarith

/-- Unit-interval bound `ε_k ∈ [0, 1]` when `0 < k_s` and `0 ≤ α M k₀ ≤ k_s` (`sub:comp`,
L2231). -/
theorem epsK_mem_Icc {ks α k0 : ℝ} (hks : 0 < ks) (hα : 0 ≤ α) (hk0 : 0 ≤ k0) (M : ℕ)
    (hle : α * (M : ℝ) * k0 ≤ ks) :
    epsK ks α M k0 ∈ Set.Icc 0 1 := by
  rw [epsK_eq, Set.mem_Icc]
  refine ⟨div_nonneg (sub_nonneg.mpr hle) hks.le, (div_le_one hks).mpr ?_⟩
  have hnn : 0 ≤ α * (M : ℝ) * k0 := by positivity
  linarith

/-- **Three parameter regimes `(α, β)` vs. `(ε_k, ε_f)`** (`sub:comp`, L2294–2302). -/
theorem complexity_regimes_iff {fs ks f0 k0 α β : ℝ}
    (hfs : 0 < fs) (hks : 0 < ks) (hf0 : 0 < f0) (hk0 : 0 < k0)
    {M : ℕ} (hM : M ≠ 0) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ((α = 0 ∧ β = 0) ↔ (epsK ks α M k0 = 1 ∧ epsF fs β M f0 = 1)) ∧
    ((α = 0 ∧ 0 < β) ↔ (epsK ks α M k0 = 1 ∧ epsF fs β M f0 < 1)) ∧
    ((0 < α ∧ 0 < β) ↔ (epsK ks α M k0 < 1 ∧ epsF fs β M f0 < 1)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
  have hK_eq1 : (epsK ks α M k0 = 1) ↔ α = 0 := by
    rw [epsK_eq_one_sub hks.ne', sub_eq_self, div_eq_zero_iff, or_iff_left hks.ne',
      mul_eq_zero, mul_eq_zero, or_iff_left hk0.ne', or_iff_left hMpos.ne']
  have hF_eq1 : (epsF fs β M f0 = 1) ↔ β = 0 := by
    rw [epsF_eq_one_sub hfs.ne', sub_eq_self, div_eq_zero_iff, or_iff_left hfs.ne',
      mul_eq_zero, mul_eq_zero, or_iff_left hf0.ne', or_iff_left hMpos.ne']
  have hK_lt1 : (epsK ks α M k0 < 1) ↔ 0 < α := by
    rw [epsK_eq_one_sub hks.ne', sub_lt_self_iff]
    refine ⟨fun hdiv ↦ by
      by_contra hle
      have h0 : α = 0 := le_antisymm (not_lt.mp hle) hα
      rw [h0, zero_mul, zero_mul, zero_div] at hdiv; exact lt_irrefl 0 hdiv,
        fun hpos ↦ by positivity⟩
  have hF_lt1 : (epsF fs β M f0 < 1) ↔ 0 < β := by
    rw [epsF_eq_one_sub hfs.ne', sub_lt_self_iff]
    refine ⟨fun hdiv ↦ by
      by_contra hle
      have h0 : β = 0 := le_antisymm (not_lt.mp hle) hβ
      rw [h0, zero_mul, zero_mul, zero_div] at hdiv; exact lt_irrefl 0 hdiv,
        fun hpos ↦ by positivity⟩
  exact ⟨⟨fun ⟨h1, h2⟩ ↦ ⟨hK_eq1.mpr h1, hF_eq1.mpr h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hK_eq1.mp h1, hF_eq1.mp h2⟩⟩,
    ⟨fun ⟨h1, h2⟩ ↦ ⟨hK_eq1.mpr h1, hF_lt1.mpr h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hK_eq1.mp h1, hF_lt1.mp h2⟩⟩,
    ⟨fun ⟨h1, h2⟩ ↦ ⟨hK_lt1.mpr h1, hF_lt1.mpr h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hK_lt1.mp h1, hF_lt1.mp h2⟩⟩⟩

/-- **Time-step and spatial-domain scaling ratios between CEEEs and HOS** (`tab:comp`,
L2282–2284, L2298–2302). -/
theorem complexity_timestep_and_domain_scaling {fs η εf Ls Ns Nk εk : ℝ}
    (hfs : 0 < fs) (hη : 0 < η) (hεf_pos : 0 < εf) (hεf_lt : εf < 1)
    (hLs : 0 < Ls) (hNs : 0 < Ns) (hNk : 0 < Nk) (hεk_pos : 0 < εk) (hεk_lt : εk < 1) :
    let dt_HOS := η / fs
    let dt_CEEE := η / (εf * fs)
    let L_HOS := Nk * (Ls / Ns)
    let L_CEEE := Nk * (Ls / (εk * Ns))
    dt_CEEE = dt_HOS / εf ∧ dt_HOS < dt_CEEE ∧
      L_CEEE = L_HOS / εk ∧ L_HOS < L_CEEE := by
  intro dt_HOS dt_CEEE L_HOS L_CEEE
  have hdt_eq : dt_CEEE = dt_HOS / εf := by
    dsimp only [dt_CEEE, dt_HOS]; field_simp [hεf_pos.ne', hfs.ne']
  have hL_eq : L_CEEE = L_HOS / εk := by
    dsimp only [L_CEEE, L_HOS]; field_simp [hεk_pos.ne', hNs.ne']
  have hdt_pos : 0 < dt_HOS := div_pos hη hfs
  have hL_pos : 0 < L_HOS := mul_pos hNk (div_pos hLs hNs)
  exact ⟨hdt_eq, hdt_eq ▸ (lt_div_iff₀ hεf_pos).mpr (mul_lt_of_lt_one_right hdt_pos hεf_lt),
    hL_eq, hL_eq ▸ (lt_div_iff₀ hεk_pos).mpr (mul_lt_of_lt_one_right hL_pos hεk_lt)⟩

end
end Papers.arxiv_2303_09276
