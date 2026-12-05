module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Beck, David Lannes, Lisl Weynans,
   "A numerical method for wave-structure interactions in the Boussinesq regime",
   arXiv:2307.01749, https://arxiv.org/abs/2307.01749. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.RadonTransform.BesselZero
public import Papers.arxiv_2307_01749.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Explicit Solutions and Exact Identities (Section 4)

Formalizes the three analytical benchmark families in Section 4 of Beck, Lannes, and Weynans
(`arXiv:2307.01749`):

1. **Section 4.1 — Solitary wave ODE and amplitude-speed relation** (eq. (4.6), L795-808):
   `solitaryWave_ode_of_boussinesq` and `solitaryWave_speed_sq_formula`.
2. **Section 4.2.1 — Return to equilibrium Bessel `J_1` kernel and Laplace transform**
   (eq. (4.7) `exRTE`, L863-876):
   `besselKernel`, `realLaplaceTransform_besselJ_zero`, `realLaplaceTransform_besselKernel`,
   `laplaceTransform_besselKernel`, `returnToEquilibrium_denom_ne_zero`, and
   `returnToEquilibrium_laplace`.
3. **Section 4.3.1 — Periodic explicit solutions for a fixed floating object**
   (Proposition 4.1, L967-1022):
   `fixedLinearZetaBranch`, `fixedLinearQBranch`, `fixedLinearZeta`, `fixedLinearQ`,
   `fixedLinearQi`, and `proposition_fixed_linear_periodic_solution`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_01749

open MeasureTheory Set Filter Topology Real Complex

/-! ### Section 4.1: Solitary Wave ODE (4.6) and Amplitude-Speed Formula -/

/-- Traveling-wave reduction of the Boussinesq-Abbott equations (Section 4.1, eq. (4.6)):
if `(ζ, q)(t, x) = (ζ_c(x - x₀ - c t), c ζ_c(x - x₀ - c t))` with `ζ_c ∈ C³` and
`1 + ε ζ_c > 0` satisfies `(1 - κ² ∂_x²) ∂_t q + ∂_x (f_sw(ε, ζ, q)) = 0` on `ℝ` and
`ζ_c(ξ) → 0`, `ζ_c''(ξ) → 0` as `ξ → +∞`, then mass conservation holds identically and `ζ_c`
solves the solitary-wave ODE (4.6) on `ℝ`. -/
theorem solitaryWave_ode_of_boussinesq
    {ε c κ x₀ : ℝ} (hε : ε ≠ 0) {ζ_c : ℝ → ℝ}
    (hC3 : ContDiff ℝ 3 ζ_c)
    (hdepth : ∀ ξ, 0 < 1 + ε * ζ_c ξ)
    (hlim0 : Tendsto ζ_c atTop (nhds 0))
    (hlim2 : Tendsto (deriv (deriv ζ_c)) atTop (nhds 0))
    (hpde : ∀ x,
      let ζ := fun t y => ζ_c (y - x₀ - c * t)
      let q := fun t y => c * ζ_c (y - x₀ - c * t)
      deriv (fun s => q s x) 0 -
        κ ^ 2 * deriv (fun y => deriv (fun z => deriv (fun s => q s z) 0) y) x +
        deriv (fun y => swFlux ε (ζ 0 y) (q 0 y)) x = 0) :
    (∀ t x,
      deriv (fun s => ζ_c (x - x₀ - c * s)) t +
        deriv (fun y => c * ζ_c (y - x₀ - c * t)) x = 0) ∧
    (∀ ξ,
      c ^ 2 * κ ^ 2 * deriv (deriv ζ_c) ξ -
        c ^ 2 * (ζ_c ξ / (1 + ε * ζ_c ξ)) +
        (ε ^ 2 * ζ_c ξ ^ 2 + 2 * ε * ζ_c ξ) / (2 * ε) = 0) := by
  have hC3' : ContDiff ℝ ((2 : ℕ) + 1) ζ_c := by
    change ContDiff ℝ (3 : WithTop ℕ∞) ζ_c at hC3
    exact hC3
  have ⟨hd0, _, hC2⟩ := contDiff_succ_iff_deriv.mp hC3'
  have hC2' : ContDiff ℝ ((1 : ℕ) + 1) (deriv ζ_c) := by
    change ContDiff ℝ (2 : WithTop ℕ∞) (deriv ζ_c) at hC2
    exact hC2
  have ⟨hd1, _, hC1⟩ := contDiff_succ_iff_deriv.mp hC2'
  have hd2 : Differentiable ℝ (deriv (deriv ζ_c)) := hC1.differentiable (by norm_num)
  have hmass : ∀ t x,
      deriv (fun s => ζ_c (x - x₀ - c * s)) t +
        deriv (fun y => c * ζ_c (y - x₀ - c * t)) x = 0 := by
    intro t x
    have harg_t : HasDerivAt (fun s => x - x₀ - c * s) (-c) t := by
      simpa [mul_one] using ((hasDerivAt_id t).const_mul c).const_sub (x - x₀)
    have ht : HasDerivAt (fun s => ζ_c (x - x₀ - c * s)) (deriv ζ_c (x - x₀ - c * t) * (-c)) t := by
      simpa [Function.comp_def] using (hd0 _).hasDerivAt.comp t harg_t
    have harg_x : HasDerivAt (fun y => y - x₀ - c * t) 1 x :=
      ((hasDerivAt_id x).sub_const x₀).sub_const (c * t)
    have hx : HasDerivAt (fun y => c * ζ_c (y - x₀ - c * t))
        (c * (deriv ζ_c (x - x₀ - c * t) * 1)) x := by
      simpa [Function.comp_def] using ((hd0 _).hasDerivAt.comp x harg_x).const_mul c
    rw [ht.deriv, hx.deriv]; ring
  refine ⟨hmass, ?_⟩
  let H : ℝ → ℝ := fun ξ =>
    c ^ 2 * κ ^ 2 * deriv (deriv ζ_c) ξ - c ^ 2 * ζ_c ξ + swFlux ε (ζ_c ξ) (c * ζ_c ξ)
  have hH_eq : ∀ ξ, H ξ =
      c ^ 2 * κ ^ 2 * deriv (deriv ζ_c) ξ - c ^ 2 * (ζ_c ξ / (1 + ε * ζ_c ξ)) +
        (ε ^ 2 * ζ_c ξ ^ 2 + 2 * ε * ζ_c ξ) / (2 * ε) := by
    intro ξ; have hne := (hdepth ξ).ne'; have hne' : 1 + ζ_c ξ * ε ≠ 0 := by linarith [hdepth ξ]
    dsimp only [H]; rw [swFlux_apply]
    field_simp [hε, hne, hne']; ring
  have hqt_fun : (fun z => deriv (fun s => c * ζ_c (z - x₀ - c * s)) 0) =
      fun z => -c ^ 2 * deriv ζ_c (z - x₀) := by
    ext z
    have harg : HasDerivAt (fun s => z - x₀ - c * s) (-c) 0 := by
      simpa [mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_sub (z - x₀)
    have hq : HasDerivAt (fun s => c * ζ_c (z - x₀ - c * s))
        (c * (deriv ζ_c (z - x₀ - c * 0) * (-c))) 0 := by
      simpa [Function.comp_def] using ((hd0 _).hasDerivAt.comp 0 harg).const_mul c
    rw [hq.deriv]; simp only [mul_zero, sub_zero]; ring
  have hqt_d1 : (fun y => deriv (fun z => deriv (fun s => c * ζ_c (z - x₀ - c * s)) 0) y) =
      fun y => -c ^ 2 * deriv (deriv ζ_c) (y - x₀) := by
    rw [hqt_fun]; ext y
    have h1 : HasDerivAt (fun z => -c ^ 2 * deriv ζ_c (z - x₀))
        (-c ^ 2 * (deriv (deriv ζ_c) (y - x₀) * 1)) y := by
      simpa [Function.comp_def] using
        ((hd1 _).hasDerivAt.comp y ((hasDerivAt_id y).sub_const x₀)).const_mul (-c ^ 2)
    rw [h1.deriv]; ring
  have hqt_d2 : ∀ ξ,
      deriv (fun y => deriv (fun z => deriv (fun s => c * ζ_c (z - x₀ - c * s)) 0) y) (ξ + x₀) =
        -c ^ 2 * deriv (deriv (deriv ζ_c)) ξ := by
    intro ξ; rw [hqt_d1]
    have h2 : HasDerivAt (fun y => -c ^ 2 * deriv (deriv ζ_c) (y - x₀))
        (-c ^ 2 * (deriv (deriv (deriv ζ_c)) (ξ + x₀ - x₀) * 1)) (ξ + x₀) := by
      simpa [Function.comp_def] using
        ((hd2 _).hasDerivAt.comp (ξ + x₀) ((hasDerivAt_id _).sub_const x₀)).const_mul (-c ^ 2)
    rw [h2.deriv, add_sub_cancel_right]; ring
  have hflux_diff : Differentiable ℝ (fun ξ => swFlux ε (ζ_c ξ) (c * ζ_c ξ)) := by
    intro ξ
    have h1 : DifferentiableAt ℝ (fun y => 1 + ε * ζ_c y) ξ :=
      (differentiableAt_const 1).fun_add ((hd0 ξ).const_mul ε)
    have h2 : DifferentiableAt ℝ (fun y => (c * ζ_c y) ^ 2 / (1 + ε * ζ_c y)) ξ :=
      (((hd0 ξ).const_mul c).pow 2).fun_div h1 (hdepth ξ).ne'
    have h3 : DifferentiableAt ℝ (fun y => ζ_c y ^ 2 / 2 + (c * ζ_c y) ^ 2 / (1 + ε * ζ_c y)) ξ :=
      (((hd0 ξ).pow 2).div_const 2).fun_add h2
    have h4 : DifferentiableAt ℝ
        (fun y => ζ_c y + ε * (ζ_c y ^ 2 / 2 + (c * ζ_c y) ^ 2 / (1 + ε * ζ_c y))) ξ :=
      (hd0 ξ).fun_add (h3.const_mul ε)
    simpa only [swFlux_apply] using h4
  have hH_deriv : ∀ ξ, HasDerivAt H 0 ξ := by
    intro ξ
    have hp := hpde (ξ + x₀); dsimp only at hp
    have hqt0 : deriv (fun s => c * ζ_c (ξ + x₀ - x₀ - c * s)) 0 = -c ^ 2 * deriv ζ_c ξ := by
      simpa only [add_sub_cancel_right] using congrFun hqt_fun (ξ + x₀)
    have hflux_shift :
        deriv (fun y => swFlux ε (ζ_c (y - x₀ - c * 0)) (c * ζ_c (y - x₀ - c * 0))) (ξ + x₀) =
          deriv (fun u => swFlux ε (ζ_c u) (c * ζ_c u)) ξ := by
      have hcomp := (hflux_diff (ξ + x₀ - x₀)).hasDerivAt.comp (ξ + x₀)
        ((hasDerivAt_id _).sub_const x₀)
      simp only [add_sub_cancel_right, mul_one] at hcomp
      have heq : (fun y => swFlux ε (ζ_c (y - x₀ - c * 0)) (c * ζ_c (y - x₀ - c * 0))) =
          (fun u => swFlux ε (ζ_c u) (c * ζ_c u)) ∘ (fun y => y - x₀) := by
        ext y; simp [Function.comp]
      rw [heq]; exact hcomp.deriv
    rw [hqt0, hqt_d2 ξ, hflux_shift] at hp
    have hsum := (((hd2 ξ).hasDerivAt.const_mul (c ^ 2 * κ ^ 2)).sub
      ((hd0 ξ).hasDerivAt.const_mul (c ^ 2))).add (hflux_diff ξ).hasDerivAt
    exact hsum.congr_deriv (by linarith)
  have hH_const := is_const_of_deriv_eq_zero (fun ξ => (hH_deriv ξ).differentiableAt)
    (fun ξ => (hH_deriv ξ).deriv)
  have hH_lim : Tendsto H atTop (nhds 0) := by
    have h1 : Tendsto (fun ξ => c ^ 2 * κ ^ 2 * deriv (deriv ζ_c) ξ) atTop (nhds 0) := by
      simpa using hlim2.const_mul (c ^ 2 * κ ^ 2)
    have hden : Tendsto (fun ξ => 1 + ε * ζ_c ξ) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (hlim0.const_mul ε)
    have h2 : Tendsto (fun ξ => c ^ 2 * (ζ_c ξ / (1 + ε * ζ_c ξ))) atTop (nhds 0) := by
      simpa using (hlim0.div hden one_ne_zero).const_mul (c ^ 2)
    have h3 : Tendsto (fun ξ => (ε ^ 2 * ζ_c ξ ^ 2 + 2 * ε * ζ_c ξ) / (2 * ε))
        atTop (nhds 0) := by
      have ha : Tendsto (fun ξ => ε ^ 2 * ζ_c ξ ^ 2) atTop (nhds 0) := by
        simpa using (hlim0.pow 2).const_mul (ε ^ 2)
      have hb : Tendsto (fun ξ => 2 * ε * ζ_c ξ) atTop (nhds 0) := by
        simpa using hlim0.const_mul (2 * ε)
      simpa using (ha.add hb).div_const (2 * ε)
    have hcomb : Tendsto (fun ξ => c ^ 2 * κ ^ 2 * deriv (deriv ζ_c) ξ -
        c ^ 2 * (ζ_c ξ / (1 + ε * ζ_c ξ)) +
        (ε ^ 2 * ζ_c ξ ^ 2 + 2 * ε * ζ_c ξ) / (2 * ε)) atTop (nhds 0) := by
      simpa using (h1.sub h2).add h3
    exact hcomb.congr (fun ξ => (hH_eq ξ).symm)
  intro ξ; rw [← hH_eq ξ]
  exact tendsto_nhds_unique tendsto_const_nhds (hH_lim.congr (fun η => hH_const η ξ))

/-- Solitary-wave amplitude-speed formula (Section 4.1, L805):
integrating the solitary-wave ODE (4.6) via its first integral on `(-∞, 0]` yields
`c² = (ε / 6) * (3 ζ_max² + ε ζ_max³) / (ζ_max - log(1 + ε ζ_max) / ε)`. -/
theorem solitaryWave_speed_sq_formula
    {ε c κ ζ_max : ℝ} (hε : 0 < ε) (hζ_max : 0 < ζ_max) {ζ_c : ℝ → ℝ}
    (hC2 : ContDiff ℝ 2 ζ_c)
    (hdepth : ∀ ξ ≤ 0, 0 < 1 + ε * ζ_c ξ)
    (hode : ∀ ξ ≤ 0,
      c ^ 2 * κ ^ 2 * deriv (deriv ζ_c) ξ -
        c ^ 2 * (ζ_c ξ / (1 + ε * ζ_c ξ)) +
        (ε ^ 2 * ζ_c ξ ^ 2 + 2 * ε * ζ_c ξ) / (2 * ε) = 0)
    (h0 : ζ_c 0 = ζ_max) (hd0 : deriv ζ_c 0 = 0)
    (hlim0 : Tendsto ζ_c atBot (nhds 0)) (hlim1 : Tendsto (deriv ζ_c) atBot (nhds 0)) :
    c ^ 2 = (ε / 6) *
      ((3 * ζ_max ^ 2 + ε * ζ_max ^ 3) / (ζ_max - Real.log (1 + ε * ζ_max) / ε)) := by
  have hC2' : ContDiff ℝ ((1 : ℕ) + 1) ζ_c := by
    change ContDiff ℝ (2 : WithTop ℕ∞) ζ_c at hC2
    exact hC2
  have ⟨hd_ζ, _, hC1⟩ := contDiff_succ_iff_deriv.mp hC2'
  have hd_ζ' : Differentiable ℝ (deriv ζ_c) := hC1.differentiable (by norm_num)
  let E : ℝ → ℝ := fun ξ =>
    (1 / 2) * c ^ 2 * κ ^ 2 * deriv ζ_c ξ ^ 2 -
      (c ^ 2 / ε) * (ζ_c ξ - Real.log (1 + ε * ζ_c ξ) / ε) +
      ζ_c ξ ^ 2 / 2 + ε * ζ_c ξ ^ 3 / 6
  have hE_deriv : ∀ ξ ≤ 0, HasDerivAt E 0 ξ := by
    intro ξ hξ
    have hne : 1 + ε * ζ_c ξ ≠ 0 := (hdepth ξ hξ).ne'
    have h1 : HasDerivAt (fun u => (1 / 2) * c ^ 2 * κ ^ 2 * deriv ζ_c u ^ 2)
        (c ^ 2 * κ ^ 2 * deriv ζ_c ξ * deriv (deriv ζ_c) ξ) ξ :=
      (((hd_ζ' ξ).hasDerivAt.pow 2).const_mul ((1 / 2) * c ^ 2 * κ ^ 2)).congr_deriv (by ring)
    have harg : HasDerivAt (fun u => 1 + ε * ζ_c u) (ε * deriv ζ_c ξ) ξ :=
      ((hd_ζ ξ).hasDerivAt.const_mul ε).const_add 1
    have hlog : HasDerivAt (fun u => Real.log (1 + ε * ζ_c u) / ε)
        (deriv ζ_c ξ / (1 + ε * ζ_c ξ)) ξ :=
      ((harg.log hne).div_const ε).congr_deriv (by field_simp [hε.ne', hne])
    have h2 := ((hd_ζ ξ).hasDerivAt.sub hlog).const_mul (c ^ 2 / ε)
    have h3 : HasDerivAt (fun u => ζ_c u ^ 2 / 2) (ζ_c ξ * deriv ζ_c ξ) ξ :=
      (((hd_ζ ξ).hasDerivAt.pow 2).div_const 2).congr_deriv (by ring)
    have h4 : HasDerivAt (fun u => ε * ζ_c u ^ 3 / 6)
        ((ε / 2) * ζ_c ξ ^ 2 * deriv ζ_c ξ) ξ :=
      ((((hd_ζ ξ).hasDerivAt.pow 3).const_mul ε).div_const 6).congr_deriv (by ring)
    refine (((h1.sub h2).add h3).add h4).congr_deriv ?_
    have halg : c ^ 2 * κ ^ 2 * deriv ζ_c ξ * deriv (deriv ζ_c) ξ -
        (c ^ 2 / ε) * (deriv ζ_c ξ - deriv ζ_c ξ / (1 + ε * ζ_c ξ)) +
        ζ_c ξ * deriv ζ_c ξ + (ε / 2) * ζ_c ξ ^ 2 * deriv ζ_c ξ =
        deriv ζ_c ξ * (c ^ 2 * κ ^ 2 * deriv (deriv ζ_c) ξ -
          c ^ 2 * (ζ_c ξ / (1 + ε * ζ_c ξ)) +
          (ε ^ 2 * ζ_c ξ ^ 2 + 2 * ε * ζ_c ξ) / (2 * ε)) := by
      field_simp [hε.ne', hne]; ring
    rw [halg, hode ξ hξ, mul_zero]
  have hE_eq : ∀ ξ ≤ 0, E ξ = E 0 := by
    intro ξ hξ
    rcases eq_or_lt_of_le hξ with rfl | hlt
    · rfl
    · obtain ⟨_, _, hmv⟩ := exists_hasDerivAt_eq_slope E (fun _ => 0) hlt
        (fun u hu => (hE_deriv u hu.2).continuousAt.continuousWithinAt)
        (fun u hu => hE_deriv u (le_of_lt hu.2))
      have hsub : E 0 - E ξ = 0 := (div_eq_zero_iff.mp hmv.symm).resolve_right (by linarith)
      linarith
  have hE_lim : Tendsto E atBot (nhds 0) := by
    have h1 : Tendsto (fun ξ => (1 / 2) * c ^ 2 * κ ^ 2 * deriv ζ_c ξ ^ 2) atBot (nhds 0) := by
      simpa using (hlim1.pow 2).const_mul ((1 / 2) * c ^ 2 * κ ^ 2)
    have hlog : Tendsto (fun ξ => Real.log (1 + ε * ζ_c ξ) / ε) atBot (nhds 0) := by
      have ha : Tendsto (fun ξ => 1 + ε * ζ_c ξ) atBot (nhds 1) := by
        simpa using tendsto_const_nhds.add (hlim0.const_mul ε)
      simpa [Real.log_one] using
        ((Real.continuousAt_log one_ne_zero).tendsto.comp ha).div_const ε
    have h2 : Tendsto (fun ξ => (c ^ 2 / ε) * (ζ_c ξ - Real.log (1 + ε * ζ_c ξ) / ε))
        atBot (nhds 0) := by simpa using (hlim0.sub hlog).const_mul (c ^ 2 / ε)
    have h3 : Tendsto (fun ξ => ζ_c ξ ^ 2 / 2) atBot (nhds 0) := by
      simpa using (hlim0.pow 2).div_const 2
    have h4 : Tendsto (fun ξ => ε * ζ_c ξ ^ 3 / 6) atBot (nhds 0) := by
      simpa using ((hlim0.pow 3).const_mul ε).div_const 6
    simpa [E] using ((h1.sub h2).add h3).add h4
  have hE0 : E 0 = 0 := tendsto_nhds_unique tendsto_const_nhds <|
    hE_lim.congr' (by filter_upwards [eventually_le_atBot (0 : ℝ)] with ξ hξ; exact hE_eq ξ hξ)
  have hden2_pos : 0 < ε * ζ_max - Real.log (1 + ε * ζ_max) := by
    have hu : 0 < ε * ζ_max := mul_pos hε hζ_max
    have hlt := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + ε * ζ_max) (by linarith)
    linarith
  have hden_pos : 0 < ζ_max - Real.log (1 + ε * ζ_max) / ε := by
    have hdiv : Real.log (1 + ε * ζ_max) / ε < ζ_max := (div_lt_iff₀ hε).mpr (by linarith)
    linarith
  dsimp only [E] at hE0; rw [h0, hd0] at hE0
  field_simp [hε.ne', hden_pos.ne', hden2_pos.ne'] at hE0 ⊢
  linarith

/-! ### Section 4.2.1: Return-to-Equilibrium Bessel Kernel and Laplace Transform -/

/-- Return-to-equilibrium convolution kernel `K^1_κ(t) = J_1(t / κ) / t` for `t ≠ 0`, extended
continuously at `t = 0` by `1 / (2 κ)` (Section 4.2.1, L870). -/
def besselKernel (κ t : ℝ) : ℝ :=
  if t = 0 then 1 / (2 * κ) else Real.besselJ 1 (t / κ) / t

theorem besselKernel_def (κ t : ℝ) :
    besselKernel κ t = if t = 0 then 1 / (2 * κ) else Real.besselJ 1 (t / κ) / t := by rfl

@[simp]
theorem besselKernel_zero (κ : ℝ) : besselKernel κ 0 = 1 / (2 * κ) := by simp [besselKernel_def]

theorem besselKernel_of_ne_zero {κ t : ℝ} (ht : t ≠ 0) :
    besselKernel κ t = Real.besselJ 1 (t / κ) / t := by simp [besselKernel_def, ht]

private lemma abs_besselJ_one_div_le_half {x : ℝ} (hx : 0 < x) :
    |Real.besselJ 1 x / x| ≤ 1 / 2 := by
  have hcont : Continuous (fun u : ℝ => u * Real.besselJ 0 u) :=
    continuous_id.mul (by simpa using Real.continuous_besselJ_natCast 0)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => Real.hasDerivAt_mul_besselJ_one u) (hcont.intervalIntegrable 0 x)
  simp only [zero_mul, sub_zero] at hftc
  have hle : |x * Real.besselJ 1 x| ≤ ∫ u in (0 : ℝ)..x, u := by
    rw [← hftc]
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hx.le
      (f := fun u => u * Real.besselJ 0 u)
    refine hnorm.trans (intervalIntegral.integral_mono_on hx.le
      (hcont.norm.intervalIntegrable 0 x) (continuous_id.intervalIntegrable 0 x) fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu.1]
    have hb : |Real.besselJ 0 u| ≤ 1 := by simpa using Real.abs_besselJ_natCast_le_one 0 u
    nlinarith [hu.1]
  have hint_id : ∫ u in (0 : ℝ)..x, u = x ^ 2 / 2 := by simp [integral_id]
  rw [hint_id, abs_mul, abs_of_pos hx] at hle
  rw [abs_div, abs_of_pos hx, div_le_iff₀ hx]
  exact le_of_mul_le_mul_left (by linarith : x * |Real.besselJ 1 x| ≤ x * ((1 / 2) * x)) hx

private lemma abs_besselKernel_le {κ t : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) :
    |besselKernel κ t| ≤ 1 / (2 * κ) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [besselKernel_zero, abs_of_pos (by positivity)]
  · rw [besselKernel_of_ne_zero hpos.ne']
    have h1 := abs_besselJ_one_div_le_half (div_pos hpos hκ)
    have heq : Real.besselJ 1 (t / κ) / t = (Real.besselJ 1 (t / κ) / (t / κ)) / κ := by
      field_simp [hκ.ne', hpos.ne']
    rw [heq, abs_div, abs_of_pos hκ]
    linarith [div_le_div_of_nonneg_right h1 hκ.le, show (1 / 2 : ℝ) / κ = 1 / (2 * κ) by ring]

private lemma besselJ_zero_eq_cos_integral (x : ℝ) :
    Real.besselJ 0 x = (1 / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π), Real.cos (x * Real.cos θ) := by
  have hJA := Real.integral_exp_I_mul_cos_sub x 0
  simp only [sub_zero] at hJA
  have hre := congrArg Complex.re hJA
  have hcont : Continuous (fun θ : ℝ => Complex.exp (Complex.I * (x : ℂ) * Real.cos θ)) := by
    fun_prop
  have hint : IntegrableOn (fun θ : ℝ => Complex.exp (Complex.I * (x : ℂ) * Real.cos θ))
      (Set.Ioc 0 (2 * π)) := (hcont.intervalIntegrable 0 (2 * π)).1
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
    ← RCLike.re_eq_complex_re, ← integral_re hint] at hre
  have hpt : ∀ θ : ℝ,
      RCLike.re (Complex.exp (Complex.I * (x : ℂ) * Real.cos θ)) = Real.cos (x * Real.cos θ) := by
    intro θ
    rw [RCLike.re_eq_complex_re]
    have harg : Complex.I * (x : ℂ) * (Real.cos θ : ℂ) =
        ((x * Real.cos θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero]
    ring
  have hlhs : ∫ θ in Set.Ioc (0 : ℝ) (2 * π),
      RCLike.re (Complex.exp (Complex.I * (x : ℂ) * Real.cos θ)) =
      ∫ θ in (0 : ℝ)..(2 * π), Real.cos (x * Real.cos θ) := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    exact setIntegral_congr_fun measurableSet_Ioc fun θ _ => hpt θ
  have hrhs : RCLike.re (2 * (π : ℂ) * (Real.besselJ 0 x : ℂ)) = 2 * π * Real.besselJ 0 x := by
    rw [RCLike.re_eq_complex_re]
    have : (2 * (π : ℂ) * (Real.besselJ 0 x : ℂ)) = ((2 * π * Real.besselJ 0 x : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [hlhs, hrhs] at hre
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  field_simp [h2pi]; linarith

private lemma integral_Ioi_exp_mul_cos {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * Real.cos (a * t) = σ / (σ ^ 2 + a ^ 2) := by
  let z : ℂ := -(σ : ℂ) + Complex.I * (a : ℂ)
  have hz_re : z.re < 0 := by simp [z, hσ]
  have hre := congrArg Complex.re (integral_exp_mul_complex_Ioi hz_re 0)
  rw [← RCLike.re_eq_complex_re, ← integral_re (integrableOn_exp_mul_complex_Ioi hz_re 0)] at hre
  have hpt : ∀ t : ℝ,
      RCLike.re (Complex.exp (z * (t : ℂ))) = Real.exp (-σ * t) * Real.cos (a * t) := by
    intro t
    rw [RCLike.re_eq_complex_re]
    have harg : z * (t : ℂ) = ((-σ * t : ℝ) : ℂ) + ((a * t : ℝ) : ℂ) * Complex.I := by
      dsimp only [z]; push_cast; ring
    rw [harg, Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.re_ofReal_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun t _ => hpt t] at hre
  rw [hre, RCLike.re_eq_complex_re]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, Complex.neg_re,
    one_div, Complex.inv_re, Complex.normSq_apply, z, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
    Complex.neg_im, Complex.mul_im]
  ring

private lemma integral_inv_add_cos_sq_half_pi {c : ℝ} (hc : 0 < c) :
    ∫ θ in (0 : ℝ)..(π / 2), c / (c ^ 2 + Real.cos θ ^ 2) =
      (π / 2) / Real.sqrt (1 + c ^ 2) := by
  set s := Real.sqrt (1 + c ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + c ^ 2 := Real.sq_sqrt (by positivity)
  set a := c / s
  have ha_pos : 0 < a := div_pos hc hs_pos
  let F : ℝ → ℝ := fun θ => (1 / s) * Real.arctan (a * Real.tan θ)
  have hf_cont : Continuous (fun θ : ℝ => c / (c ^ 2 + Real.cos θ ^ 2)) :=
    continuous_const.div (continuous_const.add (Real.continuous_cos.pow 2)) (fun _ => by positivity)
  have hF_deriv : ∀ θ ∈ Set.Ico (0 : ℝ) (π / 2),
      HasDerivAt F (c / (c ^ 2 + Real.cos θ ^ 2)) θ := by
    intro θ hθ
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hatan := (Real.hasDerivAt_arctan (a * Real.tan θ)).comp θ
      ((Real.hasDerivAt_tan hcos_pos.ne').const_mul a)
    refine (hatan.const_mul (1 / s)).congr_deriv ?_
    have hden_ne : c ^ 2 + Real.cos θ ^ 2 ≠ 0 := by positivity
    have hden2 :
        1 + (a * Real.tan θ) ^ 2 = (c ^ 2 + Real.cos θ ^ 2) / (s ^ 2 * Real.cos θ ^ 2) := by
      rw [Real.tan_eq_sin_div_cos]; dsimp only [a]; field_simp [hs_pos.ne', hcos_pos.ne']
      nlinarith [hs_sq, Real.sin_sq_add_cos_sq θ]
    rw [hden2]; dsimp only [a]; field_simp [hs_pos.ne', hcos_pos.ne', hden_ne]
  have hval_b : ∀ b ∈ Set.Ioo (0 : ℝ) (π / 2),
      ∫ θ in (0 : ℝ)..b, c / (c ^ 2 + Real.cos θ ^ 2) = F b := by
    intro b hb
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ => by
        rw [Set.uIcc_of_le hb.1.le] at hθ
        exact hF_deriv θ ⟨hθ.1, lt_of_le_of_lt hθ.2 hb.2⟩)
      (hf_cont.intervalIntegrable 0 b)
    simpa [F] using hftc
  have hlim_lhs : Tendsto (fun b => ∫ θ in (0 : ℝ)..b, c / (c ^ 2 + Real.cos θ ^ 2))
      (𝓝[<] (π / 2)) (𝓝 (∫ θ in (0 : ℝ)..(π / 2), c / (c ^ 2 + Real.cos θ ^ 2))) :=
    ((intervalIntegral.continuous_primitive (fun a b => hf_cont.intervalIntegrable a b) 0).tendsto
      (π / 2)).mono_left nhdsWithin_le_nhds
  have hlim_tan : Tendsto Real.tan (𝓝[<] (π / 2)) atTop := by
    have hsin : Tendsto Real.sin (𝓝[<] (π / 2)) (𝓝 1) := by
      simpa [Real.sin_pi_div_two] using
        (Real.continuous_sin.tendsto (π / 2)).mono_left nhdsWithin_le_nhds
    have hcos_zero : Tendsto Real.cos (𝓝[<] (π / 2)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa [Real.cos_pi_div_two] using
        (Real.continuous_cos.tendsto (π / 2)).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < π / 2)] with θ hθ
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hlim1 := Tendsto.pos_mul_atTop zero_lt_one hsin (tendsto_inv_nhdsGT_zero.comp hcos_zero)
    exact hlim1.congr fun θ => by rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]; rfl
  have hlim_rhs : Tendsto F (𝓝[<] (π / 2)) (𝓝 ((π / 2) / s)) := by
    have h1 := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Tendsto.const_mul_atTop ha_pos hlim_tan)
    simpa [F, one_div, div_eq_inv_mul] using h1.const_mul (1 / s)
  have hlim_eq : Tendsto F (𝓝[<] (π / 2))
      (𝓝 (∫ θ in (0 : ℝ)..(π / 2), c / (c ^ 2 + Real.cos θ ^ 2))) := by
    refine hlim_lhs.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < π / 2)] with b hb
    exact hval_b b hb
  exact tendsto_nhds_unique hlim_eq hlim_rhs

private lemma integral_inv_add_cos_sq_two_pi {c : ℝ} (hc : 0 < c) :
    ∫ θ in (0 : ℝ)..(2 * π), c / (c ^ 2 + Real.cos θ ^ 2) =
      2 * π / Real.sqrt (1 + c ^ 2) := by
  let g : ℝ → ℝ := fun θ => c / (c ^ 2 + Real.cos θ ^ 2)
  have hg_cont : Continuous g :=
    continuous_const.div (continuous_const.add (Real.continuous_cos.pow 2)) (fun _ => by positivity)
  have hpi : ∫ θ in (0 : ℝ)..π, g θ = 2 * ∫ θ in (0 : ℝ)..(π / 2), g θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (π / 2)) (hg_cont.intervalIntegrable (π / 2) π)]
    have hsub := intervalIntegral.integral_comp_sub_left g π (a := 0) (b := π / 2)
    have hcongr : ∫ θ in (0 : ℝ)..(π / 2), g (π - θ) = ∫ θ in (0 : ℝ)..(π / 2), g θ :=
      intervalIntegral.integral_congr fun θ _ => by simp [g, Real.cos_pi_sub]
    rw [hcongr] at hsub
    have hsym : ∫ θ in (π / 2)..π, g θ = ∫ θ in (0 : ℝ)..(π / 2), g θ := by
      simpa [show π - π / 2 = π / 2 by ring, sub_zero] using hsub.symm
    linarith
  have h2pi : ∫ θ in (0 : ℝ)..(2 * π), g θ = 2 * ∫ θ in (0 : ℝ)..π, g θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 π) (hg_cont.intervalIntegrable π (2 * π))]
    have h1 := intervalIntegral.integral_comp_add_right g π (a := 0) (b := π)
    have hcongr : ∫ θ in (0 : ℝ)..π, g (θ + π) = ∫ θ in (0 : ℝ)..π, g θ :=
      intervalIntegral.integral_congr fun θ _ => by simp [g, Real.cos_add_pi]
    rw [hcongr] at h1
    have hshift : ∫ θ in π..(2 * π), g θ = ∫ θ in (0 : ℝ)..π, g θ := by
      simpa [zero_add, two_mul] using h1.symm
    linarith
  rw [h2pi, hpi, integral_inv_add_cos_sq_half_pi hc]; ring

/-- Real unilateral Laplace transform of `J_0(t / κ)` for `κ > 0, σ > 0`:
`L_ℝ{J_0(· / κ)}(σ) = κ / √(1 + κ² σ²)`. -/
theorem realLaplaceTransform_besselJ_zero {κ σ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) :
    LaplaceTransform.realLaplaceTransform (fun t => Real.besselJ 0 (t / κ)) σ =
      κ / Real.sqrt (1 + κ ^ 2 * σ ^ 2) := by
  rw [LaplaceTransform.realLaplaceTransform_def]
  have hcongr : ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * Real.besselJ 0 (t / κ) =
      (1 / (2 * π)) * ∫ t in Ioi (0 : ℝ),
        ∫ θ in Set.Ioc (0 : ℝ) (2 * π), Real.exp (-σ * t) * Real.cos ((t / κ) * Real.cos θ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [besselJ_zero_eq_cos_integral (t / κ),
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
      mul_left_comm, ← integral_const_mul]
  rw [hcongr]
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
  have hint_prod : Integrable (Function.uncurry fun t θ =>
      Real.exp (-σ * t) * Real.cos ((t / κ) * Real.cos θ)) (μ.prod ν) := by
    have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (-σ * p.1) * (1 : ℝ)) (μ.prod ν) :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).mul_prod
        (integrableOn_const measure_Ioc_lt_top.ne)
    have hcont : Continuous (Function.uncurry fun t θ =>
        Real.exp (-σ * t) * Real.cos ((t / κ) * Real.cos θ)) := by
      unfold Function.uncurry; fun_prop
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _), mul_one]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hswap := MeasureTheory.integral_integral_swap hint_prod
  dsimp only [μ, ν] at hswap
  rw [hswap]
  have hinner : ∀ θ : ℝ,
      ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * Real.cos ((t / κ) * Real.cos θ) =
        κ * ((κ * σ) / ((κ * σ) ^ 2 + Real.cos θ ^ 2)) := by
    intro θ
    have heq : (fun t : ℝ => Real.exp (-σ * t) * Real.cos ((t / κ) * Real.cos θ)) =
        fun t => Real.exp (-σ * t) * Real.cos ((Real.cos θ / κ) * t) := by
      ext t; congr 2; ring
    rw [heq, integral_Ioi_exp_mul_cos hσ (Real.cos θ / κ)]
    have hden1 : σ ^ 2 + (Real.cos θ / κ) ^ 2 ≠ 0 := by positivity
    have hden2 : (κ * σ) ^ 2 + Real.cos θ ^ 2 ≠ 0 := by positivity
    field_simp [hκ.ne', hden1, hden2]
  have houter : ∫ θ in Set.Ioc (0 : ℝ) (2 * π),
      ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * Real.cos ((t / κ) * Real.cos θ) =
      κ * ∫ θ in (0 : ℝ)..(2 * π), (κ * σ) / ((κ * σ) ^ 2 + Real.cos θ ^ 2) := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π), ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun θ _ => hinner θ
  rw [houter, integral_inv_add_cos_sq_two_pi (mul_pos hκ hσ)]
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  rw [show (κ * σ) ^ 2 = κ ^ 2 * σ ^ 2 by ring]
  field_simp [h2pi]

private lemma realLaplaceTransform_besselJ_one {κ σ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) :
    LaplaceTransform.realLaplaceTransform (fun t => Real.besselJ 1 (t / κ)) σ =
      κ - κ ^ 2 * σ / Real.sqrt (1 + κ ^ 2 * σ ^ 2) := by
  let h : ℝ → ℝ := fun t => Real.exp (-σ * t) * Real.besselJ 0 (t / κ)
  let h' : ℝ → ℝ := fun t =>
    -σ * (Real.exp (-σ * t) * Real.besselJ 0 (t / κ)) -
      (1 / κ) * (Real.exp (-σ * t) * Real.besselJ 1 (t / κ))
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := by
    intro t
    have h1 : HasDerivAt (fun u => Real.exp (-σ * u)) (-σ * Real.exp (-σ * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-σ)).exp
    have h2 : HasDerivAt (fun u => Real.besselJ 0 (u / κ))
        ((-Real.besselJ 1 (t / κ)) * (1 / κ)) t := by
      have hc := (Real.hasDerivAt_besselJ_zero (t / κ)).comp t
        (by simpa using (hasDerivAt_id t).div_const κ)
      exact hc.congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by dsimp only [h']; ring)
  have hint_j : ∀ n : ℕ,
      IntegrableOn (fun t : ℝ => Real.exp (-σ * t) * Real.besselJ (n : ℝ) (t / κ)) (Ioi 0) := by
    intro n
    have hc : Continuous (fun t : ℝ => Real.exp (-σ * t) * Real.besselJ (n : ℝ) (t / κ)) :=
      (show Continuous fun t : ℝ => Real.exp (-σ * t) by fun_prop).mul
        ((Real.continuous_besselJ_natCast n).comp (continuous_id.div_const κ))
    refine (integrableOn_exp_mul_Ioi (a := -σ) (by linarith) 0).mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_besselJ_natCast_le_one n (t / κ))
  have hint0 : IntegrableOn (fun t : ℝ => Real.exp (-σ * t) * Real.besselJ 0 (t / κ)) (Ioi 0) := by
    simpa using hint_j 0
  have hint1 : IntegrableOn (fun t : ℝ => Real.exp (-σ * t) * Real.besselJ 1 (t / κ)) (Ioi 0) := by
    simpa using hint_j 1
  have hh_lim : Tendsto h atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun t => Real.exp (-σ * t)) (fun t => ?_)
      (Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (by simpa using Real.abs_besselJ_natCast_le_one 0 (t / κ))
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    (hh_deriv 0).continuousAt.continuousWithinAt (fun t _ => hh_deriv t)
    ((hint0.const_mul (-σ)).sub (hint1.const_mul (1 / κ))) hh_lim
  have hh0 : h 0 = 1 := by simp [h]
  rw [hh0, zero_sub] at hftc
  have hsplit : ∫ t in Ioi (0 : ℝ), h' t =
      -σ * LaplaceTransform.realLaplaceTransform (fun t => Real.besselJ 0 (t / κ)) σ -
        (1 / κ) * LaplaceTransform.realLaplaceTransform (fun t => Real.besselJ 1 (t / κ)) σ := by
    rw [LaplaceTransform.realLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def]
    dsimp only [h']
    rw [integral_sub (hint0.const_mul (-σ)) (hint1.const_mul (1 / κ)),
      integral_const_mul, integral_const_mul]
  rw [hsplit, realLaplaceTransform_besselJ_zero hκ hσ] at hftc
  field_simp [hκ.ne'] at hftc ⊢; linarith

/-- Real unilateral Laplace transform of `besselKernel κ` for `κ > 0, σ > 0`:
`L_ℝ{K^1_κ}(σ) = √(1 + κ² σ²) - κ σ`. -/
theorem realLaplaceTransform_besselKernel {κ σ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) :
    LaplaceTransform.realLaplaceTransform (besselKernel κ) σ =
      Real.sqrt (1 + κ ^ 2 * σ ^ 2) - κ * σ := by
  let G : ℝ → ℝ := fun s => LaplaceTransform.realLaplaceTransform (besselKernel κ) s
  let H : ℝ → ℝ := fun s => Real.sqrt (1 + κ ^ 2 * s ^ 2) - κ * s
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hK_meas : AEStronglyMeasurable (besselKernel κ) μ := by
    have hcont : ContinuousOn (fun t : ℝ => Real.besselJ 1 (t / κ) / t) (Ioi 0) :=
      (((by simpa using Real.continuous_besselJ_natCast 1 :
        Continuous (Real.besselJ 1)).comp (continuous_id.div_const κ)).continuousOn).div
        continuousOn_id (fun _ ht => ne_of_gt ht)
    exact (hcont.aestronglyMeasurable measurableSet_Ioi).congr
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact (besselKernel_of_ne_zero ht.ne').symm)
  have hK_int : ∀ s > 0, Integrable (fun t => Real.exp (-s * t) * besselKernel κ t) μ := by
    intro s hs
    have hexp_c : Continuous (fun t : ℝ => Real.exp (-s * t)) := by fun_prop
    refine ((integrableOn_exp_mul_Ioi (by linarith : -s < 0) 0).const_mul (1 / (2 * κ))).mono'
      (hexp_c.aestronglyMeasurable.mul hK_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    nlinarith [abs_besselKernel_le hκ ht.le, Real.exp_pos (-s * t)]
  have hG_deriv : ∀ s > 0, HasDerivAt G
      (-LaplaceTransform.realLaplaceTransform (fun t => Real.besselJ 1 (t / κ)) s) s := by
    intro s hs
    set r := s / 2
    have hr : 0 < r := by positivity
    have hF_meas : ∀ᶠ u in 𝓝 s,
        AEStronglyMeasurable (fun t => Real.exp (-u * t) * besselKernel κ t) μ :=
      Eventually.of_forall fun u =>
        (show Continuous fun t : ℝ => Real.exp (-u * t) by fun_prop).aestronglyMeasurable.mul
          hK_meas
    have hF'_meas : AEStronglyMeasurable
        (fun t => -(Real.exp (-s * t) * Real.besselJ 1 (t / κ))) μ := by
      have hc : Continuous fun t : ℝ => -(Real.exp (-s * t) * Real.besselJ 1 (t / κ)) :=
        ((show Continuous fun t : ℝ => Real.exp (-s * t) by fun_prop).mul
          ((by simpa using Real.continuous_besselJ_natCast 1 :
            Continuous (Real.besselJ 1)).comp (continuous_id.div_const κ))).neg
      exact hc.aestronglyMeasurable
    have hbound : ∀ᵐ (t : ℝ) ∂μ, ∀ u ∈ Metric.ball s r,
        ‖-(Real.exp (-u * t) * Real.besselJ 1 (t / κ))‖ ≤ Real.exp (-r * t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u hu
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
      have hu_ge : r ≤ u := by dsimp only [r] at *; linarith
      have ht0 : 0 < t := ht
      rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hb : |Real.besselJ 1 (t / κ)| ≤ 1 := by
        simpa using Real.abs_besselJ_natCast_le_one 1 (t / κ)
      exact (mul_le_of_le_one_right (Real.exp_pos _).le hb).trans
        (Real.exp_le_exp.mpr (by nlinarith))
    have hderiv_pt : ∀ᵐ (t : ℝ) ∂μ, ∀ u ∈ Metric.ball s r,
        HasDerivAt (fun v => Real.exp (-v * t) * besselKernel κ t)
          (-(Real.exp (-u * t) * Real.besselJ 1 (t / κ))) u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u _
      have hlin : HasDerivAt (fun v => -v * t) (-t) u :=
        ((hasDerivAt_id u).neg.mul_const t).congr_deriv (by ring)
      have h1 : HasDerivAt (fun v => Real.exp (-v * t)) (-t * Real.exp (-u * t)) u := by
        simpa [mul_comm] using hlin.exp
      refine (h1.mul_const (besselKernel κ t)).congr_deriv ?_
      rw [besselKernel_of_ne_zero ht.ne']; field_simp [ht.ne']
    have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds s hr) hF_meas (hK_int s hs) hF'_meas hbound
      (integrableOn_exp_mul_Ioi (by linarith) 0) hderiv_pt).2
    simpa only [G, LaplaceTransform.realLaplaceTransform_def, μ, integral_neg] using hres
  have hH_deriv : ∀ s > 0, HasDerivAt H (κ ^ 2 * s / Real.sqrt (1 + κ ^ 2 * s ^ 2) - κ) s := by
    intro s _
    have harg : HasDerivAt (fun u => 1 + κ ^ 2 * u ^ 2) (2 * κ ^ 2 * s) s :=
      (((hasDerivAt_pow 2 s).const_mul (κ ^ 2)).const_add 1).congr_deriv (by ring)
    have hpos : 0 < 1 + κ ^ 2 * s ^ 2 := by positivity
    have hsq : HasDerivAt (fun u => Real.sqrt (1 + κ ^ 2 * u ^ 2))
        (κ ^ 2 * s / Real.sqrt (1 + κ ^ 2 * s ^ 2)) s :=
      (harg.sqrt hpos.ne').congr_deriv (by ring)
    exact hsq.sub (by simpa using (hasDerivAt_id s).const_mul κ)
  have hdiff_deriv : ∀ s > 0, HasDerivAt (fun u => G u - H u) 0 s := by
    intro s hs
    have h1 := (hG_deriv s hs).sub (hH_deriv s hs)
    rw [realLaplaceTransform_besselJ_one hκ hs] at h1
    exact h1.congr_deriv (by ring)
  have hdiff_const : ∀ s > 0, G s - H s = G σ - H σ := by
    intro s hs
    rcases lt_trichotomy s σ with hlt | rfl | hgt
    · obtain ⟨_, _, hmv⟩ := exists_hasDerivAt_eq_slope (fun u => G u - H u) (fun _ => 0) hlt
        (fun u hu => (hdiff_deriv u (lt_of_lt_of_le hs hu.1)).continuousAt.continuousWithinAt)
        (fun u hu => hdiff_deriv u (hs.trans hu.1))
      linarith [(div_eq_zero_iff.mp hmv.symm).resolve_right (by linarith : σ - s ≠ 0)]
    · rfl
    · obtain ⟨_, _, hmv⟩ := exists_hasDerivAt_eq_slope (fun u => G u - H u) (fun _ => 0) hgt
        (fun u hu => (hdiff_deriv u (lt_of_lt_of_le hσ hu.1)).continuousAt.continuousWithinAt)
        (fun u hu => hdiff_deriv u (hσ.trans hu.1))
      linarith [(div_eq_zero_iff.mp hmv.symm).resolve_right (by linarith : s - σ ≠ 0)]
  have hinv_lim : Tendsto (fun s : ℝ => 1 / (2 * κ * s)) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp
      (Tendsto.const_mul_atTop (r := 2 * κ) (by positivity) tendsto_id)).congr (fun s => by
      dsimp only [Function.comp_apply, id_eq]; rw [one_div])
  have hG_lim : Tendsto G atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun s => 1 / (2 * κ * s)) ?_ hinv_lim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    dsimp only [G]; rw [LaplaceTransform.realLaplaceTransform_def]
    calc
      ‖∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * besselKernel κ t‖
          ≤ ∫ t in Ioi (0 : ℝ), ‖Real.exp (-s * t) * besselKernel κ t‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi (0 : ℝ), (1 / (2 * κ)) * Real.exp (-s * t) := by
            refine setIntegral_mono_on (hK_int s hs).norm
              ((integrableOn_exp_mul_Ioi (by linarith) 0).const_mul (1 / (2 * κ)))
              measurableSet_Ioi fun t ht => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            nlinarith [abs_besselKernel_le hκ ht.le, Real.exp_pos (-s * t)]
      _ = 1 / (2 * κ * s) := by
            rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -s < 0) 0]
            simp only [mul_zero, Real.exp_zero]; field_simp [hκ.ne', hs.ne']
  have hH_lim : Tendsto H atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun s => 1 / (2 * κ * s)) ?_ hinv_lim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    dsimp only [H]
    have hsq_ge : κ * s ≤ Real.sqrt (1 + κ ^ 2 * s ^ 2) := by
      rw [← Real.sqrt_sq (mul_nonneg hκ.le hs.le)]; exact Real.sqrt_le_sqrt (by nlinarith)
    have hsum_pos : 0 < Real.sqrt (1 + κ ^ 2 * s ^ 2) + κ * s := by positivity
    have hrat : Real.sqrt (1 + κ ^ 2 * s ^ 2) - κ * s =
        1 / (Real.sqrt (1 + κ ^ 2 * s ^ 2) + κ * s) := by
      rw [eq_div_iff hsum_pos.ne']
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + κ ^ 2 * s ^ 2)]
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith), hrat]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hzero : G σ - H σ = 0 := tendsto_nhds_unique tendsto_const_nhds <|
    (by simpa using hG_lim.sub hH_lim : Tendsto (fun s => G s - H s) atTop (nhds 0)).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs; exact hdiff_const s hs)
  linarith

private lemma one_add_sq_mem_slitPlane {κ : ℝ} (hκ : 0 < κ) {s : ℂ} (hs : 0 < s.re) :
    1 + (κ : ℂ) ^ 2 * s ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : s.im = 0
  · left
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, sq, Complex.mul_im, him, mul_zero, sub_zero]
    have : 0 < 1 + κ ^ 2 * s.re ^ 2 := by positivity
    nlinarith
  · right
    simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, sq, Complex.mul_re, mul_zero, zero_mul, sub_zero, add_zero]
    rw [show κ * κ * (s.re * s.im + s.im * s.re) = 2 * κ ^ 2 * s.re * s.im by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hκ.ne')) hs.ne') him

private lemma integrableOn_exp_besselKernel {κ : ℝ} (hκ : 0 < κ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (besselKernel κ t : ℂ)) (Ioi 0) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hK_meas : AEStronglyMeasurable (fun t : ℝ => (besselKernel κ t : ℂ)) μ := by
    have hcont : ContinuousOn (fun t : ℝ => ((Real.besselJ 1 (t / κ) / t : ℝ) : ℂ)) (Ioi 0) :=
      Complex.continuous_ofReal.continuousOn.comp
        ((((by simpa using Real.continuous_besselJ_natCast 1 :
          Continuous (Real.besselJ 1)).comp (continuous_id.div_const κ)).continuousOn).div
          continuousOn_id (fun _ ht => ne_of_gt ht)) (Set.mapsTo_univ _ _)
    exact (hcont.aestronglyMeasurable measurableSet_Ioi).congr
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact congrArg Complex.ofReal (besselKernel_of_ne_zero ht.ne').symm)
  have hexp_c : Continuous fun t : ℝ => Complex.exp (-s * (t : ℂ)) := by fun_prop
  refine ((integrableOn_exp_mul_Ioi (by linarith : -s.re < 0) 0).const_mul (1 / (2 * κ))).mono'
    (hexp_c.aestronglyMeasurable.mul hK_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    show (-s * (t : ℂ)).re = -s.re * t by simp]
  nlinarith [abs_besselKernel_le hκ ht.le, Real.exp_pos (-s.re * t)]

/-- Complex unilateral Laplace transform of `besselKernel κ` on the open right half-plane
`{s : ℂ | 0 < s.re}` (Section 4.2.1):
`L{K^1_κ}(s) = (1 + κ² s²)^{1/2} - κ s`. -/
theorem laplaceTransform_besselKernel {κ : ℝ} (hκ : 0 < κ) {s : ℂ} (hs : 0 < s.re) :
    LaplaceTransform.laplaceTransform (besselKernel κ) s =
      (1 + (κ : ℂ) ^ 2 * s ^ 2) ^ (1 / 2 : ℂ) - (κ : ℂ) * s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let f : ℂ → ℂ := fun z => LaplaceTransform.laplaceTransform (besselKernel κ) z
  let g : ℂ → ℂ := fun z => (1 + (κ : ℂ) ^ 2 * z ^ 2) ^ (1 / 2 : ℂ) - (κ : ℂ) * z
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_preconn : IsPreconnected U := by
    refine Convex.isPreconnected fun z₁ hz₁ z₂ hz₂ a b ha hb hab => ?_
    change 0 < (a • z₁ + b • z₂).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hz1' : 0 < z₁.re := hz₁
    have hz2' : 0 < z₂.re := hz₂
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hK_meas : AEStronglyMeasurable (fun t : ℝ => (besselKernel κ t : ℂ)) μ := by
    have hcont : ContinuousOn (fun t : ℝ => ((Real.besselJ 1 (t / κ) / t : ℝ) : ℂ)) (Ioi 0) :=
      Complex.continuous_ofReal.continuousOn.comp
        ((((by simpa using Real.continuous_besselJ_natCast 1 :
          Continuous (Real.besselJ 1)).comp (continuous_id.div_const κ)).continuousOn).div
          continuousOn_id (fun _ ht => ne_of_gt ht)) (Set.mapsTo_univ _ _)
    exact (hcont.aestronglyMeasurable measurableSet_Ioi).congr
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact congrArg Complex.ofReal (besselKernel_of_ne_zero ht.ne').symm)
  have hf_diff : DifferentiableOn ℂ f U := by
    intro z₀ hz₀
    have hz₀_pos : 0 < z₀.re := hz₀
    set r := z₀.re / 2
    have hr : 0 < r := by positivity
    have hF_meas : ∀ᶠ z in 𝓝 z₀,
        AEStronglyMeasurable (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * (besselKernel κ t : ℂ))
          μ :=
      Eventually.of_forall fun z =>
        (show Continuous fun t : ℝ => Complex.exp (-z * (t : ℂ)) by
          fun_prop).aestronglyMeasurable.mul hK_meas
    have hF'_meas : AEStronglyMeasurable
        (fun t : ℝ => -(Complex.exp (-z₀ * (t : ℂ)) * (Real.besselJ 1 (t / κ) : ℂ))) μ := by
      have hc : Continuous fun t : ℝ =>
          -(Complex.exp (-z₀ * (t : ℂ)) * (Real.besselJ 1 (t / κ) : ℂ)) :=
        ((show Continuous fun t : ℝ => Complex.exp (-z₀ * (t : ℂ)) by fun_prop).mul
          (Complex.continuous_ofReal.comp
            ((by simpa using Real.continuous_besselJ_natCast 1 :
              Continuous (Real.besselJ 1)).comp (continuous_id.div_const κ)))).neg
      exact hc.aestronglyMeasurable
    have hbound : ∀ᵐ (t : ℝ) ∂μ, ∀ z ∈ Metric.ball z₀ r,
        ‖-(Complex.exp (-z * (t : ℂ)) * (Real.besselJ 1 (t / κ) : ℂ))‖ ≤ Real.exp (-r * t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hre_ge : r ≤ z.re := by
        have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
        dsimp only [r] at *; linarith [(abs_le.mp h1).1]
      have ht0 : 0 < t := ht
      rw [norm_neg, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        show (-z * (t : ℂ)).re = -z.re * t by simp]
      have hb : |Real.besselJ 1 (t / κ)| ≤ 1 := by
        simpa using Real.abs_besselJ_natCast_le_one 1 (t / κ)
      exact (mul_le_of_le_one_right (Real.exp_pos _).le hb).trans
        (Real.exp_le_exp.mpr (by nlinarith))
    have hderiv_pt : ∀ᵐ (t : ℝ) ∂μ, ∀ z ∈ Metric.ball z₀ r,
        HasDerivAt (fun w : ℂ => Complex.exp (-w * (t : ℂ)) * (besselKernel κ t : ℂ))
          (-(Complex.exp (-z * (t : ℂ)) * (Real.besselJ 1 (t / κ) : ℂ))) z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
      have hlin : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z :=
        ((hasDerivAt_id z).neg.mul_const (t : ℂ)).congr_deriv (by ring)
      have h1 : HasDerivAt (fun w : ℂ => Complex.exp (-w * (t : ℂ)))
          (-(t : ℂ) * Complex.exp (-z * (t : ℂ))) z := by simpa [mul_comm] using hlin.cexp
      refine (h1.mul_const (besselKernel κ t : ℂ)).congr_deriv ?_
      rw [besselKernel_of_ne_zero ht.ne']
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      push_cast; field_simp [htC]
    exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z₀ hr) hF_meas (integrableOn_exp_besselKernel hκ hz₀)
      hF'_meas hbound (integrableOn_exp_mul_Ioi (by linarith) 0) hderiv_pt).2).differentiableAt
      |>.differentiableWithinAt
  have hg_diff : DifferentiableOn ℂ g U := by
    intro z hz
    have hpoly : DifferentiableAt ℂ (fun w : ℂ => 1 + (κ : ℂ) ^ 2 * w ^ 2) z := by fun_prop
    exact ((hpoly.cpow_const (one_add_sq_mem_slitPlane hκ hz)).sub
      (by fun_prop)).differentiableWithinAt
  have hreal : ∀ σ : ℝ, 0 < σ → f (σ : ℂ) = g (σ : ℂ) := by
    intro σ hσ
    dsimp only [f, g]
    rw [LaplaceTransform.laplaceTransform_ofReal, realLaplaceTransform_besselKernel hκ hσ]
    have hsq : ((Real.sqrt (1 + κ ^ 2 * σ ^ 2) : ℝ) : ℂ) =
        (1 + (κ : ℂ) ^ 2 * (σ : ℂ) ^ 2) ^ (1 / 2 : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]; push_cast; rfl
    push_cast; rw [hsq]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), f z = g z := by
    let seq : ℕ → ℂ := fun n => (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have htend : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have hr : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            tendsto_one_div_add_atTop_nhds_zero_nat
        exact ((Complex.continuous_ofReal.tendsto 1).comp hr).congr (fun _ => rfl)
      · intro heq
        have hre := congrArg Complex.re heq
        simp only [seq, Complex.ofReal_re, Complex.one_re] at hre
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    exact htend.frequently
      ((Eventually.of_forall fun n : ℕ =>
        hreal (1 + 1 / ((n : ℝ) + 1)) (by positivity)).frequently)
  exact (hf_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hg_diff.analyticOnNhd hU_open) hU_preconn (by simp [U]) hfreq hs

/-- Nonvanishing of the return-to-equilibrium Laplace denominator on `{s : ℂ | 0 < s.re}`
(Section 4.2.1, eq. (4.7)). -/
theorem returnToEquilibrium_denom_ne_zero {τ0Sq ℓ κ : ℝ} (hτ : 0 < τ0Sq) (hℓ : 0 ≤ ℓ)
    (hκ : 0 < κ) {s : ℂ} (hs : 0 < s.re) :
    (τ0Sq : ℂ) * s ^ 2 + s * (ℓ : ℂ) * (1 + (κ : ℂ) ^ 2 * s ^ 2) ^ (1 / 2 : ℂ) + 1 ≠ 0 := by
  have hs_ne : s ≠ 0 := fun h => by simp [h] at hs
  intro hzero
  set w : ℂ := 1 + (κ : ℂ) ^ 2 * s ^ 2
  have hw_slit : w ∈ Complex.slitPlane := one_add_sq_mem_slitPlane hκ hs
  have hw_ne : w ≠ 0 := Complex.slitPlane_ne_zero hw_slit
  have hdiv : (τ0Sq : ℂ) * s + (ℓ : ℂ) * w ^ (1 / 2 : ℂ) + s⁻¹ = 0 := by
    have hmul : s * ((τ0Sq : ℂ) * s + (ℓ : ℂ) * w ^ (1 / 2 : ℂ) + s⁻¹) = 0 := by
      have : s * ((τ0Sq : ℂ) * s + (ℓ : ℂ) * w ^ (1 / 2 : ℂ) + s⁻¹) =
          (τ0Sq : ℂ) * s ^ 2 + s * (ℓ : ℂ) * w ^ (1 / 2 : ℂ) + 1 := by
        field_simp [hs_ne]
      rw [this]; exact hzero
    exact (mul_eq_zero.mp hmul).resolve_left hs_ne
  have hre0 := congrArg Complex.re hdiv
  simp only [Complex.add_re, Complex.zero_re, Complex.re_ofReal_mul] at hre0
  have h1 : 0 < τ0Sq * s.re := mul_pos hτ hs
  have h2 : 0 < (s⁻¹).re := by
    rw [Complex.inv_re]; exact div_pos hs (Complex.normSq_pos.mpr hs_ne)
  have h3 : 0 ≤ (w ^ (1 / 2 : ℂ)).re := by
    rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.exp_re]
    have harg_re : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
      have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [h12, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]; ring
    rw [harg_re]
    have harg_lt : w.arg < π := lt_of_le_of_ne (Complex.arg_le_pi w) fun hpi => by
      obtain ⟨hre_neg, him0⟩ := Complex.arg_eq_pi_iff.mp hpi
      rw [Complex.mem_slitPlane_iff] at hw_slit
      rcases hw_slit with hgt | hne <;> [linarith; exact hne him0]
    exact mul_nonneg (Real.exp_pos _).le
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith⟩).le
  linarith [mul_nonneg hℓ h3]

private lemma laplaceTransform_deriv_of_tendsto {f f' : ℝ → ℝ} {s : ℂ}
    (hcont : ContinuousOn f (Ici 0))
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hint : IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (Ioi 0))
    (hint' : IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (f' t : ℂ)) (Ioi 0))
    (htend : Tendsto (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) atTop (nhds 0)) :
    LaplaceTransform.laplaceTransform f' s =
      s * LaplaceTransform.laplaceTransform f s - (f 0 : ℂ) := by
  let g : ℝ → ℂ := fun t => Complex.exp (-s * (t : ℂ)) * (f t : ℂ)
  let g' : ℝ → ℂ := fun t =>
    -s * (Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) + Complex.exp (-s * (t : ℂ)) * (f' t : ℂ)
  have hg_cont : ContinuousOn g (Ici 0) :=
    (show Continuous fun t : ℝ => Complex.exp (-s * (t : ℂ)) by fun_prop).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn hcont)
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t ht
    have hlin : HasDerivAt (fun u : ℝ => -s * (u : ℂ)) (-s) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)
    have h1 : HasDerivAt (fun u : ℝ => Complex.exp (-s * (u : ℂ)))
        (-s * Complex.exp (-s * (t : ℂ))) t := by simpa [mul_comm] using hlin.cexp
    exact (h1.mul (hderiv t ht).ofReal_comp).congr_deriv (by dsimp only [g']; ring)
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    (hg_cont 0 Set.self_mem_Ici) hg_deriv ((hint.const_mul (-s)).add hint') htend
  have hg0 : g 0 = (f 0 : ℂ) := by simp [g]
  rw [hg0, zero_sub] at hftc
  have hsplit : ∫ t in Ioi (0 : ℝ), g' t =
      -s * LaplaceTransform.laplaceTransform f s + LaplaceTransform.laplaceTransform f' s := by
    rw [LaplaceTransform.laplaceTransform_def, LaplaceTransform.laplaceTransform_def]
    dsimp only [g']; rw [integral_add (hint.const_mul (-s)) hint', integral_const_mul]
  rw [hsplit] at hftc; linear_combination hftc

private lemma laplaceTransform_besselKernel_conv {κ : ℝ} (hκ : 0 < κ) {g : ℝ → ℝ} {s : ℂ}
    (hs : 0 < s.re)
    (hg_int : IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (g t : ℂ)) (Ioi 0)) :
    IntegrableOn (fun t : ℝ =>
        Complex.exp (-s * (t : ℂ)) *
          ((∫ u in (0 : ℝ)..t, besselKernel κ (t - u) * g u : ℝ) : ℂ)) (Ioi 0) ∧
      LaplaceTransform.laplaceTransform
          (fun t => ∫ u in (0 : ℝ)..t, besselKernel κ (t - u) * g u) s =
        LaplaceTransform.laplaceTransform (besselKernel κ) s *
          LaplaceTransform.laplaceTransform g s := by
  let f₁ : ℝ → ℂ := Set.indicator (Ioi (0 : ℝ))
    (fun v => Complex.exp (-s * (v : ℂ)) * (besselKernel κ v : ℂ))
  let f₂ : ℝ → ℂ := Set.indicator (Ioi (0 : ℝ))
    (fun u => Complex.exp (-s * (u : ℂ)) * (g u : ℂ))
  have hf₁_int : Integrable f₁ volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_besselKernel hκ hs)
  have hf₂_int : Integrable f₂ volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hg_int
  have hK_meas : Measurable (besselKernel κ) :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      ((((by simpa using Real.continuous_besselJ_natCast 1 :
        Continuous (Real.besselJ 1)).comp
          (continuous_id.div_const κ)).measurable).div measurable_id)
  have hf₁_meas : Measurable f₁ :=
    ((show Continuous fun v : ℝ => Complex.exp (-s * (v : ℂ)) by fun_prop).measurable.mul
      (Complex.continuous_ofReal.measurable.comp hK_meas)).indicator measurableSet_Ioi
  have hprod_meas : AEStronglyMeasurable
      (Function.uncurry fun t u : ℝ => f₁ (t - u) * f₂ u) (volume.prod volume) :=
    ((hf₁_meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mul
      hf₂_int.aestronglyMeasurable.comp_snd
  have hprod_int : Integrable
      (Function.uncurry fun t u : ℝ => f₁ (t - u) * f₂ u) (volume.prod volume) := by
    rw [MeasureTheory.integrable_prod_iff' hprod_meas]
    refine ⟨Eventually.of_forall fun u => (hf₁_int.comp_sub_right u).mul_const (f₂ u), ?_⟩
    have hnorm_eq : (fun u : ℝ => ∫ t : ℝ, ‖f₁ (t - u) * f₂ u‖) =
        fun u => (∫ v : ℝ, ‖f₁ v‖) * ‖f₂ u‖ := by
      ext u
      simp_rw [norm_mul, integral_mul_const]
      rw [MeasureTheory.integral_sub_right_eq_self (fun t => ‖f₁ t‖) u]
    have hnorm_int : Integrable (fun u : ℝ => ∫ t : ℝ, ‖f₁ (t - u) * f₂ u‖) volume := by
      rw [hnorm_eq]
      exact hf₂_int.norm.const_mul (∫ v : ℝ, ‖f₁ v‖)
    exact hnorm_int
  have hswap := MeasureTheory.integral_integral_swap hprod_int
  have hrhs_eval : (∫ u : ℝ, ∫ t : ℝ, f₁ (t - u) * f₂ u) =
      LaplaceTransform.laplaceTransform (besselKernel κ) s *
        LaplaceTransform.laplaceTransform g s := by
    have h1 : (∫ u : ℝ, ∫ t : ℝ, f₁ (t - u) * f₂ u) = (∫ v : ℝ, f₁ v) * (∫ u : ℝ, f₂ u) := by
      simp_rw [integral_mul_const, MeasureTheory.integral_sub_right_eq_self f₁, integral_const_mul]
    rw [h1, integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi,
      LaplaceTransform.laplaceTransform_def, LaplaceTransform.laplaceTransform_def]
  have hinner_pos : ∀ t > 0,
      ∫ u : ℝ, f₁ (t - u) * f₂ u =
        Complex.exp (-s * (t : ℂ)) *
          ((∫ u in (0 : ℝ)..t, besselKernel κ (t - u) * g u : ℝ) : ℂ) := by
    intro t ht
    have hae : ∀ᵐ (u : ℝ) ∂volume, u ≠ t := by
      rw [ae_iff]
      simp
    have hpt_ae : (fun u : ℝ => f₁ (t - u) * f₂ u) =ᵐ[volume]
        Set.indicator (Set.Ioc (0 : ℝ) t)
          (fun u => Complex.exp (-s * (t : ℂ)) * ((besselKernel κ (t - u) * g u : ℝ) : ℂ)) := by
      filter_upwards [hae] with u hu
      by_cases hu0 : 0 < u
      · by_cases hut : u < t
        · simp only [f₁, f₂, Set.indicator_of_mem, mem_Ioi, hu0, sub_pos.mpr hut, Set.mem_Ioc,
            hut.le, and_self]
          have hexp : Complex.exp (-s * ((t - u : ℝ) : ℂ)) * Complex.exp (-s * (u : ℂ)) =
              Complex.exp (-s * (t : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          calc
            Complex.exp (-s * ((t - u : ℝ) : ℂ)) * (besselKernel κ (t - u) : ℂ) *
                (Complex.exp (-s * (u : ℂ)) * (g u : ℂ))
                = (Complex.exp (-s * ((t - u : ℝ) : ℂ)) * Complex.exp (-s * (u : ℂ))) *
                    ((besselKernel κ (t - u) : ℂ) * (g u : ℂ)) := by ring
            _ = Complex.exp (-s * (t : ℂ)) * ((besselKernel κ (t - u) * g u : ℝ) : ℂ) := by
                  rw [hexp]; push_cast; rfl
        · have hnot1 : ¬ (0 < t - u) := by linarith
          have hnot2 : ¬ (0 < u ∧ u ≤ t) := fun h => hu (le_antisymm h.2 (not_lt.mp hut))
          simp [f₁, Set.indicator_of_notMem, mem_Ioi, Set.mem_Ioc, hnot1, hnot2]
      · simp [f₂, Set.indicator_of_notMem, mem_Ioi, Set.mem_Ioc, hu0]
    rw [integral_congr_ae hpt_ae, integral_indicator measurableSet_Ioc,
      integral_const_mul, integral_complex_ofReal, intervalIntegral.integral_of_le ht.le]
  have hinner_nonpos : ∀ t ≤ 0, ∫ u : ℝ, f₁ (t - u) * f₂ u = 0 := by
    intro t ht
    have hzero : (fun u : ℝ => f₁ (t - u) * f₂ u) = 0 := by
      ext u
      by_cases hu0 : 0 < u
      · simp [f₁, Set.indicator_of_notMem, mem_Ioi, show ¬ (0 < t - u) by linarith]
      · simp [f₂, Set.indicator_of_notMem, mem_Ioi, hu0]
    rw [hzero, Pi.zero_def, integral_zero]
  have houter_int : Integrable (fun t : ℝ => ∫ u : ℝ, f₁ (t - u) * f₂ u) volume :=
    hprod_int.integral_prod_left
  refine ⟨houter_int.integrableOn.congr_fun (fun t ht => hinner_pos t ht) measurableSet_Ioi, ?_⟩
  rw [LaplaceTransform.laplaceTransform_def, ← hrhs_eval, ← hswap]
  have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi houter_int
  have hcompl : ∫ t in (Ioi (0 : ℝ))ᶜ, ∫ u : ℝ, f₁ (t - u) * f₂ u = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi.compl fun t ht => hinner_nonpos t (not_lt.mp ht),
      integral_zero]
  rw [hcompl, add_zero] at hsplit
  exact (setIntegral_congr_fun measurableSet_Ioi fun t ht => (hinner_pos t ht).symm).trans hsplit

/-- Explicit Laplace-domain solution of the linear return-to-equilibrium integro-differential
equation (Section 4.2.1, eq. (4.7) `exRTE`):
`(τ_κ(0)² + ℓ κ) δ''(t) + ℓ (K^1_κ * δ')(t) + δ(t) = 0` with `δ(0) = δ₀`, `δ'(0) = 0`. -/
theorem returnToEquilibrium_laplace
    {τ0Sq ℓ κ δ₀ : ℝ} (hτ : 0 < τ0Sq) (hℓ : 0 ≤ ℓ) (hκ : 0 < κ)
    {s : ℂ} (hs : 0 < s.re) {δ : ℝ → ℝ}
    (hcont0 : ContinuousOn δ (Ici 0)) (hcont1 : ContinuousOn (deriv δ) (Ici 0))
    (hd1 : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt δ (deriv δ t) t)
    (hd2 : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (deriv δ) (deriv (deriv δ) t) t)
    (h0 : δ 0 = δ₀) (h0' : deriv δ 0 = 0)
    (hint0 : IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * ((δ t : ℝ) : ℂ)) (Ioi 0))
    (hint1 : IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * ((deriv δ t : ℝ) : ℂ))
      (Ioi 0))
    (hint2 : IntegrableOn
      (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * ((deriv (deriv δ) t : ℝ) : ℂ)) (Ioi 0))
    (htend0 : Tendsto (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * ((δ t : ℝ) : ℂ))
      atTop (nhds 0))
    (htend1 : Tendsto (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * ((deriv δ t : ℝ) : ℂ))
      atTop (nhds 0))
    (hide : ∀ t ∈ Ioi (0 : ℝ),
      (τ0Sq + ℓ * κ) * deriv (deriv δ) t +
        ℓ * (∫ u in (0 : ℝ)..t, besselKernel κ (t - u) * deriv δ u) + δ t = 0) :
    LaplaceTransform.laplaceTransform δ s =
      ((τ0Sq : ℂ) * s + (ℓ : ℂ) * (1 + (κ : ℂ) ^ 2 * s ^ 2) ^ (1 / 2 : ℂ)) /
        ((τ0Sq : ℂ) * s ^ 2 + s * (ℓ : ℂ) * (1 + (κ : ℂ) ^ 2 * s ^ 2) ^ (1 / 2 : ℂ) + 1) *
        (δ₀ : ℂ) := by
  have hL1 := laplaceTransform_deriv_of_tendsto hcont0 hd1 hint0 hint1 htend0
  rw [h0] at hL1
  have hL2 := laplaceTransform_deriv_of_tendsto hcont1 hd2 hint1 hint2 htend1
  rw [h0', Complex.ofReal_zero, sub_zero, hL1] at hL2
  obtain ⟨hconv_int, hLconv⟩ := laplaceTransform_besselKernel_conv hκ hs hint1
  rw [laplaceTransform_besselKernel hκ hs, hL1] at hLconv
  have hsum_zero :
      ((τ0Sq + ℓ * κ : ℝ) : ℂ) * LaplaceTransform.laplaceTransform (deriv (deriv δ)) s +
        (ℓ : ℂ) * LaplaceTransform.laplaceTransform
          (fun t => ∫ u in (0 : ℝ)..t, besselKernel κ (t - u) * deriv δ u) s +
        LaplaceTransform.laplaceTransform δ s = 0 := by
    have hadd12 : IntegrableOn (fun t : ℝ =>
        ((τ0Sq + ℓ * κ : ℝ) : ℂ) * (Complex.exp (-s * (t : ℂ)) * ((deriv (deriv δ) t : ℝ) : ℂ)) +
          (ℓ : ℂ) * (Complex.exp (-s * (t : ℂ)) *
            ((∫ u in (0 : ℝ)..t, besselKernel κ (t - u) * deriv δ u : ℝ) : ℂ))) (Ioi 0) :=
      (hint2.const_mul _).add (hconv_int.const_mul _)
    rw [LaplaceTransform.laplaceTransform_def, LaplaceTransform.laplaceTransform_def,
      LaplaceTransform.laplaceTransform_def, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint2.const_mul _) (hconv_int.const_mul _), ← integral_add hadd12 hint0]
    have hzero_int : ∫ t in Ioi (0 : ℝ),
        ((((τ0Sq + ℓ * κ : ℝ) : ℂ) * (Complex.exp (-s * (t : ℂ)) * ((deriv (deriv δ) t : ℝ) : ℂ)) +
          (ℓ : ℂ) * (Complex.exp (-s * (t : ℂ)) *
            ((∫ u in (0 : ℝ)..t, besselKernel κ (t - u) * deriv δ u : ℝ) : ℂ))) +
          Complex.exp (-s * (t : ℂ)) * (δ t : ℂ)) =
        ∫ _ in Ioi (0 : ℝ), (0 : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have hidC := congrArg Complex.ofReal (hide t ht)
      push_cast at hidC ⊢
      linear_combination Complex.exp (-s * (t : ℂ)) * hidC
    rw [hzero_int, integral_zero]
  rw [hL2, hLconv] at hsum_zero
  push_cast at hsum_zero
  have hden := returnToEquilibrium_denom_ne_zero hτ hℓ hκ hs
  have hlin : ((τ0Sq : ℂ) * s ^ 2 + s * (ℓ : ℂ) * (1 + (κ : ℂ) ^ 2 * s ^ 2) ^ (1 / 2 : ℂ) + 1) *
      LaplaceTransform.laplaceTransform δ s =
      ((τ0Sq : ℂ) * s + (ℓ : ℂ) * (1 + (κ : ℂ) ^ 2 * s ^ 2) ^ (1 / 2 : ℂ)) * (δ₀ : ℂ) := by
    linear_combination hsum_zero
  have hdiv : LaplaceTransform.laplaceTransform δ s =
      (((τ0Sq : ℂ) * s + (ℓ : ℂ) * (1 + (κ : ℂ) ^ 2 * s ^ 2) ^ (1 / 2 : ℂ)) * (δ₀ : ℂ)) /
        ((τ0Sq : ℂ) * s ^ 2 + s * (ℓ : ℂ) * (1 + (κ : ℂ) ^ 2 * s ^ 2) ^ (1 / 2 : ℂ) + 1) :=
    (eq_div_iff_mul_eq hden).mpr (by linear_combination hlin)
  rw [hdiv, mul_div_right_comm]

/-! ### Section 4.3.1: Periodic Explicit Solutions for a Fixed Floating Object (Prop. 4.1) -/

/-- Branch formula for `ζ` in Proposition 4.1 (Section 4.3.1, L994-996) in `X = x ∓ ℓ`. -/
def fixedLinearZetaBranch (k ω ζc qc ζs qs X t : ℝ) : ℝ :=
  (k / 2) * ((ζc + qc) * Real.cos (k * X - ω * t) + (ζc - qc) * Real.cos (k * X + ω * t) +
    (ζs + qs) * Real.sin (k * X - ω * t) + (ζs - qs) * Real.sin (k * X + ω * t))

/-- Branch formula for `q` in Proposition 4.1 (Section 4.3.1, L997-999) in `X = x ∓ ℓ`. -/
def fixedLinearQBranch (k ω ζc qc ζs qs X t : ℝ) : ℝ :=
  (ω / 2) * ((ζc + qc) * Real.cos (k * X - ω * t) - (ζc - qc) * Real.cos (k * X + ω * t) +
    (ζs + qs) * Real.sin (k * X - ω * t) - (ζs - qs) * Real.sin (k * X + ω * t))

/-- Exterior surface elevation `ζ(t, x)` in Proposition 4.1 (`X = x - ℓ` for `x ≥ 0`,
`X = x + ℓ` for `x < 0`). -/
def fixedLinearZeta (ℓ k ω ζP_c ζM_c ζs qP_s qM_s qc t x : ℝ) : ℝ :=
  if 0 ≤ x then fixedLinearZetaBranch k ω ζP_c qc ζs qP_s (x - ℓ) t
  else fixedLinearZetaBranch k ω ζM_c qc ζs qM_s (x + ℓ) t

/-- Exterior discharge `q(t, x)` in Proposition 4.1 (`X = x - ℓ` for `x ≥ 0`, `X = x + ℓ` for
`x < 0`). -/
def fixedLinearQ (ℓ k ω ζP_c ζM_c ζs qP_s qM_s qc t x : ℝ) : ℝ :=
  if 0 ≤ x then fixedLinearQBranch k ω ζP_c qc ζs qP_s (x - ℓ) t
  else fixedLinearQBranch k ω ζM_c qc ζs qM_s (x + ℓ) t

/-- Mean interior discharge `⟨q_i⟩(t) = ω (q^c cos(ω t) - ζ^s sin(ω t))` (Prop. 4.1, L1013). -/
def fixedLinearQi (ω qc ζs t : ℝ) : ℝ :=
  ω * (qc * Real.cos (ω * t) - ζs * Real.sin (ω * t))

theorem fixedLinearZetaBranch_def (k ω ζc qc ζs qs X t : ℝ) :
    fixedLinearZetaBranch k ω ζc qc ζs qs X t =
      (k / 2) * ((ζc + qc) * Real.cos (k * X - ω * t) + (ζc - qc) * Real.cos (k * X + ω * t) +
        (ζs + qs) * Real.sin (k * X - ω * t) + (ζs - qs) * Real.sin (k * X + ω * t)) := by rfl

theorem fixedLinearQBranch_def (k ω ζc qc ζs qs X t : ℝ) :
    fixedLinearQBranch k ω ζc qc ζs qs X t =
      (ω / 2) * ((ζc + qc) * Real.cos (k * X - ω * t) - (ζc - qc) * Real.cos (k * X + ω * t) +
        (ζs + qs) * Real.sin (k * X - ω * t) - (ζs - qs) * Real.sin (k * X + ω * t)) := by rfl

@[simp]
theorem fixedLinearQi_apply (ω qc ζs t : ℝ) :
    fixedLinearQi ω qc ζs t = ω * (qc * Real.cos (ω * t) - ζs * Real.sin (ω * t)) := by rfl

private lemma hasDerivAt_cos_lin (a b x : ℝ) :
    HasDerivAt (fun s => Real.cos (a + b * s)) (-b * Real.sin (a + b * x)) x := by
  have h := (Real.hasDerivAt_cos (a + b * x)).comp x (((hasDerivAt_id x).const_mul b).const_add a)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_sin_lin (a b x : ℝ) :
    HasDerivAt (fun s => Real.sin (a + b * s)) (b * Real.cos (a + b * x)) x := by
  have h := (Real.hasDerivAt_sin (a + b * x)).comp x (((hasDerivAt_id x).const_mul b).const_add a)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_cos_sub_t (k ω X t : ℝ) :
    HasDerivAt (fun s => Real.cos (k * X - ω * s)) (ω * Real.sin (k * X - ω * t)) t := by
  simpa [sub_eq_add_neg, neg_mul] using hasDerivAt_cos_lin (k * X) (-ω) t

private lemma hasDerivAt_sin_sub_t (k ω X t : ℝ) :
    HasDerivAt (fun s => Real.sin (k * X - ω * s)) (-ω * Real.cos (k * X - ω * t)) t := by
  simpa [sub_eq_add_neg, neg_mul] using hasDerivAt_sin_lin (k * X) (-ω) t

private lemma hasDerivAt_cos_add_x (k a X : ℝ) :
    HasDerivAt (fun y => Real.cos (k * y + a)) (-k * Real.sin (k * X + a)) X := by
  have h := (Real.hasDerivAt_cos (k * X + a)).comp X (((hasDerivAt_id X).const_mul k).add_const a)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_sin_add_x (k a X : ℝ) :
    HasDerivAt (fun y => Real.sin (k * y + a)) (k * Real.cos (k * X + a)) X := by
  have h := (Real.hasDerivAt_sin (k * X + a)).comp X (((hasDerivAt_id X).const_mul k).add_const a)
  exact h.congr_deriv (by ring)

private lemma fixedLinearBranch_pde {κ k ω ζc qc ζs qs : ℝ}
    (hdisp : ω ^ 2 = k ^ 2 / (1 + κ ^ 2 * k ^ 2)) (X t : ℝ) :
    deriv (fun s => fixedLinearZetaBranch k ω ζc qc ζs qs X s) t +
      deriv (fun y => fixedLinearQBranch k ω ζc qc ζs qs y t) X = 0 ∧
    deriv (fun s => fixedLinearQBranch k ω ζc qc ζs qs X s) t -
      κ ^ 2 * deriv (fun y => deriv (fun z =>
        deriv (fun s => fixedLinearQBranch k ω ζc qc ζs qs z s) t) y) X +
      deriv (fun y => fixedLinearZetaBranch k ω ζc qc ζs qs y t) X = 0 := by
  have hcs_x : ∀ y, HasDerivAt (fun u => Real.cos (k * u - ω * t))
      (-k * Real.sin (k * y - ω * t)) y :=
    fun y => by simpa [sub_eq_add_neg] using hasDerivAt_cos_add_x k (-ω * t) y
  have hss_x : ∀ y, HasDerivAt (fun u => Real.sin (k * u - ω * t))
      (k * Real.cos (k * y - ω * t)) y :=
    fun y => by simpa [sub_eq_add_neg] using hasDerivAt_sin_add_x k (-ω * t) y
  have hζt : HasDerivAt (fun s => fixedLinearZetaBranch k ω ζc qc ζs qs X s)
      ((k * ω / 2) * ((ζc + qc) * Real.sin (k * X - ω * t) -
        (ζc - qc) * Real.sin (k * X + ω * t) -
        (ζs + qs) * Real.cos (k * X - ω * t) + (ζs - qs) * Real.cos (k * X + ω * t))) t :=
    ((((((hasDerivAt_cos_sub_t k ω X t).const_mul (ζc + qc)).add
      ((hasDerivAt_cos_lin (k * X) ω t).const_mul (ζc - qc))).add
      ((hasDerivAt_sin_sub_t k ω X t).const_mul (ζs + qs))).add
      ((hasDerivAt_sin_lin (k * X) ω t).const_mul (ζs - qs))).const_mul (k / 2)).congr_deriv
      (by ring)
  have hqx : HasDerivAt (fun y => fixedLinearQBranch k ω ζc qc ζs qs y t)
      ((k * ω / 2) * (-(ζc + qc) * Real.sin (k * X - ω * t) +
        (ζc - qc) * Real.sin (k * X + ω * t) +
        (ζs + qs) * Real.cos (k * X - ω * t) - (ζs - qs) * Real.cos (k * X + ω * t))) X :=
    ((((((hcs_x X).const_mul (ζc + qc)).sub
      ((hasDerivAt_cos_add_x k (ω * t) X).const_mul (ζc - qc))).add
      ((hss_x X).const_mul (ζs + qs))).sub
      ((hasDerivAt_sin_add_x k (ω * t) X).const_mul (ζs - qs))).const_mul (ω / 2)).congr_deriv
      (by ring)
  have hqt_fun : (fun z => deriv (fun s => fixedLinearQBranch k ω ζc qc ζs qs z s) t) =
      fun z => (ω ^ 2 / 2) * ((ζc + qc) * Real.sin (k * z - ω * t) +
        (ζc - qc) * Real.sin (k * z + ω * t) -
        (ζs + qs) * Real.cos (k * z - ω * t) - (ζs - qs) * Real.cos (k * z + ω * t)) := by
    ext z
    exact (((((((hasDerivAt_cos_sub_t k ω z t).const_mul (ζc + qc)).sub
      ((hasDerivAt_cos_lin (k * z) ω t).const_mul (ζc - qc))).add
      ((hasDerivAt_sin_sub_t k ω z t).const_mul (ζs + qs))).sub
      ((hasDerivAt_sin_lin (k * z) ω t).const_mul (ζs - qs))).const_mul (ω / 2)).congr_deriv
      (by ring)).deriv
  have hqt_dx_fun :
      (fun y => deriv (fun z => deriv (fun s => fixedLinearQBranch k ω ζc qc ζs qs z s) t) y) =
      fun y => (k * ω ^ 2 / 2) * ((ζc + qc) * Real.cos (k * y - ω * t) +
        (ζc - qc) * Real.cos (k * y + ω * t) +
        (ζs + qs) * Real.sin (k * y - ω * t) + (ζs - qs) * Real.sin (k * y + ω * t)) := by
    rw [hqt_fun]; ext y
    exact (((((((hss_x y).const_mul (ζc + qc)).add
      ((hasDerivAt_sin_add_x k (ω * t) y).const_mul (ζc - qc))).sub
      ((hcs_x y).const_mul (ζs + qs))).sub
      ((hasDerivAt_cos_add_x k (ω * t) y).const_mul (ζs - qs))).const_mul (ω ^ 2 / 2)).congr_deriv
      (by ring)).deriv
  have hqt_dxx :
      deriv (fun y => deriv (fun z =>
        deriv (fun s => fixedLinearQBranch k ω ζc qc ζs qs z s) t) y) X =
      -(k ^ 2 * ω ^ 2 / 2) * ((ζc + qc) * Real.sin (k * X - ω * t) +
        (ζc - qc) * Real.sin (k * X + ω * t) -
        (ζs + qs) * Real.cos (k * X - ω * t) - (ζs - qs) * Real.cos (k * X + ω * t)) := by
    rw [hqt_dx_fun]
    exact (((((((hcs_x X).const_mul (ζc + qc)).add
      ((hasDerivAt_cos_add_x k (ω * t) X).const_mul (ζc - qc))).add
      ((hss_x X).const_mul (ζs + qs))).add
      ((hasDerivAt_sin_add_x k (ω * t) X).const_mul (ζs - qs))).const_mul
      (k * ω ^ 2 / 2)).congr_deriv (by ring)).deriv
  have hζx : HasDerivAt (fun y => fixedLinearZetaBranch k ω ζc qc ζs qs y t)
      (-(k ^ 2 / 2) * ((ζc + qc) * Real.sin (k * X - ω * t) +
        (ζc - qc) * Real.sin (k * X + ω * t) -
        (ζs + qs) * Real.cos (k * X - ω * t) - (ζs - qs) * Real.cos (k * X + ω * t))) X :=
    ((((((hcs_x X).const_mul (ζc + qc)).add
      ((hasDerivAt_cos_add_x k (ω * t) X).const_mul (ζc - qc))).add
      ((hss_x X).const_mul (ζs + qs))).add
      ((hasDerivAt_sin_add_x k (ω * t) X).const_mul (ζs - qs))).const_mul (k / 2)).congr_deriv
      (by ring)
  have hdisp_mul : (1 + κ ^ 2 * k ^ 2) * ω ^ 2 = k ^ 2 := by
    have hpos : (1 + κ ^ 2 * k ^ 2 : ℝ) ≠ 0 := by positivity
    rw [hdisp]; field_simp [hpos]
  refine ⟨by rw [hζt.deriv, hqx.deriv]; ring, ?_⟩
  rw [congrFun hqt_fun X, hqt_dxx, hζx.deriv]
  set S := (ζc + qc) * Real.sin (k * X - ω * t) + (ζc - qc) * Real.sin (k * X + ω * t) -
    (ζs + qs) * Real.cos (k * X - ω * t) - (ζs - qs) * Real.cos (k * X + ω * t)
  have : ω ^ 2 / 2 * S - κ ^ 2 * (-(k ^ 2 * ω ^ 2 / 2) * S) + -(k ^ 2 / 2) * S =
      ((1 + κ ^ 2 * k ^ 2) * ω ^ 2 - k ^ 2) * (S / 2) := by ring
  rw [this, hdisp_mul, sub_self, zero_mul]

/-- **Proposition 4.1** (Section 4.3.1, L985-1022):
For `ℓ > 0`, `κ : ℝ`, `k ≠ 0`, `ω` with `ω² = k² / (1 + κ² k²)`, and any
`(ζ_+^c, ζ_-^c, ζ^s, q_+^s, q_-^s, q^c) ∈ ℝ^6`, `(ζ, q)` solves PDE (4.8) on `E_+ ∪ E_-`,
transmission conditions (4.9), initial data (L1004-1008), and forced ODE (4.10). -/
theorem proposition_fixed_linear_periodic_solution
    {ℓ κ k ω ζP_c ζM_c ζs qP_s qM_s qc : ℝ}
    (hℓ : 0 < ℓ) (hk : k ≠ 0) (hdisp : ω ^ 2 = k ^ 2 / (1 + κ ^ 2 * k ^ 2)) :
    let ζ := fixedLinearZeta ℓ k ω ζP_c ζM_c ζs qP_s qM_s qc
    let q := fixedLinearQ ℓ k ω ζP_c ζM_c ζs qP_s qM_s qc
    let qi := fixedLinearQi ω qc ζs
    (∀ t x, x ∈ exteriorDomain ℓ →
      deriv (fun s => ζ s x) t + deriv (fun y => q t y) x = 0 ∧
      deriv (fun s => q s x) t -
        κ ^ 2 * deriv (fun y => deriv (fun z => deriv (fun s => q s z) t) y) x +
        deriv (fun y => ζ t y) x = 0) ∧
    (∀ t, jump ℓ (q t) = 0 ∧ avg ℓ (q t) = qi t) ∧
    (∀ x, 0 ≤ x →
      ζ 0 x = k * ζP_c * Real.cos (k * (x - ℓ)) + k * ζs * Real.sin (k * (x - ℓ)) ∧
      q 0 x = ω * qc * Real.cos (k * (x - ℓ)) + ω * qP_s * Real.sin (k * (x - ℓ))) ∧
    (∀ x, x < 0 →
      ζ 0 x = k * ζM_c * Real.cos (k * (x + ℓ)) + k * ζs * Real.sin (k * (x + ℓ)) ∧
      q 0 x = ω * qc * Real.cos (k * (x + ℓ)) + ω * qM_s * Real.sin (k * (x + ℓ))) ∧
    (∀ α₀ : ℝ, α₀ ≠ 0 →
      qc = -(qP_s - qM_s) / (2 * ℓ * α₀ * k) →
      ζs = (ζP_c - ζM_c) / (2 * ℓ * α₀ * k) →
      (∀ t, α₀ * deriv qi t =
        -(1 / (2 * ℓ)) *
          ((ζ t ℓ + κ ^ 2 * deriv (fun s => deriv (fun u => ζ u ℓ) s) t) -
           (ζ t (-ℓ) + κ ^ 2 * deriv (fun s => deriv (fun u => ζ u (-ℓ)) s) t))) ∧
      qi 0 = ω * qc) := by
  intro ζ q qi
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t x hx
    simp only [mem_exteriorDomain] at hx
    rcases hx with hlt | hgt
    · have hx_neg : x < 0 := by linarith
      have hnhds : Iio (0 : ℝ) ∈ 𝓝 x := Iio_mem_nhds hx_neg
      have hζ_loc : (fun y => ζ t y) =ᶠ[𝓝 x]
          fun y => fixedLinearZetaBranch k ω ζM_c qc ζs qM_s (y + ℓ) t := by
        filter_upwards [hnhds] with y hy; simp [ζ, fixedLinearZeta, not_le.mpr hy]
      have hq_loc : (fun y => q t y) =ᶠ[𝓝 x]
          fun y => fixedLinearQBranch k ω ζM_c qc ζs qM_s (y + ℓ) t := by
        filter_upwards [hnhds] with y hy; simp [q, fixedLinearQ, not_le.mpr hy]
      have hqt_loc : (fun z => deriv (fun s => q s z) t) =ᶠ[𝓝 x]
          fun z => deriv (fun s => fixedLinearQBranch k ω ζM_c qc ζs qM_s (z + ℓ) s) t := by
        filter_upwards [hnhds] with z hz; simp [q, fixedLinearQ, not_le.mpr hz]
      have hd1_loc : (fun y => deriv (fun z => deriv (fun s => q s z) t) y) =ᶠ[𝓝 x]
          fun y => deriv (fun z =>
            deriv (fun s => fixedLinearQBranch k ω ζM_c qc ζs qM_s z s) t) (y + ℓ) := by
        filter_upwards [hqt_loc.eventually_nhds] with y hy
        rw [Filter.EventuallyEq.deriv_eq hy,
          deriv_comp_add_const (fun z =>
            deriv (fun s => fixedLinearQBranch k ω ζM_c qc ζs qM_s z s) t) ℓ y]
      have hqx_eq : deriv (fun y => q t y) x =
          deriv (fun y => fixedLinearQBranch k ω ζM_c qc ζs qM_s y t) (x + ℓ) := by
        rw [hq_loc.deriv_eq,
          deriv_comp_add_const (fun y => fixedLinearQBranch k ω ζM_c qc ζs qM_s y t) ℓ x]
      have hζx_eq : deriv (fun y => ζ t y) x =
          deriv (fun y => fixedLinearZetaBranch k ω ζM_c qc ζs qM_s y t) (x + ℓ) := by
        rw [hζ_loc.deriv_eq,
          deriv_comp_add_const (fun y => fixedLinearZetaBranch k ω ζM_c qc ζs qM_s y t) ℓ x]
      have hd2_eq : deriv (fun y => deriv (fun z => deriv (fun s => q s z) t) y) x =
          deriv (fun y => deriv (fun z =>
            deriv (fun s => fixedLinearQBranch k ω ζM_c qc ζs qM_s z s) t) y) (x + ℓ) := by
        rw [hd1_loc.deriv_eq,
          deriv_comp_add_const (fun y => deriv (fun z =>
            deriv (fun s => fixedLinearQBranch k ω ζM_c qc ζs qM_s z s) t) y) ℓ x]
      rw [show deriv (fun s => ζ s x) t =
          deriv (fun s => fixedLinearZetaBranch k ω ζM_c qc ζs qM_s (x + ℓ) s) t by
          simp [ζ, fixedLinearZeta, not_le.mpr hx_neg],
        hqx_eq,
        show deriv (fun s => q s x) t =
          deriv (fun s => fixedLinearQBranch k ω ζM_c qc ζs qM_s (x + ℓ) s) t by
          simp [q, fixedLinearQ, not_le.mpr hx_neg],
        hd2_eq, hζx_eq]
      exact fixedLinearBranch_pde hdisp (x + ℓ) t
    · have hx_pos : 0 < x := by linarith
      have hnhds : Ioi (0 : ℝ) ∈ 𝓝 x := Ioi_mem_nhds hx_pos
      have hζ_loc : (fun y => ζ t y) =ᶠ[𝓝 x]
          fun y => fixedLinearZetaBranch k ω ζP_c qc ζs qP_s (y - ℓ) t := by
        filter_upwards [hnhds] with y hy; simp [ζ, fixedLinearZeta, le_of_lt hy]
      have hq_loc : (fun y => q t y) =ᶠ[𝓝 x]
          fun y => fixedLinearQBranch k ω ζP_c qc ζs qP_s (y - ℓ) t := by
        filter_upwards [hnhds] with y hy; simp [q, fixedLinearQ, le_of_lt hy]
      have hqt_loc : (fun z => deriv (fun s => q s z) t) =ᶠ[𝓝 x]
          fun z => deriv (fun s => fixedLinearQBranch k ω ζP_c qc ζs qP_s (z - ℓ) s) t := by
        filter_upwards [hnhds] with z hz; simp [q, fixedLinearQ, le_of_lt hz]
      have hd1_loc : (fun y => deriv (fun z => deriv (fun s => q s z) t) y) =ᶠ[𝓝 x]
          fun y => deriv (fun z =>
            deriv (fun s => fixedLinearQBranch k ω ζP_c qc ζs qP_s z s) t) (y - ℓ) := by
        filter_upwards [hqt_loc.eventually_nhds] with y hy
        rw [Filter.EventuallyEq.deriv_eq hy,
          deriv_comp_sub_const (fun z =>
            deriv (fun s => fixedLinearQBranch k ω ζP_c qc ζs qP_s z s) t) ℓ y]
      have hqx_eq : deriv (fun y => q t y) x =
          deriv (fun y => fixedLinearQBranch k ω ζP_c qc ζs qP_s y t) (x - ℓ) := by
        rw [hq_loc.deriv_eq,
          deriv_comp_sub_const (fun y => fixedLinearQBranch k ω ζP_c qc ζs qP_s y t) ℓ x]
      have hζx_eq : deriv (fun y => ζ t y) x =
          deriv (fun y => fixedLinearZetaBranch k ω ζP_c qc ζs qP_s y t) (x - ℓ) := by
        rw [hζ_loc.deriv_eq,
          deriv_comp_sub_const (fun y => fixedLinearZetaBranch k ω ζP_c qc ζs qP_s y t) ℓ x]
      have hd2_eq : deriv (fun y => deriv (fun z => deriv (fun s => q s z) t) y) x =
          deriv (fun y => deriv (fun z =>
            deriv (fun s => fixedLinearQBranch k ω ζP_c qc ζs qP_s z s) t) y) (x - ℓ) := by
        rw [hd1_loc.deriv_eq,
          deriv_comp_sub_const (fun y => deriv (fun z =>
            deriv (fun s => fixedLinearQBranch k ω ζP_c qc ζs qP_s z s) t) y) ℓ x]
      rw [show deriv (fun s => ζ s x) t =
          deriv (fun s => fixedLinearZetaBranch k ω ζP_c qc ζs qP_s (x - ℓ) s) t by
          simp [ζ, fixedLinearZeta, le_of_lt hx_pos],
        hqx_eq,
        show deriv (fun s => q s x) t =
          deriv (fun s => fixedLinearQBranch k ω ζP_c qc ζs qP_s (x - ℓ) s) t by
          simp [q, fixedLinearQ, le_of_lt hx_pos],
        hd2_eq, hζx_eq]
      exact fixedLinearBranch_pde hdisp (x - ℓ) t
  · intro t
    have hqP : q t ℓ = qi t := by
      simp only [q, qi, fixedLinearQ, hℓ.le, ↓reduceIte, sub_self, fixedLinearQBranch_def,
        fixedLinearQi_apply, mul_zero, zero_sub, zero_add, Real.cos_neg, Real.sin_neg]; ring
    have hqM : q t (-ℓ) = qi t := by
      simp only [q, qi, fixedLinearQ, show ¬ (0 ≤ -ℓ) by linarith, ↓reduceIte, neg_add_cancel,
        fixedLinearQBranch_def, fixedLinearQi_apply, mul_zero, zero_sub, zero_add,
        Real.cos_neg, Real.sin_neg]; ring
    simp only [jump_apply, avg_apply, hqP, hqM]; constructor <;> ring
  · intro x hx
    simp only [ζ, q, fixedLinearZeta, fixedLinearQ, hx, ↓reduceIte, fixedLinearZetaBranch_def,
      fixedLinearQBranch_def, mul_zero, sub_zero, add_zero]; constructor <;> ring
  · intro x hx
    simp only [ζ, q, fixedLinearZeta, fixedLinearQ, not_le.mpr hx, ↓reduceIte,
      fixedLinearZetaBranch_def, fixedLinearQBranch_def, mul_zero, sub_zero, add_zero]
    constructor <;> ring
  · intro α₀ hα₀ hqc hζs
    have hdisp_inv : 1 - κ ^ 2 * ω ^ 2 = ω ^ 2 / k ^ 2 := by
      have hpos : (1 + κ ^ 2 * k ^ 2 : ℝ) ≠ 0 := by positivity
      rw [hdisp]; field_simp [hpos, hk]; ring
    have hζP_fun : (fun s => ζ s ℓ) =
        fun s => (k * ζP_c) * Real.cos (ω * s) - (k * qP_s) * Real.sin (ω * s) := by
      ext s
      simp only [ζ, fixedLinearZeta, hℓ.le, ↓reduceIte, sub_self, fixedLinearZetaBranch_def,
        mul_zero, zero_sub, zero_add, Real.cos_neg, Real.sin_neg]; ring
    have hζM_fun : (fun s => ζ s (-ℓ)) =
        fun s => (k * ζM_c) * Real.cos (ω * s) - (k * qM_s) * Real.sin (ω * s) := by
      ext s
      simp only [ζ, fixedLinearZeta, show ¬ (0 ≤ -ℓ) by linarith, ↓reduceIte, neg_add_cancel,
        fixedLinearZetaBranch_def, mul_zero, zero_sub, zero_add, Real.cos_neg, Real.sin_neg]; ring
    have htrig_d : ∀ a b t : ℝ,
        HasDerivAt (fun s => a * Real.cos (ω * s) - b * Real.sin (ω * s))
          (-ω * a * Real.sin (ω * t) - ω * b * Real.cos (ω * t)) t := by
      intro a b t
      have hc : HasDerivAt (fun s => Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t := by
        simpa [zero_add] using hasDerivAt_cos_lin 0 ω t
      have hs : HasDerivAt (fun s => Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
        simpa [zero_add] using hasDerivAt_sin_lin 0 ω t
      exact ((hc.const_mul a).sub (hs.const_mul b)).congr_deriv (by ring)
    have htrig_dd : ∀ a b t : ℝ,
        deriv (fun s => deriv (fun u => a * Real.cos (ω * u) - b * Real.sin (ω * u)) s) t =
          -ω ^ 2 * (a * Real.cos (ω * t) - b * Real.sin (ω * t)) := by
      intro a b t
      have hd1 : (fun s => deriv (fun u => a * Real.cos (ω * u) - b * Real.sin (ω * u)) s) =
          fun s => (-ω * b) * Real.cos (ω * s) - (ω * a) * Real.sin (ω * s) := by
        ext s; rw [(htrig_d a b s).deriv]; ring
      rw [hd1, (htrig_d (-ω * b) (ω * a) t).deriv]; ring
    have hqi_d : ∀ t, deriv qi t = -ω ^ 2 * (qc * Real.sin (ω * t) + ζs * Real.cos (ω * t)) := by
      intro t
      exact (((htrig_d qc ζs t).const_mul ω).congr_deriv (by ring)).deriv
    refine ⟨fun t => ?_, by simp [qi, fixedLinearQi_apply]⟩
    rw [hqi_d t, congrFun hζP_fun t, congrFun hζM_fun t, hζP_fun, hζM_fun,
      htrig_dd, htrig_dd, hqc, hζs]
    have hfactor :
        (k * ζP_c * Real.cos (ω * t) - k * qP_s * Real.sin (ω * t) +
          κ ^ 2 * (-ω ^ 2 * (k * ζP_c * Real.cos (ω * t) - k * qP_s * Real.sin (ω * t)))) -
        (k * ζM_c * Real.cos (ω * t) - k * qM_s * Real.sin (ω * t) +
          κ ^ 2 * (-ω ^ 2 * (k * ζM_c * Real.cos (ω * t) - k * qM_s * Real.sin (ω * t)))) =
        (1 - κ ^ 2 * ω ^ 2) * k *
          ((ζP_c - ζM_c) * Real.cos (ω * t) - (qP_s - qM_s) * Real.sin (ω * t)) := by ring
    rw [hfactor, hdisp_inv]
    field_simp [hℓ.ne', hα₀, hk]; ring

end Papers.arxiv_2307_01749
