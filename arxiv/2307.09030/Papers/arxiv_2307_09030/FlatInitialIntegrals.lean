module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eldad Bettelheim, "Whitham Approach to
   Certain Large Fluctuation Problems in Statistical Mechanics", arXiv:2307.09030 (v1),
   https://arxiv.org/abs/2307.09030. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2307_09030.FlatInitialEvolution
public import «Papers».arxiv_2307_09030.SteepestDescentWhitham

import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Flat Initial Conditions: Singular Integrals and General-$t$ Saddle-Point Verification

This module formalizes the integral and saddle-point verification part of Section 6 (*Example for
Flat Initial Conditions*, Eqs. 6.5–6.7) of Eldad Bettelheim, *Whitham Approach to Certain Large
Fluctuation Problems in Statistical Mechanics* (`arXiv:2307.09030v1`), building on
`Papers.arxiv-2307.09030.FlatInitialEvolution` and `Papers.arxiv-2307.09030.SteepestDescentWhitham`:

1. **$t = 1$ Singular Integral Evaluation (Eq. 6.5)**:
   Using the explicit antiderivative for $m'(\mu) = -4\mu$, we prove
   `t1_singular_integral_eval` ($\int_{-\kappa}^{\kappa} \frac{-4\mu}{\mu - i v / 2}
   \frac{d\mu}{2\pi} = |v| - \frac{2}{\pi}(2\kappa + v \arctan\frac{v}{2\kappa})$), reconcile it
   via integration by parts (`t1_ibp_eq`) with `t1HodographIntegral` from Eq. `(5.26)`
   (`t1_eq6_5_connects_t1HodographIntegral`), match it with `outerPosition κ 1 v`
   (`t1_eq6_5_hodograph_match`), and refute the omitted absolute value $|v|$ for $v < 0$ in
   printed Eq. `(6.5)` (`t1_eq6_5_neg_v_erratum`).
2. **General-$t$ FTC Evaluations and Inner Saddle-Point Verification (Eqs. 6.6–6.7)**:
   We evaluate the exact general-$t$ hodograph integrals with $R_2(\mu)$ via `mkVR2` and `mkVW`
   (`flat_ftc_integral1_eval`, `flat_ftc_integral2_eval`), prove the closed-form inner values
   `inner_mkVR2_eq` and `inner_quotient_eq`, verify both coupled saddle-point equations on
   $0 < |x| < \frac{4\kappa}{\pi\beta(t)}$ (`eq6_7_8_inner_general`, `eq6_7_8_inner_pos_x`),
   bridge directly back to `dwSingCoeff = 0` (`eq6_7_8_inner_dwSing_zero`), and witness the
   sign discrepancy in printed Eqs. `(6.6)`–`(6.7)` (`printed_eq6_7_8_sign_counterexample`).

## Main declarations

* `Papers.«arxiv-2307.09030».t1_singular_integral_eval`, `Papers.«arxiv-2307.09030».t1_ibp_eq`,
  `Papers.«arxiv-2307.09030».t1_eq6_5_hodograph_match`,
  `Papers.«arxiv-2307.09030».t1_eq6_5_connects_t1HodographIntegral`,
  `Papers.«arxiv-2307.09030».t1_eq6_5_neg_v_erratum`: $t = 1$ singular integral evaluation,
  bridge to Section 5.1, and $v < 0$ discrepancy.
* `Papers.«arxiv-2307.09030».mkVR2`, `Papers.«arxiv-2307.09030».mkVW`,
  `Papers.«arxiv-2307.09030».flat_ftc_integral1_eval`,
  `Papers.«arxiv-2307.09030».flat_ftc_integral2_eval`,
  `Papers.«arxiv-2307.09030».inner_mkVR2_eq`, `Papers.«arxiv-2307.09030».inner_quotient_eq`,
  `Papers.«arxiv-2307.09030».eq6_7_8_inner_general`,
  `Papers.«arxiv-2307.09030».eq6_7_8_inner_pos_x`,
  `Papers.«arxiv-2307.09030».eq6_7_8_inner_dwSing_zero`,
  `Papers.«arxiv-2307.09030».printed_eq6_7_8_sign_counterexample`: general-$t$ integral
  evaluations, inner saddle-point verification, `dwSingCoeff` bridge, and Eqs. `(6.6)`–`(6.7)`
  discrepancy.

## Source correspondence

* `WhithamArxiv2.tex` (`arXiv:2307.09030v1`), Section 6
  (`ExampleSection`, lines 645–658): Eqs. `(6.5)`–`(6.7)` (with Eqs. `(6.1)`–`(6.4)` in
  `Papers.arxiv-2307.09030.FlatInitialEvolution`).

## Formalization Notes

* Eq. `(6.5)` (line 649): printed RHS reads
  $v - \frac{2}{\pi}(2\kappa + v\arctan\frac{v}{2\kappa})$, omitting the absolute value $|v|$
  required when $v < 0$ (`t1_eq6_5_neg_v_erratum`).
* Eqs. `(6.6)`–`(6.7)` (line 656): printed $\arg$ numerator reverses the branch difference as
  $\sqrt{\kappa - \lambda_2} - \sqrt{\kappa - \lambda_1}$ instead of
  $\sqrt{\kappa - \lambda_1} - \sqrt{\kappa - \lambda_2}$ and omits the velocity sign factor
  $\sigma_v = \mathrm{sgn}(v)$ (`printed_eq6_7_8_sign_counterexample`).
-/

public section

namespace Papers.arxiv_2307_09030

open Filter Topology

/-! ### Part A: `t = 1` Singular Integral Evaluation and Eq. (6.5) -/

section T1SingularIntegral

private lemma ae_ne (c : ℝ) : ∀ᵐ x ∂MeasureTheory.volume, x ≠ c := by
  rw [MeasureTheory.ae_iff, show {x : ℝ | ¬x ≠ c} = {c} by ext; simp]
  exact MeasureTheory.measure_singleton c

private lemma ofReal_hasDerivAt (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)

private lemma mem_slitPlane_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inr hz)

private lemma sub_shift_im {μ s v : ℝ} :
    ((μ : ℂ) - (Complex.I * (v : ℂ) / 2 - (s : ℂ))).im = -v / 2 := by simp; ring

private lemma sub_shift_ne_zero {μ s v : ℝ} (hv : v ≠ 0) :
    (μ : ℂ) - (Complex.I * (v : ℂ) / 2 - (s : ℂ)) ≠ 0 :=
  Complex.slitPlane_ne_zero (mem_slitPlane_of_im_ne_zero
    (by rw [sub_shift_im]; exact div_ne_zero (neg_ne_zero.mpr hv) two_ne_zero))

private lemma arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have hlt := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [← Complex.tan_arg z, Real.arctan_tan hlt.1 hlt.2]

private lemma star_arg_of_re_pos {z : ℂ} (hz : 0 < z.re) : (star z).arg = -z.arg :=
  Complex.arg_conj z ▸ ite_eq_right_iff.mpr fun _ ↦ by
    linarith [(abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))).2, Real.pi_pos]

/-- Exact evaluation of the `t = 1` singular Cauchy integral for `m'(μ) = -4μ` over `[-κ, κ]`
(Eq. `6.5`): for all `κ > 0` and all `v : ℝ`,
`∫_{-κ}^{κ} ((-4μ) / (μ - i v / 2)) dμ / (2π) = |v| - (2 / π)(2κ + v arctan(v / (2κ)))`. -/
theorem t1_singular_integral_eval {κ : ℝ} (hκ : 0 < κ) (v : ℝ) :
    (∫ μ in (-κ)..κ,
      ((-4 * (μ : ℂ)) / ((μ : ℂ) - Complex.I * (v : ℂ) / 2)) / (2 * (Real.pi : ℂ))) =
      ((|v| - (2 / Real.pi) * (2 * κ + v * Real.arctan (v / (2 * κ))) : ℝ) : ℂ) := by
  by_cases hv : v = 0
  · subst hv
    have hcongr : (∫ μ in (-κ)..κ,
        ((-4 * (μ : ℂ)) / ((μ : ℂ) - Complex.I * ((0 : ℝ) : ℂ) / 2)) /
          (2 * (Real.pi : ℂ))) =
        ∫ _ in (-κ)..κ, (-(2 : ℂ) / (Real.pi : ℂ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_ne 0] with μ hμ _
      simp only [Complex.ofReal_zero, mul_zero, zero_div, sub_zero]
      field_simp [Complex.ofReal_ne_zero.mpr hμ, Real.pi_ne_zero]
      ring
    rw [abs_zero, hcongr, intervalIntegral.integral_const, Complex.real_smul]
    push_cast; field_simp [Real.pi_ne_zero]; ring
  · let F : ℝ → ℂ := fun μ ↦ -(2 : ℂ) / (Real.pi : ℂ) * (μ : ℂ) -
      (Complex.I * (v : ℂ) / (Real.pi : ℂ)) * Complex.log ((μ : ℂ) - Complex.I * (v : ℂ) / 2)
    have hne : ∀ μ : ℝ, (μ : ℂ) - Complex.I * (v : ℂ) / 2 ≠ 0 := fun μ ↦ by
      simpa only [Complex.ofReal_zero, sub_zero] using sub_shift_ne_zero (μ := μ) (s := 0) hv
    have hderiv : ∀ μ ∈ Set.uIcc (-κ) κ, HasDerivAt F
        (((-4 * (μ : ℂ)) / ((μ : ℂ) - Complex.I * (v : ℂ) / 2)) / (2 * (Real.pi : ℂ))) μ := by
      intro μ _
      have hlog : HasDerivAt (fun y : ℝ ↦ Complex.log ((y : ℂ) - Complex.I * (v : ℂ) / 2))
          (((μ : ℂ) - Complex.I * (v : ℂ) / 2)⁻¹) μ := by
        simpa only [Function.comp_def, one_smul] using (Complex.hasDerivAt_log
          (mem_slitPlane_of_im_ne_zero (by simp [hv]))).scomp μ
          ((ofReal_hasDerivAt μ).sub_const _)
      refine (((ofReal_hasDerivAt μ).const_mul (-(2 : ℂ) / (Real.pi : ℂ))).sub
        (hlog.const_mul (Complex.I * (v : ℂ) / (Real.pi : ℂ)))).congr_deriv ?_
      set d : ℂ := (μ : ℂ) - Complex.I * (v : ℂ) / 2; have hd_ne : d ≠ 0 := hne μ
      change -(2 : ℂ) / (Real.pi : ℂ) * 1 - (Complex.I * (v : ℂ) / (Real.pi : ℂ)) * d⁻¹ =
        (-4 * (μ : ℂ) / d) / (2 * (Real.pi : ℂ))
      field_simp [hd_ne, Real.pi_ne_zero]; dsimp [d]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((((continuous_const.mul
      Complex.continuous_ofReal).div (Complex.continuous_ofReal.sub continuous_const) hne).div_const
      _).intervalIntegrable _ _)]
    set zPlus : ℂ := (κ : ℂ) - Complex.I * (v : ℂ) / 2
    set zMinus : ℂ := ((-κ : ℝ) : ℂ) - Complex.I * (v : ℂ) / 2
    have hz_star : zMinus = -(star zPlus) := by apply Complex.ext <;> simp [zPlus, zMinus, neg_div]
    have hz_re : 0 < zPlus.re := by simp [zPlus, hκ]
    have harg_pos : zPlus.arg = -Real.arctan (v / (2 * κ)) := by
      rw [arg_eq_arctan_of_re_pos hz_re, show zPlus.im / zPlus.re = -(v / (2 * κ)) by
        simp [zPlus]; ring, Real.arctan_neg]
    have hlog_diff : Complex.log zPlus - Complex.log zMinus = Complex.I *
        (((if 0 ≤ v then (1 : ℝ) else -1) * Real.pi - 2 * Real.arctan (v / (2 * κ)) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [Complex.log_re, hz_star]
      · simp only [Complex.sub_im, Complex.log_im, Complex.mul_im, Complex.I_re, Complex.ofReal_re,
          zero_mul, Complex.I_im, Complex.ofReal_im, one_mul, zero_add]
        rw [hz_star]; rcases lt_or_gt_of_ne hv with hv_neg | hv_pos <;>
          [rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simp [zPlus]; linarith),
             ite_eq_right_iff.mpr fun h ↦ absurd hv_neg h.not_gt];
           rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simp [zPlus]; linarith),
             ite_eq_left_iff.mpr fun h ↦ absurd hv_pos.le h]] <;>
          (rw [star_arg_of_re_pos hz_re, harg_pos]; ring)
    rw [show F κ - F (-κ) = -(4 * (κ : ℂ) / (Real.pi : ℂ)) - (Complex.I * (v : ℂ) /
        (Real.pi : ℂ)) * (Complex.log zPlus - Complex.log zMinus) by
      dsimp only [F, zPlus, zMinus]; push_cast; ring, hlog_diff]
    rcases lt_or_gt_of_ne hv with hv_neg | hv_pos <;>
      [rw [abs_of_neg hv_neg, ite_eq_right_iff.mpr fun h ↦ absurd hv_neg h.not_gt];
       rw [abs_of_pos hv_pos, ite_eq_left_iff.mpr fun h ↦ absurd hv_pos.le h]] <;>
      (push_cast; field_simp [Real.pi_ne_zero]; ring_nf; simp [Complex.I_sq]; ring)

/-- Integration by parts connecting the `t = 1` hodograph kernel `2(κ^2 - μ^2)/(μ - i v/2)^2`
with `dμ / (2π i)` (Eq. `5.26`) to the Eq. `(6.5)` singular integral with `dμ / (2π)`. -/
theorem t1_ibp_eq {κ v : ℝ} (hv : v ≠ 0) :
    (∫ μ in (-κ)..κ,
      ((2 * ((κ : ℂ) ^ 2 - (μ : ℂ) ^ 2)) / ((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2) /
        (2 * (Real.pi : ℂ) * Complex.I)) =
      -Complex.I * ∫ μ in (-κ)..κ,
        ((-4 * (μ : ℂ)) / ((μ : ℂ) - Complex.I * (v : ℂ) / 2)) / (2 * (Real.pi : ℂ)) := by
  have hne : ∀ μ : ℝ, (μ : ℂ) - Complex.I * (v : ℂ) / 2 ≠ 0 := fun μ ↦ by
    simpa only [Complex.ofReal_zero, sub_zero] using sub_shift_ne_zero (μ := μ) (s := 0) hv
  let G : ℝ → ℂ := fun μ ↦ ((2 * ((κ : ℂ) ^ 2 - (μ : ℂ) ^ 2)) /
    ((μ : ℂ) - Complex.I * (v : ℂ) / 2)) / (2 * (Real.pi : ℂ) * Complex.I)
  let g₁ : ℝ → ℂ := fun μ ↦
    ((-4 * (μ : ℂ)) / ((μ : ℂ) - Complex.I * (v : ℂ) / 2)) / (2 * (Real.pi : ℂ) * Complex.I)
  let g₂ : ℝ → ℂ := fun μ ↦ ((2 * ((κ : ℂ) ^ 2 - (μ : ℂ) ^ 2)) /
    ((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2) / (2 * (Real.pi : ℂ) * Complex.I)
  have hderiv : ∀ μ ∈ Set.uIcc (-κ) κ, HasDerivAt G (g₁ μ - g₂ μ) μ := fun μ _ ↦ by
    have hnum : HasDerivAt (fun y : ℝ ↦ 2 * ((κ : ℂ) ^ 2 - (y : ℂ) ^ 2)) (-4 * (μ : ℂ)) μ :=
      ((((ofReal_hasDerivAt μ).pow 2).const_sub ((κ : ℂ) ^ 2)).const_mul 2).congr_deriv
        (by simp; ring)
    refine ((hnum.div ((ofReal_hasDerivAt μ).sub_const _) (hne μ)).div_const _).congr_deriv ?_
    dsimp [g₁, g₂]; field_simp [hne μ, Real.pi_ne_zero, Complex.I_ne_zero]
  have hint₁ : IntervalIntegrable g₁ MeasureTheory.volume (-κ) κ := (((continuous_const.mul
    Complex.continuous_ofReal).div (Complex.continuous_ofReal.sub continuous_const) hne).div_const
    _).intervalIntegrable _ _
  have hint₂ : IntervalIntegrable g₂ MeasureTheory.volume (-κ) κ := (((continuous_const.mul
    (continuous_const.sub (Complex.continuous_ofReal.pow 2))).div ((Complex.continuous_ofReal.sub
      continuous_const).pow 2) (fun μ ↦ pow_ne_zero 2 (hne μ))).div_const _).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint₁.sub hint₂)
  rw [show G κ - G (-κ) = 0 by simp [G], intervalIntegral.integral_sub hint₁ hint₂] at hftc
  rw [show (∫ μ in (-κ)..κ, g₂ μ) = ∫ μ in (-κ)..κ, g₁ μ by linear_combination -hftc,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun μ _ ↦ ?_
  dsimp [g₁]; field_simp [hne μ, Real.pi_ne_zero, Complex.I_ne_zero]
  rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; ring

/-- Hodograph matching at `t = 1`: `outerPosition κ 1 v` equals `σ_v` times the Eq. `(6.5)`
singular integral over `[-κ, κ]`, reconciling Eq. `(6.4)` with Eq. `(6.5)`. -/
theorem t1_eq6_5_hodograph_match {κ : ℝ} (hκ : 0 < κ) (v : ℝ) :
    (outerPosition κ 1 v : ℂ) =
      ((if 0 ≤ v then (1 : ℝ) else -1 : ℝ) : ℂ) *
        ∫ μ in (-κ)..κ,
          ((-4 * (μ : ℂ)) / ((μ : ℂ) - Complex.I * (v : ℂ) / 2)) / (2 * (Real.pi : ℂ)) := by
  rw [t1_singular_integral_eval hκ v, outerPosition_apply]
  rcases le_or_gt 0 v with hv | hv <;>
    [rw [abs_of_nonneg hv, ite_eq_left_iff.mpr fun h ↦ absurd hv h];
     rw [abs_of_neg hv, ite_eq_right_iff.mpr fun h ↦ absurd hv h.not_gt]] <;> (push_cast; ring)

/-- Cross-section bridge between Section 5.1 (`t1HodographIntegral`, Eq. `5.26`) and
Section 6 (Eqs. `6.4`–`6.5`): with `m(μ) = 2(κ^2 - μ^2)`, `S = [(-κ, κ)]`, and `σ = i σ_v`
(absorbing the `2π i` vs `2π` contour factor), `outerPosition κ 1 v = σ * t1HodographIntegral`
for all `κ > 0` and `v ≠ 0`. -/
theorem t1_eq6_5_connects_t1HodographIntegral {κ v : ℝ} (hκ : 0 < κ) (hv : v ≠ 0) :
    let m : ℝ → ℂ := fun μ ↦ 2 * ((κ : ℂ) ^ 2 - (μ : ℂ) ^ 2)
    let σ : ℂ := Complex.I * ((if 0 ≤ v then (1 : ℝ) else -1 : ℝ) : ℂ)
    (outerPosition κ 1 v : ℂ) = σ * t1HodographIntegral m [(-κ, κ)] v := by
  intro m σ
  rw [t1_eq6_5_hodograph_match hκ v, t1HodographIntegral_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [t1_ibp_eq hv]
  set σv : ℂ := ((if 0 ≤ v then (1 : ℝ) else -1 : ℝ) : ℂ)
  set J : ℂ := ∫ μ in (-κ)..κ,
    ((-4 * (μ : ℂ)) / ((μ : ℂ) - Complex.I * (v : ℂ) / 2)) / (2 * (Real.pi : ℂ))
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  dsimp only [σ]
  calc
    σv * J = -(σv * J * Complex.I ^ 2) := by rw [hI]; ring
    _ = (Complex.I * σv) * (-Complex.I * J) := by ring

/-- Erratum counterexample for literal Eq. `(6.5)` at `κ = 1`, `v = -2`: the integral yields
`|-2| - (2/π)(2 + (-2) arctan(-1))`, whereas printed Eq. `(6.5)` writes `v` in place of `|v|`. -/
theorem t1_eq6_5_neg_v_erratum :
    (∫ μ in (-1 : ℝ)..1,
      ((-4 * (μ : ℂ)) / ((μ : ℂ) - Complex.I * (-2 : ℂ) / 2)) / (2 * (Real.pi : ℂ))) ≠
      (((-2 : ℝ) - (2 / Real.pi) *
        (2 * (1 : ℝ) + (-2 : ℝ) * Real.arctan ((-2 : ℝ) / (2 * (1 : ℝ)))) : ℝ) : ℂ) := by
  rw [show (-1 : ℝ) = -(1 : ℝ) by ring, show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num,
    t1_singular_integral_eval one_pos (-2)]
  intro h; have hr := Complex.ofReal_inj.mp h; norm_num at hr

end T1SingularIntegral

/-! ### Part B: General-`t` FTC Integrals, Eqs. (6.6)–(6.7), and Sign Discrepancy -/

section GeneralTHodograph

/-- Two-sheeted spectral curve `R₂(μ) = √(μ - λ₁) √(μ - λ₂)` for `λ₁,₂ = i v / 2 ∓ s`. -/
noncomputable def mkVR2 (v s : ℝ) (μ : ℂ) : ℂ :=
  Complex.sqrt (μ - (Complex.I * (v : ℂ) / 2 - (s : ℂ))) *
    Complex.sqrt (μ - (Complex.I * (v : ℂ) / 2 + (s : ℂ)))

/-- Unfolding identity for `mkVR2`. -/
theorem mkVR2_def : mkVR2 = fun (v s : ℝ) (μ : ℂ) ↦
    Complex.sqrt (μ - (Complex.I * (v : ℂ) / 2 - (s : ℂ))) *
      Complex.sqrt (μ - (Complex.I * (v : ℂ) / 2 + (s : ℂ))) := (rfl)

/-- Pointwise evaluation identity for `mkVR2`. -/
theorem mkVR2_apply (v s : ℝ) (μ : ℂ) : mkVR2 v s μ =
    Complex.sqrt (μ - (Complex.I * (v : ℂ) / 2 - (s : ℂ))) *
      Complex.sqrt (μ - (Complex.I * (v : ℂ) / 2 + (s : ℂ))) := (rfl)

/-- `mkVR2` matches `spectralR2 (i v / 2 - s) (i v / 2 + s)` from Section 5.1. -/
theorem mkVR2_eq_spectralR2 (v s : ℝ) (μ : ℂ) :
    mkVR2 v s μ = spectralR2 (Complex.I * (v : ℂ) / 2 - (s : ℂ))
      (Complex.I * (v : ℂ) / 2 + (s : ℂ)) μ := by
  rw [mkVR2_apply, spectralR2_apply]

/-- `mkVR2` matches `riemannInvariant₁` and `riemannInvariant₂` when `s = √(ρ x t)`. -/
theorem mkVR2_eq_riemannInvariant (ρ v : ℝ → ℝ → ℝ) (x t : ℝ) (μ : ℂ) :
    mkVR2 (v x t) (Real.sqrt (ρ x t)) μ =
      Complex.sqrt (μ - riemannInvariant₁ ρ v x t) *
        Complex.sqrt (μ - riemannInvariant₂ ρ v x t) := by
  simp only [mkVR2_apply, riemannInvariant₁_apply, riemannInvariant₂_apply]

/-- Sum of branch roots `W(μ) = √(μ - λ₁) + √(μ - λ₂)` appearing in antiderivatives. -/
noncomputable def mkVW (v s : ℝ) (μ : ℂ) : ℂ :=
  Complex.sqrt (μ - (Complex.I * (v : ℂ) / 2 - (s : ℂ))) +
    Complex.sqrt (μ - (Complex.I * (v : ℂ) / 2 + (s : ℂ)))

/-- Unfolding identity for `mkVW`. -/
theorem mkVW_def : mkVW = fun (v s : ℝ) (μ : ℂ) ↦
    Complex.sqrt (μ - (Complex.I * (v : ℂ) / 2 - (s : ℂ))) +
      Complex.sqrt (μ - (Complex.I * (v : ℂ) / 2 + (s : ℂ))) := (rfl)

/-- Pointwise evaluation identity for `mkVW`. -/
theorem mkVW_apply (v s : ℝ) (μ : ℂ) : mkVW v s μ =
    Complex.sqrt (μ - (Complex.I * (v : ℂ) / 2 - (s : ℂ))) +
      Complex.sqrt (μ - (Complex.I * (v : ℂ) / 2 + (s : ℂ))) := (rfl)

private lemma sqrt_eq_exp {z : ℂ} (hz : z ≠ 0) :
    Complex.sqrt z = Complex.exp (Complex.log z / 2) := by
  change z ^ (2⁻¹ : ℂ) = _; rw [Complex.cpow_def_of_ne_zero hz, div_eq_mul_inv]

private lemma complex_sqrt_sq {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ^ 2 = z := by
  rw [sqrt_eq_exp hz, ← Complex.exp_nat_mul]; push_cast
  rw [show (2 : ℂ) * (Complex.log z / 2) = Complex.log z by ring, Complex.exp_log hz]

private lemma complex_sqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 :=
  (sqrt_eq_exp hz) ▸ Complex.exp_ne_zero _

private lemma complex_sqrt_re_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < (Complex.sqrt z).re := by
  rw [sqrt_eq_exp (Complex.slitPlane_ne_zero hz), Complex.exp_re]
  simp only [Complex.div_ofNat_im, Complex.log_im]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Complex.neg_pi_lt_arg z],
    by linarith [Complex.arg_lt_pi_iff.mpr ((Complex.mem_slitPlane_iff.mp hz).imp le_of_lt id)]⟩)

private lemma complex_sqrt_im_neg {z : ℂ} (hz : z.im < 0) : (Complex.sqrt z).im < 0 := by
  rw [sqrt_eq_exp fun h ↦ by simp [h] at hz, Complex.exp_im]
  simp only [Complex.div_ofNat_im, Complex.log_im]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (Real.sin_neg_of_neg_of_neg_pi_lt
    (div_neg_of_neg_of_pos (Complex.arg_neg_iff.mpr hz) two_pos)
    (by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]))

private lemma complex_sqrt_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (Complex.sqrt z).im := by
  have harg : 0 < z.arg := by rcases lt_trichotomy z.arg 0 with h | h | h <;>
    [linarith [Complex.arg_neg_iff.mp h]; linarith [(Complex.arg_eq_zero_iff.mp h).2]; exact h]
  rw [sqrt_eq_exp fun h ↦ by simp [h] at hz, Complex.exp_im]
  simp only [Complex.div_ofNat_im, Complex.log_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (div_pos harg two_pos)
    (by linarith [Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne'), Real.pi_pos]))

private lemma complex_sqrt_neg_star {z : ℂ} (hz : z.im ≠ 0) :
    Complex.sqrt (-star z) =
      -Complex.I * (if z.im < 0 then (1 : ℂ) else -1) * star (Complex.sqrt z) := by
  set w : ℂ := -Complex.I * (if z.im < 0 then (1 : ℂ) else -1) * star (Complex.sqrt z)
  have hns : -star z ∈ Complex.slitPlane := mem_slitPlane_of_im_ne_zero (by simpa using hz)
  have hre : 0 < w.re := by rcases lt_or_gt_of_ne hz with h | h <;>
    [simpa [w, h, Complex.mul_re, Complex.star_def] using complex_sqrt_im_neg h;
     simpa [w, h.not_gt, Complex.mul_re, Complex.star_def] using complex_sqrt_im_pos h]
  have hi : (if z.im < 0 then (1 : ℂ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
  have hsq : w ^ 2 = Complex.sqrt (-star z) ^ 2 := by
    rw [show w ^ 2 = Complex.I ^ 2 * (if z.im < 0 then (1 : ℂ) else -1) ^ 2 *
        star (Complex.sqrt z ^ 2) by
          dsimp [w]; rw [mul_pow, mul_pow, ← map_pow (starRingEnd ℂ)]; ring,
      Complex.I_sq, hi, complex_sqrt_sq fun h ↦ hz (by simp [h]),
      complex_sqrt_sq (Complex.slitPlane_ne_zero hns)]; ring
  rcases mul_eq_zero.mp (show (Complex.sqrt (-star z) - w) *
      (Complex.sqrt (-star z) + w) = 0 by linear_combination -hsq) with h | h
  · linear_combination h
  · have h1 := congrArg Complex.re h; have h2 := complex_sqrt_re_pos hns
    simp only [Complex.add_re, Complex.zero_re] at h1; linarith

private lemma sub_shift_plus_im {μ s v : ℝ} :
    ((μ : ℂ) - (Complex.I * (v : ℂ) / 2 + (s : ℂ))).im = -v / 2 := by
  simpa using sub_shift_im (μ := μ) (s := -s) (v := v)

private lemma sub_shift_plus_ne_zero {μ s v : ℝ} (hv : v ≠ 0) :
    (μ : ℂ) - (Complex.I * (v : ℂ) / 2 + (s : ℂ)) ≠ 0 := by
  simpa using sub_shift_ne_zero (μ := μ) (s := -s) hv

private lemma sub_shift_slit (μ s : ℝ) {v : ℝ} (hv : v ≠ 0) :
    (μ : ℂ) - (Complex.I * (v : ℂ) / 2 - (s : ℂ)) ∈ Complex.slitPlane :=
  mem_slitPlane_of_im_ne_zero
    (by rw [sub_shift_im]; exact div_ne_zero (neg_ne_zero.mpr hv) two_ne_zero)

private lemma sub_shift_plus_slit (μ s : ℝ) {v : ℝ} (hv : v ≠ 0) :
    (μ : ℂ) - (Complex.I * (v : ℂ) / 2 + (s : ℂ)) ∈ Complex.slitPlane :=
  mem_slitPlane_of_im_ne_zero
    (by rw [sub_shift_plus_im]; exact div_ne_zero (neg_ne_zero.mpr hv) two_ne_zero)

private lemma mkVR2_sq {μ s v : ℝ} (hv : v ≠ 0) :
    mkVR2 v s (μ : ℂ) ^ 2 = ((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2 := by
  rw [mkVR2_apply, mul_pow, complex_sqrt_sq (sub_shift_ne_zero hv),
    complex_sqrt_sq (sub_shift_plus_ne_zero hv)]; ring

private lemma mkVR2_ne_zero {μ s v : ℝ} (hv : v ≠ 0) : mkVR2 v s (μ : ℂ) ≠ 0 :=
  mkVR2_apply v s (μ : ℂ) ▸ mul_ne_zero (complex_sqrt_ne_zero (sub_shift_ne_zero hv))
    (complex_sqrt_ne_zero (sub_shift_plus_ne_zero hv))

private lemma mkV_neg_reflect (μ s v : ℝ) :
    ((-μ : ℝ) : ℂ) - (Complex.I * (v : ℂ) / 2 - (s : ℂ)) =
      -star ((μ : ℂ) - (Complex.I * (v : ℂ) / 2 + (s : ℂ))) ∧
    ((-μ : ℝ) : ℂ) - (Complex.I * (v : ℂ) / 2 + (s : ℂ)) =
      -star ((μ : ℂ) - (Complex.I * (v : ℂ) / 2 - (s : ℂ))) :=
  ⟨by apply Complex.ext <;> simp [neg_div]; ring, by apply Complex.ext <;> simp [neg_div]; ring⟩

private lemma mkVR2_neg {μ s v : ℝ} (hv : v ≠ 0) :
    mkVR2 v s ((-μ : ℝ) : ℂ) = -star (mkVR2 v s (μ : ℂ)) := by
  obtain ⟨hz₁, hz₂⟩ := mkV_neg_reflect μ s v
  have him : -v / 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hv) two_ne_zero
  rw [mkVR2_apply, mkVR2_apply, hz₁, hz₂, complex_sqrt_neg_star (by rwa [sub_shift_plus_im]),
    complex_sqrt_neg_star (by rwa [sub_shift_im]), sub_shift_plus_im, sub_shift_im, star_mul]
  set c : ℂ := if -v / 2 < 0 then 1 else -1
  have hc2 : c ^ 2 = 1 := by dsimp [c]; split_ifs <;> norm_num
  set u₁ := Complex.sqrt ((μ : ℂ) - (Complex.I * (v : ℂ) / 2 + (s : ℂ)))
  set u₂ := Complex.sqrt ((μ : ℂ) - (Complex.I * (v : ℂ) / 2 - (s : ℂ)))
  rw [show (-Complex.I * c * star u₁) * (-Complex.I * c * star u₂) =
      Complex.I ^ 2 * c ^ 2 * (star u₁ * star u₂) by ring, Complex.I_sq, hc2]; ring

private lemma mkVW_neg {μ s v : ℝ} (hv : v ≠ 0) :
    mkVW v s ((-μ : ℝ) : ℂ) =
      -Complex.I * (if 0 ≤ v then (1 : ℂ) else -1) * star (mkVW v s (μ : ℂ)) := by
  obtain ⟨hz₁, hz₂⟩ := mkV_neg_reflect μ s v
  have him : -v / 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hv) two_ne_zero
  rw [mkVW_apply, mkVW_apply, hz₁, hz₂, complex_sqrt_neg_star (by rwa [sub_shift_plus_im]),
    complex_sqrt_neg_star (by rwa [sub_shift_im]), sub_shift_plus_im, sub_shift_im, star_add]
  rcases lt_or_gt_of_ne hv with h | h <;>
    [rw [ite_eq_right_iff.mpr fun _ ↦ by linarith, ite_eq_right_iff.mpr fun _ ↦ by linarith];
     rw [ite_eq_left_iff.mpr fun _ ↦ by linarith, ite_eq_left_iff.mpr fun _ ↦ by linarith]] <;> ring

private lemma mkVW_quadrant {μ s v : ℝ} (hv : v ≠ 0) :
    0 < (mkVW v s (μ : ℂ)).re ∧ (0 < v → (mkVW v s (μ : ℂ)).im < 0) ∧
      (v < 0 → 0 < (mkVW v s (μ : ℂ)).im) :=
  ⟨mkVW_apply v s (μ : ℂ) ▸ Complex.add_re _ _ ▸ add_pos
    (complex_sqrt_re_pos (sub_shift_slit μ s hv))
    (complex_sqrt_re_pos (sub_shift_plus_slit μ s hv)),
   fun _ ↦ mkVW_apply v s (μ : ℂ) ▸ Complex.add_im _ _ ▸ add_neg
    (complex_sqrt_im_neg (by rw [sub_shift_im]; linarith))
    (complex_sqrt_im_neg (by rw [sub_shift_plus_im]; linarith)),
   fun _ ↦ mkVW_apply v s (μ : ℂ) ▸ Complex.add_im _ _ ▸ add_pos
    (complex_sqrt_im_pos (by rw [sub_shift_im]; linarith))
    (complex_sqrt_im_pos (by rw [sub_shift_plus_im]; linarith))⟩

private lemma mkVW_mem_slitPlane {μ s v : ℝ} (hv : v ≠ 0) :
    mkVW v s (μ : ℂ) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (mkVW_quadrant hv).1)

private lemma log_mkVW_sub {κ s v : ℝ} (hs : 0 < s) (hv : v ≠ 0) :
    Complex.log (mkVW v s (κ : ℂ)) - Complex.log (mkVW v s ((-κ : ℝ) : ℂ)) =
      Complex.I * (((if 0 ≤ v then (1 : ℝ) else -1) * (Real.pi / 2) -
        ((Complex.sqrt ((κ : ℂ) - (Complex.I * (v : ℂ) / 2 - (s : ℂ))) -
            Complex.sqrt ((κ : ℂ) - (Complex.I * (v : ℂ) / 2 + (s : ℂ)))) /
          mkVW v s (κ : ℂ)).arg : ℝ) : ℂ) := by
  set w := mkVW v s (κ : ℂ)
  set u₁ := Complex.sqrt ((κ : ℂ) - (Complex.I * (v : ℂ) / 2 - (s : ℂ)))
  set u₂ := Complex.sqrt ((κ : ℂ) - (Complex.I * (v : ℂ) / 2 + (s : ℂ)))
  set Q := (u₁ - u₂) / w
  obtain ⟨hw_re, hw_neg, hw_pos⟩ := mkVW_quadrant (μ := κ) (s := s) hv
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl hw_re))
  have hw_arg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re))
  have hQ : Q = 2 * (s : ℂ) / w ^ 2 := by
    dsimp [Q]; rw [div_eq_div_iff hw0 (pow_ne_zero 2 hw0)]; dsimp [w]; rw [mkVW_apply]
    linear_combination (u₁ + u₂) * complex_sqrt_sq (sub_shift_ne_zero (μ := κ) (s := s) hv) -
      (u₁ + u₂) * complex_sqrt_sq (sub_shift_plus_ne_zero (μ := κ) (s := s) hv)
  have hQ_arg : Q.arg = -2 * w.arg := by
    dsimp only [w] at hw_arg ⊢
    rw [hQ, show 2 * (s : ℂ) / w ^ 2 = ((2 * s : ℝ) : ℂ) * (w * w)⁻¹ by push_cast; ring,
      Complex.arg_real_mul _ (by positivity), Complex.arg_inv,
      Complex.arg_mul hw0 hw0 ⟨(by linarith), (by linarith)⟩,
      ite_eq_right_iff.mpr fun h ↦ by linarith]; ring
  have hneg_norm : ‖mkVW v s ((-κ : ℝ) : ℂ)‖ = ‖w‖ := by
    rw [mkVW_neg hv, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]; split_ifs <;> simp [w]
  have hstar_arg : (star w).arg = -w.arg := star_arg_of_re_pos hw_re
  apply Complex.ext
  · rw [Complex.sub_re, Complex.log_re, Complex.log_re, hneg_norm, sub_self]; simp [Complex.mul_re]
  · simp only [Complex.sub_im, Complex.log_im, Complex.mul_im, Complex.I_re, Complex.ofReal_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, one_mul, zero_add]
    rw [mkVW_neg hv, hQ_arg]
    dsimp only [w] at hw_pos hw_neg ⊢
    rcases lt_or_gt_of_ne hv with hvn | hvp
    · have hw_p : 0 < w.arg := by rcases lt_trichotomy w.arg 0 with h | h | h <;>
        [linarith [Complex.arg_neg_iff.mp h, hw_pos hvn];
         linarith [(Complex.arg_eq_zero_iff.mp h).2, hw_pos hvn]; exact h]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd hvn h.not_gt,
        ite_eq_right_iff.mpr fun h ↦ absurd hvn h.not_gt,
        show -Complex.I * (-1 : ℂ) * star w = Complex.I * star w by ring,
        Complex.arg_mul Complex.I_ne_zero (star_ne_zero.mpr hw0)
          ⟨(by rw [Complex.arg_I, hstar_arg]; linarith),
           (by rw [Complex.arg_I, hstar_arg]; linarith)⟩,
        Complex.arg_I, hstar_arg]; ring
    · have hw_n : w.arg < 0 := Complex.arg_neg_iff.mpr (hw_neg hvp)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hvp.le h,
        ite_eq_left_iff.mpr fun h ↦ absurd hvp.le h,
        show -Complex.I * (1 : ℂ) * star w = (-Complex.I) * star w by ring,
        Complex.arg_mul (neg_ne_zero.mpr Complex.I_ne_zero) (star_ne_zero.mpr hw0)
          ⟨(by rw [Complex.arg_neg_I, hstar_arg]; linarith),
           (by rw [Complex.arg_neg_I, hstar_arg]; linarith)⟩,
        Complex.arg_neg_I, hstar_arg]; ring

private lemma hasDerivAt_complex_sqrt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt Complex.sqrt (1 / (2 * Complex.sqrt z)) z := by
  have hd := Complex.hasDerivAt_sqrt hz
  rwa [show z ^ (-1 / 2 : ℂ) / 2 = 1 / (2 * Complex.sqrt z) by
    rw [show (-1 / 2 : ℂ) = -(2⁻¹ : ℂ) by norm_num, Complex.cpow_neg]
    change (Complex.sqrt z)⁻¹ / 2 = 1 / (2 * Complex.sqrt z); ring] at hd

private lemma hasDerivAt_mkVR2_and_mkVW {s v : ℝ} (hv : v ≠ 0) (μ : ℝ) :
    HasDerivAt (fun y : ℝ ↦ mkVR2 v s (y : ℂ))
        (((μ : ℂ) - Complex.I * (v : ℂ) / 2) / mkVR2 v s (μ : ℂ)) μ ∧
      HasDerivAt (fun y : ℝ ↦ Complex.log (mkVW v s (y : ℂ)))
        (1 / (2 * mkVR2 v s (μ : ℂ))) μ := by
  set u₁ := Complex.sqrt ((μ : ℂ) - (Complex.I * (v : ℂ) / 2 - (s : ℂ)))
  set u₂ := Complex.sqrt ((μ : ℂ) - (Complex.I * (v : ℂ) / 2 + (s : ℂ)))
  have hs₁ : u₁ ≠ 0 := complex_sqrt_ne_zero (sub_shift_ne_zero (μ := μ) (s := s) hv)
  have hs₂ : u₂ ≠ 0 := complex_sqrt_ne_zero (sub_shift_plus_ne_zero (μ := μ) (s := s) hv)
  have hd₁ : HasDerivAt (fun y : ℝ ↦ Complex.sqrt ((y : ℂ) - (Complex.I * (v : ℂ) / 2 - (s : ℂ))))
      (1 / (2 * u₁)) μ := by
    simpa only [Function.comp_def, one_smul] using
      (hasDerivAt_complex_sqrt (sub_shift_slit μ s hv)).scomp μ ((ofReal_hasDerivAt μ).sub_const _)
  have hd₂ : HasDerivAt (fun y : ℝ ↦ Complex.sqrt ((y : ℂ) - (Complex.I * (v : ℂ) / 2 + (s : ℂ))))
      (1 / (2 * u₂)) μ := by
    simpa only [Function.comp_def, one_smul] using
      (hasDerivAt_complex_sqrt (sub_shift_plus_slit μ s hv)).scomp μ
        ((ofReal_hasDerivAt μ).sub_const _)
  refine ⟨(hd₁.mul hd₂).congr_deriv ?_, ?_⟩
  · rw [mkVR2_apply]; change 1 / (2 * u₁) * u₂ + u₁ * (1 / (2 * u₂)) = _ / (u₁ * u₂)
    field_simp [hs₁, hs₂]
    linear_combination complex_sqrt_sq (sub_shift_ne_zero (μ := μ) (s := s) hv) +
      complex_sqrt_sq (sub_shift_plus_ne_zero (μ := μ) (s := s) hv)
  · have hW : HasDerivAt (fun y : ℝ ↦ mkVW v s (y : ℂ))
        (mkVW v s (μ : ℂ) / (2 * mkVR2 v s (μ : ℂ))) μ := by
      refine (hd₁.add hd₂).congr_deriv ?_; rw [mkVW_apply, mkVR2_apply]
      change 1 / (2 * u₁) + 1 / (2 * u₂) = (u₁ + u₂) / (2 * (u₁ * u₂)); field_simp [hs₁, hs₂]; ring
    refine ((Complex.hasDerivAt_log (mkVW_mem_slitPlane hv)).scomp μ hW).congr_deriv ?_
    simp only [smul_eq_mul]
    field_simp [Complex.slitPlane_ne_zero (mkVW_mem_slitPlane hv), mkVR2_ne_zero hv]

private lemma flat_integrable {κ s v : ℝ} (hv : v ≠ 0) (p : ℝ → ℂ) (hp : Continuous p) :
    IntervalIntegrable (fun μ : ℝ ↦ (p μ * mkVR2 v s (μ : ℂ) /
        (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)) / (2 * (Real.pi : ℂ)))
      MeasureTheory.volume (-κ) κ :=
  (((hp.mul (continuous_iff_continuousAt.mpr fun μ ↦
      (hasDerivAt_mkVR2_and_mkVW (s := s) hv μ).1.continuousAt)).div (by fun_prop) fun μ ↦
    mkVR2_sq hv ▸ pow_ne_zero 2 (mkVR2_ne_zero hv)).div_const _).intervalIntegrable _ _

/-- Exact general-`t` FTC evaluation of the first hodograph integral for `m'(μ) = -4μ` over
`[-κ, κ]`: equals `|v| - (2v/π) arg Q - (4/π) Re[R₂(κ)]`. -/
theorem flat_ftc_integral1_eval {κ s v : ℝ} (hs : 0 < s) (hv : v ≠ 0) :
    (∫ μ in (-κ)..κ,
      ((-4 * (μ : ℂ)) * mkVR2 v s (μ : ℂ) /
        (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)) /
        (2 * (Real.pi : ℂ))) =
      ((|v| - (2 * v / Real.pi) *
        ((Complex.sqrt ((κ : ℂ) - (Complex.I * (v : ℂ) / 2 - (s : ℂ))) -
            Complex.sqrt ((κ : ℂ) - (Complex.I * (v : ℂ) / 2 + (s : ℂ)))) /
          mkVW v s (κ : ℂ)).arg -
        (4 / Real.pi) * (mkVR2 v s (κ : ℂ)).re : ℝ) : ℂ) := by
  let F : ℝ → ℂ := fun μ ↦ -(2 : ℂ) / (Real.pi : ℂ) * mkVR2 v s (μ : ℂ) -
    (2 * Complex.I * (v : ℂ) / (Real.pi : ℂ)) * Complex.log (mkVW v s (μ : ℂ))
  have hderiv : ∀ μ ∈ Set.uIcc (-κ) κ, HasDerivAt F (((-4 * (μ : ℂ)) * mkVR2 v s (μ : ℂ) /
      (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)) / (2 * (Real.pi : ℂ))) μ := by
    intro μ _; obtain ⟨hR, hL⟩ := hasDerivAt_mkVR2_and_mkVW (s := s) hv μ
    refine ((hR.const_mul _).sub (hL.const_mul _)).congr_deriv ?_
    rw [← mkVR2_sq hv]; field_simp [mkVR2_ne_zero hv, Real.pi_ne_zero]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (flat_integrable hv _ (by fun_prop)),
    show F κ - F (-κ) = -(2 : ℂ) / (Real.pi : ℂ) * (mkVR2 v s (κ : ℂ) -
      mkVR2 v s ((-κ : ℝ) : ℂ)) - (2 * Complex.I * (v : ℂ) / (Real.pi : ℂ)) *
        (Complex.log (mkVW v s (κ : ℂ)) - Complex.log (mkVW v s ((-κ : ℝ) : ℂ))) by
      dsimp [F]; push_cast; ring,
    show mkVR2 v s (κ : ℂ) - mkVR2 v s ((-κ : ℝ) : ℂ) = 2 * ((mkVR2 v s (κ : ℂ)).re : ℂ) by
      rw [mkVR2_neg hv]; apply Complex.ext <;> simp; ring,
    log_mkVW_sub (κ := κ) hs hv]
  rcases lt_or_gt_of_ne hv with hv_neg | hv_pos <;>
    [rw [abs_of_neg hv_neg, ite_eq_right_iff.mpr fun h ↦ absurd hv_neg h.not_gt];
     rw [abs_of_pos hv_pos, ite_eq_left_iff.mpr fun h ↦ absurd hv_pos.le h]] <;>
    (push_cast; field_simp [Real.pi_ne_zero]; ring_nf; simp [Complex.I_sq]; ring)

/-- Exact general-`t` FTC evaluation of the second hodograph integral for `m'(μ) = -4μ` over
`[-κ, κ]`. -/
theorem flat_ftc_integral2_eval {κ s v : ℝ} (hs : 0 < s) (hv : v ≠ 0) :
    (∫ μ in (-κ)..κ,
      ((-4 * (μ : ℂ) * ((μ : ℂ) - Complex.I * (v : ℂ) / 2)) * mkVR2 v s (μ : ℂ) /
        (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)) /
        (2 * (Real.pi : ℂ))) =
      -Complex.I * ((1 / Real.pi *
        ((2 * (κ : ℂ) + Complex.I * (v : ℂ)) * mkVR2 v s (κ : ℂ)).im +
        s ^ 2 * ((if 0 ≤ v then (1 : ℝ) else -1) - (2 / Real.pi) *
          ((Complex.sqrt ((κ : ℂ) - (Complex.I * (v : ℂ) / 2 - (s : ℂ))) -
              Complex.sqrt ((κ : ℂ) - (Complex.I * (v : ℂ) / 2 + (s : ℂ)))) /
            mkVW v s (κ : ℂ)).arg) : ℝ) : ℂ) := by
  let F : ℝ → ℂ := fun μ ↦ -(1 : ℂ) / (Real.pi : ℂ) * ((μ : ℂ) + Complex.I * (v : ℂ) / 2) *
    mkVR2 v s (μ : ℂ) - (2 * (s : ℂ) ^ 2 / (Real.pi : ℂ)) * Complex.log (mkVW v s (μ : ℂ))
  have hderiv : ∀ μ ∈ Set.uIcc (-κ) κ, HasDerivAt F (((-4 * (μ : ℂ) *
      ((μ : ℂ) - Complex.I * (v : ℂ) / 2)) * mkVR2 v s (μ : ℂ) /
      (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)) / (2 * (Real.pi : ℂ))) μ := by
    intro μ _; obtain ⟨hR, hL⟩ := hasDerivAt_mkVR2_and_mkVW (s := s) hv μ
    refine (((((ofReal_hasDerivAt μ).add_const (Complex.I * (v : ℂ) / 2)).mul hR).const_mul
      (-(1 : ℂ) / (Real.pi : ℂ))).sub
      (hL.const_mul (2 * (s : ℂ) ^ 2 / (Real.pi : ℂ)))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp [F]; ring) |>.congr_deriv ?_
    rw [← mkVR2_sq hv]; field_simp [mkVR2_ne_zero hv, Real.pi_ne_zero]; rw [mkVR2_sq hv]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (flat_integrable hv _ (by fun_prop)),
    show F κ - F (-κ) = -(1 : ℂ) / (Real.pi : ℂ) * (((κ : ℂ) + Complex.I * (v : ℂ) / 2) *
        mkVR2 v s (κ : ℂ) - ((-κ : ℝ) + Complex.I * (v : ℂ) / 2) * mkVR2 v s ((-κ : ℝ) : ℂ)) -
      (2 * (s : ℂ) ^ 2 / (Real.pi : ℂ)) * (Complex.log (mkVW v s (κ : ℂ)) -
        Complex.log (mkVW v s ((-κ : ℝ) : ℂ))) by dsimp [F]; push_cast; ring,
    show ((κ : ℂ) + Complex.I * (v : ℂ) / 2) * mkVR2 v s (κ : ℂ) -
        ((-κ : ℝ) + Complex.I * (v : ℂ) / 2) * mkVR2 v s ((-κ : ℝ) : ℂ) =
      Complex.I * (((2 * (κ : ℂ) + Complex.I * (v : ℂ)) * mkVR2 v s (κ : ℂ)).im : ℂ) by
      rw [mkVR2_neg hv]; apply Complex.ext <;> simp; ring, log_mkVW_sub (κ := κ) hs hv]
  push_cast; field_simp [Real.pi_ne_zero]; ring

private lemma inner_velocity_sign {x t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hx0 : x ≠ 0) :
    let v := mkVVInner x t; let σv : ℝ := if 0 ≤ v then 1 else -1
    v ≠ 0 ∧ σv ^ 2 = 1 ∧ -x = σv * |x| ∧
      v = σv * (Real.pi / 2) * mkBeta t * Real.sqrt (mkBeta t - 1) * |x| := by
  have hβ1 : 1 < mkBeta t := one_lt_mkBeta ht0 ht1
  have hcoef : 0 < (Real.pi / 2) * mkBeta t * Real.sqrt (mkBeta t - 1) := by positivity
  intro v σv
  have hv_ne : v ≠ 0 := by dsimp [v]; rw [mkVVInner_apply]; exact mul_ne_zero (by linarith) hx0
  have hx_abs : -x = σv * |x| := by
    dsimp only [σv]
    rcases lt_or_gt_of_ne hx0 with h | h <;>
      [rw [ite_eq_left_iff.mpr fun h1 ↦ absurd (by dsimp [v]; rw [mkVVInner_apply]; nlinarith) h1,
        abs_of_neg h];
       rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 (by dsimp [v]; rw [mkVVInner_apply]; nlinarith),
        abs_of_pos h]] <;> ring
  refine ⟨hv_ne, by dsimp [σv]; split_ifs <;> norm_num, hx_abs, ?_⟩
  dsimp [v]; rw [mkVVInner_apply]
  linear_combination (Real.pi / 2) * mkBeta t * Real.sqrt (mkBeta t - 1) * hx_abs

/-- Closed-form evaluation of `R₂(κ)` on the inner region `0 < |x| < 4κ / (π β(t))`:
`R₂(κ) = π β |x| / 4 - i σ_v κ √(β - 1)`. -/
theorem inner_mkVR2_eq {κ x t : ℝ} (hκ : 0 < κ) (ht0 : 0 < t) (ht1 : t < 1) (hx0 : x ≠ 0)
    (hx : |x| < 4 * κ / (Real.pi * mkBeta t)) :
    let β := mkBeta t; let v := mkVVInner x t; let s := Real.sqrt (mkVRho κ x t)
    let σv : ℝ := if 0 ≤ v then 1 else -1
    mkVR2 v s (κ : ℂ) = ((Real.pi * β * |x| / 4 : ℝ) : ℂ) -
      Complex.I * (σv : ℂ) * ((κ * Real.sqrt (β - 1) : ℝ) : ℂ) := by
  intro β v s σv
  obtain ⟨hv_ne, hσ2, hx_abs, _⟩ := inner_velocity_sign ht0 ht1 hx0
  have hβ1 : 1 < β := one_lt_mkBeta ht0 ht1
  have hρ_pos := mkVRho_pos_inner hκ ht0.le ht1 hx
  set w₀ : ℂ := ((Real.pi * β * |x| / 4 : ℝ) : ℂ) -
    Complex.I * (σv : ℂ) * ((κ * Real.sqrt (β - 1) : ℝ) : ℂ)
  have hw2 : w₀ ^ 2 = mkVR2 v s (κ : ℂ) ^ 2 := by
    rw [mkVR2_sq hv_ne]
    have hs2 : s ^ 2 = β * (κ ^ 2 - Real.pi ^ 2 * β ^ 2 * x ^ 2 / 16) :=
      (Real.sq_sqrt hρ_pos.le).trans (mkVRho_inner hx)
    have hβsq : Real.sqrt (β - 1) ^ 2 = β - 1 := Real.sq_sqrt (by linarith)
    have hv_expr : v = -(Real.pi / 2) * β * Real.sqrt (β - 1) * x := mkVVInner_apply x t
    have hv2 : v ^ 2 = Real.pi ^ 2 / 4 * β ^ 2 * (β - 1) * x ^ 2 := by
      rw [hv_expr, mul_pow, mul_pow, hβsq]; ring
    have hre_lhs : (w₀ ^ 2).re = (Real.pi * β * |x| / 4) ^ 2 -
        (σv * (κ * Real.sqrt (β - 1))) ^ 2 := by
      dsimp [w₀]; rw [sq]; simp [Complex.mul_re]; ring
    have hre_rhs : (((κ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2).re =
        κ ^ 2 - v ^ 2 / 4 - s ^ 2 := by
      rw [sq, sq]; simp [Complex.mul_re]; ring
    have him_lhs : (w₀ ^ 2).im =
        -(2 * (Real.pi * β * |x| / 4) * (σv * (κ * Real.sqrt (β - 1)))) := by
      dsimp [w₀]; rw [sq]; simp [Complex.mul_im]; ring
    have him_rhs : (((κ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2).im = -(κ * v) := by
      rw [sq, sq]; simp [Complex.mul_im]; ring
    apply Complex.ext
    · rw [hre_lhs, hre_rhs, div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        sq_abs, hσ2, hβsq, hv2, hs2]
      ring
    · rw [him_lhs, him_rhs]
      dsimp only [v, σv] at hx_abs ⊢
      linear_combination (Real.pi / 2) * κ * β * Real.sqrt (β - 1) * hx_abs + κ * hv_expr
  rcases mul_eq_zero.mp (show (mkVR2 v s (κ : ℂ) - w₀) * (mkVR2 v s (κ : ℂ) + w₀) = 0 by
      linear_combination -hw2) with h | h
  · linear_combination h
  · exfalso
    have hu₁ := complex_sqrt_re_pos (sub_shift_slit κ s hv_ne)
    have hu₂ := complex_sqrt_re_pos (sub_shift_plus_slit κ s hv_ne)
    have hneg_im : (mkVR2 v s (κ : ℂ)).im = σv * (κ * Real.sqrt (β - 1)) := by
      have := congrArg Complex.im h; simp [w₀] at this; linarith
    have him : (mkVR2 v s (κ : ℂ)).im = _ := Complex.mul_im _ _
    have hk : 0 < κ * Real.sqrt (β - 1) := mul_pos hκ (Real.sqrt_pos.mpr (by linarith))
    rcases lt_or_gt_of_ne (hv_ne : v ≠ 0) with hvn | hvp
    · have := add_pos (mul_pos hu₁ (complex_sqrt_im_pos
          (by rw [sub_shift_plus_im (μ := κ) (s := s) (v := v)]; linarith)))
        (mul_pos (complex_sqrt_im_pos
          (by rw [sub_shift_im (μ := κ) (s := s) (v := v)]; linarith)) hu₂)
      dsimp only [σv] at hneg_im
      rw [← him, hneg_im, ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hvn.not_ge] at this; linarith
    · have := add_neg (mul_neg_of_pos_of_neg hu₁ (complex_sqrt_im_neg
          (by rw [sub_shift_plus_im (μ := κ) (s := s) (v := v)]; linarith)))
        (mul_neg_of_neg_of_pos (complex_sqrt_im_neg
          (by rw [sub_shift_im (μ := κ) (s := s) (v := v)]; linarith)) hu₂)
      dsimp only [σv] at hneg_im
      rw [← him, hneg_im, ite_eq_left_iff.mpr fun h1 ↦ absurd hvp.le h1] at this; linarith

/-- Evaluation of the ratio `(√(κ - λ₁) - √(κ - λ₂)) / (√(κ - λ₁) + √(κ - λ₂))` and its
argument `σ_v arctan √(β - 1)` on the inner region `0 < |x| < 4κ / (π β(t))`. -/
theorem inner_quotient_eq {κ x t : ℝ} (hκ : 0 < κ) (ht0 : 0 < t) (ht1 : t < 1) (hx0 : x ≠ 0)
    (hx : |x| < 4 * κ / (Real.pi * mkBeta t)) :
    let β := mkBeta t; let v := mkVVInner x t; let s := Real.sqrt (mkVRho κ x t)
    let σv : ℝ := if 0 ≤ v then 1 else -1
    let Q := (Complex.sqrt ((κ : ℂ) - (Complex.I * (v : ℂ) / 2 - (s : ℂ))) -
        Complex.sqrt ((κ : ℂ) - (Complex.I * (v : ℂ) / 2 + (s : ℂ)))) / mkVW v s (κ : ℂ)
    Q = (((κ - Real.pi * β * |x| / 4) / s : ℝ) : ℂ) *
        (1 + Complex.I * (σv : ℂ) * (Real.sqrt (β - 1) : ℂ)) ∧
      Q.arg = σv * Real.arctan (Real.sqrt (β - 1)) := by
  intro β v s σv Q
  obtain ⟨hv_ne, _, _, hv_abs⟩ := inner_velocity_sign ht0 ht1 hx0
  have hβ1 : 1 < β := one_lt_mkBeta ht0 ht1
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mkVRho_pos_inner hκ ht0.le ht1 hx)
  have hQ_R : Q = ((κ : ℂ) - Complex.I * (v : ℂ) / 2 - mkVR2 v s (κ : ℂ)) / (s : ℂ) := by
    dsimp [Q]; rw [div_eq_div_iff (Complex.slitPlane_ne_zero (mkVW_mem_slitPlane hv_ne))
      (Complex.ofReal_ne_zero.mpr hs_pos.ne'), mkVW_apply, mkVR2_apply]
    set u₁ := Complex.sqrt ((κ : ℂ) - (Complex.I * (v : ℂ) / 2 - (s : ℂ)))
    set u₂ := Complex.sqrt ((κ : ℂ) - (Complex.I * (v : ℂ) / 2 + (s : ℂ)))
    linear_combination u₂ * complex_sqrt_sq (sub_shift_ne_zero (μ := κ) (s := s) hv_ne) +
      u₁ * complex_sqrt_sq (sub_shift_plus_ne_zero (μ := κ) (s := s) hv_ne)
  have hQ_form : Q = (((κ - Real.pi * β * |x| / 4) / s : ℝ) : ℂ) *
      (1 + Complex.I * (σv : ℂ) * (Real.sqrt (β - 1) : ℂ)) := by
    have hR := inner_mkVR2_eq hκ ht0 ht1 hx0 hx
    dsimp only [β, v, s, σv] at hR hv_abs hQ_R ⊢
    rw [hQ_R, hR, congrArg ((↑) : ℝ → ℂ) hv_abs]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hs_pos.ne']; ring
  refine ⟨hQ_form, ?_⟩
  have h1 : Real.pi * β * |x| < 4 * κ :=
    by nlinarith [(lt_div_iff₀ (mul_pos Real.pi_pos (by linarith))).mp hx]
  rw [hQ_form, Complex.arg_real_mul _ (div_pos (by linarith) hs_pos),
    arg_eq_arctan_of_re_pos (by simp)]
  simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.ofReal_re,
    zero_mul, Complex.I_im, Complex.ofReal_im, one_mul, mul_zero, zero_add, add_zero,
    Complex.add_re, Complex.one_re, Complex.mul_re, sub_zero, div_one]
  dsimp [σv]; split_ifs <;> simp [Real.arctan_neg]

/-- General inner verification of the coupled Whitham hodograph equations (Eqs. `6.6`–`6.7`, with
corrected numerator `√(κ - λ₁) - √(κ - λ₂)` and velocity sign `σ_v`) on
`0 < |x| < 4κ / (π β(t))`. -/
theorem eq6_7_8_inner_general {κ x t : ℝ} (hκ : 0 < κ) (ht0 : 0 < t) (ht1 : t < 1) (hx0 : x ≠ 0)
    (hx : |x| < 4 * κ / (Real.pi * mkBeta t)) :
    let v := mkVVInner x t; let ρ := mkVRho κ x t; let s := Real.sqrt ρ
    let σv : ℝ := if 0 ≤ v then 1 else -1
    let Q := (Complex.sqrt ((κ : ℂ) - (Complex.I * (v : ℂ) / 2 - (s : ℂ))) -
        Complex.sqrt ((κ : ℂ) - (Complex.I * (v : ℂ) / 2 + (s : ℂ)))) / mkVW v s (κ : ℂ)
    (x : ℂ) - (v : ℂ) * ((t : ℂ) - 1) = (σv : ℂ) * ∫ μ in (-κ)..κ,
        ((-4 * (μ : ℂ)) * mkVR2 v s (μ : ℂ) /
          (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)) / (2 * (Real.pi : ℂ)) ∧
      (ρ : ℂ) * ((t : ℂ) - 1) = -Complex.I * (σv : ℂ) * ∫ μ in (-κ)..κ,
        ((-4 * (μ : ℂ) * ((μ : ℂ) - Complex.I * (v : ℂ) / 2)) * mkVR2 v s (μ : ℂ) /
          (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)) / (2 * (Real.pi : ℂ)) ∧
      x - v * (t - σv * (2 / Real.pi) * Q.arg) + σv * (4 / Real.pi) * (mkVR2 v s (κ : ℂ)).re = 0 ∧
      Real.pi * ρ * (t - σv * (2 / Real.pi) * Q.arg) +
        σv * ((2 * (κ : ℂ) + Complex.I * (v : ℂ)) * mkVR2 v s (κ : ℂ)).im = 0 := by
  intro v ρ s σv Q; set β := mkBeta t
  obtain ⟨hv_ne, hσ2, hx_abs, hv_abs⟩ := inner_velocity_sign ht0 ht1 hx0
  change σv ^ 2 = 1 at hσ2
  change -x = σv * |x| at hx_abs
  change v = σv * (Real.pi / 2) * β * Real.sqrt (β - 1) * |x| at hv_abs
  have hρ_pos := mkVRho_pos_inner hκ ht0.le ht1 hx; have hs_pos : 0 < s := Real.sqrt_pos.mpr hρ_pos
  have hR := inner_mkVR2_eq hκ ht0 ht1 hx0 hx; have hβ1 : 1 < β := one_lt_mkBeta ht0 ht1
  have hpi := Real.pi_ne_zero; have hβ0 : β ≠ 0 := by linarith
  have hre : (mkVR2 v s (κ : ℂ)).re = Real.pi * β * |x| / 4 := by dsimp only [β]; rw [hR]; simp
  have him_val : ((2 * (κ : ℂ) + Complex.I * (v : ℂ)) * mkVR2 v s (κ : ℂ)).im =
      -(2 * σv * Real.sqrt (β - 1) * (κ ^ 2 - Real.pi ^ 2 * β ^ 2 * x ^ 2 / 16)) := by
    dsimp only [β]; rw [hR]
    have him0 : ((2 * (κ : ℂ) + Complex.I * (v : ℂ)) * (((Real.pi * β * |x| / 4 : ℝ) : ℂ) -
        Complex.I * (σv : ℂ) * ((κ * Real.sqrt (β - 1) : ℝ) : ℂ))).im =
        -2 * κ * (σv * (κ * Real.sqrt (β - 1))) + v * (Real.pi * β * |x| / 4) := by
      simp [Complex.mul_im]
    rw [him0]
    linear_combination (Real.pi * β * |x| / 4) * hv_abs +
      (Real.pi ^ 2 / 8) * σv * β ^ 2 * Real.sqrt (β - 1) * (sq_abs x)
  have h_t : t - σv * (2 / Real.pi) * Q.arg = 2 / (Real.pi * β) * Real.sqrt (β - 1) := by
    rw [← (mkBeta_spec ht0.le ht1).2, mkVTimeOfBeta_apply]
    have hq := (inner_quotient_eq hκ ht0 ht1 hx0 hx).2
    dsimp only [β, v, s, σv, Q] at hq ⊢; rw [hq]
    linear_combination -(2 / Real.pi) * Real.arctan (Real.sqrt (β - 1)) * hσ2
  have h1 : x - v * (t - σv * (2 / Real.pi) * Q.arg) + σv * (4 / Real.pi) *
      (mkVR2 v s (κ : ℂ)).re = 0 := by
    rw [h_t, hre, hv_abs, show σv * (Real.pi / 2) * β * Real.sqrt (β - 1) * |x| *
        (2 / (Real.pi * β) * Real.sqrt (β - 1)) = σv * (β - 1) * |x| by
      field_simp [hpi, hβ0]; rw [Real.sq_sqrt (by linarith)],
      show σv * (4 / Real.pi) * (Real.pi * β * |x| / 4) = σv * β * |x| by field_simp [hpi]]
    linear_combination -hx_abs
  have h2 : Real.pi * ρ * (t - σv * (2 / Real.pi) * Q.arg) +
      σv * ((2 * (κ : ℂ) + Complex.I * (v : ℂ)) * mkVR2 v s (κ : ℂ)).im = 0 := by
    rw [h_t, him_val, show ρ = β * (κ ^ 2 - Real.pi ^ 2 * β ^ 2 * x ^ 2 / 16) from mkVRho_inner hx,
      show Real.pi * (β * (κ ^ 2 - Real.pi ^ 2 * β ^ 2 * x ^ 2 / 16)) *
        (2 / (Real.pi * β) * Real.sqrt (β - 1)) =
        2 * Real.sqrt (β - 1) * (κ ^ 2 - Real.pi ^ 2 * β ^ 2 * x ^ 2 / 16) by field_simp [hpi, hβ0]]
    linear_combination -2 * Real.sqrt (β - 1) * (κ ^ 2 - Real.pi ^ 2 * β ^ 2 * x ^ 2 / 16) * hσ2
  have habs_v : |v| = σv * v := by
    dsimp only [v, σv]
    rcases lt_or_gt_of_ne hv_ne with hvn | hvp <;>
      [rw [abs_of_neg hvn, ite_eq_right_iff.mpr fun h ↦ absurd h hvn.not_ge];
       rw [abs_of_pos hvp, ite_eq_left_iff.mpr fun h ↦ absurd hvp.le h]] <;> ring
  refine ⟨?_, ?_, h1, h2⟩
  · rw [flat_ftc_integral1_eval hs_pos hv_ne]
    exact_mod_cast (by rw [habs_v]; linear_combination h1 - v * hσ2 :
      x - v * (t - 1) = σv * (|v| - 2 * v / Real.pi * Q.arg - 4 / Real.pi * (mkVR2 v s (κ : ℂ)).re))
  · rw [flat_ftc_integral2_eval hs_pos hv_ne, Real.sq_sqrt hρ_pos.le]
    have h4 : ρ * (t - 1) = -σv * (1 / Real.pi *
        ((2 * (κ : ℂ) + Complex.I * (v : ℂ)) * mkVR2 v s (κ : ℂ)).im +
        ρ * (σv - 2 / Real.pi * Q.arg)) := by
      field_simp [hpi] at h2 ⊢; linear_combination h2 + Real.pi * ρ * hσ2
    have h4c := congrArg ((↑) : ℝ → ℂ) h4
    dsimp only [v, ρ, s, σv, Q] at h4c ⊢
    push_cast at h4c ⊢; rw [h4c]; ring_nf; simp [Complex.I_sq]; ring

/-- Specialization of `eq6_7_8_inner_general` to `0 < x < 4κ / (π β(t))` (where `σ_v = -1`),
matching printed Eqs. `(6.6)`–`(6.7)` with the corrected numerator `√(κ - λ₁) - √(κ - λ₂)`. -/
theorem eq6_7_8_inner_pos_x {κ x t : ℝ} (hκ : 0 < κ) (ht0 : 0 < t) (ht1 : t < 1) (hx0 : 0 < x)
    (hx : x < 4 * κ / (Real.pi * mkBeta t)) :
    let v := mkVVInner x t; let ρ := mkVRho κ x t; let s := Real.sqrt ρ
    let Q := (Complex.sqrt ((κ : ℂ) - (Complex.I * (v : ℂ) / 2 - (s : ℂ))) -
        Complex.sqrt ((κ : ℂ) - (Complex.I * (v : ℂ) / 2 + (s : ℂ)))) / mkVW v s (κ : ℂ)
    x - v * (t + (2 / Real.pi) * Q.arg) - (4 / Real.pi) * (mkVR2 v s (κ : ℂ)).re = 0 ∧
      Real.pi * ρ * (t + (2 / Real.pi) * Q.arg) -
        ((2 * (κ : ℂ) + Complex.I * (v : ℂ)) * mkVR2 v s (κ : ℂ)).im = 0 := by
  have hβ1 : 1 < mkBeta t := one_lt_mkBeta ht0 ht1
  have hv_neg : mkVVInner x t < 0 := by
    rw [mkVVInner_apply]; have : 0 < Real.sqrt (mkBeta t - 1) := Real.sqrt_pos.mpr (by linarith)
    linarith [show 0 < (Real.pi / 2) * mkBeta t * Real.sqrt (mkBeta t - 1) * x by positivity]
  obtain ⟨_, _, h1, h2⟩ := eq6_7_8_inner_general hκ ht0 ht1 hx0.ne' (by rwa [abs_of_pos hx0])
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv_neg.not_ge] at h1 h2
  exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- Cross-section bridge from Section 6 back to Section 5.1 (`dwSingCoeff` /
`cauchyContourTerm` / `spectralR2`, Eqs. `5.22`–`5.25`): on the inner region
`0 < |x| < 4κ / (π β(t))`, with `m'(μ) = -4μ`, `S = [(-κ, κ)]`, and `σ = i σ_v`, the exact
inner solution `(ρ, v)` causes `dwSingCoeff` to vanish at both branch points
`λ₁,₂ = i v / 2 ∓ √ρ`. -/
theorem eq6_7_8_inner_dwSing_zero {κ x t : ℝ} (hκ : 0 < κ) (ht0 : 0 < t) (ht1 : t < 1)
    (hx0 : x ≠ 0) (hx : |x| < 4 * κ / (Real.pi * mkBeta t)) :
    let v := mkVVInner x t
    let ρ := mkVRho κ x t
    let s := Real.sqrt ρ
    let σ : ℂ := Complex.I * ((if 0 ≤ v then (1 : ℝ) else -1 : ℝ) : ℂ)
    let R₂ : ℝ → ℂ := fun μ ↦ spectralR2 (Complex.I * (v : ℂ) / 2 - (s : ℂ))
      (Complex.I * (v : ℂ) / 2 + (s : ℂ)) (μ : ℂ)
    dwSingCoeff (x : ℂ) (t : ℂ) (v : ℂ) (ρ : ℂ) σ
        (cauchyContourTerm (fun μ ↦ -4 * (μ : ℂ)) R₂ [(-κ, κ)])
        (Complex.I * (v : ℂ) / 2 + (s : ℂ)) = 0 ∧
      dwSingCoeff (x : ℂ) (t : ℂ) (v : ℂ) (ρ : ℂ) σ
        (cauchyContourTerm (fun μ ↦ -4 * (μ : ℂ)) R₂ [(-κ, κ)])
        (Complex.I * (v : ℂ) / 2 - (s : ℂ)) = 0 := by
  intro v ρ s σ R₂
  obtain ⟨hv_ne, _, _, _⟩ := inner_velocity_sign ht0 ht1 hx0
  have hρ_pos := mkVRho_pos_inner hκ ht0.le ht1 hx
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hρ_pos
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hs2 : (s : ℂ) ^ 2 = (ρ : ℂ) := by exact_mod_cast Real.sq_sqrt hρ_pos.le
  obtain ⟨heq1, heq2, _, _⟩ := eq6_7_8_inner_general hκ ht0 ht1 hx0 hx
  have hne_pt : ∀ p ∈ ([(-κ, κ)] : List (ℝ × ℝ)), ∀ μ ∈ Set.uIcc p.1 p.2,
      Complex.I * (v : ℂ) / 2 + (s : ℂ) - (μ : ℂ) ≠ 0 ∧
        Complex.I * (v : ℂ) / 2 - (s : ℂ) - (μ : ℂ) ≠ 0 := by
    intro p _ μ _
    constructor <;> intro h <;> have him := congrArg Complex.im h <;>
      simp only [Complex.sub_im, Complex.add_im, Complex.div_ofNat_im, Complex.mul_im,
        Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, one_mul,
        mul_zero, add_zero, zero_add, sub_zero, Complex.zero_im] at him <;>
      exact hv_ne (by linarith)
  have hR2_eq : ∀ μ : ℝ, R₂ μ = mkVR2 v s (μ : ℂ) := fun μ ↦
    (mkVR2_eq_spectralR2 v s (μ : ℂ)).symm
  have hR₂_cont : Continuous fun μ : ℝ ↦ R₂ μ := by
    refine continuous_iff_continuousAt.mpr fun μ ↦ ?_
    simpa only [hR2_eq] using (hasDerivAt_mkVR2_and_mkVW (s := s) hv_ne μ).1.continuousAt
  have hint_fn : ∀ (k : ℂ), (∀ μ ∈ Set.uIcc (-κ) κ, k - (μ : ℂ) ≠ 0) →
      IntervalIntegrable (fun μ : ℝ ↦ ((-4 * (μ : ℂ)) * R₂ μ / (k - (μ : ℂ))) /
        (2 * (Real.pi : ℂ) * Complex.I)) MeasureTheory.volume (-κ) κ := by
    intro k hk
    exact (((((continuous_const.mul Complex.continuous_ofReal).mul hR₂_cont).continuousOn).div
      (continuousOn_const.sub Complex.continuous_ofReal.continuousOn) hk).div_const
      _).intervalIntegrable
  have hint₁ : ∀ p ∈ ([(-κ, κ)] : List (ℝ × ℝ)), IntervalIntegrable
      (fun μ : ℝ ↦ ((-4 * (μ : ℂ)) * R₂ μ /
          (Complex.I * (v : ℂ) / 2 + (s : ℂ) - (μ : ℂ))) /
        (2 * (Real.pi : ℂ) * Complex.I)) MeasureTheory.volume p.1 p.2 := by
    intro p hp; rw [List.mem_singleton.mp hp]
    exact hint_fn _ fun μ hμ ↦ (hne_pt (-κ, κ) (List.mem_singleton.mpr rfl) μ hμ).1
  have hint₂ : ∀ p ∈ ([(-κ, κ)] : List (ℝ × ℝ)), IntervalIntegrable
      (fun μ : ℝ ↦ ((-4 * (μ : ℂ)) * R₂ μ /
          (Complex.I * (v : ℂ) / 2 - (s : ℂ) - (μ : ℂ))) /
        (2 * (Real.pi : ℂ) * Complex.I)) MeasureTheory.volume p.1 p.2 := by
    intro p hp; rw [List.mem_singleton.mp hp]
    exact hint_fn _ fun μ hμ ↦ (hne_pt (-κ, κ) (List.mem_singleton.mpr rfl) μ hμ).2
  have hiff := dwSing_vanish_iff_hodograph_intervalIntegral
    (x := (x : ℂ)) (t := (t : ℂ)) (v := (v : ℂ)) (s := (s : ℂ)) (σ := σ) hs_ne
    (fun μ ↦ -4 * (μ : ℂ)) R₂ [(-κ, κ)] hne_pt hint₁ hint₂
  have hdiv : ∀ (A D : ℂ), (A / D) / (2 * (Real.pi : ℂ) * Complex.I) =
      Complex.I⁻¹ * ((A / D) / (2 * (Real.pi : ℂ))) := fun A D ↦ by
    rw [div_div, div_div, mul_comm (2 * (Real.pi : ℂ)) Complex.I, ← mul_assoc,
      div_eq_mul_inv, mul_inv, mul_comm Complex.I⁻¹]; ring
  rw [← hs2]
  refine hiff.mpr ⟨?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hconv : (∫ μ in (-κ)..κ,
        (-4 * (μ : ℂ) * R₂ μ / (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)) /
          (2 * (Real.pi : ℂ) * Complex.I)) =
        Complex.I⁻¹ * ∫ μ in (-κ)..κ,
          ((-4 * (μ : ℂ)) * mkVR2 v s (μ : ℂ) /
            (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)) /
              (2 * (Real.pi : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun μ _ ↦ ?_
      rw [hR2_eq μ, hdiv]
    rw [hconv, heq1]
    dsimp only [σ]
    rw [show Complex.I * ((if 0 ≤ v then (1 : ℝ) else -1 : ℝ) : ℂ) * (Complex.I⁻¹ *
        ∫ μ in (-κ)..κ,
          ((-4 * (μ : ℂ)) * mkVR2 v s (μ : ℂ) /
            (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)) /
              (2 * (Real.pi : ℂ))) =
        ((if 0 ≤ v then (1 : ℝ) else -1 : ℝ) : ℂ) *
          (Complex.I * Complex.I⁻¹) * ∫ μ in (-κ)..κ,
          ((-4 * (μ : ℂ)) * mkVR2 v s (μ : ℂ) /
            (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)) /
              (2 * (Real.pi : ℂ)) by ring,
      mul_inv_cancel₀ Complex.I_ne_zero, mul_one]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hconv : (∫ μ in (-κ)..κ,
        (((μ : ℂ) - Complex.I * (v : ℂ) / 2) * (-4 * (μ : ℂ)) * R₂ μ /
          (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)) /
            (2 * (Real.pi : ℂ) * Complex.I)) =
        Complex.I⁻¹ * ∫ μ in (-κ)..κ,
          ((-4 * (μ : ℂ) * ((μ : ℂ) - Complex.I * (v : ℂ) / 2)) * mkVR2 v s (μ : ℂ) /
            (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)) /
              (2 * (Real.pi : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun μ _ ↦ ?_
      rw [hR2_eq μ, show ((μ : ℂ) - Complex.I * (v : ℂ) / 2) * (-4 * (μ : ℂ)) * mkVR2 v s (μ : ℂ) =
        (-4 * (μ : ℂ) * ((μ : ℂ) - Complex.I * (v : ℂ) / 2)) * mkVR2 v s (μ : ℂ) by ring, hdiv]
    rw [hconv]
    calc
      (s : ℂ) ^ 2 * ((t : ℂ) - 1) = (ρ : ℂ) * ((t : ℂ) - 1) := by rw [hs2]
      _ = -Complex.I * ((if 0 ≤ v then (1 : ℝ) else -1 : ℝ) : ℂ) * ∫ μ in (-κ)..κ,
            ((-4 * (μ : ℂ) * ((μ : ℂ) - Complex.I * (v : ℂ) / 2)) * mkVR2 v s (μ : ℂ) /
              (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)) /
                (2 * (Real.pi : ℂ)) := heq2
      _ = -Complex.I * σ * (Complex.I⁻¹ * ∫ μ in (-κ)..κ,
            ((-4 * (μ : ℂ) * ((μ : ℂ) - Complex.I * (v : ℂ) / 2)) * mkVR2 v s (μ : ℂ) /
              (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)) /
                (2 * (Real.pi : ℂ))) := by
          dsimp only [σ]
          rw [show -Complex.I * (Complex.I * ((if 0 ≤ v then (1 : ℝ) else -1 : ℝ) : ℂ)) *
              (Complex.I⁻¹ * ∫ μ in (-κ)..κ,
                ((-4 * (μ : ℂ) * ((μ : ℂ) - Complex.I * (v : ℂ) / 2)) * mkVR2 v s (μ : ℂ) /
                  (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)) /
                    (2 * (Real.pi : ℂ))) =
              (-Complex.I * ((if 0 ≤ v then (1 : ℝ) else -1 : ℝ) : ℂ)) *
                (Complex.I * Complex.I⁻¹) * ∫ μ in (-κ)..κ,
                ((-4 * (μ : ℂ) * ((μ : ℂ) - Complex.I * (v : ℂ) / 2)) * mkVR2 v s (μ : ℂ) /
                  (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)) /
                    (2 * (Real.pi : ℂ)) by ring,
            mul_inv_cancel₀ Complex.I_ne_zero, mul_one]

/-- Counterexample refuting the literal printed numerator `√(κ - λ₂) - √(κ - λ₁)` in Eqs.
`(6.6)`–`(6.7)` (line 656) at `κ = 1`, `t = mkVTimeOfBeta 2`, `x = 1 / π` and `x = -1 / π`, and
showing that on `x = -1 / π` (`v > 0`) both `±(√(κ - λ₁) - √(κ - λ₂))` fail without `σ_v`. -/
theorem printed_eq6_7_8_sign_counterexample :
    let t := mkVTimeOfBeta 2; let x₁ := 1 / Real.pi; let x₂ := -(1 / Real.pi)
    let printedLHS (x : ℝ) :=
      let v := mkVVInner x t; let ρ := mkVRho 1 x t; let s := Real.sqrt ρ
      let Qp := (Complex.sqrt ((1 : ℂ) - (Complex.I * (v : ℂ) / 2 + (s : ℂ))) -
          Complex.sqrt ((1 : ℂ) - (Complex.I * (v : ℂ) / 2 - (s : ℂ)))) / mkVW v s 1
      (x - v * (t + (2 / Real.pi) * Qp.arg) - (4 / Real.pi) * (mkVR2 v s 1).re,
       Real.pi * ρ * (t + (2 / Real.pi) * Qp.arg) -
         ((2 * (1 : ℂ) + Complex.I * (v : ℂ)) * mkVR2 v s 1).im)
    (0 < x₁ ∧ x₁ < 4 * 1 / (Real.pi * mkBeta t) ∧
      (printedLHS x₁).1 ≠ 0 ∧ (printedLHS x₁).2 ≠ 0) ∧
    (0 < |x₂| ∧ |x₂| < 4 * 1 / (Real.pi * mkBeta t) ∧
      (printedLHS x₂).1 ≠ 0 ∧ (printedLHS x₂).2 ≠ 0 ∧
      let v := mkVVInner x₂ t; let ρ := mkVRho 1 x₂ t; let s := Real.sqrt ρ
      let Q := (Complex.sqrt ((1 : ℂ) - (Complex.I * (v : ℂ) / 2 - (s : ℂ))) -
          Complex.sqrt ((1 : ℂ) - (Complex.I * (v : ℂ) / 2 + (s : ℂ)))) / mkVW v s 1
      x₂ - v * (t + (2 / Real.pi) * Q.arg) - (4 / Real.pi) * (mkVR2 v s 1).re ≠ 0 ∧
      Real.pi * ρ * (t + (2 / Real.pi) * Q.arg) -
        ((2 * (1 : ℂ) + Complex.I * (v : ℂ)) * mkVR2 v s 1).im ≠ 0) := by
  intro t x₁ x₂ printedLHS
  have ht0 : 0 < t :=
    mkVTimeOfBeta_one ▸ strictMonoOn_mkVTimeOfBeta (by norm_num) (by norm_num) (by norm_num)
  have ht1 : t < 1 := (mkVTimeOfBeta_bijOn.mapsTo (by norm_num : (1 : ℝ) ≤ 2)).2
  have hβ2 : mkBeta t = 2 := mkBeta_mkVTimeOfBeta (by norm_num : (1 : ℝ) ≤ 2)
  have hpi := Real.pi_pos
  have hx₁_pos : 0 < x₁ := by positivity
  have hx_lt : ∀ x, |x| = 1 / Real.pi → |x| < 4 * 1 / (Real.pi * mkBeta t) := fun x hx ↦ by
    rw [hx, hβ2, div_lt_div_iff₀ hpi (by positivity)]; nlinarith
  have hx₂_abs : |x₂| = 1 / Real.pi := by dsimp [x₂]; rw [abs_neg, abs_of_pos hx₁_pos]
  let Qfn (x : ℝ) : ℂ := let v := mkVVInner x t; let s := Real.sqrt (mkVRho 1 x t)
    (Complex.sqrt ((1 : ℂ) - (Complex.I * (v : ℂ) / 2 - (s : ℂ))) -
      Complex.sqrt ((1 : ℂ) - (Complex.I * (v : ℂ) / 2 + (s : ℂ)))) / mkVW v s 1
  let Qpfn (x : ℝ) : ℂ := let v := mkVVInner x t; let s := Real.sqrt (mkVRho 1 x t)
    (Complex.sqrt ((1 : ℂ) - (Complex.I * (v : ℂ) / 2 + (s : ℂ))) -
      Complex.sqrt ((1 : ℂ) - (Complex.I * (v : ℂ) / 2 - (s : ℂ)))) / mkVW v s 1
  have hinfo : ∀ x, |x| = 1 / Real.pi → Qpfn x = -Qfn x ∧
      (Qfn x).arg = (if 0 ≤ mkVVInner x t then (1 : ℝ) else -1) * (Real.pi / 4) ∧
      (0 ≤ mkVVInner x t → 0 < (Qfn x).im) ∧ mkVRho 1 x t = 3 / 2 ∧
      mkVVInner x t = -Real.pi * x := fun x hx_eq ↦ by
    have hx_ne : x ≠ 0 := abs_pos.mp (by rw [hx_eq]; positivity)
    have hx_b := hx_lt x hx_eq
    obtain ⟨hq_form, hq_arg⟩ := inner_quotient_eq one_pos ht0 ht1 hx_ne hx_b
    simp only [Complex.ofReal_one] at hq_form hq_arg
    rw [hβ2, show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one] at hq_form hq_arg
    rw [Real.arctan_one] at hq_arg
    refine ⟨by dsimp [Qfn, Qpfn]; ring, hq_arg, fun hv_nn ↦ ?_, ?_, ?_⟩
    · have hs_pos : 0 < Real.sqrt (mkVRho 1 x t) :=
        Real.sqrt_pos.mpr (mkVRho_pos_inner one_pos ht0.le ht1 hx_b)
      change 0 < ((Complex.sqrt _ - Complex.sqrt _) / _).im
      rw [hq_form, ite_eq_left_iff.mpr fun h ↦ absurd hv_nn h, hx_eq]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_one, mul_zero,
        sub_zero, add_zero, Complex.add_im, Complex.one_im, zero_add]
      rw [show 1 - Real.pi * 2 * (1 / Real.pi) / 4 = 1 / 2 by field_simp [hpi.ne']; ring]
      positivity
    · rw [mkVRho_inner hx_b, hβ2, show x ^ 2 = (1 / Real.pi) ^ 2 by rw [← sq_abs, hx_eq]]
      field_simp [hpi.ne']; ring
    · rw [mkVVInner_apply, hβ2, show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one]; ring
  obtain ⟨hQp1, hQ1r, _, hρ1, hv1_eq⟩ := hinfo x₁ (abs_of_pos hx₁_pos)
  obtain ⟨hQp2, hQ2r, hQ2i, hρ2, hv2_eq⟩ := hinfo x₂ hx₂_abs
  have hv1 : mkVVInner x₁ t = -1 := by rw [hv1_eq]; dsimp [x₁]; field_simp [hpi.ne']
  have hv2 : mkVVInner x₂ t = 1 := by rw [hv2_eq]; dsimp [x₂]; field_simp [hpi.ne']
  have hQ1_arg : (Qfn x₁).arg = (-1 : ℝ) * (Real.pi / 4) := by
    rw [hQ1r, hv1, ite_eq_right_iff.mpr (by norm_num)]
  have hQp1_arg : (Qpfn x₁).arg = 3 * (Real.pi / 4) := by
    rw [hQp1, Complex.arg_neg_eq_arg_add_pi_of_im_neg (Complex.arg_neg_iff.mp (by
      rw [hQ1_arg]; linarith)), hQ1_arg]; ring
  have hQ2_arg : (Qfn x₂).arg = (1 : ℝ) * (Real.pi / 4) := by
    rw [hQ2r, hv2, ite_eq_left_iff.mpr (by norm_num)]
  have hQp2_arg : (Qpfn x₂).arg = (-3 : ℝ) * (Real.pi / 4) := by
    rw [hQp2, Complex.arg_neg_eq_arg_sub_pi_of_im_pos (hQ2i (by linarith)), hQ2_arg]; ring
  have hx₁_lt : x₁ < 4 * 1 / (Real.pi * mkBeta t) :=
    abs_of_pos hx₁_pos ▸ hx_lt x₁ (abs_of_pos hx₁_pos)
  obtain ⟨h1_eq, h2_eq⟩ := eq6_7_8_inner_pos_x one_pos ht0 ht1 hx₁_pos hx₁_lt
  simp only [Complex.ofReal_one] at h1_eq h2_eq; change _ = 0 at h1_eq h2_eq
  have ht_val : t = 1 / Real.pi + 1 / 2 := by
    dsimp [t]; rw [mkVTimeOfBeta_apply, show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one,
      Real.arctan_one]; field_simp [hpi.ne']; ring
  have hR2 := inner_mkVR2_eq one_pos ht0 ht1 (neg_ne_zero.mpr hx₁_pos.ne') (hx_lt x₂ hx₂_abs)
  dsimp only at hR2; rw [hβ2, hx₂_abs, hv2, ite_eq_left_iff.mpr (by norm_num),
    show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one] at hR2; simp only [Complex.ofReal_one] at hR2
  have hRe2 : (mkVR2 1 (Real.sqrt (mkVRho 1 x₂ t)) 1).re = 1 / 2 := by
    rw [hR2]; simp; field_simp [hpi.ne']; ring
  have hIm2 : ((2 * (1 : ℂ) + Complex.I * ((1 : ℝ) : ℂ)) *
      mkVR2 1 (Real.sqrt (mkVRho 1 x₂ t)) 1).im = -(3 / 2) := by
    rw [hR2]; simp [Complex.mul_im]; field_simp [hpi.ne']; ring
  have hm (r : ℝ) : 2 / Real.pi * (r * (Real.pi / 4)) = r / 2 := by field_simp [hpi.ne']; ring
  dsimp only [Qfn, Qpfn] at hQ1_arg hQp1_arg hQ2_arg hQp2_arg
  refine ⟨⟨hx₁_pos, hx₁_lt, ?_, ?_⟩,
    ⟨by rw [hx₂_abs]; exact hx₁_pos, hx_lt x₂ hx₂_abs, ?_, ?_, ?_, ?_⟩⟩
  · change x₁ - _ - _ ≠ 0; rw [hQp1_arg, hv1, hm]; rw [hQ1_arg, hv1, hm] at h1_eq; intro; linarith
  · change _ - _ ≠ 0; rw [hQp1_arg, hρ1, hm]; rw [hQ1_arg, hρ1, hm] at h2_eq
    intro hbad; linarith [show 3 * Real.pi = 0 by linear_combination hbad - h2_eq]
  · change x₂ - _ - _ ≠ 0; rw [hQp2_arg, hv2, hm, hRe2, ht_val]
    intro hbad; dsimp [x₂] at hbad; field_simp [hpi.ne'] at hbad; linarith [Real.pi_lt_four]
  · change _ - _ ≠ 0; rw [hQp2_arg, hv2, hm, hIm2, hρ2, ht_val]
    intro hbad; field_simp [hpi.ne'] at hbad; linarith [Real.pi_gt_three]
  · rw [hQ2_arg, hv2, hm, hRe2, ht_val]
    intro hbad; dsimp [x₂] at hbad; field_simp [hpi.ne'] at hbad; linarith [Real.pi_gt_three]
  · rw [hQ2_arg, hv2, hm, hIm2, hρ2, ht_val]
    intro hbad; field_simp [hpi.ne'] at hbad; linarith [Real.pi_gt_three]

end GeneralTHodograph

end Papers.arxiv_2307_09030
