module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Remy, Maria Suwińska, "On Gevrey
   regularity of solutions for inhomogeneous nonlinear moment partial differential equations",
   arXiv:2309.01702, https://arxiv.org/abs/2309.01702. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2309_01702.MomentDeriv
public import Papers.arxiv_2309_01702.MomentFunctions
public import Papers.arxiv_2309_01702.NagumoNorms
public import Papers.arxiv_2309_01702.Polydisc
public import Papers.arxiv_2309_01702.RegularMoments

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Section 6 Proof-Line Errata Disproofs and Repairs (`arXiv:2309.01702`)

Formalizes the two Section 6 proof-line errata disproofs and sharp repair from
Remy–Suwińska (`arXiv:2309.01702v1`, `nonlinear_moment_PDE_V11.tex`), proved under standard Lean
axioms:

* **Nagumo derivative bound at zero multi-index (`L1055–1060`)**:
  `not_nagumo_deriv_bound_at_zero_alpha`.
* **Moment-ratio product lower bound (`L1408–1413`)**: `halfScaledKernel_e`, `halfScaledKernel_E`,
  `halfScaledMoment`, `kernelPairLtTwo_halfScaled`, `isMomentFunction_halfScaled`,
  `momentSeq_halfScaled`, `isRegularMomentFunction_halfScaled`,
  `moment_ratio_prod_lower_bound_repaired`,
  `not_moment_ratio_prod_lower_bound_without_j_exponent`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2309_01702

section Section6Errata

/-- Erratum disproof for the proof of the main Gevrey theorem: applying the modified Nagumo
derivative estimate at index `(h + i_ℓ) α_σ` fails when `h + i_ℓ = 0`, because
`binomCoeff 0 (q d) = 0` for `q d ≥ 1`, making the right-hand side vanish while the left-hand
modified Nagumo norm at `0 + q` is strictly positive (`1 / 2 > 0` for `φ₀(x) = x`). -/
theorem not_nagumo_deriv_bound_at_zero_alpha :
    let ρ : Fin 1 → ℝ := ![1]; let s : Fin 1 → ℝ := ![1]
    let m : Fin 1 → ℂ → ℂ := ![gammaMomentFunction 1]
    let hm : ∀ d, IsRegularMomentFunction (s d) (m d) :=
      Fin.forall_fin_one.mpr (isRegularMomentFunction_gamma zero_lt_one)
    let hρ : ∀ d, 0 < ρ d := Fin.forall_fin_one.mpr zero_lt_one
    let q : Fin 1 → ℕ := ![1]
    let φ₀ : HolomorphicPolydisc ρ :=
      HolomorphicOn.of (polydisc ρ) (fun z ↦ z 0) (differentiable_apply 0).differentiableOn
    0 < modifiedNagumoNorm (0 + fun d ↦ (q d : ℝ)) (1 / 2) s
        (momentDerivMultiPolydisc hm hρ q φ₀) ∧
      ((q 0).factorial : ℝ) ^ (s 0) * (binomCoeff 0 (q 0)) ^ (s 0) = 0 ∧
      ∀ C : ℝ, ¬ modifiedNagumoNorm (0 + fun d ↦ (q d : ℝ)) (1 / 2) s
          (momentDerivMultiPolydisc hm hρ q φ₀) ≤
        C ^ (∑ d, q d) *
          (∏ d, ((q d).factorial : ℝ) ^ (s d) * (binomCoeff 0 (q d)) ^ (s d)) *
          modifiedNagumoNorm 0 (1 / 2) s φ₀ := by
  intro ρ s m hm hρ q φ₀
  have hs : ∀ d, 0 < s d := Fin.forall_fin_one.mpr zero_lt_one
  have hmin_r : minRadius ρ = 1 := by
    rw [minRadius_def]; exact Finset.inf'_singleton (f := ρ) (b := (0 : Fin 1))
  have hr₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hrρ : (1 / 2 : ℝ) < minRadius ρ := by rw [hmin_r]; norm_num
  have hφ_tc : ∀ α : Fin 1 → ℕ, taylorCoeff φ₀ α = if α = ![1] then 1 else 0 := by
    have hEq : (fun α : Fin 1 → ℕ ↦ if α = ![1] then (1 : ℂ) else 0) = taylorCoeff φ₀ := by
      refine eq_taylorCoeff_of_hasSum hρ φ₀ fun z hz ↦ ?_
      rw [HolomorphicOn.extend_of_mem _ _ hz]
      refine (hasSum_ite_eq (![1] : Fin 1 → ℕ) (z 0)).congr_fun fun α ↦ ?_
      by_cases hα : α = ![1] <;> simp [hα]
    intro α; exact (congrFun hEq α).symm
  have hderiv_eq : momentDerivMultiPolydisc hm hρ q φ₀ = 1 := by
    refine eq_of_taylorCoeff_eq fun α ↦ ?_
    rw [taylorCoeff_momentDerivMultiPolydisc, taylorCoeff_one_fun hρ, Fin.prod_univ_one, hφ_tc]
    by_cases hα : α = 0
    · subst hα
      have hadd : (0 : Fin 1 → ℕ) + q = ![1] := by ext d; fin_cases d; simp [q]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hadd,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
      have hm0 : m 0 = gammaMomentFunction 1 := rfl
      have hq0 : q 0 = 1 := rfl
      rw [hm0, hq0, momentSeq_gammaMomentFunction zero_lt_one,
        momentSeq_gammaMomentFunction zero_lt_one]
      norm_num [Real.Gamma_two]
    · have hne : α + q ≠ ![1] := fun heq ↦ hα (by
        ext d; fin_cases d
        have h0 : α 0 + 1 = 1 := congrFun heq 0
        change α 0 = 0; omega)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
  have hnorm_pos : modifiedNagumoNorm (0 + fun d ↦ (q d : ℝ)) (1 / 2) s
      (momentDerivMultiPolydisc hm hρ q φ₀) = 1 / 2 := by
    have hα_pos : IsNagumoAlpha (0 + fun d ↦ (q d : ℝ)) :=
      isNagumoAlpha_of_one_le (Fin.forall_fin_one.mpr (by simp [q]))
    rw [hderiv_eq, modifiedNagumoNorm_one hα_pos hr₀ hrρ hs, coordSum_def, Fin.sum_univ_one]
    simp [q]
  have hbinom_zero : ((q 0).factorial : ℝ) ^ (s 0) * (binomCoeff 0 (q 0)) ^ (s 0) = 0 := by
    have hq0 : q 0 = 1 := rfl; have hs0 : s 0 = 1 := rfl
    rw [hq0, hs0, binomCoeff_zero_left_succ]; simp
  refine ⟨by rw [hnorm_pos]; norm_num, hbinom_zero, fun C hle ↦ ?_⟩
  rw [hnorm_pos, Fin.prod_univ_one, hbinom_zero] at hle; linarith

/-- Exponentially rescaled kernel `e(z) = 2 z exp(-2 z)` of order `1`. -/
noncomputable def halfScaledKernel_e (z : ℂ) : ℂ := 2 * z * Complex.exp (-2 * z)

/-- Definitional unfolding of `halfScaledKernel_e`. -/
theorem halfScaledKernel_e_def (z : ℂ) :
    halfScaledKernel_e z = 2 * z * Complex.exp (-2 * z) := by rw [halfScaledKernel_e]

/-- Entire kernel `E(z) = exp(2 z)` associated to `halfScaledMoment`. -/
noncomputable def halfScaledKernel_E (z : ℂ) : ℂ := Complex.exp (2 * z)

/-- Definitional unfolding of `halfScaledKernel_E`. -/
theorem halfScaledKernel_E_def (z : ℂ) : halfScaledKernel_E z = Complex.exp (2 * z) := by
  rw [halfScaledKernel_E]

/-- Regular moment function `m(z) = 2^{-z} Γ(1 + z)` of order `1`, satisfying
`m(j + 1) / m(j) = (1 / 2) * (j + 1)`. -/
noncomputable def halfScaledMoment (z : ℂ) : ℂ := (2 : ℂ) ^ (-z) * gammaMomentFunction 1 z

/-- Definitional unfolding of `halfScaledMoment`. -/
theorem halfScaledMoment_def (z : ℂ) :
    halfScaledMoment z = (2 : ℂ) ^ (-z) * gammaMomentFunction 1 z := by rw [halfScaledMoment]

private lemma halfScaledKernel_e_exp_flat :
    ∀ ε > 0, ∃ A > 0, ∃ B > 0, ∀ x ∈ openSectorDir 0 (Real.pi * 1 - ε),
      ‖halfScaledKernel_e x‖ ≤ A * Real.exp (-(‖x‖ / B) ^ (1 / (1 : ℝ))) := by
  intro ε _
  rcases le_or_gt (Real.pi * 1 - ε) 0 with hle | hpos
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x hx ↦ False.elim ?_⟩
    rcases mem_openSectorDir_iff.mp hx with ⟨_, _, θ, hθ, _⟩
    simp only [sub_zero] at hθ; linarith [abs_nonneg θ]
  · let ω : ℝ := (Real.pi * 1 - ε) / 2
    have hω_pos : 0 < ω := half_pos hpos
    have hω_lt : ω < Real.pi / 2 := by dsimp only [ω]; linarith
    let c : ℝ := Real.cos ω
    have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hω_lt⟩
    refine ⟨2 / c, by positivity, 1 / c, by positivity, fun x hx ↦ ?_⟩
    have hx' : x ∈ Complex.openSector ω := by
      rwa [← openSectorDir_zero_eq_openSector (by linarith [Real.pi_pos])]
    obtain ⟨_, hx_arg⟩ := Complex.mem_openSector_iff.mp hx'
    have hcos_le : c ≤ Real.cos x.arg := by
      dsimp only [c]; rw [← Real.cos_abs x.arg]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hx_arg.le
    have hx_re_eq : x.re = ‖x‖ * Real.cos x.arg := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I x, Complex.exp_mul_I]
      simp
    have hx_re : c * ‖x‖ ≤ x.re := by
      rw [hx_re_eq, mul_comm]; exact mul_le_mul_of_nonneg_left hcos_le (norm_nonneg x)
    let u : ℝ := c * ‖x‖
    have hmul_exp : ‖x‖ * Real.exp (-u) ≤ 1 / c := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
      calc ‖x‖ = (1 / c) * u := by dsimp only [u]; field_simp [hc_pos.ne']
        _ ≤ (1 / c) * Real.exp u :=
            mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
              (Real.add_one_le_exp u)) (by positivity)
    rw [halfScaledKernel_e_def, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_exp,
      show (-2 * x).re = -2 * x.re by simp, div_div_eq_mul_div, div_one, div_self one_ne_zero,
      Real.rpow_one]
    calc 2 * ‖x‖ * Real.exp (-2 * x.re)
        ≤ 2 * ‖x‖ * (Real.exp (-u) * Real.exp (-u)) := by
          rw [← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp only [u]; linarith))
            (by positivity)
      _ = 2 * (‖x‖ * Real.exp (-u)) * Real.exp (-u) := by ring
      _ ≤ 2 * (1 / c) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul_exp zero_le_two)
            (Real.exp_pos _).le
      _ = (2 / c) * Real.exp (-(‖x‖ * c)) := by dsimp only [u]; ring_nf

/-- `(halfScaledKernel_e, halfScaledKernel_E, halfScaledMoment)` is a valid `KernelPairLtTwo 1`. -/
theorem kernelPairLtTwo_halfScaled :
    KernelPairLtTwo 1 halfScaledKernel_e halfScaledKernel_E halfScaledMoment where
  s_pos := zero_lt_one
  s_lt_two := one_lt_two
  e_holomorphic := fun x _ ↦ by
    change DifferentiableWithinAt ℂ (fun z ↦ 2 * z * Complex.exp (-2 * z)) _ x
    exact (((differentiable_const 2).mul differentiable_id).mul
      (Complex.differentiable_exp.comp
        ((differentiable_const (-2)).mul differentiable_id))).differentiableAt
      |>.differentiableWithinAt
  e_pos_real := fun t ht ↦ by
    have he : halfScaledKernel_e t = ((2 * t * Real.exp (-2 * t) : ℝ) : ℂ) := by
      rw [halfScaledKernel_e_def, show (-2 * (t : ℂ)) = (((-2 * t : ℝ) : ℂ)) by push_cast; ring,
        ← Complex.ofReal_exp]; push_cast; rfl
    rw [he, Complex.ofReal_im, Complex.ofReal_re]; exact ⟨rfl, by positivity⟩
  e_integrable_zero := by
    have hev : EqOn (fun t : ℝ ↦ t⁻¹ * (halfScaledKernel_e t).re)
        (fun t : ℝ ↦ 2 * Real.exp (-2 * t)) (Set.Ioo 0 1) := fun t ht ↦ by
      have he : (halfScaledKernel_e t).re = 2 * t * Real.exp (-2 * t) := by
        rw [halfScaledKernel_e_def, show (-2 * (t : ℂ)) = (((-2 * t : ℝ) : ℂ)) by push_cast; ring,
          ← Complex.ofReal_exp, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      dsimp only; rw [he]; field_simp [ht.1.ne']
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 1)).congr_fun
      (fun t ht ↦ (hev ht).symm) measurableSet_Ioo
  e_exp_flat := halfScaledKernel_e_exp_flat
  E_entire := Complex.differentiable_exp.comp ((differentiable_const 2).mul differentiable_id)
  E_exp_growth := ⟨1, zero_lt_one, 1 / 2, by norm_num, fun z ↦ by
    rw [halfScaledKernel_E_def, Complex.norm_exp, one_mul, div_one, Real.rpow_one,
      show (2 * z).re = 2 * z.re by simp, show ‖z‖ / (1 / 2 : ℝ) = 2 * ‖z‖ by ring]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Complex.re_le_norm z) zero_le_two)⟩
  E_integrable_infty := fun θ hθ ↦ by
    have hθ' : |θ - Real.pi| < Real.pi / 2 := by
      simpa only [show Real.pi * (2 - 1) / 2 = Real.pi / 2 by ring] using hθ
    have hcos_pos : 0 < Real.cos (θ - Real.pi) := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ')
    have hcos_neg : Real.cos θ < 0 := by have h := Real.cos_sub_pi θ; linarith
    refine (integrableOn_exp_mul_Ioi (by linarith : 2 * Real.cos θ < 0) 1).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.norm (ContinuousOn.mul ?_ ?_))
        measurableSet_Ioi
      · refine ContinuousOn.inv₀ (Complex.continuous_ofReal.mul continuous_const).continuousOn
          fun r hr ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith [mem_Ioi.mp hr]))
            (Complex.exp_ne_zero _)
      · exact (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.mul continuous_const))).continuousOn
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr1 : 1 < r := mem_Ioi.mp hr
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_inv, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (zero_lt_one.trans hr1).le, Complex.norm_exp_ofReal_mul_I, mul_one,
        halfScaledKernel_E_def, Complex.norm_exp]
      have hre : (2 * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re =
          (2 * Real.cos θ) * r := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re, Complex.mul_im,
          Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      rw [hre]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ hr1.le)
  m_mellin := fun z hz ↦ by
    have hw : 0 < (1 + z).re := by simp; linarith
    rw [halfScaledMoment_def, gammaMomentFunction_def, Complex.ofReal_one, one_mul,
      Complex.Gamma_eq_integral hw, Complex.GammaIntegral]
    have hconv : (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) * halfScaledKernel_e t) =
        (2 : ℂ) ^ (-z) * (2 : ℂ) *
          ∫ t in Set.Ioi (0 : ℝ), ((2 * t : ℝ) : ℂ) ^ ((1 + z) - 1) *
            Complex.exp (-((2 * t : ℝ) : ℂ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hpow_t : (t : ℂ) ^ (z - 1) * (t : ℂ) = (t : ℂ) ^ z := by
        conv_lhs => rhs; rw [← Complex.cpow_one (t : ℂ)]
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne'), sub_add_cancel]
      have hpow_2t : ((2 * t : ℝ) : ℂ) ^ ((1 + z) - 1) = (2 : ℂ) ^ z * (t : ℂ) ^ z := by
        rw [show (1 + z : ℂ) - 1 = z by ring, Complex.ofReal_mul, Complex.ofReal_ofNat]
        exact Complex.mul_cpow_ofReal_nonneg zero_le_two ht0.le z
      have hcancel : (2 : ℂ) ^ (-z) * (2 : ℂ) * ((2 : ℂ) ^ z * (t : ℂ) ^ z) =
          2 * (t : ℂ) ^ z := by
        rw [mul_comm ((2 : ℂ) ^ (-z)) 2, mul_assoc 2 ((2 : ℂ) ^ (-z)),
          ← mul_assoc ((2 : ℂ) ^ (-z)), ← Complex.cpow_add _ _ (by norm_num), neg_add_cancel,
          Complex.cpow_zero, one_mul]
      rw [halfScaledKernel_e_def, show (-2 * (t : ℂ)) = -((2 * t : ℝ) : ℂ) by push_cast; ring]
      calc (t : ℂ) ^ (z - 1) * (2 * (t : ℂ) * Complex.exp (-((2 * t : ℝ) : ℂ)))
          = 2 * ((t : ℂ) ^ (z - 1) * (t : ℂ)) * Complex.exp (-((2 * t : ℝ) : ℂ)) := by ring
        _ = 2 * (t : ℂ) ^ z * Complex.exp (-((2 * t : ℝ) : ℂ)) := by rw [hpow_t]
        _ = (2 : ℂ) ^ (-z) * (2 : ℂ) * ((2 : ℂ) ^ z * (t : ℂ) ^ z) *
              Complex.exp (-((2 * t : ℝ) : ℂ)) := by rw [hcancel]
        _ = (2 : ℂ) ^ (-z) * (2 : ℂ) *
              (((2 * t : ℝ) : ℂ) ^ ((1 + z) - 1) * Complex.exp (-((2 * t : ℝ) : ℂ))) := by
            rw [hpow_2t]; ring
    rw [hconv]
    have hscale := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ (u : ℂ) ^ ((1 + z) - 1) * Complex.exp (-(u : ℂ))) 0 (by norm_num : (0 : ℝ) < 2)
    rw [mul_zero] at hscale; rw [hscale, Complex.real_smul]; push_cast
    rw [mul_assoc, ← mul_assoc (2 : ℂ) (2⁻¹ : ℂ), mul_inv_cancel₀ (by norm_num), one_mul]
    simp_rw [mul_comm (Complex.exp _)]
  m_zero := by
    rw [halfScaledMoment_def, neg_zero, Complex.cpow_zero, one_mul, gammaMomentFunction_def,
      mul_zero, add_zero, Complex.Gamma_one]
  E_hasSum := fun z ↦ by
    have hsum := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (2 * z)
    rw [← Complex.exp_eq_exp_ℂ, ← halfScaledKernel_E_def] at hsum
    refine hsum.congr_fun fun j ↦ ?_
    rw [halfScaledMoment_def, gammaMomentFunction_def, Complex.ofReal_one, one_mul,
      Complex.cpow_neg, show 1 + (j : ℂ) = (j : ℂ) + 1 by ring,
      Complex.Gamma_nat_eq_factorial, Complex.cpow_natCast, div_eq_mul_inv, mul_inv, inv_inv,
      mul_pow, mul_comm ((2 : ℂ) ^ j)]
    ring

/-- `halfScaledMoment` is a moment function of order `1`. -/
theorem isMomentFunction_halfScaled : IsMomentFunction 1 halfScaledMoment :=
  kernelPairLtTwo_halfScaled.isMomentFunction

/-- Exact moment sequence `momentSeq halfScaledMoment j = (1 / 2) ^ j * j!`. -/
@[simp]
theorem momentSeq_halfScaled (j : ℕ) :
    momentSeq halfScaledMoment j = (1 / 2 : ℝ) ^ j * (j.factorial : ℝ) := by
  rw [momentSeq_def, halfScaledMoment_def, gammaMomentFunction_def, Complex.ofReal_one, one_mul,
    Complex.cpow_neg, Complex.cpow_natCast, show 1 + (j : ℂ) = (j : ℂ) + 1 by ring,
    Complex.Gamma_nat_eq_factorial]
  have hcast : ((2 : ℂ) ^ j)⁻¹ * (j.factorial : ℂ) =
      (((1 / 2 : ℝ) ^ j * (j.factorial : ℝ) : ℝ) : ℂ) := by push_cast; simp [inv_pow]
  rw [hcast, Complex.ofReal_re]

private lemma halfScaledMoment_ratio (j : ℕ) :
    momentSeq halfScaledMoment (j + 1) / momentSeq halfScaledMoment j =
      (1 / 2 : ℝ) * ((j : ℝ) + 1) := by
  rw [momentSeq_halfScaled (j + 1), momentSeq_halfScaled j, pow_succ, Nat.factorial_succ]
  have hne : (1 / 2 : ℝ) ^ j * (j.factorial : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero j (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  push_cast; field_simp [hne]

/-- `halfScaledMoment` is a regular moment function of order `1` (with `a = A = 1 / 2`). -/
theorem isRegularMomentFunction_halfScaled : IsRegularMomentFunction 1 halfScaledMoment where
  isMoment := isMomentFunction_halfScaled
  exists_ratio_bounds := ⟨1 / 2, by norm_num, 1 / 2, by norm_num, fun j ↦ by
    rw [halfScaledMoment_ratio j, Real.rpow_one]; exact ⟨le_rfl, le_rfl⟩⟩

/-- Repaired moment-ratio product lower bound: whenever `a₀ * (k + 1)^s₀ ≤ m₀(k + 1) / m₀(k)` for
all `k` (`0 < a₀`, `s₀ > 0`), the `j`-fold product at stride `v + a` satisfies the sharp lower
bound with exponent `a₀ ^ (j * v)` (rather than `a₀ ^ v`). -/
theorem moment_ratio_prod_lower_bound_repaired {s₀ a₀ : ℝ} {m₀ : ℂ → ℂ}
    (hm₀ : IsMomentFunction s₀ m₀) (ha₀ : 0 < a₀)
    (hstep : ∀ k : ℕ, a₀ * ((k : ℝ) + 1) ^ s₀ ≤ momentSeq m₀ (k + 1) / momentSeq m₀ k)
    (j v a : ℕ) :
    a₀ ^ (j * v) *
        (∏ k ∈ Finset.range j, ∏ ℓ ∈ Finset.Icc 1 v, ((k * (v + a) + ℓ : ℕ) : ℝ)) ^ s₀ ≤
      ∏ k ∈ Finset.range j,
        momentSeq m₀ (k * (v + a) + v) / momentSeq m₀ (k * (v + a)) := by
  have hsingle : ∀ n : ℕ,
      a₀ ^ v * (∏ ℓ ∈ Finset.Icc 1 v, ((n + ℓ : ℕ) : ℝ)) ^ s₀ ≤
        momentSeq m₀ (n + v) / momentSeq m₀ n := fun n ↦ by
    induction v with
    | zero => simp [div_self (hm₀.momentSeq_ne_zero n)]
    | succ v ih =>
      have hsplit : momentSeq m₀ (n + (v + 1)) / momentSeq m₀ n =
          (momentSeq m₀ (n + v) / momentSeq m₀ n) *
            (momentSeq m₀ ((n + v) + 1) / momentSeq m₀ (n + v)) := by
        rw [← add_assoc, mul_comm (momentSeq m₀ (n + v) / momentSeq m₀ n),
          div_mul_div_cancel₀ (hm₀.momentSeq_ne_zero (n + v))]
      have hIcc : ∏ ℓ ∈ Finset.Icc 1 (v + 1), ((n + ℓ : ℕ) : ℝ) =
          (∏ ℓ ∈ Finset.Icc 1 v, ((n + ℓ : ℕ) : ℝ)) * (((n + v : ℕ) : ℝ) + 1) := by
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ v + 1)]; push_cast; ring
      rw [hsplit, hIcc, Real.mul_rpow (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity),
        pow_succ]
      calc a₀ ^ v * a₀ *
            ((∏ ℓ ∈ Finset.Icc 1 v, ((n + ℓ : ℕ) : ℝ)) ^ s₀ * (((n + v : ℕ) : ℝ) + 1) ^ s₀)
          = (a₀ ^ v * (∏ ℓ ∈ Finset.Icc 1 v, ((n + ℓ : ℕ) : ℝ)) ^ s₀) *
              (a₀ * (((n + v : ℕ) : ℝ) + 1) ^ s₀) := by ring
        _ ≤ (momentSeq m₀ (n + v) / momentSeq m₀ n) *
              (momentSeq m₀ ((n + v) + 1) / momentSeq m₀ (n + v)) :=
            mul_le_mul ih (hstep (n + v)) (by positivity)
              (div_nonneg (hm₀.momentSeq_pos _).le (hm₀.momentSeq_pos _).le)
  have hprod_ge : (∏ k ∈ Finset.range j,
        a₀ ^ v * (∏ ℓ ∈ Finset.Icc 1 v, ((k * (v + a) + ℓ : ℕ) : ℝ)) ^ s₀) ≤
      ∏ k ∈ Finset.range j,
        momentSeq m₀ (k * (v + a) + v) / momentSeq m₀ (k * (v + a)) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (pow_nonneg ha₀.le v)
      (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) _))
      fun k _ ↦ hsingle (k * (v + a))
  refine le_trans (le_of_eq ?_) hprod_ge
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm v j]
  congr 1; clear hprod_ge hsingle
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ,
      Real.mul_rpow (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
        (Finset.prod_nonneg fun _ _ ↦ by positivity), ih]

/-- Erratum disproof for the moment-ratio product lower bound: omitting the exponent `j` on `a₀^v`
falsifies the product lower bound: for `s₀ = 1`, `m₀ = halfScaledMoment`, `v = 1`, `κ = 1`,
`i = 0`, at `a₀ = 1 / 2` and `j = 2` we have `3 / 4 < 3 / 2`, and in fact no constant `a₀ > 0`
satisfies the unexponentiated inequality for all `j : ℕ`. -/
theorem not_moment_ratio_prod_lower_bound_without_j_exponent :
    (∀ k : ℕ, (1 / 2 : ℝ) * ((k : ℝ) + 1) ^ (1 : ℝ) ≤
        momentSeq halfScaledMoment (k + 1) / momentSeq halfScaledMoment k) ∧
      (∏ k ∈ Finset.range 2,
          momentSeq halfScaledMoment (k * 2 + 1) / momentSeq halfScaledMoment (k * 2)) <
        (1 / 2 : ℝ) ^ 1 *
          (∏ k ∈ Finset.range 2, ∏ ℓ ∈ Finset.Icc 1 1, ((k * 2 + ℓ : ℕ) : ℝ)) ^ (1 : ℝ) ∧
      ¬ ∃ a₀ > 0, ∀ j : ℕ,
        a₀ ^ (1 : ℕ) *
          (∏ k ∈ Finset.range j, ∏ ℓ ∈ Finset.Icc 1 1, ((k * 2 + ℓ : ℕ) : ℝ)) ^ (1 : ℝ) ≤
          ∏ k ∈ Finset.range j,
            momentSeq halfScaledMoment (k * 2 + 1) / momentSeq halfScaledMoment (k * 2) := by
  have hprod_eq : ∀ j : ℕ,
      (∏ k ∈ Finset.range j,
          momentSeq halfScaledMoment (k * 2 + 1) / momentSeq halfScaledMoment (k * 2)) =
        (1 / 2 : ℝ) ^ j *
          (∏ k ∈ Finset.range j, ∏ ℓ ∈ Finset.Icc 1 1, ((k * 2 + ℓ : ℕ) : ℝ)) ^ (1 : ℝ) := by
    intro j
    simp_rw [halfScaledMoment_ratio, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Finset.Icc_self, Finset.prod_singleton, Real.rpow_one]
    push_cast; rfl
  refine ⟨fun k ↦ by rw [halfScaledMoment_ratio, Real.rpow_one], ?_, ?_⟩
  · rw [hprod_eq 2]; norm_num [Finset.prod_range_succ]
  · rintro ⟨a₀, ha₀, hbd⟩
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one ha₀ (by norm_num : (1 / 2 : ℝ) < 1)
    have hbdj := hbd j
    rw [hprod_eq j, pow_one, Real.rpow_one] at hbdj
    have hpos : 0 < ∏ k ∈ Finset.range j, ∏ ℓ ∈ Finset.Icc 1 1, ((k * 2 + ℓ : ℕ) : ℝ) :=
      Finset.prod_pos fun k _ ↦ Finset.prod_pos fun ℓ hℓ ↦
        Nat.cast_pos.mpr (by simp only [Finset.mem_Icc] at hℓ; omega)
    linarith [le_of_mul_le_mul_right hbdj hpos]

end Section6Errata

end Papers.arxiv_2309_01702
