module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12522.ApproxFisherSteklov

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Uniform Fisher-Information Bounds for Half-Galerkin Approximations (`arXiv:2303.12522`)

This module derives the Sobolev CFHS dissipation bound and the `n`-independent Gronwall
exponential estimate on `fisherFun hab (θ_n t) + ‖u_{n,tx}(t)‖_{L²}² + ‖u_{n,xx}(t)‖_{L²}²`
along any `IsApproxSolution1D`.

## Main declarations

* `Papers.«arxiv-2303.12522».sobolev_fisher_diss_rhs_bound`: Sobolev CFHS + Agmon nonlinear
  coupling estimate absorbing `μ ∫ (θ_x² / θ) v_x dx` into the logarithmic Hessian dissipation
  `2 ∫ θ [(log θ)_{xx}]² dx` and `C₂ ∫ v_x² dx` with `C₂` depending only on `μ` and the
  total energy bound `E₀`.
* `Papers.«arxiv-2303.12522».approx_fisher_uniform_bound`: `n`-independent Gronwall bound
  `fisherFun hab (θ_n t) + ‖u_{n,tx}(t)‖_{L²}² + ‖u_{n,xx}(t)‖_{L²}² ≤ C₁ exp (C₂ t)` for
  all `t ∈ [0, T]`.

## Source correspondence

* `main.tex`:
  * Section 4.2, proof of Theorem 4.3, Eq. (24): Sobolev Fisher-energy
    Gronwall estimate for half-Galerkin approximations.

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

private lemma isFiniteMeasure_Ioo_fb (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

private lemma memLp_two_Ioo_of_continuous_fb {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioo a b)) := by
  have := isFiniteMeasure_Ioo_fb a b
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound ((hf.continuousOn.aestronglyMeasurable measurableSet_Icc).mono_set
    Ioo_subset_Icc_self) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hM x (Ioo_subset_Icc_self hx)

private lemma intervalIntegral_eq_setIntegral_Ioo_fb {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma inner_lp_eq_intervalIntegral_fb {a b : ℝ} (hab : a ≤ b)
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ⟪f, g⟫_ℝ = ∫ x in a..b, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x := by
  rw [L2.inner_def, intervalIntegral_eq_setIntegral_Ioo_fb hab]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

private lemma memLp_iteratedGradient_one_fb {a b : ℝ}
    (U : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    MemLp (fun x ↦ Wkp.iteratedGradient 1 U x 1) 2 (volume.restrict (Ioo a b)) :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp_memLp' (Lp.memLp (Wkp.iteratedGradient 1 U))

/-- **Sobolev CFHS + Agmon nonlinear coupling estimate (`W^{2,2}(a, b)`):**
For positive `ψ ∈ W^{2,2}(a, b)` satisfying homogeneous Neumann boundary conditions and any
`v ∈ C²(ℝ)` vanishing at `a` and `b` with `∫_a^b ψ ≤ E₀` and `∫_a^b v² ≤ 2 E₀`,
`μ ∫_a^b (ψ_x² / ψ) v_x ≤ 2 ∫_{(a,b)} ψ [(log ψ)_{xx}]² + C₂ ∫_a^b (v_x)²`,
where `C₂ = (52 μ² √(2 E₀))² ((13/8) E₀ + 1) / 4` depends only on `μ` and `E₀`. -/
theorem sobolev_fisher_diss_rhs_bound {a b : ℝ} (hab : a < b) (μ : ℝ) {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (ψ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hpos : ∀ x : Icc a b, 0 < W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) x)
    (ha : Wkp.derivIntervalRepresentativeL hab ψ ⟨a, left_mem_Icc.mpr hab.le⟩ = 0)
    (hb : Wkp.derivIntervalRepresentativeL hab ψ ⟨b, right_mem_Icc.mpr hab.le⟩ = 0)
    {v : ℝ → ℝ} (hv_cd : ContDiff ℝ 2 v) (hva : v a = 0) (hvb : v b = 0)
    (hθ_mass : ∫ x in Ioo a b,
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) (projIcc a b hab.le x) ≤ E₀)
    (hv_l2 : ∫ x in a..b, v x ^ 2 ≤ 2 * E₀) :
    μ * (∫ x in a..b,
      (Wkp.derivIntervalRepresentativeL hab ψ (projIcc a b hab.le x) ^ 2 /
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) (projIcc a b hab.le x)) *
        deriv v x) ≤
      2 * (∫ x in Ioo a b,
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) (projIcc a b hab.le x) *
          (Wkp.iteratedGradient 1 ψ x 1 /
            W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) (projIcc a b hab.le x) -
            (Wkp.derivIntervalRepresentativeL hab ψ (projIcc a b hab.le x) /
              W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
                (projIcc a b hab.le x)) ^ 2) ^ 2) +
        ((52 * μ ^ 2 * Real.sqrt (2 * E₀)) ^ 2 * ((13 / 8 : ℝ) * E₀ + 1) / 4) *
          (∫ x in a..b, deriv v x ^ 2) := by
  have := isFiniteMeasure_Ioo_fb a b
  let F : ℝ → ℝ :=
    fun x ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ) (projIcc a b hab.le x)
  let G : ℝ → ℝ := fun x ↦ Wkp.derivIntervalRepresentativeL hab ψ (projIcc a b hab.le x)
  let H : ℝ → ℝ := fun x ↦ Wkp.iteratedGradient 1 ψ x 1
  have hF_pos : ∀ x, 0 < F x := fun x ↦ hpos (projIcc a b hab.le x)
  have hF_cont : Continuous F :=
    (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)).continuous.comp continuous_projIcc
  have hG_cont : Continuous G :=
    (Wkp.derivIntervalRepresentativeL hab ψ).continuous.comp continuous_projIcc
  obtain ⟨w_wkp, hw0, hw1, _⟩ := Wkp.exists_two_sqrt_of_wkp hab ψ hpos
  obtain ⟨phi_wkp, hphi0, _, hphi2⟩ := Wkp.exists_two_log_of_wkp hab ψ hpos
  let W_val : ℝ → ℝ :=
    fun x ↦ W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b 2 w_wkp) (projIcc a b hab.le x)
  let w'' : ℝ → ℝ := fun x ↦ Wkp.iteratedGradient 1 w_wkp x 1
  have hW_cont : Continuous W_val :=
    (W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b 2 w_wkp)).continuous.comp
      continuous_projIcc
  have hW_ae : W_val =ᵐ[volume.restrict (Ioo a b)] fun x ↦ G x / (2 * Real.sqrt (F x)) := by
    have hv_eq := W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 w_wkp)
    rw [Wkp.value_derivW1pL w_wkp] at hv_eq
    exact hv_eq.symm.trans hw1
  have hW_ac : AbsolutelyContinuousOnInterval W_val a b :=
    W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 w_wkp)
  have hWsq_ac : AbsolutelyContinuousOnInterval (fun x ↦ W_val x ^ 2) a b := by
    simpa only [Pi.mul_apply, sq] using hW_ac.fun_mul hW_ac
  have hv_ac : AbsolutelyContinuousOnInterval v a b :=
    (hv_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).contDiffOn.absolutelyContinuousOnInterval
  have hWsq_der : ∀ᵐ x, x ∈ Ι a b → HasDerivAt (fun t ↦ W_val t ^ 2) (2 * W_val x * w'' x) x := by
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 w_wkp),
      (ae_restrict_iff' measurableSet_Ioo).mp (Wkp.gradient_derivW1pL_ae w_wkp),
      volume.ae_ne b] with x hdx hgrad hxb hxI
    have hx_ioo : x ∈ Ioo a b := ⟨(uIoc_of_le hab.le ▸ hxI).1,
      lt_of_le_of_ne (uIoc_of_le hab.le ▸ hxI).2 hxb⟩
    have h1 : HasDerivAt W_val (w'' x) x := by
      have h0 := hdx hxI; rw [hgrad hx_ioo] at h0; exact h0
    refine (h1.fun_pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hv_der : ∀ᵐ x, x ∈ Ι a b → HasDerivAt v (deriv v x) x :=
    Eventually.of_forall fun x _ ↦ (hv_cd.differentiable (by norm_num) x).hasDerivAt
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hWsq_ac hv_ac hWsq_der hv_der
  rw [hva, hvb, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hGF_eq_W :
      (∫ x in a..b, (G x ^ 2 / F x) * deriv v x) = 4 * ∫ x in a..b, W_val x ^ 2 * deriv v x := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral_eq_setIntegral_Ioo_fb hab.le,
      intervalIntegral_eq_setIntegral_Ioo_fb hab.le]
    refine integral_congr_ae (hW_ae.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx, div_pow, mul_pow]
    have hF0 : F x ≠ 0 := (hF_pos x).ne'
    have hs2 : Real.sqrt (F x) ^ 2 = F x := Real.sq_sqrt (hF_pos x).le
    rw [hs2]
    field_simp
    norm_num
  have hw''_mem : MemLp w'' 2 (volume.restrict (Ioo a b)) := memLp_iteratedGradient_one_fb w_wkp
  have hi_ibp : Integrable (fun x ↦ |v x * W_val x| * |w'' x|) (volume.restrict (Ioo a b)) :=
    ((memLp_two_Ioo_of_continuous_fb (hv_cd.continuous.mul hW_cont).abs).integrable_mul
      hw''_mem.abs).congr (.of_forall fun _ ↦ rfl)
  have hibp_bound : μ * (∫ x in a..b, (G x ^ 2 / F x) * deriv v x) ≤
      8 * |μ| * ∫ x in Ioo a b, |v x * W_val x| * |w'' x| := by
    have heq_neg : μ * (∫ x in a..b, (G x ^ 2 / F x) * deriv v x) =
        -8 * μ * ∫ x in Ioo a b, v x * W_val x * w'' x := by
      rw [hGF_eq_W, hibp, intervalIntegral_eq_setIntegral_Ioo_fb hab.le]
      have hconst : (∫ x in Ioo a b, 2 * W_val x * w'' x * v x) =
          2 * ∫ x in Ioo a b, v x * W_val x * w'' x := by
        rw [← MeasureTheory.integral_const_mul]
        refine integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
      rw [mul_neg, hconst]; ring
    rw [heq_neg]
    calc -8 * μ * ∫ x in Ioo a b, v x * W_val x * w'' x
        ≤ |-8 * μ * ∫ x in Ioo a b, v x * W_val x * w'' x| := le_abs_self _
      _ = 8 * |μ| * |∫ x in Ioo a b, v x * W_val x * w'' x| := by
          rw [abs_mul, abs_mul, abs_neg, show |(8 : ℝ)| = 8 by norm_num]
      _ ≤ 8 * |μ| * ∫ x in Ioo a b, |v x * W_val x * w'' x| :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
      _ = 8 * |μ| * ∫ x in Ioo a b, |v x * W_val x| * |w'' x| := by
          congr 1; exact integral_congr_ae (.of_forall fun _ ↦ abs_mul _ _)
  have hi_vW2 : Integrable (fun x ↦ 26 * μ ^ 2 * v x ^ 2 * W_val x ^ 2)
      (volume.restrict (Ioo a b)) :=
    (memLp_two_Ioo_of_continuous_fb
      (((continuous_const.mul (hv_cd.continuous.pow 2)).mul (hW_cont.pow 2)))).integrable one_le_two
  have hi_w''2 : Integrable (fun x ↦ (8 / 13 : ℝ) * w'' x ^ 2) (volume.restrict (Ioo a b)) :=
    hw''_mem.integrable_sq.const_mul (8 / 13 : ℝ)
  have hyoung1 : 8 * |μ| * ∫ x in Ioo a b, |v x * W_val x| * |w'' x| ≤
      (∫ x in Ioo a b, 26 * μ ^ 2 * v x ^ 2 * W_val x ^ 2) +
        (8 / 13 : ℝ) * ∫ x in Ioo a b, w'' x ^ 2 := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← integral_add hi_vW2 hi_w''2]
    refine integral_mono_ae (hi_ibp.const_mul (8 * |μ|)) (hi_vW2.add hi_w''2)
      (.of_forall fun x ↦ ?_)
    have hsq_nn : 0 ≤ (Real.sqrt (13 / 8 : ℝ) * (4 * |μ| * |v x * W_val x|) -
        Real.sqrt (8 / 13 : ℝ) * |w'' x|) ^ 2 := sq_nonneg _
    have hprod_rt : Real.sqrt (13 / 8 : ℝ) * Real.sqrt (8 / 13 : ℝ) = 1 := by
      rw [← Real.sqrt_mul (by norm_num), show (13 / 8 : ℝ) * (8 / 13 : ℝ) = 1 by norm_num,
        Real.sqrt_one]
    have hs1 : Real.sqrt (13 / 8 : ℝ) ^ 2 = 13 / 8 := Real.sq_sqrt (by norm_num)
    have hs2 : Real.sqrt (8 / 13 : ℝ) ^ 2 = 8 / 13 := Real.sq_sqrt (by norm_num)
    have hlin : 2 * (4 * |μ| * |v x * W_val x| * |w'' x|) ≤
        (13 / 8 : ℝ) * (4 * |μ| * |v x * W_val x|) ^ 2 + (8 / 13 : ℝ) * |w'' x| ^ 2 := by
      have hexp : (Real.sqrt (13 / 8 : ℝ) * (4 * |μ| * |v x * W_val x|) -
          Real.sqrt (8 / 13 : ℝ) * |w'' x|) ^ 2 =
          Real.sqrt (13 / 8 : ℝ) ^ 2 * (4 * |μ| * |v x * W_val x|) ^ 2 +
            Real.sqrt (8 / 13 : ℝ) ^ 2 * |w'' x| ^ 2 -
            2 * (Real.sqrt (13 / 8 : ℝ) * Real.sqrt (8 / 13 : ℝ)) *
              (4 * |μ| * |v x * W_val x| * |w'' x|) := by ring
      rw [hs1, hs2, hprod_rt, mul_one] at hexp
      linarith
    have hid1 : (13 / 8 : ℝ) * (4 * |μ| * |v x * W_val x|) ^ 2 =
        26 * μ ^ 2 * v x ^ 2 * W_val x ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs, mul_pow]; ring
    rw [sq_abs] at hlin
    linarith [hlin, hid1]
  have hcfhs := Wkp.logHessian_cfhs_ineq_wkp hab ψ hpos ha hb hw0 hphi0
  have hψ_ae : Wkp.value 2 ψ =ᵐ[volume.restrict (Ioo a b)] F := by
    rw [← Wkp.value_lowerOrder_one ψ]
    exact W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.lowerOrder 1 ψ)
  have hdiss_eq : (∫ x in Ioo a b, Wkp.value 2 ψ x * (Wkp.iteratedGradient 1 phi_wkp x 1) ^ 2) =
      ∫ x in Ioo a b, F x * (H x / F x - (G x / F x) ^ 2) ^ 2 :=
    integral_congr_ae ((hψ_ae.and hphi2).mono fun x ⟨h1, h2⟩ ↦ by
      dsimp only at h1 h2 ⊢; rw [h1, h2])
  rw [hdiss_eq] at hcfhs
  have hv_agmon : ∀ x ∈ Ioo a b,
      v x ^ 2 ≤ 2 * Real.sqrt (2 * E₀) * Real.sqrt (∫ y in a..b, deriv v y ^ 2) := by
    intro x hx
    have hag := agmon_linfty_sq_le_of_left_zero hab.le (hv_cd.of_le (by norm_num)) hva
      (Ioo_subset_Icc_self hx)
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hag
    have hv_nn : 0 ≤ ∫ y in a..b, v y ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    have hdv_nn : 0 ≤ ∫ y in a..b, deriv v y ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    calc v x ^ 2
        ≤ 2 * Real.sqrt (∫ y in a..b, v y ^ 2) * Real.sqrt (∫ y in a..b, deriv v y ^ 2) := hag
      _ ≤ 2 * Real.sqrt (2 * E₀) * Real.sqrt (∫ y in a..b, deriv v y ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv_l2) (by norm_num))
            (Real.sqrt_nonneg _)
  let S_v : ℝ := Real.sqrt (∫ y in a..b, deriv v y ^ 2)
  let I_w : ℝ := ∫ x in Ioo a b, W_val x ^ 2
  have hSv_nn : 0 ≤ S_v := Real.sqrt_nonneg _
  have hIw_nn : 0 ≤ I_w := integral_nonneg fun _ ↦ sq_nonneg _
  have hSv_sq : S_v ^ 2 = ∫ y in a..b, deriv v y ^ 2 :=
    Real.sq_sqrt (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _)
  let K : ℝ := 52 * μ ^ 2 * Real.sqrt (2 * E₀)
  have hK_nn : 0 ≤ K := by positivity
  have hterm1_le : (∫ x in Ioo a b, 26 * μ ^ 2 * v x ^ 2 * W_val x ^ 2) ≤ K * S_v * I_w := by
    have hdom_int : Integrable (fun x ↦ K * S_v * W_val x ^ 2) (volume.restrict (Ioo a b)) :=
      (memLp_two_Ioo_of_continuous_fb (hW_cont.pow 2)).integrable one_le_two |>.const_mul _
    calc (∫ x in Ioo a b, 26 * μ ^ 2 * v x ^ 2 * W_val x ^ 2)
        ≤ ∫ x in Ioo a b, K * S_v * W_val x ^ 2 :=
          integral_mono_ae hi_vW2 hdom_int ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
            have hax := hv_agmon x hx
            have hmul : 26 * μ ^ 2 * v x ^ 2 ≤ K * S_v := by
              have h1 := mul_le_mul_of_nonneg_left hax (by positivity : 0 ≤ 26 * μ ^ 2)
              exact h1.trans_eq (by dsimp only [K, S_v]; ring)
            exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _))
      _ = K * S_v * I_w := by rw [MeasureTheory.integral_const_mul]
  have hIw_eq : I_w = ∫ x in Ioo a b, (W1p.gradient (Wkp.lowerOrder 1 w_wkp) : ℝ → ℝ) x ^ 2 := by
    refine integral_congr_ae ?_
    have hv_eq := W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 w_wkp)
    rw [Wkp.value_derivW1pL w_wkp] at hv_eq
    exact hv_eq.symm.mono fun x hx ↦ by dsimp only [W_val] at hx ⊢; rw [hx]
  have hIw_sq : I_w ^ 2 ≤ E₀ * ((13 / 8 : ℝ) *
      ∫ x in Ioo a b, F x * (H x / F x - (G x / F x) ^ 2) ^ 2) := by
    have hsq_le := Wkp.sq_integral_gradient_sqrt_le_wkp hab ψ hpos ha hb hw0
    rw [← hIw_eq] at hsq_le
    have hmass_eq : ∫ x in Ioo a b, Wkp.value 2 ψ x = ∫ x in Ioo a b, F x :=
      integral_congr_ae (hψ_ae.mono fun x hx ↦ hx)
    rw [hmass_eq] at hsq_le
    have hF_nn : 0 ≤ ∫ x in Ioo a b, F x := integral_nonneg fun x ↦ (hF_pos x).le
    have hw''_nn : 0 ≤ ∫ x in Ioo a b, w'' x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    exact hsq_le.trans (mul_le_mul hθ_mass hcfhs hw''_nn hE₀)
  let ε₁ : ℝ := 1 / ((13 / 8 : ℝ) * E₀ + 1)
  have hε₁_pos : 0 < ε₁ := by positivity
  have hKS_young : K * S_v * I_w ≤ (K ^ 2 / (4 * ε₁)) * S_v ^ 2 + ε₁ * I_w ^ 2 := by
    have hsq_nn : 0 ≤ (K * S_v / (2 * Real.sqrt ε₁) - Real.sqrt ε₁ * I_w) ^ 2 := sq_nonneg _
    have hs_pos : 0 < Real.sqrt ε₁ := Real.sqrt_pos.mpr hε₁_pos
    have hs_sq : Real.sqrt ε₁ ^ 2 = ε₁ := Real.sq_sqrt hε₁_pos.le
    have hexp : (K * S_v / (2 * Real.sqrt ε₁) - Real.sqrt ε₁ * I_w) ^ 2 =
        (K ^ 2 / (4 * ε₁)) * S_v ^ 2 + ε₁ * I_w ^ 2 - K * S_v * I_w := by
      have hrt : Real.sqrt ε₁ ≠ 0 := hs_pos.ne'
      field_simp
      rw [hs_sq]; ring
    linarith
  have hIw_diss : ε₁ * I_w ^ 2 ≤ ∫ x in Ioo a b, F x * (H x / F x - (G x / F x) ^ 2) ^ 2 := by
    have hdiss_nn : 0 ≤ ∫ x in Ioo a b, F x * (H x / F x - (G x / F x) ^ 2) ^ 2 :=
      integral_nonneg fun x ↦ mul_nonneg (hF_pos x).le (sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left hIw_sq hε₁_pos.le
    have hcoeff : ε₁ * (E₀ * (13 / 8 : ℝ)) ≤ 1 := by
      dsimp only [ε₁]
      rw [one_div, inv_mul_le_one₀ (by positivity)]
      linarith
    calc ε₁ * I_w ^ 2
        ≤ ε₁ * (E₀ * ((13 / 8 : ℝ) *
            ∫ x in Ioo a b, F x * (H x / F x - (G x / F x) ^ 2) ^ 2)) := h1
      _ = (ε₁ * (E₀ * (13 / 8 : ℝ))) *
            ∫ x in Ioo a b, F x * (H x / F x - (G x / F x) ^ 2) ^ 2 := by ring
      _ ≤ 1 * ∫ x in Ioo a b, F x * (H x / F x - (G x / F x) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff hdiss_nn
      _ = _ := one_mul _
  have hcfhs_scale : (8 / 13 : ℝ) * ∫ x in Ioo a b, w'' x ^ 2 ≤
      ∫ x in Ioo a b, F x * (H x / F x - (G x / F x) ^ 2) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hcfhs (by norm_num : (0 : ℝ) ≤ 8 / 13)
    linarith
  have hC₂_eq : K ^ 2 / (4 * ε₁) =
      (52 * μ ^ 2 * Real.sqrt (2 * E₀)) ^ 2 * ((13 / 8 : ℝ) * E₀ + 1) / 4 := by
    dsimp only [K, ε₁]
    have hden : (13 / 8 : ℝ) * E₀ + 1 ≠ 0 := by positivity
    field_simp
  have hcomb : μ * (∫ x in a..b, (G x ^ 2 / F x) * deriv v x) ≤
      2 * (∫ x in Ioo a b, F x * (H x / F x - (G x / F x) ^ 2) ^ 2) +
        ((52 * μ ^ 2 * Real.sqrt (2 * E₀)) ^ 2 * ((13 / 8 : ℝ) * E₀ + 1) / 4) *
          (∫ x in a..b, deriv v x ^ 2) := by
    rw [← hSv_sq, ← hC₂_eq]
    linarith [hibp_bound, hyoung1, hterm1_le, hKS_young, hIw_diss, hcfhs_scale]
  exact hcomb

/-- **`(T, n)`-independent uniform exponential Fisher-energy bound for half-Galerkin
approximations:**
For fixed regular positive initial data `(u₀, v₀, θ₀)`, there exist constants `C₁, C₂ ≥ 0`
independent of `T > 0`, the Galerkin order `n`, and the trajectory `(c, θ_n, θ_nt)` such that
every `IsApproxSolution1D` on `[0, T]` satisfies:
`fisherFun hab (θ_n t) + ‖u_{n,tx}(t)‖_{L²}² + ‖u_{n,xx}(t)‖_{L²}² ≤ C₁ exp (C₂ t)`. -/
theorem approx_fisher_uniform_bound_global {a b μ : ℝ} (hab : a < b)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hdata : IsInitialDataRegular1D a b hab u₀ θ₀) :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0,
      ∀ {T : ℝ}, 0 < T →
        ∀ {n : ℕ} {c : ℝ → Fin n → ℝ}
          {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
          {θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))},
          IsApproxSolution1D a b T μ hab n u₀ v₀ θ₀ c θ_n θ_nt →
          ∀ t ∈ Icc 0 T,
            fisherFun hab (θ_n t) +
              ‖W1p.gradient
                (intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun s ↦ c s k) t) :
                  W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 +
              ‖Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c t))‖ ^ 2 ≤
            C₁ * Real.exp (C₂ * t) := by
  have := isFiniteMeasure_Ioo_fb a b
  rcases hdata with ⟨hu₀, θ_tilde, hθ_tilde_pos, hθ_tilde_le⟩
  let E₀_total : ℝ :=
    (1 / 2 : ℝ) * ‖v₀‖ ^ 2 + (1 / 2 : ℝ) * ‖Wkp.firstOrder 1 u₀‖ ^ 2 +
      ∫ x in a..b, (W1p.value θ₀ : ℝ → ℝ) x
  have hθ₀_nn : 0 ≤ ∫ x in a..b, (W1p.value θ₀ : ℝ → ℝ) x := by
    rw [intervalIntegral_eq_setIntegral_Ioo_fb hab.le]
    refine integral_nonneg_of_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab θ₀] with x hx
    rw [hx]
    exact (hθ_tilde_pos.trans_le (hθ_tilde_le (projIcc a b hab.le x))).le
  have hE₀_nn : 0 ≤ E₀_total := by positivity
  let C₁ : ℝ :=
    (1 / θ_tilde) * ‖W1p.gradient θ₀‖ ^ 2 + ‖v₀‖ ^ 2 + ‖Wkp.iteratedGradient 1 u₀‖ ^ 2
  let C₂ : ℝ := (52 * μ ^ 2 * Real.sqrt (2 * E₀_total)) ^ 2 * ((13 / 8 : ℝ) * E₀_total + 1) / 4
  refine ⟨C₁, by positivity, C₂, by positivity, ?_⟩
  intro T hT n c θ_n θ_nt happrox
  have := isFiniteMeasure_Ioo_fb 0 T
  obtain ⟨θ_hat, hθ_hat_pos, hpos⟩ :=
    approx_positivity_of_isApproxSolution1D hab hT ⟨hu₀, θ_tilde, hθ_tilde_pos, hθ_tilde_le⟩ happrox
  obtain ⟨f, hf_cont, hf_mem, hheat, hf_ae⟩ :=
    isIntervalNeumannHeatSol_of_isApproxSolution1D hab happrox
  obtain ⟨U, hU_spec⟩ := intervalNeumannHeat_ae_wkpTwo hab hheat
  have hU_lo : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Wkp.lowerOrder 1 (U t) = θ_n t :=
    hU_spec.mono fun _ h ↦ h.1
  have hU_ha : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Wkp.derivIntervalRepresentativeL hab (U t) ⟨a, left_mem_Icc.2 hab.le⟩ = 0 :=
    hU_spec.mono fun _ h ↦ h.2.2.1
  have hU_hb : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Wkp.derivIntervalRepresentativeL hab (U t) ⟨b, right_mem_Icc.2 hab.le⟩ = 0 :=
    hU_spec.mono fun _ h ↦ h.2.2.2.1
  classical
  let E : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun t ↦
    if ht : t ∈ Icc 0 T ∧ Wkp.lowerOrder 1 (U t) = θ_n t then
      fisherEL hab hθ_hat_pos (U t) (ht.2.symm ▸ hpos t ht.1)
    else 0
  have hE_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∃ hpos_U : ∀ x : Icc a b,
        θ_hat ≤ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (U t)) x,
        E t = fisherEL hab hθ_hat_pos (U t) hpos_U := by
    filter_upwards [hU_lo, ae_restrict_mem measurableSet_Ioo] with t hlo ht_oo
    have ht_icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht_oo
    refine ⟨hlo.symm ▸ hpos t ht_icc, ?_⟩
    dsimp only [E]
    split_ifs with h
    · rfl
    · exact False.elim (h ⟨ht_icc, hlo⟩)
  have hU_spec_nat : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Wkp.lowerOrder 1 (U t) = θ_n t ∧
      (fun x ↦ Wkp.iteratedGradient 1 (U t) x 1) =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ -(f t - (1 : ℕ) • θ_nt t) x) ∧
      Wkp.derivIntervalRepresentativeL hab (U t) ⟨a, left_mem_Icc.2 hab.le⟩ = 0 ∧
      Wkp.derivIntervalRepresentativeL hab (U t) ⟨b, right_mem_Icc.2 hab.le⟩ = 0 ∧
      ‖Wkp.iteratedGradient 1 (U t)‖ = ‖f t - (1 : ℕ) • θ_nt t‖ := by
    filter_upwards [hU_spec] with t h
    refine ⟨h.1, h.2.1.mono fun x hx ↦ ?_, h.2.2.1, h.2.2.2.1, ?_⟩
    · simp only [one_smul] at hx ⊢; exact hx
    · simpa only [one_smul] using h.2.2.2.2
  have hE_mem : MemLp E 2 (volume.restrict (Ioo 0 T)) :=
    fisherEL_approx_memLp hab hθ_hat_pos hf_cont hheat hpos U hU_spec_nat E hE_ae
  let Q : ℝ → ℝ := fun t ↦
    ‖W1p.gradient
      (intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun s ↦ c s k) t) :
        W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 +
      ‖Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c t))‖ ^ 2
  let F : ℝ → ℝ := fun t ↦ fisherFun hab (θ_n t) + Q t
  have hQ_eq_sum : ∀ t, Q t = ∑ k : Fin n,
      (intervalSineEigenvalue a b k.1 * deriv (fun s ↦ c s k) t ^ 2 +
        intervalSineEigenvalue a b k.1 ^ 2 * c t k ^ 2) := fun t ↦ by
    dsimp only [Q]
    rw [norm_gradient_intervalSineGalerkinW1p0_sq,
      norm_iteratedGradient_intervalSineGalerkinWkpTwo_sq, ← Finset.sum_add_distrib]
  have hQ_cont : ContinuousOn Q (Icc 0 T) := by
    rw [show Q = fun t ↦ ∑ k : Fin n,
        (intervalSineEigenvalue a b k.1 * deriv (fun s ↦ c s k) t ^ 2 +
          intervalSineEigenvalue a b k.1 ^ 2 * c t k ^ 2) from funext hQ_eq_sum]
    refine continuousOn_finsetSum Finset.univ fun k _ ↦ ?_
    exact (continuousOn_const.mul
        ((coeff_contDiff_deriv happrox.1 k).continuous.pow 2).continuousOn).add
      (continuousOn_const.mul ((contDiff_pi.mp happrox.1 k).continuous.pow 2).continuousOn)
  have hF_cont : ContinuousOn F (Icc 0 T) :=
    (continuousOn_fisherFun hab hθ_hat_pos hheat.1 hpos).add hQ_cont
  have hF0_le : F 0 ≤ C₁ := by
    have hθ0 : fisherFun hab (θ_n 0) ≤ (1 / θ_tilde) * ‖W1p.gradient θ₀‖ ^ 2 := by
      rw [happrox.2.2.2.2.1]
      exact fisherFun_init_le hab hθ_tilde_pos hθ_tilde_le
    have hv0 : ‖W1p.gradient
        (intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun s ↦ c s k) 0) :
          W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 ≤ ‖v₀‖ ^ 2 := by
      rw [norm_gradient_intervalSineGalerkinW1p0_sq]
      have hc0_v : ∀ k : Fin n, deriv (fun s ↦ c s k) 0 =
          intervalSineProjCoeff hab (W1p0.valueL v₀) k.1 := fun k ↦ by
        rw [(happrox.2.1 k).2, W1p0.valueL_apply]
      simp_rw [hc0_v]
      exact (sum_intervalSineEigenvalue_mul_projCoeff_sq_le hab v₀ n).trans
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (W1p.norm_gradient_le v₀.1))
    have hu0 : ‖Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c 0))‖ ^ 2 ≤
        ‖Wkp.iteratedGradient 1 u₀‖ ^ 2 := by
      rw [norm_iteratedGradient_intervalSineGalerkinWkpTwo_sq]
      simp_rw [(happrox.2.1 _).1]
      exact sum_intervalSineEigenvalue_sq_mul_projCoeff_sq_le hab u₀ (Wkp.firstOrder_one u₀ ▸ hu₀) n
    dsimp only [F, Q, C₁]
    linarith
  let rhs_Q : ℝ → ℝ := fun s ↦ 2 * μ * ∑ k : Fin n,
    intervalSineEigenvalue a b k.1 * deriv (fun r ↦ c r k) s *
      ⟪W1p.gradient (θ_n s), intervalSineHilbertBasis hab k.1⟫_ℝ
  have hrhsQ_cont : ContinuousOn rhs_Q (Icc 0 T) := by
    have hg_cont : ContinuousOn (fun s ↦ W1p.gradient (θ_n s)) (Icc 0 T) :=
      ((W1p.gradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
        (p := 2)).continuous.comp_continuousOn hheat.1).congr fun _ _ ↦ (W1p.gradientL_apply _).symm
    refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun k _ ↦ ?_)
    exact (continuousOn_const.mul
      (coeff_contDiff_deriv happrox.1 k).continuous.continuousOn).mul
      ((innerSL ℝ (intervalSineHilbertBasis hab k.1)).continuous.comp_continuousOn hg_cont
        |>.congr fun s _ ↦ real_inner_comm _ _)
  have hQ_integrand_ae : (fun s ↦ 2 * μ * ∫ x in a..b, Wkp.iteratedGradient 1 (U s) x 1 *
      deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x) =ᵐ[
      volume.restrict (Ioo 0 T)] rhs_Q := by
    filter_upwards [hU_spec] with s ⟨hlo, _, hha, hhb, _⟩
    let G_s : ℝ → ℝ :=
      fun x ↦ W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b 2 (U s)) (projIcc a b hab.le x)
    let V' : ℝ → ℝ := deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s))
    have hG_ac : AbsolutelyContinuousOnInterval G_s a b :=
      W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 (U s))
    have hV'_cd : ContDiff ℝ 1 V' :=
      ((contDiff_intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)).of_le
        (by norm_num : (2 : ℕ∞ω) ≤ ⊤)).deriv'
    have hG_der : ∀ᵐ x, x ∈ Ι a b → HasDerivAt G_s (Wkp.iteratedGradient 1 (U s) x 1) x := by
      filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 (U s)),
        (ae_restrict_iff' measurableSet_Ioo).mp (Wkp.gradient_derivW1pL_ae (U s)),
        volume.ae_ne b] with x hdx hgrad hxb hxI
      have hx_ioo : x ∈ Ioo a b := ⟨(uIoc_of_le hab.le ▸ hxI).1,
        lt_of_le_of_ne (uIoc_of_le hab.le ▸ hxI).2 hxb⟩
      have h1 := hdx hxI; rw [hgrad hx_ioo] at h1; exact h1
    have hV'_der : ∀ᵐ x, x ∈ Ι a b → HasDerivAt V' (deriv V' x) x :=
      Eventually.of_forall fun x _ ↦ (hV'_cd.differentiable one_ne_zero x).hasDerivAt
    have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      hG_ac (hV'_cd.contDiffOn.absolutelyContinuousOnInterval) hG_der hV'_der
    have hGa : G_s a = 0 := by
      dsimp only [G_s]; rw [projIcc_left hab.le, ← Wkp.derivIntervalRepresentativeL_def]; exact hha
    have hGb : G_s b = 0 := by
      dsimp only [G_s]; rw [projIcc_right hab.le, ← Wkp.derivIntervalRepresentativeL_def]; exact hhb
    rw [hGa, hGb, zero_mul, zero_mul, sub_self] at hibp
    have hmid : (∫ x in a..b, Wkp.iteratedGradient 1 (U s) x 1 * V' x) =
        -∫ x in a..b, G_s x * deriv V' x := by
      have hswap : ∫ x in a..b, Wkp.iteratedGradient 1 (U s) x 1 * V' x =
          ∫ x in a..b, V' x * Wkp.iteratedGradient 1 (U s) x 1 :=
        intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
      linarith [hibp, hswap]
    have hgrad_eq : (∫ x in a..b, G_s x * deriv V' x) =
        ∫ x in a..b, (W1p.gradient (θ_n s) : ℝ → ℝ) x * deriv V' x := by
      rw [intervalIntegral_eq_setIntegral_Ioo_fb hab.le,
        intervalIntegral_eq_setIntegral_Ioo_fb hab.le]
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab
          (Wkp.derivW1pL a b 2 (U s))] with x hx
      have hgeq := congrArg W1p.gradient hlo
      dsimp only [G_s]; rw [← hx, Wkp.value_derivW1pL, hgeq]
    have hint_k : ∀ k : Fin n, Integrable
        (fun x ↦ (intervalSineEigenvalue a b k.1 * deriv (fun r ↦ c r k) s) *
          ((W1p.gradient (θ_n s) : ℝ → ℝ) x * intervalSineMode a b k.1 x))
        (volume.restrict (Ioo a b)) := fun k ↦
      ((Lp.memLp (W1p.gradient (θ_n s))).integrable_mul
        (memLp_two_Ioo_of_continuous_fb (contDiff_intervalSineMode a b k.1).continuous)).const_mul _
    have hsum_eq : (-∫ x in a..b, (W1p.gradient (θ_n s) : ℝ → ℝ) x * deriv V' x) =
        ∑ k : Fin n, intervalSineEigenvalue a b k.1 * deriv (fun r ↦ c r k) s *
          ⟪W1p.gradient (θ_n s), intervalSineHilbertBasis hab k.1⟫_ℝ := by
      have hlhs_sum : (∫ x in a..b, (W1p.gradient (θ_n s) : ℝ → ℝ) x * deriv V' x) =
          -∑ k : Fin n, (intervalSineEigenvalue a b k.1 * deriv (fun r ↦ c r k) s) *
            ∫ x in Ioo a b, (W1p.gradient (θ_n s) : ℝ → ℝ) x * intervalSineMode a b k.1 x := by
        rw [intervalIntegral_eq_setIntegral_Ioo_fb hab.le]
        simp_rw [← MeasureTheory.integral_const_mul]
        rw [← MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hint_k k,
          ← MeasureTheory.integral_neg]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only [V']
        rw [deriv_deriv_intervalSineGalerkinFun, mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hlhs_sum, neg_neg]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [inner_lp_eq_intervalIntegral_fb hab.le, intervalIntegral_eq_setIntegral_Ioo_fb hab.le]
      exact integral_congr_ae ((coeFn_intervalSineHilbertBasis hab k.1).mono fun x hx ↦ by
        dsimp only; rw [hx])
    dsimp only [rhs_Q]
    rw [hmid, hgrad_eq, hsum_eq]
  have hcomb_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      ⟪E s, θ_nt s⟫_ℝ + 2 * μ * ∫ x in a..b, Wkp.iteratedGradient 1 (U s) x 1 *
        deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x ≤ C₂ * F s := by
    filter_upwards [hE_ae, hU_spec, ae_restrict_mem measurableSet_Ioo] with
      s ⟨hpos_U, hEs⟩ ⟨hlo, hUd2, hha, hhb, _⟩ hs_oo
    have hs_icc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs_oo
    let d_s : Fin n → ℝ := fun k ↦ deriv (fun r ↦ c r k) s
    let v_s : ℝ → ℝ := intervalSineGalerkinFun a b d_s
    have hθt_s : (θ_nt s : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ Wkp.iteratedGradient 1 (U s) x 1 +
          μ * deriv v_s x *
            W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x) := by
      filter_upwards [hUd2, hf_ae s, W1p.value_ae_eq_intervalRepresentativeL hab (θ_n s),
        Lp.coeFn_sub (f s) (θ_nt s)] with x hx1 hx2 hx3 hx4
      simp only [one_smul] at hx1
      rw [hx4, Pi.sub_apply] at hx1
      have hx1' : (θ_nt s : ℝ → ℝ) x = Wkp.iteratedGradient 1 (U s) x 1 + (f s : ℝ → ℝ) x := by
        linarith
      rw [hx1', hx2, hx3]
    have hv_cont : Continuous (deriv v_s) :=
      ((contDiff_intervalSineGalerkinFun a b d_s).of_le
        (by norm_num : (2 : ℕ∞ω) ≤ ⊤)).continuous_deriv (by simp)
    have hinner := inner_fisherEL_heat_rhs hab hθ_hat_pos (U s) hlo (hpos s hs_icc) hha hhb
      hv_cont (θ_nt s) hθt_s
    have henergy_s := (approx_total_energy_conservation hab hu₀ happrox hs_icc).2
    have hgal_nn : 0 ≤ (1 / 2 : ℝ) * ‖W1p0.valueL (intervalSineGalerkinW1p0 hab d_s)‖ ^ 2 := by
      positivity
    have hgal_g_nn : 0 ≤ (1 / 2 : ℝ) * ‖W1p.gradient
        (intervalSineGalerkinW1p0 hab (c s) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 := by
      positivity
    have hθ_int_nn : 0 ≤ ∫ x in a..b, (W1p.value (θ_n s) : ℝ → ℝ) x := by
      rw [intervalIntegral_eq_setIntegral_Ioo_fb hab.le]
      refine integral_nonneg_of_ae ?_
      filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab (θ_n s)] with x hx
      rw [hx]
      exact (hθ_hat_pos.trans_le (hpos s hs_icc (projIcc a b hab.le x))).le
    have hθ_mass_s : ∫ x in Ioo a b,
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (U s)) (projIcc a b hab.le x) ≤
        E₀_total := by
      have hrep_eq : W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (U s)) =
          W1p.intervalRepresentativeL hab (θ_n s) :=
        congrArg (W1p.intervalRepresentativeL hab) hlo
      have hint_eq : (∫ x in Ioo a b, W1p.intervalRepresentativeL hab (θ_n s)
          (projIcc a b hab.le x)) = ∫ x in a..b, (W1p.value (θ_n s) : ℝ → ℝ) x := by
        rw [intervalIntegral_eq_setIntegral_Ioo_fb hab.le]
        exact integral_congr_ae
          ((W1p.value_ae_eq_intervalRepresentativeL hab (θ_n s)).mono fun x hx ↦ hx.symm)
      simp_rw [hrep_eq, hint_eq]
      dsimp only [E₀_total]; linarith
    have hv_l2_s : ∫ x in a..b, v_s x ^ 2 ≤ 2 * E₀_total := by
      have heq : ∫ x in a..b, v_s x ^ 2 =
          ‖W1p0.valueL (intervalSineGalerkinW1p0 hab d_s)‖ ^ 2 := by
        dsimp only [v_s]
        rw [intervalIntegral_intervalSineGalerkinFun_sq hab,
          norm_value_intervalSineGalerkinW1p0_sq hab]
      rw [heq]; dsimp only [E₀_total]; linarith
    have hpos_U' : ∀ x : Icc a b,
        0 < W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (U s)) x := fun x ↦
      hθ_hat_pos.trans_le ((congrArg (W1p.intervalRepresentativeL hab) hlo ▸ hpos s hs_icc) x)
    have hdiss_bd := sobolev_fisher_diss_rhs_bound hab μ hE₀_nn (U s) hpos_U' hha hhb
      ((contDiff_intervalSineGalerkinFun a b d_s).of_le (by norm_num))
      (intervalSineGalerkinFun_left a b d_s) (intervalSineGalerkinFun_right a b d_s)
      hθ_mass_s hv_l2_s
    have hrep_lo : W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (U s)) =
        W1p.intervalRepresentativeL hab (θ_n s) :=
      congrArg (W1p.intervalRepresentativeL hab) hlo
    have hv_grad_eq : ∫ x in a..b, deriv v_s x ^ 2 =
        ‖W1p.gradient
          (intervalSineGalerkinW1p0 hab d_s : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 := by
      dsimp only [v_s]
      rw [intervalIntegral_deriv_intervalSineGalerkinFun_sq hab,
        norm_gradient_intervalSineGalerkinW1p0_sq hab]
    have hfisher_nn : 0 ≤ fisherFun hab (θ_n s) := by
      rw [fisherFun_def]
      refine integral_nonneg fun x ↦ div_nonneg (sq_nonneg _)
        (hθ_hat_pos.trans_le (hpos s hs_icc (projIcc a b hab.le x))).le
    have hQ2_nn : 0 ≤ ‖Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c s))‖ ^ 2 :=
      sq_nonneg _
    have hC₂_nn : 0 ≤ C₂ := by positivity
    have hE_eq : E s = fisherEL hab hθ_hat_pos (U s) (hlo ▸ hpos s hs_icc) := hEs
    rw [hE_eq, hinner]
    have hcancel :
        (-2 * ∫ x in Ioo a b,
          W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x) *
            (Wkp.iteratedGradient 1 (U s) x 1 /
              W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x) -
              (Wkp.derivIntervalRepresentativeL hab (U s) (projIcc a b hab.le x) /
                W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x)) ^ 2) ^ 2) -
          2 * μ * (∫ x in a..b, Wkp.iteratedGradient 1 (U s) x 1 * deriv v_s x) +
          μ * (∫ x in a..b,
            (Wkp.derivIntervalRepresentativeL hab (U s) (projIcc a b hab.le x) ^ 2 /
              W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x)) * deriv v_s x) +
          2 * μ * (∫ x in a..b, Wkp.iteratedGradient 1 (U s) x 1 * deriv v_s x) =
        -2 * (∫ x in Ioo a b,
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (U s)) (projIcc a b hab.le x) *
            (Wkp.iteratedGradient 1 (U s) x 1 /
              W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (U s)) (projIcc a b hab.le x) -
              (Wkp.derivIntervalRepresentativeL hab (U s) (projIcc a b hab.le x) /
                W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (U s))
                  (projIcc a b hab.le x)) ^ 2) ^ 2) +
          μ * (∫ x in a..b,
            (Wkp.derivIntervalRepresentativeL hab (U s) (projIcc a b hab.le x) ^ 2 /
              W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (U s)) (projIcc a b hab.le x)) *
              deriv v_s x) := by
      simp_rw [hrep_lo]; ring
    rw [hcancel]
    have hC₂_bound : C₂ * (∫ x in a..b, deriv v_s x ^ 2) ≤ C₂ * F s := by
      rw [hv_grad_eq]
      exact mul_le_mul_of_nonneg_left (by dsimp only [F, Q, d_s]; linarith) hC₂_nn
    have hdiss_bd' : μ * (∫ x in a..b,
        (Wkp.derivIntervalRepresentativeL hab (U s) (projIcc a b hab.le x) ^ 2 /
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (U s)) (projIcc a b hab.le x)) *
          deriv v_s x) ≤
        2 * (∫ x in Ioo a b,
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (U s)) (projIcc a b hab.le x) *
            (Wkp.iteratedGradient 1 (U s) x 1 /
              W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (U s)) (projIcc a b hab.le x) -
              (Wkp.derivIntervalRepresentativeL hab (U s) (projIcc a b hab.le x) /
                W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (U s))
                  (projIcc a b hab.le x)) ^ 2) ^ 2) +
          C₂ * (∫ x in a..b, deriv v_s x ^ 2) := hdiss_bd
    linarith [hdiss_bd', hC₂_bound]
  have hF_int_ineq : ∀ t ∈ Icc 0 T, F t - F 0 ≤ C₂ * ∫ s in (0 : ℝ)..t, F s := by
    intro t ht
    have h0_icc : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
    have hf1 := fisherFun_integral_ineq hab hθ_hat_pos hheat hpos U hU_lo hU_ha hU_hb
      hE_mem hE_ae h0_icc ht ht.1
    have hf2 := approx_u_h2_energy_identity hab happrox hU_lo hU_ha hU_hb h0_icc ht ht.1
    have hQ_int : IntegrableOn (fun s ↦ 2 * μ * ∫ x in a..b, Wkp.iteratedGradient 1 (U s) x 1 *
        deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x)
        (Ioo 0 t) volume := by
      have hi_T := (hrhsQ_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun_ae
        hQ_integrand_ae.symm
      exact hi_T.mono_set (Ioo_subset_Ioo_right ht.2)
    have hE_int : IntegrableOn (fun s ↦ ⟪E s, θ_nt s⟫_ℝ) (Ioo 0 t) volume := by
      have hE_sub := hE_mem.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
      have hθ_sub := hheat.2.2.1.mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
      exact (hE_sub.norm.integrable_mul hθ_sub.norm).mono'
        (hE_sub.aestronglyMeasurable.inner hθ_sub.aestronglyMeasurable)
        (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
    have hF_int_t : IntegrableOn (fun s ↦ C₂ * F s) (Ioo 0 t) volume :=
      ((hF_cont.const_mul C₂).integrableOn_Icc.mono_set Ioo_subset_Icc_self).mono_set
        (Ioo_subset_Ioo_right ht.2)
    have hsub_ae := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hcomb_ae
    have hint_mono := integral_mono_ae (hE_int.add hQ_int) hF_int_t hsub_ae
    have hadd_eq : ∫ s in Ioo 0 t, (⟪E s, θ_nt s⟫_ℝ +
        2 * μ * ∫ x in a..b, Wkp.iteratedGradient 1 (U s) x 1 *
          deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x) =
        (∫ s in Ioo 0 t, ⟪E s, θ_nt s⟫_ℝ) +
        ∫ s in Ioo 0 t, 2 * μ * ∫ x in a..b, Wkp.iteratedGradient 1 (U s) x 1 *
          deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x :=
      integral_add hE_int hQ_int
    have hint_le : (∫ s in Ioo 0 t, ⟪E s, θ_nt s⟫_ℝ) +
        ∫ s in Ioo 0 t, 2 * μ * ∫ x in a..b, Wkp.iteratedGradient 1 (U s) x 1 *
          deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x ≤
        C₂ * ∫ s in (0 : ℝ)..t, F s := by
      have h1 : (∫ s in Ioo 0 t, C₂ * F s) = C₂ * ∫ s in (0 : ℝ)..t, F s := by
        rw [MeasureTheory.integral_const_mul, ← intervalIntegral_eq_setIntegral_Ioo_fb ht.1]
      exact h1 ▸ hadd_eq ▸ hint_mono
    have hf2' : Q t - Q 0 = 2 * μ * ∫ s in Ioo 0 t,
        ∫ x in a..b, Wkp.iteratedGradient 1 (U s) x 1 *
          deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x := hf2
    rw [MeasureTheory.integral_const_mul] at hint_le
    have hsum_F : F t - F 0 = (fisherFun hab (θ_n t) - fisherFun hab (θ_n 0)) + (Q t - Q 0) := by
      dsimp only [F]; ring
    linarith
  let g : ℝ → ℝ := fun t ↦ F 0 + C₂ * ∫ s in (0 : ℝ)..t, F s
  have hg_cont : ContinuousOn g (Icc 0 T) := by
    have hprim := TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      (μ := volume) (a := 0) (b := T)
      ((hF_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self) ⟨le_rfl, hT.le⟩
    exact continuousOn_const.add (continuousOn_const.mul hprim)
  have hFg : ∀ t ∈ Icc 0 T, F t ≤ g t := fun t ht ↦ by
    dsimp only [g]; linarith [hF_int_ineq t ht]
  have hg_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt g (C₂ * F t) (Ioi t) t := by
    intro t ht
    have ht_icc : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    have : Fact (t ∈ Icc 0 T) := ⟨ht_icc⟩
    have hF_int_0t : IntervalIntegrable F volume 0 t :=
      (hF_cont.mono (Icc_subset_Icc_right ht_icc.2)).intervalIntegrable_of_Icc ht_icc.1
    have hF_smaf : StronglyMeasurableAtFilter F (𝓝[Icc 0 T] t) volume :=
      AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        (hF_cont.aestronglyMeasurable measurableSet_Icc) self_mem_nhdsWithin
    have hprim_icc : HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, F s) (F t) (Icc 0 T) t :=
      intervalIntegral.integral_hasDerivWithinAt_right hF_int_0t hF_smaf (hF_cont t ht_icc)
    have hprim_gt : HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, F s) (F t) (Ioi t) t :=
      (hprim_icc.mono fun s (hs : s ∈ Ioo t T) ↦
        ⟨ht.1.trans hs.1.le, hs.2.le⟩).mono_of_mem_nhdsWithin
          (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds ht.2)))
    simpa only [zero_add] using
      (hasDerivWithinAt_const t (Ioi t) (F 0)).fun_add (hprim_gt.const_mul C₂)
  have hg0 : g 0 ≤ C₁ := by
    dsimp only [g]
    rwa [intervalIntegral.integral_same, mul_zero, add_zero]
  have hgron : ∀ t ∈ Icc 0 T, g t ≤ gronwallBound C₁ C₂ 0 (t - 0) :=
    le_gronwallBound_of_liminf_deriv_right_le (f' := fun t ↦ C₂ * F t) hg_cont
      (fun t ht ↦ by
        have htend : Tendsto (slope g t) (𝓝[>] t) (𝓝 (C₂ * F t)) :=
          (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp (hg_deriv t ht)
        intro r hr_lt
        exact ((htend.eventually (gt_mem_nhds hr_lt)).mono fun z hz ↦ by
          simpa only [slope_def_module, smul_eq_mul] using hz).frequently)
      hg0
      (fun t ht ↦ by
        rw [add_zero]
        exact mul_le_mul_of_nonneg_left (hFg t (Ico_subset_Icc_self ht)) (by positivity))
  intro t ht
  have hgt := hgron t ht
  rw [gronwallBound_ε0, sub_zero] at hgt
  rw [add_assoc]
  exact (hFg t ht).trans hgt

/-- **`n`-independent uniform exponential Fisher-energy bound for half-Galerkin approximations:**
For fixed regular positive initial data `(u₀, v₀, θ₀)`, there exist constants `C₁, C₂ ≥ 0`
independent of the Galerkin order `n` and the trajectory `(c, θ_n, θ_nt)` such that every
`IsApproxSolution1D` satisfies on `[0, T]`:
`fisherFun hab (θ_n t) + ‖u_{n,tx}(t)‖_{L²}² + ‖u_{n,xx}(t)‖_{L²}² ≤ C₁ exp (C₂ t)`. -/
theorem approx_fisher_uniform_bound {a b T μ : ℝ} (hab : a < b) (hT : 0 < T)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hdata : IsInitialDataRegular1D a b hab u₀ θ₀) :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0,
      ∀ {n : ℕ} {c : ℝ → Fin n → ℝ}
        {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
        {θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))},
        IsApproxSolution1D a b T μ hab n u₀ v₀ θ₀ c θ_n θ_nt →
        ∀ t ∈ Icc 0 T,
          fisherFun hab (θ_n t) +
            ‖W1p.gradient
              (intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun s ↦ c s k) t) :
                W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 +
            ‖Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c t))‖ ^ 2 ≤
          C₁ * Real.exp (C₂ * t) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hbd⟩ :=
    approx_fisher_uniform_bound_global (v₀ := v₀) (μ := μ) hab hdata
  exact ⟨C₁, hC₁, C₂, hC₂, hbd hT⟩

end Papers.arxiv_2303_12522
