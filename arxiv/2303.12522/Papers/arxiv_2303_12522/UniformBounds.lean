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

public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import Papers.arxiv_2303_12522.ApproxEnergy
public import Papers.arxiv_2303_12522.ApproxFisherBounds
public import Papers.arxiv_2303_12522.ApproxPositivity

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Uniform `n`-Independent Estimates for Half-Galerkin Approximations (`arXiv:2303.12522`)

This module formalizes Theorem 4.3 of Bies and Cieślak (`arXiv:2303.12522`),
deriving `n`-independent uniform bounds along any `IsApproxSolution1D`:
* `u_n ∈ W^{1,∞}(0, T; H¹₀(a, b)) ∩ L^∞(0, T; H²(a, b))` (Eq. (18)),
* `u_{n,tt} ∈ L^∞(0, T; L²(a, b))` (Eq. (19)),
* `θ_n ∈ L^∞(0, T; H¹(a, b)) ∩ L^∞((0, T) × (a, b))` (Eq. (20)),
* `θ_{n,t} ∈ L²(0, T; L²(a, b))` (Eq. (21)).

## Main declarations

* `Papers.«arxiv-2303.12522».approx_theta_sqrt_rep_bound`: `H¹` bound on `√θ` and `L^∞` bound on
  `θ` in terms of `∫_a^b θ dx` and `fisherFun hab θ`.
* `Papers.«arxiv-2303.12522».ibp_sineMode_w1p`: interval integration by parts against the
  Dirichlet sine basis gradient `deriv (intervalSineMode a b k)`.
* `Papers.«arxiv-2303.12522».uniform_bounds_approx_1d`: Theorem 4.3.

## Source correspondence

* `main.tex`:
  * Section 4.2, Theorem 4.3, Eqs. (18)–(21)
    and initial bound on `‖θ₀^{1/2}‖_{H¹(a, b)}`.

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

/-! ### Section 1: Square-Root `H¹` Embedding and Sine-Mode Integration by Parts -/

private lemma isFiniteMeasure_Ioo_un (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

private lemma intervalIntegral_eq_setIntegral_Ioo_un {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma inner_lp_eq_intervalIntegral_un {a b : ℝ} (hab : a ≤ b)
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ⟪f, g⟫_ℝ = ∫ x in a..b, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x := by
  rw [L2.inner_def, intervalIntegral_eq_setIntegral_Ioo_un hab]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

/-- If `θ ∈ H¹(a, b)` satisfies `θ ≥ θ_hat > 0` on `[a, b]`, then `√θ ∈ H¹(a, b)` has squared
`H¹` norm `(∫_a^b θ dx) + fisherFun hab θ / 4`, yielding the `L^∞` bound
`θ(x) ≤ sobolevIntervalConst (b - a) ^ 2 * (∫_a^b θ + fisherFun hab θ / 4)` for all `x ∈ [a, b]`.
-/
lemma approx_theta_sqrt_rep_bound {a b θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    (θ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hpos : ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab θ x) :
    ∀ x : Icc a b,
      W1p.intervalRepresentativeL hab θ x ≤
        sobolevIntervalConst (b - a) ^ 2 *
          ((∫ y in a..b, (W1p.value θ : ℝ → ℝ) y) + fisherFun hab θ / 4) := by
  have := isFiniteMeasure_Ioo_un a b
  let r : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab θ (projIcc a b hab.le x)
  let w₀ : ℝ → ℝ := fun x ↦ Real.sqrt (r x)
  let w₁ : ℝ → ℝ := fun x ↦ (W1p.gradient θ : ℝ → ℝ) x / (2 * Real.sqrt (r x))
  have hr_pos : ∀ x, 0 < r x := fun x ↦ hθ.trans_le (hpos (projIcc a b hab.le x))
  have hr_ac : AbsolutelyContinuousOnInterval r a b :=
    W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab θ
  have hw₀_ac : AbsolutelyContinuousOnInterval w₀ a b :=
    AbsolutelyContinuousOnInterval.comp_of_contDiffAt hr_ac (φ := Real.sqrt)
      fun _ ⟨t, _, hrt⟩ ↦ hrt ▸ Real.contDiffAt_sqrt (hr_pos t).ne'
  have hw₀_der : deriv w₀ =ᵐ[volume.restrict (Ioo a b)] w₁ := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab θ] with x hx hmem
    have hdx := hx (uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self hmem)
    exact (hdx.sqrt (hr_pos x).ne').deriv
  have hw₁_mem : MemLp w₁ 2 (volume.restrict (Ioo a b)) := by
    have hinv_cont : Continuous (fun x ↦ (2 * Real.sqrt (r x))⁻¹) :=
      (continuous_const.mul ((W1p.intervalRepresentativeL hab θ).continuous.comp
        continuous_projIcc).sqrt).inv₀ fun x ↦ (mul_pos two_pos (Real.sqrt_pos.mpr (hr_pos x))).ne'
    have hmeas : AEStronglyMeasurable w₁ (volume.restrict (Ioo a b)) := by
      change AEStronglyMeasurable (fun x ↦ (W1p.gradient θ : ℝ → ℝ) x * (2 * Real.sqrt (r x))⁻¹) _
      exact (Lp.memLp (W1p.gradient θ)).aestronglyMeasurable.mul hinv_cont.aestronglyMeasurable
    refine ((Lp.memLp (W1p.gradient θ)).norm.const_mul (1 / (2 * Real.sqrt θ_hat))).mono'
      hmeas ?_
    filter_upwards with x
    have hrt_le : Real.sqrt θ_hat ≤ Real.sqrt (r x) :=
      Real.sqrt_le_sqrt (hpos (projIcc a b hab.le x))
    have hden_pos : 0 < 2 * Real.sqrt θ_hat := mul_pos two_pos (Real.sqrt_pos.mpr hθ)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr (hr_pos x))), div_eq_mul_inv, mul_comm]
    have hle : 2 * Real.sqrt θ_hat ≤ 2 * Real.sqrt (r x) :=
      mul_le_mul_of_nonneg_left hrt_le zero_le_two
    exact mul_le_mul_of_nonneg_right
      (by simpa only [one_div] using one_div_le_one_div_of_le hden_pos hle) (abs_nonneg _)
  obtain ⟨w, hw_rep, -⟩ :=
    W1p.existsUnique_intervalRepresentativeL_eq hab hw₀_ac (hw₁_mem.ae_eq hw₀_der.symm)
  have hw_proj : ∀ t : ℝ, W1p.intervalRepresentativeL hab w (projIcc a b hab.le t) = w₀ t :=
    fun t ↦ by
      rw [hw_rep (projIcc a b hab.le t)]
      simp only [w₀, r, projIcc_of_mem hab.le (projIcc a b hab.le t).2]
  have hw_val : (W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] w₀ :=
    (W1p.value_ae_eq_intervalRepresentativeL hab w).mono fun t ht ↦ by
      dsimp only at ht; rw [ht, hw_proj t]
  have hw_grad : (W1p.gradient w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] w₁ := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab w,
      (ae_restrict_iff' measurableSet_Ioo).mp hw₀_der] with x hdw hdw0 hx
    have hx_ioc : x ∈ Ι a b := uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self hx
    have h1 := hdw hx_ioc
    rw [funext hw_proj] at h1
    rw [← hdw0 hx, h1.deriv]
  have hval_sq : ‖W1p.value w‖ ^ 2 = ∫ y in a..b, (W1p.value θ : ℝ → ℝ) y := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, intervalIntegral_eq_setIntegral_Ioo_un hab.le]
    refine integral_congr_ae ?_
    filter_upwards [hw_val, W1p.value_ae_eq_intervalRepresentativeL hab θ] with y hyw hyθ
    rw [hyw, hyθ, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (hr_pos y).le
  have hgrad_sq : ‖W1p.gradient w‖ ^ 2 = fisherFun hab θ / 4 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, fisherFun_def, div_eq_mul_inv, mul_comm,
      ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (hw_grad.mono fun y hy ↦ ?_)
    change ‖(W1p.gradient w : ℝ → ℝ) y‖ ^ 2 = _
    rw [hy, Real.norm_eq_abs, sq_abs]
    dsimp only [w₁, r]
    have hsq : Real.sqrt (W1p.intervalRepresentativeL hab θ (projIcc a b hab.le y)) ^ 2 =
        W1p.intervalRepresentativeL hab θ (projIcc a b hab.le y) :=
      Real.sq_sqrt (hr_pos y).le
    rw [div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, hsq]
    ring
  have hw_norm_sq : ‖w‖ ^ 2 = (∫ y in a..b, (W1p.value θ : ℝ → ℝ) y) + fisherFun hab θ / 4 := by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hval_sq, hgrad_sq]
  intro x
  have hsob := W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab w x
  have hw_x : w₀ x.1 = Real.sqrt (W1p.intervalRepresentativeL hab θ x) := by
    simp only [w₀, r, projIcc_of_mem hab.le x.2]
  rw [hw_rep x, hw_x] at hsob
  have hsq : Real.sqrt (W1p.intervalRepresentativeL hab θ x) ^ 2 ≤
      (sobolevIntervalConst (b - a) * ‖w‖) ^ 2 := by
    have hpos_rt : 0 ≤ Real.sqrt (W1p.intervalRepresentativeL hab θ x) := Real.sqrt_nonneg _
    rw [abs_of_nonneg hpos_rt] at hsob
    exact pow_le_pow_left₀ hpos_rt hsob 2
  rw [Real.sq_sqrt (hθ.trans_le (hpos x)).le, mul_pow, hw_norm_sq] at hsq
  exact hsq

/-- Integration by parts for `ψ ∈ H¹(a, b)` against `deriv (intervalSineMode a b k)`:
`∫_a^b ψ (e_k^D)' dx = -⟪ψ_x, e_k^D⟫_{L²}`, with vanishing boundary terms since `e_k^D ∈ H¹₀(a, b)`.
-/
lemma ibp_sineMode_w1p {a b : ℝ} (hab : a < b)
    (ψ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (k : ℕ) :
    ∫ x in a..b, (W1p.value ψ : ℝ → ℝ) x * deriv (intervalSineMode a b k) x =
      -⟪W1p.gradient ψ, intervalSineHilbertBasis hab k⟫_ℝ := by
  let ek : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := (intervalSineW1p0 hab k : W1p volume _ 2)
  have hibp := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab ψ ek
  have htrace := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab (intervalSineW1p0 hab k).2
  have ht1 : (W1p.intervalTraceL hab ek).1 = 0 := congrArg Prod.fst htrace
  have ht2 : (W1p.intervalTraceL hab ek).2 = 0 := congrArg Prod.snd htrace
  rw [ht1, ht2, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  have hlhs : ∫ x in a..b, (W1p.value ψ : ℝ → ℝ) x * deriv (intervalSineMode a b k) x =
      ∫ x in a..b, W1p.intervalRepresentativeL hab ψ (projIcc a b hab.le x) *
        (W1p.gradient ek : ℝ → ℝ) x := by
    rw [intervalIntegral_eq_setIntegral_Ioo_un hab.le,
      intervalIntegral_eq_setIntegral_Ioo_un hab.le]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab ψ,
      gradient_intervalSineW1p0_ae hab k] with x hxψ hxk
    rw [hxψ, hxk]
  have hrhs : -⟪W1p.gradient ψ, intervalSineHilbertBasis hab k⟫_ℝ =
      -∫ x in a..b, (W1p.gradient ψ : ℝ → ℝ) x *
        W1p.intervalRepresentativeL hab ek (projIcc a b hab.le x) := by
    rw [inner_lp_eq_intervalIntegral_un hab.le, intervalIntegral_eq_setIntegral_Ioo_un hab.le,
      intervalIntegral_eq_setIntegral_Ioo_un hab.le]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [coeFn_intervalSineHilbertBasis hab k,
      W1p.value_ae_eq_intervalRepresentativeL hab ek,
      value_intervalSineW1p0_ae hab k] with x h1 h2 h3
    rw [h1, ← h3, h2]
  rw [hlhs, hrhs, hibp]

/-! ### Section 2: Uniform `n`-Independent Bounds (Theorem 4.3) -/

private lemma memLp_two_Ioo_of_continuousOn_un {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (volume.restrict (Ioo a b)) := by
  have := isFiniteMeasure_Ioo_un a b
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.aestronglyMeasurable measurableSet_Icc).mono_set
    Ioo_subset_Icc_self) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hM x (Ioo_subset_Icc_self hx)

private lemma sq_add_le_two_sq_add_un (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

/-- **Theorem 4.3: Uniform `n`-independent bounds for half-Galerkin
approximations.**
For fixed regular positive initial data `(u₀, v₀, θ₀)`, there exists a constant `C ≥ 0`
independent of the Galerkin truncation order `n` and trajectory `(c, θ_n, θ_nt)` such that every
`IsApproxSolution1D` satisfies for all `t ∈ [0, T]`:
1. `‖u_n(t)‖_{H¹₀} ≤ C` and `‖u_{n,t}(t)‖_{H¹₀} ≤ C`,
2. `‖u_n(t)‖_{H²} ≤ C` (Eq. (18)),
3. `‖u_{n,tt}(t)‖_{L²} ≤ C` (Eq. (19)),
4. `‖θ_n(t)‖_{H¹} ≤ C` (Eq. (20)) and `|θ_n(t, x)| ≤ C` for all `x ∈ [a, b]`,
5. `∫₀ᵀ ‖θ_{n,t}(s)‖_{L²}² ds ≤ C²` (Eq. (21)). -/
theorem uniform_bounds_approx_1d {a b T μ : ℝ} (hab : a < b) (hT : 0 < T)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hdata : IsInitialDataRegular1D a b hab u₀ θ₀) :
    ∃ C ≥ 0,
      ∀ {n : ℕ} {c : ℝ → Fin n → ℝ}
        {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
        {θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))},
        IsApproxSolution1D a b T μ hab n u₀ v₀ θ₀ c θ_n θ_nt →
        (∀ t ∈ Icc 0 T,
          ‖intervalSineGalerkinW1p0 hab (c t)‖ ≤ C ∧
          ‖intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun s ↦ c s k) t)‖ ≤ C ∧
          ‖intervalSineGalerkinWkpTwo hab (c t)‖ ≤ C ∧
          ‖W1p0.valueL (intervalSineGalerkinW1p0 hab
            (fun k ↦ iteratedDeriv 2 (fun s ↦ c s k) t))‖ ≤ C ∧
          ‖θ_n t‖ ≤ C ∧
          ∀ x : Icc a b, |W1p.intervalRepresentativeL hab (θ_n t) x| ≤ C) ∧
        ∫ s in Ioo 0 T, ‖θ_nt s‖ ^ 2 ≤ C ^ 2 := by
  have := isFiniteMeasure_Ioo_un a b
  have := isFiniteMeasure_Ioo_un 0 T
  rcases hdata with ⟨hu₀, θ_tilde, hθ_tilde_pos, hθ_tilde_le⟩
  let E₀ : ℝ :=
    (1 / 2 : ℝ) * ‖v₀‖ ^ 2 + (1 / 2 : ℝ) * ‖Wkp.firstOrder 1 u₀‖ ^ 2 +
      ∫ x in a..b, (W1p.value θ₀ : ℝ → ℝ) x
  have hθ₀_nn : 0 ≤ ∫ x in a..b, (W1p.value θ₀ : ℝ → ℝ) x := by
    rw [intervalIntegral_eq_setIntegral_Ioo_un hab.le]
    refine integral_nonneg_of_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab θ₀] with x hx
    rw [hx]
    exact (hθ_tilde_pos.trans_le (hθ_tilde_le (projIcc a b hab.le x))).le
  have hE₀_nn : 0 ≤ E₀ := by positivity
  obtain ⟨C₁, hC₁, C₂, hC₂, hfisher⟩ :=
    approx_fisher_uniform_bound (μ := μ) hab hT ⟨hu₀, θ_tilde, hθ_tilde_pos, hθ_tilde_le⟩
  let Q_max : ℝ := C₁ * Real.exp (C₂ * T)
  have hQ_nn : 0 ≤ Q_max := by positivity
  let K_poin : ℝ := 1 + (intervalSineEigenvalue a b 0)⁻¹
  have hlam0_pos : 0 < intervalSineEigenvalue a b 0 := intervalSineEigenvalue_pos hab 0
  have hKp_nn : 0 ≤ K_poin := by positivity
  let M_inf : ℝ := sobolevIntervalConst (b - a) ^ 2 * (E₀ + Q_max / 4)
  have hMinf_nn : 0 ≤ M_inf := by positivity
  let B_u2 : ℝ := K_poin * (2 * E₀) + Q_max
  let B_ut : ℝ := K_poin * Q_max
  let B_θh1 : ℝ := M_inf * (E₀ + Q_max)
  let B_utt : ℝ := 2 * Q_max + 2 * μ ^ 2 * B_θh1
  let B_θt : ℝ := ‖W1p.gradient θ₀‖ ^ 2 + T * (|μ| * M_inf) ^ 2 * Q_max
  let B_max : ℝ :=
    max (max (max B_u2 B_ut) (max B_utt B_θh1)) (max (M_inf ^ 2) B_θt)
  let C : ℝ := Real.sqrt (max B_max 0)
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  have hC_sq : ∀ x : ℝ, x ≤ B_max → x ≤ C ^ 2 := fun x hx ↦ by
    dsimp only [C]
    rw [Real.sq_sqrt (le_max_right B_max 0)]
    exact hx.trans (le_max_left _ _)
  refine ⟨C, hC_nn, fun {n c θ_n θ_nt} happrox ↦ ?_⟩
  obtain ⟨θ_hat, hθ_hat_pos, hpos⟩ :=
    approx_positivity_of_isApproxSolution1D hab hT ⟨hu₀, θ_tilde, hθ_tilde_pos, hθ_tilde_le⟩ happrox
  have hmain_t : ∀ t ∈ Icc 0 T,
      ‖intervalSineGalerkinW1p0 hab (c t)‖ ≤ C ∧
      ‖intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun s ↦ c s k) t)‖ ≤ C ∧
      ‖intervalSineGalerkinWkpTwo hab (c t)‖ ≤ C ∧
      ‖W1p0.valueL (intervalSineGalerkinW1p0 hab
        (fun k ↦ iteratedDeriv 2 (fun s ↦ c s k) t))‖ ≤ C ∧
      ‖θ_n t‖ ≤ C ∧
      ∀ x : Icc a b, |W1p.intervalRepresentativeL hab (θ_n t) x| ≤ C := by
    intro t ht
    have hen := (approx_total_energy_conservation hab hu₀ happrox ht).2
    have hfis := hfisher happrox t ht
    have hexp_le : C₁ * Real.exp (C₂ * t) ≤ Q_max :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hC₂)) hC₁
    have hfis_le : fisherFun hab (θ_n t) +
        ‖W1p.gradient (intervalSineGalerkinW1p0 hab
          (fun k ↦ deriv (fun s ↦ c s k) t) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 +
        ‖Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c t))‖ ^ 2 ≤ Q_max :=
      hfis.trans hexp_le
    have hθ_int_nn : 0 ≤ ∫ x in a..b, (W1p.value (θ_n t) : ℝ → ℝ) x := by
      rw [intervalIntegral_eq_setIntegral_Ioo_un hab.le]
      refine integral_nonneg_of_ae ?_
      filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab (θ_n t)] with x hx
      rw [hx]
      exact (hθ_hat_pos.trans_le (hpos t ht (projIcc a b hab.le x))).le
    have hθ_int_le : ∫ x in a..b, (W1p.value (θ_n t) : ℝ → ℝ) x ≤ E₀ := by
      have hv_nn : 0 ≤ (1 / 2 : ℝ) * ‖W1p0.valueL (intervalSineGalerkinW1p0 hab
          (fun k ↦ deriv (fun s ↦ c s k) t))‖ ^ 2 := by positivity
      have hu_nn : 0 ≤ (1 / 2 : ℝ) * ‖W1p.gradient
          (intervalSineGalerkinW1p0 hab (c t) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 := by
        positivity
      dsimp only [E₀]; linarith only [hen, hv_nn, hu_nn]
    have hux_sq : ‖W1p.gradient
        (intervalSineGalerkinW1p0 hab (c t) :
          W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 ≤ 2 * E₀ := by
      have hv_nn : 0 ≤ (1 / 2 : ℝ) * ‖W1p0.valueL (intervalSineGalerkinW1p0 hab
          (fun k ↦ deriv (fun s ↦ c s k) t))‖ ^ 2 := by positivity
      dsimp only [E₀]; linarith only [hen, hv_nn, hθ_int_nn]
    have hfis_nn : 0 ≤ fisherFun hab (θ_n t) := by
      rw [fisherFun_def]
      exact integral_nonneg fun x ↦ div_nonneg (sq_nonneg _)
        (hθ_hat_pos.trans_le (hpos t ht (projIcc a b hab.le x))).le
    have hutx_sq : ‖W1p.gradient (intervalSineGalerkinW1p0 hab
        (fun k ↦ deriv (fun s ↦ c s k) t) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 ≤ Q_max := by
      have h2 := sq_nonneg ‖Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c t))‖
      linarith only [hfis_le, hfis_nn, h2]
    have huxx_sq : ‖Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c t))‖ ^ 2 ≤ Q_max := by
      have h1 := sq_nonneg ‖W1p.gradient (intervalSineGalerkinW1p0 hab
        (fun k ↦ deriv (fun s ↦ c s k) t) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖
      linarith only [hfis_le, hfis_nn, h1]
    have hfis_only : fisherFun hab (θ_n t) ≤ Q_max := by
      have h1 := sq_nonneg ‖W1p.gradient (intervalSineGalerkinW1p0 hab
        (fun k ↦ deriv (fun s ↦ c s k) t) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖
      have h2 := sq_nonneg ‖Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c t))‖
      linarith only [hfis_le, h1, h2]
    have hu_h1_sq : ‖intervalSineGalerkinW1p0 hab (c t)‖ ^ 2 ≤ K_poin * (2 * E₀) :=
      (galerkin_h10_norm_sq_le hab (c t)).trans (mul_le_mul_of_nonneg_left hux_sq hKp_nn)
    have hut_h1_sq :
        ‖intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun s ↦ c s k) t)‖ ^ 2 ≤ B_ut :=
      (galerkin_h10_norm_sq_le hab _).trans (mul_le_mul_of_nonneg_left hutx_sq hKp_nn)
    have hu_h2_sq : ‖intervalSineGalerkinWkpTwo hab (c t)‖ ^ 2 ≤ B_u2 := by
      rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1,
        lowerOrder_intervalSineGalerkinWkpTwo]
      change ‖intervalSineGalerkinW1p0 hab (c t)‖ ^ 2 +
          ‖Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c t))‖ ^ 2 ≤ B_u2
      dsimp only [B_u2]; linarith only [hu_h1_sq, huxx_sq]
    have hu_h1_le : ‖intervalSineGalerkinW1p0 hab (c t)‖ ≤ C :=
      le_of_sq_le_sq (hC_sq _ ((hu_h1_sq.trans (le_add_of_nonneg_right hQ_nn)).trans
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))) hC_nn
    have hut_h1_le : ‖intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun s ↦ c s k) t)‖ ≤ C :=
      le_of_sq_le_sq (hC_sq _ (hut_h1_sq.trans
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))) hC_nn
    have hu_h2_le : ‖intervalSineGalerkinWkpTwo hab (c t)‖ ≤ C :=
      le_of_sq_le_sq (hC_sq _ (hu_h2_sq.trans
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))) hC_nn
    have hθ_rep_le : ∀ x : Icc a b, W1p.intervalRepresentativeL hab (θ_n t) x ≤ M_inf := by
      intro x
      refine (approx_theta_sqrt_rep_bound hab hθ_hat_pos (θ_n t) (hpos t ht) x).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      linarith only [hθ_int_le, hfis_only]
    have hθ_abs_le : ∀ x : Icc a b, |W1p.intervalRepresentativeL hab (θ_n t) x| ≤ M_inf :=
      fun x ↦ abs_le.mpr
        ⟨by linarith only [hθ_hat_pos.trans_le (hpos t ht x), hMinf_nn], hθ_rep_le x⟩
    have hθ_val_sq : ‖W1p.value (θ_n t)‖ ^ 2 ≤ M_inf * E₀ := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      have h1 : ∫ x in Ioo a b, ‖(W1p.value (θ_n t) : ℝ → ℝ) x‖ ^ 2 ≤
          ∫ x in Ioo a b, M_inf * (W1p.value (θ_n t) : ℝ → ℝ) x := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
          (((Lp.memLp (W1p.value (θ_n t))).integrable one_le_two).const_mul M_inf) ?_
        filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab (θ_n t)] with x hx
        rw [hx, Real.norm_eq_abs, sq_abs, sq]
        have hx_pos : 0 ≤ W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x) :=
          (hθ_hat_pos.trans_le (hpos t ht (projIcc a b hab.le x))).le
        have hx_le := hθ_rep_le (projIcc a b hab.le x)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hx_le hx_pos
      rw [MeasureTheory.integral_const_mul] at h1
      rw [intervalIntegral_eq_setIntegral_Ioo_un hab.le] at hθ_int_le
      exact h1.trans (mul_le_mul_of_nonneg_left hθ_int_le hMinf_nn)
    have hθ_grad_sq : ‖W1p.gradient (θ_n t)‖ ^ 2 ≤ M_inf * Q_max := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      have hi_div : Integrable (fun x ↦ M_inf * ((W1p.gradient (θ_n t) : ℝ → ℝ) x ^ 2 /
          W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x)))
          (volume.restrict (Ioo a b)) := by
        have hinv_cont : Continuous (fun x ↦
            (W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x))⁻¹) :=
          ((W1p.intervalRepresentativeL hab (θ_n t)).continuous.comp continuous_projIcc).inv₀
            fun x ↦ (hθ_hat_pos.trans_le (hpos t ht (projIcc a b hab.le x))).ne'
        have hmeas : AEStronglyMeasurable (fun x ↦ (W1p.gradient (θ_n t) : ℝ → ℝ) x ^ 2 /
            W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x))
            (volume.restrict (Ioo a b)) := by
          simp_rw [div_eq_mul_inv]
          exact ((Lp.memLp (W1p.gradient (θ_n t))).aestronglyMeasurable.pow 2).mul
            hinv_cont.aestronglyMeasurable
        have hi0 : Integrable (fun x ↦ (W1p.gradient (θ_n t) : ℝ → ℝ) x ^ 2 /
            W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x))
            (volume.restrict (Ioo a b)) := by
          refine ((Lp.memLp (W1p.gradient (θ_n t))).integrable_sq.const_mul
            (1 / θ_hat)).mono' hmeas ?_
          filter_upwards with x
          have hx := hpos t ht (projIcc a b hab.le x)
          rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hθ_hat_pos.trans_le hx).le),
            div_eq_mul_inv, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (by simpa only [one_div] using one_div_le_one_div_of_le hθ_hat_pos hx) (sq_nonneg _)
        exact hi0.const_mul M_inf
      have h1 : ∫ x in Ioo a b, ‖(W1p.gradient (θ_n t) : ℝ → ℝ) x‖ ^ 2 ≤
          ∫ x in Ioo a b, M_inf * ((W1p.gradient (θ_n t) : ℝ → ℝ) x ^ 2 /
            W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x)) := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hi_div
          (.of_forall fun x ↦ ?_)
        have hx_pos := hθ_hat_pos.trans_le (hpos t ht (projIcc a b hab.le x))
        have hx_le := hθ_rep_le (projIcc a b hab.le x)
        change ‖(W1p.gradient (θ_n t) : ℝ → ℝ) x‖ ^ 2 ≤ _
        rw [Real.norm_eq_abs, sq_abs]
        have hid : M_inf * ((W1p.gradient (θ_n t) : ℝ → ℝ) x ^ 2 /
            W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x)) -
            (W1p.gradient (θ_n t) : ℝ → ℝ) x ^ 2 =
            (M_inf - W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x)) *
              ((W1p.gradient (θ_n t) : ℝ → ℝ) x ^ 2 /
                W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x)) := by
          have hne := hx_pos.ne'; field_simp
        have hdiff_nn : 0 ≤ (M_inf - W1p.intervalRepresentativeL hab (θ_n t)
            (projIcc a b hab.le x)) * ((W1p.gradient (θ_n t) : ℝ → ℝ) x ^ 2 /
              W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x)) :=
          mul_nonneg (sub_nonneg.mpr hx_le) (div_nonneg (sq_nonneg _) hx_pos.le)
        linarith only [hid, hdiff_nn]
      rw [MeasureTheory.integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hfis_only hMinf_nn)
    have hθ_norm_sq : ‖θ_n t‖ ^ 2 ≤ B_θh1 := by
      rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      dsimp only [B_θh1]; linarith only [hθ_val_sq, hθ_grad_sq]
    have hθ_norm_le : ‖θ_n t‖ ≤ C :=
      le_of_sq_le_sq (hC_sq _ (hθ_norm_sq.trans
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))) hC_nn
    have hθ_linf_le : ∀ x : Icc a b, |W1p.intervalRepresentativeL hab (θ_n t) x| ≤ C := fun x ↦
      le_of_sq_le_sq ((pow_le_pow_left₀ (abs_nonneg _) (hθ_abs_le x) 2).trans (hC_sq _
        (le_trans (le_max_left _ _) (le_max_right _ _)))) hC_nn
    have hutt_sq : ‖W1p0.valueL (intervalSineGalerkinW1p0 hab
        (fun k ↦ iteratedDeriv 2 (fun s ↦ c s k) t))‖ ^ 2 ≤ B_utt := by
      rw [norm_value_intervalSineGalerkinW1p0_sq]
      have hterm : ∀ k : Fin n, iteratedDeriv 2 (fun s ↦ c s k) t ^ 2 ≤
          2 * (intervalSineEigenvalue a b k.1 ^ 2 * c t k ^ 2) +
            2 * μ ^ 2 * intervalSineProjCoeff hab (W1p.gradient (θ_n t)) k.1 ^ 2 := fun k ↦ by
        have hode_k := happrox.2.2.1 t ht k
        rw [ibp_sineMode_w1p hab (θ_n t) k.1] at hode_k
        have hcoeff : ⟪W1p.gradient (θ_n t), intervalSineHilbertBasis hab k.1⟫_ℝ =
            intervalSineProjCoeff hab (W1p.gradient (θ_n t)) k.1 := by
          rw [real_inner_comm, intervalSineProjCoeff_apply, HilbertBasis.repr_apply_apply]
        rw [hcoeff] at hode_k
        have heq_k : iteratedDeriv 2 (fun s ↦ c s k) t =
            -(intervalSineEigenvalue a b k.1 * c t k) +
              μ * intervalSineProjCoeff hab (W1p.gradient (θ_n t)) k.1 := by
          linarith only [hode_k]
        rw [heq_k]
        calc (-(intervalSineEigenvalue a b k.1 * c t k) +
              μ * intervalSineProjCoeff hab (W1p.gradient (θ_n t)) k.1) ^ 2
            ≤ 2 * (-(intervalSineEigenvalue a b k.1 * c t k)) ^ 2 +
                2 * (μ * intervalSineProjCoeff hab (W1p.gradient (θ_n t)) k.1) ^ 2 :=
              sq_add_le_two_sq_add_un _ _
          _ = 2 * (intervalSineEigenvalue a b k.1 ^ 2 * c t k ^ 2) +
                2 * μ ^ 2 * intervalSineProjCoeff hab (W1p.gradient (θ_n t)) k.1 ^ 2 := by
              ring
      calc ∑ k : Fin n, iteratedDeriv 2 (fun s ↦ c s k) t ^ 2
          ≤ ∑ k : Fin n, (2 * (intervalSineEigenvalue a b k.1 ^ 2 * c t k ^ 2) +
              2 * μ ^ 2 * intervalSineProjCoeff hab (W1p.gradient (θ_n t)) k.1 ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = 2 * ∑ k : Fin n, intervalSineEigenvalue a b k.1 ^ 2 * c t k ^ 2 +
              2 * μ ^ 2 * ∑ k : Fin n, intervalSineProjCoeff hab (W1p.gradient (θ_n t)) k.1 ^ 2 :=
            by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ = 2 * ‖Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c t))‖ ^ 2 +
              2 * μ ^ 2 * ∑ k : Fin n, intervalSineProjCoeff hab (W1p.gradient (θ_n t)) k.1 ^ 2 :=
            by rw [norm_iteratedGradient_intervalSineGalerkinWkpTwo_sq]
        _ ≤ 2 * Q_max + 2 * μ ^ 2 * ‖W1p.gradient (θ_n t)‖ ^ 2 := by
            gcongr; exact sum_intervalSineProjCoeff_sq_le hab (W1p.gradient (θ_n t)) n
        _ ≤ 2 * Q_max + 2 * μ ^ 2 * B_θh1 := by
            gcongr
            exact hθ_grad_sq.trans ((le_add_of_nonneg_left (mul_nonneg hMinf_nn hE₀_nn)).trans_eq
              (by dsimp only [B_θh1]; ring))
    have hutt_le : ‖W1p0.valueL (intervalSineGalerkinW1p0 hab
        (fun k ↦ iteratedDeriv 2 (fun s ↦ c s k) t))‖ ≤ C :=
      le_of_sq_le_sq (hC_sq _ (hutt_sq.trans
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))) hC_nn
    exact ⟨hu_h1_le, hut_h1_le, hu_h2_le, hutt_le, hθ_norm_le, hθ_linf_le⟩
  refine ⟨hmain_t, ?_⟩
  obtain ⟨f, hf_cont, hf_mem, hsol, hf_ae⟩ :=
    isIntervalNeumannHeatSol_of_isApproxSolution1D hab happrox
  have h1_en := intervalNeumannHeat_h1_energy_identity hab hT one_pos hf_mem hsol ⟨hT.le, le_rfl⟩
  rw [one_mul] at h1_en
  have hf_norm_sq : ∀ s ∈ Icc 0 T, ‖f s‖ ^ 2 ≤ (|μ| * M_inf) ^ 2 * Q_max := fun s hs ↦ by
    have hds : Continuous (deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s))) :=
      ((contDiff_intervalSineGalerkinFun a b _).of_le
        (by norm_num : (2 : ℕ∞ω) ≤ ⊤)).continuous_deriv (by simp)
    have hf_le : ‖f s‖ ≤ ‖(|μ| * M_inf) • W1p.gradient (intervalSineGalerkinW1p0 hab
        (fun k ↦ deriv (fun r ↦ c r k) s) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [hf_ae s, W1p.value_ae_eq_intervalRepresentativeL hab (θ_n s),
        gradient_intervalSineGalerkinW1p0_ae hab (fun k ↦ deriv (fun r ↦ c r k) s),
        Lp.coeFn_smul (|μ| * M_inf) (W1p.gradient (intervalSineGalerkinW1p0 hab
          (fun k ↦ deriv (fun r ↦ c r k) s) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2))] with
        x hfx hθx hgx hsx
      rw [hfx, hsx, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ |μ| * M_inf), hθx, hgx]
      have hθ_rep_le :
          |W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x)| ≤ M_inf := by
        have h1 := approx_theta_sqrt_rep_bound hab hθ_hat_pos (θ_n s) (hpos s hs)
          (projIcc a b hab.le x)
        have h2 : fisherFun hab (θ_n s) + ‖W1p.gradient (intervalSineGalerkinW1p0 hab
            (fun k ↦ deriv (fun r ↦ c r k) s) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 +
            ‖Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c s))‖ ^ 2 ≤ Q_max :=
          (hfisher happrox s hs).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hC₂))
              hC₁)
        have hfis_s : fisherFun hab (θ_n s) ≤ Q_max := by
          have ha1 := sq_nonneg ‖W1p.gradient (intervalSineGalerkinW1p0 hab
            (fun k ↦ deriv (fun r ↦ c r k) s) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖
          have ha2 := sq_nonneg ‖Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c s))‖
          linarith only [h2, ha1, ha2]
        have hθ_int_s : ∫ y in a..b, (W1p.value (θ_n s) : ℝ → ℝ) y ≤ E₀ := by
          have hen_s := (approx_total_energy_conservation hab hu₀ happrox hs).2
          have hv_nn : 0 ≤ (1 / 2 : ℝ) * ‖W1p0.valueL (intervalSineGalerkinW1p0 hab
              (fun k ↦ deriv (fun r ↦ c r k) s))‖ ^ 2 := by positivity
          have hu_nn : 0 ≤ (1 / 2 : ℝ) * ‖W1p.gradient
              (intervalSineGalerkinW1p0 hab (c s) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 := by
            positivity
          dsimp only [E₀]; linarith only [hen_s, hv_nn, hu_nn]
        have hrep_s : W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x) ≤ M_inf :=
          h1.trans (mul_le_mul_of_nonneg_left (by linarith only [hθ_int_s, hfis_s]) (sq_nonneg _))
        exact abs_le.mpr ⟨by linarith only [hθ_hat_pos.trans_le (hpos s hs (projIcc a b hab.le x)),
          hMinf_nn], hrep_s⟩
      calc |μ| * |deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x| *
            |W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x)|
          ≤ |μ| * |deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x| *
              M_inf :=
            mul_le_mul_of_nonneg_left hθ_rep_le (mul_nonneg (abs_nonneg μ) (abs_nonneg _))
        _ = |μ| * M_inf *
              |deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x| := by
            ring
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hf_le
    have hsq1 : ‖f s‖ ^ 2 ≤ ((|μ| * M_inf) * ‖W1p.gradient (intervalSineGalerkinW1p0 hab
        (fun k ↦ deriv (fun r ↦ c r k) s) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hf_le 2
    rw [mul_pow] at hsq1
    refine hsq1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have h2 : fisherFun hab (θ_n s) + ‖W1p.gradient (intervalSineGalerkinW1p0 hab
        (fun k ↦ deriv (fun r ↦ c r k) s) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 +
        ‖Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c s))‖ ^ 2 ≤ Q_max :=
      (hfisher happrox s hs).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hC₂)) hC₁)
    have hfis_nn : 0 ≤ fisherFun hab (θ_n s) := by
      rw [fisherFun_def]
      exact integral_nonneg fun x ↦ div_nonneg (sq_nonneg _)
        (hθ_hat_pos.trans_le (hpos s hs (projIcc a b hab.le x))).le
    have hx_nn := sq_nonneg ‖Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c s))‖
    linarith only [h2, hfis_nn, hx_nn]
  have hi_in : Integrable (fun s ↦ ⟪f s, θ_nt s⟫_ℝ) (volume.restrict (Ioo 0 T)) :=
    (hf_mem.norm.integrable_mul happrox.2.2.2.2.2.1.norm).mono'
      (hf_mem.aestronglyMeasurable.inner happrox.2.2.2.2.2.1.aestronglyMeasurable)
      (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hi_f2 : Integrable (fun s ↦ (1 / 2 : ℝ) * ‖f s‖ ^ 2) (volume.restrict (Ioo 0 T)) :=
    (hf_mem.norm.integrable_sq).const_mul _
  have hi_t2 : Integrable (fun s ↦ (1 / 2 : ℝ) * ‖θ_nt s‖ ^ 2) (volume.restrict (Ioo 0 T)) :=
    (happrox.2.2.2.2.2.1.norm.integrable_sq).const_mul _
  have hinner_le : ∫ s in (0 : ℝ)..T, ⟪f s, θ_nt s⟫_ℝ ≤
      (1 / 2 : ℝ) * (T * ((|μ| * M_inf) ^ 2 * Q_max)) +
        (1 / 2 : ℝ) * ∫ s in Ioo 0 T, ‖θ_nt s‖ ^ 2 := by
    rw [intervalIntegral_eq_setIntegral_Ioo_un hT.le]
    have h1 := integral_mono hi_in (hi_f2.add hi_t2) fun s ↦ by
      simp only [Pi.add_apply]
      nlinarith only [real_inner_le_norm (f s) (θ_nt s), sq_nonneg (‖f s‖ - ‖θ_nt s‖)]
    rw [Pi.add_def, integral_add hi_f2 hi_t2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul] at h1
    have hf_bd : ∫ s in Ioo 0 T, ‖f s‖ ^ 2 ≤ T * ((|μ| * M_inf) ^ 2 * Q_max) := by
      have hi_c : Integrable (fun _ : ℝ ↦ (|μ| * M_inf) ^ 2 * Q_max)
          (volume.restrict (Ioo 0 T)) := integrableOn_const (by simp)
      have h2 := setIntegral_mono_on (hf_mem.norm.integrable_sq) hi_c measurableSet_Ioo
        fun s hs ↦ hf_norm_sq s (Ioo_subset_Icc_self hs)
      rwa [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hT.le] at h2
    linarith only [h1, hf_bd]
  rw [intervalIntegral_eq_setIntegral_Ioo_un hT.le] at h1_en
  have hθT_nn : 0 ≤ (1 / 2 : ℝ) * ‖W1p.gradient (θ_n T)‖ ^ 2 := by positivity
  have hfinal_sq : ∫ s in Ioo 0 T, ‖θ_nt s‖ ^ 2 ≤ B_θt := by
    dsimp only [B_θt]; linarith only [h1_en, hinner_le, hθT_nn]
  exact hC_sq _ (hfinal_sq.trans (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- **`(T, n)`-independent pointwise-in-time exponential Sobolev bounds for half-Galerkin
approximations:**
For fixed regular positive initial data `(u₀, v₀, θ₀)`, there exist constants `B₁, B₂ ≥ 0`
independent of `T > 0`, `n`, and the trajectory `(c, θ_n, θ_nt)` such that every
`IsApproxSolution1D` on `[0, T]` satisfies for all `t ∈ [0, T]`:
`‖u_n(t)‖_{H¹₀} ≤ B₁ exp (B₂ t)`, `‖u_{n,t}(t)‖_{H¹₀} ≤ B₁ exp (B₂ t)`, and
`‖θ_n(t)‖_{H¹} ≤ B₁ exp (B₂ t)`. -/
theorem uniform_pointwise_exp_bounds_approx_1d {a b μ : ℝ} (hab : a < b)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hdata : IsInitialDataRegular1D a b hab u₀ θ₀) :
    ∃ B₁ ≥ 0, ∃ B₂ ≥ 0,
      ∀ {T : ℝ}, 0 < T →
        ∀ {n : ℕ} {c : ℝ → Fin n → ℝ}
          {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
          {θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))},
          IsApproxSolution1D a b T μ hab n u₀ v₀ θ₀ c θ_n θ_nt →
          ∀ t ∈ Icc 0 T,
            ‖intervalSineGalerkinW1p0 hab (c t)‖ ≤ B₁ * Real.exp (B₂ * t) ∧
            ‖intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun s ↦ c s k) t)‖ ≤
              B₁ * Real.exp (B₂ * t) ∧
            ‖θ_n t‖ ≤ B₁ * Real.exp (B₂ * t) := by
  have := isFiniteMeasure_Ioo_un a b
  rcases hdata with ⟨hu₀, θ_tilde, hθ_tilde_pos, hθ_tilde_le⟩
  let E₀ : ℝ :=
    (1 / 2 : ℝ) * ‖v₀‖ ^ 2 + (1 / 2 : ℝ) * ‖Wkp.firstOrder 1 u₀‖ ^ 2 +
      ∫ x in a..b, (W1p.value θ₀ : ℝ → ℝ) x
  have hθ₀_nn : 0 ≤ ∫ x in a..b, (W1p.value θ₀ : ℝ → ℝ) x := by
    rw [intervalIntegral_eq_setIntegral_Ioo_un hab.le]
    refine integral_nonneg_of_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab θ₀] with x hx
    rw [hx]
    exact (hθ_tilde_pos.trans_le (hθ_tilde_le (projIcc a b hab.le x))).le
  have hE₀_nn : 0 ≤ E₀ := by positivity
  obtain ⟨C₁, hC₁, C₂, hC₂, hfisher⟩ := approx_fisher_uniform_bound_global (v₀ := v₀)
    (μ := μ) hab ⟨hu₀, θ_tilde, hθ_tilde_pos, hθ_tilde_le⟩
  let K_poin : ℝ := 1 + (intervalSineEigenvalue a b 0)⁻¹
  have hlam0_pos : 0 < intervalSineEigenvalue a b 0 := intervalSineEigenvalue_pos hab 0
  have hKp_nn : 0 ≤ K_poin := by positivity
  let S : ℝ := sobolevIntervalConst (b - a) ^ 2
  have hS_nn : 0 ≤ S := sq_nonneg _
  let B_raw : ℝ :=
    max (K_poin * (2 * E₀)) (max (K_poin * C₁) (S * (E₀ + C₁ / 4) * (E₀ + C₁)))
  have hB_raw_nn : 0 ≤ B_raw := le_trans (by positivity) (le_max_left _ _)
  let B₁ : ℝ := Real.sqrt B_raw
  have hB₁_nn : 0 ≤ B₁ := Real.sqrt_nonneg _
  have hB₁_sq : B₁ ^ 2 = B_raw := Real.sq_sqrt hB_raw_nn
  refine ⟨B₁, hB₁_nn, C₂, hC₂, fun {T} hT {n c θ_n θ_nt} happrox t ht ↦ ?_⟩
  have := isFiniteMeasure_Ioo_un 0 T
  obtain ⟨θ_hat, hθ_hat_pos, hpos⟩ :=
    approx_positivity_of_isApproxSolution1D hab hT ⟨hu₀, θ_tilde, hθ_tilde_pos, hθ_tilde_le⟩ happrox
  have hen := (approx_total_energy_conservation hab hu₀ happrox ht).2
  have hfis := hfisher hT happrox t ht
  have hexp_ge_one : 1 ≤ Real.exp (C₂ * t) := Real.one_le_exp (mul_nonneg hC₂ ht.1)
  have hB_rhs_nn : 0 ≤ B₁ * Real.exp (C₂ * t) := by positivity
  have hθ_int_nn : 0 ≤ ∫ x in a..b, (W1p.value (θ_n t) : ℝ → ℝ) x := by
    rw [intervalIntegral_eq_setIntegral_Ioo_un hab.le]
    refine integral_nonneg_of_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab (θ_n t)] with x hx
    rw [hx]
    exact (hθ_hat_pos.trans_le (hpos t ht (projIcc a b hab.le x))).le
  have hθ_int_le : ∫ x in a..b, (W1p.value (θ_n t) : ℝ → ℝ) x ≤ E₀ := by
    have hv_nn : 0 ≤ (1 / 2 : ℝ) * ‖W1p0.valueL (intervalSineGalerkinW1p0 hab
        (fun k ↦ deriv (fun s ↦ c s k) t))‖ ^ 2 := by positivity
    have hu_nn : 0 ≤ (1 / 2 : ℝ) * ‖W1p.gradient
        (intervalSineGalerkinW1p0 hab (c t) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 := by
      positivity
    dsimp only [E₀]; linarith only [hen, hv_nn, hu_nn]
  have hux_sq : ‖W1p.gradient
      (intervalSineGalerkinW1p0 hab (c t) :
        W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 ≤ 2 * E₀ := by
    have hv_nn : 0 ≤ (1 / 2 : ℝ) * ‖W1p0.valueL (intervalSineGalerkinW1p0 hab
        (fun k ↦ deriv (fun s ↦ c s k) t))‖ ^ 2 := by positivity
    dsimp only [E₀]; linarith only [hen, hv_nn, hθ_int_nn]
  have hfis_nn : 0 ≤ fisherFun hab (θ_n t) := by
    rw [fisherFun_def]
    exact integral_nonneg fun x ↦ div_nonneg (sq_nonneg _)
      (hθ_hat_pos.trans_le (hpos t ht (projIcc a b hab.le x))).le
  have hutx_sq : ‖W1p.gradient (intervalSineGalerkinW1p0 hab
      (fun k ↦ deriv (fun s ↦ c s k) t) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 ≤
      C₁ * Real.exp (C₂ * t) := by
    have h2 := sq_nonneg ‖Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c t))‖
    linarith only [hfis, hfis_nn, h2]
  have hfis_only : fisherFun hab (θ_n t) ≤ C₁ * Real.exp (C₂ * t) := by
    have h1 := sq_nonneg ‖W1p.gradient (intervalSineGalerkinW1p0 hab
      (fun k ↦ deriv (fun s ↦ c s k) t) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖
    have h2 := sq_nonneg ‖Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c t))‖
    linarith only [hfis, h1, h2]
  have hu_le : ‖intervalSineGalerkinW1p0 hab (c t)‖ ≤ B₁ * Real.exp (C₂ * t) := by
    have h1 : ‖intervalSineGalerkinW1p0 hab (c t)‖ ^ 2 ≤ K_poin * (2 * E₀) :=
      (galerkin_h10_norm_sq_le hab (c t)).trans (mul_le_mul_of_nonneg_left hux_sq hKp_nn)
    have h2 : K_poin * (2 * E₀) ≤ (B₁ * Real.exp (C₂ * t)) ^ 2 := by
      rw [mul_pow, hB₁_sq]
      calc K_poin * (2 * E₀)
          ≤ B_raw := le_max_left _ _
        _ = B_raw * 1 := (mul_one _).symm
        _ ≤ B_raw * Real.exp (C₂ * t) ^ 2 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hexp_ge_one) hB_raw_nn
    exact le_of_sq_le_sq (h1.trans h2) hB_rhs_nn
  have hut_le : ‖intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun s ↦ c s k) t)‖ ≤
      B₁ * Real.exp (C₂ * t) := by
    have h1 : ‖intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun s ↦ c s k) t)‖ ^ 2 ≤
        K_poin * (C₁ * Real.exp (C₂ * t)) :=
      (galerkin_h10_norm_sq_le hab _).trans (mul_le_mul_of_nonneg_left hutx_sq hKp_nn)
    have h2 : K_poin * (C₁ * Real.exp (C₂ * t)) ≤ (B₁ * Real.exp (C₂ * t)) ^ 2 := by
      rw [mul_pow, hB₁_sq, sq]
      calc K_poin * (C₁ * Real.exp (C₂ * t))
          = (K_poin * C₁) * Real.exp (C₂ * t) := by ring
        _ ≤ B_raw * Real.exp (C₂ * t) :=
            mul_le_mul_of_nonneg_right
              (le_trans (le_max_left _ _) (le_max_right _ _)) (Real.exp_pos _).le
        _ = (B_raw * Real.exp (C₂ * t)) * 1 := (mul_one _).symm
        _ ≤ (B_raw * Real.exp (C₂ * t)) * Real.exp (C₂ * t) :=
            mul_le_mul_of_nonneg_left hexp_ge_one (mul_nonneg hB_raw_nn (Real.exp_pos _).le)
        _ = B_raw * (Real.exp (C₂ * t) * Real.exp (C₂ * t)) := by ring
    exact le_of_sq_le_sq (h1.trans h2) hB_rhs_nn
  have hθ_le : ‖θ_n t‖ ≤ B₁ * Real.exp (C₂ * t) := by
    let M_t : ℝ := S * (E₀ + C₁ * Real.exp (C₂ * t) / 4)
    have hMt_nn : 0 ≤ M_t := by positivity
    have hθ_rep_le : ∀ x : Icc a b, W1p.intervalRepresentativeL hab (θ_n t) x ≤ M_t := by
      intro x
      refine (approx_theta_sqrt_rep_bound hab hθ_hat_pos (θ_n t) (hpos t ht) x).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hS_nn
      linarith only [hθ_int_le, hfis_only]
    have hθ_val_sq : ‖W1p.value (θ_n t)‖ ^ 2 ≤ M_t * E₀ := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      have h1 : ∫ x in Ioo a b, ‖(W1p.value (θ_n t) : ℝ → ℝ) x‖ ^ 2 ≤
          ∫ x in Ioo a b, M_t * (W1p.value (θ_n t) : ℝ → ℝ) x := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
          (((Lp.memLp (W1p.value (θ_n t))).integrable one_le_two).const_mul M_t) ?_
        filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab (θ_n t)] with x hx
        rw [hx, Real.norm_eq_abs, sq_abs, sq]
        have hx_pos : 0 ≤ W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x) :=
          (hθ_hat_pos.trans_le (hpos t ht (projIcc a b hab.le x))).le
        have hx_le := hθ_rep_le (projIcc a b hab.le x)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hx_le hx_pos
      rw [MeasureTheory.integral_const_mul] at h1
      rw [intervalIntegral_eq_setIntegral_Ioo_un hab.le] at hθ_int_le
      exact h1.trans (mul_le_mul_of_nonneg_left hθ_int_le hMt_nn)
    have hθ_grad_sq : ‖W1p.gradient (θ_n t)‖ ^ 2 ≤ M_t * (C₁ * Real.exp (C₂ * t)) := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      have hi_div : Integrable (fun x ↦ M_t * ((W1p.gradient (θ_n t) : ℝ → ℝ) x ^ 2 /
          W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x)))
          (volume.restrict (Ioo a b)) := by
        have hinv_cont : Continuous (fun x ↦
            (W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x))⁻¹) :=
          ((W1p.intervalRepresentativeL hab (θ_n t)).continuous.comp continuous_projIcc).inv₀
            fun x ↦ (hθ_hat_pos.trans_le (hpos t ht (projIcc a b hab.le x))).ne'
        have hmeas : AEStronglyMeasurable (fun x ↦ (W1p.gradient (θ_n t) : ℝ → ℝ) x ^ 2 /
            W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x))
            (volume.restrict (Ioo a b)) := by
          simp_rw [div_eq_mul_inv]
          exact ((Lp.memLp (W1p.gradient (θ_n t))).aestronglyMeasurable.pow 2).mul
            hinv_cont.aestronglyMeasurable
        have hi0 : Integrable (fun x ↦ (W1p.gradient (θ_n t) : ℝ → ℝ) x ^ 2 /
            W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x))
            (volume.restrict (Ioo a b)) := by
          refine ((Lp.memLp (W1p.gradient (θ_n t))).integrable_sq.const_mul
            (1 / θ_hat)).mono' hmeas ?_
          filter_upwards with x
          have hx := hpos t ht (projIcc a b hab.le x)
          rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hθ_hat_pos.trans_le hx).le),
            div_eq_mul_inv, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (by simpa only [one_div] using one_div_le_one_div_of_le hθ_hat_pos hx) (sq_nonneg _)
        exact hi0.const_mul M_t
      have h1 : ∫ x in Ioo a b, ‖(W1p.gradient (θ_n t) : ℝ → ℝ) x‖ ^ 2 ≤
          ∫ x in Ioo a b, M_t * ((W1p.gradient (θ_n t) : ℝ → ℝ) x ^ 2 /
            W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x)) := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hi_div
          (.of_forall fun x ↦ ?_)
        have hx_pos := hθ_hat_pos.trans_le (hpos t ht (projIcc a b hab.le x))
        have hx_le := hθ_rep_le (projIcc a b hab.le x)
        change ‖(W1p.gradient (θ_n t) : ℝ → ℝ) x‖ ^ 2 ≤ _
        rw [Real.norm_eq_abs, sq_abs]
        have hid : M_t * ((W1p.gradient (θ_n t) : ℝ → ℝ) x ^ 2 /
            W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x)) -
            (W1p.gradient (θ_n t) : ℝ → ℝ) x ^ 2 =
            (M_t - W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x)) *
              ((W1p.gradient (θ_n t) : ℝ → ℝ) x ^ 2 /
                W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x)) := by
          have hne := hx_pos.ne'; field_simp
        have hdiff_nn : 0 ≤ (M_t - W1p.intervalRepresentativeL hab (θ_n t)
            (projIcc a b hab.le x)) * ((W1p.gradient (θ_n t) : ℝ → ℝ) x ^ 2 /
              W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x)) :=
          mul_nonneg (sub_nonneg.mpr hx_le) (div_nonneg (sq_nonneg _) hx_pos.le)
        linarith only [hid, hdiff_nn]
      rw [MeasureTheory.integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hfis_only hMt_nn)
    have hE_exp_le : E₀ ≤ E₀ * Real.exp (C₂ * t) :=
      (mul_one E₀).symm.trans_le (mul_le_mul_of_nonneg_left hexp_ge_one hE₀_nn)
    have hMt_exp : M_t ≤ S * (E₀ + C₁ / 4) * Real.exp (C₂ * t) := by
      dsimp only [M_t]
      have hsum : E₀ + C₁ * Real.exp (C₂ * t) / 4 ≤ (E₀ + C₁ / 4) * Real.exp (C₂ * t) := by
        rw [add_mul, div_mul_eq_mul_div]
        linarith only [hE_exp_le]
      calc S * (E₀ + C₁ * Real.exp (C₂ * t) / 4)
          ≤ S * ((E₀ + C₁ / 4) * Real.exp (C₂ * t)) := mul_le_mul_of_nonneg_left hsum hS_nn
        _ = S * (E₀ + C₁ / 4) * Real.exp (C₂ * t) := by ring
    have hE_exp : E₀ + C₁ * Real.exp (C₂ * t) ≤ (E₀ + C₁) * Real.exp (C₂ * t) := by
      rw [add_mul]
      linarith only [hE_exp_le]
    have hθ_sq : ‖θ_n t‖ ^ 2 ≤ (B₁ * Real.exp (C₂ * t)) ^ 2 := by
      rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, mul_pow, hB₁_sq]
      calc ‖W1p.value (θ_n t)‖ ^ 2 + ‖W1p.gradient (θ_n t)‖ ^ 2
          ≤ M_t * E₀ + M_t * (C₁ * Real.exp (C₂ * t)) := add_le_add hθ_val_sq hθ_grad_sq
        _ = M_t * (E₀ + C₁ * Real.exp (C₂ * t)) := by ring
        _ ≤ (S * (E₀ + C₁ / 4) * Real.exp (C₂ * t)) * ((E₀ + C₁) * Real.exp (C₂ * t)) :=
            mul_le_mul hMt_exp hE_exp (by positivity) (by positivity)
        _ = (S * (E₀ + C₁ / 4) * (E₀ + C₁)) * Real.exp (C₂ * t) ^ 2 := by ring
        _ ≤ B_raw * Real.exp (C₂ * t) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (le_trans (le_max_right _ _) (le_max_right _ _)) (sq_nonneg _)
    exact le_of_sq_le_sq hθ_sq hB_rhs_nn
  exact ⟨hu_le, hut_le, hθ_le⟩

end Papers.arxiv_2303_12522
