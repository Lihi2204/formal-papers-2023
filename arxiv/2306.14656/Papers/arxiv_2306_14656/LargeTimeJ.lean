module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amar Bašić, Lejla Smajlović, Zenan Šabanac,
   "Discrete Bessel functions and discrete wave equation", arXiv:2306.14656v1,
   https://arxiv.org/abs/2306.14656v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Sign.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2306_14656.Defs
public import Papers.arxiv_2306_14656.IntegralRepr

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Large-Time Asymptotics for the Forward Discrete $J$-Bessel Function

Large-time ($t \to \infty$) oscillatory asymptotics for the forward discrete $J$-Bessel function
$J_n^c(t)$ in *Discrete Bessel functions and discrete wave equation* (`arXiv:2306.14656` by Amar
Bašić, Lejla Smajlović, and Zenan Šabanac):

- `tendsto_discreteJ_atTop_time`: **Theorem 1.2 (`\eqref{asymp1}`)** for $J_n^c(t)$, $c \neq 0$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_14656

open Filter MeasureTheory Set SignType
open scoped Topology

section LargeTimeAsymptoticsJ

private lemma discreteJ_neg (n : ℕ) (c : ℂ) (t : ℕ) :
    discreteJ n (-c) t = (-1 : ℂ) ^ n * discreteJ n c t := by
  rw [discreteJ_of_nonneg n (-c) (Int.natCast_nonneg t),
    discreteJ_of_nonneg n c (Int.natCast_nonneg t), neg_neg, neg_div,
    neg_eq_neg_one_mul (c / 2), mul_pow, neg_sq]
  ring_nf
  rw [mul_comm n 2, pow_mul]
  norm_num

private lemma one_sub_cos_eq (x : ℝ) : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have h := Real.cos_two_mul (x / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  linarith [Real.sin_sq_add_cos_sq (x / 2)]

private lemma tendsto_inv_sqrt_natCast :
    Tendsto (fun t : ℕ ↦ (Real.sqrt t)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_cos_mul_div_sqrt (n : ℕ) (u : ℝ) :
    Tendsto (fun t : ℕ ↦ Real.cos ((n : ℝ) * (u / Real.sqrt t))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun t : ℕ ↦ (n : ℝ) * (u / Real.sqrt t)) atTop (𝓝 0) := by
    have h1 := (tendsto_inv_sqrt_natCast.const_mul u).const_mul (n : ℝ)
    simpa [div_eq_mul_inv] using h1
  rw [← Real.cos_zero]
  exact (Real.continuous_cos.tendsto 0).comp h0

private lemma tendsto_sin_div_nhdsNE :
    Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
  simpa [div_eq_inv_mul] using (Real.hasDerivAt_sin 0).tendsto_slope_zero

private lemma tendsto_natCast_mul_one_sub_cos_div_sqrt (u : ℝ) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) * (1 - Real.cos (u / Real.sqrt t))) atTop (𝓝 (u ^ 2 / 2)) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have hx_lim : Tendsto (fun t : ℕ ↦ u / (2 * Real.sqrt t)) atTop (𝓝 0) := by
      have h1 := tendsto_inv_sqrt_natCast.const_mul (u / 2)
      rw [mul_zero] at h1
      convert h1 using 1
      ext t
      ring
    have hx_ne : ∀ᶠ t : ℕ in atTop, u / (2 * Real.sqrt t) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with t ht
      have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      exact div_ne_zero hu (mul_ne_zero two_ne_zero hsq.ne')
    have hcomp := tendsto_sin_div_nhdsNE.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim hx_ne)
    have hlim : Tendsto
        (fun t : ℕ ↦ (u ^ 2 / 2) * (Real.sin (u / (2 * Real.sqrt t)) / (u / (2 * Real.sqrt t))) ^ 2)
        atTop (𝓝 (u ^ 2 / 2)) := by
      simpa using (hcomp.pow 2).const_mul (u ^ 2 / 2)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hsq2 : Real.sqrt t ^ 2 = (t : ℝ) := Real.sq_sqrt (Nat.cast_nonneg t)
    rw [one_sub_cos_eq, show u / Real.sqrt t / 2 = u / (2 * Real.sqrt t) by ring]
    field_simp [hu, hsq.ne']
    rw [hsq2]
    ring

private lemma one_add_quad_le_pow {x : ℝ} (hx : 0 ≤ x) (t : ℕ) :
    1 + (t : ℝ) * x + ((t * (t - 1) : ℕ) : ℝ) / 2 * x ^ 2 ≤ (1 + x) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : 0 ≤ (t : ℝ) * x ^ 2 := by positivity
    have h2 : 0 ≤ ((t * (t - 1) : ℕ) : ℝ) / 2 * x ^ 3 := by positivity
    have hchoose : ((t + 1) * t : ℕ) = t * (t - 1) + 2 * t := by
      rcases t with _ | t
      · simp
      · simp; ring
    have hcast : (((t + 1) * t : ℕ) : ℝ) = ((t * (t - 1) : ℕ) : ℝ) + 2 * (t : ℝ) := by
      exact_mod_cast hchoose
    calc 1 + ((t + 1 : ℕ) : ℝ) * x + (((t + 1) * (t + 1 - 1) : ℕ) : ℝ) / 2 * x ^ 2
        = (1 + (t : ℝ) * x + ((t * (t - 1) : ℕ) : ℝ) / 2 * x ^ 2) + x + (t : ℝ) * x ^ 2 := by
            simp only [Nat.add_sub_cancel, hcast]; push_cast; ring
      _ ≤ (1 + x) ^ t + x + (t : ℝ) * x ^ 2 := by linarith
      _ ≤ (1 + x) ^ t * (1 + x) := by
            have hmul : (1 + (t : ℝ) * x + ((t * (t - 1) : ℕ) : ℝ) / 2 * x ^ 2) * x ≤
                (1 + x) ^ t * x := mul_le_mul_of_nonneg_right ih hx
            nlinarith
      _ = (1 + x) ^ (t + 1) := by rw [pow_succ]

private lemma cos_and_sin_natCast_mul_pi_sub (n : ℕ) (x : ℝ) :
    Real.cos ((n : ℝ) * Real.pi - x) = (-1 : ℝ) ^ n * Real.cos x ∧
      Real.sin ((n : ℝ) * Real.pi - x) = (-1 : ℝ) ^ n * (-Real.sin x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ((n + 1 : ℕ) : ℝ) * Real.pi - x = ((n : ℝ) * Real.pi - x) + Real.pi := by
      push_cast; ring
    rw [h1, Real.cos_add_pi, Real.sin_add_pi, ih.1, ih.2, pow_succ]
    constructor <;> ring

private lemma prefactor_mul_fullIntegral_eq_two_re (s : ℝ) (n : ℕ) (c : ℝ) (m : ℤ) :
    ((s : ℂ) * Complex.I) ^ n *
        ∫ φ in (0 : ℝ)..Real.pi,
          (Real.cos ((n : ℝ) * φ) : ℂ) * (1 - Complex.I * (c : ℂ) * (Real.cos φ : ℂ)) ^ m =
      (((2 : ℝ) *
        (((s : ℂ) * Complex.I) ^ n *
          ∫ ψ in (0 : ℝ)..(Real.pi / 2),
            (Real.cos ((n : ℝ) * ψ) : ℂ) *
              (1 - Complex.I * (c : ℂ) * (Real.cos ψ : ℂ)) ^ m).re : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun φ ↦
    (Real.cos ((n : ℝ) * φ) : ℂ) * (1 - Complex.I * (c : ℂ) * (Real.cos φ : ℂ)) ^ m
  have hg_cont : Continuous g := by
    refine Continuous.mul (by fun_prop)
      (Continuous.zpow₀ (by fun_prop) _ fun φ ↦ Or.inl fun h0 ↦ ?_)
    have hre := congrArg Complex.re h0
    simp at hre
  have hsplit : ∫ φ in (0 : ℝ)..Real.pi, g φ =
      (∫ φ in (0 : ℝ)..(Real.pi / 2), g φ) + (∫ φ in (Real.pi / 2)..Real.pi, g φ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (Real.pi / 2))
      (hg_cont.intervalIntegrable (Real.pi / 2) Real.pi)).symm
  have hsub : ∫ φ in (Real.pi / 2)..Real.pi, g φ =
      ∫ ψ in (0 : ℝ)..(Real.pi / 2), g (Real.pi - ψ) := by
    have h := intervalIntegral.integral_comp_sub_left (f := g)
      (a := 0) (b := Real.pi / 2) (d := Real.pi)
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h
    exact h.symm
  have hconj_pt : ∀ ψ : ℝ,
      ((s : ℂ) * Complex.I) ^ n * g (Real.pi - ψ) =
        star (((s : ℂ) * Complex.I) ^ n * g ψ) := by
    intro ψ
    dsimp [g]
    have hcos_sub : (Real.cos ((n : ℝ) * (Real.pi - ψ)) : ℂ) =
        (-1 : ℂ) ^ n * (Real.cos ((n : ℝ) * ψ) : ℂ) := by
      have h := (cos_and_sin_natCast_mul_pi_sub n ((n : ℝ) * ψ)).1
      rw [show (n : ℝ) * (Real.pi - ψ) = (n : ℝ) * Real.pi - (n : ℝ) * ψ by ring, h]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
    have hbase_sub : 1 - Complex.I * (c : ℂ) * (Real.cos (Real.pi - ψ) : ℂ) =
        star (1 - Complex.I * (c : ℂ) * (Real.cos ψ : ℂ)) := by
      rw [Real.cos_pi_sub, Complex.ofReal_neg, star_sub, star_one, star_mul, star_mul,
        Complex.star_def, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
      ring
    rw [hcos_sub, hbase_sub, ← Complex.star_def, star_mul, star_pow, star_mul, star_zpow₀,
      star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
    have hpow_conj : (-Complex.I * (s : ℂ)) ^ n = ((s : ℂ) * Complex.I) ^ n * (-1 : ℂ) ^ n := by
      rw [show -Complex.I * (s : ℂ) = ((s : ℂ) * Complex.I) * (-1 : ℂ) by ring, mul_pow]
    rw [hpow_conj]
    ring
  have hconj_int : ((s : ℂ) * Complex.I) ^ n * ∫ ψ in (0 : ℝ)..(Real.pi / 2), g (Real.pi - ψ) =
      star (((s : ℂ) * Complex.I) ^ n * ∫ ψ in (0 : ℝ)..(Real.pi / 2), g ψ) := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr fun ψ _ ↦ hconj_pt ψ,
      ← intervalIntegral.integral_const_mul]
    exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm
      ((hg_cont.const_mul (((s : ℂ) * Complex.I) ^ n)).intervalIntegrable 0 (Real.pi / 2))
  rw [hsplit, mul_add, hsub, hconj_int, Complex.star_def, Complex.add_conj]

private noncomputable def oscFactor (c ψ : ℝ) : ℂ :=
  1 + (((-(c ^ 2 / (1 + c ^ 2)) : ℝ) : ℂ) + ((c / (1 + c ^ 2) : ℝ) : ℂ) * Complex.I) *
    ((1 - Real.cos ψ : ℝ) : ℂ)

private lemma one_sub_I_mul_cos_eq (c ψ : ℝ) :
    (1 - Complex.I * (c : ℂ)) * oscFactor c ψ = 1 - Complex.I * (c : ℂ) * (Real.cos ψ : ℂ) := by
  have hden : (1 + (c : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : 0 < 1 + c ^ 2).ne'
  dsimp [oscFactor]
  simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_sub]
  field_simp [hden]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma normSq_oscFactor (c ψ : ℝ) :
    Complex.normSq (oscFactor c ψ) = 1 - (c ^ 2 / (1 + c ^ 2)) * Real.sin ψ ^ 2 := by
  have h1 : Complex.normSq ((1 - Complex.I * (c : ℂ)) * oscFactor c ψ) =
      Complex.normSq (1 - Complex.I * (c : ℂ)) * Complex.normSq (oscFactor c ψ) :=
    map_mul Complex.normSq _ _
  rw [one_sub_I_mul_cos_eq] at h1
  have hlhs : Complex.normSq (1 - Complex.I * (c : ℂ) * (Real.cos ψ : ℂ)) =
      1 + c ^ 2 * Real.cos ψ ^ 2 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_im, Complex.one_im, Complex.mul_im]
    ring
  have hfac : Complex.normSq (1 - Complex.I * (c : ℂ)) = 1 + c ^ 2 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_im, Complex.one_im, Complex.mul_im]
    ring
  have hden : 1 + c ^ 2 ≠ 0 := (by positivity : 0 < 1 + c ^ 2).ne'
  rw [hlhs, hfac] at h1
  have hnorm : Complex.normSq (oscFactor c ψ) = (1 + c ^ 2 * Real.cos ψ ^ 2) / (1 + c ^ 2) := by
    field_simp [hden]; linarith
  rw [hnorm]
  have hsin : Real.sin ψ ^ 2 = 1 - Real.cos ψ ^ 2 := Real.sin_sq ψ
  rw [hsin]
  field_simp [hden]
  ring

private lemma norm_oscFactor_le_exp {c ψ : ℝ} (hc : 0 < c) (hψ0 : 0 ≤ ψ) (hψπ : ψ ≤ Real.pi / 2) :
    ‖oscFactor c ψ‖ ≤ Real.exp (-(2 * (c ^ 2 / (1 + c ^ 2)) / Real.pi ^ 2) * ψ ^ 2) := by
  set σ : ℝ := c ^ 2 / (1 + c ^ 2)
  set β : ℝ := 2 * σ / Real.pi ^ 2
  have hσ : 0 < σ := by positivity
  have hjordan : 2 / Real.pi * ψ ≤ Real.sin ψ := Real.mul_le_sin hψ0 hψπ
  have hsin_sq : 4 / Real.pi ^ 2 * ψ ^ 2 ≤ Real.sin ψ ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hjordan 2
    calc 4 / Real.pi ^ 2 * ψ ^ 2 = (2 / Real.pi * ψ) ^ 2 := by ring
      _ ≤ Real.sin ψ ^ 2 := h
  have hsq_le : ‖oscFactor c ψ‖ ^ 2 ≤ (Real.exp (-β * ψ ^ 2)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_oscFactor]
    have h1 : 1 - σ * Real.sin ψ ^ 2 ≤ 1 - 2 * β * ψ ^ 2 := by
      have hmul : σ * (4 / Real.pi ^ 2 * ψ ^ 2) ≤ σ * Real.sin ψ ^ 2 :=
        mul_le_mul_of_nonneg_left hsin_sq hσ.le
      have hβ_eq : 2 * β * ψ ^ 2 = σ * (4 / Real.pi ^ 2 * ψ ^ 2) := by
        dsimp [β]; ring
      linarith
    have hexp : 1 - 2 * β * ψ ^ 2 ≤ Real.exp (-2 * β * ψ ^ 2) := by
      linarith [Real.add_one_le_exp (-2 * β * ψ ^ 2)]
    rw [← Real.exp_nat_mul]
    have heq : ((2 : ℕ) : ℝ) * (-β * ψ ^ 2) = -2 * β * ψ ^ 2 := by norm_num; ring
    rw [heq]
    linarith
  nlinarith [norm_nonneg (oscFactor c ψ), Real.exp_pos (-β * ψ ^ 2)]

private lemma tendsto_oscFactor_zpow {c : ℝ} (hc : 0 < c) (ε : ℤ) (u : ℝ) :
    Tendsto (fun t : ℕ ↦ (oscFactor c (u / Real.sqrt t)) ^ (ε * (t : ℤ)))
      atTop (𝓝 (Complex.exp (-(ε : ℂ) *
        (((c ^ 2 / (2 * (1 + c ^ 2)) : ℝ) : ℂ) -
          ((c / (2 * (1 + c ^ 2)) : ℝ) : ℂ) * Complex.I) * (u : ℂ) ^ 2))) := by
  let ζ : ℂ := (((-(c ^ 2 / (1 + c ^ 2)) : ℝ) : ℂ) + ((c / (1 + c ^ 2) : ℝ) : ℂ) * Complex.I)
  have hζ_ne : ζ ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    dsimp [ζ] at him
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.I_im,
      Complex.ofReal_re, mul_one, zero_add] at him
    have : 0 < c / (1 + c ^ 2) := by positivity
    linarith
  rcases eq_or_ne u 0 with rfl | hu
  · simp [oscFactor]
  · let z : ℕ → ℂ := fun t ↦ ζ * ((1 - Real.cos (u / Real.sqrt t) : ℝ) : ℂ)
    have hz_lim : Tendsto z atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℕ ↦ u / Real.sqrt t) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_inv_sqrt_natCast.const_mul u
      have hcos : Tendsto (fun t : ℕ ↦ Real.cos (u / Real.sqrt t)) atTop (𝓝 1) := by
        rw [← Real.cos_zero]
        exact (Real.continuous_cos.tendsto 0).comp h0
      have hsub : Tendsto (fun t : ℕ ↦ ((1 - Real.cos (u / Real.sqrt t) : ℝ) : ℂ))
          atTop (𝓝 (((1 - 1 : ℝ) : ℂ))) :=
        (Complex.continuous_ofReal.tendsto (1 - 1)).comp (tendsto_const_nhds.sub hcos)
      simpa [z] using hsub.const_mul ζ
    have hz_ne : ∀ᶠ t : ℕ in atTop, z t ≠ 0 := by
      have hsmall : ∀ᶠ t : ℕ in atTop, |u / Real.sqrt t| < Real.pi := by
        have h0 : Tendsto (fun t : ℕ ↦ |u / Real.sqrt t|) atTop (𝓝 0) := by
          have h1 : Tendsto (fun t : ℕ ↦ u / Real.sqrt t) atTop (𝓝 0) := by
            simpa [div_eq_mul_inv] using tendsto_inv_sqrt_natCast.const_mul u
          simpa using h1.abs
        exact (tendsto_order.mp h0).2 Real.pi Real.pi_pos
      filter_upwards [eventually_ge_atTop 1, hsmall] with t ht hlt
      have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hne : u / Real.sqrt t ≠ 0 := div_ne_zero hu hsq.ne'
      have hcos_lt : Real.cos (u / Real.sqrt t) < 1 := by
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · rw [← Real.cos_neg]
          have hpos' : 0 < -(u / Real.sqrt t) := neg_pos.mpr hneg
          have hlt' : -(u / Real.sqrt t) < Real.pi := by
            rw [abs_of_neg hneg] at hlt; exact hlt
          simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hlt'.le hpos'
        · rw [abs_of_pos hpos] at hlt
          simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hlt.le hpos
      dsimp [z]
      refine mul_ne_zero hζ_ne ?_
      exact_mod_cast (sub_pos.mpr hcos_lt).ne'
    have hlog_ratio := ((Complex.hasDerivAt_log Complex.one_mem_slitPlane).tendsto_slope_zero).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hz_lim hz_ne)
    have htz_lim : Tendsto (fun t : ℕ ↦ (t : ℂ) * z t) atTop
        (𝓝 (ζ * ((u ^ 2 / 2 : ℝ) : ℂ))) := by
      have h1 := ((Complex.continuous_ofReal.tendsto (u ^ 2 / 2)).comp
        (tendsto_natCast_mul_one_sub_cos_div_sqrt u)).const_mul ζ
      refine h1.congr fun t ↦ ?_
      dsimp [z]; push_cast; ring
    have hexp_arg : Tendsto
        (fun t : ℕ ↦ (ε : ℂ) * ((Complex.log (1 + z t) / z t) * ((t : ℂ) * z t)))
        atTop (𝓝 (-(ε : ℂ) *
          (((c ^ 2 / (2 * (1 + c ^ 2)) : ℝ) : ℂ) -
            ((c / (2 * (1 + c ^ 2)) : ℝ) : ℂ) * Complex.I) * (u : ℂ) ^ 2)) := by
      have h1 := ((hlog_ratio.mul htz_lim).const_mul (ε : ℂ))
      convert h1 using 2
      · simp [div_eq_inv_mul, add_comm]
      · have hden_c : (1 + (c : ℂ) ^ 2) ≠ 0 := by
          exact_mod_cast (by positivity : 0 < 1 + c ^ 2).ne'
        dsimp [ζ]
        simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
        field_simp [hden_c]
        ring
    refine ((Complex.continuous_exp.tendsto _).comp hexp_arg).congr' ?_
    filter_upwards [hz_ne] with t hzt
    have hw_eq : oscFactor c (u / Real.sqrt t) = 1 + z t := rfl
    have hw_ne : 1 + z t ≠ 0 := by
      intro h0
      have h1z : z t = -1 := eq_neg_of_add_eq_zero_right h0
      have him := congrArg Complex.im h1z
      dsimp [z, ζ] at him
      simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_im, Complex.I_im,
        Complex.I_re, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add,
        neg_zero] at him
      have hne0 : (c / (1 + c ^ 2)) * (1 - Real.cos (u / Real.sqrt t)) ≠ 0 := by
        intro heq
        apply hzt
        dsimp [z]
        rcases mul_eq_zero.mp heq with hc0 | hcos0
        · have : 0 < c / (1 + c ^ 2) := by positivity
          linarith
        · simp [hcos0]
      exact hne0 him
    dsimp only [Function.comp]
    rw [hw_eq, ← Complex.cpow_intCast, Complex.cpow_def_of_ne_zero hw_ne]
    congr 1
    push_cast
    field_simp [hzt]

private lemma cpow_half_of_sq_eq {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) (hsq : w ^ 2 = z) :
    z ^ (1 / 2 : ℂ) = w := by
  have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz)
  have hsq_half : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hslit), ← Complex.exp_nat_mul]
    simp only [Nat.cast_ofNat,
      show (2 : ℂ) * (Complex.log z * (1 / 2 : ℂ)) = Complex.log z by ring,
      Complex.exp_log (Complex.slitPlane_ne_zero hslit)]
  have hre_nonneg : 0 ≤ (z ^ (1 / 2 : ℂ)).re := by
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hslit), Complex.exp_re]
    have him : (Complex.log z * (1 / 2 : ℂ)).im = (Complex.log z).im / 2 := by
      simp [Complex.mul_im]; ring
    rw [him]
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Complex.neg_pi_lt_log_im z], by linarith [Complex.log_im_le_pi z]⟩)
  have hdiff : (z ^ (1 / 2 : ℂ) - w) * (z ^ (1 / 2 : ℂ) + w) = 0 := by
    linear_combination hsq_half - hsq
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have hre := congrArg Complex.re h2
    simp only [Complex.add_re, Complex.zero_re] at hre
    linarith

private lemma osc_angle_props {c : ℝ} (hc : 0 < c) :
    let r := Real.sqrt (1 + c ^ 2)
    let θ := Real.arccos ((1 + c ^ 2) ^ (-(1 / 2 : ℝ)))
    1 < r ∧ r ^ 2 = 1 + c ^ 2 ∧
      0 < θ ∧ θ < Real.pi / 2 ∧
      Real.cos θ = r⁻¹ ∧ Real.sin θ = c / r ∧
      (1 : ℂ) - Complex.I * (c : ℂ) = (r : ℂ) * Complex.exp (-(((θ : ℝ) : ℂ) * Complex.I)) := by
  intro r θ
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 1 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hr_gt1 : 1 < r := by nlinarith
  have hcos_eq : (1 + c ^ 2) ^ (-(1 / 2 : ℝ)) = r⁻¹ := by
    dsimp [r]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
  have hθ_cos : Real.cos θ = r⁻¹ := by
    dsimp [θ]
    rw [hcos_eq, Real.cos_arccos (by linarith [inv_pos.mpr hr_pos])
      (inv_le_one_of_one_le₀ hr_gt1.le)]
  have hθ_pos : 0 < θ := by
    dsimp [θ]
    rw [hcos_eq]
    exact Real.arccos_pos.mpr (inv_lt_one_of_one_lt₀ hr_gt1)
  have hθ_lt : θ < Real.pi / 2 := by
    dsimp [θ]
    rw [hcos_eq]
    exact Real.arccos_lt_pi_div_two.mpr (inv_pos.mpr hr_pos)
  have hθ_sin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hθ_sin : Real.sin θ = c / r := by
    have hsq : Real.sin θ ^ 2 = (c / r) ^ 2 := by
      rw [Real.sin_sq, hθ_cos]
      field_simp [hr_pos.ne']
      nlinarith [hr_sq]
    nlinarith [div_pos hc hr_pos]
  refine ⟨hr_gt1, hr_sq, hθ_pos, hθ_lt, hθ_cos, hθ_sin, ?_⟩
  rw [show -(((θ : ℝ) : ℂ) * Complex.I) = (((-θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, hθ_cos, hθ_sin]
  push_cast
  field_simp [hr_pos.ne']
  ring

private lemma half_gaussian_osc_plus {c : ℝ} (hc : 0 < c) :
    let r := Real.sqrt (1 + c ^ 2)
    let θ := Real.arccos ((1 + c ^ 2) ^ (-(1 / 2 : ℝ)))
    let b : ℂ := ((c ^ 2 / (2 * (1 + c ^ 2)) : ℝ) : ℂ) -
      ((c / (2 * (1 + c ^ 2)) : ℝ) : ℂ) * Complex.I
    ∫ u in Ioi (0 : ℝ), Complex.exp (-b * (u : ℂ) ^ 2) =
      ((Real.sqrt (2 * Real.pi * r / c) / 2 : ℝ) : ℂ) *
        Complex.exp (((Real.pi / 4 - θ / 2 : ℝ) : ℂ) * Complex.I) := by
  intro r θ b
  obtain ⟨hr1, _, hθ0, hθπ, hcosθ, hsinθ, _⟩ := osc_angle_props hc
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hb_re : 0 < b.re := by
    dsimp [b]
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_self, sub_zero]
    positivity
  rw [integral_gaussian_complex_Ioi hb_re]
  let w : ℂ := (Real.sqrt (2 * Real.pi * r / c) : ℂ) *
    Complex.exp (((Real.pi / 4 - θ / 2 : ℝ) : ℂ) * Complex.I)
  have hw_re : 0 < w.re := by
    dsimp [w]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero]
    have hcos_pos : 0 < Real.cos (Real.pi / 4 - θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    exact mul_pos (Real.sqrt_pos.mpr
      (div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hr_pos) hc)) hcos_pos
  have hw_sq : w ^ 2 = (Real.pi : ℂ) / b := by
    have hb_ne : b ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hb_re; exact lt_irrefl 0 hb_re
    rw [eq_div_iff hb_ne]
    dsimp [w]
    rw [mul_pow, ← Complex.ofReal_pow,
      Real.sq_sqrt
        (div_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hr_pos.le) hc.le),
      ← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (((Real.pi / 4 - θ / 2 : ℝ) : ℂ) * Complex.I) =
        (((Real.pi / 2 - θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, hcosθ, hsinθ]
    dsimp [b]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one]
    field_simp [hc.ne', hr_pos.ne', (by positivity : 1 + c ^ 2 ≠ 0)]
    dsimp [r]
    have hr_c : (Complex.ofReal (Real.sqrt (1 + c ^ 2))) ≠ 0 := by exact_mod_cast hr_pos.ne'
    have h1c_c : (1 + (c : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : 0 < 1 + c ^ 2).ne'
    rw [Complex.ofReal_div, Complex.ofReal_one, mul_one_div_cancel hr_c, one_mul]
    calc (Complex.ofReal (Real.sqrt (1 + c ^ 2))) * ((c : ℂ) + Complex.I) * ((c : ℂ) - Complex.I) /
          (1 + (c : ℂ) ^ 2)
        = (Complex.ofReal (Real.sqrt (1 + c ^ 2))) * ((c : ℂ) ^ 2 - Complex.I ^ 2) /
            (1 + (c : ℂ) ^ 2) := by ring
      _ = (Complex.ofReal (Real.sqrt (1 + c ^ 2))) * (1 + (c : ℂ) ^ 2) /
            (1 + (c : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
      _ = Complex.ofReal (Real.sqrt (1 + c ^ 2)) := mul_div_cancel_right₀ _ h1c_c
  rw [cpow_half_of_sq_eq (by
    have hre : 0 < ((Real.pi : ℂ) / b).re := by
      rw [Complex.div_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
      exact div_pos (mul_pos Real.pi_pos hb_re) ((Complex.normSq_pos (z := b)).mpr fun h0 ↦ by
        rw [h0, Complex.zero_re] at hb_re; exact lt_irrefl 0 hb_re)
    exact hre) hw_re hw_sq]
  dsimp [w]; push_cast; ring

private lemma tendsto_discreteJ_atTop_time_of_pos {c : ℝ} (hc : 0 < c) (n : ℕ) :
    let θ := Real.arccos ((1 + c ^ 2) ^ (-(1 / 2 : ℝ)))
    Tendsto (fun t : ℕ ↦
      discreteJ n c t /
        ((Real.sqrt 2 / Real.sqrt (Real.pi * t * c) : ℝ) *
          ((1 + c ^ 2) ^ ((t : ℝ) / 2 + 1 / 4) : ℝ)) -
        (Real.cos (((t : ℝ) + 1 / 2) * θ - Real.pi / 4 - (n : ℝ) * Real.pi / 2) : ℂ))
      atTop (𝓝 0) := by
  intro θ
  set r : ℝ := Real.sqrt (1 + c ^ 2)
  obtain ⟨hr1, _, _, _, _, _, h1ic⟩ := osc_angle_props hc
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  set σ : ℝ := c ^ 2 / (1 + c ^ 2)
  set β : ℝ := 2 * σ / Real.pi ^ 2
  have hβ : 0 < β := by positivity
  let bound : ℝ → ℝ := fun u ↦ Real.exp (-β * u ^ 2)
  let F : ℕ → ℝ → ℂ := fun t u ↦
    (Ioc 0 ((Real.pi / 2) * Real.sqrt t)).indicator
      (fun u ↦ (Real.cos ((n : ℝ) * (u / Real.sqrt t)) : ℂ) *
        (oscFactor c (u / Real.sqrt t)) ^ (t : ℤ)) u
  have hF_meas : ∀ t : ℕ, AEStronglyMeasurable (F t) (volume.restrict (Ioi 0)) := fun t ↦ by
    have hcont : Continuous fun u : ℝ ↦ (Real.cos ((n : ℝ) * (u / Real.sqrt t)) : ℂ) *
        (oscFactor c (u / Real.sqrt t)) ^ (t : ℤ) := by
      refine Continuous.mul (by fun_prop) (Continuous.zpow₀ (by
        dsimp [oscFactor]; fun_prop) _ fun u ↦ Or.inl fun h0 ↦ ?_)
      have h1 : (1 - Complex.I * (c : ℂ)) * oscFactor c (u / Real.sqrt t) = 0 := by
        rw [h0, mul_zero]
      rw [one_sub_I_mul_cos_eq] at h1
      have hre := congrArg Complex.re h1
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.zero_re, zero_mul] at hre
      linarith
    exact (hcont.aestronglyMeasurable.indicator measurableSet_Ioc).restrict
  have hF_bound : ∀ᶠ t : ℕ in atTop, ∀ᵐ u ∂volume.restrict (Ioi 0), ‖F t u‖ ≤ bound u := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    refine Filter.Eventually.of_forall fun u ↦ ?_
    dsimp [F, bound]
    by_cases hu : u ∈ Ioc 0 ((Real.pi / 2) * Real.sqrt t)
    · rw [indicator_of_mem hu, norm_mul, norm_zpow, zpow_natCast]
      have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hsq2 : Real.sqrt t ^ 2 = (t : ℝ) := Real.sq_sqrt (Nat.cast_nonneg t)
      have hψ0 : 0 ≤ u / Real.sqrt t := div_nonneg hu.1.le hsq.le
      have hψπ : u / Real.sqrt t ≤ Real.pi / 2 := (div_le_iff₀ hsq).mpr hu.2
      have hcos_le : ‖(Real.cos ((n : ℝ) * (u / Real.sqrt t)) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
      have hosc_le := pow_le_pow_left₀ (norm_nonneg _) (norm_oscFactor_le_exp hc hψ0 hψπ) t
      rw [← Real.exp_nat_mul] at hosc_le
      have heq : (t : ℝ) * (-β * (u / Real.sqrt t) ^ 2) = -β * u ^ 2 := by
        rw [div_pow, hsq2]; field_simp [hsq.ne']
      rw [heq] at hosc_le
      calc ‖(Real.cos ((n : ℝ) * (u / Real.sqrt t)) : ℂ)‖ *
            ‖oscFactor c (u / Real.sqrt t)‖ ^ t
          ≤ 1 * Real.exp (-β * u ^ 2) :=
            mul_le_mul hcos_le hosc_le (pow_nonneg (norm_nonneg _) t) zero_le_one
        _ = Real.exp (-β * u ^ 2) := one_mul _
    · rw [indicator_of_notMem hu, norm_zero]
      exact (Real.exp_pos _).le
  let b : ℂ := ((c ^ 2 / (2 * (1 + c ^ 2)) : ℝ) : ℂ) -
    ((c / (2 * (1 + c ^ 2)) : ℝ) : ℂ) * Complex.I
  have hF_lim : ∀ᵐ u ∂volume.restrict (Ioi 0),
      Tendsto (fun t : ℕ ↦ F t u) atTop (𝓝 (Complex.exp (-b * (u : ℂ) ^ 2))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    have hev_mem : ∀ᶠ t : ℕ in atTop, u ∈ Ioc 0 ((Real.pi / 2) * Real.sqrt t) := by
      have htop : Tendsto (fun t : ℕ ↦ (Real.pi / 2) * Real.sqrt t) atTop atTop :=
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
          (by positivity)
      filter_upwards [eventually_ge_atTop 1, (tendsto_atTop.mp htop) u] with t _ hle
      exact ⟨hu_pos, hle⟩
    have hcos_lim : Tendsto (fun t : ℕ ↦ (Real.cos ((n : ℝ) * (u / Real.sqrt t)) : ℂ))
        atTop (𝓝 1) :=
      (Complex.continuous_ofReal.tendsto 1).comp (tendsto_cos_mul_div_sqrt n u)
    have hosc_lim := tendsto_oscFactor_zpow hc 1 u
    have hprod := hcos_lim.mul hosc_lim
    have hlim_eq : (1 : ℂ) * Complex.exp (-((1 : ℤ) : ℂ) *
        (((c ^ 2 / (2 * (1 + c ^ 2)) : ℝ) : ℂ) -
          ((c / (2 * (1 + c ^ 2)) : ℝ) : ℂ) * Complex.I) * (u : ℂ) ^ 2) =
        Complex.exp (-b * (u : ℂ) ^ 2) := by
      dsimp [b]; simp only [Int.cast_one, one_mul]; ring_nf
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [hev_mem] with t hmem
    dsimp [F]
    rw [indicator_of_mem hmem, one_mul]
  have hint_lim := tendsto_integral_filter_of_dominated_convergence bound
    (Filter.Eventually.of_forall hF_meas) hF_bound
    (integrable_exp_neg_mul_sq hβ).integrableOn hF_lim
  rw [half_gaussian_osc_plus hc] at hint_lim
  let ph : ℕ → ℂ := fun t ↦
    Complex.exp (((((n : ℝ) * (Real.pi / 2) - (t : ℝ) * θ : ℝ) : ℂ) * Complex.I))
  have hzero_lim : Tendsto
      (fun t : ℕ ↦ (((ph t * ((∫ u in Ioi (0 : ℝ), F t u) -
        ((Real.sqrt (2 * Real.pi * r / c) / 2 : ℝ) : ℂ) *
          Complex.exp (((Real.pi / 4 - θ / 2 : ℝ) : ℂ) * Complex.I))).re : ℝ) : ℂ) *
        (((Real.sqrt (2 * Real.pi * r / c) / 2 : ℝ)⁻¹ : ℝ) : ℂ))
      atTop (𝓝 0) := by
    have hdiff : Tendsto (fun t : ℕ ↦ (∫ u in Ioi (0 : ℝ), F t u) -
        ((Real.sqrt (2 * Real.pi * r / c) / 2 : ℝ) : ℂ) *
          Complex.exp (((Real.pi / 4 - θ / 2 : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
      have h := hint_lim.sub_const (((Real.sqrt (2 * Real.pi * r / c) / 2 : ℝ) : ℂ) *
        Complex.exp (((Real.pi / 4 - θ / 2 : ℝ) : ℂ) * Complex.I))
      dsimp [r, θ] at h
      simpa only [sub_self, sub_zero] using h
    have hnorm0 : Tendsto (fun t : ℕ ↦ ‖ph t * ((∫ u in Ioi (0 : ℝ), F t u) -
        ((Real.sqrt (2 * Real.pi * r / c) / 2 : ℝ) : ℂ) *
          Complex.exp (((Real.pi / 4 - θ / 2 : ℝ) : ℂ) * Complex.I))‖) atTop (𝓝 0) := by
      have h1 : ∀ t : ℕ, ‖ph t * ((∫ u in Ioi (0 : ℝ), F t u) -
          ((Real.sqrt (2 * Real.pi * r / c) / 2 : ℝ) : ℂ) *
            Complex.exp (((Real.pi / 4 - θ / 2 : ℝ) : ℂ) * Complex.I))‖ =
          ‖(∫ u in Ioi (0 : ℝ), F t u) -
            ((Real.sqrt (2 * Real.pi * r / c) / 2 : ℝ) : ℂ) *
              Complex.exp (((Real.pi / 4 - θ / 2 : ℝ) : ℂ) * Complex.I)‖ := by
        intro t
        rw [norm_mul]
        have hph_norm : ‖ph t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
        rw [hph_norm, one_mul]
      simp_rw [h1]
      exact tendsto_zero_iff_norm_tendsto_zero.mp hdiff
    have hph_prod := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
    have hre_lim := (Complex.continuous_re.tendsto 0).comp hph_prod
    rw [Complex.zero_re] at hre_lim
    simpa using ((Complex.continuous_ofReal.tendsto 0).comp hre_lim).mul_const _
  refine hzero_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hint_zpow : (((1 : ℝ) : ℂ) * Complex.I) ^ n *
      ∫ ψ in (0 : ℝ)..Real.pi,
        (Real.cos ((n : ℝ) * ψ) : ℂ) * (1 - Complex.I * (c : ℂ) * (Real.cos ψ : ℂ)) ^ t =
      2 * ((((((1 : ℝ) : ℂ) * Complex.I) ^ n *
        ∫ ψ in (0 : ℝ)..(Real.pi / 2),
          (Real.cos ((n : ℝ) * ψ) : ℂ) *
            (1 - Complex.I * (c : ℂ) * (Real.cos ψ : ℂ)) ^ (t : ℤ)).re : ℝ) : ℂ) := by
    have h0 := prefactor_mul_fullIntegral_eq_two_re 1 n c (t : ℤ)
    simp only [Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_one,
      zpow_natCast] at h0 ⊢
    exact h0
  rw [discreteJ_eq_integral, ← mul_div_right_comm, div_div,
    show Complex.I ^ n = (((1 : ℝ) : ℂ) * Complex.I) ^ n by simp, hint_zpow]
  have hhalf_eq : (((1 : ℝ) : ℂ) * Complex.I) ^ n *
      ∫ ψ in (0 : ℝ)..(Real.pi / 2),
        (Real.cos ((n : ℝ) * ψ) : ℂ) * (1 - Complex.I * (c : ℂ) * (Real.cos ψ : ℂ)) ^ (t : ℤ) =
      (((r ^ t * (Real.sqrt t)⁻¹ : ℝ) : ℂ)) * (ph t * ∫ u in Ioi (0 : ℝ), F t u) := by
    have hfac_eq : ∀ ψ : ℝ,
        (Real.cos ((n : ℝ) * ψ) : ℂ) * (1 - Complex.I * (c : ℂ) * (Real.cos ψ : ℂ)) ^ (t : ℤ) =
          (1 - Complex.I * (c : ℂ)) ^ t *
            ((Real.cos ((n : ℝ) * ψ) : ℂ) * (oscFactor c ψ) ^ (t : ℤ)) := by
      intro ψ
      rw [← one_sub_I_mul_cos_eq, mul_zpow, zpow_natCast]
      ring
    rw [intervalIntegral.integral_congr fun ψ _ ↦ hfac_eq ψ,
      intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_div
      (f := fun ψ : ℝ ↦ (Real.cos ((n : ℝ) * ψ) : ℂ) * (oscFactor c ψ) ^ (t : ℤ))
      (a := 0) (b := (Real.pi / 2) * Real.sqrt t) hsq.ne'
    rw [zero_div, mul_div_cancel_right₀ _ hsq.ne', Complex.real_smul] at hcomp
    have hinv_eq : ∫ ψ in (0 : ℝ)..(Real.pi / 2),
          (Real.cos ((n : ℝ) * ψ) : ℂ) * (oscFactor c ψ) ^ (t : ℤ) =
        ((Real.sqrt t)⁻¹ : ℂ) * ∫ u in Ioi (0 : ℝ), F t u := by
      rw [eq_inv_mul_iff_mul_eq₀ (by exact_mod_cast hsq.ne'), ← hcomp,
        intervalIntegral.integral_of_le (by positivity),
        ← inter_eq_right.mpr (Ioc_subset_Ioi_self), ← setIntegral_indicator measurableSet_Ioc]
    have hI_pow : (((1 : ℝ) : ℂ) * Complex.I) ^ n =
        Complex.exp (((n : ℝ) * (Real.pi / 2) : ℝ) * Complex.I) := by
      have hI : (((1 : ℝ) : ℂ) * Complex.I) = Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
        simp
      rw [hI, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have h1ic_pow : (1 - Complex.I * (c : ℂ)) ^ t =
        ((r ^ t : ℝ) : ℂ) * Complex.exp (((-(t : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [h1ic, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    rw [hinv_eq, hI_pow, h1ic_pow]
    dsimp [ph]
    have hexp_mul : Complex.exp (((n : ℝ) * (Real.pi / 2) : ℝ) * Complex.I) *
        Complex.exp (((-(t : ℝ) * θ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((((n : ℝ) * (Real.pi / 2) - (t : ℝ) * θ : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (((n : ℝ) * (Real.pi / 2) : ℝ) * Complex.I) *
          (((r ^ t : ℝ) : ℂ) * Complex.exp (((-(t : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
            (((Real.sqrt t)⁻¹ : ℂ) * ∫ u in Ioi (0 : ℝ), F t u))
        = (((r ^ t * (Real.sqrt t)⁻¹ : ℝ) : ℂ)) *
            ((Complex.exp (((n : ℝ) * (Real.pi / 2) : ℝ) * Complex.I) *
              Complex.exp (((-(t : ℝ) * θ : ℝ) : ℂ) * Complex.I)) *
              ∫ u in Ioi (0 : ℝ), F t u) := by push_cast; ring
      _ = (((r ^ t * (Real.sqrt t)⁻¹ : ℝ) : ℂ)) * (ph t * ∫ u in Ioi (0 : ℝ), F t u) := by
          rw [hexp_mul]
  have hre_mul : (((r ^ t * (Real.sqrt t)⁻¹ : ℝ) : ℂ) * (ph t * ∫ u in Ioi (0 : ℝ), F t u)).re =
      (r ^ t * (Real.sqrt t)⁻¹) * (ph t * ∫ u in Ioi (0 : ℝ), F t u).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hre_sub : (ph t * ((∫ u in Ioi (0 : ℝ), F t u) -
      ((Real.sqrt (2 * Real.pi * r / c) / 2 : ℝ) : ℂ) *
        Complex.exp (((Real.pi / 4 - θ / 2 : ℝ) : ℂ) * Complex.I))).re =
      (ph t * ∫ u in Ioi (0 : ℝ), F t u).re -
        (Real.sqrt (2 * Real.pi * r / c) / 2) *
          Real.cos (((t : ℝ) + 1 / 2) * θ - Real.pi / 4 - (n : ℝ) * Real.pi / 2) := by
    rw [mul_sub, Complex.sub_re]
    congr 1
    have hph2 : ph t * (((Real.sqrt (2 * Real.pi * r / c) / 2 : ℝ) : ℂ) *
        Complex.exp (((Real.pi / 4 - θ / 2 : ℝ) : ℂ) * Complex.I)) =
        ((Real.sqrt (2 * Real.pi * r / c) / 2 : ℝ) : ℂ) *
          Complex.exp (((-(((t : ℝ) + 1 / 2) * θ - Real.pi / 4 - (n : ℝ) * Real.pi / 2) : ℝ) : ℂ) *
            Complex.I) := by
      dsimp [ph]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hph2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero]
    congr 1
    rw [Real.cos_neg]
  have hamp : ((2 : ℝ) * ((r ^ t * (Real.sqrt t)⁻¹) *
      (Real.sqrt (2 * Real.pi * r / c) / 2)) / Real.pi) /
      ((Real.sqrt 2 / Real.sqrt (Real.pi * t * c)) *
        ((1 + c ^ 2) ^ ((t : ℝ) / 2 + 1 / 4))) = 1 := by
    have hrpow1 : (1 + c ^ 2) ^ ((t : ℝ) / 2 + 1 / 4) = r ^ t * Real.sqrt r := by
      rw [Real.rpow_add (by positivity),
        show (t : ℝ) / 2 = (1 / 2 : ℝ) * (t : ℝ) by ring,
        Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow, Real.rpow_natCast,
        show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num,
        Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hsqrt1 : Real.sqrt (2 * Real.pi * r / c) =
        Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt r / Real.sqrt c := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by norm_num)]
    have hsqrt2 : Real.sqrt (Real.pi * t * c) =
        Real.sqrt Real.pi * Real.sqrt t * Real.sqrt c := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul Real.pi_pos.le]
    have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    rw [hrpow1, hsqrt1, hsqrt2]
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hsr_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    have hsc_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [Real.pi_ne_zero, hr_ne, hsr_ne, hsc_ne, hspi_ne, hs2_ne, hsq.ne']
    exact hpi_sq
  rw [hhalf_eq, hre_mul, hre_sub, ← Complex.ofReal_mul]
  simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    ← Complex.ofReal_sub]
  refine congrArg Complex.ofReal ?_
  have hA_ne : Real.sqrt (2 * Real.pi * r / c) / 2 ≠ 0 := by positivity
  have hB_ne : (Real.sqrt 2 / Real.sqrt (Real.pi * t * c)) *
      ((1 + c ^ 2) ^ ((t : ℝ) / 2 + 1 / 4)) ≠ 0 := by positivity
  calc ((ph t * ∫ u in Ioi (0 : ℝ), F t u).re -
          (Real.sqrt (2 * Real.pi * r / c) / 2) *
            Real.cos (((t : ℝ) + 1 / 2) * θ - Real.pi / 4 - (n : ℝ) * Real.pi / 2)) *
        (Real.sqrt (2 * Real.pi * r / c) / 2)⁻¹
      = (ph t * ∫ u in Ioi (0 : ℝ), F t u).re *
          (Real.sqrt (2 * Real.pi * r / c) / 2)⁻¹ -
          Real.cos (((t : ℝ) + 1 / 2) * θ - Real.pi / 4 - (n : ℝ) * Real.pi / 2) := by
          field_simp [hA_ne]
    _ = (((2 : ℝ) * ((r ^ t * (Real.sqrt t)⁻¹) *
            (Real.sqrt (2 * Real.pi * r / c) / 2)) / Real.pi) /
          ((Real.sqrt 2 / Real.sqrt (Real.pi * t * c)) *
            ((1 + c ^ 2) ^ ((t : ℝ) / 2 + 1 / 4)))) *
          (ph t * ∫ u in Ioi (0 : ℝ), F t u).re *
          (Real.sqrt (2 * Real.pi * r / c) / 2)⁻¹ -
          Real.cos (((t : ℝ) + 1 / 2) * θ - Real.pi / 4 - (n : ℝ) * Real.pi / 2) := by
          rw [hamp, one_mul]
    _ = ((2 : ℝ) * ((r ^ t * (Real.sqrt t)⁻¹) *
            (ph t * ∫ u in Ioi (0 : ℝ), F t u).re)) /
          (Real.pi * ((Real.sqrt 2 / Real.sqrt (Real.pi * t * c)) *
            ((1 + c ^ 2) ^ ((t : ℝ) / 2 + 1 / 4)))) -
          Real.cos (((t : ℝ) + 1 / 2) * θ - Real.pi / 4 - (n : ℝ) * Real.pi / 2) := by
          field_simp [hA_ne, hB_ne, Real.pi_ne_zero]

/-- **Theorem 1.2 (`\eqref{asymp1}`)**: For fixed $n \in \mathbb{N}_0$ and
$c \in \mathbb{R} \setminus \{0\}$, with $\theta = \arccos((1 + c^2)^{-1/2}) \in (0, \pi/2)$,
as $t \to \infty$,
$$J_n^c(t) = (\mathrm{sgn}\, c)^n \sqrt{\frac{2}{\pi t |c|}} (1 + c^2)^{t/2 + 1/4}
  \left(\cos\!\left((t + \tfrac{1}{2})\theta - \frac{\pi}{4} - \frac{n\pi}{2}\right)
  + o(1)\right).$$ -/
theorem tendsto_discreteJ_atTop_time {c : ℝ} (hc : c ≠ 0) (n : ℕ) :
    let θ := Real.arccos ((1 + c ^ 2) ^ (-(1 / 2 : ℝ)))
    Tendsto (fun t : ℕ ↦
      discreteJ n c t /
        (((sign c : ℂ) ^ n) * (Real.sqrt 2 / Real.sqrt (Real.pi * t * |c|) : ℝ) *
          ((1 + c ^ 2) ^ ((t : ℝ) / 2 + 1 / 4) : ℝ)) -
        (Real.cos (((t : ℝ) + 1 / 2) * θ - Real.pi / 4 - (n : ℝ) * Real.pi / 2) : ℂ))
      atTop (𝓝 0) := by
  intro θ
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · have hpos : 0 < |c| := abs_pos.mpr hc
    have hsign : (sign c : ℂ) ^ n = (-1 : ℂ) ^ n := by rw [sign_neg hc_neg]; simp
    have hθ : Real.arccos ((1 + |c| ^ 2) ^ (-(1 / 2 : ℝ))) = θ := by
      dsimp [θ]; rw [sq_abs]
    refine ((tendsto_discreteJ_atTop_time_of_pos hpos n).congr fun t ↦ ?_)
    rw [hθ, abs_of_neg hc_neg, Complex.ofReal_neg, discreteJ_neg, hsign]
    have hpow_ne : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    congr 1
    field_simp [hpow_ne]
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  · exact absurd rfl hc
  · have hsign : (sign c : ℂ) ^ n = 1 := by rw [sign_pos hc_pos]; simp
    simpa [abs_of_pos hc_pos, hsign, θ] using tendsto_discreteJ_atTop_time_of_pos hc_pos n

end LargeTimeAsymptoticsJ

end Papers.arxiv_2306_14656
