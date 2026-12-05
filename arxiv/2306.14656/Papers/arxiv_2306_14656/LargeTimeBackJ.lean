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
public import Papers.arxiv_2306_14656.Defs
public import Papers.arxiv_2306_14656.IntegralRepr

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Large-Time Asymptotics for the Backward Discrete $J$-Bessel Function

Large-time ($t \to \infty$) oscillatory asymptotics for the backward discrete $J$-Bessel function
$\overline{J}_n^c(t)$ in *Discrete Bessel functions and discrete wave equation* (`arXiv:2306.14656`
by Amar Bašić, Lejla Smajlović, and Zenan Šabanac):

- `tendsto_backDiscreteJ_atTop_time`: **Theorem 1.2 (`\eqref{asymp2}`)** for
  $\overline{J}_n^c(t)$, $c \neq 0$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_14656

open Filter MeasureTheory Set SignType
open scoped Topology

section LargeTimeAsymptoticsBackJ

private lemma backDiscreteJ_neg (n : ℕ) (c : ℂ) (t : ℤ) :
    backDiscreteJ n (-c) t = (-1 : ℂ) ^ n * backDiscreteJ n c t := by
  rw [backDiscreteJ_def, backDiscreteJ_def, neg_div, neg_pow, neg_sq]
  ring

private lemma tendsto_inv_sqrt_natCast :
    Tendsto (fun t : ℕ ↦ (Real.sqrt t)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private lemma one_add_quad_le_pow {x : ℝ} (hx : 0 ≤ x) (t : ℕ) :
    1 + (t : ℝ) * x + ((t * (t - 1) : ℕ) : ℝ) / 2 * x ^ 2 ≤ (1 + x) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : 0 ≤ (t : ℝ) * x ^ 2 := by positivity
    have h2 : 0 ≤ ((t * (t - 1) : ℕ) : ℝ) / 2 * x ^ 3 := by positivity
    have hmul : (1 + (t : ℝ) * x + ((t * (t - 1) : ℕ) : ℝ) / 2 * x ^ 2) * (1 + x) ≤
        (1 + x) ^ (t + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by linarith)
    have hcomb : ((t : ℝ) + ((t * (t - 1) : ℕ) : ℝ) / 2) =
        (((t + 1) * t : ℕ) : ℝ) / 2 := by
      rcases t with _ | t
      · simp
      · have hsub' : (t + 1 - 1 : ℕ) = t := Nat.add_sub_cancel t 1
        rw [hsub']
        push_cast
        ring
    have hexpand : 1 + ((t + 1 : ℕ) : ℝ) * x + (((t + 1) * t : ℕ) : ℝ) / 2 * x ^ 2 ≤
        (1 + (t : ℝ) * x + ((t * (t - 1) : ℕ) : ℝ) / 2 * x ^ 2) * (1 + x) := by
      have h1' : (1 + (t : ℝ) * x + ((t * (t - 1) : ℕ) : ℝ) / 2 * x ^ 2) * (1 + x) =
          1 + ((t : ℝ) + 1) * x + ((t : ℝ) + ((t * (t - 1) : ℕ) : ℝ) / 2) * x ^ 2 +
            ((t * (t - 1) : ℕ) : ℝ) / 2 * x ^ 3 := by ring
      rw [h1', hcomb, Nat.cast_add, Nat.cast_one]
      linarith
    have hsub_t : t + 1 - 1 = t := Nat.add_sub_cancel t 1
    rw [hsub_t]
    exact hexpand.trans hmul

private lemma cos_and_sin_natCast_mul_pi_sub (n : ℕ) (α : ℝ) :
    Real.cos ((n : ℝ) * Real.pi - α) = (-1 : ℝ) ^ n * Real.cos α ∧
      Real.sin ((n : ℝ) * Real.pi - α) = -((-1 : ℝ) ^ n * Real.sin α) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_sub_right_comm,
      Real.cos_add_pi, Real.sin_add_pi, ih.1, ih.2, pow_succ]
    constructor <;> ring

private lemma integrableOn_Ioi_one_add_rpow_neg_half {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun u : ℝ ↦ (1 + α ^ 2 * u ^ 4 / 4) ^ (-(1 / 2 : ℝ))) (Ioi 0) := by
  have hcont : Continuous fun u : ℝ ↦ (1 + α ^ 2 * u ^ 4 / 4) ^ (-(1 / 2 : ℝ)) := by
    refine Continuous.rpow_const (by fun_prop) fun u ↦ Or.inl ?_
    have : 0 ≤ α ^ 2 * u ^ 4 / 4 := by positivity
    linarith
  have h1 : IntegrableOn (fun u : ℝ ↦ (1 + α ^ 2 * u ^ 4 / 4) ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
    hcont.integrableOn_Ioc
  have h2 : IntegrableOn (fun u : ℝ ↦ (1 + α ^ 2 * u ^ 4 / 4) ^ (-(1 / 2 : ℝ))) (Ioi 1) := by
    have hdom : IntegrableOn (fun u : ℝ ↦ (2 / α) * u ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul (2 / α)
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : (1 : ℝ) < u := hu
    have hu0 : (0 : ℝ) < u := zero_lt_one.trans hu1
    have hden_pos : 0 < 1 + α ^ 2 * u ^ 4 / 4 := by positivity
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hden_pos.le _)]
    have hlow : (α * u ^ 2 / 2) ^ 2 ≤ 1 + α ^ 2 * u ^ 4 / 4 := by
      have : (α * u ^ 2 / 2) ^ 2 = α ^ 2 * u ^ 4 / 4 := by ring
      linarith
    have hsq_pos : 0 < α * u ^ 2 / 2 := by positivity
    calc (1 + α ^ 2 * u ^ 4 / 4) ^ (-(1 / 2 : ℝ))
        ≤ ((α * u ^ 2 / 2) ^ 2) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hsq_pos) hlow (by norm_num)
      _ = (2 / α) * u ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast (α * u ^ 2 / 2) 2, ← Real.rpow_mul hsq_pos.le,
            show ((2 : ℕ) : ℝ) * (-(1 / 2 : ℝ)) = -1 by norm_num,
            Real.rpow_neg_one, Real.rpow_neg hu0.le,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [hα.ne', hu0.ne']
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h1.union h2

private noncomputable def sdPath (s φ : ℝ) : ℂ :=
  (φ : ℂ) - Complex.I * ((s * Real.sin φ : ℝ) : ℂ)

private lemma cos_sub_mul_I_real (x y : ℝ) :
    Complex.cos ((x : ℂ) - Complex.I * (y : ℂ)) =
      ((Real.cos x * Real.cosh y : ℝ) : ℂ) +
        ((Real.sin x * Real.sinh y : ℝ) : ℂ) * Complex.I := by
  rw [Complex.cos, Real.cosh_eq, Real.sinh_eq]
  have he1 : (((x : ℂ) - Complex.I * (y : ℂ)) * Complex.I) =
      (y : ℂ) + (x : ℂ) * Complex.I := by
    calc ((x : ℂ) - Complex.I * (y : ℂ)) * Complex.I
        = (x : ℂ) * Complex.I - Complex.I ^ 2 * (y : ℂ) := by ring
      _ = (y : ℂ) + (x : ℂ) * Complex.I := by rw [Complex.I_sq]; ring
  have he2 : (-((x : ℂ) - Complex.I * (y : ℂ)) * Complex.I) =
      ((-y : ℝ) : ℂ) + ((-x : ℝ) : ℂ) * Complex.I := by
    push_cast
    calc -((x : ℂ) - Complex.I * (y : ℂ)) * Complex.I
        = -(x : ℂ) * Complex.I + Complex.I ^ 2 * (y : ℂ) := by ring
      _ = -(y : ℂ) + -(x : ℂ) * Complex.I := by rw [Complex.I_sq]; ring
  rw [he1, he2, Complex.exp_add, Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  push_cast
  ring

private noncomputable def sdBase (c s φ : ℝ) : ℂ :=
  1 - Complex.I * (c : ℂ) * Complex.cos (sdPath s φ)

private lemma sdBase_eq (c s φ : ℝ) :
    sdBase c s φ =
      ((1 + c * Real.sin φ * Real.sinh (s * Real.sin φ) : ℝ) : ℂ) -
        ((c * Real.cos φ * Real.cosh (s * Real.sin φ) : ℝ) : ℂ) * Complex.I := by
  dsimp [sdBase, sdPath]
  rw [cos_sub_mul_I_real]
  simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
  calc 1 - Complex.I * (c : ℂ) *
        ((Real.cos φ : ℂ) * (Real.cosh (s * Real.sin φ) : ℂ) +
          (Real.sin φ : ℂ) * (Real.sinh (s * Real.sin φ) : ℂ) * Complex.I)
      = 1 - Complex.I ^ 2 * ((c : ℂ) * (Real.sin φ : ℂ) * (Real.sinh (s * Real.sin φ) : ℂ)) -
          ((c : ℂ) * (Real.cos φ : ℂ) * (Real.cosh (s * Real.sin φ) : ℂ)) * Complex.I := by ring
    _ = 1 + (c : ℂ) * (Real.sin φ : ℂ) * (Real.sinh (s * Real.sin φ) : ℂ) -
          ((c : ℂ) * (Real.cos φ : ℂ) * (Real.cosh (s * Real.sin φ) : ℂ)) * Complex.I := by
        rw [Complex.I_sq]; ring

private lemma mul_sinh_mul_nonneg {s x : ℝ} (hs : 0 ≤ s) : 0 ≤ x * Real.sinh (s * x) := by
  rcases le_total 0 x with hx | hx
  · have hsx : 0 ≤ s * x := mul_nonneg hs hx
    have hsinh : 0 ≤ Real.sinh (s * x) := by
      rw [Real.sinh_eq]
      linarith [Real.one_le_exp hsx, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hsx)]
    exact mul_nonneg hx hsinh
  · have hsx : s * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs hx
    have hsinh : Real.sinh (s * x) ≤ 0 := by
      rw [Real.sinh_eq]
      linarith [Real.exp_le_one_iff.mpr hsx, Real.one_le_exp (neg_nonneg.mpr hsx)]
    exact mul_nonneg_of_nonpos_of_nonpos hx hsinh

private lemma sdBase_re_ge_one {c s φ : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    1 ≤ (sdBase c s φ).re := by
  rw [sdBase_eq]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero]
  have hmul : 0 ≤ c * (Real.sin φ * Real.sinh (s * Real.sin φ)) :=
    mul_nonneg hc.le (mul_sinh_mul_nonneg hs)
  linarith

private lemma sdBase_ne_zero {c s φ : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    sdBase c s φ ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  rw [Complex.zero_re] at hre
  linarith [sdBase_re_ge_one (φ := φ) hc hs]

private lemma sdContour_eq {c : ℝ} (hc : 0 < c) (n t : ℕ) :
    ∫ φ in (0 : ℝ)..Real.pi,
        (Real.cos ((n : ℝ) * φ) : ℂ) * (1 - Complex.I * (c : ℂ) * (Real.cos φ : ℂ)) ^ (-(t : ℤ)) =
      ∫ φ in (0 : ℝ)..Real.pi,
        Complex.cos ((n : ℂ) * sdPath c φ) * (sdBase c c φ) ^ (-(t : ℤ)) *
          (1 - Complex.I * (c : ℂ) * (Real.cos φ : ℂ)) := by
  let g : ℂ → ℂ := fun z ↦
    Complex.cos ((n : ℂ) * z) * (1 - Complex.I * (c : ℂ) * Complex.cos z) ^ (-(t : ℤ))
  let g' : ℂ → ℂ := fun z ↦
    (-Complex.sin ((n : ℂ) * z) * (n : ℂ)) *
        (1 - Complex.I * (c : ℂ) * Complex.cos z) ^ (-(t : ℤ)) +
      Complex.cos ((n : ℂ) * z) *
        (((-(t : ℤ) : ℂ) * (1 - Complex.I * (c : ℂ) * Complex.cos z) ^ (-(t : ℤ) - 1)) *
          (Complex.I * (c : ℂ) * Complex.sin z))
  have hg_deriv : ∀ z : ℂ, 1 - Complex.I * (c : ℂ) * Complex.cos z ≠ 0 → HasDerivAt g (g' z) z := by
    intro z hz
    have h1 : HasDerivAt (fun w : ℂ ↦ Complex.cos ((n : ℂ) * w))
        (-Complex.sin ((n : ℂ) * z) * (n : ℂ)) z := by
      convert (Complex.hasDerivAt_cos ((n : ℂ) * z)).comp z ((hasDerivAt_id z).const_mul (n : ℂ))
        using 1
      · rfl
      · ring
    have h2_in : HasDerivAt (fun w : ℂ ↦ 1 - Complex.I * (c : ℂ) * Complex.cos w)
        (Complex.I * (c : ℂ) * Complex.sin z) z := by
      convert ((Complex.hasDerivAt_cos z).const_mul (Complex.I * (c : ℂ))).const_sub 1 using 1
      ring
    have h2 : HasDerivAt (fun w : ℂ ↦ (1 - Complex.I * (c : ℂ) * Complex.cos w) ^ (-(t : ℤ)))
        (((-(t : ℤ) : ℂ) * (1 - Complex.I * (c : ℂ) * Complex.cos z) ^ (-(t : ℤ) - 1)) *
          (Complex.I * (c : ℂ) * Complex.sin z)) z := by
      have h2_inv := (h2_in.pow t).inv (pow_ne_zero t hz)
      convert h2_inv using 1
      · ext w; simp [zpow_neg, zpow_natCast]
      · simp only [Pi.pow_apply]
        rcases eq_or_ne t 0 with rfl | ht0
        · simp
        · have ht_ge : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
          have hpow1 : (1 - Complex.I * (c : ℂ) * Complex.cos z) ^ t =
              (1 - Complex.I * (c : ℂ) * Complex.cos z) ^ (t - 1) *
                (1 - Complex.I * (c : ℂ) * Complex.cos z) := by
            conv_lhs => rw [← Nat.sub_add_cancel ht_ge, pow_succ]
          have hpow2 : (1 - Complex.I * (c : ℂ) * Complex.cos z) ^ (-(t : ℤ) - 1) =
              ((1 - Complex.I * (c : ℂ) * Complex.cos z) ^ (t + 1))⁻¹ := by
            rw [show -(t : ℤ) - 1 = -((t + 1 : ℕ) : ℤ) by push_cast; ring,
              zpow_neg, zpow_natCast]
          have hpow3 : (1 - Complex.I * (c : ℂ) * Complex.cos z) ^ (t + 1) =
              (1 - Complex.I * (c : ℂ) * Complex.cos z) ^ t *
                (1 - Complex.I * (c : ℂ) * Complex.cos z) := pow_succ _ _
          rw [hpow2, hpow3, hpow1]
          have hp_ne : (1 - Complex.I * (c : ℂ) * Complex.cos z) ^ (t - 1) ≠ 0 :=
            pow_ne_zero _ hz
          push_cast
          field_simp [hz, hp_ne]
    exact h1.mul h2
  let D : ℝ × ℝ → ℂ := fun p ↦
    g' (sdPath p.1 p.2) * (-Complex.I * (Real.sin p.2 : ℂ)) *
        (1 - Complex.I * (p.1 : ℂ) * (Real.cos p.2 : ℂ)) +
      g (sdPath p.1 p.2) * (-Complex.I * (Real.cos p.2 : ℂ))
  have hD_cont : ContinuousOn D (Icc (0 : ℝ) c ×ˢ Icc (0 : ℝ) Real.pi) := by
    have hpath : Continuous fun p : ℝ × ℝ ↦ sdPath p.1 p.2 := by
      dsimp [sdPath]; fun_prop
    have hbase : Continuous fun p : ℝ × ℝ ↦
        1 - Complex.I * (c : ℂ) * Complex.cos (sdPath p.1 p.2) := by
      fun_prop
    have hbase_ne : ∀ p ∈ Icc (0 : ℝ) c ×ˢ Icc (0 : ℝ) Real.pi,
        1 - Complex.I * (c : ℂ) * Complex.cos (sdPath p.1 p.2) ≠ 0 :=
      fun p hp ↦ sdBase_ne_zero hc hp.1.1
    have hzpow1 : ContinuousOn
        (fun p : ℝ × ℝ ↦ (1 - Complex.I * (c : ℂ) * Complex.cos (sdPath p.1 p.2)) ^ (-(t : ℤ)))
        (Icc (0 : ℝ) c ×ˢ Icc (0 : ℝ) Real.pi) :=
      hbase.continuousOn.zpow₀ _ fun p hp ↦ Or.inl (hbase_ne p hp)
    have hzpow2 : ContinuousOn
        (fun p : ℝ × ℝ ↦
          (1 - Complex.I * (c : ℂ) * Complex.cos (sdPath p.1 p.2)) ^ (-(t : ℤ) - 1))
        (Icc (0 : ℝ) c ×ˢ Icc (0 : ℝ) Real.pi) :=
      hbase.continuousOn.zpow₀ _ fun p hp ↦ Or.inl (hbase_ne p hp)
    have hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g (sdPath p.1 p.2))
        (Icc (0 : ℝ) c ×ˢ Icc (0 : ℝ) Real.pi) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.cos ((n : ℂ) * sdPath p.1 p.2)).continuousOn.mul hzpow1
    have hg'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g' (sdPath p.1 p.2))
        (Icc (0 : ℝ) c ×ˢ Icc (0 : ℝ) Real.pi) := by
      dsimp [g']
      refine ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
          -Complex.sin ((n : ℂ) * sdPath p.1 p.2) * (n : ℂ)).continuousOn.mul hzpow1).add ?_
      refine (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.cos ((n : ℂ) * sdPath p.1 p.2)).continuousOn.mul ?_
      refine (continuous_const.continuousOn.mul hzpow2).mul ?_
      exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.I * (c : ℂ) * Complex.sin (sdPath p.1 p.2)).continuousOn
    dsimp [D]
    refine ((hg'_cont.mul (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        -Complex.I * (Real.sin p.2 : ℂ)).continuousOn).mul
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        1 - Complex.I * (p.1 : ℂ) * (Real.cos p.2 : ℂ)).continuousOn).add ?_
    exact hg_cont.mul (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      -Complex.I * (Real.cos p.2 : ℂ)).continuousOn
  have hswap : ∫ φ in (0 : ℝ)..Real.pi, ∫ s in (0 : ℝ)..c, D (s, φ) =
      ∫ s in (0 : ℝ)..c, ∫ φ in (0 : ℝ)..Real.pi, D (s, φ) := by
    have hint : Integrable (Function.uncurry fun φ s ↦ D (s, φ))
        ((volume.restrict (uIoc 0 Real.pi)).prod (volume.restrict (uIoc 0 c))) := by
      have hcont' : ContinuousOn (Function.uncurry fun φ s ↦ D (s, φ))
          (Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) c) :=
        hD_cont.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
      have hcomp_int : IntegrableOn (Function.uncurry fun φ s ↦ D (s, φ))
          (Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) c) :=
        hcont'.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have hsub_prod : uIoc (0 : ℝ) Real.pi ×ˢ uIoc (0 : ℝ) c ⊆
          Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) c := by
        rw [uIoc_of_le Real.pi_pos.le, uIoc_of_le hc.le]
        exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
      have hprod_eq : (volume.restrict (uIoc 0 Real.pi)).prod (volume.restrict (uIoc 0 c)) =
          (volume : Measure (ℝ × ℝ)).restrict (uIoc 0 Real.pi ×ˢ uIoc 0 c) := by
        rw [Measure.volume_eq_prod, Measure.prod_restrict]
      rw [hprod_eq]
      exact hcomp_int.mono_set hsub_prod
    have hsw := intervalIntegral_integral_swap hint
    simpa only [uIoc_of_le hc.le, intervalIntegral.integral_of_le hc.le] using hsw
  have hof : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := fun x ↦ by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp only [Complex.real_smul, Complex.ofReal_add, add_sub_cancel_left, Complex.ofReal_inv]
    field_simp [htc]
  have hs_ftc : ∀ φ ∈ uIcc (0 : ℝ) Real.pi, ∫ s in (0 : ℝ)..c, D (s, φ) =
      g (sdPath c φ) * (1 - Complex.I * (c : ℂ) * (Real.cos φ : ℂ)) - g (sdPath 0 φ) := by
    intro φ hφ
    have hφ' : φ ∈ Icc (0 : ℝ) Real.pi := uIcc_of_le Real.pi_pos.le ▸ hφ
    have hderiv : ∀ s ∈ uIcc 0 c,
        HasDerivAt (fun s' : ℝ ↦ g (sdPath s' φ) * (1 - Complex.I * (s' : ℂ) * (Real.cos φ : ℂ)))
          (D (s, φ)) s := by
      intro s hs
      have hs0 : 0 ≤ s := (uIcc_of_le hc.le ▸ hs).1
      have hof_s : HasDerivAt (fun s' : ℝ ↦ (s' : ℂ)) 1 s := hof s
      have hpath_s : HasDerivAt (fun s' : ℝ ↦ sdPath s' φ) (-Complex.I * (Real.sin φ : ℂ)) s := by
        convert ((hof_s.mul_const (Real.sin φ : ℂ)).const_mul Complex.I).const_sub (φ : ℂ) using 1
        · ext s'; dsimp [sdPath]; push_cast; ring
        · simp
      have hjac_s : HasDerivAt (fun s' : ℝ ↦ 1 - Complex.I * (s' : ℂ) * (Real.cos φ : ℂ))
          (-Complex.I * (Real.cos φ : ℂ)) s := by
        convert ((hof_s.const_mul Complex.I).mul_const (Real.cos φ : ℂ)).const_sub 1 using 1
        simp
      have hg_s := (hg_deriv (sdPath s φ) (sdBase_ne_zero hc hs0)).scomp s hpath_s
      rw [smul_eq_mul] at hg_s
      convert hg_s.mul hjac_s using 1
      · ext s'; rfl
      · dsimp [D, Function.comp]; ring_nf
    have hint_s : IntervalIntegrable (fun s ↦ D (s, φ)) volume 0 c := by
      have hcont_s : ContinuousOn (fun s ↦ D (s, φ)) (Icc 0 c) :=
        hD_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, hφ'⟩
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le]
      exact (hcont_s.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_s]
    simp [sdPath]
  have hφ_ftc : ∀ s ∈ uIcc 0 c, ∫ φ in (0 : ℝ)..Real.pi, D (s, φ) = 0 := by
    intro s hs
    have hs' : s ∈ Icc 0 c := uIcc_of_le hc.le ▸ hs
    have hs0 : 0 ≤ s := hs'.1
    have hderiv : ∀ φ ∈ uIcc 0 Real.pi,
        HasDerivAt (fun φ' : ℝ ↦ g (sdPath s φ') * (-Complex.I * (Real.sin φ' : ℂ)))
          (D (s, φ)) φ := by
      intro φ _
      have hsin_c : HasDerivAt (fun φ' : ℝ ↦ (Real.sin φ' : ℂ)) (Real.cos φ : ℂ) φ := by
        have hs' := (hof (Real.sin φ)).scomp φ (Real.hasDerivAt_sin φ)
        rw [Complex.real_smul, mul_one] at hs'
        exact hs'
      have hof_φ : HasDerivAt (fun φ' : ℝ ↦ (φ' : ℂ)) 1 φ := hof φ
      have hpath_φ : HasDerivAt (fun φ' : ℝ ↦ sdPath s φ')
          (1 - Complex.I * (s : ℂ) * (Real.cos φ : ℂ)) φ := by
        convert hof_φ.sub ((hsin_c.const_mul (s : ℂ)).const_mul Complex.I) using 1
        · ext φ'; dsimp [sdPath]; push_cast; ring
        · ring
      have hjac_φ : HasDerivAt (fun φ' : ℝ ↦ -Complex.I * (Real.sin φ' : ℂ))
          (-Complex.I * (Real.cos φ : ℂ)) φ :=
        hsin_c.const_mul (-Complex.I)
      have hg_φ := (hg_deriv (sdPath s φ) (sdBase_ne_zero hc hs0)).scomp φ hpath_φ
      rw [smul_eq_mul] at hg_φ
      convert hg_φ.mul hjac_φ using 1
      · ext φ'; rfl
      · dsimp [D, Function.comp]; ring_nf
    have hint_φ : IntervalIntegrable (fun φ ↦ D (s, φ)) volume 0 Real.pi := by
      have hcont_φ : ContinuousOn (fun φ ↦ D (s, φ)) (Icc 0 Real.pi) :=
        hD_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun φ hφ ↦ ⟨hs', hφ⟩
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
      exact (hcont_φ.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_φ]
    simp
  have hzero : ∫ φ in (0 : ℝ)..Real.pi,
      (g (sdPath c φ) * (1 - Complex.I * (c : ℂ) * (Real.cos φ : ℂ)) - g (sdPath 0 φ)) = 0 := by
    rw [← intervalIntegral.integral_congr hs_ftc, hswap,
      intervalIntegral.integral_congr hφ_ftc, intervalIntegral.integral_zero]
  have hint_c : IntervalIntegrable
      (fun φ ↦ g (sdPath c φ) * (1 - Complex.I * (c : ℂ) * (Real.cos φ : ℂ))) volume 0 Real.pi := by
    have hpath_c : Continuous fun φ : ℝ ↦ sdPath c φ := by dsimp [sdPath]; fun_prop
    have hcont : Continuous
        fun φ ↦ g (sdPath c φ) * (1 - Complex.I * (c : ℂ) * (Real.cos φ : ℂ)) := by
      refine Continuous.mul (Continuous.mul (by fun_prop) (Continuous.zpow₀ (by
        fun_prop) _ fun φ ↦ Or.inl (sdBase_ne_zero hc hc.le))) (by fun_prop)
    exact hcont.intervalIntegrable 0 Real.pi
  have hint_0 : IntervalIntegrable (fun φ ↦ g (sdPath 0 φ)) volume 0 Real.pi := by
    have hpath_0 : Continuous fun φ : ℝ ↦ sdPath 0 φ := by dsimp [sdPath]; fun_prop
    have hcont : Continuous fun φ ↦ g (sdPath 0 φ) := by
      refine Continuous.mul (by fun_prop) (Continuous.zpow₀ (by
        fun_prop) _ fun φ ↦ Or.inl (sdBase_ne_zero hc le_rfl))
    exact hcont.intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_sub hint_c hint_0, sub_eq_zero] at hzero
  have hL : ∫ φ in (0 : ℝ)..Real.pi,
      (Real.cos ((n : ℝ) * φ) : ℂ) * (1 - Complex.I * (c : ℂ) * (Real.cos φ : ℂ)) ^ (-(t : ℤ)) =
      ∫ φ in (0 : ℝ)..Real.pi, g (sdPath 0 φ) :=
    intervalIntegral.integral_congr fun φ _ ↦ by
      dsimp [g, sdPath]; simp [Complex.ofReal_cos]
  have hR : ∫ φ in (0 : ℝ)..Real.pi,
      Complex.cos ((n : ℂ) * sdPath c φ) * (sdBase c c φ) ^ (-(t : ℤ)) *
        (1 - Complex.I * (c : ℂ) * (Real.cos φ : ℂ)) =
      ∫ φ in (0 : ℝ)..Real.pi,
        g (sdPath c φ) * (1 - Complex.I * (c : ℂ) * (Real.cos φ : ℂ)) :=
    intervalIntegral.integral_congr fun φ _ ↦ rfl
  rw [hL, hR, hzero]

private lemma sd_fullIntegral_eq_two_re {c : ℝ} (hc : 0 < c) (n t : ℕ) :
    ((-1 : ℂ) * Complex.I) ^ n *
        ∫ φ in (0 : ℝ)..Real.pi,
          Complex.cos ((n : ℂ) * sdPath c φ) * (sdBase c c φ) ^ (-(t : ℤ)) *
            (1 - Complex.I * (c : ℂ) * (Real.cos φ : ℂ)) =
      2 * (((((-1 : ℂ) * Complex.I) ^ n *
        ∫ ψ in (0 : ℝ)..(Real.pi / 2),
          Complex.cos ((n : ℂ) * sdPath c ψ) * (sdBase c c ψ) ^ (-(t : ℤ)) *
            (1 - Complex.I * (c : ℂ) * (Real.cos ψ : ℂ))).re : ℝ) : ℂ) := by
  let h : ℝ → ℂ := fun φ ↦
    Complex.cos ((n : ℂ) * sdPath c φ) * (sdBase c c φ) ^ (-(t : ℤ)) *
      (1 - Complex.I * (c : ℂ) * (Real.cos φ : ℂ))
  have hh_cont : Continuous h := by
    have hpath_c : Continuous fun φ : ℝ ↦ sdPath c φ := by dsimp [sdPath]; fun_prop
    have hbase_c : Continuous fun φ : ℝ ↦ sdBase c c φ := by dsimp [sdBase, sdPath]; fun_prop
    refine Continuous.mul (Continuous.mul (by fun_prop)
      (Continuous.zpow₀ hbase_c _ fun φ ↦ Or.inl (sdBase_ne_zero hc hc.le))) (by fun_prop)
  have hsplit : ∫ φ in (0 : ℝ)..Real.pi, h φ =
      (∫ φ in (0 : ℝ)..(Real.pi / 2), h φ) + (∫ φ in (Real.pi / 2)..Real.pi, h φ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable 0 (Real.pi / 2))
      (hh_cont.intervalIntegrable (Real.pi / 2) Real.pi)).symm
  have hsub : ∫ φ in (Real.pi / 2)..Real.pi, h φ =
      ∫ ψ in (0 : ℝ)..(Real.pi / 2), h (Real.pi - ψ) := by
    have h' := intervalIntegral.integral_comp_sub_left (f := h)
      (a := 0) (b := Real.pi / 2) (d := Real.pi)
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h'
    exact h'.symm
  have hconj_pt : ∀ ψ : ℝ,
      ((-1 : ℂ) * Complex.I) ^ n * h (Real.pi - ψ) =
        star (((-1 : ℂ) * Complex.I) ^ n * h ψ) := by
    intro ψ
    dsimp [h]
    have hcos_sub : Complex.cos ((n : ℂ) * sdPath c (Real.pi - ψ)) =
        (-1 : ℂ) ^ n * star (Complex.cos ((n : ℂ) * sdPath c ψ)) := by
      have harg1 : (n : ℂ) * sdPath c (Real.pi - ψ) =
          (((n : ℝ) * (Real.pi - ψ) : ℝ) : ℂ) -
            Complex.I * (((n : ℝ) * (c * Real.sin ψ) : ℝ) : ℂ) := by
        dsimp [sdPath]; rw [Real.sin_pi_sub]; push_cast; ring
      have harg2 : (n : ℂ) * sdPath c ψ =
          (((n : ℝ) * ψ : ℝ) : ℂ) -
            Complex.I * (((n : ℝ) * (c * Real.sin ψ) : ℝ) : ℂ) := by
        dsimp [sdPath]; push_cast; ring
      rw [harg1, harg2, cos_sub_mul_I_real, cos_sub_mul_I_real]
      have hcs := cos_and_sin_natCast_mul_pi_sub n ((n : ℝ) * ψ)
      rw [show (n : ℝ) * (Real.pi - ψ) = (n : ℝ) * Real.pi - (n : ℝ) * ψ by ring, hcs.1, hcs.2]
      rw [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        Complex.conj_I]
      push_cast
      ring
    have hbase_sub : sdBase c c (Real.pi - ψ) = star (sdBase c c ψ) := by
      rw [sdBase_eq, sdBase_eq, Real.sin_pi_sub, Real.cos_pi_sub, Complex.star_def, map_sub,
        map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    have hjac_sub : 1 - Complex.I * (c : ℂ) * (Real.cos (Real.pi - ψ) : ℂ) =
        star (1 - Complex.I * (c : ℂ) * (Real.cos ψ : ℂ)) := by
      rw [Real.cos_pi_sub, Complex.ofReal_neg, star_sub, star_one, star_mul, star_mul,
        Complex.star_def, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
      ring
    rw [hcos_sub, hbase_sub, hjac_sub, ← Complex.star_def, star_mul, star_pow, star_mul,
      star_mul, star_zpow₀, Complex.star_def, map_mul, map_neg, map_one, Complex.conj_I]
    have hpow_conj : ((-1 : ℂ) * -Complex.I) ^ n =
        ((-1 : ℂ) * Complex.I) ^ n * (-1 : ℂ) ^ n := by
      rw [show (-1 : ℂ) * -Complex.I = ((-1 : ℂ) * Complex.I) * (-1 : ℂ) by ring, mul_pow]
    rw [hpow_conj]
    ring
  have hconj_int : ((-1 : ℂ) * Complex.I) ^ n * ∫ ψ in (0 : ℝ)..(Real.pi / 2), h (Real.pi - ψ) =
      star (((-1 : ℂ) * Complex.I) ^ n * ∫ ψ in (0 : ℝ)..(Real.pi / 2), h ψ) := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr fun ψ _ ↦ hconj_pt ψ,
      ← intervalIntegral.integral_const_mul]
    exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm
      ((hh_cont.const_mul (((-1 : ℂ) * Complex.I) ^ n)).intervalIntegrable 0 (Real.pi / 2))
  set I : ℂ := ∫ ψ in (0 : ℝ)..(Real.pi / 2), h ψ
  rw [hsplit, mul_add, hsub, hconj_int, Complex.star_def, Complex.add_conj]
  push_cast
  ring

private noncomputable def sdOsc (c ψ : ℝ) : ℂ :=
  sdBase c c ψ / (1 - Complex.I * (c : ℂ))

private lemma one_sub_I_mul_sdOsc (c ψ : ℝ) :
    (1 - Complex.I * (c : ℂ)) * sdOsc c ψ = sdBase c c ψ := by
  have hne : (1 - Complex.I * (c : ℂ)) ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; simp at hre
  exact mul_div_cancel₀ _ hne

private lemma normSq_sdOsc_ge {c ψ : ℝ} (hc : 0 < c) (hψ0 : 0 ≤ ψ) (hψπ : ψ ≤ Real.pi / 2) :
    1 + (c ^ 4 / (4 * (1 + c ^ 2))) * Real.sin ψ ^ 2 ≤ Complex.normSq (sdOsc c ψ) := by
  set y : ℝ := c * Real.sin ψ
  have hsin0 : 0 ≤ Real.sin ψ := Real.sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith [Real.pi_pos])
  have hy0 : 0 ≤ y := mul_nonneg hc.le hsin0
  have hy_sinh : y / 2 ≤ Real.sinh y := by
    rw [Real.sinh_eq]
    have he2 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy0)
    linarith [Real.add_one_le_exp y]
  have hbase_nsq : Complex.normSq (sdBase c c ψ) =
      (1 + y * Real.sinh y) ^ 2 + (c * Real.cos ψ * Real.cosh y) ^ 2 := by
    rw [sdBase_eq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero,
      Complex.sub_im, Complex.ofReal_im, Complex.mul_im, mul_one, add_zero, zero_sub]
    dsimp [y]
    ring
  have hbase_ge : 1 + c ^ 2 + (c ^ 4 / 4) * Real.sin ψ ^ 2 ≤ Complex.normSq (sdBase c c ψ) := by
    rw [hbase_nsq]
    have h1 : (1 + y * (y / 2)) ^ 2 ≤ (1 + y * Real.sinh y) ^ 2 := by
      have hle : 1 + y * (y / 2) ≤ 1 + y * Real.sinh y := by nlinarith
      nlinarith
    have h2 : c ^ 2 * (1 - Real.sin ψ ^ 2) * (1 + (y / 2) ^ 2) ≤
        (c * Real.cos ψ * Real.cosh y) ^ 2 := by
      have hcosh : 1 + (y / 2) ^ 2 ≤ Real.cosh y ^ 2 := by
        rw [Real.cosh_sq]
        nlinarith [sq_nonneg (y / 2)]
      have hcos : Real.cos ψ ^ 2 = 1 - Real.sin ψ ^ 2 := Real.cos_sq' ψ
      calc c ^ 2 * (1 - Real.sin ψ ^ 2) * (1 + (y / 2) ^ 2)
          = (c ^ 2 * Real.cos ψ ^ 2) * (1 + (y / 2) ^ 2) := by rw [hcos]
        _ ≤ (c ^ 2 * Real.cos ψ ^ 2) * Real.cosh y ^ 2 :=
            mul_le_mul_of_nonneg_left hcosh (by positivity)
        _ = (c * Real.cos ψ * Real.cosh y) ^ 2 := by ring
    have hpoly : (1 + y * (y / 2)) ^ 2 + c ^ 2 * (1 - Real.sin ψ ^ 2) * (1 + (y / 2) ^ 2) =
        1 + c ^ 2 + (c ^ 4 / 4) * Real.sin ψ ^ 2 := by
      dsimp [y]; ring
    linarith
  have hfac : Complex.normSq (1 - Complex.I * (c : ℂ)) = 1 + c ^ 2 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_im, Complex.one_im, Complex.mul_im]
    ring
  dsimp [sdOsc]
  rw [map_div₀, hfac, le_div_iff₀ (by positivity)]
  have hmul_eq : (1 + (c ^ 4 / (4 * (1 + c ^ 2))) * Real.sin ψ ^ 2) * (1 + c ^ 2) =
      1 + c ^ 2 + (c ^ 4 / 4) * Real.sin ψ ^ 2 := by
    have hden : 1 + c ^ 2 ≠ 0 := (by positivity : 0 < 1 + c ^ 2).ne'
    field_simp [hden]
  linarith

private lemma norm_sdOsc_zpow_neg_le {c u : ℝ} {t : ℕ} (hc : 0 < c) (ht : 2 ≤ t)
    (huπ : u ≤ (Real.pi / 2) * Real.sqrt t) (hu0 : 0 < u) :
    ‖(sdOsc c (u / Real.sqrt t)) ^ (-(t : ℤ))‖ ≤
      (1 + (4 * (c ^ 4 / (4 * (1 + c ^ 2))) / Real.pi ^ 2) ^ 2 * u ^ 4 / 4) ^ (-(1 / 2 : ℝ)) := by
  set σ : ℝ := c ^ 4 / (4 * (1 + c ^ 2))
  set α : ℝ := 4 * σ / Real.pi ^ 2
  have hσ : 0 < σ := by positivity
  have hα : 0 < α := by positivity
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsq2 : Real.sqrt t ^ 2 = (t : ℝ) := Real.sq_sqrt (Nat.cast_nonneg t)
  have hψ0 : 0 ≤ u / Real.sqrt t := by positivity
  have hψπ : u / Real.sqrt t ≤ Real.pi / 2 := (div_le_iff₀ hsq).mpr huπ
  have hjordan : 2 / Real.pi * (u / Real.sqrt t) ≤ Real.sin (u / Real.sqrt t) :=
    Real.mul_le_sin hψ0 hψπ
  have hsin_sq : 4 * u ^ 2 / (Real.pi ^ 2 * (t : ℝ)) ≤ Real.sin (u / Real.sqrt t) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hjordan 2
    calc 4 * u ^ 2 / (Real.pi ^ 2 * (t : ℝ)) = (2 / Real.pi * (u / Real.sqrt t)) ^ 2 := by
          rw [mul_pow, div_pow, div_pow, hsq2]; ring
      _ ≤ Real.sin (u / Real.sqrt t) ^ 2 := h
  have hnsq_ge : 1 + α * u ^ 2 / (t : ℝ) ≤ Complex.normSq (sdOsc c (u / Real.sqrt t)) := by
    have h1 := normSq_sdOsc_ge hc hψ0 hψπ
    have heq : σ * (4 * u ^ 2 / (Real.pi ^ 2 * (t : ℝ))) = α * u ^ 2 / (t : ℝ) := by
      dsimp [α]; ring
    nlinarith
  have hpow_ge : 1 + α ^ 2 * u ^ 4 / 4 ≤ (Complex.normSq (sdOsc c (u / Real.sqrt t))) ^ t := by
    have hbase_pos : 0 < 1 + α * u ^ 2 / (t : ℝ) := by positivity
    have h1 := one_add_quad_le_pow (by positivity : 0 ≤ α * u ^ 2 / (t : ℝ)) t
    have h2 : (1 + α * u ^ 2 / (t : ℝ)) ^ t ≤ (Complex.normSq (sdOsc c (u / Real.sqrt t))) ^ t :=
      pow_le_pow_left₀ hbase_pos.le hnsq_ge t
    have ht_ge : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have ht_sub : ((t * (t - 1) : ℕ) : ℝ) = (t : ℝ) * ((t : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hquad : α ^ 2 * u ^ 4 / 4 ≤
        ((t * (t - 1) : ℕ) : ℝ) / 2 * (α * u ^ 2 / (t : ℝ)) ^ 2 := by
      rw [ht_sub]
      have ht0 : (t : ℝ) ≠ 0 := by linarith
      have hsimp : (t : ℝ) * ((t : ℝ) - 1) / 2 * (α * u ^ 2 / (t : ℝ)) ^ 2 =
          (((t : ℝ) - 1) / (2 * (t : ℝ))) * (α ^ 2 * u ^ 4) := by
        field_simp [ht0]
      rw [hsimp]
      have hfrac : (1 / 4 : ℝ) ≤ ((t : ℝ) - 1) / (2 * (t : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      have hmul4 : (1 / 4 : ℝ) * (α ^ 2 * u ^ 4) ≤
          (((t : ℝ) - 1) / (2 * (t : ℝ))) * (α ^ 2 * u ^ 4) :=
        mul_le_mul_of_nonneg_right hfrac (by positivity)
      linarith
    have hlin_nonneg : 0 ≤ (t : ℝ) * (α * u ^ 2 / (t : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg t) (div_nonneg (mul_nonneg hα.le (sq_nonneg u))
        (Nat.cast_nonneg t))
    linarith
  have hnorm_sq : ‖(sdOsc c (u / Real.sqrt t)) ^ (-(t : ℤ))‖ ^ 2 =
      ((Complex.normSq (sdOsc c (u / Real.sqrt t))) ^ t)⁻¹ := by
    rw [norm_zpow, zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm t 2, pow_mul,
      ← Complex.normSq_eq_norm_sq]
  have hden_pos : 0 < 1 + α ^ 2 * u ^ 4 / 4 := by
    have : 0 ≤ α ^ 2 * u ^ 4 / 4 := by positivity
    linarith
  have hsqrt_le : ‖(sdOsc c (u / Real.sqrt t)) ^ (-(t : ℤ))‖ ≤
      Real.sqrt ((1 + α ^ 2 * u ^ 4 / 4)⁻¹) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
    exact Real.sqrt_le_sqrt (inv_anti₀ hden_pos hpow_ge)
  calc ‖(sdOsc c (u / Real.sqrt t)) ^ (-(t : ℤ))‖
      ≤ Real.sqrt ((1 + α ^ 2 * u ^ 4 / 4)⁻¹) := hsqrt_le
    _ = (1 + α ^ 2 * u ^ 4 / 4) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.inv_rpow hden_pos.le, Real.rpow_neg hden_pos.le]

private lemma one_sub_cos_eq_two_sin_sq_half (w : ℂ) :
    1 - Complex.cos w = 2 * Complex.sin (w / 2) ^ 2 := by
  rw [Complex.cos, Complex.sin]
  have he1 : Complex.exp (w * Complex.I) =
      Complex.exp (w / 2 * Complex.I) * Complex.exp (w / 2 * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he2 : Complex.exp (-w * Complex.I) =
      Complex.exp (-w / 2 * Complex.I) * Complex.exp (-w / 2 * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he0 : Complex.exp (w / 2 * Complex.I) * Complex.exp (-w / 2 * Complex.I) = 1 := by
    rw [← Complex.exp_add, show w / 2 * Complex.I + -w / 2 * Complex.I = 0 by ring,
      Complex.exp_zero]
  rw [he1, he2, show -(w / 2) * Complex.I = -w / 2 * Complex.I by ring]
  calc 1 - (Complex.exp (w / 2 * Complex.I) * Complex.exp (w / 2 * Complex.I) +
        Complex.exp (-w / 2 * Complex.I) * Complex.exp (-w / 2 * Complex.I)) / 2
      = Complex.exp (w / 2 * Complex.I) * Complex.exp (-w / 2 * Complex.I) -
          (Complex.exp (w / 2 * Complex.I) * Complex.exp (w / 2 * Complex.I) +
            Complex.exp (-w / 2 * Complex.I) * Complex.exp (-w / 2 * Complex.I)) / 2 := by
          rw [he0]
    _ = -((Complex.exp (-w / 2 * Complex.I) - Complex.exp (w / 2 * Complex.I)) ^ 2) / 2 := by ring
    _ = 2 * ((Complex.exp (-w / 2 * Complex.I) - Complex.exp (w / 2 * Complex.I)) *
          Complex.I / 2) ^ 2 := by
          calc -((Complex.exp (-w / 2 * Complex.I) - Complex.exp (w / 2 * Complex.I)) ^ 2) / 2
              = Complex.I ^ 2 *
                  (Complex.exp (-w / 2 * Complex.I) - Complex.exp (w / 2 * Complex.I)) ^ 2 / 2 := by
                  rw [Complex.I_sq]; ring
            _ = _ := by ring

private lemma tendsto_sdOsc_zpow_neg {c : ℝ} (hc : 0 < c) (u : ℝ) :
    Tendsto (fun t : ℕ ↦ (sdOsc c (u / Real.sqrt t)) ^ (-(t : ℤ)))
      atTop (𝓝 (Complex.exp (-(((c ^ 2 / 2 : ℝ) : ℂ) + ((c / 2 : ℝ) : ℂ) * Complex.I) *
        (u : ℂ) ^ 2))) := by
  have h1ic_ne : (1 - Complex.I * (c : ℂ)) ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; simp at hre
  rcases eq_or_ne u 0 with rfl | hu
  · simp [sdOsc, sdBase, sdPath, div_self h1ic_ne]
  · let w : ℕ → ℂ := fun t ↦ sdPath c (u / Real.sqrt t)
    let z : ℕ → ℂ := fun t ↦
      ((Complex.I * (c : ℂ)) / (1 - Complex.I * (c : ℂ))) * (1 - Complex.cos (w t))
    have hsw_lim : Tendsto (fun t : ℕ ↦ ((Real.sqrt t : ℝ) : ℂ) * w t)
        atTop (𝓝 ((1 - Complex.I * (c : ℂ)) * (u : ℂ))) := by
      have hsin_lim : Tendsto (fun t : ℕ ↦ Real.sin (u / Real.sqrt t) / (u / Real.sqrt t))
          atTop (𝓝 1) := by
        have h0 : Tendsto (fun t : ℕ ↦ u / Real.sqrt t) atTop (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa [div_eq_mul_inv] using tendsto_inv_sqrt_natCast.const_mul u) ?_
          filter_upwards [eventually_ge_atTop 1] with t ht
          have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
          exact div_ne_zero hu hsq.ne'
        have hd : Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
          simpa [div_eq_mul_inv, mul_comm] using (Real.hasDerivAt_sin 0).tendsto_slope_zero
        exact hd.comp h0
      have h1 : Tendsto (fun t : ℕ ↦ (u : ℂ) - Complex.I * (c : ℂ) * (u : ℂ) *
          ((Real.sin (u / Real.sqrt t) / (u / Real.sqrt t) : ℝ) : ℂ))
          atTop (𝓝 ((1 - Complex.I * (c : ℂ)) * (u : ℂ))) := by
        have hc_lim := (Complex.continuous_ofReal.tendsto 1).comp hsin_lim
        have hlim : Tendsto (fun t : ℕ ↦ (u : ℂ) -
            Complex.I * (c : ℂ) * (u : ℂ) * (Complex.ofReal ∘
              fun s : ℕ ↦ Real.sin (u / Real.sqrt s) / (u / Real.sqrt s)) t)
            atTop (𝓝 ((u : ℂ) - Complex.I * (c : ℂ) * (u : ℂ) * (1 : ℂ))) :=
          tendsto_const_nhds.sub (hc_lim.const_mul (Complex.I * (c : ℂ) * (u : ℂ)))
        rw [show (u : ℂ) - Complex.I * (c : ℂ) * (u : ℂ) * (1 : ℂ) =
          (1 - Complex.I * (c : ℂ)) * (u : ℂ) by ring] at hlim
        exact hlim
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with t ht
      have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      dsimp [w, sdPath]
      push_cast
      have hsq_c : ((Real.sqrt t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq.ne'
      have hu_c : (u : ℂ) ≠ 0 := by exact_mod_cast hu
      field_simp [hsq_c, hu_c]
    have hw_lim : Tendsto w atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℕ ↦ (((Real.sqrt t : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) :=
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_sqrt_natCast
      have hprod := h0.mul hsw_lim
      rw [zero_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with t ht
      have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hsq_c : ((Real.sqrt t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq.ne'
      push_cast
      field_simp [hsq_c]
    have hw_ne : ∀ᶠ t : ℕ in atTop, w t ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with t ht
      intro h0
      have hre := congrArg Complex.re h0
      dsimp [w, sdPath] at hre
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero] at hre
      rcases div_eq_zero_iff.mp hre with rfl | hsq0
      · exact hu rfl
      · have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
        linarith
    have htz_lim : Tendsto (fun t : ℕ ↦ (t : ℂ) * z t) atTop
        (𝓝 ((((c ^ 2 / 2 : ℝ) : ℂ) + ((c / 2 : ℝ) : ℂ) * Complex.I) * (u : ℂ) ^ 2)) := by
      have hsin_c : Tendsto (fun t : ℕ ↦ Complex.sin (w t / 2) / (w t / 2)) atTop (𝓝 1) := by
        have hw2 : Tendsto (fun t : ℕ ↦ w t / 2) atTop (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using hw_lim.div_const (2 : ℂ)) ?_
          filter_upwards [hw_ne] with t hwt
          exact div_ne_zero hwt two_ne_zero
        have hd : Tendsto (fun x : ℂ ↦ Complex.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
          simpa [div_eq_mul_inv, mul_comm] using (Complex.hasDerivAt_sin 0).tendsto_slope_zero
        exact hd.comp hw2
      have hprod := (((hsin_c.pow 2).mul (hsw_lim.pow 2)).const_mul
        (((Complex.I * (c : ℂ)) / (1 - Complex.I * (c : ℂ))) * (1 / 2 : ℂ)))
      have hlim_eq : ((Complex.I * (c : ℂ)) / (1 - Complex.I * (c : ℂ))) * (1 / 2 : ℂ) *
          ((1 : ℂ) ^ 2 * ((1 - Complex.I * (c : ℂ)) * (u : ℂ)) ^ 2) =
          (((c ^ 2 / 2 : ℝ) : ℂ) + ((c / 2 : ℝ) : ℂ) * Complex.I) * (u : ℂ) ^ 2 := by
        push_cast
        field_simp [h1ic_ne]
        calc Complex.I * (c : ℂ) * (1 - Complex.I * (c : ℂ)) * (u : ℂ) ^ 2
            = (-Complex.I ^ 2 * (c : ℂ) ^ 2 + (c : ℂ) * Complex.I) * (u : ℂ) ^ 2 := by ring
          _ = _ := by rw [Complex.I_sq]; ring
      rw [hlim_eq] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 1, hw_ne] with t ht hwt
      have hsq2 : ((Real.sqrt t : ℝ) : ℂ) ^ 2 = (t : ℂ) := by
        exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg t)
      have hwt2 : w t / 2 ≠ 0 := div_ne_zero hwt two_ne_zero
      dsimp [z]
      rw [one_sub_cos_eq_two_sin_sq_half, ← hsq2]
      field_simp [hwt2]
    have hz_lim : Tendsto z atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℕ ↦ 1 - Complex.cos (w t)) atTop (𝓝 (1 - Complex.cos 0)) :=
        tendsto_const_nhds.sub ((Complex.continuous_cos.tendsto 0).comp hw_lim)
      rw [Complex.cos_zero, sub_self] at h1
      simpa [z] using h1.const_mul ((Complex.I * (c : ℂ)) / (1 - Complex.I * (c : ℂ)))
    have hz_ne : ∀ᶠ t : ℕ in atTop, z t ≠ 0 := by
      have h_ev_small : ∀ᶠ t : ℕ in atTop, |u / Real.sqrt t| < Real.pi / 2 := by
        have h0 : Tendsto (fun t : ℕ ↦ |u / Real.sqrt t|) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_inv_sqrt_natCast.const_mul u).abs
        exact h0.eventually (Iio_mem_nhds (by positivity))
      filter_upwards [eventually_ge_atTop 1, h_ev_small] with t ht hlt
      intro h0
      have hsd1 : sdOsc c (u / Real.sqrt t) = 1 := by
        have hz_eq : sdOsc c (u / Real.sqrt t) = 1 + z t := by
          dsimp [z, sdOsc, sdBase, w]
          field_simp [h1ic_ne]
          ring
        rw [hz_eq, h0, add_zero]
      have hnsq1 : Complex.normSq (sdOsc c (u / Real.sqrt t)) = 1 := by
        rw [hsd1]; simp
      have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hpos_u : 0 < |u / Real.sqrt t| := abs_pos.mpr (div_ne_zero hu hsq.ne')
      have hge := normSq_sdOsc_ge (ψ := |u / Real.sqrt t|) hc (abs_nonneg _) hlt.le
      have hsin_pos : 0 < Real.sin |u / Real.sqrt t| :=
        Real.sin_pos_of_pos_of_lt_pi hpos_u (by linarith [Real.pi_pos])
      have hnsq_even : Complex.normSq (sdOsc c |u / Real.sqrt t|) =
          Complex.normSq (sdOsc c (u / Real.sqrt t)) := by
        rcases le_total 0 (u / Real.sqrt t) with hp | hn
        · rw [abs_of_nonneg hp]
        · rw [abs_of_nonpos hn]
          congr 1
          dsimp [sdOsc]
          congr 1
          rw [sdBase_eq, sdBase_eq, Real.sin_neg, Real.cos_neg, mul_neg, Real.sinh_neg,
            Real.cosh_neg]
          push_cast
          ring
      have : 0 < (c ^ 4 / (4 * (1 + c ^ 2))) * Real.sin |u / Real.sqrt t| ^ 2 := by positivity
      linarith
    have hlog_ratio := ((Complex.hasDerivAt_log Complex.one_mem_slitPlane).tendsto_slope_zero).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hz_lim hz_ne)
    have hexp_arg : Tendsto
        (fun t : ℕ ↦ (-1 : ℂ) * ((Complex.log (1 + z t) / z t) * ((t : ℂ) * z t)))
        atTop (𝓝 (-(((c ^ 2 / 2 : ℝ) : ℂ) + ((c / 2 : ℝ) : ℂ) * Complex.I) * (u : ℂ) ^ 2)) := by
      have h1 := ((hlog_ratio.mul htz_lim).const_mul (-1 : ℂ))
      convert h1 using 2
      · simp [div_eq_inv_mul, add_comm]
      · ring
    refine ((Complex.continuous_exp.tendsto _).comp hexp_arg).congr' ?_
    filter_upwards [hz_ne] with t hzt
    have hw_eq : sdOsc c (u / Real.sqrt t) = 1 + z t := by
      dsimp [z, sdOsc, sdBase, w]
      field_simp [h1ic_ne]
      ring
    have hw_ne : 1 + z t ≠ 0 := by
      rw [← hw_eq]
      exact div_ne_zero (sdBase_ne_zero hc hc.le) h1ic_ne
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

private lemma half_gaussian_sd {c : ℝ} (hc : 0 < c) :
    let r := Real.sqrt (1 + c ^ 2)
    let θ := Real.arccos ((1 + c ^ 2) ^ (-(1 / 2 : ℝ)))
    let b : ℂ := ((c ^ 2 / 2 : ℝ) : ℂ) + ((c / 2 : ℝ) : ℂ) * Complex.I
    ∫ u in Ioi (0 : ℝ), Complex.exp (-b * (u : ℂ) ^ 2) =
      ((Real.sqrt (2 * Real.pi / (c * r)) / 2 : ℝ) : ℂ) *
        Complex.exp (-(((Real.pi / 4 - θ / 2 : ℝ) : ℂ) * Complex.I)) := by
  intro r θ b
  obtain ⟨hr1, hr_sq, hθ0, hθπ, hcosθ, hsinθ, _⟩ := osc_angle_props hc
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hb_re : 0 < b.re := by
    dsimp [b]
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero]
    positivity
  rw [integral_gaussian_complex_Ioi hb_re]
  let w : ℂ := (Real.sqrt (2 * Real.pi / (c * r)) : ℂ) *
    Complex.exp (-(((Real.pi / 4 - θ / 2 : ℝ) : ℂ) * Complex.I))
  have hw_re : 0 < w.re := by
    dsimp [w]
    rw [show -(((Real.pi / 4 - θ / 2 : ℝ) : ℂ) * Complex.I) =
      (((-(Real.pi / 4 - θ / 2) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero]
    have hcos_pos : 0 < Real.cos (Real.pi / 4 - θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    exact mul_pos (Real.sqrt_pos.mpr
      (div_pos (mul_pos two_pos Real.pi_pos) (mul_pos hc hr_pos))) hcos_pos
  have hw_sq : w ^ 2 = (Real.pi : ℂ) / b := by
    have hb_ne : b ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hb_re; exact lt_irrefl 0 hb_re
    rw [eq_div_iff hb_ne]
    dsimp [w]
    rw [mul_pow, ← Complex.ofReal_pow,
      Real.sq_sqrt
        (div_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (mul_nonneg hc.le hr_pos.le)),
      ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (-(((Real.pi / 4 - θ / 2 : ℝ) : ℂ) * Complex.I)) =
        (((-(Real.pi / 2 - θ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, hcosθ, hsinθ]
    have hr_sq_c : (Complex.ofReal (Real.sqrt (1 + c ^ 2))) ^ 2 = 1 + (c : ℂ) ^ 2 := by
      exact_mod_cast hr_sq
    have hr_c_ne : (Complex.ofReal (Real.sqrt (1 + c ^ 2))) ≠ 0 := by
      exact_mod_cast hr_pos.ne'
    dsimp [b]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow,
      Complex.ofReal_neg]
    field_simp [hc.ne', hr_c_ne]
    dsimp [r]
    rw [Complex.ofReal_div, Complex.ofReal_one, mul_one_div_cancel hr_c_ne, one_mul,
      div_eq_iff hr_c_ne, ← sq, hr_sq_c]
    calc ((c : ℂ) - Complex.I) * ((c : ℂ) + Complex.I)
        = (c : ℂ) ^ 2 - Complex.I ^ 2 := by ring
      _ = 1 + (c : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  rw [cpow_half_of_sq_eq (by
    have hre : 0 < ((Real.pi : ℂ) / b).re := by
      rw [Complex.div_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
      exact div_pos (mul_pos Real.pi_pos hb_re) ((Complex.normSq_pos (z := b)).mpr fun h0 ↦ by
        rw [h0, Complex.zero_re] at hb_re; exact lt_irrefl 0 hb_re)
    exact hre) hw_re hw_sq]
  dsimp [w]; push_cast; ring

private lemma tendsto_backDiscreteJ_atTop_time_of_pos {c : ℝ} (hc : 0 < c) (n : ℕ) :
    let θ := Real.arccos ((1 + c ^ 2) ^ (-(1 / 2 : ℝ)))
    Tendsto (fun t : ℕ ↦
      backDiscreteJ n c t /
        ((Real.sqrt 2 / Real.sqrt (Real.pi * t * c) : ℝ) *
          ((1 + c ^ 2) ^ (-(t : ℝ) / 2 + 1 / 4) : ℝ)) -
        (Real.cos (((t : ℝ) - 1 / 2) * θ - Real.pi / 4 - (n : ℝ) * Real.pi / 2) : ℂ))
      atTop (𝓝 0) := by
  intro θ
  set r : ℝ := Real.sqrt (1 + c ^ 2)
  obtain ⟨hr1, hr_sq, _, _, _, _, h1ic⟩ := osc_angle_props hc
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  set σ : ℝ := c ^ 4 / (4 * (1 + c ^ 2))
  set α : ℝ := 4 * σ / Real.pi ^ 2
  have hα : 0 < α := by positivity
  let M : ℝ := Real.exp ((n : ℝ) * c) * r
  let bound : ℝ → ℝ := fun u ↦ M * (1 + α ^ 2 * u ^ 4 / 4) ^ (-(1 / 2 : ℝ))
  let F : ℕ → ℝ → ℂ := fun t u ↦
    (Ioc 0 ((Real.pi / 2) * Real.sqrt t)).indicator
      (fun u ↦ Complex.cos ((n : ℂ) * sdPath c (u / Real.sqrt t)) *
        (sdOsc c (u / Real.sqrt t)) ^ (-(t : ℤ)) *
        (1 - Complex.I * (c : ℂ) * (Real.cos (u / Real.sqrt t) : ℂ))) u
  have hF_meas : ∀ t : ℕ, AEStronglyMeasurable (F t) (volume.restrict (Ioi 0)) := fun t ↦ by
    have hcont : Continuous fun u : ℝ ↦
        Complex.cos ((n : ℂ) * sdPath c (u / Real.sqrt t)) *
          (sdOsc c (u / Real.sqrt t)) ^ (-(t : ℤ)) *
          (1 - Complex.I * (c : ℂ) * (Real.cos (u / Real.sqrt t) : ℂ)) := by
      have h1ic_ne : (1 - Complex.I * (c : ℂ)) ≠ 0 := by
        intro h0; have hre := congrArg Complex.re h0; simp at hre
      refine Continuous.mul (Continuous.mul (by dsimp [sdPath]; fun_prop)
        (Continuous.zpow₀ (by dsimp [sdOsc, sdBase, sdPath]; fun_prop) _
          fun u ↦ Or.inl (div_ne_zero (sdBase_ne_zero hc hc.le) h1ic_ne))) (by fun_prop)
    exact (hcont.aestronglyMeasurable.indicator measurableSet_Ioc).restrict
  have hF_bound : ∀ᶠ t : ℕ in atTop, ∀ᵐ u ∂volume.restrict (Ioi 0), ‖F t u‖ ≤ bound u := by
    filter_upwards [eventually_ge_atTop 2] with t ht
    refine Filter.Eventually.of_forall fun u ↦ ?_
    dsimp [F, bound, M]
    by_cases hu : u ∈ Ioc 0 ((Real.pi / 2) * Real.sqrt t)
    · rw [indicator_of_mem hu, norm_mul, norm_mul]
      have hcos_le : ‖Complex.cos ((n : ℂ) * sdPath c (u / Real.sqrt t))‖ ≤
          Real.exp ((n : ℝ) * c) := by
        rw [Complex.cos, norm_div, Complex.norm_ofNat]
        have him : |((n : ℂ) * sdPath c (u / Real.sqrt t)).im| ≤ (n : ℝ) * c := by
          dsimp [sdPath]
          simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
            zero_add, Complex.sub_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, one_mul,
            Complex.ofReal_re, zero_sub, abs_neg, abs_mul, Nat.abs_cast]
          rw [abs_of_pos hc]
          have hsin_le : c * |Real.sin (u / Real.sqrt t)| ≤ c := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hc.le
          exact mul_le_mul_of_nonneg_left hsin_le (Nat.cast_nonneg n)
        have he1 : ‖Complex.exp (((n : ℂ) * sdPath c (u / Real.sqrt t)) * Complex.I)‖ ≤
            Real.exp ((n : ℝ) * c) := by
          rw [Complex.norm_exp]
          have hre1 : (((n : ℂ) * sdPath c (u / Real.sqrt t)) * Complex.I).re =
              -((n : ℂ) * sdPath c (u / Real.sqrt t)).im := by
            simp [Complex.mul_re]
          rw [hre1]
          exact Real.exp_le_exp.mpr ((neg_le_abs _).trans him)
        have he2 : ‖Complex.exp (-((n : ℂ) * sdPath c (u / Real.sqrt t)) * Complex.I)‖ ≤
            Real.exp ((n : ℝ) * c) := by
          rw [Complex.norm_exp]
          have hre2 : (-((n : ℂ) * sdPath c (u / Real.sqrt t)) * Complex.I).re =
              ((n : ℂ) * sdPath c (u / Real.sqrt t)).im := by
            simp [Complex.mul_re]
          rw [hre2]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans him)
        linarith [norm_add_le
          (Complex.exp (((n : ℂ) * sdPath c (u / Real.sqrt t)) * Complex.I))
          (Complex.exp (-((n : ℂ) * sdPath c (u / Real.sqrt t)) * Complex.I))]
      have hosc_le := norm_sdOsc_zpow_neg_le hc ht hu.2 hu.1
      have hjac_le : ‖1 - Complex.I * (c : ℂ) * (Real.cos (u / Real.sqrt t) : ℂ)‖ ≤ r := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
        refine Real.sqrt_le_sqrt ?_
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.sub_im, Complex.one_im, Complex.mul_im]
        have hcos1 : Real.cos (u / Real.sqrt t) ^ 2 ≤ 1 := Real.cos_sq_le_one _
        nlinarith [hr_sq]
      have h1 := mul_le_mul hcos_le hosc_le (norm_nonneg _) (Real.exp_pos _).le
      have h2 := mul_le_mul h1 hjac_le (norm_nonneg _)
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _))
      calc ‖Complex.cos ((n : ℂ) * sdPath c (u / Real.sqrt t))‖ *
            ‖(sdOsc c (u / Real.sqrt t)) ^ (-(t : ℤ))‖ *
            ‖1 - Complex.I * (c : ℂ) * (Real.cos (u / Real.sqrt t) : ℂ)‖
          ≤ Real.exp ((n : ℝ) * c) * (1 + α ^ 2 * u ^ 4 / 4) ^ (-(1 / 2 : ℝ)) * r := h2
        _ = Real.exp ((n : ℝ) * c) * r * (1 + α ^ 2 * u ^ 4 / 4) ^ (-(1 / 2 : ℝ)) := by ring
    · rw [indicator_of_notMem hu, norm_zero]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hr_pos.le)
        (Real.rpow_nonneg (by positivity) _)
  let b : ℂ := ((c ^ 2 / 2 : ℝ) : ℂ) + ((c / 2 : ℝ) : ℂ) * Complex.I
  have hF_lim : ∀ᵐ u ∂volume.restrict (Ioi 0),
      Tendsto (fun t : ℕ ↦ F t u) atTop
        (𝓝 ((1 - Complex.I * (c : ℂ)) * Complex.exp (-b * (u : ℂ) ^ 2))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    have hev_mem : ∀ᶠ t : ℕ in atTop, u ∈ Ioc 0 ((Real.pi / 2) * Real.sqrt t) := by
      have htop : Tendsto (fun t : ℕ ↦ (Real.pi / 2) * Real.sqrt t) atTop atTop :=
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
          (by positivity)
      filter_upwards [eventually_ge_atTop 1, (tendsto_atTop.mp htop) u] with t _ hle
      exact ⟨hu_pos, hle⟩
    have hu_div : Tendsto (fun t : ℕ ↦ u / Real.sqrt t) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_sqrt_natCast.const_mul u
    have hcos1 : Tendsto (fun t : ℕ ↦ Complex.cos ((n : ℂ) * sdPath c (u / Real.sqrt t)))
        atTop (𝓝 1) := by
      have harg : Tendsto (fun t : ℕ ↦ (n : ℂ) * sdPath c (u / Real.sqrt t)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℕ ↦ sdPath c (u / Real.sqrt t)) atTop (𝓝 0) := by
          dsimp [sdPath]
          have hre : Tendsto (fun t : ℕ ↦ ((u / Real.sqrt t : ℝ) : ℂ)) atTop (𝓝 0) :=
            (Complex.continuous_ofReal.tendsto 0).comp hu_div
          have him : Tendsto (fun t : ℕ ↦ Complex.I * ((c * Real.sin (u / Real.sqrt t) : ℝ) : ℂ))
              atTop (𝓝 0) := by
            have hs := ((Real.continuous_sin.tendsto 0).comp hu_div).const_mul c
            rw [Real.sin_zero, mul_zero] at hs
            simpa using ((Complex.continuous_ofReal.tendsto 0).comp hs).const_mul Complex.I
          simpa using hre.sub him
        simpa using h1.const_mul (n : ℂ)
      rw [← Complex.cos_zero]
      exact (Complex.continuous_cos.tendsto 0).comp harg
    have hosc_lim := tendsto_sdOsc_zpow_neg hc u
    have hjac_lim : Tendsto (fun t : ℕ ↦ 1 - Complex.I * (c : ℂ) * (Real.cos (u / Real.sqrt t) : ℂ))
        atTop (𝓝 (1 - Complex.I * (c : ℂ))) := by
      have hc0 := (Real.continuous_cos.tendsto 0).comp hu_div
      rw [Real.cos_zero] at hc0
      have hc0' := (Complex.continuous_ofReal.tendsto 1).comp hc0
      simpa using tendsto_const_nhds.sub (hc0'.const_mul (Complex.I * (c : ℂ)))
    have hprod := (hcos1.mul hosc_lim).mul hjac_lim
    have hlim_eq : 1 * Complex.exp (-(((c ^ 2 / 2 : ℝ) : ℂ) + ((c / 2 : ℝ) : ℂ) * Complex.I) *
        (u : ℂ) ^ 2) * (1 - Complex.I * (c : ℂ)) =
        (1 - Complex.I * (c : ℂ)) * Complex.exp (-b * (u : ℂ) ^ 2) := by
      dsimp [b]; ring
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [hev_mem] with t hmem
    dsimp [F]
    rw [indicator_of_mem hmem]
  have hint_lim := tendsto_integral_filter_of_dominated_convergence bound
    (Filter.Eventually.of_forall hF_meas) hF_bound
    ((integrableOn_Ioi_one_add_rpow_neg_half hα).const_mul M) hF_lim
  rw [integral_const_mul, half_gaussian_sd hc] at hint_lim
  let L : ℂ := ((r : ℂ) * Complex.exp (-(((θ : ℝ) : ℂ) * Complex.I))) *
    (((Real.sqrt (2 * Real.pi / (c * r)) / 2 : ℝ) : ℂ) *
      Complex.exp (-(((Real.pi / 4 - θ / 2 : ℝ) : ℂ) * Complex.I)))
  have hL_eq : (1 - Complex.I * (c : ℂ)) *
      (((Real.sqrt (2 * Real.pi / (c * Real.sqrt (1 + c ^ 2))) / 2 : ℝ) : ℂ) *
        Complex.exp (-(((Real.pi / 4 - Real.arccos ((1 + c ^ 2) ^ (-(1 / 2 : ℝ))) / 2 : ℝ) : ℂ) *
          Complex.I))) = L := by
    dsimp [L, r, θ]
    rw [h1ic]
  rw [hL_eq] at hint_lim
  let ph : ℕ → ℂ := fun t ↦
    Complex.exp ((((-(n : ℝ) * (Real.pi / 2) + (t : ℝ) * θ : ℝ) : ℂ) * Complex.I))
  have hzero_lim : Tendsto
      (fun t : ℕ ↦ (((ph t * ((∫ u in Ioi (0 : ℝ), F t u) - L)).re : ℝ) : ℂ) *
        (((r * (Real.sqrt (2 * Real.pi / (c * r)) / 2) : ℝ)⁻¹ : ℝ) : ℂ))
      atTop (𝓝 0) := by
    have hdiff : Tendsto (fun t : ℕ ↦ (∫ u in Ioi (0 : ℝ), F t u) - L) atTop (𝓝 0) := by
      simpa only [sub_self, sub_zero] using hint_lim.sub_const L
    have hnorm0 : Tendsto (fun t : ℕ ↦ ‖ph t * ((∫ u in Ioi (0 : ℝ), F t u) - L)‖)
        atTop (𝓝 0) := by
      have h1 : ∀ t : ℕ, ‖ph t * ((∫ u in Ioi (0 : ℝ), F t u) - L)‖ =
          ‖(∫ u in Ioi (0 : ℝ), F t u) - L‖ := by
        intro t
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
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
  rw [backDiscreteJ_eq_integral, ← mul_div_right_comm, div_div,
    show (-Complex.I) ^ n = ((-1 : ℂ) * Complex.I) ^ n by ring,
    sdContour_eq hc n t, sd_fullIntegral_eq_two_re hc n t]
  have hhalf_eq : ((-1 : ℂ) * Complex.I) ^ n *
      ∫ ψ in (0 : ℝ)..(Real.pi / 2),
        Complex.cos ((n : ℂ) * sdPath c ψ) * (sdBase c c ψ) ^ (-(t : ℤ)) *
          (1 - Complex.I * (c : ℂ) * (Real.cos ψ : ℂ)) =
      (((r ^ (-(t : ℤ)) * (Real.sqrt t)⁻¹ : ℝ) : ℂ)) * (ph t * ∫ u in Ioi (0 : ℝ), F t u) := by
    have hfac_eq : ∀ ψ : ℝ,
        Complex.cos ((n : ℂ) * sdPath c ψ) * (sdBase c c ψ) ^ (-(t : ℤ)) *
          (1 - Complex.I * (c : ℂ) * (Real.cos ψ : ℂ)) =
          (1 - Complex.I * (c : ℂ)) ^ (-(t : ℤ)) *
            (Complex.cos ((n : ℂ) * sdPath c ψ) * (sdOsc c ψ) ^ (-(t : ℤ)) *
              (1 - Complex.I * (c : ℂ) * (Real.cos ψ : ℂ))) := by
      intro ψ
      rw [← one_sub_I_mul_sdOsc, mul_zpow]
      ring
    rw [intervalIntegral.integral_congr fun ψ _ ↦ hfac_eq ψ,
      intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_div
      (f := fun ψ : ℝ ↦ Complex.cos ((n : ℂ) * sdPath c ψ) * (sdOsc c ψ) ^ (-(t : ℤ)) *
        (1 - Complex.I * (c : ℂ) * (Real.cos ψ : ℂ)))
      (a := 0) (b := (Real.pi / 2) * Real.sqrt t) hsq.ne'
    rw [zero_div, mul_div_cancel_right₀ _ hsq.ne', Complex.real_smul] at hcomp
    have hinv_eq : ∫ ψ in (0 : ℝ)..(Real.pi / 2),
          Complex.cos ((n : ℂ) * sdPath c ψ) * (sdOsc c ψ) ^ (-(t : ℤ)) *
            (1 - Complex.I * (c : ℂ) * (Real.cos ψ : ℂ)) =
        ((Real.sqrt t)⁻¹ : ℂ) * ∫ u in Ioi (0 : ℝ), F t u := by
      rw [eq_inv_mul_iff_mul_eq₀ (by exact_mod_cast hsq.ne'), ← hcomp,
        intervalIntegral.integral_of_le (by positivity),
        ← inter_eq_right.mpr (Ioc_subset_Ioi_self), ← setIntegral_indicator measurableSet_Ioc]
    have hI_pow : ((-1 : ℂ) * Complex.I) ^ n =
        Complex.exp (((-(n : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
      have hnegI : (-1 : ℂ) * Complex.I =
          Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
        rw [show ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I = -((Real.pi / 2 : ℂ) * Complex.I) by
          push_cast; ring, Complex.exp_neg, Complex.exp_mul_I,
          Complex.cos_pi_div_two, Complex.sin_pi_div_two]
        simp
      rw [hnegI, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have h1ic_pow : (1 - Complex.I * (c : ℂ)) ^ (-(t : ℤ)) =
        ((r ^ (-(t : ℤ)) : ℝ) : ℂ) * Complex.exp ((((t : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [h1ic, mul_zpow, ← Complex.ofReal_zpow, ← Complex.exp_int_mul]
      congr 2; push_cast; ring
    rw [hinv_eq, hI_pow, h1ic_pow]
    dsimp [ph]
    have hexp_mul : Complex.exp (((-(n : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((t : ℝ) * θ : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((-(n : ℝ) * (Real.pi / 2) + (t : ℝ) * θ : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (((-(n : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) *
          (((r ^ (-(t : ℤ)) : ℝ) : ℂ) * Complex.exp ((((t : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
            (((Real.sqrt t)⁻¹ : ℂ) * ∫ u in Ioi (0 : ℝ), F t u))
        = (((r ^ (-(t : ℤ)) * (Real.sqrt t)⁻¹ : ℝ) : ℂ)) *
            ((Complex.exp (((-(n : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((((t : ℝ) * θ : ℝ) : ℂ) * Complex.I)) *
              ∫ u in Ioi (0 : ℝ), F t u) := by push_cast; ring
      _ = (((r ^ (-(t : ℤ)) * (Real.sqrt t)⁻¹ : ℝ) : ℂ)) *
            (ph t * ∫ u in Ioi (0 : ℝ), F t u) := by
          rw [hexp_mul]
  have hre_mul : (((r ^ (-(t : ℤ)) * (Real.sqrt t)⁻¹ : ℝ) : ℂ) *
      (ph t * ∫ u in Ioi (0 : ℝ), F t u)).re =
      (r ^ (-(t : ℤ)) * (Real.sqrt t)⁻¹) * (ph t * ∫ u in Ioi (0 : ℝ), F t u).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hre_sub : (ph t * ((∫ u in Ioi (0 : ℝ), F t u) - L)).re =
      (ph t * ∫ u in Ioi (0 : ℝ), F t u).re -
        (r * (Real.sqrt (2 * Real.pi / (c * r)) / 2)) *
          Real.cos (((t : ℝ) - 1 / 2) * θ - Real.pi / 4 - (n : ℝ) * Real.pi / 2) := by
    rw [mul_sub, Complex.sub_re]
    congr 1
    have hphL : ph t * L =
        ((r * (Real.sqrt (2 * Real.pi / (c * r)) / 2) : ℝ) : ℂ) *
          Complex.exp (((((t : ℝ) - 1 / 2) * θ - Real.pi / 4 - (n : ℝ) * Real.pi / 2 : ℝ) : ℂ) *
            Complex.I) := by
      dsimp [ph, L]
      calc Complex.exp (((-(n : ℝ) * (Real.pi / 2) + (t : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
            ((r : ℂ) * Complex.exp (-(((θ : ℝ) : ℂ) * Complex.I)) *
              (((Real.sqrt (2 * Real.pi / (c * r)) / 2 : ℝ) : ℂ) *
                Complex.exp (-(((Real.pi / 4 - θ / 2 : ℝ) : ℂ) * Complex.I))))
          = ((r * (Real.sqrt (2 * Real.pi / (c * r)) / 2) : ℝ) : ℂ) *
              (Complex.exp (((-(n : ℝ) * (Real.pi / 2) + (t : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
                Complex.exp (-(((θ : ℝ) : ℂ) * Complex.I)) *
                Complex.exp (-(((Real.pi / 4 - θ / 2 : ℝ) : ℂ) * Complex.I))) := by
              push_cast; ring
        _ = _ := by
              rw [← Complex.exp_add, ← Complex.exp_add]
              congr 2; push_cast; ring
    rw [hphL, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero]
  have hamp : ((2 : ℝ) * ((r ^ (-(t : ℤ)) * (Real.sqrt t)⁻¹) *
      (r * (Real.sqrt (2 * Real.pi / (c * r)) / 2))) / Real.pi) /
      ((Real.sqrt 2 / Real.sqrt (Real.pi * t * c)) *
        ((1 + c ^ 2) ^ (-(t : ℝ) / 2 + 1 / 4))) = 1 := by
    have hrpow1 : (1 + c ^ 2) ^ (-(t : ℝ) / 2 + 1 / 4) = r ^ (-(t : ℤ)) * Real.sqrt r := by
      rw [Real.rpow_add (by positivity),
        show -(t : ℝ) / 2 = (1 / 2 : ℝ) * (-(t : ℝ)) by ring,
        Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow,
        show -(t : ℝ) = ((-(t : ℤ) : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast,
        show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num,
        Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hsqrt1 : Real.sqrt (2 * Real.pi / (c * r)) =
        Real.sqrt 2 * Real.sqrt Real.pi / (Real.sqrt c * Real.sqrt r) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_mul hc.le]
    have hsqrt2 : Real.sqrt (Real.pi * t * c) =
        Real.sqrt Real.pi * Real.sqrt t * Real.sqrt c := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul Real.pi_pos.le]
    have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hr_sq_sqrt : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_pos.le
    rw [hrpow1, hsqrt1, hsqrt2]
    have hr_ne : r ^ (-(t : ℤ)) ≠ 0 := zpow_ne_zero _ hr_pos.ne'
    have hsr_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    have hsc_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [Real.pi_ne_zero, hr_ne, hsr_ne, hsc_ne, hspi_ne, hs2_ne, hsq.ne']
    rw [hpi_sq, hr_sq_sqrt]
  rw [hhalf_eq, hre_mul, hre_sub, ← Complex.ofReal_mul]
  simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    ← Complex.ofReal_sub]
  refine congrArg Complex.ofReal ?_
  have hA_ne : r * (Real.sqrt (2 * Real.pi / (c * r)) / 2) ≠ 0 := by positivity
  have hB_ne : (Real.sqrt 2 / Real.sqrt (Real.pi * t * c)) *
      ((1 + c ^ 2) ^ (-(t : ℝ) / 2 + 1 / 4)) ≠ 0 := by positivity
  calc ((ph t * ∫ u in Ioi (0 : ℝ), F t u).re -
          (r * (Real.sqrt (2 * Real.pi / (c * r)) / 2)) *
            Real.cos (((t : ℝ) - 1 / 2) * θ - Real.pi / 4 - (n : ℝ) * Real.pi / 2)) *
        (r * (Real.sqrt (2 * Real.pi / (c * r)) / 2))⁻¹
      = (ph t * ∫ u in Ioi (0 : ℝ), F t u).re *
          (r * (Real.sqrt (2 * Real.pi / (c * r)) / 2))⁻¹ -
          Real.cos (((t : ℝ) - 1 / 2) * θ - Real.pi / 4 - (n : ℝ) * Real.pi / 2) := by
          field_simp [hA_ne]
    _ = (((2 : ℝ) * ((r ^ (-(t : ℤ)) * (Real.sqrt t)⁻¹) *
            (r * (Real.sqrt (2 * Real.pi / (c * r)) / 2))) / Real.pi) /
          ((Real.sqrt 2 / Real.sqrt (Real.pi * t * c)) *
            ((1 + c ^ 2) ^ (-(t : ℝ) / 2 + 1 / 4)))) *
          (ph t * ∫ u in Ioi (0 : ℝ), F t u).re *
          (r * (Real.sqrt (2 * Real.pi / (c * r)) / 2))⁻¹ -
          Real.cos (((t : ℝ) - 1 / 2) * θ - Real.pi / 4 - (n : ℝ) * Real.pi / 2) := by
          rw [hamp, one_mul]
    _ = ((2 : ℝ) * ((r ^ (-(t : ℤ)) * (Real.sqrt t)⁻¹) *
            (ph t * ∫ u in Ioi (0 : ℝ), F t u).re)) /
          (Real.pi * ((Real.sqrt 2 / Real.sqrt (Real.pi * t * c)) *
            ((1 + c ^ 2) ^ (-(t : ℝ) / 2 + 1 / 4)))) -
          Real.cos (((t : ℝ) - 1 / 2) * θ - Real.pi / 4 - (n : ℝ) * Real.pi / 2) := by
          field_simp [hA_ne, hB_ne, Real.pi_ne_zero]

/-- **Theorem 1.2 (`\eqref{asymp2}`)**: For fixed $n \in \mathbb{N}_0$ and
$c \in \mathbb{R} \setminus \{0\}$, with $\theta = \arccos((1 + c^2)^{-1/2}) \in (0, \pi/2)$,
as $t \to \infty$,
$$\overline{J}_n^c(t) = (\mathrm{sgn}\, c)^n \sqrt{\frac{2}{\pi t |c|}} (1 + c^2)^{-t/2 + 1/4}
  \left(\cos\!\left((t - \tfrac{1}{2})\theta - \frac{\pi}{4} - \frac{n\pi}{2}\right)
  + o(1)\right).$$ -/
theorem tendsto_backDiscreteJ_atTop_time {c : ℝ} (hc : c ≠ 0) (n : ℕ) :
    let θ := Real.arccos ((1 + c ^ 2) ^ (-(1 / 2 : ℝ)))
    Tendsto (fun t : ℕ ↦
      backDiscreteJ n c t /
        (((sign c : ℂ) ^ n) * (Real.sqrt 2 / Real.sqrt (Real.pi * t * |c|) : ℝ) *
          ((1 + c ^ 2) ^ (-(t : ℝ) / 2 + 1 / 4) : ℝ)) -
        (Real.cos (((t : ℝ) - 1 / 2) * θ - Real.pi / 4 - (n : ℝ) * Real.pi / 2) : ℂ))
      atTop (𝓝 0) := by
  intro θ
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · have hpos : 0 < |c| := abs_pos.mpr hc
    have hsign : (sign c : ℂ) ^ n = (-1 : ℂ) ^ n := by rw [sign_neg hc_neg]; simp
    have hθ : Real.arccos ((1 + |c| ^ 2) ^ (-(1 / 2 : ℝ))) = θ := by
      dsimp [θ]; rw [sq_abs]
    refine ((tendsto_backDiscreteJ_atTop_time_of_pos hpos n).congr fun t ↦ ?_)
    rw [hθ, abs_of_neg hc_neg, Complex.ofReal_neg, backDiscreteJ_neg, hsign]
    have hpow_ne : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    congr 1
    field_simp [hpow_ne]
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  · exact absurd rfl hc
  · have hsign : (sign c : ℂ) ^ n = 1 := by rw [sign_pos hc_pos]; simp
    simpa [abs_of_pos hc_pos, hsign, θ] using tendsto_backDiscreteJ_atTop_time_of_pos hc_pos n

end LargeTimeAsymptoticsBackJ

end Papers.arxiv_2306_14656
