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

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Sign.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2306_14656.Defs
public import Papers.arxiv_2306_14656.IntegralRepr
public import Papers.arxiv_2306_14656.LargeTimeBackJ
public import Papers.arxiv_2306_14656.LargeTimeJ

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Asymptotic Behaviour of Discrete Bessel Functions

Large-order ($n \to \infty$) and large-time ($t \to \infty$) asymptotics for the forward and
backward discrete Bessel functions in *Discrete Bessel functions and discrete wave equation*
(`arXiv:2306.14656` by Amar Bašić, Lejla Smajlović, and Zenan Šabanac):

1. **Large-order asymptotics (`Proposition 3.3` & `Corollary 3.4`)**:
   `tendsto_backDiscreteJ_atTop_order`, `tendsto_backDiscreteI_atTop_order`,
   `tendsto_backDiscreteJ_zero_atTop_order`, and `tendsto_backDiscreteI_zero_atTop_order`.
2. **Large-time asymptotics (`Theorem 1.2`)**:
   `tendsto_discreteJ_atTop_time`, `tendsto_backDiscreteJ_atTop_time`, and
   `tendsto_backDiscreteI_atTop_time` (using the trigonometric integral representations from
   `Papers.arxiv_2306_14656.IntegralRepr`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_14656

open Complex Filter MeasureTheory Polynomial Set SignType Topology
open scoped Nat Real

/-! ### 1. Large-Order (`n → ∞`) Asymptotics (`Proposition 3.3` & `Corollary 3.4`) -/

section LargeOrderAsymptotics

private lemma ofReal_ascPochhammer_eval (k : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ k).eval x : ℝ) : ℂ) = (ascPochhammer ℂ k).eval (x : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [ascPochhammer_succ_right, ih]

private lemma ascPochhammer_ratio_le_one_add_pow (m n k : ℕ) :
    (ascPochhammer ℝ k).eval ((n : ℝ) + 1 + (m : ℝ)) /
      (ascPochhammer ℝ k).eval ((n : ℝ) + 1) ≤ (1 + (k : ℝ)) ^ m := by
  induction m with
  | zero =>
    have hpos : 0 < (ascPochhammer ℝ k).eval ((n : ℝ) + 1) :=
      ascPochhammer_pos k _ (by positivity)
    simp [div_self hpos.ne']
  | succ m ih =>
    set x : ℝ := (n : ℝ) + 1 + (m : ℝ)
    have hx : 1 ≤ x := by dsimp [x]; linarith [n.cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
    have hx_pos : 0 < x := by linarith
    have hpx_pos : 0 < (ascPochhammer ℝ k).eval x := ascPochhammer_pos k x hx_pos
    have hstep : (ascPochhammer ℝ k).eval (x + 1) / (ascPochhammer ℝ k).eval x =
        1 + (k : ℝ) / x := by
      have h1 : (ascPochhammer ℝ (k + 1)).eval x = x * (ascPochhammer ℝ k).eval (x + 1) := by
        have hmap : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
        rw [ascPochhammer_succ_left, eval_mul, eval_X, hmap, ascPochhammer_eval_comp]; simp
      have h2 : (ascPochhammer ℝ (k + 1)).eval x = (ascPochhammer ℝ k).eval x * (x + k) := by
        rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast]
      have h3 : (ascPochhammer ℝ k).eval (x + 1) =
          (ascPochhammer ℝ k).eval x * ((x + k) / x) := by
        apply mul_left_cancel₀ hx_pos.ne'
        calc x * (ascPochhammer ℝ k).eval (x + 1)
            = (ascPochhammer ℝ k).eval x * (x + k) := h1.symm.trans h2
          _ = x * ((ascPochhammer ℝ k).eval x * ((x + k) / x)) := by
              field_simp [hx_pos.ne']
      rw [h3, mul_div_cancel_left₀ _ hpx_pos.ne', add_div, div_self hx_pos.ne']
    have hstep_le : 1 + (k : ℝ) / x ≤ 1 + (k : ℝ) := by
      gcongr
      exact div_le_self (k.cast_nonneg) hx
    have hcast : (n : ℝ) + 1 + ((m + 1 : ℕ) : ℝ) = x + 1 := by dsimp [x]; push_cast; ring
    have hsplit : (ascPochhammer ℝ k).eval (x + 1) /
        (ascPochhammer ℝ k).eval ((n : ℝ) + 1) =
        ((ascPochhammer ℝ k).eval (x + 1) / (ascPochhammer ℝ k).eval x) *
          ((ascPochhammer ℝ k).eval x / (ascPochhammer ℝ k).eval ((n : ℝ) + 1)) := by
      field_simp [hpx_pos.ne']
    rw [hcast, hsplit, hstep]
    calc (1 + (k : ℝ) / x) * ((ascPochhammer ℝ k).eval x /
            (ascPochhammer ℝ k).eval ((n : ℝ) + 1))
        ≤ (1 + (k : ℝ)) * (1 + (k : ℝ)) ^ m :=
          mul_le_mul hstep_le ih
            (div_nonneg hpx_pos.le (ascPochhammer_pos k _ (by positivity)).le) (by positivity)
      _ = (1 + (k : ℝ)) ^ (m + 1) := by rw [pow_succ']

private lemma tendsto_ascPochhammer_ratio_atTop (t k : ℕ) :
    Tendsto (fun n : ℕ ↦
      (ascPochhammer ℝ k).eval ((n : ℝ) + (t : ℝ)) /
        (ascPochhammer ℝ k).eval ((n : ℝ) + 1)) atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlin : Tendsto (fun n : ℕ ↦ ((n : ℝ) + (t : ℝ) + k) / ((n : ℝ) + 1 + k)) atTop (𝓝 1) := by
      have hnum : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((t : ℝ) + (k : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_const_nhds (x := (t : ℝ) + (k : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      have hden : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (1 + (k : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_const_nhds (x := (1 : ℝ) + (k : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      have hdiv := hnum.div hden one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      simp only [Pi.div_apply]
      field_simp [hn']
      ring
    simpa [ascPochhammer_succ_right, mul_div_mul_comm] using ih.mul hlin

private lemma summable_majorant_large_order (t : ℕ) (ht : 1 ≤ t) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Summable (fun k : ℕ ↦
      (1 + (k : ℝ)) ^ (t - 1) * ((ascPochhammer ℝ k).eval (t : ℝ) / (k ! : ℝ)) * r ^ k) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp only [Finset.mem_singleton] at hk
    simp [hk]
  · set g : ℕ → ℝ := fun k ↦
      (1 + (k : ℝ)) ^ (t - 1) * ((ascPochhammer ℝ k).eval (t : ℝ) / (k ! : ℝ)) * r ^ k
    have hg_pos : ∀ k : ℕ, 0 < g k := fun k ↦ by
      dsimp [g]
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      have hp_pos := ascPochhammer_pos k (t : ℝ) ht_pos
      positivity
    refine summable_of_ratio_test_tendsto_lt_one hr1
      (Eventually.of_forall fun k ↦ (hg_pos k).ne') ?_
    have hrat_eq : ∀ k : ℕ, ‖g (k + 1)‖ / ‖g k‖ =
        ((1 + ((k + 1 : ℕ) : ℝ)) / (1 + (k : ℝ))) ^ (t - 1) *
          (((t : ℝ) + (k : ℝ)) / ((k + 1 : ℕ) : ℝ)) * r := by
      intro k
      rw [Real.norm_of_nonneg (hg_pos (k + 1)).le, Real.norm_of_nonneg (hg_pos k).le]
      dsimp [g]
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      have hp_ne : (ascPochhammer ℝ k).eval (t : ℝ) ≠ 0 := (ascPochhammer_pos k _ ht_pos).ne'
      have hk1 : (1 + (k : ℝ)) ≠ 0 := by positivity
      have hk2 : (1 + ((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hkf : (k ! : ℝ) ≠ 0 := by positivity
      have hk1f : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast,
        Nat.factorial_succ, Nat.cast_mul, pow_succ, div_pow]
      field_simp [hp_ne, hk1, hk2, hkf, hk1f, hr_pos.ne']
    simp_rw [hrat_eq]
    have h1 : Tendsto (fun k : ℕ ↦ (1 + ((k + 1 : ℕ) : ℝ)) / (1 + (k : ℝ))) atTop (𝓝 1) := by
      have ha : Tendsto (fun k : ℕ ↦ (2 : ℝ) / (k : ℝ) + 1) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
          tendsto_natCast_atTop_atTop).add tendsto_const_nhds
      have hb : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) + 1) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          tendsto_natCast_atTop_atTop).add tendsto_const_nhds
      have hdiv := ha.div hb one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with k hk
      have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      simp only [Pi.div_apply]
      push_cast
      field_simp [hk']
      ring
    have h2 : Tendsto (fun k : ℕ ↦ ((t : ℝ) + (k : ℝ)) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have ha : Tendsto (fun k : ℕ ↦ (t : ℝ) / (k : ℝ) + 1) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (t : ℝ))).div_atTop
          tendsto_natCast_atTop_atTop).add tendsto_const_nhds
      have hb : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) + 1) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          tendsto_natCast_atTop_atTop).add tendsto_const_nhds
      have hdiv := ha.div hb one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with k hk
      have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      simp only [Pi.div_apply]
      push_cast
      field_simp [hk']
      ring
    simpa using ((h1.pow (t - 1)).mul h2).mul tendsto_const_nhds

private lemma tendsto_ordinaryHypergeometric_shift_atTop (t : ℕ) (ht : 1 ≤ t) {u : ℂ}
    (hu : ‖u‖ < 1) :
    Tendsto (fun n : ℕ ↦
      ordinaryHypergeometric ((n : ℂ) + (t : ℂ)) (t : ℂ) ((n : ℂ) + 1) u)
      atTop (𝓝 ((1 - u) ^ (-(t : ℂ)))) := by
  have hsum_lim := Complex.hasSum_one_sub_cpow_neg (t : ℂ) hu
  rw [← hsum_lim.tsum_eq]
  have heq : ∀ n : ℕ,
      ordinaryHypergeometric ((n : ℂ) + (t : ℂ)) (t : ℂ) ((n : ℂ) + 1) u =
        ∑' k : ℕ,
          (((ascPochhammer ℝ k).eval ((n : ℝ) + (t : ℝ)) /
            (ascPochhammer ℝ k).eval ((n : ℝ) + 1) : ℝ) : ℂ) *
            ((ascPochhammer ℂ k).eval (t : ℂ) / (k ! : ℂ) * u ^ k) := by
    intro n
    rw [ordinaryHypergeometric_symm, ordinaryHypergeometric_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    have hcast :
        (((ascPochhammer ℝ k).eval ((n : ℝ) + (t : ℝ)) /
          (ascPochhammer ℝ k).eval ((n : ℝ) + 1) : ℝ) : ℂ) =
        (ascPochhammer ℂ k).eval ((n : ℂ) + (t : ℂ)) /
          (ascPochhammer ℂ k).eval ((n : ℂ) + 1) := by
      rw [Complex.ofReal_div, ofReal_ascPochhammer_eval, ofReal_ascPochhammer_eval]
      push_cast; rfl
    rw [hcast, smul_eq_mul]
    ring
  simp_rw [heq]
  refine tendsto_tsum_of_dominated_convergence
    (summable_majorant_large_order t ht (norm_nonneg u) hu)
    (fun k ↦ ?_) (Eventually.of_forall fun n k ↦ ?_)
  · simpa using
      ((Complex.continuous_ofReal.tendsto 1).comp (tendsto_ascPochhammer_ratio_atTop t k)).mul_const
        ((ascPochhammer ℂ k).eval (t : ℂ) / (k ! : ℂ) * u ^ k)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (ascPochhammer_pos k _ (by positivity)).le
        (ascPochhammer_pos k _ (by positivity)).le)]
    have hle := ascPochhammer_ratio_le_one_add_pow (t - 1) n k
    have ht_eq : (n : ℝ) + 1 + ((t - 1 : ℕ) : ℝ) = (n : ℝ) + (t : ℝ) := by
      rw [Nat.cast_sub ht]; push_cast; ring
    rw [ht_eq] at hle
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkf_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr k.factorial_pos
    have hnorm_rhs : ‖(ascPochhammer ℂ k).eval (t : ℂ) / (k ! : ℂ) * u ^ k‖ =
        (ascPochhammer ℝ k).eval (t : ℝ) / (k ! : ℝ) * ‖u‖ ^ k := by
      rw [← Complex.ofReal_natCast t, ← ofReal_ascPochhammer_eval, ← Complex.ofReal_natCast (k !),
        ← Complex.ofReal_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (ascPochhammer_pos k _ ht_pos).le hkf_pos.le),
        norm_pow]
    rw [hnorm_rhs]
    calc ((ascPochhammer ℝ k).eval ((n : ℝ) + (t : ℝ)) /
            (ascPochhammer ℝ k).eval ((n : ℝ) + 1)) *
          ((ascPochhammer ℝ k).eval (t : ℝ) / (k ! : ℝ) * ‖u‖ ^ k)
        ≤ (1 + (k : ℝ)) ^ (t - 1) *
            ((ascPochhammer ℝ k).eval (t : ℝ) / (k ! : ℝ) * ‖u‖ ^ k) :=
          mul_le_mul_of_nonneg_right hle
            (mul_nonneg (div_nonneg (ascPochhammer_pos k _ ht_pos).le hkf_pos.le) (by positivity))
      _ = (1 + (k : ℝ)) ^ (t - 1) *
            ((ascPochhammer ℝ k).eval (t : ℝ) / (k ! : ℝ)) * ‖u‖ ^ k := by ring

private lemma tendsto_ascPochhammer_div_factorial_atTop (t : ℕ) (ht : 1 ≤ t) :
    Tendsto (fun n : ℕ ↦
      ((ascPochhammer ℂ n).eval (t : ℂ) / (n ! : ℂ)) /
        ((n : ℂ) ^ ((t : ℤ) - 1) / (Real.Gamma t : ℂ))) atTop (𝓝 1) := by
  have hGamma : (Real.Gamma t : ℂ) = ((t - 1)! : ℂ) := by
    have h1 : (t : ℝ) = ((t - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub ht]; push_cast; ring
    rw [h1, Real.Gamma_nat_eq_factorial, Complex.ofReal_natCast]
  have hpoch_id : ∀ n : ℕ,
      (ascPochhammer ℂ n).eval (t : ℂ) / (n ! : ℂ) * ((t - 1)! : ℂ) =
        (ascPochhammer ℂ (t - 1)).eval ((n : ℂ) + 1) := by
    intro n
    have hnat : (ascPochhammer ℕ n).eval t * (t - 1)! = (n + t - 1)! := by
      have h1 : (t - 1)! * (ascPochhammer ℕ n).eval ((t - 1) + 1) = ((t - 1) + n)! := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, ← mul_assoc, ih,
            show (t - 1) + (n + 1) = ((t - 1) + n) + 1 by omega, Nat.factorial_succ]
          nlinarith
      have ht1 : (t - 1) + 1 = t := by omega
      have htn : (t - 1) + n = n + t - 1 := by omega
      rw [ht1, htn] at h1
      linarith [mul_comm ((t - 1)!) ((ascPochhammer ℕ n).eval t)]
    have hnat2 : n ! * (ascPochhammer ℕ (t - 1)).eval (n + 1) = (n + t - 1)! := by
      have h1 : n ! * (ascPochhammer ℕ (t - 1)).eval (n + 1) = (n + (t - 1))! := by
        induction (t - 1) with
        | zero => simp
        | succ m ih =>
          rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, ← mul_assoc, ih,
            show n + (m + 1) = (n + m) + 1 by omega, Nat.factorial_succ]
          nlinarith
      rwa [show n + (t - 1) = n + t - 1 by omega] at h1
    have hcast1 : ((ascPochhammer ℂ n).eval (t : ℂ)) * ((t - 1)! : ℂ) = ((n + t - 1)! : ℂ) := by
      exact_mod_cast hnat
    have hcast2 : (n ! : ℂ) * (ascPochhammer ℂ (t - 1)).eval ((n : ℂ) + 1) =
        ((n + t - 1)! : ℂ) := by
      exact_mod_cast hnat2
    have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [div_mul_eq_mul_div, hcast1, ← hcast2, mul_div_cancel_left₀ _ hnf]
  have hreal_lim :
      Tendsto (fun n : ℕ ↦
        (ascPochhammer ℝ (t - 1)).eval ((n : ℝ) + 1) / (n : ℝ) ^ (t - 1)) atTop (𝓝 1) := by
    induction (t - 1) with
    | zero => simp
    | succ m ih =>
      have hlin : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1 + (m : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (1 + (m : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add
            ((tendsto_const_nhds (x := (1 : ℝ) + (m : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        refine h1.congr' ?_
        filter_upwards [eventually_ne_atTop 0] with n hn
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        field_simp [hn']
        ring
      have hmul := ih.mul hlin
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, pow_succ]
      field_simp [hn']
  have hcomplex_lim :
      Tendsto (fun n : ℕ ↦
        (ascPochhammer ℂ (t - 1)).eval ((n : ℂ) + 1) / (n : ℂ) ^ (t - 1)) atTop (𝓝 1) := by
    have hc := (Complex.continuous_ofReal.tendsto 1).comp hreal_lim
    rw [Complex.ofReal_one] at hc
    refine hc.congr fun n ↦ ?_
    simp only [Function.comp_apply, Complex.ofReal_div, ofReal_ascPochhammer_eval,
      Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
  refine hcomplex_lim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n _
  have hpow : (n : ℂ) ^ ((t : ℤ) - 1) = (n : ℂ) ^ (t - 1) := by
    have hz : ((t : ℤ) - 1) = ((t - 1 : ℕ) : ℤ) := by omega
    rw [hz, zpow_natCast]
  rw [hGamma, hpow, div_div_eq_mul_div, hpoch_id]

private lemma sign_cast_ne_zero {c : ℝ} (hc : c ≠ 0) : (sign c : ℂ) ≠ 0 := by
  rcases lt_trichotomy c 0 with hlt | rfl | hgt
  · simp [sign_neg hlt]
  · exact absurd rfl hc
  · simp [sign_pos hgt]

private lemma norm_sign_cast_eq_one {c : ℝ} (hc : c ≠ 0) : ‖(sign c : ℂ)‖ = 1 := by
  rcases lt_trichotomy c 0 with hlt | rfl | hgt
  · simp [sign_neg hlt]
  · exact absurd rfl hc
  · simp [sign_pos hgt]

private lemma sqrt_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Complex.sqrt, Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
    Complex.ofReal_cpow hx]
  norm_num

/-- **Proposition 3.3(i) (`\label{asympJn}`)**: Large-order ($n \to \infty$) asymptotic formula
for $\overline{J}_n^c(t)$ with fixed $c \in \mathbb{R} \setminus \{0\}$ and $t \in \mathbb{N}$. -/
theorem tendsto_backDiscreteJ_atTop_order {c : ℝ} (hc : c ≠ 0) {t : ℕ} (ht : 1 ≤ t) :
    Tendsto (fun n : ℕ ↦
      backDiscreteJ n c t /
        (((sign c : ℂ) ^ n) * ((n : ℂ) ^ ((t : ℤ) - 1)) *
          (((|c| / (1 + Real.sqrt (1 + c ^ 2)) : ℝ) : ℂ) ^ n) *
          (((1 + c ^ 2 : ℝ) : ℂ) ^ (-(t : ℂ) / 2) / (Real.Gamma t : ℂ))))
      atTop (𝓝 1) := by
  set s : ℝ := Real.sqrt (1 + c ^ 2)
  have hs_gt : 1 < s := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by nlinarith [sq_pos_of_ne_zero hc])
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt
  set w : ℝ := (s - 1) / (s + 1)
  have hw_pos : 0 < w := div_pos (by linarith) (by linarith)
  have hw_lt : w < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hw_norm : ‖(-(w : ℂ))‖ < 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
    exact hw_lt
  have h1w_eq : (1 + (w : ℂ)) = (((2 * s / (s + 1) : ℝ) : ℂ)) := by
    have hs1 : s + 1 ≠ 0 := by linarith
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    congr 1; dsimp [w]; field_simp [hs1]; ring
  have hbase_pos : 0 < (1 + s) / 2 := by linarith
  have h1w_pos : 0 < 2 * s / (s + 1) := by positivity
  have hpow_t :
      (((1 + (s : ℂ)) / 2) ^ (-((t : ℂ))) * (1 - (-(w : ℂ))) ^ (-(t : ℂ))) =
        ((1 + c ^ 2 : ℝ) : ℂ) ^ (-(t : ℂ) / 2) := by
    have hbase_cast : ((1 + (s : ℂ)) / 2) = (((1 + s) / 2 : ℝ) : ℂ) := by push_cast; ring
    have hexp_t : -(t : ℂ) = ((-t : ℝ) : ℂ) := by push_cast; ring
    have hreal_pow : s ^ (-t : ℝ) = (1 + c ^ 2) ^ ((-t : ℝ) / 2) := by
      dsimp only [s]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      ring_nf
    rw [sub_neg_eq_add, h1w_eq, hbase_cast, hexp_t,
      ← Complex.ofReal_cpow hbase_pos.le, ← Complex.ofReal_cpow h1w_pos.le, ← Complex.ofReal_mul,
      ← Real.mul_rpow hbase_pos.le h1w_pos.le,
      show (1 + s) / 2 * (2 * s / (s + 1)) = s by field_simp [show s + 1 ≠ 0 by linarith]; ring,
      hreal_pow, Complex.ofReal_cpow (by positivity)]
    congr 1; push_cast; ring
  have h1w_ne : (1 - (-(w : ℂ))) ≠ 0 := by
    rw [sub_neg_eq_add, h1w_eq]
    exact Complex.ofReal_ne_zero.mpr h1w_pos.ne'
  have hhyp := (tendsto_ordinaryHypergeometric_shift_atTop t ht hw_norm).mul_const
    ((1 - (-(w : ℂ))) ^ (t : ℂ))
  have hlim_one : ((1 - (-(w : ℂ))) ^ (-(t : ℂ))) * ((1 - (-(w : ℂ))) ^ (t : ℂ)) = 1 := by
    rw [← cpow_add _ _ h1w_ne, neg_add_cancel, cpow_zero]
  rw [hlim_one] at hhyp
  have hpoch := tendsto_ascPochhammer_div_factorial_atTop t ht
  have hprod := hpoch.mul hhyp
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hsqrt_c : Complex.sqrt (1 - (-((c : ℂ) ^ 2))) = (s : ℂ) := by
    rw [sub_neg_eq_add, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
      sqrt_ofReal_nonneg (by positivity)]
  have hmob : (1 - (s : ℂ)) / (1 + (s : ℂ)) = -(w : ℂ) := by
    have hs1 : s + 1 ≠ 0 := by linarith
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_div,
      ← Complex.ofReal_neg]
    congr 1; dsimp [w]; field_simp [hs1]; ring
  have hback : backDiscreteJ n c t =
      ((c : ℂ) / 2) ^ n * ((ascPochhammer ℂ n).eval (t : ℂ) / (n ! : ℂ)) *
        (((1 + (s : ℂ)) / 2) ^ (-((n : ℂ) + (t : ℂ)))) *
        ordinaryHypergeometric ((n : ℂ) + (t : ℂ)) (t : ℂ) ((n : ℂ) + 1) (-(w : ℂ)) := by
    rw [backDiscreteJ_def, hypergeomHalfShift_def, quadraticHypergeom_def]
    dsimp only
    rw [hsqrt_c, hmob]
    push_cast
    have ha1 : 2 * (((n : ℂ) + (t : ℂ)) / 2) = (n : ℂ) + (t : ℂ) := by ring
    have ha2 : (n : ℂ) + (t : ℂ) - ((n : ℂ) + 1) + 1 = (t : ℂ) := by ring
    have ha3 : -2 * (((n : ℂ) + (t : ℂ)) / 2) = -((n : ℂ) + (t : ℂ)) := by ring
    rw [ha1, ha2, ha3]
    ring
  have hbase_split :
      ((1 + (s : ℂ)) / 2) ^ (-((n : ℂ) + (t : ℂ))) =
        ((1 + (s : ℂ)) / 2) ^ (-(n : ℂ)) * ((1 + (s : ℂ)) / 2) ^ (-(t : ℂ)) := by
    have hb_ne : (1 + (s : ℂ)) / 2 ≠ 0 := by
      exact_mod_cast (show (1 + s) / 2 ≠ 0 by linarith)
    rw [neg_add, cpow_add _ _ hb_ne]
  have hbase_n :
      ((c : ℂ) / 2) ^ n * ((1 + (s : ℂ)) / 2) ^ (-(n : ℂ)) =
        ((sign c : ℂ) ^ n) * (((|c| / (1 + s) : ℝ) : ℂ) ^ n) := by
    rw [cpow_neg, cpow_natCast, ← inv_pow, ← mul_pow, ← mul_pow]
    congr 1
    have hs1 : (1 + (s : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + s ≠ 0 by linarith)
    have hsign : (sign c : ℂ) * ((|c| : ℝ) : ℂ) = (c : ℂ) := by
      have h1 := congrArg Complex.ofReal (sign_mul_abs c)
      rw [Complex.ofReal_mul] at h1
      cases hsc : sign c <;> simp_all
    calc (c : ℂ) / 2 * ((1 + (s : ℂ)) / 2)⁻¹
        = (c : ℂ) / (1 + (s : ℂ)) := by field_simp [hs1]
      _ = (sign c : ℂ) * ((|c| / (1 + s) : ℝ) : ℂ) := by
          push_cast; rw [← mul_div_assoc, hsign]
  have hden_ne1 : (n : ℂ) ^ ((t : ℤ) - 1) ≠ 0 :=
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr hn)
  have hden_ne2 : (Real.Gamma t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
  have hden_ne3 : (((sign c : ℂ) ^ n) * (((|c| / (1 + s) : ℝ) : ℂ) ^ n)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (sign_cast_ne_zero hc))
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
        (div_ne_zero (_root_.abs_pos.mpr hc).ne' (by linarith))))
  have hden_ne4 : ((1 + c ^ 2 : ℝ) : ℂ) ^ (-(t : ℂ) / 2) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))
  have hden_ne5 : ((1 + (s : ℂ)) / 2) ^ (-(t : ℂ)) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast (show (1 + s) / 2 ≠ 0 by linarith)))
  have hden_ne6 : (1 - (-(w : ℂ))) ^ (-(t : ℂ)) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl h1w_ne)
  rw [hback, hbase_split,
    mul_right_comm (((c : ℂ) / 2) ^ n) ((ascPochhammer ℂ n).eval (t : ℂ) / (n ! : ℂ)),
    ← mul_assoc (((c : ℂ) / 2) ^ n), hbase_n, ← hpow_t]
  field_simp [hden_ne1, hden_ne2, hden_ne3, hden_ne4, hden_ne5, hden_ne6, h1w_ne]
  rw [mul_assoc _ ((1 - -(w : ℂ)) ^ (t : ℂ)), ← cpow_add _ _ h1w_ne, add_neg_cancel, cpow_zero,
    mul_one]
  field_simp [hden_ne3, Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  rw [mul_assoc _ ((sign c : ℂ) ^ n), mul_div_cancel_right₀ _ hden_ne3]

/-- **Proposition 3.3(ii) (`\label{asympJn}`)**: Large-order ($n \to \infty$) asymptotic formula
for $\overline{I}_n^c(t)$ with fixed $0 < |c| < 1$ and $t \in \mathbb{N}$. -/
theorem tendsto_backDiscreteI_atTop_order {c : ℝ} (hc0 : c ≠ 0) (hc1 : |c| < 1) {t : ℕ}
    (ht : 1 ≤ t) :
    Tendsto (fun n : ℕ ↦
      backDiscreteI n c t /
        (((sign c : ℂ) ^ n) * ((n : ℂ) ^ ((t : ℤ) - 1)) *
          (((|c| / (1 + Real.sqrt (1 - c ^ 2)) : ℝ) : ℂ) ^ n) *
          (((1 - c ^ 2 : ℝ) : ℂ) ^ (-(t : ℂ) / 2) / (Real.Gamma t : ℂ))))
      atTop (𝓝 1) := by
  have hc_sq : c ^ 2 < 1 := by nlinarith [sq_abs c, abs_nonneg c]
  set s : ℝ := Real.sqrt (1 - c ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_lt : s < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by linarith) (by nlinarith [sq_pos_of_ne_zero hc0])
  set w : ℝ := (1 - s) / (1 + s)
  have hw_pos : 0 < w := div_pos (by linarith) (by linarith)
  have hw_lt : w < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hw_norm : ‖(w : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
    exact hw_lt
  have h1w_eq : (1 - (w : ℂ)) = (((2 * s / (s + 1) : ℝ) : ℂ)) := by
    have hs1 : s + 1 ≠ 0 := by linarith
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    congr 1; dsimp [w]; field_simp [hs1]; ring
  have hbase_pos : 0 < (1 + s) / 2 := by linarith
  have h1w_pos : 0 < 2 * s / (s + 1) := by positivity
  have hpow_t :
      (((1 + (s : ℂ)) / 2) ^ (-((t : ℂ))) * (1 - (w : ℂ)) ^ (-(t : ℂ))) =
        ((1 - c ^ 2 : ℝ) : ℂ) ^ (-(t : ℂ) / 2) := by
    have hbase_cast : ((1 + (s : ℂ)) / 2) = (((1 + s) / 2 : ℝ) : ℂ) := by push_cast; ring
    have hexp_t : -(t : ℂ) = ((-t : ℝ) : ℂ) := by push_cast; ring
    have hreal_pow : s ^ (-t : ℝ) = (1 - c ^ 2) ^ ((-t : ℝ) / 2) := by
      dsimp only [s]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
      ring_nf
    rw [h1w_eq, hbase_cast, hexp_t, ← Complex.ofReal_cpow hbase_pos.le,
      ← Complex.ofReal_cpow h1w_pos.le, ← Complex.ofReal_mul,
      ← Real.mul_rpow hbase_pos.le h1w_pos.le,
      show (1 + s) / 2 * (2 * s / (s + 1)) = s by field_simp [show s + 1 ≠ 0 by linarith]; ring,
      hreal_pow, Complex.ofReal_cpow (by linarith)]
    congr 1; push_cast; ring
  have h1w_ne : (1 - (w : ℂ)) ≠ 0 := by
    rw [h1w_eq]
    exact Complex.ofReal_ne_zero.mpr h1w_pos.ne'
  have hhyp := (tendsto_ordinaryHypergeometric_shift_atTop t ht hw_norm).mul_const
    ((1 - (w : ℂ)) ^ (t : ℂ))
  have hlim_one : ((1 - (w : ℂ)) ^ (-(t : ℂ))) * ((1 - (w : ℂ)) ^ (t : ℂ)) = 1 := by
    rw [← cpow_add _ _ h1w_ne, neg_add_cancel, cpow_zero]
  rw [hlim_one] at hhyp
  have hpoch := tendsto_ascPochhammer_div_factorial_atTop t ht
  have hprod := hpoch.mul hhyp
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hsqrt_c : Complex.sqrt (1 - (c : ℂ) ^ 2) = (s : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      sqrt_ofReal_nonneg (by linarith)]
  have hmob : (1 - (s : ℂ)) / (1 + (s : ℂ)) = (w : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_div]
  have hback : backDiscreteI n c t =
      ((c : ℂ) / 2) ^ n * ((ascPochhammer ℂ n).eval (t : ℂ) / (n ! : ℂ)) *
        (((1 + (s : ℂ)) / 2) ^ (-((n : ℂ) + (t : ℂ)))) *
        ordinaryHypergeometric ((n : ℂ) + (t : ℂ)) (t : ℂ) ((n : ℂ) + 1) (w : ℂ) := by
    rw [backDiscreteI_def, hypergeomHalfShift_def, quadraticHypergeom_def]
    dsimp only
    rw [hsqrt_c, hmob]
    push_cast
    have ha1 : 2 * (((n : ℂ) + (t : ℂ)) / 2) = (n : ℂ) + (t : ℂ) := by ring
    have ha2 : (n : ℂ) + (t : ℂ) - ((n : ℂ) + 1) + 1 = (t : ℂ) := by ring
    have ha3 : -2 * (((n : ℂ) + (t : ℂ)) / 2) = -((n : ℂ) + (t : ℂ)) := by ring
    rw [ha1, ha2, ha3]
    ring
  have hbase_split :
      ((1 + (s : ℂ)) / 2) ^ (-((n : ℂ) + (t : ℂ))) =
        ((1 + (s : ℂ)) / 2) ^ (-(n : ℂ)) * ((1 + (s : ℂ)) / 2) ^ (-(t : ℂ)) := by
    have hb_ne : (1 + (s : ℂ)) / 2 ≠ 0 := by
      exact_mod_cast (show (1 + s) / 2 ≠ 0 by linarith)
    rw [neg_add, cpow_add _ _ hb_ne]
  have hbase_n :
      ((c : ℂ) / 2) ^ n * ((1 + (s : ℂ)) / 2) ^ (-(n : ℂ)) =
        ((sign c : ℂ) ^ n) * (((|c| / (1 + s) : ℝ) : ℂ) ^ n) := by
    rw [cpow_neg, cpow_natCast, ← inv_pow, ← mul_pow, ← mul_pow]
    congr 1
    have hs1 : (1 + (s : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + s ≠ 0 by linarith)
    have hsign : (sign c : ℂ) * ((|c| : ℝ) : ℂ) = (c : ℂ) := by
      have h1 := congrArg Complex.ofReal (sign_mul_abs c)
      rw [Complex.ofReal_mul] at h1
      cases hsc : sign c <;> simp_all
    calc (c : ℂ) / 2 * ((1 + (s : ℂ)) / 2)⁻¹
        = (c : ℂ) / (1 + (s : ℂ)) := by field_simp [hs1]
      _ = (sign c : ℂ) * ((|c| / (1 + s) : ℝ) : ℂ) := by
          push_cast; rw [← mul_div_assoc, hsign]
  have hden_ne1 : (n : ℂ) ^ ((t : ℤ) - 1) ≠ 0 :=
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr hn)
  have hden_ne2 : (Real.Gamma t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
  have hden_ne3 : (((sign c : ℂ) ^ n) * (((|c| / (1 + s) : ℝ) : ℂ) ^ n)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (sign_cast_ne_zero hc0))
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
        (div_ne_zero (_root_.abs_pos.mpr hc0).ne' (by linarith))))
  have hden_ne4 : ((1 - c ^ 2 : ℝ) : ℂ) ^ (-(t : ℂ) / 2) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith)))
  have hden_ne5 : ((1 + (s : ℂ)) / 2) ^ (-(t : ℂ)) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast (show (1 + s) / 2 ≠ 0 by linarith)))
  have hden_ne6 : (1 - (w : ℂ)) ^ (-(t : ℂ)) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl h1w_ne)
  rw [hback, hbase_split,
    mul_right_comm (((c : ℂ) / 2) ^ n) ((ascPochhammer ℂ n).eval (t : ℂ) / (n ! : ℂ)),
    ← mul_assoc (((c : ℂ) / 2) ^ n), hbase_n, ← hpow_t]
  field_simp [hden_ne1, hden_ne2, hden_ne3, hden_ne4, hden_ne5, hden_ne6, h1w_ne]
  rw [mul_assoc _ ((1 - (w : ℂ)) ^ (t : ℂ)), ← cpow_add _ _ h1w_ne, add_neg_cancel, cpow_zero,
    mul_one]
  field_simp [hden_ne3, Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  rw [mul_assoc _ ((sign c : ℂ) ^ n), mul_div_cancel_right₀ _ hden_ne3]

private lemma tendsto_natCast_pow_mul_rpow_zero (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ m * r ^ n) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp [hn]
  · have hlim := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
    have hlog : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr_pos hr1)
    have hcomp := hlim.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hlog)
    have hscale := hcomp.div_const ((-Real.log r) ^ m)
    rw [zero_div] at hscale
    refine hscale.congr fun n ↦ ?_
    simp only [Function.comp_apply]
    have hpow : ((n : ℝ) * -Real.log r) ^ m = (n : ℝ) ^ m * (-Real.log r) ^ m := mul_pow _ _ _
    have hexp : Real.exp (-((n : ℝ) * -Real.log r)) = r ^ n := by
      rw [show -((n : ℝ) * -Real.log r) = (n : ℝ) * Real.log r by ring, Real.exp_nat_mul,
        Real.exp_log hr_pos]
    rw [hpow, hexp]
    field_simp [pow_ne_zero m hlog.ne']

/-- **Corollary 3.4(i)**: For any $c \in \mathbb{R} \setminus \{0\}$ and fixed $t \in \mathbb{N}$,
$\overline{J}_n^c(t) \to 0$ as $n \to \infty$. -/
theorem tendsto_backDiscreteJ_zero_atTop_order {c : ℝ} (hc : c ≠ 0) {t : ℕ} (ht : 1 ≤ t) :
    Tendsto (fun n : ℕ ↦ backDiscreteJ n c t) atTop (𝓝 0) := by
  set r : ℝ := |c| / (1 + Real.sqrt (1 + c ^ 2))
  have hr0 : 0 < r := div_pos (abs_pos.mpr hc) (by positivity)
  have hr1 : r < 1 := by
    rw [div_lt_one (by positivity)]
    have habs : |c| < Real.sqrt (1 + c ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith)
    linarith
  set D : ℕ → ℂ := fun n ↦
    ((sign c : ℂ) ^ n) * ((n : ℂ) ^ ((t : ℤ) - 1)) * ((r : ℂ) ^ n) *
      (((1 + c ^ 2 : ℝ) : ℂ) ^ (-(t : ℂ) / 2) / (Real.Gamma t : ℂ))
  have hD_zero : Tendsto D atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hreal := (tendsto_natCast_pow_mul_rpow_zero (t - 1) hr0.le hr1).mul_const
      ‖((1 + c ^ 2 : ℝ) : ℂ) ^ (-(t : ℂ) / 2) / (Real.Gamma t : ℂ)‖
    rw [zero_mul] at hreal
    refine hreal.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n _
    dsimp [D]
    have hz : ((t : ℤ) - 1) = ((t - 1 : ℕ) : ℤ) := by omega
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_sign_cast_eq_one hc,
      one_pow, one_mul, hz, zpow_natCast, norm_pow, Complex.norm_natCast,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hmul := (tendsto_backDiscreteJ_atTop_order hc ht).mul hD_zero
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  dsimp [D]
  have hD_ne : D n ≠ 0 := by
    dsimp [D]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (sign_cast_ne_zero hc))
      (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hn)))
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr0.ne'))) (div_ne_zero ?_ ?_)
    · exact cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))
    · exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
  exact div_mul_cancel₀ _ hD_ne

/-- **Corollary 3.4(ii)**: For any $0 < |c| < 1$ and fixed $t \in \mathbb{N}$,
$\overline{I}_n^c(t) \to 0$ as $n \to \infty$. -/
theorem tendsto_backDiscreteI_zero_atTop_order {c : ℝ} (hc0 : c ≠ 0) (hc1 : |c| < 1) {t : ℕ}
    (ht : 1 ≤ t) :
    Tendsto (fun n : ℕ ↦ backDiscreteI n c t) atTop (𝓝 0) := by
  have hc_sq : c ^ 2 < 1 := by nlinarith [sq_abs c, abs_nonneg c]
  set r : ℝ := |c| / (1 + Real.sqrt (1 - c ^ 2))
  have hr0 : 0 < r := div_pos (abs_pos.mpr hc0) (by positivity)
  have hr1 : r < 1 := by
    rw [div_lt_one (by positivity)]
    have hs_pos : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
    linarith
  set D : ℕ → ℂ := fun n ↦
    ((sign c : ℂ) ^ n) * ((n : ℂ) ^ ((t : ℤ) - 1)) * ((r : ℂ) ^ n) *
      (((1 - c ^ 2 : ℝ) : ℂ) ^ (-(t : ℂ) / 2) / (Real.Gamma t : ℂ))
  have hD_zero : Tendsto D atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hreal := (tendsto_natCast_pow_mul_rpow_zero (t - 1) hr0.le hr1).mul_const
      ‖((1 - c ^ 2 : ℝ) : ℂ) ^ (-(t : ℂ) / 2) / (Real.Gamma t : ℂ)‖
    rw [zero_mul] at hreal
    refine hreal.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n _
    dsimp [D]
    have hz : ((t : ℤ) - 1) = ((t - 1 : ℕ) : ℤ) := by omega
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_sign_cast_eq_one hc0,
      one_pow, one_mul, hz, zpow_natCast, norm_pow, Complex.norm_natCast,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hmul := (tendsto_backDiscreteI_atTop_order hc0 hc1 ht).mul hD_zero
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  dsimp [D]
  have hD_ne : D n ≠ 0 := by
    dsimp [D]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (sign_cast_ne_zero hc0))
      (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hn)))
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr0.ne'))) (div_ne_zero ?_ ?_)
    · exact cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith)))
    · exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
  exact div_mul_cancel₀ _ hD_ne

end LargeOrderAsymptotics

/-! ### 2. Large-Time (`t → ∞`) Asymptotics (`Theorem 1.2`) -/

section LargeTimeAsymptotics

private lemma backDiscreteI_neg (n : ℕ) (c : ℂ) (t : ℤ) :
    backDiscreteI n (-c) t = (-1 : ℂ) ^ n * backDiscreteI n c t := by
  rw [backDiscreteI_def, backDiscreteI_def, neg_div, neg_pow, neg_sq]
  ring

private lemma discreteJ_neg (n : ℕ) (c : ℂ) (t : ℕ) :
    discreteJ n (-c) t = (-1 : ℂ) ^ n * discreteJ n c t := by
  rw [discreteJ_of_nonneg n (-c) (Int.natCast_nonneg t),
    discreteJ_of_nonneg n c (Int.natCast_nonneg t), neg_neg, neg_div,
    neg_eq_neg_one_mul (c / 2), mul_pow, neg_sq]
  ring_nf
  rw [mul_comm n 2, pow_mul]
  norm_num

private lemma backDiscreteJ_neg (n : ℕ) (c : ℂ) (t : ℤ) :
    backDiscreteJ n (-c) t = (-1 : ℂ) ^ n * backDiscreteJ n c t := by
  rw [backDiscreteJ_def, backDiscreteJ_def, neg_div, neg_pow, neg_sq]
  ring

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

private lemma tendsto_rlog_one_add_div :
    Tendsto (fun y : ℝ ↦ Real.log (1 + y) / y) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_log (one_ne_zero (α := ℝ))).tendsto_slope_zero
  simpa [div_eq_inv_mul, add_comm] using h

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

private lemma tendsto_rpow_one_add_mul_one_sub_cos {α : ℝ} (hα : 0 < α) (u : ℝ) :
    Tendsto (fun t : ℕ ↦ (1 + α * (1 - Real.cos (u / Real.sqrt t))) ^ (-(t : ℝ)))
      atTop (𝓝 (Real.exp (-α * u ^ 2 / 2))) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · let y : ℕ → ℝ := fun t ↦ α * (1 - Real.cos (u / Real.sqrt t))
    have hy_lim : Tendsto y atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℕ ↦ u / Real.sqrt t) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_inv_sqrt_natCast.const_mul u
      have hcos : Tendsto (fun t : ℕ ↦ Real.cos (u / Real.sqrt t)) atTop (𝓝 1) := by
        rw [← Real.cos_zero]
        exact (Real.continuous_cos.tendsto 0).comp h0
      have hsub : Tendsto (fun t : ℕ ↦ α * (1 - Real.cos (u / Real.sqrt t)))
          atTop (𝓝 (α * (1 - 1))) :=
        (tendsto_const_nhds.sub hcos).const_mul α
      simpa [y] using hsub
    have hy_pos : ∀ᶠ t : ℕ in atTop, 0 < y t := by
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
      simp only [y]
      exact mul_pos hα (sub_pos.mpr hcos_lt)
    have hlog_ratio := tendsto_rlog_one_add_div.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hy_lim
        (hy_pos.mono fun _ h ↦ h.ne'))
    let arg : ℕ → ℝ := fun t ↦ -(Real.log (1 + y t) / y t) *
      (α * ((t : ℝ) * (1 - Real.cos (u / Real.sqrt t))))
    have hexp_arg : Tendsto arg atTop (𝓝 (-α * u ^ 2 / 2)) := by
      have h1 := hlog_ratio.neg.mul ((tendsto_natCast_mul_one_sub_cos_div_sqrt u).const_mul α)
      convert h1 using 2
      · rfl
      · ring
    refine ((Real.continuous_exp.tendsto _).comp hexp_arg).congr' ?_
    filter_upwards [hy_pos] with t hy
    have hbase : 0 < 1 + y t := by linarith
    dsimp only [Function.comp, arg]
    rw [Real.rpow_def_of_pos hbase]
    congr 1
    have hy0 : y t ≠ 0 := hy.ne'
    have hy_def : y t = α * (1 - Real.cos (u / Real.sqrt t)) := rfl
    rw [neg_mul, div_mul_eq_mul_div, ← neg_div, div_eq_iff hy0, hy_def]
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

private lemma integrableOn_Ioi_inv_one_add_pow_four {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun u : ℝ ↦ (1 + α ^ 2 * u ^ 4 / 4)⁻¹) (Ioi 0) := by
  have hcont : Continuous fun u : ℝ ↦ (1 + α ^ 2 * u ^ 4 / 4)⁻¹ := by
    refine Continuous.inv₀ (by fun_prop) fun u ↦ ?_
    have : 0 ≤ α ^ 2 * u ^ 4 / 4 := by positivity
    linarith
  have h1 : IntegrableOn (fun u : ℝ ↦ (1 + α ^ 2 * u ^ 4 / 4)⁻¹) (Ioc 0 1) :=
    hcont.integrableOn_Ioc
  have h2 : IntegrableOn (fun u : ℝ ↦ (1 + α ^ 2 * u ^ 4 / 4)⁻¹) (Ioi 1) := by
    have hdom : IntegrableOn (fun u : ℝ ↦ (4 / α ^ 2) * u ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul (4 / α ^ 2)
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : (1 : ℝ) < u := hu
    have hu0 : (0 : ℝ) < u := zero_lt_one.trans hu1
    have hden_pos : 0 < 1 + α ^ 2 * u ^ 4 / 4 := by positivity
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le)]
    have hu24 : u ^ 2 ≤ u ^ 4 := by
      calc u ^ 2 = u ^ 2 * 1 := (mul_one _).symm
        _ ≤ u ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg u)
        _ = u ^ 4 := by ring
    have hlow : (α ^ 2 / 4) * u ^ 2 ≤ 1 + α ^ 2 * u ^ 4 / 4 := by
      have : 0 ≤ α ^ 2 / 4 := by positivity
      nlinarith
    have hpos_low : 0 < (α ^ 2 / 4) * u ^ 2 := by positivity
    calc (1 + α ^ 2 * u ^ 4 / 4)⁻¹ ≤ ((α ^ 2 / 4) * u ^ 2)⁻¹ :=
          inv_anti₀ hpos_low hlow
      _ = (4 / α ^ 2) * u ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hu0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [hα.ne', hu0.ne']
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h1.union h2

private lemma tendsto_backDiscreteI_atTop_time_of_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n : ℕ) :
    Tendsto (fun t : ℕ ↦
      backDiscreteI n c t /
        (((1 - c) ^ (-(t : ℝ) + 1 / 2) / Real.sqrt (2 * Real.pi * t * c) : ℝ) : ℂ))
      atTop (𝓝 1) := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  let α : ℝ := 2 * c / (Real.pi ^ 2 * (1 - c))
  have hα : 0 < α := by positivity
  let bound : ℝ → ℝ := fun u ↦ (1 + α ^ 2 * u ^ 4 / 4)⁻¹
  let F : ℕ → ℝ → ℝ := fun t u ↦
    (Ioc 0 (Real.pi * Real.sqrt t)).indicator
      (fun u ↦ Real.cos ((n : ℝ) * (u / Real.sqrt t)) *
        (1 + (c / (1 - c)) * (1 - Real.cos (u / Real.sqrt t))) ^ (-(t : ℝ))) u
  have hF_meas : ∀ t : ℕ, AEStronglyMeasurable (F t) (volume.restrict (Ioi 0)) := fun t ↦ by
    have hcont : Continuous fun u : ℝ ↦ Real.cos ((n : ℝ) * (u / Real.sqrt t)) *
        (1 + (c / (1 - c)) * (1 - Real.cos (u / Real.sqrt t))) ^ (-(t : ℝ)) := by
      refine Continuous.mul (by fun_prop) (Continuous.rpow_const (by fun_prop) fun u ↦ Or.inl ?_)
      have hcos1 := Real.cos_le_one (u / Real.sqrt t)
      have hnonneg : 0 ≤ (c / (1 - c)) * (1 - Real.cos (u / Real.sqrt t)) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    exact (hcont.aestronglyMeasurable.indicator measurableSet_Ioc).restrict
  have hF_bound : ∀ᶠ t : ℕ in atTop, ∀ᵐ u ∂volume.restrict (Ioi 0), ‖F t u‖ ≤ bound u := by
    filter_upwards [eventually_ge_atTop 2] with t ht
    refine Filter.Eventually.of_forall fun u ↦ ?_
    dsimp [F, bound]
    by_cases hu : u ∈ Ioc 0 (Real.pi * Real.sqrt t)
    · rw [indicator_of_mem hu, abs_mul]
      have hu_pos : 0 < u := hu.1
      have hu_le : u ≤ Real.pi * Real.sqrt t := hu.2
      have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hsq2 : Real.sqrt t ^ 2 = (t : ℝ) := Real.sq_sqrt (Nat.cast_nonneg t)
      have hx_nonneg : 0 ≤ u / (2 * Real.sqrt t) := by positivity
      have hx_le : u / (2 * Real.sqrt t) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]
        linarith
      have hjordan : 2 / Real.pi * (u / (2 * Real.sqrt t)) ≤ Real.sin (u / (2 * Real.sqrt t)) :=
        Real.mul_le_sin hx_nonneg hx_le
      have hsin_sq : u ^ 2 / (Real.pi ^ 2 * (t : ℝ)) ≤ Real.sin (u / (2 * Real.sqrt t)) ^ 2 := by
        have hlhs : 2 / Real.pi * (u / (2 * Real.sqrt t)) = u / (Real.pi * Real.sqrt t) := by
          field_simp [Real.pi_ne_zero, hsq.ne']
        rw [hlhs] at hjordan
        have hsq_le := pow_le_pow_left₀ (by positivity) hjordan 2
        calc u ^ 2 / (Real.pi ^ 2 * (t : ℝ)) = (u / (Real.pi * Real.sqrt t)) ^ 2 := by
              rw [div_pow, mul_pow, hsq2]
          _ ≤ Real.sin (u / (2 * Real.sqrt t)) ^ 2 := hsq_le
      have hcos_lower : 2 * u ^ 2 / (Real.pi ^ 2 * (t : ℝ)) ≤ 1 - Real.cos (u / Real.sqrt t) := by
        rw [one_sub_cos_eq, show u / Real.sqrt t / 2 = u / (2 * Real.sqrt t) by ring]
        calc 2 * u ^ 2 / (Real.pi ^ 2 * (t : ℝ)) = 2 * (u ^ 2 / (Real.pi ^ 2 * (t : ℝ))) := by ring
          _ ≤ 2 * Real.sin (u / (2 * Real.sqrt t)) ^ 2 :=
              mul_le_mul_of_nonneg_left hsin_sq zero_le_two
      have hbase_ge : 1 + α * u ^ 2 / (t : ℝ) ≤
          1 + (c / (1 - c)) * (1 - Real.cos (u / Real.sqrt t)) := by
        have hmul := mul_le_mul_of_nonneg_left hcos_lower (by positivity : 0 ≤ c / (1 - c))
        have heq : (c / (1 - c)) * (2 * u ^ 2 / (Real.pi ^ 2 * (t : ℝ))) = α * u ^ 2 / (t : ℝ) := by
          dsimp [α]; field_simp [h1c.ne', Real.pi_ne_zero]
        linarith
      have hbase_pos : 0 < 1 + α * u ^ 2 / (t : ℝ) := by positivity
      have hrpow_eq : (1 + (c / (1 - c)) * (1 - Real.cos (u / Real.sqrt t))) ^ (-(t : ℝ)) =
          ((1 + (c / (1 - c)) * (1 - Real.cos (u / Real.sqrt t))) ^ t)⁻¹ := by
        rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
      rw [abs_of_pos (Real.rpow_pos_of_pos (by linarith) _), hrpow_eq]
      have hpow_ge : 1 + α ^ 2 * u ^ 4 / 4 ≤
          (1 + (c / (1 - c)) * (1 - Real.cos (u / Real.sqrt t))) ^ t := by
        have h1 := one_add_quad_le_pow (by positivity : 0 ≤ α * u ^ 2 / (t : ℝ)) t
        have h2 : (1 + α * u ^ 2 / (t : ℝ)) ^ t ≤
            (1 + (c / (1 - c)) * (1 - Real.cos (u / Real.sqrt t))) ^ t :=
          pow_le_pow_left₀ hbase_pos.le hbase_ge t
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
      have hden_pos : 0 < 1 + α ^ 2 * u ^ 4 / 4 := by
        have : 0 ≤ α ^ 2 * u ^ 4 / 4 := by positivity
        linarith
      calc |Real.cos ((n : ℝ) * (u / Real.sqrt t))| *
            ((1 + (c / (1 - c)) * (1 - Real.cos (u / Real.sqrt t))) ^ t)⁻¹
          ≤ 1 * (1 + α ^ 2 * u ^ 4 / 4)⁻¹ :=
            mul_le_mul (Real.abs_cos_le_one _)
              (inv_anti₀ hden_pos hpow_ge) (inv_nonneg.mpr (pow_nonneg (by linarith) t)) zero_le_one
        _ = (1 + α ^ 2 * u ^ 4 / 4)⁻¹ := one_mul _
    · rw [indicator_of_notMem hu, abs_zero]
      have hden_nonneg : 0 ≤ 1 + α ^ 2 * u ^ 4 / 4 := by
        have : 0 ≤ α ^ 2 * u ^ 4 / 4 := by positivity
        linarith
      exact inv_nonneg.mpr hden_nonneg
  have hF_lim : ∀ᵐ u ∂volume.restrict (Ioi 0),
      Tendsto (fun t : ℕ ↦ F t u) atTop (𝓝 (Real.exp (-(c / (2 * (1 - c))) * u ^ 2))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    have hev_mem : ∀ᶠ t : ℕ in atTop, u ∈ Ioc 0 (Real.pi * Real.sqrt t) := by
      have htop : Tendsto (fun t : ℕ ↦ Real.pi * Real.sqrt t) atTop atTop :=
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop Real.pi_pos
      filter_upwards [eventually_ge_atTop 1, (tendsto_atTop.mp htop) u] with t _ hle
      exact ⟨hu_pos, hle⟩
    have hprod := (tendsto_cos_mul_div_sqrt n u).mul
      (tendsto_rpow_one_add_mul_one_sub_cos (by positivity : 0 < c / (1 - c)) u)
    have hlim_eq : (1 : ℝ) * Real.exp (-(c / (1 - c)) * u ^ 2 / 2) =
        Real.exp (-(c / (2 * (1 - c))) * u ^ 2) := by
      rw [one_mul]; congr 1; field_simp [h1c.ne']
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [hev_mem] with t hmem
    dsimp [F]
    rw [indicator_of_mem hmem]
  have hint_lim := tendsto_integral_filter_of_dominated_convergence bound
    (Filter.Eventually.of_forall hF_meas) hF_bound
    (integrableOn_Ioi_inv_one_add_pow_four hα) hF_lim
  have hgauss : ∫ u in Ioi (0 : ℝ), Real.exp (-(c / (2 * (1 - c))) * u ^ 2) =
      Real.sqrt (Real.pi * (1 - c) / (2 * c)) := by
    rw [integral_gaussian_Ioi (c / (2 * (1 - c)))]
    have hdiv : Real.pi / (c / (2 * (1 - c))) = 4 * (Real.pi * (1 - c) / (2 * c)) := by
      field_simp [hc0.ne', h1c.ne']; ring
    rw [hdiv, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hreal_lim : Tendsto
      (fun t : ℕ ↦ Real.sqrt (2 * c / (Real.pi * (1 - c))) * ∫ u in Ioi (0 : ℝ), F t u)
      atTop (𝓝 1) := by
    have h1 := hint_lim.const_mul (Real.sqrt (2 * c / (Real.pi * (1 - c))))
    rw [hgauss, ← Real.sqrt_mul (by positivity),
      show 2 * c / (Real.pi * (1 - c)) * (Real.pi * (1 - c) / (2 * c)) = 1 by
        field_simp [Real.pi_ne_zero, hc0.ne', h1c.ne'], Real.sqrt_one] at h1
    exact h1
  refine ((Complex.continuous_ofReal.tendsto 1).comp hreal_lim).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hsq2 : Real.sqrt t ^ 2 = (t : ℝ) := Real.sq_sqrt ht_pos.le
  rw [backDiscreteI_eq_integral n (by rwa [abs_of_pos hc0]) t]
  have hsub_int : ∫ ψ in (0 : ℝ)..Real.pi,
      (Real.cos ((n : ℝ) * ψ) : ℂ) * (1 - (c : ℂ) * (Real.cos ψ : ℂ)) ^ (-(t : ℤ)) =
      ((Real.sqrt t)⁻¹ * ((1 - c) ^ (-(t : ℝ))) * ∫ u in Ioi (0 : ℝ), F t u : ℝ) := by
    have hreal_eq : ∀ ψ : ℝ,
        (Real.cos ((n : ℝ) * ψ) : ℂ) * (1 - (c : ℂ) * (Real.cos ψ : ℂ)) ^ (-(t : ℤ)) =
          ((Real.cos ((n : ℝ) * ψ) *
            ((1 - c) ^ (-(t : ℝ)) *
              (1 + (c / (1 - c)) * (1 - Real.cos ψ)) ^ (-(t : ℝ))) : ℝ) : ℂ) := by
      intro ψ
      have h1cos : 0 < 1 - c * Real.cos ψ := by nlinarith [Real.cos_le_one ψ]
      have hfactor : 1 - c * Real.cos ψ = (1 - c) * (1 + (c / (1 - c)) * (1 - Real.cos ψ)) := by
        field_simp [h1c.ne']; ring
      have hpos2 : 0 < 1 + (c / (1 - c)) * (1 - Real.cos ψ) := by
        have := Real.cos_le_one ψ
        have : 0 ≤ (c / (1 - c)) * (1 - Real.cos ψ) := mul_nonneg (by positivity) (by linarith)
        linarith
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub,
        ← Complex.ofReal_one, ← Complex.ofReal_zpow]
      congr 1
      rw [hfactor, mul_zpow]
      norm_cast
    rw [intervalIntegral.integral_congr fun ψ _ ↦ hreal_eq ψ, intervalIntegral.integral_ofReal]
    congr 1
    have hcomp := intervalIntegral.integral_comp_div
      (f := fun ψ : ℝ ↦ Real.cos ((n : ℝ) * ψ) *
        ((1 - c) ^ (-(t : ℝ)) * (1 + (c / (1 - c)) * (1 - Real.cos ψ)) ^ (-(t : ℝ))))
      (a := 0) (b := Real.pi * Real.sqrt t) hsq.ne'
    rw [zero_div, mul_div_cancel_right₀ _ hsq.ne', smul_eq_mul] at hcomp
    have hinv_eq : ∫ ψ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * ψ) *
          ((1 - c) ^ (-(t : ℝ)) * (1 + (c / (1 - c)) * (1 - Real.cos ψ)) ^ (-(t : ℝ))) =
        (Real.sqrt t)⁻¹ * ∫ u in (0 : ℝ)..(Real.pi * Real.sqrt t),
          Real.cos ((n : ℝ) * (u / Real.sqrt t)) *
            ((1 - c) ^ (-(t : ℝ)) *
              (1 + (c / (1 - c)) * (1 - Real.cos (u / Real.sqrt t))) ^ (-(t : ℝ))) := by
      rw [hcomp, inv_mul_cancel_left₀ hsq.ne']
    have hconst : ∫ u in Ioc 0 (Real.pi * Real.sqrt t),
        Real.cos ((n : ℝ) * (u / Real.sqrt t)) *
          ((1 - c) ^ (-(t : ℝ)) *
            (1 + (c / (1 - c)) * (1 - Real.cos (u / Real.sqrt t))) ^ (-(t : ℝ))) =
        (1 - c) ^ (-(t : ℝ)) * ∫ u in Ioc 0 (Real.pi * Real.sqrt t),
          Real.cos ((n : ℝ) * (u / Real.sqrt t)) *
            (1 + (c / (1 - c)) * (1 - Real.cos (u / Real.sqrt t))) ^ (-(t : ℝ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by ring
    rw [hinv_eq, intervalIntegral.integral_of_le (by positivity), hconst,
      ← inter_eq_right.mpr (Ioc_subset_Ioi_self), ← setIntegral_indicator measurableSet_Ioc]
    ring
  change (((Real.sqrt (2 * c / (Real.pi * (1 - c))) * ∫ u in Ioi (0 : ℝ), F t u : ℝ) : ℂ)) = _
  rw [hsub_int, ← Complex.ofReal_one, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, ← Complex.ofReal_div]
  congr 1
  have hrpow_split : (1 - c) ^ (-(t : ℝ) + 1 / 2) = (1 - c) ^ (-(t : ℝ)) * Real.sqrt (1 - c) := by
    rw [Real.rpow_add h1c, Real.sqrt_eq_rpow]
  have hsqrt_split : Real.sqrt (2 * Real.pi * t * c) =
      Real.sqrt t * Real.sqrt (2 * Real.pi * c) := by
    rw [← Real.sqrt_mul ht_pos.le]; congr 1; ring
  have hamp : (1 / Real.pi) * ((Real.sqrt t)⁻¹ * (1 - c) ^ (-(t : ℝ))) /
      ((1 - c) ^ (-(t : ℝ) + 1 / 2) / Real.sqrt (2 * Real.pi * t * c)) =
      Real.sqrt (2 * c / (Real.pi * (1 - c))) := by
    rw [hrpow_split, hsqrt_split, Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (by positivity : 0 ≤ Real.pi),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have h1c_ne : (1 - c) ^ (-(t : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos h1c _).ne'
    have hsqrt_pi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsqrt_1c_ne : Real.sqrt (1 - c) ≠ 0 := (Real.sqrt_pos.mpr h1c).ne'
    field_simp [Real.pi_ne_zero, hsq.ne', h1c_ne, hsqrt_pi_ne, hsqrt_1c_ne]
    exact hpi_sq
  calc Real.sqrt (2 * c / (Real.pi * (1 - c))) * ∫ u in Ioi (0 : ℝ), F t u
      = ((1 / Real.pi) * ((Real.sqrt t)⁻¹ * (1 - c) ^ (-(t : ℝ))) /
          ((1 - c) ^ (-(t : ℝ) + 1 / 2) / Real.sqrt (2 * Real.pi * t * c))) *
          ∫ u in Ioi (0 : ℝ), F t u := by rw [hamp]
    _ = (1 / Real.pi) * ((Real.sqrt t)⁻¹ * (1 - c) ^ (-(t : ℝ)) * ∫ u in Ioi (0 : ℝ), F t u) /
          ((1 - c) ^ (-(t : ℝ) + 1 / 2) / Real.sqrt (2 * Real.pi * t * c)) := by ring

/-- **Theorem 1.2 (`\eqref{asymp3}`)**: For fixed $n \in \mathbb{N}_0$ and $c \in \mathbb{R}$ with
$0 < |c| < 1$, the backward discrete $I$-Bessel function satisfies
$$\overline{I}_n^c(t) = (\mathrm{sgn}\, c)^n \frac{(1 - |c|)^{-t + 1/2}}{\sqrt{2\pi t |c|}}
  (1 + o(1)) \qquad (t \to \infty).$$ -/
theorem tendsto_backDiscreteI_atTop_time {c : ℝ} (hc0 : c ≠ 0) (hc1 : |c| < 1) (n : ℕ) :
    Tendsto (fun t : ℕ ↦
      backDiscreteI n c t /
        (((sign c : ℂ) ^ n) *
          ((1 - |c|) ^ (-(t : ℝ) + 1 / 2) / Real.sqrt (2 * Real.pi * t * |c|) : ℝ)))
      atTop (𝓝 1) := by
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · have hpos : 0 < |c| := abs_pos.mpr hc0
    have hsign : (sign c : ℂ) ^ n = (-1 : ℂ) ^ n := by rw [sign_neg hc_neg]; simp
    refine (tendsto_backDiscreteI_atTop_time_of_pos hpos hc1 n).congr fun t ↦ ?_
    rw [abs_of_neg hc_neg, Complex.ofReal_neg, backDiscreteI_neg, hsign]
    have hpow_ne : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hpow_ne]
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  · exact absurd rfl hc0
  · have hsign : (sign c : ℂ) ^ n = 1 := by rw [sign_pos hc_pos]; simp
    rw [abs_of_pos hc_pos] at hc1
    simpa [abs_of_pos hc_pos, hsign] using tendsto_backDiscreteI_atTop_time_of_pos hc_pos hc1 n

end LargeTimeAsymptotics

end Papers.arxiv_2306_14656
