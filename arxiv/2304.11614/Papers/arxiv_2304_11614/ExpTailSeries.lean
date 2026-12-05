module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Nguyen, "On Some Series Involving
   Harmonic and Skew-Harmonic Numbers", arXiv:2304.11614, https://arxiv.org/abs/2304.11614, DOI:
   https://doi.org/10.7153/jca-2023-22-03. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Complementary
public import PaperLib.NumberTheory.Harmonic.SkewHarmonic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2304_11614.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Skew-Harmonic Series Weighted by the Exponential Tail

This module formalizes Section 2.3 of `arXiv:2304.11614v3`:
- `hasSum_skewHarmonic_mul_exp_sub_sum` and `tsum_skewHarmonic_mul_exp_sub_sum` (together with
  `expTail` variants): for all $y \in \mathbb{R}$,
  $\sum_{n=1}^\infty \widetilde{H}_n \left(e^y - \sum_{k=0}^n \frac{y^k}{k!}\right)
  = y e^y (\mathrm{Ein}(2y) - \mathrm{Ein}(y)) - \cosh y + 1$.
- `hasSum_skewHarmonic_mul_fract_factorial_exp_div` and
  `tsum_skewHarmonic_mul_fract_factorial_exp_div`:
  $\sum_{n=1}^\infty \frac{\widetilde{H}_n \{n!\, e\}}{n!}
  = e(\mathrm{Ein}(2) - \gamma) - \cosh(1) - \delta + 1$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_11614

open Filter Topology Set MeasureTheory Harmonic

/-! ### Exponential Tail Series, Bounds, and Generating Functions -/

private theorem hasSum_exp_pow_div_factorial (y : ℝ) :
    HasSum (fun k : ℕ ↦ y ^ k / (k.factorial : ℝ)) (Real.exp y) := by
  rw [← show (∑' k : ℕ, y ^ k / (k.factorial : ℝ)) = Real.exp y from by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]]
  exact (Real.summable_pow_div_factorial y).hasSum

private theorem hasSum_expTail (y : ℝ) (m : ℕ) :
    HasSum (fun j : ℕ ↦ y ^ (m + 1 + j) / ((m + 1 + j).factorial : ℝ)) (expTail y m) := by
  have h := (hasSum_nat_add_iff' (m + 1)).mpr (hasSum_exp_pow_div_factorial y)
  rw [← expTail_apply] at h
  exact h.congr_fun fun j ↦ by rw [add_comm j (m + 1)]

private theorem expTail_succ (y : ℝ) (m : ℕ) :
    expTail y (m + 1) = expTail y m - y ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  rw [expTail_apply, expTail_apply, Finset.sum_range_succ]; ring

private theorem abs_expTail_le (y : ℝ) (m : ℕ) :
    |expTail y m| ≤ Real.exp |y| * (|y| ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
  have hs := (hasSum_expTail y m).summable
  have hle : ∀ j : ℕ, |y ^ (m + 1 + j) / ((m + 1 + j).factorial : ℝ)| ≤
      (|y| ^ (m + 1) / ((m + 1).factorial : ℝ)) * (|y| ^ j / (j.factorial : ℝ)) := fun j ↦ by
    have hfac : (((m + 1).factorial : ℝ) * (j.factorial : ℝ)) ≤
        ((m + 1 + j).factorial : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (m + 1 + j))
        (Nat.factorial_mul_factorial_dvd_factorial_add (m + 1) j)
    rw [abs_div, abs_pow, Nat.abs_cast, pow_add, div_mul_div_comm]
    exact div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg (abs_nonneg y) _)
      (pow_nonneg (abs_nonneg y) _)) (by positivity) hfac
  calc |expTail y m|
      = ‖∑' j : ℕ, y ^ (m + 1 + j) / ((m + 1 + j).factorial : ℝ)‖ := by
          rw [← (hasSum_expTail y m).tsum_eq, Real.norm_eq_abs]
    _ ≤ ∑' j : ℕ, |y ^ (m + 1 + j) / ((m + 1 + j).factorial : ℝ)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' j : ℕ, (|y| ^ (m + 1) / ((m + 1).factorial : ℝ)) * (|y| ^ j / (j.factorial : ℝ)) :=
          hs.abs.tsum_le_tsum hle ((Real.summable_pow_div_factorial |y|).mul_left _)
    _ = Real.exp |y| * (|y| ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
          rw [tsum_mul_left, (hasSum_exp_pow_div_factorial |y|).tsum_eq, mul_comm]

private theorem summable_pow_div_factorial_succ (r : ℝ) :
    Summable (fun m : ℕ ↦ r ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
  (Real.summable_pow_div_factorial r).comp_injective (add_left_injective 1)

private def diagSigmaEquiv : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ where
  toFun z := (z.2.1, z.1 - z.2.1)
  invFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
  left_inv z := by
    rcases z with ⟨k, ⟨m, hm⟩⟩
    exact Sigma.ext (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hm))
      ((Fin.heq_ext_iff (by omega : m + (k - m) + 1 = k + 1)).mpr rfl)
  right_inv _ := by ext <;> simp

private theorem hasSum_expTail_sum (y : ℝ) :
    HasSum (fun m : ℕ ↦ expTail y m) (y * Real.exp y) := by
  let a : ℕ → ℕ → ℝ := fun m j ↦ y ^ (m + 1 + j) / ((m + 1 + j).factorial : ℝ)
  have ha_prod : Summable (fun p : ℕ × ℕ ↦ a p.1 p.2) := by
    refine Summable.of_norm_bounded ((summable_pow_div_factorial_succ |y|).mul_of_nonneg
      (Real.summable_pow_div_factorial |y|) (fun _ ↦ by positivity) (fun _ ↦ by positivity))
      fun p ↦ ?_
    have hfac : (((p.1 + 1).factorial : ℝ) * (p.2.factorial : ℝ)) ≤
        ((p.1 + 1 + p.2).factorial : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (p.1 + 1 + p.2))
        (Nat.factorial_mul_factorial_dvd_factorial_add (p.1 + 1) p.2)
    rw [Real.norm_eq_abs]; dsimp only [a]
    rw [abs_div, abs_pow, Nat.abs_cast, pow_add, div_mul_div_comm]
    exact div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg (abs_nonneg y) _)
      (pow_nonneg (abs_nonneg y) _)) (by positivity) hfac
  have ha_sig : Summable (fun z : Σ k : ℕ, Fin (k + 1) ↦ a (diagSigmaEquiv z).1
      (diagSigmaEquiv z).2) := (diagSigmaEquiv.summable_iff).mpr ha_prod
  have htsum : (∑' m : ℕ, expTail y m) = y * Real.exp y := by
    calc (∑' m : ℕ, expTail y m)
        = ∑' m : ℕ, ∑' j : ℕ, a m j :=
          tsum_congr fun m ↦ (hasSum_expTail y m).tsum_eq.symm
      _ = ∑' p : ℕ × ℕ, a p.1 p.2 :=
          (ha_prod.tsum_prod' fun m ↦ (hasSum_expTail y m).summable).symm
      _ = ∑' k : ℕ, ∑' m : Fin (k + 1), a m.1 (k - m.1) := by
          rw [← diagSigmaEquiv.tsum_eq (fun p : ℕ × ℕ ↦ a p.1 p.2),
            ha_sig.tsum_sigma' fun _ ↦ Summable.of_finite]; rfl
      _ = ∑' k : ℕ, y * (y ^ k / (k.factorial : ℝ)) := by
          refine tsum_congr fun k ↦ ?_
          rw [tsum_fintype]
          have hconst : ∀ m : Fin (k + 1),
              a m.1 (k - m.1) = y ^ (k + 1) / ((k + 1).factorial : ℝ) := fun m ↦ by
            have hmle : m.1 ≤ k := Nat.lt_succ_iff.mp m.2
            simp only [a, show m.1 + 1 + (k - m.1) = k + 1 by omega]
          simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
          have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hk1]
      _ = y * Real.exp y := by rw [tsum_mul_left, (hasSum_exp_pow_div_factorial y).tsum_eq]
  have hs_tail : Summable (fun m : ℕ ↦ expTail y m) :=
    Summable.of_norm_bounded ((summable_pow_div_factorial_succ |y|).mul_left (Real.exp |y|))
      fun m ↦ by simpa only [Real.norm_eq_abs] using abs_expTail_le y m
  rw [← htsum]
  exact hs_tail.hasSum

private theorem mul_sum_pow_mul_expTail (y z : ℝ) (N : ℕ) :
    (1 - z) * ∑ m ∈ Finset.range (N + 1), z ^ m * expTail y m =
      Real.exp y - (∑ m ∈ Finset.range (N + 1), (z * y) ^ m / (m.factorial : ℝ)) -
        z ^ (N + 1) * expTail y N := by
  induction N with
  | zero => rw [Finset.sum_range_one, expTail_apply, Finset.sum_range_one]; simp; ring
  | succ N ih =>
    rw [Finset.sum_range_succ _ (N + 1), mul_add, ih, Finset.sum_range_succ _ (N + 1),
      expTail_succ, pow_succ, mul_pow]
    ring

private theorem hasSum_pow_mul_expTail (y z : ℝ) (hz : |z| ≤ 1) (hz1 : z ≠ 1) :
    HasSum (fun m : ℕ ↦ z ^ m * expTail y m)
      ((Real.exp y - Real.exp (z * y)) / (1 - z)) := by
  have hbd : ∀ k m : ℕ, ‖z ^ k * expTail y m‖ ≤
      Real.exp |y| * (|y| ^ (m + 1) / ((m + 1).factorial : ℝ)) := fun k m ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ (abs_nonneg z) hz)).trans (abs_expTail_le y m)
  have hs : Summable (fun m : ℕ ↦ z ^ m * expTail y m) :=
    Summable.of_norm_bounded ((summable_pow_div_factorial_succ |y|).mul_left (Real.exp |y|))
      fun m ↦ hbd m m
  have hlim_exp : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1),
      (z * y) ^ m / (m.factorial : ℝ)) atTop (𝓝 (Real.exp (z * y))) :=
    (hasSum_exp_pow_div_factorial (z * y)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim_rem : Tendsto (fun N : ℕ ↦ z ^ (N + 1) * expTail y N) atTop (𝓝 0) :=
    squeeze_zero_norm (fun N ↦ hbd (N + 1) N) (by
      simpa using ((summable_pow_div_factorial_succ |y|).mul_left
        (Real.exp |y|)).tendsto_atTop_zero)
  have hlim_prod : Tendsto (fun N : ℕ ↦
      (1 - z) * ∑ m ∈ Finset.range (N + 1), z ^ m * expTail y m) atTop
      (𝓝 (Real.exp y - Real.exp (z * y))) := by
    rw [funext (mul_sum_pow_mul_expTail y z)]
    simpa using (tendsto_const_nhds.sub hlim_exp).sub hlim_rem
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hlim_sum : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), z ^ m * expTail y m) atTop
      (𝓝 ((Real.exp y - Real.exp (z * y)) / (1 - z))) := by
    simpa [h1z, div_eq_inv_mul] using hlim_prod.const_mul (1 - z)⁻¹
  exact hs.hasSum_iff_tendsto_nat.mpr ((tendsto_add_atTop_iff_nat 1).mp hlim_sum)

/-! ### Interchange of Sum and Integral and Evaluation -/

private theorem hasSum_skewHarmonic_mul_expTail_ne_zero {y : ℝ} (hy : y ≠ 0) :
    HasSum (fun n : ℕ ↦ Harmonic.skewHarmonic (n + 1) * expTail y (n + 1))
      (y * Real.exp y *
        (Real.complementaryExpIntegral (2 * y) - Real.complementaryExpIntegral y) -
        Real.cosh y + 1) := by
  have hs_main : Summable (fun n : ℕ ↦ Harmonic.skewHarmonic (n + 1) * expTail y (n + 1)) := by
    refine Summable.of_norm_bounded (((summable_pow_div_factorial_succ |y|).comp_injective
      (add_left_injective 1)).mul_left (Real.exp |y|)) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Harmonic.skewHarmonic_nonneg (n + 1))]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (Harmonic.skewHarmonic_le_one (n + 1))).trans (abs_expTail_le y (n + 1))
  let p : ℕ → ℝ → ℝ := fun n x ↦ ∑ k ∈ Finset.range (n + 1), (-x) ^ k
  have hp_eq : ∀ n (x : ℝ), 1 + x ≠ 0 → p n x = (1 - (-x) ^ (n + 1)) / (1 + x) := by
    intro n x hx
    have hgeom := geom_sum_mul_neg (-x) (n + 1)
    rw [sub_neg_eq_add] at hgeom
    exact eq_div_of_mul_eq hx hgeom
  let f : ℕ → C(ℝ, ℝ) := fun n ↦ ⟨fun x ↦ p n x * expTail y (n + 1), by fun_prop⟩
  let K : TopologicalSpace.Compacts ℝ := ⟨uIcc 0 1, isCompact_uIcc⟩
  have hf_norm : Summable (fun n : ℕ ↦ ‖(f n).restrict K‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (((summable_pow_div_factorial_succ |y|).comp_injective
        (add_left_injective 1)).mul_left (2 * Real.exp |y|))
    dsimp only [Function.comp_def]
    have hc : 0 ≤ 2 * Real.exp |y| * (|y| ^ (n + 1 + 1) / ((n + 1 + 1).factorial : ℝ)) := by
      positivity
    rw [ContinuousMap.norm_le _ hc]
    rintro ⟨x, hx⟩
    change x ∈ uIcc 0 1 at hx
    rw [uIcc_of_le zero_le_one] at hx
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hp_bd : |p n x| ≤ 2 := by
      rw [hp_eq n x hx1.ne', abs_div, abs_of_pos hx1]
      have hnum : |1 - (-x) ^ (n + 1)| ≤ 2 := by
        refine (abs_sub 1 ((-x) ^ (n + 1))).trans ?_
        rw [abs_one, abs_pow, abs_neg]
        linarith [(pow_le_one₀ (abs_nonneg x) (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩) :
          |x| ^ (n + 1) ≤ 1)]
      exact div_le_of_le_mul₀ (by positivity) (by positivity) (hnum.trans (by linarith [hx.1]))
    simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk, f, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul hp_bd (abs_expTail_le y (n + 1)) (abs_nonneg _) zero_le_two).trans_eq
      (by ring)
  have hterm_int : ∀ n : ℕ, (∫ x in (0 : ℝ)..1, f n x) =
      Harmonic.skewHarmonic (n + 1) * expTail y (n + 1) := fun n ↦ by
    have heq : EqOn (fun x ↦ f n x) (fun x ↦ ((1 - (-x) ^ (n + 1)) / (1 + x)) *
        expTail y (n + 1)) (uIcc 0 1) := fun x hx ↦ by
      rw [uIcc_of_le zero_le_one] at hx
      simp only [f, ContinuousMap.coe_mk, hp_eq n x (by linarith [hx.1])]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_mul_const,
      ← Harmonic.skewHarmonic_eq_integral (n + 1)]
  have htsum_lhs : (∑' n : ℕ, Harmonic.skewHarmonic (n + 1) * expTail y (n + 1)) =
      ∫ x in (0 : ℝ)..1, ∑' n : ℕ, f n x := by
    simp_rw [← hterm_int]
    exact intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hf_norm
  have hintegrand : EqOn (fun x : ℝ ↦ ∑' n : ℕ, f n x)
      (fun x : ℝ ↦ ((y * Real.exp (-x * y) * (1 + x) - (Real.exp y - Real.exp (-x * y))) /
        (1 + x) ^ 2) + y * ((Real.exp y - Real.exp (-x * y)) / (1 + x))) (uIcc 0 1) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hzx : |(-x)| ≤ 1 := by rw [abs_neg, abs_of_nonneg hx.1]; exact hx.2
    have hdiff := (hasSum_expTail_sum y).sub
      (hasSum_pow_mul_expTail y (-x) hzx (by linarith [hx.1]))
    have hshift : HasSum (fun n : ℕ ↦ expTail y (n + 1) - (-x) ^ (n + 1) * expTail y (n + 1))
        (y * Real.exp y - (Real.exp y - Real.exp (-x * y)) / (1 + x)) := by
      have h' := (hasSum_nat_add_iff' 1).mpr hdiff
      simp only [Finset.sum_range_one, pow_zero, one_mul, sub_self, sub_zero,
        sub_neg_eq_add] at h'
      exact h'.congr_fun fun n ↦ by simp [add_comm n 1]
    have hfn_eq : (fun n : ℕ ↦ f n x) = fun n : ℕ ↦
        (1 + x)⁻¹ * (expTail y (n + 1) - (-x) ^ (n + 1) * expTail y (n + 1)) := by
      ext n; simp only [f, ContinuousMap.coe_mk, hp_eq n x hx1.ne']; ring
    dsimp only
    rw [tsum_congr (congr_fun hfn_eq), (hshift.mul_left (1 + x)⁻¹).tsum_eq]
    field_simp [hx1.ne']; ring
  let g1 : ℝ → ℝ := fun x ↦
    (y * Real.exp (-x * y) * (1 + x) - (Real.exp y - Real.exp (-x * y))) / (1 + x) ^ 2
  let g2 : ℝ → ℝ := fun x ↦ y * ((Real.exp y - Real.exp (-x * y)) / (1 + x))
  have hint_g1 : IntervalIntegrable g1 volume 0 1 := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun x hx ↦ ?_)
    rw [uIcc_of_le zero_le_one] at hx; exact pow_ne_zero 2 (by linarith [hx.1])
  have hint_g2 : IntervalIntegrable g2 volume 0 1 := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.mul continuousOn_const
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_))
    rw [uIcc_of_le zero_le_one] at hx; linarith [hx.1]
  have hg1_val : (∫ x in (0 : ℝ)..1, g1 x) = 1 - Real.cosh y := by
    let F : ℝ → ℝ := fun x ↦ (Real.exp y - Real.exp (-x * y)) / (1 + x)
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (g1 x) x := fun x hx ↦ by
      rw [uIcc_of_le zero_le_one] at hx
      have hnum : HasDerivAt (fun t : ℝ ↦ Real.exp y - Real.exp (-t * y))
          (y * Real.exp (-x * y)) x := by
        have hlin : HasDerivAt (fun t : ℝ ↦ -t * y) (-y) x := by
          simpa using ((hasDerivAt_id x).neg).mul_const y
        exact ((hasDerivAt_const x (Real.exp y)).sub hlin.exp).congr_deriv (by ring)
      have hden : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add (1 : ℝ)
      exact (hnum.div hden (by linarith [hx.1])).congr_deriv (by dsimp only [g1]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g1]
    dsimp only [F]; rw [Real.cosh_eq]; norm_num; ring
  have hg2_val : (∫ x in (0 : ℝ)..1, g2 x) =
      y * Real.exp y * (Real.complementaryExpIntegral (2 * y) -
        Real.complementaryExpIntegral y) := by
    let einInt : ℝ → ℝ := fun t ↦ (1 - Real.exp (-t)) / t
    have hg2_eq : EqOn g2 (fun x ↦ (y * Real.exp y) * (y * einInt (y * (x + 1)))) (uIcc 0 1) := by
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
      have hx1' : x + 1 ≠ 0 := by linarith [hx.1]
      dsimp only [g2, einInt]
      have hexp : Real.exp y * (1 - Real.exp (-(y * (x + 1)))) =
          Real.exp y - Real.exp (-x * y) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      rw [← hexp]; field_simp [hy, hx1, hx1']; ring
    have hsub1 : (∫ x in (0 : ℝ)..1, y * einInt (y * (x + 1))) =
        ∫ u in (1 : ℝ)..2, y * einInt (y * u) := by
      rw [intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ y * einInt (y * u)) 1]; norm_num
    have hsub2 : (∫ u in (1 : ℝ)..2, y * einInt (y * u)) = ∫ t in y..(2 * y), einInt t := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.mul_integral_comp_mul_left (a := (1 : ℝ)) (b := 2) (c := y),
        mul_one, mul_comm y 2]
    have hu_ne : ∀ t ∈ uIcc y (2 * y), t ≠ 0 := fun t ht htz ↦ by
      rw [htz, mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hy (by linarith)
    have hftc : (∫ t in y..(2 * y), einInt t) =
        Real.complementaryExpIntegral (2 * y) - Real.complementaryExpIntegral y :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ Real.hasDerivAt_complementaryExpIntegral (hu_ne t ht))
        (ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) continuousOn_id hu_ne))
    rw [intervalIntegral.integral_congr hg2_eq, intervalIntegral.integral_const_mul, hsub1,
      hsub2, hftc]
  rw [← show (∑' n : ℕ, Harmonic.skewHarmonic (n + 1) * expTail y (n + 1)) =
      y * Real.exp y * (Real.complementaryExpIntegral (2 * y) -
        Real.complementaryExpIntegral y) - Real.cosh y + 1 from by
    rw [htsum_lhs, intervalIntegral.integral_congr hintegrand,
      intervalIntegral.integral_add hint_g1 hint_g2, hg1_val, hg2_val]; ring]
  exact hs_main.hasSum

/-! ### Main Theorems and Corollary for `Int.fract (n! * exp 1)` -/

/-- The skew-harmonic series weighted by the exponential Taylor tail evaluates for every real
$y$ to $y e^y (\mathrm{Ein}(2y) - \mathrm{Ein}(y)) - \cosh y + 1$ (`HasSum` form). -/
theorem hasSum_skewHarmonic_mul_exp_sub_sum (y : ℝ) :
    HasSum (fun n : ℕ ↦ Harmonic.skewHarmonic (n + 1) *
      (Real.exp y - ∑ k ∈ Finset.range (n + 2), y ^ k / (k.factorial : ℝ)))
      (y * Real.exp y *
        (Real.complementaryExpIntegral (2 * y) - Real.complementaryExpIntegral y) -
        Real.cosh y + 1) := by
  by_cases hy : y = 0
  · subst hy
    have hzero : (fun n : ℕ ↦ Harmonic.skewHarmonic (n + 1) *
        (Real.exp 0 - ∑ k ∈ Finset.range (n + 2), (0 : ℝ) ^ k / (k.factorial : ℝ))) =
        fun _ : ℕ ↦ (0 : ℝ) := by
      ext n; rw [← expTail_apply 0 (n + 1), expTail_zero_left, mul_zero]
    rw [hzero, zero_mul, mul_zero, Real.complementaryExpIntegral_zero, sub_self, Real.cosh_zero]
    norm_num
  · simpa only [← expTail_apply] using hasSum_skewHarmonic_mul_expTail_ne_zero hy

/-- The skew-harmonic series weighted by the exponential Taylor tail evaluates for every real
$y$ to $y e^y (\mathrm{Ein}(2y) - \mathrm{Ein}(y)) - \cosh y + 1$ (`tsum` form). -/
theorem tsum_skewHarmonic_mul_exp_sub_sum (y : ℝ) :
    (∑' n : ℕ, Harmonic.skewHarmonic (n + 1) *
      (Real.exp y - ∑ k ∈ Finset.range (n + 2), y ^ k / (k.factorial : ℝ))) =
      y * Real.exp y *
        (Real.complementaryExpIntegral (2 * y) - Real.complementaryExpIntegral y) -
        Real.cosh y + 1 :=
  (hasSum_skewHarmonic_mul_exp_sub_sum y).tsum_eq

/-- The skew-harmonic series weighted by `expTail y (n + 1)` (`HasSum` form). -/
theorem hasSum_skewHarmonic_mul_expTail (y : ℝ) :
    HasSum (fun n : ℕ ↦ Harmonic.skewHarmonic (n + 1) * expTail y (n + 1))
      (y * Real.exp y *
        (Real.complementaryExpIntegral (2 * y) - Real.complementaryExpIntegral y) -
        Real.cosh y + 1) := by
  simpa only [expTail_apply] using hasSum_skewHarmonic_mul_exp_sub_sum y

/-- The skew-harmonic series weighted by `expTail y (n + 1)` (`tsum` form). -/
theorem tsum_skewHarmonic_mul_expTail (y : ℝ) :
    (∑' n : ℕ, Harmonic.skewHarmonic (n + 1) * expTail y (n + 1)) =
      y * Real.exp y *
        (Real.complementaryExpIntegral (2 * y) - Real.complementaryExpIntegral y) -
        Real.cosh y + 1 :=
  (hasSum_skewHarmonic_mul_expTail y).tsum_eq

private theorem factorial_mul_pow_succ_le (m j : ℕ) :
    m.factorial * (m + 1) ^ (j + 1) ≤ (m + 1 + j).factorial := by
  induction j with
  | zero => rw [zero_add, pow_one, add_zero, Nat.factorial_succ, mul_comm]
  | succ j ih =>
    rw [← add_assoc, pow_succ (m + 1) (j + 1), ← mul_assoc, Nat.factorial_succ]
    conv_rhs => rw [mul_comm]
    exact Nat.mul_le_mul ih (by omega)

private theorem fract_factorial_mul_exp_one {m : ℕ} (hm : 1 ≤ m) :
    Int.fract ((m.factorial : ℝ) * Real.exp 1) = (m.factorial : ℝ) * expTail 1 m := by
  let q : ℤ := ∑ k ∈ Finset.range (m + 1), ((m.factorial / k.factorial : ℕ) : ℤ)
  have hq : (q : ℝ) = (m.factorial : ℝ) *
      ∑ k ∈ Finset.range (m + 1), (1 : ℝ) ^ k / (k.factorial : ℝ) := by
    simp only [q, Int.cast_sum, Int.cast_natCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hdvd : k.factorial ∣ m.factorial :=
      Nat.factorial_dvd_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [Nat.cast_div hdvd (by positivity), one_pow, mul_one_div]
  have hdiff : (m.factorial : ℝ) * Real.exp 1 - (m.factorial : ℝ) * expTail 1 m = (q : ℝ) := by
    rw [expTail_apply, mul_sub, hq]; ring
  have htail : HasSum (fun j : ℕ ↦ (m.factorial : ℝ) / ((m + 1 + j).factorial : ℝ))
      ((m.factorial : ℝ) * expTail 1 m) :=
    ((hasSum_expTail 1 m).mul_left (m.factorial : ℝ)).congr_fun fun j ↦ by
      rw [one_pow, mul_one_div]
  let r : ℝ := ((m : ℝ) + 1)⁻¹
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < m + 1))
  have hgeom : HasSum (fun j : ℕ ↦ r ^ (j + 1)) (1 / (m : ℝ)) := by
    have hg := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ r) hr1).mul_left r
    have hval : r * (1 - r)⁻¹ = 1 / (m : ℝ) := by
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      dsimp only [r]; field_simp [hm0, (by positivity : (m : ℝ) + 1 ≠ 0)]; ring
    exact (hval ▸ hg).congr_fun fun j ↦ by rw [pow_succ']
  have hle_geom : ∀ j : ℕ, (m.factorial : ℝ) / ((m + 1 + j).factorial : ℝ) ≤ r ^ (j + 1) :=
    fun j ↦ by
      dsimp only [r]
      rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast factorial_mul_pow_succ_le m j
  have hlt_one : (m.factorial : ℝ) / ((m + 1 + 1).factorial : ℝ) < r ^ (1 + 1) := by
    have hfac2 : (m + 1 + 1).factorial = m.factorial * (m + 1) * (m + 2) := by
      rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]; ring
    have hnat_lt : m.factorial * (m + 1) ^ (1 + 1) < (m + 1 + 1).factorial := by
      rw [hfac2, sq, ← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (Nat.factorial_pos m) (by omega))
    dsimp only [r]
    rw [inv_pow, ← one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hnat_lt
  have hlt : (m.factorial : ℝ) * expTail 1 m < 1 := by
    have hsum_lt := hgeom.summable.tsum_lt_tsum_of_nonneg (fun _ ↦ by positivity) hle_geom hlt_one
    rw [htail.tsum_eq, hgeom.tsum_eq] at hsum_lt
    exact hsum_lt.trans_le (div_le_one_of_le₀ (by exact_mod_cast hm) (by positivity))
  exact Int.fract_eq_iff.mpr ⟨htail.nonneg fun _ ↦ by positivity, hlt, q, hdiff⟩

/-- Evaluation of the skew-harmonic series weighted by $\{n!\, e\} / n!$ (`HasSum` form). -/
theorem hasSum_skewHarmonic_mul_fract_factorial_exp_div :
    HasSum (fun n : ℕ ↦ Harmonic.skewHarmonic (n + 1) *
      Int.fract (((n + 1).factorial : ℝ) * Real.exp 1) / ((n + 1).factorial : ℝ))
      (Real.exp 1 * (Real.complementaryExpIntegral 2 - Real.eulerMascheroniConstant) -
        Real.cosh 1 - Real.eulerGompertzConstant + 1) := by
  have hthm := hasSum_skewHarmonic_mul_expTail 1
  have hrhs : 1 * Real.exp 1 *
      (Real.complementaryExpIntegral (2 * 1) - Real.complementaryExpIntegral 1) -
      Real.cosh 1 + 1 =
      Real.exp 1 * (Real.complementaryExpIntegral 2 - Real.eulerMascheroniConstant) -
        Real.cosh 1 - Real.eulerGompertzConstant + 1 := by
    rw [Real.eulerGompertzConstant_eq_exp_mul_complementaryExpIntegral]; norm_num; ring
  rw [hrhs] at hthm
  refine hthm.congr_fun fun n ↦ ?_
  rw [fract_factorial_mul_exp_one (Nat.succ_pos n)]
  field_simp [(by positivity : ((n + 1).factorial : ℝ) ≠ 0)]

/-- Evaluation of the skew-harmonic series weighted by $\{n!\, e\} / n!$ (`tsum` form). -/
theorem tsum_skewHarmonic_mul_fract_factorial_exp_div :
    (∑' n : ℕ, Harmonic.skewHarmonic (n + 1) *
      Int.fract (((n + 1).factorial : ℝ) * Real.exp 1) / ((n + 1).factorial : ℝ)) =
      Real.exp 1 * (Real.complementaryExpIntegral 2 - Real.eulerMascheroniConstant) -
        Real.cosh 1 - Real.eulerGompertzConstant + 1 :=
  hasSum_skewHarmonic_mul_fract_factorial_exp_div.tsum_eq

end Papers.arxiv_2304_11614
