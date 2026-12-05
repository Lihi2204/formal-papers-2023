module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, "On the solution of the
   Kolmogorov-Feller equation arising in the model of biological evolution", arXiv:2305.16010
   (v1), https://arxiv.org/abs/2305.16010v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16010.StationaryAsymptotics

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stationary Laguerre Series Convergence and Polynomial Reduction

This module formalizes the pointwise convergence and finite-sum polynomial truncation of the
stationary Laguerre series `\label{Gst}` (`Vestnik_eng.tex`, lines 205 and 210–213) of Olga S.
Rozanova, *"On the solution of the Kolmogorov-Feller equation arising in the model of biological
evolution"*, `arXiv:2305.16010v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_16010.tendsto_stationarySeries_atTop`: pointwise convergence of the
  stationary Laguerre series `\label{Gst}` to `stationaryDensity p x` for all `p : KFRates` and
  `x > 0`, proved via Cauchy integral bounds, Abel summation, and Abel's power-series theorem.
* `Papers.arxiv_2305_16010.stationarySeries_eq_of_natCast`: exact finite-sum reduction of
  `\label{Gst}` to `stationaryDensity p x` on `[0, ∞)` whenever `p.α = (n : ℝ)` for an integer
  `n ≥ 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_16010

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped Real

/-! ### Stationary Series Convergence -/

private lemma ring_choose_succ_eq (α : ℝ) (n : ℕ) :
    Ring.choose α (n + 1) = (α - (n : ℝ)) / ((n + 1 : ℕ) : ℝ) * Ring.choose α n := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
    pow_zero, pow_one, smul_eq_mul, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
  simp only [Nat.cast_add, Nat.cast_one, nsmul_eq_mul, mul_one]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]

private noncomputable def binCoef (α : ℝ) (i : ℕ) : ℝ := (-1 : ℝ) ^ i * Ring.choose α i

private lemma binCoef_succ (α : ℝ) (i : ℕ) :
    binCoef α (i + 1) = (1 - (α + 1) / ((i + 1 : ℕ) : ℝ)) * binCoef α i := by
  dsimp only [binCoef]; rw [ring_choose_succ_eq, pow_succ]
  have hi : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hi]; push_cast; ring

private lemma binCoef_sub_succ (α : ℝ) (i : ℕ) :
    binCoef α i - binCoef α (i + 1) = (α + 1) / ((i + 1 : ℕ) : ℝ) * binCoef α i := by
  rw [binCoef_succ]; ring

private lemma log_div_le_sum_inv (M m : ℕ) :
    Real.log (((M + m + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) ≤
      ∑ j ∈ Finset.Ico M (M + m), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp1 : (0 : ℝ) < ((M + m + 1 : ℕ) : ℝ) := by positivity
    have hp2 : (0 : ℝ) < ((M + m + 2 : ℕ) : ℝ) := by positivity
    have hpM : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have hrat : ((M + m + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) =
        (((M + m + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) *
          (((M + m + 2 : ℕ) : ℝ) / ((M + m + 1 : ℕ) : ℝ)) := by field_simp [hpM.ne', hp1.ne']
    have hstep : Real.log (((M + m + 2 : ℕ) : ℝ) / ((M + m + 1 : ℕ) : ℝ)) ≤
        (1 : ℝ) / ((M + m + 1 : ℕ) : ℝ) :=
      (Real.log_le_sub_one_of_pos (div_pos hp2 hp1)).trans_eq (by
        push_cast; field_simp [hp1.ne']; ring)
    have hM1 : M + (m + 1) = (M + m) + 1 := by omega
    have hM2 : M + (m + 1) + 1 = M + m + 2 := by omega
    rw [hM2, hM1, Finset.sum_Ico_succ_top (by omega), hrat,
      Real.log_mul (div_pos hp1 hpM).ne' (div_pos hp2 hp1).ne']
    linarith

private lemma abs_binCoef_le {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ i ≥ 1, |binCoef α i| ≤ C * (i : ℝ) ^ (-(α + 1)) := by
  set M : ℕ := Nat.ceil α
  have hαM : α ≤ (M : ℝ) := Nat.le_ceil α
  have htail : ∀ m : ℕ, |binCoef α (M + m)| ≤
      |binCoef α M| * ((M + 1 : ℕ) : ℝ) ^ (α + 1) * ((M + m + 1 : ℕ) : ℝ) ^ (-(α + 1)) := by
    intro m
    have hrec : |binCoef α (M + m)| ≤
        |binCoef α M| * Real.exp (-(α + 1) *
          ∑ j ∈ Finset.Ico M (M + m), (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show M + (m + 1) = (M + m) + 1 by omega, binCoef_succ, abs_mul]
        have hj : α + 1 ≤ ((M + m + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hposj : (0 : ℝ) < ((M + m + 1 : ℕ) : ℝ) := by positivity
        have hexp : |1 - (α + 1) / ((M + m + 1 : ℕ) : ℝ)| ≤
            Real.exp (-((α + 1) / ((M + m + 1 : ℕ) : ℝ))) := by
          rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one hposj).mpr hj))]
          exact Real.one_sub_le_exp_neg _
        refine (mul_le_mul hexp ih (abs_nonneg _) (Real.exp_pos _).le).trans_eq ?_
        rw [Finset.sum_Ico_succ_top (by omega), ← mul_assoc, mul_comm _ (|binCoef α M|),
          mul_assoc, ← Real.exp_add]; congr 2; ring
    have hexp_le : Real.exp (-(α + 1) * ∑ j ∈ Finset.Ico M (M + m), (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤
        ((M + 1 : ℕ) : ℝ) ^ (α + 1) * ((M + m + 1 : ℕ) : ℝ) ^ (-(α + 1)) := by
      refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (log_div_le_sum_inv M m)
        (by linarith))).trans_eq ?_
      rw [mul_comm, ← Real.rpow_def_of_pos (by positivity),
        Real.div_rpow (by positivity) (by positivity),
        Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
        div_eq_mul_inv, inv_inv, mul_comm]
    calc |binCoef α (M + m)|
        ≤ |binCoef α M| * Real.exp (-(α + 1) *
            ∑ j ∈ Finset.Ico M (M + m), (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) := hrec
      _ ≤ |binCoef α M| * (((M + 1 : ℕ) : ℝ) ^ (α + 1) *
            ((M + m + 1 : ℕ) : ℝ) ^ (-(α + 1))) := by gcongr
      _ = |binCoef α M| * ((M + 1 : ℕ) : ℝ) ^ (α + 1) *
            ((M + m + 1 : ℕ) : ℝ) ^ (-(α + 1)) := by ring
  let S₀ : ℝ := ∑ j ∈ Finset.Ico 1 M, |binCoef α j| * (j : ℝ) ^ (α + 1)
  have hS₀ : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
  let C : ℝ := |binCoef α M| * ((M + 1 : ℕ) : ℝ) ^ (α + 1) + S₀ + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun i hi ↦ ?_⟩
  have hi_pos : (0 : ℝ) < (i : ℝ) := by positivity
  by_cases hiM : i < M
  · have hle : |binCoef α i| * (i : ℝ) ^ (α + 1) ≤ C := by
      have hs := Finset.single_le_sum (f := fun j ↦ |binCoef α j| * (j : ℝ) ^ (α + 1))
        (fun _ _ ↦ by positivity) (Finset.mem_Ico.mpr ⟨hi, hiM⟩)
      have : 0 ≤ |binCoef α M| * ((M + 1 : ℕ) : ℝ) ^ (α + 1) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hi_pos.le (-(α + 1)))
    rwa [mul_assoc, ← Real.rpow_add hi_pos, add_neg_cancel, Real.rpow_zero, mul_one] at hmul
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (not_lt.mp hiM)
    have hpow_le : ((i + 1 : ℕ) : ℝ) ^ (-(α + 1)) ≤ (i : ℝ) ^ (-(α + 1)) :=
      Real.rpow_le_rpow_of_nonpos hi_pos (by push_cast; linarith) (by linarith)
    have htail_i := htail m; rw [← hm] at htail_i
    have hC1 : |binCoef α M| * ((M + 1 : ℕ) : ℝ) ^ (α + 1) ≤ C := by linarith
    exact htail_i.trans (mul_le_mul hC1 hpow_le
      (Real.rpow_nonneg (by positivity) (-(α + 1))) hC_pos.le)

private lemma iteratedDeriv_const_mul_cexp (b a : ℂ) (m : ℕ) (z : ℂ) :
    iteratedDeriv m (fun w ↦ b * Complex.exp (a * w)) z = b * a ^ m * Complex.exp (a * z) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv m (fun w ↦ b * Complex.exp (a * w)) =
      fun w ↦ (b * a ^ m) * Complex.exp (a * w) from funext ih]
    have h1 : HasDerivAt (fun w : ℂ ↦ a * w) a z := by simpa using (hasDerivAt_id z).const_mul a
    rw [(h1.cexp.const_mul (b * a ^ m)).deriv, pow_succ]; ring

private lemma shifted_circle_bounds {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : z ∈ Metric.sphere (c : ℂ) (c + 1 / 2)) :
    1 / 2 ≤ ‖z‖ ∧ ‖1 + z⁻¹‖ ≤ Real.sqrt ((c + 1) / c) := by
  have hdist : ‖z - (c : ℂ)‖ = c + 1 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
  have hc_norm : ‖(c : ℂ)‖ = c := by simp [Complex.norm_real, abs_of_pos hc]
  have hlow : 1 / 2 ≤ ‖z‖ := by linarith [norm_sub_le z (c : ℂ)]
  have hzne : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hsq_sp : (z.re - c) ^ 2 + z.im ^ 2 = (c + 1 / 2) ^ 2 := by
    have hns := congrArg (· ^ 2) hdist
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hns
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
      Complex.ofReal_im] at hns; linarith
  have hsq_z : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsq_z1 : ‖z + 1‖ ^ 2 = (z.re + 1) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hid : 2 * c * ((z.re + 1) ^ 2 + z.im ^ 2) = 2 * (c + 1) * (z.re ^ 2 + z.im ^ 2) -
      2 * ((z.re - c) ^ 2 + z.im ^ 2 - (c + 1 / 2) ^ 2) - 1 / 2 := by ring
  have hsq_le : ‖1 + z⁻¹‖ ^ 2 ≤ (c + 1) / c := by
    rw [show 1 + z⁻¹ = (z + 1) / z by field_simp [hzne], norm_div, div_pow,
      div_le_div_iff₀ (by positivity) hc, hsq_z1, hsq_z]; linarith
  exact ⟨hlow, Real.le_sqrt_of_sq_le hsq_le⟩

private lemma innerLaguerreSum_eq_circleIntegral (k x : ℝ) (i : ℕ) {c : ℝ} (hc : 0 < c) :
    ((innerLaguerreSum k i x : ℝ) : ℂ) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ z in C((c : ℂ), c + 1 / 2),
        (1 + z⁻¹) ^ i * (-(k : ℂ) * Complex.exp (-(k : ℂ) * (x : ℂ) * z)) := by
  set R : ℝ := c + 1 / 2; have hR : 0 < R := by dsimp [R]; linarith
  have h0_mem : (0 : ℂ) ∈ Metric.ball (c : ℂ) R := by
    simp [Metric.mem_ball, dist_zero_left, Complex.norm_real, abs_of_pos hc, R]
  let F₀ : ℂ → ℂ := fun z ↦ -(k : ℂ) * Complex.exp (-(k : ℂ) * (x : ℂ) * z)
  let g : ℕ → ℂ → ℂ := fun s z ↦ (i.choose s : ℂ) * (z⁻¹ ^ s * F₀ z)
  have hcongr : EqOn (fun z : ℂ ↦ (1 + z⁻¹) ^ i * F₀ z)
      (fun z ↦ ∑ s ∈ Finset.range (i + 1), g s z) (Metric.sphere (c : ℂ) R) := fun z _ ↦ by
    dsimp only [g]; rw [add_comm (1 : ℂ) z⁻¹, add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by simp only [one_pow, mul_one]; ring
  have hg_int : ∀ s ∈ Finset.range (i + 1), CircleIntegrable (g s) (c : ℂ) R := fun s _ ↦ by
    refine ContinuousOn.circleIntegrable hR.le ?_
    exact continuousOn_const.mul (((continuousOn_id.inv₀ fun z hz ↦ by
      simp only [id_eq]
      exact norm_pos_iff.mp (by linarith [(shifted_circle_bounds hc hz).1])).pow s).mul
      (Continuous.continuousOn (by dsimp [F₀]; fun_prop)))
  rw [circleIntegral.integral_congr hR.le hcongr, circleIntegral.integral_fun_sum hg_int,
    Finset.mul_sum]
  have hterm : ∀ s ∈ Finset.range (i + 1),
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * (∮ z in C((c : ℂ), R), g s z) =
        if s = 0 then 0 else (i.choose s : ℂ) * ((-1 : ℂ) ^ s / (Nat.factorial (s - 1) : ℂ)) *
          (k : ℂ) ^ s * (x : ℂ) ^ (s - 1) := by
    intro s _; rcases s with _ | m
    · simp only [↓reduceIte, g, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]
      rw [((by dsimp [F₀]; fun_prop : Differentiable ℂ F₀).differentiableOn.mono
        Metric.closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hR.le, mul_zero]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      let H : ℂ → ℂ := fun z ↦ ((i.choose (m + 1) : ℂ) * F₀ z)
      have heq_s : EqOn (g (m + 1)) (fun z ↦ (1 / (z - 0) ^ (m + 1)) • H z)
          (Metric.sphere (c : ℂ) R) := fun z _ ↦ by
        dsimp only [g, H, smul_eq_mul]; rw [sub_zero, one_div, ← inv_pow]; ring
      rw [circleIntegral.integral_congr hR.le heq_s,
        DifferentiableOn.circleIntegral_one_div_sub_pow_smul
          (by dsimp [H, F₀]; fun_prop : Differentiable ℂ H).differentiableOn m h0_mem,
        show H = fun z ↦ (-(i.choose (m + 1) : ℂ) * (k : ℂ)) *
          Complex.exp ((-(k : ℂ) * (x : ℂ)) * z) from funext fun _ ↦ by dsimp [H, F₀]; ring,
        iteratedDeriv_const_mul_cexp, mul_zero, Complex.exp_zero, mul_one, smul_eq_mul]
      rw [show -(i.choose (m + 1) : ℂ) * (k : ℂ) * (-(k : ℂ) * (x : ℂ)) ^ m =
          (i.choose (m + 1) : ℂ) * (-1 : ℂ) ^ (m + 1) * (k : ℂ) ^ (m + 1) * (x : ℂ) ^ m by
        rw [show -(k : ℂ) * (x : ℂ) = (-1 : ℂ) * (k : ℂ) * (x : ℂ) by ring, mul_pow, mul_pow,
          pow_succ (-1 : ℂ), pow_succ (k : ℂ)]; ring]
      field_simp [show (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 by
        simp [Real.pi_ne_zero, Complex.I_ne_zero], Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
  rw [Finset.sum_congr rfl hterm, show Finset.range (i + 1) = insert 0 (Finset.Icc 1 i) by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_add,
    innerLaguerreSum_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by have := (Finset.mem_Icc.mp hs).1; omega)]
  push_cast; ring

private lemma norm_one_sub_exp_mul_I_le (ψ : ℝ) :
    ‖1 - Complex.exp ((ψ : ℂ) * Complex.I)‖ ≤ |ψ| := by
  have hsq : ‖1 - Complex.exp ((ψ : ℂ) * Complex.I)‖ ^ 2 ≤ |ψ| ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hns : ‖1 - ((Real.cos ψ : ℂ) + (Real.sin ψ : ℂ) * Complex.I)‖ ^ 2 =
        (1 - Real.cos ψ) ^ 2 + (-Real.sin ψ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im, zero_add]
      ring
    rw [hns, show (1 - Real.cos ψ) ^ 2 + (-Real.sin ψ) ^ 2 =
        1 - 2 * Real.cos ψ + (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) by ring,
      Real.cos_sq_add_sin_sq, show 1 - 2 * Real.cos ψ + 1 = 4 * (1 / 2 - Real.cos ψ / 2) by ring,
      ← show Real.sin (ψ / 2) ^ 2 = 1 / 2 - Real.cos ψ / 2 by
        simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.sin_sq_eq_half_sub (ψ / 2)]
    have hsin : Real.sin (ψ / 2) ^ 2 ≤ (ψ / 2) ^ 2 := by
      simpa [abs_div, sq_abs] using sq_le_sq' (neg_le_of_abs_le Real.abs_sin_le_abs)
        (le_trans (le_abs_self _) Real.abs_sin_le_abs)
    calc 4 * Real.sin (ψ / 2) ^ 2 ≤ 4 * (ψ / 2) ^ 2 := by gcongr
      _ = |ψ| ^ 2 := by rw [sq_abs]; ring
  exact le_of_sq_le_sq (by simpa [sq_abs] using hsq) (abs_nonneg ψ)

private lemma one_sub_cos_ge_sq {ψ : ℝ} (hψ : |ψ| ≤ Real.pi) :
    2 / Real.pi ^ 2 * ψ ^ 2 ≤ 1 - Real.cos ψ := by
  have h1 : 2 / Real.pi * (|ψ| / 2) ≤ Real.sin (|ψ| / 2) :=
    Real.mul_le_sin (by positivity) (by linarith)
  have hsq : (2 / Real.pi * (|ψ| / 2)) ^ 2 ≤ Real.sin (|ψ| / 2) ^ 2 := by
    have : 0 ≤ 2 / Real.pi * (|ψ| / 2) := by positivity
    nlinarith
  have hsin_abs : Real.sin (|ψ| / 2) ^ 2 = Real.sin (ψ / 2) ^ 2 := by
    rcases le_or_gt 0 ψ with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg h0, neg_div, Real.sin_neg, neg_sq]
  have hcos : 1 - Real.cos ψ = 2 * Real.sin (ψ / 2) ^ 2 := by
    have hs := Real.sin_sq_eq_half_sub (ψ / 2); rw [show 2 * (ψ / 2) = ψ by ring] at hs; linarith
  rw [hcos, ← hsin_abs, show 2 / Real.pi ^ 2 * ψ ^ 2 = 2 * (2 / Real.pi * (|ψ| / 2)) ^ 2 by
    rw [show (2 / Real.pi * (|ψ| / 2)) ^ 2 = |ψ| ^ 2 / Real.pi ^ 2 by ring, sq_abs]; ring]
  gcongr

private lemma geom_sum_Icc (w : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ i ∈ Finset.Icc 1 N, w ^ i * (w - 1) = w ^ (N + 1) - w := by
  induction N, hN using Nat.le_induction with
  | base => simp; ring
  | succ m hm ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), ih, pow_succ]; ring

private lemma abs_sum_innerLaguerreSum_le {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    ∃ C > 0, ∀ N ≥ 1, |∑ i ∈ Finset.Icc 1 N, innerLaguerreSum k i x| ≤ C * (N : ℝ) := by
  let c₀ : ℝ := 2 * k * x / Real.pi ^ 2
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let B₀ : ℝ := Real.exp (1 / 2) * k * Real.exp (k * x / 2)
  let C : ℝ := B₀ / (2 * Real.pi) * (Real.sqrt (Real.pi / c₀) + 4 / c₀) + 1
  refine ⟨C, by dsimp [C, B₀]; positivity, fun N hN ↦ ?_⟩
  set c : ℝ := (N : ℝ); set R : ℝ := c + 1 / 2
  have hc : 0 < c := by positivity
  have hR : 0 < R := by dsimp [R]; linarith
  have hR_le : R ≤ 2 * (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    dsimp [R, c]; linarith
  let F₀ : ℂ → ℂ := fun z ↦ -(k : ℂ) * Complex.exp (-(k : ℂ) * (x : ℂ) * z)
  have hint_i : ∀ i ∈ Finset.Icc 1 N,
      CircleIntegrable (fun z : ℂ ↦ (1 + z⁻¹) ^ i * F₀ z) (c : ℂ) R := fun i _ ↦ by
    refine ContinuousOn.circleIntegrable hR.le ?_
    exact ((continuousOn_const.add (continuousOn_id.inv₀ fun z hz ↦ by
      simp only [id_eq]
      exact norm_pos_iff.mp (by linarith [(shifted_circle_bounds hc hz).1]))).pow i).mul
      (Continuous.continuousOn (by dsimp [F₀]; fun_prop))
  have hsum_ci : ((∑ i ∈ Finset.Icc 1 N, innerLaguerreSum k i x : ℝ) : ℂ) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C((c : ℂ), R), (∑ i ∈ Finset.Icc 1 N, (1 + z⁻¹) ^ i) * F₀ z := by
    rw [Complex.ofReal_sum]
    simp_rw [fun i ↦ innerLaguerreSum_eq_circleIntegral k x i hc]
    rw [← Finset.mul_sum, ← circleIntegral.integral_fun_sum hint_i]
    exact congrArg _ (circleIntegral.integral_congr hR.le fun z _ ↦ by rw [Finset.sum_mul])
  have hgeom : EqOn (fun z : ℂ ↦ (∑ i ∈ Finset.Icc 1 N, (1 + z⁻¹) ^ i) * F₀ z)
      (fun z ↦ (z + 1) * (1 + z⁻¹) ^ N * F₀ z - (z + 1) * F₀ z) (Metric.sphere (c : ℂ) R) := by
    intro z hz
    have hzne : z ≠ 0 := norm_pos_iff.mp (by linarith [(shifted_circle_bounds hc hz).1])
    have hid : z⁻¹ * ∑ i ∈ Finset.Icc 1 N, (1 + z⁻¹) ^ i =
        z⁻¹ * ((z + 1) * ((1 + z⁻¹) ^ N - 1)) := by
      have hmul := geom_sum_Icc (1 + z⁻¹) hN
      rw [show (1 + z⁻¹) - 1 = z⁻¹ by ring, ← Finset.sum_mul] at hmul
      calc z⁻¹ * ∑ i ∈ Finset.Icc 1 N, (1 + z⁻¹) ^ i = (1 + z⁻¹) ^ (N + 1) - (1 + z⁻¹) := by
            rw [mul_comm]; exact hmul
        _ = (1 + z⁻¹) * ((1 + z⁻¹) ^ N - 1) := by rw [pow_succ]; ring
        _ = z⁻¹ * ((z + 1) * ((1 + z⁻¹) ^ N - 1)) := by
            rw [← mul_assoc, mul_add, inv_mul_cancel₀ hzne, mul_one]
    dsimp only; rw [mul_left_cancel₀ (inv_ne_zero hzne) hid]; ring
  let g : ℂ → ℂ := fun z ↦ (z + 1) * (1 + z⁻¹) ^ N * F₀ z
  have hkill : ∮ z in C((c : ℂ), R), (z + 1) * F₀ z = 0 :=
    ((by dsimp [F₀]; fun_prop : Differentiable ℂ fun z ↦ (z + 1) * F₀ z).differentiableOn.mono
      Metric.closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hR.le
  have hint1 : CircleIntegrable g (c : ℂ) R := ContinuousOn.circleIntegrable hR.le
    (((continuousOn_id.add continuousOn_const).mul ((continuousOn_const.add
      (continuousOn_id.inv₀ fun z hz ↦ by
        simp only [id_eq]
        exact norm_pos_iff.mp (by linarith [(shifted_circle_bounds hc hz).1]))).pow N)).mul
      (Continuous.continuousOn (by dsimp [F₀]; fun_prop)))
  have hint2 : CircleIntegrable (fun z : ℂ ↦ (z + 1) * F₀ z) (c : ℂ) R :=
    ContinuousOn.circleIntegrable hR.le (Continuous.continuousOn (by dsimp [F₀]; fun_prop))
  rw [circleIntegral.integral_congr hR.le hgeom, circleIntegral.integral_sub hint1 hint2,
    hkill, sub_zero] at hsum_ci
  have hnorm_eq := congrArg norm hsum_ci
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_I, mul_one] at hnorm_eq
  rw [hnorm_eq]
  have hci_le : ‖∮ z in C((c : ℂ), R), g z‖ ≤
      ∫ ψ in (-Real.pi)..(Real.pi), R * ‖g (circleMap (c : ℂ) R (ψ + Real.pi))‖ := by
    rw [circleIntegral]
    have h1 := intervalIntegral.norm_integral_le_integral_norm
      (f := fun θ ↦ deriv (circleMap (c : ℂ) R) θ • g (circleMap (c : ℂ) R θ)) (μ := volume)
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖deriv (circleMap (c : ℂ) R) θ • g (circleMap (c : ℂ) R θ)‖ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), R * ‖g (circleMap (c : ℂ) R θ)‖ :=
      intervalIntegral.integral_congr fun θ _ ↦ by
        rw [deriv_circleMap, smul_eq_mul, norm_mul, norm_mul, norm_circleMap_zero,
          abs_of_pos hR, Complex.norm_I, mul_one]
    have hsh := intervalIntegral.integral_comp_add_right
      (fun θ ↦ R * ‖g (circleMap (c : ℂ) R θ)‖) Real.pi (a := -Real.pi) (b := Real.pi)
    rw [neg_add_cancel, ← two_mul Real.pi] at hsh
    exact h1.trans_eq (h2.trans hsh.symm)
  let a : ℝ := c₀ * (N : ℝ); have ha : 0 < a := mul_pos hc₀ hc
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hpt : ∀ ψ ∈ uIcc (-Real.pi) Real.pi,
      R * ‖g (circleMap (c : ℂ) R (ψ + Real.pi))‖ ≤
        R * B₀ * ((1 / 2 + R * |ψ|) * Real.exp (-a * ψ ^ 2)) := by
    intro ψ hψ; rw [uIcc_of_le (by linarith [Real.pi_pos])] at hψ
    set z : ℂ := circleMap (c : ℂ) R (ψ + Real.pi)
    have hz_mem : z ∈ Metric.sphere (c : ℂ) R := circleMap_mem_sphere (c : ℂ) hR.le _
    have hz_eq : z = (c : ℂ) - (R : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by
      dsimp only [z, circleMap]
      rw [add_comm ψ Real.pi, Complex.ofReal_add Real.pi ψ, add_mul, Complex.exp_add,
        Complex.exp_pi_mul_I]; ring
    have hz_pow : ‖1 + z⁻¹‖ ^ N ≤ Real.exp (1 / 2) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (shifted_circle_bounds hc hz_mem).2 N).trans ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ N, ← Real.rpow_mul (by positivity)]
      have hadd1 : (c + 1) / c ≤ Real.exp (1 / c) := by
        rw [show (c + 1) / c = 1 / c + 1 by field_simp [hc.ne']; ring]
        exact Real.add_one_le_exp (1 / c)
      refine (Real.rpow_le_rpow (by positivity) hadd1 (by positivity)).trans_eq ?_
      rw [← Real.exp_mul, show (1 / c) * ((1 / 2 : ℝ) * (N : ℝ)) = 1 / 2 by
        dsimp [c]; field_simp [hc.ne']]
    have hz1 : ‖z + 1‖ ≤ 1 / 2 + R * |ψ| := by
      rw [show z + 1 = ((1 / 2 : ℝ) : ℂ) + (R : ℂ) * (1 - Complex.exp ((ψ : ℂ) * Complex.I)) by
        rw [hz_eq]; dsimp [R]; push_cast; ring]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
      gcongr; exact norm_one_sub_exp_mul_I_le ψ
    have hz_re : -1 / 2 + R * (2 / Real.pi ^ 2 * ψ ^ 2) ≤ z.re := by
      have hre : z.re = c - R * Real.cos ψ := by
        rw [hz_eq, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_mul_I, Complex.add_re,
          Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
          Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      rw [hre, show c - R * Real.cos ψ = -1 / 2 + R * (1 - Real.cos ψ) by dsimp [R]; ring]
      gcongr; exact one_sub_cos_ge_sq (abs_le.mpr hψ)
    have hF₀ : ‖F₀ z‖ ≤ k * Real.exp (k * x / 2) * Real.exp (-a * ψ ^ 2) := by
      dsimp only [F₀]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, Complex.norm_exp,
        show (-(k : ℂ) * (x : ℂ) * z).re = -(k * x) * z.re by simp [mul_assoc]]
      have hRN : (N : ℝ) ≤ R := by dsimp [R, c]; linarith
      have ha_le : a * ψ ^ 2 ≤ R * (2 * k * x / Real.pi ^ 2 * ψ ^ 2) := by
        change (c₀ * (N : ℝ)) * ψ ^ 2 ≤ R * (c₀ * ψ ^ 2)
        calc (c₀ * (N : ℝ)) * ψ ^ 2 = ((N : ℝ) * c₀) * ψ ^ 2 := by ring
          _ ≤ (R * c₀) * ψ ^ 2 := by gcongr
          _ = R * (c₀ * ψ ^ 2) := by ring
      have hmul := mul_le_mul_of_nonneg_left hz_re (mul_nonneg hk.le hx.le)
      have h1 : -(k * x) * z.re ≤ (k * x) * (1 / 2 - R * (2 / Real.pi ^ 2 * ψ ^ 2)) := by
        linarith
      have h2 : (k * x) * (1 / 2 - R * (2 / Real.pi ^ 2 * ψ ^ 2)) =
          k * x / 2 - R * (2 * k * x / Real.pi ^ 2 * ψ ^ 2) := by ring
      have hexp := Real.exp_le_exp.mpr (by linarith : -(k * x) * z.re ≤ k * x / 2 - a * ψ ^ 2)
      refine (mul_le_mul_of_nonneg_left hexp hk.le).trans_eq ?_
      rw [sub_eq_add_neg, Real.exp_add]; ring_nf
    calc R * ‖g z‖ = R * (‖z + 1‖ * ‖1 + z⁻¹‖ ^ N * ‖F₀ z‖) := by
          dsimp [g]; rw [norm_mul, norm_mul, norm_pow]
      _ ≤ R * ((1 / 2 + R * |ψ|) * Real.exp (1 / 2) *
            (k * Real.exp (k * x / 2) * Real.exp (-a * ψ ^ 2))) := by gcongr
      _ = R * B₀ * ((1 / 2 + R * |ψ|) * Real.exp (-a * ψ ^ 2)) := by dsimp [B₀]; ring
  have hint_g : IntervalIntegrable (fun ψ : ℝ ↦ R * ‖g (circleMap (c : ℂ) R (ψ + Real.pi))‖)
      volume (-Real.pi) Real.pi := by
    have hcont_g : ContinuousOn g (Metric.sphere (c : ℂ) R) :=
      ((continuousOn_id.add continuousOn_const).mul ((continuousOn_const.add
        (continuousOn_id.inv₀ fun z hz ↦ by
          simp only [id_eq]
          exact norm_pos_iff.mp (by linarith [(shifted_circle_bounds hc hz).1]))).pow N)).mul
        (Continuous.continuousOn (by dsimp [F₀]; fun_prop))
    have hcont_comp : Continuous fun ψ : ℝ ↦ R * ‖g (circleMap (c : ℂ) R (ψ + Real.pi))‖ :=
      Continuous.mul continuous_const
        (hcont_g.comp_continuous
          (by fun_prop : Continuous fun ψ : ℝ ↦ circleMap (c : ℂ) R (ψ + Real.pi))
          fun ψ ↦ circleMap_mem_sphere (c : ℂ) hR.le _).norm
    exact hcont_comp.intervalIntegrable (-Real.pi) Real.pi
  have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint_g
    (Continuous.intervalIntegrable
      (by fun_prop : Continuous fun ψ : ℝ ↦ R * B₀ * ((1 / 2 + R * |ψ|) * Real.exp (-a * ψ ^ 2)))
      _ _)
    fun ψ hψ ↦ hpt ψ (by rwa [uIcc_of_le (by linarith [Real.pi_pos])])
  conv_rhs at hmono => rw [intervalIntegral.integral_const_mul]
  have hint_A : ∫ ψ in (-Real.pi)..(Real.pi), (1 / 2 : ℝ) * Real.exp (-a * ψ ^ 2) ≤
      1 / 2 * Real.sqrt (Real.pi / a) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le
      (by linarith [Real.pi_pos])]
    have hle := setIntegral_le_integral (integrable_exp_neg_mul_sq ha)
      (Eventually.of_forall fun ψ ↦ (Real.exp_pos _).le) (s := Ioc (-Real.pi) Real.pi)
    rw [integral_gaussian a] at hle; exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hint_B : ∫ ψ in (-Real.pi)..(Real.pi), R * |ψ| * Real.exp (-a * ψ ^ 2) ≤ R / a := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals (a := -Real.pi) (b := 0)
      (c := Real.pi) (μ := volume)
      ((by fun_prop : Continuous fun ψ : ℝ ↦ R * |ψ| * Real.exp (-a * ψ ^ 2)).intervalIntegrable
        (-Real.pi) 0)
      ((by fun_prop : Continuous fun ψ : ℝ ↦ R * |ψ| * Real.exp (-a * ψ ^ 2)).intervalIntegrable
        0 Real.pi)).symm
    have hleft : ∫ ψ in (-Real.pi)..0, R * |ψ| * Real.exp (-a * ψ ^ 2) =
        ∫ ψ in (0 : ℝ)..Real.pi, R * ψ * Real.exp (-a * ψ ^ 2) := by
      have hcongr : EqOn (fun ψ : ℝ ↦ R * |ψ| * Real.exp (-a * ψ ^ 2))
          (fun ψ ↦ R * (-ψ) * Real.exp (-a * (-ψ) ^ 2)) (uIcc (-Real.pi) 0) := fun ψ hψ ↦ by
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at hψ
        dsimp only; rw [abs_of_nonpos hψ.2, neg_sq]
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_comp_neg (fun ψ : ℝ ↦ R * ψ * Real.exp (-a * ψ ^ 2))]
      simp only [neg_zero, neg_neg]
    have hright : ∫ ψ in (0 : ℝ)..Real.pi, R * |ψ| * Real.exp (-a * ψ ^ 2) =
        ∫ ψ in (0 : ℝ)..Real.pi, R * ψ * Real.exp (-a * ψ ^ 2) :=
      intervalIntegral.integral_congr fun ψ hψ ↦ by
        rw [uIcc_of_le Real.pi_pos.le] at hψ; rw [abs_of_nonneg hψ.1]
    have hftc : ∫ ψ in (0 : ℝ)..Real.pi, ψ * Real.exp (-a * ψ ^ 2) =
        (2 * a)⁻¹ * (1 - Real.exp (-a * Real.pi ^ 2)) := by
      let F : ℝ → ℝ := fun ψ ↦ -(2 * a)⁻¹ * Real.exp (-a * ψ ^ 2)
      have hd : ∀ ψ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt F (ψ * Real.exp (-a * ψ ^ 2)) ψ := by
        intro ψ _
        refine (((hasDerivAt_pow 2 ψ).const_mul (-a)).exp.const_mul (-(2 * a)⁻¹)).congr_deriv ?_
        simp only [Nat.cast_ofNat]
        field_simp [ha.ne']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable
          (by fun_prop : Continuous fun ψ : ℝ ↦ ψ * Real.exp (-a * ψ ^ 2)) _ _)]
      dsimp only [F]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, Real.exp_zero, mul_one]; ring
    rw [hsplit, hleft, hright, show (∫ ψ in (0 : ℝ)..Real.pi, R * ψ * Real.exp (-a * ψ ^ 2)) +
        (∫ ψ in (0 : ℝ)..Real.pi, R * ψ * Real.exp (-a * ψ ^ 2)) =
        2 * R * ∫ ψ in (0 : ℝ)..Real.pi, ψ * Real.exp (-a * ψ ^ 2) by
      simp_rw [mul_assoc R, intervalIntegral.integral_const_mul]; ring, hftc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by linarith [Real.exp_pos (-a * Real.pi ^ 2)] : 1 - Real.exp (-a * Real.pi ^ 2) ≤ 1)
      (by positivity)) (by positivity)).trans_eq (by field_simp [ha.ne'])
  have hint_sum : ∫ ψ in (-Real.pi)..(Real.pi), (1 / 2 + R * |ψ|) * Real.exp (-a * ψ ^ 2) ≤
      1 / 2 * Real.sqrt (Real.pi / a) + R / a := by
    rw [show (fun ψ : ℝ ↦ (1 / 2 + R * |ψ|) * Real.exp (-a * ψ ^ 2)) =
        fun ψ ↦ (1 / 2 : ℝ) * Real.exp (-a * ψ ^ 2) + R * |ψ| * Real.exp (-a * ψ ^ 2)
        from funext fun _ ↦ by ring, intervalIntegral.integral_add
      (Continuous.intervalIntegrable
        (by fun_prop : Continuous fun ψ : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-a * ψ ^ 2)) _ _)
      (Continuous.intervalIntegrable
        (by fun_prop : Continuous fun ψ : ℝ ↦ R * |ψ| * Real.exp (-a * ψ ^ 2)) _ _)]
    exact add_le_add hint_A hint_B
  have hsqrt_le : Real.sqrt (Real.pi / a) ≤ Real.sqrt (Real.pi / c₀) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le hc₀
      (by dsimp [a]; nlinarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]))
  have hRa_le : R / a ≤ 2 / c₀ := by
    rw [show R / a = (R / (N : ℝ)) / c₀ by dsimp [a]; field_simp [hc.ne', hc₀.ne']]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hc).mpr hR_le) hc₀.le
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C((c : ℂ), R), g z‖
      ≤ (2 * Real.pi)⁻¹ * (R * B₀ * (1 / 2 * Real.sqrt (Real.pi / a) + R / a)) :=
        mul_le_mul_of_nonneg_left
          (hci_le.trans (hmono.trans (mul_le_mul_of_nonneg_left hint_sum (by positivity))))
          (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * (2 * (N : ℝ) * B₀ * (1 / 2 * Real.sqrt (Real.pi / c₀) + 2 / c₀)) := by
        gcongr
    _ = B₀ / (2 * Real.pi) * (Real.sqrt (Real.pi / c₀) + 4 / c₀) * (N : ℝ) := by ring
    _ ≤ C * (N : ℝ) := by dsimp [C]; nlinarith

private lemma abel_sum_id (b a T : ℕ → ℝ) (hT0 : T 0 = 0)
    (hT : ∀ i : ℕ, T (i + 1) - T i = a (i + 1)) :
    ∀ N ≥ 1, ∑ i ∈ Finset.Icc 1 N, b i * a i =
      b N * T N + ∑ i ∈ Finset.Ico 1 N, (b i - b (i + 1)) * T i := fun N hN ↦ by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]
    rw [show a 1 = T 1 by linarith [hT 0, hT0]]
  | succ N hN ih =>
    rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), ih, Finset.sum_Ico_succ_top hN, ← hT N]; ring

private lemma tendsto_tsum_pow_of_tendsto_partialSum {c S : ℕ → ℝ} {L : ℝ} (hc0 : c 0 = 0)
    (hS0 : S 0 = 0) (hS : ∀ i : ℕ, S (i + 1) - S i = c (i + 1))
    (hlim : Tendsto S atTop (𝓝 L)) {r : ℝ → ℝ}
    (hr0 : ∀ᶠ t in atTop, 0 ≤ r t) (hr1 : ∀ᶠ t in atTop, r t < 1)
    (hr_tend : Tendsto r atTop (𝓝 1))
    (hsumm : ∀ᶠ t in atTop, Summable fun i : ℕ ↦ c i * r t ^ i) :
    Tendsto (fun t ↦ ∑' i : ℕ, c i * r t ^ i) atTop (𝓝 L) := by
  have hfin : ∀ (u : ℝ) (N : ℕ), ∑ i ∈ Finset.range (N + 1), c i * u ^ i - L =
      (S N - L) * u ^ N + (1 - u) * ∑ i ∈ Finset.range N, (S i - L) * u ^ i := fun u N ↦ by
    induction N with
    | zero => simp [hc0, hS0]
    | succ N ih =>
      rw [Finset.sum_range_succ (fun i ↦ c i * u ^ i),
        Finset.sum_range_succ (fun i ↦ (S i - L) * u ^ i),
        show c (N + 1) = S (N + 1) - S N from (hS N).symm]
      linear_combination ih
  have hgeo_ico : ∀ (u : ℝ) {M N : ℕ}, M ≤ N →
      (1 - u) * ∑ i ∈ Finset.Ico M N, u ^ i = u ^ M - u ^ N := fun u {M N} hMN ↦ by
    induction N, hMN using Nat.le_induction with
    | base => simp
    | succ N hMN ih => rw [Finset.sum_Ico_succ_top hMN, mul_add, ih]; ring
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  let K : ℝ := ∑ i ∈ Finset.range M, |S i - L|
  have h1r_tend : Tendsto (fun t ↦ (1 - r t) * K) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hr_tend).mul tendsto_const_nhds
  obtain ⟨t₁, ht₁⟩ := Metric.tendsto_atTop.mp h1r_tend (ε / 2) (half_pos hε)
  obtain ⟨t₂, ht₂⟩ := eventually_atTop.mp (hr0.and (hr1.and hsumm))
  refine ⟨max t₁ t₂, fun t ht ↦ ?_⟩
  obtain ⟨ht0, ht1, htc⟩ := ht₂ t (le_trans (le_max_right _ _) ht)
  have ht1_bd := ht₁ t (le_trans (le_max_left _ _) ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht1.le)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))] at ht1_bd
  have hbound_N : ∀ N ≥ M, |∑ i ∈ Finset.range (N + 1), c i * r t ^ i - L| ≤
      |S N - L| * r t ^ N + ((1 - r t) * K + ε / 2) := fun N hMN ↦ by
    rw [hfin (r t) N, ← Finset.sum_range_add_sum_Ico _ hMN, mul_add]
    have h1 : |(S N - L) * r t ^ N| = |S N - L| * r t ^ N := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 N)]
    have h2 : |(1 - r t) * ∑ i ∈ Finset.range M, (S i - L) * r t ^ i| ≤ (1 - r t) * K := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1.le)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ ?_)) (sub_nonneg.mpr ht1.le)
      rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 i)]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht0 ht1.le)
    have h3 : |(1 - r t) * ∑ i ∈ Finset.Ico M N, (S i - L) * r t ^ i| ≤ ε / 2 := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1.le)]
      calc (1 - r t) * |∑ i ∈ Finset.Ico M N, (S i - L) * r t ^ i|
          ≤ (1 - r t) * ∑ i ∈ Finset.Ico M N, |S i - L| * r t ^ i := by
            gcongr; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 i)]
        _ ≤ (1 - r t) * ∑ i ∈ Finset.Ico M N, (ε / 2) * r t ^ i := by
            gcongr with i hi
            exact (by simpa [Real.dist_eq] using (hM i (Finset.mem_Ico.mp hi).1).le)
        _ = (ε / 2) * ((1 - r t) * ∑ i ∈ Finset.Ico M N, r t ^ i) := by
            rw [← Finset.mul_sum]; ring
        _ = (ε / 2) * (r t ^ M - r t ^ N) := by rw [hgeo_ico (r t) hMN]
        _ ≤ (ε / 2) * 1 := by
            gcongr; linarith [pow_le_one₀ ht0 ht1.le (n := M), pow_nonneg ht0 N]
        _ = ε / 2 := mul_one _
    calc |(S N - L) * r t ^ N + ((1 - r t) * ∑ i ∈ Finset.range M, (S i - L) * r t ^ i +
            (1 - r t) * ∑ i ∈ Finset.Ico M N, (S i - L) * r t ^ i)|
        ≤ |(S N - L) * r t ^ N| + |(1 - r t) * ∑ i ∈ Finset.range M, (S i - L) * r t ^ i| +
            |(1 - r t) * ∑ i ∈ Finset.Ico M N, (S i - L) * r t ^ i| := by
          linarith [abs_add_le ((S N - L) * r t ^ N)
            ((1 - r t) * ∑ i ∈ Finset.range M, (S i - L) * r t ^ i +
              (1 - r t) * ∑ i ∈ Finset.Ico M N, (S i - L) * r t ^ i),
            abs_add_le ((1 - r t) * ∑ i ∈ Finset.range M, (S i - L) * r t ^ i)
              ((1 - r t) * ∑ i ∈ Finset.Ico M N, (S i - L) * r t ^ i)]
      _ ≤ |S N - L| * r t ^ N + ((1 - r t) * K + ε / 2) := by linarith
  have hlim_l : Tendsto (fun N : ℕ ↦ |∑ i ∈ Finset.range (N + 1), c i * r t ^ i - L|) atTop
      (𝓝 |∑' i : ℕ, c i * r t ^ i - L|) :=
    (((htc.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub_const L).abs)
  have hlim_r : Tendsto (fun N : ℕ ↦ |S N - L| * r t ^ N + ((1 - r t) * K + ε / 2)) atTop
      (𝓝 ((1 - r t) * K + ε / 2)) := by
    have h0 : Tendsto (fun N : ℕ ↦ |S N - L| * r t ^ N) atTop (𝓝 0) := by
      simpa using ((hlim.sub_const L).abs).mul (tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht1)
    simpa using h0.add tendsto_const_nhds
  have htsum_bd : |∑' i : ℕ, c i * r t ^ i - L| ≤ (1 - r t) * K + ε / 2 :=
    le_of_tendsto_of_tendsto hlim_l hlim_r (eventually_atTop.mpr ⟨M, hbound_N⟩)
  rw [Real.dist_eq]; linarith

/-- Pointwise convergence of the stationary Laguerre series `\label{Gst}` (`Vestnik_eng.tex`,
lines 210–213) to `stationaryDensity p x` for all `p : KFRates` and `x > 0`. -/
theorem tendsto_stationarySeries_atTop (p : KFRates) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N ↦ Real.exp (-(p.k * x)) * ∑ i ∈ Finset.Icc 1 N, stationarySeriesTerm p x i)
      atTop (𝓝 (stationaryDensity p x)) := by
  let a : ℕ → ℝ := fun i ↦ innerLaguerreSum p.k i x
  let b : ℕ → ℝ := binCoef p.α
  let c : ℕ → ℝ := stationarySeriesTerm p x
  let T : ℕ → ℝ := fun N ↦ ∑ i ∈ Finset.Icc 1 N, a i
  let S : ℕ → ℝ := fun N ↦ ∑ i ∈ Finset.Icc 1 N, c i
  have hT0 : T 0 = 0 := by simp [T]
  have hT_diff : ∀ i : ℕ, T (i + 1) - T i = a (i + 1) := fun i ↦ by
    dsimp only [T]
    rw [show Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]; ring
  have hS0 : S 0 = 0 := by simp [S]
  have hS_diff : ∀ i : ℕ, S (i + 1) - S i = c (i + 1) := fun i ↦ by
    dsimp only [S]
    rw [show Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]; ring
  obtain ⟨C_b, _, hb_bd⟩ := abs_binCoef_le p.α_pos
  obtain ⟨C_T, _, hT_bd⟩ := abs_sum_innerLaguerreSum_le p.k_pos hx
  have hα_pos := p.α_pos
  let D : ℕ → ℝ := fun i ↦ if i = 0 then 0 else (b i - b (i + 1)) * T i
  have hD_sum : Summable D := by
    have hp : Summable fun i : ℕ ↦ ((p.α + 1) * C_b * C_T) * (i : ℝ) ^ (-(p.α + 1)) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
    refine Summable.of_norm_bounded hp fun i ↦ ?_
    rcases i with _ | m
    · simp only [D, ↓reduceIte, norm_zero, Nat.cast_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
    · have hbi := hb_bd (m + 1) (by omega)
      have hTi := hT_bd (m + 1) (by omega)
      have hdiv : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by push_cast; linarith)
      dsimp only [D]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m), Real.norm_eq_abs, abs_mul,
        binCoef_sub_succ, abs_mul, abs_div, abs_of_pos (by linarith : 0 < p.α + 1),
        abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ))]
      calc (p.α + 1) / ((m + 1 + 1 : ℕ) : ℝ) * |b (m + 1)| * |T (m + 1)|
          ≤ (p.α + 1) / ((m + 1 + 1 : ℕ) : ℝ) * (C_b * ((m + 1 : ℕ) : ℝ) ^ (-(p.α + 1))) *
              (C_T * ((m + 1 : ℕ) : ℝ)) := by gcongr
        _ = (p.α + 1) * C_b * C_T * (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) *
              ((m + 1 : ℕ) : ℝ) ^ (-(p.α + 1)) := by push_cast; ring
        _ ≤ (p.α + 1) * C_b * C_T * 1 * ((m + 1 : ℕ) : ℝ) ^ (-(p.α + 1)) := by gcongr
        _ = (p.α + 1) * C_b * C_T * ((m + 1 : ℕ) : ℝ) ^ (-(p.α + 1)) := by ring
  let L : ℝ := ∑' i : ℕ, D i
  have hSN_id : ∀ N ≥ 1, S N = b N * T N + ∑ i ∈ Finset.Ico 1 N, D i := fun N hN ↦ by
    have hrew : S N = ∑ i ∈ Finset.Icc 1 N, b i * a i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
      dsimp only [c, b, a, binCoef]
      rw [stationarySeriesTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hi0]; ring
    rw [hrew, abel_sum_id b a T hT0 hT_diff N hN]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
      dsimp only [D]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by have := (Finset.mem_Ico.mp hi).1; omega)]
  have hbT_tend : Tendsto (fun N : ℕ ↦ b N * T N) atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun N : ℕ ↦ (C_b * C_T) * (N : ℝ) ^ (-p.α)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hα_pos).comp tendsto_natCast_atTop_atTop |>.const_mul _
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hpow0)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_mul]
    calc |b N| * |T N| ≤ (C_b * (N : ℝ) ^ (-(p.α + 1))) * (C_T * (N : ℝ)) :=
          mul_le_mul (hb_bd N hN) (hT_bd N hN) (abs_nonneg _) (by positivity)
      _ = C_b * C_T * ((N : ℝ) ^ (-(p.α + 1)) * (N : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = C_b * C_T * (N : ℝ) ^ (-p.α) := by rw [← Real.rpow_add hN0]; congr 2; ring
  have hD_tend : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.Ico 1 N, D i) atTop (𝓝 L) := by
    refine hD_sum.hasSum.tendsto_sum_nat.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [show Finset.range N = insert 0 (Finset.Ico 1 N) by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), show D 0 = 0 from rfl, zero_add]
  have hS_tend : Tendsto S atTop (𝓝 L) := by
    have hadd := hbT_tend.add hD_tend; rw [zero_add] at hadd
    exact hadd.congr' (by filter_upwards [eventually_ge_atTop 1] with N hN using (hSN_id N hN).symm)
  let r : ℝ → ℝ := fun t ↦ 1 - Real.exp (-(p.β * t))
  have hr0 : ∀ᶠ t in atTop, 0 ≤ r t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [p.β_pos]))
  have hr1 : ∀ᶠ t in atTop, r t < 1 :=
    Eventually.of_forall fun t ↦ by dsimp [r]; linarith [Real.exp_pos (-(p.β * t))]
  have hr_tend : Tendsto r atTop (𝓝 1) := by
    simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop p.β_pos))
  have hc_eq : ∀ t i, c i * r t ^ i = greenRegTerm p t x i := fun t i ↦ by
    rcases i with _ | m
    · simp [c]
    · simp only [c, stationarySeriesTerm_succ, greenRegTerm_succ, r]
      rw [show Real.exp (-(p.β * t)) - 1 = (-1 : ℝ) * (1 - Real.exp (-(p.β * t))) by ring, mul_pow]
      ring
  have hsumm : ∀ᶠ t in atTop, Summable fun i : ℕ ↦ c i * r t ^ i := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (summable_greenRegTerm p ht hx.le).congr fun i ↦ (hc_eq t i).symm
  have habel := tendsto_tsum_pow_of_tendsto_partialSum (stationarySeriesTerm_zero p x) hS0
    hS_diff hS_tend hr0 hr1 hr_tend hsumm
  have hker_lim : Tendsto (fun t ↦ greenRegKernel p t x) atTop
      (𝓝 (Real.exp (-(p.k * x)) * L)) := by
    refine (tendsto_const_nhds.mul habel).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [greenRegKernel_of_nonneg p t hx.le]; congr 1; exact tsum_congr fun i ↦ hc_eq t i
  have hL_eq : Real.exp (-(p.k * x)) * L = stationaryDensity p x :=
    tendsto_nhds_unique hker_lim (tendsto_greenRegKernel_atTop p hx)
  rw [← hL_eq]; exact tendsto_const_nhds.mul hS_tend

/-- Exact finite-sum reduction of `\label{Gst}` (`Vestnik_eng.tex`, lines 205 and 210–213)
to `stationaryDensity p x` on `[0, ∞)` whenever `p.α = (n : ℝ)` for an integer `n ≥ 1`. -/
theorem stationarySeries_eq_of_natCast (p : KFRates) {n : ℕ} (hn : 1 ≤ n)
    (hα : p.α = (n : ℝ)) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-(p.k * x)) * ∑ i ∈ Finset.Icc 1 n, stationarySeriesTerm p x i =
      stationaryDensity p x := by
  have hpos : ∀ y > (0 : ℝ),
      Real.exp (-(p.k * y)) * ∑ i ∈ Finset.Icc 1 n, stationarySeriesTerm p y i =
        stationaryDensity p y := fun y hy ↦ by
    have hconst : ∀ᶠ N in atTop,
        Real.exp (-(p.k * y)) * ∑ i ∈ Finset.Icc 1 N, stationarySeriesTerm p y i =
          Real.exp (-(p.k * y)) * ∑ i ∈ Finset.Icc 1 n, stationarySeriesTerm p y i := by
      filter_upwards [eventually_ge_atTop n] with N hN; congr 1
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun i hi hni ↦ ?_).symm
      have hlt : n < i := by simp only [Finset.mem_Icc, not_and, not_le] at hni hi; omega
      have hi0 : i ≠ 0 := by omega
      rw [stationarySeriesTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hi0, hα,
        Ring.choose_natCast, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul]
    exact tendsto_nhds_unique
      ((tendsto_const_nhds
        (x := Real.exp (-(p.k * y)) * ∑ i ∈ Finset.Icc 1 n, stationarySeriesTerm p y i)).congr'
        (hconst.mono fun _ h ↦ h.symm))
      (tendsto_stationarySeries_atTop p hy)
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · let Lhs : ℝ → ℝ := fun y ↦
      Real.exp (-(p.k * y)) * ∑ i ∈ Finset.Icc 1 n, stationarySeriesTerm p y i
    let Rhs : ℝ → ℝ := fun y ↦
      (p.k ^ p.α / Real.Gamma p.α) * (max 0 y) ^ (p.α - 1) * Real.exp (-(p.k * y))
    have hL_cont : Continuous Lhs := by
      have hL_eq : Lhs = fun y : ℝ ↦ Real.exp (-(p.k * y)) *
          ∑ i ∈ Finset.Icc 1 n, Ring.choose p.α i * (-1 : ℝ) ^ i *
            ∑ s ∈ Finset.Icc 1 i, (i.choose s : ℝ) *
              ((-1 : ℝ) ^ s / (Nat.factorial (s - 1) : ℝ)) * p.k ^ s * y ^ (s - 1) := by
        ext y; dsimp only [Lhs]; congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
        rw [stationarySeriesTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
          innerLaguerreSum_def]
      rw [hL_eq]; fun_prop
    have hα1 : 0 ≤ p.α - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hR_cont : Continuous Rhs :=
      (continuous_const.mul ((continuous_const.max continuous_id).rpow_const
        fun _ ↦ Or.inr hα1)).mul (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-(p.k * y)))
    have hR_eq : ∀ y ≥ (0 : ℝ), Rhs y = stationaryDensity p y := fun y hy ↦ by
      dsimp only [Rhs]; rw [max_eq_right hy, stationaryDensity_def]
      dsimp only [ProbabilityTheory.gammaPDFReal]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    have hEq_Ioi : (Lhs : ℝ → ℝ) =ᶠ[𝓝[>] 0] Rhs := by
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      dsimp only [Lhs]; rw [hpos y hy, hR_eq y hy.le]
    have h0_eq : Lhs 0 = Rhs 0 :=
      tendsto_nhds_unique (hL_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ((hR_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hEq_Ioi.symm)
    simpa [Lhs] using h0_eq.trans (hR_eq 0 le_rfl)
  · exact hpos x hx_pos

/-! ### Mode Analysis of the Stationary Gamma Density (`Vestnik_eng.tex`, line 215) -/

/-- For `α ≤ 1`, the stationary density `stationaryDensity p` is strictly decreasing on `(0, ∞)`
(`Vestnik_eng.tex`, line 215). -/
theorem stationaryDensity_strictAntiOn_Ioi_of_le_one (p : KFRates) (hα : p.α ≤ 1) :
    StrictAntiOn (stationaryDensity p) (Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  rw [stationaryDensity_def, stationaryDensity_def]
  dsimp only [ProbabilityTheory.gammaPDFReal]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hx₁.le h, ite_eq_left_iff.mpr fun h ↦ absurd hx₂.le h]
  have hc : 0 < p.k ^ p.α / Real.Gamma p.α :=
    div_pos (Real.rpow_pos_of_pos p.k_pos _) (Real.Gamma_pos_of_pos p.α_pos)
  have hpow : x₂ ^ (p.α - 1) ≤ x₁ ^ (p.α - 1) :=
    Real.rpow_le_rpow_of_nonpos hx₁ hlt.le (by linarith)
  have hexp : Real.exp (-(p.k * x₂)) < Real.exp (-(p.k * x₁)) :=
    Real.exp_lt_exp.mpr (by nlinarith [p.k_pos])
  have hprod : x₂ ^ (p.α - 1) * Real.exp (-(p.k * x₂)) <
      x₁ ^ (p.α - 1) * Real.exp (-(p.k * x₁)) :=
    mul_lt_mul_of_nonneg_of_pos' hpow hexp (Real.exp_pos _).le (Real.rpow_pos_of_pos hx₁ _)
  simpa only [mul_assoc] using mul_lt_mul_of_pos_left hprod hc

/-- For `α < 1`, the stationary density `stationaryDensity p x` diverges to `+∞` as `x → 0+`
(`Vestnik_eng.tex`, line 215). -/
theorem stationaryDensity_tendsto_atTop_nhdsWithin_zero_of_lt_one (p : KFRates) (hα : p.α < 1) :
    Tendsto (stationaryDensity p) (𝓝[>] 0) atTop := by
  have hc : 0 < p.k ^ p.α / Real.Gamma p.α :=
    div_pos (Real.rpow_pos_of_pos p.k_pos _) (Real.Gamma_pos_of_pos p.α_pos)
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (p.α - 1)) (𝓝[>] 0) atTop := by
    have h1 := tendsto_rpow_atTop (by linarith : 0 < 1 - p.α)
    have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    refine (h1.comp hinv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    dsimp only [Function.comp_apply]
    rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, neg_sub]
  have hprod : Tendsto (fun x : ℝ ↦ x ^ (p.α - 1) * Real.exp (-(p.k * x))) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_ (hpow.atTop_mul_const (Real.exp_pos (-p.k)))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [p.k_pos, hx.1, hx.2]))
      (Real.rpow_nonneg hx.1.le _)
  have hlim : Tendsto (fun x : ℝ ↦ (p.k ^ p.α / Real.Gamma p.α) *
      (x ^ (p.α - 1) * Real.exp (-(p.k * x)))) (𝓝[>] 0) atTop :=
    hprod.const_mul_atTop hc
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [stationaryDensity_def]; dsimp only [ProbabilityTheory.gammaPDFReal]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]; ring

/-- For every `α > 1`, the stationary Gamma density `stationaryDensity p` achieves its strict
global maximum on `ℝ` at the interior point `x = (α - 1) / k > 0` (`Vestnik_eng.tex`, line 215). -/
theorem stationaryDensity_max_at_sub_one_div_k (p : KFRates) (hα : 1 < p.α) :
    (∀ x : ℝ, stationaryDensity p x ≤ stationaryDensity p ((p.α - 1) / p.k)) ∧
      ∀ x : ℝ, x ≠ (p.α - 1) / p.k →
        stationaryDensity p x < stationaryDensity p ((p.α - 1) / p.k) := by
  set a : ℝ := p.α - 1
  have ha : 0 < a := sub_pos.mpr hα
  have hk0 : p.k ≠ 0 := p.k_pos.ne'
  set x₀ : ℝ := a / p.k
  have hx₀ : 0 < x₀ := div_pos ha p.k_pos
  have hc : 0 < p.k ^ p.α / Real.Gamma p.α :=
    div_pos (Real.rpow_pos_of_pos p.k_pos _) (Real.Gamma_pos_of_pos p.α_pos)
  have hmode : stationaryDensity p x₀ =
      (p.k ^ p.α / Real.Gamma p.α) * (x₀ ^ a * Real.exp (-(p.k * x₀))) := by
    rw [stationaryDensity_def]; dsimp only [ProbabilityTheory.gammaPDFReal]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx₀.le h]; ring
  have hmode_pos : 0 < stationaryDensity p x₀ := by
    rw [hmode]; exact mul_pos hc (mul_pos (Real.rpow_pos_of_pos hx₀ _) (Real.exp_pos _))
  have hlt : ∀ x : ℝ, x ≠ x₀ → stationaryDensity p x < stationaryDensity p x₀ := by
    intro x hx
    rw [stationaryDensity_def]; dsimp only [ProbabilityTheory.gammaPDFReal]
    split_ifs with hnonneg
    · rcases eq_or_lt_of_le hnonneg with rfl | hx_pos
      · rw [Real.zero_rpow ha.ne', mul_zero, zero_mul]; exact hmode_pos
      · rw [hmode]
        have hu_pos : 0 < x / x₀ := div_pos hx_pos hx₀
        have hu_ne : x / x₀ ≠ 1 := fun h1 ↦ hx ((div_eq_one_iff_eq hx₀.ne').mp h1)
        have hlog : Real.log (x / x₀) < x / x₀ - 1 := by
          have hexp_lt : (x / x₀ - 1) + 1 < Real.exp (x / x₀ - 1) :=
            Real.add_one_lt_exp (sub_ne_zero.mpr hu_ne)
          rw [sub_add_cancel] at hexp_lt
          exact (Real.log_lt_log hu_pos hexp_lt).trans_eq (Real.log_exp _)
        have hlog_div : Real.log x - Real.log x₀ < x / x₀ - 1 := by
          rwa [Real.log_div hx_pos.ne' hx₀.ne'] at hlog
        have hkx₀ : p.k * x₀ = a := by dsimp [x₀]; field_simp [hk0]
        have hexp_arg : a * Real.log x - p.k * x < a * Real.log x₀ - p.k * x₀ := by
          have h1 : a * (Real.log x - Real.log x₀) < a * (x / x₀ - 1) :=
            mul_lt_mul_of_pos_left hlog_div ha
          have h2 : a * (x / x₀ - 1) = p.k * x - p.k * x₀ := by
            dsimp [x₀]; field_simp [hk0, ha.ne']
          linarith
        have hcore : x ^ a * Real.exp (-(p.k * x)) < x₀ ^ a * Real.exp (-(p.k * x₀)) := by
          rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x) a,
            Real.rpow_def_of_pos hx₀, mul_comm (Real.log x₀) a,
            ← Real.exp_add, ← Real.exp_add, ← sub_eq_add_neg, ← sub_eq_add_neg]
          exact Real.exp_lt_exp.mpr hexp_arg
        simpa only [mul_assoc] using mul_lt_mul_of_pos_left hcore hc
    · exact hmode_pos
  exact ⟨fun x ↦ if hx : x = x₀ then hx ▸ le_rfl else (hlt x hx).le, hlt⟩

end Papers.arxiv_2305_16010
