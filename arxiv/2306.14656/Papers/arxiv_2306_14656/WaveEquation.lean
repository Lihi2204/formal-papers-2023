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

public import Papers.arxiv_2306_14656.Asymptotics
public import Papers.arxiv_2306_14656.Defs
public import Papers.arxiv_2306_14656.Properties

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Fundamental and General Solutions to the Backward Discrete Wave Equation

Formalization of Section 5 of *Discrete Bessel functions and discrete wave equation*
(`arXiv:2306.14656` by Amar Bašić, Lejla Smajlović, and Zenan Šabanac) under standard Lean axioms:

1. **Real-valuedness & fundamental solutions (`waveFundSol1`, `waveFundSol2`)**:
   Real-valuedness of `discreteJ` and `backDiscreteJ` for real parameters (`discreteJ_ofReal_im`,
   `backDiscreteJ_ofReal_im`), first fundamental solution `waveFundSol1` (`Theorem 5.1`), and
   second fundamental solution `waveFundSol2` (`Proposition 5.2`).
2. **General Cauchy problem (`waveGenSol`, `Theorem 5.3`)**:
   Absolute convergence (`waveGenSol_summable`), initial conditions (`waveGenSol_init_zero`,
   `waveGenSol_init_diff`), backward wave equation (`waveGenSol_isBackWaveSol`), and uniqueness
   among spatially bounded solutions (`waveGenSol_unique`).
3. **Large-time asymptotics & statement-discrepancy counterexamples (`Corollaries 5.4 & 5.5`)**:
   Large-time asymptotic formulas `tendsto_fwdWaveFundSol_atTop_time` and
   `tendsto_backWaveFundSol_atTop_time`, together with formal counterexamples refuting the
   unrestricted `t = 0` boundary claim (`backWaveEq_at_zero_counterexample`), the odd-order
   `+n\pi / 2` phase sign in Theorem 1.2 (`tendsto_discreteJ_atTop_time_phase_counterexample`,
   `tendsto_backDiscreteJ_atTop_time_phase_counterexample`), and the literal amplitude/phase
   constants in Corollaries 5.4 and 5.5 (`tendsto_fwdWaveFundSol_literal_counterexample`,
   `tendsto_backWaveFundSol_literal_counterexample`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_14656

open Complex Filter Finset Polynomial SignType Topology
open scoped Nat Real

/-! ### 1. Real-Valuedness and Fundamental Solutions (`Theorem 5.1` & `Proposition 5.2`) -/

section FundamentalSolutions

private lemma ofReal_ascPochhammer_eval (k : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ k).eval x : ℝ) : ℂ) = (ascPochhammer ℂ k).eval (x : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_right, ih]

private lemma sqrt_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Complex.sqrt, Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
    Complex.ofReal_cpow hx]
  norm_num

private lemma discreteJ_ofReal_im_of_nonneg (n : ℕ) (c : ℝ) {t : ℤ} (ht : 0 ≤ t) :
    (discreteJ n (c : ℂ) t).im = 0 := by
  rw [(Int.toNat_of_nonneg ht).symm]
  by_cases hnt : n ≤ t.toNat
  · rw [discreteJ_eq_sum (c : ℂ) hnt]
    have hsum : ∑ k ∈ range ((t.toNat - n) / 2 + 1),
          ((-1 : ℂ) ^ k * (t.toNat ! : ℂ) /
            ((k ! : ℂ) * ((t.toNat - 2 * k - n)! : ℂ) * ((n + k)! : ℂ))) *
            ((c : ℂ) / 2) ^ (2 * k + n) =
        ((∑ k ∈ range ((t.toNat - n) / 2 + 1),
          ((-1 : ℝ) ^ k * (t.toNat ! : ℝ) /
            ((k ! : ℝ) * ((t.toNat - 2 * k - n)! : ℝ) * ((n + k)! : ℝ))) *
            (c / 2) ^ (2 * k + n) : ℝ) : ℂ) := by push_cast; rfl
    rw [hsum, Complex.ofReal_im]
  · push Not at hnt
    rw [discreteJ_eq_zero_of_lt (c : ℂ) (Int.natCast_nonneg _)
        (by rw [Int.natAbs_natCast]; exact hnt),
      Complex.zero_im]

private lemma backDiscreteJ_ofReal_im_of_pos (n : ℕ) (c : ℝ) {t : ℤ} (_ht : 0 < t) :
    (backDiscreteJ n (c : ℂ) t).im = 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rcases n with _ | n <;> simp [backDiscreteJ_def, hypergeomHalfShift_def]
  · set s : ℝ := Real.sqrt (1 + c ^ 2)
    have hs_gt : 1 < s := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by nlinarith [sq_pos_of_ne_zero hc])
    have hs_pos : 0 < s := zero_lt_one.trans hs_gt
    set w : ℝ := (1 - s) / (1 + s)
    have hw_norm : ‖(w : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_neg (by linarith),
        abs_of_pos (by linarith), div_lt_one (by linarith)]
      linarith
    have hsqrt : Complex.sqrt (1 - (-((c : ℂ) ^ 2))) = (s : ℂ) := by
      rw [sub_neg_eq_add, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
        sqrt_ofReal_nonneg (by positivity)]
    have hmob : (1 - (s : ℂ)) / (1 + (s : ℂ)) = (w : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_div]
    have hbase : (((1 + (s : ℂ)) / 2) ^ (-2 * (((n : ℂ) + (t : ℂ)) / 2))) =
        ((((1 + s) / 2) ^ (-(n : ℝ) - (t : ℝ)) : ℝ) : ℂ) := by
      have hb : ((1 + (s : ℂ)) / 2) = (((1 + s) / 2 : ℝ) : ℂ) := by push_cast; ring
      have he : -2 * (((n : ℂ) + (t : ℂ)) / 2) = ((-(n : ℝ) - (t : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hb, he, ← Complex.ofReal_cpow (by positivity)]
    have hpre : ((c : ℂ) / 2) ^ n * (ascPochhammer ℂ n).eval (t : ℂ) / (n ! : ℂ) *
        (((1 + (s : ℂ)) / 2) ^ (-2 * (((n : ℂ) + (t : ℂ)) / 2))) =
        (((c / 2) ^ n * (ascPochhammer ℝ n).eval (t : ℝ) / (n ! : ℝ) *
          ((1 + s) / 2) ^ (-(n : ℝ) - (t : ℝ)) : ℝ) : ℂ) := by
      have hp : (ascPochhammer ℂ n).eval (t : ℂ) =
          (((ascPochhammer ℝ n).eval (t : ℝ) : ℝ) : ℂ) := by
        rw [ofReal_ascPochhammer_eval, Complex.ofReal_intCast]
      rw [hbase, hp]; push_cast; rfl
    have hsum_real :
        HasSum (fun k : ℕ ↦
          (((ascPochhammer ℝ k).eval ((n : ℝ) + (t : ℝ)) *
            (ascPochhammer ℝ k).eval (t : ℝ) /
            ((ascPochhammer ℝ k).eval ((n : ℝ) + 1) * (k ! : ℝ)) * w ^ k : ℝ) : ℂ))
          (ordinaryHypergeometric (2 * (((n : ℂ) + (t : ℂ)) / 2))
            (2 * (((n : ℂ) + (t : ℂ)) / 2) - ((n : ℂ) + 1) + 1) ((n : ℂ) + 1) (w : ℂ)) := by
      refine (hasSum_ordinaryHypergeometric _ _ _ hw_norm).congr_fun fun k ↦ ?_
      simp only [ordinaryHypergeometricCoefficient]
      have ha1 : (2 * (((n : ℂ) + (t : ℂ)) / 2)) = (((n : ℝ) + (t : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      have ha2 : (2 * (((n : ℂ) + (t : ℂ)) / 2) - ((n : ℂ) + 1) + 1) = ((t : ℝ) : ℂ) := by
        push_cast; ring
      have hc1 : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [ha2, ha1, hc1, ← ofReal_ascPochhammer_eval, ← ofReal_ascPochhammer_eval,
        ← ofReal_ascPochhammer_eval]
      push_cast; ring
    have hhyp_im :
        (ordinaryHypergeometric (2 * (((n : ℂ) + (t : ℂ)) / 2))
          (2 * (((n : ℂ) + (t : ℂ)) / 2) - ((n : ℂ) + 1) + 1) ((n : ℂ) + 1) (w : ℂ)).im = 0 := by
      have h0 : HasSum (fun _ : ℕ ↦ (0 : ℝ))
          (ordinaryHypergeometric (2 * (((n : ℂ) + (t : ℂ)) / 2))
            (2 * (((n : ℂ) + (t : ℂ)) / 2) - ((n : ℂ) + 1) + 1) ((n : ℂ) + 1) (w : ℂ)).im := by
        simpa only [Complex.imCLM_apply, Complex.ofReal_im] using Complex.imCLM.hasSum hsum_real
      exact (hasSum_zero.unique h0).symm
    rw [backDiscreteJ_def, hypergeomHalfShift_def, quadraticHypergeom_def]
    dsimp only
    rw [hsqrt, hmob, ← mul_assoc, hpre, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      hhyp_im, mul_zero, zero_mul, add_zero]

/-- For real parameter `c : ℝ`, `discreteJ n (c : ℂ) t` is real-valued for all `n : ℕ` and
`t : ℤ`. -/
theorem discreteJ_ofReal_im (n : ℕ) (c : ℝ) (t : ℤ) : (discreteJ n (c : ℂ) t).im = 0 := by
  by_cases ht : 0 ≤ t
  · exact discreteJ_ofReal_im_of_nonneg n c ht
  · have hrefl :=
      congrArg ((-1 : ℂ) ^ n * ·) (backDiscreteJ_eq_neg_one_pow_discreteJ n (c : ℂ) (-t))
    have hp : (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * discreteJ n (c : ℂ) (- -t)) =
        discreteJ n (c : ℂ) t := by
      rw [neg_neg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hp] at hrefl
    rw [← hrefl, Complex.mul_im, ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.ofReal_im, backDiscreteJ_ofReal_im_of_pos n c (by omega),
      mul_zero, zero_mul, add_zero]

/-- For real parameter `c : ℝ`, `backDiscreteJ n (c : ℂ) t` is real-valued for all `n : ℕ` and
`t : ℤ`. -/
theorem backDiscreteJ_ofReal_im (n : ℕ) (c : ℝ) (t : ℤ) : (backDiscreteJ n (c : ℂ) t).im = 0 := by
  by_cases ht : 0 < t
  · exact backDiscreteJ_ofReal_im_of_pos n c ht
  · rw [backDiscreteJ_eq_neg_one_pow_discreteJ, Complex.mul_im, ← Complex.ofReal_one,
      ← Complex.ofReal_neg, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im,
      discreteJ_ofReal_im n c (-t), mul_zero, zero_mul, add_zero]

private lemma ofReal_backDiscreteJ_re (n : ℕ) (c : ℝ) (t : ℤ) :
    ((backDiscreteJ n (c : ℂ) t).re : ℂ) = backDiscreteJ n (c : ℂ) t :=
  Complex.ext rfl (backDiscreteJ_ofReal_im n c t).symm

/-- First fundamental solution `u₁(n; t) = \overline{J}_{2|n|}^{2c}(t)` (`\eqref{solWaveEq}`)
to the backward discrete wave equation. -/
def waveFundSol1 (c : ℝ) (n t : ℤ) : ℝ :=
  (backDiscreteJ (2 * n.natAbs) (2 * (c : ℂ)) t).re

/-- Definitional expansion of `waveFundSol1`. -/
theorem waveFundSol1_def (c : ℝ) (n t : ℤ) :
    waveFundSol1 c n t = (backDiscreteJ (2 * n.natAbs) (2 * (c : ℂ)) t).re := rfl

private lemma ofReal_waveFundSol1 (c : ℝ) (n t : ℤ) :
    (waveFundSol1 c n t : ℂ) = backDiscreteJ (2 * n.natAbs) (2 * (c : ℂ)) t := by
  have hc : 2 * (c : ℂ) = ((2 * c : ℝ) : ℂ) := by push_cast; ring
  rw [waveFundSol1_def, hc, ofReal_backDiscreteJ_re]

/-- Spatial reflection symmetry `u₁(-n; t) = u₁(n; t)`. -/
theorem waveFundSol1_neg_left (c : ℝ) (n t : ℤ) :
    waveFundSol1 c (-n) t = waveFundSol1 c n t := by
  simp [waveFundSol1_def]

/-- Initial value `u₁(n; 0) = δ_{n,0}` (`\eqref{icWaveEq}`). -/
@[simp]
theorem waveFundSol1_init_zero (c : ℝ) (n : ℤ) :
    waveFundSol1 c n 0 = if n = 0 then 1 else 0 := by
  rw [waveFundSol1_def, backDiscreteJ_zero]
  by_cases hn : n = 0
  · subst hn; simp
  · have h2n : 2 * n.natAbs ≠ 0 := by omega
    simp [hn, h2n]

/-- Value at `t = -1`: `u₁(n; -1) = δ_{n,0}`. -/
@[simp]
theorem waveFundSol1_neg_one (c : ℝ) (n : ℤ) :
    waveFundSol1 c n (-1) = if n = 0 then 1 else 0 := by
  rw [waveFundSol1_def, backDiscreteJ_eq_neg_one_pow_discreteJ]
  have hp : (-1 : ℂ) ^ (2 * n.natAbs) = 1 := by rw [pow_mul]; norm_num
  rw [hp, one_mul, neg_neg]
  by_cases hn : n = 0
  · subst hn
    simp only [Int.natAbs_zero, mul_zero, ↓reduceIte]
    change (discreteJ 0 (2 * (c : ℂ)) ((1 : ℕ) : ℤ)).re = 1
    rw [discreteJ_eq_sum (2 * (c : ℂ)) (t := 1) (by omega)]
    simp
  · rw [discreteJ_eq_zero_of_lt (2 * (c : ℂ)) (by omega) (by omega)]
    simp [hn]

/-- Initial backward difference `\overline{\partial}_t u₁(n; 0) = 0` (`\eqref{icWaveEq}`). -/
theorem waveFundSol1_init_diff (c : ℝ) (n : ℤ) :
    backDiffOp (waveFundSol1 c n) 0 = 0 := by
  simp [backDiffOp_apply]

private lemma two_mul_ofReal_sq_mem_slitPlane (c : ℝ) :
    1 + (2 * (c : ℂ)) ^ 2 ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr (Or.inl ?_)
  have h1 : 1 + (2 * (c : ℂ)) ^ 2 = ((1 + 4 * c ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.ofReal_re]
  positivity

private lemma backDiffOp_backDiscreteJ_wave_step (c : ℝ) (k : ℕ) {t : ℤ} (ht : 1 ≤ t) :
    backDiffOp (backDiscreteJ (2 * k) (2 * (c : ℂ))) t =
      if k = 0 then -2 * (c : ℂ) * backDiscreteJ 1 (2 * (c : ℂ)) t
      else (c : ℂ) * (backDiscreteJ (2 * k - 1) (2 * (c : ℂ)) t -
        backDiscreteJ (2 * k + 1) (2 * (c : ℂ)) t) := by
  have hc := two_mul_ofReal_sq_mem_slitPlane c
  rcases k with _ | k
  · simp only [Nat.mul_zero, ↓reduceIte]
    rw [backDiffOp_backDiscreteJ_zero hc ht]; ring
  · simp only [Nat.add_one_ne_zero, ↓reduceIte]
    rw [backDiffOp_backDiscreteJ (by omega) hc ht]; ring

private lemma backDiscreteJ_at_one_eq_backDiffOp {m : ℕ} (hm : 1 ≤ m) (c : ℂ) :
    backDiscreteJ m c 1 = backDiffOp (backDiscreteJ m c) 1 := by
  have h0 : backDiscreteJ m c 0 = 0 := by rw [backDiscreteJ_zero, ite_eq_right_iff.mpr (by omega)]
  rw [backDiffOp_apply, show (1 : ℤ) - 1 = 0 by omega, h0, sub_zero]

private lemma backDiffOp_two_backDiscreteJ_even (c : ℝ) (k : ℕ) {t : ℤ} (ht : 1 ≤ t) :
    (backDiffOp^[2]) (backDiscreteJ (2 * k) (2 * (c : ℂ))) t =
      if k = 0 then -2 * (c : ℂ) ^ 2 *
        (backDiscreteJ 0 (2 * (c : ℂ)) t - backDiscreteJ 2 (2 * (c : ℂ)) t)
      else (c : ℂ) ^ 2 * (backDiscreteJ (2 * k - 2) (2 * (c : ℂ)) t -
        2 * backDiscreteJ (2 * k) (2 * (c : ℂ)) t +
        backDiscreteJ (2 * k + 2) (2 * (c : ℂ)) t) := by
  have hc := two_mul_ofReal_sq_mem_slitPlane c
  have hiter : (backDiffOp^[2]) (backDiscreteJ (2 * k) (2 * (c : ℂ))) t =
      backDiffOp (backDiscreteJ (2 * k) (2 * (c : ℂ))) t -
        backDiffOp (backDiscreteJ (2 * k) (2 * (c : ℂ))) (t - 1) := rfl
  rw [hiter]
  rcases eq_or_lt_of_le ht with rfl | ht2
  · have h0 : backDiffOp (backDiscreteJ (2 * k) (2 * (c : ℂ))) (1 - 1) = 0 := by
      have h0c : ((backDiffOp (waveFundSol1 c k) 0 : ℝ) : ℂ) = 0 := by simp
      simp only [backDiffOp_apply, show (0 : ℤ) - 1 = -1 by omega,
        Complex.ofReal_sub, ofReal_waveFundSol1] at h0c
      exact h0c
    rw [h0, sub_zero, backDiffOp_backDiscreteJ_wave_step c k (le_refl 1)]
    rcases k with _ | k
    · simp only [↓reduceIte]
      rw [backDiscreteJ_at_one_eq_backDiffOp (le_refl 1),
        backDiffOp_backDiscreteJ (by omega) hc (le_refl 1)]
      ring
    · simp only [Nat.add_one_ne_zero, ↓reduceIte]
      rw [backDiscreteJ_at_one_eq_backDiffOp (by omega),
        backDiscreteJ_at_one_eq_backDiffOp (by omega),
        backDiffOp_backDiscreteJ (by omega) hc (le_refl 1),
        backDiffOp_backDiscreteJ (by omega) hc (le_refl 1)]
      rw [show 2 * (k + 1) - 1 - 1 = 2 * (k + 1) - 2 by omega,
        show 2 * (k + 1) - 1 + 1 = 2 * (k + 1) by omega,
        show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) by omega]
      ring
  · rw [backDiffOp_backDiscreteJ_wave_step c k ht,
      backDiffOp_backDiscreteJ_wave_step c k (by omega : 1 ≤ t - 1)]
    rcases k with _ | k
    · simp only [↓reduceIte]
      have hsub : -2 * (c : ℂ) * backDiscreteJ 1 (2 * (c : ℂ)) t -
          -2 * (c : ℂ) * backDiscreteJ 1 (2 * (c : ℂ)) (t - 1) =
          -2 * (c : ℂ) * backDiffOp (backDiscreteJ 1 (2 * (c : ℂ))) t := by
        rw [backDiffOp_apply]; ring
      rw [hsub, backDiffOp_backDiscreteJ (by omega) hc ht]; ring
    · simp only [Nat.add_one_ne_zero, ↓reduceIte]
      have hsub : (c : ℂ) * (backDiscreteJ (2 * (k + 1) - 1) (2 * (c : ℂ)) t -
            backDiscreteJ (2 * (k + 1) + 1) (2 * (c : ℂ)) t) -
          (c : ℂ) * (backDiscreteJ (2 * (k + 1) - 1) (2 * (c : ℂ)) (t - 1) -
            backDiscreteJ (2 * (k + 1) + 1) (2 * (c : ℂ)) (t - 1)) =
          (c : ℂ) * (backDiffOp (backDiscreteJ (2 * (k + 1) - 1) (2 * (c : ℂ))) t -
            backDiffOp (backDiscreteJ (2 * (k + 1) + 1) (2 * (c : ℂ))) t) := by
        simp only [backDiffOp_apply]; ring
      rw [hsub, backDiffOp_backDiscreteJ (by omega) hc ht,
        backDiffOp_backDiscreteJ (by omega) hc ht]
      rw [show 2 * (k + 1) - 1 - 1 = 2 * (k + 1) - 2 by omega,
        show 2 * (k + 1) - 1 + 1 = 2 * (k + 1) by omega,
        show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) by omega]
      ring

/-- **Theorem 5.1 (`\label{thm. fund sol}`)**: `waveFundSol1 c` solves the backward discrete
wave equation (`IsBackWaveSol c (waveFundSol1 c)`) for every `c : ℝ`. -/
theorem waveFundSol1_isBackWaveSol (c : ℝ) : IsBackWaveSol c (waveFundSol1 c) := by
  intro n t ht
  apply Complex.ofReal_injective
  have h2 : (backDiffOp^[2]) (fun s : ℤ ↦ (waveFundSol1 c n s : ℂ)) (t : ℤ) =
      (((backDiffOp^[2]) (waveFundSol1 c n) (t : ℤ) : ℝ) : ℂ) := by
    simp only [backDiffOp_two_apply, two_nsmul, Complex.ofReal_add, Complex.ofReal_sub]
  simp_rw [ofReal_waveFundSol1] at h2
  rw [← h2, backDiffOp_two_backDiscreteJ_even c n.natAbs (by exact_mod_cast ht)]
  push_cast
  simp_rw [ofReal_waveFundSol1]
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · have hna : n.natAbs ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hna),
      show 2 * (n + 1).natAbs = 2 * n.natAbs - 2 by omega,
      show 2 * (n - 1).natAbs = 2 * n.natAbs + 2 by omega]
  · simp only [Int.natAbs_zero, ↓reduceIte, show (0 : ℤ) + 1 = 1 by omega,
      show (0 : ℤ) - 1 = -1 by omega, Int.natAbs_one, Int.natAbs_neg, Nat.mul_one]
    ring
  · have hna : n.natAbs ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hna),
      show 2 * (n + 1).natAbs = 2 * n.natAbs + 2 by omega,
      show 2 * (n - 1).natAbs = 2 * n.natAbs - 2 by omega]
    ring

/-- **Theorem 5.1 (`\label{thm. fund sol}`, all `t ∈ ℕ₀`)**: `waveFundSol1 c` satisfies the
backward discrete wave equation for every `n : ℤ` and every `t : ℕ` (including `t = 0`), matching
`\eqref{backWaveEq}` literally. -/
theorem waveFundSol1_backWaveEq_all (c : ℝ) (n : ℤ) (t : ℕ) :
    (backDiffOp^[2]) (waveFundSol1 c n) t =
      c ^ 2 * (waveFundSol1 c (n + 1) t - 2 * waveFundSol1 c n t + waveFundSol1 c (n - 1) t) := by
  rcases t with _ | m
  · simp only [Nat.cast_zero, backDiffOp_two_apply, two_nsmul, waveFundSol1_init_zero,
      show (0 : ℤ) - 1 = -1 by omega, show (0 : ℤ) - 2 = -2 by omega, waveFundSol1_neg_one]
    have hm2 : waveFundSol1 c n (-2) = (discreteJ (2 * n.natAbs) (2 * (c : ℂ)) 2).re := by
      rw [waveFundSol1_def, backDiscreteJ_eq_neg_one_pow_discreteJ]
      have hp : (-1 : ℂ) ^ (2 * n.natAbs) = 1 := by rw [pow_mul]; norm_num
      rw [hp, one_mul]; rfl
    rw [hm2]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Int.natAbs_zero, mul_zero, ↓reduceIte, zero_add, zero_sub, one_ne_zero,
        neg_eq_zero]
      have hd0 := discreteJ_eq_sum (2 * (c : ℂ)) (n := 0) (t := 2) (by omega)
      norm_num [Finset.sum_range_succ] at hd0
      rw [hd0]
      have hre : (1 + -(2 * (c : ℂ) ^ 2)).re = 1 - 2 * c ^ 2 := by
        have h1 : (1 + -(2 * (c : ℂ) ^ 2)) = ((1 - 2 * c ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [h1, Complex.ofReal_re]
      rw [hre]
      ring
    · rcases eq_or_lt_of_le (show 1 ≤ n.natAbs by omega) with hna1 | hna2
      · have h2n : 2 * n.natAbs = 2 := by omega
        have hadj : (if n + 1 = 0 then (1 : ℝ) else 0) +
            (if n - 1 = 0 then (1 : ℝ) else 0) = 1 := by
          rcases Int.natAbs_eq_iff.mp hna1.symm with rfl | rfl <;> norm_num
        simp only [hn0, ↓reduceIte, h2n]
        have hd2 := discreteJ_eq_sum (2 * (c : ℂ)) (n := 2) (t := 2) (by omega)
        norm_num at hd2
        rw [hd2]
        have hre : ((c : ℂ) ^ 2).re = c ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
        rw [hre]
        linear_combination -c ^ 2 * hadj
      · have h0 : discreteJ (2 * n.natAbs) (2 * (c : ℂ)) 2 = 0 :=
          discreteJ_eq_zero_of_lt (2 * (c : ℂ)) (by omega) (by omega)
        have hnp : n + 1 ≠ 0 := by omega
        have hnm : n - 1 ≠ 0 := by omega
        simp [h0, hn0, hnp, hnm]
  · exact waveFundSol1_isBackWaveSol c n (m + 1) (by omega)

/-- Second fundamental solution (`\eqref{eq. u2 defn}`) to the backward discrete wave equation:
$$u_2(n; t) = \sum_{s=0}^{t} \overline{J}_{2|n|}^{2c}(s) - \overline{J}_{2|n|}^{2c}(-1)$$
for $t \ge 0$, extended by $-u_1(n; -1)$ for $t < 0$. -/
def waveFundSol2 (c : ℝ) (n t : ℤ) : ℝ :=
  (if 0 ≤ t then ∑ s ∈ Finset.range (t.toNat + 1), waveFundSol1 c n (s : ℤ) else 0) -
    waveFundSol1 c n (-1)

/-- Definitional expansion of `waveFundSol2`. -/
theorem waveFundSol2_def (c : ℝ) (n t : ℤ) :
    waveFundSol2 c n t =
      (if 0 ≤ t then ∑ s ∈ Finset.range (t.toNat + 1), waveFundSol1 c n (s : ℤ) else 0) -
        waveFundSol1 c n (-1) := rfl

/-- Spatial reflection symmetry `u₂(-n; t) = u₂(n; t)`. -/
theorem waveFundSol2_neg_left (c : ℝ) (n t : ℤ) :
    waveFundSol2 c (-n) t = waveFundSol2 c n t := by
  simp [waveFundSol2_def, waveFundSol1_neg_left]

/-- Value at `t = -1`: `u₂(n; -1) = -u₁(n; -1)`. -/
@[simp]
theorem waveFundSol2_neg_one (c : ℝ) (n : ℤ) :
    waveFundSol2 c n (-1) = -waveFundSol1 c n (-1) := by
  simp [waveFundSol2_def]

/-- Initial value `u₂(n; 0) = 0` (`\eqref{eq. init cond u2}`). -/
@[simp]
theorem waveFundSol2_init_zero (c : ℝ) (n : ℤ) :
    waveFundSol2 c n 0 = 0 := by
  simp [waveFundSol2_def]

/-- Initial backward difference `\overline{\partial}_t u₂(n; 0) = δ_{n,0}`
(`\eqref{eq. init cond u2}`). -/
theorem waveFundSol2_init_diff (c : ℝ) (n : ℤ) :
    backDiffOp (waveFundSol2 c n) 0 = if n = 0 then 1 else 0 := by
  simp [backDiffOp_apply]

private lemma backDiffOp_waveFundSol2_of_one_le (c : ℝ) (n : ℤ) {t : ℤ} (ht : 1 ≤ t) :
    backDiffOp (waveFundSol2 c n) t = waveFundSol1 c n t := by
  rw [backDiffOp_apply, waveFundSol2_def, waveFundSol2_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd (show 0 ≤ t by omega) h),
    ite_eq_left_iff.mpr (fun h ↦ absurd (show 0 ≤ t - 1 by omega) h),
    show (t - 1).toNat + 1 = t.toNat by omega, Finset.sum_range_succ,
    Int.toNat_of_nonneg (show 0 ≤ t by omega)]
  ring

private lemma waveFundSol2_eq_sum_Icc (c : ℝ) (n : ℤ) {t : ℕ} (_ht : 1 ≤ t) :
    waveFundSol2 c n (t : ℤ) = ∑ s ∈ Finset.Icc 1 t, waveFundSol1 c n (s : ℤ) := by
  rw [waveFundSol2_def, ite_eq_left_iff.mpr (fun h ↦ absurd (Int.natCast_nonneg t) h),
    Int.toNat_natCast, Finset.sum_range_succ', Nat.cast_zero, waveFundSol1_init_zero,
    waveFundSol1_neg_one]
  have hIcc : Finset.Icc 1 t = (Finset.range t).image (· + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, by rintro ⟨y, hy, rfl⟩; omega⟩
  rw [hIcc, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

/-- **Proposition 5.2 (`\label{eq. u2 defn}`)**: `waveFundSol2 c` solves the backward discrete
wave equation (`IsBackWaveSol c (waveFundSol2 c)`) for every `c : ℝ`. -/
theorem waveFundSol2_isBackWaveSol (c : ℝ) : IsBackWaveSol c (waveFundSol2 c) := by
  intro n t ht
  have hstep : (backDiffOp^[2]) (waveFundSol2 c n) (t : ℤ) =
      backDiffOp (waveFundSol1 c n) (t : ℤ) := by
    have hiter : (backDiffOp^[2]) (waveFundSol2 c n) (t : ℤ) =
        backDiffOp (waveFundSol2 c n) (t : ℤ) -
          backDiffOp (waveFundSol2 c n) ((t : ℤ) - 1) := rfl
    rw [hiter, backDiffOp_waveFundSol2_of_one_le c n (by exact_mod_cast ht)]
    rcases eq_or_lt_of_le ht with rfl | ht2
    · simp [backDiffOp_apply]
    · rw [backDiffOp_waveFundSol2_of_one_le c n (by omega), backDiffOp_apply]
  have htel : backDiffOp (waveFundSol1 c n) (t : ℤ) =
      ∑ s ∈ Finset.Icc 1 t, (backDiffOp^[2]) (waveFundSol1 c n) (s : ℤ) := by
    have hIcc : Finset.Icc 1 t = (Finset.range t).image (· + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, by rintro ⟨y, hy, rfl⟩; omega⟩
    rw [hIcc, Finset.sum_image (fun a _ b _ h ↦ by omega)]
    clear ht hstep hIcc
    have hsum_range : ∑ x ∈ Finset.range t,
          (backDiffOp^[2]) (waveFundSol1 c n) (((x + 1 : ℕ) : ℤ)) =
        backDiffOp (waveFundSol1 c n) (t : ℤ) - backDiffOp (waveFundSol1 c n) 0 := by
      induction t with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have hiter : (backDiffOp^[2]) (waveFundSol1 c n) (((m + 1 : ℕ) : ℤ)) =
            backDiffOp (waveFundSol1 c n) (((m + 1 : ℕ) : ℤ)) -
              backDiffOp (waveFundSol1 c n) (m : ℤ) := by
          change backDiffOp (backDiffOp (waveFundSol1 c n)) (((m + 1 : ℕ) : ℤ)) = _
          rw [backDiffOp_apply]; congr 2; push_cast; ring
        rw [hiter]; ring
    rw [hsum_range, waveFundSol1_init_diff, sub_zero]
  rw [hstep, htel]
  have hcongr : ∑ s ∈ Finset.Icc 1 t, (backDiffOp^[2]) (waveFundSol1 c n) (s : ℤ) =
      ∑ s ∈ Finset.Icc 1 t, c ^ 2 *
        (waveFundSol1 c (n + 1) (s : ℤ) - 2 * waveFundSol1 c n (s : ℤ) +
          waveFundSol1 c (n - 1) (s : ℤ)) :=
    Finset.sum_congr rfl fun s hs ↦ waveFundSol1_isBackWaveSol c n s (Finset.mem_Icc.mp hs).1
  rw [hcongr, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← waveFundSol2_eq_sum_Icc c (n + 1) ht,
    ← waveFundSol2_eq_sum_Icc c n ht, ← waveFundSol2_eq_sum_Icc c (n - 1) ht]

end FundamentalSolutions

/-! ### 2. General Solution to the Cauchy Problem (`Theorem 5.3`) -/

section GeneralSolution

/-- General solution (`\eqref{gensolwave}`) to the backward discrete wave equation with initial
displacement `u₀` and initial backward velocity `v₀`:
$$u(n; t) = \sum_{k \in \mathbb{Z}} \left(u_k^0 u_1(n - k; t) + v_k^0 u_2(n - k; t)\right).$$ -/
def waveGenSol (c : ℝ) (u₀ v₀ : ℤ → ℝ) (n t : ℤ) : ℝ :=
  ∑' k : ℤ, (u₀ k * waveFundSol1 c (n - k) t + v₀ k * waveFundSol2 c (n - k) t)

/-- Definitional expansion of `waveGenSol`. -/
theorem waveGenSol_def (c : ℝ) (u₀ v₀ : ℤ → ℝ) (n t : ℤ) :
    waveGenSol c u₀ v₀ n t =
      ∑' k : ℤ, (u₀ k * waveFundSol1 c (n - k) t + v₀ k * waveFundSol2 c (n - k) t) := rfl

private lemma summable_natCast_pow_mul_pow (d : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun m : ℕ ↦ (m : ℝ) ^ d * r ^ m) := by
  let g : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ) ^ d * r ^ (m + 1)
  have hg_pos : ∀ m : ℕ, 0 < g m := fun m ↦ by dsimp [g]; positivity
  have hrat : Tendsto (fun m : ℕ ↦ ‖g (m + 1)‖ / ‖g m‖) atTop (𝓝 r) := by
    have h1 : Tendsto (fun m : ℕ ↦ (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ d * r)
        atTop (𝓝 r) := by
      have ha : Tendsto (fun m : ℕ ↦ (1 : ℝ) + 2 / (m : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      have hb : Tendsto (fun m : ℕ ↦ (1 : ℝ) + 1 / (m : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      have hbase : Tendsto (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
        have hdiv := ha.div hb one_ne_zero
        rw [div_one] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [eventually_ne_atTop 0] with m hm
        have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
        simp only [Pi.div_apply]; push_cast; field_simp [hm']
      simpa using (hbase.pow d).mul tendsto_const_nhds
    refine h1.congr fun m ↦ ?_
    rw [Real.norm_of_nonneg (hg_pos (m + 1)).le, Real.norm_of_nonneg (hg_pos m).le]
    dsimp [g]; rw [div_pow, pow_succ]
    field_simp [(by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0), hr0.ne']
  exact (summable_nat_add_iff 1).mp
    (summable_of_ratio_test_tendsto_lt_one hr1 (Eventually.of_forall fun m ↦ (hg_pos m).ne') hrat)

private lemma summable_waveFundSol1_nat {c : ℝ} (hc : c ≠ 0) {s : ℤ} (hs : -1 ≤ s) :
    Summable (fun m : ℕ ↦ |waveFundSol1 c (m : ℤ) s|) := by
  rcases eq_or_lt_of_le hs with rfl | hs0
  · refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
    simp only [Finset.mem_singleton] at hm; simp [hm]
  · have hs0' : 0 ≤ s := by omega
    rcases eq_or_lt_of_le hs0' with rfl | hs1
    · refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
      simp only [Finset.mem_singleton] at hm; simp [hm]
    · set τ : ℕ := s.toNat
      have hτ1 : 1 ≤ τ := by omega
      have hs_eq : s = (τ : ℤ) := (Int.toNat_of_nonneg hs0').symm
      set c2 : ℝ := 2 * c
      have hc2 : c2 ≠ 0 := mul_ne_zero two_ne_zero hc
      set r : ℝ := |c2| / (1 + Real.sqrt (1 + c2 ^ 2))
      have hr0 : 0 < r := div_pos (abs_pos.mpr hc2) (by positivity)
      have hr1 : r < 1 := by
        rw [div_lt_one (by positivity), ← Real.sqrt_sq_eq_abs]
        linarith [Real.sqrt_lt_sqrt (sq_nonneg c2) (by linarith : c2 ^ 2 < 1 + c2 ^ 2)]
      set K : ℝ := (1 + c2 ^ 2) ^ (-(τ : ℝ) / 2) / Real.Gamma τ
      have hK_pos : 0 < K :=
        div_pos (Real.rpow_pos_of_pos (by positivity) _)
          (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega)))
      set D : ℕ → ℂ := fun m ↦
        ((sign c2 : ℂ) ^ m) * ((m : ℂ) ^ ((τ : ℤ) - 1)) * ((r : ℂ) ^ m) *
          (((1 + c2 ^ 2 : ℝ) : ℂ) ^ (-(τ : ℂ) / 2) / (Real.Gamma τ : ℂ))
      have hev : ∀ᶠ m : ℕ in atTop,
          ‖backDiscreteJ m c2 τ‖ ≤ 2 * K * (m : ℝ) ^ (τ - 1) * r ^ m := by
        filter_upwards [(tendsto_backDiscreteJ_atTop_order hc2 hτ1).eventually
          (Metric.ball_mem_nhds 1 zero_lt_one), eventually_ne_atTop 0] with m hm hm0
        rw [dist_eq_norm] at hm
        change ‖backDiscreteJ m c2 τ / D m - 1‖ < 1 at hm
        have hq_le : ‖backDiscreteJ m c2 τ / D m‖ ≤ 2 := by
          calc ‖backDiscreteJ m c2 τ / D m‖
              = ‖(backDiscreteJ m c2 τ / D m - 1) + 1‖ := by ring_nf
            _ ≤ ‖backDiscreteJ m c2 τ / D m - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
            _ ≤ 1 + 1 := by norm_num; linarith
            _ = 2 := by norm_num
        have hD_norm : ‖D m‖ = K * (m : ℝ) ^ (τ - 1) * r ^ m := by
          dsimp [D, K]
          have hsign_norm : ‖(sign c2 : ℂ)‖ = 1 := by
            rcases lt_trichotomy c2 0 with hlt | hc2_zero | hgt
            · simp [sign_neg hlt]
            · exact absurd hc2_zero hc2
            · simp [sign_pos hgt]
          have hcpow : ((1 + c2 ^ 2 : ℝ) : ℂ) ^ (-(τ : ℂ) / 2) =
              (((1 + c2 ^ 2) ^ (-(τ : ℝ) / 2) : ℝ) : ℂ) := by
            rw [Complex.ofReal_cpow (by positivity)]; congr 1; push_cast; ring
          rw [norm_mul, norm_mul, norm_mul, norm_div, norm_pow, hsign_norm, one_pow, one_mul,
            show ((τ : ℤ) - 1) = ((τ - 1 : ℕ) : ℤ) by omega, zpow_natCast, norm_pow,
            Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
            hcpow, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_pos_of_pos (by positivity) _).le,
            Complex.norm_real,
            Real.norm_of_nonneg (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).le]
          ring
        have hD_ne : D m ≠ 0 := by
          rw [← norm_ne_zero_iff, hD_norm]
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hD_ne), hD_norm] at hq_le
        linarith
      have hsum_all : Summable (fun m : ℕ ↦ ‖backDiscreteJ m c2 τ‖) :=
        Summable.of_norm_bounded_eventually_nat
          ((summable_natCast_pow_mul_pow (τ - 1) hr0 hr1).mul_left (2 * K))
          (hev.mono fun m hm ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            simpa only [mul_assoc] using hm)
      have hsum_even : Summable (fun m : ℕ ↦ ‖backDiscreteJ (2 * m) c2 τ‖) :=
        hsum_all.comp_injective (fun a b h ↦ by omega)
      have hc2' : (c2 : ℂ) = 2 * (c : ℂ) := by dsimp [c2]; push_cast; ring
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) hsum_even
      rw [hs_eq, waveFundSol1_def, Int.natAbs_natCast, ← hc2']
      exact Complex.abs_re_le_norm _

private lemma summable_waveFundSol1_shift {c : ℝ} (hc : c ≠ 0) (n : ℤ) {s : ℤ} (hs : -1 ≤ s) :
    Summable (fun k : ℤ ↦ |waveFundSol1 c (n - k) s|) := by
  have hpos : Summable (fun m : ℕ ↦ |waveFundSol1 c (m : ℤ) s|) :=
    summable_waveFundSol1_nat hc hs
  have hneg : Summable (fun m : ℕ ↦ |waveFundSol1 c (-(m : ℤ)) s|) := by
    have heq : (fun m : ℕ ↦ |waveFundSol1 c (-(m : ℤ)) s|) =
        (fun m : ℕ ↦ |waveFundSol1 c (m : ℤ) s|) := by
      ext m
      exact congrArg abs (waveFundSol1_neg_left c (m : ℤ) s)
    rw [heq]
    exact hpos
  exact ((Equiv.subLeft n).summable_iff (f := fun j : ℤ ↦ |waveFundSol1 c j s|)).mpr
    (summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, hneg⟩)

private lemma summable_waveFundSol2_shift {c : ℝ} (hc : c ≠ 0) (n : ℤ) {t : ℤ} (_ht : -1 ≤ t) :
    Summable (fun k : ℤ ↦ |waveFundSol2 c (n - k) t|) := by
  have hsum_range : Summable (fun k : ℤ ↦
      if 0 ≤ t then ∑ s ∈ Finset.range (t.toNat + 1), |waveFundSol1 c (n - k) (s : ℤ)| else 0) := by
    by_cases ht0 : 0 ≤ t
    · simp only [ht0, ↓reduceIte]
      exact summable_sum fun s _ ↦ summable_waveFundSol1_shift hc n (by omega)
    · simp [ht0]
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
    (hsum_range.add (summable_waveFundSol1_shift hc n (le_refl (-1))))
  rw [waveFundSol2_def]
  calc |(if 0 ≤ t then ∑ s ∈ Finset.range (t.toNat + 1), waveFundSol1 c (n - k) (s : ℤ) else 0) -
          waveFundSol1 c (n - k) (-1)|
      ≤ |if 0 ≤ t then ∑ s ∈ Finset.range (t.toNat + 1), waveFundSol1 c (n - k) (s : ℤ) else 0| +
          |waveFundSol1 c (n - k) (-1)| := abs_sub _ _
    _ ≤ (if 0 ≤ t then ∑ s ∈ Finset.range (t.toNat + 1), |waveFundSol1 c (n - k) (s : ℤ)| else 0) +
          |waveFundSol1 c (n - k) (-1)| := by
        gcongr
        by_cases ht0 : 0 ≤ t
        · simp only [ht0, ↓reduceIte]; exact Finset.abs_sum_le_sum_abs _ _
        · simp [ht0]

/-- Absolute convergence of the general-solution series (`Theorem 5.3`). -/
theorem waveGenSol_summable {c : ℝ} (hc : c ≠ 0) {u₀ v₀ : ℤ → ℝ}
    (hu₀ : ∃ M₁ : ℝ, ∀ k : ℤ, |u₀ k| ≤ M₁)
    (hv₀ : ∃ M₂ : ℝ, ∀ k : ℤ, |v₀ k| ≤ M₂)
    (n : ℤ) {t : ℤ} (ht : -1 ≤ t) :
    Summable (fun k : ℤ ↦ ‖u₀ k * waveFundSol1 c (n - k) t + v₀ k * waveFundSol2 c (n - k) t‖) := by
  obtain ⟨M₁, hM₁⟩ := hu₀
  obtain ⟨M₂, hM₂⟩ := hv₀
  set B₁ : ℝ := max M₁ 0
  set B₂ : ℝ := max M₂ 0
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (((summable_waveFundSol1_shift hc n ht).mul_left B₁).add
      ((summable_waveFundSol2_shift hc n ht).mul_left B₂))
  rw [Real.norm_eq_abs]
  calc |u₀ k * waveFundSol1 c (n - k) t + v₀ k * waveFundSol2 c (n - k) t|
      ≤ |u₀ k| * |waveFundSol1 c (n - k) t| + |v₀ k| * |waveFundSol2 c (n - k) t| := by
        simpa only [abs_mul] using
          abs_add_le (u₀ k * waveFundSol1 c (n - k) t) (v₀ k * waveFundSol2 c (n - k) t)
    _ ≤ B₁ * |waveFundSol1 c (n - k) t| + B₂ * |waveFundSol2 c (n - k) t| := by
        gcongr
        · exact (hM₁ k).trans (le_max_left _ _)
        · exact (hM₂ k).trans (le_max_left _ _)

/-- Initial displacement `u(n; 0) = u₀(n)` (`\eqref{genInitialCon}`). -/
@[simp]
theorem waveGenSol_init_zero (c : ℝ) (u₀ v₀ : ℤ → ℝ) (n : ℤ) :
    waveGenSol c u₀ v₀ n 0 = u₀ n := by
  rw [waveGenSol_def, tsum_eq_single n]
  · simp
  · intro k hk
    have hnk : n - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
    simp [hnk]

/-- Initial backward velocity `\overline{\partial}_t u(n; 0) = v₀(n)` (`\eqref{genInitialCon}`). -/
theorem waveGenSol_init_diff (c : ℝ) (u₀ v₀ : ℤ → ℝ) (n : ℤ) :
    backDiffOp (waveGenSol c u₀ v₀ n) 0 = v₀ n := by
  rw [backDiffOp_apply, waveGenSol_init_zero, waveGenSol_def, show (0 : ℤ) - 1 = -1 by omega,
    tsum_eq_single n]
  · simp
  · intro k hk
    have hnk : n - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
    simp [hnk]

/-- **Theorem 5.3 (Existence, `\label{thgensol}`)**: For `c ≠ 0` and bounded initial data
`u₀, v₀ : ℤ → ℝ`, `waveGenSol c u₀ v₀` solves the backward discrete wave equation. -/
theorem waveGenSol_isBackWaveSol {c : ℝ} (hc : c ≠ 0) {u₀ v₀ : ℤ → ℝ}
    (hu₀ : ∃ M₁ : ℝ, ∀ k : ℤ, |u₀ k| ≤ M₁)
    (hv₀ : ∃ M₂ : ℝ, ∀ k : ℤ, |v₀ k| ≤ M₂) :
    IsBackWaveSol c (waveGenSol c u₀ v₀) := by
  intro n t ht
  have hsum : ∀ (m : ℤ) {s : ℤ}, -1 ≤ s →
      Summable (fun k : ℤ ↦ u₀ k * waveFundSol1 c (m - k) s + v₀ k * waveFundSol2 c (m - k) s) :=
    fun m s hs ↦ (waveGenSol_summable hc hu₀ hv₀ m hs).of_norm
  simp only [backDiffOp_two_apply, two_nsmul, ← two_mul, waveGenSol_def]
  have hs0 := hsum n (by omega : -1 ≤ (t : ℤ))
  have hs1 := hsum n (by omega : -1 ≤ (t : ℤ) - 1)
  have hs2 := hsum n (by omega : -1 ≤ (t : ℤ) - 2)
  have hsp := hsum (n + 1) (by omega : -1 ≤ (t : ℤ))
  have hsm := hsum (n - 1) (by omega : -1 ≤ (t : ℤ))
  have hlhs :
      (∑' k : ℤ, (u₀ k * waveFundSol1 c (n - k) t + v₀ k * waveFundSol2 c (n - k) t)) -
        2 * (∑' k : ℤ, (u₀ k * waveFundSol1 c (n - k) (t - 1) +
          v₀ k * waveFundSol2 c (n - k) (t - 1))) +
        (∑' k : ℤ, (u₀ k * waveFundSol1 c (n - k) (t - 2) +
          v₀ k * waveFundSol2 c (n - k) (t - 2))) =
      ∑' k : ℤ, ((u₀ k * waveFundSol1 c (n - k) t + v₀ k * waveFundSol2 c (n - k) t) -
        2 * (u₀ k * waveFundSol1 c (n - k) (t - 1) + v₀ k * waveFundSol2 c (n - k) (t - 1)) +
        (u₀ k * waveFundSol1 c (n - k) (t - 2) + v₀ k * waveFundSol2 c (n - k) (t - 2))) := by
    rw [← hs1.tsum_mul_left 2, ← hs0.tsum_sub (hs1.mul_left 2),
      ← (hs0.sub (hs1.mul_left 2)).tsum_add hs2]
  have hrhs :
      c ^ 2 * ((∑' k : ℤ, (u₀ k * waveFundSol1 c (n + 1 - k) t +
          v₀ k * waveFundSol2 c (n + 1 - k) t)) -
        2 * (∑' k : ℤ, (u₀ k * waveFundSol1 c (n - k) t + v₀ k * waveFundSol2 c (n - k) t)) +
        (∑' k : ℤ, (u₀ k * waveFundSol1 c (n - 1 - k) t +
          v₀ k * waveFundSol2 c (n - 1 - k) t))) =
      ∑' k : ℤ, c ^ 2 * ((u₀ k * waveFundSol1 c (n + 1 - k) t +
          v₀ k * waveFundSol2 c (n + 1 - k) t) -
        2 * (u₀ k * waveFundSol1 c (n - k) t + v₀ k * waveFundSol2 c (n - k) t) +
        (u₀ k * waveFundSol1 c (n - 1 - k) t + v₀ k * waveFundSol2 c (n - 1 - k) t)) := by
    rw [← hs0.tsum_mul_left 2, ← hsp.tsum_sub (hs0.mul_left 2),
      ← (hsp.sub (hs0.mul_left 2)).tsum_add hsm, ← tsum_mul_left]
  rw [hlhs, hrhs]
  refine tsum_congr fun k ↦ ?_
  have h1 := waveFundSol1_isBackWaveSol c (n - k) t ht
  have h2 := waveFundSol2_isBackWaveSol c (n - k) t ht
  rw [backDiffOp_two_apply, two_nsmul] at h1 h2
  rw [show n + 1 - k = n - k + 1 by omega, show n - 1 - k = n - k - 1 by omega]
  linear_combination u₀ k * h1 + v₀ k * h2

private lemma waveGenSol_bdd {c : ℝ} (hc : c ≠ 0) {u₀ v₀ : ℤ → ℝ}
    (hu₀ : ∃ M₁ : ℝ, ∀ k : ℤ, |u₀ k| ≤ M₁)
    (hv₀ : ∃ M₂ : ℝ, ∀ k : ℤ, |v₀ k| ≤ M₂) (t : ℕ) :
    ∃ B : ℝ, ∀ n : ℤ, |waveGenSol c u₀ v₀ n (t : ℤ)| ≤ B := by
  have ⟨M₁, hM₁⟩ := hu₀
  have ⟨M₂, hM₂⟩ := hv₀
  set B₁ : ℝ := max M₁ 0
  set B₂ : ℝ := max M₂ 0
  have hs1 : Summable (fun j : ℤ ↦ |waveFundSol1 c j (t : ℤ)|) := by
    simpa [waveFundSol1_neg_left] using
      summable_waveFundSol1_shift hc 0 (by omega : -1 ≤ (t : ℤ))
  have hs2 : Summable (fun j : ℤ ↦ |waveFundSol2 c j (t : ℤ)|) := by
    simpa [waveFundSol2_neg_left] using
      summable_waveFundSol2_shift hc 0 (by omega : -1 ≤ (t : ℤ))
  refine ⟨B₁ * (∑' j : ℤ, |waveFundSol1 c j (t : ℤ)|) +
    B₂ * (∑' j : ℤ, |waveFundSol2 c j (t : ℤ)|), fun n ↦ ?_⟩
  rw [waveGenSol_def, ← Real.norm_eq_abs]
  have hdom1 := (summable_waveFundSol1_shift hc n (by omega : -1 ≤ (t : ℤ))).mul_left B₁
  have hdom2 := (summable_waveFundSol2_shift hc n (by omega : -1 ≤ (t : ℤ))).mul_left B₂
  calc ‖∑' k : ℤ, (u₀ k * waveFundSol1 c (n - k) t + v₀ k * waveFundSol2 c (n - k) t)‖
      ≤ ∑' k : ℤ, (B₁ * |waveFundSol1 c (n - k) t| + B₂ * |waveFundSol2 c (n - k) t|) :=
        (norm_tsum_le_tsum_norm (waveGenSol_summable hc hu₀ hv₀ n (by omega))).trans
          (Summable.tsum_le_tsum (fun k ↦ by
            rw [Real.norm_eq_abs]
            calc |u₀ k * waveFundSol1 c (n - k) t + v₀ k * waveFundSol2 c (n - k) t|
                ≤ |u₀ k| * |waveFundSol1 c (n - k) t| + |v₀ k| * |waveFundSol2 c (n - k) t| := by
                  simpa only [abs_mul] using
                    abs_add_le (u₀ k * waveFundSol1 c (n - k) t) (v₀ k * waveFundSol2 c (n - k) t)
              _ ≤ B₁ * |waveFundSol1 c (n - k) t| + B₂ * |waveFundSol2 c (n - k) t| := by
                  gcongr
                  · exact (hM₁ k).trans (le_max_left _ _)
                  · exact (hM₂ k).trans (le_max_left _ _))
            (waveGenSol_summable hc hu₀ hv₀ n (by omega)) (hdom1.add hdom2))
    _ = B₁ * (∑' j : ℤ, |waveFundSol1 c j (t : ℤ)|) +
          B₂ * (∑' j : ℤ, |waveFundSol2 c j (t : ℤ)|) := by
        rw [Summable.tsum_add hdom1 hdom2, tsum_mul_left, tsum_mul_left,
          ← (Equiv.subLeft n).tsum_eq (fun j : ℤ ↦ |waveFundSol1 c j (t : ℤ)|),
          ← (Equiv.subLeft n).tsum_eq (fun j : ℤ ↦ |waveFundSol2 c j (t : ℤ)|)]
        dsimp [Equiv.subLeft]

/-- **Theorem 5.3 (Uniqueness, `\label{thgensol}`)**: Any spatially bounded solution `w` of the
backward discrete wave equation with the same Cauchy data `(u₀, v₀)` coincides with
`waveGenSol c u₀ v₀` at every `(n, t) ∈ ℤ × ℕ`. -/
theorem waveGenSol_unique {c : ℝ} (hc : c ≠ 0) {u₀ v₀ : ℤ → ℝ}
    (hu₀ : ∃ M₁ : ℝ, ∀ k : ℤ, |u₀ k| ≤ M₁)
    (hv₀ : ∃ M₂ : ℝ, ∀ k : ℤ, |v₀ k| ≤ M₂)
    {w : ℤ → ℤ → ℝ} (hw_eq : IsBackWaveSol c w)
    (hw0 : ∀ n : ℤ, w n 0 = u₀ n)
    (hw1 : ∀ n : ℤ, backDiffOp (w n) 0 = v₀ n)
    (hw_bdd : ∀ t : ℕ, ∃ B : ℝ, ∀ n : ℤ, |w n t| ≤ B)
    (n : ℤ) (t : ℕ) :
    w n t = waveGenSol c u₀ v₀ n t := by
  let d : ℤ → ℤ → ℝ := fun m s ↦ w m s - waveGenSol c u₀ v₀ m s
  have hd0 : ∀ m : ℤ, d m 0 = 0 := fun m ↦ by simp [d, hw0 m]
  have hdm1 : ∀ m : ℤ, d m (-1) = 0 := fun m ↦ by
    have h1 := hw1 m
    have h2 := waveGenSol_init_diff c u₀ v₀ m
    rw [backDiffOp_apply, show (0 : ℤ) - 1 = -1 by omega] at h1 h2
    dsimp [d]; linarith [hw0 m, waveGenSol_init_zero c u₀ v₀ m]
  have hd_eq : IsBackWaveSol c d := by
    intro m s hs
    have h1 := hw_eq m s hs
    have h2 := waveGenSol_isBackWaveSol hc hu₀ hv₀ m s hs
    simp only [d, backDiffOp_two_apply, two_nsmul] at h1 h2 ⊢
    linear_combination h1 - h2
  suffices hzero : ∀ s : ℕ, ∀ m : ℤ, d m s = 0 from sub_eq_zero.mp (hzero t n)
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases s with _ | s'
    · exact hd0
    · set τ : ℕ := s' + 1
      have hprev1 : ∀ m : ℤ, d m ((τ : ℤ) - 1) = 0 := fun m ↦ by
        rw [show ((τ : ℤ) - 1) = (s' : ℤ) by dsimp [τ]; omega]; exact ih s' (by omega) m
      have hprev2 : ∀ m : ℤ, d m ((τ : ℤ) - 2) = 0 := fun m ↦ by
        rcases s' with _ | s''
        · simp only [show ((τ : ℤ) - 2) = -1 from rfl]; exact hdm1 m
        · simp only [show ((τ : ℤ) - 2) = (s'' : ℤ) by dsimp [τ]; omega]; exact ih s'' (by omega) m
      have hdiag : ∀ m : ℤ, (1 + 2 * c ^ 2) * |d m τ| ≤
          c ^ 2 * (|d (m + 1) τ| + |d (m - 1) τ|) := by
        intro m
        have heq := hd_eq m τ (by omega : 1 ≤ τ)
        rw [backDiffOp_two_apply, two_nsmul, hprev1 m, hprev2 m] at heq
        have habs := congrArg abs (show (1 + 2 * c ^ 2) * d m τ =
          c ^ 2 * (d (m + 1) τ + d (m - 1) τ) by linear_combination heq)
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 + 2 * c ^ 2),
          abs_of_nonneg (sq_nonneg c)] at habs
        exact habs.le.trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg c))
      obtain ⟨B₁, hB₁⟩ := hw_bdd τ
      obtain ⟨B₂, hB₂⟩ := waveGenSol_bdd hc hu₀ hv₀ τ
      have hbdd : BddAbove (Set.range (fun m : ℤ ↦ |d m τ|)) :=
        ⟨B₁ + B₂, by rintro _ ⟨m, rfl⟩; exact (abs_sub _ _).trans (add_le_add (hB₁ m) (hB₂ m))⟩
      set S : ℝ := sSup (Set.range (fun m : ℤ ↦ |d m τ|))
      have hle_S : ∀ m : ℤ, |d m τ| ≤ S := fun m ↦ le_csSup hbdd ⟨m, rfl⟩
      have hS_nonneg : 0 ≤ S := (abs_nonneg _).trans (hle_S 0)
      have hS_le : S ≤ (2 * c ^ 2 * S) / (1 + 2 * c ^ 2) := by
        refine csSup_le ⟨|d 0 τ|, 0, rfl⟩ ?_
        rintro _ ⟨m, rfl⟩
        rw [le_div_iff₀ (by positivity : 0 < 1 + 2 * c ^ 2), mul_comm]
        calc (1 + 2 * c ^ 2) * |d m τ|
            ≤ c ^ 2 * (|d (m + 1) τ| + |d (m - 1) τ|) := hdiag m
          _ ≤ c ^ 2 * (S + S) :=
              mul_le_mul_of_nonneg_left (add_le_add (hle_S _) (hle_S _)) (sq_nonneg c)
          _ = 2 * c ^ 2 * S := by ring
      rw [le_div_iff₀ (by positivity : 0 < 1 + 2 * c ^ 2)] at hS_le
      have hS_zero : S = 0 := by nlinarith
      intro m
      have hm_le : |d m τ| ≤ 0 := hS_zero ▸ hle_S m
      exact abs_nonpos_iff.mp hm_le

end GeneralSolution

/-! ### 3. Large-Time Asymptotics (`Corollaries 5.4 & 5.5`) and Source Discrepancy Witnesses -/

section WaveAsymptoticsAndErrata

private lemma wave_asympt_amp_simp {c : ℝ} (hc : 0 < c) (t : ℕ) :
    Real.sqrt 2 / Real.sqrt (Real.pi * t * |2 * c|) = 1 / Real.sqrt (Real.pi * t * c) := by
  have hc2 : 0 < 2 * c := by positivity
  have hmul : Real.pi * t * |2 * c| = 2 * (Real.pi * t * c) := by rw [abs_of_pos hc2]; ring
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [hmul, Real.sqrt_mul zero_le_two, div_mul_eq_div_div, div_self hs2]

/-- **Corollary 5.4 (`\label{cor forward asympt}`)**: Large-time (`t → ∞`) asymptotic behavior of
the first fundamental solution $J_{2|n|}^{2c}(t)$ to the forward discrete wave equation for
$c > 0$. -/
theorem tendsto_fwdWaveFundSol_atTop_time {c : ℝ} (hc : 0 < c) (n : ℤ) :
    let θ := Real.arccos ((1 + 4 * c ^ 2) ^ (-(1 / 2 : ℝ)))
    Tendsto (fun t : ℕ ↦
      (discreteJ (2 * n.natAbs) (2 * (c : ℂ)) t).re /
        ((1 / Real.sqrt (Real.pi * t * c)) * ((1 + 4 * c ^ 2) ^ ((t : ℝ) / 2 + 1 / 4))) -
        Real.cos (((t : ℝ) + 1 / 2) * θ - Real.pi / 4 - (n.natAbs : ℝ) * Real.pi))
      atTop (𝓝 0) := by
  intro θ
  have hc2 : 0 < 2 * c := by positivity
  have hbase := (Complex.continuous_re.tendsto 0).comp
    (tendsto_discreteJ_atTop_time hc2.ne' (2 * n.natAbs))
  rw [Complex.zero_re] at hbase
  refine hbase.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t _
  dsimp only [Function.comp]
  have hθ_eq : Real.arccos ((1 + (2 * c) ^ 2) ^ (-(1 / 2 : ℝ))) = θ := by dsimp [θ]; ring_nf
  have hsign : ((sign (2 * c) : ℂ) ^ (2 * n.natAbs)) = 1 := by rw [sign_pos hc2]; simp
  have hpow : (1 + (2 * c) ^ 2) ^ ((t : ℝ) / 2 + 1 / 4) =
      (1 + 4 * c ^ 2) ^ ((t : ℝ) / 2 + 1 / 4) := by ring_nf
  have hc_cast : ((2 * c : ℝ) : ℂ) = 2 * (c : ℂ) := by push_cast; ring
  have hden_cast : (((sign (2 * c) : ℂ) ^ (2 * n.natAbs)) *
      (Real.sqrt 2 / Real.sqrt (Real.pi * t * |2 * c|) : ℝ) *
      ((1 + (2 * c) ^ 2) ^ ((t : ℝ) / 2 + 1 / 4) : ℝ)) =
      (((1 / Real.sqrt (Real.pi * t * c)) *
        ((1 + 4 * c ^ 2) ^ ((t : ℝ) / 2 + 1 / 4)) : ℝ) : ℂ) := by
    rw [hsign, wave_asympt_amp_simp hc t, hpow, one_mul, Complex.ofReal_mul]
  have hphase : ((2 * n.natAbs : ℕ) : ℝ) * Real.pi / 2 = (n.natAbs : ℝ) * Real.pi := by
    push_cast; ring
  rw [hθ_eq, hc_cast, hden_cast, hphase, Complex.sub_re, Complex.ofReal_re,
    div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, ← div_eq_mul_inv]

/-- **Corollary 5.5 (`\label{cor backward asympt}`)**: Large-time (`t → ∞`) asymptotic behavior of
the first fundamental solution `waveFundSol1 c n t` to the backward discrete wave equation for
$c > 0$. -/
theorem tendsto_backWaveFundSol_atTop_time {c : ℝ} (hc : 0 < c) (n : ℤ) :
    let θ := Real.arccos ((1 + 4 * c ^ 2) ^ (-(1 / 2 : ℝ)))
    Tendsto (fun t : ℕ ↦
      waveFundSol1 c n t /
        ((1 / Real.sqrt (Real.pi * t * c)) * ((1 + 4 * c ^ 2) ^ (-(t : ℝ) / 2 + 1 / 4))) -
        Real.cos (((t : ℝ) - 1 / 2) * θ - Real.pi / 4 - (n.natAbs : ℝ) * Real.pi))
      atTop (𝓝 0) := by
  intro θ
  have hc2 : 0 < 2 * c := by positivity
  have hbase := (Complex.continuous_re.tendsto 0).comp
    (tendsto_backDiscreteJ_atTop_time hc2.ne' (2 * n.natAbs))
  rw [Complex.zero_re] at hbase
  refine hbase.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t _
  dsimp only [Function.comp]
  have hθ_eq : Real.arccos ((1 + (2 * c) ^ 2) ^ (-(1 / 2 : ℝ))) = θ := by dsimp [θ]; ring_nf
  have hsign : ((sign (2 * c) : ℂ) ^ (2 * n.natAbs)) = 1 := by rw [sign_pos hc2]; simp
  have hpow : (1 + (2 * c) ^ 2) ^ (-(t : ℝ) / 2 + 1 / 4) =
      (1 + 4 * c ^ 2) ^ (-(t : ℝ) / 2 + 1 / 4) := by ring_nf
  have hc_cast : ((2 * c : ℝ) : ℂ) = 2 * (c : ℂ) := by push_cast; ring
  have hden_cast : (((sign (2 * c) : ℂ) ^ (2 * n.natAbs)) *
      (Real.sqrt 2 / Real.sqrt (Real.pi * t * |2 * c|) : ℝ) *
      ((1 + (2 * c) ^ 2) ^ (-(t : ℝ) / 2 + 1 / 4) : ℝ)) =
      (((1 / Real.sqrt (Real.pi * t * c)) *
        ((1 + 4 * c ^ 2) ^ (-(t : ℝ) / 2 + 1 / 4)) : ℝ) : ℂ) := by
    rw [hsign, wave_asympt_amp_simp hc t, hpow, one_mul, Complex.ofReal_mul]
  have hphase : ((2 * n.natAbs : ℕ) : ℝ) * Real.pi / 2 = (n.natAbs : ℝ) * Real.pi := by
    push_cast; ring
  rw [waveFundSol1_def, hθ_eq, hc_cast, hden_cast, hphase, Complex.sub_re, Complex.ofReal_re,
    div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, ← div_eq_mul_inv]

/-- Source discrepancy witness (`\eqref{backWaveEq}`, `\eqref{eq. u2 defn}`): at `t = 0` and `n
= 0`,
`\overline{\partial}_t^2 u_2(0; 0) = u_2(0; 0) - 2 u_2(0; -1) + u_2(0; -2)` evaluates `u_2` outside
its domain `t \ge -1` and gives `1 \ne 0 = c^2 \Delta_{\mathbb{Z}} u_2(0; 0)`. -/
theorem backWaveEq_at_zero_counterexample :
    (backDiffOp^[2]) (waveFundSol2 1 0) 0 = 1 ∧
      1 ^ 2 * (waveFundSol2 1 (0 + 1) 0 - 2 * waveFundSol2 1 0 0 +
        waveFundSol2 1 (0 - 1) 0) = 0 := by
  refine ⟨?_, by simp⟩
  have hm2 : waveFundSol2 1 0 (-2) = -1 := by simp [waveFundSol2_def]
  rw [backDiffOp_two_apply, two_nsmul, waveFundSol2_init_zero,
    show (0 : ℤ) - 1 = -1 by omega, show (0 : ℤ) - 2 = -2 by omega,
    waveFundSol2_neg_one, waveFundSol1_neg_one, hm2]
  norm_num

private lemma not_tendsto_cos_nat_mul_add_zero (a b : ℝ)
    (hb : Real.sin a = 0 → Real.cos b ≠ 0) :
    ¬ Tendsto (fun t : ℕ ↦ Real.cos ((t : ℝ) * a + b)) atTop (𝓝 0) := by
  intro hlim
  have hlim1 : Tendsto (fun t : ℕ ↦ Real.cos (((t + 1 : ℕ) : ℝ) * a + b)) atTop (𝓝 0) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hsin_lim : Tendsto (fun t : ℕ ↦ Real.sin ((t : ℝ) * a + b) * Real.sin a) atTop (𝓝 0) := by
    have hsub := (hlim.mul_const (Real.cos a)).sub hlim1
    rw [zero_mul, sub_zero] at hsub
    refine hsub.congr fun t ↦ ?_
    have harg : ((t + 1 : ℕ) : ℝ) * a + b = ((t : ℝ) * a + b) + a := by push_cast; ring
    rw [harg, Real.cos_add ((t : ℝ) * a + b) a]
    ring
  have hsin_sq_lim : Tendsto (fun _ : ℕ ↦ Real.sin a ^ 2) atTop (𝓝 0) := by
    have h1 := ((hlim.mul_const (Real.sin a)).pow 2).add (hsin_lim.pow 2)
    have hz : (0 * Real.sin a) ^ 2 + (0 : ℝ) ^ 2 = 0 := by ring
    rw [hz] at h1
    refine h1.congr fun t ↦ ?_
    have hcs := Real.cos_sq_add_sin_sq ((t : ℝ) * a + b)
    linear_combination Real.sin a ^ 2 * hcs
  have hsin0 : Real.sin a = 0 :=
    sq_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds hsin_sq_lim)
  have hcos_sq_a : Real.cos a ^ 2 = 1 := by
    have hcs := Real.cos_sq_add_sin_sq a
    rw [hsin0] at hcs
    linarith
  have hconst_sq : ∀ t : ℕ, Real.cos ((t : ℝ) * a + b) ^ 2 = Real.cos b ^ 2 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have harg : ((t + 1 : ℕ) : ℝ) * a + b = ((t : ℝ) * a + b) + a := by push_cast; ring
      rw [harg, Real.cos_add, hsin0, mul_zero, sub_zero, mul_pow, ih, hcos_sq_a, mul_one]
  have hcosb_lim : Tendsto (fun _ : ℕ ↦ Real.cos b ^ 2) atTop (𝓝 0) := by
    have h2 := hlim.pow 2
    rw [zero_pow two_ne_zero] at h2
    exact h2.congr hconst_sq
  have hcosb0 : Real.cos b = 0 :=
    sq_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds hcosb_lim)
  exact hb hsin0 hcosb0

/-- **Counterexample to literal `+ n\pi / 2` phase in Theorem 1.2 (`\eqref{asymp1}`,
`main.tex`, lines 260–263)**: for `c = 1` and odd order `n = 1`, `discreteJ 1 1 t` does not satisfy
the asymptotic formula with `+ n\pi / 2` in place of `- n\pi / 2`. -/
theorem tendsto_discreteJ_atTop_time_phase_counterexample :
    let θ := Real.arccos ((1 + (1 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)))
    ¬ Tendsto (fun t : ℕ ↦
      discreteJ 1 (1 : ℝ) t /
        (((sign (1 : ℝ) : ℂ) ^ 1) *
          (Real.sqrt 2 / Real.sqrt (Real.pi * t * |(1 : ℝ)|) : ℝ) *
          ((1 + (1 : ℝ) ^ 2) ^ ((t : ℝ) / 2 + 1 / 4) : ℝ)) -
        (Real.cos (((t : ℝ) + 1 / 2) * θ - Real.pi / 4 + (1 : ℝ) * Real.pi / 2) : ℂ))
      atTop (𝓝 0) := by
  intro θ hbad
  have htrue := tendsto_discreteJ_atTop_time (one_ne_zero : (1 : ℝ) ≠ 0) 1
  have hdiff_re := (Complex.continuous_re.tendsto ((0 : ℂ) - 0)).comp (htrue.sub hbad)
  rw [sub_self, Complex.zero_re] at hdiff_re
  have hcos_lim : Tendsto
      (fun t : ℕ ↦ Real.cos ((t : ℝ) * θ + (θ / 2 - 3 * Real.pi / 4))) atTop (𝓝 0) := by
    have h1 := hdiff_re.const_mul (-1 / 2 : ℝ)
    rw [mul_zero] at h1
    refine h1.congr fun t ↦ ?_
    dsimp only [Function.comp]
    have harg1 : ((t : ℝ) + 1 / 2) * θ - Real.pi / 4 + (1 : ℝ) * Real.pi / 2 =
        (((t : ℝ) + 1 / 2) * θ - Real.pi / 4 - (1 : ℝ) * Real.pi / 2) + Real.pi := by ring
    have harg2 : ((t : ℝ) + 1 / 2) * θ - Real.pi / 4 - ((1 : ℕ) : ℝ) * Real.pi / 2 =
        (t : ℝ) * θ + (θ / 2 - 3 * Real.pi / 4) := by push_cast; ring
    have harg3 : ((t : ℝ) + 1 / 2) * θ - Real.pi / 4 - (1 : ℝ) * Real.pi / 2 =
        (t : ℝ) * θ + (θ / 2 - 3 * Real.pi / 4) := by ring
    rw [harg1, Real.cos_add_pi, harg2, harg3]
    simp only [sub_re, ofReal_re]
    ring
  refine not_tendsto_cos_nat_mul_add_zero θ (θ / 2 - 3 * Real.pi / 4) ?_ hcos_lim
  intro hsin hcos0
  have h2a : Real.cos (2 * (θ / 2 - 3 * Real.pi / 4)) = -1 := by
    rw [Real.cos_two_mul, hcos0]; norm_num
  have h2b : Real.cos (2 * (θ / 2 - 3 * Real.pi / 4)) = 0 := by
    rw [show 2 * (θ / 2 - 3 * Real.pi / 4) = (θ - Real.pi) - Real.pi / 2 by ring,
      Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.sin_sub, Real.cos_pi, Real.sin_pi, hsin]
    ring
  linarith

/-- **Counterexample to literal `+ n\pi / 2` phase in Theorem 1.2 (`\eqref{asymp2}`,
`main.tex`, lines 267–270)**: for `c = 1` and odd order `n = 1`, `backDiscreteJ 1 1 t` does not
satisfy the asymptotic formula with `+ n\pi / 2` in place of `- n\pi / 2`. -/
theorem tendsto_backDiscreteJ_atTop_time_phase_counterexample :
    let θ := Real.arccos ((1 + (1 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)))
    ¬ Tendsto (fun t : ℕ ↦
      backDiscreteJ 1 (1 : ℝ) t /
        (((sign (1 : ℝ) : ℂ) ^ 1) *
          (Real.sqrt 2 / Real.sqrt (Real.pi * t * |(1 : ℝ)|) : ℝ) *
          ((1 + (1 : ℝ) ^ 2) ^ (-(t : ℝ) / 2 + 1 / 4) : ℝ)) -
        (Real.cos (((t : ℝ) - 1 / 2) * θ - Real.pi / 4 + (1 : ℝ) * Real.pi / 2) : ℂ))
      atTop (𝓝 0) := by
  intro θ hbad
  have htrue := tendsto_backDiscreteJ_atTop_time (one_ne_zero : (1 : ℝ) ≠ 0) 1
  have hdiff_re := (Complex.continuous_re.tendsto ((0 : ℂ) - 0)).comp (htrue.sub hbad)
  rw [sub_self, Complex.zero_re] at hdiff_re
  have hcos_lim : Tendsto
      (fun t : ℕ ↦ Real.cos ((t : ℝ) * θ + (-θ / 2 - 3 * Real.pi / 4))) atTop (𝓝 0) := by
    have h1 := hdiff_re.const_mul (-1 / 2 : ℝ)
    rw [mul_zero] at h1
    refine h1.congr fun t ↦ ?_
    dsimp only [Function.comp]
    have harg1 : ((t : ℝ) - 1 / 2) * θ - Real.pi / 4 + (1 : ℝ) * Real.pi / 2 =
        (((t : ℝ) - 1 / 2) * θ - Real.pi / 4 - (1 : ℝ) * Real.pi / 2) + Real.pi := by ring
    have harg2 : ((t : ℝ) - 1 / 2) * θ - Real.pi / 4 - ((1 : ℕ) : ℝ) * Real.pi / 2 =
        (t : ℝ) * θ + (-θ / 2 - 3 * Real.pi / 4) := by push_cast; ring
    have harg3 : ((t : ℝ) - 1 / 2) * θ - Real.pi / 4 - (1 : ℝ) * Real.pi / 2 =
        (t : ℝ) * θ + (-θ / 2 - 3 * Real.pi / 4) := by ring
    rw [harg1, Real.cos_add_pi, harg2, harg3]
    simp only [sub_re, ofReal_re]
    ring
  refine not_tendsto_cos_nat_mul_add_zero θ (-θ / 2 - 3 * Real.pi / 4) ?_ hcos_lim
  intro hsin hcos0
  have h2a : Real.cos (2 * (-θ / 2 - 3 * Real.pi / 4)) = -1 := by
    rw [Real.cos_two_mul, hcos0]; norm_num
  have h2b : Real.cos (2 * (-θ / 2 - 3 * Real.pi / 4)) = 0 := by
    rw [show 2 * (-θ / 2 - 3 * Real.pi / 4) = (-θ - Real.pi) - Real.pi / 2 by ring,
      Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.sin_sub, Real.cos_pi, Real.sin_pi, Real.sin_neg, hsin]
    ring
  linarith

/-- **Counterexample to literal Corollary 5.4 (`main.tex`, lines 1283–1286)**: at `c = 1` and
`n = 0`, for every angle `ϑ : ℝ` (including both `arccos ((1 + c^2 / 4)^{-1/2})` and
`arccos ((1 + 4c^2)^{-1/2})`), `(discreteJ 0 2 t).re` refutes the literal normalization
`(2 / √(π t c)) (1 + c^2 / 4)^{t/2 + 1/4}`. -/
theorem tendsto_fwdWaveFundSol_literal_counterexample (ϑ : ℝ) :
    ¬ Tendsto (fun t : ℕ ↦
      (discreteJ 0 (2 * (1 : ℂ)) t).re /
        ((2 / Real.sqrt (Real.pi * t * 1)) *
          ((1 + (1 : ℝ) ^ 2 / 4) ^ ((t : ℝ) / 2 + 1 / 4))) -
        Real.cos (((t : ℝ) + 1 / 2) * ϑ - Real.pi / 4 - (0 : ℝ) * Real.pi))
      atTop (𝓝 0) := by
  intro hbad
  let A : ℕ → ℝ := fun t ↦
    (1 / Real.sqrt (Real.pi * t * 1)) * ((1 + 4 * (1 : ℝ) ^ 2) ^ ((t : ℝ) / 2 + 1 / 4))
  let B : ℕ → ℝ := fun t ↦
    (2 / Real.sqrt (Real.pi * t * 1)) * ((1 + (1 : ℝ) ^ 2 / 4) ^ ((t : ℝ) / 2 + 1 / 4))
  have hBA : Tendsto (fun t : ℕ ↦ B t / A t) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * (1 / 4 : ℝ) ^ (1 / 4 : ℝ))
    rw [mul_zero] at hpow
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    dsimp [A, B]
    have hsqrt_ne : Real.sqrt (Real.pi * t * 1) ≠ 0 := by
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      exact (Real.sqrt_pos.mpr (by positivity)).ne'
    have hexp : (1 / 4 : ℝ) ^ ((t : ℝ) / 2 + 1 / 4) =
        (1 / 4 : ℝ) ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ t := by
      rw [Real.rpow_add (by norm_num), mul_comm ((1 / 4 : ℝ) ^ ((t : ℝ) / 2))]
      congr 1
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        show (2 : ℝ) * ((t : ℝ) / 2) = (t : ℝ) by ring, Real.rpow_natCast]
    rw [show (1 : ℝ) + (1 : ℝ) ^ 2 / 4 = 5 / 4 by norm_num,
      show (1 : ℝ) + 4 * (1 : ℝ) ^ 2 = 5 by norm_num,
      ← div_mul_div_comm, div_div_div_cancel_right₀ hsqrt_ne,
      ← Real.div_rpow (by norm_num) (by norm_num),
      show (5 / 4 : ℝ) / 5 = 1 / 4 by norm_num, hexp]
    ring
  have hcosBA : Tendsto (fun t : ℕ ↦
      Real.cos (((t : ℝ) + 1 / 2) * ϑ - Real.pi / 4 - (0 : ℝ) * Real.pi) * (B t / A t))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    have hBA_abs : Tendsto (fun t : ℕ ↦ |B t / A t|) atTop (𝓝 0) := by simpa using hBA.abs
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun t ↦ ?_) hBA_abs
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  have hXA : Tendsto (fun t : ℕ ↦ (discreteJ 0 (2 * (1 : ℂ)) t).re / A t) atTop (𝓝 0) := by
    have hcomb := (hbad.mul hBA).add hcosBA
    have hz : (0 : ℝ) * 0 + 0 = 0 := by ring
    rw [hz] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hB_ne : B t ≠ 0 := by
      dsimp [B]
      exact mul_ne_zero (div_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
        (Real.rpow_pos_of_pos (by norm_num) _).ne'
    change ((discreteJ 0 (2 * (1 : ℂ)) t).re / B t -
        Real.cos (((t : ℝ) + 1 / 2) * ϑ - Real.pi / 4 - (0 : ℝ) * Real.pi)) * (B t / A t) +
      Real.cos (((t : ℝ) + 1 / 2) * ϑ - Real.pi / 4 - (0 : ℝ) * Real.pi) * (B t / A t) =
      (discreteJ 0 (2 * (1 : ℂ)) t).re / A t
    field_simp [hB_ne]
    ring
  have htrue := tendsto_fwdWaveFundSol_atTop_time (one_pos : (0 : ℝ) < 1) 0
  set θ := Real.arccos ((1 + 4 * (1 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)))
  have hcos_lim : Tendsto (fun t : ℕ ↦ Real.cos ((t : ℝ) * θ + (θ / 2 - Real.pi / 4)))
      atTop (𝓝 0) := by
    have hsub := hXA.sub htrue
    rw [sub_zero] at hsub
    refine hsub.congr fun t ↦ ?_
    simp only [Int.natAbs_zero, mul_zero, Nat.cast_zero, zero_mul, sub_zero, Complex.ofReal_one]
    change (discreteJ 0 (2 * (1 : ℂ)) t).re / A t -
      ((discreteJ 0 (2 * (1 : ℂ)) t).re / A t - Real.cos (((t : ℝ) + 1 / 2) * θ - Real.pi / 4)) =
      Real.cos ((t : ℝ) * θ + (θ / 2 - Real.pi / 4))
    have harg : ((t : ℝ) + 1 / 2) * θ - Real.pi / 4 = (t : ℝ) * θ + (θ / 2 - Real.pi / 4) := by
      ring
    rw [harg]
    ring
  refine not_tendsto_cos_nat_mul_add_zero θ (θ / 2 - Real.pi / 4) ?_ hcos_lim
  intro hsin hcos0
  have h2a : Real.cos (2 * (θ / 2 - Real.pi / 4)) = -1 := by
    rw [Real.cos_two_mul, hcos0]; norm_num
  have h2b : Real.cos (2 * (θ / 2 - Real.pi / 4)) = 0 := by
    rw [show 2 * (θ / 2 - Real.pi / 4) = θ - Real.pi / 2 by ring,
      Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two, hsin]
    ring
  linarith

/-- **Counterexample to literal Corollary 5.5 (`main.tex`, lines 1301–1305)**: at `c = 1` and
`n = 0`, for every angle `ϑ : ℝ`, `waveFundSol1 1 0 t` refutes the literal normalization
`(2 / √(π t c)) (1 + c^2 / 4)^{-t/2 + 1/4}`. -/
theorem tendsto_backWaveFundSol_literal_counterexample (ϑ : ℝ) :
    ¬ Tendsto (fun t : ℕ ↦
      waveFundSol1 1 0 t /
        ((2 / Real.sqrt (Real.pi * t * 1)) *
          ((1 + (1 : ℝ) ^ 2 / 4) ^ (-(t : ℝ) / 2 + 1 / 4))) -
        Real.cos (((t : ℝ) - 1 / 2) * ϑ - Real.pi / 4 - (0 : ℝ) * Real.pi))
      atTop (𝓝 0) := by
  intro hbad
  let A' : ℕ → ℝ := fun t ↦
    (1 / Real.sqrt (Real.pi * t * 1)) * ((1 + 4 * (1 : ℝ) ^ 2) ^ (-(t : ℝ) / 2 + 1 / 4))
  let B' : ℕ → ℝ := fun t ↦
    (2 / Real.sqrt (Real.pi * t * 1)) * ((1 + (1 : ℝ) ^ 2 / 4) ^ (-(t : ℝ) / 2 + 1 / 4))
  have hAB : Tendsto (fun t : ℕ ↦ A' t / B' t) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((1 / 2 : ℝ) * (4 : ℝ) ^ (1 / 4 : ℝ))
    rw [mul_zero] at hpow
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    dsimp [A', B']
    have hsqrt_ne : Real.sqrt (Real.pi * t * 1) ≠ 0 := by
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      exact (Real.sqrt_pos.mpr (by positivity)).ne'
    have hexp : (4 : ℝ) ^ (-(t : ℝ) / 2 + 1 / 4) =
        (4 : ℝ) ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ t := by
      rw [Real.rpow_add (by norm_num), mul_comm ((4 : ℝ) ^ (-(t : ℝ) / 2))]
      congr 1
      rw [show (4 : ℝ) = (1 / 2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        show (-2 : ℝ) * (-(t : ℝ) / 2) = (t : ℝ) by ring, Real.rpow_natCast]
    rw [show (1 : ℝ) + 4 * (1 : ℝ) ^ 2 = 5 by norm_num,
      show (1 : ℝ) + (1 : ℝ) ^ 2 / 4 = 5 / 4 by norm_num,
      ← div_mul_div_comm, div_div_div_cancel_right₀ hsqrt_ne,
      ← Real.div_rpow (by norm_num) (by norm_num),
      show (5 : ℝ) / (5 / 4) = 4 by norm_num, hexp]
    ring
  set θ := Real.arccos ((1 + 4 * (1 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)))
  have hcosAB : Tendsto (fun t : ℕ ↦
      Real.cos (((t : ℝ) - 1 / 2) * θ - Real.pi / 4 - ((0 : ℤ).natAbs : ℝ) * Real.pi) *
        (A' t / B' t))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    have hAB_abs : Tendsto (fun t : ℕ ↦ |A' t / B' t|) atTop (𝓝 0) := by simpa using hAB.abs
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun t ↦ ?_) hAB_abs
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  have htrue := tendsto_backWaveFundSol_atTop_time (one_pos : (0 : ℝ) < 1) 0
  have hYB : Tendsto (fun t : ℕ ↦ waveFundSol1 1 0 t / B' t) atTop (𝓝 0) := by
    have hcomb := (htrue.mul hAB).add hcosAB
    have hz : (0 : ℝ) * 0 + 0 = 0 := by ring
    rw [hz] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hA_ne : A' t ≠ 0 := by
      dsimp [A']
      exact mul_ne_zero (div_ne_zero one_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
        (Real.rpow_pos_of_pos (by norm_num) _).ne'
    change (waveFundSol1 1 0 t / A' t -
        Real.cos (((t : ℝ) - 1 / 2) * θ - Real.pi / 4 - ((0 : ℤ).natAbs : ℝ) * Real.pi)) *
        (A' t / B' t) +
      Real.cos (((t : ℝ) - 1 / 2) * θ - Real.pi / 4 - ((0 : ℤ).natAbs : ℝ) * Real.pi) *
        (A' t / B' t) = waveFundSol1 1 0 t / B' t
    field_simp [hA_ne]
    ring
  have hcos_lim : Tendsto (fun t : ℕ ↦ Real.cos ((t : ℝ) * ϑ + (-ϑ / 2 - Real.pi / 4)))
      atTop (𝓝 0) := by
    have hsub := hYB.sub hbad
    rw [sub_zero] at hsub
    refine hsub.congr fun t ↦ ?_
    change waveFundSol1 1 0 t / B' t -
      (waveFundSol1 1 0 t / B' t -
        Real.cos (((t : ℝ) - 1 / 2) * ϑ - Real.pi / 4 - (0 : ℝ) * Real.pi)) =
      Real.cos ((t : ℝ) * ϑ + (-ϑ / 2 - Real.pi / 4))
    have harg : ((t : ℝ) - 1 / 2) * ϑ - Real.pi / 4 - (0 : ℝ) * Real.pi =
        (t : ℝ) * ϑ + (-ϑ / 2 - Real.pi / 4) := by ring
    rw [harg]
    ring
  refine not_tendsto_cos_nat_mul_add_zero ϑ (-ϑ / 2 - Real.pi / 4) ?_ hcos_lim
  intro hsin hcos0
  have h2a : Real.cos (2 * (-ϑ / 2 - Real.pi / 4)) = -1 := by
    rw [Real.cos_two_mul, hcos0]; norm_num
  have h2b : Real.cos (2 * (-ϑ / 2 - Real.pi / 4)) = 0 := by
    rw [show 2 * (-ϑ / 2 - Real.pi / 4) = -ϑ - Real.pi / 2 by ring,
      Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_neg, hsin]
    ring
  linarith

end WaveAsymptoticsAndErrata

end Papers.arxiv_2306_14656
