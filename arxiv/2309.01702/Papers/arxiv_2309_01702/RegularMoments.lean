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

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Papers.arxiv_2309_01702.MomentFunctions

import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import PaperLib.Analysis.SpecialFunctions.ShiftedGammaRatio
import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Regular Moment Functions and the Classical Mittag-Leffler / Gamma Family

This module formalizes Section 2.1 (Examples 2.5, 2.8 and Definition 2.7) of Remy–Suwińska
(`arXiv:2309.01702`): the classical kernel pair `(e_s, E_s, Γ(1 + s λ))` of arbitrary order
`s > 0`, regular moment functions (`defi:moment_regular`), telescoping ratio estimates, Stirling's
two-sided inequality on `[1, ∞)`, and regularity of `Γ(1 + s λ)`.

## Main declarations

* `classicalKernel_e`, `classicalKernel_E`, `gammaMomentFunction`, `kernelPairLtTwo_classical`,
  `isMomentFunction_gamma`, `momentSeq_gammaMomentFunction`: the classical kernel pair and
  Gamma moment function `m(z) = Γ(1 + s z)` (`Example 2.5`).
* `IsRegularMomentFunction`, `IsRegularMomentFunction.exists_upper_ratio`,
  `IsRegularMomentFunction.exists_lower_ratio`, `momentSeq_add_div_le`, `momentSeq_div_add_le`:
  regular moment functions and telescoping ratio estimates.
* `stirling_bounds_of_one_le`, `isRegularMomentFunction_gamma`: Stirling's bounds and proof that
  `gammaMomentFunction s` is regular for every `s > 0` (`Example 2.8`).

## Source correspondence

In `nonlinear_moment_PDE_V11.tex`:
* Section 2.1, Example 2.5 (lines 211–218): `classicalKernel_e`, `classicalKernel_E`,
  `gammaMomentFunction`, `kernelPairLtTwo_classical`, `isMomentFunction_gamma`.
* Section 2.1, Definition 2.7 (lines 229–235):
  `IsRegularMomentFunction`, `momentSeq_add_div_le`, `momentSeq_div_add_le`.
* Section 2.1, Example 2.8 (lines 236–252): `stirling_bounds_of_one_le`,
  `isRegularMomentFunction_gamma`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2309_01702

section ClassicalAndRegular

/-- The classical kernel function `e(z) = (1 / s) * z ^ (1 / s) * exp (-z ^ (1 / s))` of order
`s > 0` (`Example 2.5`). -/
noncomputable def classicalKernel_e (s : ℝ) (z : ℂ) : ℂ :=
  ((1 / s : ℝ) : ℂ) * z ^ ((1 / s : ℝ) : ℂ) * Complex.exp (-z ^ ((1 / s : ℝ) : ℂ))

/-- Definitional unfolding of `classicalKernel_e`. -/
theorem classicalKernel_e_def (s : ℝ) (z : ℂ) :
    classicalKernel_e s z =
      ((1 / s : ℝ) : ℂ) * z ^ ((1 / s : ℝ) : ℂ) * Complex.exp (-z ^ ((1 / s : ℝ) : ℂ)) := by
  rw [classicalKernel_e]

/-- The classical entire kernel function `E(z) = E_s(z)` (one-parameter Mittag-Leffler function of
index `s`, `Example 2.5`). -/
noncomputable def classicalKernel_E (s : ℝ) (z : ℂ) : ℂ :=
  Complex.mittagLefflerOne s z

/-- Definitional unfolding of `classicalKernel_E`. -/
theorem classicalKernel_E_def (s : ℝ) (z : ℂ) :
    classicalKernel_E s z = Complex.mittagLefflerOne s z := by
  rw [classicalKernel_E]

/-- The classical moment function `m(z) = Γ(1 + s z)` of order `s > 0` (`Example 2.5`). -/
noncomputable def gammaMomentFunction (s : ℝ) (z : ℂ) : ℂ :=
  Complex.Gamma (1 + (s : ℂ) * z)

/-- Definitional unfolding of `gammaMomentFunction`. -/
theorem gammaMomentFunction_def (s : ℝ) (z : ℂ) :
    gammaMomentFunction s z = Complex.Gamma (1 + (s : ℂ) * z) := by
  rw [gammaMomentFunction]

private lemma gammaMomentFunction_eq_mellin {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : 0 ≤ z.re) :
    gammaMomentFunction s z =
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) * classicalKernel_e s t := by
  have hw_re : 0 < (1 + (s : ℂ) * z).re := by
    have hre : (1 + (s : ℂ) * z).re = 1 + s * z.re := by simp
    rw [hre]
    linarith [mul_nonneg hs.le hz]
  rw [gammaMomentFunction_def, Complex.Gamma_eq_integral hw_re, Complex.GammaIntegral]
  rw [← integral_comp_rpow_Ioi_of_pos
    (g := fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * classicalKernel_e s t) hs]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := mem_Ioi.mp hu
  have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
  have hus_inv : ((u ^ s : ℝ) : ℂ) ^ ((1 / s : ℝ) : ℂ) = (u : ℂ) := by
    rw [← Complex.ofReal_cpow (Real.rpow_nonneg hu0.le s) (1 / s),
      ← Real.rpow_mul hu0.le, mul_one_div_cancel hs.ne', Real.rpow_one]
  have hus_z1 : ((u ^ s : ℝ) : ℂ) ^ (z - 1) = (u : ℂ) ^ ((s : ℂ) * (z - 1)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hu0 s).ne'),
      Complex.cpow_def_of_ne_zero hu_ne, ← Complex.ofReal_log (Real.rpow_nonneg hu0.le s),
      ← Complex.ofReal_log hu0.le, Real.log_rpow hu0 s, Complex.ofReal_mul]
    congr 1
    ring
  have hsmul : (s * u ^ (s - 1)) • (((u ^ s : ℝ) : ℂ) ^ (z - 1) *
      classicalKernel_e s ((u ^ s : ℝ) : ℂ)) =
      (u : ℂ) ^ ((1 + (s : ℂ) * z) - 1) * Complex.exp (-(u : ℂ)) := by
    rw [Complex.real_smul, classicalKernel_e_def, hus_inv, hus_z1]
    have hpow_s1 : ((s * u ^ (s - 1) : ℝ) : ℂ) = (s : ℂ) * (u : ℂ) ^ ((s : ℂ) - 1) := by
      rw [Complex.ofReal_mul, Complex.ofReal_cpow hu0.le (s - 1)]
      push_cast
      rfl
    have hu1 : (u : ℂ) = (u : ℂ) ^ (1 : ℂ) := (Complex.cpow_one _).symm
    rw [hpow_s1]
    calc (s : ℂ) * (u : ℂ) ^ ((s : ℂ) - 1) *
          ((u : ℂ) ^ ((s : ℂ) * (z - 1)) *
            (((1 / s : ℝ) : ℂ) * (u : ℂ) * Complex.exp (-(u : ℂ))))
        = ((s : ℂ) * ((1 / s : ℝ) : ℂ)) *
            ((u : ℂ) ^ ((s : ℂ) - 1) * (u : ℂ) ^ ((s : ℂ) * (z - 1)) * (u : ℂ) ^ (1 : ℂ)) *
            Complex.exp (-(u : ℂ)) := by
          conv_lhs => enter [2, 2, 1, 2]; rw [hu1]
          ring
      _ = 1 * ((u : ℂ) ^ (((s : ℂ) - 1) + (s : ℂ) * (z - 1) + 1)) * Complex.exp (-(u : ℂ)) := by
          have hs_cancel : (s : ℂ) * ((1 / s : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, mul_one_div_cancel hs.ne', Complex.ofReal_one]
          rw [hs_cancel, ← Complex.cpow_add _ _ hu_ne, ← Complex.cpow_add _ _ hu_ne]
      _ = (u : ℂ) ^ ((1 + (s : ℂ) * z) - 1) * Complex.exp (-(u : ℂ)) := by
          rw [one_mul]
          congr 2
          ring
  rw [hsmul, ← Complex.ofReal_neg, Complex.ofReal_exp, mul_comm]

private lemma rpow_le_exp_two_mul_of_pos {w : ℝ} (hw : 1 ≤ w) (n : ℕ) :
    w ^ n / (n.factorial : ℝ) ≤ Real.exp w :=
  Real.pow_div_factorial_le_exp w (zero_le_one.trans hw) n

private lemma exp_neg_three_mul_factorial_le_Gamma {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-3) * (⌊t⌋₊.factorial : ℝ) ≤ Real.Gamma (1 + t) := by
  set n : ℕ := ⌊t⌋₊
  rcases eq_or_ne n 0 with hn | hn
  · rw [hn, Nat.factorial_zero, Nat.cast_one, mul_one]
    have h1t : 1 ≤ 1 + t := by linarith
    have hst := Real.stirling_le_Gamma_of_one_le h1t
    have hpi : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [Real.pi_gt_three]
    have hpow : 1 ≤ (1 + t) ^ ((1 + t) - 1 / 2) :=
      Real.one_le_rpow h1t (by linarith)
    have hexp : Real.exp (-3) ≤ Real.exp (-(1 + t)) := by
      refine Real.exp_le_exp.mpr ?_
      have hn_lt : t < 1 := by
        have := Nat.lt_floor_add_one t
        change t < (n : ℝ) + 1 at this
        rw [hn, Nat.cast_zero, zero_add] at this
        exact this
      linarith
    calc Real.exp (-3)
        = 1 * 1 * Real.exp (-3) := by ring
      _ ≤ Real.sqrt (2 * Real.pi) * (1 + t) ^ ((1 + t) - 1 / 2) * Real.exp (-(1 + t)) :=
          mul_le_mul (mul_le_mul hpi hpow zero_le_one (by positivity))
            hexp (Real.exp_pos _).le (by positivity)
      _ ≤ Real.Gamma (1 + t) := hst
  · have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hnt : (n : ℝ) ≤ t := Nat.floor_le ht
    have htn : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
    have hst_t := Real.stirling_le_Gamma_of_one_le (by linarith : 1 ≤ 1 + t)
    have hst_n := Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp (t := (n : ℝ)) (by linarith)
    have hrec : (n.factorial : ℝ) = (n : ℝ) * Real.Gamma n := by
      have h1 : Real.Gamma ((n : ℝ) + 1) = (n : ℝ) * Real.Gamma n :=
        Real.Gamma_add_one (by positivity)
      rw [← h1, Real.Gamma_nat_eq_factorial]
    have hbase : (n : ℝ) ^ ((n : ℝ) + 1 / 2) ≤ (1 + t) ^ ((1 + t) - 1 / 2) := by
      have hexp_le : (n : ℝ) + 1 / 2 ≤ (1 + t) - 1 / 2 := by linarith
      calc (n : ℝ) ^ ((n : ℝ) + 1 / 2)
          ≤ (1 + t) ^ ((n : ℝ) + 1 / 2) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        _ ≤ (1 + t) ^ ((1 + t) - 1 / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
    have hexp_diff : Real.exp (-3) * (Real.exp (-n) * Real.exp (1 / (12 * n))) ≤
        Real.exp (-(1 + t)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h12 : 1 / (12 * (n : ℝ)) ≤ 1 / 12 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      linarith
    have hfac_le : (n.factorial : ℝ) ≤
        Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) *
          (Real.exp (-n) * Real.exp (1 / (12 * n))) := by
      rw [hrec]
      have hmul := mul_le_mul_of_nonneg_left hst_n.le (by positivity : (0 : ℝ) ≤ n)
      have hx_eq : (n : ℝ) * (n : ℝ) ^ ((n : ℝ) - 1 / 2) = (n : ℝ) ^ ((n : ℝ) + 1 / 2) := by
        conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add (by linarith)]
        congr 1
        ring
      calc (n : ℝ) * Real.Gamma n
          ≤ (n : ℝ) * (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) - 1 / 2) *
              Real.exp (-n) * Real.exp (1 / (12 * n))) := hmul
        _ = Real.sqrt (2 * Real.pi) * ((n : ℝ) * (n : ℝ) ^ ((n : ℝ) - 1 / 2)) *
              (Real.exp (-n) * Real.exp (1 / (12 * n))) := by ring
        _ = Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) *
              (Real.exp (-n) * Real.exp (1 / (12 * n))) := by rw [hx_eq]
    calc Real.exp (-3) * (n.factorial : ℝ)
        ≤ Real.exp (-3) * (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) *
            (Real.exp (-n) * Real.exp (1 / (12 * n)))) :=
          mul_le_mul_of_nonneg_left hfac_le (Real.exp_pos _).le
      _ = Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) *
            (Real.exp (-3) * (Real.exp (-n) * Real.exp (1 / (12 * n)))) := by ring
      _ ≤ Real.sqrt (2 * Real.pi) * (1 + t) ^ ((1 + t) - 1 / 2) * Real.exp (-(1 + t)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbase (by positivity))
            hexp_diff (by positivity) (by positivity)
      _ ≤ Real.Gamma (1 + t) := hst_t

private lemma norm_mittagLefflerOne_le_exp_rpow {s : ℝ} (hs : 0 < s) (z : ℂ) :
    ‖Complex.mittagLefflerOne s z‖ ≤
      (2 * Real.exp 5) * Real.exp ((‖z‖ / (2 : ℝ) ^ (-(1 + s))) ^ (1 / s)) := by
  let B : ℝ := (2 : ℝ) ^ (-(1 + s))
  let w : ℝ := 1 + (2 * ‖z‖) ^ (1 / s)
  have hw1 : 1 ≤ w := by
    have : 0 ≤ (2 * ‖z‖) ^ (1 / s) := Real.rpow_nonneg (by positivity) _
    linarith
  have hw_eq : (‖z‖ / B) ^ (1 / s) = 2 * (2 * ‖z‖) ^ (1 / s) := by
    have hdiv : ‖z‖ / B = 2 ^ s * (2 * ‖z‖) := by
      dsimp only [B]
      rw [div_eq_mul_inv, ← Real.rpow_neg zero_le_two, neg_neg,
        show (1 + s : ℝ) = s + 1 by ring, Real.rpow_add two_pos, Real.rpow_one]
      ring
    rw [hdiv, Real.mul_rpow (Real.rpow_nonneg zero_le_two s) (by positivity),
      ← Real.rpow_mul zero_le_two, mul_one_div_cancel hs.ne', Real.rpow_one]
  have hterm (j : ℕ) : ‖z ^ j / Complex.Gamma ((s : ℂ) * j + 1)‖ ≤
      (Real.exp 5 * Real.exp ((‖z‖ / B) ^ (1 / s))) * (1 / 2 : ℝ) ^ j := by
    have hG_eq : Complex.Gamma ((s : ℂ) * j + 1) = ((Real.Gamma (1 + s * (j : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.Gamma_ofReal]
      congr 1
      push_cast
      ring
    have hG_pos : 0 < Real.Gamma (1 + s * (j : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
    rw [norm_div, norm_pow, hG_eq, Complex.norm_real, Real.norm_of_nonneg hG_pos.le]
    let n : ℕ := ⌊s * (j : ℝ)⌋₊
    have hsj_lt : s * (j : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow_z : (2 * ‖z‖) ^ j ≤ w ^ (n + 1) := by
      rcases eq_or_ne ‖z‖ 0 with hz0 | hz0
      · rcases eq_or_ne j 0 with rfl | hj
        · simpa using one_le_pow₀ hw1
        · rw [hz0, mul_zero, zero_pow hj]
          exact pow_nonneg (zero_le_one.trans hw1) _
      · have hz_pos : 0 < 2 * ‖z‖ := by positivity
        have h1 : 2 * ‖z‖ ≤ w ^ s := by
          have hbase : (2 * ‖z‖) ^ (1 / s) ≤ w := by linarith
          calc 2 * ‖z‖ = ((2 * ‖z‖) ^ (1 / s)) ^ s := by
                rw [← Real.rpow_mul hz_pos.le, one_div_mul_cancel hs.ne', Real.rpow_one]
            _ ≤ w ^ s := Real.rpow_le_rpow (Real.rpow_nonneg hz_pos.le _) hbase hs.le
        calc (2 * ‖z‖) ^ j ≤ (w ^ s) ^ j := pow_le_pow_left₀ hz_pos.le h1 j
          _ = w ^ (s * (j : ℝ)) := by
              rw [← Real.rpow_natCast (w ^ s) j, ← Real.rpow_mul (zero_le_one.trans hw1)]
          _ ≤ w ^ ((n : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le hw1 hsj_lt.le
          _ = w ^ (n + 1) := by
              rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
    have hfac : w ^ (n + 1) / (n.factorial : ℝ) ≤ Real.exp 2 * Real.exp ((‖z‖ / B) ^ (1 / s)) := by
      rw [pow_succ, mul_div_right_comm]
      have hw_exp : w ≤ Real.exp w :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp w)
      calc (w ^ n / (n.factorial : ℝ)) * w
          ≤ Real.exp w * Real.exp w :=
            mul_le_mul (rpow_le_exp_two_mul_of_pos hw1 n) hw_exp (zero_le_one.trans hw1)
              (Real.exp_pos _).le
        _ = Real.exp (2 * w) := by rw [← Real.exp_add]; congr 1; ring
        _ = Real.exp 2 * Real.exp ((‖z‖ / B) ^ (1 / s)) := by
            dsimp only [w]
            rw [hw_eq, ← Real.exp_add]
            congr 1
            ring
    have hG_lo := exp_neg_three_mul_factorial_le_Gamma (mul_nonneg hs.le (Nat.cast_nonneg j))
    have hfac_pos : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    calc ‖z‖ ^ j / Real.Gamma (1 + s * (j : ℝ))
        ≤ ‖z‖ ^ j / (Real.exp (-3) * (n.factorial : ℝ)) :=
          div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) j) (by positivity) hG_lo
      _ = Real.exp 3 * (((2 * ‖z‖) ^ j / (n.factorial : ℝ)) * (1 / 2 : ℝ) ^ j) := by
          conv_lhs =>
            rw [show ‖z‖ ^ j = (2 * ‖z‖) ^ j * (1 / 2 : ℝ) ^ j by rw [← mul_pow]; ring]
          rw [Real.exp_neg]
          field_simp [hfac_pos.ne']
      _ ≤ Real.exp 3 * ((Real.exp 2 * Real.exp ((‖z‖ / B) ^ (1 / s))) * (1 / 2 : ℝ) ^ j) := by
          gcongr
          exact (div_le_div_of_nonneg_right hpow_z hfac_pos.le).trans hfac
      _ = (Real.exp 5 * Real.exp ((‖z‖ / B) ^ (1 / s))) * (1 / 2 : ℝ) ^ j := by
          have hexp5 : Real.exp 3 * Real.exp 2 = Real.exp 5 := by
            rw [← Real.exp_add]; norm_num
          calc Real.exp 3 * ((Real.exp 2 * Real.exp ((‖z‖ / B) ^ (1 / s))) * (1 / 2 : ℝ) ^ j)
              = (Real.exp 3 * Real.exp 2) * Real.exp ((‖z‖ / B) ^ (1 / s)) * (1 / 2 : ℝ) ^ j := by
                ring
            _ = (Real.exp 5 * Real.exp ((‖z‖ / B) ^ (1 / s))) * (1 / 2 : ℝ) ^ j := by
                rw [hexp5]
  have hs_re : 0 < ((s : ℂ)).re := by simpa using hs
  have hsum := Complex.hasSum_mittagLeffler hs_re 1 z
  have hsum_norm := (Complex.summable_norm_mittagLeffler_term hs_re 1 z)
  have hgeom : HasSum (fun j : ℕ ↦ (Real.exp 5 * Real.exp ((‖z‖ / B) ^ (1 / s))) * (1 / 2 : ℝ) ^ j)
      ((Real.exp 5 * Real.exp ((‖z‖ / B) ^ (1 / s))) * 2) :=
    hasSum_geometric_two.mul_left _
  rw [Complex.mittagLefflerOne_def, ← hsum.tsum_eq]
  calc ‖∑' j : ℕ, z ^ j / Complex.Gamma ((s : ℂ) * j + 1)‖
      ≤ ∑' j : ℕ, ‖z ^ j / Complex.Gamma ((s : ℂ) * j + 1)‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ (Real.exp 5 * Real.exp ((‖z‖ / B) ^ (1 / s))) * 2 := by
        rw [← hgeom.tsum_eq]
        exact hsum_norm.tsum_le_tsum hterm hgeom.summable
    _ = (2 * Real.exp 5) * Real.exp ((‖z‖ / B) ^ (1 / s)) := by ring

/-- **Example 2.5 (order `s < 2`)**: The classical kernel pair
`(classicalKernel_e s, classicalKernel_E s, gammaMomentFunction s)` satisfies `KernelPairLtTwo s`
for every `0 < s < 2`. -/
theorem kernelPairLtTwo_classical {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    KernelPairLtTwo s (classicalKernel_e s) (classicalKernel_E s) (gammaMomentFunction s) where
  s_pos := hs0
  s_lt_two := hs2
  e_holomorphic := by
    intro x hx
    have hx' : x ∈ Complex.openSector (Real.pi * s / 2) := by
      rwa [← openSectorDir_zero_eq_openSector (by nlinarith [Real.pi_pos])]
    have hslit : x ∈ Complex.slitPlane :=
      Complex.openSector_subset_slitPlane (by nlinarith [Real.pi_pos]) hx'
    have hpow : DifferentiableAt ℂ (fun z : ℂ ↦ z ^ ((1 / s : ℝ) : ℂ)) x :=
      differentiableAt_id.cpow_const hslit
    exact (((differentiableAt_const _).mul hpow).mul hpow.neg.cexp).differentiableWithinAt
  e_pos_real := by
    intro t ht
    have hpow : (t : ℂ) ^ ((1 / s : ℝ) : ℂ) = ((t ^ (1 / s) : ℝ) : ℂ) :=
      (Complex.ofReal_cpow ht.le (1 / s)).symm
    have hev : classicalKernel_e s t =
        (((1 / s) * t ^ (1 / s) * Real.exp (-t ^ (1 / s)) : ℝ) : ℂ) := by
      rw [classicalKernel_e_def, hpow, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
      push_cast
      rfl
    rw [hev, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, by positivity⟩
  e_integrable_zero := by
    have h1s : 0 < 1 / s := one_div_pos.mpr hs0
    have hint : IntegrableOn (fun t : ℝ ↦ (1 / s) * t ^ (1 / s - 1)) (Set.Ioo 0 1) := by
      have h0 : IntervalIntegrable (fun t : ℝ ↦ (1 / s) * t ^ (1 / s - 1)) volume 0 1 :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h0
    have hev_re (t : ℝ) (ht0 : 0 < t) :
        (classicalKernel_e s t).re = (1 / s) * t ^ (1 / s) * Real.exp (-t ^ (1 / s)) := by
      have hpow : (t : ℂ) ^ ((1 / s : ℝ) : ℂ) = ((t ^ (1 / s) : ℝ) : ℂ) :=
        (Complex.ofReal_cpow ht0.le (1 / s)).symm
      rw [classicalKernel_e_def, hpow, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t⁻¹ * (classicalKernel_e s t).re)
        (volume.restrict (Set.Ioo 0 1)) := by
      have hcont : ContinuousOn (fun t : ℝ ↦
          t⁻¹ * ((1 / s) * t ^ (1 / s) * Real.exp (-t ^ (1 / s)))) (Set.Ioo 0 1) := by
        refine ContinuousOn.mul (continuousOn_inv₀.mono fun t ht ↦ (mem_Ioo.mp ht).1.ne') ?_
        refine (continuousOn_const.mul fun t ht ↦
          (Real.continuousAt_rpow_const t (1 / s)
            (Or.inl (mem_Ioo.mp ht).1.ne')).continuousWithinAt).mul
          (Continuous.continuousOn ?_)
        exact Real.continuous_exp.comp ((continuous_id.rpow_const fun _ ↦ Or.inr h1s.le).neg)
      have heqOn : EqOn (fun t : ℝ ↦ t⁻¹ * (classicalKernel_e s t).re)
          (fun t : ℝ ↦ t⁻¹ * ((1 / s) * t ^ (1 / s) * Real.exp (-t ^ (1 / s)))) (Set.Ioo 0 1) :=
        fun t ht ↦ by dsimp only; rw [hev_re t (mem_Ioo.mp ht).1]
      exact (hcont.aestronglyMeasurable measurableSet_Ioo).congr
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ (heqOn ht).symm)
    refine hint.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    rw [hev_re t ht0, Real.norm_of_nonneg (by positivity)]
    have hexp_le : Real.exp (-t ^ (1 / s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg ht0.le _))
    have ht_pow : t⁻¹ * t ^ (1 / s) = t ^ (1 / s - 1) := by
      conv_lhs => lhs; rw [← Real.rpow_neg_one]
      rw [← Real.rpow_add ht0]
      congr 1
      ring
    calc t⁻¹ * ((1 / s) * t ^ (1 / s) * Real.exp (-t ^ (1 / s)))
        = ((1 / s) * (t⁻¹ * t ^ (1 / s))) * Real.exp (-t ^ (1 / s)) := by ring
      _ ≤ ((1 / s) * t ^ (1 / s - 1)) * 1 := by
          rw [ht_pow]
          exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (1 / s) * t ^ (1 / s - 1) := mul_one _
  e_exp_flat := by
    intro ε hε
    have h1s : 0 < 1 / s := one_div_pos.mpr hs0
    rcases le_or_gt (Real.pi * s - ε) 0 with hle | hpos
    · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x hx ↦ False.elim ?_⟩
      rcases mem_openSectorDir_iff.mp hx with ⟨_, _, θ, hθ, _⟩
      simp only [sub_zero] at hθ
      linarith [abs_nonneg θ]
    · let ω : ℝ := (Real.pi * s - ε) / 2
      have hω0 : 0 < ω := half_pos hpos
      have hω_lt : ω < Real.pi * s / 2 := by dsimp only [ω]; linarith
      have hcos_pos : 0 < Real.cos ((1 / s) * ω) := by
        refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
        · nlinarith [Real.pi_pos]
        · have h1 : (1 / s) * ω < (1 / s) * (Real.pi * s / 2) :=
            mul_lt_mul_of_pos_left hω_lt h1s
          have h2 : (1 / s) * (Real.pi * s / 2) = Real.pi / 2 := by
            field_simp [hs0.ne']
          linarith
      let c : ℝ := Real.cos ((1 / s) * ω)
      have hc0 : 0 < c := hcos_pos
      let B : ℝ := (2 / c) ^ s
      have hB0 : 0 < B := Real.rpow_pos_of_pos (by positivity) s
      refine ⟨(1 / s) * (2 / c), by positivity, B, hB0, fun x hx ↦ ?_⟩
      have hx' : x ∈ Complex.openSector ω := by
        rwa [← openSectorDir_zero_eq_openSector (by nlinarith [Real.pi_pos])]
      obtain ⟨hx0, hx_arg⟩ := Complex.mem_openSector_iff.mp hx'
      have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hpow_norm : ‖x ^ ((1 / s : ℝ) : ℂ)‖ = ‖x‖ ^ (1 / s) := by
        rw [Complex.cpow_def_of_ne_zero hx0, Complex.norm_exp]
        have hre : (Complex.log x * ((1 / s : ℝ) : ℂ)).re = Real.log ‖x‖ * (1 / s) := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.log_re, mul_zero,
            sub_zero]
        rw [hre, Real.rpow_def_of_pos hx_norm_pos]
      have hpow_re : c * ‖x‖ ^ (1 / s) ≤ (x ^ ((1 / s : ℝ) : ℂ)).re := by
        rw [Complex.cpow_def_of_ne_zero hx0, Complex.exp_re]
        have hre : (Complex.log x * ((1 / s : ℝ) : ℂ)).re = Real.log ‖x‖ * (1 / s) := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.log_re, mul_zero,
            sub_zero]
        have him : (Complex.log x * ((1 / s : ℝ) : ℂ)).im = x.arg * (1 / s) := by
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im, mul_zero,
            zero_add]
        rw [hre, him, ← Real.rpow_def_of_pos hx_norm_pos]
        have hcos_le : c ≤ Real.cos (x.arg * (1 / s)) := by
          dsimp only [c]
          rw [← Real.cos_abs (x.arg * (1 / s))]
          refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
          · have h1 : (1 / s) * ω ≤ Real.pi / 2 := by
              have h2 : (1 / s) * ω < (1 / s) * (Real.pi * s / 2) :=
                mul_lt_mul_of_pos_left hω_lt h1s
              have h3 : (1 / s) * (Real.pi * s / 2) = Real.pi / 2 := by
                field_simp [hs0.ne']
              linarith
            linarith [Real.pi_pos]
          · rw [abs_mul, abs_of_pos h1s, mul_comm]
            exact mul_le_mul_of_nonneg_left hx_arg.le h1s.le
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hcos_le (Real.rpow_nonneg hx_norm_pos.le _)
      have hB_eq : (‖x‖ / B) ^ (1 / s) = (c / 2) * ‖x‖ ^ (1 / s) := by
        rw [Real.div_rpow (norm_nonneg x) hB0.le]
        dsimp only [B]
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hs0.ne', Real.rpow_one]
        field_simp [hc0.ne']
      let u : ℝ := (c / 2) * ‖x‖ ^ (1 / s)
      have hu_exp : u ≤ Real.exp u :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u)
      have hmul_exp : ‖x‖ ^ (1 / s) * Real.exp (-u) ≤ 2 / c := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
        calc ‖x‖ ^ (1 / s) = (2 / c) * u := by
              dsimp only [u]
              field_simp [hc0.ne']
          _ ≤ (2 / c) * Real.exp u := mul_le_mul_of_nonneg_left hu_exp (by positivity)
      rw [classicalKernel_e_def, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg h1s.le, hpow_norm, Complex.norm_exp, Complex.neg_re, hB_eq]
      have hexp_split : Real.exp (-(x ^ ((1 / s : ℝ) : ℂ)).re) ≤
          Real.exp (-u) * Real.exp (-u) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        dsimp only [u]
        linarith
      calc (1 / s) * ‖x‖ ^ (1 / s) * Real.exp (-(x ^ ((1 / s : ℝ) : ℂ)).re)
          ≤ (1 / s) * ‖x‖ ^ (1 / s) * (Real.exp (-u) * Real.exp (-u)) :=
            mul_le_mul_of_nonneg_left hexp_split (by positivity)
        _ = (1 / s) * (‖x‖ ^ (1 / s) * Real.exp (-u)) * Real.exp (-u) := by ring
        _ ≤ (1 / s) * (2 / c) * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul_exp (by positivity))
              (Real.exp_pos _).le
  E_entire := Complex.differentiable_mittagLefflerOne (by simpa using hs0)
  E_exp_growth :=
    ⟨2 * Real.exp 5, by positivity, (2 : ℝ) ^ (-(1 + s)),
      Real.rpow_pos_of_pos two_pos _, norm_mittagLefflerOne_le_exp_rpow hs0⟩
  E_integrable_infty := by
    intro θ hθ
    let δ : ℝ := Real.pi * (2 - s) / 2 - |θ - Real.pi|
    have hδ : 0 < δ := sub_pos.mpr hθ
    have hθ_lo : Real.pi * s / 2 + δ ≤ θ := by
      have h1 := (abs_lt.mp hθ).1
      dsimp only [δ]
      have h2 := (abs_le.mp (le_refl |θ - Real.pi|)).1
      linarith
    have hθ_hi : θ ≤ 2 * Real.pi - (Real.pi * s / 2 + δ) := by
      have h2 := (abs_le.mp (le_refl |θ - Real.pi|)).2
      dsimp only [δ]
      linarith
    let γ₀ : ℝ := Real.pi * s / 2 + δ
    let r_ang : ℝ := (Real.pi * s / 2 + min γ₀ (min Real.pi (Real.pi * s))) / 2
    have hmin_gt : Real.pi * s / 2 < min γ₀ (min Real.pi (Real.pi * s)) := by
      refine lt_min ?_ (lt_min ?_ ?_)
      · dsimp only [γ₀]; linarith
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    have hr1 : Real.pi * s / 2 < r_ang := by dsimp only [r_ang]; linarith
    have hr2 : r_ang < min Real.pi (Real.pi * s) := by
      have hle_min : min γ₀ (min Real.pi (Real.pi * s)) ≤ min Real.pi (Real.pi * s) :=
        min_le_right _ _
      dsimp only [r_ang]
      linarith
    have hr_gamma0 : r_ang ≤ γ₀ := by
      have hle_γ₀ : min γ₀ (min Real.pi (Real.pi * s)) ≤ γ₀ := min_le_left _ _
      dsimp only [r_ang]
      linarith
    obtain ⟨C, hC, hml_bd⟩ := Complex.exists_norm_mittagLeffler_le_div_one_add_norm hs0 1 hr1 hr2
    have hint_dom : IntegrableOn (fun r : ℝ ↦ C * r ^ (-2 : ℝ)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) zero_lt_one).const_mul C
    refine hint_dom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have hcont_E : Continuous (classicalKernel_E s) :=
        (Complex.differentiable_mittagLefflerOne (by simpa using hs0)).continuous
      have hcont_ray : Continuous (fun r : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        Complex.continuous_ofReal.mul continuous_const
      refine ContinuousOn.norm (ContinuousOn.mul ?_ (hcont_E.comp hcont_ray).continuousOn)
      refine ContinuousOn.inv₀ hcont_ray.continuousOn fun r hr ↦ ?_
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith [mem_Ioi.mp hr]))
        (Complex.exp_ne_zero _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_gt1 : 1 < r := mem_Ioi.mp hr
      have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
      set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hz_norm : ‖z‖ = r := by
        dsimp only [z]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hpis0 : 0 < Real.pi * s / 2 := by positivity
      have hγ₀_eq : γ₀ = Real.pi * s / 2 + δ := rfl
      have hz_arg : γ₀ ≤ |z.arg| := by
        dsimp only [z]
        rw [Complex.arg_real_mul _ hr_pos]
        rcases le_or_gt θ Real.pi with hle | hgt
        · have harg : (Complex.exp ((θ : ℂ) * Complex.I)).arg = θ := by
            rw [Complex.exp_mul_I]
            exact Complex.arg_cos_add_sin_mul_I
              ⟨by linarith [Real.pi_pos, hθ_lo, hpis0, hδ], hle⟩
          rw [harg, abs_of_pos (by linarith [hθ_lo, hpis0, hδ])]
          exact hθ_lo
        · have harg : (Complex.exp ((θ : ℂ) * Complex.I)).arg = θ - 2 * Real.pi := by
            have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
                Complex.exp (((θ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
              rw [show (((θ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
                (θ : ℂ) * Complex.I - 2 * Real.pi * Complex.I by push_cast; ring,
                Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
            rw [hexp, Complex.exp_mul_I]
            exact Complex.arg_cos_add_sin_mul_I
              ⟨by linarith [hgt], by linarith [Real.pi_pos, hθ_hi, hpis0, hδ]⟩
          rw [harg, abs_of_neg (by linarith [hθ_hi, hpis0, hδ])]
          linarith [hθ_hi, hγ₀_eq]
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_inv, hz_norm, classicalKernel_E_def]
      have hml : ‖Complex.mittagLefflerOne (s : ℂ) z‖ ≤ C / (1 + r) := by
        have h1 := hml_bd z (hr_gamma0.trans hz_arg)
        rw [hz_norm, ← Complex.mittagLefflerOne_def] at h1
        exact h1
      calc r⁻¹ * ‖Complex.mittagLefflerOne s z‖
          ≤ r⁻¹ * (C / (1 + r)) := mul_le_mul_of_nonneg_left hml (inv_nonneg.mpr hr_pos.le)
        _ ≤ r⁻¹ * (C / r) := by
            gcongr
            linarith
        _ = C * r ^ (-2 : ℝ) := by
            rw [Real.rpow_neg hr_pos.le, Real.rpow_two, sq, mul_inv]
            ring
  m_mellin := fun z hz ↦ gammaMomentFunction_eq_mellin hs0 hz
  m_zero := by
    rw [gammaMomentFunction_def, mul_zero, add_zero, Complex.Gamma_one]
  E_hasSum := by
    intro z
    have hs_re : 0 < ((s : ℂ)).re := by simpa using hs0
    refine (Complex.hasSum_mittagLeffler hs_re 1 z).congr_fun fun j ↦ ?_
    rw [gammaMomentFunction_def]
    congr 2
    ring

/-- **Example 2.5 (all `s > 0`)**: For every `s > 0`, `gammaMomentFunction s` is a moment function
of order `s`. -/
theorem isMomentFunction_gamma {s : ℝ} (hs : 0 < s) :
    IsMomentFunction s (gammaMomentFunction s) := by
  let p : ℕ := ⌊s⌋₊ + 1
  have hp0 : 0 < p := Nat.succ_pos _
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp0
  let s₀ : ℝ := s / (p : ℝ)
  have hs₀_pos : 0 < s₀ := div_pos hs hp_pos
  have hs₀_lt2 : s₀ < 2 := by
    have hlt : s < (p : ℝ) := by
      dsimp only [p]
      push_cast
      exact Nat.lt_floor_add_one s
    have h1 : s₀ < 1 := (div_lt_one hp_pos).mpr hlt
    linarith
  have hk := kernelPairLtTwo_classical hs₀_pos hs₀_lt2
  rw [isMomentFunction_def]
  refine ⟨hs, p, classicalKernel_e s₀, classicalKernel_E s₀, gammaMomentFunction s₀,
    classicalKernel_E s, hp0, hs₀_lt2, hk,
    Complex.differentiable_mittagLefflerOne (by simpa using hs), ?_, ?_, ?_⟩
  · intro z
    have hs_re : 0 < ((s : ℂ)).re := by simpa using hs
    refine (Complex.hasSum_mittagLeffler hs_re 1 z).congr_fun fun j ↦ ?_
    rw [gammaMomentFunction_def]
    congr 2
    ring
  · intro z hz
    rw [gammaMomentFunction_eq_mellin hs hz]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := mem_Ioi.mp ht
    congr 1
    rw [classicalKernel_e_def, classicalKernel_e_def]
    have hpow1 : ((t ^ (1 / (p : ℝ)) : ℝ) : ℂ) ^ ((1 / s₀ : ℝ) : ℂ) =
        (t : ℂ) ^ ((1 / s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cpow (Real.rpow_nonneg ht0.le _) (1 / s₀),
        ← Complex.ofReal_cpow ht0.le (1 / s), ← Real.rpow_mul ht0.le]
      congr 2
      dsimp only [s₀]
      field_simp [hp_pos.ne', hs.ne']
    rw [hpow1]
    have hs_div : ((1 / s₀ : ℝ) : ℂ) / (p : ℂ) = ((1 / s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast p, ← Complex.ofReal_div]
      congr 1
      dsimp only [s₀]
      field_simp [hp_pos.ne', hs.ne']
    calc ((1 / s : ℝ) : ℂ) * (t : ℂ) ^ ((1 / s : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) ^ ((1 / s : ℝ) : ℂ))
        = (((1 / s₀ : ℝ) : ℂ) / (p : ℂ)) * (t : ℂ) ^ ((1 / s : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) ^ ((1 / s : ℝ) : ℂ)) := by rw [← hs_div]
      _ = ((1 / s₀ : ℝ) : ℂ) * (t : ℂ) ^ ((1 / s : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) ^ ((1 / s : ℝ) : ℂ)) / (p : ℂ) := by ring
  · intro z _
    rw [gammaMomentFunction_def, gammaMomentFunction_def]
    congr 1
    have hsp : ((s₀ : ℝ) : ℂ) * ((p : ℂ) * z) = (s : ℂ) * z := by
      have hc : ((s₀ : ℝ) : ℂ) * (p : ℂ) = (s : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
        congr 1
        dsimp only [s₀]
        exact div_mul_cancel₀ s hp_pos.ne'
      rw [← mul_assoc, hc]
    rw [hsp]

/-- Exact moment sequence `momentSeq (gammaMomentFunction s) j = Γ(1 + s * j)`. -/
@[simp]
theorem momentSeq_gammaMomentFunction {s : ℝ} (hs : 0 < s) (j : ℕ) :
    momentSeq (gammaMomentFunction s) j = Real.Gamma (1 + s * (j : ℝ)) := by
  have _ := hs
  rw [momentSeq_def, gammaMomentFunction_def]
  have hcast : 1 + (s : ℂ) * (j : ℂ) = ((1 + s * (j : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.Gamma_ofReal, Complex.ofReal_re]

/-- **Definition 2.7**: A moment function `m` of order `s > 0` is
*regular* if there exist constants `a, A > 0` such that
`a * (j + 1)^s ≤ m(j + 1) / m(j) ≤ A * (j + 1)^s` for all `j : ℕ`. -/
structure IsRegularMomentFunction (s : ℝ) (m : ℂ → ℂ) : Prop where
  /-- `m` is a moment function of order `s`. -/
  isMoment : IsMomentFunction s m
  /-- Two-sided polynomial growth bounds on consecutive moment ratios `m(j + 1) / m(j)`. -/
  exists_ratio_bounds : ∃ a > 0, ∃ A > 0, ∀ j : ℕ,
    a * ((j : ℝ) + 1) ^ s ≤ momentSeq m (j + 1) / momentSeq m j ∧
      momentSeq m (j + 1) / momentSeq m j ≤ A * ((j : ℝ) + 1) ^ s

/-- Upper ratio bound `momentSeq m (j + 1) / momentSeq m j ≤ A * (j + 1)^s` for a regular moment
function `m`. -/
theorem IsRegularMomentFunction.exists_upper_ratio {s : ℝ} {m : ℂ → ℂ}
    (hm : IsRegularMomentFunction s m) :
    ∃ A > 0, ∀ j : ℕ, momentSeq m (j + 1) / momentSeq m j ≤ A * ((j : ℝ) + 1) ^ s := by
  obtain ⟨_, _, A, hA, hbd⟩ := hm.exists_ratio_bounds
  exact ⟨A, hA, fun j ↦ (hbd j).2⟩

/-- Lower ratio bound `a * (j + 1)^s ≤ momentSeq m (j + 1) / momentSeq m j` for a regular moment
function `m`. -/
theorem IsRegularMomentFunction.exists_lower_ratio {s : ℝ} {m : ℂ → ℂ}
    (hm : IsRegularMomentFunction s m) :
    ∃ a > 0, ∀ j : ℕ, a * ((j : ℝ) + 1) ^ s ≤ momentSeq m (j + 1) / momentSeq m j := by
  obtain ⟨a, ha, _, _, hbd⟩ := hm.exists_ratio_bounds
  exact ⟨a, ha, fun j ↦ (hbd j).1⟩

/-- Telescoping upper ratio bound (`L300–302`):
`momentSeq m (j + i) / momentSeq m j ≤ A^i * ∏ k ∈ Finset.range i, (j + k + 1)^s`. -/
theorem momentSeq_add_div_le {s A : ℝ} {m : ℂ → ℂ} (hm : IsMomentFunction s m)
    (hA : ∀ j : ℕ, momentSeq m (j + 1) / momentSeq m j ≤ A * ((j : ℝ) + 1) ^ s)
    (j i : ℕ) :
    momentSeq m (j + i) / momentSeq m j ≤
      A ^ i * ∏ k ∈ Finset.range i, ((j : ℝ) + (k : ℝ) + 1) ^ s := by
  induction i with
  | zero =>
    simp [div_self (hm.momentSeq_ne_zero j)]
  | succ i ih =>
    have hji_ne : momentSeq m (j + i) ≠ 0 := hm.momentSeq_ne_zero (j + i)
    have hj_pos : 0 < momentSeq m j := hm.momentSeq_pos j
    have hsplit : momentSeq m (j + (i + 1)) / momentSeq m j =
        (momentSeq m (j + i) / momentSeq m j) *
          (momentSeq m ((j + i) + 1) / momentSeq m (j + i)) := by
      rw [← add_assoc, mul_comm (momentSeq m (j + i) / momentSeq m j), div_mul_div_cancel₀ hji_ne]
    have hstep := hA (j + i)
    have hcast : (((j + i : ℕ) : ℝ) + 1) ^ s = ((j : ℝ) + (i : ℝ) + 1) ^ s := by
      push_cast
      rfl
    rw [hcast] at hstep
    rw [hsplit, pow_succ, Finset.prod_range_succ]
    calc (momentSeq m (j + i) / momentSeq m j) *
            (momentSeq m ((j + i) + 1) / momentSeq m (j + i))
        ≤ (A ^ i * ∏ k ∈ Finset.range i, ((j : ℝ) + (k : ℝ) + 1) ^ s) *
            (A * ((j : ℝ) + (i : ℝ) + 1) ^ s) :=
          mul_le_mul ih hstep
            (div_nonneg (hm.momentSeq_pos _).le (hm.momentSeq_pos _).le)
            ((div_nonneg (hm.momentSeq_pos _).le hj_pos.le).trans ih)
      _ = (A ^ i * A) *
            ((∏ k ∈ Finset.range i, ((j : ℝ) + (k : ℝ) + 1) ^ s) *
              ((j : ℝ) + (i : ℝ) + 1) ^ s) := by ring

/-- Telescoping reciprocal ratio bound (`L1077`):
`momentSeq m j / momentSeq m (j + κ) ≤ (a⁻¹)^κ / ∏ k ∈ Finset.range κ, (j + k + 1)^s`. -/
theorem momentSeq_div_add_le {s a : ℝ} {m : ℂ → ℂ} (hm : IsMomentFunction s m)
    (ha : 0 < a)
    (ha_le : ∀ j : ℕ, a * ((j : ℝ) + 1) ^ s ≤ momentSeq m (j + 1) / momentSeq m j)
    (j κ : ℕ) :
    momentSeq m j / momentSeq m (j + κ) ≤
      (a⁻¹) ^ κ / ∏ k ∈ Finset.range κ, ((j : ℝ) + (k : ℝ) + 1) ^ s := by
  induction κ with
  | zero =>
    simp [div_self (hm.momentSeq_ne_zero j)]
  | succ κ ih =>
    have hjκ_ne : momentSeq m (j + κ) ≠ 0 := hm.momentSeq_ne_zero (j + κ)
    have hjκ1_pos : 0 < momentSeq m ((j + κ) + 1) := hm.momentSeq_pos ((j + κ) + 1)
    have hsplit : momentSeq m j / momentSeq m (j + (κ + 1)) =
        (momentSeq m j / momentSeq m (j + κ)) *
          (momentSeq m (j + κ) / momentSeq m ((j + κ) + 1)) := by
      rw [← add_assoc, div_mul_div_cancel₀ hjκ_ne]
    have hstep_inv : momentSeq m (j + κ) / momentSeq m ((j + κ) + 1) ≤
        a⁻¹ / ((j : ℝ) + (κ : ℝ) + 1) ^ s := by
      have hbase := ha_le (j + κ)
      have hcast : (((j + κ : ℕ) : ℝ) + 1) ^ s = ((j : ℝ) + (κ : ℝ) + 1) ^ s := by
        push_cast
        rfl
      rw [hcast] at hbase
      have hpos_lhs : 0 < a * ((j : ℝ) + (κ : ℝ) + 1) ^ s := by positivity
      have hinv := inv_anti₀ hpos_lhs hbase
      rw [inv_div, mul_inv, div_eq_mul_inv] at hinv
      exact hinv
    rw [hsplit, pow_succ, Finset.prod_range_succ, ← div_mul_div_comm]
    exact mul_le_mul ih hstep_inv
      (div_nonneg (hm.momentSeq_pos _).le hjκ1_pos.le)
      ((div_nonneg (hm.momentSeq_pos j).le (hm.momentSeq_pos (j + κ)).le).trans ih)

/-- **Example 2.8 (Stirling's inequality on `[1, ∞)`)**: For every `t ≥ 1`,
`√(2π) t^{t - 1/2} e^{-t} ≤ Γ(t) ≤ √(2π) e^{1/(12t)} t^{t - 1/2} e^{-t}`, and strictly less than
`√(2π) t^{t - 1/2} e^{-t + 1}`. -/
theorem stirling_bounds_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t) ≤ Real.Gamma t ∧
      Real.Gamma t ≤
        Real.sqrt (2 * Real.pi) * Real.exp (1 / (12 * t)) * t ^ (t - 1 / 2) * Real.exp (-t) ∧
      Real.sqrt (2 * Real.pi) * Real.exp (1 / (12 * t)) * t ^ (t - 1 / 2) * Real.exp (-t) <
        Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t + 1) := by
  have ht_pos : 0 < t := by linarith
  refine ⟨Real.stirling_le_Gamma_of_one_le ht, ?_, ?_⟩
  · have hup := Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp ht_pos
    linarith [show Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t) *
        Real.exp (1 / (12 * t)) =
      Real.sqrt (2 * Real.pi) * Real.exp (1 / (12 * t)) * t ^ (t - 1 / 2) * Real.exp (-t) by ring]
  · have hexp_lt : Real.exp (1 / (12 * t)) * Real.exp (-t) < Real.exp (-t + 1) := by
      rw [← Real.exp_add]
      refine Real.exp_lt_exp.mpr ?_
      have h12 : 1 / (12 * t) ≤ 1 / 12 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      linarith
    have hfac_pos : 0 < Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2) := by positivity
    calc Real.sqrt (2 * Real.pi) * Real.exp (1 / (12 * t)) * t ^ (t - 1 / 2) * Real.exp (-t)
        = (Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2)) *
            (Real.exp (1 / (12 * t)) * Real.exp (-t)) := by ring
      _ < (Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2)) * Real.exp (-t + 1) :=
          mul_lt_mul_of_pos_left hexp_lt hfac_pos
      _ = Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t + 1) := by ring

/-- **Example 2.8**: For every `s > 0`, the classical moment function `gammaMomentFunction s`
is a regular moment function of order `s`. -/
theorem isRegularMomentFunction_gamma {s : ℝ} (hs : 0 < s) :
    IsRegularMomentFunction s (gammaMomentFunction s) where
  isMoment := isMomentFunction_gamma hs
  exists_ratio_bounds := by
    obtain ⟨c₀, hc₀, hlo⟩ := Real.exists_mul_rpow_le_shiftedGammaRatio
      (a := 1 + s) (b := 1) zero_lt_one (by linarith)
    obtain ⟨C₀, hC₀, hhi⟩ := Real.exists_shiftedGammaRatio_le_mul_rpow
      (a := 1 + s) (b := 1) zero_lt_one (by linarith)
    let a : ℝ := c₀ * (min s 1) ^ s
    let A : ℝ := C₀ * (max s 1) ^ s
    refine ⟨a, by positivity, A, by positivity, fun j ↦ ?_⟩
    rw [momentSeq_gammaMomentFunction hs (j + 1), momentSeq_gammaMomentFunction hs j]
    have hratio : Real.Gamma (1 + s * ((j + 1 : ℕ) : ℝ)) / Real.Gamma (1 + s * (j : ℝ)) =
        Real.shiftedGammaRatio (1 + s) 1 (s * (j : ℝ)) := by
      rw [Real.shiftedGammaRatio_def]
      congr 2; push_cast; ring
    rw [hratio]
    have hsj_nonneg : 0 ≤ s * (j : ℝ) := by positivity
    have hj1_pos : 0 < (j : ℝ) + 1 := by positivity
    have hpoly_lo : (min s 1) ^ s * ((j : ℝ) + 1) ^ s ≤ (s * (j : ℝ) + 1) ^ s := by
      rw [← Real.mul_rpow (le_min hs.le zero_le_one) hj1_pos.le]
      refine Real.rpow_le_rpow (by positivity) ?_ hs.le
      have h1 : min s 1 ≤ s := min_le_left s 1
      have h2 : min s 1 ≤ 1 := min_le_right s 1
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hpoly_hi : (s * (j : ℝ) + 1) ^ s ≤ (max s 1) ^ s * ((j : ℝ) + 1) ^ s := by
      rw [← Real.mul_rpow (le_trans zero_le_one (le_max_right s 1)) hj1_pos.le]
      refine Real.rpow_le_rpow (by positivity) ?_ hs.le
      have h1 : s ≤ max s 1 := le_max_left s 1
      have h2 : 1 ≤ max s 1 := le_max_right s 1
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    refine ⟨?_, ?_⟩
    · calc a * ((j : ℝ) + 1) ^ s
          = c₀ * ((min s 1) ^ s * ((j : ℝ) + 1) ^ s) := by dsimp only [a]; ring
        _ ≤ c₀ * (s * (j : ℝ) + 1) ^ s := mul_le_mul_of_nonneg_left hpoly_lo hc₀.le
        _ ≤ Real.shiftedGammaRatio (1 + s) 1 (s * (j : ℝ)) := by
            simpa [add_assoc, mul_comm, add_comm] using hlo (s * (j : ℝ)) hsj_nonneg
    · calc Real.shiftedGammaRatio (1 + s) 1 (s * (j : ℝ))
          ≤ C₀ * (s * (j : ℝ) + 1) ^ s := by
            simpa [add_assoc, mul_comm, add_comm] using hhi (s * (j : ℝ)) hsj_nonneg
        _ ≤ C₀ * ((max s 1) ^ s * ((j : ℝ) + 1) ^ s) := mul_le_mul_of_nonneg_left hpoly_hi hC₀.le
        _ = A * ((j : ℝ) + 1) ^ s := by dsimp only [A]; ring

end ClassicalAndRegular

end Papers.arxiv_2309_01702
