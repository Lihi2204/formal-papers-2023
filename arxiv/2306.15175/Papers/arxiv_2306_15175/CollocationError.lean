module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, Ryota Hara, Shun'ichi
   Goto, "Error analyses of Sinc-collocation methods for exponential decay initial value
   problems", arXiv:2306.15175, https://arxiv.org/abs/2306.15175, DOI:
   https://doi.org/10.1587/nolta.15.630. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2306_15175.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Stenger Sinc-Basis Bound and Collocation Error Reductions

This module proves Stenger's logarithmic bound for the sum of absolute values of shifted Sinc
basis functions (`\label{lem:Stenger}`) and the deterministic collocation-to-Nyström error
reductions in the proofs of the SE- and DE-Sinc-collocation convergence theorems
(`\label{thm:SE-Sinc-collocation}`, `\label{thm:DE-Sinc-collocation}`), together with node
interpolation, zero-data evaluation, and a counterexample to the inverse-transformation misprint
in `\label{eq:ynSE-SCM}`, all under standard Lean axioms.

## Main declarations

* `sum_abs_sincBasis_le`: Stenger's bound (`\label{lem:Stenger}`, Stenger 1993, p. 142)
  $\sum_{j=-n}^n |S(j, h)(x)| \le \frac{2}{\pi}(\frac{3}{2} + \gamma + \log(n + 1))$.
* `seSincCollocation_error_decomp`: deterministic pointwise error reduction for the
  SE-Sinc-collocation method (`\label{thm:SE-Sinc-collocation}`).
* `deSincCollocation_error_decomp`: deterministic pointwise error reduction for the
  DE-Sinc-collocation method (`\label{thm:DE-Sinc-collocation}`).
* `seSincCollocationApprox_node`, `seSincCollocationApprox_zero_rhs`: collocation node
  interpolation and exact zero-system evaluation.
* `erratum_seSincCollocation_phiInv_fails`: concrete counterexample demonstrating that
  replacing $\psi^{-1}(t)$ (`seInv t`) by $\phi^{-1}(t)$ (`deInv t`) in `\label{eq:ynSE-SCM}`
  breaks collocation interpolation at $t = \psi(h)$.
-/

@[expose] public section

open Complex Real Set Finset Matrix

namespace Papers.arxiv_2306_15175

/-! ### 1. Elementary Sinc and Harmonic Number Inequalities -/

private lemma abs_sinc_le_inv_of_pos {y c : ℝ} (hc : 0 < c) (hcy : c ≤ y) :
    |Real.sinc y| ≤ 1 / c := by
  have hy : 0 < y := lt_of_lt_of_le hc hcy
  rw [Real.sinc_of_ne_zero hy.ne', abs_div, abs_of_pos hy]
  calc
    |Real.sin y| / y ≤ 1 / y := div_le_div_of_nonneg_right (Real.abs_sin_le_one y) hy.le
    _ ≤ 1 / c := one_div_le_one_div_of_le hc hcy

private lemma sin_pi_mul_le_four_mul_of_le_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.sin (Real.pi * t) ≤ 4 * t * (1 - t) := by
  let s : ℝ := 1 / 2 - t
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 / 2 := by dsimp [s]; linarith
  let φ : ℝ := Real.pi * s / 2
  have hφ0 : 0 ≤ φ := by dsimp [φ]; positivity
  have hφ1 : φ ≤ Real.pi / 4 := by
    dsimp [φ]
    nlinarith [Real.pi_pos]
  have hconv := strictConcaveOn_sin_Icc.concaveOn
  have hmem0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hmem1 : Real.pi / 4 ∈ Set.Icc 0 Real.pi := by
    constructor <;> linarith [Real.pi_pos]
  have ha : 0 ≤ 1 - 2 * s := by linarith
  have hb : 0 ≤ 2 * s := by linarith
  have hab : (1 - 2 * s) + 2 * s = 1 := by ring
  have hsin_lower : Real.sqrt 2 * s ≤ Real.sin φ := by
    have hc := hconv.2 hmem0 hmem1 ha hb hab
    simp only [smul_eq_mul, Real.sin_zero, Real.sin_pi_div_four, mul_zero, zero_add] at hc
    have harg : 2 * s * (Real.pi / 4) = φ := by dsimp [φ]; ring
    rw [harg] at hc
    linarith [show Real.sqrt 2 * s = 2 * s * (Real.sqrt 2 / 2) by ring]
  have hsq : 2 * s ^ 2 ≤ Real.sin φ ^ 2 := by
    have h1 : (Real.sqrt 2 * s) ^ 2 ≤ Real.sin φ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin_lower 2
    have h2 : (Real.sqrt 2 * s) ^ 2 = 2 * s ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hcos : Real.cos (Real.pi * s) ≤ 1 - 4 * s ^ 2 := by
    have h2φ : 2 * φ = Real.pi * s := by dsimp [φ]; ring
    rw [← h2φ, Real.cos_two_mul']
    linarith [Real.cos_sq_add_sin_sq φ]
  have hsin_eq : Real.sin (Real.pi * t) = Real.cos (Real.pi * s) := by
    have harg : Real.pi * t = Real.pi / 2 - Real.pi * s := by dsimp [s]; ring
    rw [harg, Real.sin_pi_div_two_sub]
  have hquad : 1 - 4 * s ^ 2 = 4 * t * (1 - t) := by dsimp [s]; ring
  linarith

private lemma sin_pi_mul_le_four_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sin (Real.pi * t) ≤ 4 * t * (1 - t) := by
  rcases le_total t (1 / 2) with h | h
  · exact sin_pi_mul_le_four_mul_of_le_half ht0 h
  · have h1 : 0 ≤ 1 - t := by linarith
    have h2 : 1 - t ≤ 1 / 2 := by linarith
    have hsin : Real.sin (Real.pi * (1 - t)) = Real.sin (Real.pi * t) := by
      have harg : Real.pi * (1 - t) = Real.pi - Real.pi * t := by ring
      rw [harg, Real.sin_pi_sub]
    have hbound := sin_pi_mul_le_four_mul_of_le_half h1 h2
    rw [hsin] at hbound
    linarith [show 4 * (1 - t) * (1 - (1 - t)) = 4 * t * (1 - t) by ring]

private lemma abs_sinc_add_abs_sinc_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |Real.sinc (Real.pi * t)| + |Real.sinc (Real.pi * (1 - t))| ≤ 4 / Real.pi := by
  rcases ht0.eq_or_lt with rfl | ht0'
  · simp only [mul_zero, Real.sinc_zero, abs_one, sub_zero, mul_one]
    have hpi0 : Real.sinc Real.pi = 0 := by
      rw [Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]
    rw [hpi0, abs_zero, add_zero]
    exact (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
  rcases ht1.eq_or_lt with rfl | ht1'
  · simp only [mul_one, sub_self, mul_zero, Real.sinc_zero, abs_one]
    have hpi0 : Real.sinc Real.pi = 0 := by
      rw [Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]
    rw [hpi0, abs_zero, zero_add]
    exact (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
  have h1t0 : 0 < 1 - t := sub_pos.mpr ht1'
  have hpt : 0 < Real.pi * t := mul_pos Real.pi_pos ht0'
  have hp1t : 0 < Real.pi * (1 - t) := mul_pos Real.pi_pos h1t0
  have hsin_eq : Real.sin (Real.pi * (1 - t)) = Real.sin (Real.pi * t) := by
    have harg : Real.pi * (1 - t) = Real.pi - Real.pi * t := by ring
    rw [harg, Real.sin_pi_sub]
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hpt.le (mul_le_of_le_one_right Real.pi_pos.le ht1)
  rw [Real.sinc_of_ne_zero hpt.ne', Real.sinc_of_ne_zero hp1t.ne', hsin_eq,
    abs_div, abs_div, abs_of_nonneg hsin_nonneg, abs_of_pos hpt, abs_of_pos hp1t]
  have hcomb :
      Real.sin (Real.pi * t) / (Real.pi * t) + Real.sin (Real.pi * t) / (Real.pi * (1 - t)) =
        Real.sin (Real.pi * t) / (Real.pi * t * (1 - t)) := by
    field_simp
    ring
  rw [hcomb]
  have hden : 0 < Real.pi * t * (1 - t) := mul_pos hpt h1t0
  calc
    Real.sin (Real.pi * t) / (Real.pi * t * (1 - t))
      ≤ (4 * t * (1 - t)) / (Real.pi * t * (1 - t)) :=
        div_le_div_of_nonneg_right (sin_pi_mul_le_four_mul ht0 ht1) hden.le
    _ = 4 / Real.pi := by
        field_simp

private lemma four_central_sinc_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |Real.sinc (Real.pi * (t + 1))| + |Real.sinc (Real.pi * t)| +
      |Real.sinc (Real.pi * (1 - t))| + |Real.sinc (Real.pi * (2 - t))| ≤ 16 / (3 * Real.pi) := by
  have hadj := abs_sinc_add_abs_sinc_one_sub_le ht0 ht1
  have hpi1 : Real.sinc Real.pi = 0 := by
    rw [Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]
  have hpi2 : Real.sinc (Real.pi * 2) = 0 := by
    rw [Real.sinc_of_ne_zero (by positivity), show Real.pi * 2 = 2 * Real.pi by ring,
      Real.sin_two_pi, zero_div]
  rcases ht0.eq_or_lt with rfl | ht0'
  · simp only [zero_add, mul_one, mul_zero, Real.sinc_zero, abs_one, sub_zero, hpi1, hpi2, abs_zero]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith [Real.pi_le_four])
  rcases ht1.eq_or_lt with rfl | ht1'
  · simp only [sub_self, mul_zero, Real.sinc_zero, abs_one, mul_one, hpi1, abs_zero]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, hpi2, abs_zero,
      show (2 : ℝ) - 1 = 1 by norm_num, mul_one, hpi1, abs_zero]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith [Real.pi_le_four])
  have hpt : 0 < Real.pi * t := mul_pos Real.pi_pos ht0'
  have h1t : 0 < 1 - t := sub_pos.mpr ht1'
  have ht1_pos : 0 < t + 1 := by linarith
  have h2t_pos : 0 < 2 - t := by linarith
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hpt.le (mul_le_of_le_one_right Real.pi_pos.le ht1)
  have hs_left :
      |Real.sinc (Real.pi * (t + 1))| = Real.sin (Real.pi * t) / (Real.pi * (t + 1)) := by
    have harg : Real.pi * (t + 1) = Real.pi * t + Real.pi := by ring
    rw [Real.sinc_of_ne_zero (mul_pos Real.pi_pos ht1_pos).ne', abs_div, harg, Real.sin_add_pi,
      abs_neg, abs_of_nonneg hsin_nonneg, abs_of_pos (by positivity)]
  have hs_right :
      |Real.sinc (Real.pi * (2 - t))| = Real.sin (Real.pi * t) / (Real.pi * (2 - t)) := by
    have harg : Real.pi * (2 - t) = 2 * Real.pi - Real.pi * t := by ring
    rw [Real.sinc_of_ne_zero (mul_pos Real.pi_pos h2t_pos).ne', abs_div, harg,
      Real.sin_two_pi_sub, abs_neg (Real.sin (Real.pi * t)), abs_of_nonneg hsin_nonneg,
      abs_of_pos (by nlinarith [Real.pi_pos])]
  rw [hs_left, hs_right,
    show Real.sin (Real.pi * t) / (Real.pi * (t + 1)) + |Real.sinc (Real.pi * t)| +
        |Real.sinc (Real.pi * (1 - t))| + Real.sin (Real.pi * t) / (Real.pi * (2 - t)) =
      (|Real.sinc (Real.pi * t)| + |Real.sinc (Real.pi * (1 - t))|) +
        (Real.sin (Real.pi * t) / (Real.pi * (t + 1)) +
          Real.sin (Real.pi * t) / (Real.pi * (2 - t))) by ring]
  have hden1 : 0 < (t + 1) * (2 - t) := mul_pos ht1_pos h2t_pos
  have hcomb :
      Real.sin (Real.pi * t) / (Real.pi * (t + 1)) + Real.sin (Real.pi * t) / (Real.pi * (2 - t)) =
        3 * Real.sin (Real.pi * t) / (Real.pi * ((t + 1) * (2 - t))) := by
    field_simp [Real.pi_ne_zero, ht1_pos.ne', h2t_pos.ne']
    ring
  rw [hcomb]
  have hsin_bd : 3 * Real.sin (Real.pi * t) ≤ 12 * (t * (1 - t)) := by
    have := sin_pi_mul_le_four_mul ht0 ht1
    linarith
  have hquad : 9 * (t * (1 - t)) ≤ (t + 1) * (2 - t) := by
    nlinarith [sq_nonneg (2 * t - 1)]
  have houter :
      3 * Real.sin (Real.pi * t) / (Real.pi * ((t + 1) * (2 - t))) ≤ 4 / (3 * Real.pi) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      3 * Real.sin (Real.pi * t) * (3 * Real.pi)
        ≤ 12 * (t * (1 - t)) * (3 * Real.pi) := by nlinarith [Real.pi_pos]
      _ = 4 * Real.pi * (9 * (t * (1 - t))) := by ring
      _ ≤ 4 * (Real.pi * ((t + 1) * (2 - t))) := by nlinarith [Real.pi_pos]
  linarith [show 4 / Real.pi + 4 / (3 * Real.pi) = 16 / (3 * Real.pi) by ring]

private lemma harmonic_succ_eq (m : ℕ) :
    (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + ((m + 1 : ℕ) : ℝ)⁻¹ := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 (m + 1) := Finset.Icc_subset_Icc le_rfl (by omega)
  have hsdiff : Finset.Icc 1 (m + 1) \ Finset.Icc 1 m = {m + 1} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]; omega
  rw [← Finset.sum_sdiff hsub, hsdiff, Finset.sum_singleton, add_comm]

private lemma harmonic_add_pair_le {n k : ℕ} (hk : k ≤ n) :
    (harmonic (n + k) : ℝ) + (harmonic (n - k) : ℝ) ≤ 2 * (harmonic n : ℝ) := by
  induction k with
  | zero => simp [two_mul]
  | succ k ih =>
    have hk' : k ≤ n := by omega
    have h1 : n + (k + 1) = (n + k) + 1 := by omega
    have h2 : n - k = (n - (k + 1)) + 1 := by omega
    have ih' := ih hk'
    rw [h1, harmonic_succ_eq]
    rw [h2, harmonic_succ_eq] at ih'
    have hle : (((n + k + 1 : ℕ) : ℝ))⁻¹ ≤ (((n - (k + 1) + 1 : ℕ) : ℝ))⁻¹ := by
      gcongr
      exact_mod_cast (show n - (k + 1) ≤ n + k by omega)
    linarith

private lemma sum_inv_pair_le_harmonic (m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.Icc 2 m, ((i : ℝ)⁻¹ + ((i + 1 : ℕ) : ℝ)⁻¹) ≤
      2 * ((harmonic m : ℝ) - 1) - (1 / 2 - ((m + 1 : ℕ) : ℝ)⁻¹) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsub : Finset.Icc 2 m ⊆ Finset.Icc 2 (m + 1) := Finset.Icc_subset_Icc le_rfl (by omega)
    have hsdiff : Finset.Icc 2 (m + 1) \ Finset.Icc 2 m = {m + 1} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [← Finset.sum_sdiff hsub, hsdiff, Finset.sum_singleton, harmonic_succ_eq]
    linarith

private lemma one_half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp 1 < (2 : ℝ) ^ 2 := by
    linarith [Real.exp_one_lt_d9]
  have hlog := Real.log_lt_log (Real.exp_pos 1) hexp
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma sum_Icc_top_int {a b : ℤ} (hab : a ≤ b) (f : ℤ → ℝ) :
    ∑ j ∈ Finset.Icc a b, f j = (∑ j ∈ Finset.Icc a (b - 1), f j) + f b := by
  have hsub : Finset.Icc a (b - 1) ⊆ Finset.Icc a b :=
    Finset.Icc_subset_Icc le_rfl (by omega)
  have hsdiff : Finset.Icc a b \ Finset.Icc a (b - 1) = {b} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
    omega
  rw [← Finset.sum_sdiff hsub, hsdiff, Finset.sum_singleton, add_comm]

/-! ### 2. Stenger's Logarithmic Bound (`\label{lem:Stenger}`) -/

private lemma sum_abs_sincBasis_le_of_nonneg_le (n : ℕ) {h : ℝ} (hh : 0 < h) {x : ℝ}
    (hnu : (n : ℝ) ≤ x / h) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), |sincBasis j h x| ≤
      (2 / Real.pi) * (3 / 2 + Real.eulerMascheroniConstant + Real.log ((n : ℝ) + 1)) := by
  let u : ℝ := x / h
  rw [sum_Icc_top_int (show -(n : ℤ) ≤ (n : ℤ) by omega)]
  have htail :
      ∑ j ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1), |sincBasis j h x| ≤
        (1 / Real.pi) * (harmonic (2 * n) : ℝ) := by
    have hbij :
        ∑ j ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1), |sincBasis j h x| =
          ∑ i ∈ Finset.Icc 1 (2 * n), |sincBasis ((n : ℤ) - (i : ℤ)) h x| := by
      refine Finset.sum_bij (fun j _ ↦ ((n : ℤ) - j).toNat) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        refine ⟨(n : ℤ) - (i : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        congr 2
        omega
    rw [hbij]
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hipos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have harg :
        Real.pi * (x - (((n : ℤ) - (i : ℤ) : ℤ) : ℝ) * h) / h =
          Real.pi * (u - (n : ℝ) + (i : ℝ)) := by
      dsimp [u]
      push_cast
      field_simp [hh.ne']
      ring
    rw [sincBasis_def, harg]
    have hge : Real.pi * (i : ℝ) ≤ Real.pi * (u - (n : ℝ) + (i : ℝ)) := by
      nlinarith [Real.pi_pos]
    calc
      |Real.sinc (Real.pi * (u - (n : ℝ) + (i : ℝ)))|
        ≤ 1 / (Real.pi * (i : ℝ)) := abs_sinc_le_inv_of_pos (mul_pos Real.pi_pos hipos) hge
      _ = 1 / Real.pi * (i : ℝ)⁻¹ := by ring
  have hharm :
      (harmonic (2 * n) : ℝ) ≤
        Real.eulerMascheroniConstant + 2 * Real.log ((n : ℝ) + 1) := by
    have hγ := (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant (2 * n)).le
    rw [Real.eulerMascheroniSeq] at hγ
    have hlog : Real.log ((2 * n : ℕ) + 1 : ℝ) ≤ 2 * Real.log ((n : ℝ) + 1) := by
      have hpos : (0 : ℝ) < (2 * n : ℕ) + 1 := by positivity
      have hsq : ((2 * n : ℕ) + 1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc
        Real.log ((2 * n : ℕ) + 1 : ℝ) ≤ Real.log (((n : ℝ) + 1) ^ 2) :=
          Real.log_le_log hpos hsq
        _ = 2 * Real.log ((n : ℝ) + 1) := by rw [Real.log_pow]; norm_num
    linarith
  have hlast : |sincBasis (n : ℤ) h x| ≤ 1 := abs_sincBasis_le_one _ _ _
  have hpi_inv : 0 < 1 / Real.pi := one_div_pos.mpr Real.pi_pos
  have hpi_lt : Real.pi ≤ 3 + Real.eulerMascheroniConstant := by
    linarith [Real.pi_lt_d2, Real.one_half_lt_eulerMascheroniConstant]
  have hnum :
      Real.pi + Real.eulerMascheroniConstant + 2 * Real.log ((n : ℝ) + 1) ≤
        3 + 2 * Real.eulerMascheroniConstant + 2 * Real.log ((n : ℝ) + 1) := by
    linarith
  calc
    (∑ j ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1), |sincBasis j h x|) + |sincBasis (n : ℤ) h x|
      ≤ (1 / Real.pi) * (harmonic (2 * n) : ℝ) + 1 := add_le_add htail hlast
    _ ≤ (1 / Real.pi) * (Real.eulerMascheroniConstant + 2 * Real.log ((n : ℝ) + 1)) + 1 := by
        gcongr
    _ = (1 / Real.pi) * (Real.pi + Real.eulerMascheroniConstant + 2 * Real.log ((n : ℝ) + 1)) := by
        field_simp [Real.pi_ne_zero]
        ring
    _ ≤ (1 / Real.pi) *
          (3 + 2 * Real.eulerMascheroniConstant + 2 * Real.log ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hnum hpi_inv.le
    _ = (2 / Real.pi) * (3 / 2 + Real.eulerMascheroniConstant + Real.log ((n : ℝ) + 1)) := by
        ring

private lemma sum_abs_sincBasis_le_of_lt (n : ℕ) {h : ℝ} (hh : 0 < h) {x : ℝ}
    (hu0 : 0 ≤ x / h) (hun : x / h < (n : ℝ)) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), |sincBasis j h x| ≤
      (2 / Real.pi) * (3 / 2 + Real.eulerMascheroniConstant + Real.log ((n : ℝ) + 1)) := by
  let u : ℝ := x / h
  let k : ℕ := Nat.floor u
  have hku : (k : ℝ) ≤ u := Nat.floor_le hu0
  have huk : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
  have hkn : k < n := (Nat.floor_lt hu0).mpr hun
  have hn1 : 1 ≤ n := by omega
  let t : ℝ := u - (k : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.mpr hku
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hpi_inv : 0 < 1 / Real.pi := one_div_pos.mpr Real.pi_pos
  have hk_mid : |sincBasis (k : ℤ) h x| + |sincBasis ((k : ℤ) + 1) h x| ≤ 4 / Real.pi := by
    have hk0 : Real.pi * (x - ((k : ℤ) : ℝ) * h) / h = Real.pi * t := by
      dsimp [t, u]; push_cast; field_simp [hh.ne']
    have hk1 : Real.pi * (x - (((k : ℤ) + 1 : ℤ) : ℝ) * h) / h = -(Real.pi * (1 - t)) := by
      dsimp [t, u]; push_cast; field_simp [hh.ne']; ring
    rw [sincBasis_def, sincBasis_def, hk0, hk1, Real.sinc_neg]
    exact abs_sinc_add_abs_sinc_one_sub_le ht0 ht1
  have hleft_i : ∀ i : ℕ, 1 ≤ i →
      |sincBasis ((k : ℤ) - (i : ℤ)) h x| ≤ (1 / Real.pi) * ((i : ℝ) + t)⁻¹ := by
    intro i hi
    have hipos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have harg :
        Real.pi * (x - (((k : ℤ) - (i : ℤ) : ℤ) : ℝ) * h) / h =
          Real.pi * ((i : ℝ) + t) := by
      dsimp [t, u]; push_cast; field_simp [hh.ne']; ring
    rw [sincBasis_def, harg]
    have hge : Real.pi * ((i : ℝ) + t) ≤ Real.pi * ((i : ℝ) + t) := le_rfl
    calc
      |Real.sinc (Real.pi * ((i : ℝ) + t))|
        ≤ 1 / (Real.pi * ((i : ℝ) + t)) :=
          abs_sinc_le_inv_of_pos (mul_pos Real.pi_pos (by positivity)) hge
      _ = (1 / Real.pi) * ((i : ℝ) + t)⁻¹ := by field_simp [Real.pi_ne_zero]
  have hright_i : ∀ i : ℕ, 1 ≤ i →
      |sincBasis ((k : ℤ) + 1 + (i : ℤ)) h x| ≤ (1 / Real.pi) * ((i : ℝ) + 1 - t)⁻¹ := by
    intro i hi
    have hipos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have harg :
        Real.pi * (x - (((k : ℤ) + 1 + (i : ℤ) : ℤ) : ℝ) * h) / h =
          -(Real.pi * ((i : ℝ) + 1 - t)) := by
      dsimp [t, u]; push_cast; field_simp [hh.ne']; ring
    rw [sincBasis_def, harg, Real.sinc_neg]
    have hge : Real.pi * ((i : ℝ) + 1 - t) ≤ Real.pi * ((i : ℝ) + 1 - t) := le_rfl
    calc
      |Real.sinc (Real.pi * ((i : ℝ) + 1 - t))|
        ≤ 1 / (Real.pi * ((i : ℝ) + 1 - t)) :=
          abs_sinc_le_inv_of_pos (mul_pos Real.pi_pos (by linarith)) hge
      _ = (1 / Real.pi) * ((i : ℝ) + 1 - t)⁻¹ := by field_simp [Real.pi_ne_zero]
  have hsplit_all :
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), |sincBasis j h x| =
        (∑ i ∈ Finset.Icc 1 (n + k), |sincBasis ((k : ℤ) - (i : ℤ)) h x|) +
          (|sincBasis (k : ℤ) h x| + |sincBasis ((k : ℤ) + 1) h x|) +
          ∑ i ∈ Finset.Icc 1 (n - k - 1), |sincBasis ((k : ℤ) + 1 + (i : ℤ)) h x| := by
    have hsub1 : Finset.Icc (-(n : ℤ)) ((k : ℤ) + 1) ⊆ Finset.Icc (-(n : ℤ)) (n : ℤ) :=
      Finset.Icc_subset_Icc le_rfl (by omega)
    have hsd1 : Finset.Icc (-(n : ℤ)) (n : ℤ) \ Finset.Icc (-(n : ℤ)) ((k : ℤ) + 1) =
        Finset.Icc ((k : ℤ) + 2) (n : ℤ) := by
      ext j; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
    rw [← Finset.sum_sdiff hsub1, hsd1, add_comm]
    rw [sum_Icc_top_int (show -(n : ℤ) ≤ (k : ℤ) + 1 by omega),
      sum_Icc_top_int (show -(n : ℤ) ≤ (k : ℤ) + 1 - 1 by omega)]
    simp only [add_sub_cancel_right]
    have hbijL :
        ∑ j ∈ Finset.Icc (-(n : ℤ)) ((k : ℤ) - 1), |sincBasis j h x| =
          ∑ i ∈ Finset.Icc 1 (n + k), |sincBasis ((k : ℤ) - (i : ℤ)) h x| := by
      refine Finset.sum_bij (fun j _ ↦ ((k : ℤ) - j).toNat) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro i hi; simp only [Finset.mem_Icc] at hi
        refine ⟨(k : ℤ) - (i : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; simp only [Finset.mem_Icc] at hj; congr 2; omega
    have hbijR :
        ∑ j ∈ Finset.Icc ((k : ℤ) + 2) (n : ℤ), |sincBasis j h x| =
          ∑ i ∈ Finset.Icc 1 (n - k - 1), |sincBasis ((k : ℤ) + 1 + (i : ℤ)) h x| := by
      refine Finset.sum_bij (fun j _ ↦ (j - ((k : ℤ) + 1)).toNat) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro i hi; simp only [Finset.mem_Icc] at hi
        refine ⟨(k : ℤ) + 1 + (i : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; simp only [Finset.mem_Icc] at hj; congr 2; omega
    rw [hbijL, hbijR]
    ring
  rw [hsplit_all]
  let m₁ : ℕ := n + k
  let m₂ : ℕ := n - k - 1
  have hm₂_le_m₁ : m₂ ≤ m₁ := by dsimp [m₁, m₂]; omega
  by_cases hm₂_zero : m₂ = 0
  · have hk_eq : k = n - 1 := by dsimp [m₂] at hm₂_zero; omega
    have hm₁_eq : m₁ = 2 * n - 1 := by dsimp [m₁]; omega
    have hR0 : ∑ i ∈ Finset.Icc 1 m₂, |sincBasis ((k : ℤ) + 1 + (i : ℤ)) h x| = 0 := by
      rw [hm₂_zero]; simp
    have hL :
        ∑ i ∈ Finset.Icc 1 m₁, |sincBasis ((k : ℤ) - (i : ℤ)) h x| ≤
          (1 / Real.pi) * (harmonic m₁ : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hipos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
      refine (hleft_i i hi1).trans (mul_le_mul_of_nonneg_left ?_ hpi_inv.le)
      exact inv_anti₀ hipos (by linarith)
    have hharm : (harmonic m₁ : ℝ) ≤
        Real.eulerMascheroniConstant - Real.log 2 + 2 * Real.log ((n : ℝ) + 1) := by
      rw [hm₁_eq]
      have hγ := (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant (2 * n - 1)).le
      rw [Real.eulerMascheroniSeq] at hγ
      have hcast : ((2 * n - 1 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) := by
        have : (2 * n - 1 : ℕ) + 1 = 2 * n := by omega
        exact_mod_cast this
      rw [hcast] at hγ
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hlog4n : Real.log (2 * (n : ℝ)) + Real.log 2 ≤ 2 * Real.log ((n : ℝ) + 1) := by
        rw [← Real.log_mul (by positivity) (by norm_num)]
        have hsq : 2 * (n : ℝ) * 2 ≤ ((n : ℝ) + 1) ^ 2 := by
          nlinarith [sq_nonneg ((n : ℝ) - 1)]
        calc
          Real.log (2 * (n : ℝ) * 2) ≤ Real.log (((n : ℝ) + 1) ^ 2) :=
            Real.log_le_log (by positivity) hsq
          _ = 2 * Real.log ((n : ℝ) + 1) := by rw [Real.log_pow]; norm_num
      linarith
    have hγ_log2 : 1 ≤ Real.eulerMascheroniConstant + Real.log 2 := by
      linarith [Real.one_half_lt_eulerMascheroniConstant, one_half_lt_log_two]
    have hnum :
        4 + Real.eulerMascheroniConstant - Real.log 2 + 2 * Real.log ((n : ℝ) + 1) ≤
          3 + 2 * Real.eulerMascheroniConstant + 2 * Real.log ((n : ℝ) + 1) := by
      linarith [hγ_log2]
    rw [hR0, add_zero]
    calc
      (∑ i ∈ Finset.Icc 1 m₁, |sincBasis ((k : ℤ) - (i : ℤ)) h x|) +
          (|sincBasis (k : ℤ) h x| + |sincBasis ((k : ℤ) + 1) h x|)
        ≤ (1 / Real.pi) * (harmonic m₁ : ℝ) + 4 / Real.pi := add_le_add hL hk_mid
      _ ≤ (1 / Real.pi) * (Real.eulerMascheroniConstant - Real.log 2 + 2 * Real.log ((n : ℝ) + 1)) +
            4 / Real.pi := by gcongr
      _ = (1 / Real.pi) *
            (4 + Real.eulerMascheroniConstant - Real.log 2 + 2 * Real.log ((n : ℝ) + 1)) := by ring
      _ ≤ (1 / Real.pi) *
            (3 + 2 * Real.eulerMascheroniConstant + 2 * Real.log ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hnum hpi_inv.le
      _ = (2 / Real.pi) * (3 / 2 + Real.eulerMascheroniConstant + Real.log ((n : ℝ) + 1)) := by
          ring
  · have hm₂_pos : 1 ≤ m₂ := Nat.one_le_iff_ne_zero.mpr hm₂_zero
    have hm₁_pos : 1 ≤ m₁ := hm₂_pos.trans hm₂_le_m₁
    have hsplitL :
        ∑ i ∈ Finset.Icc 1 m₁, |sincBasis ((k : ℤ) - (i : ℤ)) h x| =
          |sincBasis ((k : ℤ) - 1) h x| +
            (∑ i ∈ Finset.Icc 2 m₂, |sincBasis ((k : ℤ) - (i : ℤ)) h x|) +
            ∑ i ∈ Finset.Icc (m₂ + 1) m₁, |sincBasis ((k : ℤ) - (i : ℤ)) h x| := by
      have hsub1 : Finset.Icc 1 m₂ ⊆ Finset.Icc 1 m₁ := Finset.Icc_subset_Icc le_rfl hm₂_le_m₁
      have hsd1 : Finset.Icc 1 m₁ \ Finset.Icc 1 m₂ = Finset.Icc (m₂ + 1) m₁ := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
      rw [← Finset.sum_sdiff hsub1, hsd1, add_comm]
      have hsub0 : {1} ⊆ Finset.Icc 1 m₂ :=
        Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨le_rfl, hm₂_pos⟩)
      have hsd0 : Finset.Icc 1 m₂ \ {1} = Finset.Icc 2 m₂ := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [← Finset.sum_sdiff hsub0, hsd0, Finset.sum_singleton]
      simp only [Nat.cast_one]
      ring
    have hsplitR :
        ∑ i ∈ Finset.Icc 1 m₂, |sincBasis ((k : ℤ) + 1 + (i : ℤ)) h x| =
          |sincBasis ((k : ℤ) + 2) h x| +
            ∑ i ∈ Finset.Icc 2 m₂, |sincBasis ((k : ℤ) + 1 + (i : ℤ)) h x| := by
      have hsub0 : {1} ⊆ Finset.Icc 1 m₂ :=
        Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨le_rfl, hm₂_pos⟩)
      have hsd0 : Finset.Icc 1 m₂ \ {1} = Finset.Icc 2 m₂ := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [← Finset.sum_sdiff hsub0, hsd0, Finset.sum_singleton]
      simp only [Nat.cast_one]
      ring
    have h4_bd :
        |sincBasis ((k : ℤ) - 1) h x| + |sincBasis (k : ℤ) h x| +
          |sincBasis ((k : ℤ) + 1) h x| + |sincBasis ((k : ℤ) + 2) h x| ≤
          (1 / Real.pi) * (16 / 3) := by
      have hkm1 : Real.pi * (x - (((k : ℤ) - 1 : ℤ) : ℝ) * h) / h = Real.pi * (t + 1) := by
        dsimp [t, u]; push_cast; field_simp [hh.ne']; ring
      have hk0 : Real.pi * (x - ((k : ℤ) : ℝ) * h) / h = Real.pi * t := by
        dsimp [t, u]; push_cast; field_simp [hh.ne']
      have hk1 : Real.pi * (x - (((k : ℤ) + 1 : ℤ) : ℝ) * h) / h = -(Real.pi * (1 - t)) := by
        dsimp [t, u]; push_cast; field_simp [hh.ne']; ring
      have hk2 : Real.pi * (x - (((k : ℤ) + 2 : ℤ) : ℝ) * h) / h = -(Real.pi * (2 - t)) := by
        dsimp [t, u]; push_cast; field_simp [hh.ne']; ring
      rw [sincBasis_def, sincBasis_def, sincBasis_def, sincBasis_def,
        hkm1, hk0, hk1, hk2, Real.sinc_neg, Real.sinc_neg]
      exact (four_central_sinc_le ht0 ht1).trans_eq (by ring)
    have hpair_bd :
        (∑ i ∈ Finset.Icc 2 m₂, |sincBasis ((k : ℤ) - (i : ℤ)) h x|) +
          (∑ i ∈ Finset.Icc 2 m₂, |sincBasis ((k : ℤ) + 1 + (i : ℤ)) h x|) ≤
          (1 / Real.pi) * (2 * ((harmonic m₂ : ℝ) - 1) - (1 / 2 - ((m₂ + 1 : ℕ) : ℝ)⁻¹)) := by
      calc
        (∑ i ∈ Finset.Icc 2 m₂, |sincBasis ((k : ℤ) - (i : ℤ)) h x|) +
            (∑ i ∈ Finset.Icc 2 m₂, |sincBasis ((k : ℤ) + 1 + (i : ℤ)) h x|)
          = ∑ i ∈ Finset.Icc 2 m₂,
              (|sincBasis ((k : ℤ) - (i : ℤ)) h x| + |sincBasis ((k : ℤ) + 1 + (i : ℤ)) h x|) := by
            rw [← Finset.sum_add_distrib]
        _ ≤ ∑ i ∈ Finset.Icc 2 m₂, (1 / Real.pi) * ((i : ℝ)⁻¹ + ((i + 1 : ℕ) : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
            have hipos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
            have hitpos : 0 < (i : ℝ) + t := by linarith
            have hi1tpos : 0 < (i : ℝ) + 1 - t := by linarith
            have h1 := hleft_i i (by omega)
            have h2 := hright_i i (by omega)
            have hpair : ((i : ℝ) + t)⁻¹ + ((i : ℝ) + 1 - t)⁻¹ ≤
                (i : ℝ)⁻¹ + ((i + 1 : ℕ) : ℝ)⁻¹ := by
              push_cast
              have hi1pos : (0 : ℝ) < (i : ℝ) + 1 := by linarith
              field_simp [hitpos.ne', hi1tpos.ne', hipos.ne', hi1pos.ne']
              have hdeg3 : 0 ≤ (2 * (i : ℝ) + 1) * (t * (1 - t)) :=
                mul_nonneg (by linarith) (mul_nonneg ht0 (by linarith))
              linarith [show ((i : ℝ) + t) * ((i : ℝ) + 1 - t) * ((i : ℝ) + 1 + (i : ℝ)) -
                (i : ℝ) * ((i : ℝ) + 1) * ((i : ℝ) + 1 - t + ((i : ℝ) + t)) =
                (2 * (i : ℝ) + 1) * (t * (1 - t)) by ring]
            linarith [mul_le_mul_of_nonneg_left hpair hpi_inv.le]
        _ = (1 / Real.pi) * ∑ i ∈ Finset.Icc 2 m₂, ((i : ℝ)⁻¹ + ((i + 1 : ℕ) : ℝ)⁻¹) := by
            rw [Finset.mul_sum]
        _ ≤ (1 / Real.pi) * (2 * ((harmonic m₂ : ℝ) - 1) - (1 / 2 - ((m₂ + 1 : ℕ) : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left (sum_inv_pair_le_harmonic m₂ hm₂_pos) hpi_inv.le
    have hrem_bd :
        ∑ i ∈ Finset.Icc (m₂ + 1) m₁, |sincBasis ((k : ℤ) - (i : ℤ)) h x| ≤
          (1 / Real.pi) * ((harmonic m₁ : ℝ) - (harmonic m₂ : ℝ)) := by
      have hsub : Finset.Icc 1 m₂ ⊆ Finset.Icc 1 m₁ := Finset.Icc_subset_Icc le_rfl hm₂_le_m₁
      have hsd : Finset.Icc 1 m₁ \ Finset.Icc 1 m₂ = Finset.Icc (m₂ + 1) m₁ := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
      have hdiff : (harmonic m₁ : ℝ) - (harmonic m₂ : ℝ) =
          ∑ i ∈ Finset.Icc (m₂ + 1) m₁, (i : ℝ)⁻¹ := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        rw [← Finset.sum_sdiff hsub, hsd]; ring
      rw [hdiff, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi1 : 1 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
      have hipos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
      refine (hleft_i i hi1).trans (mul_le_mul_of_nonneg_left ?_ hpi_inv.le)
      exact inv_anti₀ hipos (by linarith)
    have htot_harm :
        (∑ i ∈ Finset.Icc 1 m₁, |sincBasis ((k : ℤ) - (i : ℤ)) h x|) +
          (|sincBasis (k : ℤ) h x| + |sincBasis ((k : ℤ) + 1) h x|) +
          ∑ i ∈ Finset.Icc 1 m₂, |sincBasis ((k : ℤ) + 1 + (i : ℤ)) h x| ≤
          (1 / Real.pi) * (17 / 6 + (harmonic m₁ : ℝ) + (harmonic (m₂ + 1) : ℝ)) := by
      rw [hsplitL, hsplitR, harmonic_succ_eq]
      linarith [h4_bd, hpair_bd, hrem_bd, show (1 / Real.pi) * (16 / 3) +
        (1 / Real.pi) * (2 * ((harmonic m₂ : ℝ) - 1) - (1 / 2 - ((m₂ + 1 : ℕ) : ℝ)⁻¹)) +
        (1 / Real.pi) * ((harmonic m₁ : ℝ) - (harmonic m₂ : ℝ)) =
        (1 / Real.pi) *
          (17 / 6 + (harmonic m₁ : ℝ) + ((harmonic m₂ : ℝ) + ((m₂ + 1 : ℕ) : ℝ)⁻¹)) by ring]
    have hharm_pair : (harmonic m₁ : ℝ) + (harmonic (m₂ + 1) : ℝ) ≤ 2 * (harmonic n : ℝ) := by
      have hm₁_def : m₁ = n + k := rfl
      have hm₂_def : m₂ + 1 = n - k := by dsimp [m₂]; omega
      rw [hm₁_def, hm₂_def]
      exact harmonic_add_pair_le (by omega)
    have hγn := (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n).le
    rw [Real.eulerMascheroniSeq] at hγn
    have hnum_final :
        17 / 6 + (harmonic m₁ : ℝ) + (harmonic (m₂ + 1) : ℝ) ≤
          3 + 2 * Real.eulerMascheroniConstant + 2 * Real.log ((n : ℝ) + 1) := by
      linarith
    calc
      (∑ i ∈ Finset.Icc 1 m₁, |sincBasis ((k : ℤ) - (i : ℤ)) h x|) +
          (|sincBasis (k : ℤ) h x| + |sincBasis ((k : ℤ) + 1) h x|) +
          ∑ i ∈ Finset.Icc 1 m₂, |sincBasis ((k : ℤ) + 1 + (i : ℤ)) h x|
        ≤ (1 / Real.pi) * (17 / 6 + (harmonic m₁ : ℝ) + (harmonic (m₂ + 1) : ℝ)) := htot_harm
      _ ≤ (1 / Real.pi) *
            (3 + 2 * Real.eulerMascheroniConstant + 2 * Real.log ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hnum_final hpi_inv.le
      _ = (2 / Real.pi) * (3 / 2 + Real.eulerMascheroniConstant + Real.log ((n : ℝ) + 1)) := by
          ring

private lemma sum_abs_sincBasis_le_of_nonneg (n : ℕ) {h : ℝ} (hh : 0 < h) {x : ℝ} (hx : 0 ≤ x) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), |sincBasis j h x| ≤
      (2 / Real.pi) * (3 / 2 + Real.eulerMascheroniConstant + Real.log ((n : ℝ) + 1)) := by
  have hu0 : 0 ≤ x / h := div_nonneg hx hh.le
  rcases le_or_gt (n : ℝ) (x / h) with hnu | hun
  · exact sum_abs_sincBasis_le_of_nonneg_le n hh hnu
  · exact sum_abs_sincBasis_le_of_lt n hh hu0 hun

/-- Stenger's bound (`\label{lem:Stenger}`, Stenger 1993, p. 142):
$\sum_{j=-n}^n |S(j, h)(x)| \le \frac{2}{\pi}\left(\frac{3}{2} + \gamma + \log(n + 1)\right)$
for all $n \in \mathbb{N}$, $h > 0$, and $x \in \mathbb{R}$. -/
theorem sum_abs_sincBasis_le (n : ℕ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), |sincBasis j h x| ≤
      (2 / Real.pi) * (3 / 2 + Real.eulerMascheroniConstant + Real.log ((n : ℝ) + 1)) := by
  rcases le_total 0 x with hx | hx
  · exact sum_abs_sincBasis_le_of_nonneg n hh hx
  · have hsym :
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), |sincBasis j h x| =
          ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), |sincBasis j h (-x)| := by
      refine Finset.sum_bij (fun j _ ↦ -j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ _ j₂ _ h; omega
      · intro j hj; refine ⟨-j, Finset.mem_Icc.mpr ?_, neg_neg j⟩
        simp only [Finset.mem_Icc] at hj; omega
      · intro j _; rw [sincBasis_neg_neg]
    rw [hsym]
    exact sum_abs_sincBasis_le_of_nonneg n hh (neg_nonneg.mpr hx)

/-! ### 3. Deterministic Collocation Error Reductions -/

private lemma seStep_pos {d μ : ℝ} (hd : 0 < d) (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    0 < seStep d μ n := by
  rw [seStep_def]
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  exact Real.sqrt_pos.mpr (by positivity)

private lemma norm_exp_sub_one_div_exp_le_one {t : ℝ} (ht : 0 < t) :
    ‖(Complex.exp (t : ℂ) - 1) / Complex.exp (t : ℂ)‖ ≤ 1 := by
  have he : 1 ≤ Real.exp t := Real.one_le_exp ht.le
  have hepos : 0 < Real.exp t := Real.exp_pos t
  have hcast :
      (Complex.exp (t : ℂ) - 1) / Complex.exp (t : ℂ) =
        (((Real.exp t - 1) / Real.exp t : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp]
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hepos.le)]
  exact (div_le_one hepos).mpr (by linarith)

private lemma collocation_perturbation_bound {n M N : ℕ} (hM : M ≤ n) (hN : N ≤ n)
    {h : ℝ} (hh : 0 < h) {t u E_nys : ℝ} (ht : 0 < t)
    (r_i p pHat : ℂ) (yExact yApprox : ℤ → ℂ) (e : ℤ → ℝ) (he : ∀ j, 0 < e j)
    (hy : ∀ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), ‖yApprox j - yExact j‖ ≤ E_nys)
    (hp : ‖pHat - p‖ ≤ E_nys) :
    ‖(boundaryInterp p r_i (t : ℂ) +
        ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
          (yExact j - (r_i + p * (e j : ℂ)) / (1 + (e j : ℂ))) * (sincBasis j h u : ℂ)) -
      (boundaryInterp pHat r_i (t : ℂ) +
        ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
          (yApprox j - (r_i + pHat * (e j : ℂ)) / (1 + (e j : ℂ))) *
            (sincBasis j h u : ℂ))‖ ≤
      (1 + (6 + 4 * Real.eulerMascheroniConstant + 4 * Real.log ((n : ℝ) + 1)) / Real.pi) *
        E_nys := by
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (N : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hE : 0 ≤ E_nys := (norm_nonneg _).trans (hy 0 h0mem)
  let w : ℤ → ℝ := fun j ↦ e j / (1 + e j)
  have hdiff :
      (boundaryInterp p r_i (t : ℂ) +
          ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
            (yExact j - (r_i + p * (e j : ℂ)) / (1 + (e j : ℂ))) * (sincBasis j h u : ℂ)) -
        (boundaryInterp pHat r_i (t : ℂ) +
          ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
            (yApprox j - (r_i + pHat * (e j : ℂ)) / (1 + (e j : ℂ))) *
              (sincBasis j h u : ℂ)) =
        (p - pHat) * ((Complex.exp (t : ℂ) - 1) / Complex.exp (t : ℂ)) +
          ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
            ((yExact j - yApprox j) - (p - pHat) * (w j : ℂ)) * (sincBasis j h u : ℂ) := by
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1
    · simp only [boundaryInterp_def]
      have hexp : Complex.exp (t : ℂ) ≠ 0 := Complex.exp_ne_zero _
      field_simp [hexp]
      ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : (1 + (e j : ℂ)) ≠ 0 := by exact_mod_cast (by linarith [he j] : (1 + e j) ≠ 0)
      dsimp [w]
      push_cast
      field_simp [hne]
      ring
  rw [hdiff]
  have hbnd :
      ‖(p - pHat) * ((Complex.exp (t : ℂ) - 1) / Complex.exp (t : ℂ))‖ ≤ E_nys := by
    rw [norm_mul, norm_sub_rev]
    calc
      ‖pHat - p‖ * ‖(Complex.exp (t : ℂ) - 1) / Complex.exp (t : ℂ)‖
        ≤ E_nys * 1 := mul_le_mul hp (norm_exp_sub_one_div_exp_le_one ht) (norm_nonneg _) hE
      _ = E_nys := mul_one _
  have hsum :
      ‖∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
          ((yExact j - yApprox j) - (p - pHat) * (w j : ℂ)) * (sincBasis j h u : ℂ)‖ ≤
        2 * E_nys * ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), |sincBasis j h u| := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hw0 : 0 ≤ w j := by dsimp [w]; positivity [he j]
    have hw1 : w j ≤ 1 := by
      dsimp [w]
      exact (div_le_one (by linarith [he j])).mpr (by linarith [he j])
    have hw_norm : ‖(w j : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
      exact hw1
    have hcoeff : ‖(yExact j - yApprox j) - (p - pHat) * (w j : ℂ)‖ ≤ 2 * E_nys := by
      calc
        ‖(yExact j - yApprox j) - (p - pHat) * (w j : ℂ)‖
          ≤ ‖yExact j - yApprox j‖ + ‖(p - pHat) * (w j : ℂ)‖ := norm_sub_le _ _
        _ = ‖yApprox j - yExact j‖ + ‖pHat - p‖ * ‖(w j : ℂ)‖ := by
            rw [norm_sub_rev (yExact j), norm_mul, norm_sub_rev p]
        _ ≤ E_nys + E_nys * 1 :=
            add_le_add (hy j hj) (mul_le_mul hp hw_norm (norm_nonneg _) hE)
        _ = 2 * E_nys := by ring
    calc
      ‖(yExact j - yApprox j) - (p - pHat) * (w j : ℂ)‖ * |sincBasis j h u|
        ≤ (2 * E_nys) * |sincBasis j h u| :=
          mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
      _ = 2 * E_nys * |sincBasis j h u| := by ring
  have hsub :
      ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), |sincBasis j h u| ≤
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), |sincBasis j h u| :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc (by omega) (by omega)) (fun _ _ _ ↦ abs_nonneg _)
  have hstenger := hsub.trans (sum_abs_sincBasis_le n hh u)
  calc
    ‖(p - pHat) * ((Complex.exp (t : ℂ) - 1) / Complex.exp (t : ℂ)) +
        ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
          ((yExact j - yApprox j) - (p - pHat) * (w j : ℂ)) * (sincBasis j h u : ℂ)‖
      ≤ ‖(p - pHat) * ((Complex.exp (t : ℂ) - 1) / Complex.exp (t : ℂ))‖ +
          ‖∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
            ((yExact j - yApprox j) - (p - pHat) * (w j : ℂ)) * (sincBasis j h u : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ E_nys + 2 * E_nys * ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), |sincBasis j h u| :=
        add_le_add hbnd hsum
    _ ≤ E_nys + 2 * E_nys *
          ((2 / Real.pi) * (3 / 2 + Real.eulerMascheroniConstant + Real.log ((n : ℝ) + 1))) := by
        gcongr
    _ = (1 + (6 + 4 * Real.eulerMascheroniConstant + 4 * Real.log ((n : ℝ) + 1)) / Real.pi) *
          E_nys := by
        ring

/-- Deterministic pointwise error reduction for the SE-Sinc-collocation method
(`\label{thm:SE-Sinc-collocation}`, equations `\eqref{eq:hat_y_i}` and `\eqref{leq:second-term}`):
if `yNodes` approximates `y` at the SE nodes within `E_nys` and `seSincCollocationLimit`
approximates `p` within `E_nys`, then the SE-Sinc-collocation error is bounded by the
SE-Sinc boundary-approximation error plus `(1 + (6 + 4γ + 4 log(n + 1)) / π) E_nys`. -/
theorem seSincCollocation_error_decomp {m n M N : ℕ} (hn : 1 ≤ n)
    {α β d h E_nys : ℝ} (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d)
    (hM : M = seTruncM α β n) (hN : N = seTruncN α β n)
    (hh : h = seStep d (min α β) n)
    (y : Fin m → ℂ → ℂ) (p : ℂ) (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (yNodes : ℤ → Fin m → ℂ) (i : Fin m)
    (hyNodes : ∀ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
      ‖yNodes j i - y i (seTransform ((j : ℝ) * h))‖ ≤ E_nys)
    (hp : ‖seSincCollocationLimit r K g yNodes M N h i - p‖ ≤ E_nys)
    {t : ℝ} (ht : 0 < t) :
    ‖y i (t : ℂ) - seSincCollocationApprox r K g yNodes M N h t i‖ ≤
      ‖y i (t : ℂ) - seSincBoundaryApprox (y i) p (r i) M N h t‖ +
        (1 + (6 + 4 * Real.eulerMascheroniConstant + 4 * Real.log ((n : ℝ) + 1)) / Real.pi) *
          E_nys := by
  have hmax : max M N = n := by rw [hM, hN]; exact max_seTruncM_seTruncN hα hβ n
  have hMle : M ≤ n := hmax ▸ le_max_left M N
  have hNle : N ≤ n := hmax ▸ le_max_right M N
  have hhpos : 0 < h := hh ▸ seStep_pos hd (lt_min hα hβ) hn
  have hpert := collocation_perturbation_bound (u := seInv t) hMle hNle hhpos ht (r i) p
    (seSincCollocationLimit r K g yNodes M N h i)
    (fun j ↦ y i (seTransform ((j : ℝ) * h))) (fun j ↦ yNodes j i)
    (fun j ↦ Real.exp ((j : ℝ) * h)) (fun j ↦ Real.exp_pos _) hyNodes hp
  have htri := norm_sub_le_norm_sub_add_norm_sub (y i (t : ℂ))
    (seSincBoundaryApprox (y i) p (r i) M N h t)
    (seSincCollocationApprox r K g yNodes M N h t i)
  rw [seSincBoundaryApprox_def, seSincCollocationApprox_def] at htri ⊢
  linarith

/-- Deterministic pointwise error reduction for the DE-Sinc-collocation method
(`\label{thm:DE-Sinc-collocation}`, equations `\eqref{eq:hat_y_i}` and
`\eqref{leq:second-term-DE}`): if `yNodes` approximates `y` at the DE nodes within `E_nys` and
`deSincCollocationLimit` approximates `p` within `E_nys`, then the DE-Sinc-collocation error
is bounded by the DE-Sinc boundary-approximation error plus
`(1 + (6 + 4γ + 4 log(n + 1)) / π) E_nys`. -/
theorem deSincCollocation_error_decomp {m n : ℕ} (hn : 1 ≤ n)
    {α β d h E_nys : ℝ} (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d)
    (hh : h = deStep d (min α β) n)
    (y : Fin m → ℂ → ℂ) (p : ℂ) (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (yNodes : ℤ → Fin m → ℂ) (i : Fin m)
    (hyNodes : ∀ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      ‖yNodes j i - y i (deTransform ((j : ℝ) * h))‖ ≤ E_nys)
    (hp : ‖deSincCollocationLimit r K g yNodes n n h i - p‖ ≤ E_nys)
    {t : ℝ} (ht : 0 < t) :
    ‖y i (t : ℂ) - deSincCollocationApprox r K g yNodes n n h t i‖ ≤
      ‖y i (t : ℂ) - deSincBoundaryApprox (y i) p (r i) n h t‖ +
        (1 + (6 + 4 * Real.eulerMascheroniConstant + 4 * Real.log ((n : ℝ) + 1)) / Real.pi) *
          E_nys := by
  have hhpos : 0 < h := hh ▸ deStep_pos hd (lt_min hα hβ) hn
  have hpert := collocation_perturbation_bound (u := deInv t) le_rfl le_rfl hhpos ht (r i) p
    (deSincCollocationLimit r K g yNodes n n h i)
    (fun j ↦ y i (deTransform ((j : ℝ) * h))) (fun j ↦ yNodes j i)
    (fun j ↦ Real.exp (Real.pi * Real.sinh ((j : ℝ) * h))) (fun j ↦ Real.exp_pos _) hyNodes hp
  have htri := norm_sub_le_norm_sub_add_norm_sub (y i (t : ℂ))
    (deSincBoundaryApprox (y i) p (r i) n h t)
    (deSincCollocationApprox r K g yNodes n n h t i)
  rw [deSincBoundaryApprox_def, deSincCollocationApprox_def] at htri ⊢
  linarith

/-! ### 4. Non-Vacuity Evaluation and Erratum Counterexample -/

private lemma sincBasis_int_mul_eq_zero {j k : ℤ} {h : ℝ} (hh : 0 < h) (hkj : k ≠ j) :
    sincBasis k h ((j : ℝ) * h) = 0 := by
  rw [sincBasis_def]
  have harg : Real.pi * ((j : ℝ) * h - (k : ℝ) * h) / h = ((j - k : ℤ) : ℝ) * Real.pi := by
    push_cast
    field_simp [hh.ne']
  have hne : ((j - k : ℤ) : ℝ) * Real.pi ≠ 0 := by
    refine mul_ne_zero ?_ Real.pi_ne_zero
    exact_mod_cast sub_ne_zero.mpr (Ne.symm hkj)
  rw [harg, Real.sinc_of_ne_zero hne, Real.sin_int_mul_pi, zero_div]

/-- Collocation interpolation identity: for $h > 0$ and $j \in \{-M, \dots, N\}$,
$\hat{\mathbf{y}}^{(l)}(\psi(jh)) = \mathbf{y}^{(l)}(\psi(jh))$. -/
theorem seSincCollocationApprox_node {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (yNodes : ℤ → Fin m → ℂ) {M N : ℕ} {h : ℝ} (hh : 0 < h)
    {j : ℤ} (hj : j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ)) (i : Fin m) :
    seSincCollocationApprox r K g yNodes M N h (seTransform ((j : ℝ) * h)) i = yNodes j i := by
  rw [seSincCollocationApprox_def]
  simp only [seInv_seTransform]
  let pPsi := seSincCollocationLimit r K g yNodes M N h i
  have hsum :
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
        (yNodes k i -
          (r i + pPsi * (Real.exp ((k : ℝ) * h) : ℂ)) / (1 + (Real.exp ((k : ℝ) * h) : ℂ))) *
        (sincBasis k h ((j : ℝ) * h) : ℂ) =
      yNodes j i -
        (r i + pPsi * (Real.exp ((j : ℝ) * h) : ℂ)) / (1 + (Real.exp ((j : ℝ) * h) : ℂ)) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      rw [sincBasis_int_mul_eq_zero hh hkj, Complex.ofReal_zero, mul_zero]
    · intro hj'
      exact absurd hj hj'
  rw [hsum]
  have hpos : (0 : ℝ) < 1 + Real.exp ((j : ℝ) * h) := by linarith [Real.exp_pos ((j : ℝ) * h)]
  have hne : ((1 + Real.exp ((j : ℝ) * h) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  simp only [boundaryInterp_def, seTransform_def, Complex.ofReal_log hpos.le, Complex.exp_log hne]
  push_cast
  field_simp [hne]
  ring

/-- Non-vacuity witness: on the zero system (`r = 0`, `K = 0`, `g = 0`, `yNodes = 0`),
`seSincCollocationApprox` evaluates identically to `0`. -/
theorem seSincCollocationApprox_zero_rhs {m : ℕ} (M N : ℕ) (h t : ℝ) (i : Fin m) :
    seSincCollocationApprox (0 : Fin m → ℂ) (0 : ℂ → Matrix (Fin m) (Fin m) ℂ)
      (0 : ℂ → Fin m → ℂ) (0 : ℤ → Fin m → ℂ) M N h t i = 0 := by
  simp [seSincCollocationApprox_def, seSincCollocationLimit_def, boundaryInterp_def]

/-- Concrete counterexample to the misprint in `\label{eq:ynSE-SCM}` (`sinc-coll-initval.tex`,
line 835), where the basis factor is printed as $S(k, h)(\phi^{-1}(t))$ instead of
$S(k, h)(\psi^{-1}(t))$. With $m = 1$, $M = N = 1$, $h = 1$, $r = 0$, $K = 0$, $g = 0$, and
unit node values `yNodes _ _ = 1`, the corrected SE-Sinc-collocation formula interpolates
`yNodes 1 0 = 1` at $t = \psi(1)$, whereas the misprinted formula using `deInv t` evaluates to
a real number strictly greater than `1`. -/
theorem erratum_seSincCollocation_phiInv_fails :
    let yNodes : ℤ → Fin 1 → ℂ := fun _ _ ↦ 1
    let t : ℝ := seTransform 1
    let pPsi : ℂ := seSincCollocationLimit (0 : Fin 1 → ℂ) 0 0 yNodes 1 1 1 0
    seSincCollocationApprox (0 : Fin 1 → ℂ) 0 0 yNodes 1 1 1 t 0 = yNodes 1 0 ∧
      boundaryInterp pPsi 0 (t : ℂ) +
        ∑ k ∈ Finset.Icc (-1 : ℤ) 1,
          (yNodes k 0 -
            (0 + pPsi * (Real.exp ((k : ℝ) * 1) : ℂ)) / (1 + (Real.exp ((k : ℝ) * 1) : ℂ))) *
          (sincBasis k 1 (deInv t) : ℂ) ≠ yNodes 1 0 := by
  intro yNodes t pPsi
  refine ⟨?_, ?_⟩
  · have h1 : (1 : ℤ) ∈ Finset.Icc (-1 : ℤ) 1 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simpa [t] using seSincCollocationApprox_node (0 : Fin 1 → ℂ) 0 0 yNodes zero_lt_one h1 0
  · have hp0 : pPsi = 0 := by simp [pPsi, seSincCollocationLimit_def]
    have hu : deInv t = Real.arsinh (1 / Real.pi) := by
      simp only [t, deInv_def, seTransform_def]
      rw [Real.exp_log (by linarith [Real.exp_pos (1 : ℝ)]), add_sub_cancel_left, Real.log_exp]
    let u : ℝ := Real.arsinh (1 / Real.pi)
    have hpi_gt314 : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have hpi_lt315 : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
    have hu_lt : u < 317 / 1000 := by
      rw [← Real.sinh_lt_sinh, Real.sinh_arsinh]
      have hpi : 1 / Real.pi < 100 / 314 := by
        have := one_div_lt_one_div_of_lt (by norm_num) hpi_gt314
        linarith
      have hsinh : (321 / 1000 : ℝ) < Real.sinh (317 / 1000) := by
        rw [Real.sinh_eq, Real.exp_neg]
        have he1 := Real.sum_le_exp_of_nonneg (x := (317 / 1000 : ℝ)) (by norm_num) 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
          at he1
        have he3 : (Real.exp (317 / 1000))⁻¹ ≤ (8235322013 / 6000000000 : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) (by norm_num at he1; linarith)
        norm_num at he1 he3
        linarith
      linarith
    have hu_gt : 31 / 100 < u := by
      rw [← Real.sinh_lt_sinh, Real.sinh_arsinh]
      have hpi : (100 / 315 : ℝ) < 1 / Real.pi := by
        have := one_div_lt_one_div_of_lt Real.pi_pos hpi_lt315
        linarith
      have hsinh : Real.sinh (31 / 100) < 100 / 315 := by
        rw [Real.sinh_eq, Real.exp_neg]
        have he1 := Real.exp_bound' (x := (31 / 100 : ℝ)) (by norm_num) (by norm_num)
          (n := 3) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
          at he1
        have he1' : Real.exp (31 / 100) < 1365 / 1000 := by norm_num at he1; linarith
        have he2 : (1365 / 1000 : ℝ)⁻¹ ≤ (Real.exp (31 / 100))⁻¹ :=
          inv_anti₀ (Real.exp_pos _) he1'.le
        norm_num at he2
        linarith
      linarith
    have hu0 : 0 < u := by linarith
    have hpu0 : 0 < Real.pi * u := mul_pos Real.pi_pos hu0
    have hpu1 : Real.pi * u < 1 := by
      have : Real.pi * u < (315 / 100) * (317 / 1000) := by nlinarith
      linarith
    have hsin_lower : (5 / 6 : ℝ) * (Real.pi * u) < Real.sin (Real.pi * u) := by
      have hcube := Real.sin_gt_sub_cube hpu0
      nlinarith [sq_nonneg (Real.pi * u)]
    have hsum_real :
        sincBasis (-1) 1 u + sincBasis 0 1 u + sincBasis 1 1 u =
          (Real.sin (Real.pi * u) / (Real.pi * u)) * (1 + 2 * u ^ 2 / (1 - u ^ 2)) := by
      simp only [sincBasis_def, Int.cast_neg, Int.cast_one, Int.cast_zero, neg_mul, one_mul,
        zero_mul, sub_neg_eq_add, sub_zero, div_one]
      have h1 : Real.pi * (u + 1) = Real.pi * u + Real.pi := by ring
      have h2 : Real.pi * (u - 1) = -(Real.pi - Real.pi * u) := by ring
      have hpu_pi : 0 < Real.pi - Real.pi * u := by linarith [Real.pi_pos]
      rw [h1, h2, Real.sinc_neg, Real.sinc_of_ne_zero (by positivity),
        Real.sinc_of_ne_zero hpu0.ne', Real.sinc_of_ne_zero hpu_pi.ne',
        Real.sin_add_pi, Real.sin_pi_sub]
      have h1u : 1 - u ≠ 0 := by linarith
      have hu1 : u + 1 ≠ 0 := by linarith
      have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith
      field_simp [Real.pi_ne_zero, hu0.ne', h1u, hu1, h1u2]
      ring
    have hsum_eq :
        ∑ k ∈ Finset.Icc (-1 : ℤ) 1, (sincBasis k 1 u : ℂ) =
          (((Real.sin (Real.pi * u) / (Real.pi * u)) *
            (1 + 2 * u ^ 2 / (1 - u ^ 2)) : ℝ) : ℂ) := by
      have hIcc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
      rw [hIcc, Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
        Finset.sum_singleton]
      rw [← Complex.ofReal_add, ← Complex.ofReal_add, ← add_assoc, hsum_real]
    have hgt1 :
        (1 : ℝ) < (Real.sin (Real.pi * u) / (Real.pi * u)) * (1 + 2 * u ^ 2 / (1 - u ^ 2)) := by
      have h1 : (5 / 6 : ℝ) < Real.sin (Real.pi * u) / (Real.pi * u) :=
        (lt_div_iff₀ hpu0).mpr hsin_lower
      have hden : 0 < 1 - u ^ 2 := by nlinarith
      have h2' : (1 / 5 : ℝ) < 2 * u ^ 2 / (1 - u ^ 2) := by
        rw [lt_div_iff₀ hden]
        nlinarith
      have h2 : (6 / 5 : ℝ) < 1 + 2 * u ^ 2 / (1 - u ^ 2) := by linarith
      nlinarith
    intro heq
    have hre := congrArg Complex.re heq
    simp only [yNodes, hp0, boundaryInterp_def, zero_mul, add_zero, zero_div, sub_zero, one_mul, hu]
      at hre
    change (0 + ∑ k ∈ Finset.Icc (-1 : ℤ) 1, (sincBasis k 1 u : ℂ)).re = (1 : ℂ).re at hre
    rw [hsum_eq, zero_add, Complex.ofReal_re, Complex.one_re] at hre
    linarith

end Papers.arxiv_2306_15175
