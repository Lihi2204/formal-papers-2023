module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Colombo, I. Sabadini, D. C. Struppa, A.
   Yger, "Analyticity and supershift with irregular sampling", arXiv:2312.05089,
   https://arxiv.org/abs/2312.05089. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2312_05089.RegularSupershiftFamily

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Piecewise-Entire Regular Supershifts (Theorem 2.8, Part 1)

Formalizes the first part of Section 2, Theorem 2.8 of F. Colombo,
I. Sabadini, D. C. Struppa, and A. Yger, *Analyticity and supershift with irregular sampling*
(`arXiv:2312.05089`):

1. **Binomial moment, variance, and large-deviation estimates**:
   Chebyshev-type absolute-deviation bounds `binomial_abs_dev_bound` and
   `bernstein_abs_dev_sum_le`, together with exponential tail bounds `binomial_large_dev_right`
   and `binomial_large_dev_left` outside $[-1, 1]$.
2. **Negated-halfline branch regular supershift**:
   `neg_node_tail_tendstoUniformlyOn` proves uniform-in-family translation-commuting supershift
   convergence on $\mathbb{A}((-9/8, 9/8))$ for $t \mapsto t \widetilde{H}(t) \mathbf{1}_{t < 0}$
   whenever $\widetilde{H}$ is entire.
3. **Piecewise-entire regular $\mathbb{C}$-supershifts**:
   `piecewise_entire_isRegularSupershift_Ioo`, `piecewise_entire_isRegularSupershift`, and
   `piecewise_entire_not_analyticOnNhd` prove that if $G^-, G^+ : \mathbb{C} \to \mathbb{C}$ are
   entire with $G^-(1/2) = G^+(1/2)$ and $(G^-)'(1/2) \ne (G^+)'(1/2)$, then
   $\psi_0(a) = g((1+a)/2)$ is a regular $\mathbb{C}$-supershift on $(-9/8, 9/8)$ that is neither
   differentiable at $0$ nor real-analytic on $(-9/8, 9/8)$.

## Main declarations

* `piecewise_entire_isRegularSupershift_Ioo`: regular $\mathbb{C}$-supershift property on
  $(-9/8, 9/8)$ for any continuously glued pair $(G^-, G^+)$.
* `piecewise_entire_isRegularSupershift`: Theorem 2.8 (`\label{sect2new-thm2}`, part 1),
  producing $\rho_0 = 1/8 > 0$ with non-differentiability at $0$.
* `piecewise_entire_not_analyticOnNhd`: non-real-analyticity of $\psi_0$ on
  $(-1 - \rho_0, 1 + \rho_0)$ when $(G^-)'(1/2) \ne (G^+)'(1/2)$.

## Source correspondence

In `main.tex` (`arXiv:2312.05089`):

* Section 2, Theorem 2.8
  — `piecewise_entire_isRegularSupershift_Ioo`, `piecewise_entire_isRegularSupershift`,
  `piecewise_entire_not_analyticOnNhd`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2312_05089

/-! ### 1. Binomial Variance and Large-Deviation Estimates -/

private theorem binomial_sum_one (N : ℕ) (p q : ℝ) (hpq : p + q = 1) :
    (∑ ν ∈ Finset.range (N + 1), (N.choose ν : ℝ) * q ^ (N - ν) * p ^ ν) = 1 := by
  have h := add_pow p q N
  rw [hpq, one_pow] at h
  rw [h]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem binomial_sum_linear (K : ℕ) (p q : ℝ) (hpq : p + q = 1) :
    (∑ ν ∈ Finset.range (K + 2),
      ((K + 1).choose ν : ℝ) * q ^ (K + 1 - ν) * p ^ ν * (ν : ℝ)) = ((K + 1 : ℕ) : ℝ) * p := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, add_zero]
  have hterm : ∀ ν ∈ Finset.range (K + 1),
      ((K + 1).choose (ν + 1) : ℝ) * q ^ (K + 1 - (ν + 1)) * p ^ (ν + 1) * ((ν + 1 : ℕ) : ℝ) =
      (((K + 1 : ℕ) : ℝ) * p) * ((K.choose ν : ℝ) * q ^ (K - ν) * p ^ ν) := fun ν _ ↦ by
    have hch : (((K + 1).choose (ν + 1) : ℕ) : ℝ) * ((ν + 1 : ℕ) : ℝ) =
        ((K + 1 : ℕ) : ℝ) * (K.choose ν : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq K ν).symm
    rw [Nat.succ_sub_succ, pow_succ']
    linear_combination q ^ (K - ν) * (p * p ^ ν) * hch
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, binomial_sum_one K p q hpq, mul_one]

private theorem binomial_sum_quad (M : ℕ) (p q : ℝ) (hpq : p + q = 1) :
    (∑ ν ∈ Finset.range (M + 3),
      ((M + 2).choose ν : ℝ) * q ^ (M + 2 - ν) * p ^ ν * ((ν : ℝ) * ((ν : ℝ) - 1))) =
    ((M + 2 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) * p ^ 2 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_add, Nat.cast_one, sub_self, mul_zero, zero_mul, zero_sub,
    add_zero]
  have hterm : ∀ ν ∈ Finset.range (M + 1),
      ((M + 2).choose (ν + 2) : ℝ) * q ^ (M + 2 - (ν + 2)) * p ^ (ν + 2) *
        (((ν + 2 : ℕ) : ℝ) * (((ν + 2 : ℕ) : ℝ) - 1)) =
      (((M + 2 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) * p ^ 2) *
        ((M.choose ν : ℝ) * q ^ (M - ν) * p ^ ν) := fun ν _ ↦ by
    have hch : (((M + 2).choose (ν + 2) : ℕ) : ℝ) *
        (((ν + 2 : ℕ) : ℝ) * (((ν + 2 : ℕ) : ℝ) - 1)) =
        ((M + 2 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) * (M.choose ν : ℝ) := by
      rw [show (((ν + 2 : ℕ) : ℝ) - 1) = ((ν + 1 : ℕ) : ℝ) by push_cast; ring]
      exact_mod_cast (show (M + 2).choose (ν + 2) * ((ν + 2) * (ν + 1)) =
        (M + 2) * (M + 1) * M.choose ν by
        have h1 : (M + 2).choose (ν + 2) * (ν + 2) = (M + 2) * (M + 1).choose (ν + 1) :=
          (Nat.add_one_mul_choose_eq (M + 1) (ν + 1)).symm
        have h2 : (M + 1).choose (ν + 1) * (ν + 1) = (M + 1) * M.choose ν :=
          (Nat.add_one_mul_choose_eq M ν).symm
        calc (M + 2).choose (ν + 2) * ((ν + 2) * (ν + 1))
          _ = ((M + 2).choose (ν + 2) * (ν + 2)) * (ν + 1) := by ring
          _ = ((M + 2) * (M + 1).choose (ν + 1)) * (ν + 1) := by rw [h1]
          _ = (M + 2) * ((M + 1).choose (ν + 1) * (ν + 1)) := by ring
          _ = (M + 2) * (M + 1) * M.choose ν := by rw [h2]; ring)
    rw [show M + 2 - (ν + 2) = M - ν by omega, pow_add]
    linear_combination q ^ (M - ν) * (p ^ ν * p ^ 2) * hch
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, binomial_sum_one M p q hpq, mul_one]

private theorem binomial_abs_dev_bound (N : ℕ) (hN : 0 < N) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    (∑ ν : Fin (N + 1),
      (N.choose (ν : ℕ) : ℝ) * q ^ (N - (ν : ℕ)) * p ^ (ν : ℕ) *
        |((ν : ℕ) : ℝ) / (N : ℝ) - p|) ≤ 1 / (2 * Real.sqrt (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let w : Fin (N + 1) → ℝ := fun ν ↦ (N.choose (ν : ℕ) : ℝ) * q ^ (N - (ν : ℕ)) * p ^ (ν : ℕ)
  have hw_nn : ∀ ν : Fin (N + 1), 0 ≤ w ν := fun ν ↦ by dsimp [w]; positivity
  have hw_sum : (∑ ν : Fin (N + 1), w ν) = 1 := by
    rw [Finset.sum_fin_eq_sum_range]
    trans (∑ x ∈ Finset.range (N + 1), (N.choose x : ℝ) * q ^ (N - x) * p ^ x)
    · exact Finset.sum_congr rfl fun x hx ↦ by simp [w, Finset.mem_range.mp hx]
    · exact binomial_sum_one N p q hpq
  have hvar : (∑ ν : Fin (N + 1), w ν * (((ν : ℕ) : ℝ) - (N : ℝ) * p) ^ 2) = (N : ℝ) * p * q := by
    rw [Finset.sum_fin_eq_sum_range]
    trans (∑ x ∈ Finset.range (N + 1),
        (N.choose x : ℝ) * q ^ (N - x) * p ^ x * ((x : ℝ) - (N : ℝ) * p) ^ 2)
    · exact Finset.sum_congr rfl fun x hx ↦ by simp [w, Finset.mem_range.mp hx]
    · rcases N with _ | _ | M
      · omega
      · rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [zero_add, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero,
          Nat.sub_self, pow_one, pow_zero, one_mul, mul_one, Nat.cast_zero, zero_sub]
        rw [show q = 1 - p by linarith]
        ring
      · change (∑ ν ∈ Finset.range (M + 3),
            ((M + 2).choose ν : ℝ) * q ^ (M + 2 - ν) * p ^ ν *
              ((ν : ℝ) - ((M + 2 : ℕ) : ℝ) * p) ^ 2) =
          ((M + 2 : ℕ) : ℝ) * p * q
        have hexp : ∀ ν ∈ Finset.range (M + 3),
            ((M + 2).choose ν : ℝ) * q ^ (M + 2 - ν) * p ^ ν *
              ((ν : ℝ) - ((M + 2 : ℕ) : ℝ) * p) ^ 2 =
            ((M + 2).choose ν : ℝ) * q ^ (M + 2 - ν) * p ^ ν * ((ν : ℝ) * ((ν : ℝ) - 1)) +
              (1 - 2 * ((M + 2 : ℕ) : ℝ) * p) *
                (((M + 2).choose ν : ℝ) * q ^ (M + 2 - ν) * p ^ ν * (ν : ℝ)) +
              (((M + 2 : ℕ) : ℝ) * p) ^ 2 *
                (((M + 2).choose ν : ℝ) * q ^ (M + 2 - ν) * p ^ ν) := fun _ _ ↦ by ring
        rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, binomial_sum_quad M p q hpq,
          binomial_sum_linear (M + 1) p q hpq, binomial_sum_one (M + 2) p q hpq,
          show q = 1 - p by linarith]
        push_cast
        ring
  have hcs_sq :
      (∑ ν : Fin (N + 1), w ν * |((ν : ℕ) : ℝ) / (N : ℝ) - p|) ^ 2 ≤ 1 / (4 * (N : ℝ)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (N + 1)))
      (fun ν ↦ Real.sqrt (w ν)) (fun ν ↦ Real.sqrt (w ν) * |((ν : ℕ) : ℝ) / (N : ℝ) - p|)
    rw [show (∑ ν : Fin (N + 1),
          Real.sqrt (w ν) * (Real.sqrt (w ν) * |((ν : ℕ) : ℝ) / (N : ℝ) - p|)) =
        ∑ ν : Fin (N + 1), w ν * |((ν : ℕ) : ℝ) / (N : ℝ) - p| by
      refine Finset.sum_congr rfl fun ν _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw_nn ν)],
      show (∑ ν : Fin (N + 1), Real.sqrt (w ν) ^ 2) = 1 by
        simp_rw [Real.sq_sqrt (hw_nn _)]
        exact hw_sum, one_mul,
      show (∑ ν : Fin (N + 1), (Real.sqrt (w ν) * |((ν : ℕ) : ℝ) / (N : ℝ) - p|) ^ 2) =
        p * q / (N : ℝ) by
        simp_rw [mul_pow, Real.sq_sqrt (hw_nn _), sq_abs, show ∀ ν : Fin (N + 1),
          w ν * (((ν : ℕ) : ℝ) / (N : ℝ) - p) ^ 2 =
            (w ν * (((ν : ℕ) : ℝ) - (N : ℝ) * p) ^ 2) / (N : ℝ) ^ 2 from
          fun ν ↦ by field_simp [hN_pos.ne'], ← Finset.sum_div, hvar]
        field_simp [hN_pos.ne']] at hcs
    have hpq_le : p * q ≤ 1 / 4 := by
      rw [show q = 1 - p by linarith]
      nlinarith [sq_nonneg (2 * p - 1)]
    exact hcs.trans ((div_le_div_of_nonneg_right hpq_le hN_pos.le).trans_eq (by ring))
  have hrhs_sq : (1 / (2 * Real.sqrt (N : ℝ))) ^ 2 = 1 / (4 * (N : ℝ)) := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hN_pos.le]
    ring
  by_contra hlt
  push Not at hlt
  have : (1 / (2 * Real.sqrt (N : ℝ))) ^ 2 <
      (∑ ν : Fin (N + 1), w ν * |((ν : ℕ) : ℝ) / (N : ℝ) - p|) ^ 2 := by
    nlinarith [show 0 < 1 / (2 * Real.sqrt (N : ℝ)) by positivity]
  linarith

private theorem binomial_large_dev_right (n : ℕ) (ν : Fin (n + 2)) {a : ℝ}
    (ha_lo : 1 ≤ a) (ha_hi : a ≤ 5 / 4) (hν : 3 * (n + 1) ≤ 8 * (ν : ℕ)) :
    ‖regularCoeff n ν a‖ ≤ ((15116544 / 16777216 : ℝ) ^ ((1 : ℝ) / 8)) ^ (n + 1) := by
  set N : ℕ := n + 1
  let r : ℝ := (15116544 / 16777216 : ℝ) ^ ((1 : ℝ) / 8)
  have hq_abs : |(1 + a) / 2| ≤ 9 / 8 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hp_abs : |(1 - a) / 2| ≤ 1 / 8 := by rw [abs_of_nonpos (by linarith)]; linarith
  have hnorm_c : ‖regularCoeff n ν a‖ ≤
      (2 : ℝ) ^ N * (9 / 8 : ℝ) ^ (N - (ν : ℕ)) * (1 / 8 : ℝ) ^ (ν : ℕ) := by
    rw [regularCoeff_def]
    dsimp [N]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hch : ((n + 1).choose (ν : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      exact_mod_cast Nat.choose_le_two_pow (n + 1) (ν : ℕ)
    gcongr
  have hpow8 : ‖regularCoeff n ν a‖ ^ 8 ≤ (r ^ N) ^ 8 := by
    have hr8 : (r ^ N) ^ 8 = (15116544 / 16777216 : ℝ) ^ N := by
      have hb : r ^ (8 : ℕ) = (15116544 / 16777216 : ℝ) := by
        dsimp [r]
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [← pow_mul, mul_comm N 8, pow_mul, hb]
    rw [hr8]
    have hp1 : (9 / 8 : ℝ) ^ (8 * (N - (ν : ℕ))) ≤ (9 / 8 : ℝ) ^ (5 * N) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hp2 : (1 / 8 : ℝ) ^ (8 * (ν : ℕ)) ≤ (1 / 8 : ℝ) ^ (3 * N) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hν
    refine (pow_le_pow_left₀ (norm_nonneg _) hnorm_c 8).trans ?_
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm N 8,
      mul_comm (N - (ν : ℕ)) 8, mul_comm (ν : ℕ) 8]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hp1 (by positivity)) hp2
      (by positivity) (by positivity)).trans_eq ?_
    rw [pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    norm_num
  have hrN_nn : 0 ≤ r ^ N := pow_nonneg (Real.rpow_nonneg (by norm_num) _) N
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hrN_nn (by decide : 8 ≠ 0)).mp hpow8

private theorem binomial_large_dev_left (n : ℕ) (ν : Fin (n + 2)) {a : ℝ}
    (ha_lo : (-5 / 4 : ℝ) ≤ a) (ha_hi : a ≤ -1) (hrem : 3 * (n + 1) ≤ 8 * (n + 1 - (ν : ℕ))) :
    ‖regularCoeff n ν a‖ ≤ ((15116544 / 16777216 : ℝ) ^ ((1 : ℝ) / 8)) ^ (n + 1) := by
  let ν' : Fin (n + 2) := ⟨n + 1 - (ν : ℕ), by omega⟩
  rw [show regularCoeff n ν a = regularCoeff n ν' (-a) by
    rw [regularCoeff_def, regularCoeff_def]
    dsimp [ν']
    rw [Nat.choose_symm (Nat.le_of_lt_succ ν.isLt),
      show n + 1 - (n + 1 - (ν : ℕ)) = (ν : ℕ) by omega]
    push_cast
    ring]
  exact binomial_large_dev_right n ν' (by linarith) (by linarith) hrem

private theorem bernstein_abs_dev_sum_le (n : ℕ) {a MH η : ℝ}
    (ha_lo : -1 ≤ a) (ha_hi : a ≤ 1) (hMH : 0 ≤ MH) {f : Fin (n + 2) → ℂ}
    (hf : ∀ ν : Fin (n + 2),
      ‖f ν‖ ≤ 2 * MH * (|((ν : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - (1 - a) / 2| + η)) :
    ‖∑ ν : Fin (n + 2), regularCoeff n ν a * f ν‖ ≤
      MH / Real.sqrt ((n + 1 : ℕ) : ℝ) + 2 * MH * η := by
  set N : ℕ := n + 1
  let p : ℝ := (1 - a) / 2
  let q_b : ℝ := (1 + a) / 2
  have hp_nn : 0 ≤ p := by dsimp [p]; linarith
  have hq_nn : 0 ≤ q_b := by dsimp [q_b]; linarith
  have hpq : p + q_b = 1 := by dsimp [p, q_b]; ring
  let w : Fin (N + 1) → ℝ := fun ν ↦ (N.choose (ν : ℕ) : ℝ) * q_b ^ (N - (ν : ℕ)) * p ^ (ν : ℕ)
  have hw_nn : ∀ ν : Fin (N + 1), 0 ≤ w ν := fun ν ↦ by dsimp [w]; positivity
  have hw_sum : (∑ ν : Fin (N + 1), w ν) = 1 := by
    rw [Finset.sum_fin_eq_sum_range]
    trans (∑ x ∈ Finset.range (N + 1), (N.choose x : ℝ) * q_b ^ (N - x) * p ^ x)
    · exact Finset.sum_congr rfl fun x hx ↦ by simp [w, Finset.mem_range.mp hx]
    · exact binomial_sum_one N p q_b hpq
  refine (norm_sum_le _ _).trans ?_
  have hterm_le : ∑ ν : Fin (N + 1), ‖regularCoeff n ν a * f ν‖ ≤
      ∑ ν : Fin (N + 1), w ν * (2 * MH * (|((ν : ℕ) : ℝ) / (N : ℝ) - p| + η)) := by
    refine Finset.sum_le_sum fun ν _ ↦ ?_
    rw [show regularCoeff n ν a = ((w ν : ℝ) : ℂ) by
      rw [regularCoeff_def]; dsimp [w, p, q_b, N]; push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn ν)]
    exact mul_le_mul_of_nonneg_left (hf ν) (hw_nn ν)
  refine hterm_le.trans ?_
  rw [show (∑ ν : Fin (N + 1), w ν * (2 * MH * (|((ν : ℕ) : ℝ) / (N : ℝ) - p| + η))) =
      2 * MH * (∑ ν : Fin (N + 1), w ν * |((ν : ℕ) : ℝ) / (N : ℝ) - p|) +
        2 * MH * η * (∑ ν : Fin (N + 1), w ν) by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring, hw_sum]
  have hmul := mul_le_mul_of_nonneg_left
    (binomial_abs_dev_bound N (Nat.succ_pos n) hp_nn hq_nn hpq) (by positivity : 0 ≤ 2 * MH)
  linarith [show 2 * MH * (1 / (2 * Real.sqrt (N : ℝ))) = MH / Real.sqrt (N : ℝ) by ring]

private theorem bernstein_tail_sum_le (n : ℕ) {a MH r : ℝ} (hMH : 0 ≤ MH) (hr : 0 ≤ r)
    {P : Fin (n + 2) → Prop} {f : Fin (n + 2) → ℂ}
    (hf_zero : ∀ ν, ¬ P ν → f ν = 0) (hf_bound : ∀ ν, ‖f ν‖ ≤ (9 / 8 : ℝ) * MH)
    (hcoeff : ∀ ν, P ν → ‖regularCoeff n ν a‖ ≤ r ^ (n + 1)) :
    ‖∑ ν : Fin (n + 2), regularCoeff n ν a * f ν‖ ≤
      (9 / 8 : ℝ) * MH * (((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) := by
  refine ((norm_sum_le _ _).trans <| Finset.sum_le_sum
    (g := fun _ ↦ r ^ (n + 1) * ((9 / 8 : ℝ) * MH)) fun ν _ ↦ ?_).trans_eq ?_
  · by_cases hP : P ν
    · rw [norm_mul]
      exact mul_le_mul (hcoeff ν hP) (hf_bound ν) (norm_nonneg _) (pow_nonneg hr _)
    · rw [hf_zero ν hP, mul_zero, norm_zero]
      positivity
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-! ### 2. Negated-Halfline Branch Uniform Convergence -/

private lemma regularFreq_add_bounds {ε : ℕ → ℝ} (n : ℕ) (hε : 0 ≤ ε n) (ν : Fin (n + 2))
    (a a' : ℝ) :
    -(a' + regularFreq ε n ν) ≤
      -(a + a') + 2 * |((ν : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - (1 - a) / 2| + 2 * ε n ∧
    a' + regularFreq ε n ν ≤
      (a + a') + 2 * |((ν : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - (1 - a) / 2| := by
  set N : ℕ := n + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hν_le : ((ν : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ ν.isLt
  have hrem_nn : 0 ≤ (((N : ℕ) : ℝ) - ((ν : ℕ) : ℝ)) / (N : ℝ) :=
    div_nonneg (sub_nonneg.mpr hν_le) hN_pos.le
  have hrem_le1 : (((N : ℕ) : ℝ) - ((ν : ℕ) : ℝ)) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hN_pos]
    linarith [show (0 : ℝ) ≤ ((ν : ℕ) : ℝ) from Nat.cast_nonneg _]
  have hprod_nn : 0 ≤ 2 * ε n * ((((N : ℕ) : ℝ) - ((ν : ℕ) : ℝ)) / (N : ℝ)) := by positivity
  have hprod_le : 2 * ε n * ((((N : ℕ) : ℝ) - ((ν : ℕ) : ℝ)) / (N : ℝ)) ≤ 2 * ε n :=
    mul_le_of_le_one_right (by positivity) hrem_le1
  rw [regularFreq_def, show a' + (1 - 2 * ((((ν : ℕ) : ℝ) +
      ε n * (((N : ℕ) : ℝ) - ((ν : ℕ) : ℝ))) / ((N : ℕ) : ℝ))) =
      (a + a') - 2 * (((ν : ℕ) : ℝ) / (N : ℝ) - (1 - a) / 2) -
        2 * ε n * ((((N : ℕ) : ℝ) - ((ν : ℕ) : ℝ)) / (N : ℝ)) by field_simp [hN_pos.ne']; ring]
  exact ⟨by linarith [le_abs_self (((ν : ℕ) : ℝ) / (N : ℝ) - (1 - a) / 2), hprod_le],
    by linarith [neg_le_abs (((ν : ℕ) : ℝ) / (N : ℝ) - (1 - a) / 2), hprod_nn]⟩

private noncomputable def negBranch (Htilde : ℂ → ℂ) (t : ℝ) : ℂ :=
  if t < 0 then (t : ℂ) * Htilde (t : ℂ) else 0

private theorem neg_node_tail_tendstoUniformlyOn {Htilde : ℂ → ℂ}
    (hHtilde : Differentiable ℂ Htilde) {ι : Type*} {ε : ι → ℕ → ℝ}
    (hε_mem : ∀ i n, ε i n ∈ Ico (0 : ℝ) 1)
    (hε_unif : TendstoUniformlyOn (fun n i ↦ ε i n) (fun _ ↦ 0) atTop univ)
    {K : Set (ℝ × ℝ)} (hKA : K ⊆ supershiftDomain (Ioo (-9 / 8 : ℝ) (9 / 8))) (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n (q : ι × ℝ × ℝ) ↦
        ∑ ν : Fin (n + 2),
          regularCoeff n ν q.2.1 * negBranch Htilde (q.2.2 + regularFreq (ε q.1) n ν))
      (fun q ↦ negBranch Htilde (q.2.1 + q.2.2)) atTop (univ ×ˢ K) := by
  let F_lin : ℂ → ℂ := fun z ↦ z * Htilde z
  have hF_lin : Differentiable ℂ F_lin := differentiable_id.mul hHtilde
  obtain ⟨MH₀, hMH₀⟩ := isBounded_iff_forall_norm_le.mp
    ((isCompact_closedBall (0 : ℂ) 2).image hHtilde.continuous).isBounded
  let MH : ℝ := max MH₀ 1
  have hMH_pos : 0 < MH := zero_lt_one.trans_le (le_max_right MH₀ 1)
  have hHtilde_bound : ∀ t : ℝ, |t| ≤ 2 → ‖Htilde (t : ℂ)‖ ≤ MH := fun t ht ↦
    (hMH₀ (Htilde (t : ℂ)) ⟨(t : ℂ), by
      rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      exact ht, rfl⟩).trans (le_max_left MH₀ 1)
  let r : ℝ := (15116544 / 16777216 : ℝ) ^ ((1 : ℝ) / 8)
  have hr_nn : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr_lt1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have h_eps16 : ∀ᶠ n in atTop, ∀ i : ι, ε i n ≤ 1 / 16 := by
    filter_upwards [tendstoUniformlyOn_eps_mul_lt (fun i n ↦ (hε_mem i n).1) hε_unif
      zero_lt_one (by norm_num : (0 : ℝ) < 1 / 16)] with n hn i
    linarith [hn i]
  have h_eps_small := tendstoUniformlyOn_eps_mul_lt (fun i n ↦ (hε_mem i n).1) hε_unif
    (by positivity : 0 < 2 * MH) (by positivity : 0 < δ / 4)
  have h_sqrt : ∀ᶠ n in atTop, MH / Real.sqrt ((n + 1 : ℕ) : ℝ) < δ / 4 := by
    rw [Filter.eventually_atTop]
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((4 * MH / δ) ^ 2)
    refine ⟨M₀, fun n hn ↦ ?_⟩
    have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hN_pos)]
    have hsq : (4 * MH / δ) ^ 2 < (Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hN_pos.le]
      have : (M₀ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn.trans (Nat.le_succ n)
      linarith
    have hlt : 4 * MH / δ < Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      nlinarith [show 0 ≤ 4 * MH / δ by positivity, Real.sqrt_nonneg ((n + 1 : ℕ) : ℝ)]
    rw [div_lt_iff₀ hδ] at hlt
    linarith
  have h_tail_exp : ∀ᶠ n in atTop,
      (9 / 8 : ℝ) * MH * (((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) < δ / 2 := by
    have ht0 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * r ^ k) atTop (nhds 0) := by
      simpa [pow_one, add_mul, one_mul, add_zero] using
        (tendsto_self_mul_const_pow_of_lt_one hr_nn hr_lt1).add
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1)
    have ht1 : Tendsto (fun n : ℕ ↦ (9 / 8 : ℝ) * MH * (((n + 2 : ℕ) : ℝ) * r ^ (n + 1)))
        atTop (nhds 0) := by
      simpa [mul_zero] using ((ht0.comp (tendsto_add_atTop_nat 1)).const_mul
        ((9 / 8 : ℝ) * MH)).congr fun n ↦ by
          simp only [Function.comp_apply, Nat.cast_add, pow_succ]
          ring
    exact (tendsto_order.mp ht1).2 (δ / 2) (half_pos hδ)
  have hlin_unif := Metric.tendstoUniformlyOn_iff.mp
    (entire_restriction_regular_tcsp_uniform hε_mem hε_unif hF_lin hK) (δ / 2) (half_pos hδ)
  filter_upwards [h_eps16, h_eps_small, h_sqrt, h_tail_exp, hlin_unif] with
    n hn_eps16 hn_eps_small hn_sqrt hn_tail hn_lin q hq
  rw [dist_eq_norm, norm_sub_rev]
  let i : ι := q.1
  let a : ℝ := q.2.1
  let a' : ℝ := q.2.2
  have hε_nn : 0 ≤ ε i n := (hε_mem i n).1
  have hdom := hKA hq.2
  rw [mem_supershiftDomain_iff] at hdom
  have ha'_lo : (-1 / 8 : ℝ) < a' := by linarith [(hdom.2.1 (-1) (by norm_num)).1]
  have ha'_hi : a' < 1 / 8 := by linarith [(hdom.2.1 1 (by norm_num)).2]
  have haa'_lo : (-9 / 8 : ℝ) < a + a' := hdom.2.2.1
  have haa'_hi : a + a' < 9 / 8 := hdom.2.2.2
  set N : ℕ := n + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hx_abs_le : ∀ ν : Fin (N + 1), |a' + regularFreq (ε i) n ν| ≤ 9 / 8 := fun ν ↦ by
    have hm := hdom.2.1 _ (regularFreq_mem_Icc (hε_mem i) n ν)
    exact abs_le.mpr ⟨by linarith [hm.1], hm.2.le⟩
  rcases le_or_gt 0 (a + a') with haa'_nn | haa'_neg
  · rw [show negBranch Htilde (q.2.1 + q.2.2) = 0 from
      ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr haa'_nn h), sub_zero]
    by_cases ha_le1 : a ≤ 1
    · refine (bernstein_abs_dev_sum_le n (by linarith) ha_le1 hMH_pos.le (η := ε i n)
        fun ν ↦ ?_).trans_lt (by dsimp [N] at hn_sqrt; linarith [hn_sqrt, hn_eps_small i])
      dsimp [negBranch]
      split_ifs with hx
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx]
        have hneg_x : -(a' + regularFreq (ε i) n ν) ≤
            2 * |((ν : ℕ) : ℝ) / (N : ℝ) - (1 - a) / 2| + 2 * ε i n := by
          linarith [(regularFreq_add_bounds n hε_nn ν a a').1]
        exact (mul_le_mul hneg_x (hHtilde_bound _ ((hx_abs_le ν).trans (by norm_num)))
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      · rw [norm_zero]
        positivity
    · push Not at ha_le1
      refine (bernstein_tail_sum_le n hMH_pos.le hr_nn
        (P := fun ν ↦ a' + regularFreq (ε i) n ν < 0)
        (fun ν hx ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hx h))
        (fun ν ↦ by
          split_ifs with hx
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hx_abs_le ν) (hHtilde_bound _ ((hx_abs_le ν).trans (by norm_num)))
              (norm_nonneg _) (by norm_num)
          · rw [norm_zero]; positivity)
        fun ν hx ↦ ?_).trans_lt (hn_tail.trans (half_lt_self hδ))
      have hfreq_lt : regularFreq (ε i) n ν < 1 / 8 := by linarith
      rw [regularFreq_def] at hfreq_lt
      have hν_le : ((ν : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ ν.isLt
      have hν_gt : 3 * (N : ℝ) < 8 * ((ν : ℕ) : ℝ) := by
        have hfrac : (7 / 16 : ℝ) <
            (((ν : ℕ) : ℝ) + ε i n * ((N : ℝ) - ((ν : ℕ) : ℝ))) / (N : ℝ) := by linarith
        rw [lt_div_iff₀ hN_pos] at hfrac
        nlinarith [hn_eps16 i]
      exact binomial_large_dev_right n ν ha_le1.le (by linarith) (by exact_mod_cast hν_gt.le)
  · let gPos : ℝ → ℂ := fun t ↦ if 0 < t then (t : ℂ) * Htilde (t : ℂ) else 0
    have hgNeg_eq : ∀ t : ℝ, negBranch Htilde t = F_lin (t : ℂ) - gPos t := fun t ↦ by
      dsimp [negBranch, gPos, F_lin]
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · simp [hlt, not_lt.mpr hlt.le]
      · simp
      · simp [hgt, not_lt.mpr hgt.le]
    have hgPos_sum_lt :
        ‖∑ ν : Fin (N + 1), regularCoeff n ν a * gPos (a' + regularFreq (ε i) n ν)‖ < δ / 2 := by
      by_cases ha_ge_neg1 : -1 ≤ a
      · refine (bernstein_abs_dev_sum_le n ha_ge_neg1 (by linarith) hMH_pos.le (η := 0)
          fun ν ↦ ?_).trans_lt (by dsimp [N] at hn_sqrt; simp only [mul_zero, add_zero]; linarith)
        dsimp [gPos]
        split_ifs with hx
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, add_zero]
          have hpos_x : a' + regularFreq (ε i) n ν ≤
              2 * |((ν : ℕ) : ℝ) / (N : ℝ) - (1 - a) / 2| := by
            linarith [haa'_neg, (regularFreq_add_bounds n hε_nn ν a a').2]
          exact (mul_le_mul hpos_x (hHtilde_bound _ ((hx_abs_le ν).trans (by norm_num)))
            (norm_nonneg _) (by positivity)).trans_eq (by ring)
        · rw [norm_zero]
          positivity
      · push Not at ha_ge_neg1
        refine (bernstein_tail_sum_le n hMH_pos.le hr_nn
          (P := fun ν ↦ 0 < a' + regularFreq (ε i) n ν)
          (fun ν hx ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hx h))
          (fun ν ↦ by
            split_ifs with hx
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (hx_abs_le ν) (hHtilde_bound _ ((hx_abs_le ν).trans (by norm_num)))
                (norm_nonneg _) (by norm_num)
            · rw [norm_zero]; positivity)
          fun ν hx ↦ ?_).trans_lt hn_tail
        have hfreq_gt : (-1 / 8 : ℝ) < regularFreq (ε i) n ν := by linarith
        rw [regularFreq_def] at hfreq_gt
        have hν_le : ((ν : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ ν.isLt
        have hrem_gt : 3 * (N : ℝ) < 8 * ((N : ℝ) - ((ν : ℕ) : ℝ)) := by
          have hfrac : (((ν : ℕ) : ℝ) + ε i n * ((N : ℝ) - ((ν : ℕ) : ℝ))) / (N : ℝ) <
              9 / 16 := by linarith
          rw [div_lt_iff₀ hN_pos] at hfrac
          nlinarith
        have hrem_nat : 3 * (n + 1) ≤ 8 * (n + 1 - (ν : ℕ)) := by
          have : ((3 * (n + 1) : ℕ) : ℝ) ≤ ((8 * (n + 1 - (ν : ℕ)) : ℕ) : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt_succ ν.isLt)]
            dsimp [N] at hrem_gt
            push_cast at hrem_gt ⊢
            linarith
          exact Nat.cast_le.mp this
        exact binomial_large_dev_left n ν (by linarith) ha_ge_neg1.le hrem_nat
    have hlin_q := hn_lin q hq
    rw [dist_eq_norm, norm_sub_rev] at hlin_q
    rw [show (∑ ν : Fin (n + 2),
          regularCoeff n ν q.2.1 * negBranch Htilde (q.2.2 + regularFreq (ε q.1) n ν)) -
          negBranch Htilde (q.2.1 + q.2.2) =
        ((∑ ν : Fin (n + 2),
            regularCoeff n ν q.2.1 * F_lin ((q.2.2 + regularFreq (ε q.1) n ν : ℝ) : ℂ)) -
          F_lin ((q.2.1 + q.2.2 : ℝ) : ℂ)) -
        (∑ ν : Fin (N + 1), regularCoeff n ν a * gPos (a' + regularFreq (ε i) n ν)) by
      simp_rw [hgNeg_eq, mul_sub, Finset.sum_sub_distrib]
      dsimp [gPos]
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr haa'_neg.le h)]
      dsimp [i, a, a', N]
      ring]
    exact (norm_sub_le _ _).trans_lt ((add_lt_add hlin_q hgPos_sum_lt).trans_eq (add_halves δ))

/-! ### 3. Piecewise-Entire Regular Supershifts (Theorem 2.8, Part 1) -/

/-- Any piecewise-entire function obtained by gluing two entire functions $G^-, G^+$ at $1/2$
with $G^-(1/2) = G^+(1/2)$ defines a regular $\mathbb{C}$-supershift $a \mapsto g((1+a)/2)$ on
$(-9/8, 9/8)$. -/
theorem piecewise_entire_isRegularSupershift_Ioo.{u} {Gm Gp : ℂ → ℂ}
    (hGm : Differentiable ℂ Gm) (hGp : Differentiable ℂ Gp) (heq : Gm (1 / 2) = Gp (1 / 2)) :
    IsRegularSupershift.{u} (Ioo (-9 / 8 : ℝ) (9 / 8))
      (fun a : ℝ ↦ if (1 + a) / 2 < 1 / 2 then Gm (((1 + a) / 2 : ℝ) : ℂ)
        else Gp (((1 + a) / 2 : ℝ) : ℂ)) := by
  let D : ℂ → ℂ := fun z ↦ Gm z - Gp z
  have hH : Differentiable ℂ (fun z ↦ -(1 / 2 : ℂ) * dslope D (1 / 2) z) :=
    (differentiableOn_univ.mp ((Complex.differentiableOn_dslope
      (isOpen_univ.mem_nhds (mem_univ (1 / 2 : ℂ)))).mpr
      (hGm.sub hGp).differentiableOn)).const_mul _
  let H : ℂ → ℂ := fun z ↦ -(1 / 2 : ℂ) * dslope D (1 / 2) z
  have hfactor : ∀ z : ℂ, Gm z - Gp z = 2 * (1 / 2 - z) * H z := fun z ↦ by
    by_cases hz : z = 1 / 2
    · subst hz; rw [sub_eq_zero.mpr heq]; ring
    · dsimp [H]
      rw [dslope_of_ne D hz, slope_def_field, show D (1 / 2) = 0 from sub_eq_zero.mpr heq,
        sub_zero]
      dsimp [D]
      have hne : z - 1 / 2 ≠ 0 := sub_ne_zero.mpr hz
      have h1 : (2 * (1 / 2 - z)) * (-(1 / 2 : ℂ) * ((Gm z - Gp z) / (z - 1 / 2))) =
          ((Gm z - Gp z) * (z - 1 / 2)) / (z - 1 / 2) := by ring
      rw [h1, mul_div_cancel_right₀ _ hne]
  let F₁ : ℂ → ℂ := fun z ↦ (Gm ((1 + z) / 2) + Gp ((1 + z) / 2)) / 2
  let Htilde : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * H ((1 + z) / 2)
  have hdecomp : (fun a : ℝ ↦ if (1 + a) / 2 < 1 / 2 then Gm (((1 + a) / 2 : ℝ) : ℂ)
        else Gp (((1 + a) / 2 : ℝ) : ℂ)) =
      fun a : ℝ ↦ F₁ (a : ℂ) + ((a : ℂ) * Htilde (a : ℂ) + (-2 : ℂ) * negBranch Htilde a) := by
    ext a
    dsimp [F₁, Htilde, negBranch]
    have hfac := hfactor (((1 + a) / 2 : ℝ) : ℂ)
    split_ifs with ha ha2 ha2
    · push_cast at hfac ⊢; linear_combination (1 / 2 : ℂ) * hfac
    · linarith
    · linarith
    · push_cast at hfac ⊢; linear_combination -(1 / 2 : ℂ) * hfac
  rw [hdecomp]
  have hlen : ∃ x ∈ Ioo (-9 / 8 : ℝ) (9 / 8), ∃ y ∈ Ioo (-9 / 8 : ℝ) (9 / 8), 2 < y - x :=
    ⟨(-17 / 16 : ℝ), by norm_num, 17 / 16, by norm_num, by norm_num⟩
  have hHt : Differentiable ℂ Htilde := by dsimp [Htilde]; fun_prop
  have hneg_cont : Continuous (negBranch Htilde) :=
    Continuous.if (fun t ht ↦ by
      have ht0 : t = 0 := by
        rw [show {x : ℝ | x < 0} = Iio 0 from rfl, frontier_Iio, mem_singleton_iff] at ht
        exact ht
      subst ht0
      dsimp [negBranch]
      simp)
      (Complex.continuous_ofReal.mul (hHt.continuous.comp Complex.continuous_ofReal))
      continuous_const
  refine (entire_restriction_isRegularSupershift.{u} (F := F₁) isOpen_Ioo ordConnected_Ioo hlen
      (by dsimp [F₁]; fun_prop)).add
    ((entire_restriction_isRegularSupershift.{u} isOpen_Ioo ordConnected_Ioo hlen
      (differentiable_id.mul hHt)).add
      (isRegularSupershift_of_tcsp_uniform.{u} isOpen_Ioo ordConnected_Ioo hlen
        (continuous_const.mul hneg_cont :
          Continuous fun a ↦ (-2 : ℂ) * negBranch Htilde a).continuousOn
        fun {ι} {ε} hε_mem hε_unif K hKA hK ↦ by
          have h := Metric.tendstoUniformlyOn_iff.mp
            (neg_node_tail_tendstoUniformlyOn hHt hε_mem hε_unif hKA hK)
          rw [Metric.tendstoUniformlyOn_iff]
          intro δ hδ
          filter_upwards [h (δ / 2) (half_pos hδ)] with n hn q hq
          have hnq := hn q hq
          rw [dist_eq_norm] at hnq ⊢
          simp only [Pi.mul_apply]
          rw [show (-2 : ℂ) * negBranch Htilde (q.2.1 + q.2.2) -
              ∑ ν : Fin (n + 2), regularCoeff n ν q.2.1 *
                ((-2 : ℂ) * negBranch Htilde (q.2.2 + regularFreq (ε q.1) n ν)) =
              (-2 : ℂ) * (negBranch Htilde (q.2.1 + q.2.2) -
                ∑ ν : Fin (n + 2), regularCoeff n ν q.2.1 *
                  negBranch Htilde (q.2.2 + regularFreq (ε q.1) n ν)) by
            simp_rw [← mul_left_comm (-2 : ℂ), ← Finset.mul_sum]; ring, norm_mul]
          have h2 : ‖(-2 : ℂ)‖ = 2 := by simp
          rw [h2]
          linarith))

/-- **Theorem 2.8 (`\label{sect2new-thm2}`, part 1)**: let $G^-, G^+ : \mathbb{C} \to \mathbb{C}$ be
entire functions satisfying $G^-(1/2) = G^+(1/2)$ and $(G^-)'(1/2) \ne (G^+)'(1/2)$, and define
$g(b) = G^-(b)$ for $b < 1/2$ and $g(b) = G^+(b)$ for $b \ge 1/2$. Then there exists
$\rho_0 > 0$ (specifically $\rho_0 = 1/8$) such that on $A_0 = (-1 - \rho_0, 1 + \rho_0)$, the
function $\psi_0(a) = g((1 + a)/2)$ is a regular $\mathbb{C}$-supershift that is not
differentiable at $0 \in A_0$. -/
theorem piecewise_entire_isRegularSupershift.{u} {Gm Gp : ℂ → ℂ}
    (hGm : Differentiable ℂ Gm) (hGp : Differentiable ℂ Gp)
    (heq : Gm (1 / 2) = Gp (1 / 2)) (hderiv : deriv Gm (1 / 2) ≠ deriv Gp (1 / 2)) :
    let g : ℝ → ℂ := fun b ↦ if b < 1 / 2 then Gm b else Gp b
    ∃ ρ₀ > 0,
      let A₀ := Ioo (-1 - ρ₀) (1 + ρ₀)
      IsRegularSupershift.{u} A₀ (fun a ↦ g ((1 + a) / 2)) ∧
      ¬ DifferentiableAt ℝ (fun a ↦ g ((1 + a) / 2)) 0 := by
  intro g
  refine ⟨1 / 8, by norm_num, ?_⟩
  rw [show Ioo (-1 - (1 / 8 : ℝ)) (1 + 1 / 8) = Ioo (-9 / 8 : ℝ) (9 / 8) by norm_num]
  refine ⟨piecewise_entire_isRegularSupershift_Ioo.{u} hGm hGp heq, fun hdiff ↦ ?_⟩
  let ψ₀ : ℝ → ℂ := fun a ↦ g ((1 + a) / 2)
  have hlin : HasDerivAt (fun a : ℝ ↦ (((1 + a) / 2 : ℝ) : ℂ)) (1 / 2 : ℂ) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).div_const (2 : ℝ)).ofReal_comp
  have hGp0 : HasDerivAt Gp (deriv Gp (1 / 2)) (((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) := by
    convert (hGp (1 / 2)).hasDerivAt using 2
    norm_num
  have hGm0 : HasDerivAt Gm (deriv Gm (1 / 2)) (((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) := by
    convert (hGm (1 / 2)).hasDerivAt using 2
    norm_num
  have hd_right : HasDerivWithinAt ψ₀ (deriv Gp (1 / 2) * (1 / 2 : ℂ)) (Ici 0) 0 := by
    have hφp : HasDerivAt (fun a : ℝ ↦ Gp (((1 + a) / 2 : ℝ) : ℂ))
        (deriv Gp (1 / 2) * (1 / 2 : ℂ)) 0 := by
      simpa [Function.comp_def, mul_comm] using
        HasDerivAt.scomp (0 : ℝ) (h := fun a : ℝ ↦ (((1 + a) / 2 : ℝ) : ℂ)) hGp0 hlin
    exact hφp.hasDerivWithinAt.congr
      (fun a ha ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith [mem_Ici.mp ha]))
      (ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith))
  have hd_left : HasDerivWithinAt ψ₀ (deriv Gm (1 / 2) * (1 / 2 : ℂ)) (Iio 0) 0 := by
    have hφm : HasDerivAt (fun a : ℝ ↦ Gm (((1 + a) / 2 : ℝ) : ℂ))
        (deriv Gm (1 / 2) * (1 / 2 : ℂ)) 0 := by
      simpa [Function.comp_def, mul_comm] using
        HasDerivAt.scomp (0 : ℝ) (h := fun a : ℝ ↦ (((1 + a) / 2 : ℝ) : ℂ)) hGm0 hlin
    exact hφm.hasDerivWithinAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun a ha ↦
        ite_eq_left_iff.mpr fun h ↦ False.elim (by linarith [mem_Iio.mp ha]))
      (by
        dsimp [ψ₀, g]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith)]
        convert heq.symm using 2 <;> norm_num)
  have heqp := (uniqueDiffWithinAt_Ici 0).eq_deriv _ hd_right hdiff.hasDerivAt.hasDerivWithinAt
  have heqm := (uniqueDiffWithinAt_Iio 0).eq_deriv _ hd_left hdiff.hasDerivAt.hasDerivWithinAt
  exact hderiv (mul_right_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) (heqm.trans heqp.symm))

/-- The piecewise-entire regular $\mathbb{C}$-supershift $\psi_0$ of
`piecewise_entire_isRegularSupershift` is not real-analytic on $(-9/8, 9/8)$. -/
theorem piecewise_entire_not_analyticOnNhd.{u} {Gm Gp : ℂ → ℂ}
    (hGm : Differentiable ℂ Gm) (hGp : Differentiable ℂ Gp)
    (heq : Gm (1 / 2) = Gp (1 / 2)) (hderiv : deriv Gm (1 / 2) ≠ deriv Gp (1 / 2)) :
    let g : ℝ → ℂ := fun b ↦ if b < 1 / 2 then Gm b else Gp b
    ∃ ρ₀ > 0,
      let A₀ := Ioo (-1 - ρ₀) (1 + ρ₀)
      IsRegularSupershift.{u} A₀ (fun a ↦ g ((1 + a) / 2)) ∧
      ¬ AnalyticOnNhd ℝ (fun a ↦ g ((1 + a) / 2)) A₀ := by
  intro g
  obtain ⟨ρ₀, hρ₀, hreg, hndiff⟩ := piecewise_entire_isRegularSupershift.{u} hGm hGp heq hderiv
  refine ⟨ρ₀, hρ₀, hreg, fun han ↦ hndiff ?_⟩
  exact (han 0 ⟨by linarith, by linarith⟩).differentiableAt

end Papers.arxiv_2312_05089
