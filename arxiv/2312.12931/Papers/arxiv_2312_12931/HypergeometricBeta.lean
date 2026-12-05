module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Moucha, "Spectral synthesis of the
   invariant Laplacian and complexified spherical harmonics", arXiv:2312.12931,
   https://arxiv.org/abs/2312.12931, DOI: https://doi.org/10.4064/sm240507-14-1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Probability.Distributions.Beta

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Hypergeometric Parameter-Shift Formula and Euler Beta Toolbox

Formalization of Section 8.1 of Annika Moucha, *Spectral synthesis of
the invariant Laplacian and complexified spherical harmonics* (`arXiv:2312.12931`):

1. **Hypergeometric parameter cancellation & positive-integer shift reduction**:
   `generalizedCoeff_snoc_cancel`, `generalized_snoc_cancel`, `\label{eq:Fpqshift}`
   (`terminatingGeneralized_snoc_add_nat_shift`, `generalized_snoc_add_nat_shift`, and witness
   `not_shift_formula_without_z_pow`).
2. **Euler Beta function toolbox**: `\label{eq:BetaAsGamma}` (`complexBeta_eq_gamma_div`),
   `\label{eq:BetaBinomial}` (`betaIntegral_nat_choose_inv`, `integral_nat_choose_inv`,
   `complexBeta_nat_choose_inv`), and `\label{eq:Duplication}` (`complexBeta_duplication_change`,
   `real_betaIntegral_eq_two_mul_integral_sq`).

## Main declarations

* `Papers.arxiv_2312_12931.generalizedCoeff_snoc_cancel`,
  `Papers.arxiv_2312_12931.generalized_snoc_cancel`,
  `Papers.arxiv_2312_12931.terminatingGeneralized_snoc_add_nat_shift`,
  `Papers.arxiv_2312_12931.generalized_snoc_add_nat_shift`,
  `Papers.arxiv_2312_12931.not_shift_formula_without_z_pow`,
  `Papers.arxiv_2312_12931.complexBeta_eq_gamma_div`,
  `Papers.arxiv_2312_12931.betaIntegral_nat_choose_inv`,
  `Papers.arxiv_2312_12931.integral_nat_choose_inv`,
  `Papers.arxiv_2312_12931.complexBeta_nat_choose_inv`,
  `Papers.arxiv_2312_12931.complexBeta_duplication_change`,
  `Papers.arxiv_2312_12931.real_betaIntegral_eq_two_mul_integral_sq`.

## Source correspondence & errata

* `SchauderBasesSphericalHarmonics17Dec.tex`:
  `\label{eq:Fpqshift}` (`l.1577`) omits `z^j` (witnessed by `not_shift_formula_without_z_pow`
  at `z = 0`); `\label{eq:BetaBinomial}` (`l.1589`) carries the standing domain condition `k ≤ n`.
-/

public section

namespace Papers.arxiv_2312_12931

open Finset MeasureTheory Polynomial
open scoped Nat

/-! ### 1. Hypergeometric Parameter Cancellation and Positive-Integer Shift Reduction -/

section HypergeometricShift

private lemma factorial_cast_ne_zero {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero

private lemma ascPochhammer_eval_ne_zero_of_forall {K : Type*} [Field K] {c : K} (n : ℕ)
    (hc : ∀ k < n, c + k ≠ 0) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, hk, hkc⟩
  exact hc k hk (by linear_combination hkc)

private lemma choose_mul_descFactorial_eq_factorial {n k : ℕ} (hk : k ≤ n) :
    n.descFactorial k * (n - k)! = n ! := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (k !)]
  exact Nat.choose_mul_factorial_mul_factorial hk

private lemma ascPochhammer_eval_add_natCast {R : Type*} [CommRing R] (c : R) (n k : ℕ) :
    (ascPochhammer R n).eval (c + (k : R)) =
      ∑ j ∈ range (n + 1), (n.choose j : R) * (k.descFactorial j : R) *
        (ascPochhammer R (n - j)).eval (c + j) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    have hsplit : ∀ j : ℕ, (c + (k : R)) * (k.descFactorial j : R) =
        (c + (j : R)) * (k.descFactorial j : R) + (k.descFactorial (j + 1) : R) := by
      intro j
      by_cases hkj : k < j
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hkj,
          Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_lt hkj)]; simp
      · have hsub : ((k - j : ℕ) : R) + (j : R) = (k : R) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel (Nat.le_of_not_lt hkj)]
        have hdesc : ((k - j : ℕ) : R) * (k.descFactorial j : R) =
            (k.descFactorial (j + 1) : R) := by rw [← Nat.cast_mul, Nat.descFactorial_succ]
        calc (c + (k : R)) * (k.descFactorial j : R)
            = (c + (((k - j : ℕ) : R) + (j : R))) * (k.descFactorial j : R) := by rw [hsub]
          _ = (c + (j : R)) * (k.descFactorial j : R) +
                (k.descFactorial (j + 1) : R) := by rw [← hdesc]; ring
    rw [Hypergeometric.ascPochhammer_eval_succ_left,
      show c + (k : R) + 1 = (c + 1) + (k : R) by ring, ih (c + 1), mul_sum]
    have hterm : ∀ j ∈ range (n + 1),
        (c + (k : R)) * ((n.choose j : R) * (k.descFactorial j : R) *
          (ascPochhammer R (n - j)).eval (c + 1 + j)) =
          (n.choose j : R) * (k.descFactorial j : R) *
            (ascPochhammer R (n + 1 - j)).eval (c + j) +
          (n.choose j : R) * (k.descFactorial (j + 1) : R) *
            (ascPochhammer R (n + 1 - (j + 1))).eval (c + ((j + 1 : ℕ) : R)) := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [show n + 1 - j = n - j + 1 by omega, Hypergeometric.ascPochhammer_eval_succ_left,
        Nat.add_sub_add_right, show c + 1 + (j : R) = c + (j : R) + 1 by ring,
        show c + ((j + 1 : ℕ) : R) = c + (j : R) + 1 by push_cast; ring]
      calc (c + (k : R)) * ((n.choose j : R) * (k.descFactorial j : R) *
              (ascPochhammer R (n - j)).eval (c + (j : R) + 1))
          = (n.choose j : R) * (ascPochhammer R (n - j)).eval (c + (j : R) + 1) *
              ((c + (k : R)) * (k.descFactorial j : R)) := by ring
        _ = (n.choose j : R) * (ascPochhammer R (n - j)).eval (c + (j : R) + 1) *
              ((c + (j : R)) * (k.descFactorial j : R) + (k.descFactorial (j + 1) : R)) := by
            rw [hsplit j]
        _ = _ := by ring
    rw [sum_congr rfl hterm, sum_add_distrib,
      sum_range_succ' (fun j ↦ (n.choose j : R) * (k.descFactorial j : R) *
        (ascPochhammer R (n + 1 - j)).eval (c + j)) n,
      sum_range_succ (fun j ↦ (n.choose j : R) * (k.descFactorial (j + 1) : R) *
        (ascPochhammer R (n + 1 - (j + 1))).eval (c + ((j + 1 : ℕ) : R))) n,
      sum_range_succ' (fun j ↦ ((n + 1).choose j : R) * (k.descFactorial j : R) *
        (ascPochhammer R (n + 1 - j)).eval (c + j)) (n + 1),
      sum_range_succ (fun j ↦ ((n + 1).choose (j + 1) : R) * (k.descFactorial (j + 1) : R) *
        (ascPochhammer R (n + 1 - (j + 1))).eval (c + ((j + 1 : ℕ) : R))) n]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
      Nat.descFactorial_zero, ascPochhammer_zero, eval_one, Nat.cast_one, mul_one, one_mul,
      Nat.cast_zero, add_zero]
    have hch : ∀ j : ℕ, ((n + 1).choose (j + 1) : R) =
        (n.choose j : R) + (n.choose (j + 1) : R) := fun j ↦ by
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.cast_add]
    have hmid :
        (∑ j ∈ range n, (n.choose (j + 1) : R) * (k.descFactorial (j + 1) : R) *
          (ascPochhammer R (n + 1 - (j + 1))).eval (c + ((j + 1 : ℕ) : R))) +
        (∑ j ∈ range n, (n.choose j : R) * (k.descFactorial (j + 1) : R) *
          (ascPochhammer R (n + 1 - (j + 1))).eval (c + ((j + 1 : ℕ) : R))) =
        ∑ j ∈ range n, ((n + 1).choose (j + 1) : R) * (k.descFactorial (j + 1) : R) *
          (ascPochhammer R (n + 1 - (j + 1))).eval (c + ((j + 1 : ℕ) : R)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [hch j]; ring
    linear_combination hmid

/-- Equal upper and lower parameters cancel in `Hypergeometric.generalizedCoeff` whenever
`(c)_k ≠ 0`. -/
theorem generalizedCoeff_snoc_cancel {K : Type*} [Field K] {p q : ℕ}
    (a : Fin p → K) (b : Fin q → K) (c z : K) (k : ℕ)
    (hc : (ascPochhammer K k).eval c ≠ 0) :
    Hypergeometric.generalizedCoeff (Fin.snoc a c) (Fin.snoc b c) z k =
      Hypergeometric.generalizedCoeff a b z k := by
  simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last]
  field_simp [hc]

/-- Equal upper and lower parameters cancel in `Hypergeometric.generalized` whenever `c + k ≠ 0`
for all `k : ℕ`. -/
theorem generalized_snoc_cancel {K : Type*} [Field K] [TopologicalSpace K] {p q : ℕ}
    (a : Fin p → K) (b : Fin q → K) (c z : K) (hc : ∀ k : ℕ, c + k ≠ 0) :
    Hypergeometric.generalized (Fin.snoc a c) (Fin.snoc b c) z =
      Hypergeometric.generalized a b z := by
  rw [Hypergeometric.generalized_def, Hypergeometric.generalized_def]
  exact tsum_congr fun k ↦ generalizedCoeff_snoc_cancel a b c z k
    (ascPochhammer_eval_ne_zero_of_forall k fun j _ ↦ hc j)

private lemma shift_term_recombine {K : Type*} [Field K] [CharZero K]
    {p q : ℕ} (n : ℕ) (a : Fin p → K) (b : Fin q → K) (c z : K)
    (hcn : (ascPochhammer K n).eval c ≠ 0) {k j : ℕ} (hjn : j ≤ n) (hjk : j ≤ k)
    (hbk : (∏ r : Fin q, (ascPochhammer K k).eval (b r)) ≠ 0) :
    (n.choose j : K) *
        ((∏ i : Fin p, (ascPochhammer K j).eval (a i)) /
          ((∏ r : Fin q, (ascPochhammer K j).eval (b r)) * (ascPochhammer K j).eval c)) *
        z ^ j * Hypergeometric.generalizedCoeff (fun i ↦ a i + j) (fun r ↦ b r + j) z (k - j) =
      Hypergeometric.generalizedCoeff a b z k *
        ((n.choose j : K) * (k.descFactorial j : K) *
          (ascPochhammer K (n - j)).eval (c + j) / (ascPochhammer K n).eval c) := by
  have ha_prod : (∏ i : Fin p, (ascPochhammer K j).eval (a i)) *
      (∏ i : Fin p, (ascPochhammer K (k - j)).eval (a i + j)) =
      ∏ i : Fin p, (ascPochhammer K k).eval (a i) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [← Nat.add_sub_of_le hjk, Hypergeometric.ascPochhammer_eval_add]
  have hb_prod : (∏ r : Fin q, (ascPochhammer K j).eval (b r)) *
      (∏ r : Fin q, (ascPochhammer K (k - j)).eval (b r + j)) =
      ∏ r : Fin q, (ascPochhammer K k).eval (b r) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun r _ ↦ ?_
    conv_rhs => rw [← Nat.add_sub_of_le hjk, Hypergeometric.ascPochhammer_eval_add]
  have hbj_ne : (∏ r : Fin q, (ascPochhammer K j).eval (b r)) ≠ 0 :=
    left_ne_zero_of_mul (hb_prod ▸ hbk)
  have hbkj_ne : (∏ r : Fin q, (ascPochhammer K (k - j)).eval (b r + j)) ≠ 0 :=
    right_ne_zero_of_mul (hb_prod ▸ hbk)
  have hcj_ne : (ascPochhammer K j).eval c ≠ 0 :=
    Hypergeometric.ascPochhammer_eval_ne_zero_of_le hjn hcn
  have hc_split : (ascPochhammer K j).eval c * (ascPochhammer K (n - j)).eval (c + j) =
      (ascPochhammer K n).eval c := by
    conv_rhs => rw [← Nat.add_sub_of_le hjn, Hypergeometric.ascPochhammer_eval_add]
  have hdesc : (k.descFactorial j : K) * ((k - j)! : K) = (k ! : K) := by
    exact_mod_cast choose_mul_descFactorial_eq_factorial hjk
  have hz_pow : z ^ j * z ^ (k - j) = z ^ k := by rw [← pow_add, Nat.add_sub_of_le hjk]
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def]
  field_simp [hbj_ne, hbkj_ne, hcj_ne, hcn, factorial_cast_ne_zero k,
    factorial_cast_ne_zero (k - j), hbk]
  rw [← ha_prod, ← hb_prod, ← hc_split, ← hdesc, ← hz_pow]; ring

/-- **Positive-integer shift cancellation** for terminating generalized
hypergeometric sums `Hypergeometric.terminatingGeneralized`: when `a i₀ = -(M : K)` and
`c + k ≠ 0` for all `k < max n M`, incrementing `c` to `c + n` reduces `ₚ₊₁F_{q+1}` to a
binomial sum of shifted `ₚF_q` polynomials weighted by `z ^ j`. -/
theorem terminatingGeneralized_snoc_add_nat_shift {K : Type*} [Field K] [CharZero K]
    {p q M : ℕ} (n : ℕ) {a : Fin p → K} (b : Fin q → K) (c z : K) {i₀ : Fin p}
    (ha : a i₀ = -(M : K)) (hc : ∀ k < max n M, c + k ≠ 0) :
    Hypergeometric.terminatingGeneralized M (Fin.snoc a (c + n)) (Fin.snoc b c) z =
      ∑ j ∈ range (n + 1), (n.choose j : K) *
        ((∏ i : Fin p, (ascPochhammer K j).eval (a i)) /
          ((∏ r : Fin q, (ascPochhammer K j).eval (b r)) * (ascPochhammer K j).eval c)) *
        z ^ j *
        Hypergeometric.terminatingGeneralized (M - j)
          (fun i ↦ a i + j) (fun r ↦ b r + j) z := by
  have hcn : (ascPochhammer K n).eval c ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall n fun k hk ↦ hc k (lt_of_lt_of_le hk (le_max_left n M))
  have hcM : (ascPochhammer K M).eval c ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall M fun k hk ↦ hc k (lt_of_lt_of_le hk (le_max_right n M))
  have hrhs_split : ∀ j ∈ range (n + 1),
      (n.choose j : K) *
        ((∏ i : Fin p, (ascPochhammer K j).eval (a i)) /
          ((∏ r : Fin q, (ascPochhammer K j).eval (b r)) * (ascPochhammer K j).eval c)) *
        z ^ j *
        Hypergeometric.terminatingGeneralized (M - j) (fun i ↦ a i + j) (fun r ↦ b r + j) z =
      ∑ k ∈ range (M + 1), if j ≤ k then
        (n.choose j : K) *
          ((∏ i : Fin p, (ascPochhammer K j).eval (a i)) /
            ((∏ r : Fin q, (ascPochhammer K j).eval (b r)) * (ascPochhammer K j).eval c)) *
          z ^ j * Hypergeometric.generalizedCoeff (fun i ↦ a i + j) (fun r ↦ b r + j) z (k - j)
      else 0 := by
    intro j _
    by_cases hjM : j ≤ M
    · rw [Hypergeometric.terminatingGeneralized_def, mul_sum, ← sum_filter]
      refine sum_nbij' (fun l ↦ l + j) (fun k ↦ k - j)
        (fun l hl ↦ by rw [mem_filter, mem_range]; rw [mem_range] at hl; omega)
        (fun k hk ↦ by rw [mem_filter, mem_range] at hk; rw [mem_range]; omega)
        (fun l _ ↦ by omega) (fun k hk ↦ by rw [mem_filter] at hk; omega)
        (fun l _ ↦ by rw [Nat.add_sub_cancel])
    · have ha0 : ∏ i : Fin p, (ascPochhammer K j).eval (a i) = 0 :=
        prod_eq_zero (mem_univ i₀)
          (ha ▸ ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_of_not_ge hjM))
      simp only [ha0, zero_div, mul_zero, zero_mul]
      exact (sum_eq_zero fun k hk ↦ by rw [mem_range] at hk; simp [show ¬(j ≤ k) by omega]).symm
  rw [sum_congr rfl hrhs_split, sum_comm, Hypergeometric.terminatingGeneralized_def]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkM : k ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hck : (ascPochhammer K k).eval c ≠ 0 :=
    Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkM hcM
  have hshift_c : (ascPochhammer K n).eval (c + (k : K)) / (ascPochhammer K n).eval c =
      (ascPochhammer K k).eval (c + (n : K)) / (ascPochhammer K k).eval c := by
    rw [div_eq_div_iff hcn hck, mul_comm ((ascPochhammer K n).eval (c + (k : K))) _,
      ← Hypergeometric.ascPochhammer_eval_add, Nat.add_comm k n,
      Hypergeometric.ascPochhammer_eval_add, mul_comm]
  have hcoeff_lhs : Hypergeometric.generalizedCoeff (Fin.snoc a (c + n)) (Fin.snoc b c) z k =
      Hypergeometric.generalizedCoeff a b z k *
        ((ascPochhammer K n).eval (c + (k : K)) / (ascPochhammer K n).eval c) := by
    rw [hshift_c, Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring
  rw [hcoeff_lhs]
  by_cases hbk : (∏ r : Fin q, (ascPochhammer K k).eval (b r)) = 0
  · simp only [Hypergeometric.generalizedCoeff_def, hbk, mul_zero, div_zero, zero_mul]
    rw [eq_comm]
    refine sum_eq_zero fun j _ ↦ ?_
    split_ifs with hjk
    · have hprod_split :
          (∏ r : Fin q, (ascPochhammer K j).eval (b r)) *
            (∏ r : Fin q, (ascPochhammer K (k - j)).eval (b r + j)) = 0 := by
        rw [← prod_mul_distrib]
        convert hbk using 2 with r _
        conv_rhs => rw [← Nat.add_sub_of_le hjk, Hypergeometric.ascPochhammer_eval_add]
      rcases mul_eq_zero.mp hprod_split with h1 | h2
      · simp [h1]
      · simp [h2]
    · rfl
  · have hinner : ∀ j ∈ range (n + 1),
        (if j ≤ k then
          (n.choose j : K) *
            ((∏ i : Fin p, (ascPochhammer K j).eval (a i)) /
              ((∏ r : Fin q, (ascPochhammer K j).eval (b r)) * (ascPochhammer K j).eval c)) *
            z ^ j * Hypergeometric.generalizedCoeff (fun i ↦ a i + j) (fun r ↦ b r + j) z (k - j)
        else 0) =
        Hypergeometric.generalizedCoeff a b z k *
          ((n.choose j : K) * (k.descFactorial j : K) *
            (ascPochhammer K (n - j)).eval (c + j) / (ascPochhammer K n).eval c) := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      split_ifs with hjk
      · exact shift_term_recombine n a b c z hcn hjn hjk hbk
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hjk)]
    rw [eq_comm, sum_congr rfl hinner, ← mul_sum, ← sum_div, ascPochhammer_eval_add_natCast]

/-- **Positive-integer shift cancellation** for
`Hypergeometric.generalized`: under `a i₀ = -(M : K)` and `c + k ≠ 0` for all `k < max n M`,
`ₚ₊₁F_{q+1}(a, c + n; b, c; z)` equals the `z^j`-weighted binomial sum of shifted `ₚF_q`
functions. -/
theorem generalized_snoc_add_nat_shift {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    {p q M : ℕ} (n : ℕ) {a : Fin p → K} (b : Fin q → K) (c z : K) {i₀ : Fin p}
    (ha : a i₀ = -(M : K)) (hc : ∀ k < max n M, c + k ≠ 0) :
    Hypergeometric.generalized (Fin.snoc a (c + n)) (Fin.snoc b c) z =
      ∑ j ∈ range (n + 1), (n.choose j : K) *
        ((∏ i : Fin p, (ascPochhammer K j).eval (a i)) /
          ((∏ r : Fin q, (ascPochhammer K j).eval (b r)) * (ascPochhammer K j).eval c)) *
        z ^ j *
        Hypergeometric.generalized (fun i ↦ a i + j) (fun r ↦ b r + j) z := by
  have ha_snoc : (Fin.snoc a (c + n) : Fin (p + 1) → K) i₀.castSucc = -(M : K) := by
    rw [Fin.snoc_castSucc, ha]
  rw [← Hypergeometric.terminatingGeneralized_eq_generalized (Fin.snoc b c) z ha_snoc,
    terminatingGeneralized_snoc_add_nat_shift n b c z ha hc]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hjM : j ≤ M
  · have ha_shift : (fun i : Fin p ↦ a i + j) i₀ = -((M - j : ℕ) : K) := by
      dsimp only; rw [ha, Nat.cast_sub hjM]; ring
    rw [Hypergeometric.terminatingGeneralized_eq_generalized (fun r ↦ b r + j) z ha_shift]
  · have ha0 : ∏ i : Fin p, (ascPochhammer K j).eval (a i) = 0 :=
      prod_eq_zero (mem_univ i₀)
        (ha ▸ ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_of_not_ge hjM))
    simp [ha0]

/-- Erratum witness for `\label{eq:Fpqshift}` (`l.1577`): omitting the `z^j` weight on the
right-hand side fails already at `z = 0`, `p = 1`, `q = 0`, `a = ![-1]`, `c = 1`, `n = 1`. -/
theorem not_shift_formula_without_z_pow :
    Hypergeometric.generalized (Fin.snoc ![-(1 : ℚ)] (1 + 1)) (Fin.snoc ![] 1) 0 ≠
      ∑ j ∈ range 2, ((1 : ℕ).choose j : ℚ) *
        ((∏ i : Fin 1, (ascPochhammer ℚ j).eval (![-(1 : ℚ)] i)) /
          ((∏ r : Fin 0, (ascPochhammer ℚ j).eval (![] r)) *
            (ascPochhammer ℚ j).eval 1)) *
        Hypergeometric.generalized
          (fun i : Fin 1 ↦ ![-(1 : ℚ)] i + j) (fun r : Fin 0 ↦ ![] r + j) 0 := by
  simp only [Hypergeometric.generalized_zero, sum_range_succ, sum_range_zero, zero_add,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Fin.prod_univ_one, Fin.prod_univ_zero,
    ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X, Matrix.cons_val_zero, mul_one,
    div_one]
  norm_num

end HypergeometricShift

/-! ### 2. Euler Beta Function Toolbox -/

section BetaToolbox

/-- Gamma-function formula for the complex Beta integral:
`Complex.betaIntegral a b = Γ(a) * Γ(b) / Γ(a + b)` for `0 < a.re` and `0 < b.re`. -/
theorem complexBeta_eq_gamma_div {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Complex.betaIntegral a b = Complex.Gamma a * Complex.Gamma b / Complex.Gamma (a + b) :=
  Complex.betaIntegral_eq_Gamma_mul_div a b ha hb

/-- Inverse binomial coefficient as a real Beta function:
for `k ≤ n`, `((n : ℝ) + 1)⁻¹ * (n.choose k : ℝ)⁻¹ = ProbabilityTheory.beta (n - k + 1) (k + 1)`. -/
theorem betaIntegral_nat_choose_inv {n k : ℕ} (hk : k ≤ n) :
    ((n : ℝ) + 1)⁻¹ * (n.choose k : ℝ)⁻¹ =
      ProbabilityTheory.beta ((n - k : ℕ) + 1) (k + 1) := by
  rw [ProbabilityTheory.beta]
  have hsum : ((n - k : ℕ) : ℝ) + 1 + (k + 1) = ((n + 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : (n - k) + 1 + (k + 1) = (n + 1) + 1)
  rw [hsum, Real.Gamma_nat_eq_factorial (n - k), Real.Gamma_nat_eq_factorial k,
    Real.Gamma_nat_eq_factorial (n + 1), Nat.factorial_succ]
  have hch : ((n.choose k * k ! * (n - k)! : ℕ) : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  push_cast at hch
  have h5 : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity, factorial_cast_ne_zero n,
    factorial_cast_ne_zero k, factorial_cast_ne_zero (n - k), h5]
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← hch]; ring

/-- Integral form of `\label{eq:BetaBinomial}` over `[0, 1]`: for `k ≤ n`,
`((n : ℝ) + 1)⁻¹ * (n.choose k : ℝ)⁻¹ = ∫ y in (0 : ℝ)..1, y ^ (n - k) * (1 - y) ^ k`. -/
theorem integral_nat_choose_inv {n k : ℕ} (hk : k ≤ n) :
    ((n : ℝ) + 1)⁻¹ * (n.choose k : ℝ)⁻¹ =
      ∫ y in (0 : ℝ)..1, y ^ (n - k) * (1 - y) ^ k := by
  rw [betaIntegral_nat_choose_inv hk, ← TauCeti.integral_rpow_mul_one_sub_rpow
    (by positivity : (0 : ℝ) < ((n - k : ℕ) : ℝ) + 1) (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  simp [add_sub_cancel_right, Real.rpow_natCast]

/-- Complex analog of `\label{eq:BetaBinomial}`: for `k ≤ n`,
`((n : ℂ) + 1)⁻¹ * (n.choose k : ℂ)⁻¹ = Complex.betaIntegral (n - k + 1) (k + 1)`. -/
theorem complexBeta_nat_choose_inv {n k : ℕ} (hk : k ≤ n) :
    ((n : ℂ) + 1)⁻¹ * (n.choose k : ℂ)⁻¹ =
      Complex.betaIntegral ((n - k : ℕ) + 1) (k + 1) := by
  rw [complexBeta_eq_gamma_div (by exact_mod_cast Nat.succ_pos (n - k))
    (by exact_mod_cast Nat.succ_pos k)]
  have hsum : ((n - k : ℕ) : ℂ) + 1 + (k + 1) = ((n + 1 : ℕ) : ℂ) + 1 := by
    exact_mod_cast (by omega : (n - k) + 1 + (k + 1) = (n + 1) + 1)
  rw [hsum, Complex.Gamma_nat_eq_factorial (n - k), Complex.Gamma_nat_eq_factorial k,
    Complex.Gamma_nat_eq_factorial (n + 1), Nat.factorial_succ]
  have hch : ((n.choose k * k ! * (n - k)! : ℕ) : ℂ) = (n ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  push_cast at hch
  have h5 : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  field_simp [show ((n : ℂ) + 1) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n,
    factorial_cast_ne_zero n, factorial_cast_ne_zero k, factorial_cast_ne_zero (n - k), h5]
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← hch]; ring

private lemma image_sq_Ioo_zero_one :
    (fun y : ℝ ↦ y ^ 2) '' Set.Ioo 0 1 = Set.Ioo 0 1 := by
  ext u
  refine ⟨fun ⟨y, ⟨hy0, hy1⟩, hy⟩ ↦ hy ▸ ⟨sq_pos_of_pos hy0, by nlinarith⟩, ?_⟩
  rintro ⟨hu0, hu1⟩
  refine ⟨√u, ⟨Real.sqrt_pos.mpr hu0, ?_⟩, Real.sq_sqrt hu0.le⟩
  rw [Real.sqrt_lt' one_pos]; linarith

private lemma sq_integrand_eq_complex (a b : ℂ) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    |2 * y| • (((y ^ 2 : ℝ) : ℂ) ^ (a - 1) * (1 - ((y ^ 2 : ℝ) : ℂ)) ^ (b - 1)) =
      2 * ((y : ℂ) ^ (2 * a - 1) * (1 - (y : ℂ) ^ 2) ^ (b - 1)) := by
  have hy0 : 0 < y := hy.1
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
  have hsq_cpow : ((y ^ 2 : ℝ) : ℂ) = (y : ℂ) ^ (2 : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.cpow_natCast]; norm_num
  have hlog : Complex.log (y : ℂ) * 2 = ((2 * Real.log y : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log hy0.le]; push_cast; ring
  have him : -Real.pi < (Complex.log (y : ℂ) * 2).im ∧
      (Complex.log (y : ℂ) * 2).im ≤ Real.pi := by
    rw [hlog, Complex.ofReal_im]; exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have hpow : ((y ^ 2 : ℝ) : ℂ) ^ (a - 1) = (y : ℂ) ^ (2 * (a - 1)) := by
    rw [hsq_cpow, ← Complex.cpow_mul (a - 1) him.1 him.2]
  have hmul : (y : ℂ) * (y : ℂ) ^ (2 * (a - 1)) = (y : ℂ) ^ (2 * a - 1) := by
    conv_lhs => lhs; rw [← Complex.cpow_one (y : ℂ)]
    rw [← Complex.cpow_add _ _ hy_ne]; congr 1; ring
  rw [Complex.real_smul, abs_of_pos (by positivity : 0 < 2 * y), Complex.ofReal_mul,
    Complex.ofReal_ofNat, hpow, Complex.ofReal_pow]
  calc 2 * (y : ℂ) * ((y : ℂ) ^ (2 * (a - 1)) * (1 - (y : ℂ) ^ 2) ^ (b - 1))
      = 2 * (((y : ℂ) * (y : ℂ) ^ (2 * (a - 1))) * (1 - (y : ℂ) ^ 2) ^ (b - 1)) := by ring
    _ = 2 * ((y : ℂ) ^ (2 * a - 1) * (1 - (y : ℂ) ^ 2) ^ (b - 1)) := by rw [hmul]

/-- Quadratic change of variables `y ↦ y^2` in the complex Beta integral: `Complex.betaIntegral a b`
equals `2 * ∫ y in (0 : ℝ)..1, (y : ℂ) ^ (2 * a - 1) * (1 - (y : ℂ) ^ 2) ^ (b - 1)`. -/
theorem complexBeta_duplication_change (a b : ℂ) :
    Complex.betaIntegral a b =
      2 * ∫ y in (0 : ℝ)..1, (y : ℂ) ^ (2 * a - 1) * (1 - (y : ℂ) ^ 2) ^ (b - 1) := by
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioo (0 : ℝ) 1) (f := fun y : ℝ ↦ y ^ 2) (f' := fun y : ℝ ↦ 2 * y)
    measurableSet_Ioo (fun y _ ↦ ((hasDerivAt_pow 2 y).congr_deriv (by simp)).hasDerivWithinAt)
    (fun x hx y hy hxy ↦ by nlinarith [hx.1, hy.1])
    (fun u : ℝ ↦ (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (b - 1))
  rw [image_sq_Ioo_zero_one,
    setIntegral_congr_fun measurableSet_Ioo (fun y hy ↦ sq_integrand_eq_complex a b hy),
    integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one] at hsub
  rw [Complex.betaIntegral]; exact hsub

/-- Real quadratic change of variables `y ↦ y^2` in Euler's Beta integral: for `0 < a` and `0 < b`,
`ProbabilityTheory.beta a b = 2 * ∫ y in (0 : ℝ)..1, y ^ (2 * a - 1) * (1 - y ^ 2) ^ (b - 1)`. -/
theorem real_betaIntegral_eq_two_mul_integral_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.beta a b =
      2 * ∫ y in (0 : ℝ)..1, y ^ (2 * a - 1) * (1 - y ^ 2) ^ (b - 1) := by
  have hc_int : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ ((a : ℂ) - 1) * (1 - (u : ℂ)) ^ ((b : ℂ) - 1))
      (Set.Ioo 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact Complex.betaIntegral_convergent (by simpa) (by simpa)
  have himg : IntegrableOn
      (fun y : ℝ ↦ |2 * y| • (((y ^ 2 : ℝ) : ℂ) ^ ((a : ℂ) - 1) *
        (1 - ((y ^ 2 : ℝ) : ℂ)) ^ ((b : ℂ) - 1))) (Set.Ioo 0 1) :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Set.Ioo (0 : ℝ) 1) (f := fun y : ℝ ↦ y ^ 2) (f' := fun y : ℝ ↦ 2 * y)
      measurableSet_Ioo (fun y _ ↦ ((hasDerivAt_pow 2 y).congr_deriv (by simp)).hasDerivWithinAt)
      (fun x hx y hy hxy ↦ by nlinarith [hx.1, hy.1])
      (fun u : ℝ ↦ (u : ℂ) ^ ((a : ℂ) - 1) * (1 - (u : ℂ)) ^ ((b : ℂ) - 1))).mp
      (by rwa [image_sq_Ioo_zero_one])
  have hci : IntegrableOn
      (fun y : ℝ ↦ (y : ℂ) ^ (2 * (a : ℂ) - 1) * (1 - (y : ℂ) ^ 2) ^ ((b : ℂ) - 1))
      (Set.Ioo 0 1) :=
    IntegrableOn.congr_fun
      ((himg.congr_fun (fun y hy ↦ sq_integrand_eq_complex a b hy) measurableSet_Ioo).const_mul
        (2⁻¹ : ℂ)) (fun y _ ↦ by simp) measurableSet_Ioo
  have hre := congrArg Complex.re (complexBeta_duplication_change (a : ℂ) (b : ℂ))
  rw [← ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb] at hre
  have hre_int :
      (2 * ∫ y in (0 : ℝ)..1,
        (y : ℂ) ^ (2 * (a : ℂ) - 1) * (1 - (y : ℂ) ^ 2) ^ ((b : ℂ) - 1)).re =
      2 * ∫ y in (0 : ℝ)..1, y ^ (2 * a - 1) * (1 - y ^ 2) ^ (b - 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hcast : Complex.re (2 * ∫ y in Set.Ioo (0 : ℝ) 1,
        (y : ℂ) ^ (2 * (a : ℂ) - 1) * (1 - (y : ℂ) ^ 2) ^ ((b : ℂ) - 1)) =
        2 * (∫ y in Set.Ioo (0 : ℝ) 1,
          (y : ℂ) ^ (2 * (a : ℂ) - 1) * (1 - (y : ℂ) ^ 2) ^ ((b : ℂ) - 1)).re := by simp
    rw [hcast, ← RCLike.re_to_complex, ← integral_re hci]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun y ⟨hy0, hy1⟩ ↦ ?_
    have h1 : (y : ℂ) ^ (2 * (a : ℂ) - 1) = ((y ^ (2 * a - 1) : ℝ) : ℂ) := by
      rw [show (2 * (a : ℂ) - 1) = ((2 * a - 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hy0.le]
    have hbase : (1 - (y : ℂ) ^ 2) = (((1 - y ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
    have h2 : (1 - (y : ℂ) ^ 2) ^ ((b : ℂ) - 1) = (((1 - y ^ 2) ^ (b - 1) : ℝ) : ℂ) := by
      rw [hbase, show ((b : ℂ) - 1) = ((b - 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by nlinarith : (0 : ℝ) ≤ 1 - y ^ 2)]
    rw [h1, h2, RCLike.re_to_complex, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre, hre_int]

end BetaToolbox

end Papers.arxiv_2312_12931

end
