module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Błaszczyk, Anna Petiurenko, "Euler's
   Series for Sine and Cosine. An Interpretation in Nonstandard Analysis", arXiv:2304.01353
   (v1), https://arxiv.org/abs/2304.01353. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.Hypercomplex
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2304_01353.GeometryAndSeries
public import Papers.arxiv_2304_01353.HyperrealCalculus

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euler's Exponential Series and Chapter VIII § 138 Hypercomplex Formulas

This module formalizes Euler's Chapter VII derivation of the exponential power series (`euler.tex`,
Section 1, lines 89–180, eq. `E0`) and Euler's Chapter VIII § 138 hypercomplex formulas on the
canonical hypercomplex field `ℂ*` (`Hypercomplex`, `euler.tex`, Section 1, lines 205–216) for
Piotr Błaszczyk and Anna Petiurenko, *"Euler's Series for Sine and Cosine. An Interpretation in
Nonstandard Analysis"* (`arXiv:2304.01353v1`).

## Main declarations

* **Exponential Taylor partial sums and quantitative bounds**: `taylorExpPartialSum` (with
  `taylorExpPartialSum_def`, `taylorExpPartialSum_zero`, `taylorExpPartialSum_apply_zero`,
  `taylorExpPartialSum_succ`), `abs_exp_sub_taylorExpPartialSum_le`, and `hyperTaylorExpSum` (with
  `hyperTaylorExpSum_def`, `hyperTaylorExpSum_ofSeq`, `hyperTaylorExpSum_coe`).
* **Sharp infinitesimal power and exponential identities**:
  `rpow_sub_one_div_infinitelyClose`, `rpow_sub_one_mem_nonzeroInfinitesimalSet`,
  `rpow_infinitesimal_infinitelyClose`, `rpow_sub_one_mem_infinitesimalSet_iff`,
  `starLogb_hyperPow`, `starExp_sub_one_div_infinitelyClose`, and
  `starExp_infinitesimal_infinitelyClose`.
* **Hyperfinite exponential and general-base series**:
  `euler_exp_hyperfinite_approx`, `starExp_infinitelyClose_hyperTaylorExpSum`,
  `euler_exp_hyperfinite_series`, `stdPart_hyperTaylorExpSum_eq_exp`,
  `euler_rpow_hyperfinite_approx`, `euler_rpow_hyperfinite_series`,
  `euler_base_hyperfinite_series`, and `euler_e_hyperfinite_series`.
* **Hypernatural powers, Section 4.4 averages, and Chapter VIII § 138 formulas on `ℂ*`**:
  `hyperComplexNatPow` (with `hyperComplexNatPow_def`, `hyperComplexNatPow_ofSeq`,
  `hyperComplexNatPow_coe`, `hyperComplexNatPow_natCast`, `hyperComplexNatPow_zero`,
  `hyperComplexNatPow_one`, `hyperComplexNatPow_add`, `hyperComplexNatPow_mul`,
  `hyperComplexNatPow_star`), `hyperComplex_starDeMoivre_plus`,
  `hyperComplex_starDeMoivre_minus`, `starCos_hyperNat_mul_eq_average`,
  `starSin_hyperNat_mul_eq_average`, `euler_complex_hyperfinite_exp_pos_infinitelyClose`,
  `euler_complex_hyperfinite_exp_neg_infinitelyClose`, `euler_complex_hyperfinite_cos_im_eq_zero`,
  `euler_complex_hyperfinite_sin_im_eq_zero`, `euler_complex_hyperfinite_cos_infinitelyClose`,
  `euler_complex_hyperfinite_sin_infinitelyClose`,
  `euler_complex_hyperfinite_cos_re_infinitelyClose`,
  `euler_complex_hyperfinite_sin_re_infinitelyClose`, `stdPart_euler_complex_hyperfinite_cos`,
  `stdPart_euler_complex_hyperfinite_sin`, `stdPart_euler_complex_hyperfinite_cos_re`, and
  `stdPart_euler_complex_hyperfinite_sin_re`.

## Source correspondence

* Chapter VII infinitesimal power expansion `a ^ ω ≈ 1 + (log a) * ω`, excess above `1` for
  `a > 1` and `ω > 0`, infinitesimal converse `a ^ ω - 1 ≈ 0 ↔ ω ≈ 0`, base-`a` logarithm
  inversion `log*_a (a^ω) = ω`, and sharp `e ^ ω ≈ 1 + ω` (`euler.tex:89-98, 165`):
  `rpow_sub_one_div_infinitelyClose`, `rpow_sub_one_mem_nonzeroInfinitesimalSet`,
  `rpow_infinitesimal_infinitelyClose`, `rpow_sub_one_mem_infinitesimalSet_iff`,
  `starLogb_hyperPow`, `starExp_sub_one_div_infinitelyClose`, and
  `starExp_infinitesimal_infinitelyClose`.
* Hyperfinite exponential limit `(1 + v / N) ^ N ≈ exp* v`, hyperfinite Taylor partial sum
  `exp* v ≈ ∑_{k=0}^N v^k / k!`, general base series `a ^ v`, `a`, and `e` (`euler.tex:118,
  152-179`, eq. `E0`): `taylorExpPartialSum`, `abs_exp_sub_taylorExpPartialSum_le`,
  `hyperTaylorExpSum`, `euler_exp_hyperfinite_approx`,
  `starExp_infinitelyClose_hyperTaylorExpSum`, `euler_exp_hyperfinite_series`,
  `stdPart_hyperTaylorExpSum_eq_exp`, `euler_rpow_hyperfinite_approx`,
  `euler_rpow_hyperfinite_series`, `euler_base_hyperfinite_series`, and
  `euler_e_hyperfinite_series`.
* Section 4.4 hypernatural de Moivre and `ℂ*` trigonometric average identities for `cos* (N * z)`
  and `sin* (N * z)` (`euler.tex:508-509`): `hyperComplex_starDeMoivre_plus`,
  `hyperComplex_starDeMoivre_minus`, `starCos_hyperNat_mul_eq_average`, and
  `starSin_hyperNat_mul_eq_average`.
* Chapter VIII § 138 hypercomplex formulas `((1 + i v / N)^N ± (1 - i v / N)^N) / {2, 2i}` on
  `ℂ*` (`euler.tex:205-216`): `hyperComplexNatPow`,
  `euler_complex_hyperfinite_exp_pos_infinitelyClose`,
  `euler_complex_hyperfinite_exp_neg_infinitelyClose`, `euler_complex_hyperfinite_cos_im_eq_zero`,
  `euler_complex_hyperfinite_sin_im_eq_zero`, `euler_complex_hyperfinite_cos_infinitelyClose`,
  `euler_complex_hyperfinite_sin_infinitelyClose`,
  `euler_complex_hyperfinite_cos_re_infinitelyClose`,
  `euler_complex_hyperfinite_sin_re_infinitelyClose`, `stdPart_euler_complex_hyperfinite_cos`,
  `stdPart_euler_complex_hyperfinite_sin`, `stdPart_euler_complex_hyperfinite_cos_re`, and
  `stdPart_euler_complex_hyperfinite_sin_re`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_01353

open scoped Hyperreal Hypercomplex Nat

noncomputable section

private theorem mem_infinitesimalSet_of_abs_le {F : Type*} [Field F] [LinearOrder F]
    {x y : F} (hy : y ∈ infinitesimalSet F) (hxy : |x| ≤ |y|) :
    x ∈ infinitesimalSet F := by
  rw [mem_infinitesimalSet_iff] at hy ⊢
  exact fun n hn ↦ hxy.trans_lt (hy n hn)

private theorem coe_mem_finiteSet (c : ℝ) : (c : ℝ*) ∈ finiteSet ℝ* := by
  obtain ⟨n, hn⟩ := exists_nat_gt |c|
  rw [mem_finiteSet_iff]
  refine ⟨n, ?_⟩
  rw [← Hyperreal.coe_abs]
  exact Hyperreal.coe_lt_coe.2 hn

private theorem coe_mem_assignableSet_of_ne_zero {c : ℝ} (hc : c ≠ 0) :
    (c : ℝ*) ∈ assignableSet ℝ* := by
  rw [mem_assignableSet_iff_archimedeanClass_eq_zero]
  exact Hyperreal.archimedeanClassMk_coe hc

private theorem ofSeq_mem_infinitesimalSet_of_le_const_div {r : ℕ → ℝ} {n : ℕ → ℕ}
    (hN : hyperNatToHyperreal (HyperNat.ofSeq n) ∈ infiniteSet ℝ*) (C : ℝ)
    (hbound : ∀ᶠ j in Filter.hyperfilter ℕ, |r j| ≤ C / (n j : ℝ)) :
    Hyperreal.ofSeq r ∈ infinitesimalSet ℝ* := by
  have habs : |Hyperreal.ofSeq r| ≤ (C : ℝ*) * (hyperNatToHyperreal (HyperNat.ofSeq n))⁻¹ := by
    rw [show |Hyperreal.ofSeq r| = Hyperreal.ofSeq (fun j ↦ |r j|) from rfl,
      show (C : ℝ*) * (hyperNatToHyperreal (HyperNat.ofSeq n))⁻¹ =
        Hyperreal.ofSeq (fun j ↦ C / (n j : ℝ)) from rfl,
      Hyperreal.ofSeq_le_ofSeq]
    exact hbound
  have hrhs_inf : (C : ℝ*) * (hyperNatToHyperreal (HyperNat.ofSeq n))⁻¹ ∈ infinitesimalSet ℝ* := by
    rw [mul_comm]
    exact infinitesimalSet_mul_finite_mem
      (inv_mem_nonzeroInfinitesimalSet_of_mem_infiniteSet hN).1 (coe_mem_finiteSet C)
  exact mem_infinitesimalSet_of_abs_le hrhs_inf (habs.trans (le_abs_self _))

private theorem exists_finite_seq_bounds {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) {v : ℝ*} (hv : v ∈ finiteSet ℝ*) :
    ∃ (R : ℕ) (s : ℕ → ℝ) (n : ℕ → ℕ),
      v = Hyperreal.ofSeq s ∧ N = HyperNat.ofSeq n ∧
      (∀ᶠ j in Filter.hyperfilter ℕ, |s j| ≤ (R : ℝ)) ∧
      (∀ᶠ j in Filter.hyperfilter ℕ, max (2 * R) 1 < n j) := by
  obtain ⟨R, hR⟩ := mem_finiteSet_iff.1 hv
  obtain ⟨s, rfl⟩ := Hyperreal.ofSeq_surjective v
  obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective N
  refine ⟨R, s, n, rfl, rfl, ?_, ?_⟩
  · exact (Hyperreal.ofSeq_lt_ofSeq.1 hR).mono fun _ hj ↦ hj.le
  · exact (hyperNat_infinite_iff_tendsto_atTop n).1 hN (max (2 * R) 1)

private theorem exp_neg_mul_abs_le_abs_exp_sub_one {R x : ℝ} (hx : |x| ≤ R) :
    Real.exp (-R) * |x| ≤ |Real.exp x - 1| := by
  obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp hx
  have hR_nonneg : 0 ≤ R := by linarith
  rcases le_or_gt 0 x with hx0 | hx0
  · have hexp_le_one : Real.exp (-R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h1 : Real.exp (-R) * |x| ≤ 1 * x := by
      rw [abs_of_nonneg hx0]
      exact mul_le_mul_of_nonneg_right hexp_le_one hx0
    have h2 : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
    exact h1.trans ((by linarith : 1 * x ≤ Real.exp x - 1).trans (le_abs_self _))
  · have hadd : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
    have hmul : (-x + 1) * Real.exp x ≤ 1 := by
      calc (-x + 1) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
            mul_le_mul_of_nonneg_right hadd (Real.exp_pos x).le
        _ = Real.exp (-x + x) := (Real.exp_add (-x) x).symm
        _ = 1 := by simp
    have hbound : Real.exp x * (-x) ≤ 1 - Real.exp x := by linarith
    have hexp_mono : Real.exp (-R) ≤ Real.exp x := Real.exp_le_exp.mpr hx_lo
    have h1 : Real.exp (-R) * |x| ≤ Real.exp x * (-x) := by
      rw [abs_of_neg hx0]
      exact mul_le_mul_of_nonneg_right hexp_mono (by linarith)
    calc Real.exp (-R) * |x| ≤ Real.exp x * (-x) := h1
      _ ≤ 1 - Real.exp x := hbound
      _ = -(Real.exp x - 1) := by ring
      _ ≤ |Real.exp x - 1| := neg_le_abs _

private theorem prod_one_sub_div_le_one {n : ℕ} (hn : 1 ≤ n) :
    ∀ k : ℕ, k ≤ n →
      0 ≤ ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)) ∧
        ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)) ≤ 1
  | 0, _ => by simp
  | k + 1, hk => by
      have hkn : k ≤ n := Nat.le_of_succ_le hk
      obtain ⟨ih0, ih1⟩ := prod_one_sub_div_le_one hn k hkn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hle : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).2 (Nat.cast_le.2 hkn)
      have hnonneg : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
      rw [Finset.prod_range_succ]
      exact ⟨mul_nonneg ih0 (by linarith), by nlinarith⟩

private theorem one_sub_prod_range_le {n : ℕ} (hn : 1 ≤ n) :
    ∀ k : ℕ, k ≤ n →
      1 - ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)) ≤
        ((k * (k - 1) : ℕ) : ℝ) / (2 * (n : ℝ))
  | 0, _ => by simp
  | k + 1, hk => by
      rw [Finset.prod_range_succ]
      have hkn : k ≤ n := Nat.le_of_succ_le hk
      have ih := one_sub_prod_range_le hn k hkn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hprod_le_one : ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)) ≤ 1 :=
        (prod_one_sub_div_le_one hn k hkn).2
      have hk_nonneg : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
      have hstep :
          1 - (∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ))) * (1 - (k : ℝ) / (n : ℝ)) ≤
            (1 - ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ))) + (k : ℝ) / (n : ℝ) := by
        nlinarith
      have hnat : k * (k - 1) + 2 * k = (k + 1) * k := by
        cases k with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel]; ring
      have hcast :
          ((k * (k - 1) : ℕ) : ℝ) / (2 * (n : ℝ)) + (k : ℝ) / (n : ℝ) =
            (((k + 1) * (k + 1 - 1) : ℕ) : ℝ) / (2 * (n : ℝ)) := by
        simp only [Nat.add_sub_cancel]
        have hnat' : ((k * (k - 1) : ℕ) : ℝ) + 2 * (k : ℝ) = (((k + 1) * k : ℕ) : ℝ) := by
          exact_mod_cast hnat
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp
        linarith
      exact hstep.trans ((add_le_add_left ih _).trans_eq hcast)

private theorem nat_choose_div_pow_eq' {n k : ℕ} (hkn : k ≤ n) (hn : 1 ≤ n) :
    ((Nat.choose n k : ℕ) : ℝ) / (n : ℝ) ^ k =
      (k ! : ℝ)⁻¹ * ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hprod :
      ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)) =
        ((Nat.descFactorial n k : ℕ) : ℝ) / (n : ℝ) ^ k := by
    have hcongr :
        ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)) =
          ∏ i ∈ Finset.range k, (((n - i : ℕ) : ℝ) / (n : ℝ)) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [Nat.cast_sub (hi.le.trans hkn), one_sub_div hn_ne]
    rw [hcongr, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
      ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range n k]
  rw [hprod, Nat.descFactorial_eq_factorial_mul_choose n k, Nat.cast_mul]
  field_simp

private theorem inv_factorial_sub_choose_div_pow_bounds {n k : ℕ} (hkn : k ≤ n) (hn : 1 ≤ n) :
    0 ≤ (k ! : ℝ)⁻¹ - ((Nat.choose n k : ℕ) : ℝ) / (n : ℝ) ^ k ∧
      (k ! : ℝ)⁻¹ - ((Nat.choose n k : ℕ) : ℝ) / (n : ℝ) ^ k ≤
        ((k * (k - 1) : ℕ) : ℝ) / (2 * (n : ℝ) * (k ! : ℝ)) := by
  rw [nat_choose_div_pow_eq' hkn hn]
  have hk_pos : (0 : ℝ) < (k ! : ℝ) := by positivity
  have hprod_le : ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)) ≤ 1 :=
    (prod_one_sub_div_le_one hn k hkn).2
  rw [show (k ! : ℝ)⁻¹ - (k ! : ℝ)⁻¹ * ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)) =
      (k ! : ℝ)⁻¹ * (1 - ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ))) by ring]
  refine ⟨mul_nonneg (inv_nonneg.mpr hk_pos.le) (sub_nonneg.mpr hprod_le), ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (one_sub_prod_range_le hn k hkn) (inv_nonneg.mpr hk_pos.le)
  have h2 :
      (k ! : ℝ)⁻¹ * (((k * (k - 1) : ℕ) : ℝ) / (2 * (n : ℝ))) =
        ((k * (k - 1) : ℕ) : ℝ) / (2 * (n : ℝ) * (k ! : ℝ)) := by field_simp
  exact h1.trans_eq h2

private theorem norm_sum_sub_one_add_div_pow_le {z : ℂ} {R n : ℕ}
    (hz : ‖z‖ ≤ (R : ℝ)) (hn : 1 ≤ n) :
    ‖(∑ k ∈ Finset.range (n + 1), z ^ k / (k ! : ℂ)) - (1 + z / (n : ℂ)) ^ n‖ ≤
      ((R : ℝ) ^ 2 * Real.exp (R : ℝ)) / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbinom :
      (1 + z / (n : ℂ)) ^ n =
        ∑ k ∈ Finset.range (n + 1),
          ((((Nat.choose n k : ℕ) : ℝ) / (n : ℝ) ^ k : ℝ) : ℂ) * z ^ k := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, div_pow, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_pow, Complex.ofReal_natCast]
    ring
  rw [hbinom, ← Finset.sum_sub_distrib]
  have hterm_bound :
      ∀ k ∈ Finset.range (n + 1),
        ‖z ^ k / (k ! : ℂ) -
          ((((Nat.choose n k : ℕ) : ℝ) / (n : ℝ) ^ k : ℝ) : ℂ) * z ^ k‖ ≤
          ((k * (k - 1) : ℕ) : ℝ) / (2 * (n : ℝ) * (k ! : ℝ)) * (R : ℝ) ^ k := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hdiff :
        z ^ k / (k ! : ℂ) -
          ((((Nat.choose n k : ℕ) : ℝ) / (n : ℝ) ^ k : ℝ) : ℂ) * z ^ k =
          ((((k ! : ℝ)⁻¹ - ((Nat.choose n k : ℕ) : ℝ) / (n : ℝ) ^ k : ℝ) : ℝ) : ℂ) * z ^ k := by
      rw [Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_natCast]; ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    obtain ⟨hnonneg, hle⟩ := inv_factorial_sub_choose_div_pow_bounds hkn hn
    rw [abs_of_nonneg hnonneg]
    exact mul_le_mul hle (pow_le_pow_left₀ (norm_nonneg z) hz k) (by positivity) (by positivity)
  have hsum_le :
      ∑ k ∈ Finset.range (n + 1),
        ((k * (k - 1) : ℕ) : ℝ) / (2 * (n : ℝ) * (k ! : ℝ)) * (R : ℝ) ^ k ≤
        ((R : ℝ) ^ 2 * Real.exp (R : ℝ)) / (2 * (n : ℝ)) := by
    cases n with
    | zero => omega
    | succ m =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_div, zero_mul, add_zero, Nat.sub_self, Nat.mul_zero]
        have hshift :
            ∑ i ∈ Finset.range m,
              (((i + 2) * (i + 2 - 1) : ℕ) : ℝ) /
                (2 * ((m + 1 : ℕ) : ℝ) * ((i + 2)! : ℝ)) * (R : ℝ) ^ (i + 2) =
              ((R : ℝ) ^ 2 / (2 * ((m + 1 : ℕ) : ℝ))) *
                ∑ i ∈ Finset.range m, (R : ℝ) ^ i / (i ! : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hfac :
              (((i + 2)! : ℕ) : ℝ) = ((i + 2 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) * (i ! : ℝ) := by
            rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]; ring
          have hnum :
              (((i + 2) * (i + 2 - 1) : ℕ) : ℝ) = ((i + 2 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) := by
            have : (i + 2) * (i + 2 - 1) = (i + 2) * (i + 1) := by simp
            exact_mod_cast this
          have hi2 : ((i + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have hi1 : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hifac : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [hfac, hnum, pow_add]; field_simp
        rw [hshift]
        have hexp_le := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg R) m
        calc
          ((R : ℝ) ^ 2 / (2 * ((m + 1 : ℕ) : ℝ))) *
              ∑ i ∈ Finset.range m, (R : ℝ) ^ i / (i ! : ℝ)
              ≤ ((R : ℝ) ^ 2 / (2 * ((m + 1 : ℕ) : ℝ))) * Real.exp (R : ℝ) := by gcongr
          _ = ((R : ℝ) ^ 2 * Real.exp (R : ℝ)) / (2 * ((m + 1 : ℕ) : ℝ)) := by ring
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_bound).trans hsum_le)

private theorem norm_exp_sub_sum_le_const_div {z : ℂ} {R n : ℕ}
    (hz : ‖z‖ ≤ (R : ℝ)) (hn1 : 1 ≤ n) (hnR : 2 * R ≤ n) :
    ‖Complex.exp z - ∑ k ∈ Finset.range (n + 1), z ^ k / (k ! : ℂ)‖ ≤
      (2 * (R : ℝ) * Real.exp (R : ℝ)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hhalf : ‖z‖ / ((n + 1).succ : ℝ) ≤ 1 / 2 := by
    have hden : (0 : ℝ) < ((n + 1).succ : ℝ) := by positivity
    rw [div_le_div_iff₀ hden (by norm_num)]
    have hnR' : 2 * (R : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnR
    have hsucc : ((n + 1).succ : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    linarith
  have htail1 := Complex.exp_bound' (n := n + 1) hhalf
  have hfac_n : (R : ℝ) ^ n / (n ! : ℝ) ≤ Real.exp (R : ℝ) := by
    have hle := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg R) (n + 1)
    exact (Finset.single_le_sum (fun k _ ↦ by positivity : ∀ k ∈ Finset.range (n + 1),
      0 ≤ (R : ℝ) ^ k / (k ! : ℝ)) (Finset.mem_range.2 (Nat.lt_succ_self n))).trans hle
  have hfac : (((n + 1)! : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hsplit :
      (R : ℝ) ^ (n + 1) / (((n + 1)! : ℕ) : ℝ) * 2 =
        (2 * (R : ℝ) / ((n + 1 : ℕ) : ℝ)) * ((R : ℝ) ^ n / (n ! : ℝ)) := by
    rw [hfac, pow_succ]
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
  have h1 :
      ‖z‖ ^ (n + 1) / (((n + 1)! : ℕ) : ℝ) * 2 ≤
        (2 * (R : ℝ) / ((n + 1 : ℕ) : ℝ)) * Real.exp (R : ℝ) := by
    calc ‖z‖ ^ (n + 1) / (((n + 1)! : ℕ) : ℝ) * 2
        ≤ (R : ℝ) ^ (n + 1) / (((n + 1)! : ℕ) : ℝ) * 2 := by gcongr
      _ = (2 * (R : ℝ) / ((n + 1 : ℕ) : ℝ)) * ((R : ℝ) ^ n / (n ! : ℝ)) := hsplit
      _ ≤ (2 * (R : ℝ) / ((n + 1 : ℕ) : ℝ)) * Real.exp (R : ℝ) := by gcongr
  have h2 :
      (2 * (R : ℝ) / ((n + 1 : ℕ) : ℝ)) * Real.exp (R : ℝ) ≤
        (2 * (R : ℝ) * Real.exp (R : ℝ)) / (n : ℝ) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) hn_pos (by exact_mod_cast Nat.le_succ n)
  exact htail1.trans (h1.trans h2)

private theorem norm_one_add_div_pow_sub_exp_le {z : ℂ} {R n : ℕ}
    (hz : ‖z‖ ≤ (R : ℝ)) (hn1 : 1 ≤ n) (hnR : 2 * R ≤ n) :
    ‖(1 + z / (n : ℂ)) ^ n - Complex.exp z‖ ≤
      (((R + 2 : ℝ) ^ 2 * Real.exp (R : ℝ)) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have htri :
      ‖(1 + z / (n : ℂ)) ^ n - Complex.exp z‖ ≤
        ‖Complex.exp z - ∑ k ∈ Finset.range (n + 1), z ^ k / (k ! : ℂ)‖ +
          ‖(∑ k ∈ Finset.range (n + 1), z ^ k / (k ! : ℂ)) - (1 + z / (n : ℂ)) ^ n‖ := by
    rw [norm_sub_rev]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hcomb :
      (2 * (R : ℝ) * Real.exp (R : ℝ)) / (n : ℝ) +
          ((R : ℝ) ^ 2 * Real.exp (R : ℝ)) / (2 * (n : ℝ)) ≤
        (((R + 2 : ℝ) ^ 2 * Real.exp (R : ℝ)) / (n : ℝ)) := by
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hexp_pos : 0 < Real.exp (R : ℝ) := Real.exp_pos _
    rw [show (2 * (R : ℝ) * Real.exp (R : ℝ)) / (n : ℝ) +
          ((R : ℝ) ^ 2 * Real.exp (R : ℝ)) / (2 * (n : ℝ)) =
        ((4 * (R : ℝ) + (R : ℝ) ^ 2) * Real.exp (R : ℝ)) / (2 * (n : ℝ)) by field_simp; ring,
      show (((R + 2 : ℝ) ^ 2 * Real.exp (R : ℝ)) / (n : ℝ)) =
        ((2 * (R + 2 : ℝ) ^ 2) * Real.exp (R : ℝ)) / (2 * (n : ℝ)) by field_simp]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) R]) hexp_pos.le)
      (by positivity)
  exact htri.trans ((add_le_add (norm_exp_sub_sum_le_const_div hz hn1 hnR)
    (norm_sum_sub_one_add_div_pow_le hz hn1)).trans hcomb)

section ExponentialSeries

/-- Truncated exponential Taylor polynomial `∑_{k=0}^n v^k / k!` (`euler.tex:118, 178`). -/
def taylorExpPartialSum (n : ℕ) (v : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), v ^ k / (k ! : ℝ)

theorem taylorExpPartialSum_def (n : ℕ) (v : ℝ) :
    taylorExpPartialSum n v = ∑ k ∈ Finset.range (n + 1), v ^ k / (k ! : ℝ) := rfl

@[simp, grind =]
theorem taylorExpPartialSum_zero (v : ℝ) : taylorExpPartialSum 0 v = 1 := by
  simp [taylorExpPartialSum]

@[simp, grind =]
theorem taylorExpPartialSum_apply_zero (n : ℕ) : taylorExpPartialSum n 0 = 1 := by
  rw [taylorExpPartialSum_def, Finset.sum_range_succ']; simp

theorem taylorExpPartialSum_succ (n : ℕ) (v : ℝ) :
    taylorExpPartialSum (n + 1) v =
      taylorExpPartialSum n v + v ^ (n + 1) / ((n + 1)! : ℝ) := by
  rw [taylorExpPartialSum_def, taylorExpPartialSum_def, Finset.sum_range_succ]

/-- Remainder bound `|exp v - ∑_{k=0}^n v^k / k!| ≤ |v|^(n+1) / (n+1)! * 2` for
`|v| ≤ (n + 1) / 2` (`euler.tex:178, 195`). -/
theorem abs_exp_sub_taylorExpPartialSum_le {n : ℕ} {v : ℝ}
    (hv : |v| ≤ (n + 1 : ℝ) / 2) :
    |Real.exp v - taylorExpPartialSum n v| ≤ |v| ^ (n + 1) / ((n + 1)! : ℝ) * 2 := by
  have hhalf : ‖(v : ℂ)‖ / ((n + 1).succ : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hden : (0 : ℝ) < ((n + 1).succ : ℝ) := by positivity
    rw [div_le_div_iff₀ hden (by norm_num)]
    have hsucc : ((n + 1).succ : ℝ) = (n + 1 : ℝ) + 1 := by push_cast; ring
    linarith
  have hcast :
      ((Real.exp v - taylorExpPartialSum n v : ℝ) : ℂ) =
        Complex.exp (v : ℂ) - ∑ k ∈ Finset.range (n + 1), (v : ℂ) ^ k / (k ! : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_exp, taylorExpPartialSum_def, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast]
  simpa [Complex.norm_real, Real.norm_eq_abs] using
    Complex.exp_bound' (x := (v : ℂ)) (n := n + 1) hhalf

/-- Hyperfinite exponential partial sum `∑_{k=0}^N v^k / k!` for `N : HyperNat` and `v : ℝ*`
(`euler.tex:118, 178`). -/
def hyperTaylorExpSum (N : HyperNat) (v : ℝ*) : ℝ* :=
  Filter.Germ.map₂ taylorExpPartialSum N v

theorem hyperTaylorExpSum_def (N : HyperNat) (v : ℝ*) :
    hyperTaylorExpSum N v = Filter.Germ.map₂ taylorExpPartialSum N v := rfl

@[simp, grind =]
theorem hyperTaylorExpSum_ofSeq (n : ℕ → ℕ) (r : ℕ → ℝ) :
    hyperTaylorExpSum (HyperNat.ofSeq n) (Hyperreal.ofSeq r) =
      Hyperreal.ofSeq (fun j ↦ taylorExpPartialSum (n j) (r j)) := rfl

theorem hyperTaylorExpSum_coe (n : ℕ) (v : ℝ) :
    hyperTaylorExpSum (n : HyperNat) (v : ℝ*) = (taylorExpPartialSum n v : ℝ*) := rfl

private theorem hyperPow_real_eq_starExp {a : ℝ} (ha : 0 < a) (w : ℝ*) :
    hyperPow (a : ℝ*) w = starExp ((Real.log a : ℝ*) * w) := by
  obtain ⟨s, rfl⟩ := Hyperreal.ofSeq_surjective w
  rw [show (a : ℝ*) = Hyperreal.ofSeq (fun _ ↦ a) from rfl,
    show (Real.log a : ℝ*) = Hyperreal.ofSeq (fun _ ↦ Real.log a) from rfl,
    hyperPow_ofSeq,
    show Hyperreal.ofSeq (fun _ ↦ Real.log a) * Hyperreal.ofSeq s =
      Hyperreal.ofSeq (fun j ↦ Real.log a * s j) from rfl,
    starExp_ofSeq, hyperreal_ofSeq_eq_iff]
  exact Filter.Eventually.of_forall fun j ↦ Real.rpow_def_of_pos ha (s j)

/-- Sharp exponential derivative quotient `(exp* w - 1) / w ≈ 1` for every nonzero infinitesimal
`w : ℝ*` (`euler.tex:165`). -/
theorem starExp_sub_one_div_infinitelyClose {w : ℝ*}
    (hw : w ∈ nonzeroInfinitesimalSet ℝ*) :
    infinitelyClose ((starExp w - 1) / w) 1 := by
  obtain ⟨s, rfl⟩ := Hyperreal.ofSeq_surjective w
  have hw_lt1 : Hyperreal.ofSeq (fun j ↦ |s j|) < Hyperreal.ofSeq (fun _ ↦ (1 : ℝ)) := by
    have h1 := mem_infinitesimalSet_iff.1 hw.1 1 Nat.one_pos
    rw [Nat.cast_one, inv_one] at h1
    exact h1
  have hw_inf : ∀ᶠ j in Filter.hyperfilter ℕ, |s j| < 1 := Hyperreal.ofSeq_lt_ofSeq.1 hw_lt1
  have hw_ne : ∀ᶠ j in Filter.hyperfilter ℕ, s j ≠ 0 := (hyperreal_ofSeq_ne_iff s 0).1 hw.2
  have habs_le :
      |(starExp (Hyperreal.ofSeq s) - 1) / Hyperreal.ofSeq s - 1| ≤ |Hyperreal.ofSeq s| := by
    rw [show |(starExp (Hyperreal.ofSeq s) - 1) / Hyperreal.ofSeq s - 1| =
        Hyperreal.ofSeq (fun j ↦ |(Real.exp (s j) - 1) / s j - 1|) from rfl,
      show |Hyperreal.ofSeq s| = Hyperreal.ofSeq (fun j ↦ |s j|) from rfl,
      Hyperreal.ofSeq_le_ofSeq]
    exact (hw_inf.and hw_ne).mono fun j ⟨hj1, hj0⟩ ↦ by
      rw [show (Real.exp (s j) - 1) / s j - 1 = (Real.exp (s j) - 1 - s j) / s j by field_simp,
        abs_div, div_le_iff₀ (abs_pos.mpr hj0), ← sq]
      exact (Real.abs_exp_sub_one_sub_id_le hj1.le).trans_eq (sq_abs (s j)).symm
  rw [infinitelyClose_def]
  exact mem_infinitesimalSet_of_abs_le (abs_mem_infinitesimalSet hw.1)
    (habs_le.trans (le_abs_self _))

/-- First-order infinitesimal exponential expansion `exp* w ≈ 1 + w` for `w ∈ Ω`
(`euler.tex:165`, eq. `E0`). -/
theorem starExp_infinitesimal_infinitelyClose {w : ℝ*} (hw : w ∈ infinitesimalSet ℝ*) :
    infinitelyClose (starExp w) (1 + w) := by
  by_cases hw0 : w = 0
  · subst hw0
    have hexp0 : starExp 0 = 1 := by
      rw [← Hyperreal.coe_zero, starExp_coe, Real.exp_zero, Hyperreal.coe_one]
    rw [hexp0, add_zero]
    exact infinitelyClose_refl 1
  · have hquot := starExp_sub_one_div_infinitelyClose ⟨hw, hw0⟩
    have hquot_fin : (starExp w - 1) / w ∈ finiteSet ℝ* := by
      rw [← sub_add_cancel ((starExp w - 1) / w) 1]
      exact finiteSet_add_mem (infinitesimalSet_subset_finiteSet ℝ* hquot) (one_mem_finiteSet ℝ*)
    have hmul := infinitelyClose_mul_of_finite hquot (infinitelyClose_refl w) hquot_fin
      (infinitesimalSet_subset_finiteSet ℝ* hw)
    rw [div_mul_cancel₀ _ hw0, one_mul, infinitelyClose_def] at hmul
    rw [infinitelyClose_def, show starExp w - (1 + w) = (starExp w - 1) - w by ring]
    exact hmul

/-- Sharp infinitesimal power quotient `(a^w - 1) / w ≈ log a` for `a > 0` and every nonzero
infinitesimal `w : ℝ*` (`euler.tex:96-98`). -/
theorem rpow_sub_one_div_infinitelyClose {a : ℝ} (ha : 0 < a) {w : ℝ*}
    (hw : w ∈ nonzeroInfinitesimalSet ℝ*) :
    infinitelyClose ((hyperPow (a : ℝ*) w - 1) / w) (Real.log a : ℝ*) := by
  by_cases ha1 : a = 1
  · subst ha1
    obtain ⟨s, rfl⟩ := Hyperreal.ofSeq_surjective w
    have hpow1 : hyperPow ((1 : ℝ) : ℝ*) (Hyperreal.ofSeq s) = 1 := by
      rw [show ((1 : ℝ) : ℝ*) = Hyperreal.ofSeq (fun _ ↦ (1 : ℝ)) from rfl,
        hyperPow_ofSeq, show (1 : ℝ*) = Hyperreal.ofSeq (fun _ ↦ (1 : ℝ)) from rfl,
        hyperreal_ofSeq_eq_iff]
      exact Filter.Eventually.of_forall fun j ↦ Real.one_rpow (s j)
    rw [hpow1, sub_self, zero_div, Real.log_one, Hyperreal.coe_zero]
    exact infinitelyClose_refl 0
  · have hlog_ne : Real.log a ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ha ha1
    have hlog_ass : (Real.log a : ℝ*) ∈ assignableSet ℝ* :=
      coe_mem_assignableSet_of_ne_zero hlog_ne
    have hlog_fin : (Real.log a : ℝ*) ∈ finiteSet ℝ* :=
      assignableSet_subset_finiteSet ℝ* hlog_ass
    let u : ℝ* := (Real.log a : ℝ*) * w
    have hu_mem : u ∈ nonzeroInfinitesimalSet ℝ* :=
      ⟨by dsimp [u]; rw [mul_comm]; exact infinitesimalSet_mul_assignable_mem hw.1 hlog_ass,
       mul_ne_zero (ne_zero_of_mem_assignableSet hlog_ass) hw.2⟩
    have hu_ne : u ≠ 0 := hu_mem.2
    have hw_ne : w ≠ 0 := hw.2
    have hlog_coe_ne : (Real.log a : ℝ*) ≠ 0 := ne_zero_of_mem_assignableSet hlog_ass
    have hstar := starExp_sub_one_div_infinitelyClose hu_mem
    have hstar_fin : (starExp u - 1) / u ∈ finiteSet ℝ* := by
      rw [← sub_add_cancel ((starExp u - 1) / u) 1]
      exact finiteSet_add_mem (infinitesimalSet_subset_finiteSet ℝ* hstar) (one_mem_finiteSet ℝ*)
    have hquot :
        (hyperPow (a : ℝ*) w - 1) / w = (Real.log a : ℝ*) * ((starExp u - 1) / u) := by
      rw [hyperPow_real_eq_starExp ha w]; dsimp [u]; field_simp
    rw [hquot]
    simpa [mul_one] using infinitelyClose_mul_of_finite
      (infinitelyClose_refl (Real.log a : ℝ*)) hstar hlog_fin hstar_fin

/-- For `a > 1` and a positive infinitesimal `w : ℝ*`, `a^w - 1` is strictly positive and
infinitesimal (`euler.tex:90-93`). -/
theorem rpow_sub_one_mem_nonzeroInfinitesimalSet {a : ℝ} (ha : 1 < a) {w : ℝ*}
    (hw : w ∈ nonzeroInfinitesimalSet ℝ*) (hw_pos : 0 < w) :
    0 < hyperPow (a : ℝ*) w - 1 ∧ hyperPow (a : ℝ*) w - 1 ∈ nonzeroInfinitesimalSet ℝ* := by
  obtain ⟨s, rfl⟩ := Hyperreal.ofSeq_surjective w
  have hs_pos : ∀ᶠ j in Filter.hyperfilter ℕ, 0 < s j := Hyperreal.ofSeq_lt_ofSeq.1 hw_pos
  have hgt1 : 1 < hyperPow (a : ℝ*) (Hyperreal.ofSeq s) := by
    rw [show (1 : ℝ*) = Hyperreal.ofSeq (fun _ ↦ (1 : ℝ)) from rfl,
      show (a : ℝ*) = Hyperreal.ofSeq (fun _ ↦ a) from rfl,
      hyperPow_ofSeq, hyperreal_ofSeq_lt_iff]
    exact hs_pos.mono fun j hj ↦ Real.one_lt_rpow ha hj
  have hpos : 0 < hyperPow (a : ℝ*) (Hyperreal.ofSeq s) - 1 := sub_pos.mpr hgt1
  have hquot := rpow_sub_one_div_infinitelyClose (zero_lt_one.trans ha) hw
  have hfin : (Real.log a : ℝ*) ∈ finiteSet ℝ* := coe_mem_finiteSet (Real.log a)
  have hquot_fin : (hyperPow (a : ℝ*) (Hyperreal.ofSeq s) -
    1) / Hyperreal.ofSeq s ∈ finiteSet ℝ* := by
    rw [← sub_add_cancel ((hyperPow (a : ℝ*) (Hyperreal.ofSeq s) - 1) / Hyperreal.ofSeq s)
      (Real.log a : ℝ*)]
    exact finiteSet_add_mem (infinitesimalSet_subset_finiteSet ℝ* hquot) hfin
  have hmul := infinitelyClose_mul_of_finite hquot (infinitelyClose_refl _) hquot_fin
    (infinitesimalSet_subset_finiteSet ℝ* hw.1)
  rw [div_mul_cancel₀ _ hw.2, infinitelyClose_def] at hmul
  have hlogw_inf : (Real.log a : ℝ*) * Hyperreal.ofSeq s ∈ infinitesimalSet ℝ* := by
    rw [mul_comm]; exact infinitesimalSet_mul_finite_mem hw.1 hfin
  exact ⟨hpos, by simpa [sub_add_cancel] using infinitesimalSet_add_mem hmul hlogw_inf, hpos.ne'⟩

/-- First-order infinitesimal power expansion `a^w ≈ 1 + (log a) * w` for `a > 0` and every
infinitesimal `w : ℝ*` (`euler.tex:97`). -/
theorem rpow_infinitesimal_infinitelyClose {a : ℝ} (ha : 0 < a) {w : ℝ*}
    (hw : w ∈ infinitesimalSet ℝ*) :
    infinitelyClose (hyperPow (a : ℝ*) w) (1 + (Real.log a : ℝ*) * w) := by
  by_cases hw0 : w = 0
  · subst hw0
    have hpow0 : hyperPow (a : ℝ*) 0 = 1 := by
      rw [← Hyperreal.coe_zero, hyperPow_coe, Real.rpow_zero, Hyperreal.coe_one]
    rw [hpow0, mul_zero, add_zero]
    exact infinitelyClose_refl 1
  · have hquot := rpow_sub_one_div_infinitelyClose ha ⟨hw, hw0⟩
    have hfin : (Real.log a : ℝ*) ∈ finiteSet ℝ* := coe_mem_finiteSet (Real.log a)
    have hquot_fin : (hyperPow (a : ℝ*) w - 1) / w ∈ finiteSet ℝ* := by
      rw [← sub_add_cancel ((hyperPow (a : ℝ*) w - 1) / w) (Real.log a : ℝ*)]
      exact finiteSet_add_mem (infinitesimalSet_subset_finiteSet ℝ* hquot) hfin
    have hmul := infinitelyClose_mul_of_finite hquot (infinitelyClose_refl w) hquot_fin
      (infinitesimalSet_subset_finiteSet ℝ* hw)
    rw [div_mul_cancel₀ _ hw0, infinitelyClose_def] at hmul
    rw [infinitelyClose_def, show hyperPow (a : ℝ*) w - (1 + (Real.log a : ℝ*) * w) =
      (hyperPow (a : ℝ*) w - 1) - (Real.log a : ℝ*) * w by ring]
    exact hmul

private theorem min_abs_sub_one_le_abs_rpow_sub_one {a r : ℝ} (ha : 0 < a)
    (hr : 1 ≤ r ∨ r ≤ -1) :
    min |a - 1| |a⁻¹ - 1| ≤ |a ^ r - 1| := by
  rcases le_total 1 a with ha_ge | ha_le
  · rcases hr with hr1 | hr_neg1
    · have har : a ≤ a ^ r := by
        have h := Real.rpow_le_rpow_of_exponent_le ha_ge hr1
        rwa [Real.rpow_one] at h
      have hsub : |a - 1| ≤ |a ^ r - 1| := by
        rw [abs_of_nonneg (sub_nonneg.mpr ha_ge)]
        exact (sub_le_sub_right har 1).trans (le_abs_self _)
      exact (min_le_left _ _).trans hsub
    · have har : a ^ r ≤ a⁻¹ := by
        have h := Real.rpow_le_rpow_of_exponent_le ha_ge hr_neg1
        rwa [Real.rpow_neg_one] at h
      have ha_inv_le : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha_ge
      have hsub : |a⁻¹ - 1| ≤ |a ^ r - 1| := by
        rw [abs_of_nonpos (sub_nonpos.mpr ha_inv_le)]
        exact (neg_le_neg (sub_le_sub_right har 1)).trans (neg_le_abs _)
      exact (min_le_right _ _).trans hsub
  · rcases hr with hr1 | hr_neg1
    · have har : a ^ r ≤ a := by
        have h := Real.rpow_le_rpow_of_exponent_ge ha ha_le hr1
        rwa [Real.rpow_one] at h
      have hsub : |a - 1| ≤ |a ^ r - 1| := by
        rw [abs_of_nonpos (sub_nonpos.mpr ha_le)]
        exact (neg_le_neg (sub_le_sub_right har 1)).trans (neg_le_abs _)
      exact (min_le_left _ _).trans hsub
    · have har : a⁻¹ ≤ a ^ r := by
        have h := Real.rpow_le_rpow_of_exponent_ge ha ha_le hr_neg1
        rwa [Real.rpow_neg_one] at h
      have ha_inv_ge : 1 ≤ a⁻¹ := (one_le_inv₀ ha).mpr ha_le
      have hsub : |a⁻¹ - 1| ≤ |a ^ r - 1| := by
        rw [abs_of_nonneg (sub_nonneg.mpr ha_inv_ge)]
        exact (sub_le_sub_right har 1).trans (le_abs_self _)
      exact (min_le_right _ _).trans hsub

/-- For `a > 0`, `a ≠ 1`, and `w : ℝ*`, `a^w - 1` is infinitesimal if and only if `w` is
infinitesimal (`euler.tex:94-95`). -/
theorem rpow_sub_one_mem_infinitesimalSet_iff {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (w : ℝ*) :
    hyperPow (a : ℝ*) w - 1 ∈ infinitesimalSet ℝ* ↔ w ∈ infinitesimalSet ℝ* := by
  constructor
  · intro hpow
    have hw : w ∈ finiteSet ℝ* := by
      have habs_lt : |w| < (1 : ℝ*) := by
        by_contra hnot
        have hge : (1 : ℝ*) ≤ |w| := le_of_not_gt hnot
        obtain ⟨s, hs_eq⟩ := Hyperreal.ofSeq_surjective w
        have hge' : (1 : ℝ*) ≤ |Hyperreal.ofSeq s| := hs_eq ▸ hge
        have hs_cases : ∀ᶠ j in Filter.hyperfilter ℕ, 1 ≤ s j ∨ s j ≤ -1 := by
          rcases le_total 0 (Hyperreal.ofSeq s) with hs0 | hs0
          · have h1 : (1 : ℝ*) ≤ Hyperreal.ofSeq s := by rwa [abs_of_nonneg hs0] at hge'
            rw [show (1 : ℝ*) = Hyperreal.ofSeq (fun _ ↦ (1 : ℝ)) from rfl,
              Hyperreal.ofSeq_le_ofSeq] at h1
            exact h1.mono fun _ hj ↦ Or.inl hj
          · have h1 : (1 : ℝ*) ≤ -Hyperreal.ofSeq s := by rwa [abs_of_nonpos hs0] at hge'
            have hneg : Hyperreal.ofSeq s ≤ ((-1 : ℝ) : ℝ*) := by
              rw [Hyperreal.coe_neg, Hyperreal.coe_one]
              linarith
            rw [show ((-1 : ℝ) : ℝ*) = Hyperreal.ofSeq (fun _ ↦ (-1 : ℝ)) from rfl,
              Hyperreal.ofSeq_le_ofSeq] at hneg
            exact hneg.mono fun _ hj ↦ Or.inr hj
        have ha_inv1 : a⁻¹ ≠ 1 := fun h ↦ ha1 (by rw [← inv_inv a, h, inv_one])
        let m : ℝ := min |a - 1| |a⁻¹ - 1|
        have hm_pos : 0 < m :=
          lt_min (abs_pos.mpr (sub_ne_zero.mpr ha1)) (abs_pos.mpr (sub_ne_zero.mpr ha_inv1))
        have hm_le : (m : ℝ*) ≤ |hyperPow (a : ℝ*) w - 1| := by
          rw [← hs_eq, show (m : ℝ*) = Hyperreal.ofSeq (fun _ ↦ m) from rfl,
            show (a : ℝ*) = Hyperreal.ofSeq (fun _ ↦ a) from rfl, hyperPow_ofSeq,
            show |Hyperreal.ofSeq (fun j ↦ a ^ s j) - 1| =
              Hyperreal.ofSeq (fun j ↦ |a ^ s j - 1|) from rfl,
            Hyperreal.ofSeq_le_ofSeq]
          exact hs_cases.mono fun _ hj ↦ min_abs_sub_one_le_abs_rpow_sub_one ha hj
        have hlt_m : |hyperPow (a : ℝ*) w - 1| < (m : ℝ*) := by
          have hlt := mem_infinitesimalSet_iff_forall_assignable.1 hpow (m : ℝ*)
            (coe_mem_assignableSet_of_ne_zero hm_pos.ne')
          rwa [abs_of_pos (Hyperreal.coe_pos.2 hm_pos)] at hlt
        exact hm_le.not_gt hlt_m
      exact ⟨1, by rwa [Nat.cast_one]⟩
    rw [hyperPow_real_eq_starExp ha w] at hpow
    have hlog_ne : Real.log a ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ha ha1
    let u : ℝ* := (Real.log a : ℝ*) * w
    have hu_fin : u ∈ finiteSet ℝ* :=
      finiteSet_mul_mem (coe_mem_finiteSet (Real.log a)) hw
    obtain ⟨R, hR⟩ := mem_finiteSet_iff.1 hu_fin
    obtain ⟨s, hs_eq⟩ := Hyperreal.ofSeq_surjective u
    have hs_le : ∀ᶠ j in Filter.hyperfilter ℕ, |s j| ≤ (R : ℝ) := by
      have hR' : |Hyperreal.ofSeq s| < (R : ℝ*) := hs_eq ▸ hR
      exact (Hyperreal.ofSeq_lt_ofSeq.1 hR').mono fun _ hj ↦ hj.le
    have habs_le :
        |(Real.exp (-(R : ℝ)) : ℝ*) * Hyperreal.ofSeq s| ≤
          |starExp (Hyperreal.ofSeq s) - 1| := by
      rw [show |(Real.exp (-(R : ℝ)) : ℝ*) * Hyperreal.ofSeq s| =
          Hyperreal.ofSeq (fun j ↦ Real.exp (-(R : ℝ)) * |s j|) from by
            rw [abs_mul, abs_of_pos (Hyperreal.coe_lt_coe.2 (Real.exp_pos _))]; rfl,
        show |starExp (Hyperreal.ofSeq s) - 1| =
          Hyperreal.ofSeq (fun j ↦ |Real.exp (s j) - 1|) from rfl,
        Hyperreal.ofSeq_le_ofSeq]
      exact hs_le.mono fun j hj ↦ exp_neg_mul_abs_le_abs_exp_sub_one hj
    have hpow_s : starExp (Hyperreal.ofSeq s) - 1 ∈ infinitesimalSet ℝ* := hs_eq ▸ hpow
    have hscaled_inf : (Real.exp (-(R : ℝ)) : ℝ*) * u ∈ infinitesimalSet ℝ* := by
      rw [← hs_eq]
      exact mem_infinitesimalSet_of_abs_le (abs_mem_infinitesimalSet hpow_s)
        (habs_le.trans (le_abs_self _))
    have hu_inf : u ∈ infinitesimalSet ℝ* := by
      have hmul :=
        infinitesimalSet_mul_finite_mem hscaled_inf (coe_mem_finiteSet (Real.exp (R : ℝ)))
      have heq : (Real.exp (-(R : ℝ)) : ℝ*) * u * (Real.exp (R : ℝ) : ℝ*) = u := by
        rw [mul_right_comm, ← Hyperreal.coe_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          Hyperreal.coe_one, one_mul]
      rwa [heq] at hmul
    have hw_eq : w = ((Real.log a)⁻¹ : ℝ*) * u := by
      dsimp [u]
      rw [← mul_assoc, ← Hyperreal.coe_inv, ← Hyperreal.coe_mul, inv_mul_cancel₀ hlog_ne,
        Hyperreal.coe_one, one_mul]
    rw [hw_eq, mul_comm]
    exact infinitesimalSet_mul_finite_mem hu_inf (coe_mem_finiteSet (Real.log a)⁻¹)
  · intro hw_inf
    have hclose := rpow_infinitesimal_infinitelyClose ha hw_inf
    rw [infinitelyClose_def] at hclose
    have hlogw : (Real.log a : ℝ*) * w ∈ infinitesimalSet ℝ* := by
      rw [mul_comm]
      exact infinitesimalSet_mul_finite_mem hw_inf (coe_mem_finiteSet (Real.log a))
    have hsum := infinitesimalSet_add_mem hclose hlogw
    have heq :
        hyperPow (a : ℝ*) w - (1 + (Real.log a : ℝ*) * w) + (Real.log a : ℝ*) * w =
          hyperPow (a : ℝ*) w - 1 := by ring
    rwa [heq] at hsum

/-- Hyperreal base-`a` logarithm inverts `a^w` for `a > 0`, `a ≠ 1`, and `w : ℝ*`
(`euler.tex:98`). -/
theorem starLogb_hyperPow {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (w : ℝ*) :
    starMap (Real.logb a) (hyperPow (a : ℝ*) w) = w := by
  obtain ⟨s, rfl⟩ := Hyperreal.ofSeq_surjective w
  rw [show (a : ℝ*) = Hyperreal.ofSeq (fun _ ↦ a) from rfl, hyperPow_ofSeq, starMap_ofSeq,
    hyperreal_ofSeq_eq_iff]
  exact Filter.Eventually.of_forall fun _ ↦ Real.logb_rpow ha ha1

/-- Euler's hyperfinite exponential limit `(1 + v / N)^N ≈ exp* v` for every infinite
`N : HyperNat` and every finite `v : ℝ*` (`euler.tex:167`, eq. `E0`). -/
theorem euler_exp_hyperfinite_approx {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) {v : ℝ*} (hv : v ∈ finiteSet ℝ*) :
    infinitelyClose (hyperNatPow (1 + v / hyperNatToHyperreal N) N) (starExp v) := by
  obtain ⟨R, s, n, rfl, rfl, hs_le, hn_gt⟩ := exists_finite_seq_bounds hN hv
  rw [infinitelyClose_def]
  refine ofSeq_mem_infinitesimalSet_of_le_const_div
    (r := fun j ↦ (1 + s j / (n j : ℝ)) ^ (n j) - Real.exp (s j))
    hN ((R + 2 : ℝ) ^ 2 * Real.exp (R : ℝ)) ?_
  exact (hs_le.and hn_gt).mono fun j ⟨hjs, hjn⟩ ↦ by
    have hcast :
        (((1 + s j / (n j : ℝ)) ^ (n j) - Real.exp (s j) : ℝ) : ℂ) =
          (1 + (s j : ℂ) / ((n j : ℕ) : ℂ)) ^ (n j) - Complex.exp (s j : ℂ) := by
      push_cast; rfl
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast]
    exact norm_one_add_div_pow_sub_exp_le (R := R)
      (by simpa [Complex.norm_real, Real.norm_eq_abs] using hjs)
      ((le_max_right (2 * R) 1).trans hjn.le) ((le_max_left (2 * R) 1).trans hjn.le)

/-- Hyperfinite exponential series approximation `exp* v ≈ ∑_{k=0}^N v^k / k!` for every infinite
`N : HyperNat` and every finite `v : ℝ*` (`euler.tex:152, 178`). -/
theorem starExp_infinitelyClose_hyperTaylorExpSum {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) {v : ℝ*} (hv : v ∈ finiteSet ℝ*) :
    infinitelyClose (starExp v) (hyperTaylorExpSum N v) := by
  obtain ⟨R, s, n, rfl, rfl, hs_le, hn_gt⟩ := exists_finite_seq_bounds hN hv
  rw [infinitelyClose_def]
  refine ofSeq_mem_infinitesimalSet_of_le_const_div
    (r := fun j ↦ Real.exp (s j) - taylorExpPartialSum (n j) (s j))
    hN (2 * (R : ℝ) * Real.exp (R : ℝ)) ?_
  exact (hs_le.and hn_gt).mono fun j ⟨hjs, hjn⟩ ↦ by
    have hcast :
        ((Real.exp (s j) - taylorExpPartialSum (n j) (s j) : ℝ) : ℂ) =
          Complex.exp (s j : ℂ) -
            ∑ k ∈ Finset.range (n j + 1), (s j : ℂ) ^ k / (k ! : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_exp, taylorExpPartialSum_def, Complex.ofReal_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast]
    exact norm_exp_sub_sum_le_const_div (R := R)
      (by simpa [Complex.norm_real, Real.norm_eq_abs] using hjs)
      ((le_max_right (2 * R) 1).trans hjn.le) ((le_max_left (2 * R) 1).trans hjn.le)

/-- Euler's hyperfinite exponential series `(1 + v / N)^N ≈ ∑_{k=0}^N v^k / k!` for every infinite
`N : HyperNat` and every finite `v : ℝ*` (`euler.tex:167, 178`). -/
theorem euler_exp_hyperfinite_series {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) {v : ℝ*} (hv : v ∈ finiteSet ℝ*) :
    infinitelyClose (hyperNatPow (1 + v / hyperNatToHyperreal N) N) (hyperTaylorExpSum N v) :=
  infinitelyClose_trans (euler_exp_hyperfinite_approx hN hv)
    (starExp_infinitelyClose_hyperTaylorExpSum hN hv)

/-- For standard `v : ℝ` and infinite `N : HyperNat`, `stdPart (hyperTaylorExpSum N v) = Real.exp v`
(`euler.tex:178`). -/
theorem stdPart_hyperTaylorExpSum_eq_exp {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) (v : ℝ) :
    ArchimedeanClass.stdPart (hyperTaylorExpSum N (v : ℝ*)) = Real.exp v := by
  have hclose := infinitelyClose_symm
    (starExp_infinitelyClose_hyperTaylorExpSum hN (coe_mem_finiteSet v))
  rw [starExp_coe] at hclose
  exact stdPart_eq_of_infinitelyClose_real Hyperreal.coeRingHom (Real.exp v) hclose

/-- Euler's general-base hyperfinite limit `(1 + (log a) * v / N)^N ≈ a^v` for `a > 0`, infinite
`N : HyperNat`, and finite `v : ℝ*` (`euler.tex:118`). -/
theorem euler_rpow_hyperfinite_approx {a : ℝ} (ha : 0 < a) {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) {v : ℝ*} (hv : v ∈ finiteSet ℝ*) :
    infinitelyClose
      (hyperNatPow (1 + (Real.log a : ℝ*) * v / hyperNatToHyperreal N) N)
      (hyperPow (a : ℝ*) v) := by
  rw [hyperPow_real_eq_starExp ha v]
  exact euler_exp_hyperfinite_approx hN (finiteSet_mul_mem (coe_mem_finiteSet (Real.log a)) hv)

/-- Euler's general-base hyperfinite power series `a^v ≈ ∑_{k=0}^N ((log a) * v)^k / k!`
(`euler.tex:152`). -/
theorem euler_rpow_hyperfinite_series {a : ℝ} (ha : 0 < a) {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) {v : ℝ*} (hv : v ∈ finiteSet ℝ*) :
    infinitelyClose (hyperPow (a : ℝ*) v) (hyperTaylorExpSum N ((Real.log a : ℝ*) * v)) := by
  rw [hyperPow_real_eq_starExp ha v]
  exact starExp_infinitelyClose_hyperTaylorExpSum hN
    (finiteSet_mul_mem (coe_mem_finiteSet (Real.log a)) hv)

/-- Euler's series for the base `a ≈ ∑_{k=0}^N (log a)^k / k!` (`euler.tex:156`). -/
theorem euler_base_hyperfinite_series {a : ℝ} (ha : 0 < a) {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) :
    infinitelyClose (a : ℝ*) (hyperTaylorExpSum N (Real.log a : ℝ*)) := by
  have h := euler_rpow_hyperfinite_series ha hN (one_mem_finiteSet ℝ*)
  have hpow1 : hyperPow (a : ℝ*) 1 = (a : ℝ*) := by
    rw [← Hyperreal.coe_one, hyperPow_coe, Real.rpow_one]
  rwa [hpow1, mul_one] at h

/-- Euler's series for `e ≈ ∑_{k=0}^N 1 / k!` (`euler.tex:161`). -/
theorem euler_e_hyperfinite_series {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) :
    infinitelyClose (Real.exp 1 : ℝ*) (hyperTaylorExpSum N 1) := by
  have h := starExp_infinitelyClose_hyperTaylorExpSum hN (one_mem_finiteSet ℝ*)
  have hexp1 : starExp 1 = (Real.exp 1 : ℝ*) := by
    rw [← Hyperreal.coe_one, starExp_coe]
  rwa [hexp1] at h

end ExponentialSeries

section HypercomplexEulerFormulas

/-- Hypercomplex power `w ^ K` with hypernatural exponent `K : HyperNat` on `ℂ*`
(`euler.tex:205-215`). -/
def hyperComplexNatPow (w : ℂ*) (K : HyperNat) : ℂ* :=
  Hypercomplex.equivGerm.symm (Filter.Germ.map₂ (· ^ ·) (Hypercomplex.equivGerm w) K)

theorem hyperComplexNatPow_def (w : ℂ*) (K : HyperNat) :
    hyperComplexNatPow w K =
      Hypercomplex.equivGerm.symm (Filter.Germ.map₂ (· ^ ·) (Hypercomplex.equivGerm w) K) := rfl

@[simp, grind =]
theorem hyperComplexNatPow_ofSeq (f : ℕ → ℂ) (k : ℕ → ℕ) :
    hyperComplexNatPow (Hypercomplex.ofSeq f) (HyperNat.ofSeq k) =
      Hypercomplex.ofSeq (fun j ↦ f j ^ k j) := by
  rw [hyperComplexNatPow_def, Hypercomplex.equivGerm_ofSeq]; rfl

theorem hyperComplexNatPow_coe (z : ℂ) (k : ℕ) :
    hyperComplexNatPow (z : ℂ*) (k : HyperNat) = ((z ^ k : ℂ) : ℂ*) := by
  rw [← Hypercomplex.ofSeq_const, HyperNat.ofSeq_natCast, hyperComplexNatPow_ofSeq]; rfl

theorem hyperComplexNatPow_natCast (w : ℂ*) (k : ℕ) :
    hyperComplexNatPow w (k : HyperNat) = w ^ k := by
  obtain ⟨f, rfl⟩ := Hypercomplex.ofSeq_surjective w
  rw [HyperNat.ofSeq_natCast, hyperComplexNatPow_ofSeq, ← Hypercomplex.ofSeq_pow]; rfl

@[simp, grind =]
theorem hyperComplexNatPow_zero (w : ℂ*) : hyperComplexNatPow w 0 = 1 := by
  obtain ⟨f, rfl⟩ := Hypercomplex.ofSeq_surjective w
  rw [← HyperNat.ofSeq_zero, hyperComplexNatPow_ofSeq, ← Hypercomplex.ofSeq_one,
    Hypercomplex.ofSeq_eq_ofSeq]
  exact Filter.Eventually.of_forall fun j ↦ pow_zero (f j)

@[simp, grind =]
theorem hyperComplexNatPow_one (w : ℂ*) : hyperComplexNatPow w 1 = w := by
  obtain ⟨f, rfl⟩ := Hypercomplex.ofSeq_surjective w
  rw [← HyperNat.ofSeq_one, hyperComplexNatPow_ofSeq, Hypercomplex.ofSeq_eq_ofSeq]
  exact Filter.Eventually.of_forall fun j ↦ pow_one (f j)

/-- Exponent-addition law `w ^ (K + L) = w ^ K * w ^ L` for `hyperComplexNatPow`. -/
theorem hyperComplexNatPow_add (w : ℂ*) (K L : HyperNat) :
    hyperComplexNatPow w (K + L) = hyperComplexNatPow w K * hyperComplexNatPow w L := by
  obtain ⟨f, rfl⟩ := Hypercomplex.ofSeq_surjective w
  obtain ⟨k, rfl⟩ := HyperNat.ofSeq_surjective K
  obtain ⟨l, rfl⟩ := HyperNat.ofSeq_surjective L
  rw [HyperNat.ofSeq_add, hyperComplexNatPow_ofSeq, hyperComplexNatPow_ofSeq,
    hyperComplexNatPow_ofSeq, ← Hypercomplex.ofSeq_mul]
  exact congrArg Hypercomplex.ofSeq (funext fun j ↦ pow_add (f j) (k j) (l j))

/-- Exponent-multiplication law `w ^ (K * L) = (w ^ K) ^ L` for `hyperComplexNatPow`. -/
theorem hyperComplexNatPow_mul (w : ℂ*) (K L : HyperNat) :
    hyperComplexNatPow w (K * L) = hyperComplexNatPow (hyperComplexNatPow w K) L := by
  obtain ⟨f, rfl⟩ := Hypercomplex.ofSeq_surjective w
  obtain ⟨k, rfl⟩ := HyperNat.ofSeq_surjective K
  obtain ⟨l, rfl⟩ := HyperNat.ofSeq_surjective L
  rw [HyperNat.ofSeq_mul, hyperComplexNatPow_ofSeq, hyperComplexNatPow_ofSeq,
    hyperComplexNatPow_ofSeq]
  exact congrArg Hypercomplex.ofSeq (funext fun j ↦ pow_mul (f j) (k j) (l j))

/-- Conjugation commutes with `hyperComplexNatPow`. -/
theorem hyperComplexNatPow_star (w : ℂ*) (K : HyperNat) :
    star (hyperComplexNatPow w K) = hyperComplexNatPow (star w) K := by
  obtain ⟨f, rfl⟩ := Hypercomplex.ofSeq_surjective w
  obtain ⟨k, rfl⟩ := HyperNat.ofSeq_surjective K
  rw [hyperComplexNatPow_ofSeq, Hypercomplex.star_ofSeq, Hypercomplex.star_ofSeq,
    hyperComplexNatPow_ofSeq]
  exact congrArg Hypercomplex.ofSeq (funext fun j ↦ star_pow (f j) (k j))

private theorem ofHyperreal_starCos_add_I_mul_starSin (r : ℕ → ℝ) :
    (starCos (Hyperreal.ofSeq r) : ℂ*) +
        Hypercomplex.I * (starSin (Hyperreal.ofSeq r) : ℂ*) =
      Hypercomplex.ofSeq (fun j ↦ Complex.cos (r j : ℂ) + Complex.I * Complex.sin (r j : ℂ)) := by
  apply Hypercomplex.ext
  · simp only [starCos_ofSeq, starSin_ofSeq, Hypercomplex.re_add, Hypercomplex.re_ofHyperreal,
      Hypercomplex.re_mul, Hypercomplex.re_I, Hypercomplex.im_I, Hypercomplex.im_ofHyperreal,
      Hypercomplex.re_ofSeq]
    change Hyperreal.ofSeq _ = Hyperreal.ofSeq _
    rw [hyperreal_ofSeq_eq_iff]
    exact Filter.Eventually.of_forall fun j ↦ by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  · simp only [starCos_ofSeq, starSin_ofSeq, Hypercomplex.im_add, Hypercomplex.im_ofHyperreal,
      Hypercomplex.im_mul, Hypercomplex.re_I, Hypercomplex.im_I, Hypercomplex.re_ofHyperreal,
      Hypercomplex.im_ofSeq]
    change Hyperreal.ofSeq _ = Hyperreal.ofSeq _
    rw [hyperreal_ofSeq_eq_iff]
    exact Filter.Eventually.of_forall fun j ↦ by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]

private theorem ofHyperreal_starCos_sub_I_mul_starSin (r : ℕ → ℝ) :
    (starCos (Hyperreal.ofSeq r) : ℂ*) -
        Hypercomplex.I * (starSin (Hyperreal.ofSeq r) : ℂ*) =
      Hypercomplex.ofSeq (fun j ↦ Complex.cos (r j : ℂ) - Complex.I * Complex.sin (r j : ℂ)) := by
  apply Hypercomplex.ext
  · simp only [starCos_ofSeq, starSin_ofSeq, Hypercomplex.re_sub, Hypercomplex.re_ofHyperreal,
      Hypercomplex.re_mul, Hypercomplex.re_I, Hypercomplex.im_I, Hypercomplex.im_ofHyperreal,
      Hypercomplex.re_ofSeq]
    change Hyperreal.ofSeq _ = Hyperreal.ofSeq _
    rw [hyperreal_ofSeq_eq_iff]
    exact Filter.Eventually.of_forall fun j ↦ by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  · simp only [starCos_ofSeq, starSin_ofSeq, Hypercomplex.im_sub, Hypercomplex.im_ofHyperreal,
      Hypercomplex.im_mul, Hypercomplex.re_I, Hypercomplex.im_I, Hypercomplex.re_ofHyperreal,
      Hypercomplex.im_ofSeq]
    change Hyperreal.ofSeq _ = Hyperreal.ofSeq _
    rw [hyperreal_ofSeq_eq_iff]
    exact Filter.Eventually.of_forall fun j ↦ by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]

/-- Hypernatural de Moivre formula `(cos* z + i * sin* z) ^ N = cos* (N * z) + i * sin* (N * z)`
in `ℂ*` for all `N : HyperNat` and `z : ℝ*` (`euler.tex:508-510`). -/
theorem hyperComplex_starDeMoivre_plus (N : HyperNat) (z : ℝ*) :
    hyperComplexNatPow ((starCos z : ℂ*) + Hypercomplex.I * (starSin z : ℂ*)) N =
      (starCos (hyperNatToHyperreal N * z) : ℂ*) +
        Hypercomplex.I * (starSin (hyperNatToHyperreal N * z) : ℂ*) := by
  obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective N
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective z
  rw [ofHyperreal_starCos_add_I_mul_starSin, hyperComplexNatPow_ofSeq,
    hyperNatToHyperreal_ofSeq, hyperreal_ofSeq_mul, ofHyperreal_starCos_add_I_mul_starSin,
    Hypercomplex.ofSeq_eq_ofSeq]
  exact Filter.Eventually.of_forall fun j ↦ by
    simpa [Nat.cast_mul] using euler_deMoivre_plus (n j) (r j : ℂ)

/-- Conjugate hypernatural de Moivre formula
`(cos* z - i * sin* z) ^ N = cos* (N * z) - i * sin* (N * z)` in `ℂ*` (`euler.tex:508-510`). -/
theorem hyperComplex_starDeMoivre_minus (N : HyperNat) (z : ℝ*) :
    hyperComplexNatPow ((starCos z : ℂ*) - Hypercomplex.I * (starSin z : ℂ*)) N =
      (starCos (hyperNatToHyperreal N * z) : ℂ*) -
        Hypercomplex.I * (starSin (hyperNatToHyperreal N * z) : ℂ*) := by
  obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective N
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective z
  rw [ofHyperreal_starCos_sub_I_mul_starSin, hyperComplexNatPow_ofSeq,
    hyperNatToHyperreal_ofSeq, hyperreal_ofSeq_mul, ofHyperreal_starCos_sub_I_mul_starSin,
    Hypercomplex.ofSeq_eq_ofSeq]
  exact Filter.Eventually.of_forall fun j ↦ by
    simpa [Nat.cast_mul] using euler_deMoivre_minus (n j) (r j : ℂ)

/-- Section 4.4 extended trigonometric average for `cos* (N * z)` in `ℂ*` for any finite or
infinite `N : HyperNat` and `z : ℝ*` (`euler.tex:508`). -/
theorem starCos_hyperNat_mul_eq_average (N : HyperNat) (z : ℝ*) :
    (starCos (hyperNatToHyperreal N * z) : ℂ*) =
      (hyperComplexNatPow ((starCos z : ℂ*) + Hypercomplex.I * (starSin z : ℂ*)) N +
        hyperComplexNatPow ((starCos z : ℂ*) - Hypercomplex.I * (starSin z : ℂ*)) N) / 2 := by
  rw [hyperComplex_starDeMoivre_plus, hyperComplex_starDeMoivre_minus]
  ring

/-- Section 4.4 extended trigonometric average for `sin* (N * z)` in `ℂ*` for any finite or
infinite `N : HyperNat` and `z : ℝ*` (`euler.tex:509`). -/
theorem starSin_hyperNat_mul_eq_average (N : HyperNat) (z : ℝ*) :
    (starSin (hyperNatToHyperreal N * z) : ℂ*) =
      (hyperComplexNatPow ((starCos z : ℂ*) + Hypercomplex.I * (starSin z : ℂ*)) N -
        hyperComplexNatPow ((starCos z : ℂ*) - Hypercomplex.I * (starSin z : ℂ*)) N) /
        (2 * Hypercomplex.I) := by
  rw [hyperComplex_starDeMoivre_plus, hyperComplex_starDeMoivre_minus]
  have hI : Hypercomplex.I ≠ 0 := Hypercomplex.I_ne_zero
  field_simp
  ring

/-- Euler's Chapter VIII § 138 hypercomplex exponential limit `(1 + i v / N)^N ≈ cos* v + i sin* v`
for every infinite `N : HyperNat` and every finite `v : ℝ*` (`euler.tex:208-215`). -/
theorem euler_complex_hyperfinite_exp_pos_infinitelyClose {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) {v : ℝ*} (hv : v ∈ finiteSet ℝ*) :
    Hypercomplex.InfinitelyClose
      (hyperComplexNatPow
        (1 + Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N)
      (Hypercomplex.mk (starCos v) (starSin v)) := by
  obtain ⟨R, s, n, rfl, rfl, hs_le, hn_gt⟩ := exists_finite_seq_bounds hN hv
  have hbase :
      1 + Hypercomplex.I * ((Hyperreal.ofSeq s : ℝ*) : ℂ*) /
          (hyperNatToHyperreal (HyperNat.ofSeq n) : ℂ*) =
        Hypercomplex.ofSeq (fun j ↦ 1 + (Complex.I * (s j : ℂ)) / (n j : ℂ)) := by
    apply Hypercomplex.ext
    · simp only [hyperNatToHyperreal_ofSeq, Hypercomplex.re_add, Hypercomplex.re_one,
        Hypercomplex.div_re, Hypercomplex.re_mul, Hypercomplex.im_mul, Hypercomplex.re_I,
        Hypercomplex.im_I, Hypercomplex.re_ofHyperreal, Hypercomplex.im_ofHyperreal,
        Hypercomplex.normSq_ofHyperreal, Hypercomplex.re_ofSeq]
      change Hyperreal.ofSeq _ = Hyperreal.ofSeq _
      rw [hyperreal_ofSeq_eq_iff]
      exact Filter.Eventually.of_forall fun j ↦ by simp
    · simp only [hyperNatToHyperreal_ofSeq, Hypercomplex.im_add, Hypercomplex.im_one,
        Hypercomplex.div_im, Hypercomplex.re_mul, Hypercomplex.im_mul, Hypercomplex.re_I,
        Hypercomplex.im_I, Hypercomplex.re_ofHyperreal, Hypercomplex.im_ofHyperreal,
        Hypercomplex.normSq_ofHyperreal, Hypercomplex.im_ofSeq]
      change Hyperreal.ofSeq _ = Hyperreal.ofSeq _
      rw [hyperreal_ofSeq_eq_iff]
      exact hn_gt.mono fun j hj ↦ by
        have hnj : (n j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [zero_mul, one_mul, zero_add, sub_zero, mul_zero, Function.comp_apply,
          Complex.add_im, Complex.one_im, div_eq_mul_inv, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.inv_re, Complex.inv_im,
          Complex.normSq_apply, Complex.natCast_re, Complex.natCast_im]
        field_simp
        ring
  have hexp_seq :
      Hypercomplex.mk (starCos (Hyperreal.ofSeq s)) (starSin (Hyperreal.ofSeq s)) =
        Hypercomplex.ofSeq (fun j ↦ Complex.exp (Complex.I * (s j : ℂ))) := by
    apply Hypercomplex.ext
    · rw [Hypercomplex.re_mk, starCos_ofSeq, Hypercomplex.re_ofSeq, hyperreal_ofSeq_eq_iff]
      exact Filter.Eventually.of_forall fun j ↦ by
        rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
          Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
        ring
    · rw [Hypercomplex.im_mk, starSin_ofSeq, Hypercomplex.im_ofSeq, hyperreal_ofSeq_eq_iff]
      exact Filter.Eventually.of_forall fun j ↦ by
        rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
          Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
        ring
  rw [Hypercomplex.infinitelyClose_def, Hypercomplex.isInfinitesimal_def,
    ← mem_infinitesimalSet_iff_archimedeanClass_pos, hbase, hyperComplexNatPow_ofSeq, hexp_seq,
    ← Hypercomplex.ofSeq_sub, Hypercomplex.abs_ofSeq]
  refine ofSeq_mem_infinitesimalSet_of_le_const_div hN ((R + 2 : ℝ) ^ 2 * Real.exp (R : ℝ)) ?_
  exact (hs_le.and hn_gt).mono fun j ⟨hjs, hjn⟩ ↦ by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact norm_one_add_div_pow_sub_exp_le (R := R)
      (by simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using hjs)
      ((le_max_right (2 * R) 1).trans hjn.le) ((le_max_left (2 * R) 1).trans hjn.le)

/-- Euler's Chapter VIII § 138 conjugate hypercomplex exponential limit
`(1 - i v / N)^N ≈ cos* v - i sin* v` (`euler.tex:208-215`). -/
theorem euler_complex_hyperfinite_exp_neg_infinitelyClose {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) {v : ℝ*} (hv : v ∈ finiteSet ℝ*) :
    Hypercomplex.InfinitelyClose
      (hyperComplexNatPow
        (1 - Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N)
      (Hypercomplex.mk (starCos v) (-starSin v)) := by
  have h := euler_complex_hyperfinite_exp_pos_infinitelyClose hN (neg_mem_finiteSet hv)
  have hbase :
      1 + Hypercomplex.I * ((-v : ℝ*) : ℂ*) / (hyperNatToHyperreal N : ℂ*) =
        1 - Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*) := by
    rw [Hypercomplex.ofHyperreal_neg]; ring
  rwa [hbase, starCos_neg, starSin_neg] at h

private theorem star_hyperComplex_euler_base (N : HyperNat) (v : ℝ*) :
    star (1 + Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) =
      1 - Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*) := by
  rw [star_add, star_one, div_eq_mul_inv, star_mul, star_mul, star_inv₀,
    Hypercomplex.star_I, Hypercomplex.star_ofHyperreal, Hypercomplex.star_ofHyperreal,
    ← div_eq_mul_inv]
  ring

/-- The imaginary part of Euler's hypercomplex cosine average vanishes identically for all
`N : HyperNat` and `v : ℝ*` (`euler.tex:208`). -/
theorem euler_complex_hyperfinite_cos_im_eq_zero (N : HyperNat) (v : ℝ*) :
    (((hyperComplexNatPow
        (1 + Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N +
      hyperComplexNatPow
        (1 - Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N) / 2)).im = 0 := by
  set Z : ℂ* :=
    hyperComplexNatPow (1 + Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N
  have hconj :
      hyperComplexNatPow (1 - Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N =
        star Z := by
    rw [← star_hyperComplex_euler_base N v, ← hyperComplexNatPow_star]
  rw [hconj, show (2 : ℂ*) = 1 + 1 by norm_num, Hypercomplex.div_im]
  simp [Hypercomplex.im_add, Hypercomplex.im_star]

/-- The imaginary part of Euler's hypercomplex sine average vanishes identically for all
`N : HyperNat` and `v : ℝ*` (`euler.tex:209`). -/
theorem euler_complex_hyperfinite_sin_im_eq_zero (N : HyperNat) (v : ℝ*) :
    (((hyperComplexNatPow
        (1 + Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N -
      hyperComplexNatPow
        (1 - Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N) /
      (2 * Hypercomplex.I))).im = 0 := by
  set Z : ℂ* :=
    hyperComplexNatPow (1 + Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N
  have hconj :
      hyperComplexNatPow (1 - Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N =
        star Z := by
    rw [← star_hyperComplex_euler_base N v, ← hyperComplexNatPow_star]
  rw [hconj, show (2 : ℂ*) = 1 + 1 by norm_num, Hypercomplex.div_im]
  simp [Hypercomplex.re_sub, Hypercomplex.re_star, Hypercomplex.im_mul, Hypercomplex.re_mul]

private theorem isFinite_mk_starCos_starSin (v : ℝ*) :
    Hypercomplex.IsFinite (Hypercomplex.mk (starCos v) (starSin v)) := by
  rw [Hypercomplex.isFinite_iff_re_im, Hypercomplex.re_mk, Hypercomplex.im_mk,
    ← mem_finiteSet_iff_archimedeanClass_nonneg, ← mem_finiteSet_iff_archimedeanClass_nonneg]
  exact ⟨⟨2, (abs_starCos_le_one v).trans_lt (by norm_num)⟩,
    ⟨2, (abs_starSin_le_one v).trans_lt (by norm_num)⟩⟩

private theorem isFinite_mk_starCos_neg_starSin (v : ℝ*) :
    Hypercomplex.IsFinite (Hypercomplex.mk (starCos v) (-starSin v)) := by
  rw [Hypercomplex.isFinite_iff_re_im, Hypercomplex.re_mk, Hypercomplex.im_mk,
    ← mem_finiteSet_iff_archimedeanClass_nonneg, ← mem_finiteSet_iff_archimedeanClass_nonneg]
  exact ⟨⟨2, (abs_starCos_le_one v).trans_lt (by norm_num)⟩,
    ⟨2, by rw [abs_neg]; exact (abs_starSin_le_one v).trans_lt (by norm_num)⟩⟩

/-- Euler's Chapter VIII § 138 hypercomplex cosine identity in `ℂ*`: for every infinite
`N : HyperNat` and every finite `v : ℝ*`,
`((1 + i v / N)^N + (1 - i v / N)^N) / 2 ≈ cos* v` (`euler.tex:208`). -/
theorem euler_complex_hyperfinite_cos_infinitelyClose {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) {v : ℝ*} (hv : v ∈ finiteSet ℝ*) :
    Hypercomplex.InfinitelyClose
      ((hyperComplexNatPow
          (1 + Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N +
        hyperComplexNatPow
          (1 - Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N) / 2)
      (starCos v : ℂ*) := by
  have hsum := Hypercomplex.infinitelyClose_add
    (euler_complex_hyperfinite_exp_pos_infinitelyClose hN hv)
    (euler_complex_hyperfinite_exp_neg_infinitelyClose hN hv)
  have hfin_half : Hypercomplex.IsFinite ((2 : ℂ*)⁻¹) := by
    rw [show (2 : ℂ*) = ((2 : ℂ) : ℂ*) from rfl, ← Hypercomplex.ofComplex_inv]
    exact Hypercomplex.isFinite_ofComplex _
  have hmul := Hypercomplex.infinitelyClose_mul_of_isFinite
    hfin_half ((isFinite_mk_starCos_starSin v).add (isFinite_mk_starCos_neg_starSin v))
    (Hypercomplex.infinitelyClose_refl _) hsum
  have hrhs :
      (2 : ℂ*)⁻¹ *
        (Hypercomplex.mk (starCos v) (starSin v) + Hypercomplex.mk (starCos v) (-starSin v)) =
        (starCos v : ℂ*) := by
    rw [inv_mul_eq_iff_eq_mul₀ (by norm_num : (2 : ℂ*) ≠ 0), show (2 : ℂ*) = 1 + 1 by norm_num]
    apply Hypercomplex.ext <;> simp [Hypercomplex.re_mul, Hypercomplex.im_mul]; ring
  rw [hrhs] at hmul
  simpa [div_eq_mul_inv, mul_comm] using hmul

/-- Euler's Chapter VIII § 138 hypercomplex sine identity in `ℂ*`: for every infinite
`N : HyperNat` and every finite `v : ℝ*`,
`((1 + i v / N)^N - (1 - i v / N)^N) / (2 * i) ≈ sin* v` (`euler.tex:209`). -/
theorem euler_complex_hyperfinite_sin_infinitelyClose {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) {v : ℝ*} (hv : v ∈ finiteSet ℝ*) :
    Hypercomplex.InfinitelyClose
      ((hyperComplexNatPow
          (1 + Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N -
        hyperComplexNatPow
          (1 - Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N) /
        (2 * Hypercomplex.I))
      (starSin v : ℂ*) := by
  have hdiff := Hypercomplex.infinitelyClose_add
    (euler_complex_hyperfinite_exp_pos_infinitelyClose hN hv)
    (by
      rw [Hypercomplex.infinitelyClose_def, show -hyperComplexNatPow
        (1 - Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N -
        -Hypercomplex.mk (starCos v) (-starSin v) =
        -(hyperComplexNatPow
          (1 - Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N -
          Hypercomplex.mk (starCos v) (-starSin v)) by ring]
      exact (euler_complex_hyperfinite_exp_neg_infinitelyClose hN hv).neg)
  have hfin_den : Hypercomplex.IsFinite ((2 * Hypercomplex.I)⁻¹) := by
    have h2i : (2 * Hypercomplex.I : ℂ*) = ((2 * Complex.I : ℂ) : ℂ*) := by
      rw [show (2 : ℂ*) = ((2 : ℂ) : ℂ*) from rfl, ← Hypercomplex.ofComplex_I,
        ← Hypercomplex.ofComplex_mul]
    rw [h2i, ← Hypercomplex.ofComplex_inv]
    exact Hypercomplex.isFinite_ofComplex _
  have hmul := Hypercomplex.infinitelyClose_mul_of_isFinite
    hfin_den ((isFinite_mk_starCos_starSin v).add (isFinite_mk_starCos_neg_starSin v).neg)
    (Hypercomplex.infinitelyClose_refl _) hdiff
  have hrhs :
      (2 * Hypercomplex.I)⁻¹ *
        (Hypercomplex.mk (starCos v) (starSin v) + -Hypercomplex.mk (starCos v) (-starSin v)) =
        (starSin v : ℂ*) := by
    rw [inv_mul_eq_iff_eq_mul₀ (mul_ne_zero (by norm_num) Hypercomplex.I_ne_zero),
      show (2 : ℂ*) = 1 + 1 by norm_num]
    apply Hypercomplex.ext <;> simp [Hypercomplex.re_mul, Hypercomplex.im_mul]; ring
  rw [hrhs] at hmul
  simpa [sub_eq_add_neg, div_eq_mul_inv, mul_comm] using hmul

/-- Real-part projection of Euler's hypercomplex cosine identity in `ℝ*`:
`(((1 + i v / N)^N + (1 - i v / N)^N) / 2).re ≈ cos* v` (`euler.tex:208`). -/
theorem euler_complex_hyperfinite_cos_re_infinitelyClose {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) {v : ℝ*} (hv : v ∈ finiteSet ℝ*) :
    infinitelyClose
      (((hyperComplexNatPow
          (1 + Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N +
        hyperComplexNatPow
          (1 - Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N) / 2)).re
      (starCos v) := by
  have h := Hypercomplex.isInfinitesimal_iff_re_im.1
    (euler_complex_hyperfinite_cos_infinitelyClose hN hv)
  rw [infinitelyClose_def, mem_infinitesimalSet_iff_archimedeanClass_pos]
  simpa [Hypercomplex.re_sub, Hypercomplex.re_ofHyperreal] using h.1

/-- Real-part projection of Euler's hypercomplex sine identity in `ℝ*`:
`(((1 + i v / N)^N - (1 - i v / N)^N) / (2 * i)).re ≈ sin* v` (`euler.tex:209`). -/
theorem euler_complex_hyperfinite_sin_re_infinitelyClose {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) {v : ℝ*} (hv : v ∈ finiteSet ℝ*) :
    infinitelyClose
      (((hyperComplexNatPow
          (1 + Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N -
        hyperComplexNatPow
          (1 - Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N) /
        (2 * Hypercomplex.I))).re
      (starSin v) := by
  have h := Hypercomplex.isInfinitesimal_iff_re_im.1
    (euler_complex_hyperfinite_sin_infinitelyClose hN hv)
  rw [infinitelyClose_def, mem_infinitesimalSet_iff_archimedeanClass_pos]
  simpa [Hypercomplex.re_sub, Hypercomplex.re_ofHyperreal] using h.1

private theorem stdPart_eq_of_infinitelyClose_ofComplex {z : ℂ*} {c : ℂ}
    (hc : Hypercomplex.InfinitelyClose z (c : ℂ*)) : Hypercomplex.stdPart z = c := by
  have hfin : Hypercomplex.IsFinite z := by
    rw [← sub_add_cancel z (c : ℂ*)]
    exact hc.isFinite.add (Hypercomplex.isFinite_ofComplex c)
  exact (Hypercomplex.stdPart_eq_iff_infinitelyClose hfin).2 hc

/-- Complex standard part of Euler's hypercomplex cosine average for standard `v : ℝ`
(`euler.tex:208`). -/
theorem stdPart_euler_complex_hyperfinite_cos {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) (v : ℝ) :
    Hypercomplex.stdPart
      ((hyperComplexNatPow
          (1 + Hypercomplex.I * ((v : ℝ*) : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N +
        hyperComplexNatPow
          (1 - Hypercomplex.I * ((v : ℝ*) : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N) / 2) =
      (Real.cos v : ℂ) := by
  have hclose := euler_complex_hyperfinite_cos_infinitelyClose hN (coe_mem_finiteSet v)
  rw [starCos_coe, ← Hypercomplex.ofComplex_ofReal] at hclose
  exact stdPart_eq_of_infinitelyClose_ofComplex hclose

/-- Complex standard part of Euler's hypercomplex sine average for standard `v : ℝ`
(`euler.tex:209`). -/
theorem stdPart_euler_complex_hyperfinite_sin {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) (v : ℝ) :
    Hypercomplex.stdPart
      ((hyperComplexNatPow
          (1 + Hypercomplex.I * ((v : ℝ*) : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N -
        hyperComplexNatPow
          (1 - Hypercomplex.I * ((v : ℝ*) : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N) /
        (2 * Hypercomplex.I)) =
      (Real.sin v : ℂ) := by
  have hclose := euler_complex_hyperfinite_sin_infinitelyClose hN (coe_mem_finiteSet v)
  rw [starSin_coe, ← Hypercomplex.ofComplex_ofReal] at hclose
  exact stdPart_eq_of_infinitelyClose_ofComplex hclose

/-- Real standard part of the real projection of Euler's hypercomplex cosine average for standard
`v : ℝ` (`euler.tex:208`). -/
theorem stdPart_euler_complex_hyperfinite_cos_re {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) (v : ℝ) :
    ArchimedeanClass.stdPart
      (((hyperComplexNatPow
          (1 + Hypercomplex.I * ((v : ℝ*) : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N +
        hyperComplexNatPow
          (1 - Hypercomplex.I * ((v : ℝ*) : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N) / 2)).re =
      Real.cos v := by
  have h := congrArg Complex.re (stdPart_euler_complex_hyperfinite_cos hN v)
  simpa [Complex.cos_ofReal_re] using h

/-- Real standard part of the real projection of Euler's hypercomplex sine average for standard
`v : ℝ` (`euler.tex:209`). -/
theorem stdPart_euler_complex_hyperfinite_sin_re {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) (v : ℝ) :
    ArchimedeanClass.stdPart
      (((hyperComplexNatPow
          (1 + Hypercomplex.I * ((v : ℝ*) : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N -
        hyperComplexNatPow
          (1 - Hypercomplex.I * ((v : ℝ*) : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N) /
        (2 * Hypercomplex.I))).re =
      Real.sin v := by
  have h := congrArg Complex.re (stdPart_euler_complex_hyperfinite_sin hN v)
  simpa [Complex.sin_ofReal_re] using h

end HypercomplexEulerFormulas

end

end Papers.arxiv_2304_01353
