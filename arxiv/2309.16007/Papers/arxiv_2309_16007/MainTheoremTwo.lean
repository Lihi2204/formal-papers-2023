module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Muhammet Boran, John Byun, Zhangze Li, Steven J. Miller, Stephanie Reyes, "Sums of Powers of
Primes in Arithmetic Progression", arXiv:2309.16007 (v1), https://arxiv.org/abs/2309.16007v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2309_16007.MainTheoremOne
public import Papers.arxiv_2309_16007.MertensAP

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor

/-!
# Main Theorem 2: Net Error Integral, Sign Bias, and Relative Error Asymptotics

This module formalizes Theorem 1.2, its sign inequalities (lines 267–268), Remark 1 and Appendix
3.1 relative-error properties, and joint intended-domain witnesses for the parameter pairs
`(m, n) ∈ {(4,1), (4,3), (5,1), (5,3)}` and exponents `k ∈ {1, 1/2, -1/10, -1/12}` of
Boran--Byun--Li--Miller--Reyes (`arXiv:2309.16007v1`).

## Main declarations

- `Papers.arxiv_2309_16007.integral_one_to_rpow_primeCountingAP_div_rpow_eq`,
  `Papers.arxiv_2309_16007.integral_one_to_primeCountingAP_div_sq_eq`,
  `Papers.arxiv_2309_16007.integral_one_to_primeCountingAP_rpow_div_rpow_eq`,
  `Papers.arxiv_2309_16007.integral_one_to_primePowerSumAP_div_rpow_eq`: finite-horizon `[1, x]`
  integral identities via substitution and Abel summation (`main.tex`, lines 518–534).
- `Papers.arxiv_2309_16007.tendsto_integral_primePowerSumAP_sub_primeCountingAP_div_rpow`: improper
  integral convergence `∫_1^x (π_k(t; m, n) - π(t^(k+1); m, n)) / t^(k+2) dt → -log(k+1) /
  ((k+1) φ(m))` as `x → ∞`.
- `Papers.arxiv_2309_16007.integrableOn_Ioi_primePowerSumAP_sub_primeCountingAP_div_rpow`,
  `Papers.arxiv_2309_16007.integral_Ioi_primePowerSumAP_sub_primeCountingAP_div_rpow`: Lebesgue
  integrability on `(1, ∞)` and Theorem 1.2.
- `Papers.arxiv_2309_16007.integral_Ioi_primePowerSumAP_sub_primeCountingAP_neg_of_pos`,
  `Papers.arxiv_2309_16007.integral_Ioi_primePowerSumAP_sub_primeCountingAP_pos_of_neg`,
  `Papers.arxiv_2309_16007.integral_Ioi_primePowerSumAP_sub_primeCountingAP_zero`: net sign biases
  for `k > 0`, `-1 < k < 0`, and `k = 0` (`main.tex`, lines 267–268).
- `Papers.arxiv_2309_16007.primeAPRelError_pos_iff`,
  `Papers.arxiv_2309_16007.primeAPRelError_neg_iff`,
  `Papers.arxiv_2309_16007.primeAPRelError_tendsto_zero`: sign characterization and vanishing limit
  of `primeAPRelError` (Appendix 3.1).
- `Papers.arxiv_2309_16007.benchmark_examples_satisfy_theorems`: joint intended-domain verification
  on the sixteen `(m, n, k)` benchmark parameter combinations from Appendix 3.1.

## Source correspondence

`main.tex` (`arXiv:2309.16007v1`):
- Theorem 1.2 (lines 259–270) and Section 2.2.2 (lines 495–538):
  `integral_one_to_primeCountingAP_rpow_div_rpow_eq`,
  `integral_one_to_primePowerSumAP_div_rpow_eq`,
  `tendsto_integral_primePowerSumAP_sub_primeCountingAP_div_rpow`,
  `integral_Ioi_primePowerSumAP_sub_primeCountingAP_div_rpow`, and sign lemmas. (In the
  intermediate proof step at `main.tex` line 533, `log log(x^{k+1})` appears as a typographical slip
  for `log log x`; the formalization proves the exact `log log x` asymptotic.)
- Remark 1 (lines 272–279) and Appendix 3.1 (lines 541–1039): `primeAPRelError_pos_iff`,
  `primeAPRelError_neg_iff`, `primeAPRelError_tendsto_zero`,
  `benchmark_examples_satisfy_theorems`.
-/

public section

namespace Papers.arxiv_2309_16007

open Asymptotics Filter MeasureTheory
open scoped Topology

/-! ### Measurability and interval integrability helpers -/

private lemma measurable_primeCountingAP (m n : ℕ) :
    Measurable (fun t : ℝ ↦ (primeCountingAP t m n : ℝ)) := by
  have h : (fun t : ℝ ↦ (primeCountingAP t m n : ℝ)) =
      (fun j : ℕ ↦
        (((Nat.primesLE j).filter (fun p ↦ p ≡ n [MOD m])).card : ℝ)) ∘
        (fun t : ℝ ↦ ⌊t⌋₊) := by
    ext t
    simp only [Function.comp_apply, primeCountingAP_def, primesAP_def]
  rw [h]
  exact (measurable_of_countable _).comp Nat.measurable_floor

private lemma measurable_primePowerSumAP (k : ℝ) (m n : ℕ) :
    Measurable (fun t : ℝ ↦ primePowerSumAP k t m n) := by
  have h : (fun t : ℝ ↦ primePowerSumAP k t m n) =
      (fun j : ℕ ↦
        ∑ p ∈ (Nat.primesLE j).filter (fun p ↦ p ≡ n [MOD m]), (p : ℝ) ^ k) ∘
        (fun t : ℝ ↦ ⌊t⌋₊) := by
    ext t
    simp only [Function.comp_apply, primePowerSumAP_def, primesAP_def]
  rw [h]
  exact (measurable_of_countable _).comp Nat.measurable_floor

private lemma intervalIntegrable_primeCountingAP_div_sq {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (m n : ℕ) :
    IntervalIntegrable (fun u : ℝ ↦ (primeCountingAP u m n : ℝ) / u ^ 2) volume a b := by
  have hmono : Monotone (fun u : ℝ ↦ (primeCountingAP u m n : ℝ)) :=
    fun _ _ hxy ↦ Nat.cast_le.mpr (primeCountingAP_mono hxy m n)
  have hcont : ContinuousOn (fun u : ℝ ↦ (u ^ 2)⁻¹) (Set.uIcc a b) := by
    refine ContinuousOn.inv₀ (continuousOn_id.pow 2) fun u hu ↦ ?_
    rw [Set.mem_uIcc] at hu
    have hu1 : 1 ≤ u := by rcases hu with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    exact pow_ne_zero 2 (by linarith)
  simpa only [div_eq_mul_inv] using
    (hmono.intervalIntegrable (a := a) (b := b)).mul_continuousOn hcont

private lemma intervalIntegrable_primeCountingAP_rpow_div_rpow {k : ℝ} (hk : -1 < k)
    {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (m n : ℕ) :
    IntervalIntegrable
      (fun t : ℝ ↦ (primeCountingAP (t ^ (k + 1)) m n : ℝ) / t ^ (k + 2)) volume a b := by
  have hk1 : 0 ≤ k + 1 := by linarith
  have hmono : MonotoneOn (fun t : ℝ ↦ (primeCountingAP (t ^ (k + 1)) m n : ℝ)) (Set.uIcc a b) := by
    intro t₁ ht₁ t₂ ht₂ hle
    rw [Set.mem_uIcc] at ht₁ ht₂
    have ht₁0 : 0 ≤ t₁ := by rcases ht₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    have hrpow : t₁ ^ (k + 1) ≤ t₂ ^ (k + 1) := Real.rpow_le_rpow ht₁0 hle hk1
    exact Nat.cast_le.mpr (primeCountingAP_mono hrpow m n)
  have hcont : ContinuousOn (fun t : ℝ ↦ (t ^ (k + 2))⁻¹) (Set.uIcc a b) := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    have ht1 : 1 ≤ t := by rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    have ht0 : t ≠ 0 := by linarith
    have hpow : ContinuousAt (fun s : ℝ ↦ s ^ (k + 2)) t :=
      Real.continuousAt_rpow_const t (k + 2) (Or.inl ht0)
    exact (hpow.inv₀ (Real.rpow_pos_of_pos (by linarith) (k + 2)).ne').continuousWithinAt
  simpa only [div_eq_mul_inv] using hmono.intervalIntegrable.mul_continuousOn hcont

private lemma intervalIntegrable_primePowerSumAP_div_rpow (k : ℝ) {a b : ℝ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (m n : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ primePowerSumAP k t m n / t ^ (k + 2)) volume a b := by
  have hmono : Monotone (fun t : ℝ ↦ primePowerSumAP k t m n) :=
    fun _ _ hxy ↦ primePowerSumAP_mono k hxy m n
  have hcont : ContinuousOn (fun t : ℝ ↦ (t ^ (k + 2))⁻¹) (Set.uIcc a b) := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    have ht1 : 1 ≤ t := by rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    have ht0 : t ≠ 0 := by linarith
    have hpow : ContinuousAt (fun s : ℝ ↦ s ^ (k + 2)) t :=
      Real.continuousAt_rpow_const t (k + 2) (Or.inl ht0)
    exact (hpow.inv₀ (Real.rpow_pos_of_pos (by linarith) (k + 2)).ne').continuousWithinAt
  simpa only [div_eq_mul_inv] using
    (hmono.intervalIntegrable (a := a) (b := b)).mul_continuousOn hcont

/-! ### Finite-horizon `[1, x]` integral identities -/

/-- Substitution `u = t^(k+1)`: for `k > -1`, `x ≥ 1`, and `m, n : ℕ`,
`∫ t in 1..x, π(t^(k+1); m, n) / t^(k+2) =
  (1 / (k + 1)) * ∫ u in 1..(x^(k+1)), π(u; m, n) / u^2`. -/
theorem integral_one_to_rpow_primeCountingAP_div_rpow_eq {k : ℝ} (hk : -1 < k) {x : ℝ}
    (hx : 1 ≤ x) (m n : ℕ) :
    ∫ t in (1 : ℝ)..x, (primeCountingAP (t ^ (k + 1)) m n : ℝ) / t ^ (k + 2) =
      (1 / (k + 1)) * ∫ u in (1 : ℝ)..(x ^ (k + 1)), (primeCountingAP u m n : ℝ) / u ^ 2 := by
  have hk1 : 0 < k + 1 := by linarith
  have hf_cont : ContinuousOn (fun t : ℝ ↦ t ^ (k + 1)) (Set.uIcc (1 : ℝ) x) := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    exact (Real.continuousAt_rpow_const t (k + 1) (Or.inl (by linarith [ht.1]))).continuousWithinAt
  have hff' : ∀ t ∈ Set.Ioo (min (1 : ℝ) x) (max (1 : ℝ) x),
      HasDerivAt (fun s : ℝ ↦ s ^ (k + 1)) ((k + 1) * t ^ k) t := fun t ht ↦ by
    have ht1 : 1 < t := by simpa [min_eq_left hx, max_eq_right hx] using ht.1
    simpa [add_sub_cancel_right] using
      Real.hasDerivAt_rpow_const (p := k + 1) (Or.inl (by linarith : t ≠ 0))
  have hf'_nn : ∀ t ∈ Set.Ioo (min (1 : ℝ) x) (max (1 : ℝ) x), 0 ≤ (k + 1) * t ^ k := fun t ht ↦ by
    have ht1 : 1 < t := by simpa [min_eq_left hx, max_eq_right hx] using ht.1
    exact mul_nonneg hk1.le (Real.rpow_nonneg (by linarith) k)
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (1 : ℝ)) (b := x) (f := fun t : ℝ ↦ t ^ (k + 1))
    (f' := fun t : ℝ ↦ (k + 1) * t ^ k)
    (g := fun u : ℝ ↦ (primeCountingAP u m n : ℝ) / u ^ 2)
    hf_cont hff' hf'_nn
  rw [Real.one_rpow] at hcov
  simp only [Function.comp_apply] at hcov
  have hcongr : ∫ t in (1 : ℝ)..x,
      ((primeCountingAP (t ^ (k + 1)) m n : ℝ) / (t ^ (k + 1)) ^ 2) * ((k + 1) * t ^ k) =
      (k + 1) * ∫ t in (1 : ℝ)..x, (primeCountingAP (t ^ (k + 1)) m n : ℝ) / t ^ (k + 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hpow2 : (t ^ (k + 1)) ^ 2 = t ^ (2 * k + 2) := by
      rw [← Real.rpow_natCast (t ^ (k + 1)) 2, ← Real.rpow_mul ht_pos.le]
      congr 1; push_cast; ring
    have hsub_pow : t ^ k / t ^ (2 * k + 2) = (t ^ (k + 2))⁻¹ := by
      rw [← Real.rpow_sub ht_pos, show k - (2 * k + 2) = -(k + 2) by ring,
        Real.rpow_neg ht_pos.le]
    rw [hpow2]
    calc
      (primeCountingAP (t ^ (k + 1)) m n : ℝ) / t ^ (2 * k + 2) * ((k + 1) * t ^ k)
        = (k + 1) * ((primeCountingAP (t ^ (k + 1)) m n : ℝ) * (t ^ k / t ^ (2 * k + 2))) := by
            ring
      _ = (k + 1) * ((primeCountingAP (t ^ (k + 1)) m n : ℝ) / t ^ (k + 2)) := by
            rw [hsub_pow, ← div_eq_mul_inv]
  rw [hcongr] at hcov
  rw [← hcov, ← mul_assoc, one_div, inv_mul_cancel₀ hk1.ne', one_mul]

/-- Abel summation identity for `π(u; m, n) / u^2`: for `Y > 1` and `m, n : ℕ`,
`∫ u in 1..Y, π(u; m, n) / u^2 = -π(Y; m, n) / Y + ∑_{p ≤ Y, p ≡ n [MOD m]} 1 / p`. -/
theorem integral_one_to_primeCountingAP_div_sq_eq {Y : ℝ} (hY : 1 < Y) (m n : ℕ) :
    ∫ u in (1 : ℝ)..Y, (primeCountingAP u m n : ℝ) / u ^ 2 =
      -(primeCountingAP Y m n : ℝ) / Y + ∑ p ∈ primesAP Y m n, (1 : ℝ) / (p : ℝ) := by
  let a : ℕ → ℝ := fun j ↦ if j.Prime ∧ j ≡ n [MOD m] then 1 else 0
  have hpartial : ∀ t : ℝ, partialSum a t = (primeCountingAP t m n : ℝ) := by
    intro t
    rw [partialSum_def, primeCountingAP_def, primesAP_def, Nat.primesLE_eq_filter_Icc_one,
      Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [a]
    split_ifs <;> simp_all
  have hf_diff : ContDiffOn ℝ 1 (fun u : ℝ ↦ u⁻¹) (Set.Icc (1 : ℝ) Y) := by
    intro u hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    exact (contDiffAt_id.inv hu0).contDiffWithinAt
  have habel := abel_summation_formula a (f := fun u : ℝ ↦ u⁻¹) (x := 1) (y := Y) hY hf_diff
  have hlhs : ∑ j ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun j : ℕ ↦ (1 : ℝ) < (j : ℝ)),
      a j * (j : ℝ)⁻¹ = ∑ p ∈ primesAP Y m n, (1 : ℝ) / (p : ℝ) := by
    have hfilt : (Finset.Icc 1 ⌊Y⌋₊).filter (fun j : ℕ ↦ (1 : ℝ) < (j : ℝ)) =
        (Finset.Icc 1 ⌊Y⌋₊).erase 1 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hj1, hjY⟩, h1j⟩
        have hj1' : 1 < j := by exact_mod_cast h1j
        exact ⟨by omega, hj1, hjY⟩
      · rintro ⟨hne1, hj1, hjY⟩
        have h1j : 1 < j := by omega
        exact ⟨⟨hj1, hjY⟩, by exact_mod_cast h1j⟩
    have h1_zero : a 1 * ((1 : ℕ) : ℝ)⁻¹ = 0 := by simp [a, Nat.not_prime_one]
    have hsum_add : ∑ j ∈ (Finset.Icc 1 ⌊Y⌋₊).erase 1, a j * (j : ℝ)⁻¹ =
        ∑ j ∈ Finset.Icc 1 ⌊Y⌋₊, a j * (j : ℝ)⁻¹ := by
      by_cases h1 : 1 ∈ Finset.Icc 1 ⌊Y⌋₊
      · rw [← Finset.add_sum_erase _ _ h1, h1_zero, zero_add]
      · rw [Finset.erase_eq_of_notMem h1]
    rw [hfilt, hsum_add, primesAP_def, Nat.primesLE_eq_filter_Icc_one,
      Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [a]
    split_ifs <;> simp_all [one_div]
  have hint_eq : ∫ u in (1 : ℝ)..Y, partialSum a u * deriv (fun v : ℝ ↦ v⁻¹) u =
      -(∫ u in (1 : ℝ)..Y, (primeCountingAP u m n : ℝ) / u ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with u hu
    rw [Set.uIoc_of_le hY.le] at hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    have hdu : HasDerivAt (fun v : ℝ ↦ v⁻¹) (-(u ^ 2)⁻¹) u := by
      simpa using hasDerivAt_inv hu0
    rw [hpartial u, hdu.deriv]
    ring
  rw [hlhs, hpartial Y, hpartial 1, primeCountingAP_of_lt_two one_lt_two, Nat.cast_zero,
    zero_mul, sub_zero, hint_eq, sub_neg_eq_add] at habel
  have hdiv : (primeCountingAP Y m n : ℝ) * Y⁻¹ = (primeCountingAP Y m n : ℝ) / Y :=
    (div_eq_mul_inv _ _).symm
  have hneg_div : -(primeCountingAP Y m n : ℝ) / Y = -((primeCountingAP Y m n : ℝ) / Y) :=
    neg_div _ _
  linarith [habel, hdiv, hneg_div]

/-- Finite-horizon evaluation of `∫ t in 1..x, π(t^(k+1); m, n) / t^(k+2)`: for `k > -1`,
`x > 1`, and `m, n : ℕ`,
`∫ t in 1..x, π(t^(k+1); m, n) / t^(k+2) =
  -π(x^(k+1); m, n) / ((k + 1) * x^(k+1)) +
    (1 / (k + 1)) * ∑_{p ≤ x^(k+1), p ≡ n [MOD m]} 1 / p`. -/
theorem integral_one_to_primeCountingAP_rpow_div_rpow_eq {k : ℝ} (hk : -1 < k) {x : ℝ}
    (hx : 1 < x) (m n : ℕ) :
    ∫ t in (1 : ℝ)..x, (primeCountingAP (t ^ (k + 1)) m n : ℝ) / t ^ (k + 2) =
      -(primeCountingAP (x ^ (k + 1)) m n : ℝ) / ((k + 1) * x ^ (k + 1)) +
        (1 / (k + 1)) * ∑ p ∈ primesAP (x ^ (k + 1)) m n, (1 : ℝ) / (p : ℝ) := by
  have hk1 : 0 < k + 1 := by linarith
  have hx_pos : 0 < x := by linarith
  have hxpow : 1 < x ^ (k + 1) := Real.one_lt_rpow hx hk1
  rw [integral_one_to_rpow_primeCountingAP_div_rpow_eq hk hx.le m n,
    integral_one_to_primeCountingAP_div_sq_eq hxpow m n]
  field_simp [hk1.ne', (Real.rpow_pos_of_pos hx_pos (k + 1)).ne']

/-- Abel summation identity for `∫ t in 1..x, π_k(t; m, n) / t^(k+2)`: for `k > -1`, `x > 1`,
and `m, n : ℕ`, `∫ t in 1..x, π_k(t; m, n) / t^(k+2) =
  -π_k(x; m, n) / ((k + 1) * x^(k+1)) + (1 / (k + 1)) * ∑_{p ≤ x, p ≡ n [MOD m]} 1 / p`. -/
theorem integral_one_to_primePowerSumAP_div_rpow_eq {k : ℝ} (hk : -1 < k) {x : ℝ}
    (hx : 1 < x) (m n : ℕ) :
    ∫ t in (1 : ℝ)..x, primePowerSumAP k t m n / t ^ (k + 2) =
      -primePowerSumAP k x m n / ((k + 1) * x ^ (k + 1)) +
        (1 / (k + 1)) * ∑ p ∈ primesAP x m n, (1 : ℝ) / (p : ℝ) := by
  have hk1 : 0 < k + 1 := by linarith
  let a : ℕ → ℝ := fun j ↦ if j.Prime ∧ j ≡ n [MOD m] then (j : ℝ) ^ k else 0
  have hpartial : ∀ t : ℝ, partialSum a t = primePowerSumAP k t m n := by
    intro t
    rw [partialSum_def, primePowerSumAP_def, primesAP_def, Nat.primesLE_eq_filter_Icc_one,
      Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [a]
    split_ifs <;> simp_all
  have hf_diff : ContDiffOn ℝ 1 (fun t : ℝ ↦ t ^ (-(k + 1))) (Set.Icc (1 : ℝ) x) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (Real.contDiffAt_rpow_const (p := -(k + 1)) (Or.inl ht0)).contDiffWithinAt
  have habel := abel_summation_formula a (f := fun t : ℝ ↦ t ^ (-(k + 1))) (x := 1) (y := x)
    hx hf_diff
  have hlhs : ∑ j ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun j : ℕ ↦ (1 : ℝ) < (j : ℝ)),
      a j * (j : ℝ) ^ (-(k + 1)) = ∑ p ∈ primesAP x m n, (1 : ℝ) / (p : ℝ) := by
    have hfilt : (Finset.Icc 1 ⌊x⌋₊).filter (fun j : ℕ ↦ (1 : ℝ) < (j : ℝ)) =
        (Finset.Icc 1 ⌊x⌋₊).erase 1 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hj1, hjx⟩, h1j⟩
        have hj1' : 1 < j := by exact_mod_cast h1j
        exact ⟨by omega, hj1, hjx⟩
      · rintro ⟨hne1, hj1, hjx⟩
        have h1j : 1 < j := by omega
        exact ⟨⟨hj1, hjx⟩, by exact_mod_cast h1j⟩
    have h1_zero : a 1 * ((1 : ℕ) : ℝ) ^ (-(k + 1)) = 0 := by simp [a, Nat.not_prime_one]
    have hsum_add : ∑ j ∈ (Finset.Icc 1 ⌊x⌋₊).erase 1, a j * (j : ℝ) ^ (-(k + 1)) =
        ∑ j ∈ Finset.Icc 1 ⌊x⌋₊, a j * (j : ℝ) ^ (-(k + 1)) := by
      by_cases h1 : 1 ∈ Finset.Icc 1 ⌊x⌋₊
      · rw [← Finset.add_sum_erase _ _ h1, h1_zero, zero_add]
      · rw [Finset.erase_eq_of_notMem h1]
    rw [hfilt, hsum_add, primesAP_def, Nat.primesLE_eq_filter_Icc_one,
      Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    dsimp only [a]
    by_cases hcond : j.Prime ∧ j ≡ n [MOD m]
    · rcases hcond with ⟨hp, hm'⟩
      simp only [hp, hm', and_self, ↓reduceIte]
      rw [← Real.rpow_add hj_pos, show k + -(k + 1) = -1 by ring, Real.rpow_neg_one, one_div]
    · simp only [hcond, ↓reduceIte, zero_mul]
      split_ifs with hp hm'
      · exact absurd ⟨hp, hm'⟩ hcond
      · rfl
      · rfl
  have hint_eq : ∫ t in (1 : ℝ)..x, partialSum a t * deriv (fun u : ℝ ↦ u ^ (-(k + 1))) t =
      -(k + 1) * (∫ t in (1 : ℝ)..x, primePowerSumAP k t m n / t ^ (k + 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le hx.le] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hdt : HasDerivAt (fun u : ℝ ↦ u ^ (-(k + 1))) (-(k + 1) * t ^ (-(k + 1) - 1)) t :=
      Real.hasDerivAt_rpow_const (p := -(k + 1)) (Or.inl ht_pos.ne')
    rw [hpartial t, hdt.deriv, show -(k + 1) - 1 = -(k + 2) by ring, Real.rpow_neg ht_pos.le]
    ring
  rw [hlhs, hpartial x, hpartial 1, primePowerSumAP_of_lt_two k one_lt_two, zero_mul, sub_zero,
    hint_eq] at habel
  have hpow_neg : x ^ (-(k + 1)) = (x ^ (k + 1))⁻¹ := Real.rpow_neg (by linarith) (k + 1)
  have hscale :
      primePowerSumAP k x m n * x ^ (-(k + 1)) -
          -(k + 1) * (∫ t in (1 : ℝ)..x, primePowerSumAP k t m n / t ^ (k + 2)) =
        ∑ p ∈ primesAP x m n, (1 : ℝ) / (p : ℝ) := habel.symm
  have hmul_inv : (k + 1) * (∫ t in (1 : ℝ)..x, primePowerSumAP k t m n / t ^ (k + 2)) =
      -(primePowerSumAP k x m n / x ^ (k + 1)) + ∑ p ∈ primesAP x m n, (1 : ℝ) / (p : ℝ) := by
    rw [hpow_neg, ← div_eq_mul_inv] at hscale
    linarith
  calc
    ∫ t in (1 : ℝ)..x, primePowerSumAP k t m n / t ^ (k + 2)
      = (k + 1)⁻¹ * ((k + 1) * ∫ t in (1 : ℝ)..x, primePowerSumAP k t m n / t ^ (k + 2)) := by
          field_simp [hk1.ne']
    _ = (k + 1)⁻¹ *
          (-(primePowerSumAP k x m n / x ^ (k + 1)) +
            ∑ p ∈ primesAP x m n, (1 : ℝ) / (p : ℝ)) := by rw [hmul_inv]
    _ = -primePowerSumAP k x m n / ((k + 1) * x ^ (k + 1)) +
          (1 / (k + 1)) * ∑ p ∈ primesAP x m n, (1 : ℝ) / (p : ℝ) := by
          field_simp [hk1.ne']

/-! ### Improper and Lebesgue net error integrals and sign biases -/

private lemma tendsto_primeCountingAP_div_atTop {m n : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime m n) :
    Filter.Tendsto (fun y : ℝ ↦ (primeCountingAP y m n : ℝ) / y) Filter.atTop (nhds 0) := by
  have heq := primeCountingAP_isEquivalent_div_log hm hcop
  have hlog : (fun y : ℝ ↦ y / ((m.totient : ℝ) * Real.log y)) =o[Filter.atTop] id := by
    have hinv : Filter.Tendsto (fun y : ℝ ↦ 1 / ((m.totient : ℝ) * Real.log y))
        Filter.atTop (nhds 0) := by
      have htot : 0 < (m.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
      exact tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.const_mul_atTop htot)
    refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy hy0
      exact absurd hy0 hy.ne'
    · refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      simp only [id_eq]
      field_simp [hy.ne']
  have ho := heq.isBigO.trans_isLittleO hlog
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mp ho |>.congr' ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy hy0
    exact absurd hy0 hy.ne'
  · filter_upwards with y; rfl

/-- Improper integral convergence of the weighted prime-power error: for `k > -1` and coprime
`m, n : ℕ` with `0 < m`,
`∫_1^x (π_k(t; m, n) - π(t^(k+1); m, n)) / t^(k+2) dt → -log(k + 1) / ((k + 1) φ(m))` as `x → ∞`. -/
theorem tendsto_integral_primePowerSumAP_sub_primeCountingAP_div_rpow {k : ℝ} (hk : -1 < k)
    {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    Filter.Tendsto
      (fun x : ℝ ↦
        ∫ t in (1 : ℝ)..x,
          (primePowerSumAP k t m n - (primeCountingAP (t ^ (k + 1)) m n : ℝ)) / t ^ (k + 2))
      Filter.atTop (nhds (-Real.log (k + 1) / ((k + 1) * (m.totient : ℝ)))) := by
  have hk1 : 0 < k + 1 := by linarith
  have htot : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  obtain ⟨B, hB⟩ := exists_tendsto_sum_inv_prime_ap_sub_log_log hm hcop
  have hB' : Filter.Tendsto
      (fun y : ℝ ↦
        (∑ p ∈ primesAP y m n, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y) / (m.totient : ℝ))
      Filter.atTop (nhds B) := by
    refine hB.congr fun y ↦ ?_
    rw [primesAP_def]
  have hrpow_top : Filter.Tendsto (fun x : ℝ ↦ x ^ (k + 1)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hk1
  have hB_rpow : Filter.Tendsto
      (fun x : ℝ ↦
        (∑ p ∈ primesAP (x ^ (k + 1)) m n, (1 : ℝ) / (p : ℝ)) -
          Real.log (Real.log (x ^ (k + 1))) / (m.totient : ℝ))
      Filter.atTop (nhds B) := hB'.comp hrpow_top
  have hsum_diff : Filter.Tendsto
      (fun x : ℝ ↦
        (1 / (k + 1)) *
          ((∑ p ∈ primesAP x m n, (1 : ℝ) / (p : ℝ)) -
            ∑ p ∈ primesAP (x ^ (k + 1)) m n, (1 : ℝ) / (p : ℝ)))
      Filter.atTop (nhds (-Real.log (k + 1) / ((k + 1) * (m.totient : ℝ)))) := by
    have h0 : Filter.Tendsto
        (fun x : ℝ ↦
          (1 / (k + 1)) *
            (((∑ p ∈ primesAP x m n, (1 : ℝ) / (p : ℝ)) -
                Real.log (Real.log x) / (m.totient : ℝ)) -
              ((∑ p ∈ primesAP (x ^ (k + 1)) m n, (1 : ℝ) / (p : ℝ)) -
                Real.log (Real.log (x ^ (k + 1))) / (m.totient : ℝ))) -
            Real.log (k + 1) / ((k + 1) * (m.totient : ℝ)))
        Filter.atTop (nhds ((1 / (k + 1)) * (B - B) -
          Real.log (k + 1) / ((k + 1) * (m.totient : ℝ)))) :=
      (((hB'.sub hB_rpow).const_mul (1 / (k + 1))).sub tendsto_const_nhds)
    rw [sub_self, mul_zero, zero_sub] at h0
    have h0' : Filter.Tendsto
        (fun x : ℝ ↦
          (1 / (k + 1)) *
            (((∑ p ∈ primesAP x m n, (1 : ℝ) / (p : ℝ)) -
                Real.log (Real.log x) / (m.totient : ℝ)) -
              ((∑ p ∈ primesAP (x ^ (k + 1)) m n, (1 : ℝ) / (p : ℝ)) -
                Real.log (Real.log (x ^ (k + 1))) / (m.totient : ℝ))) -
            Real.log (k + 1) / ((k + 1) * (m.totient : ℝ)))
        Filter.atTop (nhds (-Real.log (k + 1) / ((k + 1) * (m.totient : ℝ)))) := by
      simpa [neg_div] using h0
    refine h0'.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos hx
    rw [Real.log_rpow hx_pos (k + 1), Real.log_mul hk1.ne' hlog_pos.ne']
    field_simp [hk1.ne', htot.ne']
    ring
  have hpi_rpow_lim : Filter.Tendsto
      (fun x : ℝ ↦ (primeCountingAP (x ^ (k + 1)) m n : ℝ) / ((k + 1) * x ^ (k + 1)))
      Filter.atTop (nhds 0) := by
    have h1 := ((tendsto_primeCountingAP_div_atTop (n := n) hm hcop).comp hrpow_top).const_mul
      (1 / (k + 1))
    rw [mul_zero] at h1
    refine h1.congr fun x ↦ ?_
    simp only [Function.comp_apply]
    rw [one_div, inv_mul_eq_div, div_div, mul_comm]
  have hpi_k_lim : Filter.Tendsto
      (fun x : ℝ ↦ primePowerSumAP k x m n / ((k + 1) * x ^ (k + 1)))
      Filter.atTop (nhds 0) := by
    have heq := primePowerSumAP_isEquivalent_primeCountingAP hk hm hcop
    have h0 : Filter.Tendsto
        (fun x : ℝ ↦
          (primePowerSumAP k x m n - (primeCountingAP (x ^ (k + 1)) m n : ℝ)) /
            ((k + 1) * x ^ (k + 1)))
        Filter.atTop (nhds 0) := by
      have ho_id :
          (fun x : ℝ ↦
              primePowerSumAP k x m n - (primeCountingAP (x ^ (k + 1)) m n : ℝ))
            =o[Filter.atTop] (fun x : ℝ ↦ (k + 1) * x ^ (k + 1)) := by
        have hcomp :
            (fun x : ℝ ↦ (primeCountingAP (x ^ (k + 1)) m n : ℝ)) =o[Filter.atTop]
              (fun x : ℝ ↦ (k + 1) * x ^ (k + 1)) := by
          have hdiv0 := hpi_rpow_lim
          refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr hdiv0
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h0
          exact absurd h0 (mul_pos hk1 (Real.rpow_pos_of_pos hx _)).ne'
        exact heq.isLittleO.trans hcomp
      refine (Asymptotics.isLittleO_iff_tendsto' ?_).mp ho_id
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h0
      exact absurd h0 (mul_pos hk1 (Real.rpow_pos_of_pos hx _)).ne'
    have hadd := h0.add hpi_rpow_lim
    rw [zero_add] at hadd
    exact hadd.congr fun x ↦ by ring
  have hcomb := (hpi_rpow_lim.sub hpi_k_lim).add hsum_diff
  rw [sub_self, zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have h1 := intervalIntegrable_primePowerSumAP_div_rpow k le_rfl hx.le m n
  have h2 := intervalIntegrable_primeCountingAP_rpow_div_rpow hk le_rfl hx.le m n
  have hsub_int :
      ∫ t in (1 : ℝ)..x,
          (primePowerSumAP k t m n - (primeCountingAP (t ^ (k + 1)) m n : ℝ)) / t ^ (k + 2) =
        (∫ t in (1 : ℝ)..x, primePowerSumAP k t m n / t ^ (k + 2)) -
          ∫ t in (1 : ℝ)..x, (primeCountingAP (t ^ (k + 1)) m n : ℝ) / t ^ (k + 2) := by
    have hfun : (fun t : ℝ ↦
        (primePowerSumAP k t m n - (primeCountingAP (t ^ (k + 1)) m n : ℝ)) / t ^ (k + 2)) =
        fun t : ℝ ↦
          primePowerSumAP k t m n / t ^ (k + 2) -
            (primeCountingAP (t ^ (k + 1)) m n : ℝ) / t ^ (k + 2) := by
      ext t; rw [sub_div]
    rw [hfun, intervalIntegral.integral_sub h1 h2]
  rw [hsub_int, integral_one_to_primePowerSumAP_div_rpow_eq hk hx m n,
    integral_one_to_primeCountingAP_rpow_div_rpow_eq hk hx m n]
  ring

private lemma integrableOn_Ioi_inv_mul_rpow_log (T : ℝ) (hT : 1 < T) :
    IntegrableOn (fun t : ℝ ↦ 1 / (t * Real.log t ^ (3 / 2 : ℝ))) (Set.Ioi T) := by
  refine integrableOn_Ioi_deriv_of_nonneg'
    (g := fun t : ℝ ↦ -2 * (Real.log t) ^ (-(1 / 2 : ℝ))) (l := 0) ?_ ?_ ?_
  · intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le hT ht
    have ht0 : t ≠ 0 := by linarith
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.log s ^ (-(1 / 2 : ℝ)))
        ((-(1 / 2 : ℝ) * Real.log t ^ (-(1 / 2 : ℝ) - 1)) * t⁻¹) t :=
      (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hlog_pos.ne')).comp t
        (Real.hasDerivAt_log ht0)
    have h2 := h1.const_mul (-2 : ℝ)
    convert h2 using 1
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hlog_pos.le]
    field_simp [ht0, (Real.rpow_pos_of_pos hlog_pos (3 / 2 : ℝ)).ne']
  · intro t ht
    have ht1 : 1 < t := lt_trans hT ht
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    positivity
  · have hrpow_top : Filter.Tendsto (fun t : ℝ ↦ Real.log t ^ (1 / 2 : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
    have hinv : Filter.Tendsto (fun t : ℝ ↦ -2 / Real.log t ^ (1 / 2 : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hrpow_top
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    rw [Real.rpow_neg (Real.log_pos ht).le, div_eq_mul_inv]

/-- For `k > -1` and coprime `m, n : ℕ` with `0 < m`, the weighted error function
`t ↦ (π_k(t; m, n) - π(t^(k+1); m, n)) / t^(k+2)` is Lebesgue integrable on `Set.Ioi 1`. -/
theorem integrableOn_Ioi_primePowerSumAP_sub_primeCountingAP_div_rpow {k : ℝ} (hk : -1 < k)
    {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    IntegrableOn
      (fun t : ℝ ↦
        (primePowerSumAP k t m n - (primeCountingAP (t ^ (k + 1)) m n : ℝ)) / t ^ (k + 2))
      (Set.Ioi 1) := by
  have hk1 : 0 < k + 1 := by linarith
  obtain ⟨α, hα, hbigO⟩ := primePowerSumAP_sub_primeCountingAP_isBigO hk hm hcop
  let c : ℝ := (1 / 2) * α * min 1 (Real.sqrt (k + 1))
  have hc_pos : 0 < c := by positivity
  have hO_c : (fun x : ℝ ↦ primePowerSumAP k x m n - (primeCountingAP (x ^ (k + 1)) m n : ℝ))
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ (k + 1) * Real.exp (-c * Real.sqrt (Real.log x))) := by
    refine hbigO.trans (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx_pos (k + 1)) (Real.exp_pos _))]
    split_ifs
    · rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx_pos (k + 1)) (Real.exp_pos _))]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hx_pos.le _)
      have hmin : min 1 (Real.sqrt (k + 1)) ≤ 1 := min_le_left _ _
      have hle : c ≤ (1 / 2) * α := by
        dsimp only [c]
        have h1 : (1 / 2) * α * min 1 (Real.sqrt (k + 1)) ≤ (1 / 2) * α * 1 :=
          mul_le_mul_of_nonneg_left hmin (by positivity)
        linarith
      nlinarith [Real.sqrt_nonneg (Real.log x)]
    · rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx_pos (k + 1)) (Real.exp_pos _))]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hx_pos.le _)
      rw [Real.sqrt_mul hk1.le, mul_comm (Real.sqrt (k + 1)) (Real.sqrt (Real.log x))]
      have hmin : min 1 (Real.sqrt (k + 1)) ≤ Real.sqrt (k + 1) := min_le_right _ _
      have hle : c ≤ (1 / 2) * α * Real.sqrt (k + 1) := by
        dsimp only [c]
        exact mul_le_mul_of_nonneg_left hmin (by positivity)
      nlinarith [Real.sqrt_nonneg (Real.log x)]
  obtain ⟨C, hC⟩ := hO_c.bound
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hC.and (eventually_ge_atTop (2 : ℝ)))
  have hT2 : 2 ≤ T := (hT T le_rfl).2
  have hT1 : 1 < T := by linarith
  have hC_nn : 0 ≤ C := by
    have h0 := (hT T le_rfl).1
    have hpos : 0 < T ^ (k + 1) * Real.exp (-c * Real.sqrt (Real.log T)) :=
      mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos] at h0
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h0) hpos
  let f : ℝ → ℝ := fun t ↦
    (primePowerSumAP k t m n - (primeCountingAP (t ^ (k + 1)) m n : ℝ)) / t ^ (k + 2)
  have hf_meas : Measurable f := by
    have hpi : Measurable (fun t : ℝ ↦ (primeCountingAP (t ^ (k + 1)) m n : ℝ)) :=
      (measurable_primeCountingAP m n).comp (measurable_id.pow_const (k + 1))
    exact ((measurable_primePowerSumAP k m n).sub hpi).div (measurable_id.pow_const (k + 2))
  have hf_1T : IntegrableOn f (Set.Ioc 1 T) := by
    have h1 := intervalIntegrable_primePowerSumAP_div_rpow k (a := 1) (b := T) le_rfl hT1.le m n
    have h2 := intervalIntegrable_primeCountingAP_rpow_div_rpow hk (a := 1) (b := T)
      le_rfl hT1.le m n
    have hint := h1.sub h2
    have hcongr : IntervalIntegrable f volume 1 T :=
      hint.congr (fun t _ ↦ by dsimp [f]; rw [sub_div])
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT1.le).mp hcongr
  have hf_tail : IntegrableOn f (Set.Ioi T) := by
    have hdom := (integrableOn_Ioi_inv_mul_rpow_log T hT1).const_mul (|C| * (6 / c ^ 3))
    refine hdom.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htT : T ≤ t := ht.le
    have ht2 : 2 ≤ t := hT2.trans htT
    have ht_pos : 0 < t := by linarith
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
    set u : ℝ := Real.sqrt (Real.log t)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr hlog_pos
    have hu3 : u ^ 3 = Real.log t ^ (3 / 2 : ℝ) := by
      dsimp only [u]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]
      congr 1; norm_num
    have hexp_le : Real.exp (-c * u) ≤ 6 / (c * u) ^ 3 := by
      have hpow : (c * u) ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp (c * u) :=
        Real.pow_div_factorial_le_exp (c * u) (by positivity) 3
      rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num] at hpow
      rw [neg_mul, Real.exp_neg, le_div_iff₀ (by positivity)]
      have h1 : (c * u) ^ 3 / 6 * Real.exp (-(c * u)) ≤ 1 := by
        calc
          (c * u) ^ 3 / 6 * Real.exp (-(c * u))
            ≤ Real.exp (c * u) * Real.exp (-(c * u)) :=
              mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; simp
      rw [Real.exp_neg] at h1
      linarith
    have hbd_t := (hT t htT).1
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht_pos (k + 1)) (Real.exp_pos _))] at hbd_t
    rw [Real.norm_eq_abs]
    dsimp only [f]
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos ht_pos (k + 2))]
    have hrpow_eq : t ^ (k + 1) / t ^ (k + 2) = 1 / t := by
      rw [← Real.rpow_sub ht_pos, show k + 1 - (k + 2) = -1 by ring, Real.rpow_neg_one, one_div]
    calc
      |primePowerSumAP k t m n - (primeCountingAP (t ^ (k + 1)) m n : ℝ)| / t ^ (k + 2)
        ≤ (C * (t ^ (k + 1) * Real.exp (-c * u))) / t ^ (k + 2) :=
          div_le_div_of_nonneg_right hbd_t (Real.rpow_pos_of_pos ht_pos (k + 2)).le
      _ = C * (t ^ (k + 1) / t ^ (k + 2)) * Real.exp (-c * u) := by ring
      _ = C * (1 / t) * Real.exp (-c * u) := by rw [hrpow_eq]
      _ ≤ |C| * (1 / t) * (6 / (c * u) ^ 3) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
            hexp_le (Real.exp_pos _).le (by positivity)
      _ = |C| * (6 / c ^ 3) * (1 / (t * Real.log t ^ (3 / 2 : ℝ))) := by
          rw [← hu3, mul_pow]
          field_simp [ht_pos.ne', hc_pos.ne', hu_pos.ne']
  have hunion : Set.Ioi (1 : ℝ) = Set.Ioc 1 T ∪ Set.Ioi T := (Set.Ioc_union_Ioi_eq_Ioi hT1.le).symm
  rw [hunion]
  exact hf_1T.union hf_tail

/-- Exact evaluation of the weighted error integral on `(1, ∞)`: for `k > -1` and coprime
`m, n : ℕ` with `0 < m`,
`∫ t in Set.Ioi 1, (π_k(t; m, n) - π(t^(k+1); m, n)) / t^(k+2) = -log(k + 1) / ((k + 1) φ(m))`. -/
theorem integral_Ioi_primePowerSumAP_sub_primeCountingAP_div_rpow {k : ℝ} (hk : -1 < k)
    {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    ∫ t in Set.Ioi (1 : ℝ),
        (primePowerSumAP k t m n - (primeCountingAP (t ^ (k + 1)) m n : ℝ)) / t ^ (k + 2) =
      -Real.log (k + 1) / ((k + 1) * (m.totient : ℝ)) := by
  have hint := integrableOn_Ioi_primePowerSumAP_sub_primeCountingAP_div_rpow hk hm hcop
  have hlim_lebesgue := intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ))
    (f := fun t : ℝ ↦
      (primePowerSumAP k t m n - (primeCountingAP (t ^ (k + 1)) m n : ℝ)) / t ^ (k + 2))
    (b := id) hint tendsto_id
  have hlim_paper := tendsto_integral_primePowerSumAP_sub_primeCountingAP_div_rpow hk hm hcop
  exact tendsto_nhds_unique hlim_lebesgue hlim_paper

/-- For `0 < k` and coprime `m, n : ℕ` with `0 < m`, the weighted error integral
`∫ t in Set.Ioi 1, (π_k(t; m, n) - π(t^(k+1); m, n)) / t^(k+2)` is strictly negative. -/
theorem integral_Ioi_primePowerSumAP_sub_primeCountingAP_neg_of_pos {k : ℝ} (hk : 0 < k)
    {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    ∫ t in Set.Ioi (1 : ℝ),
        (primePowerSumAP k t m n - (primeCountingAP (t ^ (k + 1)) m n : ℝ)) / t ^ (k + 2) < 0 := by
  rw [integral_Ioi_primePowerSumAP_sub_primeCountingAP_div_rpow (by linarith) hm hcop]
  have hlog : 0 < Real.log (k + 1) := Real.log_pos (by linarith)
  have hden : 0 < (k + 1) * (m.totient : ℝ) :=
    mul_pos (by linarith) (Nat.cast_pos.mpr (Nat.totient_pos.mpr hm))
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hlog) hden

/-- For `-1 < k < 0` and coprime `m, n : ℕ` with `0 < m`, the weighted error integral
`∫ t in Set.Ioi 1, (π_k(t; m, n) - π(t^(k+1); m, n)) / t^(k+2)` is strictly positive. -/
theorem integral_Ioi_primePowerSumAP_sub_primeCountingAP_pos_of_neg {k : ℝ} (hk1 : -1 < k)
    (hk0 : k < 0) {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    0 < ∫ t in Set.Ioi (1 : ℝ),
        (primePowerSumAP k t m n - (primeCountingAP (t ^ (k + 1)) m n : ℝ)) / t ^ (k + 2) := by
  rw [integral_Ioi_primePowerSumAP_sub_primeCountingAP_div_rpow hk1 hm hcop]
  have hlog : Real.log (k + 1) < 0 := Real.log_neg (by linarith) (by linarith)
  have hden : 0 < (k + 1) * (m.totient : ℝ) :=
    mul_pos (by linarith) (Nat.cast_pos.mpr (Nat.totient_pos.mpr hm))
  exact div_pos (neg_pos.mpr hlog) hden

/-- At `k = 0`, for coprime `m, n : ℕ` with `0 < m`, the weighted error integral
`∫ t in Set.Ioi 1, (π_0(t; m, n) - π(t^(0+1); m, n)) / t^(0+2)` equals `0`. -/
theorem integral_Ioi_primePowerSumAP_sub_primeCountingAP_zero {m n : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime m n) :
    ∫ t in Set.Ioi (1 : ℝ),
        (primePowerSumAP 0 t m n - (primeCountingAP (t ^ ((0 : ℝ) + 1)) m n : ℝ)) /
          t ^ ((0 : ℝ) + 2) = 0 := by
  rw [integral_Ioi_primePowerSumAP_sub_primeCountingAP_div_rpow (by norm_num) hm hcop]
  simp

/-! ### Relative error characterization and benchmark witnesses -/

/-- When `π(x; m, n) > 0`, `Error(x, k; m, n) > 0` iff `π_k(x^(1/(k+1)); m, n) < π(x; m, n)`. -/
theorem primeAPRelError_pos_iff {x k : ℝ} {m n : ℕ} (hx : 0 < primeCountingAP x m n) :
    0 < primeAPRelError x k m n ↔
      primePowerSumAP k (x ^ (1 / (k + 1))) m n < (primeCountingAP x m n : ℝ) := by
  have hpos : (0 : ℝ) < (primeCountingAP x m n : ℝ) := Nat.cast_pos.mpr hx
  rw [primeAPRelError_def, div_pos_iff_of_pos_right hpos, sub_pos]

/-- When `π(x; m, n) > 0`, `Error(x, k; m, n) < 0` iff `π(x; m, n) < π_k(x^(1/(k+1)); m, n)`. -/
theorem primeAPRelError_neg_iff {x k : ℝ} {m n : ℕ} (hx : 0 < primeCountingAP x m n) :
    primeAPRelError x k m n < 0 ↔
      (primeCountingAP x m n : ℝ) < primePowerSumAP k (x ^ (1 / (k + 1))) m n := by
  have hpos : (0 : ℝ) < (primeCountingAP x m n : ℝ) := Nat.cast_pos.mpr hx
  rw [primeAPRelError_def, div_neg_iff]
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hnum_neg, _⟩)
    · exact absurd hneg (not_lt.mpr hpos.le)
    · linarith
  · intro hlt
    exact Or.inr ⟨sub_neg.mpr hlt, hpos⟩

/-- For all `k > -1` and coprime `m, n : ℕ` with `m > 0`, the relative approximation error
`Error(x, k; m, n)` tends to `0` as `x → ∞`. -/
theorem primeAPRelError_tendsto_zero {k : ℝ} (hk : -1 < k) {m n : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime m n) :
    Filter.Tendsto (fun x : ℝ ↦ primeAPRelError x k m n) Filter.atTop (nhds 0) := by
  have hk1 : 0 < k + 1 := by linarith
  have hinv_top : Filter.Tendsto (fun x : ℝ ↦ x ^ (1 / (k + 1))) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (div_pos one_pos hk1)
  have hequiv := (primePowerSumAP_isEquivalent_primeCountingAP hk hm hcop).comp_tendsto hinv_top
  have hequiv' : (fun x : ℝ ↦ primePowerSumAP k (x ^ (1 / (k + 1))) m n) ~[Filter.atTop]
      (fun x : ℝ ↦ (primeCountingAP x m n : ℝ)) := by
    refine hequiv.congr_right ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul hx, one_div, inv_mul_cancel₀ hk1.ne', Real.rpow_one]
  have hpi_top : Filter.Tendsto (fun x : ℝ ↦ (primeCountingAP x m n : ℝ))
      Filter.atTop Filter.atTop := by
    have htot_pos : 0 < (m.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
    have hdiv_top : Filter.Tendsto (fun x : ℝ ↦ x / ((m.totient : ℝ) * Real.log x))
        Filter.atTop Filter.atTop := by
      have h := TauCeti.Real.tendsto_div_log_atTop.const_mul_atTop (inv_pos.mpr htot_pos)
      exact h.congr fun x ↦ by rw [inv_mul_eq_div, div_div, mul_comm]
    exact (primeCountingAP_isEquivalent_div_log hm hcop).symm.tendsto_atTop hdiv_top
  have hlim_zero : Filter.Tendsto
      (fun x : ℝ ↦
        (primePowerSumAP k (x ^ (1 / (k + 1))) m n - (primeCountingAP x m n : ℝ)) /
          (primeCountingAP x m n : ℝ))
      Filter.atTop (nhds 0) :=
    (Asymptotics.isLittleO_iff_tendsto'
      ((hpi_top.eventually_ne_atTop 0).mono fun _ hx hx0 ↦ absurd hx0 hx)).mp
      hequiv'.isLittleO
  have hneg := hlim_zero.neg
  rw [neg_zero] at hneg
  refine hneg.congr fun x ↦ ?_
  rw [primeAPRelError_def]
  ring

/-- Joint intended-domain witness verifying that each progression `(m, n)` in
`[(4, 1), (4, 3), (5, 1), (5, 3)]` consists of coprime positive integers for which
`π_k(x; m, n) ~ π(x^(k+1); m, n)` and the `(1, ∞)` weighted error integral is strictly negative
for `k ∈ [1, 1/2]` and strictly positive for `k ∈ [-1/10, -1/12]`. -/
theorem benchmark_examples_satisfy_theorems :
    (∀ mn ∈ ([(4, 1), (4, 3), (5, 1), (5, 3)] : List (ℕ × ℕ)),
      0 < mn.1 ∧ 0 < mn.2 ∧ Nat.Coprime mn.1 mn.2 ∧
        (∀ k ∈ ([1, 1 / 2] : List ℝ), 0 < k ∧
          (primePowerSumAP k · mn.1 mn.2) ~[Filter.atTop]
            (fun x : ℝ ↦ (primeCountingAP (x ^ (k + 1)) mn.1 mn.2 : ℝ)) ∧
          ∫ t in Set.Ioi (1 : ℝ),
            (primePowerSumAP k t mn.1 mn.2 -
              (primeCountingAP (t ^ (k + 1)) mn.1 mn.2 : ℝ)) / t ^ (k + 2) < 0) ∧
        (∀ k ∈ ([-1 / 10, -1 / 12] : List ℝ), -1 < k ∧ k < 0 ∧
          (primePowerSumAP k · mn.1 mn.2) ~[Filter.atTop]
            (fun x : ℝ ↦ (primeCountingAP (x ^ (k + 1)) mn.1 mn.2 : ℝ)) ∧
          0 < ∫ t in Set.Ioi (1 : ℝ),
            (primePowerSumAP k t mn.1 mn.2 -
              (primeCountingAP (t ^ (k + 1)) mn.1 mn.2 : ℝ)) / t ^ (k + 2))) := by
  intro mn hmn
  have hcop : 0 < mn.1 ∧ 0 < mn.2 ∧ Nat.Coprime mn.1 mn.2 := by
    rcases List.mem_cons.mp hmn with rfl | hmn
    · exact ⟨by decide, by decide, by decide⟩
    · rcases List.mem_cons.mp hmn with rfl | hmn
      · exact ⟨by decide, by decide, by decide⟩
      · rcases List.mem_cons.mp hmn with rfl | hmn
        · exact ⟨by decide, by decide, by decide⟩
        · have : mn = (5, 3) := by simpa using hmn
          subst this; exact ⟨by decide, by decide, by decide⟩
  refine ⟨hcop.1, hcop.2.1, hcop.2.2, ?_, ?_⟩
  · intro k hk
    have hk_pos : 0 < k := by
      rcases List.mem_cons.mp hk with rfl | hk
      · norm_num
      · have : k = 1 / 2 := by simpa using hk
        subst this; norm_num
    exact ⟨hk_pos,
      primePowerSumAP_isEquivalent_primeCountingAP (by linarith) hcop.1 hcop.2.2,
      integral_Ioi_primePowerSumAP_sub_primeCountingAP_neg_of_pos hk_pos hcop.1 hcop.2.2⟩
  · intro k hk
    have hk_bd : -1 < k ∧ k < 0 := by
      rcases List.mem_cons.mp hk with rfl | hk
      · norm_num
      · have : k = -1 / 12 := by simpa using hk
        subst this; norm_num
    exact ⟨hk_bd.1, hk_bd.2,
      primePowerSumAP_isEquivalent_primeCountingAP hk_bd.1 hcop.1 hcop.2.2,
      integral_Ioi_primePowerSumAP_sub_primeCountingAP_pos_of_neg hk_bd.1 hk_bd.2 hcop.1
        hcop.2.2⟩

end Papers.arxiv_2309_16007
