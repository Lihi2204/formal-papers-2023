module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, Sanjeev Kumar,
   "Irreducibility via location of zeros", arXiv:2309.08502, https://arxiv.org/abs/2309.08502.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Content

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2309_08502.FactorizationLemmas

/-!
# Location of Zeros and Prime-Power Irreducibility Criteria for Integer Polynomials

This module formalizes under standard Lean axioms the main root-enclosure theorems, prime-power
irreducibility criteria, prime/prime-power corollaries, and concrete higher-order witnesses from
Sections 1 and 2 of Jitender Singh and Sanjeev Kumar, *Irreducibility via location of zeros*
(`arXiv:2309.08502v1`).

## Main declarations

* `Papers.«arxiv-2309.08502».factorial_dvd_eval_iterate_derivative` and
  `Papers.«arxiv-2309.08502».eval_iterate_derivative_ediv_factorial`: integer divisibility
  `i! ∣ f^{(i)}(x)` and exact equality `f^{(i)}(x) / i! = (hasseDeriv i f).eval x` for `f : ℤ[X]`.
* `Papers.«arxiv-2309.08502».norm_lt_of_perron_dom`,
  `Papers.«arxiv-2309.08502».norm_lt_or_lt_norm_of_annulus_dom`, and
  `Papers.«arxiv-2309.08502».norm_lt_or_lt_norm_of_scaled_annulus_dom`: complex root-enclosure
  bounds in an open disk `‖θ‖ < α` or outside a closed annulus `α ≤ ‖θ‖ ≤ β`.
* `Papers.«arxiv-2309.08502».irreducible_of_perron_prime_pow`,
  `Papers.«arxiv-2309.08502».irreducible_of_annulus_prime_pow`, and
  `Papers.«arxiv-2309.08502».irreducible_of_scaled_annulus_prime_pow`: prime-power irreducibility
  criteria in `ℤ[X]` combining complex zero separation with Hasse-derivative divisibility at an
  integer argument `n`.
* `Papers.«arxiv-2309.08502».scaled_annulus_dom_at_natDegree_iff`: specialization equivalence
  reducing the scaled-annulus dominance inequality at `j = f.natDegree` to Perron's inequality.
* `Papers.«arxiv-2309.08502».irreducible_of_perron_prime_or_primePow`,
  `Papers.«arxiv-2309.08502».irreducible_of_annulus_prime_or_primePow`, and
  `Papers.«arxiv-2309.08502».irreducible_of_scaled_annulus_prime_or_primePow`: irreducibility
  corollaries when `|f(n)| / d` is prime or a prime power coprime to `|f'(n)|`.
* `Papers.«arxiv-2309.08502».irreducible_witness_perron_prime_pow`,
  `Papers.«arxiv-2309.08502».irreducible_witness_annulus_prime_pow`, and
  `Papers.«arxiv-2309.08502».irreducible_witness_scaled_annulus_prime_pow`: concrete cubic
  witnesses in the higher-order `(k, ℓ) = (3, 2)` regime and strict-separation examples.

## Source correspondence

* `JSSK2023v4.tex`, Section 1, notation and Section 2, line 192 (`s_i = f^{(i)}(n) / i!`):
  `factorial_dvd_eval_iterate_derivative` and `eval_iterate_derivative_ediv_factorial`.
* `JSSK2023v4.tex`, Section 2, root-location steps (lines 204–208, 220–224, 240–249):
  `norm_lt_of_perron_dom`, `norm_lt_or_lt_norm_of_annulus_dom`, and
  `norm_lt_or_lt_norm_of_scaled_annulus_dom`.
* `JSSK2023v4.tex`, Section 1, Theorem 1 (`\label{th:3}`), Theorem 2 (`\label{th:4}`), Theorem 3
  (`\label{th:5}`), and Section 2 proofs (lines 192–250): `irreducible_of_perron_prime_pow`,
  `irreducible_of_annulus_prime_pow`, and `irreducible_of_scaled_annulus_prime_pow`.
* `JSSK2023v4.tex`, Section 1, Remark (lines 161–163): `scaled_annulus_dom_at_natDegree_iff`.
* `JSSK2023v4.tex`, Section 1, Corollary 4 (`\label{th:1}`), Corollary 5 (`\label{th:2}`), and
  Corollary 6 (`\label{th:2b}`): `irreducible_of_perron_prime_or_primePow`,
  `irreducible_of_annulus_prime_or_primePow`, and
  `irreducible_of_scaled_annulus_prime_or_primePow`.
* Non-vacuity and strict hypothesis separation in the `(k, ℓ) = (3, 2)` regime:
  `irreducible_witness_perron_prime_pow`, `irreducible_witness_annulus_prime_pow`, and
  `irreducible_witness_scaled_annulus_prime_pow`.
-/

public section

open Polynomial

namespace Papers.arxiv_2309_08502

/-! ### Iterated derivative and Hasse derivative bridge -/

private lemma eval_iterate_derivative_eq_factorial_mul_hasseDeriv (f : ℤ[X]) (i : ℕ) (x : ℤ) :
    (Polynomial.derivative^[i] f).eval x =
      (i.factorial : ℤ) * (Polynomial.hasseDeriv i f).eval x := by
  have h := congr_fun (Polynomial.factorial_smul_hasseDeriv (R := ℤ) i) f
  rw [← h, LinearMap.smul_apply, Polynomial.eval_smul, nsmul_eq_mul]

/-- For every integer polynomial `f : ℤ[X]`, order `i : ℕ`, and integer point `x : ℤ`, the
factorial `i!` divides the `i`-th iterated derivative value `(derivative^[i] f).eval x`. -/
theorem factorial_dvd_eval_iterate_derivative (f : ℤ[X]) (i : ℕ) (x : ℤ) :
    (i.factorial : ℤ) ∣ (Polynomial.derivative^[i] f).eval x :=
  ⟨(Polynomial.hasseDeriv i f).eval x, eval_iterate_derivative_eq_factorial_mul_hasseDeriv f i x⟩

/-- Exact integer quotient identity relating the `i`-th iterated derivative divided by `i!` at an
integer point `x` to the `i`-th Hasse derivative `(hasseDeriv i f).eval x`. -/
@[simp, grind =]
theorem eval_iterate_derivative_ediv_factorial (f : ℤ[X]) (i : ℕ) (x : ℤ) :
    ((Polynomial.derivative^[i] f).eval x) / (i.factorial : ℤ) =
      (Polynomial.hasseDeriv i f).eval x := by
  rw [eval_iterate_derivative_eq_factorial_mul_hasseDeriv]
  exact Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero i))

/-! ### Complex zero-enclosure bounds -/

private lemma coeff_mul_norm_pow_le_sum_erase_of_aeval_eq_zero {f : ℤ[X]} {j : ℕ}
    (hj : j ≤ f.natDegree) {θ : ℂ} (hθ : Polynomial.aeval θ f = 0) :
    |(f.coeff j : ℝ)| * ‖θ‖ ^ j ≤
      ∑ i ∈ (Finset.range (f.natDegree + 1)).erase j, |(f.coeff i : ℝ)| * ‖θ‖ ^ i := by
  have hnorm_int : ∀ c : ℤ, ‖(c : ℂ)‖ = |(c : ℝ)| := fun c ↦ by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hsum_zero : ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i : ℂ) * θ ^ i = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using hθ
  have hj_mem : j ∈ Finset.range (f.natDegree + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have heq : (f.coeff j : ℂ) * θ ^ j =
      -∑ i ∈ (Finset.range (f.natDegree + 1)).erase j, (f.coeff i : ℂ) * θ ^ i :=
    eq_neg_of_add_eq_zero_left
      ((Finset.add_sum_erase _ (fun i ↦ (f.coeff i : ℂ) * θ ^ i) hj_mem).trans hsum_zero)
  calc
    |(f.coeff j : ℝ)| * ‖θ‖ ^ j = ‖(f.coeff j : ℂ) * θ ^ j‖ := by
      rw [norm_mul, norm_pow, hnorm_int]
    _ = ‖∑ i ∈ (Finset.range (f.natDegree + 1)).erase j, (f.coeff i : ℂ) * θ ^ i‖ := by
      rw [heq, norm_neg]
    _ ≤ ∑ i ∈ (Finset.range (f.natDegree + 1)).erase j, ‖(f.coeff i : ℂ) * θ ^ i‖ :=
      norm_sum_le _ _
    _ = ∑ i ∈ (Finset.range (f.natDegree + 1)).erase j, |(f.coeff i : ℝ)| * ‖θ‖ ^ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_mul, norm_pow, hnorm_int]

private lemma erase_range_succ (m : ℕ) :
    (Finset.range (m + 1)).erase m = Finset.range m := by
  rw [Finset.range_add_one, Finset.erase_insert (by simp)]

/-- If `f : ℤ[X]` satisfies Perron's strict dominance inequality at radius `α > 0`, then every
complex root `θ` of `f` lies in the open disk `‖θ‖ < α`. -/
theorem norm_lt_of_perron_dom {f : ℤ[X]} {α : ℝ} (hα : 0 < α)
    (hdom : ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * α ^ i <
      |(f.coeff f.natDegree : ℝ)| * α ^ f.natDegree)
    {θ : ℂ} (hθ : Polynomial.aeval θ f = 0) : ‖θ‖ < α := by
  by_contra hge
  have h_lo : α ≤ ‖θ‖ := le_of_not_gt hge
  have hθ_pos : 0 < ‖θ‖ := hα.trans_le h_lo
  set m := f.natDegree
  have hle0 : |(f.coeff m : ℝ)| * ‖θ‖ ^ m ≤
      ∑ i ∈ Finset.range m, |(f.coeff i : ℝ)| * ‖θ‖ ^ i := by
    simpa [m, erase_range_succ] using coeff_mul_norm_pow_le_sum_erase_of_aeval_eq_zero le_rfl hθ
  have hsum_bound : (∑ i ∈ Finset.range m, |(f.coeff i : ℝ)| * ‖θ‖ ^ i) * α ^ m ≤
      (∑ i ∈ Finset.range m, |(f.coeff i : ℝ)| * α ^ i) * ‖θ‖ ^ m := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ m := Nat.le_of_lt (Finset.mem_range.mp hi)
    have hpow : α ^ (m - i) ≤ ‖θ‖ ^ (m - i) := pow_le_pow_left₀ hα.le h_lo (m - i)
    have hmul : ‖θ‖ ^ i * α ^ m ≤ α ^ i * ‖θ‖ ^ m := by
      calc
        ‖θ‖ ^ i * α ^ m = (‖θ‖ ^ i * α ^ i) * α ^ (m - i) := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hi_le]
        _ ≤ (‖θ‖ ^ i * α ^ i) * ‖θ‖ ^ (m - i) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = α ^ i * ‖θ‖ ^ m := by
          rw [mul_comm (‖θ‖ ^ i) (α ^ i), mul_assoc, ← pow_add, Nat.add_sub_of_le hi_le]
    calc
      |(f.coeff i : ℝ)| * ‖θ‖ ^ i * α ^ m = |(f.coeff i : ℝ)| * (‖θ‖ ^ i * α ^ m) := by ring
      _ ≤ |(f.coeff i : ℝ)| * (α ^ i * ‖θ‖ ^ m) :=
        mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
      _ = |(f.coeff i : ℝ)| * α ^ i * ‖θ‖ ^ m := by ring
  have h1 : (|(f.coeff m : ℝ)| * α ^ m) * ‖θ‖ ^ m ≤
      (∑ i ∈ Finset.range m, |(f.coeff i : ℝ)| * α ^ i) * ‖θ‖ ^ m := by
    calc
      (|(f.coeff m : ℝ)| * α ^ m) * ‖θ‖ ^ m = (|(f.coeff m : ℝ)| * ‖θ‖ ^ m) * α ^ m := by ring
      _ ≤ (∑ i ∈ Finset.range m, |(f.coeff i : ℝ)| * ‖θ‖ ^ i) * α ^ m :=
        mul_le_mul_of_nonneg_right hle0 (pow_nonneg hα.le m)
      _ ≤ (∑ i ∈ Finset.range m, |(f.coeff i : ℝ)| * α ^ i) * ‖θ‖ ^ m := hsum_bound
  have h2 : (∑ i ∈ Finset.range m, |(f.coeff i : ℝ)| * α ^ i) * ‖θ‖ ^ m <
      (|(f.coeff m : ℝ)| * α ^ m) * ‖θ‖ ^ m :=
    mul_lt_mul_of_pos_right hdom (pow_pos hθ_pos m)
  exact lt_irrefl _ (h1.trans_lt h2)

/-- If `0 < α < β` and the `j`-th coefficient of `f : ℤ[X]` at `α` strictly dominates the remaining
coefficients at `β`, then `f` has no complex zeros in the closed annulus `α ≤ ‖θ‖ ≤ β`. -/
theorem norm_lt_or_lt_norm_of_annulus_dom {f : ℤ[X]} {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    {j : ℕ} (hj : j ≤ f.natDegree)
    (hdom : ∑ i ∈ (Finset.range (f.natDegree + 1)).erase j, |(f.coeff i : ℝ)| * β ^ i <
      |(f.coeff j : ℝ)| * α ^ j)
    {θ : ℂ} (hθ : Polynomial.aeval θ f = 0) : ‖θ‖ < α ∨ β < ‖θ‖ := by
  have hβ : 0 < β := hα.trans hαβ
  by_contra h_ann
  push Not at h_ann
  obtain ⟨h_lo, h_hi⟩ := h_ann
  have hbase := coeff_mul_norm_pow_le_sum_erase_of_aeval_eq_zero hj hθ
  have h_lhs : |(f.coeff j : ℝ)| * α ^ j ≤ |(f.coeff j : ℝ)| * ‖θ‖ ^ j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα.le h_lo j) (abs_nonneg _)
  have h_rhs : ∑ i ∈ (Finset.range (f.natDegree + 1)).erase j, |(f.coeff i : ℝ)| * ‖θ‖ ^ i ≤
      ∑ i ∈ (Finset.range (f.natDegree + 1)).erase j, |(f.coeff i : ℝ)| * β ^ i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdiv : (‖θ‖ / β) ^ i ≤ 1 :=
      pow_le_one₀ (div_nonneg (norm_nonneg θ) hβ.le) ((div_le_one hβ).mpr h_hi)
    have hpow : ‖θ‖ ^ i ≤ β ^ i := by
      simpa [div_pow, div_le_iff₀ (pow_pos hβ i)] using hdiv
    exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
  exact lt_irrefl _ (((h_lhs.trans hbase).trans h_rhs).trans_lt hdom)

/-- If `0 < α < β` and `|(f.coeff j : ℝ)| * α ^ j` strictly dominates the `(β / α) ^ (m - j)`-scaled
sum of the remaining terms `|(f.coeff i : ℝ)| * α ^ i`, then `f` has no complex zeros in the closed
annulus `α ≤ ‖θ‖ ≤ β`. -/
theorem norm_lt_or_lt_norm_of_scaled_annulus_dom {f : ℤ[X]} {α β : ℝ} (hα : 0 < α)
    (hαβ : α < β) {j : ℕ} (hj : j ≤ f.natDegree)
    (hdom : (β / α) ^ (f.natDegree - j) *
        ∑ i ∈ (Finset.range (f.natDegree + 1)).erase j, |(f.coeff i : ℝ)| * α ^ i <
      |(f.coeff j : ℝ)| * α ^ j)
    {θ : ℂ} (hθ : Polynomial.aeval θ f = 0) : ‖θ‖ < α ∨ β < ‖θ‖ := by
  have hβ : 0 < β := hα.trans hαβ
  by_contra h_ann
  push Not at h_ann
  obtain ⟨h_lo, h_hi⟩ := h_ann
  have hθ_pos : 0 < ‖θ‖ := hα.trans_le h_lo
  set m := f.natDegree
  set S := ∑ i ∈ (Finset.range (m + 1)).erase j, |(f.coeff i : ℝ)| * α ^ i
  have hdom' : β ^ (m - j) * S < |(f.coeff j : ℝ)| * α ^ m := by
    have hmul := mul_lt_mul_of_pos_left hdom (pow_pos hα (m - j))
    have hlhs : α ^ (m - j) * ((β / α) ^ (m - j) * S) = β ^ (m - j) * S := by
      rw [← mul_assoc, div_pow, mul_div_cancel₀ _ (pow_ne_zero (m - j) hα.ne')]
    have hrhs : α ^ (m - j) * (|(f.coeff j : ℝ)| * α ^ j) = |(f.coeff j : ℝ)| * α ^ m := by
      rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hj]
    rwa [hlhs, hrhs] at hmul
  have hbase := coeff_mul_norm_pow_le_sum_erase_of_aeval_eq_zero hj hθ
  have hsum_bound :
      (∑ i ∈ (Finset.range (m + 1)).erase j, |(f.coeff i : ℝ)| * ‖θ‖ ^ i) * α ^ m ≤
        S * ‖θ‖ ^ m := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_of_mem_erase hi))
    have hpow : α ^ (m - i) ≤ ‖θ‖ ^ (m - i) := pow_le_pow_left₀ hα.le h_lo (m - i)
    have hmul : ‖θ‖ ^ i * α ^ m ≤ α ^ i * ‖θ‖ ^ m := by
      calc
        ‖θ‖ ^ i * α ^ m = (‖θ‖ ^ i * α ^ i) * α ^ (m - i) := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hi_le]
        _ ≤ (‖θ‖ ^ i * α ^ i) * ‖θ‖ ^ (m - i) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = α ^ i * ‖θ‖ ^ m := by
          rw [mul_comm (‖θ‖ ^ i) (α ^ i), mul_assoc, ← pow_add, Nat.add_sub_of_le hi_le]
    calc
      |(f.coeff i : ℝ)| * ‖θ‖ ^ i * α ^ m = |(f.coeff i : ℝ)| * (‖θ‖ ^ i * α ^ m) := by ring
      _ ≤ |(f.coeff i : ℝ)| * (α ^ i * ‖θ‖ ^ m) :=
        mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
      _ = |(f.coeff i : ℝ)| * α ^ i * ‖θ‖ ^ m := by ring
  have hθβ : ‖θ‖ ^ (m - j) ≤ β ^ (m - j) := by
    have hdiv : (‖θ‖ / β) ^ (m - j) ≤ 1 :=
      pow_le_one₀ (div_nonneg (norm_nonneg θ) hβ.le) ((div_le_one hβ).mpr h_hi)
    simpa [div_pow, div_le_iff₀ (pow_pos hβ (m - j))] using hdiv
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hα.le i)
  have h1 : (|(f.coeff j : ℝ)| * α ^ m) * ‖θ‖ ^ m ≤ (β ^ (m - j) * S) * ‖θ‖ ^ m := by
    calc
      (|(f.coeff j : ℝ)| * α ^ m) * ‖θ‖ ^ m =
          (|(f.coeff j : ℝ)| * ‖θ‖ ^ j * α ^ m) * ‖θ‖ ^ (m - j) := by
        have hpow_m : ‖θ‖ ^ m = ‖θ‖ ^ j * ‖θ‖ ^ (m - j) := by
          rw [← pow_add, Nat.add_sub_of_le hj]
        rw [hpow_m]
        ring
      _ ≤ (S * ‖θ‖ ^ m) * ‖θ‖ ^ (m - j) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hθ_pos.le _)
        exact (mul_le_mul_of_nonneg_right hbase (pow_nonneg hα.le m)).trans hsum_bound
      _ ≤ (S * ‖θ‖ ^ m) * β ^ (m - j) :=
        mul_le_mul_of_nonneg_left hθβ (mul_nonneg hS_nonneg (pow_nonneg hθ_pos.le m))
      _ = (β ^ (m - j) * S) * ‖θ‖ ^ m := by ring
  have h2 : (β ^ (m - j) * S) * ‖θ‖ ^ m < (|(f.coeff j : ℝ)| * α ^ m) * ‖θ‖ ^ m :=
    mul_lt_mul_of_pos_right hdom' (pow_pos hθ_pos m)
  exact lt_irrefl _ (h1.trans_lt h2)

/-! ### Shared Taylor-shift, complex root-product, and prime-power engine -/

private lemma abs_intCast_eq_natAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  · conv_lhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

private lemma norm_multiset_prod (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma list_prod_gt_pow :
    ∀ {L : List ℝ} {c : ℝ}, 0 ≤ c → L ≠ [] → (∀ r ∈ L, c < r) → c ^ L.length < L.prod
  | [], _, _, hne, _ => absurd rfl hne
  | [r], c, _, _, hr => by
    simpa using hr r (by simp)
  | r :: s :: rest, c, hc, _, hr => by
    have hr0 : c < r := hr r (by simp)
    have htail : c ^ (s :: rest).length < (s :: rest).prod :=
      list_prod_gt_pow hc (List.cons_ne_nil s rest) fun x hx ↦ hr x (List.mem_cons_of_mem r hx)
    simpa [List.length_cons, List.prod_cons, pow_succ'] using
      mul_lt_mul'' hr0 htail hc (pow_nonneg hc _)

private lemma pow_lt_abs_eval_of_root_dist_gt {P : ℤ[X]} (hP : 0 < P.natDegree) {x : ℤ} {c : ℝ}
    (hc : 0 ≤ c) (hsep : ∀ θ : ℂ, Polynomial.aeval θ P = 0 → c < ‖(x : ℂ) - θ‖) :
    c ^ P.natDegree < |((P.eval x : ℤ) : ℝ)| := by
  let Q : ℂ[X] := P.map (algebraMap ℤ ℂ)
  have hQ_splits : Q.Splits := IsAlgClosed.splits Q
  have hinj : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
  have hQ_deg : Q.natDegree = P.natDegree := Polynomial.natDegree_map_eq_of_injective hinj P
  have hQ_lc : Q.leadingCoeff = (P.leadingCoeff : ℂ) := by
    rw [Polynomial.leadingCoeff_map_of_injective hinj, eq_intCast]
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hP
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hQ_deg
    omega
  have hlc_ge_one : 1 ≤ ‖Q.leadingCoeff‖ := by
    have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    have hnat_pos : 1 ≤ P.leadingCoeff.natAbs := Int.natAbs_pos.mpr hlc_ne
    rw [hQ_lc, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs,
      abs_intCast_eq_natAbs]
    exact_mod_cast hnat_pos
  let M : Multiset ℝ := Q.roots.map fun θ ↦ ‖(x : ℂ) - θ‖
  have hM_len : M.toList.length = P.natDegree := by
    rw [Multiset.length_toList, Multiset.card_map, ← hQ_splits.natDegree_eq_card_roots, hQ_deg]
  have hM_ne : M.toList ≠ [] := by
    intro hnil
    have : M.toList.length = 0 := by simp [hnil]
    omega
  have hM_gt : ∀ r ∈ M.toList, c < r := by
    intro r hr
    rw [Multiset.mem_toList, Multiset.mem_map] at hr
    rcases hr with ⟨θ, hθ_mem, rfl⟩
    have hroot : Q.IsRoot θ := (Polynomial.mem_roots hQ_ne).mp hθ_mem
    have haeval : Polynomial.aeval θ P = 0 := by
      rw [← Polynomial.eval_map_algebraMap]
      exact hroot
    exact hsep θ haeval
  have hprod_gt : c ^ P.natDegree < M.prod := by
    rw [← hM_len, ← Multiset.prod_toList]
    exact list_prod_gt_pow hc hM_ne hM_gt
  have hprod_pos : 0 < M.prod := lt_of_le_of_lt (pow_nonneg hc _) hprod_gt
  have heval_eq : |((P.eval x : ℤ) : ℝ)| = ‖Q.leadingCoeff‖ * M.prod := by
    have hQ_eval : Q.eval (x : ℂ) = ((P.eval x : ℤ) : ℂ) := by
      change (P.map (algebraMap ℤ ℂ)).eval (algebraMap ℤ ℂ x) = algebraMap ℤ ℂ (P.eval x)
      rw [Polynomial.eval_map, Polynomial.eval₂_hom]
    calc
      |((P.eval x : ℤ) : ℝ)| = ‖((P.eval x : ℤ) : ℂ)‖ := by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖Q.eval (x : ℂ)‖ := by rw [hQ_eval]
      _ = ‖Q.leadingCoeff * (Q.roots.map ((x : ℂ) - ·)).prod‖ := by
        rw [hQ_splits.eval_eq_prod_roots (x : ℂ)]
      _ = ‖Q.leadingCoeff‖ * M.prod := by
        rw [norm_mul, norm_multiset_prod, Multiset.map_map]
        rfl
  calc
    c ^ P.natDegree < 1 * M.prod := by rwa [one_mul]
    _ ≤ ‖Q.leadingCoeff‖ * M.prod := mul_le_mul_of_nonneg_right hlc_ge_one hprod_pos.le
    _ = |((P.eval x : ℤ) : ℝ)| := heval_eq.symm

private lemma natDegree_pos_of_isPrimitive_of_not_isUnit {g : ℤ[X]} (hg : g.IsPrimitive)
    (hnu : ¬ IsUnit g) : 0 < g.natDegree := by
  rcases Nat.eq_zero_or_pos g.natDegree with h0 | hpos
  · exfalso
    have hg_eq : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hu : IsUnit (g.coeff 0) := hg (g.coeff 0) ⟨1, by rw [mul_one, ← hg_eq]⟩
    exact hnu (hg_eq ▸ hu.map C)
  · exact hpos

private lemma natDegree_pos_of_isPrimitive_of_two_le_natAbs_eval {f : ℤ[X]} (hf : f.IsPrimitive)
    {x : ℤ} (hx : 2 ≤ (f.eval x).natAbs) : 0 < f.natDegree := by
  refine natDegree_pos_of_isPrimitive_of_not_isUnit hf fun hu ↦ ?_
  have h0 : f.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
  have hf_eq : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
  have hc_unit : IsUnit (f.coeff 0) := hf (f.coeff 0) ⟨1, by rw [mul_one, ← hf_eq]⟩
  have habs : (f.eval x).natAbs = 1 := by
    rw [hf_eq, Polynomial.eval_C]
    exact Int.isUnit_iff_natAbs_eq.mp hc_unit
  omega

private theorem irreducible_of_root_dist_gt_prime_pow {f : ℤ[X]} (hf : f.IsPrimitive)
    {n d k ℓ p : ℕ}
    (hsep : ∀ θ : ℂ, Polynomial.aeval θ f = 0 → (d : ℝ) < ‖(n : ℂ) - θ‖)
    (hk : 1 ≤ k) (hℓ : ℓ ≤ f.natDegree) (hp : p.Prime) (hpd : ¬ p ∣ d)
    (hfn : f.eval (n : ℤ) = (p : ℤ) ^ k * (d : ℤ) ∨
      f.eval (n : ℤ) = -((p : ℤ) ^ k * (d : ℤ)))
    (hcop : k.Coprime ℓ)
    (hdvd : ∀ i < ℓ, ((p : ℤ) ^ k) ∣ (Polynomial.hasseDeriv i f).eval (n : ℤ))
    (hndvd : 1 < k → ¬ (p : ℤ) ∣ (Polynomial.hasseDeriv ℓ f).eval (n : ℤ)) :
    Irreducible f := by
  have hd1 : 1 ≤ d := by
    rcases eq_or_ne d 0 with rfl | hne
    · exact absurd (dvd_zero p) hpd
    · omega
  have hfn_abs : (f.eval (n : ℤ)).natAbs = p ^ k * d := by
    have hcast : (p : ℤ) ^ k * (d : ℤ) = ((p ^ k * d : ℕ) : ℤ) := by push_cast; rfl
    rcases hfn with h | h
    · rw [h, hcast, Int.natAbs_natCast]
    · rw [h, hcast, Int.natAbs_neg, Int.natAbs_natCast]
  have hpk_ge2 : 2 ≤ p ^ k := by
    calc
      2 ≤ p ^ 1 := by simpa using hp.two_le
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  have hfn_ge2 : 2 ≤ (f.eval (n : ℤ)).natAbs := by
    rw [hfn_abs]
    calc
      2 ≤ p ^ k * 1 := by omega
      _ ≤ p ^ k * d := Nat.mul_le_mul_left _ hd1
  have hf_deg_pos : 0 < f.natDegree := natDegree_pos_of_isPrimitive_of_two_le_natAbs_eval hf hfn_ge2
  let e := Polynomial.taylorEquiv (n : ℤ)
  set g : ℤ[X] := e f
  have hg_eq : g = Polynomial.taylor (n : ℤ) f := rfl
  suffices hirr_g : Irreducible g by
    exact (MulEquiv.irreducible_iff e.toMulEquiv).mp hirr_g
  have hg_prim : g.IsPrimitive := by
    intro r hr
    have hsymm : C r ∣ e.symm g := by
      have := map_dvd e.symm.toRingEquiv hr
      simpa [e] using this
    exact hf r (by simpa [g] using hsymm)
  have hg_deg : g.natDegree = f.natDegree := by
    rw [hg_eq, Polynomial.natDegree_taylor]
  have hg_nu : ¬ IsUnit g := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hg_nu, fun g₁ g₂ hmul ↦ ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨hnu₁, hnu₂⟩ := hboth
  have hg₁_prim : g₁.IsPrimitive := isPrimitive_of_dvd hg_prim ⟨g₂, hmul⟩
  have hg₂_prim : g₂.IsPrimitive := isPrimitive_of_dvd hg_prim ⟨g₁, by rw [hmul, mul_comm]⟩
  have hg₁_deg : 0 < g₁.natDegree := natDegree_pos_of_isPrimitive_of_not_isUnit hg₁_prim hnu₁
  have hg₂_deg : 0 < g₂.natDegree := natDegree_pos_of_isPrimitive_of_not_isUnit hg₂_prim hnu₂
  have hg0_eq : g.eval 0 = f.eval (n : ℤ) := by
    rw [hg_eq, Polynomial.taylor_eval, zero_add]
  have hg0_mul : g.eval 0 = g₁.eval 0 * g₂.eval 0 := by rw [hmul, Polynomial.eval_mul]
  have habs_mul : (g₁.eval 0).natAbs * (g₂.eval 0).natAbs = p ^ k * d := by
    rw [← Int.natAbs_mul, ← hg0_mul, hg0_eq, hfn_abs]
  have h_not_factor_ndvd : ∀ {P Q : ℤ[X]}, 0 < P.natDegree → g = P * Q →
      (P.eval 0).natAbs * (Q.eval 0).natAbs = p ^ k * d → (p : ℤ) ∣ P.eval 0 := by
    intro P Q hP_deg hPQ habs_PQ
    by_contra hpP
    have hpP_nat : ¬ p ∣ (P.eval 0).natAbs := fun hd_nat ↦
      hpP (Int.ofNat_dvd_left.mpr hd_nat)
    have hcop_pk : (P.eval 0).natAbs.Coprime (p ^ k) :=
      (hp.coprime_iff_not_dvd.mpr hpP_nat).symm.pow_right k
    have hdvd_d : (P.eval 0).natAbs ∣ d :=
      hcop_pk.dvd_of_dvd_mul_left ⟨(Q.eval 0).natAbs, habs_PQ.symm⟩
    have hP_le_d : |((P.eval 0 : ℤ) : ℝ)| ≤ (d : ℝ) := by
      rw [abs_intCast_eq_natAbs]
      exact_mod_cast Nat.le_of_dvd (by omega) hdvd_d
    have hP_sep : ∀ θ : ℂ, Polynomial.aeval θ P = 0 → (d : ℝ) < ‖(((0 : ℤ) : ℂ)) - θ‖ := by
      intro θ hθP
      have hθg : Polynomial.aeval θ g = 0 := by
        rw [hPQ, map_mul, hθP, zero_mul]
      have hθf : Polynomial.aeval (θ + (n : ℂ)) f = 0 := by
        simpa [hg_eq, Polynomial.taylor_apply, Polynomial.aeval_comp] using hθg
      have hdist := hsep (θ + (n : ℂ)) hθf
      have hnorm_eq : ‖(n : ℂ) - (θ + (n : ℂ))‖ = ‖(((0 : ℤ) : ℂ)) - θ‖ := by
        push_cast
        congr 1
        ring
      rwa [hnorm_eq] at hdist
    have hP_gt : (d : ℝ) ^ P.natDegree < |((P.eval 0 : ℤ) : ℝ)| :=
      pow_lt_abs_eval_of_root_dist_gt hP_deg (Nat.cast_nonneg d) hP_sep
    have hd_pow : (d : ℝ) ≤ (d : ℝ) ^ P.natDegree := by
      calc
        (d : ℝ) = (d : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (d : ℝ) ^ P.natDegree := pow_le_pow_right₀ (by exact_mod_cast hd1) hP_deg
    exact lt_irrefl _ ((hd_pow.trans_lt hP_gt).trans_le hP_le_d)
  have hp₁ : (p : ℤ) ∣ g₁.eval 0 := h_not_factor_ndvd hg₁_deg hmul habs_mul
  have hp₂ : (p : ℤ) ∣ g₂.eval 0 :=
    h_not_factor_ndvd hg₂_deg (by rw [hmul, mul_comm]) (by rw [mul_comm, habs_mul])
  have hp_sq_dvd : p ^ 2 ∣ p ^ k * d := by
    rw [sq, ← habs_mul]
    exact mul_dvd_mul (Int.ofNat_dvd_left.mp hp₁) (Int.ofNat_dvd_left.mp hp₂)
  have hk2 : 2 ≤ k := by
    rcases eq_or_lt_of_le hk with rfl | hgt
    · exfalso
      rw [pow_one, sq] at hp_sq_dvd
      exact hpd ((Nat.mul_dvd_mul_iff_left hp.pos).mp hp_sq_dvd)
    · exact hgt
  have hndvd0 : ¬ ((p : ℤ) ^ (k + 1)) ∣ g.coeff 0 := by
    intro hd_succ
    have hd_cast : (((p ^ (k + 1) : ℕ) : ℤ)) ∣ g.eval 0 := by
      simpa [Polynomial.coeff_zero_eq_eval_zero] using hd_succ
    have hd_nat : p ^ (k + 1) ∣ p ^ k * d := by
      simpa [hg0_eq, hfn_abs] using Int.ofNat_dvd_left.mp hd_cast
    rw [pow_succ] at hd_nat
    exact hpd ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos k)).mp hd_nat)
  have hdvd_g : ∀ i < ℓ, ((p : ℤ) ^ k) ∣ g.coeff i := by
    intro i hi
    rw [hg_eq, Polynomial.taylor_coeff]
    exact hdvd i hi
  have hp_coeffℓ : (p : ℤ) ∣ g.coeff ℓ :=
    dvd_coeff_of_dvd_eval_zero_mul hg₁_deg hg₂_deg hmul hp hk2 (hg_deg.symm ▸ hℓ) hcop
      hdvd_g hndvd0 hp₁ hp₂
  rw [hg_eq, Polynomial.taylor_coeff] at hp_coeffℓ
  exact hndvd hk2 hp_coeffℓ

private lemma root_dist_gt_of_annulus_sep {n d : ℕ} {α β : ℝ}
    (hn_lo : α + (d : ℝ) ≤ (n : ℝ)) (hn_hi : (n : ℝ) ≤ β - (d : ℝ)) {θ : ℂ}
    (hθ : ‖θ‖ < α ∨ β < ‖θ‖) : (d : ℝ) < ‖(n : ℂ) - θ‖ := by
  have hn_norm : ‖(n : ℂ)‖ = (n : ℝ) := Complex.norm_natCast n
  rcases hθ with hlt | hgt
  · have htri := norm_sub_norm_le (n : ℂ) θ
    linarith
  · have htri := norm_sub_norm_le θ (n : ℂ)
    rw [norm_sub_rev] at htri
    linarith

/-! ### Main prime-power irreducibility theorems -/

/-- If a primitive polynomial `f : ℤ[X]` satisfies the unscaled annular dominance inequality for
`0 < α < β` and index `j ≤ f.natDegree`, and at an integer `n` with `α + d ≤ n ≤ β - d` takes value
`± p ^ k * d` (`p ∤ d`) with Hasse-derivative divisibility up to order `ℓ` coprime to `k`, then `f`
is irreducible in `ℤ[X]`. -/
theorem irreducible_of_annulus_prime_pow {f : ℤ[X]} (hf : f.IsPrimitive)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {j : ℕ} (hj : j ≤ f.natDegree)
    (hdom : ∑ i ∈ (Finset.range (f.natDegree + 1)).erase j, |(f.coeff i : ℝ)| * β ^ i <
      |(f.coeff j : ℝ)| * α ^ j)
    {n d k ℓ p : ℕ} (hk : 1 ≤ k) (hℓ : ℓ ≤ f.natDegree) (hp : p.Prime) (hpd : ¬ p ∣ d)
    (hn_lo : α + (d : ℝ) ≤ (n : ℝ)) (hn_hi : (n : ℝ) ≤ β - (d : ℝ))
    (hfn : f.eval (n : ℤ) = (p : ℤ) ^ k * (d : ℤ) ∨
      f.eval (n : ℤ) = -((p : ℤ) ^ k * (d : ℤ)))
    (hcop : k.Coprime ℓ)
    (hdvd : ∀ i < ℓ, ((p : ℤ) ^ k) ∣ (Polynomial.hasseDeriv i f).eval (n : ℤ))
    (hndvd : 1 < k → ¬ (p : ℤ) ∣ (Polynomial.hasseDeriv ℓ f).eval (n : ℤ)) :
    Irreducible f :=
  irreducible_of_root_dist_gt_prime_pow hf
    (fun _ hθ ↦ root_dist_gt_of_annulus_sep hn_lo hn_hi
      (norm_lt_or_lt_norm_of_annulus_dom hα hαβ hj hdom hθ))
    hk hℓ hp hpd hfn hcop hdvd hndvd

/-- If a primitive polynomial `f : ℤ[X]` satisfies the `(β / α) ^ (f.natDegree - j)`-scaled annular
dominance inequality for `0 < α < β` and index `j ≤ f.natDegree`, and at an integer `n` with
`α + d ≤ n ≤ β - d` takes value `± p ^ k * d` (`p ∤ d`) with Hasse-derivative divisibility up to
order `ℓ` coprime to `k`, then `f` is irreducible in `ℤ[X]`. -/
theorem irreducible_of_scaled_annulus_prime_pow {f : ℤ[X]} (hf : f.IsPrimitive)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {j : ℕ} (hj : j ≤ f.natDegree)
    (hdom : (β / α) ^ (f.natDegree - j) *
        ∑ i ∈ (Finset.range (f.natDegree + 1)).erase j, |(f.coeff i : ℝ)| * α ^ i <
      |(f.coeff j : ℝ)| * α ^ j)
    {n d k ℓ p : ℕ} (hk : 1 ≤ k) (hℓ : ℓ ≤ f.natDegree) (hp : p.Prime) (hpd : ¬ p ∣ d)
    (hn_lo : α + (d : ℝ) ≤ (n : ℝ)) (hn_hi : (n : ℝ) ≤ β - (d : ℝ))
    (hfn : f.eval (n : ℤ) = (p : ℤ) ^ k * (d : ℤ) ∨
      f.eval (n : ℤ) = -((p : ℤ) ^ k * (d : ℤ)))
    (hcop : k.Coprime ℓ)
    (hdvd : ∀ i < ℓ, ((p : ℤ) ^ k) ∣ (Polynomial.hasseDeriv i f).eval (n : ℤ))
    (hndvd : 1 < k → ¬ (p : ℤ) ∣ (Polynomial.hasseDeriv ℓ f).eval (n : ℤ)) :
    Irreducible f :=
  irreducible_of_root_dist_gt_prime_pow hf
    (fun _ hθ ↦ root_dist_gt_of_annulus_sep hn_lo hn_hi
      (norm_lt_or_lt_norm_of_scaled_annulus_dom hα hαβ hj hdom hθ))
    hk hℓ hp hpd hfn hcop hdvd hndvd

/-- Specializing the scaled-annulus dominance inequality at `j = f.natDegree` eliminates the factor
`(β / α) ^ 0 = 1` and reduces identically to Perron's disk dominance inequality for every `β`. -/
theorem scaled_annulus_dom_at_natDegree_iff (f : ℤ[X]) (α β : ℝ) :
    (β / α) ^ (f.natDegree - f.natDegree) *
        ∑ i ∈ (Finset.range (f.natDegree + 1)).erase f.natDegree, |(f.coeff i : ℝ)| * α ^ i <
      |(f.coeff f.natDegree : ℝ)| * α ^ f.natDegree ↔
    ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * α ^ i <
      |(f.coeff f.natDegree : ℝ)| * α ^ f.natDegree := by
  rw [Nat.sub_self, pow_zero, one_mul, erase_range_succ]

/-- If a primitive polynomial `f : ℤ[X]` satisfies Perron's dominance inequality at `α > 0`, and at
an integer `n ≥ α + d` takes value `± p ^ k * d` (`p ∤ d`) with Hasse-derivative divisibility up to
order `ℓ` coprime to `k`, then `f` is irreducible in `ℤ[X]`. Proved by specializing
`irreducible_of_scaled_annulus_prime_pow` at `j = f.natDegree` and `β = n + d`. -/
theorem irreducible_of_perron_prime_pow {f : ℤ[X]} (hf : f.IsPrimitive)
    {α : ℝ} (hα : 0 < α)
    (hdom : ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * α ^ i <
      |(f.coeff f.natDegree : ℝ)| * α ^ f.natDegree)
    {n d k ℓ p : ℕ} (hk : 1 ≤ k) (hℓ : ℓ ≤ f.natDegree) (hp : p.Prime) (hpd : ¬ p ∣ d)
    (hn : α + (d : ℝ) ≤ (n : ℝ))
    (hfn : f.eval (n : ℤ) = (p : ℤ) ^ k * (d : ℤ) ∨
      f.eval (n : ℤ) = -((p : ℤ) ^ k * (d : ℤ)))
    (hcop : k.Coprime ℓ)
    (hdvd : ∀ i < ℓ, ((p : ℤ) ^ k) ∣ (Polynomial.hasseDeriv i f).eval (n : ℤ))
    (hndvd : 1 < k → ¬ (p : ℤ) ∣ (Polynomial.hasseDeriv ℓ f).eval (n : ℤ)) :
    Irreducible f := by
  have hd_pos : 0 < (d : ℝ) := by
    have hd_ne : d ≠ 0 := fun h0 ↦ hpd (h0 ▸ dvd_zero p)
    positivity
  exact irreducible_of_scaled_annulus_prime_pow hf hα (by linarith : α < (n : ℝ) + (d : ℝ)) le_rfl
    ((scaled_annulus_dom_at_natDegree_iff f α ((n : ℝ) + (d : ℝ))).mpr hdom)
    hk hℓ hp hpd hn (by linarith) hfn hcop hdvd hndvd

/-! ### Prime and prime-power corollaries -/

private lemma irreducible_of_isPrimitive_of_natDegree_eq_one {f : ℤ[X]} (hf : f.IsPrimitive)
    (hdeg : f.natDegree = 1) : Irreducible f := by
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hnu : ¬ IsUnit f := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnu, fun a b hab ↦ ?_⟩
  have ha_ne : a ≠ 0 := fun h0 ↦ hf_ne (by simp [hab, h0])
  have hb_ne : b ≠ 0 := fun h0 ↦ hf_ne (by simp [hab, h0])
  have hsum : a.natDegree + b.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hdeg]
  rcases eq_or_ne a.natDegree 0 with ha0 | ha_pos
  · left
    have ha_prim : a.IsPrimitive := isPrimitive_of_dvd hf ⟨b, hab⟩
    have ha_eq : a = C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ha0
    exact ha_eq ▸ (ha_prim (a.coeff 0) ⟨1, by rw [mul_one, ← ha_eq]⟩).map C
  · right
    have hb0 : b.natDegree = 0 := by omega
    have hb_prim : b.IsPrimitive := isPrimitive_of_dvd hf ⟨a, by rw [hab, mul_comm]⟩
    have hb_eq : b = C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hb0
    exact hb_eq ▸ (hb_prim (b.coeff 0) ⟨1, by rw [mul_one, ← hb_eq]⟩).map C

private lemma exists_eq_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ {d : ℕ}, 1 ≤ d → ∃ r d₀ : ℕ, d = p ^ r * d₀ ∧ ¬ p ∣ d₀ ∧ d₀ ≤ d := by
  intro d hd
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨d', rfl⟩
      have hd'1 : 1 ≤ d' := by
        rcases eq_or_ne d' 0 with rfl | hne <;> omega
      have hd'_lt : d' < p * d' := lt_mul_of_one_lt_left (by omega) hp.one_lt
      rcases ih d' hd'_lt hd'1 with ⟨r, d₀, rfl, hndvd, hle⟩
      exact ⟨r + 1, d₀, by rw [pow_succ', mul_assoc], hndvd, hle.trans hd'_lt.le⟩
    · exact ⟨0, d, by simp, hpd, le_rfl⟩

private theorem irreducible_of_prime_or_primePow_aux {f : ℤ[X]} (hf : f.IsPrimitive)
    {n d : ℕ} (hd : 1 ≤ d)
    (hsep : ∀ θ : ℂ, Polynomial.aeval θ f = 0 → (d : ℝ) < ‖(n : ℂ) - θ‖)
    (hdvd : d ∣ (f.eval (n : ℤ)).natAbs)
    (hval : ((f.eval (n : ℤ)).natAbs / d).Prime ∨
      (IsPrimePow ((f.eval (n : ℤ)).natAbs / d) ∧
        ((f.eval (n : ℤ)).natAbs / d).Coprime (f.derivative.eval (n : ℤ)).natAbs))
    (hirr : ∀ {d₀ k ℓ p : ℕ}, d₀ ≤ d → 1 ≤ k → ℓ ≤ f.natDegree → p.Prime → ¬ p ∣ d₀ →
      (f.eval (n : ℤ) = (p : ℤ) ^ k * (d₀ : ℤ) ∨
        f.eval (n : ℤ) = -((p : ℤ) ^ k * (d₀ : ℤ))) →
      k.Coprime ℓ →
      (∀ i < ℓ, ((p : ℤ) ^ k) ∣ (Polynomial.hasseDeriv i f).eval (n : ℤ)) →
      (1 < k → ¬ (p : ℤ) ∣ (Polynomial.hasseDeriv ℓ f).eval (n : ℤ)) → Irreducible f) :
    Irreducible f := by
  set q := (f.eval (n : ℤ)).natAbs / d
  have hqd_eq : q * d = (f.eval (n : ℤ)).natAbs := Nat.div_mul_cancel hdvd
  have hq_ge2 : 2 ≤ q := by
    rcases hval with hq | ⟨hq_pp, _⟩
    · exact hq.two_le
    · exact hq_pp.two_le
  have hfn_ge2 : 2 ≤ (f.eval (n : ℤ)).natAbs := by
    rw [← hqd_eq]
    calc
      2 ≤ q * 1 := by omega
      _ ≤ q * d := Nat.mul_le_mul_left q hd
  have hf_deg : 1 ≤ f.natDegree := natDegree_pos_of_isPrimitive_of_two_le_natAbs_eval hf hfn_ge2
  rcases hval with hq | ⟨hq_pp, hq_cop⟩
  · rcases eq_or_lt_of_le hf_deg with hdeg1 | hdeg2
    · exact irreducible_of_isPrimitive_of_natDegree_eq_one hf hdeg1.symm
    · have hpow_lt : (d : ℝ) ^ f.natDegree < |((f.eval (n : ℤ) : ℤ) : ℝ)| :=
        pow_lt_abs_eval_of_root_dist_gt (by omega) (Nat.cast_nonneg d) hsep
      have hd_sq_le : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ f.natDegree :=
        pow_le_pow_right₀ (by exact_mod_cast hd) hdeg2
      have habs_eq : |((f.eval (n : ℤ) : ℤ) : ℝ)| = (q : ℝ) * (d : ℝ) := by
        rw [abs_intCast_eq_natAbs, ← hqd_eq, Nat.cast_mul]
      have hd_lt_q_real : (d : ℝ) * (d : ℝ) < (q : ℝ) * (d : ℝ) := by
        calc
          (d : ℝ) * (d : ℝ) = (d : ℝ) ^ 2 := (sq _).symm
          _ ≤ (d : ℝ) ^ f.natDegree := hd_sq_le
          _ < |((f.eval (n : ℤ) : ℤ) : ℝ)| := hpow_lt
          _ = (q : ℝ) * (d : ℝ) := habs_eq
      have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hdq : d < q := by
        exact_mod_cast lt_of_mul_lt_mul_right hd_lt_q_real hd_pos.le
      have hqd_ndvd : ¬ q ∣ d := Nat.not_dvd_of_pos_of_lt hd hdq
      have hfn_sign : f.eval (n : ℤ) = (q : ℤ) ^ 1 * (d : ℤ) ∨
          f.eval (n : ℤ) = -((q : ℤ) ^ 1 * (d : ℤ)) := by
        rcases Int.natAbs_eq (f.eval (n : ℤ)) with h | h <;> rw [← hqd_eq] at h
        · left; push_cast at h ⊢; simpa using h
        · right; push_cast at h ⊢; simpa using h
      refine hirr le_rfl le_rfl hf_deg hq hqd_ndvd hfn_sign (Nat.coprime_one_left 1) ?_
        (fun hlt ↦ absurd hlt (lt_irrefl 1))
      intro i hi
      have hi0 : i = 0 := by omega
      rw [hi0, Polynomial.hasseDeriv_zero, LinearMap.id_apply, pow_one]
      rcases hfn_sign with h | h <;> simp [h]
  · obtain ⟨p, k₀, hp, hk₀_pos, hpk₀⟩ := (isPrimePow_nat_iff q).mp hq_pp
    obtain ⟨r, d₀, hd_eq, hpd₀, hd₀_le⟩ := exists_eq_pow_mul_not_dvd hp hd
    set k := k₀ + r
    have habs_fact : (f.eval (n : ℤ)).natAbs = p ^ k * d₀ := by
      rw [← hqd_eq, ← hpk₀, hd_eq, ← mul_assoc, ← pow_add]
    have hfn_sign : f.eval (n : ℤ) = (p : ℤ) ^ k * (d₀ : ℤ) ∨
        f.eval (n : ℤ) = -((p : ℤ) ^ k * (d₀ : ℤ)) := by
      rcases Int.natAbs_eq (f.eval (n : ℤ)) with h | h <;> rw [habs_fact] at h
      · left; push_cast at h ⊢; exact h
      · right; push_cast at h ⊢; exact h
    have hdvd0 : ∀ i < 1, ((p : ℤ) ^ k) ∣ (Polynomial.hasseDeriv i f).eval (n : ℤ) := by
      intro i hi
      have hi0 : i = 0 := by omega
      rw [hi0, Polynomial.hasseDeriv_zero, LinearMap.id_apply]
      rcases hfn_sign with h | h <;> simp [h]
    have hndvd1 : 1 < k → ¬ (p : ℤ) ∣ (Polynomial.hasseDeriv 1 f).eval (n : ℤ) := by
      intro _ hp_deriv
      rw [Polynomial.hasseDeriv_one] at hp_deriv
      have hp_abs : p ∣ (f.derivative.eval (n : ℤ)).natAbs := Int.ofNat_dvd_left.mp hp_deriv
      have hp_q : p ∣ q := hpk₀ ▸ dvd_pow_self p hk₀_pos.ne'
      exact hp.not_dvd_one (hq_cop ▸ Nat.dvd_gcd hp_q hp_abs)
    exact hirr hd₀_le (by omega) hf_deg hp hpd₀ hfn_sign (Nat.coprime_one_right k) hdvd0 hndvd1

/-- If a primitive polynomial `f : ℤ[X]` satisfies the unscaled annular dominance inequality on
`0 < α < β` and at an integer `n` with `α + d ≤ n ≤ β - d` (`1 ≤ d`) the quotient `|f(n)| / d` is
either prime or a prime power coprime to `|f'(n)|`, then `f` is irreducible in `ℤ[X]`. -/
theorem irreducible_of_annulus_prime_or_primePow {f : ℤ[X]} (hf : f.IsPrimitive)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {j : ℕ} (hj : j ≤ f.natDegree)
    (hdom : ∑ i ∈ (Finset.range (f.natDegree + 1)).erase j, |(f.coeff i : ℝ)| * β ^ i <
      |(f.coeff j : ℝ)| * α ^ j)
    {n d : ℕ} (hd : 1 ≤ d) (hn_lo : α + (d : ℝ) ≤ (n : ℝ)) (hn_hi : (n : ℝ) ≤ β - (d : ℝ))
    (hdvd : d ∣ (f.eval (n : ℤ)).natAbs)
    (hval : ((f.eval (n : ℤ)).natAbs / d).Prime ∨
      (IsPrimePow ((f.eval (n : ℤ)).natAbs / d) ∧
        ((f.eval (n : ℤ)).natAbs / d).Coprime (f.derivative.eval (n : ℤ)).natAbs)) :
    Irreducible f :=
  irreducible_of_prime_or_primePow_aux hf hd
    (fun _ hθ ↦ root_dist_gt_of_annulus_sep hn_lo hn_hi
      (norm_lt_or_lt_norm_of_annulus_dom hα hαβ hj hdom hθ))
    hdvd hval fun {d₀ _ _ _} hd₀_le hk hℓ hp hpd₀ hfn hcop hdvd' hndvd' ↦
      irreducible_of_annulus_prime_pow hf hα hαβ hj hdom hk hℓ hp hpd₀
        (by linarith [Nat.cast_le (α := ℝ).mpr hd₀_le])
        (by linarith [Nat.cast_le (α := ℝ).mpr hd₀_le])
        hfn hcop hdvd' hndvd'

/-- If a primitive polynomial `f : ℤ[X]` satisfies the `(β / α) ^ (f.natDegree - j)`-scaled annular
dominance inequality on `0 < α < β` and at an integer `n` with `α + d ≤ n ≤ β - d` (`1 ≤ d`) the
quotient `|f(n)| / d` is either prime or a prime power coprime to `|f'(n)|`, then `f` is
irreducible in `ℤ[X]`. -/
theorem irreducible_of_scaled_annulus_prime_or_primePow {f : ℤ[X]} (hf : f.IsPrimitive)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {j : ℕ} (hj : j ≤ f.natDegree)
    (hdom : (β / α) ^ (f.natDegree - j) *
        ∑ i ∈ (Finset.range (f.natDegree + 1)).erase j, |(f.coeff i : ℝ)| * α ^ i <
      |(f.coeff j : ℝ)| * α ^ j)
    {n d : ℕ} (hd : 1 ≤ d) (hn_lo : α + (d : ℝ) ≤ (n : ℝ)) (hn_hi : (n : ℝ) ≤ β - (d : ℝ))
    (hdvd : d ∣ (f.eval (n : ℤ)).natAbs)
    (hval : ((f.eval (n : ℤ)).natAbs / d).Prime ∨
      (IsPrimePow ((f.eval (n : ℤ)).natAbs / d) ∧
        ((f.eval (n : ℤ)).natAbs / d).Coprime (f.derivative.eval (n : ℤ)).natAbs)) :
    Irreducible f :=
  irreducible_of_prime_or_primePow_aux hf hd
    (fun _ hθ ↦ root_dist_gt_of_annulus_sep hn_lo hn_hi
      (norm_lt_or_lt_norm_of_scaled_annulus_dom hα hαβ hj hdom hθ))
    hdvd hval fun {d₀ _ _ _} hd₀_le hk hℓ hp hpd₀ hfn hcop hdvd' hndvd' ↦
      irreducible_of_scaled_annulus_prime_pow hf hα hαβ hj hdom hk hℓ hp hpd₀
        (by linarith [Nat.cast_le (α := ℝ).mpr hd₀_le])
        (by linarith [Nat.cast_le (α := ℝ).mpr hd₀_le])
        hfn hcop hdvd' hndvd'

/-- If a primitive polynomial `f : ℤ[X]` satisfies Perron's dominance inequality at `α > 0` and at
an integer `n ≥ α + d` (`1 ≤ d`) the quotient `|f(n)| / d` is either prime or a prime power coprime
to `|f'(n)|`, then `f` is irreducible in `ℤ[X]`. -/
theorem irreducible_of_perron_prime_or_primePow {f : ℤ[X]} (hf : f.IsPrimitive)
    {α : ℝ} (hα : 0 < α)
    (hdom : ∑ i ∈ Finset.range f.natDegree, |(f.coeff i : ℝ)| * α ^ i <
      |(f.coeff f.natDegree : ℝ)| * α ^ f.natDegree)
    {n d : ℕ} (hd : 1 ≤ d) (hn : α + (d : ℝ) ≤ (n : ℝ))
    (hdvd : d ∣ (f.eval (n : ℤ)).natAbs)
    (hval : ((f.eval (n : ℤ)).natAbs / d).Prime ∨
      (IsPrimePow ((f.eval (n : ℤ)).natAbs / d) ∧
        ((f.eval (n : ℤ)).natAbs / d).Coprime (f.derivative.eval (n : ℤ)).natAbs)) :
    Irreducible f := by
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  exact irreducible_of_scaled_annulus_prime_or_primePow hf hα
    (by linarith : α < (n : ℝ) + (d : ℝ)) le_rfl
    ((scaled_annulus_dom_at_natDegree_iff f α ((n : ℝ) + (d : ℝ))).mpr hdom)
    hd hn (by linarith) hdvd hval

/-! ### Higher-order `(k, ℓ) = (3, 2)` witnesses and strict separation -/

private lemma isPrimitive_of_coeff_isUnit {f : ℤ[X]} (i : ℕ) (hu : IsUnit (f.coeff i)) :
    f.IsPrimitive := by
  rintro r ⟨q, hq⟩
  refine isUnit_of_dvd_unit ⟨q.coeff i, ?_⟩ hu
  simpa [Polynomial.coeff_C_mul] using congr_arg (fun P : ℤ[X] ↦ P.coeff i) hq

/-- Concrete cubic witness `9 X ^ 3 + X ^ 2 + X - 5` in the higher-order `(k, ℓ) = (3, 2)` regime
for `irreducible_of_perron_prime_pow` (`α = 1`, `d = 2`, `n = 3`, `p = 5`, `f(3) = 250 = 5 ^ 3 * 2`,
`f'(3) = 250`, `(hasseDeriv 2 f).eval 3 = 82`), where `5 ∣ f'(3)` prevents direct application of
`irreducible_of_perron_prime_or_primePow` at `(n, d) = (3, 2)`. -/
theorem irreducible_witness_perron_prime_pow :
    Irreducible (9 * X ^ 3 + X ^ 2 + X - 5 : ℤ[X]) ∧
      (5 : ℤ) ∣ (9 * X ^ 3 + X ^ 2 + X - 5 : ℤ[X]).derivative.eval 3 := by
  set f : ℤ[X] := 9 * X ^ 3 + X ^ 2 + X - 5
  have hdeg : f.natDegree = 3 := by
    dsimp [f]; compute_degree!
  have hf_prim : f.IsPrimitive := by
    refine isPrimitive_of_coeff_isUnit 1 ?_
    have hc1 : f.coeff 1 = 1 := by simp [f]
    rw [hc1]
    exact isUnit_one
  refine ⟨irreducible_of_perron_prime_pow hf_prim (α := 1) (by norm_num) ?_
    (n := 3) (d := 2) (k := 3) (ℓ := 2) (p := 5)
    (by decide) (by omega) (by decide) (by decide) (by norm_num)
    (Or.inl (by simp [f])) (by decide) ?_ ?_, ?_⟩
  · rw [hdeg]
    simp [f, Finset.sum_range_succ, Polynomial.coeff_X]
    norm_num
  · intro i hi
    rw [← eval_iterate_derivative_ediv_factorial]
    interval_cases i <;> simp [f]
  · intro _
    rw [← eval_iterate_derivative_ediv_factorial]
    simp [f]
  · simp [f]

/-- Concrete cubic witness `-X ^ 3 + 89 X ^ 2 - X - 3` in the higher-order `(k, ℓ) = (3, 2)` regime
for `irreducible_of_annulus_prime_pow` (`α = 1`, `β = 3`, `j = 2`, `d = 1`, `n = 2`, `p = 7`,
`f(2) = 343 = 7 ^ 3`, `f'(2) = 343`, `(hasseDeriv 2 f).eval 2 = 83`). -/
theorem irreducible_witness_annulus_prime_pow :
    Irreducible (-X ^ 3 + 89 * X ^ 2 - X - 3 : ℤ[X]) := by
  set f : ℤ[X] := -X ^ 3 + 89 * X ^ 2 - X - 3
  have hdeg : f.natDegree = 3 := by
    dsimp [f]; compute_degree!
  have hf_prim : f.IsPrimitive := by
    refine isPrimitive_of_coeff_isUnit 1 ?_
    have hc1 : f.coeff 1 = -1 := by simp [f]
    rw [hc1]
    exact isUnit_neg_one
  refine irreducible_of_annulus_prime_pow hf_prim (α := 1) (β := 3) (j := 2)
    (by norm_num) (by norm_num) (by omega) ?_
    (n := 2) (d := 1) (k := 3) (ℓ := 2) (p := 7)
    (by decide) (by omega) (by decide) (by decide) (by norm_num) (by norm_num)
    (Or.inl (by simp [f])) (by decide) ?_ ?_
  · rw [hdeg]
    have herase : (Finset.range 4).erase 2 = {0, 1, 3} := by decide
    rw [herase]
    simp [f, Polynomial.coeff_X]
    norm_num
  · intro i hi
    rw [← eval_iterate_derivative_ediv_factorial]
    interval_cases i <;> simp [f]
  · intro _
    rw [← eval_iterate_derivative_ediv_factorial]
    simp [f]

/-- Concrete cubic witness `-X ^ 3 + 34 X ^ 2 + X - 5` in the higher-order `(k, ℓ) = (3, 2)` regime
for `irreducible_of_scaled_annulus_prime_pow` (`α = 1`, `β = 3`, `j = 2`, `d = 1`, `n = 2`, `p = 5`,
`f(2) = 125 = 5 ^ 3`, `f'(2) = 125`, `(hasseDeriv 2 f).eval 2 = 28`), strictly separating the
scaled annular dominance condition (`21 < 34`) from the unscaled annular dominance condition
(`35 < 34`, false) at `(α, β, j) = (1, 3, 2)`. -/
theorem irreducible_witness_scaled_annulus_prime_pow :
    Irreducible (-X ^ 3 + 34 * X ^ 2 + X - 5 : ℤ[X]) ∧
      ¬ (∑ i ∈ (Finset.range 4).erase 2,
          |((-X ^ 3 + 34 * X ^ 2 + X - 5 : ℤ[X]).coeff i : ℝ)| * (3 : ℝ) ^ i <
        |((-X ^ 3 + 34 * X ^ 2 + X - 5 : ℤ[X]).coeff 2 : ℝ)| * (1 : ℝ) ^ 2) := by
  set f : ℤ[X] := -X ^ 3 + 34 * X ^ 2 + X - 5
  have hdeg : f.natDegree = 3 := by
    dsimp [f]; compute_degree!
  have hf_prim : f.IsPrimitive := by
    refine isPrimitive_of_coeff_isUnit 1 ?_
    have hc1 : f.coeff 1 = 1 := by simp [f]
    rw [hc1]
    exact isUnit_one
  have herase : (Finset.range 4).erase 2 = {0, 1, 3} := by decide
  refine ⟨irreducible_of_scaled_annulus_prime_pow hf_prim (α := 1) (β := 3) (j := 2)
    (by norm_num) (by norm_num) (by omega) ?_
    (n := 2) (d := 1) (k := 3) (ℓ := 2) (p := 5)
    (by decide) (by omega) (by decide) (by decide) (by norm_num) (by norm_num)
    (Or.inl (by simp [f])) (by decide) ?_ ?_, ?_⟩
  · rw [hdeg, herase]
    simp [f, Polynomial.coeff_X]
    norm_num
  · intro i hi
    rw [← eval_iterate_derivative_ediv_factorial]
    interval_cases i <;> simp [f]
  · intro _
    rw [← eval_iterate_derivative_ediv_factorial]
    simp [f]
  · rw [herase]
    simp [f, Polynomial.coeff_X]
    norm_num

end Papers.arxiv_2309_08502
