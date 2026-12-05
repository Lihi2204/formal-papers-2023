module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, "A New Lower Bound in the
   $abc$ Conjecture", arXiv:2301.11056 (v1), https://arxiv.org/abs/2301.11056v1, DOI:
   https://doi.org/10.4153/S0008439523000784. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.L1MinkowskiHlawka
public import Mathlib.RingTheory.Radical.NatInt
public import Papers.arxiv_2301_11056.FullKernelSublattice

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting
import TauCeti.NumberTheory.PrimeCounting

/-!
# Kernel Sublattice $abc$ Triples (Lemma 3.1)

Formalization of Lemma 3.1 of Curtis Bright,
*A new lower bound in the $abc$ conjecture* (`arXiv:2301.11056`, Section 3), together with the
radical, prime-product, and asymptotic helper lemmas shared with Theorem 3.2:

1. **Radical and prime-product bounds (`radical_prod_oddPrime_le`, `nth_prime_le_sq`,
   `one_le_prod_log_oddPrime`, `prod_log_oddPrime_le_pow`, `isEquivalent_mul_logb_eventually_le`)**:
   elementary upper and lower bounds for `UniqueFactorizationMonoid.radical` on odd-prime power
   products, Chebyshev's quadratic prime bound `p_n ≤ 25 n^2`, logarithmic prime product bounds,
   and asymptotic upper bounds for `m(n) ~ n log₂ n`.
2. **Lemma 3.1 (`exists_abcTriple_of_kernelSublattice_explicit`,
   `exists_abcTriple_of_kernelSublattice`, )**: constructs an $abc$ triple
   `(a, b, c)` from a short vector of `fullKernelSublattice n (m n)` via
   `ZLattice.exists_ne_zero_mem_l1Norm_le_hermite`, satisfying
   `(2^{m-1} / ∏_{i=1}^n p_i) rad(abc) ≤ c` and
   `2 log c ≤ ((n + O(log n)) / δ) (2^{m-1} n^3 ∏_{i=1}^n log p_i)^{1/(n+1)}`.

## Main declarations

- `radical_prod_oddPrime_le`
- `nth_prime_le_sq`
- `one_le_prod_log_oddPrime`
- `prod_log_oddPrime_le_pow`
- `isEquivalent_mul_logb_eventually_le`
- `exists_abcTriple_of_kernelSublattice_explicit`
- `exists_abcTriple_of_kernelSublattice`

## Source correspondence

- `abc-lower-clean.tex`, Section 1: `radical_prod_oddPrime_le`
- `abc-lower-clean.tex`, Section 3, Lemma 3.1:
  `exists_abcTriple_of_kernelSublattice_explicit`, `exists_abcTriple_of_kernelSublattice`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11056

open Asymptotics Filter Finset MeasureTheory Module Submodule
open scoped Topology

/-! ### Radical and Prime-Product Helpers -/

/-- The radical of any product of powers of the first `n` odd primes is at most their product. -/
theorem radical_prod_oddPrime_le (n : ℕ) (e : Fin n → ℕ) :
    UniqueFactorizationMonoid.radical (∏ i : Fin n, oddPrime i ^ e i) ≤
      ∏ i : Fin n, oddPrime i := by
  rw [Nat.radical_eq_prod_primeFactors]
  have hsub : (∏ i : Fin n, oddPrime i ^ e i).primeFactors ⊆
      Finset.univ.image (fun i : Fin n ↦ oddPrime i) := by
    intro p hp
    obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hex : ∀ s : Finset (Fin n),
        p ∣ ∏ i ∈ s, oddPrime i ^ e i → ∃ i ∈ s, p ∣ oddPrime i ^ e i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [hp_prime.not_dvd_one]
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        intro hd
        rcases hp_prime.dvd_mul.mp hd with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a s, h1⟩
        · obtain ⟨i, hi, hid⟩ := ih h2
          exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩
    obtain ⟨i, _, hi⟩ := hex Finset.univ hp_dvd
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (((oddPrime_prime i).eq_one_or_self_of_dvd p
      (hp_prime.dvd_of_dvd_pow hi)).resolve_left hp_prime.ne_one).symm⟩
  exact (Finset.prod_le_prod_of_subset_of_one_le hsub fun _ hp _ ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact (oddPrime_prime i).pos).trans_eq
    (Finset.prod_image fun i _ j _ hij ↦ Fin.ext (oddPrime_injective hij))

/-- Chebyshev upper bound `(Nat.nth Nat.Prime n : ℝ) ≤ 25 * (n : ℝ) ^ 2` for `4 ≤ n`. -/
theorem nth_prime_le_sq {n : ℕ} (hn4 : 4 ≤ n) :
    (Nat.nth Nat.Prime n : ℝ) ≤ 25 * (n : ℝ) ^ 2 := by
  set x : ℝ := (Nat.nth Nat.Prime n : ℝ)
  have h4 : 4 ≤ Nat.nth Nat.Prime n := by linarith [Nat.add_two_le_nth_prime n]
  have hx_pos : 0 < x := by dsimp only [x]; exact_mod_cast (by omega : 0 < Nat.nth Nat.Prime n)
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlogp : Real.log x ≤ 2 * Real.sqrt x := by
    have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      conv_lhs => rw [← Real.sq_sqrt hx_pos.le, Real.log_pow]
      push_cast; ring
    linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
  have hpi := Chebyshev.pi_ge_of_four_le h4
  rw [Nat.primeCounting_nth_prime] at hpi
  have h1 : x * Real.log 2 ≤ ((n : ℝ) + 1) * Real.log x := by
    exact_mod_cast (div_le_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < _)))).mp hpi
  have h2 : Real.sqrt x * Real.log 2 ≤ 2 * ((n : ℝ) + 1) := by
    have h3 : Real.sqrt x * Real.sqrt x * Real.log 2 ≤ 2 * ((n : ℝ) + 1) * Real.sqrt x := by
      calc Real.sqrt x * Real.sqrt x * Real.log 2 = x * Real.log 2 := by
            rw [Real.mul_self_sqrt hx_pos.le]
        _ ≤ ((n : ℝ) + 1) * Real.log x := h1
        _ ≤ ((n : ℝ) + 1) * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left hlogp (by positivity)
        _ = 2 * ((n : ℝ) + 1) * Real.sqrt x := by ring
    exact le_of_mul_le_mul_right (by linarith) hsqrt_pos
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have hlog4 : 1 < Real.log 4 :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog4
    push_cast at hlog4
    linarith
  have hsqrt_le : Real.sqrt x ≤ 5 * (n : ℝ) := by
    have hn4' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    nlinarith [Real.sqrt_nonneg x]
  calc x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx_pos.le).symm
    _ ≤ (5 * (n : ℝ)) * (5 * (n : ℝ)) := mul_le_mul hsqrt_le hsqrt_le hsqrt_pos.le (by positivity)
    _ = 25 * (n : ℝ) ^ 2 := by ring

/-- Upper bound `Real.log (oddPrime n) ≤ 16 * (n : ℝ) ^ (1 / 4 : ℝ)` for `23 ≤ n`. -/
private theorem log_oddPrime_le_rpow_quarter {n : ℕ} (hn23 : 23 ≤ n) :
    Real.log (oddPrime n) ≤ 16 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hp_pos : (0 : ℝ) < (oddPrime n : ℝ) := Nat.cast_pos.mpr (oddPrime_prime n).pos
  have hp_le : (oddPrime n : ℝ) ≤ (10 * (n : ℝ)) ^ 2 := by
    have h1 := nth_prime_le_sq (by omega : 4 ≤ n + 1)
    rw [← oddPrime_def, Nat.cast_add, Nat.cast_one] at h1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    calc (oddPrime n : ℝ) ≤ 25 * ((n : ℝ) + 1) ^ 2 := h1
      _ ≤ 25 * (2 * (n : ℝ)) ^ 2 := by gcongr; linarith
      _ = (10 * (n : ℝ)) ^ 2 := by ring
  have hlog_rpow : Real.log (oddPrime n) ≤ 8 * (oddPrime n : ℝ) ^ (1 / 8 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp_pos (1 / 8 : ℝ))
    rw [Real.log_rpow hp_pos] at h
    linarith
  have h10_le : (10 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    calc (10 : ℝ) ^ (1 / 4 : ℝ) ≤ ((2 : ℝ) ^ 4) ^ (1 / 4 : ℝ) := by gcongr; norm_num
      _ = 2 := by rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two]; norm_num
  calc Real.log (oddPrime n) ≤ 8 * (oddPrime n : ℝ) ^ (1 / 8 : ℝ) := hlog_rpow
    _ ≤ 8 * (((10 * (n : ℝ)) ^ 2) ^ (1 / 8 : ℝ)) := by gcongr
    _ = 8 * (10 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast (10 * (n : ℝ)), ← Real.rpow_mul (by positivity),
          Real.mul_rpow (by norm_num) (by positivity)]
        push_cast; norm_num; ring
    _ ≤ 16 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        have : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
        nlinarith

/-- Lower bound `1 ≤ ∏ i : Fin n, Real.log (oddPrime i)`. -/
theorem one_le_prod_log_oddPrime (n : ℕ) : 1 ≤ ∏ i : Fin n, Real.log (oddPrime i) :=
  Finset.prod_induction _ (fun x : ℝ ↦ (1 : ℝ) ≤ x)
    (fun _ _ ha hb ↦ one_mul (1 : ℝ) ▸ mul_le_mul ha hb zero_le_one (by linarith))
    le_rfl fun i _ ↦ one_le_log_oddPrime i

/-- Power upper bound `∏ i : Fin n, Real.log (oddPrime i) ≤ B ^ n` when each factor is `≤ B`. -/
theorem prod_log_oddPrime_le_pow (n : ℕ) {B : ℝ}
    (hB : ∀ i : Fin n, Real.log (oddPrime i) ≤ B) :
    ∏ i : Fin n, Real.log (oddPrime i) ≤ B ^ n := by
  suffices h : ∀ s : Finset (Fin n), ∏ i ∈ s, Real.log (oddPrime i) ≤ B ^ s.card by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hB a) ih (Finset.prod_nonneg fun i _ ↦ (log_oddPrime_pos i).le)
      ((log_oddPrime_pos a).le.trans (hB a))

/-- An asymptotic equivalence `m(n) ~ n log₂ n` implies `m(n) ≤ (1 + ε) n log₂ n` eventually. -/
theorem isEquivalent_mul_logb_eventually_le {m : ℕ → ℕ}
    (hm : (fun n : ℕ ↦ (m n : ℝ)) ~[Filter.atTop] fun n : ℕ ↦ (n : ℝ) * Real.logb 2 n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, (m n : ℝ) ≤ (1 + ε) * (n : ℝ) * Real.logb 2 n := by
  have hdiff := hm.isLittleO.def hε
  filter_upwards [hdiff, eventually_ge_atTop 2] with n hn_diff hn2
  dsimp only [Pi.sub_apply] at hn_diff
  have hlogb_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
  have h2 : ‖(n : ℝ) * Real.logb 2 (n : ℝ)‖ = (n : ℝ) * Real.logb 2 (n : ℝ) :=
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hlogb_nn)
  rw [Real.norm_eq_abs, h2] at hn_diff
  linarith [le_abs_self ((m n : ℝ) - (n : ℝ) * Real.logb 2 (n : ℝ))]

/-! ### Lemma 3.1: Short Vectors in Kernel Sublattices Yield Exceptional $abc$ Triples -/

/-- Under `1 ≤ m n` and `m n ≤ (5 / 4) * n * logb 2 n` eventually, the `(n + 1)`-st root of the
covolume of `fullKernelSublattice n (m n)` is eventually bounded by `16 * n ^ (7 / 4 : ℝ)`. -/
private theorem root_covolume_eventually_le {m : ℕ → ℕ}
    (hm_pos : ∀ᶠ n in atTop, 1 ≤ m n)
    (hm_quarter : ∀ᶠ n in atTop, (m n : ℝ) ≤ (1 + (1 / 4 : ℝ)) * (n : ℝ) * Real.logb 2 n) :
    ∀ᶠ n in atTop,
      (ZLattice.covolume (fullKernelSublattice n (m n)) volume) ^ (1 / ((n : ℝ) + 1)) ≤
        16 * (n : ℝ) ^ (7 / 4 : ℝ) := by
  filter_upwards [hm_pos, hm_quarter, eventually_ge_atTop 24] with n hm1 hm_le hn24
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  set V := ZLattice.covolume (fullKernelSublattice n (m n)) volume
  have hV_eq : V = (2 : ℝ) ^ (m n - 1) * (n : ℝ) ^ 3 * ∏ i : Fin n, Real.log (oddPrime i) :=
    covolume_fullKernelSublattice (by omega : 2 ≤ n) hm1
  have hprod_ge1 : 1 ≤ ∏ i : Fin n, Real.log (oddPrime i) := one_le_prod_log_oddPrime n
  have hprod_pos : 0 < ∏ i : Fin n, Real.log (oddPrime i) := lt_of_lt_of_le zero_lt_one hprod_ge1
  have hV_ge1 : 1 ≤ V := by
    rw [hV_eq]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (m n - 1) := one_le_pow₀ one_le_two
    have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn_ge1
    exact one_mul (1 : ℝ) ▸ mul_le_mul
      (one_mul (1 : ℝ) ▸ mul_le_mul h2 hn3 zero_le_one (by positivity))
      hprod_ge1 zero_le_one (by positivity)
  have hfac1 : ((2 : ℝ) ^ (m n - 1)) ^ (1 / (n : ℝ)) ≤ (n : ℝ) ^ (5 / 4 : ℝ) := by
    calc ((2 : ℝ) ^ (m n - 1)) ^ (1 / (n : ℝ))
        ≤ ((2 : ℝ) ^ (m n)) ^ (1 / (n : ℝ)) := Real.rpow_le_rpow (by positivity)
          (pow_le_pow_right₀ one_le_two (Nat.sub_le (m n) 1)) (by positivity)
      _ = (2 : ℝ) ^ ((m n : ℝ) / (n : ℝ)) := by
          rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two, mul_one_div]
      _ ≤ (2 : ℝ) ^ ((5 / 4 : ℝ) * Real.logb 2 (n : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_iff₀ hn_pos).mpr ?_)
          linarith [show (1 + (1 / 4 : ℝ)) * (n : ℝ) * Real.logb 2 (n : ℝ) =
            (5 / 4 : ℝ) * Real.logb 2 (n : ℝ) * (n : ℝ) by ring]
      _ = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ (5 / 4 : ℝ) := by
          rw [mul_comm, Real.rpow_mul zero_le_two]
      _ = (n : ℝ) ^ (5 / 4 : ℝ) := by rw [Real.rpow_logb zero_lt_two (by norm_num) hn_pos]
  have hfac2 : ((n : ℝ) ^ 3) ^ (1 / (n : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast (n : ℝ), ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat, mul_one_div]
    refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ((div_le_div_iff₀ hn_pos (by norm_num)).mpr ?_)
    have : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn24
    linarith
  have hfac3 : (∏ i : Fin n, Real.log (oddPrime i)) ^ (1 / (n : ℝ)) ≤
      16 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hprod_le : ∏ i : Fin n, Real.log (oddPrime i) ≤ (Real.log (oddPrime n)) ^ n :=
      prod_log_oddPrime_le_pow n fun i ↦ Real.log_le_log (Nat.cast_pos.mpr (oddPrime_prime i).pos)
        (Nat.cast_le.mpr (oddPrime_strictMono.monotone (by omega : (i : ℕ) ≤ n)))
    calc (∏ i : Fin n, Real.log (oddPrime i)) ^ (1 / (n : ℝ))
        ≤ ((Real.log (oddPrime n)) ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow hprod_pos.le hprod_le (by positivity)
      _ = Real.log (oddPrime n) := by
          rw [← Real.rpow_natCast (Real.log (oddPrime n)),
            ← Real.rpow_mul (log_oddPrime_pos n).le, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
      _ ≤ 16 * (n : ℝ) ^ (1 / 4 : ℝ) := log_oddPrime_le_rpow_quarter (by omega)
  calc V ^ (1 / ((n : ℝ) + 1))
      ≤ V ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hV_ge1 (one_div_le_one_div_of_le hn_pos (by linarith))
    _ = ((2 : ℝ) ^ (m n - 1)) ^ (1 / (n : ℝ)) * ((n : ℝ) ^ 3) ^ (1 / (n : ℝ)) *
          (∏ i : Fin n, Real.log (oddPrime i)) ^ (1 / (n : ℝ)) := by
        rw [hV_eq, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ (n : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * (16 * (n : ℝ) ^ (1 / 4 : ℝ)) := by
        exact mul_le_mul (mul_le_mul hfac1 hfac2 (Real.rpow_nonneg (pow_nonneg hn_pos.le 3) _)
          (Real.rpow_nonneg hn_pos.le _)) hfac3 (Real.rpow_nonneg hprod_pos.le _)
          (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _))
    _ = 16 * ((n : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ = 16 * (n : ℝ) ^ (7 / 4 : ℝ) := by
        congr 1; rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; norm_num

/-- For `C_l ≥ 0`, `C > 0`, and `δ > 0`, `(((n + C_l * log n) / δ) * (C * n ^ (7/4))) < n ^ 3`
for all sufficiently large `n`. -/
private theorem hermite_rhs_eventually_lt_cube {δ C_l C : ℝ} (hδ_pos : 0 < δ)
    (hCl_nn : 0 ≤ C_l) (hC_pos : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      (((n : ℝ) + C_l * Real.log n) / δ) * (C * (n : ℝ) ^ (7 / 4 : ℝ)) < (n : ℝ) ^ 3 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (((1 + C_l) * C / δ) ^ 4 + 1)
  filter_upwards [eventually_ge_atTop (max N 3)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hnum_le : (n : ℝ) + C_l * Real.log n ≤ (1 + C_l) * (n : ℝ) := by nlinarith
  have hK_lt_n : ((1 + C_l) * C / δ) ^ 4 < (n : ℝ) := by
    have hK_le : ((1 + C_l) * C / δ) ^ 4 + 1 ≤ (n : ℝ) :=
      hN.trans (by exact_mod_cast le_of_max_le_left hn)
    linarith
  have hcoeff_lt : (1 + C_l) * C / δ < (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_lt_rpow (by positivity) hK_lt_n (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_natCast ((1 + C_l) * C / δ), ← Real.rpow_mul (by positivity),
      Nat.cast_ofNat] at h1
    norm_num at h1
    exact h1
  calc (((n : ℝ) + C_l * Real.log n) / δ) * (C * (n : ℝ) ^ (7 / 4 : ℝ))
      ≤ (((1 + C_l) * (n : ℝ)) / δ) * (C * (n : ℝ) ^ (7 / 4 : ℝ)) := by gcongr
    _ = ((1 + C_l) * C / δ) * ((n : ℝ) * (n : ℝ) ^ (7 / 4 : ℝ)) := by ring
    _ < (n : ℝ) ^ (1 / 4 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (7 / 4 : ℝ)) := by gcongr
    _ = (n : ℝ) ^ (1 / 4 : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (7 / 4 : ℝ)) := by rw [Real.rpow_one]
    _ = (n : ℝ) ^ (3 : ℝ) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; norm_num
    _ = (n : ℝ) ^ 3 := by exact_mod_cast Real.rpow_natCast (n : ℝ) 3

/-- Decompose any vector `x ∈ fullKernelSublattice n m` into integer coordinates
`(e₀ : Fin n → ℤ, e_last : ℤ)` whose first `n` coordinates satisfy the kernel congruence
`∏ i, (oddPrime i mod 2^m)^{e₀ i} = 1`. -/
private theorem fullKernelSublattice_mem_decomp {n m : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : x ∈ fullKernelSublattice n m) :
    ∃ (e₀ : Fin n → ℤ) (e_last : ℤ),
      x = (∑ i : Fin n, (e₀ i : ℝ) • oddPrimeBasisVec n i) +
          (e_last : ℝ) • extraBasisVec n ∧
      ∏ i : Fin n, ZMod.unitOfCoprime (oddPrime i) (oddPrime_coprime_two_pow i m) ^ e₀ i = 1 := by
  rw [fullKernelSublattice_def, Submodule.mem_sup] at hx
  rcases hx with ⟨u, hu, v, hv, rfl⟩
  rw [kernelSublattice_def, ← Submodule.mem_toAddSubgroup, AddSubgroup.toIntSubmodule_toAddSubgroup,
    AddSubgroup.mem_map] at hu
  rcases hu with ⟨y, hy_ker, rfl⟩
  rw [Submodule.mem_span_singleton] at hv
  rcases hv with ⟨e_last, rfl⟩
  obtain ⟨e₀, he₀⟩ := (oddPrimeCoordEquiv n).surjective y
  subst he₀
  refine ⟨e₀, e_last, ?_, ?_⟩
  · simp only [LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype, coe_oddPrimeCoordEquiv_apply,
      Int.cast_smul_eq_zsmul]
  · rw [AddMonoidHom.mem_ker, oddPrimeModHom_oddPrimeCoordEquiv] at hy_ker
    exact Additive.ofMul.injective hy_ker

/-- Submultiplicativity of `UniqueFactorizationMonoid.radical` on `ℕ`. -/
private theorem nat_radical_mul_le (a b : ℕ) :
    UniqueFactorizationMonoid.radical (a * b) ≤
      UniqueFactorizationMonoid.radical a * UniqueFactorizationMonoid.radical b :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos a) (Nat.radical_pos b))
    UniqueFactorizationMonoid.radical_mul_dvd

/-- Construct an exceptional $abc$ triple from a nonzero coordinate vector `e₀ : Fin n → ℤ` in the
kernel of `oddPrimeModHom n m` (`1 ≤ m`). -/
private theorem abcTriple_of_kernel_coords {n m : ℕ} (hm : 1 ≤ m) {e₀ : Fin n → ℤ} (he₀ : e₀ ≠ 0)
    (hker : ∏ i : Fin n,
      ZMod.unitOfCoprime (oddPrime i) (oddPrime_coprime_two_pow i m) ^ e₀ i = 1) :
    ∃ a b c : ℕ,
      IsAbcTriple a b c ∧
      ((2 : ℝ) ^ (m - 1) / ∏ i : Fin n, (oddPrime i : ℝ)) *
        ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ≤ (c : ℝ) ∧
      2 * Real.log (c : ℝ) = ZLattice.l1Norm (oddPrimeCoordEquiv n e₀ : Fin (n + 1) → ℝ) := by
  obtain ⟨hP_pos, hQ_pos, hPQ_coprime, hprod⟩ := oddPrimePow_split n e₀
  set P := ∏ i : Fin n with 0 ≤ e₀ i, oddPrime i ^ (e₀ i).natAbs
  set Q := ∏ i : Fin n with e₀ i < 0, oddPrime i ^ (e₀ i).natAbs
  have hfilt_not : Finset.univ.filter (fun i : Fin n ↦ ¬ 0 ≤ e₀ i) =
      Finset.univ.filter (fun i : Fin n ↦ e₀ i < 0) := by ext i; simp [not_le]
  have hPQ_ne : P ≠ Q := by
    intro hPQ_eq
    have hP1 : P = 1 := hPQ_coprime.eq_one_of_dvd (hPQ_eq ▸ dvd_rfl)
    have hQ1 : Q = 1 := hPQ_eq ▸ hP1
    apply he₀; ext i; by_cases hi : 0 ≤ e₀ i
    · have hdvd : oddPrime i ^ (e₀ i).natAbs ∣ P := Finset.dvd_prod_of_mem
        (fun j : Fin n ↦ oddPrime j ^ (e₀ j).natAbs)
        (Finset.mem_filter (p := fun j : Fin n ↦ 0 ≤ e₀ j).mpr ⟨Finset.mem_univ i, hi⟩)
      rw [hP1, Nat.dvd_one, pow_eq_one_iff] at hdvd
      rcases hdvd with hp1 | habs
      · exact absurd hp1 (oddPrime_prime i).ne_one
      · simp only [Pi.zero_apply]; simp at habs; omega
    · have hdvd : oddPrime i ^ (e₀ i).natAbs ∣ Q := Finset.dvd_prod_of_mem
        (fun j : Fin n ↦ oddPrime j ^ (e₀ j).natAbs)
        (Finset.mem_filter (p := fun j : Fin n ↦ e₀ j < 0).mpr ⟨Finset.mem_univ i, not_le.mp hi⟩)
      rw [hQ1, Nat.dvd_one, pow_eq_one_iff] at hdvd
      rcases hdvd with hp1 | habs
      · exact absurd hp1 (oddPrime_prime i).ne_one
      · simp only [Pi.zero_apply]; simp at habs; omega
  let c : ℕ := max P Q; let b : ℕ := min P Q; let a : ℕ := c - b
  have hb_pos : 0 < b := lt_min hP_pos hQ_pos; have hbc_lt : b < c := min_lt_max.mpr hPQ_ne
  have ha_pos : 0 < a := by dsimp only [a]; omega
  have habc_sum : a + b = c := by dsimp only [a]; omega
  have hbc_coprime : Nat.Coprime b c := by
    rcases le_total P Q with hle | hle
    · dsimp only [b, c]; rw [min_eq_left hle, max_eq_right hle]; exact hPQ_coprime
    · dsimp only [b, c]; rw [min_eq_right hle, max_eq_left hle]; exact hPQ_coprime.symm
  have hPQ_mod : P ≡ Q [MOD 2 ^ m] := by
    let u : Fin n → (ZMod (2 ^ m))ˣ :=
      fun i ↦ ZMod.unitOfCoprime (oddPrime i) (oddPrime_coprime_two_pow i m)
    have hsplit : (∏ i : Fin n, u i ^ e₀ i) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 ≤ e₀ i), u i ^ (e₀ i).natAbs) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ e₀ i < 0), u i ^ (e₀ i).natAbs)⁻¹ := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ 0 ≤ e₀ i),
        hfilt_not]
      congr 1
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        conv_lhs => rw [← Int.natAbs_of_nonneg hi]; exact zpow_natCast _ _
      · rw [← Finset.prod_inv_distrib]; refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have he : e₀ i = -((e₀ i).natAbs : ℤ) := by omega
        conv_lhs => rw [he]; rw [zpow_neg, zpow_natCast]
    have hval := congrArg (Units.val : (ZMod (2 ^ m))ˣ → ZMod (2 ^ m))
      (mul_inv_eq_one.mp (hsplit.symm.trans hker))
    simp only [Units.coe_prod, Units.val_pow_eq_pow_val, u, ZMod.coe_unitOfCoprime] at hval
    have hP_cast : (P : ZMod (2 ^ m)) = ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 ≤ e₀ i),
        (oddPrime i : ZMod (2 ^ m)) ^ (e₀ i).natAbs := by dsimp only [P]; push_cast; rfl
    have hQ_cast : (Q : ZMod (2 ^ m)) = ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ e₀ i < 0),
        (oddPrime i : ZMod (2 ^ m)) ^ (e₀ i).natAbs := by dsimp only [Q]; push_cast; rfl
    rw [← hP_cast, ← hQ_cast] at hval
    exact (ZMod.natCast_eq_natCast_iff P Q (2 ^ m)).mp hval
  have hbc_mod : b ≡ c [MOD 2 ^ m] := by
    rcases le_total P Q with hle | hle
    · dsimp only [b, c]; rw [min_eq_left hle, max_eq_right hle]; exact hPQ_mod
    · dsimp only [b, c]; rw [min_eq_right hle, max_eq_left hle]; exact hPQ_mod.symm
  obtain ⟨k, hk_eq⟩ := (Nat.modEq_iff_dvd' hbc_lt.le).mp hbc_mod
  have ha_fact : a = 2 ^ (m - 1) * (2 * k) := by
    calc a = 2 ^ ((m - 1) + 1) * k := by rw [Nat.sub_add_cancel hm]; exact hk_eq
      _ = 2 ^ (m - 1) * (2 * k) := by rw [pow_succ]; ring
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [ha_fact, hk0] at ha_pos
  have hrad_a : UniqueFactorizationMonoid.radical a ≤ 2 * k := by
    have hsub : a.primeFactors ⊆ (2 * k).primeFactors := by
      intro p hp
      obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
      refine Nat.mem_primeFactors.mpr ⟨hp_prime, ?_, Nat.mul_ne_zero two_ne_zero hk_pos.ne'⟩
      rw [ha_fact] at hp_dvd
      rcases hp_prime.dvd_mul.mp hp_dvd with hp2 | hp2k
      · rw [(Nat.prime_two.eq_one_or_self_of_dvd p
          (hp_prime.dvd_of_dvd_pow hp2)).resolve_left hp_prime.ne_one]
        exact dvd_mul_right 2 k
      · exact hp2k
    have hrad_eq : UniqueFactorizationMonoid.radical a =
        UniqueFactorizationMonoid.radical (2 * k) := by
      rw [Nat.radical_eq_prod_primeFactors, Nat.radical_eq_prod_primeFactors]
      exact Finset.prod_congr (Finset.Subset.antisymm hsub
        (Nat.primeFactors_mono ⟨2 ^ (m - 1), by rw [ha_fact, mul_comm]⟩ ha_pos.ne')) fun _ _ ↦ rfl
    rw [hrad_eq]
    exact Nat.radical_le_self_iff.mpr (Nat.mul_pos zero_lt_two hk_pos).ne'
  have hbc_eq_PQ : b * c = P * Q := by
    rcases le_total P Q with hle | hle
    · dsimp only [b, c]; rw [min_eq_left hle, max_eq_right hle]
    · dsimp only [b, c]; rw [min_eq_right hle, max_eq_left hle, mul_comm]
  have hrad_bc : UniqueFactorizationMonoid.radical (b * c) ≤ ∏ i : Fin n, oddPrime i := by
    rw [hbc_eq_PQ, show P * Q = ∏ i : Fin n, oddPrime i ^ (e₀ i).natAbs by
      dsimp only [P, Q]; rw [← hfilt_not, Finset.prod_filter_mul_prod_filter_not]]
    exact radical_prod_oddPrime_le n (fun i ↦ (e₀ i).natAbs)
  have hrad_abc_nat :
      (2 ^ (m - 1) * UniqueFactorizationMonoid.radical (a * b * c)) ≤
        c * ∏ i : Fin n, oddPrime i := by
    calc 2 ^ (m - 1) * UniqueFactorizationMonoid.radical (a * b * c)
        = 2 ^ (m - 1) * UniqueFactorizationMonoid.radical (a * (b * c)) := by rw [mul_assoc]
      _ ≤ 2 ^ (m - 1) *
            (UniqueFactorizationMonoid.radical a * UniqueFactorizationMonoid.radical (b * c)) :=
          Nat.mul_le_mul_left _ (nat_radical_mul_le a (b * c))
      _ = (2 ^ (m - 1) * UniqueFactorizationMonoid.radical a) *
            UniqueFactorizationMonoid.radical (b * c) := by ring
      _ ≤ c * ∏ i : Fin n, oddPrime i := Nat.mul_le_mul
          ((Nat.mul_le_mul_left _ hrad_a).trans (ha_fact ▸ Nat.sub_le c b)) hrad_bc
  have hprod_pos : (0 : ℝ) < ∏ i : Fin n, (oddPrime i : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (oddPrime_prime i).pos
  have hbound1 : ((2 : ℝ) ^ (m - 1) / ∏ i : Fin n, (oddPrime i : ℝ)) *
      ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ≤ (c : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hprod_pos]
    have hreal : ((2 ^ (m - 1) * UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ≤
        ((c * ∏ i : Fin n, oddPrime i : ℕ) : ℝ) := Nat.cast_le.mpr hrad_abc_nat
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_prod] at hreal
    exact hreal
  have hheight : ratHeight (∏ i : Fin n, ((oddPrime i : ℚ)) ^ e₀ i) = c := by
    let r : ℚ := Rat.mk' (P : ℤ) Q hQ_pos.ne' (by simpa using hPQ_coprime)
    have hdiv : (P : ℚ) / (Q : ℚ) = r := by simpa [r] using Rat.num_div_den r
    rw [hprod, hdiv, ratHeight_def]
    rfl
  exact ⟨a, b, c, ⟨ha_pos, hb_pos, lt_trans hb_pos hbc_lt, habc_sum,
    Nat.coprime_add_self_left.mp (habc_sum ▸ hbc_coprime.symm)⟩,
    hbound1, by rw [l1Norm_oddPrimeCoordEquiv_eq_two_mul_log_ratHeight, hheight]⟩

/-- Explicit-constant form of Lemma 3.1 with `C_l = 1 + 2 * δ * |C_h|`. -/
theorem exists_abcTriple_of_kernelSublattice_explicit
    {δ C_h : ℝ} (hδ_pos : 0 < δ)
    (hC_h : ∀ᶠ n : ℕ in Filter.atTop,
      ZLattice.l1HermiteConst n ≤ (n : ℝ) / δ + C_h * Real.log n)
    (m : ℕ → ℕ) (hm_pos : ∀ᶠ n in Filter.atTop, 1 ≤ m n)
    (hm_bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop,
      (m n : ℝ) ≤ (1 + ε) * (n : ℝ) * Real.logb 2 n) :
    ∀ᶠ n in Filter.atTop, ∃ a b c : ℕ,
      IsAbcTriple a b c ∧
      ((2 : ℝ) ^ (m n - 1) / ∏ i : Fin n, (oddPrime i : ℝ)) *
        ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ≤ (c : ℝ) ∧
      2 * Real.log (c : ℝ) ≤ (((n : ℝ) + (1 + 2 * δ * |C_h|) * Real.log n) / δ) *
        ((2 : ℝ) ^ (m n - 1) * (n : ℝ) ^ 3 * ∏ i : Fin n, Real.log (oddPrime i)) ^
          (1 / ((n : ℝ) + 1)) := by
  let C_l : ℝ := 1 + 2 * δ * |C_h|
  have hCl_nn : 0 ≤ C_l := by positivity
  filter_upwards [hm_pos, (Filter.tendsto_add_atTop_nat 1).eventually hC_h,
    root_covolume_eventually_le hm_pos (hm_bound (1 / 4) (by norm_num)),
    hermite_rhs_eventually_lt_cube hδ_pos hCl_nn (by norm_num : (0 : ℝ) < 16),
    eventually_ge_atTop 3] with n hm1 hC_h_n1 hV_bound hcube hn3
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := (Real.le_log_iff_exp_le hn_pos).mpr
    ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3).trans hn_ge3)
  have hlog_n1_le : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
    have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log zero_lt_two (by linarith)
    calc Real.log ((n : ℝ) + 1) ≤ Real.log (2 * (n : ℝ)) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + Real.log (n : ℝ) := Real.log_mul two_ne_zero hn_pos.ne'
      _ ≤ 2 * Real.log (n : ℝ) := by linarith
  have hlin_le : (n : ℝ) + 1 + δ * C_h * Real.log ((n : ℝ) + 1) ≤
      (n : ℝ) + C_l * Real.log (n : ℝ) := by
    have habs := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self C_h) hδ_pos.le)
      (Real.log_nonneg (by linarith))).trans (mul_le_mul_of_nonneg_left hlog_n1_le (by positivity))
    dsimp only [C_l]
    linarith
  have : DiscreteTopology (fullKernelSublattice n (m n)) :=
    discreteTopology_fullKernelSublattice hn1
  have : IsZLattice ℝ (fullKernelSublattice n (m n)) :=
    isZLattice_fullKernelSublattice hn1
  obtain ⟨x, hxL, hx0, hx_norm⟩ :=
    ZLattice.exists_ne_zero_mem_l1Norm_le_hermite (by omega : 1 ≤ n + 1)
      (fullKernelSublattice n (m n))
  set V := ZLattice.covolume (fullKernelSublattice n (m n)) volume
  have hV_eq : V = (2 : ℝ) ^ (m n - 1) * (n : ℝ) ^ 3 * ∏ i : Fin n, Real.log (oddPrime i) :=
    covolume_fullKernelSublattice (by omega : 2 ≤ n) hm1
  have hV_rpow_pos : 0 < V ^ (1 / ((n : ℝ) + 1)) :=
    Real.rpow_pos_of_pos (ZLattice.covolume_pos (fullKernelSublattice n (m n)) volume) _
  have hherm_n1 : ZLattice.l1HermiteConst (n + 1) ≤ (((n : ℝ) + C_l * Real.log (n : ℝ)) / δ) := by
    have h1 := hC_h_n1
    rw [Nat.cast_add, Nat.cast_one] at h1
    calc ZLattice.l1HermiteConst (n + 1) ≤ ((n : ℝ) + 1) / δ + C_h * Real.log ((n : ℝ) + 1) := h1
      _ = ((n : ℝ) + 1 + δ * C_h * Real.log ((n : ℝ) + 1)) / δ := by field_simp [hδ_pos.ne']
      _ ≤ ((n : ℝ) + C_l * Real.log (n : ℝ)) / δ := div_le_div_of_nonneg_right hlin_le hδ_pos.le
  have hx_le_rhs : ZLattice.l1Norm x ≤
      (((n : ℝ) + C_l * Real.log (n : ℝ)) / δ) * V ^ (1 / ((n : ℝ) + 1)) := by
    rw [show (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 by push_cast; ring] at hx_norm
    exact hx_norm.trans (mul_le_mul_of_nonneg_right hherm_n1 hV_rpow_pos.le)
  have hx_lt_cube : ZLattice.l1Norm x < (n : ℝ) ^ 3 :=
    hx_le_rhs.trans_lt ((mul_le_mul_of_nonneg_left hV_bound (by positivity)).trans_lt hcube)
  obtain ⟨e₀, e_last, hx_decomp, hker⟩ := fullKernelSublattice_mem_decomp hxL
  have he_last_zero : e_last = 0 := by
    by_contra hne
    let e : Fin (n + 1) → ℤ := Fin.lastCases e_last e₀
    have hx_e : x = (∑ i : Fin n, (e i.castSucc : ℝ) • oddPrimeBasisVec n i) +
        (e (Fin.last n) : ℝ) • extraBasisVec n := by simpa [e] using hx_decomp
    have hlow := n_cube_mul_abs_last_le_l1Norm n e
    rw [← hx_e, show e (Fin.last n) = e_last from Fin.lastCases_last] at hlow
    have habs1 : (1 : ℝ) ≤ |(e_last : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have hge_cube : (n : ℝ) ^ 3 ≤ ZLattice.l1Norm x :=
      ((mul_one ((n : ℝ) ^ 3)).symm.trans_le
        (mul_le_mul_of_nonneg_left habs1 (by positivity))).trans hlow
    linarith
  have hx_eq_odd : x = (oddPrimeCoordEquiv n e₀ : Fin (n + 1) → ℝ) := by
    rw [hx_decomp, he_last_zero, Int.cast_zero, zero_smul, add_zero, coe_oddPrimeCoordEquiv_apply]
    simp only [Int.cast_smul_eq_zsmul]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ hx0 (by rw [hx_eq_odd, h0, map_zero, ZeroMemClass.coe_zero])
  obtain ⟨a, b, c, habc, hbound1, hbound2⟩ := abcTriple_of_kernel_coords hm1 he₀_ne hker
  refine ⟨a, b, c, habc, hbound1, ?_⟩
  rw [hbound2, ← hx_eq_odd, ← hV_eq]
  exact hx_le_rhs

/-- **Lemma 3.1**: given `δ > 0` with `l1HermiteConst n ≤ n / δ + C * log n`
eventually and `m(n) ≥ 1` with `m(n) ≲ n log₂ n`, for all sufficiently large `n` there exists an
$abc$ triple `(a, b, c)` satisfying both the radical inequality and the height upper bound. -/
theorem exists_abcTriple_of_kernelSublattice
    (δ : ℝ) (hδ_pos : 0 < δ)
    (hδ_bound : ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      ZLattice.l1HermiteConst n ≤ (n : ℝ) / δ + C * Real.log n)
    (m : ℕ → ℕ)
    (hm_pos : ∀ᶠ n in Filter.atTop, 1 ≤ m n)
    (hm_bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop,
      (m n : ℝ) ≤ (1 + ε) * (n : ℝ) * Real.logb 2 n) :
    ∃ C_l : ℝ, ∀ᶠ n in Filter.atTop, ∃ a b c : ℕ,
      IsAbcTriple a b c ∧
      ((2 : ℝ) ^ (m n - 1) / ∏ i : Fin n, (oddPrime i : ℝ)) *
        ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ≤ (c : ℝ) ∧
      2 * Real.log (c : ℝ) ≤ (((n : ℝ) + C_l * Real.log n) / δ) *
        ((2 : ℝ) ^ (m n - 1) * (n : ℝ) ^ 3 * ∏ i : Fin n, Real.log (oddPrime i)) ^
          (1 / ((n : ℝ) + 1)) := by
  obtain ⟨C_h, hC_h⟩ := hδ_bound
  exact ⟨1 + 2 * δ * |C_h|,
    exists_abcTriple_of_kernelSublattice_explicit hδ_pos hC_h m hm_pos hm_bound⟩

end Papers.arxiv_2301_11056
