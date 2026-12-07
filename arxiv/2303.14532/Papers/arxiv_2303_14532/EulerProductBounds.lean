module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh J. Bagul, "Stringent bounds for the
   non-zero Bernoulli numbers", arXiv:2303.14532 (v7), https://arxiv.org/abs/2303.14532.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.EvenBounds
public import Mathlib.Data.Nat.Nth

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Prime-Enumeration and Euler-Product Lower Bounds for Even Bernoulli Numbers

This module formalizes the prime-enumeration API and Euler-product lower bounds for even-indexed
Bernoulli numbers $|B_{2k}|$ ($k \ge 1$) from Sections 1–2 of Yogesh J. Bagul,
"Stringent bounds for the non-zero Bernoulli numbers" (`arXiv:2303.14532v7`):
* Prime enumeration `nthPrime n = Nat.nth Nat.Prime n` ($p_0 = 2, p_1 = 3, p_2 = 5, \dots$),
  strict monotonicity, $2n + 1 \le p_n$, and Bertrand's upper bound $p_{n+1} \le 2 p_n$.
* Strict finite Euler-product upper bounds below $\zeta(s)$ ($s > 1$) and $(1 - 2^{-2k})\zeta(2k)$
  ($k \ge 1$).
* Proposition 1.1(i)–(ii) (`prop1_1_i`, `prop1_1_ii`), the strict dominance of (1.12) over (1.11)
  (`prop1_1_ii_gt_i`), and specializations (1.4), (1.7), (1.13), and (1.14).
* Proposition 2.1 (`prop2_1`), specializations (2.2)–(2.3), strict monotonicity in $m$
  (`prop2_1_lhs_strictMono`), and Remark 1 (`remark1_eqn2_4`).
* Proposition 2.2 (`prop2_2`): strict dominance of the odd-prime finite Euler product over the
  corresponding odd-harmonic partial sum.
* Corollary 1 (`cor1`, (2.5)) and Remark 2 (`remark2_eqn2_6`, (2.6)) replacing the last prime
  factor by a real parameter $a \ge p_m$.
-/

public section

namespace Papers.arxiv_2303_14532

open scoped Nat

section NthPrime

/-- The $n$-th prime number ($0$-indexed: $p_0 = 2, p_1 = 3, p_2 = 5, \dots$). -/
@[expose] noncomputable def nthPrime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime n

/-- Definitional equation for `nthPrime`. -/
theorem nthPrime_def (n : ℕ) : nthPrime n = Nat.nth Nat.Prime n :=
  rfl

/-- Every value of `nthPrime` is prime. -/
theorem nthPrime_prime (n : ℕ) : (nthPrime n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n

/-- `nthPrime` is strictly increasing. -/
theorem nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

@[simp]
theorem nthPrime_zero : nthPrime 0 = 2 := by
  have hc : Nat.count Nat.Prime 2 = 0 := by decide
  rw [nthPrime_def, ← hc, Nat.nth_count Nat.prime_two]

@[simp]
theorem nthPrime_one : nthPrime 1 = 3 := by
  have hc : Nat.count Nat.Prime 3 = 1 := by decide
  rw [nthPrime_def, ← hc, Nat.nth_count Nat.prime_three]

@[simp]
theorem nthPrime_two : nthPrime 2 = 5 := by
  have hc : Nat.count Nat.Prime 5 = 2 := by decide
  rw [nthPrime_def, ← hc, Nat.nth_count (by decide : Nat.Prime 5)]

/-- Every prime $p_n$ satisfies $2 \le p_n$. -/
theorem two_le_nthPrime (n : ℕ) : 2 ≤ nthPrime n :=
  (nthPrime_prime n).two_le

/-- Every odd-indexed prime $p_n$ ($n \ge 1$) satisfies $3 \le p_n$. -/
theorem three_le_nthPrime_of_one_le {n : ℕ} (hn : 1 ≤ n) : 3 ≤ nthPrime n := by
  have hle : nthPrime 1 ≤ nthPrime n := nthPrime_strictMono.monotone hn
  rw [nthPrime_one] at hle
  exact hle

/-- Lower linear bound $2n + 1 \le p_n$ for all $n \in \mathbb{N}$. -/
theorem two_mul_add_one_le_nthPrime (n : ℕ) : 2 * n + 1 ≤ nthPrime n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hlt : nthPrime m < nthPrime (m + 1) := nthPrime_strictMono (Nat.lt_succ_self m)
    have hp : (nthPrime (m + 1)).Prime := nthPrime_prime (m + 1)
    have hge3 : 3 ≤ nthPrime (m + 1) := three_le_nthPrime_of_one_le (by omega)
    have hne2 : nthPrime (m + 1) ≠ 2 := by omega
    have hodd : Odd (nthPrime (m + 1)) := hp.odd_of_ne_two hne2
    rcases hodd with ⟨r, hr⟩
    omega

/-- Bertrand's postulate bound $p_{n+1} \le 2 p_n$ for all $n \in \mathbb{N}$. -/
theorem nthPrime_succ_le_two_mul (n : ℕ) : nthPrime (n + 1) ≤ 2 * nthPrime n := by
  have hne0 : nthPrime n ≠ 0 := (nthPrime_prime n).ne_zero
  rcases Nat.exists_prime_lt_and_le_two_mul (nthPrime n) hne0 with ⟨q, hq, hgt, hle⟩
  have hle_q : nthPrime (n + 1) ≤ q :=
    (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hq).mpr hgt
  exact hle_q.trans hle

end NthPrime

section EulerProductBounds

private noncomputable def rpowNegHom (s : ℝ) (hs : 0 < s) : ℕ →*₀ ℝ where
  toFun n := (n : ℝ) ^ (-s)
  map_zero' := by simp [Real.zero_rpow (by linarith : -s ≠ 0)]
  map_one' := by simp
  map_mul' m n := by
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]

private lemma summable_rpowNegHom {s : ℝ} (hs : 1 < s) :
    Summable fun n : ℕ ↦ ‖rpowNegHom s (by linarith) n‖ := by
  have hs0 : 0 < s := by linarith
  have hsum : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ s :=
    Real.summable_one_div_nat_rpow.mpr hs
  refine hsum.congr fun n ↦ ?_
  have hnn : 0 ≤ (n : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg n) (-s)
  rw [rpowNegHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, Real.norm_of_nonneg hnn,
    Real.rpow_neg (Nat.cast_nonneg n), one_div]

private lemma tsum_rpowNegHom_eq {s : ℝ} (hs : 1 < s) :
    (∑' n : ℕ, rpowNegHom s (by linarith) n) = ∑' n : ℕ, 1 / (n : ℝ) ^ s := by
  refine tsum_congr fun n ↦ ?_
  rw [rpowNegHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    Real.rpow_neg (Nat.cast_nonneg n), one_div]

private lemma finset_eulerProduct_lt_zetaReal {s : ℝ} (hs : 1 < s) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹) < ∑' n : ℕ, 1 / (n : ℝ) ^ s := by
  have hs0 : 0 < s := by linarith
  let f : ℕ →*₀ ℝ := rpowNegHom s hs0
  have hnorm : Summable fun n : ℕ ↦ ‖f n‖ := summable_rpowNegHom hs
  have hsum : Summable (f : ℕ → ℝ) := hnorm.of_norm
  have hfilt : P.filter Nat.Prime = P := Finset.filter_true_of_mem hP
  have hprod : (∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹) =
      ∑' u : Nat.factoredNumbers P, f u.1 := by
    have h1 := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers
      (f := (f : ℕ →* ℝ)) hsum P
    rw [hfilt] at h1
    exact h1
  have hinf : (Set.ofPred Nat.Prime \ (P : Set ℕ)).Infinite :=
    Nat.infinite_setOfPred_prime.sdiff P.finite_toSet
  rcases hinf.nonempty with ⟨q, hq_prime, hq_not_mem⟩
  have hq_not_fact : q ∉ Nat.factoredNumbers P := by
    intro hmem
    exact hq_not_mem ((Nat.mem_factoredNumbers'.mp hmem) q hq_prime dvd_rfl)
  have hq_pos : 0 < f q :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hq_prime.pos) (-s)
  have hsub_ind : (∑' u : Nat.factoredNumbers P, f u.1) =
      ∑' n : ℕ, (Nat.factoredNumbers P).indicator f n :=
    tsum_subtype (Nat.factoredNumbers P) f
  have hq_ind : f q = ∑' n : ℕ, ({q} : Set ℕ).indicator f n := by
    rw [tsum_eq_single q (fun n hn ↦ Set.indicator_of_notMem hn f),
      Set.indicator_of_mem (Set.mem_singleton q) f]
  have hsum_ind1 : Summable ((Nat.factoredNumbers P).indicator f) :=
    hsum.indicator (Nat.factoredNumbers P)
  have hsum_ind2 : Summable (({q} : Set ℕ).indicator f) :=
    hsum.indicator {q}
  have hrest : (∑' u : Nat.factoredNumbers P, f u.1) + f q ≤ ∑' n : ℕ, f n := by
    rw [hsub_ind, hq_ind, ← (hsum_ind1.hasSum.add hsum_ind2.hasSum).tsum_eq]
    refine (hsum_ind1.add hsum_ind2).tsum_le_tsum (fun n ↦ ?_) hsum
    by_cases hn : n ∈ Nat.factoredNumbers P
    · have hnq : n ∉ ({q} : Set ℕ) := by
        simp only [Set.mem_singleton_iff]
        rintro rfl
        exact hq_not_fact hn
      simp [Set.indicator_of_mem hn, Set.indicator_of_notMem hnq]
    · have hf_nn : 0 ≤ f n := Real.rpow_nonneg (Nat.cast_nonneg n) (-s)
      by_cases hnq : n ∈ ({q} : Set ℕ)
      · simp [Set.indicator_of_notMem hn, Set.indicator_of_mem hnq]
      · simp [Set.indicator_of_notMem hn, Set.indicator_of_notMem hnq, hf_nn]
  rw [hprod, ← tsum_rpowNegHom_eq hs]
  linarith

private lemma one_sub_natCast_pow_neg_inv {x : ℝ} (hx0 : x ≠ 0) (k : ℕ) (hxk : x ^ k ≠ 1) :
    (1 - x ^ (-(k : ℝ)))⁻¹ = x ^ k / (x ^ k - 1) := by
  have hxpow : x ^ k ≠ 0 := pow_ne_zero k hx0
  have hsub : x ^ k - 1 ≠ 0 := sub_ne_zero.mpr hxk
  have hr : x ^ (-(k : ℝ)) = (x ^ k)⁻¹ := by
    rw [show -(k : ℝ) = Int.cast (-(k : ℤ)) by push_cast; ring, Real.rpow_intCast,
      zpow_neg, zpow_natCast]
  rw [hr]
  field_simp [hxpow, hsub]

/-- Every finite initial Euler product over $p_0, \dots, p_m$ is strictly less than
$\zeta(s) = \sum_{n=1}^\infty n^{-s}$ for any real $s > 1$. -/
theorem partial_eulerProduct_lt_zetaReal {s : ℝ} (hs : 1 < s) (m : ℕ) :
    (∏ n ∈ Finset.range (m + 1), (1 - (nthPrime n : ℝ) ^ (-s))⁻¹) <
      ∑' n : ℕ, 1 / (n : ℝ) ^ s := by
  let P : Finset ℕ := (Finset.range (m + 1)).image nthPrime
  have hP : ∀ p ∈ P, p.Prime := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨n, _, rfl⟩
    exact nthPrime_prime n
  have hprod : (∏ n ∈ Finset.range (m + 1), (1 - (nthPrime n : ℝ) ^ (-s))⁻¹) =
      ∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹ := by
    symm
    exact Finset.prod_image fun a _ b _ hab ↦ nthPrime_strictMono.injective hab
  rw [hprod]
  exact finset_eulerProduct_lt_zetaReal hs P hP

/-- Every finite odd-prime Euler product $\prod_{n=1}^m \frac{p_n^{2k}}{p_n^{2k} - 1}$ is strictly
less than the sieved even zeta value $(1 - 2^{-2k})\zeta(2k)$ for $k \ge 1$. -/
theorem odd_partial_eulerProduct_lt_sieved {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (∏ n ∈ Finset.Icc 1 m,
        (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) <
      Bernoulli.sievedEvenZeta 2 k := by
  have hs : (1 : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * k)
  have hfull := partial_eulerProduct_lt_zetaReal hs m
  have hsplit : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot0 : (0 : ℕ) ∉ Finset.Icc 1 m := by simp
  have hfac0 : (1 - (nthPrime 0 : ℝ) ^ (-((2 * k : ℕ) : ℝ)))⁻¹ =
      (2 : ℝ) ^ (2 * k) / ((2 : ℝ) ^ (2 * k) - 1) := by
    rw [nthPrime_zero, Nat.cast_ofNat]
    have h2ne : (2 : ℝ) ^ (2 * k) ≠ 1 := by
      have hgt : (1 : ℝ) < (2 : ℝ) ^ (2 * k) :=
        one_lt_pow₀ (by norm_num) (by omega)
      linarith
    exact one_sub_natCast_pow_neg_inv two_ne_zero (2 * k) h2ne
  have hfac_odd : ∀ n ∈ Finset.Icc 1 m,
      (1 - (nthPrime n : ℝ) ^ (-((2 * k : ℕ) : ℝ)))⁻¹ =
        (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1) := by
    intro n _
    have hp_pos : (0 : ℝ) < (nthPrime n : ℝ) :=
      Nat.cast_pos.mpr (nthPrime_prime n).pos
    have hp_gt1 : (1 : ℝ) < (nthPrime n : ℝ) := by
      exact_mod_cast (nthPrime_prime n).one_lt
    have hp_pow_ne : (nthPrime n : ℝ) ^ (2 * k) ≠ 1 := by
      have hgt : (1 : ℝ) < (nthPrime n : ℝ) ^ (2 * k) := one_lt_pow₀ hp_gt1 (by omega)
      linarith
    exact one_sub_natCast_pow_neg_inv hp_pos.ne' (2 * k) hp_pow_ne
  have hprod_eq : (∏ n ∈ Finset.range (m + 1),
      (1 - (nthPrime n : ℝ) ^ (-((2 * k : ℕ) : ℝ)))⁻¹) =
      ((2 : ℝ) ^ (2 * k) / ((2 : ℝ) ^ (2 * k) - 1)) *
        (∏ n ∈ Finset.Icc 1 m,
          (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) := by
    rw [hsplit, Finset.prod_insert hnot0, hfac0,
      Finset.prod_congr rfl hfac_odd]
  have htsum_eq : (∑' n : ℕ, 1 / (n : ℝ) ^ ((2 * k : ℕ) : ℝ)) =
      ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k) := by
    refine tsum_congr fun n ↦ ?_
    rw [Real.rpow_natCast]
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
  have h2fac_pos : 0 < (2 : ℝ) ^ (2 * k) / ((2 : ℝ) ^ (2 * k) - 1) := by
    have : 0 < (2 : ℝ) ^ (2 * k) - 1 := by linarith
    positivity
  have hsieved_mul :
      ((2 : ℝ) ^ (2 * k) / ((2 : ℝ) ^ (2 * k) - 1)) * Bernoulli.sievedEvenZeta 2 k =
        ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k) := by
    rw [Bernoulli.sievedEvenZeta_def, Nat.cast_ofNat]
    have h2pow_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
    have h2sub_ne : (2 : ℝ) ^ (2 * k) - 1 ≠ 0 := by linarith
    rw [show -(2 * (k : ℤ)) = -((2 * k : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    have hcancel : ((2 : ℝ) ^ (2 * k) / ((2 : ℝ) ^ (2 * k) - 1)) *
        (1 - ((2 : ℝ) ^ (2 * k))⁻¹) = 1 := by
      field_simp [h2pow_ne, h2sub_ne]
    calc ((2 : ℝ) ^ (2 * k) / ((2 : ℝ) ^ (2 * k) - 1)) *
          ((1 - ((2 : ℝ) ^ (2 * k))⁻¹) * ∑' d : ℕ, 1 / (d : ℝ) ^ (2 * k))
      _ = (((2 : ℝ) ^ (2 * k) / ((2 : ℝ) ^ (2 * k) - 1)) *
            (1 - ((2 : ℝ) ^ (2 * k))⁻¹)) * ∑' d : ℕ, 1 / (d : ℝ) ^ (2 * k) := by ring
      _ = ∑' d : ℕ, 1 / (d : ℝ) ^ (2 * k) := by rw [hcancel, one_mul]
  rw [hprod_eq, htsum_eq, ← hsieved_mul] at hfull
  exact lt_of_mul_lt_mul_left hfull h2fac_pos.le

end EulerProductBounds

section Proposition1_1

/-- **Proposition 1.1(i)** (Bagul, `arXiv:2303.14532v7`, eq. (1.11)): for $m, k \ge 1$,
$\frac{2(2k)!}{(2\pi)^{2k}} \sum_{n=1}^m \frac{1}{n^{2k}} < |B_{2k}|$. -/
theorem prop1_1_i {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    2 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k) *
        (∑ n ∈ Finset.Icc 1 m, 1 / (n : ℝ) ^ (2 * k)) <
      |(_root_.bernoulli (2 * k) : ℝ)| := by
  have hsum : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * k)) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have hsub : (∑ n ∈ Finset.Icc 1 m, 1 / (n : ℝ) ^ (2 * k)) <
      ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k) := by
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    have hle := hsum.sum_le_tsum (insert (m + 1) (Finset.Icc 1 m)) fun _ _ ↦ by positivity
    rw [Finset.sum_insert hnot] at hle
    have hpos : 0 < 1 / ((m + 1 : ℕ) : ℝ) ^ (2 * k) := by positivity
    linarith
  rw [Bernoulli.abs_bernoulli_two_mul_eq_zeta hk]
  exact mul_lt_mul_of_pos_left hsub (by positivity)

private lemma odd_partial_sum_lt_sieved (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ n ∈ Finset.range (m + 1), 1 / ((2 * n + 1 : ℕ) : ℝ) ^ (2 * k)) <
      Bernoulli.sievedEvenZeta 2 k := by
  let g : ℕ → ℝ := fun d ↦ if 2 ∣ d then (0 : ℝ) else 1 / (d : ℝ) ^ (2 * k)
  have hg : HasSum g (Bernoulli.sievedEvenZeta 2 k) :=
    Bernoulli.hasSum_sievedEvenZeta (by omega) hk
  let S : Finset ℕ := (Finset.range (m + 1)).image (fun n ↦ 2 * n + 1)
  have hS_sum : (∑ d ∈ S, g d) =
      ∑ n ∈ Finset.range (m + 1), 1 / ((2 * n + 1 : ℕ) : ℝ) ^ (2 * k) := by
    rw [Finset.sum_image (fun a _ b _ (hab : 2 * a + 1 = 2 * b + 1) ↦ by omega)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hndvd : ¬ 2 ∣ (2 * n + 1) := by omega
    simp [g, hndvd]
  have hnot_mem : 2 * (m + 1) + 1 ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_range]
    rintro ⟨n, hn, heq⟩
    omega
  have hle := hg.summable.sum_le_tsum (insert (2 * (m + 1) + 1) S) fun d _ ↦ by
    by_cases hd : 2 ∣ d <;> simp [g, hd]
  rw [Finset.sum_insert hnot_mem, hS_sum, hg.tsum_eq] at hle
  have hpos : 0 < g (2 * (m + 1) + 1) := by
    have hndvd : ¬ 2 ∣ (2 * (m + 1) + 1) := by omega
    simp only [g, hndvd, ↓reduceIte]
    positivity
  linarith

private lemma abs_bernoulli_eq_prefactor_mul_sieved {k : ℕ} (hk : 1 ≤ k) :
    |(_root_.bernoulli (2 * k) : ℝ)| =
      2 * ((2 * k)! : ℝ) / Real.pi ^ (2 * k) * (1 / ((2 : ℝ) ^ (2 * k) - 1)) *
        Bernoulli.sievedEvenZeta 2 k := by
  have hbr := Bernoulli.pow_sub_one_mul_abs_bernoulli_div_factorial (N := 2) (r := k)
    (by omega) hk
  simp only [Nat.cast_ofNat] at hbr
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
  have h2sub_ne : (2 : ℝ) ^ (2 * k) - 1 ≠ 0 := by linarith
  have hpi_ne : Real.pi ^ (2 * k) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hfac_ne : ((2 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [mul_pow] at hbr
  calc |(_root_.bernoulli (2 * k) : ℝ)|
    _ = ((2 * k)! : ℝ) / ((2 : ℝ) ^ (2 * k) - 1) *
          (((2 : ℝ) ^ (2 * k) - 1) * (|(_root_.bernoulli (2 * k) : ℝ)| / ((2 * k)! : ℝ))) := by
        field_simp [h2sub_ne, hfac_ne]
    _ = ((2 * k)! : ℝ) / ((2 : ℝ) ^ (2 * k) - 1) *
          (2 * (2 : ℝ) ^ (2 * k) / ((2 : ℝ) ^ (2 * k) * Real.pi ^ (2 * k)) *
            Bernoulli.sievedEvenZeta 2 k) := by rw [hbr]
    _ = 2 * ((2 * k)! : ℝ) / Real.pi ^ (2 * k) * (1 / ((2 : ℝ) ^ (2 * k) - 1)) *
          Bernoulli.sievedEvenZeta 2 k := by
        field_simp [h2sub_ne, hpi_ne]

/-- **Proposition 1.1(ii)** (Bagul, `arXiv:2303.14532v7`, eq. (1.12)): for $m \ge 0$ and $k \ge 1$,
$\frac{2(2k)!}{\pi^{2k}(2^{2k} - 1)} \sum_{n=0}^m \frac{1}{(2n + 1)^{2k}} < |B_{2k}|$. -/
theorem prop1_1_ii (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    2 * ((2 * k)! : ℝ) / Real.pi ^ (2 * k) * (1 / ((2 : ℝ) ^ (2 * k) - 1)) *
        (∑ n ∈ Finset.range (m + 1), 1 / ((2 * n + 1 : ℕ) : ℝ) ^ (2 * k)) <
      |(_root_.bernoulli (2 * k) : ℝ)| := by
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
  have h2sub_pos : 0 < (2 : ℝ) ^ (2 * k) - 1 := by linarith
  rw [abs_bernoulli_eq_prefactor_mul_sieved hk]
  exact mul_lt_mul_of_pos_left (odd_partial_sum_lt_sieved m hk) (by positivity)

/-- For every $m \ge 1$ and $k \ge 1$, the lower bound in Proposition 1.1(ii) (eq. (1.12)) is
strictly sharper than the lower bound in Proposition 1.1(i) (eq. (1.11)). -/
theorem prop1_1_ii_gt_i {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    2 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k) *
        (∑ n ∈ Finset.Icc 1 m, 1 / (n : ℝ) ^ (2 * k)) <
      2 * ((2 * k)! : ℝ) / Real.pi ^ (2 * k) * (1 / ((2 : ℝ) ^ (2 * k) - 1)) *
        (∑ n ∈ Finset.range (m + 1), 1 / ((2 * n + 1 : ℕ) : ℝ) ^ (2 * k)) := by
  let f : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ (2 * k)
  let S : ℝ := ∑ n ∈ Finset.Icc 1 m, f n
  let O : ℝ := ∑ n ∈ Finset.range (m + 1), f (2 * n + 1)
  have hsplit : S =
      (∑ n ∈ Finset.Icc 1 m with Even n, f n) +
        (∑ n ∈ Finset.Icc 1 m with ¬Even n, f n) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 m) Even f).symm
  have heven_le : (∑ n ∈ Finset.Icc 1 m with Even n, f n) ≤
      (1 / (2 : ℝ) ^ (2 * k)) * S := by
    rw [Finset.mul_sum]
    have hmap : (∑ n ∈ Finset.Icc 1 m with Even n, f n) =
        ∑ j ∈ Finset.Icc 1 (m / 2), (1 / (2 : ℝ) ^ (2 * k)) * f j := by
      refine Finset.sum_nbij (fun n ↦ n / 2) ?_ ?_ ?_ ?_
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hIcc, hev⟩
        rcases Finset.mem_Icc.mp hIcc with ⟨hn1, hnm⟩
        rcases hev with ⟨j, rfl⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb hab
        rcases Finset.mem_filter.mp ha with ⟨_, ⟨j₁, rfl⟩⟩
        rcases Finset.mem_filter.mp hb with ⟨_, ⟨j₂, rfl⟩⟩
        dsimp only at hab
        omega
      · intro j hj
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
        refine ⟨2 * j, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j, by omega⟩⟩, ?_⟩
        dsimp only
        omega
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨_, ⟨j, rfl⟩⟩
        have hdiv : (j + j) / 2 = j := by omega
        have h2j : ((j + j : ℕ) : ℝ) = 2 * (j : ℝ) := by push_cast; ring
        simp only [f, hdiv, h2j, mul_pow, one_div, mul_inv, mul_comm]
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
      fun _ _ _ ↦ by dsimp only [f]; positivity
  have hodd_lt : (∑ n ∈ Finset.Icc 1 m with ¬Even n, f n) < O := by
    let T : Finset ℕ := (Finset.Icc 1 m).filter (fun n ↦ ¬Even n)
    have hsub : T ⊆ (Finset.range (m + 1)).image (fun j ↦ 2 * j + 1) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hIcc, hodd⟩
      rcases Finset.mem_Icc.mp hIcc with ⟨_, hnm⟩
      rw [Nat.not_even_iff_odd] at hodd
      rcases hodd with ⟨j, rfl⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
    have hnot : 2 * m + 1 ∉ T := by
      simp only [T, Finset.mem_filter, Finset.mem_Icc]
      omega
    have hmemO : 2 * m + 1 ∈ (Finset.range (m + 1)).image (fun j ↦ 2 * j + 1) :=
      Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), rfl⟩
    have hO_eq : O =
        ∑ d ∈ (Finset.range (m + 1)).image (fun j ↦ 2 * j + 1), f d := by
      rw [Finset.sum_image (fun a _ b _ (hab : 2 * a + 1 = 2 * b + 1) ↦ by omega)]
    rw [hO_eq]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.insert_subset hmemO hsub) fun x _ _ ↦ (by positivity : 0 ≤ f x)
    rw [Finset.sum_insert hnot] at hle
    have hpos : 0 < f (2 * m + 1) := by dsimp only [f]; positivity
    linarith
  have hSO : (1 - 1 / (2 : ℝ) ^ (2 * k)) * S < O := by linarith
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
  have h2pow_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2sub_pos : 0 < (2 : ℝ) ^ (2 * k) - 1 := by linarith
  have hSO' : (1 / (2 : ℝ) ^ (2 * k)) * S < (1 / ((2 : ℝ) ^ (2 * k) - 1)) * O := by
    have h1 : (1 - 1 / (2 : ℝ) ^ (2 * k)) * S =
        ((2 : ℝ) ^ (2 * k) - 1) * ((1 / (2 : ℝ) ^ (2 * k)) * S) := by
      field_simp [h2pow_ne]
    rw [h1] at hSO
    have hmul := (lt_div_iff₀' h2sub_pos).mpr hSO
    simpa only [one_div, inv_mul_eq_div] using hmul
  have hpref_pos : 0 < 2 * ((2 * k)! : ℝ) / Real.pi ^ (2 * k) := by positivity
  have hrew : 2 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k) * S =
      (2 * ((2 * k)! : ℝ) / Real.pi ^ (2 * k)) * ((1 / (2 : ℝ) ^ (2 * k)) * S) := by
    rw [mul_pow]
    field_simp [h2pow_ne, pow_ne_zero _ Real.pi_ne_zero]
  change 2 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k) * S <
    2 * ((2 * k)! : ℝ) / Real.pi ^ (2 * k) * (1 / ((2 : ℝ) ^ (2 * k) - 1)) * O
  rw [hrew, mul_assoc (2 * ((2 * k)! : ℝ) / Real.pi ^ (2 * k))]
  exact mul_lt_mul_of_pos_left hSO' hpref_pos

/-- Specialization of Proposition 1.1(i) at $m = 2$ (eq. (1.4)):
$\frac{2(2k)!}{(2\pi)^{2k}}\left(1 + \frac{1}{2^{2k}}\right) < |B_{2k}|$ for $k \ge 1$. -/
theorem eqn1_4 {k : ℕ} (hk : 1 ≤ k) :
    2 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k) * (1 + 1 / (2 : ℝ) ^ (2 * k)) <
      |(_root_.bernoulli (2 * k) : ℝ)| := by
  have h := prop1_1_i (m := 2) (by omega) hk
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h
  simpa using h

/-- Specialization of Proposition 1.1(ii) at $m = 0$ (eq. (1.7)):
$\frac{2(2k)!}{\pi^{2k}(2^{2k} - 1)} < |B_{2k}|$ for $k \ge 1$. -/
theorem eqn1_7 {k : ℕ} (hk : 1 ≤ k) :
    2 * ((2 * k)! : ℝ) / Real.pi ^ (2 * k) * (1 / ((2 : ℝ) ^ (2 * k) - 1)) <
      |(_root_.bernoulli (2 * k) : ℝ)| := by
  have h := prop1_1_ii 0 hk
  simpa using h

/-- Specialization of Proposition 1.1(i) at $m = 3$ (eq. (1.13)):
$\frac{2(2k)!}{(2\pi)^{2k}}\left(1 + \frac{1}{2^{2k}} + \frac{1}{3^{2k}}\right) < |B_{2k}|$
for $k \ge 1$. -/
theorem eqn1_13 {k : ℕ} (hk : 1 ≤ k) :
    2 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k) *
        (1 + 1 / (2 : ℝ) ^ (2 * k) + 1 / (3 : ℝ) ^ (2 * k)) <
      |(_root_.bernoulli (2 * k) : ℝ)| := by
  have h := prop1_1_i (m := 3) (by omega) hk
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)] at h
  simpa [add_assoc] using h

/-- Specialization of Proposition 1.1(ii) at $m = 1$ (eq. (1.14)):
$\frac{2(2k)!}{\pi^{2k}(2^{2k} - 1)}\left(1 + \frac{1}{3^{2k}}\right) < |B_{2k}|$ for $k \ge 1$. -/
theorem eqn1_14 {k : ℕ} (hk : 1 ≤ k) :
    2 * ((2 * k)! : ℝ) / Real.pi ^ (2 * k) * (1 / ((2 : ℝ) ^ (2 * k) - 1)) *
        (1 + 1 / (3 : ℝ) ^ (2 * k)) <
      |(_root_.bernoulli (2 * k) : ℝ)| := by
  have h := prop1_1_ii 1 hk
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa using h

end Proposition1_1

section Section2Bounds

/-- **Proposition 2.1** (Bagul, `arXiv:2303.14532v7`, eq. (2.1)): for $m, k \ge 1$,
$\frac{2(2k)!}{\pi^{2k}(2^{2k} - 1)} \prod_{n=1}^m \frac{p_n^{2k}}{p_n^{2k} - 1} < |B_{2k}|$. -/
theorem prop2_1 {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) *
        (∏ n ∈ Finset.Icc 1 m,
          (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) <
      |(_root_.bernoulli (2 * k) : ℝ)| := by
  have _ := hm
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
  have h2sub_pos : 0 < (2 : ℝ) ^ (2 * k) - 1 := by linarith
  have hpref : 2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) =
      2 * ((2 * k)! : ℝ) / Real.pi ^ (2 * k) * (1 / ((2 : ℝ) ^ (2 * k) - 1)) := by
    rw [mul_one_div, div_div]
  rw [abs_bernoulli_eq_prefactor_mul_sieved hk, ← hpref]
  exact mul_lt_mul_of_pos_left (odd_partial_eulerProduct_lt_sieved hk m) (by positivity)

/-- Specialization of Proposition 2.1 at $m = 1$ (eq. (2.2)):
$\frac{2(2k)!}{\pi^{2k}(2^{2k} - 1)} \frac{3^{2k}}{3^{2k} - 1} < |B_{2k}|$ for $k \ge 1$. -/
theorem eqn2_2 {k : ℕ} (hk : 1 ≤ k) :
    2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) *
        ((3 : ℝ) ^ (2 * k) / ((3 : ℝ) ^ (2 * k) - 1)) <
      |(_root_.bernoulli (2 * k) : ℝ)| := by
  have h := prop2_1 (m := 1) (by omega) hk
  simpa using h

/-- Specialization of Proposition 2.1 at $m = 2$ (eq. (2.3)):
$\frac{2(2k)!}{\pi^{2k}(2^{2k} - 1)} \frac{3^{2k}}{3^{2k} - 1} \frac{5^{2k}}{5^{2k} - 1} < |B_{2k}|$
for $k \ge 1$. -/
theorem eqn2_3 {k : ℕ} (hk : 1 ≤ k) :
    2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) *
        ((3 : ℝ) ^ (2 * k) / ((3 : ℝ) ^ (2 * k) - 1)) *
        ((5 : ℝ) ^ (2 * k) / ((5 : ℝ) ^ (2 * k) - 1)) <
      |(_root_.bernoulli (2 * k) : ℝ)| := by
  have h := prop2_1 (m := 2) (by omega) hk
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), nthPrime_one, nthPrime_two] at h
  norm_num at h ⊢
  linarith

/-- Strict monotonicity in $m$ of the Proposition 2.1 lower bound for every $k \ge 1$. -/
theorem prop2_1_lhs_strictMono {k : ℕ} (hk : 1 ≤ k) :
    StrictMono fun m : ℕ ↦
      2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) *
        (∏ n ∈ Finset.Icc 1 m,
          (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
  have h2sub_pos : 0 < (2 : ℝ) ^ (2 * k) - 1 := by linarith
  have hpref_pos : 0 < 2 * ((2 * k)! : ℝ) /
      (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) := by positivity
  have hprod_pos : 0 < ∏ n ∈ Finset.Icc 1 m,
      (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1) := by
    refine Finset.prod_pos fun n _ ↦ ?_
    have hp_gt1 : (1 : ℝ) < (nthPrime n : ℝ) := by
      exact_mod_cast (nthPrime_prime n).one_lt
    have hpow_gt1 : (1 : ℝ) < (nthPrime n : ℝ) ^ (2 * k) := one_lt_pow₀ hp_gt1 (by omega)
    have hsub_pos : 0 < (nthPrime n : ℝ) ^ (2 * k) - 1 := by linarith
    positivity
  have hfac_gt1 : 1 < (nthPrime (m + 1) : ℝ) ^ (2 * k) /
      ((nthPrime (m + 1) : ℝ) ^ (2 * k) - 1) := by
    have hp_gt1 : (1 : ℝ) < (nthPrime (m + 1) : ℝ) := by
      exact_mod_cast (nthPrime_prime (m + 1)).one_lt
    have hpow_gt1 : (1 : ℝ) < (nthPrime (m + 1) : ℝ) ^ (2 * k) := one_lt_pow₀ hp_gt1 (by omega)
    have hsub_pos : 0 < (nthPrime (m + 1) : ℝ) ^ (2 * k) - 1 := by linarith
    rw [one_lt_div hsub_pos]
    linarith
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
  rw [hIcc, Finset.prod_insert hnot]
  exact mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left hprod_pos hfac_gt1) hpref_pos

/-- **Remark 1** (Bagul, `arXiv:2303.14532v7`, eq. (2.4)): for $m \ge 0$ and $k \ge 1$,
$\frac{2(2k)!}{(2\pi)^{2k}} \prod_{n=0}^m \frac{p_n^{2k}}{p_n^{2k} - 1} < |B_{2k}|$. -/
theorem remark1_eqn2_4 (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    2 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k) *
        (∏ n ∈ Finset.range (m + 1),
          (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) <
      |(_root_.bernoulli (2 * k) : ℝ)| := by
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
  have h2pow_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2sub_ne : (2 : ℝ) ^ (2 * k) - 1 ≠ 0 := by linarith
  have hsplit : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot0 : (0 : ℕ) ∉ Finset.Icc 1 m := by simp
  have hrew : 2 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k) *
      (∏ n ∈ Finset.range (m + 1),
        (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) =
      2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) *
        (∏ n ∈ Finset.Icc 1 m,
          (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) := by
    rw [hsplit, Finset.prod_insert hnot0, nthPrime_zero, Nat.cast_ofNat, mul_pow]
    field_simp [h2pow_ne, h2sub_ne, pow_ne_zero _ Real.pi_ne_zero]
  rw [hrew]
  have h2sub_pos : 0 < (2 : ℝ) ^ (2 * k) - 1 := by linarith
  have hpref : 2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) =
      2 * ((2 * k)! : ℝ) / Real.pi ^ (2 * k) * (1 / ((2 : ℝ) ^ (2 * k) - 1)) := by
    rw [mul_one_div, div_div]
  rw [abs_bernoulli_eq_prefactor_mul_sieved hk, ← hpref]
  exact mul_lt_mul_of_pos_left (odd_partial_eulerProduct_lt_sieved hk m) (by positivity)

/-- **Proposition 2.2** (Bagul, `arXiv:2303.14532v7`): for $m, k \ge 1$, the odd-prime Euler
product $\prod_{n=1}^m \frac{p_n^{2k}}{p_n^{2k} - 1}$ strictly dominates the odd-harmonic partial
sum $\sum_{n=0}^m \frac{1}{(2n + 1)^{2k}}$. -/
theorem prop2_2 {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (∑ n ∈ Finset.range (m + 1), 1 / ((2 * n + 1 : ℕ) : ℝ) ^ (2 * k)) <
      ∏ n ∈ Finset.Icc 1 m,
        (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1) := by
  let s : ℝ := ((2 * k : ℕ) : ℝ)
  have hs : 1 < s := by
    dsimp only [s]
    exact_mod_cast (by omega : 1 < 2 * k)
  have hs0 : 0 < s := by linarith
  let f : ℕ →*₀ ℝ := rpowNegHom s hs0
  have hnorm : Summable fun n : ℕ ↦ ‖f n‖ := summable_rpowNegHom hs
  have hsum : Summable (f : ℕ → ℝ) := hnorm.of_norm
  let P : Finset ℕ := (Finset.Icc 1 m).image nthPrime
  have hP_prime : ∀ p ∈ P, p.Prime := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨n, _, rfl⟩
    exact nthPrime_prime n
  have hfilt : P.filter Nat.Prime = P := Finset.filter_true_of_mem hP_prime
  have hprod_eq : (∏ n ∈ Finset.Icc 1 m,
      (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) =
      ∑' u : Nat.factoredNumbers P, f u.1 := by
    have h1 : (∏ n ∈ Finset.Icc 1 m,
        (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) =
        ∏ p ∈ P, (1 - f p)⁻¹ := by
      rw [Finset.prod_image fun a _ b _ hab ↦ nthPrime_strictMono.injective hab]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      have hp_pos : (0 : ℝ) < (nthPrime n : ℝ) := Nat.cast_pos.mpr (nthPrime_prime n).pos
      have hp_gt1 : (1 : ℝ) < (nthPrime n : ℝ) := by exact_mod_cast (nthPrime_prime n).one_lt
      have hp_pow_ne : (nthPrime n : ℝ) ^ (2 * k) ≠ 1 := by
        have hgt : (1 : ℝ) < (nthPrime n : ℝ) ^ (2 * k) := one_lt_pow₀ hp_gt1 (by omega)
        linarith
      dsimp only [f, rpowNegHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, s]
      exact (one_sub_natCast_pow_neg_inv hp_pos.ne' (2 * k) hp_pow_ne).symm
    have h2 := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers
      (f := (f : ℕ →* ℝ)) hsum P
    rw [hfilt] at h2
    exact h1.trans h2
  have hodd_mem : ∀ j ∈ Finset.range (m + 1), 2 * j + 1 ∈ Nat.factoredNumbers P := by
    intro j hj
    rw [Nat.mem_factoredNumbers']
    intro p hp hp_dvd
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      omega
    have hp_le : p ≤ nthPrime m := by
      have h1 : p ≤ 2 * j + 1 := Nat.le_of_dvd (by omega) hp_dvd
      have h2 : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact h1.trans ((by omega : 2 * j + 1 ≤ 2 * m + 1).trans (two_mul_add_one_le_nthPrime m))
    have hc_le : Nat.count Nat.Prime p ≤ m :=
      Nat.le_nth_of_count_le (hp_le : p ≤ Nat.nth Nat.Prime m)
    have hc_ne0 : Nat.count Nat.Prime p ≠ 0 := by
      intro hc0
      have hp2 : p = 2 := by
        calc p = nthPrime (Nat.count Nat.Prime p) := (Nat.nth_count hp).symm
          _ = nthPrime 0 := by rw [hc0]
          _ = 2 := nthPrime_zero
      exact hp_ne2 hp2
    refine Finset.mem_image.mpr ⟨Nat.count Nat.Prime p,
      Finset.mem_Icc.mpr ⟨by omega, hc_le⟩, Nat.nth_count hp⟩
  have hextra_mem : 3 ^ (m + 1) ∈ Nat.factoredNumbers P := by
    rw [Nat.mem_factoredNumbers']
    intro p hp hp_dvd
    have hp3 : p = 3 :=
      ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hp_dvd)).symm
    subst hp3
    exact Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩, nthPrime_one⟩
  have hpow3 : ∀ r : ℕ, 2 * r + 2 ≤ 3 ^ (r + 1) := by
    intro r
    induction r with
    | zero => norm_num
    | succ r ih =>
      calc 2 * (r + 1) + 2 ≤ 3 * (2 * r + 2) := by omega
        _ ≤ 3 * 3 ^ (r + 1) := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (r + 1 + 1) := by ring
  let g : ℕ → Nat.factoredNumbers P := fun j ↦
    if hj : j ∈ Finset.range (m + 1) then ⟨2 * j + 1, hodd_mem j hj⟩
    else ⟨3 ^ (m + 1), hextra_mem⟩
  have hg_val : ∀ j ∈ Finset.range (m + 1), (g j).1 = 2 * j + 1 := by
    intro j hj
    dsimp only [g]
    split_ifs
    rfl
  let extra : Nat.factoredNumbers P := ⟨3 ^ (m + 1), hextra_mem⟩
  let S : Finset (Nat.factoredNumbers P) := (Finset.range (m + 1)).image g
  have hextra_not_mem : extra ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_range]
    rintro ⟨j, hj, heq⟩
    have hval : (g j).1 = extra.1 := congrArg Subtype.val heq
    have hgj := hg_val j (Finset.mem_range.mpr hj)
    have hex : extra.1 = 3 ^ (m + 1) := rfl
    have h3 := hpow3 m
    omega
  have hS_sum : (∑ u ∈ S, f u.1) =
      ∑ n ∈ Finset.range (m + 1), 1 / ((2 * n + 1 : ℕ) : ℝ) ^ (2 * k) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [hg_val n hn]
      dsimp only [f, rpowNegHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, s]
      rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, one_div]
    · intro a ha b hb hab
      have hval : (g a).1 = (g b).1 := congrArg Subtype.val hab
      have hga := hg_val a ha
      have hgb := hg_val b hb
      omega
  have hsum_sub : Summable fun u : Nat.factoredNumbers P ↦ f u.1 :=
    hsum.subtype (· ∈ Nat.factoredNumbers P)
  have hle := hsum_sub.sum_le_tsum (insert extra S) fun u _ ↦
    Real.rpow_nonneg (Nat.cast_nonneg u.1) (-s)
  rw [Finset.sum_insert hextra_not_mem] at hle
  have hextra_pos : 0 < f extra.1 :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by positivity)) (-s)
  dsimp only [f, rpowNegHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk] at hprod_eq hS_sum hextra_pos
  linarith

private lemma div_pow_sub_one_anti {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) {k : ℕ} (hk : 1 ≤ k) :
    y ^ (2 * k) / (y ^ (2 * k) - 1) ≤ x ^ (2 * k) / (x ^ (2 * k) - 1) := by
  have hx_pos : 0 < x := by linarith
  have hxpow_gt1 : 1 < x ^ (2 * k) := one_lt_pow₀ hx (by omega)
  have hxpow_le : x ^ (2 * k) ≤ y ^ (2 * k) := pow_le_pow_left₀ hx_pos.le hxy (2 * k)
  have hxsub_pos : 0 < x ^ (2 * k) - 1 := by linarith
  have hysub_pos : 0 < y ^ (2 * k) - 1 := by linarith
  rw [div_le_div_iff₀ hysub_pos hxsub_pos]
  nlinarith

/-- **Corollary 1** (Bagul, `arXiv:2303.14532v7`, eq. (2.5)): for any real $a \ge 3$ and $k \ge 1$,
$\frac{2(2k)!}{\pi^{2k}(2^{2k} - 1)} \frac{a^{2k}}{a^{2k} - 1} < |B_{2k}|$. -/
theorem cor1 {a : ℝ} (ha : 3 ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) *
        (a ^ (2 * k) / (a ^ (2 * k) - 1)) <
      |(_root_.bernoulli (2 * k) : ℝ)| := by
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
  have h2sub_pos : 0 < (2 : ℝ) ^ (2 * k) - 1 := by linarith
  have hpref_pos : 0 < 2 * ((2 * k)! : ℝ) /
      (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) := by positivity
  have hanti := div_pow_sub_one_anti (by norm_num : (1 : ℝ) < 3) ha hk
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hanti hpref_pos.le) (eqn2_2 hk)

/-- **Remark 2** (Bagul, `arXiv:2303.14532v7`, eq. (2.6)): for $m, k \ge 1$ and $a \ge p_m$,
$\frac{2(2k)!}{\pi^{2k}(2^{2k} - 1)} \left(\prod_{n=1}^{m-1} \frac{p_n^{2k}}{p_n^{2k} - 1}\right)
\frac{a^{2k}}{a^{2k} - 1} < |B_{2k}|$. -/
theorem remark2_eqn2_6 {a : ℝ} {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (ha : (nthPrime m : ℝ) ≤ a) :
    2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) *
        (∏ n ∈ Finset.Icc 1 (m - 1),
          (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) *
        (a ^ (2 * k) / (a ^ (2 * k) - 1)) <
      |(_root_.bernoulli (2 * k) : ℝ)| := by
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
  have h2sub_pos : 0 < (2 : ℝ) ^ (2 * k) - 1 := by linarith
  have hpref_pos : 0 < 2 * ((2 * k)! : ℝ) /
      (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) := by positivity
  have hpm_gt1 : (1 : ℝ) < (nthPrime m : ℝ) := by
    exact_mod_cast (nthPrime_prime m).one_lt
  have hanti := div_pow_sub_one_anti hpm_gt1 ha hk
  have hprod_nonneg : 0 ≤ ∏ n ∈ Finset.Icc 1 (m - 1),
      (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1) := by
    refine Finset.prod_nonneg fun n _ ↦ ?_
    have hp_gt1 : (1 : ℝ) < (nthPrime n : ℝ) := by
      exact_mod_cast (nthPrime_prime n).one_lt
    have hpow_gt1 : (1 : ℝ) < (nthPrime n : ℝ) ^ (2 * k) := one_lt_pow₀ hp_gt1 (by omega)
    have hsub_pos : 0 < (nthPrime n : ℝ) ^ (2 * k) - 1 := by linarith
    positivity
  have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : m ∉ Finset.Icc 1 (m - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hle :
      2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) *
          (∏ n ∈ Finset.Icc 1 (m - 1),
            (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) *
          (a ^ (2 * k) / (a ^ (2 * k) - 1)) ≤
        2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) *
          (∏ n ∈ Finset.Icc 1 m,
            (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) := by
    rw [hIcc, Finset.prod_insert hnot]
    have hmul1 :
        (∏ n ∈ Finset.Icc 1 (m - 1),
          (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) *
          (a ^ (2 * k) / (a ^ (2 * k) - 1)) ≤
        ((nthPrime m : ℝ) ^ (2 * k) / ((nthPrime m : ℝ) ^ (2 * k) - 1)) *
          (∏ n ∈ Finset.Icc 1 (m - 1),
            (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) := by
      rw [mul_comm ((nthPrime m : ℝ) ^ (2 * k) / _)]
      exact mul_le_mul_of_nonneg_left hanti hprod_nonneg
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hmul1 hpref_pos.le
  exact lt_of_le_of_lt hle (prop2_1 hm hk)

end Section2Bounds

end Papers.arxiv_2303_14532
