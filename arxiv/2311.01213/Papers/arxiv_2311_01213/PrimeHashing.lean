module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farid Ablayev, Marat Ablayev, Nailya
   Salikhova, "Hybrid classical-quantum text search based on hashing", arXiv:2311.01213,
   https://arxiv.org/abs/2311.01213. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_01213/README.md.
-/

public import Papers.arxiv_2311_01213.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Chebyshev
import TauCeti.NumberTheory.PrimeCounting

/-!
# Prime Bounds and Freivalds Prime-Remainder Hashing

This module proves the number-theoretic and universal-hashing results of Farid Ablayev, Marat
Ablayev, and Nailya Salikhova, *Hybrid classical-quantum text search based on hashing*
(`arXiv:2311.01213`):

* Explicit two-sided Chebyshev bounds `a * d * log d < p_d < A * d * log d` for every `d ≥ 2`
  (`main.tex:401-402`), proved directly from `Mathlib.NumberTheory.Chebyshev` under standard Lean
  axioms, together with a disproof of the boundary claim at `d = 1` (`main.tex:401`).
* **Lemma 1** (`\label{space_v(w)}`, `main.tex:390-399`): the binary representation length of
  every Freivalds prime remainder `v(w) = bin(r(w)_p)` for `p ∈ P_{cnm}` is `O(log n + log m)`.
* **Collision bound** (`main.tex:497-501`, citing Motwani–Raghavan Lemma 7.4): distinct length-`m`
  binary words collide modulo fewer than `m` primes.
* **Property 2** (`\label{pr_bad}`, `main.tex:485-489`): `Pr_bad ≤ 1 / c` for `d = cnm`.
* **Property 3** (`\label{freivalds_hash}`, `main.tex:569-573`): the Freivalds family
  `ℱ = {f₁, …, f_d}` with `d = cnm` is a strongly `(n, 1/c)`-universal family of
  `(m, O(log(nm)))`-functions.

## Main results

* `Papers.arxiv_2311_01213.chebyshev_nthPrime_bounds`: `a d log d < p_d < A d log d` (`d ≥ 2`).
* `Papers.arxiv_2311_01213.chebyshev_prime_upper_false_at_one`: boundary disproof at `d = 1`.
* `Papers.arxiv_2311_01213.lemma_space_vw`: Lemma 1.
* `Papers.arxiv_2311_01213.card_collidingPrimes_lt`: fewer than `m` prime collisions per pair.
* `Papers.arxiv_2311_01213.property_pr_bad`: Property 2.
* `Papers.arxiv_2311_01213.property_freivalds_hash`: Property 3.
-/

public section

namespace Papers.arxiv_2311_01213

open Finset Real
open scoped ENNReal

/-! ### Chebyshev two-sided bounds on the `d`-th prime (`main.tex:401-402`) -/

private theorem log_four_lt_two : Real.log 4 < 2 := by
  have h2e : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have h4e2 : (4 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h4e2

private theorem log_lt_sqrt {x : ℝ} (hx : 0 < x) : Real.log x < Real.sqrt x := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x / 2) ≤ Real.sqrt x / 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hsx.ne' (by norm_num), Real.log_sqrt hx.le] at h1
  have hlog4 : 2 * Real.log 2 < 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith [log_four_lt_two]
  linarith

private theorem half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- Explicit Chebyshev lower bound on the `d`-th prime `p_d = nthPrime (d - 1)` for `d ≥ 2`:
`(2 log 4 + 1)⁻¹ * d * log d < p_d`. -/
theorem chebyshev_nthPrime_lower {d : ℕ} (hd : 2 ≤ d) :
    (2 * Real.log 4 + 1)⁻¹ * (d : ℝ) * Real.log d < (nthPrime (d - 1) : ℝ) := by
  set p := nthPrime (d - 1)
  have hp : p.Prime := prime_nthPrime (d - 1)
  have hpd_nat : d + 1 ≤ p := by
    have h := Nat.add_two_le_nth_prime (d - 1)
    change d - 1 + 2 ≤ p at h
    omega
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < p := by positivity
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hlogd_pos : 0 < Real.log d := Real.log_pos hd_gt1
  have hlogp_pos : 0 < Real.log p := Real.log_pos hp_gt1
  have hlog_le : Real.log d ≤ Real.log p :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : d ≤ p))
  have hpi_eq : Nat.primeCounting p = d := by
    have h := Nat.primeCounting_nth_prime (d - 1)
    change Nat.primeCounting p = d - 1 + 1 at h
    omega
  have hpi_le : (d : ℝ) ≤ Real.log 4 * p / Real.log (Real.sqrt p) + Real.sqrt p := by
    have h := Chebyshev.pi_le_log4_mul_div hp_gt1
    rwa [Nat.floor_natCast, hpi_eq] at h
  have hlogsqrt : Real.log (Real.sqrt p) = Real.log p / 2 := Real.log_sqrt hp_pos.le
  have hsqrt_lt : Real.sqrt p < (p : ℝ) / Real.log p := by
    rw [lt_div_iff₀ hlogp_pos]
    calc
      Real.sqrt p * Real.log p < Real.sqrt p * Real.sqrt p :=
        mul_lt_mul_of_pos_left (log_lt_sqrt hp_pos) (Real.sqrt_pos.mpr hp_pos)
      _ = p := Real.mul_self_sqrt hp_pos.le
  have hterm : Real.log 4 * p / Real.log (Real.sqrt p) = 2 * Real.log 4 * p / Real.log p := by
    rw [hlogsqrt]
    field_simp
  have hd_lt : (d : ℝ) < (2 * Real.log 4 + 1) * ((p : ℝ) / Real.log p) := by
    rw [hterm] at hpi_le
    linarith [show (2 * Real.log 4 + 1) * ((p : ℝ) / Real.log p) =
      2 * Real.log 4 * p / Real.log p + p / Real.log p by ring]
  have hdiv_le : (p : ℝ) / Real.log p ≤ (p : ℝ) / Real.log d :=
    div_le_div_of_nonneg_left hp_pos.le hlogd_pos hlog_le
  have hconst_pos : 0 < 2 * Real.log 4 + 1 := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  have hd_lt' : (d : ℝ) < (2 * Real.log 4 + 1) * ((p : ℝ) / Real.log d) :=
    lt_of_lt_of_le hd_lt (mul_le_mul_of_nonneg_left hdiv_le hconst_pos.le)
  have hmul : (d : ℝ) * Real.log d < (2 * Real.log 4 + 1) * p := by
    rw [← mul_div_assoc] at hd_lt'
    exact (lt_div_iff₀ hlogd_pos).mp hd_lt'
  rw [mul_assoc, inv_mul_lt_iff₀ hconst_pos]
  linarith

/-- Explicit Chebyshev upper bound on the `d`-th prime `p_d = nthPrime (d - 1)` for `d ≥ 2`:
`p_d < 17 * d * log d`. -/
theorem chebyshev_nthPrime_upper {d : ℕ} (hd : 2 ≤ d) :
    (nthPrime (d - 1) : ℝ) < 17 * (d : ℝ) * Real.log d := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := half_lt_log_two
  have hlog2_le : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd_ge2
  have hlogd_pos : 0 < Real.log d := lt_of_lt_of_le (by linarith) hlog2_le
  have hdlog_ge1 : (1 : ℝ) ≤ d * Real.log d := by nlinarith
  set x : ℝ := 16 * d * Real.log d
  set k : ℕ := ⌊x⌋₊
  have hx_nonneg : 0 ≤ x := by positivity
  have hk_gt : 15 * (d : ℝ) * Real.log d < k := by
    have hlt := Nat.lt_floor_add_one x
    have : x - 1 < k := by linarith
    have : 15 * (d : ℝ) * Real.log d ≤ x - 1 := by
      simp only [x]
      nlinarith
    linarith
  have hk_le : (k : ℝ) ≤ x := Nat.floor_le hx_nonneg
  have hk_ge4 : 4 ≤ k := by
    have : (4 : ℝ) < k := by nlinarith
    exact_mod_cast this.le
  have hlogd_lt_d : Real.log d ≤ d := by
    linarith [Real.log_le_sub_one_of_pos hd_pos]
  have hk_le_sq : (k : ℝ) ≤ 16 * (d : ℝ) ^ 2 := by
    calc
      (k : ℝ) ≤ 16 * d * Real.log d := hk_le
      _ ≤ 16 * d * d := by gcongr
      _ = 16 * (d : ℝ) ^ 2 := by ring
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlogk_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlogk_le : Real.log k ≤ 6 * Real.log d := by
    have h1 : Real.log k ≤ Real.log (16 * (d : ℝ) ^ 2) := Real.log_le_log hk_pos hk_le_sq
    have h2 : Real.log (16 * (d : ℝ) ^ 2) = 4 * Real.log 2 + 2 * Real.log d := by
      rw [Real.log_mul (by norm_num) (by positivity),
        show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow, Real.log_pow]
      norm_num
    linarith
  have hpi_gt : (d : ℝ) < Nat.primeCounting k := by
    have hcheb : (k : ℝ) * Real.log 2 / Real.log k ≤ Nat.primeCounting k :=
      Chebyshev.pi_ge_of_four_le hk_ge4
    have hnum : (d : ℝ) * Real.log k < k * Real.log 2 := by
      have h1 : (d : ℝ) * Real.log k ≤ 6 * d * Real.log d := by nlinarith
      have h2 : 15 * (d : ℝ) * Real.log d * (1 / 2) < k * Real.log 2 := by nlinarith
      linarith
    have hd_lt_div : (d : ℝ) < k * Real.log 2 / Real.log k :=
      (lt_div_iff₀ hlogk_pos).mpr hnum
    linarith
  have hd_le_pi : d ≤ Nat.primeCounting k := by
    have : d < Nat.primeCounting k := by exact_mod_cast hpi_gt
    omega
  have hp_le_k : nthPrime (d - 1) ≤ k := by
    by_contra hlt
    push Not at hlt
    have hk_le_pred : k ≤ nthPrime (d - 1) - 1 := by omega
    have hmono : Nat.primeCounting k ≤ Nat.primeCounting (nthPrime (d - 1) - 1) :=
      Nat.monotone_primeCounting hk_le_pred
    have hpred : Nat.primeCounting (nthPrime (d - 1) - 1) = d - 1 := by
      rw [Nat.primeCounting_sub_one]
      exact Nat.primeCounting'_nth_eq (d - 1)
    omega
  have hp_le_x : (nthPrime (d - 1) : ℝ) ≤ 16 * d * Real.log d :=
    le_trans (by exact_mod_cast hp_le_k) hk_le
  nlinarith

/-- Two-sided Chebyshev inequality for the `d`-th prime (`main.tex:401-402`, for all `d ≥ 2`):
there exist constants `0 < a < A` such that `a * d * log d < p_d < A * d * log d`. -/
theorem chebyshev_nthPrime_bounds :
    ∃ a A : ℝ, 0 < a ∧ a < A ∧ ∀ d : ℕ, 2 ≤ d →
      a * (d : ℝ) * Real.log d < (nthPrime (d - 1) : ℝ) ∧
        (nthPrime (d - 1) : ℝ) < A * (d : ℝ) * Real.log d := by
  refine ⟨(2 * Real.log 4 + 1)⁻¹, 17, ?_, ?_, fun d hd =>
    ⟨chebyshev_nthPrime_lower hd, chebyshev_nthPrime_upper hd⟩⟩
  · have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  · have hpos : (1 : ℝ) < 2 * Real.log 4 + 1 := by
      have : 0 < Real.log 4 := Real.log_pos (by norm_num)
      linarith
    have hinv : (2 * Real.log 4 + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpos
    linarith

/-- Boundary counterexample for `main.tex:401-402`: the literal upper inequality
`p_d < A * d * log d` cannot hold at `d = 1`, since `log 1 = 0` while `p_1 = 2`. -/
theorem chebyshev_prime_upper_false_at_one :
    ¬ ∃ A : ℝ, (nthPrime 0 : ℝ) < A * (1 : ℕ) * Real.log (1 : ℕ) := by
  rintro ⟨A, hA⟩
  have hp0 : nthPrime 0 = 2 := Nat.nth_prime_zero_eq_two
  simp only [hp0, Nat.cast_ofNat, Nat.cast_one, mul_one, Real.log_one, mul_zero] at hA
  linarith

/-! ### Lemma 1 (`\label{space_v(w)}`, `main.tex:390-399`) -/

/-- Logarithmic upper bound on `primeBitLen p = ⌈log₂ p⌉` for any `p ≥ 1`. -/
theorem primeBitLen_le_log_div_add_one {p : ℕ} (hp : 1 ≤ p) :
    (primeBitLen p : ℝ) ≤ Real.log p / Real.log 2 + 1 := by
  have hclog : primeBitLen p ≤ Nat.log 2 p + 1 := primeBitLen_le_log_add_one p
  have hpow : (2 : ℝ) ^ (Nat.log 2 p) ≤ p := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : p ≠ 0)
  have hlog : (Nat.log 2 p : ℝ) * Real.log 2 ≤ Real.log p := by
    have h := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnat_log : (Nat.log 2 p : ℝ) ≤ Real.log p / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr hlog
  have hclog' : (primeBitLen p : ℝ) ≤ (Nat.log 2 p : ℝ) + 1 := by exact_mod_cast hclog
  linarith

/-- Explicit uniform upper bound on the Freivalds hash length `freivaldsHashLen (c * n * m)`
in terms of `log c + log n + log m` for all `c ≥ 3, n ≥ 2, m ≥ 1`. -/
theorem freivaldsHashLen_le_uniform {c n m : ℕ} (hc : 3 ≤ c) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (freivaldsHashLen (c * n * m) : ℝ) ≤ 12 * (Real.log c + Real.log n + Real.log m) := by
  have hd2 : 2 ≤ c * n * m := by
    calc
      2 ≤ 3 * 2 * 1 := by decide
      _ ≤ c * n * m := Nat.mul_le_mul (Nat.mul_le_mul hc hn) hm
  have hd_pos : (0 : ℝ) < (c * n * m : ℕ) := by exact_mod_cast (by omega : 0 < c * n * m)
  have hp_pos : 1 ≤ nthPrime (c * n * m - 1) := (prime_nthPrime _).one_le
  have h1 := primeBitLen_le_log_div_add_one hp_pos
  have hpd_lt : (nthPrime (c * n * m - 1) : ℝ) < 17 * (c * n * m : ℕ) * Real.log (c * n * m : ℕ) :=
    chebyshev_nthPrime_upper hd2
  have hlog_d_le : Real.log (c * n * m : ℕ) ≤ (c * n * m : ℕ) := by
    linarith [Real.log_le_sub_one_of_pos hd_pos]
  have hpd_sq : (nthPrime (c * n * m - 1) : ℝ) ≤ 17 * ((c * n * m : ℕ) : ℝ) ^ 2 := by
    calc
      (nthPrime (c * n * m - 1) : ℝ) ≤ 17 * (c * n * m : ℕ) * Real.log (c * n * m : ℕ) :=
        hpd_lt.le
      _ ≤ 17 * (c * n * m : ℕ) * (c * n * m : ℕ) := by gcongr
      _ = 17 * ((c * n * m : ℕ) : ℝ) ^ 2 := by ring
  have hlog_pd : Real.log (nthPrime (c * n * m - 1) : ℝ) ≤
      Real.log 17 + 2 * (Real.log c + Real.log n + Real.log m) := by
    have h := Real.log_le_log (by exact_mod_cast hp_pos) hpd_sq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
    have hcast : ((c * n * m : ℕ) : ℝ) = (c : ℝ) * (n : ℝ) * (m : ℝ) := by push_cast; ring
    rw [hcast, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at h
    push_cast at h
    linarith
  have hlog17 : Real.log 17 ≤ 3 * Real.log c := by
    have h17_le : (17 : ℝ) ≤ (c : ℝ) ^ (3 : ℕ) := by
      have hc' : (3 : ℝ) ≤ c := by exact_mod_cast hc
      nlinarith [sq_nonneg ((c : ℝ) - 3)]
    have h := Real.log_le_log (by norm_num) h17_le
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hlogc_nonneg : 0 ≤ Real.log c := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c))
  have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogm_nonneg : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := half_lt_log_two
  have hdiv : Real.log (nthPrime (c * n * m - 1) : ℝ) / Real.log 2 ≤
      10 * (Real.log c + Real.log n + Real.log m) := by
    rw [div_le_iff₀ (by linarith)]
    have hsum_nonneg : 0 ≤ Real.log c + Real.log n + Real.log m := by linarith
    nlinarith
  rw [freivaldsHashLen_eq_primeBitLen]
  nlinarith

/-- **Lemma 1** (`\label{space_v(w)}`, `main.tex:390-399`): for every fixed `c ≥ 3`, there is a
constant `C > 0` such that for all `n ≥ 2`, `m ≥ 1`, and every prime `p ∈ P_{cnm}`, both the
individual hash bit-length `primeBitLen p` and the uniform family hash length
`freivaldsHashLen (c * n * m)` are bounded by `C * (log n + log m)`. -/
theorem lemma_space_vw {c : ℕ} (hc : 3 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, 2 ≤ n → 1 ≤ m →
      (freivaldsHashLen (c * n * m) : ℝ) ≤ C * (Real.log n + Real.log m) ∧
        ∀ p ∈ firstPrimes (c * n * m), (primeBitLen p : ℝ) ≤ C * (Real.log n + Real.log m) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogc_nonneg : 0 ≤ Real.log c := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c))
  refine ⟨12 * (Real.log c / Real.log 2 + 1), by positivity, fun n m hn hm => ?_⟩
  have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogm_nonneg : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have hlogc_le : Real.log c ≤ (Real.log c / Real.log 2) * (Real.log n + Real.log m) := by
    calc
      Real.log c = (Real.log c / Real.log 2) * Real.log 2 := by field_simp
      _ ≤ (Real.log c / Real.log 2) * (Real.log n + Real.log m) := by gcongr; linarith
  have hmain : (freivaldsHashLen (c * n * m) : ℝ) ≤
      12 * (Real.log c / Real.log 2 + 1) * (Real.log n + Real.log m) := by
    have h := freivaldsHashLen_le_uniform hc hn hm
    linarith
  refine ⟨hmain, fun p hp => ?_⟩
  have hd_pos : 0 < c * n * m := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hple : (primeBitLen p : ℝ) ≤ freivaldsHashLen (c * n * m) := by
    exact_mod_cast primeBitLen_le_freivaldsHashLen hd_pos hp
  exact hple.trans hmain

/-! ### Prime collision counting, Property 2 (`pr_bad`), and Property 3 (`freivalds_hash`) -/

/-- **Motwani–Raghavan Lemma 7.4** (`main.tex:497-501`): for any two distinct length-`m` binary
words `w₁ ≠ w₂`, fewer than `m` primes in `P_d` satisfy `a(w₁) ≡ a(w₂) (mod p)`. -/
theorem card_collidingPrimes_lt {d m : ℕ} {w₁ w₂ : Cslib.BitString m} (hne : w₁ ≠ w₂) :
    (Finset.univ.filter fun j : Fin d =>
      wordVal w₁ % nthPrime j.val = wordVal w₂ % nthPrime j.val).card < m := by
  let a : ℕ := Nat.dist (wordVal w₁) (wordVal w₂)
  have hvne : wordVal w₁ ≠ wordVal w₂ := fun h => hne (wordVal_injective m h)
  have ha_pos : 0 < a := Nat.dist_pos_of_ne hvne
  have ha_lt : a < 2 ^ m := by
    have h1 : wordVal w₁ < 2 ^ m := wordVal_lt w₁
    have h2 : wordVal w₂ < 2 ^ m := wordVal_lt w₂
    dsimp only [a, Nat.dist]
    omega
  have hsub : (Finset.univ.filter fun j : Fin d =>
      wordVal w₁ % nthPrime j.val = wordVal w₂ % nthPrime j.val).image
      (fun j : Fin d => nthPrime j.val) ⊆ a.primeFactors := by
    intro p hp
    rcases mem_image.mp hp with ⟨j, hj, rfl⟩
    have hmod : wordVal w₁ ≡ wordVal w₂ [MOD nthPrime j.val] := (mem_filter.mp hj).2
    have hdvd : nthPrime j.val ∣ a := by
      dsimp only [a, Nat.dist]
      rcases le_total (wordVal w₁) (wordVal w₂) with hle | hle
      · rw [Nat.sub_eq_zero_of_le hle, zero_add]
        exact (Nat.modEq_iff_dvd' hle).mp hmod
      · rw [Nat.sub_eq_zero_of_le hle, add_zero]
        exact (Nat.modEq_iff_dvd' hle).mp hmod.symm
    exact Nat.mem_primeFactors.mpr ⟨prime_nthPrime j.val, hdvd, ha_pos.ne'⟩
  have hcard_le : (Finset.univ.filter fun j : Fin d =>
      wordVal w₁ % nthPrime j.val = wordVal w₂ % nthPrime j.val).card ≤ a.primeFactors.card := by
    calc
      (Finset.univ.filter fun j : Fin d =>
          wordVal w₁ % nthPrime j.val = wordVal w₂ % nthPrime j.val).card
        = ((Finset.univ.filter fun j : Fin d =>
            wordVal w₁ % nthPrime j.val = wordVal w₂ % nthPrime j.val).image
            (fun j : Fin d => nthPrime j.val)).card :=
          (card_image_of_injective _ fun j₁ j₂ h => Fin.ext (nthPrime_injective h)).symm
      _ ≤ a.primeFactors.card := card_le_card hsub
  have hpow_lt : 2 ^ a.primeFactors.card < 2 ^ m := by
    calc
      2 ^ a.primeFactors.card = ∏ _p ∈ a.primeFactors, 2 := by rw [prod_const]
      _ ≤ ∏ p ∈ a.primeFactors, p := by
        gcongr with p hp
        exact (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ a := Nat.le_of_dvd ha_pos (Nat.prod_primeFactors_dvd a)
      _ < 2 ^ m := ha_lt
  have hpf_lt : a.primeFactors.card < m :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
  omega

/-- The Freivalds family on the first `d` primes is `(m / d)`-universal in the standard sense
`Cslib.Probability.IsUniversalHash`. -/
theorem freivaldsFamily_isUniversalHash {d m : ℕ} (hd : 0 < d) :
    Cslib.Probability.IsUniversalHash (uniformIndex d hd) (freivaldsFamily d m hd)
      ((m : ℝ≥0∞) / d) := by
  refine isUniversalHash_uniformIndex_of_card_le hd fun w₁ w₂ hne => ?_
  have hlt := card_collidingPrimes_lt (d := d) hne
  have hfilt : (Finset.univ.filter fun j : Fin d =>
      freivaldsFamily d m hd j w₁ = freivaldsFamily d m hd j w₂) =
      Finset.univ.filter fun j : Fin d =>
        wordVal w₁ % nthPrime j.val = wordVal w₂ % nthPrime j.val := by
    ext j
    simp only [mem_filter, mem_univ, true_and, freivaldsFamily_eq_iff]
  rw [hfilt]
  exact hlt.le

/-- **Property 3** (`\label{freivalds_hash}`, `main.tex:569-573`, universality part):
for `c ≥ 1`, `n ≥ 1`, `m ≥ 1`, and `d = cnm`, the Freivalds family `ℱ = {f₁, …, f_d}` is a
strongly `(n, 1 / c)`-universal family of `(m, freivaldsHashLen (c * n * m))`-functions. -/
theorem property_freivalds_hash_universal {c n m : ℕ} (hc : 1 ≤ c) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    IsStronglyUniversalHash
      (uniformIndex (c * n * m) (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)))
      (freivaldsFamily (c * n * m) m (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)))
      n ((c : ℝ≥0∞)⁻¹) := by
  have hd : 0 < c * n * m := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hsu := isStronglyUniversalHash_of_isUniversalHash
    (freivaldsFamily_isUniversalHash (d := c * n * m) (m := m) hd) n
  have heq : (n : ℝ≥0∞) * ((m : ℝ≥0∞) / (c * n * m : ℕ)) = (c : ℝ≥0∞)⁻¹ := by
    have hnm_ne : ((n : ℝ≥0∞) * (m : ℝ≥0∞)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    have hnm_top : ((n : ℝ≥0∞) * (m : ℝ≥0∞)) ≠ ⊤ := ENNReal.mul_ne_top (by simp) (by simp)
    have hcast : ((c * n * m : ℕ) : ℝ≥0∞) = (c : ℝ≥0∞) * ((n : ℝ≥0∞) * (m : ℝ≥0∞)) := by
      push_cast
      ring
    calc
      (n : ℝ≥0∞) * ((m : ℝ≥0∞) / (c * n * m : ℕ))
          = (n : ℝ≥0∞) * (m : ℝ≥0∞) * ((c : ℝ≥0∞) * ((n : ℝ≥0∞) * (m : ℝ≥0∞)))⁻¹ := by
            rw [hcast, div_eq_mul_inv, mul_assoc]
      _ = ((n : ℝ≥0∞) * (m : ℝ≥0∞)) * (((n : ℝ≥0∞) * (m : ℝ≥0∞))⁻¹ * (c : ℝ≥0∞)⁻¹) := by
            rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by omega))) (Or.inl (by simp)),
              mul_comm ((c : ℝ≥0∞)⁻¹)]
      _ = (((n : ℝ≥0∞) * (m : ℝ≥0∞)) * ((n : ℝ≥0∞) * (m : ℝ≥0∞))⁻¹) * (c : ℝ≥0∞)⁻¹ := by
            ring
      _ = (c : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.mul_inv_cancel hnm_ne hnm_top, one_mul]
  rwa [heq] at hsu

/-- **Property 3** (`\label{freivalds_hash}`, `main.tex:569-573`, full statement):
for every `c ≥ 3`, there is a constant `C > 0` such that for all `n ≥ 2` and `m ≥ 1`, setting
`d = cnm`, the Freivalds family `ℱ = {f₁, …, f_d}` has hash bit-length
`l = freivaldsHashLen d ≤ C * log (n * m)` and is strongly `(n, 1 / c)`-universal. -/
theorem property_freivalds_hash {c : ℕ} (hc : 3 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, 2 ≤ n → 1 ≤ m →
      (freivaldsHashLen (c * n * m) : ℝ) ≤ C * Real.log ((n * m : ℕ) : ℝ) ∧
        ∀ hd : 0 < c * n * m,
          IsStronglyUniversalHash (uniformIndex (c * n * m) hd)
            (freivaldsFamily (c * n * m) m hd) n ((c : ℝ≥0∞)⁻¹) := by
  obtain ⟨C, hCpos, hC⟩ := lemma_space_vw hc
  refine ⟨C, hCpos, fun n m hn hm => ?_⟩
  have hlog : Real.log ((n * m : ℕ) : ℝ) = Real.log n + Real.log m := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  rw [hlog]
  exact ⟨(hC n m hn hm).1, fun _ => property_freivalds_hash_universal (by omega) (by omega) hm⟩

/-- **Property 2** (`\label{pr_bad}`, `main.tex:485-489`): for `c ≥ 1`, `n ≥ 1`, `m ≥ 1`, and
`d = cnm`, the probability `Pr_bad = |P_bad| / |P_d|` of choosing a bad prime for a vocabulary `V`
of `n` length-`m` words and target word `w` satisfies `Pr_bad ≤ 1 / c`. -/
theorem property_pr_bad {c n m : ℕ} (hc : 1 ≤ c) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (V : Fin n → Cslib.BitString m) (w : Cslib.BitString m) :
    badPrimeProb (c * n * m) V w ≤ (c : ℝ)⁻¹ := by
  have hd : 0 < c * n * m := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  rw [badPrimeProb_eq_toOuterMeasure_toReal hd V w]
  have hle := toOuterMeasure_badKeySet_le (property_freivalds_hash_universal hc hn hm) V w
  have hc_top : ((c : ℝ≥0∞)⁻¹) ≠ ⊤ := by
    simp [ENNReal.inv_eq_top, Nat.cast_eq_zero, show c ≠ 0 by omega]
  have hreal := ENNReal.toReal_mono hc_top hle
  simpa only [ENNReal.toReal_inv, ENNReal.toReal_natCast] using hreal

end Papers.arxiv_2311_01213
