module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilda Rech Bansimba, Regis Freguin
   Babindamana, Basile Guy R. Bossoto, "A Continued Fraction-Hyperbola based Attack on RSA
   cryptosystem", arXiv:2304.03957 (v2), https://arxiv.org/abs/2304.03957v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2304_03957.AttackAlgorithm

import PaperLib.Data.Nat.EuclideanSeq
import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Euclidean Division Step Bounds and Total Complexity of the Hyperbola-RSA Attack

This module defines the exact Euclidean-step cost `attackTotalSteps` of the continued-fraction RSA
factorization and key-recovery algorithm in terms of `Computability.euclidSteps`, establishes both
the unconditional complexity bound for arbitrary search bounds $b \ge 1$ and the polynomial-regime
$\mathcal{O}(b \log \alpha_{j4} \log(\alpha_{i3} + \alpha_{j3}))$ asymptotic bound using the
logarithmic Euclidean step bounds of `PaperLib.Data.Nat.EuclideanSeq`, and proves that for a
fixed RSA modulus the convergent count of $\alpha_{i4}/\alpha_{j4} + \delta$ with $\delta > 0$ is
unbounded as $b = 10^y \to \infty$.

## Main declarations

* `Papers.arxiv_2304_03957.attackIterSteps`, `attackStep1Steps`, `attackStep2Steps`,
  `attackTotalSteps`: exact `Computability.euclidSteps` counters for the factor-search loop,
  extended-Euclidean private-key recovery, and full two-step algorithm.
* `Papers.arxiv_2304_03957.min_pointRatioSum_rsaPoint3`, `attackStep2Steps_le_log`,
  `attackTotalSteps_le_unconditional`, `attackTotalSteps_le_of_poly_bound`,
  `attackTotalSteps_isBigO_poly_bound`: Step 2 bound, unconditional sharp complexity bound
  $\mathcal{O}(b (\log \alpha_{j4} + \log(b + 2)) \log(\alpha_{i3} + \alpha_{j3}))$, and
  polynomial-search $b \le \alpha_{j4}^M$ complexity bounds.
* `Papers.arxiv_2304_03957.attackDelta_15_neg`,
  `unbounded_convergents_of_fixed_modulus_14893`,
  `exists_isRSAModulus_unbounded_convergents`: Diophantine counterexample showing that for fixed
  $n = 14893 = 53 \times 281$ ($\alpha_{j4} = 7446$), positive perturbations $\delta(n, i) > 0$
  with $1 \le i \le 10^y$ have arbitrarily many continued-fraction convergents as $y$ grows.

## Source correspondence

* `Attack_Hyperbola_RSA.tex`, Section 2.3, Proposition 2.6 (`\label{complexity}`, lines 530–540)
  of `arXiv:2304.03957v2`: `min_pointRatioSum_rsaPoint3`, `attackIterSteps`, `attackStep1Steps`,
  `attackStep2Steps`, `attackTotalSteps`, `attackStep2Steps_le_log`,
  `attackTotalSteps_le_unconditional`, `attackTotalSteps_le_of_poly_bound`,
  `attackTotalSteps_isBigO_poly_bound`, `unbounded_convergents_of_fixed_modulus_14893`,
  `exists_isRSAModulus_unbounded_convergents`.

## Formalization Notes

* In Proposition 2.6 (`\label{complexity}`, lines 532 and 536 of `arXiv:2304.03957v2`), line 536
  writes $\mathcal{O}(\alpha_{i3} + \alpha_{j3})$ without $\log$ for the Euclidean greatest
  common divisor step (while using $\log(\alpha_{i3} + \alpha_{j3})$ in the product on the same
  line) and states that $\alpha_{i4}/\alpha_{j4} + \delta$ has $\mathcal{O}(\log \alpha_{j4})$
  convergents without restricting $b = 10^y$ as a function of $n$. For fixed $n = 14893$
  ($\alpha_{j4} = 7446$), the number of convergents of $\alpha_{i4}/\alpha_{j4} + \delta(n, i)$
  with $\delta(n, i) > 0$ exceeds every bound $M$ as $y$ increases. Unconditionally for all
  $b \ge 1$, the total Euclidean step count is bounded by
  $C \cdot b (\log \alpha_{j4} + \log(b + 2)) \log(\alpha_{i3} + \alpha_{j3})$, specializing to
  $\mathcal{O}(b \log \alpha_{j4} \log(\alpha_{i3} + \alpha_{j3}))$ whenever $b \le \alpha_{j4}^M$.
-/

public section

namespace Papers.arxiv_2304_03957

open PaperLib

/-! ### Total Euclidean step counters and complexity bounds -/

private lemma cast_euclidSteps_le_log (a : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (Computability.euclidSteps a m : ℝ) ≤ 2 * Real.log (m : ℝ) / Real.log 2 + 2 := by
  have hnat := Nat.euclidSteps_le_two_mul_log_add_one a hm
  have hpow : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
    have h := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h
  have hdiv : 2 * (Nat.log 2 m : ℝ) ≤ 2 * Real.log (m : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]; linarith
  have hcast : (Computability.euclidSteps a m : ℝ) ≤ 2 * (Nat.log 2 m : ℝ) + 1 := by
    exact_mod_cast hnat
  linarith

private lemma cast_euclidSteps_le_log_min {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (Computability.euclidSteps a b : ℝ) ≤ 2 * Real.log ((min a b : ℕ) : ℝ) / Real.log 2 + 3 := by
  have hnat := Nat.euclidSteps_le_two_mul_log_min_add_two ha hb
  have hm : 1 ≤ min a b := le_min ha hb
  have hpow : (2 : ℝ) ^ Nat.log 2 (min a b) ≤ ((min a b : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : (Nat.log 2 (min a b) : ℝ) * Real.log 2 ≤ Real.log ((min a b : ℕ) : ℝ) := by
    have h := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h
  have hdiv : 2 * (Nat.log 2 (min a b) : ℝ) ≤ 2 * Real.log ((min a b : ℕ) : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]; linarith
  have hcast : (Computability.euclidSteps a b : ℝ) ≤ 2 * (Nat.log 2 (min a b) : ℝ) + 2 := by
    exact_mod_cast hnat
  linarith

/-- For every ordered RSA modulus $n = pq$, the reduced coordinate sum of $P_3$ satisfies
$\min(n, \alpha_{i3} + \alpha_{j3}) = \alpha_{i3} + \alpha_{j3}$. -/
theorem min_pointRatioSum_rsaPoint3 {n p q : ℕ} (hRSA : IsRSAModulus n p q) :
    min n (pointRatioNum (rsaPoint3 p q) + pointRatioDen (rsaPoint3 p q)) =
      pointRatioNum (rsaPoint3 p q) + pointRatioDen (rsaPoint3 p q) := by
  rw [(pointRatio_rsaPoint3_of_isRSAModulus hRSA).2.2]
  rw [isRSAModulus_iff] at hRSA
  rcases hRSA with ⟨_, _, hp2, _, rfl⟩
  exact min_eq_right (by nlinarith)

/-- Euclidean division steps performed at candidate index $i$ in the factor-search loop:
continued-fraction expansion steps for $\xi_i = x_{P_4}/y_{P_4} + \delta(n, i)$ plus
$\gcd(n, \alpha'_{i3} + \alpha'_{j3})$ steps across all convergents when $\delta(n, i) > 0$. -/
def attackIterSteps (n i : ℕ) : ℕ :=
  if 0 < attackDelta n i then
    let ξ := pointRatio (rsaPoint4 n) + attackDelta n i
    Computability.euclidSteps ξ.num.natAbs ξ.den +
      ((ratConvergents ξ).map (fun c ↦ Computability.euclidSteps n (candidateSum c))).sum
  else
    0

theorem attackIterSteps_def (n i : ℕ) :
    attackIterSteps n i =
      if 0 < attackDelta n i then
        let ξ := pointRatio (rsaPoint4 n) + attackDelta n i
        Computability.euclidSteps ξ.num.natAbs ξ.den +
          ((ratConvergents ξ).map (fun c ↦ Computability.euclidSteps n (candidateSum c))).sum
      else 0 := by rfl

/-- Total Euclidean division steps executed across $1 \le i \le b$ in the factor-search phase. -/
def attackStep1Steps (n b : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 b, attackIterSteps n i

theorem attackStep1Steps_def (n b : ℕ) :
    attackStep1Steps n b = ∑ i ∈ Finset.Icc 1 b, attackIterSteps n i := by rfl

/-- Euclidean division steps executed in the private-key recovery solve $ed + k\psi = 1$. -/
def attackStep2Steps (n e : ℕ) : ℕ :=
  Computability.euclidSteps (Nat.totient n) e

theorem attackStep2Steps_def (n e : ℕ) :
    attackStep2Steps n e = Computability.euclidSteps (Nat.totient n) e := by rfl

/-- Total Euclidean division steps of the full two-step RSA attack algorithm. -/
def attackTotalSteps (n b e : ℕ) : ℕ :=
  attackStep1Steps n b + attackStep2Steps n e

theorem attackTotalSteps_def (n b e : ℕ) :
    attackTotalSteps n b e = attackStep1Steps n b + attackStep2Steps n e := by rfl

/-- For $1 < e < \varphi(n)$, $\min(e, \varphi(n)) = e$ and the private-key recovery step takes
at most $\frac{2}{\log 2} \log e + 3$ Euclidean division steps. -/
theorem attackStep2Steps_le_log {n e : ℕ} (he1 : 1 < e) (he2 : e < Nat.totient n) :
    min e (Nat.totient n) = e ∧
      (attackStep2Steps n e : ℝ) ≤ 2 / Real.log 2 * Real.log (e : ℝ) + 3 := by
  refine ⟨min_eq_left he2.le, ?_⟩
  rw [attackStep2Steps_def]
  have h := cast_euclidSteps_le_log (Nat.totient n) (by omega : 1 ≤ e)
  linarith [show 2 * Real.log (e : ℝ) / Real.log 2 = 2 / Real.log 2 * Real.log (e : ℝ) by ring]

private lemma list_sum_map_le_length_mul {α : Type*} (l : List α) (f : α → ℕ) {B : ℝ}
    (hB : ∀ x ∈ l, (f x : ℝ) ≤ B) :
    (((l.map f).sum : ℕ) : ℝ) ≤ (l.length : ℝ) * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hx : (f x : ℝ) ≤ B := hB x List.mem_cons_self
    have hxs : (((xs.map f).sum : ℕ) : ℝ) ≤ (xs.length : ℝ) * B :=
      ih (fun y hy ↦ hB y (List.mem_cons_of_mem x hy))
    linarith

private lemma ten_pow_decimalDigitCount_le_ten_mul {m : ℕ} (hm : 0 < m) :
    10 ^ decimalDigitCount m ≤ 10 * m := by
  rw [decimalDigitCount_def]
  exact Nat.base_pow_length_digits_le 10 m (by norm_num) hm.ne'

private lemma rat_den_dvd_of_eq_div {q : ℚ} {a : ℤ} {b : ℕ} (hq : q = (a : ℚ) / (b : ℚ)) :
    q.den ∣ b := by
  rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hb
  · exact dvd_zero q.den
  · have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hqdQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hmulQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) :=
      (div_eq_div_iff hqdQ hbQ).mp (q.num_div_den.trans hq)
    have hmulZ : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hmulQ
    have hdvdZ : (q.den : ℤ) ∣ q.num * (b : ℤ) := ⟨a, by linarith⟩
    have hdvdN : q.den ∣ q.num.natAbs * b := by
      simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvdZ
    exact q.reduced.symm.dvd_of_dvd_mul_left hdvdN

private lemma isRSAModulus_den_bounds {n p q : ℕ} (hRSA : IsRSAModulus n p q) :
    5 ≤ q ∧ 15 ≤ n ∧ Odd n ∧
      pointRatioDen (rsaPoint4 n) = (n - 1) / 2 ∧
      7 ≤ pointRatioDen (rsaPoint4 n) ∧
      n = 2 * pointRatioDen (rsaPoint4 n) + 1 ∧
      n ≤ (pointRatioNum (rsaPoint3 p q) + pointRatioDen (rsaPoint3 p q)) ^ 2 := by
  have hP3 := (pointRatio_rsaPoint3_of_isRSAModulus hRSA).2.2
  rw [isRSAModulus_iff] at hRSA
  rcases hRSA with ⟨hp, hq, hp2, hpq, hn_eq⟩
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hq5 : 5 ≤ q := by rcases hq_odd with ⟨m, hm⟩; omega
  have hn15 : 15 ≤ n := by nlinarith
  have hn_odd : Odd n := hn_eq ▸ (hp.odd_of_ne_two (by omega)).mul hq_odd
  obtain ⟨_, hden, _⟩ := pointRatio_rsaPoint4_of_odd (by omega) hn_odd
  refine ⟨hq5, hn15, hn_odd, hden, by omega, ?_, ?_⟩
  · rw [hden]; rcases hn_odd with ⟨m, rfl⟩; omega
  · rw [hP3, hn_eq]; nlinarith

private lemma perturbedRatio_den_le_pow {n p q i b : ℕ} (hRSA : IsRSAModulus n p q)
    (hi1 : 1 ≤ i) (hib : i ≤ b) :
    (pointRatio (rsaPoint4 n) + attackDelta n i).den ≤
      pointRatioDen (rsaPoint4 n) ^ 5 * (b + 2) ^ 4 := by
  obtain ⟨_, hn15, hn_odd, _, hαj4_ge, hn_two, _⟩ := isRSAModulus_den_bounds hRSA
  set αj4 := pointRatioDen (rsaPoint4 n)
  set E := decimalDigitCount n / 2 + 1 + decimalDigitCount i
  have hξ_eq :
      pointRatio (rsaPoint4 n) + attackDelta n i =
        (((αj4 * 10 ^ E + (1 + αj4) * i : ℕ) : ℤ) : ℚ) / ((αj4 * 10 ^ E : ℕ) : ℚ) := by
    rw [← attackPerturbedRatio_apply, attackPerturbedRatio_eq_one_add_of_odd (by omega) hn_odd i]
    change 1 + (1 + (αj4 : ℚ)) / (αj4 : ℚ) * ((i : ℚ) / (10 : ℚ) ^ E) =
      (((αj4 * 10 ^ E + (1 + αj4) * i : ℕ) : ℤ) : ℚ) / ((αj4 * 10 ^ E : ℕ) : ℚ)
    have hαne : (αj4 : ℚ) ≠ 0 := by positivity
    have h10ne : ((10 : ℚ) ^ E) ≠ 0 := by positivity
    push_cast; field_simp
  have hden_le : (pointRatio (rsaPoint4 n) + attackDelta n i).den ≤ αj4 * 10 ^ E :=
    Nat.le_of_dvd (by positivity) (rat_den_dvd_of_eq_div hξ_eq)
  have hk_pow : 10 ^ (decimalDigitCount n / 2) ≤ αj4 ^ 2 := by
    have h10k : 10 ^ decimalDigitCount n ≤ 10 * n :=
      ten_pow_decimalDigitCount_le_ten_mul (by omega)
    have hsq : (10 ^ (decimalDigitCount n / 2)) ^ 2 ≤ 10 ^ decimalDigitCount n := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hα2 : 49 ≤ αj4 ^ 2 := by nlinarith
    have h10n : 10 * n ≤ (αj4 ^ 2) ^ 2 := by rw [hn_two]; nlinarith
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (le_trans hsq (le_trans h10k h10n))
  have hk1_pow : 10 ^ (decimalDigitCount n / 2 + 1) ≤ αj4 ^ 4 := by
    have h10_le : 10 ≤ αj4 ^ 2 := by nlinarith
    calc
      10 ^ (decimalDigitCount n / 2 + 1) = 10 ^ (decimalDigitCount n / 2) * 10 := pow_succ _ _
      _ ≤ αj4 ^ 2 * αj4 ^ 2 := Nat.mul_le_mul hk_pow h10_le
      _ = αj4 ^ 4 := by ring
  have hi_pow : 10 ^ decimalDigitCount i ≤ (b + 2) ^ 4 := by
    have h10i : 10 ^ decimalDigitCount i ≤ 10 * i := ten_pow_decimalDigitCount_le_ten_mul hi1
    have hb2_ge : 9 ≤ (b + 2) ^ 2 := by nlinarith
    have hb10 : 10 * b ≤ (b + 2) ^ 2 * (b + 2) ^ 2 := by nlinarith
    have h10b : 10 * b ≤ (b + 2) ^ 4 := by
      linarith [show (b + 2) ^ 2 * (b + 2) ^ 2 = (b + 2) ^ 4 by ring]
    exact le_trans h10i (le_trans (Nat.mul_le_mul_left 10 hib) h10b)
  calc
    (pointRatio (rsaPoint4 n) + attackDelta n i).den ≤ αj4 * 10 ^ E := hden_le
    _ = αj4 * (10 ^ (decimalDigitCount n / 2 + 1) * 10 ^ decimalDigitCount i) := by rw [← pow_add]
    _ ≤ αj4 * (αj4 ^ 4 * (b + 2) ^ 4) :=
        Nat.mul_le_mul_left αj4 (Nat.mul_le_mul hk1_pow hi_pow)
    _ = αj4 ^ 5 * (b + 2) ^ 4 := by ring

/-- Unconditional Euclidean complexity bound for all ordered RSA moduli $n = pq$, search bounds
$1 \le b$, and public exponents $1 < e < \varphi(n)$: with universal constant
$C = 102 / (\log 2)^2 > 0$,
$\mathrm{attackTotalSteps}(n, b, e) \le C \cdot b \cdot
(\log \alpha_{j4} + \log(b + 2)) \cdot \log(\alpha_{i3} + \alpha_{j3})$. -/
theorem attackTotalSteps_le_unconditional {n p q b e : ℕ}
    (hRSA : IsRSAModulus n p q) (hb : 1 ≤ b) (he1 : 1 < e) (he2 : e < Nat.totient n) :
    0 < (102 / Real.log 2 ^ 2 : ℝ) ∧
      (attackTotalSteps n b e : ℝ) ≤
        (102 / Real.log 2 ^ 2) * (b : ℝ) *
          (Real.log (pointRatioDen (rsaPoint4 n) : ℝ) + Real.log ((b + 2 : ℕ) : ℝ)) *
          Real.log ((pointRatioNum (rsaPoint3 p q) + pointRatioDen (rsaPoint3 p q) : ℕ) : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨by positivity, ?_⟩
  obtain ⟨hq5, hn15, _, _, hαj4_ge, _, hn_sqN⟩ := isRSAModulus_den_bounds hRSA
  set αj4 := pointRatioDen (rsaPoint4 n)
  set S3 := pointRatioNum (rsaPoint3 p q) + pointRatioDen (rsaPoint3 p q)
  have hS3_eq : S3 = q := (pointRatio_rsaPoint3_of_isRSAModulus hRSA).2.2
  have hlog2_le_α : Real.log 2 ≤ Real.log (αj4 : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ αj4 by omega))
  have hlog2_le_S3 : Real.log 2 ≤ Real.log (S3 : ℝ) := by
    rw [hS3_eq]; exact Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ q by omega))
  have hlogb_nonneg : 0 ≤ Real.log ((b + 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ b + 2 by omega))
  have hlog_n : Real.log (n : ℝ) ≤ 2 * Real.log (S3 : ℝ) := by
    have h := Real.log_le_log (by positivity) (show (n : ℝ) ≤ (S3 : ℝ) ^ 2 by exact_mod_cast hn_sqN)
    rwa [Real.log_pow, Nat.cast_two] at h
  have hiter : ∀ i ∈ Finset.Icc 1 b,
      (attackIterSteps n i : ℝ) ≤
        (96 / Real.log 2 ^ 2) *
          (Real.log (αj4 : ℝ) + Real.log ((b + 2 : ℕ) : ℝ)) * Real.log (S3 : ℝ) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [attackIterSteps_def]
    split_ifs with hδ
    · set ξ := pointRatio (rsaPoint4 n) + attackDelta n i
      have hP4_pos : 0 < pointRatio (rsaPoint4 n) := by
        simp only [pointRatio_apply, rsaPoint4_fst, rsaPoint4_snd]
        refine div_pos (by positivity) ?_
        have hnQ : (15 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn15
        push_cast; nlinarith
      have hlen : (ratConvergents ξ).length = Computability.euclidSteps ξ.num.natAbs ξ.den :=
        length_ratConvergents_eq_euclidSteps (add_pos hP4_pos hδ)
      have hgcd_bound : ∀ c ∈ ratConvergents ξ,
          (Computability.euclidSteps n (candidateSum c) : ℝ) ≤
            7 / Real.log 2 * Real.log (S3 : ℝ) := by
        intro c _
        have hmin_pos : 1 ≤ min n (candidateSum c) := le_min (by omega) (candidateSum_pos c)
        have hlog_min : Real.log ((min n (candidateSum c) : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast Nat.min_le_left _ _)
        have hstep := cast_euclidSteps_le_log_min (by omega : 1 ≤ n) (candidateSum_pos c)
        have h3 : (3 : ℝ) ≤ 3 / Real.log 2 * Real.log (S3 : ℝ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
        have h2 : 2 * Real.log ((min n (candidateSum c) : ℕ) : ℝ) / Real.log 2 ≤
            4 / Real.log 2 * Real.log (S3 : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlog2]; linarith
        linarith [show 3 / Real.log 2 * Real.log (S3 : ℝ) + 4 / Real.log 2 * Real.log (S3 : ℝ) =
            7 / Real.log 2 * Real.log (S3 : ℝ) by ring]
      have hsum_le :
          ((((ratConvergents ξ).map
            (fun c ↦ Computability.euclidSteps n (candidateSum c))).sum : ℕ) : ℝ) ≤
            (Computability.euclidSteps ξ.num.natAbs ξ.den : ℝ) *
              (7 / Real.log 2 * Real.log (S3 : ℝ)) := by
        rw [← hlen]; exact list_sum_map_le_length_mul (ratConvergents ξ) _ hgcd_bound
      have h1_le_S3 : (1 : ℝ) ≤ 1 / Real.log 2 * Real.log (S3 : ℝ) := by
        rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlog2_le_S3
      have htot_iter :
          ((Computability.euclidSteps ξ.num.natAbs ξ.den +
              ((ratConvergents ξ).map
                (fun c ↦ Computability.euclidSteps n (candidateSum c))).sum : ℕ) : ℝ) ≤
            (Computability.euclidSteps ξ.num.natAbs ξ.den : ℝ) *
              (8 / Real.log 2 * Real.log (S3 : ℝ)) := by
        rw [Nat.cast_add]
        have hL1 : (Computability.euclidSteps ξ.num.natAbs ξ.den : ℝ) ≤
            (Computability.euclidSteps ξ.num.natAbs ξ.den : ℝ) *
              (1 / Real.log 2 * Real.log (S3 : ℝ)) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) h1_le_S3
        linarith [show (Computability.euclidSteps ξ.num.natAbs ξ.den : ℝ) *
              (1 / Real.log 2 * Real.log (S3 : ℝ)) +
            (Computability.euclidSteps ξ.num.natAbs ξ.den : ℝ) *
              (7 / Real.log 2 * Real.log (S3 : ℝ)) =
            (Computability.euclidSteps ξ.num.natAbs ξ.den : ℝ) *
              (8 / Real.log 2 * Real.log (S3 : ℝ)) by ring]
      have hden_pow : (ξ.den : ℝ) ≤ (αj4 : ℝ) ^ 5 * ((b + 2 : ℕ) : ℝ) ^ 4 := by
        exact_mod_cast perturbedRatio_den_le_pow hRSA hi.1 hi.2
      have hlog_den : Real.log (ξ.den : ℝ) ≤
          5 * Real.log (αj4 : ℝ) + 4 * Real.log ((b + 2 : ℕ) : ℝ) := by
        have h1 := Real.log_le_log (by exact_mod_cast ξ.pos) hden_pow
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
        simpa using h1
      have hL_bound :
          (Computability.euclidSteps ξ.num.natAbs ξ.den : ℝ) ≤
            12 / Real.log 2 * (Real.log (αj4 : ℝ) + Real.log ((b + 2 : ℕ) : ℝ)) := by
        have hstepL := cast_euclidSteps_le_log ξ.num.natAbs ξ.pos
        have htmp : 2 * Real.log (ξ.den : ℝ) + 2 * Real.log 2 ≤
            12 * (Real.log (αj4 : ℝ) + Real.log ((b + 2 : ℕ) : ℝ)) := by linarith
        have h2' : 2 * Real.log (ξ.den : ℝ) / Real.log 2 + 2 =
            (2 * Real.log (ξ.den : ℝ) + 2 * Real.log 2) / Real.log 2 := by field_simp
        have hdiv_le : 2 * Real.log (ξ.den : ℝ) / Real.log 2 + 2 ≤
            12 / Real.log 2 * (Real.log (αj4 : ℝ) + Real.log ((b + 2 : ℕ) : ℝ)) := by
          rw [div_mul_eq_mul_div, h2']; exact div_le_div_of_nonneg_right htmp hlog2.le
        linarith
      have hS3_nonneg : 0 ≤ 8 / Real.log 2 * Real.log (S3 : ℝ) := by positivity
      calc
        ((Computability.euclidSteps ξ.num.natAbs ξ.den +
            ((ratConvergents ξ).map
              (fun c ↦ Computability.euclidSteps n (candidateSum c))).sum : ℕ) : ℝ)
            ≤ (Computability.euclidSteps ξ.num.natAbs ξ.den : ℝ) *
                (8 / Real.log 2 * Real.log (S3 : ℝ)) :=
          htot_iter
        _ ≤ (12 / Real.log 2 * (Real.log (αj4 : ℝ) + Real.log ((b + 2 : ℕ) : ℝ))) *
              (8 / Real.log 2 * Real.log (S3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hL_bound hS3_nonneg
        _ = (96 / Real.log 2 ^ 2) *
              (Real.log (αj4 : ℝ) + Real.log ((b + 2 : ℕ) : ℝ)) * Real.log (S3 : ℝ) := by ring
    · rw [Nat.cast_zero]
      have hα_pos : 0 < Real.log (αj4 : ℝ) := lt_of_lt_of_le hlog2 hlog2_le_α
      have hS_pos : 0 < Real.log (S3 : ℝ) := lt_of_lt_of_le hlog2 hlog2_le_S3
      positivity
  have hstep1_bound :
      (attackStep1Steps n b : ℝ) ≤
        (96 / Real.log 2 ^ 2) * (b : ℝ) *
          (Real.log (αj4 : ℝ) + Real.log ((b + 2 : ℕ) : ℝ)) * Real.log (S3 : ℝ) := by
    rw [attackStep1Steps_def, Nat.cast_sum]
    have hsum := Finset.sum_le_card_nsmul (Finset.Icc 1 b) (fun i ↦ (attackIterSteps n i : ℝ))
      ((96 / Real.log 2 ^ 2) *
        (Real.log (αj4 : ℝ) + Real.log ((b + 2 : ℕ) : ℝ)) * Real.log (S3 : ℝ)) hiter
    rw [Nat.card_Icc, show b + 1 - 1 = b by omega, nsmul_eq_mul] at hsum
    linarith [show (b : ℝ) * ((96 / Real.log 2 ^ 2) *
        (Real.log (αj4 : ℝ) + Real.log ((b + 2 : ℕ) : ℝ)) * Real.log (S3 : ℝ)) =
        (96 / Real.log 2 ^ 2) * (b : ℝ) *
          (Real.log (αj4 : ℝ) + Real.log ((b + 2 : ℕ) : ℝ)) * Real.log (S3 : ℝ) by ring]
  have hstep2_bound :
      (attackStep2Steps n e : ℝ) ≤
        (6 / Real.log 2 ^ 2) * (b : ℝ) *
          (Real.log (αj4 : ℝ) + Real.log ((b + 2 : ℕ) : ℝ)) * Real.log (S3 : ℝ) := by
    have hs2 := cast_euclidSteps_le_log (Nat.totient n) (by omega : 1 ≤ e)
    have he_le_n : (e : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans he2.le (Nat.totient_le n)
    have hlog_e : Real.log (e : ℝ) ≤ 2 * Real.log (S3 : ℝ) :=
      le_trans (Real.log_le_log (by positivity) he_le_n) hlog_n
    have hs2_S3 : (attackStep2Steps n e : ℝ) ≤ 6 / Real.log 2 * Real.log (S3 : ℝ) := by
      rw [attackStep2Steps_def]
      have h1 : 2 * Real.log (e : ℝ) / Real.log 2 ≤ 4 / Real.log 2 * Real.log (S3 : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlog2]; linarith
      have h2 : (2 : ℝ) ≤ 2 / Real.log 2 * Real.log (S3 : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
      linarith [show 4 / Real.log 2 * Real.log (S3 : ℝ) + 2 / Real.log 2 * Real.log (S3 : ℝ) =
          6 / Real.log 2 * Real.log (S3 : ℝ) by ring]
    have hfactor_ge :
        1 ≤ (1 / Real.log 2) * (b : ℝ) * (Real.log (αj4 : ℝ) + Real.log ((b + 2 : ℕ) : ℝ)) := by
      have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      have hdiv_ge : 1 ≤ (Real.log (αj4 : ℝ) + Real.log ((b + 2 : ℕ) : ℝ)) / Real.log 2 :=
        (one_le_div hlog2).mpr (by linarith)
      have hprod := one_le_mul_of_one_le_of_one_le hbR hdiv_ge
      linarith [show (b : ℝ) *
          ((Real.log (αj4 : ℝ) + Real.log ((b + 2 : ℕ) : ℝ)) / Real.log 2) =
          (1 / Real.log 2) * (b : ℝ) * (Real.log (αj4 : ℝ) + Real.log ((b + 2 : ℕ) : ℝ)) by ring]
    have h6_nonneg : 0 ≤ 6 / Real.log 2 * Real.log (S3 : ℝ) := by
      have : 0 < Real.log (S3 : ℝ) := lt_of_lt_of_le hlog2 hlog2_le_S3
      positivity
    calc
      (attackStep2Steps n e : ℝ) ≤ 6 / Real.log 2 * Real.log (S3 : ℝ) := hs2_S3
      _ ≤ (6 / Real.log 2 * Real.log (S3 : ℝ)) *
            ((1 / Real.log 2) * (b : ℝ) *
              (Real.log (αj4 : ℝ) + Real.log ((b + 2 : ℕ) : ℝ))) :=
        le_mul_of_one_le_right h6_nonneg hfactor_ge
      _ = (6 / Real.log 2 ^ 2) * (b : ℝ) *
            (Real.log (αj4 : ℝ) + Real.log ((b + 2 : ℕ) : ℝ)) * Real.log (S3 : ℝ) := by ring
  rw [attackTotalSteps_def, Nat.cast_add]
  linarith [show
      (96 / Real.log 2 ^ 2) * (b : ℝ) *
          (Real.log (αj4 : ℝ) + Real.log ((b + 2 : ℕ) : ℝ)) * Real.log (S3 : ℝ) +
        (6 / Real.log 2 ^ 2) * (b : ℝ) *
          (Real.log (αj4 : ℝ) + Real.log ((b + 2 : ℕ) : ℝ)) * Real.log (S3 : ℝ) =
        (102 / Real.log 2 ^ 2) * (b : ℝ) *
          (Real.log (αj4 : ℝ) + Real.log ((b + 2 : ℕ) : ℝ)) * Real.log (S3 : ℝ) by ring]

/-- In every polynomial search regime $1 \le b \le \alpha_{j4}^M$ ($M \in \mathbb{N}$), there is
an explicit constant $C_M = \frac{102 (M + 2)}{(\log 2)^2} > 0$ such that
$\mathrm{attackTotalSteps}(n, b, e) \le C_M \cdot b \cdot \log \alpha_{j4} \cdot
\log(\alpha_{i3} + \alpha_{j3})$. -/
theorem attackTotalSteps_le_of_poly_bound (M : ℕ) :
    ∃ C > 0, ∀ {n p q b e : ℕ},
      IsRSAModulus n p q → 1 ≤ b → b ≤ pointRatioDen (rsaPoint4 n) ^ M →
      1 < e → e < Nat.totient n →
      (attackTotalSteps n b e : ℝ) ≤
        C * (b : ℝ) * Real.log (pointRatioDen (rsaPoint4 n) : ℝ) *
          Real.log ((pointRatioNum (rsaPoint3 p q) + pointRatioDen (rsaPoint3 p q) : ℕ) : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(102 / Real.log 2 ^ 2) * ((M : ℝ) + 2), by positivity, ?_⟩
  intro n p q b e hRSA hb hbM he1 he2
  have huncond := (attackTotalSteps_le_unconditional hRSA hb he1 he2).2
  obtain ⟨hq5, _, _, _, hαj4_ge, _, _⟩ := isRSAModulus_den_bounds hRSA
  set αj4 := pointRatioDen (rsaPoint4 n)
  have hαM_pos : 1 ≤ αj4 ^ M := Nat.one_le_pow M αj4 (by omega)
  have hb2_le : b + 2 ≤ αj4 ^ (M + 1) := by rw [pow_succ, mul_comm]; nlinarith
  have hlog_b2 : Real.log ((b + 2 : ℕ) : ℝ) ≤ ((M : ℝ) + 1) * Real.log (αj4 : ℝ) := by
    have hb2_pos : (0 : ℝ) < ((b + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb2_pow : ((b + 2 : ℕ) : ℝ) ≤ (αj4 : ℝ) ^ (M + 1) := by
      simpa only [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hb2_le
    have h := Real.log_le_log hb2_pos hb2_pow
    rw [Real.log_pow] at h
    simpa [Nat.cast_add, Nat.cast_one] using h
  set S3 := pointRatioNum (rsaPoint3 p q) + pointRatioDen (rsaPoint3 p q)
  have hS3_ge : 5 ≤ S3 := by
    dsimp [S3]; rw [(pointRatio_rsaPoint3_of_isRSAModulus hRSA).2.2]; exact hq5
  have hlogS3_nonneg : 0 ≤ Real.log (S3 : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ S3 by omega))
  have hcoeff_nonneg : 0 ≤ (102 / Real.log 2 ^ 2) * (b : ℝ) := by positivity
  have hsum_log : Real.log (αj4 : ℝ) + Real.log ((b + 2 : ℕ) : ℝ) ≤
      ((M : ℝ) + 2) * Real.log (αj4 : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum_log hcoeff_nonneg) hlogS3_nonneg
  calc
    (attackTotalSteps n b e : ℝ)
        ≤ (102 / Real.log 2 ^ 2) * (b : ℝ) *
            (Real.log (αj4 : ℝ) + Real.log ((b + 2 : ℕ) : ℝ)) * Real.log (S3 : ℝ) := huncond
    _ ≤ (102 / Real.log 2 ^ 2) * (b : ℝ) *
            (((M : ℝ) + 2) * Real.log (αj4 : ℝ)) * Real.log (S3 : ℝ) := hmul
    _ = ((102 / Real.log 2 ^ 2) * ((M : ℝ) + 2)) * (b : ℝ) *
          Real.log (αj4 : ℝ) * Real.log (S3 : ℝ) := by ring

/-- Asymptotic `IsBigO` complexity bound over all valid polynomial-regime inputs
$(n, p, q, b, e)$ with $100 \le b \le \alpha_{j4}^M$ and $1 < e < \varphi(n)$, together with
intended-domain non-vacuity for $1 \le M$. -/
theorem attackTotalSteps_isBigO_poly_bound (M : ℕ) :
    let Dom := {x : ℕ × ℕ × ℕ × ℕ × ℕ //
      IsRSAModulus x.1 x.2.1 x.2.2.1 ∧ 100 ≤ x.2.2.2.1 ∧
        x.2.2.2.1 ≤ pointRatioDen (rsaPoint4 x.1) ^ M ∧
        1 < x.2.2.2.2 ∧ x.2.2.2.2 < Nat.totient x.1}
    (1 ≤ M → Nonempty Dom) ∧
      Asymptotics.IsBigO (⊤ : Filter Dom)
        (fun x : Dom ↦ (attackTotalSteps x.val.1 x.val.2.2.2.1 x.val.2.2.2.2 : ℝ))
        (fun x : Dom ↦
          (x.val.2.2.2.1 : ℝ) * Real.log (pointRatioDen (rsaPoint4 x.val.1) : ℝ) *
            Real.log ((pointRatioNum (rsaPoint3 x.val.2.1 x.val.2.2.1) +
              pointRatioDen (rsaPoint3 x.val.2.1 x.val.2.2.1) : ℕ) : ℝ)) := by
  intro Dom
  refine ⟨fun hM ↦ ?_, ?_⟩
  · refine ⟨⟨(14893, 53, 281, 100, 3), isRSAModulus_14893, le_rfl, ?_, by decide, ?_⟩⟩
    · have hden : pointRatioDen (rsaPoint4 14893) = 7446 :=
        (pointRatio_rsaPoint4_of_odd (by norm_num) ⟨7446, by norm_num⟩).2.1
      rw [hden]
      exact le_trans (by norm_num : 100 ≤ 7446 ^ 1) (Nat.pow_le_pow_right (by norm_num) hM)
    · rw [example_14893_benchmark.2.2.2.2]; norm_num
  · obtain ⟨C, _, hC⟩ := attackTotalSteps_le_of_poly_bound M
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, Filter.Eventually.of_forall fun x ↦ ?_⟩
    rcases x with ⟨⟨n, p, q, b, e⟩, hRSA, hb100, hbM, he1, he2⟩
    dsimp only at hRSA hb100 hbM he1 he2 ⊢
    have hbound := hC hRSA (by omega) hbM he1 he2
    obtain ⟨hq5, _, _, _, hαj4_ge, _, _⟩ := isRSAModulus_den_bounds hRSA
    have hS3_ge : 1 ≤ pointRatioNum (rsaPoint3 p q) + pointRatioDen (rsaPoint3 p q) := by
      rw [(pointRatio_rsaPoint3_of_isRSAModulus hRSA).2.2]; omega
    have hrhs_nonneg :
        0 ≤ (b : ℝ) * Real.log (pointRatioDen (rsaPoint4 n) : ℝ) *
          Real.log ((pointRatioNum (rsaPoint3 p q) + pointRatioDen (rsaPoint3 p q) : ℕ) : ℝ) :=
      mul_nonneg
        (mul_nonneg (Nat.cast_nonneg b)
          (Real.log_nonneg (by exact_mod_cast (show 1 ≤ pointRatioDen (rsaPoint4 n) by omega))))
        (Real.log_nonneg (by exact_mod_cast hS3_ge))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nonneg]
    linarith

/-! ### Unbounded convergent-count counterexample for fixed modulus and growing $b = 10^y$ -/

/-- For the smallest ordered RSA modulus $n = 15 = 3 \times 5$, the candidate perturbation
$\delta(15, i)$ is strictly negative at every loop index $i \in \mathbb{N}$. -/
theorem attackDelta_15_neg (i : ℕ) : attackDelta 15 i < 0 := by
  have hden15 : pointRatioDen (rsaPoint4 15) = 7 :=
    (pointRatio_rsaPoint4_of_odd (by norm_num) ⟨7, by norm_num⟩).2.1
  have hdig15 : decimalDigitCount 15 = 2 :=
    (decimalDigitCount_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hi_lt : i < 10 ^ decimalDigitCount i := by
    rw [decimalDigitCount_def]
    exact (Nat.digits_length_le_iff (by norm_num) i).mp le_rfl
  have hpow : 8 * i < 10 ^ (2 / 2 + 1 + decimalDigitCount i) := by
    rw [show 2 / 2 + 1 + decimalDigitCount i = decimalDigitCount i + 2 by omega, pow_add]
    omega
  have hpowQ : 8 * (i : ℚ) < (10 : ℚ) ^ (2 / 2 + 1 + decimalDigitCount i) := by
    exact_mod_cast hpow
  rw [attackDelta_def, hden15, hdig15]
  push_cast
  have hdiv_lt : 8 * (i : ℚ) / (10 : ℚ) ^ (2 / 2 + 1 + decimalDigitCount i) < 1 :=
    (div_lt_one (by positivity)).mpr hpowQ
  have hrew :
      (1 + (7 : ℚ)) / (7 : ℚ) * ((i : ℚ) / (10 : ℚ) ^ (2 / 2 + 1 + decimalDigitCount i)) -
        1 / (7 : ℚ) =
        (8 * (i : ℚ) / (10 : ℚ) ^ (2 / 2 + 1 + decimalDigitCount i) - 1) / 7 := by ring
  rw [hrew]
  exact div_neg_of_neg_of_pos (by linarith) (by norm_num)

private lemma coe_rat_convs_eq (r : ℚ) (m : ℕ) :
    (((GenContFract.of r).convs m : ℚ) : ℝ) = (GenContFract.of (r : ℝ)).convs m := by
  induction m generalizing r with
  | zero => simp [GenContFract.zeroth_conv_eq_h, GenContFract.of_h_eq_floor]
  | succ m ih =>
    rw [GenContFract.convs_succ, GenContFract.convs_succ]
    push_cast
    rw [ih (Int.fract r)⁻¹, Rat.cast_inv, Rat.cast_fract, Rat.floor_cast]

private lemma sqrt_two_bounds : (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (3 / 2 : ℝ) := by
  exact ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma of_s_one_add_sqrt_two (n : ℕ) :
    (GenContFract.of (1 + Real.sqrt 2 : ℝ)).s.get? n =
      some (⟨1, 2⟩ : GenContFract.Pair ℝ) := by
  set α : ℝ := 1 + Real.sqrt 2
  obtain ⟨hs1, hs2⟩ := sqrt_two_bounds
  have hfloor : ⌊α⌋ = 2 := Int.floor_eq_iff.mpr
    ⟨by push_cast; dsimp [α]; linarith, by push_cast; dsimp [α]; linarith⟩
  have hfract : Int.fract α = Real.sqrt 2 - 1 := by
    rw [Int.fract, hfloor]; push_cast; dsimp [α]; ring
  have hfr_ne : Int.fract α ≠ 0 := by rw [hfract]; linarith
  have hinv : (Int.fract α)⁻¹ = α := by
    rw [hfract]; refine inv_eq_of_mul_eq_one_right ?_
    dsimp [α]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  induction n with
  | zero =>
    have hh := GenContFract.of_s_head hfr_ne
    rw [hinv, hfloor] at hh
    simpa [Stream'.Seq.head] using hh
  | succ k ih =>
    rw [GenContFract.of_s_succ (v := α), hinv]; exact ih

private lemma infinite_rat_legendre_xi :
    let ξ : ℝ := 1 + (1399 + Real.sqrt 2)⁻¹
    {q : ℚ | |ξ - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2)}.Infinite := by
  intro ξ
  obtain ⟨hs1, hs2⟩ := sqrt_two_bounds
  set β : ℝ := 1399 + Real.sqrt 2
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hfloor_ξ : ⌊ξ⌋ = 1 := by
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;> push_cast <;> dsimp [ξ]
    · linarith [inv_pos.mpr hβ_pos]
    · linarith [inv_lt_one_of_one_lt₀ (show 1 < β by dsimp [β]; linarith)]
  have hfract_ξ : Int.fract ξ = β⁻¹ := by
    rw [Int.fract, hfloor_ξ]; push_cast; dsimp [ξ]; ring
  have hfloor_β : ⌊β⌋ = 1400 := Int.floor_eq_iff.mpr
    ⟨by push_cast; dsimp [β]; linarith, by push_cast; dsimp [β]; linarith⟩
  have hfract_β : Int.fract β = Real.sqrt 2 - 1 := by
    rw [Int.fract, hfloor_β]; push_cast; dsimp [β]; ring
  have hinv_β : (Int.fract β)⁻¹ = 1 + Real.sqrt 2 := by
    rw [hfract_β]; refine inv_eq_of_mul_eq_one_right ?_
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hs_ξ : ∀ n : ℕ,
      (GenContFract.of ξ).s.get? (n + 2) = some (⟨1, 2⟩ : GenContFract.Pair ℝ) := by
    intro n
    rw [GenContFract.of_s_succ (v := ξ) (n + 1), hfract_ξ, inv_inv,
      GenContFract.of_s_succ (v := β) n, hinv_β]
    exact of_s_one_add_sqrt_two n
  have hξ_irr : Irrational ξ := by
    rintro ⟨q, hq_eq⟩
    have hβ_eq : (1399 : ℝ) + Real.sqrt 2 = ((q : ℝ) - 1)⁻¹ := by
      have h1 : β⁻¹ = (q : ℝ) - 1 := by dsimp [ξ] at hq_eq; linarith
      simpa [β] using (inv_inv β).symm.trans (congr_arg Inv.inv h1)
    have hs2_rat : (((q - 1)⁻¹ - 1399 : ℚ) : ℝ) = Real.sqrt 2 := by push_cast; linarith
    exact irrational_sqrt_two ⟨(q - 1)⁻¹ - 1399, hs2_rat⟩
  have hleg_at : ∀ n : ℕ,
      |ξ - (ξ.convergent (n + 2) : ℝ)| < 1 / (2 * ((ξ.convergent (n + 2)).den : ℝ) ^ 2) := by
    intro n
    have hrec := GenContFract.dens_recurrence (hs_ξ n) rfl rfl
    dsimp only at hrec
    rw [← Real.den_convergent ξ (n + 3), ← Real.den_convergent ξ (n + 1),
      ← Real.den_convergent ξ (n + 2)] at hrec
    have hq1_pos : (0 : ℝ) < ((ξ.convergent (n + 1)).den : ℝ) :=
      Nat.cast_pos.mpr (ξ.convergent (n + 1)).pos
    have hq2_pos : (0 : ℝ) < ((ξ.convergent (n + 2)).den : ℝ) :=
      Nat.cast_pos.mpr (ξ.convergent (n + 2)).pos
    have hdiv_lt :
        1 / (((ξ.convergent (n + 2)).den : ℝ) * ((ξ.convergent (n + 3)).den : ℝ)) <
          1 / (2 * ((ξ.convergent (n + 2)).den : ℝ) ^ 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    exact lt_of_le_of_lt (Real.abs_sub_convergent_le ξ (n + 2)) hdiv_lt
  let S_img : Set ℚ := (fun n : ℕ ↦ ξ.convergent (n + 2)) '' Set.univ
  have hS_inf : S_img.Infinite := by
    intro hfin
    obtain ⟨B, hB⟩ := (hfin.image Rat.den).bddAbove
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      ((Real.tendsto_den_convergent hξ_irr).eventually_gt_atTop B)
    have hle : (ξ.convergent (K + 2)).den ≤ B :=
      hB ⟨ξ.convergent (K + 2), ⟨K, Set.mem_univ K, rfl⟩, rfl⟩
    have hgt : B < (ξ.convergent (K + 2)).den := hK (K + 2) (by omega)
    omega
  refine hS_inf.mono ?_
  rintro q ⟨n, _, rfl⟩
  exact hleg_at n

/-- Counterexample to the unbounded-$b$ reading of the convergent-count bound: for the fixed RSA
modulus $n = 14893 = 53 \times 281$ ($\alpha_{j4} = 7446$), for every threshold $M \in \mathbb{N}$
there exist an exponent $y \ge 2$ and an index $1 \le i \le 10^y$ with $\delta(14893, i) > 0$
such that `ratConvergents (pointRatio (rsaPoint4 14893) + attackDelta 14893 i)` has strictly
more than $M$ convergents. -/
theorem unbounded_convergents_of_fixed_modulus_14893 (M : ℕ) :
    IsRSAModulus 14893 53 281 ∧
      pointRatioDen (rsaPoint4 14893) = 7446 ∧
      ∃ y : ℕ, 2 ≤ y ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ 10 ^ y ∧
        0 < attackDelta 14893 i ∧
        M < (ratConvergents (pointRatio (rsaPoint4 14893) + attackDelta 14893 i)).length := by
  have hden14893 : pointRatioDen (rsaPoint4 14893) = 7446 :=
    (pointRatio_rsaPoint4_of_odd (by norm_num) ⟨7446, by norm_num⟩).2.1
  refine ⟨isRSAModulus_14893, hden14893, ?_⟩
  set ξ : ℝ := 1 + (1399 + Real.sqrt 2)⁻¹
  obtain ⟨S, hS_sub, hS_card⟩ := infinite_rat_legendre_xi.exists_subset_card_eq (M + 1)
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let slack : ℚ → ℝ := fun q ↦ 1 / (2 * (q.den : ℝ) ^ 2) - |ξ - (q : ℝ)|
  have hslack_pos : ∀ q ∈ S, 0 < slack q := by
    intro q hq; have hq' : |ξ - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2) := hS_sub hq
    dsimp [slack]; linarith
  set ε : ℝ := S.inf' hS_ne slack
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hS_ne).mpr hslack_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  set y : ℕ := N + 2
  have hy2 : 2 ≤ y := by omega
  have h10y_gt : 1 / ε < (10 : ℝ) ^ y := by
    have hNy : (N : ℝ) < (2 : ℝ) ^ y := by
      exact_mod_cast (lt_of_lt_of_le (by omega : N < y) Nat.lt_two_pow_self.le)
    have h2_10 : (2 : ℝ) ^ y ≤ (10 : ℝ) ^ y := by gcongr; norm_num
    linarith
  have h1_div_10y_lt : 1 / (10 : ℝ) ^ y < ε := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hε_pos).mp h10y_gt]
  obtain ⟨hs1, hs2⟩ := sqrt_two_bounds
  have hβ_pos : (0 : ℝ) < 1399 + Real.sqrt 2 := by linarith
  set t : ℝ := (7446000 / 7447 : ℝ) / (1399 + Real.sqrt 2)
  have ht_gt : (6 / 10 : ℝ) < t := by dsimp [t]; rw [lt_div_iff₀ hβ_pos]; linarith
  have ht_lt : t < (8 / 10 : ℝ) := by dsimp [t]; rw [div_lt_iff₀ hβ_pos]; linarith
  set i : ℕ := ⌊t * (10 : ℝ) ^ y⌋₊
  have h10_sub : (10 : ℝ) ^ y = 10 * (10 : ℝ) ^ (y - 1) := by
    conv_lhs => rw [show y = (y - 1) + 1 by omega, pow_succ, mul_comm]
  have hi_ge : 6 * 10 ^ (y - 1) ≤ i := by
    refine Nat.le_floor ?_; push_cast
    have hpos : (0 : ℝ) < (10 : ℝ) ^ (y - 1) := by positivity
    nlinarith [ht_gt, h10_sub]
  have hi_lt : i < 8 * 10 ^ (y - 1) := by
    rw [Nat.floor_lt (by positivity)]; push_cast
    have hpos : (0 : ℝ) < (10 : ℝ) ^ (y - 1) := by positivity
    nlinarith [ht_lt, h10_sub]
  have h10_y1_pos : 1 ≤ 10 ^ (y - 1) := Nat.one_le_pow (y - 1) 10 (by norm_num)
  have hi_bounds : 10 ^ (y - 1) ≤ i ∧ i < 10 ^ y := by
    have hpow : 10 ^ y = 10 * 10 ^ (y - 1) := by
      conv_lhs => rw [show y = (y - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  have hdig_i : decimalDigitCount i = y := (decimalDigitCount_eq_iff (by omega)).mpr hi_bounds
  have hdig_n : decimalDigitCount 14893 = 5 :=
    (decimalDigitCount_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hδ_pos : 0 < attackDelta 14893 i := by
    rw [attackDelta_def, hden14893, hdig_n, hdig_i]; push_cast
    have hpow3 : 10 ^ (5 / 2 + 1 + y) = 10000 * 10 ^ (y - 1) := by
      rw [show 5 / 2 + 1 + y = (y - 1) + 4 by omega, pow_add]; ring
    have hi_mulQ : ((10 : ℚ) ^ (5 / 2 + 1 + y)) < 7447 * (i : ℚ) := by
      exact_mod_cast (show 10 ^ (5 / 2 + 1 + y) < 7447 * i by omega)
    have hdiv_gt : (1 : ℚ) < 7447 * (i : ℚ) / (10 : ℚ) ^ (5 / 2 + 1 + y) :=
      (one_lt_div (by positivity)).mpr hi_mulQ
    have hrew :
        (1 + (7446 : ℚ)) / (7446 : ℚ) * ((i : ℚ) / (10 : ℚ) ^ (5 / 2 + 1 + y)) -
          1 / (7446 : ℚ) =
          (7447 * (i : ℚ) / (10 : ℚ) ^ (5 / 2 + 1 + y) - 1) / 7446 := by ring
    rw [hrew]; exact div_pos (by linarith) (by norm_num)
  set r : ℚ := pointRatio (rsaPoint4 14893) + attackDelta 14893 i
  have hr_eq : (r : ℝ) = 1 + (7447 / 7446000 : ℝ) * ((i : ℝ) / (10 : ℝ) ^ y) := by
    have hrQ : r = 1 + (7447 / 7446 : ℚ) * ((i : ℚ) / (10 : ℚ) ^ (3 + y)) := by
      dsimp [r]
      rw [← attackPerturbedRatio_apply,
        attackPerturbedRatio_eq_one_add_of_odd (by norm_num) ⟨7446, by norm_num⟩ i,
        hden14893, hdig_n, hdig_i]
      norm_num
    rw [hrQ]; push_cast; rw [pow_add]; norm_num; ring
  have hξ_t : ξ = 1 + (7447 / 7446000 : ℝ) * t := by dsimp [ξ, t]; rw [div_eq_mul_inv]; ring
  have hr_dist : |(r : ℝ) - ξ| < ε := by
    have hfloor_le : (i : ℝ) ≤ t * (10 : ℝ) ^ y := Nat.floor_le (by positivity)
    have hlt_floor : t * (10 : ℝ) ^ y < (i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow_pos : (0 : ℝ) < (10 : ℝ) ^ y := by positivity
    have hdiff_i : |(i : ℝ) / (10 : ℝ) ^ y - t| ≤ 1 / (10 : ℝ) ^ y := by
      have hdiv_eq : (i : ℝ) / (10 : ℝ) ^ y - t =
          ((i : ℝ) - t * (10 : ℝ) ^ y) / (10 : ℝ) ^ y := by field_simp
      rw [hdiv_eq, abs_div, abs_of_pos hpow_pos]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hpow_pos.le
    have hsub : (r : ℝ) - ξ = (7447 / 7446000 : ℝ) * ((i : ℝ) / (10 : ℝ) ^ y - t) := by
      rw [hr_eq, hξ_t]; ring
    have habs : |(r : ℝ) - ξ| ≤ (7447 / 7446000 : ℝ) * (1 / (10 : ℝ) ^ y) := by
      rw [hsub, abs_mul, abs_of_pos (by norm_num)]
      exact mul_le_mul_of_nonneg_left hdiff_i (by norm_num)
    have hlt1 : (7447 / 7446000 : ℝ) * (1 / (10 : ℝ) ^ y) < 1 / (10 : ℝ) ^ y := by
      have : (0 : ℝ) < 1 / (10 : ℝ) ^ y := by positivity
      nlinarith
    linarith
  have hS_in_convs : S ⊆ (ratConvergents r).toFinset := by
    intro q hq
    rw [List.mem_toFinset, mem_ratConvergents_iff]
    have hslack_ge : ε ≤ slack q := Finset.inf'_le slack hq
    have hq_dist : |(r : ℝ) - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2) := by
      have htri : |(r : ℝ) - (q : ℝ)| ≤ |(r : ℝ) - ξ| + |ξ - (q : ℝ)| :=
        abs_sub_le (r : ℝ) ξ (q : ℝ)
      dsimp [slack] at hslack_ge; linarith
    obtain ⟨m, hm⟩ := Real.exists_convs_eq_rat hq_dist
    rw [← coe_rat_convs_eq r m] at hm
    exact ⟨m, Rat.cast_injective hm⟩
  have hcard_le : M + 1 ≤ (ratConvergents r).length := by
    calc
      M + 1 = S.card := hS_card.symm
      _ ≤ (ratConvergents r).toFinset.card := Finset.card_le_card hS_in_convs
      _ ≤ (ratConvergents r).length := List.toFinset_card_le (ratConvergents r)
  refine ⟨y, hy2, i, by omega, hi_bounds.2.le, hδ_pos, ?_⟩
  change M < (ratConvergents r).length; omega

/-- Existence of an ordered RSA modulus $n = pq$ whose positive-perturbation continued-fraction
convergent count exceeds every fixed threshold as $b = 10^y$ grows. -/
theorem exists_isRSAModulus_unbounded_convergents :
    ∃ n p q : ℕ, IsRSAModulus n p q ∧
      ∀ M : ℕ, ∃ y : ℕ, 2 ≤ y ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ 10 ^ y ∧
        0 < attackDelta n i ∧
        M < (ratConvergents (pointRatio (rsaPoint4 n) + attackDelta n i)).length :=
  ⟨14893, 53, 281, isRSAModulus_14893,
    fun M ↦ (unbounded_convergents_of_fixed_modulus_14893 M).2.2⟩

end Papers.arxiv_2304_03957

end
