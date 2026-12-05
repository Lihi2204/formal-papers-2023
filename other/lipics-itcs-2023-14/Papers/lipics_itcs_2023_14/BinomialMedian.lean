module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Beame and Sajin Koroth, "On
   Disperser／Lifting Properties of the Index and Inner－Product Functions", lipics-itcs-2023-14,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.14. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Median Bounds for the Binomial Distribution

This module formalizes Proposition 2.4 (`proposition_2_4`) from `lipics-itcs-2023-14`, establishing
the Kaas--Buhrman (1980) median inequality: every median `M` of a binomial distribution
`Bin(n, p)` satisfies `⌊n * p⌋₊ ≤ M ≤ ⌈n * p⌉₊`. It also exposes strict `< 1 / 2` tail bounds for
`{m | m < ⌊n * p⌋₊}` and `{m | ⌈n * p⌉₊ < m}` used in Section 3.

## Main definitions

* `binomialCdfLt`: the lower binomial tail polynomial `∑ j < k, C(n, j) p^j (1 - p)^{n - j}`.
* `IsBinomialMedian`: predicate characterizing medians of `Bin(n, p)`.

## Main results

* `binomial_Iio_floor_lt_half`: `Bin(n, p).real {m | m < ⌊n * p⌋₊} < 1 / 2`.
* `binomial_Ioi_ceil_lt_half`: `Bin(n, p).real {m | ⌈n * p⌉₊ < m} < 1 / 2`.
* `exists_isBinomialMedian`: every binomial distribution has a median.
* `proposition_2_4`: every median `M` of `Bin(n, p)` satisfies `⌊n * p⌋₊ ≤ M ∧ M ≤ ⌈n * p⌉₊`.
-/

open MeasureTheory Set Filter
open scoped Topology unitInterval ProbabilityTheory Nat

namespace Papers.lipics_itcs_2023_14

public section

/-- The lower-tail polynomial `∑ j ∈ Finset.range k, C(n, j) * p^j * (1 - p)^(n - j)`
representing `Pr[Bin(n, p) < k]` for `p ∈ [0, 1]`. -/
def binomialCdfLt (n k : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)

/-- A natural number `M` is a median of `Bin(n, p)` when both `Pr[X ≤ M] ≥ 1 / 2` and
`Pr[X ≥ M] ≥ 1 / 2`. -/
def IsBinomialMedian (n : ℕ) (p : I) (M : ℕ) : Prop :=
  (1 / 2 : ℝ) ≤ (ProbabilityTheory.binomial n p).real (Set.Iic M) ∧
    (1 / 2 : ℝ) ≤ (ProbabilityTheory.binomial n p).real (Set.Ici M)

/-- Relation between `Bin(n, p).real {m | m < k}` and `binomialCdfLt n k p`. -/
theorem binomial_real_Iio_eq (n k : ℕ) (p : I) :
    (ProbabilityTheory.binomial n p).real {m : ℕ | m < k} = binomialCdfLt n k (p : ℝ) := by
  have hfin : ({m : ℕ | m < k} : Set ℕ) = ((Finset.range k : Finset ℕ) : Set ℕ) := by
    ext m
    simp
  rw [hfin, ← sum_measureReal_singleton, binomialCdfLt]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ProbabilityTheory.binomial_real_singleton]

/-- At `p = 1` and `k ≤ n`, every term in `binomialCdfLt n k 1` vanishes. -/
theorem binomialCdfLt_self_one {n k : ℕ} (hk : k ≤ n) : binomialCdfLt n k 1 = 0 := by
  rw [binomialCdfLt]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' : j < n := (Finset.mem_range.1 hj).trans_le hk
  have hpos : 0 < n - j := Nat.sub_pos_of_lt hj'
  simp [zero_pow hpos.ne']

private theorem binomialCdfLt_sub_succ (n k : ℕ) (hk : 1 ≤ k) (p : ℝ) :
    binomialCdfLt n k p - binomialCdfLt (n + 1) k p =
      (n.choose (k - 1) : ℝ) * p ^ k * (1 - p) ^ (n + 1 - k) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  rw [binomialCdfLt, binomialCdfLt]
  have h1 : ∑ j ∈ Finset.range (k' + 1),
      ((n + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j) =
      ∑ j ∈ Finset.range (k' + 1), ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j) +
        if j = 0 then 0 else (n.choose (j - 1) : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.choose_succ_succ, Nat.cast_add]
      simp only [Nat.succ_eq_add_one, add_eq_zero, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      ring
  have h2 : ∑ j ∈ Finset.range (k' + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j) =
      (1 - p) * ∑ j ∈ Finset.range (k' + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases le_or_gt j n with hjn | hnj
    · rw [show n + 1 - j = n - j + 1 by omega, pow_succ]
      ring
    · have hc0 : n.choose j = 0 := Nat.choose_eq_zero_of_lt hnj
      simp [hc0]
  have h3 : ∑ j ∈ Finset.range (k' + 1),
      (if j = 0 then (0 : ℝ) else (n.choose (j - 1) : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j)) =
      p * ∑ j ∈ Finset.range k', (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Nat.add_sub_add_right]
    rw [pow_succ]
    ring
  rw [h1, Finset.sum_add_distrib, h2, h3]
  have hsplit : ∑ j ∈ Finset.range (k' + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) =
      (∑ j ∈ Finset.range k', (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)) +
        (n.choose k' : ℝ) * p ^ k' * (1 - p) ^ (n - k') :=
    Finset.sum_range_succ _ _
  rw [hsplit, show n + 1 - (k' + 1) = n - k' by omega]
  ring

private theorem hasDerivAt_one_sub_pow (r : ℕ) (p : ℝ) :
    HasDerivAt (fun t : ℝ => (1 - t) ^ r) (-((r : ℝ) * (1 - p) ^ (r - 1))) p := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1 : ℝ) p := by
    rw [hasDerivAt_iff_tendsto]
    have hzero : ∀ x : ℝ, ‖x - p‖⁻¹ * ‖(1 - x) - (1 - p) - (x - p) • (-1 : ℝ)‖ = 0 := by
      intro x
      have : (1 - x) - (1 - p) - (x - p) • (-1 : ℝ) = 0 := by simp [smul_eq_mul]
      rw [this, norm_zero, mul_zero]
    simp only [hzero]
    exact tendsto_const_nhds
  have hcomp := (hasDerivAt_pow r (1 - p)).comp p h1
  have hfn : ((fun x : ℝ => x ^ r) ∘ fun t : ℝ => 1 - t) = fun t : ℝ => (1 - t) ^ r := rfl
  rw [hfn] at hcomp
  simpa [mul_neg, mul_one] using hcomp

private theorem hasDerivAt_binomial_term {m : ℕ} (hm : 1 ≤ m) (j : ℕ) (hjm : j < m) (p : ℝ) :
    HasDerivAt (fun t => (m.choose j : ℝ) * t ^ j * (1 - t) ^ (m - j))
      ((if j = 0 then (0 : ℝ) else (m * (m - 1).choose (j - 1) : ℝ) * p ^ (j - 1) *
          (1 - p) ^ (m - j)) -
        (m * (m - 1).choose j : ℝ) * p ^ j * (1 - p) ^ (m - 1 - j)) p := by
  have hd1 : HasDerivAt (fun t => t ^ j) (if j = 0 then 0 else (j : ℝ) * p ^ (j - 1)) p := by
    cases j with
    | zero => simpa using hasDerivAt_const p (1 : ℝ)
    | succ j => simpa using hasDerivAt_pow (j + 1) p
  have hd2 : HasDerivAt (fun t => (1 - t) ^ (m - j))
      (-(((m - j : ℕ) : ℝ) * (1 - p) ^ (m - 1 - j))) p := by
    have hpow : m - j - 1 = m - 1 - j := by omega
    rw [← hpow]
    exact hasDerivAt_one_sub_pow (m - j) p
  have hmul := (hd1.const_mul (m.choose j : ℝ)).mul hd2
  have hfn : ((fun y : ℝ => (m.choose j : ℝ) * y ^ j) * fun t : ℝ => (1 - t) ^ (m - j)) =
      fun t : ℝ => (m.choose j : ℝ) * t ^ j * (1 - t) ^ (m - j) := rfl
  rw [hfn] at hmul
  convert hmul using 1
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  have hR : ((m' + 1).choose j * (m' + 1 - j) : ℕ) = (m' + 1) * m'.choose j := by
    rw [mul_comm (m' + 1)]
    exact (Nat.choose_mul_succ_eq m' j).symm
  have hRCast : ((m' + 1).choose j : ℝ) * ((m' + 1 - j : ℕ) : ℝ) =
      ((m' + 1 : ℕ) : ℝ) * (m'.choose j : ℝ) := by
    exact_mod_cast hR
  cases j with
  | zero =>
    simp only [↓reduceIte, pow_zero, mul_zero, zero_mul, zero_sub, Nat.sub_zero, mul_one,
      zero_add, mul_neg]
    rw [Nat.sub_zero] at hRCast
    calc -(((m' + 1 : ℕ) : ℝ) * (m'.choose 0 : ℝ) * (1 - p) ^ m')
        = -((((m' + 1).choose 0 : ℝ) * ((m' + 1 : ℕ) : ℝ)) * (1 - p) ^ m') := by rw [hRCast]
      _ = -(((m' + 1).choose 0 : ℝ) * (((m' + 1 : ℕ) : ℝ) * (1 - p) ^ m')) := by ring
  | succ j =>
    have hL : (m' + 1) * m'.choose j = (m' + 1).choose (j + 1) * (j + 1) :=
      Nat.add_one_mul_choose_eq m' j
    have hLCast : ((m' + 1 : ℕ) : ℝ) * (m'.choose j : ℝ) =
        ((m' + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast hL
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    calc ((m' + 1 : ℕ) : ℝ) * (m'.choose j : ℝ) * p ^ j * (1 - p) ^ (m' + 1 - (j + 1)) -
          ((m' + 1 : ℕ) : ℝ) * (m'.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m' - (j + 1))
        = ((m' + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) * p ^ j *
            (1 - p) ^ (m' + 1 - (j + 1)) -
          ((m' + 1).choose (j + 1) : ℝ) * ((m' + 1 - (j + 1) : ℕ) : ℝ) *
            p ^ (j + 1) * (1 - p) ^ (m' - (j + 1)) := by
          rw [hLCast, ← hRCast]
      _ = ((m' + 1).choose (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) * p ^ j) *
            (1 - p) ^ (m' + 1 - (j + 1)) +
          ((m' + 1).choose (j + 1) : ℝ) * p ^ (j + 1) *
            -(((m' + 1 - (j + 1) : ℕ) : ℝ) * (1 - p) ^ (m' - (j + 1))) := by ring

private theorem hasDerivAt_binomialCdfLt {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (p : ℝ) :
    HasDerivAt (binomialCdfLt m k)
      (-((m * (m - 1).choose (k - 1) : ℝ) * p ^ (k - 1) * (1 - p) ^ (m - k))) p := by
  have hm : 1 ≤ m := hk.trans hkm
  have hsum : HasDerivAt (∑ j ∈ Finset.range k,
      fun t : ℝ => (m.choose j : ℝ) * t ^ j * (1 - t) ^ (m - j))
      (∑ j ∈ Finset.range k,
        ((if j = 0 then (0 : ℝ) else (m * (m - 1).choose (j - 1) : ℝ) * p ^ (j - 1) *
            (1 - p) ^ (m - j)) -
          (m * (m - 1).choose j : ℝ) * p ^ j * (1 - p) ^ (m - 1 - j))) p :=
    HasDerivAt.sum fun j hj =>
      hasDerivAt_binomial_term hm j ((Finset.mem_range.1 hj).trans_le hkm) p
  have hfn : (∑ j ∈ Finset.range k, fun t : ℝ => (m.choose j : ℝ) * t ^ j * (1 - t) ^ (m - j)) =
      binomialCdfLt m k := by
    ext t
    simp [binomialCdfLt]
  rw [hfn] at hsum
  convert hsum using 1
  let f : ℕ → ℝ := fun j => (m * (m - 1).choose j : ℝ) * p ^ j * (1 - p) ^ (m - 1 - j)
  have hterm : ∑ j ∈ Finset.range k,
      ((if j = 0 then (0 : ℝ) else (m * (m - 1).choose (j - 1) : ℝ) * p ^ (j - 1) *
          (1 - p) ^ (m - j)) - f j) =
      ∑ j ∈ Finset.range k, ((if j = 0 then 0 else f (j - 1)) - f j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    cases j with
    | zero => simp [f]
    | succ j =>
      have hpow : m - (j + 1) = m - 1 - j := by omega
      simp [f, hpow]
  rw [hterm]
  clear hterm
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have htel : ∀ r : ℕ, ∑ j ∈ Finset.range (r + 1),
      ((if j = 0 then (0 : ℝ) else f (j - 1)) - f j) = -f r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      simp
      ring
  rw [htel k']
  simp [f, show m - 1 - k' = m - (k' + 1) by omega]

private theorem binomialCdfLt_antitoneOn {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    AntitoneOn (binomialCdfLt n k) (Set.Icc 0 1) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1)
  · intro p _
    exact (hasDerivAt_binomialCdfLt hk hkn p).continuousAt.continuousWithinAt
  · intro p hp
    exact (hasDerivAt_binomialCdfLt hk hkn p).hasDerivWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    have hp0 : 0 ≤ p := hp.1.le
    have hp1 : 0 ≤ 1 - p := sub_nonneg.2 hp.2.le
    have hnonneg : 0 ≤ (n * (n - 1).choose (k - 1) : ℝ) * p ^ (k - 1) * (1 - p) ^ (n - k) := by
      positivity
    linarith

private theorem binomialCdfLt_strictMono_ratio_succ {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    binomialCdfLt n k ((k : ℝ) / n) < binomialCdfLt (n + 1) k ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
  rcases eq_or_lt_of_le hkn with rfl | hklt
  · have hkne : (k : ℝ) ≠ 0 := by positivity
    rw [div_self hkne, binomialCdfLt_self_one le_rfl]
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have h1sub : (0 : ℝ) < 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      rw [sub_pos, div_lt_one hk1]
      exact_mod_cast Nat.lt_succ_self k
    have hterm : (0 : ℝ) <
        (((k + 1).choose 0 : ℝ) * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ 0 *
          (1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1 - 0)) := by
      rw [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
      exact pow_pos h1sub (k + 1)
    rw [binomialCdfLt]
    refine lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun j => ((k + 1).choose j : ℝ) *
          ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ j *
          (1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1 - j))
        (fun j _ => by positivity) (Finset.mem_range.2 hk))
  · let a : ℝ := (k : ℝ) / ((n + 1 : ℕ) : ℝ)
    let b : ℝ := (k : ℝ) / n
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hk hkn)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have ha_eq : a = (k : ℝ) / ((n : ℝ) + 1) := by simp [a]
    have hab : a < b := by
      rw [ha_eq]
      exact div_lt_div_of_pos_left hkpos hn0 (by linarith)
    have ha0 : 0 < a := by rw [ha_eq]; positivity
    have hb1 : b < 1 := by
      dsimp [b]
      rw [div_lt_one hn0]
      exact_mod_cast hklt
    let g : ℝ → ℝ := fun t => t ^ (k - 1) * (1 - t) ^ (n + 1 - k)
    have hcont : ContinuousOn (binomialCdfLt (n + 1) k) (Set.Icc a b) := fun t _ =>
      (hasDerivAt_binomialCdfLt hk (by omega : k ≤ n + 1) t).continuousAt.continuousWithinAt
    have hmvt : ∃ c ∈ Set.Ioo a b,
        -((n + 1) * (n.choose (k - 1) : ℝ) * g c) =
          (binomialCdfLt (n + 1) k b - binomialCdfLt (n + 1) k a) / (b - a) := by
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (binomialCdfLt (n + 1) k)
        (fun t => -(((n + 1 : ℕ) * n.choose (k - 1) : ℝ) * t ^ (k - 1) * (1 - t) ^ (n + 1 - k)))
        hab hcont fun t _ => by
          simpa only [Nat.add_sub_cancel] using hasDerivAt_binomialCdfLt hk (by omega : k ≤ n + 1) t
      refine ⟨c, hc, ?_⟩
      convert hce using 1
      dsimp [g]
      push_cast
      ring
    obtain ⟨c, hc, hce⟩ := hmvt
    have hcb : c < b := hc.2
    have hdiff_ab : binomialCdfLt (n + 1) k a - binomialCdfLt (n + 1) k b =
        (n.choose (k - 1) : ℝ) * b * g c := by
      have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
      have hmul : binomialCdfLt (n + 1) k b - binomialCdfLt (n + 1) k a =
          (b - a) * (-((n + 1) * (n.choose (k - 1) : ℝ) * g c)) := by
        rw [hce, mul_div_cancel₀ _ hba]
      have hnab : ((n : ℝ) + 1) * (b - a) = b := by
        rw [ha_eq]
        dsimp [b]
        field_simp
        ring
      calc binomialCdfLt (n + 1) k a - binomialCdfLt (n + 1) k b
          = (n + 1) * (b - a) * (n.choose (k - 1) : ℝ) * g c := by linarith
        _ = (n.choose (k - 1) : ℝ) * b * g c := by rw [hnab]; ring
    have hsub_n : binomialCdfLt n k b - binomialCdfLt (n + 1) k b =
        (n.choose (k - 1) : ℝ) * b * g b := by
      rw [binomialCdfLt_sub_succ n k hk b]
      dsimp [g]
      have hbk : b ^ k = b ^ (k - 1) * b := by
        conv_lhs => rw [← Nat.sub_add_cancel hk]
        exact pow_succ b (k - 1)
      rw [hbk]
      ring
    suffices hgc : g b < g c by
      have hc_pos : (0 : ℝ) < (n.choose (k - 1) : ℝ) * b := by
        have hch : 0 < n.choose (k - 1) := Nat.choose_pos (by omega)
        have hch' : (0 : ℝ) < n.choose (k - 1) := by exact_mod_cast hch
        have hb0 : 0 < b := ha0.trans hab
        positivity
      linarith [mul_lt_mul_of_pos_left hgc hc_pos]
    let g' : ℝ → ℝ := fun t =>
      if k = 1 then -((n : ℝ) * (1 - t) ^ (n - 1))
      else ((k - 1 : ℝ) * t ^ (k - 2) * (1 - t) ^ (n + 1 - k) -
        (n + 1 - k : ℝ) * t ^ (k - 1) * (1 - t) ^ (n - k))
    have hdg : ∀ t : ℝ, HasDerivAt g (g' t) t := by
      intro t
      by_cases hk1 : k = 1
      · subst hk1
        have hfun : g = fun s => (1 - s) ^ n := by
          ext s
          simp [g]
        rw [hfun]
        simpa [g'] using hasDerivAt_one_sub_pow n t
      · have hd_left : HasDerivAt (fun s => s ^ (k - 1)) ((k - 1 : ℝ) * t ^ (k - 2)) t := by
          have hk2 : k - 1 = (k - 2) + 1 := by omega
          have hpow := hasDerivAt_pow (k - 1) t
          have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub hk, Nat.cast_one]
          have hsub2 : k - 1 - 1 = k - 2 := by omega
          rwa [hcast, hsub2] at hpow
        have hd_right : HasDerivAt (fun s => (1 - s) ^ (n + 1 - k))
            (-((n + 1 - k : ℝ) * (1 - t) ^ (n - k))) t := by
          have hpow := hasDerivAt_one_sub_pow (n + 1 - k) t
          have hsub : n + 1 - k - 1 = n - k := by omega
          have hcast : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 - k := by
            rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
          rwa [hsub, hcast] at hpow
        have hprod := hd_left.mul hd_right
        have hfn : ((fun s : ℝ => s ^ (k - 1)) * fun s : ℝ => (1 - s) ^ (n + 1 - k)) = g := rfl
        rw [hfn] at hprod
        convert hprod using 1
        simp only [g', hk1, ↓reduceIte]
        ring
    have hmvt_g : ∃ d ∈ Set.Ioo c b, g' d = (g b - g c) / (b - c) :=
      exists_hasDerivAt_eq_slope g g' hcb (fun t _ => (hdg t).continuousAt.continuousWithinAt)
        (fun t _ => hdg t)
    obtain ⟨d, hd, hde⟩ := hmvt_g
    have hd_pos : 0 < d := ha0.trans (hc.1.trans hd.1)
    have h1d_pos : 0 < 1 - d := sub_pos.2 (hd.2.trans hb1)
    have hda : a < d := hc.1.trans hd.1
    have hnd : (k : ℝ) - 1 < n * d := by
      have hna : (k : ℝ) * n / (n + 1) < n * d := by
        calc (k : ℝ) * n / (n + 1) = n * a := by rw [ha_eq]; ring
          _ < n * d := mul_lt_mul_of_pos_left hda hn0
      have hgap : (k : ℝ) - 1 < (k : ℝ) * n / (n + 1) := by
        rw [lt_div_iff₀ hn1]
        have hkn' : (k : ℝ) < (n : ℝ) := by exact_mod_cast hklt
        nlinarith
      exact hgap.trans hna
    have hgd_neg : g' d < 0 := by
      by_cases hk1 : k = 1
      · subst hk1
        simp only [g', ↓reduceIte]
        have : (0 : ℝ) < n * (1 - d) ^ (n - 1) := by positivity
        linarith
      · simp only [g', hk1, ↓reduceIte]
        have hpow_fac :
            (k - 1 : ℝ) * d ^ (k - 2) * (1 - d) ^ (n + 1 - k) -
              (n + 1 - k : ℝ) * d ^ (k - 1) * (1 - d) ^ (n - k) =
            d ^ (k - 2) * (1 - d) ^ (n - k) * ((k - 1 : ℝ) - n * d) := by
          have hk2 : k - 1 = (k - 2) + 1 := by omega
          have hnk1 : n + 1 - k = (n - k) + 1 := by omega
          rw [hk2, hnk1, pow_succ, pow_succ]
          ring
        rw [hpow_fac]
        have hpos_pow : 0 < d ^ (k - 2) * (1 - d) ^ (n - k) := by positivity
        have hneg_lin : (k - 1 : ℝ) - n * d < 0 := by linarith
        exact mul_neg_of_pos_of_neg hpos_pow hneg_lin
    have hbc_pos : 0 < b - c := sub_pos.2 hcb
    have hmul_g : g b - g c = g' d * (b - c) := by
      rw [hde, div_mul_cancel₀ _ hbc_pos.ne']
    linarith [mul_neg_of_neg_of_pos hgd_neg hbc_pos]

private theorem binomialCdfLt_ratio_lt_of_lt {k m n : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (hmn : m < n) :
    binomialCdfLt m k ((k : ℝ) / m) < binomialCdfLt n k ((k : ℝ) / n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hmn) with hm | rfl
    · exact (ih hm).trans (binomialCdfLt_strictMono_ratio_succ hk (hkm.trans hm.le))
    · exact binomialCdfLt_strictMono_ratio_succ hk hkm

private theorem binomialCdfLt_ratio_le_of_le {k m n : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (hmn : m ≤ n) :
    binomialCdfLt m k ((k : ℝ) / m) ≤ binomialCdfLt n k ((k : ℝ) / n) := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · exact (binomialCdfLt_ratio_lt_of_lt hk hkm hlt).le

private theorem tendsto_binomialTerm_poisson (k j : ℕ) :
    Tendsto (fun n : ℕ => (n.choose j : ℝ) * ((k : ℝ) / n) ^ j * (1 - (k : ℝ) / n) ^ (n - j))
      atTop (𝓝 (Real.exp (-(k : ℝ)) * ((k : ℝ) ^ j / j !))) := by
  have h1 : Tendsto (fun n : ℕ => (n.choose j : ℝ) / (n : ℝ) ^ j)
      atTop (𝓝 (1 / (j ! : ℝ))) := by
    have hdec : (fun n : ℕ => ((∏ r ∈ Finset.range j, (1 - (r : ℝ) / n)) / (j ! : ℝ))) =ᶠ[atTop]
        (fun n : ℕ => (n.choose j : ℝ) / (n : ℝ) ^ j) := by
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      refine ⟨max j 1, fun n hn => ?_⟩
      have hjle : j ≤ n := le_trans (le_max_left _ _) hn
      have hn0 : (n : ℝ) ≠ 0 := by
        have : 1 ≤ n := le_trans (le_max_right _ _) hn
        positivity
      symm
      rw [Nat.choose_eq_descFactorial_div_factorial]
      have hdvd : j ! ∣ n.descFactorial j := Nat.factorial_dvd_descFactorial n j
      rw [Nat.cast_div hdvd (by positivity), Nat.descFactorial_eq_prod_range]
      push_cast
      have hcast_prod : (∏ i ∈ Finset.range j, ((n - i : ℕ) : ℝ)) =
          ∏ r ∈ Finset.range j, ((n : ℝ) - r) := by
        refine Finset.prod_congr rfl fun r hr => ?_
        rw [Nat.cast_sub (le_trans (Finset.mem_range.1 hr).le hjle)]
      have hprod : (∏ r ∈ Finset.range j, ((n : ℝ) - r)) =
          (n : ℝ) ^ j * ∏ r ∈ Finset.range j, (1 - (r : ℝ) / n) := by
        have hsingle : ∀ r ∈ Finset.range j, (n : ℝ) - r = (n : ℝ) * (1 - (r : ℝ) / n) := by
          intro r _
          field_simp
        rw [Finset.prod_congr rfl hsingle, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_range]
      rw [hcast_prod, hprod]
      field_simp
    refine Tendsto.congr' hdec ?_
    have hprod_lim : Tendsto (fun n : ℕ => ∏ r ∈ Finset.range j, (1 - (r : ℝ) / n))
        atTop (𝓝 (∏ _r ∈ Finset.range j, (1 : ℝ))) := by
      have hprod_aux : ∀ s : Finset ℕ,
          Tendsto (fun n : ℕ => ∏ r ∈ s, (1 - (r : ℝ) / n))
            atTop (𝓝 (∏ _r ∈ s, (1 : ℝ))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp only [Finset.prod_insert ha]
          have hdiv : Tendsto (fun n : ℕ => (a : ℝ) / n) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          have h1a : Tendsto (fun n : ℕ => 1 - (a : ℝ) / n) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
          exact h1a.mul ih
      exact hprod_aux (Finset.range j)
    simpa using hprod_lim.div_const (j ! : ℝ)
  have h2 : Tendsto (fun n : ℕ => (1 - (k : ℝ) / n) ^ n) atTop (𝓝 (Real.exp (-(k : ℝ)))) := by
    convert Real.tendsto_one_add_div_pow_exp (-(k : ℝ)) using 2 with n
    ring
  have h3 : Tendsto (fun n : ℕ => (1 - (k : ℝ) / n) ^ j) atTop (𝓝 ((1 : ℝ) ^ j)) := by
    have hbase : Tendsto (fun n : ℕ => 1 - (k : ℝ) / n) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun n : ℕ => (k : ℝ) / n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
    exact hbase.pow j
  have hpow_ne : (1 : ℝ) ^ j ≠ 0 := by simp
  have hcomb : Tendsto (fun n : ℕ =>
      ((n.choose j : ℝ) / (n : ℝ) ^ j) * (k : ℝ) ^ j *
        ((1 - (k : ℝ) / n) ^ n / (1 - (k : ℝ) / n) ^ j))
      atTop (𝓝 ((1 / (j ! : ℝ)) * (k : ℝ) ^ j * (Real.exp (-(k : ℝ)) / 1 ^ j))) :=
    ((h1.mul_const _).mul (h2.div h3 hpow_ne))
  have heq : (fun n : ℕ => ((n.choose j : ℝ) / (n : ℝ) ^ j) * (k : ℝ) ^ j *
        ((1 - (k : ℝ) / n) ^ n / (1 - (k : ℝ) / n) ^ j)) =ᶠ[atTop]
      (fun n : ℕ => (n.choose j : ℝ) * ((k : ℝ) / n) ^ j * (1 - (k : ℝ) / n) ^ (n - j)) := by
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨max (j + 1) (k + 1), fun n hn => ?_⟩
    have hjle : j ≤ n := by have := le_max_left (j + 1) (k + 1); omega
    have hklt : k < n := by have := le_max_right (j + 1) (k + 1); omega
    have hn0 : (n : ℝ) ≠ 0 := by
      have : 0 < n := by omega
      positivity
    have h1kn : (1 - (k : ℝ) / n) ≠ 0 := by
      rw [sub_ne_zero]
      exact ne_of_gt (by rw [div_lt_one (by positivity)]; exact_mod_cast hklt)
    have hpow_ne' : (1 - (k : ℝ) / n) ^ j ≠ 0 := pow_ne_zero j h1kn
    have hsplit : (1 - (k : ℝ) / n) ^ n / (1 - (k : ℝ) / n) ^ j =
        (1 - (k : ℝ) / n) ^ (n - j) := by
      rw [show (1 - (k : ℝ) / n) ^ n = (1 - (k : ℝ) / n) ^ (n - j) * (1 - (k : ℝ) / n) ^ j by
        rw [← pow_add, Nat.sub_add_cancel hjle]]
      exact mul_div_cancel_right₀ _ hpow_ne'
    rw [hsplit, div_pow]
    field_simp
  have hlim_eq : (1 / (j ! : ℝ)) * (k : ℝ) ^ j * (Real.exp (-(k : ℝ)) / (1 : ℝ) ^ j) =
      Real.exp (-(k : ℝ)) * ((k : ℝ) ^ j / (j ! : ℝ)) := by
    simp only [one_pow, div_one]
    ring
  rw [← hlim_eq]
  exact hcomb.congr' heq

private theorem poissonSum_lt_half_exp {k : ℕ} (hk : 1 ≤ k) :
    (∑ j ∈ Finset.range k, (k : ℝ) ^ j / (j ! : ℝ)) < Real.exp k / 2 := by
  have hpair : ∀ r : ℕ, r < k →
      (k : ℝ) ^ (k - 1 - r) / ((k - 1 - r)! : ℝ) ≤ (k : ℝ) ^ (k + r) / ((k + r)! : ℝ) := by
    intro r hr
    induction r with
    | zero =>
      simp only [Nat.sub_zero, add_zero]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hfac : k ! = k * (k - 1)! := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
        simp [Nat.factorial_succ]
      have hpow : (k : ℝ) ^ k = (k : ℝ) ^ (k - 1) * k := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      rw [hfac, Nat.cast_mul, hpow]
      ring_nf
      exact le_rfl
    | succ r ih =>
      have hr' : r < k := Nat.lt_of_succ_lt hr
      have ih' := ih hr'
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at ih' ⊢
      have hsub : k - 1 - r = (k - 1 - (r + 1)) + 1 := by omega
      have hfacL : (k - 1 - r)! = (k - 1 - r) * (k - 1 - (r + 1))! := by
        conv_lhs => rw [hsub]
        rw [Nat.factorial_succ, ← hsub]
      have hfacR : (k + (r + 1))! = (k + (r + 1)) * (k + r)! := by
        rw [show k + (r + 1) = (k + r) + 1 by omega, Nat.factorial_succ]
      have hpowL : (k : ℝ) ^ (k - 1 - r) = (k : ℝ) ^ (k - 1 - (r + 1)) * k := by
        rw [hsub, pow_succ]
      have hpowR : (k : ℝ) ^ (k + (r + 1)) = (k : ℝ) ^ (k + r) * k := by
        rw [show k + (r + 1) = (k + r) + 1 by omega, pow_succ]
      have hboundR : ((k - 1 - r : ℕ) : ℝ) * ((k + (r + 1) : ℕ) : ℝ) ≤ (k : ℝ) * k := by
        rw [Nat.cast_sub (by omega : r ≤ k - 1), Nat.cast_sub hk, Nat.cast_one, Nat.cast_add,
          Nat.cast_add, Nat.cast_one]
        nlinarith
      have hmul_le :
          ((k : ℝ) ^ (k - 1 - (r + 1)) * ((k + (r + 1))! : ℝ)) *
            ((k : ℝ) * ((k - 1 - r : ℕ) : ℝ)) ≤
          ((k : ℝ) ^ (k + (r + 1)) * ((k - 1 - (r + 1))! : ℝ)) *
            ((k : ℝ) * ((k - 1 - r : ℕ) : ℝ)) := by
        calc ((k : ℝ) ^ (k - 1 - (r + 1)) * ((k + (r + 1))! : ℝ)) *
              ((k : ℝ) * ((k - 1 - r : ℕ) : ℝ))
            = ((k : ℝ) ^ (k - 1 - r) * ((k + r)! : ℝ)) *
                (((k - 1 - r : ℕ) : ℝ) * ((k + (r + 1) : ℕ) : ℝ)) := by
              rw [hfacR, hpowL, Nat.cast_mul]
              ring
          _ ≤ ((k : ℝ) ^ (k + r) * ((k - 1 - r)! : ℝ)) *
                (((k - 1 - r : ℕ) : ℝ) * ((k + (r + 1) : ℕ) : ℝ)) := by gcongr
          _ ≤ ((k : ℝ) ^ (k + r) * ((k - 1 - r)! : ℝ)) * ((k : ℝ) * k) := by gcongr
          _ = ((k : ℝ) ^ (k + (r + 1)) * ((k - 1 - (r + 1))! : ℝ)) *
                ((k : ℝ) * ((k - 1 - r : ℕ) : ℝ)) := by
              rw [hpowR, hfacL, Nat.cast_mul]
              ring
      have hpos : (0 : ℝ) < (k : ℝ) * ((k - 1 - r : ℕ) : ℝ) := by
        have : 0 < k - 1 - r := by omega
        positivity
      exact le_of_mul_le_mul_right hmul_le hpos
  have hrev : ∑ j ∈ Finset.range k, (k : ℝ) ^ j / (j ! : ℝ) =
      ∑ r ∈ Finset.range k, (k : ℝ) ^ (k - 1 - r) / ((k - 1 - r)! : ℝ) := by
    rw [← Finset.sum_range_reflect (fun j => (k : ℝ) ^ j / (j ! : ℝ)) k]
  have hupper : ∑ r ∈ Finset.range k, (k : ℝ) ^ (k + r) / ((k + r)! : ℝ) =
      ∑ j ∈ Finset.Ico k (2 * k), (k : ℝ) ^ j / (j ! : ℝ) := by
    refine Finset.sum_bij (fun r _ => k + r) (fun r hr => Finset.mem_Ico.2
        ⟨Nat.le_add_right k r, by have := Finset.mem_range.1 hr; omega⟩)
      (fun r₁ _ r₂ _ h => Nat.add_left_cancel h)
      (fun j hj => ⟨j - k, Finset.mem_range.2 (by
          have := Finset.mem_Ico.1 hj; omega),
        Nat.add_sub_cancel' (Finset.mem_Ico.1 hj).1⟩)
      (fun _ _ => rfl)
  have hle_tail : ∑ j ∈ Finset.range k, (k : ℝ) ^ j / (j ! : ℝ) ≤
      ∑ j ∈ Finset.Ico k (2 * k), (k : ℝ) ^ j / (j ! : ℝ) := by
    rw [hrev, ← hupper]
    exact Finset.sum_le_sum fun r hr => hpair r (Finset.mem_range.1 hr)
  have htail_pos : (0 : ℝ) < (k : ℝ) ^ (2 * k) / ((2 * k)! : ℝ) := by
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  have hsplit : ∑ j ∈ Finset.range (2 * k + 1), (k : ℝ) ^ j / (j ! : ℝ) =
      (∑ j ∈ Finset.range k, (k : ℝ) ^ j / (j ! : ℝ)) +
        (∑ j ∈ Finset.Ico k (2 * k), (k : ℝ) ^ j / (j ! : ℝ)) +
        (k : ℝ) ^ (2 * k) / ((2 * k)! : ℝ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_add_sum_Ico _ (by omega : k ≤ 2 * k)]
  have hexp : ∑ j ∈ Finset.range (2 * k + 1), (k : ℝ) ^ j / (j ! : ℝ) ≤ Real.exp k :=
    Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (2 * k + 1)
  linarith

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- For every positive `k ≤ n`, `binomialCdfLt n k (k / n) < 1 / 2`. -/
theorem binomialCdfLt_ratio_lt_half {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    binomialCdfLt n k ((k : ℝ) / n) < 1 / 2 := by
  have hlim : Tendsto (fun m : ℕ => binomialCdfLt m k ((k : ℝ) / m)) atTop
      (𝓝 (Real.exp (-(k : ℝ)) * ∑ j ∈ Finset.range k, (k : ℝ) ^ j / (j ! : ℝ))) := by
    have hsum := tendsto_finset_sum_real (Finset.range k)
      (fun j m => (m.choose j : ℝ) * ((k : ℝ) / m) ^ j * (1 - (k : ℝ) / m) ^ (m - j))
      (fun j => Real.exp (-(k : ℝ)) * ((k : ℝ) ^ j / (j ! : ℝ)))
      (fun j _ => tendsto_binomialTerm_poisson k j)
    rw [← Finset.mul_sum] at hsum
    exact hsum
  have hbound : binomialCdfLt (n + 1) k ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
      Real.exp (-(k : ℝ)) * ∑ j ∈ Finset.range k, (k : ℝ) ^ j / (j ! : ℝ) := by
    refine ge_of_tendsto hlim ?_
    rw [Filter.eventually_atTop]
    refine ⟨n + 1, fun m hm => ?_⟩
    exact binomialCdfLt_ratio_le_of_le hk (by omega) hm
  have hstrict : binomialCdfLt n k ((k : ℝ) / n) <
      binomialCdfLt (n + 1) k ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
    binomialCdfLt_strictMono_ratio_succ hk hkn
  have hpoiss : Real.exp (-(k : ℝ)) * ∑ j ∈ Finset.range k, (k : ℝ) ^ j / (j ! : ℝ) < 1 / 2 := by
    have hexp_pos : 0 < Real.exp k := Real.exp_pos k
    have h1 := mul_lt_mul_of_pos_left (poissonSum_lt_half_exp hk) (Real.exp_pos (-(k : ℝ)))
    have hrhs : Real.exp (-(k : ℝ)) * (Real.exp k / 2) = 1 / 2 := by
      rw [Real.exp_neg]
      field_simp
    rwa [hrhs] at h1
  exact (hstrict.trans_le hbound).trans hpoiss

/-- For any `n` and `p ∈ [0, 1]`, `Pr[Bin(n, p) < ⌊n * p⌋₊] < 1 / 2`. -/
theorem binomial_Iio_floor_lt_half (n : ℕ) (p : I) :
    (ProbabilityTheory.binomial n p).real {m : ℕ | m < ⌊(n : ℝ) * p⌋₊} < 1 / 2 := by
  rw [binomial_real_Iio_eq]
  set k := ⌊(n : ℝ) * p⌋₊
  by_cases hk0 : k = 0
  · simp [hk0, binomialCdfLt]
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hnp_le : (n : ℝ) * p ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg n) p.2.2
  have hkn : k ≤ n := by
    rw [← Nat.cast_le (α := ℝ)]
    exact (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) p.2.1)).trans hnp_le
  have hnpos : (0 : ℝ) < n := by
    have : 0 < n := lt_of_lt_of_le hk hkn
    exact_mod_cast this
  have hratio_le_p : (k : ℝ) / n ≤ (p : ℝ) := by
    rw [div_le_iff₀ hnpos, mul_comm]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) p.2.1)
  have hratio_mem : (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, hratio_le_p.trans p.2.2⟩
  have hp_mem : (p : ℝ) ∈ Set.Icc (0 : ℝ) 1 := p.2
  have hant := binomialCdfLt_antitoneOn hk hkn hratio_mem hp_mem hratio_le_p
  exact hant.trans_lt (binomialCdfLt_ratio_lt_half hk hkn)

/-- Helper: `n - ⌈n * p⌉₊ = ⌊n * (1 - p)⌋₊` for `p ∈ [0, 1]`. -/
private theorem sub_ceil_eq_floor_one_sub (n : ℕ) (p : I) :
    n - ⌈(n : ℝ) * p⌉₊ = ⌊(n : ℝ) * (1 - (p : ℝ))⌋₊ := by
  have h1p_le : 1 - (p : ℝ) ≤ 1 := by linarith [p.2.1]
  have h1p_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.2 p.2.2
  have hceil_le : ⌈(n : ℝ) * p⌉₊ ≤ n :=
    Nat.ceil_le.2 (mul_le_of_le_one_right (Nat.cast_nonneg n) p.2.2)
  have hfloor_le : ⌊(n : ℝ) * (1 - (p : ℝ))⌋₊ ≤ n := by
    rw [← Nat.cast_le (α := ℝ)]
    exact (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) h1p_nn)).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg n) h1p_le)
  refine le_antisymm ?_ ?_
  · rw [Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg n) h1p_nn), Nat.cast_sub hceil_le]
    have hc : (n : ℝ) * p ≤ (⌈(n : ℝ) * p⌉₊ : ℝ) := Nat.le_ceil _
    linarith
  · rw [Nat.le_sub_iff_add_le hceil_le, add_comm, ← Nat.le_sub_iff_add_le hfloor_le,
      Nat.ceil_le, Nat.cast_sub hfloor_le]
    have hf : (n : ℝ) * (1 - (p : ℝ)) - 1 < (⌊(n : ℝ) * (1 - (p : ℝ))⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one ((n : ℝ) * (1 - (p : ℝ)))
      linarith
    have hf' : (⌊(n : ℝ) * (1 - (p : ℝ))⌋₊ : ℝ) ≤ (n : ℝ) * (1 - (p : ℝ)) :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) h1p_nn)
    linarith

private theorem binomial_real_univ (n : ℕ) (p : I) :
    (ProbabilityTheory.binomial n p).real Set.univ = 1 := by
  simp [measureReal_def]

/-- For any `n` and `p ∈ [0, 1]`, `Pr[Bin(n, p) > ⌈n * p⌉₊] < 1 / 2`. -/
theorem binomial_Ioi_ceil_lt_half (n : ℕ) (p : I) :
    (ProbabilityTheory.binomial n p).real {m : ℕ | ⌈(n : ℝ) * p⌉₊ < m} < 1 / 2 := by
  let q : I := ⟨1 - p, sub_nonneg.2 p.2.2, by linarith [p.2.1]⟩
  have hsub_compl : (ProbabilityTheory.binomial n p).real {m : ℕ | ⌈(n : ℝ) * p⌉₊ < m} =
      (ProbabilityTheory.binomial n q).real {m : ℕ | m < ⌊(n : ℝ) * q⌋₊} := by
    let k := ⌈(n : ℝ) * p⌉₊
    have hk_le : k ≤ n := Nat.ceil_le.2 (mul_le_of_le_one_right (Nat.cast_nonneg n) p.2.2)
    have hsplit : ({m : ℕ | k < m} : Set ℕ) =
        ((Finset.Ioc k n : Finset ℕ) : Set ℕ) ∪ {m : ℕ | n < m} := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Finset.mem_Ioc]
      omega
    have hnull : (ProbabilityTheory.binomial n p) {m : ℕ | n < m} = 0 := by
      have hlaw : ProbabilityTheory.HasLaw (id : ℕ → ℕ)
          (ProbabilityTheory.binomial n p) (ProbabilityTheory.binomial n p) :=
        ⟨aemeasurable_id, Measure.map_id⟩
      have hae : ∀ᵐ m ∂ProbabilityTheory.binomial n p, m ≤ n :=
        ProbabilityTheory.ae_le_of_hasLaw_binomial hlaw
      have hset : ({m : ℕ | n < m} : Set ℕ) = {m : ℕ | ¬ m ≤ n} := by
        ext m
        simp [not_le]
      rw [hset]
      exact ae_iff.1 hae
    have hdisj : Disjoint ((Finset.Ioc k n : Finset ℕ) : Set ℕ) {m : ℕ | n < m} :=
      Set.disjoint_left.2 fun m hm₁ hm₂ => by
        simp only [Finset.mem_coe, Finset.mem_Ioc] at hm₁
        simp only [Set.mem_ofPred_eq] at hm₂
        omega
    have hreal_null : (ProbabilityTheory.binomial n p).real {m : ℕ | n < m} = 0 := by
      simp [measureReal_def, hnull]
    rw [hsplit, measureReal_union hdisj (MeasurableSet.of_discrete), hreal_null, add_zero]
    rw [← sum_measureReal_singleton]
    rw [binomial_real_Iio_eq]
    rw [← sub_ceil_eq_floor_one_sub n p, binomialCdfLt]
    refine Finset.sum_bij (fun m _ => n - m) (fun m hm => ?_) (fun m₁ hm₁ m₂ hm₂ h => ?_)
      (fun r hr => ?_) (fun m hm => ?_)
    · rw [Finset.mem_Ioc] at hm
      exact Finset.mem_range.2 (by omega)
    · rw [Finset.mem_Ioc] at hm₁ hm₂
      omega
    · rw [Finset.mem_range] at hr
      exact ⟨n - r, Finset.mem_Ioc.2 (by omega), by omega⟩
    · rw [Finset.mem_Ioc] at hm
      rw [ProbabilityTheory.binomial_real_singleton, Nat.choose_symm hm.2,
        Nat.sub_sub_self hm.2]
      have hq1 : (1 - (q : ℝ)) = p := by simp [q]
      rw [hq1]
      ring
  rw [hsub_compl]
  exact binomial_Iio_floor_lt_half n q

/-- Strictly more than `1 / 2` probability mass of `Bin(n, p)` lies at or above `⌊n * p⌋₊`. -/
theorem one_half_lt_binomial_Ici_floor (n : ℕ) (p : I) :
    (1 / 2 : ℝ) < (ProbabilityTheory.binomial n p).real (Set.Ici ⌊(n : ℝ) * p⌋₊) := by
  have hcompl : (Set.Ici ⌊(n : ℝ) * p⌋₊ : Set ℕ) = ({m : ℕ | m < ⌊(n : ℝ) * p⌋₊})ᶜ := by
    ext m
    simp [Set.mem_Ici, not_lt]
  rw [hcompl, measureReal_compl MeasurableSet.of_discrete, binomial_real_univ]
  linarith [binomial_Iio_floor_lt_half n p]

/-- Every binomial distribution `Bin(n, p)` admits at least one median. -/
theorem exists_isBinomialMedian (n : ℕ) (p : I) : ∃ M : ℕ, IsBinomialMedian n p M := by
  classical
  have hnonempty : ∃ m : ℕ, (1 / 2 : ℝ) ≤ (ProbabilityTheory.binomial n p).real (Set.Iic m) := by
    refine ⟨⌈(n : ℝ) * p⌉₊, ?_⟩
    have hcompl : (Set.Iic ⌈(n : ℝ) * p⌉₊ : Set ℕ) = ({m : ℕ | ⌈(n : ℝ) * p⌉₊ < m})ᶜ := by
      ext m
      simp [Set.mem_Iic, not_lt]
    rw [hcompl, measureReal_compl MeasurableSet.of_discrete, binomial_real_univ]
    linarith [binomial_Ioi_ceil_lt_half n p]
  have hM_le : (1 / 2 : ℝ) ≤ (ProbabilityTheory.binomial n p).real (Set.Iic (Nat.find hnonempty)) :=
    Nat.find_spec hnonempty
  refine ⟨Nat.find hnonempty, hM_le, ?_⟩
  have hcompl : (Set.Ici (Nat.find hnonempty) : Set ℕ) = ({m : ℕ | m < Nat.find hnonempty})ᶜ := by
    ext m
    simp [Set.mem_Ici, not_lt]
  rw [hcompl, measureReal_compl MeasurableSet.of_discrete, binomial_real_univ]
  cases hM : Nat.find hnonempty with
  | zero =>
    have hempty : ({m : ℕ | m < 0} : Set ℕ) = ∅ := by ext m; simp
    rw [hempty, measureReal_empty]
    norm_num
  | succ m =>
    have hlt : (ProbabilityTheory.binomial n p).real (Set.Iic m) < 1 / 2 :=
      lt_of_not_ge (Nat.find_min hnonempty (hM ▸ Nat.lt_succ_self m))
    have heq : ({m' : ℕ | m' < m + 1} : Set ℕ) = Set.Iic m := by
      ext m'
      simp [Set.mem_Iic]
    rw [heq]
    linarith

/-- **Proposition 2.4** (`lipics-itcs-2023-14`, Prop 2.4 / Kaas--Buhrman 1980):
Every median `M` of the binomial distribution `Bin(n, p)` satisfies `⌊n * p⌋₊ ≤ M ≤ ⌈n * p⌉₊`. -/
theorem proposition_2_4 {n : ℕ} {p : I} {M : ℕ} (hM : IsBinomialMedian n p M) :
    ⌊(n : ℝ) * p⌋₊ ≤ M ∧ M ≤ ⌈(n : ℝ) * p⌉₊ := by
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    have hsub : (Set.Iic M : Set ℕ) ⊆ {m : ℕ | m < ⌊(n : ℝ) * p⌋₊} := fun m hm =>
      lt_of_le_of_lt hm hlt
    have hmono : (ProbabilityTheory.binomial n p).real (Set.Iic M) ≤
        (ProbabilityTheory.binomial n p).real {m : ℕ | m < ⌊(n : ℝ) * p⌋₊} :=
      measureReal_mono hsub
    linarith [hM.1, binomial_Iio_floor_lt_half n p]
  · by_contra hgt
    rw [not_le] at hgt
    have hsub : (Set.Ici M : Set ℕ) ⊆ {m : ℕ | ⌈(n : ℝ) * p⌉₊ < m} := fun m hm =>
      lt_of_lt_of_le hgt hm
    have hmono : (ProbabilityTheory.binomial n p).real (Set.Ici M) ≤
        (ProbabilityTheory.binomial n p).real {m : ℕ | ⌈(n : ℝ) * p⌉₊ < m} :=
      measureReal_mono hsub
    linarith [hM.2, binomial_Ioi_ceil_lt_half n p]

end

end Papers.lipics_itcs_2023_14
