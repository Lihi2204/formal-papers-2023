module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, "On bipartite coverings of
   graphs and multigraphs", arXiv:2307.16784, https://arxiv.org/abs/2307.16784v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16784.Defs

import PaperLib.InformationTheory.Coding.ExtendedBCH
import PaperLib.InformationTheory.Coding.SpherePacking
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2307_16784.CodeCoverUpperBound

/-!
# Binary-Entropy Gilbert–Varshamov and Extended BCH Upper Bounds on Complete Multigraph Coverings

Formalization of the binary-entropy Gilbert–Varshamov upper bound (`cap(n, λ) ≤ (λ / c) n`) and
the extended primitive binary BCH upper bound for infinitely many `n` from Noga Alon, *On
bipartite coverings of graphs and multigraphs* (`arXiv:2307.16784v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2307_16784.minCoverCapacity_le_div_mul` and
  `Papers.arxiv_2307_16784.minCoverCapacity_le_div_mul_logb`: binary-entropy Gilbert–Varshamov
  bound `cap(n, λ) ≤ (λ / c) n` whenever `0 < c < 1 / 2` and `c log₂ n / (1 - H(c)) ≤ λ`.
- `Papers.arxiv_2307_16784.infinite_minCoverCapacity_le_bch` and
  `Papers.arxiv_2307_16784.infinite_minCoverCapacity_le_bch_floor`: extended primitive binary BCH
  code construction showing that for every fixed `λ`, infinitely many `n ≥ 2` satisfy
  `cap(n, λ) ≤ n (log₂ n + ⌊(λ - 1) / 2⌋ log₂ log₂ n + 2)`.

## Source correspondence

- `main.tex`, Theorem 1.2 item (3), lines 147–151 and 326–329:
  `minCoverCapacity_le_div_mul`, `minCoverCapacity_le_div_mul_logb`.
- `main.tex`, Theorem 1.2 item (4), lines 152–157 and 331–344:
  `infinite_minCoverCapacity_le_bch`, `infinite_minCoverCapacity_le_bch_floor`.

## Formalization Notes

None in this module (see `Papers/arxiv_2307_16784/CodeCoverUpperBound.lean` and
`README.md#formalization-notes` for Theorem 1.2 item (2)).
-/

public section

namespace Papers.arxiv_2307_16784

open Finset

/-! ### 1. Binary-Entropy Gilbert–Varshamov Upper Bound -/

/-- Binary-entropy Gilbert–Varshamov upper bound: for any `n, lam : ℕ` and `0 < c < 1 / 2` with
`c * log₂ n / (1 - H(c)) ≤ lam` (where `H(c) = Real.qaryEntropyBase 2 c`),
`cap(n, lam) ≤ (lam / c) * n`. -/
theorem minCoverCapacity_le_div_mul {n lam : ℕ} {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hlam : c * Real.logb 2 (n : ℝ) / (1 - Real.qaryEntropyBase 2 c) ≤ (lam : ℝ)) :
    (minCoverCapacity n lam : ℝ) ≤ (lam : ℝ) / c * (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rcases eq_or_ne n 1 with rfl | hn1
  · simp only [minCoverCapacity_one_left, Nat.cast_zero, Nat.cast_one, mul_one]
    positivity
  rcases eq_or_ne lam 0 with rfl | hlam0
  · simp
  have hn2 : 2 ≤ n := by omega
  have hlam1 : 1 ≤ lam := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1c_pos : 0 < 1 - c := by linarith
  have h21c_gt : 1 < 2 * (1 - c) := by linarith
  have hent_lt : Real.qaryEntropyBase 2 c < 1 :=
    Real.qaryEntropyBase_lt_one (by norm_num) hc0.le (by linarith) (by norm_num; linarith)
  have h1ent_pos : 0 < 1 - Real.qaryEntropyBase 2 c := sub_pos.mpr hent_lt
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_le : Real.log (n : ℝ) ≤
      ((lam : ℝ) / c) * ((1 - Real.qaryEntropyBase 2 c) * Real.log 2) := by
    have hmul := (div_le_iff₀ h1ent_pos).mp hlam
    have hdiv : Real.logb 2 (n : ℝ) ≤ ((lam : ℝ) / c) * (1 - Real.qaryEntropyBase 2 c) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
      linarith
    have hlog_eq : Real.log (n : ℝ) = Real.logb 2 (n : ℝ) * Real.log 2 := by
      rw [Real.logb, div_mul_cancel₀ _ hln2_pos.ne']
    rw [hlog_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hdiv hln2_pos.le
  let k : ℕ := ⌊(lam : ℝ) / c⌋₊
  have hk_le : (k : ℝ) ≤ (lam : ℝ) / c := Nat.floor_le (by positivity)
  have hk_gt : (lam : ℝ) / c - 1 < (k : ℝ) := Nat.sub_one_lt_floor ((lam : ℝ) / c)
  have hlam_le_k : lam - 1 ≤ k := by
    have hlam_real : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam1
    have hlt_div : (lam : ℝ) + 1 < (lam : ℝ) / c := by
      rw [lt_div_iff₀ hc0]
      nlinarith
    have hlt_k : (lam : ℝ) < (k : ℝ) := by linarith
    have hnat : lam ≤ k := by exact_mod_cast hlt_k.le
    omega
  obtain ⟨C, -, hsep, -, hgilb⟩ :=
    TauCeti.exists_code_gilbert_bound (ι := Fin k) (α := ZMod 2) (d := lam) hlam1
  have hgilb' : 2 ^ k ≤ Nat.card C * TauCeti.hammingBallVolume 2 k (lam - 1) := by
    simpa using hgilb
  set x : ℝ := c / (1 - c)
  have hx_pos : 0 < x := div_pos hc0 h1c_pos
  have hx_lt_one : x < 1 := (div_lt_one h1c_pos).mpr (by linarith)
  have hball : x ^ (lam - 1) * (1 - c) ^ k *
      (TauCeti.hammingBallVolume 2 k (lam - 1) : ℝ) ≤ 1 := by
    have hvol_eq : (TauCeti.hammingBallVolume 2 k (lam - 1) : ℝ) =
        ∑ j ∈ Finset.range ((lam - 1) + 1), (k.choose j : ℝ) := by
      rw [TauCeti.hammingBallVolume_def]
      norm_num
    have hsum : x ^ (lam - 1) * (TauCeti.hammingBallVolume 2 k (lam - 1) : ℝ) ≤
        ((1 - c)⁻¹) ^ k := by
      rw [hvol_eq, Finset.mul_sum]
      calc
        ∑ j ∈ Finset.range ((lam - 1) + 1), x ^ (lam - 1) * (k.choose j : ℝ)
            ≤ ∑ j ∈ Finset.range ((lam - 1) + 1), (k.choose j : ℝ) * x ^ j := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjle : j ≤ lam - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hpow : x ^ (lam - 1) ≤ x ^ j :=
                pow_le_pow_of_le_one hx_pos.le hx_lt_one.le hjle
              linarith [mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg (k.choose j))]
        _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * x ^ j := by
              refine Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (Nat.succ_le_succ hlam_le_k)) fun j _ _ ↦ by positivity
        _ = (x + 1) ^ k := by
              rw [add_pow]
              refine sum_congr rfl fun j _ ↦ ?_
              ring
        _ = ((1 - c)⁻¹) ^ k := by
              congr 1
              dsimp [x]
              field_simp [h1c_pos.ne']
              ring
    have hmul := mul_le_mul_of_nonneg_left hsum (pow_nonneg h1c_pos.le k)
    have hinv : (1 - c) ^ k * ((1 - c)⁻¹) ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ h1c_pos.ne', one_pow]
    linarith [show (1 - c) ^ k * (x ^ (lam - 1) * (TauCeti.hammingBallVolume 2 k (lam - 1) : ℝ)) =
      x ^ (lam - 1) * (1 - c) ^ k * (TauCeti.hammingBallVolume 2 k (lam - 1) : ℝ) by ring]
  have hcard_lower : x ^ (lam - 1) * (2 * (1 - c)) ^ k ≤ (Nat.card C : ℝ) := by
    have hvol_pos : (0 : ℝ) < (TauCeti.hammingBallVolume 2 k (lam - 1) : ℝ) := by
      exact_mod_cast TauCeti.hammingBallVolume_pos 2 k (lam - 1)
    have hmul2 := mul_le_mul_of_nonneg_left hball (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    have hlhs : (2 : ℝ) ^ k * (x ^ (lam - 1) * (1 - c) ^ k *
        (TauCeti.hammingBallVolume 2 k (lam - 1) : ℝ)) =
        (x ^ (lam - 1) * (2 * (1 - c)) ^ k) *
          (TauCeti.hammingBallVolume 2 k (lam - 1) : ℝ) := by
      rw [mul_pow]
      ring
    have hgilb_real : (2 : ℝ) ^ k ≤
        (Nat.card C : ℝ) * (TauCeti.hammingBallVolume 2 k (lam - 1) : ℝ) := by
      exact_mod_cast hgilb'
    refine le_of_mul_le_mul_right ?_ hvol_pos
    linarith
  have hn_le_card : n ≤ Nat.card C := by
    have hprod_pos : 0 < x ^ (lam - 1) * (2 * (1 - c)) ^ k := by positivity
    have hent_ident : (1 - Real.qaryEntropyBase 2 c) * Real.log 2 =
        Real.log 2 + c * Real.log c + (1 - c) * Real.log (1 - c) := by
      rw [qaryEntropyBase_two_eq c]
      simp only [Real.logb]
      field_simp [hln2_pos.ne']
      ring
    have hlog2c_neg : Real.log 2 + Real.log c < 0 := by
      rw [← Real.log_mul two_ne_zero hc0.ne']
      exact Real.log_neg (by positivity) (by linarith)
    have hlog21c_pos : 0 < Real.log (2 * (1 - c)) := Real.log_pos h21c_gt
    have hlog_prod : Real.log (n : ℝ) ≤ Real.log (x ^ (lam - 1) * (2 * (1 - c)) ^ k) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Nat.cast_sub hlam1, Nat.cast_one]
      have hx_log : Real.log x = Real.log c - Real.log (1 - c) :=
        Real.log_div hc0.ne' h1c_pos.ne'
      have h21c_log : Real.log (2 * (1 - c)) = Real.log 2 + Real.log (1 - c) :=
        Real.log_mul two_ne_zero h1c_pos.ne'
      have hk_mul : ((lam : ℝ) / c - 1) * Real.log (2 * (1 - c)) ≤
          (k : ℝ) * Real.log (2 * (1 - c)) :=
        mul_le_mul_of_nonneg_right hk_gt.le hlog21c_pos.le
      have halg : ((lam : ℝ) - 1) * (Real.log c - Real.log (1 - c)) +
          ((lam : ℝ) / c - 1) * (Real.log 2 + Real.log (1 - c)) =
          ((lam : ℝ) / c) * (Real.log 2 + c * Real.log c + (1 - c) * Real.log (1 - c)) -
            (Real.log 2 + Real.log c) := by
        field_simp [hc0.ne']
        ring
      rw [hx_log]
      rw [h21c_log] at hk_mul ⊢
      rw [hent_ident] at hlogn_le
      linarith
    have hn_real : (n : ℝ) ≤ (Nat.card C : ℝ) :=
      ((Real.log_le_log_iff hn_pos hprod_pos).mp hlog_prod).trans hcard_lower
    exact_mod_cast hn_real
  have hk_code : minBinaryCodeLength n lam ≤ k := by
    simpa using minBinaryCodeLength_le_of_code hn_le_card hsep
  have hcap_nat : minCoverCapacity n lam ≤ n * k :=
    (minCoverCapacity_le_mul_minBinaryCodeLength n lam).trans (Nat.mul_le_mul_left n hk_code)
  have hcap_real : (minCoverCapacity n lam : ℝ) ≤ (n : ℝ) * (k : ℝ) := by
    exact_mod_cast hcap_nat
  calc
    (minCoverCapacity n lam : ℝ) ≤ (n : ℝ) * (k : ℝ) := hcap_real
    _ ≤ (n : ℝ) * ((lam : ℝ) / c) := mul_le_mul_of_nonneg_left hk_le hn_pos.le
    _ = (lam : ℝ) / c * (n : ℝ) := mul_comm _ _

/-- Explicit base-`2` logarithm formulation of `minCoverCapacity_le_div_mul` with
`H(c) = -c log₂ c - (1 - c) log₂ (1 - c)`. -/
theorem minCoverCapacity_le_div_mul_logb {n lam : ℕ} {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hlam : c * Real.logb 2 (n : ℝ) /
      (1 - (-c * Real.logb 2 c - (1 - c) * Real.logb 2 (1 - c))) ≤ (lam : ℝ)) :
    (minCoverCapacity n lam : ℝ) ≤ (lam : ℝ) / c * (n : ℝ) := by
  rw [← qaryEntropyBase_two_eq c] at hlam
  exact minCoverCapacity_le_div_mul hc0 hc1 hlam

/-! ### 2. Extended BCH Upper Bound for Infinitely Many `n` -/

private lemma sq_le_two_pow_of_four_le {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have hstep : 2 * d + 1 ≤ d ^ 2 := by nlinarith
    calc
      (d + 1) ^ 2 = d ^ 2 + (2 * d + 1) := by ring
      _ ≤ d ^ 2 + d ^ 2 := Nat.add_le_add_left hstep (d ^ 2)
      _ = 2 * d ^ 2 := by ring
      _ ≤ 2 * 2 ^ d := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (d + 1) := by ring

/-- For every fixed multiplicity `1 ≤ lam`, there exist infinitely many `n ≥ 2` satisfying the
extended BCH upper bound
`cap(n, lam) ≤ n (log₂ n + ⌊(lam - 1) / 2⌋ log₂ log₂ n + 2)`. -/
theorem infinite_minCoverCapacity_le_bch {lam : ℕ} (hlam : 1 ≤ lam) :
    {n : ℕ | 2 ≤ n ∧ (minCoverCapacity n lam : ℝ) ≤
      (n : ℝ) * (Real.logb 2 (n : ℝ) +
        (((lam - 1) / 2 : ℕ) : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) + 2)}.Infinite := by
  let r : ℕ := (lam - 1) / 2
  let d : ℕ := r + 1
  have hd1 : 1 ≤ d := Nat.succ_pos r
  have hlam_le_2d : lam ≤ 2 * d := by omega
  let m₀ : ℕ := (2 * r + 2) ^ 2 + 4
  let expFn : ℕ → ℕ := fun m ↦ 2 ^ m - 1 - m * r
  let seq : ℕ → ℕ := fun t ↦ 2 ^ expFn (m₀ + t)
  have hpoly : ∀ m : ℕ, m₀ ≤ m → (2 * r + 1) * (1 + m * r) + 2 ≤ 2 ^ m := by
    intro m hm
    have hm4 : 4 ≤ m := by dsimp [m₀] at hm; omega
    have hsq : (2 * r + 1) * (1 + m * r) + 2 ≤ m ^ 2 := by
      dsimp [m₀] at hm
      nlinarith
    exact hsq.trans (sq_le_two_pow_of_four_le hm4)
  have hexp_ge : ∀ m : ℕ, m₀ ≤ m → 2 * r * (1 + m * r) + 2 ≤ expFn m := by
    intro m hm
    have hp := hpoly m hm
    have hsum : (2 * r * (1 + m * r) + 2) + (1 + m * r) ≤ 2 ^ m := by nlinarith
    dsimp [expFn]
    rw [Nat.sub_sub]
    omega
  have hexpand : ∀ k : ℕ,
      (2 * r + 1) * (1 + k * r) + 2 = (1 + k * r + r + 1) + (1 + r + 2 * k * r ^ 2) :=
    fun _ ↦ by ring
  have hstrict : StrictMono seq := by
    refine strictMono_nat_of_lt_succ fun t ↦ ?_
    have hp1 := hpoly (m₀ + t) (Nat.le_add_right m₀ t)
    have hp2 := hpoly (m₀ + (t + 1)) (Nat.le_add_right m₀ (t + 1))
    have hex1 := hexpand (m₀ + t)
    have hex2 := hexpand (m₀ + (t + 1))
    have hlt_exp : expFn (m₀ + t) < expFn (m₀ + (t + 1)) := by
      have h1 : 1 + (m₀ + t) * r + r + 1 ≤ 2 ^ (m₀ + t) := by omega
      have h2 : 1 + (m₀ + (t + 1)) * r ≤ 2 ^ (m₀ + (t + 1)) := by omega
      have hpow : 2 ^ (m₀ + (t + 1)) = 2 ^ (m₀ + t) + 2 ^ (m₀ + t) := by ring
      have hmul : 1 + (m₀ + (t + 1)) * r = 1 + (m₀ + t) * r + r := by ring
      dsimp [expFn]
      rw [Nat.sub_sub, Nat.sub_sub]
      omega
    exact Nat.pow_lt_pow_right (by norm_num) hlt_exp
  refine Set.infinite_of_injective_forall_mem hstrict.injective fun t ↦ ?_
  let m : ℕ := m₀ + t
  have hm_ge : m₀ ≤ m := Nat.le_add_right m₀ t
  have hm1 : 1 ≤ m := by dsimp [m₀] at hm_ge; omega
  have hp := hpoly m hm_ge
  have hexm := hexpand m
  have hexp_bound := hexp_ge m hm_ge
  have hexp2 : 2 ≤ expFn m := by omega
  have h1mr_le : 1 + m * r ≤ 2 ^ m := by omega
  have hle_pow : 1 + m * (d - 1) ≤ 2 ^ m := by
    simpa [d] using h1mr_le
  obtain ⟨C, -, hcardC, -, hdistC⟩ :=
    CodingTheory.exists_linearCode_fin_pow_two_extendedBCH hm1 hd1 hle_pow
  have hcard_eq : Nat.card (C : Set (Fin (2 ^ m) → ZMod 2)) = seq t := by
    simpa [seq, expFn, m, d] using hcardC
  have hdist : ∀ x ∈ (C : Set (Fin (2 ^ m) → ZMod 2)),
      ∀ y ∈ (C : Set (Fin (2 ^ m) → ZMod 2)), x ≠ y → lam ≤ hammingDist x y := by
    intro x hx y hy hxy
    exact hlam_le_2d.trans (hdistC x hx y hy hxy)
  have hk_code : minBinaryCodeLength (seq t) lam ≤ 2 ^ m := by
    simpa using minBinaryCodeLength_le_of_code hcard_eq.ge hdist
  have hcap_nat : minCoverCapacity (seq t) lam ≤ seq t * 2 ^ m :=
    (minCoverCapacity_le_mul_minBinaryCodeLength (seq t) lam).trans
      (Nat.mul_le_mul_left (seq t) hk_code)
  have hseq2 : 2 ≤ seq t := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ expFn m := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = seq t := rfl
  refine ⟨hseq2, ?_⟩
  have hlog_seq : Real.logb 2 (seq t : ℝ) = (expFn m : ℝ) := by
    change Real.logb 2 (((2 ^ expFn m : ℕ) : ℝ)) = (expFn m : ℝ)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hnat_split : 2 ^ m = expFn m + (1 + m * r) := by
    dsimp [expFn]
    rw [Nat.sub_sub, Nat.sub_add_cancel h1mr_le]
  have hpow_split : ((2 ^ m : ℕ) : ℝ) = (expFn m : ℝ) + 1 + (r : ℝ) * (m : ℝ) := by
    have hnat : 2 ^ m = expFn m + 1 + r * m := by
      rw [hnat_split]
      ring
    exact_mod_cast hnat
  have hrm_le : (r : ℝ) * (m : ℝ) ≤ (r : ℝ) * Real.logb 2 (expFn m : ℝ) + 1 := by
    rcases eq_or_ne r 0 with hr0 | hr_ne
    · simp [hr0]
    · have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      have hexp_pos : (0 : ℝ) < (expFn m : ℝ) := by positivity
      have hln2_gt : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
      have hln2_pos : 0 < Real.log 2 := by linarith
      have hm_logb : (m : ℝ) = Real.logb 2 ((2 ^ m : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num), mul_one]
      have hdiv_pos : 0 < ((2 ^ m : ℕ) : ℝ) / (expFn m : ℝ) := by positivity
      have hlog_div : Real.log (((2 ^ m : ℕ) : ℝ) / (expFn m : ℝ)) ≤
          ((1 + m * r : ℕ) : ℝ) / (expFn m : ℝ) := by
        refine (Real.log_le_sub_one_of_pos hdiv_pos).trans_eq ?_
        have hsub : ((2 ^ m : ℕ) : ℝ) - (expFn m : ℝ) = ((1 + m * r : ℕ) : ℝ) := by
          have hcast : ((2 ^ m : ℕ) : ℝ) = (expFn m : ℝ) + ((1 + m * r : ℕ) : ℝ) := by
            exact_mod_cast hnat_split
          linarith
        field_simp [hexp_pos.ne']
        exact hsub
      have hprod_le : (r : ℝ) * ((1 + m * r : ℕ) : ℝ) ≤ (expFn m : ℝ) * Real.log 2 := by
        have hnat_bound : 2 * (r * (1 + m * r)) ≤ expFn m := by
          have h2r : 2 * (r * (1 + m * r)) = 2 * r * (1 + m * r) := by ring
          omega
        have hreal_bound : 2 * ((r : ℝ) * ((1 + m * r : ℕ) : ℝ)) ≤ (expFn m : ℝ) := by
          exact_mod_cast hnat_bound
        nlinarith
      have hdiff : (r : ℝ) * ((m : ℝ) - Real.logb 2 (expFn m : ℝ)) ≤ 1 := by
        rw [hm_logb, Real.logb, Real.logb, ← sub_div,
          ← Real.log_div (by positivity) hexp_pos.ne', mul_div_assoc', div_le_iff₀ hln2_pos,
          one_mul]
        have hmul := mul_le_mul_of_nonneg_left hlog_div hr_pos.le
        rw [mul_div_assoc'] at hmul
        exact hmul.trans ((div_le_iff₀ hexp_pos).mpr (by linarith [hprod_le]))
      linarith
  have hk_bound : ((2 ^ m : ℕ) : ℝ) ≤
      Real.logb 2 (seq t : ℝ) + (r : ℝ) * Real.logb 2 (Real.logb 2 (seq t : ℝ)) + 2 := by
    rw [hlog_seq]
    linarith
  have hcap_real : (minCoverCapacity (seq t) lam : ℝ) ≤
      (seq t : ℝ) * ((2 ^ m : ℕ) : ℝ) := by
    exact_mod_cast hcap_nat
  exact hcap_real.trans (mul_le_mul_of_nonneg_left hk_bound (Nat.cast_nonneg _))

/-- Companion formulation of `infinite_minCoverCapacity_le_bch` written directly with the real
floor `⌊((lam : ℝ) - 1) / 2⌋` for every fixed `lam : ℕ`. -/
theorem infinite_minCoverCapacity_le_bch_floor (lam : ℕ) :
    {n : ℕ | 2 ≤ n ∧ (minCoverCapacity n lam : ℝ) ≤
      (n : ℝ) * (Real.logb 2 (n : ℝ) +
        (⌊((lam : ℝ) - 1) / 2⌋ : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) + 2)}.Infinite := by
  rcases eq_or_ne lam 0 with rfl | hlam0
  · let seq0 : ℕ → ℕ := fun t ↦ 2 ^ (2 ^ (t + 2))
    have hstrict : StrictMono seq0 := fun a b hab ↦
      Nat.pow_lt_pow_right (by norm_num)
        (Nat.pow_lt_pow_right (by norm_num) (Nat.add_lt_add_right hab 2))
    refine Set.infinite_of_injective_forall_mem hstrict.injective fun t ↦ ?_
    have hexp_ge : 4 ≤ 2 ^ (t + 2) := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hseq2 : 2 ≤ seq0 t := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 ^ (t + 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨hseq2, ?_⟩
    rw [minCoverCapacity_zero_right, Nat.cast_zero]
    have hfloor : ⌊((0 : ℝ) - 1) / 2⌋ = -1 := by norm_num
    have hlog1 : Real.logb 2 (seq0 t : ℝ) = ((2 ^ (t + 2) : ℕ) : ℝ) := by
      change Real.logb 2 (((2 ^ (2 ^ (t + 2)) : ℕ) : ℝ)) = ((2 ^ (t + 2) : ℕ) : ℝ)
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one]
    have hlog2 : Real.logb 2 (((2 ^ (t + 2) : ℕ) : ℝ)) = ((t + 2 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one]
    have hle_pow : t + 2 ≤ 2 ^ (t + 2) := Nat.le_of_lt Nat.lt_two_pow_self
    have hle_real : ((t + 2 : ℕ) : ℝ) ≤ ((2 ^ (t + 2) : ℕ) : ℝ) := Nat.cast_le.mpr hle_pow
    rw [hfloor, hlog1, hlog2, Int.cast_neg, Int.cast_one]
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    linarith
  · have hlam1 : 1 ≤ lam := Nat.pos_of_ne_zero hlam0
    obtain ⟨m, rfl⟩ : ∃ m, lam = m + 1 := ⟨lam - 1, by omega⟩
    have hfloor : (⌊(m : ℝ) / 2⌋ : ℝ) = ((m / 2 : ℕ) : ℝ) := by
      have hf : ⌊(m : ℝ) / (2 : ℕ)⌋ = ((m / 2 : ℕ) : ℤ) := by
        rw [Int.floor_div_natCast, Int.floor_natCast]
        rfl
      rw [show ((m : ℝ) / 2) = (m : ℝ) / (2 : ℕ) by norm_num, hf, Int.cast_natCast]
    simpa [hfloor] using infinite_minCoverCapacity_le_bch hlam1

end Papers.arxiv_2307_16784
