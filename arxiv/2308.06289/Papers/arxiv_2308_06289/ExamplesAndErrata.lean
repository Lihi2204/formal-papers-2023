module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qi-Yang Zheng, "Fibonacci-like property of partition function", arXiv:2308.06289 (2023-08-10),
https://arxiv.org/abs/2308.06289. Original paper copyright (c) 2023 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2308_06289/README.md. -/

public import Papers.arxiv_2308_06289.MainTheorems

/-!
# Numerical Examples, Non-Vacuity Witnesses, and Errata Counterexamples

Formalizes the concrete $n = 29$ numerical example (`main.tex`, Section 1, lines 124–134),
non-vacuity witnesses for the main theorems, and compiling counterexamples for both verified
discrepancies in Qi-Yang Zheng, *"Fibonacci-like property of partition function"*
(`arXiv:2308.06289`, `2023-08-10`):

1. **Concrete $n = 29$ numerical example (`Nat.Partition.card_partition_twentySeven_to_twentyNine`,
   `Nat.Partition.card_restricted_twentyNine_example`)**:
   verifies $p(27) = 3010$, $p(28) = 3718$, $p(29) = 4565$, and
   $p(29 \mid \mathrm{parts} \not\equiv 12, 15, 27 \pmod{27}) = 4133$,
   $p(28 \mid \mathrm{parts} \not\equiv 6, 21, 27 \pmod{27}) = 2701$,
   $p(27 \mid \mathrm{parts} \not\equiv 3, 24, 27 \pmod{27}) = 1432$ ($4133 = 2701 + 1432$).
2. **Non-vacuity witnesses**:
   * `Nat.Partition.card_restricted_fibonacci_like_witness_two`: $n = 2$ yields $2 = 1 + 1$.
   * `Nat.Partition.card_restricted_seventyFive_witness_seven`: $m = 2$, $n = 7$ yields
     $15 = 11 + 7 - 2 - 1$.
3. **Compiling counterexamples (`README.md#formalization-notes`)**:
   * `Nat.Partition.erratum_line170_counterexample_at_zero` and
     `Nat.Partition.erratum_line170_counterexample_m1_zero`: the zero-extended recurrence
     of `main.tex` line 170 evaluates to $1 \ne 0$ at $n = 0$ for every $m \ge 1$.
   * `PowerSeries.erratum_line317_formal_coeff_twelve_ne` and
     `QSeries.erratum_line317_analytic_real_ne`: the $i = 0$ product index typo (`n = 1` instead
     of `n = 0`) on `main.tex` line 317 makes `[X^12]` fail (`-1 ≠ 0` in `ℤ⟦X⟧`) and breaks
     equality at `q = 1 / 2` in `ℝ`.

## Main declarations

* `Nat.Partition.partitionTableLtThirty`
* `Nat.Partition.card_partition_eq_of_lt_thirty`
* `Nat.Partition.card_partition_twentySeven_to_twentyNine`
* `Nat.Partition.card_restricted_twentyNine_example`
* `Nat.Partition.card_restricted_fibonacci_like_witness_two`
* `Nat.Partition.card_restricted_seventyFive_witness_seven`
* `Nat.Partition.erratum_line170_counterexample_at_zero`
* `Nat.Partition.erratum_line170_counterexample_m1_zero`
* `PowerSeries.line317ErroneousRHS`, `PowerSeries.erratum_line317_formal_coeff_twelve_ne`
* `QSeries.line317ErroneousAnalyticRHS`, `QSeries.erratum_line317_analytic_real_ne`

## Source correspondence

* Section 1 numerical example (`n = 29`, `main.tex`, lines 124–134):
  `Nat.Partition.card_partition_twentySeven_to_twentyNine`,
  `Nat.Partition.card_restricted_twentyNine_example`.
* Section 1 non-vacuity checks: `Nat.Partition.card_restricted_fibonacci_like_witness_two`,
  `Nat.Partition.card_restricted_seventyFive_witness_seven`.
* Section 1 line 170 discrepancy: `Nat.Partition.erratum_line170_counterexample_at_zero`,
  `Nat.Partition.erratum_line170_counterexample_m1_zero`.
* Section 2 line 317 discrepancy: `PowerSeries.erratum_line317_formal_coeff_twelve_ne`,
  `QSeries.erratum_line317_analytic_real_ne`.
-/

@[expose] public section

open scoped PowerSeries PowerSeries.WithPiTopology Finset

namespace Papers.arxiv_2308_06289

namespace Partition

open Nat.Partition

/-- Lookup table of the integer partition numbers $p(n)$ for $0 \le n < 30$ (and $0$ for
$n \ge 30$). -/
def partitionTableLtThirty (n : ℕ) : ℕ :=
  ([1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792,
    1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565] : List ℕ).getD n 0

/-- Definitional unfolding of `Nat.Partition.partitionTableLtThirty`. -/
lemma partitionTableLtThirty_def (n : ℕ) :
    partitionTableLtThirty n =
      ([1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792,
        1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565] : List ℕ).getD n 0 :=
  rfl

private lemma partitionTableLtThirty_small_vals :
    partitionTableLtThirty 0 = 1 ∧ partitionTableLtThirty 1 = 1 ∧
      partitionTableLtThirty 2 = 2 ∧ partitionTableLtThirty 3 = 3 ∧
      partitionTableLtThirty 5 = 7 ∧ partitionTableLtThirty 6 = 11 ∧
      partitionTableLtThirty 7 = 15 ∧ partitionTableLtThirty 14 = 135 ∧
      partitionTableLtThirty 17 = 297 ∧ partitionTableLtThirty 22 = 1002 ∧
      partitionTableLtThirty 24 = 1575 ∧ partitionTableLtThirty 27 = 3010 ∧
      partitionTableLtThirty 28 = 3718 ∧ partitionTableLtThirty 29 = 4565 := by
  decide

private lemma pentagonal_le_twentyNine_subset {n : ℕ} (hn : n < 30) {k : ℤ}
    (hk : pentagonal k ≤ n) : k ∈ Finset.Icc (-4 : ℤ) 4 := by
  have h2 := two_mul_natCast_pentagonal k
  have hk2 : k * (3 * k - 1) ≤ 58 := by
    have : (pentagonal k : ℤ) ≤ 29 := by exact_mod_cast hk.trans (by omega : n ≤ 29)
    linarith
  rw [Finset.mem_Icc]
  constructor <;> by_contra! hlt <;> nlinarith

private lemma pentagonal_vals :
    pentagonal (-4) = 26 ∧ pentagonal (-3) = 15 ∧ pentagonal (-2) = 7 ∧ pentagonal (-1) = 2 ∧
      pentagonal 0 = 0 ∧ pentagonal 1 = 1 ∧ pentagonal 2 = 5 ∧ pentagonal 3 = 12 ∧
      pentagonal 4 = 22 := by
  simp only [pentagonal_def]
  decide

private lemma sum_Icc_neg_four_four (f : ℤ → ℤ) :
    (∑ x ∈ Finset.Icc (-4 : ℤ) 4, f x) =
      f (-4) + f (-3) + f (-2) + f (-1) + f 0 + f 1 + f 2 + f 3 + f 4 := by
  have hIcc : Finset.Icc (-4 : ℤ) 4 = {-4, -3, -2, -1, 0, 1, 2, 3, 4} := by decide
  rw [hIcc]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

private lemma card_partition_recurrence_lt_thirty {n : ℕ} (hn1 : 1 ≤ n) (hn30 : n < 30) :
    (Fintype.card n.Partition : ℤ) =
      (if 1 ≤ n then (Fintype.card (n - 1).Partition : ℤ) else 0) +
      (if 2 ≤ n then (Fintype.card (n - 2).Partition : ℤ) else 0) -
      (if 5 ≤ n then (Fintype.card (n - 5).Partition : ℤ) else 0) -
      (if 7 ≤ n then (Fintype.card (n - 7).Partition : ℤ) else 0) +
      (if 12 ≤ n then (Fintype.card (n - 12).Partition : ℤ) else 0) +
      (if 15 ≤ n then (Fintype.card (n - 15).Partition : ℤ) else 0) -
      (if 22 ≤ n then (Fintype.card (n - 22).Partition : ℤ) else 0) -
      (if 26 ≤ n then (Fintype.card (n - 26).Partition : ℤ) else 0) := by
  have hrec := card_partition_eq_sum_neg_negOnePow hn1
  have hsub :
      (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n) =
        (Finset.Icc (-4 : ℤ) 4).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨_, hne, hle⟩
      exact ⟨Finset.mem_Icc.mp (pentagonal_le_twentyNine_subset hn30 hle), hne, hle⟩
    · rintro ⟨hk4, hne, hle⟩
      have hna := natAbs_le_of_pentagonal_le hle
      exact ⟨⟨by omega, by omega⟩, hne, hle⟩
  rw [hsub, Finset.sum_filter, sum_Icc_neg_four_four] at hrec
  obtain ⟨pm4, pm3, pm2, pm1, _, p1, p2, p3, p4⟩ := pentagonal_vals
  rw [pm4, pm3, pm2, pm1, p1, p2, p3, p4] at hrec
  have hn4 : ((-4 : ℤ)).negOnePow = (1 : ℤˣ) := by decide
  have hn3 : ((-3 : ℤ)).negOnePow = (-1 : ℤˣ) := by decide
  have hn2 : ((-2 : ℤ)).negOnePow = (1 : ℤˣ) := by decide
  have hn1' : ((-1 : ℤ)).negOnePow = (-1 : ℤˣ) := by decide
  have hp1 : ((1 : ℤ)).negOnePow = (-1 : ℤˣ) := by decide
  have hp2 : ((2 : ℤ)).negOnePow = (1 : ℤˣ) := by decide
  have hp3 : ((3 : ℤ)).negOnePow = (-1 : ℤˣ) := by decide
  have hp4 : ((4 : ℤ)).negOnePow = (1 : ℤˣ) := by decide
  have hne4 : (-4 : ℤ) ≠ 0 := by decide
  have hne3 : (-3 : ℤ) ≠ 0 := by decide
  have hne2 : (-2 : ℤ) ≠ 0 := by decide
  have hne1 : (-1 : ℤ) ≠ 0 := by decide
  have hpe1 : (1 : ℤ) ≠ 0 := by decide
  have hpe2 : (2 : ℤ) ≠ 0 := by decide
  have hpe3 : (3 : ℤ) ≠ 0 := by decide
  have hpe4 : (4 : ℤ) ≠ 0 := by decide
  simp only [hn4, hn3, hn2, hn1', hp1, hp2, hp3, hp4, hne4, hne3, hne2, hne1, hpe1, hpe2, hpe3,
    hpe4, not_false_eq_true, true_and, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
    Units.val_one, Units.val_neg, neg_neg, neg_mul, one_mul] at hrec
  have hni : ∀ (p : Prop) [Decidable p] (x : ℤ), (if p then -x else 0) = -(if p then x else 0) :=
    fun p _ x ↦ by split_ifs <;> simp
  simp only [hni] at hrec
  rw [hrec]
  ring

private lemma partitionTableLtThirty_recurrence_ok :
    ∀ n : Fin 30, 1 ≤ n.1 →
      (partitionTableLtThirty n.1 : ℤ) =
        (if 1 ≤ n.1 then (partitionTableLtThirty (n.1 - 1) : ℤ) else 0) +
        (if 2 ≤ n.1 then (partitionTableLtThirty (n.1 - 2) : ℤ) else 0) -
        (if 5 ≤ n.1 then (partitionTableLtThirty (n.1 - 5) : ℤ) else 0) -
        (if 7 ≤ n.1 then (partitionTableLtThirty (n.1 - 7) : ℤ) else 0) +
        (if 12 ≤ n.1 then (partitionTableLtThirty (n.1 - 12) : ℤ) else 0) +
        (if 15 ≤ n.1 then (partitionTableLtThirty (n.1 - 15) : ℤ) else 0) -
        (if 22 ≤ n.1 then (partitionTableLtThirty (n.1 - 22) : ℤ) else 0) -
        (if 26 ≤ n.1 then (partitionTableLtThirty (n.1 - 26) : ℤ) else 0) := by
  decide

/-- Verified exact values of the partition function $p(n)$ for all $n < 30$. -/
theorem card_partition_eq_of_lt_thirty :
    ∀ n : ℕ, n < 30 → Fintype.card n.Partition = partitionTableLtThirty n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn30
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · rw [partitionTableLtThirty_small_vals.1]
      exact Fintype.card_unique
    · refine Int.ofNat.inj ?_
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, card_partition_recurrence_lt_thirty hn1 hn30,
        partitionTableLtThirty_recurrence_ok ⟨n, hn30⟩ hn1]
      have hsub : ∀ d : ℕ, 1 ≤ d →
          (if d ≤ n then (Fintype.card (n - d).Partition : ℤ) else 0) =
            if d ≤ n then (partitionTableLtThirty (n - d) : ℤ) else 0 := fun d hd ↦ by
        split_ifs with hdn
        · rw [ih (n - d) (by omega) (by omega)]
        · rfl
      rw [hsub 1 (by omega), hsub 2 (by omega), hsub 5 (by omega), hsub 7 (by omega),
        hsub 12 (by omega), hsub 15 (by omega), hsub 22 (by omega), hsub 26 (by omega)]

/-- Verification of the partition values cited in the $n = 29$ example (`main.tex`, line 124):
$p(27) = 3010$, $p(28) = 3718$, and $p(29) = 4565$. -/
theorem card_partition_twentySeven_to_twentyNine :
    Fintype.card (27 : ℕ).Partition = 3010 ∧
      Fintype.card (28 : ℕ).Partition = 3718 ∧
      Fintype.card (29 : ℕ).Partition = 4565 := by
  have h := partitionTableLtThirty_small_vals
  refine ⟨?_, ?_, ?_⟩
  · rw [card_partition_eq_of_lt_thirty 27 (by omega), h.2.2.2.2.2.2.2.2.2.2.2.1]
  · rw [card_partition_eq_of_lt_thirty 28 (by omega), h.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · rw [card_partition_eq_of_lt_thirty 29 (by omega), h.2.2.2.2.2.2.2.2.2.2.2.2.2]

private lemma X_pow_dvd_one_sub_triple {d a b n : ℕ} (h1 : d ≤ 27 * (n + 1))
    (h2 : d ≤ 27 * n + a) (h3 : d ≤ 27 * n + b) :
    (PowerSeries.X : ℤ⟦X⟧) ^ d ∣
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (27 * (n + 1))) *
        (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (27 * n + a)) *
        (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (27 * n + b)) - 1 := by
  have hd1 : (PowerSeries.X : ℤ⟦X⟧) ^ d ∣ (PowerSeries.X : ℤ⟦X⟧) ^ (27 * (n + 1)) :=
    pow_dvd_pow _ h1
  have hd2 : (PowerSeries.X : ℤ⟦X⟧) ^ d ∣ (PowerSeries.X : ℤ⟦X⟧) ^ (27 * n + a) :=
    pow_dvd_pow _ h2
  have hd3 : (PowerSeries.X : ℤ⟦X⟧) ^ d ∣ (PowerSeries.X : ℤ⟦X⟧) ^ (27 * n + b) :=
    pow_dvd_pow _ h3
  have hrew :
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (27 * (n + 1))) *
          (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (27 * n + a)) *
          (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (27 * n + b)) - 1 =
        -((PowerSeries.X : ℤ⟦X⟧) ^ (27 * (n + 1)) *
          ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ (27 * n + a)) *
           (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (27 * n + b)))) -
          (PowerSeries.X : ℤ⟦X⟧) ^ (27 * n + a) *
            (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (27 * n + b)) -
          (PowerSeries.X : ℤ⟦X⟧) ^ (27 * n + b) := by
    ring
  rw [hrew]
  exact _root_.dvd_sub (_root_.dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left hd1 _))
    (dvd_mul_of_dvd_left hd2 _)) hd3

private lemma coeff_restrictedSeries_mod27_of_lt_thirty {a b d : ℕ} (ha : 3 ≤ a) (hab : a < b)
    (hsum : a + b = 27) (hd : d < 30) :
    (#(restricted d fun k ↦ ¬ k ≡ 0 [MOD 27] ∧ ¬ k ≡ a [MOD 27] ∧ ¬ k ≡ b [MOD 27]) : ℤ) =
      (Fintype.card d.Partition : ℤ) -
        (if a ≤ d then (Fintype.card (d - a).Partition : ℤ) else 0) -
        (if b ≤ d then (Fintype.card (d - b).Partition : ℤ) else 0) := by
  have hb27 : b < 27 := by omega
  have hgen := partitionSeries_mul_tprod_eq_restrictedSeries ℤ (M := 27) (a := a) (b := b)
    (by omega) hab hb27 (P := fun k ↦ ¬ k ≡ 0 [MOD 27] ∧ ¬ k ≡ a [MOD 27] ∧ ¬ k ≡ b [MOD 27])
    fun _ ↦ Iff.rfl
  let g : ℕ → ℤ⟦X⟧ := fun n ↦
    (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (27 * (n + 1))) *
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (27 * n + a)) *
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (27 * n + b))
  have hp_tail := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
      (R := ℤ) (fun d' : ℕ ↦ if d' < 30 then ∅ else Finset.range (d' + 1))
      (g := fun n : ℕ ↦ g (n + 1)) fun d' n hn ↦ by
        dsimp only [g]
        split_ifs at hn with hd'
        · exact X_pow_dvd_one_sub_triple (by omega) (by omega) (by omega)
        · have hle : d' + 1 ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
          exact X_pow_dvd_one_sub_triple (by nlinarith) (by nlinarith) (by nlinarith)
  have hsplit : (∏' n : ℕ, g n) = g 0 * ∏' n : ℕ, g (n + 1) :=
    tprod_eq_zero_mul' hp_tail.multipliable
  have htail_dvd : (PowerSeries.X : ℤ⟦X⟧) ^ 30 ∣ (∏' n : ℕ, g (n + 1)) - 1 := by
    rw [hp_tail.tprod_eq, PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [map_sub, PowerSeries.coeff_mk, ite_eq_left hk, Finset.prod_empty, PowerSeries.coeff_one]
    simp only [sub_self]
  have hg0_dvd : (PowerSeries.X : ℤ⟦X⟧) ^ 30 ∣
      g 0 - (1 - PowerSeries.X ^ a - PowerSeries.X ^ b) := by
    have hpoly : g 0 - (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a - PowerSeries.X ^ b) =
        (PowerSeries.X : ℤ⟦X⟧) ^ (27 + a) + PowerSeries.X ^ (27 + b) - PowerSeries.X ^ 54 := by
      have habX : (PowerSeries.X : ℤ⟦X⟧) ^ a * PowerSeries.X ^ b = PowerSeries.X ^ 27 := by
        rw [← pow_add, hsum]
      have h27a : (PowerSeries.X : ℤ⟦X⟧) ^ 27 * PowerSeries.X ^ a = PowerSeries.X ^ (27 + a) :=
        (pow_add _ 27 a).symm
      have h27b : (PowerSeries.X : ℤ⟦X⟧) ^ 27 * PowerSeries.X ^ b = PowerSeries.X ^ (27 + b) :=
        (pow_add _ 27 b).symm
      have h2727 : (PowerSeries.X : ℤ⟦X⟧) ^ 27 * PowerSeries.X ^ 27 = PowerSeries.X ^ 54 := by
        rw [← pow_add]
      dsimp only [g]
      simp only [mul_zero, zero_add, mul_one]
      calc (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 27) * (1 - PowerSeries.X ^ a) *
              (1 - PowerSeries.X ^ b) -
            (1 - PowerSeries.X ^ a - PowerSeries.X ^ b)
          = (1 - PowerSeries.X ^ 27) *
              (1 - PowerSeries.X ^ a - PowerSeries.X ^ b + PowerSeries.X ^ a * PowerSeries.X ^ b) -
              (1 - PowerSeries.X ^ a - PowerSeries.X ^ b) := by ring
        _ = (1 - PowerSeries.X ^ 27) *
              (1 - PowerSeries.X ^ a - PowerSeries.X ^ b + PowerSeries.X ^ 27) -
              (1 - PowerSeries.X ^ a - PowerSeries.X ^ b) := by rw [habX]
        _ = PowerSeries.X ^ 27 * PowerSeries.X ^ a + PowerSeries.X ^ 27 * PowerSeries.X ^ b -
              PowerSeries.X ^ 27 * PowerSeries.X ^ 27 := by ring
        _ = _ := by rw [h27a, h27b, h2727]
    rw [hpoly]
    exact _root_.dvd_sub (dvd_add (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega)))
      (pow_dvd_pow _ (by omega))
  have hdvd_prod : (PowerSeries.X : ℤ⟦X⟧) ^ 30 ∣
      (∏' n : ℕ, g n) - (1 - PowerSeries.X ^ a - PowerSeries.X ^ b) := by
    rw [hsplit, show g 0 * (∏' n : ℕ, g (n + 1)) - (1 - PowerSeries.X ^ a - PowerSeries.X ^ b) =
      g 0 * ((∏' n : ℕ, g (n + 1)) - 1) +
        (g 0 - (1 - PowerSeries.X ^ a - PowerSeries.X ^ b)) by ring]
    exact dvd_add (dvd_mul_of_dvd_right htail_dvd _) hg0_dvd
  have hdvd_tot : (PowerSeries.X : ℤ⟦X⟧) ^ 30 ∣
      restrictedSeries ℤ (fun k ↦ ¬ k ≡ 0 [MOD 27] ∧ ¬ k ≡ a [MOD 27] ∧ ¬ k ≡ b [MOD 27]) -
        partitionSeries ℤ * (1 - PowerSeries.X ^ a - PowerSeries.X ^ b) := by
    rw [← hgen, ← mul_sub]
    exact dvd_mul_of_dvd_right hdvd_prod _
  have hcoeff_eq := PowerSeries.X_pow_dvd_iff.mp hdvd_tot d hd
  rw [map_sub, sub_eq_zero, coeff_restrictedSeries] at hcoeff_eq
  rw [hcoeff_eq, mul_sub, mul_sub, mul_one, map_sub, map_sub, coeff_partitionSeries,
    mul_comm (partitionSeries ℤ), mul_comm (partitionSeries ℤ),
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  simp only [coeff_partitionSeries]

private lemma card_restricted_modEq_self' {M a b n : ℕ} :
    #(restricted n fun k ↦ ¬ k ≡ a [MOD M] ∧ ¬ k ≡ b [MOD M] ∧ ¬ k ≡ M [MOD M]) =
      #(restricted n fun k ↦ ¬ k ≡ 0 [MOD M] ∧ ¬ k ≡ a [MOD M] ∧ ¬ k ≡ b [MOD M]) := by
  congr 1
  ext p
  simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hp k hk ↦ ?_, fun hp k hk ↦ ?_⟩
  · have h := hp k hk
    have h0 : k ≡ 0 [MOD M] ↔ k ≡ M [MOD M] := by
      simp only [Nat.ModEq, Nat.zero_mod, Nat.mod_self]
    tauto
  · have h := hp k hk
    have h0 : k ≡ 0 [MOD M] ↔ k ≡ M [MOD M] := by
      simp only [Nat.ModEq, Nat.zero_mod, Nat.mod_self]
    tauto

/-- Verification of the restricted partition counts in the $n = 29$ example (`main.tex`,
lines 129–131):
$p(29 \mid \mathrm{parts} \not\equiv 12, 15, 27 \pmod{27}) = 4133$,
$p(28 \mid \mathrm{parts} \not\equiv 6, 21, 27 \pmod{27}) = 2701$, and
$p(27 \mid \mathrm{parts} \not\equiv 3, 24, 27 \pmod{27}) = 1432$. -/
theorem card_restricted_twentyNine_example :
    #(restricted 29 fun k ↦ ¬ k ≡ 12 [MOD 27] ∧ ¬ k ≡ 15 [MOD 27] ∧ ¬ k ≡ 27 [MOD 27]) = 4133 ∧
      #(restricted 28 fun k ↦ ¬ k ≡ 6 [MOD 27] ∧ ¬ k ≡ 21 [MOD 27] ∧ ¬ k ≡ 27 [MOD 27]) = 2701 ∧
      #(restricted 27 fun k ↦ ¬ k ≡ 3 [MOD 27] ∧ ¬ k ≡ 24 [MOD 27] ∧ ¬ k ≡ 27 [MOD 27]) = 1432 ∧
      4133 = 2701 + 1432 := by
  have hcard := card_partition_eq_of_lt_thirty
  have ht := partitionTableLtThirty_small_vals
  have h0 := coeff_restrictedSeries_mod27_of_lt_thirty (a := 12) (b := 15) (d := 29)
    (by omega) (by omega) rfl (by omega)
  have h1 := coeff_restrictedSeries_mod27_of_lt_thirty (a := 6) (b := 21) (d := 28)
    (by omega) (by omega) rfl (by omega)
  have h2 := coeff_restrictedSeries_mod27_of_lt_thirty (a := 3) (b := 24) (d := 27)
    (by omega) (by omega) rfl (by omega)
  rw [card_restricted_modEq_self' (M := 27), card_restricted_modEq_self' (M := 27),
    card_restricted_modEq_self' (M := 27)]
  have hp29 : Fintype.card (29 : ℕ).Partition = 4565 :=
    (hcard 29 (by omega)).trans ht.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hp28 : Fintype.card (28 : ℕ).Partition = 3718 :=
    (hcard 28 (by omega)).trans ht.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp27 : Fintype.card (27 : ℕ).Partition = 3010 :=
    (hcard 27 (by omega)).trans ht.2.2.2.2.2.2.2.2.2.2.2.1
  have hp24 : Fintype.card (24 : ℕ).Partition = 1575 :=
    (hcard 24 (by omega)).trans ht.2.2.2.2.2.2.2.2.2.2.1
  have hp22 : Fintype.card (22 : ℕ).Partition = 1002 :=
    (hcard 22 (by omega)).trans ht.2.2.2.2.2.2.2.2.2.1
  have hp17 : Fintype.card (17 : ℕ).Partition = 297 :=
    (hcard 17 (by omega)).trans ht.2.2.2.2.2.2.2.2.1
  have hp14 : Fintype.card (14 : ℕ).Partition = 135 :=
    (hcard 14 (by omega)).trans ht.2.2.2.2.2.2.2.1
  have hp7 : Fintype.card (7 : ℕ).Partition = 15 :=
    (hcard 7 (by omega)).trans ht.2.2.2.2.2.2.1
  have hp3 : Fintype.card (3 : ℕ).Partition = 3 :=
    (hcard 3 (by omega)).trans ht.2.2.2.1
  rw [hp29, hp17, hp14] at h0
  rw [hp28, hp22, hp7] at h1
  rw [hp27, hp24, hp3] at h2
  simp only [show 12 ≤ 29 by decide, show 15 ≤ 29 by decide, ↓reduceIte] at h0
  simp only [show 6 ≤ 28 by decide, show 21 ≤ 28 by decide, ↓reduceIte] at h1
  simp only [show 3 ≤ 27 by decide, show 24 ≤ 27 by decide, ↓reduceIte] at h2
  refine ⟨by omega, by omega, by omega, rfl⟩

private lemma card_restricted_eq_card_of_forall {n : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ k : ℕ, 1 ≤ k → k ≤ n → P k) :
    #(restricted n P) = Fintype.card n.Partition := by
  have heq : restricted n P = Finset.univ := by
    ext p
    simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro k hk
    exact hP k (p.parts_pos hk) (le_of_mem_parts hk)
  rw [heq, Finset.card_univ]

/-- Non-vacuity witness for `card_restricted_fibonacci_like` at $n = 2$:
$2 = 1 + 1$ with all restricted partition counts nonzero. -/
theorem card_restricted_fibonacci_like_witness_two :
    #(restricted 2 fun k ↦ ¬ k ≡ 12 [MOD 27] ∧ ¬ k ≡ 15 [MOD 27] ∧ ¬ k ≡ 27 [MOD 27]) = 2 ∧
      #(restricted 1 fun k ↦ ¬ k ≡ 6 [MOD 27] ∧ ¬ k ≡ 21 [MOD 27] ∧ ¬ k ≡ 27 [MOD 27]) = 1 ∧
      #(restricted 0 fun k ↦ ¬ k ≡ 3 [MOD 27] ∧ ¬ k ≡ 24 [MOD 27] ∧ ¬ k ≡ 27 [MOD 27]) = 1 := by
  have hcard := card_partition_eq_of_lt_thirty
  have ht := partitionTableLtThirty_small_vals
  have w2 : #(restricted 2 fun k ↦
      ¬ k ≡ 12 [MOD 27] ∧ ¬ k ≡ 15 [MOD 27] ∧ ¬ k ≡ 27 [MOD 27]) =
      Fintype.card (2 : ℕ).Partition :=
    card_restricted_eq_card_of_forall fun k hk1 hk2 ↦ by simp only [Nat.ModEq]; omega
  have w1 : #(restricted 1 fun k ↦
      ¬ k ≡ 6 [MOD 27] ∧ ¬ k ≡ 21 [MOD 27] ∧ ¬ k ≡ 27 [MOD 27]) =
      Fintype.card (1 : ℕ).Partition :=
    card_restricted_eq_card_of_forall fun k hk1 hk2 ↦ by simp only [Nat.ModEq]; omega
  have w0 : #(restricted 0 fun k ↦
      ¬ k ≡ 3 [MOD 27] ∧ ¬ k ≡ 24 [MOD 27] ∧ ¬ k ≡ 27 [MOD 27]) =
      Fintype.card (0 : ℕ).Partition :=
    card_restricted_eq_card_of_forall fun k hk1 hk2 ↦ by omega
  rw [w2, w1, w0, hcard 2 (by omega), hcard 1 (by omega), hcard 0 (by omega),
    ht.1, ht.2.1, ht.2.2.1]
  exact ⟨rfl, rfl, rfl⟩

/-- Non-vacuity witness for `card_restricted_seventyFive` ($m = 2$, $n = 7$):
$15 = 11 + 7 - 2 - 1$ with all five restricted partition counts positive. -/
theorem card_restricted_seventyFive_witness_seven :
    #(restricted 7 fun k ↦ ¬ k ≡ 35 [MOD 75] ∧ ¬ k ≡ 40 [MOD 75] ∧ ¬ k ≡ 75 [MOD 75]) = 15 ∧
      #(restricted 6 fun k ↦ ¬ k ≡ 25 [MOD 75] ∧ ¬ k ≡ 50 [MOD 75] ∧ ¬ k ≡ 75 [MOD 75]) = 11 ∧
      #(restricted 5 fun k ↦ ¬ k ≡ 20 [MOD 75] ∧ ¬ k ≡ 55 [MOD 75] ∧ ¬ k ≡ 75 [MOD 75]) = 7 ∧
      #(restricted 2 fun k ↦ ¬ k ≡ 10 [MOD 75] ∧ ¬ k ≡ 65 [MOD 75] ∧ ¬ k ≡ 75 [MOD 75]) = 2 ∧
      #(restricted 0 fun k ↦ ¬ k ≡ 5 [MOD 75] ∧ ¬ k ≡ 70 [MOD 75] ∧ ¬ k ≡ 75 [MOD 75]) = 1 := by
  have hcard := card_partition_eq_of_lt_thirty
  have ht := partitionTableLtThirty_small_vals
  have w7 : #(restricted 7 fun k ↦
      ¬ k ≡ 35 [MOD 75] ∧ ¬ k ≡ 40 [MOD 75] ∧ ¬ k ≡ 75 [MOD 75]) =
      Fintype.card (7 : ℕ).Partition :=
    card_restricted_eq_card_of_forall fun k hk1 hk2 ↦ by simp only [Nat.ModEq]; omega
  have w6 : #(restricted 6 fun k ↦
      ¬ k ≡ 25 [MOD 75] ∧ ¬ k ≡ 50 [MOD 75] ∧ ¬ k ≡ 75 [MOD 75]) =
      Fintype.card (6 : ℕ).Partition :=
    card_restricted_eq_card_of_forall fun k hk1 hk2 ↦ by simp only [Nat.ModEq]; omega
  have w5 : #(restricted 5 fun k ↦
      ¬ k ≡ 20 [MOD 75] ∧ ¬ k ≡ 55 [MOD 75] ∧ ¬ k ≡ 75 [MOD 75]) =
      Fintype.card (5 : ℕ).Partition :=
    card_restricted_eq_card_of_forall fun k hk1 hk2 ↦ by simp only [Nat.ModEq]; omega
  have w2 : #(restricted 2 fun k ↦
      ¬ k ≡ 10 [MOD 75] ∧ ¬ k ≡ 65 [MOD 75] ∧ ¬ k ≡ 75 [MOD 75]) =
      Fintype.card (2 : ℕ).Partition :=
    card_restricted_eq_card_of_forall fun k hk1 hk2 ↦ by simp only [Nat.ModEq]; omega
  have w0 : #(restricted 0 fun k ↦
      ¬ k ≡ 5 [MOD 75] ∧ ¬ k ≡ 70 [MOD 75] ∧ ¬ k ≡ 75 [MOD 75]) =
      Fintype.card (0 : ℕ).Partition :=
    card_restricted_eq_card_of_forall fun k hk1 hk2 ↦ by omega
  rw [w7, w6, w5, w2, w0, hcard 7 (by omega), hcard 6 (by omega), hcard 5 (by omega),
    hcard 2 (by omega), hcard 0 (by omega), ht.1, ht.2.2.1, ht.2.2.2.2.1,
    ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Counterexample for `main.tex`, Section 1, line 170 (`arXiv:2308.06289`): when extended by `0`
for negative arguments (`Int.extendZero`), the alternating restricted-partition recurrence at
`n = 0` equals `1 ≠ 0` for every `m : ℕ` (including all `m ≥ 1`). -/
theorem erratum_line170_counterexample_at_zero (m : ℕ) :
    Int.extendZero (fun k : ℕ ↦ (#(restricted k fun p ↦
        ¬ p ≡ 0 [MOD 3 * (2 * m + 1) ^ 2] ∧
        ¬ p ≡ (2 * m + 1) * (3 * m + 1) [MOD 3 * (2 * m + 1) ^ 2] ∧
        ¬ p ≡ (2 * m + 1) * (3 * m + 2) [MOD 3 * (2 * m + 1) ^ 2]) : ℤ)) 0 +
      ∑ i ∈ Finset.Icc 1 m, (-1 : ℤ) ^ i *
        (Int.extendZero (fun k : ℕ ↦ (#(restricted k fun p ↦
            ¬ p ≡ 0 [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ p ≡ (2 * m + 1) * (3 * m - 3 * i + 2) [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ p ≡ (2 * m + 1) * (3 * m + 3 * i + 1) [MOD 3 * (2 * m + 1) ^ 2]) : ℤ))
            (0 - (i * (3 * i - 1) / 2 : ℕ)) +
         Int.extendZero (fun k : ℕ ↦ (#(restricted k fun p ↦
            ¬ p ≡ 0 [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ p ≡ (2 * m + 1) * (3 * m - 3 * i + 1) [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ p ≡ (2 * m + 1) * (3 * m + 3 * i + 2) [MOD 3 * (2 * m + 1) ^ 2]) : ℤ))
            (0 - (i * (3 * i + 1) / 2 : ℕ))) = 1 ∧
    Int.extendZero (fun k : ℕ ↦ (#(restricted k fun p ↦
        ¬ p ≡ 0 [MOD 3 * (2 * m + 1) ^ 2] ∧
        ¬ p ≡ (2 * m + 1) * (3 * m + 1) [MOD 3 * (2 * m + 1) ^ 2] ∧
        ¬ p ≡ (2 * m + 1) * (3 * m + 2) [MOD 3 * (2 * m + 1) ^ 2]) : ℤ)) 0 +
      ∑ i ∈ Finset.Icc 1 m, (-1 : ℤ) ^ i *
        (Int.extendZero (fun k : ℕ ↦ (#(restricted k fun p ↦
            ¬ p ≡ 0 [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ p ≡ (2 * m + 1) * (3 * m - 3 * i + 2) [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ p ≡ (2 * m + 1) * (3 * m + 3 * i + 1) [MOD 3 * (2 * m + 1) ^ 2]) : ℤ))
            (0 - (i * (3 * i - 1) / 2 : ℕ)) +
         Int.extendZero (fun k : ℕ ↦ (#(restricted k fun p ↦
            ¬ p ≡ 0 [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ p ≡ (2 * m + 1) * (3 * m - 3 * i + 1) [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ p ≡ (2 * m + 1) * (3 * m + 3 * i + 2) [MOD 3 * (2 * m + 1) ^ 2]) : ℤ))
            (0 - (i * (3 * i + 1) / 2 : ℕ))) ≠ 0 := by
  have h := sum_extendZero_restricted_pentagonal_eq_ite m 0
  simp only [↓reduceIte] at h
  exact ⟨h, by omega⟩

/-- Concrete specialization at `m = 1, n = 0` of `erratum_line170_counterexample_at_zero`:
`p(0 | parts ≢ 12, 15, 27 mod 27) - (0 + 0) = 1 ≠ 0`. -/
theorem erratum_line170_counterexample_m1_zero :
    (#(restricted 0 fun k ↦ ¬ k ≡ 12 [MOD 27] ∧ ¬ k ≡ 15 [MOD 27] ∧ ¬ k ≡ 27 [MOD 27]) : ℤ) -
      (0 + 0) = 1 ∧
    (#(restricted 0 fun k ↦ ¬ k ≡ 12 [MOD 27] ∧ ¬ k ≡ 15 [MOD 27] ∧ ¬ k ≡ 27 [MOD 27]) : ℤ) -
      (0 + 0) ≠ 0 := by
  have w0 : #(restricted 0 fun k ↦
      ¬ k ≡ 12 [MOD 27] ∧ ¬ k ≡ 15 [MOD 27] ∧ ¬ k ≡ 27 [MOD 27]) =
      Fintype.card (0 : ℕ).Partition :=
    card_restricted_eq_card_of_forall fun k hk1 hk2 ↦ by omega
  rw [w0, card_partition_eq_of_lt_thirty 0 (by omega), partitionTableLtThirty_small_vals.1]
  decide

end Partition

namespace FormalSeries

open PowerSeries

/-- Formal power series expression literally printed on lines 317–322 of `main.tex`
(`arXiv:2308.06289`), where the `i = 0` infinite product starts at `n = 1` (`n + 1` in place of
`n`) instead of `n = 0`. -/
noncomputable def line317ErroneousRHS (R : Type*) [CommRing R] [TopologicalSpace R]
    (m : ℕ) : R⟦X⟧ :=
  (∏' n : ℕ,
    (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1) ^ 2 * (n + 2))) *
    (1 - X ^ (3 * (2 * m + 1) ^ 2 * (n + 1) + (2 * m + 1) * (3 * m + 1))) *
    (1 - X ^ (3 * (2 * m + 1) ^ 2 * (n + 1) + (2 * m + 1) * (3 * m + 2)))) +
  ∑ i ∈ Finset.Icc 1 m, (-1 : R⟦X⟧) ^ i *
    ((X : R⟦X⟧) ^ (i * (3 * i - 1) / 2) *
      (∏' n : ℕ,
        (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
        (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i + 2))) *
        (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i + 1)))) +
     (X : R⟦X⟧) ^ (i * (3 * i + 1) / 2) *
      (∏' n : ℕ,
        (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
        (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i + 1))) *
        (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i + 2)))))

/-- Definitional unfolding of `PowerSeries.line317ErroneousRHS`. -/
theorem line317ErroneousRHS_def (R : Type*) [CommRing R] [TopologicalSpace R] (m : ℕ) :
    line317ErroneousRHS R m =
      (∏' n : ℕ,
        (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1) ^ 2 * (n + 2))) *
        (1 - X ^ (3 * (2 * m + 1) ^ 2 * (n + 1) + (2 * m + 1) * (3 * m + 1))) *
        (1 - X ^ (3 * (2 * m + 1) ^ 2 * (n + 1) + (2 * m + 1) * (3 * m + 2)))) +
      ∑ i ∈ Finset.Icc 1 m, (-1 : R⟦X⟧) ^ i *
        ((X : R⟦X⟧) ^ (i * (3 * i - 1) / 2) *
          (∏' n : ℕ,
            (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
            (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i + 2))) *
            (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i + 1)))) +
         (X : R⟦X⟧) ^ (i * (3 * i + 1) / 2) *
          (∏' n : ℕ,
            (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
            (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i + 1))) *
            (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i + 2))))) :=
  rfl

private lemma X_pow_dvd_f12_sub_one {d n : ℕ} (hd : d ≤ 27 * (n + 1) + 12) :
    (X : ℤ⟦X⟧) ^ d ∣
      (1 - (X : ℤ⟦X⟧) ^ (27 * ((n + 1) + 1))) * (1 - (X : ℤ⟦X⟧) ^ (27 * (n + 1) + 12)) *
        (1 - (X : ℤ⟦X⟧) ^ (27 * (n + 1) + 15)) - 1 := by
  have hd1 : (X : ℤ⟦X⟧) ^ d ∣ (X : ℤ⟦X⟧) ^ (27 * ((n + 1) + 1)) := pow_dvd_pow _ (by omega)
  have hd2 : (X : ℤ⟦X⟧) ^ d ∣ (X : ℤ⟦X⟧) ^ (27 * (n + 1) + 12) := pow_dvd_pow _ hd
  have hd3 : (X : ℤ⟦X⟧) ^ d ∣ (X : ℤ⟦X⟧) ^ (27 * (n + 1) + 15) := pow_dvd_pow _ (by omega)
  rw [show (1 - (X : ℤ⟦X⟧) ^ (27 * ((n + 1) + 1))) * (1 - (X : ℤ⟦X⟧) ^ (27 * (n + 1) + 12)) *
      (1 - (X : ℤ⟦X⟧) ^ (27 * (n + 1) + 15)) - 1 =
    -(X ^ (27 * ((n + 1) + 1)) * ((1 - X ^ (27 * (n + 1) + 12)) *
      (1 - X ^ (27 * (n + 1) + 15)))) -
      X ^ (27 * (n + 1) + 12) * (1 - X ^ (27 * (n + 1) + 15)) -
      X ^ (27 * (n + 1) + 15) by ring]
  exact dvd_sub (dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left hd1 _))
    (dvd_mul_of_dvd_left hd2 _)) hd3

/-- Formal power series counterexample for `main.tex`, Section 2, line 317 (`arXiv:2308.06289`):
at `m = 1`, starting the `i = 0` product at `n = 1` instead of `n = 0` drops the factor
`(1 - X^27)(1 - X^12)(1 - X^15)`, changing the `[X^12]` coefficient from `-1` to `0`. -/
theorem erratum_line317_formal_coeff_twelve_ne :
    coeff 12 (pentagonalSeries ℤ) = -1 ∧
      coeff 12 (line317ErroneousRHS ℤ 1) = 0 ∧
      pentagonalSeries ℤ ≠ line317ErroneousRHS ℤ 1 := by
  have hp12 : pentagonal (3 : ℤ) = 12 := by simp only [pentagonal_def]; decide
  have hLHS : coeff 12 (pentagonalSeries ℤ) = -1 := by
    rw [← hp12, coeff_pentagonalSeries_pentagonal]
    decide
  let f : ℕ → ℤ⟦X⟧ := fun n ↦
    (1 - (X : ℤ⟦X⟧) ^ (27 * (n + 1))) * (1 - (X : ℤ⟦X⟧) ^ (27 * n + 12)) *
      (1 - (X : ℤ⟦X⟧) ^ (27 * n + 15))
  have hp_tail := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (R := ℤ)
    (fun d' ↦ Finset.range (d' + 1)) (g := fun n : ℕ ↦ f (n + 1)) fun d' n hn ↦ by
      have hle : d' + 1 ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
      exact X_pow_dvd_f12_sub_one (by nlinarith)
  have hsplit_prod : (∏' n : ℕ, f n) = f 0 * ∏' n : ℕ, f (n + 1) :=
    tprod_eq_zero_mul' hp_tail.multipliable
  have hcorr := pentagonalSeries_eq_sum_tripleProd ℤ 1
  have hdiff : pentagonalSeries ℤ - line317ErroneousRHS ℤ 1 = (f 0 - 1) * ∏' n : ℕ, f (n + 1) := by
    rw [hcorr, line317ErroneousRHS_def]
    have h0_eq :
        (∏' n : ℕ,
          (1 - (X : ℤ⟦X⟧) ^ (3 * (2 * 1 + 1) ^ 2 * (n + 1))) *
          (1 - X ^ (3 * (2 * 1 + 1) ^ 2 * n + (2 * 1 + 1) * (3 * 1 + 1))) *
          (1 - X ^ (3 * (2 * 1 + 1) ^ 2 * n + (2 * 1 + 1) * (3 * 1 + 2)))) =
        ∏' n : ℕ, f n := by
      refine tprod_congr fun n ↦ ?_
      dsimp only [f]
      have a1 : 3 * (2 * 1 + 1) ^ 2 * (n + 1) = 27 * (n + 1) := by ring
      have a2 : 3 * (2 * 1 + 1) ^ 2 * n + (2 * 1 + 1) * (3 * 1 + 1) = 27 * n + 12 := by ring
      have a3 : 3 * (2 * 1 + 1) ^ 2 * n + (2 * 1 + 1) * (3 * 1 + 2) = 27 * n + 15 := by ring
      rw [a1, a2, a3]
    have htail_eq :
        (∏' n : ℕ,
          (1 - (X : ℤ⟦X⟧) ^ (3 * (2 * 1 + 1) ^ 2 * (n + 2))) *
          (1 - X ^ (3 * (2 * 1 + 1) ^ 2 * (n + 1) + (2 * 1 + 1) * (3 * 1 + 1))) *
          (1 - X ^ (3 * (2 * 1 + 1) ^ 2 * (n + 1) + (2 * 1 + 1) * (3 * 1 + 2)))) =
        ∏' n : ℕ, f (n + 1) := by
      refine tprod_congr fun n ↦ ?_
      dsimp only [f]
      have a1 : 3 * (2 * 1 + 1) ^ 2 * (n + 2) = 27 * ((n + 1) + 1) := by ring
      have a2 : 3 * (2 * 1 + 1) ^ 2 * (n + 1) + (2 * 1 + 1) * (3 * 1 + 1) =
          27 * (n + 1) + 12 := by ring
      have a3 : 3 * (2 * 1 + 1) ^ 2 * (n + 1) + (2 * 1 + 1) * (3 * 1 + 2) =
          27 * (n + 1) + 15 := by ring
      rw [a1, a2, a3]
    rw [h0_eq, htail_eq, add_sub_add_right_eq_sub, hsplit_prod, sub_one_mul]
  have htail_dvd : (X : ℤ⟦X⟧) ^ 13 ∣ (∏' n : ℕ, f (n + 1)) - 1 := by
    have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (R := ℤ)
      (fun d' : ℕ ↦ if d' < 13 then ∅ else Finset.range (d' + 1))
      (g := fun n : ℕ ↦ f (n + 1)) fun d' n hn ↦ by
        dsimp only [f]
        split_ifs at hn with hd'
        · exact X_pow_dvd_f12_sub_one (by omega)
        · have hle : d' + 1 ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
          exact X_pow_dvd_f12_sub_one (by nlinarith)
    rw [hp.tprod_eq, X_pow_dvd_iff]
    intro k hk
    rw [map_sub, coeff_mk, ite_eq_left hk, Finset.prod_empty, coeff_one]
    simp only [sub_self]
  have hf0_dvd : (X : ℤ⟦X⟧) ^ 13 ∣ (f 0 - 1) - (-X ^ 12) := by
    have hpoly : (f 0 - 1) - (-X ^ 12 : ℤ⟦X⟧) =
        -(X ^ 15) + X ^ 39 + X ^ 42 - X ^ 54 := by
      have h12_15 : (X : ℤ⟦X⟧) ^ 12 * X ^ 15 = X ^ 27 := by rw [← pow_add]
      have h27_12 : (X : ℤ⟦X⟧) ^ 27 * X ^ 12 = X ^ 39 := by rw [← pow_add]
      have h27_15 : (X : ℤ⟦X⟧) ^ 27 * X ^ 15 = X ^ 42 := by rw [← pow_add]
      have h27_27 : (X : ℤ⟦X⟧) ^ 27 * X ^ 27 = X ^ 54 := by rw [← pow_add]
      dsimp only [f]
      rw [mul_zero, zero_add, zero_add, mul_one]
      calc ((1 - (X : ℤ⟦X⟧) ^ 27) * (1 - X ^ 12) * (1 - X ^ 15) - 1) - (-X ^ 12)
          = (1 - X ^ 27) * (1 - X ^ 12 - X ^ 15 + X ^ 12 * X ^ 15) - 1 + X ^ 12 := by ring
        _ = (1 - X ^ 27) * (1 - X ^ 12 - X ^ 15 + X ^ 27) - 1 + X ^ 12 := by rw [h12_15]
        _ = -(X ^ 15) + X ^ 27 * X ^ 12 + X ^ 27 * X ^ 15 - X ^ 27 * X ^ 27 := by ring
        _ = _ := by rw [h27_12, h27_15, h27_27]
    rw [hpoly]
    exact dvd_sub (dvd_add (dvd_add (dvd_neg.mpr (pow_dvd_pow _ (by omega)))
      (pow_dvd_pow _ (by omega))) (pow_dvd_pow _ (by omega))) (pow_dvd_pow _ (by omega))
  have hdvd_diff :
      (X : ℤ⟦X⟧) ^ 13 ∣ (pentagonalSeries ℤ - line317ErroneousRHS ℤ 1) - (-X ^ 12) := by
    rw [hdiff, show (f 0 - 1) * (∏' n : ℕ, f (n + 1)) - (-X ^ 12) =
      (f 0 - 1) * ((∏' n : ℕ, f (n + 1)) - 1) + ((f 0 - 1) - (-X ^ 12)) by ring]
    exact dvd_add (dvd_mul_of_dvd_right htail_dvd _) hf0_dvd
  have hc_diff := X_pow_dvd_iff.mp hdvd_diff 12 (by omega)
  rw [map_sub, sub_eq_zero, map_neg, coeff_X_pow_self, map_sub] at hc_diff
  have hRHS : coeff 12 (line317ErroneousRHS ℤ 1) = 0 := by linarith
  refine ⟨hLHS, hRHS, fun heq ↦ ?_⟩
  have h12 := congrArg (coeff 12) heq
  omega

end FormalSeries

namespace QSeries

/-- Analytic expression literally printed on lines 317–322 of `main.tex` (`arXiv:2308.06289`),
where the `i = 0` infinite product starts at `n = 1` (`n + 1` in place of `n`) instead of
`n = 0`. -/
noncomputable def line317ErroneousAnalyticRHS {𝕜 : Type*} [NormedField 𝕜] (m : ℕ) (q : 𝕜) : 𝕜 :=
  (∏' n : ℕ,
    (1 - q ^ (3 * (2 * m + 1) ^ 2 * (n + 2))) *
    (1 - q ^ (3 * (2 * m + 1) ^ 2 * (n + 1) + (2 * m + 1) * (3 * m + 1))) *
    (1 - q ^ (3 * (2 * m + 1) ^ 2 * (n + 1) + (2 * m + 1) * (3 * m + 2)))) +
  ∑ i ∈ Finset.Icc 1 m, (-1 : 𝕜) ^ i *
    (q ^ (i * (3 * i - 1) / 2) *
      (∏' n : ℕ,
        (1 - q ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
        (1 - q ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i + 2))) *
        (1 - q ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i + 1)))) +
     q ^ (i * (3 * i + 1) / 2) *
      (∏' n : ℕ,
        (1 - q ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
        (1 - q ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i + 1))) *
        (1 - q ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i + 2)))))

/-- Definitional unfolding of `QSeries.line317ErroneousAnalyticRHS`. -/
theorem line317ErroneousAnalyticRHS_def {𝕜 : Type*} [NormedField 𝕜] (m : ℕ) (q : 𝕜) :
    line317ErroneousAnalyticRHS m q =
      (∏' n : ℕ,
        (1 - q ^ (3 * (2 * m + 1) ^ 2 * (n + 2))) *
        (1 - q ^ (3 * (2 * m + 1) ^ 2 * (n + 1) + (2 * m + 1) * (3 * m + 1))) *
        (1 - q ^ (3 * (2 * m + 1) ^ 2 * (n + 1) + (2 * m + 1) * (3 * m + 2)))) +
      ∑ i ∈ Finset.Icc 1 m, (-1 : 𝕜) ^ i *
        (q ^ (i * (3 * i - 1) / 2) *
          (∏' n : ℕ,
            (1 - q ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
            (1 - q ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i + 2))) *
            (1 - q ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i + 1)))) +
         q ^ (i * (3 * i + 1) / 2) *
          (∏' n : ℕ,
            (1 - q ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
            (1 - q ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i + 1))) *
            (1 - q ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i + 2))))) :=
  rfl

/-- Real-analytic counterexample for `main.tex`, Section 2, line 317 (`arXiv:2308.06289`):
for `m = 1` and `q = 1 / 2` in `ℝ` (`‖1 / 2‖ < 1`), the printed formula starting at `n = 1`
differs strictly from `∏' n : ℕ, (1 - (1 / 2 : ℝ) ^ (n + 1))`. -/
theorem erratum_line317_analytic_real_ne :
    (∏' n : ℕ, (1 - (1 / 2 : ℝ) ^ (n + 1))) ≠ line317ErroneousAnalyticRHS 1 (1 / 2 : ℝ) := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hcorr := tprod_one_sub_pow_eq_sum_tripleProd 1 hq
  let f : ℕ → ℝ := fun n ↦
    (1 - (1 / 2 : ℝ) ^ (27 * (n + 1))) * (1 - (1 / 2 : ℝ) ^ (27 * n + 12)) *
      (1 - (1 / 2 : ℝ) ^ (27 * n + 15))
  have hq27 : ‖(1 / 2 : ℝ) ^ 27‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  have htail_mult : Multipliable fun n : ℕ ↦ f (n + 1) := by
    have mt1 : Multipliable fun n : ℕ ↦ 1 - (1 / 2 : ℝ) ^ (27 * ((n + 1) + 1)) :=
      multipliable_one_sub_of_summable <|
        ((summable_geometric_of_lt_one (norm_nonneg _) hq27).mul_right
          (‖(1 / 2 : ℝ) ^ 54‖)).congr fun n ↦ by
            rw [norm_pow, ← pow_mul, ← norm_pow, ← norm_mul, ← pow_add,
              show 27 * n + 54 = 27 * ((n + 1) + 1) by ring]
    have mt2 : Multipliable fun n : ℕ ↦ 1 - (1 / 2 : ℝ) ^ (27 * (n + 1) + 12) :=
      multipliable_one_sub_of_summable <|
        ((summable_geometric_of_lt_one (norm_nonneg _) hq27).mul_right
          (‖(1 / 2 : ℝ) ^ 39‖)).congr fun n ↦ by
            rw [norm_pow, ← pow_mul, ← norm_pow, ← norm_mul, ← pow_add,
              show 27 * n + 39 = 27 * (n + 1) + 12 by ring]
    have mt3 : Multipliable fun n : ℕ ↦ 1 - (1 / 2 : ℝ) ^ (27 * (n + 1) + 15) :=
      multipliable_one_sub_of_summable <|
        ((summable_geometric_of_lt_one (norm_nonneg _) hq27).mul_right
          (‖(1 / 2 : ℝ) ^ 42‖)).congr fun n ↦ by
            rw [norm_pow, ← pow_mul, ← norm_pow, ← norm_mul, ← pow_add,
              show 27 * n + 42 = 27 * (n + 1) + 15 by ring]
    exact (mt1.mul mt2).mul mt3
  have hsplit : (∏' n : ℕ, f n) = f 0 * ∏' n : ℕ, f (n + 1) := tprod_eq_zero_mul' htail_mult
  have hprod_ne : (∏' n : ℕ, f n) ≠ 0 := by
    have hq12 : ‖(1 / 2 : ℝ) ^ 12‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
    have hq15 : ‖(1 / 2 : ℝ) ^ 15‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
    have hne1 : TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 27) ((1 / 2 : ℝ) ^ 27) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq27 hq27
    have hne2 : TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 12) ((1 / 2 : ℝ) ^ 27) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq27 hq12
    have hne3 : TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 15) ((1 / 2 : ℝ) ^ 27) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq27 hq15
    have heq : (∏' n : ℕ, f n) =
        TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 27) ((1 / 2 : ℝ) ^ 27) *
        TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 12) ((1 / 2 : ℝ) ^ 27) *
        TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 15) ((1 / 2 : ℝ) ^ 27) := by
      rw [_root_.QSeries.qPochhammerInf_eq_tprod _ hq27,
        _root_.QSeries.qPochhammerInf_eq_tprod _ hq27,
        _root_.QSeries.qPochhammerInf_eq_tprod _ hq27]
      have m1 : Multipliable fun n : ℕ ↦ 1 - (1 / 2 : ℝ) ^ 27 * ((1 / 2 : ℝ) ^ 27) ^ n :=
        multipliable_one_sub_of_summable <|
          ((summable_geometric_of_lt_one (norm_nonneg _) hq27).mul_left
            ‖(1 / 2 : ℝ) ^ 27‖).congr fun n ↦ by simp only [norm_mul, norm_pow]
      have m2 : Multipliable fun n : ℕ ↦ 1 - (1 / 2 : ℝ) ^ 12 * ((1 / 2 : ℝ) ^ 27) ^ n :=
        multipliable_one_sub_of_summable <|
          ((summable_geometric_of_lt_one (norm_nonneg _) hq27).mul_left
            ‖(1 / 2 : ℝ) ^ 12‖).congr fun n ↦ by simp only [norm_mul, norm_pow]
      have m3 : Multipliable fun n : ℕ ↦ 1 - (1 / 2 : ℝ) ^ 15 * ((1 / 2 : ℝ) ^ 27) ^ n :=
        multipliable_one_sub_of_summable <|
          ((summable_geometric_of_lt_one (norm_nonneg _) hq27).mul_left
            ‖(1 / 2 : ℝ) ^ 15‖).congr fun n ↦ by simp only [norm_mul, norm_pow]
      rw [← m1.tprod_mul m2, ← (m1.mul m2).tprod_mul m3]
      refine tprod_congr fun n ↦ ?_
      dsimp only [f]
      simp only [← pow_mul, ← pow_add]
      have e1 : 27 + 27 * n = 27 * (n + 1) := by ring
      have e2 : 12 + 27 * n = 27 * n + 12 := by ring
      have e3 : 15 + 27 * n = 27 * n + 15 := by ring
      rw [e1, e2, e3]
    rw [heq]
    exact mul_ne_zero (mul_ne_zero hne1 hne2) hne3
  have htail_ne : (∏' n : ℕ, f (n + 1)) ≠ 0 := right_ne_zero_of_mul (hsplit ▸ hprod_ne)
  have hf0_lt : f 0 < 1 := by
    dsimp only [f]
    have ha : (0 : ℝ) < 1 - (1 / 2 : ℝ) ^ (27 * (0 + 1)) := by
      have : (1 / 2 : ℝ) ^ (27 * (0 + 1)) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      linarith
    have ha1 : 1 - (1 / 2 : ℝ) ^ (27 * (0 + 1)) < 1 := by
      have : (0 : ℝ) < (1 / 2 : ℝ) ^ (27 * (0 + 1)) := by positivity
      linarith
    have hb : (0 : ℝ) < 1 - (1 / 2 : ℝ) ^ (27 * 0 + 12) := by
      have : (1 / 2 : ℝ) ^ (27 * 0 + 12) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      linarith
    have hb1 : 1 - (1 / 2 : ℝ) ^ (27 * 0 + 12) < 1 := by
      have : (0 : ℝ) < (1 / 2 : ℝ) ^ (27 * 0 + 12) := by positivity
      linarith
    have hc : (0 : ℝ) < 1 - (1 / 2 : ℝ) ^ (27 * 0 + 15) := by
      have : (1 / 2 : ℝ) ^ (27 * 0 + 15) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      linarith
    have hc1 : 1 - (1 / 2 : ℝ) ^ (27 * 0 + 15) < 1 := by
      have : (0 : ℝ) < (1 / 2 : ℝ) ^ (27 * 0 + 15) := by positivity
      linarith
    nlinarith
  intro heq
  rw [hcorr, line317ErroneousAnalyticRHS_def] at heq
  have h0_eq :
      (∏' n : ℕ,
        (1 - (1 / 2 : ℝ) ^ (3 * (2 * 1 + 1) ^ 2 * (n + 1))) *
        (1 - (1 / 2 : ℝ) ^ (3 * (2 * 1 + 1) ^ 2 * n + (2 * 1 + 1) * (3 * 1 + 1))) *
        (1 - (1 / 2 : ℝ) ^ (3 * (2 * 1 + 1) ^ 2 * n + (2 * 1 + 1) * (3 * 1 + 2)))) =
      ∏' n : ℕ, f n := by
    refine tprod_congr fun n ↦ ?_
    dsimp only [f]
    have a1 : 3 * (2 * 1 + 1) ^ 2 * (n + 1) = 27 * (n + 1) := by ring
    have a2 : 3 * (2 * 1 + 1) ^ 2 * n + (2 * 1 + 1) * (3 * 1 + 1) = 27 * n + 12 := by ring
    have a3 : 3 * (2 * 1 + 1) ^ 2 * n + (2 * 1 + 1) * (3 * 1 + 2) = 27 * n + 15 := by ring
    rw [a1, a2, a3]
  have htail_eq :
      (∏' n : ℕ,
        (1 - (1 / 2 : ℝ) ^ (3 * (2 * 1 + 1) ^ 2 * (n + 2))) *
        (1 - (1 / 2 : ℝ) ^ (3 * (2 * 1 + 1) ^ 2 * (n + 1) + (2 * 1 + 1) * (3 * 1 + 1))) *
        (1 - (1 / 2 : ℝ) ^ (3 * (2 * 1 + 1) ^ 2 * (n + 1) + (2 * 1 + 1) * (3 * 1 + 2)))) =
      ∏' n : ℕ, f (n + 1) := by
    refine tprod_congr fun n ↦ ?_
    dsimp only [f]
    have a1 : 3 * (2 * 1 + 1) ^ 2 * (n + 2) = 27 * ((n + 1) + 1) := by ring
    have a2 : 3 * (2 * 1 + 1) ^ 2 * (n + 1) + (2 * 1 + 1) * (3 * 1 + 1) =
        27 * (n + 1) + 12 := by ring
    have a3 : 3 * (2 * 1 + 1) ^ 2 * (n + 1) + (2 * 1 + 1) * (3 * 1 + 2) =
        27 * (n + 1) + 15 := by ring
    rw [a1, a2, a3]
  have hprod_eq : (∏' n : ℕ, f n) = ∏' n : ℕ, f (n + 1) := by
    have heq' := add_right_cancel heq
    rw [h0_eq, htail_eq] at heq'
    exact heq'
  rw [hsplit] at hprod_eq
  have h1 : f 0 = 1 := mul_right_cancel₀ htail_ne (hprod_eq.trans (one_mul _).symm)
  linarith

end QSeries

end Papers.arxiv_2308_06289
