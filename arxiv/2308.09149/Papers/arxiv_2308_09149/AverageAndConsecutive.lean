module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marie De Koninck, William Verreault,
   "On the tower factorization of integers", arXiv:2308.09149, https://arxiv.org/abs/2308.09149v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09149.Densities
public import Mathlib.Data.Nat.ModEq

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.NormNum.Prime

/-!
# Average Tower Height and Consecutive Integers of Arbitrarily Large Height

This module formalizes Sections 6 and 7 of Jean-Marie De Koninck and William Verreault,
*"On the tower factorization of integers"* (`arXiv:2308.09149`):

- `powerTowerTwo k` ($2^{(k)}$): the minimal integer of tower height $k$, with
  `towerHeight_powerTowerTwo` and `powerTowerTwo_le_of_towerHeight_ge`.
- **Lemma 1** (`tsum_primes_inv_pow_lt` and `towerHeightEqDensity_lt_four_div_powerTowerTwo`):
  1. For every integer $a \ge 2$, $\sum_p p^{-a} < 2 / 2^a$.
  2. For every integer $k \ge 2$, $d_k < 4 / 2^{(k)}$.
- **Average height** (`tsum_mul_towerHeightEqDensity_lt_seven` and
  `tendsto_average_towerHeight`, equation (18)):
  $$\lim_{N \to \infty} \frac{1}{N} \sum_{n \le N} h(n) = \sum_{k=1}^\infty k d_k < 7.$$
- **Consecutive integers with large tower heights** (Section 7):
  - `triplet_248750`: the first three consecutive integers $n_0 = 248\,750$, $n_0 + 1$, $n_0 + 2$
    all having $h(n) = 3$.
  - `exists_infinite_consecutive_towerHeight_ge`: for every $\ell \ge 2$ and $k \ge 2$, there
    exist infinitely many integers $n$ such that $h(n + j) \ge k$ for all $0 \le j < \ell$.
  - `containsPrimeInTower` and `half_le_liminf_containsPrimeTwo`: the set $M(2)$ of
    integers whose tower factorization contains $2$ has lower asymptotic density at least $1 / 2$.
-/

@[expose] public section

open Filter Topology BigOperators

namespace Papers.arxiv_2308_09149

/-! ### Minimal power towers `2^{(k)}` (Section 6) -/

/-- The minimal integer `2^{(k)}` of tower height `k`, defined by `2^{(0)} = 1` and
`2^{(k + 1)} = 2 ^ (2^{(k)})` (so `2^{(2)} = 2^2 = 4` and `2^{(3)} = 2^{2^2} = 16`). -/
def powerTowerTwo : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ powerTowerTwo k

@[simp]
theorem powerTowerTwo_zero : powerTowerTwo 0 = 1 := rfl

@[simp]
theorem powerTowerTwo_one : powerTowerTwo 1 = 2 := rfl

@[simp]
theorem powerTowerTwo_two : powerTowerTwo 2 = 4 := rfl

@[simp]
theorem powerTowerTwo_three : powerTowerTwo 3 = 16 := rfl

theorem powerTowerTwo_pos (k : ℕ) : 1 ≤ powerTowerTwo k := by
  induction k with
  | zero => decide
  | succ _ _ => exact Nat.one_le_two_pow

/-- `2^{(k)}` has exact tower height `k`. -/
theorem towerHeight_powerTowerTwo (k : ℕ) : towerHeight (powerTowerTwo k) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [powerTowerTwo, towerHeight_prime_pow Nat.prime_two (powerTowerTwo_pos k), ih, add_comm]

/-- For every `k ≥ 2`, `2^k ≤ 2^{(k)}`. -/
theorem pow_le_powerTowerTwo {k : ℕ} (hk : 2 ≤ k) : 2 ^ k ≤ powerTowerTwo k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  clear hk
  induction m with
  | zero => decide
  | succ m ih =>
    have hlin : ∀ j : ℕ, j + 3 ≤ 2 ^ (j + 2) := by
      intro j
      induction j with
      | zero => decide
      | succ j ih2 =>
        have h1 : 1 ≤ 2 ^ (j + 2) := Nat.one_le_two_pow
        have h2 : 2 ^ (j + 1 + 2) = 2 ^ (j + 2) + 2 ^ (j + 2) := by ring
        have h3 : j + 1 + 3 = (j + 3) + 1 := by ring
        omega
    have h1 : m + 3 ≤ powerTowerTwo (m + 2) := (hlin m).trans ih
    exact Nat.pow_le_pow_right (by decide) h1

/-- `2^{(k)}` is the smallest positive integer with tower height at least `k`. -/
theorem powerTowerTwo_le_of_towerHeight_ge {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ towerHeight n) :
    powerTowerTwo k ≤ n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    have hpos : 1 ≤ towerHeight n := by omega
    have hn2 : 2 ≤ n := towerHeight_pos_iff.mp hpos
    rw [towerHeight_of_two_le hn2] at hk
    have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    obtain ⟨p, hp, hmax⟩ : ∃ p ∈ n.primeFactors,
        (n.primeFactors.sup fun q ↦ towerHeight (n.factorization q)) ≤
          towerHeight (n.factorization p) := by
      obtain ⟨p, hp, heq⟩ := Finset.exists_mem_eq_sup n.primeFactors hne
        (fun q ↦ towerHeight (n.factorization q))
      exact ⟨p, hp, heq.le⟩
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hv_pos : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hih := ih hv_pos (by omega)
    calc powerTowerTwo (k + 1) = 2 ^ powerTowerTwo k := rfl
      _ ≤ p ^ powerTowerTwo k := Nat.pow_le_pow_left hp_prime.two_le _
      _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hp_prime.pos hih
      _ ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)

/-! ### Lemma 1: Prime-power tail bounds and decay of `d_k` (Section 6) -/

private theorem telescoping_inv_diff_sum (M : ℕ) :
    ∑ m ∈ Finset.Icc 2 M, ((1 : ℝ) / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
  rcases lt_or_ge M 2 with hlt | hge
  · have hemp : Finset.Icc 2 M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    norm_num
  · obtain ⟨d, rfl⟩ : ∃ d, M = d + 2 := ⟨M - 2, by omega⟩
    have hrec : ∀ k : ℕ,
        ∑ m ∈ Finset.Icc 2 (k + 2), ((1 : ℝ) / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) =
          1 / 2 - 1 / ((k + 3 : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero =>
        rw [show Finset.Icc 2 2 = {2} by decide, Finset.sum_singleton]
        norm_num
      | succ k ih =>
        have hI : Finset.Icc 2 (k + 3) = insert (k + 3) (Finset.Icc 2 (k + 2)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hI, Finset.sum_insert (by simp), ih]
        ring
    rw [hrec d]
    have hpos : (0 : ℝ) ≤ 1 / ((d + 3 : ℕ) : ℝ) := by positivity
    linarith

private theorem telescoping_inv_pair_sum (M : ℕ) :
    ∑ n ∈ Finset.Icc 3 M,
      ((1 : ℝ) / (((n - 1) * n : ℕ) : ℝ) - 1 / ((n * (n + 1) : ℕ) : ℝ)) ≤ 1 / 6 := by
  rcases lt_or_ge M 3 with hlt | hge
  · have hemp : Finset.Icc 3 M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    norm_num
  · obtain ⟨d, rfl⟩ : ∃ d, M = d + 3 := ⟨M - 3, by omega⟩
    have hrec : ∀ k : ℕ,
        ∑ n ∈ Finset.Icc 3 (k + 3),
          ((1 : ℝ) / (((n - 1) * n : ℕ) : ℝ) - 1 / ((n * (n + 1) : ℕ) : ℝ)) =
            1 / 6 - 1 / (((k + 3) * (k + 4) : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero =>
        rw [show Finset.Icc 3 3 = {3} by decide, Finset.sum_singleton]
        norm_num
      | succ k ih =>
        have hI : Finset.Icc 3 (k + 4) = insert (k + 4) (Finset.Icc 3 (k + 3)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hI, Finset.sum_insert (by simp), ih]
        have hsub : k + 4 - 1 = k + 3 := by omega
        rw [hsub]
        ring
    rw [hrec d]
    have hpos : (0 : ℝ) ≤ 1 / (((d + 3) * (d + 4) : ℕ) : ℝ) := by positivity
    linarith

private theorem summable_primes_inv_pow {a : ℕ} (ha : 2 ≤ a) :
    Summable (fun p : Nat.Primes ↦ (1 : ℝ) / (p.1 : ℝ) ^ a) := by
  have hzeta : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ a) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  exact hzeta.comp_injective Subtype.val_injective

private theorem tsum_primes_inv_sq_le :
    (∑' p : Nat.Primes, (1 : ℝ) / (p.1 : ℝ) ^ 2) ≤ 35 / 72 := by
  refine (summable_primes_inv_pow le_rfl).tsum_le_of_sum_le fun S ↦ ?_
  let M : ℕ := S.sup (fun p ↦ p.1) + 2
  let S2 := S.filter (fun p ↦ p.1 = 2)
  let S3 := S.filter (fun p ↦ p.1 = 3)
  let Sodd := S.filter (fun p ↦ p.1 ≠ 2 ∧ p.1 ≠ 3)
  have hsplit : ∑ p ∈ S, (1 : ℝ) / (p.1 : ℝ) ^ 2 =
      (∑ p ∈ S2, (1 : ℝ) / (p.1 : ℝ) ^ 2) +
      (∑ p ∈ S3, (1 : ℝ) / (p.1 : ℝ) ^ 2) +
      (∑ p ∈ Sodd, (1 : ℝ) / (p.1 : ℝ) ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ p.1 = 2)
      (fun p ↦ (1 : ℝ) / (p.1 : ℝ) ^ 2), add_assoc]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun p ↦ ¬p.1 = 2))
      (fun p ↦ p.1 = 3) (fun p ↦ (1 : ℝ) / (p.1 : ℝ) ^ 2)]
    congr 1
    · congr 1
      ext p
      simp only [S3, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hpS, _⟩, hp3⟩
        exact ⟨hpS, hp3⟩
      · rintro ⟨hpS, hp3⟩
        exact ⟨⟨hpS, by omega⟩, hp3⟩
    · congr 1
      ext p
      simp only [Sodd, Finset.mem_filter]
      tauto
  have hS2 : ∑ p ∈ S2, (1 : ℝ) / (p.1 : ℝ) ^ 2 ≤ 1 / 4 := by
    have hcard : S2.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
      Subtype.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hsum : ∑ p ∈ S2, (1 : ℝ) / (p.1 : ℝ) ^ 2 = (S2.card : ℝ) * (1 / 4) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
      norm_num
    rw [hsum]
    have hc : (S2.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    linarith
  have hS3 : ∑ p ∈ S3, (1 : ℝ) / (p.1 : ℝ) ^ 2 ≤ 1 / 9 := by
    have hcard : S3.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
      Subtype.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hsum : ∑ p ∈ S3, (1 : ℝ) / (p.1 : ℝ) ^ 2 = (S3.card : ℝ) * (1 / 9) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
      norm_num
    rw [hsum]
    have hc : (S3.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    linarith
  have hSodd : ∑ p ∈ Sodd, (1 : ℝ) / (p.1 : ℝ) ^ 2 ≤ 1 / 8 := by
    let ψ : Nat.Primes → ℕ := fun p ↦ (p.1 - 1) / 2
    have hle_sum : ∑ p ∈ Sodd, (1 : ℝ) / (p.1 : ℝ) ^ 2 ≤
        ∑ m ∈ Finset.Icc 2 M, (1 / 4 : ℝ) * ((1 : ℝ) / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum_of_injOn ψ ?_ ?_ ?_ (fun m hm _ ↦ ?_)
      · intro a ha b hb hab
        have ha_cond := (Finset.mem_filter.mp ha).2
        have hb_cond := (Finset.mem_filter.mp hb).2
        obtain ⟨ka, hka⟩ := a.2.odd_of_ne_two ha_cond.1
        obtain ⟨kb, hkb⟩ := b.2.odd_of_ne_two hb_cond.1
        have hψa : ψ a = ka := by simp [ψ, hka]
        have hψb : ψ b = kb := by simp [ψ, hkb]
        rw [hψa, hψb] at hab
        exact Subtype.ext (by omega)
      · intro m hm
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
        have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
        have hp_cond := (Finset.mem_filter.mp hp).2
        have hp_two := p.2.two_le
        obtain ⟨k, hk⟩ := p.2.odd_of_ne_two hp_cond.1
        have hpM : p.1 ≤ M := by
          have := Finset.le_sup (f := fun q : Nat.Primes ↦ q.1) hpS
          omega
        simp only [ψ, Finset.mem_Icc]
        omega
      · intro p hp
        have hp_cond := (Finset.mem_filter.mp hp).2
        have hp_two := p.2.two_le
        obtain ⟨m, hm⟩ := p.2.odd_of_ne_two hp_cond.1
        have hψp : ψ p = m := by simp [ψ, hm]
        rw [hψp, hm]
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by
          have : 2 ≤ m := by omega
          exact_mod_cast this
        have hdiff : (1 : ℝ) / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) =
            1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
          rw [div_sub_div _ _ (by positivity) (by positivity)]
          push_cast
          ring
        rw [hdiff, one_div_mul_one_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        push_cast
        nlinarith
      · have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm1 : 1 ≤ m := by omega
        have hle : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 / (m : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ m)
        exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (sub_nonneg.mpr hle)
    refine hle_sum.trans ?_
    rw [← Finset.mul_sum]
    have ht := telescoping_inv_diff_sum M
    linarith
  linarith

private theorem tsum_primes_inv_pow_le_of_three_le {a : ℕ} (ha : 3 ≤ a) :
    (∑' p : Nat.Primes, (1 : ℝ) / (p.1 : ℝ) ^ a) ≤ (5 / 3) / (2 : ℝ) ^ a := by
  refine (summable_primes_inv_pow (by omega)).tsum_le_of_sum_le fun S ↦ ?_
  let M : ℕ := S.sup (fun p ↦ p.1) + 3
  let S2 := S.filter (fun p ↦ p.1 = 2)
  let S3 := S.filter (fun p ↦ p.1 ≠ 2)
  have hsplit : ∑ p ∈ S, (1 : ℝ) / (p.1 : ℝ) ^ a =
      (∑ p ∈ S2, (1 : ℝ) / (p.1 : ℝ) ^ a) + (∑ p ∈ S3, (1 : ℝ) / (p.1 : ℝ) ^ a) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ p.1 = 2)
      (fun p ↦ (1 : ℝ) / (p.1 : ℝ) ^ a)]
  have hS2 : ∑ p ∈ S2, (1 : ℝ) / (p.1 : ℝ) ^ a ≤ 1 / (2 : ℝ) ^ a := by
    have hcard : S2.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
      Subtype.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hsum : ∑ p ∈ S2, (1 : ℝ) / (p.1 : ℝ) ^ a = (S2.card : ℝ) * (1 / (2 : ℝ) ^ a) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
      norm_num
    rw [hsum]
    have hc : (S2.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ a := by positivity
    nlinarith
  have hS3 : ∑ p ∈ S3, (1 : ℝ) / (p.1 : ℝ) ^ a ≤ (2 / 3) / (2 : ℝ) ^ a := by
    have hle_sum : ∑ p ∈ S3, (1 : ℝ) / (p.1 : ℝ) ^ a ≤
        ∑ n ∈ Finset.Icc 3 M,
          ((1 : ℝ) / (2 : ℝ) ^ (a - 2)) *
            ((1 : ℝ) / (((n - 1) * n : ℕ) : ℝ) - 1 / ((n * (n + 1) : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum_of_injOn (fun p : Nat.Primes ↦ p.1)
        (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_ (fun n hn _ ↦ ?_)
      · intro n hn
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
        have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
        have hp_ne2 := (Finset.mem_filter.mp hp).2
        have hp_two := p.2.two_le
        have hpM : p.1 ≤ M := by
          have := Finset.le_sup (f := fun q : Nat.Primes ↦ q.1) hpS
          omega
        simp only [Finset.mem_Icc]
        omega
      · intro p hp
        have hp_ne2 := (Finset.mem_filter.mp hp).2
        have hp_two := p.2.two_le
        have hp3 : 3 ≤ p.1 := by omega
        have hp3R : (3 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp3
        have hp_subR : (0 : ℝ) < (p.1 : ℝ) - 1 := by linarith
        have ha_split : (p.1 : ℝ) ^ a = (p.1 : ℝ) ^ (a - 3) * (p.1 : ℝ) ^ 3 := by
          rw [← pow_add]
          congr 1
          omega
        have hpow_ge : (2 : ℝ) ^ (a - 3) ≤ (p.1 : ℝ) ^ (a - 3) :=
          pow_le_pow_left₀ (by norm_num) (by linarith) _
        have hp_sub : 0 < p.1 - 1 := by omega
        have h1 : (1 : ℕ) ≤ p.1 := by omega
        have hcast1 : (((p.1 - 1) * p.1 : ℕ) : ℝ) = ((p.1 : ℝ) - 1) * (p.1 : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]
        have hcast2 : (((p.1 - 1) * p.1 * (p.1 + 1) : ℕ) : ℝ) =
            ((p.1 : ℝ) - 1) * (p.1 : ℝ) * ((p.1 : ℝ) + 1) := by
          rw [Nat.cast_mul, hcast1, Nat.cast_add, Nat.cast_one]
        have hdiff : (1 : ℝ) / (((p.1 - 1) * p.1 : ℕ) : ℝ) -
            1 / ((p.1 * (p.1 + 1) : ℕ) : ℝ) =
            2 / (((p.1 - 1) * p.1 * (p.1 + 1) : ℕ) : ℝ) := by
          have hden1 : ((p.1 : ℝ) - 1) * (p.1 : ℝ) ≠ 0 := by positivity
          have hden2 : (p.1 : ℝ) * ((p.1 : ℝ) + 1) ≠ 0 := by positivity
          have hden3 : ((p.1 : ℝ) - 1) * (p.1 : ℝ) * ((p.1 : ℝ) + 1) ≠ 0 := by positivity
          rw [div_sub_div _ _ (by positivity) (by positivity), hcast1, hcast2,
            Nat.cast_mul, Nat.cast_add, Nat.cast_one,
            div_eq_div_iff (mul_ne_zero hden1 hden2) hden3]
          ring
        rw [hdiff]
        calc (1 : ℝ) / (p.1 : ℝ) ^ a
            = 1 / ((p.1 : ℝ) ^ (a - 3) * (p.1 : ℝ) ^ 3) := by rw [ha_split]
          _ ≤ 1 / ((2 : ℝ) ^ (a - 3) * (((p.1 - 1) * p.1 * (p.1 + 1) : ℕ) : ℝ)) := by
              refine one_div_le_one_div_of_le (by positivity) ?_
              have hcub : (((p.1 - 1) * p.1 * (p.1 + 1) : ℕ) : ℝ) ≤ (p.1 : ℝ) ^ 3 := by
                rw [hcast2]
                nlinarith
              exact mul_le_mul hpow_ge hcub (by positivity) (by positivity)
          _ ≤ ((1 : ℝ) / (2 : ℝ) ^ (a - 2)) *
                (2 / (((p.1 - 1) * p.1 * (p.1 + 1) : ℕ) : ℝ)) := by
              rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
              have hpos : (0 : ℝ) < (((p.1 - 1) * p.1 * (p.1 + 1) : ℕ) : ℝ) := by positivity
              have h2le : (2 : ℝ) ^ (a - 2) ≤ (2 : ℝ) ^ (a - 3) * 2 := by
                have : a - 2 = (a - 3) + 1 := by omega
                rw [this, pow_succ]
              nlinarith
      · have hn3 : 3 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn_sub : 0 < n - 1 := by omega
        have hle : (((n - 1) * n : ℕ) : ℝ) ≤ ((n * (n + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul (by omega) (by omega)
        have hsub_nn : 0 ≤ (1 : ℝ) / (((n - 1) * n : ℕ) : ℝ) -
            1 / ((n * (n + 1) : ℕ) : ℝ) :=
          sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) hle)
        exact mul_nonneg (div_nonneg zero_le_one (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (a - 2)))
          hsub_nn
    refine hle_sum.trans ?_
    rw [← Finset.mul_sum]
    have ht := telescoping_inv_pair_sum M
    have h2a : (1 : ℝ) / (2 : ℝ) ^ (a - 2) * (1 / 6) = (2 / 3) / (2 : ℝ) ^ a := by
      have ha_eq : a = (a - 2) + 2 := by omega
      conv_rhs => rw [ha_eq, pow_add]
      field_simp
      norm_num
    calc ((1 : ℝ) / (2 : ℝ) ^ (a - 2)) *
            ∑ n ∈ Finset.Icc 3 M,
              ((1 : ℝ) / (((n - 1) * n : ℕ) : ℝ) - 1 / ((n * (n + 1) : ℕ) : ℝ))
        ≤ ((1 : ℝ) / (2 : ℝ) ^ (a - 2)) * (1 / 6) :=
          mul_le_mul_of_nonneg_left ht (by positivity)
      _ = (2 / 3) / (2 : ℝ) ^ a := h2a
  rw [hsplit]
  have hsum_coeff : (1 : ℝ) / (2 : ℝ) ^ a + (2 / 3) / (2 : ℝ) ^ a = (5 / 3) / (2 : ℝ) ^ a := by
    ring
  linarith

/-- **Lemma 1(i)**: for every integer `a ≥ 2`, `∑_p 1 / p^a < 2 / 2^a`. -/
theorem tsum_primes_inv_pow_lt {a : ℕ} (ha : 2 ≤ a) :
    (∑' p : Nat.Primes, (1 : ℝ) / (p.1 : ℝ) ^ a) < 2 / (2 : ℝ) ^ a := by
  rcases eq_or_lt_of_le ha with rfl | ha3
  · exact tsum_primes_inv_sq_le.trans_lt (by norm_num)
  · refine (tsum_primes_inv_pow_le_of_three_le ha3).trans_lt ?_
    have hpos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
    exact div_lt_div_of_pos_right (by norm_num) hpos

private theorem card_towerHeightSetEq_div_le {k N : ℕ} (hk : 3 ≤ k) (hN : 1 ≤ N) :
    ((towerHeightSetEq k ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ) ≤
      (10 / 3) / (powerTowerTwo k : ℝ) := by
  let M0 := powerTowerTwo (k - 1)
  have hM0_ge3 : 3 ≤ M0 := by
    have hk2 : 2 ≤ k - 1 := by omega
    calc 3 ≤ 4 := by decide
      _ = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) hk2
      _ ≤ powerTowerTwo (k - 1) := pow_le_powerTowerTwo hk2
  let S_fin : Set.Finite (towerHeightSetEq k ∩ Set.Icc 1 N) :=
    (Set.finite_Icc 1 N).inter_of_right _
  let F : Finset ℕ := S_fin.toFinset
  have hcard : (towerHeightSetEq k ∩ Set.Icc 1 N).ncard = F.card :=
    Set.ncard_eq_toFinset_card _ S_fin
  rw [hcard]
  have hex : ∀ n ∈ F, ∃ apm : ℕ × ℕ × ℕ,
      apm.1 ∈ Finset.Icc M0 N ∧ apm.2.1 ∈ Finset.Icc 1 N ∧ apm.2.1.Prime ∧
        apm.2.2 ∈ Finset.Icc 1 (N / apm.2.1 ^ apm.1) ∧
          apm.2.1 ^ apm.1 * apm.2.2 = n := by
    intro n hn
    rw [Set.Finite.mem_toFinset] at hn
    simp only [Set.mem_inter_iff, mem_towerHeightSetEq, Set.mem_Icc] at hn
    have hn1 := hn.1.1
    have hnk := hn.1.2
    have hnN := hn.2.2
    have hn2 : 2 ≤ n := towerHeight_pos_iff.mp (by omega)
    rw [towerHeight_of_two_le hn2] at hnk
    have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    obtain ⟨p, hp, heq⟩ := Finset.exists_mem_eq_sup n.primeFactors hne
      (fun q ↦ towerHeight (n.factorization q))
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    let a := n.factorization p
    have ha_ht : towerHeight a = k - 1 := by
      dsimp only [a]
      omega
    have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have ha_ge : M0 ≤ a := powerTowerTwo_le_of_towerHeight_ge ha_pos (by omega)
    have hdvd : p ^ a ∣ n := Nat.ordProj_dvd n p
    have ha_le : a ≤ N := le_trans (le_trans (Nat.lt_pow_self hp_prime.one_lt).le
      (Nat.le_of_dvd (by omega) hdvd)) hnN
    have hp_le : p ≤ N := le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)) hnN
    let m := n / p ^ a
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (pow_pos hp_prime.pos a)
    have hm_le : m ≤ N / p ^ a := Nat.div_le_div_right hnN
    exact ⟨(a, p, m), Finset.mem_Icc.mpr ⟨ha_ge, ha_le⟩,
      Finset.mem_Icc.mpr ⟨hp_prime.pos, hp_le⟩, hp_prime,
      Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, Nat.mul_div_cancel' hdvd⟩
  choose ψ hψ using hex
  let ψ' : ℕ → ℕ × ℕ × ℕ := fun n ↦ if hn : n ∈ F then ψ n hn else (M0, 2, 1)
  let g : ℕ × ℕ × ℕ → ℝ := fun apm ↦
    if apm.2.1.Prime ∧ apm.2.2 ≤ N / apm.2.1 ^ apm.1 then 1 else 0
  have hcard_le : (F.card : ℝ) ≤
      ∑ apm ∈ Finset.Icc M0 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N), g apm := by
    have hF : (F.card : ℝ) = ∑ _ ∈ F, (1 : ℝ) := by simp
    rw [hF]
    refine Finset.sum_le_sum_of_injOn ψ' ?_ ?_ ?_
      (fun _ _ _ ↦ by dsimp only [g]; split_ifs <;> norm_num)
    · intro a ha b hb hab
      have ha' : a ∈ F := ha
      have hb' : b ∈ F := hb
      simp only [ψ', ha', hb', ↓reduceDIte] at hab
      have ha_eq := (hψ a ha').2.2.2.2
      have hb_eq := (hψ b hb').2.2.2.2
      rw [← ha_eq, ← hb_eq, hab]
    · intro apm hapm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hapm
      simp only [ψ', hn, ↓reduceDIte]
      obtain ⟨ha_mem, hp_mem, _, hm_mem, _⟩ := hψ n hn
      have hm_le_N : (ψ n hn).2.2 ≤ N :=
        le_trans (Finset.mem_Icc.mp hm_mem).2 (Nat.div_le_self _ _)
      exact Finset.mem_product.mpr ⟨ha_mem, Finset.mem_product.mpr ⟨hp_mem,
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm_mem).1, hm_le_N⟩⟩⟩
    · intro n hn
      simp only [ψ', hn, ↓reduceDIte, g]
      obtain ⟨_, _, hp_prime, hm_mem, _⟩ := hψ n hn
      have hm_le := (Finset.mem_Icc.mp hm_mem).2
      simp [hp_prime, hm_le]
  have hsum_bound :
      (∑ apm ∈ Finset.Icc M0 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N), g apm) ≤
        (N : ℝ) * ((10 / 3) / (powerTowerTwo k : ℝ)) := by
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product]
    have hinner_m : ∀ a p : ℕ,
        (∑ m ∈ Finset.Icc 1 N, g (a, p, m)) ≤
          if p.Prime then (N : ℝ) / (p : ℝ) ^ a else 0 := by
      intro a p
      by_cases hp : p.Prime
      · simp only [g, hp, true_and, ↓reduceIte]
        have hsub : (Finset.Icc 1 N).filter (fun m ↦ m ≤ N / p ^ a) =
            Finset.Icc 1 (N / p ^ a) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_Icc]
          have hdivN : N / p ^ a ≤ N := Nat.div_le_self _ _
          omega
        rw [← Finset.sum_filter, hsub, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul, mul_one]
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
        have hdiv_le : ((N / p ^ a : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ a := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self N (p ^ a)
        exact hdiv_le
      · simp [g, hp]
    have hinner_p : ∀ a ∈ Finset.Icc M0 N,
        (∑ p ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, g (a, p, m)) ≤
          (N : ℝ) * ((5 / 3) / (2 : ℝ) ^ a) := by
      intro a ha
      have ha3 : 3 ≤ a := hM0_ge3.trans (Finset.mem_Icc.mp ha).1
      calc (∑ p ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, g (a, p, m))
          ≤ ∑ p ∈ Finset.Icc 1 N, (if p.Prime then (N : ℝ) / (p : ℝ) ^ a else 0) :=
            Finset.sum_le_sum fun p _ ↦ hinner_m a p
        _ = (N : ℝ) * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ a := by
            rw [← Finset.sum_filter (s := Finset.Icc 1 N) (p := Nat.Prime)
              (f := fun p ↦ (N : ℝ) / (p : ℝ) ^ a), Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            ring
        _ ≤ (N : ℝ) * ∑' p : Nat.Primes, (1 : ℝ) / (p.1 : ℝ) ^ a := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
            let P_sub : Finset Nat.Primes :=
              ((Finset.Icc 1 N).filter Nat.Prime).attach.map
                ⟨fun p ↦ (⟨p.1, (Finset.mem_filter.mp p.2).2⟩ : Nat.Primes), fun _ _ h ↦
                  Subtype.ext (Subtype.mk.inj h)⟩
            have hsum_p : (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ a) =
                ∑ p ∈ P_sub, (1 : ℝ) / (p.1 : ℝ) ^ a := by
              rw [← Finset.sum_attach ((Finset.Icc 1 N).filter Nat.Prime)
                (fun p ↦ (1 : ℝ) / (p : ℝ) ^ a), Finset.sum_map]
              rfl
            rw [hsum_p]
            exact (summable_primes_inv_pow (by omega)).sum_le_tsum P_sub fun _ _ ↦ by positivity
        _ ≤ (N : ℝ) * ((5 / 3) / (2 : ℝ) ^ a) :=
            mul_le_mul_of_nonneg_left (tsum_primes_inv_pow_le_of_three_le ha3) (Nat.cast_nonneg N)
    calc (∑ a ∈ Finset.Icc M0 N, ∑ p ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, g (a, p, m))
        ≤ ∑ a ∈ Finset.Icc M0 N, (N : ℝ) * ((5 / 3) / (2 : ℝ) ^ a) :=
          Finset.sum_le_sum hinner_p
      _ = (N : ℝ) * (5 / 3) * ∑ a ∈ Finset.Icc M0 N, ((1 / 2 : ℝ) ^ a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [one_div_pow]
          ring
      _ ≤ (N : ℝ) * (5 / 3) * ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + M0) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          let J : Finset ℕ := Finset.range (N + 1 - M0)
          have hsum_j : (∑ a ∈ Finset.Icc M0 N, (1 / 2 : ℝ) ^ a) ≤
              ∑ j ∈ J, (1 / 2 : ℝ) ^ (j + M0) := by
            refine Finset.sum_le_sum_of_injOn
              (f := fun a ↦ (1 / 2 : ℝ) ^ a) (g := fun j ↦ (1 / 2 : ℝ) ^ (j + M0))
              (fun a ↦ a - M0)
              (fun a ha b hb hab ↦ by
                dsimp only at hab
                have haM := (Finset.mem_Icc.mp ha).1
                have hbM := (Finset.mem_Icc.mp hb).1
                omega)
              (fun j hj ↦ by
                obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
                have ha1 := (Finset.mem_Icc.mp ha).1
                have ha2 := (Finset.mem_Icc.mp ha).2
                simp only [J, Finset.mem_range]
                omega)
              (fun a ha ↦ by
                have haM : M0 ≤ a := (Finset.mem_Icc.mp ha).1
                have hadd : a - M0 + M0 = a := Nat.sub_add_cancel haM
                rw [hadd])
              (fun _ _ _ ↦ by positivity)
          refine hsum_j.trans ?_
          have hgeom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + M0)) :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
              (add_left_injective M0)
          exact hgeom.sum_le_tsum J fun _ _ ↦ by positivity
      _ = (N : ℝ) * ((10 / 3) / (powerTowerTwo k : ℝ)) := by
          have hfun : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + M0)) =
              fun j : ℕ ↦ (1 / 2 : ℝ) ^ M0 * (1 / 2 : ℝ) ^ j := funext fun j ↦ by ring
          rw [hfun, (summable_geometric_of_lt_one (by norm_num) (by norm_num)).tsum_mul_left _,
            tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          have hpt : ((powerTowerTwo k : ℕ) : ℝ) = (2 : ℝ) ^ M0 := by
            have hk1 : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk1, powerTowerTwo, Nat.cast_pow, Nat.cast_ofNat]
          rw [hpt, one_div_pow]
          ring
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [div_le_iff₀ hNpos]
  linarith

/-- **Lemma 1(ii)**: for every integer `k ≥ 2`, `d_k < 4 / 2^{(k)}`. -/
theorem towerHeightEqDensity_lt_four_div_powerTowerTwo {k : ℕ} (hk : 2 ≤ k) :
    towerHeightEqDensity k < 4 / (powerTowerTwo k : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [towerHeightEqDensity_two_eq, powerTowerTwo_two]
    have hc2 : towerHeightLeDensity 2 ≤ 1 := towerHeightLeDensity_le_one 2
    have hpi : 0 < 6 / Real.pi ^ 2 := by positivity
    linarith
  · have hd := hasNatDensity_towerHeightSetEq (by omega : 1 ≤ k)
    have hle : towerHeightEqDensity k ≤ (10 / 3) / (powerTowerTwo k : ℝ) := by
      refine le_of_tendsto' hd fun N ↦ ?_
      rcases eq_or_ne N 0 with rfl | hN0
      · rw [Set.Icc_eq_empty (by omega), Set.inter_empty, Set.ncard_empty, Nat.cast_zero,
          zero_div]
        positivity
      · exact card_towerHeightSetEq_div_le hk3 (Nat.one_le_iff_ne_zero.mpr hN0)
    refine hle.trans_lt ?_
    have hpt_pos : (0 : ℝ) < (powerTowerTwo k : ℝ) := Nat.cast_pos.mpr (powerTowerTwo_pos k)
    exact div_lt_div_of_pos_right (by norm_num) hpt_pos

/-! ### Average tower height `∑_{k=1}^∞ k d_k < 7` (Section 6) -/

private theorem hasSum_nat_add_two_div_two_pow :
    HasSum (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2)) (3 / 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
  have hpart : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2) =
        3 / 2 - ((N + 3 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hpow2 : (2 : ℝ) ^ (N + 2) = (2 : ℝ) ^ (N + 1) * 2 := by rw [pow_succ]
      rw [hpow2]
      push_cast
      field_simp
      ring
  simp_rw [hpart]
  have hquad : ∀ N : ℕ, (N + 2) * (N + 1) ≤ 2 * 2 ^ (N + 1) := by
    intro N
    induction N with
    | zero => decide
    | succ N ih =>
      have hpow : 2 ^ (N + 2) = 2 * 2 ^ (N + 1) := by ring
      rcases eq_or_ne N 0 with rfl | hN0
      · decide
      · have hlin : N + 3 ≤ 2 * (N + 1) := by omega
        calc (N + 3) * (N + 2) ≤ (2 * (N + 1)) * (N + 2) := Nat.mul_le_mul_right _ hlin
          _ = 2 * ((N + 2) * (N + 1)) := by ring
          _ ≤ 2 * (2 * 2 ^ (N + 1)) := Nat.mul_le_mul_left 2 ih
          _ = 2 * 2 ^ (N + 2) := by rw [hpow]
  have htail : Tendsto (fun N : ℕ ↦ ((N + 3 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1)) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun N : ℕ ↦ (4 : ℝ) / (N : ℝ))
      (Eventually.of_forall fun _ ↦ by positivity) ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    rw [div_le_div_iff₀ (by positivity) hNpos]
    have hN : (N + 3) * N ≤ 2 * ((N + 2) * (N + 1)) := by nlinarith
    have hnat : ((N + 3) * N : ℝ) ≤ (4 * 2 ^ (N + 1) : ℝ) := by
      exact_mod_cast (le_trans hN (Nat.mul_le_mul_left 2 (hquad N))).trans_eq (by ring)
    push_cast at hnat ⊢
    exact hnat
  simpa using tendsto_const_nhds.sub htail

private theorem summable_mul_towerHeightEqDensity :
    Summable (fun k : ℕ ↦ (k : ℝ) * towerHeightEqDensity k) := by
  rw [← summable_nat_add_iff 2]
  refine (hasSum_nat_add_two_div_two_pow.summable.mul_left 4).of_nonneg_of_le
    (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (towerHeightEqDensity_nonneg _)) (fun k ↦ ?_)
  have hd_le : towerHeightEqDensity (k + 2) ≤ 4 / (2 : ℝ) ^ (k + 2) := by
    calc towerHeightEqDensity (k + 2)
        ≤ 4 / (powerTowerTwo (k + 2) : ℝ) :=
          (towerHeightEqDensity_lt_four_div_powerTowerTwo (by omega)).le
      _ ≤ 4 / (2 : ℝ) ^ (k + 2) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          exact_mod_cast pow_le_powerTowerTwo (by omega : 2 ≤ k + 2)
  calc ((k + 2 : ℕ) : ℝ) * towerHeightEqDensity (k + 2)
      ≤ ((k + 2 : ℕ) : ℝ) * (4 / (2 : ℝ) ^ (k + 2)) :=
        mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg _)
    _ = 4 * (((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2)) := by ring

/-- Section 6 bound: `∑_{k=1}^∞ k d_k < 7`. -/
theorem tsum_mul_towerHeightEqDensity_lt_seven :
    (∑' k : ℕ, (k : ℝ) * towerHeightEqDensity k) < 7 := by
  have hsum := summable_mul_towerHeightEqDensity
  rw [hsum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul, towerHeightEqDensity_one]
  have htail : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * towerHeightEqDensity (k + 2)) ≤ 6 := by
    have hle : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * towerHeightEqDensity (k + 2)) ≤
        ∑' k : ℕ, 4 * (((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2)) := by
      refine ((summable_nat_add_iff 2).mpr hsum).tsum_le_tsum (fun k ↦ ?_)
        (hasSum_nat_add_two_div_two_pow.summable.mul_left 4)
      have hd_le : towerHeightEqDensity (k + 2) ≤ 4 / (2 : ℝ) ^ (k + 2) := by
        calc towerHeightEqDensity (k + 2)
            ≤ 4 / (powerTowerTwo (k + 2) : ℝ) :=
              (towerHeightEqDensity_lt_four_div_powerTowerTwo (by omega)).le
          _ ≤ 4 / (2 : ℝ) ^ (k + 2) := by
              refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
              exact_mod_cast pow_le_powerTowerTwo (by omega : 2 ≤ k + 2)
      calc ((k + 2 : ℕ) : ℝ) * towerHeightEqDensity (k + 2)
          ≤ ((k + 2 : ℕ) : ℝ) * (4 / (2 : ℝ) ^ (k + 2)) :=
            mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg _)
        _ = 4 * (((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2)) := by ring
    rw [tsum_mul_left, hasSum_nat_add_two_div_two_pow.tsum_eq] at hle
    linarith
  have hpi : 6 / Real.pi ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  linarith

private theorem nat_le_powerTowerTwo (t : ℕ) : t ≤ powerTowerTwo t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · decide
  rcases eq_or_ne t 1 with rfl | ht1
  · decide
  have ht2 : 2 ≤ t := by omega
  exact (Nat.lt_two_pow_self.le).trans (pow_le_powerTowerTwo ht2)

/-- **Average height theorem** (, Section 6):
`lim_{N → ∞} N⁻¹ ∑_{n ≤ N} h(n) = ∑_{k=1}^∞ k d_k`. -/
theorem tendsto_average_towerHeight :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (towerHeight n : ℝ)) / (N : ℝ))
      atTop (𝓝 (∑' k : ℕ, (k : ℝ) * towerHeightEqDensity k)) := by
  let a : ℕ → ℕ → ℝ := fun N k ↦
    (k : ℝ) * (((towerHeightSetEq k ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ))
  let g : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else if k = 1 then 1 else 4 * ((k : ℝ) / (2 : ℝ) ^ k)
  have hg_sum : Summable g := by
    rw [← summable_nat_add_iff 2]
    refine (hasSum_nat_add_two_div_two_pow.summable.mul_left 4).congr fun k ↦ ?_
    simp [g]
  have hlim : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, a N k) atTop
      (𝓝 (∑' k : ℕ, (k : ℝ) * towerHeightEqDensity k)) := by
    refine tendsto_tsum_of_dominated_convergence hg_sum (fun k ↦ ?_) ?_
    · rcases eq_or_ne k 0 with rfl | hk0
      · simp [a]
      · exact (hasNatDensity_towerHeightSetEq (Nat.one_le_iff_ne_zero.mpr hk0)).const_mul (k : ℝ)
    · filter_upwards [eventually_ge_atTop 1] with N hN1
      intro k
      have hIcc_card : (Set.Icc 1 N).ncard = N := by
        rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel]
      rw [Real.norm_of_nonneg (by dsimp only [a]; positivity)]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [a, g]
      rcases eq_or_ne k 1 with rfl | hk1
      · simp only [a, g, Nat.cast_one, one_mul, one_ne_zero, ↓reduceIte]
        have hleN : (towerHeightSetEq 1 ∩ Set.Icc 1 N).ncard ≤ N := by
          calc (towerHeightSetEq 1 ∩ Set.Icc 1 N).ncard
              ≤ (Set.Icc 1 N).ncard :=
                Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Icc 1 N)
            _ = N := hIcc_card
        rw [div_le_one (Nat.cast_pos.mpr hN1)]
        exact_mod_cast hleN
      rcases eq_or_ne k 2 with rfl | hk2
      · simp only [a, g, OfNat.ofNat_ne_zero, ↓reduceIte,
          Nat.reduceEqDiff]
        have hleN : (towerHeightSetEq 2 ∩ Set.Icc 1 N).ncard ≤ N := by
          calc (towerHeightSetEq 2 ∩ Set.Icc 1 N).ncard
              ≤ (Set.Icc 1 N).ncard :=
                Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Icc 1 N)
            _ = N := hIcc_card
        have hdiv1 : ((towerHeightSetEq 2 ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ) ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr hN1)]
          exact_mod_cast hleN
        push_cast
        norm_num
        linarith
      · have hk3 : 3 ≤ k := by omega
        have hk0' : k ≠ 0 := by omega
        have hk1' : k ≠ 1 := by omega
        simp only [g, hk0', hk1', ↓reduceIte]
        have hcard := card_towerHeightSetEq_div_le hk3 hN1
        have hle_pow : (10 / 3 : ℝ) / (powerTowerTwo k : ℝ) ≤ 4 / (2 : ℝ) ^ k := by
          calc (10 / 3 : ℝ) / (powerTowerTwo k : ℝ)
              ≤ 4 / (powerTowerTwo k : ℝ) :=
                div_le_div_of_nonneg_right (by norm_num) (by positivity)
            _ ≤ 4 / (2 : ℝ) ^ k := by
                refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
                exact_mod_cast pow_le_powerTowerTwo (by omega : 2 ≤ k)
        calc a N k = (k : ℝ) * (((towerHeightSetEq k ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ)) := rfl
          _ ≤ (k : ℝ) * (4 / (2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left (hcard.trans hle_pow) (Nat.cast_nonneg k)
          _ = 4 * ((k : ℝ) / (2 : ℝ) ^ k) := by ring
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN1
  have htsum_eq : ∑' k : ℕ, a N k = ∑ k ∈ Finset.Icc 0 N, a N k := by
    rw [tsum_eq_sum]
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hkN : N < k := by omega
    have hemp : towerHeightSetEq k ∩ Set.Icc 1 N = ∅ := by
      ext n
      simp only [Set.mem_inter_iff, mem_towerHeightSetEq, Set.mem_Icc,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hn1 hnk hnN
      have hle_n : towerHeight n ≤ n :=
        (nat_le_powerTowerTwo (towerHeight n)).trans
          (powerTowerTwo_le_of_towerHeight_ge hn1.1 le_rfl)
      omega
    simp [a, hemp]
  rw [htsum_eq]
  simp_rw [a, ← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  norm_cast
  have htoFinset (k : ℕ) :
      (towerHeightSetEq k ∩ Set.Icc 1 N).ncard =
        ((Finset.Icc 1 N).filter (fun n ↦ towerHeight n = k)).card := by
    have hset : towerHeightSetEq k ∩ Set.Icc 1 N =
        ((Finset.Icc 1 N).filter (fun n ↦ towerHeight n = k) : Finset ℕ) := by
      ext n
      simp only [Set.mem_inter_iff, mem_towerHeightSetEq, Set.mem_Icc,
        Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
      tauto
    rw [hset, Set.ncard_coe_finset]
  simp_rw [htoFinset]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.Icc 1 N) (t := Finset.Icc 0 N) (g := towerHeight) (f := fun n ↦ towerHeight n)
    (fun n hn ↦ by
      rw [Finset.mem_Icc] at hn ⊢
      refine ⟨Nat.zero_le _, ?_⟩
      have hle_n : towerHeight n ≤ n :=
        (nat_le_powerTowerTwo (towerHeight n)).trans
          (powerTowerTwo_le_of_towerHeight_ge hn.1 le_rfl)
      omega)
  have hsum_eq :
      (∑ k ∈ Finset.Icc 0 N, k * ((Finset.Icc 1 N).filter (fun n ↦ towerHeight n = k)).card) =
        ∑ k ∈ Finset.Icc 0 N, ∑ n ∈ Finset.Icc 1 N with towerHeight n = k, towerHeight n := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl (fun n hn ↦ (Finset.mem_filter.mp hn).2),
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum_eq, hfib]

/-! ### Consecutive integers with arbitrarily large tower heights (Section 7) -/

private theorem prime_199 : Nat.Prime 199 := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by decide, fun m hm2 hmsq hdvd ↦ ?_⟩
  have hsq : m * m ≤ 199 := Nat.le_sqrt.mp hmsq
  have hm14 : m ≤ 14 := by nlinarith
  interval_cases m <;> revert hdvd <;> decide

private theorem prime_2221 : Nat.Prime 2221 := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by decide, fun m hm2 hmsq hdvd ↦ ?_⟩
  have hsq : m * m ≤ 2221 := Nat.le_sqrt.mp hmsq
  have hm47 : m ≤ 47 := by nlinarith
  interval_cases m <;> revert hdvd <;> decide

/-- Section 7 example: the first occurrence of three consecutive integers of tower height `3` is
`n_0 = 248750 = 2 · 5^{2^2} · 199`, `n_0 + 1 = 3^{2^2} · 37 · 83`,
`n_0 + 2 = 2^{2^2} · 7 · 2221`. -/
theorem triplet_248750 :
    towerHeight 248750 = 3 ∧ towerHeight 248751 = 3 ∧ towerHeight 248752 = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · have h5 : towerHeight (5 ^ 4) = 3 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
        towerHeight_prime_pow (by decide : Nat.Prime 5) (by norm_num),
        towerHeight_prime_sq Nat.prime_two]
    have h1 : towerHeight (2 * 5 ^ 4) = 3 := by
      rw [towerHeight_coprime_mul (by decide) (by decide) (by decide),
        towerHeight_prime Nat.prime_two, h5]
      decide
    rw [show (248750 : ℕ) = (2 * 5 ^ 4) * 199 by norm_num,
      towerHeight_coprime_mul (by decide) (by decide) (by decide), h1,
      towerHeight_prime prime_199]
    decide
  · have h3 : towerHeight (3 ^ 4) = 3 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
        towerHeight_prime_pow (by decide : Nat.Prime 3) (by norm_num),
        towerHeight_prime_sq Nat.prime_two]
    have h1 : towerHeight (3 ^ 4 * 37) = 3 := by
      rw [towerHeight_coprime_mul (by decide) (by decide) (by decide), h3,
        towerHeight_prime (by decide : Nat.Prime 37)]
      decide
    rw [show (248751 : ℕ) = (3 ^ 4 * 37) * 83 by norm_num,
      towerHeight_coprime_mul (by decide) (by decide) (by decide), h1,
      towerHeight_prime (by decide : Nat.Prime 83)]
    decide
  · have h2 : towerHeight (2 ^ 4) = 3 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
        towerHeight_prime_pow Nat.prime_two (by norm_num),
        towerHeight_prime_sq Nat.prime_two]
    have h1 : towerHeight (2 ^ 4 * 7) = 3 := by
      rw [towerHeight_coprime_mul (by decide) (by decide) (by decide), h2,
        towerHeight_prime (by decide : Nat.Prime 7)]
      decide
    rw [show (248752 : ℕ) = (2 ^ 4 * 7) * 2221 by norm_num,
      towerHeight_coprime_mul (by decide) (by decide) (by decide), h1,
      towerHeight_prime prime_2221]
    decide

private def towerPrimePow : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, k + 1 => p ^ towerPrimePow p k

private theorem towerPrimePow_pos {p : ℕ} (hp : p.Prime) : ∀ k : ℕ, 1 ≤ towerPrimePow p k
  | 0 => le_rfl
  | _ + 1 => Nat.one_le_pow _ _ hp.pos

private theorem towerHeight_towerPrimePow {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, 1 ≤ k → towerHeight (towerPrimePow p k) = k
  | 0, hk => absurd hk (by decide)
  | 1, _ => by
    simp only [towerPrimePow, pow_one]
    exact towerHeight_prime hp
  | k + 2, _ => by
    rw [towerPrimePow, towerHeight_prime_pow hp (towerPrimePow_pos hp (k + 1)),
      towerHeight_towerPrimePow hp (k + 1) (by omega), add_comm]

private theorem towerHeight_ge_of_exact_prime_pow_mod {p x k : ℕ} (hp : p.Prime) (hx : 1 ≤ x)
    (hk : 2 ≤ k)
    (hmod : x ≡ p ^ towerPrimePow p (k - 1) [MOD p ^ (towerPrimePow p (k - 1) + 1)]) :
    k ≤ towerHeight x := by
  let E := towerPrimePow p (k - 1)
  have hE_pos : 1 ≤ E := towerPrimePow_pos hp (k - 1)
  have hdvd_succ : p ^ E ∣ p ^ (E + 1) := pow_dvd_pow p (Nat.le_succ E)
  have hdvd_x : p ^ E ∣ x := by
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd x hdvd_succ, hmod,
      Nat.mod_mod_of_dvd (p ^ E) hdvd_succ, Nat.mod_self]
  have hndvd_x : ¬ p ^ (E + 1) ∣ x := by
    intro hdvd_hi
    have h0 : (p ^ E) % (p ^ (E + 1)) = 0 :=
      Eq.trans hmod.symm (Nat.mod_eq_zero_of_dvd hdvd_hi)
    have hlt : p ^ E < p ^ (E + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self E)
    rw [Nat.mod_eq_of_lt hlt] at h0
    exact (pow_pos hp.pos E).ne' h0
  have hv_ge : E ≤ x.factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp hdvd_x
  have hv_lt : x.factorization p < E + 1 := by
    by_contra hge
    exact hndvd_x ((hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega))
  have hv_eq : x.factorization p = E := by omega
  have hmem : p ∈ x.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, dvd_trans (dvd_pow_self p (by omega : E ≠ 0)) hdvd_x, by omega⟩
  have hx2 : 2 ≤ x := le_trans hp.two_le (Nat.le_of_dvd hx (Nat.dvd_of_mem_primeFactors hmem))
  rw [towerHeight_of_two_le hx2]
  have hle_sup := Finset.le_sup (f := fun q ↦ towerHeight (x.factorization q)) hmem
  rw [hv_eq, towerHeight_towerPrimePow hp (k - 1) (by omega)] at hle_sup
  omega

/-- **Section 7 Main Theorem**: for any integers `ℓ ≥ 2` and `k ≥ 2`, there exist infinitely
many positive integers `n` such that `h(n + j) ≥ k` for every `j ∈ {0, 1, …, ℓ - 1}`. -/
theorem exists_infinite_consecutive_towerHeight_ge {ℓ k : ℕ} (hℓ : 2 ≤ ℓ) (hk : 2 ≤ k) :
    {n : ℕ | ∀ j < ℓ, k ≤ towerHeight (n + j)}.Infinite := by
  have hcrt : ∀ r : ℕ, ∃ n₀ Q : ℕ, 1 ≤ Q ∧
      (∀ j < r,
        (Nat.nth Nat.Prime j) ^ (towerPrimePow (Nat.nth Nat.Prime j) (k - 1) + 1) ∣ Q) ∧
      (∀ j < r,
        n₀ + j ≡ (Nat.nth Nat.Prime j) ^ towerPrimePow (Nat.nth Nat.Prime j) (k - 1)
          [MOD (Nat.nth Nat.Prime j) ^ (towerPrimePow (Nat.nth Nat.Prime j) (k - 1) + 1)]) ∧
      (∀ q : ℕ, q.Prime → q ∣ Q → ∃ j < r, q = Nat.nth Nat.Prime j) := by
    intro r
    induction r with
    | zero =>
      refine ⟨0, 1, le_rfl, fun _ hj ↦ by omega, fun _ hj ↦ by omega, fun q hq hq1 ↦ ?_⟩
      exact absurd hq1 hq.not_dvd_one
    | succ r ih =>
      obtain ⟨n₀, Q, hQ_pos, hQ_dvd, hn₀_mod, hQ_primes⟩ := ih
      let p := Nat.nth Nat.Prime r
      have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime r
      let E := towerPrimePow p (k - 1)
      let m := p ^ (E + 1)
      have hm_pos : 1 ≤ m := pow_pos hp.pos _
      have hp_not_dvd : ¬p ∣ Q := by
        intro hpQ
        obtain ⟨j, hj, hjp⟩ := hQ_primes p hp hpQ
        have hinj := (Nat.nth_injective Nat.infinite_setOfPred_prime).eq_iff.mp hjp
        omega
      have hcop : Nat.Coprime Q m := by
        dsimp only [m]
        exact ((hp.coprime_iff_not_dvd.mpr hp_not_dvd).pow_left (E + 1)).symm
      let a := ((m - r % m) + p ^ E) % m
      let cr := Nat.chineseRemainder hcop n₀ a
      let n₁ := cr.1
      refine ⟨n₁, Q * m, Nat.mul_pos hQ_pos hm_pos, ?_, ?_, ?_⟩
      · intro j hj
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjr | rfl
        · exact dvd_mul_of_dvd_left (hQ_dvd j hjr) m
        · exact dvd_mul_of_dvd_right (dvd_refl m) Q
      · intro j hj
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjr | rfl
        · let pj := Nat.nth Nat.Prime j
          let mj := pj ^ (towerPrimePow pj (k - 1) + 1)
          have hmj_dvd_Q : mj ∣ Q := hQ_dvd j hjr
          have hmod_mj : n₁ ≡ n₀ [MOD mj] := cr.2.1.of_dvd hmj_dvd_Q
          have hmod_add : n₁ + j ≡ n₀ + j [MOD mj] := hmod_mj.add_right j
          exact hmod_add.trans (hn₀_mod j hjr)
        · have hmod_m : n₁ + j ≡ a + j [MOD m] := cr.2.2.add_right j
          have ha_r : a + j ≡ p ^ E [MOD m] := by
            have h1 : a + j ≡ (m - j % m + p ^ E) + j [MOD m] :=
              (Nat.mod_modEq _ m).add_right j
            have h2 : (m - j % m + p ^ E) + j ≡ p ^ E [MOD m] := by
              have hsub : m - j % m + p ^ E + j = m + (j - j % m) + p ^ E := by
                have h1 : j % m ≤ j := Nat.mod_le j m
                have h2' : j % m ≤ m := (Nat.mod_lt j hm_pos).le
                omega
              have hjm : (j - j % m) % m = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_sub_mod j)
              rw [hsub, Nat.ModEq, Nat.add_mod, Nat.add_mod m, Nat.mod_self, zero_add, hjm,
                Nat.zero_mod, zero_add, Nat.mod_mod]
            exact h1.trans h2
          exact hmod_m.trans ha_r
      · intro q hq hqQm
        rcases hq.dvd_mul.mp hqQm with hqQ | hqm
        · obtain ⟨j, hj, rfl⟩ := hQ_primes q hq hqQ
          exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
        · have hqp : q ∣ p := hq.dvd_of_dvd_pow hqm
          have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
          exact ⟨r, Nat.lt_succ_self r, hqp_eq⟩
  obtain ⟨n₀, Q, hQ1, hQ_dvd, hn₀_mod, _⟩ := hcrt ℓ
  have hp0 : (Nat.nth Nat.Prime 0).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0
  have hQ2 : 2 ≤ Q := le_trans (le_trans hp0.two_le (Nat.le_self_pow (by omega) _))
    (Nat.le_of_dvd hQ1 (hQ_dvd 0 (by omega)))
  have hQ_pos : 0 < Q := by omega
  let f : ℕ → ℕ := fun t ↦ n₀ + (t + 1) * Q
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ h
    have hmul : (t₁ + 1) * Q = (t₂ + 1) * Q := Nat.add_left_cancel h
    have hadd : t₁ + 1 = t₂ + 1 := Nat.eq_of_mul_eq_mul_right hQ_pos hmul
    omega
  refine Set.Infinite.mono (s := Set.range f) ?_ (Set.infinite_range_of_injective hf_inj)
  rintro _ ⟨t, rfl⟩ j hj
  let pj := Nat.nth Nat.Prime j
  have hpj : pj.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  let mj := pj ^ (towerPrimePow pj (k - 1) + 1)
  have hmod_mj : f t + j ≡ pj ^ towerPrimePow pj (k - 1) [MOD mj] := by
    have heq : f t + j = (n₀ + j) + (t + 1) * Q := by
      dsimp only [f]
      ring
    have hdiv : mj ∣ (t + 1) * Q := dvd_mul_of_dvd_right (hQ_dvd j hj) (t + 1)
    have hcongr : (n₀ + j) + (t + 1) * Q ≡ n₀ + j [MOD mj] := by
      rw [Nat.ModEq, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdiv, add_zero, Nat.mod_mod]
    rw [heq]
    exact hcongr.trans (hn₀_mod j hj)
  have hft_pos : 1 ≤ f t + j := by
    dsimp only [f]
    have : 1 ≤ (t + 1) * Q := Nat.mul_pos (by omega) hQ_pos
    omega
  exact towerHeight_ge_of_exact_prime_pow_mod hpj hft_pos hk hmod_mj

/-! ### Primes appearing in the tower factorization `M(q)` (Sections 1 & 7) -/

/-- Predicate expressing that the prime `q` appears in the tower factorization of `n`
(either dividing `n` directly or appearing in the tower factorization of some prime exponent
`v_p(n)`). -/
def containsPrimeInTower (q : ℕ) : ℕ → Prop
  | 0 => False
  | 1 => False
  | n + 2 =>
    q ∣ n + 2 ∨ ∃ p ∈ (n + 2).primeFactors.attach,
      have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
      have hlt : (n + 2).factorization p.1 < n + 2 :=
        (Nat.lt_pow_self hp.one_lt).trans_le
          (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (n + 2) p.1))
      containsPrimeInTower q ((n + 2).factorization p.1)

theorem containsPrimeInTower_of_dvd {q n : ℕ} (hn : 2 ≤ n) (hdvd : q ∣ n) :
    containsPrimeInTower q n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [containsPrimeInTower]
  exact Or.inl hdvd

/-- The set `M(q)` of positive integers whose tower factorization contains the prime `q`
(Sections 1 and 7). -/
def containsPrimeSet (q : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ containsPrimeInTower q n}

/-- Section 7 remark: the set `M(2)` of positive integers whose tower factorization contains `2`
has lower asymptotic density at least `1 / 2`. -/
theorem half_le_liminf_containsPrimeTwo :
    (1 / 2 : ℝ) ≤ Filter.liminf
      (fun N : ℕ ↦ ((containsPrimeSet 2 ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ)) atTop := by
  have hbound : ∀ᶠ N : ℕ in atTop,
      ((N / 2 : ℕ) : ℝ) / (N : ℝ) ≤
        ((containsPrimeSet 2 ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    norm_cast
    let S_fin : Set.Finite (containsPrimeSet 2 ∩ Set.Icc 1 N) :=
      (Set.finite_Icc 1 N).inter_of_right _
    have hsub : (Finset.Icc 1 (N / 2)).image (fun m ↦ 2 * m) ⊆ S_fin.toFinset := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_Icc] at hm
      rw [Set.Finite.mem_toFinset]
      simp only [Set.mem_inter_iff, containsPrimeSet, Set.mem_ofPred_eq, Set.mem_Icc]
      exact ⟨⟨by omega, containsPrimeInTower_of_dvd (by omega) (dvd_mul_right 2 m)⟩,
        by omega, by omega⟩
    rw [Set.ncard_eq_toFinset_card _ S_fin]
    calc N / 2 = (Finset.Icc 1 (N / 2)).card := by simp
      _ = ((Finset.Icc 1 (N / 2)).image (fun m ↦ 2 * m)).card :=
          (Finset.card_image_of_injective _ fun _ _ h ↦ by omega).symm
      _ ≤ S_fin.toFinset.card := Finset.card_le_card hsub
  have hlim_half : Tendsto (fun N : ℕ ↦ ((N / 2 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) - ((N % 2 : ℕ) : ℝ) / (2 * (N : ℝ)))
        atTop (𝓝 (1 / 2)) := by
      have hrem : Tendsto (fun N : ℕ ↦ ((N % 2 : ℕ) : ℝ) / (2 * (N : ℝ))) atTop (𝓝 0) := by
        refine squeeze_zero (g := fun N : ℕ ↦ (1 : ℝ) / (2 * (N : ℝ)))
          (fun _ ↦ by positivity) (fun N ↦ ?_)
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hlt : N % 2 < 2 := Nat.mod_lt N (by decide)
        exact_mod_cast (by omega : N % 2 ≤ 1)
      simpa using tendsto_const_nhds.sub hrem
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hdiv_mod : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod N 2).symm
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden : 2 * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) ≠ 0 := by
      rw [← hdiv_mod]
      exact hN0
    rw [hdiv_mod]
    field_simp [hden]
    ring
  have hliminf_eq : Filter.liminf (fun N : ℕ ↦ ((N / 2 : ℕ) : ℝ) / (N : ℝ)) atTop = 1 / 2 :=
    hlim_half.liminf_eq
  rw [← hliminf_eq]
  have hv_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun N : ℕ ↦ ((containsPrimeSet 2 ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ)) := by
    refine Filter.isBoundedUnder_of_eventually_le (a := (1 : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hle : (containsPrimeSet 2 ∩ Set.Icc 1 N).ncard ≤ N := by
      calc (containsPrimeSet 2 ∩ Set.Icc 1 N).ncard
          ≤ (Set.Icc 1 N).ncard := Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Icc 1 N)
        _ = N := by rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel]
    rw [div_le_one (Nat.cast_pos.mpr hN)]
    exact_mod_cast hle
  refine Filter.liminf_le_liminf hbound
    (Filter.isBoundedUnder_of_eventually_ge (a := (0 : ℝ))
      (Eventually.of_forall fun _ ↦ by positivity))
    hv_bdd.isCoboundedUnder_ge

end Papers.arxiv_2308_09149

