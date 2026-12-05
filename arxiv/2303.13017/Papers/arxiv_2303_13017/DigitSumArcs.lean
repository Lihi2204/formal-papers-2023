module
/-
Source paper attribution (adapted work):
- Title: "Directed graphs of integers with arcs determined by an arithmetic function"
- Authors: Phakhinkon Napp Phunphayap, Passawan Noppakaew, and Prapanpong Pongsriiam
- Source: arXiv:2303.13017 (v1), https://arxiv.org/abs/2303.13017v1
- Copyright © 2023 Phakhinkon Napp Phunphayap, Passawan Noppakaew, and Prapanpong Pongsriiam
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided without warranties per Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 formalization is an AI-generated adaptation of the source
  preprint; modifications consist of formalizing definitions, theorems, and proofs in Lean 4.
- Non-endorsement notice: Nothing in this adaptation constitutes or implies endorsement by the
  original authors or licensor.
-/

public import Papers.arxiv_2303_13017.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.FrobeniusNumber

/-!
# Out-Neighborhoods of Base-`b` Digit-Sum Arcs

This module establishes the structural and cofinite characterizations of the out-neighborhood
$\mathrm{Out}(s_b, n)$ (`arcOutSet (digitSum b) n`, abbreviating the canonical `PaperLib`
carriers `ArithmeticFunction.arcOutSet` and `ArithmeticFunction.digitSum`) of `n : ℕ+` under the
base-`b` sum-of-digits function $s_b$ (`b ≥ 2`), together with base-`10` examples, Section 3
remarks, and the `(e, b)`-happy function $S_{e,b}$, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_13017.arcOutSet_digitSum_subset_modEq_zero`,
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_subset_dvd`: congruence modulo `Nat.gcd (b - 1) n`.
* `Papers.arxiv_2303_13017.mul_mem_arcOutSet_digitSum`,
  `Papers.arxiv_2303_13017.multiples_subset_arcOutSet_digitSum`,
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_infinite`: positive-multiple closure, multiples of
  `digitSum b n`, and infinitude.
* `Papers.arxiv_2303_13017.arcOutSet_digitSum_eq_univ_iff`,
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_eq_univ_iff_eq_one_or`,
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_one`,
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_two_pow`: `Set.univ` criteria and specializations.
* `Papers.arxiv_2303_13017.setOf_mul_sub_one_le_subset_arcOutSet_digitSum`,
  `Papers.arxiv_2303_13017.exists_mul_dvd_digitSum_coprime_and_frobenius_subset`,
  `Papers.arxiv_2303_13017.setOf_sub_one_mul_le_subset_arcOutSet_digitSum`: Frobenius threshold
  inclusions and coprime-digit-sum multiples `(A, B)` when `Nat.gcd (b - 1) n = 1`.
* `Papers.arxiv_2303_13017.arcOutSet_digitSum_compl_finite_iff`,
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_subset_and_compl_finite_iff`: cofiniteness iff
  `Nat.gcd (b - 1) n = 1`.
* `Papers.arxiv_2303_13017.notMem_arcOutSet_digitSum_ten_thirtyThree`,
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_ten_thirtyThree_ssubset`,
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_ten_thirtyThree_ne`,
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_ten_three_eq`: base-`10` examples `n = 33, 3`.
* `Papers.arxiv_2303_13017.arcOutSet_digitSum_eq_modEq_zero_of_dvd`,
  `Papers.arxiv_2303_13017.infinite_not_dvd_inter_arcOutSet_digitSum`,
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_compl_finite_and_ne_univ`,
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_ten_seven_compl_finite_and_notMem_one`: Section 3
  criteria and the cofinite proper-subset benchmark `(b, n) = (10, 7)`.
* `Papers.arxiv_2303_13017.happyFunction`, `Papers.arxiv_2303_13017.happyFunction_def`,
  `Papers.arxiv_2303_13017.happyFunction_apply`,
  `Papers.arxiv_2303_13017.happyFunction_one_eq_digitSum`: `(e, b)`-happy function $S_{e,b}$.

## Source correspondence

* Source: `arXiv:2303.13017v1` (`main.tex`).
* Section 2, Theorem 1 (`\label{thm1}`, lines 119–183) and Equation (2) (`\label{2}`, line 136):
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_subset_modEq_zero`,
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_subset_dvd`,
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_one`,
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_two_pow`,
  `Papers.arxiv_2303_13017.setOf_mul_sub_one_le_subset_arcOutSet_digitSum`,
  `Papers.arxiv_2303_13017.exists_mul_dvd_digitSum_coprime_and_frobenius_subset`,
  `Papers.arxiv_2303_13017.setOf_sub_one_mul_le_subset_arcOutSet_digitSum`,
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_compl_finite_iff`, and
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_subset_and_compl_finite_iff`.
* Section 2, Theorem 2 (`\label{THM2}`, lines 189–196):
  `Papers.arxiv_2303_13017.multiples_subset_arcOutSet_digitSum` and
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_infinite`.
* Section 2, Theorem 3 (`\label{THM3}`, lines 198–208) and Remark (line 202):
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_eq_univ_iff` and
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_eq_univ_iff_eq_one_or`.
* Section 2, Example 4 (`\label{Ex4}`, lines 212–222):
  `Papers.arxiv_2303_13017.notMem_arcOutSet_digitSum_ten_thirtyThree`,
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_ten_thirtyThree_ssubset`, and
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_ten_thirtyThree_ne`.
* Section 2, Example 5 (`\label{Ex5}`, lines 226–228):
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_ten_three_eq`.
* Section 3, proved remarks in Questions 1, 3, and 4 (lines 319, 323, and 325):
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_eq_modEq_zero_of_dvd`,
  `Papers.arxiv_2303_13017.infinite_not_dvd_inter_arcOutSet_digitSum`, and
  `Papers.arxiv_2303_13017.arcOutSet_digitSum_compl_finite_and_ne_univ`.
* Section 3, Question 10 (lines 342–344):
  `Papers.arxiv_2303_13017.happyFunction`,
  `Papers.arxiv_2303_13017.happyFunction_def`,
  `Papers.arxiv_2303_13017.happyFunction_apply`, and
  `Papers.arxiv_2303_13017.happyFunction_one_eq_digitSum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_13017

open ArithmeticFunction hiding arcDigraph arcOutSet arcInSet digitSum
  arcDigraph_adj mem_arcOutSet_iff mem_arcInSet_iff digitSum_ten_123 digitSum_five_123

section DigitSumArcs

private lemma add_mem_arcOutSet_digitSum {b : ℕ} (hb : 2 ≤ b) {n u v : ℕ+}
    (hu : u ∈ arcOutSet (digitSum b) n) (hv : v ∈ arcOutSet (digitSum b) n) :
    u + v ∈ arcOutSet (digitSum b) n := by
  obtain ⟨N₁, hN₁_pos, hn₁, hs₁⟩ := mem_arcOutSet_iff_nat.mp hu
  obtain ⟨N₂, _, hn₂, hs₂⟩ := mem_arcOutSet_iff_nat.mp hv
  obtain ⟨k, hk⟩ : ∃ k : ℕ, N₁ < b ^ k := ⟨N₁, Nat.lt_pow_self (by omega)⟩
  refine mem_arcOutSet_iff_nat.mpr ⟨N₁ + b ^ k * N₂, by positivity, ?_, ?_⟩
  · exact dvd_add hn₁ (dvd_mul_of_dvd_right hn₂ (b ^ k))
  · rw [digitSum_add_pow_mul_of_lt hk N₂, hs₁, hs₂, PNat.add_coe]

/-- For `b ≥ 2` and `n : ℕ+`, every `u ∈ arcOutSet (digitSum b) n` is congruent to `0` modulo
`Nat.gcd (b - 1) n`. -/
theorem arcOutSet_digitSum_subset_modEq_zero {b : ℕ} (hb : 2 ≤ b) (n : ℕ+) :
    arcOutSet (digitSum b) n ⊆ {u : ℕ+ | (u : ℕ) ≡ 0 [MOD Nat.gcd (b - 1) n]} := by
  intro u hu
  obtain ⟨N, _, hnN, hsum⟩ := mem_arcOutSet_iff_nat.mp hu
  have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel (le_trans one_le_two hb)
  have hmod_b : digitSum b N ≡ N [MOD b - 1] := by
    rw [digitSum_apply, ← hb1]
    exact Nat.digitSum_modEq (b - 1) N (Nat.sub_pos_of_lt hb)
  have hmod : (u : ℕ) ≡ N [MOD Nat.gcd (b - 1) n] :=
    (hsum ▸ hmod_b).of_dvd (Nat.gcd_dvd_left (b - 1) n)
  have hdN : Nat.gcd (b - 1) n ∣ N := dvd_trans (Nat.gcd_dvd_right (b - 1) n) hnN
  exact hmod.trans (Nat.modEq_zero_iff_dvd.mpr hdN)

/-- For `b ≥ 2` and `n : ℕ+`, every `u ∈ arcOutSet (digitSum b) n` is divisible by
`Nat.gcd (b - 1) n`. -/
theorem arcOutSet_digitSum_subset_dvd {b : ℕ} (hb : 2 ≤ b) (n : ℕ+) :
    arcOutSet (digitSum b) n ⊆ {u : ℕ+ | Nat.gcd (b - 1) n ∣ (u : ℕ)} := by
  intro u hu
  exact Nat.modEq_zero_iff_dvd.mp (arcOutSet_digitSum_subset_modEq_zero hb n hu)

/-- For `b ≥ 2`, `arcOutSet (digitSum b) n` is closed under positive integer multiples. -/
theorem mul_mem_arcOutSet_digitSum {b : ℕ} (hb : 2 ≤ b) {n u : ℕ+}
    (hu : u ∈ arcOutSet (digitSum b) n) (k : ℕ+) :
    k * u ∈ arcOutSet (digitSum b) n := by
  induction k using PNat.recOn with
  | one =>
    rwa [one_mul]
  | succ m ih =>
    rw [add_one_mul]
    exact add_mem_arcOutSet_digitSum hb ih hu

/-- For `b ≥ 2` and `n : ℕ+`, every positive multiple of `digitSum b n` belongs to
`arcOutSet (digitSum b) n`. -/
theorem multiples_subset_arcOutSet_digitSum {b : ℕ} (hb : 2 ≤ b) (n : ℕ+) :
    {u : ℕ+ | digitSum b n ∣ (u : ℕ)} ⊆ arcOutSet (digitSum b) n := by
  intro u ⟨k, hk⟩
  have hs_pos : 0 < digitSum b n := digitSum_pos n.pos
  have hk_pos : 0 < k := by
    rcases eq_zero_or_pos k with rfl | hpos
    · exact absurd (hk.trans (mul_zero _)) u.ne_zero
    · exact hpos
  let s : ℕ+ := ⟨digitSum b n, hs_pos⟩
  let kp : ℕ+ := ⟨k, hk_pos⟩
  have hu_eq : u = kp * s := PNat.eq (hk.trans (mul_comm _ _))
  rw [hu_eq]
  exact mul_mem_arcOutSet_digitSum hb (self_apply_mem_arcOutSet hs_pos) kp

/-- For `b ≥ 2` and `n : ℕ+`, the out-neighborhood `arcOutSet (digitSum b) n` is infinite. -/
theorem arcOutSet_digitSum_infinite {b : ℕ} (hb : 2 ≤ b) (n : ℕ+) :
    (arcOutSet (digitSum b) n).Infinite := by
  have hs_pos : 0 < digitSum b n := digitSum_pos n.pos
  let f : ℕ → ℕ+ := fun k ↦ ⟨(k + 1) * digitSum b n, by positivity⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hval : (i + 1) * digitSum b n = (j + 1) * digitSum b n := congrArg PNat.val hij
    exact Nat.succ_inj.mp (Nat.eq_of_mul_eq_mul_right hs_pos hval)
  refine Set.infinite_of_injective_forall_mem hf_inj fun k ↦ ?_
  exact multiples_subset_arcOutSet_digitSum hb n ⟨k + 1, mul_comm _ _⟩

private lemma exists_dvd_pow_of_prime_dvd {b k : ℕ} (hk : 0 < k)
    (h : ∀ p : ℕ, p.Prime → p ∣ k → p ∣ b) : ∃ c : ℕ, k ∣ b ^ c := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk2
    · exact ⟨0, one_dvd _⟩
    · let p := k.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpk : p ∣ k := Nat.minFac_dvd k
      have hpb : p ∣ b := h p hp hpk
      have hdiv_pos : 0 < k / p := Nat.div_pos (Nat.le_of_dvd hk hpk) hp.pos
      have hdiv_lt : k / p < k := Nat.div_lt_self hk hp.one_lt
      have hdiv_dvd : k / p ∣ k := ⟨p, by rw [mul_comm, Nat.mul_div_cancel' hpk]⟩
      obtain ⟨c, hc⟩ := ih (k / p) hdiv_lt hdiv_pos fun q hq hqk ↦ h q hq (dvd_trans hqk hdiv_dvd)
      refine ⟨c + 1, ?_⟩
      rw [← Nat.mul_div_cancel' hpk, pow_succ']
      exact mul_dvd_mul hpb hc

/-- For `b ≥ 2` and `n : ℕ+`, the out-neighborhood `arcOutSet (digitSum b) n` equals `Set.univ` if
and only if `Nat.gcd (b - 1) n = 1` and every prime divisor of `n` divides `b`. -/
theorem arcOutSet_digitSum_eq_univ_iff {b : ℕ} (hb : 2 ≤ b) (n : ℕ+) :
    arcOutSet (digitSum b) n = Set.univ ↔
      Nat.gcd (b - 1) n = 1 ∧ ∀ p : ℕ, p.Prime → p ∣ (n : ℕ) → p ∣ b := by
  constructor
  · intro huniv
    have h1 : (1 : ℕ+) ∈ arcOutSet (digitSum b) n := huniv ▸ Set.mem_univ 1
    have hd1 : Nat.gcd (b - 1) n ∣ 1 := arcOutSet_digitSum_subset_dvd hb n h1
    refine ⟨Nat.dvd_one.mp hd1, fun p hp hpn ↦ ?_⟩
    obtain ⟨N, _, hnN, hsum1⟩ := mem_arcOutSet_iff_nat.mp h1
    obtain ⟨k, rfl⟩ := (digitSum_eq_one_iff (by omega)).mp hsum1
    exact hp.dvd_of_dvd_pow (dvd_trans hpn hnN)
  · rintro ⟨_, hall⟩
    obtain ⟨c, hc⟩ := exists_dvd_pow_of_prime_dvd n.pos hall
    rw [Set.eq_univ_iff_forall]
    intro u
    let S : ℕ := ∑ i ∈ Finset.range (u : ℕ), b ^ i
    have hS_pos : 0 < S := by
      refine Finset.sum_pos (fun i _ ↦ by positivity) ?_
      exact Finset.nonempty_range_iff.mpr u.ne_zero
    refine mem_arcOutSet_iff_nat.mpr ⟨b ^ c * S, by positivity, dvd_mul_of_dvd_left hc S, ?_⟩
    rw [digitSum_pow_mul (by omega), digitSum_geom_sum (by omega)]

/-- Equivalent form of the universality criterion separating `n = 1` from `n ≥ 2`. -/
theorem arcOutSet_digitSum_eq_univ_iff_eq_one_or {b : ℕ} (hb : 2 ≤ b) (n : ℕ+) :
    arcOutSet (digitSum b) n = Set.univ ↔
      n = 1 ∨ (2 ≤ n ∧ Nat.gcd (b - 1) n = 1 ∧ ∀ p : ℕ, p.Prime → p ∣ (n : ℕ) → p ∣ b) := by
  rw [arcOutSet_digitSum_eq_univ_iff hb]
  constructor
  · rintro ⟨hd, hall⟩
    rcases eq_or_lt_of_le (one_le : 1 ≤ n) with rfl | hn2
    · exact Or.inl rfl
    · exact Or.inr ⟨hn2, hd, hall⟩
  · rintro (rfl | ⟨_, hd, hall⟩)
    · exact ⟨Nat.gcd_one_right (b - 1), fun p hp hp1 ↦ absurd (Nat.dvd_one.mp hp1) hp.ne_one⟩
    · exact ⟨hd, hall⟩

/-- For any base `b ≥ 2`, `1` has a `digitSum b`-arc to every positive integer. -/
theorem arcOutSet_digitSum_one {b : ℕ} (hb : 2 ≤ b) :
    arcOutSet (digitSum b) 1 = Set.univ :=
  (arcOutSet_digitSum_eq_univ_iff_eq_one_or hb 1).mpr (Or.inl rfl)

/-- Every power `(2 : ℕ+) ^ k` has a `digitSum 2`-arc to every positive integer. -/
theorem arcOutSet_digitSum_two_pow (k : ℕ) :
    arcOutSet (digitSum 2) ((2 : ℕ+) ^ k) = Set.univ := by
  rw [arcOutSet_digitSum_eq_univ_iff (by decide)]
  refine ⟨by simp, fun p hp hpdvd ↦ ?_⟩
  rw [PNat.pow_coe] at hpdvd
  exact hp.dvd_of_dvd_pow hpdvd

/-- Frobenius threshold inclusion for `arcOutSet (digitSum b) n`: if `a` and `l` lie in
`arcOutSet (digitSum b) n` and are coprime, then every positive integer `u` with
`((a : ℕ) - 1) * ((l : ℕ) - 1) ≤ (u : ℕ)` belongs to `arcOutSet (digitSum b) n`. -/
theorem setOf_mul_sub_one_le_subset_arcOutSet_digitSum {b : ℕ} (hb : 2 ≤ b) {n a l : ℕ+}
    (ha : a ∈ arcOutSet (digitSum b) n) (hl : l ∈ arcOutSet (digitSum b) n)
    (hcop : Nat.Coprime (a : ℕ) (l : ℕ)) :
    {u : ℕ+ | ((a : ℕ) - 1) * ((l : ℕ) - 1) ≤ (u : ℕ)} ⊆ arcOutSet (digitSum b) n := by
  intro u hu
  rcases eq_or_lt_of_le (one_le : 1 ≤ a) with rfl | ha1
  · simpa using mul_mem_arcOutSet_digitSum hb ha u
  rcases eq_or_lt_of_le (one_le : 1 ≤ l) with rfl | hl1
  · simpa using mul_mem_arcOutSet_digitSum hb hl u
  have ha_gt : 1 < (a : ℕ) := ha1
  have hl_gt : 1 < (l : ℕ) := hl1
  have hfrob : (a : ℕ) * (l : ℕ) - (a : ℕ) - (l : ℕ) < (u : ℕ) := by
    have hle : ((a : ℕ) - 1) * ((l : ℕ) - 1) ≤ (u : ℕ) := hu
    have hmul : (a : ℕ) + (l : ℕ) ≤ (a : ℕ) * (l : ℕ) := Nat.add_le_mul ha_gt hl_gt
    rw [Nat.sub_sub]
    zify [hmul, ha_gt.le, hl_gt.le] at hle ⊢
    have hring : ((a : ℤ) - 1) * ((l : ℤ) - 1) = (a : ℤ) * (l : ℤ) - ((a : ℤ) + (l : ℤ)) + 1 := by
      ring
    linarith
  have hmem : (u : ℕ) ∈ AddSubmonoid.closure {(a : ℕ), (l : ℕ)} :=
    (frobeniusNumber_iff.mp (frobeniusNumber_pair hcop ha_gt hl_gt)).2 (u : ℕ) hfrob
  rw [AddSubmonoid.mem_closure_pair] at hmem
  obtain ⟨x, y, hxy⟩ := hmem
  simp only [smul_eq_mul] at hxy
  rcases eq_zero_or_pos x with rfl | hx
  · have hy : 0 < y := by
      rcases eq_zero_or_pos y with rfl | hpos
      · exact absurd (by simpa using hxy.symm) u.ne_zero
      · exact hpos
    let yp : ℕ+ := ⟨y, hy⟩
    have hu_eq : u = yp * l := PNat.eq (by rw [PNat.mul_coe]; simpa [yp] using hxy.symm)
    rw [hu_eq]
    exact mul_mem_arcOutSet_digitSum hb hl yp
  · let xp : ℕ+ := ⟨x, hx⟩
    rcases eq_zero_or_pos y with rfl | hy
    · have hu_eq : u = xp * a := PNat.eq (by rw [PNat.mul_coe]; simpa [xp] using hxy.symm)
      rw [hu_eq]
      exact mul_mem_arcOutSet_digitSum hb ha xp
    · let yp : ℕ+ := ⟨y, hy⟩
      have hu_eq : u = xp * a + yp * l :=
        PNat.eq (by rw [PNat.add_coe, PNat.mul_coe, PNat.mul_coe]; exact hxy.symm)
      rw [hu_eq]
      exact add_mem_arcOutSet_digitSum hb
        (mul_mem_arcOutSet_digitSum hb ha xp)
        (mul_mem_arcOutSet_digitSum hb hl yp)

private lemma exists_coprime_part_factorization (b : ℕ) {k : ℕ} (hk : 0 < k) :
    ∃ n_b m c : ℕ, k = n_b * m ∧ 0 < m ∧ Nat.Coprime m b ∧ n_b ∣ b ^ c := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let g := Nat.gcd k b
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b hk
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hg_pos) with hg1 | hg_gt
    · exact ⟨1, k, 0, (one_mul k).symm, hk, hg1.symm, one_dvd _⟩
    · have hgk : g ∣ k := Nat.gcd_dvd_left k b
      have hgb : g ∣ b := Nat.gcd_dvd_right k b
      have hdiv_pos : 0 < k / g := Nat.div_pos (Nat.le_of_dvd hk hgk) hg_pos
      have hdiv_lt : k / g < k := Nat.div_lt_self hk hg_gt
      obtain ⟨n_b', m, c', hk', hm_pos, hmb, hnb'⟩ := ih (k / g) hdiv_lt hdiv_pos
      refine ⟨g * n_b', m, c' + 1, ?_, hm_pos, hmb, ?_⟩
      · rw [mul_assoc, ← hk', Nat.mul_div_cancel' hgk]
      · rw [pow_succ']
        exact mul_dvd_mul hgb hnb'

private lemma sum_modEq {ι : Type*} (s : Finset ι) {f g : ι → ℕ} {m : ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD m]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD m] := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s has ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

private lemma sum_Icc_pow_mul_lt_and_digitSum {b φ : ℕ} (hb : 2 ≤ b) (hφ : 1 ≤ φ) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, b ^ (j * φ) < b ^ (k * φ + 1) ∧
      digitSum b (∑ j ∈ Finset.Icc 1 k, b ^ (j * φ)) = k := by
  induction k with
  | zero =>
    rw [Finset.Icc_eq_empty (by decide), Finset.sum_empty, ArithmeticFunction.map_zero,
      zero_mul, zero_add, pow_one]
    exact ⟨by omega, rfl⟩
  | succ k ih =>
    obtain ⟨hlt, hsum⟩ := ih
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]
    have hexp : k * φ + 1 ≤ (k + 1) * φ := by
      calc
        k * φ + 1 ≤ k * φ + φ := Nat.add_le_add_left hφ (k * φ)
        _ = (k + 1) * φ := (add_one_mul k φ).symm
    have hlt_next : ∑ j ∈ Finset.Icc 1 k, b ^ (j * φ) < b ^ ((k + 1) * φ) :=
      lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hexp)
    refine ⟨?_, ?_⟩
    · calc
        ∑ j ∈ Finset.Icc 1 k, b ^ (j * φ) + b ^ ((k + 1) * φ)
          < b ^ ((k + 1) * φ) + b ^ ((k + 1) * φ) :=
            Nat.add_lt_add_right hlt_next _
        _ = 2 * b ^ ((k + 1) * φ) := (two_mul _).symm
        _ ≤ b * b ^ ((k + 1) * φ) := Nat.mul_le_mul_right _ hb
        _ = b ^ ((k + 1) * φ + 1) := (pow_succ' b ((k + 1) * φ)).symm
    · rw [← mul_one (b ^ ((k + 1) * φ)), digitSum_add_pow_mul_of_lt hlt_next, hsum,
        digitSum_of_lt (by omega)]

private lemma digitSum_witness_B_inner {b k φ : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) (hφ_pos : 0 < φ)
    (hb_or_φ : 3 ≤ b ∨ 2 ≤ φ) :
    digitSum b (∑ j ∈ Finset.Icc 1 (k - 1), b ^ (j * φ) + (b / 2) * b ^ (k * φ - 1) +
      ((b + 1) / 2) * b ^ ((k + 1) * φ - 1)) = k - 1 + b := by
  let SB1 : ℕ := ∑ j ∈ Finset.Icc 1 (k - 1), b ^ (j * φ)
  let U : ℕ := SB1 + (b / 2) * b ^ (k * φ - 1)
  have hU : U < b ^ ((k + 1) * φ - 1) ∧ digitSum b U = (k - 1) + b / 2 := by
    rcases le_or_gt 2 φ with hφ2 | hφ1_lt
    · obtain ⟨hlt1, hsum1⟩ := sum_Icc_pow_mul_lt_and_digitSum hb hφ_pos (k - 1)
      have hexp1 : (k - 1) * φ + 1 ≤ k * φ - 1 := by
        have hmul : (k - 1) * φ + φ = k * φ := by
          rw [← add_one_mul]
          congr 1
          omega
        omega
      have hSB1_lt : SB1 < b ^ (k * φ - 1) :=
        lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega) hexp1)
      refine ⟨?_, ?_⟩
      · have hexp2 : k * φ ≤ (k + 1) * φ - 1 := by
          have hmul : k * φ + φ = (k + 1) * φ := (add_one_mul k φ).symm
          omega
        calc
          U < b ^ (k * φ - 1) + (b / 2) * b ^ (k * φ - 1) :=
            Nat.add_lt_add_right hSB1_lt _
          _ = (1 + b / 2) * b ^ (k * φ - 1) := (one_add_mul (b / 2) _).symm
          _ ≤ b * b ^ (k * φ - 1) := Nat.mul_le_mul_right _ (by omega)
          _ = b ^ (k * φ) := by
            rw [← pow_succ', Nat.sub_add_cancel (Nat.mul_pos (by omega) hφ_pos)]
          _ ≤ b ^ ((k + 1) * φ - 1) := Nat.pow_le_pow_right (by omega) hexp2
      · have hU_eq : U = SB1 + b ^ (k * φ - 1) * (b / 2) := by
          dsimp only [U]
          rw [mul_comm (b / 2)]
        rw [hU_eq, digitSum_add_pow_mul_of_lt hSB1_lt, hsum1, digitSum_of_lt (by omega)]
    · have hφ1 : φ = 1 := by omega
      have hb3 : 3 ≤ b := hb_or_φ.resolve_right (by omega)
      let SB0 : ℕ := ∑ j ∈ Finset.Icc 1 (k - 2), b ^ (j * φ)
      obtain ⟨hlt0, hsum0⟩ := sum_Icc_pow_mul_lt_and_digitSum hb hφ_pos (k - 2)
      have hSB1_split : SB1 = SB0 + b ^ (k - 1) := by
        dsimp only [SB1, SB0]
        have htop : k - 1 = (k - 2) + 1 := by omega
        rw [htop, Finset.sum_Icc_succ_top (by omega), ← htop, hφ1, mul_one]
      have hSB0_lt : SB0 < b ^ (k - 1) := by
        have hexp0 : (k - 2) * φ + 1 = k - 1 := by rw [hφ1]; omega
        rwa [hexp0] at hlt0
      have hU_eq : U = SB0 + b ^ (k - 1) * (1 + b / 2) := by
        dsimp only [U]
        rw [hSB1_split, hφ1, mul_one, add_assoc]
        congr 1
        ring
      refine ⟨?_, ?_⟩
      · rw [hU_eq, hφ1, mul_one, Nat.add_sub_cancel]
        calc
          SB0 + b ^ (k - 1) * (1 + b / 2)
            < b ^ (k - 1) + b ^ (k - 1) * (1 + b / 2) :=
              Nat.add_lt_add_right hSB0_lt _
          _ = (2 + b / 2) * b ^ (k - 1) := by ring
          _ ≤ b * b ^ (k - 1) := Nat.mul_le_mul_right _ (by omega)
          _ = b ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      · rw [hU_eq, digitSum_add_pow_mul_of_lt hSB0_lt, hsum0, digitSum_of_lt (by omega)]
        omega
  have hSB_eq : SB1 + (b / 2) * b ^ (k * φ - 1) + ((b + 1) / 2) * b ^ ((k + 1) * φ - 1) =
      U + b ^ ((k + 1) * φ - 1) * ((b + 1) / 2) := by
    dsimp only [U]
    rw [mul_comm ((b + 1) / 2)]
  rw [hSB_eq, digitSum_add_pow_mul_of_lt hU.1, hU.2, digitSum_of_lt (by omega)]
  omega

/-- When `b ≥ 2`, `Nat.gcd (b - 1) n = 1`, and `n` has a prime divisor not dividing `b`, there exist
positive multiples `A` and `B` of `n` with `digitSum b A = n`, `digitSum b B = n - 1 + b`,
`Nat.Coprime (digitSum b A) (digitSum b B)`, and Frobenius-threshold inclusion into
`arcOutSet (digitSum b) n`. -/
theorem exists_mul_dvd_digitSum_coprime_and_frobenius_subset {b : ℕ} (hb : 2 ≤ b) {n : ℕ+}
    (hd : Nat.gcd (b - 1) n = 1) (hp : ∃ p : ℕ, p.Prime ∧ p ∣ (n : ℕ) ∧ ¬p ∣ b) :
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ (n : ℕ) ∣ A ∧ (n : ℕ) ∣ B ∧
      digitSum b A = n ∧ digitSum b B = (n : ℕ) - 1 + b ∧
      Nat.Coprime (digitSum b A) (digitSum b B) ∧
      {u : ℕ+ | (digitSum b A - 1) * (digitSum b B - 1) ≤ (u : ℕ)} ⊆
        arcOutSet (digitSum b) n := by
  obtain ⟨p, hpp, hpn, hpnb⟩ := hp
  have hn2 : 2 ≤ (n : ℕ) := le_trans hpp.two_le (Nat.le_of_dvd n.pos hpn)
  obtain ⟨n_b, m, c, hn_eq, hm_pos, hmb, hnb_dvd⟩ := exists_coprime_part_factorization b n.pos
  have hm_gt : 1 < m := by
    have hpm : p ∣ m := by
      rcases hpp.dvd_mul.mp (hn_eq ▸ hpn) with hp_nb | hp_m
      · exact absurd (hpp.dvd_of_dvd_pow (dvd_trans hp_nb hnb_dvd)) hpnb
      · exact hp_m
    exact lt_of_lt_of_le Nat.one_lt_two (le_trans hpp.two_le (Nat.le_of_dvd hm_pos hpm))
  let φ := m.totient
  have hφ_pos : 0 < φ := Nat.totient_pos.mpr hm_pos
  have hnb_m_cop : Nat.Coprime n_b m :=
    Nat.Coprime.coprime_dvd_left hnb_dvd (hmb.symm.pow_left c)
  let SA : ℕ := ∑ j ∈ Finset.Icc 1 (n : ℕ), b ^ (j * φ)
  let SB1 : ℕ := ∑ j ∈ Finset.Icc 1 ((n : ℕ) - 1), b ^ (j * φ)
  let SB : ℕ := SB1 + (b / 2) * b ^ ((n : ℕ) * φ - 1) +
    ((b + 1) / 2) * b ^ (((n : ℕ) + 1) * φ - 1)
  let A : ℕ := b ^ c * SA
  let B : ℕ := b ^ c * SB
  have hA_pos : 0 < A := by
    have hSA_pos : 0 < SA := Finset.sum_pos (fun _ _ ↦ by positivity)
      (Finset.nonempty_Icc.mpr (by omega))
    positivity
  have hB_pos : 0 < B := by
    have hhalf_pos : 0 < (b + 1) / 2 := by omega
    have hterm_pos : 0 < ((b + 1) / 2) * b ^ (((n : ℕ) + 1) * φ - 1) := by positivity
    have hSB_pos : 0 < SB := by omega
    positivity
  have heuler : ∀ j : ℕ, b ^ (j * φ) ≡ 1 [MOD m] := fun j ↦ by
    rw [mul_comm, pow_mul]
    simpa using (Nat.ModEq.pow_totient hmb.symm).pow j
  have hm_dvd_n : m ∣ (n : ℕ) := ⟨n_b, hn_eq.trans (mul_comm n_b m)⟩
  have hm_SA : m ∣ SA := by
    have hmod : SA ≡ (n : ℕ) [MOD m] := by
      have h1 : SA ≡ ∑ _j ∈ Finset.Icc 1 (n : ℕ), 1 [MOD m] :=
        sum_modEq _ fun j _ ↦ heuler j
      simpa [Nat.card_Icc, show (n : ℕ) + 1 - 1 = (n : ℕ) by omega] using h1
    exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hm_dvd_n))
  have hm_SB : m ∣ SB := by
    have hnφ : 1 ≤ (n : ℕ) * φ := Nat.mul_pos n.pos hφ_pos
    have hn1φ : 1 ≤ ((n : ℕ) + 1) * φ := Nat.mul_pos (by omega) hφ_pos
    have hbSB : b * SB = b * SB1 + (b / 2) * b ^ ((n : ℕ) * φ) +
        ((b + 1) / 2) * b ^ (((n : ℕ) + 1) * φ) := by
      have h1 : b * ((b / 2) * b ^ ((n : ℕ) * φ - 1)) = (b / 2) * b ^ ((n : ℕ) * φ) := by
        rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hnφ]
      have h2 : b * (((b + 1) / 2) * b ^ (((n : ℕ) + 1) * φ - 1)) =
          ((b + 1) / 2) * b ^ (((n : ℕ) + 1) * φ) := by
        rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hn1φ]
      dsimp only [SB]
      rw [mul_add, mul_add, h1, h2]
    have hSB1_mod : SB1 ≡ (n : ℕ) - 1 [MOD m] := by
      have h1 : SB1 ≡ ∑ _j ∈ Finset.Icc 1 ((n : ℕ) - 1), 1 [MOD m] :=
        sum_modEq _ fun j _ ↦ heuler j
      simpa [Nat.card_Icc, show (n : ℕ) - 1 + 1 - 1 = (n : ℕ) - 1 by omega] using h1
    have hbSB_mod : b * SB ≡ b * (n : ℕ) [MOD m] := by
      rw [hbSB]
      have hmod_sum :
          b * SB1 + (b / 2) * b ^ ((n : ℕ) * φ) + ((b + 1) / 2) * b ^ (((n : ℕ) + 1) * φ) ≡
            b * ((n : ℕ) - 1) + (b / 2) * 1 + ((b + 1) / 2) * 1 [MOD m] :=
        ((Nat.ModEq.refl b).mul hSB1_mod).add ((Nat.ModEq.refl (b / 2)).mul (heuler n)) |>.add
          ((Nat.ModEq.refl ((b + 1) / 2)).mul (heuler ((n : ℕ) + 1)))
      have hrhs : b * ((n : ℕ) - 1) + (b / 2) * 1 + ((b + 1) / 2) * 1 = b * (n : ℕ) := by
        have hhalf : b / 2 + (b + 1) / 2 = b := by omega
        calc
          b * ((n : ℕ) - 1) + (b / 2) * 1 + ((b + 1) / 2) * 1
            = b * ((n : ℕ) - 1) + (b / 2 + (b + 1) / 2) := by omega
          _ = b * ((n : ℕ) - 1) + b := by rw [hhalf]
          _ = b * ((n : ℕ) - 1 + 1) := (mul_add_one b ((n : ℕ) - 1)).symm
          _ = b * (n : ℕ) := by rw [Nat.sub_add_cancel n.pos]
      rwa [hrhs] at hmod_sum
    have hm_bSB : m ∣ b * SB := Nat.modEq_zero_iff_dvd.mp
      (hbSB_mod.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hm_dvd_n b)))
    exact hmb.dvd_of_dvd_mul_left hm_bSB
  have hn_A : (n : ℕ) ∣ A := by
    rw [hn_eq]
    exact hnb_m_cop.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_left hnb_dvd SA)
      (dvd_mul_of_dvd_right hm_SA (b ^ c))
  have hn_B : (n : ℕ) ∣ B := by
    rw [hn_eq]
    exact hnb_m_cop.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_left hnb_dvd SB)
      (dvd_mul_of_dvd_right hm_SB (b ^ c))
  have hsA : digitSum b A = n := by
    rw [digitSum_pow_mul (by omega)]
    exact (sum_Icc_pow_mul_lt_and_digitSum hb hφ_pos n).2
  have hsB : digitSum b B = (n : ℕ) - 1 + b := by
    rw [digitSum_pow_mul (by omega)]
    have hb_or_φ : 3 ≤ b ∨ 2 ≤ φ := by
      rcases eq_or_lt_of_le hb with rfl | hb3
      · right
        have hm3 : 2 < m := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_gt) with rfl | hgt
          · exact absurd hmb (by decide)
          · exact hgt
        obtain ⟨t, ht⟩ := Nat.totient_even hm3
        omega
      · exact Or.inl hb3
    exact digitSum_witness_B_inner hb hn2 hφ_pos hb_or_φ
  have hcop : Nat.Coprime (digitSum b A) (digitSum b B) := by
    rw [hsA, hsB, show (n : ℕ) - 1 + b = (b - 1) + (n : ℕ) by omega]
    exact Nat.coprime_add_self_right.mpr (Nat.Coprime.symm hd)
  let a : ℕ+ := ⟨digitSum b A, hsA ▸ n.pos⟩
  let l : ℕ+ := ⟨digitSum b B, by omega⟩
  have ha_mem : a ∈ arcOutSet (digitSum b) n := mem_arcOutSet_iff_nat.mpr ⟨A, hA_pos, hn_A, rfl⟩
  have hl_mem : l ∈ arcOutSet (digitSum b) n := mem_arcOutSet_iff_nat.mpr ⟨B, hB_pos, hn_B, rfl⟩
  refine ⟨A, B, hA_pos, hB_pos, hn_A, hn_B, hsA, hsB, hcop, ?_⟩
  exact setOf_mul_sub_one_le_subset_arcOutSet_digitSum hb ha_mem hl_mem hcop

/-- For `b ≥ 2` and `n : ℕ+` with `Nat.gcd (b - 1) n = 1`, every positive integer `u` satisfying
`((n : ℕ) - 1) * ((n : ℕ) + b - 2) ≤ (u : ℕ)` belongs to `arcOutSet (digitSum b) n`. -/
theorem setOf_sub_one_mul_le_subset_arcOutSet_digitSum {b : ℕ} (hb : 2 ≤ b) {n : ℕ+}
    (hd : Nat.gcd (b - 1) n = 1) :
    {u : ℕ+ | ((n : ℕ) - 1) * ((n : ℕ) + b - 2) ≤ (u : ℕ)} ⊆
      arcOutSet (digitSum b) n := by
  by_cases hall : ∀ p : ℕ, p.Prime → p ∣ (n : ℕ) → p ∣ b
  · rw [(arcOutSet_digitSum_eq_univ_iff hb n).mpr ⟨hd, hall⟩]
    exact Set.subset_univ _
  · push Not at hall
    obtain ⟨A, B, _, _, _, _, hsA, hsB, _, hsub⟩ :=
      exists_mul_dvd_digitSum_coprime_and_frobenius_subset hb hd hall
    intro u hu
    apply hsub
    have hn_pos : 0 < (n : ℕ) := n.pos
    change (digitSum b A - 1) * (digitSum b B - 1) ≤ (u : ℕ)
    rw [hsA, hsB, show (n : ℕ) - 1 + b - 1 = (n : ℕ) + b - 2 by omega]
    exact hu

/-- For `b ≥ 2` and `n : ℕ+`, the complement of `arcOutSet (digitSum b) n` in `ℕ+` is finite if
and only if `Nat.gcd (b - 1) n = 1`. -/
theorem arcOutSet_digitSum_compl_finite_iff {b : ℕ} (hb : 2 ≤ b) (n : ℕ+) :
    (arcOutSet (digitSum b) n)ᶜ.Finite ↔ Nat.gcd (b - 1) n = 1 := by
  constructor
  · intro hfin
    let d := Nat.gcd (b - 1) n
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right (b - 1) n.pos
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with hd1 | hd_gt
    · exact hd1.symm
    · exfalso
      let f : ℕ → ℕ+ := fun k ↦ ⟨k * d + 1, by positivity⟩
      have hf_inj : Function.Injective f := by
        intro i j hij
        have hval : i * d + 1 = j * d + 1 := congrArg PNat.val hij
        exact Nat.eq_of_mul_eq_mul_right hd_pos (Nat.add_right_cancel hval)
      have hf_mem : ∀ k : ℕ, f k ∈ (arcOutSet (digitSum b) n)ᶜ := by
        intro k hk
        have hdvd : d ∣ k * d + 1 := arcOutSet_digitSum_subset_dvd hb n hk
        have hd1 : d ∣ 1 := (Nat.dvd_add_right (dvd_mul_left d k)).mp hdvd
        exact absurd (Nat.dvd_one.mp hd1) (by omega)
      exact (Set.infinite_of_injective_forall_mem hf_inj hf_mem) hfin
  · intro hd
    let a : ℕ+ := ⟨((n : ℕ) - 1) * ((n : ℕ) + b - 2) + 1, Nat.succ_pos _⟩
    have hsub : {u : ℕ+ | a ≤ u} ⊆ arcOutSet (digitSum b) n := by
      intro u hu
      refine setOf_sub_one_mul_le_subset_arcOutSet_digitSum hb hd ?_
      exact Nat.le_of_succ_le hu
    exact (compl_setOf_le_finite a).subset (Set.compl_subset_compl.mpr hsub)

/-- Combined statement of congruence inclusion modulo `Nat.gcd (b - 1) n` and cofiniteness
characterization for `arcOutSet (digitSum b) n` (`b ≥ 2`). -/
theorem arcOutSet_digitSum_subset_and_compl_finite_iff {b : ℕ} (hb : 2 ≤ b) (n : ℕ+) :
    arcOutSet (digitSum b) n ⊆ {u : ℕ+ | (u : ℕ) ≡ 0 [MOD Nat.gcd (b - 1) n]} ∧
      ((arcOutSet (digitSum b) n)ᶜ.Finite ↔ Nat.gcd (b - 1) n = 1) :=
  ⟨arcOutSet_digitSum_subset_modEq_zero hb n, arcOutSet_digitSum_compl_finite_iff hb n⟩

private lemma abs_ofDigits_neg_one_le_and_emod_two (l : List ℕ) :
    |Nat.ofDigits (-1 : ℤ) l| ≤ (l.sum : ℤ) ∧
      Nat.ofDigits (-1 : ℤ) l % 2 = (l.sum : ℤ) % 2 := by
  induction l with
  | nil =>
    change |(0 : ℤ)| ≤ 0 ∧ (0 : ℤ) % 2 = 0 % 2
    simp
  | cons d tl ih =>
    obtain ⟨hle, hmod⟩ := ih
    change |(d : ℤ) + (-1 : ℤ) * Nat.ofDigits (-1 : ℤ) tl| ≤ ↑(d :: tl).sum ∧
      ((d : ℤ) + (-1 : ℤ) * Nat.ofDigits (-1 : ℤ) tl) % 2 = ↑(d :: tl).sum % 2
    rw [List.sum_cons, Nat.cast_add]
    refine ⟨?_, ?_⟩
    · have htri : |(d : ℤ) + (-1 : ℤ) * Nat.ofDigits (-1 : ℤ) tl| ≤
          |(d : ℤ)| + |Nat.ofDigits (-1 : ℤ) tl| := by
        simpa using abs_add_le (d : ℤ) (-Nat.ofDigits (-1 : ℤ) tl)
      have hd_abs : |(d : ℤ)| = (d : ℤ) := abs_of_nonneg (Nat.cast_nonneg d)
      linarith
    · omega

/-- In base `10`, there is no `digitSum 10`-arc from `33` to `3`, because every multiple of `33` is
divisible by `11` and cannot have decimal digit sum `3`. -/
theorem notMem_arcOutSet_digitSum_ten_thirtyThree :
    (3 : ℕ+) ∉ arcOutSet (digitSum 10) 33 := by
  intro hmem
  obtain ⟨N, _, h33N, hsum⟩ := mem_arcOutSet_iff_nat.mp hmem
  rw [digitSum_apply] at hsum
  let L := Nat.digits 10 N
  have hLsum : L.sum = 3 := hsum
  obtain ⟨hle, hmod2⟩ := abs_ofDigits_neg_one_le_and_emod_two L
  have hzmod11 : (N : ℤ) ≡ Nat.ofDigits (-1 : ℤ) L [ZMOD 11] :=
    Nat.zmodeq_ofDigits_digits 11 10 (-1) (by decide) N
  have h11N : (11 : ℤ) ∣ (N : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_trans (by decide : 11 ∣ 33) h33N)
  have h11S : Nat.ofDigits (-1 : ℤ) L % 11 = 0 := by
    have h0 : (N : ℤ) % 11 = 0 := Int.emod_eq_zero_of_dvd h11N
    exact Eq.trans hzmod11.symm h0
  rw [hLsum] at hle hmod2
  have hS_bounds : -3 ≤ Nat.ofDigits (-1 : ℤ) L ∧ Nat.ofDigits (-1 : ℤ) L ≤ 3 := abs_le.mp hle
  omega

/-- For `b = 10` and `n = 33`, `arcOutSet (digitSum 10) 33` is a strict subset of
`{u : ℕ+ | (u : ℕ) ≡ 0 [MOD Nat.gcd (10 - 1) 33]}`. -/
theorem arcOutSet_digitSum_ten_thirtyThree_ssubset :
    arcOutSet (digitSum 10) 33 ⊂ {u : ℕ+ | (u : ℕ) ≡ 0 [MOD Nat.gcd (10 - 1) (33 : ℕ+)]} :=
  ⟨arcOutSet_digitSum_subset_modEq_zero (by decide) 33, fun hsub ↦
    notMem_arcOutSet_digitSum_ten_thirtyThree (hsub (by decide))⟩

/-- Inequality form of `arcOutSet_digitSum_ten_thirtyThree_ssubset`. -/
theorem arcOutSet_digitSum_ten_thirtyThree_ne :
    arcOutSet (digitSum 10) 33 ≠ {u : ℕ+ | (u : ℕ) ≡ 0 [MOD Nat.gcd (10 - 1) (33 : ℕ+)]} :=
  arcOutSet_digitSum_ten_thirtyThree_ssubset.ne

/-- If `digitSum b n` divides `Nat.gcd (b - 1) n` (`b ≥ 2`), then `arcOutSet (digitSum b) n` equals
`{u : ℕ+ | (u : ℕ) ≡ 0 [MOD Nat.gcd (b - 1) n]}`. -/
theorem arcOutSet_digitSum_eq_modEq_zero_of_dvd {b : ℕ} (hb : 2 ≤ b) {n : ℕ+}
    (hdvd : digitSum b n ∣ Nat.gcd (b - 1) n) :
    arcOutSet (digitSum b) n = {u : ℕ+ | (u : ℕ) ≡ 0 [MOD Nat.gcd (b - 1) n]} := by
  refine Set.Subset.antisymm (arcOutSet_digitSum_subset_modEq_zero hb n) fun u hu ↦ ?_
  have hd_u : Nat.gcd (b - 1) n ∣ (u : ℕ) := Nat.modEq_zero_iff_dvd.mp hu
  exact multiples_subset_arcOutSet_digitSum hb n (dvd_trans hdvd hd_u)

/-- For `b = 10` and `n = 3`, `arcOutSet (digitSum 10) 3` equals
`{u : ℕ+ | (u : ℕ) ≡ 0 [MOD Nat.gcd (10 - 1) 3]}`. -/
theorem arcOutSet_digitSum_ten_three_eq :
    arcOutSet (digitSum 10) 3 = {u : ℕ+ | (u : ℕ) ≡ 0 [MOD Nat.gcd (10 - 1) (3 : ℕ+)]} := by
  refine arcOutSet_digitSum_eq_modEq_zero_of_dvd (by decide) ?_
  rw [show digitSum 10 (3 : ℕ+) = 3 from digitSum_of_lt (by decide)]
  decide

/-- When `b ≥ 2`, `Nat.gcd (b - 1) n = 1`, and `2 ≤ digitSum b n`, `arcOutSet (digitSum b) n`
contains infinitely many positive integers not divisible by `digitSum b n`. -/
theorem infinite_not_dvd_inter_arcOutSet_digitSum {b : ℕ} (hb : 2 ≤ b) {n : ℕ+}
    (hd : Nat.gcd (b - 1) n = 1) (hs : 2 ≤ digitSum b n) :
    ({u : ℕ+ | ¬digitSum b n ∣ (u : ℕ)} ∩ arcOutSet (digitSum b) n).Infinite := by
  let s := digitSum b n
  let f : ℕ → ℕ+ := fun k ↦ ⟨k * s + 1, by positivity⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hval : i * s + 1 = j * s + 1 := congrArg PNat.val hij
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < s) (Nat.add_right_cancel hval)
  have hf_mem : ∀ k : ℕ, f k ∈ {u : ℕ+ | ¬s ∣ (u : ℕ)} := by
    intro k hdvd
    have hs1 : s ∣ 1 := (Nat.dvd_add_right (dvd_mul_left s k)).mp hdvd
    exact absurd (Nat.dvd_one.mp hs1) (by omega)
  have hA_inf : ({u : ℕ+ | ¬s ∣ (u : ℕ)}).Infinite :=
    Set.infinite_of_injective_forall_mem hf_inj hf_mem
  have hcompl_fin : (arcOutSet (digitSum b) n)ᶜ.Finite :=
    (arcOutSet_digitSum_compl_finite_iff hb n).mpr hd
  refine (hA_inf.sdiff hcompl_fin).mono fun u hu ↦ ?_
  exact ⟨hu.1, not_not.mp hu.2⟩

/-- When `b ≥ 2`, `Nat.gcd (b - 1) n = 1`, and some prime divides `n` without dividing `b`,
`arcOutSet (digitSum b) n` is a cofinite proper subset of `ℕ+`. -/
theorem arcOutSet_digitSum_compl_finite_and_ne_univ {b : ℕ} (hb : 2 ≤ b) {n : ℕ+}
    (hd : Nat.gcd (b - 1) n = 1) (hp : ∃ p : ℕ, p.Prime ∧ p ∣ (n : ℕ) ∧ ¬p ∣ b) :
    (arcOutSet (digitSum b) n)ᶜ.Finite ∧ arcOutSet (digitSum b) n ≠ Set.univ := by
  refine ⟨(arcOutSet_digitSum_compl_finite_iff hb n).mpr hd, fun huniv ↦ ?_⟩
  obtain ⟨p, hpp, hpn, hpnb⟩ := hp
  exact hpnb (((arcOutSet_digitSum_eq_univ_iff hb n).mp huniv).2 p hpp hpn)

/-- Intended-domain benchmark `(b, n) = (10, 7)`: `arcOutSet (digitSum 10) 7` has finite
complement, is a proper subset of `ℕ+`, and omits `1`. -/
theorem arcOutSet_digitSum_ten_seven_compl_finite_and_notMem_one :
    (arcOutSet (digitSum 10) 7)ᶜ.Finite ∧
      arcOutSet (digitSum 10) 7 ≠ Set.univ ∧
      (1 : ℕ+) ∉ arcOutSet (digitSum 10) 7 := by
  have hpair := arcOutSet_digitSum_compl_finite_and_ne_univ (b := 10) (n := 7) (by decide)
    (by decide) ⟨7, by decide, by decide, by decide⟩
  refine ⟨hpair.1, hpair.2, fun h1 ↦ hpair.2 ?_⟩
  rw [Set.eq_univ_iff_forall]
  intro u
  simpa using mul_mem_arcOutSet_digitSum (by decide) h1 u

/-- The `(e, b)`-happy arithmetic function $S_{e,b}$, mapping `n` to the sum of the `e`-th powers
of its base-`b` digits. -/
@[expose] def happyFunction (e b : ℕ) : ArithmeticFunction ℕ where
  toFun n := ((Nat.digits b n).map (· ^ e)).sum
  map_zero' := by simp

/-- Definitional unfolding of `Papers.arxiv_2303_13017.happyFunction`. -/
theorem happyFunction_def (e b : ℕ) :
    happyFunction e b = ⟨fun n ↦ ((Nat.digits b n).map (· ^ e)).sum, by simp⟩ :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2303_13017.happyFunction`. -/
@[simp, grind =]
theorem happyFunction_apply (e b n : ℕ) :
    happyFunction e b n = ((Nat.digits b n).map (· ^ e)).sum :=
  rfl

/-- At exponent `e = 1`, the `(1, b)`-happy function equals the base-`b` sum-of-digits function
`digitSum b`. -/
theorem happyFunction_one_eq_digitSum (b : ℕ) :
    happyFunction 1 b = digitSum b := by
  ext n
  simp

end DigitSumArcs

end Papers.arxiv_2303_13017
