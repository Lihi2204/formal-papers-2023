module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Masetti, "A new conjecture
   equivalent to Collatz conjecture", arXiv:2305.10117 (v1), https://arxiv.org/abs/2305.10117.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10117.Defs

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equivalence of the Arrival Conjectures with the Collatz Conjecture

This module proves the equivalence theorems of Section 3 of Masetti (`arXiv:2305.10117v1`):

1. **Invariant-measure equivalence (`arrivalMeasureConjecture_iff_collatzConjecture`)**:
   - Any finitely additive `PaperLib.PNat.collatzStep`-invariant set function $\mu$ on
     $\mathbb{N}^+$ induces a sequence $a_n = \mu(\{n\})$ satisfying `IsColInvariantSeq a`.
   - `ArrivalMeasureConjecture` holds if and only if `PaperLib.Nat.CollatzConjecture` holds. If a
     starting state $k \in \mathbb{N}^+$ never reaches $1$, either its forward orbit enters a
     non-trivial cycle $C \subseteq \mathbb{N}^+ \setminus \{1\}$ (giving the finite invariant mass
     $a_n = \mathbbm{1}_{n \in C}$) or its forward orbit is injective (giving the finite invariant
     counting mass $a_n = \#\{t \in \mathbb{Z} : x_t = n\} \in \{0, 1, 2\}$ along the bi-infinite
     orbit $x_t = 2^{-t} k$ for $t \le 0$, $x_t = d_{k,t}$ for $t \ge 0$).
2. **Unweighted arrival equivalence (`arrivalConjecture_iff_collatzConjecture`)**:
   - In `ℝ≥0∞`, $a_{k,n}^{\infty} = \mathrm{encard}\{i \ge 0 : d_{k,i} = n\}$ satisfies the
     unweighted recurrence Eq. (6), satisfies $a_{k,n}^{\infty} \ne 0 \iff \exists i, d_{k,i} = n$,
     and `ArrivalConjecture` ($\forall k, a_{k,1}^{\infty} \ne 0$) is equivalent to
     `PaperLib.Nat.CollatzConjecture`.
   - Along the $1 \to 4 \to 2 \to 1$ cycle, no finite nonnegative real solution to Eq. (6) exists
     for $k = 5$ or $k = 1$ (`no_nonneg_real_unweighted_arrival_solution_five`,
     `no_nonneg_real_unweighted_arrival_solution_one`).
3. **Weighted arrival equivalence (`weightedArrival_one_ne_zero_iff_collatzConjecture`)**:
   - For any strictly positive real weights $w_b, w_f > 0$ with $\max(w_b, w_f) < 1$ (i.e.,
     $w_b < 1$ and $w_f < 1$),
     $(\forall k \in \mathbb{N}^+, a_{k,1}(w_b, w_f) \ne 0) \iff$
     `PaperLib.Nat.CollatzConjecture`.

## Main declarations

- `Papers.arxiv_2305_10117.isColInvariantSeq_of_additive_invariant`:
  finitely additive `PaperLib.PNat.collatzStep`-invariant measures induce `IsColInvariantSeq`.
- `Papers.arxiv_2305_10117.isColInvariantSeq_cycle_one_four_two`:
  nonzero nonnegative witness for `IsColInvariantSeq`.
- `Papers.arxiv_2305_10117.isColInvariantSeq_pos_departureSeq`:
  positivity propagation along forward trajectories.
- `Papers.arxiv_2305_10117.arrivalMeasureConjecture_iff_collatzConjecture`:
  `ArrivalMeasureConjecture ↔ PaperLib.Nat.CollatzConjecture`.
- `Papers.arxiv_2305_10117.unweightedArrival_eq_recurrence`,
  `Papers.arxiv_2305_10117.unweightedArrival_ne_zero_iff`,
  `Papers.arxiv_2305_10117.arrivalConjecture_iff_collatzConjecture`.
- `Papers.arxiv_2305_10117.no_nonneg_real_unweighted_arrival_solution_five`,
  `Papers.arxiv_2305_10117.no_nonneg_real_unweighted_arrival_solution_one`.
- `Papers.arxiv_2305_10117.weightedArrival_one_ne_zero_iff_collatzConjecture`.

## Source correspondence

In `main.tex` (`arXiv:2305.10117v1`):

- Section 3, Eq. (5):
  `isColInvariantSeq_of_additive_invariant`.
- Conjecture 2:
  `arrivalMeasureConjecture_iff_collatzConjecture`.
- Eq. (6) and Conjecture 3:
  `unweightedArrival_eq_recurrence`, `unweightedArrival_ne_zero_iff`,
  `arrivalConjecture_iff_collatzConjecture`.

## Formalization Notes

- For Eq. (6), `no_nonneg_real_unweighted_arrival_solution_five` and
  `no_nonneg_real_unweighted_arrival_solution_one` formalize the obstruction along the
  $1 \to 4 \to 2 \to 1$ cycle showing that unweighted solutions must take the value $\infty$ in
  `ℝ≥0∞`.
-/

public section

open Filter Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_10117

/-! ### 1. Finitely Additive Invariant Measures and Positivity Propagation -/

/-- Any finitely additive set function `μ : Set ℕ+ → ℝ` invariant under `PaperLib.PNat.collatzStep`
induces a singleton mass sequence `a n := μ {n}` satisfying `IsColInvariantSeq`. -/
theorem isColInvariantSeq_of_additive_invariant (μ : Set ℕ+ → ℝ)
    (hadd : ∀ A B : Set ℕ+, Disjoint A B → μ (A ∪ B) = μ A + μ B)
    (hinv : ∀ E : Set ℕ+, μ E = μ (PaperLib.PNat.collatzStep ⁻¹' E)) :
    IsColInvariantSeq (fun n ↦ μ {n}) := by
  rw [isColInvariantSeq_def]
  intro n
  rw [hinv {n}]
  by_cases hpred : HasOddThirdPred n
  · have hpre : PaperLib.PNat.collatzStep ⁻¹' {n} = {2 * n} ∪ {oddThirdPred n} := by
      ext m
      simp only [mem_preimage, mem_singleton_iff, mem_union, collatzStep_eq_iff, hpred, true_and]
    have hdisj : Disjoint {2 * n} {oddThirdPred n} :=
      disjoint_singleton.mpr (two_mul_ne_oddThirdPred hpred)
    rw [hpre, hadd _ _ hdisj, ite_eq_left hpred]
  · have hpre : PaperLib.PNat.collatzStep ⁻¹' {n} = {2 * n} := by
      ext m
      simp only [mem_preimage, mem_singleton_iff, collatzStep_eq_iff, hpred, false_and, or_false]
    rw [hpre, ite_eq_right hpred, add_zero]

/-- Positivity propagation along a single step of `PaperLib.PNat.collatzStep` for any nonnegative
`Col`-invariant sequence. -/
theorem isColInvariantSeq_pos_collatzStep {a : ℕ+ → ℝ} (hnonneg : ∀ n : ℕ+, 0 ≤ a n)
    (hinv : IsColInvariantSeq a) {n : ℕ+} (hn : 0 < a n) :
    0 < a (PaperLib.PNat.collatzStep n) := by
  rw [isColInvariantSeq_def] at hinv
  rcases Nat.even_or_odd (n : ℕ) with hev | hodd
  · have h2 : 2 * PaperLib.PNat.collatzStep n = n := by
      apply PNat.eq
      have hstep : ((PaperLib.PNat.collatzStep n : ℕ+) : ℕ) = (n : ℕ) / 2 :=
        PaperLib.PNat.collatzStep_of_even hev
      obtain ⟨q, hq⟩ := hev
      simp only [PNat.mul_coe, PNat.val_ofNat, hstep]
      omega
    have hrec := hinv (PaperLib.PNat.collatzStep n)
    rw [h2] at hrec
    have htail : 0 ≤ if HasOddThirdPred (PaperLib.PNat.collatzStep n) then
        a (oddThirdPred (PaperLib.PNat.collatzStep n)) else 0 := by
      split_ifs
      · exact hnonneg _
      · exact le_rfl
    linarith
  · have hnot : ¬ Even (n : ℕ) := Nat.not_even_iff_odd.mpr hodd
    have hstep : PaperLib.PNat.collatzStep n = 3 * n + 1 :=
      PNat.eq (PaperLib.PNat.collatzStep_of_odd hnot)
    have hpred : HasOddThirdPred (3 * n + 1) := hasOddThirdPred_three_mul_add_one hodd
    have hrec := hinv (3 * n + 1)
    rw [ite_eq_left hpred, oddThirdPred_three_mul_add_one hodd] at hrec
    rw [hstep, hrec]
    linarith [hnonneg (2 * (3 * n + 1))]

/-- Positivity propagation along all iterates of the departure sequence. -/
theorem isColInvariantSeq_pos_departureSeq {a : ℕ+ → ℝ} (hnonneg : ∀ n : ℕ+, 0 ≤ a n)
    (hinv : IsColInvariantSeq a) {k : ℕ+} (hk : 0 < a k) (i : ℕ) :
    0 < a (departureSeq k i) := by
  induction i with
  | zero => simpa using hk
  | succ i ih =>
    rw [departureSeq_succ]
    exact isColInvariantSeq_pos_collatzStep hnonneg hinv ih

/-! ### 2. Bi-Infinite Orbits and Cycles for Non-Terminating Trajectories -/

private def biInfiniteOrbit (k : ℕ+) : ℤ → ℕ+
  | Int.ofNat i => departureSeq k i
  | Int.negSucc j => (2 : ℕ+) ^ (j + 1) * k

private lemma biInfiniteOrbit_step (k : ℕ+) (t : ℤ) :
    PaperLib.PNat.collatzStep (biInfiniteOrbit k t) = biInfiniteOrbit k (t + 1) := by
  cases t with
  | ofNat i =>
    change PaperLib.PNat.collatzStep (departureSeq k i) = departureSeq k (i + 1)
    exact (departureSeq_succ k i).symm
  | negSucc j =>
    cases j with
    | zero =>
      change PaperLib.PNat.collatzStep ((2 : ℕ+) ^ 1 * k) = departureSeq k 0
      rw [pow_one, departureSeq_zero]
      exact collatzStep_two_mul k
    | succ j =>
      have hsucc : (Int.negSucc (j + 1) : ℤ) + 1 = Int.negSucc j := by omega
      rw [hsucc]
      change PaperLib.PNat.collatzStep ((2 : ℕ+) ^ (j + 2) * k) = (2 : ℕ+) ^ (j + 1) * k
      have hpow : (2 : ℕ+) ^ (j + 2) * k = 2 * ((2 : ℕ+) ^ (j + 1) * k) := by
        rw [pow_succ', mul_assoc]
      rw [hpow]
      exact collatzStep_two_mul _

private lemma biInfiniteOrbit_ne_one {k : ℕ+} (hnever : ∀ i : ℕ, departureSeq k i ≠ 1) (t : ℤ) :
    biInfiniteOrbit k t ≠ 1 := by
  cases t with
  | ofNat i => exact hnever i
  | negSucc j =>
    intro heq
    have hval : (((2 : ℕ+) ^ (j + 1) * k : ℕ+) : ℕ) = 1 := congrArg PNat.val heq
    simp only [PNat.mul_coe, PNat.pow_coe, PNat.val_ofNat] at hval
    have h2 : 2 ≤ 2 ^ (j + 1) := Nat.le_self_pow (Nat.succ_ne_zero j) 2
    have hk : 1 ≤ (k : ℕ) := k.pos
    nlinarith

private lemma biInfiniteOrbit_fiber_finite {k : ℕ+} (hinj : Function.Injective (departureSeq k))
    (n : ℕ+) : {t : ℤ | biInfiniteOrbit k t = n}.Finite := by
  have hsub : {t : ℤ | biInfiniteOrbit k t = n} ⊆
      (Int.ofNat '' {i : ℕ | departureSeq k i = n}) ∪
      (Int.negSucc '' {j : ℕ | (2 : ℕ+) ^ (j + 1) * k = n}) := by
    intro t ht
    cases t with
    | ofNat i =>
      left
      exact ⟨i, ht, rfl⟩
    | negSucc j =>
      right
      exact ⟨j, ht, rfl⟩
  refine Finite.subset (Finite.union ?_ ?_) hsub
  · refine Finite.image _ (Set.Subsingleton.finite fun i₁ hi₁ i₂ hi₂ ↦ ?_)
    exact hinj (hi₁.trans hi₂.symm)
  · refine Finite.image _ (Set.Subsingleton.finite fun j₁ hj₁ j₂ hj₂ ↦ ?_)
    have heq : (2 : ℕ+) ^ (j₁ + 1) * k = (2 : ℕ+) ^ (j₂ + 1) * k := hj₁.trans hj₂.symm
    have hval : 2 ^ (j₁ + 1) * (k : ℕ) = 2 ^ (j₂ + 1) * (k : ℕ) := by
      simpa [PNat.mul_coe, PNat.pow_coe] using congrArg PNat.val heq
    have hpow : 2 ^ (j₁ + 1) = 2 ^ (j₂ + 1) := Nat.eq_of_mul_eq_mul_right k.pos hval
    have h1 : j₁ + 1 = j₂ + 1 := Nat.pow_right_injective (by omega) hpow
    omega

private lemma isColInvariantSeq_biInfiniteOrbit {k : ℕ+}
    (hinj : Function.Injective (departureSeq k)) :
    IsColInvariantSeq (fun n ↦ ({t : ℤ | biInfiniteOrbit k t = n}.ncard : ℝ)) := by
  rw [isColInvariantSeq_def]
  intro n
  have hfin_n : {t : ℤ | biInfiniteOrbit k t = n}.Finite := biInfiniteOrbit_fiber_finite hinj n
  have hfin_2n : {t : ℤ | biInfiniteOrbit k t = 2 * n}.Finite :=
    biInfiniteOrbit_fiber_finite hinj (2 * n)
  have hshift : {t : ℤ | biInfiniteOrbit k t = n}.ncard =
      {t : ℤ | PaperLib.PNat.collatzStep (biInfiniteOrbit k t) = n}.ncard := by
    refine Set.ncard_congr (fun t _ ↦ t - 1) ?_ ?_ ?_
    · intro t ht
      rw [Set.mem_ofPred_eq, biInfiniteOrbit_step, sub_add_cancel]
      exact ht
    · intro t₁ _ t₂ _ h
      omega
    · intro s hs
      refine ⟨s + 1, ?_, by omega⟩
      rw [Set.mem_ofPred_eq, ← biInfiniteOrbit_step]
      exact hs
  rw [hshift]
  by_cases hpred : HasOddThirdPred n
  · have hfin_o : {t : ℤ | biInfiniteOrbit k t = oddThirdPred n}.Finite :=
      biInfiniteOrbit_fiber_finite hinj (oddThirdPred n)
    have hunion : {t : ℤ | PaperLib.PNat.collatzStep (biInfiniteOrbit k t) = n} =
        {t : ℤ | biInfiniteOrbit k t = 2 * n} ∪
        {t : ℤ | biInfiniteOrbit k t = oddThirdPred n} := by
      ext t
      simp only [Set.mem_ofPred_eq, mem_union, collatzStep_eq_iff, hpred, true_and]
    have hdisj : Disjoint {t : ℤ | biInfiniteOrbit k t = 2 * n}
        {t : ℤ | biInfiniteOrbit k t = oddThirdPred n} := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      exact two_mul_ne_oddThirdPred hpred (ht1.symm.trans ht2)
    rw [hunion, Set.ncard_union_eq hdisj hfin_2n hfin_o, ite_eq_left hpred, Nat.cast_add]
  · have hunion : {t : ℤ | PaperLib.PNat.collatzStep (biInfiniteOrbit k t) = n} =
        {t : ℤ | biInfiniteOrbit k t = 2 * n} := by
      ext t
      simp only [Set.mem_ofPred_eq, collatzStep_eq_iff, hpred, false_and, or_false]
    rw [hunion, ite_eq_right hpred, add_zero]

private lemma isColInvariantSeq_cycle {c : ℕ+} {p : ℕ} (hp : 1 ≤ p)
    (hper : departureSeq c p = c) :
    IsColInvariantSeq (fun n ↦
      if n ∈ ((Finset.range p).image (departureSeq c) : Finset ℕ+) then (1 : ℝ) else 0) := by
  let C : Finset ℕ+ := (Finset.range p).image (departureSeq c)
  have hmaps : ∀ x ∈ C, PaperLib.PNat.collatzStep x ∈ C := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [Finset.mem_range] at hj
    rw [← departureSeq_succ, Finset.mem_image]
    by_cases hlt : j + 1 < p
    · exact ⟨j + 1, Finset.mem_range.mpr hlt, rfl⟩
    · have heq : j + 1 = p := by omega
      rw [heq, hper]
      exact ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hsurj : ∀ y ∈ C, ∃ x ∈ C, PaperLib.PNat.collatzStep x = y := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [Finset.mem_range] at hj
    cases j with
    | zero =>
      refine ⟨departureSeq c (p - 1), ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨p - 1, Finset.mem_range.mpr (by omega), rfl⟩
      · rw [← departureSeq_succ]
        have heq : p - 1 + 1 = p := by omega
        rw [heq, hper, departureSeq_zero]
    | succ j =>
      refine ⟨departureSeq c j, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
      · exact (departureSeq_succ c j).symm
  have hinj_on :
      ∀ x₁ ∈ C, ∀ x₂ ∈ C, PaperLib.PNat.collatzStep x₁ = PaperLib.PNat.collatzStep x₂ →
        x₁ = x₂ := by
    have hiter_id : ∀ x ∈ C, departureSeq x p = x := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, _, rfl⟩ := hx
      rw [← departureSeq_add, Nat.add_comm p j, departureSeq_add, hper]
    intro x₁ hx₁ x₂ hx₂ hstep
    have hid1 := hiter_id x₁ hx₁
    have hid2 := hiter_id x₂ hx₂
    have hp_split : p = (p - 1) + 1 := by omega
    rw [hp_split, departureSeq_add, departureSeq_succ, departureSeq_zero] at hid1 hid2
    rw [← hid1, ← hid2, hstep]
  rw [isColInvariantSeq_def]
  intro n
  change (if n ∈ C then (1 : ℝ) else 0) =
    (if 2 * n ∈ C then (1 : ℝ) else 0) +
    if HasOddThirdPred n then (if oddThirdPred n ∈ C then (1 : ℝ) else 0) else 0
  by_cases hnC : n ∈ C
  · obtain ⟨x, hxC, hxstep⟩ := hsurj n hnC
    rw [ite_eq_left hnC]
    rw [collatzStep_eq_iff] at hxstep
    rcases hxstep with rfl | ⟨hpred, rfl⟩
    · rw [ite_eq_left hxC]
      by_cases hpred : HasOddThirdPred n
      · have hnot : oddThirdPred n ∉ C := fun hoC ↦
          two_mul_ne_oddThirdPred hpred (hinj_on _ hxC _ hoC
            ((collatzStep_two_mul n).trans (collatzStep_oddThirdPred hpred).symm))
        rw [ite_eq_left hpred, ite_eq_right hnot, add_zero]
      · rw [ite_eq_right hpred, add_zero]
    · rw [ite_eq_left hpred, ite_eq_left hxC]
      have hnot : 2 * n ∉ C := fun h2C ↦
        two_mul_ne_oddThirdPred hpred (hinj_on _ h2C _ hxC
          ((collatzStep_two_mul n).trans (collatzStep_oddThirdPred hpred).symm))
      rw [ite_eq_right hnot, zero_add]
  · rw [ite_eq_right hnC]
    have hnot2 : 2 * n ∉ C := fun h2C ↦ hnC (collatzStep_two_mul n ▸ hmaps _ h2C)
    rw [ite_eq_right hnot2, zero_add]
    by_cases hpred : HasOddThirdPred n
    · have hnoto : oddThirdPred n ∉ C := fun hoC ↦
        hnC (collatzStep_oddThirdPred hpred ▸ hmaps _ hoC)
      rw [ite_eq_left hpred, ite_eq_right hnoto]
    · rw [ite_eq_right hpred]

/-- Non-vacuity and non-collapse witness for `IsColInvariantSeq`: the indicator of the
$1 \to 4 \to 2 \to 1$ cycle is nonnegative, nonzero (taking value `1` at `n = 1`), and
`Col`-invariant. -/
theorem isColInvariantSeq_cycle_one_four_two :
    ∃ a : ℕ+ → ℝ, (∀ n : ℕ+, 0 ≤ a n) ∧ IsColInvariantSeq a ∧ a 1 ≠ 0 := by
  let C : Finset ℕ+ := (Finset.range 3).image (departureSeq 1)
  refine ⟨fun n ↦ if n ∈ C then (1 : ℝ) else 0, ?_, ?_, ?_⟩
  · intro n; dsimp only; split_ifs <;> norm_num
  · exact isColInvariantSeq_cycle (c := 1) (p := 3) (by omega) departureSeq_one_three
  · have h1C : (1 : ℕ+) ∈ C :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    simp [h1C]

/-! ### 3. Main Equivalence Theorems -/

/-- **Main Theorem 1**: Conjecture 2 (`ArrivalMeasureConjecture`) is equivalent to the Collatz
conjecture (`PaperLib.Nat.CollatzConjecture`). -/
theorem arrivalMeasureConjecture_iff_collatzConjecture :
    ArrivalMeasureConjecture ↔ PaperLib.Nat.CollatzConjecture := by
  rw [PaperLib.Nat.collatzConjecture_iff_pnat, arrivalMeasureConjecture_def]
  constructor
  · intro hmeas
    by_contra hnot
    push Not at hnot
    obtain ⟨k, hnever⟩ := hnot
    by_cases hinj : Function.Injective (departureSeq k)
    · let a : ℕ+ → ℝ := fun n ↦ ({t : ℤ | biInfiniteOrbit k t = n}.ncard : ℝ)
      have hnonneg : ∀ n : ℕ+, 0 ≤ a n := fun _ ↦ Nat.cast_nonneg _
      have hinv : IsColInvariantSeq a := isColInvariantSeq_biInfiniteOrbit hinj
      have hak : 0 < a k := by
        have hfin : {t : ℤ | biInfiniteOrbit k t = k}.Finite :=
          biInfiniteOrbit_fiber_finite hinj k
        have hmem : (0 : ℤ) ∈ {t : ℤ | biInfiniteOrbit k t = k} := rfl
        have hpos : 0 < {t : ℤ | biInfiniteOrbit k t = k}.ncard :=
          (Set.ncard_pos hfin).mpr ⟨0, hmem⟩
        exact Nat.cast_pos.mpr hpos
      have ha1 := hmeas a hnonneg hinv k hak
      have hempty : {t : ℤ | biInfiniteOrbit k t = 1} = ∅ := by
        ext t
        simp [biInfiniteOrbit_ne_one hnever t]
      have ha1_zero : a 1 = 0 := by simp [a, hempty]
      linarith
    · unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨i₁, i₂, heq, hne⟩ := hinj
      wlog hlt : i₁ < i₂ generalizing i₁ i₂
      · exact this i₂ i₁ heq.symm hne.symm (by omega)
      let p : ℕ := i₂ - i₁
      let c : ℕ+ := departureSeq k i₁
      have hp : 1 ≤ p := by omega
      have hper : departureSeq c p = c := by
        dsimp only [c, p]
        rw [← departureSeq_add]
        have hsum : i₂ - i₁ + i₁ = i₂ := by omega
        rw [hsum, heq]
      let C : Finset ℕ+ := (Finset.range p).image (departureSeq c)
      let a : ℕ+ → ℝ := fun n ↦ if n ∈ C then 1 else 0
      have hnonneg : ∀ n : ℕ+, 0 ≤ a n := by
        intro n; dsimp only [a]; split_ifs <;> norm_num
      have hinv : IsColInvariantSeq a := isColInvariantSeq_cycle hp hper
      have hcC : c ∈ C :=
        Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
      have hak : 0 < a c := by simp [a, hcC]
      have ha1 := hmeas a hnonneg hinv c hak
      have h1C : (1 : ℕ+) ∉ C := by
        rw [Finset.mem_image]
        rintro ⟨j, _, hj⟩
        dsimp only [c] at hj
        rw [← departureSeq_add] at hj
        exact hnever (j + i₁) hj
      have ha1_zero : a 1 = 0 := by simp [a, h1C]
      linarith
  · intro hcol a hnonneg hinv k hak
    obtain ⟨m, hm⟩ := hcol k
    have hpos := isColInvariantSeq_pos_departureSeq hnonneg hinv hak m
    rwa [departureSeq_def, hm] at hpos

/-- In `ℝ≥0∞`, the unweighted trajectory-hitting sequence `unweightedArrival k n` satisfies
the unweighted arrival recurrence Eq. (6) identically for all `k, n : ℕ+`. -/
theorem unweightedArrival_eq_recurrence (k n : ℕ+) :
    unweightedArrival k n =
      (if n = k then 1 else 0) + unweightedArrival k (2 * n) +
        if HasOddThirdPred n then unweightedArrival k (oddThirdPred n) else 0 := by
  rw [unweightedArrival_def]
  have hdecomp : {i : ℕ | departureSeq k i = n} =
      ({i : ℕ | departureSeq k i = n} ∩ {0}) ∪
      ({i : ℕ | departureSeq k i = n} \ {0}) :=
    (Set.inter_union_sdiff _ _).symm
  have hdisj0 : Disjoint ({i : ℕ | departureSeq k i = n} ∩ {0})
      ({i : ℕ | departureSeq k i = n} \ {0}) :=
    disjoint_inf_sdiff
  rw [hdecomp, encard_union_eq hdisj0]
  have h0 : ({i : ℕ | departureSeq k i = n} ∩ {0}).encard = if n = k then 1 else 0 := by
    by_cases hnk : n = k
    · subst hnk
      have hset : ({i : ℕ | departureSeq n i = n} ∩ {0}) = {0} := by
        ext i; simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_singleton_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ rfl, h⟩⟩
      rw [hset, encard_singleton, ite_eq_left rfl]
    · have hset : ({i : ℕ | departureSeq k i = n} ∩ {0}) = ∅ := by
        ext i; simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_singleton_iff, mem_empty_iff_false,
          iff_false, not_and]
        intro hi h0i
        subst h0i
        exact hnk hi.symm
      rw [hset, encard_empty, ite_eq_right hnk]
  rw [h0]
  have hshift : ({i : ℕ | departureSeq k i = n} \ {0}).encard =
      {j : ℕ | departureSeq k (j + 1) = n}.encard := by
    have himg : ({i : ℕ | departureSeq k i = n} \ {0}) =
        Nat.succ '' {j : ℕ | departureSeq k (j + 1) = n} := by
      ext i
      cases i with
      | zero => simp
      | succ j => simp
    rw [himg, Function.Injective.encard_image Nat.succ_injective]
  rw [hshift]
  by_cases hpred : HasOddThirdPred n
  · have hunion : {j : ℕ | departureSeq k (j + 1) = n} =
        {j : ℕ | departureSeq k j = 2 * n} ∪
        {j : ℕ | departureSeq k j = oddThirdPred n} := by
      ext j
      simp only [Set.mem_ofPred_eq, mem_union, departureSeq_succ, collatzStep_eq_iff,
        hpred, true_and]
    have hdisj : Disjoint {j : ℕ | departureSeq k j = 2 * n}
        {j : ℕ | departureSeq k j = oddThirdPred n} := by
      rw [Set.disjoint_left]
      intro j hj1 hj2
      exact two_mul_ne_oddThirdPred hpred (hj1.symm.trans hj2)
    rw [hunion, encard_union_eq hdisj, ite_eq_left hpred]
    simp only [unweightedArrival_def, add_assoc]
    split_ifs <;> simp
  · have hunion : {j : ℕ | departureSeq k (j + 1) = n} =
        {j : ℕ | departureSeq k j = 2 * n} := by
      ext j
      simp only [Set.mem_ofPred_eq, departureSeq_succ, collatzStep_eq_iff,
        hpred, false_and, or_false]
    rw [hunion, ite_eq_right hpred]
    simp only [unweightedArrival_def, add_zero]
    split_ifs <;> simp

/-- Support characterization (Eq. 3) for `unweightedArrival`: `unweightedArrival k n ≠ 0` if
and only if `n` appears in the departure sequence of `k`. -/
theorem unweightedArrival_ne_zero_iff (k n : ℕ+) :
    unweightedArrival k n ≠ 0 ↔ ∃ i : ℕ, departureSeq k i = n := by
  rw [unweightedArrival_def]
  constructor
  · intro hne
    by_contra hemp
    apply hne
    have hempty : {i : ℕ | departureSeq k i = n} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hemp
    simp [hempty]
  · rintro ⟨i, hi⟩ heq
    have hnonempty : {i : ℕ | departureSeq k i = n}.Nonempty := ⟨i, hi⟩
    simp [Set.nonempty_iff_ne_empty.mp hnonempty] at heq

/-- **Main Theorem 2**: Conjecture 3 (`ArrivalConjecture`) is equivalent to the Collatz
conjecture (`PaperLib.Nat.CollatzConjecture`). -/
theorem arrivalConjecture_iff_collatzConjecture :
    ArrivalConjecture ↔ PaperLib.Nat.CollatzConjecture := by
  rw [arrivalConjecture_def, PaperLib.Nat.collatzConjecture_iff_pnat]
  refine forall_congr' fun k ↦ ?_
  exact unweightedArrival_ne_zero_iff k 1

/-- Obstruction along the $1 \to 4 \to 2 \to 1$ cycle: no nonnegative real-valued sequence
`a : ℕ+ → ℝ` can satisfy the unweighted recurrence Eq. (6) for `k = 5`. -/
theorem no_nonneg_real_unweighted_arrival_solution_five :
    ¬ ∃ a : ℕ+ → ℝ, (∀ n : ℕ+, 0 ≤ a n) ∧
      ∀ n : ℕ+, a n = (if n = 5 then 1 else 0) + a (2 * n) +
        if HasOddThirdPred n then a (oddThirdPred n) else 0 := by
  rintro ⟨a, hnonneg, hrec⟩
  have h1 := hrec 1
  have h2 := hrec 2
  have h4 := hrec 4
  have h5 := hrec 5
  have h8 := hrec 8
  have h16 := hrec 16
  have hp1 : ¬ HasOddThirdPred 1 := by decide
  have hp2 : ¬ HasOddThirdPred 2 := by decide
  have hp4 : HasOddThirdPred 4 := by decide
  have hp5 : ¬ HasOddThirdPred 5 := by decide
  have hp8 : ¬ HasOddThirdPred 8 := by decide
  have hp16 : HasOddThirdPred 16 := by decide
  rw [ite_eq_right (by decide : (1 : ℕ+) ≠ 5), ite_eq_right hp1] at h1
  rw [ite_eq_right (by decide : (2 : ℕ+) ≠ 5), ite_eq_right hp2] at h2
  rw [ite_eq_right (by decide : (4 : ℕ+) ≠ 5), ite_eq_left hp4] at h4
  rw [ite_eq_left rfl, ite_eq_right hp5] at h5
  rw [ite_eq_right (by decide : (8 : ℕ+) ≠ 5), ite_eq_right hp8] at h8
  rw [ite_eq_right (by decide : (16 : ℕ+) ≠ 5), ite_eq_left hp16] at h16
  have ho4 : oddThirdPred 4 = 1 := by decide
  have ho16 : oddThirdPred 16 = 5 := by decide
  rw [ho4] at h4
  rw [ho16] at h16
  have h2_1 : (2 : ℕ+) * 1 = 2 := by decide
  have h2_2 : (2 : ℕ+) * 2 = 4 := by decide
  have h2_4 : (2 : ℕ+) * 4 = 8 := by decide
  have h2_5 : (2 : ℕ+) * 5 = 10 := by decide
  have h2_8 : (2 : ℕ+) * 8 = 16 := by decide
  have h2_16 : (2 : ℕ+) * 16 = 32 := by decide
  rw [h2_1] at h1
  rw [h2_2] at h2
  rw [h2_4] at h4
  rw [h2_5] at h5
  rw [h2_8] at h8
  rw [h2_16] at h16
  linarith [hnonneg 10, hnonneg 32]

/-- Obstruction along the $1 \to 4 \to 2 \to 1$ cycle: no finite real-valued sequence
`a : ℕ+ → ℝ` can satisfy the unweighted recurrence Eq. (6) for `k = 1` with `0 ≤ a 8`. -/
theorem no_nonneg_real_unweighted_arrival_solution_one :
    ¬ ∃ a : ℕ+ → ℝ, (∀ n : ℕ+, 0 ≤ a n) ∧
      ∀ n : ℕ+, a n = (if n = 1 then 1 else 0) + a (2 * n) +
        if HasOddThirdPred n then a (oddThirdPred n) else 0 := by
  rintro ⟨a, hnonneg, hrec⟩
  have h1 := hrec 1
  have h2 := hrec 2
  have h4 := hrec 4
  have hp1 : ¬ HasOddThirdPred 1 := by decide
  have hp2 : ¬ HasOddThirdPred 2 := by decide
  have hp4 : HasOddThirdPred 4 := by decide
  rw [ite_eq_left rfl, ite_eq_right hp1] at h1
  rw [ite_eq_right (by decide : (2 : ℕ+) ≠ 1), ite_eq_right hp2] at h2
  rw [ite_eq_right (by decide : (4 : ℕ+) ≠ 1), ite_eq_left hp4] at h4
  have ho4 : oddThirdPred 4 = 1 := by decide
  have h2_1 : (2 : ℕ+) * 1 = 2 := by decide
  have h2_2 : (2 : ℕ+) * 2 = 4 := by decide
  have h2_4 : (2 : ℕ+) * 4 = 8 := by decide
  rw [ho4, h2_4] at h4
  rw [h2_1] at h1
  rw [h2_2] at h2
  linarith [hnonneg 8]

/-- **Main Theorem 3**: For any strictly positive real weights `wb, wf > 0` with `max wb wf < 1`
(i.e. `wb < 1` and `wf < 1`), non-vanishing of `weightedArrival wb wf k 1` for all `k : ℕ+` is
equivalent to the Collatz conjecture (`PaperLib.Nat.CollatzConjecture`). -/
theorem weightedArrival_one_ne_zero_iff_collatzConjecture {wb wf : ℝ} (hwb : 0 < wb)
    (hwf : 0 < wf) (hw : max wb wf < 1) :
    (∀ k : ℕ+, weightedArrival (wb : ℂ) (wf : ℂ) k 1 ≠ 0) ↔
      PaperLib.Nat.CollatzConjecture := by
  rw [PaperLib.Nat.collatzConjecture_iff_pnat]
  refine forall_congr' fun k ↦ ?_
  exact weightedArrival_ne_zero_iff hwb hwf hw k 1

end Papers.arxiv_2305_10117
