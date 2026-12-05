module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananthan Nambiar, Chao Pan, Vishal Rana,
   Mahdi Cheraghchi, João Ribeiro, Sergei Maslov, Olgica Milenkovic, "Semi-Quantitative Group
   Testing for Efficient and Accurate qPCR Screening of Pathogens with a Wide Range of Loads",
   arXiv:2307.16352 (v1), https://arxiv.org/abs/2307.16352v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16352.Defs
public import PaperLib.Combinatorics.BooleanFunction.SpreadThreshold

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Converse Lower Bound for Nonadaptive Saturated SQGT

Formalization of the converse lower bound for nonadaptive saturated semi-quantitative group
testing (SQGT) in `arXiv:2307.16352v1`: any nonadaptive `m`-ary saturated scheme (`1 ≤ m`)
achieving error probability below `ε(m, p) > 0` under i.i.d. `Bernoulli(p)` infections (`0 < p < 1`)
must use at least `n / m` tests, together with boundary and proof-step counterexamples.

## Main declarations

- `IsDisguised`, `isDisguised_def`, `isDisguised_iff`: an individual `i` is disguised under an
  infected set `A` if every test pool containing `i` already contains at least `m` other infected
  individuals.
- `disguised_error_lower_bound`: any scheme makes an error with probability at least
  `min p (1 - p)` times the probability that a fixed individual `i` is disguised.
- `peelSmallPools`: iterative pool-peeling reduction for `m * T < n` yielding a nonempty
  surviving individual set `U` and surviving test set `R` with `|R| ≤ |U|` and every test in `R`
  having at least `m + 1` participants in `U`.
- `binomTail`, `binomTail_def`, `binomTail_pos`, `binomTail_le_one`,
  `pBiasedMeasure_disguisedInTest`, `exists_uniform_log_binomTail_bound`,
  `tendsto_mul_logb_binomTail`, `not_tendsto_mul_logb_binomTail_one`: binomial tail
  probabilities for single-test disguise events, uniform lower bound on
  `w * log (binomTail (w - 1) m p)`, and convergence of `w * logb 2 (binomTail (w - 1) m p)` to
  `0` (refuting limit `1`).
- `nonadaptive_sqgt_lower_bound_contrapositive` and `nonadaptive_sqgt_lower_bound`: for every
  `m ≥ 1` and `p ∈ (0, 1)`, there exists `ε > 0` such that achieving `schemeErrorProb S p < ε`
  requires `n / m ≤ T`.
- `nonadaptive_sqgt_counterexample_at_one` and `single_pass_peel_counterexample`: boundary
  counterexample at `p = 1` (`T = 0 < 1 = n / m` with zero error) and counterexample showing
  single-pass pool removal fails to achieve the `m + 1` remaining-cardinality invariant.

## Source correspondence

- Supplementary Information (`Lower bounds for nonadaptive probabilistic SQGT`): converse test-count
  lower bound, iterative pool peeling, single-test disguise binomial tails, FKG/Harris correlation
  step, and averaging over surviving individuals.

## Formalization Notes

- In Supplementary Information (`Lower bounds for nonadaptive probabilistic SQGT`), Theorem 1
  assumes only `p > 0` (omitting `p < 1`), removes tests of size `≤ m` in a single pass rather
  than iteratively, and writes `\lim_{w\to\infty} w\log_2 \Pr[B(w-1,p)\geq m] = 1` instead of
  `0`; here `nonadaptive_sqgt_lower_bound` requires `p < 1`, `peelSmallPools` iterates pool
  removal, `tendsto_mul_logb_binomTail` proves the limit is `0`, and
  `exists_uniform_log_binomTail_bound` gives the uniform bound `L_star ≤ 0`.
-/

@[expose] public section

namespace Papers.arxiv_2307_16352

/-! ### Disguised Individuals and Single-Coordinate Error Bound -/

section Disguise

/-- An individual `i` is disguised under infected set `A` in scheme `S` if every test pool
containing `i` already contains at least `m` other infected individuals. -/
def IsDisguised {n m T : ℕ} (S : NonadaptiveSQGTScheme n m T) (i : Fin n)
    (A : Finset (Fin n)) : Prop :=
  ∀ t : Fin T, i ∈ S.pools t → m ≤ (((S.pools t).erase i) ∩ A).card

/-- Definitional unfolding of `IsDisguised`. -/
lemma isDisguised_def {n m T : ℕ} (S : NonadaptiveSQGTScheme n m T) (i : Fin n)
    (A : Finset (Fin n)) :
    IsDisguised S i A ↔
      ∀ t : Fin T, i ∈ S.pools t → m ≤ (((S.pools t).erase i) ∩ A).card :=
  Iff.rfl

/-- Simp characterization of `IsDisguised`. -/
@[simp] lemma isDisguised_iff {n m T : ℕ} (S : NonadaptiveSQGTScheme n m T) (i : Fin n)
    (A : Finset (Fin n)) :
    IsDisguised S i A ↔
      ∀ t : Fin T, i ∈ S.pools t → m ≤ (((S.pools t).erase i) ∩ A).card :=
  Iff.rfl

private lemma isDisguised_insert_self {n m T : ℕ} (S : NonadaptiveSQGTScheme n m T)
    (i : Fin n) (A : Finset (Fin n)) :
    IsDisguised S i (insert i A) ↔ IsDisguised S i A := by
  simp only [isDisguised_iff]
  refine forall₂_congr fun t _ ↦ ?_
  have hEq : ((S.pools t).erase i) ∩ insert i A = ((S.pools t).erase i) ∩ A := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_insert]
    tauto
  rw [hEq]

private lemma pBiasedWeight_insert_add_self {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℝ) (i : X) {A : Finset X} (hi : i ∉ A) :
    BooleanFunction.pBiasedWeight p (insert i A) + BooleanFunction.pBiasedWeight p A =
      p ^ A.card * (1 - p) ^ (Fintype.card X - (A.card + 1)) := by
  have hCardLt : A.card < Fintype.card X := by
    have hSub : insert i A ⊆ Finset.univ := Finset.subset_univ _
    have hLe := Finset.card_le_card hSub
    rw [Finset.card_insert_of_notMem hi, Finset.card_univ] at hLe
    exact Nat.lt_of_succ_le hLe
  have hSubEq : Fintype.card X - A.card = (Fintype.card X - (A.card + 1)) + 1 := by omega
  rw [BooleanFunction.pBiasedWeight_def, BooleanFunction.pBiasedWeight_def,
    Finset.card_insert_of_notMem hi, hSubEq, pow_succ, pow_succ]
  ring

private lemma sum_finset_toggle_coord {X : Type*} [Fintype X] [DecidableEq X]
    (i : X) (f : Finset X → ℝ) :
    (∑ A : Finset X, f A) =
      ∑ A ∈ Finset.univ.filter (fun A : Finset X ↦ i ∉ A), (f A + f (insert i A)) := by
  let ℱ₀ : Finset (Finset X) := Finset.univ.filter fun A : Finset X ↦ i ∉ A
  have hUnion : (Finset.univ : Finset (Finset X)) = ℱ₀ ∪ ℱ₀.image (insert i) := by
    ext A
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      true_and, true_iff, ℱ₀]
    by_cases hi : i ∈ A
    · exact Or.inr ⟨A.erase i, Finset.notMem_erase i A, Finset.insert_erase hi⟩
    · exact Or.inl hi
  have hDisj : Disjoint ℱ₀ (ℱ₀.image (insert i)) := by
    rw [Finset.disjoint_left]
    intro A hA0 hA1
    rw [Finset.mem_filter] at hA0
    rw [Finset.mem_image] at hA1
    obtain ⟨B, _, rfl⟩ := hA1
    exact hA0.2 (Finset.mem_insert_self i B)
  have hInj : Set.InjOn (insert i) (ℱ₀ : Set (Finset X)) := by
    intro A₁ hA₁ A₂ hA₂ hEq
    rw [Finset.mem_coe, Finset.mem_filter] at hA₁ hA₂
    have hEr := congrArg (fun S : Finset X ↦ S.erase i) hEq
    simpa [Finset.erase_insert hA₁.2, Finset.erase_insert hA₂.2] using hEr
  nth_rw 1 [hUnion]
  rw [Finset.sum_union hDisj, Finset.sum_image hInj, ← Finset.sum_add_distrib]

private lemma disguised_pair_error_bound {n m T : ℕ} (S : NonadaptiveSQGTScheme n m T)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) {A : Finset (Fin n)} (hi : i ∉ A)
    (hDisg : IsDisguised S i A) :
    min p (1 - p) *
        (BooleanFunction.pBiasedWeight p (insert i A) + BooleanFunction.pBiasedWeight p A) ≤
      (if (fun j ↦ decide (j ∈ A)) ≠ S.decode (schemeOutcome S A) then
        BooleanFunction.pBiasedWeight p A else 0) +
      (if (fun j ↦ decide (j ∈ insert i A)) ≠ S.decode (schemeOutcome S (insert i A)) then
        BooleanFunction.pBiasedWeight p (insert i A) else 0) := by
  have hOut : schemeOutcome S (insert i A) = schemeOutcome S A := by
    have hEq := schemeOutcome_insert_eq_erase S A i ((isDisguised_iff S i A).mp hDisg)
    rwa [Finset.erase_eq_of_notMem hi] at hEq
  have hW0 : 0 ≤ BooleanFunction.pBiasedWeight p A :=
    BooleanFunction.pBiasedWeight_nonneg hp A
  have hW1 : 0 ≤ BooleanFunction.pBiasedWeight p (insert i A) :=
    BooleanFunction.pBiasedWeight_nonneg hp (insert i A)
  have hPowNonneg :
      0 ≤ p ^ A.card * (1 - p) ^ (Fintype.card (Fin n) - (A.card + 1)) :=
    mul_nonneg (pow_nonneg hp.1 A.card) (pow_nonneg (sub_nonneg.mpr hp.2) _)
  rw [pBiasedWeight_insert_add_self p i hi]
  cases hDec : S.decode (schemeOutcome S A) i
  · have hNe : (fun j ↦ decide (j ∈ insert i A)) ≠ S.decode (schemeOutcome S (insert i A)) := by
      intro hEq
      have hAt := congrFun hEq i
      rw [hOut, hDec] at hAt
      simp at hAt
    have hMin : min p (1 - p) ≤ p := min_le_left p (1 - p)
    have hLe : min p (1 - p) * (p ^ A.card * (1 - p) ^ (Fintype.card (Fin n) - (A.card + 1))) ≤
        BooleanFunction.pBiasedWeight p (insert i A) := by
      rw [BooleanFunction.pBiasedWeight_def, Finset.card_insert_of_notMem hi, pow_succ]
      calc min p (1 - p) * (p ^ A.card * (1 - p) ^ (Fintype.card (Fin n) - (A.card + 1)))
          ≤ p * (p ^ A.card * (1 - p) ^ (Fintype.card (Fin n) - (A.card + 1))) :=
            mul_le_mul_of_nonneg_right hMin hPowNonneg
        _ = p ^ A.card * p * (1 - p) ^ (Fintype.card (Fin n) - (A.card + 1)) := by ring
    have hTerm2 : min p (1 - p) *
        (p ^ A.card * (1 - p) ^ (Fintype.card (Fin n) - (A.card + 1))) ≤
        if (fun j ↦ decide (j ∈ insert i A)) ≠ S.decode (schemeOutcome S (insert i A)) then
          BooleanFunction.pBiasedWeight p (insert i A) else 0 := by
      split_ifs
      exact hLe
    linarith [show 0 ≤ if (fun j ↦ decide (j ∈ A)) ≠ S.decode (schemeOutcome S A) then
      BooleanFunction.pBiasedWeight p A else 0 by split_ifs <;> [exact hW0; exact le_rfl]]
  · have hNe : (fun j ↦ decide (j ∈ A)) ≠ S.decode (schemeOutcome S A) := by
      intro hEq
      have hAt := congrFun hEq i
      rw [hDec] at hAt
      simp [hi] at hAt
    have hMin : min p (1 - p) ≤ 1 - p := min_le_right p (1 - p)
    have hCardLt : A.card < Fintype.card (Fin n) := by
      have hLe := Finset.card_le_card (Finset.subset_univ (insert i A))
      rw [Finset.card_insert_of_notMem hi, Finset.card_univ] at hLe
      exact Nat.lt_of_succ_le hLe
    have hSubEq : Fintype.card (Fin n) - A.card =
        (Fintype.card (Fin n) - (A.card + 1)) + 1 := by omega
    have hLe : min p (1 - p) * (p ^ A.card * (1 - p) ^ (Fintype.card (Fin n) - (A.card + 1))) ≤
        BooleanFunction.pBiasedWeight p A := by
      rw [BooleanFunction.pBiasedWeight_def, hSubEq, pow_succ]
      calc min p (1 - p) * (p ^ A.card * (1 - p) ^ (Fintype.card (Fin n) - (A.card + 1)))
          ≤ (1 - p) * (p ^ A.card * (1 - p) ^ (Fintype.card (Fin n) - (A.card + 1))) :=
            mul_le_mul_of_nonneg_right hMin hPowNonneg
        _ = p ^ A.card * ((1 - p) ^ (Fintype.card (Fin n) - (A.card + 1)) * (1 - p)) := by ring
    have hTerm1 : min p (1 - p) *
        (p ^ A.card * (1 - p) ^ (Fintype.card (Fin n) - (A.card + 1))) ≤
        if (fun j ↦ decide (j ∈ A)) ≠ S.decode (schemeOutcome S A) then
          BooleanFunction.pBiasedWeight p A else 0 := by
      split_ifs
      exact hLe
    linarith [show 0 ≤ if (fun j ↦ decide (j ∈ insert i A)) ≠
        S.decode (schemeOutcome S (insert i A)) then
        BooleanFunction.pBiasedWeight p (insert i A) else 0 by
      split_ifs <;> [exact hW1; exact le_rfl]]

/-- For any nonadaptive saturated SQGT scheme `S`, infection probability `p ∈ [0, 1]`, and
individual `i`, the scheme error probability is at least `min p (1 - p)` times the probability
that `i` is disguised. -/
theorem disguised_error_lower_bound {n m T : ℕ} (S : NonadaptiveSQGTScheme n m T)
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    min p (1 - p) *
        BooleanFunction.pBiasedMeasure p {A : Finset (Fin n) | IsDisguised S i A} ≤
      schemeErrorProb S p := by
  classical
  rw [BooleanFunction.pBiasedMeasure_def, schemeErrorProb_def, BooleanFunction.pBiasedMeasure_def]
  rw [sum_finset_toggle_coord i, sum_finset_toggle_coord i, Finset.mul_sum]
  refine Finset.sum_le_sum fun A hA ↦ ?_
  rw [Finset.mem_filter] at hA
  simp only [Set.mem_ofPred_eq]
  by_cases hDisg : IsDisguised S i A
  · have hIns : IsDisguised S i (insert i A) := (isDisguised_insert_self S i A).mpr hDisg
    simp only [hDisg, hIns, ↓reduceIte, add_comm (BooleanFunction.pBiasedWeight p A)]
    exact disguised_pair_error_bound S hp i hA.2 hDisg
  · have hIns : ¬ IsDisguised S i (insert i A) := fun h ↦
      hDisg ((isDisguised_insert_self S i A).mp h)
    simp only [hDisg, hIns, ↓reduceIte, add_zero, mul_zero]
    have h0 : 0 ≤ if (fun j ↦ decide (j ∈ A)) ≠ S.decode (schemeOutcome S A) then
        BooleanFunction.pBiasedWeight p A else 0 := by
      split_ifs <;> [exact BooleanFunction.pBiasedWeight_nonneg hp A; exact le_rfl]
    have h1 : 0 ≤ if (fun j ↦ decide (j ∈ insert i A)) ≠
        S.decode (schemeOutcome S (insert i A)) then
        BooleanFunction.pBiasedWeight p (insert i A) else 0 := by
      split_ifs <;> [exact BooleanFunction.pBiasedWeight_nonneg hp (insert i A); exact le_rfl]
    exact add_nonneg h0 h1

end Disguise

/-! ### Iterative Pool Peeling -/

section PoolPeeling

private lemma peelSmallPools_aux {n m T : ℕ} (S : NonadaptiveSQGTScheme n m T)
    (hm : 1 ≤ m) (hTn : m * T < n) :
    ∀ (k : ℕ) (U : Finset (Fin n)) (R : Finset (Fin T)),
      R.card = k →
      n + m * R.card ≤ U.card + m * T →
      (∀ i ∈ U, ∀ t : Fin T, i ∈ S.pools t → t ∈ R) →
      ∃ U' : Finset (Fin n), ∃ R' : Finset (Fin T),
        U'.Nonempty ∧ R'.card ≤ U'.card ∧
        (∀ t ∈ R', m + 1 ≤ (S.pools t ∩ U').card) ∧
        (∀ i ∈ U', ∀ t : Fin T, i ∈ S.pools t → t ∈ R') := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro U R hCard hInv1 hInv2
    by_cases hSmall : ∃ t ∈ R, (S.pools t ∩ U).card ≤ m
    · obtain ⟨t, htR, htLe⟩ := hSmall
      let U' : Finset (Fin n) := U \ S.pools t
      let R' : Finset (Fin T) := R.erase t
      have hRCard : R'.card + 1 = R.card := Finset.card_erase_add_one htR
      have hLt : R'.card < k := by omega
      have hUCard : U'.card + (S.pools t ∩ U).card = U.card := by
        rw [Finset.inter_comm]
        exact Finset.card_sdiff_add_card_inter U (S.pools t)
      have hMul : m * R.card = m * R'.card + m := by
        rw [← hRCard, Nat.mul_add, Nat.mul_one]
      have hInv1' : n + m * R'.card ≤ U'.card + m * T := by omega
      have hInv2' : ∀ i ∈ U', ∀ t' : Fin T, i ∈ S.pools t' → t' ∈ R' := by
        intro i hiU' t' hit'
        rw [Finset.mem_sdiff] at hiU'
        exact Finset.mem_erase.mpr ⟨fun hEq ↦ hiU'.2 (hEq ▸ hit'), hInv2 i hiU'.1 t' hit'⟩
      exact ih R'.card hLt U' R' rfl hInv1' hInv2'
    · have hLarge : ∀ t ∈ R, m + 1 ≤ (S.pools t ∩ U).card := by
        intro t ht
        by_contra hLe
        exact hSmall ⟨t, ht, by omega⟩
      have hUCard : 1 + m * R.card ≤ U.card := by omega
      have hUNe : U.Nonempty := Finset.card_pos.mp (by omega)
      have hRU : R.card ≤ U.card := by
        have hMulLe : R.card ≤ m * R.card := by
          simpa using Nat.mul_le_mul_right R.card hm
        omega
      exact ⟨U, R, hUNe, hRU, hLarge, hInv2⟩

/-- Iterative pool peeling: when `1 ≤ m` and `m * T < n`, repeatedly removing tests with at most
`m` remaining participants together with all their participants terminates with a nonempty set `U`
of individuals and a set `R` of tests satisfying `R.card ≤ U.card`, every test in `R` having at
least `m + 1` participants in `U`, and every test containing an individual of `U` lying in `R`. -/
theorem peelSmallPools {n m T : ℕ} (S : NonadaptiveSQGTScheme n m T)
    (hm : 1 ≤ m) (hTn : m * T < n) :
    ∃ U : Finset (Fin n), ∃ R : Finset (Fin T),
      U.Nonempty ∧ R.card ≤ U.card ∧
      (∀ t ∈ R, m + 1 ≤ (S.pools t ∩ U).card) ∧
      (∀ i ∈ U, ∀ t : Fin T, i ∈ S.pools t → t ∈ R) :=
  peelSmallPools_aux S hm hTn T Finset.univ Finset.univ (Finset.card_fin T)
    (by simp) (fun _ _ t _ ↦ Finset.mem_univ t)

end PoolPeeling

/-! ### Binomial Tail Probabilities and Uniform Log-Tail Bound -/

section BinomialTail

/-- Upper binomial tail probability $\Pr[\mathrm{Bin}(N, p) \ge m] =
\sum_{k=m}^{N} \binom{N}{k} p^k (1 - p)^{N - k}$. -/
def binomTail (N m : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc m N, (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)

/-- Definitional unfolding of `binomTail`. -/
lemma binomTail_def (N m : ℕ) (p : ℝ) :
    binomTail N m p =
      ∑ k ∈ Finset.Icc m N, (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) := rfl

/-- For `0 < p < 1` and `m ≤ N`, `binomTail N m p` is strictly positive. -/
lemma binomTail_pos {N m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hmN : m ≤ N) :
    0 < binomTail N m p := by
  rw [binomTail_def]
  have hTermPos : 0 < (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) := by
    have hCh : (0 : ℝ) < (N.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmN
    exact mul_pos (mul_pos hCh (pow_pos hp0 m)) (pow_pos (sub_pos.mpr hp1) (N - m))
  refine hTermPos.trans_le (Finset.single_le_sum
    (f := fun k ↦ (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k))
    (fun k _ ↦ ?_) (Finset.mem_Icc.mpr ⟨le_rfl, hmN⟩))
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le k))
    (pow_nonneg (sub_pos.mpr hp1).le (N - k))

private lemma binomTail_zero (N : ℕ) (p : ℝ) : binomTail N 0 p = 1 := by
  rw [binomTail_def, show Finset.Icc 0 N = Finset.range (N + 1) by ext k; simp]
  have hBin : (∑ k ∈ Finset.range (N + 1),
      p ^ k * (1 - p) ^ (N - k) * (N.choose k : ℝ)) = 1 := by
    simpa using (add_pow p (1 - p) N).symm
  trans (∑ k ∈ Finset.range (N + 1), p ^ k * (1 - p) ^ (N - k) * (N.choose k : ℝ))
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  · exact hBin

/-- For `0 ≤ p ≤ 1`, `binomTail N m p` is at most `1`. -/
lemma binomTail_le_one {N m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomTail N m p ≤ 1 := by
  rw [← binomTail_zero N p, binomTail_def, binomTail_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_left (Nat.zero_le m)) fun k _ _ ↦ ?_
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 k))
    (pow_nonneg (sub_nonneg.mpr hp1) (N - k))

/-- Under `Bernoulli(p)`, the probability that a test pool `K` contains at least `m` infected
individuals equals `binomTail K.card m p`. -/
lemma pBiasedMeasure_disguisedInTest {X : Type*} [Fintype X] [DecidableEq X]
    (K : Finset X) (m : ℕ) (p : ℝ) :
    BooleanFunction.pBiasedMeasure p {A : Finset X | m ≤ (K ∩ A).card} =
      binomTail K.card m p := by
  classical
  rw [BooleanFunction.pBiasedMeasure_def]
  let Kc : Finset X := Finset.univ \ K
  let φ : Finset X × Finset X → Finset X := fun q ↦ q.1 ∪ q.2
  have hDisj : ∀ B ∈ K.powerset, ∀ C ∈ Kc.powerset, Disjoint B C := by
    intro B hB C hC
    rw [Finset.disjoint_left]
    intro x hxB hxC
    exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hC hxC)).2 (Finset.mem_powerset.mp hB hxB)
  have hInter : ∀ B ∈ K.powerset, ∀ C ∈ Kc.powerset, (B ∪ C) ∩ K = B := by
    intro B hB C hC
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hxB | hxC, hxK⟩
      · exact hxB
      · exact absurd hxK (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hC hxC)).2
    · intro hxB
      exact ⟨Or.inl hxB, Finset.mem_powerset.mp hB hxB⟩
  have hSdiff : ∀ B ∈ K.powerset, ∀ C ∈ Kc.powerset, (B ∪ C) \ K = C := by
    intro B hB C hC
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hxB | hxC, hxK⟩
      · exact absurd (Finset.mem_powerset.mp hB hxB) hxK
      · exact hxC
    · intro hxC
      have hxKc := Finset.mem_sdiff.mp (Finset.mem_powerset.mp hC hxC)
      exact ⟨Or.inr hxC, hxKc.2⟩
  have hCardX : Fintype.card X = K.card + Kc.card := by
    have hS : Kc.card + (Finset.univ ∩ K).card = (Finset.univ : Finset X).card :=
      Finset.card_sdiff_add_card_inter Finset.univ K
    rw [Finset.univ_inter, Finset.card_univ] at hS
    omega
  have hSplit :
      (∑ A : Finset X,
        if A ∈ {A : Finset X | m ≤ (K ∩ A).card} then
          BooleanFunction.pBiasedWeight p A else 0) =
      ∑ q ∈ K.powerset ×ˢ Kc.powerset,
        (if m ≤ q.1.card then p ^ q.1.card * (1 - p) ^ (K.card - q.1.card) else 0) *
          (p ^ q.2.card * (1 - p) ^ (Kc.card - q.2.card)) := by
    refine (Finset.sum_nbij φ (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_).symm
    · rintro ⟨B₁, C₁⟩ hq₁ ⟨B₂, C₂⟩ hq₂ hEq
      rw [Finset.mem_coe, Finset.mem_product] at hq₁ hq₂
      have hB : B₁ = B₂ := by
        simpa [φ, hInter B₁ hq₁.1 C₁ hq₁.2, hInter B₂ hq₂.1 C₂ hq₂.2] using
          congrArg (· ∩ K) hEq
      have hC : C₁ = C₂ := by
        simpa [φ, hSdiff B₁ hq₁.1 C₁ hq₁.2, hSdiff B₂ hq₂.1 C₂ hq₂.2] using
          congrArg (· \ K) hEq
      exact Prod.ext hB hC
    · intro A _
      refine ⟨(A ∩ K, A \ K), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, ?_⟩), ?_⟩
      · exact Finset.mem_powerset.mpr Finset.inter_subset_right
      · exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.subset_univ A) subset_rfl)
      · ext x
        by_cases hx : x ∈ K <;> simp [φ]
    · rintro ⟨B, C⟩ hq
      rw [Finset.mem_product] at hq
      have hInterComm : K ∩ (B ∪ C) = B := by rw [Finset.inter_comm, hInter B hq.1 C hq.2]
      have hUnionCard : (B ∪ C).card = B.card + C.card :=
        Finset.card_union_of_disjoint (hDisj B hq.1 C hq.2)
      have hBLe : B.card ≤ K.card := Finset.card_le_card (Finset.mem_powerset.mp hq.1)
      have hCLe : C.card ≤ Kc.card := Finset.card_le_card (Finset.mem_powerset.mp hq.2)
      have hRem : Fintype.card X - (B.card + C.card) =
          (K.card - B.card) + (Kc.card - C.card) := by omega
      simp only [Set.mem_ofPred_eq, φ, hInterComm]
      by_cases hmB : m ≤ B.card
      · simp only [hmB, ↓reduceIte, BooleanFunction.pBiasedWeight_def, hUnionCard, hRem,
          pow_add]
        ring
      · simp only [hmB, ↓reduceIte, zero_mul]
  rw [hSplit, Finset.sum_product]
  dsimp only
  have hFactorProd :
      (∑ x ∈ K.powerset, ∑ y ∈ Kc.powerset,
        (if m ≤ x.card then p ^ x.card * (1 - p) ^ (K.card - x.card) else 0) *
          (p ^ y.card * (1 - p) ^ (Kc.card - y.card))) =
      (∑ x ∈ K.powerset, if m ≤ x.card then p ^ x.card * (1 - p) ^ (K.card - x.card) else 0) *
        (∑ y ∈ Kc.powerset, p ^ y.card * (1 - p) ^ (Kc.card - y.card)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hFactorProd]
  have hFactor2 : (∑ C ∈ Kc.powerset, p ^ C.card * (1 - p) ^ (Kc.card - C.card)) = 1 := by
    rw [Finset.sum_powerset_apply_card (fun k ↦ p ^ k * (1 - p) ^ (Kc.card - k))]
    have hBin : (∑ k ∈ Finset.range (Kc.card + 1),
        p ^ k * (1 - p) ^ (Kc.card - k) * (Kc.card.choose k : ℝ)) = 1 := by
      simpa using (add_pow p (1 - p) Kc.card).symm
    trans (∑ k ∈ Finset.range (Kc.card + 1),
        p ^ k * (1 - p) ^ (Kc.card - k) * (Kc.card.choose k : ℝ))
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [nsmul_eq_mul]
      ring
    · exact hBin
  have hFactor1 :
      (∑ B ∈ K.powerset, if m ≤ B.card then p ^ B.card * (1 - p) ^ (K.card - B.card) else 0) =
        binomTail K.card m p := by
    rw [Finset.sum_powerset_apply_card
      (fun k ↦ if m ≤ k then p ^ k * (1 - p) ^ (K.card - k) else 0), binomTail_def]
    have hIte :
        (∑ k ∈ Finset.range (K.card + 1),
          K.card.choose k • (if m ≤ k then p ^ k * (1 - p) ^ (K.card - k) else 0)) =
        ∑ k ∈ Finset.range (K.card + 1),
          if m ≤ k then (K.card.choose k : ℝ) * p ^ k * (1 - p) ^ (K.card - k) else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp [nsmul_eq_mul, mul_assoc]
    rw [hIte, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_Icc]
    exact and_comm
  rw [hFactor1, hFactor2, mul_one]

private lemma binomTail_mono {N₁ N₂ m : ℕ} (hN : N₁ ≤ N₂) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    binomTail N₁ m p ≤ binomTail N₂ m p := by
  let K₁ : Finset (Fin N₂) := (Finset.univ : Finset (Fin N₁)).image (Fin.castLE hN)
  let K₂ : Finset (Fin N₂) := Finset.univ
  have hCard1 : K₁.card = N₁ := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hN), Finset.card_fin]
  have hCard2 : K₂.card = N₂ := Finset.card_fin N₂
  have hEq1 : binomTail N₁ m p = binomTail K₁.card m p := by rw [hCard1]
  have hEq2 : binomTail N₂ m p = binomTail K₂.card m p := by rw [hCard2]
  rw [hEq1, hEq2, ← pBiasedMeasure_disguisedInTest K₁ m p,
    ← pBiasedMeasure_disguisedInTest K₂ m p]
  refine BooleanFunction.pBiasedMeasure_mono hp fun A hA ↦ ?_
  simp only [Set.mem_ofPred_eq] at hA ⊢
  exact hA.trans
    (Finset.card_le_card (Finset.inter_subset_inter (Finset.subset_univ K₁) subset_rfl))

private lemma one_sub_binomTail_le (N m : ℕ) (hmN : m ≤ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - binomTail N m p ≤ (m : ℝ) * (N : ℝ) ^ m * (1 - p) ^ (N - m) := by
  have hPart : Finset.Icc 0 N = Finset.range m ∪ Finset.Icc m N := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_range]
    omega
  have hDisj : Disjoint (Finset.range m) (Finset.Icc m N) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_range] at hk1
    rw [Finset.mem_Icc] at hk2
    omega
  have hSum : binomTail N 0 p =
      (∑ k ∈ Finset.range m, (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) +
        binomTail N m p := by
    rw [binomTail_def, hPart, Finset.sum_union hDisj, ← binomTail_def]
  have hDiff : 1 - binomTail N m p =
      ∑ k ∈ Finset.range m, (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) := by
    linarith [binomTail_zero N p]
  rw [hDiff]
  calc (∑ k ∈ Finset.range m, (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k))
      ≤ ∑ _k ∈ Finset.range m, (N : ℝ) ^ m * (1 - p) ^ (N - m) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hNPos : 1 ≤ N := by omega
        have hChooseLe : (N.choose k : ℝ) ≤ (N : ℝ) ^ m := by
          have hNat : N.choose k ≤ N ^ k := by
            calc N.choose k = 1 * N.choose k := (one_mul _).symm
              _ ≤ k.factorial * N.choose k :=
                Nat.mul_le_mul_right _ (Nat.factorial_pos k)
              _ = N.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose N k).symm
              _ ≤ N ^ k := Nat.descFactorial_le_pow N k
          have hPowLe : (N : ℝ) ^ k ≤ (N : ℝ) ^ m :=
            pow_le_pow_right₀ (by exact_mod_cast hNPos) hk.le
          exact (by exact_mod_cast hNat : (N.choose k : ℝ) ≤ (N : ℝ) ^ k).trans hPowLe
        have hPkLe : p ^ k ≤ 1 := pow_le_one₀ hp0 hp1
        have hQkLe : (1 - p) ^ (N - k) ≤ (1 - p) ^ (N - m) :=
          pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (sub_le_self 1 hp0) (by omega)
        calc (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)
            ≤ (N : ℝ) ^ m * 1 * (1 - p) ^ (N - m) := by
              refine mul_le_mul (mul_le_mul hChooseLe hPkLe (pow_nonneg hp0 k) (by positivity))
                hQkLe (pow_nonneg (sub_nonneg.mpr hp1) _) (by positivity)
          _ = (N : ℝ) ^ m * (1 - p) ^ (N - m) := by ring
    _ = (m : ℝ) * (N : ℝ) ^ m * (1 - p) ^ (N - m) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

private lemma pow_mul_pow_le_of_lt_one (r : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 * r ≤ n → (n : ℝ) ^ r * q ^ n ≤ C := by
  let δ : ℝ := q⁻¹ - 1
  have hInvGt : 1 < q⁻¹ := (one_lt_inv₀ hq0).mpr hq1
  have hδPos : 0 < δ := sub_pos.mpr hInvGt
  let C : ℝ := (2 ^ r * (r.factorial : ℝ)) / δ ^ r
  refine ⟨C, div_pos (by positivity) (pow_pos hδPos r), fun n hn ↦ ?_⟩
  have hNat : n ^ r ≤ 2 ^ r * r.factorial * n.choose r := by
    have hDesc : n ^ r ≤ 2 ^ r * n.descFactorial r := by
      rw [Nat.descFactorial_eq_prod_range]
      conv_lhs => rw [← Finset.card_range r, ← Finset.prod_const]
      conv_rhs => lhs; rw [← Finset.card_range r, ← Finset.prod_const]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod fun i hi ↦ by rw [Finset.mem_range] at hi; omega
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hDesc
    simpa [mul_assoc] using hDesc
  have hCast : (n : ℝ) ^ r ≤ (2 ^ r * (r.factorial : ℝ)) * (n.choose r : ℝ) := by
    exact_mod_cast hNat
  have hBin : (n.choose r : ℝ) * δ ^ r ≤ (1 + δ) ^ n := by
    have hAdd := add_pow δ 1 n
    rw [add_comm δ 1] at hAdd
    have hrMem : r ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hTerm : δ ^ r * (1 : ℝ) ^ (n - r) * (n.choose r : ℝ) ≤ (1 + δ) ^ n := by
      rw [hAdd]
      exact Finset.single_le_sum (f := fun j ↦ δ ^ j * (1 : ℝ) ^ (n - j) * (n.choose j : ℝ))
        (fun j _ ↦ by positivity) hrMem
    simpa [mul_comm, mul_assoc] using hTerm
  have hNr : (n : ℝ) ^ r ≤ C * (1 + δ) ^ n := by
    dsimp [C]
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδPos r)]
    calc (n : ℝ) ^ r * δ ^ r
        ≤ (2 ^ r * (r.factorial : ℝ)) * ((n.choose r : ℝ) * δ ^ r) := by
          linarith [mul_le_mul_of_nonneg_right hCast (pow_nonneg hδPos.le r)]
      _ ≤ (2 ^ r * (r.factorial : ℝ)) * (1 + δ) ^ n :=
          mul_le_mul_of_nonneg_left hBin (by positivity)
  have hOnePlus : (1 + δ) * q = 1 := by
    dsimp [δ]
    rw [add_sub_cancel, inv_mul_cancel₀ hq0.ne']
  calc (n : ℝ) ^ r * q ^ n
      ≤ (C * (1 + δ) ^ n) * q ^ n :=
        mul_le_mul_of_nonneg_right hNr (pow_nonneg hq0.le n)
    _ = C * ((1 + δ) * q) ^ n := by rw [mul_assoc, ← mul_pow]
    _ = C := by rw [hOnePlus, one_pow, mul_one]

/-- Uniform lower bound on `w * Real.log (binomTail (w - 1) m p)` over all `w ≥ m + 1` for any
`m ≥ 1` and `p ∈ (0, 1)`. -/
theorem exists_uniform_log_binomTail_bound
    (m : ℕ) (hm : 1 ≤ m) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ L_star ≤ (0 : ℝ), ∀ w ≥ m + 1, L_star ≤ (w : ℝ) * Real.log (binomTail (w - 1) m p) := by
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hq1 : 1 - p < 1 := sub_lt_self 1 hp0
  obtain ⟨C, hCPos, hPolyExp⟩ := pow_mul_pow_le_of_lt_one (m + 2) hq0 hq1
  have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (8 * (m : ℝ) * (2 : ℝ) ^ m * C)
  have hK₀Pos : (0 : ℝ) < (K₀ : ℝ) := lt_trans (by positivity) hK₀
  let W₀ : ℕ := 2 * (m + 2) + K₀ + m + 2
  have hAsymp : ∀ w : ℕ, W₀ ≤ w → -1 ≤ (w : ℝ) * Real.log (binomTail (w - 1) m p) := by
    intro w hw
    let N : ℕ := w - 1
    let n : ℕ := N - m
    have h2r : 2 * (m + 2) ≤ n := by omega
    have hnPosNat : 1 ≤ n := by omega
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnPosNat
    have hmN : m ≤ N := by omega
    have hwEq : w = N + 1 := by omega
    have hNEq : N = n + m := by omega
    have hNLe : (N : ℝ) ≤ 2 * (n : ℝ) := by
      have hNat : N ≤ 2 * n := by omega
      exact_mod_cast hNat
    have hwLe : (w : ℝ) ≤ 4 * (n : ℝ) := by
      have hNat : w ≤ 4 * n := by omega
      exact_mod_cast hNat
    have hK₀Le : (K₀ : ℝ) ≤ (n : ℝ) := by
      have hNat : K₀ ≤ n := by omega
      exact_mod_cast hNat
    have hPolyN : (n : ℝ) ^ (m + 1) * (1 - p) ^ n ≤ C / (n : ℝ) := by
      rw [le_div_iff₀ hnPos]
      calc (n : ℝ) ^ (m + 1) * (1 - p) ^ n * (n : ℝ)
          = (n : ℝ) ^ (m + 2) * (1 - p) ^ n := by rw [pow_succ]; ring
        _ ≤ C := hPolyExp n h2r
    have hTailDiff : 1 - binomTail (w - 1) m p ≤
        (m : ℝ) * (N : ℝ) ^ m * (1 - p) ^ n := by
      simpa [N, n] using one_sub_binomTail_le N m hmN hp0.le hp1.le
    have hProdHalf : (w : ℝ) * (1 - binomTail (w - 1) m p) ≤ 1 / 2 := by
      calc (w : ℝ) * (1 - binomTail (w - 1) m p)
          ≤ (w : ℝ) * ((m : ℝ) * (N : ℝ) ^ m * (1 - p) ^ n) :=
            mul_le_mul_of_nonneg_left hTailDiff (Nat.cast_nonneg w)
        _ ≤ (4 * (n : ℝ)) * ((m : ℝ) * (2 * (n : ℝ)) ^ m * (1 - p) ^ n) := by
            refine mul_le_mul hwLe (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg N) hNLe m)
                hmPos.le) (pow_nonneg hq0.le n)) (by positivity) (by positivity)
        _ = 4 * (m : ℝ) * (2 : ℝ) ^ m * ((n : ℝ) ^ (m + 1) * (1 - p) ^ n) := by
            rw [mul_pow, pow_succ]
            ring
        _ ≤ 4 * (m : ℝ) * (2 : ℝ) ^ m * (C / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hPolyN (by positivity)
        _ = (8 * (m : ℝ) * (2 : ℝ) ^ m * C) / (2 * (n : ℝ)) := by ring
        _ ≤ (K₀ : ℝ) / (2 * (K₀ : ℝ)) :=
            div_le_div₀ hK₀Pos.le hK₀.le (by positivity) (by linarith)
        _ = 1 / 2 := by field_simp
    have hwGeOne : (1 : ℝ) ≤ (w : ℝ) := by
      have hNat : 1 ≤ w := by omega
      exact_mod_cast hNat
    have hDiffNonneg : 0 ≤ 1 - binomTail (w - 1) m p :=
      sub_nonneg.mpr (binomTail_le_one hp0.le hp1.le)
    have hDiffHalf : 1 - binomTail (w - 1) m p ≤ 1 / 2 :=
      (le_mul_of_one_le_left hDiffNonneg hwGeOne).trans hProdHalf
    set x : ℝ := binomTail (w - 1) m p
    have hxHalf : (1 / 2 : ℝ) ≤ x := by linarith
    have hxPos : 0 < x := lt_of_lt_of_le (by norm_num) hxHalf
    have hLogInv : -Real.log x ≤ (1 - x) / x := by
      rw [← Real.log_inv]
      have hSub := Real.log_le_sub_one_of_pos (inv_pos.mpr hxPos)
      have hEq : x⁻¹ - 1 = (1 - x) / x := by field_simp
      linarith
    have hDivLe : (1 - x) / x ≤ 2 * (1 - x) := by
      have h1 : (1 - x) / x ≤ (1 - x) / (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left hDiffNonneg (by norm_num) hxHalf
      linarith
    have hLogGe : -2 * (1 - x) ≤ Real.log x := by linarith
    calc (-1 : ℝ) = -2 * (1 / 2 : ℝ) := by norm_num
      _ ≤ -2 * ((w : ℝ) * (1 - x)) := by linarith
      _ = (w : ℝ) * (-2 * (1 - x)) := by ring
      _ ≤ (w : ℝ) * Real.log x := mul_le_mul_of_nonneg_left hLogGe (Nat.cast_nonneg w)
  let S_fin : Finset ℝ :=
    insert (0 : ℝ) (insert (-1 : ℝ)
      ((Finset.Icc (m + 1) W₀).image fun u : ℕ ↦ (u : ℝ) * Real.log (binomTail (u - 1) m p)))
  refine ⟨S_fin.min' (Finset.insert_nonempty _ _),
    Finset.min'_le _ _ (Finset.mem_insert_self _ _), fun w hw ↦ ?_⟩
  by_cases hwLe : w ≤ W₀
  · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hw, hwLe⟩))))
  · have hMinNegOne : S_fin.min' (Finset.insert_nonempty _ _) ≤ -1 :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    exact hMinNegOne.trans (hAsymp w (by omega))

/-- For any `m ≥ 1` and `p ∈ (0, 1)`, `(w : ℝ) * Real.logb 2 (binomTail (w - 1) m p) → 0` as
`w → ∞`. -/
theorem tendsto_mul_logb_binomTail
    (m : ℕ) (hm : 1 ≤ m) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    Filter.Tendsto (fun w : ℕ ↦ (w : ℝ) * Real.logb 2 (binomTail (w - 1) m p))
      Filter.atTop (nhds 0) := by
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hq1 : 1 - p < 1 := sub_lt_self 1 hp0
  obtain ⟨C, hCPos, hPolyExp⟩ := pow_mul_pow_le_of_lt_one (m + 2) hq0 hq1
  have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt
    (max (8 * (m : ℝ) * (2 : ℝ) ^ m * C)
      (8 * (m : ℝ) * (2 : ℝ) ^ m * C / (ε * Real.log 2)))
  have hBoundPos : (0 : ℝ) < 8 * (m : ℝ) * (2 : ℝ) ^ m * C := by positivity
  have hK₀Pos : (0 : ℝ) < (K₀ : ℝ) :=
    lt_of_lt_of_le (lt_of_lt_of_le hBoundPos (le_max_left _ _)) hK₀.le
  refine ⟨2 * (m + 2) + K₀ + m + 2, fun w hw ↦ ?_⟩
  let N : ℕ := w - 1
  let n : ℕ := N - m
  have h2r : 2 * (m + 2) ≤ n := by omega
  have hnPosNat : 1 ≤ n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnPosNat
  have hmN : m ≤ N := by omega
  have hNLe : (N : ℝ) ≤ 2 * (n : ℝ) := by
    have hNat : N ≤ 2 * n := by omega
    exact_mod_cast hNat
  have hwLe : (w : ℝ) ≤ 4 * (n : ℝ) := by
    have hNat : w ≤ 4 * n := by omega
    exact_mod_cast hNat
  have hK₀Le : (K₀ : ℝ) ≤ (n : ℝ) := by
    have hNat : K₀ ≤ n := by omega
    exact_mod_cast hNat
  have hPolyN : (n : ℝ) ^ (m + 1) * (1 - p) ^ n ≤ C / (n : ℝ) := by
    rw [le_div_iff₀ hnPos]
    calc (n : ℝ) ^ (m + 1) * (1 - p) ^ n * (n : ℝ)
        = (n : ℝ) ^ (m + 2) * (1 - p) ^ n := by rw [pow_succ]; ring
      _ ≤ C := hPolyExp n h2r
  have hTailDiff : 1 - binomTail (w - 1) m p ≤
      (m : ℝ) * (N : ℝ) ^ m * (1 - p) ^ n := by
    simpa [N, n] using one_sub_binomTail_le N m hmN hp0.le hp1.le
  have hProdBound : (w : ℝ) * (1 - binomTail (w - 1) m p) ≤
      (4 * (m : ℝ) * (2 : ℝ) ^ m * C) / (n : ℝ) := by
    calc (w : ℝ) * (1 - binomTail (w - 1) m p)
        ≤ (w : ℝ) * ((m : ℝ) * (N : ℝ) ^ m * (1 - p) ^ n) :=
          mul_le_mul_of_nonneg_left hTailDiff (Nat.cast_nonneg w)
      _ ≤ (4 * (n : ℝ)) * ((m : ℝ) * (2 * (n : ℝ)) ^ m * (1 - p) ^ n) := by
          refine mul_le_mul hwLe (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg N) hNLe m)
              hmPos.le) (pow_nonneg hq0.le n)) (by positivity) (by positivity)
      _ = 4 * (m : ℝ) * (2 : ℝ) ^ m * ((n : ℝ) ^ (m + 1) * (1 - p) ^ n) := by
          rw [mul_pow, pow_succ]
          ring
      _ ≤ 4 * (m : ℝ) * (2 : ℝ) ^ m * (C / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hPolyN (by positivity)
      _ = (4 * (m : ℝ) * (2 : ℝ) ^ m * C) / (n : ℝ) := by ring
  have hProdHalf : (w : ℝ) * (1 - binomTail (w - 1) m p) ≤ 1 / 2 := by
    calc (w : ℝ) * (1 - binomTail (w - 1) m p)
        ≤ (4 * (m : ℝ) * (2 : ℝ) ^ m * C) / (n : ℝ) := hProdBound
      _ = (8 * (m : ℝ) * (2 : ℝ) ^ m * C) / (2 * (n : ℝ)) := by ring
      _ ≤ (K₀ : ℝ) / (2 * (K₀ : ℝ)) :=
          div_le_div₀ hK₀Pos.le ((le_max_left _ _).trans hK₀.le) (by positivity) (by linarith)
      _ = 1 / 2 := by field_simp
  have hwGeOne : (1 : ℝ) ≤ (w : ℝ) := by
    have hNat : 1 ≤ w := by omega
    exact_mod_cast hNat
  have hDiffNonneg : 0 ≤ 1 - binomTail (w - 1) m p :=
    sub_nonneg.mpr (binomTail_le_one hp0.le hp1.le)
  have hDiffHalf : 1 - binomTail (w - 1) m p ≤ 1 / 2 :=
    (le_mul_of_one_le_left hDiffNonneg hwGeOne).trans hProdHalf
  set x : ℝ := binomTail (w - 1) m p
  have hxHalf : (1 / 2 : ℝ) ≤ x := by linarith
  have hxPos : 0 < x := lt_of_lt_of_le (by norm_num) hxHalf
  have hxLeOne : x ≤ 1 := binomTail_le_one hp0.le hp1.le
  have hLogNonpos : Real.log x ≤ 0 := Real.log_nonpos hxPos.le hxLeOne
  have hLogInv : -Real.log x ≤ (1 - x) / x := by
    rw [← Real.log_inv]
    have hSub := Real.log_le_sub_one_of_pos (inv_pos.mpr hxPos)
    have hEq : x⁻¹ - 1 = (1 - x) / x := by field_simp
    linarith
  have hDivLe : (1 - x) / x ≤ 2 * (1 - x) := by
    have h1 : (1 - x) / x ≤ (1 - x) / (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_left hDiffNonneg (by norm_num) hxHalf
    linarith
  have hLogGe : -2 * (1 - x) ≤ Real.log x := by linarith
  have hMulNonpos : (w : ℝ) * Real.log x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg w) hLogNonpos
  have hAbsLog : |(w : ℝ) * Real.log x| ≤ 2 * ((w : ℝ) * (1 - x)) := by
    rw [abs_of_nonpos hMulNonpos]
    have hMulGe : (w : ℝ) * (-2 * (1 - x)) ≤ (w : ℝ) * Real.log x :=
      mul_le_mul_of_nonneg_left hLogGe (Nat.cast_nonneg w)
    linarith
  have hEpsBound : 2 * ((w : ℝ) * (1 - x)) < ε * Real.log 2 := by
    calc 2 * ((w : ℝ) * (1 - x))
        ≤ 2 * ((4 * (m : ℝ) * (2 : ℝ) ^ m * C) / (n : ℝ)) := by linarith
      _ = (8 * (m : ℝ) * (2 : ℝ) ^ m * C) / (n : ℝ) := by ring
      _ ≤ (8 * (m : ℝ) * (2 : ℝ) ^ m * C) / (K₀ : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hK₀Pos hK₀Le
      _ < ε * Real.log 2 := by
          rw [div_lt_iff₀ hK₀Pos]
          have h2 : 8 * (m : ℝ) * (2 : ℝ) ^ m * C / (ε * Real.log 2) < (K₀ : ℝ) :=
            lt_of_le_of_lt (le_max_right _ _) hK₀
          have h3 := (div_lt_iff₀ (mul_pos hε hLog2Pos)).mp h2
          linarith
  rw [Real.dist_eq, sub_zero, Real.logb, ← mul_div_assoc, abs_div, abs_of_pos hLog2Pos,
    div_lt_iff₀ hLog2Pos]
  exact lt_of_le_of_lt hAbsLog hEpsBound

/-- Refutation of the asymptotic limit `1` stated in the proof of Theorem 1: for any `m ≥ 1` and
`p ∈ (0, 1)`, `(w : ℝ) * Real.logb 2 (binomTail (w - 1) m p)` does not converge to `1`. -/
theorem not_tendsto_mul_logb_binomTail_one
    (m : ℕ) (hm : 1 ≤ m) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ Filter.Tendsto (fun w : ℕ ↦ (w : ℝ) * Real.logb 2 (binomTail (w - 1) m p))
      Filter.atTop (nhds 1) := by
  intro hOne
  have hZero := tendsto_mul_logb_binomTail m hm p hp0 hp1
  have hEq : (0 : ℝ) = 1 := tendsto_nhds_unique hZero hOne
  norm_num at hEq

end BinomialTail

/-! ### Converse Lower Bound for Nonadaptive Saturated SQGT -/

section LowerBound

private def DisguisedInTest {n m T : ℕ} (S : NonadaptiveSQGTScheme n m T) (m' : ℕ)
    (t : Fin T) (i : Fin n) : Set (Finset (Fin n)) :=
  {A : Finset (Fin n) | m' ≤ (((S.pools t).erase i) ∩ A).card}

private lemma isUpperSet_disguisedInTest {n m T : ℕ} (S : NonadaptiveSQGTScheme n m T)
    (m' : ℕ) (t : Fin T) (i : Fin n) : IsUpperSet (DisguisedInTest S m' t i) := by
  intro A B hAB hA
  simp only [DisguisedInTest, Set.mem_ofPred_eq] at hA ⊢
  exact hA.trans (Finset.card_le_card (Finset.inter_subset_inter subset_rfl hAB))

private lemma pBiasedMeasure_biInter_ge {X : Type*} [Fintype X] {ι : Type*}
    (I : Finset ι) (ℱ : ι → Set (Finset X)) (hUp : ∀ t ∈ I, IsUpperSet (ℱ t))
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (∏ t ∈ I, BooleanFunction.pBiasedMeasure p (ℱ t)) ≤
      BooleanFunction.pBiasedMeasure p (⋂ t ∈ I, ℱ t) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hUpS : IsUpperSet (⋂ t ∈ s, ℱ t) := by
      intro A B hAB hA
      simp only [Set.mem_iInter] at hA ⊢
      intro t ht
      exact hUp t (Finset.mem_insert_of_mem ht) hAB (hA t ht)
    have hHarris := BooleanFunction.pBiasedMeasure_mul_le_pBiasedMeasure_inter
      (hUp a (Finset.mem_insert_self a s)) hUpS hp
    have hInterEq : ℱ a ∩ (⋂ t ∈ s, ℱ t) = ⋂ t ∈ insert a s, ℱ t := by
      ext A
      simp [Finset.mem_insert]
    rw [Finset.prod_insert ha, ← hInterEq]
    exact (mul_le_mul_of_nonneg_left
      (ih (fun t ht ↦ hUp t (Finset.mem_insert_of_mem ht)))
      (BooleanFunction.pBiasedMeasure_nonneg hp (ℱ a))).trans hHarris

/-- Contrapositive form of the converse lower bound for nonadaptive saturated SQGT: for every
`m ≥ 1` and `p ∈ (0, 1)`, there exists `ε > 0` such that any nonadaptive saturated `m`-ary scheme
with `T < n / m` incurs error probability at least `ε`. -/
theorem nonadaptive_sqgt_lower_bound_contrapositive
    (m : ℕ) (hm : 1 ≤ m) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ ε > 0, ∀ (n T : ℕ) (S : NonadaptiveSQGTScheme n m T),
      (T : ℝ) < (n : ℝ) / (m : ℝ) → ε ≤ schemeErrorProb S p := by
  obtain ⟨L_star, hL0, hL⟩ := exists_uniform_log_binomTail_bound m hm p hp0 hp1
  have hMinPos : 0 < min p (1 - p) := lt_min hp0 (sub_pos.mpr hp1)
  refine ⟨min p (1 - p) * Real.exp L_star, mul_pos hMinPos (Real.exp_pos L_star),
    fun n T S hTnReal ↦ ?_⟩
  have hmPosReal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hTn : m * T < n := by
    have hMul : (T : ℝ) * (m : ℝ) < (n : ℝ) := (lt_div_iff₀ hmPosReal).mp hTnReal
    rw [mul_comm] at hMul
    exact_mod_cast hMul
  obtain ⟨U, R, hUNe, hRU, hPoolCard, hCover⟩ := peelSmallPools S hm hTn
  let w : Fin T → ℕ := fun t ↦ (S.pools t ∩ U).card
  let L : Fin n → ℝ := fun i ↦
    ∑ t ∈ R, if i ∈ S.pools t then Real.log (binomTail (w t - 1) m p) else 0
  have hSumSwap : (∑ i ∈ U, L i) =
      ∑ t ∈ R, (w t : ℝ) * Real.log (binomTail (w t - 1) m p) := by
    dsimp [L]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_filter]
    have hFiltEq : U.filter (fun i ↦ i ∈ S.pools t) = S.pools t ∩ U := by
      ext i
      simp [and_comm]
    rw [Finset.sum_const, hFiltEq, nsmul_eq_mul]
  have hSumGe : (U.card : ℝ) * L_star ≤ ∑ i ∈ U, L i := by
    have hRGe : (R.card : ℝ) * L_star ≤ ∑ i ∈ U, L i := by
      rw [hSumSwap, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun t htR ↦ hL (w t) (hPoolCard t htR)
    have hRUReal : (R.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hRU
    have hULR : (U.card : ℝ) * L_star ≤ (R.card : ℝ) * L_star :=
      mul_le_mul_of_nonpos_right hRUReal hL0
    exact hULR.trans hRGe
  obtain ⟨i_star, hi_starU, hi_starMax⟩ := Finset.exists_max_image U L hUNe
  have hLStarLe : L_star ≤ L i_star := by
    have hUCardPos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hUNe.card_pos
    have hSumLe : ∑ i ∈ U, L i ≤ (U.card : ℝ) * L i_star := by
      calc ∑ i ∈ U, L i ≤ ∑ _i ∈ U, L i_star := Finset.sum_le_sum fun i hi ↦ hi_starMax i hi
        _ = (U.card : ℝ) * L i_star := by rw [Finset.sum_const, nsmul_eq_mul]
    exact le_of_mul_le_mul_left (hSumGe.trans hSumLe) hUCardPos
  have hExpLe : Real.exp L_star ≤
      BooleanFunction.pBiasedMeasure p {A : Finset (Fin n) | IsDisguised S i_star A} := by
    let R_i : Finset (Fin T) := R.filter fun t ↦ i_star ∈ S.pools t
    have hExpProd : Real.exp (L i_star) =
        ∏ t ∈ R_i, binomTail (w t - 1) m p := by
      dsimp [L, R_i]
      rw [← Finset.sum_filter, Real.exp_sum]
      refine Finset.prod_congr rfl fun t ht ↦ ?_
      have htR : t ∈ R := (Finset.mem_filter.mp ht).1
      have hwGe : m + 1 ≤ w t := hPoolCard t htR
      exact Real.exp_log (binomTail_pos hp0 hp1 (by omega))
    have hProdLe : (∏ t ∈ R_i, binomTail (w t - 1) m p) ≤
        ∏ t ∈ R_i, BooleanFunction.pBiasedMeasure p (DisguisedInTest S m t i_star) := by
      refine Finset.prod_le_prod₀ (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · exact (binomTail_pos hp0 hp1
          (Nat.le_sub_of_add_le (hPoolCard t (Finset.mem_filter.mp ht).1))).le
      · rw [DisguisedInTest, pBiasedMeasure_disguisedInTest ((S.pools t).erase i_star) m p]
        have htMem : i_star ∈ S.pools t ∩ U :=
          Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ht).2, hi_starU⟩
        have hSub : (S.pools t ∩ U).erase i_star ⊆ (S.pools t).erase i_star :=
          Finset.erase_subset_erase i_star Finset.inter_subset_left
        have hCardLe : w t - 1 ≤ ((S.pools t).erase i_star).card := by
          dsimp [w]
          rw [← Finset.card_erase_of_mem htMem]
          exact Finset.card_le_card hSub
        exact binomTail_mono hCardLe ⟨hp0.le, hp1.le⟩
    have hHarris : (∏ t ∈ R_i, BooleanFunction.pBiasedMeasure p (DisguisedInTest S m t i_star)) ≤
        BooleanFunction.pBiasedMeasure p (⋂ t ∈ R_i, DisguisedInTest S m t i_star) :=
      pBiasedMeasure_biInter_ge R_i (fun t ↦ DisguisedInTest S m t i_star)
        (fun t _ ↦ isUpperSet_disguisedInTest S m t i_star) ⟨hp0.le, hp1.le⟩
    have hSubDisg : (⋂ t ∈ R_i, DisguisedInTest S m t i_star) ⊆
        {A : Finset (Fin n) | IsDisguised S i_star A} := by
      intro A hA
      simp only [Set.mem_iInter, DisguisedInTest, Set.mem_ofPred_eq, isDisguised_iff] at hA ⊢
      intro t ht
      exact hA t (Finset.mem_filter.mpr ⟨hCover i_star hi_starU t ht, ht⟩)
    calc Real.exp L_star ≤ Real.exp (L i_star) := Real.exp_le_exp.mpr hLStarLe
      _ = ∏ t ∈ R_i, binomTail (w t - 1) m p := hExpProd
      _ ≤ ∏ t ∈ R_i, BooleanFunction.pBiasedMeasure p (DisguisedInTest S m t i_star) := hProdLe
      _ ≤ BooleanFunction.pBiasedMeasure p (⋂ t ∈ R_i, DisguisedInTest S m t i_star) := hHarris
      _ ≤ BooleanFunction.pBiasedMeasure p {A : Finset (Fin n) | IsDisguised S i_star A} :=
          BooleanFunction.pBiasedMeasure_mono ⟨hp0.le, hp1.le⟩ hSubDisg
  calc min p (1 - p) * Real.exp L_star
      ≤ min p (1 - p) *
          BooleanFunction.pBiasedMeasure p {A : Finset (Fin n) | IsDisguised S i_star A} :=
        mul_le_mul_of_nonneg_left hExpLe hMinPos.le
    _ ≤ schemeErrorProb S p :=
        disguised_error_lower_bound S p ⟨hp0.le, hp1.le⟩ i_star

/-- Converse lower bound for nonadaptive saturated SQGT: for every `m ≥ 1` and `p ∈ (0, 1)`,
there exists `ε > 0` such that any nonadaptive saturated `m`-ary scheme with error probability
strictly less than `ε` requires at least `n / m` tests. -/
theorem nonadaptive_sqgt_lower_bound
    (m : ℕ) (hm : 1 ≤ m) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ ε > 0, ∀ (n T : ℕ) (S : NonadaptiveSQGTScheme n m T),
      schemeErrorProb S p < ε → (n : ℝ) / (m : ℝ) ≤ (T : ℝ) := by
  obtain ⟨ε, hε, hContra⟩ := nonadaptive_sqgt_lower_bound_contrapositive m hm p hp0 hp1
  refine ⟨ε, hε, fun n T S hErr ↦ by_contra fun hLt ↦ ?_⟩
  push Not at hLt
  linarith [hContra n T S hLt]

end LowerBound

/-! ### Boundary and Proof-Step Counterexamples -/

section Counterexamples

/-- At the boundary `p = 1`, the hypothesis `p < 1` is essential: for `n = 1`, `m = 1`, and
`T = 0`, the zero-test scheme that always decodes individual `0` as infected satisfies
`T < n / m` and achieves `schemeErrorProb S 1 = 0`. -/
theorem nonadaptive_sqgt_counterexample_at_one :
    let S : NonadaptiveSQGTScheme 1 1 0 := ⟨Fin.elim0, fun _ _ ↦ true⟩
    ((0 : ℕ) : ℝ) < ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) ∧ schemeErrorProb S 1 = 0 := by
  intro S
  refine ⟨by norm_num, ?_⟩
  classical
  rw [schemeErrorProb_def, BooleanFunction.pBiasedMeasure_one]
  have hNotMem : (Finset.univ : Finset (Fin 1)) ∉
      {infected : Finset (Fin 1) | (fun i ↦ decide (i ∈ infected)) ≠
        S.decode (schemeOutcome S infected)} := by
    simp only [Set.mem_ofPred_eq, not_not]
    funext i
    fin_cases i
    dsimp [S]
    rfl
  split_ifs
  rfl

/-- Single-pass removal of tests with at most `m` participants and their participants does not
suffice to ensure all remaining tests have at least `m + 1` remaining participants: for `n = 3`,
`m = 1`, `T = 2` with `pools 0 = {0}` and `pools 1 = {0, 1}`, removing test `0` and individual `0`
leaves test `1` with remaining cardinality `1 ≤ 1`. -/
theorem single_pass_peel_counterexample :
    let S : NonadaptiveSQGTScheme 3 1 2 :=
      ⟨fun t ↦ if t = 0 then {0} else {0, 1}, fun _ _ ↦ false⟩
    let R₁ : Finset (Fin 2) := Finset.univ.filter fun t ↦ ¬ (S.pools t).card ≤ 1
    let U₁ : Finset (Fin 3) :=
      Finset.univ \ (Finset.univ.filter fun t ↦ (S.pools t).card ≤ 1).biUnion S.pools
    S.pools 0 = {0} ∧ S.pools 1 = {0, 1} ∧
      (1 : Fin 2) ∈ R₁ ∧ (S.pools 1 ∩ U₁).card ≤ 1 := by
  decide

end Counterexamples

end Papers.arxiv_2307_16352
