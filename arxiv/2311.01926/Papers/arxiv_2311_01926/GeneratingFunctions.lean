module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Beanland, Hung Viet Chu, "On
   Schreier-type Sets, Partitions, and Compositions", arXiv:2311.01926,
   https://arxiv.org/abs/2311.01926v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01926.StronglySparsePartitions
public import Papers.arxiv_2311_01926.IntroPartitions
public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Generating Functions and Excluded-Part Partitions

Formalizes the excluded-part partition identities and unit-level specializations of Kevin
Beanland and Hùng Việt Chu, *On Schreier-type Sets, Partitions, and Compositions*
(`arXiv:2311.01926v1`):

- **Sparse excluded-part identity** (`card_strongSchreierSparseFinset_eq_card_partitionsAvoidIcc`):
  for $n \ge 1$ and $\ell \ge 1$, $|\mathcal{A}_{n, \ell}| = |\mathcal{G}_{n-1, \ell}|$.
- **Strongly sparse excluded-part identity**
  (`card_strongSchreierStronglySparseFinset_eq_card_partitionsAvoidIccAndLargeEven`):
  for $n \ge 1$ and $\ell \ge 1$, $|\mathcal{A}^s_{n, \ell}| = |\mathcal{H}_{n-1, \ell}|$.
- **Unit-level specializations** (`card_partitionsAvoidIcc_one`,
  `card_partitionsAvoidIccAndLargeEven_one_eq_card_partitionsAtMostOneEven`):
  $|\mathcal{G}_{n, 1}| = p(n)$ and $|\mathcal{H}_{n, 1}|$ equals the number of partitions of $n$
  with at most one even part.
-/

public section

namespace Papers.arxiv_2311_01926

private theorem finset_card_split {α : Type*} (s : Finset α)
    (P : α → Prop) [DecidablePred P] :
    s.card = (s.filter P).card + (s.filter fun x ↦ ¬ P x).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    by_cases hPa : P a
    · have ha1 : a ∉ s.filter P := fun h ↦ ha (Finset.mem_of_mem_filter a h)
      simp only [Finset.card_insert_of_notMem ha, Finset.filter_insert, hPa,
        not_true_eq_false, ite_true, ite_false, Finset.card_insert_of_notMem ha1, ih]
      omega
    · have ha2 : a ∉ s.filter (fun x ↦ ¬ P x) := fun h ↦ ha (Finset.mem_of_mem_filter a h)
      simp only [Finset.card_insert_of_notMem ha, Finset.filter_insert, hPa,
        not_false_eq_true, ite_true, ite_false, Finset.card_insert_of_notMem ha2, ih]
      omega

/-! ### 1. Recurrence for $\mathcal{G}_{n,\ell}$ and Theorem `c3`, Identity \eqref{e40} -/

/-- Convention $|\mathcal{G}_{0, \ell}| = 1$. -/
@[simp]
theorem card_partitionsAvoidIcc_zero (ℓ : ℕ) : (partitionsAvoidIcc 0 ℓ).card = 1 := by
  have h : partitionsAvoidIcc 0 ℓ = {default} := by
    ext p
    simp [partitionsAvoidIcc_def, Nat.Partition.restricted, Subsingleton.elim p default]
  rw [h, Finset.card_singleton]

/-- One-step difference
$|\mathcal{G}_{m, \ell}| = |\mathcal{G}_{m-1, \ell}| + |\mathcal{E}_{m, \ell+1}|$
for $m \ge 1$ and $\ell \ge 1$ (`main.tex` lines 438–439). -/
theorem card_partitionsAvoidIcc_eq_add {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) :
    (partitionsAvoidIcc m ℓ).card =
      (partitionsAvoidIcc (m - 1) ℓ).card + (partitionsPartsGe m (ℓ + 1)).card := by
  have hsplit : (partitionsAvoidIcc m ℓ).card =
      ((partitionsAvoidIcc m ℓ).filter fun p ↦ 1 ∈ p.parts).card +
        ((partitionsAvoidIcc m ℓ).filter fun p ↦ 1 ∉ p.parts).card :=
    finset_card_split _ _
  have hwith1 : ((partitionsAvoidIcc m ℓ).filter fun p ↦ 1 ∈ p.parts).card =
      (partitionsAvoidIcc (m - 1) ℓ).card := by
    let e := Nat.Partition.partitionWithPartEquiv (le_rfl : 1 ≤ 1) hm
    simp only [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun p ↦ ⟨e ⟨p.1, (Finset.mem_filter.mp p.2).2⟩, ?_⟩,
      fun q ↦ ⟨(e.symm q.1).1, ?_⟩, fun p ↦ ?_, fun q ↦ ?_⟩
    · have hp := (Finset.mem_filter.mp p.2).1
      simp only [partitionsAvoidIcc_def, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp ⊢
      intro i hi
      rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
      exact hp i (Multiset.mem_of_mem_erase hi)
    · have hq := q.2
      simp only [partitionsAvoidIcc_def, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and] at hq ⊢
      refine ⟨fun i hi ↦ ?_, (e.symm q.1).2⟩
      rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts, Multiset.mem_cons] at hi
      rcases hi with rfl | hi'
      · simp
      · exact hq i hi'
    · ext1
      dsimp only
      exact congrArg Subtype.val (e.left_inv ⟨p.1, (Finset.mem_filter.mp p.2).2⟩)
    · ext1
      dsimp only
      exact e.right_inv q.1
  have hno1 : ((partitionsAvoidIcc m ℓ).filter fun p ↦ 1 ∉ p.parts) =
      partitionsPartsGe m (ℓ + 1) := by
    ext p
    simp only [partitionsAvoidIcc_def, partitionsPartsGe_def, Nat.Partition.restricted,
      Finset.mem_filter, Finset.mem_univ, Finset.mem_Icc, true_and]
    constructor
    · rintro ⟨havoid, h1⟩ i hi
      have hpos : 1 ≤ i := p.parts_pos hi
      have hne1 : i ≠ 1 := fun heq ↦ h1 (heq ▸ hi)
      have hnot_icc := havoid i hi
      omega
    · intro hge
      refine ⟨fun i hi ↦ ?_, fun h1 ↦ ?_⟩
      · have := hge i hi; omega
      · have := hge 1 h1; omega
  rw [hsplit, hwith1, hno1]

/-- Cumulative sum formula $|\mathcal{G}_{n, \ell}| = \sum_{i = 0}^{n} |\mathcal{E}_{i, \ell+1}|$
for $\ell \ge 1$. -/
theorem card_partitionsAvoidIcc_eq_sum (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (partitionsAvoidIcc n ℓ).card =
      ∑ i ∈ Finset.range (n + 1), (partitionsPartsGe i (ℓ + 1)).card := by
  induction n with
  | zero =>
    have hE0 : partitionsPartsGe 0 (ℓ + 1) = {default} := by
      ext p
      simp [partitionsPartsGe_def, Nat.Partition.restricted, Subsingleton.elim p default]
    simp [hE0]
  | succ k ih =>
    rw [card_partitionsAvoidIcc_eq_add (by omega) hℓ, Nat.add_sub_cancel,
      Finset.sum_range_succ, ih]

/-- Sparse excluded-part partition identity: for all $n \ge 1$ and $\ell \ge 1$,
$|\mathcal{A}_{n, \ell}| = |\mathcal{G}_{n-1, \ell}|$. -/
theorem card_strongSchreierSparseFinset_eq_card_partitionsAvoidIcc
    {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    (strongSchreierSparseFinset n ℓ).card = (partitionsAvoidIcc (n - 1) ℓ).card := by
  rw [card_strongSchreierSparseFinset hn, card_partitionsAvoidIcc_eq_sum (n - 1) ℓ hℓ,
    Nat.sub_add_cancel hn]

/-! ### 2. Generating functions for $\mathcal{E}^d_{n,\ell+1}$ and $\mathcal{H}_{n,\ell}$ -/

/-- Part restriction predicate for $\mathcal{H}_{n, \ell}$ after excluding part $1$:
parts are at least $\ell + 1$ and no even part exceeds $2\ell$. -/
def avoidIccAndLargeEvenNoOnePred (ℓ i : ℕ) : Prop :=
  ℓ + 1 ≤ i ∧ ¬ (Even i ∧ 2 * ℓ < i)

noncomputable instance instDecidablePredAvoidIccAndLargeEvenNoOnePred (ℓ : ℕ) :
    DecidablePred (avoidIccAndLargeEvenNoOnePred ℓ) :=
  Classical.decPred _

/-- Convention $|\mathcal{H}_{0, \ell}| = 1$. -/
@[simp]
theorem card_partitionsAvoidIccAndLargeEven_zero (ℓ : ℕ) :
    (partitionsAvoidIccAndLargeEven 0 ℓ).card = 1 := by
  have h : partitionsAvoidIccAndLargeEven 0 ℓ = {default} := by
    ext p
    simp [partitionsAvoidIccAndLargeEven_def, Nat.Partition.restricted, Subsingleton.elim p default]
  rw [h, Finset.card_singleton]

/-- One-step difference for $\mathcal{H}_{m, \ell}$ (`main.tex` lines 446–448):
for $m \ge 1$ and $\ell \ge 1$, $|\mathcal{H}_{m, \ell}| - |\mathcal{H}_{m-1, \ell}|$ counts
partitions of $m$ with parts $\ge \ell + 1$ and no even part $> 2\ell$. -/
theorem card_partitionsAvoidIccAndLargeEven_eq_add {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) :
    (partitionsAvoidIccAndLargeEven m ℓ).card =
      (partitionsAvoidIccAndLargeEven (m - 1) ℓ).card +
        (Nat.Partition.restricted m (avoidIccAndLargeEvenNoOnePred ℓ)).card := by
  have hsplit : (partitionsAvoidIccAndLargeEven m ℓ).card =
      ((partitionsAvoidIccAndLargeEven m ℓ).filter fun p ↦ 1 ∈ p.parts).card +
        ((partitionsAvoidIccAndLargeEven m ℓ).filter fun p ↦ 1 ∉ p.parts).card :=
    finset_card_split _ _
  have hwith1 : ((partitionsAvoidIccAndLargeEven m ℓ).filter fun p ↦ 1 ∈ p.parts).card =
      (partitionsAvoidIccAndLargeEven (m - 1) ℓ).card := by
    let e := Nat.Partition.partitionWithPartEquiv (le_rfl : 1 ≤ 1) hm
    simp only [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun p ↦ ⟨e ⟨p.1, (Finset.mem_filter.mp p.2).2⟩, ?_⟩,
      fun q ↦ ⟨(e.symm q.1).1, ?_⟩, fun p ↦ ?_, fun q ↦ ?_⟩
    · have hp := (Finset.mem_filter.mp p.2).1
      simp only [partitionsAvoidIccAndLargeEven_def, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp ⊢
      intro i hi
      rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
      exact hp i (Multiset.mem_of_mem_erase hi)
    · have hq := q.2
      simp only [partitionsAvoidIccAndLargeEven_def, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and] at hq ⊢
      refine ⟨fun i hi ↦ ?_, (e.symm q.1).2⟩
      rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts, Multiset.mem_cons] at hi
      rcases hi with rfl | hi'
      · simp
      · exact hq i hi'
    · ext1
      dsimp only
      exact congrArg Subtype.val (e.left_inv ⟨p.1, (Finset.mem_filter.mp p.2).2⟩)
    · ext1
      dsimp only
      exact e.right_inv q.1
  have hno1 : ((partitionsAvoidIccAndLargeEven m ℓ).filter fun p ↦ 1 ∉ p.parts) =
      Nat.Partition.restricted m (avoidIccAndLargeEvenNoOnePred ℓ) := by
    ext p
    simp only [partitionsAvoidIccAndLargeEven_def, Nat.Partition.restricted, Finset.mem_filter,
      Finset.mem_univ, Finset.mem_Icc, true_and]
    dsimp only [avoidIccAndLargeEvenNoOnePred]
    constructor
    · rintro ⟨havoid, h1⟩ i hi
      have hpos : 1 ≤ i := p.parts_pos hi
      have hne1 : i ≠ 1 := fun heq ↦ h1 (heq ▸ hi)
      obtain ⟨hnot_icc, hnot_ev⟩ := havoid i hi
      exact ⟨by omega, hnot_ev⟩
    · intro hpred
      refine ⟨fun i hi ↦ ⟨?_, (hpred i hi).2⟩, fun h1 ↦ ?_⟩
      · have := (hpred i hi).1; omega
      · have := (hpred 1 h1).1; omega
  rw [hsplit, hwith1, hno1]

section PowerSeries

open PowerSeries PowerSeries.WithPiTopology

private theorem hasProd_distinctPartitionsPartsGe_aux (ℓ : ℕ) :
    HasProd
      (fun i : ℕ ↦ if ℓ + 1 ≤ i + 1 then (1 + (X : ℤ⟦X⟧) ^ (i + 1)) else 1)
      (PowerSeries.mk (fun m ↦ ((distinctPartitionsPartsGe m (ℓ + 1)).card : ℤ))) := by
  let f : ℕ → ℕ → ℤ := fun i c ↦ if c = 0 ∨ (ℓ + 1 ≤ i ∧ c = 1) then 1 else 0
  have hprod := Nat.Partition.hasProd_genFun f
  have hLHS : Nat.Partition.genFun f =
      PowerSeries.mk (fun m ↦ ((distinctPartitionsPartsGe m (ℓ + 1)).card : ℤ)) := by
    apply PowerSeries.ext
    intro m
    have hfilter : distinctPartitionsPartsGe m (ℓ + 1) =
        Finset.univ.filter fun p : m.Partition ↦
          (∀ i ∈ p.parts, ℓ < i) ∧ p.parts.Nodup := by
      ext p
      simp [distinctPartitionsPartsGe_def, partitionsPartsGe_def, Nat.Partition.restricted,
        Nat.Partition.distincts]
    rw [Nat.Partition.genFun, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hfilter,
      Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hiff : (∀ x ∈ p.parts.toFinset, f x (p.parts.count x) = 1) ↔
        (∀ i ∈ p.parts, ℓ < i) ∧ p.parts.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      simp only [Multiset.mem_toFinset, f]
      constructor
      · intro h
        refine ⟨fun i hi ↦ ?_, fun i ↦ ?_⟩
        · have h1 : (if p.parts.count i = 0 ∨ (ℓ + 1 ≤ i ∧ p.parts.count i = 1)
              then (1 : ℤ) else 0) = 1 := h i hi
          split_ifs at h1 with hcond
          · rcases hcond with h0 | ⟨hge, _⟩
            · exact absurd h0 (Multiset.count_ne_zero.mpr hi)
            · omega
          · exact absurd h1 (by decide)
        · by_cases hi : i ∈ p.parts
          · have h1 : (if p.parts.count i = 0 ∨ (ℓ + 1 ≤ i ∧ p.parts.count i = 1)
                then (1 : ℤ) else 0) = 1 := h i hi
            split_ifs at h1 with hcond
            · rcases hcond with h0 | ⟨_, h1c⟩
              · exact absurd h0 (Multiset.count_ne_zero.mpr hi)
              · omega
            · exact absurd h1 (by decide)
          · rw [Multiset.count_eq_zero.mpr hi]; omega
      · rintro ⟨hge, hcnt⟩ i hi
        have hpos : 1 ≤ p.parts.count i :=
          Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr hi)
        have hle1 : p.parts.count i ≤ 1 := hcnt i
        have hlt := hge i hi
        have hcond : p.parts.count i = 0 ∨ (ℓ + 1 ≤ i ∧ p.parts.count i = 1) :=
          Or.inr ⟨by omega, by omega⟩
        split_ifs
        rfl
    rw [Finsupp.prod, Multiset.toFinsupp_support]
    simp_rw [Multiset.toFinsupp_apply]
    by_cases hcond : ∀ x ∈ p.parts.toFinset, f x (p.parts.count x) = 1
    · have hprod1 : ∏ x ∈ p.parts.toFinset, f x (p.parts.count x) = 1 :=
        Finset.prod_eq_one hcond
      have hp : (∀ i ∈ p.parts, ℓ < i) ∧ p.parts.Nodup := hiff.mp hcond
      rw [hprod1, ite_eq_left]
      exact hp
    · have hnot : ¬ ((∀ i ∈ p.parts, ℓ < i) ∧ p.parts.Nodup) := fun h ↦ hcond (hiff.mpr h)
      obtain ⟨x, hxne⟩ := not_forall.mp hcond
      obtain ⟨hxmem, hxne1⟩ := Classical.not_imp.mp hxne
      have hx0 : f x (p.parts.count x) = 0 := by
        dsimp [f] at hxne1 ⊢
        split_ifs at hxne1 ⊢
        · exact absurd rfl hxne1
        · rfl
      have hprod0 : ∏ x ∈ p.parts.toFinset, f x (p.parts.count x) = 0 :=
        Finset.prod_eq_zero hxmem hx0
      rw [hprod0, ite_eq_right]
      exact hnot
  rw [← hLHS]
  convert hprod using 1
  funext i
  by_cases hge : ℓ + 1 ≤ i + 1
  · simp only [hge, ite_true]
    rw [tsum_eq_single 0]
    · have hf1 : f (i + 1) 1 = 1 := by
        simp only [f, hge, and_self, or_true, ite_true]
      simp only [Nat.zero_add, mul_one, hf1]
      exact congrArg (1 + ·) (one_smul ℤ _).symm
    · intro j hj
      have hf0 : f (i + 1) (j + 1) = 0 := by
        dsimp [f]
        rw [ite_eq_right]
        omega
      rw [hf0]
      exact zero_smul ℤ _
  · simp only [hge, ite_false]
    have hzero : ∑' j : ℕ, f (i + 1) (j + 1) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)) = 0 := by
      have hterm : ∀ j : ℕ, f (i + 1) (j + 1) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)) = 0 := by
        intro j
        have hf0 : f (i + 1) (j + 1) = 0 := by
          dsimp [f]
          rw [ite_eq_right]
          omega
        rw [hf0]
        exact zero_smul ℤ _
      simp_rw [hterm]
      exact tsum_zero
    exact ((congrArg ((1 : ℤ⟦X⟧) + ·) hzero).trans (add_zero _)).symm

/-- Generating function identity from the proof of Theorem `c3` (`main.tex` lines 443–451):
$$\sum_{n=0}^{\infty} |\mathcal{E}^d_{n, \ell+1}| X^n =
  \prod_{i=\ell+1}^{\infty} (1 + X^i) =
  \prod_{i \ge \ell+1,\, \neg(2 \mid i \land i > 2\ell)} \frac{1}{1 - X^i}.$$ -/
theorem powerSeriesMk_card_distinctPartitionsPartsGe_eq_restricted (ℓ : ℕ) :
    PowerSeries.mk (fun m ↦ ((distinctPartitionsPartsGe m (ℓ + 1)).card : ℤ)) =
      PowerSeries.mk
        (fun m ↦ ((Nat.Partition.restricted m (avoidIccAndLargeEvenNoOnePred ℓ)).card : ℤ)) := by
  have hprod_d := hasProd_distinctPartitionsPartsGe_aux ℓ
  rw [hprod_d.tprod_eq.symm,
    Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (avoidIccAndLargeEvenNoOnePred ℓ)]
  apply mul_right_cancel₀ (PowerSeries.WithPiTopology.tprod_one_sub_X_pow_ne_zero ℤ)
  rw [← hprod_d.multipliable.tprod_mul (PowerSeries.WithPiTopology.multipliable_one_sub_X_pow ℤ),
    ← (Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ
      (avoidIccAndLargeEvenNoOnePred ℓ)).tprod_mul
    (PowerSeries.WithPiTopology.multipliable_one_sub_X_pow ℤ)]
  have hL : (fun i : ℕ ↦
      (if ℓ + 1 ≤ i + 1 then (1 + (X : ℤ⟦X⟧) ^ (i + 1)) else 1) * (1 - X ^ (i + 1))) =
      fun i : ℕ ↦ if ℓ + 1 ≤ i + 1 then (1 - (X : ℤ⟦X⟧) ^ (2 * (i + 1))) else 1 - X ^ (i + 1) := by
    funext i
    by_cases hge : ℓ + 1 ≤ i + 1
    · simp only [hge, ite_true]
      ring_nf
    · simp [hge]
  have hR : (fun i : ℕ ↦
      (if avoidIccAndLargeEvenNoOnePred ℓ (i + 1)
        then ∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1) * (1 - X ^ (i + 1))) =
      fun i : ℕ ↦
        if avoidIccAndLargeEvenNoOnePred ℓ (i + 1) then 1 else 1 - (X : ℤ⟦X⟧) ^ (i + 1) := by
    funext i
    by_cases hp : avoidIccAndLargeEvenNoOnePred ℓ (i + 1)
    · simp only [hp, ite_true, pow_mul]
      exact tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (f := (X : ℤ⟦X⟧) ^ (i + 1))
        (by rw [← coeff_zero_eq_constantCoeff, coeff_X_pow]; simp)
    · simp [hp]
  rw [hL, hR]
  have hone_sub_ne : ∀ k : ℕ, 1 ≤ k → (1 - (X : ℤ⟦X⟧) ^ k) ≠ 1 := by
    intro k hk heq
    have hcoeff := congrArg (PowerSeries.coeff k) heq
    rw [map_sub, coeff_one, coeff_X_pow] at hcoeff
    split_ifs at hcoeff <;> omega
  refine tprod_eq_tprod_of_ne_one_bij
    (fun i ↦ if ℓ + 1 ≤ i.1 + 1 then (i.1 + 1) / 2 - 1 else i.1) ?_ ?_ ?_
  · intro a b hab
    obtain ⟨x, hp_a⟩ := a
    obtain ⟨y, hp_b⟩ := b
    change (if ℓ + 1 ≤ x + 1 then (x + 1) / 2 - 1 else x) =
      (if ℓ + 1 ≤ y + 1 then (y + 1) / 2 - 1 else y) at hab
    have hx_not : ¬ avoidIccAndLargeEvenNoOnePred ℓ (x + 1) := by
      rw [Function.mem_mulSupport] at hp_a
      by_contra h
      simp [h] at hp_a
    have hy_not : ¬ avoidIccAndLargeEvenNoOnePred ℓ (y + 1) := by
      rw [Function.mem_mulSupport] at hp_b
      by_contra h
      simp [h] at hp_b
    split_ifs at hab with hx hy hy
    · have ⟨hevx, hgtx⟩ : Even (x + 1) ∧ 2 * ℓ < x + 1 := by
        by_contra hnot
        exact hx_not ⟨hx, hnot⟩
      have ⟨hevy, hgty⟩ : Even (y + 1) ∧ 2 * ℓ < y + 1 := by
        by_contra hnot
        exact hy_not ⟨hy, hnot⟩
      obtain ⟨kx, hkx⟩ := hevx
      obtain ⟨ky, hky⟩ := hevy
      have hx2 : (x + 1) / 2 = kx := by omega
      have hy2 : (y + 1) / 2 = ky := by omega
      rw [hx2, hy2] at hab
      have hxy : x = y := by omega
      subst hxy
      rfl
    · have ⟨hevx, hgtx⟩ : Even (x + 1) ∧ 2 * ℓ < x + 1 := by
        by_contra hnot
        exact hx_not ⟨hx, hnot⟩
      obtain ⟨kx, hkx⟩ := hevx
      have hx2 : (x + 1) / 2 = kx := by omega
      rw [hx2] at hab
      exfalso; omega
    · have ⟨hevy, hgty⟩ : Even (y + 1) ∧ 2 * ℓ < y + 1 := by
        by_contra hnot
        exact hy_not ⟨hy, hnot⟩
      obtain ⟨ky, hky⟩ := hevy
      have hy2 : (y + 1) / 2 = ky := by omega
      rw [hy2] at hab
      exfalso; omega
    · exact Subtype.ext hab
  · intro j hj
    rw [Function.mem_mulSupport] at hj
    by_cases hge : ℓ + 1 ≤ j + 1
    · have hnot : ¬ avoidIccAndLargeEvenNoOnePred ℓ ((2 * j + 1) + 1) := by
        intro ⟨_, hok⟩
        exact hok ⟨⟨j + 1, by omega⟩, by omega⟩
      have hmem : 2 * j + 1 ∈ Function.mulSupport fun i : ℕ ↦
          if avoidIccAndLargeEvenNoOnePred ℓ (i + 1) then 1 else 1 - (X : ℤ⟦X⟧) ^ (i + 1) := by
        rw [Function.mem_mulSupport]
        simp only [hnot, ite_false]
        exact hone_sub_ne _ (by omega)
      refine ⟨⟨2 * j + 1, hmem⟩, ?_⟩
      dsimp only
      simp only [(by omega : ℓ + 1 ≤ (2 * j + 1) + 1), ite_true]
      omega
    · have hnot : ¬ avoidIccAndLargeEvenNoOnePred ℓ (j + 1) := by
        simp only [avoidIccAndLargeEvenNoOnePred, hge, false_and, not_false_eq_true]
      have hmem : j ∈ Function.mulSupport fun i : ℕ ↦
          if avoidIccAndLargeEvenNoOnePred ℓ (i + 1) then 1 else 1 - (X : ℤ⟦X⟧) ^ (i + 1) := by
        rw [Function.mem_mulSupport]
        simp only [hnot, ite_false]
        exact hone_sub_ne _ (by omega)
      refine ⟨⟨j, hmem⟩, ?_⟩
      dsimp only
      simp only [hge, ite_false]
  · intro i
    obtain ⟨x, hp_i⟩ := i
    dsimp
    have hx_not : ¬ avoidIccAndLargeEvenNoOnePred ℓ (x + 1) := by
      rw [Function.mem_mulSupport] at hp_i
      by_contra h
      simp [h] at hp_i
    by_cases hge : ℓ + 1 ≤ x + 1
    · have ⟨hev, hgt⟩ : Even (x + 1) ∧ 2 * ℓ < x + 1 := by
        by_contra hnot
        exact hx_not ⟨hge, hnot⟩
      obtain ⟨k, hk⟩ := hev
      have hx2 : (x + 1) / 2 = k := by omega
      have hge_k : ℓ + 1 ≤ (x + 1) / 2 - 1 + 1 := by rw [hx2]; omega
      simp only [hx_not, hge, hge_k, ite_true, ite_false]
      congr 2
      rw [hx2]
      omega
    · simp only [hx_not, hge, ite_false]

end PowerSeries

/-- Coefficient equality extracted from
`powerSeriesMk_card_distinctPartitionsPartsGe_eq_restricted`: for all $m, \ell \in \mathbb{N}$,
$|\mathcal{E}^d_{m, \ell+1}|$ equals the number of partitions of $m$ with parts $\ge \ell + 1$ and
no even part $> 2\ell$. -/
theorem card_distinctPartitionsPartsGe_eq_card_restricted (m ℓ : ℕ) :
    (distinctPartitionsPartsGe m (ℓ + 1)).card =
      (Nat.Partition.restricted m (avoidIccAndLargeEvenNoOnePred ℓ)).card := by
  have h := congrArg (PowerSeries.coeff m)
    (powerSeriesMk_card_distinctPartitionsPartsGe_eq_restricted ℓ)
  simpa using h

/-- Cumulative sum formula $|\mathcal{H}_{n, \ell}| = \sum_{i = 0}^{n} |\mathcal{E}^d_{i, \ell+1}|$
for $\ell \ge 1$. -/
theorem card_partitionsAvoidIccAndLargeEven_eq_sum (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (partitionsAvoidIccAndLargeEven n ℓ).card =
      ∑ i ∈ Finset.range (n + 1), (distinctPartitionsPartsGe i (ℓ + 1)).card := by
  induction n with
  | zero =>
    have hEd0 : distinctPartitionsPartsGe 0 (ℓ + 1) = {default} := by
      ext p
      simp [distinctPartitionsPartsGe_def, partitionsPartsGe_def, Nat.Partition.restricted,
        Nat.Partition.distincts, Subsingleton.elim p default]
    simp [hEd0]
  | succ k ih =>
    rw [card_partitionsAvoidIccAndLargeEven_eq_add (by omega) hℓ, Nat.add_sub_cancel,
      Finset.sum_range_succ, ih, card_distinctPartitionsPartsGe_eq_card_restricted]

/-- Strongly sparse excluded-part partition identity: for all $n \ge 1$ and $\ell \ge 1$,
$|\mathcal{A}^s_{n, \ell}| = |\mathcal{H}_{n-1, \ell}|$. -/
theorem card_strongSchreierStronglySparseFinset_eq_card_partitionsAvoidIccAndLargeEven
    {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    (strongSchreierStronglySparseFinset n ℓ).card =
      (partitionsAvoidIccAndLargeEven (n - 1) ℓ).card := by
  rw [card_strongSchreierStronglySparseFinset hn,
    card_partitionsAvoidIccAndLargeEven_eq_sum (n - 1) ℓ hℓ, Nat.sub_add_cancel hn]

/-! ### 3. Special cases at $\ell = 1$ -/

/-- Unit-level specialization for $\mathcal{G}_{n, 1}$:
$|\mathcal{G}_{n, 1}| = p(n)$, the unrestricted partition number. -/
theorem card_partitionsAvoidIcc_one (n : ℕ) :
    (partitionsAvoidIcc n 1).card = (Finset.univ : Finset n.Partition).card := by
  congr 1
  ext p
  simp [partitionsAvoidIcc_def, Nat.Partition.restricted]

/-- Partitions of $n$ containing at most one even part (`OEIS A038348`). -/
def partitionsAtMostOneEven (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ (p.parts.filter Even).card ≤ 1

private theorem multiset_sum_filter_eq_two (ms : Multiset ℕ) :
    (ms.filter (· = 2)).sum = 2 * ms.count 2 := by
  induction ms using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : a = 2
    · subst ha
      simp only [Multiset.filter_cons_of_pos, Multiset.sum_cons, Multiset.count_cons_self, ih]
      omega
    · simp [ha, Ne.symm ha, ih]

private theorem multiset_sum_eq_two_count_add_filter_ne (ms : Multiset ℕ) :
    ms.sum = 2 * ms.count 2 + (ms.filter (· ≠ 2)).sum := by
  have h1 := Multiset.filter_add_not (fun x : ℕ ↦ x = 2) ms
  have h2 : ms.sum = (ms.filter (· = 2)).sum + (ms.filter (· ≠ 2)).sum := by
    conv_lhs => rw [← h1, Multiset.sum_add]
  rw [h2, multiset_sum_filter_eq_two]

private def toAtMostOneEven {n : ℕ} (p : partitionsAvoidIccAndLargeEven n 1) :
    partitionsAtMostOneEven n := by
  let c := p.1.parts.count 2
  let odds := p.1.parts.filter (· ≠ 2)
  let newParts : Multiset ℕ := (if c = 0 then 0 else {2 * c}) + odds
  have hpos : ∀ a ∈ newParts, 0 < a := by
    intro a ha
    simp only [newParts, Multiset.mem_add] at ha
    rcases ha with ha1 | ha2
    · split_ifs at ha1 with hc0
      · simp at ha1
      · simp only [Multiset.mem_singleton] at ha1; omega
    · exact p.1.parts_pos (Multiset.mem_filter.mp ha2).1
  have hsum : newParts.sum = n := by
    have hp_sum : p.1.parts.sum = n := p.1.parts_sum
    have hsplit := multiset_sum_eq_two_count_add_filter_ne p.1.parts
    have harith : (if c = 0 then 0 else 2 * c) + odds.sum = n := by
      dsimp only [c, odds]
      split_ifs with hc0 <;> omega
    dsimp only [newParts]
    rw [Multiset.sum_add]
    split_ifs at harith ⊢ with hc0
    · simpa using harith
    · simpa using harith
  let q := Nat.Partition.ofSums n newParts hsum
  have hq_parts : q.parts = newParts := by
    rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
    intro x hx; exact (hpos x hx).ne'
  refine ⟨q, ?_⟩
  simp only [partitionsAtMostOneEven, Finset.mem_filter, Finset.mem_univ, true_and, hq_parts]
  have hp := p.2
  simp only [partitionsAvoidIccAndLargeEven_def, Nat.Partition.restricted, Finset.mem_filter,
    Finset.mem_univ, Finset.mem_Icc, true_and] at hp
  have hodds_even : odds.filter Even = 0 := by
    rw [Multiset.filter_eq_nil]
    intro x hx hev
    obtain ⟨hx_mem, hx_ne2⟩ := Multiset.mem_filter.mp hx
    have hnot_gt : ¬ (Even x ∧ 2 * 1 < x) := (hp x hx_mem).2
    have hpos_x : 1 ≤ x := p.1.parts_pos hx_mem
    obtain ⟨k, rfl⟩ := hev
    have hnot_lt : ¬ (2 * 1 < k + k) := fun hlt ↦ hnot_gt ⟨⟨k, rfl⟩, hlt⟩
    omega
  dsimp only [newParts]
  rw [Multiset.filter_add, hodds_even, add_zero]
  split_ifs with hc0
  · simp
  · calc (Multiset.filter Even {2 * c}).card
        ≤ ({2 * c} : Multiset ℕ).card := Multiset.card_le_card (Multiset.filter_le _ _)
      _ = 1 := Multiset.card_singleton _

private def ofAtMostOneEven {n : ℕ} (q : partitionsAtMostOneEven n) :
    partitionsAvoidIccAndLargeEven n 1 := by
  let evens := q.1.parts.filter Even
  let odds := q.1.parts.filter (¬ Even ·)
  let c := evens.sum / 2
  let newParts : Multiset ℕ := Multiset.replicate c 2 + odds
  have hpos : ∀ a ∈ newParts, 0 < a := by
    intro a ha
    simp only [newParts, Multiset.mem_add] at ha
    rcases ha with ha1 | ha2
    · rw [Multiset.mem_replicate] at ha1; omega
    · exact q.1.parts_pos (Multiset.mem_filter.mp ha2).1
  have hq := q.2
  simp only [partitionsAtMostOneEven, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  have heven_sum : 2 * c = evens.sum := by
    have hdiv : 2 ∣ evens.sum := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with h0 | h1
      · have he0 : evens = 0 := Multiset.card_eq_zero.mp h0
        simp [he0]
      · obtain ⟨e, he⟩ := Multiset.card_eq_one.mp h1
        have he_mem : e ∈ evens := by
          change e ∈ q.1.parts.filter Even
          rw [he]; exact Multiset.mem_singleton_self e
        have hev : Even e := (Multiset.mem_filter.mp he_mem).2
        have hsum_e : evens.sum = e := by
          change (q.1.parts.filter Even).sum = e
          rw [he, Multiset.sum_singleton]
        rw [hsum_e]
        rcases hev with ⟨r, rfl⟩
        exact ⟨r, (two_mul r).symm⟩
    exact Nat.mul_div_cancel' hdiv
  have hsum : newParts.sum = n := by
    have hq_sum : q.1.parts.sum = n := q.1.parts_sum
    have hsplit_sum : q.1.parts.sum = evens.sum + odds.sum := by
      dsimp only [evens, odds]
      rw [← Multiset.sum_add, Multiset.filter_add_not]
    dsimp only [newParts]
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_comm, heven_sum,
      ← hsplit_sum, hq_sum]
  let p := Nat.Partition.ofSums n newParts hsum
  have hp_parts : p.parts = newParts := by
    rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
    intro x hx; exact (hpos x hx).ne'
  refine ⟨p, ?_⟩
  simp only [partitionsAvoidIccAndLargeEven_def, Nat.Partition.restricted, Finset.mem_filter,
    Finset.mem_univ, Finset.mem_Icc, true_and, hp_parts]
  intro i hi
  refine ⟨by omega, ?_⟩
  simp only [newParts, Multiset.mem_add] at hi
  rcases hi with hi1 | hi2
  · rw [Multiset.mem_replicate] at hi1; omega
  · exact fun h ↦ (Multiset.mem_filter.mp hi2).2 h.1

/-- Explicit bijection between $\mathcal{H}_{n, 1}$ (partitions of $n$ with no even parts except
$2$) and partitions of $n$ with at most one even part. -/
def partitionsAvoidIccAndLargeEvenOneEquivAtMostOneEven (n : ℕ) :
    partitionsAvoidIccAndLargeEven n 1 ≃ partitionsAtMostOneEven n where
  toFun := toAtMostOneEven
  invFun := ofAtMostOneEven
  left_inv p := by
    ext1
    apply Nat.Partition.ext
    have hp := p.2
    simp only [partitionsAvoidIccAndLargeEven_def, Nat.Partition.restricted, Finset.mem_filter,
      Finset.mem_univ, Finset.mem_Icc, true_and] at hp
    have hodds_not_even : (p.1.parts.filter (· ≠ 2)).filter (¬ Even ·) =
        p.1.parts.filter (· ≠ 2) := by
      rw [Multiset.filter_eq_self]
      intro x hx hev
      obtain ⟨hx_mem, hx_ne2⟩ := Multiset.mem_filter.mp hx
      have hnot_gt : ¬ (Even x ∧ 2 * 1 < x) := (hp x hx_mem).2
      have hpos_x : 1 ≤ x := p.1.parts_pos hx_mem
      obtain ⟨k, rfl⟩ := hev
      have hnot_lt : ¬ (2 * 1 < k + k) := fun hlt ↦ hnot_gt ⟨⟨k, rfl⟩, hlt⟩
      omega
    have hodds_even : (p.1.parts.filter (· ≠ 2)).filter Even = 0 := by
      rw [Multiset.filter_eq_nil]
      intro x hx hev
      have hx_in : x ∈ (p.1.parts.filter (· ≠ 2)).filter (¬ Even ·) := by
        rw [hodds_not_even]; exact hx
      exact (Multiset.mem_filter.mp hx_in).2 hev
    set c := p.1.parts.count 2
    have hq_parts : (toAtMostOneEven p).1.parts =
        (if c = 0 then 0 else {2 * c}) + p.1.parts.filter (· ≠ 2) := by
      dsimp only [toAtMostOneEven, c]
      rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
      intro x hx
      simp only [Multiset.mem_add] at hx
      rcases hx with hx1 | hx2
      · split_ifs at hx1 with hc0
        · simp at hx1
        · simp only [Multiset.mem_singleton] at hx1; omega
      · exact (p.1.parts_pos (Multiset.mem_filter.mp hx2).1).ne'
    have hof_parts : (ofAtMostOneEven (toAtMostOneEven p)).1.parts =
        Multiset.replicate (((toAtMostOneEven p).1.parts.filter Even).sum / 2) 2 +
          (toAtMostOneEven p).1.parts.filter (¬ Even ·) := by
      dsimp only [ofAtMostOneEven]
      rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
      intro x hx
      simp only [Multiset.mem_add] at hx
      rcases hx with hx1 | hx2
      · rw [Multiset.mem_replicate] at hx1; omega
      · exact ((toAtMostOneEven p).1.parts_pos (Multiset.mem_filter.mp hx2).1).ne'
    rw [hof_parts, hq_parts]
    have hev_2c : Even (2 * c) := ⟨c, two_mul c⟩
    have hev_eq : ((if c = 0 then (0 : Multiset ℕ) else {2 * c}) +
        p.1.parts.filter (· ≠ 2)).filter Even =
        if c = 0 then 0 else {2 * c} := by
      rw [Multiset.filter_add, hodds_even, add_zero]
      split_ifs with hc0
      · simp
      · simp [hev_2c]
    have hnot_ev_eq : ((if c = 0 then (0 : Multiset ℕ) else {2 * c}) +
        p.1.parts.filter (· ≠ 2)).filter (¬ Even ·) =
        p.1.parts.filter (· ≠ 2) := by
      rw [Multiset.filter_add, hodds_not_even]
      split_ifs with hc0
      · simp
      · simp [hev_2c]
    rw [hev_eq, hnot_ev_eq]
    have hsum_div : ((if c = 0 then (0 : Multiset ℕ) else {2 * c})).sum / 2 = c := by
      split_ifs with hc0
      · simp [hc0]
      · simp
    have hfilt2 : Multiset.filter (Eq 2) p.1.parts = Multiset.filter (fun x ↦ x = 2) p.1.parts := by
      congr 1; ext x; exact eq_comm
    rw [hsum_div, ← Multiset.filter_eq, hfilt2]
    exact Multiset.filter_add_not (fun x : ℕ ↦ x = 2) p.1.parts
  right_inv q := by
    ext1
    apply Nat.Partition.ext
    have hq := q.2
    simp only [partitionsAtMostOneEven, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    set c := (q.1.parts.filter Even).sum / 2
    have hp_parts : (ofAtMostOneEven q).1.parts =
        Multiset.replicate c 2 + q.1.parts.filter (¬ Even ·) := by
      dsimp only [ofAtMostOneEven, c]
      rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
      intro x hx
      simp only [Multiset.mem_add] at hx
      rcases hx with hx1 | hx2
      · rw [Multiset.mem_replicate] at hx1; omega
      · exact (q.1.parts_pos (Multiset.mem_filter.mp hx2).1).ne'
    have hto_parts : (toAtMostOneEven (ofAtMostOneEven q)).1.parts =
        (if (ofAtMostOneEven q).1.parts.count 2 = 0 then 0
          else {2 * (ofAtMostOneEven q).1.parts.count 2}) +
          (ofAtMostOneEven q).1.parts.filter (· ≠ 2) := by
      dsimp only [toAtMostOneEven]
      rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
      intro x hx
      simp only [Multiset.mem_add] at hx
      rcases hx with hx1 | hx2
      · split_ifs at hx1 with hc0
        · simp at hx1
        · simp only [Multiset.mem_singleton] at hx1; omega
      · exact ((ofAtMostOneEven q).1.parts_pos (Multiset.mem_filter.mp hx2).1).ne'
    rw [hto_parts, hp_parts]
    have hev2 : Even 2 := ⟨1, rfl⟩
    have hnot2_eq : (Multiset.replicate c 2 + q.1.parts.filter (¬ Even ·)).filter (· ≠ 2) =
        q.1.parts.filter (¬ Even ·) := by
      have hrep0 : (Multiset.replicate c 2).filter (· ≠ 2) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro x hx; rw [Multiset.mem_replicate] at hx; omega
      rw [Multiset.filter_add, hrep0, zero_add, Multiset.filter_eq_self]
      intro x hx heq
      subst heq
      exact (Multiset.mem_filter.mp hx).2 hev2
    have hcnt2_eq : (Multiset.replicate c 2 + q.1.parts.filter (¬ Even ·)).count 2 = c := by
      have hnot_cnt : (q.1.parts.filter (¬ Even ·)).count 2 = 0 := by
        rw [Multiset.count_eq_zero]
        intro h
        obtain ⟨_, hnot⟩ := Multiset.mem_filter.mp h
        exact hnot hev2
      rw [Multiset.count_add, Multiset.count_replicate_self, hnot_cnt, add_zero]
    rw [hcnt2_eq, hnot2_eq]
    have hev_part : (if c = 0 then (0 : Multiset ℕ) else {2 * c}) = q.1.parts.filter Even := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with h0 | h1
      · have he0 : q.1.parts.filter Even = 0 := Multiset.card_eq_zero.mp h0
        have hc0 : c = 0 := by simp [c, he0]
        simp [hc0, he0]
      · obtain ⟨e, he⟩ := Multiset.card_eq_one.mp h1
        have he_mem : e ∈ q.1.parts.filter Even := by
          rw [he]; exact Multiset.mem_singleton_self e
        obtain ⟨he_in, hev⟩ := Multiset.mem_filter.mp he_mem
        have he_pos : 1 ≤ e := q.1.parts_pos he_in
        obtain ⟨k, rfl⟩ := hev
        have hc_eq : c = k := by simp [c, he]; omega
        have hc_ne : c ≠ 0 := by omega
        simp only [hc_ne, ite_false, he]
        congr 1
        omega
    rw [hev_part]
    exact Multiset.filter_add_not Even q.1.parts

/-- Unit-level specialization for $\mathcal{H}_{n, 1}$: for all $n \in \mathbb{N}$,
$|\mathcal{H}_{n, 1}|$ equals the number of partitions of $n$ containing at most one even part. -/
theorem card_partitionsAvoidIccAndLargeEven_one_eq_card_partitionsAtMostOneEven (n : ℕ) :
    (partitionsAvoidIccAndLargeEven n 1).card = (partitionsAtMostOneEven n).card := by
  simp only [← Fintype.card_coe]
  exact Fintype.card_congr (partitionsAvoidIccAndLargeEvenOneEquivAtMostOneEven n)

end Papers.arxiv_2311_01926
