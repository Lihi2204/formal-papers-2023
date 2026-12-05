module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Mircea Merca,
   "$6$-regular partitions: new combinatorial properties, congruences, and linear inequalities",
   arXiv:2302.01253 (v1), https://arxiv.org/abs/2302.01253. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01253.ParityAnalytic
public import TauCeti.Combinatorics.Enumerative.Partition.Basic

import PaperLib.Combinatorics.Partition.PartMultiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Parity Identities Connecting $Q_2(n)$ and $6$-Regular Partitions

This module formalizes, in Lean with standard axioms, the bijective and involutive combinatorial
proof of the signed length-parity identity $(-1)^n Q_2(n) = b_{6,e}(n) - b_{6,o}(n)$, its modulo-$2$
parity corollary, and the even-part parity refinement $Q_2(n) = b_{6,ee}(n) - b_{6,eo}(n)$ for
$6$-regular partitions in Cristina Ballantine and Mircea Merca, "$6$-regular partitions: new
combinatorial properties, congruences, and linear inequalities" (`arXiv:2302.01253v1`).

## Main declarations

- **Sign-reversing involution $\varphi$ on $\mathcal{B}'_6(n)$**: `IsB6Prime`, `b6PrimePartitions`,
  `q2PrimePartitions`, `disjoint_b6PrimePartitions_q2PrimePartitions`,
  `b6PrimePartitions_union_q2PrimePartitions`, `maxEvenPart`, `maxRepPart`, `b6PrimeInvolution`,
  `b6PrimeInvolution_parts`, `involutive_b6PrimeInvolution`, `b6PrimeInvolution_ne_self`,
  `even_card_parts_b6PrimeInvolution_iff`, `even_card_even_parts_b6PrimeInvolution_iff`,
  `card_b6PrimePartitions_even_eq_odd`, `b6e_sub_b6o_eq_neg_one_pow_mul_card_q2PrimePartitions`,
  `b6ee_sub_b6eo_eq_card_q2PrimePartitions`.
- **Explicit bijection $\psi : \mathcal{Q}'_2(n) \simeq \mathcal{Q}_2(n)$**: `q2PrimeEquiv`,
  `filter_odd_q2PrimeEquiv_parts`, `card_q2PrimePartitions_eq_q2`.
- **Main parity theorems, corollaries, and concrete witnesses**:
  `neg_one_pow_mul_q2_eq_b6e_sub_b6o`, `q2_mod_two_eq_b6_mod_two`, `even_q2_iff_even_b6`,
  `q2_eq_b6ee_sub_b6eo`, `b6eo_le_b6ee`, `q2_eq_b6ee_tsub_b6eo`, `b6PrimeInvolution_four_witness`,
  `q2PrimeEquiv_nine_witness`.

## Source correspondence

Source file: `main.tex` (`arXiv:2302.01253v1`):

- Lines 273–281 (`\label{Th:1}` and Corollary 1.4): `neg_one_pow_mul_q2_eq_b6e_sub_b6o`,
  `q2_mod_two_eq_b6_mod_two`, `even_q2_iff_even_b6`.
- Lines 591–618 (`\label{S2}`, Section 3.2 combinatorial proof): `IsB6Prime`, `isB6Prime_def`,
  `instDecidablePredIsB6Prime`, `b6PrimePartitions`, `b6PrimePartitions_def`,
  `mem_b6PrimePartitions`, `q2PrimePartitions`, `q2PrimePartitions_def`, `mem_q2PrimePartitions`,
  `disjoint_b6PrimePartitions_q2PrimePartitions`, `b6PrimePartitions_union_q2PrimePartitions`,
  `maxEvenPart`, `maxEvenPart_def`, `maxRepPart`, `maxRepPart_def`, `b6PrimeInvolution`,
  `b6PrimeInvolution_parts`, `involutive_b6PrimeInvolution`, `b6PrimeInvolution_ne_self`,
  `even_card_parts_b6PrimeInvolution_iff`, `card_b6PrimePartitions_even_eq_odd`,
  `b6e_sub_b6o_eq_neg_one_pow_mul_card_q2PrimePartitions`, `q2PrimeEquiv`,
  `filter_odd_q2PrimeEquiv_parts`, `card_q2PrimePartitions_eq_q2`, `b6PrimeInvolution_four_witness`,
  `q2PrimeEquiv_nine_witness`.
- Lines 620–623 (Remark 4 and Corollary 3.1): `even_card_even_parts_b6PrimeInvolution_iff`,
  `b6ee_sub_b6eo_eq_card_q2PrimePartitions`, `q2_eq_b6ee_sub_b6eo`, `b6eo_le_b6ee`,
  `q2_eq_b6ee_tsub_b6eo`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2302_01253

/-! ### 1. Sign-Reversing Involution $\varphi$ on $\mathcal{B}'_6(n)$ -/

/-- Predicate characterizing partitions in $\mathcal{B}'_6(n)$ among $6$-regular partitions. -/
def IsB6Prime {n : ℕ} (p : n.Partition) : Prop :=
  (∃ a ∈ p.parts, Even a) ∨ ∃ a ∈ p.parts, 2 ≤ p.parts.count a ∧ a % 6 ≠ 3

/-- Definitional unfolding of `IsB6Prime`. -/
theorem isB6Prime_def {n : ℕ} (p : n.Partition) :
    IsB6Prime p ↔
      (∃ a ∈ p.parts, Even a) ∨ ∃ a ∈ p.parts, 2 ≤ p.parts.count a ∧ a % 6 ≠ 3 := by rfl

/-- Decidability of `IsB6Prime`. -/
instance instDecidablePredIsB6Prime (n : ℕ) : DecidablePred (IsB6Prime (n := n)) :=
  fun p ↦ decidable_of_iff
    ((∃ a ∈ p.parts.toFinset, Even a) ∨
      ∃ a ∈ p.parts.toFinset, 2 ≤ p.parts.count a ∧ a % 6 ≠ 3)
    (by simp [isB6Prime_def])

/-- The subset $\mathcal{B}'_6(n)$ of $6$-regular partitions of $n$ having at least one even part
or at least one repeated part not congruent to $3 \pmod{6}$. -/
def b6PrimePartitions (n : ℕ) : Finset n.Partition :=
  (regularPartitions 6 n).filter IsB6Prime

/-- Definitional unfolding of `b6PrimePartitions`. -/
theorem b6PrimePartitions_def (n : ℕ) :
    b6PrimePartitions n = (regularPartitions 6 n).filter IsB6Prime := by rfl

/-- Membership characterization for `b6PrimePartitions n`. -/
@[simp] theorem mem_b6PrimePartitions {n : ℕ} {p : n.Partition} :
    p ∈ b6PrimePartitions n ↔
      (∀ m ∈ p.parts, ¬ 6 ∣ m) ∧
        ((∃ a ∈ p.parts, Even a) ∨ ∃ a ∈ p.parts, 2 ≤ p.parts.count a ∧ a % 6 ≠ 3) := by
  simp [b6PrimePartitions_def, isB6Prime_def]

/-- The complementary subset $\mathcal{Q}'_2(n)$ of $6$-regular partitions of $n$ into odd parts in
which only parts congruent to $3 \pmod{6}$ may repeat. -/
def q2PrimePartitions (n : ℕ) : Finset n.Partition :=
  (regularPartitions 6 n).filter fun p ↦
    (∀ a ∈ p.parts, Odd a) ∧ ∀ a ∈ p.parts, 2 ≤ p.parts.count a → a % 6 = 3

/-- Definitional unfolding of `q2PrimePartitions`. -/
theorem q2PrimePartitions_def (n : ℕ) :
    q2PrimePartitions n =
      (regularPartitions 6 n).filter fun p ↦
        (∀ a ∈ p.parts, Odd a) ∧ ∀ a ∈ p.parts, 2 ≤ p.parts.count a → a % 6 = 3 := by rfl

/-- Membership characterization for `q2PrimePartitions n`. -/
@[simp] theorem mem_q2PrimePartitions {n : ℕ} {p : n.Partition} :
    p ∈ q2PrimePartitions n ↔
      (∀ m ∈ p.parts, ¬ 6 ∣ m) ∧ (∀ a ∈ p.parts, Odd a) ∧
        ∀ a ∈ p.parts, 2 ≤ p.parts.count a → a % 6 = 3 := by
  simp [q2PrimePartitions_def]

/-- $\mathcal{B}'_6(n)$ and $\mathcal{Q}'_2(n)$ are disjoint. -/
theorem disjoint_b6PrimePartitions_q2PrimePartitions (n : ℕ) :
    Disjoint (b6PrimePartitions n) (q2PrimePartitions n) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨_, hcase⟩ := mem_b6PrimePartitions.mp hp
  obtain ⟨_, hodd, hrep⟩ := mem_q2PrimePartitions.mp hq
  rcases hcase with ⟨a, ha, hev⟩ | ⟨a, ha, h2, hne3⟩
  · exact (Nat.not_even_iff_odd.mpr (hodd a ha)) hev
  · exact hne3 (hrep a ha h2)

/-- $\mathcal{B}'_6(n)$ and $\mathcal{Q}'_2(n)$ partition $\mathcal{B}_6(n)$. -/
theorem b6PrimePartitions_union_q2PrimePartitions (n : ℕ) :
    b6PrimePartitions n ∪ q2PrimePartitions n = regularPartitions 6 n := by
  ext p
  simp only [Finset.mem_union, mem_b6PrimePartitions, mem_q2PrimePartitions, mem_regularPartitions]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hreg ↦ ?_⟩
  by_cases he : ∃ a ∈ p.parts, Even a
  · exact Or.inl ⟨hreg, Or.inl he⟩
  · by_cases hr : ∃ a ∈ p.parts, 2 ≤ p.parts.count a ∧ a % 6 ≠ 3
    · exact Or.inl ⟨hreg, Or.inr hr⟩
    · refine Or.inr ⟨hreg, fun a ha ↦ Nat.not_even_iff_odd.mp fun hev ↦ he ⟨a, ha, hev⟩,
        fun a ha h2 ↦ by by_contra hne3; exact hr ⟨a, ha, h2, hne3⟩⟩

private def evenSupport (s : Multiset ℕ) : Finset ℕ := s.toFinset.filter Even

private def repSupport (s : Multiset ℕ) : Finset ℕ :=
  s.toFinset.filter fun a ↦ 2 ≤ s.count a ∧ a % 6 ≠ 3

/-- Largest even element of a multiset `s` of natural numbers, or `0` if none exists. -/
def maxEvenPart (s : Multiset ℕ) : ℕ := (evenSupport s).sup id

/-- Definitional characterization of `maxEvenPart`. -/
theorem maxEvenPart_def (s : Multiset ℕ) :
    maxEvenPart s = (s.toFinset.filter Even).sup id := by rfl

/-- Largest element of `s` occurring at least twice and not congruent to $3 \pmod{6}$, or `0` if
none exists. -/
def maxRepPart (s : Multiset ℕ) : ℕ := (repSupport s).sup id

/-- Definitional characterization of `maxRepPart`. -/
theorem maxRepPart_def (s : Multiset ℕ) :
    maxRepPart s = (s.toFinset.filter fun a ↦ 2 ≤ s.count a ∧ a % 6 ≠ 3).sup id := by rfl

private lemma le_maxEvenPart {s : Multiset ℕ} {a : ℕ} (ha : a ∈ s) (he : Even a) :
    a ≤ maxEvenPart s :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ha, he⟩)

private lemma le_maxRepPart {s : Multiset ℕ} {a : ℕ} (hc : 2 ≤ s.count a) (h3 : a % 6 ≠ 3) :
    a ≤ maxRepPart s := by
  have ha : a ∈ s.toFinset := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨ha, hc, h3⟩)

private lemma maxEvenPart_mem_of_pos {s : Multiset ℕ} (h : 0 < maxEvenPart s) :
    maxEvenPart s ∈ s ∧ Even (maxEvenPart s) := by
  have hne : (evenSupport s).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro hempty; simp [maxEvenPart, hempty] at h
  obtain ⟨x, hx, hsup⟩ := Finset.exists_mem_eq_sup (evenSupport s) hne id
  have hmem : maxEvenPart s ∈ evenSupport s := by
    change (evenSupport s).sup id ∈ evenSupport s
    rwa [hsup]
  obtain ⟨hs, hev⟩ := Finset.mem_filter.mp hmem
  exact ⟨Multiset.mem_toFinset.mp hs, hev⟩

private lemma maxRepPart_mem_of_pos {s : Multiset ℕ} (h : 0 < maxRepPart s) :
    maxRepPart s ∈ s ∧ 2 ≤ s.count (maxRepPart s) ∧ maxRepPart s % 6 ≠ 3 := by
  have hne : (repSupport s).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro hempty; simp [maxRepPart, hempty] at h
  obtain ⟨x, hx, hsup⟩ := Finset.exists_mem_eq_sup (repSupport s) hne id
  have hmem : maxRepPart s ∈ repSupport s := by
    change (repSupport s).sup id ∈ repSupport s
    rwa [hsup]
  obtain ⟨hs, hc, h3⟩ := Finset.mem_filter.mp hmem
  exact ⟨Multiset.mem_toFinset.mp hs, hc, h3⟩

private lemma maxEvenPart_pos_or_maxRepPart_pos {n : ℕ} {p : n.Partition}
    (hp : p ∈ b6PrimePartitions n) :
    0 < maxEvenPart p.parts ∨ 0 < maxRepPart p.parts := by
  rcases (mem_b6PrimePartitions.mp hp).2 with ⟨a, ha, hev⟩ | ⟨a, ha, hc, h3⟩
  · exact Or.inl (lt_of_lt_of_le (p.parts_pos ha) (le_maxEvenPart ha hev))
  · exact Or.inr (lt_of_lt_of_le (p.parts_pos ha) (le_maxRepPart hc h3))

private def stepMultiset (s : Multiset ℕ) : Multiset ℕ :=
  if maxEvenPart s < 2 * maxRepPart s then
    s - Multiset.replicate 2 (maxRepPart s) + {2 * maxRepPart s}
  else
    s - {maxEvenPart s} + Multiset.replicate 2 (maxEvenPart s / 2)

private lemma stepMultiset_add_eq_case1 {s : Multiset ℕ} (hlt : maxEvenPart s < 2 * maxRepPart s) :
    stepMultiset s + Multiset.replicate 2 (maxRepPart s) = s + {2 * maxRepPart s} := by
  have hr0 : 0 < maxRepPart s := by omega
  have hle : Multiset.replicate 2 (maxRepPart s) ≤ s :=
    Multiset.le_count_iff_replicate_le.mp (maxRepPart_mem_of_pos hr0).2.1
  rw [stepMultiset, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, add_right_comm,
    Multiset.sub_add_cancel hle]

private lemma stepMultiset_add_eq_case2 {s : Multiset ℕ}
    (hpos : 0 < maxEvenPart s ∨ 0 < maxRepPart s) (hge : ¬ maxEvenPart s < 2 * maxRepPart s) :
    stepMultiset s + {maxEvenPart s} = s + Multiset.replicate 2 (maxEvenPart s / 2) := by
  have he0 : 0 < maxEvenPart s := by omega
  have hle : ({maxEvenPart s} : Multiset ℕ) ≤ s :=
    Multiset.singleton_le.mpr (maxEvenPart_mem_of_pos he0).1
  rw [stepMultiset, ite_eq_right_iff.mpr fun h ↦ absurd h hge, add_right_comm,
    Multiset.sub_add_cancel hle]

private lemma stepMultiset_props {s : Multiset ℕ} (hs_pos : ∀ a ∈ s, 0 < a)
    (hs_reg : ∀ a ∈ s, ¬ 6 ∣ a) (hpos : 0 < maxEvenPart s ∨ 0 < maxRepPart s) :
    (∀ a ∈ stepMultiset s, 0 < a) ∧ (stepMultiset s).sum = s.sum ∧
      (∀ a ∈ stepMultiset s, ¬ 6 ∣ a) ∧
      (0 < maxEvenPart (stepMultiset s) ∨ 0 < maxRepPart (stepMultiset s)) := by
  by_cases hlt : maxEvenPart s < 2 * maxRepPart s
  · have hr0 : 0 < maxRepPart s := by omega
    obtain ⟨hrs, _, hr3⟩ := maxRepPart_mem_of_pos hr0
    have hr6 : ¬ 6 ∣ maxRepPart s := hs_reg _ hrs
    have h2r6 : ¬ 6 ∣ (2 * maxRepPart s) := by rw [Nat.dvd_iff_mod_eq_zero] at hr6 ⊢; omega
    have hsum := congrArg Multiset.sum (stepMultiset_add_eq_case1 hlt)
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Multiset.sum_singleton]
      at hsum
    have hsum_eq : (stepMultiset s).sum = s.sum := by omega
    refine ⟨?_, hsum_eq, ?_, ?_⟩
    · rw [stepMultiset, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      intro a ha; rcases Multiset.mem_add.mp ha with ha1 | ha2
      · exact hs_pos a (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha1)
      · rw [Multiset.mem_singleton.mp ha2]; omega
    · rw [stepMultiset, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      intro a ha; rcases Multiset.mem_add.mp ha with ha1 | ha2
      · exact hs_reg a (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha1)
      · rwa [Multiset.mem_singleton.mp ha2]
    · have h2r0 : 0 < 2 * maxRepPart s := by omega
      refine Or.inl (lt_of_lt_of_le h2r0 ?_)
      refine le_maxEvenPart ?_ (even_two_mul _)
      rw [stepMultiset, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
  · have he0 : 0 < maxEvenPart s := by omega
    obtain ⟨hes, hev⟩ := maxEvenPart_mem_of_pos he0
    have he6 : ¬ 6 ∣ maxEvenPart s := hs_reg _ hes
    obtain ⟨h, hh⟩ := hev
    have hdiv : maxEvenPart s / 2 = h := by omega
    have hh0 : 0 < h := by omega
    have hh6 : ¬ 6 ∣ h := by rw [Nat.dvd_iff_mod_eq_zero] at he6 ⊢; omega
    have hh3 : h % 6 ≠ 3 := by rw [Nat.dvd_iff_mod_eq_zero] at he6; omega
    have hsum := congrArg Multiset.sum (stepMultiset_add_eq_case2 hpos hlt)
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Multiset.sum_singleton, hdiv]
      at hsum
    have hsum_eq : (stepMultiset s).sum = s.sum := by omega
    refine ⟨?_, hsum_eq, ?_, ?_⟩
    · rw [stepMultiset, ite_eq_right_iff.mpr fun h' ↦ absurd h' hlt]
      intro a ha; rcases Multiset.mem_add.mp ha with ha1 | ha2
      · exact hs_pos a (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha1)
      · rw [(Multiset.mem_replicate.mp ha2).2, hdiv]; exact hh0
    · rw [stepMultiset, ite_eq_right_iff.mpr fun h' ↦ absurd h' hlt]
      intro a ha; rcases Multiset.mem_add.mp ha with ha1 | ha2
      · exact hs_reg a (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha1)
      · rwa [(Multiset.mem_replicate.mp ha2).2, hdiv]
    · refine Or.inr (lt_of_lt_of_le hh0 (le_maxRepPart ?_ hh3))
      rw [stepMultiset, ite_eq_right_iff.mpr fun h' ↦ absurd h' hlt, hdiv, Multiset.count_add,
        Multiset.count_replicate_self]; omega

private lemma stepMultiset_involutive {s : Multiset ℕ} (hs_pos : ∀ a ∈ s, 0 < a)
    (hs_reg : ∀ a ∈ s, ¬ 6 ∣ a) (hpos : 0 < maxEvenPart s ∨ 0 < maxRepPart s) :
    stepMultiset (stepMultiset s) = s := by
  set t := stepMultiset s
  by_cases hlt : maxEvenPart s < 2 * maxRepPart s
  · set r := maxRepPart s
    have hr0 : 0 < r := by omega
    have hadd : t + Multiset.replicate 2 r = s + {2 * r} := stepMultiset_add_eq_case1 hlt
    have hcnt : ∀ x, t.count x + (if r = x then 2 else 0) =
        s.count x + ({2 * r} : Multiset ℕ).count x := fun x ↦ by
      have hc := congrArg (Multiset.count x) hadd
      rwa [Multiset.count_add, Multiset.count_add, Multiset.count_replicate] at hc
    have hs2r : s.count (2 * r) = 0 :=
      Multiset.count_eq_zero.mpr fun hmem ↦ not_lt_of_ge (le_maxEvenPart hmem (even_two_mul r)) hlt
    have ht2r : t.count (2 * r) = 1 := by
      have hc := hcnt (2 * r)
      have hne : r ≠ 2 * r := by omega
      simp only [hne, ↓reduceIte, hs2r, Multiset.count_singleton_self] at hc; omega
    have hmaxE : maxEvenPart t = 2 * r := by
      refine le_antisymm ?_
        (le_maxEvenPart (Multiset.count_pos.mp (by omega : 0 < t.count (2 * r))) (even_two_mul r))
      rw [maxEvenPart, Finset.sup_le_iff]; intro a ha
      obtain ⟨hat, haev⟩ := Finset.mem_filter.mp ha
      rw [Multiset.mem_toFinset, ← Multiset.count_pos] at hat
      change a ≤ 2 * r
      by_cases ha2r : a = 2 * r
      · exact ha2r.le
      · have hca := hcnt a
        rw [Multiset.count_singleton, ite_eq_right_iff.mpr fun h ↦ absurd h ha2r] at hca
        split_ifs at hca with hrar
        · omega
        · exact (le_maxEvenPart (Multiset.count_pos.mp (by omega)) haev).trans hlt.le
    have hmaxR : maxRepPart t ≤ r := by
      rw [maxRepPart, Finset.sup_le_iff]; intro a ha
      obtain ⟨_, hac, ha3⟩ := Finset.mem_filter.mp ha
      change a ≤ r
      have ha2r : a ≠ 2 * r := fun heq ↦ by subst heq; omega
      have hca := hcnt a
      rw [Multiset.count_singleton, ite_eq_right_iff.mpr fun h ↦ absurd h ha2r] at hca
      split_ifs at hca with hrar
      · omega
      · exact le_maxRepPart (by omega : 2 ≤ s.count a) ha3
    have hge' : ¬ maxEvenPart t < 2 * maxRepPart t := by omega
    have ht_pos := (stepMultiset_props hs_pos hs_reg hpos).2.2.2
    have hadd2 := stepMultiset_add_eq_case2 ht_pos hge'
    rw [hmaxE, Nat.mul_div_right r (by decide)] at hadd2
    exact add_right_cancel (hadd2.trans hadd)
  · set e := maxEvenPart s
    have he0 : 0 < e := by omega
    obtain ⟨hes, hev⟩ := maxEvenPart_mem_of_pos he0
    have he6 : ¬ 6 ∣ e := hs_reg e hes
    obtain ⟨h, hh⟩ := hev
    have hdiv : e / 2 = h := by omega
    have hh0 : 0 < h := by omega
    have hh3 : h % 6 ≠ 3 := by rw [Nat.dvd_iff_mod_eq_zero] at he6; omega
    have hse : s.count e = 1 := by
      have h1 : 1 ≤ s.count e := Multiset.one_le_count_iff_mem.mpr hes
      by_contra hne1
      have her : e ≤ maxRepPart s := le_maxRepPart (by omega) (by omega)
      omega
    have hadd : t + {e} = s + Multiset.replicate 2 h := by
      have ha2 := stepMultiset_add_eq_case2 hpos hlt
      rwa [hdiv] at ha2
    have hcnt : ∀ x, t.count x + ({e} : Multiset ℕ).count x =
        s.count x + (if h = x then 2 else 0) := fun x ↦ by
      have hc := congrArg (Multiset.count x) hadd
      rwa [Multiset.count_add, Multiset.count_add, Multiset.count_replicate] at hc
    have hte : t.count e = 0 := by
      have hc := hcnt e
      have hne : h ≠ e := by omega
      simp only [Multiset.count_singleton_self, hse, hne, ↓reduceIte] at hc; omega
    have hth : 2 ≤ t.count h := by
      have hc := hcnt h
      have hne : h ≠ e := by omega
      simp only [Multiset.count_singleton, hne, ↓reduceIte] at hc; omega
    have hmaxR : maxRepPart t = h := by
      refine le_antisymm ?_ (le_maxRepPart hth hh3)
      rw [maxRepPart, Finset.sup_le_iff]; intro a ha
      obtain ⟨_, hac, ha3⟩ := Finset.mem_filter.mp ha
      change a ≤ h
      by_cases hah : a = h
      · exact hah.le
      · have hae : a ≠ e := fun heq ↦ by subst heq; omega
        have hca := hcnt a
        simp only [Multiset.count_singleton, hae, Ne.symm hah, ↓reduceIte] at hca
        have har : a ≤ maxRepPart s := le_maxRepPart (by omega : 2 ≤ s.count a) ha3
        omega
    have hmaxE : maxEvenPart t < 2 * h := by
      rcases (evenSupport t).eq_empty_or_nonempty with hemp | hne
      · simp [maxEvenPart, hemp]; omega
      · have hm := maxEvenPart_mem_of_pos (s := t) (by
          obtain ⟨x, hx⟩ := hne
          have hxt := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1
          exact lt_of_lt_of_le ((stepMultiset_props hs_pos hs_reg hpos).1 x hxt)
            (Finset.le_sup (f := id) hx))
        have hne_e : maxEvenPart t ≠ e := fun heq ↦ by
          have hc : 0 < t.count e := heq ▸ Multiset.count_pos.mpr hm.1; omega
        by_cases hmh : maxEvenPart t = h
        · omega
        · have hcm := hcnt (maxEvenPart t)
          simp only [Multiset.count_singleton, hne_e, Ne.symm hmh, ↓reduceIte] at hcm
          have hms : maxEvenPart t ∈ s :=
            Multiset.count_pos.mp (by have := Multiset.count_pos.mpr hm.1; omega)
          have hle_e : maxEvenPart t ≤ e := le_maxEvenPart hms hm.2
          omega
    have hlt' : maxEvenPart t < 2 * maxRepPart t := by rwa [hmaxR]
    have hadd2 := stepMultiset_add_eq_case1 hlt'
    have h2h : 2 * h = e := by omega
    rw [hmaxR, h2h] at hadd2
    exact add_right_cancel (hadd2.trans hadd)

/-- The sign-reversing involution $\varphi$ on $\mathcal{B}'_6(n)$, replacing two copies of the
largest repeated part $r \not\equiv 3 \pmod{6}$ by $2r$ when $2r > e$, and replacing the largest
even part $e$ by two copies of $e / 2$ when $2r \le e$. -/
def b6PrimeInvolution (n : ℕ) (p : {p : n.Partition // p ∈ b6PrimePartitions n}) :
    {p : n.Partition // p ∈ b6PrimePartitions n} := by
  have hp_reg := (mem_b6PrimePartitions.mp p.2).1
  have hp_pos := maxEvenPart_pos_or_maxRepPart_pos p.2
  obtain ⟨hpos', hsum', hreg', hprime'⟩ :=
    stepMultiset_props (fun _ ha ↦ p.1.parts_pos ha) hp_reg hp_pos
  refine ⟨⟨stepMultiset p.1.parts, fun ha ↦ hpos' _ ha, hsum'.trans p.1.parts_sum⟩, ?_⟩
  rw [mem_b6PrimePartitions]
  refine ⟨hreg', ?_⟩
  rcases hprime' with he | hr
  · obtain ⟨hm, hev⟩ := maxEvenPart_mem_of_pos he; exact Or.inl ⟨_, hm, hev⟩
  · obtain ⟨hm, hc, h3⟩ := maxRepPart_mem_of_pos hr; exact Or.inr ⟨_, hm, hc, h3⟩

private lemma b6PrimeInvolution_parts_eq (n : ℕ)
    (p : {p : n.Partition // p ∈ b6PrimePartitions n}) :
    (b6PrimeInvolution n p).1.parts = stepMultiset p.1.parts := rfl

/-- Explicit part-multiset formula for `b6PrimeInvolution n p`. -/
theorem b6PrimeInvolution_parts (n : ℕ) (p : {p : n.Partition // p ∈ b6PrimePartitions n}) :
    (b6PrimeInvolution n p).1.parts =
      if maxEvenPart p.1.parts < 2 * maxRepPart p.1.parts then
        p.1.parts - Multiset.replicate 2 (maxRepPart p.1.parts) + {2 * maxRepPart p.1.parts}
      else
        p.1.parts - {maxEvenPart p.1.parts} +
          Multiset.replicate 2 (maxEvenPart p.1.parts / 2) := by
  rfl

/-- `b6PrimeInvolution n` is an involution on $\mathcal{B}'_6(n)$. -/
theorem involutive_b6PrimeInvolution (n : ℕ) : Function.Involutive (b6PrimeInvolution n) := by
  intro p; apply Subtype.ext; apply Nat.Partition.ext
  exact stepMultiset_involutive (fun _ ha ↦ p.1.parts_pos ha)
    (mem_b6PrimePartitions.mp p.2).1 (maxEvenPart_pos_or_maxRepPart_pos p.2)

/-- `b6PrimeInvolution n` reverses the parity of the total number of parts $\ell(\lambda)$. -/
theorem even_card_parts_b6PrimeInvolution_iff (n : ℕ)
    (p : {p : n.Partition // p ∈ b6PrimePartitions n}) :
    Even (b6PrimeInvolution n p).1.parts.card ↔ ¬ Even p.1.parts.card := by
  rw [b6PrimeInvolution_parts_eq]
  have hp_pos := maxEvenPart_pos_or_maxRepPart_pos p.2
  rw [Nat.even_iff, Nat.even_iff]
  by_cases hlt : maxEvenPart p.1.parts < 2 * maxRepPart p.1.parts
  · have hc := congrArg Multiset.card (stepMultiset_add_eq_case1 hlt)
    simp only [Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton] at hc; omega
  · have hc := congrArg Multiset.card (stepMultiset_add_eq_case2 hp_pos hlt)
    simp only [Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton] at hc; omega

/-- `b6PrimeInvolution n` has no fixed points. -/
theorem b6PrimeInvolution_ne_self (n : ℕ) (p : {p : n.Partition // p ∈ b6PrimePartitions n}) :
    b6PrimeInvolution n p ≠ p := by
  intro heq
  have hiff := even_card_parts_b6PrimeInvolution_iff n p
  rw [heq] at hiff
  by_cases h : Even p.1.parts.card <;> [exact hiff.mp h h; exact h (hiff.mpr h)]

private lemma card_filter_even_replicate_two (a : ℕ) :
    ((Multiset.replicate 2 a).filter Even).card % 2 = 0 := by
  have hrep : Multiset.replicate 2 a = {a} + {a} := rfl
  rw [hrep, Multiset.filter_add, Multiset.card_add]; omega

/-- `b6PrimeInvolution n` reverses the parity of the number of even parts of $\lambda$. -/
theorem even_card_even_parts_b6PrimeInvolution_iff (n : ℕ)
    (p : {p : n.Partition // p ∈ b6PrimePartitions n}) :
    Even ((b6PrimeInvolution n p).1.parts.filter Even).card ↔
      ¬ Even (p.1.parts.filter Even).card := by
  rw [b6PrimeInvolution_parts_eq]
  have hp_pos := maxEvenPart_pos_or_maxRepPart_pos p.2
  rw [Nat.even_iff, Nat.even_iff]
  by_cases hlt : maxEvenPart p.1.parts < 2 * maxRepPart p.1.parts
  · have hc := congrArg (fun m : Multiset ℕ ↦ (m.filter Even).card)
      (stepMultiset_add_eq_case1 hlt)
    simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton,
      even_two_mul, ↓reduceIte, Multiset.card_singleton] at hc
    have hr := card_filter_even_replicate_two (maxRepPart p.1.parts)
    omega
  · have he0 : 0 < maxEvenPart p.1.parts := by omega
    have hev := (maxEvenPart_mem_of_pos he0).2
    have hc := congrArg (fun m : Multiset ℕ ↦ (m.filter Even).card)
      (stepMultiset_add_eq_case2 hp_pos hlt)
    simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton,
      hev, ↓reduceIte, Multiset.card_singleton] at hc
    have hr := card_filter_even_replicate_two (maxEvenPart p.1.parts / 2)
    omega

/-- Equinumerosity $|\mathcal{B}'_{6,e}(n)| = |\mathcal{B}'_{6,o}(n)|$ induced by the length-parity
reversing involution $\varphi$. -/
theorem card_b6PrimePartitions_even_eq_odd (n : ℕ) :
    #((b6PrimePartitions n).filter fun p ↦ Even p.parts.card) =
      #((b6PrimePartitions n).filter fun p ↦ Odd p.parts.card) := by
  refine Finset.card_bij (fun p hp ↦ (b6PrimeInvolution n ⟨p, (Finset.mem_filter.mp hp).1⟩).1)
    ?_ ?_ ?_
  · intro p hp
    obtain ⟨hmem, hev⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨(b6PrimeInvolution n ⟨p, hmem⟩).2, ?_⟩
    rw [← Nat.not_even_iff_odd]
    exact fun hev' ↦ ((even_card_parts_b6PrimeInvolution_iff n ⟨p, hmem⟩).mp hev') hev
  · intro p₁ hp₁ p₂ hp₂ heq
    exact congrArg Subtype.val ((involutive_b6PrimeInvolution n).injective (Subtype.ext heq))
  · intro q hq
    obtain ⟨hmem, hodd⟩ := Finset.mem_filter.mp hq
    refine ⟨(b6PrimeInvolution n ⟨q, hmem⟩).1,
      Finset.mem_filter.mpr ⟨(b6PrimeInvolution n ⟨q, hmem⟩).2,
        (even_card_parts_b6PrimeInvolution_iff n ⟨q, hmem⟩).mpr (Nat.not_even_iff_odd.mpr hodd)⟩,
      congrArg Subtype.val (involutive_b6PrimeInvolution n ⟨q, hmem⟩)⟩

private def extendB6Involution (n : ℕ) (p : n.Partition) : n.Partition :=
  if hp : p ∈ b6PrimePartitions n then (b6PrimeInvolution n ⟨p, hp⟩).1 else p

private lemma extendB6Involution_of_mem {n : ℕ} {p : n.Partition} (hp : p ∈ b6PrimePartitions n) :
    extendB6Involution n p = (b6PrimeInvolution n ⟨p, hp⟩).1 := by
  simp [extendB6Involution, hp]

private lemma extendB6Involution_of_notMem {n : ℕ} {p : n.Partition}
    (hp : p ∉ b6PrimePartitions n) : extendB6Involution n p = p := by
  simp [extendB6Involution, hp]

private lemma sum_mod_two_of_forall_odd {s : Multiset ℕ} (hs : ∀ x ∈ s, Odd x) :
    s.sum % 2 = s.card % 2 := by
  induction s using Multiset.induction with
  | empty => rfl
  | cons a s ih =>
    have ha := Nat.odd_iff.mp (hs a (Multiset.mem_cons_self a s))
    have hs' := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.sum_cons, Multiset.card_cons]; omega

/-- Combinatorial cancellation $b_{6,e}(n) - b_{6,o}(n) = (-1)^n |\mathcal{Q}'_2(n)|$ via the
fixed-point-free sign-reversing involution on $\mathcal{B}'_6(n)$. -/
theorem b6e_sub_b6o_eq_neg_one_pow_mul_card_q2PrimePartitions (n : ℕ) :
    (b6e n : ℤ) - (b6o n : ℤ) = (-1 : ℤ) ^ n * (#(q2PrimePartitions n) : ℤ) := by
  rw [← sum_neg_one_pow_card_parts_regularPartitions n,
    ← b6PrimePartitions_union_q2PrimePartitions n,
    Finset.sum_union (disjoint_b6PrimePartitions_q2PrimePartitions n)]
  have hzero : ∑ p ∈ b6PrimePartitions n, (-1 : ℤ) ^ p.parts.card = 0 := by
    refine Finset.sum_eq_zero_of_fixedPointFree_signReversing
      (b6PrimePartitions n) (fun p ↦ (-1 : ℤ) ^ p.parts.card) (extendB6Involution n)
      (fun p hp ↦ by rw [extendB6Involution_of_mem hp]; exact (b6PrimeInvolution n ⟨p, hp⟩).2)
      (fun p hp ↦ by
        rw [extendB6Involution_of_mem hp,
          extendB6Involution_of_mem (b6PrimeInvolution n ⟨p, hp⟩).2]
        exact congrArg Subtype.val (involutive_b6PrimeInvolution n ⟨p, hp⟩))
      (fun p hp heq ↦ by
        rw [extendB6Involution_of_mem hp] at heq
        exact b6PrimeInvolution_ne_self n ⟨p, hp⟩ (Subtype.ext heq))
      (fun p hp ↦ ?_)
    rw [extendB6Involution_of_mem hp]
    have hiff := even_card_parts_b6PrimeInvolution_iff n ⟨p, hp⟩
    by_cases hev : Even p.parts.card
    · rw [hev.neg_one_pow,
        (Nat.not_even_iff_odd.mp (fun h ↦ (hiff.mp h) hev)).neg_one_pow]
    · rw [(hiff.mpr hev).neg_one_pow, (Nat.not_even_iff_odd.mp hev).neg_one_pow, neg_neg]
  have hq2p_congr : ∀ p ∈ q2PrimePartitions n, (-1 : ℤ) ^ p.parts.card = (-1 : ℤ) ^ n := by
    intro p hp
    have hmod := sum_mod_two_of_forall_odd (mem_q2PrimePartitions.mp hp).2.1
    rw [p.parts_sum] at hmod
    by_cases hn : Even n
    · have hpc : Even p.parts.card := by rw [Nat.even_iff] at hn ⊢; omega
      rw [hn.neg_one_pow, hpc.neg_one_pow]
    · have hpc : Odd p.parts.card := by
        rw [Nat.not_even_iff_odd, Nat.odd_iff] at hn; rw [Nat.odd_iff]; omega
      rw [(Nat.not_even_iff_odd.mp hn).neg_one_pow, hpc.neg_one_pow]
  have hq2p : ∑ p ∈ q2PrimePartitions n, (-1 : ℤ) ^ p.parts.card =
      (-1 : ℤ) ^ n * (#(q2PrimePartitions n) : ℤ) := by
    rw [Finset.sum_congr rfl hq2p_congr]
    simp [mul_comm]
  rw [hzero, zero_add, hq2p]

/-- Combinatorial cancellation $b_{6,ee}(n) - b_{6,eo}(n) = |\mathcal{Q}'_2(n)|$ via
`Finset.sum_eq_card_fixedPoints_of_signReversing` applied to the even-part parity sign. -/
theorem b6ee_sub_b6eo_eq_card_q2PrimePartitions (n : ℕ) :
    (b6ee n : ℤ) - (b6eo n : ℤ) = (#(q2PrimePartitions n) : ℤ) := by
  have hsum : ∑ p ∈ regularPartitions 6 n, (-1 : ℤ) ^ (p.parts.filter Even).card =
      (b6ee n : ℤ) - (b6eo n : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (regularPartitions 6 n)
      (fun p ↦ Even (p.parts.filter Even).card)]
    have hee : ∑ p ∈ (regularPartitions 6 n).filter (fun p ↦ Even (p.parts.filter Even).card),
        (-1 : ℤ) ^ (p.parts.filter Even).card = (b6ee n : ℤ) := by
      rw [b6ee_def, b6eePartitions_def,
        Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2.neg_one_pow]; simp
    have heo : ∑ p ∈ (regularPartitions 6 n).filter (fun p ↦ ¬ Even (p.parts.filter Even).card),
        (-1 : ℤ) ^ (p.parts.filter Even).card = -(b6eo n : ℤ) := by
      have hflt : (regularPartitions 6 n).filter (fun p ↦ ¬ Even (p.parts.filter Even).card) =
          b6eoPartitions n := by
        rw [b6eoPartitions_def]; exact Finset.filter_congr fun _ _ ↦ Nat.not_even_iff_odd
      rw [hflt, b6eo_def, Finset.sum_congr rfl fun p hp ↦ (mem_b6eoPartitions.mp hp).2.neg_one_pow]
      simp
    rw [hee, heo, sub_eq_add_neg]
  rw [← hsum,
    Finset.sum_eq_card_fixedPoints_of_signReversing (regularPartitions 6 n)
      (fun p ↦ (-1 : ℤ) ^ (p.parts.filter Even).card) (extendB6Involution n)]
  · congr 2; ext p; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hreg, hfix⟩
      by_cases hp : p ∈ b6PrimePartitions n
      · rw [extendB6Involution_of_mem hp] at hfix
        exact absurd (Subtype.ext hfix) (b6PrimeInvolution_ne_self n ⟨p, hp⟩)
      · have hu : p ∈ b6PrimePartitions n ∪ q2PrimePartitions n := by
          rwa [b6PrimePartitions_union_q2PrimePartitions]
        exact (Finset.mem_union.mp hu).resolve_left hp
    · intro hq
      have hnot := Finset.disjoint_right.mp (disjoint_b6PrimePartitions_q2PrimePartitions n) hq
      exact ⟨mem_regularPartitions.mpr (mem_q2PrimePartitions.mp hq).1,
        extendB6Involution_of_notMem hnot⟩
  · intro p hp
    by_cases hp' : p ∈ b6PrimePartitions n
    · rw [extendB6Involution_of_mem hp']
      exact mem_regularPartitions.mpr (mem_b6PrimePartitions.mp (b6PrimeInvolution n ⟨p, hp'⟩).2).1
    · rwa [extendB6Involution_of_notMem hp']
  · intro p _
    by_cases hp' : p ∈ b6PrimePartitions n
    · rw [extendB6Involution_of_mem hp',
        extendB6Involution_of_mem (b6PrimeInvolution n ⟨p, hp'⟩).2]
      exact congrArg Subtype.val (involutive_b6PrimeInvolution n ⟨p, hp'⟩)
    · simp [extendB6Involution_of_notMem hp']
  · intro p _ hfix
    by_cases hp' : p ∈ b6PrimePartitions n
    · rw [extendB6Involution_of_mem hp'] at hfix
      exact absurd (Subtype.ext hfix) (b6PrimeInvolution_ne_self n ⟨p, hp'⟩)
    · have hq : p ∈ q2PrimePartitions n := by
        have hu : p ∈ b6PrimePartitions n ∪ q2PrimePartitions n := by
          rwa [b6PrimePartitions_union_q2PrimePartitions]
        exact (Finset.mem_union.mp hu).resolve_left hp'
      have hodd := (mem_q2PrimePartitions.mp hq).2.1
      have hempty : p.parts.filter Even = 0 :=
        Multiset.filter_eq_nil.mpr fun a ha hev ↦ (Nat.not_even_iff_odd.mpr (hodd a ha)) hev
      simp [hempty]
  · intro p _ hne
    by_cases hp' : p ∈ b6PrimePartitions n
    · rw [extendB6Involution_of_mem hp']
      have hiff := even_card_even_parts_b6PrimeInvolution_iff n ⟨p, hp'⟩
      by_cases hev : Even (p.parts.filter Even).card
      · rw [hev.neg_one_pow,
          (Nat.not_even_iff_odd.mp (fun h ↦ (hiff.mp h) hev)).neg_one_pow]
      · rw [(hiff.mpr hev).neg_one_pow, (Nat.not_even_iff_odd.mp hev).neg_one_pow, neg_neg]
    · exact absurd (extendB6Involution_of_notMem hp') hne

/-! ### 2. Explicit Bijection $\psi : \mathcal{Q}'_2(n) \simeq \mathcal{Q}_2(n)$ -/

private def oddMultPart (s : Multiset ℕ) : Multiset ℕ :=
  s.toFinset.val.filter fun a ↦ s.count a % 2 = 1

private lemma count_oddMultPart (s : Multiset ℕ) (a : ℕ) :
    (oddMultPart s).count a = s.count a % 2 := by
  dsimp [oddMultPart]; rw [Multiset.count_filter]
  split_ifs with h
  · have hmem : a ∈ s.toFinset.val := Multiset.mem_dedup.mpr (Multiset.count_pos.mp (by omega))
    rw [h]; exact le_antisymm (Multiset.nodup_iff_count_le_one.mp s.toFinset.nodup a)
      (Multiset.one_le_count_iff_mem.mpr hmem)
  · have hmod := Nat.mod_two_eq_zero_or_one (s.count a); omega

private lemma oddMultPart_le (s : Multiset ℕ) : oddMultPart s ≤ s :=
  Multiset.le_iff_count.mpr fun a ↦ (count_oddMultPart s a).trans_le (Nat.mod_le _ _)

private lemma nodup_oddMultPart (s : Multiset ℕ) : (oddMultPart s).Nodup :=
  Multiset.nodup_iff_count_le_one.mpr fun a ↦ by rw [count_oddMultPart]; omega

private def evenMultPart (s : Multiset ℕ) : Multiset ℕ := s - oddMultPart s

private lemma oddMultPart_add_evenMultPart (s : Multiset ℕ) :
    oddMultPart s + evenMultPart s = s := add_tsub_cancel_of_le (oddMultPart_le s)

private lemma count_evenMultPart (s : Multiset ℕ) (a : ℕ) :
    (evenMultPart s).count a = 2 * (s.count a / 2) := by
  have hc := congrArg (Multiset.count a) (oddMultPart_add_evenMultPart s)
  rw [Multiset.count_add, count_oddMultPart] at hc; omega

private lemma evenMultPart_mod_six {n : ℕ} (p : {p : n.Partition // p ∈ q2PrimePartitions n})
    {a : ℕ} (ha : a ∈ evenMultPart p.1.parts) : a % 6 = 3 := by
  have hc : 0 < (evenMultPart p.1.parts).count a := Multiset.count_pos.mpr ha
  rw [count_evenMultPart] at hc
  exact (mem_q2PrimePartitions.mp p.2).2.2 a (Multiset.count_pos.mp (by omega)) (by omega)

private lemma evenMultPart_dvd_three {n : ℕ} (p : {p : n.Partition // p ∈ q2PrimePartitions n})
    {a : ℕ} (ha : a ∈ evenMultPart p.1.parts) : 3 ∣ a := by
  have hm6 := evenMultPart_mod_six p ha
  rw [Nat.dvd_iff_mod_eq_zero]; omega

private def psiBetaDiv {n : ℕ} (p : {p : n.Partition // p ∈ q2PrimePartitions n}) :
    ((evenMultPart p.1.parts).sum / 3).Partition :=
  divPartition 3 (by decide)
    ⟨evenMultPart p.1.parts,
      fun ha ↦ p.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha), rfl⟩
    fun _ ha ↦ evenMultPart_dvd_three p ha

private lemma psiBetaDiv_mem_odds {n : ℕ} (p : {p : n.Partition // p ∈ q2PrimePartitions n}) :
    psiBetaDiv p ∈ Nat.Partition.odds ((evenMultPart p.1.parts).sum / 3) :=
  mem_odds_iff.mpr fun u hu ↦ by
    have hm6 := evenMultPart_mod_six p
      ((mem_divPartition_parts (by decide) (fun _ ha ↦ evenMultPart_dvd_three p ha)).mp hu).2
    rw [Nat.odd_iff]; omega

private lemma psiBetaDiv_even_count {n : ℕ} (p : {p : n.Partition // p ∈ q2PrimePartitions n}) :
    ∀ u ∈ (psiBetaDiv p).parts, Even ((psiBetaDiv p).parts.count u) := fun u _ ↦ by
  dsimp only [psiBetaDiv]
  rw [count_divPartition_parts]
  change Even ((evenMultPart p.1.parts).count (3 * u))
  rw [count_evenMultPart]
  exact even_two_mul _

private def psiForward {n : ℕ} (p : {p : n.Partition // p ∈ q2PrimePartitions n}) :
    {q : n.Partition // q ∈ q2Partitions n} := by
  obtain ⟨_, hodd, _⟩ := mem_q2PrimePartitions.mp p.2
  set αs := oddMultPart p.1.parts
  set βs := evenMultPart p.1.parts
  have hsum_split : αs.sum + βs.sum = n := by
    rw [← Multiset.sum_add, oddMultPart_add_evenMultPart, p.1.parts_sum]
  let δ := glaisherBinaryEquiv (βs.sum / 3) ⟨psiBetaDiv p, psiBetaDiv_mem_odds p⟩
  have hδ_even : ∀ a ∈ δ.1.parts, Even a :=
    (forall_even_count_iff_forall_even_glaisherBinaryEquiv (psiBetaDiv_mem_odds p)).mp
      (psiBetaDiv_even_count p)
  let θ := scalePartition 3 (by decide) δ.1
  have hθ_sum : θ.parts.sum = βs.sum := θ.parts_sum.trans
    (Nat.mul_div_cancel' ⟨_, (mul_multiset_sum_map_div βs fun _ ha ↦
      evenMultPart_dvd_three p ha).symm⟩)
  have hθ_six : ∀ m ∈ θ.parts, 6 ∣ m := fun m hm ↦ by
    obtain ⟨a, ha, rfl⟩ := (mem_scalePartition_parts (by decide)).mp hm
    obtain ⟨k, rfl⟩ := hδ_even a ha; exact ⟨k, by ring⟩
  let qs : Multiset ℕ := αs + θ.parts
  have hq_pos : ∀ m ∈ qs, 0 < m := fun m hm ↦
    (Multiset.mem_add.mp hm).elim
      (fun hα ↦ p.1.parts_pos (Multiset.mem_of_le (oddMultPart_le _) hα))
      (fun hθ ↦ θ.parts_pos hθ)
  let q : n.Partition := ⟨qs, fun hm ↦ hq_pos _ hm, by rw [Multiset.sum_add, hθ_sum, hsum_split]⟩
  refine ⟨q, mem_q2Partitions.mpr ⟨?_, fun m hm ↦ ?_⟩⟩
  · have hqp : q.parts = αs + θ.parts := rfl
    rw [hqp, Multiset.nodup_add]
    refine ⟨nodup_oddMultPart _,
      (nodup_scalePartition_parts 3 (by decide) δ.1).mpr (mem_distincts_iff.mp δ.2),
      Multiset.disjoint_left.mpr fun {m} hmα hmθ ↦ ?_⟩
    obtain ⟨k, rfl⟩ := hθ_six m hmθ
    exact (Nat.not_even_iff_odd.mpr (hodd _ (Multiset.mem_of_le (oddMultPart_le _) hmα)))
      ⟨3 * k, by ring⟩
  · rw [isQ2Part_iff_odd_or_six_dvd]
    exact (Multiset.mem_add.mp hm).imp
      (fun hmα ↦ hodd m (Multiset.mem_of_le (oddMultPart_le _) hmα))
      (hθ_six m)

private lemma filter_even_six_dvd {n : ℕ} (q : {q : n.Partition // q ∈ q2Partitions n})
    {m : ℕ} (hm : m ∈ q.1.parts.filter Even) : 6 ∣ m := by
  obtain ⟨hmq, hmev⟩ := Multiset.mem_filter.mp hm
  exact ((isQ2Part_iff_odd_or_six_dvd m).mp ((mem_q2Partitions.mp q.2).2 m hmq)).resolve_left
    (Nat.not_odd_iff_even.mpr hmev)

private lemma filter_even_dvd_three {n : ℕ} (q : {q : n.Partition // q ∈ q2Partitions n})
    {m : ℕ} (hm : m ∈ q.1.parts.filter Even) : 3 ∣ m :=
  dvd_trans ⟨2, rfl⟩ (filter_even_six_dvd q hm)

private def psiThetaDiv {n : ℕ} (q : {q : n.Partition // q ∈ q2Partitions n}) :
    ((q.1.parts.filter Even).sum / 3).Partition :=
  divPartition 3 (by decide)
    ⟨q.1.parts.filter Even, fun hm ↦ q.1.parts_pos (Multiset.mem_of_mem_filter hm), rfl⟩
    fun _ hm ↦ filter_even_dvd_three q hm

private lemma psiThetaDiv_mem_distincts {n : ℕ} (q : {q : n.Partition // q ∈ q2Partitions n}) :
    psiThetaDiv q ∈ Nat.Partition.distincts ((q.1.parts.filter Even).sum / 3) :=
  mem_distincts_iff.mpr ((nodup_divPartition_parts 3 (by decide) _ _).mpr
    (Multiset.Nodup.filter Even (mem_q2Partitions.mp q.2).1))

private def psiInverse {n : ℕ} (q : {q : n.Partition // q ∈ q2Partitions n}) :
    {p : n.Partition // p ∈ q2PrimePartitions n} := by
  obtain ⟨hnodup, _⟩ := mem_q2Partitions.mp q.2
  set αs := q.1.parts.filter Odd
  set θs := q.1.parts.filter Even
  have hq_split : αs + θs = q.1.parts := by
    conv_rhs => rw [← Multiset.filter_add_not Odd q.1.parts]
    congr 1; exact Multiset.filter_congr fun _ _ ↦ Nat.not_odd_iff_even.symm
  have hsum_split : αs.sum + θs.sum = n := by rw [← Multiset.sum_add, hq_split, q.1.parts_sum]
  let γ := (glaisherBinaryEquiv (θs.sum / 3)).symm ⟨psiThetaDiv q, psiThetaDiv_mem_distincts q⟩
  let β := scalePartition 3 (by decide) γ.1
  have hβ_sum : β.parts.sum = θs.sum := β.parts_sum.trans
    (Nat.mul_div_cancel' ⟨_, (mul_multiset_sum_map_div θs fun _ hm ↦
      filter_even_dvd_three q hm).symm⟩)
  have hβ_mod6 : ∀ a ∈ β.parts, a % 6 = 3 := fun a ha ↦ by
    obtain ⟨u, hu, rfl⟩ := (mem_scalePartition_parts (by decide)).mp ha
    have hu_odd := (mem_odds_iff.mp γ.2) u hu
    rw [Nat.odd_iff] at hu_odd; omega
  let ps : Multiset ℕ := αs + β.parts
  have hp_pos : ∀ a ∈ ps, 0 < a := fun a ha ↦
    (Multiset.mem_add.mp ha).elim (fun hα ↦ q.1.parts_pos (Multiset.mem_of_mem_filter hα))
      (fun hβ ↦ β.parts_pos hβ)
  let p : n.Partition := ⟨ps, fun ha ↦ hp_pos _ ha, by rw [Multiset.sum_add, hβ_sum, hsum_split]⟩
  refine ⟨p, mem_q2PrimePartitions.mpr ⟨fun m hm ↦ ?_, fun a ha ↦ ?_, fun a _ h2 ↦ ?_⟩⟩
  · rcases Multiset.mem_add.mp hm with hmα | hmβ
    · have hmodd := (Multiset.mem_filter.mp hmα).2
      rw [Nat.odd_iff] at hmodd; rw [Nat.dvd_iff_mod_eq_zero]; omega
    · have := hβ_mod6 m hmβ; rw [Nat.dvd_iff_mod_eq_zero]; omega
  · rcases Multiset.mem_add.mp ha with haα | haβ
    · exact (Multiset.mem_filter.mp haα).2
    · have := hβ_mod6 a haβ; rw [Nat.odd_iff]; omega
  · change 2 ≤ (αs + β.parts).count a at h2; rw [Multiset.count_add] at h2
    have hα_le1 : αs.count a ≤ 1 :=
      Multiset.nodup_iff_count_le_one.mp (Multiset.Nodup.filter Odd hnodup) a
    by_cases haβ : a ∈ β.parts
    · exact hβ_mod6 a haβ
    · rw [Multiset.count_eq_zero.mpr haβ] at h2; omega

/-- Explicit bijection $\psi : \mathcal{Q}'_2(n) \simeq \mathcal{Q}_2(n)$ constructed by splitting
$\lambda = \alpha + \beta$ into odd-multiplicity and even-multiplicity parts and applying
$3 \cdot \varphi_{\mathrm{Gl}}(\beta_{/3})$. -/
def q2PrimeEquiv (n : ℕ) :
    {p : n.Partition // p ∈ q2PrimePartitions n} ≃ {p : n.Partition // p ∈ q2Partitions n} where
  toFun := psiForward
  invFun := psiInverse
  left_inv p := by
    apply Subtype.ext; apply Nat.Partition.ext
    obtain ⟨_, hodd, _⟩ := mem_q2PrimePartitions.mp p.2
    set q := psiForward p
    let δ := glaisherBinaryEquiv ((evenMultPart p.1.parts).sum / 3)
      ⟨psiBetaDiv p, psiBetaDiv_mem_odds p⟩
    have hδ_even : ∀ a ∈ δ.1.parts, Even a :=
      (forall_even_count_iff_forall_even_glaisherBinaryEquiv (psiBetaDiv_mem_odds p)).mp
        (psiBetaDiv_even_count p)
    let θ := scalePartition 3 (by decide) δ.1
    have hθ_even : ∀ m ∈ θ.parts, Even m := fun m hm ↦ by
      obtain ⟨a, ha, rfl⟩ := (mem_scalePartition_parts (by decide)).mp hm
      obtain ⟨k, rfl⟩ := hδ_even a ha; exact ⟨3 * k, by ring⟩
    have hq_parts : q.1.parts = oddMultPart p.1.parts + θ.parts := rfl
    have hα_eq : q.1.parts.filter Odd = oddMultPart p.1.parts := by
      rw [hq_parts, Multiset.filter_add,
        Multiset.filter_eq_self.mpr fun m hm ↦ hodd m (Multiset.mem_of_le (oddMultPart_le _) hm),
        Multiset.filter_eq_nil.mpr fun m hm hmo ↦ (Nat.not_even_iff_odd.mpr hmo) (hθ_even m hm),
        add_zero]
    have hθ_eq : q.1.parts.filter Even = θ.parts := by
      rw [hq_parts, Multiset.filter_add,
        Multiset.filter_eq_nil.mpr fun m hm hmev ↦
          (Nat.not_even_iff_odd.mpr (hodd m (Multiset.mem_of_le (oddMultPart_le _) hm))) hmev,
        zero_add, Multiset.filter_eq_self.mpr hθ_even]
    have hθ_div_parts : (psiThetaDiv q).parts = δ.1.parts := by
      calc
        (psiThetaDiv q).parts = (q.1.parts.filter Even).map (· / 3) :=
          divPartition_parts 3 (by decide) _ _
        _ = θ.parts.map (· / 3) := by rw [hθ_eq]
        _ = (divPartition 3 (by decide) θ
              (fun _ hm ↦ dvd_of_mem_scalePartition_parts (by decide) hm)).parts :=
          (divPartition_parts 3 (by decide) θ _).symm
        _ = δ.1.parts := divPartition_scalePartition_parts 3 (by decide) δ.1
    have hsymm_parts :
        ((glaisherBinaryEquiv ((q.1.parts.filter Even).sum / 3)).symm
          ⟨psiThetaDiv q, psiThetaDiv_mem_distincts q⟩).1.parts = (psiBetaDiv p).parts := by
      calc
        ((glaisherBinaryEquiv ((q.1.parts.filter Even).sum / 3)).symm
            ⟨psiThetaDiv q, psiThetaDiv_mem_distincts q⟩).1.parts
          = ((glaisherBinaryEquiv ((evenMultPart p.1.parts).sum / 3)).symm δ).1.parts :=
            glaisherBinaryEquiv_symm_parts_congr
              ⟨psiThetaDiv q, psiThetaDiv_mem_distincts q⟩ δ hθ_div_parts
        _ = (psiBetaDiv p).parts := by rw [Equiv.symm_apply_apply]
    have hscale_parts :
        (scalePartition 3 (by decide)
          ((glaisherBinaryEquiv ((q.1.parts.filter Even).sum / 3)).symm
            ⟨psiThetaDiv q, psiThetaDiv_mem_distincts q⟩).1).parts =
          evenMultPart p.1.parts := by
      rw [scalePartition_parts, hsymm_parts, ← scalePartition_parts]
      exact scalePartition_divPartition_parts 3 (by decide) _ _
    change q.1.parts.filter Odd +
      (scalePartition 3 (by decide)
        ((glaisherBinaryEquiv ((q.1.parts.filter Even).sum / 3)).symm
          ⟨psiThetaDiv q, psiThetaDiv_mem_distincts q⟩).1).parts = p.1.parts
    rw [hα_eq, hscale_parts, oddMultPart_add_evenMultPart]
  right_inv q := by
    apply Subtype.ext; apply Nat.Partition.ext
    obtain ⟨hnodup, _⟩ := mem_q2Partitions.mp q.2
    set p := psiInverse q
    let γ := (glaisherBinaryEquiv ((q.1.parts.filter Even).sum / 3)).symm
      ⟨psiThetaDiv q, psiThetaDiv_mem_distincts q⟩
    let β := scalePartition 3 (by decide) γ.1
    have hp_parts : p.1.parts = q.1.parts.filter Odd + β.parts := rfl
    have hγ_even_cnt : ∀ u ∈ γ.1.parts, Even (γ.1.parts.count u) := by
      refine (forall_even_count_iff_forall_even_glaisherBinaryEquiv γ.2).mpr ?_
      rw [Equiv.apply_symm_apply]
      intro b hb
      dsimp only at hb
      rw [psiThetaDiv, mem_divPartition_parts (by decide)] at hb
      obtain ⟨k, hk⟩ := filter_even_six_dvd q hb.2
      exact ⟨k, by omega⟩
    have hβ_even_cnt : ∀ a, Even (β.parts.count a) := fun a ↦ by
      by_cases hd3 : 3 ∣ a
      · obtain ⟨u, rfl⟩ := hd3
        rw [count_scalePartition_parts_mul]
        by_cases hu : u ∈ γ.1.parts
        · exact hγ_even_cnt u hu
        · rw [Multiset.count_eq_zero.mpr hu]; exact Even.zero
      · rw [count_scalePartition_parts_of_not_dvd (by decide) _ hd3]; exact Even.zero
    have hodd_eq : oddMultPart p.1.parts = q.1.parts.filter Odd := by
      ext a; rw [count_oddMultPart, hp_parts, Multiset.count_add]
      have hle1 := Multiset.nodup_iff_count_le_one.mp (Multiset.Nodup.filter Odd hnodup) a
      obtain ⟨k, hk⟩ := hβ_even_cnt a
      rw [hk]; omega
    have heven_eq : evenMultPart p.1.parts = β.parts := by
      rw [evenMultPart, hodd_eq, hp_parts, add_tsub_cancel_left]
    have hβ_div_parts : (psiBetaDiv p).parts = γ.1.parts := by
      calc
        (psiBetaDiv p).parts = (evenMultPart p.1.parts).map (· / 3) :=
          divPartition_parts 3 (by decide) _ _
        _ = β.parts.map (· / 3) := by rw [heven_eq]
        _ = (divPartition 3 (by decide) β
              (fun _ hm ↦ dvd_of_mem_scalePartition_parts (by decide) hm)).parts :=
          (divPartition_parts 3 (by decide) β _).symm
        _ = γ.1.parts := divPartition_scalePartition_parts 3 (by decide) γ.1
    have hgl_parts :
        (glaisherBinaryEquiv ((evenMultPart p.1.parts).sum / 3)
          ⟨psiBetaDiv p, psiBetaDiv_mem_odds p⟩).1.parts = (psiThetaDiv q).parts := by
      calc
        (glaisherBinaryEquiv ((evenMultPart p.1.parts).sum / 3)
            ⟨psiBetaDiv p, psiBetaDiv_mem_odds p⟩).1.parts
          = (glaisherBinaryEquiv ((q.1.parts.filter Even).sum / 3) γ).1.parts :=
            glaisherBinaryEquiv_parts_congr ⟨psiBetaDiv p, psiBetaDiv_mem_odds p⟩ γ hβ_div_parts
        _ = (psiThetaDiv q).parts := by rw [Equiv.apply_symm_apply]
    have hscale_parts :
        (scalePartition 3 (by decide)
          (glaisherBinaryEquiv ((evenMultPart p.1.parts).sum / 3)
            ⟨psiBetaDiv p, psiBetaDiv_mem_odds p⟩).1).parts = q.1.parts.filter Even := by
      rw [scalePartition_parts, hgl_parts, ← scalePartition_parts]
      exact scalePartition_divPartition_parts 3 (by decide) _ _
    have hq_split : q.1.parts.filter Odd + q.1.parts.filter Even = q.1.parts := by
      conv_rhs => rw [← Multiset.filter_add_not Odd q.1.parts]
      congr 1; exact Multiset.filter_congr fun _ _ ↦ Nat.not_odd_iff_even.symm
    change oddMultPart p.1.parts +
      (scalePartition 3 (by decide)
        (glaisherBinaryEquiv ((evenMultPart p.1.parts).sum / 3)
          ⟨psiBetaDiv p, psiBetaDiv_mem_odds p⟩).1).parts = q.1.parts
    rw [hodd_eq, hscale_parts, hq_split]

/-- The odd parts of `(q2PrimeEquiv n p).1` are precisely the parts of `p.1` occurring with odd
multiplicity. -/
theorem filter_odd_q2PrimeEquiv_parts {n : ℕ} (p : {p : n.Partition // p ∈ q2PrimePartitions n}) :
    (q2PrimeEquiv n p).1.parts.filter Odd =
      p.1.parts.toFinset.val.filter (fun a ↦ p.1.parts.count a % 2 = 1) := by
  obtain ⟨_, hodd, _⟩ := mem_q2PrimePartitions.mp p.2
  let δ := glaisherBinaryEquiv ((evenMultPart p.1.parts).sum / 3)
    ⟨psiBetaDiv p, psiBetaDiv_mem_odds p⟩
  have hδ_even : ∀ a ∈ δ.1.parts, Even a :=
    (forall_even_count_iff_forall_even_glaisherBinaryEquiv (psiBetaDiv_mem_odds p)).mp
      (psiBetaDiv_even_count p)
  let θ := scalePartition 3 (by decide) δ.1
  have hθ_even : ∀ m ∈ θ.parts, Even m := fun m hm ↦ by
    obtain ⟨a, ha, rfl⟩ := (mem_scalePartition_parts (by decide)).mp hm
    obtain ⟨k, rfl⟩ := hδ_even a ha; exact ⟨3 * k, by ring⟩
  change (oddMultPart p.1.parts + θ.parts).filter Odd = oddMultPart p.1.parts
  rw [Multiset.filter_add,
    Multiset.filter_eq_self.mpr fun m hm ↦ hodd m (Multiset.mem_of_le (oddMultPart_le _) hm),
    Multiset.filter_eq_nil.mpr fun m hm hmo ↦ (Nat.not_even_iff_odd.mpr hmo) (hθ_even m hm),
    add_zero]

/-- Equinumerosity $|\mathcal{Q}'_2(n)| = Q_2(n)$ established by the explicit bijection $\psi$. -/
theorem card_q2PrimePartitions_eq_q2 (n : ℕ) : #(q2PrimePartitions n) = q2 n := by
  rw [q2_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (q2PrimeEquiv n)

/-! ### 3. Main Parity Theorems, Corollaries, and Concrete Witnesses -/

/-- Combinatorial identity $(-1)^n Q_2(n) = b_{6,e}(n) - b_{6,o}(n)$ for all $n \ge 0$, proved via
the sign-reversing involution $\varphi$ on $\mathcal{B}'_6(n)$ and the bijection $\psi$. -/
theorem neg_one_pow_mul_q2_eq_b6e_sub_b6o (n : ℕ) :
    (-1 : ℤ) ^ n * (q2 n : ℤ) = (b6e n : ℤ) - (b6o n : ℤ) := by
  rw [b6e_sub_b6o_eq_neg_one_pow_mul_card_q2PrimePartitions, card_q2PrimePartitions_eq_q2]

/-- For every $n \ge 0$, $Q_2(n)$ and $b_6(n)$ have the same parity modulo $2$. -/
theorem q2_mod_two_eq_b6_mod_two (n : ℕ) : q2 n % 2 = b6 n % 2 := by
  have h1 := neg_one_pow_mul_q2_eq_b6e_sub_b6o n
  have h2 := b6_eq_b6e_add_b6o n
  rcases Nat.even_or_odd n with hev | hodd
  · rw [hev.neg_one_pow, one_mul] at h1; omega
  · rw [hodd.neg_one_pow, neg_one_mul] at h1; omega

/-- Parity equivalence: $Q_2(n)$ is even if and only if $b_6(n)$ is even. -/
theorem even_q2_iff_even_b6 (n : ℕ) : Even (q2 n) ↔ Even (b6 n) := by
  rw [Nat.even_iff, Nat.even_iff, q2_mod_two_eq_b6_mod_two]

/-- Combinatorial identity $Q_2(n) = b_{6,ee}(n) - b_{6,eo}(n)$ in $\mathbb{Z}$ for all $n \ge 0$.
-/
theorem q2_eq_b6ee_sub_b6eo (n : ℕ) : (q2 n : ℤ) = (b6ee n : ℤ) - (b6eo n : ℤ) := by
  rw [b6ee_sub_b6eo_eq_card_q2PrimePartitions, card_q2PrimePartitions_eq_q2]

/-- Nonnegativity corollary $b_{6,eo}(n) \le b_{6,ee}(n)$ for every $n \in \mathbb{N}$. -/
theorem b6eo_le_b6ee (n : ℕ) : b6eo n ≤ b6ee n := by
  have h := q2_eq_b6ee_sub_b6eo n; omega

/-- Natural-number subtraction form $Q_2(n) = b_{6,ee}(n) - b_{6,eo}(n)$ for all $n \in \mathbb{N}$.
-/
theorem q2_eq_b6ee_tsub_b6eo (n : ℕ) : q2 n = b6ee n - b6eo n := by
  have h := q2_eq_b6ee_sub_b6eo n; omega

/-- Concrete non-vacuity witness for $\varphi$: on $n = 4$, $(2, 1, 1) \in \mathcal{B}'_6(4)$ maps
under `b6PrimeInvolution 4` to $(1, 1, 1, 1) \in \mathcal{B}'_6(4)$. -/
theorem b6PrimeInvolution_four_witness :
    let p : Nat.Partition 4 := Nat.Partition.ofSums 4 {2, 1, 1} (by decide)
    ∃ hp : p ∈ b6PrimePartitions 4,
      (b6PrimeInvolution 4 ⟨p, hp⟩).1 = TauCeti.Nat.Partition.ones 4 := by
  let p : Nat.Partition 4 := Nat.Partition.ofSums 4 {2, 1, 1} (by decide)
  have hp_parts : p.parts = {2, 1, 1} := by simp [p, Multiset.filter_eq_self]
  have hp : p ∈ b6PrimePartitions 4 := by
    rw [mem_b6PrimePartitions, hp_parts]
    refine ⟨fun m hm ↦ ?_, Or.inl ⟨2, by decide, even_two⟩⟩
    rcases (by simpa using hm : m = 2 ∨ m = 1) with rfl | rfl <;> decide
  refine ⟨hp, Nat.Partition.ext ?_⟩
  rw [b6PrimeInvolution_parts_eq, hp_parts, TauCeti.Nat.Partition.ones_parts]
  have hme : maxEvenPart ({2, 1, 1} : Multiset ℕ) = 2 := by
    refine le_antisymm ?_ (le_maxEvenPart (by decide) even_two)
    rw [maxEvenPart, Finset.sup_le_iff]; intro a ha
    have hamem := Multiset.mem_toFinset.mp (Finset.mem_filter.mp ha).1
    change a ≤ 2
    rcases (by simpa using hamem : a = 2 ∨ a = 1) with rfl | rfl <;> omega
  have hmr : maxRepPart ({2, 1, 1} : Multiset ℕ) = 1 := by
    refine le_antisymm ?_ (le_maxRepPart (by decide) (by decide))
    rw [maxRepPart, Finset.sup_le_iff]; intro a ha
    obtain ⟨hamem, hac, _⟩ := Finset.mem_filter.mp ha
    rcases (by simpa using Multiset.mem_toFinset.mp hamem : a = 2 ∨ a = 1) with rfl | rfl
    · revert hac; decide
    · rfl
  rw [stepMultiset, hme, hmr]; decide

/-- Concrete non-vacuity witness for $\psi$: on $n = 9$, $(3, 3, 3) \in \mathcal{Q}'_2(9)$ maps
under `q2PrimeEquiv 9` to $(6, 3) \in \mathcal{Q}_2(9)$. -/
theorem q2PrimeEquiv_nine_witness :
    let p : Nat.Partition 9 := Nat.Partition.ofSums 9 {3, 3, 3} (by decide)
    let q : Nat.Partition 9 := Nat.Partition.ofSums 9 {6, 3} (by decide)
    ∃ hp : p ∈ q2PrimePartitions 9, (q2PrimeEquiv 9 ⟨p, hp⟩).1 = q := by
  let p : Nat.Partition 9 := Nat.Partition.ofSums 9 {3, 3, 3} (by decide)
  let q : Nat.Partition 9 := Nat.Partition.ofSums 9 {6, 3} (by decide)
  have hp_parts : p.parts = {3, 3, 3} := by simp [p, Multiset.filter_eq_self]
  have hq_parts : q.parts = {6, 3} := by simp [q, Multiset.filter_eq_self]
  have hp : p ∈ q2PrimePartitions 9 := by
    rw [mem_q2PrimePartitions, hp_parts]
    refine ⟨fun m hm ↦ ?_, fun a ha ↦ ?_, fun a ha _ ↦ ?_⟩
    · rw [(by simpa using hm : m = 3)]; decide
    · rw [(by simpa using ha : a = 3)]; decide
    · rw [(by simpa using ha : a = 3)]
  have hq_mem : q ∈ q2Partitions 9 := by
    rw [mem_q2Partitions, hq_parts]
    refine ⟨by decide, fun m hm ↦ ?_⟩
    rcases (by simpa using hm : m = 6 ∨ m = 3) with rfl | rfl <;> rw [isQ2Part_def] <;> decide
  suffices hinv : (q2PrimeEquiv 9).symm ⟨q, hq_mem⟩ = ⟨p, hp⟩ by
    exact ⟨hp, congrArg Subtype.val ((q2PrimeEquiv 9).eq_symm_apply.mp hinv.symm)⟩
  apply Subtype.ext; apply Nat.Partition.ext
  rw [hp_parts]
  change q.parts.filter Odd +
    (scalePartition 3 (by decide)
      ((glaisherBinaryEquiv ((q.parts.filter Even).sum / 3)).symm
        ⟨psiThetaDiv ⟨q, hq_mem⟩, psiThetaDiv_mem_distincts ⟨q, hq_mem⟩⟩).1).parts = {3, 3, 3}
  have hq_odd : q.parts.filter Odd = {3} := by rw [hq_parts]; decide
  have hq_even : q.parts.filter Even = {6} := by rw [hq_parts]; decide
  have htheta_parts : (psiThetaDiv ⟨q, hq_mem⟩).parts = {2} := by
    rw [psiThetaDiv, divPartition_parts]
    change (q.parts.filter Even).map (· / 3) = {2}
    rw [hq_even]; decide
  ext a; rw [Multiset.count_add, hq_odd]
  by_cases ha3 : a = 3
  · subst ha3
    have h3 : (3 : ℕ) = 3 * 1 := rfl
    nth_rw 1 [h3]
    rw [count_scalePartition_parts_mul (k := 3) (a := 1),
      count_glaisherBinaryEquiv_symm_of_odd _ odd_one]
    have hsum_even : (q.parts.filter Even).sum / 3 + 1 = 3 := by rw [hq_even]; decide
    rw [hsum_even, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only
    rw [htheta_parts]
    decide
  · have hc_left : ({3} : Multiset ℕ).count a = 0 := by
      rw [Multiset.count_singleton]; simp [ha3]
    have hc_right : ({3, 3, 3} : Multiset ℕ).count a = 0 :=
      Multiset.count_eq_zero.mpr fun hm ↦ ha3 (by simpa using hm)
    rw [hc_left, hc_right, zero_add]
    by_cases hd3 : 3 ∣ a
    · obtain ⟨u, rfl⟩ := hd3
      have hu1 : u ≠ 1 := fun h ↦ ha3 (by subst h; rfl)
      rw [count_scalePartition_parts_mul]
      by_cases hu_odd : Odd u
      · rw [count_glaisherBinaryEquiv_symm_of_odd _ hu_odd]
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        dsimp only
        rw [htheta_parts]
        split_ifs with hm
        · exfalso
          have h2u : 2 ^ e * u = 2 := Multiset.mem_singleton.mp hm
          rcases e with _ | _ | e
          · have hu2 : u = 2 := by simpa using h2u
            subst hu2; exact absurd hu_odd (by decide)
          · exact hu1 (by omega)
          · have h4 : 4 ≤ 2 ^ (e + 2) := by
              change 2 ^ 2 ≤ 2 ^ (e + 2)
              exact Nat.pow_le_pow_right (by decide) (by omega)
            have hupos : 0 < u := by obtain ⟨_, rfl⟩ := hu_odd; omega
            nlinarith
        · rfl
      · exact count_glaisherBinaryEquiv_symm_of_even _ (Nat.not_odd_iff_even.mp hu_odd)
    · exact count_scalePartition_parts_of_not_dvd (by decide) _ hd3

end Papers.arxiv_2302_01253
