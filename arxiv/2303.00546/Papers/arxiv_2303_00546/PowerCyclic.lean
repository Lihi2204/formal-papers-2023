module
/-
Source paper attribution (adapted work):
Authors: Peter J. Cameron, Aparna Lakshmanan S., and Midhuna V. Ajith.
Title: "Hypergraphs defined on algebraic structures", arXiv:2303.00546 (v1),
https://arxiv.org/abs/2303.00546v1
Copyright (c) 2023 Peter J. Cameron, Aparna Lakshmanan S., and Midhuna V. Ajith.
Source paper licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties; see Section 5 (Disclaimer of Warranties and Limitation of Liability)
of CC BY 4.0.
Modifications: This Lean 4 module is an AI-generated formalization adapted from the source
preprint. No endorsement by the original authors or licensors is implied.
-/

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2303_00546.Basic

import Mathlib.Data.Nat.Squarefree

/-!
# Power Hypergraphs of Cyclic Groups and Maximal Divisor Chains

This module formalizes Section 4 (lines 230–299) of Cameron, Lakshmanan, and Ajith
(`arXiv:2303.00546v1`), working inside `namespace Papers.arxiv_2303_00546`:

1. **Concrete example $\mathrm{Pow}_H(\mathbb{Z}_2 \times \mathbb{Z}_3)$**: explicit computation
   of the two maximal cliques of
   `Papers.arxiv_2303_00546.powerHypergraph (Multiplicative (ZMod 2 × ZMod 3))`.
2. **Order-divisibility and totient counts in finite cyclic groups**: equivalence of
   `Papers.arxiv_2303_00546.IsPowerComparable x y`, sharing a hyperedge in
   `Papers.arxiv_2303_00546.powerHypergraph G`, and
   `orderOf x ∣ orderOf y ∨ orderOf y ∣ orderOf x`, together with the `d(n)` distinct element
   orders and `φ(m)` elements of each divisor order `m ∣ |G|`.
3. **Maximal divisor chains and the Multinomial Hyperedge Count Theorem**:
   `Papers.arxiv_2303_00546.IsMaximalDivisorChain`, the explicit bijection
   `Papers.arxiv_2303_00546.powerHypergraphEdgeEquivMaximalDivisorChain`, the hyperedge
   cardinality formula `∑ d ∈ C, φ(d)`, the recurrence `N(1) = 1`,
   `N(n) = ∑ p ∈ n.primeFactors, N(n / p)`, the multinomial formula
   `N(∏ i, p i ^ a i) = Nat.multinomial Finset.univ a`, and the squarefree (`s!`) and two-prime
   (`(a + b).choose a`) specializations.

## Main declarations

- `Papers.arxiv_2303_00546.powerHypergraph_zmod_two_prod_three_edgeSet`
- `Papers.arxiv_2303_00546.isPowerComparable_iff_orderOf_dvd_of_isCyclic`,
  `Papers.arxiv_2303_00546.mem_common_powerHypergraph_edge_iff_orderOf_dvd`,
  `Papers.arxiv_2303_00546.card_image_orderOf_of_isCyclic`,
  `Papers.arxiv_2303_00546.card_filter_orderOf_eq_of_isCyclic`,
  `Papers.arxiv_2303_00546.card_image_orderOf_zmod`,
  `Papers.arxiv_2303_00546.card_filter_orderOf_eq_zmod`
- `Papers.arxiv_2303_00546.IsMaximalDivisorChain`,
  `Papers.arxiv_2303_00546.IsMaximalDivisorChain.finite`,
  `Papers.arxiv_2303_00546.isMaximalDivisorChain_one_eq`,
  `Papers.arxiv_2303_00546.ncard_isMaximalDivisorChain_rec`,
  `Papers.arxiv_2303_00546.ncard_isMaximalDivisorChain_prod_prime_pow`,
  `Papers.arxiv_2303_00546.ncard_isMaximalDivisorChain_eq_multinomial_factorization`
- `Papers.arxiv_2303_00546.orderOf_image_isMaximalDivisorChain`,
  `Papers.arxiv_2303_00546.preimage_orderOf_mem_powerHypergraph`,
  `Papers.arxiv_2303_00546.powerHypergraphEdgeEquivMaximalDivisorChain`,
  `Papers.arxiv_2303_00546.powerHypergraph_size_eq_ncard_isMaximalDivisorChain`,
  `Papers.arxiv_2303_00546.powerHypergraph_zmod_size_eq_ncard_isMaximalDivisorChain`,
  `Papers.arxiv_2303_00546.ncard_mem_maximalDivisorChain_eq_sum_totient`,
  `Papers.arxiv_2303_00546.ncard_mem_range_maximalDivisorChain_eq_sum_totient`,
  `Papers.arxiv_2303_00546.powerHypergraph_zmod_size_prod_prime_pow`,
  `Papers.arxiv_2303_00546.powerHypergraph_zmod_size_prod_prime_pow_eq_div`,
  `Papers.arxiv_2303_00546.powerHypergraph_zmod_size_eq_multinomial_factorization`,
  `Papers.arxiv_2303_00546.powerHypergraph_zmod_size_of_squarefree`,
  `Papers.arxiv_2303_00546.powerHypergraph_zmod_size_prime_pow_mul_prime_pow`

## Source correspondence

- `Hypergraphs.tex`:
  - Section 4, Example (lines 230–235):
    `Papers.arxiv_2303_00546.powerHypergraph_zmod_two_prod_three_edgeSet`.
  - Section 4 (lines 248–253):
    `Papers.arxiv_2303_00546.isPowerComparable_iff_orderOf_dvd_of_isCyclic`,
    `Papers.arxiv_2303_00546.mem_common_powerHypergraph_edge_iff_orderOf_dvd`,
    `Papers.arxiv_2303_00546.card_image_orderOf_of_isCyclic`,
    `Papers.arxiv_2303_00546.card_filter_orderOf_eq_of_isCyclic`.
  - Section 4 (lines 255–299):
    `Papers.arxiv_2303_00546.IsMaximalDivisorChain`,
    `Papers.arxiv_2303_00546.powerHypergraphEdgeEquivMaximalDivisorChain`,
    `Papers.arxiv_2303_00546.powerHypergraph_size_eq_ncard_isMaximalDivisorChain`,
    `Papers.arxiv_2303_00546.ncard_mem_maximalDivisorChain_eq_sum_totient`,
    `Papers.arxiv_2303_00546.ncard_isMaximalDivisorChain_rec`,
    `Papers.arxiv_2303_00546.ncard_isMaximalDivisorChain_prod_prime_pow`,
    `Papers.arxiv_2303_00546.powerHypergraph_zmod_size_of_squarefree`,
    `Papers.arxiv_2303_00546.powerHypergraph_zmod_size_prime_pow_mul_prime_pow`.

## Formalization Notes

None in this module (see `Papers.arxiv_2303_00546.PowerHamiltonian` for the Hamiltonicity
domain errata in Section 4.1).
-/

@[expose] public section

namespace Papers.arxiv_2303_00546

open scoped Hypergraph Nat

/-! ### 1. Example $\mathrm{Pow}_H(\mathbb{Z}_2 \times \mathbb{Z}_3)$ -/

section ExampleZMod2ProdZMod3

private def z23EdgeA : Set (Multiplicative (ZMod 2 × ZMod 3)) :=
  Multiplicative.ofAdd ''
    ({(0, 0), (1, 1), (1, 2), (0, 1), (0, 2)} : Set (ZMod 2 × ZMod 3))

private def z23EdgeB : Set (Multiplicative (ZMod 2 × ZMod 3)) :=
  Multiplicative.ofAdd ''
    ({(0, 0), (1, 1), (1, 2), (1, 0)} : Set (ZMod 2 × ZMod 3))

private lemma z23_isPowerComparable_iff (x y : ZMod 2 × ZMod 3) :
    IsPowerComparable (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔
      (∃ m : ℕ, m ∈ Finset.Icc 1 6 ∧ m • x = y) ∨
      (∃ n : ℕ, n ∈ Finset.Icc 1 6 ∧ n • y = x) := by
  have hsix : ∀ (z : ZMod 2 × ZMod 3), (6 : ℕ) • z = 0 := by decide
  have hmod : ∀ (z : ZMod 2 × ZMod 3) (m : ℕ), 0 < m →
      ∃ k ∈ Finset.Icc 1 6, k • z = m • z := by
    intro z m _
    by_cases h0 : m % 6 = 0
    · refine ⟨6, by simp, ?_⟩
      obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
      rw [mul_comm, mul_nsmul, hsix]
      simp [hsix]
    · refine ⟨m % 6,
        Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0, Nat.le_of_lt (Nat.mod_lt m (by omega))⟩, ?_⟩
      conv_rhs => rw [← Nat.div_add_mod m 6, add_nsmul, mul_comm 6 _, mul_nsmul, hsix]
      simp
  simp only [isPowerComparable_iff]
  constructor
  · rintro (⟨m, hm⟩ | ⟨n, hn⟩)
    · obtain ⟨k, hk, hkz⟩ := hmod x m m.pos
      left
      refine ⟨k, hk, ?_⟩
      have hm' : (m : ℕ) • x = y := by
        simpa [Semigroup.ppow_eq_pow] using congrArg Multiplicative.toAdd hm
      exact hkz.trans hm'
    · obtain ⟨k, hk, hkz⟩ := hmod y n n.pos
      right
      refine ⟨k, hk, ?_⟩
      have hn' : (n : ℕ) • y = x := by
        simpa [Semigroup.ppow_eq_pow] using congrArg Multiplicative.toAdd hn
      exact hkz.trans hn'
  · rintro (⟨m, hm, hmy⟩ | ⟨n, hn, hnx⟩)
    · left
      have hmpos : 0 < m := (Finset.mem_Icc.mp hm).1
      let m' : ℕ+ := ⟨m, hmpos⟩
      refine ⟨m', ?_⟩
      rw [Semigroup.ppow_eq_pow]
      exact Multiplicative.toAdd.injective (by simpa [m'] using hmy)
    · right
      have hnpos : 0 < n := (Finset.mem_Icc.mp hn).1
      let n' : ℕ+ := ⟨n, hnpos⟩
      refine ⟨n', ?_⟩
      rw [Semigroup.ppow_eq_pow]
      exact Multiplicative.toAdd.injective (by simpa [n'] using hnx)

private lemma z23_subset_eq_or_eq (S : Finset (ZMod 2 × ZMod 3))
    (hS : ∀ a ∈ S, ∀ b ∈ S,
      (∃ m ∈ Finset.Icc 1 6, m • a = b) ∨ (∃ n ∈ Finset.Icc 1 6, n • b = a)) :
    (∀ a ∈ S, a ∈ ({(0, 0), (1, 1), (1, 2), (0, 1), (0, 2)} : Finset (ZMod 2 × ZMod 3))) ∨
    (∀ a ∈ S, a ∈ ({(0, 0), (1, 1), (1, 2), (1, 0)} : Finset (ZMod 2 × ZMod 3))) := by
  have hdec1 : ∀ a : ZMod 2 × ZMod 3,
      ((∃ m ∈ Finset.Icc 1 6, m • a = (1, 0)) ∨ (∃ n ∈ Finset.Icc 1 6, n • (1, 0) = a)) →
      a ∈ ({(0, 0), (1, 1), (1, 2), (1, 0)} : Finset (ZMod 2 × ZMod 3)) := by
    intro a ha
    revert a ha
    decide
  have hdec2 : ∀ a : ZMod 2 × ZMod 3, a ≠ (1, 0) →
      a ∈ ({(0, 0), (1, 1), (1, 2), (0, 1), (0, 2)} : Finset (ZMod 2 × ZMod 3)) := by
    intro a ha
    revert a ha
    decide
  by_cases h10 : ((1, 0) : ZMod 2 × ZMod 3) ∈ S
  · exact Or.inr fun a ha ↦ hdec1 a (hS a ha (1, 0) h10)
  · exact Or.inl fun a ha ↦ hdec2 a fun h ↦ h10 (h ▸ ha)

private lemma z23_edgeA_clique :
    ∀ a ∈ z23EdgeA, ∀ b ∈ z23EdgeA, IsPowerComparable a b := by
  have hdec : ∀ a ∈ ({(0, 0), (1, 1), (1, 2), (0, 1), (0, 2)} : Finset (ZMod 2 × ZMod 3)),
      ∀ b ∈ ({(0, 0), (1, 1), (1, 2), (0, 1), (0, 2)} : Finset (ZMod 2 × ZMod 3)),
        (∃ m ∈ Finset.Icc 1 6, m • a = b) ∨ (∃ n ∈ Finset.Icc 1 6, n • b = a) := by
    decide
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  rw [z23_isPowerComparable_iff]
  exact hdec a (by simpa using ha) b (by simpa using hb)

private lemma z23_edgeB_clique :
    ∀ a ∈ z23EdgeB, ∀ b ∈ z23EdgeB, IsPowerComparable a b := by
  have hdec : ∀ a ∈ ({(0, 0), (1, 1), (1, 2), (1, 0)} : Finset (ZMod 2 × ZMod 3)),
      ∀ b ∈ ({(0, 0), (1, 1), (1, 2), (1, 0)} : Finset (ZMod 2 × ZMod 3)),
        (∃ m ∈ Finset.Icc 1 6, m • a = b) ∨ (∃ n ∈ Finset.Icc 1 6, n • b = a) := by
    decide
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  rw [z23_isPowerComparable_iff]
  exact hdec a (by simpa using ha) b (by simpa using hb)

/-- Explicit hyperedge set of `powerHypergraph (Multiplicative (ZMod 2 × ZMod 3))`, consisting of
the two maximal cliques `{(0,0), (1,1), (1,2), (0,1), (0,2)}` and
`{(0,0), (1,1), (1,2), (1,0)}` transferred via `Multiplicative.ofAdd`. -/
theorem powerHypergraph_zmod_two_prod_three_edgeSet :
    E(powerHypergraph (Multiplicative (ZMod 2 × ZMod 3))) =
      {Multiplicative.ofAdd ''
          ({(0, 0), (1, 1), (1, 2), (0, 1), (0, 2)} : Set (ZMod 2 × ZMod 3)),
       Multiplicative.ofAdd ''
          ({(0, 0), (1, 1), (1, 2), (1, 0)} : Set (ZMod 2 × ZMod 3))} := by
  change E(powerHypergraph (Multiplicative (ZMod 2 × ZMod 3))) = {z23EdgeA, z23EdgeB}
  ext E
  rw [mem_powerHypergraph_edgeSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hAB_not_sub : ¬ z23EdgeA ⊆ z23EdgeB := by
    intro h
    obtain ⟨x, hx, hx01⟩ := h ⟨(0, 1), by simp, rfl⟩
    have h01' : x = (0, 1) := Multiplicative.ofAdd.injective hx01
    subst h01'
    revert hx
    decide
  have hBA_not_sub : ¬ z23EdgeB ⊆ z23EdgeA := by
    intro h
    obtain ⟨x, hx, hx10⟩ := h ⟨(1, 0), by simp, rfl⟩
    have h10' : x = (1, 0) := Multiplicative.ofAdd.injective hx10
    subst h10'
    revert hx
    decide
  have hsub_of_clique : ∀ E' : Set (Multiplicative (ZMod 2 × ZMod 3)),
      (∀ a ∈ E', ∀ b ∈ E', IsPowerComparable a b) → E' ⊆ z23EdgeA ∨ E' ⊆ z23EdgeB := by
    intro E' hE'
    let S : Finset (ZMod 2 × ZMod 3) := (Multiplicative.ofAdd ⁻¹' E').toFinite.toFinset
    have hS : ∀ a ∈ S, ∀ b ∈ S,
        (∃ m ∈ Finset.Icc 1 6, m • a = b) ∨ (∃ n ∈ Finset.Icc 1 6, n • b = a) := by
      intro a ha b hb
      rw [Set.Finite.mem_toFinset, Set.mem_preimage] at ha hb
      exact (z23_isPowerComparable_iff a b).mp (hE' _ ha _ hb)
    rcases z23_subset_eq_or_eq S hS with hsubA | hsubB
    · left
      intro x hx
      have hmem : Multiplicative.toAdd x ∈ S := by
        rw [Set.Finite.mem_toFinset, Set.mem_preimage]
        simpa using hx
      exact ⟨Multiplicative.toAdd x, by simpa using hsubA _ hmem, rfl⟩
    · right
      intro x hx
      have hmem : Multiplicative.toAdd x ∈ S := by
        rw [Set.Finite.mem_toFinset, Set.mem_preimage]
        simpa using hx
      exact ⟨Multiplicative.toAdd x, by simpa using hsubB _ hmem, rfl⟩
  constructor
  · intro hE
    rcases hsub_of_clique E hE.prop with hEA | hEB
    · exact Or.inl (Set.Subset.antisymm hEA (hE.le_of_ge z23_edgeA_clique hEA))
    · exact Or.inr (Set.Subset.antisymm hEB (hE.le_of_ge z23_edgeB_clique hEB))
  · rintro (rfl | rfl)
    · refine ⟨z23_edgeA_clique, fun E' hE' hsub ↦ ?_⟩
      rcases hsub_of_clique E' hE' with hEA | hEB
      · exact hEA
      · exact (hAB_not_sub (hsub.trans hEB)).elim
    · refine ⟨z23_edgeB_clique, fun E' hE' hsub ↦ ?_⟩
      rcases hsub_of_clique E' hE' with hEA | hEB
      · exact (hBA_not_sub (hsub.trans hEA)).elim
      · exact hEB

end ExampleZMod2ProdZMod3

/-! ### 2. Finite Cyclic Group Order-Divisibility & Totient Counts -/

section FiniteCyclicOrderDivisibility

private lemma orderOf_dvd_of_mem_zpowers_aux {G : Type*} [Group G] {u v : G}
    (h : u ∈ Subgroup.zpowers v) : orderOf u ∣ orderOf v := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  rw [← orderOf_pow_natAbs]
  exact orderOf_pow_dvd k.natAbs

private lemma mem_zpowers_of_orderOf_dvd_of_isCyclic_aux {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {u v : G} (hdvd : orderOf u ∣ orderOf v) : u ∈ Subgroup.zpowers v := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hsub : (Subgroup.zpowers v : Set G).toFinset ⊆
      Finset.univ.filter (fun a : G ↦ a ^ orderOf v = 1) := by
    intro a ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ a, ?_⟩
    rw [Set.mem_toFinset] at ha
    exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_of_mem_zpowers_aux ha)
  have hcard : (Finset.univ.filter (fun a : G ↦ a ^ orderOf v = 1)).card ≤
      (Subgroup.zpowers v : Set G).toFinset.card := by
    calc
      (Finset.univ.filter (fun a : G ↦ a ^ orderOf v = 1)).card ≤ orderOf v :=
        IsCyclic.card_pow_eq_one_le (orderOf_pos v)
      _ = Nat.card (Subgroup.zpowers v) := (Nat.card_zpowers v).symm
      _ = (Subgroup.zpowers v : Set G).toFinset.card := by
        rw [Nat.card_eq_fintype_card, Set.toFinset_card]
        exact Fintype.card_congr (Equiv.refl _)
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hu : u ∈ Finset.univ.filter (fun a : G ↦ a ^ orderOf v = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, orderOf_dvd_iff_pow_eq_one.mp hdvd⟩
  rw [← heq, Set.mem_toFinset] at hu
  exact hu

private lemma exists_orderOf_eq_of_dvd_natCard {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {d : ℕ} (hd : d ∣ Nat.card G) : ∃ x : G, orderOf x = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  have hd0 : d ≠ 0 := by
    rintro rfl
    have h0 : Nat.card G = 0 := zero_dvd_iff.mp hd
    exact absurd h0 Nat.card_pos.ne'
  refine ⟨g ^ (Nat.card G / d), ?_⟩
  rw [orderOf_pow_of_dvd (Nat.div_pos (Nat.le_of_dvd Nat.card_pos hd) (Nat.pos_of_ne_zero hd0)).ne'
      (hg.symm ▸ Nat.div_dvd_of_dvd hd),
    hg, Nat.div_div_self hd Nat.card_pos.ne']

variable {G : Type*} [Group G] [Finite G] [IsCyclic G]

/-- In a finite cyclic group `G`, two elements `x, y : G` are power-comparable if and only if
the order of one divides the order of the other. -/
theorem isPowerComparable_iff_orderOf_dvd_of_isCyclic {x y : G} :
    IsPowerComparable x y ↔ orderOf x ∣ orderOf y ∨ orderOf y ∣ orderOf x := by
  rw [isPowerComparable_iff,
    exists_ppow_eq_iff_mem_zpowers_of_isOfFinOrder (isOfFinOrder_of_finite x),
    exists_ppow_eq_iff_mem_zpowers_of_isOfFinOrder (isOfFinOrder_of_finite y), or_comm]
  constructor
  · rintro (hxy | hyx)
    · exact Or.inl (orderOf_dvd_of_mem_zpowers_aux hxy)
    · exact Or.inr (orderOf_dvd_of_mem_zpowers_aux hyx)
  · rintro (hdvd | hdvd)
    · exact Or.inl (mem_zpowers_of_orderOf_dvd_of_isCyclic_aux hdvd)
    · exact Or.inr (mem_zpowers_of_orderOf_dvd_of_isCyclic_aux hdvd)

/-- Two elements `x, y : G` of a finite cyclic group `G` lie in a common hyperedge of
`powerHypergraph G` if and only if `orderOf x ∣ orderOf y ∨ orderOf y ∣ orderOf x`. -/
theorem mem_common_powerHypergraph_edge_iff_orderOf_dvd {x y : G} :
    (∃ E ∈ E(powerHypergraph G), x ∈ E ∧ y ∈ E) ↔
      orderOf x ∣ orderOf y ∨ orderOf y ∣ orderOf x := by
  constructor
  · rintro ⟨E, hE, hx, hy⟩
    rw [mem_powerHypergraph_edgeSet_iff] at hE
    exact isPowerComparable_iff_orderOf_dvd_of_isCyclic.mp (hE.prop x hx y hy)
  · intro h
    have hcomp : IsPowerComparable x y :=
      isPowerComparable_iff_orderOf_dvd_of_isCyclic.mpr h
    have hpair : ∀ a ∈ ({x, y} : Set G), ∀ b ∈ ({x, y} : Set G),
        IsPowerComparable a b := by
      rintro a (rfl | rfl) b (rfl | rfl)
      · exact isPowerComparable_refl _
      · exact hcomp
      · exact hcomp.symm
      · exact isPowerComparable_refl _
    obtain ⟨E, hE, hsub⟩ := exists_mem_powerHypergraph_of_pairwise hpair
    exact ⟨E, hE, hsub (Set.mem_insert x _), hsub (Set.mem_insert_of_mem x rfl)⟩

omit [Finite G] in
/-- In a finite cyclic group `G`, the set of distinct element orders has cardinality `d(|G|)`. -/
theorem card_image_orderOf_of_isCyclic [Fintype G] :
    (Finset.univ.image (orderOf (G := G))).card = (Fintype.card G).divisors.card := by
  classical
  have himg : Finset.univ.image (orderOf (G := G)) = (Fintype.card G).divisors := by
    ext d
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Nat.mem_divisors, ne_eq,
      Fintype.card_ne_zero, not_false_eq_true, and_true]
    constructor
    · rintro ⟨x, rfl⟩
      exact orderOf_dvd_card
    · intro hd
      rw [← Nat.card_eq_fintype_card] at hd
      exact exists_orderOf_eq_of_dvd_natCard hd
  rw [himg]

omit [Finite G] in
/-- In a finite cyclic group `G`, for every divisor `m ∣ Fintype.card G`, there are exactly
`Nat.totient m` elements of order `m`. -/
theorem card_filter_orderOf_eq_of_isCyclic [Fintype G] {m : ℕ} (hm : m ∣ Fintype.card G) :
    (Finset.univ.filter (fun x : G ↦ orderOf x = m)).card = Nat.totient m :=
  IsCyclic.card_orderOf_eq_totient hm

/-- Specialization of `card_image_orderOf_of_isCyclic` to `Multiplicative (ZMod n)`. -/
theorem card_image_orderOf_zmod (n : ℕ) [NeZero n] :
    (Finset.univ.image (orderOf (G := Multiplicative (ZMod n)))).card = n.divisors.card := by
  classical
  simpa [ZMod.card] using card_image_orderOf_of_isCyclic (G := Multiplicative (ZMod n))

/-- Specialization of `card_filter_orderOf_eq_of_isCyclic` to `Multiplicative (ZMod n)`. -/
theorem card_filter_orderOf_eq_zmod {n m : ℕ} [NeZero n] (hm : m ∣ n) :
    (Finset.univ.filter (fun x : Multiplicative (ZMod n) ↦ orderOf x = m)).card =
      Nat.totient m := by
  simpa [ZMod.card] using
    card_filter_orderOf_eq_of_isCyclic (G := Multiplicative (ZMod n))
      (by simpa [ZMod.card] using hm)

end FiniteCyclicOrderDivisibility

/-! ### 3. Maximal Divisor Chains and the Multinomial Hyperedge Count Theorem -/

section MaximalDivisorChain

/-- A set `C : Set ℕ` is a *maximal divisor chain* of `n : ℕ` if it is maximal (with respect to
inclusion) among chains under divisibility `(· ∣ ·)` inside `{d : ℕ | d ∣ n}`. -/
def IsMaximalDivisorChain (n : ℕ) (C : Set ℕ) : Prop :=
  Maximal (fun S : Set ℕ ↦ S ⊆ {d : ℕ | d ∣ n} ∧ IsChain (· ∣ ·) S) C

lemma isMaximalDivisorChain_def (n : ℕ) (C : Set ℕ) :
    IsMaximalDivisorChain n C ↔
      Maximal (fun S : Set ℕ ↦ S ⊆ {d : ℕ | d ∣ n} ∧ IsChain (· ∣ ·) S) C :=
  Iff.rfl

@[simp, grind =]
theorem isMaximalDivisorChain_iff {n : ℕ} {C : Set ℕ} :
    IsMaximalDivisorChain n C ↔
      Maximal (fun S : Set ℕ ↦ S ⊆ {d : ℕ | d ∣ n} ∧ IsChain (· ∣ ·) S) C :=
  Iff.rfl

/-- Every maximal divisor chain of a nonzero natural number `n` is a finite set. -/
theorem IsMaximalDivisorChain.finite {n : ℕ} (hn : n ≠ 0) {C : Set ℕ}
    (hC : IsMaximalDivisorChain n C) : C.Finite := by
  have hsub : C ⊆ (n.divisors : Set ℕ) := fun d hd ↦ by
    simpa [Nat.mem_divisors, hn] using hC.prop.1 hd
  exact (n.divisors.finite_toSet).subset hsub

private lemma one_mem_isMaximalDivisorChain {n : ℕ} {C : Set ℕ}
    (hC : IsMaximalDivisorChain n C) : 1 ∈ C := by
  have hsub : insert 1 C ⊆ {d : ℕ | d ∣ n} := by
    rintro d (rfl | hd)
    · exact one_dvd n
    · exact hC.prop.1 hd
  have hchain : IsChain (· ∣ ·) (insert 1 C) := by
    intro a ha b hb _
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact Or.inl dvd_rfl
    · exact Or.inl (one_dvd b)
    · exact Or.inr (one_dvd a)
    · exact hC.prop.2 ha hb (by assumption)
  exact hC.le_of_ge ⟨hsub, hchain⟩ (Set.subset_insert 1 C) (Set.mem_insert 1 C)

private lemma self_mem_isMaximalDivisorChain {n : ℕ} {C : Set ℕ}
    (hC : IsMaximalDivisorChain n C) : n ∈ C := by
  have hsub : insert n C ⊆ {d : ℕ | d ∣ n} := by
    rintro d (rfl | hd)
    · exact dvd_rfl
    · exact hC.prop.1 hd
  have hchain : IsChain (· ∣ ·) (insert n C) := by
    intro a ha b hb _
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact Or.inl dvd_rfl
    · exact Or.inr (hC.prop.1 hb)
    · exact Or.inl (hC.prop.1 ha)
    · exact hC.prop.2 ha hb (by assumption)
  exact hC.le_of_ge ⟨hsub, hchain⟩ (Set.subset_insert n C) (Set.mem_insert n C)

/-- The set of maximal divisor chains of `n = 1` is `{{1}}`. -/
theorem isMaximalDivisorChain_one_eq :
    {C : Set ℕ | IsMaximalDivisorChain 1 C} = {{1}} := by
  ext C
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hC
    ext d
    refine ⟨fun hd ↦ Nat.dvd_one.mp (hC.prop.1 hd), fun hd ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hd]
    exact one_mem_isMaximalDivisorChain hC
  · rintro rfl
    refine ⟨⟨fun d hd ↦ by simpa using hd, ?_⟩, fun S hS _ ↦ ?_⟩
    · intro a ha b hb hab
      rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb] at hab
      exact (hab rfl).elim
    · intro d hd
      exact Set.mem_singleton_iff.mpr (Nat.dvd_one.mp (hS.1 hd))

private lemma dvd_div_of_dvd_and_mem_chain_div {n p x : ℕ} (hn : 0 < n) (hpp : p.Prime)
    (hpn : p ∣ n) (hx : x ∣ n) (hx_ne : x ≠ n)
    (hchain : x ∣ n / p ∨ n / p ∣ x) : x ∣ n / p := by
  rcases hchain with hx_dvd | ⟨k, hk⟩
  · exact hx_dvd
  · have hnp_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hpn) hpp.pos
    have hpk_dvd : k ∣ p := by
      have hk' : (n / p) * (k * (n / x)) = (n / p) * p := by
        calc (n / p) * (k * (n / x)) = ((n / p) * k) * (n / x) := by ring
          _ = x * (n / x) := by rw [← hk]
          _ = n := Nat.mul_div_cancel' hx
          _ = (n / p) * p := (Nat.div_mul_cancel hpn).symm
      exact ⟨n / x, (Nat.mul_left_cancel hnp_pos hk').symm⟩
    rcases (Nat.dvd_prime hpp).mp hpk_dvd with hk1 | hkp
    · subst hk1
      simp only [mul_one] at hk
      exact hk ▸ dvd_rfl
    · subst hkp
      rw [Nat.div_mul_cancel hpn] at hk
      exact (hx_ne hk).elim

private lemma exists_prime_dvd_of_mem_isMaximalDivisorChain {n : ℕ} (hn : 1 < n) {C : Set ℕ}
    (hC : IsMaximalDivisorChain n C) :
    ∃ p ∈ n.primeFactors,
      (∀ d ∈ C, d ≠ n → d ∣ n / p) ∧ IsMaximalDivisorChain (n / p) (C \ {n}) := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hCfin := hC.finite hn0
  let C' : Finset ℕ := (hCfin.toFinset).erase n
  have h1mem : 1 ∈ C' := Finset.mem_erase.mpr
    ⟨by omega, hCfin.mem_toFinset.mpr (one_mem_isMaximalDivisorChain hC)⟩
  obtain ⟨m, hmC', hmmax⟩ := Finset.exists_max_image C' id ⟨1, h1mem⟩
  have hmC : m ∈ C := hCfin.mem_toFinset.mp (Finset.mem_erase.mp hmC').2
  have hm_ne : m ≠ n := (Finset.mem_erase.mp hmC').1
  have hm_dvd : m ∣ n := hC.prop.1 hmC
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd (by omega)
  have hquot_gt : 1 < n / m := by
    obtain ⟨k, hk⟩ := hm_dvd
    rcases eq_or_ne k 0 with rfl | hk0
    · simp at hk; omega
    · have hk1 : k ≠ 1 := by rintro rfl; simp at hk; exact hm_ne hk.symm
      rw [hk, Nat.mul_div_cancel_left _ hm_pos]
      omega
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hquot_gt.ne'
  have hpn : p ∣ n := hpdvd.trans (Nat.div_dvd_of_dvd hm_dvd)
  have hnp_dvd : n / p ∣ n := Nat.div_dvd_of_dvd hpn
  have hm_dvd_np : m ∣ n / p := by
    obtain ⟨k, hk⟩ := hpdvd
    have hk' : m * (p * k) = n := by
      calc m * (p * k) = m * (n / m) := by rw [hk]
        _ = n := Nat.mul_div_cancel' hm_dvd
    rw [← hk', Nat.mul_left_comm, Nat.mul_div_cancel_left _ hp.pos]
    exact dvd_mul_right m k
  have hC_dvd_m : ∀ d ∈ C, d ≠ n → d ∣ m := by
    intro d hd hdn
    have hd_le : d ≤ m := hmmax d (Finset.mem_erase.mpr ⟨hdn, hCfin.mem_toFinset.mpr hd⟩)
    rcases hC.prop.2.total hd hmC with h | h
    · exact h
    · have hmd_le := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (hC.prop.1 hd) (by omega)) h
      have hmd : m = d := Nat.le_antisymm hmd_le hd_le
      rw [hmd]
  have hm_eq_np : m = n / p := by
    by_contra hne
    have hnp_sub : insert (n / p) C ⊆ {d : ℕ | d ∣ n} := by
      rintro d (rfl | hd)
      · exact hnp_dvd
      · exact hC.prop.1 hd
    have hnp_chain : IsChain (· ∣ ·) (insert (n / p) C) := by
      intro a ha b hb hab
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab rfl).elim
      · by_cases hbn : b = n
        · subst hbn; exact Or.inl hnp_dvd
        · exact Or.inr ((hC_dvd_m b hb hbn).trans hm_dvd_np)
      · by_cases han : a = n
        · subst han; exact Or.inr hnp_dvd
        · exact Or.inl ((hC_dvd_m a ha han).trans hm_dvd_np)
      · exact hC.prop.2 ha hb hab
    have hnp_mem : n / p ∈ C :=
      hC.le_of_ge ⟨hnp_sub, hnp_chain⟩ (Set.subset_insert _ _) (Set.mem_insert _ _)
    have hnp_ne : n / p ≠ n := (Nat.div_lt_self (by omega) hp.one_lt).ne
    have hle1 : n / p ≤ m :=
      hmmax (n / p) (Finset.mem_erase.mpr ⟨hnp_ne, hCfin.mem_toFinset.mpr hnp_mem⟩)
    have hle2 : m ≤ n / p :=
      Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos) hm_dvd_np
    exact hne (Nat.le_antisymm hle2 hle1)
  have hC_dvd_np : ∀ d ∈ C, d ≠ n → d ∣ n / p := fun d hd hdn ↦ hm_eq_np ▸ hC_dvd_m d hd hdn
  refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩, hC_dvd_np, ?_⟩
  refine ⟨⟨fun d hd ↦ hC_dvd_np d hd.1 hd.2, hC.prop.2.mono Set.sdiff_subset⟩, ?_⟩
  intro S hS hCsub d hd
  have hSsub_n : insert n S ⊆ {k : ℕ | k ∣ n} := by
    rintro k (rfl | hk)
    · exact dvd_rfl
    · exact (hS.1 hk).trans hnp_dvd
  have hSchain : IsChain (· ∣ ·) (insert n S) := by
    intro a ha b hb hab
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · exact Or.inr ((hS.1 hb).trans hnp_dvd)
    · exact Or.inl ((hS.1 ha).trans hnp_dvd)
    · exact hS.2 ha hb hab
  have hCsub' : C ⊆ insert n S := by
    intro x hx
    by_cases hxn : x = n
    · exact hxn ▸ Set.mem_insert n S
    · exact Set.mem_insert_of_mem n (hCsub ⟨hx, hxn⟩)
  have hmem : d ∈ C := hC.le_of_ge ⟨hSsub_n, hSchain⟩ hCsub' (Set.mem_insert_of_mem n hd)
  have hd_le : d ≤ n / p :=
    Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos) (hS.1 hd)
  have hlt : n / p < n := Nat.div_lt_self (by omega) hp.one_lt
  exact ⟨hmem, fun hdn ↦ lt_irrefl d (hd_le.trans_lt (hdn ▸ hlt))⟩

private lemma insert_mem_isMaximalDivisorChain_of_prime_dvd {n p : ℕ} (hn : 1 < n)
    (hp : p ∈ n.primeFactors) {C' : Set ℕ} (hC' : IsMaximalDivisorChain (n / p) C') :
    IsMaximalDivisorChain n (insert n C') ∧ n ∉ C' := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hnp_dvd : n / p ∣ n := Nat.div_dvd_of_dvd hpn
  have hnp_lt : n / p < n := Nat.div_lt_self (by omega) hpp.one_lt
  have hn_notMem : n ∉ C' := fun hnC' ↦ by
    have hle : n ≤ n / p := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hpp.pos)
      (hC'.prop.1 hnC')
    omega
  have hsub : insert n C' ⊆ {d : ℕ | d ∣ n} := by
    rintro d (rfl | hd)
    · exact dvd_rfl
    · exact (hC'.prop.1 hd).trans hnp_dvd
  have hchain : IsChain (· ∣ ·) (insert n C') := by
    intro a ha b hb hab
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · exact Or.inr ((hC'.prop.1 hb).trans hnp_dvd)
    · exact Or.inl ((hC'.prop.1 ha).trans hnp_dvd)
    · exact hC'.prop.2 ha hb hab
  refine ⟨⟨⟨hsub, hchain⟩, fun S hS hle d hd ↦ ?_⟩, hn_notMem⟩
  by_cases hdn : d = n
  · exact hdn ▸ Set.mem_insert n C'
  · have hnp_mem : n / p ∈ C' :=
      self_mem_isMaximalDivisorChain hC'
    have hnp_mem_S : n / p ∈ S := hle (Set.mem_insert_of_mem n hnp_mem)
    have hSdiff_sub : S \ {n} ⊆ {k : ℕ | k ∣ n / p} := by
      intro x hx
      exact dvd_div_of_dvd_and_mem_chain_div (by omega) hpp hpn (hS.1 hx.1) hx.2
        (hS.2.total hx.1 hnp_mem_S)
    have hCsub' : C' ⊆ S \ {n} := fun x hx ↦
      ⟨hle (Set.mem_insert_of_mem n hx), fun hxn ↦ hn_notMem (hxn ▸ hx)⟩
    exact Set.mem_insert_of_mem n
      (hC'.le_of_ge ⟨hSdiff_sub, hS.2.mono Set.sdiff_subset⟩ hCsub' ⟨hd, hdn⟩)

private lemma eq_of_isMaximalDivisorChain_dvd_np {n p : ℕ} (hn : 1 < n) (hp : p ∈ n.primeFactors)
    {C : Set ℕ} (hC : IsMaximalDivisorChain n C) (hdvd : ∀ d ∈ C, d ≠ n → d ∣ n / p) :
    IsMaximalDivisorChain (n / p) (C \ {n}) := by
  refine ⟨⟨fun d hd ↦ hdvd d hd.1 hd.2, hC.prop.2.mono Set.sdiff_subset⟩, fun S hS hle d hd ↦ ?_⟩
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hnp_dvd : n / p ∣ n := Nat.div_dvd_of_dvd hpn
  have hnp_lt : n / p < n := Nat.div_lt_self (by omega) hpp.one_lt
  have hSsub : insert n S ⊆ {k : ℕ | k ∣ n} := by
    rintro k (rfl | hk)
    · exact dvd_rfl
    · exact (hS.1 hk).trans hnp_dvd
  have hSchain : IsChain (· ∣ ·) (insert n S) := by
    intro a ha b hb hab
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · exact Or.inr ((hS.1 hb).trans hnp_dvd)
    · exact Or.inl ((hS.1 ha).trans hnp_dvd)
    · exact hS.2 ha hb hab
  have hCle : C ⊆ insert n S := by
    intro x hx
    by_cases hxn : x = n
    · exact hxn ▸ Set.mem_insert n S
    · exact Set.mem_insert_of_mem n (hle ⟨hx, hxn⟩)
  have hdC : d ∈ C :=
    hC.le_of_ge ⟨hSsub, hSchain⟩ hCle (Set.mem_insert_of_mem n hd)
  have hd_le : d ≤ n / p :=
    Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hpp.pos) (hS.1 hd)
  exact ⟨hdC, fun hdn ↦ lt_irrefl d (hd_le.trans_lt (hdn ▸ hnp_lt))⟩

private lemma isMaximalDivisorChain_finite_set (n : ℕ) (hn : n ≠ 0) :
    {C : Set ℕ | IsMaximalDivisorChain n C}.Finite := by
  have hsub : {C : Set ℕ | IsMaximalDivisorChain n C} ⊆ Set.powerset (n.divisors : Set ℕ) := by
    intro C hC d hd
    have hC' : IsMaximalDivisorChain n C := hC
    simpa [Nat.mem_divisors, hn] using hC'.prop.1 hd
  exact (n.divisors.finite_toSet.powerset).subset hsub

/-- Recurrence relation for the number of maximal divisor chains of `n`:
`{C : Set ℕ | IsMaximalDivisorChain n C}.ncard =
  ∑ p ∈ n.primeFactors, {C : Set ℕ | IsMaximalDivisorChain (n / p) C}.ncard` for `1 < n`. -/
theorem ncard_isMaximalDivisorChain_rec {n : ℕ} (hn : 1 < n) :
    {C : Set ℕ | IsMaximalDivisorChain n C}.ncard =
      ∑ p ∈ n.primeFactors, {C : Set ℕ | IsMaximalDivisorChain (n / p) C}.ncard := by
  classical
  have hn0 : n ≠ 0 := by omega
  let S (p : ℕ) : Set (Set ℕ) :=
    {C : Set ℕ | IsMaximalDivisorChain n C ∧ ∀ d ∈ C, d ≠ n → d ∣ n / p}
  have hSunion : {C : Set ℕ | IsMaximalDivisorChain n C} =
      ⋃ p ∈ n.primeFactors, S p := by
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S]
    constructor
    · intro hC
      obtain ⟨p, hp, hdvd, -⟩ := exists_prime_dvd_of_mem_isMaximalDivisorChain hn hC
      exact ⟨p, hp, hC, hdvd⟩
    · rintro ⟨p, -, hC, -⟩
      exact hC
  have hSdisj : Set.PairwiseDisjoint (n.primeFactors : Set ℕ) S := by
    intro p hp q hq hpq
    rw [Function.onFun, Set.disjoint_left]
    intro C hCp hCq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    have hnq_pos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqn) hqp.pos
    have hCnp : IsMaximalDivisorChain (n / p) (C \ {n}) :=
      eq_of_isMaximalDivisorChain_dvd_np hn hp hCp.1 hCp.2
    have hCnq : IsMaximalDivisorChain (n / q) (C \ {n}) :=
      eq_of_isMaximalDivisorChain_dvd_np hn hq hCq.1 hCq.2
    have heq : n / p = n / q := Nat.dvd_antisymm
      (hCnq.prop.1 (self_mem_isMaximalDivisorChain hCnp))
      (hCnp.prop.1 (self_mem_isMaximalDivisorChain hCnq))
    have hmul : (n / p) * p = (n / q) * q :=
      (Nat.div_mul_cancel hpn).trans (Nat.div_mul_cancel hqn).symm
    rw [heq] at hmul
    exact hpq (Nat.mul_left_cancel hnq_pos hmul)
  have hScard : ∀ p ∈ n.primeFactors,
      (S p).ncard = {C : Set ℕ | IsMaximalDivisorChain (n / p) C}.ncard := by
    intro p hp
    let f : Set ℕ → Set ℕ := fun C' ↦ insert n C'
    have himg : f '' {C' : Set ℕ | IsMaximalDivisorChain (n / p) C'} = S p := by
      ext C
      simp only [Set.mem_image, Set.mem_ofPred_eq, S, f]
      constructor
      · rintro ⟨C', hC', rfl⟩
        obtain ⟨hins, -⟩ := insert_mem_isMaximalDivisorChain_of_prime_dvd hn hp hC'
        refine ⟨hins, fun d hd hdn ↦ ?_⟩
        rcases Set.mem_insert_iff.mp hd with rfl | hd'
        · exact (hdn rfl).elim
        · exact hC'.prop.1 hd'
      · rintro ⟨hC, hdvd⟩
        refine ⟨C \ {n}, eq_of_isMaximalDivisorChain_dvd_np hn hp hC hdvd, ?_⟩
        ext x
        simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | hx)
          · exact self_mem_isMaximalDivisorChain hC
          · exact hx.1
        · intro hx
          by_cases hxn : x = n
          · exact Or.inl hxn
          · exact Or.inr ⟨hx, hxn⟩
    have hinj : Set.InjOn f {C' : Set ℕ | IsMaximalDivisorChain (n / p) C'} := by
      intro C₁ hC₁ C₂ hC₂ heq
      have h1 : n ∉ C₁ := (insert_mem_isMaximalDivisorChain_of_prime_dvd hn hp hC₁).2
      have h2 : n ∉ C₂ := (insert_mem_isMaximalDivisorChain_of_prime_dvd hn hp hC₂).2
      have heq' : insert n C₁ \ {n} = insert n C₂ \ {n} := congrArg (· \ {n}) heq
      simpa [h1, h2] using heq'
    have hfin_np : {C' : Set ℕ | IsMaximalDivisorChain (n / p) C'}.Finite :=
      isMaximalDivisorChain_finite_set (n / p)
        (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
          (Nat.prime_of_mem_primeFactors hp).pos).ne'
    have hfin_S : (S p).Finite := (isMaximalDivisorChain_finite_set n hn0).subset fun _ h ↦ h.1
    rw [← himg, Set.ncard_eq_toFinset_card _ (hfin_np.image f),
      Set.ncard_eq_toFinset_card _ hfin_np]
    have himg_fin : (hfin_np.image f).toFinset = hfin_np.toFinset.image f := by
      ext y
      simp
    rw [himg_fin, Finset.card_image_of_injOn]
    intro x hx y hy h
    exact hinj (hfin_np.mem_toFinset.mp hx) (hfin_np.mem_toFinset.mp hy) h
  have hfin_all : ∀ p ∈ n.primeFactors, (S p).Finite := fun p _ ↦
    (isMaximalDivisorChain_finite_set n hn0).subset fun _ h ↦ h.1
  let T : Finset ℕ := n.primeFactors
  have hfin_union : (⋃ p ∈ n.primeFactors, S p).Finite :=
    T.finite_toSet.biUnion fun p hp ↦ hfin_all p hp
  have htoFinset : hfin_union.toFinset =
      T.biUnion (fun p ↦ (isMaximalDivisorChain_finite_set n hn0).toFinset.filter (· ∈ S p)) := by
    ext C
    simp only [Set.Finite.mem_toFinset, Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_filter, T]
    constructor
    · rintro ⟨p, hp, hC⟩
      exact ⟨p, hp, hC.1, hC⟩
    · rintro ⟨p, hp, -, hC⟩
      exact ⟨p, hp, hC⟩
  have hdisj_fin : Set.PairwiseDisjoint (T : Set ℕ)
      (fun p ↦ (isMaximalDivisorChain_finite_set n hn0).toFinset.filter (· ∈ S p)) := by
    intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro C hCp hCq
    simp only [Finset.mem_filter] at hCp hCq
    exact (Set.disjoint_left.mp (hSdisj hp hq hpq)) hCp.2 hCq.2
  rw [hSunion, Set.ncard_eq_toFinset_card _ hfin_union, htoFinset,
    Finset.card_biUnion hdisj_fin]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hEq : (isMaximalDivisorChain_finite_set n hn0).toFinset.filter (· ∈ S p) =
      (hfin_all p hp).toFinset := by
    ext C
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
  rw [hEq, ← Set.ncard_eq_toFinset_card (S p) (hfin_all p hp), hScard p hp]

private lemma multinomial_univ_rec :
    ∀ k : ℕ, ∀ {s : ℕ} (a : Fin s → ℕ), ∑ i, a i = k → k ≠ 0 →
      Nat.multinomial Finset.univ a =
        ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < a i),
          Nat.multinomial Finset.univ (Function.update a i (a i - 1)) := by
  intro k
  cases k with
  | zero => intro _ _ _ h; exact (h rfl).elim
  | succ k =>
    intro s a hsum _
    have hmul : (∏ i : Fin s, (a i)!) * Nat.multinomial Finset.univ a =
        (∏ i : Fin s, (a i)!) *
          ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < a i),
            Nat.multinomial Finset.univ (Function.update a i (a i - 1)) := by
      rw [Nat.multinomial_spec, hsum, Nat.factorial_succ, Finset.mul_sum]
      have hterm : ∀ i ∈ Finset.univ.filter (fun i ↦ 0 < a i),
          (∏ j : Fin s, (a j)!) * Nat.multinomial Finset.univ (Function.update a i (a i - 1)) =
            a i * k ! := by
        intro i hi
        have hi_pos : 0 < a i := (Finset.mem_filter.mp hi).2
        let b := Function.update a i (a i - 1)
        have hsplit_a := Finset.mul_prod_erase Finset.univ (fun j ↦ (a j)!) (Finset.mem_univ i)
        have hsplit_b := Finset.mul_prod_erase Finset.univ (fun j ↦ (b j)!) (Finset.mem_univ i)
        have hrest : ∏ j ∈ Finset.univ.erase i, (a j)! = ∏ j ∈ Finset.univ.erase i, (b j)! := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          dsimp only [b]
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        have hfac_i : (a i)! = a i * (b i)! := by
          have hb_i : b i = a i - 1 := Function.update_self i (a i - 1) a
          rw [hb_i]
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos.ne'
          simp [hm, Nat.factorial_succ]
        have hsumb : ∑ j : Fin s, b j = k := by
          have h1 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
          have h2 := Finset.add_sum_erase Finset.univ b (Finset.mem_univ i)
          have hrest_s : ∑ j ∈ Finset.univ.erase i, a j = ∑ j ∈ Finset.univ.erase i, b j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            dsimp only [b]
            rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
          have hb_i : b i = a i - 1 := Function.update_self i (a i - 1) a
          omega
        calc (∏ j : Fin s, (a j)!) * Nat.multinomial Finset.univ b
            = a i * (b i)! *
                ((∏ j ∈ Finset.univ.erase i, (b j)!) * Nat.multinomial Finset.univ b) := by
                rw [← hsplit_a, hfac_i, hrest]; ring
          _ = a i *
                (((b i)! * ∏ j ∈ Finset.univ.erase i, (b j)!) * Nat.multinomial Finset.univ b) := by
                ring
          _ = a i * ((∏ j : Fin s, (b j)!) * Nat.multinomial Finset.univ b) := by
                rw [hsplit_b]
          _ = a i * k ! := by rw [Nat.multinomial_spec, hsumb]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hsum_filt : ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ 0 < a i), a i = k + 1 := by
        rw [← hsum]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
        exact hi
      rw [hsum_filt]
    exact Nat.mul_left_cancel (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (a i)) hmul

/-- **Multinomial Formula for Maximal Divisor Chains**: if `p : Fin s → ℕ` lists `s` pairwise
distinct primes and `n = ∏ i, p i ^ a i`, then the number of maximal divisor chains of `n` equals
`Nat.multinomial Finset.univ a`. -/
theorem ncard_isMaximalDivisorChain_prod_prime_pow :
    ∀ {s : ℕ} (p : Fin s → ℕ) (a : Fin s → ℕ),
      (∀ i, (p i).Prime) → Function.Injective p →
      {C : Set ℕ | IsMaximalDivisorChain (∏ i, p i ^ a i) C}.ncard =
        Nat.multinomial Finset.univ a := by
  intro s p a hp hinj
  have hmain : ∀ k : ℕ, ∀ (a' : Fin s → ℕ), ∑ i, a' i = k →
      {C : Set ℕ | IsMaximalDivisorChain (∏ i, p i ^ a' i) C}.ncard =
        Nat.multinomial Finset.univ a' := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro a' hsum
      rcases eq_or_ne k 0 with rfl | hk0
      · have ha0 : ∀ i, a' i = 0 := fun i ↦
          Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a' j))
            (Finset.mem_univ i)).trans hsum.le)
        have hprod : ∏ i, p i ^ a' i = 1 := Finset.prod_eq_one fun i _ ↦ by simp [ha0 i]
        rw [hprod, isMaximalDivisorChain_one_eq, Set.ncard_singleton]
        simp [Nat.multinomial, ha0]
      · have hk_gt : 1 < ∏ i, p i ^ a' i := by
          have hex : ∃ i, 0 < a' i := by
            by_contra! hzero
            have h0 : ∑ i, a' i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hzero i)
            exact hk0 (hsum.symm.trans h0)
          obtain ⟨i₀, hi₀⟩ := hex
          have hpos : ∀ i : Fin s, 1 ≤ p i ^ a' i := fun i ↦
            Nat.succ_le_of_lt (pow_pos (hp i).pos _)
          exact (one_lt_pow₀ (hp i₀).one_lt hi₀.ne').trans_le
            (Finset.single_le_prod (f := fun i ↦ p i ^ a' i)
              (fun i _ ↦ hpos i) (Finset.mem_univ i₀))
        rw [ncard_isMaximalDivisorChain_rec hk_gt]
        let supp : Finset (Fin s) := Finset.univ.filter (fun i ↦ 0 < a' i)
        have hpf : (∏ i, p i ^ a' i).primeFactors = supp.image p := by
          ext q
          simp only [Nat.mem_primeFactors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, supp]
          have hprod_ne : (∏ i, p i ^ a' i) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hp i).ne_zero
          constructor
          · rintro ⟨hq, hqdvd, -⟩
            obtain ⟨i, -, hqpow⟩ := hq.prime.exists_mem_finset_dvd hqdvd
            have hqp : q = p i :=
              (Nat.prime_dvd_prime_iff_eq hq (hp i)).mp (hq.dvd_of_dvd_pow hqpow)
            have hpos : 0 < a' i := by
              by_contra! ha0
              have ha0' : a' i = 0 := Nat.eq_zero_of_le_zero ha0
              rw [ha0', pow_zero] at hqpow
              exact hq.ne_one (Nat.dvd_one.mp hqpow)
            exact ⟨i, hpos, hqp.symm⟩
          · rintro ⟨i, hi, rfl⟩
            exact ⟨hp i,
              (dvd_pow_self _ hi.ne').trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)),
              hprod_ne⟩
        rw [hpf, Finset.sum_image (fun i _ j _ h ↦ hinj h),
          multinomial_univ_rec k a' hsum hk0]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_pos : 0 < a' i := (Finset.mem_filter.mp hi).2
        let b := Function.update a' i (a' i - 1)
        have hdiv : (∏ j, p j ^ a' j) / p i = ∏ j, p j ^ b j := by
          have hsplit := Finset.mul_prod_erase Finset.univ (fun j ↦ p j ^ a' j)
            (Finset.mem_univ i)
          have hsplit_b := Finset.mul_prod_erase Finset.univ (fun j ↦ p j ^ b j)
            (Finset.mem_univ i)
          have hrest : ∏ j ∈ Finset.univ.erase i, p j ^ a' j =
              ∏ j ∈ Finset.univ.erase i, p j ^ b j := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            dsimp only [b]
            rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
          have hpow_i : p i ^ a' i = p i * p i ^ b i := by
            have hb_i : b i = a' i - 1 := Function.update_self i (a' i - 1) a'
            rw [hb_i]
            conv_lhs => rw [← Nat.sub_add_cancel hi_pos, pow_succ']
          rw [← hsplit, hpow_i, mul_assoc, Nat.mul_div_cancel_left _ (hp i).pos,
            hrest, hsplit_b]
        have hsumb : ∑ j, b j = k - 1 := by
          have h1 := Finset.add_sum_erase Finset.univ a' (Finset.mem_univ i)
          have h2 := Finset.add_sum_erase Finset.univ b (Finset.mem_univ i)
          have hrest : ∑ j ∈ Finset.univ.erase i, a' j = ∑ j ∈ Finset.univ.erase i, b j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            dsimp only [b]
            rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
          have hb_i : b i = a' i - 1 := Function.update_self i (a' i - 1) a'
          omega
        rw [hdiv]
        exact ih (k - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos) b hsumb
  exact hmain (∑ i, a i) a rfl

/-- Arbitrary positive integer `n` (`n ≠ 0`) multinomial formula via `n.primeFactors` and
`n.factorization`. -/
theorem ncard_isMaximalDivisorChain_eq_multinomial_factorization {n : ℕ} (hn : n ≠ 0) :
    {C : Set ℕ | IsMaximalDivisorChain n C}.ncard =
      Nat.multinomial n.primeFactors n.factorization := by
  classical
  let e : Fin n.primeFactors.card ≃ n.primeFactors := (Finset.equivFin n.primeFactors).symm
  let p : Fin n.primeFactors.card → ℕ := fun i ↦ (e i : ℕ)
  let a : Fin n.primeFactors.card → ℕ := fun i ↦ n.factorization (e i : ℕ)
  have hp : ∀ i, (p i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (e i).2
  have hinj : Function.Injective p := fun i j hij ↦ e.injective (Subtype.ext hij)
  have hn_eq : n = ∏ i, p i ^ a i := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    rw [← Finset.prod_coe_sort n.primeFactors]
    exact (Fintype.prod_equiv e (fun i : Fin n.primeFactors.card ↦ p i ^ a i)
      (fun x : n.primeFactors ↦ (x : ℕ) ^ n.factorization (x : ℕ)) (fun _ ↦ rfl)).symm
  have hmult : Nat.multinomial Finset.univ a = Nat.multinomial n.primeFactors n.factorization := by
    rw [Nat.multinomial, Nat.multinomial, ← Finset.sum_coe_sort n.primeFactors,
      ← Finset.prod_coe_sort n.primeFactors]
    rw [Fintype.sum_equiv e (fun i ↦ a i) (fun x : n.primeFactors ↦ n.factorization (x : ℕ))
        (fun _ ↦ rfl),
      Fintype.prod_equiv e (fun i ↦ (a i)!) (fun x : n.primeFactors ↦ (n.factorization (x : ℕ))!)
        (fun _ ↦ rfl)]
  rw [← hmult, ← ncard_isMaximalDivisorChain_prod_prime_pow p a hp hinj]
  exact congrArg (fun m ↦ {C : Set ℕ | IsMaximalDivisorChain m C}.ncard) hn_eq

end MaximalDivisorChain

section CyclicHyperedgeBijection

variable {G : Type*} [Group G] [Finite G] [IsCyclic G]

/-- For a finite cyclic group `G`, the set of orders of elements in any hyperedge
`E ∈ E(powerHypergraph G)` is a maximal divisor chain of `Nat.card G`. -/
theorem orderOf_image_isMaximalDivisorChain {E : Set G}
    (hE : E ∈ E(powerHypergraph G)) :
    IsMaximalDivisorChain (Nat.card G) (orderOf '' E) := by
  rw [mem_powerHypergraph_edgeSet_iff] at hE
  have hsub : orderOf '' E ⊆ {d : ℕ | d ∣ Nat.card G} := by
    rintro d ⟨x, -, rfl⟩
    exact orderOf_dvd_natCard x
  have hchain : IsChain (· ∣ ·) (orderOf '' E) := by
    rintro d₁ ⟨x, hx, rfl⟩ d₂ ⟨y, hy, rfl⟩ _
    exact isPowerComparable_iff_orderOf_dvd_of_isCyclic.mp (hE.prop x hx y hy)
  refine ⟨⟨hsub, hchain⟩, fun S hS hle d hd ↦ ?_⟩
  obtain ⟨z, hz⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) (hS.1 hd)
  let E' : Set G := {x : G | orderOf x ∈ S}
  have hEE' : E ⊆ E' := fun x hx ↦ hle ⟨x, hx, rfl⟩
  have hE'clique : ∀ a ∈ E', ∀ b ∈ E', IsPowerComparable a b := by
    intro a ha b hb
    rw [isPowerComparable_iff_orderOf_dvd_of_isCyclic]
    by_cases hord : orderOf a = orderOf b
    · exact Or.inl (hord ▸ dvd_rfl)
    · exact hS.2 ha hb hord
  have hzE' : z ∈ E' := by simpa [E', hz] using hd
  have hzE : z ∈ E := hE.le_of_ge hE'clique hEE' hzE'
  exact ⟨z, hzE, hz⟩

/-- For a finite cyclic group `G`, the preimage `{x : G | orderOf x ∈ C}` of any maximal divisor
chain `C` of `Nat.card G` is a hyperedge of `powerHypergraph G`. -/
theorem preimage_orderOf_mem_powerHypergraph {C : Set ℕ}
    (hC : IsMaximalDivisorChain (Nat.card G) C) :
    {x : G | orderOf x ∈ C} ∈ E(powerHypergraph G) := by
  rw [mem_powerHypergraph_edgeSet_iff]
  have hclique : ∀ a ∈ {x : G | orderOf x ∈ C}, ∀ b ∈ {x : G | orderOf x ∈ C},
      IsPowerComparable a b := by
    intro a ha b hb
    rw [isPowerComparable_iff_orderOf_dvd_of_isCyclic]
    by_cases hord : orderOf a = orderOf b
    · exact Or.inl (hord ▸ dvd_rfl)
    · exact hC.prop.2 ha hb hord
  refine ⟨hclique, fun E' hE' hsub x hx ↦ ?_⟩
  have hSsub : orderOf '' E' ⊆ {d : ℕ | d ∣ Nat.card G} := by
    rintro d ⟨y, -, rfl⟩
    exact orderOf_dvd_natCard y
  have hSchain : IsChain (· ∣ ·) (orderOf '' E') := by
    rintro d₁ ⟨a, ha, rfl⟩ d₂ ⟨b, hb, rfl⟩ _
    exact isPowerComparable_iff_orderOf_dvd_of_isCyclic.mp (hE' a ha b hb)
  have hCS : C ⊆ orderOf '' E' := by
    intro d hd
    obtain ⟨z, hz⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) (hC.prop.1 hd)
    exact ⟨z, hsub (by simpa [hz] using hd), hz⟩
  exact hC.le_of_ge ⟨hSsub, hSchain⟩ hCS ⟨x, hx, rfl⟩

variable (G) in
/-- Explicit bijection between hyperedges of `powerHypergraph G` and maximal divisor chains of
`Nat.card G`, sending `E ↦ orderOf '' E` with inverse `C ↦ {x : G | orderOf x ∈ C}`. -/
noncomputable def powerHypergraphEdgeEquivMaximalDivisorChain :
    E(powerHypergraph G) ≃ {C : Set ℕ // IsMaximalDivisorChain (Nat.card G) C} where
  toFun E := ⟨orderOf '' E.1, orderOf_image_isMaximalDivisorChain E.2⟩
  invFun C := ⟨{x : G | orderOf x ∈ C.1}, preimage_orderOf_mem_powerHypergraph C.2⟩
  left_inv E := by
    apply Subtype.ext
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hE := E.2
      rw [mem_powerHypergraph_edgeSet_iff] at hE
      have hclique : ∀ a ∈ insert x E.1, ∀ b ∈ insert x E.1,
          IsPowerComparable a b := by
        intro a ha b hb
        rw [isPowerComparable_iff_orderOf_dvd_of_isCyclic]
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact Or.inl dvd_rfl
        · rw [← hyx]
          exact isPowerComparable_iff_orderOf_dvd_of_isCyclic.mp (hE.prop y hy b hb)
        · rw [← hyx]
          exact isPowerComparable_iff_orderOf_dvd_of_isCyclic.mp (hE.prop a ha y hy)
        · exact isPowerComparable_iff_orderOf_dvd_of_isCyclic.mp (hE.prop a ha b hb)
      exact hE.le_of_ge hclique (Set.subset_insert x E.1) (Set.mem_insert x E.1)
    · intro hx
      exact ⟨x, hx, rfl⟩
  right_inv C := by
    apply Subtype.ext
    ext d
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hd
      obtain ⟨z, hz⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) (C.2.prop.1 hd)
      exact ⟨z, hz ▸ hd, hz⟩

lemma powerHypergraphEdgeEquivMaximalDivisorChain_def (E : E(powerHypergraph G)) :
    (powerHypergraphEdgeEquivMaximalDivisorChain G E).1 = orderOf '' E.1 := rfl

@[simp, grind =]
theorem powerHypergraphEdgeEquivMaximalDivisorChain_apply (E : E(powerHypergraph G)) :
    (powerHypergraphEdgeEquivMaximalDivisorChain G E : Set ℕ) = orderOf '' E.1 := rfl

@[simp, grind =]
theorem powerHypergraphEdgeEquivMaximalDivisorChain_symm_apply
    (C : {C : Set ℕ // IsMaximalDivisorChain (Nat.card G) C}) :
    ((powerHypergraphEdgeEquivMaximalDivisorChain G).symm C : Set G) =
      {x : G | orderOf x ∈ C.1} := rfl

variable (G) in
/-- For a finite cyclic group `G`, the number of hyperedges of `powerHypergraph G` equals
the number of maximal divisor chains of `Nat.card G`. -/
theorem powerHypergraph_size_eq_ncard_isMaximalDivisorChain :
    (powerHypergraph G).size =
      {C : Set ℕ | IsMaximalDivisorChain (Nat.card G) C}.ncard := by
  rw [Hypergraph.size_def]
  exact Set.ncard_congr' (powerHypergraphEdgeEquivMaximalDivisorChain G)

/-- Specialization of `powerHypergraph_size_eq_ncard_isMaximalDivisorChain` to
`Multiplicative (ZMod n)` (`[NeZero n]`). -/
theorem powerHypergraph_zmod_size_eq_ncard_isMaximalDivisorChain (n : ℕ) [NeZero n] :
    (powerHypergraph (Multiplicative (ZMod n))).size =
      {C : Set ℕ | IsMaximalDivisorChain n C}.ncard := by
  have hcard : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  simpa [hcard] using
    powerHypergraph_size_eq_ncard_isMaximalDivisorChain (Multiplicative (ZMod n))

/-- Cardinality of the hyperedge `(powerHypergraphEdgeEquivMaximalDivisorChain G).symm ⟨C, hC⟩`
corresponding to a maximal divisor chain `C` of `Nat.card G`:
`∑ d ∈ (hC.finite Nat.card_pos.ne').toFinset, Nat.totient d`. -/
theorem ncard_mem_maximalDivisorChain_eq_sum_totient {C : Set ℕ}
    (hC : IsMaximalDivisorChain (Nat.card G) C) :
    ((powerHypergraphEdgeEquivMaximalDivisorChain G).symm ⟨C, hC⟩ : Set G).ncard =
      ∑ d ∈ (hC.finite Nat.card_pos.ne').toFinset, Nat.totient d := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let hCfin : C.Finite := hC.finite Nat.card_pos.ne'
  change {x : G | orderOf x ∈ C}.ncard = ∑ d ∈ hCfin.toFinset, Nat.totient d
  have hfin : ({x : G | orderOf x ∈ C} : Set G).Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have htoFinset : hfin.toFinset =
      hCfin.toFinset.biUnion (fun d ↦ Finset.univ.filter (fun x : G ↦ orderOf x = d)) := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ ⟨orderOf x, hx, rfl⟩, fun ⟨_, hdC, rfl⟩ ↦ hdC⟩
  have hdisj : Set.PairwiseDisjoint (hCfin.toFinset : Set ℕ)
      (fun d ↦ Finset.univ.filter (fun x : G ↦ orderOf x = d)) := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [htoFinset, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdvd : d ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]
    exact hC.prop.1 (hCfin.mem_toFinset.mp hd)
  exact card_filter_orderOf_eq_of_isCyclic hdvd

/-- Cardinality of the hyperedge `{x : G | orderOf x ∈ Set.range nSeq}` corresponding to an
explicit strictly increasing maximal divisor chain `nSeq : Fin (r + 1) → ℕ` in `Nat.card G`. -/
theorem ncard_mem_range_maximalDivisorChain_eq_sum_totient {r : ℕ} (nSeq : Fin (r + 1) → ℕ)
    (hmono : StrictMono nSeq)
    (hC : IsMaximalDivisorChain (Nat.card G) (Set.range nSeq)) :
    {x : G | orderOf x ∈ Set.range nSeq}.ncard = ∑ i : Fin (r + 1), Nat.totient (nSeq i) := by
  classical
  have hsymm : ((powerHypergraphEdgeEquivMaximalDivisorChain G).symm
      ⟨Set.range nSeq, hC⟩ : Set G) = {x : G | orderOf x ∈ Set.range nSeq} := rfl
  rw [← hsymm, ncard_mem_maximalDivisorChain_eq_sum_totient hC]
  have heq : (hC.finite Nat.card_pos.ne').toFinset = Finset.univ.image nSeq := by
    ext d
    simp
  rw [heq, Finset.sum_image (fun i _ j _ hij ↦ hmono.injective hij)]

/-- **Multinomial Hyperedge Count Formula (Explicit Prime-Power Product)**: for pairwise distinct
primes `p : Fin s → ℕ` and exponents `a : Fin s → ℕ` with `n = ∏ i, p i ^ a i`, the number of
hyperedges of `powerHypergraph (Multiplicative (ZMod n))` equals
`Nat.multinomial Finset.univ a`. -/
theorem powerHypergraph_zmod_size_prod_prime_pow {s : ℕ} (p : Fin s → ℕ) (a : Fin s → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    (powerHypergraph (Multiplicative (ZMod (∏ i, p i ^ a i)))).size =
      Nat.multinomial Finset.univ a := by
  have : NeZero (∏ i, p i ^ a i) :=
    ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hp i).ne_zero⟩
  rw [powerHypergraph_zmod_size_eq_ncard_isMaximalDivisorChain,
    ncard_isMaximalDivisorChain_prod_prime_pow p a hp hinj]

/-- Factorial-quotient form of `powerHypergraph_zmod_size_prod_prime_pow`. -/
theorem powerHypergraph_zmod_size_prod_prime_pow_eq_div {s : ℕ} (p : Fin s → ℕ) (a : Fin s → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    (powerHypergraph (Multiplicative (ZMod (∏ i, p i ^ a i)))).size =
      Nat.factorial (∑ i, a i) / ∏ i, Nat.factorial (a i) := by
  rw [powerHypergraph_zmod_size_prod_prime_pow p a hp hinj, Nat.multinomial]

/-- Arbitrary positive integer `n` (`[NeZero n]`) multinomial hyperedge count formula via
`n.primeFactors` and `n.factorization`. -/
theorem powerHypergraph_zmod_size_eq_multinomial_factorization (n : ℕ) [NeZero n] :
    (powerHypergraph (Multiplicative (ZMod n))).size =
      Nat.multinomial n.primeFactors n.factorization := by
  rw [powerHypergraph_zmod_size_eq_ncard_isMaximalDivisorChain,
    ncard_isMaximalDivisorChain_eq_multinomial_factorization (NeZero.ne n)]

/-- Special case (a): for any positive squarefree `n : ℕ`,
`(powerHypergraph (Multiplicative (ZMod n))).size = Nat.factorial n.primeFactors.card`. -/
theorem powerHypergraph_zmod_size_of_squarefree {n : ℕ} [NeZero n] (hn : Squarefree n) :
    (powerHypergraph (Multiplicative (ZMod n))).size =
      Nat.factorial n.primeFactors.card := by
  rw [powerHypergraph_zmod_size_eq_multinomial_factorization, Nat.multinomial]
  have hfac : ∀ p ∈ n.primeFactors, n.factorization p = 1 := fun p hp ↦
    (hn.natFactorization_le_one p).antisymm
      (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) (NeZero.ne n)
        (Nat.dvd_of_mem_primeFactors hp))
  have hsum : ∑ p ∈ n.primeFactors, n.factorization p = n.primeFactors.card := by
    rw [Finset.sum_congr rfl hfac, Finset.sum_const, smul_eq_mul, mul_one]
  have hprod : ∏ p ∈ n.primeFactors, Nat.factorial (n.factorization p) = 1 :=
    Finset.prod_eq_one fun p hp ↦ by simp [hfac p hp]
  rw [hsum, hprod, Nat.div_one]

/-- Special case (b): for distinct primes `p ≠ q`,
`(powerHypergraph (Multiplicative (ZMod (p ^ a * q ^ b)))).size = (a + b).choose a`. -/
theorem powerHypergraph_zmod_size_prime_pow_mul_prime_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (a b : ℕ) :
    (powerHypergraph (Multiplicative (ZMod (p ^ a * q ^ b)))).size =
      (a + b).choose a := by
  let ps : Fin 2 → ℕ := ![p, q]
  let es : Fin 2 → ℕ := ![a, b]
  have hps : ∀ i, (ps i).Prime := fun i ↦ by fin_cases i <;> assumption
  have hinj : Function.Injective ps := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ps]
  have hprod : ∏ i, ps i ^ es i = p ^ a * q ^ b := by
    rw [Fin.prod_univ_two]
    rfl
  have hsz := powerHypergraph_zmod_size_prod_prime_pow ps es hps hinj
  rw [hprod] at hsz
  rw [hsz, Nat.multinomial, Fin.sum_univ_two, Fin.prod_univ_two]
  change Nat.factorial (a + b) / (Nat.factorial a * Nat.factorial b) = (a + b).choose a
  rw [Nat.choose_eq_factorial_div_factorial (Nat.le_add_right a b), Nat.add_sub_cancel_left]

end CyclicHyperedgeBijection

end Papers.arxiv_2303_00546
