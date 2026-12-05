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

public import Papers.arxiv_2303_00546.PowerCyclic

import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Hamiltonicity and Berge-Hamiltonian Obstructions for Power Hypergraphs of Cyclic Groups

This module formalizes Section 4.1 ("Hamiltonicity of $\mathrm{Pow}_H(G)$", lines 326–340) of
Cameron, Lakshmanan, and Ajith (`arXiv:2303.00546v1`), building on
`Papers.arxiv_2303_00546.PowerCyclic` inside `namespace Papers.arxiv_2303_00546`:

1. **Elementary divisor-totient inequality**:
   `Papers.arxiv_2303_00546.card_divisors_le_totient_add_two` ($d(n) \le \phi(n) + 2$ for every
   positive integer $n$), showing that the universal vertices ($1$ and the generators of order $n$)
   outnumber the nontrivial proper order cliques.
2. **Hamiltonicity of $\mathrm{Pow}_H(G)$ and sharp equivalence**: explicit spanning cycle in
   `Group.powerGraph G` for every finite cyclic group with `3 ≤ Nat.card G`, lifted to
   `Papers.arxiv_2303_00546.IsHamiltonian (Papers.arxiv_2303_00546.powerHypergraph G)`
   (`Papers.arxiv_2303_00546.isHamiltonian_powerHypergraph_of_isCyclic`), the sharp
   characterization `Papers.arxiv_2303_00546.isHamiltonian_powerHypergraph_iff_of_isCyclic`,
   and explicit counterexamples on `ZMod 1`, `ZMod 2`, and `ℤ`.
3. **Berge Hamiltonicity obstructions**: single-hyperedge obstruction for cyclic groups of
   prime-power or trivial order (`size = 1`), and the witness
   `2 ^ 9 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 * 11 * 13` (`326918592000`) where `size > order` (see
   `Papers.arxiv_2303_00546.PowerBergeMinimality` for the proof that no smaller cyclic group
   has `size ≥ order`).

## Main declarations

- `Papers.arxiv_2303_00546.card_divisors_le_totient_add_two`
- `Papers.arxiv_2303_00546.isHamiltonian_powerHypergraph_of_isCyclic`,
  `Papers.arxiv_2303_00546.isHamiltonian_powerHypergraph_iff_of_isCyclic`,
  `Papers.arxiv_2303_00546.not_isHamiltonian_powerHypergraph_zmod_one`,
  `Papers.arxiv_2303_00546.not_isHamiltonian_powerHypergraph_zmod_two`,
  `Papers.arxiv_2303_00546.not_isHamiltonian_powerHypergraph_int`
- `Papers.arxiv_2303_00546.powerHypergraph_size_eq_one_of_isPrimePow`,
  `Papers.arxiv_2303_00546.not_isBergeHamiltonian_powerHypergraph_of_isPrimePow`,
  `Papers.arxiv_2303_00546.powerHypergraph_zmod_witness_order_lt_size`

## Source correspondence

- `Hypergraphs.tex`:
  - Section 4.1,  (lines 326–332):
    `Papers.arxiv_2303_00546.card_divisors_le_totient_add_two`,
    `Papers.arxiv_2303_00546.isHamiltonian_powerHypergraph_of_isCyclic`,
    `Papers.arxiv_2303_00546.isHamiltonian_powerHypergraph_iff_of_isCyclic`,
    `Papers.arxiv_2303_00546.not_isHamiltonian_powerHypergraph_zmod_one`,
    `Papers.arxiv_2303_00546.not_isHamiltonian_powerHypergraph_zmod_two`,
    `Papers.arxiv_2303_00546.not_isHamiltonian_powerHypergraph_int`.
  - Section 4.1, Note (lines 334–340):
    `Papers.arxiv_2303_00546.powerHypergraph_size_eq_one_of_isPrimePow`,
    `Papers.arxiv_2303_00546.not_isBergeHamiltonian_powerHypergraph_of_isPrimePow`,
    `Papers.arxiv_2303_00546.powerHypergraph_zmod_witness_order_lt_size`.

## Formalization Notes

Theorem  in Section 4.1 states unconditionally that "the power hypergraph of a cyclic
group is Hamiltonian", omitting both finiteness and `|G| ≥ 3`. Every hypergraph cycle has at least
`3` distinct vertices and finitely many vertices in total, so `ZMod 1`, `ZMod 2`, and `ℤ` are not
Hamiltonian; `Papers.arxiv_2303_00546.isHamiltonian_powerHypergraph_iff_of_isCyclic` records the
exact necessary and sufficient condition `Finite G ∧ 3 ≤ Nat.card G`.
-/

public section

namespace Papers.arxiv_2303_00546

open scoped Hypergraph

/-! ### 1. Divisor-Totient Inequality -/

section DivisorTotientInequality

private lemma card_divisors_le_totient_prime_pow_odd {p a : ℕ} (hp : p.Prime) (hp2 : 3 ≤ p)
    (ha : 1 ≤ a) :
    (p ^ a).divisors.card ≤ (p ^ a).totient := by
  have hdiv : (p ^ a).divisors.card = a + 1 := by
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  have htot : (p ^ a).totient = p ^ (a - 1) * (p - 1) := by
    cases a with
    | zero => omega
    | succ a' => simp [Nat.totient_prime_pow_succ hp]
  rw [hdiv, htot]
  have hpow : a + 1 ≤ 2 * 3 ^ (a - 1) := by
    cases a with
    | zero => omega
    | succ a' =>
      clear hdiv htot
      simp only [Nat.add_one_sub_one]
      induction a' with
      | zero => simp
      | succ k ih =>
        have hk : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
        have hk_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
        omega
  have hmul : 2 * 3 ^ (a - 1) ≤ p ^ (a - 1) * (p - 1) := by
    have hp1 : 2 ≤ p - 1 := by omega
    have hpow_le : 3 ^ (a - 1) ≤ p ^ (a - 1) := Nat.pow_le_pow_left hp2 (a - 1)
    calc 2 * 3 ^ (a - 1) ≤ (p - 1) * 3 ^ (a - 1) := Nat.mul_le_mul_right _ hp1
      _ ≤ (p - 1) * p ^ (a - 1) := Nat.mul_le_mul_left _ hpow_le
      _ = p ^ (a - 1) * (p - 1) := mul_comm _ _
  exact hpow.trans hmul

private lemma two_mul_card_divisors_le_totient_prime_pow_odd {p a : ℕ} (hp : p.Prime)
    (hp2 : 3 ≤ p) (ha : 1 ≤ a) (hnot3 : ¬ (p = 3 ∧ a = 1)) :
    2 * (p ^ a).divisors.card ≤ (p ^ a).totient := by
  have hdiv : (p ^ a).divisors.card = a + 1 := by
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  have htot : (p ^ a).totient = p ^ (a - 1) * (p - 1) := by
    cases a with
    | zero => omega
    | succ a' => simp [Nat.totient_prime_pow_succ hp]
  rw [hdiv, htot]
  by_cases hp3 : p = 3
  · subst hp3
    have ha2 : 2 ≤ a := by omega
    cases a with
    | zero => omega
    | succ a' =>
      cases a' with
      | zero => omega
      | succ k =>
        clear hdiv htot ha ha2 hnot3
        simp only [Nat.add_one_sub_one]
        induction k with
        | zero => simp
        | succ k ih =>
          have hk : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by ring
          have hk_pos : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow _ 3 (by decide)
          omega
  · have hp5 : 5 ≤ p := by
      have := hp.two_le
      rcases eq_or_ne p 4 with rfl | h4
      · exact absurd hp (by decide)
      · omega
    have hpow : 2 * (a + 1) ≤ 4 * 5 ^ (a - 1) := by
      cases a with
      | zero => omega
      | succ a' =>
        clear hdiv htot hp3 hp5
        simp only [Nat.add_one_sub_one]
        induction a' with
        | zero => simp
        | succ k ih =>
          have hk : 5 ^ (k + 1) = 5 * 5 ^ k := by ring
          have hk_pos : 1 ≤ 5 ^ k := Nat.one_le_pow k 5 (by decide)
          omega
    have hmul : 4 * 5 ^ (a - 1) ≤ p ^ (a - 1) * (p - 1) := by
      have hp1 : 4 ≤ p - 1 := by omega
      have hpow_le : 5 ^ (a - 1) ≤ p ^ (a - 1) := Nat.pow_le_pow_left hp5 (a - 1)
      calc 4 * 5 ^ (a - 1) ≤ (p - 1) * 5 ^ (a - 1) := Nat.mul_le_mul_right _ hp1
        _ ≤ (p - 1) * p ^ (a - 1) := Nat.mul_le_mul_left _ hpow_le
        _ = p ^ (a - 1) * (p - 1) := mul_comm _ _
    exact hpow.trans hmul

private lemma two_mul_card_divisors_le_totient_odd {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hm1 : m ≠ 1) (hm3 : m ≠ 3) :
    2 * m.divisors.card ≤ m.totient := by
  classical
  have hm0 : m ≠ 0 := hm_pos.ne'
  have hge3 : ∀ p ∈ m.primeFactors, 3 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpdvd := Nat.dvd_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hpdvd)) hm_odd
    have := hpp.two_le
    omega
  have hcard_prod : m.divisors.card =
      ∏ p ∈ m.primeFactors, (p ^ m.factorization p).divisors.card := by
    rw [Nat.card_divisors hm0]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Nat.divisors_prime_pow (Nat.prime_of_mem_primeFactors hp),
      Finset.card_map, Finset.card_range]
  have htot_prod : m.totient = ∏ p ∈ m.primeFactors, (p ^ m.factorization p).totient := by
    rw [Nat.totient_eq_prod_factorization hm0, Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpos : 0 < m.factorization p :=
      hpp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hk, Nat.totient_prime_pow_succ hpp]
    simp
  have hle_each : ∀ p ∈ m.primeFactors,
      (p ^ m.factorization p).divisors.card ≤ (p ^ m.factorization p).totient := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpos : 0 < m.factorization p :=
      hpp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp)
    exact card_divisors_le_totient_prime_pow_odd hpp (hge3 p hp) hpos
  have hex_good : ∃ q ∈ m.primeFactors, ¬ (q = 3 ∧ m.factorization q = 1) := by
    by_contra! hbad
    have hpf_ne : m.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hm_eq : m = 1 := by
        rw [Nat.prod_primeFactors_pow_factorization hm0, hemp, Finset.prod_empty]
      exact hm1 hm_eq
    have hsub : m.primeFactors ⊆ {3} := fun q hq ↦ Finset.mem_singleton.mpr (hbad q hq).1
    have heq3 : m.primeFactors = {3} :=
      Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr <|
        let ⟨q, hq⟩ := hpf_ne; (hbad q hq).1 ▸ hq)
    have hm_eq : m = 3 := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hm0, heq3, Finset.prod_singleton]
      rw [(hbad 3 (heq3 ▸ Finset.mem_singleton_self 3)).2, pow_one]
    exact hm3 hm_eq
  obtain ⟨q, hq, hqgood⟩ := hex_good
  have hq_le := two_mul_card_divisors_le_totient_prime_pow_odd (Nat.prime_of_mem_primeFactors hq)
    (hge3 q hq)
    ((Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hm0
      (Nat.dvd_of_mem_primeFactors hq))
    hqgood
  rw [hcard_prod, htot_prod, ← Finset.mul_prod_erase _ _ hq, ← Finset.mul_prod_erase _ _ hq,
    ← mul_assoc]
  refine Nat.mul_le_mul hq_le ?_
  gcongr with p hp
  exact hle_each p (Finset.mem_of_mem_erase hp)

/-- For every positive integer `n : ℕ`, `n.divisors.card ≤ n.totient + 2`. -/
theorem card_divisors_le_totient_add_two {n : ℕ} (hn : 0 < n) :
    n.divisors.card ≤ n.totient + 2 := by
  have hn0 : n ≠ 0 := hn.ne'
  let a := n.factorization 2
  let m := n / 2 ^ a
  have h2a_dvd : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn h2a_dvd) (pow_pos Nat.two_pos a)
  have hm_not2 : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn0
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  have hcop : Nat.Coprime (2 ^ a) m :=
    Nat.Coprime.pow_left a (Nat.prime_two.coprime_iff_not_dvd.mpr hm_not2)
  have hn_eq : 2 ^ a * m = n := Nat.mul_div_cancel' h2a_dvd
  have hcard_eq : n.divisors.card = (a + 1) * m.divisors.card := by
    rw [← hn_eq, hcop.card_divisors_mul, Nat.divisors_prime_pow Nat.prime_two,
      Finset.card_map, Finset.card_range]
  have htot_eq : n.totient = (2 ^ a).totient * m.totient := by
    rw [← hn_eq, Nat.totient_mul hcop]
  rw [hcard_eq, htot_eq]
  have h2_bd_aux : ∀ k : ℕ, k + 2 ≤ 2 * 2 ^ k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hk : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
  have h2_bd_gen : ∀ k : ℕ, k + 1 ≤ 2 * (2 ^ k).totient := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · decide
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      rw [Nat.totient_prime_pow_succ Nat.prime_two]
      simp only [Nat.add_one_sub_one, mul_one]
      have h := h2_bd_aux k'
      omega
  have h2_bd_m1 : ∀ k : ℕ, k + 1 ≤ (2 ^ k).totient + 2 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · decide
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      rw [Nat.totient_prime_pow_succ Nat.prime_two]
      simp only [Nat.add_one_sub_one, mul_one]
      have h := h2_bd_aux k'
      have hk' : k' + 1 ≤ 2 ^ k' := by
        clear h
        induction k' with
        | zero => decide
        | succ t ih =>
          have ht : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
          omega
      omega
  rcases eq_or_ne m 1 with hm1_eq | hm1
  · rw [hm1_eq]
    simp only [Nat.divisors_one, Finset.card_singleton, mul_one, Nat.totient_one]
    exact h2_bd_m1 a
  · rcases eq_or_ne m 3 with hm3_eq | hm3
    · rw [hm3_eq]
      have h3div : (3 : ℕ).divisors.card = 2 := by decide
      have h3tot : (3 : ℕ).totient = 2 := by decide
      rw [h3div, h3tot]
      have h2_bd_m3 : ∀ k : ℕ, (k + 1) * 2 ≤ (2 ^ k).totient * 2 + 2 := by
        intro k
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · decide
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
          rw [Nat.totient_prime_pow_succ Nat.prime_two]
          simp only [Nat.add_one_sub_one, mul_one]
          have h : k' + 2 ≤ 2 ^ k' + 1 := by
            induction k' with
            | zero => decide
            | succ t ih =>
              have ht : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
              omega
          omega
      exact h2_bd_m3 a
    · have hodd_bd := two_mul_card_divisors_le_totient_odd hm_pos hm_odd hm1 hm3
      have h2_bd : a + 1 ≤ 2 * (2 ^ a).totient := h2_bd_gen a
      exact (Nat.mul_le_mul_right m.divisors.card h2_bd).trans
        ((by ring : 2 * (2 ^ a).totient * m.divisors.card =
          (2 ^ a).totient * (2 * m.divisors.card)).le.trans
          ((Nat.mul_le_mul_left _ hodd_bd).trans (Nat.le_add_right _ 2)))

end DivisorTotientInequality

/-! ### 2. Hamiltonicity of $\mathrm{Pow}_H(G)$ and Sharpness -/

section Hamiltonicity

private lemma isClique_powerGraph_orderOf_eq {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (d : ℕ) :
    (Group.powerGraph G).IsClique {x : G | orderOf x = d} := by
  intro x hx y hy hxy
  have hcomp : IsPowerComparable x y :=
    isPowerComparable_iff_orderOf_dvd_of_isCyclic.mpr
      (Or.inl (by rw [Set.mem_ofPred_eq] at hx hy; rw [hx, hy]))
  rw [isPowerComparable_iff,
    exists_ppow_eq_iff_mem_zpowers_of_isOfFinOrder (isOfFinOrder_of_finite x),
    exists_ppow_eq_iff_mem_zpowers_of_isOfFinOrder (isOfFinOrder_of_finite y), or_comm] at hcomp
  exact ⟨hxy, hcomp⟩

private lemma powerGraph_adj_of_orderOf_eq_one {G : Type*} [Group G] {x : G} (hx : x ≠ 1) :
    (Group.powerGraph G).Adj 1 x :=
  Group.powerGraph_adj_one_left.mpr hx

private lemma powerGraph_adj_of_orderOf_eq_natCard {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {g x : G} (hg : orderOf g = Nat.card G) (hx : x ≠ g) :
    (Group.powerGraph G).Adj g x := by
  have hcomp : IsPowerComparable x g :=
    isPowerComparable_iff_orderOf_dvd_of_isCyclic.mpr (Or.inl (hg ▸ orderOf_dvd_natCard x))
  rw [isPowerComparable_iff,
    exists_ppow_eq_iff_mem_zpowers_of_isOfFinOrder (isOfFinOrder_of_finite x),
    exists_ppow_eq_iff_mem_zpowers_of_isOfFinOrder (isOfFinOrder_of_finite g), or_comm] at hcomp
  exact ⟨hx.symm, hcomp.symm⟩

private noncomputable def walkOfChain {V : Type*} {Γ : SimpleGraph V} :
    ∀ {u v : V} (L : List V), List.IsChain Γ.Adj (u :: L ++ [v]) → Γ.Walk u v
  | u, v, [], h => by
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at h
    exact SimpleGraph.Walk.cons h.1 .nil
  | u, v, w :: L, h => by
    simp only [List.cons_append, List.isChain_cons_cons] at h
    exact SimpleGraph.Walk.cons h.1 (walkOfChain L h.2)

private lemma walkOfChain_support {V : Type*} {Γ : SimpleGraph V} {u v : V}
    (L : List V) (h : List.IsChain Γ.Adj (u :: L ++ [v])) :
    (walkOfChain L h).support = u :: L ++ [v] := by
  induction L generalizing u with
  | nil => simp [walkOfChain]
  | cons w L ih =>
    simp only [List.cons_append, List.isChain_cons_cons] at h
    simp only [walkOfChain, SimpleGraph.Walk.support_cons, List.cons_append, ih h.2]

private lemma walkOfChain_tail_support {V : Type*} {Γ : SimpleGraph V} {u : V}
    (L : List V) (h : List.IsChain Γ.Adj (u :: L ++ [u])) :
    (walkOfChain L h).support.tail = L ++ [u] := by
  rw [walkOfChain_support L h]
  rfl

private lemma isCycle_walkOfChain {V : Type*} {Γ : SimpleGraph V} {u : V}
    (L : List V) (h : List.IsChain Γ.Adj (u :: L ++ [u]))
    (h2 : 2 ≤ L.length) (hnodup : (u :: L).Nodup) :
    (walkOfChain L h).IsCycle := by
  cases L with
  | nil => simp at h2
  | cons w L' =>
    simp only [List.cons_append, List.isChain_cons_cons] at h
    let q : Γ.Walk w u := walkOfChain L' h.2
    have hq_sup : q.support = w :: L' ++ [u] := walkOfChain_support L' h.2
    have hq_nodup : q.support.Nodup := by
      rw [hq_sup]
      have hperm : (u :: w :: L').Perm (w :: L' ++ [u]) :=
        (List.perm_append_singleton u (w :: L')).symm
      exact hperm.nodup_iff.mp hnodup
    have hq_path : q.IsPath := ⟨⟨SimpleGraph.Walk.edges_nodup_of_support_nodup hq_nodup⟩, hq_nodup⟩
    have hnotMem : s(u, w) ∉ q.edges := by
      intro hmem
      have hq_len1 : q.length = 1 :=
        SimpleGraph.Walk.IsPath.length_eq_one_of_mem_edges hq_path (Sym2.eq_swap ▸ hmem)
      have hq_len : q.length = L'.length + 1 := by
        have hs := q.length_support
        rw [hq_sup] at hs
        simp only [List.cons_append, List.length_cons, List.length_append] at hs
        omega
      simp only [List.length_cons] at h2
      omega
    exact (SimpleGraph.Walk.cons_isCycle_iff q h.1).mpr ⟨hq_path, hnotMem⟩

private def interleaveCliques {G : Type*} : List (List G) → List G → List G
  | [], gs => gs
  | c :: cs, [] => c ++ interleaveCliques cs []
  | c :: cs, g :: gs => c ++ (g :: interleaveCliques cs gs)

private lemma mem_interleaveCliques {G : Type*} (cs : List (List G)) (gs : List G) (x : G) :
    x ∈ interleaveCliques cs gs ↔ (∃ c ∈ cs, x ∈ c) ∨ x ∈ gs := by
  induction cs generalizing gs with
  | nil => simp [interleaveCliques]
  | cons c cs ih =>
    cases gs with
    | nil =>
      simp only [interleaveCliques, List.mem_append, List.mem_cons, exists_eq_or_imp,
        List.not_mem_nil, or_false]
      rw [ih []]
      simp
    | cons g gs =>
      simp only [interleaveCliques, List.mem_append, List.mem_cons, exists_eq_or_imp]
      rw [ih gs]
      grind

private lemma nodup_interleaveCliques {G : Type*} (cs : List (List G)) (gs : List G)
    (hcs : ∀ c ∈ cs, c.Nodup)
    (hcs_disj : List.Pairwise List.Disjoint cs)
    (hgs : gs.Nodup)
    (hcross : ∀ c ∈ cs, ∀ x ∈ c, x ∉ gs) :
    (interleaveCliques cs gs).Nodup := by
  induction cs generalizing gs with
  | nil => simpa [interleaveCliques] using hgs
  | cons c cs ih =>
    have hc_nodup : c.Nodup := hcs c List.mem_cons_self
    have hcs_nodup : ∀ c' ∈ cs, c'.Nodup := fun c' hc' ↦ hcs c' (List.mem_cons_of_mem c hc')
    have hcs_disj' : List.Pairwise List.Disjoint cs := hcs_disj.tail
    have hc_disj_cs : ∀ c' ∈ cs, List.Disjoint c c' := (List.pairwise_cons.mp hcs_disj).1
    cases gs with
    | nil =>
      simp only [interleaveCliques, List.nodup_append]
      refine ⟨hc_nodup, ih [] hcs_nodup hcs_disj' List.nodup_nil (fun _ _ _ _ ↦ by simp), ?_⟩
      intro x hx y hy hxy
      subst hxy
      rw [mem_interleaveCliques] at hy
      rcases hy with ⟨c', hc', hxc'⟩ | hfalse
      · exact hc_disj_cs c' hc' hx hxc'
      · exact absurd hfalse (by simp)
    | cons g gs =>
      simp only [interleaveCliques, List.nodup_append, List.nodup_cons]
      have hgs_nodup : gs.Nodup := hgs.of_cons
      have hg_not_gs : g ∉ gs := (List.nodup_cons.mp hgs).1
      have hcross' : ∀ c' ∈ cs, ∀ x ∈ c', x ∉ gs := fun c' hc' x hx hxg ↦
        hcross c' (List.mem_cons_of_mem c hc') x hx (List.mem_cons_of_mem g hxg)
      refine ⟨hc_nodup, ⟨?_, ih gs hcs_nodup hcs_disj' hgs_nodup hcross'⟩, ?_⟩
      · rw [mem_interleaveCliques]
        rintro (⟨c', hc', hgc'⟩ | hggs)
        · exact hcross c' (List.mem_cons_of_mem c hc') g hgc' List.mem_cons_self
        · exact hg_not_gs hggs
      · intro x hxc y hy hxy
        subst hxy
        simp only [List.mem_cons, mem_interleaveCliques] at hy
        rcases hy with rfl | (⟨c', hc', hxc'⟩ | hxgs)
        · exact hcross c List.mem_cons_self x hxc List.mem_cons_self
        · exact hc_disj_cs c' hc' hxc hxc'
        · exact hcross c List.mem_cons_self x hxc (List.mem_cons_of_mem g hxgs)

private lemma isChain_clique_aux {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (c : List G) (hcnodup : c.Nodup) (d : ℕ) (hd : ∀ x ∈ c, orderOf x = d) :
    List.IsChain (Group.powerGraph G).Adj c := by
  induction c with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [List.isChain_cons_cons]
      have hab : a ≠ b := fun h ↦ (List.nodup_cons.mp hcnodup).1 (h ▸ List.mem_cons_self)
      have hadj : (Group.powerGraph G).Adj a b :=
        isClique_powerGraph_orderOf_eq d (hd a List.mem_cons_self)
          (hd b (List.mem_cons_of_mem a List.mem_cons_self)) hab
      exact ⟨hadj, ih hcnodup.of_cons fun x hx ↦ hd x (List.mem_cons_of_mem a hx)⟩

private lemma isChain_gens_tail {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (hcard3 : 3 ≤ Nat.card G) :
    ∀ (gs : List G), gs ≠ [] →
      (∀ g ∈ gs, orderOf g = Nat.card G) → gs.Nodup →
      List.IsChain (Group.powerGraph G).Adj (gs ++ [1]) := by
  have h1_adj_symm : ∀ x : G, 1 < orderOf x → (Group.powerGraph G).Adj x 1 := by
    intro x hx
    refine (powerGraph_adj_of_orderOf_eq_one ?_).symm
    rintro rfl
    rw [orderOf_one] at hx
    omega
  intro gs
  induction gs with
  | nil => intro h; exact (h rfl).elim
  | cons g₀ gs' ih =>
    intro _ hord hnodup
    cases gs' with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
        List.isChain_singleton, and_true]
      exact h1_adj_symm g₀ (by rw [hord g₀ List.mem_cons_self]; omega)
    | cons g₁ gs'' =>
      simp only [List.cons_append, List.isChain_cons_cons]
      have hg01 : g₀ ≠ g₁ :=
        fun h ↦ (List.nodup_cons.mp hnodup).1 (h ▸ List.mem_cons_self)
      have hadj : (Group.powerGraph G).Adj g₀ g₁ :=
        isClique_powerGraph_orderOf_eq (Nat.card G)
          (hord g₀ List.mem_cons_self)
          (hord g₁ (List.mem_cons_of_mem g₀ List.mem_cons_self)) hg01
      exact ⟨hadj, ih (by simp)
        (fun g hg ↦ hord g (List.mem_cons_of_mem g₀ hg)) hnodup.of_cons⟩

private lemma isChain_interleaveCliques_tail {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (hcard3 : 3 ≤ Nat.card G) :
    ∀ (cs : List (List G)) (gs : List G),
      cs.length ≤ gs.length → gs ≠ [] →
      (∀ c ∈ cs, c ≠ []) →
      (∀ c ∈ cs, ∃ d : ℕ, 1 < d ∧ d < Nat.card G ∧ ∀ x ∈ c, orderOf x = d) →
      (∀ c ∈ cs, c.Nodup) →
      (∀ g ∈ gs, orderOf g = Nat.card G) →
      gs.Nodup →
      List.IsChain (Group.powerGraph G).Adj (interleaveCliques cs gs ++ [1]) ∧
        interleaveCliques cs gs ≠ [] ∧
        (∀ h, (interleaveCliques cs gs).head? = some h → 1 < orderOf h) := by
  have hg_adj_x : ∀ g x : G, orderOf g = Nat.card G → orderOf x ≠ Nat.card G →
      (Group.powerGraph G).Adj g x := by
    intro g x hg hx
    apply powerGraph_adj_of_orderOf_eq_natCard hg
    rintro rfl
    exact hx hg
  have hx_adj_g : ∀ x g : G, orderOf g = Nat.card G → orderOf x ≠ Nat.card G →
      (Group.powerGraph G).Adj x g := fun x g hg hx ↦ (hg_adj_x g x hg hx).symm
  intro cs
  induction cs with
  | nil =>
    intro gs _ hgs_ne _ _ _ hgs_ord hgs_nodup
    simp only [interleaveCliques]
    refine ⟨isChain_gens_tail hcard3 gs hgs_ne hgs_ord hgs_nodup, hgs_ne, ?_⟩
    intro h hh
    cases gs with
    | nil => exact (hgs_ne rfl).elim
    | cons g₀ gs' =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      rw [hgs_ord g₀ List.mem_cons_self]
      omega
  | cons c cs ih =>
    intro gs hlen hgs_ne hcs_ne hcs_ord hcs_nodup hgs_ord hgs_nodup
    cases gs with
    | nil => exact (hgs_ne rfl).elim
    | cons g gs' =>
      simp only [interleaveCliques]
      have hc_ne : c ≠ [] := hcs_ne c List.mem_cons_self
      obtain ⟨d, hd1, hd_lt, hc_ord⟩ := hcs_ord c List.mem_cons_self
      have hc_nodup : c.Nodup := hcs_nodup c List.mem_cons_self
      have hc_chain : List.IsChain (Group.powerGraph G).Adj c :=
        isChain_clique_aux c hc_nodup d hc_ord
      have hne_app : c ++ g :: interleaveCliques cs gs' ≠ [] := by simp [hc_ne]
      have hhead : ∀ h, (c ++ g :: interleaveCliques cs gs').head? = some h → 1 < orderOf h := by
        intro h hh
        cases hc_eq : c with
        | nil => exact (hc_ne hc_eq).elim
        | cons a t =>
          rw [hc_eq, List.cons_append, List.head?_cons, Option.some.injEq] at hh
          subst hh
          have ha_mem : a ∈ c := hc_eq ▸ List.mem_cons_self
          rw [hc_ord a ha_mem]
          exact hd1
      refine ⟨?_, hne_app, hhead⟩
      rw [List.append_assoc]
      have hg_ord : orderOf g = Nat.card G := hgs_ord g List.mem_cons_self
      have hc_last_adj : ∀ a ∈ c, (Group.powerGraph G).Adj a g := fun a ha ↦
        hx_adj_g a g hg_ord (by rw [hc_ord a ha]; exact hd_lt.ne)
      cases cs with
      | nil =>
        simp only [interleaveCliques]
        have htail : List.IsChain (Group.powerGraph G).Adj (g :: gs' ++ [1]) :=
          isChain_gens_tail hcard3 (g :: gs') (by simp) hgs_ord hgs_nodup
        rw [List.cons_append]
        have hjoin : List.IsChain (Group.powerGraph G).Adj (c ++ (g :: gs' ++ [1])) := by
          refine List.IsChain.append hc_chain htail ?_
          intro x hx y hy
          have hy' : y ∈ (g :: (gs' ++ [1])).head? := hy
          rw [List.head?_cons, Option.mem_some_iff] at hy'
          subst hy'
          exact hc_last_adj x (List.mem_of_getLast? hx)
        simpa [List.cons_append] using hjoin
      | cons c' cs' =>
        have hgs'_ne : gs' ≠ [] := by
          simp only [List.length_cons] at hlen
          intro hemp
          rw [hemp, List.length_nil] at hlen
          omega
        have hlen' : (c' :: cs').length ≤ gs'.length := by
          simp only [List.length_cons] at hlen ⊢
          omega
        obtain ⟨htail, -, _⟩ := ih gs' hlen' hgs'_ne
          (fun x hx ↦ hcs_ne x (List.mem_cons_of_mem c hx))
          (fun x hx ↦ hcs_ord x (List.mem_cons_of_mem c hx))
          (fun x hx ↦ hcs_nodup x (List.mem_cons_of_mem c hx))
          (fun x hx ↦ hgs_ord x (List.mem_cons_of_mem g hx))
          hgs_nodup.of_cons
        obtain ⟨d', -, hd'_lt, hc'_ord⟩ := hcs_ord c' (List.mem_cons_of_mem c List.mem_cons_self)
        have hc'_ne : c' ≠ [] := hcs_ne c' (List.mem_cons_of_mem c List.mem_cons_self)
        have hg_adj_head : ∀ y, (interleaveCliques (c' :: cs') gs' ++ [1]).head? = some y →
            (Group.powerGraph G).Adj g y := by
          intro y hy
          cases hc'_eq : c' with
          | nil => exact (hc'_ne hc'_eq).elim
          | cons b t =>
            have hhead_b : (interleaveCliques (c' :: cs') gs' ++ [1]).head? = some b := by
              cases hgs'' : gs' with
              | nil => exact (hgs'_ne hgs'').elim
              | cons g'' gs''' =>
                simp [interleaveCliques, hc'_eq]
            rw [hhead_b, Option.some.injEq] at hy
            subst hy
            have hb_mem : b ∈ c' := hc'_eq ▸ List.mem_cons_self
            exact hg_adj_x g b hg_ord (by rw [hc'_ord b hb_mem]; exact hd'_lt.ne)
        have hrest : List.IsChain (Group.powerGraph G).Adj
            (g :: (interleaveCliques (c' :: cs') gs' ++ [1])) := by
          cases hlist : interleaveCliques (c' :: cs') gs' ++ [1] with
          | nil => simp at hlist
          | cons y ys =>
            rw [List.isChain_cons_cons]
            refine ⟨hg_adj_head y (by rw [hlist, List.head?_cons]), ?_⟩
            simpa [hlist] using htail
        have hjoin : List.IsChain (Group.powerGraph G).Adj
            (c ++ (g :: (interleaveCliques (c' :: cs') gs' ++ [1]))) := by
          refine List.IsChain.append hc_chain hrest ?_
          intro x hx y hy
          have hy' : y ∈ (g :: (interleaveCliques (c' :: cs') gs' ++ [1])).head? := hy
          rw [List.head?_cons, Option.mem_some_iff] at hy'
          subst hy'
          exact hc_last_adj x (List.mem_of_getLast? hx)
        simpa [List.cons_append] using hjoin

private lemma isChain_interleaveCliques {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (hcard3 : 3 ≤ Nat.card G) (cs : List (List G)) (gs : List G)
    (hlen : cs.length ≤ gs.length) (hgs_ne : gs ≠ [])
    (hcs_ne : ∀ c ∈ cs, c ≠ [])
    (hcs_ord : ∀ c ∈ cs, ∃ d : ℕ, 1 < d ∧ d < Nat.card G ∧ ∀ x ∈ c, orderOf x = d)
    (hcs_nodup : ∀ c ∈ cs, c.Nodup)
    (hgs_ord : ∀ g ∈ gs, orderOf g = Nat.card G)
    (hgs_nodup : gs.Nodup) :
    List.IsChain (Group.powerGraph G).Adj (1 :: interleaveCliques cs gs ++ [1]) := by
  obtain ⟨htail, hne, hhead⟩ := isChain_interleaveCliques_tail hcard3 cs gs hlen hgs_ne hcs_ne
    hcs_ord hcs_nodup hgs_ord hgs_nodup
  cases hL : interleaveCliques cs gs with
  | nil => exact (hne hL).elim
  | cons y ys =>
    simp only [List.cons_append, List.isChain_cons_cons]
    refine ⟨?_, ?_⟩
    · apply powerGraph_adj_of_orderOf_eq_one
      have hy1 : 1 < orderOf y := hhead y (by rw [hL, List.head?_cons])
      rintro rfl
      rw [orderOf_one] at hy1
      omega
    · simpa [hL] using htail

/-- **Hamiltonicity of $\mathrm{Pow}_H(G)$ for Finite Cyclic Groups of Order ≥ 3**:
if `G` is a finite cyclic group with `3 ≤ Nat.card G`, then
`Papers.arxiv_2303_00546.powerHypergraph G` is Hamiltonian. -/
theorem isHamiltonian_powerHypergraph_of_isCyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (hcard : 3 ≤ Nat.card G) : IsHamiltonian (powerHypergraph G) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hcard' : 3 ≤ Fintype.card G := Nat.card_eq_fintype_card (α := G) ▸ hcard
  let n := Fintype.card G
  have hn_pos : 0 < n := by omega
  have hdiv_bd : n.divisors.card ≤ n.totient + 2 := card_divisors_le_totient_add_two hn_pos
  let D_mid : Finset ℕ := (n.divisors.erase 1).erase n
  have h1mem : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn_pos.ne'
  have hnmem : n ∈ n.divisors := Nat.mem_divisors_self n hn_pos.ne'
  have h1_ne_n : 1 ≠ n := by omega
  have hDmid_card : D_mid.card + 2 = n.divisors.card := by
    have hn_er : n ∈ n.divisors.erase 1 := Finset.mem_erase.mpr ⟨h1_ne_n.symm, hnmem⟩
    have h1 := Finset.card_erase_add_one hn_er
    have h2 := Finset.card_erase_add_one h1mem
    dsimp only [D_mid]
    omega
  have hDmid_le : D_mid.card ≤ n.totient := by omega
  let gensFin : Finset G := Finset.univ.filter (fun x : G ↦ orderOf x = n)
  have hgens_card : gensFin.card = n.totient :=
    card_filter_orderOf_eq_of_isCyclic dvd_rfl
  let gs : List G := gensFin.toList
  have hgs_nodup : gs.Nodup := Finset.nodup_toList _
  have hgs_len : gs.length = n.totient := by simp [gs, hgens_card]
  have hgs_ord : ∀ g ∈ gs, orderOf g = Nat.card G := fun g hg ↦ by
    rw [Nat.card_eq_fintype_card]
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hg)).2
  have hphi_ge2 : 2 ≤ n.totient := by
    have heven := Nat.totient_even (by omega : 2 < n)
    have hpos := Nat.totient_pos.mpr hn_pos
    rcases heven with ⟨t, ht⟩
    omega
  have hgs_ne : gs ≠ [] := by
    intro hemp
    have : gs.length = 0 := by simp [hemp]
    omega
  let dList : List ℕ := D_mid.toList
  have hdList_nodup : dList.Nodup := Finset.nodup_toList _
  let cliqueList : ℕ → List G := fun d ↦ (Finset.univ.filter (fun x : G ↦ orderOf x = d)).toList
  let cs : List (List G) := dList.map cliqueList
  have hlen : cs.length ≤ gs.length := by
    rw [List.length_map, hgs_len]
    simpa [dList] using hDmid_le
  have hcs_ne : ∀ c ∈ cs, c ≠ [] := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    have hdD : d ∈ D_mid := Finset.mem_toList.mp hd
    have hd_dvd : d ∣ n :=
      Nat.dvd_of_mem_divisors (Finset.mem_erase.mp (Finset.mem_erase.mp hdD).2).2
    have hcard_pos : 0 < (Finset.univ.filter (fun x : G ↦ orderOf x = d)).card := by
      rw [card_filter_orderOf_eq_of_isCyclic hd_dvd, Nat.totient_pos]
      exact Nat.pos_of_dvd_of_pos hd_dvd hn_pos
    intro hemp
    have : (cliqueList d).length = 0 := by simp [hemp]
    rw [Finset.length_toList] at this
    omega
  have hcs_ord : ∀ c ∈ cs, ∃ d : ℕ, 1 < d ∧ d < Nat.card G ∧ ∀ x ∈ c, orderOf x = d := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    have hdD : d ∈ D_mid := Finset.mem_toList.mp hd
    have hne_n : d ≠ n := (Finset.mem_erase.mp hdD).1
    have hne_1 : d ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hdD).2).1
    have hd_dvd : d ∣ n :=
      Nat.dvd_of_mem_divisors (Finset.mem_erase.mp (Finset.mem_erase.mp hdD).2).2
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn_pos
    have hd_le : d ≤ n := Nat.le_of_dvd hn_pos hd_dvd
    refine ⟨d, by omega, ?_, fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2⟩
    rw [Nat.card_eq_fintype_card]
    omega
  have hcs_nodup : ∀ c ∈ cs, c.Nodup := by
    intro c hc
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hc
    exact Finset.nodup_toList _
  have hcs_disj : List.Pairwise List.Disjoint cs := by
    rw [List.pairwise_map]
    refine hdList_nodup.imp_of_mem fun {d₁ d₂} _ _ hne ↦ ?_
    intro x hx₁ hx₂
    have h1 : orderOf x = d₁ := (Finset.mem_filter.mp (Finset.mem_toList.mp hx₁)).2
    have h2 : orderOf x = d₂ := (Finset.mem_filter.mp (Finset.mem_toList.mp hx₂)).2
    exact hne (h1.symm.trans h2)
  have hcross : ∀ c ∈ cs, ∀ x ∈ c, x ∉ gs := by
    intro c hc x hxc hxg
    obtain ⟨d, -, hd_lt, hcord⟩ := hcs_ord c hc
    have h1 := hcord x hxc
    have h2 := hgs_ord x hxg
    omega
  let L : List G := interleaveCliques cs gs
  have hL_chain : List.IsChain (Group.powerGraph G).Adj (1 :: L ++ [1]) :=
    isChain_interleaveCliques hcard cs gs hlen hgs_ne hcs_ne hcs_ord hcs_nodup hgs_ord hgs_nodup
  have hL_nodup : L.Nodup := nodup_interleaveCliques cs gs hcs_nodup hcs_disj hgs_nodup hcross
  have h1_not_L : (1 : G) ∉ L := by
    rw [mem_interleaveCliques]
    rintro (⟨c, hc, h1c⟩ | h1g)
    · obtain ⟨d, hd1, -, hcord⟩ := hcs_ord c hc
      have := hcord 1 h1c
      rw [orderOf_one] at this
      omega
    · have := hgs_ord 1 h1g
      rw [orderOf_one] at this
      omega
  have h1L_nodup : (1 :: L).Nodup := List.nodup_cons.mpr ⟨h1_not_L, hL_nodup⟩
  have hmem_all : ∀ x : G, x ∈ 1 :: L := by
    intro x
    rw [List.mem_cons, mem_interleaveCliques]
    by_cases hx1 : orderOf x = 1
    · exact Or.inl (orderOf_eq_one_iff.mp hx1)
    · right
      by_cases hxn : orderOf x = n
      · right
        exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxn⟩)
      · left
        have hdvd : orderOf x ∣ n := orderOf_dvd_card
        have hdD : orderOf x ∈ D_mid := by
          refine Finset.mem_erase.mpr ⟨hxn, Finset.mem_erase.mpr ⟨hx1, ?_⟩⟩
          exact Nat.mem_divisors.mpr ⟨hdvd, hn_pos.ne'⟩
        refine ⟨cliqueList (orderOf x),
          List.mem_map.mpr ⟨orderOf x, Finset.mem_toList.mpr hdD, rfl⟩, ?_⟩
        exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)
  have hL_len2 : 2 ≤ L.length := by
    have hlen_sum : (1 :: L).length = Fintype.card G := by
      have hperm : (1 :: L).Perm (Finset.univ : Finset G).toList := by
        refine (List.perm_ext_iff_of_nodup h1L_nodup (Finset.nodup_toList _)).mpr fun x ↦ ?_
        simp [hmem_all x]
      rw [hperm.length_eq, Finset.length_toList, Finset.card_univ]
    rw [List.length_cons] at hlen_sum
    omega
  let p : (Group.powerGraph G).Walk 1 1 := walkOfChain L hL_chain
  have hp_cyc : p.IsCycle := isCycle_walkOfChain L hL_chain hL_len2 h1L_nodup
  have hp_span : ∀ x : G, x ∈ p.support := by
    intro x
    rw [walkOfChain_support L hL_chain]
    exact List.mem_append.mpr (Or.inl (hmem_all x))
  rw [powerHypergraph_eq_groupPowerGraph_cliqueHypergraph]
  exact isHamiltonian_cliqueHypergraph_of_cycle p hp_cyc hp_span

/-- **Sharp Necessary and Sufficient Condition for Hamiltonicity of $\mathrm{Pow}_H(G)$**:
for any cyclic group `G` (finite or infinite), `Papers.arxiv_2303_00546.powerHypergraph G` is
Hamiltonian if and only if `G` is finite and `3 ≤ Nat.card G`. -/
theorem isHamiltonian_powerHypergraph_iff_of_isCyclic {G : Type*} [Group G] [IsCyclic G] :
    IsHamiltonian (powerHypergraph G) ↔ Finite G ∧ 3 ≤ Nat.card G := by
  constructor
  · intro hH
    have hVfin : V(powerHypergraph G).Finite := hH.finite_vertexSet
    have hfin : Finite G := by
      rw [powerHypergraph_vertexSet] at hVfin
      exact Set.finite_univ_iff.mp hVfin
    have hord : 3 ≤ (powerHypergraph G).order := hH.three_le_order
    rw [Hypergraph.order_def, powerHypergraph_vertexSet, Set.ncard_univ] at hord
    exact ⟨hfin, hord⟩
  · rintro ⟨_, hcard⟩
    exact isHamiltonian_powerHypergraph_of_isCyclic hcard

/-- Counterexample 1: `Papers.arxiv_2303_00546.powerHypergraph (Multiplicative (ZMod 1))` is
not Hamiltonian (`|G| = 1 < 3`). -/
theorem not_isHamiltonian_powerHypergraph_zmod_one :
    ¬ IsHamiltonian (powerHypergraph (Multiplicative (ZMod 1))) := by
  intro hH
  have hord : 3 ≤ Nat.card (Multiplicative (ZMod 1)) :=
    (isHamiltonian_powerHypergraph_iff_of_isCyclic.mp hH).2
  have hcard : Nat.card (Multiplicative (ZMod 1)) = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  omega

/-- Counterexample 2: `Papers.arxiv_2303_00546.powerHypergraph (Multiplicative (ZMod 2))` is
not Hamiltonian (`|G| = 2 < 3`). -/
theorem not_isHamiltonian_powerHypergraph_zmod_two :
    ¬ IsHamiltonian (powerHypergraph (Multiplicative (ZMod 2))) := by
  intro hH
  have hord : 3 ≤ Nat.card (Multiplicative (ZMod 2)) :=
    (isHamiltonian_powerHypergraph_iff_of_isCyclic.mp hH).2
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  omega

/-- Counterexample 3: `Papers.arxiv_2303_00546.powerHypergraph (Multiplicative ℤ)` is not
Hamiltonian (`Multiplicative ℤ` is infinite). -/
theorem not_isHamiltonian_powerHypergraph_int :
    ¬ IsHamiltonian (powerHypergraph (Multiplicative ℤ)) := by
  intro hH
  have hfin : Finite (Multiplicative ℤ) :=
    (isHamiltonian_powerHypergraph_iff_of_isCyclic.mp hH).1
  have hinf : Infinite (Multiplicative ℤ) := Multiplicative.toAdd.infinite_iff.mp inferInstance
  exact hinf.false

end Hamiltonicity

/-! ### 3. Berge Hamiltonicity Obstructions -/

section BergeObstructions

/-- If `G` is a finite cyclic group whose order is a prime power (or `Subsingleton G`), then
`Papers.arxiv_2303_00546.powerHypergraph G` has a single hyperedge (`size = 1`). -/
theorem powerHypergraph_size_eq_one_of_isPrimePow {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (hpp : Subsingleton G ∨ IsPrimePow (Nat.card G)) :
    (powerHypergraph G).size = 1 := by
  have htop : Group.powerGraph G = ⊤ := Group.powerGraph_eq_top_iff.mpr ⟨inferInstance, hpp⟩
  have hE : E(powerHypergraph G) = {Set.univ} := by
    rw [powerHypergraph_eq_groupPowerGraph_cliqueHypergraph, SimpleGraph.cliqueHypergraph_edgeSet,
      htop]
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hc
      exact hc.eq_of_le (fun _ _ _ _ h ↦ h) (Set.subset_univ c)
    · rintro rfl
      exact ⟨fun _ _ _ _ h ↦ h, fun s _ _ ↦ Set.subset_univ s⟩
  rw [Hypergraph.size_def, hE, Set.ncard_singleton]

/-- No finite cyclic group of prime-power order (or trivial order) has a Berge-Hamiltonian power
hypergraph. -/
theorem not_isBergeHamiltonian_powerHypergraph_of_isPrimePow {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (hpp : Subsingleton G ∨ IsPrimePow (Nat.card G)) :
    ¬ IsBergeHamiltonian (powerHypergraph G) := by
  intro hB
  have h2 : 2 ≤ (powerHypergraph G).order := hB.two_le_order
  have hle : (powerHypergraph G).order ≤ (powerHypergraph G).size :=
    hB.order_le_size (Set.toFinite _)
  have h1 : (powerHypergraph G).size = 1 :=
    powerHypergraph_size_eq_one_of_isPrimePow hpp
  omega

/-- For `n₀ = 2 ^ 9 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 * 11 * 13` (`326918592000`), the power hypergraph of
`Multiplicative (ZMod n₀)` has strictly more hyperedges than vertices. -/
theorem powerHypergraph_zmod_witness_order_lt_size :
    2 ^ 9 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 * 11 * 13 <
      (powerHypergraph
        (Multiplicative (ZMod (2 ^ 9 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 * 11 * 13)))).size := by
  let ps : Fin 6 → ℕ := ![2, 3, 5, 7, 11, 13]
  let es : Fin 6 → ℕ := ![9, 6, 3, 2, 1, 1]
  have hps : ∀ i, (ps i).Prime := fun i ↦ by fin_cases i <;> decide
  have hinj : Function.Injective ps := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ps]
  have hprod : ∏ i, ps i ^ es i = 2 ^ 9 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 * 11 * 13 := by
    norm_num [ps, es, Fin.prod_univ_six]
  have hsz := powerHypergraph_zmod_size_prod_prime_pow_eq_div ps es hps hinj
  rw [hprod] at hsz
  rw [hsz]
  have hnum : 2 ^ 9 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 * 11 * 13 = 326918592000 := by norm_num
  have hsum : ∑ i, es i = 22 := by decide
  have hden : ∏ i, Nat.factorial (es i) =
      Nat.factorial 9 * Nat.factorial 6 * Nat.factorial 3 * Nat.factorial 2 := by
    norm_num [es, Fin.prod_univ_six, Nat.factorial]
  rw [hsum, hden, hnum]
  norm_num [Nat.factorial]

end BergeObstructions

end Papers.arxiv_2303_00546
