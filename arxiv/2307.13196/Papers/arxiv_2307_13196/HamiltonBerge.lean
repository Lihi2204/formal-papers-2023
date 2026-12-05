module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Maenhaut, Jeremy Mitchell, Anna
   Puskás, "An Infinite Family of Connected 1-Factorisations of Complete 3-Uniform Hypergraphs",
   arXiv:2307.13196, https://arxiv.org/abs/2307.13196, DOI: https://doi.org/10.37236/12283.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Factorization
public import Papers.arxiv_2307_13196.Defs
public import Papers.arxiv_2307_13196.Connected

import PaperLib.Combinatorics.Hypergraph.PairOverlap
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.IntervalCases

/-!
# Hamilton–Berge 1-Factorisations in the Chen–Lu Family `ℱ_q` (Section 5)

This module formalizes Section 5 ("Hamilton-Berge 1-Factorisations") of Barbara Maenhaut, Jeremy
Mitchell, and Anna Puskás, *An Infinite Family of Connected 1-Factorisations of Complete
3-Uniform Hypergraphs* (`arXiv:2307.13196`), under standard Lean axioms.

## Main declarations

- **Necessary condition and non-HB1F criteria (§5)**:
  `isConnected_finsetUnion_of_isHamiltonBergeOneFactorization`,
  `not_isHamiltonBergeOneFactorization_of_prime_pow_ge_five_ge_two`,
  `not_isHamiltonBergeOneFactorization_of_two_pow_odd_composite`,
  `not_isHamiltonBergeOneFactorization_of_prime_gt_eleven`.
- **Triple connectedness for `q = 2 ^ p` and C1F consequence (§5)**:
  `isConnected_finsetUnion_three_of_two_pow_prime`,
  `card_eq_of_isHamiltonBergeOneFactorization`,
  `isConnectedOneFactorization_of_isHamiltonBergeOneFactorization`.
- **Proved HB1F base cases (`q = 2`, `n = 6`, `q = 5`)**:
  `isHamiltonBergeOneFactorization_of_card_eq_two`,
  `isHamiltonBergeOneFactorization_of_card_eq_six`,
  `isHamiltonBergeOneFactorization_of_card_eq_five`.
- **Section 5 conjecture and reductions**:
  `ChenLuHamiltonBergeConjecture`, `chenLuHamiltonBergeConjecture_def`,
  `chenLuHamiltonBergeConjecture_iff`, `chenLuHamiltonBergeConjecture_iff_imp`,
  `chenLuHamiltonBergeConjecture_iff_card`.
-/

public section

namespace Papers.arxiv_2307_13196

open Finset Function OnePoint TauCeti.UniformHypergraph
open scoped Hypergraph Papers.arxiv_2307_13196 TauCeti.UniformHypergraph

/-! ### 1. Necessary connectedness condition and non-HB1F criteria (§5) -/

section NecessaryCondition

private lemma card_onePoint_eq (X : Type*) [Fintype X] :
    Fintype.card (OnePoint X) = Fintype.card X + 1 := Fintype.card_option

private lemma charP_of_card_eq_prime_pow {F : Type*} [Field F] [Fintype F]
    {p ℓ : ℕ} (hp : p.Prime) (hcard : Fintype.card F = p ^ ℓ) : CharP F p := by
  obtain ⟨q, hchar, n, hq, hcard'⟩ := FiniteField.card' F
  have hdvd : q ∣ p ^ ℓ := (hcard'.symm.trans hcard) ▸ dvd_pow_self q (Nat.ne_of_gt n.pos)
  have hpeq : q = p := ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hdvd)).symm
  exact hpeq ▸ hchar

/-- **Necessary condition for HB1F (§5)**: In any Hamilton–Berge `1`-factorisation `ℱ` of a
`k`-uniform hypergraph `H`, every `k`-subset `𝒮 ⊆ ℱ` has connected union `finsetUnion 𝒮`. -/
theorem isConnected_finsetUnion_of_isHamiltonBergeOneFactorization
    {k : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph k V}
    {ℱ 𝒮 : Finset (TauCeti.UniformHypergraph k V)}
    (h : H.IsHamiltonBergeOneFactorization ℱ) (h𝒮 : 𝒮 ⊆ ℱ) (hcard : #𝒮 = k) :
    (TauCeti.UniformHypergraph.finsetUnion 𝒮).IsConnected :=
  h.isConnected_finsetUnion h𝒮 hcard

private lemma not_isHamiltonBergeOneFactorization_of_subfield
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 3 = 2) (K : Subfield F)
    (hK5 : 5 ≤ Nat.card K) (hKlt : Nat.card K < Fintype.card F) :
    ¬ (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsHamiltonBergeOneFactorization
        (chenLuFactorization hq) := by
  obtain ⟨β₁, β₂, hβ₁K, hβ₂K, hne01, hne02, hne12⟩ :=
    exists_three_chenLuFactors_of_subfield hq K hK5
  let 𝒮 : Finset (TauCeti.UniformHypergraph 3 (OnePoint F)) :=
    {chenLuFactor hq 1 0, chenLuFactor hq 1 β₁, chenLuFactor hq 1 β₂}
  have h𝒮_card : #𝒮 = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne12]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne01, hne02⟩
  have h𝒮_sub : 𝒮 ⊆ chenLuFactorization hq := by
    intro G hG
    simp only [𝒮, Finset.mem_insert, Finset.mem_singleton] at hG
    rcases hG with rfl | rfl | rfl <;> exact chenLuFactor_mem_chenLuFactorization hq _ _
  have hdisc := not_isConnected_finsetUnion_of_subfield hq K hKlt (𝒮 := 𝒮) fun G hG ↦ by
    simp only [𝒮, Finset.mem_insert, Finset.mem_singleton] at hG
    rcases hG with rfl | rfl | rfl
    · exact ⟨1, 0, rfl, K.one_mem, K.zero_mem⟩
    · exact ⟨1, β₁, rfl, K.one_mem, hβ₁K⟩
    · exact ⟨1, β₂, rfl, K.one_mem, hβ₂K⟩
  intro hHB
  exact hdisc (isConnected_finsetUnion_of_isHamiltonBergeOneFactorization hHB h𝒮_sub h𝒮_card)

/-- **Non-HB1F criterion (§5, odd prime-power case)**: If `Fintype.card F = p ^ ℓ` for a prime
`p ≥ 5` and integer `ℓ ≥ 2` with `Fintype.card F % 3 = 2`, then `ℱ_q` is not a Hamilton–Berge
`1`-factorisation. -/
theorem not_isHamiltonBergeOneFactorization_of_prime_pow_ge_five_ge_two
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p ℓ : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hℓ : 2 ≤ ℓ)
    (hcard : Fintype.card F = p ^ ℓ) (hq : Fintype.card F % 3 = 2) :
    ¬ (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsHamiltonBergeOneFactorization
        (chenLuFactorization hq) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := charP_of_card_eq_prime_pow hp hcard
  let K : Subfield F := ⊥
  have hK_card : Nat.card K = p := by
    let φ : ZMod p →+* F := ZMod.castHom (m := p) dvd_rfl F
    have hrange : φ.fieldRange = K := ZMod.fieldRange_castHom_eq_bot p
    have heq : ZMod p ≃ K := Equiv.ofBijective
      (fun x : ZMod p ↦ (⟨φ x, hrange ▸ RingHom.mem_fieldRange.mpr ⟨x, rfl⟩⟩ : K))
      ⟨fun x y h ↦ φ.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        rw [← hrange, RingHom.mem_fieldRange] at hy
        rcases hy with ⟨x, rfl⟩
        exact ⟨x, rfl⟩⟩
    rw [← Nat.card_congr heq, Nat.card_zmod]
  have hK_lt : Nat.card K < Fintype.card F := by
    rw [hK_card, hcard]
    calc p = p ^ 1 := (pow_one p).symm
      _ < p ^ ℓ := Nat.pow_lt_pow_right hp.one_lt (by omega)
  exact not_isHamiltonBergeOneFactorization_of_subfield hq K (hK_card ▸ hp5) hK_lt

/-- **Non-HB1F criterion (§5, composite power of `2` case)**: If `Fintype.card F = 2 ^ r` for an
odd composite integer `r > 1` with `Fintype.card F % 3 = 2`, then `ℱ_q` is not a Hamilton–Berge
`1`-factorisation. -/
theorem not_isHamiltonBergeOneFactorization_of_two_pow_odd_composite
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r : ℕ} (hodd : Odd r) (hr1 : 1 < r) (hr_not_prime : ¬ r.Prime)
    (hcard : Fintype.card F = 2 ^ r) (hq : Fintype.card F % 3 = 2) :
    ¬ (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsHamiltonBergeOneFactorization
        (chenLuFactorization hq) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP F 2 := charP_of_card_eq_prime_pow Nat.prime_two hcard
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  let r' : ℕ := r.minFac
  have hr'_prime : r'.Prime := Nat.minFac_prime (by omega)
  have hr'_dvd : r' ∣ r := Nat.minFac_dvd r
  have hr'_ne_zero : r' ≠ 0 := hr'_prime.ne_zero
  have hr'_odd : Odd r' := by
    by_contra hnot
    have h2dvd : 2 ∣ r' := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
    exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (dvd_trans h2dvd hr'_dvd))) hodd
  have hr'_ge3 : 3 ≤ r' := by
    have := hr'_prime.two_le
    rcases hr'_odd with ⟨t, ht⟩
    omega
  have hr'_lt : r' < r := by
    have hle : r' ≤ r := Nat.minFac_le (by omega)
    have hne : r' ≠ r := fun h ↦ hr_not_prime (h ▸ hr'_prime)
    omega
  have hfin_F : Module.finrank (ZMod 2) F = r := by
    have hpow := FiniteField.pow_finrank_eq_card 2 F
    rw [hcard] at hpow
    exact Nat.pow_right_injective (le_refl 2) hpow
  have hdvd_fin : Module.finrank (ZMod 2) (GaloisField 2 r') ∣ Module.finrank (ZMod 2) F := by
    rw [GaloisField.finrank 2 hr'_ne_zero, hfin_F]
    exact hr'_dvd
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd_fin
  let K : Subfield F := f.toRingHom.fieldRange
  have hK_card : Nat.card K = 2 ^ r' := by
    have heq : GaloisField 2 r' ≃ K := Equiv.ofBijective
      (fun x : GaloisField 2 r' ↦ (⟨f x, RingHom.mem_fieldRange.mpr ⟨x, rfl⟩⟩ : K))
      ⟨fun x y h ↦ f.toRingHom.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        rcases RingHom.mem_fieldRange.mp hy with ⟨x, rfl⟩
        exact ⟨x, rfl⟩⟩
    rw [← Nat.card_congr heq, GaloisField.card 2 r' hr'_ne_zero]
  have hK5 : 5 ≤ Nat.card K := by
    rw [hK_card]
    calc 5 ≤ 2 ^ 3 := by decide
      _ ≤ 2 ^ r' := Nat.pow_le_pow_right (by decide) hr'_ge3
  have hK_lt : Nat.card K < Fintype.card F := by
    rw [hK_card, hcard]
    exact Nat.pow_lt_pow_right one_lt_two hr'_lt
  exact not_isHamiltonBergeOneFactorization_of_subfield hq K hK5 hK_lt

/-- **Non-HB1F criterion (§5, prime `q > 11` case)**: For an odd prime `q > 11` with
`q ≡ 2 (mod 3)`, `ℱ_q` is not a Hamilton–Berge `1`-factorisation. -/
theorem not_isHamiltonBergeOneFactorization_of_prime_gt_eleven
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq_prime : (Fintype.card F).Prime) (h11 : 11 < Fintype.card F)
    (hq : Fintype.card F % 3 = 2) :
    ¬ (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsHamiltonBergeOneFactorization
        (chenLuFactorization hq) := by
  have hodd : Odd (Fintype.card F) :=
    Nat.odd_iff.mpr (hq_prime.eq_two_or_odd.resolve_left (by omega))
  obtain ⟨A, α₁, α₂, α₃, β₁, β₂, β₃, ⟨eA⟩, hm₁, hm₂, hm₃, hne12, hne13, hne23⟩ :=
    exists_alternating_fin_four_containing_three_chenLuFactors hq hodd
  have hA_card : Nat.card A ≤ Fintype.card F := by
    have h12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]
      decide
    rw [Nat.card_congr eA.toEquiv, h12]
    omega
  let 𝒮 : Finset (TauCeti.UniformHypergraph 3 (OnePoint F)) :=
    {chenLuFactor hq α₁ β₁, chenLuFactor hq α₂ β₂, chenLuFactor hq α₃ β₃}
  have h𝒮_card : #𝒮 = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne23]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne12, hne13⟩
  have h𝒮_sub : 𝒮 ⊆ chenLuFactorization hq := by
    intro G hG
    simp only [𝒮, Finset.mem_insert, Finset.mem_singleton] at hG
    rcases hG with rfl | rfl | rfl <;> exact chenLuFactor_mem_chenLuFactorization hq _ _
  have hdisc := not_isConnected_finsetUnion_of_subgroup_card_le hA_card (𝒮 := 𝒮) fun G hG ↦ by
    simp only [𝒮, Finset.mem_insert, Finset.mem_singleton] at hG
    rcases hG with rfl | rfl | rfl
    · exact ⟨α₁, β₁, rfl, hm₁⟩
    · exact ⟨α₂, β₂, rfl, hm₂⟩
    · exact ⟨α₃, β₃, rfl, hm₃⟩
  intro hHB
  exact hdisc (isConnected_finsetUnion_of_isHamiltonBergeOneFactorization hHB h𝒮_sub h𝒮_card)

end NecessaryCondition

/-! ### 2. Triple connectedness for `q = 2 ^ p` and HB1F ⇒ C1F (§5) -/

section TripleConnectednessAndNecessaryOrder

/-- **Triple connectedness for `q = 2 ^ p` (§5)**: If `q = 2 ^ p` for a prime `p` with
`q % 3 = 2`, then the union of any three distinct `1`-factors in `ℱ_q` is connected. -/
theorem isConnected_finsetUnion_three_of_two_pow_prime
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p : ℕ} (hp : p.Prime) (hcard : Fintype.card F = 2 ^ p) (hq : Fintype.card F % 3 = 2)
    {𝒮 : Finset (TauCeti.UniformHypergraph 3 (OnePoint F))}
    (h𝒮 : 𝒮 ⊆ chenLuFactorization hq) (h𝒮_card : #𝒮 = 3) :
    (TauCeti.UniformHypergraph.finsetUnion 𝒮).IsConnected := by
  obtain ⟨F₁, hF₁, F₂, hF₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < #𝒮)
  have hconn := (isConnectedOneFactorization_iff.mp
    (isConnectedOneFactorization_of_two_pow_prime hp hcard hq)).2 F₁ (h𝒮 hF₁) F₂ (h𝒮 hF₂) hne
  refine hconn.mono_edges ?_
  rw [edges_union]
  exact Finset.union_subset (edges_subset_finsetUnion hF₁) (edges_subset_finsetUnion hF₂)

/-- **Necessary cardinality condition for HB1F (§5)**: If `ℱ_q` is a Hamilton–Berge
`1`-factorisation of `K_{q+1}^3`, then `q ∈ {2, 5, 11}` or `q = 2 ^ p` for an odd prime `p`. -/
theorem card_eq_of_isHamiltonBergeOneFactorization
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 3 = 2)
    (hHB : (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsHamiltonBergeOneFactorization
      (chenLuFactorization hq)) :
    Fintype.card F = 2 ∨ Fintype.card F = 5 ∨ Fintype.card F = 11 ∨
      ∃ p : ℕ, p.Prime ∧ Odd p ∧ Fintype.card F = 2 ^ p := by
  obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' F
  set ℓ : ℕ := (n : ℕ)
  have hℓ : 1 ≤ ℓ := n.pos
  by_cases hp2 : p = 2
  · subst hp2
    have hodd : Odd ℓ := by
      by_contra hnot
      rcases Nat.not_odd_iff_even.mp hnot with ⟨k, hk⟩
      have hmod : 2 ^ ℓ % 3 = 1 := by rw [hk, ← two_mul, pow_mul, Nat.pow_mod]; norm_num
      rw [hcard] at hq
      omega
    by_cases hℓ1 : ℓ = 1
    · left; rw [hcard, hℓ1, pow_one]
    · by_cases hℓ_prime : ℓ.Prime
      · right; right; right; exact ⟨ℓ, hℓ_prime, hodd, hcard⟩
      · exact absurd hHB
          (not_isHamiltonBergeOneFactorization_of_two_pow_odd_composite hodd (by omega) hℓ_prime
            hcard hq)
  · by_cases hp3 : p = 3
    · exfalso
      have h3dvd : 3 ∣ 3 ^ ℓ := dvd_pow_self 3 (by omega)
      exact absurd hq (by rw [hcard, hp3, Nat.mod_eq_zero_of_dvd h3dvd]; decide)
    · have hp5 : 5 ≤ p := by
        have h2le : 2 ≤ p := hp.two_le
        have hp4 : p ≠ 4 := fun h ↦ absurd (h ▸ hp) (by decide)
        omega
      by_cases hℓ2 : 2 ≤ ℓ
      · exact absurd hHB
          (not_isHamiltonBergeOneFactorization_of_prime_pow_ge_five_ge_two hp hp5 hℓ2 hcard hq)
      · have hℓ1 : ℓ = 1 := by omega
        have hcard_p : Fintype.card F = p := by rw [hcard, hℓ1, pow_one]
        by_cases h11 : 11 < p
        · exact absurd hHB
            (not_isHamiltonBergeOneFactorization_of_prime_gt_eleven (hcard_p ▸ hp)
              (hcard_p ▸ h11) hq)
        · have hple : p ≤ 11 := by omega
          have hq_mod : p % 3 = 2 := by rw [← hcard_p]; exact hq
          interval_cases p
          all_goals
            first
            | (right; left; exact hcard_p)
            | (right; right; left; exact hcard_p)
            | exact absurd hp (by decide)
            | omega

/-- **HB1F implies C1F for the Chen–Lu family (§5)**: Every Hamilton–Berge `1`-factorisation
`ℱ_q` of `K_{q+1}^3` is a connected `1`-factorisation. -/
theorem isConnectedOneFactorization_of_isHamiltonBergeOneFactorization
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 3 = 2)
    (hHB : (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsHamiltonBergeOneFactorization
      (chenLuFactorization hq)) :
    (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsConnectedOneFactorization
      (chenLuFactorization hq) :=
  (theorem_firstmain hq).mpr (card_eq_of_isHamiltonBergeOneFactorization hq hHB)

end TripleConnectednessAndNecessaryOrder

/-! ### 3. Proved HB1F base cases (`q = 2`, `n = 6`, `q = 5`) -/

section BaseCases

/-- **Base case `q = 2`**: `ℱ_2` is trivially a Hamilton–Berge `1`-factorisation of `K_3^3`
(having only `1 < 3` `1`-factor). -/
theorem isHamiltonBergeOneFactorization_of_card_eq_two
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 3 = 2) (hcard : Fintype.card F = 2) :
    (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsHamiltonBergeOneFactorization
      (chenLuFactorization hq) :=
  IsHamiltonBergeOneFactorization.of_card_lt (isOneFactorization_chenLuFactorization hq)
    (by rw [card_chenLuFactorization hq, hcard]; decide)

private lemma exists_eq_triple_of_card_eq_three {α : Type*} [DecidableEq α]
    {s : Finset α} (hs : #s = 3) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = {a, b, c} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < #s)
  have hs1 : #(s.erase a) = 2 := by rw [Finset.card_erase_of_mem ha, hs]
  obtain ⟨b, c, hbc, hse⟩ := Finset.card_eq_two.mp hs1
  have hab : a ≠ b :=
    fun h ↦ Finset.notMem_erase a s (hse ▸ h ▸ Finset.mem_insert_self _ _)
  have hac : a ≠ c :=
    fun h ↦ Finset.notMem_erase a s
      (hse ▸ h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  refine ⟨a, b, c, hab, hac, hbc, ?_⟩
  rw [← Finset.insert_erase ha, hse]

private lemma mapEquiv_complete {k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    (σ : U ≃ V) : (complete k U).mapEquiv σ = complete k V := by
  classical
  ext e
  rw [mem_mapEquiv_edges_iff, mem_edges_complete, mem_edges_complete, Finset.card_map]

private lemma disjoint_edges_mapEquiv {k : ℕ} {U W : Type*} (σ : U ≃ W)
    {A B : TauCeti.UniformHypergraph k U} (h : Disjoint A.edges B.edges) :
    Disjoint (A.mapEquiv σ).edges (B.mapEquiv σ).edges :=
  Finset.disjoint_left.mpr fun _ he₁ he₂ ↦
    Finset.disjoint_left.mp h (mem_mapEquiv_edges_iff.mp he₁) (mem_mapEquiv_edges_iff.mp he₂)

private lemma eq_canonicalSix_of_subset_union {F : TauCeti.UniformHypergraph 3 (Fin 6)}
    (hF : (complete 3 (Fin 6)).IsOneFactor F)
    (hsub : F.edges ⊆ (canonicalSixFactorOne.union canonicalSixFactorTwo).edges) :
    F = canonicalSixFactorOne ∨ F = canonicalSixFactorTwo := by
  have hcardF : #F.edges = 2 := by
    have hm := hF.mul_card_edges
    simp only [Fintype.card_fin] at hm
    omega
  obtain ⟨e₀, ⟨he₀F, h0⟩, _⟩ := (isOneFactor_iff.mp hF).2 0
  have he₀_mem := hsub he₀F
  rw [edges_union, edges_canonicalSixFactorOne, edges_canonicalSixFactorTwo] at he₀_mem
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he₀_mem
  rcases he₀_mem with (rfl | rfl) | (rfl | rfl)
  · left
    obtain ⟨e₃, ⟨he₃F, h3⟩, _⟩ := (isOneFactor_iff.mp hF).2 3
    have he₃_mem := hsub he₃F
    rw [edges_union, edges_canonicalSixFactorOne, edges_canonicalSixFactorTwo] at he₃_mem
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he₃_mem
    have he₃_eq : e₃ = {3, 4, 5} := by
      rcases he₃_mem with (rfl | rfl) | (rfl | rfl)
      · exact absurd h3 (by decide)
      · rfl
      · exfalso
        have hdisj := hF.disjoint_of_ne he₀F he₃F (by decide)
        exact Finset.disjoint_left.mp hdisj
          (show (0 : Fin 6) ∈ ({0, 1, 2} : Finset (Fin 6)) by decide)
          (show (0 : Fin 6) ∈ ({0, 1, 3} : Finset (Fin 6)) by decide)
      · exact absurd h3 (by decide)
    let S : Finset (Finset (Fin 6)) := {{0, 1, 2}, {3, 4, 5}}
    have hsubF : S ⊆ F.edges := by
      intro s hs
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact he₀F
      · exact he₃_eq ▸ he₃F
    have hcard_eq : #S = #F.edges := by
      rw [Finset.card_pair (show ({0, 1, 2} : Finset (Fin 6)) ≠ {3, 4, 5} by decide), hcardF]
    exact TauCeti.UniformHypergraph.ext
      ((Finset.eq_of_subset_of_card_le hsubF hcard_eq.ge).symm.trans
        edges_canonicalSixFactorOne.symm)
  · exact absurd h0 (by decide)
  · right
    obtain ⟨e₂, ⟨he₂F, h2⟩, _⟩ := (isOneFactor_iff.mp hF).2 2
    have he₂_mem := hsub he₂F
    rw [edges_union, edges_canonicalSixFactorOne, edges_canonicalSixFactorTwo] at he₂_mem
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he₂_mem
    have he₂_eq : e₂ = {2, 4, 5} := by
      rcases he₂_mem with (rfl | rfl) | (rfl | rfl)
      · exfalso
        have hdisj := hF.disjoint_of_ne he₀F he₂F (by decide)
        exact Finset.disjoint_left.mp hdisj
          (show (0 : Fin 6) ∈ ({0, 1, 3} : Finset (Fin 6)) by decide)
          (show (0 : Fin 6) ∈ ({0, 1, 2} : Finset (Fin 6)) by decide)
      · exact absurd h2 (by decide)
      · exact absurd h2 (by decide)
      · rfl
    let S : Finset (Finset (Fin 6)) := {{0, 1, 3}, {2, 4, 5}}
    have hsubF : S ⊆ F.edges := by
      intro s hs
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact he₀F
      · exact he₂_eq ▸ he₂F
    have hcard_eq : #S = #F.edges := by
      rw [Finset.card_pair (show ({0, 1, 3} : Finset (Fin 6)) ≠ {2, 4, 5} by decide), hcardF]
    exact TauCeti.UniformHypergraph.ext
      ((Finset.eq_of_subset_of_card_le hsubF hcard_eq.ge).symm.trans
        edges_canonicalSixFactorTwo.symm)
  · exact absurd h0 (by decide)

private lemma hasHamiltonBergeCycle_of_six_steps
    {H : TauCeti.UniformHypergraph 3 (Fin 6)}
    (v₀ v₁ v₂ v₃ v₄ v₅ : Fin 6) (e₀ e₁ e₂ e₃ e₄ e₅ : Finset (Fin 6))
    (he₀ : e₀ ∈ H.edges ∧ v₀ ∈ e₀ ∧ v₁ ∈ e₀ ∧ v₀ ≠ v₁)
    (he₁ : e₁ ∈ H.edges ∧ v₁ ∈ e₁ ∧ v₂ ∈ e₁ ∧ v₁ ≠ v₂)
    (he₂ : e₂ ∈ H.edges ∧ v₂ ∈ e₂ ∧ v₃ ∈ e₂ ∧ v₂ ≠ v₃)
    (he₃ : e₃ ∈ H.edges ∧ v₃ ∈ e₃ ∧ v₄ ∈ e₃ ∧ v₃ ≠ v₄)
    (he₄ : e₄ ∈ H.edges ∧ v₄ ∈ e₄ ∧ v₅ ∈ e₄ ∧ v₄ ≠ v₅)
    (he₅ : e₅ ∈ H.edges ∧ v₅ ∈ e₅ ∧ v₀ ∈ e₅ ∧ v₅ ≠ v₀)
    (hv_nd : ([v₁, v₂, v₃, v₄, v₅, v₀] : List (Fin 6)).Nodup)
    (he_nd : ([e₀, e₁, e₂, e₃, e₄, e₅] : List (Finset (Fin 6))).Nodup)
    (hcov : ∀ v : Fin 6, v ∈ ([v₁, v₂, v₃, v₄, v₅, v₀] : List (Fin 6))) :
    H.HasHamiltonBergeCycle := by
  let step {z : Fin 6} (a : Fin 6) (e : Finset (Fin 6)) (b : Fin 6)
      (h : e ∈ H.edges ∧ a ∈ e ∧ b ∈ e ∧ a ≠ b) (p : H.toHypergraph.Walk b z) :
      H.toHypergraph.Walk a z :=
    Hypergraph.Walk.cons (e : Set (Fin 6)) (coe_mem_toHypergraph_edgeSet.mpr h.1)
      (Finset.mem_coe.mpr h.2.1) (Finset.mem_coe.mpr h.2.2.1) h.2.2.2 p
  let c : H.toHypergraph.Walk v₀ v₀ :=
    step v₀ e₀ v₁ he₀ <| step v₁ e₁ v₂ he₁ <| step v₂ e₂ v₃ he₂ <|
    step v₃ e₃ v₄ he₃ <| step v₄ e₄ v₅ he₄ <| step v₅ e₅ v₀ he₅
      (Hypergraph.Walk.nil (by simp : v₀ ∈ V(H.toHypergraph)))
  refine hasHamiltonBergeCycle_iff.mpr (Hypergraph.hasHamiltonBergeCycle_iff.mpr
    ⟨v₀, c, ?_, fun v _ ↦ hcov v⟩)
  rw [Hypergraph.Walk.isCycle_iff]
  have hlen : c.length = 6 := rfl
  have hvt : c.vertices.tail = [v₁, v₂, v₃, v₄, v₅, v₀] := rfl
  have hmap : c.edges =
      ([e₀, e₁, e₂, e₃, e₄, e₅].map (fun s : Finset (Fin 6) ↦ (s : Set (Fin 6)))) := rfl
  rw [hlen, hvt, hmap, List.nodup_map_iff Finset.coe_injective]
  exact ⟨by decide, hv_nd, he_nd⟩

private lemma fin6_hb_of_specs {F₃ : TauCeti.UniformHypergraph 3 (Fin 6)}
    {e : Finset (Fin 6)} (hF₃ : F₃.edges = {e, Finset.univ \ e})
    (v₀ v₁ v₂ v₃ v₄ v₅ : Fin 6) (e₀ e₁ e₂ e₃ e₄ e₅ : Finset (Fin 6))
    (hc₀ : (e₀ = {0, 1, 2} ∨ e₀ = {3, 4, 5} ∨ e₀ = {0, 1, 3} ∨ e₀ = {2, 4, 5} ∨
      e₀ = e ∨ e₀ = Finset.univ \ e) ∧ v₀ ∈ e₀ ∧ v₁ ∈ e₀ ∧ v₀ ≠ v₁)
    (hc₁ : (e₁ = {0, 1, 2} ∨ e₁ = {3, 4, 5} ∨ e₁ = {0, 1, 3} ∨ e₁ = {2, 4, 5} ∨
      e₁ = e ∨ e₁ = Finset.univ \ e) ∧ v₁ ∈ e₁ ∧ v₂ ∈ e₁ ∧ v₁ ≠ v₂)
    (hc₂ : (e₂ = {0, 1, 2} ∨ e₂ = {3, 4, 5} ∨ e₂ = {0, 1, 3} ∨ e₂ = {2, 4, 5} ∨
      e₂ = e ∨ e₂ = Finset.univ \ e) ∧ v₂ ∈ e₂ ∧ v₃ ∈ e₂ ∧ v₂ ≠ v₃)
    (hc₃ : (e₃ = {0, 1, 2} ∨ e₃ = {3, 4, 5} ∨ e₃ = {0, 1, 3} ∨ e₃ = {2, 4, 5} ∨
      e₃ = e ∨ e₃ = Finset.univ \ e) ∧ v₃ ∈ e₃ ∧ v₄ ∈ e₃ ∧ v₃ ≠ v₄)
    (hc₄ : (e₄ = {0, 1, 2} ∨ e₄ = {3, 4, 5} ∨ e₄ = {0, 1, 3} ∨ e₄ = {2, 4, 5} ∨
      e₄ = e ∨ e₄ = Finset.univ \ e) ∧ v₄ ∈ e₄ ∧ v₅ ∈ e₄ ∧ v₄ ≠ v₅)
    (hc₅ : (e₅ = {0, 1, 2} ∨ e₅ = {3, 4, 5} ∨ e₅ = {0, 1, 3} ∨ e₅ = {2, 4, 5} ∨
      e₅ = e ∨ e₅ = Finset.univ \ e) ∧ v₅ ∈ e₅ ∧ v₀ ∈ e₅ ∧ v₅ ≠ v₀)
    (hv_nd : ([v₁, v₂, v₃, v₄, v₅, v₀] : List (Fin 6)).Nodup)
    (he_nd : ([e₀, e₁, e₂, e₃, e₄, e₅] : List (Finset (Fin 6))).Nodup)
    (hcov : ∀ v : Fin 6, v ∈ ([v₁, v₂, v₃, v₄, v₅, v₀] : List (Fin 6))) :
    (finsetUnion ({canonicalSixFactorOne, canonicalSixFactorTwo, F₃} :
      Finset (TauCeti.UniformHypergraph 3 (Fin 6)))).HasHamiltonBergeCycle := by
  have toMem : ∀ {f : Finset (Fin 6)},
      (f = {0, 1, 2} ∨ f = {3, 4, 5} ∨ f = {0, 1, 3} ∨ f = {2, 4, 5} ∨
        f = e ∨ f = Finset.univ \ e) →
      f ∈ (finsetUnion ({canonicalSixFactorOne, canonicalSixFactorTwo, F₃} :
        Finset (TauCeti.UniformHypergraph 3 (Fin 6)))).edges := by
    intro f hf
    rw [mem_edges_finsetUnion_iff]
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨canonicalSixFactorOne, by simp,
        edges_canonicalSixFactorOne ▸ Finset.mem_insert_self _ _⟩
    · exact ⟨canonicalSixFactorOne, by simp,
        edges_canonicalSixFactorOne ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    · exact ⟨canonicalSixFactorTwo, by simp,
        edges_canonicalSixFactorTwo ▸ Finset.mem_insert_self _ _⟩
    · exact ⟨canonicalSixFactorTwo, by simp,
        edges_canonicalSixFactorTwo ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    · exact ⟨F₃, by simp, hF₃ ▸ Finset.mem_insert_self _ _⟩
    · exact ⟨F₃, by simp, hF₃ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  exact hasHamiltonBergeCycle_of_six_steps v₀ v₁ v₂ v₃ v₄ v₅ e₀ e₁ e₂ e₃ e₄ e₅
    ⟨toMem hc₀.1, hc₀.2⟩ ⟨toMem hc₁.1, hc₁.2⟩ ⟨toMem hc₂.1, hc₂.2⟩
    ⟨toMem hc₃.1, hc₃.2⟩ ⟨toMem hc₄.1, hc₄.2⟩ ⟨toMem hc₅.1, hc₅.2⟩
    hv_nd he_nd hcov

private def thirdEdgesFin6 : List (Finset (Fin 6)) :=
  [{0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 3, 5}, {0, 4, 5}]

private lemma mem_thirdEdgesFin6_of_pair :
    ∀ a b : Fin 6, a ≠ b → a ≠ 0 → b ≠ 0 →
      ({0, a, b} : Finset (Fin 6)) ≠ {0, 1, 2} →
      ({0, a, b} : Finset (Fin 6)) ≠ {0, 1, 3} →
      ({0, a, b} : Finset (Fin 6)) ∈ thirdEdgesFin6 := by
  decide

private lemma canonicalSix_third_hasHamiltonBergeCycle
    {F₃ : TauCeti.UniformHypergraph 3 (Fin 6)}
    (hF₃ : (complete 3 (Fin 6)).IsOneFactor F₃)
    (hdisj1 : Disjoint canonicalSixFactorOne.edges F₃.edges)
    (hdisj2 : Disjoint canonicalSixFactorTwo.edges F₃.edges) :
    (finsetUnion ({canonicalSixFactorOne, canonicalSixFactorTwo, F₃} :
      Finset (TauCeti.UniformHypergraph 3 (Fin 6)))).HasHamiltonBergeCycle := by
  have hcardF₃ : #F₃.edges = 2 := by
    have hm := hF₃.mul_card_edges
    simp only [Fintype.card_fin] at hm
    omega
  obtain ⟨e, ⟨heF, h0⟩, _⟩ := (isOneFactor_iff.mp hF₃).2 0
  have he_card : #e = 3 := F₃.edge_card e heF
  have hsdiff_mem : Finset.univ \ e ∈ F₃.edges := by
    have hne_sd : (Finset.univ \ e).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, he_card]
      decide)
    obtain ⟨v, hv⟩ := hne_sd
    obtain ⟨e', ⟨he'F, hv'⟩, _⟩ := (isOneFactor_iff.mp hF₃).2 v
    have hne_ee' : e' ≠ e := fun hEq ↦ (Finset.mem_sdiff.mp hv).2 (hEq ▸ hv')
    have hsub_sd : e' ⊆ Finset.univ \ e := Finset.subset_sdiff.mpr
      ⟨Finset.subset_univ _, hF₃.disjoint_of_ne he'F heF hne_ee'⟩
    have hcard_eq : #e' = #(Finset.univ \ e) := by
      rw [F₃.edge_card e' he'F, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, he_card]
    rwa [Finset.eq_of_subset_of_card_le hsub_sd hcard_eq.ge] at he'F
  have hne_esd : e ≠ Finset.univ \ e := fun hEq ↦
    (Finset.mem_sdiff.mp (hEq ▸ h0)).2 h0
  have hF₃_eq : F₃.edges = {e, Finset.univ \ e} := by
    have hsub : {e, Finset.univ \ e} ⊆ F₃.edges := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact heF
      · exact hsdiff_mem
    have hcard_eq : #{e, Finset.univ \ e} = #F₃.edges := by
      rw [Finset.card_pair hne_esd, hcardF₃]
    exact (Finset.eq_of_subset_of_card_le hsub hcard_eq.ge).symm
  have hne1 : e ≠ {0, 1, 2} := fun hEq ↦
    Finset.disjoint_left.mp hdisj1
      (by rw [edges_canonicalSixFactorOne]; exact Finset.mem_insert_self _ _) (hEq ▸ heF)
  have hne2 : e ≠ {0, 1, 3} := fun hEq ↦
    Finset.disjoint_left.mp hdisj2
      (by rw [edges_canonicalSixFactorTwo]; exact Finset.mem_insert_self _ _) (hEq ▸ heF)
  have hc2 : #(e.erase 0) = 2 := by rw [Finset.card_erase_of_mem h0, he_card]
  obtain ⟨a, b, hab, h_er⟩ := Finset.card_eq_two.mp hc2
  have ha0 : a ≠ 0 :=
    fun h ↦ Finset.notMem_erase 0 e (h_er ▸ h ▸ Finset.mem_insert_self _ _)
  have hb0 : b ≠ 0 :=
    fun h ↦ Finset.notMem_erase 0 e
      (h_er ▸ h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have he_eq : e = {0, a, b} := by rw [← Finset.insert_erase h0, h_er]
  have he_list : e ∈ thirdEdgesFin6 :=
    he_eq ▸ mem_thirdEdgesFin6_of_pair a b hab ha0 hb0 (he_eq ▸ hne1) (he_eq ▸ hne2)
  simp only [thirdEdgesFin6, List.mem_cons, List.not_mem_nil, or_false] at he_list
  rcases he_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fin6_hb_of_specs hF₃_eq 0 2 5 3 4 1
      {0, 1, 2} {2, 4, 5} {2, 3, 5} {3, 4, 5} {0, 1, 4} {0, 1, 3}
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact fin6_hb_of_specs hF₃_eq 0 2 4 3 5 1
      {0, 1, 2} {2, 4, 5} {2, 3, 4} {3, 4, 5} {0, 1, 5} {0, 1, 3}
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact fin6_hb_of_specs hF₃_eq 0 1 4 5 2 3
      {0, 1, 2} {1, 4, 5} {3, 4, 5} {2, 4, 5} {0, 2, 3} {0, 1, 3}
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact fin6_hb_of_specs hF₃_eq 0 1 3 5 4 2
      {0, 1, 2} {0, 1, 3} {1, 3, 5} {3, 4, 5} {2, 4, 5} {0, 2, 4}
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact fin6_hb_of_specs hF₃_eq 0 1 3 4 5 2
      {0, 1, 2} {0, 1, 3} {1, 3, 4} {3, 4, 5} {2, 4, 5} {0, 2, 5}
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact fin6_hb_of_specs hF₃_eq 0 1 2 5 4 3
      {0, 1, 3} {0, 1, 2} {1, 2, 5} {2, 4, 5} {3, 4, 5} {0, 3, 4}
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact fin6_hb_of_specs hF₃_eq 0 1 2 4 5 3
      {0, 1, 3} {0, 1, 2} {1, 2, 4} {2, 4, 5} {3, 4, 5} {0, 3, 5}
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact fin6_hb_of_specs hF₃_eq 0 1 3 2 4 5
      {0, 1, 2} {0, 1, 3} {1, 2, 3} {2, 4, 5} {3, 4, 5} {0, 4, 5}
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

/-- **Base case `n = 6`**: Every `1`-factorisation `ℱ` of `complete 3 V` on `6` vertices is
automatically a Hamilton–Berge `1`-factorisation. -/
theorem isHamiltonBergeOneFactorization_of_card_eq_six
    {V : Type*} [Fintype V] [DecidableEq V]
    (hn : Fintype.card V = 6) {ℱ : Finset (TauCeti.UniformHypergraph 3 V)}
    (h1f : (TauCeti.UniformHypergraph.complete 3 V).IsOneFactorization ℱ) :
    (TauCeti.UniformHypergraph.complete 3 V).IsHamiltonBergeOneFactorization ℱ := by
  refine isHamiltonBergeOneFactorization_iff.mpr ⟨h1f, fun 𝒮 h𝒮 h𝒮_card ↦ ?_⟩
  obtain ⟨F₁, F₂, F₃, hne12, hne13, hne23, rfl⟩ := exists_eq_triple_of_card_eq_three h𝒮_card
  have h1f' := isOneFactorization_iff.mp h1f
  have hm₁ : F₁ ∈ ℱ := h𝒮 (Finset.mem_insert_self _ _)
  have hm₂ : F₂ ∈ ℱ := h𝒮 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hm₃ : F₃ ∈ ℱ :=
    h𝒮 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hF₁ : (complete 3 V).IsOneFactor F₁ := h1f'.1 F₁ hm₁
  have hF₂ : (complete 3 V).IsOneFactor F₂ := h1f'.1 F₂ hm₂
  have hF₃ : (complete 3 V).IsOneFactor F₃ := h1f'.1 F₃ hm₃
  have hdisj12 : Disjoint F₁.edges F₂.edges := h1f.disjoint_edges hm₁ hm₂ hne12
  have hdisj13 : Disjoint F₁.edges F₃.edges := h1f.disjoint_edges hm₁ hm₃ hne13
  have hdisj23 : Disjoint F₂.edges F₃.edges := h1f.disjoint_edges hm₂ hm₃ hne23
  obtain ⟨φ⟩ := isIso_iff.mp
    (isConnected_union_and_isIso_canonicalSix_of_card_eq_six hn hF₁ hF₂ hdisj12).2.2
  let σ : V ≃ Fin 6 := φ.toEquiv
  let F₁' : TauCeti.UniformHypergraph 3 (Fin 6) := F₁.mapEquiv σ
  let F₂' : TauCeti.UniformHypergraph 3 (Fin 6) := F₂.mapEquiv σ
  let F₃' : TauCeti.UniformHypergraph 3 (Fin 6) := F₃.mapEquiv σ
  have hF₁'_of : (complete 3 (Fin 6)).IsOneFactor F₁' :=
    mapEquiv_complete σ ▸ isOneFactor_mapEquiv_iff.mpr hF₁
  have hF₂'_of : (complete 3 (Fin 6)).IsOneFactor F₂' :=
    mapEquiv_complete σ ▸ isOneFactor_mapEquiv_iff.mpr hF₂
  have hF₃'_of : (complete 3 (Fin 6)).IsOneFactor F₃' :=
    mapEquiv_complete σ ▸ isOneFactor_mapEquiv_iff.mpr hF₃
  have hsub_of : ∀ {F : TauCeti.UniformHypergraph 3 V},
      F.edges ⊆ (F₁.union F₂).edges →
      (F.mapEquiv σ).edges ⊆ (canonicalSixFactorOne.union canonicalSixFactorTwo).edges := by
    intro F hsub e he
    have he₀ := hsub (mem_mapEquiv_edges_iff.mp he)
    have himg := φ.map_mem_edges_iff.mpr he₀
    have heq : (e.map σ.symm.toEmbedding).map φ.toEquiv.toEmbedding = e := by
      ext x; simp [σ]
    simpa [heq] using himg
  have hF₁'_sub := hsub_of (F := F₁) (fun _ he ↦ mem_union_edges_iff.mpr (Or.inl he))
  have hF₂'_sub := hsub_of (F := F₂) (fun _ he ↦ mem_union_edges_iff.mpr (Or.inr he))
  have hne12' : F₁' ≠ F₂' := fun h ↦ hne12 (mapEquiv_injective σ h)
  have hdisj13' : Disjoint F₁'.edges F₃'.edges := disjoint_edges_mapEquiv σ hdisj13
  have hdisj23' : Disjoint F₂'.edges F₃'.edges := disjoint_edges_mapEquiv σ hdisj23
  have hpair_eq : ({F₁', F₂', F₃'} : Finset _) =
      {canonicalSixFactorOne, canonicalSixFactorTwo, F₃'} ∧
      Disjoint canonicalSixFactorOne.edges F₃'.edges ∧
      Disjoint canonicalSixFactorTwo.edges F₃'.edges := by
    rcases eq_canonicalSix_of_subset_union hF₁'_of hF₁'_sub with h1 | h1 <;>
      rcases eq_canonicalSix_of_subset_union hF₂'_of hF₂'_sub with h2 | h2
    · exact absurd (h1.trans h2.symm) hne12'
    · exact ⟨by rw [h1, h2], h1 ▸ hdisj13', h2 ▸ hdisj23'⟩
    · refine ⟨?_, h2 ▸ hdisj23', h1 ▸ hdisj13'⟩
      ext X
      simp only [Finset.mem_insert, Finset.mem_singleton, h1, h2]
      tauto
    · exact absurd (h1.trans h2.symm) hne12'
  rw [← hasHamiltonBergeCycle_mapEquiv_iff (σ := σ), ← finsetUnion_image_mapEquiv]
  have himg : ({F₁, F₂, F₃} : Finset (TauCeti.UniformHypergraph 3 V)).image (mapEquiv σ) =
      {F₁', F₂', F₃'} := by
    ext X
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, F₁', F₂', F₃']
    constructor
    · rintro ⟨Y, rfl | rfl | rfl, rfl⟩ <;> tauto
    · rintro (rfl | rfl | rfl)
      · exact ⟨F₁, Or.inl rfl, rfl⟩
      · exact ⟨F₂, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨F₃, Or.inr (Or.inr rfl), rfl⟩
  rw [himg, hpair_eq.1]
  exact canonicalSix_third_hasHamiltonBergeCycle hF₃'_of hpair_eq.2.1 hpair_eq.2.2

/-- **Base case `q = 5`**: `ℱ_5` is a Hamilton–Berge `1`-factorisation of `K_6^3`. -/
theorem isHamiltonBergeOneFactorization_of_card_eq_five
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 3 = 2) (hcard : Fintype.card F = 5) :
    (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsHamiltonBergeOneFactorization
      (chenLuFactorization hq) :=
  isHamiltonBergeOneFactorization_of_card_eq_six (by rw [card_onePoint_eq, hcard])
    (isOneFactorization_chenLuFactorization hq)

end BaseCases

/-! ### 4. Section 5 conjecture and equivalent formulations -/

section Conjecture

universe u

/-- **Section 5 Conjecture (`arXiv:2307.13196`, §5)**: For every finite field `F` of cardinality
`q ≡ 2 (mod 3)`, the Chen–Lu `1`-factorisation `ℱ_q` of `K_{q+1}^3` is a Hamilton–Berge
`1`-factorisation if and only if it is a connected `1`-factorisation. -/
def ChenLuHamiltonBergeConjecture : Prop :=
  ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 3 = 2),
    (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsHamiltonBergeOneFactorization
        (chenLuFactorization hq) ↔
      (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsConnectedOneFactorization
        (chenLuFactorization hq)

/-- Definitional unfolding of `ChenLuHamiltonBergeConjecture`. -/
lemma chenLuHamiltonBergeConjecture_def :
    ChenLuHamiltonBergeConjecture.{u} =
      (∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 3 = 2),
        (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsHamiltonBergeOneFactorization
            (chenLuFactorization hq) ↔
          (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsConnectedOneFactorization
            (chenLuFactorization hq)) := by rfl

/-- Logical characterization of `ChenLuHamiltonBergeConjecture`. -/
@[simp] theorem chenLuHamiltonBergeConjecture_iff :
    ChenLuHamiltonBergeConjecture.{u} ↔
      ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 3 = 2),
        (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsHamiltonBergeOneFactorization
            (chenLuFactorization hq) ↔
          (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsConnectedOneFactorization
            (chenLuFactorization hq) := by rfl

/-- Because `HB1F` unconditionally implies `C1F` in the Chen–Lu family,
`ChenLuHamiltonBergeConjecture` is equivalent to the converse implication `C1F → HB1F`. -/
theorem chenLuHamiltonBergeConjecture_iff_imp :
    ChenLuHamiltonBergeConjecture.{u} ↔
      ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 3 = 2),
        (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsConnectedOneFactorization
            (chenLuFactorization hq) →
          (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsHamiltonBergeOneFactorization
            (chenLuFactorization hq) := by
  rw [chenLuHamiltonBergeConjecture_iff]
  refine ⟨fun h F _ _ _ hq hc ↦ (h hq).mpr hc, fun h F _ _ _ hq ↦
    ⟨isConnectedOneFactorization_of_isHamiltonBergeOneFactorization hq, h hq⟩⟩

/-- Using Theorem 1.1 (`theorem_firstmain`) and the proved base cases `q = 2` and `q = 5`,
`ChenLuHamiltonBergeConjecture` is equivalent to every Chen–Lu `1`-factorisation of order
`q = 11` or `q = 2 ^ p` (`p` an odd prime `≥ 3`) being a Hamilton–Berge `1`-factorisation. -/
theorem chenLuHamiltonBergeConjecture_iff_card :
    ChenLuHamiltonBergeConjecture.{u} ↔
      ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 3 = 2),
        (Fintype.card F = 11 ∨ ∃ p : ℕ, p.Prime ∧ Odd p ∧ 3 ≤ p ∧ Fintype.card F = 2 ^ p) →
          (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsHamiltonBergeOneFactorization
            (chenLuFactorization hq) := by
  rw [chenLuHamiltonBergeConjecture_iff_imp]
  refine ⟨fun h F _ _ _ hq hcard ↦ h hq ((theorem_firstmain hq).mpr ?_), fun h F _ _ _ hq hC ↦ ?_⟩
  · rcases hcard with h11 | ⟨p, hp, hodd, _, h2p⟩
    · exact Or.inr (Or.inr (Or.inl h11))
    · exact Or.inr (Or.inr (Or.inr ⟨p, hp, hodd, h2p⟩))
  · rcases (theorem_firstmain hq).mp hC with h2 | h5 | h11 | ⟨p, hp, hodd, h2p⟩
    · exact isHamiltonBergeOneFactorization_of_card_eq_two hq h2
    · exact isHamiltonBergeOneFactorization_of_card_eq_five hq h5
    · exact h hq (Or.inl h11)
    · have hp3 : 3 ≤ p := by
        have := hp.two_le
        rcases hodd with ⟨k, hk⟩
        omega
      exact h hq (Or.inr ⟨p, hp, hodd, hp3, h2p⟩)

end Conjecture

end Papers.arxiv_2307_13196
