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

public import PaperLib.GroupTheory.SpecialLinearTwo.CharTwoSubgroups
public import PaperLib.GroupTheory.SpecialLinearTwo.SuzukiSubgroups
public import PaperLib.GroupTheory.SpecialLinearTwo.TetrahedralCount
public import Papers.arxiv_2307_13196.Defs

import PaperLib.Combinatorics.Hypergraph.PairOverlap
import PaperLib.GroupTheory.SpecialLinearTwo.Subgroups
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Connected 1-Factorisations in the Chen–Lu Family `ℱ_q` (Section 3 and Theorem 1.1)

This module formalizes Section 3 (after Lemma 3.1) and Theorem 1.1 of
Barbara Maenhaut, Jeremy Mitchell, and Anna Puskás, *An Infinite Family of Connected
1-Factorisations of Complete 3-Uniform Hypergraphs* (`arXiv:2307.13196`), under standard Lean
axioms.

## Main declarations

- **Dickson–Suzuki subgroup classification & Corollary 3.3**:
  `psl2_subgroup_classification`, `chenLuSubgroup_classification_of_prime`,
  `chenLuSubgroup_classification_of_two_pow_prime`.
- **Subfield disconnection & Lemma 3.4**:
  `not_isConnected_finsetUnion_of_subfield`, `exists_three_chenLuFactors_of_subfield`,
  `not_isConnectedOneFactorization_of_prime_pow_ge_five_ge_two`,
  `not_isConnectedOneFactorization_of_two_pow_odd_composite`.
- **Tetrahedral (`A_4`) pigeonhole & Lemma 3.5**:
  `not_isConnected_finsetUnion_of_subgroup_card_le`,
  `exists_alternating_fin_four_containing_three_chenLuFactors`,
  `not_isConnectedOneFactorization_of_prime_gt_eleven`.
- **Serre's characteristic-`2` criterion & Lemmas 3.6–3.7**:
  `serre_charTwo_a4_s4_a5`, `isConnectedOneFactorization_of_two_pow_prime`.
- **Base cases (`q = 2, 5, 11`) & Theorem 1.1**:
  `isConnectedOneFactorization_of_card_eq_two`,
  `isConnectedOneFactorization_of_card_eq_five`,
  `isConnectedOneFactorization_of_card_eq_eleven`,
  `isConnectedOneFactorization_chenLuFactorization_iff`, `theorem_firstmain`.
-/

public section

namespace Papers.arxiv_2307_13196

open Finset Function OnePoint TauCeti.UniformHypergraph
open scoped Hypergraph MatrixGroups Papers.arxiv_2307_13196 TauCeti.UniformHypergraph

/-! ### 1. Arithmetic, finite-field, and transport helpers -/

private lemma card_onePoint_eq (X : Type*) [Fintype X] :
    Fintype.card (OnePoint X) = Fintype.card X + 1 := Fintype.card_option

private lemma charP_of_card_eq_prime_pow {F : Type*} [Field F] [Fintype F]
    {p ℓ : ℕ} (hp : p.Prime) (hcard : Fintype.card F = p ^ ℓ) : CharP F p := by
  obtain ⟨q, hchar, n, hq, hcard'⟩ := FiniteField.card' F
  have hdvd : q ∣ p ^ ℓ := (hcard'.symm.trans hcard) ▸ dvd_pow_self q (Nat.ne_of_gt n.pos)
  have hpeq : q = p := ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hdvd)).symm
  exact hpeq ▸ hchar

private lemma neZero_two_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : NeZero (2 : F) := by
  refine ⟨fun h2 ↦ ?_⟩
  have h12 : (2 : ℕ) • (1 : F) = 0 := by rw [nsmul_eq_mul, mul_one, Nat.cast_ofNat]; exact h2
  have hdvd : addOrderOf (1 : F) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h12
  have hne1 : addOrderOf (1 : F) ≠ 1 := fun h ↦ by
    have h0 := addOrderOf_nsmul_eq_zero (1 : F)
    rw [h, one_nsmul] at h0
    exact one_ne_zero h0
  have hord : addOrderOf (1 : F) = 2 := ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hne1
  have h2dvd : 2 ∣ Fintype.card F := hord ▸ addOrderOf_dvd_card
  exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2dvd)) hodd

private lemma mapEquiv_complete {k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    (σ : U ≃ V) : (complete k U).mapEquiv σ = complete k V := by
  classical
  ext e
  rw [mem_mapEquiv_edges_iff, mem_edges_complete, mem_edges_complete, Finset.card_map]

private def onePointMap {F K : Type*} (f : F → K) : OnePoint F → OnePoint K :=
  OnePoint.rec ∞ (fun c ↦ ((f c : K) : OnePoint K))

private lemma onePointMap_coe {F K : Type*} (f : F → K) (c : F) :
    onePointMap f (c : OnePoint F) = ((f c : K) : OnePoint K) := rfl

private def onePointEquiv {F K : Type*} (e : F ≃ K) : OnePoint F ≃ OnePoint K where
  toFun := onePointMap e
  invFun := onePointMap e.symm
  left_inv x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe c => rw [onePointMap_coe, onePointMap_coe, e.symm_apply_apply]
  right_inv x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe c => rw [onePointMap_coe, onePointMap_coe, e.apply_symm_apply]

private lemma onePointEquiv_infty {F K : Type*} (e : F ≃ K) :
    onePointEquiv e (∞ : OnePoint F) = ∞ := rfl

private lemma onePointEquiv_ringEquiv_coe {F K : Type*} [Field F] [Field K]
    (e : F ≃+* K) (c : F) :
    onePointEquiv e.toEquiv (c : OnePoint F) = ((e c : K) : OnePoint K) := rfl

private lemma onePointEquiv_chenLuM_smul {F K : Type*} [Field F] [Field K]
    [DecidableEq F] [DecidableEq K] (e : F ≃+* K) (α : Fˣ) (β : F) (x : OnePoint F) :
    onePointEquiv e.toEquiv (chenLuM α β • x) =
      chenLuM (Units.map e.toMonoidHom α) (e β) • onePointEquiv e.toEquiv x := by
  let α' : Kˣ := Units.map e.toMonoidHom α
  have hα' : (α' : K) = e (α : F) := rfl
  induction x using OnePoint.rec with
  | infty =>
    rw [chenLuM_smul_infty, onePointEquiv_ringEquiv_coe, onePointEquiv_infty, chenLuM_smul_infty]
  | coe c =>
    rw [onePointEquiv_ringEquiv_coe]
    by_cases hc : c = (α : F) + β
    · have hc' : e c = (α' : K) + e β := by rw [hc, map_add, hα']
      have hlhs : chenLuM α β • (c : OnePoint F) = ∞ := by rw [hc, chenLuM_smul_add]
      rw [hlhs, onePointEquiv_infty, hc', chenLuM_smul_add]
    · have hc' : e c ≠ (α' : K) + e β := fun h ↦
        hc (e.injective (by rw [h, map_add, hα']))
      rw [chenLuM_smul_coe α β hc, onePointEquiv_ringEquiv_coe, chenLuM_smul_coe α' (e β) hc']
      rw [map_add, map_div₀, map_pow, map_sub, map_add, hα']

private lemma onePointEquiv_chenLuOrbit {F K : Type*} [Field F] [Field K]
    [DecidableEq F] [DecidableEq K] (e : F ≃+* K) (α : Fˣ) (β : F) (x : OnePoint F) :
    (chenLuOrbit α β x).map (onePointEquiv e.toEquiv).toEmbedding =
      chenLuOrbit (Units.map e.toMonoidHom α) (e β) (onePointEquiv e.toEquiv x) := by
  let σ := onePointEquiv e.toEquiv
  let α' : Kˣ := Units.map e.toMonoidHom α
  have hneg : -α' = Units.map e.toMonoidHom (-α) := by ext; simp [α']
  have hadd : (α' : K) + e β = e ((α : F) + β) := by simp [α']
  have hinv : σ ((chenLuM α β)⁻¹ • x) = (chenLuM α' (e β))⁻¹ • σ x := by
    rw [← chenLuM_neg_add α β, ← chenLuM_neg_add α' (e β), hneg, hadd]
    exact onePointEquiv_chenLuM_smul e (-α) ((α : F) + β) x
  ext y
  simp only [Finset.mem_map, mem_chenLuOrbit_iff, Equiv.coe_toEmbedding]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, rfl | rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (onePointEquiv_chenLuM_smul e α β x))
    · exact Or.inr (Or.inr hinv)
  · rintro (rfl | rfl | rfl)
    · exact ⟨x, Or.inl rfl, rfl⟩
    · exact ⟨chenLuM α β • x, Or.inr (Or.inl rfl), onePointEquiv_chenLuM_smul e α β x⟩
    · exact ⟨(chenLuM α β)⁻¹ • x, Or.inr (Or.inr rfl), hinv⟩

private lemma onePointEquiv_chenLuFactor {F K : Type*} [Field F] [Field K] [Fintype F]
    [Fintype K] [DecidableEq F] [DecidableEq K] (e : F ≃+* K)
    (hqF : Fintype.card F % 3 = 2) (hqK : Fintype.card K % 3 = 2) (α : Fˣ) (β : F) :
    (chenLuFactor hqF α β).mapEquiv (onePointEquiv e.toEquiv) =
      chenLuFactor hqK (Units.map e.toMonoidHom α) (e β) := by
  let σ := onePointEquiv e.toEquiv
  ext f
  rw [mem_mapEquiv_edges_iff, mem_edges_chenLuFactor_iff, mem_edges_chenLuFactor_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨σ x, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨σ.symm y, ?_⟩⟩
  · rw [← onePointEquiv_chenLuOrbit e α β x, hx]
    ext z; simp
  · have h := onePointEquiv_chenLuOrbit e α β (σ.symm y)
    rw [σ.apply_symm_apply] at h
    rw [← hy, ← h]
    ext z; simp [σ]

private lemma image_onePointEquiv_chenLuFactorization {F K : Type*} [Field F] [Field K]
    [Fintype F] [Fintype K] [DecidableEq F] [DecidableEq K] (e : F ≃+* K)
    (hqF : Fintype.card F % 3 = 2) (hqK : Fintype.card K % 3 = 2) :
    (chenLuFactorization hqF).image (mapEquiv (onePointEquiv e.toEquiv)) =
      chenLuFactorization hqK := by
  ext G
  simp only [Finset.mem_image, mem_chenLuFactorization_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨α, β, rfl⟩, rfl⟩
    exact ⟨Units.map e.toMonoidHom α, e β, (onePointEquiv_chenLuFactor e hqF hqK α β).symm⟩
  · rintro ⟨α', β', rfl⟩
    let α : Fˣ := Units.map e.symm.toMonoidHom α'
    have hα : Units.map e.toMonoidHom α = α' := by ext; simp [α]
    refine ⟨chenLuFactor hqF α (e.symm β'), ⟨α, e.symm β', rfl⟩, ?_⟩
    rw [onePointEquiv_chenLuFactor e hqF hqK, hα, e.apply_symm_apply]

/-! ### 2. Dickson–Suzuki subgroup classification and Corollary 3.3 (`cor:whatsubgroups`) -/

section SubgroupClassification

/-- **Theorem 3.2 (`subgroups`, Suzuki Theorem 6.25)**: Subgroup classification of `PSL(2, F)`
over a finite field `F` of cardinality `q = p ^ s` and prime characteristic `p`. -/
theorem psl2_subgroup_classification {F : Type*} [Field F] [Fintype F]
    (p s : ℕ) [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ s)
    (H : Subgroup PSL(2, F)) :
    let d := Nat.gcd 2 (p - 1)
    ((∃ D : Subgroup (DihedralGroup ((p ^ s - 1) / d)), Nonempty (H ≃* D)) ∨
      (∃ D : Subgroup (DihedralGroup ((p ^ s + 1) / d)), Nonempty (H ≃* D))) ∨
    (∃ (K : Subgroup PSL(2, F)) (Q : Sylow p K),
      Nat.card K = p ^ s * (p ^ s - 1) / d ∧
      (Q : Subgroup K).Normal ∧
      IsMulCommutative Q ∧
      (∀ x : Q, x ^ p = 1) ∧
      (∀ [(Q : Subgroup K).Normal], IsCyclic (K ⧸ (Q : Subgroup K))) ∧
      Nat.card (K ⧸ (Q : Subgroup K)) = (p ^ s - 1) / d ∧
      ∃ H' : Subgroup K, Nonempty (H ≃* H')) ∨
    (Nonempty (H ≃* alternatingGroup (Fin 4)) ∨
      Nonempty (H ≃* Equiv.Perm (Fin 4)) ∨
      Nonempty (H ≃* alternatingGroup (Fin 5))) ∨
    (∃ (r : ℕ) (k₀ : Subfield F),
      0 < r ∧ r ∣ s ∧ Nat.card k₀ = p ^ r ∧
      (Nonempty (H ≃* PSL(2, k₀)) ∨ (2 < p ∧ r ≠ s ∧ Nonempty (H ≃* PGL(2, k₀))))) :=
  Matrix.ProjectiveSpecialLinearGroup.subgroup_classification p s
    (by rwa [Nat.card_eq_fintype_card]) H

private lemma three_dvd_chenLuSubgroup_card {F : Type*} [Field F]
    (α : Fˣ) (β : F) : 3 ∣ Nat.card (chenLuSubgroup α β) := by
  let f₀ : chenLuSubgroup α β := ⟨chenLuF F, chenLuF_mem_chenLuSubgroup α β⟩
  have hord : orderOf f₀ = 3 := by rw [← Subgroup.orderOf_coe]; exact orderOf_chenLuF
  exact hord ▸ orderOf_dvd_natCard f₀

/-- **Corollary 3.3 (`cor:whatsubgroups`)**: For an odd prime `q` with `q ≡ 2 (mod 3)`, whenever
`F_{α,β} ≠ F_{1,0}`, the subgroup `H_{α,β} = ⟨f, m_{α,β}⟩ ≤ PSL(2, F)` is isomorphic to `A_4`,
`S_4`, or `A_5`, or equals `PSL(2, F)`. -/
theorem chenLuSubgroup_classification_of_prime {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {q : ℕ} (hq_prime : q.Prime) (hq_odd : Odd q) (hq : Fintype.card F % 3 = 2)
    (hcard : Fintype.card F = q) {α : Fˣ} {β : F}
    (hne : chenLuFactor hq α β ≠ chenLuFactor hq 1 0) :
    Nonempty (chenLuSubgroup α β ≃* alternatingGroup (Fin 4)) ∨
      Nonempty (chenLuSubgroup α β ≃* Equiv.Perm (Fin 4)) ∨
      Nonempty (chenLuSubgroup α β ≃* alternatingGroup (Fin 5)) ∨
      chenLuSubgroup α β = ⊤ := by
  have : Fact q.Prime := ⟨hq_prime⟩
  have hcard1 : Fintype.card F = q ^ 1 := by simpa using hcard
  have : CharP F q := charP_of_card_eq_prime_pow hq_prime hcard1
  have h4 := four_le_card_orderOf_eq_three_chenLuSubgroup hne
  rcases psl2_subgroup_classification q 1 hcard1 (chenLuSubgroup α β) with
    (⟨D, hD⟩ | ⟨D, hD⟩) | hBorel | hPlatonic | hSubfield
  · exact absurd (DihedralGroup.natCard_orderOf_eq_three_le_two_of_subgroup_mulEquiv ⟨D, hD⟩)
      (by omega)
  · exact absurd (DihedralGroup.natCard_orderOf_eq_three_le_two_of_subgroup_mulEquiv ⟨D, hD⟩)
      (by omega)
  · exfalso
    rcases hBorel with ⟨K, _, hKcard, _, _, _, _, _, H', ⟨eH'⟩⟩
    have hd2 : Nat.gcd 2 (q - 1) = 2 := by
      rcases hq_odd with ⟨t, rfl⟩
      exact Nat.gcd_eq_left ⟨t, by omega⟩
    rw [pow_one, hd2] at hKcard
    have h3H : 3 ∣ Nat.card (chenLuSubgroup α β) := three_dvd_chenLuSubgroup_card α β
    have hH_dvd_K : Nat.card (chenLuSubgroup α β) ∣ Nat.card K := by
      rw [Nat.card_congr eH'.toEquiv]
      exact Subgroup.card_subgroup_dvd_card H'
    have h3K : 3 ∣ q * (q - 1) / 2 := hKcard ▸ dvd_trans h3H hH_dvd_K
    have h2_dvd : 2 ∣ q * (q - 1) := by
      rcases hq_odd with ⟨t, rfl⟩
      exact ⟨(2 * t + 1) * t, by rw [Nat.add_sub_cancel]; ring⟩
    have h3mul : 3 ∣ q * (q - 1) := (Nat.mul_div_cancel' h2_dvd) ▸ dvd_mul_of_dvd_right h3K 2
    have hq_mod : q % 3 = 2 := by rw [← hcard]; exact hq
    have hmod : q * (q - 1) % 3 = 2 := by
      have hq1 : 1 ≤ q := hq_prime.pos
      have : (q - 1) % 3 = 1 := by omega
      rw [Nat.mul_mod, hq_mod, this]
    omega
  · rcases hPlatonic with hA4 | hS4 | hA5
    · exact Or.inl hA4
    · exact Or.inr (Or.inl hS4)
    · exact Or.inr (Or.inr (Or.inl hA5))
  · rcases hSubfield with ⟨r, k₀, hr_pos, hr1, hk₀_card, hPSL | ⟨_, hr_ne, _⟩⟩
    · have hr_eq : r = 1 := Nat.dvd_one.mp hr1
      subst hr_eq
      rw [pow_one] at hk₀_card
      obtain ⟨eH⟩ := hPSL
      have hcard_odd : Odd (Fintype.card F) := hcard ▸ hq_odd
      have : NeZero (2 : F) := neZero_two_of_odd_card hcard_odd
      have : NeZero (2 : k₀) := ⟨fun h2 ↦ (NeZero.ne (2 : F)) (by
        have hsub := congrArg k₀.subtype h2
        rwa [show (2 : k₀) = 1 + 1 from one_add_one_eq_two.symm, map_add, map_one,
          one_add_one_eq_two, map_zero] at hsub)⟩
      have hH_card : Nat.card (chenLuSubgroup α β) = Nat.card PSL(2, F) := by
        rw [Nat.card_congr eH.toEquiv,
          Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_of_two_ne_zero k₀,
          Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_of_two_ne_zero F,
          hk₀_card, Nat.card_eq_fintype_card, hcard]
      exact Or.inr (Or.inr (Or.inr (Subgroup.eq_of_le_of_card_ge le_top
        (by rw [Subgroup.card_top, hH_card]))))
    · exact absurd (Nat.dvd_one.mp hr1) hr_ne

/-- Characteristic-`2` companion to Corollary 3.3: for `q = 2 ^ p` (`p` prime) with
`q ≡ 2 (mod 3)`, whenever `F_{α,β} ≠ F_{1,0}`, `H_{α,β}` is isomorphic to `A_4`, `S_4`, or
`A_5`, or equals `PSL(2, F)`. -/
theorem chenLuSubgroup_classification_of_two_pow_prime {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {p : ℕ} (hp : p.Prime) (hq : Fintype.card F % 3 = 2)
    (hcard : Fintype.card F = 2 ^ p) {α : Fˣ} {β : F}
    (hne : chenLuFactor hq α β ≠ chenLuFactor hq 1 0) :
    Nonempty (chenLuSubgroup α β ≃* alternatingGroup (Fin 4)) ∨
      Nonempty (chenLuSubgroup α β ≃* Equiv.Perm (Fin 4)) ∨
      Nonempty (chenLuSubgroup α β ≃* alternatingGroup (Fin 5)) ∨
      chenLuSubgroup α β = ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP F 2 := charP_of_card_eq_prime_pow Nat.prime_two hcard
  have h4 := four_le_card_orderOf_eq_three_chenLuSubgroup hne
  rcases psl2_subgroup_classification 2 p hcard (chenLuSubgroup α β) with
    (⟨D, hD⟩ | ⟨D, hD⟩) | hBorel | hPlatonic | hSubfield
  · exact absurd (DihedralGroup.natCard_orderOf_eq_three_le_two_of_subgroup_mulEquiv ⟨D, hD⟩)
      (by omega)
  · exact absurd (DihedralGroup.natCard_orderOf_eq_three_le_two_of_subgroup_mulEquiv ⟨D, hD⟩)
      (by omega)
  · exfalso
    rcases hBorel with ⟨K, _, hKcard, _, _, _, _, _, H', ⟨eH'⟩⟩
    have hd1 : Nat.gcd 2 (2 - 1) = 1 := by decide
    rw [hd1, Nat.div_one] at hKcard
    have h3H : 3 ∣ Nat.card (chenLuSubgroup α β) := three_dvd_chenLuSubgroup_card α β
    have hH_dvd_K : Nat.card (chenLuSubgroup α β) ∣ Nat.card K := by
      rw [Nat.card_congr eH'.toEquiv]
      exact Subgroup.card_subgroup_dvd_card H'
    have h3K : 3 ∣ 2 ^ p * (2 ^ p - 1) := hKcard ▸ dvd_trans h3H hH_dvd_K
    have h2p_mod : 2 ^ p % 3 = 2 := by rw [← hcard]; exact hq
    have hmod : 2 ^ p * (2 ^ p - 1) % 3 = 2 := by
      have hpos : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 zero_lt_two
      have : (2 ^ p - 1) % 3 = 1 := by omega
      rw [Nat.mul_mod, h2p_mod, this]
    omega
  · rcases hPlatonic with hA4 | hS4 | hA5
    · exact Or.inl hA4
    · exact Or.inr (Or.inl hS4)
    · exact Or.inr (Or.inr (Or.inl hA5))
  · rcases hSubfield with ⟨r, k₀, hr_pos, hrp, hk₀_card, hPSL | ⟨h2lt, _⟩⟩
    · have : CharP k₀ 2 := RingHom.charP k₀.subtype k₀.subtype_injective 2
      rcases (Nat.dvd_prime hp).mp hrp with rfl | rfl
      · exfalso
        rw [pow_one] at hk₀_card
        obtain ⟨eH⟩ := hPSL
        obtain ⟨e3⟩ :=
          Matrix.ProjectiveSpecialLinearGroup.mulEquiv_perm_fin_three_of_natCard_eq_two hk₀_card
        let e : chenLuSubgroup α β ≃* Equiv.Perm (Fin 3) := eH.trans e3
        have hord_eq : Nat.card {g : chenLuSubgroup α β | orderOf g = 3} =
            Nat.card {g : Equiv.Perm (Fin 3) | orderOf g = 3} :=
          Nat.card_congr
            { toFun := fun ⟨g, hg⟩ ↦ ⟨e g, by simpa [e.orderOf_eq] using hg⟩
              invFun := fun ⟨g, hg⟩ ↦ ⟨e.symm g, by simpa [e.symm.orderOf_eq] using hg⟩
              left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (e.symm_apply_apply g)
              right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (e.apply_symm_apply g) }
        have hperm_eq : {g : Equiv.Perm (Fin 3) | orderOf g = 3} =
            {g : Equiv.Perm (Fin 3) | g ^ 3 = 1 ∧ g ≠ 1} := by
          ext g
          simp only [Set.mem_ofPred_eq]
          refine ⟨fun hg ↦ ⟨by have hp := pow_orderOf_eq_one g; rwa [hg] at hp,
            fun h1 ↦ by rw [h1, orderOf_one] at hg; omega⟩, fun ⟨h3, h1⟩ ↦ ?_⟩
          have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
          exact orderOf_eq_prime h3 h1
        have h2card : Nat.card {g : Equiv.Perm (Fin 3) | g ^ 3 = 1 ∧ g ≠ 1} = 2 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          decide
        rw [hord_eq, hperm_eq, h2card] at h4
        omega
      · obtain ⟨eH⟩ := hPSL
        have hH_card : Nat.card (chenLuSubgroup α β) = Nat.card PSL(2, F) := by
          rw [Nat.card_congr eH.toEquiv,
            Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_of_charTwo k₀,
            Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_of_charTwo F,
            hk₀_card, Nat.card_eq_fintype_card, hcard]
        exact Or.inr (Or.inr (Or.inr (Subgroup.eq_of_le_of_card_ge le_top
          (by rw [Subgroup.card_top, hH_card]))))
    · omega

end SubgroupClassification

/-! ### 3. Subfield disconnection helpers and Lemma 3.4 (`c1f:primepowercomb`) -/

section SubfieldDisconnection

private def inSubfieldLine {F : Type*} [Field F] (K : Subfield F) (x : OnePoint F) : Prop :=
  ∀ a : F, x = (a : OnePoint F) → a ∈ K

private lemma inSubfieldLine_infty {F : Type*} [Field F] (K : Subfield F) :
    inSubfieldLine K (∞ : OnePoint F) := fun _ h ↦ absurd h (OnePoint.infty_ne_coe _)

private lemma inSubfieldLine_coe_iff {F : Type*} [Field F] (K : Subfield F) (c : F) :
    inSubfieldLine K (c : OnePoint F) ↔ c ∈ K :=
  ⟨fun h ↦ h c rfl, fun hc _ h ↦ OnePoint.coe_injective h ▸ hc⟩

private lemma inSubfieldLine_chenLuM_smul {F : Type*} [Field F] [DecidableEq F]
    (K : Subfield F) {α : Fˣ} {β : F} (hα : (α : F) ∈ K) (hβ : β ∈ K)
    {x : OnePoint F} (hx : inSubfieldLine K x) :
    inSubfieldLine K (chenLuM α β • x) := by
  induction x using OnePoint.rec with
  | infty =>
    rw [chenLuM_smul_infty, inSubfieldLine_coe_iff]
    exact hβ
  | coe c =>
    have hcK : c ∈ K := (inSubfieldLine_coe_iff K c).mp hx
    by_cases hc : c = (α : F) + β
    · rw [hc, chenLuM_smul_add]
      exact inSubfieldLine_infty K
    · rw [chenLuM_smul_coe α β hc, inSubfieldLine_coe_iff]
      exact K.add_mem hβ (K.div_mem (K.pow_mem hα 2) (K.sub_mem (K.add_mem hα hβ) hcK))

private lemma inSubfieldLine_chenLuM_inv_smul {F : Type*} [Field F] [DecidableEq F]
    (K : Subfield F) {α : Fˣ} {β : F} (hα : (α : F) ∈ K) (hβ : β ∈ K)
    {x : OnePoint F} (hx : inSubfieldLine K x) :
    inSubfieldLine K ((chenLuM α β)⁻¹ • x) := by
  rw [← chenLuM_neg_add]
  exact inSubfieldLine_chenLuM_smul K (K.neg_mem hα) (K.add_mem hα hβ) hx

/-- **Subfield disconnection criterion**: For any subfield `K < F`, if every hypergraph in `𝒮` is
a Chen–Lu `1`-factor `F_{α,β}` with parameters `(α, β)` in `K`, then `finsetUnion 𝒮` is not
connected. -/
theorem not_isConnected_finsetUnion_of_subfield {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 3 = 2) (K : Subfield F) (hK : Nat.card K < Fintype.card F)
    {𝒮 : Finset (TauCeti.UniformHypergraph 3 (OnePoint F))}
    (h𝒮 : ∀ G ∈ 𝒮, ∃ (α : Fˣ) (β : F),
      G = chenLuFactor hq α β ∧ (α : F) ∈ K ∧ β ∈ K) :
    ¬ (TauCeti.UniformHypergraph.finsetUnion 𝒮).IsConnected := by
  have hx_not : ∃ v : F, v ∉ K := by
    by_contra! hall
    have hle : Fintype.card F ≤ Nat.card K := by
      have hinj : Function.Injective (fun v : F ↦ (⟨v, hall v⟩ : K)) :=
        fun _ _ h ↦ congrArg Subtype.val h
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective _ hinj
    omega
  obtain ⟨v, hv⟩ := hx_not
  intro hconn
  rw [isConnected_iff, Hypergraph.isConnected_def] at hconn
  rcases hconn with ⟨_, hreach⟩
  have hr := (Hypergraph.vertReachable_def _ _ _).mp
    (hreach (by simp : (∞ : OnePoint F) ∈ V((finsetUnion 𝒮).toHypergraph))
      (by simp : (v : OnePoint F) ∈ V((finsetUnion 𝒮).toHypergraph)))
  rcases hr with ⟨_, _, hrt⟩
  have hstep : ∀ {u w : OnePoint F}, (finsetUnion 𝒮).toHypergraph.Adj u w →
      inSubfieldLine K u → inSubfieldLine K w := by
    intro u w hadj hu
    rcases hadj with ⟨s, hs, hus, hws⟩
    rw [toHypergraph_edgeSet] at hs
    rcases hs with ⟨e, he, rfl⟩
    rw [mem_edges_finsetUnion_iff] at he
    rcases he with ⟨G, hG, heG⟩
    rcases h𝒮 G hG with ⟨α, β, rfl, hα, hβ⟩
    rcases mem_edges_chenLuFactor_iff.mp heG with ⟨z, rfl⟩
    have hwu : w ∈ chenLuOrbit α β u := chenLuOrbit_eq_of_mem (Finset.mem_coe.mp hus) ▸
      Finset.mem_coe.mp hws
    rcases mem_chenLuOrbit_iff.mp hwu with rfl | rfl | rfl
    · exact hu
    · exact inSubfieldLine_chenLuM_smul K hα hβ hu
    · exact inSubfieldLine_chenLuM_inv_smul K hα hβ hu
  have hpres : ∀ {u w : OnePoint F},
      Relation.ReflTransGen (finsetUnion 𝒮).toHypergraph.Adj u w →
      inSubfieldLine K u → inSubfieldLine K w := by
    intro u w hrt' hu
    induction hrt' with
    | refl => exact hu
    | tail _ hadj ih => exact hstep hadj ih
  exact hv ((inSubfieldLine_coe_iff K v).mp (hpres hrt (inSubfieldLine_infty K)))

/-- **Three distinct Chen–Lu `1`-factors over a subfield of size `≥ 5`**: Whenever
`5 ≤ Nat.card K`, there exist `β₁, β₂ ∈ K` such that `F_{1,0}`, `F_{1,β₁}`, and `F_{1,β₂}`
are pairwise distinct. -/
theorem exists_three_chenLuFactors_of_subfield {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 3 = 2) (K : Subfield F) (hK5 : 5 ≤ Nat.card K) :
    ∃ β₁ β₂ : F, β₁ ∈ K ∧ β₂ ∈ K ∧
      chenLuFactor hq 1 0 ≠ chenLuFactor hq 1 β₁ ∧
      chenLuFactor hq 1 0 ≠ chenLuFactor hq 1 β₂ ∧
      chenLuFactor hq 1 β₁ ≠ chenLuFactor hq 1 β₂ := by
  let _ : Fintype K := Fintype.ofFinite K
  let FK : Finset F := Finset.univ.image (Subtype.val : K → F)
  have hFK_card : 5 ≤ #FK := by
    rw [Finset.card_image_of_injective _ Subtype.coe_injective, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    exact hK5
  have hFK_mem : ∀ x : F, x ∈ FK ↔ x ∈ K := fun x ↦ by
    simp only [FK, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  let S₁ : Finset F := {0, 1}
  have hS₁ : #S₁ ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hne₁ : (FK \ S₁).Nonempty := by
    rw [← Finset.card_pos]
    have hs := Finset.card_sdiff_add_card_inter FK S₁
    have hinter : #(FK ∩ S₁) ≤ #S₁ := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨β₁, hβ₁⟩ := hne₁
  rw [Finset.mem_sdiff, hFK_mem] at hβ₁
  rcases hβ₁ with ⟨hβ₁K, hβ₁_not⟩
  have hβ₁_0 : β₁ ≠ 0 := fun h ↦ hβ₁_not (by simp [S₁, h])
  have hβ₁_1 : β₁ ≠ 1 := fun h ↦ hβ₁_not (by simp [S₁, h])
  let S₂ : Finset F := {0, 1, β₁, 1 + β₁}
  have hS₂ : #S₂ ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
  have hne₂ : (FK \ S₂).Nonempty := by
    rw [← Finset.card_pos]
    have hs := Finset.card_sdiff_add_card_inter FK S₂
    have hinter : #(FK ∩ S₂) ≤ #S₂ := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨β₂, hβ₂⟩ := hne₂
  rw [Finset.mem_sdiff, hFK_mem] at hβ₂
  rcases hβ₂ with ⟨hβ₂K, hβ₂_not⟩
  have hβ₂_0 : β₂ ≠ 0 := fun h ↦ hβ₂_not (by simp [S₂, h])
  have hβ₂_1 : β₂ ≠ 1 := fun h ↦ hβ₂_not (by simp [S₂, h])
  have hβ₂_b1 : β₂ ≠ β₁ := fun h ↦ hβ₂_not (by simp [S₂, h])
  have hβ₂_add : β₂ ≠ 1 + β₁ := fun h ↦ hβ₂_not (by simp [S₂, h])
  refine ⟨β₁, β₂, hβ₁K, hβ₂K, ?_, ?_, ?_⟩
  · intro h
    rw [eq_comm, chenLuFactor_eq_one_zero_iff] at h
    rcases h with ⟨_, h0⟩ | ⟨_, h1⟩
    exacts [hβ₁_0 h0, hβ₁_1 h1]
  · intro h
    rw [eq_comm, chenLuFactor_eq_one_zero_iff] at h
    rcases h with ⟨_, h0⟩ | ⟨_, h1⟩
    exacts [hβ₂_0 h0, hβ₂_1 h1]
  · intro h
    rw [chenLuFactor_eq_iff] at h
    rcases h with ⟨_, hb⟩ | ⟨_, hb⟩
    · exact hβ₂_b1 hb
    · rw [Units.val_one] at hb
      exact hβ₂_add hb

/-- **Lemma 3.4 (`c1f:primepowercomb`, odd prime-power case)**: If `Fintype.card F = p ^ ℓ` for a
prime `p ≥ 5` and integer `ℓ ≥ 2` with `Fintype.card F % 3 = 2`, then `ℱ_q` is not a connected
`1`-factorisation. -/
theorem not_isConnectedOneFactorization_of_prime_pow_ge_five_ge_two
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p ℓ : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hℓ : 2 ≤ ℓ)
    (hcard : Fintype.card F = p ^ ℓ) (hq : Fintype.card F % 3 = 2) :
    ¬ (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsConnectedOneFactorization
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
  obtain ⟨β₁, _, hβ₁K, _, hne, _, _⟩ :=
    exists_three_chenLuFactors_of_subfield hq K (hK_card ▸ hp5)
  have hdisc := not_isConnected_finsetUnion_of_subfield hq K hK_lt
    (𝒮 := {chenLuFactor hq 1 0, chenLuFactor hq 1 β₁}) (fun G hG ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hG
      rcases hG with rfl | rfl
      · exact ⟨1, 0, rfl, K.one_mem, K.zero_mem⟩
      · exact ⟨1, β₁, rfl, K.one_mem, hβ₁K⟩)
  rw [finsetUnion_pair] at hdisc
  intro hconn
  exact hdisc ((isConnectedOneFactorization_iff.mp hconn).2 _
    (chenLuFactor_mem_chenLuFactorization hq 1 0) _
    (chenLuFactor_mem_chenLuFactorization hq 1 β₁) hne)

/-- **Lemma 3.4 (`c1f:primepowercomb`, composite power of `2` case)**: If `Fintype.card F = 2 ^ r`
for an odd composite integer `r > 1` with `Fintype.card F % 3 = 2`, then `ℱ_q` is not a
connected `1`-factorisation. -/
theorem not_isConnectedOneFactorization_of_two_pow_odd_composite
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r : ℕ} (hodd : Odd r) (hr1 : 1 < r) (hr_not_prime : ¬ r.Prime)
    (hcard : Fintype.card F = 2 ^ r) (hq : Fintype.card F % 3 = 2) :
    ¬ (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsConnectedOneFactorization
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
  obtain ⟨β₁, _, hβ₁K, _, hne, _, _⟩ := exists_three_chenLuFactors_of_subfield hq K hK5
  have hdisc := not_isConnected_finsetUnion_of_subfield hq K hK_lt
    (𝒮 := {chenLuFactor hq 1 0, chenLuFactor hq 1 β₁}) (fun G hG ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hG
      rcases hG with rfl | rfl
      · exact ⟨1, 0, rfl, K.one_mem, K.zero_mem⟩
      · exact ⟨1, β₁, rfl, K.one_mem, hβ₁K⟩)
  rw [finsetUnion_pair] at hdisc
  intro hconn
  exact hdisc ((isConnectedOneFactorization_iff.mp hconn).2 _
    (chenLuFactor_mem_chenLuFactorization hq 1 0) _
    (chenLuFactor_mem_chenLuFactorization hq 1 β₁) hne)

end SubfieldDisconnection

/-! ### 4. Tetrahedral (`A_4`) pigeonhole and Lemma 3.5 (`c1f:oddprimec1f`) -/

section TetrahedralPigeonhole

private lemma zpowers_chenLuM_eq_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {hq : Fintype.card F % 3 = 2} {α₁ α₂ : Fˣ} {β₁ β₂ : F} :
    Subgroup.zpowers (chenLuM α₁ β₁) = Subgroup.zpowers (chenLuM α₂ β₂) ↔
      chenLuFactor hq α₁ β₁ = chenLuFactor hq α₂ β₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : chenLuM α₂ β₂ ∈ Subgroup.zpowers (chenLuM α₁ β₁) := by
      rw [h]; exact Subgroup.mem_zpowers _
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, hk⟩
    have hpow : (chenLuM α₁ β₁) ^ k = (chenLuM α₁ β₁) ^ (k % 3) := by
      have hdiv : k = 3 * (k / 3) + k % 3 := by omega
      conv_lhs => rw [hdiv, _root_.zpow_add, _root_.zpow_mul,
        show (chenLuM α₁ β₁) ^ (3 : ℤ) = 1 by simp, _root_.one_zpow, one_mul]
    rw [hpow] at hk
    have hlt := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 3)
    have hnn := Int.emod_nonneg k (by decide : (3 : ℤ) ≠ 0)
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h0 | h1 | h2
    · exfalso; rw [h0, zpow_zero] at hk; exact chenLuM_ne_one α₂ β₂ hk.symm
    · rw [h1, zpow_one] at hk
      rcases chenLuM_eq_iff.mp hk.symm with ⟨rfl, rfl⟩; rfl
    · have hinv : (chenLuM α₁ β₁)⁻¹ = chenLuM α₂ β₂ := by simpa [h2] using hk
      rcases chenLuM_eq_inv_iff.mp hinv.symm with ⟨rfl, rfl⟩
      exact (chenLuFactor_neg_add hq α₁ β₁).symm
  · rcases chenLuFactor_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [chenLuM_neg_add, Subgroup.zpowers_inv]

/-- **Subgroup-order disconnection criterion**: If every Chen–Lu `1`-factor `F_{α,β} ∈ 𝒮` has
`m_{α,β} ∈ H` for a subgroup `H ≤ PSL(2, F)` with `Nat.card H ≤ Fintype.card F`, then
`finsetUnion 𝒮` is not connected. -/
theorem not_isConnected_finsetUnion_of_subgroup_card_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {hq : Fintype.card F % 3 = 2} {H : Subgroup PSL(2, F)}
    (hcard : Nat.card H ≤ Fintype.card F)
    {𝒮 : Finset (TauCeti.UniformHypergraph 3 (OnePoint F))}
    (h𝒮 : ∀ G ∈ 𝒮, ∃ (α : Fˣ) (β : F), G = chenLuFactor hq α β ∧ chenLuM α β ∈ H) :
    ¬ (TauCeti.UniformHypergraph.finsetUnion 𝒮).IsConnected := by
  intro hconn
  rw [isConnected_iff, Hypergraph.isConnected_def] at hconn
  rcases hconn with ⟨_, hreach⟩
  have hstep : ∀ {u w : OnePoint F}, (finsetUnion 𝒮).toHypergraph.Adj u w →
      ∃ g : H, g • u = w := by
    intro u w hadj
    rcases hadj with ⟨s, hs, hus, hws⟩
    rw [toHypergraph_edgeSet] at hs
    rcases hs with ⟨e, he, rfl⟩
    rw [mem_edges_finsetUnion_iff] at he
    rcases he with ⟨G, hG, heG⟩
    rcases h𝒮 G hG with ⟨α, β, rfl, hmH⟩
    rcases mem_edges_chenLuFactor_iff.mp heG with ⟨z, rfl⟩
    have hwu : w ∈ chenLuOrbit α β u := chenLuOrbit_eq_of_mem (Finset.mem_coe.mp hus) ▸
      Finset.mem_coe.mp hws
    rcases mem_chenLuOrbit_iff_exists_zpow.mp hwu with ⟨k, rfl⟩
    exact ⟨⟨(chenLuM α β) ^ k, Subgroup.zpow_mem H hmH k⟩, rfl⟩
  have hpres : ∀ y : OnePoint F,
      Relation.ReflTransGen (finsetUnion 𝒮).toHypergraph.Adj (∞ : OnePoint F) y →
      ∃ g : H, g • (∞ : OnePoint F) = y := fun y hrt ↦ by
    induction hrt with
    | refl => exact ⟨1, one_smul _ _⟩
    | tail _ hadj ih =>
      rcases ih with ⟨g, hg⟩
      rcases hstep hadj with ⟨h, hh⟩
      exact ⟨h * g, by rw [mul_smul, hg, hh]⟩
  have hsurj : Function.Surjective (fun g : H ↦ g • (∞ : OnePoint F)) := fun y ↦
    hpres y ((Hypergraph.vertReachable_def _ _ _).mp
      (hreach (by simp : (∞ : OnePoint F) ∈ V((finsetUnion 𝒮).toHypergraph))
        (by simp : y ∈ V((finsetUnion 𝒮).toHypergraph)))).2.2
  have hle : Fintype.card (OnePoint F) ≤ Nat.card H := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective _ hsurj
  rw [card_onePoint_eq] at hle
  omega

/-- **Tetrahedral (`A_4`) pigeonhole lemma**: Over any finite field `F` of odd cardinality
`q ≡ 2 (mod 3)`, there exists a subgroup `A ≤ PSL(2, F)` isomorphic to `A_4` containing three
transformations `m_{α₁,β₁}, m_{α₂,β₂}, m_{α₃,β₃}` whose Chen–Lu `1`-factors are pairwise
distinct. -/
theorem exists_alternating_fin_four_containing_three_chenLuFactors
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 3 = 2) (hodd : Odd (Fintype.card F)) :
    ∃ (A : Subgroup PSL(2, F)) (α₁ α₂ α₃ : Fˣ) (β₁ β₂ β₃ : F),
      Nonempty (A ≃* alternatingGroup (Fin 4)) ∧
      chenLuM α₁ β₁ ∈ A ∧ chenLuM α₂ β₂ ∈ A ∧ chenLuM α₃ β₃ ∈ A ∧
      chenLuFactor hq α₁ β₁ ≠ chenLuFactor hq α₂ β₂ ∧
      chenLuFactor hq α₁ β₁ ≠ chenLuFactor hq α₃ β₃ ∧
      chenLuFactor hq α₂ β₂ ≠ chenLuFactor hq α₃ β₃ := by
  classical
  have : NeZero (2 : F) := neZero_two_of_odd_card hodd
  set q := Fintype.card F
  have h3_dvd : 3 ∣ q + 1 := by omega
  have hq5 : 5 ≤ q := by
    have h2 : 2 ≤ q := Fintype.one_lt_card
    have hne2 : q ≠ 2 := fun h ↦ by
      rw [h] at hodd
      exact (Nat.not_odd_iff_even.mpr (by decide : Even 2)) hodd
    omega
  let 𝒞 := {C : Subgroup PSL(2, F) // Nat.card C = 3}
  let 𝒜 := {A : Subgroup PSL(2, F) // Nonempty (A ≃* alternatingGroup (Fin 4))}
  have _ : Finite (Subgroup PSL(2, F)) :=
    Finite.of_injective (SetLike.coe : Subgroup PSL(2, F) → Set PSL(2, F)) SetLike.coe_injective
  let _ : Fintype 𝒞 := Fintype.ofFinite 𝒞
  let _ : Fintype 𝒜 := Fintype.ofFinite 𝒜
  let to𝒞 : chenLuFactorization hq → 𝒞 := fun G ↦
    let α := (mem_chenLuFactorization_iff.mp G.2).choose
    let β := (mem_chenLuFactorization_iff.mp G.2).choose_spec.choose
    ⟨Subgroup.zpowers (chenLuM α β), by rw [Nat.card_zpowers, orderOf_chenLuM]⟩
  have hto𝒞_spec : ∀ G : chenLuFactorization hq,
      ∃ (α : Fˣ) (β : F), chenLuFactor hq α β = G.1 ∧
        (to𝒞 G).1 = Subgroup.zpowers (chenLuM α β) := fun G ↦ by
    let α := (mem_chenLuFactorization_iff.mp G.2).choose
    let β := (mem_chenLuFactorization_iff.mp G.2).choose_spec.choose
    exact ⟨α, β, (mem_chenLuFactorization_iff.mp G.2).choose_spec.choose_spec, rfl⟩
  have hto𝒞_inj : Function.Injective to𝒞 := fun G₁ G₂ hEq ↦ by
    obtain ⟨α₁, β₁, hG₁, hC₁⟩ := hto𝒞_spec G₁
    obtain ⟨α₂, β₂, hG₂, hC₂⟩ := hto𝒞_spec G₂
    have hzp : Subgroup.zpowers (chenLuM α₁ β₁) = Subgroup.zpowers (chenLuM α₂ β₂) :=
      hC₁.symm.trans ((congrArg Subtype.val hEq).trans hC₂)
    exact Subtype.ext (hG₁.symm.trans ((zpowers_chenLuM_eq_iff.mp hzp).trans hG₂))
  have h𝒞_card : Fintype.card 𝒞 = q * (q - 1) / 2 := by
    rw [← Nat.card_eq_fintype_card,
      Matrix.ProjectiveSpecialLinearGroup.natCard_order_three_subgroups_of_three_dvd_add_one
        (k := F) (by rw [Nat.card_eq_fintype_card]; exact h3_dvd),
      Nat.card_eq_fintype_card]
  have hto𝒞_bij : Function.Bijective to𝒞 :=
    (Fintype.bijective_iff_injective_and_card to𝒞).mpr ⟨hto𝒞_inj, by
      rw [Fintype.card_coe, card_chenLuFactorization hq, h𝒞_card]⟩
  have h𝒜_card : Fintype.card 𝒜 = q * (q ^ 2 - 1) / 24 := by
    rw [← Nat.card_eq_fintype_card,
      Matrix.ProjectiveSpecialLinearGroup.natCard_alternating_fin_four_subgroups (k := F),
      Nat.card_eq_fintype_card]
  have hC_count : ∀ C : 𝒞, #(Finset.univ.filter fun A : 𝒜 ↦ C.1 ≤ A.1) = (q + 1) / 3 := by
    intro C
    have hnat :=
      Matrix.ProjectiveSpecialLinearGroup.natCard_alternating_fin_four_containing_order_three
        (k := F) (by rw [Nat.card_eq_fintype_card]; exact h3_dvd) C.2
    have heq : (Finset.univ.filter fun A : 𝒜 ↦ C.1 ≤ A.1) ≃
        {A : Subgroup PSL(2, F) // C.1 ≤ A ∧ Nonempty (A ≃* alternatingGroup (Fin 4))} :=
      ⟨fun ⟨⟨A, hA⟩, hm⟩ ↦ ⟨A, (Finset.mem_filter.mp hm).2, hA⟩,
       fun ⟨A, hle, hA⟩ ↦ ⟨⟨A, hA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩,
       fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
    rw [← Fintype.card_coe, Fintype.card_congr heq, ← Nat.card_eq_fintype_card, hnat,
      Nat.card_eq_fintype_card]
  have hA_count : ∀ A : 𝒜, #(Finset.univ.filter fun C : 𝒞 ↦ C.1 ≤ A.1) = 4 := by
    intro A
    have hnat :=
      Matrix.ProjectiveSpecialLinearGroup.natCard_order_three_subgroups_of_alternating_fin_four A.2
    have heq : (Finset.univ.filter fun C : 𝒞 ↦ C.1 ≤ A.1) ≃
        {C : Subgroup PSL(2, F) // C ≤ A.1 ∧ Nat.card C = 3} :=
      ⟨fun ⟨⟨C, hC⟩, hm⟩ ↦ ⟨C, (Finset.mem_filter.mp hm).2, hC⟩,
       fun ⟨C, hle, hC⟩ ↦ ⟨⟨C, hC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩,
       fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
    rw [← Fintype.card_coe, Fintype.card_congr heq, ← Nat.card_eq_fintype_card, hnat]
  have hsum_eq : ∑ A : 𝒜, #(Finset.univ.filter fun C : 𝒞 ↦ C.1 ≤ A.1) =
      ∑ C : 𝒞, #(Finset.univ.filter fun A : 𝒜 ↦ C.1 ≤ A.1) := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h𝒜_pos : 0 < Fintype.card 𝒜 := by
    rw [h𝒜_card]
    have hle : 24 ≤ q * (q ^ 2 - 1) := by
      have h25 : 25 ≤ q ^ 2 := by nlinarith
      have h24 : 24 ≤ q ^ 2 - 1 := by omega
      nlinarith
    exact Nat.div_pos hle (by decide)
  have hleft : ∑ A : 𝒜, #(Finset.univ.filter fun C : 𝒞 ↦ C.1 ≤ A.1) = 4 * Fintype.card 𝒜 := by
    rw [Finset.sum_congr rfl fun A _ ↦ hA_count A, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm]
  have hright : ∑ C : 𝒞, #(Finset.univ.filter fun A : 𝒜 ↦ C.1 ≤ A.1) =
      Fintype.card 𝒞 * ((q + 1) / 3) := by
    rw [Finset.sum_congr rfl fun C _ ↦ hC_count C, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  have h_double : 2 * Fintype.card 𝒜 < Fintype.card 𝒞 * ((q + 1) / 3) := by
    rw [← hright, ← hsum_eq, hleft]
    omega
  have hex_A : ∃ A : 𝒜, 2 < #(Finset.univ.filter fun C : 𝒞 ↦ C.1 ≤ A.1) := by
    by_contra! hle2
    have hsum_le :
        ∑ A : 𝒜, #(Finset.univ.filter fun C : 𝒞 ↦ C.1 ≤ A.1) ≤ 2 * Fintype.card 𝒜 :=
      calc ∑ A : 𝒜, #(Finset.univ.filter fun C : 𝒞 ↦ C.1 ≤ A.1)
          ≤ ∑ _A : 𝒜, 2 := Finset.sum_le_sum fun A _ ↦ hle2 A
        _ = 2 * Fintype.card 𝒜 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    omega
  obtain ⟨A, hA3⟩ := hex_A
  set S : Finset 𝒞 := Finset.univ.filter fun C : 𝒞 ↦ C.1 ≤ A.1
  obtain ⟨C₁, hC₁⟩ := Finset.card_pos.mp (by omega : 0 < #S)
  have hS1 : 0 < #(S.erase C₁) := by rw [Finset.card_erase_of_mem hC₁]; omega
  obtain ⟨C₂, hC₂⟩ := Finset.card_pos.mp hS1
  have hS2 : 0 < #((S.erase C₁).erase C₂) := by
    rw [Finset.card_erase_of_mem hC₂, Finset.card_erase_of_mem hC₁]; omega
  obtain ⟨C₃, hC₃⟩ := Finset.card_pos.mp hS2
  have h12 : C₁ ≠ C₂ := (Finset.mem_erase.mp hC₂).1.symm
  have h13 : C₁ ≠ C₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp hC₃).2).1.symm
  have h23 : C₂ ≠ C₃ := (Finset.mem_erase.mp hC₃).1.symm
  have hC₁S : C₁.1 ≤ A.1 := (Finset.mem_filter.mp hC₁).2
  have hC₂S : C₂.1 ≤ A.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hC₂).2).2
  have hC₃S : C₃.1 ≤ A.1 :=
    (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hC₃).2).2).2
  obtain ⟨G₁, hG₁⟩ := hto𝒞_bij.2 C₁
  obtain ⟨G₂, hG₂⟩ := hto𝒞_bij.2 C₂
  obtain ⟨G₃, hG₃⟩ := hto𝒞_bij.2 C₃
  obtain ⟨α₁, β₁, hG₁_eq, hC₁_zp⟩ := hto𝒞_spec G₁
  obtain ⟨α₂, β₂, hG₂_eq, hC₂_zp⟩ := hto𝒞_spec G₂
  obtain ⟨α₃, β₃, hG₃_eq, hC₃_zp⟩ := hto𝒞_spec G₃
  have hF₁₂ : chenLuFactor hq α₁ β₁ ≠ chenLuFactor hq α₂ β₂ := fun h ↦ h12 <| by
    have hG : G₁ = G₂ := Subtype.ext (hG₁_eq.symm.trans (h.trans hG₂_eq))
    rw [← hG₁, ← hG₂, hG]
  have hF₁₃ : chenLuFactor hq α₁ β₁ ≠ chenLuFactor hq α₃ β₃ := fun h ↦ h13 <| by
    have hG : G₁ = G₃ := Subtype.ext (hG₁_eq.symm.trans (h.trans hG₃_eq))
    rw [← hG₁, ← hG₃, hG]
  have hF₂₃ : chenLuFactor hq α₂ β₂ ≠ chenLuFactor hq α₃ β₃ := fun h ↦ h23 <| by
    have hG : G₂ = G₃ := Subtype.ext (hG₂_eq.symm.trans (h.trans hG₃_eq))
    rw [← hG₂, ← hG₃, hG]
  refine ⟨A.1, α₁, α₂, α₃, β₁, β₂, β₃, A.2, ?_, ?_, ?_, hF₁₂, hF₁₃, hF₂₃⟩
  · exact hC₁S (by rw [← hG₁, hC₁_zp]; exact Subgroup.mem_zpowers _)
  · exact hC₂S (by rw [← hG₂, hC₂_zp]; exact Subgroup.mem_zpowers _)
  · exact hC₃S (by rw [← hG₃, hC₃_zp]; exact Subgroup.mem_zpowers _)

/-- **Lemma 3.5 (`c1f:oddprimec1f`)**: For an odd prime `q > 11` with `q ≡ 2 (mod 3)`, `ℱ_q` is
not a connected `1`-factorisation. -/
theorem not_isConnectedOneFactorization_of_prime_gt_eleven
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq_prime : (Fintype.card F).Prime) (h11 : 11 < Fintype.card F)
    (hq : Fintype.card F % 3 = 2) :
    ¬ (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsConnectedOneFactorization
        (chenLuFactorization hq) := by
  have hodd : Odd (Fintype.card F) :=
    Nat.odd_iff.mpr (hq_prime.eq_two_or_odd.resolve_left (by omega))
  obtain ⟨A, α₁, α₂, _, β₁, β₂, _, ⟨eA⟩, hm₁, hm₂, _, hne, _, _⟩ :=
    exists_alternating_fin_four_containing_three_chenLuFactors hq hodd
  have hA_card : Nat.card A ≤ Fintype.card F := by
    have h12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]
      decide
    rw [Nat.card_congr eA.toEquiv, h12]
    omega
  have hdisc := not_isConnected_finsetUnion_of_subgroup_card_le hA_card
    (𝒮 := {chenLuFactor hq α₁ β₁, chenLuFactor hq α₂ β₂}) (fun G hG ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hG
      rcases hG with rfl | rfl
      · exact ⟨α₁, β₁, rfl, hm₁⟩
      · exact ⟨α₂, β₂, rfl, hm₂⟩)
  rw [finsetUnion_pair] at hdisc
  intro hconn
  exact hdisc ((isConnectedOneFactorization_iff.mp hconn).2 _
    (chenLuFactor_mem_chenLuFactorization hq α₁ β₁) _
    (chenLuFactor_mem_chenLuFactorization hq α₂ β₂) hne)

end TetrahedralPigeonhole

/-! ### 5. Serre's characteristic-`2` criterion (`a4s4a5`) and Lemma 3.7 (`c1f:2primepowerc1f`) -/

section CharacteristicTwo

open Matrix.ProjectiveSpecialLinearGroup in
/-- **Lemma 3.6 (`a4s4a5`, Serre §2.5 Remarque)**: Over a finite field `F` of characteristic `2`,
`PSL(2, F) ≃* PGL(2, F)`, `PSL(2, F)` contains no subgroup isomorphic to `S_4`, `PSL(2, F)`
contains `A_4` iff `∃ x : F, x ^ 2 + x = 1`, and `PSL(2, F)` contains `A_5` iff
`∃ x y z : F, x ^ 2 + x = 1 ∧ y ^ 2 + z ^ 2 = -1`. -/
theorem serre_charTwo_a4_s4_a5 {F : Type*} [Field F] [Finite F] [CharP F 2] :
    Nonempty (PSL(2, F) ≃* PGL(2, F)) ∧
      (¬ ∃ H : Subgroup PSL(2, F), Nonempty (H ≃* Equiv.Perm (Fin 4))) ∧
      ((∃ H : Subgroup PSL(2, F), Nonempty (H ≃* alternatingGroup (Fin 4))) ↔
        ∃ x : F, x ^ 2 + x = 1) ∧
      ((∃ H : Subgroup PSL(2, F), Nonempty (H ≃* alternatingGroup (Fin 5))) ↔
        ∃ x y z : F, x ^ 2 + x = 1 ∧ y ^ 2 + z ^ 2 = -1) :=
  ⟨⟨equivPGL2OfCharTwo F⟩,
    not_exists_subgroup_mulEquiv_perm_fin_four_of_charTwo,
    exists_subgroup_mulEquiv_alternating_fin_four_iff_of_charTwo,
    exists_subgroup_mulEquiv_alternating_fin_five_iff_of_charTwo⟩

/-- **Lemma 3.7 (`c1f:2primepowerc1f`)**: If `q = 2 ^ p` for an odd prime `p` (equivalently any
prime `p` with `2 ^ p ≡ 2 (mod 3)`), then `ℱ_q` is a connected `1`-factorisation. -/
theorem isConnectedOneFactorization_of_two_pow_prime {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {p : ℕ} (hp : p.Prime) (hcard : Fintype.card F = 2 ^ p)
    (hq : Fintype.card F % 3 = 2) :
    (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsConnectedOneFactorization
      (chenLuFactorization hq) := by
  have : CharP F 2 := charP_of_card_eq_prime_pow Nat.prime_two hcard
  have hno_quad : ¬ ∃ x : F, x ^ 2 + x = 1 := fun ⟨x, hx⟩ ↦ by
    have h2 : (2 : F) = 0 := by rw [← Nat.cast_two, CharP.cast_eq_zero]
    exact sq_sub_add_one_ne_zero_of_card_mod_three_eq_two hq x
      (by linear_combination hx + (1 - x) * h2)
  rcases serre_charTwo_a4_s4_a5 (F := F) with ⟨_, hno_S4, hA4_iff, hA5_iff⟩
  have hno_A4 : ¬ ∃ H : Subgroup PSL(2, F), Nonempty (H ≃* alternatingGroup (Fin 4)) :=
    mt hA4_iff.mp hno_quad
  have hno_A5 : ¬ ∃ H : Subgroup PSL(2, F), Nonempty (H ≃* alternatingGroup (Fin 5)) := by
    rintro ⟨H, hH⟩
    rcases hA5_iff.mp ⟨H, hH⟩ with ⟨x, _, _, hx, _⟩
    exact hno_quad ⟨x, hx⟩
  rw [isConnectedOneFactorization_iff_forall_isPretransitive hq]
  intro α β hne
  have htop : chenLuSubgroup α β = ⊤ := by
    rcases chenLuSubgroup_classification_of_two_pow_prime hp hq hcard hne with
      hA4 | hS4 | hA5 | htop
    · exact absurd ⟨chenLuSubgroup α β, hA4⟩ hno_A4
    · exact absurd ⟨chenLuSubgroup α β, hS4⟩ hno_S4
    · exact absurd ⟨chenLuSubgroup α β, hA5⟩ hno_A5
    · exact htop
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq PSL(2, F) x y
  exact ⟨⟨g, htop.symm ▸ Subgroup.mem_top g⟩, hg⟩

end CharacteristicTwo

/-! ### 6. Base cases (`q = 2, 5, 11`) and Theorem 1.1 (`firstmain`) -/

section BaseCasesAndMainTheorem

/-- **Base case `q = 2`**: `ℱ_2` is a connected `1`-factorisation of `K_3^3`. -/
theorem isConnectedOneFactorization_of_card_eq_two {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : Fintype.card F % 3 = 2) (hcard : Fintype.card F = 2) :
    (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsConnectedOneFactorization
      (chenLuFactorization hq) :=
  IsConnectedOneFactorization.of_card_le_one (isOneFactorization_chenLuFactorization hq)
    (by rw [card_chenLuFactorization hq, hcard])

/-- **Base case `q = 5`**: `ℱ_5` is a connected `1`-factorisation of `K_6^3`. -/
theorem isConnectedOneFactorization_of_card_eq_five {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : Fintype.card F % 3 = 2) (hcard : Fintype.card F = 5) :
    (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsConnectedOneFactorization
      (chenLuFactorization hq) :=
  (isUniformConnectedOneFactorization_of_card_eq_six (by rw [card_onePoint_eq, hcard])
    (isOneFactorization_chenLuFactorization hq)).isConnectedOneFactorization

section ZModElevenCheck

local instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

private def inv11 (x : ZMod 11) : ZMod 11 :=
  match x with
  | 0 => 0 | 1 => 1 | 2 => 6 | 3 => 4 | 4 => 3 | 5 => 9
  | 6 => 2 | 7 => 8 | 8 => 7 | 9 => 5 | 10 => 10

private lemma inv11_zero : inv11 0 = 0 := rfl

private lemma mul_inv11_eq_one : ∀ x : ZMod 11, x ≠ 0 → x * inv11 x = 1 := by decide

private lemma inv11_eq_inv (x : ZMod 11) : inv11 x = x⁻¹ := by
  by_cases hx : x = 0
  · subst hx; simp [inv11_zero]
  · exact (inv_eq_of_mul_eq_one_right (mul_inv11_eq_one x hx)).symm

private def toVertex11 (v : Fin 12) : OnePoint (ZMod 11) :=
  if (v : ℕ) = 11 then ∞ else (((v : ℕ) : ZMod 11) : OnePoint (ZMod 11))

private lemma toVertex11_coe (z : ZMod 11) :
    toVertex11 ⟨z.val, Nat.lt_succ_of_lt z.val_lt⟩ = (z : OnePoint (ZMod 11)) := by
  have hne : z.val ≠ 11 := z.val_lt.ne
  simp [toVertex11, hne]

private lemma toVertex11_surjective : Function.Surjective toVertex11 := by
  intro y
  induction y using OnePoint.rec with
  | infty => exact ⟨11, by simp [toVertex11]⟩
  | coe z => exact ⟨⟨z.val, Nat.lt_succ_of_lt z.val_lt⟩, toVertex11_coe z⟩

private def fOrb11 : Fin 12 → Fin 4
  | 0 => 0 | 1 => 0 | 11 => 0
  | 2 => 1 | 6 => 1 | 10 => 1
  | 3 => 2 | 5 => 2 | 8 => 2
  | 4 => 3 | 7 => 3 | 9 => 3

private def orbVerts11 : Fin 4 → List (Fin 12)
  | 0 => [11, 0, 1]
  | 1 => [2, 6, 10]
  | 2 => [3, 5, 8]
  | 3 => [4, 7, 9]

private def m11 (a b : ZMod 11) (v : Fin 12) : Fin 12 :=
  if (v : ℕ) = 11 then ⟨b.val, Nat.lt_succ_of_lt b.val_lt⟩
  else
    let x : ZMod 11 := (v : ℕ)
    if x = a + b then 11
    else
      let y : ZMod 11 := b + a ^ 2 * inv11 (a + b - x)
      ⟨y.val, Nat.lt_succ_of_lt y.val_lt⟩

private lemma toVertex11_m11 (a : (ZMod 11)ˣ) (b : ZMod 11) (v : Fin 12) :
    toVertex11 (m11 a.val b v) = chenLuM a b • toVertex11 v := by
  by_cases hv : (v : ℕ) = 11
  · have hm : m11 a.val b v = ⟨b.val, Nat.lt_succ_of_lt b.val_lt⟩ := by simp [m11, hv]
    have htv : toVertex11 v = ∞ := by simp [toVertex11, hv]
    rw [hm, htv, toVertex11_coe b, chenLuM_smul_infty]
  · let x : ZMod 11 := (v : ℕ)
    have hvx : toVertex11 v = (x : OnePoint (ZMod 11)) := by simp [toVertex11, hv, x]
    rw [hvx]
    by_cases hsum : x = (a : ZMod 11) + b
    · have hm : m11 a.val b v = 11 := by simp [m11, hv, x, hsum]
      rw [hm, hsum, chenLuM_smul_add]
      simp [toVertex11]
    · let y : ZMod 11 := b + (a : ZMod 11) ^ 2 * inv11 ((a : ZMod 11) + b - x)
      have hm : m11 a.val b v = ⟨y.val, Nat.lt_succ_of_lt y.val_lt⟩ := by
        simp [m11, hv, x, hsum, y]
      rw [hm, toVertex11_coe y, chenLuM_smul_coe a b hsum, OnePoint.coe_eq_coe]
      simp [y, inv11_eq_inv, div_eq_mul_inv]

private lemma fOrb11_eq_iff_m11_one_zero :
    ∀ v w : Fin 12, fOrb11 v = fOrb11 w →
      w = v ∨ w = m11 1 0 v ∨ w = m11 1 0 (m11 1 0 v) := by
  decide

private lemma chenLuF_orbit_eq_of_fOrb11_eq {v w : Fin 12} (h : fOrb11 v = fOrb11 w) :
    ∃ k : Fin 3, (chenLuF (ZMod 11)) ^ (k : ℕ) • toVertex11 v = toVertex11 w := by
  have hm : ∀ u : Fin 12, toVertex11 (m11 1 0 u) = chenLuF (ZMod 11) • toVertex11 u := by
    intro u
    rw [show (1 : ZMod 11) = ((1 : (ZMod 11)ˣ) : ZMod 11) from rfl,
      toVertex11_m11 (1 : (ZMod 11)ˣ) 0 u, chenLuM_one_zero]
  rcases fOrb11_eq_iff_m11_one_zero v w h with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [hm v]⟩
  · exact ⟨2, by rw [Fin.val_two, pow_two, mul_smul, ← hm v, ← hm (m11 1 0 v)]⟩

private def stepOrb11 (a b : ZMod 11) (s : Bool × Bool × Bool × Bool) :
    Bool × Bool × Bool × Bool :=
  let getS : Fin 4 → Bool
    | 0 => s.1 | 1 => s.2.1 | 2 => s.2.2.1 | 3 => s.2.2.2
  let reach (j : Fin 4) : Bool :=
    getS j || (getS 0 && (orbVerts11 0).any fun v ↦ fOrb11 (m11 a b v) == j) ||
      (getS 1 && (orbVerts11 1).any fun v ↦ fOrb11 (m11 a b v) == j) ||
      (getS 2 && (orbVerts11 2).any fun v ↦ fOrb11 (m11 a b v) == j) ||
      (getS 3 && (orbVerts11 3).any fun v ↦ fOrb11 (m11 a b v) == j)
  (reach 0, reach 1, reach 2, reach 3)

private def reachAll11 (a b : ZMod 11) : Bool :=
  let s1 := stepOrb11 a b (true, false, false, false)
  let s2 := stepOrb11 a b s1
  let s3 := stepOrb11 a b s2
  s3.1 && s3.2.1 && s3.2.2.1 && s3.2.2.2

private lemma reachAll11_all :
    ∀ (a b : ZMod 11), a ≠ 0 → ¬ ((a = 1 ∧ b = 0) ∨ (a = 10 ∧ b = 1)) →
      reachAll11 a b = true := by
  decide

private lemma orbVerts11_fOrb11 :
    ∀ (i : Fin 4) (v : Fin 12), v ∈ orbVerts11 i → fOrb11 v = i := by
  decide

private lemma stepOrb11_sound (α : (ZMod 11)ˣ) (β : ZMod 11)
    (s : Bool × Bool × Bool × Bool)
    (hs : ∀ (i : Fin 4),
      (match i with | 0 => s.1 | 1 => s.2.1 | 2 => s.2.2.1 | 3 => s.2.2.2) = true →
      ∀ v : Fin 12, fOrb11 v = i →
        ∃ g : chenLuSubgroup α β, g • (∞ : OnePoint (ZMod 11)) = toVertex11 v) :
    ∀ (j : Fin 4),
      (match j with
        | 0 => (stepOrb11 α.val β s).1
        | 1 => (stepOrb11 α.val β s).2.1
        | 2 => (stepOrb11 α.val β s).2.2.1
        | 3 => (stepOrb11 α.val β s).2.2.2) = true →
      ∀ w : Fin 12, fOrb11 w = j →
        ∃ g : chenLuSubgroup α β, g • (∞ : OnePoint (ZMod 11)) = toVertex11 w := by
  intro j hj w hw
  have step_i (i : Fin 4)
      (hi : (match i with | 0 => s.1 | 1 => s.2.1 | 2 => s.2.2.1 | 3 => s.2.2.2) = true)
      (hany : (orbVerts11 i).any (fun v ↦ fOrb11 (m11 α.val β v) == j) = true) :
      ∃ g : chenLuSubgroup α β, g • (∞ : OnePoint (ZMod 11)) = toVertex11 w := by
    rw [List.any_eq_true] at hany
    obtain ⟨v, hv_mem, hv_eq⟩ := hany
    have hfv : fOrb11 v = i := orbVerts11_fOrb11 i v hv_mem
    obtain ⟨g, hg⟩ := hs i hi v hfv
    obtain ⟨k, hk⟩ := chenLuF_orbit_eq_of_fOrb11_eq ((beq_iff_eq.mp hv_eq).trans hw.symm)
    let mElt : chenLuSubgroup α β := ⟨chenLuM α β, chenLuM_mem_chenLuSubgroup α β⟩
    let fElt : chenLuSubgroup α β := ⟨chenLuF (ZMod 11), chenLuF_mem_chenLuSubgroup α β⟩
    have hf_pow : ((fElt ^ (k : ℕ) : chenLuSubgroup α β) : PSL(2, ZMod 11)) =
        (chenLuF (ZMod 11)) ^ (k : ℕ) := by simp [fElt]
    refine ⟨fElt ^ (k : ℕ) * mElt * g, ?_⟩
    rw [mul_smul, mul_smul, hg]
    change ((fElt ^ (k : ℕ) : chenLuSubgroup α β) : PSL(2, ZMod 11)) •
      (chenLuM α β • toVertex11 v) = toVertex11 w
    rw [hf_pow, ← toVertex11_m11 α β v, hk]
  dsimp only [stepOrb11] at hj
  fin_cases j
  all_goals
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hj
    rcases hj with (((hj_old | ⟨h0, ha0⟩) | ⟨h1, ha1⟩) | ⟨h2, ha2⟩) | ⟨h3, ha3⟩
    · first
      | exact hs 0 hj_old w hw
      | exact hs 1 hj_old w hw
      | exact hs 2 hj_old w hw
      | exact hs 3 hj_old w hw
    · exact step_i 0 h0 ha0
    · exact step_i 1 h1 ha1
    · exact step_i 2 h2 ha2
    · exact step_i 3 h3 ha3

/-- **Base case `q = 11`**: `ℱ_{11}` is a connected `1`-factorisation of `K_{12}^3`. -/
theorem isConnectedOneFactorization_of_card_eq_eleven {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : Fintype.card F % 3 = 2) (hcard : Fintype.card F = 11) :
    (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsConnectedOneFactorization
      (chenLuFactorization hq) := by
  have hq11 : Fintype.card (ZMod 11) % 3 = 2 := by rw [ZMod.card]
  let e : F ≃+* ZMod 11 := FiniteField.ringEquivOfCardEq (by rw [hcard, ZMod.card])
  let σ : OnePoint F ≃ OnePoint (ZMod 11) := onePointEquiv e.toEquiv
  rw [← isConnectedOneFactorization_mapEquiv_iff (σ := σ), mapEquiv_complete,
    image_onePointEquiv_chenLuFactorization e hq hq11,
    isConnectedOneFactorization_iff_forall_isPretransitive hq11]
  intro α β hne
  have hne_pair : ¬ ((α.val = 1 ∧ β = 0) ∨ (α.val = 10 ∧ β = 1)) := by
    rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact hne ((chenLuFactor_eq_one_zero_iff hq11 α β).mpr (Or.inl ⟨Units.ext ha, hb⟩))
    · exact hne ((chenLuFactor_eq_one_zero_iff hq11 α β).mpr
        (Or.inr ⟨Units.ext (ha.trans (show (10 : ZMod 11) = ((-1 : (ZMod 11)ˣ) : ZMod 11) by
          decide)), hb⟩))
  have hreach_all := reachAll11_all α.val β α.ne_zero hne_pair
  dsimp only [reachAll11] at hreach_all
  simp only [Bool.and_eq_true] at hreach_all
  rcases hreach_all with ⟨⟨⟨h3_0, h3_1⟩, h3_2⟩, h3_3⟩
  have hs0 : ∀ i : Fin 4,
      (match i with | 0 => true | 1 => false | 2 => false | 3 => false) = true →
      ∀ v : Fin 12, fOrb11 v = i →
        ∃ g : chenLuSubgroup α β, g • (∞ : OnePoint (ZMod 11)) = toVertex11 v := by
    intro i hi v hv
    fin_cases i
    · obtain ⟨k, hk⟩ :=
        chenLuF_orbit_eq_of_fOrb11_eq (v := 11) (w := v) (show fOrb11 11 = fOrb11 v from hv.symm)
      refine ⟨⟨(chenLuF (ZMod 11)) ^ (k : ℕ),
        Subgroup.pow_mem _ (chenLuF_mem_chenLuSubgroup α β) _⟩, ?_⟩
      change (chenLuF (ZMod 11)) ^ (k : ℕ) • toVertex11 11 = toVertex11 v
      exact hk
    · cases hi
    · cases hi
    · cases hi
  have hs1 := stepOrb11_sound α β (true, false, false, false) hs0
  have hs2 := stepOrb11_sound α β _ hs1
  have hs3 := stepOrb11_sound α β _ hs2
  have hfrom_inf : ∀ y : OnePoint (ZMod 11),
      ∃ g : chenLuSubgroup α β, g • (∞ : OnePoint (ZMod 11)) = y := by
    intro y
    obtain ⟨v, rfl⟩ := toVertex11_surjective y
    have h4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    rcases h4 (fOrb11 v) with hfv | hfv | hfv | hfv
    · exact hs3 0 h3_0 v hfv
    · exact hs3 1 h3_1 v hfv
    · exact hs3 2 h3_2 v hfv
    · exact hs3 3 h3_3 v hfv
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨g₁, hg₁⟩ := hfrom_inf x
  obtain ⟨g₂, hg₂⟩ := hfrom_inf y
  exact ⟨g₂ * g₁⁻¹, by rw [mul_smul, ← hg₁, inv_smul_smul, hg₂]⟩

end ZModElevenCheck

/-- **Theorem 1.1 (`firstmain`, C1F classification)**: For a finite field `F` of cardinality
`q = Fintype.card F` with `q % 3 = 2`, the Chen–Lu family `ℱ_q` is a connected `1`-factorisation
of `K_{q+1}^3` if and only if `q ∈ {2, 5, 11}` or `q = 2 ^ p` for some odd prime `p`. -/
theorem isConnectedOneFactorization_chenLuFactorization_iff {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : Fintype.card F % 3 = 2) :
    (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsConnectedOneFactorization
        (chenLuFactorization hq) ↔
      Fintype.card F = 2 ∨ Fintype.card F = 5 ∨ Fintype.card F = 11 ∨
        ∃ p : ℕ, p.Prime ∧ Odd p ∧ Fintype.card F = 2 ^ p := by
  refine ⟨fun hC ↦ ?_, fun hq' ↦ ?_⟩
  · obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' F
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
        · exact absurd hC
            (not_isConnectedOneFactorization_of_two_pow_odd_composite hodd (by omega) hℓ_prime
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
        · exact absurd hC
            (not_isConnectedOneFactorization_of_prime_pow_ge_five_ge_two hp hp5 hℓ2 hcard hq)
        · have hℓ1 : ℓ = 1 := by omega
          have hcard_p : Fintype.card F = p := by rw [hcard, hℓ1, pow_one]
          by_cases h11 : 11 < p
          · exact absurd hC
              (not_isConnectedOneFactorization_of_prime_gt_eleven (hcard_p ▸ hp) (hcard_p ▸ h11)
                hq)
          · have hple : p ≤ 11 := by omega
            have hq_mod : p % 3 = 2 := by rw [← hcard_p]; exact hq
            interval_cases p
            all_goals
              first
              | (right; left; exact hcard_p)
              | (right; right; left; exact hcard_p)
              | exact absurd hp (by decide)
              | omega
  · rcases hq' with h2 | h5 | h11 | ⟨p, hp, _, h2p⟩
    · exact isConnectedOneFactorization_of_card_eq_two hq h2
    · exact isConnectedOneFactorization_of_card_eq_five hq h5
    · exact isConnectedOneFactorization_of_card_eq_eleven hq h11
    · exact isConnectedOneFactorization_of_two_pow_prime hp h2p hq

/-- **Theorem 1.1 (`firstmain`)**: For a finite field `F` with `Fintype.card F % 3 = 2`, the
Chen–Lu `1`-factorisation `ℱ_q` of `K_{q+1}^3` is a connected `1`-factorisation if and only if
`Fintype.card F ∈ {2, 5, 11}` or `Fintype.card F = 2 ^ p` for some odd prime `p`. -/
theorem theorem_firstmain {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 3 = 2) :
    (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsConnectedOneFactorization
        (chenLuFactorization hq) ↔
      Fintype.card F = 2 ∨ Fintype.card F = 5 ∨ Fintype.card F = 11 ∨
        ∃ p : ℕ, p.Prime ∧ Odd p ∧ Fintype.card F = 2 ^ p :=
  isConnectedOneFactorization_chenLuFactorization_iff hq

end BaseCasesAndMainTheorem

end Papers.arxiv_2307_13196
