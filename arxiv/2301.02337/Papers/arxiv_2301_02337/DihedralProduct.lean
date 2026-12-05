module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhenya Liu and Wenbin Guo, "The permutability of $\sigma_i$-sylowizers of some
$\sigma_i$-subgroups in finite groups", arXiv:2301.02337 (v1), https://arxiv.org/abs/2301.02337v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.GroupTheory.Formation.Saturated
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
public import Papers.arxiv_2301_02337.SaturatedFormation
public import Papers.arxiv_2301_02337.Supersolubility

import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Intended-Domain Group Witnesses for Theorems 2.5 and 2.6

This module constructs concrete, non-degenerate finite group witnesses verifying joint
non-vacuity of all hypotheses and conclusions of **Theorem 2.5** and **Theorem 2.6** of Zhenya Liu
and Wenbin Guo, *"The permutability of $\sigma_i$-sylowizers of some $\sigma_i$-subgroups in finite
groups"*, `arXiv:2301.02337v1` (Section 2, lines 185–344), for the prime partition
`Group.evenOddPrimePartition` ($\sigma_0 = \{2\}$, $\sigma_1 = \mathbb{P} \setminus \{2\}$):

1. **Dihedral witness $D_6 \cong \mathrm{Sym}(3) \times C_2$ of order $12$ for Theorem 2.5**
   (`Papers.arxiv_2301_02337.isSupersolvable_sylowizer_perm_fin_three_prod_zmod_two`):
   verifies that $G_0 = \mathrm{Sym}(3) \times C_2$ is finite and non-abelian, is $\sigma$-full of
   Sylow type, admits the complete Hall $\sigma$-set $\mathcal{H}_0 = \{H_2, H_3\}$ of nilpotent
   subgroups where $H_2 \cong V_4$ (order $4$) is non-cyclic with maximal subgroups at the active
   index `false`, satisfies the $c$-permutable $\{2\}$-sylowizer condition on every maximal subgroup
   of $H_2$, and hence is supersolvable via
   `Papers.arxiv_2301_02337.isSupersolvable_of_isCoatom_exists_isPiSylowizer_areCPermutable`.
2. **Non-supersolvable product witness $G_1 = (\mathrm{Sym}(3) \times C_2) \times A_4$ of order
   $144$ for Theorem 2.6**
   (`Papers.arxiv_2301_02337.sylowizer_hypotheses_dihedral_prod_alternating_four`,
   `Papers.arxiv_2301_02337.mem_solvableSaturatedFormation_dihedral_prod_alternating_four`):
   with proper normal subgroup $E_1 = \top \times \bot \cong D_6$ (order $12$) and saturated
   formation $\mathfrak{F} = \mathrm{Group.solvableSaturatedFormation} \ge
   \mathrm{Group.supersolvableSaturatedFormation}$, verifies jointly that $G_1$ and $G_1 / E_1$ are
   not supersolvable (so Theorem 2.5 does not apply to $G_1$), $E_1$ is nontrivial and proper with
   $G_1 / E_1 \in \mathfrak{F}$, $\mathcal{H}_1 = \{H_{21}, H_{31}\}$ is a complete Hall
   $\sigma$-set of nilpotent subgroups of orders $16$ and $9$ with non-cyclic intersection
   $H_{21} \sqcap E_1 \cong V_4$, every maximal subgroup of every non-cyclic $H \sqcap E_1$
   ($H \in \mathcal{H}_1$) admits a $\sigma_i$-sylowizer $S$ of order $18$ and index $8$ in $G_1$
   that is $c$-permutable with every member of $\mathcal{H}_1$, and hence $G_1 \in \mathfrak{F}$
   via `mem_saturatedFormation_of_isCoatom_exists_isPiSylowizer_areCPermutable`.
3. **Axiom / pillar disclosure**: `sylowizer_hypotheses_dihedral_prod_alternating_four` is proved
   under standard Lean axioms; `isSupersolvable_sylowizer_perm_fin_three_prod_zmod_two` and
   `mem_solvableSaturatedFormation_dihedral_prod_alternating_four` invoke the main theorems of
   `Supersolubility` and `SaturatedFormation`, which transitively use the Feit–Thompson Odd Order
   theorem (`Group.isSolvable_of_odd_natCard`), and otherwise rely only on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_02337.isSupersolvable_sylowizer_perm_fin_three_prod_zmod_two`.
- `Papers.arxiv_2301_02337.sylowizer_hypotheses_dihedral_prod_alternating_four`.
- `Papers.arxiv_2301_02337.mem_solvableSaturatedFormation_dihedral_prod_alternating_four`.

## Source correspondence

- `main.tex` (`arXiv:2301.02337v1`, Section 2, lines 185–344):
  - **Theorem 2.5** intended-domain witness:
    `Papers.arxiv_2301_02337.isSupersolvable_sylowizer_perm_fin_three_prod_zmod_two`.
  - **Theorem 2.6** intended-domain witnesses:
    `Papers.arxiv_2301_02337.sylowizer_hypotheses_dihedral_prod_alternating_four` and
    `Papers.arxiv_2301_02337.mem_solvableSaturatedFormation_dihedral_prod_alternating_four`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise IsMulCommutative

namespace Papers.arxiv_2301_02337

open Group
open Nat (IsPiNumber)
open PaperLib (GroupClass solvableClass_apply)

/-! ### 1. Dihedral witness $D_6 \cong \mathrm{Sym}(3) \times C_2$ for Theorem 2.5 -/

section DihedralWitness

private lemma card_mul_relIndex_of_le {G : Type*} [Group G] {A B : Subgroup G} (h : A ≤ B) :
    Nat.card A * A.relIndex B = Nat.card B := by
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv]
  exact (A.subgroupOf B).card_mul_index

private lemma exists_isCoatom_of_card_ne_one {K : Type*} [Group K] [Finite K]
    (hne : Nat.card K ≠ 1) : ∃ M : Subgroup K, IsCoatom M := by
  have hbt : (⊥ : Subgroup K) ≠ ⊤ := fun h ↦ hne <| by
    rw [← Subgroup.card_top (G := K), ← h, Subgroup.card_bot]
  obtain ⟨M, hM, -⟩ := (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Subgroup K)).resolve_left hbt
  exact ⟨M, hM⟩

private lemma isHall_evenOdd_false_of_two_group {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} {n : ℕ} (hn : n ≠ 0) (hcard : Nat.card H = 2 ^ n) (hndvd : ¬ 2 ∣ H.index) :
    IsPGroup 2 H ∧ Group.IsNilpotent H ∧
      H.IsHallPiSubgroup (evenOddPrimePartition false) ∧
      ¬ H.IsHallPiSubgroup (evenOddPrimePartition true) := by
  have hP2 : IsPGroup 2 H := IsPGroup.of_card hcard
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hHall : H.IsHallPiSubgroup (evenOddPrimePartition false) := by
    rw [evenOddPrimePartition_false, Subgroup.isHallPiSubgroup_iff_of_finite]
    refine ⟨isPiGroup_singleton_iff_isPGroup.mpr hP2, fun p _ hp2 hdvd ↦ ?_⟩
    exact hndvd (Set.mem_singleton_iff.mp hp2 ▸ hdvd)
  have hNotTrue : ¬ H.IsHallPiSubgroup (evenOddPrimePartition true) := fun h ↦ by
    have hdvd2 : 2 ∣ Nat.card H := hcard ▸ dvd_pow_self 2 hn
    have hm := (isPiGroup_iff_prime_dvd_card.mp h.isPiGroup) 2 Nat.prime_two hdvd2
    rw [evenOddPrimePartition_true] at hm
    exact hm.2 rfl
  exact ⟨hP2, hP2.isNilpotent, hHall, hNotTrue⟩

private lemma isHall_evenOdd_true_of_three_group {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} {n m : ℕ} (hn : n ≠ 0) (hcard : Nat.card H = 3 ^ n)
    (hidx : H.index = 2 ^ m) :
    IsPGroup 3 H ∧ Group.IsNilpotent H ∧
      H.IsHallPiSubgroup (evenOddPrimePartition true) ∧
      ¬ H.IsHallPiSubgroup (evenOddPrimePartition false) := by
  have hP3 : IsPGroup 3 H := IsPGroup.of_card hcard
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hHall : H.IsHallPiSubgroup (evenOddPrimePartition true) := by
    rw [evenOddPrimePartition_true, Subgroup.isHallPiSubgroup_iff_of_finite]
    refine ⟨(isPiGroup_singleton_iff_isPGroup.mpr hP3).mono ?_, fun p hp ⟨_, hp2⟩ hdvd ↦ ?_⟩
    · rw [Set.singleton_subset_iff]; exact ⟨Nat.prime_three, by decide⟩
    · rw [hidx] at hdvd
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd))
  have hNotFalse : ¬ H.IsHallPiSubgroup (evenOddPrimePartition false) := fun h ↦ by
    have hdvd3 : 3 ∣ Nat.card H := hcard ▸ dvd_pow_self 3 hn
    have hm := (isPiGroup_iff_prime_dvd_card.mp h.isPiGroup) 3 Nat.prime_three hdvd3
    rw [evenOddPrimePartition_false, Set.mem_singleton_iff] at hm
    omega
  exact ⟨hP3, hP3.isNilpotent, hHall, hNotFalse⟩

private lemma isCompleteHallSigmaSet_evenOdd_pair {G : Type*} [Group G] {H₂ H₃ : Subgroup G}
    (hf : false ∈ sigmaIndices evenOddPrimePartition G)
    (ht : true ∈ sigmaIndices evenOddPrimePartition G)
    (hH₂ : H₂.IsHallPiSubgroup (evenOddPrimePartition false))
    (hnot₂ : ¬ H₂.IsHallPiSubgroup (evenOddPrimePartition true))
    (hH₃ : H₃.IsHallPiSubgroup (evenOddPrimePartition true))
    (hnot₃ : ¬ H₃.IsHallPiSubgroup (evenOddPrimePartition false)) :
    Subgroup.IsCompleteHallSigmaSet evenOddPrimePartition ({H₂, H₃} : Set (Subgroup G)) := by
  refine Subgroup.isCompleteHallSigmaSet_iff.mpr ⟨fun b _ ↦ ?_, ?_⟩
  · cases b with
    | false =>
      refine ⟨H₂, ⟨Or.inl rfl, hH₂⟩, ?_⟩
      rintro _ ⟨rfl | rfl, hK⟩
      · rfl
      · exact (hnot₃ hK).elim
    | true =>
      refine ⟨H₃, ⟨Or.inr rfl, hH₃⟩, ?_⟩
      rintro _ ⟨rfl | rfl, hK⟩
      · exact (hnot₂ hK).elim
      · rfl
  · rintro _ (rfl | rfl) _
    · exact ⟨false, hf, hH₂⟩
    · exact ⟨true, ht, hH₃⟩

private abbrev WitnessGroup : Type := Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)

private def witnessHallTwo : Subgroup WitnessGroup :=
  (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).prod ⊤

private def witnessHallOdd : Subgroup WitnessGroup :=
  (alternatingGroup (Fin 3)).prod ⊥

private def witnessHallSet : Set (Subgroup WitnessGroup) :=
  {witnessHallTwo, witnessHallOdd}

private lemma card_witnessGroup_and_halls :
    Nat.card WitnessGroup = 12 ∧
      Nat.card witnessHallTwo = 4 ∧
      Nat.card witnessHallOdd = 3 ∧
      witnessHallTwo.index = 3 ∧
      witnessHallOdd.index = 4 := by
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have hcardC2 : Nat.card (Multiplicative (ZMod 2)) = 2 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)
  have hcardG : Nat.card WitnessGroup = 12 := by rw [Nat.card_prod, hcardS3, hcardC2]
  have hcardK2 : Nat.card (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) = 2 := by
    rw [Nat.card_zpowers, Equiv.Perm.IsSwap.orderOf ⟨0, 1, by decide, rfl⟩]
  have hcardA3 : Nat.card (alternatingGroup (Fin 3)) = 3 := TauCeti.card_alternatingGroup_fin_three
  have hcardH2 : Nat.card witnessHallTwo = 4 := by
    rw [witnessHallTwo,
      Nat.card_congr (Subgroup.prodEquiv _ (⊤ : Subgroup (Multiplicative (ZMod 2)))).toEquiv,
      Nat.card_prod, hcardK2, Subgroup.card_top, hcardC2]
  have hcardH3 : Nat.card witnessHallOdd = 3 := by
    rw [witnessHallOdd,
      Nat.card_congr (Subgroup.prodEquiv _ (⊥ : Subgroup (Multiplicative (ZMod 2)))).toEquiv,
      Nat.card_prod, hcardA3, Subgroup.card_bot]
  have hidx2 : witnessHallTwo.index = 3 := by
    have hm := witnessHallTwo.card_mul_index; rw [hcardH2, hcardG] at hm; omega
  have hidx3 : witnessHallOdd.index = 4 := by
    have hm := witnessHallOdd.card_mul_index; rw [hcardH3, hcardG] at hm; omega
  exact ⟨hcardG, hcardH2, hcardH3, hidx2, hidx3⟩

private lemma witnessHallTwo_isHall_nilpotent_not_isCyclic :
    IsPGroup 2 witnessHallTwo ∧
      Group.IsNilpotent witnessHallTwo ∧
      witnessHallTwo.IsHallPiSubgroup (evenOddPrimePartition false) ∧
      ¬ witnessHallTwo.IsHallPiSubgroup (evenOddPrimePartition true) ∧
      ¬ IsCyclic witnessHallTwo ∧
      ∃ M : Subgroup witnessHallTwo, IsCoatom M := by
  obtain ⟨_, hcardH2, _, hidx2, _⟩ := card_witnessGroup_and_halls
  obtain ⟨hP2, hNil, hHall, hNotTrue⟩ :=
    isHall_evenOdd_false_of_two_group (n := 2) (by decide) hcardH2 (by rw [hidx2]; decide)
  have hNcyc : ¬ IsCyclic witnessHallTwo := fun hcyc ↦ by
    obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
    have hx_ord : orderOf x = 4 := by
      rw [← Nat.card_zpowers, hx, Subgroup.card_top, hcardH2]
    have hK2_sq : ∀ σ ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1), σ ^ 2 = 1 := fun σ hσ ↦ by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
      have h2 : (Equiv.swap (0 : Fin 3) 1) ^ (2 : ℕ) = 1 := by decide
      rw [← zpow_natCast, ← zpow_mul, mul_comm k ((2 : ℕ) : ℤ), zpow_mul, zpow_natCast, h2,
        one_zpow]
    have hC2_sq : ∀ z : Multiplicative (ZMod 2), z ^ 2 = 1 := by decide
    have hx_sq : x ^ 2 = 1 := Subtype.ext (Prod.ext (hK2_sq x.1.1 x.2.1) (hC2_sq x.1.2))
    have hdvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hx_sq
    rw [hx_ord] at hdvd
    exact absurd hdvd (by decide)
  exact ⟨hP2, hNil, hHall, hNotTrue, hNcyc,
    exists_isCoatom_of_card_ne_one (by rw [hcardH2]; decide)⟩

private lemma witnessHallOdd_properties :
    witnessHallOdd.Normal ∧
      Group.IsNilpotent witnessHallOdd ∧
      IsCyclic witnessHallOdd ∧
      witnessHallOdd.IsHallPiSubgroup (evenOddPrimePartition true) ∧
      ¬ witnessHallOdd.IsHallPiSubgroup (evenOddPrimePartition false) := by
  obtain ⟨_, _, hcardH3, _, hidx3⟩ := card_witnessGroup_and_halls
  have hA3_norm : (alternatingGroup (Fin 3)).Normal := inferInstance
  have hNorm : witnessHallOdd.Normal := ⟨fun x hx g ↦
    ⟨hA3_norm.conj_mem x.1 hx.1 g.1, Subgroup.mem_bot.mpr <| by
      have hx2 : x.2 = 1 := Subgroup.mem_bot.mp hx.2
      change g.2 * x.2 * g.2⁻¹ = 1
      rw [hx2, mul_one, mul_inv_cancel]⟩⟩
  obtain ⟨_, hNil, hHall, hNotFalse⟩ :=
    isHall_evenOdd_true_of_three_group (n := 1) (m := 2) (by decide) (by rw [pow_one, hcardH3])
      hidx3
  have hCyc : IsCyclic witnessHallOdd := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact isCyclic_of_prime_card hcardH3
  exact ⟨hNorm, hNil, hCyc, hHall, hNotFalse⟩

private lemma card_sup_eq_six_of_card_two_of_card_three {G : Type*} [Group G]
    {R H₃ : Subgroup G} [H₃.Normal] (hcardR : Nat.card R = 2) (hcardH₃ : Nat.card H₃ = 3) :
    Nat.card ↥(R ⊔ H₃) = 6 := by
  have hdvd2 : Nat.card ↥(R ⊓ H₃) ∣ 2 :=
    ⟨(R ⊓ H₃).relIndex R, (hcardR ▸ card_mul_relIndex_of_le (inf_le_left : R ⊓ H₃ ≤ R)).symm⟩
  have hdvd3 : Nat.card ↥(R ⊓ H₃) ∣ 3 :=
    ⟨(R ⊓ H₃).relIndex H₃, (hcardH₃ ▸ card_mul_relIndex_of_le (inf_le_right : R ⊓ H₃ ≤ H₃)).symm⟩
  have hcard_inf : Nat.card ↥(R ⊓ H₃) = 1 :=
    Nat.dvd_one.mp (by simpa using Nat.dvd_gcd hdvd2 hdvd3)
  have hm := (Subgroup.ArePermutable.of_normal_right R (K := H₃)).sup_card_mul_inf_card
  rw [hcard_inf, mul_one, hcardR, hcardH₃] at hm
  exact hm

private lemma exists_normal_sylowizer_of_card_two {G : Type*} [Group G] [Finite G]
    {R H₃ : Subgroup G} [H₃.Normal] (hcardG : Nat.card G = 12) (hcardR : Nat.card R = 2)
    (hcardH₃ : Nat.card H₃ = 3) :
    ∃ S : Subgroup G, R.IsPiSylowizer (evenOddPrimePartition false) S ∧
      ∀ K : Subgroup G, S.AreCPermutable K := by
  let S : Subgroup G := R ⊔ H₃
  have hcardS : Nat.card S = 6 := card_sup_eq_six_of_card_two_of_card_three hcardR hcardH₃
  have hS_idx : S.index = 2 := by
    have hm := S.card_mul_index; rw [hcardS, hcardG] at hm; omega
  have hRS_rel : R.relIndex S = 3 := by
    have hm : Nat.card R * R.relIndex S = Nat.card S := card_mul_relIndex_of_le le_sup_left
    rw [hcardR, hcardS] at hm; omega
  have hR_pi : IsPiGroup (evenOddPrimePartition false) R := by
    rw [evenOddPrimePartition_false]
    exact isPiGroup_singleton_iff_isPGroup.mpr
      (IsPGroup.of_card (n := 1) (by rw [pow_one, hcardR]))
  have hRS_hall : (R.subgroupOf S).IsHallPiSubgroup (evenOddPrimePartition false) := by
    refine (Subgroup.isHallPiSubgroup_subgroupOf_iff_finite le_sup_left hR_pi).mpr
      (Nat.isPiNumber_iff.mpr ⟨by rw [hRS_rel]; decide, fun p _ hdvd hp2 ↦ ?_⟩)
    rw [hRS_rel] at hdvd
    rw [evenOddPrimePartition_false, Set.mem_singleton_iff] at hp2
    rw [hp2] at hdvd
    exact absurd hdvd (by decide)
  have hS_pi_idx : IsPiNumber (evenOddPrimePartition false) S.index := by
    rw [evenOddPrimePartition_false, hS_idx]
    exact Nat.isPiNumber_iff.mpr ⟨by decide, fun p hp hdvd ↦
      Set.mem_singleton_iff.mpr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)⟩
  have : S.Normal := Subgroup.normal_of_index_eq_two hS_idx
  exact ⟨S, isPiSylowizer_of_isHallPiSubgroup_of_isPiNumber_index
    le_sup_left hRS_hall hS_pi_idx, fun K ↦ Subgroup.AreCPermutable.of_normal_left K⟩

private lemma isSolvable_witnessGroup : Group.IsSolvable WitnessGroup := by
  have : Group.IsSolvable (Equiv.Perm (Fin 3)) :=
    (solvableClass_apply _).mp
      (GroupClass.apply_le Group.supersolvableClass_le_solvableClass (Equiv.Perm (Fin 3))
        ((Group.supersolvableClass_apply _).mpr inferInstance))
  exact Group.isSolvable_of_ker_le_range
    (MonoidHom.inr (Equiv.Perm (Fin 3)) (Multiplicative (ZMod 2)))
    (MonoidHom.fst (Equiv.Perm (Fin 3)) (Multiplicative (ZMod 2)))
    fun x hx ↦ ⟨x.2, Prod.ext hx.symm rfl⟩

private lemma witness_hSyl :
    ∀ i ∈ sigmaIndices evenOddPrimePartition WitnessGroup, ∀ H ∈ witnessHallSet,
      H.IsHallPiSubgroup (evenOddPrimePartition i) → ¬ IsCyclic H →
      ∀ M : Subgroup H, IsCoatom M →
        ∃ S : Subgroup WitnessGroup, (M.map H.subtype).IsPiSylowizer (evenOddPrimePartition i) S ∧
          ∀ K ∈ witnessHallSet, S.AreCPermutable K := by
  obtain ⟨hcardG, hcardH2, hcardH3, _, _⟩ := card_witnessGroup_and_halls
  obtain ⟨hP2, hH2_nil, _, hNotTrue, _, _⟩ := witnessHallTwo_isHall_nilpotent_not_isCyclic
  obtain ⟨hH3_norm, _, hH3_cyc, _, _⟩ := witnessHallOdd_properties
  rintro i _ _ (rfl | rfl) hH_hall hH_ncyc M hM
  · cases i with
    | true => exact (hNotTrue hH_hall).elim
    | false =>
      have hM_idx : M.index = 2 := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact hP2.isCoatom_iff_index_eq_prime.mp hM
      have hcardM : Nat.card M = 2 := by
        have hm := M.card_mul_index; rw [hM_idx, hcardH2] at hm; omega
      let eR := M.equivMapOfInjective witnessHallTwo.subtype witnessHallTwo.subtype_injective
      have hcardR : Nat.card ↥(M.map witnessHallTwo.subtype) = 2 :=
        (Nat.card_congr eR.symm.toEquiv).trans hcardM
      obtain ⟨S, hS, hScp⟩ := exists_normal_sylowizer_of_card_two hcardG hcardR hcardH3
      exact ⟨S, hS, fun K _ ↦ hScp K⟩
  · exact (hH_ncyc hH3_cyc).elim

/-- Non-vacuous intended-domain witness on $G_0 = \mathrm{Sym}(3) \times C_2$
(`Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)`, dihedral order $12$) with
`Group.evenOddPrimePartition`:
1. $G_0$ is finite and genuinely non-abelian;
2. $\mathcal{H}_0 = \{\langle (0\ 1) \rangle \times \top,\; A_3 \times \bot\}$ is a complete Hall
   `evenOddPrimePartition`-set of $G_0$ consisting of nilpotent subgroups;
3. the Hall $\{2\}$-subgroup $H_2 = \langle (0\ 1) \rangle \times \top$ (order $4$, Klein
   four-group) is non-cyclic at the active index `false ∈ sigmaIndices evenOddPrimePartition G₀`
   and possesses maximal subgroups, so the sylowizer hypothesis `hSyl` is actively exercised;
4. every maximal subgroup of $H_2$ admits a $\{2\}$-sylowizer in $G_0$ that is $c$-permutable with
   every member of $\mathcal{H}_0$, and applying
   `isSupersolvable_of_isCoatom_exists_isPiSylowizer_areCPermutable` yields
   `Group.IsSupersolvable G₀`. -/
theorem isSupersolvable_sylowizer_perm_fin_three_prod_zmod_two :
    ¬ IsMulCommutative (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) ∧
      Group.IsSigmaFullOfSylowType evenOddPrimePartition
        (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) ∧
      ∃ (H₂ : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)))
        (ℋ₀ : Set (Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)))),
        H₂ = (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).prod ⊤ ∧
        ℋ₀ = {H₂, (alternatingGroup (Fin 3)).prod ⊥} ∧
        Subgroup.IsCompleteHallSigmaSet evenOddPrimePartition ℋ₀ ∧
        (∀ H ∈ ℋ₀, Group.IsNilpotent H) ∧
        false ∈ sigmaIndices evenOddPrimePartition
          (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) ∧
        H₂ ∈ ℋ₀ ∧
        H₂.IsHallPiSubgroup (evenOddPrimePartition false) ∧
        ¬ IsCyclic H₂ ∧
        (∃ M : Subgroup H₂, IsCoatom M) ∧
        (∀ i ∈ sigmaIndices evenOddPrimePartition
            (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)),
          ∀ H ∈ ℋ₀, H.IsHallPiSubgroup (evenOddPrimePartition i) → ¬ IsCyclic H →
            ∀ M : Subgroup H, IsCoatom M →
              ∃ S : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)),
                (M.map H.subtype).IsPiSylowizer (evenOddPrimePartition i) S ∧
                  ∀ K ∈ ℋ₀, S.AreCPermutable K) ∧
        Group.IsSupersolvable (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) := by
  obtain ⟨hcardG, _, _, _, _⟩ := card_witnessGroup_and_halls
  obtain ⟨_, hH2_nil, hH2_hall, hH2_not_true, hH2_ncyc, hex_coat⟩ :=
    witnessHallTwo_isHall_nilpotent_not_isCyclic
  obtain ⟨_, hH3_nil, _, hH3_hall, hH3_not_false⟩ := witnessHallOdd_properties
  have hnot_comm : ¬ IsMulCommutative WitnessGroup := fun _ ↦ by
    have heq := congrArg Prod.fst
      (mul_comm' ((Equiv.swap (0 : Fin 3) 1, (1 : Multiplicative (ZMod 2))) : WitnessGroup)
        (Equiv.swap (1 : Fin 3) 2, 1))
    exact absurd heq (by decide)
  have : Group.IsSolvable WitnessGroup := isSolvable_witnessGroup
  have hG₀ : Group.IsSigmaFullOfSylowType evenOddPrimePartition WitnessGroup :=
    Group.IsSolvable.isSigmaFullOfSylowType evenOddPrimePartition
  have hfalse_mem : false ∈ sigmaIndices evenOddPrimePartition WitnessGroup :=
    mem_sigmaIndices_iff.mpr ⟨2, Nat.prime_two, by rw [hcardG]; decide, by simp⟩
  have htrue_mem : true ∈ sigmaIndices evenOddPrimePartition WitnessGroup :=
    mem_sigmaIndices_iff.mpr ⟨3, Nat.prime_three, by rw [hcardG]; decide,
      by rw [evenOddPrimePartition_true]; exact ⟨Nat.prime_three, by decide⟩⟩
  have hℋ₀ : Subgroup.IsCompleteHallSigmaSet evenOddPrimePartition witnessHallSet :=
    isCompleteHallSigmaSet_evenOdd_pair hfalse_mem htrue_mem hH2_hall hH2_not_true hH3_hall
      hH3_not_false
  have hNil₀ : ∀ H ∈ witnessHallSet, Group.IsNilpotent H := by
    rintro _ (rfl | rfl)
    · exact hH2_nil
    · exact hH3_nil
  have hSup : Group.IsSupersolvable WitnessGroup :=
    isSupersolvable_of_isCoatom_exists_isPiSylowizer_areCPermutable
      isPrimePartition_evenOddPrimePartition hG₀ hℋ₀ hNil₀ witness_hSyl
  exact ⟨hnot_comm, hG₀, witnessHallTwo, witnessHallSet, rfl, rfl, hℋ₀, hNil₀, hfalse_mem,
    Or.inl rfl, hH2_hall, hH2_ncyc, hex_coat, witness_hSyl, hSup⟩

end DihedralWitness

/-! ### 2. Non-supersolvable product witness $D_6 \times A_4$ for Theorem 2.6 -/

section DihedralAlternatingProduct

private abbrev DihedralAltGroup : Type := WitnessGroup × alternatingGroup (Fin 4)

private def normalDihedralSubgroup : Subgroup DihedralAltGroup :=
  (⊤ : Subgroup WitnessGroup).prod ⊥

private def altThreeCycle : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private def prodHallTwo : Subgroup DihedralAltGroup :=
  witnessHallTwo.prod (alternatingGroup.kleinFour (Fin 4))

private def prodHallOdd : Subgroup DihedralAltGroup :=
  witnessHallOdd.prod (Subgroup.zpowers altThreeCycle)

private def prodHallSet : Set (Subgroup DihedralAltGroup) :=
  {prodHallTwo, prodHallOdd}

private lemma card_dihedralAltGroup_and_subgroups :
    Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      Nat.card DihedralAltGroup = 144 ∧
      Nat.card normalDihedralSubgroup = 12 ∧
      orderOf altThreeCycle = 3 ∧
      Nat.card ↥(Subgroup.zpowers altThreeCycle) = 3 ∧
      Nat.card prodHallTwo = 16 ∧
      Nat.card prodHallOdd = 9 ∧
      prodHallTwo.index = 9 ∧
      prodHallOdd.index = 16 := by
  obtain ⟨hcardD6, hcardH2, hcardH3, _, _⟩ := card_witnessGroup_and_halls
  have hcardA4 : Nat.card (alternatingGroup (Fin 4)) = 12 :=
    alternatingGroup.card_of_card_eq_four (by simp)
  have hcardG1 : Nat.card DihedralAltGroup = 144 := by rw [Nat.card_prod, hcardD6, hcardA4]
  have hcardE1 : Nat.card normalDihedralSubgroup = 12 := by
    rw [normalDihedralSubgroup,
      Nat.card_congr (Subgroup.prodEquiv (⊤ : Subgroup WitnessGroup)
        (⊥ : Subgroup (alternatingGroup (Fin 4)))).toEquiv,
      Nat.card_prod, Subgroup.card_top, hcardD6, Subgroup.card_bot, mul_one]
  have hord_c3 : orderOf altThreeCycle = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by decide : altThreeCycle ^ 3 = 1) (by decide : altThreeCycle ≠ 1)
  have hcardK3 : Nat.card ↥(Subgroup.zpowers altThreeCycle) = 3 :=
    (Nat.card_zpowers altThreeCycle).trans hord_c3
  have hcardV4 : Nat.card ↥(alternatingGroup.kleinFour (Fin 4)) = 4 :=
    alternatingGroup.kleinFour_card_of_card_eq_four (by simp)
  have hcardH21 : Nat.card prodHallTwo = 16 := by
    rw [prodHallTwo, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv,
      Nat.card_prod, hcardH2, hcardV4]
  have hcardH31 : Nat.card prodHallOdd = 9 := by
    rw [prodHallOdd, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv,
      Nat.card_prod, hcardH3, hcardK3]
  have hidx21 : prodHallTwo.index = 9 := by
    have hm := prodHallTwo.card_mul_index; rw [hcardH21, hcardG1] at hm; omega
  have hidx31 : prodHallOdd.index = 16 := by
    have hm := prodHallOdd.card_mul_index; rw [hcardH31, hcardG1] at hm; omega
  exact ⟨hcardA4, hcardG1, hcardE1, hord_c3, hcardK3, hcardH21, hcardH31, hidx21, hidx31⟩

private instance instNormalDihedralSubgroup : normalDihedralSubgroup.Normal :=
  ⟨fun x hx g ↦ ⟨Subgroup.mem_top _, Subgroup.mem_bot.mpr <| by
    have hx2 : x.2 = 1 := Subgroup.mem_bot.mp hx.2
    change g.2 * x.2 * g.2⁻¹ = 1
    rw [hx2, mul_one, mul_inv_cancel]⟩⟩

private lemma isSolvable_dihedralAltGroup : Group.IsSolvable DihedralAltGroup := by
  have : Group.IsSolvable WitnessGroup := isSolvable_witnessGroup
  exact Group.isSolvable_of_ker_le_range
    (MonoidHom.inr WitnessGroup (alternatingGroup (Fin 4)))
    (MonoidHom.fst WitnessGroup (alternatingGroup (Fin 4)))
    fun x hx ↦ ⟨x.2, Prod.ext hx.symm rfl⟩

private lemma normalDihedralSubgroup_properties :
    ¬ Group.IsSupersolvable DihedralAltGroup ∧
      normalDihedralSubgroup ≠ ⊥ ∧
      normalDihedralSubgroup ≠ ⊤ ∧
      (Group.solvableSaturatedFormation : GroupClass)
        (DihedralAltGroup ⧸ normalDihedralSubgroup) ∧
      ¬ Group.IsSupersolvable (DihedralAltGroup ⧸ normalDihedralSubgroup) := by
  obtain ⟨_, hcardG1, hcardE1, _, _, _, _, _, _⟩ := card_dihedralAltGroup_and_subgroups
  have hnot_sup : ¬ Group.IsSupersolvable DihedralAltGroup := fun h ↦
    alternatingGroup.not_isSupersolvable_fin_four (Group.isSupersolvable_prod_iff.mp h).2
  have hE1_ne_bot : normalDihedralSubgroup ≠ ⊥ := fun h ↦ by
    rw [h, Subgroup.card_bot] at hcardE1; omega
  have hE1_ne_top : normalDihedralSubgroup ≠ ⊤ := fun h ↦ by
    rw [h, Subgroup.card_top, hcardG1] at hcardE1; omega
  have : Group.IsSolvable DihedralAltGroup := isSolvable_dihedralAltGroup
  have hQ_solv : (Group.solvableSaturatedFormation : GroupClass)
      (DihedralAltGroup ⧸ normalDihedralSubgroup) := by
    rw [Group.coe_solvableSaturatedFormation, solvableClass_apply]
    infer_instance
  let φ : DihedralAltGroup ⧸ normalDihedralSubgroup →* alternatingGroup (Fin 4) :=
    QuotientGroup.lift normalDihedralSubgroup
      (MonoidHom.snd WitnessGroup (alternatingGroup (Fin 4)))
      (fun x hx ↦ Subgroup.mem_bot.mp hx.2)
  have hφ_surj : Function.Surjective φ := fun y ↦ ⟨QuotientGroup.mk (1, y), rfl⟩
  have hQ_not_sup : ¬ Group.IsSupersolvable (DihedralAltGroup ⧸ normalDihedralSubgroup) :=
    fun hQ ↦ alternatingGroup.not_isSupersolvable_fin_four
      (Group.IsSupersolvable.of_surjective hφ_surj)
  exact ⟨hnot_sup, hE1_ne_bot, hE1_ne_top, hQ_solv, hQ_not_sup⟩

private lemma prodHallTwo_and_prodHallOdd_properties :
    Group.IsNilpotent prodHallTwo ∧
      prodHallTwo.IsHallPiSubgroup (evenOddPrimePartition false) ∧
      ¬ prodHallTwo.IsHallPiSubgroup (evenOddPrimePartition true) ∧
      Group.IsNilpotent prodHallOdd ∧
      prodHallOdd.IsHallPiSubgroup (evenOddPrimePartition true) ∧
      ¬ prodHallOdd.IsHallPiSubgroup (evenOddPrimePartition false) := by
  obtain ⟨_, _, _, _, _, hcardH21, hcardH31, hidx21, hidx31⟩ :=
    card_dihedralAltGroup_and_subgroups
  obtain ⟨_, hNil2, hHall2, hNotTrue2⟩ :=
    isHall_evenOdd_false_of_two_group (n := 4) (by decide) hcardH21 (by rw [hidx21]; decide)
  obtain ⟨_, hNil3, hHall3, hNotFalse3⟩ :=
    isHall_evenOdd_true_of_three_group (n := 2) (m := 4) (by decide) hcardH31 hidx31
  exact ⟨hNil2, hHall2, hNotTrue2, hNil3, hHall3, hNotFalse3⟩

private lemma prod_inf_normalDihedralSubgroup (A : Subgroup WitnessGroup)
    (B : Subgroup (alternatingGroup (Fin 4))) :
    A.prod B ⊓ normalDihedralSubgroup = A.prod ⊥ := by
  ext x
  simp only [normalDihedralSubgroup, Subgroup.mem_inf, Subgroup.mem_prod, Subgroup.mem_top,
    Subgroup.mem_bot, true_and]
  exact ⟨fun ⟨⟨hx1, _⟩, hx2⟩ ↦ ⟨hx1, hx2⟩, fun ⟨hx1, hx2⟩ ↦ ⟨⟨hx1, hx2 ▸ one_mem B⟩, hx2⟩⟩

private def prodBotEquiv (A : Subgroup WitnessGroup) :
    ↥(A.prod (⊥ : Subgroup (alternatingGroup (Fin 4)))) ≃* A where
  toFun x := ⟨x.1.1, x.2.1⟩
  invFun a := ⟨(a.1, 1), a.2, Subgroup.mem_bot.mpr rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl (Subgroup.mem_bot.mp x.2.2).symm)
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma prodHall_intersections :
    false ∈ sigmaIndices evenOddPrimePartition normalDihedralSubgroup ∧
      Nat.card ↥(prodHallTwo ⊓ normalDihedralSubgroup) = 4 ∧
      IsPGroup 2 ↥(prodHallTwo ⊓ normalDihedralSubgroup) ∧
      ¬ IsCyclic ↥(prodHallTwo ⊓ normalDihedralSubgroup) ∧
      (∃ M : Subgroup ↥(prodHallTwo ⊓ normalDihedralSubgroup), IsCoatom M) ∧
      IsCyclic ↥(prodHallOdd ⊓ normalDihedralSubgroup) := by
  obtain ⟨_, hcardH2, hcardH3, _, _⟩ := card_witnessGroup_and_halls
  obtain ⟨_, _, _, _, hH2_ncyc, _⟩ := witnessHallTwo_isHall_nilpotent_not_isCyclic
  obtain ⟨_, _, hcardE1, _, _, _, _, _, _⟩ := card_dihedralAltGroup_and_subgroups
  have hfalse_E1 : false ∈ sigmaIndices evenOddPrimePartition normalDihedralSubgroup :=
    mem_sigmaIndices_iff.mpr ⟨2, Nat.prime_two, by rw [hcardE1]; decide, by simp⟩
  let e2 : ↥(prodHallTwo ⊓ normalDihedralSubgroup) ≃* witnessHallTwo :=
    (MulEquiv.subgroupCongr (prod_inf_normalDihedralSubgroup _ _)).trans
      (prodBotEquiv witnessHallTwo)
  have hcard_inf2 : Nat.card ↥(prodHallTwo ⊓ normalDihedralSubgroup) = 4 :=
    (Nat.card_congr e2.toEquiv).trans hcardH2
  have hncyc_inf2 : ¬ IsCyclic ↥(prodHallTwo ⊓ normalDihedralSubgroup) := fun hcyc ↦
    hH2_ncyc (isCyclic_of_surjective e2 e2.surjective)
  let e3 : ↥(prodHallOdd ⊓ normalDihedralSubgroup) ≃* witnessHallOdd :=
    (MulEquiv.subgroupCongr (prod_inf_normalDihedralSubgroup _ _)).trans
      (prodBotEquiv witnessHallOdd)
  have hcard_inf3 : Nat.card ↥(prodHallOdd ⊓ normalDihedralSubgroup) = 3 :=
    (Nat.card_congr e3.toEquiv).trans hcardH3
  have hcyc_inf3 : IsCyclic ↥(prodHallOdd ⊓ normalDihedralSubgroup) := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact isCyclic_of_prime_card hcard_inf3
  exact ⟨hfalse_E1, hcard_inf2, IsPGroup.of_card (n := 2) hcard_inf2, hncyc_inf2,
    exists_isCoatom_of_card_ne_one (by rw [hcard_inf2]; decide), hcyc_inf3⟩

private lemma exists_cPermutable_sylowizer_of_card_two_prod_bot
    (hG₁ : Group.IsSigmaFullOfSylowType evenOddPrimePartition DihedralAltGroup)
    (hℋ₁ : Subgroup.IsCompleteHallSigmaSet evenOddPrimePartition prodHallSet)
    {R₀ : Subgroup WitnessGroup} (hcardR₀ : Nat.card R₀ = 2) :
    ∃ S : Subgroup DihedralAltGroup,
      (R₀.prod (⊥ : Subgroup (alternatingGroup (Fin 4)))).IsPiSylowizer
        (evenOddPrimePartition false) S ∧
        ∀ K ∈ prodHallSet, S.AreCPermutable K := by
  obtain ⟨_, _, hcardH3, _, _⟩ := card_witnessGroup_and_halls
  obtain ⟨hH3_norm, _, _, _, _⟩ := witnessHallOdd_properties
  obtain ⟨_, hcardG1, _, _, hcardK3, _, _, _, _⟩ := card_dihedralAltGroup_and_subgroups
  let R : Subgroup DihedralAltGroup := R₀.prod ⊥
  let S₀ : Subgroup WitnessGroup := R₀ ⊔ witnessHallOdd
  let K₃ : Subgroup (alternatingGroup (Fin 4)) := Subgroup.zpowers altThreeCycle
  let S : Subgroup DihedralAltGroup := S₀.prod K₃
  have hRS : R ≤ S := Subgroup.prod_mono le_sup_left bot_le
  have hcardR : Nat.card R = 2 :=
    (Nat.card_congr (prodBotEquiv R₀).toEquiv).trans hcardR₀
  have hcardS₀ : Nat.card S₀ = 6 := card_sup_eq_six_of_card_two_of_card_three hcardR₀ hcardH3
  have hcardS : Nat.card S = 18 := by
    rw [Nat.card_congr (Subgroup.prodEquiv S₀ K₃).toEquiv, Nat.card_prod, hcardS₀, hcardK3]
  have hS_idx : S.index = 8 := by
    have hm := S.card_mul_index; rw [hcardS, hcardG1] at hm; omega
  have hRS_rel : R.relIndex S = 9 := by
    have hm := card_mul_relIndex_of_le hRS; rw [hcardR, hcardS] at hm; omega
  have hR_pi : IsPiGroup (evenOddPrimePartition false) R := by
    rw [evenOddPrimePartition_false]
    exact isPiGroup_singleton_iff_isPGroup.mpr
      (IsPGroup.of_card (n := 1) (by rw [pow_one, hcardR]))
  have hRS_hall : (R.subgroupOf S).IsHallPiSubgroup (evenOddPrimePartition false) := by
    refine (Subgroup.isHallPiSubgroup_subgroupOf_iff_finite hRS hR_pi).mpr
      (Nat.isPiNumber_iff.mpr ⟨by rw [hRS_rel]; decide, fun p _ hdvd hp2 ↦ ?_⟩)
    rw [hRS_rel] at hdvd
    rw [evenOddPrimePartition_false, Set.mem_singleton_iff] at hp2
    rw [hp2] at hdvd
    exact absurd hdvd (by decide)
  have hS_pi_idx : IsPiNumber (evenOddPrimePartition false) S.index := by
    rw [evenOddPrimePartition_false, hS_idx]
    exact Nat.isPiNumber_iff.mpr ⟨by decide, fun p hp hdvd ↦ Set.mem_singleton_iff.mpr
      ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (n := 3) hdvd))⟩
  have hS_syl : R.IsPiSylowizer (evenOddPrimePartition false) S :=
    isPiSylowizer_of_isHallPiSubgroup_of_isPiNumber_index hRS hRS_hall hS_pi_idx
  have hS_cperm : ∀ K ∈ prodHallSet, S.AreCPermutable K :=
    (forall_mem_areCPermutable_iff_isPiNumber_index isPrimePartition_evenOddPrimePartition hG₁
      hℋ₁ hS_syl).mpr hS_pi_idx
  exact ⟨S, hS_syl, hS_cperm⟩

private lemma prod_witness_hSyl
    (hG₁ : Group.IsSigmaFullOfSylowType evenOddPrimePartition DihedralAltGroup)
    (hℋ₁ : Subgroup.IsCompleteHallSigmaSet evenOddPrimePartition prodHallSet) :
    ∀ i ∈ sigmaIndices evenOddPrimePartition normalDihedralSubgroup,
      ∀ H ∈ prodHallSet, H.IsHallPiSubgroup (evenOddPrimePartition i) →
        ¬ IsCyclic ↥(H ⊓ normalDihedralSubgroup) →
          ∀ M : Subgroup ↥(H ⊓ normalDihedralSubgroup), IsCoatom M →
            ∃ S : Subgroup DihedralAltGroup,
              (M.map (H ⊓ normalDihedralSubgroup).subtype).IsPiSylowizer
                (evenOddPrimePartition i) S ∧
                ∀ K ∈ prodHallSet, S.AreCPermutable K := by
  obtain ⟨_, _, hNotTrue2, _, _, _⟩ := prodHallTwo_and_prodHallOdd_properties
  obtain ⟨_, hcard_inf2, hP2_inf2, _, _, hcyc_inf3⟩ := prodHall_intersections
  rintro i _ _ (rfl | rfl) hH_hall hH_ncyc M hM
  · cases i with
    | true => exact (hNotTrue2 hH_hall).elim
    | false =>
      have hM_idx : M.index = 2 := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have : Group.IsNilpotent ↥(prodHallTwo ⊓ normalDihedralSubgroup) := hP2_inf2.isNilpotent
        exact hP2_inf2.isCoatom_iff_index_eq_prime.mp hM
      have hcardM : Nat.card M = 2 := by
        have hm := M.card_mul_index; rw [hM_idx, hcard_inf2] at hm; omega
      let R : Subgroup DihedralAltGroup :=
        M.map (prodHallTwo ⊓ normalDihedralSubgroup).subtype
      let eR := M.equivMapOfInjective (prodHallTwo ⊓ normalDihedralSubgroup).subtype
        (prodHallTwo ⊓ normalDihedralSubgroup).subtype_injective
      have hcardR : Nat.card R = 2 := (Nat.card_congr eR.symm.toEquiv).trans hcardM
      have hR_le : R ≤ normalDihedralSubgroup :=
        (Subgroup.map_subtype_le M).trans inf_le_right
      let R₀ : Subgroup WitnessGroup :=
        R.map (MonoidHom.fst WitnessGroup (alternatingGroup (Fin 4)))
      have hR_eq : R = R₀.prod ⊥ := by
        ext x
        simp only [Subgroup.mem_prod, Subgroup.mem_bot]
        refine ⟨fun hx ↦ ⟨⟨x, hx, rfl⟩, Subgroup.mem_bot.mp (hR_le hx).2⟩, ?_⟩
        rintro ⟨⟨y, hy, hyx⟩, hx2⟩
        have hy2 : y.2 = 1 := Subgroup.mem_bot.mp (hR_le hy).2
        have hy_eq : y = x := Prod.ext hyx (hy2.trans hx2.symm)
        exact hy_eq ▸ hy
      have hcardR₀ : Nat.card R₀ = 2 := by
        rw [← Nat.card_congr (prodBotEquiv R₀).toEquiv, ← hR_eq]
        exact hcardR
      obtain ⟨S, hS_syl, hS_cperm⟩ :=
        exists_cPermutable_sylowizer_of_card_two_prod_bot hG₁ hℋ₁ hcardR₀
      rw [← hR_eq] at hS_syl
      exact ⟨S, hS_syl, hS_cperm⟩
  · exact (hH_ncyc hcyc_inf3).elim

/-- Joint non-vacuity witness for the saturated-formation normal-extension sylowizer criterion on
the non-supersolvable finite group $G_1 = (\mathrm{Sym}(3) \times C_2) \times A_4$
(order $144 = 2^4 \cdot 3^2$) with proper normal subgroup $E_1 = \top \times \bot \cong D_6$
(order $12$), prime partition `Group.evenOddPrimePartition`, and saturated formation
$\mathfrak{F} = \mathrm{Group.solvableSaturatedFormation}$:
1. $G_1$ is not supersolvable, while
   $\mathrm{Group.supersolvableSaturatedFormation} \le \mathrm{Group.solvableSaturatedFormation}$;
2. $E_1 \trianglelefteq G_1$ satisfies $E_1 \ne \bot$, $E_1 \ne \top$, and $G_1 / E_1 \in
   \mathfrak{F}$ (with $G_1 / E_1 \cong A_4$ also non-supersolvable);
3. $G_1$ is $\sigma$-full of Sylow type and admits the complete Hall $\sigma$-set
   $\mathcal{H}_1 = \{H_{21}, H_{31}\}$ of nilpotent subgroups of orders $16$ and $9$;
4. `false ∈ sigmaIndices evenOddPrimePartition E₁` and $H_{21} \sqcap E_1$ (order $4$, Klein
   four-group) is non-cyclic and possesses maximal subgroups;
5. for every $i \in \mathrm{sigmaIndices}\;\sigma\;E_1$, every $H \in \mathcal{H}_1$ that is a Hall
   $\sigma(i)$-subgroup with $H \sqcap E_1$ non-cyclic, and every maximal subgroup $M$ of
   $H \sqcap E_1$, `M.map (H ⊓ E₁).subtype` admits a $\sigma(i)$-sylowizer $S$ in $G_1$ that is
   $c$-permutable with every member of $\mathcal{H}_1$. -/
theorem sylowizer_hypotheses_dihedral_prod_alternating_four :
    ¬ Group.IsSupersolvable
        ((Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) × alternatingGroup (Fin 4)) ∧
      Group.supersolvableSaturatedFormation ≤ Group.solvableSaturatedFormation ∧
      Group.IsSigmaFullOfSylowType evenOddPrimePartition
        ((Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) × alternatingGroup (Fin 4)) ∧
      ∃ (E₁ H₂₁ H₃₁ : Subgroup
          ((Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) × alternatingGroup (Fin 4)))
        (_ : E₁.Normal)
        (ℋ₁ : Set (Subgroup
          ((Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) × alternatingGroup (Fin 4)))),
        E₁ = (⊤ : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2))).prod ⊥ ∧
        E₁ ≠ ⊥ ∧
        E₁ ≠ ⊤ ∧
        (Group.solvableSaturatedFormation : GroupClass)
          (((Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) × alternatingGroup (Fin 4)) ⧸ E₁) ∧
        ¬ Group.IsSupersolvable
          (((Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) × alternatingGroup (Fin 4)) ⧸ E₁) ∧
        H₂₁ = ((Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).prod ⊤).prod
          (alternatingGroup.kleinFour (Fin 4)) ∧
        (∃ c₃ : alternatingGroup (Fin 4),
          orderOf c₃ = 3 ∧
          H₃₁ = ((alternatingGroup (Fin 3)).prod ⊥).prod (Subgroup.zpowers c₃)) ∧
        ℋ₁ = {H₂₁, H₃₁} ∧
        Subgroup.IsCompleteHallSigmaSet evenOddPrimePartition ℋ₁ ∧
        (∀ H ∈ ℋ₁, Group.IsNilpotent H) ∧
        false ∈ sigmaIndices evenOddPrimePartition E₁ ∧
        H₂₁ ∈ ℋ₁ ∧
        H₂₁.IsHallPiSubgroup (evenOddPrimePartition false) ∧
        ¬ IsCyclic ↥(H₂₁ ⊓ E₁) ∧
        (∃ M : Subgroup ↥(H₂₁ ⊓ E₁), IsCoatom M) ∧
        (∀ i ∈ sigmaIndices evenOddPrimePartition E₁,
          ∀ H ∈ ℋ₁, H.IsHallPiSubgroup (evenOddPrimePartition i) →
            ¬ IsCyclic ↥(H ⊓ E₁) → ∀ M : Subgroup ↥(H ⊓ E₁), IsCoatom M →
              ∃ S : Subgroup
                  ((Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) × alternatingGroup (Fin 4)),
                (M.map (H ⊓ E₁).subtype).IsPiSylowizer (evenOddPrimePartition i) S ∧
                  ∀ K ∈ ℋ₁, S.AreCPermutable K) := by
  obtain ⟨_, hcardG1, _, hord_c3, _, _, _, _, _⟩ := card_dihedralAltGroup_and_subgroups
  obtain ⟨hnot_sup, hE1_ne_bot, hE1_ne_top, hQ_solv, hQ_not_sup⟩ :=
    normalDihedralSubgroup_properties
  obtain ⟨hNil2, hHall2, hNotTrue2, hNil3, hHall3, hNotFalse3⟩ :=
    prodHallTwo_and_prodHallOdd_properties
  obtain ⟨hfalse_E1, _, _, hncyc_inf2, hex_coat2, _⟩ := prodHall_intersections
  have : Group.IsSolvable DihedralAltGroup := isSolvable_dihedralAltGroup
  have hG₁ : Group.IsSigmaFullOfSylowType evenOddPrimePartition DihedralAltGroup :=
    Group.IsSolvable.isSigmaFullOfSylowType evenOddPrimePartition
  have hfalse_G1 : false ∈ sigmaIndices evenOddPrimePartition DihedralAltGroup :=
    mem_sigmaIndices_iff.mpr ⟨2, Nat.prime_two, by rw [hcardG1]; decide, by simp⟩
  have htrue_G1 : true ∈ sigmaIndices evenOddPrimePartition DihedralAltGroup :=
    mem_sigmaIndices_iff.mpr ⟨3, Nat.prime_three, by rw [hcardG1]; decide,
      by rw [evenOddPrimePartition_true]; exact ⟨Nat.prime_three, by decide⟩⟩
  have hℋ₁ : Subgroup.IsCompleteHallSigmaSet evenOddPrimePartition prodHallSet :=
    isCompleteHallSigmaSet_evenOdd_pair hfalse_G1 htrue_G1 hHall2 hNotTrue2 hHall3 hNotFalse3
  have hNil₁ : ∀ H ∈ prodHallSet, Group.IsNilpotent H := by
    rintro _ (rfl | rfl)
    · exact hNil2
    · exact hNil3
  exact ⟨hnot_sup, Group.supersolvableSaturatedFormation_le_solvableSaturatedFormation, hG₁,
    normalDihedralSubgroup, prodHallTwo, prodHallOdd, instNormalDihedralSubgroup, prodHallSet,
    rfl, hE1_ne_bot, hE1_ne_top, hQ_solv, hQ_not_sup, rfl, ⟨altThreeCycle, hord_c3, rfl⟩, rfl,
    hℋ₁, hNil₁, hfalse_E1, Or.inl rfl, hHall2, hncyc_inf2, hex_coat2, prod_witness_hSyl hG₁ hℋ₁⟩

/-- Direct application of `mem_finiteSaturatedFormation_of_isPiSylowizer_areCPermutable` (on the
strictly finite-group class `fun H _ ↦ Finite H ∧ Group.IsSolvable H`, which excludes infinite
supersolvable groups such as `Multiplicative ℤ`) and
`mem_saturatedFormation_of_isCoatom_exists_isPiSylowizer_areCPermutable` to the non-supersolvable
finite group $G_1 = (\mathrm{Sym}(3) \times C_2) \times A_4$ with proper normal subgroup
$E_1 = \top \times \bot \cong D_6$. -/
theorem mem_solvableSaturatedFormation_dihedral_prod_alternating_four :
    ¬ Group.IsSupersolvable
        ((Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) × alternatingGroup (Fin 4)) ∧
      (∃ ℭ : GroupClass,
        Group.IsFiniteSaturatedFormation ℭ ∧
        ¬ ℭ (Multiplicative ℤ) ∧
        ℭ ((Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) × alternatingGroup (Fin 4))) ∧
      (Group.solvableSaturatedFormation : GroupClass)
        ((Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) × alternatingGroup (Fin 4)) := by
  obtain ⟨hnot_sup, hF_sup, hG₁, E₁, _, _, hE₁_norm, ℋ₁, _, _, _, hGE₁, _, _, _, _,
    hℋ₁, hNil₁, _, _, _, _, _, hSyl₁⟩ := sylowizer_hypotheses_dihedral_prod_alternating_four
  let finClass : GroupClass := fun H _ ↦ Finite H
  have hFinSat : Group.IsFiniteSaturatedFormation finClass :=
    Group.isFiniteSaturatedFormation_iff.mpr
      ⟨Group.isFiniteFormation_iff.mpr
        ⟨fun _ _ _ ↦ inferInstance, fun _ _ ↦ inferInstance,
          fun _ _ _ _ _ _ ↦ inferInstance, fun _ _ _ _ _ _ _ _ _ ↦ inferInstance⟩,
        Group.isSaturated_iff.mpr fun _ _ _ _ ↦ inferInstance⟩
  let ℭ₀ : GroupClass := finClass ⊓ Group.solvableSaturatedFormation
  have hℭ₀_sat : Group.IsFiniteSaturatedFormation ℭ₀ :=
    hFinSat.inf Group.solvableSaturatedFormation.toFiniteSaturatedFormation
  have hnot_Z : ¬ ℭ₀ (Multiplicative ℤ) :=
    fun ⟨hfinZ, _⟩ ↦ @not_finite (Multiplicative ℤ) _ hfinZ
  have hG₁_ℭ₀ : ℭ₀ ((Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) × alternatingGroup (Fin 4)) :=
    mem_finiteSaturatedFormation_of_isPiSylowizer_areCPermutable hℭ₀_sat
      (fun H _ _ ⟨_, hH⟩ ↦ (solvableClass_apply H).mp hH)
      (fun H _ _ hH ↦ ⟨inferInstance,
        hF_sup H inferInstance ((supersolvableClass_apply H).mpr hH)⟩)
      ⟨inferInstance, hGE₁⟩ isPrimePartition_evenOddPrimePartition hG₁ hℋ₁ hNil₁ hSyl₁
  exact ⟨hnot_sup, ⟨ℭ₀, hℭ₀_sat, hnot_Z, hG₁_ℭ₀⟩,
    mem_saturatedFormation_of_isCoatom_exists_isPiSylowizer_areCPermutable
      Group.solvableSaturatedFormation le_rfl hF_sup hGE₁ isPrimePartition_evenOddPrimePartition
      hG₁ hℋ₁ hNil₁ hSyl₁⟩

end DihedralAlternatingProduct

end Papers.arxiv_2301_02337
