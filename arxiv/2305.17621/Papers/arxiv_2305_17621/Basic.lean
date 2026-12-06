module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sekhar Jyoti Baishya, "On groups with same
   number of centralizers", arXiv:2305.17621, https://arxiv.org/abs/2305.17621, DOI:
   https://doi.org/10.1080/00927872.2023.2210666. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Centralizer.Counting
public import PaperLib.GroupTheory.Centralizer.Extraspecial

import PaperLib.GroupTheory.PGroup.ExtraspecialPlusMinus
import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Sections 1–2: Isoclinism Invariants, Centralizer Bounds, and Realization Families

Formalization of the introductory counterexample and basic results from Sections 1–2 of
S. J. Baishya, *On groups with same number of centralizers* (`arXiv:2305.17621`),
`main.tex` (lines 72–237).

All declarations live inside `namespace Papers.arxiv_2305_17621` and are stated directly on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Group.IsIsoclinic`,
`Group.HasCentralizerCount`, `Group.IsCAGroup`, `Group.IsFGroup`, `Group.IsIGroup`,
`Group.HasConjugateType`, `Group.ZClasses`, `Group.omega`, `IsExtraspecialPGroup`,
`TauCeti.HeisenbergGroup`, `QuaternionGroup`, `Group.ExtraspecialPlus`).

## Main declarations

* `intro_five_centralizer_not_isIsoclinic`: `TauCeti.HeisenbergGroup (ZMod 3)` (order 27) and
  `Equiv.Perm (Fin 3)` ($S_3$) are both $5$-centralizer groups yet are not isoclinic.
* `prop_isoclinism_invariants`, `prop_isoclinism_isIGroup`,
  `prop_isoclinism_isIGroup_counterexample`: isoclinism invariants ($\omega(G)$, $z$-classes,
  $|\mathrm{Cent}(G)|$, $|\mathrm{nacent}(G)|$, CA-groups, F-groups, conjugacy class sizes),
  repaired finite I-group transfer, and sharpness counterexample on $Q_8 \times \mathbb{Z}$.
* `thm_exists_isIsoclinic_center_le_commutator`, `thm_isIsoclinic_pGroup_same_conjugate_type`,
  `thm_exists_finite_isIsoclinic_of_hasCentralizerCount`: Hall's central-commutator normalization,
  isoclinic finite $p$-groups have the same conjugate type, and finite isoclinic representatives
  for $n$-centralizer groups.
* `lem_subgroup_centralizer_lower_bound`, `lem_subgroup_centralizer_lower_bound_ncard`,
  `lem_noncentral_prime_order_centralizer_bound`,
  `prop_quotient_disjoint_commutator_centralizer_count`: subgroup centralizer lower bound,
  prime-order non-central element bound $|\mathrm{Cent}(G)| \ge p + 2$, and commutator-disjoint
  quotient invariance.
* `prop_semidirect_cyclic_prime_centralizer_count`, `cor_exists_n_centralizer_ca_group`,
  `rem_extraspecial_isIsoclinic`, `rem_prod_abelian_isIsoclinic`,
  `prop_exists_pow_two_centralizer_f_group_not_ca`: cyclic-by-prime semidirect central-quotient
  count, existence of $n$-centralizer CA-groups for $n \ge 4$, extraspecial and abelian-product
  isoclinism, and existence of $2^{2n}$-centralizer F-groups that are not CA-groups for $n > 1$.

## Source correspondence

`main.tex` (`arXiv:2305.17621`):

* Section 1 example (`main.tex:82`): `intro_five_centralizer_not_isIsoclinic`.
* Proposition 2.1 (`main.tex:105-116`): `prop_isoclinism_invariants` (parts (a)–(f) plus
  conjugacy class size equality), `prop_isoclinism_isIGroup` (repaired part (g) with `[Finite H]`),
  and `prop_isoclinism_isIGroup_counterexample` (sharpness of `[Finite H]`).
* Theorem 2.2 (`main.tex:128-130`): `thm_exists_isIsoclinic_center_le_commutator`.
* Theorem 2.3 (`main.tex:134-136`): `thm_isIsoclinic_pGroup_same_conjugate_type`.
* Theorem 2.4 (`main.tex:141-143`): `thm_exists_finite_isIsoclinic_of_hasCentralizerCount`.
* Lemma 2.5 (`main.tex:154-156`): `lem_subgroup_centralizer_lower_bound`,
  `lem_subgroup_centralizer_lower_bound_ncard`.
* Lemma 2.6 (`main.tex:167-169`): `lem_noncentral_prime_order_centralizer_bound`.
* Proposition 2.7 (`main.tex:180-182`): `prop_quotient_disjoint_commutator_centralizer_count`.
* Proposition 2.8 (`main.tex:192-195`): `prop_semidirect_cyclic_prime_centralizer_count`.
* Corollary 2.9 (`main.tex:204-206`): `cor_exists_n_centralizer_ca_group`.
* Remark 2.10 (`main.tex:219-221`): `rem_extraspecial_isIsoclinic`,
  `rem_prod_abelian_isIsoclinic`.
* Proposition 2.11 (`main.tex:227-229`): `prop_exists_pow_two_centralizer_f_group_not_ca`.

## Formalization Notes

* Proposition 2.1(g) (`main.tex:102, 114`) states that if an
  $n$-centralizer group $G$ is isoclinic with an arbitrary group $H$ and $G$ is an I-group, then
  $H$ is also an I-group, whereas `main.tex:102` defines I-groups as *finite* groups having
  exactly two conjugacy class sizes. Without assuming `Finite H`, the implication fails:
  `QuaternionGroup 2` ($Q_8$) is a $4$-centralizer I-group isoclinic to the infinite group
  `QuaternionGroup 2 × Multiplicative ℤ`, which is not an I-group. In this file,
  `prop_isoclinism_invariants` records the unconditional equality of conjugacy class sizes
  `Group.conjClassSizes G = Group.conjClassSizes H`, `prop_isoclinism_isIGroup` supplies the
  repaired statement under `[Finite H]`, and `prop_isoclinism_isIGroup_counterexample` proves the
  sharpness counterexample.
-/

public section

namespace Papers.arxiv_2305_17621

open scoped IsMulCommutative
open PaperLib

universe u

/-! ### 1. Introductory Counterexample -/

private noncomputable def permFinThreeMulEquivDihedralThree :
    Equiv.Perm (Fin 3) ≃* DihedralGroup 3 := by
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let t : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hs : s * s = 1 := by decide
  have ht : t * t = 1 := by decide
  have hs1 : s ≠ 1 := by decide
  have ht1 : t ≠ 1 := by decide
  have hst : orderOf (s * t) = 3 := by
    refine orderOf_eq_prime (p := 3) ?_ ?_
    · decide
    · decide
  have hgen : Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 3))) = ⊤ := by
    refine Subgroup.eq_top_of_card_eq _ ?_
    have hcard6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
    have hdvd_tot : Nat.card ↥(Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 3)))) ∣ 6 := by
      rw [← hcard6]; exact Subgroup.card_subgroup_dvd_card _
    have hs_mem : s ∈ Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 3))) :=
      Subgroup.subset_closure (by simp)
    have ht_mem : t ∈ Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 3))) :=
      Subgroup.subset_closure (by simp)
    have h2dvd : 2 ∣ Nat.card ↥(Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 3)))) := by
      have hsord : orderOf (⟨s, hs_mem⟩ : Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 3)))) =
          2 := by
        rw [← Subgroup.orderOf_coe]
        exact orderOf_eq_prime (p := 2) (by rw [sq]; exact hs) hs1
      exact hsord ▸ orderOf_dvd_natCard
        (⟨s, hs_mem⟩ : Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 3))))
    have h3dvd : 3 ∣ Nat.card ↥(Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 3)))) := by
      have hst_mem : s * t ∈ Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 3))) :=
        Subgroup.mul_mem _ hs_mem ht_mem
      have hstord : orderOf
          (⟨s * t, hst_mem⟩ : Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 3)))) = 3 := by
        rw [← Subgroup.orderOf_coe]; exact hst
      have h := orderOf_dvd_natCard
        (⟨s * t, hst_mem⟩ : Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 3))))
      rwa [hstord] at h
    have h6dvd : 6 ∣ Nat.card ↥(Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 3)))) :=
      (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2dvd h3dvd
    rw [hcard6]
    exact Nat.dvd_antisymm hdvd_tot h6dvd
  exact (TauCeti.dihedralGroupMulEquiv hs ht hs1 ht1 hst hgen).symm

/-- Non-abelian groups of order `27` (represented by `TauCeti.HeisenbergGroup (ZMod 3)`) and the
symmetric group `Equiv.Perm (Fin 3)` ($S_3$) are both `5`-centralizer groups, yet they are not
isoclinic (their central quotients have cardinalities `9` and `6`). -/
theorem intro_five_centralizer_not_isIsoclinic :
    Nat.card (TauCeti.HeisenbergGroup (ZMod 3)) = 27 ∧
      ¬ IsMulCommutative (TauCeti.HeisenbergGroup (ZMod 3)) ∧
      Group.HasCentralizerCount (TauCeti.HeisenbergGroup (ZMod 3)) 5 ∧
      Group.HasCentralizerCount (Equiv.Perm (Fin 3)) 5 ∧
      ¬ Group.IsIsoclinic (TauCeti.HeisenbergGroup (ZMod 3)) (Equiv.Perm (Fin 3)) := by
  have hH_extra : IsExtraspecialPGroup 3 (TauCeti.HeisenbergGroup (ZMod 3)) :=
    isExtraspecialPGroup_heisenbergGroup_zmod
  have hH_card : Nat.card (TauCeti.HeisenbergGroup (ZMod 3)) = 27 := by
    rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]; decide
  have hH_cnt : Group.HasCentralizerCount (TauCeti.HeisenbergGroup (ZMod 3)) 5 := by
    have h := hH_extra.hasCentralizerCount (m := 1) (by rw [hH_card]; decide)
    simpa using h
  have hS3_quot :
      Equiv.Perm (Fin 3) ⧸ Subgroup.center (Equiv.Perm (Fin 3)) ≃* DihedralGroup 3 :=
    (QuotientGroup.quotientMulEquivOfEq Equiv.Perm.center_fin_three_eq_bot).trans
      ((QuotientGroup.quotientBot (G := Equiv.Perm (Fin 3))).trans
        permFinThreeMulEquivDihedralThree)
  have hS3_cnt : Group.HasCentralizerCount (Equiv.Perm (Fin 3)) 5 :=
    (Group.isCAGroup_and_hasCentralizerCount_of_quotient_center_dihedral
      (by decide : 2 ≤ 3) hS3_quot).2
  refine ⟨hH_card, hH_extra.not_isMulCommutative, hH_cnt, hS3_cnt, fun hiso ↦ ?_⟩
  obtain ⟨e⟩ := (Group.isIsoclinic_iff _ _).mp hiso
  have hH_quot_card :
      Nat.card (TauCeti.HeisenbergGroup (ZMod 3) ⧸
        Subgroup.center (TauCeti.HeisenbergGroup (ZMod 3))) = 9 := by
    have hmul :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup
        (Subgroup.center (TauCeti.HeisenbergGroup (ZMod 3)))
    have hZ : Nat.card ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod 3))) = 3 :=
      (isExtraspecialPGroup_iff.mp hH_extra).2.2.2
    rw [hH_card, hZ] at hmul
    omega
  have hS3_quot_card :
      Nat.card (Equiv.Perm (Fin 3) ⧸ Subgroup.center (Equiv.Perm (Fin 3))) = 6 := by
    rw [Nat.card_congr hS3_quot.toEquiv, DihedralGroup.nat_card]
  have hcard_eq :
      Nat.card (TauCeti.HeisenbergGroup (ZMod 3) ⧸
        Subgroup.center (TauCeti.HeisenbergGroup (ZMod 3))) =
        Nat.card (Equiv.Perm (Fin 3) ⧸ Subgroup.center (Equiv.Perm (Fin 3))) :=
    Nat.card_congr e.quotCenterEquiv.toEquiv
  omega

/-! ### 2. Isoclinism Invariants and Classical Structure Theorems -/

section IsoclinismInvariants

/-- If an `n`-centralizer group `G` is isoclinic with a group `H`, then `G` and `H` share the same
non-commuting clique number `Group.omega`, bijective $z$-classes `Group.ZClasses`, centralizer
count `n` (and equal `ncard` of `Group.centSet`), equal counts (`encard` and `ncard`) of
non-abelian element centralizers, simultaneous CA-group and F-group status, and equal sets of
conjugacy class sizes `Group.conjClassSizes`. -/
theorem prop_isoclinism_invariants {G H : Type*} [Group G] [Group H] {n : ℕ}
    (hG : Group.HasCentralizerCount G n) (hiso : Group.IsIsoclinic G H) :
    Group.omega G = Group.omega H ∧
      Nonempty (Group.ZClasses G ≃ Group.ZClasses H) ∧
      (Group.HasCentralizerCount H n ∧
        (Group.centSet G).ncard = (Group.centSet H).ncard) ∧
      ((Group.nonabelianCentSet G).encard = (Group.nonabelianCentSet H).encard ∧
        (Group.nonabelianCentSet G).ncard = (Group.nonabelianCentSet H).ncard) ∧
      (Group.IsCAGroup G → Group.IsCAGroup H) ∧
      (Group.IsFGroup G → Group.IsFGroup H) ∧
      Group.conjClassSizes G = Group.conjClassSizes H := by
  have hH : Group.HasCentralizerCount H n := hiso.hasCentralizerCount_iff.mp hG
  have hna_encard :
      (Group.nonabelianCentSet G).encard = (Group.nonabelianCentSet H).encard :=
    hiso.encard_nonabelianCentSet_eq
  have hna_finG : (Group.nonabelianCentSet G).Finite :=
    hG.finite_centSet.subset Group.nonabelianCentSet_subset_centSet
  have hna_finH : (Group.nonabelianCentSet H).Finite :=
    hH.finite_centSet.subset Group.nonabelianCentSet_subset_centSet
  have hna_ncard :
      (Group.nonabelianCentSet G).ncard = (Group.nonabelianCentSet H).ncard := by
    rw [← Nat.cast_inj (R := ℕ∞), hna_finG.cast_ncard_eq, hna_finH.cast_ncard_eq, hna_encard]
  exact ⟨hiso.omega_eq, hiso.nonempty_zClasses_equiv,
    ⟨hH, hG.ncard_centSet.trans hH.ncard_centSet.symm⟩,
    ⟨hna_encard, hna_ncard⟩,
    hiso.isCAGroup_iff.mp, hiso.isFGroup_iff.mp, hiso.conjClassSizes_eq⟩

/-- Repaired I-group invariance under isoclinism: if an `n`-centralizer group `G` is isoclinic with
a finite group `H` and `G` is an I-group, then `H` is also an I-group (and `G` and `H` have the
same set of conjugacy class sizes). -/
theorem prop_isoclinism_isIGroup {G H : Type*} [Group G] [Group H] [Finite H] {n : ℕ}
    (hG : Group.HasCentralizerCount G n) (hiso : Group.IsIsoclinic G H)
    (hI : Group.IsIGroup G) :
    Group.HasCentralizerCount H n ∧ Group.IsIGroup H ∧
      Group.conjClassSizes G = Group.conjClassSizes H :=
  ⟨hiso.hasCentralizerCount_iff.mp hG, hiso.isIGroup_of_finite hI, hiso.conjClassSizes_eq⟩

/-- Sharpness counterexample showing that finiteness of `H` is essential for I-group transfer
under isoclinism: `QuaternionGroup 2` ($Q_8$) is a `4`-centralizer I-group isoclinic to
`QuaternionGroup 2 × Multiplicative ℤ`, yet `QuaternionGroup 2 × Multiplicative ℤ` is infinite and
therefore not an I-group. -/
theorem prop_isoclinism_isIGroup_counterexample :
    Group.HasCentralizerCount (QuaternionGroup 2) 4 ∧
      Group.IsIsoclinic (QuaternionGroup 2) (QuaternionGroup 2 × Multiplicative ℤ) ∧
      Group.IsIGroup (QuaternionGroup 2) ∧
      ¬ Group.IsIGroup (QuaternionGroup 2 × Multiplicative ℤ) :=
  ⟨QuaternionGroup.hasCentralizerCount_two, QuaternionGroup.isIsoclinic_two_prod_int,
    QuaternionGroup.isIGroup_two, QuaternionGroup.not_isIGroup_two_prod_int⟩

/-- Every group `G` is isoclinic to a group `H` (in the same universe) whose center is contained in
its commutator subgroup `Subgroup.center H ≤ _root_.commutator H`. -/
theorem thm_exists_isIsoclinic_center_le_commutator {G : Type u} [Group G] :
    ∃ (H : Type u) (_ : Group H),
      Group.IsIsoclinic G H ∧ Subgroup.center H ≤ _root_.commutator H :=
  Group.exists_isIsoclinic_center_le_commutator G

private lemma conjClassSize_exists_pow_of_isPGroup {K : Type*} [Group K] [Finite K] {p : ℕ}
    (hp : p.Prime) (hKp : IsPGroup p K) {c : ℕ} (hc : c ∈ Group.conjClassSizes K) :
    ∃ k : ℕ, c = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Group.conjClassSizes_eq_index_centralizer] at hc
  obtain ⟨x, rfl⟩ := hc
  obtain ⟨n, hn⟩ := hKp.exists_card_eq
  obtain ⟨r, hr⟩ := (hKp.to_subgroup (Subgroup.centralizer ({x} : Set K))).exists_card_eq
  have hdvd : p ^ r ∣ p ^ n := by
    rw [← hr, ← hn]
    exact Subgroup.card_subgroup_dvd_card (Subgroup.centralizer ({x} : Set K))
  have hle : r ≤ n := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  refine ⟨n - r, ?_⟩
  have hmul := (Subgroup.centralizer ({x} : Set K)).index_mul_card
  rw [hn, hr] at hmul
  have hpow : p ^ (n - r) * p ^ r = p ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  exact Nat.mul_right_cancel (pow_pos hp.pos r) (hmul.trans hpow.symm)

/-- If `G` and `H` are finite `p`-groups (`p` prime) that are isoclinic, then `G` and `H` have the
same set of conjugacy class sizes (each a power of `p` in both `G` and `H`) and satisfy
`Group.HasConjugateType G m ↔ Group.HasConjugateType H m` for every `m : ℕ`. -/
theorem thm_isIsoclinic_pGroup_same_conjugate_type {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] {p : ℕ} (hp : p.Prime) (hGp : IsPGroup p G) (hHp : IsPGroup p H)
    (hiso : Group.IsIsoclinic G H) :
    Group.conjClassSizes G = Group.conjClassSizes H ∧
      (∀ c ∈ Group.conjClassSizes G, ∃ k : ℕ, c = p ^ k) ∧
      (∀ c ∈ Group.conjClassSizes H, ∃ k : ℕ, c = p ^ k) ∧
      ∀ m : ℕ, Group.HasConjugateType G m ↔ Group.HasConjugateType H m := by
  refine ⟨hiso.conjClassSizes_eq,
    fun _ hc ↦ conjClassSize_exists_pow_of_isPGroup hp hGp hc,
    fun _ hc ↦ conjClassSize_exists_pow_of_isPGroup hp hHp hc, fun m ↦ ?_⟩
  rw [Group.hasConjugateType_iff_conjClassSizes, Group.hasConjugateType_iff_conjClassSizes,
    hiso.conjClassSizes_eq]
  exact ⟨fun ⟨_, hm, hset⟩ ↦ ⟨‹Finite H›, hm, hset⟩,
    fun ⟨_, hm, hset⟩ ↦ ⟨‹Finite G›, hm, hset⟩⟩

/-- For any `n`-centralizer group `G`, there exists a finite group `H` (in the same universe) that
is isoclinic with `G` and is also an `n`-centralizer group. -/
theorem thm_exists_finite_isIsoclinic_of_hasCentralizerCount {G : Type u} [Group G] {n : ℕ}
    (hG : Group.HasCentralizerCount G n) :
    ∃ (H : Type u) (_ : Group H),
      Finite H ∧ Group.IsIsoclinic G H ∧ Group.HasCentralizerCount H n := by
  obtain ⟨H, instH, hfinH, hiso⟩ :=
    Group.exists_finite_isIsoclinic_of_finite_centSet hG.finite_centSet
  exact ⟨H, instH, hfinH, hiso, hiso.hasCentralizerCount_iff.mp hG⟩

end IsoclinismInvariants

/-! ### 3. Subgroup Bounds, Prime-Order Elements, and Commutator-Disjoint Quotients -/

section BoundsAndQuotients

/-- If a subgroup `H : Subgroup G` satisfies `(Subgroup.center G).subgroupOf H < Subgroup.center H`,
then the extended number of element centralizers of `G` produced by elements of `H` is at least
`(Group.centSet H).encard + 1`. -/
theorem lem_subgroup_centralizer_lower_bound {G : Type*} [Group G] (H : Subgroup G)
    (hZ : (Subgroup.center G).subgroupOf H < Subgroup.center H) :
    (Group.centSet H).encard + 1 ≤ (Group.centSetIn G H).encard :=
  Group.encard_centSet_add_one_le_centSetIn hZ

/-- Finite natural-number form of the subgroup centralizer lower bound: if `Group.centSetIn G H`
is finite and `(Subgroup.center G).subgroupOf H < Subgroup.center H`, then
`(Group.centSet H).ncard + 1 ≤ (Group.centSetIn G H).ncard`. -/
theorem lem_subgroup_centralizer_lower_bound_ncard {G : Type*} [Group G] (H : Subgroup G)
    (hfin : (Group.centSetIn G H).Finite)
    (hZ : (Subgroup.center G).subgroupOf H < Subgroup.center H) :
    (Group.centSet H).ncard + 1 ≤ (Group.centSetIn G H).ncard :=
  Group.ncard_centSet_add_one_le_centSetIn hfin hZ

/-- In a finite group `G`, if `x ∉ Subgroup.center G` has prime order `p`, then `G` has at least
`p + 2` element centralizers. -/
theorem lem_noncentral_prime_order_centralizer_bound {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) {x : G} (hxZ : x ∉ Subgroup.center G) (hord : orderOf x = p) :
    p + 2 ≤ (Group.centSet G).ncard :=
  Group.add_two_le_ncard_centSet_of_orderOf_prime hp hxZ hord

/-- If `G` is an `n`-centralizer group and `N` is a normal subgroup of `G` disjoint from
`_root_.commutator G`, then `G ⧸ N` is also an `n`-centralizer group and
`(Group.centSet G).ncard = (Group.centSet (G ⧸ N)).ncard`. -/
theorem prop_quotient_disjoint_commutator_centralizer_count {G : Type*} [Group G] {n : ℕ}
    (hG : Group.HasCentralizerCount G n) (N : Subgroup G) [N.Normal]
    (hN : N ⊓ _root_.commutator G = ⊥) :
    Group.HasCentralizerCount (G ⧸ N) n ∧
      (Group.centSet G).ncard = (Group.centSet (G ⧸ N)).ncard := by
  have hiso : Group.IsIsoclinic G (G ⧸ N) :=
    Group.isIsoclinic_quotient_of_disjoint_commutator hN
  have hQ : Group.HasCentralizerCount (G ⧸ N) n := hiso.hasCentralizerCount_iff.mp hG
  exact ⟨hQ, hG.ncard_centSet.trans hQ.ncard_centSet.symm⟩

end BoundsAndQuotients

/-! ### 4. Semidirect Central Quotients, CA-Group Existence, and Extraspecial F-Groups -/

section RealizationFamilies

/-- If `G` is a group whose central quotient `G ⧸ Subgroup.center G` is non-abelian and isomorphic
to `Multiplicative (ZMod n) ⋊[θ] Multiplicative (ZMod p)` for `1 ≤ n` and prime `p`, then `G` is
an `(n + 2)`-centralizer CA-group. -/
theorem prop_semidirect_cyclic_prime_centralizer_count {G : Type*} [Group G] {n p : ℕ}
    (hn : 1 ≤ n) (hp : p.Prime)
    (θ : Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod n)))
    (hnon : ¬ IsMulCommutative (G ⧸ Subgroup.center G))
    (hQ : Nonempty (G ⧸ Subgroup.center G ≃*
      Multiplicative (ZMod n) ⋊[θ] Multiplicative (ZMod p))) :
    Group.HasCentralizerCount G (n + 2) ∧ Group.IsCAGroup G := by
  obtain ⟨eQ⟩ := hQ
  have h := Group.isCAGroup_and_hasCentralizerCount_of_quotient_center_semidirect
    hn hp θ hnon eQ
  exact ⟨h.2, h.1⟩

/-- For every `n ≥ 4`, there exists a finite `n`-centralizer CA-group (witnessed by the generalized
quaternion group `QuaternionGroup (n - 2)` of order `4 * (n - 2)`). -/
theorem cor_exists_n_centralizer_ca_group {n : ℕ} (hn : 4 ≤ n) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Group.HasCentralizerCount G n ∧ Group.IsCAGroup G := by
  have : NeZero (n - 2) := ⟨by omega⟩
  have h := QuaternionGroup.isCAGroup_and_hasCentralizerCount hn
  exact ⟨QuaternionGroup (n - 2), inferInstance, inferInstance, h.2, h.1⟩

/-- Any two finite extraspecial `p`-groups (`p` prime) of the same cardinality are isoclinic. -/
theorem rem_extraspecial_isIsoclinic {p : ℕ} [Fact p.Prime] {E₁ E₂ : Type*}
    [Group E₁] [Group E₂] [Finite E₁] [Finite E₂]
    (hE₁ : IsExtraspecialPGroup p E₁) (hE₂ : IsExtraspecialPGroup p E₂)
    (hcard : Nat.card E₁ = Nat.card E₂) : Group.IsIsoclinic E₁ E₂ :=
  IsExtraspecialPGroup.isIsoclinic_of_natCard_eq hE₁ hE₂ hcard

/-- Every group `G` is isoclinic to the direct product `G × A` for any abelian group `A`. -/
theorem rem_prod_abelian_isIsoclinic {G A : Type*} [Group G] [Group A] [IsMulCommutative A] :
    Group.IsIsoclinic G (G × A) :=
  Group.isIsoclinic_prod_right

/-- For every `n > 1`, there exists a finite `2 ^ (2 * n)`-centralizer F-group that is not a
CA-group (witnessed by the extraspecial `2`-group `Group.ExtraspecialPlus 2 (n - 1)` of order
`2 ^ (2 * n + 1)`). -/
theorem prop_exists_pow_two_centralizer_f_group_not_ca {n : ℕ} (hn : 1 < n) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Group.HasCentralizerCount G (2 ^ (2 * n)) ∧ Group.IsFGroup G ∧ ¬ Group.IsCAGroup G := by
  have hE : IsExtraspecialPGroup 2 (Group.ExtraspecialPlus 2 (n - 1)) :=
    Group.ExtraspecialPlus.isExtraspecialPGroup (n - 1)
  have hcard : Nat.card (Group.ExtraspecialPlus 2 (n - 1)) = 2 ^ (2 * n + 1) := by
    rw [Group.ExtraspecialPlus.natCard (n - 1)]
    congr 1
    omega
  exact ⟨Group.ExtraspecialPlus 2 (n - 1), inferInstance, inferInstance,
    hE.hasCentralizerCount_two hcard, hE.isFGroup, hE.not_isCAGroup_of_one_lt hcard hn⟩

end RealizationFamilies

end Papers.arxiv_2305_17621
