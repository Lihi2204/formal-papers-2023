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

public import PaperLib.GroupTheory.Centralizer.Invariant
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import PaperLib.GroupTheory.Centralizer.MetacyclicQuotient
import PaperLib.GroupTheory.Centralizer.SmallCountEight
import PaperLib.GroupTheory.Centralizer.SmallCountNine
import Papers.arxiv_2305_17621.SubgroupIsoclinism

/-!
# Section 3 (Part 2): Small Centralizer Counts ($n \in \{4, 5, 6, 7, 8, 9\}$)

Formalization of Theorem `\label{c1}`, Proposition `\label{ppp1}`, and the derived-subgroup
isomorphism remark for $n \in \{4, 5, 6, 7, 8, 9\}$ from Section 3 of S. J. Baishya,
*On groups with same number of centralizers* (`arXiv:2305.17621`),
`main.tex` (lines 351–402).

All declarations live inside `namespace Papers.arxiv_2305_17621` and are stated directly on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Group.HasCentralizerCount`,
`Group.IsIsoclinic`, `Group.centSet`, `TauCeti.AffineGroup`, `Multiplicative (ZMod _)`).
Concrete sharpness counterexamples are formalized in `Papers/arxiv_2305_17621/Examples.lean`.

## Main declarations

* `thm_small_centralizer_subgroup`: non-abelian subgroup isoclinism, centralizer counts, and
  derived subgroups for $n \in \{4, 5, 7, 8, 9\}$.
* `prop_small_centralizer_commutator_card`: $|G'| = n - 2$ for $n$-centralizer groups with
  $n \in \{4, 5, 6, 7, 9\}$.
* `rem_small_centralizer_commutator_mulEquiv`: any two $n$-centralizer groups with
  $n \in \{4, 5, 7, 9\}$ have isomorphic derived subgroups.

## Source correspondence

`main.tex` (`arXiv:2305.17621`):

* `\label{c1}` (lines 351–359): `thm_small_centralizer_subgroup`.
* `\label{ppp1}` (lines 388–390): `prop_small_centralizer_commutator_card`.
* Section 3 prose remark (line 401): `rem_small_centralizer_commutator_mulEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_17621

open scoped IsMulCommutative

/-! ### 1. Private Helpers for Cyclic Isomorphisms and Affine Subgroups -/

section PrivateHelpers

private lemma nonempty_mulEquiv_zmod_of_isCyclic {K : Type*} [Group K]
    [IsCyclic K] {m : ℕ} (hm : 0 < m) (hcard : Nat.card K = m) :
    Nonempty (K ≃* Multiplicative (ZMod m)) := by
  have : Finite K := Nat.finite_of_card_ne_zero (hcard ▸ hm.ne')
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := K)
  have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
  have hord : orderOf g = m := by
    rw [← Nat.card_zpowers, htop, Subgroup.card_top, hcard]
  let f : ℤ →+ Additive K :=
    { toFun := fun k ↦ Additive.ofMul (g ^ k)
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [zpow_add] }
  have hf_m : f m = 0 := by
    change Additive.ofMul (g ^ (m : ℤ)) = Additive.ofMul 1
    rw [zpow_natCast, ← hord, pow_orderOf_eq_one]
  let φ : Multiplicative (ZMod m) →* K := (ZMod.lift m ⟨f, hf_m⟩).toMultiplicative
  have hsurj : Function.Surjective φ := fun x ↦ by
    obtain ⟨k, rfl⟩ := hg x
    refine ⟨Multiplicative.ofAdd (k : ZMod m), ?_⟩
    change Additive.toMul (ZMod.lift m ⟨f, hf_m⟩ (k : ZMod m)) = g ^ k
    rw [ZMod.lift_coe]; rfl
  have hbij : Function.Bijective φ := by
    let _ := Fintype.ofFinite K
    have hc : Fintype.card (Multiplicative (ZMod m)) = Fintype.card K := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard]
      exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod m)
    exact (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hsurj, hc⟩
  exact ⟨(MulEquiv.ofBijective φ hbij).symm⟩

private lemma not_isCyclic_quotient_center_of_not_comm {H : Type*} [Group H]
    (hH : ¬ IsMulCommutative H) : ¬ IsCyclic (H ⧸ Subgroup.center H) := fun _ ↦
  hH (isMulCommutative_of_isCyclic_quotient_center_self H)

private lemma not_isMulCommutative_top_of_hasCentralizerCount {K : Type*} [Group K] {n : ℕ}
    (hn : 2 ≤ n) (hK : Group.HasCentralizerCount K n) :
    ¬ IsMulCommutative (⊤ : Subgroup K) := fun _ ↦ by
  have hK_comm : IsMulCommutative K := ⟨⟨fun a b ↦ congrArg Subtype.val
    (mul_comm' (⟨a, Subgroup.mem_top a⟩ : (⊤ : Subgroup K)) ⟨b, Subgroup.mem_top b⟩)⟩⟩
  have h1 := Group.hasCentralizerCount_one_iff_isMulCommutative.mpr hK_comm
  have := hK.ncard_centSet.symm.trans h1.ncard_centSet
  omega

private lemma prime_dvd_natCard_of_not_isCyclic_subgroup_affineGroup {p : ℕ} (hp : p.Prime)
    (M : Subgroup (TauCeti.AffineGroup (ZMod p))) (hM : ¬ IsCyclic M) :
    p ∣ Nat.card ↥M := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hndvd
  let π : TauCeti.AffineGroup (ZMod p) →* (ZMod p)ˣ := SemidirectProduct.rightHom
  have hker_card : Nat.card ↥π.ker = p := by
    have hker_eq : π.ker = TauCeti.affineTranslationSubgroup (ZMod p) := by
      ext g
      simp [π, TauCeti.mem_affineTranslationSubgroup_iff]
    rw [hker_eq, TauCeti.card_affineTranslationSubgroup, Nat.card_zmod]
  have hdvd_p : Nat.card ↥(M ⊓ π.ker) ∣ p := by
    have h := Subgroup.card_dvd_of_le (inf_le_right : M ⊓ π.ker ≤ π.ker)
    rwa [hker_card] at h
  have hdvd_M : Nat.card ↥(M ⊓ π.ker) ∣ Nat.card ↥M :=
    Subgroup.card_dvd_of_le (inf_le_left : M ⊓ π.ker ≤ M)
  have hcop : Nat.Coprime (Nat.card ↥M) p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  have hbot : M ⊓ π.ker = ⊥ := Subgroup.eq_bot_of_card_eq _
    (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_M hdvd_p))
  let ψ : M →* (ZMod p)ˣ := π.comp M.subtype
  have hinj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨x, hxM⟩ hxker
    have hx_mem : x ∈ M ⊓ π.ker := ⟨hxM, MonoidHom.mem_ker.mp hxker⟩
    rw [hbot, Subgroup.mem_bot] at hx_mem
    exact Subtype.ext hx_mem
  have : IsCyclic ψ.range := inferInstance
  exact hM (isCyclic_iff_exists_zpowers_eq_top.mpr <| by
    obtain ⟨y, hy⟩ := IsCyclic.exists_generator (α := ψ.range)
    let e := MonoidHom.ofInjective hinj
    refine ⟨e.symm y, eq_top_iff.mpr fun x _ ↦ ?_⟩
    obtain ⟨k, hk⟩ := hy (e x)
    refine ⟨k, ?_⟩
    apply e.injective
    rw [map_zpow, e.apply_symm_apply]
    exact hk)

private lemma sup_center_eq_top_of_map_eq_top {G : Type*} [Group G] {H : Subgroup G}
    (hmap : H.map (QuotientGroup.mk' (Subgroup.center G)) = ⊤) :
    H ⊔ Subgroup.center G = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hg : (g : G ⧸ Subgroup.center G) ∈ H.map (QuotientGroup.mk' (Subgroup.center G)) := by
    rw [hmap]; trivial
  obtain ⟨h, hh, hgh⟩ := Subgroup.mem_map.mp hg
  have hdiff : h⁻¹ * g ∈ Subgroup.center G := QuotientGroup.eq.mp hgh
  have heq : g = h * (h⁻¹ * g) := by group
  rw [heq]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hdiff)

end PrivateHelpers

/-! ### 2. Small Centralizer Counts ($n \in \{4, 5, 6, 7, 8, 9\}$) and Derived Subgroups -/

section SmallCentralizerCounts

/-- For a non-abelian subgroup `H` of an `n`-centralizer group `G`:
1. if `n = 4` or `n = 5`, then `Group.IsIsoclinic G H`;
2. if `n ∈ {4, 5, 7, 9}`, then `Group.HasCentralizerCount H n` and
   `G' ≃* H' ≃* Multiplicative (ZMod (n - 2))` (`C_2, C_3, C_5, C_7` respectively);
3. if `n = 8` and `(Group.centSet G).encard = (Group.centSet H).encard`, then
   `Group.IsIsoclinic G H`. -/
theorem thm_small_centralizer_subgroup {G : Type*} [Group G] {n : ℕ}
    (hG : Group.HasCentralizerCount G n) (H : Subgroup G) (hH : ¬ IsMulCommutative H) :
    ((n = 4 ∨ n = 5) → Group.IsIsoclinic G H) ∧
      ((n = 4 ∨ n = 5 ∨ n = 7 ∨ n = 9) →
        Group.HasCentralizerCount H n ∧
          Nonempty (_root_.commutator G ≃* Multiplicative (ZMod (n - 2))) ∧
          Nonempty (_root_.commutator H ≃* Multiplicative (ZMod (n - 2))) ∧
          Nonempty (_root_.commutator G ≃* _root_.commutator H)) ∧
      (n = 8 → (Group.centSet G).encard = (Group.centSet H).encard → Group.IsIsoclinic G H) := by
  have hpq_case : ∀ {p q : ℕ}, p.Prime → q.Prime → p ≤ q →
      Nat.card (G ⧸ Subgroup.center G) = p * q → n = q + 2 →
      Group.IsIsoclinic G H ∧ Group.HasCentralizerCount H n ∧
        Nonempty (_root_.commutator G ≃* Multiplicative (ZMod (n - 2))) ∧
        Nonempty (_root_.commutator H ≃* Multiplicative (ZMod (n - 2))) ∧
        Nonempty (_root_.commutator G ≃* _root_.commutator H) := by
    intro p q hp hq hpq hcard hnq
    have hsub := thm_prime_mul_prime_quotient_subgroup_isIsoclinic H hH hp hq hpq hcard
    have hcomm :=
      (Group.isCAGroup_and_hasCentralizerCount_of_natCard_quotient_center_eq_prime_mul_prime
        hp hq hpq hcard).2.2
    have hG_zmod : Nonempty (_root_.commutator G ≃* Multiplicative (ZMod (n - 2))) := by
      have : IsCyclic (_root_.commutator G) := hcomm.1
      have hqpos : 0 < q := hq.pos
      exact nonempty_mulEquiv_zmod_of_isCyclic (by omega) (by rw [hcomm.2]; omega)
    obtain ⟨eIso⟩ := (Group.isIsoclinic_iff _ _).mp hsub.1
    obtain ⟨eG⟩ := hG_zmod
    exact ⟨hsub.1, hnq ▸ hsub.2.2, ⟨eG⟩, ⟨eIso.commutatorEquiv.symm.trans eG⟩,
      ⟨eIso.commutatorEquiv⟩⟩
  have hpart1 : (n = 4 ∨ n = 5) → Group.IsIsoclinic G H := by
    rintro (rfl | rfl)
    · obtain ⟨e⟩ := Group.nonempty_quotient_center_mulEquiv_of_hasCentralizerCount_four hG
      have hcard : Nat.card (G ⧸ Subgroup.center G) = 2 * 2 := by
        rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
          Nat.card_zmod]
      exact (hpq_case Nat.prime_two Nat.prime_two le_rfl hcard rfl).1
    · rcases Group.quotient_center_of_hasCentralizerCount_five hG with hD3 | hC3
      · obtain ⟨e⟩ := hD3
        have hcard : Nat.card (G ⧸ Subgroup.center G) = 2 * 3 := by
          rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card]
        exact (hpq_case Nat.prime_two Nat.prime_three (by decide) hcard rfl).1
      · obtain ⟨e⟩ := hC3
        have hcard : Nat.card (G ⧸ Subgroup.center G) = 3 * 3 := by
          rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
            Nat.card_zmod]
        exact (hpq_case Nat.prime_three Nat.prime_three le_rfl hcard rfl).1
  refine ⟨hpart1, ?_, ?_⟩
  · rintro (rfl | rfl | rfl | rfl)
    · obtain ⟨e⟩ := Group.nonempty_quotient_center_mulEquiv_of_hasCentralizerCount_four hG
      have hcard : Nat.card (G ⧸ Subgroup.center G) = 2 * 2 := by
        rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
          Nat.card_zmod]
      exact (hpq_case Nat.prime_two Nat.prime_two le_rfl hcard rfl).2
    · rcases Group.quotient_center_of_hasCentralizerCount_five hG with hD3 | hC3
      · obtain ⟨e⟩ := hD3
        have hcard : Nat.card (G ⧸ Subgroup.center G) = 2 * 3 := by
          rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card]
        exact (hpq_case Nat.prime_two Nat.prime_three (by decide) hcard rfl).2
      · obtain ⟨e⟩ := hC3
        have hcard : Nat.card (G ⧸ Subgroup.center G) = 3 * 3 := by
          rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
            Nat.card_zmod]
        exact (hpq_case Nat.prime_three Nat.prime_three le_rfl hcard rfl).2
    · rcases Group.quotient_center_of_hasCentralizerCount_seven hG with hAff | h10 | h25
      · obtain ⟨e⟩ := hAff
        have hCA : Group.IsCAGroup G :=
          Group.isCAGroup_of_hasCentralizerCount_le_nine hG (by decide)
        have hcommG := Group.commutator_of_quotient_center_affineGroup_zmod_prime
          Nat.prime_five (by decide) e
        have : IsCyclic (_root_.commutator G) := hcommG.1
        obtain ⟨eG⟩ := nonempty_mulEquiv_zmod_of_isCyclic (m := 5) (by decide) hcommG.2
        let M : Subgroup (TauCeti.AffineGroup (ZMod 5)) :=
          (H.map (QuotientGroup.mk' (Subgroup.center G))).map e.toMonoidHom
        have eH : H ⧸ Subgroup.center H ≃* M :=
          (Group.quotientCenterMulEquivOfIsCAGroup hCA hH).trans (MulEquiv.subgroupMap e _)
        have hM_nc : ¬ IsCyclic M := fun _ ↦
          not_isCyclic_quotient_center_of_not_comm hH
            (isCyclic_of_surjective eH.symm eH.symm.surjective)
        have h5dvd : 5 ∣ Nat.card ↥M :=
          prime_dvd_natCard_of_not_isCyclic_subgroup_affineGroup Nat.prime_five M hM_nc
        have hdvd20 : Nat.card ↥M ∣ 20 := by
          have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
          have hc : Nat.card (TauCeti.AffineGroup (ZMod 5)) = 20 := by
            rw [TauCeti.card_affineGroup, Nat.card_zmod]
          exact hc ▸ Subgroup.card_subgroup_dvd_card M
        have hne5 : Nat.card ↥M ≠ 5 := fun h5 ↦ by
          have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
          exact hM_nc (isCyclic_of_prime_card h5)
        have hpos : 0 < Nat.card ↥M := Nat.card_pos
        have hcases : Nat.card ↥M = 10 ∨ Nat.card ↥M = 20 := by
          obtain ⟨k, hk⟩ := h5dvd
          have hk_dvd : k ∣ 4 := by
            obtain ⟨t, ht⟩ := hdvd20
            exact ⟨t, by nlinarith⟩
          have hk_le : k ≤ 4 := Nat.le_of_dvd (by decide) hk_dvd
          interval_cases k <;> simp_all
        rcases hcases with hM10 | hM20
        · have hHcard : Nat.card (H ⧸ Subgroup.center H) = 2 * 5 :=
            (Nat.card_congr eH.toEquiv).trans hM10
          have hHres :=
            Group.isCAGroup_and_hasCentralizerCount_of_natCard_quotient_center_eq_prime_mul_prime
              Nat.prime_two Nat.prime_five (by decide) hHcard
          have : IsCyclic (_root_.commutator H) := hHres.2.2.1
          obtain ⟨eH'⟩ := nonempty_mulEquiv_zmod_of_isCyclic (m := 5) (by decide) hHres.2.2.2
          exact ⟨hHres.2.1, ⟨eG⟩, ⟨eH'⟩, ⟨eG.trans eH'.symm⟩⟩
        · have hMtop : M = ⊤ := Subgroup.eq_top_of_card_eq M (by
            have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
            rw [hM20, TauCeti.card_affineGroup, Nat.card_zmod])
          have hmap_top : H.map (QuotientGroup.mk' (Subgroup.center G)) = ⊤ := by
            rw [eq_top_iff]; intro q _
            have hmem : e q ∈ M := hMtop ▸ Subgroup.mem_top _
            obtain ⟨q', hq', hqq'⟩ := Subgroup.mem_map.mp hmem
            exact (e.injective hqq') ▸ hq'
          have hiso : Group.IsIsoclinic G H :=
            Group.isIsoclinic_of_sup_center_eq_top (sup_center_eq_top_of_map_eq_top hmap_top)
          have hHcnt : Group.HasCentralizerCount H 7 := hiso.hasCentralizerCount_iff.mp hG
          obtain ⟨eIso⟩ := (Group.isIsoclinic_iff _ _).mp hiso
          exact ⟨hHcnt, ⟨eG⟩, ⟨eIso.commutatorEquiv.symm.trans eG⟩, ⟨eIso.commutatorEquiv⟩⟩
      · exact (hpq_case Nat.prime_two Nat.prime_five (by decide) h10 rfl).2
      · exact (hpq_case Nat.prime_five Nat.prime_five le_rfl h25 rfl).2
    · have hp7 : Nat.Prime 7 := by decide
      rcases Group.quotient_center_of_hasCentralizerCount_nine hG with hAff | h14 | h21 | h49
      · obtain ⟨e⟩ := hAff
        have hCA : Group.IsCAGroup G := Group.isCAGroup_of_hasCentralizerCount_le_nine hG le_rfl
        have hcommG := Group.commutator_of_quotient_center_affineGroup_zmod_prime hp7 (by decide) e
        have : IsCyclic (_root_.commutator G) := hcommG.1
        obtain ⟨eG⟩ := nonempty_mulEquiv_zmod_of_isCyclic (m := 7) (by decide) hcommG.2
        let M : Subgroup (TauCeti.AffineGroup (ZMod 7)) :=
          (H.map (QuotientGroup.mk' (Subgroup.center G))).map e.toMonoidHom
        have eH : H ⧸ Subgroup.center H ≃* M :=
          (Group.quotientCenterMulEquivOfIsCAGroup hCA hH).trans (MulEquiv.subgroupMap e _)
        have hM_nc : ¬ IsCyclic M := fun _ ↦
          not_isCyclic_quotient_center_of_not_comm hH
            (isCyclic_of_surjective eH.symm eH.symm.surjective)
        have h7dvd : 7 ∣ Nat.card ↥M :=
          prime_dvd_natCard_of_not_isCyclic_subgroup_affineGroup hp7 M hM_nc
        have hdvd42 : Nat.card ↥M ∣ 42 := by
          have : Fact (Nat.Prime 7) := ⟨hp7⟩
          have hc : Nat.card (TauCeti.AffineGroup (ZMod 7)) = 42 := by
            rw [TauCeti.card_affineGroup, Nat.card_zmod]
          exact hc ▸ Subgroup.card_subgroup_dvd_card M
        have hne7 : Nat.card ↥M ≠ 7 := fun h7 ↦ by
          have : Fact (Nat.Prime 7) := ⟨hp7⟩
          exact hM_nc (isCyclic_of_prime_card h7)
        have hpos : 0 < Nat.card ↥M := Nat.card_pos
        have hcases : Nat.card ↥M = 14 ∨ Nat.card ↥M = 21 ∨ Nat.card ↥M = 42 := by
          obtain ⟨k, hk⟩ := h7dvd
          have hk_dvd : k ∣ 6 := by
            obtain ⟨t, ht⟩ := hdvd42
            exact ⟨t, by nlinarith⟩
          have hk_le : k ≤ 6 := Nat.le_of_dvd (by decide) hk_dvd
          interval_cases k <;> simp_all
        rcases hcases with hM14 | hM21 | hM42
        · have hHcard : Nat.card (H ⧸ Subgroup.center H) = 2 * 7 :=
            (Nat.card_congr eH.toEquiv).trans hM14
          have hHres :=
            Group.isCAGroup_and_hasCentralizerCount_of_natCard_quotient_center_eq_prime_mul_prime
              Nat.prime_two hp7 (by decide) hHcard
          have : IsCyclic (_root_.commutator H) := hHres.2.2.1
          obtain ⟨eH'⟩ := nonempty_mulEquiv_zmod_of_isCyclic (m := 7) (by decide) hHres.2.2.2
          exact ⟨hHres.2.1, ⟨eG⟩, ⟨eH'⟩, ⟨eG.trans eH'.symm⟩⟩
        · have hHcard : Nat.card (H ⧸ Subgroup.center H) = 3 * 7 :=
            (Nat.card_congr eH.toEquiv).trans hM21
          have hHres :=
            Group.isCAGroup_and_hasCentralizerCount_of_natCard_quotient_center_eq_prime_mul_prime
              Nat.prime_three hp7 (by decide) hHcard
          have : IsCyclic (_root_.commutator H) := hHres.2.2.1
          obtain ⟨eH'⟩ := nonempty_mulEquiv_zmod_of_isCyclic (m := 7) (by decide) hHres.2.2.2
          exact ⟨hHres.2.1, ⟨eG⟩, ⟨eH'⟩, ⟨eG.trans eH'.symm⟩⟩
        · have hMtop : M = ⊤ := Subgroup.eq_top_of_card_eq M (by
            have : Fact (Nat.Prime 7) := ⟨hp7⟩
            rw [hM42, TauCeti.card_affineGroup, Nat.card_zmod])
          have hmap_top : H.map (QuotientGroup.mk' (Subgroup.center G)) = ⊤ := by
            rw [eq_top_iff]; intro q _
            have hmem : e q ∈ M := hMtop ▸ Subgroup.mem_top _
            obtain ⟨q', hq', hqq'⟩ := Subgroup.mem_map.mp hmem
            exact (e.injective hqq') ▸ hq'
          have hiso : Group.IsIsoclinic G H :=
            Group.isIsoclinic_of_sup_center_eq_top (sup_center_eq_top_of_map_eq_top hmap_top)
          have hHcnt : Group.HasCentralizerCount H 9 := hiso.hasCentralizerCount_iff.mp hG
          obtain ⟨eIso⟩ := (Group.isIsoclinic_iff _ _).mp hiso
          exact ⟨hHcnt, ⟨eG⟩, ⟨eIso.commutatorEquiv.symm.trans eG⟩, ⟨eIso.commutatorEquiv⟩⟩
      · exact (hpq_case Nat.prime_two hp7 (by decide) h14 rfl).2
      · exact (hpq_case Nat.prime_three hp7 (by decide) h21 rfl).2
      · exact (hpq_case hp7 hp7 le_rfl h49 rfl).2
  · rintro rfl henc
    rcases Group.natCard_quotient_center_of_hasCentralizerCount_eight hG with h8 | h12
    · exact prop_prime_cube_quotient_subgroup_isIsoclinic H hH Nat.prime_two (by simpa using h8)
        henc
    · have hCA : Group.IsCAGroup G := Group.isCAGroup_of_hasCentralizerCount_le_nine hG (by decide)
      have : Finite (G ⧸ Subgroup.center G) :=
        Group.finite_quotient_center_of_finite_centSet hG.finite_centSet
      let M : Subgroup (G ⧸ Subgroup.center G) := H.map (QuotientGroup.mk' (Subgroup.center G))
      let eH : H ⧸ Subgroup.center H ≃* M := Group.quotientCenterMulEquivOfIsCAGroup hCA hH
      have hM_nc : ¬ IsCyclic M := fun _ ↦
        not_isCyclic_quotient_center_of_not_comm hH
          (isCyclic_of_surjective eH.symm eH.symm.surjective)
      have hdvd12 : Nat.card ↥M ∣ 12 := h12 ▸ Subgroup.card_subgroup_dvd_card M
      have hpos : 0 < Nat.card ↥M := Nat.card_pos
      have hle12 : Nat.card ↥M ≤ 12 := Nat.le_of_dvd (by decide) hdvd12
      have hHcnt8 : Group.HasCentralizerCount H 8 :=
        Group.hasCentralizerCount_iff_encard.mpr
          (henc.symm.trans (Group.hasCentralizerCount_iff_encard.mp hG))
      have hM12 : Nat.card ↥M = 12 := by
        by_contra hne12
        have hM46 : Nat.card ↥M = 4 ∨ Nat.card ↥M = 6 := by
          have hne1 : Nat.card ↥M ≠ 1 := fun h1 ↦ by
            have : Subsingleton M := Finite.card_le_one_iff_subsingleton.mp h1.le
            exact hM_nc inferInstance
          have hne2 : Nat.card ↥M ≠ 2 := fun h2 ↦ by
            have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
            exact hM_nc (isCyclic_of_prime_card h2)
          have hne3 : Nat.card ↥M ≠ 3 := fun h3 ↦ by
            have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
            exact hM_nc (isCyclic_of_prime_card h3)
          set m := Nat.card ↥M
          interval_cases m <;> simp_all
        rcases hM46 with hM4 | hM6
        · have hH4 : Group.HasCentralizerCount H 4 :=
            (Group.isCAGroup_and_hasCentralizerCount_of_natCard_quotient_center_eq_prime_mul_prime
              Nat.prime_two Nat.prime_two le_rfl ((Nat.card_congr eH.toEquiv).trans hM4)).2.1
          have := hHcnt8.ncard_centSet.symm.trans hH4.ncard_centSet; omega
        · have hH5 : Group.HasCentralizerCount H 5 :=
            (Group.isCAGroup_and_hasCentralizerCount_of_natCard_quotient_center_eq_prime_mul_prime
              Nat.prime_two Nat.prime_three (by decide)
              ((Nat.card_congr eH.toEquiv).trans hM6)).2.1
          have := hHcnt8.ncard_centSet.symm.trans hH5.ncard_centSet; omega
      have hMtop : M = ⊤ := Subgroup.eq_top_of_card_eq M (hM12.trans h12.symm)
      exact Group.isIsoclinic_of_sup_center_eq_top (sup_center_eq_top_of_map_eq_top hMtop)

/-- For every `n`-centralizer group `G` with `n ∈ {4, 5, 6, 7, 9}`,
`Nat.card (_root_.commutator G) = n - 2`. -/
theorem prop_small_centralizer_commutator_card {G : Type*} [Group G] {n : ℕ}
    (hn : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 9) (hG : Group.HasCentralizerCount G n) :
    Nat.card (_root_.commutator G) = n - 2 := by
  have htop_non : ¬ IsMulCommutative (⊤ : Subgroup G) :=
    not_isMulCommutative_top_of_hasCentralizerCount (by omega) hG
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨e⟩ := (thm_small_centralizer_subgroup hG ⊤ htop_non).2.1 (Or.inl rfl) |>.2.1
    exact (Nat.card_congr e.toEquiv).trans
      ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2))
  · obtain ⟨e⟩ := (thm_small_centralizer_subgroup hG ⊤ htop_non).2.1 (Or.inr (Or.inl rfl)) |>.2.1
    exact (Nat.card_congr e.toEquiv).trans
      ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 3))
  · rcases Group.quotient_center_of_hasCentralizerCount_six hG with hD4 | hA4 | hF3 | hF4
    · obtain ⟨e⟩ := hD4
      have hcard8 : Nat.card (G ⧸ Subgroup.center G) = 2 ^ 3 := by
        rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card]; rfl
      rcases Group.hasCentralizerCount_of_natCard_quotient_center_eq_prime_cube
          Nat.prime_two hcard8 with ⟨_, hc⟩ | h8
      · exact hc
      · exfalso; have := hG.ncard_centSet.symm.trans h8.ncard_centSet; omega
    · exact Group.natCard_commutator_eq_four_of_quotient_center_alternatingGroup_four hA4 hG
    · obtain ⟨e⟩ := hF3
      have hcard8 : Nat.card (G ⧸ Subgroup.center G) = 2 ^ 3 := by
        rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_fun,
          Nat.card_zmod, Nat.card_fin]
      rcases Group.hasCentralizerCount_of_natCard_quotient_center_eq_prime_cube
          Nat.prime_two hcard8 with ⟨_, hc⟩ | h8
      · exact hc
      · exfalso; have := hG.ncard_centSet.symm.trans h8.ncard_centSet; omega
    · exact Group.natCard_commutator_eq_four_of_quotient_center_fin_four_zmod_two hF4 hG
  · obtain ⟨e⟩ := (thm_small_centralizer_subgroup hG ⊤ htop_non).2.1
      (Or.inr (Or.inr (Or.inl rfl))) |>.2.1
    exact (Nat.card_congr e.toEquiv).trans
      ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 5))
  · obtain ⟨e⟩ := (thm_small_centralizer_subgroup hG ⊤ htop_non).2.1
      (Or.inr (Or.inr (Or.inr rfl))) |>.2.1
    exact (Nat.card_congr e.toEquiv).trans
      ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 7))

/-- Any two `n`-centralizer groups with `n ∈ {4, 5, 7, 9}` have isomorphic derived subgroups. -/
theorem rem_small_centralizer_commutator_mulEquiv {G H : Type*} [Group G] [Group H] {n : ℕ}
    (hn : n = 4 ∨ n = 5 ∨ n = 7 ∨ n = 9) (hG : Group.HasCentralizerCount G n)
    (hH : Group.HasCentralizerCount H n) :
    Nonempty (_root_.commutator G ≃* _root_.commutator H) := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨eG⟩ := (thm_small_centralizer_subgroup hG ⊤
    (not_isMulCommutative_top_of_hasCentralizerCount hn2 hG)).2.1 hn |>.2.1
  obtain ⟨eH⟩ := (thm_small_centralizer_subgroup hH ⊤
    (not_isMulCommutative_top_of_hasCentralizerCount hn2 hH)).2.1 hn |>.2.1
  exact ⟨eG.trans eH.symm⟩

end SmallCentralizerCounts

end Papers.arxiv_2305_17621
